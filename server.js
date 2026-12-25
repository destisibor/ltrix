require('dotenv').config();
const express = require('express');
const mongoose = require('mongoose');
const bcrypt = require('bcryptjs');
const jwt = require('jsonwebtoken');
const cron = require('node-cron');
const cors = require('cors');
const axios = require('axios');
const crypto = require('crypto');
const rateLimit = require('express-rate-limit');
const path = require('path');

const app = express();

// ==========================================
// 0. CORE SECURITY & RUNTIME CONFIGURATION
// ==========================================
app.set('trust proxy', 1);
app.disable('x-powered-by');
app.use(express.json({ limit: '50kb' }));

if (!process.env.JWT_SECRET || String(process.env.JWT_SECRET).length < 32) {
    console.warn('SECURITY WARNING: JWT_SECRET should be set in .env and be at least 32 characters long.');
}
if (!process.env.ADMIN_USERNAME || !process.env.ADMIN_PASSWORD) {
    console.warn('SECURITY WARNING: ADMIN_USERNAME and/or ADMIN_PASSWORD are not set in .env. SuperAdmin login is disabled until both are configured.');
}

const AUTH_COOKIE_NAME = 'ltrix_session';

const allowedOriginsEnv = String(process.env.ALLOWED_ORIGINS || '')
    .split(',')
    .map(s => s.trim().toLowerCase())
    .filter(Boolean);

function isOriginAllowed(origin, req) {
    if (!origin) return true;
    try {
        const parsed = new URL(origin);
        const reqHost = String(req.headers['x-forwarded-host'] || req.headers.host || '')
            .split(',')[0]
            .trim()
            .toLowerCase();
        if (reqHost && parsed.host.toLowerCase() === reqHost) {
            return true;
        }
        if (allowedOriginsEnv.includes(parsed.origin.toLowerCase())) {
            return true;
        }
    } catch (_) {
        return false;
    }
    return false;
}

function isSecureRequest(req) {
    const host = String(req.headers['x-forwarded-host'] || req.headers.host || '')
        .split(',')[0]
        .trim()
        .toLowerCase();
    const isLocalhost =
        host === 'localhost' ||
        host.startsWith('localhost:') ||
        host === '127.0.0.1' ||
        host.startsWith('127.0.0.1:');
    if (isLocalhost) return Boolean(req.secure);
    return Boolean(
        req.secure ||
        String(req.headers['x-forwarded-proto'] || '').split(',')[0].trim() === 'https' ||
        process.env.NODE_ENV === 'production'
    );
}

// HTTP Security Headers (Zero external dependency equivalent of Helmet)
app.use((req, res, next) => {
    res.setHeader('X-Content-Type-Options', 'nosniff');
    res.setHeader('X-Frame-Options', 'DENY');
    res.setHeader('Referrer-Policy', 'strict-origin-when-cross-origin');
    res.setHeader('Permissions-Policy', 'camera=(), microphone=(), geolocation=(), payment=()');
    res.setHeader('Cross-Origin-Opener-Policy', 'same-origin');
    res.setHeader('Cross-Origin-Resource-Policy', 'same-origin');
    res.setHeader(
        'Content-Security-Policy',
        "default-src 'self'; script-src 'self' 'unsafe-inline' https://cdn.tailwindcss.com; style-src 'self' 'unsafe-inline' https://cdn.tailwindcss.com; img-src 'self' data: https:; connect-src 'self'; font-src 'self' data:; object-src 'none'; frame-ancestors 'none'; base-uri 'self'; form-action 'self'"
    );
    if (isSecureRequest(req)) {
        res.setHeader('Strict-Transport-Security', 'max-age=31536000; includeSubDomains');
    }
    next();
});

// Locked-down CORS (Same-Origin + explicit ALLOWED_ORIGINS allowlist)
app.use(cors((req, callback) => {
    const origin = req.headers.origin;
    if (isOriginAllowed(origin, req)) {
        callback(null, { origin: origin || true, credentials: true });
    } else {
        callback(null, { origin: false });
    }
}));

// Recursive NoSQL operator & prototype-pollution sanitizer
function sanitizeObject(value) {
    if (!value || typeof value !== 'object') return value;
    if (Array.isArray(value)) {
        for (let i = 0; i < value.length; i++) {
            sanitizeObject(value[i]);
        }
        return value;
    }
    for (const key of Object.keys(value)) {
        if (key.startsWith('$') || key.includes('.') || key === '__proto__' || key === 'constructor' || key === 'prototype') {
            delete value[key];
            continue;
        }
        sanitizeObject(value[key]);
    }
    return value;
}

app.use((req, res, next) => {
    if (req.body && typeof req.body === 'object') sanitizeObject(req.body);
    if (req.query && typeof req.query === 'object') sanitizeObject(req.query);
    if (req.params && typeof req.params === 'object') sanitizeObject(req.params);
    next();
});

// CSRF Defense-in-Depth for state-changing API requests
app.use('/api', (req, res, next) => {
    const method = req.method.toUpperCase();
    if (method === 'GET' || method === 'HEAD' || method === 'OPTIONS') {
        return next();
    }

    const origin = req.headers.origin;
    if (origin && !isOriginAllowed(origin, req)) {
        return res.status(403).json({ error: 'Cross-origin request blocked.' });
    }

    if (!origin && req.headers.referer) {
        try {
            const refOrigin = new URL(req.headers.referer).origin;
            if (!isOriginAllowed(refOrigin, req)) {
                return res.status(403).json({ error: 'Cross-origin request blocked.' });
            }
        } catch (_) {
            return res.status(403).json({ error: 'Invalid request referer.' });
        }
    }

    const xRequestedWith = String(req.headers['x-requested-with'] || '');
    const contentType = String(req.headers['content-type'] || '').toLowerCase();
    if (xRequestedWith !== 'XMLHttpRequest' && !contentType.includes('application/json')) {
        return res.status(403).json({ error: 'Invalid request headers.' });
    }

    next();
});

app.use(express.static(path.join(__dirname, 'public')));

// ==========================================
// UTILITY, COOKIE, CRYPTO & TRANSACTION HELPERS
// ==========================================
class HttpError extends Error {
    constructor(status, message) {
        super(message);
        this.status = status;
    }
}

function handleRouteError(res, err, context = 'API') {
    if (err instanceof HttpError) {
        return res.status(err.status).json({ error: err.message });
    }
    console.error(`[${context}] Error:`, err);
    return res.status(500).json({ error: 'An internal server error occurred. Please try again.' });
}

function round2(n) {
    return Math.round((Number(n) + Number.EPSILON) * 100) / 100;
}

function round3(n) {
    return Math.round((Number(n) + Number.EPSILON) * 1000) / 1000;
}

function isValidBep20Address(addr) {
    return /^0x[a-fA-F0-9]{40}$/.test(String(addr || '').trim());
}

function isValidGmailAddress(email) {
    return /^[a-z0-9._%+-]+@gmail\.com$/i.test(String(email || '').trim());
}

function isValidObjectId(id) {
    return mongoose.Types.ObjectId.isValid(id);
}

function escapeRegex(str) {
    return String(str || '').replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
}

function escapeHtml(str) {
    return String(str ?? '')
        .replace(/&/g, '&amp;')
        .replace(/</g, '&lt;')
        .replace(/>/g, '&gt;')
        .replace(/"/g, '&quot;')
        .replace(/'/g, '&#39;');
}

function validateHttpsUrl(rawUrl, required) {
    const trimmed = String(rawUrl || '').trim();
    if (!trimmed) {
        if (required) throw new HttpError(400, 'Enabled community link must be a valid https:// URL.');
        return '';
    }
    let parsed;
    try {
        parsed = new URL(trimmed);
    } catch (_) {
        throw new HttpError(400, 'Invalid community link URL format. Must start with https://');
    }
    if (parsed.protocol !== 'https:') {
        throw new HttpError(400, 'Community links must use the https:// protocol.');
    }
    return parsed.toString();
}

function validateTelegramUrl(rawUrl) {
    const trimmed = String(rawUrl || '').trim();
    if (!trimmed) {
        throw new HttpError(400, 'Vendor Telegram link is required.');
    }
    let parsed;
    try {
        parsed = new URL(trimmed);
    } catch (_) {
        throw new HttpError(400, 'Invalid Telegram link format. Must start with https://t.me/');
    }
    const host = parsed.hostname.toLowerCase();
    if (parsed.protocol !== 'https:' || !['t.me', 'www.t.me', 'telegram.me', 'www.telegram.me'].includes(host)) {
        throw new HttpError(400, 'Vendor link must be a valid https://t.me/ Telegram URL.');
    }
    if (!parsed.pathname || parsed.pathname === '/') {
        throw new HttpError(400, 'Telegram link must include a vendor username or chat path (e.g. https://t.me/vendorname).');
    }
    return parsed.toString();
}

function safeCompare(a, b) {
    const hashA = crypto.createHash('sha256').update(String(a || ''), 'utf8').digest();
    const hashB = crypto.createHash('sha256').update(String(b || ''), 'utf8').digest();
    return crypto.timingSafeEqual(hashA, hashB);
}

function getSuperAdminPasswordSig() {
    return crypto
        .createHash('sha256')
        .update(String(process.env.ADMIN_PASSWORD || ''), 'utf8')
        .digest('hex')
        .slice(0, 16);
}

function parseCookies(req) {
    const header = req.headers.cookie;
    const cookies = Object.create(null);
    if (!header) return cookies;
    const pairs = header.split(';');
    for (const pair of pairs) {
        const idx = pair.indexOf('=');
        if (idx <= 0) continue;
        const name = pair.slice(0, idx).trim();
        const rawVal = pair.slice(idx + 1).trim();
        try {
            cookies[name] = decodeURIComponent(rawVal);
        } catch (_) {
            cookies[name] = rawVal;
        }
    }
    return cookies;
}

function setAuthCookie(req, res, token, maxAgeSeconds) {
    const parts = [
        `${AUTH_COOKIE_NAME}=${encodeURIComponent(token)}`,
        'HttpOnly',
        'SameSite=Strict',
        'Path=/',
        `Max-Age=${maxAgeSeconds}`
    ];
    if (isSecureRequest(req)) {
        parts.push('Secure');
    }
    res.setHeader('Set-Cookie', parts.join('; '));
}

function clearAuthCookie(req, res) {
    const parts = [
        `${AUTH_COOKIE_NAME}=`,
        'HttpOnly',
        'SameSite=Strict',
        'Path=/',
        'Max-Age=0',
        'Expires=Thu, 01 Jan 1970 00:00:00 GMT'
    ];
    if (isSecureRequest(req)) {
        parts.push('Secure');
    }
    res.setHeader('Set-Cookie', parts.join('; '));
}

function extractAuthToken(req) {
    const cookies = parseCookies(req);
    return cookies[AUTH_COOKIE_NAME] || null;
}

function signAuthJwt(payload, expiresIn) {
    return jwt.sign(payload, process.env.JWT_SECRET, {
        algorithm: 'HS256',
        expiresIn
    });
}

function verifyAuthJwt(token) {
    return jwt.verify(token, process.env.JWT_SECRET, {
        algorithms: ['HS256']
    });
}

function formatWeiToUsdt(weiBigInt) {
    const whole = weiBigInt / (10n ** 18n);
    const frac = (weiBigInt % (10n ** 18n)).toString().padStart(18, '0').replace(/0+$/, '');
    if (!frac) return `${whole}.000`;
    return `${whole}.${frac.length < 3 ? frac.padEnd(3, '0') : frac}`;
}

function buildBalanceIncPipeline(delta, extraSet = {}) {
    return [
        {
            $set: {
                availableBalance: {
                    $round: [
                        { $add: [{ $ifNull: ['$availableBalance', 0] }, delta] },
                        3
                    ]
                },
                ...extraSet
            }
        }
    ];
}

function withSession(session, extra = {}) {
    return session ? { ...extra, session } : extra;
}

async function createDoc(Model, doc, session = null) {
    if (session) {
        const [created] = await Model.create([doc], { session });
        return created;
    }
    return await Model.create(doc);
}

async function runWithTransaction(workFn) {
    const session = await mongoose.startSession();
    try {
        let result;
        await session.withTransaction(async () => {
            result = await workFn(session);
        });
        return result;
    } catch (err) {
        if (err instanceof HttpError) {
            throw err;
        }
        const msg = String(err && err.message ? err.message : '');
        const isStandaloneUnsupported =
            err &&
            (err.code === 20 ||
                err.codeName === 'IllegalOperation' ||
                msg.includes('Transaction numbers are only allowed on a replica set'));
        if (isStandaloneUnsupported) {
            return await workFn(null);
        }
        throw err;
    } finally {
        await session.endSession();
    }
}

const USDT_CONTRACT_BEP20 = '0x55d398326f99059ff775485246999027b3197955';
const ERC20_TRANSFER_TOPIC = '0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef';
const BSC_RPC_URLS = [
    'https://bsc-dataseed.binance.org/',
    'https://bsc-dataseed1.defibit.io/',
    'https://bsc-dataseed1.ninicoin.io/'
];

function normalizeEvmTxid(txid) {
    const cleaned = String(txid || '').trim();
    const match = cleaned.match(/^(?:0x)?([0-9a-fA-F]{64})$/);
    return match ? '0x' + match[1].toLowerCase() : null;
}

async function rpcCallWithFallback(rpcUrls, method, params) {
    let lastErr = null;
    for (const url of rpcUrls) {
        try {
            const res = await axios.post(
                url,
                { jsonrpc: '2.0', id: 1, method, params },
                { timeout: 12000 }
            );
            if (res.data && res.data.result !== undefined) {
                return res.data.result;
            }
        } catch (err) {
            lastErr = err;
        }
    }
    throw new Error(lastErr ? lastErr.message : 'Blockchain RPC unreachable');
}

async function verifyBep20UsdtDeposit({ txid, platformAddress, requiredConfirmations, expectedAmount, minTimestampSec }) {
    if (!isValidBep20Address(platformAddress)) {
        throw new Error('Platform USDT (BEP20) receiving address is not configured properly.');
    }

    const receipt = await rpcCallWithFallback(BSC_RPC_URLS, 'eth_getTransactionReceipt', [txid]);
    if (!receipt) {
        throw new Error('Transaction not found on BNB Smart Chain (BEP20) yet. Please wait a moment and try again.');
    }
    if (receipt.status !== '0x1') {
        throw new Error('Transaction failed on the blockchain.');
    }

    const [latestBlockHex, txBlockObj] = await Promise.all([
        rpcCallWithFallback(BSC_RPC_URLS, 'eth_blockNumber', []),
        rpcCallWithFallback(BSC_RPC_URLS, 'eth_getBlockByNumber', [receipt.blockNumber, false])
    ]);

    if (!txBlockObj || !txBlockObj.timestamp) {
        throw new Error('Unable to verify transaction block timestamp on BNB Smart Chain. Please try again.');
    }

    const latestBlock = parseInt(latestBlockHex, 16);
    const txBlock = parseInt(receipt.blockNumber, 16);
    const confirmations = Math.max(0, latestBlock - txBlock + 1);

    if (confirmations < requiredConfirmations) {
        throw new Error(`Transaction requires ${requiredConfirmations} confirmations on BEP20. Currently has ${confirmations}.`);
    }

    const txTimestampSec = parseInt(txBlockObj.timestamp, 16);
    if (!Number.isFinite(txTimestampSec) || txTimestampSec < minTimestampSec) {
        throw new Error('This blockchain transaction predates your current deposit request and cannot be claimed.');
    }

    const normalizedPlatform = String(platformAddress).trim().toLowerCase().replace(/^0x/, '').padStart(64, '0');
    const matchingLogs = (receipt.logs || []).filter(log => {
        const isUsdtContract = String(log.address || '').toLowerCase() === USDT_CONTRACT_BEP20;
        const isTransfer = Array.isArray(log.topics) && String(log.topics[0] || '').toLowerCase() === ERC20_TRANSFER_TOPIC;
        const toTopic = Array.isArray(log.topics) && log.topics[2] ? String(log.topics[2]).toLowerCase().replace(/^0x/, '') : '';
        return isUsdtContract && isTransfer && toTopic === normalizedPlatform;
    });

    if (matchingLogs.length === 0) {
        throw new Error('No valid USDT (BEP20) transfer to the configured platform wallet address was found in this transaction.');
    }

    let totalRawWei = 0n;
    for (const log of matchingLogs) {
        totalRawWei += BigInt(log.data);
    }

    const roundedExpected = round3(expectedAmount);
    const expectedWei = BigInt(Math.round(roundedExpected * 1000)) * (10n ** 15n);

    if (totalRawWei !== expectedWei) {
        const receivedDisplay = formatWeiToUsdt(totalRawWei);
        throw new Error(
            `Exact Decimal Mismatch! Your request required EXACTLY ${roundedExpected.toFixed(3)} USDT, but the blockchain transfer was ${receivedDisplay} USDT. Please contact support or ask Admin for a Manual Credit with your TXID.`
        );
    }

    return roundedExpected;
}

// ==========================================
// RATE LIMITERS (Proxy-Aware via trust proxy)
// ==========================================
const apiGeneralLimiter = rateLimit({
    windowMs: 15 * 60 * 1000,
    max: 300,
    message: { error: 'Too many requests. Please slow down and try again shortly.' },
    standardHeaders: true,
    legacyHeaders: false
});

const registerLimiter = rateLimit({
    windowMs: 60 * 60 * 1000,
    max: 5,
    message: { error: 'Too many accounts created from this IP. Please try again in an hour.' },
    standardHeaders: true,
    legacyHeaders: false
});

const loginLimiter = rateLimit({
    windowMs: 15 * 60 * 1000,
    max: 10,
    message: { error: 'Too many login attempts. Please try again in 15 minutes.' },
    standardHeaders: true,
    legacyHeaders: false
});

const passwordResetLimiter = rateLimit({
    windowMs: 15 * 60 * 1000,
    max: 5,
    message: { error: 'Too many password reset attempts. Please try again in 15 minutes.' },
    standardHeaders: true,
    legacyHeaders: false
});

const signupVerifyLimiter = rateLimit({
    windowMs: 15 * 60 * 1000,
    max: 10,
    message: { error: 'Too many verification attempts. Please try again in 15 minutes.' },
    standardHeaders: true,
    legacyHeaders: false
});

const usdtRequestLimiter = rateLimit({
    windowMs: 60 * 60 * 1000,
    max: 15,
    message: {
        error: 'Too many deposit requests generated. Please pay the exact amount shown on your current pending request, or wait an hour.'
    },
    standardHeaders: true,
    legacyHeaders: false
});

const usdtCancelLimiter = rateLimit({
    windowMs: 60 * 60 * 1000,
    max: 15,
    message: {
        error: 'Too many deposit cancellation requests. Please try again later.'
    },
    standardHeaders: true,
    legacyHeaders: false
});

const usdtVerifyLimiter = rateLimit({
    windowMs: 15 * 60 * 1000,
    max: 20,
    message: {
        error: 'Too many TXID verification attempts. Please wait 15 minutes and try again.'
    },
    standardHeaders: true,
    legacyHeaders: false
});

const financialActionLimiter = rateLimit({
    windowMs: 15 * 60 * 1000,
    max: 30,
    message: {
        error: 'Too many wallet or package actions. Please wait a few minutes and try again.'
    },
    standardHeaders: true,
    legacyHeaders: false
});

app.use('/api', apiGeneralLimiter);

async function sendResendEmail({ to, subject, html }) {
    const apiKey = process.env.RESEND_API_KEY;
    const fromEmail = process.env.RESEND_FROM_EMAIL;

    const res = await axios.post(
        'https://api.resend.com/emails',
        {
            from: fromEmail,
            to: Array.isArray(to) ? to : [to],
            subject,
            html
        },
        {
            headers: {
                'Authorization': `Bearer ${apiKey}`,
                'Content-Type': 'application/json'
            },
            timeout: 12000
        }
    );
    return res.data;
}

// ==========================================
// 1. DATABASE CONNECTION & SCHEMAS
// ==========================================
mongoose.connect(process.env.MONGO_URI)
    .then(async () => {
        console.log('LTRIX Server connected to MongoDB Atlas');
        await seedPackages();
        await ensureSystemSettings();
        await migrateUserRoles();
    })
    .catch((err) => console.error('MongoDB connection error:', err));

const userSchema = new mongoose.Schema({
    username: { type: String, required: true, unique: true, trim: true },
    email: {
        type: String,
        required: true,
        unique: true,
        lowercase: true,
        trim: true,
        validate: {
            validator: (v) => isValidGmailAddress(v),
            message: 'Only @gmail.com email addresses are accepted on this platform.'
        }
    },
    phone: { type: String, default: '' },
    passwordHash: { type: String, required: true },
    tokenVersion: { type: Number, default: 0 },
    referralCode: { type: String, unique: true },
    referredBy: { type: mongoose.Schema.Types.ObjectId, ref: 'User', default: null },
    role: { type: String, enum: ['USER', 'ADMIN', 'SUPERADMIN'], default: 'USER' },
    status: { type: String, enum: ['ACTIVE', 'SUSPENDED', 'LOCKED'], default: 'ACTIVE' },
    availableBalance: { type: Number, default: 0 },
    referralEarnings: { type: Number, default: 0 },
    totalWithdrawals: { type: Number, default: 0 },
    usdtWithdrawalAddress: { type: String, default: '' },
    resetPasswordOtpHash: { type: String, default: null },
    resetPasswordExpires: { type: Date, default: null },
    resetPasswordAttempts: { type: Number, default: 0 },
    createdAt: { type: Date, default: Date.now }
});

const pendingRegistrationSchema = new mongoose.Schema({
    username: { type: String, required: true, trim: true },
    email: { type: String, required: true, unique: true, lowercase: true, trim: true },
    phone: { type: String, default: '' },
    passwordHash: { type: String, required: true },
    referralCode: { type: String, default: '' },
    otpHash: { type: String, required: true },
    attempts: { type: Number, default: 0 },
    expiresAt: { type: Date, required: true }
});
pendingRegistrationSchema.index({ expiresAt: 1 }, { expireAfterSeconds: 0 });

const packagePlanSchema = new mongoose.Schema({
    category: { type: String, enum: ['STANDARD', 'HOT'], default: 'STANDARD' },
    name: { type: String, default: '' },
    price: { type: Number, required: true },
    dailyIncome: { type: Number, required: true },
    durationDays: { type: Number, required: true },
    totalPayout: { type: Number, required: true },
    purchaseLimit: { type: Number, default: 1 },
    isLocked: { type: Boolean, default: false },
    totalSlots: { type: Number, default: 0 },
    slotsClaimed: { type: Number, default: 0 }
});

const nairaBankSchema = new mongoose.Schema({
    bankName: { type: String, required: true },
    accountNumber: { type: String, required: true },
    accountName: { type: String, required: true },
    isActive: { type: Boolean, default: true }
});

const systemSettingSchema = new mongoose.Schema({
    key: { type: String, unique: true, default: 'GLOBAL_CONFIG' },
    forceHotWindowOpen: { type: Boolean, default: false },
    verifiedPromotionalBudget: { type: Number, default: 5000 },
    businessRegistrationNo: { type: String, default: 'LTRIX-GLOBAL-RC-20268841' },

    referralsEnabled: { type: Boolean, default: true },
    referralCommissionPercent: { type: Number, default: 6 },

    weeklyRewardsEnabled: { type: Boolean, default: true },
    builderTierName: { type: String, default: 'Builder' },
    builderRewardAmount: { type: Number, default: 15 },
    builderRequiredReferrals: { type: Number, default: 5 },
    leaderTierName: { type: String, default: 'Leader' },
    leaderRewardAmount: { type: Number, default: 40 },
    leaderRequiredReferrals: { type: Number, default: 10 },

    communityPopupEnabled: { type: Boolean, default: true },
    whatsappEnabled: { type: Boolean, default: true },
    whatsappLink: { type: String, default: 'https://chat.whatsapp.com/example' },
    telegramEnabled: { type: Boolean, default: true },
    telegramLink: { type: String, default: 'https://t.me/example' },

    usdtEnabled: { type: Boolean, default: true },
    usdtBep20Address: { type: String, default: '0x71C0000000000000000000000000000000008841' },
    usdtConfirmations: { type: Number, default: 12 },

    nairaDepositEnabled: { type: Boolean, default: true },
    nairaExchangeRate: { type: Number, default: 1500 },
    nairaBankInstructions: { type: String, default: 'Include your LTRIX Deposit Reference in the bank transfer narration.' },

    nairaBankAccounts: [nairaBankSchema],
    nairaRotationCounter: { type: Number, default: 0 },

    nairaBankName: { type: String },
    nairaBankAccountNumber: { type: String },
    nairaBankAccountName: { type: String }
});

const weeklyClaimSchema = new mongoose.Schema({
    userId: { type: mongoose.Schema.Types.ObjectId, ref: 'User', required: true },
    weekKey: { type: String, required: true },
    tier: { type: String, enum: ['BUILDER_15', 'LEADER_40'], required: true },
    amount: { type: Number, required: true },
    claimedAt: { type: Date, default: Date.now }
});
weeklyClaimSchema.index({ userId: 1, weekKey: 1, tier: 1 }, { unique: true });

const activePackageSchema = new mongoose.Schema({
    userId: { type: mongoose.Schema.Types.ObjectId, ref: 'User', required: true },
    planId: { type: mongoose.Schema.Types.ObjectId, ref: 'PackagePlan', required: true },
    category: { type: String, enum: ['STANDARD', 'HOT'], default: 'STANDARD' },
    packageName: { type: String, default: '' },
    purchaseSlotIndex: { type: Number },
    price: Number,
    dailyIncome: Number,
    durationDays: Number,
    daysCredited: { type: Number, default: 1 },
    nextPayoutAt: { type: Date, required: true },
    expiresAt: { type: Date, required: true },
    status: { type: String, enum: ['ACTIVE', 'COMPLETED'], default: 'ACTIVE' },
    purchasedAt: { type: Date, default: Date.now }
});
activePackageSchema.index(
    { userId: 1, planId: 1, purchaseSlotIndex: 1 },
    {
        name: 'unique_user_plan_slot',
        unique: true,
        partialFilterExpression: { purchaseSlotIndex: { $type: 'number' } }
    }
);

const transactionSchema = new mongoose.Schema({
    userId: { type: mongoose.Schema.Types.ObjectId, ref: 'User', required: true },
    relatedUserId: { type: mongoose.Schema.Types.ObjectId, ref: 'User', default: null },
    type: {
        type: String,
        enum: ['DEPOSIT', 'WITHDRAWAL', 'PACKAGE_PURCHASE', 'DAILY_INCOME', 'REFERRAL_BONUS', 'WEEKLY_REWARD'],
        required: true
    },
    amount: { type: Number, required: true },
    requestedAmount: { type: Number, default: 0 },
    adjustedAmount: { type: Number, default: 0 },
    decimalOffset: { type: Number, default: 0 },
    paymentMethod: { type: String, enum: ['USDT_BEP20', 'NGN_BANK', 'COUPON_CODE', 'MANUAL_ADMIN', 'WALLET'], default: 'WALLET' },
    paymentCurrency: { type: String, enum: ['USD', 'USDT', 'NGN'], default: 'USD' },
    usdtNetwork: { type: String, default: '' },
    expectedPlatformAddress: { type: String, default: '' },
    withdrawalAddress: { type: String, default: '' },
    withdrawalNetwork: { type: String, default: 'BEP20' },
    withdrawalDayKey: { type: String },
    isUsdtDeposit: { type: Boolean, default: false, index: true },
    isNairaDeposit: { type: Boolean, default: false, index: true },
    isCouponDeposit: { type: Boolean, default: false, index: true },
    couponCode: { type: String, default: '' },
    nairaRequestedAmount: { type: Number, default: 0 },
    exchangeRateUsed: { type: Number, default: 0 },

    assignedBankDetails: {
        bankName: String,
        accountNumber: String,
        accountName: String
    },

    reference: { type: String, index: true },
    txid: { type: String, sparse: true, index: true },
    fee: { type: Number, default: 0 },
    netAmount: { type: Number, required: true },
    description: String,
    status: {
        type: String,
        enum: ['PENDING', 'PROCESSING', 'COMPLETED', 'REJECTED', 'MANUALLY_CREDITED'],
        default: 'COMPLETED'
    },
    creditedByAdmin: { type: String, default: '' },
    adminNote: { type: String, default: '' },
    createdAt: { type: Date, default: Date.now }
});
transactionSchema.index(
    { txid: 1, isUsdtDeposit: 1 },
    {
        name: 'unique_usdt_deposit_txid',
        unique: true,
        partialFilterExpression: {
            type: 'DEPOSIT',
            isUsdtDeposit: true,
            txid: { $type: 'string' }
        }
    }
);
transactionSchema.index(
    { userId: 1, isUsdtDeposit: 1, status: 1 },
    {
        name: 'unique_pending_usdt_per_user',
        unique: true,
        partialFilterExpression: {
            type: 'DEPOSIT',
            isUsdtDeposit: true,
            status: 'PENDING'
        }
    }
);
transactionSchema.index(
    { adjustedAmount: 1, isUsdtDeposit: 1, status: 1 },
    {
        name: 'unique_pending_usdt_amount',
        unique: true,
        partialFilterExpression: {
            type: 'DEPOSIT',
            isUsdtDeposit: true,
            status: 'PENDING'
        }
    }
);
transactionSchema.index(
    { userId: 1, withdrawalDayKey: 1 },
    {
        name: 'unique_daily_withdrawal_per_user',
        unique: true,
        partialFilterExpression: {
            type: 'WITHDRAWAL',
            status: { $in: ['PENDING', 'PROCESSING', 'COMPLETED'] },
            withdrawalDayKey: { $type: 'string' }
        }
    }
);

const manualCreditAuditSchema = new mongoose.Schema({
    userId: { type: mongoose.Schema.Types.ObjectId, ref: 'User', required: true },
    transactionId: { type: mongoose.Schema.Types.ObjectId, ref: 'Transaction', required: true },
    usdAmountCredited: { type: Number, required: true },
    rawAmountReceived: { type: Number, required: true },
    paymentCurrency: { type: String, enum: ['USDT', 'NGN', 'USD'], required: true },
    paymentMethod: { type: String, enum: ['USDT_BEP20', 'NGN_BANK'], required: true },
    txidOrReference: { type: String, required: true, unique: true },
    adminIdentifier: { type: String, required: true },
    adminNote: { type: String, required: true },
    createdAt: { type: Date, default: Date.now }
});

const adminAuditLogSchema = new mongoose.Schema({
    adminIdentifier: { type: String, required: true },
    adminRole: { type: String, required: true },
    action: { type: String, required: true, index: true },
    targetUserId: { type: mongoose.Schema.Types.ObjectId, ref: 'User', default: null },
    details: { type: String, required: true },
    ipAddress: { type: String, default: '' },
    createdAt: { type: Date, default: Date.now, index: true }
});

const notificationSchema = new mongoose.Schema({
    userId: { type: mongoose.Schema.Types.ObjectId, ref: 'User', required: true },
    title: String,
    message: String,
    isRead: { type: Boolean, default: false },
    createdAt: { type: Date, default: Date.now }
});

const ticketSchema = new mongoose.Schema({
    userId: { type: mongoose.Schema.Types.ObjectId, ref: 'User', required: true },
    ticketRef: { type: String, required: true },
    category: { type: String, default: 'GENERAL' },
    subject: { type: String, required: true },
    message: { type: String, required: true },
    adminReply: { type: String, default: '' },
    status: { type: String, enum: ['OPEN', 'RESOLVED'], default: 'OPEN' },
    createdAt: { type: Date, default: Date.now }
});

const couponSchema = new mongoose.Schema({
    code: { type: String, required: true, unique: true, uppercase: true, trim: true, index: true },
    amount: { type: Number, required: true, min: 0.01 },
    status: { type: String, enum: ['ACTIVE', 'REDEEMED', 'REVOKED', 'EXPIRED'], default: 'ACTIVE', index: true },
    expiresAt: { type: Date, default: null },
    createdBy: { type: String, required: true },
    redeemedBy: { type: mongoose.Schema.Types.ObjectId, ref: 'User', default: null },
    redeemedAt: { type: Date, default: null },
    transactionId: { type: mongoose.Schema.Types.ObjectId, ref: 'Transaction', default: null },
    createdAt: { type: Date, default: Date.now }
});

const vendorSchema = new mongoose.Schema({
    name: { type: String, required: true, trim: true, maxlength: 80 },
    telegramLink: { type: String, required: true, trim: true },
    isActive: { type: Boolean, default: true, index: true },
    createdAt: { type: Date, default: Date.now },
    updatedAt: { type: Date, default: Date.now }
});

const User = mongoose.model('User', userSchema);
const PendingRegistration = mongoose.model('PendingRegistration', pendingRegistrationSchema);
const PackagePlan = mongoose.model('PackagePlan', packagePlanSchema);
const SystemSetting = mongoose.model('SystemSetting', systemSettingSchema);
const WeeklyClaim = mongoose.model('WeeklyClaim', weeklyClaimSchema);
const ActivePackage = mongoose.model('ActivePackage', activePackageSchema);
const Transaction = mongoose.model('Transaction', transactionSchema);
const ManualCreditAudit = mongoose.model('ManualCreditAudit', manualCreditAuditSchema);
const AdminAuditLog = mongoose.model('AdminAuditLog', adminAuditLogSchema);
const Notification = mongoose.model('Notification', notificationSchema);
const Ticket = mongoose.model('Ticket', ticketSchema);
const Coupon = mongoose.model('Coupon', couponSchema);
const Vendor = mongoose.model('Vendor', vendorSchema);

async function logAdminAction(req, { action, targetUserId = null, details }, session = null) {
    try {
        await createDoc(
            AdminAuditLog,
            {
                adminIdentifier: req.adminUsername || 'ADMIN',
                adminRole: req.role || 'ADMIN',
                action,
                targetUserId,
                details: String(details || '').slice(0, 1000),
                ipAddress: String(req.ip || '')
            },
            session
        );
    } catch (err) {
        console.error('Failed to write AdminAuditLog:', err);
    }
}

// ==========================================
// 2. SEED & SYNC PACKAGES & SETTINGS
// ==========================================

async function migrateUserRoles() {
    try {
        await User.updateMany(
            { role: { $exists: false } },
            { $set: { role: 'USER', status: 'ACTIVE' } }
        );
        await User.updateMany(
            { tokenVersion: { $exists: false } },
            { $set: { tokenVersion: 0 } }
        );
        console.log('User roles, statuses, and token versions migrated successfully.');
    } catch (err) {
        console.error('Migration error:', err);
    }
}

async function seedPackages() {
    try {
        const indexes = await PackagePlan.collection.indexes().catch(() => []);
        if (indexes.some(idx => idx.name === 'price_1')) {
            await PackagePlan.collection.dropIndex('price_1').catch(() => { });
        }

        await PackagePlan.updateMany({ category: { $exists: false } }, { $set: { category: 'STANDARD' } });

        const existingStandardCount = await PackagePlan.countDocuments({ category: 'STANDARD' });
        if (existingStandardCount === 0) {
            const standardPlans = [
                { category: 'STANDARD', name: '$8 Package', price: 8, dailyIncome: 2, durationDays: 5, totalPayout: 10, purchaseLimit: 1, isLocked: false, totalSlots: 0, slotsClaimed: 0 },
                { category: 'STANDARD', name: '$10 Package', price: 10, dailyIncome: 3, durationDays: 5, totalPayout: 15, purchaseLimit: 1, isLocked: false, totalSlots: 0, slotsClaimed: 0 },
                { category: 'STANDARD', name: '$30 Package', price: 30, dailyIncome: 5, durationDays: 10, totalPayout: 50, purchaseLimit: 2, isLocked: false, totalSlots: 0, slotsClaimed: 0 },
                { category: 'STANDARD', name: '$50 Package', price: 50, dailyIncome: 8, durationDays: 10, totalPayout: 80, purchaseLimit: 2, isLocked: false, totalSlots: 0, slotsClaimed: 0 },
                { category: 'STANDARD', name: '$80 Package', price: 80, dailyIncome: 10, durationDays: 10, totalPayout: 100, purchaseLimit: 2, isLocked: false, totalSlots: 0, slotsClaimed: 0 },
                { category: 'STANDARD', name: '$100 Package', price: 100, dailyIncome: 15, durationDays: 10, totalPayout: 150, purchaseLimit: 2, isLocked: false, totalSlots: 0, slotsClaimed: 0 },
                { category: 'STANDARD', name: '$200 Package', price: 200, dailyIncome: 5, durationDays: 90, totalPayout: 450, purchaseLimit: 1, isLocked: true, totalSlots: 0, slotsClaimed: 0 },
                { category: 'STANDARD', name: '$300 Package', price: 300, dailyIncome: 10, durationDays: 90, totalPayout: 900, purchaseLimit: 1, isLocked: true, totalSlots: 0, slotsClaimed: 0 }
            ];
            await PackagePlan.insertMany(standardPlans);
        }

        const existingHotCount = await PackagePlan.countDocuments({ category: 'HOT' });
        if (existingHotCount === 0) {
            const hotPlans = [
                { category: 'HOT', name: '$30 Package', price: 30, dailyIncome: 10, durationDays: 4, totalPayout: 40, purchaseLimit: 1, isLocked: false, totalSlots: 25, slotsClaimed: 0 },
                { category: 'HOT', name: '$50 Package', price: 50, dailyIncome: 11, durationDays: 7, totalPayout: 77, purchaseLimit: 1, isLocked: false, totalSlots: 20, slotsClaimed: 0 },
                { category: 'HOT', name: '$100 Package', price: 100, dailyIncome: 15, durationDays: 15, totalPayout: 225, purchaseLimit: 1, isLocked: false, totalSlots: 15, slotsClaimed: 0 },
                { category: 'HOT', name: '$200 Package', price: 200, dailyIncome: 20, durationDays: 20, totalPayout: 400, purchaseLimit: 1, isLocked: false, totalSlots: 10, slotsClaimed: 0 }
            ];
            await PackagePlan.insertMany(hotPlans);
        }

        console.log('LTRIX Standard and Sunday HOT packages synced.');
    } catch (err) {
        console.error('Seed error:', err);
    }
}

async function ensureSystemSettings() {
    let settings = await SystemSetting.findOne({ key: 'GLOBAL_CONFIG' });
    if (!settings) {
        settings = await SystemSetting.create({
            key: 'GLOBAL_CONFIG',
            forceHotWindowOpen: false,
            verifiedPromotionalBudget: 5000,
            businessRegistrationNo: 'LTRIX-GLOBAL-RC-20268841',
            referralsEnabled: true,
            referralCommissionPercent: 6,
            weeklyRewardsEnabled: true,
            builderTierName: 'Builder',
            builderRewardAmount: 15,
            builderRequiredReferrals: 5,
            leaderTierName: 'Leader',
            leaderRewardAmount: 40,
            leaderRequiredReferrals: 10,
            communityPopupEnabled: true,
            whatsappEnabled: true,
            whatsappLink: 'https://chat.whatsapp.com/example',
            telegramEnabled: true,
            telegramLink: 'https://t.me/example',
            usdtEnabled: true,
            usdtBep20Address: '0x71C0000000000000000000000000000000008841',
            usdtConfirmations: 12,
            nairaDepositEnabled: true,
            nairaExchangeRate: 1500,
            nairaBankInstructions: 'Include your LTRIX Deposit Reference in the bank transfer narration.',
            nairaBankName: 'Moniepoint MFB',
            nairaBankAccountNumber: '8012345678',
            nairaBankAccountName: 'LTRIX DIGITAL SERVICES',
            nairaBankAccounts: [{
                bankName: 'Moniepoint MFB',
                accountNumber: '8012345678',
                accountName: 'LTRIX DIGITAL SERVICES',
                isActive: true
            }]
        });
    } else {
        let modified = false;

        if (!settings.nairaBankAccounts || settings.nairaBankAccounts.length === 0) {
            if (settings.nairaBankName) {
                settings.nairaBankAccounts = [{
                    bankName: settings.nairaBankName,
                    accountNumber: settings.nairaBankAccountNumber || '8012345678',
                    accountName: settings.nairaBankAccountName || 'LTRIX DIGITAL SERVICES',
                    isActive: true
                }];
            } else {
                settings.nairaBankAccounts = [{
                    bankName: 'Moniepoint MFB',
                    accountNumber: '8012345678',
                    accountName: 'LTRIX DIGITAL SERVICES',
                    isActive: true
                }];
            }
            modified = true;
        }

        const primaryBank = settings.nairaBankAccounts.find(b => b.isActive) || settings.nairaBankAccounts[0];
        if (primaryBank && (!settings.nairaBankName || !settings.nairaBankAccountNumber || !settings.nairaBankAccountName)) {
            settings.nairaBankName = primaryBank.bankName;
            settings.nairaBankAccountNumber = primaryBank.accountNumber;
            settings.nairaBankAccountName = primaryBank.accountName;
            modified = true;
        }

        if (settings.referralsEnabled === undefined) { settings.referralsEnabled = true; modified = true; }
        if (settings.referralCommissionPercent === undefined) { settings.referralCommissionPercent = 6; modified = true; }
        if (settings.weeklyRewardsEnabled === undefined) { settings.weeklyRewardsEnabled = true; modified = true; }
        if (!settings.builderTierName) { settings.builderTierName = 'Builder'; modified = true; }
        if (settings.builderRewardAmount === undefined) { settings.builderRewardAmount = 15; modified = true; }
        if (settings.builderRequiredReferrals === undefined) { settings.builderRequiredReferrals = 5; modified = true; }
        if (!settings.leaderTierName) { settings.leaderTierName = 'Leader'; modified = true; }
        if (settings.leaderRewardAmount === undefined) { settings.leaderRewardAmount = 40; modified = true; }
        if (settings.leaderRequiredReferrals === undefined) { settings.leaderRequiredReferrals = 10; modified = true; }

        if (settings.communityPopupEnabled === undefined) { settings.communityPopupEnabled = true; modified = true; }
        if (settings.whatsappEnabled === undefined) { settings.whatsappEnabled = true; modified = true; }
        if (settings.telegramEnabled === undefined) { settings.telegramEnabled = true; modified = true; }
        if (settings.whatsappLink === undefined) { settings.whatsappLink = 'https://chat.whatsapp.com/example'; modified = true; }
        if (settings.telegramLink === undefined) { settings.telegramLink = 'https://t.me/example'; modified = true; }

        if (settings.nairaExchangeRate === undefined) { settings.nairaExchangeRate = 1500; modified = true; }
        if (settings.usdtBep20Address === undefined) { settings.usdtBep20Address = '0x71C0000000000000000000000000000000008841'; modified = true; }
        if (settings.usdtEnabled === undefined) { settings.usdtEnabled = true; modified = true; }
        if (settings.nairaDepositEnabled === undefined) { settings.nairaDepositEnabled = true; modified = true; }

        if (modified) await settings.save();
    }
    return settings;
}

function getCurrentWeekContext() {
    const now = new Date();
    const day = now.getUTCDay();
    const diffToMonday = day === 0 ? -6 : 1 - day;
    const startOfWeek = new Date(Date.UTC(now.getUTCFullYear(), now.getUTCMonth(), now.getUTCDate() + diffToMonday, 0, 0, 0));
    const endOfWeek = new Date(startOfWeek.getTime() + 7 * 24 * 60 * 60 * 1000 - 1);

    const oneJan = new Date(Date.UTC(startOfWeek.getUTCFullYear(), 0, 1));
    const weekNumber = Math.ceil((((startOfWeek - oneJan) / 86400000) + oneJan.getUTCDay() + 1) / 7);
    const weekKey = `${startOfWeek.getUTCFullYear()}-W${String(weekNumber).padStart(2, '0')}`;

    return { startOfWeek, endOfWeek, weekKey };
}

function getStartOfUtcDay(date = new Date()) {
    return new Date(Date.UTC(date.getUTCFullYear(), date.getUTCMonth(), date.getUTCDate(), 0, 0, 0, 0));
}

async function getHotWindowStatus() {
    const settings = await ensureSystemSettings();
    const forceOpen = settings ? settings.forceHotWindowOpen : false;

    const now = new Date();
    const watTime = new Date(now.getTime() + (60 * 60 * 1000));
    const day = watTime.getUTCDay();
    const hour = watTime.getUTCHours();

    const isScheduledSundayWindow = (day === 0 && hour >= 9 && hour < 12);
    return {
        isOpen: forceOpen || isScheduledSundayWindow,
        isScheduledSundayWindow,
        forceHotWindowOpen: forceOpen,
        verifiedPromotionalBudget: settings ? settings.verifiedPromotionalBudget : 5000
    };
}

// ==========================================
// 3. AUTHENTICATION MIDDLEWARE (HttpOnly Cookies + tokenVersion)
// ==========================================
async function auth(req, res, next) {
    const token = extractAuthToken(req);
    if (!token) return res.status(401).json({ error: 'Authentication required' });
    try {
        const decoded = verifyAuthJwt(token);

        if (decoded.role === 'SUPERADMIN' || !decoded.userId) {
            return res.status(403).json({ error: 'Admin account cannot access member dashboard' });
        }

        const user = await User.findById(decoded.userId);
        if (!user) {
            clearAuthCookie(req, res);
            return res.status(401).json({ error: 'User not found' });
        }

        if (user.status === 'SUSPENDED') {
            clearAuthCookie(req, res);
            return res.status(403).json({ error: 'Your account has been suspended.' });
        }

        const expectedVersion = user.tokenVersion || 0;
        if ((decoded.tv ?? 0) !== expectedVersion) {
            clearAuthCookie(req, res);
            return res.status(401).json({ error: 'Session expired. Please log in again.' });
        }

        req.userId = user._id;
        req.role = user.role;
        next();
    } catch (_) {
        clearAuthCookie(req, res);
        return res.status(401).json({ error: 'Invalid or expired token' });
    }
}

async function adminAuth(req, res, next) {
    const token = extractAuthToken(req);
    if (!token) return res.status(401).json({ error: 'Admin authentication required' });
    try {
        const decoded = verifyAuthJwt(token);

        if (decoded.role === 'SUPERADMIN') {
            if (!process.env.ADMIN_USERNAME || !process.env.ADMIN_PASSWORD) {
                clearAuthCookie(req, res);
                return res.status(401).json({ error: 'Invalid or expired admin token' });
            }
            if (!decoded.pwdSig || !safeCompare(decoded.pwdSig, getSuperAdminPasswordSig())) {
                clearAuthCookie(req, res);
                return res.status(401).json({ error: 'Admin session expired. Please log in again.' });
            }
            req.adminUsername = decoded.adminUsername || process.env.ADMIN_USERNAME;
            req.role = 'SUPERADMIN';
            return next();
        }

        if (!decoded.userId) {
            return res.status(403).json({ error: 'Admin access denied' });
        }

        const user = await User.findById(decoded.userId);
        if (!user || user.status === 'SUSPENDED' || (user.role !== 'ADMIN' && user.role !== 'SUPERADMIN')) {
            return res.status(403).json({ error: 'Admin access denied' });
        }

        const expectedVersion = user.tokenVersion || 0;
        if ((decoded.tv ?? 0) !== expectedVersion) {
            clearAuthCookie(req, res);
            return res.status(401).json({ error: 'Session expired. Please log in again.' });
        }

        req.userId = user._id;
        req.adminUsername = user.username || user.email || 'ADMIN';
        req.role = user.role;
        next();
    } catch (_) {
        clearAuthCookie(req, res);
        return res.status(401).json({ error: 'Invalid or expired admin token' });
    }
}

function superAdminAuth(req, res, next) {
    const token = extractAuthToken(req);
    if (!token) return res.status(401).json({ error: 'Super Admin authentication required' });
    try {
        const decoded = verifyAuthJwt(token);
        if (decoded.role !== 'SUPERADMIN') {
            return res.status(403).json({ error: 'Super Admin access denied' });
        }
        if (!process.env.ADMIN_USERNAME || !process.env.ADMIN_PASSWORD) {
            clearAuthCookie(req, res);
            return res.status(401).json({ error: 'Invalid or expired admin token' });
        }
        if (!decoded.pwdSig || !safeCompare(decoded.pwdSig, getSuperAdminPasswordSig())) {
            clearAuthCookie(req, res);
            return res.status(401).json({ error: 'Admin session expired. Please log in again.' });
        }
        req.adminUsername = decoded.adminUsername || process.env.ADMIN_USERNAME;
        req.role = 'SUPERADMIN';
        next();
    } catch (_) {
        clearAuthCookie(req, res);
        return res.status(401).json({ error: 'Invalid or expired admin token' });
    }
}

// ==========================================
// 4. UNIFIED AUTH & MEMBER API ROUTES
// ==========================================

app.get('/api/auth/session', async (req, res) => {
    const token = extractAuthToken(req);
    if (!token) {
        return res.json({ authenticated: false });
    }

    try {
        const decoded = verifyAuthJwt(token);

        if (decoded.role === 'SUPERADMIN') {
            if (
                !process.env.ADMIN_USERNAME ||
                !process.env.ADMIN_PASSWORD ||
                !decoded.pwdSig ||
                !safeCompare(decoded.pwdSig, getSuperAdminPasswordSig())
            ) {
                clearAuthCookie(req, res);
                return res.json({ authenticated: false });
            }
            return res.json({
                authenticated: true,
                role: 'SUPERADMIN',
                username: decoded.adminUsername || process.env.ADMIN_USERNAME
            });
        }

        if (!decoded.userId) {
            clearAuthCookie(req, res);
            return res.json({ authenticated: false });
        }

        const user = await User.findById(decoded.userId).select('username role status tokenVersion');
        if (!user || user.status === 'SUSPENDED' || (decoded.tv ?? 0) !== (user.tokenVersion || 0)) {
            clearAuthCookie(req, res);
            return res.json({ authenticated: false });
        }

        return res.json({
            authenticated: true,
            role: user.role,
            username: user.username
        });
    } catch (_) {
        clearAuthCookie(req, res);
        return res.json({ authenticated: false });
    }
});

app.post('/api/auth/logout', (req, res) => {
    clearAuthCookie(req, res);
    res.json({ message: 'Logged out successfully.' });
});

app.post('/api/auth/register', registerLimiter, async (req, res) => {
    try {
        const { username, email, phone, password, referralCode } = req.body;
        if (!username || !email || !password) {
            return res.status(400).json({ error: 'Username, email, and password are required' });
        }

        const cleanUsername = String(username).trim();
        if (!/^[a-zA-Z0-9_-]{3,20}$/.test(cleanUsername)) {
            return res.status(400).json({
                error: 'Username must be 3-20 characters and contain only letters, numbers, underscores, or hyphens.'
            });
        }

        const cleanEmail = String(email).toLowerCase().trim();
        if (!isValidGmailAddress(cleanEmail)) {
            return res.status(400).json({ error: 'Only @gmail.com email addresses are accepted on this platform.' });
        }

        const rawPassword = String(password);
        if (rawPassword.length < 8 || rawPassword.length > 128) {
            return res.status(400).json({ error: 'Password must be between 8 and 128 characters long.' });
        }

        const expectedAdmin = String(process.env.ADMIN_USERNAME || '').trim().toLowerCase();
        if (expectedAdmin && (cleanUsername.toLowerCase() === expectedAdmin || cleanEmail === expectedAdmin)) {
            return res.status(400).json({ error: 'This identifier is reserved' });
        }

        const existing = await User.findOne({
            $or: [{ email: cleanEmail }, { username: cleanUsername }]
        });
        if (existing) return res.status(400).json({ error: 'Username or email already in use' });

        const passwordHash = await bcrypt.hash(rawPassword, 12);
        const otp = String(crypto.randomInt(100000, 1000000));
        const otpHash = crypto.createHash('sha256').update(otp).digest('hex');
        const expiresAt = new Date(Date.now() + 15 * 60 * 1000);

        await PendingRegistration.findOneAndUpdate(
            { email: cleanEmail },
            {
                $set: {
                    username: cleanUsername,
                    email: cleanEmail,
                    phone: phone ? String(phone).trim().slice(0, 30) : '',
                    passwordHash,
                    referralCode: referralCode ? String(referralCode).trim().toUpperCase() : '',
                    otpHash,
                    attempts: 0,
                    expiresAt
                }
            },
            { upsert: true, new: true }
        );

        const safeUsername = escapeHtml(cleanUsername);
        const emailHtml = `
            <div style="font-family: Arial, sans-serif; max-width: 480px; margin: 0 auto; background: #0f172a; color: #f8fafc; padding: 24px; border-radius: 12px; border: 1px solid #1e293b;">
                <h2 style="color: #34d399; margin-top: 0;">💎 Verify Your LTRIX Email</h2>
                <p style="color: #cbd5e1; font-size: 14px;">Hello <strong>${safeUsername}</strong>,</p>
                <p style="color: #cbd5e1; font-size: 14px;">Enter the 6-digit verification code below to complete your LTRIX registration. This code expires in <strong>15 minutes</strong>:</p>
                <div style="background: #020617; border: 1px solid #10b981; border-radius: 8px; padding: 16px; text-align: center; margin: 20px 0;">
                    <span style="font-size: 28px; font-weight: bold; letter-spacing: 6px; color: #34d399; font-family: monospace;">${otp}</span>
                </div>
                <p style="color: #94a3b8; font-size: 12px;">If you did not request this signup, you can safely ignore this email.</p>
            </div>
        `;

        await sendResendEmail({
            to: cleanEmail,
            subject: 'LTRIX Email Verification Code',
            html: emailHtml
        });

        res.json({
            requiresVerification: true,
            email: cleanEmail,
            message: `A 6-digit verification code has been sent to ${cleanEmail}.`
        });
    } catch (err) {
        console.error('Register OTP Error:', err.response?.data || err.message);
        return res.status(500).json({
            error: 'Unable to send verification email right now. Please try again later.'
        });
    }
});

app.post('/api/auth/verify-signup', signupVerifyLimiter, async (req, res) => {
    try {
        const cleanEmail = String(req.body.email || '').toLowerCase().trim();
        const otp = String(req.body.otp || '').trim();

        if (!cleanEmail || !otp) {
            return res.status(400).json({ error: 'Email and 6-digit verification code are required.' });
        }

        const pending = await PendingRegistration.findOne({
            email: cleanEmail,
            expiresAt: { $gt: new Date() }
        });

        if (!pending) {
            return res.status(400).json({ error: 'Verification code expired or not found. Please register again.' });
        }

        const otpHash = crypto.createHash('sha256').update(otp).digest('hex');
        if (!safeCompare(otpHash, pending.otpHash)) {
            pending.attempts = (pending.attempts || 0) + 1;
            if (pending.attempts >= 5) {
                await PendingRegistration.deleteOne({ _id: pending._id });
                return res.status(400).json({ error: 'Too many invalid attempts. Please register again.' });
            }
            await pending.save();
            return res.status(400).json({ error: 'Invalid 6-digit verification code.' });
        }

        const existing = await User.findOne({
            $or: [{ email: pending.email }, { username: pending.username }]
        });
        if (existing) {
            await PendingRegistration.deleteOne({ _id: pending._id });
            return res.status(400).json({ error: 'Username or email is already in use.' });
        }

        let referrer = null;
        if (pending.referralCode) {
            referrer = await User.findOne({ referralCode: pending.referralCode });
        }

        const cleanUser = pending.username.toUpperCase().replace(/[^A-Z0-9]/g, '').slice(0, 5);
        const myRefCode = `LTRIX-${cleanUser}${crypto.randomInt(100, 1000)}`;

        const user = await User.create({
            username: pending.username,
            email: pending.email,
            phone: pending.phone,
            passwordHash: pending.passwordHash,
            tokenVersion: 0,
            referralCode: myRefCode,
            referredBy: referrer ? referrer._id : null,
            role: 'USER',
            status: 'ACTIVE'
        });

        await PendingRegistration.deleteOne({ _id: pending._id });

        await Notification.create({
            userId: user._id,
            title: 'Welcome to LTRIX',
            message: `Your email is verified and your LTRIX account is active. Your unique referral code is ${myRefCode}.`
        });

        if (referrer) {
            const settings = await ensureSystemSettings();
            const refPct = Number(settings.referralCommissionPercent ?? 6);
            const refNote = settings.referralsEnabled !== false && refPct > 0
                ? ` You will earn ${refPct}% when they activate a package.`
                : '';
            await Notification.create({
                userId: referrer._id,
                title: 'New Member Joined via Your Referral!',
                message: `${user.username} registered using your referral code (${referrer.referralCode}).${refNote}`
            });
        }

        const token = signAuthJwt({ userId: user._id, role: user.role, tv: user.tokenVersion }, '7d');
        setAuthCookie(req, res, token, 7 * 24 * 60 * 60);
        res.json({ role: user.role, username: user.username });
    } catch (err) {
        if (err && err.code === 11000) {
            return res.status(400).json({ error: 'Username or email already in use' });
        }
        return handleRouteError(res, err, 'VERIFY_SIGNUP');
    }
});

app.post('/api/auth/resend-signup-otp', signupVerifyLimiter, async (req, res) => {
    try {
        const cleanEmail = String(req.body.email || '').toLowerCase().trim();
        if (!cleanEmail) {
            return res.status(400).json({ error: 'Email address is required.' });
        }

        const pending = await PendingRegistration.findOne({
            email: cleanEmail,
            expiresAt: { $gt: new Date() }
        });

        if (!pending) {
            return res.status(400).json({ error: 'No pending registration found. Please submit the signup form again.' });
        }

        const otp = String(crypto.randomInt(100000, 1000000));
        pending.otpHash = crypto.createHash('sha256').update(otp).digest('hex');
        pending.attempts = 0;
        pending.expiresAt = new Date(Date.now() + 15 * 60 * 1000);
        await pending.save();

        const safeUsername = escapeHtml(pending.username);
        const emailHtml = `
            <div style="font-family: Arial, sans-serif; max-width: 480px; margin: 0 auto; background: #0f172a; color: #f8fafc; padding: 24px; border-radius: 12px; border: 1px solid #1e293b;">
                <h2 style="color: #34d399; margin-top: 0;">💎 New LTRIX Verification Code</h2>
                <p style="color: #cbd5e1; font-size: 14px;">Hello <strong>${safeUsername}</strong>,</p>
                <p style="color: #cbd5e1; font-size: 14px;">Here is your new 6-digit verification code. It expires in <strong>15 minutes</strong>:</p>
                <div style="background: #020617; border: 1px solid #10b981; border-radius: 8px; padding: 16px; text-align: center; margin: 20px 0;">
                    <span style="font-size: 28px; font-weight: bold; letter-spacing: 6px; color: #34d399; font-family: monospace;">${otp}</span>
                </div>
            </div>
        `;

        await sendResendEmail({
            to: pending.email,
            subject: 'LTRIX Email Verification Code (Resent)',
            html: emailHtml
        });

        res.json({ message: `A new 6-digit code has been sent to ${pending.email}.` });
    } catch (err) {
        console.error('Resend Signup OTP Error:', err.response?.data || err.message);
        return res.status(500).json({ error: 'Unable to resend verification email right now.' });
    }
});

app.post('/api/auth/login', loginLimiter, async (req, res) => {
    try {
        const { identifier, email, password } = req.body;
        const loginInput = String(identifier || email || '').trim();
        if (!loginInput || !password) {
            return res.status(400).json({ error: 'Login ID/Email and password are required' });
        }

        const expectedAdminUsername = process.env.ADMIN_USERNAME ? String(process.env.ADMIN_USERNAME).trim() : '';
        const expectedAdminPassword = process.env.ADMIN_PASSWORD ? String(process.env.ADMIN_PASSWORD) : '';

        if (
            expectedAdminUsername &&
            expectedAdminPassword &&
            safeCompare(loginInput, expectedAdminUsername) &&
            safeCompare(String(password), expectedAdminPassword)
        ) {
            const token = signAuthJwt(
                {
                    role: 'SUPERADMIN',
                    adminUsername: expectedAdminUsername,
                    pwdSig: getSuperAdminPasswordSig()
                },
                '12h'
            );
            setAuthCookie(req, res, token, 12 * 60 * 60);
            return res.json({ role: 'SUPERADMIN', username: expectedAdminUsername });
        }

        if (loginInput.includes('@') && !isValidGmailAddress(loginInput)) {
            return res.status(400).json({ error: 'Only @gmail.com email addresses are accepted on this platform.' });
        }

        const user = await User.findOne({
            $or: [
                { email: loginInput.toLowerCase() },
                { username: loginInput },
                { phone: loginInput }
            ]
        });

        if (!user) return res.status(400).json({ error: 'Invalid credentials' });

        if (user.status === 'SUSPENDED') {
            return res.status(403).json({ error: 'Your account has been suspended.' });
        }

        const valid = await bcrypt.compare(String(password), user.passwordHash);
        if (!valid) return res.status(400).json({ error: 'Invalid credentials' });

        const token = signAuthJwt(
            { userId: user._id, role: user.role, tv: user.tokenVersion || 0 },
            '7d'
        );
        setAuthCookie(req, res, token, 7 * 24 * 60 * 60);
        res.json({ role: user.role, username: user.username });
    } catch (err) {
        return handleRouteError(res, err, 'LOGIN');
    }
});

app.post('/api/auth/forgot-password', passwordResetLimiter, async (req, res) => {
    const genericSuccessMessage = 'If an account matching that Email or Username exists, a 6-digit verification code has been sent to the registered email address.';

    try {
        const identifier = String(req.body.identifier || '').trim();
        if (!identifier) {
            return res.status(400).json({ error: 'Please enter your registered Email or Username.' });
        }

        if (identifier.includes('@') && !isValidGmailAddress(identifier)) {
            return res.status(400).json({ error: 'Only @gmail.com email addresses are accepted on this platform.' });
        }

        const user = await User.findOne({
            $or: [
                { email: identifier.toLowerCase() },
                { username: identifier }
            ]
        });

        if (!user || user.status === 'SUSPENDED') {
            return res.json({ message: genericSuccessMessage });
        }

        const otp = String(crypto.randomInt(100000, 1000000));
        const otpHash = crypto.createHash('sha256').update(otp).digest('hex');

        user.resetPasswordOtpHash = otpHash;
        user.resetPasswordExpires = new Date(Date.now() + 15 * 60 * 1000);
        user.resetPasswordAttempts = 0;
        await user.save();

        const safeUsername = escapeHtml(user.username);
        const emailHtml = `
            <div style="font-family: Arial, sans-serif; max-width: 480px; margin: 0 auto; background: #0f172a; color: #f8fafc; padding: 24px; border-radius: 12px; border: 1px solid #1e293b;">
                <h2 style="color: #34d399; margin-top: 0;">💎 LTRIX Password Reset</h2>
                <p style="color: #cbd5e1; font-size: 14px;">Hello <strong>${safeUsername}</strong>,</p>
                <p style="color: #cbd5e1; font-size: 14px;">Use the 6-digit verification code below to reset your LTRIX account password. This code expires in <strong>15 minutes</strong>:</p>
                <div style="background: #020617; border: 1px solid #10b981; border-radius: 8px; padding: 16px; text-align: center; margin: 20px 0;">
                    <span style="font-size: 28px; font-weight: bold; letter-spacing: 6px; color: #34d399; font-family: monospace;">${otp}</span>
                </div>
                <p style="color: #94a3b8; font-size: 12px;">If you did not request this password reset, you can safely ignore this email.</p>
            </div>
        `;

        await sendResendEmail({
            to: user.email,
            subject: 'LTRIX Password Reset Verification Code',
            html: emailHtml
        });

        return res.json({ message: genericSuccessMessage });
    } catch (err) {
        console.error('Forgot Password Error:', err.response?.data || err.message);
        return res.status(500).json({
            error: 'Unable to send reset email right now. Please try again later.'
        });
    }
});

app.post('/api/auth/reset-password', passwordResetLimiter, async (req, res) => {
    try {
        const identifier = String(req.body.identifier || '').trim();
        const otp = String(req.body.otp || '').trim();
        const newPassword = String(req.body.newPassword || '');

        if (!identifier || !otp || !newPassword) {
            return res.status(400).json({ error: 'All fields (Account, 6-digit OTP, and New Password) are required.' });
        }

        if (identifier.includes('@') && !isValidGmailAddress(identifier)) {
            return res.status(400).json({ error: 'Only @gmail.com email addresses are accepted on this platform.' });
        }

        if (newPassword.length < 8 || newPassword.length > 128) {
            return res.status(400).json({ error: 'New password must be between 8 and 128 characters long.' });
        }

        const user = await User.findOne({
            $or: [
                { email: identifier.toLowerCase() },
                { username: identifier }
            ],
            resetPasswordOtpHash: { $ne: null },
            resetPasswordExpires: { $gt: new Date() }
        });

        if (!user) {
            return res.status(400).json({ error: 'Invalid or expired 6-digit reset code.' });
        }

        const otpHash = crypto.createHash('sha256').update(otp).digest('hex');
        if (!safeCompare(otpHash, user.resetPasswordOtpHash)) {
            user.resetPasswordAttempts = (user.resetPasswordAttempts || 0) + 1;
            if (user.resetPasswordAttempts >= 5) {
                user.resetPasswordOtpHash = null;
                user.resetPasswordExpires = null;
                user.resetPasswordAttempts = 0;
            }
            await user.save();
            return res.status(400).json({ error: 'Invalid or expired 6-digit reset code.' });
        }

        user.passwordHash = await bcrypt.hash(newPassword, 12);
        user.tokenVersion = (user.tokenVersion || 0) + 1;
        user.resetPasswordOtpHash = null;
        user.resetPasswordExpires = null;
        user.resetPasswordAttempts = 0;
        await user.save();

        clearAuthCookie(req, res);

        await Notification.create({
            userId: user._id,
            title: '🔐 Password Reset Successful',
            message: 'Your LTRIX account password was recently reset via email verification. All previous sessions were signed out.'
        });

        res.json({ message: 'Password reset successful! You can now log in with your new password.' });
    } catch (err) {
        return handleRouteError(res, err, 'RESET_PASSWORD');
    }
});

// Public Endpoint for Landing Page Activity Cards
app.get('/api/public/platform-stats', async (req, res) => {
    try {
        const totalMembersCount = await User.countDocuments();

        const recentWithdrawals = await Transaction.find({ type: 'WITHDRAWAL', status: 'COMPLETED' })
            .sort({ createdAt: -1 })
            .limit(3)
            .populate('userId', 'username');

        const recentPayouts = recentWithdrawals.map(w => ({
            username: w.userId ? w.userId.username : 'Member',
            amount: w.amount,
            time: w.createdAt
        }));

        res.json({
            totalMembersCount,
            recentPayouts
        });
    } catch (err) {
        return handleRouteError(res, err, 'PUBLIC_STATS');
    }
});

// Get Member Dashboard
app.get('/api/dashboard', auth, async (req, res) => {
    try {
        const user = await User.findById(req.userId).select('-passwordHash -resetPasswordOtpHash -resetPasswordExpires -resetPasswordAttempts');
        if (!user) return res.status(404).json({ error: 'User not found' });

        const settings = await ensureSystemSettings();
        const standardPlans = await PackagePlan.find({ category: 'STANDARD' }).sort({ price: 1 });
        const hotPlans = await PackagePlan.find({ category: 'HOT' }).sort({ price: 1 });
        const hotWindow = await getHotWindowStatus();

        const thirtyMinsAgo = new Date(Date.now() - 30 * 60 * 1000);
        await Transaction.updateMany(
            { userId: req.userId, type: 'DEPOSIT', isUsdtDeposit: true, status: 'PENDING', createdAt: { $lt: thirtyMinsAgo } },
            { $set: { status: 'REJECTED', description: 'USDT BEP20 Deposit Request auto-expired (30m timeout)' } }
        );

        const activePackages = await ActivePackage.find({ userId: req.userId }).sort({ purchasedAt: -1 });
        const transactions = await Transaction.find({ userId: req.userId }).sort({ createdAt: -1 }).limit(100);
        const notifications = await Notification.find({ userId: req.userId }).sort({ createdAt: -1 }).limit(30);
        const tickets = await Ticket.find({ userId: req.userId }).sort({ createdAt: -1 });
        const activeVendors = await Vendor.find({ isActive: true })
            .sort({ createdAt: 1 })
            .select('_id name telegramLink');

        const pendingUsdtDeposit = await Transaction.findOne({
            userId: req.userId,
            type: 'DEPOSIT',
            isUsdtDeposit: true,
            status: 'PENDING'
        });

        const pendingNairaDeposit = await Transaction.findOne({
            userId: req.userId,
            type: 'DEPOSIT',
            isNairaDeposit: true,
            status: { $in: ['PENDING', 'PROCESSING'] }
        });

        const startOfTodayUtc = getStartOfUtcDay();
        const nextWithdrawalResetAt = new Date(startOfTodayUtc.getTime() + 24 * 60 * 60 * 1000);
        const todayWithdrawal = await Transaction.findOne({
            userId: req.userId,
            type: 'WITHDRAWAL',
            status: { $in: ['PENDING', 'PROCESSING', 'COMPLETED'] },
            createdAt: { $gte: startOfTodayUtc }
        }).sort({ createdAt: -1 });
        const withdrawalLimitReached = !!todayWithdrawal;

        const rawReferrals = await User.find({ referredBy: req.userId }).select('username createdAt').sort({ createdAt: -1 });
        const referralIds = rawReferrals.map(r => r._id);
        const [referralPackages, referralBonusTxs] = await Promise.all([
            ActivePackage.find({ userId: { $in: referralIds } }),
            Transaction.find({ userId: req.userId, type: 'REFERRAL_BONUS', relatedUserId: { $in: referralIds } }).select('relatedUserId amount')
        ]);

        const bonusByRefId = {};
        for (const tx of referralBonusTxs) {
            const key = String(tx.relatedUserId);
            bonusByRefId[key] = round2((bonusByRefId[key] || 0) + Number(tx.amount || 0));
        }

        const { startOfWeek, endOfWeek, weekKey } = getCurrentWeekContext();
        let weeklyEligibleReferralsCount = 0;

        const referrals = rawReferrals.map(ref => {
            const pkgs = referralPackages.filter(p => String(p.userId) === String(ref._id));
            const totalActivatedVolume = pkgs.reduce((s, p) => s + p.price, 0);
            const commissionGenerated = bonusByRefId[String(ref._id)] || 0;
            const isEligible = pkgs.length > 0;
            const activatedThisWeek = pkgs.some(p => p.purchasedAt >= startOfWeek && p.purchasedAt <= endOfWeek);
            if (activatedThisWeek) weeklyEligibleReferralsCount += 1;

            return {
                _id: ref._id,
                username: ref.username,
                createdAt: ref.createdAt,
                isEligible,
                packagesCount: pkgs.length,
                totalActivatedVolume,
                commissionGenerated,
                activatedThisWeek
            };
        });

        const claimsThisWeek = await WeeklyClaim.find({ userId: req.userId, weekKey });
        const builderClaimed = claimsThisWeek.some(c => c.tier === 'BUILDER_15');
        const leaderClaimed = claimsThisWeek.some(c => c.tier === 'LEADER_40');

        const totalMembersCount = await User.countDocuments();
        const totalActivePackagesCount = await ActivePackage.countDocuments({ status: 'ACTIVE' });
        const completedWithdrawals = await Transaction.find({ type: 'WITHDRAWAL', status: 'COMPLETED' });
        const totalVerifiedWithdrawalsVolume = completedWithdrawals.reduce((s, t) => s + (t.amount - t.fee), 0);

        const pendingIncome = activePackages
            .filter(p => p.status === 'ACTIVE')
            .reduce((sum, p) => sum + ((p.durationDays - p.daysCredited) * p.dailyIncome), 0);

        const primaryBank = (settings.nairaBankAccounts || []).find(b => b.isActive) || (settings.nairaBankAccounts || [])[0] || {};

        res.json({
            user,
            pendingIncome,
            withdrawalLimit: {
                dailyLimit: 1,
                usedToday: withdrawalLimitReached ? 1 : 0,
                limitReached: withdrawalLimitReached,
                resetsAt: nextWithdrawalResetAt,
                timezone: 'UTC',
                lastWithdrawalAt: todayWithdrawal ? todayWithdrawal.createdAt : null,
                lastWithdrawalStatus: todayWithdrawal ? todayWithdrawal.status : null
            },
            paymentSettings: {
                usdtEnabled: settings.usdtEnabled,
                usdtNetwork: 'BNB Smart Chain (BEP20)',
                usdtBep20Address: (pendingUsdtDeposit && pendingUsdtDeposit.expectedPlatformAddress) || settings.usdtBep20Address,
                usdtConfirmations: settings.usdtConfirmations,
                nairaDepositEnabled: settings.nairaDepositEnabled,
                nairaExchangeRate: settings.nairaExchangeRate,
                nairaBankInstructions: settings.nairaBankInstructions,
                nairaBankName: primaryBank.bankName || settings.nairaBankName || 'Unavailable',
                nairaBankAccountNumber: primaryBank.accountNumber || settings.nairaBankAccountNumber || 'Unavailable',
                nairaBankAccountName: primaryBank.accountName || settings.nairaBankAccountName || 'Unavailable'
            },
            communitySettings: {
                enabled: settings.communityPopupEnabled,
                whatsappEnabled: settings.whatsappEnabled,
                whatsappLink: settings.whatsappLink,
                telegramEnabled: settings.telegramEnabled,
                telegramLink: settings.telegramLink
            },
            referralSettings: {
                enabled: settings.referralsEnabled !== false,
                commissionPercent: Number(settings.referralCommissionPercent ?? 6)
            },
            pendingUsdtDeposit,
            pendingNairaDeposit,
            standardPlans,
            hotPlans,
            hotWindow,
            activePackages,
            transactions,
            notifications,
            referrals,
            weeklyRewards: {
                enabled: settings.weeklyRewardsEnabled !== false,
                weekKey,
                startOfWeek,
                endOfWeek,
                weeklyEligibleReferralsCount,
                builderClaimed,
                leaderClaimed,
                verifiedPromotionalBudget: settings.verifiedPromotionalBudget,
                builder: {
                    name: settings.builderTierName || 'Builder',
                    rewardAmount: Number(settings.builderRewardAmount ?? 15),
                    requiredReferrals: Math.max(1, Number(settings.builderRequiredReferrals ?? 5))
                },
                leader: {
                    name: settings.leaderTierName || 'Leader',
                    rewardAmount: Number(settings.leaderRewardAmount ?? 40),
                    requiredReferrals: Math.max(1, Number(settings.leaderRequiredReferrals ?? 10))
                }
            },
            transparency: {
                businessRegistrationNo: settings.businessRegistrationNo,
                verifiedPromotionalBudget: settings.verifiedPromotionalBudget,
                totalMembersCount,
                totalActivePackagesCount,
                totalVerifiedWithdrawalsVolume
            },
            activeVendors,
            tickets
        });
    } catch (err) {
        return handleRouteError(res, err, 'DASHBOARD');
    }
});
// ==========================================================
// 5. USDT BEP20 UNIQUE 3-DECIMAL DEPOSIT, NGN BANK & COUPON DEPOSIT
// ==========================================================

app.post('/api/wallet/usdt-deposit-request', auth, usdtRequestLimiter, async (req, res) => {
    try {
        const rawAmount = Number(req.body.amount);
        if (!Number.isFinite(rawAmount)) {
            return res.status(400).json({ error: 'Minimum deposit is $5.00 USDT.' });
        }
        const baseAmount = round2(rawAmount);

        if (!isFinite(baseAmount) || baseAmount < 5) {
            return res.status(400).json({ error: 'Minimum deposit is $5.00 USDT.' });
        }

        const settings = await ensureSystemSettings();
        if (!settings.usdtEnabled || !isValidBep20Address(settings.usdtBep20Address)) {
            return res.status(403).json({ error: 'USDT BEP20 deposits are currently unavailable.' });
        }

        const thirtyMinsAgo = new Date(Date.now() - 30 * 60 * 1000);
        await Transaction.updateMany(
            { type: 'DEPOSIT', isUsdtDeposit: true, status: 'PENDING', createdAt: { $lt: thirtyMinsAgo } },
            { $set: { status: 'REJECTED', description: 'USDT Deposit Request auto-expired' } }
        );

        const existing = await Transaction.findOne({
            userId: req.userId,
            type: 'DEPOSIT',
            isUsdtDeposit: true,
            status: 'PENDING'
        });
        if (existing) {
            return res.json({
                success: true,
                requestedAmount: existing.requestedAmount,
                exactAmount: existing.adjustedAmount,
                decimalOffset: existing.decimalOffset,
                network: 'BEP20',
                address: existing.expectedPlatformAddress || settings.usdtBep20Address,
                confirmations: settings.usdtConfirmations,
                reference: existing.reference
            });
        }

        const baseMills = Math.round(baseAmount * 1000);
        const shuffledOffsets = Array.from({ length: 100 }, (_, i) => i + 1);
        for (let i = shuffledOffsets.length - 1; i > 0; i--) {
            const j = crypto.randomInt(0, i + 1);
            [shuffledOffsets[i], shuffledOffsets[j]] = [shuffledOffsets[j], shuffledOffsets[i]];
        }

        let newTx = null;
        let chosenOffset = 0;

        for (const millOffset of shuffledOffsets) {
            const candidate = round3((baseMills + millOffset) / 1000);
            const conflict = await Transaction.exists({
                type: 'DEPOSIT',
                isUsdtDeposit: true,
                status: 'PENDING',
                adjustedAmount: candidate
            });
            if (conflict) continue;

            const offsetVal = round3(millOffset / 1000);
            const reference = `UDEP-${Date.now()}-${crypto.randomBytes(3).toString('hex').toUpperCase()}`;

            try {
                newTx = await Transaction.create({
                    userId: req.userId,
                    type: 'DEPOSIT',
                    amount: candidate,
                    requestedAmount: baseAmount,
                    adjustedAmount: candidate,
                    decimalOffset: offsetVal,
                    fee: 0,
                    netAmount: candidate,
                    paymentMethod: 'USDT_BEP20',
                    paymentCurrency: 'USDT',
                    usdtNetwork: 'BEP20',
                    expectedPlatformAddress: settings.usdtBep20Address.trim(),
                    isUsdtDeposit: true,
                    reference,
                    status: 'PENDING',
                    description: `USDT (BEP20) Deposit Request — Base: $${baseAmount.toFixed(2)} | Exact Transfer: ${candidate.toFixed(3)} USDT`
                });
                chosenOffset = offsetVal;
                break;
            } catch (createErr) {
                if (createErr && createErr.code === 11000) {
                    const concurrentExisting = await Transaction.findOne({
                        userId: req.userId,
                        type: 'DEPOSIT',
                        isUsdtDeposit: true,
                        status: 'PENDING'
                    });
                    if (concurrentExisting) {
                        return res.json({
                            success: true,
                            requestedAmount: concurrentExisting.requestedAmount,
                            exactAmount: concurrentExisting.adjustedAmount,
                            decimalOffset: concurrentExisting.decimalOffset,
                            network: 'BEP20',
                            address: concurrentExisting.expectedPlatformAddress || settings.usdtBep20Address,
                            confirmations: settings.usdtConfirmations,
                            reference: concurrentExisting.reference
                        });
                    }
                    continue;
                }
                throw createErr;
            }
        }

        if (!newTx) {
            return res.status(500).json({
                error: 'High volume for this exact base amount right now. Please try a different amount (e.g., $11 instead of $10).'
            });
        }

        res.json({
            success: true,
            requestedAmount: baseAmount,
            exactAmount: newTx.adjustedAmount,
            decimalOffset: chosenOffset,
            network: 'BEP20',
            address: newTx.expectedPlatformAddress || settings.usdtBep20Address,
            confirmations: settings.usdtConfirmations,
            reference: newTx.reference
        });
    } catch (err) {
        return handleRouteError(res, err, 'USDT_DEPOSIT_REQUEST');
    }
});

app.post('/api/wallet/usdt-deposit-request/cancel', auth, usdtCancelLimiter, async (req, res) => {
    try {
        await Transaction.updateMany(
            { userId: req.userId, type: 'DEPOSIT', isUsdtDeposit: true, status: 'PENDING' },
            { $set: { status: 'REJECTED', description: 'USDT BEP20 Deposit Request cancelled by user' } }
        );
        res.json({ success: true, message: 'Pending USDT deposit request cancelled.' });
    } catch (err) {
        return handleRouteError(res, err, 'USDT_DEPOSIT_CANCEL');
    }
});

app.post('/api/wallet/deposit-usdt', auth, usdtVerifyLimiter, async (req, res) => {
    try {
        const { txid } = req.body;

        const thirtyMinsAgo = new Date(Date.now() - 30 * 60 * 1000);
        await Transaction.updateMany(
            { userId: req.userId, type: 'DEPOSIT', isUsdtDeposit: true, status: 'PENDING', createdAt: { $lt: thirtyMinsAgo } },
            { $set: { status: 'REJECTED', description: 'USDT BEP20 Deposit Request auto-expired (30m timeout)' } }
        );

        const pendingTx = await Transaction.findOne({
            userId: req.userId,
            type: 'DEPOSIT',
            isUsdtDeposit: true,
            status: 'PENDING'
        });

        if (!pendingTx) {
            return res.status(400).json({ error: 'No pending USDT deposit request found. Please generate a new request first.' });
        }

        const settings = await ensureSystemSettings();
        if (!settings.usdtEnabled) {
            return res.status(403).json({ error: 'USDT BEP20 deposits are currently disabled.' });
        }

        const platformAddress = String(pendingTx.expectedPlatformAddress || settings.usdtBep20Address || '').trim();
        const requiredConfirmations = Number(settings.usdtConfirmations) || 12;
        const expectedAmount = round3(pendingTx.adjustedAmount);

        const effectiveTxid = normalizeEvmTxid(txid);
        if (!effectiveTxid) {
            return res.status(400).json({
                error: 'Invalid BEP20 transaction hash format. Please paste the full 64-character hex TXID.'
            });
        }

        const txidHexOnly = effectiveTxid.slice(2);
        const txidMatchRegex = new RegExp(`^(?:0x)?${txidHexOnly}$`, 'i');

        const existingTx = await Transaction.findOne({ txid: txidMatchRegex });
        const existingManual = await ManualCreditAudit.findOne({ txidOrReference: txidMatchRegex });
        if (existingTx || existingManual) {
            return res.status(400).json({ error: 'This Transaction Hash (TXID) has already been used.' });
        }

        const minTimestampSec = Math.floor(pendingTx.createdAt.getTime() / 1000);

        try {
            await verifyBep20UsdtDeposit({
                txid: effectiveTxid,
                platformAddress,
                requiredConfirmations,
                expectedAmount,
                minTimestampSec
            });
        } catch (verifyErr) {
            return res.status(400).json({ error: verifyErr.message });
        }

        const updatedTx = await runWithTransaction(async (session) => {
            let txDoc;
            try {
                txDoc = await Transaction.findOneAndUpdate(
                    { _id: pendingTx._id, status: 'PENDING' },
                    {
                        $set: {
                            status: 'COMPLETED',
                            txid: effectiveTxid,
                            description: `Verified USDT (BEP20) Deposit (${expectedAmount.toFixed(3)} USDT)`
                        }
                    },
                    withSession(session, { new: true })
                );
            } catch (updateErr) {
                if (updateErr && updateErr.code === 11000) {
                    throw new HttpError(400, 'This Transaction Hash (TXID) has already been used.');
                }
                throw updateErr;
            }

            if (!txDoc) {
                throw new HttpError(400, 'Deposit request already processed or expired.');
            }

            await User.findByIdAndUpdate(
                req.userId,
                buildBalanceIncPipeline(expectedAmount),
                withSession(session, { new: true })
            );

            await createDoc(
                Notification,
                {
                    userId: req.userId,
                    title: 'USDT (BEP20) Deposit Verified & Credited!',
                    message: `Your transfer of ${expectedAmount.toFixed(3)} USDT (Ref: ${txDoc.reference}) was verified on BNB Smart Chain and credited to your wallet.`
                },
                session
            );

            return txDoc;
        });

        res.json({
            success: true,
            message: `Successfully verified and credited ${expectedAmount.toFixed(3)} USDT to your wallet!`,
            transaction: updatedTx
        });
    } catch (err) {
        return handleRouteError(res, err, 'DEPOSIT_USDT');
    }
});

app.post('/api/wallet/naira-deposit-request', auth, financialActionLimiter, async (req, res) => {
    try {
        const usdAmount = round2(Number(req.body.usdAmount));
        if (!isFinite(usdAmount) || usdAmount < 5) {
            return res.status(400).json({ error: 'Minimum deposit is $5.00 USD equivalent.' });
        }

        const settings = await ensureSystemSettings();
        if (!settings.nairaDepositEnabled) {
            return res.status(403).json({ error: 'Nigerian Naira (NGN) deposits are currently disabled.' });
        }

        const existing = await Transaction.findOne({
            userId: req.userId,
            type: 'DEPOSIT',
            isNairaDeposit: true,
            status: { $in: ['PENDING', 'PROCESSING'] }
        });

        if (existing) {
            return res.json({ success: true, deposit: existing });
        }

        const activeBanks = settings.nairaBankAccounts.filter(b => b.isActive);
        if (activeBanks.length === 0) {
            return res.status(400).json({ error: 'No active NGN bank accounts are configured. Please contact support.' });
        }

        const updatedSettings = await SystemSetting.findOneAndUpdate(
            { key: 'GLOBAL_CONFIG' },
            { $inc: { nairaRotationCounter: 1 } },
            { new: true }
        );

        const currentCount = updatedSettings.nairaRotationCounter - 1;
        const assignedBank = activeBanks[currentCount % activeBanks.length];

        const rate = Number(settings.nairaExchangeRate) || 1500;
        const nairaAmount = round2(usdAmount * rate);
        const reference = `NDEP-${Date.now()}-${crypto.randomBytes(3).toString('hex').toUpperCase()}`;

        const deposit = await Transaction.create({
            userId: req.userId,
            type: 'DEPOSIT',
            amount: usdAmount,
            requestedAmount: usdAmount,
            adjustedAmount: usdAmount,
            decimalOffset: 0,
            fee: 0,
            netAmount: usdAmount,
            paymentMethod: 'NGN_BANK',
            paymentCurrency: 'NGN',
            isNairaDeposit: true,
            nairaRequestedAmount: nairaAmount,
            exchangeRateUsed: rate,
            assignedBankDetails: {
                bankName: assignedBank.bankName,
                accountNumber: assignedBank.accountNumber,
                accountName: assignedBank.accountName
            },
            reference,
            status: 'PENDING',
            description: `NGN Bank Deposit: ₦${nairaAmount.toLocaleString()} ($${usdAmount.toFixed(2)} @ ₦${rate}/$1)`
        });

        res.json({ success: true, deposit });
    } catch (err) {
        return handleRouteError(res, err, 'NAIRA_DEPOSIT_REQUEST');
    }
});

app.post('/api/wallet/naira-deposit-confirm', auth, financialActionLimiter, async (req, res) => {
    try {
        const { senderInfo } = req.body;
        const tx = await Transaction.findOne({
            userId: req.userId,
            type: 'DEPOSIT',
            isNairaDeposit: true,
            status: 'PENDING'
        });

        if (!tx) return res.status(404).json({ error: 'No pending Naira deposit request found.' });

        tx.status = 'PROCESSING';
        if (senderInfo && String(senderInfo).trim()) {
            const cleanSender = String(senderInfo).trim().slice(0, 120);
            tx.txid = cleanSender;
            tx.description = `${tx.description} | Sender/Ref: ${cleanSender}`;
        }
        await tx.save();

        await Notification.create({
            userId: req.userId,
            title: 'NGN Transfer Marked as Processing',
            message: `Your ₦${tx.nairaRequestedAmount.toLocaleString()} deposit (${tx.reference}) is now being verified by LTRIX Admin.`
        });

        res.json({
            success: true,
            message: 'Transfer submitted for verification! Your wallet will be credited as soon as Admin confirms receipt.',
            deposit: tx
        });
    } catch (err) {
        return handleRouteError(res, err, 'NAIRA_DEPOSIT_CONFIRM');
    }
});

app.post('/api/wallet/naira-deposit-cancel', auth, financialActionLimiter, async (req, res) => {
    try {
        await Transaction.updateMany(
            { userId: req.userId, type: 'DEPOSIT', isNairaDeposit: true, status: 'PENDING' },
            { $set: { status: 'REJECTED', description: 'NGN Deposit Request cancelled by user' } }
        );
        res.json({ success: true, message: 'Naira deposit request cancelled.' });
    } catch (err) {
        return handleRouteError(res, err, 'NAIRA_DEPOSIT_CANCEL');
    }
});

app.post('/api/wallet/redeem-coupon', auth, financialActionLimiter, async (req, res) => {
    try {
        const rawCode = String(req.body.code || '').trim().toUpperCase();
        if (!rawCode || rawCode.length < 4 || rawCode.length > 64) {
            return res.status(400).json({ error: 'Please enter a valid coupon code.' });
        }

        const existingCoupon = await Coupon.findOne({ code: rawCode });
        if (!existingCoupon) {
            return res.status(404).json({ error: 'Invalid coupon code. Please check and try again.' });
        }

        if (existingCoupon.status === 'REDEEMED' || existingCoupon.redeemedBy) {
            return res.status(400).json({ error: 'This coupon code has already been redeemed.' });
        }

        if (existingCoupon.status === 'REVOKED') {
            return res.status(400).json({ error: 'This coupon code is no longer valid.' });
        }

        const now = new Date();
        if (existingCoupon.status === 'EXPIRED' || (existingCoupon.expiresAt && existingCoupon.expiresAt <= now)) {
            if (existingCoupon.status === 'ACTIVE') {
                await Coupon.updateOne({ _id: existingCoupon._id, status: 'ACTIVE' }, { $set: { status: 'EXPIRED' } });
            }
            return res.status(400).json({ error: 'This coupon code has expired.' });
        }

        const result = await runWithTransaction(async (session) => {
            const claimedCoupon = await Coupon.findOneAndUpdate(
                {
                    _id: existingCoupon._id,
                    status: 'ACTIVE',
                    redeemedBy: null,
                    $or: [{ expiresAt: null }, { expiresAt: { $gt: now } }]
                },
                {
                    $set: {
                        status: 'REDEEMED',
                        redeemedBy: req.userId,
                        redeemedAt: now
                    }
                },
                withSession(session, { new: true })
            );

            if (!claimedCoupon) {
                throw new HttpError(400, 'This coupon code has already been redeemed or has expired.');
            }

            const creditAmount = round2(claimedCoupon.amount);
            const reference = `CDEP-${Date.now()}-${crypto.randomBytes(3).toString('hex').toUpperCase()}`;

            const updatedUser = await User.findByIdAndUpdate(
                req.userId,
                buildBalanceIncPipeline(creditAmount),
                withSession(session, { new: true })
            );

            if (!updatedUser) {
                throw new HttpError(404, 'User account not found.');
            }

            const txRecord = await createDoc(
                Transaction,
                {
                    userId: req.userId,
                    type: 'DEPOSIT',
                    amount: creditAmount,
                    requestedAmount: creditAmount,
                    adjustedAmount: creditAmount,
                    decimalOffset: 0,
                    fee: 0,
                    netAmount: creditAmount,
                    paymentMethod: 'COUPON_CODE',
                    paymentCurrency: 'USD',
                    isCouponDeposit: true,
                    couponCode: claimedCoupon.code,
                    reference,
                    status: 'COMPLETED',
                    description: `Coupon Code Deposit (${claimedCoupon.code}) — $${creditAmount.toFixed(2)} USD`
                },
                session
            );

            await Coupon.findByIdAndUpdate(
                claimedCoupon._id,
                { $set: { transactionId: txRecord._id } },
                withSession(session)
            );

            await createDoc(
                Notification,
                {
                    userId: req.userId,
                    title: '🎟️ Coupon Code Redeemed!',
                    message: `Coupon ${claimedCoupon.code} was redeemed and $${creditAmount.toFixed(2)} USD has been credited to your Recharge/Deposit Balance.`
                },
                session
            );

            return { creditAmount, txRecord, code: claimedCoupon.code };
        });

        res.json({
            success: true,
            message: `Coupon ${result.code} redeemed! $${result.creditAmount.toFixed(2)} USD credited to your balance.`,
            amount: result.creditAmount,
            transaction: result.txRecord
        });
    } catch (err) {
        return handleRouteError(res, err, 'REDEEM_COUPON');
    }
});

// ==========================================================
// 6. USDT-ONLY WITHDRAWALS, REWARDS, NOTIFICATIONS & PACKAGES
// ==========================================================

app.put('/api/wallet/withdrawal-address', auth, financialActionLimiter, async (req, res) => {
    try {
        const address = String(req.body.usdtWithdrawalAddress || '').trim();
        if (!isValidBep20Address(address)) {
            return res.status(400).json({
                error: 'Invalid USDT (BEP20) wallet address. Must be a 42-character BNB Smart Chain address starting with 0x.'
            });
        }

        const user = await User.findByIdAndUpdate(
            req.userId,
            { $set: { usdtWithdrawalAddress: address } },
            { new: true }
        ).select('-passwordHash -resetPasswordOtpHash -resetPasswordExpires -resetPasswordAttempts');

        res.json({
            message: 'Default USDT (BEP20) withdrawal wallet saved!',
            usdtWithdrawalAddress: user.usdtWithdrawalAddress
        });
    } catch (err) {
        return handleRouteError(res, err, 'WITHDRAWAL_ADDRESS');
    }
});

app.post('/api/wallet/withdraw', auth, financialActionLimiter, async (req, res) => {
    try {
        const amount = round2(Number(req.body.amount));
        if (!isFinite(amount) || amount < 5) {
            return res.status(400).json({ error: 'Minimum LTRIX withdrawal is $5.00 USDT' });
        }

        const startOfTodayUtc = getStartOfUtcDay();
        const withdrawalDayKey = startOfTodayUtc.toISOString().slice(0, 10);
        const nextResetAt = new Date(startOfTodayUtc.getTime() + 24 * 60 * 60 * 1000);

        const existingWithdrawalToday = await Transaction.findOne({
            userId: req.userId,
            type: 'WITHDRAWAL',
            status: { $in: ['PENDING', 'PROCESSING', 'COMPLETED'] },
            createdAt: { $gte: startOfTodayUtc }
        });
        if (existingWithdrawalToday) {
            return res.status(429).json({
                error: `Daily withdrawal limit reached. LTRIX allows exactly 1 withdrawal request per day (UTC). Your next withdrawal will be available after ${nextResetAt.toISOString()} (00:00 UTC).`
            });
        }

        const userCheck = await User.findById(req.userId);
        if (!userCheck) return res.status(404).json({ error: 'User not found' });

        if (userCheck.status === 'LOCKED') {
            return res.status(403).json({ error: 'Your account is currently locked from making withdrawals. Please contact support.' });
        }

        const targetAddress = String(req.body.usdtAddress || userCheck.usdtWithdrawalAddress || '').trim();
        if (!isValidBep20Address(targetAddress)) {
            return res.status(400).json({
                error: 'Withdrawals are processed exclusively in USDT (BEP20). Please provide a valid BEP20 wallet address starting with 0x.'
            });
        }

        const fee = round2(amount * 0.05);
        const netAmount = round2(amount - fee);
        const reference = `WDR-${Date.now()}-${crypto.randomBytes(2).toString('hex').toUpperCase()}`;

        const updatedUser = await runWithTransaction(async (session) => {
            const user = await User.findOneAndUpdate(
                {
                    _id: req.userId,
                    status: { $ne: 'LOCKED' },
                    availableBalance: { $gte: amount }
                },
                buildBalanceIncPipeline(-amount, { usdtWithdrawalAddress: { $literal: targetAddress } }),
                withSession(session, { new: true })
            ).select('-passwordHash -resetPasswordOtpHash -resetPasswordExpires -resetPasswordAttempts');

            if (!user) {
                throw new HttpError(400, 'Insufficient available balance');
            }

            try {
                await createDoc(
                    Transaction,
                    {
                        userId: req.userId,
                        type: 'WITHDRAWAL',
                        amount,
                        fee,
                        netAmount: -amount,
                        paymentMethod: 'USDT_BEP20',
                        paymentCurrency: 'USDT',
                        usdtNetwork: 'BEP20',
                        withdrawalAddress: targetAddress,
                        withdrawalNetwork: 'BEP20',
                        withdrawalDayKey,
                        reference,
                        description: `USDT (BEP20) Withdrawal: $${amount.toFixed(2)} (5% Fee: $${fee.toFixed(2)}, Net Payout: ${netAmount.toFixed(2)} USDT) → ${targetAddress}`,
                        status: 'PENDING'
                    },
                    session
                );
            } catch (txErr) {
                if (!session) {
                    await User.findByIdAndUpdate(req.userId, buildBalanceIncPipeline(amount));
                }
                if (txErr && txErr.code === 11000) {
                    throw new HttpError(
                        429,
                        `Daily withdrawal limit reached. LTRIX allows exactly 1 withdrawal request per day (UTC). Your next withdrawal will be available after ${nextResetAt.toISOString()} (00:00 UTC).`
                    );
                }
                throw txErr;
            }

            await createDoc(
                Notification,
                {
                    userId: req.userId,
                    title: 'USDT (BEP20) Withdrawal Submitted',
                    message: `Your withdrawal of ${netAmount.toFixed(2)} USDT (after 5% fee) to ${targetAddress} is pending admin verification.`
                },
                session
            );

            return user;
        });

        res.json({
            message: `USDT (BEP20) withdrawal submitted! Net payout of ${netAmount.toFixed(2)} USDT to ${targetAddress} is pending verification.`,
            user: updatedUser
        });
    } catch (err) {
        return handleRouteError(res, err, 'WITHDRAW');
    }
});

app.post('/api/rewards/claim-weekly', auth, financialActionLimiter, async (req, res) => {
    try {
        const { tier } = req.body;
        const settings = await ensureSystemSettings();

        if (settings.weeklyRewardsEnabled === false) {
            return res.status(403).json({ error: 'Weekly promotional rewards are currently paused.' });
        }

        const builderName = settings.builderTierName || 'Builder';
        const builderAmount = round2(Number(settings.builderRewardAmount ?? 15));
        const builderReq = Math.max(1, Math.floor(Number(settings.builderRequiredReferrals ?? 5)));

        const leaderName = settings.leaderTierName || 'Leader';
        const leaderAmount = round2(Number(settings.leaderRewardAmount ?? 40));
        const leaderReq = Math.max(1, Math.floor(Number(settings.leaderRequiredReferrals ?? 10)));

        const tierConfig = {
            BUILDER_15: {
                requiredReferrals: builderReq,
                rewardAmount: builderAmount,
                label: `${builderName} Weekly Reward ($${builderAmount})`
            },
            LEADER_40: {
                requiredReferrals: leaderReq,
                rewardAmount: leaderAmount,
                label: `${leaderName} Weekly Reward ($${leaderAmount})`
            }
        }[tier];

        if (!tierConfig || tierConfig.rewardAmount <= 0) {
            return res.status(400).json({ error: 'Invalid weekly reward tier' });
        }

        const { startOfWeek, endOfWeek, weekKey } = getCurrentWeekContext();
        const existingClaim = await WeeklyClaim.findOne({ userId: req.userId, weekKey, tier });
        if (existingClaim) {
            return res.status(400).json({ error: `You have already claimed the ${tierConfig.label} for week ${weekKey}.` });
        }

        const referredUsers = await User.find({ referredBy: req.userId }).select('_id');
        const refIds = referredUsers.map(u => u._id);
        const activeRefsThisWeek = await ActivePackage.distinct('userId', {
            userId: { $in: refIds },
            purchasedAt: { $gte: startOfWeek, $lte: endOfWeek }
        });

        if (activeRefsThisWeek.length < tierConfig.requiredReferrals) {
            return res.status(400).json({
                error: `Eligibility not met: You have ${activeRefsThisWeek.length}/${tierConfig.requiredReferrals} qualifying active referrals this week.`
            });
        }

        await runWithTransaction(async (session) => {
            let createdClaim;
            try {
                createdClaim = await createDoc(
                    WeeklyClaim,
                    {
                        userId: req.userId,
                        weekKey,
                        tier,
                        amount: tierConfig.rewardAmount
                    },
                    session
                );
            } catch (claimErr) {
                if (claimErr && claimErr.code === 11000) {
                    throw new HttpError(400, `You have already claimed the ${tierConfig.label} for week ${weekKey}.`);
                }
                throw claimErr;
            }

            const updatedSettings = await SystemSetting.findOneAndUpdate(
                {
                    key: 'GLOBAL_CONFIG',
                    verifiedPromotionalBudget: { $gte: tierConfig.rewardAmount }
                },
                {
                    $inc: { verifiedPromotionalBudget: -tierConfig.rewardAmount }
                },
                withSession(session, { new: true })
            );

            if (!updatedSettings) {
                if (!session && createdClaim) {
                    await WeeklyClaim.findByIdAndDelete(createdClaim._id);
                }
                throw new HttpError(400, 'Promotional budget exhausted for this cycle. Please contact support.');
            }

            await User.findByIdAndUpdate(
                req.userId,
                buildBalanceIncPipeline(tierConfig.rewardAmount),
                withSession(session, { new: true })
            );

            await createDoc(
                Transaction,
                {
                    userId: req.userId,
                    type: 'WEEKLY_REWARD',
                    amount: tierConfig.rewardAmount,
                    fee: 0,
                    netAmount: tierConfig.rewardAmount,
                    description: `${tierConfig.label} — Settled from Verified Promotional Budget (${weekKey})`,
                    status: 'COMPLETED'
                },
                session
            );

            await createDoc(
                Notification,
                {
                    userId: req.userId,
                    title: '🏆 Weekly Promotional Reward Claimed!',
                    message: `$${tierConfig.rewardAmount.toFixed(2)} USD (${tierConfig.label}) has been credited to your available wallet balance.`
                },
                session
            );
        });

        res.json({ message: `${tierConfig.label} credited to your wallet!` });
    } catch (err) {
        return handleRouteError(res, err, 'CLAIM_WEEKLY_REWARD');
    }
});

app.post('/api/notifications/read-all', auth, async (req, res) => {
    try {
        await Notification.updateMany({ userId: req.userId, isRead: false }, { $set: { isRead: true } });
        res.json({ message: 'All notifications marked as read' });
    } catch (err) {
        return handleRouteError(res, err, 'NOTIFICATIONS_READ_ALL');
    }
});

app.patch('/api/notifications/:id/read', auth, async (req, res) => {
    try {
        if (!isValidObjectId(req.params.id)) {
            return res.status(400).json({ error: 'Invalid notification ID' });
        }
        await Notification.findOneAndUpdate({ _id: req.params.id, userId: req.userId }, { $set: { isRead: true } });
        res.json({ message: 'Notification marked as read' });
    } catch (err) {
        return handleRouteError(res, err, 'NOTIFICATION_READ');
    }
});

app.post('/api/packages/purchase', auth, financialActionLimiter, async (req, res) => {
    try {
        const { planId } = req.body;
        if (!isValidObjectId(planId)) {
            return res.status(400).json({ error: 'Invalid LTRIX Package ID' });
        }

        const plan = await PackagePlan.findById(planId);
        if (!plan) return res.status(404).json({ error: 'LTRIX Package not found' });
        if (plan.isLocked) return res.status(400).json({ error: 'This LTRIX package tier is currently locked' });

        if (plan.category === 'HOT') {
            const hotWindow = await getHotWindowStatus();
            if (!hotWindow.isOpen) {
                return res.status(400).json({
                    error: '🔥 Hot Plans are only open on Sundays between 9:00 AM and 12:00 PM!'
                });
            }
        }

        const existingPackages = await ActivePackage.find({ userId: req.userId, planId: plan._id })
            .select('purchaseSlotIndex');
        if (existingPackages.length >= plan.purchaseLimit) {
            return res.status(400).json({ error: `Purchase limit reached (${plan.purchaseLimit}x max for this package)` });
        }

        const usedSlots = new Set(
            existingPackages
                .map(p => p.purchaseSlotIndex)
                .filter(idx => typeof idx === 'number')
        );
        let purchaseSlotIndex = null;
        for (let slot = 1; slot <= plan.purchaseLimit; slot++) {
            if (!usedSlots.has(slot)) {
                purchaseSlotIndex = slot;
                break;
            }
        }
        if (purchaseSlotIndex === null) {
            return res.status(400).json({ error: `Purchase limit reached (${plan.purchaseLimit}x max for this package)` });
        }

        const netBalanceDelta = round3(-plan.price + plan.dailyIncome);
        const labelPrefix = plan.category === 'HOT' ? '🔥 HOT' : 'LTRIX';
        const pkgDisplayName = (plan.name && plan.name.trim()) ? plan.name.trim() : `$${plan.price} Package`;
        const settings = await ensureSystemSettings();

        await runWithTransaction(async (session) => {
            const user = await User.findOneAndUpdate(
                {
                    _id: req.userId,
                    availableBalance: { $gte: plan.price }
                },
                buildBalanceIncPipeline(netBalanceDelta),
                withSession(session, { new: true })
            );

            if (!user) {
                throw new HttpError(400, 'Insufficient balance to purchase this package');
            }

            let claimedHotSlot = false;
            if (plan.category === 'HOT') {
                const claimedPlan = await PackagePlan.findOneAndUpdate(
                    {
                        _id: plan._id,
                        isLocked: false,
                        $expr: { $lt: ['$slotsClaimed', '$totalSlots'] }
                    },
                    { $inc: { slotsClaimed: 1 } },
                    withSession(session, { new: true })
                );

                if (!claimedPlan) {
                    if (!session) {
                        await User.findByIdAndUpdate(req.userId, buildBalanceIncPipeline(-netBalanceDelta));
                    }
                    throw new HttpError(
                        400,
                        '⚡ Sold Out! All Fastest Finger slots for this Sunday Hot Package have been claimed.'
                    );
                }
                claimedHotSlot = true;
            }

            const now = new Date();
            const nextPayoutAt = new Date(now.getTime() + 24 * 60 * 60 * 1000);
            const expiresAt = new Date(now.getTime() + (plan.durationDays - 1) * 24 * 60 * 60 * 1000);

            try {
                await createDoc(
                    ActivePackage,
                    {
                        userId: user._id,
                        planId: plan._id,
                        category: plan.category,
                        packageName: pkgDisplayName,
                        purchaseSlotIndex,
                        price: plan.price,
                        dailyIncome: plan.dailyIncome,
                        durationDays: plan.durationDays,
                        daysCredited: 1,
                        nextPayoutAt,
                        expiresAt,
                        status: plan.durationDays === 1 ? 'COMPLETED' : 'ACTIVE'
                    },
                    session
                );
            } catch (pkgErr) {
                if (!session) {
                    await User.findByIdAndUpdate(req.userId, buildBalanceIncPipeline(-netBalanceDelta));
                    if (claimedHotSlot) {
                        await PackagePlan.findByIdAndUpdate(plan._id, { $inc: { slotsClaimed: -1 } });
                    }
                }
                if (pkgErr && pkgErr.code === 11000) {
                    throw new HttpError(400, `Purchase limit reached (${plan.purchaseLimit}x max for this package)`);
                }
                throw pkgErr;
            }

            await createDoc(
                Transaction,
                {
                    userId: user._id,
                    type: 'PACKAGE_PURCHASE',
                    amount: plan.price,
                    fee: 0,
                    netAmount: -plan.price,
                    description: `Activated ${labelPrefix} ${pkgDisplayName} ($${plan.price})`
                },
                session
            );

            await createDoc(
                Transaction,
                {
                    userId: user._id,
                    type: 'DAILY_INCOME',
                    amount: plan.dailyIncome,
                    fee: 0,
                    netAmount: plan.dailyIncome,
                    description: `Immediate Day 1/${plan.durationDays} reward for ${labelPrefix} ${pkgDisplayName}`
                },
                session
            );

            await createDoc(
                Notification,
                {
                    userId: user._id,
                    title: `${labelPrefix} Package Activated!`,
                    message: `Your ${pkgDisplayName} ($${plan.price}) ${plan.category === 'HOT' ? 'Sunday Hot Plan' : 'package'} is active! Day 1 reward of $${plan.dailyIncome} was credited immediately.`
                },
                session
            );

            const referralsEnabled = settings.referralsEnabled !== false;
            const referralPct = round2(Number(settings.referralCommissionPercent ?? 6));

            if (referralsEnabled && referralPct > 0 && user.referredBy && String(user.referredBy) !== String(user._id)) {
                const commission = round2(plan.price * (referralPct / 100));
                if (commission > 0) {
                    const refUser = await User.findByIdAndUpdate(
                        user.referredBy,
                        [
                            {
                                $set: {
                                    availableBalance: {
                                        $round: [{ $add: [{ $ifNull: ['$availableBalance', 0] }, commission] }, 3]
                                    },
                                    referralEarnings: {
                                        $round: [{ $add: [{ $ifNull: ['$referralEarnings', 0] }, commission] }, 2]
                                    }
                                }
                            }
                        ],
                        withSession(session, { new: true })
                    );

                    if (refUser) {
                        await createDoc(
                            Transaction,
                            {
                                userId: user.referredBy,
                                relatedUserId: user._id,
                                type: 'REFERRAL_BONUS',
                                amount: commission,
                                fee: 0,
                                netAmount: commission,
                                description: `${referralPct}% LTRIX Referral Bonus from ${user.username}'s ${labelPrefix} ${pkgDisplayName} ($${plan.price})`
                            },
                            session
                        );

                        await createDoc(
                            Notification,
                            {
                                userId: user.referredBy,
                                title: `🎁 ${referralPct}% Referral Commission Credited!`,
                                message: `You earned $${commission.toFixed(2)} USD (${referralPct}%) from ${user.username}'s $${plan.price} package activation.`
                            },
                            session
                        );
                    }
                }
            }
        });

        res.json({
            message: `${labelPrefix} ${pkgDisplayName} activated! Day 1 reward ($${plan.dailyIncome}) credited immediately.`
        });
    } catch (err) {
        return handleRouteError(res, err, 'PACKAGE_PURCHASE');
    }
});

app.post('/api/support/ticket', auth, financialActionLimiter, async (req, res) => {
    try {
        const category = String(req.body.category || 'GENERAL').trim().slice(0, 30);
        const subject = String(req.body.subject || '').trim().slice(0, 160);
        const message = String(req.body.message || '').trim().slice(0, 2000);
        if (!subject || !message) return res.status(400).json({ error: 'Subject and message are required' });

        const ticketRef = `TKT-${crypto.randomInt(100000, 1000000)}`;
        const ticket = await Ticket.create({
            userId: req.userId,
            ticketRef,
            category,
            subject,
            message
        });

        await Notification.create({
            userId: req.userId,
            title: `Support Ticket Opened (${ticketRef})`,
            message: `We received your inquiry "${subject}". Track status in the Customer Support Centre.`
        });

        res.json({ message: `Support ticket ${ticketRef} submitted`, ticket });
    } catch (err) {
        return handleRouteError(res, err, 'SUPPORT_TICKET');
    }
});

// ==========================================================
// 7. ADMIN API ROUTES
// ==========================================================

app.get('/api/admin/overview', adminAuth, async (req, res) => {
    try {
        const settings = await ensureSystemSettings();
        const users = await User.find()
            .select('-passwordHash -resetPasswordOtpHash -resetPasswordExpires -resetPasswordAttempts')
            .sort({ createdAt: -1 });
        const standardPlans = await PackagePlan.find({ category: 'STANDARD' }).sort({ price: 1 });
        const hotPlans = await PackagePlan.find({ category: 'HOT' }).sort({ price: 1 });
        const hotWindow = await getHotWindowStatus();

        const pendingWithdrawals = await Transaction.find({ type: 'WITHDRAWAL', status: 'PENDING' })
            .populate('userId', 'username email phone availableBalance usdtWithdrawalAddress')
            .sort({ createdAt: -1 });

        const deposits = await Transaction.find({ type: 'DEPOSIT' })
            .populate('userId', 'username email phone availableBalance')
            .sort({ createdAt: -1 })
            .limit(150);

        const manualAuditLogs = await ManualCreditAudit.find()
            .populate('userId', 'username email')
            .sort({ createdAt: -1 })
            .limit(50);

        const adminAuditLogs = await AdminAuditLog.find()
            .populate('targetUserId', 'username email')
            .sort({ createdAt: -1 })
            .limit(100);

        const tickets = await Ticket.find()
            .populate('userId', 'username email')
            .sort({ createdAt: -1 });

        const coupons = await Coupon.find()
            .populate('redeemedBy', 'username email')
            .sort({ createdAt: -1 })
            .limit(100);

        const vendors = await Vendor.find().sort({ createdAt: -1 });

        res.json({
            settings,
            users,
            standardPlans,
            hotPlans,
            hotWindow,
            pendingWithdrawals,
            deposits,
            manualAuditLogs,
            adminAuditLogs,
            tickets,
            coupons,
            vendors
        });
    } catch (err) {
        return handleRouteError(res, err, 'ADMIN_OVERVIEW');
    }
});

app.put('/api/admin/community-settings', adminAuth, async (req, res) => {
    try {
        const { communityPopupEnabled, whatsappEnabled, whatsappLink, telegramEnabled, telegramLink } = req.body;

        const cleanWaLink = validateHttpsUrl(whatsappLink, Boolean(whatsappEnabled));
        const cleanTgLink = validateHttpsUrl(telegramLink, Boolean(telegramEnabled));

        const updated = await SystemSetting.findOneAndUpdate(
            { key: 'GLOBAL_CONFIG' },
            {
                $set: {
                    communityPopupEnabled: Boolean(communityPopupEnabled),
                    whatsappEnabled: Boolean(whatsappEnabled),
                    whatsappLink: cleanWaLink,
                    telegramEnabled: Boolean(telegramEnabled),
                    telegramLink: cleanTgLink
                }
            },
            { new: true, upsert: true }
        );

        await logAdminAction(req, {
            action: 'COMMUNITY_SETTINGS_UPDATE',
            details: `Popup=${updated.communityPopupEnabled}, WA=${updated.whatsappEnabled}, TG=${updated.telegramEnabled}`
        });

        res.json({
            message: 'Community settings updated successfully!',
            settings: updated
        });
    } catch (err) {
        return handleRouteError(res, err, 'ADMIN_COMMUNITY_SETTINGS');
    }
});

app.put('/api/admin/referral-rewards-settings', adminAuth, async (req, res) => {
    try {
        const {
            referralsEnabled,
            referralCommissionPercent,
            weeklyRewardsEnabled,
            verifiedPromotionalBudget,
            builderTierName,
            builderRewardAmount,
            builderRequiredReferrals,
            leaderTierName,
            leaderRewardAmount,
            leaderRequiredReferrals
        } = req.body;

        const cleanRefPct = round2(Number(referralCommissionPercent));
        if (!Number.isFinite(cleanRefPct) || cleanRefPct < 0 || cleanRefPct > 100) {
            return res.status(400).json({ error: 'Referral commission percentage must be between 0 and 100.' });
        }

        const cleanBudget = round2(Number(verifiedPromotionalBudget));
        if (!Number.isFinite(cleanBudget) || cleanBudget < 0) {
            return res.status(400).json({ error: 'Promotional budget must be a valid non-negative number.' });
        }

        const cleanBuilderName = String(builderTierName || '').trim().slice(0, 40) || 'Builder';
        const cleanBuilderAmount = round2(Number(builderRewardAmount));
        const cleanBuilderRefs = Math.floor(Number(builderRequiredReferrals));

        if (!Number.isFinite(cleanBuilderAmount) || cleanBuilderAmount < 0.01 || cleanBuilderAmount > 1000000) {
            return res.status(400).json({ error: 'Builder reward amount must be a valid positive number.' });
        }
        if (!Number.isFinite(cleanBuilderRefs) || cleanBuilderRefs < 1 || cleanBuilderRefs > 10000) {
            return res.status(400).json({ error: 'Builder required referrals must be at least 1.' });
        }

        const cleanLeaderName = String(leaderTierName || '').trim().slice(0, 40) || 'Leader';
        const cleanLeaderAmount = round2(Number(leaderRewardAmount));
        const cleanLeaderRefs = Math.floor(Number(leaderRequiredReferrals));

        if (!Number.isFinite(cleanLeaderAmount) || cleanLeaderAmount < 0.01 || cleanLeaderAmount > 1000000) {
            return res.status(400).json({ error: 'Leader reward amount must be a valid positive number.' });
        }
        if (!Number.isFinite(cleanLeaderRefs) || cleanLeaderRefs < 1 || cleanLeaderRefs > 10000) {
            return res.status(400).json({ error: 'Leader required referrals must be at least 1.' });
        }

        const updated = await SystemSetting.findOneAndUpdate(
            { key: 'GLOBAL_CONFIG' },
            {
                $set: {
                    referralsEnabled: Boolean(referralsEnabled),
                    referralCommissionPercent: cleanRefPct,
                    weeklyRewardsEnabled: Boolean(weeklyRewardsEnabled),
                    verifiedPromotionalBudget: cleanBudget,
                    builderTierName: cleanBuilderName,
                    builderRewardAmount: cleanBuilderAmount,
                    builderRequiredReferrals: cleanBuilderRefs,
                    leaderTierName: cleanLeaderName,
                    leaderRewardAmount: cleanLeaderAmount,
                    leaderRequiredReferrals: cleanLeaderRefs
                }
            },
            { new: true, upsert: true }
        );

        await logAdminAction(req, {
            action: 'REFERRAL_REWARDS_SETTINGS_UPDATE',
            details: `Referrals=${updated.referralsEnabled} (${updated.referralCommissionPercent}%), Weekly=${updated.weeklyRewardsEnabled}, Budget=$${updated.verifiedPromotionalBudget.toFixed(2)}, ${updated.builderTierName}=$${updated.builderRewardAmount}/${updated.builderRequiredReferrals} refs, ${updated.leaderTierName}=$${updated.leaderRewardAmount}/${updated.leaderRequiredReferrals} refs`
        });

        res.json({
            message: 'Referral & Weekly Rewards settings saved! Changes are now live.',
            settings: updated
        });
    } catch (err) {
        return handleRouteError(res, err, 'ADMIN_REFERRAL_REWARDS_SETTINGS');
    }
});

app.patch('/api/admin/users/:id/status', adminAuth, async (req, res) => {
    try {
        if (!isValidObjectId(req.params.id)) {
            return res.status(400).json({ error: 'Invalid user ID.' });
        }

        const { status } = req.body;
        if (!['ACTIVE', 'SUSPENDED', 'LOCKED'].includes(status)) {
            return res.status(400).json({ error: 'Invalid status code.' });
        }

        const user = await User.findById(req.params.id);
        if (!user) return res.status(404).json({ error: 'User not found' });
        if (user.role === 'SUPERADMIN') return res.status(403).json({ error: 'Cannot modify Super Admin status.' });

        const previousStatus = user.status;
        user.status = status;
        if (status === 'SUSPENDED') {
            user.tokenVersion = (user.tokenVersion || 0) + 1;
        }
        await user.save();

        await logAdminAction(req, {
            action: 'USER_STATUS_CHANGE',
            targetUserId: user._id,
            details: `Changed ${user.username} status from ${previousStatus} to ${status}`
        });

        res.json({ message: `User status updated to ${status}.`, user });
    } catch (err) {
        return handleRouteError(res, err, 'ADMIN_USER_STATUS');
    }
});

app.delete('/api/admin/users/:id', adminAuth, async (req, res) => {
    try {
        if (!isValidObjectId(req.params.id)) {
            return res.status(400).json({ error: 'Invalid user ID.' });
        }

        const user = await User.findById(req.params.id);
        if (!user) return res.status(404).json({ error: 'User not found' });
        if (user.role === 'SUPERADMIN') return res.status(403).json({ error: 'Cannot delete a Super Admin.' });

        const deletedSummary = `${user.username} (${user.email})`;

        await runWithTransaction(async (session) => {
            await User.findByIdAndDelete(req.params.id, withSession(session));
            await ActivePackage.deleteMany({ userId: req.params.id }, withSession(session));
            await Notification.deleteMany({ userId: req.params.id }, withSession(session));
            await Ticket.deleteMany({ userId: req.params.id }, withSession(session));
            await Transaction.deleteMany({ userId: req.params.id }, withSession(session));
            await WeeklyClaim.deleteMany({ userId: req.params.id }, withSession(session));
            await ManualCreditAudit.deleteMany({ userId: req.params.id }, withSession(session));
            await User.updateMany({ referredBy: req.params.id }, { $set: { referredBy: null } }, withSession(session));
            await logAdminAction(
                req,
                {
                    action: 'USER_DELETE',
                    details: `Permanently deleted user ${deletedSummary} and all associated records`
                },
                session
            );
        });

        res.json({ message: 'User and all associated data permanently deleted.' });
    } catch (err) {
        return handleRouteError(res, err, 'ADMIN_USER_DELETE');
    }
});

// SUPER ADMIN ONLY ROUTE
app.patch('/api/admin/users/:id/role', superAdminAuth, async (req, res) => {
    try {
        if (!isValidObjectId(req.params.id)) {
            return res.status(400).json({ error: 'Invalid user ID.' });
        }

        const { role } = req.body;
        if (!['USER', 'ADMIN'].includes(role)) {
            return res.status(400).json({ error: 'Invalid role selected.' });
        }

        const user = await User.findById(req.params.id);
        if (!user) return res.status(404).json({ error: 'User not found' });
        if (user.role === 'SUPERADMIN') return res.status(403).json({ error: 'Cannot modify Super Admin role.' });

        const previousRole = user.role;
        user.role = role;
        user.tokenVersion = (user.tokenVersion || 0) + 1;
        await user.save();

        await logAdminAction(req, {
            action: 'USER_ROLE_CHANGE',
            targetUserId: user._id,
            details: `Changed ${user.username} role from ${previousRole} to ${role}`
        });

        res.json({ message: `User role successfully updated to ${role}.`, user });
    } catch (err) {
        return handleRouteError(res, err, 'ADMIN_USER_ROLE');
    }
});

app.put('/api/admin/payment-settings', adminAuth, async (req, res) => {
    try {
        const {
            usdtEnabled,
            usdtBep20Address,
            usdtConfirmations,
            nairaDepositEnabled,
            nairaExchangeRate,
            nairaBankInstructions,
            nairaBankAccounts,
            nairaBankName,
            nairaBankAccountNumber,
            nairaBankAccountName
        } = req.body;

        const cleanUsdtAddress = String(usdtBep20Address || '').trim();
        if (Boolean(usdtEnabled) && !isValidBep20Address(cleanUsdtAddress)) {
            return res.status(400).json({ error: 'Platform USDT (BEP20) address must be a valid 42-character 0x address.' });
        }

        const rateNum = Number(nairaExchangeRate);
        if (!isFinite(rateNum) || rateNum <= 0) {
            return res.status(400).json({ error: 'Exchange rate must be a valid positive number.' });
        }

        const currentSettings = await ensureSystemSettings();
        let resolvedBanks = currentSettings.nairaBankAccounts || [];

        if (Array.isArray(nairaBankAccounts) && nairaBankAccounts.length > 0) {
            resolvedBanks = nairaBankAccounts.map(b => ({
                bankName: String(b.bankName || '').trim().slice(0, 100),
                accountNumber: String(b.accountNumber || '').trim().slice(0, 40),
                accountName: String(b.accountName || '').trim().slice(0, 120),
                isActive: Boolean(b.isActive)
            })).filter(b => b.bankName && b.accountNumber && b.accountName);
        } else if (nairaBankName && nairaBankAccountNumber && nairaBankAccountName) {
            resolvedBanks = [{
                bankName: String(nairaBankName).trim().slice(0, 100),
                accountNumber: String(nairaBankAccountNumber).trim().slice(0, 40),
                accountName: String(nairaBankAccountName).trim().slice(0, 120),
                isActive: true
            }];
        }

        const primaryBank = resolvedBanks.find(b => b.isActive) || resolvedBanks[0] || {};

        const updated = await SystemSetting.findOneAndUpdate(
            { key: 'GLOBAL_CONFIG' },
            {
                $set: {
                    usdtEnabled: Boolean(usdtEnabled),
                    usdtBep20Address: cleanUsdtAddress,
                    usdtConfirmations: Math.max(1, Number(usdtConfirmations) || 12),
                    nairaDepositEnabled: Boolean(nairaDepositEnabled),
                    nairaExchangeRate: rateNum,
                    nairaBankInstructions: String(nairaBankInstructions || 'Include your LTRIX Deposit Reference in the bank transfer narration.').trim().slice(0, 500),
                    nairaBankAccounts: resolvedBanks,
                    nairaBankName: primaryBank.bankName || '',
                    nairaBankAccountNumber: primaryBank.accountNumber || '',
                    nairaBankAccountName: primaryBank.accountName || ''
                }
            },
            { new: true, upsert: true }
        );

        await logAdminAction(req, {
            action: 'PAYMENT_SETTINGS_UPDATE',
            details: `USDT=${updated.usdtEnabled} (${updated.usdtBep20Address}, ${updated.usdtConfirmations} confs), NGN=${updated.nairaDepositEnabled} (₦${updated.nairaExchangeRate}/$1, ${resolvedBanks.length} banks)`
        });

        res.json({
            message: 'Payment & Bank configurations saved! Changes are now live on the member deposit screen.',
            settings: updated
        });
    } catch (err) {
        return handleRouteError(res, err, 'ADMIN_PAYMENT_SETTINGS');
    }
});

app.get('/api/admin/users/search', adminAuth, async (req, res) => {
    try {
        const q = String(req.query.q || '').trim().slice(0, 100);
        if (!q) return res.json({ users: [] });

        const safePattern = escapeRegex(q);
        const orFilters = [
            { username: { $regex: safePattern, $options: 'i' } },
            { email: { $regex: safePattern, $options: 'i' } }
        ];
        if (isValidObjectId(q)) {
            orFilters.push({ _id: q });
        }

        const users = await User.find({ $or: orFilters })
            .select('_id username email phone availableBalance referralCode createdAt')
            .limit(10);

        res.json({ users });
    } catch (err) {
        return handleRouteError(res, err, 'ADMIN_USER_SEARCH');
    }
});

app.post('/api/admin/deposits/manual-credit', adminAuth, async (req, res) => {
    try {
        const {
            userId,
            amountReceived,
            paymentCurrency,
            paymentMethod,
            txidOrReference,
            adminNote
        } = req.body;

        if (!userId || !isValidObjectId(userId)) {
            return res.status(400).json({ error: 'Valid target user is required.' });
        }

        const rawAmount = Number(amountReceived);
        if (!isFinite(rawAmount) || rawAmount <= 0) {
            return res.status(400).json({ error: 'Specify a valid positive amount received.' });
        }

        const cleanNote = String(adminNote || '').trim().slice(0, 500);
        if (cleanNote.length < 5) {
            return res.status(400).json({ error: 'An explanation or internal audit note (min 5 characters) is mandatory for manual credits.' });
        }

        const user = await User.findById(userId);
        if (!user) return res.status(404).json({ error: 'Target user account not found.' });

        const settings = await ensureSystemSettings();
        const normalizedEvmRef = normalizeEvmTxid(txidOrReference);
        const cleanRef = normalizedEvmRef
            ? normalizedEvmRef
            : (txidOrReference && String(txidOrReference).trim())
                ? String(txidOrReference).trim().slice(0, 120)
                : `MCRED-${Date.now()}-${crypto.randomBytes(3).toString('hex').toUpperCase()}`;

        let existingAudit;
        let existingTx;
        if (normalizedEvmRef) {
            const txidMatchRegex = new RegExp(`^(?:0x)?${normalizedEvmRef.slice(2)}$`, 'i');
            existingAudit = await ManualCreditAudit.findOne({ txidOrReference: txidMatchRegex });
            existingTx = await Transaction.findOne({
                $or: [{ txid: txidMatchRegex }, { reference: txidMatchRegex }],
                status: { $in: ['COMPLETED', 'MANUALLY_CREDITED'] }
            });
        } else {
            existingAudit = await ManualCreditAudit.findOne({ txidOrReference: cleanRef });
            existingTx = await Transaction.findOne({
                $or: [{ txid: cleanRef }, { reference: cleanRef }],
                status: { $in: ['COMPLETED', 'MANUALLY_CREDITED'] }
            });
        }

        if (existingAudit || existingTx) {
            return res.status(400).json({
                error: `Duplicate Prevention: TXID or Reference "${cleanRef}" has already been credited.`
            });
        }

        let usdToCredit = 0;
        const rate = Number(settings.nairaExchangeRate) || 1500;
        if (paymentCurrency === 'NGN') {
            usdToCredit = round2(rawAmount / rate);
        } else {
            usdToCredit = round3(rawAmount);
        }

        if (usdToCredit <= 0) {
            return res.status(400).json({ error: 'Calculated USD credit amount is too small.' });
        }

        const result = await runWithTransaction(async (session) => {
            let txRecord;
            try {
                txRecord = await createDoc(
                    Transaction,
                    {
                        userId: user._id,
                        type: 'DEPOSIT',
                        amount: usdToCredit,
                        requestedAmount: usdToCredit,
                        adjustedAmount: usdToCredit,
                        fee: 0,
                        netAmount: usdToCredit,
                        paymentMethod: paymentMethod === 'NGN_BANK' ? 'NGN_BANK' : 'USDT_BEP20',
                        paymentCurrency: paymentCurrency === 'NGN' ? 'NGN' : 'USDT',
                        usdtNetwork: paymentMethod === 'USDT_BEP20' ? 'BEP20' : '',
                        isUsdtDeposit: paymentMethod === 'USDT_BEP20',
                        isNairaDeposit: paymentMethod === 'NGN_BANK',
                        nairaRequestedAmount: paymentCurrency === 'NGN' ? rawAmount : 0,
                        exchangeRateUsed: paymentCurrency === 'NGN' ? rate : 1,
                        reference: cleanRef,
                        txid: cleanRef,
                        status: 'MANUALLY_CREDITED',
                        creditedByAdmin: req.adminUsername,
                        adminNote: cleanNote,
                        description: `Manually Credited Deposit (${paymentCurrency === 'NGN' ? `₦${rawAmount.toLocaleString()} -> $${usdToCredit.toFixed(2)}` : `${usdToCredit.toFixed(3)} USDT`}) — Ref: ${cleanRef}`
                    },
                    session
                );
            } catch (txErr) {
                if (txErr && txErr.code === 11000) {
                    throw new HttpError(400, `Duplicate Prevention: TXID or Reference "${cleanRef}" has already been credited.`);
                }
                throw txErr;
            }

            let auditEntry;
            try {
                auditEntry = await createDoc(
                    ManualCreditAudit,
                    {
                        userId: user._id,
                        transactionId: txRecord._id,
                        usdAmountCredited: usdToCredit,
                        rawAmountReceived: rawAmount,
                        paymentCurrency: paymentCurrency === 'NGN' ? 'NGN' : 'USDT',
                        paymentMethod: paymentMethod === 'NGN_BANK' ? 'NGN_BANK' : 'USDT_BEP20',
                        txidOrReference: cleanRef,
                        adminIdentifier: req.adminUsername,
                        adminNote: cleanNote
                    },
                    session
                );
            } catch (auditErr) {
                if (!session) {
                    await Transaction.findByIdAndDelete(txRecord._id);
                }
                if (auditErr && auditErr.code === 11000) {
                    throw new HttpError(400, `Duplicate Prevention: TXID or Reference "${cleanRef}" has already been credited.`);
                }
                throw auditErr;
            }

            const updatedUser = await User.findByIdAndUpdate(
                user._id,
                buildBalanceIncPipeline(usdToCredit),
                withSession(session, { new: true })
            );

            await createDoc(
                Notification,
                {
                    userId: user._id,
                    title: 'Deposit Manually Credited by Admin',
                    message: `Your wallet has been credited with $${usdToCredit.toFixed(3)} USD (${paymentMethod === 'NGN_BANK' ? 'NGN Bank Deposit' : 'USDT BEP20'}). Ref: ${cleanRef}.`
                },
                session
            );

            await logAdminAction(
                req,
                {
                    action: 'MANUAL_CREDIT',
                    targetUserId: user._id,
                    details: `Credited $${usdToCredit.toFixed(3)} USD to ${user.username} (${paymentMethod === 'NGN_BANK' ? 'NGN_BANK' : 'USDT_BEP20'}, Ref: ${cleanRef}). Note: ${cleanNote}`
                },
                session
            );

            return { txRecord, auditEntry, updatedUser };
        });

        res.json({
            message: `Successfully credited $${usdToCredit.toFixed(3)} USD to ${user.username} (Status: MANUALLY_CREDITED).`,
            transaction: result.txRecord,
            auditEntry: result.auditEntry,
            newBalance: result.updatedUser ? result.updatedUser.availableBalance : user.availableBalance
        });
    } catch (err) {
        return handleRouteError(res, err, 'ADMIN_MANUAL_CREDIT');
    }
});

app.post('/api/admin/deposits/:id/decision', adminAuth, async (req, res) => {
    try {
        if (!isValidObjectId(req.params.id)) {
            return res.status(400).json({ error: 'Invalid deposit ID.' });
        }

        const { decision, adminNote } = req.body;
        if (!['APPROVE', 'REJECT'].includes(decision)) {
            return res.status(400).json({ error: 'Invalid decision.' });
        }

        const cleanNote = adminNote ? String(adminNote).trim().slice(0, 500) : '';
        const newStatus = decision === 'APPROVE' ? 'COMPLETED' : 'REJECTED';
        const updateData = {
            status: newStatus,
            creditedByAdmin: req.adminUsername
        };
        if (cleanNote) updateData.adminNote = cleanNote;

        const message = await runWithTransaction(async (session) => {
            const tx = await Transaction.findOneAndUpdate(
                {
                    _id: req.params.id,
                    type: 'DEPOSIT',
                    status: { $in: ['PENDING', 'PROCESSING'] }
                },
                { $set: updateData },
                withSession(session, { new: true })
            );

            if (!tx) {
                const checkTx = await Transaction.findById(req.params.id).session(session);
                if (!checkTx || checkTx.type !== 'DEPOSIT') {
                    throw new HttpError(404, 'Deposit transaction not found.');
                }
                throw new HttpError(400, `Deposit is already ${checkTx.status}.`);
            }

            if (decision === 'APPROVE') {
                const user = await User.findByIdAndUpdate(
                    tx.userId,
                    buildBalanceIncPipeline(tx.amount),
                    withSession(session, { new: true })
                );

                if (user) {
                    await createDoc(
                        Notification,
                        {
                            userId: user._id,
                            title: 'Deposit Approved & Credited!',
                            message: `Your deposit of $${tx.amount.toFixed(2)} USD (Ref: ${tx.reference}) has been approved and credited to your wallet.`
                        },
                        session
                    );
                }

                await logAdminAction(
                    req,
                    {
                        action: 'DEPOSIT_APPROVE',
                        targetUserId: tx.userId,
                        details: `Approved deposit ${tx.reference} for $${tx.amount.toFixed(2)} USD${cleanNote ? `. Note: ${cleanNote}` : ''}`
                    },
                    session
                );

                return `Deposit ${tx.reference} approved and $${tx.amount.toFixed(2)} credited!`;
            } else {
                const user = await User.findById(tx.userId).session(session);
                if (user) {
                    await createDoc(
                        Notification,
                        {
                            userId: user._id,
                            title: 'Deposit Request Rejected',
                            message: `Your deposit request (${tx.reference}) was rejected.${cleanNote ? ' Note: ' + cleanNote : ''}`
                        },
                        session
                    );
                }

                await logAdminAction(
                    req,
                    {
                        action: 'DEPOSIT_REJECT',
                        targetUserId: tx.userId,
                        details: `Rejected deposit ${tx.reference} ($${tx.amount.toFixed(2)} USD)${cleanNote ? `. Note: ${cleanNote}` : ''}`
                    },
                    session
                );

                return `Deposit ${tx.reference} marked as REJECTED.`;
            }
        });

        return res.json({ message });
    } catch (err) {
        return handleRouteError(res, err, 'ADMIN_DEPOSIT_DECISION');
    }
});

app.post('/api/admin/hot-window', adminAuth, async (req, res) => {
    try {
        const { forceHotWindowOpen, resetSlots, verifiedPromotionalBudget } = req.body;
        const update = {};
        if (forceHotWindowOpen !== undefined) update.forceHotWindowOpen = Boolean(forceHotWindowOpen);
        if (verifiedPromotionalBudget !== undefined) {
            const parsedBudget = Number(verifiedPromotionalBudget);
            if (!isFinite(parsedBudget) || parsedBudget < 0) {
                return res.status(400).json({ error: 'Promotional budget must be a valid non-negative number.' });
            }
            update.verifiedPromotionalBudget = round2(parsedBudget);
        }

        const settings = await SystemSetting.findOneAndUpdate(
            { key: 'GLOBAL_CONFIG' },
            update,
            { new: true, upsert: true }
        );

        if (resetSlots) {
            await PackagePlan.updateMany({ category: 'HOT' }, { $set: { slotsClaimed: 0 } });
        }

        await logAdminAction(req, {
            action: 'HOT_WINDOW_UPDATE',
            details: `ForceOpen=${settings.forceHotWindowOpen}, PromoBudget=$${settings.verifiedPromotionalBudget.toFixed(2)}, ResetSlots=${Boolean(resetSlots)}`
        });

        res.json({
            message: `Settings updated (${settings.forceHotWindowOpen ? 'FORCE OPEN' : 'AUTO SUNDAY'})${resetSlots ? ' & Slots Reset!' : ''}`,
            settings
        });
    } catch (err) {
        return handleRouteError(res, err, 'ADMIN_HOT_WINDOW');
    }
});

app.post('/api/admin/withdrawals/:id/decision', adminAuth, async (req, res) => {
    try {
        if (!isValidObjectId(req.params.id)) {
            return res.status(400).json({ error: 'Invalid withdrawal ID.' });
        }

        const { decision, payoutTxid } = req.body;
        if (!['APPROVE', 'REJECT'].includes(decision)) {
            return res.status(400).json({ error: 'Invalid decision' });
        }

        const cleanPayoutTxid = payoutTxid ? String(payoutTxid).trim().slice(0, 120) : '';
        const updateData = {
            status: decision === 'APPROVE' ? 'COMPLETED' : 'REJECTED',
            creditedByAdmin: req.adminUsername
        };
        if (decision === 'APPROVE' && cleanPayoutTxid) {
            updateData.txid = cleanPayoutTxid;
        }

        const message = await runWithTransaction(async (session) => {
            const tx = await Transaction.findOneAndUpdate(
                {
                    _id: req.params.id,
                    type: 'WITHDRAWAL',
                    status: 'PENDING'
                },
                { $set: updateData },
                withSession(session, { new: true })
            );

            if (!tx) {
                throw new HttpError(400, 'Pending withdrawal not found');
            }

            const netPayout = round2(tx.amount - tx.fee);

            if (decision === 'APPROVE') {
                const user = await User.findByIdAndUpdate(
                    tx.userId,
                    [
                        {
                            $set: {
                                totalWithdrawals: {
                                    $round: [{ $add: [{ $ifNull: ['$totalWithdrawals', 0] }, netPayout] }, 2]
                                }
                            }
                        }
                    ],
                    withSession(session, { new: true })
                );
                const targetAddr = tx.withdrawalAddress || (user ? user.usdtWithdrawalAddress : '');

                if (user) {
                    await createDoc(
                        Notification,
                        {
                            userId: user._id,
                            title: 'USDT (BEP20) Withdrawal Approved & Sent!',
                            message: `Your withdrawal of ${netPayout.toFixed(2)} USDT (after 5% fee) has been sent to your BEP20 wallet (${targetAddr}).`
                        },
                        session
                    );
                }

                await logAdminAction(
                    req,
                    {
                        action: 'WITHDRAWAL_APPROVE',
                        targetUserId: tx.userId,
                        details: `Approved withdrawal ${tx.reference} (${netPayout.toFixed(2)} USDT net to ${targetAddr})${cleanPayoutTxid ? `, TXID: ${cleanPayoutTxid}` : ''}`
                    },
                    session
                );

                return `USDT (BEP20) Withdrawal of ${netPayout.toFixed(2)} USDT marked as COMPLETED!`;
            } else {
                const user = await User.findByIdAndUpdate(
                    tx.userId,
                    buildBalanceIncPipeline(tx.amount),
                    withSession(session, { new: true })
                );

                if (user) {
                    await createDoc(
                        Notification,
                        {
                            userId: user._id,
                            title: 'Withdrawal Rejected & Refunded',
                            message: `Your withdrawal request of $${tx.amount.toFixed(2)} USDT was rejected and refunded to your available balance.`
                        },
                        session
                    );
                }

                await logAdminAction(
                    req,
                    {
                        action: 'WITHDRAWAL_REJECT',
                        targetUserId: tx.userId,
                        details: `Rejected withdrawal ${tx.reference} and refunded $${tx.amount.toFixed(2)} USD`
                    },
                    session
                );

                return 'Withdrawal rejected and funds returned to member balance';
            }
        });

        return res.json({ message });
    } catch (err) {
        return handleRouteError(res, err, 'ADMIN_WITHDRAWAL_DECISION');
    }
});

app.patch('/api/admin/packages/:id', adminAuth, async (req, res) => {
    try {
        if (!isValidObjectId(req.params.id)) {
            return res.status(400).json({ error: 'Invalid package ID.' });
        }

        const existingPlan = await PackagePlan.findById(req.params.id);
        if (!existingPlan) return res.status(404).json({ error: 'Package not found' });

        const { name, price, dailyIncome, durationDays, isLocked, purchaseLimit, totalSlots, resetClaimed } = req.body;
        const updateFields = {};

        if (name !== undefined) {
            updateFields.name = String(name).trim().slice(0, 60);
        }
        if (price !== undefined) {
            const parsedPrice = round2(Number(price));
            if (!Number.isFinite(parsedPrice) || parsedPrice <= 0) {
                return res.status(400).json({ error: 'Package amount must be a valid positive number.' });
            }
            updateFields.price = parsedPrice;
        }
        if (dailyIncome !== undefined) {
            const parsedDaily = round2(Number(dailyIncome));
            if (!Number.isFinite(parsedDaily) || parsedDaily <= 0) {
                return res.status(400).json({ error: 'Daily income must be a valid positive number.' });
            }
            updateFields.dailyIncome = parsedDaily;
        }
        if (durationDays !== undefined) {
            const parsedDays = Math.floor(Number(durationDays));
            if (!Number.isFinite(parsedDays) || parsedDays < 1) {
                return res.status(400).json({ error: 'Duration must be at least 1 day.' });
            }
            updateFields.durationDays = parsedDays;
        }

        if (updateFields.dailyIncome !== undefined || updateFields.durationDays !== undefined) {
            const effDaily = updateFields.dailyIncome ?? existingPlan.dailyIncome;
            const effDays = updateFields.durationDays ?? existingPlan.durationDays;
            updateFields.totalPayout = round2(effDaily * effDays);
        }

        if (isLocked !== undefined) updateFields.isLocked = Boolean(isLocked);
        if (purchaseLimit !== undefined) updateFields.purchaseLimit = Math.max(1, Math.floor(Number(purchaseLimit)) || 1);
        if (totalSlots !== undefined) updateFields.totalSlots = Math.max(0, Math.floor(Number(totalSlots)) || 0);
        if (resetClaimed) updateFields.slotsClaimed = 0;

        const plan = await PackagePlan.findByIdAndUpdate(req.params.id, { $set: updateFields }, { new: true });
        const displayName = (plan.name && plan.name.trim()) ? plan.name.trim() : `$${plan.price} Package`;

        await logAdminAction(req, {
            action: 'PACKAGE_UPDATE',
            details: `Updated ${plan.category} "${displayName}" ($${plan.price}, daily=$${plan.dailyIncome}, days=${plan.durationDays}, locked=${plan.isLocked}, limit=${plan.purchaseLimit}, slots=${plan.slotsClaimed}/${plan.totalSlots})`
        });

        res.json({ message: `${plan.category} "${displayName}" updated successfully`, plan });
    } catch (err) {
        return handleRouteError(res, err, 'ADMIN_PACKAGE_UPDATE');
    }
});

app.post('/api/admin/users/:id/reward', adminAuth, async (req, res) => {
    try {
        if (!isValidObjectId(req.params.id)) {
            return res.status(400).json({ error: 'Invalid user ID.' });
        }

        const amount = round2(Number(req.body.amount));
        const note = String(req.body.note || 'LTRIX Verified Weekly Promotional Reward').trim().slice(0, 300);
        if (!isFinite(amount) || amount <= 0) return res.status(400).json({ error: 'Enter a valid positive reward amount' });

        const creditedUser = await runWithTransaction(async (session) => {
            const user = await User.findByIdAndUpdate(
                req.params.id,
                buildBalanceIncPipeline(amount),
                withSession(session, { new: true })
            );
            if (!user) throw new HttpError(404, 'User not found');

            await createDoc(
                Transaction,
                {
                    userId: user._id,
                    type: 'WEEKLY_REWARD',
                    amount,
                    fee: 0,
                    netAmount: amount,
                    description: note,
                    creditedByAdmin: req.adminUsername,
                    status: 'COMPLETED'
                },
                session
            );

            await createDoc(
                Notification,
                {
                    userId: user._id,
                    title: 'Weekly Promotional Reward Credited!',
                    message: `You received a $${amount.toFixed(2)} USD reward: ${note}`
                },
                session
            );

            await logAdminAction(
                req,
                {
                    action: 'USER_REWARD',
                    targetUserId: user._id,
                    details: `Credited promotional reward of $${amount.toFixed(2)} USD to ${user.username}. Note: ${note}`
                },
                session
            );

            return user;
        });

        res.json({ message: `Credited $${amount.toFixed(2)} to ${creditedUser.username}` });
    } catch (err) {
        return handleRouteError(res, err, 'ADMIN_USER_REWARD');
    }
});

app.post('/api/admin/tickets/:id/reply', adminAuth, async (req, res) => {
    try {
        if (!isValidObjectId(req.params.id)) {
            return res.status(400).json({ error: 'Invalid ticket ID.' });
        }

        const adminReply = String(req.body.adminReply || '').trim().slice(0, 2000);
        if (!adminReply) return res.status(400).json({ error: 'Reply message is required.' });

        const ticket = await Ticket.findByIdAndUpdate(
            req.params.id,
            { adminReply, status: 'RESOLVED' },
            { new: true }
        );
        if (!ticket) return res.status(404).json({ error: 'Ticket not found' });

        await Notification.create({
            userId: ticket.userId,
            title: `Support Ticket Resolved (${ticket.ticketRef || ticket.subject})`,
            message: `LTRIX Support Reply: ${adminReply}`
        });

        await logAdminAction(req, {
            action: 'TICKET_REPLY',
            targetUserId: ticket.userId,
            details: `Resolved ticket ${ticket.ticketRef || ticket._id}`
        });

        res.json({ message: 'Ticket resolved and member notified', ticket });
    } catch (err) {
        return handleRouteError(res, err, 'ADMIN_TICKET_REPLY');
    }
});

// --- ADMIN COUPON MANAGEMENT ---

app.post('/api/admin/coupons', adminAuth, async (req, res) => {
    try {
        const amount = round2(Number(req.body.amount));
        if (!Number.isFinite(amount) || amount < 0.01 || amount > 1000000) {
            return res.status(400).json({ error: 'Enter a valid coupon amount between $0.01 and $1,000,000.' });
        }

        let expiresAt = null;
        if (req.body.expiresAt) {
            const parsedDate = new Date(req.body.expiresAt);
            if (Number.isNaN(parsedDate.getTime()) || parsedDate <= new Date()) {
                return res.status(400).json({ error: 'Expiration date must be a valid future date.' });
            }
            expiresAt = parsedDate;
        }

        let createdCoupon = null;
        for (let attempt = 0; attempt < 5; attempt++) {
            const generatedCode = `LTRIX-${crypto.randomBytes(4).toString('hex').toUpperCase()}`;
            try {
                createdCoupon = await Coupon.create({
                    code: generatedCode,
                    amount,
                    status: 'ACTIVE',
                    expiresAt,
                    createdBy: req.adminUsername
                });
                break;
            } catch (err) {
                if (err && err.code === 11000) continue;
                throw err;
            }
        }

        if (!createdCoupon) {
            return res.status(500).json({ error: 'Failed to generate a unique coupon code. Please try again.' });
        }

        await logAdminAction(req, {
            action: 'COUPON_CREATE',
            details: `Generated coupon ${createdCoupon.code} for $${amount.toFixed(2)} USD${expiresAt ? ` (Expires: ${expiresAt.toISOString()})` : ''}`
        });

        res.json({
            message: `Coupon ${createdCoupon.code} ($${amount.toFixed(2)}) generated successfully!`,
            coupon: createdCoupon
        });
    } catch (err) {
        return handleRouteError(res, err, 'ADMIN_COUPON_CREATE');
    }
});

app.delete('/api/admin/coupons/:id', adminAuth, async (req, res) => {
    try {
        if (!isValidObjectId(req.params.id)) {
            return res.status(400).json({ error: 'Invalid coupon ID.' });
        }

        const coupon = await Coupon.findById(req.params.id);
        if (!coupon) return res.status(404).json({ error: 'Coupon not found.' });
        if (coupon.status === 'REDEEMED') {
            return res.status(400).json({ error: 'Redeemed coupons cannot be deleted or modified.' });
        }

        await Coupon.findByIdAndDelete(req.params.id);

        await logAdminAction(req, {
            action: 'COUPON_DELETE',
            details: `Deleted unredeemed coupon ${coupon.code} ($${coupon.amount.toFixed(2)} USD)`
        });

        res.json({ message: `Coupon ${coupon.code} deleted.` });
    } catch (err) {
        return handleRouteError(res, err, 'ADMIN_COUPON_DELETE');
    }
});

// --- ADMIN VENDOR TELEGRAM MANAGEMENT ---

app.post('/api/admin/vendors', adminAuth, async (req, res) => {
    try {
        const name = String(req.body.name || '').trim().slice(0, 80);
        if (!name || name.length < 2) {
            return res.status(400).json({ error: 'Vendor name must be at least 2 characters.' });
        }

        const telegramLink = validateTelegramUrl(req.body.telegramLink);
        const isActive = req.body.isActive !== undefined ? Boolean(req.body.isActive) : true;

        const vendor = await Vendor.create({ name, telegramLink, isActive });

        await logAdminAction(req, {
            action: 'VENDOR_CREATE',
            details: `Added vendor "${vendor.name}" (${vendor.telegramLink}, Active=${vendor.isActive})`
        });

        res.json({ message: `Vendor "${vendor.name}" added successfully!`, vendor });
    } catch (err) {
        return handleRouteError(res, err, 'ADMIN_VENDOR_CREATE');
    }
});

app.patch('/api/admin/vendors/:id', adminAuth, async (req, res) => {
    try {
        if (!isValidObjectId(req.params.id)) {
            return res.status(400).json({ error: 'Invalid vendor ID.' });
        }

        const update = { updatedAt: new Date() };
        if (req.body.name !== undefined) {
            const name = String(req.body.name).trim().slice(0, 80);
            if (name.length < 2) {
                return res.status(400).json({ error: 'Vendor name must be at least 2 characters.' });
            }
            update.name = name;
        }
        if (req.body.telegramLink !== undefined) {
            update.telegramLink = validateTelegramUrl(req.body.telegramLink);
        }
        if (req.body.isActive !== undefined) {
            update.isActive = Boolean(req.body.isActive);
        }

        const vendor = await Vendor.findByIdAndUpdate(req.params.id, { $set: update }, { new: true });
        if (!vendor) return res.status(404).json({ error: 'Vendor not found.' });

        await logAdminAction(req, {
            action: 'VENDOR_UPDATE',
            details: `Updated vendor "${vendor.name}" (${vendor.telegramLink}, Active=${vendor.isActive})`
        });

        res.json({ message: `Vendor "${vendor.name}" updated.`, vendor });
    } catch (err) {
        return handleRouteError(res, err, 'ADMIN_VENDOR_UPDATE');
    }
});

app.delete('/api/admin/vendors/:id', adminAuth, async (req, res) => {
    try {
        if (!isValidObjectId(req.params.id)) {
            return res.status(400).json({ error: 'Invalid vendor ID.' });
        }

        const vendor = await Vendor.findByIdAndDelete(req.params.id);
        if (!vendor) return res.status(404).json({ error: 'Vendor not found.' });

        await logAdminAction(req, {
            action: 'VENDOR_DELETE',
            details: `Deleted vendor "${vendor.name}" (${vendor.telegramLink})`
        });

        res.json({ message: `Vendor "${vendor.name}" deleted.` });
    } catch (err) {
        return handleRouteError(res, err, 'ADMIN_VENDOR_DELETE');
    }
});

// ==========================================
// 8. AUTOMATED 24-HOUR PAYOUT & SUNDAY RESET CRON
// ==========================================
let isPayoutCronRunning = false;

cron.schedule('* * * * *', async () => {
    if (isPayoutCronRunning) return;
    isPayoutCronRunning = true;

    try {
        const now = new Date();
        const duePackages = await ActivePackage.find({
            status: 'ACTIVE',
            nextPayoutAt: { $lte: now }
        });

        for (const pkg of duePackages) {
            const nextDayCount = pkg.daysCredited + 1;
            const isCompleting = nextDayCount >= pkg.durationDays;
            const nextScheduledPayout = new Date(pkg.nextPayoutAt.getTime() + 24 * 60 * 60 * 1000);

            try {
                await runWithTransaction(async (session) => {
                    const claimedPkg = await ActivePackage.findOneAndUpdate(
                        {
                            _id: pkg._id,
                            status: 'ACTIVE',
                            daysCredited: pkg.daysCredited,
                            nextPayoutAt: pkg.nextPayoutAt
                        },
                        {
                            $set: {
                                daysCredited: nextDayCount,
                                status: isCompleting ? 'COMPLETED' : 'ACTIVE',
                                nextPayoutAt: nextScheduledPayout
                            }
                        },
                        withSession(session, { new: true })
                    );

                    if (!claimedPkg) return;

                    const label = claimedPkg.category === 'HOT' ? '🔥 HOT' : 'LTRIX';

                    await User.findByIdAndUpdate(
                        claimedPkg.userId,
                        buildBalanceIncPipeline(claimedPkg.dailyIncome),
                        withSession(session, { new: true })
                    );

                    await createDoc(
                        Transaction,
                        {
                            userId: claimedPkg.userId,
                            type: 'DAILY_INCOME',
                            amount: claimedPkg.dailyIncome,
                            fee: 0,
                            netAmount: claimedPkg.dailyIncome,
                            description: `${label} Daily Income (Day ${claimedPkg.daysCredited}/${claimedPkg.durationDays}) - $${claimedPkg.price} Package`
                        },
                        session
                    );

                    if (isCompleting) {
                        await createDoc(
                            Notification,
                            {
                                userId: claimedPkg.userId,
                                title: `${label} Package Completed`,
                                message: `Your $${claimedPkg.price} package has completed all ${claimedPkg.durationDays} payout cycles.`
                            },
                            session
                        );
                    } else {
                        await createDoc(
                            Notification,
                            {
                                userId: claimedPkg.userId,
                                title: `${label} Daily Income Credited`,
                                message: `$${claimedPkg.dailyIncome.toFixed(2)} credited for Day ${claimedPkg.daysCredited}/${claimedPkg.durationDays} of your $${claimedPkg.price} package.`
                            },
                            session
                        );
                    }
                });
            } catch (pkgErr) {
                console.error(`Error crediting daily payout for package ${pkg._id}:`, pkgErr);
            }
        }
    } catch (err) {
        console.error('Error processing LTRIX daily payouts:', err);
    } finally {
        isPayoutCronRunning = false;
    }
});

cron.schedule('59 8 * * 0', async () => {
    try {
        await PackagePlan.updateMany({ category: 'HOT' }, { $set: { slotsClaimed: 0 } });
        console.log('Sunday Hot Plan slots reset for 9:00 AM WAT opening.');
    } catch (err) {
        console.error('Error resetting Sunday Hot Plan slots:', err);
    }
}, {
    timezone: 'Africa/Lagos'
});

const PORT = process.env.PORT || 5000;
app.listen(PORT, () => console.log(`LTRIX Server running on http://localhost:${PORT}`));