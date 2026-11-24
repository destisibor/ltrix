require('dotenv').config();
const fs = require('fs');
const path = require('path');
const mongoose = require('mongoose');

const userSchema = new mongoose.Schema({
    username: String,
    email: String,
    phone: String,
    referralCode: String,
    referredBy: { type: mongoose.Schema.Types.ObjectId, ref: 'User', default: null },
    role: { type: String, default: 'USER' },
    status: { type: String, default: 'ACTIVE' },
    availableBalance: { type: Number, default: 0 },
    referralEarnings: { type: Number, default: 0 },
    totalWithdrawals: { type: Number, default: 0 },
    usdtWithdrawalAddress: { type: String, default: '' },
    createdAt: Date
});

const User = mongoose.model('User', userSchema);

function formatDateWAT(dateVal) {
    if (!dateVal) return 'N/A';
    return new Date(dateVal).toLocaleString('en-GB', {
        timeZone: 'Africa/Lagos',
        year: 'numeric',
        month: 'short',
        day: '2-digit',
        hour: '2-digit',
        minute: '2-digit',
        hour12: true
    });
}

function csvSafeCell(val) {
    const raw = String(val ?? '');
    const neutralized = /^[=+\-@\t\r]/.test(raw) ? `'${raw}` : raw;
    return `"${neutralized.replace(/"/g, '""')}"`;
}

async function listUsers() {
    if (!process.env.MONGO_URI) {
        console.error('Error: MONGO_URI is missing in your .env file.');
        process.exit(1);
    }

    const exportCsv = process.argv.includes('--csv');

    try {
        await mongoose.connect(process.env.MONGO_URI);
        console.log('Connected to MongoDB.\n');

        const users = await User.find()
            .select('username email phone referralCode referredBy role status availableBalance referralEarnings totalWithdrawals usdtWithdrawalAddress createdAt')
            .populate('referredBy', 'username')
            .sort({ createdAt: -1 })
            .lean();

        const roleCounts = { USER: 0, ADMIN: 0, SUPERADMIN: 0 };
        const statusCounts = { ACTIVE: 0, SUSPENDED: 0, LOCKED: 0 };
        let totalAvailableBalance = 0;
        let totalWithdrawals = 0;

        for (const u of users) {
            const roleKey = u.role || 'USER';
            const statusKey = u.status || 'ACTIVE';
            roleCounts[roleKey] = (roleCounts[roleKey] || 0) + 1;
            statusCounts[statusKey] = (statusCounts[statusKey] || 0) + 1;
            totalAvailableBalance += Number(u.availableBalance || 0);
            totalWithdrawals += Number(u.totalWithdrawals || 0);
        }

        console.log(`Total Signed-Up Users: ${users.length}`);
        console.log(`Roles:    USER=${roleCounts.USER} | ADMIN=${roleCounts.ADMIN} | SUPERADMIN=${roleCounts.SUPERADMIN}`);
        console.log(`Statuses: ACTIVE=${statusCounts.ACTIVE} | SUSPENDED=${statusCounts.SUSPENDED} | LOCKED=${statusCounts.LOCKED}`);
        console.log(`Combined Available Balance: $${totalAvailableBalance.toFixed(2)}`);
        console.log(`Combined Total Withdrawals: $${totalWithdrawals.toFixed(2)}\n`);

        if (users.length === 0) {
            console.log('No users found in the database.');
            return;
        }

        const tableRows = users.map((u, idx) => ({
            '#': idx + 1,
            Username: u.username || 'N/A',
            Email: u.email || 'N/A',
            Phone: u.phone || '-',
            Role: u.role || 'USER',
            Status: u.status || 'ACTIVE',
            Balance: `$${Number(u.availableBalance || 0).toFixed(2)}`,
            RefCode: u.referralCode || '-',
            ReferredBy: u.referredBy?.username || '-',
            SignedUpWAT: formatDateWAT(u.createdAt)
        }));

        console.table(tableRows);

        if (exportCsv) {
            const headers = [
                'Index',
                'UserId',
                'Username',
                'Email',
                'Phone',
                'Role',
                'Status',
                'AvailableBalance',
                'ReferralEarnings',
                'TotalWithdrawals',
                'ReferralCode',
                'ReferredBy',
                'UsdtWithdrawalAddress',
                'SignedUpISO'
            ];

            const lines = [headers.join(',')];
            users.forEach((u, idx) => {
                lines.push([
                    idx + 1,
                    csvSafeCell(u._id),
                    csvSafeCell(u.username),
                    csvSafeCell(u.email),
                    csvSafeCell(u.phone),
                    csvSafeCell(u.role || 'USER'),
                    csvSafeCell(u.status || 'ACTIVE'),
                    Number(u.availableBalance || 0).toFixed(3),
                    Number(u.referralEarnings || 0).toFixed(2),
                    Number(u.totalWithdrawals || 0).toFixed(2),
                    csvSafeCell(u.referralCode),
                    csvSafeCell(u.referredBy?.username || ''),
                    csvSafeCell(u.usdtWithdrawalAddress || ''),
                    csvSafeCell(u.createdAt ? new Date(u.createdAt).toISOString() : '')
                ].join(','));
            });

            const fileName = `ltrix-users-${Date.now()}.csv`;
            const outPath = path.join(__dirname, fileName);
            fs.writeFileSync(outPath, lines.join('\n'), 'utf8');
            console.log(`\nExported CSV report to: ${outPath}`);
        }
    } catch (err) {
        console.error('Failed to list users:', err.message);
        process.exitCode = 1;
    } finally {
        await mongoose.disconnect();
        console.log('\nDisconnected from MongoDB.');
    }
}

listUsers();