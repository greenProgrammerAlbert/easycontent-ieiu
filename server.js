import express from 'express';
import Database from 'better-sqlite3';
import multer from 'multer';
import crypto from 'crypto';
import path from 'path';
import fs from 'fs';
import { fileURLToPath } from 'url';
import cron from 'node-cron';
import { Bot, InlineKeyboard } from 'grammy';

const { BOT_TOKEN, BASE_URL, PORT = 3000, TZ = 'Asia/Yekaterinburg', TEAM_QUOTA_MB = '1024', TRUST_PROXY, BACKUP_TOKEN, RESTORE_ENABLED, RESTORE_MAX_MB } = process.env;
if (!BOT_TOKEN || !BASE_URL) { console.error('Задайте BOT_TOKEN и BASE_URL (см. .env.example)'); process.exit(1); }
if (BACKUP_TOKEN && BACKUP_TOKEN.length < 32) { console.error('BACKUP_TOKEN должен быть не короче 32 символов (например: openssl rand -hex 32)'); process.exit(1); }
if (RESTORE_ENABLED === '1' && !BACKUP_TOKEN) { console.error('RESTORE_ENABLED=1 требует BACKUP_TOKEN'); process.exit(1); }
const QUOTA = (Number(TEAM_QUOTA_MB) || 1024) * 1024 * 1024;
const RANK = { none: 0, worker: 1, admin: 2, super: 3, owner: 4 };
const RU = { none: 'нет доступа', worker: 'сотрудник', admin: 'админ', super: 'суперадмин', owner: 'создатель команды' };
const STATUSES = ['new', 'doing', 'done', 'archived'];
const TYPES = { jpg: 'image/jpeg', png: 'image/png', gif: 'image/gif', webp: 'image/webp', mp4: 'video/mp4', mov: 'video/quicktime', webm: 'video/webm', pdf: 'application/pdf' };
fs.mkdirSync('data/uploads', { recursive: true });

const db = new Database('data/app.db');
db.exec(`
create table if not exists users(id integer primary key, name text);
create table if not exists teams(id integer primary key autoincrement, name text, code text unique, created integer);
create table if not exists members(team integer, user integer, role text default 'none', primary key(team,user));
create table if not exists requests(team integer, user integer, by integer, ts integer, primary key(team,user));
create table if not exists transfers(team integer primary key, target integer, ts integer);
create table if not exists depts(id integer primary key autoincrement, team integer, name text);
create table if not exists tasks(id integer primary key autoincrement, team integer, dept integer, title text, descr text default '', due text default '', status text default 'new', color text default '#999999', tags text default '', assignees text default '[]', created integer);
create table if not exists comments(id integer primary key autoincrement, team integer, task integer, author integer, text text, files text default '[]', ts integer);
create table if not exists files(id text primary key, team integer, owner integer, name text, type text, size integer, attached integer default 0, ts integer);`);

const userColumns = new Set(db.prepare('pragma table_info(users)').all().map(column => column.name));
if (!userColumns.has('custom_name')) db.exec('alter table users add column custom_name text');

const one = (sql, ...a) => db.prepare(sql).get(...a);
const member = (team, user) => one('select * from members where team=? and user=?', team, user);
const nameOf = id => { const user = one('select name,custom_name from users where id=?', id); return user?.custom_name || user?.name || String(id); };
const teamName = id => one('select name from teams where id=?', id)?.name || '';
const ids = (sql, ...a) => db.prepare(sql).all(...a).map(x => x.user);
const owners = team => ids("select user from members where team=? and role='owner'", team);
const staff = team => ids("select user from members where team=? and role in ('owner','super','admin')", team);
const saveUser = (id, name) => db.prepare('insert into users(id,name) values(?,?) on conflict(id) do update set name=excluded.name').run(id, name);
const day = ms => new Date(ms).toLocaleDateString('sv', { timeZone: TZ });
// --- Дедлайны: due хранится как YYYY-MM-DD или YYYY-MM-DDTHH:MM (всё в часовом поясе TZ, без UTC-сдвига) ---
const DUE_RE = /^\d{4}-\d{2}-\d{2}(T\d{2}:\d{2})?$/;
// Смещение TZ (в минутах) на указанный момент — вычисляется через Intl, DST учитывается автоматически
const offAt = ms => {
  const p = Object.fromEntries(new Intl.DateTimeFormat('en-US', { timeZone: TZ, hour12: false, year: 'numeric', month: '2-digit', day: '2-digit', hour: '2-digit', minute: '2-digit', second: '2-digit' }).formatToParts(ms).map(x => [x.type, x.value]));
  return Math.round((Date.UTC(+p.year, +p.month - 1, +p.day, +p.hour % 24, +p.minute, +p.second) - ms) / 60000);
};
// Миллисекунды локального момента due в TZ; для date-only endOfDay=true даёт конец дня (23:59:59.999)
const dueMs = (due, endOfDay) => {
  if (!DUE_RE.test(due)) return NaN;
  const [y, mo, da] = due.slice(0, 10).split('-').map(Number), hh = +(due.slice(11, 13) || 0), mi = +(due.slice(14, 16) || 0);
  if (mo < 1 || mo > 12 || da < 1 || da > 31 || hh > 23 || mi > 59) return NaN;
  // проверка реального существования даты: 31.02 и т.п. дают другой день месяца
  const probe = new Date(Date.UTC(y, mo - 1, da)), pd = probe.getUTCFullYear() * 10000 + (probe.getUTCMonth() + 1) * 100 + probe.getUTCDate();
  if (pd !== y * 10000 + mo * 100 + da) return NaN;
  const base = Date.UTC(y, mo - 1, da, hh, mi) - offAt(Date.UTC(y, mo - 1, da, 12)) * 60000;
  if (!endOfDay) return base;
  // конец дня в TZ: и для старых YYYY-MM-DD, и для задач со временем (окно дайджеста)
  const eod = new Date(Date.UTC(y, mo - 1, da));
  do { eod.setUTCDate(eod.getUTCDate() + 1) } while (day(eod.getTime()) === day(base + 432e5));
  return eod.getTime() - 1;
};
// Человекочитаемый дедлайн для уведомлений бота: 25.12.2026 или 25.12.2026 18:00
const fmtDue = d => /^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}$/.test(d) ? d.slice(8, 10) + '.' + d.slice(5, 7) + '.' + d.slice(0, 4) + ' ' + d.slice(11) : d.split('-').reverse().join('.');
const newCode = () => crypto.randomBytes(6).toString('hex');
const clean = (v, max) => String(v ?? '').trim().slice(0, max);
const safeEq = (a, b) => { const x = Buffer.from(String(a)), y = Buffer.from(String(b)); return x.length === y.length && crypto.timingSafeEqual(x, y); };
const mayManage = (me, target) => target !== 'owner' && (me === 'owner' || (me === 'super' && target !== 'super') || (me === 'admin' && RANK[target] < 2));
// Назначать в ответственные можно только участников с ролью worker и выше (RANK >= 1)
const canAssign = (teamId, userId) => { const m = member(teamId, userId); return !!m && RANK[m.role] >= 1; };
const rmFile = id => fs.rmSync(path.join('data/uploads', id), { force: true });

// Файлы: тип определяется по содержимому, а не по имени и заявленному типу
function sniff(b) {
  const s = (t, o = 0) => b.subarray(o, o + t.length).equals(Buffer.from(t, 'latin1'));
  if (b[0] === 0xff && b[1] === 0xd8 && b[2] === 0xff) return 'jpg';
  if (s('\x89PNG\r\n\x1a\n')) return 'png';
  if (s('GIF87a') || s('GIF89a')) return 'gif';
  if (s('RIFF') && s('WEBP', 8)) return 'webp';
  if (s('%PDF-')) return 'pdf';
  if (s('ftyp', 4)) return s('qt', 8) ? 'mov' : 'mp4';
  if (b[0] === 0x1a && b[1] === 0x45 && b[2] === 0xdf && b[3] === 0xa3) return 'webm';
  return null;
}
// Ссылки на файлы подписаны и живут 30–60 минут
const SECRET = crypto.createHash('sha256').update('files:' + BOT_TOKEN).digest();
const sign = (id, exp) => crypto.createHmac('sha256', SECRET).update(id + '|' + exp).digest('base64url').slice(0, 32);
const urlFor = id => { const exp = (Math.floor(Date.now() / 18e5) + 2) * 18e5; return `/f/${id}?e=${exp}&s=${sign(id, exp)}`; };

const bot = new Bot(BOT_TOKEN);
bot.catch(e => console.error('bot:', e.message));
await bot.init();
const BOT_NAME = bot.botInfo.username;
const kb = () => new InlineKeyboard().webApp('Открыть задачи', BASE_URL);
const tell = (id, t, markup = kb()) => id && bot.api.sendMessage(id, t, markup ? { reply_markup: markup } : {}).catch(() => {});

function purge(team, user) {
  db.prepare('delete from members where team=? and user=?').run(team, user);
  db.prepare('delete from requests where team=? and user=?').run(team, user);
  db.prepare('delete from transfers where team=? and target=?').run(team, user);
  for (const t of db.prepare('select id,assignees from tasks where team=?').all(team)) {
    const as = JSON.parse(t.assignees);
    if (as.includes(user)) db.prepare('update tasks set assignees=? where id=?').run(JSON.stringify(as.filter(x => x !== user)), t.id);
  }
}

bot.command('start', async c => {
  saveUser(c.from.id, [c.from.first_name, c.from.last_name].filter(Boolean).join(' '));
  const code = (c.match || '').trim();
  if (code) {
    const t = one('select * from teams where code=?', code);
    if (!t) return c.reply('Ссылка недействительна или устарела. Попросите новую у руководителя.');
    if (!member(t.id, c.from.id)) {
      db.prepare("insert into members values(?,?,'none')").run(t.id, c.from.id);
      staff(t.id).forEach(i => tell(i, `${nameOf(c.from.id)} присоединился по ссылке в «${t.name}». Выдайте роль во вкладке «Команда».`));
    }
    return c.reply(`Вы в команде «${t.name}». Если доступа ещё нет, роль выдаст администратор.`, { reply_markup: kb() });
  }
  await c.reply('Трекер задач. Откройте приложение: создайте команду или войдите по ссылке-приглашению.', { reply_markup: kb() });
});
// Создатель команды подтверждает выдачу роли суперадмина кнопкой в чате
bot.callbackQuery(/^sup:([yn]):(\d+):(\d+)$/, async c => {
  const [, a, team, id] = c.match;
  if (!owners(team).includes(c.from.id)) return c.answerCallbackQuery('Только создатель команды');
  const r = one('select * from requests where team=? and user=?', team, id);
  if (!r) return c.editMessageText('Заявка уже обработана.');
  db.prepare('delete from requests where team=? and user=?').run(team, id);
  if (a === 'y') {
    db.prepare("update members set role='super' where team=? and user=?").run(team, id);
    tell(id, 'Вам выдана роль суперадмина.');
    tell(r.by, `Заявка подтверждена: ${nameOf(id)} теперь суперадмин.`);
  } else tell(r.by, `Заявка отклонена: ${nameOf(id)}.`);
  await c.editMessageText(a === 'y' ? 'Подтверждено ✅' : 'Отклонено ❌');
});
// Новый создатель принимает передачу роли в чате
bot.callbackQuery(/^own:([yn]):(\d+):(\d+)$/, async c => {
  const [, a, team, id] = c.match;
  const tr = one('select * from transfers where team=? and target=?', team, id);
  if (c.from.id !== Number(id) || !tr) return c.answerCallbackQuery('Запрос недействителен');
  db.prepare('delete from transfers where team=? and target=?').run(team, id);
  if (a === 'y') {
    const old = owners(team);
    db.transaction(() => {
      db.prepare("update members set role='super' where team=? and role='owner'").run(team);
      db.prepare("update members set role='owner' where team=? and user=?").run(team, id);
      db.prepare('delete from requests where team=? and user=?').run(team, id);
    })();
    old.forEach(o => tell(o, `${nameOf(id)} принял роль создателя «${teamName(team)}». Теперь вы суперадмин.`));
  } else owners(team).forEach(o => tell(o, `${nameOf(id)} отказался от роли создателя.`));
  await c.editMessageText(a === 'y' ? 'Вы создатель команды ✅' : 'Отклонено ❌');
});
bot.start().catch(e => console.error('bot start:', e.message));

const hits = new Map();
const limit = (name, max, windowMs, key) => (q, r, n) => {
  const k = name + ':' + key(q), now = Date.now();
  let e = hits.get(k);
  if (!e || e.t < now) e = { t: now + windowMs, c: 0 };
  hits.set(k, e);
  if (++e.c > max) return r.status(429).json({ error: 'Слишком много запросов, подождите' });
  n();
};
setInterval(() => { const now = Date.now(); for (const [k, e] of hits) if (e.t < now) hits.delete(k); }, 60000).unref();

function auth(req, res, next) {
  try {
    const p = new URLSearchParams(req.get('X-Init') || '');
    const hash = p.get('hash'); p.delete('hash');
    const s = [...p.entries()].map(([k, v]) => k + '=' + v).sort().join('\n');
    const key = crypto.createHmac('sha256', 'WebAppData').update(BOT_TOKEN).digest();
    if (!hash || !safeEq(crypto.createHmac('sha256', key).update(s).digest('hex'), hash) || Date.now() / 1000 - p.get('auth_date') > 86400) throw 0;
    const u = JSON.parse(p.get('user'));
    const name = [u.first_name, u.last_name].filter(Boolean).join(' ');
    saveUser(u.id, name);
    const team = Number(req.get('X-Team')) || 0;
    const customName = one('select custom_name from users where id=?', u.id)?.custom_name || '';
    req.u = { id: u.id, name: customName || name, telegramName: name, customName, team, role: member(team, u.id)?.role || null };
    next();
  } catch { res.status(401).json({ error: 'auth' }); }
}
const need = min => (q, r, n) => RANK[q.u.role] >= min ? n() : r.status(403).json({ error: 'Нет прав' });
const bad = (r, m) => r.status(400).json({ error: m });

const app = express();
app.disable('x-powered-by');
if (TRUST_PROXY) app.set('trust proxy', 1);
// --- Бэкап и восстановление (диск Render эфемерный, данные не переживают перезапуск) ---
// Без BACKUP_TOKEN служебные адреса отключены (404); с токеном: не более 10 попыток в минуту с одного IP
const backupAuth = [
  limit('admin', 10, 60000, q => q.ip),
  (q, r, n) => (!BACKUP_TOKEN ? r.status(404).end() : safeEq(q.get('x-backup-token') || '', BACKUP_TOKEN) ? n() : r.status(401).json({ error: 'auth' })),
];

// Горячий бэкап: копия базы через backup API + архив uploads, отдаётся tar.gz
app.get('/admin/backup', backupAuth, async (q, r) => {
  const tmp = '.backup-' + crypto.randomUUID();
  fs.mkdirSync(path.join('data', tmp), { recursive: true });
  try {
    await db.backup(path.join('data', tmp, 'app.db'));
    const { spawn } = await import('node:child_process');
    const tar = spawn('tar', ['czf', '-', '-C', 'data', tmp, 'uploads'], { stdio: ['ignore', 'pipe', 'inherit'] });
    r.set({
      'Content-Type': 'application/gzip',
      'Content-Disposition': "attachment; filename*=UTF-8''" + encodeURIComponent('easycontent-backup-' + day(Date.now()) + '.tar.gz'),
    });
    tar.stdout.pipe(r);
    await new Promise((res, rej) => {
      tar.on('error', rej);
      tar.on('close', c => (c === 0 ? res() : rej(new Error('tar exit ' + c))));
      r.on('close', res);
    });
  } catch (e) {
    console.error('backup:', e.message);
    if (!r.headersSent) r.status(500).json({ error: 'backup failed' });
  } finally {
    fs.rmSync(path.join('data', tmp), { recursive: true, force: true });
  }
});

// Восстановление: выключено по умолчанию (RESTORE_ENABLED=1). Архив пишется потоком на диск с ограничением размера.
app.put('/admin/restore', backupAuth, (q, r, n) => (RESTORE_ENABLED === '1' ? n() : r.status(404).end()), async (q, r) => {
  const cap = (Number(RESTORE_MAX_MB) || 500) * 1024 * 1024;
  if (Number(q.get('content-length')) > cap) return r.status(413).json({ error: 'архив слишком большой' });
  const stage = path.join('data', '.restore-' + crypto.randomUUID()), file = path.join(stage, 'b.tar.gz');
  fs.mkdirSync(stage, { recursive: true });
  let swapped = false;
  try {
    let size = 0;
    await new Promise((res, rej) => {
      const out = fs.createWriteStream(file);
      q.on('data', c => { size += c.length; if (size > cap) { rej(new Error('архив слишком большой')); q.destroy(); out.destroy(); } });
      q.on('error', rej); out.on('error', rej); out.on('finish', res);
      q.pipe(out);
    });
    const { execFile } = await import('node:child_process');
    const tar = args => new Promise((res, rej) => execFile('tar', args, { maxBuffer: 64 * 1024 * 1024 }, (e, out) => (e ? rej(e) : res(out))));
    const list = await tar(['tzvf', file]);
    if (list.split('\n').some(l => /^[lh]/.test(l) || /(^|[\s/])\.\.(\/|$)/.test(l))) throw new Error('архив содержит ссылки или недопустимые пути');
    await tar(['xzf', file, '-C', stage, '--no-same-owner']);
    const dir = fs.readdirSync(stage).find(d => d.startsWith('.backup-'));
    if (!dir || !fs.existsSync(path.join(stage, 'uploads'))) throw new Error('архив не содержит каталог бэкапа');
    const check = new Database(path.join(stage, dir, 'app.db'), { readonly: true, fileMustExist: true });
    const ok = check.pragma('integrity_check')[0]?.integrity_check === 'ok'
      && !!check.prepare("select 1 from sqlite_master where type='table' and name='tasks'").get();
    check.close();
    if (!ok) throw new Error('база повреждена или чужая');
    // Старые данные не удаляем, а откладываем в *.prev-<время>; после проверки их можно удалить вручную
    const ts = Date.now();
    db.close();
    swapped = true;
    const keep = n => { if (fs.existsSync(n)) fs.renameSync(n, n + '.prev-' + ts); };
    try {
      keep('data/app.db'); keep('data/uploads');
      for (const x of ['-wal', '-shm', '-journal']) fs.rmSync('data/app.db' + x, { force: true });
      fs.copyFileSync(path.join(stage, dir, 'app.db'), 'data/app.db');
      fs.cpSync(path.join(stage, 'uploads'), 'data/uploads', { recursive: true });
    } catch (e) {
      fs.rmSync('data/app.db', { force: true }); fs.rmSync('data/uploads', { recursive: true, force: true });
      if (fs.existsSync('data/app.db.prev-' + ts)) fs.renameSync('data/app.db.prev-' + ts, 'data/app.db');
      if (fs.existsSync('data/uploads.prev-' + ts)) fs.renameSync('data/uploads.prev-' + ts, 'data/uploads');
      throw e;
    }
    console.log('restore: данные восстановлены, перезапуск');
    r.json({ ok: true });
    setTimeout(() => shutdown('restore'), 500); // Render поднимет процесс заново
  } catch (e) {
    console.error('restore:', e.message);
    if (!r.headersSent) r.status(400).json({ error: 'restore failed: ' + e.message });
    if (swapped) setTimeout(() => shutdown('restore-failed'), 500);
  } finally {
    fs.rmSync(stage, { recursive: true, force: true });
  }
});
app.use((q, r, n) => { r.set({ 'X-Content-Type-Options': 'nosniff', 'Referrer-Policy': 'no-referrer' }); n(); });
app.use(express.json({ limit: '100kb' }));
const PUBLIC_DIR = path.join(path.dirname(fileURLToPath(import.meta.url)), 'public');
app.use(express.static(PUBLIC_DIR));
app.get('/', (q, r) => r.sendFile(path.join(PUBLIC_DIR, 'index.html')));

// Отдача файлов по подписанной временной ссылке
app.get('/f/:id', (q, r) => {
  const { id } = q.params, exp = Number(q.query.e);
  const f = /^[0-9a-f-]{36}\.[a-z0-9]{3,4}$/.test(id) && one('select * from files where id=?', id);
  if (!f || !(exp > Date.now()) || !safeEq(sign(id, exp), q.query.s || '')) return r.status(404).end();
  const media = f.type.startsWith('image/') || f.type.startsWith('video/');
  r.set({
    'Content-Type': f.type,
    'Content-Disposition': (media ? 'inline' : 'attachment') + "; filename*=UTF-8''" + encodeURIComponent(f.name),
    'Content-Security-Policy': "default-src 'none'; sandbox",
    'Cache-Control': 'private, max-age=600',
  });
  r.sendFile(path.resolve('data/uploads', id));
});

app.use('/api', limit('ip', 600, 60000, q => q.ip), auth, limit('user', 240, 60000, q => q.u.id));

app.get('/api/state', (q, r) => {
  const teams = db.prepare('select t.id,t.name,m.role from members m join teams t on t.id=m.team where m.user=?').all(q.u.id);
  const out = { me: { id: q.u.id, name: q.u.name, customName: q.u.customName, role: q.u.role || 'none' }, teams, team: null, invite: null, users: [], depts: [], tasks: [], comments: [], pending: [], transfer: null, names: {} };
  const t = q.u.role && one('select * from teams where id=?', q.u.team), rk = RANK[q.u.role] || 0;
  if (!t) return r.json(out);
  out.team = t.name;
  if (!rk) return r.json(out);
  const T = t.id;
  out.users = db.prepare("select u.id,coalesce(nullif(u.custom_name,''),u.name) as name,m.role from members m join users u on u.id=m.user where m.team=?").all(T).filter(u => rk >= 2 || u.role !== 'none');
  out.depts = db.prepare('select * from depts where team=?').all(T);
  const displayNames = Object.fromEntries(db.prepare("select id,coalesce(nullif(custom_name,''),name) as name from users where id in (select user from members where team=?)").all(T).map(u => [u.id, u.name]));
  out.tasks = db.prepare('select * from tasks where team=?').all(T).map(x => {
    const assignees = JSON.parse(x.assignees);
    return { ...x, assignees, assigneeNames: assignees.map(id => displayNames[id] || String(id)) };
  });
  const fl = Object.fromEntries(db.prepare('select id,name,type from files where team=?').all(T).map(f => [f.id, f]));
  out.comments = db.prepare('select * from comments where team=?').all(T).map(c => ({
    ...c, authorName: nameOf(c.author), files: JSON.parse(c.files).map(f => fl[f.id]).filter(Boolean).map(f => ({ url: urlFor(f.id), type: f.type, name: f.name })),
  }));
  for (const c of out.comments) if (!out.users.some(u => u.id === c.author)) out.names[c.author] = nameOf(c.author);
  if (rk >= 2) out.invite = `https://t.me/${BOT_NAME}?start=${t.code}`;
  if (rk >= 3) out.pending = ids('select user from requests where team=?', T);
  if (rk >= 4) out.transfer = one('select target from transfers where team=?', T)?.target || null;
  r.json(out);
});

app.patch('/api/profile', (q, r) => {
  if (typeof q.body?.customName !== 'string') return bad(r, 'Введите имя текстом');
  const customName = q.body.customName.trim();
  if (customName.length > 50) return bad(r, 'Имя должно быть не длиннее 50 символов');
  db.prepare('update users set custom_name=? where id=?').run(customName || null, q.u.id);
  const name = customName || q.u.telegramName;
  q.u.name = name;
  q.u.customName = customName;
  r.json({ name, customName });
});

app.post('/api/team', limit('team', 5, 3600000, q => q.u.id), (q, r) => {
  const name = clean(q.body.name, 60);
  if (!name) return bad(r, 'Введите название');
  if (one("select count(*) c from members where user=? and role='owner'", q.u.id).c >= 5) return bad(r, 'Можно создать не больше 5 команд');
  const id = db.prepare('insert into teams(name,code,created) values(?,?,?)').run(name, newCode(), Date.now()).lastInsertRowid;
  db.prepare("insert into members values(?,?,'owner')").run(id, q.u.id);
  r.json({ id });
});

app.post('/api/invite/reset', need(3), (q, r) => {
  db.prepare('update teams set code=? where id=?').run(newCode(), q.u.team);
  r.json({});
});

// Роли: админ ставит сотрудников; суперадмин ещё и админов; суперадмина выдаёт создатель
app.post('/api/role', need(2), (q, r) => {
  const me = q.u, T = me.team, target = Number(q.body.user), role = q.body.role, tm = member(T, target);
  if (!tm || !(role in RANK) || role === 'owner') return bad(r, 'bad');
  const tr = tm.role;
  if (target === me.id || !mayManage(me.role, tr)) return r.status(403).json({ error: 'Нет прав' });
  const isSuperReq = role === 'super' && me.role === 'super'; // путь подтверждения создателем — исключение из иерархии
  // Иерархия RANK: менять можно только на роль строго ниже своей; admin ставит лишь worker/none
  if (!isSuperReq && RANK[role] >= RANK[me.role]) return r.status(403).json({ error: 'Нет прав' });
  if (me.role === 'admin' && RANK[role] >= 2) return r.status(403).json({ error: 'Нет прав' });
  if (RANK[role] >= 2 && RANK[me.role] < 3) return r.status(403).json({ error: 'Нет прав' });
  if (isSuperReq) {
    db.prepare('insert or replace into requests values(?,?,?,?)').run(T, target, me.id, Date.now());
    const k = new InlineKeyboard().text('Подтвердить', `sup:y:${T}:${target}`).text('Отклонить', `sup:n:${T}:${target}`);
    owners(T).forEach(o => tell(o, `${me.name} просит выдать роль суперадмина: ${nameOf(target)}.`, k));
    return r.json({ pending: true });
  }
  db.prepare('delete from requests where team=? and user=?').run(T, target);
  db.prepare('update members set role=? where team=? and user=?').run(role, T, target);
  tell(target, `Ваша роль в трекере: ${RU[role]}.`);
  r.json({});
});

app.post('/api/member/remove', need(2), (q, r) => {
  const T = q.u.team, target = Number(q.body.user), tm = member(T, target);
  if (!tm || target === q.u.id || !mayManage(q.u.role, tm.role)) return r.status(403).json({ error: 'Нет прав' });
  purge(T, target);
  tell(target, `Вы исключены из команды «${teamName(T)}».`, null);
  r.json({});
});

app.post('/api/leave', (q, r) => {
  if (!q.u.role) return bad(r, 'Вы не в этой команде');
  if (q.u.role === 'owner') return bad(r, 'Создатель сначала должен передать роль другому участнику');
  purge(q.u.team, q.u.id);
  r.json({});
});

// Передача роли создателя: новый создатель должен принять её в боте
app.post('/api/owner/transfer', need(4), (q, r) => {
  const T = q.u.team, target = Number(q.body.user), tm = member(T, target);
  if (!tm || target === q.u.id || tm.role === 'none') return bad(r, 'Выберите участника с доступом');
  db.prepare('insert or replace into transfers values(?,?,?)').run(T, target, Date.now());
  const k = new InlineKeyboard().text('Принять', `own:y:${T}:${target}`).text('Отказаться', `own:n:${T}:${target}`);
  tell(target, `${q.u.name} предлагает вам стать создателем команды «${teamName(T)}».`, k);
  r.json({});
});

app.post('/api/dept', need(2), (q, r) => {
  const name = clean(q.body.name, 60);
  if (!name) return bad(r, 'Введите название');
  db.prepare('insert into depts(team,name) values(?,?)').run(q.u.team, name);
  r.json({});
});

app.post('/api/task', need(1), (q, r) => {
  const b = q.body, T = q.u.team;
  const title = clean(b.title, 200);
  if (!title) return bad(r, 'Нужно название');
  if (!STATUSES.includes(b.status) || (!b.id && b.status === 'archived')) return bad(r, 'Неверный статус');
  if (b.due && (!DUE_RE.test(b.due) || Number.isNaN(dueMs(String(b.due), false)))) return bad(r, 'Неверная дата');
  if (!one('select 1 from depts where id=? and team=?', b.dept, T)) return bad(r, 'Неверный отдел');
  const color = /^#[0-9a-f]{6}$/i.test(b.color) ? b.color : '#999999';
  const as = [...new Set((Array.isArray(b.assignees) ? b.assignees : []).slice(0, 30).map(Number))].filter(x => canAssign(T, x));
  const v = [b.dept, title, clean(b.descr, 5000), b.due || '', b.status, color, clean(b.tags, 200), JSON.stringify(as)];
  let old;
  if (b.id) {
    old = one('select * from tasks where id=? and team=?', b.id, T);
    if (!old) return r.status(404).json({ error: 'Задача не найдена' });
    db.prepare('update tasks set dept=?,title=?,descr=?,due=?,status=?,color=?,tags=?,assignees=? where id=?').run(...v, b.id);
  } else {
    db.prepare('insert into tasks(dept,title,descr,due,status,color,tags,assignees,team,created) values(?,?,?,?,?,?,?,?,?,?)').run(...v, T, Date.now());
  }
  if (old && old.status !== 'done' && b.status === 'done')
    as.filter(i => i !== q.u.id).forEach(i => tell(i, `Задача «${title}» закрыта (${q.u.name}).`));
  const was = JSON.parse(old?.assignees || '[]');
  as.filter(i => i !== q.u.id && !was.includes(i)).forEach(i => tell(i, `Новая задача: ${title}${b.due ? '\nДедлайн: ' + fmtDue(String(b.due)) : ''}`));
  r.json({});
});

app.delete('/api/task/:id', need(2), (q, r) => {
  const t = one('select * from tasks where id=? and team=?', q.params.id, q.u.team);
  if (t && t.status !== 'archived') return bad(r, 'Сначала переместите задачу в архив');
  if (t) {
    for (const c of db.prepare('select files from comments where task=?').all(q.params.id))
      for (const f of JSON.parse(c.files)) if (f.id) { rmFile(f.id); db.prepare('delete from files where id=?').run(f.id); }
    db.prepare('delete from comments where task=?').run(q.params.id);
    db.prepare('delete from tasks where id=?').run(q.params.id);
  }
  r.json({});
});

const up = multer({ dest: 'data/uploads', limits: { fileSize: 50e6, files: 1 } });
app.post('/api/upload', need(1), limit('upload', 20, 600000, q => q.u.id), up.single('f'), (q, r) => {
  const f = q.file;
  if (!f) return bad(r, 'Нет файла');
  const fail = (s, m) => { fs.rmSync(f.path, { force: true }); return r.status(s).json({ error: m }); };
  const fd = fs.openSync(f.path, 'r'), head = Buffer.alloc(16);
  fs.readSync(fd, head, 0, 16, 0); fs.closeSync(fd);
  const ext = sniff(head);
  if (!ext) return fail(415, 'Допустимы фото, видео (mp4, mov, webm) и PDF');
  if (one('select coalesce(sum(size),0) s from files where team=?', q.u.team).s + f.size > QUOTA) return fail(413, 'Хранилище команды заполнено');
  const id = crypto.randomUUID() + '.' + ext, type = TYPES[ext];
  fs.renameSync(f.path, path.join('data/uploads', id));
  const name = clean(Buffer.from(f.originalname, 'latin1').toString('utf8'), 120) || 'файл.' + ext;
  db.prepare('insert into files(id,team,owner,name,type,size,ts) values(?,?,?,?,?,?,?)').run(id, q.u.team, q.u.id, name, type, f.size, Date.now());
  r.json({ id, name, type });
});

app.post('/api/comment', need(1), (q, r) => {
  const b = q.body, T = q.u.team, t = one('select * from tasks where id=? and team=?', b.task, T);
  if (!t) return r.status(404).json({ error: 'Задача не найдена' });
  const text = clean(b.text, 5000), fids = (Array.isArray(b.files) ? b.files : []).slice(0, 10).map(String);
  if (!text && !fids.length) return bad(r, 'Пустой комментарий');
  for (const id of fids) if (!one('select 1 from files where id=? and team=? and owner=? and attached=0', id, T, q.u.id)) return bad(r, 'Файл не найден');
  db.prepare('insert into comments(team,task,author,text,files,ts) values(?,?,?,?,?,?)').run(T, t.id, q.u.id, text, JSON.stringify(fids.map(id => ({ id }))), Date.now());
  for (const id of fids) db.prepare('update files set attached=1 where id=?').run(id);
  JSON.parse(t.assignees).filter(i => i !== q.u.id).forEach(i => tell(i, `${q.u.name} в «${t.title}»: ${(text || '📎 вложение').slice(0, 200)}`));
  r.json({});
});

app.use((err, q, r, n) => {
  if (r.headersSent) return n(err);
  const s = err.code === 'LIMIT_FILE_SIZE' ? 413 : err.type === 'entity.parse.failed' ? 400 : 500;
  if (s === 500) console.error(err);
  r.status(s).json({ error: s === 413 ? 'Файл слишком большой (до 50 МБ)' : s === 400 ? 'Некорректный запрос' : 'Внутренняя ошибка' });
});

const jobs = [
  // Утренний дайджест дедлайнов (точность до минуты в TZ; старые date-only задачи действительны до конца дня)
  cron.schedule('0 9 * * *', () => {
    const now = Date.now(), today = day(now), tomorrow = day(now + 864e5), by = {};
    db.prepare("select id,title,due,team,assignees from tasks where status not in ('done','archived') and due!=''").all()
      .forEach(t => {
        const due = String(t.due), timed = due.length > 10, end = dueMs(due, true), start = dueMs(due, false); // date-only: действительна до 23:59
        if (Number.isNaN(end)) return;
        const d = day(end - 1); // день дедлайна в TZ
        if (d !== today && d !== tomorrow && !(timed && end < now)) return; // в окно попадают сегодня/завтра (+просроченные timed)
        const label = timed ? fmtDue(due) + (start < now ? ' · просрочено' : '') : d === today ? 'сегодня' : 'завтра'; // timed — сравнение с точностью до минуты
        JSON.parse(t.assignees).forEach(id => (by[id] ??= []).push({ team: teamName(t.team), line: `• ${t.title} — ${label}` }));
      });
    for (const id in by) {
      const list = by[id].sort((a, b) => a.line.localeCompare(b.line));
      const multi = new Set(list.map(x => x.team)).size > 1; // пользователь в нескольких командах — указываем название
      tell(id, 'Дедлайны:\n' + list.map(x => (multi && x.team ? `[${x.team}] ` : '') + x.line).join('\n'));
    }
  }, { timezone: TZ }),
// Ночью удаляем загрузки, которые так и не прикрепили к комментарию
cron.schedule('0 3 * * *', () => {
  const old = Date.now() - 864e5;
  for (const f of db.prepare('select id from files where attached=0 and ts<?').all(old)) { rmFile(f.id); db.prepare('delete from files where id=?').run(f.id); }
  for (const n of fs.readdirSync('data/uploads')) {
    const p = path.join('data/uploads', n);
    if (!one('select 1 from files where id=?', n) && fs.statSync(p).mtimeMs < old) fs.rmSync(p, { force: true });
  }
}, { timezone: TZ })
];

process.on('unhandledRejection', e => console.error('unhandled:', e));

const server = app.listen(PORT, () => console.log('http://localhost:' + PORT));

// Корректная остановка: Render шлёт SIGTERM, не роняем SQLite и не дублируем polling
let shuttingDown = false;
async function shutdown(signal) {
  if (shuttingDown) return;
  shuttingDown = true;
  console.log(`Получен сигнал ${signal}, завершаем работу...`);
  try { await bot.stop(); } catch (e) { console.error('bot stop:', e.message); }
  jobs.forEach(j => j.stop());
  server.close(() => {
    try { db.close(); } catch {}
    console.log('Остановлено корректно.');
    process.exit(0);
  });
  // Если за 10 секунд не завершились — выходим принудительно
  setTimeout(() => process.exit(1), 10000).unref();
}
process.on('SIGTERM', () => shutdown('SIGTERM'));
process.on('SIGINT', () => shutdown('SIGINT'));
