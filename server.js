import express from 'express';
import Database from 'better-sqlite3';
import multer from 'multer';
import crypto from 'crypto';
import path from 'path';
import fs from 'fs';
import cron from 'node-cron';
import { Bot, InlineKeyboard } from 'grammy';

const { BOT_TOKEN, BASE_URL, PORT = 3000, TZ = 'Asia/Yekaterinburg' } = process.env;
const RANK = { none: 0, worker: 1, admin: 2, super: 3, owner: 4 };
const RU = { none: 'нет доступа', worker: 'сотрудник', admin: 'админ', super: 'суперадмин', owner: 'создатель команды' };
fs.mkdirSync('data/uploads', { recursive: true });

const db = new Database('data/app.db');
db.exec(`
create table if not exists users(id integer primary key, name text);
create table if not exists teams(id integer primary key autoincrement, name text, code text unique, created integer);
create table if not exists members(team integer, user integer, role text default 'none', primary key(team,user));
create table if not exists requests(team integer, user integer, by integer, ts integer, primary key(team,user));
create table if not exists depts(id integer primary key autoincrement, team integer, name text);
create table if not exists tasks(id integer primary key autoincrement, team integer, dept integer, title text, descr text default '', due text default '', status text default 'new', color text default '#999999', tags text default '', assignees text default '[]', created integer);
create table if not exists comments(id integer primary key autoincrement, team integer, task integer, author integer, text text, files text default '[]', ts integer);`);

const one = (sql, ...a) => db.prepare(sql).get(...a);
const member = (team, user) => one('select * from members where team=? and user=?', team, user);
const nameOf = id => one('select name from users where id=?', id)?.name || String(id);
const ids = (sql, ...a) => db.prepare(sql).all(...a).map(x => x.user);
const owners = team => ids("select user from members where team=? and role='owner'", team);
const staff = team => ids("select user from members where team=? and role in ('owner','super','admin')", team);
const saveUser = (id, name) => db.prepare('insert into users(id,name) values(?,?) on conflict(id) do update set name=excluded.name').run(id, name);
const day = ms => new Date(ms).toLocaleDateString('sv', { timeZone: TZ });
const newCode = () => crypto.randomBytes(6).toString('hex');

const bot = new Bot(BOT_TOKEN);
await bot.init();
const BOT_NAME = bot.botInfo.username;
const kb = () => new InlineKeyboard().webApp('Открыть задачи', BASE_URL);
const tell = (id, t, markup = kb()) => id && bot.api.sendMessage(id, t, { reply_markup: markup }).catch(() => {});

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
bot.start();

function auth(req, res, next) {
  try {
    const p = new URLSearchParams(req.get('X-Init') || '');
    const hash = p.get('hash'); p.delete('hash');
    const s = [...p.entries()].map(([k, v]) => k + '=' + v).sort().join('\n');
    const key = crypto.createHmac('sha256', 'WebAppData').update(BOT_TOKEN).digest();
    if (crypto.createHmac('sha256', key).update(s).digest('hex') !== hash || Date.now() / 1000 - p.get('auth_date') > 86400) throw 0;
    const u = JSON.parse(p.get('user'));
    const name = [u.first_name, u.last_name].filter(Boolean).join(' ');
    saveUser(u.id, name);
    const team = Number(req.get('X-Team')) || 0;
    req.u = { id: u.id, name, team, role: member(team, u.id)?.role || null };
    next();
  } catch { res.status(401).send('auth'); }
}
const need = min => (q, r, n) => RANK[q.u.role] >= min ? n() : r.status(403).send('role');

const app = express();
const up = multer({
  storage: multer.diskStorage({ destination: 'data/uploads', filename: (q, f, cb) => cb(null, crypto.randomUUID() + path.extname(f.originalname)) }),
  limits: { fileSize: 50e6 },
});
app.use(express.json());
app.use(express.static('public'));
app.use('/uploads', express.static('data/uploads'));
app.use('/api', auth);

app.get('/api/state', (q, r) => {
  const teams = db.prepare('select t.id,t.name,m.role from members m join teams t on t.id=m.team where m.user=?').all(q.u.id);
  const out = { me: { id: q.u.id, name: q.u.name, role: q.u.role || 'none' }, teams, team: null, invite: null, users: [], depts: [], tasks: [], comments: [], pending: [] };
  const t = q.u.role && one('select * from teams where id=?', q.u.team), rk = RANK[q.u.role] || 0;
  if (!t) return r.json(out);
  out.team = t.name;
  if (!rk) return r.json(out);
  const T = t.id;
  out.users = db.prepare('select u.id,u.name,m.role from members m join users u on u.id=m.user where m.team=?').all(T).filter(u => rk >= 2 || u.role !== 'none');
  out.depts = db.prepare('select * from depts where team=?').all(T);
  out.tasks = db.prepare('select * from tasks where team=?').all(T).map(x => ({ ...x, assignees: JSON.parse(x.assignees) }));
  out.comments = db.prepare('select * from comments where team=?').all(T).map(c => ({ ...c, files: JSON.parse(c.files) }));
  if (rk >= 2) out.invite = `https://t.me/${BOT_NAME}?start=${t.code}`;
  if (rk >= 3) out.pending = ids('select user from requests where team=?', T);
  r.json(out);
});

app.post('/api/team', (q, r) => {
  const name = String(q.body.name || '').trim().slice(0, 60);
  if (!name) return r.status(400).send('name');
  const id = db.prepare('insert into teams(name,code,created) values(?,?,?)').run(name, newCode(), Date.now()).lastInsertRowid;
  db.prepare("insert into members values(?,?,'owner')").run(id, q.u.id);
  r.json({ id });
});

app.post('/api/invite/reset', need(3), (q, r) => {
  db.prepare('update teams set code=? where id=?').run(newCode(), q.u.team);
  r.json({});
});

// Роли: админ ставит сотрудников; суперадмин ещё и админов; суперадмина выдаёт создатель команды
app.post('/api/role', need(2), (q, r) => {
  const me = q.u, T = me.team, target = Number(q.body.user), role = q.body.role, tm = member(T, target);
  if (!tm || !(role in RANK) || role === 'owner') return r.status(400).send('bad');
  const tr = tm.role;
  if (target === me.id || tr === 'owner') return r.status(403).send('role');
  if (me.role === 'admin' && (RANK[tr] >= 2 || RANK[role] >= 2)) return r.status(403).send('role');
  if (tr === 'super' && me.role !== 'owner') return r.status(403).send('role');
  if (RANK[role] >= 2 && RANK[me.role] < 3) return r.status(403).send('role');
  if (role === 'super' && me.role === 'super') {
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

app.post('/api/dept', need(2), (q, r) => {
  db.prepare('insert into depts(team,name) values(?,?)').run(q.u.team, String(q.body.name).slice(0, 60));
  r.json({});
});

app.post('/api/task', need(1), (q, r) => {
  const b = q.body, T = q.u.team, as = (b.assignees || []).map(Number).filter(x => member(T, x));
  const v = [b.dept, b.title, b.descr, b.due, b.status, b.color, b.tags, JSON.stringify(as)];
  let old;
  if (b.id) {
    old = one('select * from tasks where id=? and team=?', b.id, T);
    if (!old) return r.status(404).send('no');
    db.prepare('update tasks set dept=?,title=?,descr=?,due=?,status=?,color=?,tags=?,assignees=? where id=?').run(...v, b.id);
  } else {
    db.prepare('insert into tasks(dept,title,descr,due,status,color,tags,assignees,team,created) values(?,?,?,?,?,?,?,?,?,?)').run(...v, T, Date.now());
  }
  const was = JSON.parse(old?.assignees || '[]');
  as.filter(i => i !== q.u.id && !was.includes(i)).forEach(i => tell(i, `Новая задача: ${b.title}${b.due ? '\nДедлайн: ' + b.due : ''}`));
  r.json({});
});

app.delete('/api/task/:id', need(2), (q, r) => {
  if (one('select 1 from tasks where id=? and team=?', q.params.id, q.u.team)) {
    db.prepare('delete from comments where task=?').run(q.params.id);
    db.prepare('delete from tasks where id=?').run(q.params.id);
  }
  r.json({});
});

app.post('/api/upload', need(1), up.single('f'), (q, r) =>
  r.json({ url: '/uploads/' + q.file.filename, type: q.file.mimetype, name: q.file.originalname }));

app.post('/api/comment', need(1), (q, r) => {
  const b = q.body, t = one('select * from tasks where id=? and team=?', b.task, q.u.team);
  if (!t) return r.status(404).send('no');
  db.prepare('insert into comments(team,task,author,text,files,ts) values(?,?,?,?,?,?)').run(q.u.team, t.id, q.u.id, b.text || '', JSON.stringify(b.files || []), Date.now());
  JSON.parse(t.assignees).filter(i => i !== q.u.id).forEach(i => tell(i, `${q.u.name} в «${t.title}»: ${(b.text || '📎 вложение').slice(0, 200)}`));
  r.json({});
});

cron.schedule('0 9 * * *', () => {
  const today = day(Date.now()), lim = day(Date.now() + 864e5), by = {};
  db.prepare("select * from tasks where status!='done' and due!='' and due<=? order by due").all(lim)
    .forEach(t => JSON.parse(t.assignees).forEach(id => (by[id] ??= []).push(t)));
  for (const id in by)
    tell(id, 'Дедлайны:\n' + by[id].map(t => `• ${t.title} — ${t.due < today ? 'просрочено' : t.due === today ? 'сегодня' : 'завтра'}`).join('\n'));
}, { timezone: TZ });

app.listen(PORT, () => console.log('http://localhost:' + PORT));
