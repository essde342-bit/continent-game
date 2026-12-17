// Движок: генерация континента + симуляция. Без зависимостей.
const W = 120, H = 76;
const COST = [40, 50, 80, 120, 40]; // фабрика, завод, танки, авиация, укрепления (× уровень+1)
const rng = s => () => { s = s + 0x6D2B79F5 | 0; let t = Math.imul(s ^ s >>> 15, 1 | s); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296 };
const nb4 = i => { const x = i % W, y = i / W | 0, o = []; if (x > 0) o.push(i - 1); if (x < W - 1) o.push(i + 1); if (y > 0) o.push(i - W); if (y < H - 1) o.push(i + W); return o };
const dist = (a, b) => Math.hypot(a.x - b.x, a.y - b.y);
class Heap { constructor() { this.a = [] } get size() { return this.a.length }
  push(d, i) { const a = this.a; a.push([d, i]); let k = a.length - 1; while (k > 0) { const p = (k - 1) >> 1; if (a[p][0] <= a[k][0]) break;[a[p], a[k]] = [a[k], a[p]]; k = p } }
  pop() { const a = this.a, t = a[0], l = a.pop(); if (a.length) { a[0] = l; let k = 0; for (; ;) { let c = 2 * k + 1; if (c >= a.length) break; if (c + 1 < a.length && a[c + 1][0] < a[c][0]) c++; if (a[k][0] <= a[c][0]) break;[a[k], a[c]] = [a[c], a[k]]; k = c } } return t } }
const NM = ['Нор', 'Вел', 'Ост', 'Кар', 'Зар', 'Мир', 'Лес', 'Бел', 'Тор', 'Дон', 'Сев', 'Гор', 'Эль', 'Вос', 'Ар'], NS = ['ия', 'град', 'борг', 'ланд', 'мост', 'ск', 'дар', 'вия', 'ен', 'ово'];

function genMap(seed) {
  const r = rng(seed * 9973 + 1), N = W * H, bl = [];
  for (let i = 0; i < 7; i++) bl.push([W * (.25 + r() * .5), H * (.28 + r() * .44), W * (.1 + r() * .15), H * (.14 + r() * .2)]);
  const A = Array.from({ length: 48 }, r), B = Array.from({ length: 204 }, r);
  const smp = (L, c, rr, x, y) => { const u = x / W * (c - 1), v = y / H * (rr - 1), i = Math.min(c - 2, u | 0), j = Math.min(rr - 2, v | 0), fu = u - i, fv = v - j, g = (a, b) => L[b * c + a]; return (g(i, j) * (1 - fu) + g(i + 1, j) * fu) * (1 - fv) + (g(i, j + 1) * (1 - fu) + g(i + 1, j + 1) * fu) * fv };
  let land = new Uint8Array(N);
  for (let y = 2; y < H - 2; y++) for (let x = 2; x < W - 2; x++) { let v = 0; for (const [bx, by, rx, ry] of bl) v = Math.max(v, 1 - ((x - bx) / rx) ** 2 - ((y - by) / ry) ** 2); v += .5 * (smp(A, 8, 6, x, y) - .5) + .3 * (smp(B, 17, 12, x, y) - .5); if (v > .12) land[y * W + x] = 1 }
  const comp = new Int32Array(N).fill(-1); let best = 0, bs = 0, k = 0;
  for (let s = 0; s < N; s++) { if (!land[s] || comp[s] >= 0) continue; const st = [s]; comp[s] = k; let c = 0; while (st.length) { const i = st.pop(); c++; for (const j of nb4(i)) if (land[j] && comp[j] < 0) { comp[j] = k; st.push(j) } } if (c > bs) { bs = c; best = k } k++ }
  for (let i = 0; i < N; i++) land[i] = comp[i] === best ? 1 : 0;
  const L = []; for (let i = 0; i < N; i++) if (land[i]) L.push(i);
  if (L.length < 1800) return genMap(seed + 1000003);
  const NP = 40, sd = [L[r() * L.length | 0]];
  while (sd.length < NP) { let bi = 0, bd = -1; for (let t = 0; t < 14; t++) { const c = L[r() * L.length | 0], d = Math.min(...sd.map(s => (s % W - c % W) ** 2 + ((s / W | 0) - (c / W | 0)) ** 2)); if (d > bd) { bd = d; bi = c } } sd.push(bi) }
  const lab = new Int16Array(N).fill(-1), ds = new Float64Array(N).fill(1e9), cn = Float32Array.from({ length: N }, () => 1 + r() * 1.2), hp = new Heap();
  sd.forEach((s, i) => { lab[s] = i; ds[s] = 0; hp.push(0, s) });
  while (hp.size) { const [d, i] = hp.pop(); if (d > ds[i]) continue; for (const j of nb4(i)) { const nd = d + cn[j]; if (land[j] && nd < ds[j]) { ds[j] = nd; lab[j] = lab[i]; hp.push(nd, j) } } }
  const adj = sd.map(() => new Set()), sx = sd.map(() => 0), sy = sd.map(() => 0), ct = sd.map(() => 0);
  for (let i = 0; i < N; i++) { const l = lab[i]; if (l < 0) continue; sx[l] += i % W; sy[l] += i / W | 0; ct[l]++; const x = i % W;
    if (x < W - 1 && lab[i + 1] >= 0 && lab[i + 1] !== l) { adj[l].add(lab[i + 1]); adj[lab[i + 1]].add(l) }
    if (i + W < N && lab[i + W] >= 0 && lab[i + W] !== l) { adj[l].add(lab[i + W]); adj[lab[i + W]].add(l) } }
  const cx = sd.map((_, l) => sx[l] / ct[l]), cy = sd.map((_, l) => sy[l] / ct[l]), bd = sd.map(() => 1e9), P = sd.map((_, l) => ({ id: l, x: 0, y: 0, a: [...adj[l]] }));
  for (let i = 0; i < N; i++) { const l = lab[i]; if (l < 0) continue; const x = i % W, y = i / W | 0, d = (x - cx[l]) ** 2 + (y - cy[l]) ** 2; if (d < bd[l]) { bd[l] = d; P[l].x = x; P[l].y = y } }
  const used = new Set(); P.forEach(p => { let n; do n = NM[r() * NM.length | 0] + NS[r() * NS.length | 0]; while (used.has(n)); used.add(n); p.n = n });
  return { seed, lab, P };
}
const rle = a => { const o = []; let v = a[0], c = 0; for (const x of a) { if (x === v) c++; else { o.push(v, c); v = x; c = 1 } } o.push(v, c); return o };

class Sim {
  constructor(map, pls, speed = 1) {
    this.P = map.P; this.speed = speed; const n = this.P.length;
    this.pl = pls.map(p => ({ name: p.name, color: p.color, credits: 120, alive: true, inc: 0 }));
    this.own = Array(n).fill(-1); this.tr = this.P.map(() => 6 + (Math.random() * 10 | 0)); this.b = this.P.map(() => [0, 0, 0, 0, 0]);
    this.arm = []; this.aid = 1; this.cd = Array(n).fill(0); this.ev = []; this.over = null;
    const caps = [Math.random() * n | 0];
    while (caps.length < pls.length) { let bi = 0, bd = -1; for (let i = 0; i < n; i++) { const d = Math.min(...caps.map(c => dist(this.P[i], this.P[c]))); if (d > bd) { bd = d; bi = i } } caps.push(bi) }
    caps.forEach((c, i) => { this.own[c] = i; this.tr[c] = 40; this.b[c][1] = 1 });
  }
  conn(pi, a, b) { const s = new Set([a]), q = [a]; while (q.length) { const i = q.pop(); for (const j of this.P[i].a) if (this.own[j] === pi && !s.has(j)) { s.add(j); q.push(j) } } return s.has(b) }
  step(dt) {
    const n = this.P.length, inc = this.pl.map(() => 0);
    for (let i = 0; i < n; i++) { const o = this.own[i]; this.cd[i] = Math.max(0, this.cd[i] - dt); if (o < 0) continue; const b = this.b[i], cap = 60 + 40 * b[0];
      if (this.tr[i] < cap) this.tr[i] += (1 + .8 * b[0]) * (1 - this.tr[i] / cap) * dt; else this.tr[i] -= (this.tr[i] - cap) * .05 * dt;
      inc[o] += .5 + 1.5 * b[1] }
    this.pl.forEach((p, i) => { p.credits += inc[i] * dt; p.inc = inc[i] });
    for (const a of this.arm) a.t += dt / a.T;
    const done = this.arm.filter(a => a.t >= 1); this.arm = this.arm.filter(a => a.t < 1);
    done.forEach(a => this.pl[a.o].alive && this.arrive(a));
    const cnt = this.pl.map(() => 0); this.own.forEach(o => o >= 0 && cnt[o]++);
    this.pl.forEach((p, i) => { if (p.alive && !cnt[i]) { p.alive = false; this.ev.push({ k: 'log', m: `${p.name} уничтожен` }) } });
    this.arm = this.arm.filter(a => this.pl[a.o].alive);
    const al = this.pl.filter(p => p.alive); if (al.length <= 1 && this.over === null) this.over = al.length ? this.pl.indexOf(al[0]) : -1;
  }
  arrive(a) {
    const t = a.to, o = this.own[t]; if (o === a.o) { this.tr[t] += a.n; return }
    const b = this.b[t], ap = a.n * a.m, dm = o < 0 ? 1 : 1 + .35 * b[4] + .1 * b[2], dp = this.tr[t] * dm;
    if (ap > dp) { this.own[t] = a.o; this.tr[t] = Math.max(1, (ap - dp) / a.m); for (let k = 0; k < 5; k++) b[k] = Math.max(0, b[k] - 1);
      this.ev.push({ k: 'cap', to: t, o: a.o }); if (o >= 0) this.ev.push({ k: 'log', m: `${this.pl[a.o].name} захватил ${this.P[t].n} у ${this.pl[o].name}` }) }
    else this.tr[t] = Math.max(0, (dp - ap) / dm);
  }
  move(pi, a, b, pct) {
    const n = this.P.length; if (!(a >= 0 && a < n && b >= 0 && b < n) || this.own[a] !== pi || a === b) return 'Некорректный ход';
    const own = this.own[b] === pi; if (own ? !this.conn(pi, a, b) : !this.P[a].a.includes(b)) return own ? 'Нет пути по своей территории' : 'Атаковать можно только соседей';
    const q = Math.min(Math.max(+pct || .5, .1), 1), k = Math.min(Math.floor(this.tr[a] * q), Math.floor(this.tr[a]) - 1); if (k < 1) return 'Слишком мало войск';
    this.tr[a] -= k; this.arm.push({ id: this.aid++, o: pi, from: a, to: b, n: k, m: 1 + .4 * this.b[a][2], t: 0, T: Math.max(.8, dist(this.P[a], this.P[b]) / 9) });
  }
  build(pi, i, k) {
    if (this.own[i] !== pi || !(k >= 0 && k < 5)) return 'Это не ваша провинция'; const l = this.b[i][k], c = COST[k] * (l + 1);
    if (l >= 3) return 'Максимальный уровень'; if (this.pl[pi].credits < c) return 'Не хватает денег'; this.pl[pi].credits -= c; this.b[i][k]++;
  }
  air(pi, to) {
    if (!(to >= 0 && to < this.P.length) || this.own[to] === pi) return 'Нужна чужая провинция'; const p = this.pl[pi]; if (p.credits < 30) return 'Удар стоит 30 денег';
    let best = -1; for (let i = 0; i < this.P.length; i++) { const l = this.b[i][3]; if (this.own[i] === pi && l > 0 && this.cd[i] <= 0 && dist(this.P[i], this.P[to]) <= 25 + 15 * l && (best < 0 || l > this.b[best][3])) best = i }
    if (best < 0) return 'Нет готового аэродрома в радиусе';
    const l = this.b[best][3]; p.credits -= 30; this.cd[best] = 15; this.tr[to] = Math.max(0, this.tr[to] - (10 + 8 * l + .1 * this.tr[to])); this.ev.push({ k: 'air', a: best, b: to });
  }
  bot(pi) {
    if (!this.pl[pi].alive) return; const mine = this.P.map((_, i) => i).filter(i => this.own[i] === pi);
    this.build(pi, mine[Math.random() * mine.length | 0], [1, 0, 0, 2, 4, 3][Math.random() * 6 | 0]);
    for (const i of mine) { if (this.tr[i] < 14) continue; let best = -1, bv = 1e9; for (const j of this.P[i].a) if (this.own[j] !== pi && this.tr[j] < bv) { bv = this.tr[j]; best = j }
      if (best >= 0) { if (this.tr[i] * .7 * (1 + .4 * this.b[i][2]) > bv * 1.3) this.move(pi, i, best, .7) }
      else { const f = this.P[i].a.find(j => this.P[j].a.some(q => this.own[q] !== pi)); if (f !== undefined) this.move(pi, i, f, .8) } }
    const e = this.P.map((_, i) => i).filter(i => this.own[i] !== pi).sort((a, b) => this.tr[b] - this.tr[a])[0]; if (e !== undefined && Math.random() < .3) this.air(pi, e);
  }
  snap(drain = true) {
    const e = drain ? this.ev : []; if (drain) this.ev = [];
    return { t: 's', p: this.P.map((_, i) => [this.own[i], Math.round(this.tr[i] * 10) / 10, ...this.b[i]]),
      a: this.arm.map(a => [a.id, a.o, a.from, a.to, Math.round(a.n), +a.t.toFixed(3), +(this.speed / a.T).toFixed(3)]),
      pl: this.pl.map(p => ({ c: Math.floor(p.credits), i: +p.inc.toFixed(1), al: p.alive })), ev: e, over: this.over };
  }
}

const COL = ['#e05252', '#4f9be8', '#58c06b', '#e8c34f', '#a96be0', '#e8894f', '#4fd3d3', '#e86bb5'];

export class Game {
  constructor() { this.pls = []; this.ws = new Set(); this.phase = 'lobby'; this.seed = 7; this.speed = 1; this.map = genMap(7); this.sim = null; this.iv = 0 }
  fetch(req) {
    if (req.headers.get('Upgrade') !== 'websocket') return new Response('ok');
    const [c, s] = Object.values(new WebSocketPair()); s.accept(); this.hook(s);
    return new Response(null, { status: 101, webSocket: c });
  }
  send(w, m) { try { w.send(JSON.stringify(m)) } catch { } }
  all(m) { const s = JSON.stringify(m); for (const w of this.ws) try { w.send(s) } catch { } }
  host() { return this.pls.findIndex(p => !p.bot && p.ws) }
  lobby() { this.all({ t: 'lobby', phase: this.phase, seed: this.seed, speed: this.speed, pl: this.pls.map((p, i) => ({ n: p.name, c: p.color, bot: !!p.bot, on: !!p.ws || !!p.bot, host: i === this.host() })) }) }
  mapMsg() { return { t: 'map', w: W, h: H, rle: rle(this.map.lab), prov: this.map.P.map(p => ({ n: p.n, x: p.x, y: p.y, a: p.a })) } }
  color() { return COL.find(c => !this.pls.some(p => p.color === c)) || COL[0] }
  hook(ws) {
    this.ws.add(ws); let P = null;
    ws.addEventListener('message', e => {
      let m; try { m = JSON.parse(e.data) } catch { return }
      if (m.t === 'join') {
        const tok = String(m.token || '').slice(0, 40); P = this.pls.find(p => p.tok === tok && !p.bot) || null;
        if (!P && this.phase === 'lobby' && this.pls.length < 8) { P = { tok, name: String(m.name || 'Игрок').slice(0, 14), color: this.color() }; this.pls.push(P) }
        if (P) { if (P.ws && P.ws !== ws) try { P.ws.close() } catch { } P.ws = ws }
        this.send(ws, { t: 'hello', you: this.pls.indexOf(P) }); this.send(ws, this.mapMsg()); this.lobby();
        if (this.sim) { this.send(ws, { t: 'start' }); this.send(ws, this.sim.snap(false)) }
        this.run(); return;
      }
      const me = this.pls.indexOf(P), host = me >= 0 && me === this.host();
      switch (m.t) {
        case 'seed': if (host && this.phase === 'lobby') { this.seed = (m.v | 0) || 1; this.map = genMap(this.seed); this.all(this.mapMsg()); this.lobby() } break;
        case 'speed': if (host && this.phase === 'lobby') { this.speed = [1, 2, 4].includes(m.v) ? m.v : 1; this.lobby() } break;
        case 'bot': if (host && this.phase === 'lobby' && this.pls.length < 8) { this.pls.push({ bot: true, name: 'Бот ' + (this.pls.filter(p => p.bot).length + 1), color: this.color() }); this.lobby() } break;
        case 'unbot': if (host && this.phase === 'lobby') { const i = this.pls.map(p => !!p.bot).lastIndexOf(true); if (i >= 0) this.pls.splice(i, 1); this.rehello(); this.lobby() } break;
        case 'start': if (host && this.phase === 'lobby') {
          this.pls = this.pls.filter(p => p.bot || p.ws); if (this.pls.length < 2) { this.send(ws, { t: 'err', m: 'Нужно минимум 2 игрока (добавьте бота)' }); break }
          this.sim = new Sim(this.map, this.pls, this.speed); this.phase = 'play'; this.rehello(); this.all({ t: 'start' }); this.lobby(); this.run() } break;
        case 'reset': if (host && this.phase === 'over') { this.phase = 'lobby'; this.sim = null; this.lobby() } break;
        case 'move': case 'build': case 'air': if (this.phase === 'play' && me >= 0) {
          const s = this.sim, r = m.t === 'move' ? s.move(me, m.a | 0, m.b | 0, +m.pct) : m.t === 'build' ? s.build(me, m.p | 0, m.k | 0) : s.air(me, m.b | 0);
          if (r) this.send(ws, { t: 'err', m: r }) } break;
      }
    });
    ws.addEventListener('close', () => {
      this.ws.delete(ws); const p = this.pls.find(p => p.ws === ws); if (p) p.ws = null; this.lobby();
      if (!this.ws.size) { clearInterval(this.iv); this.iv = 0 }
    });
  }
  rehello() { this.pls.forEach((p, i) => p.ws && this.send(p.ws, { t: 'hello', you: i })) }
  run() {
    if (this.iv || this.phase !== 'play' || !this.ws.size) return;
    this.iv = setInterval(() => {
      const s = this.sim; s.step(.25 * this.speed);
      this.pls.forEach((p, i) => p.bot && Math.random() < .25 && s.bot(i));
      this.all(s.snap());
      if (s.over !== null) { this.phase = 'over'; clearInterval(this.iv); this.iv = 0; this.lobby() }
    }, 250);
  }
}
export default {
  fetch(req, env) {
    const m = new URL(req.url).pathname.match(/^\/ws\/([\w-]{1,32})$/);
    if (!m) return new Response(PAGE,{headers:{'content-type':'text/html;charset=utf-8'}});
    return env.GAME.get(env.GAME.idFromName(m[1])).fetch(req);
  }
};

const PAGE = "<!doctype html>\n<html lang=\"ru\"><head><meta charset=\"utf-8\">\n<meta name=\"viewport\" content=\"width=device-width,initial-scale=1,viewport-fit=cover\">\n<title>Континент — стратегия онлайн</title>\n<style>*{box-sizing:border-box}\nhtml,body{margin:0;height:100%;background:#0b1626;color:#e8edf5;font:14px/1.35 system-ui,-apple-system,\"Segoe UI\",Roboto,sans-serif;overflow:hidden;touch-action:manipulation}\n#c{position:fixed;inset:0;width:100%;height:100%}\n.hide{display:none!important}\n.dim{opacity:.6;font-size:12px}\n.card{position:fixed;background:#101f35ee;border:1px solid #2b4468;border-radius:10px;padding:14px;backdrop-filter:blur(6px);max-width:360px}\n#join,#lobby{left:50%;top:50%;transform:translate(-50%,-50%);width:min(340px,92vw);max-height:90vh;overflow:auto}\n#lobby{top:auto;bottom:12px;transform:translateX(-50%)}\nh1{margin:0 0 6px;font-size:28px;letter-spacing:.02em}h2{margin:0 0 8px;font-size:16px}\nlabel{display:block;margin:10px 0;font-size:12px;opacity:.9}\ninput,select,button{font:inherit;color:inherit;background:#0b1626;border:1px solid #2b4468;border-radius:6px;padding:8px 10px}\ninput{display:block;width:100%;margin-top:4px}\nbutton{cursor:pointer;background:#17304f}button:hover:not(:disabled){background:#21436d}button:disabled{opacity:.4;cursor:default}\nbutton.on{background:#c9892b;border-color:#e8b05a;color:#10151c}\n.big{width:100%;padding:11px;font-weight:700;background:#c9892b;color:#10151c;border-color:#e8b05a}.big:hover:not(:disabled){background:#e0a042}\n.row{display:flex;gap:6px;margin:8px 0}.row>*{flex:1}\n.pl{display:flex;align-items:center;gap:8px;padding:3px 0}\ni{display:inline-block;width:11px;height:11px;border-radius:50%;flex:none}\n#top{position:fixed;top:0;left:0;right:0;display:flex;flex-wrap:wrap;gap:4px 12px;padding:8px 12px;background:linear-gradient(#0b1626,#0b162600);pointer-events:none;font-size:13px}\n#top span{display:flex;align-items:center;gap:5px}#top .me{font-weight:700}#top .dead{opacity:.4;text-decoration:line-through}\n#top .cash{margin-left:auto;font-size:15px}\n#panel{left:8px;right:8px;bottom:8px;max-width:none}\n.bs{display:grid;gap:5px;margin:8px 0}\n.bs button{display:grid;grid-template-columns:22px 1fr auto;gap:8px;align-items:center;text-align:left}\n.bs svg{width:20px;height:20px;fill:#e8b05a}.bs span{display:flex;flex-direction:column}.bs small{opacity:.6}.bs em{font-style:normal;font-size:12px;white-space:nowrap}\n.tr{float:right}\n#log{position:fixed;top:44px;right:10px;display:flex;flex-direction:column;gap:4px;align-items:flex-end;pointer-events:none}\n#log div{background:#101f35ee;border:1px solid #2b4468;border-radius:6px;padding:5px 9px;font-size:12px;max-width:70vw}\n@media(min-width:700px){#panel{left:auto;right:12px;top:56px;bottom:auto;width:330px}#log{top:auto;bottom:12px;left:12px;right:auto;align-items:flex-start}#lobby{left:12px;bottom:12px;top:auto;transform:none}}\n</style></head>\n<body>\n<canvas id=\"c\"></canvas>\n<div id=\"top\"></div>\n<div id=\"join\" class=\"card\">\n  <h1>Континент</h1>\n  <p class=\"dim\">Захватывайте провинции, стройте заводы, танки и аэродромы. Последний выживший побеждает.</p>\n  <label>Имя<input id=\"name\" maxlength=\"14\" placeholder=\"Командующий\"></label>\n  <label>Комната<input id=\"room\" maxlength=\"32\" placeholder=\"main\"></label>\n  <button id=\"go\" class=\"big\">Войти</button>\n  <p class=\"dim\">Отправьте друзьям ссылку с тем же кодом комнаты.</p>\n</div>\n<div id=\"lobby\" class=\"card hide\"></div>\n<div id=\"panel\" class=\"card hide\"></div>\n<div id=\"log\"></div>\n<script>const $ = q => document.querySelector(q), CS = 8, cv = $('#c');\nconst esc = s => String(s).replace(/[&<>\"]/g, c => '&#' + c.charCodeAt(0) + ';');\nconst NAMES = [['Фабрика', 'быстрее растут войска'], ['Завод', 'больше денег'], ['Танки', 'сильнее атака'], ['Авиация', 'удары по дальним целям'], ['Укрепления', 'сильнее защита']];\nconst COST = [40, 50, 80, 120, 40];\nconst IC = ['M2 21V10l6 4v-4l6 4V4h4v10h4v7z', 'M12 2a10 10 0 100 20 10 10 0 000-20zm0 3a7 7 0 110 14 7 7 0 010-14zM11 8h2v8h-2z', 'M2 16h20l-2.5 4h-15zM5 12h14v3.5H5zM8.5 8.5h7V12h-7zM15.5 9.3H22v1.4h-6.5z', 'M12 2l2 7 8 4v2l-8-2-1 5 3 2v1.5L12 21l-4 .5V20l3-2-1-5-8 2v-2l8-4z', 'M12 2l8 3v6c0 5-3.5 9-8 11-4.5-2-8-6-8-11V5z'];\nconst IP = IC.map(d => new Path2D(d));\nlet ws, tok, me = -1, lob = null, map = null, st = null, sel = null, mode = '', pct = .5, hov = -1, fx = [], view = { s: 1, ox: 0, oy: 0 }, terr = null, sig = null;\n\n$('#room').value = location.hash.slice(1); $('#name').value = localStorage.name || '';\n$('#go').onclick = () => {\n  const room = ($('#room').value || 'main').replace(/[^\\w-]/g, '').slice(0, 32) || 'main'; location.hash = room; localStorage.name = $('#name').value;\n  const base = (location.protocol === 'https:' ? 'wss://' : 'ws://') + location.host;\n  tok = localStorage.tok || (localStorage.tok = Math.random().toString(36).slice(2) + Date.now().toString(36));\n  ws = new WebSocket(`${base}/ws/${room}`);\n  ws.onopen = () => send({ t: 'join', token: tok, name: $('#name').value || 'Игрок' });\n  ws.onmessage = e => on(JSON.parse(e.data));\n  ws.onclose = () => { toast('Соединение потеряно'); $('#join').classList.remove('hide') };\n};\nconst send = m => ws && ws.readyState === 1 && ws.send(JSON.stringify(m));\nfunction toast(t) { const d = document.createElement('div'); d.textContent = t; $('#log').append(d); setTimeout(() => d.remove(), 4500) }\n\nfunction on(m) {\n  switch (m.t) {\n    case 'hello': me = m.you; $('#join').classList.add('hide'); ui(); break;\n    case 'map': buildMap(m); break;\n    case 'lobby': lob = m; terr = null; ui(); break;\n    case 'start': st = null; sel = null; mode = ''; break;\n    case 's': st = m; st.at = performance.now(); for (const e of m.ev) { if (e.k === 'log') toast(e.m); else fx.push({ ...e, t0: performance.now() }) } ui(); break;\n    case 'err': toast(m.m);\n  }\n}\nfunction buildMap(m) {\n  const lab = new Int16Array(m.w * m.h); let k = 0; for (let i = 0; i < m.rle.length; i += 2) { lab.fill(m.rle[i], k, k + m.rle[i + 1]); k += m.rle[i + 1] }\n  const runs = m.prov.map(() => []), bord = new Path2D(), coast = new Path2D(), { w, h } = m;\n  for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) {\n    const i = y * w + x, a = lab[i], r = x < w - 1 ? lab[i + 1] : -1, d = y < h - 1 ? lab[i + w] : -1;\n    if (a >= 0 && (x === 0 || lab[i - 1] !== a)) { let l = 1; while (x + l < w && lab[i + l] === a) l++; runs[a].push([x, y, l]) }\n    if (a !== r) { const p = a < 0 || r < 0 ? coast : bord; p.moveTo((x + 1) * CS, y * CS); p.lineTo((x + 1) * CS, (y + 1) * CS) }\n    if (a !== d) { const p = a < 0 || d < 0 ? coast : bord; p.moveTo(x * CS, (y + 1) * CS); p.lineTo((x + 1) * CS, (y + 1) * CS) }\n  }\n  map = { ...m, lab, runs, bord, coast }; terr = null; rs();\n}\nfunction rs() { const d = devicePixelRatio || 1; cv.width = innerWidth * d; cv.height = innerHeight * d; if (map) { const s = Math.min(cv.width / (map.w * CS), cv.height / (map.h * CS)) * .94; view = { s, ox: (cv.width - map.w * CS * s) / 2, oy: (cv.height - map.h * CS * s) / 2 + 16 * d } } }\naddEventListener('resize', rs);\n\nfunction terrain() {\n  const c = terr = terr || document.createElement('canvas'); c.width = map.w * CS; c.height = map.h * CS; const g = c.getContext('2d');\n  map.runs.forEach((rs, id) => { const o = st ? st.p[id][0] : -1; g.fillStyle = o >= 0 && lob.pl[o] ? lob.pl[o].c : `hsl(${38 + id * 29 % 40},14%,${34 + id * 11 % 9}%)`; for (const [x, y, l] of rs) g.fillRect(x * CS, y * CS, l * CS + .5, CS + .5) });\n  g.lineWidth = 1.2; g.strokeStyle = '#0007'; g.stroke(map.bord); g.lineWidth = 2.6; g.strokeStyle = '#061022'; g.stroke(map.coast);\n}\nfunction hl(g, id, a) { g.fillStyle = `rgba(255,255,255,${a})`; for (const [x, y, l] of map.runs[id]) g.fillRect(x * CS, y * CS, l * CS, CS) }\nfunction draw() {\n  requestAnimationFrame(draw); if (!map) return; const g = cv.getContext('2d'), now = performance.now();\n  g.setTransform(1, 0, 0, 1, 0, 0); g.fillStyle = '#0b1626'; g.fillRect(0, 0, cv.width, cv.height);\n  g.setTransform(view.s, 0, 0, view.s, view.ox, view.oy);\n  const sg = st ? st.p.map(p => p[0]).join() : ''; if (!terr || sg !== sig) { sig = sg; terrain() }\n  g.drawImage(terr, 0, 0); if (hov >= 0) hl(g, hov, .12); if (sel != null) hl(g, sel, .3);\n  if (!st) return; const C = id => ({ x: map.prov[id].x * CS + CS / 2, y: map.prov[id].y * CS + CS / 2 });\n  g.textAlign = 'center'; g.textBaseline = 'middle';\n  map.prov.forEach((pr, id) => {\n    const q = st.p[id], { x, y } = C(id), n = String(Math.floor(q[1])); g.font = 'bold 11px system-ui'; const w = g.measureText(n).width + 8;\n    g.fillStyle = '#000b'; g.beginPath(); g.roundRect(x - w / 2, y - 7, w, 14, 4); g.fill(); g.fillStyle = '#fff'; g.fillText(n, x, y + .5);\n    const bs = [0, 1, 2, 3, 4].filter(k => q[2 + k] > 0), x0 = x - bs.length * 8;\n    bs.forEach((k, j) => { g.save(); g.translate(x0 + j * 16, y + 9); g.scale(10 / 24, 10 / 24); g.fillStyle = '#fff'; g.strokeStyle = '#000'; g.lineWidth = 2; g.stroke(IP[k]); g.fill(IP[k], 'evenodd'); g.restore(); g.font = 'bold 8px system-ui'; g.fillStyle = '#fff'; g.fillText(q[2 + k], x0 + j * 16 + 13, y + 15) });\n  });\n  for (const a of st.a) { const A = C(a[2]), B = C(a[3]), t = Math.min(1, a[5] + (now - st.at) / 1000 * a[6]), x = A.x + (B.x - A.x) * t, y = A.y + (B.y - A.y) * t;\n    g.setLineDash([3, 3]); g.strokeStyle = '#fff6'; g.lineWidth = 1; g.beginPath(); g.moveTo(A.x, A.y); g.lineTo(B.x, B.y); g.stroke(); g.setLineDash([]);\n    g.fillStyle = lob.pl[a[1]].c; g.strokeStyle = '#fff'; g.lineWidth = 1.5; g.beginPath(); g.arc(x, y, 7, 0, 7); g.fill(); g.stroke(); g.fillStyle = '#000'; g.font = 'bold 8px system-ui'; g.fillText(a[4], x, y + .5) }\n  fx = fx.filter(f => now - f.t0 < 900);\n  for (const f of fx) { const k = (now - f.t0) / 900;\n    if (f.k === 'air') { const A = C(f.a), B = C(f.b); g.strokeStyle = `rgba(255,220,120,${1 - k})`; g.lineWidth = 3; g.beginPath(); g.moveTo(A.x, A.y); g.lineTo(A.x + (B.x - A.x) * Math.min(1, k * 2), A.y + (B.y - A.y) * Math.min(1, k * 2)); g.stroke(); if (k > .4) { g.fillStyle = `rgba(255,120,60,${1 - k})`; g.beginPath(); g.arc(B.x, B.y, 6 + 26 * k, 0, 7); g.fill() } }\n    else { const B = C(f.to); g.strokeStyle = `rgba(255,255,255,${1 - k})`; g.lineWidth = 3; g.beginPath(); g.arc(B.x, B.y, 8 + 30 * k, 0, 7); g.stroke() } }\n}\ndraw();\n\nfunction cell(e) { const r = cv.getBoundingClientRect(), d = cv.width / r.width, x = (((e.clientX - r.left) * d - view.ox) / view.s / CS) | 0, y = (((e.clientY - r.top) * d - view.oy) / view.s / CS) | 0; return map && x >= 0 && y >= 0 && x < map.w && y < map.h ? map.lab[y * map.w + x] : -1 }\ncv.onmousemove = e => hov = cell(e);\ncv.onclick = e => {\n  if (!st || me < 0) return; const t = cell(e);\n  if (mode === 'air') { if (t >= 0) send({ t: 'air', b: t }); mode = ''; return ui() }\n  if (t < 0) { sel = null; return ui() }\n  const o = st.p[t][0];\n  if (mode === 'mov' && sel != null && o === me && t !== sel) { send({ t: 'move', a: sel, b: t, pct }); mode = ''; return ui() }\n  if (sel != null && st.p[sel][0] === me && o !== me && map.prov[sel].a.includes(t)) return send({ t: 'move', a: sel, b: t, pct });\n  sel = t; mode = ''; ui();\n};\n\nfunction ui() { lobbyUI(); hud(); panelUI() }\nfunction lobbyUI() {\n  const L = $('#lobby'); if (!lob || lob.phase === 'play') return L.classList.add('hide'); L.classList.remove('hide');\n  const host = lob.pl[me]?.host, over = lob.phase === 'over';\n  L.innerHTML = `<h2>${over ? 'Игра окончена' : 'Лобби'} · комната «${esc(location.hash.slice(1) || 'main')}»</h2>` +\n    (over ? `<p>Победитель: <b>${st && st.over >= 0 ? esc(lob.pl[st.over].n) : 'никто'}</b></p>` : '') +\n    lob.pl.map(p => `<div class=\"pl\"><i style=\"background:${p.c}\"></i>${esc(p.n)}${p.bot ? ' 🤖' : ''}${p.host ? ' ★' : ''}${p.on ? '' : ' (офлайн)'}</div>`).join('') +\n    (host ? (over ? '<button id=\"reset\" class=\"big\">Вернуться в лобби</button>' :\n      `<div class=\"row\"><input id=\"seed\" type=\"number\" value=\"${lob.seed}\" title=\"Номер континента\"><button id=\"rnd\">🎲 Новый</button></div>\n      <div class=\"row\"><button id=\"bot\">+ Бот</button><button id=\"unbot\">− Бот</button><select id=\"spd\">${[1, 2, 4].map(v => `<option value=\"${v}\" ${v === lob.speed ? 'selected' : ''}>×${v}</option>`).join('')}</select></div>\n      <button id=\"start\" class=\"big\">Старт</button>`) : '<p class=\"dim\">Ждём, пока хост начнёт игру…</p>');\n};\n$('#lobby').onclick = e => { const i = e.target.id; if (i === 'rnd') send({ t: 'seed', v: Math.floor(Math.random() * 99999) + 1 }); else if (['bot', 'unbot', 'start', 'reset'].includes(i)) send({ t: i }) };\n$('#lobby').onchange = e => { if (e.target.id === 'seed') send({ t: 'seed', v: +e.target.value }); if (e.target.id === 'spd') send({ t: 'speed', v: +e.target.value }) };\n\nfunction hud() {\n  const T = $('#top'); if (!st || !lob || lob.phase === 'lobby') return T.innerHTML = '';\n  const cnt = lob.pl.map(() => 0); st.p.forEach(p => p[0] >= 0 && cnt[p[0]]++);\n  T.innerHTML = lob.pl.map((p, i) => `<span class=\"${st.pl[i].al ? '' : 'dead'} ${i === me ? 'me' : ''}\"><i style=\"background:${p.c}\"></i>${esc(p.n)} ${cnt[i]}</span>`).join('') + (me >= 0 ? `<b class=\"cash\">💰 ${st.pl[me].c} <small>+${st.pl[me].i}/с</small></b>` : '<b class=\"cash\">наблюдатель</b>');\n}\nfunction panelUI() {\n  const P = $('#panel'); if (!st || sel == null || !map || lob.phase !== 'play') return P.classList.add('hide'); P.classList.remove('hide');\n  const [o, tr, ...b] = st.p[sel], mine = o === me;\n  let h = `<b class=\"tr\">⚔ ${Math.floor(tr)}</b><h2>${map.prov[sel].n} <span class=\"dim\">${o < 0 ? 'нейтральная' : esc(lob.pl[o].n)}</span></h2>`;\n  if (mine) h += '<div class=\"bs\">' + NAMES.map((n, k) => { const l = b[k], c = COST[k] * (l + 1), dis = l >= 3 || st.pl[me].c < c;\n    return `<button data-b=\"${k}\" ${dis ? 'disabled' : ''}><svg viewBox=\"0 0 24 24\"><path fill-rule=\"evenodd\" d=\"${IC[k]}\"/></svg><span>${n[0]}<small>${n[1]}</small></span><em>${'●'.repeat(l)}${'○'.repeat(3 - l)} ${l >= 3 ? 'MAX' : c + '💰'}</em></button>` }).join('') + '</div>' +\n    `<div class=\"row\">${[.25, .5, .75, 1].map(p => `<button data-p=\"${p}\" class=\"${p === pct ? 'on' : ''}\">${p * 100}%</button>`).join('')}</div>\n    <div class=\"row\"><button data-m=\"mov\" class=\"${mode === 'mov' ? 'on' : ''}\">Подкрепить своих</button><button data-m=\"air\" class=\"${mode === 'air' ? 'on' : ''}\">✈ Удар (30💰)</button></div>\n    <p class=\"dim\">Нажмите на соседнюю чужую провинцию — отправим ${pct * 100}% войск в атаку.</p>`;\n  else h += '<p class=\"dim\">Выберите свою провинцию, чтобы атаковать отсюда.</p>';\n  P.innerHTML = h;\n}\n$('#panel').onclick = e => { const B = e.target.closest('button'); if (!B) return; const d = B.dataset;\n  if (d.b != null) send({ t: 'build', p: sel, k: +d.b }); if (d.p) pct = +d.p; if (d.m) mode = mode === d.m ? '' : d.m; ui() };\naddEventListener('keydown', e => { if (e.key === 'Escape') { sel = null; mode = ''; ui() } if ('1234'.includes(e.key) && e.key) { pct = [.25, .5, .75, 1][+e.key - 1]; ui() } });\n</script>\n</body></html>\n";
