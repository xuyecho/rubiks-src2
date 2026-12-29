import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const BCP = [
 [3, 0, 1, 2, 4, 5, 6, 7], [4, 1, 2, 0, 7, 5, 6, 3], [1, 5, 2, 3, 0, 4, 6, 7],
 [0, 1, 2, 3, 5, 6, 7, 4], [0, 2, 6, 3, 4, 1, 5, 7], [0, 1, 3, 7, 4, 5, 2, 6],
];
const BCO = [
 [0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 1, 1, 0, 0, 2], [1, 2, 0, 0, 2, 1, 0, 0],
 [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 2, 0, 0, 2, 1, 0], [0, 0, 1, 2, 0, 0, 2, 1],
];
const BEP = [
 [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
 [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
 [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const BEO = [
 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
 [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

const MCP = [], MCO = [], MEP = [], MEO = [];
for (let f = 0; f < 6; f++) {
 let cp = [0, 1, 2, 3, 4, 5, 6, 7], co = [0, 0, 0, 0, 0, 0, 0, 0];
 let ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
 for (let p = 0; p < 3; p++) {
  const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
  for (let i = 0; i < 8; i++) { ncp[i] = cp[BCP[f][i]]; nco[i] = (co[BCP[f][i]] + BCO[f][i]) % 3; }
  for (let i = 0; i < 12; i++) { nep[i] = ep[BEP[f][i]]; neo[i] = (eo[BEP[f][i]] + BEO[f][i]) % 2; }
  cp = ncp; co = nco; ep = nep; eo = neo;
  MCP.push(cp.slice()); MCO.push(co.slice()); MEP.push(ep.slice()); MEO.push(eo.slice());
 }
}

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const CNK = [];
for (let n = 0; n <= 12; n++) { CNK.push(new Array(13).fill(0)); CNK[n][0] = 1; for (let k = 1; k <= n; k++) CNK[n][k] = CNK[n - 1][k - 1] + CNK[n - 1][k]; }
const Cnk = (n, k) => (k < 0 || n < k || n < 0 ? 0 : CNK[n][k]);
function twistOf(co) { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + co[i]; return t; }
function flipOf(eo) { let t = 0; for (let i = 0; i < 11; i++) t = t * 2 + eo[i]; return t; }
function sliceOf(ep) {
 let s = 0, k = 0;
 for (let i = 0; i < 12; i++) if (ep[i] >= 8) { k++; s += Cnk(i, k); }
 return s;
}
const SLICE_SOLVED = 494;
function permRank(p, n) {
 let r = 0;
 for (let i = 0; i < n; i++) { let c = 0; for (let j = i + 1; j < n; j++) if (p[j] < p[i]) c++; r += c * FACT[n - 1 - i]; }
 return r;
}
function permUnrank(r, n) {
 const avail = []; for (let i = 0; i < n; i++) avail.push(i);
 const p = [];
 for (let i = 0; i < n; i++) { const f = FACT[n - 1 - i]; const k = (r / f) | 0; r -= k * f; p.push(avail.splice(k, 1)[0]); }
 return p;
}

const P2MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
function buildTables() {
 const twistMove = new Uint16Array(2187 * 18);
 const flipMove = new Uint16Array(2048 * 18);
 const sliceMove = new Uint16Array(495 * 18);
 const co = new Array(8), eo = new Array(12);
 for (let t = 0; t < 2187; t++) {
  let x = t, sum = 0;
  for (let i = 6; i >= 0; i--) { co[i] = x % 3; x = (x / 3) | 0; sum += co[i]; }
  co[7] = (3 - (sum % 3)) % 3;
  for (let m = 0; m < 18; m++) {
   const mc = MCP[m], mo = MCO[m]; let nt = 0;
   for (let i = 0; i < 7; i++) nt = nt * 3 + ((co[mc[i]] + mo[i]) % 3);
   twistMove[t * 18 + m] = nt;
  }
 }
 for (let t = 0; t < 2048; t++) {
  let sum = 0;
  for (let i = 0; i < 11; i++) { eo[i] = (t >> (10 - i)) & 1; sum += eo[i]; }
  eo[11] = sum % 2;
  for (let m = 0; m < 18; m++) {
   const me = MEP[m], mo = MEO[m]; let nt = 0;
   for (let i = 0; i < 11; i++) nt = nt * 2 + ((eo[me[i]] + mo[i]) % 2);
   flipMove[t * 18 + m] = nt;
  }
 }
 for (let s = 0; s < 495; s++) {
  let r = s; const ps = [];
  for (let k = 4; k >= 1; k--) { let p = k - 1; while (Cnk(p + 1, k) <= r) p++; ps.push(p); r -= Cnk(p, k); }
  const inSet = new Array(12).fill(false);
  for (const p of ps) inSet[p] = true;
  const ep = new Array(12);
  for (let m = 0; m < 18; m++) {
   const me = MEP[m];
   for (let i = 0; i < 12; i++) ep[i] = inSet[me[i]] ? 8 : 0;
   sliceMove[s * 18 + m] = sliceOf(ep);
  }
 }
 const cpermMove = new Uint16Array(40320 * 18);
 const epermMove = new Uint16Array(40320 * 18);
 const slicePermMove = new Uint16Array(24 * 18);
 for (let c = 0; c < 40320; c++) {
  const p = permUnrank(c, 8);
  for (let m = 0; m < 18; m++) {
   const mc = MCP[m], me = MEP[m];
   const np = new Array(8), ne = new Array(8);
   for (let i = 0; i < 8; i++) { np[i] = p[mc[i]]; ne[i] = p[me[i]]; }
   cpermMove[c * 18 + m] = permRank(np, 8);
   epermMove[c * 18 + m] = permRank(ne, 8);
  }
 }
 for (let c = 0; c < 24; c++) {
  const p = permUnrank(c, 4);
  for (const m of P2MOVES) {
   const me = MEP[m]; const np = new Array(4);
   for (let i = 0; i < 4; i++) np[i] = p[me[8 + i] - 8];
   slicePermMove[c * 18 + m] = permRank(np, 4);
  }
 }
 return { twistMove, flipMove, sliceMove, cpermMove, epermMove, slicePermMove };
}
const T = buildTables();

function bfsSlice(xMove, xn) {
 const yn = 495, dist = new Uint8Array(xn * yn).fill(255);
 const queue = new Int32Array(xn * yn);
 let qh = 0, qt = 0;
 dist[SLICE_SOLVED] = 0; queue[qt++] = SLICE_SOLVED;
 while (qh < qt) {
  const cur = queue[qh++], x = (cur / yn) | 0, y = cur % yn, d = dist[cur] + 1;
  for (let m = 0; m < 18; m++) {
   const ni = xMove[x * 18 + m] * yn + T.sliceMove[y * 18 + m];
   if (dist[ni] === 255) { dist[ni] = d; queue[qt++] = ni; }
  }
 }
 return dist;
}
function bfsPerm(xMove) {
 const yn = 24, dist = new Uint8Array(40320 * yn).fill(255);
 const queue = new Int32Array(40320 * yn);
 let qh = 0, qt = 0;
 dist[0] = 0; queue[qt++] = 0;
 while (qh < qt) {
  const cur = queue[qh++], x = (cur / yn) | 0, y = cur % yn, d = dist[cur] + 1;
  for (const m of P2MOVES) {
   const ni = xMove[x * 18 + m] * yn + T.slicePermMove[y * 18 + m];
   if (dist[ni] === 255) { dist[ni] = d; queue[qt++] = ni; }
  }
 }
 return dist;
}
function bfsPair(xMove, xn, yMove, yn) {
 const dist = new Uint8Array(xn * yn).fill(255);
 const queue = new Int32Array(xn * yn);
 let qh = 0, qt = 0;
 dist[0] = 0; queue[qt++] = 0;
 while (qh < qt) {
  const cur = queue[qh++], x = (cur / yn) | 0, y = cur % yn, d = dist[cur] + 1;
  for (let m = 0; m < 18; m++) {
   const ni = xMove[x * 18 + m] * yn + yMove[y * 18 + m];
   if (dist[ni] === 255) { dist[ni] = d; queue[qt++] = ni; }
  }
 }
 return dist;
}
const pruneTwistSlice = bfsSlice(T.twistMove, 2187);
const pruneFlipSlice = bfsSlice(T.flipMove, 2048);
const pruneTwistFlip = bfsPair(T.twistMove, 2187, T.flipMove, 2048);
const pruneCpermSP = bfsPerm(T.cpermMove);
const pruneEpermSP = bfsPerm(T.epermMove);
function bfsProj() {
 const dist = new Uint8Array(40320 * 495).fill(255);
 const queue = new Int32Array(40320 * 495);
 let qh = 0, qt = 0;
 const start = SLICE_SOLVED;
 dist[start] = 0; queue[qt++] = start;
 const cm = T.cpermMove, sm = T.sliceMove;
 while (qh < qt) {
  const cur = queue[qh++], cp = (cur / 495) | 0, sl = cur % 495, d = dist[cur] + 1;
  if (d > 8) continue;
  for (let m = 0; m < 18; m++) {
   const ni = cm[cp * 18 + m] * 495 + sm[sl * 18 + m];
   if (dist[ni] === 255) { dist[ni] = d; queue[qt++] = ni; }
  }
 }
 for (let i = 0; i < dist.length; i++) if (dist[i] === 255) dist[i] = 9;
 return dist;
}
const pruneCpermSlice = bfsProj();

const CF = [
 [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
 [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EF = [
 [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
 [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
const CCOL = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const ECOL = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
function parseCube(s) {
 const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
 for (let i = 0; i < 8; i++) {
  let ori = 0;
  while (ori < 3 && s[CF[i][ori]] !== 'U' && s[CF[i][ori]] !== 'D') ori++;
  const c1 = s[CF[i][(ori + 1) % 3]], c2 = s[CF[i][(ori + 2) % 3]];
  cp[i] = CCOL.findIndex((cc) => cc[0] === s[CF[i][ori]] && cc[1] === c1 && cc[2] === c2);
  co[i] = ori;
 }
 for (let i = 0; i < 12; i++) {
  const a = s[EF[i][0]], b = s[EF[i][1]];
  let j = ECOL.findIndex((ec) => ec[0] === a && ec[1] === b), o = 0;
  if (j < 0) { j = ECOL.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
  ep[i] = j; eo[i] = o;
 }
 return { cp, co, ep, eo };
}
function invertCube(c) {
 const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
 for (let i = 0; i < 8; i++) { cp[c.cp[i]] = i; co[c.cp[i]] = (3 - c.co[i]) % 3; }
 for (let i = 0; i < 12; i++) { ep[c.ep[i]] = i; eo[c.ep[i]] = c.eo[i]; }
 return { cp, co, ep, eo };
}
function applySeq(cube, seq, n) {
 const cp = cube.cp.slice(), co = cube.co.slice(), ep = cube.ep.slice(), eo = cube.eo.slice();
 const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
 for (let k = 0; k < n; k++) {
  const m = seq[k], mc = MCP[m], me = MEP[m], mo = MCO[m], mo2 = MEO[m];
  for (let i = 0; i < 8; i++) { ncp[i] = cp[mc[i]]; nco[i] = (co[mc[i]] + mo[i]) % 3; }
  for (let i = 0; i < 12; i++) { nep[i] = ep[me[i]]; neo[i] = (eo[me[i]] + mo2[i]) % 2; }
  for (let i = 0; i < 8; i++) { cp[i] = ncp[i]; co[i] = nco[i]; }
  for (let i = 0; i < 12; i++) { ep[i] = nep[i]; eo[i] = neo[i]; }
 }
 return { cp, co, ep, eo };
}

let nodesUsed = 0, nodeBudget = 0, stopFlag = false, budgetOut = false, enumAbort = false, enumCap = 0, incumbentLen = 99;
const AXIS = [0, 1, 2, 0, 1, 2];
function moveOk(face, pf, ppf) {
 if (pf < 0) return true;
 if (face === pf) return false;
 if (AXIS[face] === AXIS[pf]) {
  if (face < pf) return false;
  if (ppf >= 0 && AXIS[ppf] === AXIS[face]) return false;
 }
 return true;
}
const seq1 = new Int32Array(24);
const seq2 = new Int32Array(24);

function dfs2(cperm, eperm, sp, left, pf, ppf, d) {
 if (budgetOut) return false;
 if (++nodesUsed >= nodeBudget) { budgetOut = true; return false; }
 if (left === 0) return cperm === 0 && eperm === 0 && sp === 0;
 if (Math.max(pruneCpermSP[cperm * 24 + sp], pruneEpermSP[eperm * 24 + sp]) > left) return false;
 for (const m of P2MOVES) {
  const face = (m / 3) | 0;
  if (!moveOk(face, pf, ppf)) continue;
  seq2[d] = m;
  if (dfs2(T.cpermMove[cperm * 18 + m], T.epermMove[eperm * 18 + m], T.slicePermMove[sp * 18 + m], left - 1, face, pf, d + 1)) return true;
 }
 return false;
}
function phase2(cperm, eperm, sp, limit) {
 const lb = Math.max(pruneCpermSP[cperm * 24 + sp], pruneEpermSP[eperm * 24 + sp]);
 for (let depth = lb; depth <= limit; depth++) {
  if (dfs2(cperm, eperm, sp, depth, -1, -1, 0)) return depth;
  if (budgetOut) return -1;
 }
 return -1;
}
function dfs1(tw, fl, sl, cperm, left, pf, ppf, d, onGoal) {
 if (stopFlag || budgetOut || enumAbort) return;
 if (++nodesUsed >= nodeBudget) { budgetOut = true; return; }
 if (nodesUsed >= enumCap) { enumAbort = true; return; }
 if (left === 0) {
  if (tw === 0 && fl === 0 && sl === SLICE_SOLVED) onGoal(d);
  return;
 }
 if (Math.max(pruneTwistSlice[tw * 495 + sl], pruneFlipSlice[fl * 495 + sl], pruneTwistFlip[tw * 2048 + fl]) > left) return;
 if (d + pruneCpermSlice[cperm * 495 + sl] >= incumbentLen) return;
 for (let m = 0; m < 18; m++) {
  const face = (m / 3) | 0;
  if (!moveOk(face, pf, ppf)) continue;
  seq1[d] = m;
  dfs1(T.twistMove[tw * 18 + m], T.flipMove[fl * 18 + m], T.sliceMove[sl * 18 + m], T.cpermMove[cperm * 18 + m], left - 1, face, pf, d + 1, onGoal);
  if (stopFlag || budgetOut || enumAbort) return;
 }
}
function p2coords(st) {
 return [
  permRank(st.cp, 8),
  permRank(st.ep.slice(0, 8), 8),
  permRank(st.ep.slice(8).map((v) => v - 8), 4),
 ];
}
function h1Of(cube) {
 const tw = twistOf(cube.co), fl = flipOf(cube.eo), sl = sliceOf(cube.ep);
 return Math.max(pruneTwistSlice[tw * 495 + sl], pruneFlipSlice[fl * 495 + sl], pruneTwistFlip[tw * 2048 + fl]);
}
function solveOptimal(cube) {
 const tw0 = twistOf(cube.co), fl0 = flipOf(cube.eo), sl0 = sliceOf(cube.ep);
 const h1 = h1Of(cube);
 const cp0 = permRank(cube.cp, 8);
 let best = null;
 const memo = new Map();
 const phase2Memo = (cperm, eperm, sp, cap) => {
  const key = (cperm * 40320 + eperm) * 24 + sp;
  const ent = memo.get(key);
  if (ent !== undefined) {
   if (ent.d !== undefined) return ent.d <= cap ? ent : null;
   if (ent.lb > cap) return null;
  }
  const l2 = phase2(cperm, eperm, sp, cap);
  if (budgetOut) return null;
  if (l2 >= 0) {
   const ent2 = { d: l2, sol: [...seq2.slice(0, l2)] };
   memo.set(key, ent2);
   return ent2;
  }
  memo.set(key, { lb: cap + 1 });
  return null;
 };
 incumbentLen = 99;
 let greedyDepths = 0;
 for (let a = h1; a <= 13 && greedyDepths < 2 && !budgetOut; a++) {
  let endpoints = 0, scored = 0;
  enumAbort = false; enumCap = nodesUsed + 20_000_000;
  dfs1(tw0, fl0, sl0, cp0, a, -1, -1, 0, (d) => {
   endpoints++;
   if (scored >= 32) return;
   scored++;
   const [cperm, eperm, sp] = p2coords(applySeq(cube, seq1, d));
   const ent = phase2Memo(cperm, eperm, sp, 26);
   if (ent && (!best || a + ent.d < best.length)) { best = [...seq1.slice(0, d), ...ent.sol]; incumbentLen = best.length; }
  });
  if (endpoints > 0) greedyDepths++;
 }
 if (!best) return [];
 const frames = [cube, invertCube(cube)].map((frame) => ({
  frame, tw: twistOf(frame.co), fl: flipOf(frame.eo), sl: sliceOf(frame.ep),
  cp: permRank(frame.cp, 8), h1: h1Of(frame),
 }));
 const runSplit = (F, a, cap) => {
  enumAbort = false; enumCap = nodesUsed + cap;
  dfs1(F.tw, F.fl, F.sl, F.cp, a, -1, -1, 0, (d) => {
   const [cperm, eperm, sp] = p2coords(applySeq(F.frame, seq1, d));
   const lb2 = Math.max(pruneCpermSP[cperm * 24 + sp], pruneEpermSP[eperm * 24 + sp]);
   if (a + lb2 >= best.length) return;
   const ent = phase2Memo(cperm, eperm, sp, best.length - 1 - a);
   if (ent && a + ent.d < best.length) {
    let sol = [...seq1.slice(0, d), ...ent.sol];
    if (F.frame !== cube) sol = sol.map((m) => ((m / 3) | 0) * 3 + [2, 1, 0][m % 3]).reverse();
    best = sol; incumbentLen = sol.length;
   }
  });
 };
 for (const cap of [3_000_000, 20_000_000]) {
  for (let a = Math.min(...frames.map((F) => F.h1)); a < best.length && a <= 14 && !budgetOut; a++) {
   for (const F of frames) {
    if (budgetOut) break;
    if (a >= F.h1) runSplit(F, a, cap);
   }
  }
 }
 return best;
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const NAMES = ['U', 'R', 'F', 'D', 'L', 'B'];
const SUF = ['', '2', "'"];
nodeBudget = 55_000_000;
for (const id of readdirSync(I).sort()) {
 const s = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
 nodesUsed = 0; budgetOut = false; stopFlag = false;
 const sol = solveOptimal(parseCube(s));
 mkdirSync(join(O, id), { recursive: true });
 writeFileSync(join(O, id, 'solution.txt'), sol.map((m) => NAMES[(m / 3) | 0] + SUF[m % 3]).join(' ') + '\n');
}
