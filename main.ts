// Two-phase (Kociemba-style) Rubik's cube solver, written from scratch.
// Phase 1 drives twist/flip/slice coordinates into the subgroup
// G1 = <U,D,R2,L2,F2,B2>; phase 2 solves inside G1.  Search effort is
// budgeted by deterministic node counts, never by the clock, so repeated
// runs produce byte-identical output.
import { readFileSync, writeFileSync, mkdirSync, readdirSync } from "node:fs";
import { join } from "node:path";

const FACES = "URFDLB";
// Facelet geometry: position + outward normal for each of the 54 stickers,
// in Kociemba order (U1..U9, R1..R9, F1..F9, D1..D9, L1..L9, B1..B9).
const POS = [], NOR = [];
for (let f = 0; f < 6; f++) for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) {
  let p, n;
  if (f === 0) { p = [c - 1, 1, r - 1]; n = [0, 1, 0]; }
  else if (f === 1) { p = [1, 1 - r, 1 - c]; n = [1, 0, 0]; }
  else if (f === 2) { p = [c - 1, 1 - r, 1]; n = [0, 0, 1]; }
  else if (f === 3) { p = [c - 1, -1, 1 - r]; n = [0, -1, 0]; }
  else if (f === 4) { p = [-1, 1 - r, c - 1]; n = [-1, 0, 0]; }
  else { p = [1 - c, 1 - r, -1]; n = [0, 0, -1]; }
  POS.push(p); NOR.push(n);
}
const faceletAt = new Map();
for (let i = 0; i < 54; i++) faceletAt.set(POS[i].join(",") + "|" + NOR[i].join(","), i);

// Clockwise quarter turn seen from outside face f: rotate the layer whose
// coordinate along the face normal is +1 by -90 degrees about that normal.
function rotCW(v, a) {
  const cross = [a[1] * v[2] - a[2] * v[1], a[2] * v[0] - a[0] * v[2], a[0] * v[1] - a[1] * v[0]];
  const dot = a[0] * v[0] + a[1] * v[1] + a[2] * v[2];
  return [a[0] * dot - cross[0], a[1] * dot - cross[1], a[2] * dot - cross[2]];
}
// faceletPerm[move][dest] = src, move = face*3 + power (0=CW,1=half,2=CCW)
const faceletPerm = [];
for (let f = 0; f < 6; f++) {
  const axis = NOR[f * 9 + 4];
  let perm = Array.from({ length: 54 }, (_, i) => i);
  for (let power = 0; power < 3; power++) {
    const next = new Array(54);
    for (let i = 0; i < 54; i++) {
      let p = POS[i], n = NOR[i];
      if (p[0] * axis[0] + p[1] * axis[1] + p[2] * axis[2] === 1) {
        p = rotCW(p, axis); n = rotCW(n, axis);
      }
      next[faceletAt.get(p.join(",") + "|" + n.join(","))] = perm[i];
    }
    perm = next;
    faceletPerm[f * 3 + power] = perm.slice();
  }
}

// Cubie positions, primary (U/D, resp. F/B for slice edges) sticker first.
const CORNER_F = [[8,9,20],[6,18,38],[0,36,47],[2,45,11],[29,26,15],[27,44,24],[33,53,42],[35,17,51]];
const EDGE_F = [[5,10],[7,19],[3,37],[1,46],[32,16],[28,25],[30,43],[34,52],[23,12],[21,41],[50,39],[48,14]];
const cornerId = new Map(), edgeId = new Map();
for (let i = 0; i < 8; i++)
  cornerId.set(CORNER_F[i].map((s) => (s / 9) | 0).sort().join(""), i);
for (let i = 0; i < 12; i++)
  edgeId.set(EDGE_F[i].map((s) => (s / 9) | 0).sort().join(""), i);

function parseCubie(colors) {
  const cp = [], co = [], ep = [], eo = [];
  for (let i = 0; i < 8; i++) {
    const cs = CORNER_F[i].map((s) => colors[s]);
    const id = cornerId.get(cs.slice().sort().join(""));
    cp.push(id); co.push(cs.indexOf(id < 4 ? 0 : 3));
  }
  for (let i = 0; i < 12; i++) {
    const cs = EDGE_F[i].map((s) => colors[s]);
    const id = edgeId.get(cs.slice().sort().join(""));
    ep.push(id);
    const primary = id < 4 ? 0 : id < 8 ? 3 : (id < 10 ? 2 : 5);
    eo.push(cs[0] === primary ? 0 : 1);
  }
  return { cp, co, ep, eo };
}

// Cubie move tables, derived by applying each facelet permutation to the
// solved cube: moveCubie[m].cp[i] is the cubie that lands at position i.
const solvedColors = Array.from({ length: 54 }, (_, i) => (i / 9) | 0);
const moveCubie = faceletPerm.map((perm) =>
  parseCubie(perm.map((src) => solvedColors[src])));
// ---- Coordinates -----------------------------------------------------------
const twistOf = (co) => { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + co[i]; return t; };
const flipOf = (eo) => { let t = 0; for (let i = 0; i < 11; i++) t = t * 2 + eo[i]; return t; };
const maskRank = new Int32Array(4096).fill(-1), rankMask = [];
for (let mask = 4095; mask >= 0; mask--) {
  let bits = 0; for (let i = 0; i < 12; i++) bits += (mask >> i) & 1;
  if (bits === 4) { maskRank[mask] = rankMask.length; rankMask.push(mask); }
}
const sliceOf = (ep) => {
  let mask = 0;
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) mask |= 1 << i;
  return maskRank[mask];
};
function permUnrank(rank, n, base) {
  const avail = Array.from({ length: n }, (_, i) => base + i), out = [];
  const fact = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
  for (let i = n; i >= 1; i--) {
    const idx = (rank / fact[i - 1]) | 0;
    out.push(avail[idx]);
    avail.splice(idx, 1);
    rank %= fact[i - 1];
  }
  return out;
}
const identity = () => ({
  cp: [0,1,2,3,4,5,6,7], co: [0,0,0,0,0,0,0,0],
  ep: [0,1,2,3,4,5,6,7,8,9,10,11], eo: [0,0,0,0,0,0,0,0,0,0,0,0],
});

// Move tables per coordinate.
const FACT = [5040, 720, 120, 24, 6, 2, 1];
function rank8(p, off) {
  let rank = 0, seen = 0;
  for (let i = 0; i < 7; i++) {
    const v = p[off + i];
    let x = seen & ((1 << v) - 1);
    x = x - ((x >> 1) & 0x55); x = (x & 0x33) + ((x >> 2) & 0x33);
    rank += (v - ((x + (x >> 4)) & 0xf)) * FACT[i];
    seen |= 1 << v;
  }
  return rank;
}
function rank4(p, off) {
  let rank = 0, seen = 0;
  for (let i = 0; i < 3; i++) {
    const v = p[off + i] - 8;
    let x = seen & ((1 << v) - 1);
    x = x - ((x >> 1) & 0x55); x = (x & 0x33) + ((x >> 2) & 0x33);
    rank += (v - ((x + (x >> 4)) & 0xf)) * [6, 2, 1][i];
    seen |= 1 << v;
  }
  return rank;
}
function buildMoveTable(size, decode, encode, moves) {
  const table = new Uint16Array(size * moves.length);
  const scratch = { cp: new Array(8), co: new Array(8),
                    ep: new Array(12), eo: new Array(12) };
  for (let coord = 0; coord < size; coord++) {
    const st = decode(coord);
    for (let k = 0; k < moves.length; k++) {
      const mv = moveCubie[moves[k]];
      for (let i = 0; i < 8; i++) {
        scratch.cp[i] = st.cp[mv.cp[i]];
        scratch.co[i] = (st.co[mv.cp[i]] + mv.co[i]) % 3;
      }
      for (let i = 0; i < 12; i++) {
        scratch.ep[i] = st.ep[mv.ep[i]];
        scratch.eo[i] = (st.eo[mv.ep[i]] + mv.eo[i]) & 1;
      }
      table[coord * moves.length + k] = encode(scratch);
    }
  }
  return table;
}
const ALL = Array.from({ length: 18 }, (_, i) => i);
// Phase-2 moves: U,U2,U',D,D2,D',R2,L2,F2,B2
const P2 = [0,1,2,9,10,11,4,13,7,16];
const twistMove = buildMoveTable(2187, (c) => {
  const st = identity(); let sum = 0;
  for (let i = 6; i >= 0; i--) { st.co[i] = c % 3; sum += st.co[i]; c = (c / 3) | 0; }
  st.co[7] = (3 - (sum % 3)) % 3; return st;
}, (st) => twistOf(st.co), ALL);
const flipMove = buildMoveTable(2048, (c) => {
  const st = identity(); let sum = 0;
  for (let i = 10; i >= 0; i--) { st.eo[i] = c & 1; sum += st.eo[i]; c >>= 1; }
  st.eo[11] = sum & 1; return st;
}, (st) => flipOf(st.eo), ALL);
const sliceMove = buildMoveTable(495, (c) => {
  const st = identity(), mask = rankMask[c];
  let sliceEdge = 8, udEdge = 0;
  for (let i = 0; i < 12; i++) st.ep[i] = ((mask >> i) & 1) ? sliceEdge++ : udEdge++;
  return st;
}, (st) => sliceOf(st.ep), ALL);
const cornerMove = buildMoveTable(40320, (c) => {
  const st = identity(); st.cp = permUnrank(c, 8, 0); return st;
}, (st) => rank8(st.cp, 0), P2);
const udEdgeMove = buildMoveTable(40320, (c) => {
  const st = identity(); st.ep = permUnrank(c, 8, 0).concat([8,9,10,11]); return st;
}, (st) => rank8(st.ep, 0), P2);
const slicePermMove = buildMoveTable(24, (c) => {
  const st = identity(); st.ep = [0,1,2,3,4,5,6,7].concat(permUnrank(c, 4, 8)); return st;
}, (st) => rank4(st.ep, 8), P2);

// ---- Pruning tables (BFS distances in combined coordinates) ----------------
function bfsPrune(sizeA, sizeB, moveA, moveB, nMoves) {
  const dist = new Int8Array(sizeA * sizeB).fill(-1);
  const queue = new Int32Array(sizeA * sizeB);
  const scaledA = new Int32Array(moveA.length);
  for (let i = 0; i < moveA.length; i++) scaledA[i] = moveA[i] * sizeB;
  let head = 0, tail = 0;
  dist[0] = 0; queue[tail++] = 0;
  while (head < tail) {
    const cur = queue[head++], a = (cur / sizeB) | 0, b = cur - a * sizeB, d = dist[cur] + 1;
    const baseA = a * nMoves, baseB = b * nMoves;
    for (let k = 0; k < nMoves; k++) {
      const nxt = scaledA[baseA + k] + moveB[baseB + k];
      if (dist[nxt] < 0) { dist[nxt] = d; queue[tail++] = nxt; }
    }
  }
  return dist;
}
const cornerMoveAll = buildMoveTable(40320, (c) => {
  const st = identity(); st.cp = permUnrank(c, 8, 0); return st;
}, (st) => rank8(st.cp, 0), ALL);
const pruneTwistSlice = bfsPrune(2187, 495, twistMove, sliceMove, 18);
const pruneFlipSlice = bfsPrune(2048, 495, flipMove, sliceMove, 18);
const pruneTwistFlip = bfsPrune(2187, 2048, twistMove, flipMove, 18);
const pruneCornerSP = bfsPrune(40320, 24, cornerMove, slicePermMove, 10);
const pruneUdSP = bfsPrune(40320, 24, udEdgeMove, slicePermMove, 10);

// Move ordering / pruning helpers.  Opposite faces commute, so after a move
// on one face of an opposite pair only the other face in canonical order
// (U then D, R then L, F then B) may follow; same face never repeats.
const OPP = [3, 4, 5, 0, 1, 2];
function allowed(face, prevFace) {
  if (face === prevFace) return false;
  if (OPP[face] === prevFace && face < prevFace) return false;
  return true;
}

// ---- Search -----------------------------------------------------------------
// One cube's solver state; `budget` is a deterministic node allowance shared
// by phase-1 and phase-2 expansions, decremented as the search proceeds.
const ALLOWED = [];
for (let prev = -1; prev < 6; prev++) {
  const list = [];
  for (let m = 0; m < 18; m++) if (prev < 0 || allowed((m / 3) | 0, prev)) list.push(m);
  ALLOWED.push(list);
}
const ALLOWED2 = [];
for (let prev = -1; prev < 6; prev++) {
  const list = [];
  for (let k = 0; k < 10; k++) if (prev < 0 || allowed((P2[k] / 3) | 0, prev)) list.push(k);
  ALLOWED2.push(list);
}
class Solver {
  constructor(cubie) {
    this.cubie = cubie;
    this.twist = twistOf(cubie.co);
    this.flip = flipOf(cubie.eo);
    this.slice = sliceOf(cubie.ep);
    this.corner = rank8(cubie.cp, 0);
    this.ep = cubie.ep.slice();
    this.tmp = new Array(12);
    this.best = null;      // array of moves
    this.bestLen = 99;
    this.budget = 0;
    this.nodes = 0;
    this.leaves = 0;
    this.p2nodes = 0;
  }
  h1(twist, flip, slice) {
    let h = pruneTwistSlice[twist * 495 + slice];
    const b = pruneFlipSlice[flip * 495 + slice];
    if (b > h) h = b;
    const c = pruneTwistFlip[(twist << 11) + flip];
    return c > (b > h ? b : h) ? c : (b > h ? b : h);
  }
  applyEp(m) {
    const mv = moveCubie[m].ep, ep = this.ep, tmp = this.tmp;
    for (let i = 0; i < 12; i++) tmp[i] = ep[mv[i]];
    for (let i = 0; i < 12; i++) ep[i] = tmp[i];
  }
  // Phase 2 IDA*: find a G1 solution of length <= bound, or null.
  phase2(corner, ud, sp, bound, prevFace, path) {
    if (corner === 0 && ud === 0 && sp === 0) return path.slice();
    if (bound === 0) return null;
    if (--this.budget < 0) return null;
    this.nodes++; this.p2nodes++;
    const list = ALLOWED2[prevFace + 1];
    for (let i = 0; i < list.length; i++) {
      const k = list[i];
      const nc = cornerMove[corner * 10 + k];
      const nu = udEdgeMove[ud * 10 + k];
      const ns = slicePermMove[sp * 10 + k];
      if (pruneCornerSP[nc * 24 + ns] >= bound) continue;
      if (pruneUdSP[nu * 24 + ns] >= bound) continue;
      const m = P2[k];
      path.push(m);
      const found = this.phase2(nc, nu, ns, bound - 1, (m / 3) | 0, path);
      if (found) return found;
      path.pop();
      if (this.budget < 0) return null;
    }
    return null;
  }
  // Try phase 2 from the G1 state reached by phase1Path; on success with
  // total length <= target, record and return true.
  tryPhase2(phase1Path, target, cap) {
    this.leaves++;
    this.budget -= 6; this.nodes += 6;
    // Reconstruct edge permutation and corner coordinate at this G1 leaf
    // from the phase-1 path (cheaper than carrying them through the tree).
    const ep = this.ep, init = this.cubie.ep;
    for (let i = 0; i < 12; i++) ep[i] = init[i];
    let corner = this.corner;
    for (const m of phase1Path) {
      this.applyEp(m);
      corner = cornerMoveAll[corner * 18 + m];
    }
    const ud = rank8(this.ep, 0);
    const sp = rank4(this.ep, 8);
    const bound = target - phase1Path.length;
    if (bound < 0) return false;
    if (pruneCornerSP[corner * 24 + sp] > bound) return false;
    if (pruneUdSP[ud * 24 + sp] > bound) return false;
    const prevFace = phase1Path.length ? (phase1Path[phase1Path.length - 1] / 3) | 0 : -1;
    let sol2;
    if (cap && this.budget > cap) {
      const saved = this.budget, before = this.nodes;
      this.budget = cap;
      sol2 = this.phase2(corner, ud, sp, bound, prevFace, []);
      this.budget = saved - (this.nodes - before);
    } else {
      sol2 = this.phase2(corner, ud, sp, bound, prevFace, []);
    }
    if (sol2) {
      this.best = phase1Path.concat(sol2);
      this.bestLen = mergeMoves(this.best).length;
      return true;
    }
    return false;
  }
  // DFS phase 1 to exactly depthLeft more moves, ending in G1.
  phase1(twist, flip, slice, depthLeft, prevFace, path) {
    if (depthLeft === 0) {
      if (twist === 0 && flip === 0 && slice === 0)
        return this.tryPhase2(path, this.bestLen - 1, 50000);
      return false;
    }
    if (--this.budget < 0) return false;
    this.nodes++;
    const list = ALLOWED[prevFace + 1];
    const rem = depthLeft - 1;
    const tb = twist * 18, fb = flip * 18, sb = slice * 18;
    for (let i = 0; i < list.length; i++) {
      const m = list[i];
      const nt = twistMove[tb + m];
      const ns = sliceMove[sb + m];
      if (pruneTwistSlice[nt * 495 + ns] > rem) continue;
      const nf = flipMove[fb + m];
      if (pruneFlipSlice[nf * 495 + ns] > rem) continue;
      if (pruneTwistFlip[(nt << 11) + nf] > rem) continue;
      path.push(m);
      this.phase1(nt, nf, ns, rem, (m / 3) | 0, path);
      path.pop();
      if (this.budget < 0) return false;
    }
    return false;
  }
  // Improvement search: enumerate G1 states by increasing phase-1 depth.
  // Small depths have little slack over the phase-1 heuristic, so their
  // trees are far smaller than deep ones; each G1 leaf gets a capped
  // phase-2 attempt against the current best length minus one.  The node
  // budget is split evenly across depths, unused shares rolling forward.
  improveSearch(budget) {
    const h = this.h1(this.twist, this.flip, this.slice);
    let remaining = budget;
    const depths = [];
    for (let d1 = h; d1 <= 13 && d1 < this.bestLen; d1++) depths.push(d1);
    depths.forEach((d1, i) => {
      if (remaining <= 0 || d1 >= this.bestLen) return;
      this.budget = (remaining / (depths.length - i)) | 0;
      const before = this.nodes;
      this.phase1(this.twist, this.flip, this.slice, d1, -1, []);
      remaining -= this.nodes - before;
    });
  }
  // First solution: enumerate G1 states at minimal phase-1 depth (bounded),
  // keep the one with the smallest phase-2 heuristic, then solve its phase 2
  // with a growing bound.  Falls back to deeper phase 1 if needed.
  initialSolution(budget) {
    this.budget = budget;
    const h = this.h1(this.twist, this.flip, this.slice);
    for (let d1 = h; d1 <= 13; d1++) {
      let bestLeaf = null, bestH2 = 99, leafCount = 0;
      const walkStart = this.nodes;
      const walk = (twist, flip, slice, left, prevFace, path) => {
        if (this.budget < 0 || leafCount > 60000 ||
            this.nodes - walkStart > 60000) return;
        if (left === 0) {
          if (twist === 0 && flip === 0 && slice === 0) {
            leafCount++;
            const ep = this.ep, init = this.cubie.ep;
            for (let i = 0; i < 12; i++) ep[i] = init[i];
            let corner = this.corner;
            for (const m of path) {
              this.applyEp(m);
              corner = cornerMoveAll[corner * 18 + m];
            }
            const ud = rank8(this.ep, 0), sp = rank4(this.ep, 8);
            const h2 = Math.max(pruneCornerSP[corner * 24 + sp],
                                pruneUdSP[ud * 24 + sp]);
            if (h2 < bestH2) { bestH2 = h2; bestLeaf = path.slice(); }
          }
          return;
        }
        if (--this.budget < 0) return;
        this.nodes++;
        const list = ALLOWED[prevFace + 1], rem = left - 1;
        for (let i = 0; i < list.length; i++) {
          const m = list[i];
          const nt = twistMove[twist * 18 + m];
          const nf = flipMove[flip * 18 + m];
          const ns = sliceMove[slice * 18 + m];
          if (pruneTwistSlice[nt * 495 + ns] > rem) continue;
          if (pruneFlipSlice[nf * 495 + ns] > rem) continue;
          if (pruneTwistFlip[(nt << 11) + nf] > rem) continue;
          path.push(m);
          walk(nt, nf, ns, rem, (m / 3) | 0, path);
          path.pop();
          if (this.budget < 0 || leafCount > 60000) return;
        }
      };
      walk(this.twist, this.flip, this.slice, d1, -1, []);
      if (bestLeaf) {
        let ok = false;
        for (let extra = 0; extra <= 18 && !ok; extra += 3)
          ok = this.tryPhase2(bestLeaf, d1 + bestH2 + extra, 30000);
        if (ok) return true;
      }
      if (this.budget < 0) return false;
    }
    return false;
  }
}

function mergeMoves(moves) {
  const out = [];
  for (const m of moves) {
    const face = (m / 3) | 0, power = m % 3;
    if (out.length && ((out[out.length - 1] / 3) | 0) === face) {
      const prev = out.pop() % 3;
      const total = (prev + 1 + power + 1) % 4; // quarter turns
      if (total !== 0) out.push(face * 3 + (total - 1));
    } else out.push(m);
  }
  return out;
}
const moveName = (m) => FACES[(m / 3) | 0] + ["", "2", "'"][m % 3];

// ---- Driver ------------------------------------------------------------------
// The two-phase subgroup is defined around the UD axis; rotating the whole
// cube puts the RL or FB axis in that role instead, giving three different
// searches whose shortest result wins.
const ROTATIONS = [
  (v) => v,
  (v) => [v[0], -v[2], v[1]],   // UD axis -> FB axis
  (v) => [-v[1], v[0], v[2]],   // UD axis -> RL axis
];
const orientations = ROTATIONS.map((rot) => {
  // perm[dest] = src for the physically rotated cube; faceMap sends a move
  // face in the rotated frame back to the original face.
  const perm = new Array(54), faceMap = new Array(6);
  for (let i = 0; i < 54; i++) {
    const dest = faceletAt.get(rot(POS[i]).join(",") + "|" + rot(NOR[i]).join(","));
    perm[dest] = i;
  }
  for (let f = 0; f < 6; f++) {
    const n = NOR[f * 9 + 4];
    // original face whose normal rotates to n
    for (let g = 0; g < 6; g++)
      if (rot(NOR[g * 9 + 4]).join(",") === n.join(",")) faceMap[f] = g;
  }
  return { perm, faceMap };
});
const inDir = process.argv[2] || "/input";
const outDir = process.argv[3] || "/output";
const debug = process.argv[4] === "debug";
const ids = readdirSync(inDir).sort();
const TOTAL_BUDGET = Number(process.argv[5] || 36000000);
const perCube = (TOTAL_BUDGET / ids.length) | 0;
const results = ids.map((id) => {
  const text = readFileSync(join(inDir, id, "cube.txt"), "utf8").trim();
  const colors = [...text].map((ch) => FACES.indexOf(ch));
  const solvers = orientations.map(({ perm }) =>
    new Solver(parseCubie(perm.map((src) => colors[src]))));
  let best = null, bestLen = 99, nodes = 0, leaves = 0;
  const consider = (s, faceMap) => {
    if (!s.best) return;
    const mapped = mergeMoves(s.best.map(
      (m) => faceMap[(m / 3) | 0] * 3 + (m % 3)));
    if (mapped.length < bestLen) { best = mapped; bestLen = mapped.length; }
  };
  solvers.forEach((s, i) => {
    if (i === 0) {
      s.initialSolution(700000);
      if (!s.best) s.initialSolution(30000000);
      consider(s, orientations[i].faceMap);
    }
  });
  const weights = [0.5, 0.25, 0.25];
  solvers.forEach((s, i) => {
    s.bestLen = Math.min(s.bestLen, bestLen);
    const before = s.nodes;
    s.improveSearch((perCube * weights[i]) | 0);
    nodes += s.nodes - before;
    leaves += s.leaves;
    consider(s, orientations[i].faceMap);
  });
  if (debug) console.error(id, "moves", bestLen, "nodes", nodes,
    "leaves", leaves, best.map(moveName).join(" "));
  return best;
});
ids.forEach((id, i) => {
  mkdirSync(join(outDir, id), { recursive: true });
  writeFileSync(join(outDir, id, "solution.txt"),
    results[i].map(moveName).join(" ") + "\n");
});
