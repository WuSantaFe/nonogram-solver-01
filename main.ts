// Nonogram solver v3 — original code written for make.fun
// nonogram-solver-01-run-20261202. Node 22, no dependencies.
// Interface (from competition detail + baseline entry point): run as
// `node /bot/main.ts`. Input dir is $MAKEFUN_INPUT_DIR (or $INPUT_DIR,
// else /input); output dir is $MAKEFUN_OUTPUT_DIR (or $OUTPUT_DIR,
// else /output). Each instance is a subdirectory holding puzzle.txt;
// the solver writes <id>/solution.txt with '#' filled and '.' empty.
// Deterministic: no wall clock, no Math.random; all randomness comes
// from a fixed-seed LCG keyed on the puzzle itself, and all budgets
// are counted in work (line solves / search nodes / probes / SA moves).
// v1 (main.v1.ts): DP line propagation + first-unknown-cell search;
//   solved the 4 small practice puzzles, timed out on the 44x43.
// v2: dirty-queue propagation, placement-count line branching,
//   most-constrained-cell branching, simulated-annealing fallback;
//   small puzzles 4/4 in 267 ms, but SA stalled on medium puzzles
//   (best energy ~300, 0 exact columns) and exact search thrashed.
// v3: adds probing (singleton consistency) before exact search.
//   Probing cracks the 49x40 practice puzzle (92 -> 1935 known cells
//   in 4 rounds; the last 25 fall to exact search) but forces almost
//   nothing on the 44x43 and the 60-70 puzzles, so those stay hard.
//   SA is kept only as a small, bounded last resort.
import fs from 'node:fs';
import path from 'node:path';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR || process.env.INPUT_DIR || '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR || process.env.OUTPUT_DIR || '/output';

function parsePuzzle(text) {
  const lines = text.split('\n');
  const head = lines[0].trim().split(/\s+/).map(Number);
  const W = head[0], H = head[1];
  function clue(line) {
    const t = (line || '').trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number);
  }
  const rows = [];
  for (let r = 0; r < H; r++) rows.push(clue(lines[1 + r]));
  const cols = [];
  for (let c = 0; c < W; c++) cols.push(clue(lines[1 + H + c]));
  return { W, H, rows, cols };
}

// ---- deterministic PRNG (LCG) ----
function makeRng(seed) {
  let s = seed >>> 0;
  return function () {
    s = (Math.imul(s, 1664525) + 1013904223) >>> 0;
    return s / 4294967296;
  };
}
function fnv(str) {
  let h = 2166136261;
  for (let i = 0; i < str.length; i++) { h ^= str.charCodeAt(i); h = Math.imul(h, 16777619); }
  return h >>> 0;
}

// ---- line solver via forward/backward DP (same DP as v1, verified) ----
let lineSolves = 0;
function solveLine(line, clues) {
  lineSolves++;
  const n = line.length;
  const k = clues.length;
  const emptyPref = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) emptyPref[i + 1] = emptyPref[i] + (line[i] === 0 ? 1 : 0);
  const rangeHasEmpty = (a, b) => emptyPref[b] - emptyPref[a] > 0;
  const pref = [];
  for (let i = 0; i <= n; i++) pref.push(new Array(k + 1).fill(false));
  pref[0][0] = true;
  for (let i = 1; i <= n; i++) pref[i][0] = pref[i - 1][0] && line[i - 1] !== 1;
  for (let i = 1; i <= n; i++) {
    for (let j = 1; j <= k; j++) {
      let ok = false;
      if (line[i - 1] !== 1 && pref[i - 1][j]) ok = true;
      if (!ok) {
        const len = clues[j - 1];
        const s = i - len;
        if (s >= 0 && !rangeHasEmpty(s, i)) {
          if (s === 0) { if (pref[0][j - 1]) ok = true; }
          else if (line[s - 1] !== 1 && pref[s - 1][j - 1]) ok = true;
        }
      }
      pref[i][j] = ok;
    }
  }
  const suff = [];
  for (let i = 0; i <= n + 1; i++) suff.push(new Array(k + 1).fill(false));
  suff[n][k] = true;
  suff[n + 1][k] = true;
  for (let i = n - 1; i >= 0; i--) suff[i][k] = suff[i + 1][k] && line[i] !== 1;
  for (let i = n - 1; i >= 0; i--) {
    for (let j = k - 1; j >= 0; j--) {
      let ok = false;
      if (line[i] !== 1 && suff[i + 1][j]) ok = true;
      if (!ok) {
        const len = clues[j];
        const e = i + len;
        if (e <= n && !rangeHasEmpty(i, e)) {
          if (e === n) { if (suff[n][j + 1]) ok = true; }
          else if (line[e] !== 1 && suff[e + 1][j + 1]) ok = true;
        }
      }
      suff[i][j] = ok;
    }
  }
  if (!pref[n][k]) return { contradiction: true, changed: false };
  let changed = false;
  for (let i = 0; i < n; i++) {
    if (line[i] !== -1) continue;
    let emptyPossible = false;
    for (let j = 0; j <= k; j++) {
      if (pref[i][j] && suff[i + 1][j]) { emptyPossible = true; break; }
    }
    let filledPossible = false;
    outer: for (let j = 0; j < k; j++) {
      const len = clues[j];
      for (let s = i - len + 1; s <= i; s++) {
        if (s < 0 || s + len > n) continue;
        if (rangeHasEmpty(s, s + len)) continue;
        if (s > 0 && line[s - 1] === 1) continue;
        if (s + len < n && line[s + len] === 1) continue;
        if (!(s === 0 ? j === 0 : pref[s - 1][j])) continue;
        if (!suff[s + len + 1][j + 1]) continue;
        filledPossible = true;
        break outer;
      }
    }
    if (!filledPossible && !emptyPossible) return { contradiction: true, changed };
    if (filledPossible && !emptyPossible) { line[i] = 1; changed = true; }
    else if (emptyPossible && !filledPossible) { line[i] = 0; changed = true; }
  }
  return { contradiction: false, changed };
}

// ---- dirty-queue propagation ----
// dirtyR/dirtyC are Uint8Array flags. rowBuf/colBuf are scratch buffers.
function propagate(grid, W, H, rows, cols, dirtyR, dirtyC, rowBuf, colBuf) {
  const rStack = [];
  const cStack = [];
  for (let r = 0; r < H; r++) if (dirtyR[r]) rStack.push(r);
  for (let c = 0; c < W; c++) if (dirtyC[c]) cStack.push(c);
  dirtyR.fill(0);
  dirtyC.fill(0);
  while (rStack.length || cStack.length) {
    while (rStack.length) {
      const r = rStack.pop();
      for (let c = 0; c < W; c++) rowBuf[c] = grid[r * W + c];
      const res = solveLine(rowBuf.subarray(0, W), rows[r]);
      if (res.contradiction) return 'contradiction';
      if (res.changed) {
        for (let c = 0; c < W; c++) {
          if (rowBuf[c] !== grid[r * W + c]) {
            grid[r * W + c] = rowBuf[c];
            if (!dirtyC[c]) { dirtyC[c] = 1; cStack.push(c); }
          }
        }
      }
    }
    while (cStack.length) {
      const c = cStack.pop();
      for (let r = 0; r < H; r++) colBuf[r] = grid[r * W + c];
      const res = solveLine(colBuf.subarray(0, H), cols[c]);
      if (res.contradiction) return 'contradiction';
      if (res.changed) {
        for (let r = 0; r < H; r++) {
          if (colBuf[r] !== grid[r * W + c]) {
            grid[r * W + c] = colBuf[r];
            if (!dirtyR[r]) { dirtyR[r] = 1; rStack.push(r); }
          }
        }
      }
    }
  }
  return 'ok';
}

function isSolved(grid) {
  for (let i = 0; i < grid.length; i++) if (grid[i] === -1) return false;
  return true;
}

// ---- placement counting for one line (capped) ----
function countPlacements(line, clues, cap) {
  const n = line.length, k = clues.length;
  const ways = [];
  for (let i = 0; i <= n; i++) ways.push(new Array(k + 1).fill(0));
  ways[0][0] = 1;
  for (let i = 1; i <= n; i++) {
    ways[i][0] = (line[i - 1] !== 1 && ways[i - 1][0]) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      let v = line[i - 1] !== 1 ? ways[i - 1][j] : 0;
      const len = clues[j - 1], s = i - len;
      if (s >= 0) {
        let blockOk = true;
        for (let t = s; t < i; t++) if (line[t] === 0) { blockOk = false; break; }
        if (blockOk) {
          if (s === 0) v += ways[0][j - 1];
          else if (line[s - 1] !== 1) v += ways[s - 1][j - 1];
        }
      }
      ways[i][j] = Math.min(cap + 1, v);
    }
  }
  return ways[n][k];
}

// Enumerate consistent completions of a line (full line arrays), at most `limit`.
function enumPlacements(line, clues, limit) {
  const n = line.length, k = clues.length;
  const out = [];
  const cur = Int8Array.from(line);
  function rec(pos, j) {
    if (out.length >= limit) return;
    if (j === k) {
      for (let i = pos; i < n; i++) if (cur[i] === 1) return;
      for (let i = pos; i < n; i++) if (cur[i] === -1) cur[i] = 0;
      out.push(Int8Array.from(cur));
      for (let i = pos; i < n; i++) if (line[i] === -1) cur[i] = -1;
      return;
    }
    if (pos >= n) return;
    const len = clues[j];
    // Option 1: leave cell pos empty (only if not forced filled).
    if (cur[pos] !== 1) {
      const save = cur[pos];
      cur[pos] = 0;
      rec(pos + 1, j);
      cur[pos] = save;
      if (out.length >= limit) return;
    }
    // Option 2: start block j at pos.
    if (pos + len <= n) {
      let ok = true;
      for (let t = pos; t < pos + len; t++) if (cur[t] === 0) { ok = false; break; }
      if (ok && (pos + len === n || cur[pos + len] !== 1)) {
        const saved = [];
        for (let t = pos; t < pos + len; t++) { saved.push(cur[t]); cur[t] = 1; }
        let sepSave = -2;
        if (pos + len < n) { sepSave = cur[pos + len]; cur[pos + len] = 0; }
        rec(pos + len + 1, j + 1);
        for (let t = pos; t < pos + len; t++) cur[t] = saved[t - pos];
        if (sepSave !== -2) cur[pos + len] = sepSave;
      }
    }
  }
  rec(0, 0);
  return out;
}

// ---- probing (singleton consistency) ----
// For each unknown cell, try both values with propagation; if one value
// contradicts, the cell must be the other. Runs in rounds until a round
// forces nothing. Work-budgeted via ctx.probeLimit; a round aborts early
// if 1000 consecutive probes force nothing (unproductive puzzle).
function probeRound(grid, W, H, rows, cols, ctx, rowBuf, colBuf) {
  let forced = 0;
  let sinceForce = 0;
  for (let idx = 0; idx < W * H; idx++) {
    if (ctx.probes >= ctx.probeLimit) break;
    if (grid[idx] !== -1) continue;
    if (sinceForce >= 1000 && forced === 0) break; // unproductive round
    const r = Math.floor(idx / W), c = idx % W;
    let contra1 = false, contra0 = false;
    // Try filled first.
    ctx.probes++;
    {
      const copy = Int8Array.from(grid);
      copy[idx] = 1;
      const dR = new Uint8Array(H), dC = new Uint8Array(W);
      dR[r] = 1; dC[c] = 1;
      if (propagate(copy, W, H, rows, cols, dR, dC, rowBuf, colBuf) === 'contradiction') contra1 = true;
    }
    if (contra1) {
      grid[idx] = 0; forced++; sinceForce = 0;
      continue;
    }
    ctx.probes++;
    {
      const copy = Int8Array.from(grid);
      copy[idx] = 0;
      const dR = new Uint8Array(H), dC = new Uint8Array(W);
      dR[r] = 1; dC[c] = 1;
      if (propagate(copy, W, H, rows, cols, dR, dC, rowBuf, colBuf) === 'contradiction') contra0 = true;
    }
    if (contra0) { grid[idx] = 1; forced++; sinceForce = 0; }
    else sinceForce += 2;
  }
  return forced;
}

function probeToFixpoint(grid, W, H, rows, cols, ctx, rowBuf, colBuf, maxRounds) {
  let totalForced = 0;
  for (let round = 0; round < maxRounds; round++) {
    const forced = probeRound(grid, W, H, rows, cols, ctx, rowBuf, colBuf);
    totalForced += forced;
    if (forced === 0) break;
    // Propagate the forced cells globally.
    const st = propagate(grid, W, H, rows, cols, new Uint8Array(H).fill(1), new Uint8Array(W).fill(1), rowBuf, colBuf);
    if (st === 'contradiction') return { forced: totalForced, contradiction: true };
    if (isSolved(grid)) break;
    if (ctx.probes >= ctx.probeLimit) break;
  }
  return { forced: totalForced, contradiction: false };
}

// ---- exact search ----
function exactSearch(grid, W, H, rows, cols, ctx, rowBuf, colBuf) {
  const dirtyR = new Uint8Array(H).fill(1);
  const dirtyC = new Uint8Array(W).fill(1);
  return searchRec(grid, W, H, rows, cols, ctx, rowBuf, colBuf, dirtyR, dirtyC);
}

function searchRec(grid, W, H, rows, cols, ctx, rowBuf, colBuf, dirtyR, dirtyC) {
  const st = propagate(grid, W, H, rows, cols, dirtyR, dirtyC, rowBuf, colBuf);
  if (st === 'contradiction') return false;
  if (isSolved(grid)) return true;
  if (++ctx.nodes > ctx.nodeLimit || lineSolves > ctx.lineSolveLimit) return false;
  // Choose the line with fewest unknown cells.
  let bestKind = -1, bestIdx = -1, bestUnknown = Infinity;
  for (let r = 0; r < H; r++) {
    let u = 0;
    for (let c = 0; c < W; c++) if (grid[r * W + c] === -1) u++;
    if (u > 0 && u < bestUnknown) { bestUnknown = u; bestKind = 0; bestIdx = r; }
  }
  for (let c = 0; c < W; c++) {
    let u = 0;
    for (let r = 0; r < H; r++) if (grid[r * W + c] === -1) u++;
    if (u > 0 && u < bestUnknown) { bestUnknown = u; bestKind = 1; bestIdx = c; }
  }
  if (bestUnknown <= 12) {
    // Branch over the line's consistent placements.
    const clues = bestKind === 0 ? rows[bestIdx] : cols[bestIdx];
    const line = bestKind === 0 ? new Int8Array(W) : new Int8Array(H);
    if (bestKind === 0) { for (let c = 0; c < W; c++) line[c] = grid[bestIdx * W + c]; }
    else { for (let r = 0; r < H; r++) line[r] = grid[r * W + bestIdx]; }
    const placements = enumPlacements(line, clues, 64);
    if (placements.length === 0) return false;
    for (const p of placements) {
      const copy = Int8Array.from(grid);
      const dR = new Uint8Array(H);
      const dC = new Uint8Array(W);
      if (bestKind === 0) {
        for (let c = 0; c < W; c++) if (copy[bestIdx * W + c] !== p[c]) { copy[bestIdx * W + c] = p[c]; dC[c] = 1; }
      } else {
        for (let r = 0; r < H; r++) if (copy[r * W + bestIdx] !== p[r]) { copy[r * W + bestIdx] = p[r]; dR[r] = 1; }
      }
      if (searchRec(copy, W, H, rows, cols, ctx, rowBuf, colBuf, dR, dC)) {
        grid.set(copy);
        return true;
      }
      if (ctx.nodes > ctx.nodeLimit || lineSolves > ctx.lineSolveLimit) return false;
    }
    return false;
  }
  // Fallback: most-constrained unknown cell (max known neighbours), try filled then empty.
  let bestCell = -1, bestScore = -1;
  for (let r = 0; r < H; r++) {
    for (let c = 0; c < W; c++) {
      if (grid[r * W + c] !== -1) continue;
      let known = 0;
      for (let cc = 0; cc < W; cc++) if (grid[r * W + cc] !== -1) known++;
      for (let rr = 0; rr < H; rr++) if (grid[rr * W + c] !== -1) known++;
      if (known > bestScore) { bestScore = known; bestCell = r * W + c; }
    }
  }
  for (const val of [1, 0]) {
    const copy = Int8Array.from(grid);
    copy[bestCell] = val;
    const dR = new Uint8Array(H);
    const dC = new Uint8Array(W);
    dR[Math.floor(bestCell / W)] = 1;
    dC[bestCell % W] = 1;
    if (searchRec(copy, W, H, rows, cols, ctx, rowBuf, colBuf, dR, dC)) {
      grid.set(copy);
      return true;
    }
    if (ctx.nodes > ctx.nodeLimit || lineSolves > ctx.lineSolveLimit) return false;
  }
  return false;
}

// ---- simulated annealing fallback (row-valid representation) ----
function blocksOfCells(cells) {
  const out = [];
  let run = 0;
  for (const v of cells) { if (v === 1) run++; else if (run > 0) { out.push(run); run = 0; } }
  if (run > 0) out.push(run);
  return out;
}
function colCost(cells, target) {
  const b = blocksOfCells(cells);
  if (b.length === target.length) {
    let eq = true;
    for (let i = 0; i < b.length; i++) if (b[i] !== target[i]) { eq = false; break; }
    if (eq) return 0;
  }
  let c = 8 * Math.abs(b.length - target.length);
  const m = Math.min(b.length, target.length);
  for (let i = 0; i < m; i++) c += Math.abs(b[i] - target[i]);
  for (let i = m; i < b.length; i++) c += b[i];
  for (let i = m; i < target.length; i++) c += target[i];
  return c;
}

function anneal(puzzle, moveBudget, seed) {
  const { W, H, rows, cols } = puzzle;
  const rng = makeRng(seed);
  // Random valid placement for a row: distribute extra spaces among k+1 gaps.
  function randomRow(clue) {
    const k = clue.length;
    const filled = clue.reduce((a, b) => a + b, 0);
    const minLen = filled + (k > 0 ? k - 1 : 0);
    const extra = W - minLen;
    const row = new Int8Array(W);
    if (k === 0) return row;
    const cuts = [];
    for (let i = 0; i < k; i++) cuts.push(Math.floor(rng() * (extra + 1)));
    cuts.sort((a, b) => a - b);
    const gaps = [];
    let prev = 0;
    for (const cut of cuts) { gaps.push(cut - prev); prev = cut; }
    gaps.push(extra - prev);
    let pos = gaps[0];
    for (let b = 0; b < k; b++) {
      for (let t = 0; t < clue[b]; t++) row[pos++] = 1;
      pos += 1 + gaps[b + 1]; // separator + extra gap
    }
    return row;
  }
  function rowToStarts(row, clue) {
    const starts = [];
    let c = 0;
    for (let b = 0; b < clue.length; b++) {
      while (c < W && row[c] !== 1) c++;
      starts.push(c);
      c += clue[b];
    }
    return starts;
  }
  const grid = new Int8Array(W * H);
  const starts = [];
  for (let r = 0; r < H; r++) {
    const row = randomRow(rows[r]);
    for (let c = 0; c < W; c++) grid[r * W + c] = row[c];
    starts.push(rowToStarts(row, rows[r]));
  }
  const colCells = new Int8Array(H);
  function columnCost(c) {
    for (let r = 0; r < H; r++) colCells[r] = grid[r * W + c];
    return colCost(colCells, cols[c]);
  }
  const colCosts = new Int32Array(W);
  let energy = 0;
  for (let c = 0; c < W; c++) { colCosts[c] = columnCost(c); energy += colCosts[c]; }
  let bestEnergy = energy;
  const bestGrid = Int8Array.from(grid);
  const T0 = 2.5, Tend = 0.02;
  for (let t = 0; t < moveBudget; t++) {
    if (bestEnergy === 0) break;
    if (process.env.MAKEFUN_DEBUG && t % 100000 === 0) console.error(`  anneal t=${t} energy=${energy} best=${bestEnergy} T=${T0 * Math.pow(Tend / T0, t / moveBudget)}`);
    const T = T0 * Math.pow(Tend / T0, t / moveBudget);
    const r = Math.floor(rng() * H);
    const clue = rows[r];
    if (clue.length === 0) continue;
    const b = Math.floor(rng() * clue.length);
    const dir = rng() < 0.5 ? -1 : 1;
    const s = starts[r][b];
    const len = clue[b];
    if (dir === 1) {
      if (s + len >= W) continue;
      if (grid[r * W + s + len] !== 0) continue;
    } else {
      if (s <= 0) continue;
      if (grid[r * W + s - 1] !== 0) continue;
    }
    const cA = dir === 1 ? s : s + len - 1;
    const cB = dir === 1 ? s + len : s - 1;
    const costBefore = colCosts[cA] + colCosts[cB];
    grid[r * W + cA] = 0;
    grid[r * W + cB] = 1;
    const costAfter = columnCost(cA) + columnCost(cB);
    const delta = costAfter - costBefore;
    if (delta <= 0 || rng() < Math.exp(-delta / T)) {
      starts[r][b] = s + dir;
      colCosts[cA] = columnCost(cA);
      colCosts[cB] = columnCost(cB);
      energy += delta;
      if (energy < bestEnergy) { bestEnergy = energy; bestGrid.set(grid); }
    } else {
      grid[r * W + cA] = 1;
      grid[r * W + cB] = 0;
    }
  }
  return { grid: bestGrid, energy: bestEnergy, ok: bestEnergy === 0 };
}

// ---- per-puzzle driver ----
function solveOne(puzzle, seedBase) {
  const { W, H } = puzzle;
  const size = W * H;
  const rowBuf = new Int8Array(Math.max(W, H));
  const colBuf = new Int8Array(Math.max(W, H));
  const grid = new Int8Array(W * H).fill(-1);
  lineSolves = 0;
  const ctx = {
    nodes: 0,
    probes: 0,
    nodeLimit: size <= 900 ? 30000 : size <= 2500 ? 12000 : 1500,
    lineSolveLimit: size <= 900 ? 300000 : size <= 2500 ? 120000 : 30000,
    probeLimit: size <= 900 ? 0 : size <= 2500 ? 20000 : 6000,
  };
  // Probing first (medium/large only; small puzzles solve exactly without it).
  let probed = 0;
  if (ctx.probeLimit > 0) {
    const pr = probeToFixpoint(grid, W, H, puzzle.rows, puzzle.cols, ctx, rowBuf, colBuf, size <= 2500 ? 6 : 2);
    probed = pr.forced;
    if (pr.contradiction) {
      const fallback = new Int8Array(W * H);
      return { grid: fallback, method: 'contradiction-fallback', probed, nodes: 0, lineSolves };
    }
    if (isSolved(grid)) return { grid: Int8Array.from(grid), method: 'probe', probed, nodes: 0, lineSolves };
    // Probing consumed part of the shared line-solve counter; give the exact
    // phase its own fresh budget on top of what probing used.
    ctx.lineSolveLimit = lineSolves + (size <= 900 ? 300000 : size <= 2500 ? 120000 : 30000);
  }
  const exactOk = exactSearch(grid, W, H, puzzle.rows, puzzle.cols, ctx, rowBuf, colBuf);
  if (exactOk) return { grid: Int8Array.from(grid), method: 'exact', probed, nodes: ctx.nodes, lineSolves };
  // Fallback: simulated annealing, one deterministic restart, modest budget.
  // It has not solved a medium/large practice puzzle yet, so the budget is
  // kept small: its only value is a small chance on a fresh scored set.
  const moveBudget = size <= 900 ? 0 : size <= 2500 ? 200000 : 100000;
  let best = null;
  if (moveBudget > 0) {
    best = anneal(puzzle, moveBudget, seedBase >>> 0);
    if (best.ok) return { grid: best.grid, method: 'anneal', probed, energy: best.energy, nodes: ctx.nodes, lineSolves };
  }
  if (best) return { grid: best.grid, method: 'anneal-best-effort', probed, energy: best.energy, nodes: ctx.nodes, lineSolves };
  const fallback = Int8Array.from(grid);
  for (let i = 0; i < fallback.length; i++) if (fallback[i] === -1) fallback[i] = 0;
  return { grid: fallback, method: 'exact-best-effort', probed, nodes: ctx.nodes, lineSolves };
}

function render(grid, W, H) {
  const out = [];
  for (let r = 0; r < H; r++) {
    let s = '';
    for (let c = 0; c < W; c++) s += grid[r * W + c] === 1 ? '#' : '.';
    out.push(s);
  }
  return out.join('\n') + '\n';
}

function main() {
  const ids = fs.readdirSync(INPUT_DIR).sort().filter((d) => {
    try { return fs.statSync(path.join(INPUT_DIR, d)).isDirectory() && fs.existsSync(path.join(INPUT_DIR, d, 'puzzle.txt')); } catch { return false; }
  });
  for (const id of ids) {
    const puzzle = parsePuzzle(fs.readFileSync(path.join(INPUT_DIR, id, 'puzzle.txt'), 'utf8'));
    const seed = fnv(id + '|' + puzzle.rows.flat().join(',') + '|' + puzzle.cols.flat().join(','));
    const res = solveOne(puzzle, seed);
    if (process.env.MAKEFUN_DEBUG) console.error(id, puzzle.W + 'x' + puzzle.H, res.method, 'energy=' + (res.energy ?? '-'), 'probed=' + (res.probed ?? 0), 'nodes=' + res.nodes, 'lineSolves=' + res.lineSolves);
    const outDir = path.join(OUTPUT_DIR, id);
    fs.mkdirSync(outDir, { recursive: true });
    fs.writeFileSync(path.join(outDir, 'solution.txt'), render(res.grid, puzzle.W, puzzle.H));
  }
}

main();
