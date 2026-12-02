// Nonogram solver prototype: line propagation (forward/backward DP), placement
// branching, and depth-first search. Written from scratch for the make.fun
// nonogram-solver-01 bounty. Deterministic: no clock, no randomness; the search
// is budgeted by work (line solves and placement enumerations), never by time,
// so two runs write the same bytes.
//
// Usage (same convention as the kit's starter):
//   MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
// Defaults: /input and /output.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

/** Parse puzzle.txt: "<width> <height>", then row clues, then column clues; "0" is []. */
function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

/** Reusable scratch buffers for solveLine, keyed by "length:blocks". */
const scratchCache = new Map();
function scratchFor(L, k) {
  const key = L + ':' + k;
  let s = scratchCache.get(key);
  if (!s) {
    s = {
      emptyBefore: new Int32Array(L + 1),
      filledBefore: new Int32Array(L + 1),
      fwd: new Uint8Array((k + 1) * (L + 1)),
      bwd: new Uint8Array((k + 1) * (L + 2)),
      canEmpty: new Uint8Array(L),
      fillMark: new Int32Array(L + 1),
    };
    scratchCache.set(key, s);
  }
  return s;
}

/**
 * Solve one line exactly: `line` (UNKNOWN/FILLED/EMPTY) against `clue`.
 * Writes into `out` the cells every consistent placement agrees on and returns
 * true; returns false when no placement fits (contradiction).
 * Forward/backward DP over the blocks: fwd[j][i] = blocks 0..j-1 fit in [0,i);
 * bwd[j][i] = blocks j..k-1 fit in [i,L).
 */
function solveLine(line, clue, out) {
  const L = line.length;
  const k = clue.length;
  const s = scratchFor(L, k);
  const { emptyBefore, filledBefore, fwd, bwd, canEmpty, fillMark } = s;
  // The scratch is reused across calls: zero every cell the DP reads but does
  // not write below (fwd[j][0], bwd[j][L], and the [0] prefix sums).
  fwd.fill(0);
  bwd.fill(0);
  emptyBefore[0] = 0;
  filledBefore[0] = 0;
  for (let i = 0; i < L; i++) {
    emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
    filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => emptyBefore[b] - emptyBefore[a] === 0;
  const noFilled = (a, b) => filledBefore[b] - filledBefore[a] === 0;

  const W1 = L + 1;
  for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 1; i <= L; i++) {
      let ok = fwd[base + i - 1] === 1 && line[i - 1] !== FILLED;
      const st = i - len;
      if (!ok && st >= 0 && noEmpty(st, i)) {
        if (j === 1) ok = fwd[st] === 1;
        else ok = st >= 1 && line[st - 1] !== FILLED && fwd[prev + st - 1] === 1;
      }
      fwd[base + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W1 + L] !== 1) return false;

  const W2 = L + 2;
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W2;
    const next = (j + 1) * W2;
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== FILLED && bwd[base + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= L && noEmpty(i, e)) {
        if (j === k - 1) ok = bwd[k * W2 + e] === 1;
        else ok = e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
      }
      bwd[base + i] = ok ? 1 : 0;
    }
  }

  canEmpty.fill(0);
  for (let c = 0; c < L; c++) {
    if (line[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) {
        canEmpty[c] = 1;
        break;
      }
    }
  }
  fillMark.fill(0);
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let st = 0; st + len <= L; st++) {
      if (!noEmpty(st, st + len)) continue;
      const left =
        j === 0 ? fwd[st] === 1 : st >= 1 && line[st - 1] !== FILLED && fwd[j * W1 + st - 1] === 1;
      if (!left) continue;
      const e = st + len;
      const right =
        j === k - 1
          ? bwd[k * W2 + e] === 1
          : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      fillMark[st]++;
      fillMark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fillMark[c];
    const f = run > 0;
    const e = canEmpty[c] === 1;
    if (!f && !e) return false;
    out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
  }
  return true;
}

/** Line solving to a fixed point on `grid` (changed in place). Returns 'solved' | 'stuck' | 'contradiction'. */
const propBuf = { rowBuf: null, rowOut: null, colBuf: null, colOut: null, W: 0, H: 0 };
function propagate(puzzle, grid, budget, rowDirtyIn, colDirtyIn) {
  const { width: W, height: H, rows, cols } = puzzle;
  const rowDirty = rowDirtyIn ?? new Uint8Array(H).fill(1);
  const colDirty = colDirtyIn ?? new Uint8Array(W).fill(1);
  if (propBuf.W !== W || propBuf.H !== H) {
    propBuf.rowBuf = new Int8Array(W);
    propBuf.rowOut = new Int8Array(W);
    propBuf.colBuf = new Int8Array(H);
    propBuf.colOut = new Int8Array(H);
    propBuf.W = W;
    propBuf.H = H;
  }
  const { rowBuf, rowOut, colBuf, colOut } = propBuf;
  const changed = [];
  let work = 0;
  for (let more = true; more; ) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        rowBuf[x] = grid[y * W + x];
        if (rowBuf[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++work > budget.left) return { status: 'stuck', work, changed };
      if (!solveLine(rowBuf, rows[y], rowOut)) return { status: 'contradiction', work, changed };
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          grid[y * W + x] = rowOut[x];
          changed.push(y * W + x);
          colDirty[x] = 1;
          more = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        colBuf[y] = grid[y * W + x];
        if (colBuf[y] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++work > budget.left) return { status: 'stuck', work, changed };
      if (!solveLine(colBuf, cols[x], colOut)) return { status: 'contradiction', work, changed };
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) {
          grid[y * W + x] = colOut[y];
          changed.push(y * W + x);
          rowDirty[y] = 1;
          more = true;
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++)
    if (grid[i] === UNKNOWN) return { status: 'stuck', work, changed };
  return { status: verify(puzzle, grid) ? 'solved' : 'contradiction', work, changed };
}

/** Whether a complete grid satisfies every clue. */
function verify(puzzle, grid) {
  const { width: W, height: H, rows, cols } = puzzle;
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  const lineClue = (cells) => {
    const out = [];
    let run = 0;
    for (const c of cells) {
      if (c === FILLED) run++;
      else if (run > 0) {
        out.push(run);
        run = 0;
      }
    }
    if (run > 0) out.push(run);
    return out;
  };
  for (let y = 0; y < H; y++)
    if (!same(lineClue(grid.subarray(y * W, (y + 1) * W)), rows[y])) return false;
  for (let x = 0; x < W; x++)
    if (!same(lineClue(Array.from({ length: H }, (_, y) => grid[y * W + x])), cols[x]))
      return false;
  return true;
}

/** Line solving with one cell set, on a copy: only its row and column are re-solved. */
function trial(puzzle, grid, cell, value, budget) {
  const g = grid.slice();
  g[cell] = value;
  const { width: W, height: H } = puzzle;
  const dr = new Uint8Array(H);
  const dc = new Uint8Array(W);
  dr[(cell / W) | 0] = 1;
  dc[cell % W] = 1;
  const r = propagate(puzzle, g, budget, dr, dc);
  return { grid: g, status: r.status, work: r.work, changed: r.changed };
}

/**
 * Probing on `grid` (changed in place): line solving, then each unknown cell
 * tried filled and empty; a value that contradicts is ruled out, the cells
 * both trials agree on are set, until a full pass moves nothing.
 */
function probe(puzzle, grid, budget, rowDirtyIn, colDirtyIn) {
  let work = 0;
  let r = propagate(puzzle, grid, budget, rowDirtyIn, colDirtyIn);
  work += r.work;
  budget.left -= r.work;
  if (r.status !== 'stuck' || budget.left <= 0) return { status: r.status, work };
  for (let moved = true; moved; ) {
    moved = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      if (budget.left <= 0) return { status: 'stuck', work };
      const a = trial(puzzle, grid, cell, FILLED, budget);
      work += a.work;
      budget.left -= a.work;
      if (a.status === 'solved') {
        grid.set(a.grid);
        return { status: 'solved', work };
      }
      if (budget.left <= 0) return { status: 'stuck', work };
      const b = trial(puzzle, grid, cell, EMPTY, budget);
      work += b.work;
      budget.left -= b.work;
      if (budget.left <= 0) return { status: 'stuck', work };
      if (b.status === 'solved' && a.status === 'contradiction') {
        grid.set(b.grid);
        return { status: 'solved', work };
      }
      if (a.status === 'contradiction' && b.status === 'contradiction')
        return { status: 'contradiction', work };
      let changed = false;
      if (a.status === 'contradiction') {
        grid.set(b.grid);
        changed = true;
      } else if (b.status === 'contradiction') {
        grid.set(a.grid);
        changed = true;
      } else {
        // Agreed cells are exactly the cells both trials settled the same way:
        // scan the smaller changed list instead of the whole grid.
        const small = a.changed.length <= b.changed.length ? a : b;
        const other = small === a ? b : a;
        for (const i of small.changed) {
          if (
            grid[i] === UNKNOWN &&
            a.grid[i] !== UNKNOWN &&
            a.grid[i] === b.grid[i]
          ) {
            grid[i] = a.grid[i];
            changed = true;
          }
        }
        void other;
        if (changed) {
          const rr = propagate(puzzle, grid, budget);
          work += rr.work;
          budget.left -= rr.work;
          if (rr.status !== 'stuck') return { status: rr.status, work };
          if (budget.left <= 0) return { status: 'stuck', work };
        }
      }
      if (changed) moved = true;
    }
  }
  return { status: 'stuck', work };
}

/** The unknown cell to branch on: first unknown cell of the line with fewest unknowns. */
function branchCell(puzzle, grid) {
  const { width: W, height: H } = puzzle;
  let best = -1;
  let bestCount = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0;
    let first = -1;
    for (let x = 0; x < W; x++)
      if (grid[y * W + x] === UNKNOWN) {
        n++;
        if (first < 0) first = y * W + x;
      }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
    }
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    let first = -1;
    for (let y = 0; y < H; y++)
      if (grid[y * W + x] === UNKNOWN) {
        n++;
        if (first < 0) first = y * W + x;
      }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
    }
  }
  return best;
}

/** Depth-first search: probing at every node, then branch on the most constrained cell. */
function search(puzzle, budget) {
  const { width: W, height: H } = puzzle;
  const visit = (grid, rowDirtyIn, colDirtyIn) => {
    if (budget.left <= 0) return null;
    const { status } = probe(puzzle, grid, budget, rowDirtyIn, colDirtyIn);
    if (budget.left <= 0) return null;
    if (status === 'contradiction') return null;
    if (status === 'solved') return grid;
    const cell = branchCell(puzzle, grid);
    if (cell < 0) return null;
    for (const v of [FILLED, EMPTY]) {
      const g = grid.slice();
      g[cell] = v;
      const dr = new Uint8Array(H);
      const dc = new Uint8Array(W);
      dr[(cell / W) | 0] = 1;
      dc[cell % W] = 1;
      const found = visit(g, dr, dc);
      if (found) return found;
      if (budget.left <= 0) return null;
    }
    return null;
  };
  return visit(new Int8Array(puzzle.width * puzzle.height), null, null);
}

function gridText(puzzle, grid) {
  const out = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++)
      row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const DEBUG = process.env.MAKEFUN_DEBUG === '1';
for (const id of readdirSync(I).sort()) {
  const puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  // Work budget per puzzle scales with size; deterministic, never the clock.
  const cells = puzzle.width * puzzle.height;
  // Generous budget for the small/medium puzzles (the 44x43 one needs ~76k);
  // the 60-70 puzzles are not solvable in any reasonable budget, so fail fast
  // and keep the whole run well inside the 60 s wall.
  const budget = { left: cells <= 2500 ? 110000 : 60000 + 5 * cells };
  const t0 = DEBUG ? Date.now() : 0;
  const spent0 = budget.left;
  const solved = search(puzzle, budget);
  if (DEBUG)
    console.error(
      `${id} ${puzzle.width}x${puzzle.height} solved=${!!solved} work=${spent0 - budget.left} ms=${Date.now() - t0}`,
    );
  const grid = solved ?? new Int8Array(puzzle.width * puzzle.height);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, grid));
}
