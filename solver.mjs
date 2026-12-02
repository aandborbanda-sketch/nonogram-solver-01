// Nonogram solver: exact line solving (forward/backward DP) to a fixed point,
// probing, then depth-first search branching on whole lines (the line with the
// fewest valid placements). Deterministic: fixed iteration order, work counted
// in line solves, never the wall clock. One run answers a whole set.
//
// Usage: node main.ts  (reads /input/<id>/puzzle.txt, writes /output/<id>/solution.txt)
//   MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR override the directories (local runs).
//   MAKEFUN_DEBUG=1 prints per-puzzle time and work to stderr.
const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Total line-solve budget for the whole set, and a cap per puzzle, so one
// hard puzzle cannot eat the whole run. Counted work only, so two runs always
// agree. Calibrated so the whole set finishes in ~15 s on this machine.
const WORK_BUDGET = 400000;
const PER_PUZZLE_CAP = 200000;
let work = 0;
let curBudget = WORK_BUDGET;


// ---------------------------------------------------------------- puzzle I/O

function readPuzzle(text) {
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

function gridText(puzzle, grid) {
  const { width, height } = puzzle;
  const out = [];
  for (let y = 0; y < height; y++) {
    let row = '';
    for (let x = 0; x < width; x++) row += grid[y * width + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

// ---------------------------------------------------------------- line solver
// solveLine(line, clue, out): every placement of the blocks consistent with
// the known cells is weighed; `out` gets the cells they all agree on.
// Returns false when no placement fits (a contradiction).
//
// Scratch buffers are reused across calls (solveLine is never re-entrant).

const MAXL = 128;
const MAXK = 64;
const prefBuf = new Uint8Array((MAXK + 1) * (MAXL + 1));
const suffBuf = new Uint8Array((MAXK + 1) * (MAXL + 1));
const emptyPrefBuf = new Int32Array(MAXL + 1);

function solveLine(line, clue, out) {
  const L = line.length;
  const k = clue.length;
  const W = L + 1;
  const pref = prefBuf;
  const suff = suffBuf;
  const emptyPref = emptyPrefBuf;
  emptyPref[0] = 0;
  for (let i = 0; i < L; i++) emptyPref[i + 1] = emptyPref[i] + (line[i] === EMPTY ? 1 : 0);
  const noEmpty = (a, b) => emptyPref[b] - emptyPref[a] === 0;

  // pref[j*W + i]: blocks 0..j-1 fit in cells [0, i).
  // Boundary: no block fits in zero cells.
  for (let j = 1; j <= k; j++) pref[j * W] = 0;
  let filled = 0;
  for (let i = 0; i <= L; i++) {
    if (i > 0 && line[i - 1] === FILLED) filled++;
    pref[i] = filled === 0 ? 1 : 0;
  }
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W;
    const prev = (j - 1) * W;
    for (let i = 1; i <= L; i++) {
      let ok = 0;
      if (line[i - 1] !== FILLED && pref[base + i - 1]) ok = 1;
      if (!ok) {
        const s = i - len;
        if (s >= 0 && noEmpty(s, i)) {
          if (j === 1) ok = pref[s] ? 1 : 0;
          else if (s >= 1 && line[s - 1] !== FILLED && pref[prev + s - 1]) ok = 1;
        }
      }
      pref[base + i] = ok;
    }
  }
  if (!pref[k * W + L]) return false;

  // suff[j*W + i]: blocks j..k-1 fit in cells [i, L).
  // Boundary: no block fits in zero cells.
  for (let j = 0; j < k; j++) suff[j * W + L] = 0;
  filled = 0;
  for (let i = L; i >= 0; i--) {
    if (i < L && line[i] === FILLED) filled++;
    suff[k * W + i] = filled === 0 ? 1 : 0;
  }
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W;
    const next = (j + 1) * W;
    for (let i = L - 1; i >= 0; i--) {
      let ok = 0;
      if (line[i] !== FILLED && suff[base + i + 1]) ok = 1;
      if (!ok) {
        const e = i + len;
        if (e <= L && noEmpty(i, e)) {
          if (j === k - 1) ok = suff[k * W + e] ? 1 : 0;
          else if (e < L && line[e] !== FILLED && suff[next + e + 1]) ok = 1;
        }
      }
      suff[base + i] = ok;
    }
  }

  // For each cell, can it be empty / filled in some fitting placement?
  for (let c = 0; c < L; c++) {
    if (line[c] === FILLED) { out[c] = FILLED; continue; }
    if (line[c] === EMPTY) { out[c] = EMPTY; continue; }
    let canEmpty = 0;
    for (let j = 0; j <= k; j++) {
      if (pref[j * W + c] && suff[j * W + c + 1]) { canEmpty = 1; break; }
    }
    let canFill = 0;
    for (let j = 0; j < k && !canFill; j++) {
      const len = clue[j];
      const lo = Math.max(0, c - len + 1);
      const hi = Math.min(c, L - len);
      for (let s = lo; s <= hi; s++) {
        if (!noEmpty(s, s + len)) continue;
        const e = s + len;
        let left;
        if (j === 0) left = pref[s] === 1;
        else left = s >= 1 && line[s - 1] !== FILLED && pref[j * W + s - 1] === 1;
        if (!left) continue;
        let right;
        if (j === k - 1) right = suff[k * W + e] === 1;
        else right = e < L && line[e] !== FILLED && suff[(j + 1) * W + e + 1] === 1;
        if (right) { canFill = 1; break; }
      }
    }
    if (!canEmpty && !canFill) return false;
    out[c] = canFill && !canEmpty ? FILLED : !canFill && canEmpty ? EMPTY : UNKNOWN;
  }
  return true;
}

// ------------------------------------------------------- propagation to fixed point
// lineSolve(puzzle, grid, dirtyRows, dirtyCols): runs solveLine on dirty lines
// until nothing moves. Returns 'solved' | 'stuck' | 'contradiction' | 'budget'.

const lsRowBuf = new Int8Array(MAXL);
const lsRowOut = new Int8Array(MAXL);
const lsColBuf = new Int8Array(MAXL);
const lsColOut = new Int8Array(MAXL);

function lineSolve(puzzle, grid, dirtyRows, dirtyCols) {
  const { width: W, height: H, rows, cols } = puzzle;
  const rowBuf = lsRowBuf;
  const rowOut = lsRowOut;
  const colBuf = lsColBuf;
  const colOut = lsColOut;
  for (let more = true; more;) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!dirtyRows[y]) continue;
      dirtyRows[y] = 0;
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        rowBuf[x] = grid[y * W + x];
        if (rowBuf[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++work > curBudget) return 'budget';
      if (!solveLine(rowBuf.subarray(0, W), rows[y], rowOut.subarray(0, W))) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          grid[y * W + x] = rowOut[x];
          dirtyCols[x] = 1;
          more = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!dirtyCols[x]) continue;
      dirtyCols[x] = 0;
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        colBuf[y] = grid[y * W + x];
        if (colBuf[y] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++work > curBudget) return 'budget';
      if (!solveLine(colBuf.subarray(0, H), cols[x], colOut.subarray(0, H))) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) {
          grid[y * W + x] = colOut[y];
          dirtyRows[y] = 1;
          more = true;
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return verify(puzzle, grid) ? 'solved' : 'contradiction';
}

function verify(puzzle, grid) {
  const { width: W, height: H, rows, cols } = puzzle;
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) {
    if (!same(clueOf(grid, y * W, 1, W), rows[y])) return false;
  }
  for (let x = 0; x < W; x++) {
    if (!same(clueOf(grid, x, W, H), cols[x])) return false;
  }
  return true;
}

// Clues of a strided line: cells start, start+step, ... (n cells).
function clueOf(grid, start, step, n) {
  const out = [];
  let run = 0;
  for (let i = 0; i < n; i++) {
    if (grid[start + i * step] === FILLED) run++;
    else if (run > 0) { out.push(run); run = 0; }
  }
  if (run > 0) out.push(run);
  return out;
}

function allDirty(puzzle) {
  return [new Uint8Array(puzzle.height).fill(1), new Uint8Array(puzzle.width).fill(1)];
}

function singleDirty(puzzle, cell) {
  const dr = new Uint8Array(puzzle.height);
  const dc = new Uint8Array(puzzle.width);
  dr[(cell / puzzle.width) | 0] = 1;
  dc[cell % puzzle.width] = 1;
  return [dr, dc];
}

// ------------------------------------------------------------ placement counting
// countPlacements(line, clue, cap): number of block placements consistent with
// the known cells, capped at cap+1. DP over (block, position).

const cntBuf = new Int32Array((MAXK + 1) * (MAXL + 1));

// Per-puzzle scratch: trial grids and dirty flags, reused across all trials
// of one puzzle (no per-trial allocation). Set by initScratch(puzzle).
let scratchA = null;
let scratchB = null;
let scratchDr = null;
let scratchDc = null;
function initScratch(puzzle) {
  scratchA = new Int8Array(puzzle.width * puzzle.height);
  scratchB = new Int8Array(puzzle.width * puzzle.height);
  scratchDr = new Uint8Array(puzzle.height);
  scratchDc = new Uint8Array(puzzle.width);
}
function markAllDirty(puzzle) {
  scratchDr.fill(1);
  scratchDc.fill(1);
}
function markSingleDirty(puzzle, cell) {
  scratchDr.fill(0);
  scratchDc.fill(0);
  scratchDr[(cell / puzzle.width) | 0] = 1;
  scratchDc[cell % puzzle.width] = 1;
}

function countPlacements(line, clue, cap) {
  const L = line.length;
  const k = clue.length;
  const W = L + 1;
  const cnt = cntBuf;
  const filledPref = emptyPrefBuf; // reuse: filled cells in [0, i)
  filledPref[0] = 0;
  for (let i = 0; i < L; i++) filledPref[i + 1] = filledPref[i] + (line[i] === FILLED ? 1 : 0);
  const noFilled = (a, b) => filledPref[b] - filledPref[a] === 0;
  const noEmpty = (a, b) => {
    for (let c = a; c < b; c++) if (line[c] === EMPTY) return false;
    return true;
  };
  for (let i = 0; i <= L; i++) cnt[k * W + i] = noFilled(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W;
    const next = (j + 1) * W;
    for (let i = L; i >= 0; i--) {
      let n = 0;
      if (i < L && line[i] !== FILLED) n += cnt[base + i + 1];
      const e = i + len;
      if (e <= L && noEmpty(i, e)) {
        if (j === k - 1) n += cnt[k * W + e];
        else if (e < L && line[e] !== FILLED) n += cnt[next + e + 1];
      }
      cnt[base + i] = n > cap ? cap + 1 : n;
    }
  }
  return cnt[0];
}

// countPlacementsFloat(line, clue): number of block placements consistent
// with the known cells, as a double (no cap; counts here are far below 1e308).
// Used to rank lines/cells by how constrained they are, even when the counts
// are astronomically large.
const cntFBuf = new Float64Array((MAXK + 1) * (MAXL + 1));
function countPlacementsFloat(line, clue) {
  const L = line.length;
  const k = clue.length;
  const W = L + 1;
  const cnt = cntFBuf;
  const filledPref = emptyPrefBuf;
  filledPref[0] = 0;
  for (let i = 0; i < L; i++) filledPref[i + 1] = filledPref[i] + (line[i] === FILLED ? 1 : 0);
  const noFilled = (a, b) => filledPref[b] - filledPref[a] === 0;
  const noEmpty = (a, b) => {
    for (let c = a; c < b; c++) if (line[c] === EMPTY) return false;
    return true;
  };
  for (let i = 0; i <= L; i++) cnt[k * W + i] = noFilled(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W;
    const next = (j + 1) * W;
    for (let i = L; i >= 0; i--) {
      let n = 0;
      if (i < L && line[i] !== FILLED) n += cnt[base + i + 1];
      const e = i + len;
      if (e <= L && noEmpty(i, e)) {
        if (j === k - 1) n += cnt[k * W + e];
        else if (e < L && line[e] !== FILLED) n += cnt[next + e + 1];
      }
      cnt[base + i] = n;
    }
  }
  return cnt[0];
}

// enumPlacements(line, clue, cap): up to cap placements consistent with the
// known cells, each an Int8Array of FILLED/EMPTY. Recursive block placement.

function enumPlacements(line, clue, cap) {
  const L = line.length;
  const k = clue.length;
  const out = [];
  const cur = new Int8Array(L).fill(EMPTY);
  const rec = (j, pos) => {
    if (out.length >= cap) return;
    if (j === k) {
      for (let i = pos; i < L; i++) if (line[i] === FILLED) return;
      out.push(cur.slice());
      return;
    }
    const len = clue[j];
    for (let s = pos; s + len <= L; s++) {
      let blocked = false;
      for (let c = pos; c < s; c++) {
        if (line[c] === FILLED) { blocked = true; break; }
      }
      if (blocked) break;
      let ok = true;
      for (let c = s; c < s + len; c++) {
        if (line[c] === EMPTY) { ok = false; break; }
      }
      if (!ok) continue;
      if (j < k - 1) {
        const sep = s + len;
        if (sep >= L || line[sep] === FILLED) continue;
      }
      for (let c = s; c < s + len; c++) cur[c] = FILLED;
      rec(j + 1, s + len + 1);
      for (let c = s; c < s + len; c++) cur[c] = EMPTY;
      if (out.length >= cap) return;
    }
  };
  rec(0, 0);
  return out;
}

// ---------------------------------------------------------------- probing
// Try every unknown cell both ways on a copy; a value that contradicts is
// ruled out, cells both trials agree on are set. Repeats until a full pass
// moves nothing. Used only when no line has few placements.

function probe(puzzle, grid) {
  stats.probes++;
  markAllDirty(puzzle);
  let status = lineSolve(puzzle, grid, scratchDr, scratchDc);
  if (status !== 'stuck') return status;
  for (let moved = true; moved;) {
    moved = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      const ga = scratchA;
      const sa = trialInto(puzzle, grid, cell, FILLED, ga);
      if (sa.status === 'solved') { grid.set(ga); return 'solved'; }
      const gb = scratchB;
      const sb = trialInto(puzzle, grid, cell, EMPTY, gb);
      if (sb.status === 'solved' && sa.status === 'contradiction') { grid.set(gb); return 'solved'; }
      if (work > curBudget) return 'budget';
      if (sa.status === 'contradiction' && sb.status === 'contradiction') return 'contradiction';
      let changed = false;
      if (sa.status === 'contradiction') { grid.set(gb); changed = true; }
      else if (sb.status === 'contradiction') { grid.set(ga); changed = true; }
      else {
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && ga[i] !== UNKNOWN && ga[i] === gb[i]) {
            grid[i] = ga[i];
            changed = true;
          }
        }
        if (changed) {
          markAllDirty(puzzle);
          const st = lineSolve(puzzle, grid, scratchDr, scratchDc);
          if (st !== 'stuck') return st;
        }
      }
      if (changed) moved = true;
    }
  }
  return 'stuck';
}

// Capped probe: like probe, but cells are tried in order of increasing
// (row unknowns + column unknowns), and a pass aborts once maxTrials trials
// have run without any deduction. On loose puzzles the full probe is pure
// waste (thousands of trials, nothing found); the cap keeps its cost bounded
// while the most-constrained cells still get tried first.
function probeCapped(puzzle, grid, maxTrials) {
  stats.probes++;
  markAllDirty(puzzle);
  let status = lineSolve(puzzle, grid, scratchDr, scratchDc);
  if (status !== 'stuck') return status;
  const { width: W, height: H } = puzzle;
  const rowUnk = new Int32Array(H);
  const colUnk = new Int32Array(W);
  for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) { rowUnk[y]++; colUnk[x]++; }
  const cells = [];
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) cells.push(i);
  cells.sort((a, b) => (rowUnk[(a / W) | 0] + colUnk[a % W]) - (rowUnk[(b / W) | 0] + colUnk[b % W]));
  for (let pass = 0; pass < 3; pass++) {
    let moved = false;
    let trials = 0;
    for (const cell of cells) {
      if (grid[cell] !== UNKNOWN) continue;
      if (trials >= maxTrials && !moved) return 'stuck';
      const ga = scratchA;
      const sa = trialInto(puzzle, grid, cell, FILLED, ga);
      trials++;
      if (sa.status === 'solved') { grid.set(ga); return 'solved'; }
      const gb = scratchB;
      const sb = trialInto(puzzle, grid, cell, EMPTY, gb);
      trials++;
      if (sb.status === 'solved' && sa.status === 'contradiction') { grid.set(gb); return 'solved'; }
      if (work > curBudget) return 'budget';
      if (sa.status === 'contradiction' && sb.status === 'contradiction') return 'contradiction';
      let changed = false;
      if (sa.status === 'contradiction') { grid.set(gb); changed = true; }
      else if (sb.status === 'contradiction') { grid.set(ga); changed = true; }
      else {
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && ga[i] !== UNKNOWN && ga[i] === gb[i]) {
            grid[i] = ga[i];
            changed = true;
          }
        }
        if (changed) {
          markAllDirty(puzzle);
          const st = lineSolve(puzzle, grid, scratchDr, scratchDc);
          if (st !== 'stuck') return st;
        }
      }
      if (changed) moved = true;
    }
    if (!moved) break;
  }
  return 'stuck';
}

// Frontier probe: probe only the unknown cells in the most-constrained
// lines (fewest unknowns), up to maxCells cells, a few passes. Much cheaper
// than a full probe; keeps most of its pruning power where lines are tight.
function frontierProbe(puzzle, grid, maxCells, maxPasses) {
  const { width: W, height: H } = puzzle;
  const lines = [];
  for (let y = 0; y < H; y++) {
    let n = 0;
    for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) n++;
    if (n > 0) lines.push({ isRow: true, index: y, n });
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) n++;
    if (n > 0) lines.push({ isRow: false, index: x, n });
  }
  lines.sort((a, b) => a.n - b.n);
  const cells = [];
  for (const ln of lines) {
    if (cells.length >= maxCells) break;
    if (ln.isRow) {
      for (let x = 0; x < W && cells.length < maxCells; x++) {
        if (grid[ln.index * W + x] === UNKNOWN) cells.push(ln.index * W + x);
      }
    } else {
      for (let y = 0; y < H && cells.length < maxCells; y++) {
        if (grid[y * W + ln.index] === UNKNOWN) cells.push(y * W + ln.index);
      }
    }
  }
  for (let pass = 0; pass < maxPasses; pass++) {
    let moved = false;
    for (const cell of cells) {
      if (grid[cell] !== UNKNOWN) continue;
      const ga = scratchA;
      const a = trialInto(puzzle, grid, cell, FILLED, ga);
      if (a.status === 'solved') { grid.set(ga); return 'solved'; }
      const gb = scratchB;
      const b = trialInto(puzzle, grid, cell, EMPTY, gb);
      if (b.status === 'solved' && a.status === 'contradiction') { grid.set(gb); return 'solved'; }
      if (work > curBudget) return 'budget';
      if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
      let changed = false;
      if (a.status === 'contradiction') { grid.set(gb); changed = true; }
      else if (b.status === 'contradiction') { grid.set(ga); changed = true; }
      else {
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && ga[i] !== UNKNOWN && ga[i] === gb[i]) {
            grid[i] = ga[i];
            changed = true;
          }
        }
        if (changed) {
          markAllDirty(puzzle);
          const st = lineSolve(puzzle, grid, scratchDr, scratchDc);
          if (st !== 'stuck') return st;
        }
      }
      if (changed) moved = true;
    }
    if (!moved) break;
  }
  return 'stuck';
}

// ---------------------------------------------------------------- search

const BRANCH_CAP = 64;
const FRONTIER_CELLS = 150;
const PROBE_TRIAL_CAP = 800;
const FRONTIER_PASSES = 2;
const lineBuf = new Int8Array(MAXL);
const STRATEGY = 'A2';

// Pick the row/column with the fewest placements (>1). Returns null when
// every line has more than BRANCH_CAP placements.
function pickBranchLine(puzzle, grid) {
  const { width: W, height: H, rows, cols } = puzzle;
  let best = null;
  let bestCount = BRANCH_CAP + 1;
  for (let y = 0; y < H; y++) {
    let unknown = 0;
    for (let x = 0; x < W; x++) {
      lineBuf[x] = grid[y * W + x];
      if (lineBuf[x] === UNKNOWN) unknown++;
    }
    if (unknown === 0) continue;
    const c = countPlacements(lineBuf.subarray(0, W), rows[y], BRANCH_CAP);
    if (c > 1 && c < bestCount) {
      bestCount = c;
      best = { isRow: true, index: y, count: c };
      if (c === 2) return best;
    }
  }
  for (let x = 0; x < W; x++) {
    let unknown = 0;
    for (let y = 0; y < H; y++) {
      lineBuf[y] = grid[y * W + x];
      if (lineBuf[y] === UNKNOWN) unknown++;
    }
    if (unknown === 0) continue;
    const c = countPlacements(lineBuf.subarray(0, H), cols[x], BRANCH_CAP);
    if (c > 1 && c < bestCount) {
      bestCount = c;
      best = { isRow: false, index: x, count: c };
      if (c === 2) return best;
    }
  }
  return best;
}

function applyPlacement(puzzle, grid, isRow, index, placement) {
  const { width: W } = puzzle;
  if (isRow) {
    for (let x = 0; x < W; x++) grid[index * W + x] = placement[x];
  } else {
    for (let y = 0; y < puzzle.height; y++) grid[y * W + index] = placement[y];
  }
}

// First unknown cell of the line with the fewest unknowns (v1 heuristic).
function heuristicCell(puzzle, grid) {
  const { width: W, height: H } = puzzle;
  let bestCell = -1;
  let bestCount = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0;
    let first = -1;
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] === UNKNOWN) { n++; if (first < 0) first = y * W + x; }
    }
    if (n > 0 && n < bestCount) { bestCount = n; bestCell = first; }
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    let first = -1;
    for (let y = 0; y < H; y++) {
      if (grid[y * W + x] === UNKNOWN) { n++; if (first < 0) first = y * W + x; }
    }
    if (n > 0 && n < bestCount) { bestCount = n; bestCell = first; }
  }
  return bestCell;
}

// Trial: set cell to value on a copy, propagate from that cell's row/col.
// Returns {status, settled} (settled = cells decided by the trial).
function trialInto(puzzle, grid, cell, value, out) {
  out.set(grid);
  out[cell] = value;
  markSingleDirty(puzzle, cell);
  const status = lineSolve(puzzle, out, scratchDr, scratchDc);
  let settled = 0;
  for (let i = 0; i < out.length; i++) if (grid[i] === UNKNOWN && out[i] !== UNKNOWN) settled++;
  return { status, settled };
}

// Guided branch choice: evaluate up to 24 candidate cells (unknown cells of
// the most-constrained lines) by both trials; pick the one whose weaker trial
// settles the most. A contradicting trial is a free deduction (set opposite).
// Returns {cell, order}, {forced} when a deduction was applied, {solved},
// {budget}, or null.
function guidedCell(puzzle, grid) {
  return guidedCellBy(puzzle, grid, false);
}

// guidedCellBy(puzzle, grid, byCount): evaluate candidate cells by both
// trials; pick the one whose weaker trial settles the most. Candidates come
// from the most-constrained lines (byCount=false: fewest unknowns; true:
// smallest row-count x col-count product).
function guidedCellBy(puzzle, grid, byCount) {
  const { width: W, height: H } = puzzle;
  const lines = [];
  for (let y = 0; y < H; y++) {
    let n = 0;
    for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) n++;
    if (n > 0) lines.push({ isRow: true, index: y, n });
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) n++;
    if (n > 0) lines.push({ isRow: false, index: x, n });
  }
  let cands = [];
  if (byCount) {
    // Score each unknown cell by log(row placements) + log(col placements).
    const rowCnt = new Float64Array(H);
    const colCnt = new Float64Array(W);
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) lineBuf[x] = grid[y * W + x];
      rowCnt[y] = countPlacementsFloat(lineBuf.subarray(0, W), puzzle.rows[y]);
    }
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) lineBuf[y] = grid[y * W + x];
      colCnt[x] = countPlacementsFloat(lineBuf.subarray(0, H), puzzle.cols[x]);
    }
    const scored = [];
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] !== UNKNOWN) continue;
      const y = (i / W) | 0;
      const x = i % W;
      scored.push({ cell: i, s: Math.log(rowCnt[y]) + Math.log(colCnt[x]) });
    }
    scored.sort((a, b) => a.s - b.s);
    cands = scored.slice(0, 24).map((o) => o.cell);
  } else {
    lines.sort((a, b) => a.n - b.n);
    for (const ln of lines) {
      if (cands.length >= 24) break;
      if (ln.isRow) {
        for (let x = 0; x < W && cands.length < 24; x++) {
          if (grid[ln.index * W + x] === UNKNOWN) cands.push(ln.index * W + x);
        }
      } else {
        for (let y = 0; y < H && cands.length < 24; y++) {
          if (grid[y * W + ln.index] === UNKNOWN) cands.push(y * W + ln.index);
        }
      }
    }
  }
  let best = null;
  for (const cell of cands) {
    const ga = scratchA;
    const a = trialInto(puzzle, grid, cell, FILLED, ga);
    if (a.status === 'contradiction') {
      grid[cell] = EMPTY;
      return { forced: true };
    }
    if (a.status === 'solved') { grid.set(ga); return { solved: true }; }
    const gb = scratchB;
    const b = trialInto(puzzle, grid, cell, EMPTY, gb);
    if (b.status === 'contradiction') {
      grid[cell] = FILLED;
      return { forced: true };
    }
    if (b.status === 'solved') { grid.set(gb); return { solved: true }; }
    if (work > curBudget) return { budget: true };
    const score = Math.min(a.settled, b.settled);
    const tie = Math.max(a.settled, b.settled);
    if (!best || score > best.score || (score === best.score && tie > best.tie)) {
      best = { cell, score, tie, order: a.settled >= b.settled ? [FILLED, EMPTY] : [EMPTY, FILLED] };
    }
  }
  return best ? { cell: best.cell, order: best.order } : null;
}

// Depth-first search; `grid` is settled in place on success. Returns true
// when a solution was found.
function search(puzzle, grid) {
  stats.nodes++;
  if (STRATEGY === 'A') {
    // v1: probe at every node, then single-cell branch.
    const status = probe(puzzle, grid);
    if (status === 'solved') return true;
    if (status !== 'stuck') return false;
    const cell = heuristicCell(puzzle, grid);
    if (cell < 0) return false;
    for (const value of [FILLED, EMPTY]) {
      const trial = grid.slice();
      trial[cell] = value;
      if (search(puzzle, trial)) { grid.set(trial); return true; }
      if (work > curBudget) return false;
    }
    return false;
  }
  if (STRATEGY === 'A2') {
    // A + guided branch choice (trial-evaluated candidates) after the probe.
    for (;;) {
      const status = probe(puzzle, grid);
      if (status === 'solved') return true;
      if (status !== 'stuck') return false;
      const g = guidedCell(puzzle, grid);
      if (!g) return false;
      if (g.solved) return true;
      if (g.budget) return false;
      if (g.forced) continue;
      stats.cellBranches++;
      for (const value of g.order) {
        const trial = grid.slice();
        trial[g.cell] = value;
        if (search(puzzle, trial)) { grid.set(trial); return true; }
        if (work > curBudget) return false;
      }
      return false;
    }
  }
  if (STRATEGY === 'A3') {
    // A2 with a capped probe: full probe power where it pays, bounded cost
    // where the puzzle is loose.
    for (;;) {
      const status = probeCapped(puzzle, grid, PROBE_TRIAL_CAP);
      if (status === 'solved') return true;
      if (status !== 'stuck') return false;
      const g = guidedCell(puzzle, grid);
      if (!g) return false;
      if (g.solved) return true;
      if (g.budget) return false;
      if (g.forced) continue;
      stats.cellBranches++;
      for (const value of g.order) {
        const trial = grid.slice();
        trial[g.cell] = value;
        if (search(puzzle, trial)) { grid.set(trial); return true; }
        if (work > curBudget) return false;
      }
      return false;
    }
  }
  if (STRATEGY === 'A5') {
    // A2 with count-guided branch choice (most-constrained neighborhood).
    for (;;) {
      const status = probe(puzzle, grid);
      if (status === 'solved') return true;
      if (status !== 'stuck') return false;
      const g = guidedCellBy(puzzle, grid, true);
      if (!g) return false;
      if (g.solved) return true;
      if (g.budget) return false;
      if (g.forced) continue;
      stats.cellBranches++;
      for (const value of g.order) {
        const trial = grid.slice();
        trial[g.cell] = value;
        if (search(puzzle, trial)) { grid.set(trial); return true; }
        if (work > curBudget) return false;
      }
      return false;
    }
  }
  if (STRATEGY === 'C') {
    // lineSolve only, single-cell branch, no probing in nodes.
    markAllDirty(puzzle);
    const status = lineSolve(puzzle, grid, scratchDr, scratchDc);
    if (status === 'solved') return true;
    if (status !== 'stuck') return false;
    const cell = heuristicCell(puzzle, grid);
    if (cell < 0) return false;
    for (const value of [FILLED, EMPTY]) {
      const trial = grid.slice();
      trial[cell] = value;
      if (search(puzzle, trial)) { grid.set(trial); return true; }
      if (work > curBudget) return false;
    }
    return false;
  }
  if (STRATEGY === 'D') {
    // lineSolve, then guided cell branch (trial-evaluated candidates).
    for (;;) {
      markAllDirty(puzzle);
      const status = lineSolve(puzzle, grid, scratchDr, scratchDc);
      if (status === 'solved') return true;
      if (status !== 'stuck') return false;
      const g = guidedCell(puzzle, grid);
      if (!g) return false;
      if (g.solved) return true;
      if (g.budget) return false;
      if (g.forced) continue; // a deduction was applied; settle again
      stats.cellBranches++;
      for (const value of g.order) {
        const trial = grid.slice();
        trial[g.cell] = value;
        if (search(puzzle, trial)) { grid.set(trial); return true; }
        if (work > curBudget) return false;
      }
      return false;
    }
  }
  if (STRATEGY === 'E') {
    // lineSolve, frontier probe, then single-cell branch.
    markAllDirty(puzzle);
    const status = lineSolve(puzzle, grid, scratchDr, scratchDc);
    if (status === 'solved') return true;
    if (status !== 'stuck') return false;
    const ps = frontierProbe(puzzle, grid, FRONTIER_CELLS, FRONTIER_PASSES);
    if (ps === 'solved') return true;
    if (ps !== 'stuck') return false;
    const cell = heuristicCell(puzzle, grid);
    if (cell < 0) return false;
    stats.cellBranches++;
    for (const value of [FILLED, EMPTY]) {
      const trial = grid.slice();
      trial[cell] = value;
      if (search(puzzle, trial)) { grid.set(trial); return true; }
      if (work > curBudget) return false;
    }
    return false;
  }
  // STRATEGY B (v2): line-branch when a line has few placements, else probe + cell branch.
  markAllDirty(puzzle);
  const status = lineSolve(puzzle, grid, scratchDr, scratchDc);
  if (status === 'solved') return true;
  if (status !== 'stuck') return false;
  const branch = pickBranchLine(puzzle, grid);
  if (branch) {
    const { width: W, height: H, rows, cols } = puzzle;
    const L = branch.isRow ? W : H;
    for (let i = 0; i < L; i++) {
      lineBuf[i] = branch.isRow ? grid[branch.index * W + i] : grid[i * W + branch.index];
    }
    const clue = branch.isRow ? rows[branch.index] : cols[branch.index];
    stats.lineBranches++;
    const placements = enumPlacements(lineBuf.subarray(0, L), clue, BRANCH_CAP + 1);
    for (const p of placements) {
      const trial = grid.slice();
      applyPlacement(puzzle, trial, branch.isRow, branch.index, p);
      if (search(puzzle, trial)) { grid.set(trial); return true; }
      if (work > curBudget) return false;
    }
    return false;
  }
  const ps = probe(puzzle, grid);
  if (ps === 'solved') return true;
  if (ps !== 'stuck') return false;
  const cell = heuristicCell(puzzle, grid);
  if (cell < 0) return false;
  stats.cellBranches++;
  for (const value of [FILLED, EMPTY]) {
    const trial = grid.slice();
    trial[cell] = value;
    if (search(puzzle, trial)) { grid.set(trial); return true; }
    if (work > curBudget) return false;
  }
  return false;
}

function solveOne(puzzle) {
  initScratch(puzzle);
  curBudget = Math.min(WORK_BUDGET, work + PER_PUZZLE_CAP);
  const grid = new Int8Array(puzzle.width * puzzle.height);
  search(puzzle, grid);
  return grid;
}

export { readPuzzle, gridText, solveOne, solveLine, lineSolve, probe, search, allDirty, singleDirty, countPlacements, enumPlacements, verify, UNKNOWN, FILLED, EMPTY };
export const stats = { get work() { return work; }, nodes: 0, probes: 0, lineBranches: 0, cellBranches: 0 };
