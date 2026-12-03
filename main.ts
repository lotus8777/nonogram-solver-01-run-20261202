// Nonogram solver for make.fun's "Build the best nonogram solver, 2 December 2026" bounty.
//
// Method: exact line solving with a per-line automaton DP over BigInt bitsets (forward/backward
// reachability over block/run states, so a cell is forced exactly when every valid completion of
// its line agrees), worklist propagation across rows and columns, probing when propagation stalls
// (try both values of an unknown cell; a contradiction forces the other value, and deductions
// common to both tries are kept), and depth-first search as the fallback. The search is budgeted
// by counted work (line solves), never by the clock, so two runs on the same set write identical
// bytes.
//
// Input : $MAKEFUN_INPUT_DIR/<id>/puzzle.txt   ("<width> <height>", row clues, column clues)
// Output: $MAKEFUN_OUTPUT_DIR/<id>/solution.txt (one line a row, '#' filled, '.' empty)
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const IN_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const U = 0; // unknown
const F = 1; // filled
const E = 2; // empty

// ---------------------------------------------------------------------------
// Line automaton, as bitsets
//
// A line's clue is a list of block lengths [c0, c1, ..., c(k-1)]. State (b, r)
// means: blocks before b are complete, and we are inside a run of r filled
// cells of block b (r = 0: not in a run). One extra state, (k, 0), means every
// block is complete. States are laid out consecutively: (b, r) sits at index
// offset[b] + r with offset[b+1] = offset[b] + c[b] + 1, and (k, 0) at
// offset[k]. Transitions:
//   filled: (b, r) -> (b, r+1)            while r < c[b]
//   empty : (b, 0) -> (b, 0);  (b, c[b]) -> (b+1, 0);  (k, 0) -> (k, 0)
// Both transitions move a state to itself or to the next index, so a set of
// states (a BigInt bitmask) steps with two shifts and three masks:
//   filled successors of S: (S << 1) & maskRun        (targets with r >= 1)
//   empty successors of S:  (S & maskStay) | ((S & maskJump) << 1)
//     maskStay: states (b, 0) and (k, 0);  maskJump: states (b, c[b])
// Accepting states at the end of the line: (k, 0), and (k-1, c[k-1]) when the
// last block's run ends exactly at the last cell.
// ---------------------------------------------------------------------------

function buildAutomaton(clue) {
  const k = clue.length;
  const offset = new Int32Array(k + 1);
  for (let b = 0; b < k; b++) offset[b + 1] = offset[b] + clue[b] + 1;
  const S = offset[k] + 1;
  let maskRun = 0n;
  let maskStay = 0n;
  let maskJump = 0n;
  let accept = 0n;
  for (let b = 0; b < k; b++) {
    maskStay |= 1n << BigInt(offset[b]);
    maskJump |= 1n << BigInt(offset[b] + clue[b]);
    for (let r = 1; r <= clue[b]; r++) maskRun |= 1n << BigInt(offset[b] + r);
  }
  maskStay |= 1n << BigInt(offset[k]);
  accept |= 1n << BigInt(offset[k]);
  if (k > 0) accept |= 1n << BigInt(offset[k - 1] + clue[k - 1]);
  return { S, maskRun, maskStay, maskJump, accept };
}

// Solve one line exactly. `cells` holds n states (U/F/E); `auto` is its
// automaton; fwd/bwd are scratch BigInt arrays of length n+1. Returns null on
// contradiction, otherwise a flat array [index, value, index, value, ...] of
// forced cells (only cells that were unknown).
function solveLine(cells, n, auto, fwd, bwd) {
  const { maskRun, maskStay, maskJump, accept } = auto;
  fwd[0] = 1n; // state (0, 0) is index 0
  for (let i = 0; i < n; i++) {
    const c = cells[i];
    const s = fwd[i];
    let next = 0n;
    if (c !== E) next |= (s << 1n) & maskRun;
    if (c !== F) next |= (s & maskStay) | ((s & maskJump) << 1n);
    fwd[i + 1] = next;
    if (next === 0n) return null;
  }
  if ((fwd[n] & accept) === 0n) return null;
  bwd[n] = accept;
  for (let i = n - 1; i >= 0; i--) {
    const c = cells[i];
    const t = bwd[i + 1];
    // States whose filled step lands in t: (b, r) with (b, r+1) in t, r < c[b].
    const liveF = (t >> 1n) & liveFMask(auto);
    // States whose empty step lands in t: (b, 0)/(k, 0) in t, or (b, c[b]) with (b+1, 0) in t.
    const liveE = (t & maskStay) | (((t >> 1n) & maskJump));
    bwd[i] = c === F ? liveF : c === E ? liveE : liveF | liveE;
  }
  const forced = [];
  for (let i = 0; i < n; i++) {
    const c = cells[i];
    const t = bwd[i + 1];
    const liveF = (t >> 1n) & liveFMask(auto);
    const liveE = (t & maskStay) | (((t >> 1n) & maskJump));
    const canF = c !== E && (fwd[i] & liveF) !== 0n;
    const canE = c !== F && (fwd[i] & liveE) !== 0n;
    if (!canF && !canE) return null;
    if (c === U) {
      if (canF && !canE) forced.push(i, F);
      else if (canE && !canF) forced.push(i, E);
    }
  }
  return forced;
}

// States (b, r) with r < c[b]: the sources of a filled step. Cached on the automaton.
function liveFMask(auto) {
  if (auto._liveF === undefined) {
    // A state is a filled-step source iff it is not a run-end state (b, c[b])
    // and not the final state: all states minus maskJump minus (k, 0).
    const all = (1n << BigInt(auto.S)) - 1n;
    auto._liveF = all & ~auto.maskJump & ~(1n << BigInt(auto.S - 1));
  }
  return auto._liveF;
}

// ---------------------------------------------------------------------------
// Puzzle state and propagation
// ---------------------------------------------------------------------------

class Puzzle {
  constructor(width, height, rowClues, colClues) {
    this.w = width;
    this.h = height;
    this.rowAuto = rowClues.map(buildAutomaton);
    this.colAuto = colClues.map(buildAutomaton);
    this.totalFilled = 0;
    for (const c of rowClues) for (const v of c) this.totalFilled += v;
    const maxN = Math.max(width, height);
    this.fwd = new Array(maxN + 1).fill(0n);
    this.bwd = new Array(maxN + 1).fill(0n);
    this.lineCells = new Int8Array(maxN);
    this.work = 0; // counted line solves, the deterministic budget unit
  }

  // Propagate forced cells to a fixed point. `dirtyRows`/`dirtyCols` seed the
  // worklist (Uint8Array flags). Returns 'solved', 'stuck' or 'contradiction'.
  propagate(grid, dirtyRows, dirtyCols) {
    const { w, h } = this;
    const queue = [];
    const inQueue = new Uint8Array(h + w);
    for (let r = 0; r < h; r++) if (dirtyRows[r]) { inQueue[r] = 1; queue.push(r); }
    for (let c = 0; c < w; c++) if (dirtyCols[c]) { inQueue[h + c] = 1; queue.push(h + c); }
    let head = 0;
    while (head < queue.length) {
      const q = queue[head++];
      inQueue[q] = 0;
      if (q < h) {
        const r = q;
        this.work += w; // weighted by line length: longer lines cost more
        const base = r * w;
        for (let c = 0; c < w; c++) this.lineCells[c] = grid[base + c];
        const forced = solveLine(this.lineCells, w, this.rowAuto[r], this.fwd, this.bwd);
        if (forced === null) return 'contradiction';
        for (let j = 0; j < forced.length; j += 2) {
          const c = forced[j];
          grid[base + c] = forced[j + 1];
          if (!inQueue[h + c]) { inQueue[h + c] = 1; queue.push(h + c); }
        }
      } else {
        const c = q - h;
        this.work += h;
        for (let r = 0; r < h; r++) this.lineCells[r] = grid[r * w + c];
        const forced = solveLine(this.lineCells, h, this.colAuto[c], this.fwd, this.bwd);
        if (forced === null) return 'contradiction';
        for (let j = 0; j < forced.length; j += 2) {
          const r = forced[j];
          grid[r * w + c] = forced[j + 1];
          if (!inQueue[r]) { inQueue[r] = 1; queue.push(r); }
        }
      }
    }
    for (let i = 0; i < grid.length; i++) if (grid[i] === U) return 'stuck';
    return 'solved';
  }

  allDirty() {
    return [new Uint8Array(this.h).fill(1), new Uint8Array(this.w).fill(1)];
  }

  seedFor(index) {
    const dr = new Uint8Array(this.h);
    const dc = new Uint8Array(this.w);
    dr[Math.floor(index / this.w)] = 1;
    dc[index % this.w] = 1;
    return [dr, dc];
  }

  // Unknown cells ordered most-constrained first (fewest unknowns in row+col,
  // ties by index), plus the value to try first when branching.
  unknownsByConstraint(grid) {
    const { w, h } = this;
    const rowU = new Int32Array(h);
    const colU = new Int32Array(w);
    let filled = 0;
    let unknown = 0;
    for (let r = 0; r < h; r++) {
      for (let c = 0; c < w; c++) {
        const v = grid[r * w + c];
        if (v === U) { rowU[r]++; colU[c]++; unknown++; }
        else if (v === F) filled++;
      }
    }
    const list = [];
    for (let r = 0; r < h; r++) {
      for (let c = 0; c < w; c++) {
        const i = r * w + c;
        if (grid[i] === U) list.push([rowU[r] + colU[c], i]);
      }
    }
    list.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
    const need = this.totalFilled - filled;
    const first = need * 2 >= unknown ? F : E;
    return { list: list.map((x) => x[1]), first };
  }

  // One probe: copy the grid, set `index` to `value`, propagate. Returns
  // { status, grid }.
  probe(grid, index, value) {
    const copy = grid.slice();
    copy[index] = value;
    const [dr, dc] = this.seedFor(index);
    const status = this.propagate(copy, dr, dc);
    return { status, grid: copy };
  }

  // Probing rounds on a stuck grid: try both values of unknown cells (most
  // constrained first). A contradiction forces the opposite value; deductions
  // both tries share are kept. Mutates `grid`. Returns 'solved', 'stuck' (a
  // full round found nothing), 'contradiction', or 'budget'.
  probeRounds(grid, budget) {
    for (;;) {
      const { list } = this.unknownsByConstraint(grid);
      let progressed = false;
      for (const index of list) {
        if (this.work > budget.left) return 'budget';
        const pf = this.probe(grid, index, F);
        if (pf.status === 'solved') { grid.set(pf.grid); return 'solved'; }
        if (pf.status === 'contradiction') {
          grid[index] = E;
          progressed = true;
          break;
        }
        const pe = this.probe(grid, index, E);
        if (pe.status === 'solved') { grid.set(pe.grid); return 'solved'; }
        if (pe.status === 'contradiction') {
          grid[index] = F;
          progressed = true;
          break;
        }
        // Keep every cell both tries agree on.
        let changed = false;
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === U && pf.grid[i] !== U && pf.grid[i] === pe.grid[i]) {
            grid[i] = pf.grid[i];
            changed = true;
          }
        }
        if (changed) { progressed = true; break; }
      }
      if (!progressed) return 'stuck';
      const [dr, dc] = this.allDirty();
      const status = this.propagate(grid, dr, dc);
      if (status !== 'stuck') return status;
      if (this.work > budget.left) return 'budget';
    }
  }

  // Depth-first search with propagation and (optionally) probing. `budget`
  // is { left } in weighted line solves. Returns a solved grid, or null when
  // the budget runs out.
  search(grid, dirtyRows, dirtyCols, budget, useProbing) {
    const status = this.propagate(grid, dirtyRows, dirtyCols);
    if (status === 'solved') return grid;
    if (status === 'contradiction') return null;
    if (this.work > budget.left) return null;
    if (useProbing) {
      const probed = this.probeRounds(grid, budget);
      if (probed === 'solved') return grid;
      if (probed === 'contradiction' || probed === 'budget') return null;
    }
    const { list, first } = this.unknownsByConstraint(grid);
    const index = list[0];
    const second = first === F ? E : F;
    for (const value of [first, second]) {
      const child = grid.slice();
      child[index] = value;
      const [dr, dc] = this.seedFor(index);
      const solved = this.search(child, dr, dc, budget, useProbing);
      if (solved) return solved;
      if (this.work > budget.left) return null;
    }
    return null;
  }

  // Solve with a work budget. Two phases share the budget: plain DFS first
  // (cheap when it works), then DFS with probing (stronger, dearer). Work is
  // counted in weighted line solves and accumulates across phases.
  solve(budgetLeft) {
    const grid = new Int8Array(this.w * this.h);
    const [dr, dc] = this.allDirty();
    const budget = { left: budgetLeft };
    const phaseA = Math.min(budgetLeft, 1000 + this.w * this.h * 400);
    const solvedA = this.search(grid.slice(), dr, dc, { left: phaseA }, false);
    if (solvedA) return { grid: solvedA, solved: true };
    if (this.work < budgetLeft) {
      const solvedB = this.search(grid, dr, dc, budget, true);
      if (solvedB) return { grid: solvedB, solved: true };
    }
    // Best effort: the grid after root propagation (unknowns written empty).
    const fallback = new Int8Array(this.w * this.h);
    const [fr, fc] = this.allDirty();
    this.propagate(fallback, fr, fc);
    return { grid: fallback, solved: false };
  }
}

// ---------------------------------------------------------------------------
// Parsing and the run over a set
// ---------------------------------------------------------------------------

function parsePuzzle(text) {
  const lines = text.split('\n').map((s) => s.trim()).filter((s) => s.length > 0);
  const [width, height] = lines[0].split(/\s+/).map(Number);
  const clue = (s) => {
    const nums = s.split(/\s+/).map(Number);
    return nums.length === 1 && nums[0] === 0 ? [] : nums;
  };
  const rowClues = [];
  for (let r = 0; r < height; r++) rowClues.push(clue(lines[1 + r]));
  const colClues = [];
  for (let c = 0; c < width; c++) colClues.push(clue(lines[1 + height + c]));
  return { width, height, rowClues, colClues };
}

function gridText(grid, w, h) {
  const rows = [];
  for (let r = 0; r < h; r++) {
    let row = '';
    for (let c = 0; c < w; c++) row += grid[r * w + c] === F ? '#' : '.';
    rows.push(row);
  }
  return rows.join('\n') + '\n';
}

// Total work budget for the whole set, in weighted line solves (a line solve
// costs its length). Calibrated on the practice set to finish in roughly a
// third of the 60 s wall on this machine, leaving room for a slower grader
// and a harder draw; see README. Work, never the clock, so runs agree.
const TOTAL_WORK = 40000000;

// Per-puzzle cap, scaled by area: mid-size puzzles get a generous cap (the
// practice set's 44x43 needed ~9.7M across both phases), while the largest
// puzzles share the pool more evenly.
function capFor(w, h) {
  const area = w * h;
  return area <= 2600 ? 4000 + area * 6000 : 7000000;
}

function main() {
  const ids = readdirSync(IN_DIR).sort();
  const jobs = [];
  for (const id of ids) {
    try {
      const p = parsePuzzle(readFileSync(join(IN_DIR, id, 'puzzle.txt'), 'utf8'));
      jobs.push({ id, p, area: p.width * p.height, out: null });
    } catch {
      // Unreadable or unparsable instance: nothing sensible to write.
    }
  }
  // Smallest first: they solve for almost nothing, leaving the pool to the
  // large puzzles. Ties by id, so the order is deterministic.
  jobs.sort((a, b) => a.area - b.area || (a.id < b.id ? -1 : 1));
  let pool = TOTAL_WORK;
  for (const job of jobs) {
    const { p } = job;
    try {
      const puzzle = new Puzzle(p.width, p.height, p.rowClues, p.colClues);
      const budget = Math.max(0, Math.min(pool, capFor(p.width, p.height)));
      const { grid } = puzzle.solve(budget);
      pool -= puzzle.work;
      job.out = gridText(grid, p.width, p.height);
    } catch {
      job.out = Array.from({ length: p.height }, () => '.'.repeat(p.width)).join('\n') + '\n';
    }
  }
  for (const job of jobs) {
    mkdirSync(join(OUT_DIR, job.id), { recursive: true });
    writeFileSync(join(OUT_DIR, job.id, 'solution.txt'), job.out);
  }
}

main();
