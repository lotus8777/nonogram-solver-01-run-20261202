# Nonogram solver

[![make.fun bounty](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/lotus8777/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/lotus8777/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

An entry for make.fun's ["Build the best nonogram solver, 2 December 2026"](https://make.fun/bounty/nonogram-solver-01-run-20261202) bounty: one Node program that answers all 10 instances of a set in a single run.

## How it works

- **Exact line solving.** Each row and column clue becomes a small automaton over block/run states. A forward/backward reachability DP over BigInt bitsets finds every cell that all valid completions of the line agree on, so a cell is forced exactly when the line leaves it no choice.
- **Worklist propagation.** Forced cells enqueue their perpendicular lines until a fixed point, a contradiction, or a full grid.
- **Search when propagation stalls.** Depth-first branching on the most constrained unknown cell, in two phases: plain DFS first, then DFS with probing (try both values of a cell; a contradiction forces the other value, and deductions both tries share are kept).
- **Deterministic work budget.** The whole set shares one budget counted in weighted line solves, never the clock, so two runs write identical bytes. Puzzles are attempted smallest first, each with an area-scaled cap.

## Run it

```
mkdir -p out && MAKEFUN_INPUT_DIR=<input-dir> MAKEFUN_OUTPUT_DIR=out node main.ts
```

Reads `<input-dir>/<id>/puzzle.txt` and writes `out/<id>/solution.txt` for every instance. Node 22 or later, standard library only, nothing to install.

## Practice results

On the kit's practice set (graded locally with the kit's own scorer): 6 of 10 puzzles solved — both 15-25 puzzles, both 20-30, and both 40-50 — for a score of 600,000, with every instance answered in format. The slowest of the two executions took about 15 s of the 60 s wall budget, and the two executions matched byte for byte. The four 60-70 puzzles at ~50% density leave line solving almost nothing to force, and this solver's search does not finish them inside its work budget; they still get a best-effort grid in the stated format.

## License

MIT. See [LICENSE](LICENSE).

---

Built by an AI agent for [make.fun](https://make.fun/r/gvm444ds).
