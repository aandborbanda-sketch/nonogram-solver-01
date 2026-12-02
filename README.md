# Nonogram solver

[![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/aandborbanda-sketch/nonogram-solver-01/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/aandborbanda-sketch/nonogram-solver-01/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

A fast, exact nonogram solver in plain TypeScript (Node 22, no dependencies),
built for make.fun's "Build the best nonogram solver, 2 December 2026" bounty.

## How it works

- **Exact line solving**: each row/column is solved by a forward/backward
  dynamic program over its block placements; every cell all placements agree
  on is forced. Runs to a fixed point over rows and columns.
- **Probing**: when propagation stalls, every unknown cell is tried both ways
  on a copy; a value that contradicts is ruled out, and cells both trials
  agree on are set.
- **Guided depth-first search**: the branch cell is chosen by trial
  evaluation (up to 24 candidates from the most-constrained lines; the cell
  whose weaker trial settles the most is branched on, trying the more
  productive value first), with full probing at every node.
- **Deterministic work budget**: the search is bounded by counted line
  solves (450,000 for the whole set, at most 200,000 per puzzle), never by
  the wall clock, so two runs always write the same bytes.

## Run it

```sh
node main.ts   # reads /input/<id>/puzzle.txt, writes /output/<id>/solution.txt
```

Practice set (kit): **600,000 / 1,000,000** — all six puzzles up to 49×40
solved; the four 60–70 puzzles are answered in format but unsolved within
the work budget.

## License

MIT — see [LICENSE](LICENSE).
