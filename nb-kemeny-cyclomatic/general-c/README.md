# Checks for the proof for every cyclomatic number

The proof is in [`../../nb-kemeny-note/nb-kemeny-general.pdf`](../../nb-kemeny-note/nb-kemeny-general.pdf). These scripts are safeguards; the proof does not depend on them.

- `check_general.py`: the local inequalities (a)-(f), the three-end case and the spacer costs, in exact arithmetic over a large grid of parameters. Output: `check_general_output.txt`.
- `local_audit.py c...`: takes real kernels and random measures, rebuilds the blocks, exits and ends, recomputes every cost piece from the network, checks that the pieces add up to 12 E R, and checks every local surplus. Result on Dec 22, 2026: c = 4, 5 (all kernels), c = 6 (every fifth), 34,218 cases, smallest surplus 0 up to rounding.
- `total_bound_test.py c...`: local maximization over measures of the total bound (every end with mass at most 1/2). c = 3..6 all kernels, c = 7 every twelfth: no violation, equality attained.
- `check_secondorder.py`: exact comparison of the spacer chains at n = 8000, c = 5..8: every spacer T costs 5/4 in K against a spacer L. Output: `check_secondorder_output.txt`.
- `ind.py`, `ind2.py`, `split.py`: helpers, and the exploratory tests (edge deletion, vertex splitting) that led to the proof.

To run them, put them next to `nbk_resist.py`, with the kernel files from `alpha-scan/kernels.cpp` in `b/` (see `../run_resist.sh`).
