# Cyclic-Colors Tower of Hanoi: optimality checked by BFS up to n = 19

**Paper:** R. Breuer and M. Gonen, *Cyclic-Colors Tower of Hanoi*, arXiv:2612.09902.
In the puzzle each disk carries a colour in Z/3. Every move raises the moved disk's colour by 1, and a disk may only be put on a disk of the same colour (after the change). The paper gives recursive algorithms with move counts

- A(n,0,0) = 2x_n + x_{n-1} + 1
- A(n,0,1) = x_{n+1} - 1
- A(n,0,2) = 2x_n + 3 (A(1,0,2) = 2)

where x_1 = 1, x_2 = 2 and x_{n+1} = 2x_n + 2x_{n-1}. It proves lower bounds of the form x_n + O(1). Its Section 5 (Summary and Future Work) reports that a breadth-first search **verifies optimality for 1 ≤ n ≤ 11** and conjectures C(n,0,j) = A(n,0,j) for all n ≥ 1 and j ∈ {0,1,2}. Proving this is stated as the main open problem.

## What this folder adds

This folder extends the authors' computational check from n ≤ 11 to **n ≤ 19**. For every n = 1..19 and every final colour, the exact optimum found by exhaustive BFS equals the algorithm's count (`bfs_output.txt`).

This is more evidence for the conjecture, **not a proof**. The BFS check up to n = 11 and the conjecture itself are the authors'.

## How it works

`cc2.c` searches the full state space:

- **State:** the peg of each disk, plus one colour per peg. All disks on a non-empty peg always share a colour, because a disk can only land on a disk of the colour it takes on. Empty pegs are stored with colour 0.
- **Size:** 3^n · 27 states, held in a bitset.
- **Search:** start with all disks on peg 0 in colour 0, then BFS level by level. The first time "all disks on peg 2" is reached with each final colour, that level is recorded.
- **Peg symmetry:** the unconstrained problem treats all pegs alike, so (source 0, target 2) covers every pair of distinct pegs.

`bfs_check.py` is a separate, deliberately naive BFS. It stores explicit stacks and a colour for every disk (no compression) and gives the same numbers for n = 1..7.

Build and run:

```
gcc -O2 -o cc2 cc2.c && for n in $(seq 1 17); do ./cc2 $n; done
```

Run time grows roughly ×3 per disk. On a single core: n = 17 takes about 1.5 min, n = 18 about 4.5 min, n = 19 about 14 min with about 4 GB of memory.

## Credit and how this was done

The computation and this write-up were done with Claude (Anthropic's AI model) at Jonny Nadeau's request. Before posting, the BFS output table was regenerated from fresh runs and checked line by line against the closed forms. Jonny has not independently re-run the code.
