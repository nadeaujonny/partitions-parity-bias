# Small exceptions to a conjecture of Ok and Thomassen on spanning trees

`ok-thomassen-small-cases.pdf` (5 pages, December 29, 2026; done with Claude; not refereed).

For odd k ≥ 5, Ok and Thomassen (J. Graph Theory 84 (2017), Section 6) conjectured that among all k-edge-connected multigraphs with n vertices the cycle with all multiplicities (k+1)/2, minus one edge, has the fewest spanning trees. As far as we can see they state no condition on n.

There are k-edge-connected graphs with fewer spanning trees for
- n = 4, 5, 6 and **every** odd k,
- n = 7 and k ≤ 11, n = 8 and k ≤ 9, n = 9 and k ≤ 7,
- k = 5 and every n from 4 to 16.

Smallest example: the 4-cycle with doubled edges plus both diagonals is 5-edge-connected and has 72 spanning trees; the conjectured minimum is 81.

On the other hand, **for every fixed n ≥ 7 the conjecture is true for all sufficiently large odd k** (proved in the note; no useful value for "sufficiently large"). So for large k the exceptions are exactly n = 4, 5, 6.

The question for n → ∞, which is the main one, is not affected. A heuristic search found no other exceptions, and a search over periodic graphs found nothing better than the known examples (prisms for k = 3, the ring for k = 5 and 7, multiprisms for 5-regular graphs).

- `check.py` (standard library only): all graphs, exact determinants, edge-connectivity by going through all cuts.
- `second_order.py`: integer programs that agree with the main lemma for n ≤ 11.
- `periodic.cpp`: the search over periodic graphs.
- `beam.cpp`: the search (`g++ -O3 -o beam beam.cpp && ./beam 5 16 40`).
