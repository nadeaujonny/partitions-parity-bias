"""Integer program for the lemma of Section 'Large k' (numpy, scipy)."""
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
for n in range(4, 12):
    E = [(u, v) for u in range(n) for v in range(u + 1, n)]
    cyc = {tuple(sorted((i, (i + 1) % n))) for i in range(n)}
    A = np.array([[float((i < u <= j) != (i < v <= j)) for u, v in E] for i in range(n) for j in range(i + 1, n)])
    cost = A.sum(0)
    assert all(c == (v - u) * (n - v + u) for c, (u, v) in zip(cost, E))
    kw = dict(integrality=np.ones(len(E)), bounds=Bounds(np.array([-50. if e in cyc else 0. for e in E]), np.full(len(E), 50.)))
    a = milp(cost, constraints=LinearConstraint(A, 1, np.inf), **kw)
    chords = np.array([0. if e in cyc else -1. for e in E])
    b = milp(chords, constraints=[LinearConstraint(A, 1, np.inf), LinearConstraint(cost[None, :], -np.inf, (n - 1) ** 2)], **kw)
    print(f"n={n}: smallest sum {round(a.fun)}, (n-1)^2 = {(n-1)**2}, most chords in a solution with sum <= (n-1)^2: {round(-b.fun)}")
