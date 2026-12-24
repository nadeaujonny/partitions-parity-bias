"""Resistances, Kemeny constant, relaxation time and largest mean hitting time of a graph (adjacency matrix)."""
import numpy as np
def resistance(A):
    n = len(A); L = np.diag(A.sum(1)) - A
    G = np.linalg.inv(L + 1.0/n); d = np.diag(G)
    return d[:, None] + d[None, :] - 2*G

def stats(A):
    d = A.sum(1); s = 1/np.sqrt(d); ev = np.linalg.eigvalsh(s[:, None]*A*s[None, :])
    R = resistance(A); m2 = d.sum()
    H = 0.5*(m2*R + (R@d)[None, :] - (R@d)[:, None])   # H[x,y] = E_x T_y
    return (1/(1-ev[:-1])).sum(), 1/(1-ev[-2]), max(H.max(), H.T.max())
