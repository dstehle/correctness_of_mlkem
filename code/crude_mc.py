#!/usr/bin/env python3
"""Sanity check of the Chernoff bound of Section 3.4 on the real ML-KEM maps; not part of the proof.

For each parameter set, we fix one pair (A, r), sample (s, e, e_1, e_2) many times, and compare the empirical moment
generating function and tails of N_i = (e^T r + e_2 - s^T (e_1 + c_du(A^T r + e_1)))_i with the bounds of the proof."""
import numpy as np
from math import exp
from common import *

rng = np.random.default_rng(7)
SAMPLES = 4000

def cbd(eta, shape):
    return rng.binomial(eta, .5, shape) - rng.binomial(eta, .5, shape)

def mul(a, b):
    """Product in Z[X]/(X^n + 1), in exact integers."""
    c = np.convolve(a, b)
    r = c[:n].copy()
    r[:n - 1] -= c[n:]
    return r

for name, (k, eta1, eta2, du, dv) in PARAMS.items():
    kn = k * n
    err_u = np.array([cerr(x, du) for x in range(q)])
    b2 = cbd_counts(eta2)
    # values of e + c_du(e + x) and their probabilities, for every x: the ingredients of phi(alpha)
    eu = np.array([[e + cerr(e + x, du) for e in sorted(b2)] for x in range(q)], dtype=float)
    pe = np.array([b2[e] / 4**eta2 for e in sorted(b2)])
    phi = lambda alpha: float((np.exp(alpha**2 * eta1 / 4 * eu**2) * pe).sum(1).max())
    A = rng.integers(0, q, (k, k, n))
    r = cbd(eta1, (k, n))
    norm = int((r * r).sum())
    g = np.array([sum(mul(A[i][j], r[i]) for i in range(k)) % q for j in range(k)])        # A^T r
    N = np.zeros((SAMPLES, n))
    for it in range(SAMPLES):
        s, e, e1, e2 = cbd(eta1, (k, n)), cbd(eta1, (k, n)), cbd(eta2, (k, n)), cbd(eta2, n)
        e_u = e1 + err_u[(g + e1) % q]                                                      # e_1 + c_u
        N[it] = sum(mul(e[j], r[j]) for j in range(k)) + e2 - sum(mul(s[j], e_u[j]) for j in range(k))
    proxy = (eta1 * norm + eta2) / 2 + eta1 * kn * (eu**2 * pe).sum(1).max() / 2
    print(f"{name}: ||r||^2 = {norm}, empirical variance of N_i = {N.var():.1f}, variance proxy of the proof = {proxy:.1f}")
    for alpha in (0.02, 0.05, 0.08):
        emp = np.exp(alpha * N).mean(0).max()
        bnd = exp(alpha**2 * (eta1 * norm + eta2) / 4) * phi(alpha) ** kn
        print(f"   alpha = {alpha}: max_i empirical E exp(alpha N_i) = {emp:.4f}  <=  bound {bnd:.4f}   {'ok' if emp <= bnd else 'VIOLATED'}")
    for threshold in (80, 120, 160):
        emp = (np.abs(N) >= threshold).mean()
        bnd = min(2 * exp(-alpha * threshold + alpha**2 * (eta1 * norm + eta2) / 4) * phi(alpha) ** kn for alpha in np.linspace(0.005, 0.3, 300))
        print(f"   Pr[|N_i| >= {threshold}]: empirical {emp:.3e}  <=  bound {bnd:.3e}   {'ok' if emp <= bnd else 'VIOLATED'}")
