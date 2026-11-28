#!/usr/bin/env python3
"""Sanity check of the Fourier constants and of the lemma of Section 3.2 on a toy case; not part of the proof.

First, the certified bounds on the rho_a's are compared with a floating-point computation that starts from the
definition of the laws G_x. Second, for a toy number M of summands and for uniform and independent g_t, the law of
sum_{t <= M} s_t (-(e_t + c_du(e_t + g_t)), g_t) is compared with (law of its first coordinate) x U(Z_q): by the proof
of this lemma for vectors r with no zero slot, the l1 distance is at most sum_{a != 0} rho_a^M."""
import numpy as np
from common import *
import cert_fourier

for name, (k, eta1, eta2, du, dv) in PARAMS.items():
    b1, b2 = cbd_counts(eta1), cbd_counts(eta2)
    zmax = eta1 * (eta2 + max(abs(cerr(x, du)) for x in range(q)))
    G = np.zeros((2 * zmax + 1, q))                       # the average of the laws G_x, on [-zmax, zmax] x Z_q
    for s, ws in b1.items():
        for e, we in b2.items():
            for x in range(q):
                G[-s * (e + cerr(e + x, du)) + zmax, (s * x) % q] += ws * we / (4 ** (eta1 + eta2) * q)
    assert abs(G.sum() - 1) < 1e-12
    num, den = cert_fourier.rho(name)
    rho = np.array([x / den for x in num])
    Gt = np.fft.fft(G, axis=1)                            # column a: the partial Fourier coefficient Phi_{0,a}
    assert np.allclose(np.abs(Gt).sum(0), rho, atol=1e-9)
    cur = Gt.copy()
    for M in (1, 2, 3, 4):
        if M > 1:
            cur = np.array([np.convolve(cur[:, a], Gt[:, a]) for a in range(q)]).T
        law = np.real(np.fft.ifft(cur, axis=1))
        dist = np.abs(law - law.sum(1, keepdims=True) / q).sum()
        bound = (rho[1:] ** M).sum()
        print(f"{name}  M={M}:  || law - marginal x U ||_1 = {dist:.6f}   <=   sum rho_a^M = {bound:.6f}   {'ok' if dist <= bound + 1e-9 else 'VIOLATED'}")
