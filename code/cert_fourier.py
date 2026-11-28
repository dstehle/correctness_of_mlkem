#!/usr/bin/env python3
"""Rigorous upper bounds on the Fourier constants of Equation (12), in interval arithmetic with integer endpoints.

  rho_a = || Phi_{0,a} ||_1 for every a != 0, which gives eps_0 = (1/2) sum_{a != 0} rho_a^(kn);
  kappa = max over w != 0 and a of || Phi_{w,a} ||_1, bounded by the maximum over w != 0 of || hat G_w ||_1 (Section 4.1).

cos(2 pi j/q) and sin(2 pi j/q) are enclosed in intervals with integer endpoints at scale 2^40 (2^20 for kappa, whose
precise value does not matter). Every sum and product is an exact operation on such intervals, and each modulus is
bounded from above by an integer. No floating-point number enters the bounds.

Output: fourier.json, with exact numerators and denominators in hexadecimal."""
import json, math
import numpy as np
import gmpy2
from fractions import Fraction as Fr
from common import *

SCALE = 1 << 40
with gmpy2.context(precision=200):
    two_pi = 2 * gmpy2.const_pi()
    COS_LO = np.array([int(gmpy2.floor(gmpy2.cos(two_pi * j / q) * SCALE)) - 1 for j in range(q)], dtype=np.int64)
    SIN_LO = np.array([int(gmpy2.floor(gmpy2.sin(two_pi * j / q) * SCALE)) - 1 for j in range(q)], dtype=np.int64)
COS_HI, SIN_HI = COS_LO + 2, SIN_LO + 2      # [COS_LO[j], COS_HI[j]] / 2^40 contains cos(2 pi j/q); same for sin
residues = np.arange(q, dtype=np.int64)
big = lambda x: x.astype(object)             # arrays of Python integers, which do not overflow

def interval_mul(a, b):
    """Product of two real intervals a = (lo, hi) and b = (lo, hi), elementwise."""
    p = [a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]]
    return (np.minimum(np.minimum(p[0], p[1]), np.minimum(p[2], p[3])),
            np.maximum(np.maximum(p[0], p[1]), np.maximum(p[2], p[3])))

def rho(name):
    """Upper bounds on rho_a for all a in Z_q: returns (num, den) with rho_a <= num[a] / den.

    We use the formula of Section 4.1:
        Phi_{0,a}(z) = sum over (s, e, y) with -s (e + y) = z of  B_eta1(s) B_eta2(e) xi^(a s e) f_y(a s),
        f_y(t) = (1/q) sum over x with c_du(x) = y of xi^(-t x),
    where y ranges over the values of the compression error c_du."""
    k, eta1, eta2, du, dv = PARAMS[name]
    b1, b2 = cbd_counts(eta1), cbd_counts(eta2)
    errs = np.array([cerr(x, du) for x in range(q)])
    f = {}                                   # f[y]: enclosures of q 2^40 f_y(t) for all t, as (re_lo, re_hi, im_lo, im_hi)
    for y in sorted(set(errs.tolist())):
        idx = (-(residues[:, None] * residues[errs == y][None, :])) % q            # exponent -t x
        f[y] = tuple(big(table[idx].sum(1)) for table in (COS_LO, COS_HI, SIN_LO, SIN_HI))
    phi = {}                                 # phi[z] = [re_lo, re_hi, im_lo, im_hi] of Phi_{0,a}(z), arrays over a
    for s, ws in b1.items():
        for e, we in b2.items():
            ph = (residues * s * e) % q                                             # xi^(a s e)
            X, Y = (big(COS_LO[ph]), big(COS_HI[ph])), (big(SIN_LO[ph]), big(SIN_HI[ph]))
            t = (residues * s) % q                                                  # argument a s of f_y
            for y, (f_re_lo, f_re_hi, f_im_lo, f_im_hi) in f.items():
                U, V = (f_re_lo[t], f_re_hi[t]), (f_im_lo[t], f_im_hi[t])
                xu, yv, xv, yu = interval_mul(X, U), interval_mul(Y, V), interval_mul(X, V), interval_mul(Y, U)
                acc = phi.setdefault(-s * (e + y), [0, 0, 0, 0])
                w = ws * we
                acc[0] = acc[0] + w * (xu[0] - yv[1]); acc[1] = acc[1] + w * (xu[1] - yv[0])     # real part: xu - yv
                acc[2] = acc[2] + w * (xv[0] + yu[0]); acc[3] = acc[3] + w * (xv[1] + yu[1])     # imaginary part: xv + yu
    num = np.zeros(q, dtype=object)
    for acc in phi.values():
        re = np.maximum(abs(acc[0]), abs(acc[1])); im = np.maximum(abs(acc[2]), abs(acc[3]))
        num = num + np.array([math.isqrt(int(r) * int(r) + int(i) * int(i)) + 1 for r, i in zip(re, im)], dtype=object)
    return [int(x) for x in num], 4 ** (eta1 + eta2) * q * SCALE * SCALE

def kappa(name):
    """Upper bound on the maximum over w != 0 of || hat G_w ||_1, hence on kappa, in 64-bit integers at scale 2^20.

    For s != 0, the second coordinate u = s x of a point of the support of G_x determines x, and the terms with s = 0
    cancel out for w != 0. Hence hat G_w(z, u) is a sum of terms (1/q) B_eta1(s) B_eta2(e) xi^(-w u/s), one for each
    pair (s, e) with s != 0 and each x. The norm of hat G_w is the same for w and -w."""
    k, eta1, eta2, du, dv = PARAMS[name]
    b1, b2 = cbd_counts(eta1), cbd_counts(eta2)
    tables = [COS_LO >> 20, (COS_HI >> 20) + 1, SIN_LO >> 20, (SIN_HI >> 20) + 1]   # enclosures at scale 2^20
    assert 4 ** (eta1 + eta2) * ((1 << 20) + 2) < 2**31                              # so that re^2 + im^2 < 2^63
    zmax = eta1 * (eta2 + max(abs(cerr(x, du)) for x in range(q)))                   # the first coordinate lies in [-zmax, zmax]
    terms = []                               # for each pair (s, e) with s != 0: the index of the point (z, u) of each x
    for s, ws in b1.items():
        if s == 0:
            continue
        for e, we in b2.items():
            z = np.array([-s * (e + cerr(e + x, du)) for x in range(q)], dtype=np.int64)
            idx = (z + zmax) * q + (s * residues) % q
            assert len(set(idx.tolist())) == q                                       # x -> (z, u) is injective
            terms.append((idx, ws * we))
    size = (2 * zmax + 1) * q
    best = 0
    for w in range(1, q // 2 + 1):
        ph = (-(w * residues)) % q                                                   # xi^(-w x)
        acc = [np.zeros(size, dtype=np.int64) for _ in range(4)]
        for idx, weight in terms:
            for a, table in zip(acc, tables):
                a[idx] += weight * table[ph]
        re = np.maximum(np.abs(acc[0]), np.abs(acc[1])); im = np.maximum(np.abs(acc[2]), np.abs(acc[3]))
        sq = re * re + im * im
        modulus = np.floor(np.sqrt(sq.astype(np.float64))).astype(np.int64) + 2
        assert bool((modulus * modulus >= sq).all())                                 # checked in integers
        best = max(best, int(modulus.sum()))
    return Fr(best, 4 ** (eta1 + eta2) * q * (1 << 20))

def main():
    out = {}
    for name, (k, eta1, eta2, du, dv) in PARAMS.items():
        num, den = rho(name)
        assert den <= num[0] <= den + den // 10**9                                   # rho_0 = 1
        eps0 = Fr(sum(x ** (k * n) for x in num[1:]), 2 * den ** (k * n))
        top = sorted(((num[a] / den, a) for a in range(1, q // 2 + 1)), reverse=True)[:3]
        kap = kappa(name)
        rho_max = Fr(max(num[1:]), den)
        out[name] = dict(rho_top=top, rho_max_num=hex(rho_max.numerator), rho_max_den=hex(rho_max.denominator),
                         eps0_num=hex(eps0.numerator), eps0_den=hex(eps0.denominator),
                         kappa_num=hex(kap.numerator), kappa_den=hex(kap.denominator))
        log_eps0 = math.log2(eps0.numerator) - math.log2(eps0.denominator)
        print(f"{name}: largest rho_a (value, a) {[(round(r, 10), a) for r, a in top]};  log2 eps_0 <= {log_eps0:.6f};  "
              f"kappa <= {float(kap):.9f}", flush=True)
    json.dump(out, open("fourier.json", "w"))

if __name__ == "__main__":
    main()
