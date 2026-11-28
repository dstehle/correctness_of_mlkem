#!/usr/bin/env python3
"""Exact value of eps^ideal, the failure probability of one coefficient in the idealised model (Equation (8)).

The variable N^ideal of Equation (7) is a sum of independent variables: kn copies of E R, kn copies of -S (E' + C) and
one copy of E_2. Its law is therefore given by a product of powers of three polynomials with integer coefficients, up
to a known denominator. We compute this product exactly by Kronecker substitution: each polynomial is packed into one
large integer, with bit fields that are wider than the denominator, so that no carry crosses a field.

Output: tails.json, with exact numerators and denominators in hexadecimal. The only floating-point numbers are the
logarithms that are printed."""
import json
from math import log2
from gmpy2 import mpz
from common import *

def pack(counts, offset, width):
    """The integer sum_x counts[x] 2^(width (x + offset)): the polynomial sum_x counts[x] X^(x + offset) at X = 2^width."""
    v = mpz(0)
    for x, c in counts.items():
        v += mpz(c) << (width * (x + offset))
    return v

def ideal_law(name):
    """The law of N^ideal: returns (coef, off, den) with Pr[N^ideal = x] = coef[x + off] / den for |x| <= off."""
    k, eta1, eta2, du, dv = PARAMS[name]
    kn = k * n
    b1, b2, chi_u = cbd_counts(eta1), cbd_counts(eta2), err_counts(du)
    er, sec = {}, {}                                     # laws of E R and of -S (E' + C), as integer counts
    for e, ce in b1.items():
        for r, cr in b1.items():
            er[e * r] = er.get(e * r, 0) + ce * cr
    for s, cs in b1.items():
        for e, ce in b2.items():
            for c, cc in chi_u.items():
                sec[-s * (e + c)] = sec.get(-s * (e + c), 0) + cs * ce * cc
    den_er, den_sec = 16**eta1, 4 ** (eta1 + eta2) * q
    assert sum(er.values()) == den_er and sum(sec.values()) == den_sec
    den = den_er**kn * den_sec**kn * 4**eta2
    width = (den.bit_length() + 8 + 63) // 64 * 64       # every coefficient is at most den < 2^width
    off_er, off_sec = max(er), max(sec)                  # both laws are symmetric
    product = pack(er, off_er, width) ** kn * pack(sec, off_sec, width) ** kn * pack(b2, eta2, width)
    off = kn * off_er + kn * off_sec + eta2
    raw = int(product).to_bytes((2 * off + 1) * width // 8, "little")
    coef = [int.from_bytes(raw[i * width // 8:(i + 1) * width // 8], "little") for i in range(2 * off + 1)]
    assert sum(coef) == den, "the coefficients do not sum to the denominator"
    return coef, off, den

def run(name):
    """Pr[N^ideal + C outside D_b] for C <- chi_dv, with D_0 = [-832, 832] and D_1 = [-832, 831] (decoding lemma of Section 2.2),
    and, for comparison with the values of FIPS 203 (Section 4.2), Pr[|N^ideal + C| >= 832]."""
    dv = PARAMS[name][4]
    coef, off, den = ideal_law(name)
    above = [0] * (2 * off + 2)                          # above[i] = number of outcomes with N^ideal >= i - off
    for i in range(2 * off, -1, -1):
        above[i] = above[i + 1] + coef[i]
    ge = lambda x: above[min(max(x + off, 0), 2 * off + 1)]      # number of outcomes with N^ideal >= x
    le = lambda x: den - ge(x + 1)                               # number of outcomes with N^ideal <= x
    chi_v = err_counts(dv)
    bit1 = sum(c * (ge(832 - v) + le(-833 - v)) for v, c in chi_v.items())      # N^ideal + C > 831 or < -832
    bit0 = sum(c * (ge(833 - v) + le(-833 - v)) for v, c in chi_v.items())      # N^ideal + C > 832 or < -832
    sym = sum(c * (ge(832 - v) + le(-832 - v)) for v, c in chi_v.items())       # |N^ideal + C| >= 832 (symmetric condition)
    lg = lambda num: log2(num) - log2(den * q)
    print(f"{name}: log2 eps^ideal = {lg(bit1):.12f};  with D_0 instead of D_1: {lg(bit0):.12f}   "
          f"[law of N^ideal: {2 * off + 1} coefficients]", flush=True)
    print(f"{name}: symmetric condition |N^ideal + C| >= 832 of the heuristic: log2 (n Pr) = {lg(n * sym):.6f}", flush=True)
    return dict(eideal_num=hex(bit1), bit0_num=hex(bit0), sym_num=hex(sym), den=hex(den * q))

if __name__ == "__main__":
    json.dump({name: run(name) for name in PARAMS}, open("tails.json", "w"))
