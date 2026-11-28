#!/usr/bin/env python3
"""The numbers of the text of the paper that are not in Table 3, with the place where each of them is stated.

Run after cert_tails.py, cert_fourier.py and cert_assemble.py, whose outputs tails.json, fourier.json and final.json
it reads. Unless stated otherwise, each printed value is the base-2 logarithm of an exact rational number or of a
rigorous upper bound, computed as in cert_assemble.py. The bounds of Theorem 2 do not depend on this script."""
import json
from fractions import Fraction as Fr
from math import comb, ceil
from common import *
from cert_assemble import lg, exp_up, log_up, zero_slot_bound, ALPHAS

tails, fourier, final = (json.load(open(f)) for f in ("tails.json", "fourier.json", "final.json"))
up6 = lambda x: f"{ceil(x * 10**6) / 10**6:.6f}"     # rounded up to six decimals, as in Table 3
read = lambda entry, key: Fr(int(entry[key + "_num"], 16), int(entry[key + "_den"], 16))

def ln_beta_lines(name):
    """The pairs (alpha, u, v) with ln beta(T) <= u + v T for the given alpha, as in cert_assemble.chernoff."""
    k, eta1, eta2, du, dv = PARAMS[name]
    theta = 832 - max(abs(v) for v in err_counts(dv))
    b2 = cbd_counts(eta2)
    profiles = {tuple(sorted((e + cerr(e + x, du)) ** 2 for e in b2 for _ in range(b2[e]))) for x in range(q)}
    ln2, out = log_up(Fr(2)), []
    for alpha in ALPHAS:
        v = alpha * alpha * eta1 / 4
        phi = max(sum(exp_up(v * w) for w in profile) / 4**eta2 for profile in profiles)
        out.append((alpha, ln2 - alpha * theta + alpha * alpha * eta2 / 4 + k * n * log_up(phi), v))
    return out

def beta_at(lines, T):
    """(upper bound on beta(T), the alpha of the grid that gives it)."""
    alpha, u, v = min(lines, key=lambda l: l[1] + l[2] * T)
    return min(Fr(1), exp_up(u + v * T)), alpha

def law(d):
    counts = err_counts(d)
    return ", ".join(f"{v}: {counts[v]}" for v in sorted(counts)) if len(counts) <= 5 else \
        f"{counts[min(counts)]} at {min(counts)}, {counts[max(counts)]} at {max(counts)}, " \
        f"{sorted(set(c for v, c in counts.items() if min(counts) < v < max(counts)))} in between"

for name, (k, eta1, eta2, du, dv) in PARAMS.items():
    t, f, F = tails[name], fourier[name], final[name]
    den = int(t["den"], 16)
    eideal, bit0, sym = (Fr(int(t[key], 16), den) for key in ("eideal_num", "bit0_num", "sym_num"))
    kappa = read(f, "kappa")
    P1, P2 = zero_slot_bound(eta1, 1), zero_slot_bound(eta1, 2)
    lines = ln_beta_lines(name)
    T0 = F["T0"]
    beta_T0, alpha_T0 = beta_at(lines, T0)
    beta_mean, alpha_mean = beta_at(lines, eta1 * k * n // 2)
    print(f"{name}   (log2 unless stated otherwise)")
    rows = [
        ("Table 2", "largest |c_dv(x)| (not in log)", max(abs(v) for v in err_counts(dv))),
        ("Section 4.2", f"chi_{du}: counts over q (not in log)", law(du)),
        ("Section 4.2", f"chi_{dv}: counts over q (not in log)", law(dv)),
        ("Section 4.2", "eps^ideal / (same with D_0) (not in log)", f"{float(eideal / bit0):.4f}"),
        ("Section 4.2", "n Pr[|N^ideal + C| >= 832] (FIPS 203 value)", f"{lg(n * sym):.4f}"),
        ("Section 4.1", "second largest rho_a (not in log)", up6(f['rho_top'][1][0])),
        ("Section 4.3", "alpha of the grid that gives beta(T_0)", f"{float(alpha_T0):.3f}"),
        ("Section 4.3", f"beta(E||r||^2) = beta({eta1 * k * n // 2})", f"{lg(beta_mean):.4f}"),
        ("Introduction", "max rho_a, kappa (not in log)", f"{up6(F['rho_max'])}, {up6(float(kappa))}"),
        ("Introduction", "Pr[r has one zero slot] <= (n/2) P_1^(2k)", f"{lg(Fr(n, 2) * P1 ** (2 * k)):.4f}"),
        ("Introduction", "sum of kappa^wt over I_S \\ {0}, |S| = 1", f"{lg((1 + (q - 1) * kappa ** (n // 2)) ** 2 - 1):.4f}"),
        ("Introduction", "Pr[>= 2 zero slots] <= C(n/2, 2) P_2^(2k)", f"{lg(comb(n // 2, 2) * P2 ** (2 * k)):.4f}"),
        ("Introduction", "beta(T_0), with T_0 as in Table 3", f"{lg(beta_T0):.4f}"),
        ("Introduction", "C(n/2, 2) P_2^(2k) beta(T_0)", f"{lg(comb(n // 2, 2) * P2 ** (2 * k) * beta_T0):.4f}"),
        ("Introduction", "C(n/2, 3) q^(-6k) (estimate, not a bound)", f"{lg(Fr(comb(n // 2, 3), q ** (6 * k))):.4f}"),
    ]
    if name != "ML-KEM-512":       # the introduction and Section 4.3 only give these numbers for ML-KEM-512
        rows = [row for row in rows if row[0] != "Introduction" and not row[1].startswith("beta(E")]
    for where, label, value in rows:
        print(f"  {where:<13}{label:<46}{str(value):>24}" if len(str(value)) <= 24 else
              f"  {where:<13}{label}\n  {'':<13}{str(value):>70}", flush=True)
