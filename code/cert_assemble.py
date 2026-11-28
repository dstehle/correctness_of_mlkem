#!/usr/bin/env python3
"""Exact evaluation of Theorem 1 for the ML-KEM parameters, which proves Theorem 2. The output follows Table 3.

For every coefficient i and every bit b, Theorem 1 gives  Pr[p_i in Bad_b] <= eps^ideal + eps,  with
  eps      = eps_0 + eps_1 + eps_>=2(T_0),
  eps_0    = (1/2) sum_{a != 0} rho_a^(kn),
  eps_1    = (q n/4) P_1^(2k) ((1 + (q-1) kappa^(n/2))^(2k) - 1),
  eps_>=2  = C(n/2, 2) P_2^(2k) beta(T_0) + sum_{T > T_0} Pr[||r||^2 = T] beta(T),
  beta(T)  = inf_alpha 2 exp(-alpha theta + alpha^2 (eta1 T + eta2)/4) phi(alpha)^(kn),
  phi(alpha) = max_x E_{e <- B_eta2} exp(alpha^2 eta1 (e + c_du(e + x))^2 / 4),      theta = 832 - max |c_dv|,
  P_z     <= q^-z (1 + (q^z - 1) exp(-eta1 pi^2 q^(-4z/n)))  for z = 1, 2, by the zero-slot lemma of Section 3.3.
Every message then fails with probability at most n (eps^ideal + eps), and K-PKE is delta-correct with
delta = 2 n (eps^ideal + eps).

Inputs: tails.json (eps^ideal, exact) and fourier.json (rho_a and kappa, interval arithmetic).
The functions exp and log are evaluated with MPFR, with 256 bits and rounding towards +infinity, and the results are
converted to exact rationals. Everything else is exact rational arithmetic. The only other fact that is used is
pi > 3.14159265."""
import sys, json
from fractions import Fraction as Fr
from math import comb
import gmpy2
from gmpy2 import mpfr, mpq, mpz
from common import *
sys.set_int_max_str_digits(0)

ROUND_UP = gmpy2.context(precision=256, round=gmpy2.RoundUp)
PI_LO = Fr(314159265, 10**8)
ALPHAS = [Fr(j, 1000) for j in range(40, 400)]        # the grid of values of alpha of Section 4.3

def lg(x):
    """log2 of a positive rational, as a float; only used for printing and for choosing what to certify."""
    with gmpy2.context(precision=300):
        return float(gmpy2.log2(mpz(x.numerator)) - gmpy2.log2(mpz(x.denominator)))

def exact(x):
    """The exact rational value of an MPFR number."""
    a, b = x.as_integer_ratio()
    return Fr(int(a), int(b))

def exp_up(x):
    """A rational upper bound on exp(x), for a rational x."""
    with ROUND_UP:
        return exact(gmpy2.exp(mpfr(mpq(x.numerator, x.denominator))))

def log_up(x):
    """A rational upper bound on ln(x), for a positive rational x."""
    with ROUND_UP:
        return exact(gmpy2.log(mpfr(mpq(x.numerator, x.denominator))))

def certified(x, hundredths):
    """Whether x <= 2^(-hundredths/100), decided by a comparison of integers."""
    num = -(-x.numerator * 2**1200 // x.denominator)   # ceiling of x 2^1200
    return num**100 * 2**hundredths <= 2 ** (1200 * 100)

def zero_slot_bound(eta1, z):
    """A rational upper bound on P_z, the largest P(S) over the sets S of z slots, by the lemma of Section 3.3:
    P(S) <= q^-z (1 + (q^z - 1) exp(-eta1 pi^2 q^(-4z/n)))."""
    decay = eta1 * PI_LO**2 / exp_up(Fr(4 * z, n) * log_up(Fr(q)))    # a lower bound on eta1 pi^2 q^(-4z/n)
    return (1 + (q**z - 1) * exp_up(-decay)) / q**z

def norm_law(eta, kn):
    """The law of ||r||^2 for r <- B_eta^(kn): exact counts over the denominator 4^(eta kn), by Kronecker substitution."""
    counts = cbd_counts(eta)
    width = 2 * eta * kn + 64                          # every count is at most 4^(eta kn) < 2^width
    packed = mpz(0)
    for x, c in counts.items():
        packed += mpz(c) << (width * x * x)
    power = packed**kn
    mask = (mpz(1) << width) - 1
    law = [int((power >> (width * T)) & mask) for T in range(eta * eta * kn + 1)]
    assert sum(law) == 4 ** (eta * kn)
    return law

def chernoff(name):
    """The Chernoff bound of Section 3.4. Returns (theta, beta, tail), where beta[T] is a rational upper bound on beta(T)
    that is nondecreasing in T, and tail[T] = sum over T' >= T of Pr[||r||^2 = T'] beta[T']."""
    k, eta1, eta2, du, dv = PARAMS[name]
    kn = k * n
    theta = 832 - max(abs(v) for v in err_counts(dv))
    b2 = cbd_counts(eta2)
    # for each x, the multiset of the values (e + c_du(e + x))^2 for e <- B_eta2; phi only depends on x through it
    profiles = {tuple(sorted((e + cerr(e + x, du)) ** 2 for e in b2 for _ in range(b2[e]))) for x in range(q)}
    ln2 = log_up(Fr(2))
    lines = []                                         # one pair (u, v) per alpha, with ln beta(T) <= u + v T
    for alpha in ALPHAS:
        v = alpha * alpha * eta1 / 4
        phi = max(sum(exp_up(v * w) for w in profile) / 4**eta2 for profile in profiles)
        lines.append((ln2 - alpha * theta + alpha * alpha * eta2 / 4 + kn * log_up(phi), v))
    law = norm_law(eta1, kn)
    den = 4 ** (eta1 * kn)
    beta = [exp_up(min(u + v * T for u, v in lines)) for T in range(len(law))]
    assert all(beta[T] <= beta[T + 1] for T in range(len(beta) - 1))
    tail = [Fr(0)] * (len(law) + 1)
    for T in range(len(law) - 1, -1, -1):
        tail[T] = tail[T + 1] + Fr(law[T], den) * beta[T]
    return theta, beta, tail

def main():
    tails, fourier = json.load(open("tails.json")), json.load(open("fourier.json"))
    read = lambda entry, key: Fr(int(entry[key + "_num"], 16), int(entry[key + "_den"], 16))
    out = {}
    for name, (k, eta1, eta2, du, dv) in PARAMS.items():
        eideal = Fr(int(tails[name]["eideal_num"], 16), int(tails[name]["den"], 16))
        rho_max, eps0, kappa = (read(fourier[name], key) for key in ("rho_max", "eps0", "kappa"))
        P1, P2 = zero_slot_bound(eta1, 1), zero_slot_bound(eta1, 2)
        # one zero slot
        eps1 = Fr(q * n, 4) * P1 ** (2 * k) * ((1 + (q - 1) * kappa ** (n // 2)) ** (2 * k) - 1)
        # at least two zero slots; T_0 is the value that minimises eps_>=2(T_0)
        theta, beta, tail = chernoff(name)
        two_slots = comb(n // 2, 2) * P2 ** (2 * k)
        eps2, T0 = min((two_slots * beta[T] + tail[T + 1], T) for T in range(len(beta)))
        eps = eps0 + eps1 + eps2
        message = n * (eideal + eps)
        delta = 2 * message
        h_eps, h_message, h_delta = (int(-lg(x) * 100) for x in (eps, message, delta))
        assert certified(eps, h_eps)
        assert certified(message, h_message) and not certified(message, h_message + 1)
        assert certified(delta, h_delta) and not certified(delta, h_delta + 1)
        rows = [("eps^ideal", "eideal", lg(eideal)), ("max rho_a", "rho_max", float(rho_max)), ("eps_0", "eps0", lg(eps0)),
                ("P_1^(2k)", "P1_2k", lg(P1 ** (2 * k))), ("kappa", "kappa", float(kappa)), ("eps_1", "eps1", lg(eps1)),
                ("theta", "theta", theta), ("P_2^(2k)", "P2_2k", lg(P2 ** (2 * k))), ("T_0", "T0", T0),
                ("beta(T_0)", "beta_T0", lg(beta[T0])), ("sum_{T > T_0} Pr[||r||^2 = T] beta(T)", "tail", lg(tail[T0 + 1])),
                ("eps_>=2(T_0)", "eps2", lg(eps2)), ("eps", "eps", lg(eps)),
                ("fixed message, n (eps^ideal + eps)", "message", lg(message)),
                ("delta-correctness, 2 n (eps^ideal + eps)", "delta", lg(delta))]
        cert = {"eps": h_eps, "message": h_message, "delta": h_delta}
        out[name] = {key: value for _, key, value in rows}
        out[name].update({key + "_certified": -h / 100 for key, h in cert.items()})
        print(f"{name}   (log2 unless stated otherwise)")
        for label, key, value in rows:
            shown = str(value) if isinstance(value, int) else f"{value:.9f}" if key in ("rho_max", "kappa") else f"{value:.6f}"
            note = f"   certified <= {-cert[key] / 100:.2f}" if key in cert else ""
            print(f"  {label:<42}{shown:>16}{note}", flush=True)
    json.dump(out, open("final.json", "w", newline="\n"), indent=1)

if __name__ == "__main__":
    main()
