# Scripts

These scripts recompute every number of the paper (see `../README.md`); section, table and theorem numbers
refer to it.
They use integers, rationals and interval arithmetic only. Their names follow the notation of the paper.

## Running them

Requirements: Python 3.11 or later, with numpy and gmpy2. Install them for the interpreter that will run the
scripts, from this folder: `python3 -m pip install -r requirements.txt` (on Windows: `py -m pip install -r requirements.txt`).

    python3 run_all.py        (on Windows: py run_all.py)

This takes about one minute on one core and works from any folder and on any operating system. It runs the four
scripts below in order, writes their outputs to the `.log` files, and reports whether each new log is identical to
the previous one: on a correct installation, it must report that all the logs are identical to those of this folder.
On Linux and macOS, `sh run_all.sh` does the same, without the comparison.

## What they compute

| Step | Program | Arithmetic | Output |
| --- | --- | --- | --- |
| The probability eps^ideal of the idealised model (Section 4.2) | `cert_tails.py` | exact integers (GMP, Kronecker substitution) | `tails.json`, `tails.log` |
| Fourier constants rho_a and kappa (Section 4.1) | `cert_fourier.py` | intervals with integer endpoints | `fourier.json`, `fourier.log` |
| Zero slots (Section 3.3), Chernoff bound (Section 4.3) and evaluation of Theorem 1 | `cert_assemble.py` | exact rationals; exp and log in MPFR, rounded up | `final.json`, `assemble.log` |
| The other numbers of the text, with the place where each is stated | `claims.py` | as `cert_assemble.py` | `claims.log` |

`common.py` holds the parameters and the compression maps.

`final.json` and `assemble.log` list the rows of Table 3 of the paper, for the three parameter sets: base-2
logarithms with six decimals, except for the largest rho_a, kappa, theta and T_0. The bounds of Theorem 2 are the
entries `message_certified` and `delta_certified`; each is checked by a comparison of integers. `claims.log` gives the numbers of the
introduction and of Sections 4.1 to 4.3 that are not in Table 3; the bounds of Theorem 2 do not depend on it.

The logs and `final.json` in this folder are those of the run that produced the numbers of the paper.
`tails.json` and `fourier.json` are intermediate files, which `run_all.py` regenerates.

## Tests of the Lean model of K-PKE against FIPS 203

`fips203_vectors.py` generates `../lean/KyberCorrectness/Fips203Test.lean`, which checks the Lean definitions of
`Compress`, `Decompress`, the centred binomial sampling, the product in R_q, KeyGen, Enc and Dec against values
computed by the Python implementation `kyber-py` (version 1.2.0: `pip install kyber-py==1.2.0`). If they have been built, it also checks
that these values agree with

- the reference implementation in C (pq-crystals/kyber, at a fixed commit): run `sh ref_c/build.sh`;
- the Jasmin implementation of formosa-libjade (at a fixed commit), which is proved functionally correct against
  the EasyCrypt specification of ML-KEM: run `sh jasmin/build.sh` (x86-64 with AVX2, Linux or macOS).

These tests are not part of the proof. See `../lean/AUDIT_FIPS203.md`.

## Sanity checks, not part of the proof

- `crude_mc.py`: Monte Carlo test of the Chernoff bound (Section 3.4) on the real ML-KEM maps.
- `rounding_check.py`: the constants rho_a against an independent floating-point computation, and the lemma of Section 3.2 on a toy case.

Run them from this folder: `python3 crude_mc.py`, `python3 rounding_check.py` (the latter after `run_all.py`).
