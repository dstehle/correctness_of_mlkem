# ML-KEM's Failure Probability is Tiny, Provably

Scripts and Lean formalisation for the paper "ML-KEM's Failure Probability is Tiny, Provably" by Damien Stehlé
(PQShield), available at TODO (ePrint).

For ML-KEM as specified in FIPS 203, in the (quantum) random oracle model, where the matrix A is uniform and the
secret key, encryption randomness and noise are independent centred binomial samples, and with no computational
assumption:

| | ML-KEM-512 | ML-KEM-768 | ML-KEM-1024 |
| --- | --- | --- | --- |
| Failure probability of any message chosen independently of the key pair | 2^-138.93 | 2^-164.86 | 2^-174.96 |
| delta-correctness (Hofheinz, Hövelmanns, Kiltz) | 2^-137.93 | 2^-163.86 | 2^-173.96 |

## Contents

- `code/`: Python scripts that recompute every number of the paper in exact or interval arithmetic, with the logs
  of the reference run. With Python 3.11 or later: `pip install -r code/requirements.txt`, then
  `python3 code/run_all.py` (about one minute). The folder also contains the tests of the Lean model of K-PKE
  against FIPS 203 implementations. See `code/README.md`.
- `lean/`: the Lean 4 formalisation of Theorems 1 and 2 of the paper, independent of the scripts. To check what is
  proved, read `lean/KyberCorrectness/Spec/Params.lean`, `lean/KyberCorrectness/Spec/Scheme.lean` and
  `lean/KyberCorrectness/Main.lean`; Lean checks the rest. A full build takes about 25 minutes on a laptop. See
  `lean/README.md`.

## Status

The paper is not refereed. The Lean formalisation proves Theorem 2 with no `sorry`, using only the three standard
axioms of Lean, and without `native_decide`. The statements do not cover a fixed matrix A: they rely on the random
oracle model for the derivation of A, of the secret key, of the encryption randomness and of the noise from seeds.

The paper, the scripts and the formalisation were produced with the help of AI models; see the AI disclosure in the
paper.

## Licence

MIT, copyright PQShield Ltd: see `LICENSE`.
