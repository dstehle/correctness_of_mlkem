# Lean formalisation of "ML-KEM's Failure Probability is Tiny, Provably"

This folder machine-checks Theorem 1 (general bound) and Theorem 2 (ML-KEM numbers) of
the paper (see `../README.md`) in Lean 4 with Mathlib (toolchain and Mathlib `v4.36.0`).
No `native_decide` anywhere: every numerical fact is checked by the Lean kernel.

## What to read

To check what is proved, read three files; Lean checks everything else.

1. `KyberCorrectness/Spec/Params.lean` (about 40 lines): the parameters of Table 2, `Compress_d` and
   `Decompress_d`.
2. `KyberCorrectness/Spec/Scheme.lean` (about 150 lines): the ring `R_q`, the sampling of the centred
   binomial noise from uniform bits, K-PKE (Figure 1), the failure probability of a message
   (`failProb`) and `δ`-correctness (`deltaCorr`), in the random oracle model of Section 2.2.
3. `KyberCorrectness/Main.lean`: the six statements of Theorem 2, which only refer to these
   definitions, and `#print axioms` for each of them.

The other files are proofs. They need not be read, provided that the build succeeds and that the
build log shows, for each statement of `Main.lean`, the axioms `propext`, `Classical.choice` and
`Quot.sound` only. `AUDIT_FIPS203.md` compares the definitions of `Spec/` with FIPS 203, and
`KyberCorrectness/Fips203Test.lean` checks them by evaluation, against the formulas of FIPS 203
and against values computed by implementations of FIPS 203 (see `../code/README.md`).

## Build

```
lake exe cache get   # once: downloads precompiled Mathlib (~5 GB)
lake build
```

A full build takes about 25 minutes on a laptop, most of it spent in kernel computations
(`EpsValues`, `ZeroSlots`, `Rho`, `RhoNum`).

## Status

* **Theorem 1** (`general`, `general_fail`, `general_delta` in `Theorem1.lean`): proved.
* **The constants of Theorem 2**:

| Constant | File | Method | Status |
| --- | --- | --- | --- |
| `ε^ideal` | `EpsValues.lean` | exact, Kronecker substitution, kernel | proved |
| `κ` | `Kappa.lean` | analytic: pairing `(x,s,e) ↔ (-x,-s,-e)`, moments of `cos` | proved (`κ ≤ 0.4593, 0.4175, 0.4171`) |
| short vectors | `ShortVec.lean` | lattice index + AM-GM | proved |
| `P_1`, `P_2` | `ZeroSlots.lean`, `ZeroSlotsNum.lean` | Poisson summation, `cos x ≤ e^(-x²/2)` | proved |
| `ρ_a`, `a ≠ ±2^du` | `Rho.lean`, `RhoNum.lean` | the sets `{c_du = y}` are intervals in the `2^du x` coordinate; geometric sums; no trigonometry | proved in `Rho`, numbers in `RhoNum` |
| `ρ_a`, `a = ±2^du` | `RhoPrecise.lean`, `RhoNum.lean` | fixed-point complex arithmetic at scale `2^64` with rigorous error bounds | proved in `RhoPrecise`, numbers in `RhoNum` |
| `β(T)`, tail | `Beta.lean`, `BetaNum.lean` | one `α` for all `T`, second Chernoff bound on `‖r‖²`, Taylor enclosures of `exp` | proved |
| final inequality | `Theorem2.lean` | exact rational arithmetic | proved |

* **Theorem 2 is fully proved** (`Main.fail_512/768/1024`, `Main.delta_512/768/1024`, from `Theorem2.lean`):
  failure probability at most `2^-138.93`, `2^-164.86`, `2^-174.96` for every message, and
  `δ`-correctness with `δ = 2^-137.93`, `2^-163.86`, `2^-173.96`. There is no `sorry`, and `Main.lean` prints the
  axioms used: only `propext`, `Classical.choice` and `Quot.sound` (no `sorryAx`, no `native_decide`).

Values used (all proved): `ρ_(±2^du) ≤ 0.79483, 0.85293, 0.61133`; the other `ρ_a ≤ 0.7953 / 0.6521`,
`0.8452 / 0.7046`, `0.7393 / 0.6563` (for `a = ±2^(du+1)` / the rest); `κ ≤ 0.4593, 0.4175, 0.4171`;
`α = 0.1451, 0.1686, 0.1817` in the Chernoff bound. The bound on `κ` is looser than the paper's
(`0.4295, 0.3954, 0.3845`), but all three final inequalities still hold, ML-KEM-512 with the least
room (`2^-138.9328` against `2^-138.93`).

## Files

| File | Content |
| --- | --- |
| **`Spec/Params.lean`** | **specification**: parameters, Compress/Decompress |
| **`Spec/Scheme.lean`** | **specification**: `Z_q`, `R_q`, negacyclic product, noise from bits, K-PKE (Figure 1), failure probability, δ-correctness |
| **`Main.lean`** | **the statements of Theorem 2**, and `#print axioms` |
| `Basic.lean` | `c_d`, `χ_d`, `B_η`, `D_b`, `Bad_b`, `θ`; finite facts (kernel-checked) |
| `Ring.lean` | `R'_q`, slots, CRT, `I_S`, `ψ_j`, `w*`, weights, norms, Lemma 1 |
| `KPKE.lean` | imports only (the definitions are in `Spec/Scheme.lean`) |
| `General.lean` | the pair `p_i`, **Lemma 2** (decryption noise), Lemma 3 (decoding), Equation (3), `ε^ideal` |
| `Fourier.lean` | characters of `Z_q`, Fourier transform, Poisson summation |
| `Laws.lean` | `ℂ[ℤ]`, ℓ¹ norm, twisted laws, Equation (5), statistical distance |
| `Lemma6.lean` | Lemma 5, expansion of `N_i`, twisted law of `p_i` for fixed `r`, idealised model, **Lemma 6** |
| `Weights.lean` | the sum over `H^⊥` for zero or one zero slot |
| `Lemma7.lean` | probability helpers, **Lemma 7** (first claim) |
| `Ideal.lean` | **Equation (11)** |
| `Chernoff.lean` | averages, law of `B_η`, moment generating function |
| `Lemma8.lean` | **Lemma 8** |
| `Theorem1.lean` | zero-slot probabilities, `ε_≥2`, **Theorem 1** |
| `Law.lean`, `EpsDefs.lean`, `EpsBridge.lean`, `EpsBridge2.lean`, `EpsValues.lean` | `ε^ideal`, exactly |
| `ShortVec.lean` | `‖y‖² ≥ q^(2 - 4|S|/n)` for nonzero `y ∈ I'_S` |
| `Kappa.lean` | the bound on `κ` |
| `ZeroSlots.lean`, `ZeroSlotsNum.lean` | **Lemma 7** (second claim): `P_1`, `P_2` |
| `Rho.lean`, `RhoPrecise.lean`, `RhoNum.lean` | the constants `ρ_a` |
| `Beta.lean`, `BetaNum.lean` | `β(T₀)` and the tail term of `ε_≥2` |
| `Theorem2.lean` | **Theorem 2** |
