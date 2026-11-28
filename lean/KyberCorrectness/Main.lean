/-
  # Main statements: Theorem 2 of the paper

  This is the file to read, together with `Spec/Params.lean` and `Spec/Scheme.lean`, to check
  what is proved. Each statement below only involves definitions from these two files (`Msg`,
  `failProb`, `deltaCorr`, `P512`, `P768`, `P1024`) and real powers of `2` from Mathlib. Lean
  checks that the proofs, imported from `Theorem2.lean`, have exactly these types: the other files
  do not need to be read.

  The `#print axioms` commands at the end print, in the build log, the axioms on which each
  statement depends. They must be exactly `propext`, `Classical.choice` and `Quot.sound` (no
  `sorryAx`, and no `Lean.ofReduceBool`, which `native_decide` would introduce).
-/
import KyberCorrectness.Spec.Scheme
import KyberCorrectness.Theorem2

namespace KyberCorrectness.Main

/-- **Theorem 2**, ML-KEM-512: every message `m`, fixed before the key pair is sampled, fails with
probability at most `2^-138.93` over the coins of `KeyGen` and `Enc`. -/
theorem fail_512 (m : Msg) : (failProb P512 m : ℝ) ≤ (2 : ℝ) ^ (-138.93 : ℝ) :=
  Theorem2.main_fail_512 m

/-- **Theorem 2**, ML-KEM-768. -/
theorem fail_768 (m : Msg) : (failProb P768 m : ℝ) ≤ (2 : ℝ) ^ (-164.86 : ℝ) :=
  Theorem2.main_fail_768 m

/-- **Theorem 2**, ML-KEM-1024. -/
theorem fail_1024 (m : Msg) : (failProb P1024 m : ℝ) ≤ (2 : ℝ) ^ (-174.96 : ℝ) :=
  Theorem2.main_fail_1024 m

/-- **Theorem 2**, ML-KEM-512: K-PKE is `δ`-correct [HHK17] with `δ = 2^-137.93`; the message may
depend on the key pair. -/
theorem delta_512 : (deltaCorr P512 : ℝ) ≤ (2 : ℝ) ^ (-137.93 : ℝ) :=
  Theorem2.main_delta_512

/-- **Theorem 2**, ML-KEM-768. -/
theorem delta_768 : (deltaCorr P768 : ℝ) ≤ (2 : ℝ) ^ (-163.86 : ℝ) :=
  Theorem2.main_delta_768

/-- **Theorem 2**, ML-KEM-1024. -/
theorem delta_1024 : (deltaCorr P1024 : ℝ) ≤ (2 : ℝ) ^ (-173.96 : ℝ) :=
  Theorem2.main_delta_1024

end KyberCorrectness.Main

#print axioms KyberCorrectness.Main.fail_512
#print axioms KyberCorrectness.Main.fail_768
#print axioms KyberCorrectness.Main.fail_1024
#print axioms KyberCorrectness.Main.delta_512
#print axioms KyberCorrectness.Main.delta_768
#print axioms KyberCorrectness.Main.delta_1024
