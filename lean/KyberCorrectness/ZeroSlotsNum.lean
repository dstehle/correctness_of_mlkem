/-
  The constants `P_1` and `P_2` of Lemma 7 for ML-KEM (paper, Section 3.3 and Table 3), from `probZero_le`.
-/
import Mathlib
import KyberCorrectness.ZeroSlots

namespace KyberCorrectness

namespace ZeroSlotsNum

open Finset

theorem exp_neg_le (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (hn : 0 < n) :
    Real.exp (-x) ≤ 1 / (1 + x / n) ^ n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : (1 + x / n) ^ n ≤ Real.exp x := by
    have h2 := Real.add_one_le_exp (x / n)
    calc (1 + x / n) ^ n ≤ (Real.exp (x / n)) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith) n
      _ = Real.exp x := by
          rw [← Real.exp_nat_mul]
          congr 1
          field_simp
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) h1

theorem rpow_lower (r : ℝ) (hr : 0 ≤ r) (m : ℕ) (hm : m ≠ 0) (h : r ^ m ≤ 1 / 3329) :
    r ≤ (3329 : ℝ) ^ (-((m : ℝ)⁻¹)) := by
  calc r = (r ^ m) ^ ((m : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hr hm).symm
    _ ≤ (1 / 3329 : ℝ) ^ ((m : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = (3329 : ℝ) ^ (-((m : ℝ)⁻¹)) := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]

theorem pi_sq_ge : (314159 / 100000 : ℝ) ^ 2 ≤ Real.pi ^ 2 := by
  have := Real.pi_gt_d6
  norm_num at this
  exact pow_le_pow_left₀ (by norm_num) (by linarith) 2

/-- The generic bound: if `η π² q^(-s/64) ≥ x0`, then
`P(S) ≤ q^(-s) (1 + (q^s - 1) / (1 + x0/1024)^1024)`. -/
theorem probZero_le_num (P : Params) (S : Finset (Fin 128)) (s m : ℕ) (hs : S.card = s)
    (hm : m ≠ 0) (hsm : (4 * (s : ℝ) / 256) = (m : ℝ)⁻¹) (r x0 : ℚ) (hr0 : 0 ≤ r)
    (hr : (r : ℝ) ^ m ≤ 1 / 3329) (hx0 : 0 ≤ x0)
    (hx : (x0 : ℝ) ≤ P.eta1 * (314159 / 100000 : ℝ) ^ 2 * r) :
    (probZero P S : ℝ) ≤ (1 / 3329 : ℝ) ^ s * (1 + ((3329 : ℝ) ^ s - 1)
      * (1 / (1 + (x0 : ℝ) / 1024) ^ 1024)) := by
  have h := ZeroSlots.probZero_le P S
  rw [hs] at h
  refine h.trans ?_
  have hq : (0 : ℝ) ≤ (3329 : ℝ) ^ s - 1 := by
    have : (1 : ℝ) ≤ (3329 : ℝ) ^ s := one_le_pow₀ (by norm_num)
    linarith
  refine mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hq) 1)
    (by positivity)
  have hrr := rpow_lower (r : ℝ) (by exact_mod_cast hr0) m hm hr
  rw [← hsm] at hrr
  have hpi := pi_sq_ge
  have heta : (0 : ℝ) ≤ P.eta1 := Nat.cast_nonneg _
  have hX : (x0 : ℝ) ≤ P.eta1 * Real.pi ^ 2 * (3329 : ℝ) ^ (-(4 * (s : ℝ) / 256)) := by
    refine hx.trans ?_
    have hr' : (0 : ℝ) ≤ r := by exact_mod_cast hr0
    have h1 : (P.eta1 : ℝ) * (314159 / 100000 : ℝ) ^ 2 ≤ P.eta1 * Real.pi ^ 2 :=
      mul_le_mul_of_nonneg_left hpi heta
    calc (P.eta1 : ℝ) * (314159 / 100000 : ℝ) ^ 2 * r
        ≤ P.eta1 * Real.pi ^ 2 * r := mul_le_mul_of_nonneg_right h1 hr'
      _ ≤ P.eta1 * Real.pi ^ 2 * (3329 : ℝ) ^ (-(4 * (s : ℝ) / 256)) :=
          mul_le_mul_of_nonneg_left hrr (by positivity)
  have hx0' : (0 : ℝ) ≤ x0 := by exact_mod_cast hx0
  calc Real.exp (-(P.eta1 * Real.pi ^ 2 * (3329 : ℝ) ^ (-(4 * (s : ℝ) / 256))))
      ≤ Real.exp (-(x0 : ℝ)) := Real.exp_le_exp.2 (neg_le_neg hX)
    _ ≤ 1 / (1 + (x0 : ℝ) / 1024) ^ 1024 := by
        have := exp_neg_le (x0 : ℝ) hx0' 1024 (by norm_num)
        exact_mod_cast this

/-! ### The numbers -/

/-- `P_1` for `η₁ = 3`. -/
def P1_3 : ℚ := 1 / 3329 * (1 + 3328 / 10 ^ 9)
/-- `P_2` for `η₁ = 3`. -/
def P2_3 : ℚ := (1 / 3329) ^ 2 * (1 + (3329 ^ 2 - 1) * 2 / 10 ^ 10)
/-- `P_1` for `η₁ = 2`. -/
def P1_2 : ℚ := 1 / 3329 * (1 + 3328 * 4 / 10 ^ 8)
/-- `P_2` for `η₁ = 2`. -/
def P2_2 : ℚ := (1 / 3329) ^ 2 * (1 + (3329 ^ 2 - 1) * 26 / 10 ^ 8)

theorem fin (P : Params) (S : Finset (Fin 128)) (s m : ℕ) (hs : S.card = s) (hm : m ≠ 0)
    (hsm : (4 * (s : ℝ) / 256) = (m : ℝ)⁻¹) (r x0 E : ℚ) (hr0 : 0 ≤ r)
    (hr : r ^ m ≤ 1 / 3329) (hx0 : 0 ≤ x0) (hx : (x0 : ℝ) ≤ P.eta1 * (314159 / 100000 : ℝ) ^ 2 * r)
    (hE : 1 / (1 + x0 / 1024) ^ 1024 ≤ E) :
    (probZero P S : ℝ) ≤ (((1 / 3329 : ℚ) ^ s * (1 + ((3329 : ℚ) ^ s - 1) * E) : ℚ) : ℝ) := by
  have hr' : (r : ℝ) ^ m ≤ 1 / 3329 := by
    have h := (Rat.cast_le (K := ℝ)).2 hr
    push_cast at h
    exact h
  refine (probZero_le_num P S s m hs hm hsm r x0 hr0 hr' hx0 hx).trans ?_
  have hq : (0 : ℝ) ≤ (3329 : ℝ) ^ s - 1 := by
    have : (1 : ℝ) ≤ (3329 : ℝ) ^ s := one_le_pow₀ (by norm_num)
    linarith
  have hE' : (1 / (1 + (x0 : ℝ) / 1024) ^ 1024) ≤ (E : ℝ) := by exact_mod_cast hE
  push_cast
  exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hE' hq) 1)
    (by positivity)

theorem P1_eta3 (P : Params) (h3 : P.eta1 = 3) (S : Finset (Fin 128)) (hS : S.card = 1) :
    (probZero P S : ℝ) ≤ (P1_3 : ℝ) := by
  have := fin P S 1 64 hS (by norm_num) (by norm_num) (88097 / 100000) (2608 / 100) (1 / 10 ^ 9)
    (by norm_num) (by norm_num) (by norm_num) (by rw [h3]; norm_num) (by decide +kernel)
  refine this.trans (le_of_eq ?_)
  unfold P1_3
  norm_num

theorem P2_eta3 (P : Params) (h3 : P.eta1 = 3) (S : Finset (Fin 128)) (hS : S.card = 2) :
    (probZero P S : ℝ) ≤ (P2_3 : ℝ) := by
  have := fin P S 2 32 hS (by norm_num) (by norm_num) (7761 / 10000) (2297 / 100) (2 / 10 ^ 10)
    (by norm_num) (by norm_num) (by norm_num) (by rw [h3]; norm_num) (by decide +kernel)
  refine this.trans (le_of_eq ?_)
  unfold P2_3
  norm_num

theorem P1_eta2 (P : Params) (h2 : P.eta1 = 2) (S : Finset (Fin 128)) (hS : S.card = 1) :
    (probZero P S : ℝ) ≤ (P1_2 : ℝ) := by
  have := fin P S 1 64 hS (by norm_num) (by norm_num) (88097 / 100000) (1738 / 100) (4 / 10 ^ 8)
    (by norm_num) (by norm_num) (by norm_num) (by rw [h2]; norm_num) (by decide +kernel)
  refine this.trans (le_of_eq ?_)
  unfold P1_2
  norm_num

theorem P2_eta2 (P : Params) (h2 : P.eta1 = 2) (S : Finset (Fin 128)) (hS : S.card = 2) :
    (probZero P S : ℝ) ≤ (P2_2 : ℝ) := by
  have := fin P S 2 32 hS (by norm_num) (by norm_num) (7761 / 10000) (1531 / 100) (26 / 10 ^ 8)
    (by norm_num) (by norm_num) (by norm_num) (by rw [h2]; norm_num) (by decide +kernel)
  refine this.trans (le_of_eq ?_)
  unfold P2_2
  norm_num

end ZeroSlotsNum

end KyberCorrectness
