/-
  An explicit bound on the Fourier constant `κ` (Section 4.1), without computing it.

  `Φ_{w,a} = (Ĝ_w)~_a` is a sum of terms indexed by `(x, s, e)`. Pair the term of `(x, s, e)` with
  the term of `(-x, -s, -e)`: if `c_du` is odd at `x + e`, they lie at the same point, with the
  same weight and the phases `ξ^(∓ w x)`. The terms with `s = 0` cancel out (`w ≠ 0`). Hence
      `‖Φ_{w,a}‖_1 ≤ Pr[s ≠ 0] (|Exc| + ½ Σ_v |ξ^v + ξ^(-v)|) / q`,
  where `Exc` is the set of the points where `c_du` is not odd, and `½ Σ_v |ξ^v + ξ^(-v)| ≤ 2q/3`
  because `|c| ≤ 2/9 + 11c²/9 - 4c⁴/9` on `[-1, 1]` and the moments of `cos(2πv/q)` are exact.
-/
import Mathlib
import KyberCorrectness.Lemma6
import KyberCorrectness.Chernoff

namespace KyberCorrectness

namespace Kappa

open Finset

/-! ### The moments of `cos(2πv/q)` -/

theorem ech_mul_neg (v : Zq) : ech v * ech (-v) = 1 := by
  rw [← ech_add, add_neg_cancel, ech_zero]

theorem conj_ech (v : Zq) : (starRingEnd ℂ) (ech v) = ech (-v) := by
  have h1 : ‖ech v‖ = 1 := norm_ech v
  have h2 : (starRingEnd ℂ) (ech v) = (ech v)⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h1]
    simp
  rw [h2]
  exact (eq_inv_of_mul_eq_one_right (ech_mul_neg v)).symm

theorem re_ech (v : Zq) : (((ech v).re : ℝ) : ℂ) = (ech v + ech (-v)) / 2 := by
  rw [Complex.re_eq_add_conj, conj_ech]

theorem norm_ech_add_neg (v : Zq) : ‖ech (-v) + ech v‖ = 2 * |(ech v).re| := by
  have h : ech (-v) + ech v = ((2 * (ech v).re : ℝ) : ℂ) := by
    push_cast
    rw [re_ech]
    ring
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  norm_num

theorem sum_ech_ne (k : Zq) (hk : k ≠ 0) : ∑ v : Zq, ech (k * v) = 0 := by
  rw [sum_ech_mul, ite_eq_right hk]

theorem moment2 : ∑ v : Zq, ((ech v).re) ^ 2 = 3329 / 2 := by
  apply Complex.ofReal_injective
  push_cast
  have h : ∀ v : Zq, (((ech v).re : ℝ) : ℂ) ^ 2 = (ech (2 * v) + 2 + ech (-2 * v)) / 4 := by
    intro v
    rw [re_ech]
    have e1 : ech (2 * v) = ech v * ech v := by rw [← ech_add]; ring_nf
    have e2 : ech (-2 * v) = ech (-v) * ech (-v) := by rw [← ech_add]; ring_nf
    rw [e1, e2]
    linear_combination (1 / 2 : ℂ) * ech_mul_neg v
  simp only [h]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_ech_ne 2 (by decide), sum_ech_ne (-2) (by decide), Finset.sum_const, Finset.card_univ,
    ZMod.card]
  ring

theorem moment4 : ∑ v : Zq, ((ech v).re) ^ 4 = 3 * 3329 / 8 := by
  apply Complex.ofReal_injective
  push_cast
  have h : ∀ v : Zq, (((ech v).re : ℝ) : ℂ) ^ 4
      = (ech (4 * v) + 4 * ech (2 * v) + 6 + 4 * ech (-2 * v) + ech (-4 * v)) / 16 := by
    intro v
    rw [re_ech]
    have e1 : ech (2 * v) = ech v ^ 2 := by rw [sq, ← ech_add]; ring_nf
    have e2 : ech (-2 * v) = ech (-v) ^ 2 := by rw [sq, ← ech_add]; ring_nf
    have e3 : ech (4 * v) = ech v ^ 4 := by
      rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, ← e1, ← ech_add]; ring_nf
    have e4 : ech (-4 * v) = ech (-v) ^ 4 := by
      rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, ← e2, ← ech_add]; ring_nf
    rw [e1, e2, e3, e4]
    linear_combination ((4 * ech v ^ 2 + 6 * (ech v * ech (-v) + 1) + 4 * ech (-v) ^ 2) / 16)
      * ech_mul_neg v
  simp only [h]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_ech_ne 4 (by decide), sum_ech_ne 2 (by decide), sum_ech_ne (-2) (by decide),
    sum_ech_ne (-4) (by decide), Finset.sum_const, Finset.card_univ, ZMod.card]
  ring

/-- `|c| ≤ 2/9 + 11c²/9 - 4c⁴/9` on `[-1, 1]`: `9 (rhs - |c|) = (2|c| - 1)² (1 - |c|) (|c| + 2)`. -/
theorem abs_le_poly (c : ℝ) (hc : |c| ≤ 1) : |c| ≤ 2 / 9 + 11 / 9 * c ^ 2 - 4 / 9 * c ^ 4 := by
  have h0 := abs_nonneg c
  have h2 : c ^ 2 = |c| ^ 2 := (sq_abs c).symm
  have h4 : c ^ 4 = |c| ^ 4 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, h2]
  rw [h2, h4]
  have key : 2 / 9 + 11 / 9 * |c| ^ 2 - 4 / 9 * |c| ^ 4 - |c|
      = (2 * |c| - 1) ^ 2 * (1 - |c|) * (|c| + 2) / 9 := by ring
  have : 0 ≤ (2 * |c| - 1) ^ 2 * (1 - |c|) * (|c| + 2) / 9 := by
    apply div_nonneg _ (by norm_num)
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith)
  linarith

/-- `½ Σ_v |ξ^v + ξ^(-v)| ≤ 2q/3`. -/
theorem sum_norm_ech_add_neg : ∑ v : Zq, ‖ech (-v) + ech v‖ ≤ 4 / 3 * 3329 := by
  simp only [norm_ech_add_neg]
  have hle : ∀ v : Zq, 2 * |(ech v).re| ≤ 2 * (2 / 9 + 11 / 9 * (ech v).re ^ 2 - 4 / 9 * (ech v).re ^ 4) :=
    fun v => by
      have h1 : |(ech v).re| ≤ 1 := (Complex.abs_re_le_norm (ech v)).trans (norm_ech v).le
      linarith [abs_le_poly _ h1]
  refine (Finset.sum_le_sum fun v _ => hle v).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, moment2, moment4, Finset.sum_const, Finset.card_univ, ZMod.card]
  norm_num

/-! ### The pairing -/

/-- The point where `c_du` is not odd. -/
def Exc (P : Params) : Finset Zq := univ.filter fun y : Zq => cerr P.du (-y).val ≠ -cerr P.du y.val

theorem mem_Exc_neg (P : Params) (y : Zq) : -y ∈ Exc P ↔ y ∈ Exc P := by
  simp only [Exc, Finset.mem_filter, Finset.mem_univ, true_and, neg_neg]
  constructor
  · intro h h'
    exact h (by rw [h']; ring)
  · intro h h'
    exact h (by rw [h']; ring)

/-- The first coordinate of a sample of `G_x`. -/
def Zf (P : Params) (p : Zq × SummandCoins P) : ℤ :=
  -cbd p.2.1 * (cbd p.2.2 + cerr P.du ((cbd p.2.2 + (p.1.val : ℤ)) % 3329).toNat)

/-- The coefficient of one outcome in `Φ_{w,a}`. -/
noncomputable def coef (P : Params) (w a : Zq) (p : Zq × SummandCoins P) : ℂ :=
  (1 / 3329 : ℂ) * (ech (-(w * p.1)) * (ech (-(a * (((cbd p.2.1 : ℤ) : Zq) * p.1)))
    / (Fintype.card (SummandCoins P) : ℂ)))

theorem fhat_eq (P : Params) (w a : Zq) :
    fhat (gLaw P a) w = ∑ p : Zq × SummandCoins P, AddMonoidAlgebra.single (Zf P p) (coef P w a p) := by
  unfold fhat gLaw tlaw
  rw [Finset.smul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [AddMonoidAlgebra.smul_single', AddMonoidAlgebra.smul_single']
  rfl

/-- The involution `(x, s, e) ↦ (-x, -s, -e)`. -/
def sigma (P : Params) : (Zq × SummandCoins P) ≃ (Zq × SummandCoins P) :=
  (Equiv.neg Zq).prodCongr (negCoins.prodCongr negCoins)

theorem sigma_apply (P : Params) (p : Zq × SummandCoins P) :
    sigma P p = (-p.1, (negCoins p.2.1, negCoins p.2.2)) := rfl

/-- The point `x + e` at which `c_du` is evaluated. -/
def yP (P : Params) (p : Zq × SummandCoins P) : Zq := p.1 + ((cbd p.2.2 : ℤ) : Zq)

theorem yP_sigma (P : Params) (p : Zq × SummandCoins P) : yP P (sigma P p) = -yP P p := by
  simp only [yP, sigma_apply, cbd_negCoins]
  push_cast
  ring

theorem Zf_eq (P : Params) (p : Zq × SummandCoins P) :
    Zf P p = -cbd p.2.1 * (cbd p.2.2 + cerr P.du (yP P p).val) := by
  unfold Zf yP
  rw [val_add_intCast]

theorem Zf_sigma (P : Params) (p : Zq × SummandCoins P) (h : yP P p ∉ Exc P) :
    Zf P (sigma P p) = Zf P p := by
  have hodd : cerr P.du (-yP P p).val = -cerr P.du (yP P p).val := by
    by_contra h'
    exact h (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)
  rw [Zf_eq, Zf_eq, yP_sigma, hodd]
  simp only [sigma_apply, cbd_negCoins]
  ring

theorem coef_add_sigma (P : Params) (w a : Zq) (p : Zq × SummandCoins P) :
    coef P w a p + coef P w a (sigma P p)
      = (1 / 3329 : ℂ) * ((ech (-(w * p.1)) + ech (w * p.1)) * (ech (-(a * (((cbd p.2.1 : ℤ) : Zq)
          * p.1))) / (Fintype.card (SummandCoins P) : ℂ))) := by
  unfold coef
  simp only [sigma_apply, cbd_negCoins]
  have e1 : -(w * -p.1) = w * p.1 := by ring
  have e2 : (((-cbd p.2.1 : ℤ) : Zq) * -p.1) = ((cbd p.2.1 : ℤ) : Zq) * p.1 := by push_cast; ring
  rw [e1, e2]
  ring

/-! ### The bound -/

theorem norm_q : ‖(1 / 3329 : ℂ)‖ = 1 / 3329 := by
  rw [show (1 / 3329 : ℂ) = ((1 / 3329 : ℝ) : ℂ) by norm_num, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num)]

theorem norm_coef (P : Params) (w a : Zq) (p : Zq × SummandCoins P) :
    ‖coef P w a p‖ = 1 / 3329 * (1 / (Fintype.card (SummandCoins P) : ℝ)) := by
  unfold coef
  rw [norm_mul, norm_q, norm_mul, norm_div, norm_ech, norm_ech, Complex.norm_natCast]
  ring

theorem norm_coef_add (P : Params) (w a : Zq) (p : Zq × SummandCoins P) :
    ‖coef P w a p + coef P w a (sigma P p)‖
      = 1 / 3329 * (1 / (Fintype.card (SummandCoins P) : ℝ))
        * ‖ech (-(w * p.1)) + ech (w * p.1)‖ := by
  rw [coef_add_sigma, norm_mul, norm_q, norm_mul, norm_div, norm_ech, Complex.norm_natCast]
  ring

/-- The coins with `s ≠ 0`. -/
def C1 (P : Params) : Finset (SummandCoins P) := univ.filter fun c => cbd c.1 ≠ 0

theorem sum_C1 (P : Params) (g : SummandCoins P → ℝ) :
    ∑ c : SummandCoins P, (if cbd c.1 ≠ 0 then g c else 0) = ∑ c ∈ C1 P, g c := by
  rw [C1, Finset.sum_filter]

/-- **The bound on `κ`.** -/
theorem phiNorm_le (P : Params) (w a : Zq) (hw : w ≠ 0) :
    phiNorm P w a ≤ ((C1 P).card : ℝ) / (Fintype.card (SummandCoins P) : ℝ)
      * (((Exc P).card : ℝ) + 2 / 3 * 3329) / 3329 := by
  set κ : ℝ := 1 / 3329 * (1 / (Fintype.card (SummandCoins P) : ℝ)) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set t : Zq × SummandCoins P → CZ := fun p => AddMonoidAlgebra.single (Zf P p) (coef P w a p)
  set t0 : Zq × SummandCoins P → CZ := fun p => if cbd p.2.1 = 0 then t p else 0
  set tE : Zq × SummandCoins P → CZ :=
    fun p => if cbd p.2.1 ≠ 0 ∧ yP P p ∈ Exc P then t p else 0
  set tR : Zq × SummandCoins P → CZ :=
    fun p => if cbd p.2.1 ≠ 0 ∧ yP P p ∉ Exc P then t p else 0
  have hdec : ∀ p, t p = t0 p + tE p + tR p := by
    intro p
    by_cases h1 : cbd p.2.1 = 0 <;> by_cases h2 : yP P p ∈ Exc P <;> simp [t0, tE, tR, h1, h2]
  unfold phiNorm
  rw [fhat_eq]
  have hsum : ∑ p, AddMonoidAlgebra.single (Zf P p) (coef P w a p)
      = ∑ p, t0 p + ∑ p, tE p + ∑ p, tR p := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => hdec p
  rw [hsum]
  -- the terms with `s = 0` cancel out
  have h0 : ∑ p, t0 p = 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : cbd c.1 = 0
    · have hx : ∀ x : Zq, t0 (x, c) = AddMonoidAlgebra.single 0
          ((1 / 3329 : ℂ) * (ech (-(w * x)) / (Fintype.card (SummandCoins P) : ℂ))) := by
        intro x
        simp only [t0, t, hc, ↓reduceIte, Zf, coef, neg_zero, zero_mul, Int.cast_zero, mul_zero,
          ech_zero]
        refine congrArg (AddMonoidAlgebra.single (0 : ℤ)) ?_
        ring
      rw [Finset.sum_congr rfl fun x _ => hx x, single_sum, ← Finset.mul_sum, ← Finset.sum_div]
      have hs : ∑ x : Zq, ech (-(w * x)) = 0 := by
        rw [← sum_ech_ne (-w) (neg_ne_zero.2 hw)]
        exact Finset.sum_congr rfl fun x _ => by ring_nf
      rw [hs, zero_div, mul_zero, AddMonoidAlgebra.single_zero]
    · exact Finset.sum_eq_zero fun x _ => by simp [t0, hc]
  -- the exceptional terms
  have hE : l1 (∑ p, tE p) ≤ κ * ((C1 P).card * (Exc P).card) := by
    refine (l1_sum_le _ _).trans ?_
    have hterm : ∀ p, l1 (tE p) = if cbd p.2.1 ≠ 0 ∧ yP P p ∈ Exc P then κ else 0 := by
      intro p
      by_cases h : cbd p.2.1 ≠ 0 ∧ yP P p ∈ Exc P
      · simp only [tE, t]
        rw [ite_eq_left h, ite_eq_left h, l1_single, norm_coef]
      · simp only [tE]
        rw [ite_eq_right h, ite_eq_right h, l1_zero]
    simp only [hterm]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hc : ∀ c : SummandCoins P, ∑ x : Zq,
        (if cbd (x, c).2.1 ≠ 0 ∧ yP P (x, c) ∈ Exc P then κ else 0)
        = if cbd c.1 ≠ 0 then κ * (Exc P).card else 0 := by
      intro c
      by_cases hc : cbd c.1 ≠ 0
      · rw [ite_eq_left hc]
        have h1 : ∀ x : Zq, (if cbd (x, c).2.1 ≠ 0 ∧ yP P (x, c) ∈ Exc P then κ else 0)
            = if yP P (x, c) ∈ Exc P then κ else 0 := fun x =>
              if_congr ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩ rfl rfl
        rw [Finset.sum_congr rfl fun x _ => h1 x,
          Fintype.sum_equiv (Equiv.addRight ((cbd c.2 : ℤ) : Zq))
            (fun x => if yP P (x, c) ∈ Exc P then κ else 0)
            (fun y => if y ∈ Exc P then κ else 0) (fun x => rfl),
          Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      · rw [ite_eq_right hc]
        exact Finset.sum_eq_zero fun x _ => by simp [hc]
    rw [Finset.sum_congr rfl fun c _ => hc c, sum_C1, Finset.sum_const, nsmul_eq_mul]
    exact le_of_eq (by ring)
  -- the paired terms
  have hR : l1 (∑ p, tR p) ≤ κ * ((C1 P).card * (4 / 3 * 3329)) / 2 := by
    have hσ : ∑ p, tR p = ∑ p, tR (sigma P p) := (Equiv.sum_comp (sigma P) tR).symm
    have hIR : ∀ p, (cbd (sigma P p).2.1 ≠ 0 ∧ yP P (sigma P p) ∉ Exc P)
        ↔ (cbd p.2.1 ≠ 0 ∧ yP P p ∉ Exc P) := by
      intro p
      rw [yP_sigma, mem_Exc_neg]
      simp only [sigma_apply, cbd_negCoins, neg_ne_zero]
    have hpair : ∀ p, tR p + tR (sigma P p) = if cbd p.2.1 ≠ 0 ∧ yP P p ∉ Exc P then
        AddMonoidAlgebra.single (Zf P p) (coef P w a p + coef P w a (sigma P p)) else 0 := by
      intro p
      by_cases h : cbd p.2.1 ≠ 0 ∧ yP P p ∉ Exc P
      · have h' := (hIR p).2 h
        simp only [tR, t]
        rw [ite_eq_left h, ite_eq_left h', Zf_sigma P p h.2, AddMonoidAlgebra.single_add, ite_eq_left h]
      · have h' : ¬ (cbd (sigma P p).2.1 ≠ 0 ∧ yP P (sigma P p) ∉ Exc P) := fun e => h ((hIR p).1 e)
        simp only [tR]
        rw [ite_eq_right h, ite_eq_right h', add_zero, ite_eq_right h]
    have h2 : (2 : ℂ) • ∑ p, tR p = ∑ p, (tR p + tR (sigma P p)) := by
      rw [two_smul]
      nth_rewrite 2 [hσ]
      rw [Finset.sum_add_distrib]
    have hl : l1 ((2 : ℂ) • ∑ p, tR p) = 2 * l1 (∑ p, tR p) := by
      rw [l1_smul]
      norm_num
    have hb : l1 (∑ p, (tR p + tR (sigma P p))) ≤ κ * ((C1 P).card * (4 / 3 * 3329)) := by
      refine (l1_sum_le _ _).trans ?_
      have hterm : ∀ p, l1 (tR p + tR (sigma P p))
          ≤ if cbd p.2.1 ≠ 0 then κ * ‖ech (-(w * p.1)) + ech (w * p.1)‖ else 0 := by
        intro p
        rw [hpair]
        by_cases h : cbd p.2.1 ≠ 0 ∧ yP P p ∉ Exc P
        · rw [ite_eq_left h, ite_eq_left h.1, l1_single, norm_coef_add, hκ]
        · rw [ite_eq_right h, l1_zero]
          split_ifs
          · positivity
          · exact le_rfl
      refine (Finset.sum_le_sum fun p _ => hterm p).trans ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hc : ∀ c : SummandCoins P, ∑ x : Zq,
          (if cbd (x, c).2.1 ≠ 0 then κ * ‖ech (-(w * (x, c).1)) + ech (w * (x, c).1)‖ else 0)
          = if cbd c.1 ≠ 0 then κ * ∑ v : Zq, ‖ech (-v) + ech v‖ else 0 := by
        intro c
        by_cases hc : cbd c.1 ≠ 0
        · simp only [ite_eq_left hc]
          rw [← Finset.mul_sum]
          exact congrArg (κ * ·) (Fintype.sum_equiv (Equiv.mulLeft₀ w hw) _ _ (fun x => rfl))
        · simp only [ite_eq_right hc, Finset.sum_const_zero]
      rw [Finset.sum_congr rfl fun c _ => hc c, sum_C1, Finset.sum_const, nsmul_eq_mul]
      have hS := sum_norm_ech_add_neg
      calc ((C1 P).card : ℝ) * (κ * ∑ v : Zq, ‖ech (-v) + ech v‖)
          ≤ ((C1 P).card : ℝ) * (κ * (4 / 3 * 3329)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hκ0) (Nat.cast_nonneg _)
        _ = κ * ((C1 P).card * (4 / 3 * 3329)) := by ring
    have h3 : l1 ((2 : ℂ) • ∑ p, tR p) ≤ κ * ((C1 P).card * (4 / 3 * 3329)) := by
      rw [h2]
      exact hb
    rw [hl] at h3
    exact (le_div_iff₀ two_pos).2 (by rw [mul_comm]; exact h3)
  rw [h0, zero_add]
  refine (l1_add_le (∑ p, tE p) (∑ p, tR p)).trans ((add_le_add hE hR).trans (le_of_eq ?_))
  rw [hκ]
  ring

/-! ### The numbers -/

theorem card_C1 (P : Params) :
    ((C1 P).card : ℝ) / (Fintype.card (SummandCoins P) : ℝ)
      = 1 - (cbdCount P.eta1 0 : ℝ) / 4 ^ P.eta1 := by
  have hC : C1 P = (univ.filter fun c : Coins P.eta1 => cbd c ≠ 0) ×ˢ univ := by
    ext c
    simp [C1]
  have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Coins P.eta1)))
    (fun c => cbd c = 0)
  rw [card_cbd_eq, Finset.card_univ, card_coins] at h1
  rw [hC, Finset.card_product, Finset.card_univ, Fintype.card_prod, card_coins, card_coins]
  have h4 : (4 : ℝ) ^ P.eta1 ≠ 0 := by positivity
  have h4' : (4 : ℝ) ^ P.eta2 ≠ 0 := by positivity
  have h1' : ((univ.filter fun c : Coins P.eta1 => cbd c ≠ 0).card : ℝ)
      = 4 ^ P.eta1 - cbdCount P.eta1 0 := by
    have := congrArg (fun n : ℕ => (n : ℝ)) h1
    push_cast at this
    linarith
  push_cast
  rw [h1']
  field_simp

theorem phiNorm_le' (P : Params) (w a : Zq) (hw : w ≠ 0) :
    phiNorm P w a ≤ (1 - (cbdCount P.eta1 0 : ℝ) / 4 ^ P.eta1)
      * (((Exc P).card : ℝ) + 2 / 3 * 3329) / 3329 := by
  rw [← card_C1]
  exact phiNorm_le P w a hw

theorem card_Exc_512 : (Exc P512).card = 4 := by decide +kernel
theorem card_Exc_768 : (Exc P768).card = 4 := by decide +kernel
theorem card_Exc_1024 : (Exc P1024).card = 2 := by decide +kernel

theorem cbd0_3 : cbdCount 3 0 = 20 := by decide +kernel
theorem cbd0_2 : cbdCount 2 0 = 6 := by decide +kernel

/-- `κ ≤ 0.4593` for ML-KEM-512. -/
theorem kappa_512 (w a : Zq) (hw : w ≠ 0) : phiNorm P512 w a ≤ 0.4593 := by
  refine (phiNorm_le' P512 w a hw).trans ?_
  rw [card_Exc_512, show P512.eta1 = 3 from rfl, cbd0_3]
  norm_num

/-- `κ ≤ 0.4175` for ML-KEM-768. -/
theorem kappa_768 (w a : Zq) (hw : w ≠ 0) : phiNorm P768 w a ≤ 0.4175 := by
  refine (phiNorm_le' P768 w a hw).trans ?_
  rw [card_Exc_768, show P768.eta1 = 2 from rfl, cbd0_2]
  norm_num

/-- `κ ≤ 0.4171` for ML-KEM-1024. -/
theorem kappa_1024 (w a : Zq) (hw : w ≠ 0) : phiNorm P1024 w a ≤ 0.4171 := by
  refine (phiNorm_le' P1024 w a hw).trans ?_
  rw [card_Exc_1024, show P1024.eta1 = 2 from rfl, cbd0_2]
  norm_num

end Kappa

end KyberCorrectness
