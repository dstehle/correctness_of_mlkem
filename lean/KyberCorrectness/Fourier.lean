/-
  Fourier analysis on `Z_q` (paper, Section 2.3): the character `x ↦ ξ^x`, orthogonality,
  Fourier inversion and Lemma 4 (Poisson summation).

  Lemma 4 is stated for families with values in any commutative `ℂ`-algebra `A`: complex numbers
  (used for Lemma 7) and convolution algebras of functions on `ℤ` (used for Lemma 6).
-/
import Mathlib
import KyberCorrectness.General

namespace KyberCorrectness

open Finset

/-! ### `ξ^j` -/

theorem xi_add (a b : ℤ) : xi (a + b) = xi a * xi b := by
  unfold xi
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem xi_mul_q (k : ℤ) : xi (3329 * k) = 1 := by
  unfold xi
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((3329 * k : ℤ) : ℂ) / 3329
      = (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

theorem xi_emod (a : ℤ) : xi (a % 3329) = xi a := by
  have h : a = a % 3329 + 3329 * (a / 3329) := by omega
  conv_rhs => rw [h]
  rw [xi_add, xi_mul_q, mul_one]

/-! ### The character `x ↦ ξ^x` of `Z_q` -/

/-- `ξ^x` for `x ∈ Z_q`. -/
noncomputable def ech (x : Zq) : ℂ := xi (x.val : ℤ)

theorem ech_intCast (a : ℤ) : ech (a : Zq) = xi a := by
  unfold ech
  rw [← xi_emod a]
  congr 1
  have := ZMod.val_intCast (n := 3329) a
  push_cast at this
  exact this

theorem ech_zero : ech 0 = 1 := by
  simp [ech, xi]

theorem ech_add (x y : Zq) : ech (x + y) = ech x * ech y := by
  have hx : ((x.val : ℤ) : Zq) = x := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hy : ((y.val : ℤ) : Zq) = y := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [← hx, ← hy, ← Int.cast_add, ech_intCast, ech_intCast, ech_intCast, xi_add]

theorem ech_eq_one_iff (x : Zq) : ech x = 1 ↔ x = 0 := by
  constructor
  · intro h
    unfold ech xi at h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h1 : ((x.val : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
        = ((3329 * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      linear_combination 3329 * hn
    have h2 := mul_right_cancel₀ hpi h1
    have h3 : (x.val : ℤ) = 3329 * n := by exact_mod_cast h2
    have hlt := x.val_lt
    have h4 : x.val = 0 := by omega
    exact (ZMod.val_eq_zero x).1 h4
  · rintro rfl
    exact ech_zero

/-- `ξ^(Σ_t a_t) = Π_t ξ^(a_t)`. -/
theorem ech_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Zq) :
    ech (∑ t ∈ s, f t) = ∏ t ∈ s, ech (f t) :=
  Finset.induction_on s (by simp [ech_zero])
    (@fun a s ha ih => by rw [Finset.sum_insert ha, Finset.prod_insert ha, ech_add, ih])

/-- Inner product of vectors indexed by any finite type. -/
def dotI {ι : Type*} [Fintype ι] (w x : ι → Zq) : Zq := ∑ t, w t * x t

theorem dot_eq_dotI {m : ℕ} (w x : Fin m → Zq) : dot w x = dotI w x := rfl

theorem ech_dot {ι : Type*} [Fintype ι] [DecidableEq ι] (w x : ι → Zq) :
    ech (dotI w x) = ∏ t, ech (w t * x t) :=
  ech_sum _ _

theorem dot_add_right {ι : Type*} [Fintype ι] (w x y : ι → Zq) :
    dotI w (x + y) = dotI w x + dotI w y := by
  simp [dotI, mul_add, Finset.sum_add_distrib]

/-! ### Orthogonality -/

/-- `Σ_x ξ^(w x) = q [w = 0]`. -/
theorem sum_ech_mul (w : Zq) : ∑ x : Zq, ech (w * x) = if w = 0 then 3329 else 0 := by
  split_ifs with hw
  · subst hw
    simp [ech_zero]
  · have hc : ech w ≠ 1 := fun h => hw ((ech_eq_one_iff w).1 h)
    have hshift : ∑ x : Zq, ech (w * (x + 1)) = ∑ x : Zq, ech (w * x) :=
      Equiv.sum_comp (Equiv.addRight 1) (fun x => ech (w * x))
    have hmul : ∑ x : Zq, ech (w * (x + 1)) = ech w * ∑ x : Zq, ech (w * x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_add, mul_one, ech_add]
      ring
    have h2 : (ech w - 1) * ∑ x : Zq, ech (w * x) = 0 := by
      rw [sub_mul, ← hmul, hshift, one_mul, sub_self]
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd (sub_eq_zero.1 h) hc
    · exact h

open scoped Classical in
/-- Orthogonality on a subgroup `H ⊆ Z_q^ι`: the average of `ξ^⟨w, h⟩` over `h ∈ H` is `1` if
`w ∈ H^⊥`, and `0` otherwise. -/
theorem sum_subgroup_ech {ι : Type*} [Fintype ι] [DecidableEq ι] (H : AddSubgroup (ι → Zq)) (w : ι → Zq) :
    ∑ h : H, ech (dotI w h) = if ∀ h ∈ H, dotI w h = 0 then (Fintype.card H : ℂ) else 0 := by
  split_ifs with hw
  · rw [Finset.sum_congr rfl (fun (h : H) _ => show ech (dotI w h) = 1 by rw [hw h h.2, ech_zero])]
    simp
  · simp only [not_forall] at hw
    obtain ⟨h0, hh0, hne⟩ := hw
    have hc : ech (dotI w h0) ≠ 1 := fun e => hne ((ech_eq_one_iff _).1 e)
    have hshift : ∑ h : H, ech (dotI w ((h + ⟨h0, hh0⟩ : H) : ι → Zq))
        = ∑ h : H, ech (dotI w h) :=
      Equiv.sum_comp (Equiv.addRight (⟨h0, hh0⟩ : H)) (fun h : H => ech (dotI w h))
    have hmul : ∑ h : H, ech (dotI w ((h + ⟨h0, hh0⟩ : H) : ι → Zq))
        = ech (dotI w h0) * ∑ h : H, ech (dotI w h) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [AddSubgroup.coe_add, dot_add_right, ech_add]
      ring
    have h2 : (ech (dotI w h0) - 1) * ∑ h : H, ech (dotI w h) = 0 := by
      rw [sub_mul, ← hmul, hshift, one_mul, sub_self]
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd (sub_eq_zero.1 h) hc
    · exact h

/-! ### Fourier coefficients and inversion -/

/-- `F̂_w = q⁻¹ Σ_x ξ^(-w x) F_x`, for a family `F` with values in a `ℂ`-module. -/
noncomputable def fhat {A : Type*} [AddCommGroup A] [Module ℂ A] (F : Zq → A) (w : Zq) : A :=
  (1 / 3329 : ℂ) • ∑ x : Zq, ech (-(w * x)) • F x

/-- Fourier inversion: `F_x = Σ_w ξ^(w x) F̂_w`. -/
theorem fourier_inv {A : Type*} [AddCommGroup A] [Module ℂ A] (F : Zq → A) (x : Zq) :
    ∑ w : Zq, ech (w * x) • fhat F w = F x := by
  simp only [fhat, smul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  have key : ∀ y : Zq, ∑ w : Zq, (ech (w * x) * ((1 / 3329 : ℂ) * ech (-(w * y)))) • F y
      = if y = x then F x else 0 := by
    intro y
    rw [← Finset.sum_smul]
    have : ∑ w : Zq, ech (w * x) * ((1 / 3329 : ℂ) * ech (-(w * y)))
        = (1 / 3329 : ℂ) * ∑ w : Zq, ech ((x - y) * w) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [show (x - y) * w = w * x + -(w * y) by ring, ech_add]
      ring
    rw [this, sum_ech_mul]
    simp only [sub_eq_zero]
    split_ifs with h1 h2 h2
    · subst h1
      norm_num
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  rw [Finset.sum_congr rfl fun y _ => key y]
  simp

/-! ### Lemma 4 (Poisson summation) -/

/-- Expansion of a product by Fourier inversion. -/
theorem prod_eq_sum_fhat {A : Type*} [CommRing A] [Algebra ℂ A] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (F : Zq → A) (x : ι → Zq) :
    ∏ t, F (x t) = ∑ w : ι → Zq, ech (dotI w x) • ∏ t, fhat F (w t) := by
  conv_lhs => arg 2; ext t; rw [← fourier_inv F (x t)]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Algebra.smul_def, Finset.prod_mul_distrib]
  rw [ech_dot, map_prod]

open scoped Classical in
/-- **Lemma 4** (Poisson summation). For a subgroup `H ⊆ Z_q^ι`,
`E_{x ← U(H)} [F_{x_1} ⋯ F_{x_M}] = Σ_{w ∈ H^⊥} F̂_{w_1} ⋯ F̂_{w_M}`. -/
theorem poisson {A : Type*} [CommRing A] [Algebra ℂ A] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : AddSubgroup (ι → Zq)) (F : Zq → A) :
    (1 / (Fintype.card H : ℂ)) • ∑ h : H, ∏ t, F ((h : ι → Zq) t)
      = ∑ w ∈ univ.filter (fun w : ι → Zq => ∀ h ∈ H, dotI w h = 0), ∏ t, fhat F (w t) := by
  simp only [prod_eq_sum_fhat F]
  rw [Finset.sum_comm, Finset.smul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_smul, smul_smul, sum_subgroup_ech]
  split_ifs with hw
  · rw [one_div, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_smul]
  · rw [mul_zero, zero_smul]

end KyberCorrectness
