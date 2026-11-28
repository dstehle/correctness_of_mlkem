/-
  Laws of integer-valued random variables as elements of the convolution algebra `ℂ[ℤ]`, the
  ℓ¹ norm, and twisted laws (paper, Section 2.3, "Pairs with a uniform second coordinate").

  For a pair `(X, U)` of random variables with values in `ℤ × Z_q`, defined on a finite
  probability space, its *twisted law* of index `a ∈ Z_q` is
      `tlaw a X U = Σ_ω |Ω|⁻¹ ξ^(-a U(ω)) δ_{X(ω)}  ∈ ℂ[ℤ]`.
  This is the partial Fourier coefficient `σ̃_a` of the law `σ` of the pair. Twisted laws of
  independent sums are products in `ℂ[ℤ]`: this is Equation (5) of the paper.
-/
import Mathlib
import KyberCorrectness.Fourier

namespace KyberCorrectness

open Finset

/-- Finitely supported complex functions on `ℤ`, with convolution as product. -/
abbrev CZ := AddMonoidAlgebra ℂ ℤ

/-! ### The ℓ¹ norm -/

/-- `‖f‖_1 = Σ_z |f(z)|`. -/
noncomputable def l1 (f : CZ) : ℝ := Finsupp.sum f.coeff fun _ c => ‖c‖

theorem l1_eq_sum (f : CZ) (s : Finset ℤ) (h : f.coeff.support ⊆ s) :
    l1 f = ∑ z ∈ s, ‖f.coeff z‖ :=
  Finsupp.sum_of_support_subset _ h _ (fun _ _ => norm_zero)

theorem l1_nonneg (f : CZ) : 0 ≤ l1 f :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem l1_zero : l1 0 = 0 := by
  simp [l1]

theorem l1_add_le (f g : CZ) : l1 (f + g) ≤ l1 f + l1 g := by
  classical
  have hf : f.coeff.support ⊆ f.coeff.support ∪ g.coeff.support := subset_union_left
  have hg : g.coeff.support ⊆ f.coeff.support ∪ g.coeff.support := subset_union_right
  have hfg : (f + g).coeff.support ⊆ f.coeff.support ∪ g.coeff.support := by
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.support_add
  rw [l1_eq_sum _ _ hfg, l1_eq_sum _ _ hf, l1_eq_sum _ _ hg, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact norm_add_le _ _

theorem l1_sum_le {ι : Type*} (s : Finset ι) (f : ι → CZ) :
    l1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1 (f i) :=
  Finset.le_sum_of_subadditive l1 l1_zero.le l1_add_le s f

theorem l1_single (z : ℤ) (c : ℂ) : l1 (AddMonoidAlgebra.single z c) = ‖c‖ := by
  unfold l1
  rw [AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index norm_zero

theorem l1_smul (c : ℂ) (f : CZ) : l1 (c • f) = ‖c‖ * l1 f := by
  classical
  have h : (c • f).coeff.support ⊆ f.coeff.support := by
    rw [AddMonoidAlgebra.coeff_smul]
    exact Finsupp.support_smul
  rw [l1_eq_sum _ _ h, l1_eq_sum _ _ subset_rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul]

theorem l1_neg (f : CZ) : l1 (-f) = l1 f := by
  rw [show -f = (-1 : ℂ) • f by simp, l1_smul]
  simp

/-- `‖f * g‖_1 ≤ ‖f‖_1 ‖g‖_1`: Equation (4) of the paper. -/
theorem l1_mul_le (f g : CZ) : l1 (f * g) ≤ l1 f * l1 g := by
  rw [AddMonoidAlgebra.mul_def]
  unfold Finsupp.sum
  calc l1 (∑ m₁ ∈ f.coeff.support, ∑ m₂ ∈ g.coeff.support,
          AddMonoidAlgebra.single (m₁ + m₂) (f.coeff m₁ * g.coeff m₂))
      ≤ ∑ m₁ ∈ f.coeff.support, l1 (∑ m₂ ∈ g.coeff.support,
          AddMonoidAlgebra.single (m₁ + m₂) (f.coeff m₁ * g.coeff m₂)) := l1_sum_le _ _
    _ ≤ ∑ m₁ ∈ f.coeff.support, ∑ m₂ ∈ g.coeff.support,
          l1 (AddMonoidAlgebra.single (m₁ + m₂) (f.coeff m₁ * g.coeff m₂)) :=
        Finset.sum_le_sum fun _ _ => l1_sum_le _ _
    _ = ∑ m₁ ∈ f.coeff.support, ∑ m₂ ∈ g.coeff.support, ‖f.coeff m₁‖ * ‖g.coeff m₂‖ := by
        simp only [l1_single, norm_mul]
    _ = l1 f * l1 g := by
        simp only [l1, Finsupp.sum, Finset.sum_mul_sum]

theorem l1_prod_le {ι : Type*} (s : Finset ι) (f : ι → CZ) :
    l1 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, l1 (f i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, AddMonoidAlgebra.one_def, l1_single, norm_one]
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact (l1_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (l1_nonneg _))

/-! ### Twisted laws -/

/-- The twisted law of index `a` of a pair `(X, U)` on a finite probability space:
`Σ_ω |Ω|⁻¹ ξ^(-a U(ω)) δ_{X(ω)}`. For `a = 0`, this is the law of `X`. -/
noncomputable def tlaw {Ω : Type*} [Fintype Ω] (a : Zq) (X : Ω → ℤ) (U : Ω → Zq) : CZ :=
  ∑ ω, AddMonoidAlgebra.single (X ω) (ech (-(a * U ω)) / (Fintype.card Ω : ℂ))

/-- Twisted laws of independent sums multiply (Equation (5)), for two independent coins. -/
theorem tlaw_prod {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] (a : Zq) (X₁ : Ω₁ → ℤ)
    (U₁ : Ω₁ → Zq) (X₂ : Ω₂ → ℤ) (U₂ : Ω₂ → Zq) :
    tlaw a (fun ω : Ω₁ × Ω₂ => X₁ ω.1 + X₂ ω.2) (fun ω => U₁ ω.1 + U₂ ω.2)
      = tlaw a X₁ U₁ * tlaw a X₂ U₂ := by
  unfold tlaw
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω₁ _ => Finset.sum_congr rfl fun ω₂ _ => ?_
  rw [AddMonoidAlgebra.single_mul_single, Fintype.card_prod]
  congr 1
  rw [mul_add, neg_add, ech_add]
  push_cast
  ring

/-- Twisted laws of independent sums multiply, for independent coins of the same type indexed
by a finite type `ι`. -/
theorem tlaw_pi {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : Zq) (X : ι → Ω → ℤ) (U : ι → Ω → Zq) :
    tlaw a (fun ω : ι → Ω => ∑ t, X t (ω t)) (fun ω => ∑ t, U t (ω t))
      = ∏ t, tlaw a (X t) (U t) := by
  unfold tlaw
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [AddMonoidAlgebra.prod_single, Fintype.card_fun]
  congr 1
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Finset.mul_sum, ← Finset.sum_neg_distrib, ech_sum, Nat.cast_pow]

/-! ### From twisted laws to probabilities -/

theorem norm_ech (x : Zq) : ‖ech x‖ = 1 := by
  unfold ech xi
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((x.val : ℤ) : ℂ) / 3329
      = ((2 * Real.pi * x.val / 3329 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- `Σ_a Σ_b Σ_c f = Σ_c Σ_a Σ_b f`. -/
theorem sum_rot3 {α β γ M : Type*} [AddCommMonoid M] [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → M) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c :=
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm

/-- Expectation of `g(X, U)` on a finite probability space. -/
noncomputable def expect {Ω : Type*} [Fintype Ω] (g : ℤ → Zq → ℂ) (X : Ω → ℤ) (U : Ω → Zq) : ℂ :=
  (Fintype.card Ω : ℂ)⁻¹ * ∑ ω, g (X ω) (U ω)

/-- Pairing of `f ∈ ℂ[ℤ]` with `z ↦ g(z, u)`. -/
noncomputable def pairHom (g : ℤ → Zq → ℂ) (u : Zq) : CZ →+ ℂ where
  toFun f := Finsupp.sum f.coeff fun z c => g z u * c
  map_zero' := by simp
  map_add' f f' := by
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _)

theorem pairHom_single (g : ℤ → Zq → ℂ) (u : Zq) (z : ℤ) (c : ℂ) :
    pairHom g u (AddMonoidAlgebra.single z c) = g z u * c := by
  show Finsupp.sum (AddMonoidAlgebra.single z c).coeff (fun z c => g z u * c) = _
  rw [AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (mul_zero _)

theorem norm_pairHom_le (g : ℤ → Zq → ℂ) (hg : ∀ z u, ‖g z u‖ ≤ 1) (u : Zq) (f : CZ) :
    ‖pairHom g u f‖ ≤ l1 f := by
  show ‖Finsupp.sum f.coeff fun z c => g z u * c‖ ≤ Finsupp.sum f.coeff fun _ c => ‖c‖
  unfold Finsupp.sum
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hg _ _)

/-- An expectation in terms of the twisted laws (Fourier inversion in the second coordinate). -/
theorem expect_eq {Ω : Type*} [Fintype Ω] (g : ℤ → Zq → ℂ) (X : Ω → ℤ) (U : Ω → Zq) :
    expect g X U
      = (1 / 3329 : ℂ) * ∑ a : Zq, ∑ u : Zq, ech (a * u) * pairHom g u (tlaw a X U) := by
  unfold expect tlaw
  simp only [map_sum, pairHom_single, Finset.mul_sum]
  rw [sum_rot3]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_comm]
  have h : ∀ u, ∑ a : Zq, 1 / 3329 * (ech (a * u)
        * (g (X ω) u * (ech (-(a * U ω)) / (Fintype.card Ω : ℂ))))
      = (1 / 3329 * (g (X ω) u / (Fintype.card Ω : ℂ))) * ∑ a : Zq, ech ((u - U ω) * a) := by
    intro u
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (u - U ω) * a = a * u + -(a * U ω) by ring, ech_add]
    ring
  simp only [h, sum_ech_mul, sub_eq_zero, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  ring

/-- Two laws that have close twisted laws give close expectations, for `|g| ≤ 1`. -/
theorem norm_expect_sub_le {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (g : ℤ → Zq → ℂ)
    (hg : ∀ z u, ‖g z u‖ ≤ 1) (X : Ω → ℤ) (U : Ω → Zq) (Y : Ω' → ℤ) (V : Ω' → Zq) :
    ‖expect g X U - expect g Y V‖ ≤ ∑ a : Zq, l1 (tlaw a X U - tlaw a Y V) := by
  rw [expect_eq, expect_eq]
  simp only [← mul_sub, ← Finset.sum_sub_distrib, ← map_sub]
  have hn : ‖(1 / 3329 : ℂ)‖ = 1 / 3329 := by
    rw [show (1 / 3329 : ℂ) = ((1 / 3329 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
  calc ‖(1 / 3329 : ℂ) * ∑ a : Zq, ∑ u : Zq,
          ech (a * u) * pairHom g u (tlaw a X U - tlaw a Y V)‖
      ≤ ‖(1 / 3329 : ℂ)‖ * ∑ a : Zq, ∑ u : Zq,
          ‖ech (a * u) * pairHom g u (tlaw a X U - tlaw a Y V)‖ := by
        rw [norm_mul]
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _)
    _ ≤ ‖(1 / 3329 : ℂ)‖ * ∑ a : Zq, ∑ u : Zq, l1 (tlaw a X U - tlaw a Y V) := by
        gcongr with a _ u _
        rw [norm_mul, norm_ech, one_mul]
        exact norm_pairHom_le g hg u _
    _ = ∑ a : Zq, l1 (tlaw a X U - tlaw a Y V) := by
        rw [hn, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        push_cast
        ring

/-- The expectation of `±1` according to a set `B` is `2 Pr[B] - 1`. -/
theorem expect_sign {Ω : Type*} [Fintype Ω] [Nonempty Ω] (B : ℤ → Zq → Bool) (X : Ω → ℤ)
    (U : Ω → Zq) :
    expect (fun z u => if B z u then (1 : ℂ) else -1) X U
      = 2 * ((prob Ω fun ω => B (X ω) (U ω) = true : ℚ) : ℂ) - 1 := by
  classical
  unfold expect prob
  have hc : (Fintype.card Ω : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcard := Finset.card_filter_add_card_filter_not (s := (univ : Finset Ω))
    (fun ω => B (X ω) (U ω) = true)
  rw [Finset.card_univ] at hcard
  have hcard' : ((univ.filter fun ω => B (X ω) (U ω) = true).card : ℂ)
      + ((univ.filter fun ω => ¬ (B (X ω) (U ω) = true)).card : ℂ) = (Fintype.card Ω : ℂ) := by
    exact_mod_cast hcard
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  simp only [nsmul_eq_mul, mul_one, mul_neg]
  push_cast
  have h1 : (1 : ℂ) = (((univ.filter fun ω => B (X ω) (U ω) = true).card : ℂ)
      + ((univ.filter fun ω => ¬ (B (X ω) (U ω) = true)).card : ℂ)) / (Fintype.card Ω : ℂ) := by
    rw [hcard', div_self hc]
  rw [h1]
  ring

/-- **Statistical distance from twisted laws**: if two pairs have close twisted laws, then
every set has close probabilities, `Pr[(X, U) ∈ B] - Pr[(Y, V) ∈ B] ≤ ½ Σ_a ‖X̃_a - Ỹ_a‖_1`. -/
theorem prob_sub_le {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] [Nonempty Ω] [Nonempty Ω']
    (B : ℤ → Zq → Bool) (X : Ω → ℤ) (U : Ω → Zq) (Y : Ω' → ℤ) (V : Ω' → Zq) :
    ((prob Ω fun ω => B (X ω) (U ω) = true : ℚ) : ℝ) - (prob Ω' fun ω => B (Y ω) (V ω) = true : ℚ)
      ≤ (1 / 2) * ∑ a : Zq, l1 (tlaw a X U - tlaw a Y V) := by
  have hg : ∀ z u, ‖(fun z u => if B z u then (1 : ℂ) else -1) z u‖ ≤ 1 := by
    intro z u
    by_cases h : B z u <;> simp [h]
  have key := norm_expect_sub_le _ hg X U Y V
  rw [expect_sign, expect_sign] at key
  have h2 : (2 * ((prob Ω fun ω => B (X ω) (U ω) = true : ℚ) : ℂ) - 1)
      - (2 * ((prob Ω' fun ω => B (Y ω) (V ω) = true : ℚ) : ℂ) - 1)
      = ((2 * (((prob Ω fun ω => B (X ω) (U ω) = true : ℚ) : ℝ)
        - ((prob Ω' fun ω => B (Y ω) (V ω) = true : ℚ) : ℝ)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h2, Complex.norm_real, Real.norm_eq_abs] at key
  have := (le_abs_self _).trans key
  linarith

end KyberCorrectness
