/-
  Laws of integer-valued random variables as counting polynomials in `ℕ[ℤ]`, for the exact
  computation of `ε^ideal` (Theorem 2). Independent sums multiply.
-/
import Mathlib
import KyberCorrectness.Chernoff

namespace KyberCorrectness

open Finset

/-- Finitely supported functions `ℤ → ℕ`, with convolution as product. -/
abbrev NZ := AddMonoidAlgebra ℕ ℤ

/-- The counting law `Σ_ω δ_{X(ω)}` of `X : Ω → ℤ`. -/
noncomputable def cnt {Ω : Type*} [Fintype Ω] (X : Ω → ℤ) : NZ :=
  ∑ ω, AddMonoidAlgebra.single (X ω) 1

/-- Counting laws of independent sums multiply. -/
theorem cnt_prod {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] (X₁ : Ω₁ → ℤ) (X₂ : Ω₂ → ℤ) :
    cnt (fun ω : Ω₁ × Ω₂ => X₁ ω.1 + X₂ ω.2) = cnt X₁ * cnt X₂ := by
  unfold cnt
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω₁ _ => Finset.sum_congr rfl fun ω₂ _ => ?_
  rw [AddMonoidAlgebra.single_mul_single, mul_one]

/-- Counting laws of independent sums multiply, for a family indexed by a finite type. -/
theorem cnt_pi {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : ι → Ω → ℤ) :
    cnt (fun ω : ι → Ω => ∑ t, X t (ω t)) = ∏ t, cnt (X t) := by
  unfold cnt
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [AddMonoidAlgebra.prod_single, Finset.prod_const_one]

/-- The law of a relabelled variable. -/
theorem cnt_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω' ≃ Ω) (X : Ω → ℤ) :
    cnt X = cnt (fun ω => X (e ω)) := by
  unfold cnt
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

/-- The coefficients of the counting law count the outcomes. -/
theorem cnt_coeff {Ω : Type*} [Fintype Ω] (X : Ω → ℤ) (z : ℤ) :
    (cnt X).coeff z = (univ.filter fun ω => X ω = z).card := by
  classical
  unfold cnt
  rw [Finset.card_filter]
  induction (univ : Finset Ω) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      ih, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- The law of a centred binomial sample. -/
theorem cnt_cbd (η : ℕ) :
    cnt (@cbd η)
      = ∑ e ∈ Icc (-(η : ℤ)) η, AddMonoidAlgebra.single e (cbdCount η e) := by
  unfold cnt
  have hmap : ∀ c ∈ (univ : Finset (Coins η)), cbd c ∈ Icc (-(η : ℤ)) η := fun c _ =>
    Finset.mem_Icc.2 (abs_le.1 (cbd_abs_le c))
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.1 hc).2], Finset.sum_const,
    card_cbd_eq]
  generalize cbdCount η e = m
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul, ih, ← AddMonoidAlgebra.single_add]

/-- `E R` for one coordinate of `N^ideal`. -/
def fER (P : Params) (c : Coins P.eta1 × Coins P.eta1) : ℤ := cbd c.1 * cbd c.2

/-- `-S (E' + C)` for one coordinate of `N^ideal`. -/
def fSEC (P : Params) (c : Coins P.eta1 × Coins P.eta2 × Zq) : ℤ :=
  -(cbd c.1 * (cbd c.2.1 + cerr P.du c.2.2.val))

/-- **The law of `N^ideal + C`** (Equations (7) and (8)): a product of powers of explicit laws. -/
theorem cnt_nIdeal (P : Params) :
    cnt (fun ω : (Fin (P.k * 256) → Coins P.eta1 × Coins P.eta1) ×
        (Fin (P.k * 256) → Coins P.eta1 × Coins P.eta2 × Zq) × Coins P.eta2 × Zq =>
          nIdeal P ω + cerr P.dv ω.2.2.2.val)
      = cnt (fER P) ^ (P.k * 256) * (cnt (fSEC P) ^ (P.k * 256)
          * (cnt (@cbd P.eta2) * cnt (fun c : Zq => cerr P.dv c.val))) := by
  have hfun : (fun ω : (Fin (P.k * 256) → Coins P.eta1 × Coins P.eta1) ×
        (Fin (P.k * 256) → Coins P.eta1 × Coins P.eta2 × Zq) × Coins P.eta2 × Zq =>
          nIdeal P ω + cerr P.dv ω.2.2.2.val)
      = fun ω => (∑ t, fER P (ω.1 t))
          + ((∑ t, fSEC P (ω.2.1 t)) + (cbd ω.2.2.1 + cerr P.dv ω.2.2.2.val)) := by
    funext ω
    simp only [nIdeal, fER, fSEC, Finset.sum_neg_distrib]
    ring
  rw [hfun,
    cnt_prod (fun a : Fin (P.k * 256) → Coins P.eta1 × Coins P.eta1 => ∑ t, fER P (a t))
      (fun b : (Fin (P.k * 256) → Coins P.eta1 × Coins P.eta2 × Zq) × Coins P.eta2 × Zq =>
        (∑ t, fSEC P (b.1 t)) + (cbd b.2.1 + cerr P.dv b.2.2.val)),
    cnt_prod (fun b : Fin (P.k * 256) → Coins P.eta1 × Coins P.eta2 × Zq => ∑ t, fSEC P (b t))
      (fun b : Coins P.eta2 × Zq => cbd b.1 + cerr P.dv b.2.val),
    cnt_prod (@cbd P.eta2) (fun c : Zq => cerr P.dv c.val),
    cnt_pi (fun (_ : Fin (P.k * 256)) (c : Coins P.eta1 × Coins P.eta1) => fER P c),
    cnt_pi (fun (_ : Fin (P.k * 256)) (c : Coins P.eta1 × Coins P.eta2 × Zq) => fSEC P c),
    Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A probability read from the counting law. -/
theorem card_filter_eq_coeff {Ω : Type*} [Fintype Ω] (X : Ω → ℤ) (B : ℤ → Prop)
    [DecidablePred B] (s : Finset ℤ) (hs : ∀ ω, X ω ∈ s) :
    (univ.filter fun ω => B (X ω)).card
      = ∑ z ∈ s, if B z then (cnt X).coeff z else 0 := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (fun ω _ => hs ω)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [cnt_coeff]
  split_ifs with h
  · congr 1
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h2 => h2.2
    · exact fun h2 => ⟨h2 ▸ h, h2⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ω hω h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    exact h (h2 ▸ hω)

end KyberCorrectness
