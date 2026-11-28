/-
  The weight count in the proof of Theorem 1 (paper, Section 3.5):
  `Σ_{w ∈ H^⊥, w ≠ 0} κ^wt(w)` is `0` when `r` has no zero slot, and
  `(1 + (q - 1) κ^(n/2))^(2k) - 1` when `r` has exactly one zero slot.
-/
import Mathlib
import KyberCorrectness.Lemma6

namespace KyberCorrectness

open Finset

open scoped Classical

/-! ### Even and odd parts -/

theorem weight_split (x : Rq) : weight x = weight (evenPart x) + weight (oddPart x) := by
  unfold weight
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, sum_fin256,
    Finset.sum_add_distrib]
  rfl

theorem interleave_split (x : Rq) : interleave (evenPart x) (oddPart x) = x := by
  apply ntt_bijective.1
  funext j
  show slotVal (interleave (evenPart x) (oddPart x)) j = slotVal x j
  rw [slotVal_interleave]
  rfl

/-- `R_q ≃ R'_q × R'_q`, `x ↦ (x^ev, x^od)`. -/
def splitEquiv : Rq ≃ Rq' × Rq' where
  toFun x := (evenPart x, oddPart x)
  invFun p := interleave p.1 p.2
  left_inv := interleave_split
  right_inv _ := Prod.ext (evenPart_interleave _ _) (oddPart_interleave _ _)

theorem mem_idealS_interleave (S : Finset (Fin 128)) (y z : Rq') :
    interleave y z ∈ idealS S ↔ y ∈ idealS' S ∧ z ∈ idealS' S := by
  simp only [idealS, idealS', Set.mem_ofPred_eq, slotVal_interleave, Prod.mk_eq_zero]
  constructor
  · intro h
    exact ⟨fun j hj => (h j hj).1, fun j hj => (h j hj).2⟩
  · intro h j hj
    exact ⟨h.1 j hj, h.2 j hj⟩

/-! ### The ideal `I_{{j}}` -/

theorem weight_smul_psi (j : Fin 128) (c : Zq) :
    weight (c • psi j) = if c = 0 then 0 else 128 := by
  by_cases hc : c = 0
  · subst hc
    rw [ite_eq_left rfl]
    simp [weight]
  · rw [ite_eq_right hc]
    have h : ∀ t ∈ (univ : Finset (Fin 128)), (c • psi j) t ≠ 0 := fun t _ => by
      rw [Pi.smul_apply, smul_eq_mul]
      exact mul_ne_zero hc (psi_ne_zero j t)
    unfold weight
    rw [Finset.filter_true_of_mem h, Finset.card_univ, Fintype.card_fin]

/-- `Σ_{y ∈ I'_{{j}}} κ^wt(y) = 1 + (q - 1) κ^(n/2)`. -/
theorem sum_idealS'_single (κ : ℝ) (j : Fin 128) :
    ∑ y : Rq', (if y ∈ idealS' {j} then κ ^ weight y else 0) = 1 + 3328 * κ ^ 128 := by
  rw [← Finset.sum_filter]
  have hset : univ.filter (fun y : Rq' => y ∈ idealS' {j})
      = univ.image (fun c : Zq => c • psi j) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      idealS'_singleton]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c, rfl⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c, rfl⟩
  rw [hset, Finset.sum_image]
  · simp only [weight_smul_psi]
    rw [← Finset.add_sum_erase univ _ (mem_univ (0 : Zq)), ite_eq_left rfl, pow_zero]
    have h2 : ∀ c ∈ univ.erase (0 : Zq), κ ^ (if c = 0 then 0 else 128) = κ ^ 128 :=
      fun c hc => by rw [ite_eq_right (Finset.ne_of_mem_erase hc)]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_erase_of_mem (mem_univ _),
      Finset.card_univ, ZMod.card, nsmul_eq_mul]
    norm_num
  · intro c _ c' _ h
    have h0 := congrFun h 0
    simp only [Pi.smul_apply, smul_eq_mul] at h0
    exact mul_right_cancel₀ (psi_ne_zero j 0) h0

/-- `Σ_{x ∈ I_{{j}}} κ^wt(x) = (1 + (q - 1) κ^(n/2))²`. -/
theorem sum_idealS_single (κ : ℝ) (j : Fin 128) :
    ∑ x : Rq, (if x ∈ idealS {j} then κ ^ weight x else 0) = (1 + 3328 * κ ^ 128) ^ 2 := by
  rw [← splitEquiv.symm.sum_comp, Fintype.sum_prod_type]
  have h : ∀ y z : Rq',
      (if splitEquiv.symm (y, z) ∈ idealS {j} then κ ^ weight (splitEquiv.symm (y, z)) else 0)
        = (if y ∈ idealS' {j} then κ ^ weight y else 0)
          * (if z ∈ idealS' {j} then κ ^ weight z else 0) := by
    intro y z
    show (if interleave y z ∈ idealS {j} then κ ^ weight (interleave y z) else 0) = _
    rw [weight_split, evenPart_interleave, oddPart_interleave, pow_add]
    by_cases hy : y ∈ idealS' {j} <;> by_cases hz : z ∈ idealS' {j} <;>
      simp [mem_idealS_interleave, hy, hz]
  simp only [h]
  rw [← Finset.sum_mul_sum, sum_idealS'_single, sq]

/-- `I_∅ = {0}`. -/
theorem mem_idealS_empty (x : Rq) : x ∈ idealS ∅ ↔ x = 0 := by
  constructor
  · intro hx
    apply ntt_bijective.1
    funext j
    show slotVal x j = slotVal 0 j
    rw [slotVal_zero]
    exact hx j (by simp)
  · rintro rfl j _
    exact slotVal_zero j

theorem sum_idealS_empty (κ : ℝ) :
    ∑ x : Rq, (if x ∈ idealS ∅ then κ ^ weight x else 0) = 1 := by
  simp [mem_idealS_empty, weight]

/-! ### The sum over `H^⊥` -/

/-- The weight of `w` is the sum of the weights of its components. -/
theorem wtI_eq {k : ℕ} (w : Fin k × Fin 256 → Zq) :
    wtI w = ∑ l, weight (fun j => w (l, j)) := by
  simp only [wtI, weight, Finset.card_filter]
  rw [Fintype.sum_prod_type]

/-- The summand `[x* ∈ I_S] κ^wt(x)`. -/
noncomputable def gW (S : Finset (Fin 128)) (κ : ℝ) (x : Rq) : ℝ :=
  if invol x ∈ idealS S then κ ^ weight x else 0

/-- The involution `x ↦ x*` as an equivalence. -/
def involEquiv : Rq ≃ Rq where
  toFun := invol
  invFun := invol
  left_inv := invol_invol
  right_inv := invol_invol

theorem sum_gW (S : Finset (Fin 128)) (κ : ℝ) :
    ∑ x : Rq, gW S κ x = ∑ x : Rq, (if x ∈ idealS S then κ ^ weight x else 0) := by
  refine Fintype.sum_equiv involEquiv _ _ (fun x => ?_)
  show gW S κ x = (if invol x ∈ idealS S then κ ^ weight (invol x) else 0)
  rw [weight_invol]
  rfl

/-- `Σ_{w ∈ H^⊥} κ^wt(w) = (Σ_{x ∈ I_{Z(r)}} κ^wt(x))^k`. -/
theorem sum_perpSet (P : Params) (rc : Fin P.k → Noise P.eta1) (κ : ℝ) :
    ∑ w ∈ perpSet P rc, κ ^ wtI w
      = (∑ x : Rq, (if x ∈ idealS (zeroSlots (fun l => noise (rc l)))
          then κ ^ weight x else 0)) ^ P.k := by
  set Z := zeroSlots (fun l => noise (rc l)) with hZ
  unfold perpSet
  rw [Finset.sum_filter]
  calc _ = ∑ w : Fin P.k × Fin 256 → Zq, ∏ l, gW Z κ (fun j => w (l, j)) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        unfold gW
        rw [Finset.prod_ite_zero]
        split_ifs with h1 h2 h2
        · rw [Finset.prod_pow_eq_pow_sum, wtI_eq]
        · exact absurd (fun l _ => (perp_matTHom _ w).1 h1 l) h2
        · exact absurd ((perp_matTHom _ w).2 fun l => h2 l (mem_univ l)) h1
        · rfl
    _ = ∑ v : Fin P.k → Rq, ∏ l, gW Z κ (v l) :=
        Fintype.sum_equiv (Equiv.curry (Fin P.k) (Fin 256) Zq) _ _ (fun _ => rfl)
    _ = ∏ _l : Fin P.k, ∑ x : Rq, gW Z κ x := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, sum_gW]

theorem wtI_zero {ι : Type*} [Fintype ι] : wtI (0 : ι → Zq) = 0 := by
  simp [wtI]

theorem sum_perpSet_erase (P : Params) (rc : Fin P.k → Noise P.eta1) (κ : ℝ) :
    ∑ w ∈ (perpSet P rc).erase 0, κ ^ wtI w
      = (∑ x : Rq, (if x ∈ idealS (zeroSlots (fun l => noise (rc l)))
          then κ ^ weight x else 0)) ^ P.k - 1 := by
  have h := Finset.add_sum_erase (perpSet P rc) (fun w => κ ^ wtI w) (zero_mem_perpSet P rc)
  rw [sum_perpSet] at h
  simp only [wtI_zero, pow_zero] at h
  linarith

/-- No zero slot: the sum over `H^⊥ \ {0}` is empty. -/
theorem sum_perpSet_erase_empty (P : Params) (rc : Fin P.k → Noise P.eta1) (κ : ℝ)
    (hZ : zeroSlots (fun l => noise (rc l)) = ∅) :
    ∑ w ∈ (perpSet P rc).erase 0, κ ^ wtI w = 0 := by
  rw [sum_perpSet_erase, hZ, sum_idealS_empty, one_pow, sub_self]

/-- One zero slot: the sum over `H^⊥ \ {0}` is `(1 + (q - 1) κ^(n/2))^(2k) - 1`. -/
theorem sum_perpSet_erase_single (P : Params) (rc : Fin P.k → Noise P.eta1) (κ : ℝ)
    (j : Fin 128) (hZ : zeroSlots (fun l => noise (rc l)) = {j}) :
    ∑ w ∈ (perpSet P rc).erase 0, κ ^ wtI w = (1 + 3328 * κ ^ 128) ^ (2 * P.k) - 1 := by
  rw [sum_perpSet_erase, hZ, sum_idealS_single, ← pow_mul]

end KyberCorrectness
