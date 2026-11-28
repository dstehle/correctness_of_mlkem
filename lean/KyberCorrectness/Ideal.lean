/-
  Equation (11) of the paper: averaged over `r`, the idealised model fails with probability at
  most `ε^ideal`. The proof relabels the coins of the model as those of `N^ideal`.
-/
import Mathlib
import KyberCorrectness.Lemma7

namespace KyberCorrectness

open Finset

/-! ### Probability facts -/

theorem prob_true {β : Type*} [Fintype β] [Nonempty β] : prob β (fun _ => True) = 1 := by
  unfold prob
  rw [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_univ, div_self]
  exact_mod_cast Fintype.card_ne_zero

theorem prob_fst {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (E : α → Prop)
    [DecidablePred E] : prob (α × β) (fun q => E q.1) = prob α E := by
  rw [prob_congr (fun q : α × β => E q.1) (fun q => E q.1 ∧ True) (fun _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩),
    prob_prod_and E (fun _ : β => True), prob_true, mul_one]

/-! ### Signs -/

/-- Negate a centred binomial sample according to the sign `subSign i j`. -/
def sgnCoins {η : ℕ} (i j : Fin 256) (c : Coins η) : Coins η :=
  if (j : ℕ) ≤ i then c else negCoins c

theorem sgnCoins_sgnCoins {η : ℕ} (i j : Fin 256) (c : Coins η) :
    sgnCoins i j (sgnCoins i j c) = c := by
  unfold sgnCoins
  split_ifs
  · rfl
  · exact negCoins.symm_apply_apply c

theorem cbd_sgnCoins {η : ℕ} (i j : Fin 256) (c : Coins η) :
    cbd (sgnCoins i j c) = subSign i j * cbd c := by
  unfold sgnCoins subSign
  split_ifs <;> simp [cbd_negCoins]

/-! ### The relabelling -/

/-- `(r, e) ↦ (±e_{l, i-j}, r_{l,j})_{(l,j)}`. -/
def psi1 (P : Params) (i : Fin 256) :
    (Fin P.k → Noise P.eta1) × (Fin P.k → Noise P.eta1)
      ≃ (Fin P.k × Fin 256 → Coins P.eta1 × Coins P.eta1) where
  toFun p τ := (sgnCoins i τ.2 (p.2 τ.1 (subFin i τ.2)), p.1 τ.1 τ.2)
  invFun er := (fun l j => (er (l, j)).2,
    fun l m => sgnCoins i (subFin i m) (er (l, subFin i m)).1)
  left_inv p := by
    obtain ⟨rc, e⟩ := p
    refine Prod.ext rfl ?_
    funext l m
    show sgnCoins i (subFin i m) (sgnCoins i (subFin i m) (e l (subFin i (subFin i m)))) = e l m
    rw [subFin_subFin, sgnCoins_sgnCoins]
  right_inv er := by
    funext τ
    obtain ⟨l, j⟩ := τ
    show (sgnCoins i j (sgnCoins i (subFin i (subFin i j)) (er (l, subFin i (subFin i j))).1),
      (er (l, j)).2) = er (l, j)
    rw [subFin_subFin, sgnCoins_sgnCoins]

/-- `(x, s, e_1) ↦ (±s, e_1, x + e_1)`. -/
def psi2 (P : Params) (i j : Fin 256) :
    Zq × (Coins P.eta1 × Coins P.eta2) ≃ Coins P.eta1 × Coins P.eta2 × Zq where
  toFun w := (sgnCoins i j w.2.1, w.2.2, w.1 + ((cbd w.2.2 : ℤ) : Zq))
  invFun v := (v.2.2 - ((cbd v.2.1 : ℤ) : Zq), sgnCoins i j v.1, v.2.1)
  left_inv w := by
    obtain ⟨x, s, e1⟩ := w
    simp only [sgnCoins_sgnCoins, add_sub_cancel_right]
  right_inv v := by
    obtain ⟨S, E', X⟩ := v
    simp only [sgnCoins_sgnCoins, sub_add_cancel]

/-- The coins of `N^ideal`, indexed by `(l, j)`. -/
abbrev MCoins (P : Params) :=
  (Fin P.k × Fin 256 → Coins P.eta1 × Coins P.eta1) ×
    (Fin P.k × Fin 256 → Coins P.eta1 × Coins P.eta2 × Zq) × Coins P.eta2 × Zq

/-- `N^ideal` on `MCoins`. -/
def nM (P : Params) (m : MCoins P) : ℤ :=
  (∑ τ, cbd (m.1 τ).1 * cbd (m.1 τ).2)
    - (∑ τ, cbd (m.2.1 τ).1 * (cbd (m.2.1 τ).2.1 + cerr P.du (m.2.1 τ).2.2.val))
    + cbd m.2.2.1

/-- Reindexing `(l, j) ↦ t`. -/
def reidx (P : Params) : MCoins P ≃ IdealCoins P where
  toFun m := (fun t => m.1 (finProdFinEquiv.symm t), fun t => m.2.1 (finProdFinEquiv.symm t),
    m.2.2)
  invFun ω := (fun τ => ω.1 (finProdFinEquiv τ), fun τ => ω.2.1 (finProdFinEquiv τ), ω.2.2)
  left_inv m := by
    obtain ⟨a, c, d⟩ := m
    simp only [Equiv.symm_apply_apply]
  right_inv ω := by
    obtain ⟨a, c, d⟩ := ω
    simp only [Equiv.apply_symm_apply]

theorem nIdeal_reidx (P : Params) (m : MCoins P) : nIdeal P (reidx P m) = nM P m := by
  simp only [nIdeal, nM, reidx, Equiv.coe_fn_mk]
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun τ => cbd (m.1 τ).1 * cbd (m.1 τ).2),
    Equiv.sum_comp finProdFinEquiv.symm
      (fun τ => cbd (m.2.1 τ).1 * (cbd (m.2.1 τ).2.1 + cerr P.du (m.2.1 τ).2.2.val))]

/-- The relabelling of the model's coins, together with `r`, as the coins of `N^ideal` and the
unused coefficients of `e_2`. -/
def Phi (P : Params) (i : Fin 256) (b : ℕ) :
    (Fin P.k → Noise P.eta1) × ModelCoins P
      ≃ MCoins P × ({j : Fin 256 // j ≠ i} → Coins P.eta2) where
  toFun p := ((psi1 P i (p.1, p.2.2.1.1),
      Equiv.piCongrRight (fun τ : Fin P.k × Fin 256 => psi2 P i τ.2) p.2.2.2,
      p.2.2.1.2 i, p.2.1 + ((1665 * b : ℕ) : Zq)),
    fun j => p.2.2.1.2 j)
  invFun q := (((psi1 P i).symm q.1.1).1,
    (q.1.2.2.2 - ((1665 * b : ℕ) : Zq),
      ((((psi1 P i).symm q.1.1).2, fun j => if h : j = i then q.1.2.2.1 else q.2 ⟨j, h⟩),
        (Equiv.piCongrRight (fun τ : Fin P.k × Fin 256 => psi2 P i τ.2)).symm q.1.2.1)))
  left_inv p := by
    obtain ⟨rc, V, ⟨e, e2⟩, w⟩ := p
    have h1 := (psi1 P i).symm_apply_apply (rc, e)
    have h2 := (Equiv.piCongrRight (fun τ : Fin P.k × Fin 256 => psi2 P i τ.2)).symm_apply_apply w
    have h3 : (fun j => if h : j = i then e2 i else e2 j) = e2 := by
      funext j
      split_ifs with h
      · subst h
        rfl
      · rfl
    simp only [h1, h2, h3, add_sub_cancel_right]
  right_inv q := by
    obtain ⟨⟨er, sx, E2, C⟩, ex⟩ := q
    have h1 : psi1 P i (((psi1 P i).symm er).1, ((psi1 P i).symm er).2) = er :=
      (psi1 P i).apply_symm_apply er
    have h2 := (Equiv.piCongrRight (fun τ : Fin P.k × Fin 256 => psi2 P i τ.2)).apply_symm_apply sx
    have h5 : (fun j : {j : Fin 256 // j ≠ i} =>
        if h : (j : Fin 256) = i then E2 else ex ⟨j, h⟩) = ex :=
      funext fun j => dite_eq_right j.2
    simp only [h1, h2, h5, sub_add_cancel, ↓reduceDIte]

theorem nM_Phi (P : Params) (i : Fin 256) (b : ℕ) (rc : Fin P.k → Noise P.eta1) (V : Zq)
    (e : Fin P.k → Noise P.eta1) (e2 : Noise P.eta2)
    (w : Fin P.k × Fin 256 → Zq × SummandCoins P) :
    nM P (Phi P i b (rc, V, (e, e2), w)).1 = modelX P rc i (V, (e, e2), w) := by
  simp only [Phi, Equiv.coe_fn_mk, nM, modelX, hX, sumX, innerZ_apply_eq, noiseZ, psi1, psi2,
    Equiv.piCongrRight_apply, Pi.map_apply, cbd_sgnCoins, val_add_intCast, Fintype.sum_prod_type,
    Finset.sum_neg_distrib]
  ring

/-! ### Equation (11) -/

instance instFintypeRModel (P : Params) : Fintype ((Fin P.k → Noise P.eta1) × ModelCoins P) :=
  instFintypeProd _ _

/-- The event of `ε^ideal`. -/
def idealBad (P : Params) (ω : IdealCoins P) : Bool :=
  !inD 1 (nIdeal P ω + cerr P.dv ω.2.2.2.val)

theorem epsIdeal_eq (P : Params) :
    epsIdeal P = prob (IdealCoins P) (fun ω => idealBad P ω = true) :=
  prob_congr _ _ fun ω => by simp [idealBad]

theorem shift_cerr (d : ℕ) (V : Zq) (b : ℕ) (_hb : b ≤ 1) :
    cerr d (V + ((1665 * b : ℕ) : Zq)).val = cerr d (1665 * b + V.val) := by
  rw [← cerr_mod d (1665 * b + V.val), ZMod.val_add, ZMod.val_natCast]
  have := ZMod.val_lt V
  rw [show (V.val + 1665 * b % 3329) % 3329 = (1665 * b + V.val) % q by simp only [q]; omega]

theorem inD_of_inD_one (b : ℕ) (hb : b ≤ 1) (y : ℤ) (h : inD 1 y = true) : inD b y = true := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with rfl | rfl
  · simp [inD] at h ⊢
    omega
  · exact h

theorem model_imp (P : Params) (i : Fin 256) (b : ℕ) (hb : b ≤ 1)
    (p : (Fin P.k → Noise P.eta1) × ModelCoins P)
    (h : bad P b (modelX P p.1 i p.2) (modelU P p.2).val = true) :
    idealBad P (reidx P (Phi P i b p).1) = true := by
  obtain ⟨rc, V, ⟨e, e2⟩, w⟩ := p
  have key : ∀ y : ℤ, (!inD b y) = true → (!inD 1 y) = true := by
    intro y hy
    cases h1 : inD 1 y
    · rfl
    · rw [inD_of_inD_one b hb y h1] at hy
      simp at hy
  have hy : nIdeal P (reidx P (Phi P i b (rc, V, (e, e2), w)).1)
        + cerr P.dv (reidx P (Phi P i b (rc, V, (e, e2), w)).1).2.2.2.val
      = modelX P rc i (V, (e, e2), w) + cerr P.dv (1665 * b + V.val) := by
    rw [nIdeal_reidx, nM_Phi,
      show (reidx P (Phi P i b (rc, V, (e, e2), w)).1).2.2.2 = V + ((1665 * b : ℕ) : Zq) from rfl,
      shift_cerr _ _ _ hb]
  unfold idealBad
  rw [hy]
  exact key _ h

/-- **Equation (11)**: averaged over `r`, the model fails with probability at most `ε^ideal`. -/
theorem model_avg_le (P : Params) (i : Fin 256) (b : Fin 2) :
    (∑ rc : Fin P.k → Noise P.eta1, prob (ModelCoins P)
        (fun ω => bad P (b : ℕ) (modelX P rc i ω) (modelU P ω).val = true))
      / (Fintype.card (Fin P.k → Noise P.eta1) : ℚ) ≤ epsIdeal P := by
  have hb : (b : ℕ) ≤ 1 := Nat.lt_succ_iff.1 b.isLt
  rw [← prob_prod' (fun (rc : Fin P.k → Noise P.eta1) (ω : ModelCoins P) =>
    bad P (b : ℕ) (modelX P rc i ω) (modelU P ω).val = true)]
  have e1 := prob_equiv (Phi P i b)
    (fun q : MCoins P × ({j : Fin 256 // j ≠ i} → Coins P.eta2) => idealBad P (reidx P q.1) = true)
  have e2 := prob_fst (β := {j : Fin 256 // j ≠ i} → Coins P.eta2)
    (fun m : MCoins P => idealBad P (reidx P m) = true)
  have e3 := prob_equiv (reidx P) (fun ω => idealBad P ω = true)
  rw [epsIdeal_eq, e3, ← e2, e1]
  exact prob_mono _ _ fun p hp => model_imp P i b hb p hp

end KyberCorrectness
