/-
  `ε^ideal` as an explicit ratio of natural numbers computed by `EpsDefs.lean`.
-/
import Mathlib
import KyberCorrectness.EpsBridge

namespace KyberCorrectness

namespace Eps

open Finset Polynomial

/-! ### Instances -/

theorem lawP_inst {Ω : Type*} (i₁ i₂ : Fintype Ω) (V : Ω → ℤ) (o : ℕ) :
    @lawP Ω i₁ V o = @lawP Ω i₂ V o := by
  rw [Subsingleton.elim i₁ i₂]

theorem card_inst {Ω : Type*} (i₁ i₂ : Fintype Ω) : @Fintype.card Ω i₁ = @Fintype.card Ω i₂ := by
  rw [Subsingleton.elim i₁ i₂]

/-! ### Bounds -/

theorem cerr_mem (d m : ℕ) (hm : maxErr d ≤ m) (n : ℕ) : cerr d n ∈ Icc (-(m : ℤ)) m := by
  have h1 := cerr_le_maxErr d n
  have h2 : ((cerr d n).natAbs : ℤ) ≤ m := by exact_mod_cast h1.trans hm
  rw [Int.natCast_natAbs] at h2
  exact Finset.mem_Icc.2 (abs_le.1 h2)

theorem cbd_mem {η : ℕ} (c : Coins η) : cbd c ∈ Icc (-(η : ℤ)) η :=
  Finset.mem_Icc.2 (abs_le.1 (cbd_abs_le c))

theorem sum_ge {Ω : Type*} (n o : ℕ) (V : Ω → ℤ) (h : ∀ x, -(o : ℤ) ≤ V x) (ω : Fin n → Ω) :
    -((n * o : ℕ) : ℤ) ≤ ∑ t, V (ω t) := by
  have h1 : ∑ _t : Fin n, (-(o : ℤ)) ≤ ∑ t, V (ω t) := Finset.sum_le_sum fun t _ => h (ω t)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  push_cast
  linarith

theorem fER_ge (P : Params) (c : Coins P.eta1 × Coins P.eta1) :
    -((P.eta1 * P.eta1 : ℕ) : ℤ) ≤ fER P c := by
  have a := cbd_abs_le c.1
  have b := cbd_abs_le c.2
  have h : |fER P c| ≤ (P.eta1 : ℤ) * P.eta1 := by
    unfold fER
    rw [abs_mul]
    exact mul_le_mul a b (abs_nonneg _) (by positivity)
  push_cast
  linarith [neg_abs_le (fER P c)]

theorem fSEC_ge (P : Params) (D : Data) (hmu : maxErr P.du ≤ D.mu)
    (c : Coins P.eta1 × Coins P.eta2 × Zq) : -((oSEC P D : ℕ) : ℤ) ≤ fSEC P c := by
  have a := cbd_abs_le c.1
  have b := cbd_abs_le c.2.1
  have e := abs_le.2 (Finset.mem_Icc.1 (cerr_mem P.du D.mu hmu c.2.2.val))
  have h2 : |cbd c.2.1 + cerr P.du c.2.2.val| ≤ (P.eta2 : ℤ) + D.mu :=
    (abs_add_le _ _).trans (add_le_add b e)
  have h : |fSEC P c| ≤ (P.eta1 : ℤ) * (P.eta2 + D.mu) := by
    unfold fSEC
    rw [abs_neg, abs_mul]
    exact mul_le_mul a h2 (abs_nonneg _) (by positivity)
  unfold oSEC
  push_cast
  linarith [neg_abs_le (fSEC P c)]

/-! ### The laws of the summands, evaluated -/

theorem card_cerr (d : ℕ) (v : ℤ) :
    (univ.filter fun x : Zq => cerr d x.val = v).card = errCount d v := by
  have h1 : ∀ n : ℕ, ((List.range n).filter (fun x => cerr d x == v)).length
      = ∑ i ∈ range n, if cerr d i = v then 1 else 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.sum_range_succ]
      by_cases h : cerr d n = v <;> simp [h]
  unfold errCount
  rw [h1, Finset.card_filter, show q = 3329 from rfl]
  exact Fin.sum_univ_eq_sum_range (fun i => if cerr d i = v then 1 else 0) 3329

theorem eval_lawP_cbd (η w : ℕ) : (lawP (@cbd η) η).eval (2 ^ w) = packCbd η w := by
  unfold lawP packCbd
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_pow, Polynomial.eval_X]
  rw [sum_fiber (@cbd η) (Icc (-(η : ℤ)) η) cbd_mem (fun y => (2 ^ w) ^ (y + (η : ℤ)).toNat)]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [card_cbd_eq, smul_eq_mul, Nat.shiftLeft_eq, ← pow_mul]

theorem eval_lawP_ER (P : Params) (w : ℕ) :
    (lawP (fER P) (P.eta1 * P.eta1)).eval (2 ^ w) = packER P.eta1 w := by
  unfold lawP packER
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_pow, Polynomial.eval_X, fER, Fintype.sum_prod_type]
  have h1 : ∀ c1 : Coins P.eta1, ∑ c2 : Coins P.eta1,
      (2 ^ w) ^ (cbd c1 * cbd c2 + ((P.eta1 * P.eta1 : ℕ) : ℤ)).toNat
      = ∑ r ∈ Icc (-(P.eta1 : ℤ)) P.eta1, cbdCount P.eta1 r
          • (2 ^ w) ^ (cbd c1 * r + ((P.eta1 * P.eta1 : ℕ) : ℤ)).toNat := fun c1 => by
    rw [sum_fiber (@cbd P.eta1) _ cbd_mem
      (fun r => (2 ^ w) ^ (cbd c1 * r + ((P.eta1 * P.eta1 : ℕ) : ℤ)).toNat)]
    exact Finset.sum_congr rfl fun r _ => by rw [card_cbd_eq]
  simp only [h1]
  rw [sum_fiber (@cbd P.eta1) _ cbd_mem (fun e => ∑ r ∈ Icc (-(P.eta1 : ℤ)) P.eta1,
    cbdCount P.eta1 r • (2 ^ w) ^ (e * r + ((P.eta1 * P.eta1 : ℕ) : ℤ)).toNat)]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [card_cbd_eq, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [smul_eq_mul, smul_eq_mul, Nat.shiftLeft_eq, ← pow_mul]

theorem eval_lawP_SEC (P : Params) (D : Data) (hmu : maxErr P.du ≤ D.mu) (w : ℕ) :
    (lawP (fSEC P) (oSEC P D)).eval (2 ^ w) = packSEC P D.mu (oSEC P D) w := by
  unfold lawP packSEC
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_pow, Polynomial.eval_X, fSEC, Fintype.sum_prod_type]
  have hx : ∀ (c1 : Coins P.eta1) (c2 : Coins P.eta2), ∑ x : Zq,
      (2 ^ w) ^ (-(cbd c1 * (cbd c2 + cerr P.du x.val)) + ((oSEC P D : ℕ) : ℤ)).toNat
      = ∑ v ∈ Icc (-(D.mu : ℤ)) D.mu, errCount P.du v
          • (2 ^ w) ^ (-(cbd c1 * (cbd c2 + v)) + ((oSEC P D : ℕ) : ℤ)).toNat := fun c1 c2 => by
    rw [sum_fiber (fun x : Zq => cerr P.du x.val) _ (fun x => cerr_mem P.du D.mu hmu x.val)
      (fun v => (2 ^ w) ^ (-(cbd c1 * (cbd c2 + v)) + ((oSEC P D : ℕ) : ℤ)).toNat)]
    exact Finset.sum_congr rfl fun v _ => by rw [card_cerr]
  simp only [hx]
  have he : ∀ c1 : Coins P.eta1, ∑ c2 : Coins P.eta2, ∑ v ∈ Icc (-(D.mu : ℤ)) D.mu,
      errCount P.du v • (2 ^ w) ^ (-(cbd c1 * (cbd c2 + v)) + ((oSEC P D : ℕ) : ℤ)).toNat
      = ∑ e ∈ Icc (-(P.eta2 : ℤ)) P.eta2, cbdCount P.eta2 e • ∑ v ∈ Icc (-(D.mu : ℤ)) D.mu,
          errCount P.du v • (2 ^ w) ^ (-(cbd c1 * (e + v)) + ((oSEC P D : ℕ) : ℤ)).toNat :=
    fun c1 => by
      rw [sum_fiber (@cbd P.eta2) _ cbd_mem (fun e => ∑ v ∈ Icc (-(D.mu : ℤ)) D.mu,
        errCount P.du v • (2 ^ w) ^ (-(cbd c1 * (e + v)) + ((oSEC P D : ℕ) : ℤ)).toNat)]
      exact Finset.sum_congr rfl fun e _ => by rw [card_cbd_eq]
  simp only [he]
  rw [sum_fiber (@cbd P.eta1) _ cbd_mem (fun s => ∑ e ∈ Icc (-(P.eta2 : ℤ)) P.eta2,
    cbdCount P.eta2 e • ∑ v ∈ Icc (-(D.mu : ℤ)) D.mu,
      errCount P.du v • (2 ^ w) ^ (-(s * (e + v)) + ((oSEC P D : ℕ) : ℤ)).toNat)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [card_cbd_eq, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, Nat.shiftLeft_eq, ← pow_mul]
  ring

theorem eval_lawP_chi (d m : ℕ) (hm : maxErr d ≤ m) (w : ℕ) :
    (lawP (fun x : Zq => cerr d x.val) m).eval (2 ^ w) = packChi d m w := by
  unfold lawP packChi
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_pow, Polynomial.eval_X]
  rw [sum_fiber (fun x : Zq => cerr d x.val) _ (fun x => cerr_mem d m hm x.val)
    (fun v => (2 ^ w) ^ (v + (m : ℤ)).toNat)]
  exact Finset.sum_congr rfl fun v _ => by
    rw [card_cerr, smul_eq_mul, Nat.shiftLeft_eq, ← pow_mul]

/-! ### The law of `N^ideal + C` -/

/-- `N^ideal + C` on the coins of the idealised model. -/
def Y (P : Params) (ω : IdealCoins P) : ℤ := nIdeal P ω + cerr P.dv ω.2.2.2.val

theorem Y_eq (P : Params) (ω : IdealCoins P) :
    Y P ω = (∑ t, fER P (ω.1 t)) + ((∑ t, fSEC P (ω.2.1 t)) + (cbd ω.2.2.1 + cerr P.dv ω.2.2.2.val)) := by
  simp only [Y, nIdeal, fER, fSEC, Finset.sum_neg_distrib]
  ring

theorem Y_ge (P : Params) (D : Data) (hmu : maxErr P.du ≤ D.mu) (hmv : maxErr P.dv ≤ D.mv)
    (ω : IdealCoins P) : -((oT P D : ℕ) : ℤ) ≤ Y P ω := by
  rw [Y_eq]
  have h1 := sum_ge (P.k * 256) _ (fER P) (fER_ge P) ω.1
  have h2 := sum_ge (P.k * 256) _ (fSEC P) (fSEC_ge P D hmu) ω.2.1
  have h3 := (Finset.mem_Icc.1 (cbd_mem ω.2.2.1)).1
  have h4 := (Finset.mem_Icc.1 (cerr_mem P.dv D.mv hmv ω.2.2.2.val)).1
  unfold oT
  push_cast at h1 h2 ⊢
  linarith

theorem lawP_Y (P : Params) (D : Data) (hmu : maxErr P.du ≤ D.mu) (hmv : maxErr P.dv ≤ D.mv) :
    lawP (Y P) (oT P D)
      = lawP (fER P) (P.eta1 * P.eta1) ^ (P.k * 256) * (lawP (fSEC P) (oSEC P D) ^ (P.k * 256)
          * (lawP (@cbd P.eta2) P.eta2 * lawP (fun x : Zq => cerr P.dv x.val) D.mv)) := by
  have hfun : Y P = fun ω : IdealCoins P => (∑ t, fER P (ω.1 t))
      + ((∑ t, fSEC P (ω.2.1 t)) + (cbd ω.2.2.1 + cerr P.dv ω.2.2.2.val)) := funext (Y_eq P)
  rw [hfun, lawP_inst _ (instFintypeProd (Fin (P.k * 256) → Coins P.eta1 × Coins P.eta1)
    ((Fin (P.k * 256) → Coins P.eta1 × Coins P.eta2 × Zq) × Coins P.eta2 × Zq))]
  unfold oT
  rw [lawP_add (fun a : Fin (P.k * 256) → Coins P.eta1 × Coins P.eta1 => ∑ t, fER P (a t))
      (fun b : (Fin (P.k * 256) → Coins P.eta1 × Coins P.eta2 × Zq) × Coins P.eta2 × Zq =>
        (∑ t, fSEC P (b.1 t)) + (cbd b.2.1 + cerr P.dv b.2.2.val))
      (P.k * 256 * (P.eta1 * P.eta1)) (P.k * 256 * oSEC P D + (P.eta2 + D.mv))
      (sum_ge (P.k * 256) _ (fER P) (fER_ge P))
      (fun b => by
        have h2 := sum_ge (P.k * 256) _ (fSEC P) (fSEC_ge P D hmu) b.1
        have h3 := (Finset.mem_Icc.1 (cbd_mem b.2.1)).1
        have h4 := (Finset.mem_Icc.1 (cerr_mem P.dv D.mv hmv b.2.2.val)).1
        push_cast at h2 ⊢
        linarith),
    lawP_add (fun b : Fin (P.k * 256) → Coins P.eta1 × Coins P.eta2 × Zq => ∑ t, fSEC P (b t))
      (fun b : Coins P.eta2 × Zq => cbd b.1 + cerr P.dv b.2.val)
      (P.k * 256 * oSEC P D) (P.eta2 + D.mv)
      (sum_ge (P.k * 256) _ (fSEC P) (fSEC_ge P D hmu))
      (fun b => by
        have h3 := (Finset.mem_Icc.1 (cbd_mem b.1)).1
        have h4 := (Finset.mem_Icc.1 (cerr_mem P.dv D.mv hmv b.2.val)).1
        push_cast
        linarith),
    lawP_add (@cbd P.eta2) (fun x : Zq => cerr P.dv x.val) P.eta2 D.mv
      (fun c => (Finset.mem_Icc.1 (cbd_mem c)).1)
      (fun x => (Finset.mem_Icc.1 (cerr_mem P.dv D.mv hmv x.val)).1),
    lawP_pi (P.k * 256) (fER P) _ (fER_ge P),
    lawP_pi (P.k * 256) (fSEC P) _ (fSEC_ge P D hmu)]

theorem eval_lawP_Y (P : Params) (D : Data) (hmu : maxErr P.du ≤ D.mu)
    (hmv : maxErr P.dv ≤ D.mv) : (lawP (Y P) (oT P D)).eval (2 ^ D.w) = packN P D := by
  rw [lawP_Y P D hmu hmv]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow]
  rw [eval_lawP_ER, eval_lawP_SEC P D hmu, eval_lawP_cbd, eval_lawP_chi _ _ hmv]
  rfl

/-! ### `ε^ideal` -/

theorem card_IdealCoins (P : Params) : Fintype.card (IdealCoins P) = total P := by
  rw [card_inst _ (instFintypeProd (Fin (P.k * 256) → Coins P.eta1 × Coins P.eta1)
    ((Fin (P.k * 256) → Coins P.eta1 × Coins P.eta2 × Zq) × Coins P.eta2 × Zq))]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ZMod.card]
  unfold total
  ring

theorem cntLe_eq (P : Params) (D : Data) (hmu : maxErr P.du ≤ D.mu) (hmv : maxErr P.dv ≤ D.mv)
    (hw : total P < 2 ^ D.w) (hw0 : 0 < D.w) (z : ℤ) (hz : -((oT P D : ℕ) : ℤ) ≤ z) :
    (univ.filter fun ω : IdealCoins P => Y P ω ≤ z).card = cntLe P D z := by
  unfold cntLe
  rw [card_le_eq_coeff (Y P) (oT P D) (Y_ge P D hmu hmv) z hz (z + (oT P D : ℤ)).toNat le_rfl,
    coeff_mul_geomP _ _ _ le_rfl, Nat.one_shiftLeft, pow_mul]
  generalize (z + (oT P D : ℤ)).toNat = m
  have hp1 : (lawP (Y P) (oT P D)).eval 1 = total P := by rw [lawP_eval_one, card_IdealCoins]
  have hlt : (lawP (Y P) (oT P D)).eval 1 < 2 ^ D.w := by rw [hp1]; exact hw
  have hcoef : ∀ i, (lawP (Y P) (oT P D)).coeff i < 2 ^ D.w := fun i =>
    lt_of_le_of_lt (coeff_le_eval_one _ i) hlt
  have hlow : (lowP (lawP (Y P) (oT P D)) m * geomP m).coeff m
      = ∑ i ∈ range (m + 1), (lawP (Y P) (oT P D)).coeff i := by
    rw [coeff_mul_geomP _ _ _ le_rfl]
    exact Finset.sum_congr rfl fun i hi =>
      lowP_coeff _ m i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  have hle : (lowP (lawP (Y P) (oT P D)) m).eval 1 ≤ (lawP (Y P) (oT P D)).eval 1 := by
    rw [lowP_eval]
    simp only [one_pow, mul_one]
    exact sum_range_coeff_le _ (m + 1)
  have hc : ∀ i, (lowP (lawP (Y P) (oT P D)) m * geomP m).coeff i < 2 ^ D.w := fun i =>
    lt_of_le_of_lt (coeff_mul_geomP_le _ _ _) (lt_of_le_of_lt hle hlt)
  rw [← hlow, ← digit_eval _ D.w _ hc, Polynomial.eval_mul, geomP_eval _ _ hw0, lowP_eval,
    ← eval_mod _ (2 ^ D.w) hcoef (m + 1), eval_lawP_Y P D hmu hmv]

theorem inD_one_false (y : ℤ) : inD 1 y = false ↔ y ≤ -833 ∨ ¬ y ≤ 831 := by
  unfold inD
  simp only [one_ne_zero, ↓reduceIte, decide_eq_false_iff_not, not_and, not_le]
  omega

/-- **`ε^ideal` as a ratio of natural numbers** computed by the kernel. -/
theorem epsIdeal_eq (P : Params) (D : Data) (hmu : maxErr P.du ≤ D.mu)
    (hmv : maxErr P.dv ≤ D.mv) (hw : total P < 2 ^ D.w) (hw0 : 0 < D.w)
    (hoT : 833 ≤ oT P D) :
    epsIdeal P = ((cntLe P D (-833) + (total P - cntLe P D 831) : ℕ) : ℚ) / (total P : ℚ) := by
  classical
  have hbad : (univ.filter fun ω : IdealCoins P => inD 1 (Y P ω) = false)
      = (univ.filter fun ω => Y P ω ≤ -833) ∪ (univ.filter fun ω => ¬ Y P ω ≤ 831) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, inD_one_false]
  have hdisj : Disjoint (univ.filter fun ω : IdealCoins P => Y P ω ≤ -833)
      (univ.filter fun ω => ¬ Y P ω ≤ 831) := by
    rw [Finset.disjoint_filter]
    intro ω _ h1 h2
    exact h2 (by omega)
  have hnot := Finset.card_filter_add_card_filter_not (s := (univ : Finset (IdealCoins P)))
    (fun ω => Y P ω ≤ 831)
  beta_reduce at hnot
  rw [Finset.card_univ, card_IdealCoins] at hnot
  have h1 := cntLe_eq P D hmu hmv hw hw0 (-833) (by omega)
  have h2 := cntLe_eq P D hmu hmv hw hw0 831 (by omega)
  unfold epsIdeal prob
  rw [card_IdealCoins]
  have hev : (univ.filter fun ω : IdealCoins P =>
      inD 1 (nIdeal P ω + cerr P.dv ω.2.2.2.val) = false).card
      = (univ.filter fun ω : IdealCoins P => inD 1 (Y P ω) = false).card := rfl
  rw [hev, hbad, Finset.card_union_of_disjoint hdisj, h1]
  congr 2
  omega

end Eps

end KyberCorrectness
