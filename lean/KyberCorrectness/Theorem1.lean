/-
  Theorem 1 (the general bound) and the quantities it involves (paper, Section 3).

  Theorem 1 is stated for arbitrary upper bounds on the constants ρ_a, κ, P_1, P_2 and on the
  Chernoff bound β: as the paper notes, all the bounds are nondecreasing in these constants.
  The Fourier constants are defined as in Equation (12) of the paper, as ℓ¹ norms of Fourier
  coefficients of twisted laws; their explicit form (Section 4.1) is used for the numerics.
-/
import Mathlib
import KyberCorrectness.Lemma8

namespace KyberCorrectness

open Finset

/-! ### Fourier constants `ρ_a` and `κ` (Equation (12)) -/

/-! ### Zero slots (Section 3.3) -/

/-- `Pr_r[‖r‖² = T]`. -/
def probNormSq (P : Params) (T : ℕ) : ℚ :=
  prob (Fin P.k → Noise P.eta1) fun r => normSqR P r = T

/-! ### The three terms of `ε` (Section 3.5) -/

/-- `ε_0 = ½ Σ_{a ≠ 0} ρ_a^(kn)`, with upper bounds `ρ̄_a` in place of `ρ_a`. -/
noncomputable def eps0 (P : Params) (rhoB : Zq → ℝ) : ℝ :=
  (1 / 2) * ∑ a ∈ univ.filter (fun a : Zq => a ≠ 0), rhoB a ^ (P.k * 256)

/-- `ε_1 = (q n / 4) P_1^(2k) ((1 + (q - 1) κ^(n/2))^(2k) - 1)`. -/
noncomputable def eps1 (P : Params) (kappaB P1 : ℝ) : ℝ :=
  (3329 * 256 / 4) * P1 ^ (2 * P.k) * ((1 + 3328 * kappaB ^ 128) ^ (2 * P.k) - 1)

/-- `ε_≥2(T_0) = C(n/2, 2) P_2^(2k) β(T_0) + Σ_{T > T_0} Pr[‖r‖² = T] β(T)`. -/
noncomputable def eps2 (P : Params) (P2 : ℝ) (beta : ℕ → ℝ) (T0 : ℕ) : ℝ :=
  (Nat.choose 128 2 : ℝ) * P2 ^ (2 * P.k) * beta T0
    + ∑ T ∈ Ioc T0 (P.eta1 ^ 2 * (P.k * 256)), (probNormSq P T : ℝ) * beta T

/-- The hypotheses of Theorem 1: upper bounds on the constants, and a nondecreasing upper bound
`β` on the Chernoff bound. -/
structure Bounds (P : Params) where
  rhoB   : Zq → ℝ
  kappaB : ℝ
  P1     : ℝ
  P2     : ℝ
  beta   : ℕ → ℝ
  T0     : ℕ
  h_rho   : ∀ a, a ≠ 0 → rho P a ≤ rhoB a
  h_kappa : ∀ w a, w ≠ 0 → phiNorm P w a ≤ kappaB
  h_P1    : ∀ S : Finset (Fin 128), S.card = 1 → (probZero P S : ℝ) ≤ P1
  h_P2    : ∀ S : Finset (Fin 128), S.card = 2 → (probZero P S : ℝ) ≤ P2
  h_beta  : ∀ T, ∃ α > 0, min 1 (chernoff P α T) ≤ beta T
  h_mono  : Monotone beta

/-- `ε = ε_0 + ε_1 + ε_≥2(T_0)`. -/
noncomputable def Bounds.eps {P : Params} (B : Bounds P) : ℝ :=
  eps0 P B.rhoB + eps1 P B.kappaB B.P1 + eps2 P B.P2 B.beta B.T0

/-- The coins of `KeyGen` and `Enc`, with `r` first. -/
def rSplit (P : Params) :
    (Fin P.k → Noise P.eta1) × (MatCoins P × RestCoins P) ≃ KeyCoins P × EncCoins P where
  toFun x := (kcOf P x.2.1 x.2.2, ecOf P x.1 x.2.2)
  invFun y := (y.2.1, (y.1.1, (y.1.2.1, y.1.2.2, y.2.2.1, y.2.2.2)))
  left_inv := by
    rintro ⟨r, A, s, e, e1, e2⟩
    rfl
  right_inv := by
    rintro ⟨⟨A, s, e⟩, r, e1, e2⟩
    rfl

/-- Conditioning on `r`. -/
theorem prob_split_r (P : Params) (F : KeyCoins P → EncCoins P → Bool) :
    prob (KeyCoins P × EncCoins P) (fun ω => F ω.1 ω.2 = true)
      = (∑ rc : Fin P.k → Noise P.eta1, prob (MatCoins P × RestCoins P)
          (fun ω => F (kcOf P ω.1 ω.2) (ecOf P rc ω.2) = true))
        / (Fintype.card (Fin P.k → Noise P.eta1) : ℚ) := by
  rw [prob_equiv (rSplit P)]
  exact prob_prod (fun (rc : Fin P.k → Noise P.eta1) (ω : MatCoins P × RestCoins P) =>
    F (kcOf P ω.1 ω.2) (ecOf P rc ω.2))

/-! ### The threshold (Equation (13)) -/

theorem foldl_max_mono (f : ℕ → ℕ) (l : List ℕ) (m : ℕ) :
    m ≤ l.foldl (fun m x => max m (f x)) m := by
  induction l generalizing m with
  | nil => exact le_rfl
  | cons a l ih => exact (le_max_left _ _).trans (ih _)

theorem foldl_max_ge (f : ℕ → ℕ) (l : List ℕ) (m : ℕ) {x : ℕ} (hx : x ∈ l) :
    f x ≤ l.foldl (fun m x => max m (f x)) m := by
  induction l generalizing m with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (le_max_right _ _).trans (foldl_max_mono f l _)
    · exact ih _ hx

theorem cerr_le_maxErr (d x : ℕ) : (cerr d x).natAbs ≤ maxErr d := by
  rw [← cerr_mod]
  have hx : x % q ∈ List.range q := List.mem_range.2 (Nat.mod_lt _ (by decide))
  unfold maxErr
  exact foldl_max_ge (fun y => (cerr d y).natAbs) _ 0 hx

/-- Equation (13): if `(z, u) ∈ Bad_b`, then `|z| ≥ θ`. -/
theorem abs_ge_theta_of_bad (P : Params) (b : ℕ) (hb : b ≤ 1) (z : ℤ) (u : ℕ)
    (h : bad P b z u = true) : ((theta P : ℕ) : ℤ) ≤ |z| := by
  have hc := cerr_le_maxErr P.dv (1665 * b + u)
  unfold bad at h
  generalize cerr P.dv (1665 * b + u) = c at h hc
  have hc2 : |c| ≤ (maxErr P.dv : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hc
  have hc3 := abs_le.1 hc2
  have hq : q = 3329 := rfl
  unfold theta
  by_contra hlt
  have hz := abs_lt.1 (not_le.1 hlt)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with rfl | rfl
  · simp [inD] at h
    omega
  · simp [inD] at h
    omega

/-! ### The steps of the proof of Theorem 1 -/

/-- For every `r`, the probability of `Bad_b` is at most `β(‖r‖²)`. -/
theorem actual_le_beta (P : Params) (B : Bounds P) (rc : Fin P.k → Noise P.eta1) (i : Fin 256)
    (b : Fin 2) :
    (prob (MatCoins P × RestCoins P) (fun ω => bad P (b : ℕ)
        (noiseN P (kcOf P ω.1 ω.2) (ecOf P rc ω.2) i)
        (vBar P (kcOf P ω.1 ω.2) (ecOf P rc ω.2) i).val = true) : ℝ)
      ≤ B.beta (normSqR P rc) := by
  obtain ⟨α, hα, hβ⟩ := B.h_beta (normSqR P rc)
  have hb : (b : ℕ) ≤ 1 := Nat.lt_succ_iff.1 b.isLt
  have hmono := prob_mono (Ω := MatCoins P × RestCoins P)
    (fun ω => bad P (b : ℕ) (noiseN P (kcOf P ω.1 ω.2) (ecOf P rc ω.2) i)
        (vBar P (kcOf P ω.1 ω.2) (ecOf P rc ω.2) i).val = true)
    (fun ω => ((theta P : ℕ) : ℤ) ≤ |noiseN P (kcOf P ω.1 ω.2) (ecOf P rc ω.2) i|)
    (fun ω h => abs_ge_theta_of_bad P b hb _ _ h)
  rw [prob_prod' (fun A ρ => ((theta P : ℕ) : ℤ) ≤ |noiseN P (kcOf P A ρ) (ecOf P rc ρ) i|)]
    at hmono
  have hN : (0 : ℝ) < (Fintype.card (MatCoins P) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hmono' : (prob (MatCoins P × RestCoins P) (fun ω => bad P (b : ℕ)
        (noiseN P (kcOf P ω.1 ω.2) (ecOf P rc ω.2) i)
        (vBar P (kcOf P ω.1 ω.2) (ecOf P rc ω.2) i).val = true) : ℝ)
      ≤ (∑ A : MatCoins P, (prob (RestCoins P) (fun ρ => ((theta P : ℕ) : ℤ)
          ≤ |noiseN P (kcOf P A ρ) (ecOf P rc ρ) i|) : ℝ))
        / (Fintype.card (MatCoins P) : ℝ) := by
    exact_mod_cast hmono
  refine le_trans (hmono'.trans ?_) hβ
  rw [div_le_iff₀ hN]
  calc ∑ A : MatCoins P, (prob (RestCoins P) (fun ρ => ((theta P : ℕ) : ℤ)
          ≤ |noiseN P (kcOf P A ρ) (ecOf P rc ρ) i|) : ℝ)
      ≤ ∑ _A : MatCoins P, min 1 (chernoff P α (normSqR P rc)) :=
        Finset.sum_le_sum fun A _ => le_min (by exact_mod_cast prob_le_one _)
          (lemma8 P A rc i α hα)
    _ = min 1 (chernoff P α (normSqR P rc)) * (Fintype.card (MatCoins P) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- `ε_0 ≥ 0`. -/
theorem eps0_nonneg (P : Params) (B : Bounds P) : 0 ≤ eps0 P B.rhoB := by
  unfold eps0
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun a ha => pow_nonneg ?_ _)
  exact (l1_nonneg (fhat (gLaw P a) 0)).trans (B.h_rho a (Finset.mem_filter.1 ha).2)

/-- The bound for a fixed `r`: Lemma 6 if `r` has at most one zero slot, Lemma 8 otherwise. -/
theorem per_r (P : Params) (B : Bounds P) (rc : Fin P.k → Noise P.eta1) (i : Fin 256)
    (b : Fin 2) :
    (prob (MatCoins P × RestCoins P) (fun ω => bad P (b : ℕ)
        (noiseN P (kcOf P ω.1 ω.2) (ecOf P rc ω.2) i)
        (vBar P (kcOf P ω.1 ω.2) (ecOf P rc ω.2) i).val = true) : ℝ)
      ≤ (prob (ModelCoins P) (fun ω => bad P (b : ℕ) (modelX P rc i ω) (modelU P ω).val = true)
          : ℝ)
        + eps0 P B.rhoB
        + (3329 / 2) * ((1 + 3328 * B.kappaB ^ 128) ^ (2 * P.k) - 1)
          * (if (zeroSlots (fun l => noise (rc l))).card = 1 then 1 else 0)
        + (if 2 ≤ (zeroSlots (fun l => noise (rc l))).card then B.beta (normSqR P rc) else 0) := by
  have hm : (0 : ℝ) ≤ (prob (ModelCoins P)
      (fun ω => bad P (b : ℕ) (modelX P rc i ω) (modelU P ω).val = true) : ℝ) := by
    exact_mod_cast prob_nonneg _
  have he0 := eps0_nonneg P B
  by_cases h2 : 2 ≤ (zeroSlots (fun l => noise (rc l))).card
  · rw [ite_eq_left h2, ite_eq_right (by omega), mul_zero]
    have hβ := actual_le_beta P B rc i b
    linarith
  · rw [ite_eq_right h2]
    have h5 := lemma6 P B.kappaB B.rhoB B.h_kappa B.h_rho rc i (fun z u => bad P (b : ℕ) z u.val)
    beta_reduce at h5
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (by omega :
        (zeroSlots (fun l => noise (rc l))).card ≤ 1) with h0 | h1
    · rw [sum_perpSet_erase_empty P rc _ (Finset.card_eq_zero.1 h0)] at h5
      rw [ite_eq_right (by omega)]
      unfold eps0
      linarith
    · obtain ⟨j, hj⟩ := Finset.card_eq_one.1 h1
      rw [sum_perpSet_erase_single P rc _ j hj] at h5
      rw [ite_eq_left h1]
      unfold eps0
      linarith

/-- `Pr_r[|Z(r)| = 1] ≤ (n/2) P_1^(2k)` (Lemma 7 and the union bound). -/
theorem probZ1_le (P : Params) (B : Bounds P) :
    (∑ rc : Fin P.k → Noise P.eta1,
        (if (zeroSlots (fun l => noise (rc l))).card = 1 then (1 : ℝ) else 0))
      / (Fintype.card (Fin P.k → Noise P.eta1) : ℝ) ≤ 128 * B.P1 ^ (2 * P.k) := by
  rw [sum_ite_div_card]
  have hu := prob_le_sum (fun rc : Fin P.k → Noise P.eta1 =>
      (zeroSlots (fun l => noise (rc l))).card = 1)
    (fun (j : Fin 128) (rc : Fin P.k → Noise P.eta1) => {j} ⊆ zeroSlots (fun l => noise (rc l)))
    (fun rc h => by
      obtain ⟨j, hj⟩ := Finset.card_eq_one.1 h
      exact ⟨j, by simp [hj]⟩)
  calc _ ≤ ∑ j : Fin 128, (prob (Fin P.k → Noise P.eta1)
          (fun rc => {j} ⊆ zeroSlots (fun l => noise (rc l))) : ℝ) := by exact_mod_cast hu
    _ = ∑ j : Fin 128, ((probZero P {j} : ℝ) ^ (2 * P.k)) :=
        Finset.sum_congr rfl fun j _ => by rw [lemma7]; push_cast; rfl
    _ ≤ ∑ _j : Fin 128, B.P1 ^ (2 * P.k) :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (by exact_mod_cast probZero_nonneg P {j})
          (B.h_P1 {j} (Finset.card_singleton j)) _
    _ = 128 * B.P1 ^ (2 * P.k) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num

/-- `Pr_r[|Z(r)| ≥ 2] ≤ C(n/2, 2) P_2^(2k)` (Lemma 7 and the union bound). -/
theorem probZ2_le (P : Params) (B : Bounds P) :
    (prob (Fin P.k → Noise P.eta1)
        (fun rc => 2 ≤ (zeroSlots (fun l => noise (rc l))).card) : ℝ)
      ≤ (Nat.choose 128 2 : ℝ) * B.P2 ^ (2 * P.k) := by
  have hu := prob_le_sum_finset ((univ : Finset (Fin 128)).powersetCard 2)
    (fun rc : Fin P.k → Noise P.eta1 => 2 ≤ (zeroSlots (fun l => noise (rc l))).card)
    (fun (S : Finset (Fin 128)) (rc : Fin P.k → Noise P.eta1) =>
      S ⊆ zeroSlots (fun l => noise (rc l)))
    (fun rc h => by
      obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq h
      exact ⟨S, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hc⟩, hS⟩)
  calc _ ≤ ∑ S ∈ (univ : Finset (Fin 128)).powersetCard 2, (prob (Fin P.k → Noise P.eta1)
          (fun rc => S ⊆ zeroSlots (fun l => noise (rc l))) : ℝ) := by exact_mod_cast hu
    _ = ∑ S ∈ (univ : Finset (Fin 128)).powersetCard 2, ((probZero P S : ℝ) ^ (2 * P.k)) :=
        Finset.sum_congr rfl fun S _ => by rw [lemma7]; push_cast; rfl
    _ ≤ ∑ _S ∈ (univ : Finset (Fin 128)).powersetCard 2, B.P2 ^ (2 * P.k) :=
        Finset.sum_le_sum fun S hS => pow_le_pow_left₀ (by exact_mod_cast probZero_nonneg P S)
          (B.h_P2 S (Finset.mem_powersetCard.1 hS).2) _
    _ = (Nat.choose 128 2 : ℝ) * B.P2 ^ (2 * P.k) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]

theorem beta_nonneg (P : Params) (B : Bounds P) (T : ℕ) : 0 ≤ B.beta T := by
  obtain ⟨α, _, h⟩ := B.h_beta T
  refine le_trans (le_min zero_le_one ?_) h
  unfold chernoff
  have := phiChernoff_nonneg P α
  positivity

theorem normSqR_le (P : Params) (rc : Fin P.k → Noise P.eta1) :
    normSqR P rc ≤ P.eta1 ^ 2 * (P.k * 256) := by
  unfold normSqR
  have h : ∑ l, ∑ i, cbd (rc l i) ^ 2 ≤ ((P.eta1 ^ 2 * (P.k * 256) : ℕ) : ℤ) := by
    calc ∑ l, ∑ i, cbd (rc l i) ^ 2 ≤ ∑ _l : Fin P.k, ∑ _i : Fin 256, ((P.eta1 : ℤ)) ^ 2 :=
          Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun i _ => by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (cbd_abs_le _) 2
      _ = ((P.eta1 ^ 2 * (P.k * 256) : ℕ) : ℤ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  exact Int.toNat_le.2 h

/-- `E_r[[|Z(r)| ≥ 2] β(‖r‖²)] ≤ ε_≥2(T_0)` (Lemma 7, the union bound and the monotonicity
of `β`). -/
theorem eps2_le (P : Params) (B : Bounds P) :
    (∑ rc : Fin P.k → Noise P.eta1,
        (if 2 ≤ (zeroSlots (fun l => noise (rc l))).card then B.beta (normSqR P rc) else 0))
      / (Fintype.card (Fin P.k → Noise P.eta1) : ℝ) ≤ eps2 P B.P2 B.beta B.T0 := by
  set Tm := P.eta1 ^ 2 * (P.k * 256) with hTm
  have hN : (0 : ℝ) < (Fintype.card (Fin P.k → Noise P.eta1) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hβ0 := beta_nonneg P B
  have hpt : ∀ rc : Fin P.k → Noise P.eta1,
      (if 2 ≤ (zeroSlots (fun l => noise (rc l))).card then B.beta (normSqR P rc) else 0)
        ≤ B.beta B.T0 * (if 2 ≤ (zeroSlots (fun l => noise (rc l))).card then (1 : ℝ) else 0)
          + ∑ T ∈ Ioc B.T0 Tm, (if normSqR P rc = T then B.beta T else 0) := by
    intro rc
    have hs : 0 ≤ ∑ T ∈ Ioc B.T0 Tm, (if normSqR P rc = T then B.beta T else 0) :=
      Finset.sum_nonneg fun T _ => by split_ifs <;> simp [hβ0]
    by_cases h2 : 2 ≤ (zeroSlots (fun l => noise (rc l))).card
    · rw [ite_eq_left h2, ite_eq_left h2, mul_one]
      by_cases hT : normSqR P rc ≤ B.T0
      · have := B.h_mono hT
        linarith
      · rw [Finset.sum_ite_eq]
        have hmem : normSqR P rc ∈ Ioc B.T0 Tm :=
          Finset.mem_Ioc.2 ⟨by omega, normSqR_le P rc⟩
        rw [ite_eq_left hmem]
        have := hβ0 B.T0
        linarith
    · rw [ite_eq_right h2, ite_eq_right h2, mul_zero, zero_add]
      exact hs
  have hJ : ∀ T : ℕ, (∑ rc : Fin P.k → Noise P.eta1,
      (if normSqR P rc = T then B.beta T else 0))
        / (Fintype.card (Fin P.k → Noise P.eta1) : ℝ) = (probNormSq P T : ℝ) * B.beta T := by
    intro T
    have he : ∀ rc : Fin P.k → Noise P.eta1, (if normSqR P rc = T then B.beta T else 0)
        = B.beta T * (if normSqR P rc = T then (1 : ℝ) else 0) := fun rc => by
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun rc _ => he rc, ← Finset.mul_sum, mul_div_assoc,
      sum_ite_div_card, mul_comm]
    rfl
  have hI : (∑ rc : Fin P.k → Noise P.eta1,
      (if 2 ≤ (zeroSlots (fun l => noise (rc l))).card then (1 : ℝ) else 0))
        / (Fintype.card (Fin P.k → Noise P.eta1) : ℝ)
        ≤ (Nat.choose 128 2 : ℝ) * B.P2 ^ (2 * P.k) := by
    rw [sum_ite_div_card]
    exact probZ2_le P B
  calc _ ≤ (∑ rc : Fin P.k → Noise P.eta1,
          (B.beta B.T0 * (if 2 ≤ (zeroSlots (fun l => noise (rc l))).card then (1 : ℝ) else 0)
          + ∑ T ∈ Ioc B.T0 Tm, (if normSqR P rc = T then B.beta T else 0)))
        / (Fintype.card (Fin P.k → Noise P.eta1) : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun rc _ => hpt rc) hN.le
    _ = B.beta B.T0 * ((∑ rc : Fin P.k → Noise P.eta1,
          (if 2 ≤ (zeroSlots (fun l => noise (rc l))).card then (1 : ℝ) else 0))
          / (Fintype.card (Fin P.k → Noise P.eta1) : ℝ))
        + ∑ T ∈ Ioc B.T0 Tm, (∑ rc : Fin P.k → Noise P.eta1,
          (if normSqR P rc = T then B.beta T else 0))
          / (Fintype.card (Fin P.k → Noise P.eta1) : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, add_div, mul_div_assoc,
          Finset.sum_div (Ioc B.T0 Tm)]
    _ = B.beta B.T0 * ((∑ rc : Fin P.k → Noise P.eta1,
          (if 2 ≤ (zeroSlots (fun l => noise (rc l))).card then (1 : ℝ) else 0))
          / (Fintype.card (Fin P.k → Noise P.eta1) : ℝ))
        + ∑ T ∈ Ioc B.T0 Tm, (probNormSq P T : ℝ) * B.beta T := by
        rw [Finset.sum_congr rfl fun T _ => hJ T]
    _ ≤ B.beta B.T0 * ((Nat.choose 128 2 : ℝ) * B.P2 ^ (2 * P.k))
        + ∑ T ∈ Ioc B.T0 Tm, (probNormSq P T : ℝ) * B.beta T := by
        gcongr
        exact hβ0 _
    _ = eps2 P B.P2 B.beta B.T0 := by
        unfold eps2
        ring

theorem final_alg (S M I J N e0 c1 eI p1 e1 e2 : ℝ) (hN : 0 < N)
    (hS : S ≤ M + N * e0 + c1 * I + J) (hM : M / N ≤ eI) (hI : I / N ≤ p1) (hJ : J / N ≤ e2)
    (hc : 0 ≤ c1) (he1 : c1 * p1 = e1) : S / N ≤ eI + (e0 + e1 + e2) := by
  have h1 := (div_le_iff₀ hN).1 hM
  have h2 := (div_le_iff₀ hN).1 hI
  have h3 := (div_le_iff₀ hN).1 hJ
  have h4 := mul_le_mul_of_nonneg_left h2 hc
  have h5 : c1 * (p1 * N) = e1 * N := by rw [← mul_assoc, he1]
  rw [div_le_iff₀ hN]
  nlinarith

/-! ### Theorem 1 -/

/-- **Theorem 1.** For every coefficient `i` and bit `b`, `Pr[p_i ∈ Bad_b] ≤ ε^ideal + ε`. -/
theorem general (P : Params) (B : Bounds P) (i : Fin 256) (b : Fin 2) :
    (prob (KeyCoins P × EncCoins P)
        (fun ω => bad P (b : ℕ) (noiseN P ω.1 ω.2 i) (vBar P ω.1 ω.2 i).val = true) : ℝ)
      ≤ epsIdeal P + B.eps := by
  have hsplit := prob_split_r P (fun kc ec => bad P (b : ℕ) (noiseN P kc ec i) (vBar P kc ec i).val)
  beta_reduce at hsplit
  rw [hsplit]
  push_cast
  have hN : (0 : ℝ) < (Fintype.card (Fin P.k → Noise P.eta1) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hS := Finset.sum_le_sum (fun rc (_ : rc ∈ (univ : Finset (Fin P.k → Noise P.eta1))) =>
    per_r P B rc i b)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at hS
  have hM : (∑ rc : Fin P.k → Noise P.eta1, (prob (ModelCoins P)
        (fun ω => bad P (b : ℕ) (modelX P rc i ω) (modelU P ω).val = true) : ℝ))
      / (Fintype.card (Fin P.k → Noise P.eta1) : ℝ) ≤ (epsIdeal P : ℝ) := by
    have := model_avg_le P i b
    exact_mod_cast this
  have hc1 : (0 : ℝ) ≤ (3329 / 2) * ((1 + 3328 * B.kappaB ^ 128) ^ (2 * P.k) - 1) := by
    have h0 : (0 : ℝ) ≤ B.kappaB ^ 128 := by positivity
    have h1 : (1 : ℝ) ≤ (1 + 3328 * B.kappaB ^ 128) ^ (2 * P.k) := one_le_pow₀ (by linarith)
    have : (0 : ℝ) ≤ (1 + 3328 * B.kappaB ^ 128) ^ (2 * P.k) - 1 := by linarith
    positivity
  unfold Bounds.eps
  exact final_alg _ _ _ _ _ _ _ _ _ _ _ hN hS hM (probZ1_le P B) (eps2_le P B) hc1
    (by unfold eps1; ring)

/-- Theorem 1, first consequence: every message fails with probability at most
`n (ε^ideal + ε)`. -/
theorem general_fail (P : Params) (B : Bounds P) (m : Msg) :
    (failProb P m : ℝ) ≤ 256 * (epsIdeal P + B.eps) := by
  have key : failProb P m ≤ ∑ i : Fin 256, prob (KeyCoins P × EncCoins P)
      (fun ω => bad P (m i).toNat (noiseN P ω.1 ω.2 i) (vBar P ω.1 ω.2 i).val = true) :=
    prob_le_sum _ _ fun ω h => fail_imp_bad P m ω.1 ω.2 h
  have each : ∀ i : Fin 256, (prob (KeyCoins P × EncCoins P)
      (fun ω => bad P (m i).toNat (noiseN P ω.1 ω.2 i) (vBar P ω.1 ω.2 i).val = true) : ℝ)
        ≤ epsIdeal P + B.eps :=
    fun i => general P B i ⟨(m i).toNat, by cases (m i) <;> decide⟩
  calc (failProb P m : ℝ)
      ≤ ∑ i : Fin 256, (prob (KeyCoins P × EncCoins P)
          (fun ω => bad P (m i).toNat (noiseN P ω.1 ω.2 i) (vBar P ω.1 ω.2 i).val = true) : ℝ) := by
        exact_mod_cast key
    _ ≤ ∑ _i : Fin 256, ((epsIdeal P : ℝ) + B.eps) := Finset.sum_le_sum fun i _ => each i
    _ = 256 * (epsIdeal P + B.eps) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]

/-- Theorem 1, second consequence: K-PKE is `δ`-correct with `δ = 2 n (ε^ideal + ε)`.
As in the paper, the maximum over the two bits of a coefficient is bounded by their sum. -/
theorem general_delta (P : Params) (B : Bounds P) :
    (deltaCorr P : ℝ) ≤ 2 * 256 * (epsIdeal P + B.eps) := by
  -- `badF (i, b) kc ec`: the pair `p_i` belongs to `Bad_b`
  set badF : Fin 256 × Fin 2 → KeyCoins P → EncCoins P → Bool :=
    fun p kc ec => bad P (p.2 : ℕ) (noiseN P kc ec p.1) (vBar P kc ec p.1).val with hbadF
  -- for a fixed key, every message fails with probability at most `Σ_{i, b} Pr[p_i ∈ Bad_b]`
  have step1 : ∀ (kc : KeyCoins P) (m : Msg),
      prob (EncCoins P) (fun ec => fails P m kc ec = true)
        ≤ ∑ p, prob (EncCoins P) (fun ec => badF p kc ec = true) := by
    intro kc m
    apply prob_le_sum
    intro ec h
    obtain ⟨i, hi⟩ := fail_imp_bad P m kc ec h
    exact ⟨(i, ⟨(m i).toNat, by cases (m i) <;> decide⟩), hi⟩
  have step2 : deltaCorr P ≤ (∑ kc : KeyCoins P, ∑ p,
      prob (EncCoins P) (fun ec => badF p kc ec = true)) / (Fintype.card (KeyCoins P) : ℚ) := by
    unfold deltaCorr
    gcongr with kc
    exact Finset.sup'_le _ _ fun m _ => step1 kc m
  -- averaging over the key gives the probabilities over all the coins
  have step3 : (∑ kc : KeyCoins P, ∑ p,
      prob (EncCoins P) (fun ec => badF p kc ec = true)) / (Fintype.card (KeyCoins P) : ℚ)
        = ∑ p, prob (KeyCoins P × EncCoins P) (fun ω => badF p ω.1 ω.2 = true) := by
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [prob_prod (badF p)]
  have step4 : ∀ p : Fin 256 × Fin 2,
      (prob (KeyCoins P × EncCoins P) (fun ω => badF p ω.1 ω.2 = true) : ℝ)
        ≤ epsIdeal P + B.eps :=
    fun p => general P B p.1 p.2
  calc (deltaCorr P : ℝ)
      ≤ ∑ p : Fin 256 × Fin 2,
          (prob (KeyCoins P × EncCoins P) (fun ω => badF p ω.1 ω.2 = true) : ℝ) := by
        exact_mod_cast step2.trans_eq step3
    _ ≤ ∑ _p : Fin 256 × Fin 2, ((epsIdeal P : ℝ) + B.eps) :=
        Finset.sum_le_sum fun p _ => step4 p
    _ = 2 * 256 * (epsIdeal P + B.eps) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
        ring

end KyberCorrectness
