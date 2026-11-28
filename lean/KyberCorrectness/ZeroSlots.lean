/-
  Lemma 7, second claim (Section 3.3): the bound on `P(S)`,
      `P(S) ≤ q^(-|S|) (1 + (q^|S| - 1) exp(-η₁ π² q^(-4|S|/n)))`.

  Proof as in the paper: Poisson summation over `H = I'_(Sᶜ)` gives
  `P(S) = |H| Σ_{w ∈ H^⊥} Π_t F̂_(w_t)`, with `F̂_a = q⁻¹ cos^(2η₁)(π a / q)`;
  `cos x ≤ exp(-x²/2)` on `[0, π/2]` and the short-vector bound finish the job.
-/
import Mathlib
import KyberCorrectness.ShortVec
import KyberCorrectness.Lemma7
import KyberCorrectness.Kappa

namespace KyberCorrectness

namespace ZeroSlots

open Finset

/-! ### `cos x ≤ exp(-x²/2)` on `[0, π/2]` -/

theorem cos_le_exp {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ Real.pi / 2) :
    Real.cos x ≤ Real.exp (-(x ^ 2 / 2)) := by
  set f : ℝ → ℝ := fun x => Real.cos x * Real.exp (x ^ 2 / 2) with hf
  have hd : ∀ y, HasDerivAt f (-Real.sin y * Real.exp (y ^ 2 / 2)
      + Real.cos y * (Real.exp (y ^ 2 / 2) * y)) y := by
    intro y
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) y y := by
      convert (hasDerivAt_pow 2 y).div_const 2 using 1
      norm_num
    exact (Real.hasDerivAt_cos y).mul h2.exp
  have hanti : AntitoneOn f (Set.Icc 0 (Real.pi / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2)) ?_ ?_ ?_
    · intro y _
      exact (hd y).continuousAt.continuousWithinAt
    · intro y _
      exact (hd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      rw [(hd y).deriv]
      have hc : 0 < Real.cos y :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩
      have ht := Real.le_tan hy.1.le hy.2
      rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at ht
      have he := Real.exp_pos (y ^ 2 / 2)
      have h3 : Real.exp (y ^ 2 / 2) * (y * Real.cos y) ≤ Real.exp (y ^ 2 / 2) * Real.sin y :=
        mul_le_mul_of_nonneg_left ht he.le
      linarith
  have hmem0 : (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 2) := ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have hle := hanti hmem0 ⟨h0, h1⟩ h0
  have hf0 : f 0 = 1 := by simp [f]
  rw [hf0] at hle
  have e : Real.cos x = f x * Real.exp (-(x ^ 2 / 2)) := by
    simp only [f]
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [e]
  calc f x * Real.exp (-(x ^ 2 / 2)) ≤ 1 * Real.exp (-(x ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = Real.exp (-(x ^ 2 / 2)) := one_mul _

theorem cos_sq_le_exp {x : ℝ} (h : |x| ≤ Real.pi / 2) : Real.cos x ^ 2 ≤ Real.exp (-x ^ 2) := by
  have h0 : 0 ≤ Real.cos x :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have h1 := cos_le_exp (abs_nonneg x) h
  rw [Real.cos_abs, sq_abs] at h1
  calc Real.cos x ^ 2 ≤ Real.exp (-(x ^ 2 / 2)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = Real.exp (-x ^ 2) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring

/-! ### The Fourier coefficients of the law of `B_η mod q` -/

/-- `F_x = Pr[B_η ≡ x mod q]`. -/
noncomputable def F (η : ℕ) (x : Zq) : ℂ :=
  (∑ c : Coins η, if ((cbd c : ℤ) : Zq) = x then (1 : ℂ) else 0) / (4 : ℂ) ^ η

theorem sum_pair (a : Zq) :
    ∑ p : Bool × Bool, ech (-(a * ((((p.1.toNat : ℤ) - (p.2.toNat : ℤ)) : ℤ) : Zq)))
      = 2 + (ech a + ech (-a)) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.toNat_true, Bool.toNat_false]
  push_cast
  simp only [mul_zero, mul_one, mul_neg, neg_zero, neg_neg,
    ech_zero]
  ring

theorem sum_coins_ech (η : ℕ) (a : Zq) :
    ∑ c : Coins η, ech (-(a * ((cbd c : ℤ) : Zq))) = (2 + (ech a + ech (-a))) ^ η := by
  set g : Bool × Bool → ℂ :=
    fun p => ech (-(a * ((((p.1.toNat : ℤ) - (p.2.toNat : ℤ)) : ℤ) : Zq))) with hg
  have h : ∀ c : Coins η, ech (-(a * ((cbd c : ℤ) : Zq))) = ∏ i, g (c i) := by
    intro c
    simp only [hg]
    rw [← ech_sum]
    congr 1
    simp only [cbd, Int.cast_sum, Finset.mul_sum, Finset.sum_neg_distrib]
  calc ∑ c : Coins η, ech (-(a * ((cbd c : ℤ) : Zq)))
      = ∑ c : Coins η, ∏ i, g (c i) := Finset.sum_congr rfl fun c _ => h c
    _ = ∏ _i : Fin η, ∑ p, g p := by
        rw [Finset.prod_univ_sum]
        simp only [Fintype.piFinset_univ]
    _ = (2 + (ech a + ech (-a))) ^ η := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hg, sum_pair]

theorem fhat_F (η : ℕ) (a : Zq) :
    fhat (F η) a = (1 / 3329 : ℂ) * ((2 + (ech a + ech (-a))) / 4) ^ η := by
  unfold fhat F
  simp only [smul_eq_mul]
  refine congrArg (fun z => (1 / 3329 : ℂ) * z) ?_
  have h1 : ∀ x : Zq, ech (-(a * x)) *
      ((∑ c : Coins η, if ((cbd c : ℤ) : Zq) = x then (1 : ℂ) else 0) / (4 : ℂ) ^ η)
      = (∑ c : Coins η, if ((cbd c : ℤ) : Zq) = x then ech (-(a * ((cbd c : ℤ) : Zq))) else 0)
        / (4 : ℂ) ^ η := by
    intro x
    rw [mul_div_assoc', Finset.mul_sum]
    refine congrArg (fun z => z / (4 : ℂ) ^ η) (Finset.sum_congr rfl fun c _ => ?_)
    split_ifs with h
    · rw [h, mul_one]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl fun x _ => h1 x, ← Finset.sum_div, Finset.sum_comm]
  have h2 : ∀ c : Coins η, ∑ x : Zq,
      (if ((cbd c : ℤ) : Zq) = x then ech (-(a * ((cbd c : ℤ) : Zq))) else 0)
      = ech (-(a * ((cbd c : ℤ) : Zq))) := by
    intro c
    rw [Finset.sum_ite_eq]
    simp
  rw [Finset.sum_congr rfl fun c _ => h2 c, sum_coins_ech, div_pow]

theorem cast_cenZ (a : Zq) : ((cenZ a : ℤ) : Zq) = a := by
  unfold cenZ
  rw [cen_cast, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem re_ech_eq (a : Zq) : (ech a).re = Real.cos (2 * Real.pi * (cenZ a : ℝ) / 3329) := by
  conv_lhs => rw [← cast_cenZ a]
  rw [ech_intCast, xi]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((cenZ a : ℤ) : ℂ) / 3329
      = ((2 * Real.pi * (cenZ a : ℝ) / 3329 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.exp_ofReal_mul_I_re _

theorem pair_eq (a : Zq) :
    (2 + (ech a + ech (-a))) / 4 = ((Real.cos (Real.pi * (cenZ a : ℝ) / 3329) ^ 2 : ℝ) : ℂ) := by
  have h1 : ech a + ech (-a) = 2 * (((ech a).re : ℝ) : ℂ) := by
    rw [Kappa.re_ech]
    ring
  have h2 : Real.cos (2 * Real.pi * (cenZ a : ℝ) / 3329)
      = 2 * Real.cos (Real.pi * (cenZ a : ℝ) / 3329) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]
    congr 1
    ring
  rw [h1, re_ech_eq, h2]
  push_cast
  ring

theorem norm_fhat (η : ℕ) (a : Zq) :
    ‖fhat (F η) a‖ = 1 / 3329 * (Real.cos (Real.pi * (cenZ a : ℝ) / 3329) ^ 2) ^ η := by
  rw [fhat_F, pair_eq, norm_mul, Kappa.norm_q, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)]

theorem abs_cenZ_le : ∀ a : Zq, |cenZ a| ≤ 1664 := by decide +kernel

theorem norm_fhat_le (η : ℕ) (a : Zq) :
    ‖fhat (F η) a‖ ≤ 1 / 3329 * Real.exp (-(η * (Real.pi ^ 2 * (cenZ a : ℝ) ^ 2 / 3329 ^ 2))) := by
  rw [norm_fhat]
  have hθ : |Real.pi * (cenZ a : ℝ) / 3329| ≤ Real.pi / 2 := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 3329)]
    have h' : |(cenZ a : ℝ)| ≤ 1664 := by exact_mod_cast abs_cenZ_le a
    rw [div_le_iff₀ (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left h' Real.pi_pos.le, Real.pi_pos]
  have h1 := cos_sq_le_exp hθ
  have h0 : 0 ≤ Real.cos (Real.pi * (cenZ a : ℝ) / 3329) ^ 2 := sq_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc (Real.cos (Real.pi * (cenZ a : ℝ) / 3329) ^ 2) ^ η
      ≤ Real.exp (-(Real.pi * (cenZ a : ℝ) / 3329) ^ 2) ^ η := pow_le_pow_left₀ h0 h1 η
    _ = Real.exp (-(η * (Real.pi ^ 2 * (cenZ a : ℝ) ^ 2 / 3329 ^ 2))) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring

theorem prod_le (η : ℕ) (w : Rq') :
    ∏ t, ‖fhat (F η) (w t)‖
      ≤ (1 / 3329 : ℝ) ^ 128 * Real.exp (-(η * (Real.pi ^ 2 * (normSq w : ℝ) / 3329 ^ 2))) := by
  calc ∏ t, ‖fhat (F η) (w t)‖
      ≤ ∏ t : Fin 128, (1 / 3329 * Real.exp (-(η * (Real.pi ^ 2 * (cenZ (w t) : ℝ) ^ 2
          / 3329 ^ 2)))) :=
        Finset.prod_le_prod₀ (fun t _ => norm_nonneg _) (fun t _ => norm_fhat_le η (w t))
    _ = (1 / 3329 : ℝ) ^ 128 * Real.exp (-(η * (Real.pi ^ 2 * (normSq w : ℝ) / 3329 ^ 2))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.exp_sum]
        refine congrArg (fun z => (1 / 3329 : ℝ) ^ 128 * Real.exp z) ?_
        simp only [normSq, Int.cast_sum, Int.cast_pow, Finset.mul_sum, Finset.sum_div,
          Finset.sum_neg_distrib]

theorem normSq_nonneg' (w : Rq') : (0 : ℝ) ≤ (normSq w : ℝ) := by
  unfold normSq
  push_cast
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

/-! ### Counting -/

theorem card_idealSub_le (S : Finset (Fin 128)) :
    Nat.card (ShortVec.idealSub S) ≤ 3329 ^ S.card := by
  rw [Module.natCard_eq_pow_finrank (K := Zq), Nat.card_zmod]
  exact Nat.pow_le_pow_right (by norm_num) (ShortVec.finrank_idealSub_le S)

/-! ### The bound -/

/-- The image of the coins in `R'_q`. -/
def img {η : ℕ} (y : Fin 128 → Coins η) : Rq' := fun t => ((cbd (y t) : ℤ) : Zq)

/-- `Σ_{h ∈ Hs} Π_t F_(h_t) = Pr[img y ∈ Hs]`. -/
theorem sum_F_eq (η : ℕ) (Hs : Finset Rq') :
    ∑ h ∈ Hs, ∏ t, F η (h t)
      = ((univ.filter fun y : Fin 128 → Coins η => img y ∈ Hs).card : ℂ) / ((4 : ℂ) ^ η) ^ 128 := by
  have h1 : ∀ h : Rq', ∏ t, F η (h t)
      = (∑ y : Fin 128 → Coins η, if img y = h then (1 : ℂ) else 0) / ((4 : ℂ) ^ η) ^ 128 := by
    intro h
    unfold F
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_univ_sum]
    simp only [Fintype.piFinset_univ]
    refine congrArg (fun z => z / ((4 : ℂ) ^ η) ^ 128) (Finset.sum_congr rfl fun y _ => ?_)
    rw [Finset.prod_boole]
    by_cases hy : img y = h
    · rw [ite_eq_left hy, ite_eq_left]
      intro t _
      exact congrFun hy t
    · rw [ite_eq_right hy, ite_eq_right]
      intro H
      exact hy (funext fun t => H t (mem_univ t))
  rw [Finset.sum_congr rfl fun h _ => h1 h, ← Finset.sum_div, Finset.sum_comm]
  refine congrArg (fun z => z / ((4 : ℂ) ^ η) ^ 128) ?_
  rw [Finset.sum_congr rfl fun y _ => Finset.sum_ite_eq Hs (img y) (fun _ => (1 : ℂ)),
    Finset.sum_boole]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option linter.constructorNameAsVariable false in
open scoped Classical in
/-- **Lemma 7**, second claim. -/
theorem probZero_le (P : Params) (S : Finset (Fin 128)) :
    (probZero P S : ℝ) ≤ (1 / 3329 : ℝ) ^ S.card * (1 + ((3329 : ℝ) ^ S.card - 1)
      * Real.exp (-(P.eta1 * Real.pi ^ 2 * (3329 : ℝ) ^ (-(4 * (S.card : ℝ) / 256))))) := by
  set η := P.eta1 with hη
  set E := Real.exp (-(P.eta1 * Real.pi ^ 2 * (3329 : ℝ) ^ (-(4 * (S.card : ℝ) / 256)))) with hE
  set H : AddSubgroup Rq' := (ShortVec.idealSub Sᶜ).toAddSubgroup with hH
  set perp := univ.filter (fun w : Fin 128 → Zq => ∀ h ∈ H, dotI w h = 0) with hperp
  -- `P(S)` as a sum over `H`
  set Hs : Finset Rq' := univ.filter (fun z : Rq' => ∀ j ∈ S, slotVal' z j = 0) with hHs
  have hmemH : ∀ z : Rq', z ∈ Hs ↔ z ∈ H := by
    intro z
    rw [hHs, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    show _ ↔ ∀ j ∉ Sᶜ, _
    simp only [Finset.mem_compl, not_not]
  have hP : (probZero P S : ℂ)
      = ((univ.filter fun y : Fin 128 → Coins η => img y ∈ Hs).card : ℂ) / ((4 : ℂ) ^ η) ^ 128 := by
    have h1 : probZero P S = prob (Fin 128 → Coins η) (fun y => img y ∈ Hs) := by
      refine prob_congr _ _ fun y => ?_
      rw [hHs, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      rfl
    have hc : Fintype.card (Fin 128 → Coins η) = (4 ^ η) ^ 128 := by
      rw [Fintype.card_fun, card_coins, Fintype.card_fin]
    rw [h1, prob, hc]
    push_cast
    rfl
  have hR : ∑ h : H, ∏ t, F η ((h : Rq') t)
      = ((univ.filter fun y : Fin 128 → Coins η => img y ∈ Hs).card : ℂ) / ((4 : ℂ) ^ η) ^ 128 := by
    rw [← sum_F_eq η Hs]
    exact (Finset.sum_subtype Hs hmemH (fun h : Rq' => ∏ t, F η (h t))).symm
  -- Poisson summation
  have hpois := poisson H (F η)
  rw [smul_eq_mul] at hpois
  have hcardH : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hmain : (probZero P S : ℂ) = (Fintype.card H : ℂ) * ∑ w ∈ perp, ∏ t, fhat (F η) (w t) := by
    rw [← hpois, hP, ← hR]
    field_simp
  -- norms
  have hPS : (probZero P S : ℝ) ≤ (Fintype.card H : ℝ) * ∑ w ∈ perp, ∏ t, ‖fhat (F η) (w t)‖ := by
    have hpos : (0 : ℝ) ≤ (probZero P S : ℝ) := by exact_mod_cast probZero_nonneg P S
    have e1 : (probZero P S : ℝ) = ‖((probZero P S : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hpos]
    rw [e1, Complex.ofReal_ratCast, hmain, norm_mul, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq ?_)) (by positivity)
    exact Finset.sum_congr rfl fun w _ => norm_prod _ _
  -- the terms
  have h0mem : (0 : Fin 128 → Zq) ∈ perp := by
    rw [hperp, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun h _ => by simp [dotI]⟩
  have hc1N : 1 ≤ perp.card := Finset.card_pos.2 ⟨0, h0mem⟩
  have hgen : ∀ w : Fin 128 → Zq, ∏ t, ‖fhat (F η) (w t)‖ ≤ (1 / 3329 : ℝ) ^ 128 := by
    intro w
    refine (prod_le η w).trans ?_
    have : Real.exp (-(η * (Real.pi ^ 2 * (normSq w : ℝ) / 3329 ^ 2))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have := normSq_nonneg' w
      have : 0 ≤ (η : ℝ) * (Real.pi ^ 2 * (normSq w : ℝ) / 3329 ^ 2) := by positivity
      linarith
    calc (1 / 3329 : ℝ) ^ 128 * Real.exp (-(η * (Real.pi ^ 2 * (normSq w : ℝ) / 3329 ^ 2)))
        ≤ (1 / 3329 : ℝ) ^ 128 * 1 := mul_le_mul_of_nonneg_left this (by positivity)
      _ = (1 / 3329 : ℝ) ^ 128 := mul_one _
  have hne : ∀ w ∈ perp.erase 0, ∏ t, ‖fhat (F η) (w t)‖ ≤ (1 / 3329 : ℝ) ^ 128 * E := by
    intro w hw
    rw [Finset.mem_erase] at hw
    have hinv : invol w ∈ idealS' S := by
      have h2 := hw.2
      rw [hperp, Finset.mem_filter] at h2
      exact (orth' S w).1 fun x hx => h2.2 x hx
    have hinv0 : invol w ≠ 0 := fun e => hw.1 (by rw [← invol_invol w, e, invol_zero])
    have hN := ShortVec.normSq_ge S (invol w) hinv hinv0
    rw [normSq_invol] at hN
    refine (prod_le η w).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hE, Real.exp_le_exp, neg_le_neg_iff]
    have hq : (3329 : ℝ) ^ (-(4 * (S.card : ℝ) / 256)) ≤ (normSq w : ℝ) / 3329 ^ 2 := by
      rw [le_div_iff₀ (by norm_num)]
      have e : (3329 : ℝ) ^ (-(4 * (S.card : ℝ) / 256)) * 3329 ^ 2
          = (3329 : ℝ) ^ ((2 : ℝ) - 4 * (S.card : ℝ) / 256) := by
        rw [Real.rpow_sub (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_two]
        field_simp
      rw [e]
      exact hN
    calc (η : ℝ) * Real.pi ^ 2 * (3329 : ℝ) ^ (-(4 * (S.card : ℝ) / 256))
        ≤ (η : ℝ) * Real.pi ^ 2 * ((normSq w : ℝ) / 3329 ^ 2) := by gcongr
      _ = (η : ℝ) * (Real.pi ^ 2 * (normSq w : ℝ) / 3329 ^ 2) := by ring
  have hsum : ∑ w ∈ perp, ∏ t, ‖fhat (F η) (w t)‖
      ≤ (1 / 3329 : ℝ) ^ 128 * (1 + ((perp.card : ℝ) - 1) * E) := by
    rw [← Finset.add_sum_erase perp _ h0mem]
    have h1 := Finset.sum_le_card_nsmul (perp.erase 0) _ _ hne
    rw [Finset.card_erase_of_mem h0mem, nsmul_eq_mul] at h1
    have hc1 := hc1N
    have hcast : ((perp.card - 1 : ℕ) : ℝ) = (perp.card : ℝ) - 1 := by
      rw [Nat.cast_sub hc1, Nat.cast_one]
    rw [hcast] at h1
    have h2 := hgen 0
    nlinarith
  -- the cardinalities
  have hcardperp : (perp.card : ℝ) ≤ (3329 : ℝ) ^ S.card := by
    have h1 : perp.card ≤ (univ.filter fun y : Rq' => y ∈ ShortVec.idealSub S).card := by
      refine Finset.card_le_card_of_injOn invol ?_ ?_
      · intro w hw
        simp only [Finset.coe_filter, Set.mem_ofPred_eq,
          Finset.mem_univ, true_and, hperp] at hw ⊢
        exact (orth' S w).1 fun x hx => hw x hx
      · intro a _ b _ h
        rw [← invol_invol a, h, invol_invol]
    have h2 : (univ.filter fun y : Rq' => y ∈ ShortVec.idealSub S).card
        = Nat.card (ShortVec.idealSub S) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h3 := card_idealSub_le S
    exact_mod_cast h1.trans (h2 ▸ h3)
  have hcardH' : Fintype.card H ≤ 3329 ^ (128 - S.card) := by
    rw [← Nat.card_eq_fintype_card]
    have h := card_idealSub_le Sᶜ
    rw [Finset.card_compl, Fintype.card_fin] at h
    exact h
  have hs : S.card ≤ 128 := by
    have := Finset.card_le_univ S
    rwa [Fintype.card_fin] at this
  obtain ⟨m, hm⟩ : ∃ m, 128 = S.card + m := ⟨128 - S.card, by omega⟩
  have hHm : (Fintype.card H : ℝ) ≤ (3329 : ℝ) ^ m := by
    have : 128 - S.card = m := by omega
    rw [this] at hcardH'
    exact_mod_cast hcardH'
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hfac : (Fintype.card H : ℝ) * (1 / 3329 : ℝ) ^ 128 ≤ (1 / 3329 : ℝ) ^ S.card := by
    have hpow : (1 / 3329 : ℝ) ^ 128 = (1 / 3329 : ℝ) ^ S.card * (1 / 3329 : ℝ) ^ m := by
      rw [← pow_add, ← hm]
    rw [hpow]
    calc (Fintype.card H : ℝ) * ((1 / 3329 : ℝ) ^ S.card * (1 / 3329 : ℝ) ^ m)
        ≤ (3329 : ℝ) ^ m * ((1 / 3329 : ℝ) ^ S.card * (1 / 3329 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_right hHm (by positivity)
      _ = (1 / 3329 : ℝ) ^ S.card := by
          rw [mul_comm ((1 / 3329 : ℝ) ^ S.card), ← mul_assoc, ← mul_pow,
            show (3329 : ℝ) * (1 / 3329) = 1 by norm_num, one_pow, one_mul]
  have hbr : 1 + ((perp.card : ℝ) - 1) * E ≤ 1 + ((3329 : ℝ) ^ S.card - 1) * E := by
    exact add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_sub_right hcardperp 1) hE0) 1
  have hbr0 : 0 ≤ 1 + ((perp.card : ℝ) - 1) * E := by
    have hc1 : (1 : ℝ) ≤ perp.card := Nat.one_le_cast.2 hc1N
    exact add_nonneg zero_le_one (mul_nonneg (sub_nonneg.2 hc1) hE0)
  calc (probZero P S : ℝ)
      ≤ (Fintype.card H : ℝ) * ∑ w ∈ perp, ∏ t, ‖fhat (F η) (w t)‖ := hPS
    _ ≤ (Fintype.card H : ℝ) * ((1 / 3329 : ℝ) ^ 128 * (1 + ((perp.card : ℝ) - 1) * E)) :=
        mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
    _ = ((Fintype.card H : ℝ) * (1 / 3329 : ℝ) ^ 128) * (1 + ((perp.card : ℝ) - 1) * E) :=
        (mul_assoc _ _ _).symm
    _ ≤ (1 / 3329 : ℝ) ^ S.card * (1 + ((3329 : ℝ) ^ S.card - 1) * E) :=
        mul_le_mul hfac hbr hbr0 (by positivity)

end ZeroSlots

end KyberCorrectness
