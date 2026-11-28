/-
  Ingredients of Lemma 8 (the Chernoff bound): averages over finite coin spaces, the law of a
  centred binomial sample, and its moment generating function.
-/
import Mathlib
import KyberCorrectness.Ideal

namespace KyberCorrectness

open Finset

/-! ### Averages -/

/-- The average of `f` over the finite type `Ω`, i.e. its expectation under the uniform law. -/
noncomputable def avg (Ω : Type*) [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ ω, f ω) / (Fintype.card Ω : ℝ)

theorem avg_mono {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    avg Ω f ≤ avg Ω g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (Nat.cast_nonneg _)

theorem avg_nonneg {Ω : Type*} [Fintype Ω] {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ avg Ω f :=
  div_nonneg (Finset.sum_nonneg fun ω _ => h ω) (Nat.cast_nonneg _)

theorem avg_prod {α β : Type*} [Fintype α] [Fintype β] (F : α × β → ℝ) :
    avg (α × β) F = avg α (fun a => avg β (fun b => F (a, b))) := by
  simp only [avg]
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div]
  ring

theorem avg_mul {α β : Type*} [Fintype α] [Fintype β] (f : α → ℝ) (g : β → ℝ) :
    avg (α × β) (fun p => f p.1 * g p.2) = avg α f * avg β g := by
  simp only [avg]
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_mul_sum]
  ring

theorem avg_pi {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] (f : ι → Ω → ℝ) :
    avg (ι → Ω) (fun x => ∏ t, f t (x t)) = ∏ t, avg Ω (f t) := by
  simp only [avg]
  rw [Finset.prod_div_distrib, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_const,
    Finset.card_univ, Fintype.card_fun]
  push_cast
  rfl

theorem avg_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω' ≃ Ω) (f : Ω → ℝ) :
    avg Ω f = avg Ω' (fun ω => f (e ω)) := by
  simp only [avg]
  rw [Fintype.card_congr e.symm]
  congr 1
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

/-- Markov's inequality, in the exponential form used for Chernoff bounds. -/
theorem prob_le_avg_exp {Ω : Type*} [Fintype Ω] (X : Ω → ℝ) (θ α : ℝ) (hα : 0 ≤ α)
    (E : Ω → Prop) [DecidablePred E] (hE : ∀ ω, E ω → θ ≤ X ω) :
    (prob Ω E : ℝ) ≤ avg Ω (fun ω => Real.exp (α * (X ω - θ))) := by
  rw [← sum_ite_div_card]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => ?_) (Nat.cast_nonneg _)
  split_ifs with h
  · exact Real.one_le_exp (mul_nonneg hα (by linarith [hE ω h]))
  · exact (Real.exp_pos _).le

/-! ### The law of a centred binomial sample -/

/-- `w(c) = cbd(c) + η`, the number of ones among `2η` bits. -/
def wCoins {η : ℕ} (c : Coins η) : ℕ := ∑ t, ((c t).1.toNat + (!(c t).2).toNat)

theorem cbd_add_eta {η : ℕ} (c : Coins η) : cbd c + η = wCoins c := by
  unfold cbd wCoins
  push_cast
  rw [show (η : ℤ) = ∑ _t : Fin η, (1 : ℤ) by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  cases (c t).1 <;> cases (c t).2 <;> simp

/-- Number of coins with `w(c) = k`. -/
def countW (η k : ℕ) : ℕ := (univ.filter fun c : Coins η => wCoins c = k).card

theorem sum_shift_countW (η d k : ℕ) :
    ∑ c : Coins η, (if d + wCoins c = k then 1 else 0) = if d ≤ k then countW η (k - d) else 0 := by
  split_ifs with h
  · unfold countW
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h2 : wCoins c = k - d
    · rw [ite_eq_left (by omega), ite_eq_left h2]
    · rw [ite_eq_right (by omega), ite_eq_right h2]
  · exact Finset.sum_eq_zero fun c _ => ite_eq_right (by omega)

theorem countW_eq (η k : ℕ) : countW η k = binom (2 * η) k := by
  induction η generalizing k with
  | zero =>
    unfold countW
    rcases k with _ | k
    · rw [Finset.filter_true_of_mem (fun c _ => by simp [wCoins])]
      rfl
    · rw [Finset.filter_false_of_mem (fun c _ => by simp [wCoins])]
      rfl
  | succ η ih =>
    have h1 : countW (η + 1) k = ∑ p : Bool × Bool, ∑ c : Coins η,
        (if (p.1.toNat + (!p.2).toNat) + wCoins c = k then 1 else 0) := by
      unfold countW
      rw [Finset.card_filter, ← (Fin.consEquiv (fun _ : Fin (η + 1) => Bool × Bool)).sum_comp,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun c _ => ?_
      simp only [Fin.consEquiv_apply, wCoins, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      exact if_congr Iff.rfl rfl rfl
    rw [h1, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, sum_shift_countW, ih, Bool.toNat_true, Bool.toNat_false,
      Bool.not_true, Bool.not_false]
    rw [show 2 * (η + 1) = 2 * η + 1 + 1 by ring]
    rcases k with _ | _ | k
    · simp [binom]
    · simp [binom]
      ring
    · simp [binom]
      ring

/-- `Pr[B_η = e] · 4^η = cbdCount η e`. -/
theorem card_cbd_eq (η : ℕ) (e : ℤ) :
    (univ.filter fun c : Coins η => cbd c = e).card = cbdCount η e := by
  unfold cbdCount
  split_ifs with h
  · rw [← countW_eq]
    unfold countW
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := cbd_add_eta c
    omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _ hc
    have := abs_le.1 (cbd_abs_le c)
    omega

theorem card_coins (η : ℕ) : Fintype.card (Coins η) = 4 ^ η := by
  simp [Coins, Fintype.card_prod]

/-- The expectation of `F(B_η)` as a sum against the law `cbdCount / 4^η`. -/
theorem avg_cbd (η : ℕ) (F : ℤ → ℝ) :
    avg (Coins η) (fun c => F (cbd c))
      = ∑ e ∈ Icc (-(η : ℤ)) η, (cbdCount η e : ℝ) / 4 ^ η * F e := by
  unfold avg
  have hmap : ∀ c ∈ (univ : Finset (Coins η)), cbd c ∈ Icc (-(η : ℤ)) η := fun c _ =>
    Finset.mem_Icc.2 (abs_le.1 (cbd_abs_le c))
  rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.sum_div, card_coins]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.1 hc).2], Finset.sum_const,
    card_cbd_eq, nsmul_eq_mul]
  push_cast
  ring

/-! ### Moment generating function -/

/-- `E[e^(y B_η)] ≤ e^(η y²/4)`. -/
theorem avg_exp_cbd (η : ℕ) (y : ℝ) :
    avg (Coins η) (fun c => Real.exp (y * cbd c)) ≤ Real.exp (η * y ^ 2 / 4) := by
  have h1 : (fun c : Coins η => Real.exp (y * cbd c)) = fun c => ∏ t,
      (fun (_ : Fin η) (p : Bool × Bool) => Real.exp (y * ((p.1.toNat : ℝ) - p.2.toNat))) t (c t) := by
    funext c
    rw [← Real.exp_sum, cbd]
    push_cast
    rw [Finset.mul_sum]
  have hs : avg (Bool × Bool) (fun p => Real.exp (y * ((p.1.toNat : ℝ) - p.2.toNat)))
      = (2 + Real.exp y + Real.exp (-y)) / 4 := by
    simp [avg, Fintype.sum_prod_type, Fintype.card_prod]
    ring
  have hc : (2 + Real.exp y + Real.exp (-y)) / 4 = Real.cosh (y / 2) ^ 2 := by
    have e1 : Real.exp y = Real.exp (y / 2) * Real.exp (y / 2) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-y) = Real.exp (-(y / 2)) * Real.exp (-(y / 2)) := by
      rw [← Real.exp_add]; ring_nf
    have e3 : Real.exp (y / 2) * Real.exp (-(y / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    rw [Real.cosh_eq, e1, e2]
    linear_combination (-1 / 2 : ℝ) * e3
  have h2 : avg (Bool × Bool) (fun p => Real.exp (y * ((p.1.toNat : ℝ) - p.2.toNat)))
      ≤ Real.exp (y ^ 2 / 4) := by
    rw [hs, hc]
    calc Real.cosh (y / 2) ^ 2 ≤ Real.exp ((y / 2) ^ 2 / 2) ^ 2 :=
          pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) 2
      _ = Real.exp (y ^ 2 / 4) := by rw [sq, ← Real.exp_add]; ring_nf
  rw [h1, avg_pi (fun (_ : Fin η) (p : Bool × Bool) =>
    Real.exp (y * ((p.1.toNat : ℝ) - p.2.toNat)))]
  calc ∏ t : Fin η, avg (Bool × Bool)
        (fun p => Real.exp (y * ((p.1.toNat : ℝ) - p.2.toNat)))
      ≤ ∏ _t : Fin η, Real.exp (y ^ 2 / 4) :=
        Finset.prod_le_prod₀ (fun _ _ => avg_nonneg fun _ => (Real.exp_pos _).le) fun _ _ => h2
    _ = Real.exp (η * y ^ 2 / 4) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
        ring_nf

/-- `E[exp(Σ_t c_t B_t)] ≤ exp(η/4 Σ_t c_t²)` for independent `B_t ← B_η`. -/
theorem avg_exp_linear {ι : Type*} [Fintype ι] [DecidableEq ι] (η : ℕ) (c : ι → ℝ) :
    avg (ι → Coins η) (fun x => Real.exp (∑ t, c t * cbd (x t)))
      ≤ Real.exp (η / 4 * ∑ t, c t ^ 2) := by
  have h1 : (fun x : ι → Coins η => Real.exp (∑ t, c t * cbd (x t)))
      = fun x => ∏ t, (fun t (c' : Coins η) => Real.exp (c t * cbd c')) t (x t) := by
    funext x
    exact Real.exp_sum _ _
  rw [h1, avg_pi (fun t (c' : Coins η) => Real.exp (c t * cbd c'))]
  calc ∏ t, avg (Coins η) (fun c' => Real.exp (c t * cbd c'))
      ≤ ∏ t, Real.exp (η * c t ^ 2 / 4) :=
        Finset.prod_le_prod₀ (fun _ _ => avg_nonneg fun _ => (Real.exp_pos _).le)
          fun t _ => avg_exp_cbd η (c t)
    _ = Real.exp (η / 4 * ∑ t, c t ^ 2) := by
        rw [← Real.exp_sum, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun t _ => by ring

end KyberCorrectness
