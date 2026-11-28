/-
  The Chernoff bound `β(T)` and the tail term of `ε_≥2` (paper, Sections 3.4 and 4.3).

  We take `β(T) = min(1, chernoff(α, T))` for one fixed `α`; then
      `Σ_{T > T₀} Pr[‖r‖² = T] β(T) ≤ 2 e^(-αθ + α²η₂/4) φ(α)^(kn) · e^(-λ(T₀+1)) M(α²η₁/4 + λ)^(kn)`,
  with `M(t) = E[e^(t B²)]`, by a second Chernoff bound on `‖r‖²`.
-/
import Mathlib
import KyberCorrectness.Theorem1

namespace KyberCorrectness

namespace Beta

open Finset

/-- `β(T) = min(1, chernoff(α, T))`. -/
noncomputable def betaF (P : Params) (α : ℝ) (T : ℕ) : ℝ := min 1 (chernoff P α T)

theorem chernoff_mono (P : Params) (α : ℝ) : Monotone (chernoff P α) := by
  intro T T' h
  unfold chernoff
  have hT : (T : ℝ) ≤ T' := by exact_mod_cast h
  have hφ := phiChernoff_nonneg P α
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
    (by norm_num)) (pow_nonneg hφ _)
  have h1 : (0 : ℝ) ≤ α ^ 2 / 4 := by positivity
  have h2 : (P.eta1 : ℝ) * T + P.eta2 ≤ P.eta1 * T' + P.eta2 := by
    have := mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg P.eta1)
    linarith
  have := mul_le_mul_of_nonneg_left h2 h1
  linarith

theorem betaF_mono (P : Params) (α : ℝ) : Monotone (betaF P α) :=
  fun _ _ h => min_le_min_left _ (chernoff_mono P α h)

theorem chernoff_eq (P : Params) (α : ℝ) (T : ℕ) :
    chernoff P α T = (2 * Real.exp (-α * theta P + α ^ 2 / 4 * P.eta2)
      * phiChernoff P α ^ (P.k * 256)) * Real.exp (α ^ 2 * P.eta1 / 4 * T) := by
  unfold chernoff
  have : -α * (theta P : ℝ) + α ^ 2 / 4 * (P.eta1 * T + P.eta2)
      = (-α * theta P + α ^ 2 / 4 * P.eta2) + α ^ 2 * P.eta1 / 4 * T := by ring
  rw [this, Real.exp_add]
  ring

/-- `E[e^(t ‖r‖²)] = M(t)^(kn)`. -/
theorem avg_exp_normSq (P : Params) (t : ℝ) :
    avg (Fin P.k → Noise P.eta1) (fun r => Real.exp (t * normSqR P r))
      = (∑ s ∈ Icc (-(P.eta1 : ℤ)) P.eta1, (cbdCount P.eta1 s : ℝ) / 4 ^ P.eta1
          * Real.exp (t * (s : ℝ) ^ 2)) ^ (P.k * 256) := by
  have h1 : ∀ r : Fin P.k → Noise P.eta1, Real.exp (t * normSqR P r)
      = ∏ l, ∏ i, Real.exp (t * ((cbd (r l i) : ℝ) ^ 2)) := by
    intro r
    rw [normSqR_real]
    push_cast
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [Finset.mul_sum, Real.exp_sum]
  simp only [h1]
  rw [avg_pi (fun (l : Fin P.k) (x : Noise P.eta1) => ∏ i, Real.exp (t * ((cbd (x i) : ℝ) ^ 2)))]
  have h2 : ∀ l : Fin P.k, avg (Noise P.eta1)
      (fun x => ∏ i, Real.exp (t * ((cbd (x i) : ℝ) ^ 2)))
      = (∑ s ∈ Icc (-(P.eta1 : ℤ)) P.eta1, (cbdCount P.eta1 s : ℝ) / 4 ^ P.eta1
          * Real.exp (t * (s : ℝ) ^ 2)) ^ 256 := by
    intro l
    rw [avg_pi (fun (i : Fin 256) (c : Coins P.eta1) => Real.exp (t * ((cbd c : ℝ) ^ 2)))]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    exact avg_cbd P.eta1 (fun s => Real.exp (t * (s : ℝ) ^ 2))
  rw [Finset.prod_congr rfl fun l _ => h2 l, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← pow_mul, mul_comm]

/-- The second Chernoff bound: `Σ_{T₀ < T ≤ T₁} Pr[‖r‖² = T] e^(cT) ≤ e^(-λ(T₀+1)) M(c+λ)^(kn)`. -/
theorem tail_le (P : Params) (c lam : ℝ) (hlam : 0 ≤ lam) (T0 T1 : ℕ) :
    ∑ T ∈ Ioc T0 T1, (probNormSq P T : ℝ) * Real.exp (c * T)
      ≤ Real.exp (-lam * (T0 + 1)) * (∑ s ∈ Icc (-(P.eta1 : ℤ)) P.eta1,
          (cbdCount P.eta1 s : ℝ) / 4 ^ P.eta1 * Real.exp ((c + lam) * (s : ℝ) ^ 2)) ^ (P.k * 256) := by
  set Ω := Fin P.k → Noise P.eta1
  have h1 : ∀ T, (probNormSq P T : ℝ) * Real.exp (c * T)
      = avg Ω (fun r => if normSqR P r = T then Real.exp (c * T) else 0) := by
    intro T
    unfold probNormSq
    rw [← sum_ite_div_card, avg, div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun T _ => h1 T]
  have h2 : ∑ T ∈ Ioc T0 T1, avg Ω (fun r => if normSqR P r = T then Real.exp (c * T) else 0)
      = avg Ω (fun r => ∑ T ∈ Ioc T0 T1, if normSqR P r = T then Real.exp (c * T) else 0) := by
    unfold avg
    rw [← Finset.sum_div, Finset.sum_comm]
  rw [h2, ← avg_exp_normSq, ← avg_const_mul]
  refine avg_mono fun r => ?_
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rw [Finset.mem_Ioc] at h
    have hX : ((T0 : ℝ) + 1) ≤ normSqR P r := by exact_mod_cast h.1
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith [mul_le_mul_of_nonneg_left hX hlam]
  · positivity

end Beta

end KyberCorrectness
