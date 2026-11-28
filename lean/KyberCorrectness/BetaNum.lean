/-
  Numerical evaluation of `β(T₀)` and of the tail term of `ε_≥2` (paper, Section 4.3).

  The exponentials are enclosed by Taylor's formula (`Real.exp_bound`) and `e > 2.7182818283`;
  everything else is exact rational arithmetic, checked by the kernel.
-/
import Mathlib
import KyberCorrectness.Beta

namespace KyberCorrectness

namespace BetaNum

open Finset Beta

/-! ### Enclosures of `exp` -/

/-- `Σ_{i < 12} x^i / i!`. -/
def taylorQ (x : ℚ) : ℚ := ∑ i ∈ range 12, x ^ i / (Nat.factorial i : ℚ)

/-- The remainder bound of `Real.exp_bound` for `n = 12`. -/
def remQ (x : ℚ) : ℚ := x ^ 12 * (13 / ((Nat.factorial 12 : ℚ) * 12))

theorem taylorQ_cast (x : ℚ) :
    ((taylorQ x : ℚ) : ℝ) = ∑ i ∈ range 12, (x : ℝ) ^ i / (Nat.factorial i : ℝ) := by
  unfold taylorQ
  push_cast
  rfl

theorem exp_bound12 (x : ℚ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    |Real.exp x - ((taylorQ x : ℚ) : ℝ)| ≤ ((remQ x : ℚ) : ℝ) := by
  have hx : |(x : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by exact_mod_cast h0)]
    exact_mod_cast h1
  have h := Real.exp_bound hx (n := 12) (by norm_num)
  rw [taylorQ_cast]
  refine h.trans (le_of_eq ?_)
  rw [abs_of_nonneg (by exact_mod_cast h0)]
  unfold remQ
  push_cast
  norm_num

theorem exp_le (x : ℚ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (U : ℚ) (hU : taylorQ x + remQ x ≤ U) :
    Real.exp x ≤ U := by
  have h := exp_bound12 x h0 h1
  rw [abs_le] at h
  have hU' : ((taylorQ x : ℚ) : ℝ) + ((remQ x : ℚ) : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU
  linarith [h.2]

/-- `e > 2.7182818283`. -/
def dQ : ℚ := 27182818283 / 10000000000

theorem exp_ge (m : ℕ) (f : ℚ) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (L : ℚ)
    (hpos : 0 ≤ taylorQ f - remQ f) (hL : L ≤ dQ ^ m * (taylorQ f - remQ f)) :
    (L : ℝ) ≤ Real.exp ((m : ℝ) + f) := by
  have h := exp_bound12 f hf0 hf1
  rw [abs_le] at h
  have he : (dQ : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    unfold dQ
    push_cast
    linarith
  have hd0 : (0 : ℝ) ≤ dQ := by unfold dQ; norm_num
  have hpos' : (0 : ℝ) ≤ ((taylorQ f - remQ f : ℚ) : ℝ) := by exact_mod_cast hpos
  have h1 : ((taylorQ f - remQ f : ℚ) : ℝ) ≤ Real.exp f := by
    push_cast
    linarith [h.1]
  have h2 : (dQ : ℝ) ^ m ≤ Real.exp 1 ^ m := pow_le_pow_left₀ hd0 he m
  rw [Real.exp_add, ← Real.exp_one_pow]
  have hL' : (L : ℝ) ≤ (dQ : ℝ) ^ m * ((taylorQ f - remQ f : ℚ) : ℝ) := by exact_mod_cast hL
  refine hL'.trans (mul_le_mul h2 h1 hpos' (pow_nonneg (Real.exp_pos 1).le m))

/-! ### `φ(α)` -/

/-- The rational bound on the summand of `φ` at `x`, given `exp(c) ≤ U`. -/
def phiQ (P : Params) (U : ℚ) (x : Zq) : ℚ :=
  ∑ e ∈ Icc (-(P.eta2 : ℤ)) P.eta2, (cbdCount P.eta2 e : ℚ) / 4 ^ P.eta2
    * U ^ ((e + cerr P.du ((e + (x.val : ℤ)) % 3329).toNat) ^ 2).toNat

theorem exp_mul_sq (c : ℝ) (j : ℤ) : Real.exp (c * (j : ℝ) ^ 2) = Real.exp c ^ (j ^ 2).toNat := by
  rw [← Real.exp_nat_mul]
  congr 1
  have : ((j ^ 2).toNat : ℝ) = (j : ℝ) ^ 2 := by
    have h := Int.toNat_of_nonneg (sq_nonneg j)
    exact_mod_cast h
  rw [this]
  ring

theorem phi_le (P : Params) (a : ℚ) (U phib : ℚ) (hU : Real.exp ((a : ℝ) ^ 2 * P.eta1 / 4) ≤ U)
    (hphi : ∀ x : Zq, phiQ P U x ≤ phib) : phiChernoff P a ≤ phib := by
  unfold phiChernoff
  refine Finset.sup'_le _ _ fun x _ => ?_
  have hc0 : 0 ≤ Real.exp ((a : ℝ) ^ 2 * P.eta1 / 4) := (Real.exp_pos _).le
  have h1 : ∀ e ∈ Icc (-(P.eta2 : ℤ)) P.eta2,
      (cbdCount P.eta2 e : ℝ) / 4 ^ P.eta2 * Real.exp ((a : ℝ) ^ 2 * P.eta1 / 4
        * ((e + cerr P.du ((e + (x.val : ℤ)) % 3329).toNat : ℤ) : ℝ) ^ 2)
      ≤ (((cbdCount P.eta2 e : ℚ) / 4 ^ P.eta2
          * U ^ ((e + cerr P.du ((e + (x.val : ℤ)) % 3329).toNat) ^ 2).toNat : ℚ) : ℝ) := by
    intro e _
    rw [exp_mul_sq]
    push_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc0 hU _) (by positivity)
  refine (Finset.sum_le_sum h1).trans ?_
  have h2 := hphi x
  unfold phiQ at h2
  have h3 : ((∑ e ∈ Icc (-(P.eta2 : ℤ)) P.eta2, (cbdCount P.eta2 e : ℚ) / 4 ^ P.eta2
      * U ^ ((e + cerr P.du ((e + (x.val : ℤ)) % 3329).toNat) ^ 2).toNat : ℚ) : ℝ)
      ≤ (phib : ℝ) := by exact_mod_cast h2
  rw [Rat.cast_sum] at h3
  exact h3

/-! ### `β(T₀)` and the tail -/

/-- The common factor `K = 2 e^(-αθ + α²η₂/4) φ^(kn)`, bounded by `2 φ̄^(kn) / L₀`. -/
theorem K_le (P : Params) (a : ℚ) (phib L0 : ℚ) (hphi : phiChernoff P a ≤ phib)
    (hL0p : 0 < L0)
    (hL0 : (L0 : ℝ) ≤ Real.exp ((a : ℝ) * theta P - (a : ℝ) ^ 2 / 4 * P.eta2)) :
    2 * Real.exp (-(a : ℝ) * theta P + (a : ℝ) ^ 2 / 4 * P.eta2) * phiChernoff P a ^ (P.k * 256)
      ≤ 2 / (L0 : ℝ) * (phib : ℝ) ^ (P.k * 256) := by
  have hL0' : (0 : ℝ) < L0 := by exact_mod_cast hL0p
  have h1 : Real.exp (-(a : ℝ) * theta P + (a : ℝ) ^ 2 / 4 * P.eta2) ≤ 1 / (L0 : ℝ) := by
    rw [show -(a : ℝ) * theta P + (a : ℝ) ^ 2 / 4 * P.eta2
        = -((a : ℝ) * theta P - (a : ℝ) ^ 2 / 4 * P.eta2) by ring, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hL0' hL0
  have hφ := phiChernoff_nonneg P a
  have h2 : phiChernoff P a ^ (P.k * 256) ≤ (phib : ℝ) ^ (P.k * 256) :=
    pow_le_pow_left₀ hφ hphi _
  calc 2 * Real.exp (-(a : ℝ) * theta P + (a : ℝ) ^ 2 / 4 * P.eta2) * phiChernoff P a ^ (P.k * 256)
      ≤ 2 * (1 / (L0 : ℝ)) * (phib : ℝ) ^ (P.k * 256) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (pow_nonneg hφ _)
        positivity
    _ = 2 / (L0 : ℝ) * (phib : ℝ) ^ (P.k * 256) := by ring

theorem beta0_le (P : Params) (a : ℚ) (phib L0 U : ℚ) (T0 : ℕ) (hphi : phiChernoff P a ≤ phib)
    (hL0p : 0 < L0)
    (hL0 : (L0 : ℝ) ≤ Real.exp ((a : ℝ) * theta P - (a : ℝ) ^ 2 / 4 * P.eta2))
    (hU : Real.exp ((a : ℝ) ^ 2 * P.eta1 / 4) ≤ U) :
    betaF P a T0 ≤ 2 / (L0 : ℝ) * (phib : ℝ) ^ (P.k * 256) * (U : ℝ) ^ T0 := by
  refine (min_le_right _ _).trans ?_
  rw [chernoff_eq]
  have hK := K_le P a phib L0 hphi hL0p hL0
  have h3 : Real.exp ((a : ℝ) ^ 2 * P.eta1 / 4 * T0) ≤ (U : ℝ) ^ T0 := by
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hU T0
  have hb0 : (0 : ℝ) ≤ phib := (phiChernoff_nonneg P a).trans hphi
  have hL0' : (0 : ℝ) < L0 := by exact_mod_cast hL0p
  exact mul_le_mul hK h3 (Real.exp_pos _).le (by positivity)

/-- The rational bound on `M(t) = E[e^(t B²)]`, given `exp(t) ≤ U`. -/
def MQ (P : Params) (U : ℚ) : ℚ :=
  ∑ s ∈ Icc (-(P.eta1 : ℤ)) P.eta1, (cbdCount P.eta1 s : ℚ) / 4 ^ P.eta1 * U ^ (s ^ 2).toNat

theorem tail_le_num (P : Params) (a lam : ℚ) (hlam : 0 ≤ lam) (phib L0 U2 Mb L1 : ℚ) (T0 T1 : ℕ)
    (hphi : phiChernoff P a ≤ phib) (hL0p : 0 < L0)
    (hL0 : (L0 : ℝ) ≤ Real.exp ((a : ℝ) * theta P - (a : ℝ) ^ 2 / 4 * P.eta2))
    (hU2 : Real.exp ((a : ℝ) ^ 2 * P.eta1 / 4 + lam) ≤ U2) (hM : MQ P U2 ≤ Mb)
    (hL1p : 0 < L1) (hL1 : (L1 : ℝ) ≤ Real.exp ((lam : ℝ) * (T0 + 1))) :
    ∑ T ∈ Ioc T0 T1, (probNormSq P T : ℝ) * betaF P a T
      ≤ 2 / (L0 : ℝ) * (phib : ℝ) ^ (P.k * 256) * (1 / (L1 : ℝ)) * (Mb : ℝ) ^ (P.k * 256) := by
  set K := 2 * Real.exp (-(a : ℝ) * theta P + (a : ℝ) ^ 2 / 4 * P.eta2)
    * phiChernoff P a ^ (P.k * 256) with hKdef
  have hK0 : 0 ≤ K := by
    have := phiChernoff_nonneg P a
    positivity
  have h1 : ∀ T ∈ Ioc T0 T1, (probNormSq P T : ℝ) * betaF P a T
      ≤ K * ((probNormSq P T : ℝ) * Real.exp ((a : ℝ) ^ 2 * P.eta1 / 4 * T)) := by
    intro T _
    have hp : (0 : ℝ) ≤ (probNormSq P T : ℝ) := by
      unfold probNormSq
      exact_mod_cast prob_nonneg _
    calc (probNormSq P T : ℝ) * betaF P a T ≤ (probNormSq P T : ℝ) * chernoff P a T :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hp
      _ = K * ((probNormSq P T : ℝ) * Real.exp ((a : ℝ) ^ 2 * P.eta1 / 4 * T)) := by
          rw [chernoff_eq, hKdef]
          ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  have ht := tail_le P ((a : ℝ) ^ 2 * P.eta1 / 4) lam (by exact_mod_cast hlam) T0 T1
  have hK := K_le P a phib L0 hphi hL0p hL0
  have hL1' : (0 : ℝ) < L1 := by exact_mod_cast hL1p
  have he : Real.exp (-(lam : ℝ) * (T0 + 1)) ≤ 1 / (L1 : ℝ) := by
    rw [show -(lam : ℝ) * (T0 + 1) = -((lam : ℝ) * (T0 + 1)) by ring, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hL1' hL1
  have hU20 : 0 ≤ Real.exp ((a : ℝ) ^ 2 * P.eta1 / 4 + lam) := (Real.exp_pos _).le
  have hMs : ∑ s ∈ Icc (-(P.eta1 : ℤ)) P.eta1, (cbdCount P.eta1 s : ℝ) / 4 ^ P.eta1
      * Real.exp (((a : ℝ) ^ 2 * P.eta1 / 4 + lam) * (s : ℝ) ^ 2) ≤ (Mb : ℝ) := by
    have h2 : ∀ s ∈ Icc (-(P.eta1 : ℤ)) P.eta1, (cbdCount P.eta1 s : ℝ) / 4 ^ P.eta1
        * Real.exp (((a : ℝ) ^ 2 * P.eta1 / 4 + lam) * (s : ℝ) ^ 2)
        ≤ (((cbdCount P.eta1 s : ℚ) / 4 ^ P.eta1 * U2 ^ (s ^ 2).toNat : ℚ) : ℝ) := by
      intro s _
      rw [exp_mul_sq]
      push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU20 hU2 _) (by positivity)
    refine (Finset.sum_le_sum h2).trans ?_
    have hM' : ((MQ P U2 : ℚ) : ℝ) ≤ (Mb : ℝ) := by exact_mod_cast hM
    unfold MQ at hM'
    push_cast at hM' ⊢
    exact hM'
  have hM0 : 0 ≤ ∑ s ∈ Icc (-(P.eta1 : ℤ)) P.eta1, (cbdCount P.eta1 s : ℝ) / 4 ^ P.eta1
      * Real.exp (((a : ℝ) ^ 2 * P.eta1 / 4 + lam) * (s : ℝ) ^ 2) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hMn := pow_le_pow_left₀ hM0 hMs (P.k * 256)
  have hb0 : (0 : ℝ) ≤ phib := (phiChernoff_nonneg P a).trans hphi
  have hL0' : (0 : ℝ) < L0 := by exact_mod_cast hL0p
  calc K * ∑ T ∈ Ioc T0 T1, (probNormSq P T : ℝ) * Real.exp ((a : ℝ) ^ 2 * P.eta1 / 4 * T)
      ≤ K * (Real.exp (-(lam : ℝ) * (T0 + 1)) * (∑ s ∈ Icc (-(P.eta1 : ℤ)) P.eta1,
          (cbdCount P.eta1 s : ℝ) / 4 ^ P.eta1
            * Real.exp (((a : ℝ) ^ 2 * P.eta1 / 4 + lam) * (s : ℝ) ^ 2)) ^ (P.k * 256)) :=
        mul_le_mul_of_nonneg_left ht hK0
    _ ≤ (2 / (L0 : ℝ) * (phib : ℝ) ^ (P.k * 256)) * ((1 / (L1 : ℝ)) * (Mb : ℝ) ^ (P.k * 256)) := by
        apply mul_le_mul hK (mul_le_mul he hMn (pow_nonneg hM0 _) (by positivity))
          (mul_nonneg (Real.exp_pos _).le (pow_nonneg hM0 _))
        positivity
    _ = 2 / (L0 : ℝ) * (phib : ℝ) ^ (P.k * 256) * (1 / (L1 : ℝ)) * (Mb : ℝ) ^ (P.k * 256) := by
        ring

end BetaNum

end KyberCorrectness
