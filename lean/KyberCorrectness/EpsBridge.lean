/-
  From `epsIdeal` (a probability over the coins of the idealised model) to the natural numbers
  of `EpsDefs.lean`: laws as polynomials over `ℕ`, Kronecker substitution, digits.
-/
import Mathlib
import KyberCorrectness.EpsDefs
import KyberCorrectness.Theorem1

namespace KyberCorrectness

namespace Eps

open Finset Polynomial

/-! ### Laws as polynomials -/

/-- The law of `V`, offset by `o`: `Σ_ω X^(V(ω) + o)`. -/
noncomputable def lawP {Ω : Type*} [Fintype Ω] (V : Ω → ℤ) (o : ℕ) : ℕ[X] :=
  ∑ ω, X ^ (V ω + o).toNat

theorem lawP_add {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] (V₁ : Ω₁ → ℤ) (V₂ : Ω₂ → ℤ)
    (o₁ o₂ : ℕ) (h₁ : ∀ ω, -(o₁ : ℤ) ≤ V₁ ω) (h₂ : ∀ ω, -(o₂ : ℤ) ≤ V₂ ω) :
    lawP (fun ω : Ω₁ × Ω₂ => V₁ ω.1 + V₂ ω.2) (o₁ + o₂) = lawP V₁ o₁ * lawP V₂ o₂ := by
  unfold lawP
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  dsimp only
  rw [← pow_add]
  have := h₁ a
  have := h₂ b
  congr 1
  push_cast
  omega

theorem lawP_pi {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (n : ℕ) (V : Ω → ℤ) (o : ℕ)
    (h : ∀ ω, -(o : ℤ) ≤ V ω) :
    lawP (fun ω : Fin n → Ω => ∑ t, V (ω t)) (n * o) = lawP V o ^ n := by
  rw [← Fin.prod_const]
  unfold lawP
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  apply Nat.cast_injective (R := ℤ)
  have h1 : ∑ _t : Fin n, (-(o : ℤ)) ≤ ∑ t, V (ω t) := Finset.sum_le_sum fun t _ => h (ω t)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have hs : 0 ≤ ∑ t, V (ω t) + ((n * o : ℕ) : ℤ) := by
    push_cast
    linarith
  rw [Int.toNat_of_nonneg hs, Nat.cast_sum,
    Finset.sum_congr rfl fun t _ => Int.toNat_of_nonneg (by linarith [h (ω t)] : 0 ≤ V (ω t) + o),
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul]

theorem lawP_coeff {Ω : Type*} [Fintype Ω] (V : Ω → ℤ) (o m : ℕ) :
    (lawP V o).coeff m = (univ.filter fun ω => (V ω + o).toNat = m).card := by
  unfold lawP
  rw [Polynomial.finsetSum_coeff, Finset.card_filter]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Polynomial.coeff_X_pow]
  exact if_congr eq_comm rfl rfl

theorem lawP_eval_one {Ω : Type*} [Fintype Ω] (V : Ω → ℤ) (o : ℕ) :
    (lawP V o).eval 1 = Fintype.card Ω := by
  simp [lawP, Polynomial.eval_finsetSum]

/-- Grouping a sum by the values of `φ`. -/
theorem sum_fiber {Ω M : Type*} [Fintype Ω] [AddCommMonoid M] (φ : Ω → ℤ) (s : Finset ℤ)
    (hs : ∀ ω, φ ω ∈ s) (F : ℤ → M) :
    ∑ ω, F (φ ω) = ∑ y ∈ s, (univ.filter fun ω => φ ω = y).card • F y := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun ω _ => hs ω)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_congr rfl fun ω hω => by rw [(Finset.mem_filter.1 hω).2], Finset.sum_const]

/-! ### Digits -/

theorem digits_sum (B : ℕ) (hB : 0 < B) :
    ∀ (N : ℕ) (c : ℕ → ℕ), (∀ i, c i < B) → ∀ m,
      (∑ i ∈ range N, c i * B ^ i) / B ^ m % B = if m < N then c m else 0
  | 0, c, _, m => by simp
  | N + 1, c, hc, m => by
    rw [Finset.sum_range_succ']
    have h1 : ∑ i ∈ range N, c (i + 1) * B ^ (i + 1) = B * ∑ i ∈ range N, c (i + 1) * B ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, pow_zero, mul_one, add_comm]
    cases m with
    | zero =>
      rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc 0)]
      simp
    | succ m =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt (hc 0), zero_add,
        digits_sum B hB N (fun i => c (i + 1)) (fun i => hc (i + 1)) m]
      simp only [Nat.succ_lt_succ_iff]

theorem digit_eval (r : ℕ[X]) (w m : ℕ) (h : ∀ i, r.coeff i < 2 ^ w) :
    digit (r.eval (2 ^ w)) w m = r.coeff m := by
  have hN : r.natDegree < r.natDegree + m + 1 := by omega
  unfold digit
  rw [Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft, Polynomial.eval_eq_sum_range' hN, pow_mul,
    digits_sum (2 ^ w) (by positivity) _ r.coeff h m, ite_eq_left (by omega)]

theorem coeff_le_eval_one (r : ℕ[X]) (k : ℕ) : r.coeff k ≤ r.eval 1 := by
  rw [Polynomial.eval_eq_sum_range' (n := max (r.natDegree + 1) (k + 1)) (by omega)]
  simp only [one_pow, mul_one]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))

/-- `G = 1 + X + ⋯ + X^M`. -/
noncomputable def geomP (M : ℕ) : ℕ[X] := ∑ t ∈ range (M + 1), X ^ t

theorem geomP_eval (w M : ℕ) (hw : 0 < w) : (geomP M).eval (2 ^ w) = geomB w M := by
  unfold geomP geomB
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_pow, Polynomial.eval_X]
  rw [Nat.geomSum_eq (by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw), ← pow_mul]

theorem geomP_coeff (M j : ℕ) : (geomP M).coeff j = if j ≤ M then 1 else 0 := by
  unfold geomP
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  rw [Finset.sum_ite_eq]
  simp

theorem coeff_mul_geomP (p : ℕ[X]) (M m : ℕ) (hm : m ≤ M) :
    (p * geomP M).coeff m = ∑ i ∈ range (m + 1), p.coeff i := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.1 hi
  dsimp only
  rw [geomP_coeff, ite_eq_left (by omega), mul_one]

theorem coeff_mul_geomP_le (p : ℕ[X]) (M k : ℕ) : (p * geomP M).coeff k ≤ p.eval 1 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc ∑ i ∈ range (k + 1), p.coeff i * (geomP M).coeff (k - i)
      ≤ ∑ i ∈ range (k + 1), p.coeff i := Finset.sum_le_sum fun i _ => by
        rw [geomP_coeff]
        split_ifs <;> simp
    _ ≤ p.eval 1 := by
        rw [Polynomial.eval_eq_sum_range' (n := max (p.natDegree + 1) (k + 1)) (by omega)]
        simp only [one_pow, mul_one]
        exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))

theorem sum_lt_pow (B : ℕ) (c : ℕ → ℕ) (hc : ∀ i, c i < B) :
    ∀ k, ∑ i ∈ range k, c i * B ^ i < B ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := sum_lt_pow B c hc k
    have h1 := hc k
    rw [Finset.sum_range_succ, pow_succ]
    calc ∑ i ∈ range k, c i * B ^ i + c k * B ^ k < B ^ k + c k * B ^ k := by omega
      _ = (c k + 1) * B ^ k := by ring
      _ ≤ B * B ^ k := Nat.mul_le_mul_right _ h1
      _ = B ^ k * B := mul_comm _ _

theorem eval_mod (r : ℕ[X]) (B : ℕ) (h : ∀ i, r.coeff i < B) (k : ℕ) :
    r.eval B % B ^ k = ∑ i ∈ range k, r.coeff i * B ^ i := by
  have hN : r.natDegree < r.natDegree + k + 1 := by omega
  rw [Polynomial.eval_eq_sum_range' hN, ← Finset.sum_range_add_sum_Ico _ (by omega : k ≤ r.natDegree + k + 1)]
  have hd : B ^ k ∣ ∑ i ∈ Ico k (r.natDegree + k + 1), r.coeff i * B ^ i :=
    Finset.dvd_sum fun i hi => Dvd.dvd.mul_left (pow_dvd_pow B (Finset.mem_Ico.1 hi).1) _
  obtain ⟨t, ht⟩ := hd
  rw [ht, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (sum_lt_pow B r.coeff h k)]

theorem sum_range_coeff_le (p : ℕ[X]) (n : ℕ) : ∑ i ∈ range n, p.coeff i ≤ p.eval 1 := by
  rw [Polynomial.eval_eq_sum_range' (n := max (p.natDegree + 1) n) (by omega)]
  simp only [one_pow, mul_one]
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))

/-- The digits `0, …, m` of `p`, as a polynomial. -/
noncomputable def lowP (p : ℕ[X]) (m : ℕ) : ℕ[X] := ∑ i ∈ range (m + 1), C (p.coeff i) * X ^ i

theorem lowP_coeff (p : ℕ[X]) (m i : ℕ) (hi : i ≤ m) : (lowP p m).coeff i = p.coeff i := by
  unfold lowP
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (by omega))]

theorem lowP_eval (p : ℕ[X]) (m B : ℕ) :
    (lowP p m).eval B = ∑ i ∈ range (m + 1), p.coeff i * B ^ i := by
  unfold lowP
  simp [Polynomial.eval_finsetSum]

/-- Counting outcomes with `V ≤ z` from the law. -/
theorem card_le_eq_coeff {Ω : Type*} [Fintype Ω] (V : Ω → ℤ) (o : ℕ) (h : ∀ ω, -(o : ℤ) ≤ V ω)
    (z : ℤ) (hz : -(o : ℤ) ≤ z) (M : ℕ) (hM : (z + o).toNat ≤ M) :
    (univ.filter fun ω => V ω ≤ z).card = (lawP V o * geomP M).coeff (z + o).toNat := by
  rw [coeff_mul_geomP _ _ _ hM, Finset.card_eq_sum_card_fiberwise
    (f := fun ω => (V ω + o).toNat) (s := univ.filter fun ω => V ω ≤ z)
    (t := range ((z + o).toNat + 1))
    (fun ω hω => by
      have hV : V ω ≤ z := (Finset.mem_filter.1 hω).2
      have := h ω
      show (V ω + o).toNat ∈ range ((z + o).toNat + 1)
      exact Finset.mem_range.2 (by omega))]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [lawP_coeff]
  congr 1
  ext ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
  have := h ω
  constructor
  · exact fun h2 => h2.2
  · intro h2
    exact ⟨by omega, h2⟩

end Eps

end KyberCorrectness
