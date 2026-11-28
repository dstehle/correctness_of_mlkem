/-
  The Fourier constants `ρ_a` (paper, Section 4.1), part 2: fixed-point complex arithmetic with
  rigorous error bounds, used to evaluate `ρ_a` for `a = ±2^du`, where it is largest.

  * `ξ = e^(2πi/q)` is enclosed by Taylor's formula and the bounds on `π` of Mathlib;
  * the powers `ξ^m` and the geometric sums `Σ_k ξ^(m + k v)` are computed by repeated
    multiplication at scale `2^64`, with an explicit error bound (`walk_spec`).
-/
import Mathlib
import KyberCorrectness.Rho

namespace KyberCorrectness

namespace RhoP

open Finset

/-! ### Fixed-point complex numbers -/

/-- The scale `2^64`. -/
def S : ℤ := 18446744073709551616

theorem S_pos : (0 : ℝ) < (S : ℝ) := by norm_num [S]

/-- `(x + y i) / S`. -/
noncomputable def toC (p : ℤ × ℤ) : ℂ := ⟨(p.1 : ℝ) / S, (p.2 : ℝ) / S⟩

/-- Product, rounded down. -/
def mulR (p r : ℤ × ℤ) : ℤ × ℤ :=
  ((p.1 * r.1 - p.2 * r.2) / S, (p.1 * r.2 + p.2 * r.1) / S)

def addP (p r : ℤ × ℤ) : ℤ × ℤ := (p.1 + r.1, p.2 + r.2)

theorem toC_add (p r : ℤ × ℤ) : toC (addP p r) = toC p + toC r := by
  apply Complex.ext <;> simp [toC, addP] <;> ring

theorem toC_one : toC (S, 0) = 1 := by
  apply Complex.ext <;> simp [toC, S_pos.ne']

theorem toC_zero : toC (0, 0) = 0 := by
  apply Complex.ext <;> simp [toC]

/-- Rounding down loses less than one unit. -/
theorem floor_err (n : ℤ) : |((n / S : ℤ) : ℝ) - (n : ℝ) / S| ≤ 1 := by
  have h1 : S * (n / S) + n % S = n := by rw [Int.emod_def]; ring
  have h2 : 0 ≤ n % S := Int.emod_nonneg n (by norm_num [S])
  have h3 : n % S < S := Int.emod_lt_of_pos n (by norm_num [S])
  have hS := S_pos
  have hS' : (S : ℝ) ≠ 0 := hS.ne'
  have hc : (n : ℝ) = (S : ℝ) * ((n / S : ℤ) : ℝ) + ((n % S : ℤ) : ℝ) := by
    exact_mod_cast h1.symm
  have h2' : (0 : ℝ) ≤ ((n % S : ℤ) : ℝ) := by exact_mod_cast h2
  have h3' : ((n % S : ℤ) : ℝ) < S := by exact_mod_cast h3
  have e : ((n / S : ℤ) : ℝ) - (n : ℝ) / S = -(((n % S : ℤ) : ℝ) / S) := by
    rw [hc]
    field_simp
    ring
  rw [e, abs_neg, abs_of_nonneg (div_nonneg h2' hS.le), div_le_one hS]
  exact h3'.le

theorem norm_le_re_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z

theorem mulR_err (p r : ℤ × ℤ) : ‖toC (mulR p r) - toC p * toC r‖ ≤ 2 / S := by
  refine (norm_le_re_im _).trans ?_
  have hS := S_pos
  have hS' : (S : ℝ) ≠ 0 := hS.ne'
  have hre : (toC (mulR p r) - toC p * toC r).re
      = ((((p.1 * r.1 - p.2 * r.2) / S : ℤ) : ℝ) - ((p.1 * r.1 - p.2 * r.2 : ℤ) : ℝ) / S) / S := by
    simp only [toC, mulR, Complex.sub_re, Complex.mul_re]
    push_cast
    field_simp
  have him : (toC (mulR p r) - toC p * toC r).im
      = ((((p.1 * r.2 + p.2 * r.1) / S : ℤ) : ℝ) - ((p.1 * r.2 + p.2 * r.1 : ℤ) : ℝ) / S) / S := by
    simp only [toC, mulR, Complex.sub_im, Complex.mul_im]
    push_cast
    field_simp
  rw [hre, him, abs_div, abs_div, abs_of_pos hS, ← add_div,
    div_le_div_iff_of_pos_right hS]
  have := floor_err (p.1 * r.1 - p.2 * r.2)
  have := floor_err (p.1 * r.2 + p.2 * r.1)
  linarith

/-! ### Walks: repeated multiplication -/

/-- One step: `(cur, sum) ↦ (cur · st, sum + cur)`. -/
def stepF (st : ℤ × ℤ) (x : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) :=
  (mulR x.1 st, addP x.2 x.1)

theorem walk_spec (st : ℤ × ℤ) (v : Zq) (δ : ℝ) (hst : ‖toC st - ech v‖ ≤ δ) :
    ∀ (n : ℕ) (x : (ℤ × ℤ) × (ℤ × ℤ)) (m : Zq) (ε : ℝ), ‖toC x.1 - ech m‖ ≤ ε →
      ε + n * (2 * δ + 2 / S) ≤ 1 →
      ‖toC ((stepF st)^[n] x).1 - ech (m + n * v)‖ ≤ ε + n * (2 * δ + 2 / S) ∧
      ‖toC ((stepF st)^[n] x).2 - (toC x.2 + ∑ k ∈ range n, ech (m + k * v))‖
        ≤ n * ε + n * n * (2 * δ + 2 / S) := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hst
  have hS := S_pos
  intro n
  induction n with
  | zero =>
    intro x m ε hx _
    refine ⟨by simpa using hx, by simp⟩
  | succ n ih =>
    intro x m ε hx hle
    have hε : 0 ≤ ε := (norm_nonneg _).trans hx
    have hη : 0 ≤ 2 * δ + 2 / S := by positivity
    set η := 2 * δ + 2 / S with hηdef
    have hε1 : ε ≤ 1 := by
      have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * η := by positivity
      linarith
    -- the first step
    have hcur : ‖toC (stepF st x).1 - ech (m + v)‖ ≤ ε + η := by
      simp only [stepF]
      rw [ech_add]
      have hn1 : ‖toC x.1‖ ≤ 2 := by
        have := norm_sub_norm_le (toC x.1) (ech m)
        rw [norm_ech] at this
        linarith
      calc ‖toC (mulR x.1 st) - ech m * ech v‖
          ≤ ‖toC (mulR x.1 st) - toC x.1 * toC st‖ + ‖toC x.1 * (toC st - ech v)‖
            + ‖(toC x.1 - ech m) * ech v‖ := by
            have e : toC (mulR x.1 st) - ech m * ech v
                = (toC (mulR x.1 st) - toC x.1 * toC st) + toC x.1 * (toC st - ech v)
                  + (toC x.1 - ech m) * ech v := by ring
            rw [e]
            exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
        _ ≤ 2 / S + 2 * δ + ε := by
            rw [norm_mul, norm_mul, norm_ech, mul_one]
            have h1 := mulR_err x.1 st
            have h2 : ‖toC x.1‖ * ‖toC st - ech v‖ ≤ 2 * δ :=
              mul_le_mul hn1 hst (norm_nonneg _) (by norm_num)
            linarith
        _ = ε + η := by rw [hηdef]; ring
    have hle' : (ε + η) + n * η ≤ 1 := by
      push_cast at hle
      linarith
    obtain ⟨ih1, ih2⟩ := ih (stepF st x) (m + v) (ε + η) hcur hle'
    rw [Function.iterate_succ_apply]
    constructor
    · have e : m + v + (n : Zq) * v = m + ((n + 1 : ℕ) : Zq) * v := by push_cast; ring
      rw [e] at ih1
      refine ih1.trans (le_of_eq ?_)
      push_cast
      ring
    · have e : toC (stepF st x).2 + ∑ k ∈ range n, ech (m + v + (k : Zq) * v)
          = toC x.2 + ∑ k ∈ range (n + 1), ech (m + (k : Zq) * v)
            + (toC x.1 - ech m) := by
        rw [Finset.sum_range_succ']
        simp only [stepF, toC_add]
        have : ∀ k ∈ range n, ech (m + v + (k : Zq) * v) = ech (m + ((k + 1 : ℕ) : Zq) * v) := by
          intro k _
          congr 1
          push_cast
          ring
        rw [Finset.sum_congr rfl this]
        simp only [Nat.cast_zero, zero_mul, add_zero]
        ring
      rw [e] at ih2
      have h3 : ‖toC ((stepF st)^[n] (stepF st x)).2
          - (toC x.2 + ∑ k ∈ range (n + 1), ech (m + (k : Zq) * v))‖
          ≤ ‖toC ((stepF st)^[n] (stepF st x)).2
            - (toC x.2 + ∑ k ∈ range (n + 1), ech (m + (k : Zq) * v) + (toC x.1 - ech m))‖
            + ‖toC x.1 - ech m‖ := by
        have e2 : toC ((stepF st)^[n] (stepF st x)).2
            - (toC x.2 + ∑ k ∈ range (n + 1), ech (m + (k : Zq) * v))
            = (toC ((stepF st)^[n] (stepF st x)).2
              - (toC x.2 + ∑ k ∈ range (n + 1), ech (m + (k : Zq) * v) + (toC x.1 - ech m)))
              + (toC x.1 - ech m) := by ring
        rw [e2]
        exact norm_add_le _ _
      refine h3.trans ?_
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      push_cast
      nlinarith [ih2, hx, mul_nonneg hn0 hη, mul_nonneg hn0 hε]

/-! ### The base point `ξ = e^(2πi/q)` -/

def Z1 : ℤ × ℤ := (18446711217175850750, 34816534248922358)

def Z1c : ℤ × ℤ := (Z1.1, -Z1.2)

theorem ech_one_eq :
    ech 1 = ⟨Real.cos (2 * Real.pi / 3329), Real.sin (2 * Real.pi / 3329)⟩ := by
  have h : ech (1 : Zq) = Complex.exp (((2 * Real.pi / 3329 : ℝ) : ℂ) * Complex.I) := by
    rw [show (1 : Zq) = ((1 : ℤ) : Zq) by simp, ech_intCast, xi]
    refine congrArg Complex.exp ?_
    push_cast
    ring
  rw [h]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re]
  · rw [Complex.exp_ofReal_mul_I_im]

/-- The error on `ξ`. -/
def δ1 : ℚ := 2 / 10 ^ 12

theorem Z1_spec : ‖toC Z1 - ech 1‖ ≤ (δ1 : ℝ) := by
  refine (norm_le_re_im _).trans ?_
  rw [ech_one_eq]
  simp only [toC, Z1, Complex.sub_re, Complex.sub_im, δ1, S]
  set θ := 2 * Real.pi / 3329 with hθ
  have hp1 := Real.pi_gt_d20
  have hp2 := Real.pi_lt_d20
  norm_num at hp1 hp2
  have hlo : 2 * (314159265358979323846 / 100000000000000000000) / 3329 < θ := by
    rw [hθ]
    have : (0 : ℝ) < 3329 := by norm_num
    rw [div_lt_div_iff_of_pos_right this]
    linarith
  have hhi : θ < 2 * (314159265358979323847 / 100000000000000000000) / 3329 := by
    rw [hθ]
    have : (0 : ℝ) < 3329 := by norm_num
    rw [div_lt_div_iff_of_pos_right this]
    linarith
  have hθ0 : 0 < θ := lt_trans (by norm_num) hlo
  have hθ1 : |θ| ≤ 1 := by
    rw [abs_of_pos hθ0]
    exact hhi.le.trans (by norm_num)
  have hc := Real.cos_bound hθ1
  have hs := Real.sin_bound hθ1
  rw [abs_of_pos hθ0] at hc hs
  rw [abs_le] at hc hs
  have h2lo := pow_le_pow_left₀ (by norm_num) hlo.le 2
  have h2hi := pow_le_pow_left₀ hθ0.le hhi.le 2
  have h3lo := pow_le_pow_left₀ (by norm_num) hlo.le 3
  have h3hi := pow_le_pow_left₀ hθ0.le hhi.le 3
  have h4hi := pow_le_pow_left₀ hθ0.le hhi.le 4
  have h5hi := pow_le_pow_left₀ hθ0.le hhi.le 5
  have k2l : (35623135793886303749640103054583037 / 10 ^ 40 : ℝ) ≤ θ ^ 2 :=
    le_trans (by norm_num) h2lo
  have k2u : θ ^ 2 ≤ (35623135793886303749866886980584271 / 10 ^ 40 : ℝ) :=
    le_trans h2hi (by norm_num)
  have k3l : (67235435090360359748376236291967 / 10 ^ 40 : ℝ) ≤ θ ^ 3 :=
    le_trans (by norm_num) h3lo
  have k3u : θ ^ 3 ≤ (33617717545180179874509143701351 / (5 * 10 ^ 39) : ℝ) :=
    le_trans h3hi (by norm_num)
  have k4u : θ ^ 4 ≤ (126900780378966357652049197551 / 10 ^ 40 : ℝ) :=
    le_trans h4hi (by norm_num)
  have k5u : θ ^ 5 ≤ (29939212929811691736101599 / (125 * 10 ^ 37) : ℝ) :=
    le_trans h5hi (by norm_num)
  have h40 : 0 ≤ θ ^ 4 := by positivity
  have h50 : 0 ≤ θ ^ 5 := by positivity
  have hlo' : (2 * (314159265358979323846 / 100000000000000000000) / 3329 : ℝ) ≤ θ := hlo.le
  have hhi' : θ ≤ (2 * (314159265358979323847 / 100000000000000000000) / 3329 : ℝ) := hhi.le
  have e1 : |(18446711217175850750 : ℝ) / 18446744073709551616 - Real.cos θ| ≤ 13 / 10 ^ 13 := by
    rw [abs_le]
    constructor <;> linarith [hc.1, hc.2]
  have e2 : |(34816534248922358 : ℝ) / 18446744073709551616 - Real.sin θ| ≤ 7 / 10 ^ 13 := by
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2]
  push_cast
  have : (13 : ℝ) / 10 ^ 13 + 7 / 10 ^ 13 = 2 / 10 ^ 12 := by norm_num
  linarith

theorem Z1c_spec : ‖toC Z1c - ech (-1)‖ ≤ (δ1 : ℝ) := by
  have h : toC Z1c - ech (-1) = (starRingEnd ℂ) (toC Z1 - ech 1) := by
    rw [map_sub, ← Kappa.conj_ech]
    congr 1
    apply Complex.ext <;> simp [toC, Z1c, neg_div]
  rw [h, Complex.norm_conj]
  exact Z1_spec

/-! ### Powers of `ξ` -/

/-- The error of one step. -/
noncomputable def η1 : ℝ := 2 * (δ1 : ℝ) + 2 / S

theorem η1_nonneg : 0 ≤ η1 := by
  unfold η1 δ1
  have := S_pos
  positivity

/-- An approximation of `ξ^m`, by `|cen m|` multiplications by `ξ` or `ξ⁻¹`. -/
def apx (m : Zq) : ℤ × ℤ :=
  if 0 ≤ cenZ m then ((stepF Z1)^[(cenZ m).toNat] ((S, 0), (0, 0))).1
  else ((stepF Z1c)^[(-cenZ m).toNat] ((S, 0), (0, 0))).1

theorem η1_small : 1664 * η1 ≤ 1 := by
  unfold η1 δ1 S
  norm_num

theorem apx_spec (m : Zq) : ‖toC (apx m) - ech m‖ ≤ |(cenZ m : ℝ)| * η1 := by
  have hb : |(cenZ m : ℝ)| ≤ 1664 := by exact_mod_cast Rho.abs_cenZ_le m
  have h0 : ‖toC (S, 0) - ech 0‖ ≤ 0 := by rw [toC_one, ech_zero, sub_self, norm_zero]
  have hη := η1_nonneg
  unfold apx
  split_ifs with h
  · have hn : ((cenZ m).toNat : ℝ) = |(cenZ m : ℝ)| := by
      rw [abs_of_nonneg (by exact_mod_cast h)]
      exact_mod_cast Int.toNat_of_nonneg h
    have hle : (0 : ℝ) + ((cenZ m).toNat : ℝ) * (2 * (δ1 : ℝ) + 2 / S) ≤ 1 := by
      rw [hn, zero_add]
      exact (mul_le_mul_of_nonneg_right hb hη).trans η1_small
    obtain ⟨h1, -⟩ := walk_spec Z1 1 δ1 Z1_spec (cenZ m).toNat ((S, 0), (0, 0)) 0 0 h0 hle
    have e : (0 : Zq) + ((cenZ m).toNat : Zq) * 1 = m := by
      rw [zero_add, mul_one]
      have : (((cenZ m).toNat : ℕ) : Zq) = (((cenZ m).toNat : ℤ) : Zq) := (Int.cast_natCast _).symm
      rw [this, Int.toNat_of_nonneg h, Rho.cast_cenZ]
    rw [e, zero_add, hn] at h1
    exact h1
  · push Not at h
    have hn : ((-cenZ m).toNat : ℝ) = |(cenZ m : ℝ)| := by
      rw [abs_of_neg (by exact_mod_cast h)]
      have : ((-cenZ m).toNat : ℤ) = -cenZ m := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have hle : (0 : ℝ) + ((-cenZ m).toNat : ℝ) * (2 * (δ1 : ℝ) + 2 / S) ≤ 1 := by
      rw [hn, zero_add]
      exact (mul_le_mul_of_nonneg_right hb hη).trans η1_small
    obtain ⟨h1, -⟩ := walk_spec Z1c (-1) δ1 Z1c_spec (-cenZ m).toNat ((S, 0), (0, 0)) 0 0 h0 hle
    have e : (0 : Zq) + ((-cenZ m).toNat : Zq) * (-1) = m := by
      rw [zero_add, mul_neg_one]
      have : (((-cenZ m).toNat : ℕ) : Zq) = (((-cenZ m).toNat : ℤ) : Zq) := (Int.cast_natCast _).symm
      rw [this, Int.toNat_of_nonneg (by omega), Int.cast_neg, neg_neg, Rho.cast_cenZ]
    rw [e, zero_add, hn] at h1
    exact h1

/-! ### Regrouping `Φ_{0,a}` by exponent -/

theorem regroup {ι : Type*} (I : Finset ι) (zf : ι → ℤ) (V : ι → ℂ) (Zr : Finset ℤ)
    (h : ∀ i ∈ I, zf i ∈ Zr) :
    ∑ i ∈ I, AddMonoidAlgebra.single (zf i) (V i)
      = ∑ z ∈ Zr, AddMonoidAlgebra.single z (∑ i ∈ I, if zf i = z then V i else 0) := by
  have h1 : ∀ z, AddMonoidAlgebra.single z (∑ i ∈ I, if zf i = z then V i else 0)
      = ∑ i ∈ I, if zf i = z then AddMonoidAlgebra.single (zf i) (V i) else 0 := by
    intro z
    rw [← single_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hz
    · rw [hz]
    · exact AddMonoidAlgebra.single_zero z
  rw [Finset.sum_congr rfl fun z _ => h1 z, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (h i hi)]

/-- `ρ_a ≤ Σ_z |Φ_{0,a}(z)|`, with `Φ_{0,a}(z)` written out. -/
theorem rho_le_C (P : Params) (a : Zq) (M : ℕ)
    (hM : ∀ (c1 : Coins P.eta1) (c2 : Coins P.eta2), ∀ y ∈ Rho.Ys P,
      -cbd c1 * (cbd c2 + y) ∈ Icc (-(M : ℤ)) M) :
    rho P a ≤ ∑ z ∈ Icc (-(M : ℤ)) M, ‖∑ c1 : Coins P.eta1, ∑ c2 : Coins P.eta2, ∑ y ∈ Rho.Ys P,
      if -cbd c1 * (cbd c2 + y) = z then
        ech (a * (((cbd c1 : ℤ) : Zq) * ((cbd c2 : ℤ) : Zq)))
          / (Fintype.card (SummandCoins P) : ℂ) * Rho.fq P y (a * ((cbd c1 : ℤ) : Zq))
      else 0‖ := by
  unfold rho phiNorm
  rw [Rho.fhat_eq_phiS]
  unfold Rho.phiS
  have h1 : ∀ c1 : Coins P.eta1, ∑ x : Zq, ∑ c2 : Coins P.eta2,
      AddMonoidAlgebra.single (Kappa.Zf P (x, (c1, c2))) (Kappa.coef P 0 a (x, (c1, c2)))
      = ∑ c2 : Coins P.eta2, ∑ y ∈ Rho.Ys P, AddMonoidAlgebra.single (-cbd c1 * (cbd c2 + y))
          (ech (a * (((cbd c1 : ℤ) : Zq) * ((cbd c2 : ℤ) : Zq)))
            / (Fintype.card (SummandCoins P) : ℂ) * Rho.fq P y (a * ((cbd c1 : ℤ) : Zq))) := by
    intro c1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c2 _ => Rho.inner_eq P a c1 c2
  rw [Finset.sum_congr rfl fun c1 _ => h1 c1]
  set V : Coins P.eta1 × Coins P.eta2 × ℤ → ℂ := fun p =>
    ech (a * (((cbd p.1 : ℤ) : Zq) * ((cbd p.2.1 : ℤ) : Zq)))
      / (Fintype.card (SummandCoins P) : ℂ) * Rho.fq P p.2.2 (a * ((cbd p.1 : ℤ) : Zq)) with hV
  set zf : Coins P.eta1 × Coins P.eta2 × ℤ → ℤ := fun p => -cbd p.1 * (cbd p.2.1 + p.2.2) with hzf
  have hprod : ∀ G : Coins P.eta1 × Coins P.eta2 × ℤ → CZ,
      ∑ c1 : Coins P.eta1, ∑ c2 : Coins P.eta2, ∑ y ∈ Rho.Ys P, G (c1, c2, y)
        = ∑ p ∈ univ ×ˢ (univ ×ˢ Rho.Ys P), G p := by
    intro G
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun c1 _ => ?_
    rw [Finset.sum_product]
  have hprodC : ∀ G : Coins P.eta1 × Coins P.eta2 × ℤ → ℂ,
      ∑ c1 : Coins P.eta1, ∑ c2 : Coins P.eta2, ∑ y ∈ Rho.Ys P, G (c1, c2, y)
        = ∑ p ∈ univ ×ˢ (univ ×ˢ Rho.Ys P), G p := by
    intro G
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun c1 _ => ?_
    rw [Finset.sum_product]
  rw [hprod (fun p => AddMonoidAlgebra.single (zf p) (V p))]
  rw [regroup _ zf V (Icc (-(M : ℤ)) M) (by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_univ, true_and] at hp
    exact hM p.1 p.2.1 p.2.2 hp)]
  refine (l1_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_))
  rw [l1_single]
  exact congrArg norm (hprodC (fun p => if zf p = z then V p else 0)).symm

/-! ### Fixed-point evaluation of `Φ_{0,a}` -/

/-- Approximation of `Σ_{k < L} ξ^(-(b s)(A + k))`. -/
def sumAp (b : Zq) (s A : ℤ) (L : ℕ) : ℤ × ℤ :=
  ((stepF (apx (-(b * (s : Zq)))))^[L] (apx (-(b * (s : Zq)) * (A : Zq)), (0, 0))).2

noncomputable def εF : ℝ := 2048 * (1664 * η1) + 2048 * 2048 * (2 * (3 * η1) + 2 / S)

theorem sumAp_spec (b : Zq) (s A : ℤ) (L : ℕ) (hL : L ≤ 2048)
    (hs : |(cenZ (-(b * (s : Zq))) : ℝ)| ≤ 3) :
    ‖toC (sumAp b s A L) - ∑ k ∈ range L, ech (-(b * (s : Zq)) * ((A : Zq) + (k : Zq)))‖ ≤ εF := by
  have hη := η1_nonneg
  have hS := S_pos
  have h1 := apx_spec (-(b * (s : Zq)))
  have h2 := apx_spec (-(b * (s : Zq)) * (A : Zq))
  have hb2 : |(cenZ (-(b * (s : Zq)) * (A : Zq)) : ℝ)| ≤ 1664 := by
    exact_mod_cast Rho.abs_cenZ_le _
  have hst : ‖toC (apx (-(b * (s : Zq)))) - ech (-(b * (s : Zq)))‖ ≤ 3 * η1 :=
    h1.trans (mul_le_mul_of_nonneg_right hs hη)
  have hx : ‖toC (apx (-(b * (s : Zq)) * (A : Zq))) - ech (-(b * (s : Zq)) * (A : Zq))‖
      ≤ 1664 * η1 := h2.trans (mul_le_mul_of_nonneg_right hb2 hη)
  have hL' : (L : ℝ) ≤ 2048 := by exact_mod_cast hL
  have hsmall : 1664 * η1 + (L : ℝ) * (2 * (3 * η1) + 2 / S) ≤ 1 := by
    have : (L : ℝ) * (2 * (3 * η1) + 2 / S) ≤ 2048 * (2 * (3 * η1) + 2 / S) :=
      mul_le_mul_of_nonneg_right hL' (by positivity)
    have h3 : 1664 * η1 + 2048 * (2 * (3 * η1) + 2 / S) ≤ 1 := by
      unfold η1 δ1 S
      norm_num
    linarith
  obtain ⟨-, h4⟩ := walk_spec (apx (-(b * (s : Zq)))) (-(b * (s : Zq))) (3 * η1) hst L
    (apx (-(b * (s : Zq)) * (A : Zq)), (0, 0)) (-(b * (s : Zq)) * (A : Zq)) (1664 * η1) hx hsmall
  simp only [toC_zero, zero_add] at h4
  have e : ∀ k : ℕ, -(b * (s : Zq)) * (A : Zq) + (k : Zq) * -(b * (s : Zq))
      = -(b * (s : Zq)) * ((A : Zq) + (k : Zq)) := fun k => by ring
  simp only [e] at h4
  unfold sumAp
  refine h4.trans ?_
  unfold εF
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hp : 0 ≤ 2 * (3 * η1) + 2 / S := by positivity
  have h5 : (L : ℝ) * (1664 * η1) ≤ 2048 * (1664 * η1) :=
    mul_le_mul_of_nonneg_right hL' (by positivity)
  have h6 : (L : ℝ) * L * (2 * (3 * η1) + 2 / S) ≤ 2048 * 2048 * (2 * (3 * η1) + 2 / S) := by
    apply mul_le_mul_of_nonneg_right _ hp
    exact mul_le_mul hL' hL' hL0 (by norm_num)
  linarith

/-! ### From coins to counts -/

theorem sum_coins_fiberC {η : ℕ} (G : ℤ → ℂ) :
    ∑ c : Coins η, G (cbd c) = ∑ s ∈ Icc (-(η : ℤ)) η, (cbdCount η s : ℂ) * G s := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := Icc (-(η : ℤ)) η) (g := cbd)
    (fun c _ => Eps.cbd_mem c)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.1 hc).2], Finset.sum_const,
    card_cbd_eq, nsmul_eq_mul]

theorem sum_cbdCount (η : ℕ) : ∑ s ∈ Icc (-(η : ℤ)) η, (cbdCount η s : ℝ) = 4 ^ η := by
  have h := Rho.sum_coins_fiber (η := η) (fun _ => (1 : ℝ))
  simp only [mul_one, Finset.sum_const, Finset.card_univ, card_coins, nsmul_eq_mul] at h
  rw [← h]
  push_cast
  ring

/-! ### The exact and approximate coefficients -/

/-- A table entry `t = (y, A, L)`: the term of `Φ_{0,a}(z)` for `(s, e, t)`. -/
noncomputable def term (P : Params) (a b : Zq) (z s e : ℤ) (t : ℤ × ℤ × ℕ) : ℂ :=
  (if -s * (e + t.1) = z then ((cbdCount P.eta1 s : ℂ) * cbdCount P.eta2 e) else 0)
    * (ech (a * ((s : Zq) * (e : Zq))) / (Fintype.card (SummandCoins P) : ℂ)
      * ((1 / 3329) * ∑ k ∈ range t.2.2, ech (-(b * (s : Zq)) * ((t.2.1 : Zq) + (k : Zq)))))

noncomputable def termAp (P : Params) (a b : Zq) (z s e : ℤ) (t : ℤ × ℤ × ℕ) : ℂ :=
  (if -s * (e + t.1) = z then ((cbdCount P.eta1 s : ℂ) * cbdCount P.eta2 e) else 0)
    * (toC (apx (a * ((s : Zq) * (e : Zq)))) / (Fintype.card (SummandCoins P) : ℂ)
      * ((1 / 3329) * toC (sumAp b s t.2.1 t.2.2)))

/-- The hypotheses on a table of intervals. -/
structure Tab (P : Params) (g : Zq) (Tf : Finset (ℤ × ℤ × ℕ)) : Prop where
  hg : (2 ^ P.du : Zq) * g = 1
  hY : Rho.Ys P = Tf.image Prod.fst
  hinj : ∀ t ∈ Tf, ∀ t' ∈ Tf, t.1 = t'.1 → t = t'
  hval : ∀ t ∈ Tf, -1664 ≤ t.2.1 ∧ t.2.1 + t.2.2 ≤ 1665 ∧ t.2.2 ≤ 2048 ∧ ∀ x : Zq,
    cerr P.du x.val = t.1 ↔
      (t.2.1 ≤ cenZ ((2 ^ P.du : Zq) * x) ∧ cenZ ((2 ^ P.du : Zq) * x) < t.2.1 + t.2.2)

theorem C_eq (P : Params) (a g b : Zq) (Tf : Finset (ℤ × ℤ × ℕ)) (hT : Tab P g Tf)
    (hb : a * g = b) (z : ℤ) :
    (∑ c1 : Coins P.eta1, ∑ c2 : Coins P.eta2, ∑ y ∈ Rho.Ys P,
      if -cbd c1 * (cbd c2 + y) = z then
        ech (a * (((cbd c1 : ℤ) : Zq) * ((cbd c2 : ℤ) : Zq)))
          / (Fintype.card (SummandCoins P) : ℂ) * Rho.fq P y (a * ((cbd c1 : ℤ) : Zq))
      else 0)
      = ∑ s ∈ Icc (-(P.eta1 : ℤ)) P.eta1, ∑ e ∈ Icc (-(P.eta2 : ℤ)) P.eta2, ∑ t ∈ Tf,
          term P a b z s e t := by
  set N : ℂ := (Fintype.card (SummandCoins P) : ℂ)
  have hf : ∀ (s : ℤ) (t : ℤ × ℤ × ℕ), t ∈ Tf →
      Rho.fq P t.1 (a * (s : Zq))
        = (1 / 3329) * ∑ k ∈ range t.2.2, ech (-(b * (s : Zq)) * ((t.2.1 : Zq) + (k : Zq))) := by
    intro s t ht
    obtain ⟨h1, h2, -, h4⟩ := hT.hval t ht
    unfold Rho.fq
    rw [Rho.sum_interval P.du g hT.hg t.1 t.2.1 t.2.2 h1 h2 h4 (fun x => ech (-(a * (s : Zq) * x)))]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => congrArg ech ?_)
    rw [← hb]
    ring
  rw [sum_coins_fiberC (fun s : ℤ => ∑ c2 : Coins P.eta2, ∑ y ∈ Rho.Ys P,
      if -s * (cbd c2 + y) = z then
        ech (a * ((s : Zq) * ((cbd c2 : ℤ) : Zq))) / N * Rho.fq P y (a * (s : Zq)) else 0)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sum_coins_fiberC (fun e : ℤ => ∑ y ∈ Rho.Ys P,
      if -s * (e + y) = z then
        ech (a * ((s : Zq) * (e : Zq))) / N * Rho.fq P y (a * (s : Zq)) else 0)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hT.hY, Finset.sum_image hT.hinj, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  unfold term
  rw [hf s t ht]
  split_ifs <;> ring

theorem norm_term_sub (P : Params) (a b : Zq) (z s e : ℤ) (t : ℤ × ℤ × ℕ) (hL : t.2.2 ≤ 2048)
    (hs : |(cenZ (-(b * (s : Zq))) : ℝ)| ≤ 3) :
    ‖term P a b z s e t - termAp P a b z s e t‖
      ≤ (if -s * (e + t.1) = z then (cbdCount P.eta1 s : ℝ) * cbdCount P.eta2 e else 0)
        / (Fintype.card (SummandCoins P) : ℝ) * (1664 * η1 + 2 * εF / 3329) := by
  unfold term termAp
  set X : ℂ := if -s * (e + t.1) = z then ((cbdCount P.eta1 s : ℂ) * cbdCount P.eta2 e) else 0
  set N : ℂ := (Fintype.card (SummandCoins P) : ℂ)
  set E := ech (a * ((s : Zq) * (e : Zq)))
  set E' := toC (apx (a * ((s : Zq) * (e : Zq))))
  set F := ∑ k ∈ range t.2.2, ech (-(b * (s : Zq)) * ((t.2.1 : Zq) + (k : Zq)))
  set F' := toC (sumAp b s t.2.1 t.2.2)
  have hX : ‖X‖ = (if -s * (e + t.1) = z then (cbdCount P.eta1 s : ℝ) * cbdCount P.eta2 e else 0) := by
    simp only [X]
    split_ifs
    · rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    · exact norm_zero
  have hN : ‖N‖ = (Fintype.card (SummandCoins P) : ℝ) := Complex.norm_natCast _
  have hN0 : (0 : ℝ) < (Fintype.card (SummandCoins P) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hE : ‖E - E'‖ ≤ 1664 * η1 := by
    rw [norm_sub_rev]
    refine (apx_spec _).trans (mul_le_mul_of_nonneg_right ?_ η1_nonneg)
    exact_mod_cast Rho.abs_cenZ_le _
  have hE' : ‖E'‖ ≤ 2 := by
    have h1 := norm_sub_norm_le E' E
    have h2 : ‖E‖ = 1 := norm_ech _
    have h3 : 1664 * η1 ≤ 1 := η1_small
    rw [norm_sub_rev] at hE
    linarith
  have hF : ‖F - F'‖ ≤ εF := by
    rw [norm_sub_rev]
    exact sumAp_spec b s t.2.1 t.2.2 hL hs
  have hFn : ‖F‖ ≤ 3329 := by
    refine (Rho.norm_geom_le_L _ _ _).trans ?_
    have : (t.2.2 : ℝ) ≤ 2048 := by exact_mod_cast hL
    linarith
  have e : X * (E / N * (1 / 3329 * F)) - X * (E' / N * (1 / 3329 * F'))
      = X / N * ((E - E') * (F / 3329) + E' * ((F - F') / 3329)) := by ring
  rw [e, norm_mul, norm_div, hX, hN]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by split_ifs <;> positivity) hN0.le)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_div, norm_div]
  have h3329 : ‖(3329 : ℂ)‖ = 3329 := by
    have := Complex.norm_natCast 3329
    push_cast at this
    exact this
  rw [h3329]
  have hεF : 0 ≤ εF := (norm_nonneg _).trans hF
  have h1 : ‖E - E'‖ * (‖F‖ / 3329) ≤ 1664 * η1 * 1 :=
    mul_le_mul hE (by rw [div_le_one (by norm_num)]; exact hFn) (by positivity)
      (by have := η1_nonneg; positivity)
  have h2 : ‖E'‖ * (‖F - F'‖ / 3329) ≤ 2 * (εF / 3329) :=
    mul_le_mul hE' (div_le_div_of_nonneg_right hF (by norm_num)) (by positivity) (by norm_num)
  linarith

/-! ### The total error -/

noncomputable def κE : ℝ := 1664 * η1 + 2 * εF / 3329

theorem κE_nonneg : 0 ≤ κE := by
  unfold κE εF
  have := η1_nonneg
  have := S_pos
  positivity

theorem rho_le_ap (P : Params) (a g b : Zq) (Tf : Finset (ℤ × ℤ × ℕ)) (hT : Tab P g Tf)
    (hb : a * g = b) (M : ℕ)
    (hM : ∀ (c1 : Coins P.eta1) (c2 : Coins P.eta2), ∀ y ∈ Rho.Ys P,
      -cbd c1 * (cbd c2 + y) ∈ Icc (-(M : ℤ)) M)
    (hs : ∀ s ∈ Icc (-(P.eta1 : ℤ)) P.eta1, |(cenZ (-(b * (s : Zq))) : ℝ)| ≤ 3) :
    rho P a ≤ ∑ z ∈ Icc (-(M : ℤ)) M, ‖∑ s ∈ Icc (-(P.eta1 : ℤ)) P.eta1,
        ∑ e ∈ Icc (-(P.eta2 : ℤ)) P.eta2, ∑ t ∈ Tf, termAp P a b z s e t‖
      + Tf.card * κE := by
  refine (rho_le_C P a M hM).trans ?_
  simp only [C_eq P a g b Tf hT hb]
  set N : ℝ := (Fintype.card (SummandCoins P) : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set w : ℤ → ℤ → ℝ := fun s e => (cbdCount P.eta1 s : ℝ) * cbdCount P.eta2 e with hw
  have h1 : ∀ z : ℤ, ‖∑ s ∈ Icc (-(P.eta1 : ℤ)) P.eta1, ∑ e ∈ Icc (-(P.eta2 : ℤ)) P.eta2,
      ∑ t ∈ Tf, term P a b z s e t‖
      ≤ ‖∑ s ∈ Icc (-(P.eta1 : ℤ)) P.eta1, ∑ e ∈ Icc (-(P.eta2 : ℤ)) P.eta2,
          ∑ t ∈ Tf, termAp P a b z s e t‖
        + ∑ s ∈ Icc (-(P.eta1 : ℤ)) P.eta1, ∑ e ∈ Icc (-(P.eta2 : ℤ)) P.eta2, ∑ t ∈ Tf,
          (if -s * (e + t.1) = z then w s e else 0) / N * κE := by
    intro z
    set A := ∑ s ∈ Icc (-(P.eta1 : ℤ)) P.eta1, ∑ e ∈ Icc (-(P.eta2 : ℤ)) P.eta2,
      ∑ t ∈ Tf, term P a b z s e t
    set B := ∑ s ∈ Icc (-(P.eta1 : ℤ)) P.eta1, ∑ e ∈ Icc (-(P.eta2 : ℤ)) P.eta2,
      ∑ t ∈ Tf, termAp P a b z s e t
    have hAB : A - B = ∑ s ∈ Icc (-(P.eta1 : ℤ)) P.eta1, ∑ e ∈ Icc (-(P.eta2 : ℤ)) P.eta2,
        ∑ t ∈ Tf, (term P a b z s e t - termAp P a b z s e t) := by
      simp only [A, B, Finset.sum_sub_distrib]
    have h2 : ‖A‖ ≤ ‖B‖ + ‖A - B‖ := by
      have := norm_add_le B (A - B)
      rwa [add_sub_cancel] at this
    refine h2.trans (add_le_add_right ?_ _)
    rw [hAB]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs' => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht => ?_)
    have hL := (hT.hval t ht).2.2.1
    exact norm_term_sub P a b z s e t hL (hs s hs')
  refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add_right ?_ _
  -- the error terms
  have key : ∀ (s e : ℤ) (t : ℤ × ℤ × ℕ), ∑ z ∈ Icc (-(M : ℤ)) M,
      (if -s * (e + t.1) = z then w s e else 0) / N * κE ≤ w s e / N * κE := by
    intro s e t
    rw [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_ite_eq]
    have hw0 : 0 ≤ w s e := by rw [hw]; positivity
    split_ifs
    · exact le_rfl
    · rw [zero_div, zero_mul]
      exact mul_nonneg (div_nonneg hw0 hN0.le) κE_nonneg
  calc ∑ z ∈ Icc (-(M : ℤ)) M, ∑ s ∈ Icc (-(P.eta1 : ℤ)) P.eta1, ∑ e ∈ Icc (-(P.eta2 : ℤ)) P.eta2,
        ∑ t ∈ Tf, (if -s * (e + t.1) = z then w s e else 0) / N * κE
      = ∑ s ∈ Icc (-(P.eta1 : ℤ)) P.eta1, ∑ e ∈ Icc (-(P.eta2 : ℤ)) P.eta2, ∑ t ∈ Tf,
          ∑ z ∈ Icc (-(M : ℤ)) M, (if -s * (e + t.1) = z then w s e else 0) / N * κE := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_comm]
    _ ≤ ∑ s ∈ Icc (-(P.eta1 : ℤ)) P.eta1, ∑ e ∈ Icc (-(P.eta2 : ℤ)) P.eta2, ∑ t ∈ Tf,
          w s e / N * κE :=
        Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun t _ =>
          key s e t
    _ = Tf.card * κE := by
        simp only [Finset.sum_const, nsmul_eq_mul, hw]
        have h4 : N = 4 ^ P.eta1 * 4 ^ P.eta2 := by rw [hN]; exact Rho.cardN P
        have hs1 := sum_cbdCount P.eta1
        have he1 := sum_cbdCount P.eta2
        have hq1 : (4 : ℝ) ^ P.eta1 ≠ 0 := by positivity
        have hq2 : (4 : ℝ) ^ P.eta2 ≠ 0 := by positivity
        have e3 : ∀ s : ℤ, ∑ e ∈ Icc (-(P.eta2 : ℤ)) P.eta2,
            (Tf.card : ℝ) * ((cbdCount P.eta1 s : ℝ) * cbdCount P.eta2 e / N * κE)
            = Tf.card * ((cbdCount P.eta1 s : ℝ) / 4 ^ P.eta1 * κE) := by
          intro s
          rw [← Finset.mul_sum]
          congr 1
          have : ∀ e : ℤ, (cbdCount P.eta1 s : ℝ) * cbdCount P.eta2 e / N * κE
              = ((cbdCount P.eta1 s : ℝ) / 4 ^ P.eta1 * κE / 4 ^ P.eta2) * cbdCount P.eta2 e := by
            intro e
            rw [h4]
            field_simp
          rw [Finset.sum_congr rfl fun e _ => this e, ← Finset.mul_sum, he1]
          field_simp
        rw [Finset.sum_congr rfl fun s _ => e3 s, ← Finset.mul_sum]
        congr 1
        rw [← Finset.sum_mul, ← Finset.sum_div, hs1]
        field_simp

/-! ### Exact evaluation of `Φ̃` -/

def wInt (P : Params) (z s e : ℤ) (t : ℤ × ℤ × ℕ) : ℤ :=
  if -s * (e + t.1) = z then (cbdCount P.eta1 s : ℤ) * cbdCount P.eta2 e else 0

def reT (P : Params) (a b : Zq) (z s e : ℤ) (t : ℤ × ℤ × ℕ) : ℤ :=
  wInt P z s e t * ((apx (a * ((s : Zq) * (e : Zq)))).1 * (sumAp b s t.2.1 t.2.2).1
    - (apx (a * ((s : Zq) * (e : Zq)))).2 * (sumAp b s t.2.1 t.2.2).2)

def imT (P : Params) (a b : Zq) (z s e : ℤ) (t : ℤ × ℤ × ℕ) : ℤ :=
  wInt P z s e t * ((apx (a * ((s : Zq) * (e : Zq)))).1 * (sumAp b s t.2.1 t.2.2).2
    + (apx (a * ((s : Zq) * (e : Zq)))).2 * (sumAp b s t.2.1 t.2.2).1)

def ReI (P : Params) (a b : Zq) (Tf : Finset (ℤ × ℤ × ℕ)) (z : ℤ) : ℤ :=
  ∑ s ∈ Icc (-(P.eta1 : ℤ)) P.eta1, ∑ e ∈ Icc (-(P.eta2 : ℤ)) P.eta2, ∑ t ∈ Tf, reT P a b z s e t

def ImI (P : Params) (a b : Zq) (Tf : Finset (ℤ × ℤ × ℕ)) (z : ℤ) : ℤ :=
  ∑ s ∈ Icc (-(P.eta1 : ℤ)) P.eta1, ∑ e ∈ Icc (-(P.eta2 : ℤ)) P.eta2, ∑ t ∈ Tf, imT P a b z s e t

/-- The common denominator `S² 4^(η₁+η₂) q`. -/
def DQ (P : Params) : ℚ := (S : ℚ) ^ 2 * (4 ^ P.eta1 * 4 ^ P.eta2) * 3329

theorem toC_mul (p r : ℤ × ℤ) :
    toC p * toC r = ⟨((p.1 * r.1 - p.2 * r.2 : ℤ) : ℝ) / (S : ℝ) ^ 2,
      ((p.1 * r.2 + p.2 * r.1 : ℤ) : ℝ) / (S : ℝ) ^ 2⟩ := by
  have hS := S_pos.ne'
  apply Complex.ext <;> simp [toC, Complex.mul_re, Complex.mul_im] <;> field_simp

theorem termAp_eq (P : Params) (a b : Zq) (z s e : ℤ) (t : ℤ × ℤ × ℕ) :
    termAp P a b z s e t = ⟨(reT P a b z s e t : ℝ) / (DQ P : ℝ),
      (imT P a b z s e t : ℝ) / (DQ P : ℝ)⟩ := by
  have hw : (if -s * (e + t.1) = z then ((cbdCount P.eta1 s : ℂ) * cbdCount P.eta2 e) else 0)
      = ((wInt P z s e t : ℝ) : ℂ) := by
    unfold wInt
    split_ifs <;> push_cast <;> rfl
  have hN : (Fintype.card (SummandCoins P) : ℂ) = (((4 : ℝ) ^ P.eta1 * 4 ^ P.eta2 : ℝ) : ℂ) := by
    rw [← Rho.cardN P]
    push_cast
    rfl
  unfold termAp
  rw [hw, hN]
  have e1 : ((wInt P z s e t : ℝ) : ℂ) * (toC (apx (a * ((s : Zq) * (e : Zq))))
      / (((4 : ℝ) ^ P.eta1 * 4 ^ P.eta2 : ℝ) : ℂ) * ((1 / 3329) * toC (sumAp b s t.2.1 t.2.2)))
      = (((wInt P z s e t : ℝ) / ((4 : ℝ) ^ P.eta1 * 4 ^ P.eta2 * 3329) : ℝ) : ℂ)
        * (toC (apx (a * ((s : Zq) * (e : Zq)))) * toC (sumAp b s t.2.1 t.2.2)) := by
    push_cast
    ring
  rw [e1, toC_mul]
  have hS := S_pos.ne'
  have h4 : (4 : ℝ) ^ P.eta1 ≠ 0 := by positivity
  have h4' : (4 : ℝ) ^ P.eta2 ≠ 0 := by positivity
  apply Complex.ext
  · simp only [Complex.re_ofReal_mul, reT, DQ]
    push_cast
    field_simp
  · simp only [Complex.im_ofReal_mul, imT, DQ]
    push_cast
    field_simp

theorem Cap_eq (P : Params) (a b : Zq) (Tf : Finset (ℤ × ℤ × ℕ)) (z : ℤ) :
    ∑ s ∈ Icc (-(P.eta1 : ℤ)) P.eta1, ∑ e ∈ Icc (-(P.eta2 : ℤ)) P.eta2, ∑ t ∈ Tf,
        termAp P a b z s e t
      = ⟨(ReI P a b Tf z : ℝ) / (DQ P : ℝ), (ImI P a b Tf z : ℝ) / (DQ P : ℝ)⟩ := by
  simp only [termAp_eq]
  apply Complex.ext
  · simp only [Complex.re_sum, ReI]
    push_cast
    simp only [Finset.sum_div]
  · simp only [Complex.im_sum, ImI]
    push_cast
    simp only [Finset.sum_div]

theorem norm_mk_le (x y : ℤ) (D : ℝ) (hD : 0 < D) (R : ℕ) (h : x ^ 2 + y ^ 2 ≤ (R : ℤ) ^ 2) :
    ‖(⟨(x : ℝ) / D, (y : ℝ) / D⟩ : ℂ)‖ ≤ (R : ℝ) / D := by
  have h1 : ‖(⟨(x : ℝ) / D, (y : ℝ) / D⟩ : ℂ)‖ ^ 2 ≤ ((R : ℝ) / D) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk, div_pow]
    have h' : (x : ℝ) ^ 2 + (y : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by exact_mod_cast h
    rw [show (x : ℝ) / D * ((x : ℝ) / D) + (y : ℝ) / D * ((y : ℝ) / D)
        = ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) / D ^ 2 by field_simp]
    exact div_le_div_of_nonneg_right h' (by positivity)
  have h2 : 0 ≤ (R : ℝ) / D := by positivity
  nlinarith [norm_nonneg (⟨(x : ℝ) / D, (y : ℝ) / D⟩ : ℂ)]

/-- Integer square root from above, by bisection with fuel. -/
def isqrtF (n : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | k + 1, r => if (r + (1 <<< k)) * (r + (1 <<< k)) ≤ n then isqrtF n k (r + (1 <<< k))
      else isqrtF n k r

/-- The rational upper bound. -/
def Rz (P : Params) (a b : Zq) (Tf : Finset (ℤ × ℤ × ℕ)) (z : ℤ) : ℕ :=
  isqrtF ((ReI P a b Tf z) ^ 2 + (ImI P a b Tf z) ^ 2).toNat 200 0 + 1

def κQ : ℚ :=
  1664 * (2 * δ1 + 2 / S) + 2 * (2048 * (1664 * (2 * δ1 + 2 / S))
    + 2048 * 2048 * (2 * (3 * (2 * δ1 + 2 / S)) + 2 / S)) / 3329

theorem κE_eq : κE = (κQ : ℝ) := by
  unfold κE εF η1 κQ
  push_cast
  ring

/-- **The precise bound on `ρ_a`**, given a table of intervals and the kernel check `hR`. -/
theorem rho_le_precise (P : Params) (a g b : Zq) (Tf : Finset (ℤ × ℤ × ℕ)) (hT : Tab P g Tf)
    (hb : a * g = b) (M : ℕ)
    (hM : ∀ (c1 : Coins P.eta1) (c2 : Coins P.eta2), ∀ y ∈ Rho.Ys P,
      -cbd c1 * (cbd c2 + y) ∈ Icc (-(M : ℤ)) M)
    (hs : ∀ s ∈ Icc (-(P.eta1 : ℤ)) P.eta1, |cenZ (-(b * (s : Zq)))| ≤ 3)
    (hR : ∀ z ∈ Icc (-(M : ℤ)) M,
      (ReI P a b Tf z) ^ 2 + (ImI P a b Tf z) ^ 2 ≤ ((Rz P a b Tf z : ℕ) : ℤ) ^ 2) :
    rho P a ≤ ((∑ z ∈ Icc (-(M : ℤ)) M, (Rz P a b Tf z : ℚ) / DQ P + Tf.card * κQ : ℚ) : ℝ) := by
  have hs' : ∀ s ∈ Icc (-(P.eta1 : ℤ)) P.eta1, |(cenZ (-(b * (s : Zq))) : ℝ)| ≤ 3 := by
    intro s hs1
    exact_mod_cast hs s hs1
  refine (rho_le_ap P a g b Tf hT hb M hM hs').trans ?_
  have hD : (0 : ℝ) < (DQ P : ℝ) := by
    unfold DQ
    push_cast
    have := S_pos
    positivity
  rw [κE_eq]
  push_cast
  refine add_le_add_left (Finset.sum_le_sum fun z hz => ?_) _
  rw [Cap_eq]
  exact norm_mk_le _ _ _ hD _ (hR z hz)

end RhoP

end KyberCorrectness
