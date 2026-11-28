/-
  The Fourier constants `ρ_a` for ML-KEM (paper, Section 4.1, Table 3): kernel evaluation.

  * For `a = ±2^du` the fixed-point evaluation of `RhoPrecise` gives `ρ_a` to about `4 · 10⁻⁷`;
  * for the other `a ≠ 0`, the crude bound of `Rho` (no trigonometry at all) suffices.
-/
import Mathlib
import KyberCorrectness.RhoPrecise

namespace KyberCorrectness

namespace RhoNum

open Finset Rho RhoP

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! ### The tables of intervals -/

def T10 : Finset (ℤ × ℤ × ℕ) :=
  {(2, -1664, 129), (1, -1535, 1024), (0, -511, 1024), (-1, 513, 1024), (-2, 1537, 128)}

def T11 : Finset (ℤ × ℤ × ℕ) := {(1, -1664, 641), (0, -1023, 2048), (-1, 1025, 640)}

def L10 : List (ℤ × ℤ × ℕ) :=
  [(2, -1664, 129), (1, -1535, 1024), (0, -511, 1024), (-1, 513, 1024), (-2, 1537, 128)]

def L11 : List (ℤ × ℤ × ℕ) := [(1, -1664, 641), (0, -1023, 2048), (-1, 1025, 640)]

theorem tab512 : Tab P512 829 T10 :=
  ⟨by decide, by decide +kernel, by decide, by decide +kernel⟩
theorem tab768 : Tab P768 829 T10 :=
  ⟨by decide, by decide +kernel, by decide, by decide +kernel⟩
theorem tab1024 : Tab P1024 2079 T11 :=
  ⟨by decide, by decide +kernel, by decide, by decide +kernel⟩

theorem hM_of (P : Params) (hy : ∀ y ∈ Ys P, -2 ≤ y ∧ y ≤ 2) :
    ∀ (c1 : Coins P.eta1) (c2 : Coins P.eta2), ∀ y ∈ Ys P,
      -cbd c1 * (cbd c2 + y) ∈ Icc (-((P.eta1 * (P.eta2 + 2) : ℕ) : ℤ))
        ((P.eta1 * (P.eta2 + 2) : ℕ) : ℤ) := by
  intro c1 c2 y hy'
  have h1 := Finset.mem_Icc.1 (Eps.cbd_mem c1)
  have h2 := Finset.mem_Icc.1 (Eps.cbd_mem c2)
  have h3 := hy y hy'
  rw [Finset.mem_Icc]
  push_cast
  have hu1 : -((P.eta2 : ℤ) + 2) ≤ cbd c2 + y := by linarith [h2.1, h3.1]
  have hu2 : cbd c2 + y ≤ (P.eta2 : ℤ) + 2 := by linarith [h2.2, h3.2]
  have k1 := mul_nonneg (sub_nonneg.2 h1.2) (sub_nonneg.2 hu2)
  have k2 := mul_nonneg (sub_nonneg.2 h1.1) (sub_nonneg.2 hu1)
  have k3 := mul_nonneg (sub_nonneg.2 h1.2) (sub_nonneg.2 hu1)
  have k4 := mul_nonneg (sub_nonneg.2 h1.1) (sub_nonneg.2 hu2)
  constructor <;> nlinarith

/-! ### `ρ_a` for `a = ±2^du` -/

theorem rho_512_p : rho P512 1024 ≤ ((79483 / 100000 : ℚ) : ℝ) :=
  (rho_le_precise P512 1024 829 1 T10 tab512 (by decide) (P512.eta1 * (P512.eta2 + 2))
    (hM_of P512 (by decide +kernel)) (by decide) (by decide +kernel)).trans
    (Rat.cast_le.2 (by decide +kernel))

theorem rho_512_m : rho P512 (-1024) ≤ ((79483 / 100000 : ℚ) : ℝ) :=
  (rho_le_precise P512 (-1024) 829 (-1) T10 tab512 (by decide) (P512.eta1 * (P512.eta2 + 2))
    (hM_of P512 (by decide +kernel)) (by decide) (by decide +kernel)).trans
    (Rat.cast_le.2 (by decide +kernel))

theorem rho_768_p : rho P768 1024 ≤ ((85293 / 100000 : ℚ) : ℝ) :=
  (rho_le_precise P768 1024 829 1 T10 tab768 (by decide) (P768.eta1 * (P768.eta2 + 2))
    (hM_of P768 (by decide +kernel)) (by decide) (by decide +kernel)).trans
    (Rat.cast_le.2 (by decide +kernel))

theorem rho_768_m : rho P768 (-1024) ≤ ((85293 / 100000 : ℚ) : ℝ) :=
  (rho_le_precise P768 (-1024) 829 (-1) T10 tab768 (by decide) (P768.eta1 * (P768.eta2 + 2))
    (hM_of P768 (by decide +kernel)) (by decide) (by decide +kernel)).trans
    (Rat.cast_le.2 (by decide +kernel))

theorem rho_1024_p : rho P1024 2048 ≤ ((61133 / 100000 : ℚ) : ℝ) :=
  (rho_le_precise P1024 2048 2079 1 T11 tab1024 (by decide) (P1024.eta1 * (P1024.eta2 + 2))
    (hM_of P1024 (by decide +kernel)) (by decide) (by decide +kernel)).trans
    (Rat.cast_le.2 (by decide +kernel))

theorem rho_1024_m : rho P1024 (-2048) ≤ ((61133 / 100000 : ℚ) : ℝ) :=
  (rho_le_precise P1024 (-2048) 2079 (-1) T11 tab1024 (by decide) (P1024.eta1 * (P1024.eta2 + 2))
    (hM_of P1024 (by decide +kernel)) (by decide) (by decide +kernel)).trans
    (Rat.cast_le.2 (by decide +kernel))

/-! ### The other `a`: the crude bound -/

theorem crude_512_2 : ∀ b : Zq, (b = 2 ∨ b = -2) → crude P512 L10 b ≤ 7953 / 10000 := by
  decide +kernel
theorem crude_512_r : ∀ b : Zq, b ≠ 0 → b ≠ 1 → b ≠ -1 → b ≠ 2 → b ≠ -2 →
    crude P512 L10 b ≤ 6521 / 10000 := by decide +kernel
theorem crude_768_2 : ∀ b : Zq, (b = 2 ∨ b = -2) → crude P768 L10 b ≤ 8452 / 10000 := by
  decide +kernel
theorem crude_768_r : ∀ b : Zq, b ≠ 0 → b ≠ 1 → b ≠ -1 → b ≠ 2 → b ≠ -2 →
    crude P768 L10 b ≤ 7046 / 10000 := by decide +kernel
theorem crude_1024_2 : ∀ b : Zq, (b = 2 ∨ b = -2) → crude P1024 L11 b ≤ 7393 / 10000 := by
  decide +kernel
theorem crude_1024_r : ∀ b : Zq, b ≠ 0 → b ≠ 1 → b ≠ -1 → b ≠ 2 → b ≠ -2 →
    crude P1024 L11 b ≤ 6563 / 10000 := by decide +kernel

/-! ### Assembling the bound `ρ̄_a` -/

/-- The bound used for `ρ_a`: `r1` at `a = ±2^du`, `t2` at `a = ±2^(du+1)`, `t3` elsewhere. -/
noncomputable def rhoB (g a0 : Zq) (r1 t2 t3 : ℚ) (a : Zq) : ℝ :=
  if a = a0 ∨ a = -a0 then (r1 : ℝ) else if a * g = 2 ∨ a * g = -2 then (t2 : ℝ) else (t3 : ℝ)

theorem h_rho_of (P : Params) (g a0 : Zq) (r1 t2 t3 : ℚ) (L : List (ℤ × ℤ × ℕ))
    (hg : (2 ^ P.du : Zq) * g = 1) (ha0 : a0 = 2 ^ P.du)
    (hY : Ys P = (L.map Prod.fst).toFinset) (hnd : (L.map Prod.fst).Nodup) (hT : Valid P L)
    (hp : rho P a0 ≤ (r1 : ℝ)) (hm : rho P (-a0) ≤ (r1 : ℝ))
    (h2 : ∀ b : Zq, (b = 2 ∨ b = -2) → crude P L b ≤ t2)
    (hr : ∀ b : Zq, b ≠ 0 → b ≠ 1 → b ≠ -1 → b ≠ 2 → b ≠ -2 → crude P L b ≤ t3) :
    ∀ a, a ≠ 0 → rho P a ≤ rhoB g a0 r1 t2 t3 a := by
  intro a ha
  unfold rhoB
  have hag : a = (a * g) * a0 := by
    rw [ha0, mul_assoc, mul_comm g, hg, mul_one]
  split_ifs with h1 h2'
  · rcases h1 with h1 | h1
    · rw [h1]; exact hp
    · rw [h1]; exact hm
  · refine (rho_le_crude P g hg L hY hnd hT a).trans ?_
    exact_mod_cast h2 _ h2'
  · refine (rho_le_crude P g hg L hY hnd hT a).trans ?_
    push Not at h1 h2'
    have hb0 : a * g ≠ 0 := fun e => ha (by rw [hag, e, zero_mul])
    have hb1 : a * g ≠ 1 := fun e => h1.1 (by rw [hag, e, one_mul])
    have hb2 : a * g ≠ -1 := fun e => h1.2 (by rw [hag, e, neg_one_mul])
    exact_mod_cast hr _ hb0 hb1 hb2 h2'.1 h2'.2

/-- `ε_0 ≤ ½ (2 r1^(kn) + 2 t2^(kn) + 3328 t3^(kn))`. -/
theorem eps0_le (P : Params) (g a0 : Zq) (r1 t2 t3 : ℚ) (h1 : 0 ≤ r1) (h2 : 0 ≤ t2) (h3 : 0 ≤ t3)
    (c1 : (univ.filter fun a : Zq => a ≠ 0 ∧ (a = a0 ∨ a = -a0)).card = 2)
    (c2 : (univ.filter fun a : Zq => a ≠ 0 ∧ (a * g = 2 ∨ a * g = -2)).card ≤ 2) :
    eps0 P (rhoB g a0 r1 t2 t3)
      ≤ (((1 / 2 : ℚ) * (2 * r1 ^ (P.k * 256) + 2 * t2 ^ (P.k * 256)
          + 3328 * t3 ^ (P.k * 256)) : ℚ) : ℝ) := by
  unfold eps0
  set n := P.k * 256
  have hpt : ∀ a : Zq, rhoB g a0 r1 t2 t3 a ^ n
      ≤ (if a = a0 ∨ a = -a0 then (r1 : ℝ) ^ n else 0)
        + (if a * g = 2 ∨ a * g = -2 then (t2 : ℝ) ^ n else 0) + (t3 : ℝ) ^ n := by
    intro a
    have e1 : (0 : ℝ) ≤ (r1 : ℝ) ^ n := pow_nonneg (by exact_mod_cast h1) n
    have e2 : (0 : ℝ) ≤ (t2 : ℝ) ^ n := pow_nonneg (by exact_mod_cast h2) n
    have e3 : (0 : ℝ) ≤ (t3 : ℝ) ^ n := pow_nonneg (by exact_mod_cast h3) n
    unfold rhoB
    split_ifs <;> linarith
  have hs := Finset.sum_le_sum fun a (_ : a ∈ univ.filter fun a : Zq => a ≠ 0) => hpt a
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite,
    Finset.sum_const_zero, Finset.sum_const_zero, add_zero, add_zero, Finset.sum_const,
    Finset.sum_const, Finset.sum_const, Finset.filter_filter, Finset.filter_filter] at hs
  simp only [nsmul_eq_mul] at hs
  rw [c1] at hs
  have hc3 : (univ.filter fun a : Zq => a ≠ 0).card = 3328 := by decide +kernel
  rw [hc3] at hs
  have e2 : (0 : ℝ) ≤ (t2 : ℝ) ^ n := pow_nonneg (by exact_mod_cast h2) n
  have hc2' : ((univ.filter fun a : Zq => a ≠ 0 ∧ (a * g = 2 ∨ a * g = -2)).card : ℝ) ≤ 2 := by
    exact_mod_cast c2
  have := mul_le_mul_of_nonneg_right hc2' e2
  have e : (((1 / 2 : ℚ) * (2 * r1 ^ n + 2 * t2 ^ n + 3328 * t3 ^ n) : ℚ) : ℝ)
      = (1 / 2) * (2 * (r1 : ℝ) ^ n + 2 * (t2 : ℝ) ^ n + 3328 * (t3 : ℝ) ^ n) := by
    push_cast
    ring
  rw [e]
  push_cast at hs
  linarith

end RhoNum

end KyberCorrectness
