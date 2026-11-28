/-
  Theorem 2 (paper, Section 4): the failure probability of K-PKE for ML-KEM-512, -768 and -1024.

  Theorem 1 is instantiated with the constants established in `EpsValues` (ε^ideal),
  `RhoNum` (ρ_a), `Kappa` (κ), `ZeroSlotsNum` (P_1, P_2) and `BetaNum` (β and the tail);
  the final comparison with `2^(-x)` is exact rational arithmetic.
-/
import Mathlib
import KyberCorrectness.RhoNum
import KyberCorrectness.ZeroSlotsNum
import KyberCorrectness.BetaNum
import KyberCorrectness.EpsValues

namespace KyberCorrectness

namespace Theorem2

open Finset BetaNum Beta RhoNum ZeroSlotsNum

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem rpow_le_of (x : ℚ) (hx : 0 ≤ x) (N D : ℕ) (hD : 0 < D) (h : x ^ D ≤ (1 / 2 : ℚ) ^ N) :
    (x : ℝ) ≤ (2 : ℝ) ^ (-(N : ℝ) / D) := by
  have hx' : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have h' : (x : ℝ) ^ D ≤ (1 / 2 : ℝ) ^ N := by
    have h2 := (Rat.cast_le (K := ℝ)).2 h
    push_cast at h2
    exact h2
  have hD' : D ≠ 0 := hD.ne'
  calc (x : ℝ) = ((x : ℝ) ^ D) ^ ((D : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hx' hD').symm
    _ ≤ ((1 / 2 : ℝ) ^ N) ^ ((D : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h' (by positivity)
    _ = (2 : ℝ) ^ (-(N : ℝ) / D) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div,
          Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        congr 1
        ring

/-! ### ML-KEM-512 -/

def a512 : ℚ := (1451 / 10000 : ℚ)
def lam512 : ℚ := (1703 / 10000 : ℚ)
def U1_512 : ℚ := (1015915836363384869429823 / 1000000000000000000000000 : ℚ)
def phib512 : ℚ := (532599709755639960991453 / 500000000000000000000000 : ℚ)
def L0_512 : ℚ := (7433105983243825056130616000000000000000000000 / 1 : ℚ)
def U2_512 : ℚ := (301132818639646722262603 / 250000000000000000000000 : ℚ)
def Mb512 : ℚ := (719318163684181568545387 / 500000000000000000000000 : ℚ)
def L1_512 : ℚ := (844450684359230394446387800000000000000000000000000000000000000000000000000000000000000000000000 / 1 : ℚ)

theorem theta512 : (theta P512 : ℝ) = 728 := by
  have : theta P512 = 728 := by decide +kernel
  rw [this]; norm_num

theorem hU1_512 : Real.exp ((a512 : ℝ) ^ 2 * P512.eta1 / 4) ≤ (U1_512 : ℝ) := by
  have e : (a512 : ℝ) ^ 2 * P512.eta1 / 4 = ((a512 ^ 2 * 3 / 4 : ℚ) : ℝ) := by
    rw [show P512.eta1 = 3 from rfl]; push_cast; ring
  rw [e]
  exact exp_le _ (by unfold a512; norm_num) (by unfold a512; norm_num) _ (by decide +kernel)

theorem hphi512 : phiChernoff P512 a512 ≤ phib512 :=
  phi_le P512 a512 U1_512 phib512 hU1_512 (by decide +kernel)

theorem hL0_512 : (L0_512 : ℝ) ≤ Real.exp ((a512 : ℝ) * theta P512 - (a512 : ℝ) ^ 2 / 4 * P512.eta2) := by
  have e : (a512 : ℝ) * theta P512 - (a512 : ℝ) ^ 2 / 4 * P512.eta2
      = ((105 : ℕ) : ℝ) + (((124454599 / 200000000 : ℚ)) : ℚ) := by
    rw [theta512, show P512.eta2 = 2 from rfl]; unfold a512; push_cast; norm_num
  rw [e]
  exact exp_ge 105 _ (by norm_num) (by norm_num) _ (by decide +kernel) (by decide +kernel)

theorem hU2_512 : Real.exp ((a512 : ℝ) ^ 2 * P512.eta1 / 4 + lam512) ≤ (U2_512 : ℝ) := by
  have e : (a512 : ℝ) ^ 2 * P512.eta1 / 4 + lam512 = ((a512 ^ 2 * 3 / 4 + lam512 : ℚ) : ℝ) := by
    rw [show P512.eta1 = 3 from rfl]; push_cast; ring
  rw [e]
  exact exp_le _ (by unfold a512 lam512; norm_num) (by unfold a512 lam512; norm_num) _ (by decide +kernel)

theorem hL1_512 : (L1_512 : ℝ) ≤ Real.exp ((lam512 : ℝ) * (1296 + 1)) := by
  have e : (lam512 : ℝ) * (1296 + 1) = ((220 : ℕ) : ℝ) + (((8791 / 10000 : ℚ)) : ℚ) := by
    unfold lam512; push_cast; norm_num
  rw [e]
  exact exp_ge 220 _ (by norm_num) (by norm_num) _ (by decide +kernel) (by decide +kernel)

noncomputable def B512 : Bounds P512 where
  rhoB := rhoB 829 1024 (79483 / 100000) (7953 / 10000) (6521 / 10000)
  kappaB := ((4593 / 10000 : ℚ) : ℝ)
  P1 := (P1_3 : ℝ)
  P2 := (P2_3 : ℝ)
  beta := betaF P512 a512
  T0 := 1296
  h_rho := h_rho_of P512 829 1024 _ _ _ L10 (by decide) (by decide) (by decide +kernel)
    (by decide) (by unfold Rho.Valid; decide +kernel) rho_512_p rho_512_m crude_512_2 crude_512_r
  h_kappa := fun w a hw => (Kappa.kappa_512 w a hw).trans (by norm_num)
  h_P1 := fun S hS => P1_eta3 P512 rfl S hS
  h_P2 := fun S hS => P2_eta3 P512 rfl S hS
  h_beta := fun T => ⟨a512, by unfold a512; norm_num, le_rfl⟩
  h_mono := betaF_mono P512 _

theorem eps512 : B512.eps ≤ (((432148442917345 / 2 ^ 217 : ℚ) + (532196225874557 / 2 ^ 208 : ℚ) + (321772006510533 / 2 ^ 204 : ℚ) + (337232685637896 / 2 ^ 203 : ℚ) : ℚ) : ℝ) := by
  unfold Bounds.eps
  have h0 : eps0 P512 B512.rhoB ≤ (((432148442917345 / 2 ^ 217 : ℚ) : ℚ) : ℝ) :=
    (eps0_le P512 829 1024 (79483 / 100000) (7953 / 10000) (6521 / 10000) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)).trans (Rat.cast_le.2 (by decide +kernel))
  have h1 : eps1 P512 B512.kappaB B512.P1 ≤ (((532196225874557 / 2 ^ 208 : ℚ) : ℚ) : ℝ) := by
    have e : eps1 P512 ((4593 / 10000 : ℚ) : ℝ) (P1_3 : ℝ) = (((3329 * 256 / 4) * P1_3 ^ (2 * 2)
        * ((1 + 3328 * (4593 / 10000 : ℚ) ^ 128) ^ (2 * 2) - 1) : ℚ) : ℝ) := by
      unfold eps1; rw [show P512.k = 2 from rfl]; push_cast; ring
    show eps1 P512 ((4593 / 10000 : ℚ) : ℝ) (P1_3 : ℝ) ≤ _
    rw [e]
    exact Rat.cast_le.2 (by decide +kernel)
  have h2 : eps2 P512 B512.P2 B512.beta B512.T0
      ≤ (((321772006510533 / 2 ^ 204 : ℚ) : ℚ) : ℝ) + (((337232685637896 / 2 ^ 203 : ℚ) : ℚ) : ℝ) := by
    show eps2 P512 (P2_3 : ℝ) (betaF P512 a512) 1296 ≤ _
    unfold eps2
    have hb := beta0_le P512 a512 phib512 L0_512 U1_512 1296 hphi512 (by decide +kernel) hL0_512 hU1_512
    have ht := tail_le_num P512 a512 lam512 (by unfold lam512; norm_num) phib512 L0_512 U2_512 Mb512 L1_512
      1296 (P512.eta1 ^ 2 * (P512.k * 256)) hphi512 (by decide +kernel) hL0_512 hU2_512
      (by decide +kernel) (by decide +kernel) hL1_512
    have hP2 : (0 : ℝ) ≤ (P2_3 : ℝ) := by unfold P2_3; norm_num
    have hA : (Nat.choose 128 2 : ℝ) * (P2_3 : ℝ) ^ (2 * P512.k) * betaF P512 a512 1296
        ≤ (((321772006510533 / 2 ^ 204 : ℚ) : ℚ) : ℝ) := by
      refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
      have e : (Nat.choose 128 2 : ℝ) * (P2_3 : ℝ) ^ (2 * P512.k)
          * (2 / (L0_512 : ℝ) * (phib512 : ℝ) ^ (P512.k * 256) * (U1_512 : ℝ) ^ 1296)
          = (((Nat.choose 128 2 : ℚ) * P2_3 ^ (2 * 2)
            * (2 / L0_512 * phib512 ^ (2 * 256) * U1_512 ^ 1296) : ℚ) : ℝ) := by
        rw [show P512.k = 2 from rfl]; push_cast; ring
      rw [e]
      exact Rat.cast_le.2 (by decide +kernel)
    have hB : 2 / (L0_512 : ℝ) * (phib512 : ℝ) ^ (P512.k * 256) * (1 / (L1_512 : ℝ)) * (Mb512 : ℝ) ^ (P512.k * 256)
        ≤ (((337232685637896 / 2 ^ 203 : ℚ) : ℚ) : ℝ) := by
      have e : 2 / (L0_512 : ℝ) * (phib512 : ℝ) ^ (P512.k * 256) * (1 / (L1_512 : ℝ)) * (Mb512 : ℝ) ^ (P512.k * 256)
          = ((2 / L0_512 * phib512 ^ (2 * 256) * (1 / L1_512) * Mb512 ^ (2 * 256) : ℚ) : ℝ) := by
        rw [show P512.k = 2 from rfl]; push_cast; ring
      rw [e]
      exact Rat.cast_le.2 (by decide +kernel)
    exact add_le_add hA (ht.trans hB)
  push_cast at h0 h1 h2 ⊢
  linarith

theorem epsIdeal512_le : (epsIdeal P512 : ℝ) ≤ (((292876076725973 / 2 ^ 195 : ℚ) : ℚ) : ℝ) := by
  rw [Eps.epsIdeal_512]
  exact Rat.cast_le.2 (by decide +kernel)

/-- **Theorem 2**, ML-KEM-512: the failure probability for any fixed message. -/
theorem main_fail_512 (m : Msg) : (failProb P512 m : ℝ) ≤ (2 : ℝ) ^ (-138.93 : ℝ) := by
  refine (general_fail P512 B512 m).trans ?_
  have hX := rpow_le_of (256 * ((292876076725973 / 2 ^ 195 : ℚ) + ((432148442917345 / 2 ^ 217 : ℚ) + (532196225874557 / 2 ^ 208 : ℚ) + (321772006510533 / 2 ^ 204 : ℚ) + (337232685637896 / 2 ^ 203 : ℚ))))
    (by positivity) 13893 100 (by norm_num) (by decide +kernel)
  rw [show (-138.93 : ℝ) = -((13893 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) by norm_num]
  refine le_trans ?_ hX
  have h1 := epsIdeal512_le
  have h2 := eps512
  push_cast at h1 h2 ⊢
  linarith

/-- **Theorem 2**, ML-KEM-512: `δ`-correctness. -/
theorem main_delta_512 : (deltaCorr P512 : ℝ) ≤ (2 : ℝ) ^ (-137.93 : ℝ) := by
  refine (general_delta P512 B512).trans ?_
  have hX := rpow_le_of (2 * 256 * ((292876076725973 / 2 ^ 195 : ℚ) + ((432148442917345 / 2 ^ 217 : ℚ) + (532196225874557 / 2 ^ 208 : ℚ) + (321772006510533 / 2 ^ 204 : ℚ) + (337232685637896 / 2 ^ 203 : ℚ))))
    (by positivity) 13793 100 (by norm_num) (by decide +kernel)
  rw [show (-137.93 : ℝ) = -((13793 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) by norm_num]
  refine le_trans ?_ hX
  have h1 := epsIdeal512_le
  have h2 := eps512
  push_cast at h1 h2 ⊢
  linarith

/-! ### ML-KEM-768 -/

def a768 : ℚ := (843 / 5000 : ℚ)
def lam768 : ℚ := (2973 / 10000 : ℚ)
def U1_768 : ℚ := (507157232314953316977269 / 500000000000000000000000 : ℚ)
def phib768 : ℚ := (264624764062365033086839 / 250000000000000000000000 : ℚ)
def L0_768 : ℚ := (199287253757569713625169900000000000000000000000000000 / 1 : ℚ)
def U2_768 : ℚ := (1365489510362659768153223 / 1000000000000000000000000 : ℚ)
def Mb768 : ℚ := (373079625390582789389117 / 250000000000000000000000 : ℚ)
def L1_768 : ℚ := (75548149318087428945253870000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 / 1 : ℚ)

theorem theta768 : (theta P768 : ℝ) = 728 := by
  have : theta P768 = 728 := by decide +kernel
  rw [this]; norm_num

theorem hU1_768 : Real.exp ((a768 : ℝ) ^ 2 * P768.eta1 / 4) ≤ (U1_768 : ℝ) := by
  have e : (a768 : ℝ) ^ 2 * P768.eta1 / 4 = ((a768 ^ 2 * 2 / 4 : ℚ) : ℝ) := by
    rw [show P768.eta1 = 2 from rfl]; push_cast; ring
  rw [e]
  exact exp_le _ (by unfold a768; norm_num) (by unfold a768; norm_num) _ (by decide +kernel)

theorem hphi768 : phiChernoff P768 a768 ≤ phib768 :=
  phi_le P768 a768 U1_768 phib768 hU1_768 (by decide +kernel)

theorem hL0_768 : (L0_768 : ℝ) ≤ Real.exp ((a768 : ℝ) * theta P768 - (a768 : ℝ) ^ 2 / 4 * P768.eta2) := by
  have e : (a768 : ℝ) * theta P768 - (a768 : ℝ) ^ 2 / 4 * P768.eta2
      = ((122 : ℕ) : ℝ) + (((36329351 / 50000000 : ℚ)) : ℚ) := by
    rw [theta768, show P768.eta2 = 2 from rfl]; unfold a768; push_cast; norm_num
  rw [e]
  exact exp_ge 122 _ (by norm_num) (by norm_num) _ (by decide +kernel) (by decide +kernel)

theorem hU2_768 : Real.exp ((a768 : ℝ) ^ 2 * P768.eta1 / 4 + lam768) ≤ (U2_768 : ℝ) := by
  have e : (a768 : ℝ) ^ 2 * P768.eta1 / 4 + lam768 = ((a768 ^ 2 * 2 / 4 + lam768 : ℚ) : ℝ) := by
    rw [show P768.eta1 = 2 from rfl]; push_cast; ring
  rw [e]
  exact exp_le _ (by unfold a768 lam768; norm_num) (by unfold a768 lam768; norm_num) _ (by decide +kernel)

theorem hL1_768 : (L1_768 : ℝ) ≤ Real.exp ((lam768 : ℝ) * (1245 + 1)) := by
  have e : (lam768 : ℝ) * (1245 + 1) = ((370 : ℕ) : ℝ) + (((2179 / 5000 : ℚ)) : ℚ) := by
    unfold lam768; push_cast; norm_num
  rw [e]
  exact exp_ge 370 _ (by norm_num) (by norm_num) _ (by decide +kernel) (by decide +kernel)

noncomputable def B768 : Bounds P768 where
  rhoB := rhoB 829 1024 (85293 / 100000) (8452 / 10000) (7046 / 10000)
  kappaB := ((4175 / 10000 : ℚ) : ℝ)
  P1 := (P1_2 : ℝ)
  P2 := (P2_2 : ℝ)
  beta := betaF P768 a768
  T0 := 1245
  h_rho := h_rho_of P768 829 1024 _ _ _ L10 (by decide) (by decide) (by decide +kernel)
    (by decide) (by unfold Rho.Valid; decide +kernel) rho_768_p rho_768_m crude_768_2 crude_768_r
  h_kappa := fun w a hw => (Kappa.kappa_768 w a hw).trans (by norm_num)
  h_P1 := fun S hS => P1_eta2 P768 rfl S hS
  h_P2 := fun S hS => P2_eta2 P768 rfl S hS
  h_beta := fun T => ⟨a768, by unfold a768; norm_num, le_rfl⟩
  h_mono := betaF_mono P768 _

theorem eps768 : B768.eps ≤ (((471662781503726 / 2 ^ 225 : ℚ) + (393333344018180 / 2 ^ 248 : ℚ) + (483550039995894 / 2 ^ 252 : ℚ) + (295678936326351 / 2 ^ 252 : ℚ) : ℚ) : ℝ) := by
  unfold Bounds.eps
  have h0 : eps0 P768 B768.rhoB ≤ (((471662781503726 / 2 ^ 225 : ℚ) : ℚ) : ℝ) :=
    (eps0_le P768 829 1024 (85293 / 100000) (8452 / 10000) (7046 / 10000) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)).trans (Rat.cast_le.2 (by decide +kernel))
  have h1 : eps1 P768 B768.kappaB B768.P1 ≤ (((393333344018180 / 2 ^ 248 : ℚ) : ℚ) : ℝ) := by
    have e : eps1 P768 ((4175 / 10000 : ℚ) : ℝ) (P1_2 : ℝ) = (((3329 * 256 / 4) * P1_2 ^ (2 * 3)
        * ((1 + 3328 * (4175 / 10000 : ℚ) ^ 128) ^ (2 * 3) - 1) : ℚ) : ℝ) := by
      unfold eps1; rw [show P768.k = 3 from rfl]; push_cast; ring
    show eps1 P768 ((4175 / 10000 : ℚ) : ℝ) (P1_2 : ℝ) ≤ _
    rw [e]
    exact Rat.cast_le.2 (by decide +kernel)
  have h2 : eps2 P768 B768.P2 B768.beta B768.T0
      ≤ (((483550039995894 / 2 ^ 252 : ℚ) : ℚ) : ℝ) + (((295678936326351 / 2 ^ 252 : ℚ) : ℚ) : ℝ) := by
    show eps2 P768 (P2_2 : ℝ) (betaF P768 a768) 1245 ≤ _
    unfold eps2
    have hb := beta0_le P768 a768 phib768 L0_768 U1_768 1245 hphi768 (by decide +kernel) hL0_768 hU1_768
    have ht := tail_le_num P768 a768 lam768 (by unfold lam768; norm_num) phib768 L0_768 U2_768 Mb768 L1_768
      1245 (P768.eta1 ^ 2 * (P768.k * 256)) hphi768 (by decide +kernel) hL0_768 hU2_768
      (by decide +kernel) (by decide +kernel) hL1_768
    have hP2 : (0 : ℝ) ≤ (P2_2 : ℝ) := by unfold P2_2; norm_num
    have hA : (Nat.choose 128 2 : ℝ) * (P2_2 : ℝ) ^ (2 * P768.k) * betaF P768 a768 1245
        ≤ (((483550039995894 / 2 ^ 252 : ℚ) : ℚ) : ℝ) := by
      refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
      have e : (Nat.choose 128 2 : ℝ) * (P2_2 : ℝ) ^ (2 * P768.k)
          * (2 / (L0_768 : ℝ) * (phib768 : ℝ) ^ (P768.k * 256) * (U1_768 : ℝ) ^ 1245)
          = (((Nat.choose 128 2 : ℚ) * P2_2 ^ (2 * 3)
            * (2 / L0_768 * phib768 ^ (3 * 256) * U1_768 ^ 1245) : ℚ) : ℝ) := by
        rw [show P768.k = 3 from rfl]; push_cast; ring
      rw [e]
      exact Rat.cast_le.2 (by decide +kernel)
    have hB : 2 / (L0_768 : ℝ) * (phib768 : ℝ) ^ (P768.k * 256) * (1 / (L1_768 : ℝ)) * (Mb768 : ℝ) ^ (P768.k * 256)
        ≤ (((295678936326351 / 2 ^ 252 : ℚ) : ℚ) : ℝ) := by
      have e : 2 / (L0_768 : ℝ) * (phib768 : ℝ) ^ (P768.k * 256) * (1 / (L1_768 : ℝ)) * (Mb768 : ℝ) ^ (P768.k * 256)
          = ((2 / L0_768 * phib768 ^ (3 * 256) * (1 / L1_768) * Mb768 ^ (3 * 256) : ℚ) : ℝ) := by
        rw [show P768.k = 3 from rfl]; push_cast; ring
      rw [e]
      exact Rat.cast_le.2 (by decide +kernel)
    exact add_le_add hA (ht.trans hB)
  push_cast at h0 h1 h2 ⊢
  linarith

theorem epsIdeal768_le : (epsIdeal P768 : ℝ) ≤ (((559029754341752 / 2 ^ 222 : ℚ) : ℚ) : ℝ) := by
  rw [Eps.epsIdeal_768]
  exact Rat.cast_le.2 (by decide +kernel)

/-- **Theorem 2**, ML-KEM-768: the failure probability for any fixed message. -/
theorem main_fail_768 (m : Msg) : (failProb P768 m : ℝ) ≤ (2 : ℝ) ^ (-164.86 : ℝ) := by
  refine (general_fail P768 B768 m).trans ?_
  have hX := rpow_le_of (256 * ((559029754341752 / 2 ^ 222 : ℚ) + ((471662781503726 / 2 ^ 225 : ℚ) + (393333344018180 / 2 ^ 248 : ℚ) + (483550039995894 / 2 ^ 252 : ℚ) + (295678936326351 / 2 ^ 252 : ℚ))))
    (by positivity) 16486 100 (by norm_num) (by decide +kernel)
  rw [show (-164.86 : ℝ) = -((16486 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) by norm_num]
  refine le_trans ?_ hX
  have h1 := epsIdeal768_le
  have h2 := eps768
  push_cast at h1 h2 ⊢
  linarith

/-- **Theorem 2**, ML-KEM-768: `δ`-correctness. -/
theorem main_delta_768 : (deltaCorr P768 : ℝ) ≤ (2 : ℝ) ^ (-163.86 : ℝ) := by
  refine (general_delta P768 B768).trans ?_
  have hX := rpow_le_of (2 * 256 * ((559029754341752 / 2 ^ 222 : ℚ) + ((471662781503726 / 2 ^ 225 : ℚ) + (393333344018180 / 2 ^ 248 : ℚ) + (483550039995894 / 2 ^ 252 : ℚ) + (295678936326351 / 2 ^ 252 : ℚ))))
    (by positivity) 16386 100 (by norm_num) (by decide +kernel)
  rw [show (-163.86 : ℝ) = -((16386 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) by norm_num]
  refine le_trans ?_ hX
  have h1 := epsIdeal768_le
  have h2 := eps768
  push_cast at h1 h2 ⊢
  linarith

/-! ### ML-KEM-1024 -/

def a1024 : ℚ := (1817 / 10000 : ℚ)
def lam1024 : ℚ := (597 / 2000 : ℚ)
def U1_1024 : ℚ := (127080555709472296019713 / 125000000000000000000000 : ℚ)
def phib1024 : ℚ := (1042661580894570502678357 / 1000000000000000000000000 : ℚ)
def L0_1024 : ℚ := (34966377854994491292276850000000000000000000000000000000000000 / 1 : ℚ)
def U2_1024 : ℚ := (685134756287771140181577 / 500000000000000000000000 : ℚ)
def Mb1024 : ℚ := (1500825565785339868635397 / 1000000000000000000000000 : ℚ)
def L1_1024 : ℚ := (3116217367711425995739806000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 / 1 : ℚ)

theorem theta1024 : (theta P1024 : ℝ) = 780 := by
  have : theta P1024 = 780 := by decide +kernel
  rw [this]; norm_num

theorem hU1_1024 : Real.exp ((a1024 : ℝ) ^ 2 * P1024.eta1 / 4) ≤ (U1_1024 : ℝ) := by
  have e : (a1024 : ℝ) ^ 2 * P1024.eta1 / 4 = ((a1024 ^ 2 * 2 / 4 : ℚ) : ℝ) := by
    rw [show P1024.eta1 = 2 from rfl]; push_cast; ring
  rw [e]
  exact exp_le _ (by unfold a1024; norm_num) (by unfold a1024; norm_num) _ (by decide +kernel)

theorem hphi1024 : phiChernoff P1024 a1024 ≤ phib1024 :=
  phi_le P1024 a1024 U1_1024 phib1024 hU1_1024 (by decide +kernel)

theorem hL0_1024 : (L0_1024 : ℝ) ≤ Real.exp ((a1024 : ℝ) * theta P1024 - (a1024 : ℝ) ^ 2 / 4 * P1024.eta2) := by
  have e : (a1024 : ℝ) * theta P1024 - (a1024 : ℝ) ^ 2 / 4 * P1024.eta2
      = ((141 : ℕ) : ℝ) + (((141898511 / 200000000 : ℚ)) : ℚ) := by
    rw [theta1024, show P1024.eta2 = 2 from rfl]; unfold a1024; push_cast; norm_num
  rw [e]
  exact exp_ge 141 _ (by norm_num) (by norm_num) _ (by decide +kernel) (by decide +kernel)

theorem hU2_1024 : Real.exp ((a1024 : ℝ) ^ 2 * P1024.eta1 / 4 + lam1024) ≤ (U2_1024 : ℝ) := by
  have e : (a1024 : ℝ) ^ 2 * P1024.eta1 / 4 + lam1024 = ((a1024 ^ 2 * 2 / 4 + lam1024 : ℚ) : ℝ) := by
    rw [show P1024.eta1 = 2 from rfl]; push_cast; ring
  rw [e]
  exact exp_le _ (by unfold a1024 lam1024; norm_num) (by unfold a1024 lam1024; norm_num) _ (by decide +kernel)

theorem hL1_1024 : (L1_1024 : ℝ) ≤ Real.exp ((lam1024 : ℝ) * (1669 + 1)) := by
  have e : (lam1024 : ℝ) * (1669 + 1) = ((498 : ℕ) : ℝ) + (((99 / 200 : ℚ)) : ℚ) := by
    unfold lam1024; push_cast; norm_num
  rw [e]
  exact exp_ge 498 _ (by norm_num) (by norm_num) _ (by decide +kernel) (by decide +kernel)

noncomputable def B1024 : Bounds P1024 where
  rhoB := rhoB 2079 2048 (61133 / 100000) (7393 / 10000) (6563 / 10000)
  kappaB := ((4171 / 10000 : ℚ) : ℝ)
  P1 := (P1_2 : ℝ)
  P2 := (P2_2 : ℝ)
  beta := betaF P1024 a1024
  T0 := 1669
  h_rho := h_rho_of P1024 2079 2048 _ _ _ L11 (by decide) (by decide) (by decide +kernel)
    (by decide) (by unfold Rho.Valid; decide +kernel) rho_1024_p rho_1024_m crude_1024_2 crude_1024_r
  h_kappa := fun w a hw => (Kappa.kappa_1024 w a hw).trans (by norm_num)
  h_P1 := fun S hS => P1_eta2 P1024 rfl S hS
  h_P2 := fun S hS => P2_eta2 P1024 rfl S hS
  h_beta := fun T => ⟨a1024, by unfold a1024; norm_num, le_rfl⟩
  h_mono := betaF_mono P1024 _

theorem eps1024 : B1024.eps ≤ (((481117329244617 / 2 ^ 495 : ℚ) + (351230573779335 / 2 ^ 271 : ℚ) + (384175512487960 / 2 ^ 309 : ℚ) + (529671777637365 / 2 ^ 310 : ℚ) : ℚ) : ℝ) := by
  unfold Bounds.eps
  have h0 : eps0 P1024 B1024.rhoB ≤ (((481117329244617 / 2 ^ 495 : ℚ) : ℚ) : ℝ) :=
    (eps0_le P1024 2079 2048 (61133 / 100000) (7393 / 10000) (6563 / 10000) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)).trans (Rat.cast_le.2 (by decide +kernel))
  have h1 : eps1 P1024 B1024.kappaB B1024.P1 ≤ (((351230573779335 / 2 ^ 271 : ℚ) : ℚ) : ℝ) := by
    have e : eps1 P1024 ((4171 / 10000 : ℚ) : ℝ) (P1_2 : ℝ) = (((3329 * 256 / 4) * P1_2 ^ (2 * 4)
        * ((1 + 3328 * (4171 / 10000 : ℚ) ^ 128) ^ (2 * 4) - 1) : ℚ) : ℝ) := by
      unfold eps1; rw [show P1024.k = 4 from rfl]; push_cast; ring
    show eps1 P1024 ((4171 / 10000 : ℚ) : ℝ) (P1_2 : ℝ) ≤ _
    rw [e]
    exact Rat.cast_le.2 (by decide +kernel)
  have h2 : eps2 P1024 B1024.P2 B1024.beta B1024.T0
      ≤ (((384175512487960 / 2 ^ 309 : ℚ) : ℚ) : ℝ) + (((529671777637365 / 2 ^ 310 : ℚ) : ℚ) : ℝ) := by
    show eps2 P1024 (P2_2 : ℝ) (betaF P1024 a1024) 1669 ≤ _
    unfold eps2
    have hb := beta0_le P1024 a1024 phib1024 L0_1024 U1_1024 1669 hphi1024 (by decide +kernel) hL0_1024 hU1_1024
    have ht := tail_le_num P1024 a1024 lam1024 (by unfold lam1024; norm_num) phib1024 L0_1024 U2_1024 Mb1024 L1_1024
      1669 (P1024.eta1 ^ 2 * (P1024.k * 256)) hphi1024 (by decide +kernel) hL0_1024 hU2_1024
      (by decide +kernel) (by decide +kernel) hL1_1024
    have hP2 : (0 : ℝ) ≤ (P2_2 : ℝ) := by unfold P2_2; norm_num
    have hA : (Nat.choose 128 2 : ℝ) * (P2_2 : ℝ) ^ (2 * P1024.k) * betaF P1024 a1024 1669
        ≤ (((384175512487960 / 2 ^ 309 : ℚ) : ℚ) : ℝ) := by
      refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
      have e : (Nat.choose 128 2 : ℝ) * (P2_2 : ℝ) ^ (2 * P1024.k)
          * (2 / (L0_1024 : ℝ) * (phib1024 : ℝ) ^ (P1024.k * 256) * (U1_1024 : ℝ) ^ 1669)
          = (((Nat.choose 128 2 : ℚ) * P2_2 ^ (2 * 4)
            * (2 / L0_1024 * phib1024 ^ (4 * 256) * U1_1024 ^ 1669) : ℚ) : ℝ) := by
        rw [show P1024.k = 4 from rfl]; push_cast; ring
      rw [e]
      exact Rat.cast_le.2 (by decide +kernel)
    have hB : 2 / (L0_1024 : ℝ) * (phib1024 : ℝ) ^ (P1024.k * 256) * (1 / (L1_1024 : ℝ)) * (Mb1024 : ℝ) ^ (P1024.k * 256)
        ≤ (((529671777637365 / 2 ^ 310 : ℚ) : ℚ) : ℝ) := by
      have e : 2 / (L0_1024 : ℝ) * (phib1024 : ℝ) ^ (P1024.k * 256) * (1 / (L1_1024 : ℝ)) * (Mb1024 : ℝ) ^ (P1024.k * 256)
          = ((2 / L0_1024 * phib1024 ^ (4 * 256) * (1 / L1_1024) * Mb1024 ^ (4 * 256) : ℚ) : ℝ) := by
        rw [show P1024.k = 4 from rfl]; push_cast; ring
      rw [e]
      exact Rat.cast_le.2 (by decide +kernel)
    exact add_le_add hA (ht.trans hB)
  push_cast at h0 h1 h2 ⊢
  linarith

theorem epsIdeal1024_le : (epsIdeal P1024 : ℝ) ≤ (((289150657571750 / 2 ^ 231 : ℚ) : ℚ) : ℝ) := by
  rw [Eps.epsIdeal_1024]
  exact Rat.cast_le.2 (by decide +kernel)

/-- **Theorem 2**, ML-KEM-1024: the failure probability for any fixed message. -/
theorem main_fail_1024 (m : Msg) : (failProb P1024 m : ℝ) ≤ (2 : ℝ) ^ (-174.96 : ℝ) := by
  refine (general_fail P1024 B1024 m).trans ?_
  have hX := rpow_le_of (256 * ((289150657571750 / 2 ^ 231 : ℚ) + ((481117329244617 / 2 ^ 495 : ℚ) + (351230573779335 / 2 ^ 271 : ℚ) + (384175512487960 / 2 ^ 309 : ℚ) + (529671777637365 / 2 ^ 310 : ℚ))))
    (by positivity) 17496 100 (by norm_num) (by decide +kernel)
  rw [show (-174.96 : ℝ) = -((17496 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) by norm_num]
  refine le_trans ?_ hX
  have h1 := epsIdeal1024_le
  have h2 := eps1024
  push_cast at h1 h2 ⊢
  linarith

/-- **Theorem 2**, ML-KEM-1024: `δ`-correctness. -/
theorem main_delta_1024 : (deltaCorr P1024 : ℝ) ≤ (2 : ℝ) ^ (-173.96 : ℝ) := by
  refine (general_delta P1024 B1024).trans ?_
  have hX := rpow_le_of (2 * 256 * ((289150657571750 / 2 ^ 231 : ℚ) + ((481117329244617 / 2 ^ 495 : ℚ) + (351230573779335 / 2 ^ 271 : ℚ) + (384175512487960 / 2 ^ 309 : ℚ) + (529671777637365 / 2 ^ 310 : ℚ))))
    (by positivity) 17396 100 (by norm_num) (by decide +kernel)
  rw [show (-173.96 : ℝ) = -((17396 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) by norm_num]
  refine le_trans ?_ hX
  have h1 := epsIdeal1024_le
  have h2 := eps1024
  push_cast at h1 h2 ⊢
  linarith

end Theorem2

end KyberCorrectness
