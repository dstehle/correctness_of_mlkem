/-
  The exact computation of `ε^ideal` (Theorem 2), as natural numbers that the Lean kernel can
  evaluate: the laws of the three kinds of summands of `N^ideal + C`, evaluated at `B = 2^w`
  (Kronecker substitution), and prefix sums of the coefficients of their product.
-/
import Mathlib
import KyberCorrectness.Law

namespace KyberCorrectness

namespace Eps

open Finset

/-- The law of `B_η`, offset by `η`, at `X = 2^w`. -/
def packCbd (η w : ℕ) : ℕ :=
  ∑ e ∈ Icc (-(η : ℤ)) η, cbdCount η e <<< (w * (e + η).toNat)

/-- The law of `E R` with `E, R ← B_η`, offset by `η²`, at `X = 2^w`. -/
def packER (η w : ℕ) : ℕ :=
  ∑ e ∈ Icc (-(η : ℤ)) η, ∑ r ∈ Icc (-(η : ℤ)) η,
    cbdCount η e * cbdCount η r <<< (w * (e * r + ((η * η : ℕ) : ℤ)).toNat)

/-- The law of `-S (E' + C)` with `S ← B_η1`, `E' ← B_η2`, `C ← χ_du`, offset by `o`
(with `m ≥ max |c_du|`), at `X = 2^w`. -/
def packSEC (P : Params) (m o w : ℕ) : ℕ :=
  ∑ s ∈ Icc (-(P.eta1 : ℤ)) P.eta1, ∑ e ∈ Icc (-(P.eta2 : ℤ)) P.eta2, ∑ v ∈ Icc (-(m : ℤ)) m,
    cbdCount P.eta1 s * cbdCount P.eta2 e * errCount P.du v
      <<< (w * (-(s * (e + v)) + (o : ℤ)).toNat)

/-- The law of `c_dv(x)` for `x` uniform, offset by `m ≥ max |c_dv|`, at `X = 2^w`. -/
def packChi (d m w : ℕ) : ℕ :=
  ∑ v ∈ Icc (-(m : ℤ)) m, errCount d v <<< (w * (v + m).toNat)

/-- The numerical data of a parameter set: `mu ≥ max |c_du|`, `mv ≥ max |c_dv|`, and the width
`w` of the bit fields. -/
structure Data where
  mu : ℕ
  mv : ℕ
  w : ℕ

/-- The offset of `-S (E' + C)`. -/
def oSEC (P : Params) (D : Data) : ℕ := P.eta1 * (P.eta2 + D.mu)

/-- The offset of `N^ideal + C`. -/
def oT (P : Params) (D : Data) : ℕ :=
  P.k * 256 * (P.eta1 * P.eta1) + (P.k * 256 * oSEC P D + (P.eta2 + D.mv))

/-- The law of `N^ideal + C`, offset by `oT`, at `X = 2^w`. -/
def packN (P : Params) (D : Data) : ℕ :=
  packER P.eta1 D.w ^ (P.k * 256)
    * (packSEC P D.mu (oSEC P D) D.w ^ (P.k * 256)
      * (packCbd P.eta2 D.w * packChi P.dv D.mv D.w))

/-- `1 + B + ⋯ + B^M` with `B = 2^w`. Shifts rather than powers of `2`: the kernel evaluates
`Nat.pow` only below a size limit. -/
def geomB (w M : ℕ) : ℕ := ((1 <<< (w * (M + 1))) - 1) / ((1 <<< w) - 1)

/-- Digit `m` in base `2^w`. -/
def digit (X w m : ℕ) : ℕ := (X >>> (w * m)) % (1 <<< w)

/-- The number of outcomes with `N^ideal + C ≤ z`: the digit `m = z + oT` of the product of the
digits `0, …, m` of the law by `1 + B + ⋯ + B^m`. -/
def cntLe (P : Params) (D : Data) (z : ℤ) : ℕ :=
  digit ((packN P D % (1 <<< (D.w * ((z + oT P D).toNat + 1)))) * geomB D.w (z + oT P D).toNat)
    D.w (z + oT P D).toNat

/-- The number of outcomes of the coins of `N^ideal + C`. -/
def total (P : Params) : ℕ :=
  4 ^ (P.eta1 * P.k * 768) * 4 ^ (P.k * P.eta2 * 256) * 4 ^ P.eta2 * 3329 ^ (P.k * 256) * 3329

def D512 : Data := ⟨2, 104, 17280⟩
def D768 : Data := ⟨2, 104, 21312⟩
def D1024 : Data := ⟨1, 52, 28416⟩

end Eps

end KyberCorrectness
