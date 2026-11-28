/-
  # Specification, part 1: parameters and compression maps

  Together with `Spec/Scheme.lean` and `Main.lean`, this is what has to be read to check what is
  proved: the statement of Theorem 2 only refers to the definitions of `Spec/Params.lean` and
  `Spec/Scheme.lean`.
  This file uses Lean core only (no Mathlib), so that every definition is executable.
-/

namespace KyberCorrectness

/-! ### Parameters (Table 2 of the paper) -/

/-- The modulus `q = 3329`. -/
def q : Nat := 3329

/-- The ring degree `n = 256`. -/
def n : Nat := 256

/-- The parameters of one ML-KEM parameter set (Table 2 of the paper). -/
structure Params where
  k    : Nat
  eta1 : Nat
  eta2 : Nat
  du   : Nat
  dv   : Nat
  deriving Repr, DecidableEq

def P512  : Params := ⟨2, 3, 2, 10, 4⟩
def P768  : Params := ⟨3, 2, 2, 10, 4⟩
def P1024 : Params := ⟨4, 2, 2, 11, 5⟩

/-! ### Compression (FIPS 203, (4.7) and (4.8)) -/

/-- `Compress_d(x) = ⌊2^d x / q + 1/2⌋ mod 2^d`, for `x` taken modulo `q`.
As `q` is odd, `⌊(2^d x + q/2)/q⌋ = ⌊(2^d x + ⌊q/2⌋)/q⌋`. -/
def compress (d x : Nat) : Nat := ((x % q) * 2 ^ d + q / 2) / q % 2 ^ d

/-- `Decompress_d(y) = ⌊q y / 2^d + 1/2⌋`. Requires `d ≥ 1`. -/
def decompress (d y : Nat) : Nat := (q * y + 2 ^ (d - 1)) / 2 ^ d

end KyberCorrectness
