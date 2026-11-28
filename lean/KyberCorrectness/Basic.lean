/-
  Compression errors, the centred binomial law and decoding (paper, Section 2.2; code/common.py),
  with finite facts checked by the kernel. The parameters and the compression maps themselves are
  in `Spec/Params.lean`.

-/
import KyberCorrectness.Spec.Params

namespace KyberCorrectness

/-- Centred representative modulo `q`, in `[-(q-1)/2, (q-1)/2]`. -/
def cen (x : Int) : Int :=
  let r := x % (q : Int)
  if r > (q : Int) / 2 then r - q else r

/-- The compression error `c_d(x)`: centred representative of `Decompress_d(Compress_d(x)) - x`. -/
def cerr (d x : Nat) : Int := cen ((decompress d (compress d x) : Int) - x)

/-- Number of `x ∈ [0, q)` with `c_d(x) = v`: the law `χ_d` times `q`. -/
def errCount (d : Nat) (v : Int) : Nat :=
  ((List.range q).filter (fun x => cerr d x == v)).length

/-- Largest magnitude of the compression error `c_d`. -/
def maxErr (d : Nat) : Nat :=
  (List.range q).foldl (fun m x => max m (cerr d x).natAbs) 0

/-! ### Centred binomial law, as integer counts over `4^η` -/

/-- Binomial coefficient (Lean core has none). -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, j + 1 => binom m j + binom m (j + 1)

/-- `Pr[B_η = x] · 4^η = C(2η, x + η)`. -/
def cbdCount (eta : Nat) (x : Int) : Nat :=
  if -(eta : Int) ≤ x ∧ x ≤ (eta : Int) then binom (2 * eta) (x + (eta : Int)).toNat else 0

/-! ### Decoding (Lemma 3) -/

/-- `x ∈ D_b`, with `D_0 = [-832, 832]` and `D_1 = [-832, 831]`. -/
def inD (b : Nat) (y : Int) : Bool :=
  if b = 0 then decide (-832 ≤ y ∧ y ≤ 832) else decide (-832 ≤ y ∧ y ≤ 831)

/-- The set `Bad_b`: the pair `(z, u)` makes a coefficient with value `b` fail. -/
def bad (P : Params) (b : Nat) (z : Int) (u : Nat) : Bool :=
  !(inD b (z + cerr P.dv (1665 * b + u)))

/-- The threshold `θ = ⌊q/4⌋ - max |c_dv|` of Section 3.4. -/
def theta (P : Params) : Nat := q / 4 - maxErr P.dv

/-! ### Finite facts, checked by evaluation

These are the numbers that the paper states in Sections 2.2 and 4.2. Each is a closed
decidable statement over at most `2 q` values.
They are checked by the kernel (`decide +kernel`), with no native code. -/

theorem decompress_one : decompress 1 1 = 1665 := by decide +kernel

/-- Boolean form of Lemma 3: for `b ∈ {0, 1}` and every integer `y ∈ D_b`,
`Compress_1((1665 b + y) mod q) = b`. -/
def decodeOK : Bool :=
  [0, 1].all fun b =>
    (List.range 1665).all fun i =>
      !(inD b ((i : Int) - 832)) ||
        compress 1 ((1665 * (b : Int) + ((i : Int) - 832)) % (q : Int)).toNat == b

/-- Lemma 3 (decoding), as a finite check. -/
theorem decode : decodeOK = true := by decide +kernel

theorem maxErr_dv4  : maxErr 4  = 104 := by decide +kernel
theorem maxErr_dv5  : maxErr 5  = 52  := by decide +kernel
theorem maxErr_du10 : maxErr 10 = 2   := by decide +kernel
theorem maxErr_du11 : maxErr 11 = 1   := by decide +kernel

theorem theta_512  : theta P512  = 728 := by decide +kernel
theorem theta_768  : theta P768  = 728 := by decide +kernel
theorem theta_1024 : theta P1024 = 780 := by decide +kernel

/-- The law `χ_10` (Section 4.2). -/
theorem chi10 :
    errCount 10 (-2) = 128 ∧ errCount 10 (-1) = 1024 ∧ errCount 10 0 = 1024 ∧
    errCount 10 1 = 1024 ∧ errCount 10 2 = 129 := by decide +kernel

/-- The law `χ_11` (Section 4.2). -/
theorem chi11 :
    errCount 11 (-1) = 640 ∧ errCount 11 0 = 2048 ∧ errCount 11 1 = 641 := by decide +kernel

end KyberCorrectness
