/-
  # Specification, part 2: the ring, the noise, K-PKE and the correctness notions

  Together with `Spec/Params.lean` and `Main.lean`, this is what has to be read to check what is
  proved. It contains the ring `R_q`, the sampling of the centred binomial noise from uniform bits,
  K-PKE (Figure 1 of the paper), the failure probability of a message and `δ`-correctness. It only
  depends on Mathlib (for `ZMod`, finite sums and `Fintype`). `AUDIT_FIPS203.md` compares these
  definitions with FIPS 203, and `Fips203Test.lean` checks them by evaluation, against the formulas
  of FIPS 203 and against values computed by implementations of FIPS 203.

  Probability model (Section 2.2, "Random oracle model"): every random choice is a uniform
  element of a finite type. The matrix A is uniform in R_q^{k×k}, and each centred binomial
  coefficient is computed from 2η uniform bits, as in FIPS 203. A probability is then the
  number of favourable outcomes divided by the number of outcomes. The seed collision of
  probability 2^-256 mentioned in the paper is excluded by construction: the key coins and the
  encryption coins are independent.

  K-PKE is simplified as in Figure 1: no byte encodings, and A, s, t are not stored in the NTT
  domain.
-/
import Mathlib
import KyberCorrectness.Spec.Params

namespace KyberCorrectness

open Finset

/-! ### The ring `R_q` -/

/-- `Z_q`. -/
abbrev Zq := ZMod 3329

instance : Fact (Nat.Prime 3329) := ⟨by norm_num⟩

/-- `R_q = Z_q[X]/(X^256 + 1)`, as coefficient vectors. -/
abbrev Rq := Fin 256 → Zq

instance : NeZero (3329 : ℕ) := ⟨by norm_num⟩

/-- `Z_q` is finite (stated explicitly so that instance search finds it through `Rq`). -/
instance : Fintype Zq := ZMod.fintype 3329

instance : Fintype Rq := inferInstance

/-- The negacyclic product in `Z_q[X]/(X^m + 1)`. -/
def negaMul {m : ℕ} (a b : Fin m → Zq) : Fin m → Zq := fun i =>
  ∑ j : Fin m, ∑ l : Fin m,
    if (j : ℕ) + l = i then a j * b l
    else if (j : ℕ) + l = i + m then -(a j * b l) else 0

/-! ### Finite probability -/

/-- Probability of an event under the uniform distribution on a finite type. -/
def prob (Ω : Type*) [Fintype Ω] (E : Ω → Prop) [DecidablePred E] : ℚ :=
  ((univ.filter E).card : ℚ) / (Fintype.card Ω : ℚ)

/-! ### Centred binomial samples from coins -/

/-- The coins of one centred binomial sample: `η` pairs of uniform bits. -/
abbrev Coins (η : ℕ) := Fin η → Bool × Bool

/-- `B_η = Σ_i (a_i - b_i)`. -/
def cbd {η : ℕ} (c : Coins η) : ℤ := ∑ i, (((c i).1.toNat : ℤ) - ((c i).2.toNat : ℤ))

/-- The coins of a polynomial with centred binomial coefficients. -/
abbrev Noise (η : ℕ) := Fin 256 → Coins η

/-- The polynomial with centred binomial coefficients obtained from coins. -/
def noise {η : ℕ} (x : Noise η) : Rq := fun i => ((cbd (x i) : ℤ) : Zq)

/-! ### Linear algebra over R_q -/

/-- `A s`. -/
def matVec {k : ℕ} (A : Fin k → Fin k → Rq) (s : Fin k → Rq) : Fin k → Rq :=
  fun i => ∑ j, negaMul (A i j) (s j)

/-- `Aᵀ r`. -/
def matTVec {k : ℕ} (A : Fin k → Fin k → Rq) (r : Fin k → Rq) : Fin k → Rq :=
  fun i => ∑ j, negaMul (A j i) (r j)

/-- `aᵀ b`. -/
def innerR {k : ℕ} (a b : Fin k → Rq) : Rq := ∑ i, negaMul (a i) (b i)

/-! ### Compression of polynomials -/

def compressPoly (d : ℕ) (x : Rq) : Fin 256 → ℕ := fun i => compress d (x i).val

def decompressPoly (d : ℕ) (y : Fin 256 → ℕ) : Rq := fun i => ((decompress d (y i) : ℕ) : Zq)

/-! ### K-PKE (Figure 1) -/

/-- Messages: `n = 256` bits. -/
abbrev Msg := Fin 256 → Bool

/-- `μ = Decompress_1(m) = 1665 · m`. -/
def encodeMsg (m : Msg) : Rq := fun i => if m i then 1665 else 0

/-- The coins of `KeyGen`: `(A, s, e)`. -/
abbrev KeyCoins (P : Params) :=
  (Fin P.k → Fin P.k → Rq) × (Fin P.k → Noise P.eta1) × (Fin P.k → Noise P.eta1)

/-- The coins of `Enc`: `(r, e_1, e_2)`. -/
abbrev EncCoins (P : Params) :=
  (Fin P.k → Noise P.eta1) × (Fin P.k → Noise P.eta2) × Noise P.eta2

instance (P : Params) : Fintype (KeyCoins P) :=
  inferInstanceAs
    (Fintype ((Fin P.k → Fin P.k → Rq) × (Fin P.k → Noise P.eta1) × (Fin P.k → Noise P.eta1)))

instance (P : Params) : Fintype (EncCoins P) :=
  inferInstanceAs (Fintype ((Fin P.k → Noise P.eta1) × (Fin P.k → Noise P.eta2) × Noise P.eta2))

/-- Public key `(A, t)`. -/
abbrev PubKey (P : Params) := (Fin P.k → Fin P.k → Rq) × (Fin P.k → Rq)

/-- Secret key `s`. -/
abbrev SecKey (P : Params) := Fin P.k → Rq

/-- Ciphertext `(c_1, c_2)`. -/
abbrev Ctxt (P : Params) := (Fin P.k → Fin 256 → ℕ) × (Fin 256 → ℕ)

/-- `KeyGen`: `t = A s + e`. -/
def keyGen (P : Params) (kc : KeyCoins P) : PubKey P × SecKey P :=
  let sR : Fin P.k → Rq := fun i => noise (kc.2.1 i)
  ((kc.1, matVec kc.1 sR + (fun i => noise (kc.2.2 i))), sR)

/-- `Enc`: `u = Aᵀ r + e_1`, `v = tᵀ r + e_2 + μ`, then compression. -/
def enc (P : Params) (pk : PubKey P) (m : Msg) (ec : EncCoins P) : Ctxt P :=
  let rR : Fin P.k → Rq := fun i => noise (ec.1 i)
  let u : Fin P.k → Rq := matTVec pk.1 rR + (fun i => noise (ec.2.1 i))
  let v : Rq := innerR pk.2 rR + noise ec.2.2 + encodeMsg m
  (fun i => compressPoly P.du (u i), compressPoly P.dv v)

/-- `Dec`: `Compress_1(v' - sᵀ u')`. -/
def dec (P : Params) (sk : SecKey P) (c : Ctxt P) : Msg :=
  let u' : Fin P.k → Rq := fun i => decompressPoly P.du (c.1 i)
  let v' : Rq := decompressPoly P.dv c.2
  let w : Rq := v' - innerR sk u'
  fun i => compress 1 (w i).val == 1

/-- Decryption of `m` fails, for given key and encryption coins. -/
def fails (P : Params) (m : Msg) (kc : KeyCoins P) (ec : EncCoins P) : Bool :=
  dec P (keyGen P kc).2 (enc P (keyGen P kc).1 m ec) != m

/-! ### Correctness notions (Section 2.2) -/

/-- The failure probability of a message, over the coins of `KeyGen` and `Enc`. -/
def failProb (P : Params) (m : Msg) : ℚ :=
  prob (KeyCoins P × EncCoins P) fun ω => fails P m ω.1 ω.2 = true

/-- `E_{key} [max_m Pr_{Enc}[Dec ≠ m]]`: K-PKE is `δ`-correct iff this is at most `δ` [HHK17]. -/
def deltaCorr (P : Params) : ℚ :=
  (∑ kc : KeyCoins P,
      univ.sup' univ_nonempty fun m : Msg => prob (EncCoins P) fun ec => fails P m kc ec = true)
    / (Fintype.card (KeyCoins P) : ℚ)

end KyberCorrectness
