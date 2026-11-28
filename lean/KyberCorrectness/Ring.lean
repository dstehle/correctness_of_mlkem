/-
  The rings R_q and R'_q, slots, zero slots, ideals I_S, the involution w ↦ w*, weights and
  norms (paper, Section 2.1). `Z_q`, `R_q` and the negacyclic product are defined in
  `Spec/Scheme.lean`.

  Design choice: elements are explicit coefficient vectors (`Fin 256 → ZMod 3329`), with the
  negacyclic product written out, as in FIPS 203. This keeps every definition concrete; the
  ring-theoretic facts we need (slot values are multiplicative, CRT) are stated as lemmas.

-/
import Mathlib
import KyberCorrectness.Basic
import KyberCorrectness.Spec.Scheme

namespace KyberCorrectness

open Finset

/-- `R'_q = Z_q[Y]/(Y^128 + 1)`, as coefficient vectors. -/
abbrev Rq' := Fin 128 → Zq

/-! ### Slots -/

/-- `ζ_j = 17^(2j+1)`, for a slot `j < 128`. -/
def zeta (j : Fin 128) : Zq := (17 : Zq) ^ (2 * (j : ℕ) + 1)

/-- Even part `x^ev ∈ R'_q` of `x ∈ R_q`. -/
def evenPart (x : Rq) : Rq' := fun t => x ⟨2 * (t : ℕ), by have := t.isLt; omega⟩

/-- Odd part `x^od ∈ R'_q` of `x ∈ R_q`. -/
def oddPart (x : Rq) : Rq' := fun t => x ⟨2 * (t : ℕ) + 1, by have := t.isLt; omega⟩

/-- Evaluation of `y ∈ R'_q` at `z`. -/
def evalY (y : Rq') (z : Zq) : Zq := ∑ t : Fin 128, y t * z ^ (t : ℕ)

/-- Value of `y ∈ R'_q` at slot `j`. -/
def slotVal' (y : Rq') (j : Fin 128) : Zq := evalY y (zeta j)

/-- Value of `x ∈ R_q` at slot `j`: the class of `x` modulo `X² - ζ_j`, written `a + b X`
and represented by the pair `(a, b) = (x^ev(ζ_j), x^od(ζ_j))`. -/
def slotVal (x : Rq) (j : Fin 128) : Zq × Zq :=
  (slotVal' (evenPart x) j, slotVal' (oddPart x) j)

/-- Product in the field `Z_q[X]/(X² - ζ_j)`, on pairs `(a, b) ↔ a + b X`. -/
def slotMul (j : Fin 128) (u v : Zq × Zq) : Zq × Zq :=
  (u.1 * v.1 + zeta j * u.2 * v.2, u.1 * v.2 + u.2 * v.1)

/-- The set `Z(r)` of zero slots of a vector `r ∈ R_q^k`. -/
def zeroSlots {k : ℕ} (r : Fin k → Rq) : Finset (Fin 128) :=
  univ.filter fun j => ∀ l, slotVal (r l) j = 0

/-! ### Ideals supported on a set of slots -/

/-- `I_S`: the elements of `R_q` that vanish at every slot outside `S`. -/
def idealS (S : Finset (Fin 128)) : Set Rq := {x | ∀ j ∉ S, slotVal x j = 0}

/-- `I'_S`: the elements of `R'_q` that vanish at every slot outside `S`. -/
def idealS' (S : Finset (Fin 128)) : Set Rq' := {y | ∀ j ∉ S, slotVal' y j = 0}

/-- `ψ_j = (n/2)⁻¹ Σ_t ζ_j^(-t) Y^t`: value `1` at slot `j`, `0` at the other slots. -/
def psi (j : Fin 128) : Rq' := fun t => (128 : Zq)⁻¹ * (zeta j)⁻¹ ^ (t : ℕ)

/-! ### The involution `w ↦ w* = w(X⁻¹)`, weights, inner products and norms -/

/-- `w* = w(X⁻¹)`: coefficients `(w_0, -w_{m-1}, …, -w_1)`. -/
def invol {m : ℕ} (w : Fin m → Zq) : Fin m → Zq := fun i =>
  if h : (i : ℕ) = 0 then w i else -w ⟨m - i, by have := i.isLt; omega⟩

/-- Hamming weight: number of nonzero coefficients. -/
def weight {m : ℕ} (x : Fin m → Zq) : ℕ := (univ.filter fun i => x i ≠ 0).card

/-- Standard inner product of coefficient vectors. -/
def dot {m : ℕ} (w x : Fin m → Zq) : Zq := ∑ i, w i * x i

/-- Centred representative in `[-(q-1)/2, (q-1)/2]`, as an integer. -/
def cenZ (a : Zq) : ℤ := cen (a.val : ℤ)

/-- Squared Euclidean norm of the centred coefficient vector. -/
def normSq {m : ℕ} (x : Fin m → Zq) : ℤ := ∑ i, cenZ (x i) ^ 2

/-! ### Algebra of the negacyclic product -/

theorem negaMul_zero_left {m : ℕ} (b : Fin m → Zq) : negaMul 0 b = 0 := by
  funext i; simp [negaMul]

theorem negaMul_zero_right {m : ℕ} (a : Fin m → Zq) : negaMul a 0 = 0 := by
  funext i; simp [negaMul]

theorem negaMul_add_left {m : ℕ} (a a' b : Fin m → Zq) :
    negaMul (a + a') b = negaMul a b + negaMul a' b := by
  funext i
  simp only [negaMul, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

theorem negaMul_add_right {m : ℕ} (a b b' : Fin m → Zq) :
    negaMul a (b + b') = negaMul a b + negaMul a b' := by
  funext i
  simp only [negaMul, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

theorem negaMul_comm {m : ℕ} (a b : Fin m → Zq) : negaMul a b = negaMul b a := by
  funext i
  unfold negaMul
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.add_comm (j : ℕ) l, mul_comm (a j) (b l)]

/-- The coefficient of `X^i` in `X^j · X^l` modulo `X^m + 1`. -/
def coefNM {m : ℕ} (j l i : Fin m) : Zq :=
  if (j : ℕ) + l = i then 1 else if (j : ℕ) + l = i + m then -1 else 0

theorem negaMul_eq {m : ℕ} (a b : Fin m → Zq) (i : Fin m) :
    negaMul a b i = ∑ j, ∑ l, coefNM j l i * (a j * b l) := by
  unfold negaMul coefNM
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

/-- `X^j · X^l = ± X^((j + l) mod m)`. -/
theorem sum_coefNM_mul {m : ℕ} (j l : Fin m) (g : Fin m → Zq) :
    ∑ t, coefNM j l t * g t
      = if h : (j : ℕ) + l < m then g ⟨j + l, h⟩
        else -g ⟨j + l - m, by have := j.isLt; have := l.isLt; omega⟩ := by
  have hj := j.isLt
  have hl := l.isLt
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨j + l, h⟩]
    · simp [coefNM]
    · intro t ht
      have ht' : (t : ℕ) ≠ j + l := fun e => ht (Fin.ext e)
      rw [coefNM, ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]
  · rw [Fintype.sum_eq_single ⟨j + l - m, by omega⟩]
    · rw [coefNM, ite_eq_right (by show ¬ ((j : ℕ) + l = j + l - m); omega),
        ite_eq_left (by show (j : ℕ) + l = j + l - m + m; omega)]
      ring
    · intro t ht
      have ht' : (t : ℕ) ≠ j + l - m := fun e => ht (Fin.ext e)
      have := t.isLt
      rw [coefNM, ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]

/-- `(X^j X^l) X^l2 = X^j (X^l X^l2)`, coefficientwise. -/
theorem coefNM_cocycle {m : ℕ} (j l l2 i : Fin m) :
    ∑ t, coefNM j l t * coefNM t l2 i = ∑ t, coefNM l l2 t * coefNM j t i := by
  simp only [sum_coefNM_mul]
  have := j.isLt
  have := l.isLt
  have := l2.isLt
  have := i.isLt
  simp only [coefNM]
  split_ifs <;> first | (exfalso; omega) | simp

theorem negaMul_assoc_left {m : ℕ} (a b c : Fin m → Zq) (i : Fin m) :
    negaMul (negaMul a b) c i
      = ∑ j, ∑ l, ∑ l2, ∑ t, coefNM j l t * coefNM t l2 i * (a j * (b l * c l2)) := by
  simp only [negaMul_eq, Finset.mul_sum, Finset.sum_mul]
  calc _ = ∑ t, ∑ j, ∑ l, ∑ l2, coefNM t l2 i * (coefNM j l t * (a j * b l) * c l2) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j, ∑ t, ∑ l, ∑ l2, coefNM t l2 i * (coefNM j l t * (a j * b l) * c l2) :=
          Finset.sum_comm
    _ = ∑ j, ∑ l, ∑ t, ∑ l2, coefNM t l2 i * (coefNM j l t * (a j * b l) * c l2) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j, ∑ l, ∑ l2, ∑ t, coefNM t l2 i * (coefNM j l t * (a j * b l) * c l2) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = _ := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
            Finset.sum_congr rfl fun l2 _ => Finset.sum_congr rfl fun t _ => ?_
          ring

theorem negaMul_assoc_right {m : ℕ} (a b c : Fin m → Zq) (i : Fin m) :
    negaMul a (negaMul b c) i
      = ∑ j, ∑ l, ∑ l2, ∑ t, coefNM l l2 t * coefNM j t i * (a j * (b l * c l2)) := by
  simp only [negaMul_eq, Finset.mul_sum]
  calc _ = ∑ j, ∑ l, ∑ t, ∑ l2, coefNM j t i * (a j * (coefNM l l2 t * (b l * c l2))) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j, ∑ l, ∑ l2, ∑ t, coefNM j t i * (a j * (coefNM l l2 t * (b l * c l2))) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = _ := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
            Finset.sum_congr rfl fun l2 _ => Finset.sum_congr rfl fun t _ => ?_
          ring

/-- Associativity of the negacyclic product. -/
theorem negaMul_assoc {m : ℕ} (a b c : Fin m → Zq) :
    negaMul (negaMul a b) c = negaMul a (negaMul b c) := by
  funext i
  rw [negaMul_assoc_left, negaMul_assoc_right]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun l2 _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, coefNM_cocycle]

/-- `a ↦ a · b` as an additive map. -/
def negaMulLeft {m : ℕ} (b : Fin m → Zq) : (Fin m → Zq) →+ (Fin m → Zq) where
  toFun a := negaMul a b
  map_zero' := negaMul_zero_left b
  map_add' a a' := negaMul_add_left a a' b

/-- `b ↦ a · b` as an additive map. -/
def negaMulRight {m : ℕ} (a : Fin m → Zq) : (Fin m → Zq) →+ (Fin m → Zq) where
  toFun b := negaMul a b
  map_zero' := negaMul_zero_right a
  map_add' b b' := negaMul_add_right a b b'

theorem negaMul_sum_left {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin m → Zq)
    (b : Fin m → Zq) : negaMul (∑ i ∈ s, f i) b = ∑ i ∈ s, negaMul (f i) b :=
  map_sum (negaMulLeft b) f s

theorem negaMul_sum_right {m : ℕ} {ι : Type*} (s : Finset ι) (a : Fin m → Zq)
    (f : ι → Fin m → Zq) : negaMul a (∑ i ∈ s, f i) = ∑ i ∈ s, negaMul a (f i) :=
  map_sum (negaMulRight a) f s

/-! ### Algebraic facts (Section 2.1) -/

/-- `ζ = 17` has order `256` in `Z_q^*`. -/
theorem zeta_order : orderOf (17 : Zq) = 256 := by
  have h1 : ¬ (17 : Zq) ^ 2 ^ 7 = 1 := by decide +kernel
  have h2 : (17 : Zq) ^ 2 ^ (7 + 1) = 1 := by decide +kernel
  have := orderOf_eq_prime_pow h1 h2
  simpa using this

/-- `ζ_j^((q-1)/2) = -1`. -/
theorem zeta_pow_half (j : Fin 128) : zeta j ^ (3329 / 2) = -1 := by
  have h17 : (17 : Zq) ^ 1664 = -1 := by decide +kernel
  unfold zeta
  rw [← pow_mul, show (2 * (j : ℕ) + 1) * (3329 / 2) = 1664 * (2 * (j : ℕ) + 1) by omega,
    pow_mul, h17, (odd_two_mul_add_one (j : ℕ)).neg_one_pow]

theorem zeta_ne_zero (j : Fin 128) : zeta j ≠ 0 := by
  intro h0
  have h := zeta_pow_half j
  rw [h0, zero_pow (by norm_num)] at h
  exact absurd h (by decide)

/-- `ζ_j` is not a square (Euler's criterion), so `X² - ζ_j` is irreducible and
`Z_q[X]/(X² - ζ_j)` is a field. -/
theorem zeta_not_square (j : Fin 128) : ¬ IsSquare (zeta j) := by
  rw [ZMod.euler_criterion (p := 3329) (zeta_ne_zero j), zeta_pow_half]
  decide

/-! ### Slot values are multiplicative

The value of `x` at slot `j` is `x(α) = Σ_i x_i α^i` in `Z_q[X]/(X² - ζ_j)`, with `α = X`. We
represent `α^i` as the pair `(ζ_j^(i/2), 0)` or `(0, ζ_j^(i/2))`, according to the parity of `i`. -/

/-- `α^i` in `Z_q[X]/(X² - ζ_j)`, as a pair. -/
def alphaPow (j : Fin 128) (i : ℕ) : Zq × Zq :=
  if i % 2 = 0 then (zeta j ^ (i / 2), 0) else (0, zeta j ^ (i / 2))

theorem alphaPow_even (j : Fin 128) (t : ℕ) : alphaPow j (2 * t) = (zeta j ^ t, 0) := by
  have h1 : 2 * t % 2 = 0 := by omega
  have h2 : 2 * t / 2 = t := by omega
  simp [alphaPow, h1, h2]

theorem alphaPow_odd (j : Fin 128) (t : ℕ) : alphaPow j (2 * t + 1) = (0, zeta j ^ t) := by
  have h1 : (2 * t + 1) % 2 = 1 := by omega
  have h2 : (2 * t + 1) / 2 = t := by omega
  simp [alphaPow, h1, h2]

/-- `ζ_j^128 = -1`, i.e. `α^256 = -1`. -/
theorem zeta_pow_128 (j : Fin 128) : zeta j ^ 128 = -1 := by
  have h17 : (17 : Zq) ^ 128 = -1 := by decide +kernel
  unfold zeta
  rw [← pow_mul, show (2 * (j : ℕ) + 1) * 128 = 128 * (2 * (j : ℕ) + 1) by ring, pow_mul, h17,
    (odd_two_mul_add_one (j : ℕ)).neg_one_pow]

/-- `α^a · α^b = α^(a+b)`. -/
theorem alphaPow_mul (j : Fin 128) (a b : ℕ) :
    slotMul j (alphaPow j a) (alphaPow j b) = alphaPow j (a + b) := by
  obtain ⟨s, rfl | rfl⟩ := Nat.even_or_odd' a <;> obtain ⟨u, rfl | rfl⟩ := Nat.even_or_odd' b
  · rw [alphaPow_even, alphaPow_even, show 2 * s + 2 * u = 2 * (s + u) by ring, alphaPow_even]
    ext <;> simp [slotMul, pow_add]
  · rw [alphaPow_even, alphaPow_odd, show 2 * s + (2 * u + 1) = 2 * (s + u) + 1 by ring,
      alphaPow_odd]
    ext <;> simp [slotMul, pow_add]
  · rw [alphaPow_odd, alphaPow_even, show 2 * s + 1 + 2 * u = 2 * (s + u) + 1 by ring,
      alphaPow_odd]
    ext <;> simp [slotMul, pow_add]
  · rw [alphaPow_odd, alphaPow_odd, show 2 * s + 1 + (2 * u + 1) = 2 * (s + u + 1) by ring,
      alphaPow_even]
    ext <;> simp [slotMul, pow_add]
    ring

/-- `α^(n+256) = -α^n`. -/
theorem alphaPow_add_256 (j : Fin 128) (n : ℕ) : alphaPow j (n + 256) = -alphaPow j n := by
  obtain ⟨s, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [show 2 * s + 256 = 2 * (s + 128) by ring, alphaPow_even, alphaPow_even, pow_add,
      zeta_pow_128]
    ext <;> simp
  · rw [show 2 * s + 1 + 256 = 2 * (s + 128) + 1 by ring, alphaPow_odd, alphaPow_odd, pow_add,
      zeta_pow_128]
    ext <;> simp

/-! The product of `Z_q[X]/(X² - ζ_j)` is bilinear. -/

theorem slotMul_zero_left (j : Fin 128) (v : Zq × Zq) : slotMul j 0 v = 0 := by
  ext <;> simp [slotMul]

theorem slotMul_zero_right (j : Fin 128) (u : Zq × Zq) : slotMul j u 0 = 0 := by
  ext <;> simp [slotMul]

theorem slotMul_add_left (j : Fin 128) (u u' v : Zq × Zq) :
    slotMul j (u + u') v = slotMul j u v + slotMul j u' v := by
  ext <;> simp [slotMul] <;> ring

theorem slotMul_add_right (j : Fin 128) (u v v' : Zq × Zq) :
    slotMul j u (v + v') = slotMul j u v + slotMul j u v' := by
  ext <;> simp [slotMul] <;> ring

theorem slotMul_smul_left (j : Fin 128) (c : Zq) (u v : Zq × Zq) :
    slotMul j (c • u) v = c • slotMul j u v := by
  ext <;> simp [slotMul] <;> ring

theorem slotMul_smul_right (j : Fin 128) (c : Zq) (u v : Zq × Zq) :
    slotMul j u (c • v) = c • slotMul j u v := by
  ext <;> simp [slotMul] <;> ring

def slotMulLeftHom (j : Fin 128) (v : Zq × Zq) : (Zq × Zq) →+ (Zq × Zq) where
  toFun u := slotMul j u v
  map_zero' := slotMul_zero_left j v
  map_add' u u' := slotMul_add_left j u u' v

def slotMulRightHom (j : Fin 128) (u : Zq × Zq) : (Zq × Zq) →+ (Zq × Zq) where
  toFun v := slotMul j u v
  map_zero' := slotMul_zero_right j u
  map_add' v v' := slotMul_add_right j u v v'

theorem slotMul_sum_left {ι : Type*} (j : Fin 128) (s : Finset ι) (f : ι → Zq × Zq)
    (v : Zq × Zq) : slotMul j (∑ i ∈ s, f i) v = ∑ i ∈ s, slotMul j (f i) v :=
  map_sum (slotMulLeftHom j v) f s

theorem slotMul_sum_right {ι : Type*} (j : Fin 128) (s : Finset ι) (u : Zq × Zq)
    (f : ι → Zq × Zq) : slotMul j u (∑ i ∈ s, f i) = ∑ i ∈ s, slotMul j u (f i) :=
  map_sum (slotMulRightHom j u) f s

/-! Splitting a sum over `Fin 256` into even and odd indices. -/

def evenOddEquiv : Fin 128 × Fin 2 ≃ Fin 256 where
  toFun p := ⟨2 * p.1 + p.2, by have := p.1.isLt; have := p.2.isLt; omega⟩
  invFun i := (⟨i / 2, by have := i.isLt; omega⟩, ⟨i % 2, by omega⟩)
  left_inv p := by
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    apply Prod.ext <;> apply Fin.ext <;> simp <;> omega
  right_inv i := by
    have := i.isLt
    apply Fin.ext
    simp
    omega

theorem sum_fin256 {M : Type*} [AddCommMonoid M] (f : Fin 256 → M) :
    ∑ i, f i = ∑ t : Fin 128, (f ⟨2 * t, by have := t.isLt; omega⟩
      + f ⟨2 * t + 1, by have := t.isLt; omega⟩) := by
  rw [← evenOddEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fin.sum_univ_two]
  rfl

/-- `x^(j) = Σ_i x_i α^i`. -/
theorem slotVal_eq_sum (x : Rq) (j : Fin 128) :
    slotVal x j = ∑ i : Fin 256, x i • alphaPow j i := by
  rw [sum_fin256]
  ext
  · simp [slotVal, slotVal', evalY, evenPart, Prod.fst_sum, alphaPow_even, alphaPow_odd]
  · simp [slotVal, slotVal', evalY, oddPart, Prod.snd_sum, alphaPow_even, alphaPow_odd]

/-- `X^j · X^l = ± X^((j + l) mod m)`, with values in any `Z_q`-module. -/
theorem sum_coefNM_smul {m : ℕ} {M : Type*} [AddCommGroup M] [Module Zq M] (j l : Fin m)
    (g : Fin m → M) :
    ∑ t, coefNM j l t • g t
      = if h : (j : ℕ) + l < m then g ⟨j + l, h⟩
        else -g ⟨j + l - m, by have := j.isLt; have := l.isLt; omega⟩ := by
  have hj := j.isLt
  have hl := l.isLt
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨j + l, h⟩]
    · simp [coefNM]
    · intro t ht
      have ht' : (t : ℕ) ≠ j + l := fun e => ht (Fin.ext e)
      rw [coefNM, ite_eq_right (by omega), ite_eq_right (by omega), zero_smul]
  · rw [Fintype.sum_eq_single ⟨j + l - m, by omega⟩]
    · rw [coefNM, ite_eq_right (by show ¬ ((j : ℕ) + l = j + l - m); omega),
        ite_eq_left (by show (j : ℕ) + l = j + l - m + m; omega), neg_one_smul]
    · intro t ht
      have ht' : (t : ℕ) ≠ j + l - m := fun e => ht (Fin.ext e)
      have := t.isLt
      rw [coefNM, ite_eq_right (by omega), ite_eq_right (by omega), zero_smul]

/-- `Σ_i [X^i](X^j' X^l) α^i = α^(j' + l)`: here `α^256 = -1` is used. -/
theorem sum_coefNM_alphaPow (j : Fin 128) (j' l : Fin 256) :
    ∑ i : Fin 256, coefNM j' l i • alphaPow j i = alphaPow j ((j' : ℕ) + l) := by
  simp only [sum_coefNM_smul]
  have hj := j'.isLt
  have hl := l.isLt
  split_ifs with h
  · rfl
  · show -alphaPow j ((j' : ℕ) + l - 256) = alphaPow j ((j' : ℕ) + l)
    conv_rhs => rw [show (j' : ℕ) + l = (j' + l - 256) + 256 by omega]
    rw [alphaPow_add_256]

/-- Slot values are multiplicative: this is `X^256 + 1 = ∏_j (X² - ζ_j)`. -/
theorem slotVal_mul (a b : Rq) (j : Fin 128) :
    slotVal (negaMul a b) j = slotMul j (slotVal a j) (slotVal b j) := by
  have hL : slotVal (negaMul a b) j
      = ∑ j', ∑ l, (a j' * b l) • alphaPow j ((j' : ℕ) + l) := by
    rw [slotVal_eq_sum]
    simp only [negaMul_eq, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [mul_comm (coefNM j' l _) (a j' * b l), mul_smul, ← Finset.smul_sum,
      sum_coefNM_alphaPow]
  have hR : slotMul j (slotVal a j) (slotVal b j)
      = ∑ j', ∑ l, (a j' * b l) • alphaPow j ((j' : ℕ) + l) := by
    rw [slotVal_eq_sum, slotVal_eq_sum, slotMul_sum_left]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [slotMul_smul_left, slotMul_sum_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [slotMul_smul_right, alphaPow_mul, smul_smul]
  rw [hL, hR]

/-- Slot values are additive. -/
theorem slotVal_add (a b : Rq) (j : Fin 128) :
    slotVal (a + b) j = slotVal a j + slotVal b j := by
  simp only [slotVal, slotVal', evalY, evenPart, oddPart, Pi.add_apply, add_mul,
    Finset.sum_add_distrib, Prod.mk_add_mk]

/-! ### The CRT -/

/-- The `ζ_j` are distinct, as `17` has order `256`. -/
theorem zeta_injective : Function.Injective zeta := by
  have key : ∀ a b : ℕ, a < b → b < 256 → (17 : Zq) ^ a ≠ (17 : Zq) ^ b := by
    intro a b hab hb h
    have h17 : (17 : Zq) ^ a ≠ 0 := pow_ne_zero _ (by decide)
    have h1 : (17 : Zq) ^ (b - a) = 1 := by
      have : (17 : Zq) ^ a * (17 : Zq) ^ (b - a) = (17 : Zq) ^ a * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hab.le, mul_one, h]
      exact mul_left_cancel₀ h17 this
    have h2 := orderOf_dvd_of_pow_eq_one h1
    rw [zeta_order] at h2
    have := Nat.le_of_dvd (by omega) h2
    omega
  intro j j' h
  unfold zeta at h
  have := j.isLt
  have := j'.isLt
  by_contra hne
  have hne' : (j : ℕ) ≠ j' := fun e => hne (Fin.ext e)
  rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
  · exact key _ _ (by omega) (by omega) h
  · exact key _ _ (by omega) (by omega) h.symm

/-- `ψ_j` takes the value `1` at slot `j` and `0` at the other slots: a geometric sum of
`128`-th roots of unity. -/
theorem slotVal'_psi (j j' : Fin 128) : slotVal' (psi j) j' = if j = j' then 1 else 0 := by
  have h128 : (128 : Zq) ≠ 0 := by decide
  have hsum : slotVal' (psi j) j'
      = (128 : Zq)⁻¹ * ∑ i ∈ Finset.range 128, ((zeta j)⁻¹ * zeta j') ^ i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => ((zeta j)⁻¹ * zeta j') ^ i) 128]
    simp only [slotVal', evalY, psi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_pow]
    ring
  rw [hsum]
  split_ifs with h
  · subst h
    rw [inv_mul_cancel₀ (zeta_ne_zero j)]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Nat.cast_ofNat]
    exact inv_mul_cancel₀ h128
  · have hx1 : (zeta j)⁻¹ * zeta j' ≠ 1 := by
      rw [Ne, inv_mul_eq_one₀ (zeta_ne_zero j)]
      exact fun e => h (zeta_injective e)
    rw [geom_sum_eq hx1, mul_pow, inv_pow, zeta_pow_128, zeta_pow_128]
    simp

theorem slotVal'_zero (j : Fin 128) : slotVal' 0 j = 0 := by
  simp [slotVal', evalY]

theorem slotVal'_smul (c : Zq) (y : Rq') (j : Fin 128) :
    slotVal' (c • y) j = c * slotVal' y j := by
  simp only [slotVal', evalY, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

theorem slotVal'_sub (y z : Rq') (j : Fin 128) :
    slotVal' (y - z) j = slotVal' y j - slotVal' z j := by
  simp only [slotVal', evalY, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem slotVal'_sum (s : Finset (Fin 128)) (c : Fin 128 → Zq) (y : Fin 128 → Rq')
    (j' : Fin 128) : slotVal' (∑ j ∈ s, c j • y j) j' = ∑ j ∈ s, c j * slotVal' (y j) j' := by
  simp only [slotVal', evalY, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
  ring

theorem slotVal_zero (j : Fin 128) : slotVal 0 j = 0 := by
  simp [slotVal, slotVal', evalY, evenPart, oddPart]

/-- The element of `R_q` with even part `y` and odd part `z`. -/
def interleave (y z : Rq') : Rq := fun i =>
  if h : (i : ℕ) % 2 = 0 then y ⟨i / 2, by have := i.isLt; omega⟩
  else z ⟨i / 2, by have := i.isLt; omega⟩

theorem evenPart_interleave (y z : Rq') : evenPart (interleave y z) = y := by
  funext t
  have := t.isLt
  show interleave y z ⟨2 * (t : ℕ), by omega⟩ = y t
  unfold interleave
  rw [dite_eq_left (by show 2 * (t : ℕ) % 2 = 0; omega)]
  exact congrArg y (Fin.ext (by show 2 * (t : ℕ) / 2 = t; omega))

theorem oddPart_interleave (y z : Rq') : oddPart (interleave y z) = z := by
  funext t
  have := t.isLt
  show interleave y z ⟨2 * (t : ℕ) + 1, by omega⟩ = z t
  unfold interleave
  rw [dite_eq_right (by show ¬ ((2 * (t : ℕ) + 1) % 2 = 0); omega)]
  exact congrArg z (Fin.ext (by show (2 * (t : ℕ) + 1) / 2 = t; omega))

theorem slotVal_interleave (y z : Rq') (j : Fin 128) :
    slotVal (interleave y z) j = (slotVal' y j, slotVal' z j) := by
  unfold slotVal
  rw [evenPart_interleave, oddPart_interleave]

/-- The NTT is surjective: `ψ_j` and `X ψ_j(X²)` have values `(1, 0)` and `(0, 1)` at slot `j`,
and `0` at the other slots. -/
theorem ntt_surjective : Function.Surjective (fun (x : Rq) (j : Fin 128) => slotVal x j) := by
  intro f
  refine ⟨interleave (∑ j, (f j).1 • psi j) (∑ j, (f j).2 • psi j), ?_⟩
  funext j'
  simp [slotVal_interleave, slotVal'_sum, slotVal'_psi]

/-- CRT: the NTT `x ↦ (slotVal x j)_j` is a bijection `R_q → (Z_q × Z_q)^128`. -/
theorem ntt_bijective : Function.Bijective (fun (x : Rq) (j : Fin 128) => slotVal x j) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨ntt_surjective, ?_⟩
  norm_num [Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_fin]

/-- An element of `R'_q` that vanishes at every slot is zero. -/
theorem eq_zero_of_slotVal' (w : Rq') (h : ∀ j, slotVal' w j = 0) : w = 0 := by
  have h1 : interleave w 0 = 0 := by
    apply ntt_bijective.1
    funext j
    show slotVal (interleave w 0) j = slotVal 0 j
    simp [slotVal_interleave, h, slotVal'_zero, slotVal_zero]
  calc w = evenPart (interleave w 0) := (evenPart_interleave w 0).symm
    _ = evenPart 0 := by rw [h1]
    _ = 0 := rfl

/-- Equation (1): `x ∈ I_S` iff its even and odd parts belong to `I'_S`. -/
theorem mem_idealS_iff (S : Finset (Fin 128)) (x : Rq) :
    x ∈ idealS S ↔ evenPart x ∈ idealS' S ∧ oddPart x ∈ idealS' S := by
  simp only [idealS, idealS', Set.mem_ofPred_eq, slotVal, Prod.mk_eq_zero]
  constructor
  · intro h
    exact ⟨fun j hj => (h j hj).1, fun j hj => (h j hj).2⟩
  · intro h j hj
    exact ⟨h.1 j hj, h.2 j hj⟩

/-- No coefficient of `ψ_j` vanishes. -/
theorem psi_ne_zero (j : Fin 128) (t : Fin 128) : psi j t ≠ 0 :=
  mul_ne_zero (inv_ne_zero (by decide)) (pow_ne_zero _ (inv_ne_zero (zeta_ne_zero j)))

/-- `I'_{{j}} = {λ ψ_j}`. -/
theorem idealS'_singleton (j : Fin 128) (y : Rq') :
    y ∈ idealS' {j} ↔ ∃ c : Zq, y = c • psi j := by
  constructor
  · intro hy
    simp only [idealS', Set.mem_ofPred_eq] at hy
    refine ⟨slotVal' y j, ?_⟩
    rw [← sub_eq_zero]
    apply eq_zero_of_slotVal'
    intro j'
    rw [slotVal'_sub, slotVal'_smul, slotVal'_psi]
    by_cases hj : j = j'
    · subst hj
      simp
    · rw [ite_eq_right hj, hy j' (fun h => hj (Finset.mem_singleton.1 h).symm)]
      simp
  · rintro ⟨c, rfl⟩
    simp only [idealS', Set.mem_ofPred_eq]
    intro j' hj'
    rw [slotVal'_smul, slotVal'_psi,
      ite_eq_right (fun h => hj' (Finset.mem_singleton.2 h.symm)), mul_zero]

/-! ### The involution `w ↦ w*` -/

/-- The index map `i ↦ -i mod m`. -/
def negFin {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(m - i) % m, Nat.mod_lt _ (by have := i.isLt; omega)⟩

theorem negFin_val {m : ℕ} (i : Fin m) :
    (negFin i : ℕ) = if (i : ℕ) = 0 then 0 else m - i := by
  have := i.isLt
  simp only [negFin]
  split_ifs with h
  · rw [h, Nat.sub_zero, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem negFin_negFin {m : ℕ} (i : Fin m) : negFin (negFin i) = i := by
  have := i.isLt
  apply Fin.ext
  rw [negFin_val, negFin_val]
  split_ifs <;> omega

theorem negFin_eq_zero_iff {m : ℕ} (i : Fin m) : (negFin i : ℕ) = 0 ↔ (i : ℕ) = 0 := by
  have := i.isLt
  rw [negFin_val]
  split_ifs <;> omega

/-- `i ↦ -i mod m`, as a permutation. -/
def negFinEquiv {m : ℕ} : Fin m ≃ Fin m where
  toFun := negFin
  invFun := negFin
  left_inv := negFin_negFin
  right_inv := negFin_negFin

/-- `w*_i = ± w_{-i}`. -/
theorem invol_apply {m : ℕ} (w : Fin m → Zq) (i : Fin m) :
    invol w i = if (i : ℕ) = 0 then w (negFin i) else -w (negFin i) := by
  have := i.isLt
  unfold invol
  split_ifs with h
  · have e : negFin i = i := Fin.ext (by rw [negFin_val]; simp [h])
    rw [e]
  · have e : negFin i = ⟨m - i, by omega⟩ := Fin.ext (by rw [negFin_val]; simp [h])
    rw [e]

theorem invol_invol {m : ℕ} (w : Fin m → Zq) : invol (invol w) = w := by
  funext i
  rw [invol_apply, invol_apply, negFin_negFin]
  simp only [negFin_eq_zero_iff]
  split_ifs <;> simp

theorem invol_zero {m : ℕ} : invol (0 : Fin m → Zq) = 0 := by
  funext i
  simp [invol]

/-- `w` and `w*` have the same weight. -/
theorem weight_invol {m : ℕ} (w : Fin m → Zq) : weight (invol w) = weight w := by
  have hw : ∀ i, invol w i ≠ 0 ↔ w (negFin i) ≠ 0 := by
    intro i
    rw [invol_apply]
    split_ifs <;> simp
  unfold weight
  refine Finset.card_bij' (fun i _ => negFin i) (fun i _ => negFin i) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact (hw a).1 ha
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [hw, negFin_negFin]
    exact ha
  · intro a _
    exact negFin_negFin a
  · intro a _
    exact negFin_negFin a

/-- The centred representative is odd (`q` is odd), checked on the `q` residues. -/
theorem cenZ_neg : ∀ a : Zq, cenZ (-a) = -cenZ a := by decide +kernel

/-- `w` and `w*` have the same norm. -/
theorem normSq_invol {m : ℕ} (w : Fin m → Zq) : normSq (invol w) = normSq w := by
  unfold normSq
  have h : ∀ i, cenZ (invol w i) ^ 2 = cenZ (w (negFin i)) ^ 2 := by
    intro i
    rw [invol_apply]
    split_ifs
    · rfl
    · rw [cenZ_neg, neg_sq]
  simp only [h]
  exact negFinEquiv.sum_comp (fun i => cenZ (w i) ^ 2)

/-! ### Lemma 1 -/

/-- `Σ_j [X^z](X^j X^l) a_j = a*_l`, for `z = 0`. -/
theorem sum_coefNM_zero {m : ℕ} (z l : Fin m) (hz : (z : ℕ) = 0) (a : Fin m → Zq) :
    ∑ j, coefNM j l z * a j = invol a l := by
  have hl := l.isLt
  have hv : ((l : ℕ) = 0 ∧ (negFin l : ℕ) = 0) ∨ ((l : ℕ) ≠ 0 ∧ (negFin l : ℕ) = m - l) := by
    rw [negFin_val]
    by_cases h : (l : ℕ) = 0
    · left
      simp [h]
    · right
      simp [h]
  rw [Fintype.sum_eq_single (negFin l)]
  · rw [invol_apply, coefNM]
    split_ifs <;> first | (exfalso; omega) | simp
  · intro j hj
    have hj' : (j : ℕ) ≠ negFin l := fun e => hj (Fin.ext e)
    have := j.isLt
    rw [coefNM]
    split_ifs <;> first | (exfalso; omega) | simp

/-- `⟨w, x⟩` is the constant coefficient of `w* · x`. -/
theorem dot_eq_negaMul {m : ℕ} (z : Fin m) (hz : (z : ℕ) = 0) (w x : Fin m → Zq) :
    dot w x = negaMul (invol w) x z := by
  rw [negaMul_eq, Finset.sum_comm]
  unfold dot
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show (∑ j, coefNM j l z * (invol w j * x l)) = (∑ j, coefNM j l z * invol w j) * x l by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring,
    sum_coefNM_zero z l hz, invol_invol]

theorem dot_single {m : ℕ} (y : Fin m → Zq) (i : Fin m) : dot y (Pi.single i 1) = y i := by
  simp [dot, Pi.single_apply]

theorem slotMul_one_right (j : Fin 128) (u : Zq × Zq) : slotMul j u (1, 0) = u := by
  ext <;> simp [slotMul]

/-- `I_S` is an ideal. -/
theorem negaMul_mem_idealS (S : Finset (Fin 128)) (r x : Rq) (hx : x ∈ idealS S) :
    negaMul r x ∈ idealS S := by
  simp only [idealS, Set.mem_ofPred_eq] at hx ⊢
  intro j hj
  rw [slotVal_mul, hx j hj, slotMul_zero_right]

/-- Lemma 1 (vectors orthogonal to an ideal). -/
theorem orth (S : Finset (Fin 128)) (w : Rq) :
    (∀ x ∈ idealS Sᶜ, dot w x = 0) ↔ invol w ∈ idealS S := by
  have h0 : ((0 : Fin 256) : ℕ) = 0 := rfl
  constructor
  · intro h
    simp only [idealS, Set.mem_ofPred_eq]
    intro j hj
    -- an element `x` of `I_{S^c}` with value `(1, 0)` at slot `j` and `0` elsewhere
    obtain ⟨x, hx⟩ := ntt_surjective (fun j' => if j' = j then ((1 : Zq), (0 : Zq)) else 0)
    have hxv : ∀ j', slotVal x j' = if j' = j then ((1 : Zq), (0 : Zq)) else 0 :=
      fun j' => congrFun hx j'
    have hxS : x ∈ idealS Sᶜ := by
      simp only [idealS, Set.mem_ofPred_eq, Finset.mem_compl, not_not]
      intro j' hj'
      rw [hxv, ite_eq_right (fun (e : j' = j) => hj (e ▸ hj'))]
    -- `u = w* x` satisfies `(u r)_0 = ⟨w, r x⟩ = 0` for every `r`, hence `u = 0`
    have hu : ∀ r : Rq, negaMul (negaMul (invol w) x) r 0 = 0 := by
      intro r
      have := h (negaMul r x) (negaMul_mem_idealS _ r x hxS)
      rw [dot_eq_negaMul 0 h0] at this
      rw [negaMul_assoc, negaMul_comm x r]
      exact this
    have hu0 : negaMul (invol w) x = 0 := by
      have hinv : invol (negaMul (invol w) x) = 0 := by
        funext i
        rw [← dot_single (invol (negaMul (invol w) x)) i, dot_eq_negaMul 0 h0, invol_invol]
        exact hu (Pi.single i 1)
      calc negaMul (invol w) x = invol (invol (negaMul (invol w) x)) := (invol_invol _).symm
        _ = invol 0 := by rw [hinv]
        _ = 0 := invol_zero
    -- the value of `u` at slot `j` is that of `w*`
    have := congrArg (fun y => slotVal y j) hu0
    simpa [slotVal_mul, hxv, slotVal_zero, slotMul_one_right] using this
  · intro hv x hx
    simp only [idealS, Set.mem_ofPred_eq, Finset.mem_compl, not_not] at hv hx
    rw [dot_eq_negaMul 0 h0]
    have hz : negaMul (invol w) x = 0 := by
      apply ntt_bijective.1
      funext j
      show slotVal (negaMul (invol w) x) j = slotVal 0 j
      rw [slotVal_mul, slotVal_zero]
      by_cases hj : j ∈ S
      · rw [hx j hj, slotMul_zero_right]
      · rw [hv j hj, slotMul_zero_left]
    simp [hz]

/-! ### Lemma 1 for `R'_q` -/

/-- `Σ_i [Y^i](Y^j' Y^l) ζ_j^i = ζ_j^(j' + l)`: here `ζ_j^128 = -1` is used. -/
theorem sum_coefNM_zetaPow (j j' l : Fin 128) :
    ∑ i : Fin 128, coefNM j' l i * zeta j ^ (i : ℕ) = zeta j ^ ((j' : ℕ) + l) := by
  simp only [sum_coefNM_mul]
  have hj := j'.isLt
  have hl := l.isLt
  split_ifs with h
  · rfl
  · show -zeta j ^ ((j' : ℕ) + l - 128) = zeta j ^ ((j' : ℕ) + l)
    conv_rhs => rw [show (j' : ℕ) + l = (j' + l - 128) + 128 by omega, pow_add, zeta_pow_128]
    ring

/-- Values at the slots are multiplicative in `R'_q`: evaluation at a root of `Y^128 + 1`. -/
theorem slotVal'_negaMul (a b : Rq') (j : Fin 128) :
    slotVal' (negaMul a b) j = slotVal' a j * slotVal' b j := by
  have hL : slotVal' (negaMul a b) j
      = ∑ j', ∑ l, (a j' * b l) * zeta j ^ ((j' : ℕ) + l) := by
    simp only [slotVal', evalY, negaMul_eq, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← sum_coefNM_zetaPow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hL]
  simp only [slotVal', evalY, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun l _ => ?_
  rw [pow_add]
  ring

/-- `I'_S` is an ideal. -/
theorem negaMul_mem_idealS' (S : Finset (Fin 128)) (r x : Rq') (hx : x ∈ idealS' S) :
    negaMul r x ∈ idealS' S := by
  simp only [idealS', Set.mem_ofPred_eq] at hx ⊢
  intro j hj
  rw [slotVal'_negaMul, hx j hj, mul_zero]

/-- Lemma 1, for `R'_q`. -/
theorem orth' (S : Finset (Fin 128)) (w : Rq') :
    (∀ x ∈ idealS' Sᶜ, dot w x = 0) ↔ invol w ∈ idealS' S := by
  have h0 : ((0 : Fin 128) : ℕ) = 0 := rfl
  constructor
  · intro h
    simp only [idealS', Set.mem_ofPred_eq]
    intro j hj
    -- `ψ_j` belongs to `I'_{S^c}`
    have hxS : psi j ∈ idealS' Sᶜ := by
      simp only [idealS', Set.mem_ofPred_eq, Finset.mem_compl, not_not]
      intro j' hj'
      rw [slotVal'_psi, ite_eq_right (fun (e : j = j') => hj (e ▸ hj'))]
    -- `u = w* ψ_j` satisfies `(u r)_0 = 0` for every `r`, hence `u = 0`
    have hu : ∀ r : Rq', negaMul (negaMul (invol w) (psi j)) r 0 = 0 := by
      intro r
      have := h (negaMul r (psi j)) (negaMul_mem_idealS' _ r _ hxS)
      rw [dot_eq_negaMul 0 h0] at this
      rw [negaMul_assoc, negaMul_comm (psi j) r]
      exact this
    have hu0 : negaMul (invol w) (psi j) = 0 := by
      have hinv : invol (negaMul (invol w) (psi j)) = 0 := by
        funext i
        rw [← dot_single (invol (negaMul (invol w) (psi j))) i, dot_eq_negaMul 0 h0,
          invol_invol]
        exact hu (Pi.single i 1)
      calc negaMul (invol w) (psi j) = invol (invol (negaMul (invol w) (psi j))) :=
            (invol_invol _).symm
        _ = invol 0 := by rw [hinv]
        _ = 0 := invol_zero
    -- the value of `u` at slot `j` is that of `w*`
    have := congrArg (fun y => slotVal' y j) hu0
    simpa [slotVal'_negaMul, slotVal'_psi, slotVal'_zero] using this
  · intro hv x hx
    simp only [idealS', Set.mem_ofPred_eq, Finset.mem_compl, not_not] at hv hx
    rw [dot_eq_negaMul 0 h0]
    have hz : negaMul (invol w) x = 0 := by
      apply eq_zero_of_slotVal'
      intro j
      rw [slotVal'_negaMul]
      by_cases hj : j ∈ S
      · rw [hx j hj, mul_zero]
      · rw [hv j hj, zero_mul]
    simp [hz]

end KyberCorrectness
