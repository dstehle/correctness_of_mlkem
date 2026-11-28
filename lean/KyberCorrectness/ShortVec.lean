/-
  Short vectors in the ideals `I'_S` (paper, Section 2.1): every nonzero `y ∈ I'_S` has
  `‖y‖² ≥ q^(2 - 4|S|/n)`.

  Proof: let `f ∈ ℤ^128` be the centred lift of `y` and `M_f` the matrix of the multiplication by
  `f` in `ℤ[Y]/(Y^128 + 1)`.
  * `M_f` is injective, as `ℚ[Y]/(Y^128 + 1)` is a field (`Y^128 + 1` is the 256th cyclotomic
    polynomial).
  * `|det M_f|` is the index of the lattice `M_f ℤ^128`, which lies in the lattice of the vectors
    whose reduction modulo `q` belongs to `I'_S`, of index `q^(128 - dim I'_S)`. Hence
    `q^(128 - |S|)` divides `det M_f`.
  * `det(M_fᵀ M_f) ≤ (tr(M_fᵀ M_f)/128)^128 = ‖f‖^256` (arithmetic and geometric means of the
    eigenvalues).
-/
import Mathlib
import KyberCorrectness.Lemma6

namespace KyberCorrectness

namespace ShortVec

open Finset Polynomial

/-! ### The negacyclic product over any commutative ring -/

/-- The negacyclic product in `R[Y]/(Y^m + 1)`, on coefficient vectors. -/
def nmul {R : Type*} [CommRing R] {m : ℕ} (a b : Fin m → R) : Fin m → R := fun i =>
  ∑ j : Fin m, ∑ l : Fin m,
    if (j : ℕ) + l = i then a j * b l
    else if (j : ℕ) + l = i + m then -(a j * b l) else 0

theorem nmul_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ}
    (a b : Fin m → R) : (fun i => φ (nmul a b i)) = nmul (fun i => φ (a i)) (fun i => φ (b i)) := by
  funext i
  simp only [nmul, map_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> simp

/-- One product of monomials: `Σ_i [X^i](X^j X^l) X^i = X^(j+l)` when `X^m = -1`. -/
theorem sum_monomial {A : Type*} [CommRing A] {m : ℕ} (x : A) (hx : x ^ m = -1) (j l : Fin m)
    (c : A) :
    ∑ i : Fin m, (if (j : ℕ) + l = i then c else if (j : ℕ) + l = i + m then -c else 0) * x ^ (i : ℕ)
      = c * x ^ ((j : ℕ) + l) := by
  have hj := j.isLt
  have hl := l.isLt
  by_cases h : (j : ℕ) + l < m
  · rw [Finset.sum_eq_single ⟨(j : ℕ) + l, h⟩]
    · simp
    · intro i _ hi
      have : (j : ℕ) + l ≠ i := fun e => hi (Fin.ext e.symm)
      have : (j : ℕ) + l ≠ i + m := by have := i.isLt; omega
      simp [*]
    · simp
  · have h2 : (j : ℕ) + l - m < m := by omega
    rw [Finset.sum_eq_single ⟨(j : ℕ) + l - m, h2⟩]
    · have e1 : ¬ ((j : ℕ) + l = (j : ℕ) + l - m) := by omega
      have e2 : (j : ℕ) + l = (j : ℕ) + l - m + m := by omega
      have hxp : x ^ ((j : ℕ) + l) = -x ^ ((j : ℕ) + l - m) := by
        calc x ^ ((j : ℕ) + l) = x ^ (((j : ℕ) + l - m) + m) := by rw [← e2]
          _ = -x ^ ((j : ℕ) + l - m) := by rw [pow_add, hx]; ring
      rw [ite_eq_right e1, ite_eq_left e2, hxp]
      ring
    · intro i _ hi
      have : (j : ℕ) + l ≠ i := by have := i.isLt; omega
      have : (j : ℕ) + l ≠ i + m := fun e => hi (Fin.ext (by simp; omega))
      simp [*]
    · simp

/-- Evaluation of the negacyclic product at a root of `X^m + 1`. -/
theorem eval_nmul {A : Type*} [CommRing A] {m : ℕ} (x : A) (hx : x ^ m = -1) (a b : Fin m → A) :
    ∑ i : Fin m, nmul a b i * x ^ (i : ℕ)
      = (∑ j : Fin m, a j * x ^ (j : ℕ)) * ∑ l : Fin m, b l * x ^ (l : ℕ) := by
  rw [Finset.sum_mul_sum]
  simp only [nmul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have := sum_monomial x hx j l (a j * b l)
  rw [show (∑ i : Fin m, (if (j : ℕ) + l = i then a j * b l
      else if (j : ℕ) + l = i + m then -(a j * b l) else 0) * x ^ (i : ℕ))
      = (a j * b l) * x ^ ((j : ℕ) + l) from this, pow_add]
  ring

/-! ### `Y^128 + 1` is irreducible over `ℚ` -/

theorem cyclotomic_256 : cyclotomic 256 ℚ = X ^ 128 + 1 := by
  have h := Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ℚ) (p := 2) (n := 7) Nat.prime_two
  rw [show (2 : ℕ) ^ (7 + 1) = 256 by norm_num, Finset.sum_range_succ, Finset.sum_range_one] at h
  rw [h]
  ring

theorem irreducible_X128 : Irreducible (X ^ 128 + 1 : ℚ[X]) := by
  rw [← cyclotomic_256]
  exact Polynomial.cyclotomic.irreducible_rat (by norm_num)

instance : Fact (Irreducible (X ^ 128 + 1 : ℚ[X])) := ⟨irreducible_X128⟩

/-- The field `ℚ[Y]/(Y^128 + 1)`. -/
abbrev K := AdjoinRoot (X ^ 128 + 1 : ℚ[X])

/-- A coefficient vector as an element of `K`. -/
noncomputable def toK (v : Fin 128 → ℚ) : K :=
  ∑ t : Fin 128, AdjoinRoot.of _ (v t) * AdjoinRoot.root _ ^ (t : ℕ)

theorem root_pow_128 : (AdjoinRoot.root (X ^ 128 + 1 : ℚ[X])) ^ 128 = -1 := by
  have h := AdjoinRoot.eval₂_root (X ^ 128 + 1 : ℚ[X])
  simp only [eval₂_add, eval₂_X_pow, eval₂_one] at h
  linear_combination h

theorem toK_nmul (a b : Fin 128 → ℚ) : toK (nmul a b) = toK a * toK b := by
  unfold toK
  have h := congrFun (nmul_map (AdjoinRoot.of (X ^ 128 + 1 : ℚ[X])) a b)
  simp only [h]
  exact eval_nmul _ root_pow_128 _ _

theorem toK_injective : Function.Injective toK := by
  intro v w hvw
  have h : toK (v - w) = 0 := by
    unfold toK at hvw ⊢
    simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, hvw, sub_self]
  let p : ℚ[X] := ∑ t : Fin 128, C ((v - w) t) * X ^ (t : ℕ)
  have hp : AdjoinRoot.mk (X ^ 128 + 1 : ℚ[X]) p = 0 := by
    rw [← h]
    simp [p, toK, AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_sum]
  rw [AdjoinRoot.mk_eq_zero] at hp
  have hdeg : p.degree < (X ^ 128 + 1 : ℚ[X]).degree := by
    have h128 : (X ^ 128 + 1 : ℚ[X]).degree = 128 := by compute_degree!
    rw [h128]
    exact Polynomial.degree_sum_fin_lt _
  have hp0 : p = 0 := Polynomial.eq_zero_of_dvd_of_degree_lt hp hdeg
  funext t
  have := congrArg (fun r : ℚ[X] => r.coeff t) hp0
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero]
    at this
  rw [Finset.sum_eq_single t (fun b _ hb => by
    rw [ite_eq_right (fun e => hb (Fin.ext e.symm))]) (by simp)] at this
  simpa [sub_eq_zero] using this

/-- Multiplication by a nonzero `f` is injective in `ℚ[Y]/(Y^128 + 1)`. -/
theorem nmul_injective (f : Fin 128 → ℚ) (hf : f ≠ 0) (v : Fin 128 → ℚ) (h : nmul f v = 0) :
    v = 0 := by
  have h1 : toK f * toK v = 0 := by
    rw [← toK_nmul, h]
    unfold toK
    simp
  have hfK : toK f ≠ 0 := fun e => hf (toK_injective (by rw [e]; unfold toK; simp))
  have hvK : toK v = 0 := (mul_eq_zero.1 h1).resolve_left hfK
  exact toK_injective (by rw [hvK]; unfold toK; simp)

/-! ### The matrix of the multiplication by `f` -/

/-- Column `l` of `M_f` holds the coefficients of `Y^l f`. -/
def negMat (f : Fin 128 → ℤ) : Matrix (Fin 128) (Fin 128) ℤ := fun i l =>
  ∑ j : Fin 128, if (j : ℕ) + l = i then f j else if (j : ℕ) + l = i + 128 then -f j else 0

theorem negMat_mulVec (f v : Fin 128 → ℤ) : (negMat f).mulVec v = nmul f v := by
  funext i
  simp only [Matrix.mulVec, dotProduct, negMat, nmul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

theorem negMat_injective (f : Fin 128 → ℤ) (hf : f ≠ 0) :
    Function.Injective (negMat f).mulVec := by
  intro v w h
  have h1 : nmul f (v - w) = 0 := by
    rw [← negMat_mulVec, Matrix.mulVec_sub, h, sub_self]
  have hq : nmul (fun i => (f i : ℚ)) (fun i => ((v - w) i : ℚ)) = 0 := by
    have h3 := nmul_map (Int.castRingHom ℚ) f (v - w)
    simp only [eq_intCast] at h3
    rw [← h3, h1]
    funext i
    simp
  have hf' : (fun i => (f i : ℚ)) ≠ 0 := fun e =>
    hf (funext fun i => by simpa using congrFun e i)
  have h4 := nmul_injective _ hf' _ hq
  funext i
  simpa [sub_eq_zero] using congrFun h4 i

theorem negMat_det_ne_zero (f : Fin 128 → ℤ) (hf : f ≠ 0) : (negMat f).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  exact hv (negMat_injective f hf (by rw [hMv, Matrix.mulVec_zero]))

/-- The entries of `M_f`: `(M_f)_{i,l} = ± f_{i-l}`. -/
theorem negMat_apply (f : Fin 128 → ℤ) (i l : Fin 128) :
    negMat f i l = subSign i l * f (subFin i l) := by
  have hi := i.isLt
  have hl := l.isLt
  have hv := subFin_cases i l
  unfold negMat
  rw [Fintype.sum_eq_single (subFin i l)]
  · unfold subSign
    split_ifs <;> first | (exfalso; omega) | simp
  · intro j hj
    have hj' : (j : ℕ) ≠ subFin i l := fun e => hj (Fin.ext e)
    have := j.isLt
    split_ifs <;> first | (exfalso; omega) | rfl

theorem subFin_left_injective (l : Fin 128) :
    Function.Injective (fun i : Fin 128 => subFin i l) := by
  intro i i' h
  have h' := congrArg Fin.val h
  have := subFin_cases i l
  have := subFin_cases i' l
  have := i.isLt
  have := i'.isLt
  simp only at h'
  exact Fin.ext (by omega)

/-- Each column of `M_f` has the norm of `f`. -/
theorem negMat_col (f : Fin 128 → ℤ) (l : Fin 128) :
    ∑ i, negMat f i l ^ 2 = ∑ j, f j ^ 2 := by
  have hs : ∀ i : Fin 128, negMat f i l ^ 2 = f (subFin i l) ^ 2 := fun i => by
    rw [negMat_apply, mul_pow]
    unfold subSign
    split_ifs <;> simp
  simp only [hs]
  exact (Finite.injective_iff_bijective.1 (subFin_left_injective l)).sum_comp (fun j => f j ^ 2)

/-! ### `|det M_f| ≤ ‖f‖^128` -/

/-- Arithmetic and geometric means. -/
theorem prod_le_mean_pow {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ∏ i, z i ≤ ((∑ i, z i) / Fintype.card ι) ^ Fintype.card ι := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := Real.geom_mean_le_arith_mean univ (fun _ => (1 : ℝ)) z (fun _ _ => zero_le_one)
    (by simp [hn]) (fun i _ => hz i)
  simp only [Real.rpow_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    one_mul] at h
  have hP : 0 ≤ ∏ i, z i := Finset.prod_nonneg fun i _ => hz i
  calc ∏ i, z i = ((∏ i, z i) ^ ((Fintype.card ι : ℝ)⁻¹)) ^ Fintype.card ι :=
        (Real.rpow_inv_natCast_pow hP (Fintype.card_ne_zero)).symm
    _ ≤ ((∑ i, z i) / Fintype.card ι) ^ Fintype.card ι :=
        pow_le_pow_left₀ (Real.rpow_nonneg hP _) h _

theorem det_sq_le (f : Fin 128 → ℤ) :
    (((negMat f).det : ℤ) : ℝ) ^ 2 ≤ ((∑ j, f j ^ 2 : ℤ) : ℝ) ^ 128 := by
  set A : Matrix (Fin 128) (Fin 128) ℝ := (negMat f).map (Int.castRingHom ℝ) with hA
  have hdet : (((negMat f).det : ℤ) : ℝ) = A.det := by
    rw [hA]
    exact RingHom.map_det (Int.castRingHom ℝ) (negMat f)
  have hG := Matrix.posSemidef_conjTranspose_mul_self A
  have hdetG : (A.conjTranspose * A).det = A.det ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose, star_trivial, sq]
  have htr : (A.conjTranspose * A).trace = 128 * ((∑ j, f j ^ 2 : ℤ) : ℝ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      star_trivial, hA, Matrix.map_apply, eq_intCast]
    have : ∀ l : Fin 128, ∑ i, ((negMat f i l : ℤ) : ℝ) * ((negMat f i l : ℤ) : ℝ)
        = ((∑ j, f j ^ 2 : ℤ) : ℝ) := fun l => by
      rw [← negMat_col f l]
      push_cast
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [Finset.sum_congr rfl fun l _ => this l, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hprod := hG.isHermitian.det_eq_prod_eigenvalues
  have hsum := hG.isHermitian.trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id] at hprod hsum
  have hamgm := prod_le_mean_pow (fun i => hG.isHermitian.eigenvalues i)
    (fun i => hG.eigenvalues_nonneg i)
  rw [Fintype.card_fin] at hamgm
  rw [hdet, ← hdetG, hprod]
  refine hamgm.trans (le_of_eq ?_)
  rw [← hsum, htr]
  push_cast
  ring

/-! ### `q^(128 - |S|)` divides `det M_f` -/

/-- The value at slot `j`, as a linear form. -/
def slotLin (j : Fin 128) : (Fin 128 → Zq) →ₗ[Zq] Zq where
  toFun y := slotVal' y j
  map_add' a b := by
    simp only [slotVal', evalY, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [RingHom.id_apply, smul_eq_mul]
    exact slotVal'_smul c a j

theorem slotLin_apply (j : Fin 128) (y : Fin 128 → Zq) : slotLin j y = slotVal' y j := rfl

/-- `I'_S` as a subspace of `Z_q^128`. -/
def idealSub (S : Finset (Fin 128)) : Submodule Zq (Fin 128 → Zq) where
  carrier := idealS' S
  add_mem' {a b} ha hb := fun j hj => by
    have h1 : slotVal' (a + b) j = slotVal' a j + slotVal' b j := (slotLin j).map_add a b
    rw [h1, ha j hj, hb j hj, add_zero]
  zero_mem' := fun j _ => slotVal'_zero j
  smul_mem' c a ha := fun j hj => by
    have h1 : slotVal' (c • a) j = c * slotVal' a j := slotVal'_smul c a j
    rw [h1, ha j hj, mul_zero]

theorem finrank_idealSub_le (S : Finset (Fin 128)) :
    Module.finrank Zq (idealSub S) ≤ S.card := by
  let ev : (idealSub S) →ₗ[Zq] (S → Zq) :=
    LinearMap.pi fun j : S => (slotLin j).comp (idealSub S).subtype
  have hinj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    apply Subtype.ext
    apply eq_zero_of_slotVal'
    intro j
    by_cases hj : j ∈ S
    · have := congrFun hy ⟨j, hj⟩
      simpa only [ev, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.subtype_apply,
        slotLin_apply, Pi.zero_apply] using this
    · exact y.2 j hj
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h

/-- Reduction modulo `q`. -/
def red : (Fin 128 → ℤ) →+ (Fin 128 → Zq) := AddMonoidHom.compLeft (Int.castAddHom Zq) (Fin 128)

theorem red_apply (v : Fin 128 → ℤ) (t : Fin 128) : red v t = (v t : Zq) := rfl

theorem red_surjective : Function.Surjective red := fun y =>
  ⟨fun t => ((y t).val : ℤ), funext fun t => by simp [red_apply]⟩

/-- The lattice of the vectors whose reduction lies in `I'_S`. -/
def latS (S : Finset (Fin 128)) : AddSubgroup (Fin 128 → ℤ) :=
  (idealSub S).toAddSubgroup.comap red

theorem index_latS (S : Finset (Fin 128)) :
    3329 ^ (128 - S.card) ∣ (latS S).index := by
  rw [latS, AddSubgroup.index_comap_of_surjective _ red_surjective]
  have h := (idealSub S).toAddSubgroup.index_mul_card
  have hW : Nat.card (idealSub S).toAddSubgroup = 3329 ^ Module.finrank Zq (idealSub S) := by
    rw [show Nat.card (idealSub S).toAddSubgroup = Nat.card (idealSub S) from rfl,
      Module.natCard_eq_pow_finrank (K := Zq), Nat.card_zmod]
  have hV : Nat.card (Fin 128 → Zq) = 3329 ^ 128 := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := Fin 128), Fintype.card_fin]
  have hd := finrank_idealSub_le S
  have hd' : Module.finrank Zq (idealSub S) ≤ 128 := by
    have := Submodule.finrank_le (idealSub S)
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
  rw [hW, hV] at h
  have hidx : (idealSub S).toAddSubgroup.index = 3329 ^ (128 - Module.finrank Zq (idealSub S)) := by
    have hpos : 0 < 3329 ^ Module.finrank Zq (idealSub S) := by positivity
    refine Nat.eq_of_mul_eq_mul_right hpos ?_
    rw [h, ← pow_add, Nat.sub_add_cancel hd']
  rw [hidx]
  exact Nat.pow_dvd_pow 3329 (by omega)

theorem latS_det (S : Finset (Fin 128)) (f : Fin 128 → ℤ) (hf : f ≠ 0)
    (hS : red f ∈ idealS' S) : 3329 ^ (128 - S.card) ∣ ((negMat f).det).natAbs := by
  let Lin := Matrix.toLin' (negMat f)
  have hinj : Function.Injective Lin := negMat_injective f hf
  let e := LinearEquiv.ofInjective Lin hinj
  have hdet := Submodule.natAbs_det_equiv (LinearMap.range Lin) e
  have hcomp : (LinearMap.range Lin).subtype ∘ₗ AddMonoidHom.toIntLinearMap
      (e : (Fin 128 → ℤ) →+ LinearMap.range Lin) = Lin := by
    ext v
    rfl
  rw [hcomp, LinearMap.det_toLin'] at hdet
  rw [hdet]
  have hle : (LinearMap.range Lin).toAddSubgroup ≤ latS S := by
    rintro _ ⟨v, rfl⟩
    show red (Lin v) ∈ idealS' S
    have h1 : red (Lin v) = negaMul (red v) (red f) := by
      show red ((negMat f).mulVec v) = _
      rw [negMat_mulVec, negaMul_comm]
      have h3 := nmul_map (Int.castRingHom Zq) f v
      simp only [eq_intCast] at h3
      exact h3
    rw [h1]
    exact negaMul_mem_idealS' S _ _ hS
  exact (index_latS S).trans (AddSubgroup.index_dvd_of_le hle)

/-! ### Short vectors -/

theorem red_cenZ (y : Fin 128 → Zq) : red (fun t => cenZ (y t)) = y := by
  funext t
  rw [red_apply]
  unfold cenZ
  rw [cen_cast, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- **Short vectors** (Section 2.1): every nonzero `y ∈ I'_S` has `‖y‖² ≥ q^(2 - 4|S|/n)`. -/
theorem normSq_ge (S : Finset (Fin 128)) (y : Rq') (hy : y ∈ idealS' S) (h0 : y ≠ 0) :
    (3329 : ℝ) ^ ((2 : ℝ) - 4 * (S.card : ℝ) / 256) ≤ (normSq y : ℝ) := by
  set f : Fin 128 → ℤ := fun t => cenZ (y t) with hf
  have hfy : red f = y := red_cenZ y
  have hf0 : f ≠ 0 := fun e => h0 (by rw [← hfy, e, map_zero])
  have hN : normSq y = ∑ j, f j ^ 2 := rfl
  have hdvd := latS_det S f hf0 (hfy ▸ hy)
  have hD0 := negMat_det_ne_zero f hf0
  have hle : 3329 ^ (128 - S.card) ≤ ((negMat f).det).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.2 hD0) hdvd
  have hsq := det_sq_le f
  have hS : S.card ≤ 128 := by
    have := Finset.card_le_univ S
    rwa [Fintype.card_fin] at this
  -- `(q^(128 - |S|))² ≤ D² ≤ N^128`
  have h1 : ((3329 : ℝ) ^ (128 - S.card)) ^ 2 ≤ ((normSq y : ℤ) : ℝ) ^ 128 := by
    rw [hN]
    refine le_trans ?_ hsq
    have : ((3329 : ℕ) : ℝ) ^ (128 - S.card) ≤ |(((negMat f).det : ℤ) : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast hle
    rw [← sq_abs (((negMat f).det : ℤ) : ℝ)]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast this) 2
  have hNn : (0 : ℝ) ≤ (normSq y : ℝ) := by
    rw [hN]
    exact_mod_cast Finset.sum_nonneg fun j _ => sq_nonneg (f j)
  -- take the 128th root
  have h2 : (3329 : ℝ) ^ ((2 : ℝ) - 4 * (S.card : ℝ) / 256)
      = (((3329 : ℝ) ^ (128 - S.card)) ^ 2) ^ ((128 : ℝ)⁻¹) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast [Nat.cast_sub hS]
    ring
  rw [h2]
  calc (((3329 : ℝ) ^ (128 - S.card)) ^ 2) ^ ((128 : ℝ)⁻¹)
      ≤ (((normSq y : ℤ) : ℝ) ^ 128) ^ ((128 : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    _ = (normSq y : ℝ) := by
        rw [show ((128 : ℝ)⁻¹) = ((128 : ℕ) : ℝ)⁻¹ by norm_num]
        exact Real.pow_rpow_inv_natCast hNn (by norm_num)

end ShortVec

end KyberCorrectness
