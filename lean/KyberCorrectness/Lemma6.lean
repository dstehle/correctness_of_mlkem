/-
  Lemma 6 (distance to the idealised model), paper Section 3.2, with what it uses: the expansion
  of a coefficient of a negacyclic product as a signed sum (Equation (9)), the absence of zero
  divisors in the slot fields, Lemma 5 (the law of `Aᵀ r`), the factorisation of the twisted law of
  the pair `p_i`, and the idealised model.
-/
import Mathlib
import KyberCorrectness.Laws

namespace KyberCorrectness

open Finset

-- Twisted laws, ℓ¹ norms and Fourier coefficients are sums over large coin spaces: they are
-- only ever unfolded explicitly, never by definitional unfolding.
attribute [local irreducible] tlaw l1 fhat

/-! ### Coefficients of a negacyclic product as signed sums (Equation (9)) -/

/-- The index `(i - l) mod m`. -/
def subFin {m : ℕ} (i l : Fin m) : Fin m :=
  ⟨if (l : ℕ) ≤ i then i - l else i + m - l, by
    have := i.isLt; have := l.isLt; split_ifs <;> omega⟩

/-- The sign in `X^i = ± X^((i - l) mod m) X^l` modulo `X^m + 1`. -/
def subSign {m : ℕ} (i l : Fin m) : ℤ := if (l : ℕ) ≤ i then 1 else -1

theorem subFin_cases {m : ℕ} (i l : Fin m) :
    ((l : ℕ) ≤ i ∧ (subFin i l : ℕ) = i - l) ∨ (¬ (l : ℕ) ≤ i ∧ (subFin i l : ℕ) = i + m - l) := by
  by_cases h : (l : ℕ) ≤ i <;> simp [subFin, h]

/-- `Σ_j [X^i](X^j X^l) a_j = ± a_{i - l}`. -/
theorem sum_coefNM_left {m : ℕ} (l i : Fin m) (a : Fin m → Zq) :
    ∑ j, coefNM j l i * a j = (subSign i l : Zq) * a (subFin i l) := by
  have hi := i.isLt
  have hl := l.isLt
  have hv := subFin_cases i l
  rw [Fintype.sum_eq_single (subFin i l)]
  · rw [coefNM, subSign]
    split_ifs <;> first | (exfalso; omega) | simp
  · intro j hj
    have hj' : (j : ℕ) ≠ (subFin i l : ℕ) := fun e => hj (Fin.ext e)
    have := j.isLt
    rw [coefNM]
    split_ifs <;> first | (exfalso; omega) | simp

/-- Coefficient `i` of `a · b` in `R_q`: `Σ_l ± a_{i - l} b_l`. -/
theorem negaMul_apply_eq {m : ℕ} (a b : Fin m → Zq) (i : Fin m) :
    negaMul a b i = ∑ l, (subSign i l : Zq) * a (subFin i l) * b l := by
  rw [negaMul_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← sum_coefNM_left l i a, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Coefficient `i` of `a · b` in `R` (no reduction modulo `q`): `Σ_l ± a_{i - l} b_l`. -/
theorem negaMulZ_apply_eq (a b : Fin 256 → ℤ) (i : Fin 256) :
    negaMulZ a b i = ∑ l, subSign i l * a (subFin i l) * b l := by
  unfold negaMulZ
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hi := i.isLt
  have hl := l.isLt
  have hv := subFin_cases i l
  rw [Fintype.sum_eq_single (subFin i l)]
  · rw [subSign]
    split_ifs <;> first | (exfalso; omega) | ring
  · intro j hj
    have hj' : (j : ℕ) ≠ (subFin i l : ℕ) := fun e => hj (Fin.ext e)
    have := j.isLt
    split_ifs <;> first | (exfalso; omega) | rfl

/-- Coefficient `i` of `aᵀ b` in `R_q`. -/
theorem innerR_apply_eq {k : ℕ} (a b : Fin k → Rq) (i : Fin 256) :
    innerR a b i = ∑ l, ∑ j, (subSign i j : Zq) * a l (subFin i j) * b l j := by
  simp only [innerR, Finset.sum_apply, negaMul_apply_eq]

/-- Coefficient `i` of `aᵀ b` in `R`. -/
theorem innerZ_apply_eq {k : ℕ} (a b : Fin k → Fin 256 → ℤ) (i : Fin 256) :
    innerZ a b i = ∑ l, ∑ j, subSign i j * a l (subFin i j) * b l j := by
  simp only [innerZ, Finset.sum_apply, negaMulZ_apply_eq]

/-- `j ↦ (i - j) mod m` is a bijection. -/
theorem subFin_injective {m : ℕ} (i : Fin m) : Function.Injective (subFin i) := by
  intro j j' h
  have h' := congrArg Fin.val h
  have hi := i.isLt
  have hj := j.isLt
  have hj' := j'.isLt
  have := subFin_cases i j
  have := subFin_cases i j'
  exact Fin.ext (by omega)

/-- `j ↦ (i - j) mod m` is an involution. -/
theorem subFin_subFin {m : ℕ} (i j : Fin m) : subFin i (subFin i j) = j := by
  have hi := i.isLt
  have hj := j.isLt
  have h1 := subFin_cases i j
  have h2 := subFin_cases i (subFin i j)
  have := (subFin i j).isLt
  exact Fin.ext (by omega)

/-! ### The slot fields have no zero divisors -/

theorem slotMul_eq_zero (j : Fin 128) (u v : Zq × Zq) (h : slotMul j u v = 0) :
    u = 0 ∨ v = 0 := by
  by_contra hne
  rw [not_or] at hne
  obtain ⟨hu, hv⟩ := hne
  -- the norm `u.1² - ζ_j u.2²` of `u` is nonzero, as `ζ_j` is not a square
  have hN : u.1 ^ 2 - zeta j * u.2 ^ 2 ≠ 0 := by
    intro hN
    by_cases hb : u.2 = 0
    · apply hu
      have h1 : u.1 = 0 := by simpa [hb] using hN
      exact Prod.ext h1 hb
    · apply zeta_not_square j
      refine ⟨u.1 / u.2, ?_⟩
      rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hb hb)]
      linear_combination -hN
  -- multiplying by the conjugate of `u` gives `N(u) v = 0`
  have hc : slotMul j (u.1, -u.2) (slotMul j u v) = (u.1 ^ 2 - zeta j * u.2 ^ 2) • v := by
    ext <;> simp [slotMul] <;> ring
  rw [h, slotMul_zero_right] at hc
  rcases smul_eq_zero.1 hc.symm with h1 | h1
  · exact hN h1
  · exact hv h1

/-! ### Lemma 5: the law of `Aᵀ r` -/

/-- Averaging over a finite group `G` along an additive map `φ` is averaging over its image:
every fibre of `φ` is a translate of its kernel. -/
theorem avg_range {G G' M : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup G']
    [DecidableEq G'] [AddCommMonoid M] [Module ℂ M] (φ : G →+ G') [Fintype φ.range]
    (F : G' → M) :
    (1 / (Fintype.card G : ℂ)) • ∑ x, F (φ x)
      = (1 / (Fintype.card φ.range : ℂ)) • ∑ h : φ.range, F h := by
  classical
  let g : G → φ.range := fun x => ⟨φ x, ⟨x, rfl⟩⟩
  set c := (univ.filter fun x : G => g x = 0).card with hc
  have hfib : ∀ h : φ.range, (univ.filter fun x : G => g x = h).card = c := by
    rintro ⟨_, x0, rfl⟩
    refine Finset.card_bij' (fun x _ => x - x0) (fun x _ => x + x0) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, g] at hx ⊢
      have hx' : φ x = φ x0 := congrArg Subtype.val hx
      apply Subtype.ext
      show φ (x - x0) = 0
      rw [map_sub, hx', sub_self]
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, g] at hx ⊢
      have hx' : φ x = 0 := congrArg Subtype.val hx
      apply Subtype.ext
      show φ (x + x0) = φ x0
      rw [map_add, hx', zero_add]
    · intro x _
      abel
    · intro x _
      abel
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact (Finset.card_pos.2 ⟨0, by simp [g]⟩).ne'
  have hsum : ∑ x, F (φ x) = (c : ℂ) • ∑ h : φ.range, F h := by
    rw [← Finset.sum_fiberwise univ g (fun x => F (φ x)), Finset.smul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    have : ∀ x ∈ univ.filter (fun x : G => g x = h), F (φ x) = F h := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [← hx]
    rw [Finset.sum_congr rfl this, Finset.sum_const, hfib h, Nat.cast_smul_eq_nsmul]
  have hcardN : Fintype.card G = c * Fintype.card φ.range := by
    have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset G))
      (t := (univ : Finset φ.range)) (f := g) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ] at this
    rw [this, Finset.sum_congr rfl fun h _ => hfib h, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_comm]
  have hcard : (Fintype.card G : ℂ) = c * Fintype.card φ.range := by
    exact_mod_cast hcardN
  rw [hsum, hcard, smul_smul]
  congr 1
  have : (c : ℂ) ≠ 0 := by exact_mod_cast hc0
  field_simp

/-- The map `A ↦ Aᵀ r`, with values written as vectors indexed by `(l, j)`. -/
def matTHom {k : ℕ} (r : Fin k → Rq) : (Fin k → Fin k → Rq) →+ (Fin k × Fin 256 → Zq) where
  toFun A p := matTVec A r p.1 p.2
  map_zero' := by
    funext p
    simp [matTVec, negaMul_zero_left]
  map_add' A A' := by
    funext p
    simp [matTVec, negaMul_add_left, Finset.sum_add_distrib, Finset.sum_apply]

theorem dotI_matTHom {k : ℕ} (r : Fin k → Rq) (w : Fin k × Fin 256 → Zq)
    (A : Fin k → Fin k → Rq) :
    dotI w (matTHom r A) = ∑ l, ∑ l', dot (fun j => w (l, j)) (negaMul (A l' l) (r l')) := by
  show ∑ p, w p * matTVec A r p.1 p.2 = _
  simp only [matTVec, Fintype.sum_prod_type, dot, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]

/-- If `(u x)_0 = 0` for every `x`, then `u = 0`. -/
theorem eq_zero_of_negaMul_zero (u : Rq) (h : ∀ x : Rq, negaMul u x 0 = 0) : u = 0 := by
  have h0 : ((0 : Fin 256) : ℕ) = 0 := rfl
  have hinv : invol u = 0 := by
    funext i
    rw [← dot_single (invol u) i, dot_eq_negaMul 0 h0, invol_invol]
    exact h (Pi.single i 1)
  calc u = invol (invol u) := (invol_invol u).symm
    _ = invol 0 := by rw [hinv]
    _ = 0 := invol_zero

/-- **Lemma 5**, dual form: the vectors orthogonal to `{Aᵀ r}` are those whose components `w_l`
satisfy `w_l* ∈ I_{Z(r)}`. -/
theorem perp_matTHom {k : ℕ} (r : Fin k → Rq) (w : Fin k × Fin 256 → Zq) :
    (∀ h ∈ (matTHom r).range, dotI w h = 0)
      ↔ ∀ l, invol (fun j => w (l, j)) ∈ idealS (zeroSlots r) := by
  have h0 : ((0 : Fin 256) : ℕ) = 0 := rfl
  constructor
  · intro hw l
    -- `⟨w_l, x r_l'⟩ = 0` for every `l'` and every `x`
    have key : ∀ l' (x : Rq), dot (fun j => w (l, j)) (negaMul x (r l')) = 0 := by
      intro l' x
      classical
      have := hw _ ⟨fun a b => if a = l' ∧ b = l then x else 0, rfl⟩
      rw [dotI_matTHom, Fintype.sum_eq_single l, Fintype.sum_eq_single l'] at this
      · simpa using this
      all_goals intro a ha
      all_goals simp [ha, negaMul_zero_left, dot]
    -- hence `w_l* r_l' = 0` for every `l'`
    have hu : ∀ l', negaMul (invol (fun j => w (l, j))) (r l') = 0 := by
      intro l'
      apply eq_zero_of_negaMul_zero
      intro x
      rw [negaMul_assoc, negaMul_comm (r l') x, ← dot_eq_negaMul 0 h0]
      exact key l' x
    simp only [idealS, Set.mem_ofPred_eq]
    intro j hj
    simp only [zeroSlots, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hj
    obtain ⟨l', hl'⟩ := hj
    have := congrArg (fun y => slotVal y j) (hu l')
    simp only [slotVal_mul, slotVal_zero] at this
    rcases slotMul_eq_zero j _ _ this with h1 | h1
    · exact h1
    · exact absurd h1 hl'
  · intro hw
    rintro _ ⟨A, rfl⟩
    simp only [idealS, Set.mem_ofPred_eq] at hw
    rw [dotI_matTHom]
    refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun l' _ => ?_
    rw [dot_eq_negaMul 0 h0]
    have hz : negaMul (invol (fun j => w (l, j))) (negaMul (A l' l) (r l')) = 0 := by
      apply ntt_bijective.1
      funext j
      show slotVal _ j = slotVal 0 j
      rw [slotVal_mul, slotVal_mul, slotVal_zero]
      by_cases hj : j ∈ zeroSlots r
      · have : slotVal (r l') j = 0 := by
          simp only [zeroSlots, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact hj l'
        rw [this, slotMul_zero_right, slotMul_zero_right]
      · rw [hw l j hj, slotMul_zero_left]
    simp [hz]

/-! ### Twisted laws: relabelling the coins, averaging, symmetry -/

theorem tlaw_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (σ : Ω' ≃ Ω) (a : Zq) (X : Ω → ℤ)
    (U : Ω → Zq) : tlaw a (fun ω => X (σ ω)) (fun ω => U (σ ω)) = tlaw a X U := by
  unfold tlaw
  rw [Fintype.card_congr σ]
  exact σ.sum_comp
    (fun ω => AddMonoidAlgebra.single (X ω) (ech (-(a * U ω)) / (Fintype.card Ω : ℂ)))

theorem tlaw_avg {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] (a : Zq) (X : Ω₁ × Ω₂ → ℤ)
    (U : Ω₁ × Ω₂ → Zq) :
    tlaw a X U = (1 / (Fintype.card Ω₁ : ℂ))
      • ∑ ω₁, tlaw a (fun ω₂ => X (ω₁, ω₂)) (fun ω₂ => U (ω₁, ω₂)) := by
  unfold tlaw
  rw [Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ω₁ _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun ω₂ _ => ?_
  rw [AddMonoidAlgebra.smul_single, Fintype.card_prod, smul_eq_mul]
  congr 1
  push_cast
  ring

/-- `c ↦ -c` on the coins of a centred binomial sample: swap the two bits of each pair. -/
def negCoins {η : ℕ} : Coins η ≃ Coins η where
  toFun c i := ((c i).2, (c i).1)
  invFun c i := ((c i).2, (c i).1)
  left_inv c := by funext i; rfl
  right_inv c := by funext i; rfl

theorem cbd_negCoins {η : ℕ} (c : Coins η) : cbd (negCoins c) = -cbd c := by
  simp only [cbd, negCoins, Equiv.coe_fn_mk]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- A twisted law is unchanged when both coordinates are negated, if some relabelling of the
coins negates them. -/
theorem tlaw_neg {Ω : Type*} [Fintype Ω] (σ : Ω ≃ Ω) (a : Zq) (X : Ω → ℤ) (U : Ω → Zq)
    (hX : ∀ ω, X (σ ω) = -X ω) (hU : ∀ ω, U (σ ω) = -U ω) :
    tlaw a (fun ω => -X ω) (fun ω => -U ω) = tlaw a X U := by
  rw [← tlaw_equiv σ a X U]
  congr 1 <;> funext ω <;> simp [hX, hU]

/-! ### The pair `p_i` for fixed `r` and `A` (Equation (9)) -/

/-- The coins of `KeyGen` and `Enc` other than `A` and `r`: `(s, e, e_1, e_2)`. -/
abbrev RestCoins (P : Params) :=
  (Fin P.k → Noise P.eta1) × (Fin P.k → Noise P.eta1) × (Fin P.k → Noise P.eta2) × Noise P.eta2

/-- The matrix `A`. -/
abbrev MatCoins (P : Params) := Fin P.k → Fin P.k → Rq

def kcOf (P : Params) (A : MatCoins P) (ρ : RestCoins P) : KeyCoins P := (A, ρ.1, ρ.2.1)

def ecOf (P : Params) (rc : Fin P.k → Noise P.eta1) (ρ : RestCoins P) : EncCoins P :=
  (rc, ρ.2.2.1, ρ.2.2.2)

/-- `N_i = h_i - Σ_{l,j} ± s_{l, i-j} (e_{1,l,j} + c_du(g_{l,j} + e_{1,l,j}))`, with
`h = eᵀ r + e_2` and `g = Aᵀ r`. -/
theorem noiseN_expand (P : Params) (rc : Fin P.k → Noise P.eta1) (A : MatCoins P)
    (ρ : RestCoins P) (i : Fin 256) :
    noiseN P (kcOf P A ρ) (ecOf P rc ρ) i
      = (innerZ (fun l => noiseZ (ρ.2.1 l)) (fun l => noiseZ (rc l)) i + noiseZ ρ.2.2.2 i)
        - ∑ l, ∑ j, subSign i j * noiseZ (ρ.1 l) (subFin i j)
            * (noiseZ (ρ.2.2.1 l) j + cerr P.du
                ((matTVec A (fun l => noise (rc l)) l j + noise (ρ.2.2.1 l) j).val)) := by
  unfold noiseN
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [innerZ_apply_eq (fun l => noiseZ ((kcOf P A ρ).2.1 l))]
  rfl

/-- `v̄_i = h_i + Σ_{l,j} ± s_{l, i-j} g_{l,j}` in `Z_q`, with `g = Aᵀ r`. -/
theorem vBar_expand (P : Params) (rc : Fin P.k → Noise P.eta1) (A : MatCoins P)
    (ρ : RestCoins P) (i : Fin 256) :
    vBar P (kcOf P A ρ) (ecOf P rc ρ) i
      = (innerR (fun l => noise (ρ.2.1 l)) (fun l => noise (rc l)) i + noise ρ.2.2.2 i)
        + ∑ l, ∑ j, (subSign i j : Zq) * noise (ρ.1 l) (subFin i j)
            * matTVec A (fun l => noise (rc l)) l j := by
  rw [show vBar P (kcOf P A ρ) (ecOf P rc ρ)
      = innerR (matVec A (fun l => noise (ρ.1 l)) + (fun l => noise (ρ.2.1 l)))
          (fun l => noise (rc l)) + noise ρ.2.2.2 from rfl,
    innerR_add_left, innerR_matVec]
  simp only [Pi.add_apply]
  rw [innerR_apply_eq (fun l => noise (ρ.1 l))]
  ring

/-- `(g + z).val = ((z + g.val) mod q).toNat`. -/
theorem val_add_intCast (g : Zq) (z : ℤ) : (g + (z : Zq)).val = ((z + g.val) % 3329).toNat := by
  have h := ZMod.val_intCast (n := 3329) (z + g.val)
  have e : (((z + (g.val : ℤ) : ℤ)) : Zq) = g + z := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  rw [e] at h
  have h2 := Int.toNat_of_nonneg (Int.emod_nonneg (z + g.val) (by norm_num : (3329 : ℤ) ≠ 0))
  push_cast at h
  omega

/-! ### Factorisation of the twisted law of `p_i`, for fixed `r` and `A` -/

/-- The coins `(s, e)` of one summand of Equation (9). -/
abbrev SummandCoins (P : Params) := Coins P.eta1 × Coins P.eta2

/-- `(G_x)~_a`: the twisted law of `(-s (e + c_du(e + x)), s x mod q)`, for `s ← B_η1`,
`e ← B_η2` (Section 3.2). -/
noncomputable def gLaw (P : Params) (a x : Zq) : CZ :=
  tlaw a
    (fun c : SummandCoins P =>
      -cbd c.1 * (cbd c.2 + cerr P.du ((cbd c.2 + (x.val : ℤ)) % 3329).toNat))
    (fun c => ((cbd c.1 : ℤ) : Zq) * x)


/-- `‖Φ_{w,a}‖_1`, with `Φ_{w,a} = q⁻¹ Σ_x ξ^(-w x) (G_x)~_a` (Section 3.2). -/
noncomputable def phiNorm (P : Params) (w a : Zq) : ℝ := l1 (fhat (gLaw P a) w)

/-- `ρ_a = ‖Φ_{0,a}‖_1`. -/
noncomputable def rho (P : Params) (a : Zq) : ℝ := phiNorm P 0 a

/-- Summand `j` of Equation (9), first coordinate, as a function of its coins `(s, e_1)`. -/
def sumX (P : Params) (i j : Fin 256) (g : Zq) (c : Coins P.eta1 × Coins P.eta2) : ℤ :=
  -(subSign i j * cbd c.1 * (cbd c.2 + cerr P.du ((cbd c.2 + (g.val : ℤ)) % 3329).toNat))

/-- Summand `j` of Equation (9), second coordinate. -/
def sumU (P : Params) (i j : Fin 256) (g : Zq) (c : Coins P.eta1 × Coins P.eta2) : Zq :=
  (subSign i j : Zq) * ((cbd c.1 : ℤ) : Zq) * g

/-- The sign of a summand does not change its twisted law, as `B_η1` is symmetric. -/
theorem tlaw_summand (P : Params) (a : Zq) (i j : Fin 256) (g : Zq) :
    tlaw a (sumX P i j g) (sumU P i j g) = gLaw P a g := by
  unfold gLaw
  rcases (show subSign i j = 1 ∨ subSign i j = -1 by unfold subSign; split_ifs <;> simp)
    with h | h
  · congr 1 <;> funext c <;> simp [sumX, sumU, h]
  · refine Eq.trans ?_ (tlaw_neg (Equiv.prodCongr negCoins (Equiv.refl _)) a _ _ ?_ ?_)
    · congr 1 <;> funext c <;> simp [sumX, sumU, h]
    · intro c
      simp [cbd_negCoins]
    · intro c
      simp [cbd_negCoins]

/-- The coins of the part `h = eᵀ r + e_2` of the pair. -/
abbrev HCoins (P : Params) := (Fin P.k → Noise P.eta1) × Noise P.eta2

/-- Relabelling of the coins `(s, e, e_1, e_2)` as `(e, e_2)` and, for each `τ = (l, j)`, the
coins `(s_{l, i-j}, e_{1,l,j})` of summand `τ`. -/
def restEquiv (P : Params) (i : Fin 256) :
    HCoins P × (Fin P.k × Fin 256 → Coins P.eta1 × Coins P.eta2) ≃ RestCoins P where
  toFun ω := (fun l j' => (ω.2 (l, subFin i j')).1, ω.1.1, fun l j => (ω.2 (l, j)).2, ω.1.2)
  invFun ρ := ((ρ.2.1, ρ.2.2.2), fun τ => (ρ.1 τ.1 (subFin i τ.2), ρ.2.2.1 τ.1 τ.2))
  left_inv ω := by
    obtain ⟨⟨e, e2⟩, z⟩ := ω
    simp only [Prod.mk.injEq, true_and]
    funext τ
    simp [subFin_subFin]
  right_inv ρ := by
    obtain ⟨s, e, e1, e2⟩ := ρ
    simp only [Prod.mk.injEq, and_true]
    funext l j'
    simp [subFin_subFin]

theorem matTHom_apply {k : ℕ} (r : Fin k → Rq) (A : Fin k → Fin k → Rq) (τ : Fin k × Fin 256) :
    matTHom r A τ = matTVec A r τ.1 τ.2 := rfl

/-- First coordinate of the part `h`. -/
def hX (P : Params) (rc : Fin P.k → Noise P.eta1) (i : Fin 256) (h : HCoins P) : ℤ :=
  innerZ (fun l => noiseZ (h.1 l)) (fun l => noiseZ (rc l)) i + noiseZ h.2 i

/-- Second coordinate of the part `h`. -/
def hU (P : Params) (rc : Fin P.k → Noise P.eta1) (i : Fin 256) (h : HCoins P) : Zq :=
  innerR (fun l => noise (h.1 l)) (fun l => noise (rc l)) i + noise h.2 i

/-- **Factorisation** (Equation (5) applied to Equation (9)): for fixed `r` and `A`, the twisted
law of `p_i` is that of `h_i` times the product over `τ` of `(G_{g_τ})~_a`, with `g = Aᵀ r`. -/
theorem tlaw_pair_fixedA (P : Params) (rc : Fin P.k → Noise P.eta1) (A : MatCoins P) (a : Zq)
    (i : Fin 256) :
    tlaw a (fun ρ : RestCoins P => noiseN P (kcOf P A ρ) (ecOf P rc ρ) i)
        (fun ρ => vBar P (kcOf P A ρ) (ecOf P rc ρ) i)
      = tlaw a (hX P rc i) (hU P rc i)
        * ∏ τ : Fin P.k × Fin 256, gLaw P a (matTHom (fun l => noise (rc l)) A τ) := by
  have hXe : ∀ ω, noiseN P (kcOf P A (restEquiv P i ω)) (ecOf P rc (restEquiv P i ω)) i
      = hX P rc i ω.1
        + ∑ τ, sumX P i τ.2 (matTHom (fun l => noise (rc l)) A τ) (ω.2 τ) := by
    intro ω
    rw [noiseN_expand, Fintype.sum_prod_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp only [hX, restEquiv, Equiv.coe_fn_mk]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [sumX, noiseZ, noise, subFin_subFin, val_add_intCast, matTHom_apply]
  have hUe : ∀ ω, vBar P (kcOf P A (restEquiv P i ω)) (ecOf P rc (restEquiv P i ω)) i
      = hU P rc i ω.1
        + ∑ τ, sumU P i τ.2 (matTHom (fun l => noise (rc l)) A τ) (ω.2 τ) := by
    intro ω
    rw [vBar_expand, Fintype.sum_prod_type]
    simp only [hU, restEquiv, Equiv.coe_fn_mk]
    apply congrArg (HAdd.hAdd _)
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [sumU, noise, subFin_subFin, matTHom_apply]
  have h1 := tlaw_prod a (hX P rc i) (hU P rc i)
    (fun z : Fin P.k × Fin 256 → Coins P.eta1 × Coins P.eta2 =>
      ∑ τ, sumX P i τ.2 (matTHom (fun l => noise (rc l)) A τ) (z τ))
    (fun z : Fin P.k × Fin 256 → Coins P.eta1 × Coins P.eta2 =>
      ∑ τ, sumU P i τ.2 (matTHom (fun l => noise (rc l)) A τ) (z τ))
  have h2 := tlaw_pi a (fun τ => sumX P i τ.2 (matTHom (fun l => noise (rc l)) A τ))
    (fun τ => sumU P i τ.2 (matTHom (fun l => noise (rc l)) A τ))
  rw [← tlaw_equiv (restEquiv P i)]
  simp only [hXe, hUe]
  rw [h1, h2]
  exact congrArg (HMul.hMul _) (Finset.prod_congr rfl fun τ _ => tlaw_summand P a i τ.2 _)

open scoped Classical in
/-- **The twisted law of `p_i` for fixed `r`** (proof of Lemma 6): averaging over `A` and
Poisson summation give `(P_r)~_a = (H_r)~_a · Σ_{w ∈ H^⊥} Π_τ Φ_{w_τ, a}`, where `H` is the
image of `A ↦ Aᵀ r`. -/
theorem tlaw_pair (P : Params) (rc : Fin P.k → Noise P.eta1) (a : Zq) (i : Fin 256) :
    tlaw a (fun ω : MatCoins P × RestCoins P => noiseN P (kcOf P ω.1 ω.2) (ecOf P rc ω.2) i)
        (fun ω => vBar P (kcOf P ω.1 ω.2) (ecOf P rc ω.2) i)
      = tlaw a (hX P rc i) (hU P rc i)
        * ∑ w ∈ univ.filter (fun w : Fin P.k × Fin 256 → Zq =>
            ∀ h ∈ (matTHom (fun l => noise (rc l))).range, dotI w h = 0),
          ∏ τ, fhat (gLaw P a) (w τ) := by
  rw [tlaw_avg]
  simp only [tlaw_pair_fixedA]
  rw [← Finset.mul_sum, ← mul_smul_comm]
  have hav := avg_range (matTHom (fun l => noise (rc l)))
    (fun g : Fin P.k × Fin 256 → Zq => ∏ τ, gLaw P a (g τ))
  rw [hav]
  have hpo := poisson (matTHom (fun l => noise (rc l))).range (gLaw P a)
  exact congrArg (HMul.hMul _) (by convert hpo)

/-! ### Norm bounds -/

/-- A twisted law has norm at most `1`. -/
theorem l1_tlaw_le_one {Ω : Type*} [Fintype Ω] (a : Zq) (X : Ω → ℤ) (U : Ω → Zq) :
    l1 (tlaw a X U) ≤ 1 := by
  unfold tlaw
  refine (l1_sum_le _ _).trans ?_
  simp only [l1_single, norm_div, norm_ech, Complex.norm_natCast, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  by_cases h : Fintype.card Ω = 0
  · simp [h]
  · rw [mul_one_div_cancel (by exact_mod_cast h)]

/-- `‖F̂_w‖_1 ≤ 1` if every `‖F_x‖_1 ≤ 1`. -/
theorem l1_fhat_le_one (F : Zq → CZ) (hF : ∀ x, l1 (F x) ≤ 1) (w : Zq) : l1 (fhat F w) ≤ 1 := by
  unfold fhat
  rw [l1_smul]
  have hn : ‖(1 / 3329 : ℂ)‖ = 1 / 3329 := by
    rw [show (1 / 3329 : ℂ) = ((1 / 3329 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
  rw [hn]
  calc 1 / 3329 * l1 (∑ x : Zq, ech (-(w * x)) • F x)
      ≤ 1 / 3329 * ∑ x : Zq, l1 (ech (-(w * x)) • F x) := by
        gcongr
        exact l1_sum_le _ _
    _ ≤ 1 / 3329 * ∑ _x : Zq, (1 : ℝ) := by
        gcongr with x _
        rw [l1_smul, norm_ech, one_mul]
        exact hF x
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card]
        norm_num

theorem phiNorm_le_one (P : Params) (w a : Zq) : phiNorm P w a ≤ 1 :=
  l1_fhat_le_one _ (fun _ => l1_tlaw_le_one _ _ _) w

/-! ### The idealised model of Section 3.2 -/

theorem single_sum {ι : Type*} (s : Finset ι) (z : ℤ) (f : ι → ℂ) :
    ∑ x ∈ s, AddMonoidAlgebra.single z (f x) = AddMonoidAlgebra.single z (∑ x ∈ s, f x) :=
  (map_sum (AddMonoidAlgebra.singleAddHom z) f s).symm

/-- Twisted laws of index `0` do not depend on the second coordinate. -/
theorem tlaw_zero_indep {Ω : Type*} [Fintype Ω] (X : Ω → ℤ) (U U' : Ω → Zq) :
    tlaw 0 X U = tlaw 0 X U' := by
  simp [tlaw]

/-- A constant second coordinate `c` multiplies the twisted law by `ξ^(-a c)`. -/
theorem tlaw_const {Ω : Type*} [Fintype Ω] (a : Zq) (X : Ω → ℤ) (c : Zq) :
    tlaw a X (fun _ => c) = ech (-(a * c)) • tlaw a X (fun _ => 0) := by
  unfold tlaw
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_zero, neg_zero, ech_zero]
  congr 1
  ring

theorem fhat_zero (F : Zq → CZ) : fhat F 0 = (1 / 3329 : ℂ) • ∑ x, F x := by
  simp [fhat, ech_zero]

/-- The coins of the idealised model: a uniform `V`, then `(e, e_2)`, and for each `τ` a uniform
`x_τ` and the coins of summand `τ`. -/
abbrev ModelCoins (P : Params) :=
  Zq × (HCoins P × (Fin P.k × Fin 256 → Zq × SummandCoins P))

/-- First coordinate of the model pair: `h_i` plus the summands, with `g_τ` replaced by `x_τ`. -/
def modelX (P : Params) (rc : Fin P.k → Noise P.eta1) (i : Fin 256) (ω : ModelCoins P) : ℤ :=
  hX P rc i ω.2.1 + ∑ τ, sumX P i τ.2 (ω.2.2 τ).1 (ω.2.2 τ).2

/-- Second coordinate of the model pair: uniform and independent of the first one. -/
def modelU (P : Params) (ω : ModelCoins P) : Zq := ω.1

/-- The model has twisted law `0` for `a ≠ 0`: its second coordinate is uniform and independent. -/
theorem tlaw_model_ne_zero (P : Params) (rc : Fin P.k → Noise P.eta1) (i : Fin 256) (a : Zq)
    (ha : a ≠ 0) : tlaw a (modelX P rc i) (modelU P) = 0 := by
  rw [tlaw_avg]
  have hc : ∀ v : Zq, tlaw a (fun b => modelX P rc i (v, b)) (fun b => modelU P (v, b))
      = ech (-(a * v)) • tlaw a (fun b => modelX P rc i (0, b)) (fun _ => (0 : Zq)) :=
    fun v => tlaw_const a (fun b => modelX P rc i (0, b)) v
  rw [Finset.sum_congr rfl fun v _ => hc v, ← Finset.sum_smul]
  have h0 : ∑ v : Zq, ech (-(a * v)) = 0 := by
    rw [show (fun v : Zq => ech (-(a * v))) = fun v => ech ((-a) * v) by
        funext v; rw [neg_mul],
      sum_ech_mul, ite_eq_right (neg_ne_zero.2 ha)]
  rw [h0, zero_smul, smul_zero]

/-- A summand of the model, averaged over its uniform `x`: `Φ_{0,0}`. -/
theorem summand_avg (P : Params) (i j : Fin 256) :
    tlaw 0 (fun c : Zq × SummandCoins P => sumX P i j c.1 c.2) (fun _ => (0 : Zq))
      = fhat (gLaw P 0) 0 := by
  rw [tlaw_avg, fhat_zero, ZMod.card, Nat.cast_ofNat]
  refine congrArg (HSMul.hSMul _) (Finset.sum_congr rfl fun x _ => ?_)
  exact (tlaw_zero_indep _ _ _).trans (tlaw_summand P 0 i j x)

/-- Twisted law of a pair split as one coordinate plus a sum of independent summands. -/
theorem tlaw_split {Ω₁ Ω ι : Type*} [Fintype Ω₁] [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    [DecidableEq ι] (a : Zq) (X₁ : Ω₁ → ℤ) (U₁ : Ω₁ → Zq) (Y : ι → Ω → ℤ) (V : ι → Ω → Zq) :
    tlaw a (fun b : Ω₁ × (ι → Ω) => X₁ b.1 + ∑ t, Y t (b.2 t))
        (fun b => U₁ b.1 + ∑ t, V t (b.2 t))
      = tlaw a X₁ U₁ * ∏ t, tlaw a (Y t) (V t) := by
  rw [← tlaw_pi]
  exact tlaw_prod a X₁ U₁ (fun z : ι → Ω => ∑ t, Y t (z t)) (fun z : ι → Ω => ∑ t, V t (z t))

/-- The model at `a = 0`: the law of its first coordinate is `(H_r)~_0 · Π_τ Φ_{0,0}`. -/
theorem tlaw_model_zero (P : Params) (rc : Fin P.k → Noise P.eta1) (i : Fin 256) :
    tlaw 0 (modelX P rc i) (modelU P)
      = tlaw 0 (hX P rc i) (hU P rc i) * ∏ _τ : Fin P.k × Fin 256, fhat (gLaw P 0) 0 := by
  have hs := tlaw_split (0 : Zq) (hX P rc i) (hU P rc i)
    (fun (τ : Fin P.k × Fin 256) (c : Zq × SummandCoins P) => sumX P i τ.2 c.1 c.2)
    (fun (_ : Fin P.k × Fin 256) (_ : Zq × SummandCoins P) => (0 : Zq))
  rw [Finset.prod_congr rfl fun τ _ => summand_avg P i τ.2] at hs
  rw [tlaw_avg]
  have hv : ∀ v : Zq, tlaw 0 (fun b => modelX P rc i (v, b)) (fun b => modelU P (v, b))
      = tlaw 0 (hX P rc i) (hU P rc i) * ∏ _τ : Fin P.k × Fin 256, fhat (gLaw P 0) 0 := by
    intro v
    rw [← hs]
    exact tlaw_zero_indep _ _ _
  rw [Finset.sum_congr rfl fun v _ => hv v, Finset.sum_const, Finset.card_univ,
    ZMod.card, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    show (1 / ((3329 : ℕ) : ℂ)) * ((3329 : ℕ) : ℂ) = 1 by norm_num, one_smul]

/-! ### Lemma 6: the actual pair versus the model -/

open scoped Classical in
/-- `H^⊥`, with `H` the image of `A ↦ Aᵀ r`. -/
noncomputable def perpSet (P : Params) (rc : Fin P.k → Noise P.eta1) :
    Finset (Fin P.k × Fin 256 → Zq) :=
  univ.filter (fun w : Fin P.k × Fin 256 → Zq =>
    ∀ h ∈ (matTHom (fun l => noise (rc l))).range, dotI w h = 0)

theorem zero_mem_perpSet (P : Params) (rc : Fin P.k → Noise P.eta1) : 0 ∈ perpSet P rc := by
  simp [perpSet, dotI]

theorem tlaw_pair' (P : Params) (rc : Fin P.k → Noise P.eta1) (a : Zq) (i : Fin 256) :
    tlaw a (fun ω : MatCoins P × RestCoins P => noiseN P (kcOf P ω.1 ω.2) (ecOf P rc ω.2) i)
        (fun ω => vBar P (kcOf P ω.1 ω.2) (ecOf P rc ω.2) i)
      = tlaw a (hX P rc i) (hU P rc i) * ∑ w ∈ perpSet P rc, ∏ τ, fhat (gLaw P a) (w τ) :=
  tlaw_pair P rc a i

/-- Hamming weight of a family of coefficients. -/
def wtI {ι : Type*} [Fintype ι] (w : ι → Zq) : ℕ := (univ.filter fun τ => w τ ≠ 0).card

/-- `‖Π_τ Φ_{w_τ,a}‖_1 ≤ κ^wt(w)`. -/
theorem l1_F_le (P : Params) (κ : ℝ) (hκ : ∀ w a, w ≠ 0 → phiNorm P w a ≤ κ) (a : Zq)
    (w : Fin P.k × Fin 256 → Zq) : l1 (∏ τ, fhat (gLaw P a) (w τ)) ≤ κ ^ wtI w := by
  refine (l1_prod_le _ _).trans ?_
  calc ∏ τ, l1 (fhat (gLaw P a) (w τ))
      ≤ ∏ τ, κ ^ (if w τ ≠ 0 then 1 else 0) := by
        refine Finset.prod_le_prod₀ (fun _ _ => l1_nonneg _) fun τ _ => ?_
        by_cases h : w τ ≠ 0
        · rw [ite_eq_left h, pow_one]
          exact hκ _ a h
        · rw [ite_eq_right h, pow_zero]
          exact phiNorm_le_one P _ a
    _ = κ ^ wtI w := by rw [Finset.prod_pow_eq_pow_sum, wtI, Finset.card_filter]

/-- `‖Π_τ Φ_{0,a}‖_1 ≤ ρ̄_a^(kn)`. -/
theorem l1_F0_le (P : Params) (ρb : Zq → ℝ) (hρ : ∀ a, a ≠ 0 → rho P a ≤ ρb a) (a : Zq)
    (ha : a ≠ 0) :
    l1 (∏ _τ : Fin P.k × Fin 256, fhat (gLaw P a) 0) ≤ ρb a ^ (P.k * 256) := by
  refine (l1_prod_le _ _).trans ?_
  calc ∏ _τ : Fin P.k × Fin 256, l1 (fhat (gLaw P a) 0)
      ≤ ∏ _τ : Fin P.k × Fin 256, ρb a :=
        Finset.prod_le_prod₀ (fun _ _ => l1_nonneg _) (fun _ _ => hρ a ha)
    _ = ρb a ^ (P.k * 256) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin]

/-- The bound on the twisted laws in the proof of Lemma 6. -/
theorem lemma6_laws (P : Params) (κ : ℝ) (ρb : Zq → ℝ)
    (hκ : ∀ w a, w ≠ 0 → phiNorm P w a ≤ κ) (hρ : ∀ a, a ≠ 0 → rho P a ≤ ρb a)
    (s : Finset (Fin P.k × Fin 256 → Zq)) (hs : 0 ∈ s) (H : Zq → CZ)
    (hH : ∀ a, l1 (H a) ≤ 1) :
    ∑ a, l1 (H a * ∑ w ∈ s, ∏ τ, fhat (gLaw P a) (w τ)
        - if a = 0 then H 0 * ∏ _τ : Fin P.k × Fin 256, fhat (gLaw P 0) 0 else 0)
      ≤ ∑ a ∈ univ.filter (fun a : Zq => a ≠ 0), ρb a ^ (P.k * 256)
        + 3329 * ∑ w ∈ s.erase 0, κ ^ wtI w := by
  set K := ∑ w ∈ s.erase 0, κ ^ wtI w with hK
  have hR : ∀ a, l1 (∑ w ∈ s.erase 0, ∏ τ, fhat (gLaw P a) (w τ)) ≤ K :=
    fun a => (l1_sum_le _ _).trans (Finset.sum_le_sum fun w _ => l1_F_le P κ hκ a w)
  have hsplit : ∀ a, ∑ w ∈ s, ∏ τ, fhat (gLaw P a) (w τ)
      = ∏ _τ : Fin P.k × Fin 256, fhat (gLaw P a) 0
        + ∑ w ∈ s.erase 0, ∏ τ, fhat (gLaw P a) (w τ) :=
    fun a => (Finset.add_sum_erase s (fun w => ∏ τ, fhat (gLaw P a) (w τ)) hs).symm
  have h0 : l1 (H 0 * ∑ w ∈ s, ∏ τ, fhat (gLaw P 0) (w τ)
      - if (0 : Zq) = 0 then H 0 * ∏ _τ : Fin P.k × Fin 256, fhat (gLaw P 0) 0 else 0) ≤ K := by
    rw [ite_eq_left rfl, hsplit, mul_add, add_sub_cancel_left]
    exact (l1_mul_le _ _).trans ((mul_le_of_le_one_left (l1_nonneg _) (hH 0)).trans (hR 0))
  have hne : ∀ a ∈ univ.erase (0 : Zq), l1 (H a * ∑ w ∈ s, ∏ τ, fhat (gLaw P a) (w τ)
      - if a = 0 then H 0 * ∏ _τ : Fin P.k × Fin 256, fhat (gLaw P 0) 0 else 0)
        ≤ ρb a ^ (P.k * 256) + K := by
    intro a ha
    have ha' : a ≠ 0 := Finset.ne_of_mem_erase ha
    rw [ite_eq_right ha', sub_zero, hsplit]
    refine (l1_mul_le _ _).trans ((mul_le_of_le_one_left (l1_nonneg _) (hH a)).trans ?_)
    exact (l1_add_le _ _).trans (add_le_add (l1_F0_le P ρb hρ a ha') (hR a))
  rw [← Finset.add_sum_erase univ _ (mem_univ (0 : Zq))]
  calc _ ≤ K + ∑ a ∈ univ.erase (0 : Zq), (ρb a ^ (P.k * 256) + K) :=
        add_le_add h0 (Finset.sum_le_sum hne)
    _ = _ := by
        rw [Finset.filter_ne', Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card, nsmul_eq_mul]
        push_cast
        ring

/-- **Lemma 6** (for fixed `r`): replacing the actual pair `p_i` by the idealised model changes
the probability of any event by at most `½ Σ_{a≠0} ρ̄_a^(kn) + (q/2) Σ_{w ∈ H^⊥, w ≠ 0} κ^wt(w)`. -/
theorem lemma6 (P : Params) (κ : ℝ) (ρb : Zq → ℝ)
    (hκ : ∀ w a, w ≠ 0 → phiNorm P w a ≤ κ) (hρ : ∀ a, a ≠ 0 → rho P a ≤ ρb a)
    (rc : Fin P.k → Noise P.eta1) (i : Fin 256) (B : ℤ → Zq → Bool) :
    ((prob (MatCoins P × RestCoins P) fun ω =>
        B (noiseN P (kcOf P ω.1 ω.2) (ecOf P rc ω.2) i)
          (vBar P (kcOf P ω.1 ω.2) (ecOf P rc ω.2) i) = true : ℚ) : ℝ)
      - (prob (ModelCoins P) fun ω => B (modelX P rc i ω) (modelU P ω) = true : ℚ)
      ≤ (1 / 2) * ∑ a ∈ univ.filter (fun a : Zq => a ≠ 0), ρb a ^ (P.k * 256)
        + (3329 / 2) * ∑ w ∈ (perpSet P rc).erase 0, κ ^ wtI w := by
  refine (prob_sub_le B _ _ _ _).trans ?_
  have key : ∀ a : Zq,
      tlaw a (fun ω : MatCoins P × RestCoins P => noiseN P (kcOf P ω.1 ω.2) (ecOf P rc ω.2) i)
          (fun ω => vBar P (kcOf P ω.1 ω.2) (ecOf P rc ω.2) i)
        - tlaw a (modelX P rc i) (modelU P)
      = tlaw a (hX P rc i) (hU P rc i) * ∑ w ∈ perpSet P rc, ∏ τ, fhat (gLaw P a) (w τ)
        - if a = 0 then tlaw 0 (hX P rc i) (hU P rc i)
            * ∏ _τ : Fin P.k × Fin 256, fhat (gLaw P 0) 0 else 0 := by
    intro a
    rw [tlaw_pair']
    by_cases ha : a = 0
    · subst ha
      rw [tlaw_model_zero, ite_eq_left rfl]
    · rw [tlaw_model_ne_zero P rc i a ha, ite_eq_right ha]
  rw [Finset.sum_congr rfl fun a _ => congrArg l1 (key a)]
  have hl := lemma6_laws P κ ρb hκ hρ (perpSet P rc) (zero_mem_perpSet P rc)
    (fun a => tlaw a (hX P rc i) (hU P rc i)) (fun a => l1_tlaw_le_one _ _ _)
  linarith

end KyberCorrectness
