/-
  Lemma 8 (Chernoff bound for fixed `A` and `r`, paper Section 3.4).
-/
import Mathlib
import KyberCorrectness.Chernoff

namespace KyberCorrectness

open Finset

/-! ### The Chernoff bound (Section 3.4) -/

/-- `φ(α) = max_x E_e exp(α² η_1/4 · (e + c_du(e + x))²)`, written as the max over `x` of a
finite average. -/
noncomputable def phiChernoff (P : Params) (α : ℝ) : ℝ :=
  univ.sup' univ_nonempty fun x : Zq =>
    ∑ e ∈ Icc (-(P.eta2 : ℤ)) P.eta2,
      (cbdCount P.eta2 e : ℝ) / 4 ^ P.eta2 *
        Real.exp (α ^ 2 * P.eta1 / 4 * ((e + cerr P.du ((e + (x.val : ℤ)) % 3329).toNat : ℤ) : ℝ) ^ 2)

/-- The bound `2 exp(-α θ + α²/4 (η_1 T + η_2)) φ(α)^(kn)`, for one value of `α`. -/
noncomputable def chernoff (P : Params) (α : ℝ) (T : ℕ) : ℝ :=
  2 * Real.exp (-α * theta P + α ^ 2 / 4 * (P.eta1 * T + P.eta2)) * phiChernoff P α ^ (P.k * 256)

/-- `‖r‖²` for `r ← B_η1^k`. -/
def normSqR (P : Params) (r : Fin P.k → Noise P.eta1) : ℕ :=
  (∑ l, ∑ i, cbd (r l i) ^ 2).toNat

theorem phiChernoff_nonneg (P : Params) (α : ℝ) : 0 ≤ phiChernoff P α := by
  unfold phiChernoff
  refine Finset.le_sup'_of_le _ (mem_univ 0) (Finset.sum_nonneg fun e _ => ?_)
  positivity


/-! ### Lemma 8 -/

theorem avg_prod_swap {α β : Type*} [Fintype α] [Fintype β] (F : α × β → ℝ) :
    avg (α × β) F = avg β (fun b => avg α (fun a => F (a, b))) := by
  simp only [avg]
  rw [Fintype.sum_prod_type_right, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div]
  ring

theorem avg_const_mul {Ω : Type*} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    avg Ω (fun ω => c * f ω) = c * avg Ω f := by
  simp only [avg]
  rw [← Finset.mul_sum]
  ring

/-- `j ↦ (i - j) mod n` as a permutation. -/
def subFinEquiv (i : Fin 256) : Fin 256 ≃ Fin 256 :=
  ⟨subFin i, subFin i, subFin_subFin i, subFin_subFin i⟩

theorem subSign_sq (i j : Fin 256) : ((subSign i j : ℤ) : ℝ) ^ 2 = 1 := by
  unfold subSign
  split_ifs <;> norm_num

/-- `E[exp(Σ_{l,j} a_{l,j} B_{l, π(j)})] ≤ exp(η/4 Σ a²)`. -/
theorem avg_exp_linear2 (η k : ℕ) (π : Fin 256 ≃ Fin 256) (a : Fin k → Fin 256 → ℝ) :
    avg (Fin k → Fin 256 → Coins η) (fun x => Real.exp (∑ l, ∑ j, a l j * cbd (x l (π j))))
      ≤ Real.exp (η / 4 * ∑ l, ∑ j, a l j ^ 2) := by
  rw [avg_equiv (Equiv.curry (Fin k) (Fin 256) (Coins η))]
  have h : ∀ x : Fin k × Fin 256 → Coins η,
      (∑ l, ∑ j, a l j * (cbd ((Equiv.curry (Fin k) (Fin 256) (Coins η) x) l (π j)) : ℝ))
        = ∑ τ, a τ.1 (π.symm τ.2) * cbd (x τ) := by
    intro x
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Equiv.sum_comp π (fun m => a l (π.symm m) * (cbd (x (l, m)) : ℝ))]
    simp only [Equiv.symm_apply_apply, Equiv.curry_apply, Function.curry_apply]
  have h2 : ∑ τ : Fin k × Fin 256, a τ.1 (π.symm τ.2) ^ 2 = ∑ l, ∑ j, a l j ^ 2 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun l _ => Equiv.sum_comp π.symm (fun j => a l j ^ 2)
  calc _ = avg (Fin k × Fin 256 → Coins η)
        (fun x => Real.exp (∑ τ, a τ.1 (π.symm τ.2) * cbd (x τ))) := by
        refine congrArg (avg _) (funext fun x => ?_)
        rw [h x]
    _ ≤ _ := (avg_exp_linear η _).trans (le_of_eq (by rw [h2]))

/-- `g = Aᵀ r`. -/
def gT (P : Params) (A : MatCoins P) (rc : Fin P.k → Noise P.eta1) : Fin P.k → Rq :=
  matTVec A (fun l => noise (rc l))

/-- One coefficient of `e_u = e_1 + c_du(g + e_1)`, as a function of the coins of `e_1`. -/
def uCoef (P : Params) (A : MatCoins P) (rc : Fin P.k → Noise P.eta1) (l : Fin P.k)
    (j : Fin 256) (c : Coins P.eta2) : ℝ :=
  ((cbd c + cerr P.du ((gT P A rc l j + ((cbd c : ℤ) : Zq)).val) : ℤ) : ℝ)

theorem noiseN_real (P : Params) (A : MatCoins P) (rc : Fin P.k → Noise P.eta1) (i : Fin 256)
    (ρ : RestCoins P) :
    ((noiseN P (kcOf P A ρ) (ecOf P rc ρ) i : ℤ) : ℝ)
      = (∑ l, ∑ j, ((subSign i j : ℤ) : ℝ) * cbd (rc l j) * cbd (ρ.2.1 l (subFin i j)))
        + cbd (ρ.2.2.2 i)
        - ∑ l, ∑ j, ((subSign i j : ℤ) : ℝ) * uCoef P A rc l j (ρ.2.2.1 l j)
            * cbd (ρ.1 l (subFin i j)) := by
  rw [noiseN_expand, innerZ_apply_eq]
  simp only [noiseZ, uCoef, gT, noise]
  push_cast
  refine congrArg₂ HSub.hSub (congrArg₂ HAdd.hAdd ?_ rfl) ?_
  · exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring

theorem normSqR_real (P : Params) (rc : Fin P.k → Noise P.eta1) :
    (normSqR P rc : ℝ) = ((∑ l, ∑ i, cbd (rc l i) ^ 2 : ℤ) : ℝ) := by
  unfold normSqR
  have h0 : 0 ≤ ∑ l, ∑ i, cbd (rc l i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]

/-- The summand of `φ`. -/
noncomputable def phiTerm (P : Params) (α : ℝ) (x : Zq) (e : ℤ) : ℝ :=
  Real.exp (α ^ 2 * P.eta1 / 4 * ((e + cerr P.du ((e + (x.val : ℤ)) % 3329).toNat : ℤ) : ℝ) ^ 2)

theorem avg_u_le (P : Params) (A : MatCoins P) (rc : Fin P.k → Noise P.eta1) (l : Fin P.k)
    (j : Fin 256) (α : ℝ) :
    avg (Coins P.eta2) (fun c => Real.exp (α ^ 2 * P.eta1 / 4 * uCoef P A rc l j c ^ 2))
      ≤ phiChernoff P α := by
  have h : (fun c : Coins P.eta2 => Real.exp (α ^ 2 * P.eta1 / 4 * uCoef P A rc l j c ^ 2))
      = fun c => phiTerm P α (gT P A rc l j) (cbd c) := by
    funext c
    simp only [uCoef, phiTerm, val_add_intCast]
  rw [h, avg_cbd P.eta2 (phiTerm P α (gT P A rc l j))]
  exact Finset.le_sup' (fun x : Zq => ∑ e ∈ Icc (-(P.eta2 : ℤ)) P.eta2,
    (cbdCount P.eta2 e : ℝ) / 4 ^ P.eta2 * phiTerm P α x e) (mem_univ _)

theorem avg_e1_le (P : Params) (A : MatCoins P) (rc : Fin P.k → Noise P.eta1) (α : ℝ) :
    avg (Fin P.k → Noise P.eta2) (fun e1 => Real.exp (∑ l, ∑ j,
        α ^ 2 * P.eta1 / 4 * uCoef P A rc l j (e1 l j) ^ 2))
      ≤ phiChernoff P α ^ (P.k * 256) := by
  have h : (fun e1 : Fin P.k → Noise P.eta2 => Real.exp (∑ l, ∑ j,
        α ^ 2 * P.eta1 / 4 * uCoef P A rc l j (e1 l j) ^ 2))
      = fun e1 => ∏ l, (fun l (y : Noise P.eta2) => ∏ j, (fun j (c : Coins P.eta2) =>
          Real.exp (α ^ 2 * P.eta1 / 4 * uCoef P A rc l j c ^ 2)) j (y j)) l (e1 l) := by
    funext e1
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun l _ => Real.exp_sum _ _
  rw [h, avg_pi (fun l (y : Noise P.eta2) => ∏ j, (fun j (c : Coins P.eta2) =>
      Real.exp (α ^ 2 * P.eta1 / 4 * uCoef P A rc l j c ^ 2)) j (y j))]
  rw [Finset.prod_congr rfl fun l _ => avg_pi (fun j (c : Coins P.eta2) =>
      Real.exp (α ^ 2 * P.eta1 / 4 * uCoef P A rc l j c ^ 2))]
  refine (Finset.prod_le_prod₀
    (fun l _ => Finset.prod_nonneg fun j _ => avg_nonneg fun _ => (Real.exp_pos _).le)
    fun l _ => Finset.prod_le_prod₀ (fun j _ => avg_nonneg fun _ => (Real.exp_pos _).le)
      fun j _ => avg_u_le P A rc l j α).trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fin, ← pow_mul, mul_comm]

theorem avg_s_le (P : Params) (A : MatCoins P) (rc : Fin P.k → Noise P.eta1) (i : Fin 256)
    (α β : ℝ) (hβ : β ^ 2 = α ^ 2) (e1 : Fin P.k → Noise P.eta2) :
    avg (Fin P.k → Noise P.eta1) (fun s => Real.exp (-β * ∑ l, ∑ j,
        ((subSign i j : ℤ) : ℝ) * uCoef P A rc l j (e1 l j) * cbd (s l (subFin i j))))
      ≤ Real.exp (∑ l, ∑ j, α ^ 2 * P.eta1 / 4 * uCoef P A rc l j (e1 l j) ^ 2) := by
  have h : ∀ s : Fin P.k → Noise P.eta1, -β * ∑ l, ∑ j,
      ((subSign i j : ℤ) : ℝ) * uCoef P A rc l j (e1 l j) * cbd (s l (subFin i j))
      = ∑ l, ∑ j, (-β * ((subSign i j : ℤ) : ℝ) * uCoef P A rc l j (e1 l j))
          * cbd (s l (subFinEquiv i j)) := by
    intro s
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    show _ = _ * (cbd (s l (subFin i j)) : ℝ)
    ring
  refine (avg_mono fun s => le_of_eq (congrArg Real.exp (h s))).trans ?_
  refine (avg_exp_linear2 P.eta1 P.k (subFinEquiv i) _).trans (le_of_eq ?_)
  refine congrArg Real.exp ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow, mul_pow, neg_sq, subSign_sq, hβ]
  ring

theorem avg_lin_le (P : Params) (rc : Fin P.k → Noise P.eta1) (i : Fin 256) (β : ℝ) :
    avg (Fin P.k → Noise P.eta1) (fun e => Real.exp (β * ∑ l, ∑ j,
        ((subSign i j : ℤ) : ℝ) * cbd (rc l j) * cbd (e l (subFin i j))))
      ≤ Real.exp (P.eta1 * β ^ 2 / 4 * normSqR P rc) := by
  have h : ∀ e : Fin P.k → Noise P.eta1, β * ∑ l, ∑ j,
      ((subSign i j : ℤ) : ℝ) * cbd (rc l j) * cbd (e l (subFin i j))
      = ∑ l, ∑ j, (β * ((subSign i j : ℤ) : ℝ) * cbd (rc l j))
          * cbd (e l (subFinEquiv i j)) := by
    intro e
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    show _ = _ * (cbd (e l (subFin i j)) : ℝ)
    ring
  refine (avg_mono fun e => le_of_eq (congrArg Real.exp (h e))).trans ?_
  refine (avg_exp_linear2 P.eta1 P.k (subFinEquiv i) _).trans (le_of_eq ?_)
  rw [normSqR_real]
  simp only [Int.cast_sum, Int.cast_pow]
  refine congrArg Real.exp ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow, mul_pow, subSign_sq]
  ring

theorem avg_e2_le (P : Params) (i : Fin 256) (β : ℝ) :
    avg (Noise P.eta2) (fun e2 => Real.exp (β * cbd (e2 i)))
      ≤ Real.exp (P.eta2 * β ^ 2 / 4) := by
  have h := avg_exp_linear (ι := Fin 256) P.eta2 (fun t => if t = i then β else 0)
  have h1 : ∀ x : Fin 256 → Coins P.eta2,
      ∑ t, (if t = i then β else 0) * (cbd (x t) : ℝ) = β * cbd (x i) := by
    intro x
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (fun h => absurd (mem_univ i) h)]
    simp
  have h2 : ∑ t : Fin 256, (if t = i then β else 0) ^ 2 = β ^ 2 := by
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (fun h => absurd (mem_univ i) h)]
    simp
  calc avg (Noise P.eta2) (fun e2 => Real.exp (β * cbd (e2 i)))
      = avg (Fin 256 → Coins P.eta2)
          (fun x => Real.exp (∑ t, (if t = i then β else 0) * cbd (x t))) := by
        refine congrArg (avg _) (funext fun x => ?_)
        rw [h1]
    _ ≤ _ := h
    _ = Real.exp (P.eta2 * β ^ 2 / 4) := by
        rw [h2]
        ring_nf

/-- The moment generating function of `N_i`, for fixed `A` and `r`. -/
theorem mgf_le (P : Params) (A : MatCoins P) (rc : Fin P.k → Noise P.eta1) (i : Fin 256)
    (α β : ℝ) (hβ : β ^ 2 = α ^ 2) :
    avg (RestCoins P) (fun ρ => Real.exp (β * (noiseN P (kcOf P A ρ) (ecOf P rc ρ) i : ℝ)))
      ≤ Real.exp (β ^ 2 / 4 * (P.eta1 * normSqR P rc + P.eta2))
        * phiChernoff P α ^ (P.k * 256) := by
  rw [avg_prod_swap]
  have hpt : ∀ r : (Fin P.k → Noise P.eta1) × (Fin P.k → Noise P.eta2) × Noise P.eta2,
      avg (Fin P.k → Noise P.eta1)
        (fun s => Real.exp (β * (noiseN P (kcOf P A (s, r)) (ecOf P rc (s, r)) i : ℝ)))
      ≤ Real.exp (β * ∑ l, ∑ j, ((subSign i j : ℤ) : ℝ) * cbd (rc l j) * cbd (r.1 l (subFin i j)))
        * (Real.exp (∑ l, ∑ j, α ^ 2 * P.eta1 / 4 * uCoef P A rc l j (r.2.1 l j) ^ 2)
          * Real.exp (β * cbd (r.2.2 i))) := by
    intro r
    have hfun : (fun s : Fin P.k → Noise P.eta1 =>
        Real.exp (β * (noiseN P (kcOf P A (s, r)) (ecOf P rc (s, r)) i : ℝ)))
        = fun s => (Real.exp (β * ∑ l, ∑ j, ((subSign i j : ℤ) : ℝ) * cbd (rc l j)
              * cbd (r.1 l (subFin i j))) * Real.exp (β * cbd (r.2.2 i)))
            * Real.exp (-β * ∑ l, ∑ j, ((subSign i j : ℤ) : ℝ) * uCoef P A rc l j (r.2.1 l j)
              * cbd (s l (subFin i j))) := by
      funext s
      rw [noiseN_real]
      dsimp only
      rw [← Real.exp_add, ← Real.exp_add]
      refine congrArg Real.exp ?_
      ring
    rw [hfun, avg_const_mul]
    calc _ ≤ (Real.exp (β * ∑ l, ∑ j, ((subSign i j : ℤ) : ℝ) * cbd (rc l j)
              * cbd (r.1 l (subFin i j))) * Real.exp (β * cbd (r.2.2 i)))
            * Real.exp (∑ l, ∑ j, α ^ 2 * P.eta1 / 4 * uCoef P A rc l j (r.2.1 l j) ^ 2) :=
          mul_le_mul_of_nonneg_left (avg_s_le P A rc i α β hβ r.2.1) (by positivity)
      _ = _ := by ring
  refine (avg_mono hpt).trans ?_
  rw [avg_mul (fun e : Fin P.k → Noise P.eta1 => Real.exp (β * ∑ l, ∑ j,
      ((subSign i j : ℤ) : ℝ) * cbd (rc l j) * cbd (e l (subFin i j))))
    (fun q : (Fin P.k → Noise P.eta2) × Noise P.eta2 =>
      Real.exp (∑ l, ∑ j, α ^ 2 * P.eta1 / 4 * uCoef P A rc l j (q.1 l j) ^ 2)
        * Real.exp (β * cbd (q.2 i))),
    avg_mul (fun e1 : Fin P.k → Noise P.eta2 =>
      Real.exp (∑ l, ∑ j, α ^ 2 * P.eta1 / 4 * uCoef P A rc l j (e1 l j) ^ 2))
    (fun e2 : Noise P.eta2 => Real.exp (β * cbd (e2 i)))]
  have hφ := pow_nonneg (phiChernoff_nonneg P α) (P.k * 256)
  calc _ ≤ Real.exp (P.eta1 * β ^ 2 / 4 * normSqR P rc)
        * (phiChernoff P α ^ (P.k * 256) * Real.exp (P.eta2 * β ^ 2 / 4)) :=
        mul_le_mul (avg_lin_le P rc i β)
          (mul_le_mul (avg_e1_le P A rc α) (avg_e2_le P i β)
            (avg_nonneg fun _ => (Real.exp_pos _).le) hφ)
          (mul_nonneg (avg_nonneg fun _ => (Real.exp_pos _).le)
            (avg_nonneg fun _ => (Real.exp_pos _).le))
          (Real.exp_pos _).le
    _ = _ := by
        rw [show β ^ 2 / 4 * (P.eta1 * normSqR P rc + P.eta2)
            = P.eta1 * β ^ 2 / 4 * normSqR P rc + P.eta2 * β ^ 2 / 4 by ring, Real.exp_add]
        ring

/-- **Lemma 8** (Chernoff bound for fixed `A` and `r`). -/
theorem lemma8 (P : Params) (A : MatCoins P) (rc : Fin P.k → Noise P.eta1) (i : Fin 256)
    (α : ℝ) (hα : 0 < α) :
    (prob (RestCoins P) (fun ρ => ((theta P : ℕ) : ℤ) ≤ |noiseN P (kcOf P A ρ) (ecOf P rc ρ) i|)
      : ℝ) ≤ chernoff P α (normSqR P rc) := by
  have hu := prob_le_sum
    (fun ρ : RestCoins P => ((theta P : ℕ) : ℤ) ≤ |noiseN P (kcOf P A ρ) (ecOf P rc ρ) i|)
    (fun (b : Bool) (ρ : RestCoins P) => (theta P : ℝ)
      ≤ (if b then (1 : ℝ) else -1) * (noiseN P (kcOf P A ρ) (ecOf P rc ρ) i : ℝ))
    (fun ρ h => by
      have h' : (theta P : ℝ) ≤ |(noiseN P (kcOf P A ρ) (ecOf P rc ρ) i : ℝ)| := by
        exact_mod_cast h
      rcases le_abs.1 h' with h1 | h1
      · exact ⟨true, by rw [ite_eq_left rfl, one_mul]; exact h1⟩
      · exact ⟨false, by rw [ite_eq_right Bool.false_ne_true, neg_one_mul]; exact h1⟩)
  have hb : ∀ b : Bool, (prob (RestCoins P) (fun ρ => (theta P : ℝ)
      ≤ (if b then (1 : ℝ) else -1) * (noiseN P (kcOf P A ρ) (ecOf P rc ρ) i : ℝ)) : ℝ)
      ≤ Real.exp (-α * theta P) * (Real.exp (α ^ 2 / 4 * (P.eta1 * normSqR P rc + P.eta2))
          * phiChernoff P α ^ (P.k * 256)) := by
    intro b
    have hβ : (α * (if b then (1 : ℝ) else -1)) ^ 2 = α ^ 2 := by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg, neg_sq]
    have hm := mgf_le P A rc i α (α * (if b then (1 : ℝ) else -1)) hβ
    rw [hβ] at hm
    refine (prob_le_avg_exp _ (theta P : ℝ) α hα.le _ (fun ρ h => h)).trans ?_
    have hf : (fun ρ : RestCoins P => Real.exp (α * ((if b then (1 : ℝ) else -1)
        * (noiseN P (kcOf P A ρ) (ecOf P rc ρ) i : ℝ) - theta P)))
        = fun ρ => Real.exp (-α * theta P) * Real.exp ((α * (if b then (1 : ℝ) else -1))
          * (noiseN P (kcOf P A ρ) (ecOf P rc ρ) i : ℝ)) := by
      funext ρ
      rw [← Real.exp_add]
      refine congrArg Real.exp ?_
      ring
    rw [hf, avg_const_mul]
    exact mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
  calc _ ≤ ∑ b : Bool, (prob (RestCoins P) (fun ρ => (theta P : ℝ)
        ≤ (if b then (1 : ℝ) else -1) * (noiseN P (kcOf P A ρ) (ecOf P rc ρ) i : ℝ)) : ℝ) := by
        exact_mod_cast hu
    _ ≤ ∑ _b : Bool, Real.exp (-α * theta P) * (Real.exp (α ^ 2 / 4
          * (P.eta1 * normSqR P rc + P.eta2)) * phiChernoff P α ^ (P.k * 256)) :=
        Finset.sum_le_sum fun b _ => hb b
    _ = chernoff P α (normSqR P rc) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
        unfold chernoff
        rw [Real.exp_add]
        push_cast
        ring

end KyberCorrectness
