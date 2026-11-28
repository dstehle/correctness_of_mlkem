/-
  Lemma 7 (zero slots, first claim) and facts about the finite probability model.
-/
import Mathlib
import KyberCorrectness.Weights

namespace KyberCorrectness

open Finset

/-- `P(S) = Pr_{y ← B_η1}[y ∈ I'_{S^c}]`: the probability that `y ∈ R'_q` vanishes at the slots
of `S`. -/
def probZero (P : Params) (S : Finset (Fin 128)) : ℚ :=
  prob (Fin 128 → Coins P.eta1) fun y =>
    ∀ j ∈ S, slotVal' (fun t => ((cbd (y t) : ℤ) : Zq)) j = 0


/-! ### Two facts about the probability model -/

/-- Union bound: if `E` implies that some `F i` holds, then `Pr[E] ≤ Σ_i Pr[F i]`. -/
theorem prob_le_sum {Ω ι : Type*} [Fintype Ω] [Fintype ι] (E : Ω → Prop) [DecidablePred E]
    (F : ι → Ω → Prop) [∀ i, DecidablePred (F i)] (h : ∀ ω, E ω → ∃ i, F i ω) :
    prob Ω E ≤ ∑ i, prob Ω (F i) := by
  classical
  unfold prob
  rw [← Finset.sum_div]
  gcongr
  have h1 : univ.filter E ⊆ univ.biUnion (fun i => univ.filter (F i)) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    obtain ⟨i, hi⟩ := h ω hω
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i, hi⟩
  have h2 := (Finset.card_le_card h1).trans Finset.card_biUnion_le
  exact_mod_cast h2

/-- A probability over a pair of independent coins is the average, over the first coin, of the
probability over the second one. -/
theorem prob_prod {α β : Type*} [Fintype α] [Fintype β] (F : α → β → Bool) :
    prob (α × β) (fun ω => F ω.1 ω.2 = true)
      = (∑ a, prob β (fun b => F a b = true)) / (Fintype.card α : ℚ) := by
  unfold prob
  have hc : (((univ : Finset (α × β)).filter fun ω => F ω.1 ω.2 = true).card : ℚ)
      = ∑ a, (((univ : Finset β).filter fun b => F a b = true).card : ℚ) := by
    simp only [Finset.card_filter]
    push_cast
    rw [Fintype.sum_prod_type]
  rw [hc, Fintype.card_prod, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  push_cast
  ring

/-! ### More facts about the probability model -/

theorem prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] : 0 ≤ prob Ω E := by
  unfold prob
  positivity

theorem prob_le_one {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] : prob Ω E ≤ 1 := by
  unfold prob
  rcases (Fintype.card Ω).eq_zero_or_pos with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast Finset.card_le_univ _

theorem prob_mono {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) [DecidablePred E] [DecidablePred F]
    (h : ∀ ω, E ω → F ω) : prob Ω E ≤ prob Ω F := by
  unfold prob
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Finset.card_le_card fun ω hω => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact h ω hω

theorem prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω' ≃ Ω) (E : Ω → Prop)
    [DecidablePred E] : prob Ω E = prob Ω' (fun ω => E (e ω)) := by
  unfold prob
  have hc : (univ.filter E).card = (univ.filter fun ω => E (e ω)).card := by
    rw [Finset.card_filter, Finset.card_filter]
    exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
  rw [hc, Fintype.card_congr e.symm]

/-- `prob_prod` for a `Prop`-valued event. -/
theorem prob_prod' {α β : Type*} [Fintype α] [Fintype β] (F : α → β → Prop)
    [∀ a b, Decidable (F a b)] :
    prob (α × β) (fun ω => F ω.1 ω.2)
      = (∑ a, prob β (fun b => F a b)) / (Fintype.card α : ℚ) := by
  unfold prob
  have hc : (((univ : Finset (α × β)).filter fun ω => F ω.1 ω.2).card : ℚ)
      = ∑ a, (((univ : Finset β).filter fun b => F a b).card : ℚ) := by
    simp only [Finset.card_filter]
    push_cast
    rw [Fintype.sum_prod_type]
  rw [hc, Fintype.card_prod, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  push_cast
  ring


theorem prob_congr {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) [DecidablePred E] [DecidablePred F]
    (h : ∀ ω, E ω ↔ F ω) : prob Ω E = prob Ω F :=
  le_antisymm (prob_mono _ _ fun ω => (h ω).1) (prob_mono _ _ fun ω => (h ω).2)

/-- Independent components: `Pr[∀ l, E(f_l)] = Pr[E]^k`. -/
theorem prob_pi_forall {Ω : Type*} [Fintype Ω] (k : ℕ) (E : Ω → Prop) [DecidablePred E] :
    prob (Fin k → Ω) (fun f => ∀ l, E (f l)) = prob Ω E ^ k := by
  unfold prob
  have hf : (univ.filter fun f : Fin k → Ω => ∀ l, E (f l))
      = Fintype.piFinset fun _ => univ.filter E := by
    ext f
    simp [Fintype.mem_piFinset]
  rw [hf, Fintype.card_piFinset_const, Fintype.card_fun, Fintype.card_fin]
  push_cast
  rw [div_pow]

/-- Independent coordinates: `Pr[E(ω₁) ∧ F(ω₂)] = Pr[E] Pr[F]`. -/
theorem prob_prod_and {α β : Type*} [Fintype α] [Fintype β] (E : α → Prop) (F : β → Prop)
    [DecidablePred E] [DecidablePred F] :
    prob (α × β) (fun ω => E ω.1 ∧ F ω.2) = prob α E * prob β F := by
  unfold prob
  have hf : (univ.filter fun ω : α × β => E ω.1 ∧ F ω.2) = (univ.filter E) ×ˢ (univ.filter F) := by
    ext ω
    simp
  rw [hf, Finset.card_product, Fintype.card_prod]
  push_cast
  rw [mul_div_mul_comm]

/-- Union bound over a finite set of indices. -/
theorem prob_le_sum_finset {Ω ι : Type*} [Fintype Ω] (s : Finset ι) (E : Ω → Prop)
    [DecidablePred E] (F : ι → Ω → Prop) [∀ i, DecidablePred (F i)]
    (h : ∀ ω, E ω → ∃ i ∈ s, F i ω) : prob Ω E ≤ ∑ i ∈ s, prob Ω (F i) := by
  classical
  unfold prob
  rw [← Finset.sum_div]
  gcongr
  have h1 : univ.filter E ⊆ s.biUnion (fun i => univ.filter (F i)) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    obtain ⟨i, hi, hF⟩ := h ω hω
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i, hi, hF⟩
  have h2 := (Finset.card_le_card h1).trans Finset.card_biUnion_le
  exact_mod_cast h2

/-- A probability as an average of indicators. -/
theorem sum_ite_div_card {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    (∑ ω, (if E ω then (1 : ℝ) else 0)) / (Fintype.card Ω : ℝ) = (prob Ω E : ℝ) := by
  unfold prob
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-! ### Even and odd parts of a noise sample -/

def noiseEven {η : ℕ} (x : Noise η) : Fin 128 → Coins η :=
  fun t => x ⟨2 * (t : ℕ), by have := t.isLt; omega⟩

def noiseOdd {η : ℕ} (x : Noise η) : Fin 128 → Coins η :=
  fun t => x ⟨2 * (t : ℕ) + 1, by have := t.isLt; omega⟩

def noiseJoin {η : ℕ} (y z : Fin 128 → Coins η) : Noise η := fun i =>
  if h : (i : ℕ) % 2 = 0 then y ⟨i / 2, by have := i.isLt; omega⟩
  else z ⟨i / 2, by have := i.isLt; omega⟩

theorem noiseEven_join {η : ℕ} (y z : Fin 128 → Coins η) : noiseEven (noiseJoin y z) = y := by
  funext t
  have := t.isLt
  show noiseJoin y z ⟨2 * (t : ℕ), by omega⟩ = y t
  unfold noiseJoin
  rw [dite_eq_left (by show 2 * (t : ℕ) % 2 = 0; omega)]
  exact congrArg y (Fin.ext (by show 2 * (t : ℕ) / 2 = t; omega))

theorem noiseOdd_join {η : ℕ} (y z : Fin 128 → Coins η) : noiseOdd (noiseJoin y z) = z := by
  funext t
  have := t.isLt
  show noiseJoin y z ⟨2 * (t : ℕ) + 1, by omega⟩ = z t
  unfold noiseJoin
  rw [dite_eq_right (by show ¬ ((2 * (t : ℕ) + 1) % 2 = 0); omega)]
  exact congrArg z (Fin.ext (by show (2 * (t : ℕ) + 1) / 2 = t; omega))

theorem noiseJoin_split {η : ℕ} (x : Noise η) : noiseJoin (noiseEven x) (noiseOdd x) = x := by
  funext i
  have := i.isLt
  unfold noiseJoin
  split_ifs with h
  · exact congrArg x (Fin.ext (by show 2 * ((i : ℕ) / 2) = i; omega))
  · exact congrArg x (Fin.ext (by show 2 * ((i : ℕ) / 2) + 1 = i; omega))

/-- `Noise η ≃ (even part, odd part)`. -/
def noiseSplit (η : ℕ) : Noise η ≃ (Fin 128 → Coins η) × (Fin 128 → Coins η) where
  toFun x := (noiseEven x, noiseOdd x)
  invFun p := noiseJoin p.1 p.2
  left_inv := noiseJoin_split
  right_inv _ := Prod.ext (noiseEven_join _ _) (noiseOdd_join _ _)

theorem slotVal_eq_zero_iff (x : Rq) (j : Fin 128) :
    slotVal x j = 0 ↔ slotVal' (evenPart x) j = 0 ∧ slotVal' (oddPart x) j = 0 := by
  unfold slotVal
  exact Prod.mk_eq_zero

/-! ### Lemma 7, first claim -/

/-- The event defining `P(S)`. -/
abbrev zeroEv (η : ℕ) (S : Finset (Fin 128)) (y : Fin 128 → Coins η) : Prop :=
  ∀ j ∈ S, slotVal' (fun t => ((cbd (y t) : ℤ) : Zq)) j = 0

theorem probZero_eq (P : Params) (S : Finset (Fin 128)) :
    probZero P S = prob (Fin 128 → Coins P.eta1) (zeroEv P.eta1 S) :=
  prob_congr _ _ fun _ => Iff.rfl

theorem probZero_nonneg (P : Params) (S : Finset (Fin 128)) : 0 ≤ probZero P S :=
  prob_nonneg _

/-- **Lemma 7**, first claim: `Pr_r[S ⊆ Z(r)] = P(S)^(2k)`. -/
theorem lemma7 (P : Params) (S : Finset (Fin 128)) :
    prob (Fin P.k → Noise P.eta1) (fun rc => S ⊆ zeroSlots (fun l => noise (rc l)))
      = probZero P S ^ (2 * P.k) := by
  have h1 : ∀ rc : Fin P.k → Noise P.eta1, S ⊆ zeroSlots (fun l => noise (rc l))
      ↔ ∀ l, (zeroEv P.eta1 S (noiseEven (rc l)) ∧ zeroEv P.eta1 S (noiseOdd (rc l))) := by
    intro rc
    simp only [Finset.subset_iff, zeroSlots, Finset.mem_filter, Finset.mem_univ, true_and,
      slotVal_eq_zero_iff]
    constructor
    · intro h l
      exact ⟨fun j hj => (h hj l).1, fun j hj => (h hj l).2⟩
    · intro h j hj l
      exact ⟨(h l).1 j hj, (h l).2 j hj⟩
  have h2 : prob (Noise P.eta1)
      (fun x => zeroEv P.eta1 S (noiseEven x) ∧ zeroEv P.eta1 S (noiseOdd x))
        = probZero P S ^ 2 := by
    have h3 : ∀ p : (Fin 128 → Coins P.eta1) × (Fin 128 → Coins P.eta1),
        (zeroEv P.eta1 S (noiseEven ((noiseSplit P.eta1).symm p))
          ∧ zeroEv P.eta1 S (noiseOdd ((noiseSplit P.eta1).symm p)))
        ↔ (zeroEv P.eta1 S p.1 ∧ zeroEv P.eta1 S p.2) := fun p => by
      rw [show (noiseSplit P.eta1).symm p = noiseJoin p.1 p.2 from rfl, noiseEven_join,
        noiseOdd_join]
    rw [prob_equiv (noiseSplit P.eta1).symm, prob_congr _ _ h3, prob_prod_and, sq, probZero_eq]
  have h4 := prob_pi_forall P.k
    (fun x : Noise P.eta1 => zeroEv P.eta1 S (noiseEven x) ∧ zeroEv P.eta1 S (noiseOdd x))
  rw [prob_congr _ _ h1, h4, h2, ← pow_mul, mul_comm]

/-! ### Bounded noise -/

theorem cbd_abs_le {η : ℕ} (c : Coins η) : |cbd c| ≤ η := by
  unfold cbd
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |(((c i).1.toNat : ℤ) - ((c i).2.toNat : ℤ))| ≤ ∑ _i : Fin η, (1 : ℤ) :=
        Finset.sum_le_sum fun i _ => by
          cases (c i).1 <;> cases (c i).2 <;> simp
    _ = η := by simp

end KyberCorrectness
