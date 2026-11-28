/-
  The Fourier constants `ρ_a = ‖Φ_{0,a}‖_1` (paper, Section 4.1).

  Part A: the structure of `Φ_{0,a}`. Grouping the terms by the coin of `s` and by the value
  `y` of the compression error,
      `ρ_a ≤ Σ_{c₁} 4^(-η₁) min(1, Σ_y |f_y(a s)|)`,   `f_y(t) = q⁻¹ Σ_{x : c_du(x) = y} ξ^(-t x)`.
-/
import Mathlib
import KyberCorrectness.Kappa
import KyberCorrectness.EpsBridge2

namespace KyberCorrectness

namespace Rho

open Finset Kappa

/-- `f_y(t) = q⁻¹ Σ_{x : c_du(x) = y} ξ^(-t x)`. -/
noncomputable def fq (P : Params) (y : ℤ) (t : Zq) : ℂ :=
  (1 / 3329 : ℂ) * ∑ x ∈ univ.filter (fun x : Zq => cerr P.du x.val = y), ech (-(t * x))

/-- The values of `c_du`. -/
def Ys (P : Params) : Finset ℤ := univ.image fun x : Zq => cerr P.du x.val

/-- The part of `Φ_{0,a}` with a fixed coin `c₁` for `s`. -/
noncomputable def phiS (P : Params) (a : Zq) (c1 : Coins P.eta1) : CZ :=
  ∑ x : Zq, ∑ c2 : Coins P.eta2,
    AddMonoidAlgebra.single (Zf P (x, (c1, c2))) (coef P 0 a (x, (c1, c2)))

theorem fhat_eq_phiS (P : Params) (a : Zq) :
    fhat (gLaw P a) 0 = ∑ c1, phiS P a c1 := by
  rw [fhat_eq]
  unfold phiS
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem rho_le_sum (P : Params) (a : Zq) : rho P a ≤ ∑ c1, l1 (phiS P a c1) := by
  unfold rho phiNorm
  rw [fhat_eq_phiS]
  exact l1_sum_le _ _

theorem cardN (P : Params) :
    (Fintype.card (SummandCoins P) : ℝ) = 4 ^ P.eta1 * 4 ^ P.eta2 := by
  rw [Fintype.card_prod, card_coins, card_coins]
  push_cast
  ring

/-- The trivial bound. -/
theorem l1_phiS_le_one (P : Params) (a : Zq) (c1 : Coins P.eta1) :
    l1 (phiS P a c1) ≤ 1 / 4 ^ P.eta1 := by
  unfold phiS
  refine (l1_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun x _ => l1_sum_le _ _).trans (le_of_eq ?_)
  simp only [l1_single, norm_coef, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cardN,
    card_coins, ZMod.card]
  have h1 : (4 : ℝ) ^ P.eta1 ≠ 0 := by positivity
  have h2 : (4 : ℝ) ^ P.eta2 ≠ 0 := by positivity
  push_cast
  field_simp

/-- Regrouping one `c₂`-slice by the value of the compression error. -/
theorem inner_eq (P : Params) (a : Zq) (c1 : Coins P.eta1) (c2 : Coins P.eta2) :
    ∑ x : Zq, AddMonoidAlgebra.single (Zf P (x, (c1, c2))) (coef P 0 a (x, (c1, c2)))
      = ∑ y ∈ Ys P, AddMonoidAlgebra.single (-cbd c1 * (cbd c2 + y))
          (ech (a * (((cbd c1 : ℤ) : Zq) * ((cbd c2 : ℤ) : Zq)))
            / (Fintype.card (SummandCoins P) : ℂ) * fq P y (a * ((cbd c1 : ℤ) : Zq))) := by
  set s : Zq := ((cbd c1 : ℤ) : Zq) with hs
  set e : Zq := ((cbd c2 : ℤ) : Zq) with he
  set N : ℂ := (Fintype.card (SummandCoins P) : ℂ) with hN
  set G : Zq → CZ := fun x' => AddMonoidAlgebra.single (-cbd c1 * (cbd c2 + cerr P.du x'.val))
    ((1 / 3329 : ℂ) * (ech (a * (s * e)) * ech (-(a * (s * x'))) / N)) with hG
  have h1 : ∀ x : Zq, AddMonoidAlgebra.single (Zf P (x, (c1, c2))) (coef P 0 a (x, (c1, c2)))
      = G (x + e) := by
    intro x
    rw [Zf_eq]
    simp only [hG, yP]
    unfold coef
    have hx : ech (-(0 * x)) * (ech (-(a * (s * x))) / N)
        = ech (a * (s * e)) * ech (-(a * (s * (x + e)))) / N := by
      rw [zero_mul, neg_zero, ech_zero, one_mul, ← ech_add]
      refine congrArg (fun v => ech v / N) ?_
      ring
    rw [hx]
  rw [Finset.sum_congr rfl fun x _ => h1 x,
    Fintype.sum_equiv (Equiv.addRight e) (fun x => G (x + e)) G (fun x => rfl)]
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := Ys P)
    (g := fun x : Zq => cerr P.du x.val) (fun x _ => Finset.mem_image_of_mem _ (mem_univ x)) G]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h2 : ∀ x' ∈ univ.filter (fun x : Zq => cerr P.du x.val = y),
      G x' = AddMonoidAlgebra.single (-cbd c1 * (cbd c2 + y))
        ((1 / 3329 : ℂ) * (ech (a * (s * e)) * ech (-(a * (s * x'))) / N)) := by
    intro x' hx'
    rw [Finset.mem_filter] at hx'
    simp only [hG, hx'.2]
  rw [Finset.sum_congr rfl h2, single_sum]
  refine congrArg (AddMonoidAlgebra.single (-cbd c1 * (cbd c2 + y))) ?_
  unfold fq
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  ring_nf

theorem norm_fac (P : Params) (v : Zq) :
    ‖ech v / (Fintype.card (SummandCoins P) : ℂ)‖ = 1 / (Fintype.card (SummandCoins P) : ℝ) := by
  rw [norm_div, norm_ech, Complex.norm_natCast]

/-- The bound through the compression error. -/
theorem l1_phiS_le (P : Params) (a : Zq) (c1 : Coins P.eta1) :
    l1 (phiS P a c1) ≤ 1 / 4 ^ P.eta1 * ∑ y ∈ Ys P, ‖fq P y (a * ((cbd c1 : ℤ) : Zq))‖ := by
  unfold phiS
  rw [Finset.sum_comm]
  refine (l1_sum_le _ _).trans ?_
  have hc : ∀ c2 : Coins P.eta2, l1 (∑ x : Zq, AddMonoidAlgebra.single (Zf P (x, (c1, c2)))
      (coef P 0 a (x, (c1, c2))))
      ≤ 1 / (Fintype.card (SummandCoins P) : ℝ)
        * ∑ y ∈ Ys P, ‖fq P y (a * ((cbd c1 : ℤ) : Zq))‖ := by
    intro c2
    rw [inner_eq]
    refine (l1_sum_le _ _).trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [l1_single, norm_mul, norm_fac]
  refine (Finset.sum_le_sum fun c2 _ => hc c2).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, card_coins, nsmul_eq_mul, cardN]
  have h1 : (4 : ℝ) ^ P.eta1 ≠ 0 := by positivity
  have h2 : (4 : ℝ) ^ P.eta2 ≠ 0 := by positivity
  push_cast
  field_simp

/-- **Part A.** -/
theorem rho_le (P : Params) (a : Zq) :
    rho P a ≤ ∑ c1 : Coins P.eta1, 1 / 4 ^ P.eta1
      * min 1 (∑ y ∈ Ys P, ‖fq P y (a * ((cbd c1 : ℤ) : Zq))‖) := by
  refine (rho_le_sum P a).trans (Finset.sum_le_sum fun c1 _ => ?_)
  rw [mul_min_of_nonneg _ _ (by positivity), mul_one]
  exact le_min (l1_phiS_le_one P a c1) (l1_phiS_le P a c1)

/-! ### Part B: geometric sums -/

theorem cast_cenZ (a : Zq) : ((cenZ a : ℤ) : Zq) = a := by
  unfold cenZ
  rw [cen_cast, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem abs_cenZ_le : ∀ a : Zq, |cenZ a| ≤ 1664 := by decide +kernel

theorem geom (v A : Zq) (L : ℕ) :
    (∑ k ∈ range L, ech (v * (A + (k : Zq)))) * (1 - ech v) = ech (v * A) - ech (v * (A + L)) := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have h : ech (v * (A + (n : Zq))) * ech v = ech (v * (A + ((n + 1 : ℕ) : Zq))) := by
      rw [← ech_add]
      refine congrArg ech ?_
      push_cast
      ring
    rw [mul_sub, mul_one, h]
    push_cast
    ring

theorem norm_geom_le_L (v A : Zq) (L : ℕ) :
    ‖∑ k ∈ range L, ech (v * (A + (k : Zq)))‖ ≤ L := by
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  simp [norm_ech]

theorem norm_one_sub_ech (v : Zq) : 4 * |(cenZ v : ℝ)| / 3329 ≤ ‖1 - ech v‖ := by
  set c : ℝ := (cenZ v : ℝ) with hc
  set θ : ℝ := 2 * Real.pi * c / 3329 with hθ
  have he : ech v = Complex.exp ((θ : ℂ) * Complex.I) := by
    conv_lhs => rw [← cast_cenZ v]
    rw [ech_intCast, xi]
    refine congrArg Complex.exp ?_
    rw [hθ, hc]
    push_cast
    ring
  have hn : ‖1 - ech v‖ ^ 2 = (1 - Real.cos θ) ^ 2 + Real.sin θ ^ 2 := by
    rw [he, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  set x : ℝ := Real.pi * c / 3329 with hx
  have hθx : θ = 2 * x := by rw [hθ, hx]; ring
  have hcos : Real.cos θ = 1 - 2 * Real.sin x ^ 2 := by
    rw [hθx, Real.cos_two_mul]
    have := Real.sin_sq_add_cos_sq x
    linarith
  have hsin : Real.sin θ ^ 2 = 4 * Real.sin x ^ 2 * (1 - Real.sin x ^ 2) := by
    rw [hθx, Real.sin_two_mul]
    have := Real.sin_sq_add_cos_sq x
    have hc2 : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linarith
    rw [mul_pow, mul_pow, hc2]
    ring
  have hn2 : ‖1 - ech v‖ ^ 2 = 4 * Real.sin x ^ 2 := by
    rw [hn, hcos, hsin]
    ring
  -- `|sin x| ≥ 2|x|/π`
  have hcb : |c| ≤ 1664 := by
    rw [hc]
    exact_mod_cast abs_cenZ_le v
  have hxa : |x| ≤ Real.pi / 2 := by
    rw [hx, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 3329),
      div_le_iff₀ (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hcb Real.pi_pos.le, Real.pi_pos]
  have hj : 2 / Real.pi * |x| ≤ |Real.sin x| := by
    rcases le_or_gt 0 x with h0 | h0
    · rw [abs_of_nonneg h0] at hxa ⊢
      have := Real.mul_le_sin h0 hxa
      exact this.trans (le_abs_self _)
    · rw [abs_of_neg h0] at hxa ⊢
      have := Real.mul_le_sin (by linarith : 0 ≤ -x) hxa
      rw [Real.sin_neg] at this
      exact this.trans (neg_le_abs _)
  have hxc : 2 / Real.pi * |x| = 2 * |c| / 3329 := by
    rw [hx, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 3329)]
    field_simp
  rw [hxc] at hj
  have hm0 : 0 ≤ 4 * |c| / 3329 := by positivity
  have hsq : (4 * |c| / 3329) ^ 2 ≤ ‖1 - ech v‖ ^ 2 := by
    rw [hn2]
    have h1 : 0 ≤ 2 * |c| / 3329 := by positivity
    have h2 := pow_le_pow_left₀ h1 hj 2
    rw [sq_abs] at h2
    nlinarith
  by_contra hlt
  push Not at hlt
  nlinarith [norm_nonneg (1 - ech v), hsq, hlt]

theorem norm_geom_le (v A : Zq) (L : ℕ) (hv : cenZ v ≠ 0) :
    ‖∑ k ∈ range L, ech (v * (A + (k : Zq)))‖ ≤ 3329 / (2 * |(cenZ v : ℝ)|) := by
  have hc : 0 < |(cenZ v : ℝ)| := by
    rw [abs_pos]
    exact_mod_cast hv
  have hlow := norm_one_sub_ech v
  have hpos : 0 < ‖1 - ech v‖ := lt_of_lt_of_le (by positivity) hlow
  have hg := geom v A L
  have h2 : ‖(∑ k ∈ range L, ech (v * (A + (k : Zq)))) * (1 - ech v)‖ ≤ 2 := by
    rw [hg]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_ech, norm_ech]
    norm_num
  rw [norm_mul] at h2
  rw [le_div_iff₀ (by positivity)]
  have h3 : ‖∑ k ∈ range L, ech (v * (A + (k : Zq)))‖ * (4 * |(cenZ v : ℝ)| / 3329) ≤ 2 :=
    (mul_le_mul_of_nonneg_left hlow (norm_nonneg _)).trans h2
  nlinarith

/-- The bound `min(L, q / (2|u|))`. -/
noncomputable def gb (L : ℕ) (u : Zq) : ℝ :=
  if cenZ u = 0 then (L : ℝ) else min (L : ℝ) (3329 / (2 * |(cenZ u : ℝ)|))

theorem norm_geom_le_gb (v A : Zq) (L : ℕ) :
    ‖∑ k ∈ range L, ech (v * (A + (k : Zq)))‖ ≤ gb L v := by
  unfold gb
  split_ifs with h
  · exact norm_geom_le_L v A L
  · exact le_min (norm_geom_le_L v A L) (norm_geom_le v A L h)

/-! ### Part C: the sets `{x : c_du(x) = y}` are intervals in the `2^du x` coordinate -/

theorem cen_small (z : ℤ) (h1 : -1664 ≤ z) (h2 : z ≤ 1664) : cenZ ((z : ℤ) : Zq) = z := by
  unfold cenZ cen
  rw [ZMod.val_intCast]
  simp only [q]
  push_cast
  split_ifs with h <;> omega

theorem sum_interval (du : ℕ) (g : Zq) (hg : (2 ^ du : Zq) * g = 1) (y A : ℤ) (L : ℕ)
    (hA : -1664 ≤ A) (hAL : A + L ≤ 1665)
    (H : ∀ x : Zq, cerr du x.val = y ↔
      A ≤ cenZ ((2 ^ du : Zq) * x) ∧ cenZ ((2 ^ du : Zq) * x) < A + L)
    (F : Zq → ℂ) :
    ∑ x ∈ univ.filter (fun x : Zq => cerr du x.val = y), F x
      = ∑ k ∈ range L, F (g * ((A : Zq) + (k : Zq))) := by
  have hcen : ∀ k ∈ range L, cenZ ((2 ^ du : Zq) * (g * ((A : Zq) + (k : Zq)))) = A + k := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [← mul_assoc, hg, one_mul, show (A : Zq) + (k : Zq) = (((A + k : ℤ)) : Zq) by simp]
    exact cen_small _ (by omega) (by omega)
  refine Finset.sum_nbij' (fun x => (cenZ ((2 ^ du : Zq) * x) - A).toNat)
    (fun k => g * ((A : Zq) + (k : Zq))) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx
    have := (H x).1 hx.2
    rw [Finset.mem_range]
    omega
  · intro k hk
    rw [Finset.mem_filter]
    refine ⟨mem_univ _, (H _).2 ?_⟩
    rw [hcen k hk]
    rw [Finset.mem_range] at hk
    omega
  · intro x hx
    rw [Finset.mem_filter] at hx
    have := (H x).1 hx.2
    have e : (((cenZ ((2 ^ du : Zq) * x) - A).toNat : ℕ) : ℤ) = cenZ ((2 ^ du : Zq) * x) - A := by
      omega
    have e2 : (A : Zq) + (((cenZ ((2 ^ du : Zq) * x) - A).toNat : ℕ) : Zq)
        = (((cenZ ((2 ^ du : Zq) * x) : ℤ)) : Zq) := by
      rw [show ((((cenZ ((2 ^ du : Zq) * x) - A).toNat : ℕ)) : Zq)
          = ((((cenZ ((2 ^ du : Zq) * x) - A).toNat : ℕ) : ℤ) : Zq) from (Int.cast_natCast _).symm, e]
      push_cast
      ring
    rw [e2, cast_cenZ, ← mul_assoc, mul_comm g, hg, one_mul]
  · intro k hk
    rw [hcen k hk]
    omega
  · intro x hx
    rw [Finset.mem_filter] at hx
    have := (H x).1 hx.2
    have e : (((cenZ ((2 ^ du : Zq) * x) - A).toNat : ℕ) : ℤ) = cenZ ((2 ^ du : Zq) * x) - A := by
      omega
    have e2 : (A : Zq) + (((cenZ ((2 ^ du : Zq) * x) - A).toNat : ℕ) : Zq)
        = (((cenZ ((2 ^ du : Zq) * x) : ℤ)) : Zq) := by
      rw [show ((((cenZ ((2 ^ du : Zq) * x) - A).toNat : ℕ)) : Zq)
          = ((((cenZ ((2 ^ du : Zq) * x) - A).toNat : ℕ) : ℤ) : Zq) from (Int.cast_natCast _).symm, e]
      push_cast
      ring
    rw [e2, cast_cenZ, ← mul_assoc, mul_comm g, hg, one_mul]

/-- `|f_y(t)| ≤ q⁻¹ min(L, q / (2|t g|))` on an interval. -/
theorem norm_fq_le (P : Params) (g : Zq) (hg : (2 ^ P.du : Zq) * g = 1) (y A : ℤ) (L : ℕ)
    (hA : -1664 ≤ A) (hAL : A + L ≤ 1665)
    (H : ∀ x : Zq, cerr P.du x.val = y ↔
      A ≤ cenZ ((2 ^ P.du : Zq) * x) ∧ cenZ ((2 ^ P.du : Zq) * x) < A + L) (t : Zq) :
    ‖fq P y t‖ ≤ 1 / 3329 * gb L (-(t * g)) := by
  unfold fq
  rw [sum_interval P.du g hg y A L hA hAL H, norm_mul, Kappa.norm_q]
  refine mul_le_mul_of_nonneg_left (Eq.trans_le ?_ (norm_geom_le_gb (-(t * g)) A L))
    (by norm_num)
  refine congrArg norm (Finset.sum_congr rfl fun k _ => congrArg ech ?_)
  ring

/-! ### Part D: the crude bound as a rational number -/

/-- `min(L, q / (2|u|))`, in `ℚ`. -/
def gbQ (L : ℕ) (u : Zq) : ℚ :=
  if cenZ u = 0 then (L : ℚ) else min (L : ℚ) (3329 / (2 * |(cenZ u : ℚ)|))

theorem gb_eq (L : ℕ) (u : Zq) : gb L u = (gbQ L u : ℝ) := by
  unfold gb gbQ
  split_ifs <;> push_cast <;> simp

theorem gbQ_neg (L : ℕ) (u : Zq) : gbQ L (-u) = gbQ L u := by
  unfold gbQ
  rw [cenZ_neg]
  push_cast
  simp [abs_neg]

/-- A table of intervals: entries `(y, A, L)`. -/
def Valid (P : Params) (T : List (ℤ × ℤ × ℕ)) : Prop :=
  ∀ e ∈ T, -1664 ≤ e.2.1 ∧ e.2.1 + e.2.2 ≤ 1665 ∧ ∀ x : Zq, cerr P.du x.val = e.1 ↔
    (e.2.1 ≤ cenZ ((2 ^ P.du : Zq) * x) ∧ cenZ ((2 ^ P.du : Zq) * x) < e.2.1 + e.2.2)

theorem sum_Ys_le (P : Params) (g : Zq) (hg : (2 ^ P.du : Zq) * g = 1) (T : List (ℤ × ℤ × ℕ))
    (hY : Ys P = (T.map Prod.fst).toFinset) (hnd : (T.map Prod.fst).Nodup) (hT : Valid P T)
    (t : Zq) :
    ∑ y ∈ Ys P, ‖fq P y t‖ ≤ 1 / 3329 * (T.map fun e => (gbQ e.2.2 (t * g) : ℝ)).sum := by
  rw [hY, List.sum_toFinset _ hnd, List.map_map, ← List.sum_map_mul_left]
  refine List.sum_le_sum fun e he => ?_
  obtain ⟨h1, h2, h3⟩ := hT e he
  simp only [Function.comp]
  rw [← gbQ_neg, ← gb_eq]
  exact norm_fq_le P g hg e.1 e.2.1 e.2.2 h1 h2 h3 t

/-- The crude bound on `ρ_a`, as a function of `b = a 2^(-du)`. -/
def crude (P : Params) (T : List (ℤ × ℤ × ℕ)) (b : Zq) : ℚ :=
  ∑ s ∈ Icc (-(P.eta1 : ℤ)) P.eta1, (cbdCount P.eta1 s : ℚ) / 4 ^ P.eta1
    * min 1 (1 / 3329 * (T.map fun e => gbQ e.2.2 (b * (s : Zq))).sum)

theorem sum_coins_fiber {η : ℕ} (G : ℤ → ℝ) :
    ∑ c : Coins η, G (cbd c) = ∑ s ∈ Icc (-(η : ℤ)) η, (cbdCount η s : ℝ) * G s := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := Icc (-(η : ℤ)) η) (g := cbd)
    (fun c _ => Eps.cbd_mem c)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.1 hc).2], Finset.sum_const,
    card_cbd_eq, nsmul_eq_mul]

/-- **The crude bound.** -/
theorem rho_le_crude (P : Params) (g : Zq) (hg : (2 ^ P.du : Zq) * g = 1) (T : List (ℤ × ℤ × ℕ))
    (hY : Ys P = (T.map Prod.fst).toFinset) (hnd : (T.map Prod.fst).Nodup) (hT : Valid P T)
    (a : Zq) : rho P a ≤ (crude P T (a * g) : ℝ) := by
  refine (rho_le P a).trans ?_
  have h1 : ∀ c1 : Coins P.eta1, 1 / 4 ^ P.eta1
      * min 1 (∑ y ∈ Ys P, ‖fq P y (a * ((cbd c1 : ℤ) : Zq))‖)
      ≤ (fun s : ℤ => 1 / 4 ^ P.eta1 * min 1 (1 / 3329 * (T.map fun e =>
          (gbQ e.2.2 (a * g * (s : Zq)) : ℝ)).sum)) (cbd c1) := by
    intro c1
    refine mul_le_mul_of_nonneg_left (min_le_min_left _ ?_) (by positivity)
    have := sum_Ys_le P g hg T hY hnd hT (a * ((cbd c1 : ℤ) : Zq))
    rw [show a * ((cbd c1 : ℤ) : Zq) * g = a * g * ((cbd c1 : ℤ) : Zq) by ring] at this
    exact this
  refine (Finset.sum_le_sum fun c1 _ => h1 c1).trans (le_of_eq ?_)
  refine (sum_coins_fiber (η := P.eta1) (fun s : ℤ => 1 / 4 ^ P.eta1 * min 1 (1 / 3329 *
    (T.map fun e => (gbQ e.2.2 (a * g * (s : Zq)) : ℝ)).sum))).trans ?_
  unfold crude
  rw [Rat.cast_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hl := map_list_sum (Rat.castHom ℝ) (T.map fun e => gbQ e.2.2 (a * g * (s : Zq)))
  rw [List.map_map] at hl
  simp only [Rat.coe_castHom, Function.comp_def] at hl
  rw [Rat.cast_mul, Rat.cast_div, Rat.cast_min, Rat.cast_mul, hl]
  push_cast
  ring

end Rho

end KyberCorrectness
