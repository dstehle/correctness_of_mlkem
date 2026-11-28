/-
  The pair `p_i`, Lemma 2 (decryption noise), Equation (3) and the idealised failure probability
  `ε^ideal` (paper, Sections 2.2 and 3.1). Theorem 1 itself is in `Theorem1.lean`.

-/
import Mathlib
import KyberCorrectness.KPKE

namespace KyberCorrectness

open Finset

/-! ### The pair `p_i = (N_i, v̄_i)` (Section 2.2, Equation (2)) -/

/-- The negacyclic product in `Z[X]/(X^256 + 1)`, without reduction modulo `q`. -/
def negaMulZ (a b : Fin 256 → ℤ) : Fin 256 → ℤ := fun i =>
  ∑ j : Fin 256, ∑ l : Fin 256,
    if (j : ℕ) + l = i then a j * b l
    else if (j : ℕ) + l = i + 256 then -(a j * b l) else 0

/-- `aᵀ b` in `R = Z[X]/(X^256 + 1)`. -/
def innerZ {k : ℕ} (a b : Fin k → Fin 256 → ℤ) : Fin 256 → ℤ := ∑ i, negaMulZ (a i) (b i)

/-- A polynomial with centred binomial coefficients, as an element of `R`. -/
def noiseZ {η : ℕ} (x : Noise η) : Fin 256 → ℤ := fun i => cbd (x i)

/-- `u = Aᵀ r + e_1`, before compression. -/
def uOf (P : Params) (kc : KeyCoins P) (ec : EncCoins P) : Fin P.k → Rq :=
  matTVec kc.1 (fun i => noise (ec.1 i)) + (fun i => noise (ec.2.1 i))

/-- The compression error `c_u = c_du(u)`, in `R`. -/
def cuZ (P : Params) (kc : KeyCoins P) (ec : EncCoins P) : Fin P.k → Fin 256 → ℤ :=
  fun l t => cerr P.du ((uOf P kc ec) l t).val

/-- The compression error `c_u`, reduced modulo `q`. -/
def cuR (P : Params) (kc : KeyCoins P) (ec : EncCoins P) : Fin P.k → Rq :=
  fun l t => ((cuZ P kc ec l t : ℤ) : Zq)

/-- The decryption noise without the compression error of `v`:
`N = eᵀ r + e_2 - sᵀ (e_1 + c_u)`, computed in `R` (Equation (2)). -/
def noiseN (P : Params) (kc : KeyCoins P) (ec : EncCoins P) : Fin 256 → ℤ :=
  innerZ (fun l => noiseZ (kc.2.2 l)) (fun l => noiseZ (ec.1 l)) + noiseZ ec.2.2
    - innerZ (fun l => noiseZ (kc.2.1 l)) (fun l => noiseZ (ec.2.1 l) + cuZ P kc ec l)

/-- `v̄ = tᵀ r + e_2`, so that `v = μ + v̄` (Equation (2)). -/
def vBar (P : Params) (kc : KeyCoins P) (ec : EncCoins P) : Rq :=
  innerR (keyGen P kc).1.2 (fun i => noise (ec.1 i)) + noise ec.2.2

/-- `v' - sᵀ u'`, computed by `Dec` on an honest ciphertext. -/
def decW (P : Params) (m : Msg) (kc : KeyCoins P) (ec : EncCoins P) : Rq :=
  decompressPoly P.dv (enc P (keyGen P kc).1 m ec).2
    - innerR (keyGen P kc).2 (fun l => decompressPoly P.du ((enc P (keyGen P kc).1 m ec).1 l))

/-! ### Algebra of `aᵀ b` -/

theorem innerR_add_left {k : ℕ} (a a' b : Fin k → Rq) :
    innerR (a + a') b = innerR a b + innerR a' b := by
  unfold innerR
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => negaMul_add_left _ _ _

theorem innerR_add_right {k : ℕ} (a b b' : Fin k → Rq) :
    innerR a (b + b') = innerR a b + innerR a b' := by
  unfold innerR
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => negaMul_add_right _ _ _

/-- `(A s)ᵀ r = sᵀ (Aᵀ r)`. -/
theorem innerR_matVec {k : ℕ} (A : Fin k → Fin k → Rq) (s r : Fin k → Rq) :
    innerR (matVec A s) r = innerR s (matTVec A r) := by
  unfold innerR matVec matTVec
  simp only [negaMul_sum_left, negaMul_sum_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [negaMul_comm (A i j) (s j), negaMul_assoc]

/-! ### Reduction modulo `q` -/

theorem cast_negaMulZ (a b : Fin 256 → ℤ) (i : Fin 256) :
    ((negaMulZ a b i : ℤ) : Zq)
      = negaMul (fun t => ((a t : ℤ) : Zq)) (fun t => ((b t : ℤ) : Zq)) i := by
  simp only [negaMulZ, negaMul, Int.cast_sum, Int.cast_ite, Int.cast_mul, Int.cast_neg,
    Int.cast_zero]

theorem cast_innerZ {k : ℕ} (a b : Fin k → Fin 256 → ℤ) (i : Fin 256) :
    ((innerZ a b i : ℤ) : Zq)
      = innerR (fun l t => ((a l t : ℤ) : Zq)) (fun l t => ((b l t : ℤ) : Zq)) i := by
  simp only [innerZ, innerR, Finset.sum_apply, Int.cast_sum, cast_negaMulZ]

/-! ### Compression errors -/

/-- The centred representative is congruent to its argument. -/
theorem cen_cast (z : ℤ) : ((cen z : ℤ) : Zq) = (z : Zq) := by
  rw [ZMod.intCast_eq_intCast_iff]
  unfold Int.ModEq
  simp only [cen, q]
  split_ifs <;> omega

/-- `Decompress_d(Compress_d(x)) = x + c_d(x)` in `Z_q`. -/
theorem decompress_compress (d : ℕ) (x : Zq) :
    ((decompress d (compress d x.val) : ℕ) : Zq) = x + ((cerr d x.val : ℤ) : Zq) := by
  unfold cerr
  rw [cen_cast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
  ring

theorem decompressPoly_compressPoly (d : ℕ) (x : Rq) :
    decompressPoly d (compressPoly d x) = x + fun i => ((cerr d (x i).val : ℤ) : Zq) := by
  funext i
  exact decompress_compress d (x i)

/-- `c_d` only depends on its argument modulo `q`. -/
theorem cerr_mod (d x : ℕ) : cerr d (x % q) = cerr d x := by
  unfold cerr
  have hc : compress d (x % q) = compress d x := by unfold compress; rw [Nat.mod_mod]
  rw [hc]
  have h : ((decompress d (compress d x) : ℤ) - ((x % q : ℕ) : ℤ)) % (q : ℤ)
      = ((decompress d (compress d x) : ℤ) - (x : ℤ)) % (q : ℤ) := by
    simp only [q]; omega
  simp only [cen, h]

theorem val_1665 : (1665 : Zq).val = 1665 := rfl

/-- The compression error of `v = v̄ + μ` only depends on `v̄` and on the message bit. -/
theorem cerr_add_msg (d : ℕ) (x : Zq) (bit : Bool) :
    cerr d (x + (if bit then 1665 else 0)).val = cerr d (1665 * bit.toNat + x.val) := by
  rw [← cerr_mod d (1665 * bit.toNat + x.val), ZMod.val_add]
  congr 1
  cases bit <;> simp [q, val_1665]
  omega

theorem encode_bit (bit : Bool) :
    (if bit then (1665 : Zq) else 0) = ((1665 * (bit.toNat : ℤ) : ℤ) : Zq) := by
  cases bit <;> simp

/-- Lemma 3, in the form used below. -/
theorem decode_spec (b : ℕ) (hb : b < 2) (y : ℤ) (hy : inD b y = true) :
    compress 1 ((1665 * (b : ℤ) + y) % (q : ℤ)).toNat = b := by
  have h := decode
  unfold decodeOK at h
  have hrange : -832 ≤ y ∧ y ≤ 832 := by
    unfold inD at hy
    split_ifs at hy <;> simp at hy <;> omega
  rw [List.all_eq_true] at h
  have hb' : b ∈ [0, 1] := by interval_cases b <;> simp
  have h2 := h b hb'
  rw [List.all_eq_true] at h2
  have h0 : (((y + 832).toNat : ℕ) : ℤ) = y + 832 := Int.toNat_of_nonneg (by omega)
  have h3 := h2 (y + 832).toNat (by rw [List.mem_range]; omega)
  have hy' : (((y + 832).toNat : ℕ) : ℤ) - 832 = y := by omega
  rw [hy'] at h3
  simpa [hy] using h3

/-! ### Lemma 2 and Equation (3) -/

/-- **Lemma 2** (decryption noise): `v' - sᵀ u' = μ + N + c_dv(v)` in `R_q`. -/
theorem decrypt_identity (P : Params) (m : Msg) (kc : KeyCoins P) (ec : EncCoins P) :
    decW P m kc ec = encodeMsg m + (fun i => ((noiseN P kc ec i : ℤ) : Zq))
      + (fun i => ((cerr P.dv ((vBar P kc ec + encodeMsg m) i).val : ℤ) : Zq)) := by
  -- the compression error of `v`
  have hv : decompressPoly P.dv (enc P (keyGen P kc).1 m ec).2
      = vBar P kc ec + encodeMsg m
        + (fun i => ((cerr P.dv ((vBar P kc ec + encodeMsg m) i).val : ℤ) : Zq)) :=
    decompressPoly_compressPoly P.dv (vBar P kc ec + encodeMsg m)
  -- the compression error of `u`
  have hu : (fun l => decompressPoly P.du ((enc P (keyGen P kc).1 m ec).1 l))
      = matTVec kc.1 (fun l => noise (ec.1 l))
        + (fun l => noise (ec.2.1 l) + cuR P kc ec l) := by
    funext l
    rw [show (enc P (keyGen P kc).1 m ec).1 l = compressPoly P.du (uOf P kc ec l) from rfl,
      decompressPoly_compressPoly]
    simp only [uOf, Pi.add_apply]
    exact add_assoc _ _ _
  -- `v̄ = sᵀ (Aᵀ r) + eᵀ r + e_2`
  have hvb : vBar P kc ec
      = innerR (fun l => noise (kc.2.1 l)) (matTVec kc.1 (fun l => noise (ec.1 l)))
        + innerR (fun l => noise (kc.2.2 l)) (fun l => noise (ec.1 l)) + noise ec.2.2 := by
    rw [show vBar P kc ec = innerR (matVec kc.1 (fun l => noise (kc.2.1 l))
        + (fun l => noise (kc.2.2 l))) (fun l => noise (ec.1 l)) + noise ec.2.2 from rfl,
      innerR_add_left, innerR_matVec]
  -- `N mod q = eᵀ r + e_2 - sᵀ (e_1 + c_u)`
  have hN : (fun i => ((noiseN P kc ec i : ℤ) : Zq))
      = innerR (fun l => noise (kc.2.2 l)) (fun l => noise (ec.1 l)) + noise ec.2.2
        - innerR (fun l => noise (kc.2.1 l)) (fun l => noise (ec.2.1 l) + cuR P kc ec l) := by
    funext i
    simp only [noiseN, Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub, cast_innerZ]
    rfl
  unfold decW
  rw [hv, hu, innerR_add_right, hN,
    show (keyGen P kc).2 = (fun l => noise (kc.2.1 l)) from rfl, hvb]
  abel

/-- **Equation (3)**: if decryption fails, then some pair `p_i` belongs to `Bad_{m_i}`. -/
theorem fail_imp_bad (P : Params) (m : Msg) (kc : KeyCoins P) (ec : EncCoins P)
    (h : fails P m kc ec = true) :
    ∃ i : Fin 256, bad P (m i).toNat (noiseN P kc ec i) (vBar P kc ec i).val = true := by
  by_contra hne
  simp only [not_exists] at hne
  have hdec : dec P (keyGen P kc).2 (enc P (keyGen P kc).1 m ec) = m := by
    funext i
    have hb2 : (m i).toNat < 2 := by cases (m i) <;> decide
    have hbi : bad P (m i).toNat (noiseN P kc ec i) (vBar P kc ec i).val = false := by
      simpa using hne i
    -- the decoded coefficient is `1665 m_i + y`, with `y` the decryption noise
    have hin : inD (m i).toNat (noiseN P kc ec i
        + cerr P.dv (1665 * (m i).toNat + (vBar P kc ec i).val)) = true := by
      have h0 := hbi
      unfold bad at h0
      revert h0
      cases inD (m i).toNat (noiseN P kc ec i
        + cerr P.dv (1665 * (m i).toNat + (vBar P kc ec i).val)) <;> simp
    have hwi : decW P m kc ec i = ((1665 * ((m i).toNat : ℤ) + (noiseN P kc ec i
        + cerr P.dv (1665 * (m i).toNat + (vBar P kc ec i).val)) : ℤ) : Zq) := by
      rw [decrypt_identity]
      simp only [Pi.add_apply, encodeMsg]
      rw [cerr_add_msg, encode_bit]
      push_cast
      ring
    generalize noiseN P kc ec i
      + cerr P.dv (1665 * (m i).toNat + (vBar P kc ec i).val) = y at hwi hin
    have hval : (decW P m kc ec i).val = ((1665 * ((m i).toNat : ℤ) + y) % (q : ℤ)).toNat := by
      rw [hwi]
      have h1 := ZMod.val_intCast (n := 3329) (1665 * ((m i).toNat : ℤ) + y)
      have h2 := Int.toNat_of_nonneg
        (Int.emod_nonneg (1665 * ((m i).toNat : ℤ) + y) (show (q : ℤ) ≠ 0 by decide))
      simp only [q] at h2 ⊢
      omega
    show (compress 1 (decW P m kc ec i).val == 1) = m i
    rw [hval, decode_spec _ hb2 y hin]
    cases m i <;> rfl
  unfold fails at h
  rw [hdec] at h
  simp at h

/-! ### The idealised failure probability `ε^ideal` (Equations (7) and (8)) -/

/-- The coins of the idealised model: for each `t < kn`, the pairs `(E_t, R_t)` and the triples
`(S_t, E'_t, x_t)` with `C_t = c_du(x_t)`, then `E_2`, then `x` with `C = c_dv(x)`. -/
abbrev IdealCoins (P : Params) :=
  (Fin (P.k * 256) → Coins P.eta1 × Coins P.eta1) ×
    (Fin (P.k * 256) → Coins P.eta1 × Coins P.eta2 × Zq) × Coins P.eta2 × Zq

instance (P : Params) : Fintype (IdealCoins P) :=
  inferInstanceAs (Fintype ((Fin (P.k * 256) → Coins P.eta1 × Coins P.eta1) ×
    (Fin (P.k * 256) → Coins P.eta1 × Coins P.eta2 × Zq) × Coins P.eta2 × Zq))

/-- `N^ideal = Σ E_t R_t - Σ S_t (E'_t + C_t) + E_2` (Equation (7)). -/
def nIdeal (P : Params) (ω : IdealCoins P) : ℤ :=
  (∑ t, cbd (ω.1 t).1 * cbd (ω.1 t).2)
    - (∑ t, cbd (ω.2.1 t).1 * (cbd (ω.2.1 t).2.1 + cerr P.du (ω.2.1 t).2.2.val))
    + cbd ω.2.2.1

/-- `ε^ideal = Pr[N^ideal + C ∉ D_1]` (Equation (8)). -/
def epsIdeal (P : Params) : ℚ :=
  prob (IdealCoins P) fun ω => inD 1 (nIdeal P ω + cerr P.dv ω.2.2.2.val) = false

/-! ### The character `ξ` -/

/-- `ξ^j` with `ξ = e^(2πi/q)`. -/
noncomputable def xi (j : ℤ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / 3329)

end KyberCorrectness
