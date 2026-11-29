module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.CRRConversion
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic-Space Arithmetic Primitives and `blockLog`

Linear-in-bit-length (`ComputableInSpace`) arithmetic primitives for odd-prime Chinese remainder
representation (CRR) conversion and base-`q` encoding, proved unconditionally under standard
Lean axioms.

## Main definitions

* `CslibFrontier.CRR.modPowSafe`: guarded iterative modular exponentiation.
* `CslibFrontier.CRR.sliceProdMod`, `sliceCofactorMod`, `sliceInv`, `sliceDyadicBit`:
  contiguous odd-prime slice arithmetic in logarithmic space without materializing prime lists.
* `CslibFrontier.CRR.blockLog`: logarithmic-space computation of `Nat.log 2 (blockMod ...)`
  via a single CRT half-interval ripple-carry test (`crtHalfTest_iff`).

## Main results

* `CslibFrontier.CRR.natLog2_inSpace`, `modPowSafe_inSpace`, `isPrimeBool_inSpace`,
  `nthOddPrime_inSpace`: core number-theoretic primitives in linear bit-length space.
* `CslibFrontier.CRR.crtHalfTest_iff`: exact half-interval test deciding `2 ^ e ≤ y`
  from CRT residues modulo an odd-prime product `Q > 3 * y`.
* `CslibFrontier.CRR.blockLog_eq`, `blockLog_inSpace`: correctness and linear-bit-length
  space bound for `blockLog`.
-/

public section

namespace CslibFrontier.CRR

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Finset

/-! ### Part 1: Encoding Helpers and Core Arithmetic in `ComputableInSpace` -/

/-- Encoding of a pair of naturals. -/
abbrev encNat2 : ℕ × ℕ ↪ List Bool := encPair encNat encNat

/-- Encoding of a 4-tuple of naturals. -/
abbrev encNat4 : ℕ × ℕ × ℕ × ℕ ↪ List Bool := encPair encNat encNat3

/-- Encoding of a 5-tuple of naturals. -/
abbrev encNat5 : ℕ × ℕ × ℕ × ℕ × ℕ ↪ List Bool := encPair encNat encNat4

/-- Encoding of a 6-tuple of naturals. -/
abbrev encNat6 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ ↪ List Bool := encPair encNat encNat5

/-- Identity function in linear space. -/
theorem inSpace_id {α : Type} (enc : α ↪ List Bool) :
    ComputableInSpace (id : α → α) enc enc fun a => (enc a).length :=
  of_inO (ComputableInO.of_eq fun _ => rfl)

/-- Constant natural number within a caller's space budget (with explicit `encNat`). -/
theorem bNatConst {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} (c : ℕ) :
    ComputableInSpace (fun _ : α => c) encIn encNat Bs :=
  budget_const (encB := encNat) c

/-- Constant Boolean within a caller's space budget (with explicit `encBool`). -/
theorem bBoolConst {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} (b : Bool) :
    ComputableInSpace (fun _ : α => b) encIn encBool Bs :=
  budget_const (encB := encBool) b

/-- Strict monotonicity of finite products of positive naturals on nonempty finsets. -/
theorem prod_lt_prod_nat {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {f g : ι → ℕ} (hf : ∀ i ∈ S, 0 < f i) (hfg : ∀ i ∈ S, f i < g i) :
    ∏ i ∈ S, f i < ∏ i ∈ S, g i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_lt : f a < g a := hfg a (Finset.mem_insert_self a T)
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simpa using ha_lt
    · have hih := ih hT (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      exact Nat.mul_lt_mul'' ha_lt hih

/-- `Nat.log2 n ≤ (encNat n).length`. -/
theorem natLog2_le_length_encNat (n : ℕ) : Nat.log2 n ≤ (encNat n).length := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le hn.ne'
    have h2 : n < 2 ^ (encNat n).length := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact Nat.lt_size_self n
    have h3 : Nat.log2 n < (encNat n).length :=
      (Nat.pow_lt_pow_iff_right one_lt_two).mp (lt_of_le_of_lt h1 h2)
    omega

/-- `Nat.log2 (a + b) ≤ Nat.log2 a + Nat.log2 b + 2`. -/
theorem log2_add_le (a b : ℕ) : Nat.log2 (a + b) ≤ Nat.log2 a + Nat.log2 b + 2 := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  have h1 : a + b ≤ 2 * (max a b) := by omega
  rcases Nat.eq_zero_or_pos (max a b) with h0 | hpos
  · have : a + b = 0 := by omega
    rw [this]; simp
  · have hlt : a + b < 2 ^ (Nat.log 2 (max a b) + 2) := by
      calc a + b ≤ 2 * max a b := h1
        _ < 2 * 2 ^ (Nat.log 2 (max a b) + 1) :=
            Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self one_lt_two _) (by decide)
        _ = 2 ^ (Nat.log 2 (max a b) + 2) := by rw [pow_add, pow_add]; ring
    have hlog := Nat.log_lt_of_lt_pow (by omega) hlt
    have hm : Nat.log 2 (max a b) ≤ Nat.log 2 a + Nat.log 2 b := by
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab]; omega
      · rw [max_eq_left hba]; omega
    omega

/-- One step of `Nat.log2` iteration on `(acc, v)`. -/
@[expose] def log2IterStep (st : ℕ × ℕ) : ℕ × ℕ :=
  if st.2 ≤ 1 then st else (st.1 + 1, st.2 / 2)

private theorem log2IterStep_iter (n : ℕ) :
    ∀ k a, (log2IterStep^[k] (a, n)).1 ≤ a + n ∧ (log2IterStep^[k] (a, n)).2 ≤ n ∧
      (n ≤ k → (log2IterStep^[k] (a, n)).1 = a + Nat.log2 n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k a
    rcases le_or_gt n 1 with hn1 | hn2
    · have hfix : ∀ t, log2IterStep^[t] (a, n) = (a, n) := by
        intro t; induction t with
        | zero => rfl
        | succ t iht => rw [Function.iterate_succ_apply', iht, log2IterStep, ite_eq_left hn1]
      rw [hfix k]
      refine ⟨by omega, le_rfl, fun _ => ?_⟩
      interval_cases n <;> simp
    · rcases k with _ | k
      · simp; omega
      · rw [Function.iterate_succ_apply]
        have hstep : log2IterStep (a, n) = (a + 1, n / 2) := by
          unfold log2IterStep; rw [ite_eq_right (by omega)]
        rw [hstep]
        have hdiv_lt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
        obtain ⟨h1, h2, h3⟩ := ih (n / 2) hdiv_lt k (a + 1)
        refine ⟨by omega, by omega, fun hnk => ?_⟩
        rw [h3 (by omega)]
        conv_rhs => rw [Nat.log2_def, ite_eq_left (show 2 ≤ n by omega)]
        omega

/-- `Nat.log2` is computable in space linear in the binary length of its input. -/
theorem natLog2_inSpace :
    ComputableInSpace Nat.log2 encNat encNat fun n => (encNat n).length := by
  have hstep : ComputableInSpace log2IterStep encNat2 encNat2
      fun st => (encNat2 st).length := by
    have h1 := fst encNat encNat
    have h2 := snd encNat encNat
    have hcond := budget_natLt h2 (bNatConst 2)
    have hnew := budget_prod (budget_natSucc h1) (budget_natDiv h2 (bNatConst 2))
    refine (budget_ite hcond (inSpace_id encNat2) hnew).of_enc_eq fun st => ?_
    unfold log2IterStep
    congr 1
    by_cases h : st.2 ≤ 1
    · simp [h, show st.2 < 2 by omega]
    · simp [h, show ¬ st.2 < 2 by omega]
  have hiter := budget_iterate (n := id) (init := fun n : ℕ => (0, n)) (step := log2IterStep)
    (B := fun n => 4 * ((encNat n).length + 1)) (inSpace_id encNat)
    (budget_prod (bNatConst 0) (inSpace_id encNat)) hstep
    (fun n k _ => by
      obtain ⟨h1, h2, -⟩ := log2IterStep_iter n k 0
      have hl1 := length_encNat_mono (show (log2IterStep^[k] (0, n)).1 ≤ n by omega)
      have hl2 := length_encNat_mono h2
      enc_len at hl1 hl2 ⊢)
    (linear_mul 4)
  refine (fst' hiter).of_enc_eq fun n => ?_
  dsimp only [id_eq]
  rw [(log2IterStep_iter n n 0).2.2 le_rfl, zero_add]

/-- `Nat.log2` within a caller's space budget. -/
theorem budget_natLog2 {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {a : α → ℕ}
    (ha : ComputableInSpace a encIn encNat Bs) :
    ComputableInSpace (fun x => Nat.log2 (a x)) encIn encNat Bs :=
  budget_comp_linear natLog2_inSpace ha

/-- Guarded iterative modular exponentiation returning `0` when `m = 0` and `a ^ e % m` when
`0 < m`. -/
@[expose] def modPowSafe (a e m : ℕ) : ℕ :=
  if m = 0 then 0 else modPow a e m

theorem modPowSafe_eq {a e m : ℕ} (hm : 0 < m) : modPowSafe a e m = a ^ e % m := by
  unfold modPowSafe; rw [ite_eq_right hm.ne', modPow_eq]

private theorem modPowStep_pair_inSpace :
    ComputableInSpace (fun st : ℕ × ℕ × ℕ × ℕ => (st.1, modPowStep st.1 st.2))
      encNat4 encNat4 fun st => (encNat4 st).length := by
  have hm := fst encNat encNat3
  have hs := snd encNat encNat3
  have hacc := fst' hs
  have hb := fst' (snd' hs)
  have he := snd' (snd' hs)
  have he0 := budget_natIsZero he
  have hodd := budget_natEq (budget_natMod he (bNatConst 2)) (bNatConst 1)
  have hacc' := budget_ite hodd (budget_natMod (budget_natMul hacc hb) hm) hacc
  have hb' := budget_natMod (budget_natMul hb hb) hm
  have he' := budget_natDiv he (bNatConst 2)
  have hnext := budget_prod hm (budget_prod hacc' (budget_prod hb' he'))
  refine (budget_ite he0 (inSpace_id encNat4) hnext).of_enc_eq fun st => ?_
  rcases st with ⟨m, acc, b, e⟩
  rw [modPowStep_eq]
  congr 1
  by_cases h : e = 0 <;> simp [h]

private theorem modPowStep_pair_iter (m k : ℕ) (st : ℕ × ℕ × ℕ) :
    (fun q : ℕ × ℕ × ℕ × ℕ => (q.1, modPowStep q.1 q.2))^[k] (m, st) =
      (m, (modPowStep m)^[k] st) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]

/-- Guarded modular exponentiation is computable in linear space. -/
theorem modPowSafe_inSpace :
    ComputableInSpace (fun p : ℕ × ℕ × ℕ => modPowSafe p.1 p.2.1 p.2.2)
      encNat3 encNat fun p => (encNat3 p).length := by
  have ha := fst encNat encNat2
  have he := fst' (snd encNat encNat2)
  have hm := snd' (snd encNat encNat2)
  have hm0 := budget_natIsZero hm
  have hsteps := budget_natSucc (budget_natLog2 he)
  have hn : ComputableInSpace
      (fun p : ℕ × ℕ × ℕ => if p.2.2 = 0 then 0 else p.2.1.log2 + 1)
      encNat3 encNat fun p => (encNat3 p).length :=
    (budget_ite hm0 (bNatConst 0) hsteps).of_enc_eq fun p => by
      by_cases h : p.2.2 = 0 <;> simp [h]
  have hinit := budget_prod hm (budget_prod (budget_natMod (bNatConst 1) hm)
    (budget_prod (budget_natMod ha hm) he))
  have hiter := budget_iterate
    (n := fun p : ℕ × ℕ × ℕ => if p.2.2 = 0 then 0 else p.2.1.log2 + 1)
    (init := fun p : ℕ × ℕ × ℕ => (p.2.2, 1 % p.2.2, p.1 % p.2.2, p.2.1))
    (step := fun q : ℕ × ℕ × ℕ × ℕ => (q.1, modPowStep q.1 q.2))
    (B := fun p => 16 * ((encNat3 p).length + 1))
    hn hinit modPowStep_pair_inSpace
    (fun p k hk => by
      rcases p with ⟨a, e, m⟩
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · have hk0 : k = 0 := by simpa using hk
        subst hk0
        simp only [Function.iterate_zero, id_eq, Nat.mod_zero]
        have h1 : (encNat 1).length = 1 := by decide
        enc_len at h1 ⊢
      · rw [modPowStep_pair_iter]
        obtain ⟨h1, h2, h3⟩ := modPowStep_iter_bounds (a := a) (e := e) (m := m) (k := k) hmpos
        have hl1 := length_encNat_mono h1.le
        have hl2 := length_encNat_mono h2.le
        have hl3 := length_encNat_mono h3
        enc_len at hl1 hl2 hl3 ⊢)
    (linear_mul 16)
  refine (budget_ite hm0 (bNatConst 0) (fst' (snd' hiter))).of_enc_eq fun p => ?_
  rcases p with ⟨a, e, m⟩
  unfold modPowSafe
  rw [modPow_eq_iterate]
  by_cases h : m = 0
  · simp [h]
  · simp [h, modPowStep_pair_iter]

/-- `modPowSafe` within a caller's space budget. -/
theorem budget_modPowSafe {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {a e m : α → ℕ}
    (ha : ComputableInSpace a encIn encNat Bs) (he : ComputableInSpace e encIn encNat Bs)
    (hm : ComputableInSpace m encIn encNat Bs) :
    ComputableInSpace (fun x => modPowSafe (a x) (e x) (m x)) encIn encNat Bs :=
  budget_comp_linear modPowSafe_inSpace (budget_prod ha (budget_prod he hm))

/-- `oddPrimeBound` is computable in linear space. -/
theorem oddPrimeBound_inSpace :
    ComputableInSpace oddPrimeBound encNat encNat fun k => (encNat k).length := by
  have hk3 := budget_natAdd (inSpace_id encNat) (bNatConst 3)
  have hlog := budget_natLog2 hk3
  have hmul := budget_natMul hk3 (budget_natAdd (budget_natMul (bNatConst 2) hlog)
    (bNatConst 4))
  refine hmul.of_enc_eq fun k => ?_
  simp only [oddPrimeBound_eq, Nat.log2_eq_log_two, id_eq]

/-- `oddPrimeBound` within a caller's space budget. -/
theorem budget_oddPrimeBound {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {k : α → ℕ}
    (hk : ComputableInSpace k encIn encNat Bs) :
    ComputableInSpace (fun x => oddPrimeBound (k x)) encIn encNat Bs :=
  budget_comp_linear oddPrimeBound_inSpace hk

/-- Trial-division primality test `isPrimeBool` is computable in linear space. -/
theorem isPrimeBool_inSpace :
    ComputableInSpace isPrimeBool encNat encBool fun n => (encNat n).length := by
  let encSt : ℕ × ℕ × Bool ↪ List Bool := encPair encNat (encPair encNat encBool)
  have hstep : ComputableInSpace hasDivStep encSt encSt fun st => (encSt st).length := by
    have hn := fst encNat (encPair encNat encBool)
    have h2 := snd encNat (encPair encNat encBool)
    have hd := fst' h2
    have hf := snd' h2
    have hc1 := budget_natLt (bNatConst 1) hd
    have hc2 := budget_natLt hd hn
    have hc3 := budget_natIsZero (budget_natMod hn hd)
    have hall := budget_finite (encC := encBool)
      (fun q : Bool × Bool × Bool × Bool => q.1 || (q.2.1 && q.2.2.1 && q.2.2.2))
      (budget_prod hf (budget_prod hc1 (budget_prod hc2 hc3)))
    refine (budget_prod hn (budget_prod (budget_natSucc hd) hall)).of_enc_eq fun st => ?_
    rcases st with ⟨n, d, f⟩
    rfl
  have hinit : ComputableInSpace (fun n : ℕ => (n, 0, false)) encNat encSt
      fun n => (encNat n).length :=
    budget_prod (inSpace_id encNat) (budget_prod (bNatConst 0) (bBoolConst false))
  have hiter := budget_iterate (n := id) (init := fun n : ℕ => (n, 0, false)) (step := hasDivStep)
    (B := fun n => 8 * ((encNat n).length + 1)) (inSpace_id encNat) hinit hstep
    (fun n k hk => by
      have hkn : k ≤ n := hk
      have hinv : ∀ t, (hasDivStep^[t] (n, 0, false)).1 = n ∧
          (hasDivStep^[t] (n, 0, false)).2.1 = t := by
        intro t; induction t with
        | zero => exact ⟨rfl, rfl⟩
        | succ t ih =>
          rw [Function.iterate_succ_apply', hasDivStep_apply]
          exact ⟨ih.1, by simp [ih.2]⟩
      obtain ⟨h1, h2⟩ := hinv k
      have hl1 := length_encNat_mono (show (hasDivStep^[k] (n, 0, false)).1 ≤ n by omega)
      have hl2 := length_encNat_mono (show (hasDivStep^[k] (n, 0, false)).2.1 ≤ n by omega)
      enc_len [encSt] at hl1 hl2 ⊢)
    (linear_mul 8)
  have hge2 := budget_natLt (bNatConst 1) (inSpace_id encNat)
  have hout := budget_finite (encC := encBool) (fun q : Bool × Bool => q.1 && !q.2)
    (budget_prod hge2 (snd' (snd' hiter)))
  refine hout.of_enc_eq fun n => ?_
  rfl

/-- `isPrimeBool` within a caller's space budget. -/
theorem budget_isPrimeBool {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {n : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) :
    ComputableInSpace (fun x => isPrimeBool (n x)) encIn encBool Bs :=
  budget_comp_linear isPrimeBool_inSpace hn

/-- Computable `k`-th odd prime `nthOddPrime` is computable in linear space. -/
theorem nthOddPrime_inSpace :
    ComputableInSpace nthOddPrime encNat encNat fun k => (encNat k).length := by
  have hstep : ComputableInSpace nthOddPrimeStep encNat3 encNat3
      fun st => (encNat3 st).length := by
    have ht := fst encNat encNat2
    have hcnt := fst' (snd encNat encNat2)
    have hcand := snd' (snd encNat encNat2)
    have hdone := budget_natEq hcnt (budget_natSucc ht)
    have hnxt := budget_natSucc hcand
    have hok := budget_finite (encC := encBool) (fun q : Bool × Bool => q.1 && q.2)
      (budget_prod (budget_isPrimeBool hnxt) (budget_natLt (bNatConst 2) hnxt))
    have hbranch := budget_ite hok
      (budget_prod ht (budget_prod (budget_natSucc hcnt) hnxt))
      (budget_prod ht (budget_prod hcnt hnxt))
    refine (budget_ite hdone (inSpace_id encNat3) hbranch).of_enc_eq fun st => ?_
    rcases st with ⟨t, cnt, cand⟩
    rw [nthOddPrimeStep_apply]
    congr 1
    by_cases h : cnt = t + 1
    · simp [h]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      have h3 : (2 < cand + 1) ↔ (3 ≤ cand + 1) := by omega
      by_cases hp : isPrimeBool (cand + 1) = true <;> by_cases h3' : 3 ≤ cand + 1 <;>
        simp [hp, h3', h3]
  have hinit : ComputableInSpace (fun k : ℕ => (k, 0, 0)) encNat encNat3
      fun k => (encNat k).length :=
    budget_prod (inSpace_id encNat) (budget_prod (bNatConst 0) (bNatConst 0))
  have hiter := budget_iterate (n := oddPrimeBound) (init := fun k : ℕ => (k, 0, 0))
    (step := nthOddPrimeStep) (B := fun k => 128 * ((encNat k).length + 1))
    oddPrimeBound_inSpace hinit hstep
    (fun k t ht => by
      obtain ⟨h1, h2, h3⟩ := nthOddPrimeStep_iter_bounds k t
      have hbound : oddPrimeBound k ≤ 8 * (k + 3) ^ 2 := by
        rw [oddPrimeBound_eq]
        have hlog : Nat.log 2 (k + 3) ≤ k + 3 := Nat.log_le_self 2 (k + 3)
        have h1' : 2 * Nat.log 2 (k + 3) + 4 ≤ 8 * (k + 3) := by omega
        calc (k + 3) * (2 * Nat.log 2 (k + 3) + 4) ≤ (k + 3) * (8 * (k + 3)) :=
              Nat.mul_le_mul_left _ h1'
          _ = 8 * (k + 3) ^ 2 := by ring
      have hl1 := length_encNat_mono (show (nthOddPrimeStep^[t] (k, 0, 0)).1 ≤ k by omega)
      have hl2 : (encNat (nthOddPrimeStep^[t] (k, 0, 0)).2.1).length ≤ (encNat k).length + 2 :=
        (length_encNat_le_log2_add_two h2).trans
          (Nat.add_le_add_right (natLog2_le_length_encNat k) 2)
      have hcand_le : (nthOddPrimeStep^[t] (k, 0, 0)).2.2 ≤ 72 * (k + 1) ^ 2 := by
        have hle := (h3.trans ht).trans hbound
        have hsq : (k + 3) ^ 2 ≤ 9 * (k + 1) ^ 2 := by nlinarith
        omega
      have hl3 : (encNat (nthOddPrimeStep^[t] (k, 0, 0)).2.2).length ≤
          16 * ((encNat k).length + 1) := by
        have hmp := length_encNat_le_of_le_mul_pow (A := 72) (D := 2) (L := k) hcand_le
        have hs72 : Nat.size 72 = 7 := by decide
        have hlogk := natLog2_le_length_encNat k
        rw [hs72] at hmp
        have : (7 + 2 * 2 + 1) * (Nat.log2 k + 1) ≤ 16 * ((encNat k).length + 1) :=
          Nat.mul_le_mul (by decide) (by omega)
        exact hmp.trans this
      enc_len at hl1 hl2 hl3 ⊢)
    (linear_mul 128)
  exact snd' (snd' hiter)

/-- `nthOddPrime` within a caller's space budget. -/
theorem budget_nthOddPrime {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {k : α → ℕ}
    (hk : ComputableInSpace k encIn encNat Bs) :
    ComputableInSpace (fun x => nthOddPrime (k x)) encIn encNat Bs :=
  budget_comp_linear nthOddPrime_inSpace hk

/-! ### Part 2: Contiguous Odd-Prime Slice Arithmetic -/

/-- One step of `sliceProdMod` on `(base, q, i, acc)`. -/
@[expose] def sliceProdStep (st : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let (base, q, i, acc) := st
  (base, q, i + 1, (acc * nthOddPrime (base + i)) % q)

/-- Product `∏_{i < len} oddPrime (base + i)` reduced modulo `q` (returning `0` if `q = 0`). -/
@[expose] def sliceProdMod (base len q : ℕ) : ℕ :=
  if q = 0 then 0 else (sliceProdStep^[len] (base, q, 0, 1 % q)).2.2.2

private theorem sliceProdStep_iter (base q len : ℕ) :
    sliceProdStep^[len] (base, q, 0, 1 % q) =
      (base, q, len, (∏ i ∈ Finset.range len, oddPrime (base + i)) % q) := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [Function.iterate_succ_apply', ih, sliceProdStep, Finset.prod_range_succ, nthOddPrime_eq,
      Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem sliceProdMod_eq {base len q : ℕ} (hq : 0 < q) :
    sliceProdMod base len q = (∏ i ∈ Finset.range len, oddPrime (base + i)) % q := by
  unfold sliceProdMod
  rw [ite_eq_right hq.ne', sliceProdStep_iter base q len]

theorem sliceProdMod_inSpace :
    ComputableInSpace (fun p : ℕ × ℕ × ℕ => sliceProdMod p.1 p.2.1 p.2.2)
      encNat3 encNat fun p => (encNat3 p).length := by
  have hstep : ComputableInSpace sliceProdStep encNat4 encNat4
      fun st => (encNat4 st).length := by
    have hb := fst encNat encNat3
    have hq := fst' (snd encNat encNat3)
    have hi := fst' (snd' (snd encNat encNat3))
    have hacc := snd' (snd' (snd encNat encNat3))
    have hp := budget_nthOddPrime (budget_natAdd hb hi)
    exact budget_prod hb (budget_prod hq
      (budget_prod (budget_natSucc hi) (budget_natMod (budget_natMul hacc hp) hq)))
  have hb := fst encNat encNat2
  have hlen := fst' (snd encNat encNat2)
  have hq := snd' (snd encNat encNat2)
  have hq0 := budget_natIsZero hq
  have hn : ComputableInSpace (fun p : ℕ × ℕ × ℕ => if p.2.2 = 0 then 0 else p.2.1)
      encNat3 encNat fun p => (encNat3 p).length :=
    (budget_ite hq0 (bNatConst 0) hlen).of_enc_eq fun p => by by_cases h : p.2.2 = 0 <;> simp [h]
  have hinit : ComputableInSpace (fun p : ℕ × ℕ × ℕ => (p.1, p.2.2, 0, 1 % p.2.2))
      encNat3 encNat4 fun p => (encNat3 p).length :=
    budget_prod hb (budget_prod hq (budget_prod (bNatConst 0) (budget_natMod (bNatConst 1) hq)))
  have hiter := budget_iterate
    (n := fun p : ℕ × ℕ × ℕ => if p.2.2 = 0 then 0 else p.2.1)
    (init := fun p : ℕ × ℕ × ℕ => (p.1, p.2.2, 0, 1 % p.2.2))
    (step := sliceProdStep)
    (B := fun p => 16 * ((encNat3 p).length + 1))
    hn hinit hstep
    (fun p k hk => by
      rcases p with ⟨base, len, q⟩
      rcases Nat.eq_zero_or_pos q with rfl | hqpos
      · have hk0 : k = 0 := by simpa using hk
        subst hk0
        simp only [Function.iterate_zero, id_eq, Nat.mod_zero]
        have h1 : (encNat 1).length = 1 := by decide
        enc_len at h1 ⊢
      · rw [sliceProdStep_iter base q k]
        have hklen : k ≤ len := by simpa [hqpos.ne'] using hk
        have hl1 := length_encNat_mono hklen
        have hl2 := length_encNat_mono
          (Nat.mod_lt (∏ i ∈ Finset.range k, oddPrime (base + i)) hqpos).le
        enc_len at hl1 hl2 ⊢)
    (linear_mul 16)
  refine (budget_ite hq0 (bNatConst 0) (snd' (snd' (snd' hiter)))).of_enc_eq fun p => ?_
  rcases p with ⟨base, len, q⟩
  unfold sliceProdMod
  by_cases h : q = 0 <;> simp [h]

theorem budget_sliceProdMod {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {base len q : α → ℕ} (hb : ComputableInSpace base encIn encNat Bs)
    (hl : ComputableInSpace len encIn encNat Bs) (hq : ComputableInSpace q encIn encNat Bs) :
    ComputableInSpace (fun x => sliceProdMod (base x) (len x) (q x)) encIn encNat Bs :=
  budget_comp_linear sliceProdMod_inSpace (budget_prod hb (budget_prod hl hq))

/-- One step of `sliceCofactorMod` on `(base, idx, q, i, acc)`. -/
@[expose] def sliceCofactorStep (st : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let (base, idx, q, i, acc) := st
  let acc' := if i = idx then acc else (acc * nthOddPrime (base + i)) % q
  (base, idx, q, i + 1, acc')

/-- Cofactor `∏_{j < len, j ≠ idx} oddPrime (base + j)` reduced modulo `q`. -/
@[expose] def sliceCofactorMod (base len idx q : ℕ) : ℕ :=
  if q = 0 then 0 else (sliceCofactorStep^[len] (base, idx, q, 0, 1 % q)).2.2.2.2

private theorem sliceCofactorStep_iter (base idx q len : ℕ) :
    sliceCofactorStep^[len] (base, idx, q, 0, 1 % q) =
      (base, idx, q, len,
        (∏ i ∈ (Finset.range len).erase idx, oddPrime (base + i)) % q) := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [Function.iterate_succ_apply', ih, sliceCofactorStep]
    congr 1; congr 1; congr 1; congr 1
    by_cases h : len = idx
    · subst h
      rw [ite_eq_left rfl, Finset.range_add_one, Finset.erase_insert (by simp),
        Finset.erase_eq_of_notMem (by simp)]
    · rw [ite_eq_right h, Finset.range_add_one, Finset.erase_insert_of_ne h,
        Finset.prod_insert (by simp), nthOddPrime_eq, mul_comm (oddPrime _),
        Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem sliceCofactorMod_eq {base len idx q : ℕ} (hidx : idx < len) (hq : 0 < q) :
    sliceCofactorMod base len idx q =
      (∏ j ∈ Finset.univ.erase (⟨idx, hidx⟩ : Fin len), oddPrime (base + j.val)) % q := by
  unfold sliceCofactorMod
  rw [ite_eq_right hq.ne', sliceCofactorStep_iter base idx q len]
  dsimp only
  congr 1
  symm
  refine Finset.prod_nbij (fun j : Fin len => j.val)
    (fun j hj => by
      simp only [Finset.mem_erase, Finset.mem_range] at hj ⊢
      exact ⟨fun h => hj.1 (Fin.ext h), j.isLt⟩)
    (fun a _ b _ h => Fin.ext h)
    (fun i hi => by
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_range] at hi
      exact ⟨⟨i, hi.2⟩, by simp [Fin.ext_iff, hi.1], rfl⟩)
    (fun _ _ => rfl)

theorem sliceCofactorMod_inSpace :
    ComputableInSpace (fun p : ℕ × ℕ × ℕ × ℕ => sliceCofactorMod p.1 p.2.1 p.2.2.1 p.2.2.2)
      encNat4 encNat fun p => (encNat4 p).length := by
  have hstep : ComputableInSpace sliceCofactorStep encNat5 encNat5
      fun st => (encNat5 st).length := by
    have hb := fst encNat encNat4
    have hidx := fst' (snd encNat encNat4)
    have hq := fst' (snd' (snd encNat encNat4))
    have hi := fst' (snd' (snd' (snd encNat encNat4)))
    have hacc := snd' (snd' (snd' (snd encNat encNat4)))
    have heq := budget_natEq hi hidx
    have hp := budget_nthOddPrime (budget_natAdd hb hi)
    have hacc' := budget_ite heq hacc (budget_natMod (budget_natMul hacc hp) hq)
    refine (budget_prod hb (budget_prod hidx (budget_prod hq
      (budget_prod (budget_natSucc hi) hacc')))).of_enc_eq fun st => ?_
    rcases st with ⟨base, idx, q, i, acc⟩
    unfold sliceCofactorStep
    by_cases h : i = idx <;> simp [h]
  have hb := fst encNat encNat3
  have hlen := fst' (snd encNat encNat3)
  have hidx := fst' (snd' (snd encNat encNat3))
  have hq := snd' (snd' (snd encNat encNat3))
  have hq0 := budget_natIsZero hq
  have hn : ComputableInSpace (fun p : ℕ × ℕ × ℕ × ℕ => if p.2.2.2 = 0 then 0 else p.2.1)
      encNat4 encNat fun p => (encNat4 p).length :=
    (budget_ite hq0 (bNatConst 0) hlen).of_enc_eq fun p => by by_cases h : p.2.2.2 = 0 <;> simp [h]
  have hinit : ComputableInSpace
      (fun p : ℕ × ℕ × ℕ × ℕ => (p.1, p.2.2.1, p.2.2.2, 0, 1 % p.2.2.2))
      encNat4 encNat5 fun p => (encNat4 p).length :=
    budget_prod hb (budget_prod hidx (budget_prod hq
      (budget_prod (bNatConst 0) (budget_natMod (bNatConst 1) hq))))
  have hiter := budget_iterate
    (n := fun p : ℕ × ℕ × ℕ × ℕ => if p.2.2.2 = 0 then 0 else p.2.1)
    (init := fun p : ℕ × ℕ × ℕ × ℕ => (p.1, p.2.2.1, p.2.2.2, 0, 1 % p.2.2.2))
    (step := sliceCofactorStep)
    (B := fun p => 32 * ((encNat4 p).length + 1))
    hn hinit hstep
    (fun p k hk => by
      rcases p with ⟨base, len, idx, q⟩
      rcases Nat.eq_zero_or_pos q with rfl | hqpos
      · have hk0 : k = 0 := by simpa using hk
        subst hk0
        simp only [Function.iterate_zero, id_eq, Nat.mod_zero]
        have h1 : (encNat 1).length = 1 := by decide
        enc_len at h1 ⊢
      · rw [sliceCofactorStep_iter base idx q k]
        have hklen : k ≤ len := by simpa [hqpos.ne'] using hk
        have hl1 := length_encNat_mono hklen
        have hl2 := length_encNat_mono
          (Nat.mod_lt (∏ i ∈ (Finset.range k).erase idx, oddPrime (base + i)) hqpos).le
        enc_len at hl1 hl2 ⊢)
    (linear_mul 32)
  refine (budget_ite hq0 (bNatConst 0) (snd' (snd' (snd' (snd' hiter))))).of_enc_eq fun p => ?_
  rcases p with ⟨base, len, idx, q⟩
  unfold sliceCofactorMod
  by_cases h : q = 0 <;> simp [h]

theorem budget_sliceCofactorMod {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {base len idx q : α → ℕ} (hb : ComputableInSpace base encIn encNat Bs)
    (hl : ComputableInSpace len encIn encNat Bs) (hi : ComputableInSpace idx encIn encNat Bs)
    (hq : ComputableInSpace q encIn encNat Bs) :
    ComputableInSpace (fun x => sliceCofactorMod (base x) (len x) (idx x) (q x)) encIn encNat Bs :=
  budget_comp_linear sliceCofactorMod_inSpace
    (budget_prod hb (budget_prod hl (budget_prod hi hq)))

/-- Computable CRT modular inverse `u_idx` modulo `oddPrime (base + idx)` for the contiguous
odd-prime slice `(base, len)`. -/
@[expose] def sliceInv (base len idx : ℕ) : ℕ :=
  let p := nthOddPrime (base + idx)
  modPowSafe (sliceCofactorMod base len idx p) (p - 2) p

theorem sliceInv_eq {base len idx : ℕ} (hidx : idx < len) :
    sliceInv base len idx =
      crtInv (fun j : Fin len => oddPrime (base + j.val)) ⟨idx, hidx⟩ := by
  unfold sliceInv
  rw [crtInv_eq_modPow, crtCofactorMod_eq_mod, nthOddPrime_eq]
  have hp : 0 < oddPrime (base + idx) := (oddPrime_prime _).pos
  rw [modPowSafe_eq hp, modPow_eq, sliceCofactorMod_eq hidx hp]

theorem sliceInv_inSpace :
    ComputableInSpace (fun p : ℕ × ℕ × ℕ => sliceInv p.1 p.2.1 p.2.2)
      encNat3 encNat fun p => (encNat3 p).length := by
  have hb := fst encNat encNat2
  have hl := fst' (snd encNat encNat2)
  have hi := snd' (snd encNat encNat2)
  have hp := budget_nthOddPrime (budget_natAdd hb hi)
  exact budget_modPowSafe (budget_sliceCofactorMod hb hl hi hp)
    (budget_natSub hp (bNatConst 2)) hp

theorem budget_sliceInv {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {base len idx : α → ℕ} (hb : ComputableInSpace base encIn encNat Bs)
    (hl : ComputableInSpace len encIn encNat Bs) (hi : ComputableInSpace idx encIn encNat Bs) :
    ComputableInSpace (fun x => sliceInv (base x) (len x) (idx x)) encIn encNat Bs :=
  (budget_comp_linear (g := fun p : ℕ × ℕ × ℕ => sliceInv p.1 p.2.1 p.2.2)
    sliceInv_inSpace (budget_prod hb (budget_prod hl hi))).of_enc_eq fun _ => rfl

/-- Bit `b < B` of the `idx`-th dyadic CRT term `⌊2 ^ B * c_idx / p_idx⌋` (as `0` or `1`)
for a contiguous odd-prime slice `(base, len)`. -/
@[expose] def sliceDyadicBit (base len idx rIdx B b : ℕ) : ℕ :=
  let p := nthOddPrime (base + idx)
  let c := (rIdx * sliceInv base len idx) % p
  if p ≤ 2 * ((c * modPowSafe 2 (B - 1 - b) p) % p) then 1 else 0

theorem sliceDyadicBit_eq {base len idx B b : ℕ} {r : Fin len → ℕ}
    (hidx : idx < len) (hb : b < B) :
    sliceDyadicBit base len idx (r ⟨idx, hidx⟩) B b =
      ((crtDyadicTerm (fun j : Fin len => oddPrime (base + j.val)) r B
        ⟨idx, hidx⟩).testBit b).toNat := by
  unfold sliceDyadicBit
  dsimp only
  rw [crtDyadicTerm_eq_div, crtCoeff_eq_mod, nthOddPrime_eq, sliceInv_eq hidx]
  have hp : 0 < oddPrime (base + idx) := (oddPrime_prime _).pos
  rw [testBit_two_pow_mul_div hp hb, modPowSafe_eq hp, modPow_eq]
  simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]
  split_ifs with h <;> simp [h]

theorem sliceDyadicBit_le_one (base len idx rIdx B b : ℕ) :
    sliceDyadicBit base len idx rIdx B b ≤ 1 := by
  unfold sliceDyadicBit; dsimp only; split_ifs <;> omega

theorem sliceDyadicBit_inSpace :
    ComputableInSpace
      (fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
        sliceDyadicBit p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      encNat6 encNat fun p => (encNat6 p).length := by
  have hb := fst encNat encNat5
  have h1 := snd encNat encNat5
  have hlen := fst' h1
  have h2 := snd' h1
  have hidx := fst' h2
  have h3 := snd' h2
  have hr := fst' h3
  have h4 := snd' h3
  have hB := fst' h4
  have hbit := snd' h4
  have hp := budget_nthOddPrime (budget_natAdd hb hidx)
  have hinv := budget_sliceInv hb hlen hidx
  have hc := budget_natMod (budget_natMul hr hinv) hp
  have hexp := budget_natSub (budget_natSub hB (bNatConst 1)) hbit
  have hmp := budget_modPowSafe (bNatConst 2) hexp hp
  have hrhs := budget_natMul (bNatConst 2) (budget_natMod (budget_natMul hc hmp) hp)
  have hlt := budget_natLt hrhs hp
  refine (budget_ite hlt (bNatConst 0) (bNatConst 1)).of_enc_eq fun p => ?_
  rcases p with ⟨base, len, idx, rIdx, B, b⟩
  unfold sliceDyadicBit
  dsimp only
  congr 1
  set q := nthOddPrime (base + idx)
  set rhs := 2 * ((((rIdx * sliceInv base len idx) % q) * modPowSafe 2 (B - 1 - b) q) % q)
  by_cases h : q ≤ rhs
  · simp [h, show ¬ rhs < q by omega]
  · simp [h, show rhs < q by omega]

theorem budget_sliceDyadicBit {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {base len idx rIdx B b : α → ℕ}
    (hb : ComputableInSpace base encIn encNat Bs) (hl : ComputableInSpace len encIn encNat Bs)
    (hi : ComputableInSpace idx encIn encNat Bs) (hr : ComputableInSpace rIdx encIn encNat Bs)
    (hB : ComputableInSpace B encIn encNat Bs) (hbit : ComputableInSpace b encIn encNat Bs) :
    ComputableInSpace
      (fun x => sliceDyadicBit (base x) (len x) (idx x) (rIdx x) (B x) (b x)) encIn encNat Bs :=
  (budget_comp_linear
    (g := fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      sliceDyadicBit p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    sliceDyadicBit_inSpace
    (budget_prod hb
      (budget_prod hl (budget_prod hi (budget_prod hr (budget_prod hB hbit)))))).of_enc_eq
    fun _ => rfl

/-! ### Part 3: Universal CRT Half-Interval Test and `blockLog` -/

/-- **Universal CRT Half-Interval Test**: given an odd-prime product `Q = ∏_{u < len} ps u`
(`len ≥ 1`, `4 * len * Q < 2 ^ B`, `1 ≤ B`), any `y` with `3 * y < Q`, and any `e` with
`2 ^ e ≤ 2 * y`, let `z := (y + Q - 2 ^ e) % Q`. Then comparing
`(2 ^ (B - 1) + crtDyadicSum ps (z % ·) B) / 2 ^ B` with `crtRank ps (z % ·) B` decides
`2 ^ e ≤ y` exactly (including when `y` is a power of `2`). -/
theorem crtHalfTest_iff {len B y e : ℕ} {ps : Fin len → ℕ}
    (hlen : 0 < len) (hp : ∀ u, (ps u).Prime) (hodd : ∀ u, Odd (ps u))
    (hinj : Function.Injective ps)
    (hB1 : 1 ≤ B) (hB : 4 * len * (∏ u : Fin len, ps u) < 2 ^ B)
    (hyQ : 3 * y < ∏ u : Fin len, ps u) (he : 2 ^ e ≤ 2 * y) :
    let Q := ∏ u : Fin len, ps u
    let z := (y + Q - 2 ^ e) % Q
    let r := fun u : Fin len => z % ps u
    (2 ^ (B - 1) + crtDyadicSum ps r B) / 2 ^ B = crtRank ps r B ↔ 2 ^ e ≤ y := by
  dsimp only
  set Q := ∏ u : Fin len, ps u
  change 3 * y < Q at hyQ
  set z := (y + Q - 2 ^ e) % Q
  set r := fun u : Fin len => z % ps u
  have hQ3 : 3 ≤ Q := by
    have h0 : 3 ≤ ps ⟨0, hlen⟩ := by
      have hp0 := (hp ⟨0, hlen⟩).two_le
      obtain ⟨t, ht⟩ := hodd ⟨0, hlen⟩
      omega
    have hdvd : ps ⟨0, hlen⟩ ∣ Q := Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
    exact h0.trans (Nat.le_of_dvd (Finset.prod_pos fun u _ => (hp u).pos) hdvd)
  have hQpos : 0 < Q := by omega
  have hzlt : z < Q := Nat.mod_lt _ hQpos
  have hBs : len * Q < 2 ^ B := lt_of_le_of_lt (Nat.mul_le_mul_right Q (by omega)) hB
  obtain ⟨-, -, hdec, hlo, hhi⟩ := crt_exact_identity hlen hp hinj hzlt (fun _ => rfl) hBs
  set F := crtFracApprox ps r B
  set rk := crtRank ps r B
  have hq1 : (2 ^ (B - 1) + crtDyadicSum ps r B) / 2 ^ B = rk + (2 ^ (B - 1) + F) / 2 ^ B := by
    rw [hdec, show 2 ^ (B - 1) + (rk * 2 ^ B + F) = (2 ^ (B - 1) + F) + rk * 2 ^ B by ring,
      Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ B), add_comm]
  have hFlt : F < 2 ^ B := Nat.mod_lt _ (by positivity)
  have h2B : 2 ^ B = 2 ^ (B - 1) + 2 ^ (B - 1) := by
    rw [← two_mul, ← pow_succ', Nat.sub_add_cancel hB1]
  have hiffF : (2 ^ (B - 1) + crtDyadicSum ps r B) / 2 ^ B = rk ↔ F < 2 ^ (B - 1) := by
    rw [hq1]
    constructor
    · intro h
      have h0 : (2 ^ (B - 1) + F) / 2 ^ B = 0 := by omega
      have hlt : 2 ^ (B - 1) + F < 2 ^ B :=
        (Nat.div_eq_zero_iff.mp h0).resolve_left (by positivity)
      omega
    · intro h
      have h0 : (2 ^ (B - 1) + F) / 2 ^ B = 0 := Nat.div_eq_of_lt (by omega)
      omega
  rw [hiffF]
  have h2Bpos : (0 : ℚ) < (2 : ℚ) ^ B := by positivity
  have hQposQ : (0 : ℚ) < (Q : ℚ) := by exact_mod_cast hQpos
  have hhalf : ((2 ^ (B - 1) : ℕ) : ℚ) / (2 : ℚ) ^ B = (1 : ℚ) / 2 := by
    have : (2 : ℚ) ^ B = 2 * ((2 ^ (B - 1) : ℕ) : ℚ) := by
      have : 2 ^ B = 2 * 2 ^ (B - 1) := by omega
      exact_mod_cast this
    rw [this]; field_simp
  have hgap : (len : ℚ) / (2 : ℚ) ^ B < (1 : ℚ) / 12 := by
    rw [div_lt_div_iff₀ h2Bpos (by norm_num : (0 : ℚ) < 12), one_mul]
    have hnat : len * 12 < 2 ^ B := by
      calc len * 12 = 4 * len * 3 := by ring
        _ ≤ 4 * len * Q := Nat.mul_le_mul_left _ hQ3
        _ < 2 ^ B := hB
    exact_mod_cast hnat
  constructor
  · intro hF
    by_contra hgt
    push Not at hgt
    have hz_val : z = Q - (2 ^ e - y) := by
      have hsub : y + Q - 2 ^ e = Q - (2 ^ e - y) := by omega
      dsimp only [z]
      rw [hsub, Nat.mod_eq_of_lt (by omega)]
    have hzQ : (2 : ℚ) / 3 < (z : ℚ) / (Q : ℚ) := by
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 3) hQposQ]
      have : 2 * Q < z * 3 := by omega
      exact_mod_cast this
    have hFQ : (F : ℚ) / (2 : ℚ) ^ B < (1 : ℚ) / 2 := by
      rw [← hhalf]
      exact div_lt_div_of_pos_right (by exact_mod_cast hF) h2Bpos
    linarith
  · intro hle
    have hsub_le : y - 2 ^ e ≤ y := Nat.sub_le y (2 ^ e)
    have hy_lt : y < Q := by omega
    have hz_val : z = y - 2 ^ e := by
      have hsub : y + Q - 2 ^ e = (y - 2 ^ e) + Q := by omega
      dsimp only [z]
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (lt_of_le_of_lt hsub_le hy_lt)]
    have hzQ : (z : ℚ) / (Q : ℚ) < (1 : ℚ) / 3 := by
      rw [div_lt_div_iff₀ hQposQ (by norm_num : (0 : ℚ) < 3)]
      have h3z : z * 3 < 1 * Q := by rw [hz_val]; omega
      exact_mod_cast h3z
    have hFQ : (F : ℚ) / (2 : ℚ) ^ B < ((2 ^ (B - 1) : ℕ) : ℚ) / (2 : ℚ) ^ B := by
      rw [hhalf]; linarith
    exact Nat.cast_lt (α := ℚ).mp ((div_lt_div_iff_of_pos_right h2Bpos).mp hFQ)

/-- Exactness of `rippleAddDiv2Pow` with an additional single bit at column `shift < B`
representing `+ 2 ^ shift`. -/
theorem rippleAddDiv2Pow_with_shift {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {B shift : ℕ} (hB : ∀ i ∈ s, f i < 2 ^ B) (hshift : shift < B) (initCarry : ℕ) :
    rippleAddDiv2Pow
      (fun b => (∑ i ∈ s, ((f i).testBit b).toNat) + if b = shift then 1 else 0)
      initCarry B = (initCarry + (2 ^ shift + ∑ i ∈ s, f i)) / 2 ^ B := by
  classical
  let g : Option ι → ℕ := fun o => o.elim (2 ^ shift) f
  let s' : Finset (Option ι) := insert none (s.image some)
  have hnone : none ∉ s.image some := by simp
  have hBg : ∀ o ∈ s', g o < 2 ^ B := by
    intro o ho
    rcases Finset.mem_insert.mp ho with rfl | ho
    · exact Nat.pow_lt_pow_right (by decide) hshift
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ho
      exact hB i hi
  have hsum_g : ∑ o ∈ s', g o = 2 ^ shift + ∑ i ∈ s, f i := by
    rw [Finset.sum_insert hnone, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    rfl
  have hcol : (fun b => (∑ i ∈ s, ((f i).testBit b).toNat) + if b = shift then 1 else 0) =
      (fun b => ∑ o ∈ s', ((g o).testBit b).toNat) := by
    funext b
    rw [Finset.sum_insert hnone, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h), add_comm]
    congr 1
    simp only [g, Option.elim_none, Nat.testBit_two_pow]
    by_cases h : b = shift
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [hcol, rippleAddDiv2Pow_eq s' g hBg initCarry, hsum_g]

/-- Precision parameter `B_Q` for `blockLog base s r`. -/
@[expose] def blockLogPrec (base s r : ℕ) : ℕ :=
  let w := Nat.log2 (oddPrimeBound (base + (r + 1) * s + s)) + 1
  (s + 1) * w + (s + 1) + 4

private theorem blockLogPrec_le_poly (base s r : ℕ) :
    blockLogPrec base s r ≤ 32 * (base + s + r + 1) ^ 2 := by
  set S := base + s + r
  have harg_le : base + (r + 1) * s + s ≤ 4 * (S + 1) ^ 2 := by
    have h1 : (r + 1) * s ≤ (S + 1) * (S + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (S + 1) ^ 2 = (S + 1) * (S + 1) := sq _
    have h3 : 1 ≤ (S + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    have h4 : S + 1 ≤ (S + 1) ^ 2 := Nat.le_self_pow (by decide) _
    omega
  have hob_le : oddPrimeBound (base + (r + 1) * s + s) ≤ 128 * (S + 1) ^ 4 := by
    set A := base + (r + 1) * s + s
    rw [oddPrimeBound_eq]
    have hlogA : Nat.log 2 (A + 3) ≤ A + 3 := Nat.log_le_self 2 _
    have h1 : 1 ≤ (S + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    have hA3 : A + 3 ≤ 7 * (S + 1) ^ 2 := by omega
    have h2 : 2 * (A + 3) + 4 ≤ 18 * (S + 1) ^ 2 := by omega
    have hmul := Nat.mul_le_mul hA3 h2
    have hpow : (7 * (S + 1) ^ 2) * (18 * (S + 1) ^ 2) = 126 * (S + 1) ^ 4 := by ring
    have hstep1 : (A + 3) * (2 * Nat.log 2 (A + 3) + 4) ≤ (A + 3) * (2 * (A + 3) + 4) :=
      Nat.mul_le_mul_left _ (by omega)
    exact hstep1.trans (hmul.trans (by omega))
  have hw_le : Nat.log2 (oddPrimeBound (base + (r + 1) * s + s)) + 1 ≤ 16 * (S + 1) := by
    have h1 := Nat.log_mono_right (b := 2) hob_le
    have hlt : 128 * (S + 1) ^ 4 < 2 ^ (8 + 4 * (S + 1)) := by
      have hlt1 : S + 1 < 2 ^ (S + 1) := Nat.lt_two_pow_self
      have hpow4 : (S + 1) ^ 4 < 2 ^ (4 * (S + 1)) := by
        calc (S + 1) ^ 4 < (2 ^ (S + 1)) ^ 4 := Nat.pow_lt_pow_left hlt1 (by decide)
          _ = 2 ^ (4 * (S + 1)) := by rw [← pow_mul, mul_comm]
      calc 128 * (S + 1) ^ 4 < 256 * 2 ^ (4 * (S + 1)) := Nat.mul_lt_mul'' (by decide) hpow4
        _ = 2 ^ (8 + 4 * (S + 1)) := by rw [pow_add]; norm_num
    have h2 : Nat.log 2 (128 * (S + 1) ^ 4) < 8 + 4 * (S + 1) :=
      Nat.log_lt_of_lt_pow (by positivity) hlt
    have h12 : Nat.log 2 (oddPrimeBound (base + (r + 1) * s + s)) ≤ 8 + 4 * (S + 1) :=
      h1.trans h2.le
    rw [Nat.log2_eq_log_two]
    omega
  unfold blockLogPrec
  dsimp only
  have hmul : (s + 1) * (Nat.log2 (oddPrimeBound (base + (r + 1) * s + s)) + 1) ≤
      (S + 1) * (16 * (S + 1)) := Nat.mul_le_mul (by omega) hw_le
  have hsq : (S + 1) * (16 * (S + 1)) = 16 * (S + 1) ^ 2 := by ring
  have h1 : 1 ≤ (S + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  have h2 : S + 1 ≤ (S + 1) ^ 2 := Nat.le_self_pow (by decide) _
  omega

/-- Column sum step for `blockLogColSum`: state `((base, s, r), (e, B, b), (u, acc))`. -/
@[expose] def blockLogColStep (st : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ)) :
    (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ) :=
  let (base, s, r) := st.1
  let (e, B, b) := st.2.1
  let (u, acc) := st.2.2
  let qBase := base + (r + 1) * s
  let p := nthOddPrime (qBase + u)
  let dMod := sliceProdMod (base + r * s) s p
  let p2Mod := modPowSafe 2 e p
  let zMod := (dMod + (p - p2Mod)) % p
  let bit := sliceDyadicBit qBase (s + 1) u zMod B b
  (st.1, st.2.1, (u + 1, acc + bit))

/-- Column `b` sum of dyadic bits for `blockLog` at exponent `e`. -/
@[expose] def blockLogColSum (base s r e B b : ℕ) : ℕ :=
  (blockLogColStep^[s + 1] ((base, s, r), (e, B, b), (0, 0))).2.2.2

private theorem blockLogColStep_iter (base s r e B b k : ℕ) :
    blockLogColStep^[k] ((base, s, r), (e, B, b), (0, 0)) =
      ((base, s, r), (e, B, b),
        (k, ∑ u ∈ Finset.range k,
          let qBase := base + (r + 1) * s
          let p := oddPrime (qBase + u)
          let dMod := sliceProdMod (base + r * s) s p
          let zMod := (dMod + (p - modPowSafe 2 e p)) % p
          sliceDyadicBit qBase (s + 1) u zMod B b)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    dsimp only [blockLogColStep]
    rw [Finset.sum_range_succ, nthOddPrime_eq]

/-- Ripple step for `blockLog`: `useShift = false` computes `crtRank`, `useShift = true`
computes `(2 ^ (B - 1) + crtDyadicSum) / 2 ^ B`. -/
@[expose] def blockLogRippleStep (st : (ℕ × ℕ × ℕ) × (ℕ × ℕ × Bool) × (ℕ × ℕ)) :
    (ℕ × ℕ × ℕ) × (ℕ × ℕ × Bool) × (ℕ × ℕ) :=
  let (base, s, r) := st.1
  let (e, B, useShift) := st.2.1
  let (b, carry) := st.2.2
  let cs := blockLogColSum base s r e B b + if useShift && decide (b = B - 1) then 1 else 0
  (st.1, st.2.1, (b + 1, (carry + cs) / 2))

/-- Decides `2 ^ e ≤ blockMod base s r` (when `2 ^ e ≤ 2 * blockMod base s r` and `1 ≤ s`). -/
@[expose] def blockLogTest (base s r e : ℕ) : Bool :=
  let B := blockLogPrec base s r
  let rk := (blockLogRippleStep^[B] ((base, s, r), (e, B, false), (0, s + 1))).2.2.2
  let q1 := (blockLogRippleStep^[B] ((base, s, r), (e, B, true), (0, 0))).2.2.2
  decide (q1 = rk)

/-- One step scanning `e = 0, 1, ...` for `Nat.log 2 (blockMod base s r)`. -/
@[expose] def blockLogScanStep (st : (ℕ × ℕ × ℕ) × (ℕ × Bool)) : (ℕ × ℕ × ℕ) × (ℕ × Bool) :=
  let (base, s, r) := st.1
  let (e, stopped) := st.2
  if stopped then st
  else if blockLogTest base s r (e + 1) then (st.1, (e + 1, false))
  else (st.1, (e, true))

/-- Computable `Nat.log 2 (blockMod base s r)` in `O(log (base + s + r))` workspace. -/
@[expose] def blockLog (base s r : ℕ) : ℕ :=
  let w := Nat.log2 (oddPrimeBound (base + (r + 1) * s + s)) + 1
  (blockLogScanStep^[s * w] ((base, s, r), (0, false))).2.1

private theorem blockLogTest_eq {base s r e : ℕ} (hs : 1 ≤ s)
    (he : 2 ^ e ≤ 2 * blockMod base s r) :
    blockLogTest base s r e = decide (2 ^ e ≤ blockMod base s r) := by
  set qBase := base + (r + 1) * s
  set ps : Fin (s + 1) → ℕ := fun u => oddPrime (qBase + u.val)
  set Q := ∏ u : Fin (s + 1), ps u
  set D := blockMod base s r
  set B := blockLogPrec base s r
  set w := Nat.log2 (oddPrimeBound (base + (r + 1) * s + s)) + 1
  have hp : ∀ u, (ps u).Prime := fun u => oddPrime_prime _
  have hodd : ∀ u, Odd (ps u) := fun u => oddPrime_odd _
  have hinj : Function.Injective ps := fun a b hab =>
    Fin.ext (by have := oddPrime_injective hab; omega)
  have hDltQ : 3 * D < Q := by
    have hsplit : Q = (∏ u ∈ Finset.range s, oddPrime (qBase + u)) * oddPrime (qBase + s) := by
      dsimp only [Q, ps]
      rw [Fin.prod_univ_eq_prod_range (fun u => oddPrime (qBase + u)), Finset.prod_range_succ]
    have hprod_lt : D < ∏ u ∈ Finset.range s, oddPrime (qBase + u) := by
      dsimp only [D]
      rw [blockMod_eq_prod]
      simp_rw [blockPrime_eq]
      exact prod_lt_prod_nat (Finset.nonempty_range_iff.mpr (by omega))
        (fun u _ => (oddPrime_prime _).pos)
        (fun u _ => oddPrime_strictMono (by dsimp only [qBase]; nlinarith))
    have hlast : 3 ≤ oddPrime (qBase + s) := by have := oddPrime_ge (qBase + s); omega
    rw [hsplit]
    calc 3 * D < 3 * (∏ u ∈ Finset.range s, oddPrime (qBase + u)) :=
          Nat.mul_lt_mul_of_pos_left hprod_lt (by decide)
      _ ≤ (∏ u ∈ Finset.range s, oddPrime (qBase + u)) * oddPrime (qBase + s) := by
          rw [mul_comm]; exact Nat.mul_le_mul_left _ hlast
  have hQlt : Q < 2 ^ ((s + 1) * w) := by
    have hfac : ∀ u : Fin (s + 1), ps u < 2 ^ w := by
      intro u
      have h1 := oddPrime_le_bound (qBase + u.val)
      have h2 : oddPrimeBound (qBase + u.val) ≤ oddPrimeBound (base + (r + 1) * s + s) :=
        oddPrimeBound_mono (by omega)
      have h3 : oddPrimeBound (base + (r + 1) * s + s) < 2 ^ w := by
        dsimp only [w]; rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self one_lt_two _
      exact lt_of_le_of_lt (h1.trans h2) h3
    calc Q < ∏ _u : Fin (s + 1), 2 ^ w :=
          prod_lt_prod_nat (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
            (fun u _ => (hp u).pos) (fun u _ => hfac u)
      _ = (2 ^ w) ^ (s + 1) := by simp
      _ = 2 ^ ((s + 1) * w) := by rw [← pow_mul, mul_comm]
  have hBbig : 4 * (s + 1) * Q < 2 ^ B := by
    have h4s : 4 * (s + 1) < 2 ^ ((s + 1) + 4) := by
      have hlt : s + 1 < 2 ^ (s + 1) := Nat.lt_two_pow_self
      rw [pow_add]
      have : 1 ≤ 2 ^ (s + 1) := Nat.one_le_two_pow
      omega
    calc 4 * (s + 1) * Q < 2 ^ ((s + 1) + 4) * 2 ^ ((s + 1) * w) := Nat.mul_lt_mul'' h4s hQlt
      _ = 2 ^ B := by rw [← pow_add]; dsimp only [B, blockLogPrec, w]; congr 1; ring
  set z := (D + Q - 2 ^ e) % Q
  set rz : Fin (s + 1) → ℕ := fun u => z % ps u
  have hzMod : ∀ u : Fin (s + 1),
      (sliceProdMod (base + r * s) s (ps u) + (ps u - modPowSafe 2 e (ps u))) % ps u = rz u := by
    intro u
    have hpu : 0 < ps u := (hp u).pos
    have hdvd : ps u ∣ Q := Finset.dvd_prod_of_mem _ (Finset.mem_univ u)
    rw [sliceProdMod_eq hpu, modPowSafe_eq hpu]
    have hDmod : (∏ i ∈ Finset.range s, oddPrime (base + r * s + i)) = D := rfl
    rw [hDmod]
    dsimp only [rz, z]
    rw [Nat.mod_mod_of_dvd _ hdvd]
    have hQ0 : Q % ps u = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hle : 2 ^ e ≤ D + Q := by omega
    have hpowlt : 2 ^ e % ps u < ps u := Nat.mod_lt _ hpu
    have hadd : (D + Q - 2 ^ e) + 2 ^ e = D + Q := Nat.sub_add_cancel hle
    have h1 := congrArg (· % ps u) hadd
    rw [Nat.add_mod D Q, hQ0, add_zero, Nat.mod_mod, Nat.add_mod] at h1
    have hlt1 : (D + Q - 2 ^ e) % ps u < ps u := Nat.mod_lt _ hpu
    have hlt2 : D % ps u < ps u := Nat.mod_lt _ hpu
    have h2 : ((D % ps u + (ps u - 2 ^ e % ps u)) + 2 ^ e % ps u) % ps u = D % ps u := by
      rw [show D % ps u + (ps u - 2 ^ e % ps u) + 2 ^ e % ps u = D % ps u + ps u by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    have hmodEq : (((D % ps u + (ps u - 2 ^ e % ps u)) % ps u) + 2 ^ e % ps u) % ps u =
        ((D + Q - 2 ^ e) % ps u + 2 ^ e % ps u) % ps u := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h2, h1]
    have hlt3 : (D % ps u + (ps u - 2 ^ e % ps u)) % ps u < ps u := Nat.mod_lt _ hpu
    set A := (D % ps u + (ps u - 2 ^ e % ps u)) % ps u
    set C := (D + Q - 2 ^ e) % ps u
    set E := 2 ^ e % ps u
    by_cases hAE : A + E < ps u <;> by_cases hCE : C + E < ps u
    · rw [Nat.mod_eq_of_lt hAE, Nat.mod_eq_of_lt hCE] at hmodEq; omega
    · rw [Nat.mod_eq_of_lt hAE, show C + E = (C + E - ps u) + ps u by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmodEq; omega
    · rw [Nat.mod_eq_of_lt hCE, show A + E = (A + E - ps u) + ps u by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmodEq; omega
    · rw [show A + E = (A + E - ps u) + ps u by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), show C + E = (C + E - ps u) + ps u by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmodEq; omega
  have hcol_eq : ∀ b < B, blockLogColSum base s r e B b =
      ∑ u : Fin (s + 1), ((crtDyadicTerm ps rz B u).testBit b).toNat := by
    intro b hb
    unfold blockLogColSum
    rw [blockLogColStep_iter]
    dsimp only
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hzm := hzMod u
    dsimp only [ps] at hzm
    rw [hzm, sliceDyadicBit_eq u.isLt hb]
  have hrip_iter : ∀ useShift initCarry k,
      (blockLogRippleStep^[k] ((base, s, r), (e, B, useShift), (0, initCarry))).2.2 =
        ((fun st : ℕ × ℕ => (st.1 + 1,
          (st.2 + (blockLogColSum base s r e B st.1 +
            if useShift && decide (st.1 = B - 1) then 1 else 0)) / 2))^[k] (0, initCarry)) := by
    intro useShift initCarry k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have h12 : ∀ t, (blockLogRippleStep^[t] ((base, s, r), (e, B, useShift), (0, initCarry))).1 =
          (base, s, r) ∧
          (blockLogRippleStep^[t] ((base, s, r), (e, B, useShift), (0, initCarry))).2.1 =
          (e, B, useShift) := by
        intro t; induction t with
        | zero => exact ⟨rfl, rfl⟩
        | succ t iht => rw [Function.iterate_succ_apply', blockLogRippleStep]; exact iht
      obtain ⟨hf1, hf2⟩ := h12 k
      rcases hst : blockLogRippleStep^[k] ((base, s, r), (e, B, useShift), (0, initCarry)) with
        ⟨p1, ⟨e1, B1, sh1⟩, ⟨b1, c1⟩⟩
      rw [hst] at hf1 hf2 ih
      dsimp only at hf1 hf2 ih
      rcases hf1 with rfl
      rcases hf2 with ⟨rfl, rfl, rfl⟩
      dsimp only [blockLogRippleStep]
      have hb1 : b1 = _ := congrArg Prod.fst ih
      have hc1 : c1 = _ := congrArg Prod.snd ih
      exact Prod.ext (by dsimp only; rw [hb1]) (by dsimp only; rw [hb1, hc1])
  have hrk_eq : (blockLogRippleStep^[B] ((base, s, r), (e, B, false), (0, s + 1))).2.2.2 =
      crtRank ps rz B := by
    have hrip := congrArg Prod.snd (hrip_iter false (s + 1) B)
    rw [hrip]
    have hfun : ∀ k ≤ B,
        ((fun st : ℕ × ℕ => (st.1 + 1,
          (st.2 + (blockLogColSum base s r e B st.1 +
            if false && decide (st.1 = B - 1) then 1 else 0)) / 2))^[k] (0, s + 1)) =
        ((fun st : ℕ × ℕ => (st.1 + 1,
          (st.2 + ∑ u : Fin (s + 1), ((crtDyadicTerm ps rz B u).testBit st.1).toNat) / 2))^[k]
          (0, s + 1)) := by
      intro k hk; induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
        have hfst : ∀ t, ((fun st : ℕ × ℕ => (st.1 + 1,
            (st.2 + ∑ u : Fin (s + 1), ((crtDyadicTerm ps rz B u).testBit st.1).toNat) / 2))^[t]
            (0, s + 1)).1 = t := by
          intro t; induction t with
          | zero => rfl
          | succ t iht => rw [Function.iterate_succ_apply']; dsimp only; rw [iht]
        rw [hfst k, hcol_eq k (by omega)]
        simp
    rw [hfun B le_rfl]
    exact rippleAddDiv2Pow_eq Finset.univ (crtDyadicTerm ps rz B)
      (fun u _ => crtDyadicTerm_lt (hp u).pos) (s + 1)
  have hq1_eq : (blockLogRippleStep^[B] ((base, s, r), (e, B, true), (0, 0))).2.2.2 =
      (2 ^ (B - 1) + crtDyadicSum ps rz B) / 2 ^ B := by
    have hrip := congrArg Prod.snd (hrip_iter true 0 B)
    rw [hrip]
    have hfun : ∀ k ≤ B,
        ((fun st : ℕ × ℕ => (st.1 + 1,
          (st.2 + (blockLogColSum base s r e B st.1 +
            if true && decide (st.1 = B - 1) then 1 else 0)) / 2))^[k] (0, 0)) =
        ((fun st : ℕ × ℕ => (st.1 + 1,
          (st.2 + ((∑ u : Fin (s + 1), ((crtDyadicTerm ps rz B u).testBit st.1).toNat) +
            if st.1 = B - 1 then 1 else 0)) / 2))^[k] (0, 0)) := by
      intro k hk; induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
        have hfst : ∀ t, ((fun st : ℕ × ℕ => (st.1 + 1,
            (st.2 + ((∑ u : Fin (s + 1), ((crtDyadicTerm ps rz B u).testBit st.1).toNat) +
              if st.1 = B - 1 then 1 else 0)) / 2))^[t] (0, 0)).1 = t := by
          intro t; induction t with
          | zero => rfl
          | succ t iht => rw [Function.iterate_succ_apply']; dsimp only; rw [iht]
        rw [hfst k, hcol_eq k (by omega)]
        simp
    rw [hfun B le_rfl]
    have hB1 : 1 ≤ B := by dsimp only [B, blockLogPrec]; omega
    simpa [crtDyadicSum_eq_sum, zero_add, rippleAddDiv2Pow_eq_iterate] using
      rippleAddDiv2Pow_with_shift Finset.univ
        (crtDyadicTerm ps rz B) (fun u _ => crtDyadicTerm_lt (hp u).pos)
        (show B - 1 < B by omega) 0
  unfold blockLogTest
  dsimp only
  rw [hrk_eq, hq1_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact crtHalfTest_iff (by omega) hp hodd hinj (by dsimp only [B, blockLogPrec]; omega)
    hBbig hDltQ he

/-- Exactness of `blockLog`: for `s ≥ 1`, `blockLog base s r = Nat.log 2 (blockMod base s r)`. -/
theorem blockLog_eq {base s r : ℕ} (hs : 1 ≤ s) :
    blockLog base s r = Nat.log 2 (blockMod base s r) := by
  set D := blockMod base s r
  set L := Nat.log 2 D
  set w := Nat.log2 (oddPrimeBound (base + (r + 1) * s + s)) + 1
  have hDpos : 0 < D := lt_of_lt_of_le (by positivity) (blockMod_ge_three_pow base s r)
  have hDlt : D < 2 ^ (s * w) := by
    have hfac : ∀ u ∈ Finset.range s, blockPrime base s r u < 2 ^ w := by
      intro u hu
      have hul : u < s := Finset.mem_range.mp hu
      rw [blockPrime_eq]
      have h1 := oddPrime_le_bound (base + r * s + u)
      have h2 : oddPrimeBound (base + r * s + u) ≤ oddPrimeBound (base + (r + 1) * s + s) :=
        oddPrimeBound_mono (by nlinarith)
      have h3 : oddPrimeBound (base + (r + 1) * s + s) < 2 ^ w := by
        dsimp only [w]; rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self one_lt_two _
      exact lt_of_le_of_lt (h1.trans h2) h3
    calc D < ∏ _u ∈ Finset.range s, 2 ^ w :=
          prod_lt_prod_nat (Finset.nonempty_range_iff.mpr (by omega))
            (fun u _ => (oddPrime_prime _).pos) hfac
      _ = (2 ^ w) ^ s := by simp
      _ = 2 ^ (s * w) := by rw [← pow_mul, mul_comm]
  have hLlt : L < s * w := Nat.log_lt_of_lt_pow hDpos.ne' hDlt
  have hinv : ∀ k, blockLogScanStep^[k] ((base, s, r), (0, false)) =
      ((base, s, r), (min k L, decide (L < k))) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      dsimp only [blockLogScanStep]
      rcases lt_trichotomy k L with hlt | heq | hgt
      · have hnot : ¬ L < k := by omega
        have hmin : min k L = k := Nat.min_eq_left hlt.le
        have hle : 2 ^ (k + 1) ≤ D :=
          (Nat.pow_le_pow_right (by decide) (by omega : k + 1 ≤ L)).trans
            (Nat.pow_log_le_self 2 hDpos.ne')
        have htest := blockLogTest_eq (base := base) (s := s) (r := r) (e := k + 1) hs (by omega)
        rw [decide_eq_false hnot, hmin, htest, decide_eq_true hle]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Nat.min_eq_left (by omega : k + 1 ≤ L), decide_eq_false (by omega : ¬ L < k + 1)]
      · subst heq
        have hnot : ¬ L < L := lt_irrefl _
        have h2L : 2 ^ L ≤ D := Nat.pow_log_le_self 2 hDpos.ne'
        have hgtD : D < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self one_lt_two D
        have h2L1 : 2 ^ (L + 1) ≤ 2 * D := by rw [pow_succ]; omega
        have htest := blockLogTest_eq (base := base) (s := s) (r := r) (e := L + 1) hs h2L1
        rw [decide_eq_false hnot, min_self, htest, decide_eq_false (by omega : ¬ 2 ^ (L + 1) ≤ D)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Nat.min_eq_right (Nat.le_succ L), decide_eq_true (Nat.lt_succ_self L)]
      · rw [decide_eq_true hgt]
        simp only [↓reduceIte]
        rw [Nat.min_eq_right hgt.le, Nat.min_eq_right (by omega : L ≤ k + 1),
          decide_eq_true (by omega : L < k + 1)]
  unfold blockLog
  dsimp only
  rw [hinv (s * w)]
  exact Nat.min_eq_right hLlt.le

/-- `blockLogPrec` is computable in linear space. -/
theorem blockLogPrec_inSpace :
    ComputableInSpace (fun p : ℕ × ℕ × ℕ => blockLogPrec p.1 p.2.1 p.2.2)
      encNat3 encNat fun p => (encNat3 p).length := by
  have hb := fst encNat encNat2
  have hs := fst' (snd encNat encNat2)
  have hr := snd' (snd encNat encNat2)
  have hs1 := budget_natSucc hs
  have harg := budget_natAdd (budget_natAdd hb (budget_natMul (budget_natSucc hr) hs)) hs
  have hw := budget_natSucc (budget_natLog2 (budget_oddPrimeBound harg))
  exact budget_natAdd (budget_natAdd (budget_natMul hs1 hw) hs1) (bNatConst 4)

/-- `blockLogColSum` is computable in linear space. -/
theorem blockLogColSum_inSpace :
    ComputableInSpace
      (fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
        blockLogColSum p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encNat3 encNat3) encNat fun p => (encPair encNat3 encNat3 p).length := by
  let encSt := encPair encNat3 (encPair encNat3 encNat2)
  have hstep : ComputableInSpace blockLogColStep encSt encSt fun st => (encSt st).length := by
    have h1 := fst encNat3 (encPair encNat3 encNat2)
    have h23 := snd encNat3 (encPair encNat3 encNat2)
    have h2 := fst' h23
    have h3 := snd' h23
    have hb := fst' h1; have hs := fst' (snd' h1); have hr := snd' (snd' h1)
    have he := fst' h2; have hB := fst' (snd' h2); have hbit := snd' (snd' h2)
    have hu := fst' h3; have hacc := snd' h3
    have hqBase := budget_natAdd hb (budget_natMul (budget_natSucc hr) hs)
    have hp := budget_nthOddPrime (budget_natAdd hqBase hu)
    have hdMod := budget_sliceProdMod (budget_natAdd hb (budget_natMul hr hs)) hs hp
    have hp2 := budget_modPowSafe (bNatConst 2) he hp
    have hz := budget_natMod (budget_natAdd hdMod (budget_natSub hp hp2)) hp
    have hdb := budget_sliceDyadicBit hqBase (budget_natSucc hs) hu hz hB hbit
    exact budget_prod h1 (budget_prod h2 (budget_prod (budget_natSucc hu) (budget_natAdd hacc hdb)))
  have h1 := fst encNat3 encNat3
  have hs := fst' (snd' h1)
  have hinit : ComputableInSpace
      (fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => (p.1, p.2, (0, 0)))
      (encPair encNat3 encNat3) encSt fun p => (encPair encNat3 encNat3 p).length :=
    budget_prod h1 (budget_prod (snd encNat3 encNat3) (budget_const (encB := encNat2) (0, 0)))
  have hiter := budget_iterate
    (n := fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => p.1.2.1 + 1)
    (init := fun p => (p.1, p.2, (0, 0))) (step := blockLogColStep)
    (B := fun p => 16 * ((encPair encNat3 encNat3 p).length + 1))
    (budget_natSucc hs) hinit hstep
    (fun p k hk => by
      rcases p with ⟨⟨base, s, r⟩, ⟨e, B, b⟩⟩
      rw [blockLogColStep_iter]
      have hsum_le : (∑ u ∈ Finset.range k,
          sliceDyadicBit (base + (r + 1) * s) (s + 1) u
            ((sliceProdMod (base + r * s) s (oddPrime (base + (r + 1) * s + u)) +
              (oddPrime (base + (r + 1) * s + u) -
                modPowSafe 2 e (oddPrime (base + (r + 1) * s + u)))) %
              oddPrime (base + (r + 1) * s + u)) B b) ≤ k := by
        calc _ ≤ ∑ _u ∈ Finset.range k, 1 := Finset.sum_le_sum fun u _ => sliceDyadicBit_le_one ..
          _ = k := by simp
      have hl1 : (encNat k).length ≤ (encNat s).length + 2 :=
        (length_encNat_le_log2_add_two hk).trans
          (Nat.add_le_add_right (natLog2_le_length_encNat s) 2)
      have hl2 : (encNat (∑ u ∈ Finset.range k, _)).length ≤ (encNat s).length + 2 :=
        (length_encNat_mono hsum_le).trans hl1
      enc_len [encSt] at hl1 hl2 ⊢)
    (linear_mul 16)
  exact snd' (snd' (snd' hiter))

private theorem length_encNat_blockLogPrec_le (base s r : ℕ) :
    (encNat (blockLogPrec base s r)).length ≤
      16 * ((encNat3 (base, s, r)).length + 1) + 48 := by
  set S := base + s + r
  have hB_le := blockLogPrec_le_poly base s r
  have hSlog : Nat.log2 S + 1 ≤
      (encNat base).length + (encNat s).length + (encNat r).length + 5 := by
    have h1 := log2_add_le (base + s) r
    have h2 := log2_add_le base s
    have ha := natLog2_le_length_encNat base
    have hb := natLog2_le_length_encNat s
    have hc := natLog2_le_length_encNat r
    dsimp only [S]
    omega
  have hmp := length_encNat_le_of_le_mul_pow (A := 32) (D := 2) (L := S) hB_le
  have hs32 : Nat.size 32 = 6 := by decide
  rw [hs32] at hmp
  have hlen3 : (encNat base).length + (encNat s).length + (encNat r).length ≤
      (encNat3 (base, s, r)).length := by enc_len
  omega

/-- `blockLogTest` is computable in linear space. -/
theorem blockLogTest_inSpace :
    ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × ℕ => blockLogTest p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair encNat3 encNat) encBool fun p => (encPair encNat3 encNat p).length := by
  let encCfg := encPair encNat (encPair encNat encBool)
  let encSt := encPair encNat3 (encPair encCfg encNat2)
  have hstep : ComputableInSpace blockLogRippleStep encSt encSt fun st => (encSt st).length := by
    have h1 := fst encNat3 (encPair encCfg encNat2)
    have h23 := snd encNat3 (encPair encCfg encNat2)
    have h2 := fst' h23; have h3 := snd' h23
    have he := fst' h2; have hB := fst' (snd' h2); have hsh := snd' (snd' h2)
    have hb := fst' h3; have hc := snd' h3
    have hcs0 := budget_comp_linear blockLogColSum_inSpace
      (budget_prod h1 (budget_prod he (budget_prod hB hb)))
    have hcond := budget_finite (encC := encBool) (fun q : Bool × Bool => q.1 && q.2)
      (budget_prod hsh (budget_natEq hb (budget_natPred hB)))
    have hcs := budget_natAdd hcs0 (budget_ite hcond (bNatConst 1) (bNatConst 0))
    have hc' := budget_natDiv (budget_natAdd hc hcs) (bNatConst 2)
    refine (budget_prod h1 (budget_prod h2 (budget_prod (budget_natSucc hb) hc'))).of_enc_eq
      fun st => ?_
    rcases st with ⟨⟨base, s, r⟩, ⟨e, B, sh⟩, ⟨b, c⟩⟩
    rfl
  have h1 := fst encNat3 encNat
  have he := snd encNat3 encNat
  have hs := fst' (snd' h1)
  have hB := budget_comp_linear blockLogPrec_inSpace h1
  have hrun (useShift : Bool) (initCarry : (ℕ × ℕ × ℕ) × ℕ → ℕ)
      (hinitC : ComputableInSpace initCarry (encPair encNat3 encNat) encNat
        fun p => (encPair encNat3 encNat p).length)
      (hC_le : ∀ p, initCarry p ≤ p.1.2.1 + 1) :
      ComputableInSpace
        (fun p : (ℕ × ℕ × ℕ) × ℕ =>
          (blockLogRippleStep^[blockLogPrec p.1.1 p.1.2.1 p.1.2.2]
            (p.1, (p.2, blockLogPrec p.1.1 p.1.2.1 p.1.2.2, useShift), (0, initCarry p))).2.2.2)
        (encPair encNat3 encNat) encNat fun p => (encPair encNat3 encNat p).length := by
    have hinit : ComputableInSpace
        (fun p : (ℕ × ℕ × ℕ) × ℕ =>
          (p.1, (p.2, blockLogPrec p.1.1 p.1.2.1 p.1.2.2, useShift), (0, initCarry p)))
        (encPair encNat3 encNat) encSt fun p => (encPair encNat3 encNat p).length :=
      budget_prod h1 (budget_prod (budget_prod he (budget_prod hB (bBoolConst useShift)))
        (budget_prod (bNatConst 0) hinitC))
    have hiter := budget_iterate
      (n := fun p : (ℕ × ℕ × ℕ) × ℕ => blockLogPrec p.1.1 p.1.2.1 p.1.2.2)
      (init := fun p =>
        (p.1, (p.2, blockLogPrec p.1.1 p.1.2.1 p.1.2.2, useShift), (0, initCarry p)))
      (step := blockLogRippleStep)
      (B := fun p => 512 * ((encPair encNat3 encNat p).length + 1))
      hB hinit hstep
      (fun p k hk => by
        rcases p with ⟨⟨base, s, r⟩, e⟩
        dsimp only at hk ⊢
        have hinv : ∀ t,
            let st := blockLogRippleStep^[t]
              ((base, s, r), (e, blockLogPrec base s r, useShift), (0, initCarry ((base, s, r), e)))
            st.1 = (base, s, r) ∧ st.2.1 = (e, blockLogPrec base s r, useShift) ∧
            st.2.2.1 = t ∧ st.2.2.2 ≤ s + 2 := by
          intro t; induction t with
          | zero =>
            have hC := hC_le ((base, s, r), e)
            dsimp only at hC
            refine ⟨rfl, rfl, rfl, ?_⟩
            simpa only [Function.iterate_zero, id_eq] using hC.trans (by omega)
          | succ t iht =>
            rw [Function.iterate_succ_apply']
            obtain ⟨i1, i2, i3, i4⟩ := iht
            rcases hst : blockLogRippleStep^[t]
                ((base, s, r), (e, blockLogPrec base s r, useShift),
                  (0, initCarry ((base, s, r), e))) with
              ⟨p1, ⟨e1, B1, sh1⟩, ⟨b1, c1⟩⟩
            rw [hst] at i1 i2 i3 i4
            dsimp only at i1 i2 i3 i4
            rcases i1 with rfl
            rcases i2 with ⟨rfl, rfl, rfl⟩
            dsimp only [blockLogRippleStep]
            rw [i3]
            refine ⟨rfl, rfl, rfl, ?_⟩
            have hcs_le : blockLogColSum base s r e (blockLogPrec base s r) t ≤ s + 1 := by
              unfold blockLogColSum
              rw [blockLogColStep_iter]
              calc _ ≤ ∑ _u ∈ Finset.range (s + 1), 1 :=
                    Finset.sum_le_sum fun _ _ => sliceDyadicBit_le_one ..
                _ = s + 1 := by simp
            have hadd :
                (if useShift && decide (t = blockLogPrec base s r - 1) then 1 else 0) ≤ 1 := by
              split_ifs <;> omega
            omega
        obtain ⟨i1, i2, i3, i4⟩ := hinv k
        set st0 := ((base, s, r), (e, blockLogPrec base s r, useShift),
          (0, initCarry ((base, s, r), e)))
        have hBlen := length_encNat_blockLogPrec_le base s r
        have hlk : (encNat k).length ≤ (encNat (blockLogPrec base s r)).length :=
          length_encNat_mono hk
        have hlc : (encNat (blockLogRippleStep^[k] st0).2.2.2).length ≤ (encNat s).length + 2 := by
          have hs_lt : s < 2 ^ (encNat s).length := by
            rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.lt_size_self s
          have hlt2 : s + 2 < 2 ^ ((encNat s).length + 2) := by
            have : 1 ≤ 2 ^ (encNat s).length := Nat.one_le_two_pow
            rw [pow_add]; omega
          exact length_encNat_le_of_lt_two_pow (lt_of_le_of_lt i4 hlt2)
        have hst_eq : blockLogRippleStep^[k] st0 =
            ((base, s, r), (e, blockLogPrec base s r, useShift),
              (k, (blockLogRippleStep^[k] st0).2.2.2)) := by
          ext <;> simp [i1, i2, i3, st0]
        change (encSt (blockLogRippleStep^[k] st0)).length ≤ _
        rw [hst_eq]
        enc_len [encSt, encCfg] at hBlen hlk hlc ⊢)
      (linear_mul 512)
    exact snd' (snd' (snd' hiter))
  exact budget_natEq
    (hrun true (fun _ => 0) (bNatConst 0) (fun _ => Nat.zero_le _))
    (hrun false (fun p => p.1.2.1 + 1) (budget_natSucc hs) (fun _ => le_rfl))

/-- `blockLog` is computable in linear space. -/
theorem blockLog_inSpace :
    ComputableInSpace (fun p : ℕ × ℕ × ℕ => blockLog p.1 p.2.1 p.2.2)
      encNat3 encNat fun p => (encNat3 p).length := by
  let encSt := encPair encNat3 (encPair encNat encBool)
  have hstep : ComputableInSpace blockLogScanStep encSt encSt fun st => (encSt st).length := by
    have h1 := fst encNat3 (encPair encNat encBool)
    have h2 := snd encNat3 (encPair encNat encBool)
    have he := fst' h2; have hst := snd' h2
    have htest := budget_comp_linear blockLogTest_inSpace (budget_prod h1 (budget_natSucc he))
    have hbranch := budget_ite htest
      (budget_prod h1 (budget_prod (budget_natSucc he) (bBoolConst false)))
      (budget_prod h1 (budget_prod he (bBoolConst true)))
    refine (budget_ite hst (inSpace_id encSt) hbranch).of_enc_eq fun st => ?_
    rcases st with ⟨p, e, stopped⟩
    unfold blockLogScanStep
    cases stopped <;> simp
  have h1 := inSpace_id encNat3
  have hb := fst encNat encNat2; have hs := fst' (snd encNat encNat2)
  have hr := snd' (snd encNat encNat2)
  have harg := budget_natAdd (budget_natAdd hb (budget_natMul (budget_natSucc hr) hs)) hs
  have hw := budget_natSucc (budget_natLog2 (budget_oddPrimeBound harg))
  have hinit : ComputableInSpace (fun p : ℕ × ℕ × ℕ => (p, (0, false)))
      encNat3 encSt fun p => (encNat3 p).length :=
    budget_prod h1 (budget_const (encB := encPair encNat encBool) (0, false))
  have hiter := budget_iterate
    (n := fun p : ℕ × ℕ × ℕ =>
      p.2.1 * (Nat.log2 (oddPrimeBound (p.1 + (p.2.2 + 1) * p.2.1 + p.2.1)) + 1))
    (init := fun p => (p, (0, false))) (step := blockLogScanStep)
    (B := fun p => 256 * ((encNat3 p).length + 1))
    (budget_natMul hs hw) hinit hstep
    (fun p k hk => by
      rcases p with ⟨base, s, r⟩
      have hinv : ∀ t, (blockLogScanStep^[t] ((base, s, r), (0, false))).1 = (base, s, r) ∧
          (blockLogScanStep^[t] ((base, s, r), (0, false))).2.1 ≤ t := by
        intro t; induction t with
        | zero => exact ⟨rfl, le_rfl⟩
        | succ t iht =>
          rw [Function.iterate_succ_apply']
          rcases hst : blockLogScanStep^[t] ((base, s, r), (0, false)) with ⟨p1, e1, st1⟩
          rw [hst] at iht
          dsimp only [blockLogScanStep] at iht ⊢
          split_ifs
          · exact ⟨iht.1, iht.2.trans (Nat.le_succ _)⟩
          · exact ⟨iht.1, by dsimp only; omega⟩
          · exact ⟨iht.1, iht.2.trans (Nat.le_succ _)⟩
      obtain ⟨i1, i2⟩ := hinv k
      have hk' : k ≤ s * (Nat.log2 (oddPrimeBound (base + (r + 1) * s + s)) + 1) := hk
      have hSw_le : s * (Nat.log2 (oddPrimeBound (base + (r + 1) * s + s)) + 1) ≤
          blockLogPrec base s r := by
        unfold blockLogPrec
        dsimp only
        have h1 := Nat.mul_le_mul_right
          (Nat.log2 (oddPrimeBound (base + (r + 1) * s + s)) + 1) (show s ≤ s + 1 by omega)
        omega
      have hle_B : (blockLogScanStep^[k] ((base, s, r), (0, false))).2.1 ≤
          blockLogPrec base s r := (i2.trans hk').trans hSw_le
      have hle_enc : (encNat (blockLogScanStep^[k] ((base, s, r), (0, false))).2.1).length ≤
          16 * ((encNat3 (base, s, r)).length + 1) + 48 :=
        (length_encNat_mono hle_B).trans (length_encNat_blockLogPrec_le base s r)
      have hpair_eq : blockLogScanStep^[k] ((base, s, r), (0, false)) =
          ((base, s, r), ((blockLogScanStep^[k] ((base, s, r), (0, false))).2.1,
            (blockLogScanStep^[k] ((base, s, r), (0, false))).2.2)) := by
        ext <;> simp [i1]
      rw [hpair_eq]
      enc_len [encSt] at hle_enc ⊢)
    (linear_mul 256)
  exact fst' (snd' hiter)

theorem budget_blockLog {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {base s r : α → ℕ} (hb : ComputableInSpace base encIn encNat Bs)
    (hs : ComputableInSpace s encIn encNat Bs) (hr : ComputableInSpace r encIn encNat Bs) :
    ComputableInSpace (fun x => blockLog (base x) (s x) (r x)) encIn encNat Bs :=
  (budget_comp_linear (g := fun p : ℕ × ℕ × ℕ => blockLog p.1 p.2.1 p.2.2)
    blockLog_inSpace (budget_prod hb (budget_prod hs hr))).of_enc_eq fun _ => rfl

end CslibFrontier.CRR
