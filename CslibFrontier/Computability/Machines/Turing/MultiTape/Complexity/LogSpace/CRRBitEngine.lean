module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CRRArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oracle-Driven Logarithmic-Space CRR Bit-Extraction Engine

A reusable `O(log (base + N))`-bit oracle state machine (`CRRBitState`, `crrBitStep`) that
extracts binary bit `K` of any integer `x < 2 ^ N` by requesting `x % oddPrime (base + idx)`
one prime at a time. It serves as the shared bit-extraction core for:

1. logarithmic-space Chinese remainder representation (CRR) to binary conversion,
2. base-`q` modular division and register arithmetic, and
3. exact binary walk-count output from Algorithm 1 and Algorithm 2.

## Main definitions

* `CslibFrontier.CRR.crrBitPrec`: polynomial dyadic precision sufficient for
  `crrBit_exact_parity_coeff`.
* `CslibFrontier.CRR.crrBlockMult`: telescoping block multiplier modulo `q`.
* `CslibFrontier.CRR.CRRBitState`, `crrBitInit`, `crrBitStep`, `crrBitSteps`, `crrBitRun`:
  oracle-driven CRR bit-extraction engine.

## Main results

* `CslibFrontier.CRR.crrBitPrec_inSpace`, `crrBlockMult_inSpace`, `crrBitStep_inSpace`:
  linear-in-bit-length space bounds for the precision, multiplier, and transition step.
* `CslibFrontier.CRR.crrBitEngine_correct`: exact halting time, bit output `x.testBit K`,
  and polynomial field bounds on every intermediate state.
-/

public section

namespace CslibFrontier.CRR

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Finset

/-- Sufficient dyadic precision `B` for `crrBit_exact_parity_coeff` with offset `base`,
bit-width bound `N`, and bit index `K`. Polynomial in `base + N + K`. -/
@[expose] def crrBitPrec (base N K : ℕ) : ℕ :=
  let s := K + 1
  let T := N + 4
  let w := Nat.log2 (oddPrimeBound (base + T * s)) + 1
  K + 4 + 2 * (Nat.log2 T + 1) + (Nat.log2 s + 1) + T * s * w + 4

theorem crrBitPrec_ge (base N K : ℕ) : K + 2 ≤ crrBitPrec base N K := by
  unfold crrBitPrec; dsimp only; omega

theorem crrBitPrec_big (base N K : ℕ) :
    16 * 2 ^ K * (N + 4) * ((N + 4) * (K + 1)) *
      (∏ r ∈ Finset.range (N + 4), blockMod base (K + 1) r) <
      2 ^ crrBitPrec base N K := by
  set s := K + 1
  set T := N + 4
  set w := Nat.log2 (oddPrimeBound (base + T * s)) + 1
  have hprod_eq : ∏ r ∈ Finset.range T, blockMod base s r =
      ∏ idx ∈ Finset.range (T * s), oddPrime (base + idx) := by
    have haux : ∀ n, ∏ r ∈ Finset.range n, blockMod base s r =
        ∏ idx ∈ Finset.range (n * s), oddPrime (base + idx) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.prod_range_succ, ih, Nat.succ_mul, Finset.prod_range_add]
        congr 1
        rw [blockMod_eq_prod]
        simp_rw [blockPrime_eq]
        refine Finset.prod_congr rfl fun j _ => by simp [add_assoc]
    exact haux T
  have hP_lt : ∏ r ∈ Finset.range T, blockMod base s r < 2 ^ (T * s * w) := by
    rw [hprod_eq]
    have hfac : ∀ idx ∈ Finset.range (T * s), oddPrime (base + idx) < 2 ^ w := by
      intro idx hidx
      have hil : idx < T * s := Finset.mem_range.mp hidx
      have h1 := oddPrime_le_bound (base + idx)
      have h2 : oddPrimeBound (base + idx) ≤ oddPrimeBound (base + T * s) :=
        oddPrimeBound_mono (by omega)
      have h3 : oddPrimeBound (base + T * s) < 2 ^ w := by
        dsimp only [w]; rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self one_lt_two _
      exact lt_of_le_of_lt (h1.trans h2) h3
    calc ∏ idx ∈ Finset.range (T * s), oddPrime (base + idx)
        < ∏ _idx ∈ Finset.range (T * s), 2 ^ w :=
          prod_lt_prod_nat (Finset.nonempty_range_iff.mpr (by positivity))
            (fun _ _ => (oddPrime_prime _).pos) hfac
      _ = (2 ^ w) ^ (T * s) := by simp
      _ = 2 ^ (T * s * w) := by rw [← pow_mul, mul_comm]
  have hT_lt : T < 2 ^ (Nat.log2 T + 1) := Nat.lt_log2_self
  have hs_lt : s < 2 ^ (Nat.log2 s + 1) := Nat.lt_log2_self
  have hcoef_lt : 16 * 2 ^ K * T * (T * s) <
      2 ^ (K + 4 + 2 * (Nat.log2 T + 1) + (Nat.log2 s + 1) + 4) := by
    have h1 : T * (T * s) <
        2 ^ (Nat.log2 T + 1) * (2 ^ (Nat.log2 T + 1) * 2 ^ (Nat.log2 s + 1)) :=
      Nat.mul_lt_mul'' hT_lt (Nat.mul_lt_mul'' hT_lt hs_lt)
    have h2 : 16 * 2 ^ K * (T * (T * s)) <
        (16 * 2 ^ K) * (2 ^ (Nat.log2 T + 1) * (2 ^ (Nat.log2 T + 1) * 2 ^ (Nat.log2 s + 1))) :=
      Nat.mul_lt_mul_of_pos_left h1 (by positivity)
    have h3 : (16 * 2 ^ K) * (2 ^ (Nat.log2 T + 1) *
        (2 ^ (Nat.log2 T + 1) * 2 ^ (Nat.log2 s + 1))) ≤
        2 ^ (K + 4 + 2 * (Nat.log2 T + 1) + (Nat.log2 s + 1) + 4) := by
      have hpow : (16 * 2 ^ K) * (2 ^ (Nat.log2 T + 1) *
          (2 ^ (Nat.log2 T + 1) * 2 ^ (Nat.log2 s + 1))) =
          2 ^ (K + 4 + 2 * (Nat.log2 T + 1) + (Nat.log2 s + 1)) := by
        rw [show 16 = 2 ^ 4 by decide, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
        congr 1; ring
      rw [hpow]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    calc 16 * 2 ^ K * T * (T * s) = 16 * 2 ^ K * (T * (T * s)) := by ring
      _ < _ := lt_of_lt_of_le h2 h3
  calc 16 * 2 ^ K * T * (T * s) * (∏ r ∈ Finset.range T, blockMod base s r)
      < 2 ^ (K + 4 + 2 * (Nat.log2 T + 1) + (Nat.log2 s + 1) + 4) * 2 ^ (T * s * w) :=
        Nat.mul_lt_mul'' hcoef_lt hP_lt
    _ = 2 ^ crrBitPrec base N K := by
        rw [← pow_add]; unfold crrBitPrec; dsimp only; congr 1; ring

theorem crrBitPrec_le_poly (base N K : ℕ) :
    crrBitPrec base N K ≤ 128 * (base + N + K + 4) ^ 3 := by
  set S := base + N + K + 4
  set s := K + 1
  set T := N + 4
  have hS4 : 4 ≤ S := by omega
  have hTs : T * s ≤ S ^ 2 := by
    have := Nat.mul_le_mul (show T ≤ S by omega) (show s ≤ S by omega)
    rwa [← sq] at this
  have harg : base + T * s ≤ 2 * S ^ 2 := by
    have : S ≤ S ^ 2 := Nat.le_self_pow (by decide) S
    omega
  have hob : oddPrimeBound (base + T * s) ≤ 64 * S ^ 4 := by
    set A := base + T * s
    rw [oddPrimeBound_eq]
    have hlogA : Nat.log 2 (A + 3) ≤ A + 3 := Nat.log_le_self 2 _
    have hS2 : 16 ≤ S ^ 2 := by nlinarith
    have hA3 : A + 3 ≤ 5 * S ^ 2 := by omega
    have h2 : 2 * (A + 3) + 4 ≤ 12 * S ^ 2 := by omega
    have hmul := Nat.mul_le_mul hA3 h2
    have hpow : (5 * S ^ 2) * (12 * S ^ 2) = 60 * S ^ 4 := by ring
    have hstep1 : (A + 3) * (2 * Nat.log 2 (A + 3) + 4) ≤ (A + 3) * (2 * (A + 3) + 4) :=
      Nat.mul_le_mul_left (A + 3) (by omega)
    exact hstep1.trans (hmul.trans (by omega))
  have hw : Nat.log2 (oddPrimeBound (base + T * s)) + 1 ≤ 8 * S := by
    have h1 := Nat.log_mono_right (b := 2) hob
    have hlt : 64 * S ^ 4 < 2 ^ (6 + 4 * S) := by
      have hlt1 : S < 2 ^ S := Nat.lt_two_pow_self
      have hpow4 : S ^ 4 < 2 ^ (4 * S) := by
        calc S ^ 4 < (2 ^ S) ^ 4 := Nat.pow_lt_pow_left hlt1 (by decide)
          _ = 2 ^ (4 * S) := by rw [← pow_mul, mul_comm]
      calc 64 * S ^ 4 < 64 * 2 ^ (4 * S) := Nat.mul_lt_mul_of_pos_left hpow4 (by decide)
        _ = 2 ^ (6 + 4 * S) := by rw [pow_add]; norm_num
    have h2 : Nat.log 2 (64 * S ^ 4) < 6 + 4 * S := Nat.log_lt_of_lt_pow (by positivity) hlt
    have h12 : Nat.log 2 (oddPrimeBound (base + T * s)) < 6 + 4 * S := lt_of_le_of_lt h1 h2
    rw [Nat.log2_eq_log_two]
    omega
  have hTsw : T * s * (Nat.log2 (oddPrimeBound (base + T * s)) + 1) ≤ 8 * S ^ 3 := by
    have h1 := Nat.mul_le_mul hTs hw
    have h2 : S ^ 2 * (8 * S) = 8 * S ^ 3 := by ring
    omega
  have hlogT : Nat.log2 T ≤ S := by
    rw [Nat.log2_eq_log_two]; exact (Nat.log_le_self 2 T).trans (by omega)
  have hlogs : Nat.log2 s ≤ S := by
    rw [Nat.log2_eq_log_two]; exact (Nat.log_le_self 2 s).trans (by omega)
  have hS1 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S (by omega)
  have hS1' : S ≤ S ^ 3 := Nat.le_self_pow (by decide) S
  unfold crrBitPrec
  dsimp only
  dsimp only [s, T] at hTsw hlogT hlogs
  omega

theorem crrBitPrec_inSpace :
    ComputableInSpace (fun p : ℕ × ℕ × ℕ => crrBitPrec p.1 p.2.1 p.2.2)
      encNat3 encNat fun p => (encNat3 p).length := by
  have hb := fst encNat encNat2; have hN := fst' (snd encNat encNat2)
  have hK := snd' (snd encNat encNat2)
  have hs := budget_natSucc hK
  have hT := budget_natAdd hN (bNatConst 4)
  have hTs := budget_natMul hT hs
  have hw := budget_natSucc (budget_natLog2 (budget_oddPrimeBound (budget_natAdd hb hTs)))
  have ht1 := budget_natAdd hK (bNatConst 4)
  have ht2 := budget_natMul (bNatConst 2) (budget_natSucc (budget_natLog2 hT))
  have ht3 := budget_natSucc (budget_natLog2 hs)
  exact budget_natAdd (budget_natAdd (budget_natAdd (budget_natAdd ht1 ht2) ht3)
    (budget_natMul hTs hw)) (bNatConst 4)

theorem budget_crrBitPrec {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {base N K : α → ℕ} (hb : ComputableInSpace base encIn encNat Bs)
    (hN : ComputableInSpace N encIn encNat Bs) (hK : ComputableInSpace K encIn encNat Bs) :
    ComputableInSpace (fun x => crrBitPrec (base x) (N x) (K x)) encIn encNat Bs :=
  (budget_comp_linear (g := fun p : ℕ × ℕ × ℕ => crrBitPrec p.1 p.2.1 p.2.2)
    crrBitPrec_inSpace (budget_prod hb (budget_prod hN hK))).of_enc_eq fun _ => rfl

/-- One step of `crrBlockMult`: accumulates `(D_r - 2 ^ L_r) % q` for `r = 0 .. j - 1`. -/
@[expose] def crrBlockMultStep (st : (ℕ × ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ × ℕ) × (ℕ × ℕ) :=
  let (base, K, q) := st.1
  let (r, acc) := st.2
  let dMod := sliceProdMod (base + r * (K + 1)) (K + 1) q
  let p2Mod := modPowSafe 2 (blockLog base (K + 1) r) q
  let fac := (dMod + (q - p2Mod)) % q
  (st.1, (r + 1, (acc * fac) % q))

/-- Multiplier `((∏_{r < j} (D_r - 2 ^ L_r)) * 2 ^ (L_j - K)) % q` (returns `0` if `q = 0`). -/
@[expose] def crrBlockMult (base K j q : ℕ) : ℕ :=
  if q = 0 then 0
  else
    let pref := (crrBlockMultStep^[j] ((base, K, q), (0, 1 % q))).2.2
    let shift := modPowSafe 2 (blockLog base (K + 1) j - K) q
    (pref * shift) % q

private theorem crrBlockMultStep_iter (base K q j : ℕ) (hq : 0 < q) :
    crrBlockMultStep^[j] ((base, K, q), (0, 1 % q)) =
      ((base, K, q), (j, (∏ r ∈ Finset.range j,
        (blockMod base (K + 1) r - 2 ^ Nat.log 2 (blockMod base (K + 1) r))) % q)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    dsimp only [crrBlockMultStep]
    rw [Finset.prod_range_succ]
    congr 1; congr 1
    rw [sliceProdMod_eq hq, blockLog_eq (by omega), modPowSafe_eq hq]
    set D := blockMod base (K + 1) j
    set P2 := 2 ^ Nat.log 2 D
    have hD_eq : ∏ i ∈ Finset.range (K + 1), oddPrime (base + j * (K + 1) + i) = D := rfl
    rw [hD_eq]
    have hDpos : 0 < D := lt_of_lt_of_le (by positivity) (blockMod_ge_three_pow base (K + 1) j)
    have hle : P2 ≤ D := Nat.pow_log_le_self 2 hDpos.ne'
    have hsub_mod : (D % q + (q - P2 % q)) % q = (D - P2) % q := by
      have h1 : (D - P2) + P2 = D := Nat.sub_add_cancel hle
      have h2 := congrArg (· % q) h1
      rw [Nat.add_mod] at h2
      have hltD : D % q < q := Nat.mod_lt _ hq
      have hltP : P2 % q < q := Nat.mod_lt _ hq
      have hltS : (D - P2) % q < q := Nat.mod_lt _ hq
      have hltA : (D % q + (q - P2 % q)) % q < q := Nat.mod_lt _ hq
      have h3 : ((D % q + (q - P2 % q)) % q + P2 % q) % q = D % q := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show D % q + (q - P2 % q) + P2 % q = D % q + q by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hltD]
      have hEq : ((D % q + (q - P2 % q)) % q + P2 % q) % q =
          ((D - P2) % q + P2 % q) % q := h3.trans h2.symm
      set A := (D % q + (q - P2 % q)) % q
      set C := (D - P2) % q
      set E := P2 % q
      by_cases hAE : A + E < q <;> by_cases hCE : C + E < q
      · rw [Nat.mod_eq_of_lt hAE, Nat.mod_eq_of_lt hCE] at hEq; omega
      · rw [Nat.mod_eq_of_lt hAE, show C + E = (C + E - q) + q by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hEq; omega
      · rw [Nat.mod_eq_of_lt hCE, show A + E = (A + E - q) + q by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hEq; omega
      · rw [show A + E = (A + E - q) + q by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), show C + E = (C + E - q) + q by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hEq; omega
    rw [hsub_mod, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem crrBlockMult_eq {base K j q : ℕ} (hq : 0 < q) :
    crrBlockMult base K j q =
      ((∏ r ∈ Finset.range j,
          (blockMod base (K + 1) r - 2 ^ Nat.log 2 (blockMod base (K + 1) r))) *
        2 ^ (Nat.log 2 (blockMod base (K + 1) j) - K)) % q := by
  unfold crrBlockMult
  rw [ite_eq_right hq.ne', crrBlockMultStep_iter base K q j hq, blockLog_eq (by omega),
    modPowSafe_eq hq]
  dsimp only
  rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem crrBlockMult_inSpace :
    ComputableInSpace (fun p : ℕ × ℕ × ℕ × ℕ => crrBlockMult p.1 p.2.1 p.2.2.1 p.2.2.2)
      encNat4 encNat fun p => (encNat4 p).length := by
  let encSt := encPair encNat3 encNat2
  have hstep : ComputableInSpace crrBlockMultStep encSt encSt fun st => (encSt st).length := by
    have h1 := fst encNat3 encNat2; have h2 := snd encNat3 encNat2
    have hb := fst' h1; have hK := fst' (snd' h1); have hq := snd' (snd' h1)
    have hr := fst' h2; have hacc := snd' h2
    have hs := budget_natSucc hK
    have hd := budget_sliceProdMod (budget_natAdd hb (budget_natMul hr hs)) hs hq
    have hp2 := budget_modPowSafe (bNatConst 2) (budget_blockLog hb hs hr) hq
    have hfac := budget_natMod (budget_natAdd hd (budget_natSub hq hp2)) hq
    exact budget_prod h1 (budget_prod (budget_natSucc hr)
      (budget_natMod (budget_natMul hacc hfac) hq))
  have hb := fst encNat encNat3
  have hK := fst' (snd encNat encNat3)
  have hj := fst' (snd' (snd encNat encNat3))
  have hq := snd' (snd' (snd encNat encNat3))
  have hq0 := budget_natIsZero hq
  have hn : ComputableInSpace (fun p : ℕ × ℕ × ℕ × ℕ => if p.2.2.2 = 0 then 0 else p.2.2.1)
      encNat4 encNat fun p => (encNat4 p).length :=
    (budget_ite hq0 (bNatConst 0) hj).of_enc_eq fun p => by by_cases h : p.2.2.2 = 0 <;> simp [h]
  have hinit : ComputableInSpace
      (fun p : ℕ × ℕ × ℕ × ℕ => ((p.1, p.2.1, p.2.2.2), (0, 1 % p.2.2.2)))
      encNat4 encSt fun p => (encNat4 p).length :=
    budget_prod (budget_prod hb (budget_prod hK hq))
      (budget_prod (bNatConst 0) (budget_natMod (bNatConst 1) hq))
  have hiter := budget_iterate
    (n := fun p : ℕ × ℕ × ℕ × ℕ => if p.2.2.2 = 0 then 0 else p.2.2.1)
    (init := fun p : ℕ × ℕ × ℕ × ℕ => ((p.1, p.2.1, p.2.2.2), (0, 1 % p.2.2.2)))
    (step := crrBlockMultStep)
    (B := fun p => 32 * ((encNat4 p).length + 1))
    hn hinit hstep
    (fun p k hk => by
      rcases p with ⟨base, K, j, q⟩
      rcases Nat.eq_zero_or_pos q with rfl | hqpos
      · have hk0 : k = 0 := by simpa using hk
        subst hk0
        simp only [Function.iterate_zero, id_eq, Nat.mod_zero]
        have h1 : (encNat 1).length = 1 := by decide
        enc_len [encSt] at h1 ⊢
      · rw [crrBlockMultStep_iter base K q k hqpos]
        have hkj : k ≤ j := by simpa [hqpos.ne'] using hk
        have hl1 := length_encNat_mono hkj
        have hl2 := length_encNat_mono
          (Nat.mod_lt (∏ r ∈ Finset.range k,
            (blockMod base (K + 1) r - 2 ^ Nat.log 2 (blockMod base (K + 1) r))) hqpos).le
        enc_len [encSt] at hl1 hl2 ⊢)
    (linear_mul 32)
  have hpref := snd' (snd' hiter)
  have hshift := budget_modPowSafe (bNatConst 2)
    (budget_natSub (budget_blockLog hb (budget_natSucc hK) hj) hK) hq
  refine (budget_ite hq0 (bNatConst 0)
    (budget_natMod (budget_natMul hpref hshift) hq)).of_enc_eq fun p => ?_
  rcases p with ⟨base, K, j, q⟩
  unfold crrBlockMult
  by_cases h : q = 0 <;> simp [h]

theorem budget_crrBlockMult {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {base K j q : α → ℕ} (hb : ComputableInSpace base encIn encNat Bs)
    (hK : ComputableInSpace K encIn encNat Bs) (hj : ComputableInSpace j encIn encNat Bs)
    (hq : ComputableInSpace q encIn encNat Bs) :
    ComputableInSpace (fun x => crrBlockMult (base x) (K x) (j x) (q x)) encIn encNat Bs :=
  (budget_comp_linear (g := fun p : ℕ × ℕ × ℕ × ℕ => crrBlockMult p.1 p.2.1 p.2.2.1 p.2.2.2)
    crrBlockMult_inSpace (budget_prod hb (budget_prod hK (budget_prod hj hq)))).of_enc_eq
      fun _ => rfl

/-- State of the oracle-driven CRR bit-extraction engine, packed as
`((base, N, K, B), (phase, b, j, idx), (carry, colSum, parity))`.
- `phase = 0`: ripple-carry accumulation of `I_tot`,
- `phase = 1`: parity accumulation of `∑_{j, idx} crtCoeff`,
- `phase = 2`: halted, with `parity = x.testBit K`. -/
abbrev CRRBitState : Type :=
  (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × Bool)

/-- Binary encoding of `CRRBitState`. -/
abbrev encCRRBitState : CRRBitState ↪ List Bool :=
  encPair encNat4 (encPair encNat4 (encPair encNat (encPair encNat encBool)))

/-- Initial state of the CRR bit-extraction engine for `(base, N, K)`. -/
@[expose] def crrBitInit (base N K : ℕ) : CRRBitState :=
  ((base, N, K, crrBitPrec base N K), (0, 0, 0, 0), (0, 0, false))

theorem crrBitInit_eq (base N K : ℕ) :
    crrBitInit base N K = ((base, N, K, crrBitPrec base N K), (0, 0, 0, 0), (0, 0, false)) := rfl

/-- Whether the CRR bit-extraction engine has halted (`phase ≥ 2`). -/
@[expose] def crrBitHalted (st : CRRBitState) : Bool :=
  decide (2 ≤ st.2.1.1)

theorem crrBitHalted_eq (st : CRRBitState) : crrBitHalted st = decide (2 ≤ st.2.1.1) := rfl

/-- The odd-prime index `base + idx` whose residue `x % oddPrime (base + idx)` is needed
for the current step. -/
@[expose] def crrBitReqIdx (st : CRRBitState) : ℕ :=
  st.1.1 + st.2.1.2.2.2

/-- The output bit stored in a halted `CRRBitState`. -/
@[expose] def crrBitOut (st : CRRBitState) : Bool :=
  st.2.2.2.2

theorem crrBitOut_eq (st : CRRBitState) : crrBitOut st = st.2.2.2.2 := rfl

/-- One step of the CRR bit-extraction engine given the oracle residue
`xModP = x % oddPrime (crrBitReqIdx st)`. -/
@[expose] def crrBitStep (st : CRRBitState) (xModP : ℕ) : CRRBitState :=
  let (base, N, K, B) := st.1
  let (phase, b, j, idx) := st.2.1
  let (carry, colSum, parity) := st.2.2
  let s := K + 1
  let T := N + 4
  let len := (j + 1) * s
  if phase = 0 then
    let p := nthOddPrime (base + idx)
    let rA := (xModP * crrBlockMult base K j p) % p
    let bit := sliceDyadicBit base len idx rA B b
    let colSum' := colSum + bit
    if idx + 1 < len then
      (st.1, (0, b, j, idx + 1), (carry, colSum', parity))
    else if j + 1 < T then
      (st.1, (0, b, j + 1, 0), (carry, colSum', parity))
    else
      let colFinal := colSum' + if b = B - (K + 2) then 1 else 0
      let carry' := (carry + colFinal) / 2
      if b + 1 < B then
        (st.1, (0, b + 1, 0, 0), (carry', 0, parity))
      else
        (st.1, (1, B, 0, 0), (carry', 0, decide (carry' % 2 = 1)))
  else if phase = 1 then
    let p := nthOddPrime (base + idx)
    let rA := (xModP * crrBlockMult base K j p) % p
    let c := (rA * sliceInv base len idx) % p
    let parity' := xor parity (decide (c % 2 = 1))
    if idx + 1 < len then
      (st.1, (1, B, j, idx + 1), (carry, 0, parity'))
    else if j + 1 < T then
      (st.1, (1, B, j + 1, 0), (carry, 0, parity'))
    else
      (st.1, (2, B, T, 0), (carry, 0, parity'))
  else st

/-- Number of `(j, idx)` pairs in one full sweep (`∑_{j < N + 4} (j + 1) * (K + 1)`). -/
@[expose] def crrBitColLen (N K : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (N + 4), (j + 1) * (K + 1)

theorem crrBitColLen_eq (N K : ℕ) :
    crrBitColLen N K = ∑ j ∈ Finset.range (N + 4), (j + 1) * (K + 1) := rfl

theorem crrBitColLen_le (N K : ℕ) : crrBitColLen N K ≤ (N + 4) ^ 2 * (K + 1) := by
  unfold crrBitColLen
  calc ∑ j ∈ Finset.range (N + 4), (j + 1) * (K + 1)
      ≤ ∑ _j ∈ Finset.range (N + 4), (N + 4) * (K + 1) :=
        Finset.sum_le_sum fun j hj =>
          Nat.mul_le_mul_right _ (by have := Finset.mem_range.mp hj; omega)
    _ = (N + 4) * ((N + 4) * (K + 1)) := by simp
    _ = (N + 4) ^ 2 * (K + 1) := by ring

/-- Exact total step count of `crrBitStep` from `crrBitInit base N K` to halting. -/
@[expose] def crrBitSteps (base N K : ℕ) : ℕ :=
  (crrBitPrec base N K + 1) * crrBitColLen N K

theorem crrBitSteps_eq (base N K : ℕ) :
    crrBitSteps base N K = (crrBitPrec base N K + 1) * crrBitColLen N K := rfl

/-- Run `crrBitStep` for `t` steps using a residue oracle `res : ℕ → ℕ` (where `res idx` supplies
`x % oddPrime (base + idx)`). -/
@[expose] def crrBitRun (res : ℕ → ℕ) (base N K t : ℕ) : CRRBitState :=
  (fun st => crrBitStep st (res st.2.1.2.2.2))^[t] (crrBitInit base N K)

theorem crrBitInit_inSpace :
    ComputableInSpace (fun p : ℕ × ℕ × ℕ => crrBitInit p.1 p.2.1 p.2.2)
      encNat3 encCRRBitState fun p => (encNat3 p).length := by
  have hb := fst encNat encNat2
  have hN := fst' (snd encNat encNat2)
  have hK := snd' (snd encNat encNat2)
  have hB := budget_crrBitPrec hb hN hK
  exact budget_prod (budget_prod hb (budget_prod hN (budget_prod hK hB)))
    (budget_prod (budget_const (encB := encNat4) (0, 0, 0, 0))
      (budget_const (encB := encPair encNat (encPair encNat encBool)) (0, 0, false)))

theorem budget_crrBitInit {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {base N K : α → ℕ} (hb : ComputableInSpace base encIn encNat Bs)
    (hN : ComputableInSpace N encIn encNat Bs) (hK : ComputableInSpace K encIn encNat Bs) :
    ComputableInSpace (fun x => crrBitInit (base x) (N x) (K x)) encIn encCRRBitState Bs :=
  (budget_comp_linear (g := fun p : ℕ × ℕ × ℕ => crrBitInit p.1 p.2.1 p.2.2)
    crrBitInit_inSpace (budget_prod hb (budget_prod hN hK))).of_enc_eq fun _ => rfl

theorem crrBitStep_inSpace :
    ComputableInSpace (fun p : CRRBitState × ℕ => crrBitStep p.1 p.2)
      (encPair encCRRBitState encNat) encCRRBitState
      fun p => (encPair encCRRBitState encNat p).length := by
  have hst := fst encCRRBitState encNat
  have hx := snd encCRRBitState encNat
  have h1 := fst' hst
  have h23 := snd' hst
  have h2 := fst' h23; have h3 := snd' h23
  have hbase := fst' h1; have hN := fst' (snd' h1)
  have hK := fst' (snd' (snd' h1)); have hB := snd' (snd' (snd' h1))
  have hph := fst' h2; have hb := fst' (snd' h2)
  have hj := fst' (snd' (snd' h2)); have hidx := snd' (snd' (snd' h2))
  have hcarry := fst' h3; have hcs := fst' (snd' h3); have hpar := snd' (snd' h3)
  have hs := budget_natSucc hK
  have hT := budget_natAdd hN (bNatConst 4)
  have hlen := budget_natMul (budget_natSucc hj) hs
  have hp := budget_nthOddPrime (budget_natAdd hbase hidx)
  have hmult := budget_crrBlockMult hbase hK hj hp
  have hrA := budget_natMod (budget_natMul hx hmult) hp
  -- Phase 0 branch
  have hbit := budget_sliceDyadicBit hbase hlen hidx hrA hB hb
  have hcs' := budget_natAdd hcs hbit
  have hidx1 := budget_natSucc hidx
  have hj1 := budget_natSucc hj
  have hb1 := budget_natSucc hb
  have hcolFinal := budget_natAdd hcs'
    (budget_ite (budget_natEq hb (budget_natSub hB (budget_natAdd hK (bNatConst 2))))
      (bNatConst 1) (bNatConst 0))
  have hcarry' := budget_natDiv (budget_natAdd hcarry hcolFinal) (bNatConst 2)
  have hpar0 := budget_natEq (budget_natMod hcarry' (bNatConst 2)) (bNatConst 1)
  have hph0_end := budget_ite (budget_natLt hb1 hB)
    (budget_prod h1 (budget_prod (budget_prod (bNatConst 0)
      (budget_prod hb1 (budget_prod (bNatConst 0) (bNatConst 0))))
      (budget_prod hcarry' (budget_prod (bNatConst 0) hpar))))
    (budget_prod h1 (budget_prod (budget_prod (bNatConst 1)
      (budget_prod hB (budget_prod (bNatConst 0) (bNatConst 0))))
      (budget_prod hcarry' (budget_prod (bNatConst 0) hpar0))))
  have hph0 := budget_ite (budget_natLt hidx1 hlen)
    (budget_prod h1 (budget_prod (budget_prod (bNatConst 0)
      (budget_prod hb (budget_prod hj hidx1)))
      (budget_prod hcarry (budget_prod hcs' hpar))))
    (budget_ite (budget_natLt hj1 hT)
      (budget_prod h1 (budget_prod (budget_prod (bNatConst 0)
        (budget_prod hb (budget_prod hj1 (bNatConst 0))))
        (budget_prod hcarry (budget_prod hcs' hpar))))
      hph0_end)
  -- Phase 1 branch
  have hinv := budget_sliceInv hbase hlen hidx
  have hc := budget_natMod (budget_natMul hrA hinv) hp
  have hcOdd := budget_natEq (budget_natMod hc (bNatConst 2)) (bNatConst 1)
  have hpar1 := budget_finite (encC := encBool) (fun q : Bool × Bool => xor q.1 q.2)
    (budget_prod hpar hcOdd)
  have hph1 := budget_ite (budget_natLt hidx1 hlen)
    (budget_prod h1 (budget_prod (budget_prod (bNatConst 1)
      (budget_prod hB (budget_prod hj hidx1)))
      (budget_prod hcarry (budget_prod (bNatConst 0) hpar1))))
    (budget_ite (budget_natLt hj1 hT)
      (budget_prod h1 (budget_prod (budget_prod (bNatConst 1)
        (budget_prod hB (budget_prod hj1 (bNatConst 0))))
        (budget_prod hcarry (budget_prod (bNatConst 0) hpar1))))
      (budget_prod h1 (budget_prod (budget_prod (bNatConst 2)
        (budget_prod hB (budget_prod hT (bNatConst 0))))
        (budget_prod hcarry (budget_prod (bNatConst 0) hpar1)))))
  refine (budget_ite (budget_natIsZero hph) hph0
    (budget_ite (budget_natEq hph (bNatConst 1)) hph1 hst)).of_enc_eq fun p => ?_
  rcases p with ⟨⟨⟨base, N, K, B⟩, ⟨ph, b, j, idx⟩, ⟨carry, cs, par⟩⟩, xModP⟩
  unfold crrBitStep
  by_cases h0 : ph = 0
  · simp [h0]
  · by_cases h1 : ph = 1 <;> simp [h0, h1]

theorem budget_crrBitStep {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {st : α → CRRBitState} {xModP : α → ℕ}
    (hst : ComputableInSpace st encIn encCRRBitState Bs)
    (hx : ComputableInSpace xModP encIn encNat Bs) :
    ComputableInSpace (fun x => crrBitStep (st x) (xModP x)) encIn encCRRBitState Bs :=
  (budget_comp_linear (g := fun p : CRRBitState × ℕ => crrBitStep p.1 p.2)
    crrBitStep_inSpace (budget_prod hst hx)).of_enc_eq fun _ => rfl

private theorem xor_decide_parity (a b : ℕ) :
    xor (decide (a % 2 = 1)) (decide (b % 2 = 1)) = decide ((a + b) % 2 = 1) := by
  have ha : a % 2 < 2 := Nat.mod_lt _ (by decide)
  have hb : b % 2 < 2 := Nat.mod_lt _ (by decide)
  rw [Nat.add_mod]
  interval_cases (a % 2) <;> interval_cases (b % 2) <;> rfl

/-- **Correctness, exact halting time, and polynomial field bounds of the CRR bit-extraction
engine**: for any `x < 2 ^ N`, `K`, and any oracle `res` supplying `x % oddPrime (base + idx)`
for `idx < (N + 4) * (K + 1)`:
1. `crrBitRun res base N K` is unhalted for all `t < crrBitSteps base N K`,
2. halts at `t = crrBitSteps base N K` with `crrBitOut = x.testBit K`,
3. every intermediate state has all numeric fields polynomially bounded in `base + N + K`. -/
theorem crrBitEngine_correct {base N K x : ℕ} {res : ℕ → ℕ}
    (hx : x < 2 ^ N)
    (hres : ∀ idx < (N + 4) * (K + 1), res idx = x % oddPrime (base + idx)) :
    let stepFn : CRRBitState → CRRBitState := fun st => crrBitStep st (res st.2.1.2.2.2)
    let Tsteps := crrBitSteps base N K
    (∀ t < Tsteps, crrBitHalted (stepFn^[t] (crrBitInit base N K)) = false) ∧
    crrBitHalted (stepFn^[Tsteps] (crrBitInit base N K)) = true ∧
    crrBitOut (stepFn^[Tsteps] (crrBitInit base N K)) = x.testBit K ∧
    (∀ t ≤ Tsteps,
      let st := stepFn^[t] (crrBitInit base N K)
      st.1 = (base, N, K, crrBitPrec base N K) ∧
      st.2.1.1 ≤ 2 ∧ st.2.1.2.1 ≤ crrBitPrec base N K ∧
      st.2.1.2.2.1 ≤ N + 4 ∧ st.2.1.2.2.2 ≤ (N + 4) * (K + 1) ∧
      st.2.2.1 ≤ crrBitColLen N K + 2 ∧ st.2.2.2.1 ≤ crrBitColLen N K) := by
  dsimp only
  set s := K + 1
  set T := N + 4
  set B := crrBitPrec base N K
  set colLen := crrBitColLen N K
  set stepFn : CRRBitState → CRRBitState := fun st => crrBitStep st (res st.2.1.2.2.2)
  set D := blockMod base s
  set L := fun r => Nat.log 2 (D r)
  set A := fun j => x * (∏ r ∈ Finset.range j, (D r - 2 ^ L r)) * 2 ^ (L j - K)
  set rA := fun j (idx : Fin ((j + 1) * s)) => A j % cumPrimes base s j idx
  have hrA_eq : ∀ j < T, ∀ (idx : ℕ) (hi : idx < (j + 1) * s),
      let p := oddPrime (base + idx)
      (res idx * crrBlockMult base K j p) % p = rA j ⟨idx, hi⟩ := by
    intro j hj idx hi
    have hidxT : idx < T * s := lt_of_lt_of_le hi (Nat.mul_le_mul_right s (by omega))
    have hp : 0 < oddPrime (base + idx) := (oddPrime_prime _).pos
    dsimp only
    rw [hres idx hidxT, crrBlockMult_eq hp]
    dsimp only [rA, A, D, L]
    rw [cumPrimes_apply, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod, mul_assoc]
  let rowOff : ℕ → ℕ := fun j => ∑ r ∈ Finset.range j, (r + 1) * s
  let colBit : ℕ → ℕ → ℕ → ℕ := fun b j idx =>
    if h : idx < (j + 1) * s then
      ((crtDyadicTerm (cumPrimes base s j) (rA j) B ⟨idx, h⟩).testBit b).toNat
    else 0
  let colSumAt : ℕ → ℕ → ℕ → ℕ := fun b j idx =>
    (∑ r ∈ Finset.range j, ∑ u ∈ Finset.range ((r + 1) * s), colBit b r u) +
      ∑ u ∈ Finset.range idx, colBit b j u
  have hcolBit_le : ∀ b j idx, colBit b j idx ≤ 1 := by
    intro b j idx; dsimp only [colBit]; split_ifs <;> [cases Nat.testBit .. <;> simp; omega]
  have hph0_row : ∀ (b : ℕ) (_hb : b < B) (carry : ℕ) (par : Bool) (j : ℕ) (hj : j < T)
      (idx : ℕ) (hidx : idx < (j + 1) * s),
      stepFn^[rowOff j + idx] ((base, N, K, B), (0, b, 0, 0), (carry, 0, par)) =
        ((base, N, K, B), (0, b, j, idx), (carry, colSumAt b j idx, par)) := by
    intro b hb carry par j hj idx hidx
    induction j generalizing idx with
    | zero =>
      simp only [rowOff, Finset.range_zero, Finset.sum_empty, zero_add]
      induction idx with
      | zero => simp [colSumAt]
      | succ idx ih =>
        rw [Function.iterate_succ_apply', ih (by omega)]
        dsimp only [stepFn, crrBitStep]
        rw [ite_eq_left rfl, ite_eq_left (show idx + 1 < (0 + 1) * (K + 1) by omega)]
        rw [nthOddPrime_eq, hrA_eq 0 hj idx (by omega), sliceDyadicBit_eq (by omega) hb]
        simp only [colSumAt, Finset.range_zero, Finset.sum_empty, zero_add, Finset.sum_range_succ,
          colBit, show idx < (0 + 1) * s by omega, ↓reduceDIte]
        rfl
    | succ j ihj =>
      have hprev : stepFn^[rowOff (j + 1)] ((base, N, K, B), (0, b, 0, 0), (carry, 0, par)) =
          ((base, N, K, B), (0, b, j + 1, 0), (carry, colSumAt b (j + 1) 0, par)) := by
        have hrow_pos : 0 < (j + 1) * s := by positivity
        have hsplit : rowOff (j + 1) = (rowOff j + ((j + 1) * s - 1)) + 1 := by
          dsimp only [rowOff]; rw [Finset.sum_range_succ]; omega
        rw [hsplit, Function.iterate_succ_apply', ihj (by omega) ((j + 1) * s - 1) (by omega)]
        dsimp only [stepFn, crrBitStep]
        rw [ite_eq_left rfl,
          ite_eq_right (show ¬ ((j + 1) * s - 1) + 1 < (j + 1) * (K + 1) by
            change ¬ ((j + 1) * s - 1) + 1 < (j + 1) * s; omega),
          ite_eq_left (show j + 1 < N + 4 by omega)]
        rw [nthOddPrime_eq, hrA_eq j (by omega) _ (by omega),
          sliceDyadicBit_eq (by change (j + 1) * s - 1 < (j + 1) * s; omega) hb]
        simp only [Prod.mk.injEq, true_and, and_true]
        dsimp only [colSumAt]
        rw [Finset.sum_range_succ (f := fun r => ∑ u ∈ Finset.range ((r + 1) * s), colBit b r u),
          Finset.range_zero, Finset.sum_empty, add_zero, add_assoc]
        congr 1
        conv_rhs =>
          rw [show (j + 1) * s = ((j + 1) * s - 1) + 1 by omega, Finset.sum_range_succ]
        congr 1
        simp only [colBit, show (j + 1) * s - 1 < (j + 1) * s by omega, ↓reduceDIte]
        rfl
      induction idx with
      | zero => simpa using hprev
      | succ idx ihi =>
        rw [show rowOff (j + 1) + (idx + 1) = (rowOff (j + 1) + idx) + 1 by omega,
          Function.iterate_succ_apply', ihi (by omega)]
        dsimp only [stepFn, crrBitStep]
        rw [ite_eq_left rfl,
          ite_eq_left (show idx + 1 < (j + 1 + 1) * (K + 1) by
            change idx + 1 < (j + 1 + 1) * s; omega)]
        rw [nthOddPrime_eq, hrA_eq (j + 1) hj idx (by omega),
          sliceDyadicBit_eq (by change idx < (j + 1 + 1) * s; omega) hb]
        simp only [Prod.mk.injEq, true_and, and_true]
        dsimp only [colSumAt]
        rw [Finset.sum_range_succ (f := fun u => colBit b (j + 1) u), ← add_assoc]
        congr 1
        simp only [colBit, show idx < (j + 1 + 1) * s by omega, ↓reduceDIte]
        rfl
  have hdecomp : ∀ t < colLen, ∃ j < T, ∃ idx < (j + 1) * s, t = rowOff j + idx := by
    have haux : ∀ m t, t < rowOff m → ∃ j < m, ∃ idx < (j + 1) * s, t = rowOff j + idx := by
      intro m; induction m with
      | zero => intro t ht; simp [rowOff] at ht
      | succ m ih =>
        intro t ht
        have hsplit : rowOff (m + 1) = rowOff m + (m + 1) * s := Finset.sum_range_succ ..
        rw [hsplit] at ht
        by_cases h : t < rowOff m
        · obtain ⟨j, hj, idx, hi, rfl⟩ := ih t h
          exact ⟨j, Nat.lt_succ_of_lt hj, idx, hi, rfl⟩
        · exact ⟨m, Nat.lt_succ_self m, t - rowOff m, by omega, by omega⟩
    exact haux T
  let fullCol : ℕ → ℕ := fun b =>
    (∑ j ∈ Finset.range T, ∑ idx : Fin ((j + 1) * s),
      ((crtDyadicTerm (cumPrimes base s j) (rA j) B idx).testBit b).toNat) +
      if b = B - (K + 2) then 1 else 0
  have hph0_col : ∀ b < B, ∀ carry par,
      stepFn^[colLen] ((base, N, K, B), (0, b, 0, 0), (carry, 0, par)) =
        if b + 1 < B then
          ((base, N, K, B), (0, b + 1, 0, 0), ((carry + fullCol b) / 2, 0, par))
        else
          ((base, N, K, B), (1, B, 0, 0),
            ((carry + fullCol b) / 2, 0, decide (((carry + fullCol b) / 2) % 2 = 1))) := by
    intro b hb carry par
    have hlast_pos : 0 < T * s := by positivity
    have hsplit : colLen = (rowOff (T - 1) + (T * s - 1)) + 1 := by
      have : colLen = rowOff (T - 1 + 1) := by rw [Nat.sub_add_cancel (by omega)]; rfl
      rw [this]; dsimp only [rowOff]; rw [Finset.sum_range_succ, Nat.sub_add_cancel (by omega)]
      omega
    have hlenT : (T - 1 + 1) * s = T * s := by rw [Nat.sub_add_cancel (by omega)]
    rw [hsplit, Function.iterate_succ_apply',
      hph0_row b hb carry par (T - 1) (by omega) (T * s - 1) (by rw [hlenT]; omega)]
    dsimp only [stepFn, crrBitStep]
    rw [ite_eq_left rfl,
      ite_eq_right (show ¬ (T * s - 1) + 1 < (T - 1 + 1) * (K + 1) by
        change ¬ (T * s - 1) + 1 < (T - 1 + 1) * s; rw [hlenT]; omega),
      ite_eq_right (show ¬ T - 1 + 1 < N + 4 by omega)]
    have hcol_eq : colSumAt b (T - 1) (T * s - 1) +
        sliceDyadicBit base ((T - 1 + 1) * (K + 1)) (T * s - 1)
          ((res (T * s - 1) * crrBlockMult base K (T - 1) (nthOddPrime (base + (T * s - 1)))) %
            nthOddPrime (base + (T * s - 1))) B b +
        (if b = B - (K + 2) then 1 else 0) = fullCol b := by
      rw [nthOddPrime_eq, hrA_eq (T - 1) (by omega) (T * s - 1) (by rw [hlenT]; omega),
        sliceDyadicBit_eq (by change T * s - 1 < (T - 1 + 1) * s; rw [hlenT]; omega) hb]
      dsimp only [fullCol, colSumAt]
      congr 1
      have htot : (∑ r ∈ Finset.range (T - 1), ∑ u ∈ Finset.range ((r + 1) * s), colBit b r u) +
          (∑ u ∈ Finset.range (T * s - 1), colBit b (T - 1) u) +
          ((crtDyadicTerm (cumPrimes base s (T - 1)) (rA (T - 1)) B
            ⟨T * s - 1, by rw [hlenT]; omega⟩).testBit b).toNat =
          ∑ r ∈ Finset.range T, ∑ u ∈ Finset.range ((r + 1) * s), colBit b r u := by
        conv_rhs =>
          rw [show T = (T - 1) + 1 by omega, Finset.sum_range_succ,
            show ((T - 1) + 1) * s = (T * s - 1) + 1 by rw [hlenT]; omega, Finset.sum_range_succ]
        rw [← add_assoc]; congr 1
        simp only [colBit, show T * s - 1 < (T - 1 + 1) * s by rw [hlenT]; omega, ↓reduceDIte]
      change (∑ r ∈ Finset.range (T - 1), ∑ u ∈ Finset.range ((r + 1) * s), colBit b r u) +
          (∑ u ∈ Finset.range (T * s - 1), colBit b (T - 1) u) +
          ((crtDyadicTerm (cumPrimes base s (T - 1)) (rA (T - 1)) B
            ⟨T * s - 1, by rw [hlenT]; omega⟩).testBit b).toNat = _
      rw [htot]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun idx _ => by simp [colBit, idx.isLt]
    rw [hcol_eq]
  let ripStep : ℕ × ℕ → ℕ × ℕ := fun st => (st.1 + 1, (st.2 + fullCol st.1) / 2)
  have hph0_cols : ∀ k ≤ B,
      stepFn^[k * colLen] (crrBitInit base N K) =
        if k < B then
          ((base, N, K, B), (0, k, 0, 0), ((ripStep^[k] (0, 0)).2, 0, false))
        else
          ((base, N, K, B), (1, B, 0, 0),
            ((ripStep^[B] (0, 0)).2, 0, decide ((ripStep^[B] (0, 0)).2 % 2 = 1))) := by
    intro k hk
    induction k with
    | zero =>
      have hBpos : 0 < B := lt_of_lt_of_le (by omega) (crrBitPrec_ge base N K)
      simp [crrBitInit, hBpos, B]
    | succ k ih =>
      rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih (by omega)]
      have hklt : k < B := by omega
      rw [ite_eq_left hklt, hph0_col k hklt]
      have hfst : (ripStep^[k] (0, 0)).1 = k := by
        clear hk hklt ih
        induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply']; dsimp only [ripStep]; rw [ihk]
      have hrip_succ : (ripStep^[k + 1] (0, 0)).2 = ((ripStep^[k] (0, 0)).2 + fullCol k) / 2 := by
        rw [Function.iterate_succ_apply']; dsimp only [ripStep]; rw [hfst]
      by_cases hlt1 : k + 1 < B
      · rw [ite_eq_left hlt1, ite_eq_left hlt1, hrip_succ]
      · have hkeq : k + 1 = B := by omega
        rw [ite_eq_right hlt1, ite_eq_right hlt1, ← hkeq, hrip_succ]
  set I_tot := (2 ^ (B - (K + 2)) +
    ∑ j ∈ Finset.range T, crtDyadicSum (cumPrimes base s j) (rA j) B) / 2 ^ B
  have hItot_val : (ripStep^[B] (0, 0)).2 = I_tot := by
    let S := (Finset.range T).sigma fun j => Finset.range ((j + 1) * s)
    let f : (Σ _j : ℕ, ℕ) → ℕ := fun p =>
      if h : p.2 < (p.1 + 1) * s then crtDyadicTerm (cumPrimes base s p.1) (rA p.1) B ⟨p.2, h⟩
      else 0
    have hBf : ∀ p ∈ S, f p < 2 ^ B := by
      intro p hp
      have hp2 : p.2 < (p.1 + 1) * s := Finset.mem_range.mp (Finset.mem_sigma.mp hp).2
      dsimp only [f]; rw [dite_eq_left hp2]
      exact crtDyadicTerm_lt (oddPrime_prime _).pos
    have hsum_f : ∑ p ∈ S, f p =
        ∑ j ∈ Finset.range T, crtDyadicSum (cumPrimes base s j) (rA j) B := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [crtDyadicSum_eq_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun idx _ => by simp [f, idx.isLt]
    have hcol_f : ∀ b, fullCol b =
        (∑ p ∈ S, ((f p).testBit b).toNat) + if b = B - (K + 2) then 1 else 0 := by
      intro b
      dsimp only [fullCol]
      congr 1
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun idx _ => by simp [f, idx.isLt]
    have hshift : B - (K + 2) < B := by have := crrBitPrec_ge base N K; omega
    have hrip_eq := rippleAddDiv2Pow_with_shift S f hBf hshift 0
    rw [zero_add, hsum_f] at hrip_eq
    have hfun : (fun st : ℕ × ℕ => (st.1 + 1,
        (st.2 + ((∑ p ∈ S, ((f p).testBit st.1).toNat) +
          if st.1 = B - (K + 2) then 1 else 0)) / 2)) = ripStep := by
      funext st; dsimp only [ripStep]; rw [hcol_f]
    rw [rippleAddDiv2Pow_eq_iterate, hfun] at hrip_eq
    exact hrip_eq
  let coeffAt : ℕ → ℕ → ℕ := fun j idx =>
    if h : idx < (j + 1) * s then crtCoeff (cumPrimes base s j) (rA j) ⟨idx, h⟩ else 0
  let coeffSumAt : ℕ → ℕ → ℕ := fun j idx =>
    (∑ r ∈ Finset.range j, ∑ u ∈ Finset.range ((r + 1) * s), coeffAt r u) +
      ∑ u ∈ Finset.range idx, coeffAt j u
  have hph1_row : ∀ (carry : ℕ) (basePar : ℕ) (j : ℕ) (hj : j < T)
      (idx : ℕ) (hidx : idx < (j + 1) * s),
      stepFn^[rowOff j + idx] ((base, N, K, B), (1, B, 0, 0),
          (carry, 0, decide (basePar % 2 = 1))) =
        ((base, N, K, B), (1, B, j, idx),
          (carry, 0, decide ((basePar + coeffSumAt j idx) % 2 = 1))) := by
    intro carry basePar j hj idx hidx
    induction j generalizing idx with
    | zero =>
      simp only [rowOff, Finset.range_zero, Finset.sum_empty, zero_add]
      induction idx with
      | zero => simp [coeffSumAt]
      | succ idx ih =>
        rw [Function.iterate_succ_apply', ih (by omega)]
        dsimp only [stepFn, crrBitStep]
        rw [ite_eq_right Nat.one_ne_zero, ite_eq_left rfl,
          ite_eq_left (show idx + 1 < (0 + 1) * (K + 1) by omega)]
        rw [nthOddPrime_eq, hrA_eq 0 hj idx (by omega), sliceInv_eq (by omega), xor_decide_parity]
        simp only [Prod.mk.injEq, true_and]
        apply congrArg (fun n => decide (n % 2 = 1))
        simp only [coeffSumAt, Finset.range_zero, Finset.sum_empty, zero_add,
          Finset.sum_range_succ, add_assoc]
        congr 2
        simp only [coeffAt, show idx < (0 + 1) * s by omega, ↓reduceDIte]
        rfl
    | succ j ihj =>
      have hprev : stepFn^[rowOff (j + 1)] ((base, N, K, B), (1, B, 0, 0),
          (carry, 0, decide (basePar % 2 = 1))) =
          ((base, N, K, B), (1, B, j + 1, 0),
            (carry, 0, decide ((basePar + coeffSumAt (j + 1) 0) % 2 = 1))) := by
        have hrow_pos : 0 < (j + 1) * s := by positivity
        have hsplit : rowOff (j + 1) = (rowOff j + ((j + 1) * s - 1)) + 1 := by
          dsimp only [rowOff]; rw [Finset.sum_range_succ]; omega
        rw [hsplit, Function.iterate_succ_apply', ihj (by omega) ((j + 1) * s - 1) (by omega)]
        dsimp only [stepFn, crrBitStep]
        rw [ite_eq_right Nat.one_ne_zero, ite_eq_left rfl,
          ite_eq_right (show ¬ ((j + 1) * s - 1) + 1 < (j + 1) * (K + 1) by
            change ¬ ((j + 1) * s - 1) + 1 < (j + 1) * s; omega),
          ite_eq_left (show j + 1 < N + 4 by omega)]
        rw [nthOddPrime_eq, hrA_eq j (by omega) _ (by omega),
          sliceInv_eq (by change (j + 1) * s - 1 < (j + 1) * s; omega), xor_decide_parity]
        simp only [Prod.mk.injEq, true_and]
        apply congrArg (fun n => decide (n % 2 = 1))
        dsimp only [coeffSumAt]
        rw [Finset.sum_range_succ (f := fun r => ∑ u ∈ Finset.range ((r + 1) * s), coeffAt r u),
          Finset.range_zero, Finset.sum_empty, add_zero, add_assoc, add_assoc]
        congr 2
        conv_rhs =>
          rw [show (j + 1) * s = ((j + 1) * s - 1) + 1 by omega, Finset.sum_range_succ]
        congr 1
        simp only [coeffAt, show (j + 1) * s - 1 < (j + 1) * s by omega, ↓reduceDIte]; rfl
      induction idx with
      | zero => simpa using hprev
      | succ idx ihi =>
        rw [show rowOff (j + 1) + (idx + 1) = (rowOff (j + 1) + idx) + 1 by omega,
          Function.iterate_succ_apply', ihi (by omega)]
        dsimp only [stepFn, crrBitStep]
        rw [ite_eq_right Nat.one_ne_zero, ite_eq_left rfl,
          ite_eq_left (show idx + 1 < (j + 1 + 1) * (K + 1) by
            change idx + 1 < (j + 1 + 1) * s; omega)]
        rw [nthOddPrime_eq, hrA_eq (j + 1) hj idx (by omega),
          sliceInv_eq (by change idx < (j + 1 + 1) * s; omega), xor_decide_parity]
        simp only [Prod.mk.injEq, true_and]
        apply congrArg (fun n => decide (n % 2 = 1))
        dsimp only [coeffSumAt]
        rw [Finset.sum_range_succ (f := fun u => coeffAt (j + 1) u), add_assoc, add_assoc]
        congr 2
        simp only [coeffAt, show idx < (j + 1 + 1) * s by omega, ↓reduceDIte]; rfl
  have hph1_end : ∀ carry,
      stepFn^[colLen] ((base, N, K, B), (1, B, 0, 0), (carry, 0, decide (I_tot % 2 = 1))) =
        ((base, N, K, B), (2, B, T, 0), (carry, 0, x.testBit K)) := by
    intro carry
    have hlast_pos : 0 < T * s := by positivity
    have hsplit : colLen = (rowOff (T - 1) + (T * s - 1)) + 1 := by
      have : colLen = rowOff (T - 1 + 1) := by rw [Nat.sub_add_cancel (by omega)]; rfl
      rw [this]; dsimp only [rowOff]; rw [Finset.sum_range_succ, Nat.sub_add_cancel (by omega)]
      omega
    have hlenT : (T - 1 + 1) * s = T * s := by rw [Nat.sub_add_cancel (by omega)]
    rw [hsplit, Function.iterate_succ_apply',
      hph1_row carry I_tot (T - 1) (by omega) (T * s - 1) (by rw [hlenT]; omega)]
    dsimp only [stepFn, crrBitStep]
    rw [ite_eq_right Nat.one_ne_zero, ite_eq_left rfl,
      ite_eq_right (show ¬ (T * s - 1) + 1 < (T - 1 + 1) * (K + 1) by
        change ¬ (T * s - 1) + 1 < (T - 1 + 1) * s; rw [hlenT]; omega),
      ite_eq_right (show ¬ T - 1 + 1 < N + 4 by omega)]
    rw [nthOddPrime_eq, hrA_eq (T - 1) (by omega) _ (by rw [hlenT]; omega),
      sliceInv_eq (by change T * s - 1 < (T - 1 + 1) * s; rw [hlenT]; omega), xor_decide_parity]
    simp only [Prod.mk.injEq, true_and]
    refine ⟨⟨rfl, trivial⟩, ?_⟩
    have htot : coeffSumAt (T - 1) (T * s - 1) +
        crtCoeff (cumPrimes base s (T - 1)) (rA (T - 1)) ⟨T * s - 1, by rw [hlenT]; omega⟩ =
        ∑ j ∈ Finset.range T,
          ∑ idx : Fin ((j + 1) * s), crtCoeff (cumPrimes base s j) (rA j) idx := by
      dsimp only [coeffSumAt]
      have h1 : (∑ r ∈ Finset.range (T - 1), ∑ u ∈ Finset.range ((r + 1) * s), coeffAt r u) +
          (∑ u ∈ Finset.range (T * s - 1), coeffAt (T - 1) u) +
          crtCoeff (cumPrimes base s (T - 1)) (rA (T - 1)) ⟨T * s - 1, by rw [hlenT]; omega⟩ =
          ∑ r ∈ Finset.range T, ∑ u ∈ Finset.range ((r + 1) * s), coeffAt r u := by
        conv_rhs =>
          rw [show T = (T - 1) + 1 by omega, Finset.sum_range_succ,
            show ((T - 1) + 1) * s = (T * s - 1) + 1 by rw [hlenT]; omega, Finset.sum_range_succ]
        rw [← add_assoc]; congr 1
        simp only [coeffAt, show T * s - 1 < (T - 1 + 1) * s by rw [hlenT]; omega, ↓reduceDIte]
      rw [h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun idx _ => by simp [coeffAt, idx.isLt]
    have hgoal_eq : (I_tot + coeffSumAt (T - 1) (T * s - 1) +
        (rA (T - 1) ⟨T * s - 1, by rw [hlenT]; omega⟩ *
          crtInv (cumPrimes base s (T - 1)) ⟨T * s - 1, by rw [hlenT]; omega⟩) %
          oddPrime (base + (T * s - 1))) =
        I_tot + ∑ j ∈ Finset.range T,
          ∑ idx : Fin ((j + 1) * s), crtCoeff (cumPrimes base s j) (rA j) idx := by
      rw [add_assoc, ← htot]; rfl
    change decide ((I_tot + coeffSumAt (T - 1) (T * s - 1) +
        (rA (T - 1) ⟨T * s - 1, by rw [hlenT]; omega⟩ *
          crtInv (cumPrimes base s (T - 1)) ⟨T * s - 1, by rw [hlenT]; omega⟩) %
          oddPrime (base + (T * s - 1))) % 2 = 1) = x.testBit K
    rw [hgoal_eq]
    have hpar := crrBit_exact_parity_coeff (base := base) (N := N) (K := K) (B := B) (x := x)
      hx (crrBitPrec_ge base N K) (crrBitPrec_big base N K)
    rw [← hpar, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    have hlt2 : x / 2 ^ K % 2 < 2 := Nat.mod_lt _ (by decide)
    interval_cases (x / 2 ^ K % 2) <;> rfl
  have hfullCol_le : ∀ b, fullCol b ≤ colLen + 1 := by
    intro b
    have h1 : ∑ j ∈ Finset.range T, ∑ idx : Fin ((j + 1) * s),
        ((crtDyadicTerm (cumPrimes base s j) (rA j) B idx).testBit b).toNat ≤ colLen := by
      change _ ≤ ∑ j ∈ Finset.range T, (j + 1) * s
      refine Finset.sum_le_sum fun j _ => ?_
      calc _ ≤ ∑ _idx : Fin ((j + 1) * s), 1 :=
            Finset.sum_le_sum fun idx _ => by cases Nat.testBit .. <;> simp
        _ = (j + 1) * s := by simp
    have h2 : (if b = B - (K + 2) then 1 else 0) ≤ 1 := by split_ifs <;> omega
    dsimp only [fullCol]
    omega
  have hrip_bound : ∀ k, (ripStep^[k] (0, 0)).2 ≤ colLen + 2 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change ((ripStep^[k] (0, 0)).2 + fullCol (ripStep^[k] (0, 0)).1) / 2 ≤ colLen + 2
      have := hfullCol_le (ripStep^[k] (0, 0)).1
      omega
  have hcolSum_le : ∀ b j idx, j < T → idx < (j + 1) * s → colSumAt b j idx ≤ colLen := by
    intro b j idx hj hidx
    have h1 : ∑ r ∈ Finset.range j, ∑ u ∈ Finset.range ((r + 1) * s), colBit b r u ≤
        ∑ r ∈ Finset.range j, (r + 1) * s :=
      Finset.sum_le_sum fun r _ =>
        (Finset.sum_le_sum fun u _ => hcolBit_le b r u).trans (by simp)
    have h2 : ∑ u ∈ Finset.range idx, colBit b j u ≤ (j + 1) * s :=
      (Finset.sum_le_sum fun u _ => hcolBit_le b j u).trans (by simp; omega)
    have hsub : Finset.range (j + 1) ⊆ Finset.range T := Finset.range_mono (by omega)
    have h3 : (∑ r ∈ Finset.range j, (r + 1) * s) + (j + 1) * s ≤ colLen := by
      change _ ≤ ∑ r ∈ Finset.range T, (r + 1) * s
      rw [← Finset.sum_range_succ]
      exact Finset.sum_le_sum_of_subset hsub
    dsimp only [colSumAt]
    omega
  have hFinal : stepFn^[crrBitSteps base N K] (crrBitInit base N K) =
      ((base, N, K, B), (2, B, T, 0), ((ripStep^[B] (0, 0)).2, 0, x.testBit K)) := by
    unfold crrBitSteps
    change stepFn^[(B + 1) * colLen] (crrBitInit base N K) = _
    rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, hph0_cols B le_rfl,
      ite_eq_right (lt_irrefl B), hItot_val, hph1_end]
  have hcolLen_pos : 0 < colLen := by
    have h0 : 0 ∈ Finset.range T := Finset.mem_range.mpr (by omega)
    have hle : (0 + 1) * s ≤ colLen :=
      Finset.single_le_sum (f := fun j => (j + 1) * s) (fun _ _ => Nat.zero_le _) h0
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases lt_or_ge t (B * colLen) with ht0 | ht1
    · set q := t / colLen
      set r := t % colLen
      have hqB : q < B := (Nat.div_lt_iff_lt_mul hcolLen_pos).mpr (by simpa [mul_comm] using ht0)
      have hr : r < colLen := Nat.mod_lt t hcolLen_pos
      obtain ⟨j, hj, idx, hidx, hrEq⟩ := hdecomp r hr
      have htEq : t = r + q * colLen := by
        rw [add_comm, mul_comm]; exact (Nat.div_add_mod t colLen).symm
      rw [htEq, Function.iterate_add_apply, hph0_cols q hqB.le, ite_eq_left hqB, hrEq,
        hph0_row q hqB _ _ j hj idx hidx]
      simp [crrBitHalted]
    · set r := t - B * colLen
      have hr : r < colLen := by
        change t < (B + 1) * colLen at ht; rw [Nat.succ_mul] at ht; omega
      obtain ⟨j, hj, idx, hidx, hrEq⟩ := hdecomp r hr
      have htEq : t = r + B * colLen := by omega
      rw [htEq, Function.iterate_add_apply, hph0_cols B le_rfl, ite_eq_right (lt_irrefl B),
        hItot_val, hrEq, hph1_row _ I_tot j hj idx hidx]
      simp [crrBitHalted]
  · rw [hFinal]; simp [crrBitHalted]
  · rw [hFinal]; rfl
  · intro t ht
    rcases lt_or_eq_of_le ht with hlt | rfl
    · rcases lt_or_ge t (B * colLen) with ht0 | ht1
      · set q := t / colLen
        set r := t % colLen
        have hqB : q < B := (Nat.div_lt_iff_lt_mul hcolLen_pos).mpr (by simpa [mul_comm] using ht0)
        have hr : r < colLen := Nat.mod_lt t hcolLen_pos
        obtain ⟨j, hj, idx, hidx, hrEq⟩ := hdecomp r hr
        have htEq : t = r + q * colLen := by
          rw [add_comm, mul_comm]; exact (Nat.div_add_mod t colLen).symm
        rw [htEq, Function.iterate_add_apply, hph0_cols q hqB.le, ite_eq_left hqB, hrEq,
          hph0_row q hqB _ _ j hj idx hidx]
        dsimp only
        exact ⟨rfl, by omega, hqB.le, hj.le,
          (hidx.trans_le (Nat.mul_le_mul_right s (by omega))).le,
          hrip_bound q, hcolSum_le q j idx hj hidx⟩
      · set r := t - B * colLen
        have hr : r < colLen := by
          change t < (B + 1) * colLen at hlt; rw [Nat.succ_mul] at hlt; omega
        obtain ⟨j, hj, idx, hidx, hrEq⟩ := hdecomp r hr
        have htEq : t = r + B * colLen := by omega
        rw [htEq, Function.iterate_add_apply, hph0_cols B le_rfl, ite_eq_right (lt_irrefl B),
          hItot_val, hrEq, hph1_row _ I_tot j hj idx hidx]
        dsimp only
        exact ⟨rfl, by omega, le_rfl, hj.le,
          (hidx.trans_le (Nat.mul_le_mul_right s (by omega))).le,
          hItot_val ▸ hrip_bound B, Nat.zero_le _⟩
    · rw [hFinal]
      exact ⟨rfl, le_rfl, le_rfl, le_rfl, Nat.zero_le _, hrip_bound B, Nat.zero_le _⟩

end CslibFrontier.CRR
