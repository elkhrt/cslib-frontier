module

public import CslibFrontier.Foundations.Analysis.SpecialFunctions.NthRoot
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Computability.Circuit.Boolean.AC0PRG.FieldPolynomial
import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CslibFrontier.Computability.Circuit.Boolean.AC0PRG.AjtaiWigderson

/-!
# Constant-Depth Approximate Counting Circuits

This module formalizes constant-depth unbounded-fan-in (`AC⁰`) circuits for exact symmetric and
threshold functions on small bit vectors, additive approximate counting (`GapCount⁺`), and
multiplicative approximate counting (`GapCountˣ`).

## Main definitions

* `CslibFrontier.Circuit.symExp`, `CslibFrontier.Circuit.symBitSize`: depth-`d` top-`AND` gate-count
bounds
  for exact symmetric functions on `m` input bits via radix-`B` binary-sum trees.
* `CslibFrontier.Circuit.gapCountAddSamples`, `CslibFrontier.Circuit.gapCountAddSize`: sample count
and
  circuit size for additive approximate counting (`GapCount⁺`).
* `CslibFrontier.Circuit.gapCountMulOrCount`, `CslibFrontier.Circuit.gapCountMulSize`: randomized
OR-layer
  sample count and circuit size for multiplicative approximate counting (`GapCountˣ`).

## Main results

* `CslibFrontier.Circuit.exists_symmetric_hasTopAnd`: every symmetric function `P (weight x)` on `m`
  input atoms satisfies `HasTopAnd N d (symBitSize m d)` for `2 ≤ d`.
* `CslibFrontier.Circuit.exists_or_merge_ac0Size`: disjunction of `M` `ac0SizeFunctions N d S`
circuits
  lies in `ac0SizeFunctions N (d + 1) (M * S + 1)`.
* `CslibFrontier.Circuit.exists_gapCountAdd`: for every `n ≥ 1`, `d ≥ 2`, `t`, and `0 < ε`, there
exists
  `f ∈ ac0SizeFunctions n (d + 1) (gapCountAddSize n d ε)` returning `false` when `weight x ≤ t`
  and `true` when `t + ε * n ≤ weight x`.
* `CslibFrontier.Circuit.exists_gapCountMul`: for every `n ≥ 1`, `d ≥ 2`, `1 ≤ t`, and `0 < ε ≤ 1`,
  there exists `f ∈ ac0SizeFunctions n (d + 2) (gapCountMulSize n d t ε)` returning `false` when
  `weight x ≤ t` and `true` when `(1 + ε) * t ≤ weight x`.

-/

public section

namespace CslibFrontier.Circuit

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Finset
open scoped BigOperators

/-! ### Exact symmetric and threshold functions with top `AND` gates -/

private def toBits (w k : ℕ) : BitString w :=
  fun j => k.testBit j.val

private def fromBits {w : ℕ} (v : BitString w) : ℕ :=
  ∑ j : Fin w, if v j then 2 ^ j.val else 0

private theorem fromBits_toBits : ∀ (w k : ℕ), k < 2 ^ w → fromBits (toBits w k) = k
  | 0, k, hk => by
    simp only [Nat.pow_zero, Nat.lt_one_iff] at hk
    subst hk
    simp [fromBits]
  | w + 1, k, hk => by
    unfold fromBits toBits
    rw [Fin.sum_univ_succ]
    have hk_div : k / 2 < 2 ^ w := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ'] using hk)
    have htl : (∑ i : Fin w, if k.testBit i.succ.val then 2 ^ i.succ.val else 0) =
        2 * fromBits (toBits w (k / 2)) := by
      unfold fromBits toBits
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have htb : k.testBit (i.val + 1) = (k / 2).testBit i.val := Nat.testBit_succ k i.val
      simp only [Fin.val_succ, htb]
      split_ifs <;> ring
    rw [htl, fromBits_toBits w (k / 2) hk_div]
    have h0 : (if k.testBit (0 : Fin (w + 1)).val then 2 ^ (0 : Fin (w + 1)).val else 0) =
        k % 2 := by
      change (if k.testBit 0 then 2 ^ 0 else 0) = k % 2
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one k with hm0 | hm1
      · simp [hm0]
      · simp [hm1]
    rw [h0, Nat.mod_add_div k 2]

/-- Exponent budget for depth-`d` top-`AND` circuits computing arbitrary symmetric functions on `m`
input bits via a radix-`B` binary-addition tree (`2 ≤ d`). -/
def symExp (m d : ℕ) : ℕ :=
  let B := Nat.nthRoot (d - 1) m + 1
  let w := Nat.log 2 (m + 1) + 1
  (d - 1) * (2 * (B * w) + 1) + 1

/-- Gate-count bound for depth-`d` top-`AND` circuits computing arbitrary symmetric functions on `m`
input bits (`2 ≤ d`). -/
def symBitSize (m d : ℕ) : ℕ :=
  2 ^ symExp m d

/-- Positivity of `symBitSize`. -/
@[simp]
theorem symBitSize_pos (m d : ℕ) : 0 < symBitSize m d :=
  Nat.two_pow_pos _

private def evalAtom {N : ℕ} : Fin N ⊕ Bool → BitString N → Bool
  | .inl i, x => x i
  | .inr b, _ => b

private def atomWeight {N m : ℕ} (atoms : Fin m → Fin N ⊕ Bool) (x : BitString N) : ℕ :=
  ∑ i : Fin m, if evalAtom (atoms i) x then 1 else 0

private theorem atomWeight_block_split {N B q m : ℕ} (hm : m ≤ B * q)
    (atoms : Fin m → Fin N ⊕ Bool) (x : BitString N) :
    atomWeight atoms x =
      ∑ a : Fin B, atomWeight (fun u : Fin q =>
        if h : (finProdFinEquiv (a, u)).val < m then atoms ⟨(finProdFinEquiv (a, u)).val, h⟩
        else .inr false) x := by
  unfold atomWeight
  let e := finProdFinEquiv (m := B) (n := q)
  have hsum : (∑ a : Fin B, ∑ u : Fin q,
      if evalAtom (if h : (e (a, u)).val < m then atoms ⟨(e (a, u)).val, h⟩ else .inr false) x
      then 1 else 0) =
      ∑ k : Fin (B * q),
        if h : k.val < m then (if evalAtom (atoms ⟨k.val, h⟩) x then 1 else 0) else 0 := by
    rw [← Fintype.sum_prod_type (f := fun p : Fin B × Fin q =>
      if evalAtom (if h : (e p).val < m then atoms ⟨(e p).val, h⟩ else .inr false) x
      then 1 else 0)]
    refine (Finset.sum_congr rfl fun p _ => ?_).trans
      (e.sum_comp (fun k : Fin (B * q) =>
        if h : k.val < m then (if evalAtom (atoms ⟨k.val, h⟩) x then 1 else 0) else 0))
    by_cases hlt : (e p).val < m
    · rw [dite_eq_left hlt, dite_eq_left hlt]
    · rw [dite_eq_right hlt, dite_eq_right hlt]; rfl
  rw [hsum]
  let emb : Fin m ↪ Fin (B * q) := ⟨fun i => ⟨i.val, i.isLt.trans_le hm⟩,
    fun i₁ i₂ heq => Fin.ext (Fin.mk.inj heq)⟩
  have hmap : (∑ i : Fin m, if evalAtom (atoms i) x then 1 else 0) =
      ∑ k ∈ univ.map emb,
        if h : k.val < m then (if evalAtom (atoms ⟨k.val, h⟩) x then 1 else 0) else 0 := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if evalAtom (atoms i) x then 1 else 0) =
      if h : i.val < m then (if evalAtom (atoms ⟨i.val, h⟩) x then 1 else 0) else 0
    rw [dite_eq_left i.isLt]
  rw [hmap]
  refine Finset.sum_subset (subset_univ _) fun k _ hk => ?_
  have hnot : ¬ k.val < m := fun hlt => hk (mem_map.2 ⟨⟨k.val, hlt⟩, mem_univ _, rfl⟩)
  rw [dite_eq_right hnot]

private theorem exists_atomWeight_bit_hasTopAnd {N B w M : ℕ} (hN : 1 ≤ N) (hM : M < 2 ^ w) :
    ∀ {c m : ℕ}, m ≤ B ^ c →
      ∀ (atoms : Fin m → Fin N ⊕ Bool),
        (∀ x, atomWeight atoms x ≤ M) →
        ∀ (s : Fin w) (pol : Bool),
          HasTopAnd N (c + 1) (2 ^ (c * (2 * (B * w) + 1) + 1))
            (fun x => (atomWeight atoms x).testBit s.val == pol)
  | 0, m, hm, atoms, _, s, pol => by
    simp only [Nat.pow_zero] at hm
    simp only [Nat.zero_add, Nat.zero_mul, Nat.pow_one]
    interval_cases m
    · have h0 (x : BitString N) : ((atomWeight atoms x).testBit s.val == pol) = (false == pol) := by
        simp [atomWeight]
      simp_rw [h0]
      exact hasTopAnd_const hN (le_refl 1) (le_refl 2) (false == pol)
    · by_cases hs0 : s.val = 0
      · have hbit (x : BitString N) :
            ((atomWeight atoms x).testBit s.val == pol) = (evalAtom (atoms 0) x == pol) := by
          simp only [atomWeight, Fin.sum_univ_one, hs0]
          cases evalAtom (atoms 0) x <;> simp
        simp_rw [hbit]
        cases ha : atoms 0 with
        | inl idx => exact hasTopAnd_proj_beq (le_refl 1) (le_refl 2) idx pol
        | inr b => exact hasTopAnd_const hN (le_refl 1) (le_refl 2) (b == pol)
      · have hbit (x : BitString N) :
            ((atomWeight atoms x).testBit s.val == pol) = (false == pol) := by
          have hlt : atomWeight atoms x < 2 ^ s.val := by
            have hle : atomWeight atoms x ≤ 1 := by
              simp only [atomWeight, Fin.sum_univ_one]; split_ifs <;> omega
            have h2s : 2 ≤ 2 ^ s.val := by
              change 2 ^ 1 ≤ 2 ^ s.val
              exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
            omega
          simp [Nat.testBit_lt_two_pow hlt]
        simp_rw [hbit]
        exact hasTopAnd_const hN (le_refl 1) (le_refl 2) (false == pol)
  | c + 1, m, hm, atoms, hbound, s, pol => by
    have hm' : m ≤ B * B ^ c := by simpa [Nat.pow_succ'] using hm
    let blk (a : Fin B) : Fin (B ^ c) → Fin N ⊕ Bool := fun u =>
      if h : (finProdFinEquiv (a, u)).val < m then atoms ⟨(finProdFinEquiv (a, u)).val, h⟩
      else .inr false
    have hblk_le (a : Fin B) (x : BitString N) : atomWeight (blk a) x ≤ M := by
      have hle_sum : atomWeight (blk a) x ≤ ∑ a' : Fin B, atomWeight (blk a') x :=
        Finset.single_le_sum (f := fun a' : Fin B => atomWeight (blk a') x)
          (fun _ _ => Nat.zero_le _) (mem_univ a)
      rw [← atomWeight_block_split hm' atoms x] at hle_sum
      exact hle_sum.trans (hbound x)
    let gs : Fin (B * w) → BooleanFunction N := fun idx x =>
      let p := finProdFinEquiv.symm idx
      (atomWeight (blk p.1) x).testBit p.2.val
    have hgs (idx : Fin (B * w)) (b : Bool) :
        HasTopAnd N (c + 1) (2 ^ (c * (2 * (B * w) + 1) + 1)) (fun x => gs idx x == b) := by
      let p := finProdFinEquiv.symm idx
      exact exists_atomWeight_bit_hasTopAnd hN hM le_rfl (blk p.1) (hblk_le p.1) p.2 b
    let hJunta (α : BitString (B * w)) : Bool :=
      (∑ a : Fin B, fromBits fun j : Fin w => α (finProdFinEquiv (a, j))).testBit s.val == pol
    have hS_ge : 2 ≤ 2 ^ (c * (2 * (B * w) + 1) + 1) := by
      change 2 ^ 1 ≤ _
      exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    have hstep := hasTopAnd_comp_junta (by omega : 1 ≤ c + 1) hS_ge gs hgs hJunta
    have heq_fn : (fun x => hJunta (fun idx => gs idx x)) =
        fun x => (atomWeight atoms x).testBit s.val == pol := by
      funext x
      dsimp only [hJunta, gs]
      rw [atomWeight_block_split hm' atoms x]
      congr 2
      refine Finset.sum_congr rfl fun a _ => ?_
      have harg : (fun j : Fin w =>
          (atomWeight (blk (finProdFinEquiv.symm (finProdFinEquiv (a, j))).1) x).testBit
            (finProdFinEquiv.symm (finProdFinEquiv (a, j))).2.val) =
          toBits w (atomWeight (blk a) x) := by
        funext j; simp only [Equiv.symm_apply_apply]; rfl
      rw [harg]
      exact fromBits_toBits w (atomWeight (blk a) x) ((hblk_le a x).trans_lt hM)
    rw [heq_fn] at hstep
    refine hstep.mono (by omega) ?_
    rw [← Nat.pow_add]
    refine Nat.pow_le_pow_right (by decide) ?_
    have hmul : (c + 1) * (2 * (B * w) + 1) + 1 =
        (2 * (B * w) + 1) + (c * (2 * (B * w) + 1) + 1) := by ring
    omega

/-- **Exact Symmetric Function Circuits with Top `AND` Gates**:
For every `N ≥ 1`, `d ≥ 2`, `m`, atom list `atoms : Fin m → Fin N ⊕ Bool`, and predicate
`P : ℕ → Bool`, the function `x ↦ P (∑ i, [atoms i x])` satisfies
`HasTopAnd N d (symBitSize m d)`. -/
theorem exists_symmetric_hasTopAnd {N d m : ℕ} (hN : 1 ≤ N) (hd : 2 ≤ d)
    (atoms : Fin m → Fin N ⊕ Bool) (P : ℕ → Bool) :
    HasTopAnd N d (symBitSize m d)
      (fun x => P (∑ i : Fin m, if match atoms i with | .inl idx => x idx | .inr b => b
        then 1 else 0)) := by
  let B := Nat.nthRoot (d - 1) m + 1
  let w := Nat.log 2 (m + 1) + 1
  have hm_lt_w : m < 2 ^ w := (Nat.lt_succ_self m).trans (Nat.lt_pow_succ_log_self (by decide) _)
  have hm_B : m ≤ B ^ (d - 1) :=
    le_of_lt ((Nat.nthRoot_lt_iff (by omega : d - 1 ≠ 0)).1 (Nat.lt_succ_self _))
  have hd_split : d - 1 = (d - 2) + 1 := by omega
  have hm' : m ≤ B * B ^ (d - 2) := by
    rw [hd_split, Nat.pow_succ'] at hm_B
    exact hm_B
  let blk (a : Fin B) : Fin (B ^ (d - 2)) → Fin N ⊕ Bool := fun u =>
    if h : (finProdFinEquiv (a, u)).val < m then atoms ⟨(finProdFinEquiv (a, u)).val, h⟩
    else .inr false
  have hblk_le (a : Fin B) (x : BitString N) : atomWeight (blk a) x ≤ m := by
    have hle_sum : atomWeight (blk a) x ≤ ∑ a' : Fin B, atomWeight (blk a') x :=
      Finset.single_le_sum (f := fun a' : Fin B => atomWeight (blk a') x)
        (fun _ _ => Nat.zero_le _) (mem_univ a)
    rw [← atomWeight_block_split hm' atoms x] at hle_sum
    have htot : atomWeight atoms x ≤ m := by
      unfold atomWeight
      calc ∑ i : Fin m, (if evalAtom (atoms i) x then 1 else 0)
          ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
        _ = m := by simp
    exact hle_sum.trans htot
  let gs : Fin (B * w) → BooleanFunction N := fun idx x =>
    let p := finProdFinEquiv.symm idx
    (atomWeight (blk p.1) x).testBit p.2.val
  have hgs (idx : Fin (B * w)) (b : Bool) :
      HasTopAnd N (d - 2 + 1) (2 ^ ((d - 2) * (2 * (B * w) + 1) + 1)) (fun x => gs idx x == b) := by
    let p := finProdFinEquiv.symm idx
    exact exists_atomWeight_bit_hasTopAnd hN hm_lt_w le_rfl (blk p.1) (hblk_le p.1) p.2 b
  let hJunta (α : BitString (B * w)) : Bool :=
    P (∑ a : Fin B, fromBits fun j : Fin w => α (finProdFinEquiv (a, j)))
  have hS_ge : 2 ≤ 2 ^ ((d - 2) * (2 * (B * w) + 1) + 1) := by
    change 2 ^ 1 ≤ _
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
  have hstep := hasTopAnd_comp_junta (by omega : 1 ≤ d - 2 + 1) hS_ge gs hgs hJunta
  have heq_fn : (fun x => hJunta (fun idx => gs idx x)) =
      fun x => P (∑ i : Fin m, if match atoms i with | .inl idx => x idx | .inr b => b
        then 1 else 0) := by
    funext x
    dsimp only [hJunta, gs]
    have hatw : (∑ i : Fin m,
        if (match atoms i with | .inl idx => x idx | .inr b => b) = true then 1 else 0) =
        atomWeight atoms x := Finset.sum_congr rfl fun i _ => by cases atoms i <;> rfl
    rw [hatw, atomWeight_block_split hm' atoms x]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have harg : (fun j : Fin w =>
        (atomWeight (blk (finProdFinEquiv.symm (finProdFinEquiv (a, j))).1) x).testBit
          (finProdFinEquiv.symm (finProdFinEquiv (a, j))).2.val) =
        toBits w (atomWeight (blk a) x) := by
      funext j; simp only [Equiv.symm_apply_apply]; rfl
    rw [harg]
    exact fromBits_toBits w (atomWeight (blk a) x) ((hblk_le a x).trans_lt hm_lt_w)
  rw [heq_fn] at hstep
  refine hstep.mono (by omega) ?_
  unfold symBitSize symExp
  rw [← Nat.pow_add]
  refine Nat.pow_le_pow_right (by decide) ?_
  dsimp only [B, w]
  have hmul : (d - 1) * (2 * ((Nat.nthRoot (d - 1) m + 1) * (Nat.log 2 (m + 1) + 1)) + 1) + 1 =
      (2 * ((Nat.nthRoot (d - 1) m + 1) * (Nat.log 2 (m + 1) + 1)) + 1) +
        ((d - 2) * (2 * ((Nat.nthRoot (d - 1) m + 1) * (Nat.log 2 (m + 1) + 1)) + 1) + 1) := by
    rw [hd_split]; ring
  omega

/-- Disjunction of `M` functions in `ac0SizeFunctions N d S` belongs to
`ac0SizeFunctions N (d + 1) (M * S + 1)`. -/
theorem exists_or_merge_ac0Size {N M d S : ℕ} (fs : Fin M → BooleanFunction N)
    (hfs : ∀ i : Fin M, fs i ∈ ac0SizeFunctions N d S) :
    (fun x => decide (∃ i : Fin M, fs i x = true)) ∈ ac0SizeFunctions N (d + 1) (M * S + 1) := by
  choose cs hc_comp hc_d hc_s using fun i => mem_ac0SizeFunctions_iff.1 (hfs i)
  have hstack : ∀ r : ℕ, (hr : r ≤ M) →
      ∃ comb : Circuit Unbounded.signature N r,
        (∀ (x : BitString N) (i : Fin r),
          comb.eval Unbounded.interpretation x i = fs ⟨i.val, i.isLt.trans_le hr⟩ x) ∧
        comb.depthWith Unbounded.andOrCost ≤ d ∧
        comb.size ≤ r * S := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨Circuit.wiring Unbounded.signature Fin.elim0, fun _ i => i.elim0, ?_, by simp⟩
      rw [Circuit.depthWith_wiring]; exact Nat.zero_le _
    | succ r ih =>
      intro hr
      obtain ⟨comb, hcomb_ev, hcomb_d, hcomb_s⟩ := ih (by omega)
      let il : Fin M := ⟨r, hr⟩
      refine ⟨comb.append (cs il), fun x i => ?_, ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun i' => ?_) i
        · have hidx : Fin.last r = Fin.natAdd r (0 : Fin 1) := Fin.ext (by simp)
          rw [hidx, Circuit.eval_append, Fin.append_right]
          exact congrFun (hc_comp il x) 0
        · have hidx : i'.castSucc = Fin.castAdd 1 i' := Fin.ext rfl
          rw [hidx, Circuit.eval_append, Fin.append_left]
          exact hcomb_ev x i'
      · exact (Circuit.depthWith_append_le _ _ _).trans (max_le hcomb_d (hc_d il))
      · rw [Circuit.size_append]
        calc comb.size + (cs il).size ≤ r * S + S := Nat.add_le_add hcomb_s (hc_s il)
          _ = (r + 1) * S := by ring
  obtain ⟨comb, hcomb_ev, hcomb_d, hcomb_s⟩ := hstack M le_rfl
  let top : Circuit Unbounded.signature M 1 :=
    Circuit.oneGate (σ := Unbounded.signature) (.or M) id
  rw [mem_ac0SizeFunctions_iff]
  refine ⟨top.comp comb, fun x => funext fun o => ?_, ?_, ?_⟩
  · rw [Subsingleton.elim o 0]
    simp only [top, Circuit.eval_comp, Circuit.eval_oneGate, id_eq, Unbounded.interpretation_or,
      single, hcomb_ev]
  · calc (top.comp comb).depthWith Unbounded.andOrCost
        ≤ top.depthWith Unbounded.andOrCost + comb.depthWith Unbounded.andOrCost :=
          Circuit.depthWith_comp_le _ _ _
      _ ≤ 1 + d := Nat.add_le_add (by simp [top, Circuit.depthWith_oneGate]) hcomb_d
      _ = d + 1 := Nat.add_comm 1 d
  · rw [Circuit.size_comp]
    simp only [top, Circuit.size_oneGate]
    omega

/-! ### Probabilistic amplification and additive approximate counting (`GapCount⁺`) -/

private theorem sum_iidPMF_prod {α : Type*} [Fintype α] (μ : PMF α) (g : α → ℝ) :
    ∀ K : ℕ,
      (∑ s : Fin K → α, ((iidPMF μ K) s).toReal * ∏ i : Fin K, g (s i)) =
        (∑ a : α, (μ a).toReal * g a) ^ K
  | 0 => by
    rw [iidPMF_zero, pow_zero, Finset.sum_eq_single Fin.elim0]
    · rw [PMF.pure_apply_self]; simp
    · intro s _ hne; exact absurd (Subsingleton.elim s Fin.elim0) hne
    · intro h; exact absurd (mem_univ _) h
  | K + 1 => by
    rw [iidPMF_succ, pow_succ']
    simp_rw [Cslib.Probability.PMF.bind_apply_toReal, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hmap_hd (hd : α) :
        (∑ s : Fin (K + 1) → α,
          (((iidPMF μ K).map (Fin.cons (α := fun _ => α) hd)) s).toReal *
            ∏ i : Fin (K + 1), g (s i)) =
          g hd * (∑ a : α, (μ a).toReal * g a) ^ K := by
      classical
      have hmap (s : Fin (K + 1) → α) :
          (((iidPMF μ K).map (Fin.cons (α := fun _ => α) hd)) s).toReal =
            ∑ tl with Fin.cons (α := fun _ => α) hd tl = s, ((iidPMF μ K) tl).toReal := by
        have hf : ((iidPMF μ K).map (Fin.cons (α := fun _ => α) hd)) s =
            ∑ tl with Fin.cons (α := fun _ => α) hd tl = s, (iidPMF μ K) tl := by
          rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
          exact Finset.sum_congr rfl fun tl _ => by
            by_cases h : s = Fin.cons (α := fun _ => α) hd tl <;> simp [h, eq_comm]
        rw [hf, ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _]
      simp_rw [hmap, Finset.sum_mul]
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (univ : Finset (Fin K → α))) (t := (univ : Finset (Fin (K + 1) → α)))
        (g := Fin.cons (α := fun _ => α) hd) (fun _ _ => mem_univ _)
        (fun tl => ((iidPMF μ K) tl).toReal * ∏ i : Fin (K + 1),
          g (Fin.cons (α := fun _ => α) hd tl i))
      have hrew : (∑ s : Fin (K + 1) → α,
          ∑ tl with Fin.cons (α := fun _ => α) hd tl = s,
            ((iidPMF μ K) tl).toReal * ∏ i : Fin (K + 1), g (s i)) =
          ∑ tl : Fin K → α, ((iidPMF μ K) tl).toReal *
            ∏ i : Fin (K + 1), g (Fin.cons (α := fun _ => α) hd tl i) :=
        (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun tl htl => by
          rw [(mem_filter.1 htl).2]).trans hfib
      rw [hrew]
      simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have hpull : (∑ tl : Fin K → α, ((iidPMF μ K) tl).toReal *
          (g hd * ∏ i : Fin K, g (tl i))) =
          g hd * ∑ tl : Fin K → α, ((iidPMF μ K) tl).toReal * ∏ i : Fin K, g (tl i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hpull, sum_iidPMF_prod μ g K]
    simp_rw [mul_assoc, ← Finset.mul_sum, hmap_hd]

/-- Number of random coordinate samples per threshold gate in `exists_gapCountAdd`. -/
noncomputable def gapCountAddSamples (n : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (9 * Real.log (32 * (n : ℝ) ^ 2) / (2 * (ε / 3) ^ 2)) + 1

/-- Gate-count bound for additive approximate counting (`GapCount⁺`) in depth `d + 1`. -/
noncomputable def gapCountAddSize (n d : ℕ) (ε : ℝ) : ℕ :=
  n * (n * symBitSize (gapCountAddSamples n ε) d + 1) + 1

/-- **Additive Approximate Counting (`GapCount⁺`)**:
For every `n ≥ 1`, `d ≥ 2`, threshold `t : ℕ`, and accuracy `0 < ε`, there exists a Boolean
function `f ∈ ac0SizeFunctions n (d + 1) (gapCountAddSize n d ε)` such that `f x = false` whenever
`weight x ≤ t` and `f x = true` whenever `t + ε * n ≤ weight x`. -/
theorem exists_gapCountAdd {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (t : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : BooleanFunction n,
      f ∈ ac0SizeFunctions n (d + 1) (gapCountAddSize n d ε) ∧
      (∀ x : BitString n, (weight x : ℝ) ≤ (t : ℝ) → f x = false) ∧
      (∀ x : BitString n, (t : ℝ) + ε * (n : ℝ) ≤ (weight x : ℝ) → f x = true) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let m := gapCountAddSamples n ε
  have hm_pos : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  have hm_r : (0 : ℝ) < (m : ℝ) := by positivity
  let U_m : PMF (Fin m → Fin n) :=
    Cslib.Probability.PMF.pi (fun _ : Fin m => Cslib.Probability.PMF.uniformOfFintype (Fin n))
  let empWt (x : BitString n) (s : Fin m → Fin n) : ℝ :=
    ∑ r : Fin m, if x (s r) then (1 : ℝ) / (m : ℝ) else 0
  let fracWt (x : BitString n) : ℝ := (weight x : ℝ) / (n : ℝ)
  let badSingle (x : BitString n) (s : Fin m → Fin n) : Prop :=
    ε / 3 ≤ |empWt x s - fracWt x|
  -- Step 1: Single-sample Hoeffding bound < 1 / (16 * n^2)
  have hsingle_bad (x : BitString n) :
      (∑ s : Fin m → Fin n, (U_m s).toReal * if badSingle x s then (1 : ℝ) else 0) ≤
        1 / (16 * (n : ℝ) ^ 2) := by
    let score : Fin m → Fin n → ℝ := fun _ i => if x i then (1 : ℝ) / (m : ℝ) else 0
    have hbd : Cslib.Probability.HasBoundedDifferences (fun s : Fin m → Fin n => empWt x s)
        (fun _ => (1 : ℝ) / (m : ℝ)) := by
      change Cslib.Probability.HasBoundedDifferences (fun s : Fin m →
        Fin n => ∑ r : Fin m, score r (s r))
        (fun _ => (1 : ℝ) / (m : ℝ))
      refine Cslib.Probability.hasBoundedDifferences_sum fun _ a b => ?_
      change |(if x a then (1 : ℝ) / m else 0) - (if x b then (1 : ℝ) / m else 0)| ≤ 1 / m
      by_cases ha : x a <;> by_cases hb : x b <;> simp [ha, hb]
    have hmean : (∑ y : Fin m → Fin n, (U_m y).toReal * empWt x y) = fracWt x := by
      have hsum := Cslib.Probability.PMF.sum_pi_mul_sum
        (fun _ : Fin m => Cslib.Probability.PMF.uniformOfFintype (Fin n)) score
      change (∑ y : Fin m → Fin n, (U_m y).toReal * ∑ r : Fin m, score r (y r)) = fracWt x
      rw [hsum]
      have hinner (r : Fin m) :
          (∑ a : Fin n, ((Cslib.Probability.PMF.uniformOfFintype (Fin n)) a).toReal *
            score r a) = fracWt x / (m : ℝ) := by
        simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, Fintype.card_fin, score, ← Finset.mul_sum]
        have hwt : (∑ a : Fin n, if x a = true then (1 : ℝ) / (m : ℝ) else 0) =
            (weight x : ℝ) / (m : ℝ) := by
          have hboole : (∑ a : Fin n, if x a = true then (1 : ℝ) else 0) = (weight x : ℝ) := by
            rw [Finset.sum_boole]; norm_cast
          calc ∑ a : Fin n, (if x a = true then (1 : ℝ) / (m : ℝ) else 0)
              = (∑ a : Fin n, if x a = true then (1 : ℝ) else 0) / (m : ℝ) := by
                rw [Finset.sum_div]
                exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
            _ = (weight x : ℝ) / (m : ℝ) := by rw [hboole]
        rw [hwt]
        dsimp only [fracWt]
        ring
      simp_rw [hinner]
      rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_r.ne']
    have hhoeff := hbd.pi_abs_sub_mean_ge
      (fun _ : Fin m => Cslib.Probability.PMF.uniformOfFintype (Fin n))
      (ε := ε / 3) (by positivity)
    rw [hmean] at hhoeff
    have htoReal := Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite U_m
      {s : Fin m → Fin n | badSingle x s}
    have hsum_c : (∑ _r : Fin m, ((1 : ℝ) / (m : ℝ)) ^ 2) = 1 / (m : ℝ) := by
      rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_r.ne']
    rw [hsum_c] at hhoeff
    have hprob_le : (∑ s : Fin m → Fin n, (U_m s).toReal * if badSingle x s then (1 : ℝ) else 0) ≤
        2 * Real.exp (-2 * (ε / 3) ^ 2 / (1 / (m : ℝ))) := by
      have hrew : (∑ s : Fin m → Fin n, (U_m s).toReal * if badSingle x s then (1 : ℝ) else 0) =
          (U_m.toOuterMeasure {s : Fin m → Fin n | badSingle x s}).toReal := by
        rw [htoReal]; rfl
      rw [hrew]
      exact hhoeff
    have hexp_bound : 2 * Real.exp (-2 * (ε / 3) ^ 2 / (1 / (m : ℝ))) ≤
        1 / (16 * (n : ℝ) ^ 2) := by
      have harg_ge : Real.log (32 * (n : ℝ) ^ 2) ≤ 2 * (ε / 3) ^ 2 * (m : ℝ) := by
        have hceil : 9 * Real.log (32 * (n : ℝ) ^ 2) / (2 * (ε / 3) ^ 2) ≤ (m : ℝ) := by
          dsimp only [m, gapCountAddSamples]
          exact (Nat.le_ceil _).trans (by push_cast; linarith)
        have hpos : (0 : ℝ) < 2 * (ε / 3) ^ 2 := by positivity
        have hlog_nn : 0 ≤ Real.log (32 * (n : ℝ) ^ 2) := by
          apply Real.log_nonneg
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith
        rw [div_le_iff₀ hpos] at hceil
        linarith
      have hdiv_eq : -2 * (ε / 3) ^ 2 / (1 / (m : ℝ)) = -(2 * (ε / 3) ^ 2 * (m : ℝ)) := by
        field_simp [hm_r.ne']
      rw [hdiv_eq]
      have h32_pos : (0 : ℝ) < 32 * (n : ℝ) ^ 2 := by positivity
      calc 2 * Real.exp (-(2 * (ε / 3) ^ 2 * (m : ℝ)))
          ≤ 2 * Real.exp (-Real.log (32 * (n : ℝ) ^ 2)) := by
            gcongr
        _ = 2 * (32 * (n : ℝ) ^ 2)⁻¹ := by rw [Real.exp_neg, Real.exp_log h32_pos]
        _ = 1 / (16 * (n : ℝ) ^ 2) := by field_simp; ring
    exact hprob_le.trans hexp_bound
  -- Step 2: Moment generating bound over n^2 independent samples via iidPMF
  let Q : PMF (Fin (n * n) → Fin m → Fin n) := iidPMF U_m (n * n)
  have hbad_x (x : BitString n) :
      (∑ S : Fin (n * n) → Fin m → Fin n, (Q S).toReal *
        if n ≤ (univ.filter fun p : Fin (n * n) => badSingle x (S p)).card
        then (1 : ℝ) else 0) < (1 / 2 : ℝ) ^ n := by
    let g (s : Fin m → Fin n) : ℝ := if badSingle x s then 8 else 1
    have hprod_eq (S : Fin (n * n) → Fin m → Fin n) :
        (∏ p : Fin (n * n), g (S p)) =
          (8 : ℝ) ^ (univ.filter fun p : Fin (n * n) => badSingle x (S p)).card := by
      have h1 : (∏ p : Fin (n * n), g (S p)) =
          ∏ p ∈ univ.filter (fun p : Fin (n * n) => badSingle x (S p)), (8 : ℝ) := by
        rw [← Finset.prod_filter_mul_prod_filter_not univ (fun p => badSingle x (S p))]
        have hT : (∏ p ∈ univ.filter (fun p => badSingle x (S p)), g (S p)) =
            ∏ p ∈ univ.filter (fun p => badSingle x (S p)), (8 : ℝ) :=
          Finset.prod_congr rfl fun p hp => by simp [g, (mem_filter.1 hp).2]
        have hF : (∏ p ∈ univ.filter (fun p => ¬ badSingle x (S p)), g (S p)) = 1 :=
          Finset.prod_eq_one fun p hp => by simp [g, (mem_filter.1 hp).2]
        rw [hT, hF, mul_one]
      rw [h1, Finset.prod_const]
    have hmarkov : (8 : ℝ) ^ n *
        (∑ S : Fin (n * n) → Fin m → Fin n, (Q S).toReal *
          if n ≤ (univ.filter fun p : Fin (n * n) => badSingle x (S p)).card
          then (1 : ℝ) else 0) ≤
        ∑ S : Fin (n * n) → Fin m → Fin n, (Q S).toReal * ∏ p : Fin (n * n), g (S p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun S _ => ?_
      rw [hprod_eq S]
      split_ifs with hge
      · rw [mul_one, mul_comm ((8 : ℝ) ^ n)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) hge) ENNReal.toReal_nonneg
      · rw [mul_zero, mul_zero]; positivity
    have hexp_prod : (∑ S : Fin (n * n) → Fin m → Fin n,
        (Q S).toReal * ∏ p : Fin (n * n), g (S p)) =
        (∑ s : Fin m → Fin n, (U_m s).toReal * g s) ^ (n * n) :=
      sum_iidPMF_prod U_m g (n * n)
    have hsingle_mgf : (∑ s : Fin m → Fin n, (U_m s).toReal * g s) ≤
        Real.exp (1 / (2 * (n : ℝ) ^ 2)) := by
      have hdecomp : (∑ s : Fin m → Fin n, (U_m s).toReal * g s) =
          1 + 7 * (∑ s : Fin m → Fin n, (U_m s).toReal * if badSingle x s then (1 : ℝ) else 0) := by
        have hpt (s : Fin m → Fin n) :
            (U_m s).toReal * g s =
              (U_m s).toReal + 7 * ((U_m s).toReal * if badSingle x s then (1 : ℝ) else 0) := by
          dsimp only [g]; split_ifs <;> ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Cslib.Probability.PMF.sum_toReal]
      rw [hdecomp]
      have h7q : 7 * (∑ s : Fin m → Fin n, (U_m s).toReal * if badSingle x s then (1 : ℝ) else 0) ≤
          1 / (2 * (n : ℝ) ^ 2) := by
        calc 7 * (∑ s, (U_m s).toReal * if badSingle x s then (1 : ℝ) else 0)
            ≤ 7 * (1 / (16 * (n : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left (hsingle_bad x) (by norm_num)
          _ ≤ 1 / (2 * (n : ℝ) ^ 2) := by
              have hnn : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
              field_simp [hnn.ne']
              norm_num
      calc 1 + 7 * (∑ s, (U_m s).toReal * if badSingle x s then (1 : ℝ) else 0)
          ≤ 1 + 1 / (2 * (n : ℝ) ^ 2) := by linarith
        _ ≤ Real.exp (1 / (2 * (n : ℝ) ^ 2)) := by
            linarith [Real.add_one_le_exp (1 / (2 * (n : ℝ) ^ 2))]
    have hmgf_lt_2 : (∑ s : Fin m → Fin n, (U_m s).toReal * g s) ^ (n * n) < 2 := by
      have hnn : 0 ≤ ∑ s : Fin m → Fin n, (U_m s).toReal * g s :=
        Finset.sum_nonneg fun s _ =>
          mul_nonneg ENNReal.toReal_nonneg (by dsimp [g]; split_ifs <;> norm_num)
      calc (∑ s, (U_m s).toReal * g s) ^ (n * n)
          ≤ (Real.exp (1 / (2 * (n : ℝ) ^ 2))) ^ (n * n) :=
            pow_le_pow_left₀ hnn hsingle_mgf (n * n)
        _ = Real.exp (((n * n : ℕ) : ℝ) * (1 / (2 * (n : ℝ) ^ 2))) := by
            rw [← Real.exp_nat_mul]
        _ = Real.exp (1 / 2) := by
            congr 1; push_cast; field_simp [(by positivity : (0 : ℝ) < n).ne']
        _ < 2 := by
            have he1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
            have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
              rw [sq, ← Real.exp_add]; norm_num
            nlinarith [Real.exp_pos (1 / 2)]
    have h8_pos : (0 : ℝ) < (8 : ℝ) ^ n := by positivity
    have hlt_div : (∑ S : Fin (n * n) → Fin m → Fin n, (Q S).toReal *
        if n ≤ (univ.filter fun p : Fin (n * n) => badSingle x (S p)).card
        then (1 : ℝ) else 0) < 2 / (8 : ℝ) ^ n := by
      rw [lt_div_iff₀' h8_pos]
      exact hmarkov.trans_lt (hexp_prod.trans_lt hmgf_lt_2)
    have h4n : (4 : ℝ) ≤ (4 : ℝ) ^ n := by
      calc (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one 4).symm
        _ ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
    have h2div8 : 2 / (8 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ n := by
      have h8eq : (8 : ℝ) ^ n = (4 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
      rw [h8eq, one_div, inv_pow, div_le_iff₀ (by positivity)]
      have h1 : (2 : ℝ) = 2 * ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ n := by
        field_simp [(by positivity : (0 : ℝ) < (2 : ℝ) ^ n).ne']
      have h2 : ((2 : ℝ) ^ n)⁻¹ * ((4 : ℝ) ^ n * (2 : ℝ) ^ n) = (4 : ℝ) ^ n := by
        field_simp [(by positivity : (0 : ℝ) < (2 : ℝ) ^ n).ne']
      linarith
    exact hlt_div.trans_le h2div8
  -- Step 3: Union bound over all 2^n inputs x : BitString n
  have hexists_good : ∃ S : Fin (n * n) → Fin m → Fin n,
      ∀ x : BitString n, (univ.filter fun p : Fin (n * n) => badSingle x (S p)).card < n := by
    by_contra hnone
    push Not at hnone
    have hsum_ge_one : (1 : ℝ) ≤ ∑ x : BitString n,
        ∑ S : Fin (n * n) → Fin m → Fin n, (Q S).toReal *
          if n ≤ (univ.filter fun p : Fin (n * n) => badSingle x (S p)).card
          then (1 : ℝ) else 0 := by
      rw [Finset.sum_comm]
      have hrow (S : Fin (n * n) → Fin m → Fin n) :
          (Q S).toReal ≤ ∑ x : BitString n, (Q S).toReal *
            if n ≤ (univ.filter fun p : Fin (n * n) => badSingle x (S p)).card
            then (1 : ℝ) else 0 := by
        obtain ⟨x₀, hx₀⟩ := hnone S
        calc (Q S).toReal = (Q S).toReal *
              if n ≤ (univ.filter fun p : Fin (n * n) => badSingle x₀ (S p)).card
              then (1 : ℝ) else 0 := by rw [ite_eq_left hx₀, mul_one]
          _ ≤ _ := Finset.single_le_sum
              (f := fun x : BitString n => (Q S).toReal *
                if n ≤ (univ.filter fun p : Fin (n * n) => badSingle x (S p)).card
                then (1 : ℝ) else 0)
              (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
              (mem_univ x₀)
      calc (1 : ℝ) = ∑ S, (Q S).toReal := (Cslib.Probability.PMF.sum_toReal Q).symm
        _ ≤ _ := Finset.sum_le_sum fun S _ => hrow S
    have hsum_lt_one : (∑ x : BitString n,
        ∑ S : Fin (n * n) → Fin m → Fin n, (Q S).toReal *
          if n ≤ (univ.filter fun p : Fin (n * n) => badSingle x (S p)).card
          then (1 : ℝ) else 0) < 1 := by
      calc _ < ∑ _x : BitString n, (1 / 2 : ℝ) ^ n :=
            Finset.sum_lt_sum_of_nonempty univ_nonempty fun x _ => hbad_x x
        _ = (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := by
            rw [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
            simp
        _ = 1 := by rw [← mul_pow]; norm_num
    linarith
  obtain ⟨S, hS_good⟩ := hexists_good
  -- Step 4: Construct the OR_n ∘ AND_n ∘ Thr_m circuit collapsing depth to d + 1
  let cellPred (k : ℕ) : Bool := decide ((t : ℝ) / (n : ℝ) + ε / 2 ≤ (k : ℝ) / (m : ℝ))
  let cellFn (i j : Fin n) : BooleanFunction n := fun x =>
    cellPred (∑ r : Fin m, if x (S (finProdFinEquiv (i, j)) r) then 1 else 0)
  have hcell_topAnd (i j : Fin n) :
      HasTopAnd n d (symBitSize m d) (cellFn i j) :=
    exists_symmetric_hasTopAnd hn hd (fun r => .inl (S (finProdFinEquiv (i, j)) r)) cellPred
  let rowFn (i : Fin n) : BooleanFunction n := fun x =>
    decide (∀ j : Fin n, cellFn i j x = true)
  have hrow_ac0 (i : Fin n) :
      rowFn i ∈ ac0SizeFunctions n d (n * symBitSize m d + 1) :=
    (exists_and_merge_circuit (by omega : 1 ≤ d) (fun j => cellFn i j)
      (fun j => hcell_topAnd i j)).mem_ac0SizeFunctions (by omega)
  let f : BooleanFunction n := fun x => decide (∃ i : Fin n, rowFn i x = true)
  refine ⟨f, exists_or_merge_ac0Size rowFn hrow_ac0, fun x hx_le => ?_, fun x hx_ge => ?_⟩
  · -- Soundness when weight x ≤ t: every good cell outputs false, so < n true cells total
    have hcell_false (p : Fin (n * n)) (hgood : ¬ badSingle x (S p)) :
        cellPred (∑ r : Fin m, if x (S p r) then 1 else 0) = false := by
      simp only [badSingle, not_le, abs_lt] at hgood
      have hwt_eq : ((∑ r : Fin m, if x (S p r) then 1 else 0 : ℕ) : ℝ) / (m : ℝ) =
          empWt x (S p) := by
        unfold empWt
        rw [Nat.cast_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs <;> simp
      have hfrac_le : fracWt x ≤ (t : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right hx_le (by positivity)
      simp only [cellPred, hwt_eq, decide_eq_false_iff_not, not_le]
      linarith
    simp only [f, rowFn, decide_eq_false_iff_not, not_exists, decide_eq_true_eq]
    intro i hall
    have hsub : (univ.map ⟨fun j : Fin n => finProdFinEquiv (i, j),
        fun j₁ j₂ heq => congrArg Prod.snd (finProdFinEquiv.injective heq)⟩) ⊆
        univ.filter fun p : Fin (n * n) => badSingle x (S p) := by
      intro p hp
      obtain ⟨j, _, rfl⟩ := mem_map.1 hp
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      by_contra hgood
      have hf0 := hcell_false (finProdFinEquiv (i, j)) hgood
      have ht0 : cellFn i j x = true := hall j
      rw [show cellFn i j x = cellPred (∑ r : Fin m, if x (S (finProdFinEquiv (i, j)) r) then 1
        else 0) from rfl, hf0] at ht0
      exact Bool.false_ne_true ht0
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_map, card_univ, Fintype.card_fin] at hcard
    exact absurd (hcard.trans_lt (hS_good x)) (lt_irrefl n)
  · -- Completeness when t + ε * n ≤ weight x: every good cell outputs true, so < n false cells
    have hcell_true (p : Fin (n * n)) (hgood : ¬ badSingle x (S p)) :
        cellPred (∑ r : Fin m, if x (S p r) then 1 else 0) = true := by
      simp only [badSingle, not_le, abs_lt] at hgood
      have hwt_eq : ((∑ r : Fin m, if x (S p r) then 1 else 0 : ℕ) : ℝ) / (m : ℝ) =
          empWt x (S p) := by
        unfold empWt
        rw [Nat.cast_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs <;> simp
      have hfrac_ge : (t : ℝ) / (n : ℝ) + ε ≤ fracWt x := by
        dsimp only [fracWt]
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < n)]
        have h1 : ((t : ℝ) / (n : ℝ) + ε) * (n : ℝ) = (t : ℝ) + ε * (n : ℝ) := by
          field_simp [(by positivity : (0 : ℝ) < n).ne']
        linarith
      simp only [cellPred, hwt_eq, decide_eq_true_iff]
      linarith
    simp only [f, rowFn, decide_eq_true_iff]
    by_contra hall_bad
    push Not at hall_bad
    choose jBad hjBad using hall_bad
    have hsub : (univ.map ⟨fun i : Fin n => finProdFinEquiv (i, jBad i),
        fun i₁ i₂ heq => congrArg Prod.fst (finProdFinEquiv.injective heq)⟩) ⊆
        univ.filter fun p : Fin (n * n) => badSingle x (S p) := by
      intro p hp
      obtain ⟨i, _, rfl⟩ := mem_map.1 hp
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      by_contra hgood
      have ht0 := hcell_true (finProdFinEquiv (i, jBad i)) hgood
      exact hjBad i ht0
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_map, card_univ, Fintype.card_fin] at hcard
    exact absurd (hcard.trans_lt (hS_good x)) (lt_irrefl n)

/-! ### Multiplicative approximate counting (`GapCountˣ`) -/

/-- Number of random OR gates sampled in `exists_gapCountMul`. -/
noncomputable def gapCountMulOrCount (n : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (2000 * (n : ℝ) / ε ^ 2) + 1

/-- Gate-count bound for multiplicative approximate counting (`GapCountˣ`) in depth `d + 2`. -/
noncomputable def gapCountMulSize (n d : ℕ) (ε : ℝ) : ℕ :=
  gapCountAddSize (gapCountMulOrCount n ε) d (ε / 40) + 2 * gapCountMulOrCount n ε + 1

private theorem exp_neg_sub_two_sq_le_one_sub {u : ℝ} (_hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-u - 2 * u ^ 2) ≤ 1 - u := by
  have h1 : (1 : ℝ) ≤ (1 - u) * (1 + (u + 2 * u ^ 2)) := by
    nlinarith [sq_nonneg u]
  have h2 : (1 - u) * (1 + (u + 2 * u ^ 2)) ≤ (1 - u) * Real.exp (u + 2 * u ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (u + 2 * u ^ 2)]) (by linarith)
  have h3 : (1 : ℝ) ≤ (1 - u) * Real.exp (u + 2 * u ^ 2) := h1.trans h2
  have hexp : Real.exp (-u - 2 * u ^ 2) = (Real.exp (u + 2 * u ^ 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hexp, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  exact h3

/-- **Multiplicative Approximate Counting (`GapCountˣ`)**:
For every `n ≥ 1`, `d ≥ 2`, `1 ≤ t`, and `0 < ε ≤ 1`, there exists a Boolean function
`f ∈ ac0SizeFunctions n (d + 2) (gapCountMulSize n d ε)` such that `f x = false` whenever
`weight x ≤ t` and `f x = true` whenever `(1 + ε) * t ≤ weight x`. -/
theorem exists_gapCountMul {n d t : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (ht : 1 ≤ t)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ f : BooleanFunction n,
      f ∈ ac0SizeFunctions n (d + 2) (gapCountMulSize n d ε) ∧
      (∀ x : BitString n, (weight x : ℝ) ≤ (t : ℝ) → f x = false) ∧
      (∀ x : BitString n, (1 + ε) * (t : ℝ) ≤ (weight x : ℝ) → f x = true) := by
  classical
  let n' := max n (Nat.ceil (20 * (t : ℝ) / ε) + 1)
  have hn_le_n' : n ≤ n' := le_max_left _ _
  have hn'_pos : 1 ≤ n' := hn.trans hn_le_n'
  have : Nonempty (Fin n') := ⟨⟨0, hn'_pos⟩⟩
  have ht_div_n' : (t : ℝ) / (n' : ℝ) ≤ ε / 20 := by
    have h1 : 20 * (t : ℝ) / ε ≤ (n' : ℝ) := by
      have hceil : 20 * (t : ℝ) / ε ≤ ((Nat.ceil (20 * (t : ℝ) / ε) + 1 : ℕ) : ℝ) := by
        exact (Nat.le_ceil _).trans (by push_cast; linarith)
      have hnat : Nat.ceil (20 * (t : ℝ) / ε) + 1 ≤ n' := le_max_right _ _
      exact hceil.trans (by exact_mod_cast hnat)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [div_le_iff₀ hε0] at h1
    linarith
  let r := Nat.ceil ((n' : ℝ) / (t : ℝ))
  have hr_ge : (n' : ℝ) / (t : ℝ) ≤ (r : ℝ) := Nat.le_ceil _
  have hr_le : (r : ℝ) ≤ (n' : ℝ) / (t : ℝ) + 1 := by
    exact le_of_lt (Nat.ceil_lt_add_one (by positivity))
  let M := gapCountMulOrCount n ε
  have hM_pos : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
  have hM_r : (0 : ℝ) < (M : ℝ) := by positivity
  -- Padded bit vector on Fin n'
  let pad (x : BitString n) (j : Fin n') : Bool :=
    if h : j.val < n then x ⟨j.val, h⟩ else false
  let orZero (x : BitString n) (v : Fin r → Fin n') : Bool :=
    decide (∀ a : Fin r, pad x (v a) = false)
  let U_r : PMF (Fin r → Fin n') :=
    Cslib.Probability.PMF.pi (fun _ : Fin r => Cslib.Probability.PMF.uniformOfFintype (Fin n'))
  have hprob_zero (x : BitString n) :
      (∑ v : Fin r → Fin n', (U_r v).toReal * if orZero x v = true then (1 : ℝ) else 0) =
        (1 - (weight x : ℝ) / (n' : ℝ)) ^ r := by
    have hprod (v : Fin r → Fin n') :
        (if orZero x v = true then (1 : ℝ) else 0) =
          ∏ a : Fin r, if pad x (v a) = false then (1 : ℝ) else 0 := by
      by_cases hall : ∀ a : Fin r, pad x (v a) = false
      · rw [ite_eq_left (by simpa [orZero] using hall)]
        exact (Finset.prod_eq_one fun a _ => ite_eq_left (hall a)).symm
      · rw [ite_eq_right (by simpa [orZero] using hall)]
        push Not at hall
        obtain ⟨a₀, ha₀⟩ := hall
        exact (Finset.prod_eq_zero (mem_univ a₀) (ite_eq_right ha₀)).symm
    have hpi_eq : U_r = iidPMF (Cslib.Probability.PMF.uniformOfFintype (Fin n')) r := by
      ext v
      have hiid_apply : ∀ (k : ℕ) (w : Fin k → Fin n'),
          iidPMF (Cslib.Probability.PMF.uniformOfFintype (Fin n')) k w =
            ∏ a : Fin k, (Cslib.Probability.PMF.uniformOfFintype (Fin n')) (w a) := by
        intro k
        induction k with
        | zero =>
          intro w
          rw [iidPMF_zero, Fin.prod_univ_zero, Subsingleton.elim w Fin.elim0, PMF.pure_apply_self]
        | succ k ih =>
          intro w
          rw [iidPMF_succ, PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (w 0)]
          · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (fun a : Fin k => w a.succ)]
            · rw [ite_eq_left (by ext i; refine Fin.cases rfl (fun j => rfl) i), ih,
                Fin.prod_univ_succ]
            · intro tl _ hne
              rw [ite_eq_right fun heq => hne (funext fun j => by
                simpa using (congrFun heq j.succ).symm)]
            · intro h; exact absurd (mem_univ _) h
          · intro b _ hne
            have h0 : ((iidPMF (Cslib.Probability.PMF.uniformOfFintype (Fin n')) k).map
                (Fin.cons b)) w = 0 := by
              rw [PMF.map_apply, tsum_fintype]
              refine Finset.sum_eq_zero fun tl _ => ite_eq_right fun heq => hne ?_
              simpa using congrFun heq.symm 0
            rw [h0, mul_zero]
          · intro h; exact absurd (mem_univ _) h
      rw [Cslib.Probability.PMF.pi_apply, hiid_apply]
    simp_rw [hprod, hpi_eq]
    rw [sum_iidPMF_prod (Cslib.Probability.PMF.uniformOfFintype (Fin n'))
      (fun j => if pad x j = false then (1 : ℝ) else 0) r]
    congr 1
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Fintype.card_fin, ← Finset.mul_sum]
    have hfalse_cnt : (∑ j : Fin n', if pad x j = false then (1 : ℝ) else 0) =
        (n' : ℝ) - (weight x : ℝ) := by
      have hsum_all : (∑ j : Fin n', ((if pad x j = false then (1 : ℝ) else 0) +
          (if pad x j = true then (1 : ℝ) else 0))) = (n' : ℝ) := by
        have h1 (j : Fin n') : (if pad x j = false then (1 : ℝ) else 0) +
            (if pad x j = true then (1 : ℝ) else 0) = 1 := by cases pad x j <;> simp
        simp [h1]
      have htrue_cnt : (∑ j : Fin n', if pad x j = true then (1 : ℝ) else 0) = (weight x : ℝ) := by
        let emb : Fin n ↪ Fin n' := ⟨fun i => ⟨i.val, i.isLt.trans_le hn_le_n'⟩,
          fun i₁ i₂ heq => Fin.ext (Fin.mk.inj heq)⟩
        have hsub : (∑ j ∈ univ.map emb, if pad x j = true then (1 : ℝ) else 0) =
            ∑ j : Fin n', if pad x j = true then (1 : ℝ) else 0 := by
          refine Finset.sum_subset (subset_univ _) fun j _ hj => ?_
          have hnot : ¬ j.val < n := fun hlt => hj (mem_map.2 ⟨⟨j.val, hlt⟩, mem_univ _, rfl⟩)
          simp [pad, hnot]
        rw [← hsub, Finset.sum_map]
        have hcongr : (∑ i : Fin n, if pad x (emb i) = true then (1 : ℝ) else 0) =
            ∑ i : Fin n, if x i = true then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun i _ => by
            change (if pad x ⟨i.val, i.isLt.trans_le hn_le_n'⟩ = true then (1 : ℝ) else 0) = _
            simp [pad, i.isLt]
        rw [hcongr, Finset.sum_boole]
        norm_cast
      rw [Finset.sum_add_distrib, htrue_cnt] at hsum_all
      linarith
    rw [hfalse_cnt]
    field_simp [(by positivity : (0 : ℝ) < n').ne']
  -- Sample M independent OR gates and apply Hoeffding + union bound over 2^n inputs
  let Q_M : PMF (Fin M → Fin r → Fin n') := Cslib.Probability.PMF.pi fun _ : Fin M => U_r
  let empZero (x : BitString n) (V : Fin M → Fin r → Fin n') : ℝ :=
    ∑ k : Fin M, if orZero x (V k) = true then (1 : ℝ) / (M : ℝ) else 0
  have hexists_V : ∃ V : Fin M → Fin r → Fin n',
      ∀ x : BitString n, |empZero x V - (1 - (weight x : ℝ) / (n' : ℝ)) ^ r| < ε / 40 := by
    have hbad_x (x : BitString n) :
        ((Q_M.toOuterMeasure {V | ε / 40 ≤
          |empZero x V - (1 - (weight x : ℝ) / (n' : ℝ)) ^ r|}).toReal)
          < (1 / 2 : ℝ) ^ n := by
      let sc : Fin M → (Fin r → Fin n') → ℝ :=
        fun _ v => if orZero x v = true then (1 : ℝ) / (M : ℝ) else 0
      have hbd : Cslib.Probability.HasBoundedDifferences (fun V => empZero x V)
          (fun _ => (1 : ℝ) / (M : ℝ)) := by
        change Cslib.Probability.HasBoundedDifferences
          (fun V : Fin M → Fin r → Fin n' => ∑ k : Fin M, sc k (V k))
          (fun _ => (1 : ℝ) / (M : ℝ))
        refine Cslib.Probability.hasBoundedDifferences_sum fun _ a b => ?_
        change |(if orZero x a = true then (1 : ℝ) / M else 0) -
          (if orZero x b = true then (1 : ℝ) / M else 0)| ≤ 1 / M
        by_cases ha : orZero x a = true <;> by_cases hb : orZero x b = true <;>
          simp [ha, hb]
      have hmean : (∑ V, (Q_M V).toReal * empZero x V) = (1 - (weight x : ℝ) / (n' : ℝ)) ^ r := by
        change (∑ V, (Q_M V).toReal * ∑ k : Fin M, sc k (V k)) = _
        rw [Cslib.Probability.PMF.sum_pi_mul_sum]
        have hin (k : Fin M) : (∑ v, (U_r v).toReal * sc k v) =
            (1 - (weight x : ℝ) / (n' : ℝ)) ^ r / (M : ℝ) := by
          rw [← hprob_zero x, Finset.sum_div]
          exact Finset.sum_congr rfl fun v _ => by dsimp [sc]; split_ifs <;> ring
        simp_rw [hin]
        rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hM_r.ne']
      have hhoeff := hbd.pi_abs_sub_mean_ge (fun _ : Fin M => U_r) (ε := ε / 40) (by positivity)
      rw [hmean] at hhoeff
      have hsum_c : (∑ _k : Fin M, ((1 : ℝ) / (M : ℝ)) ^ 2) = 1 / (M : ℝ) := by
        rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hM_r.ne']
      rw [hsum_c] at hhoeff
      refine hhoeff.trans_lt ?_
      have harg : (n : ℝ) * Real.log 2 + Real.log 2 < 2 * (ε / 40) ^ 2 * (M : ℝ) := by
        have hM_ge : 2000 * (n : ℝ) / ε ^ 2 < (M : ℝ) := by
          dsimp only [M, gapCountMulOrCount]
          exact (Nat.le_ceil _).trans_lt (by push_cast; linarith)
        have hlog2 : Real.log 2 < 1 := by
          rw [Real.log_lt_iff_lt_exp (by norm_num)]
          exact lt_trans (by norm_num) Real.exp_one_gt_d9
        have hmul : 2 * (ε / 40) ^ 2 * (2000 * (n : ℝ) / ε ^ 2) = (5 / 2 : ℝ) * (n : ℝ) := by
          field_simp [hε0.ne']; ring
        have hstep : (5 / 2 : ℝ) * (n : ℝ) < 2 * (ε / 40) ^ 2 * (M : ℝ) := by
          rw [← hmul]; exact mul_lt_mul_of_pos_left hM_ge (by positivity)
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      have hdiv_eq : -2 * (ε / 40) ^ 2 / (1 / (M : ℝ)) = -(2 * (ε / 40) ^ 2 * (M : ℝ)) := by
        field_simp [hM_r.ne']
      rw [hdiv_eq]
      calc 2 * Real.exp (-(2 * (ε / 40) ^ 2 * (M : ℝ)))
          < 2 * Real.exp (-((n : ℝ) * Real.log 2 + Real.log 2)) := by
            gcongr
        _ = (1 / 2 : ℝ) ^ n := by
            rw [Real.exp_neg, Real.exp_add, Real.exp_nat_mul,
              Real.exp_log (by norm_num : (0 : ℝ) < 2)]
            field_simp [(by positivity : (0 : ℝ) < (2 : ℝ) ^ n).ne']
            rw [← mul_pow]; norm_num
    by_contra hnone
    push Not at hnone
    have hsum_ge : (1 : ℝ) ≤ ∑ x : BitString n,
        (Q_M.toOuterMeasure {V | ε / 40 ≤
          |empZero x V - (1 - (weight x : ℝ) / (n' : ℝ)) ^ r|}).toReal := by
      simp_rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
      rw [Finset.sum_comm]
      have hrow (V : Fin M → Fin r → Fin n') :
          (Q_M V).toReal ≤ ∑ x : BitString n, (Q_M V).toReal *
            if V ∈ {V | ε / 40 ≤ |empZero x V - (1 - (weight x : ℝ) / (n' : ℝ)) ^ r|}
            then (1 : ℝ) else 0 := by
        obtain ⟨x₀, hx₀⟩ := hnone V
        have hmem : V ∈ {V | ε / 40 ≤ |empZero x₀ V - (1 - (weight x₀ : ℝ) / (n' : ℝ)) ^ r|} :=
          hx₀
        calc (Q_M V).toReal = (Q_M V).toReal *
              if V ∈ {V | ε / 40 ≤ |empZero x₀ V - (1 - (weight x₀ : ℝ) / (n' : ℝ)) ^ r|}
              then (1 : ℝ) else 0 := by rw [ite_eq_left hmem, mul_one]
          _ ≤ _ := Finset.single_le_sum
              (f := fun x : BitString n => (Q_M V).toReal *
                if V ∈ {V | ε / 40 ≤ |empZero x V - (1 - (weight x : ℝ) / (n' : ℝ)) ^ r|}
                then (1 : ℝ) else 0)
              (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
              (mem_univ x₀)
      calc (1 : ℝ) = ∑ V, (Q_M V).toReal := (Cslib.Probability.PMF.sum_toReal Q_M).symm
        _ ≤ _ := Finset.sum_le_sum fun V _ => hrow V
    have hsum_lt : (∑ x : BitString n,
        (Q_M.toOuterMeasure {V | ε / 40 ≤
          |empZero x V - (1 - (weight x : ℝ) / (n' : ℝ)) ^ r|}).toReal)
        < 1 := by
      calc _ < ∑ _x : BitString n, (1 / 2 : ℝ) ^ n :=
            Finset.sum_lt_sum_of_nonempty univ_nonempty fun x _ => hbad_x x
        _ = (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := by
            rw [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
            simp
        _ = 1 := by rw [← mul_pow]; norm_num
    linarith
  obtain ⟨V, hV⟩ := hexists_V
  -- Apply GapCount⁺ to the negated OR-gate vector (counting how many OR gates output 0)
  let θ_real : ℝ := (Real.exp (-(1 + ε)) + ε / 40) * (M : ℝ)
  let θ : ℕ := Nat.ceil θ_real
  obtain ⟨gAdd, hgAdd_ac0, hgAdd_false, hgAdd_true⟩ :=
    exists_gapCountAdd hM_pos hd θ (ε := ε / 40) (by positivity)
  let orVec (x : BitString n) : BitString M := fun k => orZero x (V k)
  let f : BooleanFunction n := fun x => !gAdd (orVec x)
  -- Build depth-1 circuit computing orVec (size ≤ 2 * M) and compose with !gAdd
  have horVec_ckt : ∃ C_or : Circuit Unbounded.signature n M,
      C_or.Computes Unbounded.interpretation orVec ∧
      C_or.depthWith Unbounded.andOrCost ≤ 1 ∧
      C_or.size ≤ 2 * M := by
    have hsingle (k : Fin M) :
        ∃ ck : Circuit Unbounded.signature n 1,
          ck.Computes Unbounded.interpretation (single (fun x => orZero x (V k))) ∧
          ck.depthWith Unbounded.andOrCost ≤ 1 ∧
          ck.size ≤ 2 := by
      let active : List (Fin n) :=
        (List.finRange r).filterMap fun a =>
          if h : (V k a).val < n then some ⟨(V k a).val, h⟩ else none
      let orG : Circuit Unbounded.signature n 1 :=
        Circuit.oneGate (σ := Unbounded.signature) (.or active.length)
          (fun idx => active[idx.val])
      let notG : Circuit Unbounded.signature 1 1 :=
        Circuit.oneGate (σ := Unbounded.signature) .not fun _ => 0
      refine ⟨notG.comp orG, fun x => funext fun o => ?_, ?_, ?_⟩
      · rw [Subsingleton.elim o 0, Bool.eq_iff_iff]
        simp only [notG, orG, Circuit.eval_comp, Circuit.eval_oneGate, Unbounded.interpretation_not,
          Unbounded.interpretation_or, single, orZero, Bool.not_eq_true', decide_eq_false_iff_not,
          decide_eq_true_iff, not_exists]
        constructor
        · intro hall a
          by_cases hlt : (V k a).val < n
          · have hmem : (⟨(V k a).val, hlt⟩ : Fin n) ∈ active := by
              rw [List.mem_filterMap]
              exact ⟨a, List.mem_finRange a, by rw [dite_eq_left hlt]⟩
            obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
            have hne := hall ⟨idx, hidx⟩
            rw [heq] at hne
            simpa [pad, hlt] using Bool.eq_false_iff.2 hne
          · simp [pad, hlt]
        · intro hall idx htrue
          have hmem : active[idx.val] ∈ active := List.getElem_mem idx.isLt
          rw [List.mem_filterMap] at hmem
          obtain ⟨a, _, hsome⟩ := hmem
          by_cases hlt : (V k a).val < n
          · rw [dite_eq_left hlt, Option.some.injEq] at hsome
            have hfa := hall a
            simp only [pad, hlt, ↓reduceDIte, hsome] at hfa
            rw [hfa] at htrue
            exact Bool.false_ne_true htrue
          · rw [dite_eq_right hlt] at hsome
            simp at hsome
      · calc (notG.comp orG).depthWith Unbounded.andOrCost
            ≤ notG.depthWith Unbounded.andOrCost + orG.depthWith Unbounded.andOrCost :=
              Circuit.depthWith_comp_le _ _ _
          _ ≤ 0 + 1 := Nat.add_le_add (by simp [notG, Circuit.depthWith_oneGate])
              (by simp [orG, Circuit.depthWith_oneGate])
          _ = 1 := Nat.zero_add 1
      · rw [Circuit.size_comp]
        simp [notG, orG, Circuit.size_oneGate]
    choose cks hck_comp hck_d hck_s using hsingle
    have hstack : ∀ q : ℕ, (hq : q ≤ M) →
        ∃ comb : Circuit Unbounded.signature n q,
          (∀ x (k : Fin q), comb.eval Unbounded.interpretation x k =
            orVec x ⟨k.val, k.isLt.trans_le hq⟩) ∧
          comb.depthWith Unbounded.andOrCost ≤ 1 ∧
          comb.size ≤ 2 * q := by
      intro q
      induction q with
      | zero =>
        intro _
        refine ⟨Circuit.wiring Unbounded.signature Fin.elim0, fun _ k => k.elim0, ?_, by simp⟩
        rw [Circuit.depthWith_wiring]; exact Nat.zero_le _
      | succ q ih =>
        intro hq
        obtain ⟨comb, hcomb_ev, hcomb_d, hcomb_s⟩ := ih (by omega)
        let kl : Fin M := ⟨q, hq⟩
        refine ⟨comb.append (cks kl), fun x k => ?_, ?_, ?_⟩
        · refine Fin.lastCases ?_ (fun k' => ?_) k
          · have hidx : Fin.last q = Fin.natAdd q (0 : Fin 1) := Fin.ext (by simp)
            rw [hidx, Circuit.eval_append, Fin.append_right]
            exact congrFun (hck_comp kl x) 0
          · have hidx : k'.castSucc = Fin.castAdd 1 k' := Fin.ext rfl
            rw [hidx, Circuit.eval_append, Fin.append_left]
            exact hcomb_ev x k'
        · exact (Circuit.depthWith_append_le _ _ _).trans (max_le hcomb_d (hck_d kl))
        · rw [Circuit.size_append]
          have hs := hck_s kl
          omega
    obtain ⟨comb, hcomb_ev, hcomb_d, hcomb_s⟩ := hstack M le_rfl
    exact ⟨comb, fun x => funext fun k => hcomb_ev x k, hcomb_d, hcomb_s⟩
  have hf_ac0 : f ∈ ac0SizeFunctions n (d + 2) (gapCountMulSize n d ε) := by
    obtain ⟨C_or, hC_or_comp, hC_or_d, hC_or_s⟩ := horVec_ckt
    obtain ⟨C_add, hC_add_comp, hC_add_d, hC_add_s⟩ := mem_ac0SizeFunctions_iff.1 hgAdd_ac0
    let notG : Circuit Unbounded.signature 1 1 :=
      Circuit.oneGate (σ := Unbounded.signature) .not fun _ => 0
    rw [mem_ac0SizeFunctions_iff]
    refine ⟨notG.comp (C_add.comp C_or), fun x => funext fun o => ?_, ?_, ?_⟩
    · rw [Subsingleton.elim o 0]
      simp only [notG, Circuit.eval_comp, Circuit.eval_oneGate, Unbounded.interpretation_not,
        hC_or_comp x, single, f]
      exact congrArg Bool.not (congrFun (hC_add_comp (orVec x)) 0)
    · calc (notG.comp (C_add.comp C_or)).depthWith Unbounded.andOrCost
          ≤ notG.depthWith Unbounded.andOrCost + (C_add.comp C_or).depthWith Unbounded.andOrCost :=
            Circuit.depthWith_comp_le _ _ _
        _ ≤ 0 + (C_add.depthWith Unbounded.andOrCost + C_or.depthWith Unbounded.andOrCost) :=
            Nat.add_le_add (by simp [notG, Circuit.depthWith_oneGate])
              (Circuit.depthWith_comp_le _ _ _)
        _ ≤ 0 + ((d + 1) + 1) := Nat.add_le_add_left (Nat.add_le_add hC_add_d hC_or_d) 0
        _ = d + 2 := by omega
    · rw [Circuit.size_comp, Circuit.size_comp]
      simp only [notG, Circuit.size_oneGate]
      unfold gapCountMulSize
      dsimp only [M] at hC_add_s hC_or_s ⊢
      omega
  -- Verify threshold separation on orVec x
  have hwt_orVec (x : BitString n) : (weight (orVec x) : ℝ) = empZero x V * (M : ℝ) := by
    unfold empZero
    rw [Finset.sum_mul]
    have hboole : (∑ k : Fin M, if orVec x k = true then (1 : ℝ) else 0) =
      (weight (orVec x) : ℝ) := by
      rw [Finset.sum_boole]; norm_cast
    rw [← hboole]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [orVec]
    split_ifs
    · field_simp [hM_r.ne']
    · simp
  refine ⟨f, hf_ac0, fun x hx_le => ?_, fun x hx_ge => ?_⟩
  · -- Case |x| ≤ t: p₀(x) ≥ exp(-(1 + ε/5)), so empZero(x) > θ/M + ε/30, gAdd = true, f = false
    have hu_le : (weight x : ℝ) / (n' : ℝ) ≤ ε / 20 :=
      (div_le_div_of_nonneg_right hx_le (by positivity)).trans ht_div_n'
    have hu_nn : 0 ≤ (weight x : ℝ) / (n' : ℝ) := by positivity
    have hp0_ge : Real.exp (-(1 + ε / 5)) ≤ (1 - (weight x : ℝ) / (n' : ℝ)) ^ r := by
      have h1 : Real.exp (-((weight x : ℝ) / (n' : ℝ)) - 2 * ((weight x : ℝ) / (n' : ℝ)) ^ 2) ≤
          1 - (weight x : ℝ) / (n' : ℝ) :=
        exp_neg_sub_two_sq_le_one_sub hu_nn (hu_le.trans (by linarith))
      have hpow : Real.exp ((r : ℝ) * (-((weight x : ℝ) / (n' : ℝ)) -
          2 * ((weight x : ℝ) / (n' : ℝ)) ^ 2)) ≤ (1 - (weight x : ℝ) / (n' : ℝ)) ^ r := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h1 r
      refine le_trans ?_ hpow
      apply Real.exp_le_exp.2
      have hru : (r : ℝ) * ((weight x : ℝ) / (n' : ℝ)) ≤ 1 + ε / 20 := by
        calc (r : ℝ) * ((weight x : ℝ) / (n' : ℝ))
            ≤ ((n' : ℝ) / (t : ℝ) + 1) * ((t : ℝ) / (n' : ℝ)) := by
              exact mul_le_mul hr_le (div_le_div_of_nonneg_right hx_le (by positivity)) hu_nn
                (by positivity)
          _ = 1 + (t : ℝ) / (n' : ℝ) := by
              field_simp [(by positivity : (0 : ℝ) < n').ne', (by positivity : (0 : ℝ) < t).ne']
          _ ≤ 1 + ε / 20 := by linarith
      have hru2 : (r : ℝ) * ((weight x : ℝ) / (n' : ℝ)) ^ 2 ≤ (1 + ε / 20) * (ε / 20) := by
        rw [sq, ← mul_assoc]
        exact mul_le_mul hru hu_le hu_nn (by positivity)
      nlinarith
    have hgap : ε / 10 ≤ Real.exp (-(1 + ε / 5)) - Real.exp (-(1 + ε)) := by
      have hfac : Real.exp (-(1 + ε / 5)) - Real.exp (-(1 + ε)) =
          Real.exp (-(1 + ε)) * (Real.exp (4 * ε / 5) - 1) := by
        rw [mul_sub, mul_one, ← Real.exp_add]
        congr 2; ring
      rw [hfac]
      have he2 : (1 / 8 : ℝ) ≤ Real.exp (-(1 + ε)) := by
        have he1 : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have he2_lt : Real.exp 2 < 8 := by
          have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          rw [this]; nlinarith [Real.exp_pos 1]
        calc (1 / 8 : ℝ) ≤ (Real.exp 2)⁻¹ := by
              rw [one_div]; exact inv_anti₀ (Real.exp_pos 2) (le_of_lt he2_lt)
          _ = Real.exp (-2) := (Real.exp_neg 2).symm
          _ ≤ Real.exp (-(1 + ε)) := Real.exp_le_exp.2 (by linarith)
      have he4 : 4 * ε / 5 ≤ Real.exp (4 * ε / 5) - 1 := by
        linarith [Real.add_one_le_exp (4 * ε / 5)]
      nlinarith
    have hdev := (abs_lt.1 (hV x)).1
    have hθ_lt : (θ : ℝ) ≤ θ_real + 1 := le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have h1_le_M : (1 : ℝ) ≤ (ε / 300) * (M : ℝ) := by
      have hM_ge : 2000 * (n : ℝ) / ε ^ 2 ≤ (M : ℝ) := by
        dsimp only [M, gapCountMulOrCount]
        exact (Nat.le_ceil _).trans (by push_cast; linarith)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h2000 : 2000 / ε ≤ (M : ℝ) := by
        calc 2000 / ε = 2000 * 1 * ε / ε ^ 2 := by field_simp [hε0.ne']
          _ ≤ 2000 * (n : ℝ) * 1 / ε ^ 2 := by gcongr
          _ = 2000 * (n : ℝ) / ε ^ 2 := by ring
          _ ≤ (M : ℝ) := hM_ge
      calc (1 : ℝ) ≤ (ε / 300) * (2000 / ε) := by field_simp [hε0.ne']; norm_num
        _ ≤ (ε / 300) * (M : ℝ) := mul_le_mul_of_nonneg_left h2000 (by positivity)
    have hwt_ge : (θ : ℝ) + (ε / 40) * (M : ℝ) ≤ (weight (orVec x) : ℝ) := by
      rw [hwt_orVec x]
      have h1 : (Real.exp (-(1 + ε)) + ε / 40 + ε / 40 + ε / 300) * (M : ℝ) ≤
          empZero x V * (M : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hM_r)
        linarith
      dsimp only [θ_real] at hθ_lt
      nlinarith
    have hg1 := hgAdd_true (orVec x) hwt_ge
    simp [f, hg1]
  · -- Case |x| ≥ (1 + ε) * t: p₀(x) ≤ exp(-(1 + ε)), so empZero(x) ≤ θ/M, gAdd = false, f = true
    have hp0_le : (1 - (weight x : ℝ) / (n' : ℝ)) ^ r ≤ Real.exp (-(1 + ε)) := by
      have hnonneg : 0 ≤ 1 - (weight x : ℝ) / (n' : ℝ) := by
        have hwn : (weight x : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (Finset.card_filter_le univ (fun i => x i = true)).trans (by simp)
        have hnn' : (n : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hn_le_n'
        have hle1 : (weight x : ℝ) / (n' : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (hwn.trans hnn')
        linarith
      have h1 : 1 - (weight x : ℝ) / (n' : ℝ) ≤ Real.exp (-((weight x : ℝ) / (n' : ℝ))) := by
        linarith [Real.add_one_le_exp (-((weight x : ℝ) / (n' : ℝ)))]
      calc (1 - (weight x : ℝ) / (n' : ℝ)) ^ r
          ≤ (Real.exp (-((weight x : ℝ) / (n' : ℝ)))) ^ r := pow_le_pow_left₀ hnonneg h1 r
        _ = Real.exp ((r : ℝ) * (-((weight x : ℝ) / (n' : ℝ)))) := (Real.exp_nat_mul _ r).symm
        _ ≤ Real.exp (-(1 + ε)) := by
            apply Real.exp_le_exp.2
            have hmul : 1 + ε ≤ (r : ℝ) * ((weight x : ℝ) / (n' : ℝ)) := by
              calc 1 + ε = ((n' : ℝ) / (t : ℝ)) * (((1 + ε) * (t : ℝ)) / (n' : ℝ)) := by
                    field_simp [(by positivity : (0 : ℝ) < n').ne',
                      (by positivity : (0 : ℝ) < t).ne']
                _ ≤ (r : ℝ) * ((weight x : ℝ) / (n' : ℝ)) :=
                    mul_le_mul hr_ge (div_le_div_of_nonneg_right hx_ge (by positivity))
                      (by positivity) (by positivity)
            linarith
    have hdev := (abs_lt.1 (hV x)).2
    have hwt_le : (weight (orVec x) : ℝ) ≤ (θ : ℝ) := by
      rw [hwt_orVec x]
      have h1 : empZero x V * (M : ℝ) ≤ θ_real := by
        dsimp only [θ_real]
        refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hM_r)
        linarith
      exact h1.trans (Nat.le_ceil θ_real)
    have hg0 := hgAdd_false (orVec x) hwt_le
    simp [f, hg0]

-- Private non-vacuity sanity check on concrete additive approximate counting
example : ∃ f : BooleanFunction 2,
    f ∈ ac0SizeFunctions 2 3 (gapCountAddSize 2 2 (1 / 2)) ∧
    (∀ x : BitString 2, (weight x : ℝ) ≤ 0 → f x = false) ∧
    (∀ x : BitString 2, 1 ≤ (weight x : ℝ) → f x = true) := by
  simpa using exists_gapCountAdd (n := 2) (d := 2) (by decide) (by decide) 0 (ε := 1 / 2)
    (by norm_num)

end CslibFrontier.Circuit
