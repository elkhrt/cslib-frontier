/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.BarringtonClass
public import CslibFrontier.Computability.Communication.KRW.SemiMonotone
public import CslibFrontier.Computability.Communication.KRW.Universal
public import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Circuit.Boolean.Spira
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Karchmer–Wigderson Composition, the KRW Conjecture, and Conditional Separation `P ⊈ NC¹`

This module completes the Karchmer–Wigderson composition framework built atop
`CslibFrontier.Computability.Communication.KRW.Universal` (Karchmer–Wigderson depth and
leaf-size equivalences, protocol rebalancing, universal relations `U_m` and `U_m ⋄ U_k`, and
unconditional parity/XOR composition lower bounds) and
`CslibFrontier.Computability.Communication.KRW.SemiMonotone` (unconditional semi-monotone
composition lower bounds for `U_m ⋄ KW_mono(g)` via `ZMod 2` block-Kronecker rank, `𝔽₂`-design
pattern matrices, reversible pebbling, and layered directed `s-t`-connectivity).

Here we develop:
1. **Shannon counting for De Morgan formula depth**: explicit cardinality upper bounds on the set
   of `b`-variable Boolean functions computable at De Morgan depth `≤ d`, yielding non-constant
   functions on `b ≥ 6` bits requiring formula depth `> b / 2` and logarithmic leaf size `> b / 8`.
2. **KRW composition conjecture interfaces**: both logarithmic leaf-size (`KRWConjecture`),
   De Morgan depth (`KRWConjectureDepth`), and Karchmer–Wigderson communication-depth
   (`KRWConjectureKW`, proved equivalent to `KRWConjectureDepth`) formulations, together with
   non-uniform super-polynomial formula separations via iterated self-composition.
3. **Uniform polynomial-time multiplexer language (`krwMuxLanguage`)**: a fully computable
   decision problem certified in `Cslib.Complexity.P Turing.MultiTapeTM.encBits` that parses a
   unary rank `r`, reads an explicit `2 ^ (2 ^ (r + 3))`-bit truth table for a Boolean function `g`,
   and evaluates the `(r + 1)`-fold block composition `g^{⋄ (r + 1)}` bottom-up.
4. **Conditional complexity separation `KRW → P ⊈ NC¹`**: proving from each of `KRWConjecture`,
   `KRWConjectureDepth`, and `KRWConjectureKW` that `krwMuxLanguage ∉ Boolean.NC 1`, hence
   `¬ (Cslib.Complexity.P Turing.MultiTapeTM.encBits ⊆ Boolean.NC 1)`.
5. **Concrete non-vacuity witnesses**: checked evaluations for parity composition, majority
   composed with parity, universal relations, and the multiplexer decider.

## Main definitions

* `Cslib.Communication.KRW.funcsAtDepth`, `Cslib.Communication.KRW.hardBoolFunc`: depth-bounded
  De Morgan function sets and Shannon-hard Boolean functions.
* `Cslib.Communication.KRW.KRWConjecture`, `Cslib.Communication.KRW.KRWConjectureDepth`,
  `Cslib.Communication.KRW.KRWConjectureKW`: KRW depth-additivity conjecture interfaces.
* `Cslib.Communication.KRW.krwFamily`: non-uniform iterated self-composition family.
* `Cslib.Communication.KRW.krwMuxDecider`, `Cslib.Communication.KRW.krwMuxLanguage`: the uniform
  polynomial-time KRW multiplexer language.

## Main results

* `Cslib.Communication.KRW.shannon_counting_hard_func`: existence of non-constant Boolean functions
  on `b ≥ 6` bits with De Morgan formula depth `> b / 2`.
* `Cslib.Communication.KRW.krwConjectureDepth_iff_krwConjectureKW`: equivalence of the De Morgan
  depth and Karchmer–Wigderson communication-depth formulations of the KRW conjecture.
* `Cslib.Communication.KRW.krw_conjecture_implies_superpoly_formula`,
  `Cslib.Communication.KRW.krw_depth_conjecture_implies_superpoly_formula`: non-uniform
  super-polynomial formula lower bounds under the KRW conjecture.
* `Cslib.Communication.KRW.krwMuxLanguage_mem_P`: polynomial-time membership of `krwMuxLanguage`.
* `Cslib.Communication.KRW.krw_conjecture_implies_P_not_subset_NC_one`,
  `Cslib.Communication.KRW.krw_depth_conjecture_implies_P_not_subset_NC_one`,
  `Cslib.Communication.KRW.krw_kw_conjecture_implies_P_not_subset_NC_one`: conditional separation
  of `P` from `NC¹` under each KRW conjecture interface.
-/

@[expose] public section

namespace Cslib.Communication.KRW

open Cslib Cslib.Communication Cslib.Circuits Turing.MultiTapeTM

/-! ### Shannon Counting for De Morgan Formula Depth -/

/-- Set of `b`-variable Boolean functions computable by a De Morgan formula of binary-gate depth
at most `d` (with constants and negations at depth `0`). -/
def funcsAtDepth (b : ℕ) : ℕ → Finset (BooleanFunction b)
  | 0 =>
    ((Finset.univ : Finset Bool).image fun (c : Bool) (_ : BitString b) => c) ∪
    ((Finset.univ : Finset (Fin b × Bool)).image fun p x => if p.2 then x p.1 else !x p.1)
  | d + 1 =>
    let S := funcsAtDepth b d
    S ∪
    S.biUnion (fun f => S.image fun g x => f x && g x) ∪
    S.biUnion (fun f => S.image fun g x => f x || g x)

@[simp] theorem funcsAtDepth_zero (b : ℕ) :
    funcsAtDepth b 0 =
      ((Finset.univ : Finset Bool).image fun (c : Bool) (_ : BitString b) => c) ∪
      ((Finset.univ : Finset (Fin b × Bool)).image fun p x => if p.2 then x p.1 else !x p.1) :=
  rfl

@[simp] theorem funcsAtDepth_succ (b d : ℕ) :
    funcsAtDepth b (d + 1) =
      funcsAtDepth b d ∪
      (funcsAtDepth b d).biUnion (fun f => (funcsAtDepth b d).image fun g x => f x && g x) ∪
      (funcsAtDepth b d).biUnion (fun f => (funcsAtDepth b d).image fun g x => f x || g x) :=
  rfl

private theorem funcsAtDepth_mono {b d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    funcsAtDepth b d₁ ⊆ funcsAtDepth b d₂ := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | @step m _ ih =>
    intro f hf
    rw [funcsAtDepth_succ]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (ih hf))

private theorem funcsAtDepth_closed_not (b d : ℕ) :
    ∀ f ∈ funcsAtDepth b d, (fun x => !f x) ∈ funcsAtDepth b d := by
  induction d with
  | zero =>
    intro f hf
    simp only [funcsAtDepth_zero, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hf ⊢
    rcases hf with ⟨c, rfl⟩ | ⟨⟨i, pos⟩, rfl⟩
    · exact Or.inl ⟨!c, rfl⟩
    · refine Or.inr ⟨(i, !pos), funext fun x => ?_⟩
      cases pos <;> simp
  | succ d ih =>
    intro f hf
    rw [funcsAtDepth_succ] at hf ⊢
    rcases Finset.mem_union.1 hf with h1 | hor
    · rcases Finset.mem_union.1 h1 with hprev | hand
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (ih f hprev))
      · rcases Finset.mem_biUnion.1 hand with ⟨g₁, hg₁, hmem⟩
        rcases Finset.mem_image.1 hmem with ⟨g₂, hg₂, rfl⟩
        refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨fun x => !g₁ x, ih g₁ hg₁, ?_⟩)
        refine Finset.mem_image.2 ⟨fun x => !g₂ x, ih g₂ hg₂, funext fun x => ?_⟩
        simp [Bool.not_and]
    · rcases Finset.mem_biUnion.1 hor with ⟨g₁, hg₁, hmem⟩
      rcases Finset.mem_image.1 hmem with ⟨g₂, hg₂, rfl⟩
      refine Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨fun x => !g₁ x, ih g₁ hg₁, ?_⟩))
      refine Finset.mem_image.2 ⟨fun x => !g₂ x, ih g₂ hg₂, funext fun x => ?_⟩
      simp [Bool.not_or]

/-- Every De Morgan formula of binary-gate depth at most `d` computes a function in
`funcsAtDepth b d`. -/
theorem mem_funcsAtDepth_of_depthWith_le {b d : ℕ} (F : Formula Boolean.signature b)
    (hd : F.depthWith Boolean.binaryCost ≤ d) :
    F.eval Boolean.interpretation ∈ funcsAtDepth b d := by
  induction F generalizing d with
  | input i =>
    refine funcsAtDepth_mono (Nat.zero_le d) ?_
    rw [funcsAtDepth_zero]
    exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i, true), Finset.mem_univ _, rfl⟩)
  | gate op args ih =>
    cases op with
    | const c =>
      refine funcsAtDepth_mono (Nat.zero_le d) ?_
      rw [funcsAtDepth_zero]
      exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨c, Finset.mem_univ _, rfl⟩)
    | not =>
      simp only [Formula.depthWith_gate, Boolean.binaryCost, add_zero] at hd
      have h0 : (args 0).depthWith Boolean.binaryCost ≤ d :=
        (Finset.le_sup (f := fun j => (args j).depthWith Boolean.binaryCost)
          (Finset.mem_univ 0)).trans hd
      have hsub := ih 0 h0
      have heval : (Formula.gate Boolean.Op.not args).eval Boolean.interpretation =
          fun x => !(args 0).eval Boolean.interpretation x := by
        funext x; rw [Formula.gate_not_eq, Formula.eval_not]
      rw [heval]
      exact funcsAtDepth_closed_not b d _ hsub
    | and =>
      simp only [Formula.depthWith_gate, Boolean.binaryCost] at hd
      have hdpos : 1 ≤ d := by omega
      obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hdpos
      have hsup := Nat.le_of_succ_le_succ hd
      have hsup0 : (args 0).depthWith Boolean.binaryCost ≤ d' :=
        (Finset.le_sup (f := fun j => (args j).depthWith Boolean.binaryCost)
          (Finset.mem_univ (0 : Fin _))).trans hsup
      have hsup1 : (args 1).depthWith Boolean.binaryCost ≤ d' :=
        (Finset.le_sup (f := fun j => (args j).depthWith Boolean.binaryCost)
          (Finset.mem_univ (1 : Fin _))).trans hsup
      have heval : (Formula.gate Boolean.Op.and args).eval Boolean.interpretation =
          fun x => (args 0).eval Boolean.interpretation x &&
            (args 1).eval Boolean.interpretation x := by
        funext x; rw [Formula.gate_and_eq, Formula.eval_and]
      rw [heval, funcsAtDepth_succ]
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨_, ih 0 hsup0, Finset.mem_image.2 ⟨_, ih 1 hsup1, rfl⟩⟩))
    | or =>
      simp only [Formula.depthWith_gate, Boolean.binaryCost] at hd
      have hdpos : 1 ≤ d := by omega
      obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hdpos
      have hsup := Nat.le_of_succ_le_succ hd
      have hsup0 : (args 0).depthWith Boolean.binaryCost ≤ d' :=
        (Finset.le_sup (f := fun j => (args j).depthWith Boolean.binaryCost)
          (Finset.mem_univ (0 : Fin _))).trans hsup
      have hsup1 : (args 1).depthWith Boolean.binaryCost ≤ d' :=
        (Finset.le_sup (f := fun j => (args j).depthWith Boolean.binaryCost)
          (Finset.mem_univ (1 : Fin _))).trans hsup
      have heval : (Formula.gate Boolean.Op.or args).eval Boolean.interpretation =
          fun x => (args 0).eval Boolean.interpretation x ||
            (args 1).eval Boolean.interpretation x := by
        funext x; rw [Formula.gate_or_eq, Formula.eval_or]
      rw [heval, funcsAtDepth_succ]
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨_, ih 0 hsup0, Finset.mem_image.2 ⟨_, ih 1 hsup1, rfl⟩⟩)

/-- Double-exponential cardinality bound on `funcsAtDepth b d`. -/
theorem funcsAtDepth_card_bound (b d : ℕ) :
    3 * (funcsAtDepth b d).card ≤ (3 * (2 * b + 2)) ^ (2 ^ d) := by
  induction d with
  | zero =>
    have hcard : (funcsAtDepth b 0).card ≤ 2 * b + 2 := by
      simp only [funcsAtDepth_zero]
      refine (Finset.card_union_le _ _).trans ?_
      have hc1 : ((Finset.univ : Finset Bool).image
          fun (c : Bool) (_ : BitString b) => c).card ≤ 2 :=
        Finset.card_image_le.trans (by simp)
      have hc2 : ((Finset.univ : Finset (Fin b × Bool)).image
          fun p (x : BitString b) => if p.2 then x p.1 else !x p.1).card ≤ 2 * b :=
        Finset.card_image_le.trans (by simp [Fintype.card_prod, Nat.mul_comm])
      omega
    simp only [Nat.pow_zero, Nat.pow_one]
    omega
  | succ d ih =>
    let S := funcsAtDepth b d
    have hne : S.Nonempty :=
      ⟨fun _ => false, mem_funcsAtDepth_of_depthWith_le (Formula.const false) (Nat.zero_le d)⟩
    have hpos : 1 ≤ S.card := Finset.card_pos.2 hne
    have hbi_le : ∀ op : Bool → Bool → Bool,
        (S.biUnion fun f => S.image fun g x => op (f x) (g x)).card ≤ S.card * S.card := by
      intro op
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ f ∈ S, (S.image fun g x => op (f x) (g x)).card
          ≤ ∑ _f ∈ S, S.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = S.card * S.card := by simp [Finset.sum_const, smul_eq_mul]
    have hstep : (funcsAtDepth b (d + 1)).card ≤ S.card + S.card * S.card + S.card * S.card := by
      rw [funcsAtDepth_succ]
      refine (Finset.card_union_le _ _).trans ?_
      refine Nat.add_le_add ((Finset.card_union_le _ _).trans ?_) (hbi_le Bool.or)
      exact Nat.add_le_add le_rfl (hbi_le Bool.and)
    have hmul3 : 3 * (funcsAtDepth b (d + 1)).card ≤ (3 * S.card) ^ 2 := by nlinarith
    calc 3 * (funcsAtDepth b (d + 1)).card ≤ (3 * S.card) ^ 2 := hmul3
      _ ≤ ((3 * (2 * b + 2)) ^ (2 ^ d)) ^ 2 := Nat.pow_le_pow_left ih 2
      _ = (3 * (2 * b + 2)) ^ (2 ^ d * 2) := (Nat.pow_mul ..).symm
      _ = (3 * (2 * b + 2)) ^ (2 ^ (d + 1)) := by rw [Nat.pow_succ]

/-- **Shannon counting theorem for De Morgan formula depth**: for all `b ≥ 6`, there exists a
non-constant `b`-bit Boolean function requiring De Morgan formula depth strictly greater than
`b / 2`. -/
theorem shannon_counting_hard_func (b : ℕ) (hb : 6 ≤ b) :
    ∃ g : BooleanFunction b, IsNonConstant g ∧ b / 2 < Boolean.formulaDepth g := by
  have hbase_le : 3 * (2 * b + 2) ≤ 2 ^ b := by
    induction b with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le hb with heq | hgt
      · have hk5 : k = 5 := by omega
        subst hk5; norm_num
      · have hk6 : 6 ≤ k := by omega
        have hih := ih hk6
        have h2k : 64 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right two_pos hk6
        rw [Nat.pow_succ]
        omega
  have hpow_gt : ∀ k : ℕ, 3 ≤ k → 2 * k < 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ihm =>
      rcases Nat.eq_or_lt_of_le hk with heq | hgt
      · have hm2 : m = 2 := by omega
        subst hm2; norm_num
      · have hm3 : 3 ≤ m := by omega
        have := ihm hm3
        have h2m : 8 ≤ 2 ^ m := by simpa using Nat.pow_le_pow_right two_pos hm3
        rw [Nat.pow_succ]
        omega
  let d := b / 2
  have hmd3 : 3 ≤ b - d := by omega
  have hbm : b ≤ 2 * (b - d) := by omega
  have hlt_exp : b * 2 ^ d < 2 ^ b := by
    have hlt1 : b < 2 ^ (b - d) := hbm.trans_lt (hpow_gt (b - d) hmd3)
    have h2pos : 0 < 2 ^ d := pow_pos two_pos d
    calc b * 2 ^ d < 2 ^ (b - d) * 2 ^ d := Nat.mul_lt_mul_of_pos_right hlt1 h2pos
      _ = 2 ^ (b - d + d) := (Nat.pow_add ..).symm
      _ = 2 ^ b := by rw [Nat.sub_add_cancel (by omega : d ≤ b)]
  have hcard_lt : (funcsAtDepth b d).card < (Finset.univ : Finset (BooleanFunction b)).card := by
    have h1 : (funcsAtDepth b d).card ≤ 3 * (funcsAtDepth b d).card := by omega
    have h2 := funcsAtDepth_card_bound b d
    have h3 : (3 * (2 * b + 2)) ^ (2 ^ d) ≤ (2 ^ b) ^ (2 ^ d) :=
      Nat.pow_le_pow_left hbase_le (2 ^ d)
    have h4 : (2 ^ b) ^ (2 ^ d) = 2 ^ (b * 2 ^ d) := (Nat.pow_mul ..).symm
    have h5 : 2 ^ (b * 2 ^ d) < 2 ^ (2 ^ b) := Nat.pow_lt_pow_right one_lt_two hlt_exp
    have huniv : (Finset.univ : Finset (BooleanFunction b)).card = 2 ^ (2 ^ b) := by
      simp [BooleanFunction, BitString]
    omega
  have hex_g : ∃ g : BooleanFunction b, g ∉ funcsAtDepth b d := by
    by_contra hnot
    push Not at hnot
    have hsub : (Finset.univ : Finset (BooleanFunction b)) ⊆ funcsAtDepth b d := fun g _ => hnot g
    have hle := Finset.card_le_card hsub
    omega
  rcases hex_g with ⟨g, hg⟩
  refine ⟨g, ?_, ?_⟩
  · have hnf : g ≠ fun _ => false := fun heq =>
      hg (heq ▸ mem_funcsAtDepth_of_depthWith_le (Formula.const false) (Nat.zero_le d))
    have hnt : g ≠ fun _ => true := fun heq =>
      hg (heq ▸ mem_funcsAtDepth_of_depthWith_le (Formula.const true) (Nat.zero_le d))
    by_contra hconst
    dsimp [IsNonConstant] at hconst
    push Not at hconst
    let x0 : BitString b := fun _ => false
    cases hx0 : g x0
    · apply hnf; funext y; rw [hconst y x0, hx0]
    · apply hnt; funext y; rw [hconst y x0, hx0]
  · by_contra hle
    have hdle : Boolean.formulaDepth g ≤ d := Nat.le_of_not_lt hle
    obtain ⟨F, hFc, hFd⟩ := Boolean.exists_computes_depthWith_eq_formulaDepth g
    have heq : F.eval Boolean.interpretation = g := funext hFc
    exact hg (heq ▸ mem_funcsAtDepth_of_depthWith_le F (hFd.le.trans hdle))

/-- Canonical Shannon-hard non-constant Boolean function on `b ≥ 6` variables. -/
noncomputable def hardBoolFunc (b : ℕ) (hb : 6 ≤ b) : BooleanFunction b :=
  Classical.choose (shannon_counting_hard_func b hb)

theorem hardBoolFunc_isNonConstant (b : ℕ) (hb : 6 ≤ b) :
    IsNonConstant (hardBoolFunc b hb) :=
  (Classical.choose_spec (shannon_counting_hard_func b hb)).1

theorem hardBoolFunc_formulaDepth_gt (b : ℕ) (hb : 6 ≤ b) :
    b / 2 < Boolean.formulaDepth (hardBoolFunc b hb) :=
  (Classical.choose_spec (shannon_counting_hard_func b hb)).2

theorem hardBoolFunc_clog_formulaSize_gt (b : ℕ) (hb : 6 ≤ b) :
    b / 8 < Nat.clog 2 (Boolean.formulaSize (hardBoolFunc b hb)) := by
  have hd := hardBoolFunc_formulaDepth_gt b hb
  have hsp := Boolean.formulaDepth_le_four_mul_clog_formulaSize (hardBoolFunc b hb)
  omega

/-! ### KRW Composition Conjecture Interfaces and Non-Uniform Separation -/

/-- Logarithmic leaf-size form of the Karchmer–Raz–Wigderson (KRW) composition conjecture:
there exist constants `c ≥ 1` and `C` such that for all non-constant Boolean functions `f, g`,
`⌈log₂ L(f)⌉ + ⌊⌈log₂ L(g)⌉ / c⌋ ≤ ⌈log₂ L(f ⋄ g)⌉ + C`. -/
def KRWConjecture : Prop :=
  ∃ c C : ℕ, 0 < c ∧
    ∀ {m k : ℕ} (f : BooleanFunction m) (g : BooleanFunction k),
      IsNonConstant f → IsNonConstant g →
      Nat.clog 2 (Boolean.formulaSize f) + Nat.clog 2 (Boolean.formulaSize g) / c ≤
        Nat.clog 2 (Boolean.formulaSize (blockCompose f g)) + C

/-- De Morgan formula-depth form of the KRW composition conjecture:
there exist constants `c ≥ 1` and `C` such that for all non-constant Boolean functions `f, g`,
`D(f) + ⌊D(g) / c⌋ ≤ D(f ⋄ g) + C`. -/
def KRWConjectureDepth : Prop :=
  ∃ c C : ℕ, 0 < c ∧
    ∀ {m k : ℕ} (f : BooleanFunction m) (g : BooleanFunction k),
      IsNonConstant f → IsNonConstant g →
      Boolean.formulaDepth f + Boolean.formulaDepth g / c ≤
        Boolean.formulaDepth (blockCompose f g) + C

/-- Karchmer–Wigderson communication-depth form of the KRW composition conjecture:
there exist constants `c ≥ 1` and `C` such that for all non-constant Boolean functions `f, g`,
`CC(KW(f)) + ⌊CC(KW(g)) / c⌋ ≤ CC(KW(f ⋄ g)) + C`. -/
def KRWConjectureKW : Prop :=
  ∃ c C : ℕ, 0 < c ∧
    ∀ {m k : ℕ} (f : BooleanFunction m) (g : BooleanFunction k),
      IsNonConstant f → IsNonConstant g →
      (kwComplexity f).toNat + (kwComplexity g).toNat / c ≤
        (kwComplexity (blockCompose f g)).toNat + C

private theorem neZero_of_isNonConstant {n : ℕ} {f : BooleanFunction n} (hf : IsNonConstant f) :
    NeZero n := by
  refine ⟨fun h0 => ?_⟩
  subst h0
  rcases hf with ⟨x, y, hne⟩
  exact hne (congrArg f (funext fun i => i.elim0))

/-- The De Morgan formula-depth and Karchmer–Wigderson communication-depth formulations of the
KRW conjecture are equivalent. -/
theorem krwConjectureDepth_iff_krwConjectureKW : KRWConjectureDepth ↔ KRWConjectureKW := by
  have heq : ∀ {n : ℕ} {f : BooleanFunction n}, IsNonConstant f →
      (kwComplexity f).toNat = Boolean.formulaDepth f := fun hf => by
    have := neZero_of_isNonConstant hf
    rw [kwComplexity_eq_formulaDepth, ENat.toNat_natCast]
  constructor <;> rintro ⟨c, C, hc, h⟩ <;> refine ⟨c, C, hc, fun f g hf hg => ?_⟩
  · rw [heq hf, heq hg, heq (isNonConstant_blockCompose hf hg)]
    exact h f g hf hg
  · have hstep := h f g hf hg
    rwa [heq hf, heq hg, heq (isNonConstant_blockCompose hf hg)] at hstep

/-- Input dimension `(2 ^ (t + 4)) ^ t` of the non-uniform KRW self-composition family. -/
def krwInputDim (t : ℕ) : ℕ := (2 ^ (t + 4)) ^ t

/-- Non-uniform Shannon-hard self-composed Boolean function family witnessing super-polynomial
De Morgan formula size and super-logarithmic depth under the KRW conjecture. -/
noncomputable def krwFamily (t : ℕ) : BooleanFunction (krwInputDim t) :=
  iterBlockCompose (hardBoolFunc (2 ^ (t + 4)) (by
    have h2 : 16 ≤ 2 ^ (t + 4) := by
      simpa using Nat.pow_le_pow_right two_pos (by omega : 4 ≤ t + 4)
    omega)) t

theorem krwFamily_isNonConstant (t : ℕ) : IsNonConstant (krwFamily t) :=
  isNonConstant_iterBlockCompose (hardBoolFunc_isNonConstant _ _) t

private theorem cube_succ_le_pow (t : ℕ) : (t + 1) ^ 3 ≤ 27 * 2 ^ t := by
  induction t with
  | zero => norm_num
  | succ k ih =>
    rcases Nat.lt_or_ge k 3 with hk | hk
    · rcases show k = 0 ∨ k = 1 ∨ k = 2 by omega with rfl | rfl | rfl <;> norm_num
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hk
      have hdiff : 2 * (u + 3 + 1) ^ 3 =
          (u + 3 + 2) ^ 3 + (u ^ 3 + 9 * u ^ 2 + 21 * u + 3) := by ring
      have hc : (u + 3 + 2) ^ 3 ≤ 2 * (u + 3 + 1) ^ 3 := by rw [hdiff]; exact Nat.le_add_right _ _
      calc (u + 3 + 1 + 1) ^ 3 = (u + 3 + 2) ^ 3 := by ring
        _ ≤ 2 * (u + 3 + 1) ^ 3 := hc
        _ ≤ 2 * (27 * 2 ^ (u + 3)) := Nat.mul_le_mul_left 2 ih
        _ = 27 * (2 ^ (u + 3) * 2 ^ 1) := by ring
        _ = 27 * 2 ^ (u + 3 + 1) := by rw [← Nat.pow_add]

private theorem mul_cube_bounds (t : ℕ) :
    1 ≤ (t + 1) ^ 3 ∧ t ≤ (t + 1) ^ 3 ∧ t * (t + 4) + 1 ≤ 5 * (t + 1) ^ 3 := by
  have h1 : (t + 1) ^ 3 = 1 + (t ^ 3 + 3 * t ^ 2 + 3 * t) := by ring
  have h2 : (t + 1) ^ 3 = t + (t ^ 3 + 3 * t ^ 2 + 2 * t + 1) := by ring
  have h3 : 5 * (t + 1) ^ 3 = (t * (t + 4) + 1) + (5 * t ^ 3 + 14 * t ^ 2 + 11 * t + 4) := by ring
  exact ⟨by rw [h1]; exact Nat.le_add_right _ _,
    by rw [h2]; exact Nat.le_add_right _ _,
    by rw [h3]; exact Nat.le_add_right _ _⟩

private theorem poly_le_coeff_cube_1 (M D C t : ℕ) :
    M + D * (t * (t + 4) + 1) + t * C + t ≤ (M + D * 5 + C + 1) * (t + 1) ^ 3 := by
  rcases mul_cube_bounds t with ⟨h1, ht, h5⟩
  calc M + D * (t * (t + 4) + 1) + t * C + t
      = M * 1 + D * (t * (t + 4) + 1) + t * C + t := by ring
    _ ≤ M * (t + 1) ^ 3 + D * (5 * (t + 1) ^ 3) + (t + 1) ^ 3 * C + (t + 1) ^ 3 :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (Nat.mul_le_mul_left M h1) (Nat.mul_le_mul_left D h5))
          (Nat.mul_le_mul_right C ht)) ht
    _ = (M + D * 5 + C + 1) * (t + 1) ^ 3 := by ring

private theorem poly_le_coeff_cube_4 (M D C t : ℕ) :
    4 * (M + D * (t * (t + 4) + 1)) + t * C + t ≤
      (4 * M + 4 * D * 5 + C + 10) * (t + 1) ^ 3 := by
  rcases mul_cube_bounds t with ⟨h1, ht, h5⟩
  calc 4 * (M + D * (t * (t + 4) + 1)) + t * C + t
      = 4 * (M * 1) + 4 * (D * (t * (t + 4) + 1)) + t * C + t := by ring
    _ ≤ 4 * (M * (t + 1) ^ 3) + 4 * (D * (5 * (t + 1) ^ 3)) + (t + 1) ^ 3 * C + (t + 1) ^ 3 :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left M h1))
          (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left D h5)))
          (Nat.mul_le_mul_right C ht)) ht
    _ = (4 * M + 4 * D * 5 + C + 1) * (t + 1) ^ 3 := by ring
    _ ≤ (4 * M + 4 * D * 5 + C + 10) * (t + 1) ^ 3 := Nat.mul_le_mul_right _ (by omega)

private theorem coeff_cube_lt_t_pow (A t : ℕ) (ht : 27 * A + 1 ≤ t) :
    A * (t + 1) ^ 3 < t * 2 ^ (t + 1) := by
  calc A * (t + 1) ^ 3 ≤ A * (27 * 2 ^ t) := Nat.mul_le_mul_left A (cube_succ_le_pow t)
    _ = (27 * A) * 2 ^ t := by ring
    _ < t * 2 ^ t := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos two_pos t)
    _ ≤ t * 2 ^ (t + 1) := Nat.mul_le_mul_left t (Nat.pow_le_pow_right two_pos (by omega))

private theorem mul_div_add_gt {a c t : ℕ} (hc : 0 < c) (ht : 1 ≤ t) :
    t * a < c * (t * (a / c) + t) := by
  have hmod := Nat.div_add_mod a c
  have hltm := Nat.mod_lt a hc
  have h1 : a < c * (a / c) + c := by omega
  calc t * a < t * (c * (a / c) + c) := Nat.mul_lt_mul_of_pos_left h1 ht
    _ = c * (t * (a / c) + t) := by ring

private theorem two_pow_clog_le_two_mul (x : ℕ) (hx : 1 ≤ x) : 2 ^ Nat.clog 2 x ≤ 2 * x := by
  rcases Nat.eq_zero_or_pos (Nat.clog 2 x) with hc0 | hcpos
  · rw [hc0]; omega
  · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' hcpos
    have hlt : 2 ^ c < x := (Nat.lt_clog_iff_pow_lt one_lt_two).1 (by omega)
    rw [hc, Nat.pow_succ]
    omega

/-- Conditional on `KRWConjecture`, the family `krwFamily` requires super-polynomial De Morgan
formula leaf size and super-logarithmic De Morgan formula depth. -/
theorem krw_conjecture_implies_superpoly_formula (hkrw : KRWConjecture) :
    ∀ D M : ℕ, ∃ t₀ : ℕ, ∀ t ≥ t₀,
      M * (krwInputDim t + 1) ^ D < Boolean.formulaSize (krwFamily t) ∧
      D * Nat.clog 2 (krwInputDim t + 1) + M < Boolean.formulaDepth (krwFamily t) := by
  rcases hkrw with ⟨c, C, hc, hstep⟩
  intro D M
  let M' := max M (2 ^ (M + D))
  let A := c * (M' + D * 5 + C + 1)
  refine ⟨27 * A + 1, fun t ht => ?_⟩
  let b := 2 ^ (t + 4)
  have hb6 : 6 ≤ b := by
    have h16 : 16 ≤ b := by
      simpa [b] using Nat.pow_le_pow_right two_pos (by omega : 4 ≤ t + 4)
    omega
  let g := hardBoolFunc b hb6
  have hg_nc : IsNonConstant g := hardBoolFunc_isNonConstant b hb6
  have hiter_lb : ∀ u : ℕ,
      u * (Nat.clog 2 (Boolean.formulaSize g) / c) ≤
        Nat.clog 2 (Boolean.formulaSize (iterBlockCompose g u)) + u * C := by
    intro u
    induction u with
    | zero => simp
    | succ k ih =>
      have h1 := hstep (iterBlockCompose g k) g (isNonConstant_iterBlockCompose hg_nc k) hg_nc
      have h2 : Nat.clog 2 (Boolean.formulaSize (iterBlockCompose g (k + 1))) =
          Nat.clog 2 (Boolean.formulaSize (blockCompose (iterBlockCompose g k) g)) := rfl
      rw [h2, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]
      omega
  have ht_lb : t * (Nat.clog 2 (Boolean.formulaSize g) / c) ≤
      Nat.clog 2 (Boolean.formulaSize (krwFamily t)) + t * C := hiter_lb t
  have hg_clog : 2 ^ (t + 1) ≤ Nat.clog 2 (Boolean.formulaSize g) := by
    have hgt := hardBoolFunc_clog_formulaSize_gt b hb6
    have hb8 : b / 8 = 2 ^ (t + 1) := by
      have hpow : b = 2 ^ (t + 1) * 8 := by
        dsimp only [b]
        rw [show t + 4 = (t + 1) + 3 by omega, Nat.pow_add, show (2 ^ 3 : ℕ) = 8 by norm_num]
      rw [hpow, Nat.mul_div_cancel _ (by omega)]
    dsimp only [g]
    omega
  have hmul_c : t * 2 ^ (t + 1) <
      c * (Nat.clog 2 (Boolean.formulaSize (krwFamily t)) + t * C + t) := by
    have h1 : t * (2 ^ (t + 1) / c) ≤ Nat.clog 2 (Boolean.formulaSize (krwFamily t)) + t * C :=
      (Nat.mul_le_mul_left t (Nat.div_le_div_right hg_clog)).trans ht_lb
    have hgt_div := mul_div_add_gt (a := 2 ^ (t + 1)) hc (by omega : 1 ≤ t)
    exact hgt_div.trans_le (Nat.mul_le_mul_left c (by omega))
  have hdim_eq : krwInputDim t = 2 ^ (t * (t + 4)) := by
    simp only [krwInputDim, ← Nat.pow_mul, mul_comm]
  have hdim_ub : krwInputDim t + 1 ≤ 2 ^ (t * (t + 4) + 1) := by
    have hpos : 1 ≤ 2 ^ (t * (t + 4)) := Nat.one_le_pow _ _ two_pos
    rw [hdim_eq, Nat.pow_succ]
    omega
  have hpoly_ub : M' * (krwInputDim t + 1) ^ D ≤ 2 ^ (M' + D * (t * (t + 4) + 1)) := by
    calc M' * (krwInputDim t + 1) ^ D
        ≤ 2 ^ M' * (2 ^ (t * (t + 4) + 1)) ^ D :=
          Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hdim_ub D)
      _ = 2 ^ M' * 2 ^ (D * (t * (t + 4) + 1)) := by
          rw [← Nat.pow_mul, mul_comm (t * (t + 4) + 1) D]
      _ = 2 ^ (M' + D * (t * (t + 4) + 1)) := (Nat.pow_add ..).symm
  have hclog_poly : Nat.clog 2 (M' * (krwInputDim t + 1) ^ D) ≤ M' + D * (t * (t + 4) + 1) :=
    (Nat.clog_mono_right 2 hpoly_ub).trans ((Nat.clog_le_iff_le_pow one_lt_two).2 le_rfl)
  have hdom : c * (M' + D * (t * (t + 4) + 1) + t * C + t) < t * 2 ^ (t + 1) := by
    have hcube := coeff_cube_lt_t_pow A t ht
    have hmul := Nat.mul_le_mul_left c (poly_le_coeff_cube_1 M' D C t)
    dsimp only [A] at hcube
    rw [← mul_assoc] at hmul
    exact hmul.trans_lt hcube
  have hclog_lt : Nat.clog 2 (M' * (krwInputDim t + 1) ^ D) <
      Nat.clog 2 (Boolean.formulaSize (krwFamily t)) := by
    by_contra hnot
    have hle := Nat.le_of_not_lt hnot
    have h1 : c * (Nat.clog 2 (Boolean.formulaSize (krwFamily t)) + t * C + t) ≤
        c * (M' + D * (t * (t + 4) + 1) + t * C + t) :=
      Nat.mul_le_mul_left c (by omega)
    omega
  have hM'_lt_leaves : M' * (krwInputDim t + 1) ^ D < Boolean.formulaSize (krwFamily t) := by
    by_contra hnot
    have hmono := Nat.clog_mono_right 2 (Nat.le_of_not_lt hnot)
    omega
  constructor
  · exact (Nat.mul_le_mul_right _ (le_max_left M (2 ^ (M + D)))).trans_lt hM'_lt_leaves
  · have hleaves_ub : 2 ^ (D * Nat.clog 2 (krwInputDim t + 1) + M) ≤
        M' * (krwInputDim t + 1) ^ D := by
      have hclog_pow := two_pow_clog_le_two_mul (krwInputDim t + 1) (by omega)
      calc 2 ^ (D * Nat.clog 2 (krwInputDim t + 1) + M)
          = 2 ^ M * (2 ^ Nat.clog 2 (krwInputDim t + 1)) ^ D := by
            rw [Nat.add_comm, Nat.pow_add, ← Nat.pow_mul, mul_comm (Nat.clog 2 _) D]
        _ ≤ 2 ^ M * (2 * (krwInputDim t + 1)) ^ D :=
            Nat.mul_le_mul_left (2 ^ M) (Nat.pow_le_pow_left hclog_pow D)
        _ = (2 ^ M * 2 ^ D) * (krwInputDim t + 1) ^ D := by rw [mul_pow, mul_assoc]
        _ = 2 ^ (M + D) * (krwInputDim t + 1) ^ D := by rw [← Nat.pow_add]
        _ ≤ M' * (krwInputDim t + 1) ^ D :=
            Nat.mul_le_mul_right _ (le_max_right M (2 ^ (M + D)))
    have hpow_lt : 2 ^ (D * Nat.clog 2 (krwInputDim t + 1) + M) <
        2 ^ Boolean.formulaDepth (krwFamily t) :=
      hleaves_ub.trans_lt (hM'_lt_leaves.trans_le
        (Boolean.formulaSize_le_two_pow_formulaDepth (krwFamily t)))
    exact (Nat.pow_lt_pow_iff_right one_lt_two).1 hpow_lt

/-- Conditional on `KRWConjectureDepth`, `krwFamily` also requires super-polynomial De Morgan
formula leaf size and super-logarithmic depth. -/
theorem krw_depth_conjecture_implies_superpoly_formula (hkrw : KRWConjectureDepth) :
    ∀ D M : ℕ, ∃ t₀ : ℕ, ∀ t ≥ t₀,
      M * (krwInputDim t + 1) ^ D < Boolean.formulaSize (krwFamily t) ∧
      D * Nat.clog 2 (krwInputDim t + 1) + M < Boolean.formulaDepth (krwFamily t) := by
  rcases hkrw with ⟨c, C, hc, hstep⟩
  intro D M
  let A := c * (4 * M + 4 * D * 5 + C + 10)
  refine ⟨27 * A + 1, fun t ht => ?_⟩
  let b := 2 ^ (t + 4)
  have hb6 : 6 ≤ b := by
    have h16 : 16 ≤ b := by
      simpa [b] using Nat.pow_le_pow_right two_pos (by omega : 4 ≤ t + 4)
    omega
  let g := hardBoolFunc b hb6
  have hg_nc : IsNonConstant g := hardBoolFunc_isNonConstant b hb6
  have hiter_lb : ∀ u : ℕ,
      u * (Boolean.formulaDepth g / c) ≤ Boolean.formulaDepth (iterBlockCompose g u) + u * C := by
    intro u
    induction u with
    | zero => simp
    | succ k ih =>
      have h1 := hstep (iterBlockCompose g k) g (isNonConstant_iterBlockCompose hg_nc k) hg_nc
      have h2 : Boolean.formulaDepth (iterBlockCompose g (k + 1)) =
          Boolean.formulaDepth (blockCompose (iterBlockCompose g k) g) := rfl
      rw [h2, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]
      omega
  have ht_lb : t * (Boolean.formulaDepth g / c) ≤ Boolean.formulaDepth (krwFamily t) + t * C :=
    hiter_lb t
  have hg_d : 2 ^ (t + 3) ≤ Boolean.formulaDepth g := by
    have hgt := hardBoolFunc_formulaDepth_gt b hb6
    have hb2 : b / 2 = 2 ^ (t + 3) := by
      have hpow : b = 2 ^ (t + 3) * 2 := by
        dsimp only [b]; rw [show t + 4 = (t + 3) + 1 by omega, Nat.pow_succ]
      rw [hpow, Nat.mul_div_cancel _ two_pos]
    dsimp only [g]
    omega
  have hmul_c : t * 2 ^ (t + 3) < c * (Boolean.formulaDepth (krwFamily t) + t * C + t) := by
    have h1 : t * (2 ^ (t + 3) / c) ≤ Boolean.formulaDepth (krwFamily t) + t * C :=
      (Nat.mul_le_mul_left t (Nat.div_le_div_right hg_d)).trans ht_lb
    have hgt_div := mul_div_add_gt (a := 2 ^ (t + 3)) hc (by omega : 1 ≤ t)
    exact hgt_div.trans_le (Nat.mul_le_mul_left c (by omega))
  have hdim_eq : krwInputDim t = 2 ^ (t * (t + 4)) := by
    simp only [krwInputDim, ← Nat.pow_mul, mul_comm]
  have hdim_ub : krwInputDim t + 1 ≤ 2 ^ (t * (t + 4) + 1) := by
    have hpos : 1 ≤ 2 ^ (t * (t + 4)) := Nat.one_le_pow _ _ two_pos
    rw [hdim_eq, Nat.pow_succ]
    omega
  have hclog_dim : Nat.clog 2 (krwInputDim t + 1) ≤ t * (t + 4) + 1 :=
    (Nat.clog_mono_right 2 hdim_ub).trans ((Nat.clog_le_iff_le_pow one_lt_two).2 le_rfl)
  have hpoly_ub : M * (krwInputDim t + 1) ^ D ≤ 2 ^ (M + D * (t * (t + 4) + 1)) := by
    calc M * (krwInputDim t + 1) ^ D
        ≤ 2 ^ M * (2 ^ (t * (t + 4) + 1)) ^ D :=
          Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hdim_ub D)
      _ = 2 ^ M * 2 ^ (D * (t * (t + 4) + 1)) := by rw [← Nat.pow_mul, mul_comm (t * (t + 4) + 1) D]
      _ = 2 ^ (M + D * (t * (t + 4) + 1)) := (Nat.pow_add ..).symm
  have hclog_poly : Nat.clog 2 (M * (krwInputDim t + 1) ^ D) ≤ M + D * (t * (t + 4) + 1) :=
    (Nat.clog_mono_right 2 hpoly_ub).trans ((Nat.clog_le_iff_le_pow one_lt_two).2 le_rfl)
  have hdom : c * (4 * (M + D * (t * (t + 4) + 1)) + t * C + t) < t * 2 ^ (t + 3) := by
    have hcube := coeff_cube_lt_t_pow A t ht
    have h3 : t * 2 ^ (t + 1) ≤ t * 2 ^ (t + 3) :=
      Nat.mul_le_mul_left t (Nat.pow_le_pow_right two_pos (by omega))
    have hmul := Nat.mul_le_mul_left c (poly_le_coeff_cube_4 M D C t)
    dsimp only [A] at hcube
    rw [← mul_assoc] at hmul
    exact hmul.trans_lt (hcube.trans_le h3)
  have hd_gt_4 : 4 * (M + D * (t * (t + 4) + 1)) < Boolean.formulaDepth (krwFamily t) := by
    by_contra hnot
    have hle := Nat.le_of_not_lt hnot
    have h1 : c * (Boolean.formulaDepth (krwFamily t) + t * C + t) ≤
        c * (4 * (M + D * (t * (t + 4) + 1)) + t * C + t) :=
      Nat.mul_le_mul_left c (by omega)
    omega
  have hmul_dim : D * Nat.clog 2 (krwInputDim t + 1) ≤ D * (t * (t + 4) + 1) :=
    Nat.mul_le_mul_left D hclog_dim
  constructor
  · have hsp := Boolean.formulaDepth_le_four_mul_clog_formulaSize (krwFamily t)
    have hclog_lt : Nat.clog 2 (M * (krwInputDim t + 1) ^ D) <
        Nat.clog 2 (Boolean.formulaSize (krwFamily t)) := by omega
    by_contra hnot
    have hmono := Nat.clog_mono_right 2 (Nat.le_of_not_lt hnot)
    omega
  · omega

/-! ### Uniform Polynomial-Time KRW Multiplexer Language `krwMuxLanguage` -/

/-- Block width `b_r = 2 ^ (r + 3)` (`≥ 8`) at rank `r` of the KRW multiplexer family. -/
def krwMuxB (r : ℕ) : ℕ := 2 ^ (r + 3)

/-- Slice input length `N_r = (r + 1) + 2 ^ b_r + b_r ^ (r + 1)` of `krwMuxLanguage` at rank `r`:
`r + 1` bits for the unary header `1^r 0`, `2 ^ b_r` bits for the truth table of `g`, and
`b_r ^ (r + 1)` bits for the leaf assignment `x`. -/
def krwMuxDim (r : ℕ) : ℕ :=
  (r + 1) + 2 ^ krwMuxB r + (krwMuxB r) ^ (r + 1)

/-- Step function for parsing the unary header `1^r 0` in a left fold: state `(seenZero, ones)`. -/
def parseMuxHeaderStep (st : Bool × ℕ) (bit : Bool) : Bool × ℕ :=
  if st.1 then (true, st.2) else if bit then (false, st.2 + 1) else (true, st.2)

/-- Left-fold unary header parser returning `(seenZero, r)` where `r` is the number of leading
`true` bits before the first `false` delimiter. -/
def parseMuxHeader (w : List Bool) : Bool × ℕ :=
  w.foldl parseMuxHeaderStep (false, 0)

private theorem foldl_parseMuxHeaderStep_true (l : List Bool) (n : ℕ) :
    l.foldl parseMuxHeaderStep (true, n) = (true, n) := by
  induction l with
  | nil => rfl
  | cons b tl ih =>
    simp only [List.foldl_cons, parseMuxHeaderStep, ↓reduceIte]
    exact ih

private theorem foldl_parseMuxHeaderStep_replicate (r n : ℕ) :
    (List.replicate r true).foldl parseMuxHeaderStep (false, n) = (false, n + r) := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    simp only [List.replicate_succ, List.foldl_cons, parseMuxHeaderStep, Bool.false_eq_true,
      ↓reduceIte]
    rw [ih (n + 1)]
    congr 1; omega

theorem parseMuxHeader_replicate_append (r : ℕ) (rest : List Bool) :
    parseMuxHeader (List.replicate r true ++ false :: rest) = (true, r) := by
  simp only [parseMuxHeader, List.foldl_append, foldl_parseMuxHeaderStep_replicate, Nat.zero_add,
    List.foldl_cons, parseMuxHeaderStep, Bool.false_eq_true, ↓reduceIte,
    foldl_parseMuxHeaderStep_true]

private theorem parseMuxHeaderStep_snd_le (w : List Bool) (st : Bool × ℕ) :
    (w.foldl parseMuxHeaderStep st).2 ≤ st.2 + w.length := by
  induction w generalizing st with
  | nil => simp
  | cons b tl ih =>
    simp only [List.foldl_cons, List.length_cons]
    refine (ih _).trans ?_
    dsimp only [parseMuxHeaderStep]
    split_ifs <;> omega

private theorem parseMuxHeader_computableInPolyTime :
    ComputableInPolyTime parseMuxHeader encBits (encPair encBool encUnary) := by
  have hstep : ComputableInPolyTime (fun p : (Bool × ℕ) × Bool => parseMuxHeaderStep p.1 p.2)
      (encPair (encPair encBool encUnary) encBool) (encPair encBool encUnary) := by
    unfold parseMuxHeaderStep
    fun_prop
  refine ComputableInPolyTime.foldl' (encA := encBool) (encL := encBits)
    (encB := encPair encBool encUnary) (list := id) (init := fun _ => (false, 0))
    (step := parseMuxHeaderStep) ComputableInPolyTime.id' (ComputableInPolyTime.const (false, 0))
    hstep (B := fun w => 3 + w.length) (PolyBounded.const 3 |>.add PolyBounded.self) ?_
  intro w i _
  have hle := parseMuxHeaderStep_snd_le (w.take i) (false, 0)
  simp only [id_eq, length_encPair, encBool_apply, List.length_singleton, encUnary_apply,
    List.length_replicate, List.length_take] at hle ⊢
  omega

/-- Saturating exponentiation `min cap (base ^ exp)` computed in `exp` unary steps. -/
def cappedPow (cap base exp : ℕ) : ℕ :=
  (fun acc => min cap (acc * base))^[exp] (min cap 1)

private theorem cappedPow_le_cap (cap base exp : ℕ) : cappedPow cap base exp ≤ cap := by
  induction exp with
  | zero => exact Nat.min_le_left _ _
  | succ e _ =>
    rw [cappedPow, Function.iterate_succ_apply']
    exact Nat.min_le_left _ _

private theorem cappedPow_eq_of_le {cap base exp : ℕ} (hbase : 1 ≤ base)
    (hle : base ^ exp ≤ cap) : cappedPow cap base exp = base ^ exp := by
  induction exp with
  | zero =>
    simp only [cappedPow, Function.iterate_zero_apply, Nat.pow_zero] at hle ⊢
    exact Nat.min_eq_right hle
  | succ e ih =>
    have hprev : base ^ e ≤ cap := by
      have : base ^ e * 1 ≤ base ^ e * base := Nat.mul_le_mul_left _ hbase
      rw [Nat.mul_one, ← Nat.pow_succ] at this
      exact this.trans hle
    rw [cappedPow, Function.iterate_succ_apply']
    change min cap (cappedPow cap base e * base) = base ^ (e + 1)
    rw [ih hprev, ← Nat.pow_succ]
    exact Nat.min_eq_right hle

private theorem cappedPow_computableInPolyTime {α : Type} {encIn : α ↪ List Bool}
    {cap base exp : α → ℕ}
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hbase : ComputableInPolyTime base encIn encUnary)
    (hexp : ComputableInPolyTime exp encIn encUnary) :
    ComputableInPolyTime (fun x => cappedPow (cap x) (base x) (exp x)) encIn encUnary := by
  have hstep : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => min p.1.1 (p.2 * p.1.2))
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by fun_prop
  have hinit : ComputableInPolyTime (fun x => min (cap x) 1) encIn encUnary := by fun_prop
  exact ComputableInPolyTime.iterateWith (step := fun p acc => min p.1 (acc * p.2))
    (hcap.prod hbase) hexp hinit hstep hcap.polyBounded
    fun x i _ => by
      simp only [encUnary_apply, List.length_replicate]
      exact cappedPow_le_cap (cap x) (base x) i

/-- Truth-table serialization of `g : BooleanFunction b` into `2 ^ b` bits indexed by
most-significant-bit-first binary value (`BitString.binaryWord`). -/
def truthTableOfBoolFunc {b : ℕ} (g : BooleanFunction b) : List Bool :=
  List.ofFn fun idx : Fin (2 ^ b) =>
    g fun i : Fin b => (BitString.binaryWord b idx.val)[i.val]'(by
      rw [BitString.length_binaryWord idx.isLt]; exact i.isLt)

@[simp] theorem length_truthTableOfBoolFunc {b : ℕ} (g : BooleanFunction b) :
    (truthTableOfBoolFunc g).length = 2 ^ b := by
  simp [truthTableOfBoolFunc]

/-- Truth-table lookup reading bit `boundedBinaryValue tt.length blk` of `tt`. -/
def ttLookup (tt blk : List Bool) : Bool :=
  tt.getD (BitString.boundedBinaryValue tt.length blk) false

theorem ttLookup_truthTableOfBoolFunc {b : ℕ} (g : BooleanFunction b) (u : BitString b) :
    ttLookup (truthTableOfBoolFunc g) (List.ofFn u) = g u := by
  unfold ttLookup
  rw [length_truthTableOfBoolFunc, BitString.boundedBinaryValue_eq]
  have hlt : BitString.binaryValue (List.ofFn u) < 2 ^ b := by
    simpa [List.length_ofFn] using BitString.binaryValue_lt_two_pow (List.ofFn u)
  rw [Nat.min_eq_right hlt.le]
  have hlt' : BitString.binaryValue (List.ofFn u) < (truthTableOfBoolFunc g).length := by
    simp [hlt]
  rw [List.getD, List.getElem?_eq_getElem hlt', Option.getD_some]
  simp only [truthTableOfBoolFunc, List.getElem_ofFn]
  congr 1
  funext i
  have hword : BitString.binaryWord b (BitString.binaryValue (List.ofFn u)) = List.ofFn u :=
    BitString.binaryValue_injective_of_length_eq
      (by rw [BitString.length_binaryWord hlt, List.length_ofFn])
      (BitString.binaryValue_binaryWord b _)
  simp [hword]

private theorem ttLookup_computableInPolyTime {α : Type} {encIn : α ↪ List Bool}
    {tt blk : α → List Bool}
    (htt : ComputableInPolyTime tt encIn encBits)
    (hblk : ComputableInPolyTime blk encIn encBits) :
    ComputableInPolyTime (fun x => ttLookup (tt x) (blk x)) encIn encBool := by
  unfold ttLookup
  fun_prop

/-- One step of chunked layer evaluation on state `(rem, out)`: consumes a `b`-bit block from `rem`
and appends `ttLookup tt (rem.take b)` to `out` (no-op if `rem` is empty or `b = 0`). -/
def evalMuxLayerStep (b : ℕ) (tt : List Bool) (st : List Bool × List Bool) :
    List Bool × List Bool :=
  if st.1.isEmpty || (b == 0) then st
  else (st.1.drop b, st.2 ++ [ttLookup tt (st.1.take b)])

/-- One bottom-up composition layer mapping `m * b` bits to `m` bits via `ttLookup tt`. -/
def evalMuxLayer (b : ℕ) (tt cur : List Bool) : List Bool :=
  ((evalMuxLayerStep b tt)^[cur.length] (cur, [])).2

private theorem evalMuxLayerStep_len_le (b : ℕ) (tt : List Bool) (st : List Bool × List Bool) :
    (evalMuxLayerStep b tt st).1.length + (evalMuxLayerStep b tt st).2.length ≤
      st.1.length + st.2.length := by
  unfold evalMuxLayerStep
  split_ifs with h
  · exact le_rfl
  · simp only [Bool.or_eq_true, List.isEmpty_iff, beq_iff_eq, not_or] at h
    have hpos1 : 1 ≤ st.1.length := by
      cases hst : st.1 with
      | nil => exact absurd hst h.1
      | cons _ _ => simp
    have hbpos : 1 ≤ b := by omega
    simp only [List.length_drop, List.length_append, List.length_singleton]
    omega

private theorem evalMuxLayerStep_iter_len_le (b : ℕ) (tt : List Bool) (i : ℕ)
    (st : List Bool × List Bool) :
    ((evalMuxLayerStep b tt)^[i] st).1.length + ((evalMuxLayerStep b tt)^[i] st).2.length ≤
      st.1.length + st.2.length := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (evalMuxLayerStep_len_le b tt _).trans ih

theorem length_evalMuxLayer_le (b : ℕ) (tt cur : List Bool) :
    (evalMuxLayer b tt cur).length ≤ cur.length := by
  have h := evalMuxLayerStep_iter_len_le b tt cur.length (cur, [])
  simp only [List.length_nil, add_zero] at h
  dsimp only [evalMuxLayer]
  omega

private theorem evalMuxLayerStep_nil (b : ℕ) (tt out : List Bool) (k : ℕ) :
    (evalMuxLayerStep b tt)^[k] ([], out) = ([], out) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [evalMuxLayerStep]

private theorem evalMuxLayerStep_ofFn_iter {m b : ℕ} (hb : 1 ≤ b) (tt : List Bool)
    (x : BitString (m * b)) :
    ∀ k ≤ m, (evalMuxLayerStep b tt)^[k] (List.ofFn x, []) =
      ((List.ofFn x).drop (k * b),
        (List.range k).map fun i => ttLookup tt (BitString.listBlock b (List.ofFn x) i)) := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hnonempty : ((List.ofFn x).drop (k * b)).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff_exists_mem]
      have hlen : k * b < (List.ofFn x).length := by
        rw [List.length_ofFn]
        have : (k + 1) * b ≤ m * b := Nat.mul_le_mul_right b hk
        rw [Nat.succ_mul] at this
        omega
      refine ⟨(List.ofFn x)[k * b], ?_⟩
      have hdrop_pos : 0 < ((List.ofFn x).drop (k * b)).length := by
        rw [List.length_drop]; omega
      have hmem := List.getElem_mem hdrop_pos
      simpa [List.getElem_drop] using hmem
    have hb0 : (b == 0) = false := beq_false_of_ne (by omega)
    simp only [evalMuxLayerStep, hnonempty, hb0, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      List.drop_drop, List.range_succ, List.map_append, List.map_singleton]
    refine Prod.ext ?_ ?_
    · rw [Nat.succ_mul]
    · simp only [BitString.listBlock]

theorem evalMuxLayer_ofFn {m b : ℕ} (hb : 1 ≤ b) (g : BooleanFunction b)
    (x : BitString (m * b)) :
    evalMuxLayer b (truthTableOfBoolFunc g) (List.ofFn x) =
      List.ofFn fun i : Fin m => g (BitString.block x i) := by
  unfold evalMuxLayer
  rw [List.length_ofFn]
  have hm_le : m ≤ m * b := Nat.le_mul_of_pos_right m hb
  have hiter : (evalMuxLayerStep b (truthTableOfBoolFunc g))^[m * b] (List.ofFn x, []) =
      (evalMuxLayerStep b (truthTableOfBoolFunc g))^[m * b - m]
        ((evalMuxLayerStep b (truthTableOfBoolFunc g))^[m] (List.ofFn x, [])) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hm_le]
  rw [hiter, evalMuxLayerStep_ofFn_iter hb _ x m le_rfl]
  have hdrop : (List.ofFn x).drop (m * b) = [] :=
    List.drop_eq_nil_of_le (by simp)
  rw [hdrop, evalMuxLayerStep_nil]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  have hblk := BitString.listBlock_ofFn x ⟨i, hi⟩
  exact (congrArg (ttLookup (truthTableOfBoolFunc g)) hblk).trans
    (ttLookup_truthTableOfBoolFunc g _)

private theorem evalMuxLayer_computableInPolyTime :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => evalMuxLayer p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) encBits) encBits := by
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × (List Bool × List Bool) => evalMuxLayerStep q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encBits) (encPair encBits encBits)) (encPair encBits encBits) := by
    unfold evalMuxLayerStep
    have hcond : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × (List Bool × List Bool) => q.2.1.isEmpty || (q.1.1 == 0))
        (encPair (encPair encUnary encBits) (encPair encBits encBits)) encBool := by fun_prop
    have hdrop : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × (List Bool × List Bool) => q.2.1.drop q.1.1)
        (encPair (encPair encUnary encBits) (encPair encBits encBits)) encBits := by fun_prop
    have htake : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × (List Bool × List Bool) => q.2.1.take q.1.1)
        (encPair (encPair encUnary encBits) (encPair encBits encBits)) encBits := by fun_prop
    have hlu : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × (List Bool × List Bool) =>
          ttLookup q.1.2 (q.2.1.take q.1.1))
        (encPair (encPair encUnary encBits) (encPair encBits encBits)) encBool :=
      ttLookup_computableInPolyTime (by fun_prop) htake
    have hbit : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × (List Bool × List Bool) =>
          [ttLookup q.1.2 (q.2.1.take q.1.1)])
        (encPair (encPair encUnary encBits) (encPair encBits encBits)) encBits :=
      (ComputableInPolyTime.of_finite (fun b : Bool => [b]) (encIn := encBool)
        (encOut := encBits)).comp hlu
    have happ : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × (List Bool × List Bool) =>
          q.2.2 ++ [ttLookup q.1.2 (q.2.1.take q.1.1)])
        (encPair (encPair encUnary encBits) (encPair encBits encBits)) encBits :=
      ComputableInPolyTime.bitsAppend (by fun_prop) hbit
    exact hcond.ite' (by fun_prop) (hdrop.prod happ)
  have hcount : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2.length)
      (encPair (encPair encUnary encBits) encBits) encUnary := by fun_prop
  have hinit : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => (p.2, ([] : List Bool)))
      (encPair (encPair encUnary encBits) encBits) (encPair encBits encBits) := by fun_prop
  have hiter := ComputableInPolyTime.iterateWith
    (step := fun q => evalMuxLayerStep q.1 q.2)
    (ComputableInPolyTime.fst (encPair encUnary encBits) encBits) hcount hinit hstep
    (bound := fun p : (ℕ × List Bool) × List Bool => 2 * p.2.length + 1 + p.2.length)
    ((PolyBounded.const 2 |>.mul hcount.polyBounded).add (.const 1) |>.add hcount.polyBounded)
    fun p i _ => by
      have hlen := evalMuxLayerStep_iter_len_le p.1.1 p.1.2 i (p.2, [])
      simp only [length_encPair, encBits_apply, List.length_nil, add_zero] at hlen ⊢
      omega
  exact (ComputableInPolyTime.snd encBits encBits).comp hiter

/-- Iterated `t`-layer multiplexer evaluation. -/
def evalMuxIter (b : ℕ) (tt : List Bool) (t : ℕ) (cur : List Bool) : List Bool :=
  (evalMuxLayer b tt)^[t] cur

private theorem length_evalMuxIter_le (b : ℕ) (tt : List Bool) (t : ℕ) (cur : List Bool) :
    (evalMuxIter b tt t cur).length ≤ cur.length := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [evalMuxIter, Function.iterate_succ_apply']
    exact (length_evalMuxLayer_le b tt _).trans ih

theorem evalMuxIter_ofFn {b : ℕ} (hb : 1 ≤ b) (g : BooleanFunction b) :
    ∀ (t : ℕ) (x : BitString (b ^ t)),
      (evalMuxIter b (truthTableOfBoolFunc g) t (List.ofFn x)).headD false =
        iterBlockCompose g t x
  | 0, x => by
    simp [evalMuxIter, iterBlockCompose]
  | t + 1, x => by
    rw [evalMuxIter, Function.iterate_succ_apply]
    let x' : BitString (b ^ t * b) := x
    change (evalMuxIter b (truthTableOfBoolFunc g) t
      (evalMuxLayer b (truthTableOfBoolFunc g) (List.ofFn x'))).headD false =
      iterBlockCompose g (t + 1) x'
    rw [evalMuxLayer_ofFn (m := b ^ t) hb g x', evalMuxIter_ofFn hb g t]
    rfl

private theorem evalMuxIter_computableInPolyTime {α : Type} {encIn : α ↪ List Bool}
    {b t : α → ℕ} {tt cur : α → List Bool}
    (hb : ComputableInPolyTime b encIn encUnary)
    (htt : ComputableInPolyTime tt encIn encBits)
    (ht : ComputableInPolyTime t encIn encUnary)
    (hcur : ComputableInPolyTime cur encIn encBits) :
    ComputableInPolyTime (fun x => evalMuxIter (b x) (tt x) (t x) (cur x)) encIn encBits := by
  unfold evalMuxIter
  exact ComputableInPolyTime.iterateWith (step := fun p => evalMuxLayer p.1 p.2)
    (hb.prod htt) ht hcur evalMuxLayer_computableInPolyTime
    (bound := fun x => (cur x).length) hcur.polyBounded_length fun x i _ => by
      simpa only [encBits_apply, evalMuxIter] using length_evalMuxIter_le (b x) (tt x) i (cur x)

/-- **Computable KRW multiplexer decider**: parses `1^r 0 || tt || x`, verifies that
`|tt ++ x| = 2 ^ b_r + b_r ^ (r + 1)` with `b_r = 2 ^ (r + 3)`, and evaluates the `(r + 1)`-fold
block composition `(funcOfTT tt)^{⋄ (r + 1)}(x)`. -/
def krwMuxDecider (w : List Bool) : Bool :=
  let hdr := parseMuxHeader w
  let seenZero := hdr.1
  let r := hdr.2
  let rest := w.drop (r + 1)
  let cap := rest.length + 1
  let b := cappedPow cap 2 (r + 3)
  let pow2b := cappedPow cap 2 b
  let powbt := cappedPow cap b (r + 1)
  let valid := seenZero && (decide (b < cap)) && (decide (pow2b < cap)) &&
    (decide (powbt < cap)) && (pow2b + powbt == rest.length)
  if valid then (evalMuxIter b (rest.take pow2b) (r + 1) (rest.drop pow2b)).headD false
  else false

/-- **The polynomial-time KRW multiplexer language**: the set of Boolean strings accepted by
`krwMuxDecider`. -/
def krwMuxLanguage : Language Bool :=
  {w | krwMuxDecider w = true}

/-- Exact semantic specification of `krwMuxDecider` on well-formed rank-`r` inputs. -/
theorem krwMuxDecider_spec (r : ℕ) (g : BooleanFunction (krwMuxB r))
    (x : BitString ((krwMuxB r) ^ (r + 1))) :
    krwMuxDecider (List.replicate r true ++ false :: (truthTableOfBoolFunc g ++ List.ofFn x)) =
      iterBlockCompose g (r + 1) x := by
  let b := krwMuxB r
  let rest := truthTableOfBoolFunc g ++ List.ofFn x
  have hrest_len : rest.length = 2 ^ b + b ^ (r + 1) := by
    simp [rest, b, List.length_append, length_truthTableOfBoolFunc, List.length_ofFn]
  have hdrop : (List.replicate r true ++ false :: rest).drop (r + 1) = rest := by
    rw [show List.replicate r true ++ false :: rest =
      (List.replicate r true ++ [false]) ++ rest by simp]
    exact List.drop_left' (by simp)
  have hb_pos : 1 ≤ b := Nat.one_le_pow _ _ two_pos
  have hb_le : b ≤ rest.length := by
    rw [hrest_len]
    exact (Nat.lt_two_pow_self (n := b)).le.trans (Nat.le_add_right _ _)
  have h2b_le : 2 ^ b ≤ rest.length := by rw [hrest_len]; exact Nat.le_add_right _ _
  have hbt_le : b ^ (r + 1) ≤ rest.length := by rw [hrest_len]; exact Nat.le_add_left _ _
  have hcb : cappedPow (rest.length + 1) 2 (r + 3) = b :=
    cappedPow_eq_of_le (by omega) (by change b ≤ rest.length + 1; omega)
  have hc2b : cappedPow (rest.length + 1) 2 b = 2 ^ b :=
    cappedPow_eq_of_le (by omega) (by omega)
  have hcbt : cappedPow (rest.length + 1) b (r + 1) = b ^ (r + 1) :=
    cappedPow_eq_of_le hb_pos (by omega)
  have htake : rest.take (2 ^ b) = truthTableOfBoolFunc g := by
    dsimp only [rest]
    exact List.take_left' (length_truthTableOfBoolFunc g)
  have hdrop2 : rest.drop (2 ^ b) = List.ofFn x := by
    dsimp only [rest]
    exact List.drop_left' (length_truthTableOfBoolFunc g)
  unfold krwMuxDecider
  rw [parseMuxHeader_replicate_append]
  dsimp only
  rw [hdrop, hcb, hc2b, hcbt]
  have hb_lt : b < rest.length + 1 := by omega
  have h2b_lt : 2 ^ b < rest.length + 1 := by omega
  have hbt_lt : b ^ (r + 1) < rest.length + 1 := by omega
  have hvalid : (true && decide (b < rest.length + 1) && decide (2 ^ b < rest.length + 1) &&
      decide (b ^ (r + 1) < rest.length + 1) && (2 ^ b + b ^ (r + 1) == rest.length)) = true := by
    rw [decide_eq_true hb_lt, decide_eq_true h2b_lt, decide_eq_true hbt_lt, hrest_len]
    simp
  rw [hvalid]
  simp only [↓reduceIte, htake, hdrop2]
  exact evalMuxIter_ofFn hb_pos g (r + 1) x

/-- `krwMuxDecider` is computable in polynomial time on multi-tape Turing machines. -/
theorem krwMuxDecider_computableInPolyTime :
    ComputableInPolyTime krwMuxDecider encBits encBool := by
  have hhdr := parseMuxHeader_computableInPolyTime
  have hseen : ComputableInPolyTime (fun w => (parseMuxHeader w).1) encBits encBool := hhdr.fst'
  have hr : ComputableInPolyTime (fun w => (parseMuxHeader w).2) encBits encUnary := hhdr.snd'
  have hr1 : ComputableInPolyTime (fun w => (parseMuxHeader w).2 + 1) encBits encUnary :=
    ComputableInPolyTime.unary_add' hr (ComputableInPolyTime.const 1)
  have hr3 : ComputableInPolyTime (fun w => (parseMuxHeader w).2 + 3) encBits encUnary :=
    ComputableInPolyTime.unary_add' hr (ComputableInPolyTime.const 3)
  have hrest : ComputableInPolyTime (fun w => w.drop ((parseMuxHeader w).2 + 1)) encBits encBits :=
    ComputableInPolyTime.bitsDropWithInput ComputableInPolyTime.id' hr1
  have hlen : ComputableInPolyTime
      (fun w => (w.drop ((parseMuxHeader w).2 + 1)).length) encBits encUnary := by fun_prop
  have hcap : ComputableInPolyTime
      (fun w => (w.drop ((parseMuxHeader w).2 + 1)).length + 1) encBits encUnary :=
    ComputableInPolyTime.unary_add' hlen (ComputableInPolyTime.const 1)
  have hb : ComputableInPolyTime
      (fun w => cappedPow ((w.drop ((parseMuxHeader w).2 + 1)).length + 1) 2
        ((parseMuxHeader w).2 + 3)) encBits encUnary :=
    cappedPow_computableInPolyTime hcap (ComputableInPolyTime.const 2) hr3
  have hpow2b : ComputableInPolyTime
      (fun w => cappedPow ((w.drop ((parseMuxHeader w).2 + 1)).length + 1) 2
        (cappedPow ((w.drop ((parseMuxHeader w).2 + 1)).length + 1) 2
          ((parseMuxHeader w).2 + 3))) encBits encUnary :=
    cappedPow_computableInPolyTime hcap (ComputableInPolyTime.const 2) hb
  have hpowbt : ComputableInPolyTime
      (fun w => cappedPow ((w.drop ((parseMuxHeader w).2 + 1)).length + 1)
        (cappedPow ((w.drop ((parseMuxHeader w).2 + 1)).length + 1) 2
          ((parseMuxHeader w).2 + 3))
        ((parseMuxHeader w).2 + 1)) encBits encUnary :=
    cappedPow_computableInPolyTime hcap hb hr1
  have h1 : ComputableInPolyTime
      (fun w => decide (cappedPow ((w.drop ((parseMuxHeader w).2 + 1)).length + 1) 2
          ((parseMuxHeader w).2 + 3) <
        (w.drop ((parseMuxHeader w).2 + 1)).length + 1)) encBits encBool :=
    ComputableInPolyTime.unary_lt.comp (hb.prod hcap)
  have h2 : ComputableInPolyTime
      (fun w => decide (cappedPow ((w.drop ((parseMuxHeader w).2 + 1)).length + 1) 2
          (cappedPow ((w.drop ((parseMuxHeader w).2 + 1)).length + 1) 2
            ((parseMuxHeader w).2 + 3)) <
        (w.drop ((parseMuxHeader w).2 + 1)).length + 1)) encBits encBool :=
    ComputableInPolyTime.unary_lt.comp (hpow2b.prod hcap)
  have h3 : ComputableInPolyTime
      (fun w => decide (cappedPow ((w.drop ((parseMuxHeader w).2 + 1)).length + 1)
          (cappedPow ((w.drop ((parseMuxHeader w).2 + 1)).length + 1) 2
            ((parseMuxHeader w).2 + 3))
          ((parseMuxHeader w).2 + 1) <
        (w.drop ((parseMuxHeader w).2 + 1)).length + 1)) encBits encBool :=
    ComputableInPolyTime.unary_lt.comp (hpowbt.prod hcap)
  have h4 : ComputableInPolyTime
      (fun w => (cappedPow ((w.drop ((parseMuxHeader w).2 + 1)).length + 1) 2
          (cappedPow ((w.drop ((parseMuxHeader w).2 + 1)).length + 1) 2
            ((parseMuxHeader w).2 + 3)) +
        cappedPow ((w.drop ((parseMuxHeader w).2 + 1)).length + 1)
          (cappedPow ((w.drop ((parseMuxHeader w).2 + 1)).length + 1) 2
            ((parseMuxHeader w).2 + 3))
          ((parseMuxHeader w).2 + 1)) ==
        (w.drop ((parseMuxHeader w).2 + 1)).length) encBits encBool :=
    ComputableInPolyTime.unary_beq (ComputableInPolyTime.unary_add' hpow2b hpowbt) hlen
  have hvalid :=
    ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and' hseen h1) h2) h3) h4
  have htt := ComputableInPolyTime.bitsTakeWithInput hrest hpow2b
  have hcur := ComputableInPolyTime.bitsDropWithInput hrest hpow2b
  have heval :=
    (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
      (evalMuxIter_computableInPolyTime hb htt hr1 hcur)
  exact hvalid.ite' heval (ComputableInPolyTime.const false)

/-- **Uniform polynomial-time membership**: `krwMuxLanguage ∈ P`. -/
theorem krwMuxLanguage_mem_P : krwMuxLanguage ∈ Cslib.Complexity.P encBits :=
  ⟨krwMuxDecider, krwMuxDecider_computableInPolyTime, fun _ => Iff.rfl⟩

/-! ### Prefix Restriction and Conditional Separation `KRW → P ⊈ NC¹` -/

private theorem slice_dec_eq {L : Language Bool} {dec : List Bool → Bool}
    (hL : ∀ w, w ∈ L ↔ dec w = true) (m : ℕ) (z : BitString m) :
    L.slice m z = dec (List.ofFn z) := by
  rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
  exact hL (List.ofFn z)

private def prefixPad (pref : List Bool) {n : ℕ} (x : BitString n) :
    BitString (pref.length + n) :=
  fun i => if h : i.val < pref.length then pref[i.val] else x ⟨i.val - pref.length, by omega⟩

private theorem ofFn_prefixPad (pref : List Bool) {n : ℕ} (x : BitString n) :
    List.ofFn (prefixPad pref x) = pref ++ List.ofFn x := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.length_ofFn] at hi
  rw [List.getElem_ofFn, prefixPad]
  by_cases h : i < pref.length
  · simp [h, List.getElem_append_left h]
  · simp [h, List.getElem_append_right (Nat.le_of_not_lt h)]

private theorem leafSize_bind_le_of_le_one {σ : Signature} {n m : ℕ}
    {s : Fin n → Formula σ m} (hs : ∀ i, (s i).leafSize ≤ 1) (F : Formula σ n) :
    (F.bind s).leafSize ≤ F.leafSize := by
  induction F with
  | input i => exact hs i
  | gate op args ih =>
    rw [Formula.gate_bind, Formula.leafSize_gate, Formula.leafSize_gate]
    exact Finset.sum_le_sum fun j _ => ih j

private theorem depthWith_bind_le_zero {σ : Signature} {n m : ℕ} (cost : σ.Op → ℕ)
    {s : Fin n → Formula σ m} (hs : ∀ i, (s i).depthWith cost = 0) (F : Formula σ n) :
    (F.bind s).depthWith cost ≤ F.depthWith cost := by
  induction F with
  | input i => simp [hs i]
  | gate op args ih =>
    rw [Formula.gate_bind, Formula.depthWith_gate, Formula.depthWith_gate]
    have hsup : (Finset.univ.sup fun j => ((args j).bind s).depthWith cost) ≤
        Finset.univ.sup fun j => (args j).depthWith cost :=
      Finset.sup_le fun j _ => (ih j).trans
        (Finset.le_sup (f := fun j => (args j).depthWith cost) (Finset.mem_univ j))
    omega

/-- Fixing a prefix of a language slice does not increase its De Morgan formula leaf size. -/
theorem formulaSize_prefix_le {L : Language Bool} {dec : List Bool → Bool}
    (hL : ∀ w, w ∈ L ↔ dec w = true) (pref : List Bool) (n : ℕ) :
    Boolean.formulaSize (fun x : BitString n => dec (pref ++ List.ofFn x)) ≤
      Boolean.formulaSize (L.slice (pref.length + n)) := by
  obtain ⟨F, hFc, hFL⟩ := Boolean.exists_computes_leafSize_eq (L.slice (pref.length + n))
  let s : Fin (pref.length + n) → Formula Boolean.signature n := fun i =>
    if h : i.val < pref.length then Formula.const pref[i.val]
    else Formula.input ⟨i.val - pref.length, by omega⟩
  have hcomp : (F.bind s).Computes Boolean.interpretation
      (fun x : BitString n => dec (pref ++ List.ofFn x)) := fun x => by
    rw [Formula.eval_bind]
    have hfun : (fun i => (s i).eval Boolean.interpretation x) = prefixPad pref x := by
      funext i
      dsimp only [s, prefixPad]
      split_ifs <;> rfl
    rw [hfun, hFc, slice_dec_eq hL, ofFn_prefixPad]
  have hs : ∀ i, (s i).leafSize ≤ 1 := fun i => by dsimp only [s]; split_ifs <;> simp
  exact (Boolean.formulaSize_le hcomp).trans ((leafSize_bind_le_of_le_one hs F).trans hFL.le)

/-- Fixing a prefix of a language slice does not increase its De Morgan formula depth. -/
theorem formulaDepth_prefix_le {L : Language Bool} {dec : List Bool → Bool}
    (hL : ∀ w, w ∈ L ↔ dec w = true) (pref : List Bool) (n : ℕ) :
    Boolean.formulaDepth (fun x : BitString n => dec (pref ++ List.ofFn x)) ≤
      Boolean.formulaDepth (L.slice (pref.length + n)) := by
  obtain ⟨F, hFc, hFd⟩ := Boolean.exists_computes_depthWith_eq_formulaDepth
    (L.slice (pref.length + n))
  let s : Fin (pref.length + n) → Formula Boolean.signature n := fun i =>
    if h : i.val < pref.length then Formula.const pref[i.val]
    else Formula.input ⟨i.val - pref.length, by omega⟩
  have hcomp : (F.bind s).Computes Boolean.interpretation
      (fun x : BitString n => dec (pref ++ List.ofFn x)) := fun x => by
    rw [Formula.eval_bind]
    have hfun : (fun i => (s i).eval Boolean.interpretation x) = prefixPad pref x := by
      funext i
      dsimp only [s, prefixPad]
      split_ifs <;> rfl
    rw [hfun, hFc, slice_dec_eq hL, ofFn_prefixPad]
  have hs : ∀ i, (s i).depthWith Boolean.binaryCost = 0 := fun i => by
    dsimp only [s]; split_ifs <;> simp
  exact (Boolean.formulaDepth_le hcomp).trans
    ((depthWith_bind_le_zero Boolean.binaryCost hs F).trans hFd.le)

private theorem krwMux_exp_le (r : ℕ) : (r + 3) * (r + 1) + 1 ≤ 2 ^ (r + 3) := by
  induction r with
  | zero => norm_num
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    · have hstep : (k + 1 + 3) * (k + 1 + 1) + 1 ≤ 2 * ((k + 3) * (k + 1) + 1) := by nlinarith
      calc (k + 1 + 3) * (k + 1 + 1) + 1 ≤ 2 * ((k + 3) * (k + 1) + 1) := hstep
        _ ≤ 2 * 2 ^ (k + 3) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1 + 3) := by rw [show k + 1 + 3 = (k + 3) + 1 by omega, Nat.pow_succ]; ring

private theorem krwMuxDim_succ_le_two_pow (r : ℕ) :
    krwMuxDim r + 1 ≤ 2 ^ (krwMuxB r + 1) := by
  have hbt : (krwMuxB r) ^ (r + 1) = 2 ^ ((r + 3) * (r + 1)) := by
    simp only [krwMuxB, ← Nat.pow_mul]
  have hr2 : r + 2 ≤ 2 ^ ((r + 3) * (r + 1)) := by
    have h1 : r + 2 ≤ (r + 3) * (r + 1) := by nlinarith
    exact (Nat.lt_two_pow_self (n := r + 2)).le.trans (Nat.pow_le_pow_right two_pos h1)
  have hpow : 2 ^ ((r + 3) * (r + 1) + 1) ≤ 2 ^ krwMuxB r :=
    Nat.pow_le_pow_right two_pos (krwMux_exp_le r)
  have hsum : (r + 1) + (krwMuxB r) ^ (r + 1) + 1 ≤ 2 ^ krwMuxB r := by
    rw [hbt]
    have : 2 ^ ((r + 3) * (r + 1) + 1) = 2 ^ ((r + 3) * (r + 1)) + 2 ^ ((r + 3) * (r + 1)) := by
      rw [Nat.pow_succ]; ring
    omega
  have h2 : 2 ^ (krwMuxB r + 1) = 2 ^ krwMuxB r * 2 := Nat.pow_succ 2 (krwMuxB r)
  unfold krwMuxDim
  omega

private theorem clog_krwMuxDim_le (r : ℕ) : Nat.clog 2 (krwMuxDim r + 1) ≤ 9 * 2 ^ r := by
  have h1 : Nat.clog 2 (krwMuxDim r + 1) ≤ krwMuxB r + 1 :=
    (Nat.clog_mono_right 2 (krwMuxDim_succ_le_two_pow r)).trans
      ((Nat.clog_le_iff_le_pow one_lt_two).2 le_rfl)
  have hb_eq : krwMuxB r = 8 * 2 ^ r := by
    unfold krwMuxB; rw [Nat.pow_add]; ring
  have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 two_pos
  omega

private theorem log_le_clog_succ (n : ℕ) : Nat.log 2 n ≤ Nat.clog 2 (n + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn.ne'
    have hlt : 2 ^ Nat.log 2 n < n + 1 := by omega
    exact ((Nat.lt_clog_iff_pow_lt one_lt_two).2 hlt).le

/-- Under `KRWConjecture`, the uniform polynomial-time language `krwMuxLanguage` requires
super-polynomial De Morgan formula leaf size and super-logarithmic De Morgan formula depth. -/
theorem krw_conjecture_implies_mux_superpoly (hkrw : KRWConjecture) :
    ∀ D M : ℕ, ∃ r₀ : ℕ, ∀ r ≥ r₀,
      M * (krwMuxDim r + 1) ^ D < Boolean.formulaSize (krwMuxLanguage.slice (krwMuxDim r)) ∧
      D * Nat.clog 2 (krwMuxDim r + 1) + M <
        Boolean.formulaDepth (krwMuxLanguage.slice (krwMuxDim r)) := by
  rcases hkrw with ⟨c, C, hc, hstep⟩
  intro D M
  let M' := max M (2 ^ (M + D))
  let r₀ := 2 * c * (9 * D + M' + C + 4) + 2
  refine ⟨r₀, fun r hr => ?_⟩
  let b := krwMuxB r
  have hb6 : 6 ≤ b := by
    dsimp only [b, krwMuxB]
    have : 2 ^ 3 ≤ 2 ^ (r + 3) := Nat.pow_le_pow_right two_pos (by omega)
    omega
  let g := hardBoolFunc b hb6
  have hg_nc : IsNonConstant g := hardBoolFunc_isNonConstant b hb6
  let pref := List.replicate r true ++ false :: truthTableOfBoolFunc g
  have hpref_len : pref.length + b ^ (r + 1) = krwMuxDim r := by
    simp only [pref, List.length_append, List.length_replicate, List.length_cons,
      length_truthTableOfBoolFunc]
    unfold krwMuxDim
    change (r + (2 ^ b + 1)) + b ^ (r + 1) = (r + 1) + 2 ^ b + b ^ (r + 1)
    omega
  have hsub_eq : (fun x : BitString (b ^ (r + 1)) => krwMuxDecider (pref ++ List.ofFn x)) =
      iterBlockCompose g (r + 1) := by
    funext x
    have happ : pref ++ List.ofFn x =
        List.replicate r true ++ false :: (truthTableOfBoolFunc g ++ List.ofFn x) := by
      simp [pref, List.append_assoc]
    rw [happ]
    exact krwMuxDecider_spec r g x
  have hleaves_proj : Boolean.formulaSize (iterBlockCompose g (r + 1)) ≤
      Boolean.formulaSize (krwMuxLanguage.slice (krwMuxDim r)) := by
    rw [← hsub_eq, ← hpref_len]
    exact formulaSize_prefix_le (L := krwMuxLanguage) (fun _ => Iff.rfl) pref (b ^ (r + 1))
  have hiter_lb : ∀ u : ℕ,
      u * (Nat.clog 2 (Boolean.formulaSize g) / c) ≤
        Nat.clog 2 (Boolean.formulaSize (iterBlockCompose g u)) + u * C := by
    intro u
    induction u with
    | zero => simp
    | succ k ih =>
      have h1 := hstep (iterBlockCompose g k) g (isNonConstant_iterBlockCompose hg_nc k) hg_nc
      have h2 : Nat.clog 2 (Boolean.formulaSize (iterBlockCompose g (k + 1))) =
          Nat.clog 2 (Boolean.formulaSize (blockCompose (iterBlockCompose g k) g)) := rfl
      rw [h2, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]
      omega
  have ht_lb := hiter_lb (r + 1)
  have hg_clog : 2 ^ r ≤ Nat.clog 2 (Boolean.formulaSize g) := by
    have hgt := hardBoolFunc_clog_formulaSize_gt b hb6
    have hb8 : b / 8 = 2 ^ r := by
      dsimp only [b, krwMuxB]
      rw [Nat.pow_add, show (2 ^ 3 : ℕ) = 8 by norm_num, Nat.mul_div_cancel _ (by omega)]
    dsimp only [g]
    omega
  have hmul_c : (r + 1) * 2 ^ r <
      c * (Nat.clog 2 (Boolean.formulaSize (iterBlockCompose g (r + 1))) +
        (r + 1) * C + (r + 1)) := by
    have h1 : (r + 1) * (2 ^ r / c) ≤
        Nat.clog 2 (Boolean.formulaSize (iterBlockCompose g (r + 1))) + (r + 1) * C :=
      (Nat.mul_le_mul_left (r + 1) (Nat.div_le_div_right hg_clog)).trans ht_lb
    have hgt := mul_div_add_gt (a := 2 ^ r) hc (by omega : 1 ≤ r + 1)
    exact hgt.trans_le (Nat.mul_le_mul_left c (by omega))
  have hp1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 two_pos
  have hr_lt_pow : r < 2 ^ r := Nat.lt_two_pow_self
  have hdom : c * (M' + 9 * D * 2 ^ r + (r + 1) * C + (r + 1)) ≤ (r + 1) * 2 ^ r := by
    have h1 : 2 * c * (C + 1) ≤ 2 ^ r := by dsimp only [r₀] at hr; nlinarith
    have h2 : 2 * c * (M' + 9 * D) ≤ r + 1 := by dsimp only [r₀] at hr; nlinarith
    have hpA : 2 * c * ((r + 1) * C + (r + 1)) ≤ (r + 1) * 2 ^ r := by
      calc 2 * c * ((r + 1) * C + (r + 1))
          = (r + 1) * (2 * c * (C + 1)) := by ring
        _ ≤ (r + 1) * 2 ^ r := Nat.mul_le_mul_left (r + 1) h1
    have hpB : 2 * c * (M' + 9 * D * 2 ^ r) ≤ (r + 1) * 2 ^ r := by
      have hM'_pow : M' ≤ M' * 2 ^ r := Nat.le_mul_of_pos_right M' hp1
      calc 2 * c * (M' + 9 * D * 2 ^ r)
          ≤ 2 * c * (M' * 2 ^ r + 9 * D * 2 ^ r) :=
            Nat.mul_le_mul_left (2 * c) (Nat.add_le_add_right hM'_pow _)
        _ = (2 * c * (M' + 9 * D)) * 2 ^ r := by ring
        _ ≤ (r + 1) * 2 ^ r := Nat.mul_le_mul_right (2 ^ r) h2
    nlinarith
  have hpow_dim : M' * (krwMuxDim r + 1) ^ D ≤ 2 ^ (M' + D * (krwMuxB r + 1)) := by
    calc M' * (krwMuxDim r + 1) ^ D
        ≤ 2 ^ M' * (2 ^ (krwMuxB r + 1)) ^ D :=
          Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self)
            (Nat.pow_le_pow_left (krwMuxDim_succ_le_two_pow r) D)
      _ = 2 ^ M' * 2 ^ (D * (krwMuxB r + 1)) := by rw [← Nat.pow_mul, mul_comm (krwMuxB r + 1) D]
      _ = 2 ^ (M' + D * (krwMuxB r + 1)) := (Nat.pow_add ..).symm
  have hclog_poly : Nat.clog 2 (M' * (krwMuxDim r + 1) ^ D) ≤ M' + 9 * D * 2 ^ r := by
    have h1 : Nat.clog 2 (M' * (krwMuxDim r + 1) ^ D) ≤ M' + D * (krwMuxB r + 1) :=
      (Nat.clog_mono_right 2 hpow_dim).trans ((Nat.clog_le_iff_le_pow one_lt_two).2 le_rfl)
    have hb_le : krwMuxB r + 1 ≤ 9 * 2 ^ r := by
      have hb_eq : krwMuxB r = 8 * 2 ^ r := by unfold krwMuxB; rw [Nat.pow_add]; ring
      omega
    have h2 : D * (krwMuxB r + 1) ≤ 9 * D * 2 ^ r := by
      calc D * (krwMuxB r + 1) ≤ D * (9 * 2 ^ r) := Nat.mul_le_mul_left D hb_le
        _ = 9 * D * 2 ^ r := by ring
    omega
  have hclog_lt : Nat.clog 2 (M' * (krwMuxDim r + 1) ^ D) <
      Nat.clog 2 (Boolean.formulaSize (iterBlockCompose g (r + 1))) := by
    by_contra hnot
    have hle := Nat.le_of_not_lt hnot
    have h1 : c * (Nat.clog 2 (Boolean.formulaSize (iterBlockCompose g (r + 1))) +
          (r + 1) * C + (r + 1)) ≤
        c * (M' + 9 * D * 2 ^ r + (r + 1) * C + (r + 1)) :=
      Nat.mul_le_mul_left c (by omega)
    omega
  have hM'_lt_sub :
      M' * (krwMuxDim r + 1) ^ D < Boolean.formulaSize (iterBlockCompose g (r + 1)) := by
    by_contra hnot
    have hmono := Nat.clog_mono_right 2 (Nat.le_of_not_lt hnot)
    omega
  have hM'_lt : M' * (krwMuxDim r + 1) ^ D <
      Boolean.formulaSize (krwMuxLanguage.slice (krwMuxDim r)) :=
    hM'_lt_sub.trans_le hleaves_proj
  refine ⟨(Nat.mul_le_mul_right _ (le_max_left M (2 ^ (M + D)))).trans_lt hM'_lt, ?_⟩
  have hleaves_ub : 2 ^ (D * Nat.clog 2 (krwMuxDim r + 1) + M) ≤ M' * (krwMuxDim r + 1) ^ D := by
    have hclog_pow := two_pow_clog_le_two_mul (krwMuxDim r + 1) (by omega)
    calc 2 ^ (D * Nat.clog 2 (krwMuxDim r + 1) + M)
        = 2 ^ M * (2 ^ Nat.clog 2 (krwMuxDim r + 1)) ^ D := by
          rw [Nat.add_comm, Nat.pow_add, ← Nat.pow_mul, mul_comm (Nat.clog 2 _) D]
      _ ≤ 2 ^ M * (2 * (krwMuxDim r + 1)) ^ D :=
          Nat.mul_le_mul_left (2 ^ M) (Nat.pow_le_pow_left hclog_pow D)
      _ = (2 ^ M * 2 ^ D) * (krwMuxDim r + 1) ^ D := by rw [mul_pow, mul_assoc]
      _ = 2 ^ (M + D) * (krwMuxDim r + 1) ^ D := by rw [← Nat.pow_add]
      _ ≤ M' * (krwMuxDim r + 1) ^ D :=
          Nat.mul_le_mul_right _ (le_max_right M (2 ^ (M + D)))
  have hpow_lt : 2 ^ (D * Nat.clog 2 (krwMuxDim r + 1) + M) <
      2 ^ Boolean.formulaDepth (krwMuxLanguage.slice (krwMuxDim r)) :=
    hleaves_ub.trans_lt (hM'_lt.trans_le
      (Boolean.formulaSize_le_two_pow_formulaDepth (krwMuxLanguage.slice (krwMuxDim r))))
  exact (Nat.pow_lt_pow_iff_right one_lt_two).1 hpow_lt

/-- Under `KRWConjectureDepth`, the uniform polynomial-time language `krwMuxLanguage` requires
super-polynomial De Morgan formula leaf size and super-logarithmic De Morgan formula depth. -/
theorem krw_depth_conjecture_implies_mux_superpoly (hkrw : KRWConjectureDepth) :
    ∀ D M : ℕ, ∃ r₀ : ℕ, ∀ r ≥ r₀,
      M * (krwMuxDim r + 1) ^ D < Boolean.formulaSize (krwMuxLanguage.slice (krwMuxDim r)) ∧
      D * Nat.clog 2 (krwMuxDim r + 1) + M <
        Boolean.formulaDepth (krwMuxLanguage.slice (krwMuxDim r)) := by
  rcases hkrw with ⟨c, C, hc, hstep⟩
  intro D M
  let r₀ := 2 * c * (36 * D + 4 * M + C + 4) + 2
  refine ⟨r₀, fun r hr => ?_⟩
  let b := krwMuxB r
  have hb6 : 6 ≤ b := by
    dsimp only [b, krwMuxB]
    have : 2 ^ 3 ≤ 2 ^ (r + 3) := Nat.pow_le_pow_right two_pos (by omega)
    omega
  let g := hardBoolFunc b hb6
  have hg_nc : IsNonConstant g := hardBoolFunc_isNonConstant b hb6
  let pref := List.replicate r true ++ false :: truthTableOfBoolFunc g
  have hpref_len : pref.length + b ^ (r + 1) = krwMuxDim r := by
    simp only [pref, List.length_append, List.length_replicate, List.length_cons,
      length_truthTableOfBoolFunc]
    unfold krwMuxDim
    change (r + (2 ^ b + 1)) + b ^ (r + 1) = (r + 1) + 2 ^ b + b ^ (r + 1)
    omega
  have hsub_eq : (fun x : BitString (b ^ (r + 1)) => krwMuxDecider (pref ++ List.ofFn x)) =
      iterBlockCompose g (r + 1) := by
    funext x
    have happ : pref ++ List.ofFn x =
        List.replicate r true ++ false :: (truthTableOfBoolFunc g ++ List.ofFn x) := by
      simp [pref, List.append_assoc]
    rw [happ]
    exact krwMuxDecider_spec r g x
  have hdepth_proj : Boolean.formulaDepth (iterBlockCompose g (r + 1)) ≤
      Boolean.formulaDepth (krwMuxLanguage.slice (krwMuxDim r)) := by
    rw [← hsub_eq, ← hpref_len]
    exact formulaDepth_prefix_le (L := krwMuxLanguage) (fun _ => Iff.rfl) pref (b ^ (r + 1))
  have hleaves_proj : Boolean.formulaSize (iterBlockCompose g (r + 1)) ≤
      Boolean.formulaSize (krwMuxLanguage.slice (krwMuxDim r)) := by
    rw [← hsub_eq, ← hpref_len]
    exact formulaSize_prefix_le (L := krwMuxLanguage) (fun _ => Iff.rfl) pref (b ^ (r + 1))
  have hiter_lb : ∀ u : ℕ,
      u * (Boolean.formulaDepth g / c) ≤ Boolean.formulaDepth (iterBlockCompose g u) + u * C := by
    intro u
    induction u with
    | zero => simp
    | succ k ih =>
      have h1 := hstep (iterBlockCompose g k) g (isNonConstant_iterBlockCompose hg_nc k) hg_nc
      have h2 : Boolean.formulaDepth (iterBlockCompose g (k + 1)) =
          Boolean.formulaDepth (blockCompose (iterBlockCompose g k) g) := rfl
      rw [h2, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]
      omega
  have ht_lb := hiter_lb (r + 1)
  have hg_d : 4 * 2 ^ r ≤ Boolean.formulaDepth g := by
    have hgt := hardBoolFunc_formulaDepth_gt b hb6
    have hb2 : b / 2 = 4 * 2 ^ r := by
      dsimp only [b, krwMuxB]
      rw [Nat.pow_add, show (2 ^ 3 : ℕ) = 4 * 2 by norm_num, ← mul_assoc,
        Nat.mul_div_cancel _ two_pos]
      ring
    dsimp only [g]
    omega
  have hmul_c : (r + 1) * (4 * 2 ^ r) <
      c * (Boolean.formulaDepth (iterBlockCompose g (r + 1)) + (r + 1) * C + (r + 1)) := by
    have h1 : (r + 1) * ((4 * 2 ^ r) / c) ≤
        Boolean.formulaDepth (iterBlockCompose g (r + 1)) + (r + 1) * C :=
      (Nat.mul_le_mul_left (r + 1) (Nat.div_le_div_right hg_d)).trans ht_lb
    have hgt := mul_div_add_gt (a := 4 * 2 ^ r) hc (by omega : 1 ≤ r + 1)
    exact hgt.trans_le (Nat.mul_le_mul_left c (by omega))
  have hp1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 two_pos
  have hr_lt_pow : r < 2 ^ r := Nat.lt_two_pow_self
  have hdom : c * (4 * (M + 9 * D * 2 ^ r) + (r + 1) * C + (r + 1)) ≤ (r + 1) * (4 * 2 ^ r) := by
    have h1 : 2 * c * (C + 1) ≤ 4 * 2 ^ r := by dsimp only [r₀] at hr; nlinarith
    have h2 : 2 * c * (4 * M + 36 * D) ≤ 4 * (r + 1) := by dsimp only [r₀] at hr; nlinarith
    have hpA : 2 * c * ((r + 1) * C + (r + 1)) ≤ (r + 1) * (4 * 2 ^ r) := by
      calc 2 * c * ((r + 1) * C + (r + 1))
          = (r + 1) * (2 * c * (C + 1)) := by ring
        _ ≤ (r + 1) * (4 * 2 ^ r) := Nat.mul_le_mul_left (r + 1) h1
    have hpB : 2 * c * (4 * (M + 9 * D * 2 ^ r)) ≤ (r + 1) * (4 * 2 ^ r) := by
      have hM_pow : M ≤ M * 2 ^ r := Nat.le_mul_of_pos_right M hp1
      calc 2 * c * (4 * (M + 9 * D * 2 ^ r))
          ≤ 2 * c * (4 * (M * 2 ^ r + 9 * D * 2 ^ r)) :=
            Nat.mul_le_mul_left (2 * c) (Nat.mul_le_mul_left 4 (Nat.add_le_add_right hM_pow _))
        _ = (2 * c * (4 * M + 36 * D)) * 2 ^ r := by ring
        _ ≤ (4 * (r + 1)) * 2 ^ r := Nat.mul_le_mul_right (2 ^ r) h2
        _ = (r + 1) * (4 * 2 ^ r) := by ring
    nlinarith
  have hd_gt_4 : 4 * (M + 9 * D * 2 ^ r) < Boolean.formulaDepth (iterBlockCompose g (r + 1)) := by
    by_contra hnot
    have hle := Nat.le_of_not_lt hnot
    have hcmp : c * (Boolean.formulaDepth (iterBlockCompose g (r + 1)) + (r + 1) * C + (r + 1)) ≤
        c * (4 * (M + 9 * D * 2 ^ r) + (r + 1) * C + (r + 1)) :=
      Nat.mul_le_mul_left c (by omega)
    omega
  have hpow_dim : M * (krwMuxDim r + 1) ^ D ≤ 2 ^ (M + D * (krwMuxB r + 1)) := by
    calc M * (krwMuxDim r + 1) ^ D
        ≤ 2 ^ M * (2 ^ (krwMuxB r + 1)) ^ D :=
          Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self)
            (Nat.pow_le_pow_left (krwMuxDim_succ_le_two_pow r) D)
      _ = 2 ^ M * 2 ^ (D * (krwMuxB r + 1)) := by rw [← Nat.pow_mul, mul_comm (krwMuxB r + 1) D]
      _ = 2 ^ (M + D * (krwMuxB r + 1)) := (Nat.pow_add ..).symm
  have hclog_poly : Nat.clog 2 (M * (krwMuxDim r + 1) ^ D) ≤ M + 9 * D * 2 ^ r := by
    have h1 : Nat.clog 2 (M * (krwMuxDim r + 1) ^ D) ≤ M + D * (krwMuxB r + 1) :=
      (Nat.clog_mono_right 2 hpow_dim).trans ((Nat.clog_le_iff_le_pow one_lt_two).2 le_rfl)
    have hb_le : krwMuxB r + 1 ≤ 9 * 2 ^ r := by
      have hb_eq : krwMuxB r = 8 * 2 ^ r := by unfold krwMuxB; rw [Nat.pow_add]; ring
      omega
    have h2 : D * (krwMuxB r + 1) ≤ 9 * D * 2 ^ r := by
      calc D * (krwMuxB r + 1) ≤ D * (9 * 2 ^ r) := Nat.mul_le_mul_left D hb_le
        _ = 9 * D * 2 ^ r := by ring
    omega
  have hspira := Boolean.formulaDepth_le_four_mul_clog_formulaSize (iterBlockCompose g (r + 1))
  have hclog_lt : Nat.clog 2 (M * (krwMuxDim r + 1) ^ D) <
      Nat.clog 2 (Boolean.formulaSize (iterBlockCompose g (r + 1))) := by omega
  have hleaves_gt : M * (krwMuxDim r + 1) ^ D <
      Boolean.formulaSize (iterBlockCompose g (r + 1)) := by
    by_contra hnot
    have hmono := Nat.clog_mono_right 2 (Nat.le_of_not_lt hnot)
    omega
  have hclog_dim := clog_krwMuxDim_le r
  refine ⟨hleaves_gt.trans_le hleaves_proj, ?_⟩
  have h1 : D * Nat.clog 2 (krwMuxDim r + 1) + M ≤ M + 9 * D * 2 ^ r := by nlinarith
  have h2 : M + 9 * D * 2 ^ r < Boolean.formulaDepth (iterBlockCompose g (r + 1)) := by omega
  exact h1.trans_lt (h2.trans_le hdepth_proj)

private theorem not_mem_NC_one_of_mux_superpoly
    (hsep : ∀ D M : ℕ, ∃ r₀ : ℕ, ∀ r ≥ r₀,
      M * (krwMuxDim r + 1) ^ D < Boolean.formulaSize (krwMuxLanguage.slice (krwMuxDim r)) ∧
      D * Nat.clog 2 (krwMuxDim r + 1) + M <
        Boolean.formulaDepth (krwMuxLanguage.slice (krwMuxDim r))) :
    krwMuxLanguage ∉ Boolean.NC 1 := by
  intro hNC1
  obtain ⟨c₀, hc₀⟩ := Boolean.mem_NC_one_iff_formulaDepth_le.1 hNC1
  obtain ⟨r₀, hr₀⟩ := hsep c₀ c₀
  have hgt := (hr₀ r₀ le_rfl).2
  have hle := hc₀ (krwMuxDim r₀)
  have hlog := log_le_clog_succ (krwMuxDim r₀)
  have hbound : c₀ * (Nat.log 2 (krwMuxDim r₀) + 1) ≤ c₀ * Nat.clog 2 (krwMuxDim r₀ + 1) + c₀ := by
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left c₀ hlog) c₀
  omega

/-- **Conditional separation `KRWConjecture → P ⊈ NC¹` (explicit witness)**: under `KRWConjecture`,
`krwMuxLanguage ∈ P \ NC¹`, hence `¬ (P ⊆ NC¹)`. -/
theorem krw_conjecture_separates_P_from_NC_one (hkrw : KRWConjecture) :
    ¬ (Cslib.Complexity.P encBits ⊆ Boolean.NC 1) ∧
      ∃ L : Language Bool, L ∈ Cslib.Complexity.P encBits ∧ L ∉ Boolean.NC 1 := by
  have hnot := not_mem_NC_one_of_mux_superpoly (krw_conjecture_implies_mux_superpoly hkrw)
  exact ⟨fun hsub => hnot (hsub krwMuxLanguage_mem_P), krwMuxLanguage, krwMuxLanguage_mem_P, hnot⟩

/-- **Conditional separation `KRWConjecture → P ⊈ NC¹`**. -/
theorem krw_conjecture_implies_P_not_subset_NC_one (hkrw : KRWConjecture) :
    ¬ (Cslib.Complexity.P encBits ⊆ Boolean.NC 1) :=
  (krw_conjecture_separates_P_from_NC_one hkrw).1

/-- **Conditional separation `KRWConjectureDepth → P ⊈ NC¹`**. -/
theorem krw_depth_conjecture_implies_P_not_subset_NC_one (hkrw : KRWConjectureDepth) :
    ¬ (Cslib.Complexity.P encBits ⊆ Boolean.NC 1) := by
  have hnot := not_mem_NC_one_of_mux_superpoly (krw_depth_conjecture_implies_mux_superpoly hkrw)
  exact fun hsub => hnot (hsub krwMuxLanguage_mem_P)

/-- **Conditional separation `KRWConjectureKW → P ⊈ NC¹`**. -/
theorem krw_kw_conjecture_implies_P_not_subset_NC_one (hkrw : KRWConjectureKW) :
    ¬ (Cslib.Complexity.P encBits ⊆ Boolean.NC 1) :=
  krw_depth_conjecture_implies_P_not_subset_NC_one (krwConjectureDepth_iff_krwConjectureKW.2 hkrw)

/-! ### Concrete Non-Vacuity Witnesses and Special-Case Examples -/

/-- Concrete KW depth witness: `kwComplexity (parity 4) = 4`. -/
theorem example_kwComplexity_parity_four : kwComplexity (parity 4) = 4 := by
  rw [kwComplexity_eq_formulaDepth, show (4 : ℕ) = 2 ^ 2 by norm_num,
    Boolean.formulaDepth_parity_two_pow]
  norm_num

/-- Concrete exact depth additivity witness:
`formulaDepth (parity 4 ⋄ parity 4) = formulaDepth (parity 4) + formulaDepth (parity 4) = 8`. -/
theorem example_blockCompose_parity_four_depth :
    Boolean.formulaDepth (blockCompose (parity 4) (parity 4)) = 8 ∧
    Boolean.formulaDepth (blockCompose (parity 4) (parity 4)) =
      Boolean.formulaDepth (parity 4) + Boolean.formulaDepth (parity 4) := by
  have hadd := formulaDepth_blockCompose_parity_two_pow 2 2
  have h4 : Boolean.formulaDepth (parity (2 ^ 2)) = 4 := by
    rw [Boolean.formulaDepth_parity_two_pow]
  have h22 : (2 ^ 2 : ℕ) = 4 := by norm_num
  rw [h22] at hadd h4
  exact ⟨by omega, hadd⟩

/-- Concrete exact leaf-size multiplicativity witness:
`formulaSize (parity 4 ⋄ parity 4) = 256`. -/
theorem example_blockCompose_parity_four_size :
    Boolean.formulaSize (blockCompose (parity 4) (parity 4)) = 256 := by
  have hmul := formulaSize_blockCompose_parity_two_pow 2 2
  have h4 : Boolean.formulaSize (parity (2 ^ 2)) = 16 := by
    obtain ⟨⟨F, hF, hFL⟩, _⟩ := Boolean.isLeast_leafSize_parity_two_pow 2
    exact le_antisymm ((Boolean.formulaSize_le hF).trans (by omega))
      (Boolean.le_formulaSize_iff.2 fun _ hG => by
        have := Boolean.sq_le_leafSize_of_computes_parity hG; omega)
  have hres : Boolean.formulaSize (blockCompose (parity (2 ^ 2)) (parity (2 ^ 2))) = 256 := by
    rw [hmul, h4]
  exact hres

/-- Concrete threshold/majority-with-parity lower bound witness:
`16 ≤ formulaSize (majority 3 ⋄ parity 2)`. -/
theorem example_blockCompose_majority_three_parity_two :
    16 ≤ Boolean.formulaSize (blockCompose (majority 3) (parity 2)) := by
  simpa using formulaSize_blockCompose_majority_parity_ge (m := 3) (k := 2) (by omega)

/-- Concrete universal-composition lower bound witness: `6 ≤ ecomplexity (U_4 ⋄ U_4)`. -/
theorem example_univComp_four_four :
    (6 : ℕ∞) ≤ Protocol.ecomplexity (UnivComp 4 4) Set.univ Set.univ := by
  simpa using ecomplexity_univComp_lb (m := 4) (k := 4) (by omega) (by omega)

/-- Concrete non-vacuity witness for `krwMuxLanguage`: `krwMuxLanguage` accepts a rank-`0` word
encoding the constant-`true` function and rejects the empty word. -/
theorem example_krwMuxLanguage_nonvacuous :
    (false :: (truthTableOfBoolFunc (fun _ : BitString 8 => true) ++
      List.ofFn (fun _ : Fin 8 => false))) ∈ krwMuxLanguage ∧
    ([] : List Bool) ∉ krwMuxLanguage := by
  constructor
  · change krwMuxDecider _ = true
    have h := krwMuxDecider_spec 0 (fun _ : BitString (krwMuxB 0) => true)
      (fun _ : Fin ((krwMuxB 0) ^ (0 + 1)) => false)
    simpa [krwMuxB, iterBlockCompose, blockCompose] using h
  · intro h
    change krwMuxDecider [] = true at h
    simp [krwMuxDecider, parseMuxHeader] at h

end Cslib.Communication.KRW
