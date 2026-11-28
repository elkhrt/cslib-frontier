/-
Copyright (c) 2026 cslib-frontier contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: cslib-frontier contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification
public import CslibFrontier.Computability.Circuit.Boolean.Substitution
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.SeedEnumeration
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Circuit
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Derandomization
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Design
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Sampling
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Probability.ApproximateCounting.Relative
public import CslibFrontier.Probability.PairwiseIndependentHash.Covering
public import Cslib.Computability.Circuit.Boolean.Counting
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.Sampling
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dual Weak Pigeonhole Principle, Approximate Counting, and Bounded-Arithmetic Derandomization

This module develops three interacting pillars of bounded-arithmetic approximate counting and
derandomization over finite domains and De Morgan Boolean circuits:

1. **Dual Weak Pigeonhole Principle (`dWPHP`) and stretch amplification.**
   For any map `f : α → β` between finite types, `missedRange f` is the set of elements outside
   the image of `f`. Quantitative `dWPHP` lower-bounds `#(missedRange f)` and its density
   `1 - |α| / |β|`, specializing to bit-string maps and multi-output De Morgan circuits
   (`dwphp_bitString_half_le_dens_missedRange`, `dwphp_bitString_slack_dens_missedRange`,
   `dwphp_circuit_not_surjective`). Binary-tree iteration `treeStretch` amplifies any doubling map
   `BitString n → BitString (2 * n)` into a map `BitString n → BitString (2 ^ d * n)` while
   preserving surjectivity (`surjective_treeStretch`), extracting a non-output witness for the base
   map from any non-output of the stretched map (`exists_notMem_range_of_treeStretch`), and scaling
   De Morgan circuit complexity by at most `2 ^ d - 1` (`complexity_treeStretch_le`). Combined with
   circuit counting, `dWPHP` yields explicit finite lower bounds on the density of Boolean
   functions exceeding a given gate budget (`dwphp_dens_hard_booleanFunction_ge`).

2. **Surjective comparison witnesses and approximate probability calculus (`APX_1` / `APC_1`).**
   Scaled partial surjection witnesses `SurjScaleWitness S T p q` witness the inequality
   `q * #S ≤ p * #T` via a partial map `Fin p × β → Option (Fin q × α)` covering `Fin q × S` from
   `Fin p × T`. Soundness (`SurjScaleWitness.card_mul_le`) follows from `dWPHP`, completeness holds
   on all finite sets (`SurjScaleWitness.nonempty_iff`), and witnesses compose constructively under
   scaling, transitivity, Cartesian products, finite unions, disjoint unions, fiberwise averaging,
   and hash-family coverings (`SurjScaleWitness.ofCovers`). Specializing to a finite sample space
   yields `ProbUpperWitness`, `ProbLowerWitness`, and two-sided approximate density certificates
   `ApproxDensCert S p q e` certifying `|dens S - p / q| ≤ e / q`, together with complementation,
   reverse averaging, pairwise comparison, and majority-threshold separation. For every De Morgan
   Boolean circuit `C`, affine-hash relative approximate counting produces `ApproxDensCert`
   certificates with error `1 / k` with probability at least `1 - 2 ^ (-t)`
   (`one_sub_inv_two_pow_le_dens_affineHash_approxDensCert_circuit`).

3. **Nisan–Wigderson PRG soundness inequalities witnessing `BPP` derandomization.**
   For an average-case hard Boolean function `f`, the Nisan–Wigderson generator fools every small
   De Morgan circuit `C` (`nw_circuit_prg_soundness_lt`), and conversely any two-sided discrepancy
   yields a certified `ProbLowerWitness` of good reconstruction trials whose guesses are small
   circuits (`nw_two_sided_discrepancy_goodTrials`). Pairing NW soundness with `ApproxDensCert`
   yields certified PRG soundness inequalities between approximate density estimates
   (`apx1_nw_prg_cert_soundness`, `apx1_nw_seed_cert_bounds_uniform_dens`), gap and `BPP` circuit
   derandomization via seed majority (`nw_circuit_derandomizes_bpp`), approximate-certificate `BPP`
   derandomization (`apx1_cert_nw_derandomizes_bpp`), and a bridge to `BoundedErrorAt` and
   `seedDecider` (`apx1_nw_boundedErrorAt_soundness`). Concrete non-vacuity theorems instantiate
   `dWPHP`, `treeStretch`, `ApproxDensCert` for an explicit De Morgan circuit, average-case
   hardness of `parity` against small De Morgan circuits (`isAverageCaseHard_parity`), and the full
   NW soundness and `APX_1` derandomization inequalities on a nontrivial two-sided-error verifier.

## Main definitions

* `Cslib.Logic.BoundedArithmetic.missedRange`: elements outside the range of a finite map.
* `Cslib.Logic.BoundedArithmetic.treeStretch`: binary-tree stretch amplification of a doubling map.
* `Cslib.Logic.BoundedArithmetic.SurjScaleWitness`: scaled partial surjection witness for
  `q * #S ≤ p * #T`.
* `Cslib.Logic.BoundedArithmetic.ProbUpperWitness`,
  `Cslib.Logic.BoundedArithmetic.ProbLowerWitness`,
  `Cslib.Logic.BoundedArithmetic.ApproxDensCert`: upper, lower, and two-sided approximate density
  certificates over finite sample spaces.
* `Cslib.Logic.BoundedArithmetic.circuitAcceptSet`, `Cslib.Logic.BoundedArithmetic.circuitDens`:
  accepting input set and density of a one-output De Morgan circuit.
* `Cslib.Logic.BoundedArithmetic.nwSeedAcceptSet`,
  `Cslib.Logic.BoundedArithmetic.nwSeedMajority`: PRG seed acceptance set and majority decider.

## Main results

* `Cslib.Logic.BoundedArithmetic.sub_div_le_dens_missedRange`,
  `Cslib.Logic.BoundedArithmetic.dwphp_bitString_half_le_dens_missedRange`,
  `Cslib.Logic.BoundedArithmetic.dwphp_circuit_not_surjective`: quantitative and circuit `dWPHP`.
* `Cslib.Logic.BoundedArithmetic.surjective_treeStretch`,
  `Cslib.Logic.BoundedArithmetic.exists_notMem_range_of_treeStretch`,
  `Cslib.Logic.BoundedArithmetic.complexity_treeStretch_le`: stretch reduction for `dWPHP` with
  circuit-size control.
* `Cslib.Logic.BoundedArithmetic.dwphp_dens_hard_booleanFunction_ge`,
  `Cslib.Logic.BoundedArithmetic.isAverageCaseHard_parity`: `dWPHP` circuit hardness density and
  average-case hardness of parity against circuits reading fewer than all inputs.
* `Cslib.Logic.BoundedArithmetic.SurjScaleWitness.nonempty_iff`,
  `Cslib.Logic.BoundedArithmetic.ApproxDensCert.abs_dens_sub_le`,
  `Cslib.Logic.BoundedArithmetic.ApproxDensCert.disjointUnion`,
  `Cslib.Logic.BoundedArithmetic.ApproxDensCert.exists_compl`: soundness, completeness, and
  closure laws of the approximate density calculus.
* `Cslib.Logic.BoundedArithmetic.one_sub_inv_two_pow_le_dens_affineHash_approxDensCert_circuit`,
  `Cslib.Logic.BoundedArithmetic.exists_affineHash_approxDensCert_circuit`: affine-hash
  approximate density certification for De Morgan Boolean circuits.
* `Cslib.Logic.BoundedArithmetic.nw_circuit_prg_soundness_lt`,
  `Cslib.Logic.BoundedArithmetic.nw_two_sided_discrepancy_goodTrials`,
  `Cslib.Logic.BoundedArithmetic.apx1_nw_prg_cert_soundness`,
  `Cslib.Logic.BoundedArithmetic.nw_circuit_derandomizes_bpp`,
  `Cslib.Logic.BoundedArithmetic.apx1_cert_nw_derandomizes_bpp`,
  `Cslib.Logic.BoundedArithmetic.apx1_nw_boundedErrorAt_soundness`: Nisan–Wigderson PRG soundness
  inequalities and bounded-arithmetic `BPP` derandomization.
-/

public section

namespace Cslib.Logic.BoundedArithmetic

open Finset Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto.PRG
open Cslib.Crypto.PRG.NisanWigderson Cslib.Probability Cslib.Probability.ApproximateCounting
open Cslib.Complexity
open scoped BigOperators

/-! ### : Dual Weak Pigeonhole Principle (`dWPHP`) and stretch amplification -/

section DWPHP

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

/-- The finite set of codomain elements missed by `f : α → β`. -/
@[expose] def missedRange (f : α → β) : Finset β :=
  univ \ univ.image f

/-- An element lies in `missedRange f` if and only if it has no preimage under `f`. -/
@[simp] theorem mem_missedRange {f : α → β} {y : β} :
    y ∈ missedRange f ↔ ∀ x : α, f x ≠ y := by
  simp [missedRange]

/-- Counting form of the dual weak pigeonhole principle: the codomain size is at most the domain
size plus the number of missed outputs. -/
theorem card_le_add_card_missedRange (f : α → β) :
    Fintype.card β ≤ Fintype.card α + #(missedRange f) := by
  have hsub : univ.image f ⊆ (univ : Finset β) := subset_univ _
  have hcard : #(missedRange f) + #(univ.image f) = Fintype.card β := by
    rw [missedRange, card_sdiff_add_card_eq_card hsub, card_univ]
  have him : #(univ.image f) ≤ Fintype.card α :=
    card_image_le.trans_eq card_univ
  omega

/-- Quantitative `dWPHP` in density form: at least a `1 - |α| / |β|` fraction of the codomain lies
outside the range of `f`. -/
theorem sub_div_le_dens_missedRange [Nonempty β] (f : α → β) :
    1 - (Fintype.card α : ℝ) / Fintype.card β ≤ (dens (missedRange f) : ℝ) := by
  have hpos : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos (α := β)
  have hcard : (Fintype.card β : ℝ) ≤ Fintype.card α + #(missedRange f) := by
    exact_mod_cast card_le_add_card_missedRange f
  rw [nnratCast_dens, sub_le_iff_le_add, ← add_div, le_div_iff₀ hpos, one_mul]
  linarith

omit [DecidableEq β] in
/-- Finite dual weak pigeonhole principle: if `|α| < |β|`, then `f : α → β` omits at least one
point of `β`. -/
theorem dwphp_exists_notMem_range (f : α → β) (h : Fintype.card α < Fintype.card β) :
    ∃ y : β, ∀ x : α, f x ≠ y := by
  classical
  have hpos : 0 < #(missedRange f) := by
    have := card_le_add_card_missedRange f
    omega
  obtain ⟨y, hy⟩ := card_pos.mp hpos
  exact ⟨y, mem_missedRange.mp hy⟩

omit [DecidableEq β] in
/-- No function from a strictly smaller finite type to a larger one is surjective. -/
theorem dwphp_not_surjective (f : α → β) (h : Fintype.card α < Fintype.card β) :
    ¬ Function.Surjective f := by
  intro hsurj
  obtain ⟨y, hy⟩ := dwphp_exists_notMem_range f h
  obtain ⟨x, hx⟩ := hsurj y
  exact hy x hx

/-- Quantitative `dWPHP` for bit-string maps `BitString k → BitString m`. -/
theorem dwphp_bitString_dens_missedRange {k m : ℕ} (f : BitString k → BitString m) :
    1 - (2 : ℝ) ^ k / 2 ^ m ≤ (dens (missedRange f) : ℝ) := by
  simpa [BitString.card] using sub_div_le_dens_missedRange f

/-- Any strictly stretching bit-string map (`k < m`) misses at least half of its codomain. -/
theorem dwphp_bitString_half_le_dens_missedRange {k m : ℕ} (hkm : k < m)
    (f : BitString k → BitString m) :
    1 / 2 ≤ (dens (missedRange f) : ℝ) := by
  have h := dwphp_bitString_dens_missedRange f
  have hpow : (2 : ℝ) ^ k * 2 ≤ (2 : ℝ) ^ m := by
    have hnat : 2 ^ k * 2 ≤ 2 ^ m := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right two_pos hkm
    exact_mod_cast hnat
  have hdiv : (2 : ℝ) ^ k / 2 ^ m ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

/-- Any bit-string map with stretch slack `k + t ≤ m` misses at least a `1 - 2 ^ (-t)` fraction of
its codomain. -/
theorem dwphp_bitString_slack_dens_missedRange {k m t : ℕ} (hkt : k + t ≤ m)
    (f : BitString k → BitString m) :
    1 - ((2 : ℝ) ^ t)⁻¹ ≤ (dens (missedRange f) : ℝ) := by
  have h := dwphp_bitString_dens_missedRange f
  have hpow : (2 : ℝ) ^ k * 2 ^ t ≤ (2 : ℝ) ^ m := by
    have hnat : 2 ^ k * 2 ^ t ≤ 2 ^ m := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right two_pos hkt
    exact_mod_cast hnat
  have hdiv : (2 : ℝ) ^ k / 2 ^ m ≤ ((2 : ℝ) ^ t)⁻¹ := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  linarith

/-- Dual weak pigeonhole principle for multi-output De Morgan Boolean circuits: a circuit with
more outputs than inputs misses at least half of all output strings, hence is not surjective. -/
theorem dwphp_circuit_not_surjective {k m : ℕ} (hkm : k < m)
    (C : Circuit Boolean.signature k m) :
    1 / 2 ≤ (dens (missedRange (C.eval Boolean.interpretation)) : ℝ) ∧
      ∃ y : BitString m, ∀ x : BitString k, C.eval Boolean.interpretation x ≠ y := by
  refine ⟨dwphp_bitString_half_le_dens_missedRange hkm _, ?_⟩
  exact dwphp_exists_notMem_range _ (by
    simpa [BitString.card] using Nat.pow_lt_pow_right one_lt_two hkm)

omit [Fintype β] in
/-- Multi-map (covering) form of `dWPHP`: a family of `p` maps `α → β` covers at most `p * |α|`
elements of any finite target set `T`. -/
theorem dwphp_covering_card_missed {p : ℕ} (f : Fin p → α → β) (T : Finset β) :
    #T ≤ p * Fintype.card α + #{y ∈ T | ∀ i x, f i x ≠ y} := by
  classical
  have hsplit : #{y ∈ T | ∃ i x, f i x = y} + #{y ∈ T | ¬ ∃ i x, f i x = y} = #T :=
    card_filter_add_card_filter_not (s := T) (fun y => ∃ i x, f i x = y)
  have hcov : #{y ∈ T | ∃ i x, f i x = y} ≤ p * Fintype.card α := by
    calc #{y ∈ T | ∃ i x, f i x = y}
        ≤ #(univ.biUnion fun i : Fin p => (univ : Finset α).image (f i)) := by
          refine card_le_card fun y hy => ?_
          obtain ⟨_, i, x, rfl⟩ := mem_filter.mp hy
          exact mem_biUnion.mpr ⟨i, mem_univ i, mem_image_of_mem _ (mem_univ x)⟩
      _ ≤ ∑ i : Fin p, #((univ : Finset α).image (f i)) := card_biUnion_le
      _ ≤ ∑ _i : Fin p, Fintype.card α := sum_le_sum fun _ _ => card_image_le.trans_eq card_univ
      _ = p * Fintype.card α := by simp
  have hnot : #{y ∈ T | ¬ ∃ i x, f i x = y} = #{y ∈ T | ∀ i x, f i x ≠ y} := by
    refine congrArg card (filter_congr fun _ _ => ?_)
    push Not
    rfl
  omega

omit [Fintype β] [DecidableEq β] in
/-- If `p * |α| < #T`, some element of `T` is missed by every map in the family `f : Fin p → α → β`.
-/
theorem dwphp_covering_exists {p : ℕ} (f : Fin p → α → β) (T : Finset β)
    (h : p * Fintype.card α < #T) :
    ∃ y ∈ T, ∀ i x, f i x ≠ y := by
  classical
  have hpos : 0 < #{y ∈ T | ∀ i x, f i x ≠ y} := by
    have := dwphp_covering_card_missed f T
    omega
  obtain ⟨y, hy⟩ := card_pos.mp hpos
  exact ⟨y, (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩

end DWPHP

/-! ### Binary-tree stretch amplification for `dWPHP` -/

section TreeStretch

/-- The first `n` bits of a `2 * n`-bit string. -/
@[expose] def leftHalf {n : ℕ} (w : BitString (2 * n)) : BitString n :=
  fun i => w ⟨i.1, by omega⟩

/-- The second `n` bits of a `2 * n`-bit string. -/
@[expose] def rightHalf {n : ℕ} (w : BitString (2 * n)) : BitString n :=
  fun i => w ⟨n + i.1, by omega⟩

/-- Concatenate two `n`-bit strings into a `2 * n`-bit string. -/
@[expose] def joinHalves {n : ℕ} (u v : BitString n) : BitString (2 * n) :=
  fun i => (Fin.append u v) (Fin.cast (two_mul n) i)

@[simp] theorem leftHalf_joinHalves {n : ℕ} (u v : BitString n) :
    leftHalf (joinHalves u v) = u := by
  funext i
  have h : Fin.cast (two_mul n) ⟨i.1, by omega⟩ = Fin.castAdd n i := Fin.ext rfl
  rw [leftHalf, joinHalves, h, Fin.append_left]

@[simp] theorem rightHalf_joinHalves {n : ℕ} (u v : BitString n) :
    rightHalf (joinHalves u v) = v := by
  funext i
  have h : Fin.cast (two_mul n) ⟨n + i.1, by omega⟩ = Fin.natAdd n i := Fin.ext rfl
  rw [rightHalf, joinHalves, h, Fin.append_right]

/-- Binary-tree stretch amplification: iterating a doubling map
`g : BitString n → BitString (2 * n)` to depth `d` yields a map
`BitString n → BitString (2 ^ d * n)` by recursively applying `g` to the left and right halves of
its output. -/
@[expose] def treeStretch {n : ℕ} (g : BitString n → BitString (2 * n)) :
    (d : ℕ) → BitString n → BitString (2 ^ d * n)
  | 0, x => fun i => x (Fin.cast (one_mul n) i)
  | d + 1, x =>
    let y₁ := treeStretch g d (leftHalf (g x))
    let y₂ := treeStretch g d (rightHalf (g x))
    fun i => (Fin.append y₁ y₂) (Fin.cast (by ring) i)

/-- Surjectivity of a doubling map propagates through binary-tree stretch amplification to every
depth `d`. -/
theorem surjective_treeStretch {n : ℕ} (g : BitString n → BitString (2 * n))
    (hg : Function.Surjective g) (d : ℕ) :
    Function.Surjective (treeStretch g d) := by
  induction d with
  | zero =>
    intro y
    refine ⟨fun i => y (Fin.cast (one_mul n).symm i), ?_⟩
    funext i
    simp [treeStretch]
  | succ d ih =>
    intro y
    have hpow : 2 ^ (d + 1) * n = 2 ^ d * n + 2 ^ d * n := by ring
    let y₁ : BitString (2 ^ d * n) := fun i => y (Fin.cast hpow.symm (Fin.castAdd _ i))
    let y₂ : BitString (2 ^ d * n) := fun i => y (Fin.cast hpow.symm (Fin.natAdd _ i))
    obtain ⟨u, hu⟩ := ih y₁
    obtain ⟨v, hv⟩ := ih y₂
    obtain ⟨x, hx⟩ := hg (joinHalves u v)
    refine ⟨x, ?_⟩
    funext i
    simp only [treeStretch, hx, leftHalf_joinHalves, rightHalf_joinHalves, hu, hv]
    have h := Fin.addCases (m := 2 ^ d * n) (n := 2 ^ d * n)
      (motive := fun k => Fin.append y₁ y₂ k = y (Fin.cast hpow.symm k))
      (fun j => by rw [Fin.append_left]) (fun j => by rw [Fin.append_right]) (Fin.cast hpow i)
    simpa [Fin.cast_cast] using h

/-- Constructive `dWPHP` stretch reduction: any string outside the range of `treeStretch g d`
produces a string outside the range of the base doubling map `g`. -/
theorem exists_notMem_range_of_treeStretch {n d : ℕ} (g : BitString n → BitString (2 * n))
    {y : BitString (2 ^ d * n)} (hy : ∀ x, treeStretch g d x ≠ y) :
    ∃ w : BitString (2 * n), ∀ x, g x ≠ w := by
  by_contra h
  push Not at h
  obtain ⟨x, hx⟩ := surjective_treeStretch g (fun w => h w) d y
  exact hy x hx

/-- Quantitative `dWPHP` for `treeStretch g d`: the depth-`d` binary-tree stretch misses at least a
`1 - 2 ^ n / 2 ^ (2 ^ d * n)` fraction of `BitString (2 ^ d * n)`. -/
theorem dwphp_treeStretch_dens {n d : ℕ} (g : BitString n → BitString (2 * n)) :
    1 - (2 : ℝ) ^ n / 2 ^ (2 ^ d * n) ≤ (dens (missedRange (treeStretch g d)) : ℝ) :=
  dwphp_bitString_dens_missedRange (treeStretch g d)

/-- Circuit complexity of binary-tree stretch amplification: if `g` has De Morgan circuit complexity
`s`, then `treeStretch g d` has complexity at most `(2 ^ d - 1) * s`. -/
theorem complexity_treeStretch_le {n : ℕ} (g : BitString n → BitString (2 * n)) (d : ℕ) :
    complexity Boolean.interpretation (treeStretch g d) ≤
      (2 ^ d - 1) * complexity Boolean.interpretation g := by
  induction d with
  | zero =>
    have h0 : treeStretch g 0 = fun x => x ∘ Fin.cast (one_mul n) := rfl
    rw [h0, complexity_wiring]
    exact Nat.zero_le _
  | succ d ih =>
    have hpow : 2 ^ (d + 1) * n = 2 ^ d * n + 2 ^ d * n := by ring
    let selL : Fin n → Fin (2 * n) := fun i => ⟨i.1, by omega⟩
    let selR : Fin n → Fin (2 * n) := fun i => ⟨n + i.1, by omega⟩
    let fL : BitString (2 * n) → BitString (2 ^ d * n) :=
      treeStretch g d ∘ fun w => w ∘ selL
    let fR : BitString (2 * n) → BitString (2 ^ d * n) :=
      treeStretch g d ∘ fun w => w ∘ selR
    let step : BitString (2 * n) → BitString (2 ^ d * n + 2 ^ d * n) :=
      fun w => Fin.append (fL w) (fR w)
    have hdecomp : treeStretch g (d + 1) = (fun z => z ∘ Fin.cast hpow) ∘ (step ∘ g) := by
      funext x i
      rfl
    have hfL : complexity Boolean.interpretation fL ≤
        complexity Boolean.interpretation (treeStretch g d) := by
      have h := complexity_comp_le (I := Boolean.interpretation)
        (fun w : BitString (2 * n) => w ∘ selL) (treeStretch g d)
      rw [complexity_wiring, zero_add] at h
      exact h
    have hfR : complexity Boolean.interpretation fR ≤
        complexity Boolean.interpretation (treeStretch g d) := by
      have h := complexity_comp_le (I := Boolean.interpretation)
        (fun w : BitString (2 * n) => w ∘ selR) (treeStretch g d)
      rw [complexity_wiring, zero_add] at h
      exact h
    have hstep : complexity Boolean.interpretation step ≤
        2 * complexity Boolean.interpretation (treeStretch g d) := by
      calc complexity Boolean.interpretation step
          ≤ complexity Boolean.interpretation fL + complexity Boolean.interpretation fR :=
            complexity_append_le fL fR
        _ ≤ complexity Boolean.interpretation (treeStretch g d) +
              complexity Boolean.interpretation (treeStretch g d) := Nat.add_le_add hfL hfR
        _ = 2 * complexity Boolean.interpretation (treeStretch g d) := (two_mul _).symm
    have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    calc complexity Boolean.interpretation (treeStretch g (d + 1))
        ≤ complexity Boolean.interpretation (step ∘ g) +
            complexity Boolean.interpretation (fun z : BitString (2 ^ d * n + 2 ^ d * n) =>
              z ∘ Fin.cast hpow) := by
          rw [hdecomp]
          exact complexity_comp_le (step ∘ g) _
      _ = complexity Boolean.interpretation (step ∘ g) := by rw [complexity_wiring, add_zero]
      _ ≤ complexity Boolean.interpretation g + complexity Boolean.interpretation step :=
          complexity_comp_le g step
      _ ≤ complexity Boolean.interpretation g +
            2 * ((2 ^ d - 1) * complexity Boolean.interpretation g) := by
          exact Nat.add_le_add_left (hstep.trans (Nat.mul_le_mul_left 2 ih)) _
      _ = (2 ^ (d + 1) - 1) * complexity Boolean.interpretation g := by
          have hcoeff : 1 + 2 * (2 ^ d - 1) = 2 ^ (d + 1) - 1 := by
            rw [pow_succ']
            omega
          calc complexity Boolean.interpretation g +
                2 * ((2 ^ d - 1) * complexity Boolean.interpretation g)
              = (1 + 2 * (2 ^ d - 1)) * complexity Boolean.interpretation g := by ring
            _ = (2 ^ (d + 1) - 1) * complexity Boolean.interpretation g := by rw [hcoeff]

end TreeStretch

/-! ### Circuit hardness from `dWPHP` and average-case hardness of parity -/

section HardFunctions

/-- The finite set of `n`-bit Boolean functions whose De Morgan circuit complexity strictly exceeds
`s`. -/
@[expose] noncomputable def hardFunctions (n s : ℕ) : Finset (BooleanFunction n) := by
  classical
  exact univ.filter fun f => s < complexity Boolean.interpretation (single f)

/-- Quantitative `dWPHP` circuit lower bound: the density of `n`-bit Boolean functions requiring
more than `s` De Morgan gates is at least
`1 - (s + 1) * (5 * (n + s + 1) ^ 2) ^ s * (n + s) / (2 ^ (2 ^ n) * s!)`. -/
theorem dwphp_dens_hard_booleanFunction_ge (n s : ℕ) :
    1 - (((s + 1) * (5 * (n + s + 1) ^ 2) ^ s * (n + s) : ℕ) : ℝ) /
        ((2 ^ 2 ^ n : ℕ) * (s.factorial : ℝ)) ≤
      (dens (hardFunctions n s) : ℝ) := by
  classical
  have hcomp_eq : (univ \ hardFunctions n s : Finset (BooleanFunction n)) =
      (computableFunctions n s).toFinset := by
    ext f
    simp only [mem_sdiff, mem_univ, true_and, hardFunctions, mem_filter, not_lt,
      Set.mem_toFinset, Boolean.mem_computableFunctions, complexity_le_iff]
  have hcard_all : Fintype.card (BooleanFunction n) = 2 ^ 2 ^ n := by
    simp [BooleanFunction]
  have hsplit : #(univ \ hardFunctions n s) + #(hardFunctions n s) = 2 ^ 2 ^ n := by
    rw [card_sdiff_add_card_eq_card (subset_univ _), card_univ, hcard_all]
  have hncard : #(univ \ hardFunctions n s) = (computableFunctions n s).ncard := by
    rw [hcomp_eq, Set.ncard_eq_toFinset_card']
  have hbound : #(univ \ hardFunctions n s) * s.factorial ≤
      (s + 1) * (5 * (n + s + 1) ^ 2) ^ s * (n + s) := by
    rw [hncard]
    exact card_computableFunctions_mul_factorial_le n s
  have hfac : (0 : ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
  have hden : (0 : ℝ) < (2 ^ 2 ^ n : ℕ) := by positivity
  have hboundR : (#(univ \ hardFunctions n s) : ℝ) * s.factorial ≤
      (((s + 1) * (5 * (n + s + 1) ^ 2) ^ s * (n + s) : ℕ) : ℝ) := by
    exact_mod_cast hbound
  have hsplitR : (#(univ \ hardFunctions n s) : ℝ) + #(hardFunctions n s) = (2 ^ 2 ^ n : ℕ) := by
    exact_mod_cast hsplit
  rw [nnratCast_dens, hcard_all, sub_le_iff_le_add]
  have h1 : (((s + 1) * (5 * (n + s + 1) ^ 2) ^ s * (n + s) : ℕ) : ℝ) /
        ((2 ^ 2 ^ n : ℕ) * (s.factorial : ℝ)) ≥
      (#(univ \ hardFunctions n s) : ℝ) / (2 ^ 2 ^ n : ℕ) := by
    rw [ge_iff_le, div_le_div_iff₀ hden (by positivity)]
    nlinarith
  have h2 : (#(univ \ hardFunctions n s) : ℝ) / (2 ^ 2 ^ n : ℕ) +
      (#(hardFunctions n s) : ℝ) / (2 ^ 2 ^ n : ℕ) = 1 := by
    rw [← add_div, hsplitR, div_self hden.ne']
  linarith

/-- Explicit finite `dWPHP` circuit lower bound: whenever the counting bound for `s`-gate De Morgan
circuits is strictly below `2 ^ (2 ^ n) * s!`, some `n`-bit Boolean function requires more than `s`
De Morgan gates. -/
theorem dwphp_exists_hard_booleanFunction {n s : ℕ}
    (h : (s + 1) * (5 * (n + s + 1) ^ 2) ^ s * (n + s) < 2 ^ 2 ^ n * s.factorial) :
    ∃ f : BooleanFunction n, s < complexity Boolean.interpretation (single f) := by
  classical
  have hdens := dwphp_dens_hard_booleanFunction_ge n s
  have hlt : (((s + 1) * (5 * (n + s + 1) ^ 2) ^ s * (n + s) : ℕ) : ℝ) /
      ((2 ^ 2 ^ n : ℕ) * (s.factorial : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast h
  have hpos : (0 : ℝ) < (dens (hardFunctions n s) : ℝ) := by linarith
  have hne : (hardFunctions n s).Nonempty := by
    rw [← card_pos]
    by_contra h0
    simp only [not_lt, Nat.le_zero, card_eq_zero] at h0
    simp [h0] at hpos
  obtain ⟨f, hf⟩ := hne
  exact ⟨f, (mem_filter.mp hf).2⟩

/-- Input wires referenced directly as arguments of some gate in a straight-line program. -/
private def programDirectInputs {n : ℕ} :
    ∀ {g : ℕ}, Program Boolean.signature n g → Finset (Fin n)
  | _, .empty => ∅
  | _, .gate p line =>
    programDirectInputs p ∪
      univ.biUnion fun a =>
        match line.wires a with
        | .input i => {i}
        | .gate _ => ∅

private theorem card_programDirectInputs_le {n : ℕ} :
    ∀ {g : ℕ} (p : Program Boolean.signature n g), #(programDirectInputs p) ≤ 2 * g
  | _, .empty => by simp [programDirectInputs]
  | g + 1, .gate p line => by
    have harity : Boolean.signature.Arity line.op ≤ 2 := by
      cases line.op <;> simp
    have hline : #(univ.biUnion fun a : Fin (Boolean.signature.Arity line.op) =>
        match line.wires a with
        | .input i => ({i} : Finset (Fin n))
        | .gate _ => ∅) ≤ 2 := by
      calc _ ≤ ∑ a : Fin (Boolean.signature.Arity line.op),
            #(match line.wires a with | .input i => ({i} : Finset (Fin n)) | .gate _ => ∅) :=
            card_biUnion_le
        _ ≤ ∑ _a : Fin (Boolean.signature.Arity line.op), 1 := by
            refine sum_le_sum fun a _ => ?_
            cases line.wires a <;> simp
        _ = Boolean.signature.Arity line.op := by simp
        _ ≤ 2 := harity
    have ih := card_programDirectInputs_le p
    exact (card_union_le _ _).trans (by omega)

private theorem wireSupport_gate_subset_programDirectInputs {n : ℕ} :
    ∀ {g : ℕ} (p : Program Boolean.signature n g) (j : Fin g),
      p.wireSupport (.gate j) ⊆ programDirectInputs p
  | _, .empty, j => Fin.elim0 j
  | g + 1, .gate p line, j => by
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [Program.wireSupport_gate_last]
      intro i hi
      obtain ⟨a, ha⟩ := Line.mem_inputSupport.mp hi
      cases hw : line.wires a with
      | input k =>
        rw [hw, Program.wireSupport_input, mem_singleton] at ha
        subst ha
        refine mem_union_right _ (mem_biUnion.mpr ⟨a, mem_univ a, ?_⟩)
        simp [hw]
      | gate j' =>
        rw [hw] at ha
        exact mem_union_left _ (wireSupport_gate_subset_programDirectInputs p j' ha)
    · rw [show Wire.gate j'.castSucc = (Wire.gate j').castSucc from rfl,
        Program.wireSupport_gate_castSucc]
      exact (wireSupport_gate_subset_programDirectInputs p j').trans subset_union_left

/-- A one-output De Morgan circuit of size `s` depends on at most `max 1 (2 * s)` input bits. -/
theorem card_inputSupport_le_max_one_two_mul {n : ℕ} (c : Circuit Boolean.signature n 1) :
    #(c.inputSupport) ≤ max 1 (2 * c.size) := by
  have hsup : c.inputSupport = c.program.wireSupport (c.outputs 0) := by
    ext i
    simp [Circuit.mem_inputSupport, Unique.exists_iff]
  rw [hsup]
  cases hw : c.outputs 0 with
  | input k =>
    simp [Program.wireSupport_input]
  | gate j =>
    exact ((card_le_card (wireSupport_gate_subset_programDirectInputs c.program j)).trans
      (card_programDirectInputs_le c.program)).trans (le_max_right _ _)

/-- **Average-case hardness of parity against circuits with too few gates to read all inputs.**
If `1 < n` and `2 * s < n`, then every De Morgan circuit of size at most `s` omits at least one
input variable and therefore agrees with `parity n` on exactly half of all inputs; in particular,
`IsAverageCaseHard (parity n) s`. -/
theorem isAverageCaseHard_parity {n s : ℕ} (hn : 1 < n) (hsn : 2 * s < n) :
    IsAverageCaseHard (parity n) s := by
  intro g hg
  obtain ⟨c, hc, hsize⟩ := complexity_le_iff.mp hg
  have hcard : #(c.inputSupport) < n := by
    have hle := card_inputSupport_le_max_one_two_mul c
    omega
  have hne : (univ \ c.inputSupport).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  obtain ⟨k, hk⟩ := hne
  have hk_not : k ∉ c.inputSupport := (mem_sdiff.mp hk).2
  have hg_flip : ∀ x : BitString n, g (Function.update x k (!x k)) = g x := by
    intro x
    have heval := c.dependsOn_eval Boolean.interpretation (x := Function.update x k (!x k)) (y := x)
      fun i hi => by
        have hik : i ≠ k := fun h => hk_not (h ▸ hi)
        exact Function.update_of_ne hik (!x k) x
    have h0 := congrFun heval 0
    have hcx := congrFun (hc x) 0
    have hcf := congrFun (hc (Function.update x k (!x k))) 0
    simpa only [single_apply] using hcf.symm.trans (h0.trans hcx)
  have hbij : #{x : BitString n | g x = parity n x} =
      #{x : BitString n | g x ≠ parity n x} := by
    refine card_nbij' (fun x => Function.update x k (!x k))
      (fun x => Function.update x k (!x k)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      rw [hg_flip x, parity_update_not, hx]
      cases parity n x <;> decide
    · intro x hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      rw [hg_flip x, parity_update_not]
      cases hgx : g x <;> cases hpx : parity n x <;> simp_all
    · intro x _
      funext i
      by_cases hi : i = k <;> simp [hi]
    · intro x _
      funext i
      by_cases hi : i = k <;> simp [hi]
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset (BitString n)))
    fun x => g x = parity n x
  rw [card_univ, BitString.card, ← hbij] at hsum
  have hhalf : (#{x : BitString n | g x = parity n x} : ℝ) / 2 ^ n = 1 / 2 := by
    have hsumR : (2 : ℝ) * #{x : BitString n | g x = parity n x} = 2 ^ n := by
      have : 2 * #{x : BitString n | g x = parity n x} = 2 ^ n := by omega
      exact_mod_cast this
    rw [div_eq_iff (by positivity)]
    linarith
  rw [hhalf]
  have hs0 : (0 : ℝ) ≤ 1 / (s : ℝ) := by positivity
  linarith

end HardFunctions

/-! ### : Surjective comparison witnesses and `APX_1` / `APC_1` approximate density -/

section SurjComparison

/-- A scaled partial surjection witness for `q * #S ≤ p * #T`: a partial map from `Fin p × β` to
`Fin q × α` whose restriction to `Fin p × T` covers every element of `Fin q × S`. -/
structure SurjScaleWitness {α β : Type*} (S : Finset α) (T : Finset β) (p q : ℕ) where
  /-- The witnessing partial map from scaled copies of `β` to scaled copies of `α`. -/
  map : Fin p × β → Option (Fin q × α)
  /-- Every scaled element `(j, x) ∈ Fin q × S` has a preimage `(i, y) ∈ Fin p × T`. -/
  covers : ∀ j : Fin q, ∀ x ∈ S, ∃ i : Fin p, ∃ y ∈ T, map (i, y) = some (j, x)

namespace SurjScaleWitness

variable {α β γ δ : Type*}

/-- **Soundness via `dWPHP`.** A scaled partial surjection witness from `p` copies of `T` onto `q`
copies of `S` certifies `q * #S ≤ p * #T`. -/
theorem card_mul_le {S : Finset α} {T : Finset β} {p q : ℕ}
    (w : SurjScaleWitness S T p q) : q * #S ≤ p * #T := by
  classical
  have hsub : ((univ : Finset (Fin q)) ×ˢ S).image some ⊆
      ((univ : Finset (Fin p)) ×ˢ T).image w.map := by
    intro o ho
    obtain ⟨⟨j, x⟩, hjx, rfl⟩ := mem_image.mp ho
    obtain ⟨i, y, hy, hmap⟩ := w.covers j x (mem_product.mp hjx).2
    exact mem_image.mpr ⟨(i, y), mem_product.mpr ⟨mem_univ i, hy⟩, hmap⟩
  calc q * #S = #((univ : Finset (Fin q)) ×ˢ S) := by rw [card_product, card_univ, Fintype.card_fin]
    _ = #(((univ : Finset (Fin q)) ×ˢ S).image some) :=
        (card_image_of_injective _ (Option.some_injective _)).symm
    _ ≤ #(((univ : Finset (Fin p)) ×ˢ T).image w.map) := card_le_card hsub
    _ ≤ #((univ : Finset (Fin p)) ×ˢ T) := card_image_le
    _ = p * #T := by rw [card_product, card_univ, Fintype.card_fin]

/-- **Completeness on finite sets.** Whenever `q * #S ≤ p * #T`, a scaled partial surjection
witness exists. -/
theorem nonempty_of_card_mul_le {S : Finset α} {T : Finset β} {p q : ℕ}
    (h : q * #S ≤ p * #T) : Nonempty (SurjScaleWitness S T p q) := by
  classical
  have hcard : Fintype.card (Fin q × S) ≤ Fintype.card (Fin p × T) := by
    simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using h
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨⟨fun z =>
    if hz : z.2 ∈ T then
      if hex : ∃ a : Fin q × S, emb a = (z.1, ⟨z.2, hz⟩) then
        let a := Classical.choose hex
        some (a.1, a.2.1)
      else none
    else none, ?_⟩⟩
  intro j x hx
  let a : Fin q × S := (j, ⟨x, hx⟩)
  refine ⟨(emb a).1, (emb a).2.1, (emb a).2.2, ?_⟩
  have hex : ∃ a' : Fin q × S, emb a' = ((emb a).1, ⟨(emb a).2.1, (emb a).2.2⟩) := ⟨a, rfl⟩
  simp only [dite_eq_left (emb a).2.2, dite_eq_left hex]
  have hcho : Classical.choose hex = a := emb.injective (Classical.choose_spec hex)
  rw [hcho]

/-- Exact characterization of scaled surjective domination on finite sets. -/
theorem nonempty_iff {S : Finset α} {T : Finset β} {p q : ℕ} :
    Nonempty (SurjScaleWitness S T p q) ↔ q * #S ≤ p * #T :=
  ⟨fun ⟨w⟩ => w.card_mul_le, nonempty_of_card_mul_le⟩

/-- Reflexivity: every set dominates itself at scale `1 : 1`. -/
@[expose] def refl (S : Finset α) : SurjScaleWitness S S 1 1 where
  map z := some z
  covers j x hx := ⟨j, x, hx, rfl⟩

/-- Subset monotonicity on the left. -/
@[expose] def monoLeft {S S' : Finset α} {T : Finset β} {p q : ℕ} (h : S ⊆ S')
    (w : SurjScaleWitness S' T p q) : SurjScaleWitness S T p q where
  map := w.map
  covers j x hx := w.covers j x (h hx)

/-- Subset monotonicity on the right. -/
@[expose] def monoRight {S : Finset α} {T T' : Finset β} {p q : ℕ} (h : T ⊆ T')
    (w : SurjScaleWitness S T p q) : SurjScaleWitness S T' p q where
  map := w.map
  covers j x hx :=
    let ⟨i, y, hy, hm⟩ := w.covers j x hx
    ⟨i, y, h hy, hm⟩

/-- Tightening the numerator bound `p ≤ p'` preserves a surjective witness. -/
@[expose] def weakenNum {S : Finset α} {T : Finset β} {p p' q : ℕ} (h : p ≤ p')
    (w : SurjScaleWitness S T p q) : SurjScaleWitness S T p' q where
  map z := if hi : z.1.1 < p then w.map (⟨z.1.1, hi⟩, z.2) else none
  covers j x hx := by
    obtain ⟨i, y, hy, hm⟩ := w.covers j x hx
    refine ⟨Fin.castLE h i, y, hy, ?_⟩
    simp [i.isLt, hm]

/-- Strengthening the denominator bound `q' ≤ q` preserves a surjective witness. -/
@[expose] def weakenDen {S : Finset α} {T : Finset β} {p q q' : ℕ} (h : q' ≤ q)
    (w : SurjScaleWitness S T p q) : SurjScaleWitness S T p q' where
  map z :=
    match w.map z with
    | some (j, x) => if hj : j.1 < q' then some (⟨j.1, hj⟩, x) else none
    | none => none
  covers j x hx := by
    obtain ⟨i, y, hy, hm⟩ := w.covers (Fin.castLE h j) x hx
    refine ⟨i, y, hy, ?_⟩
    simp [hm, j.isLt]

/-- Uniform scaling of both sides by `k`. -/
@[expose] def scale {S : Finset α} {T : Finset β} {p q : ℕ} (k : ℕ)
    (w : SurjScaleWitness S T p q) : SurjScaleWitness S T (k * p) (k * q) where
  map z :=
    let ⟨a, i⟩ := finProdFinEquiv.symm z.1
    (w.map (i, z.2)).map fun p' => (finProdFinEquiv (a, p'.1), p'.2)
  covers j x hx := by
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective j
    obtain ⟨i, y, hy, hm⟩ := w.covers b x hx
    refine ⟨finProdFinEquiv (a, i), y, hy, ?_⟩
    simp only [Equiv.symm_apply_apply, hm, Option.map_some]

/-- Constructive transitivity: composing `q₁ * #S ≤ p₁ * #T` and `q₂ * #T ≤ p₂ * #U` yields
`(q₁ * q₂) * #S ≤ (p₁ * p₂) * #U`. -/
@[expose] def trans {S : Finset α} {T : Finset β} {U : Finset γ} {p₁ q₁ p₂ q₂ : ℕ}
    (w₁ : SurjScaleWitness S T p₁ q₁) (w₂ : SurjScaleWitness T U p₂ q₂) :
    SurjScaleWitness S U (p₁ * p₂) (q₁ * q₂) where
  map z :=
    let ⟨i₁, i₂⟩ := finProdFinEquiv.symm z.1
    match w₂.map (i₂, z.2) with
    | none => none
    | some (j₂, y) =>
      match w₁.map (i₁, y) with
      | none => none
      | some (j₁, x) => some (finProdFinEquiv (j₁, j₂), x)
  covers j x hx := by
    obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
    obtain ⟨i₁, y, hy, hm₁⟩ := w₁.covers j₁ x hx
    obtain ⟨i₂, u, hu, hm₂⟩ := w₂.covers j₂ y hy
    refine ⟨finProdFinEquiv (i₁, i₂), u, hu, ?_⟩
    simp only [Equiv.symm_apply_apply, hm₂, hm₁]

/-- Constructive direct product rule for surjective witnesses. -/
@[expose] def prod {S₁ : Finset α} {T₁ : Finset β} {S₂ : Finset γ} {T₂ : Finset δ}
    {p₁ q₁ p₂ q₂ : ℕ} (w₁ : SurjScaleWitness S₁ T₁ p₁ q₁) (w₂ : SurjScaleWitness S₂ T₂ p₂ q₂) :
    SurjScaleWitness (S₁ ×ˢ S₂) (T₁ ×ˢ T₂) (p₁ * p₂) (q₁ * q₂) where
  map z :=
    let ⟨i₁, i₂⟩ := finProdFinEquiv.symm z.1
    match w₁.map (i₁, z.2.1), w₂.map (i₂, z.2.2) with
    | some (j₁, x₁), some (j₂, x₂) => some (finProdFinEquiv (j₁, j₂), (x₁, x₂))
    | _, _ => none
  covers j x hx := by
    obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
    obtain ⟨hx₁, hx₂⟩ := mem_product.mp hx
    obtain ⟨i₁, y₁, hy₁, hm₁⟩ := w₁.covers j₁ x.1 hx₁
    obtain ⟨i₂, y₂, hy₂, hm₂⟩ := w₂.covers j₂ x.2 hx₂
    refine ⟨finProdFinEquiv (i₁, i₂), (y₁, y₂), mem_product.mpr ⟨hy₁, hy₂⟩, ?_⟩
    simp only [Equiv.symm_apply_apply, hm₁, hm₂]

/-- Constructive binary union bound on the left. -/
@[expose] def unionLeft [DecidableEq α] {S₁ S₂ : Finset α} {T : Finset β} {p₁ p₂ q : ℕ}
    (w₁ : SurjScaleWitness S₁ T p₁ q) (w₂ : SurjScaleWitness S₂ T p₂ q) :
    SurjScaleWitness (S₁ ∪ S₂) T (p₁ + p₂) q where
  map z :=
    Fin.addCases (fun i₁ => w₁.map (i₁, z.2)) (fun i₂ => w₂.map (i₂, z.2)) z.1
  covers j x hx := by
    rcases mem_union.mp hx with hx₁ | hx₂
    · obtain ⟨i₁, y, hy, hm⟩ := w₁.covers j x hx₁
      exact ⟨Fin.castAdd p₂ i₁, y, hy, by simp [hm]⟩
    · obtain ⟨i₂, y, hy, hm⟩ := w₂.covers j x hx₂
      exact ⟨Fin.natAdd p₁ i₂, y, hy, by simp [hm]⟩

/-- Constructive disjoint-union superadditivity on the right: if `T₁` and `T₂` are disjoint and
dominate `S` at ratios `q / p₁` and `q / p₂`, then `T₁ ∪ T₂` dominates `S` at ratio
`q / (p₁ + p₂)`. -/
@[expose] def disjointUnionRight [DecidableEq β] {S : Finset α} {T₁ T₂ : Finset β}
    {p₁ p₂ q : ℕ} (hdisj : Disjoint T₁ T₂)
    (w₁ : SurjScaleWitness S T₁ q p₁) (w₂ : SurjScaleWitness S T₂ q p₂) :
    SurjScaleWitness S (T₁ ∪ T₂) q (p₁ + p₂) where
  map z :=
    if z.2 ∈ T₁ then
      (w₁.map z).map fun p' => (Fin.castAdd p₂ p'.1, p'.2)
    else if z.2 ∈ T₂ then
      (w₂.map z).map fun p' => (Fin.natAdd p₁ p'.1, p'.2)
    else none
  covers j x hx := by
    refine Fin.addCases ?_ ?_ j
    · intro j₁
      obtain ⟨i, y, hy₁, hm⟩ := w₁.covers j₁ x hx
      refine ⟨i, y, mem_union_left T₂ hy₁, ?_⟩
      simp [hy₁, hm]
    · intro j₂
      obtain ⟨i, y, hy₂, hm⟩ := w₂.covers j₂ x hx
      have hy₁ : y ∉ T₁ := Finset.disjoint_right.mp hdisj hy₂
      refine ⟨i, y, mem_union_right T₁ hy₂, ?_⟩
      simp [hy₁, hy₂, hm]

/-- Constructive finite union bound on the left for `m` events with uniform numerator `p`. -/
@[expose] def biUnionLeftConst [DecidableEq α] {m : ℕ} (S : Fin m → Finset α) {T : Finset β}
    {p q : ℕ} (w : ∀ k : Fin m, SurjScaleWitness (S k) T p q) :
    SurjScaleWitness (univ.biUnion S) T (m * p) q where
  map z :=
    let ⟨k, i⟩ := finProdFinEquiv.symm z.1
    (w k).map (i, z.2)
  covers j x hx := by
    obtain ⟨k, -, hxk⟩ := mem_biUnion.mp hx
    obtain ⟨i, y, hy, hm⟩ := (w k).covers j x hxk
    refine ⟨finProdFinEquiv (k, i), y, hy, ?_⟩
    dsimp only
    rw [Equiv.symm_apply_apply]
    exact hm

/-- Transport a surjective witness along bijections on the ambient types. -/
@[expose] def equiv {S : Finset α} {T : Finset β} {p q : ℕ}
    (eα : α ≃ γ) (eβ : β ≃ δ) (w : SurjScaleWitness S T p q) :
    SurjScaleWitness (S.map eα.toEmbedding) (T.map eβ.toEmbedding) p q where
  map z := (w.map (z.1, eβ.symm z.2)).map fun p' => (p'.1, eα p'.2)
  covers j x hx := by
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨i, b, hb, hm⟩ := w.covers j a ha
    refine ⟨i, eβ b, mem_map.mpr ⟨b, hb, rfl⟩, ?_⟩
    simp [hm]

/-- Bridge from hash-family covering (`Cslib.Probability.Covers`) to an explicit `APC_1`
surjective witness: if `p` seeds cover `Y` from `S`, then `Fin p × S` surjects onto `Y`. -/
@[expose] def ofCovers [Fintype β] [DecidableEq β] {ι : Type*} {h : ι → α → β} {S : Finset α}
    {p : ℕ} {seeds : Fin p → ι} (hc : Covers h S seeds) :
    SurjScaleWitness (univ : Finset β) S p 1 where
  map z := some (0, h (seeds z.1) z.2)
  covers j y _ := by
    obtain ⟨i, hi⟩ := hc y
    obtain ⟨x, hx, hxy⟩ := mem_image.mp hi
    exact ⟨i, x, hx, by simp [Subsingleton.elim j 0, hxy]⟩

end SurjScaleWitness

/-! ### `APX_1` / `APC_1` approximate probability and density certificates -/

/-- An `APX_1` upper probability witness certifying `dens S ≤ p / q` (i.e., `q * #S ≤ p * |U|`).
-/
abbrev ProbUpperWitness {U : Type*} [Fintype U] (S : Finset U) (p q : ℕ) :=
  SurjScaleWitness S (univ : Finset U) p q

/-- An `APX_1` lower probability witness certifying `p / q ≤ dens S` (i.e., `p * |U| ≤ q * #S`).
-/
abbrev ProbLowerWitness {U : Type*} [Fintype U] (S : Finset U) (p q : ℕ) :=
  SurjScaleWitness (univ : Finset U) S q p

/-- Soundness of `ProbUpperWitness` in cardinality form. -/
theorem ProbUpperWitness.card_mul_le {U : Type*} [Fintype U] {S : Finset U} {p q : ℕ}
    (w : ProbUpperWitness S p q) : q * #S ≤ p * Fintype.card U := by
  simpa only [card_univ] using SurjScaleWitness.card_mul_le w

/-- Soundness of `ProbUpperWitness` as a real density upper bound. -/
theorem ProbUpperWitness.dens_le {U : Type*} [Fintype U] {S : Finset U} {p q : ℕ}
    (hq : 0 < q) (w : ProbUpperWitness S p q) : (dens S : ℝ) ≤ (p : ℝ) / q := by
  rcases Nat.eq_zero_or_pos (Fintype.card U) with hU | hU
  · simp only [nnratCast_dens, hU, Nat.cast_zero, div_zero]
    positivity
  · rw [nnratCast_dens, div_le_div_iff₀ (by exact_mod_cast hU) (by exact_mod_cast hq)]
    have hR : (q : ℝ) * #S ≤ p * Fintype.card U := by exact_mod_cast w.card_mul_le
    linarith

/-- Soundness of `ProbLowerWitness` in cardinality form. -/
theorem ProbLowerWitness.le_card_mul {U : Type*} [Fintype U] {S : Finset U} {p q : ℕ}
    (w : ProbLowerWitness S p q) : p * Fintype.card U ≤ q * #S := by
  simpa only [card_univ] using SurjScaleWitness.card_mul_le w

/-- Soundness of `ProbLowerWitness` as a real density lower bound on a nonempty sample space. -/
theorem ProbLowerWitness.le_dens {U : Type*} [Fintype U] [Nonempty U] {S : Finset U} {p q : ℕ}
    (hq : 0 < q) (w : ProbLowerWitness S p q) : (p : ℝ) / q ≤ (dens S : ℝ) := by
  have hU : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos (α := U)
  rw [nnratCast_dens, div_le_div_iff₀ (by exact_mod_cast hq) hU]
  have hR : (p : ℝ) * Fintype.card U ≤ q * #S := by exact_mod_cast w.le_card_mul
  linarith

/-- Fiberwise (Fubini) upper probability witness: if every `u`-fiber of `E ⊆ U × V` has an upper
probability witness at ratio `p / q`, then `E` itself has an upper probability witness at ratio
`p / q`. -/
@[expose] def ProbUpperWitness.fiberwise {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] (E : Finset (U × V)) {p q : ℕ}
    (w : ∀ u : U, ProbUpperWitness (univ.filter fun v : V => (u, v) ∈ E) p q) :
    ProbUpperWitness E p q where
  map z := ((w z.2.1).map (z.1, z.2.2)).map fun r => (r.1, (z.2.1, r.2))
  covers j x hx := by
    have hxf : x.2 ∈ univ.filter fun v : V => (x.1, v) ∈ E := mem_filter.mpr ⟨mem_univ _, hx⟩
    obtain ⟨i, v, -, hm⟩ := (w x.1).covers j x.2 hxf
    exact ⟨i, (x.1, v), mem_univ _, by simp [hm]⟩

/-- Fiberwise (Fubini) lower probability witness: if every `u`-fiber of `E ⊆ U × V` has a lower
probability witness at ratio `p / q`, then `E` itself has a lower probability witness at ratio
`p / q`. -/
@[expose] def ProbLowerWitness.fiberwise {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] (E : Finset (U × V)) {p q : ℕ}
    (w : ∀ u : U, ProbLowerWitness (univ.filter fun v : V => (u, v) ∈ E) p q) :
    ProbLowerWitness E p q where
  map z := ((w z.2.1).map (z.1, z.2.2)).map fun r => (r.1, (z.2.1, r.2))
  covers i uv _ := by
    obtain ⟨j, v, hv, hm⟩ := (w uv.1).covers i uv.2 (mem_univ _)
    exact ⟨j, (uv.1, v), (mem_filter.mp hv).2, by simp [hm]⟩

/-- Quantitative reverse averaging (Markov for bounded fiber densities) from a `ProbLowerWitness`
on a product event `E ⊆ U × V`: for any threshold `θ < 1`, the set of `u : U` whose fiber density
reaches `θ` has density at least `(p / q - θ) / (1 - θ)`. -/
theorem ProbLowerWitness.good_fiber_dens_ge {U V : Type*} [Fintype U] [Fintype V]
    [Nonempty U] [Nonempty V] [DecidableEq U] [DecidableEq V] (E : Finset (U × V)) {p q : ℕ}
    (hq : 0 < q) (w : ProbLowerWitness E p q) {θ : ℝ} (hθ : θ < 1)
    [DecidablePred fun u : U => θ ≤ (dens (univ.filter fun v : V => (u, v) ∈ E) : ℝ)] :
    ((p : ℝ) / q - θ) / (1 - θ) ≤
      (dens {u : U | θ ≤ (dens (univ.filter fun v : V => (u, v) ∈ E) : ℝ)} : ℝ) := by
  have hexp : 𝔼 u : U, (dens (univ.filter fun v : V => (u, v) ∈ E) : ℝ) = (dens E : ℝ) := by
    rw [Fintype.expect_eq_sum_div_card]
    simp only [nnratCast_dens, ← sum_div, div_div, mul_comm (Fintype.card V : ℝ),
      ← Nat.cast_mul, ← Fintype.card_prod]
    congr 1
    have hcard : ∑ u : U, #{v : V | (u, v) ∈ E} = #E := by
      rw [← card_sigma]
      refine card_nbij' (fun p => (p.1, p.2)) (fun q => ⟨q.1, q.2⟩) ?_ ?_ ?_ ?_
      · intro p hp
        exact (mem_filter.mp (mem_sigma.mp hp).2).2
      · intro q hq
        exact mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hq⟩⟩
      · intro _ _; rfl
      · intro _ _; rfl
    exact_mod_cast hcard
  have hrev := Fintype.expect_sub_div_le_dens_filter
    (f := fun u : U => (dens (univ.filter fun v : V => (u, v) ∈ E) : ℝ))
    (fun u => mod_cast dens_le_one) hθ
  rw [hexp] at hrev
  have hle : (p : ℝ) / q ≤ (dens E : ℝ) := w.le_dens hq
  have hnum : ((p : ℝ) / q - θ) / (1 - θ) ≤ ((dens E : ℝ) - θ) / (1 - θ) :=
    div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hθ).le
  exact hnum.trans hrev

/-- Averaging existence from a `ProbLowerWitness` on `E ⊆ U × V`: some `u : U` has fiber density at
least `p / q`. -/
theorem ProbLowerWitness.exists_fiber_le_dens {U V : Type*} [Fintype U] [Fintype V]
    [Nonempty U] [Nonempty V] [DecidableEq U] [DecidableEq V] (E : Finset (U × V)) {p q : ℕ}
    (hq : 0 < q) (w : ProbLowerWitness E p q) :
    ∃ u : U, (p : ℝ) / q ≤ (dens (univ.filter fun v : V => (u, v) ∈ E) : ℝ) := by
  by_contra hall
  push Not at hall
  have hU : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos (α := U)
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  have hsum : ∑ u : U, (#{v : V | (u, v) ∈ E} : ℝ) <
      ∑ _u : U, ((p : ℝ) / q) * Fintype.card V := by
    refine sum_lt_sum_of_nonempty univ_nonempty fun u _ => ?_
    have hu := hall u
    rw [nnratCast_dens, div_lt_iff₀ hV] at hu
    exact hu
  have hcard : ∑ u : U, #{v : V | (u, v) ∈ E} = #E := by
    rw [← card_sigma]
    refine card_nbij' (fun p => (p.1, p.2)) (fun q => ⟨q.1, q.2⟩) ?_ ?_ ?_ ?_
    · intro p hp; exact (mem_filter.mp (mem_sigma.mp hp).2).2
    · intro q hq; exact mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hq⟩⟩
    · intro _ _; rfl
    · intro _ _; rfl
  have hcardR : (∑ u : U, (#{v : V | (u, v) ∈ E} : ℝ)) = #E := by exact_mod_cast hcard
  rw [hcardR, sum_const, card_univ, nsmul_eq_mul] at hsum
  have hle : (p : ℝ) / q ≤ (dens E : ℝ) := w.le_dens hq
  rw [nnratCast_dens, Fintype.card_prod, Nat.cast_mul, le_div_iff₀ (by positivity)] at hle
  linarith

/-- A two-sided `APX_1` approximate density certificate for `S ⊆ U`, certifying
`|dens S - p / q| ≤ e / q` via explicit lower and upper scaled partial surjection witnesses. -/
structure ApproxDensCert {U : Type*} [Fintype U] (S : Finset U) (p q e : ℕ) where
  /-- Positivity of the denominator. -/
  pos_den : 0 < q
  /-- Lower density witness for `(p - e) / q ≤ dens S`. -/
  lower : ProbLowerWitness S (p - e) q
  /-- Upper density witness for `dens S ≤ (p + e) / q`. -/
  upper : ProbUpperWitness S (p + e) q

namespace ApproxDensCert

variable {U V : Type*} [Fintype U] [Fintype V]

/-- Upper density bound certified by `ApproxDensCert`. -/
theorem dens_le {S : Finset U} {p q e : ℕ} (c : ApproxDensCert S p q e) :
    (dens S : ℝ) ≤ (p : ℝ) / q + (e : ℝ) / q := by
  have h := c.upper.dens_le c.pos_den
  rw [Nat.cast_add, add_div] at h
  exact h

/-- Lower density bound certified by `ApproxDensCert`. -/
theorem le_dens [Nonempty U] {S : Finset U} {p q e : ℕ} (c : ApproxDensCert S p q e) :
    (p : ℝ) / q - (e : ℝ) / q ≤ (dens S : ℝ) := by
  by_cases hep : e ≤ p
  · have h := c.lower.le_dens c.pos_den
    rw [Nat.cast_sub hep, sub_div] at h
    exact h
  · have hlt : (p : ℝ) / q - (e : ℝ) / q ≤ 0 := by
      rw [sub_nonpos, div_le_div_iff_of_pos_right (by exact_mod_cast c.pos_den)]
      exact_mod_cast (Nat.le_of_lt (not_le.mp hep))
    exact hlt.trans (NNRat.cast_nonneg _)

/-- Two-sided error inequality certified by `ApproxDensCert`:
`|dens S - p / q| ≤ e / q`. -/
theorem abs_dens_sub_le [Nonempty U] {S : Finset U} {p q e : ℕ} (c : ApproxDensCert S p q e) :
    |(dens S : ℝ) - (p : ℝ) / q| ≤ (e : ℝ) / q := by
  rw [abs_sub_le_iff]
  have hu := c.dens_le
  have hl := c.le_dens
  exact ⟨by linarith, by linarith⟩

/-- Construct an `ApproxDensCert` from cardinality inequalities witnessing two-sided error `e / q`.
-/
theorem nonempty_of_bounds {S : Finset U} {p q e : ℕ} (hq : 0 < q)
    (hlo : (p - e) * Fintype.card U ≤ q * #S)
    (hhi : q * #S ≤ (p + e) * Fintype.card U) :
    Nonempty (ApproxDensCert S p q e) := by
  obtain ⟨wl⟩ := SurjScaleWitness.nonempty_of_card_mul_le (S := (univ : Finset U)) (T := S)
    (p := q) (q := p - e) (by simpa only [card_univ] using hlo)
  obtain ⟨wu⟩ := SurjScaleWitness.nonempty_of_card_mul_le (S := S) (T := (univ : Finset U))
    (p := p + e) (q := q) (by simpa only [card_univ] using hhi)
  exact ⟨⟨hq, wl, wu⟩⟩

/-- Transport an `ApproxDensCert` along a bijection `eU : U ≃ V` of sample spaces. -/
@[expose] def equiv {S : Finset U} {p q e : ℕ} (eU : U ≃ V) (c : ApproxDensCert S p q e) :
    ApproxDensCert (S.map eU.toEmbedding) p q e where
  pos_den := c.pos_den
  lower :=
    { map := (c.lower.equiv eU eU).map
      covers := fun j v _ => by
        have hv : v ∈ (univ : Finset U).map eU.toEmbedding := by
          rw [map_univ_equiv]; exact mem_univ v
        exact (c.lower.equiv eU eU).covers j v hv }
  upper :=
    { map := (c.upper.equiv eU eU).map
      covers := fun j v hv => by
        obtain ⟨i, u, _, hm⟩ := (c.upper.equiv eU eU).covers j v hv
        exact ⟨i, u, mem_univ u, hm⟩ }

/-- Constructive disjoint-union additivity for `ApproxDensCert` at a common denominator `q`. -/
@[expose] def disjointUnion [DecidableEq U] {S₁ S₂ : Finset U} {p₁ p₂ q e₁ e₂ : ℕ}
    (hdisj : Disjoint S₁ S₂)
    (c₁ : ApproxDensCert S₁ p₁ q e₁) (c₂ : ApproxDensCert S₂ p₂ q e₂) :
    ApproxDensCert (S₁ ∪ S₂) (p₁ + p₂) q (e₁ + e₂) where
  pos_den := c₁.pos_den
  lower :=
    (SurjScaleWitness.disjointUnionRight hdisj c₁.lower c₂.lower).weakenDen (by omega)
  upper :=
    have hnum : (p₁ + e₁) + (p₂ + e₂) = (p₁ + p₂) + (e₁ + e₂) := by omega
    hnum ▸ SurjScaleWitness.unionLeft c₁.upper c₂.upper

/-- Complementation law for `ApproxDensCert`: certifying `S` at `p / q ± e / q` (with `p ≤ q`)
certifies `Sᶜ` at `(q - p) / q ± e / q`. -/
theorem exists_compl [DecidableEq U] {S : Finset U} {p q e : ℕ} (hpq : p ≤ q)
    (c : ApproxDensCert S p q e) :
    Nonempty (ApproxDensCert Sᶜ (q - p) q e) := by
  have hcomp : #S + #Sᶜ = Fintype.card U := card_add_card_compl S
  have hloS : (p - e) * Fintype.card U ≤ q * #S := c.lower.le_card_mul
  have hhiS : q * #S ≤ (p + e) * Fintype.card U := c.upper.card_mul_le
  have hsum : q * #S + q * #Sᶜ = q * Fintype.card U := by
    rw [← Nat.mul_add, hcomp]
  refine nonempty_of_bounds c.pos_den ?_ ?_
  · by_cases hqe : q - p ≤ e
    · have hzero : q - p - e = 0 := Nat.sub_eq_zero_of_le hqe
      rw [hzero, zero_mul]
      exact Nat.zero_le _
    · have h2 : (q - p - e) + (p + e) = q := by omega
      nlinarith
  · have h2 : q ≤ (p - e) + (q - p + e) := by omega
    nlinarith

/-- Comparison of two certified events: the difference of true densities is controlled by the
difference of certified estimates plus both error bounds. -/
theorem abs_dens_sub_dens_le [Nonempty U] [Nonempty V] {S₁ : Finset U} {S₂ : Finset V}
    {p₁ p₂ q e₁ e₂ : ℕ} (c₁ : ApproxDensCert S₁ p₁ q e₁) (c₂ : ApproxDensCert S₂ p₂ q e₂) :
    |(dens S₁ : ℝ) - (dens S₂ : ℝ)| ≤
      |(p₁ : ℝ) / q - (p₂ : ℝ) / q| + (e₁ + e₂ : ℝ) / q := by
  have h₁ := c₁.abs_dens_sub_le
  have h₂ := c₂.abs_dens_sub_le
  have htri : |(dens S₁ : ℝ) - (dens S₂ : ℝ)| ≤
      |(dens S₁ : ℝ) - (p₁ : ℝ) / q| + |(p₁ : ℝ) / q - (p₂ : ℝ) / q| +
        |(p₂ : ℝ) / q - (dens S₂ : ℝ)| := by
    calc |(dens S₁ : ℝ) - (dens S₂ : ℝ)|
        ≤ |(dens S₁ : ℝ) - (p₁ : ℝ) / q| + |(p₁ : ℝ) / q - (dens S₂ : ℝ)| := abs_sub_le _ _ _
      _ ≤ |(dens S₁ : ℝ) - (p₁ : ℝ) / q| +
            (|(p₁ : ℝ) / q - (p₂ : ℝ) / q| + |(p₂ : ℝ) / q - (dens S₂ : ℝ)|) :=
          add_le_add le_rfl (abs_sub_le _ _ _)
      _ = _ := by ring
  rw [abs_sub_comm ((p₂ : ℝ) / q) (dens S₂ : ℝ)] at htri
  rw [add_div]
  linarith

/-- Reverse comparison: the difference of two certified estimates is controlled by the difference of
true densities plus both error bounds. -/
theorem abs_est_sub_est_le [Nonempty U] [Nonempty V] {S₁ : Finset U} {S₂ : Finset V}
    {p₁ p₂ q e₁ e₂ : ℕ} (c₁ : ApproxDensCert S₁ p₁ q e₁) (c₂ : ApproxDensCert S₂ p₂ q e₂) :
    |(p₁ : ℝ) / q - (p₂ : ℝ) / q| ≤
      |(dens S₁ : ℝ) - (dens S₂ : ℝ)| + (e₁ + e₂ : ℝ) / q := by
  have h₁ := c₁.abs_dens_sub_le
  have h₂ := c₂.abs_dens_sub_le
  have htri : |(p₁ : ℝ) / q - (p₂ : ℝ) / q| ≤
      |(p₁ : ℝ) / q - (dens S₁ : ℝ)| + |(dens S₁ : ℝ) - (dens S₂ : ℝ)| +
        |(dens S₂ : ℝ) - (p₂ : ℝ) / q| := by
    calc |(p₁ : ℝ) / q - (p₂ : ℝ) / q|
        ≤ |(p₁ : ℝ) / q - (dens S₁ : ℝ)| + |(dens S₁ : ℝ) - (p₂ : ℝ) / q| := abs_sub_le _ _ _
      _ ≤ |(p₁ : ℝ) / q - (dens S₁ : ℝ)| +
            (|(dens S₁ : ℝ) - (dens S₂ : ℝ)| + |(dens S₂ : ℝ) - (p₂ : ℝ) / q|) :=
          add_le_add le_rfl (abs_sub_le _ _ _)
      _ = _ := by ring
  rw [abs_sub_comm ((p₁ : ℝ) / q) (dens S₁ : ℝ)] at htri
  rw [add_div]
  linarith

/-- Majority-threshold certification for accepting events: if `2 / 3 ≤ dens S` and an
`ApproxDensCert` has error strictly below `1 / 6`, then the certified estimate strictly exceeds
`1 / 2` (`q < 2 * p`). -/
theorem lt_two_mul_of_two_thirds_le [Nonempty U] {S : Finset U} {p q e : ℕ}
    (c : ApproxDensCert S p q e) (herr : (e : ℝ) / q < 1 / 6) (hS : 2 / 3 ≤ (dens S : ℝ)) :
    q < 2 * p := by
  have hq : (0 : ℝ) < q := by exact_mod_cast c.pos_den
  have hu := c.dens_le
  have hhalf : (1 / 2 : ℝ) < (p : ℝ) / q := by linarith
  rw [div_lt_div_iff₀ (by norm_num) hq] at hhalf
  exact_mod_cast (by linarith : (q : ℝ) < 2 * p)

/-- Majority-threshold certification for rejecting events: if `dens S ≤ 1 / 3` and an
`ApproxDensCert` has error strictly below `1 / 6`, then the certified estimate is strictly below
`1 / 2` (`2 * p < q`). -/
theorem two_mul_lt_of_le_one_third [Nonempty U] {S : Finset U} {p q e : ℕ}
    (c : ApproxDensCert S p q e) (herr : (e : ℝ) / q < 1 / 6) (hS : (dens S : ℝ) ≤ 1 / 3) :
    2 * p < q := by
  have hq : (0 : ℝ) < q := by exact_mod_cast c.pos_den
  have hl := c.le_dens
  have hhalf : (p : ℝ) / q < 1 / 2 := by linarith
  rw [div_lt_div_iff₀ hq (by norm_num)] at hhalf
  exact_mod_cast (by linarith : 2 * (p : ℝ) < q)

end ApproxDensCert

/-! ### Definable Boolean circuits and affine-hash approximate counting in `APX_1` -/

section CircuitApproxCounting

/-- The accepting set of a Boolean function on `n` bits. -/
@[expose] def funcAcceptSet {n : ℕ} (f : BooleanFunction n) : Finset (BitString n) :=
  univ.filter fun x => f x = true

/-- The accepting set of a one-output De Morgan Boolean circuit on `n` bits. -/
@[expose] def circuitAcceptSet {n : ℕ} (C : Circuit Boolean.signature n 1) : Finset (BitString n) :=
  funcAcceptSet fun x => C.eval Boolean.interpretation x 0

/-- The acceptance density of a one-output De Morgan Boolean circuit on `n` bits. -/
@[expose] def circuitDens {n : ℕ} (C : Circuit Boolean.signature n 1) : ℚ≥0 :=
  dens (circuitAcceptSet C)

/-- Equivalence between `Bool` and `ZMod 2`, mapping `false ↦ 0` and `true ↦ 1`. -/
@[expose] def boolEquivZModTwo : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := decide (z = 1)
  left_inv b := by cases b <;> rfl
  right_inv z := by fin_cases z <;> rfl

/-- Coordinatewise equivalence between `BitString n` and `Fin n → ZMod 2`. -/
@[expose] def bitStringEquivZModTwo (n : ℕ) : BitString n ≃ (Fin n → ZMod 2) :=
  Equiv.piCongrRight fun _ => boolEquivZModTwo

/-- **Covering-based lower density witness for a definable Boolean circuit.** If a De Morgan
circuit `C` on `n` bits accepts at least `2 * 2 ^ j` inputs (with `j ≤ n`), then `j + 1` affine
hash functions over `ZMod 2` cover `(ZMod 2) ^ j` from the accepting set of `C`, yielding an
explicit `ProbLowerWitness` certifying `1 / ((j + 1) * 2 ^ (n - j)) ≤ circuitDens C`. -/
theorem exists_probLowerWitness_circuit_of_affineCovers {n j : ℕ} (hjn : j ≤ n)
    (C : Circuit Boolean.signature n 1) (hcard : 2 * 2 ^ j ≤ #(circuitAcceptSet C)) :
    ∃ seeds : Fin (j + 1) → Matrix (Fin j) (Fin n) (ZMod 2) × (Fin j → ZMod 2),
      Covers affineHash ((circuitAcceptSet C).map (bitStringEquivZModTwo n).toEmbedding) seeds ∧
        Nonempty (ProbLowerWitness (circuitAcceptSet C) 1 ((j + 1) * 2 ^ (n - j))) := by
  let S' : Finset (Fin n → ZMod 2) :=
    (circuitAcceptSet C).map (bitStringEquivZModTwo n).toEmbedding
  have hYcard : Fintype.card (Fin j → ZMod 2) = 2 ^ j := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hS'card : 2 * Fintype.card (Fin j → ZMod 2) ≤ #S' := by
    rw [hYcard, card_map]
    exact hcard
  have hlt : Fintype.card (Fin j → ZMod 2) < 2 ^ (j + 1) := by
    rw [hYcard, pow_succ]
    have : 0 < 2 ^ j := Nat.two_pow_pos j
    omega
  have hpi := isPairwiseIndependentHash_affineHash (F := ZMod 2) (m := Fin j) (n := Fin n)
  obtain ⟨seeds, hcov⟩ := hpi.exists_covers_of_card hS'card hlt
  have hcovCard : 2 ^ j ≤ (j + 1) * #(circuitAcceptSet C) := by
    have hc := (SurjScaleWitness.ofCovers hcov).card_mul_le
    simp only [one_mul, card_univ, hYcard] at hc
    simpa only [S', card_map] using hc
  have hpow : 2 ^ j * 2 ^ (n - j) = 2 ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hjn]
  have hmul : 1 * Fintype.card (BitString n) ≤
      (j + 1) * 2 ^ (n - j) * #(circuitAcceptSet C) := by
    rw [one_mul, BitString.card, ← hpow]
    calc 2 ^ j * 2 ^ (n - j) ≤ (j + 1) * #(circuitAcceptSet C) * 2 ^ (n - j) :=
          Nat.mul_le_mul_right _ hcovCard
      _ = (j + 1) * 2 ^ (n - j) * #(circuitAcceptSet C) := by ring
  obtain ⟨w⟩ := SurjScaleWitness.nonempty_of_card_mul_le (S := (univ : Finset (BitString n)))
    (T := circuitAcceptSet C) (p := (j + 1) * 2 ^ (n - j)) (q := 1)
    (by simpa only [card_univ] using hmul)
  exact ⟨seeds, hcov, ⟨w⟩⟩

open scoped Classical in
/-- **High-probability affine-hash `APX_1` density certification for definable Boolean circuits.**
For every De Morgan circuit `C` on `n` bits, every precision `k ≠ 0`, and every confidence
parameter `t`, at least a `1 - 2 ^ (-t)` fraction of affine-hash seed tuples produce a relative
hash estimate `E` together with an `ApproxDensCert` certifying
`|circuitDens C - E / 2 ^ n| ≤ 1 / k`. -/
theorem one_sub_inv_two_pow_le_dens_affineHash_approxDensCert_circuit {n k : ℕ} (hk : k ≠ 0)
    (t : ℕ) (C : Circuit Boolean.signature n 1) :
    let S' : Finset (Fin n → ZMod 2) :=
      (circuitAcceptSet C).map (bitStringEquivZModTwo n).toEmbedding
    let est := fun ω : ∀ j : Fin (7 * k * n + 1), Fin (2 * (6 * (7 * k * n + 1 + t))) →
        Matrix (Fin j) (Fin (7 * k) × Fin n) (ZMod 2) × (Fin j → ZMod 2) =>
      relativeHashEstimate (fun _ A x => affineHash A (Function.uncurry x)) (fun _ => 0) S' ω
    1 - (2 ^ t)⁻¹ ≤ dens {ω : ∀ j : Fin (7 * k * n + 1), Fin (2 * (6 * (7 * k * n + 1 + t))) →
        Matrix (Fin j) (Fin (7 * k) × Fin n) (ZMod 2) × (Fin j → ZMod 2) |
      Nonempty (ApproxDensCert (circuitAcceptSet C) (k * est ω) (k * 2 ^ n) (2 ^ n)) ∧
        |(circuitDens C : ℝ) - (est ω : ℝ) / 2 ^ n| ≤ 1 / k} := by
  intro S' est
  have hS'card : #S' = #(circuitAcceptSet C) := card_map _
  have hle2n : #(circuitAcceptSet C) ≤ 2 ^ n := by
    simpa only [BitString.card] using card_le_univ (circuitAcceptSet C)
  have hbase := one_sub_inv_two_pow_le_dens_filter_affineRelativeHashEstimate hk t S'
  refine hbase.trans (dens_le_dens fun ω hω => ?_)
  simp only [mem_filter, mem_univ, true_and] at hω ⊢
  obtain ⟨hlo, hhi⟩ := hω
  rw [hS'card] at hlo hhi
  have hlo' : #(circuitAcceptSet C) ≤ est ω := hlo
  have hhi' : k * est ω ≤ (k + 1) * #(circuitAcceptSet C) := hhi
  have hq : 0 < k * 2 ^ n := Nat.mul_pos (Nat.pos_of_ne_zero hk) (Nat.two_pow_pos n)
  have hlow_bound : (k * est ω - 2 ^ n) * Fintype.card (BitString n) ≤
      (k * 2 ^ n) * #(circuitAcceptSet C) := by
    rw [BitString.card]
    have h1 : k * est ω - 2 ^ n ≤ k * #(circuitAcceptSet C) := by
      have h2 : (k + 1) * #(circuitAcceptSet C) ≤ k * #(circuitAcceptSet C) + 2 ^ n := by
        rw [add_mul, one_mul]
        exact Nat.add_le_add_left hle2n _
      omega
    calc (k * est ω - 2 ^ n) * 2 ^ n ≤ k * #(circuitAcceptSet C) * 2 ^ n :=
          Nat.mul_le_mul_right _ h1
      _ = k * 2 ^ n * #(circuitAcceptSet C) := by ring
  have hhi_bound : (k * 2 ^ n) * #(circuitAcceptSet C) ≤
      (k * est ω + 2 ^ n) * Fintype.card (BitString n) := by
    rw [BitString.card]
    calc k * 2 ^ n * #(circuitAcceptSet C) = k * #(circuitAcceptSet C) * 2 ^ n := by ring
      _ ≤ k * est ω * 2 ^ n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left k hlo')
      _ ≤ (k * est ω + 2 ^ n) * 2 ^ n := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  obtain ⟨cert⟩ := ApproxDensCert.nonempty_of_bounds hq hlow_bound hhi_bound
  refine ⟨⟨cert⟩, ?_⟩
  have habs := cert.abs_dens_sub_le
  have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hEq1 : ((k * est ω : ℕ) : ℝ) / ((k * 2 ^ n : ℕ) : ℝ) = (est ω : ℝ) / 2 ^ n := by
    push_cast
    rw [mul_div_mul_left _ _ hkpos.ne']
  have hEq2 : ((2 ^ n : ℕ) : ℝ) / ((k * 2 ^ n : ℕ) : ℝ) = 1 / k := by
    push_cast
    rw [mul_comm (k : ℝ), ← div_div, div_self h2n.ne']
  simpa only [circuitDens, hEq1, hEq2] using habs

/-- **Existence of affine-hash `APX_1` density certificates for every De Morgan circuit.**
For every De Morgan circuit `C` on `n` bits and every precision `k ≠ 0`, there exists an estimate
`E` with an `ApproxDensCert` certifying `|circuitDens C - E / 2 ^ n| ≤ 1 / k`. -/
theorem exists_affineHash_approxDensCert_circuit {n k : ℕ} (hk : k ≠ 0)
    (C : Circuit Boolean.signature n 1) :
    ∃ E : ℕ,
      Nonempty (ApproxDensCert (circuitAcceptSet C) (k * E) (k * 2 ^ n) (2 ^ n)) ∧
        |(circuitDens C : ℝ) - (E : ℝ) / 2 ^ n| ≤ 1 / k := by
  classical
  have hdens := one_sub_inv_two_pow_le_dens_affineHash_approxDensCert_circuit hk 1 C
  have hpos : (0 : ℚ≥0) < 1 - (2 ^ 1 : ℚ≥0)⁻¹ := by norm_num
  have hne : ({ω : ∀ j : Fin (7 * k * n + 1), Fin (2 * (6 * (7 * k * n + 1 + 1))) →
      Matrix (Fin j) (Fin (7 * k) × Fin n) (ZMod 2) × (Fin j → ZMod 2) |
    Nonempty (ApproxDensCert (circuitAcceptSet C)
      (k * relativeHashEstimate (fun _ A x => affineHash A (Function.uncurry x)) (fun _ => 0)
        ((circuitAcceptSet C).map (bitStringEquivZModTwo n).toEmbedding) ω) (k * 2 ^ n) (2 ^ n)) ∧
      |(circuitDens C : ℝ) -
        (relativeHashEstimate (fun _ A x => affineHash A (Function.uncurry x)) (fun _ => 0)
          ((circuitAcceptSet C).map (bitStringEquivZModTwo n).toEmbedding) ω : ℝ) / 2 ^ n| ≤
        1 / k} : Finset _).Nonempty := by
    rw [← dens_pos]
    exact hpos.trans_le hdens
  obtain ⟨ω, hω⟩ := hne
  exact ⟨_, (mem_filter.mp hω).2⟩

end CircuitApproxCounting

end SurjComparison

/-! ### : Nisan–Wigderson PRG soundness inequalities and `APX_1` `BPP` derandomization -/

section NisanWigdersonAPX1

variable {ℓ n a m : ℕ}

/-- The set of Nisan–Wigderson seeds accepted by a Boolean test function `test`. -/
@[expose] def nwSeedAcceptSetFunc (D : Design ℓ n a m) (f : BooleanFunction n)
    (test : BooleanFunction m) : Finset (BitString ℓ) :=
  univ.filter fun z => test (NisanWigderson.generator D f z) = true

/-- The set of Nisan–Wigderson seeds accepted by a one-output De Morgan circuit `C`. -/
@[expose] def nwSeedAcceptSet (D : Design ℓ n a m) (f : BooleanFunction n)
    (C : Circuit Boolean.signature m 1) : Finset (BitString ℓ) :=
  nwSeedAcceptSetFunc D f fun y => C.eval Boolean.interpretation y 0

/-- **Nisan–Wigderson PRG soundness inequality for De Morgan circuits.** If `f` is average-case
hard for size `s`, the circuit `C` satisfies `C.size + 1 + m * (2 ^ a * (2 * a + 3) + 1) + 1 ≤ s`,
and `m < ε * s`, then the acceptance density of `C` on generated outputs differs from its uniform
acceptance density by strictly less than `ε`. -/
theorem nw_circuit_prg_soundness_lt (D : Design ℓ n a m) {f : BooleanFunction n} {s : ℕ} {ε : ℝ}
    (hf : IsAverageCaseHard f s) (C : Circuit Boolean.signature m 1)
    (hs : C.size + 1 + m * (2 ^ a * (2 * a + 3) + 1) + 1 ≤ s) (hm : (m : ℝ) < ε * s) :
    |(dens (nwSeedAcceptSet D f C) : ℝ) - (circuitDens C : ℝ)| < ε := by
  let test : BooleanFunction m := fun y => C.eval Boolean.interpretation y 0
  have htest : complexity Boolean.interpretation (single test) ≤ C.size :=
    complexity_le_of_computes C fun x => funext fun i => by
      simp [test, Subsingleton.elim i 0]
  have hgap := abs_card_div_sub_card_div_lt D hf hs hm test htest
  simpa only [nwSeedAcceptSet, nwSeedAcceptSetFunc, circuitDens, circuitAcceptSet, funcAcceptSet,
    nnratCast_dens, BitString.card, Nat.cast_pow, Nat.cast_ofNat] using hgap

private theorem dens_filter_not_bool {X : Type*} [Fintype X] [Nonempty X] (p : X → Bool) :
    (dens (univ.filter fun x : X => (!p x) = true) : ℝ) =
      1 - (dens (univ.filter fun x : X => p x = true) : ℝ) := by
  have hsum := dens_filter_add_dens_filter_not_eq_dens (s := (univ : Finset X))
    fun x => p x = true
  rw [dens_univ] at hsum
  have hsumR : (dens (univ.filter fun x : X => p x = true) : ℝ) +
      (dens (univ.filter fun x : X => ¬ p x = true) : ℝ) = 1 := by exact_mod_cast hsum
  have hfilt : (univ.filter fun x : X => (!p x) = true) =
      (univ.filter fun x : X => ¬ p x = true) := by
    ext x
    simp
  rw [hfilt]
  linarith

/-- **Two-sided Nisan–Wigderson reconstruction in `APX_1` witness form.** If a De Morgan circuit
`C` distinguishes the Nisan–Wigderson generator from uniform with two-sided discrepancy at least
`ε ≥ 0`, then either `C` or its negation gives a test `test` of complexity at most `C.size + 1`
such that:
1. at least an `ε / (2 * m)` fraction of reconstruction trials achieve agreement at least
   `1 / 2 + ε / (2 * m)` with `f`,
2. every trial produces a guess of De Morgan complexity at most
   `C.size + 1 + m * (2 ^ a * (2 * a + 3) + 1) + 1`, and
3. every rational lower bound `p / q ≤ ε / (2 * m)` (with `0 < q`) is certified by an explicit
   `ProbLowerWitness` on `goodTrials D f test (1 / 2 + ε / (2 * m))`. -/
theorem nw_two_sided_discrepancy_goodTrials (D : Design ℓ n a m) (f : BooleanFunction n)
    (C : Circuit Boolean.signature m 1) (hm : 0 < m) {ε : ℝ} (hε₀ : 0 ≤ ε)
    (hdisc : ε ≤ |(dens (nwSeedAcceptSet D f C) : ℝ) - (circuitDens C : ℝ)|) :
    ∃ test : BooleanFunction m,
      complexity Boolean.interpretation (single test) ≤ C.size + 1 ∧
      ε / (2 * m) ≤ (dens (goodTrials D f test (1 / 2 + ε / (2 * m))) : ℝ) ∧
      (∀ t : Trial ℓ m,
        complexity Boolean.interpretation (single (trialGuess D f test t)) ≤
          C.size + 1 + m * (2 ^ a * (2 * a + 3) + 1) + 1) ∧
      ∀ p q : ℕ, 0 < q → (p : ℝ) / q ≤ ε / (2 * m) →
        Nonempty (ProbLowerWitness (goodTrials D f test (1 / 2 + ε / (2 * m))) p q) := by
  let rawTest : BooleanFunction m := fun y => C.eval Boolean.interpretation y 0
  have hraw : complexity Boolean.interpretation (single rawTest) ≤ C.size :=
    complexity_le_of_computes C fun x => funext fun i => by
      simp [rawTest, Subsingleton.elim i 0]
  have hreal_raw :
      ((NisanWigderson.generator D f).realExperiment (fun y => PMF.pure (rawTest y)) true).toReal =
        (dens (nwSeedAcceptSet D f C) : ℝ) := by
    rw [Generator.toReal_realExperiment_pure]
    rfl
  have hideal_raw :
      (Generator.idealExperiment (fun y => PMF.pure (rawTest y)) true).toReal =
        (circuitDens C : ℝ) := by
    rw [Generator.toReal_idealExperiment_pure]
    rfl
  have hchoose : ∃ test : BooleanFunction m,
      complexity Boolean.interpretation (single test) ≤ C.size + 1 ∧
      ε ≤ ((NisanWigderson.generator D f).realExperiment (fun y => PMF.pure (test y)) true).toReal -
        (Generator.idealExperiment (fun y => PMF.pure (test y)) true).toReal := by
    rcases le_or_gt (circuitDens C : ℝ) (dens (nwSeedAcceptSet D f C) : ℝ) with hge | hlt
    · rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hdisc
      exact ⟨rawTest, hraw.trans (Nat.le_succ _), by rwa [hreal_raw, hideal_raw]⟩
    · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hdisc
      refine ⟨fun y => !rawTest y, (complexity_not_le rawTest).trans (Nat.add_le_add_right hraw 1),
        ?_⟩
      rw [Generator.toReal_realExperiment_pure, Generator.toReal_idealExperiment_pure,
        dens_filter_not_bool (fun z : BitString ℓ => rawTest (NisanWigderson.generator D f z)),
        dens_filter_not_bool rawTest]
      have h1 : (dens {z : BitString ℓ | rawTest (NisanWigderson.generator D f z) = true} : ℝ) =
          (dens (nwSeedAcceptSet D f C) : ℝ) := rfl
      have h2 : (dens {y : BitString m | rawTest y = true} : ℝ) = (circuitDens C : ℝ) := rfl
      linarith
  obtain ⟨test, htest_comp, hadv⟩ := hchoose
  have hgood := div_two_mul_le_dens_goodTrials D f test hm hε₀ hadv
  refine ⟨test, htest_comp, hgood, fun t =>
    (complexity_trialGuess_le D f test t).trans (by omega), fun p q hq hpq => ?_⟩
  have hle : (p : ℝ) / q ≤ (dens (goodTrials D f test (1 / 2 + ε / (2 * m))) : ℝ) :=
    hpq.trans hgood
  have : NeZero m := ⟨hm.ne'⟩
  have hcardpos : (0 : ℝ) < Fintype.card (Trial ℓ m) := by exact_mod_cast Fintype.card_pos
  rw [nnratCast_dens, div_le_div_iff₀ (by exact_mod_cast hq) hcardpos] at hle
  have hnat : p * Fintype.card (Trial ℓ m) ≤
      q * #(goodTrials D f test (1 / 2 + ε / (2 * m))) := by
    exact_mod_cast (by linarith : (p : ℝ) * Fintype.card (Trial ℓ m) ≤
      q * #(goodTrials D f test (1 / 2 + ε / (2 * m))))
  exact SurjScaleWitness.nonempty_of_card_mul_le (by simpa only [card_univ] using hnat)

/-- **`APX_1` certified Nisan–Wigderson PRG soundness inequality.** If `cSeed` and `cUnif` certify
the PRG seed acceptance density and uniform acceptance density of `C` at common denominator `q`,
then the certified estimates themselves satisfy `|p₁ / q - p₂ / q| < ε + (e₁ + e₂) / q`. -/
theorem apx1_nw_prg_cert_soundness (D : Design ℓ n a m) {f : BooleanFunction n} {s : ℕ} {ε : ℝ}
    (hf : IsAverageCaseHard f s) (C : Circuit Boolean.signature m 1)
    (hs : C.size + 1 + m * (2 ^ a * (2 * a + 3) + 1) + 1 ≤ s) (hm : (m : ℝ) < ε * s)
    {p₁ p₂ q e₁ e₂ : ℕ} (cSeed : ApproxDensCert (nwSeedAcceptSet D f C) p₁ q e₁)
    (cUnif : ApproxDensCert (circuitAcceptSet C) p₂ q e₂) :
    |(p₁ : ℝ) / q - (p₂ : ℝ) / q| < ε + (e₁ + e₂ : ℝ) / q := by
  have hsound := nw_circuit_prg_soundness_lt D hf C hs hm
  have hcomp := ApproxDensCert.abs_est_sub_est_le cSeed cUnif
  have hcd : (dens (circuitAcceptSet C) : ℝ) = (circuitDens C : ℝ) := rfl
  rw [hcd] at hcomp
  linarith

/-- An `APX_1` approximate density certificate on the Nisan–Wigderson seed acceptance set directly
certifies the uniform acceptance density of `C` up to `ε + e / q`. -/
theorem apx1_nw_seed_cert_bounds_uniform_dens (D : Design ℓ n a m) {f : BooleanFunction n} {s : ℕ}
    {ε : ℝ} (hf : IsAverageCaseHard f s) (C : Circuit Boolean.signature m 1)
    (hs : C.size + 1 + m * (2 ^ a * (2 * a + 3) + 1) + 1 ≤ s) (hm : (m : ℝ) < ε * s)
    {p q e : ℕ} (cSeed : ApproxDensCert (nwSeedAcceptSet D f C) p q e) :
    |(circuitDens C : ℝ) - (p : ℝ) / q| < ε + (e : ℝ) / q := by
  have hsound := nw_circuit_prg_soundness_lt D hf C hs hm
  have hcert := cSeed.abs_dens_sub_le
  have htri : |(circuitDens C : ℝ) - (p : ℝ) / q| ≤
      |(circuitDens C : ℝ) - (dens (nwSeedAcceptSet D f C) : ℝ)| +
        |(dens (nwSeedAcceptSet D f C) : ℝ) - (p : ℝ) / q| :=
    abs_sub_le _ _ _
  rw [abs_sub_comm (circuitDens C : ℝ) (dens (nwSeedAcceptSet D f C) : ℝ)] at htri
  linarith

/-- End-to-end affine-hash certification of Nisan–Wigderson PRG soundness: for any precision
`k ≠ 0`, both the uniform and PRG acceptance densities have `APX_1` certificates of error `1 / k`
whose estimates agree to within `ε + 2 / k`. -/
theorem apx1_nw_exists_certified_soundness (D : Design ℓ n a m) {f : BooleanFunction n} {s k : ℕ}
    {ε : ℝ} (hk : k ≠ 0) (hf : IsAverageCaseHard f s) (C : Circuit Boolean.signature m 1)
    (hs : C.size + 1 + m * (2 ^ a * (2 * a + 3) + 1) + 1 ≤ s) (hm : (m : ℝ) < ε * s) :
    ∃ (E₁ E₂ : ℕ),
      Nonempty (ApproxDensCert (nwSeedAcceptSet D f C) (k * E₁) (k * 2 ^ ℓ) (2 ^ ℓ)) ∧
      Nonempty (ApproxDensCert (circuitAcceptSet C) (k * E₂) (k * 2 ^ m) (2 ^ m)) ∧
      |(E₁ : ℝ) / 2 ^ ℓ - (E₂ : ℝ) / 2 ^ m| < ε + 2 / k := by
  obtain ⟨E₂, hc₂, herr₂⟩ := exists_affineHash_approxDensCert_circuit hk C
  obtain ⟨Cseed, hCseed⟩ := Interpretation.IsComplete.exists_computes_single
    (I := Boolean.interpretation) fun z : BitString ℓ =>
      C.eval Boolean.interpretation (NisanWigderson.generator D f z) 0
  have hset : circuitAcceptSet Cseed = nwSeedAcceptSet D f C := by
    ext z
    simp only [circuitAcceptSet, funcAcceptSet, nwSeedAcceptSet, nwSeedAcceptSetFunc, mem_filter,
      mem_univ, true_and]
    have h0 := congrFun (hCseed z) 0
    simpa only [single_apply] using iff_of_eq (congrArg (· = true) h0)
  obtain ⟨E₁, hc₁, herr₁⟩ := exists_affineHash_approxDensCert_circuit hk Cseed
  rw [hset] at hc₁
  have hdens₁ : (circuitDens Cseed : ℝ) = (dens (nwSeedAcceptSet D f C) : ℝ) := by
    simp [circuitDens, hset]
  rw [hdens₁] at herr₁
  have hsound := nw_circuit_prg_soundness_lt D hf C hs hm
  have htri : |(E₁ : ℝ) / 2 ^ ℓ - (E₂ : ℝ) / 2 ^ m| ≤
      |(E₁ : ℝ) / 2 ^ ℓ - (dens (nwSeedAcceptSet D f C) : ℝ)| +
        |(dens (nwSeedAcceptSet D f C) : ℝ) - (circuitDens C : ℝ)| +
        |(circuitDens C : ℝ) - (E₂ : ℝ) / 2 ^ m| := by
    calc |(E₁ : ℝ) / 2 ^ ℓ - (E₂ : ℝ) / 2 ^ m|
        ≤ |(E₁ : ℝ) / 2 ^ ℓ - (dens (nwSeedAcceptSet D f C) : ℝ)| +
            |(dens (nwSeedAcceptSet D f C) : ℝ) - (E₂ : ℝ) / 2 ^ m| := abs_sub_le _ _ _
      _ ≤ |(E₁ : ℝ) / 2 ^ ℓ - (dens (nwSeedAcceptSet D f C) : ℝ)| +
            (|(dens (nwSeedAcceptSet D f C) : ℝ) - (circuitDens C : ℝ)| +
              |(circuitDens C : ℝ) - (E₂ : ℝ) / 2 ^ m|) :=
          add_le_add le_rfl (abs_sub_le _ _ _)
      _ = _ := by ring
  rw [abs_sub_comm ((E₁ : ℝ) / 2 ^ ℓ) (dens (nwSeedAcceptSet D f C) : ℝ)] at htri
  have h2k : (1 : ℝ) / k + 1 / k = 2 / k := by ring
  refine ⟨E₁, E₂, hc₁, hc₂, ?_⟩
  linarith

/-! ### Bounded-error (`BPP`) derandomization witnessed by Nisan–Wigderson soundness -/

/-- The deterministic majority-over-seeds decider built from a Nisan–Wigderson generator and a
verifier function `F : BooleanFunction (r + m)` taking an `r`-bit input and `m` random bits. -/
@[expose] def nwSeedMajority {r : ℕ} (D : Design ℓ n a m) (f : BooleanFunction n)
    (F : BooleanFunction (r + m)) (x : BitString r) : Bool :=
  decide
    (2 ^ ℓ < 2 * #{z : BitString ℓ | F (Fin.append x (NisanWigderson.generator D f z)) = true})

/-- General gap derandomization (yes-instances): if `test` accepts at least a `1 / 2 + γ` fraction
of uniform `m`-bit strings and the NW generator fools `test` within `γ`, then strictly more than
half of all `2 ^ ℓ` NW seeds are accepted. -/
theorem nw_gap_derandomizes_true (D : Design ℓ n a m) {f : BooleanFunction n} {s S : ℕ} {γ : ℝ}
    (hf : IsAverageCaseHard f s) (hs : S + 1 + m * (2 ^ a * (2 * a + 3) + 1) + 1 ≤ s)
    (hm : (m : ℝ) < γ * s) (test : BooleanFunction m)
    (htest : complexity Boolean.interpretation (single test) ≤ S)
    (hyes : 1 / 2 + γ ≤ (dens (funcAcceptSet test) : ℝ)) :
    2 ^ ℓ < 2 * #(nwSeedAcceptSetFunc D f test) := by
  have hgap := abs_card_div_sub_card_div_lt D hf hs hm test htest
  have h1 : (dens (funcAcceptSet test) : ℝ) - (dens (nwSeedAcceptSetFunc D f test) : ℝ) < γ := by
    have h := (abs_sub_lt_iff.mp hgap).2
    simpa only [nwSeedAcceptSetFunc, funcAcceptSet, nnratCast_dens, BitString.card, Nat.cast_pow,
      Nat.cast_ofNat] using h
  have hhalf : (1 / 2 : ℝ) < (dens (nwSeedAcceptSetFunc D f test) : ℝ) := by linarith
  rw [nnratCast_dens, BitString.card, Nat.cast_pow, Nat.cast_ofNat,
    div_lt_div_iff₀ (by norm_num) (by positivity)] at hhalf
  exact_mod_cast (by linarith : (2 : ℝ) ^ ℓ < 2 * #(nwSeedAcceptSetFunc D f test))

/-- General gap derandomization (no-instances): if `test` accepts at most a `1 / 2 - γ` fraction of
uniform `m`-bit strings and the NW generator fools `test` within `γ`, then strictly fewer than half
of all `2 ^ ℓ` NW seeds are accepted. -/
theorem nw_gap_derandomizes_false (D : Design ℓ n a m) {f : BooleanFunction n} {s S : ℕ} {γ : ℝ}
    (hf : IsAverageCaseHard f s) (hs : S + 1 + m * (2 ^ a * (2 * a + 3) + 1) + 1 ≤ s)
    (hm : (m : ℝ) < γ * s) (test : BooleanFunction m)
    (htest : complexity Boolean.interpretation (single test) ≤ S)
    (hno : (dens (funcAcceptSet test) : ℝ) ≤ 1 / 2 - γ) :
    2 * #(nwSeedAcceptSetFunc D f test) < 2 ^ ℓ := by
  have hgap := abs_card_div_sub_card_div_lt D hf hs hm test htest
  have h1 : (dens (nwSeedAcceptSetFunc D f test) : ℝ) - (dens (funcAcceptSet test) : ℝ) < γ := by
    have h := (abs_sub_lt_iff.mp hgap).1
    simpa only [nwSeedAcceptSetFunc, funcAcceptSet, nnratCast_dens, BitString.card, Nat.cast_pow,
      Nat.cast_ofNat] using h
  have hhalf : (dens (nwSeedAcceptSetFunc D f test) : ℝ) < 1 / 2 := by linarith
  rw [nnratCast_dens, BitString.card, Nat.cast_pow, Nat.cast_ofNat,
    div_lt_div_iff₀ (by positivity) (by norm_num)] at hhalf
  exact_mod_cast (by linarith : 2 * (#(nwSeedAcceptSetFunc D f test) : ℝ) < 2 ^ ℓ)

/-- Hardwiring the input `x` of a verifier circuit `V : Circuit signature (r + m) 1` costs at most
two additional De Morgan gates. -/
private theorem complexity_hardwired_verifier_le {r : ℕ}
    (V : Circuit Boolean.signature (r + m) 1) (x : BitString r) :
    complexity Boolean.interpretation
        (single fun y : BitString m => V.eval Boolean.interpretation (Fin.append x y) 0) ≤
      V.size + 2 := by
  let F : BooleanFunction (r + m) := fun z => V.eval Boolean.interpretation z 0
  have hF : complexity Boolean.interpretation (single F) ≤ V.size :=
    complexity_le_of_computes V fun z => funext fun i => by
      simp [F, Subsingleton.elim i 0]
  have heq : (fun y : BitString m => F (Fin.append x y)) =
      fun y => F (substitute (prependInputs x) y) := by
    funext y
    rw [substitute_prependInputs]
  rw [show (fun y : BitString m => V.eval Boolean.interpretation (Fin.append x y) 0) =
      fun y => F (Fin.append x y) from rfl, heq]
  exact (complexity_substitute_le (prependInputs x) F).trans (Nat.add_le_add_right hF 2)

/-- **`BPP` circuit derandomization via Nisan–Wigderson seed majority.** Given a verifier circuit
`V` on `r + m` bits and an average-case hard function `f` for size `s` with
`V.size + 3 + m * (2 ^ a * (2 * a + 3) + 1) + 1 ≤ s` and `6 * m < s`, the deterministic seed
majority `nwSeedMajority` outputs the exact bounded-error decision on every input `x`. -/
theorem nw_circuit_derandomizes_bpp {r : ℕ} (D : Design ℓ n a m) {f : BooleanFunction n} {s : ℕ}
    (hf : IsAverageCaseHard f s) (V : Circuit Boolean.signature (r + m) 1)
    (hs : V.size + 3 + m * (2 ^ a * (2 * a + 3) + 1) + 1 ≤ s) (hm : 6 * m < s)
    (x : BitString r) :
    (2 / 3 ≤ (dens {y : BitString m |
        V.eval Boolean.interpretation (Fin.append x y) 0 = true} : ℝ) →
      nwSeedMajority D f (fun z => V.eval Boolean.interpretation z 0) x = true) ∧
    ((dens {y : BitString m |
        V.eval Boolean.interpretation (Fin.append x y) 0 = true} : ℝ) ≤ 1 / 3 →
      nwSeedMajority D f (fun z => V.eval Boolean.interpretation z 0) x = false) := by
  have hmR : (m : ℝ) < (1 / 6 : ℝ) * s := by
    have : (6 * m : ℝ) < s := by exact_mod_cast hm
    linarith
  let test : BooleanFunction m := fun y => V.eval Boolean.interpretation (Fin.append x y) 0
  have htest := complexity_hardwired_verifier_le V x
  refine ⟨fun hyes => ?_, fun hno => ?_⟩
  · have hgt := nw_gap_derandomizes_true D hf (S := V.size + 2) (γ := 1 / 6) (by omega) hmR test
      htest (by simpa only [funcAcceptSet] using (by linarith : 1 / 2 + 1 / 6 ≤
        (dens {y : BitString m | V.eval Boolean.interpretation (Fin.append x y) 0 = true} : ℝ)))
    simpa only [nwSeedMajority, nwSeedAcceptSetFunc, decide_eq_true_eq] using hgt
  · have hlt := nw_gap_derandomizes_false D hf (S := V.size + 2) (γ := 1 / 6) (by omega) hmR test
      htest (by simpa only [funcAcceptSet] using (by linarith :
        (dens {y : BitString m | V.eval Boolean.interpretation (Fin.append x y) 0 = true} : ℝ) ≤
          1 / 2 - 1 / 6))
    rw [nwSeedMajority, decide_eq_false_iff_not]
    have : 2 * #{z : BitString ℓ |
        V.eval Boolean.interpretation (Fin.append x (NisanWigderson.generator D f z)) 0 = true} <
        2 ^ ℓ := hlt
    omega

/-- **`APX_1`-certified `BPP` derandomization.** Instead of counting all `2 ^ ℓ` seeds exactly,
any `APX_1` approximate density certificate `cSeed` on the NW seed acceptance set whose error
`e / q` satisfies `ε + e / q ≤ 1 / 6` certifies the exact `BPP` answer via the threshold test
`decide (q < 2 * p)`. -/
theorem apx1_cert_nw_derandomizes_bpp {r : ℕ} (D : Design ℓ n a m) {f : BooleanFunction n}
    {s p q e : ℕ} {ε : ℝ} (hf : IsAverageCaseHard f s)
    (V : Circuit Boolean.signature (r + m) 1)
    (hs : V.size + 3 + m * (2 ^ a * (2 * a + 3) + 1) + 1 ≤ s) (hm : (m : ℝ) < ε * s)
    (x : BitString r)
    (cSeed : ApproxDensCert
      (nwSeedAcceptSetFunc D f fun y => V.eval Boolean.interpretation (Fin.append x y) 0) p q e)
    (herr : ε + (e : ℝ) / q ≤ 1 / 6) :
    (2 / 3 ≤ (dens {y : BitString m |
        V.eval Boolean.interpretation (Fin.append x y) 0 = true} : ℝ) →
      decide (q < 2 * p) = true) ∧
    ((dens {y : BitString m |
        V.eval Boolean.interpretation (Fin.append x y) 0 = true} : ℝ) ≤ 1 / 3 →
      decide (q < 2 * p) = false) := by
  let test : BooleanFunction m := fun y => V.eval Boolean.interpretation (Fin.append x y) 0
  have htest := complexity_hardwired_verifier_le V x
  have hgap := abs_card_div_sub_card_div_lt D hf (S := V.size + 2) (by omega) hm test htest
  have hgap' : |(dens (nwSeedAcceptSetFunc D f test) : ℝ) -
      (dens (funcAcceptSet test) : ℝ)| < ε := by
    simpa only [nwSeedAcceptSetFunc, funcAcceptSet, nnratCast_dens, BitString.card, Nat.cast_pow,
      Nat.cast_ofNat] using hgap
  have hq : (0 : ℝ) < q := by exact_mod_cast cSeed.pos_den
  refine ⟨fun hyes => ?_, fun hno => ?_⟩
  · have hseed : 2 / 3 - ε < (dens (nwSeedAcceptSetFunc D f test) : ℝ) := by
      have h := (abs_sub_lt_iff.mp hgap').2
      have hyes' : 2 / 3 ≤ (dens (funcAcceptSet test) : ℝ) := hyes
      linarith
    have hu := cSeed.dens_le
    have hhalf : (1 / 2 : ℝ) < (p : ℝ) / q := by linarith
    rw [div_lt_div_iff₀ (by norm_num) hq] at hhalf
    rw [decide_eq_true_eq]
    exact_mod_cast (by linarith : (q : ℝ) < 2 * p)
  · have hseed : (dens (nwSeedAcceptSetFunc D f test) : ℝ) < 1 / 3 + ε := by
      have h := (abs_sub_lt_iff.mp hgap').1
      have hno' : (dens (funcAcceptSet test) : ℝ) ≤ 1 / 3 := hno
      linarith
    have hl := cSeed.le_dens
    have hhalf : (p : ℝ) / q < 1 / 2 := by linarith
    rw [div_lt_div_iff₀ hq (by norm_num)] at hhalf
    rw [decide_eq_false_iff_not]
    have hlt : 2 * p < q := by exact_mod_cast (by linarith : 2 * (p : ℝ) < q)
    omega

/-- **Bridge to `Cslib.Complexity.BoundedErrorAt` and `seedDecider`.** For any verifier `V`
satisfying `BoundedErrorAt enc poly V x ans`, if the fixed-instance verifier has De Morgan
complexity at most `S`, `f` is average-case hard for
`s ≥ S + 1 + m * (2 ^ a * (2 * a + 3) + 1) + 1`, and `12 * m < s`, then:
1. the seed-enumeration decider `seedDecider` driven by the Nisan–Wigderson generator outputs
   `ans`, and
2. any `APX_1` approximate density certificate `ApproxDensCert` for the NW seed acceptance set with
   error `e / q ≤ 1 / 12` outputs `ans` via `decide (q < 2 * p)`. -/
theorem apx1_nw_boundedErrorAt_soundness {α : Type} (enc : α ↪ List Bool) (poly : Polynomial ℕ)
    (V : α × List Bool → Bool) (x : α) (ans : Bool)
    (hans : BoundedErrorAt enc poly V x ans)
    (D : Design ℓ n a (poly.eval (enc x).length)) {f : BooleanFunction n} {s S : ℕ}
    (hf : IsAverageCaseHard f s)
    (htest : complexity Boolean.interpretation
      (single fun r : BitString (poly.eval (enc x).length) => V (x, List.ofFn r)) ≤ S)
    (hs : S + 1 + poly.eval (enc x).length * (2 ^ a * (2 * a + 3) + 1) + 1 ≤ s)
    (hm : 12 * poly.eval (enc x).length < s) :
    seedDecider V
      (fun _ z => List.ofFn (NisanWigderson.generator D f (fun i => z.getD i.1 false)))
      (fun _ => ℓ) x = ans ∧
    ∀ {p q e : ℕ},
      ApproxDensCert (nwSeedAcceptSetFunc D f fun r => V (x, List.ofFn r)) p q e →
      (e : ℝ) / q ≤ 1 / 12 → decide (q < 2 * p) = ans := by
  let test : BooleanFunction (poly.eval (enc x).length) := fun r => V (x, List.ofFn r)
  have hm12 : ((poly.eval (enc x).length : ℕ) : ℝ) < (1 / 12 : ℝ) * s := by
    have : (12 * poly.eval (enc x).length : ℝ) < s := by exact_mod_cast hm
    linarith
  have hgap12 := abs_card_div_sub_card_div_lt D hf hs hm12 test htest
  have hgap6 : |(#{z : BitString ℓ |
        V (x, List.ofFn (NisanWigderson.generator D f
          (fun i => (List.ofFn z).getD i.1 false))) = true} : ℝ) / 2 ^ ℓ -
      (acceptCount V x (poly.eval (enc x).length) : ℝ) / 2 ^ (poly.eval (enc x).length)| <
      1 / 6 := by
    have hfilt : #{z : BitString ℓ |
        V (x, List.ofFn (NisanWigderson.generator D f
          (fun i => (List.ofFn z).getD i.1 false))) = true} =
        #{z : BitString ℓ | test (NisanWigderson.generator D f z) = true} := by
      refine congrArg card (filter_congr fun z _ => ?_)
      have hz : (fun i : Fin ℓ => (List.ofFn z).getD i.1 false) = z := by
        funext i
        simp [List.getD_eq_getElem?_getD, i.isLt]
      rw [hz]
    have hacc : acceptCount V x (poly.eval (enc x).length) =
        #{r : BitString (poly.eval (enc x).length) | test r = true} := rfl
    rw [hfilt, hacc]
    linarith
  refine ⟨seedDecider_eq_of_boundedError
      (fun h => boundedErrorAt_true_iff.mp (h ▸ hans))
      (fun h => boundedErrorAt_false_iff.mp (h ▸ hans)) _ _ hgap6, ?_⟩
  intro p q e cSeed herr
  have hq : (0 : ℝ) < q := by exact_mod_cast cSeed.pos_den
  have hgap' : |(dens (nwSeedAcceptSetFunc D f test) : ℝ) - (dens (funcAcceptSet test) : ℝ)| <
      1 / 12 := by
    simpa only [nwSeedAcceptSetFunc, funcAcceptSet, nnratCast_dens, BitString.card, Nat.cast_pow,
      Nat.cast_ofNat] using hgap12
  cases ans
  · have hno : 3 * acceptCount V x (poly.eval (enc x).length) ≤ 2 ^ poly.eval (enc x).length :=
      boundedErrorAt_false_iff.mp hans
    have hnoD : (dens (funcAcceptSet test) : ℝ) ≤ 1 / 3 := by
      rw [nnratCast_dens, BitString.card, Nat.cast_pow, Nat.cast_ofNat,
        div_le_div_iff₀ (by positivity) (by norm_num)]
      have hR : (3 : ℝ) * #(funcAcceptSet test) ≤ 2 ^ poly.eval (enc x).length := by
        exact_mod_cast hno
      linarith
    have hseed : (dens (nwSeedAcceptSetFunc D f test) : ℝ) < 1 / 3 + 1 / 12 := by
      have h := (abs_sub_lt_iff.mp hgap').1
      linarith
    have hl : (p : ℝ) / q - (e : ℝ) / q ≤ (dens (nwSeedAcceptSetFunc D f test) : ℝ) :=
      cSeed.le_dens
    have hhalf : (p : ℝ) / q < 1 / 2 := by linarith
    rw [div_lt_div_iff₀ hq (by norm_num)] at hhalf
    rw [decide_eq_false_iff_not]
    have hlt : 2 * p < q := by exact_mod_cast (by linarith : 2 * (p : ℝ) < q)
    omega
  · have hyes : 2 * 2 ^ poly.eval (enc x).length ≤ 3 * acceptCount V x (poly.eval (enc x).length) :=
      boundedErrorAt_true_iff.mp hans
    have hyesD : 2 / 3 ≤ (dens (funcAcceptSet test) : ℝ) := by
      rw [nnratCast_dens, BitString.card, Nat.cast_pow, Nat.cast_ofNat,
        div_le_div_iff₀ (by norm_num) (by positivity)]
      have hR : (2 : ℝ) * 2 ^ poly.eval (enc x).length ≤ 3 * #(funcAcceptSet test) := by
        exact_mod_cast hyes
      linarith
    have hseed : 2 / 3 - 1 / 12 < (dens (nwSeedAcceptSetFunc D f test) : ℝ) := by
      have h := (abs_sub_lt_iff.mp hgap').2
      linarith
    have hu : (dens (nwSeedAcceptSetFunc D f test) : ℝ) ≤ (p : ℝ) / q + (e : ℝ) / q :=
      cSeed.dens_le
    have hhalf : (1 / 2 : ℝ) < (p : ℝ) / q := by linarith
    rw [div_lt_div_iff₀ (by norm_num) hq] at hhalf
    rw [decide_eq_true_eq]
    exact_mod_cast (by linarith : (q : ℝ) < 2 * p)

/-- **Existence of a polynomial-seed Nisan–Wigderson design witnessing `BPP` circuit
derandomization.** Given an average-case hard function `f` on `n` bits and design degree `k` with
`m ≤ (n + 1) ^ k`, there exists a `(4 * n ^ 2, n, k - 1)`-design with `m` blocks whose NW generator
derandomizes every bounded-error circuit verifier of size at most `S`. -/
theorem exists_nw_design_and_bpp_derandomization_of_isAverageCaseHard {r n k m s S : ℕ}
    {f : BooleanFunction n} (hf : IsAverageCaseHard f s) (hmk : m ≤ (n + 1) ^ k)
    (hs : S + 3 + m * (2 ^ (k - 1) * (2 * (k - 1) + 3) + 1) + 1 ≤ s) (hm : 6 * m < s) :
    ∃ D : Design (4 * n ^ 2) n (k - 1) m,
      ∀ (V : Circuit Boolean.signature (r + m) 1), V.size ≤ S → ∀ x : BitString r,
        (2 / 3 ≤ (dens {y : BitString m |
            V.eval Boolean.interpretation (Fin.append x y) 0 = true} : ℝ) →
          nwSeedMajority D f (fun z => V.eval Boolean.interpretation z 0) x = true) ∧
        ((dens {y : BitString m |
            V.eval Boolean.interpretation (Fin.append x y) 0 = true} : ℝ) ≤ 1 / 3 →
          nwSeedMajority D f (fun z => V.eval Boolean.interpretation z 0) x = false) := by
  obtain ⟨D₀⟩ := Design.nonempty_four_mul_sq n k
  let D : Design (4 * n ^ 2) n (k - 1) m := D₀.castLE le_rfl le_rfl le_rfl hmk
  exact ⟨D, fun V hV x => nw_circuit_derandomizes_bpp D hf V (by omega) hm x⟩

end NisanWigdersonAPX1

/-! ### : Concrete non-vacuity witnesses -/

section NonVacuity

/-- Concrete non-vacuity of `dWPHP` and binary-tree stretch amplification: duplicating a single bit
misses at least half of `BitString 2` (specifically `(true, false)`), and its depth-2 binary-tree
stretch misses at least `7 / 8` of `BitString 4`. -/
theorem nonvacuity_dwphp_treeStretch :
    ∃ g : BitString 1 → BitString 2,
      1 / 2 ≤ (dens (missedRange g) : ℝ) ∧
      (∃ y : BitString 2, ∀ x : BitString 1, g x ≠ y) ∧
      7 / 8 ≤ (dens (missedRange (treeStretch g 2)) : ℝ) := by
  let g : BitString 1 → BitString 2 := fun x _ => x 0
  refine ⟨g, dwphp_bitString_half_le_dens_missedRange (by omega) g,
    ⟨fun i => decide (i.1 = 0), fun x h => ?_⟩, ?_⟩
  · have h0 : x 0 = true := congrFun h 0
    have h1 : x 0 = false := congrFun h 1
    rw [h0] at h1
    exact Bool.noConfusion h1
  · have h := dwphp_treeStretch_dens (n := 1) (d := 2) g
    norm_num at h
    exact h

/-- Explicit 1-gate De Morgan circuit computing binary conjunction `x 0 && x 1`. -/
private def andCircuit : Circuit Boolean.signature 2 1 where
  size := 1
  program := Program.gate Program.empty ⟨.and, ![Wire.input 0, Wire.input 1]⟩
  outputs := fun _ => Wire.gate 0

private theorem eval_andCircuit (x : BitString 2) :
    andCircuit.eval Boolean.interpretation x 0 = (x 0 && x 1) :=
  rfl

/-- Concrete non-vacuity of `ApproxDensCert` on an explicit 1-gate De Morgan circuit: binary
conjunction on 2 bits accepts one of four inputs, carries an exact `ApproxDensCert` at ratio
`1 / 4` with zero error, and has an affine-hash `APX_1` density certificate at precision `1 / 2`.
-/
theorem nonvacuity_circuit_approxDensCert :
    ∃ C : Circuit Boolean.signature 2 1,
      C.size = 1 ∧
      Nonempty (ApproxDensCert (circuitAcceptSet C) 1 4 0) ∧
      (circuitDens C : ℝ) = 1 / 4 ∧
      ∃ E : ℕ,
        Nonempty (ApproxDensCert (circuitAcceptSet C) (2 * E) (2 * 2 ^ 2) (2 ^ 2)) ∧
          |(circuitDens C : ℝ) - (E : ℝ) / 2 ^ 2| ≤ 1 / 2 := by
  have hset : circuitAcceptSet andCircuit = {fun _ => true} := by
    ext x
    simp only [circuitAcceptSet, funcAcceptSet, mem_filter, mem_univ, true_and, mem_singleton,
      eval_andCircuit, Bool.and_eq_true]
    constructor
    · rintro ⟨h0, h1⟩
      funext i
      fin_cases i
      · exact h0
      · exact h1
    · intro hx
      subst hx
      exact ⟨rfl, rfl⟩
  have hcard : #(circuitAcceptSet andCircuit) = 1 := by rw [hset, card_singleton]
  have hcert : Nonempty (ApproxDensCert (circuitAcceptSet andCircuit) 1 4 0) :=
    ApproxDensCert.nonempty_of_bounds (by norm_num)
      (by rw [hcard, BitString.card]; norm_num)
      (by rw [hcard, BitString.card]; norm_num)
  have hdens : (circuitDens andCircuit : ℝ) = 1 / 4 := by
    rw [circuitDens, nnratCast_dens, hcard, BitString.card]
    norm_num
  have hhash := exists_affineHash_approxDensCert_circuit (k := 2) (by norm_num) andCircuit
  refine ⟨andCircuit, rfl, hcert, hdens, ?_⟩
  simpa only [Nat.cast_ofNat] using hhash

/-- Explicit disjoint-block `(102, 51, 0)`-design with `2` blocks of `51` elements. -/
private def disjointDesign102 : Design 102 51 0 2 where
  block i :=
    if i = 0 then (univ : Finset (Fin 51)).map (Fin.castAddEmb 51)
    else (univ : Finset (Fin 51)).map (Fin.natAddEmb 51)
  card_block i := by
    fin_cases i
    · simp
    · simp
  card_inter_le {i j} hij := by
    have hdisj : ((univ : Finset (Fin 51)).map (Fin.castAddEmb 51)) ∩
        ((univ : Finset (Fin 51)).map (Fin.natAddEmb 51)) = ∅ := by
      ext k
      simp only [mem_inter, mem_map, mem_univ, true_and, notMem_empty, iff_false, not_and,
        not_exists]
      rintro ⟨a, ha⟩ b hb
      have hval := congrArg Fin.val (ha.trans hb.symm)
      simp only [Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simp [hdisj]
    · simp [inter_comm, hdisj]
    · exact (hij rfl).elim

/-- Explicit 4-gate De Morgan `BPP` verifier circuit on `1 + 2` inputs: on `(x, y)` it computes
`(y 0 && y 1) || (x 0 && (y 0 || y 1))`, which accepts `3 / 4 ≥ 2 / 3` of random strings when
`x 0 = true` and `1 / 4 ≤ 1 / 3` when `x 0 = false`. -/
private def bppVerifierCircuit : Circuit Boolean.signature (1 + 2) 1 where
  size := 4
  program :=
    let p0 : Program Boolean.signature (1 + 2) 0 := Program.empty
    let p1 := p0.gate ⟨.and, ![Wire.input 1, Wire.input 2]⟩
    let p2 := p1.gate ⟨.or, ![Wire.input 1, Wire.input 2]⟩
    let p3 := p2.gate ⟨.and, ![Wire.input 0, Wire.gate 1]⟩
    p3.gate ⟨.or, ![Wire.gate 0, Wire.gate 2]⟩
  outputs := fun _ => Wire.gate 3

private theorem eval_bppVerifierCircuit (x : BitString 1) (y : BitString 2) :
    bppVerifierCircuit.eval Boolean.interpretation (Fin.append x y) 0 =
      ((y 0 && y 1) || (x 0 && (y 0 || y 1))) := by
  have h0 : Fin.append x y (0 : Fin (1 + 2)) = x 0 := by
    simpa only [show Fin.castAdd 2 (0 : Fin 1) = (0 : Fin (1 + 2)) from rfl] using
      Fin.append_left x y (0 : Fin 1)
  have h1 : Fin.append x y (1 : Fin (1 + 2)) = y 0 := by
    simpa only [show Fin.natAdd 1 (0 : Fin 2) = (1 : Fin (1 + 2)) from rfl] using
      Fin.append_right x y (0 : Fin 2)
  have h2 : Fin.append x y (2 : Fin (1 + 2)) = y 1 := by
    simpa only [show Fin.natAdd 1 (1 : Fin 2) = (2 : Fin (1 + 2)) from rfl] using
      Fin.append_right x y (1 : Fin 2)
  change ((Fin.append x y 1 && Fin.append x y 2) ||
      (Fin.append x y 0 && (Fin.append x y 1 || Fin.append x y 2))) = _
  rw [h0, h1, h2]

/-- **Concrete end-to-end non-vacuity of Nisan–Wigderson PRG soundness and `APX_1` `BPP`
derandomization.** Using `parity 51` (proved average-case hard for size `25`), an explicit
`(102, 51, 0)`-design, a 1-gate distinguishing circuit, and a 4-gate nontrivial two-sided-error
`BPP` verifier (uniform acceptance density `3 / 4` on `true`, `1 / 4` on `false`):
1. `nw_circuit_prg_soundness_lt` holds with discrepancy `< 1 / 12`,
2. `nw_circuit_derandomizes_bpp` exactly recovers every 1-bit input `x`, and
3. `apx1_cert_nw_derandomizes_bpp` recovers `x 0` from any `APX_1` `ApproxDensCert` with error
   `≤ 1 / 12` on the NW seed acceptance set. -/
theorem nonvacuity_nw_soundness_and_apx1_derandomization :
    ∃ (D : Design 102 51 0 2) (C : Circuit Boolean.signature 2 1)
      (V : Circuit Boolean.signature (1 + 2) 1),
      C.size = 1 ∧ V.size = 4 ∧
      |(dens (nwSeedAcceptSet D (parity 51) C) : ℝ) - (circuitDens C : ℝ)| < 1 / 12 ∧
      (∀ x : BitString 1,
        (x 0 = true → (dens {y : BitString 2 |
            V.eval Boolean.interpretation (Fin.append x y) 0 = true} : ℝ) = 3 / 4) ∧
        (x 0 = false → (dens {y : BitString 2 |
            V.eval Boolean.interpretation (Fin.append x y) 0 = true} : ℝ) = 1 / 4)) ∧
      (∀ x : BitString 1,
        nwSeedMajority D (parity 51) (fun z => V.eval Boolean.interpretation z 0) x = x 0) ∧
      (∀ (x : BitString 1) {p q e : ℕ},
        ApproxDensCert
          (nwSeedAcceptSetFunc D (parity 51)
            fun y => V.eval Boolean.interpretation (Fin.append x y) 0) p q e →
        (e : ℝ) / q ≤ 1 / 12 → decide (q < 2 * p) = x 0) := by
  have hhard : IsAverageCaseHard (parity 51) 25 :=
    isAverageCaseHard_parity (by omega) (by omega)
  have hsound := nw_circuit_prg_soundness_lt disjointDesign102 hhard andCircuit
    (ε := 1 / 12) (by decide) (by norm_num)
  have hdens_true : ∀ x : BitString 1, x 0 = true →
      (dens {y : BitString 2 |
        bppVerifierCircuit.eval Boolean.interpretation (Fin.append x y) 0 = true} : ℝ) = 3 / 4 := by
    intro x hx
    have hset : ({y : BitString 2 |
        bppVerifierCircuit.eval Boolean.interpretation (Fin.append x y) 0 = true} : Finset _) =
        univ \ {fun _ => false} := by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_singleton,
        eval_bppVerifierCircuit, hx, Bool.true_and]
      constructor
      · intro hy hfalse
        subst hfalse
        simp at hy
      · intro hne
        by_contra hy
        apply hne
        funext i
        fin_cases i
        · cases h0 : y 0 <;> cases h1 : y 1 <;> simp_all
        · cases h0 : y 0 <;> cases h1 : y 1 <;> simp_all
    have hcard : #({y : BitString 2 |
        bppVerifierCircuit.eval Boolean.interpretation (Fin.append x y) 0 = true} : Finset _) =
        3 := by
      rw [hset, card_sdiff_of_subset (subset_univ _), card_univ, BitString.card, card_singleton]
      norm_num
    rw [nnratCast_dens, hcard, BitString.card]
    norm_num
  have hdens_false : ∀ x : BitString 1, x 0 = false →
      (dens {y : BitString 2 |
        bppVerifierCircuit.eval Boolean.interpretation (Fin.append x y) 0 = true} : ℝ) = 1 / 4 := by
    intro x hx
    have hset : ({y : BitString 2 |
        bppVerifierCircuit.eval Boolean.interpretation (Fin.append x y) 0 = true} : Finset _) =
        {fun _ => true} := by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_singleton, eval_bppVerifierCircuit, hx,
        Bool.false_and, Bool.or_false, Bool.and_eq_true]
      constructor
      · rintro ⟨h0, h1⟩
        funext i
        fin_cases i
        · exact h0
        · exact h1
      · intro htrue
        subst htrue
        exact ⟨rfl, rfl⟩
    have hcard : #({y : BitString 2 |
        bppVerifierCircuit.eval Boolean.interpretation (Fin.append x y) 0 = true} : Finset _) =
        1 := by
      rw [hset, card_singleton]
    rw [nnratCast_dens, hcard, BitString.card]
    norm_num
  refine ⟨disjointDesign102, andCircuit, bppVerifierCircuit, rfl, rfl, hsound,
    fun x => ⟨hdens_true x, hdens_false x⟩, fun x => ?_, fun x p q e cSeed herr => ?_⟩
  · have hder := nw_circuit_derandomizes_bpp disjointDesign102 hhard bppVerifierCircuit
      (by decide) (by omega) x
    cases hx : x 0
    · exact hder.2 (by rw [hdens_false x hx]; norm_num)
    · exact hder.1 (by rw [hdens_true x hx]; norm_num)
  · have hder := apx1_cert_nw_derandomizes_bpp disjointDesign102 hhard bppVerifierCircuit
      (ε := 1 / 12) (by decide) (by norm_num) x cSeed (by linarith)
    cases hx : x 0
    · exact hder.2 (by rw [hdens_false x hx]; norm_num)
    · exact hder.1 (by rw [hdens_true x hx]; norm_num)

end NonVacuity

end Cslib.Logic.BoundedArithmetic
