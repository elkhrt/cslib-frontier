/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
public import CslibFrontier.Computability.Circuit.Boolean.KarchmerWigderson
public import CslibFrontier.Computability.Circuit.Boolean.KhrapchenkoDepth
public import CslibFrontier.Computability.Circuit.Boolean.XorLemma
public import CslibFrontier.Computability.Circuit.Monotone.KarchmerWigderson
public import CslibFrontier.Computability.Communication.Operations
public import CslibFrontier.Computability.Communication.Rectangle
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import CslibFrontier.Foundations.Data.ENat.IInf
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Circuit.Boolean.Spira
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Karchmer–Wigderson Games, Universal Relation, and Additive Composition Bounds

This module develops the communication-theoretic foundation for Karchmer–Wigderson games,
block composition of Boolean functions, the universal search relation, and unconditional
additive composition lower bounds.

## Main definitions

* `Cslib.Communication.KRW.IsNonConstant`: non-constancy of a Boolean function.
* `Cslib.Communication.KRW.PromiseRel`: promise-guarded two-party search relation.
* `Cslib.Communication.KRW.minLeaves`: minimum leaf count of a protocol solving a relation.
* `Cslib.Communication.KRW.kwComplexity`, `Cslib.Communication.KRW.monoKWComplexity`,
  `Cslib.Communication.KRW.kwMinLeaves`: Karchmer–Wigderson communication depth and leaf counts.
* `Cslib.Communication.KRW.blockCompose`, `Cslib.Communication.KRW.iterBlockCompose`: block
  composition `f ⋄ g` and iterated self-composition `g^{⋄ t}` of Boolean functions.
* `Cslib.Communication.KRW.UnivRel`, `Cslib.Communication.KRW.UnivCompRel`,
  `Cslib.Communication.KRW.UnivComp`: the universal relation `U_m` and its compositions
  `U_m ⋄ R` and `U_m ⋄ U_k`.
* `Cslib.Communication.KRW.univCompMatrix`: the Kronecker off-diagonal involution matrix
  `(J_{2^m} + I_{2^m}) ⊗ (J_{2^k} + I_{2^k})^{⊗ m}` over `ZMod 2`.

## Main results

* `Cslib.Communication.KRW.protocol_rebalance`,
  `Cslib.Communication.KRW.ecomplexity_le_four_mul_clog_minLeaves`: deterministic protocol tree
  rebalancing (`2 ^ depth ≤ leafCount ^ 4`).
* `Cslib.Communication.KRW.kwComplexity_eq_formulaDepth`,
  `Cslib.Communication.KRW.monoKWComplexity_eq_eformulaDepth`,
  `Cslib.Communication.KRW.kwMinLeaves_eq_formulaSize`: Karchmer–Wigderson characterizations of
  De Morgan formula depth, monotone formula depth, and De Morgan formula leaf size.
* `Cslib.Communication.KRW.formulaDepth_blockCompose_le`,
  `Cslib.Communication.KRW.formulaSize_blockCompose_le`,
  `Cslib.Communication.KRW.eformulaDepth_blockCompose_le`: upper bounds under block composition.
* `Cslib.Communication.KRW.minLeaves_univRel_gt`,
  `Cslib.Communication.KRW.ecomplexity_univRel_ge`,
  `Cslib.Communication.KRW.ecomplexity_univRel_le_iter`: tight lower and upper bounds for `U_m`.
* `Cslib.Communication.KRW.card_le_of_inv_factor`,
  `Cslib.Communication.KRW.card_le_of_sum_factor`: involution matrix factorization rank bounds
  over `ZMod 2`.
* `Cslib.Communication.KRW.minLeaves_univComp_lb`,
  `Cslib.Communication.KRW.ecomplexity_univComp_tight`: unconditional tight additive
  communication lower and upper bounds for `U_m ⋄ U_k`.
* `Cslib.Communication.KRW.formulaDepth_blockCompose_parity_two_pow`,
  `Cslib.Communication.KRW.khrapchenko_blockCompose_parity`,
  `Cslib.Communication.KRW.formulaSize_blockCompose_threshold_parity_ge`,
  `Cslib.Communication.KRW.formulaSize_blockCompose_parity_left_ge`: unconditional XOR/parity
  gadget composition lower bounds.
-/

@[expose] public section

namespace Cslib.Communication.KRW

open Cslib Cslib.Communication Cslib.Circuits
open scoped Matrix

/-! ### Non-constancy and Promise Search Relations -/

/-- A Boolean function is non-constant if it takes two distinct values. -/
def IsNonConstant {n : ℕ} (f : BooleanFunction n) : Prop :=
  ∃ x y : BitString n, f x ≠ f y

/-- A non-constant Boolean function takes both `true` and `false`. -/
theorem IsNonConstant.exists_true_false {n : ℕ} {f : BooleanFunction n}
    (hf : IsNonConstant f) : ∃ x y : BitString n, f x = true ∧ f y = false := by
  rcases hf with ⟨x, y, hne⟩
  cases hx : f x <;> cases hy : f y
  · exact absurd (hx.trans hy.symm) hne
  · exact ⟨y, x, hy, hx⟩
  · exact ⟨x, y, hx, hy⟩
  · exact absurd (hx.trans hy.symm) hne

/-- A non-constant Boolean function has at least one input coordinate. -/
theorem IsNonConstant.pos_dim {n : ℕ} {f : BooleanFunction n} (hf : IsNonConstant f) : 0 < n := by
  by_contra h0
  have hn : n = 0 := by omega
  subst hn
  rcases hf with ⟨x, y, hne⟩
  exact hne (congrArg f (funext fun i => i.elim0))

/-- A non-constant Boolean function has `NeZero n`. -/
theorem IsNonConstant.neZero {n : ℕ} {f : BooleanFunction n} (hf : IsNonConstant f) : NeZero n :=
  ⟨Nat.ne_of_gt hf.pos_dim⟩

/-- A promise-guarded search relation: on input pair `(x, y)` satisfying promise `P x y`, any
output `z` satisfying `R x y z` is valid; inputs outside `P` impose no constraint. -/
def PromiseRel {X Y Z : Type*} (P : X → Y → Prop) (R : X → Y → Z → Prop) : X → Y → Z → Prop :=
  fun x y z => P x y → R x y z

@[simp] theorem solves_promiseRel_univ_iff {X Y Z : Type*} {p : Protocol X Y Z}
    {P : X → Y → Prop} {R : X → Y → Z → Prop} :
    p.Solves (PromiseRel P R) Set.univ Set.univ ↔ ∀ x y, P x y → R x y (p.run x y) :=
  ⟨fun h x y hp => h x trivial y trivial hp, fun h x _ y _ hp => h x y hp⟩

/-! ### Minimum Protocol Leaf Count and Rectangular Reductions -/

/-- Minimum leaf count of a deterministic protocol solving relation `R` on `A × B`, or `⊤` if no
protocol solves it. -/
noncomputable def minLeaves {X Y Z : Type*} (R : X → Y → Z → Prop) (A : Set X) (B : Set Y) : ℕ∞ :=
  ⨅ p : {p : Protocol X Y Z // p.Solves R A B}, (p.1.leafCount : ℕ∞)

theorem minLeaves_le_leafCount {X Y Z : Type*} {p : Protocol X Y Z} {R : X → Y → Z → Prop}
    {A : Set X} {B : Set Y} (hp : p.Solves R A B) :
    minLeaves R A B ≤ p.leafCount :=
  ENat.iInf_subtype_natCast_le hp

theorem minLeaves_ne_top_iff {X Y Z : Type*} {R : X → Y → Z → Prop} {A : Set X} {B : Set Y} :
    minLeaves R A B ≠ ⊤ ↔ ∃ p : Protocol X Y Z, p.Solves R A B :=
  ENat.iInf_subtype_natCast_ne_top_iff

theorem exists_solves_leafCount_eq_minLeaves {X Y Z : Type*} {R : X → Y → Z → Prop}
    {A : Set X} {B : Set Y} (h : ∃ p : Protocol X Y Z, p.Solves R A B) :
    ∃ p : Protocol X Y Z, p.Solves R A B ∧ (p.leafCount : ℕ∞) = minLeaves R A B :=
  ENat.exists_eq_iInf_subtype_natCast h

theorem minLeaves_le_iff {X Y Z : Type*} {R : X → Y → Z → Prop} {A : Set X} {B : Set Y} {k : ℕ} :
    minLeaves R A B ≤ k ↔ ∃ p : Protocol X Y Z, p.Solves R A B ∧ p.leafCount ≤ k :=
  ENat.iInf_subtype_natCast_le_natCast_iff

theorem le_minLeaves_iff {X Y Z : Type*} {R : X → Y → Z → Prop} {A : Set X} {B : Set Y} {k : ℕ∞} :
    k ≤ minLeaves R A B ↔ ∀ p : Protocol X Y Z, p.Solves R A B → k ≤ p.leafCount :=
  ENat.le_iInf_subtype_natCast_iff

theorem minLeaves_mono {X Y Z : Type*} {R R' : X → Y → Z → Prop} {A A' : Set X} {B B' : Set Y}
    (hA : A' ⊆ A) (hB : B' ⊆ B) (hR : ∀ x y z, R x y z → R' x y z) :
    minLeaves R' A' B' ≤ minLeaves R A B :=
  ENat.iInf_subtype_natCast_mono fun _ hp => (hp.mono hA hB).of_imp hR

/-- A protocol of depth `d` has at most `2 ^ d` leaves, so `minLeaves ≤ 2 ^ ecomplexity`. -/
theorem minLeaves_le_two_pow_ecomplexity {X Y Z : Type*} {R : X → Y → Z → Prop}
    {A : Set X} {B : Set Y} (h : ∃ p : Protocol X Y Z, p.Solves R A B) :
    minLeaves R A B ≤ (2 ^ (Protocol.ecomplexity R A B).toNat : ℕ) := by
  obtain ⟨p, hp, hpd⟩ := Protocol.exists_solves_depth_eq_ecomplexity h
  have hd : p.depth = (Protocol.ecomplexity R A B).toNat := by
    rw [← hpd, ENat.toNat_natCast]
  refine (minLeaves_le_leafCount hp).trans ?_
  exact_mod_cast hd ▸ p.leafCount_le_two_pow_depth

/-- Rectangular reduction between relations: precomposing inputs by `(fA, fB)` and postcomposing
outputs by `fO` preserves both communication depth and leaf count. -/
theorem ecomplexity_le_of_reduces {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    {R₁ : X₁ → Y₁ → Z₁ → Prop} {A₁ : Set X₁} {B₁ : Set Y₁}
    {R₂ : X₂ → Y₂ → Z₂ → Prop} {A₂ : Set X₂} {B₂ : Set Y₂}
    (fA : X₁ → X₂) (fB : Y₁ → Y₂) (fO : Z₂ → Z₁)
    (hA : ∀ x ∈ A₁, fA x ∈ A₂) (hB : ∀ y ∈ B₁, fB y ∈ B₂)
    (hO : ∀ x ∈ A₁, ∀ y ∈ B₁, ∀ z, R₂ (fA x) (fB y) z → R₁ x y (fO z)) :
    Protocol.ecomplexity R₁ A₁ B₁ ≤ Protocol.ecomplexity R₂ A₂ B₂ := by
  refine Protocol.le_ecomplexity_iff.2 fun p hp => ?_
  have hsol : ((p.comap fA fB).map fO).Solves R₁ A₁ B₁ := fun x hx y hy => by
    simp only [Protocol.run_map, Protocol.run_comap]
    exact hO x hx y hy _ (hp (fA x) (hA x hx) (fB y) (hB y hy))
  exact (Protocol.ecomplexity_le_depth hsol).trans (by simp)

theorem minLeaves_le_of_reduces {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    {R₁ : X₁ → Y₁ → Z₁ → Prop} {A₁ : Set X₁} {B₁ : Set Y₁}
    {R₂ : X₂ → Y₂ → Z₂ → Prop} {A₂ : Set X₂} {B₂ : Set Y₂}
    (fA : X₁ → X₂) (fB : Y₁ → Y₂) (fO : Z₂ → Z₁)
    (hA : ∀ x ∈ A₁, fA x ∈ A₂) (hB : ∀ y ∈ B₁, fB y ∈ B₂)
    (hO : ∀ x ∈ A₁, ∀ y ∈ B₁, ∀ z, R₂ (fA x) (fB y) z → R₁ x y (fO z)) :
    minLeaves R₁ A₁ B₁ ≤ minLeaves R₂ A₂ B₂ := by
  refine le_minLeaves_iff.2 fun p hp => ?_
  have hsol : ((p.comap fA fB).map fO).Solves R₁ A₁ B₁ := fun x hx y hy => by
    simp only [Protocol.run_map, Protocol.run_comap]
    exact hO x hx y hy _ (hp (fA x) (hA x hx) (fB y) (hB y hy))
  exact (minLeaves_le_leafCount hsol).trans (by simp)

/-! ### Protocol Tree Rebalancing -/

/-- Heavy subtree cut for protocol rebalancing: given a protocol tree with more than `2 m / 3`
leaves, cut out a subtree `q` with `m / 3 < q.leafCount ≤ 2 m / 3` whose reachability is a
combinatorial rectangle `{hitX x = true} × {hitY y = true}`. -/
private theorem protocol_balanced_cut {X Y Z : Type*} :
    ∀ (p : Protocol X Y Z) (m : ℕ),
      2 ≤ m → 2 ≤ p.leafCount → 2 * m < 3 * p.leafCount →
      ∃ (hitX : X → Bool) (hitY : Y → Bool) (q q' : Protocol X Y Z),
        3 * q.leafCount ≤ 2 * m ∧ m < 3 * q.leafCount ∧
        q'.leafCount + q.leafCount = p.leafCount ∧
        (∀ x y, (hitX x = true → hitY y = true → p.run x y = q.run x y) ∧
                (¬(hitX x = true ∧ hitY y = true) → p.run x y = q'.run x y)) := by
  intro p
  induction p with
  | output _ =>
    intro m _ h2 _
    simp only [Protocol.leafCount_output] at h2
    omega
  | alice b lo hi ihLo ihHi =>
    intro m hm2 _ hm
    by_cases hcmp : hi.leafCount ≤ lo.leafCount
    · by_cases hcut : 3 * lo.leafCount ≤ 2 * m
      · refine ⟨fun x => !(b x), fun _ => true, lo, hi, hcut, ?_, ?_, fun x y => ?_⟩
        · simp only [Protocol.leafCount_alice] at hm
          omega
        · simp [Nat.add_comm]
        · constructor
          · intro h1 _; cases hbx : b x <;> simp_all
          · intro hnot; cases hbx : b x <;> simp_all
      · have h2lo : 2 ≤ lo.leafCount := by have := lo.leafCount_pos; omega
        rcases ihLo m hm2 h2lo (by omega) with ⟨hitX, hitY, q, q', hq1, hq2, hqsum, hev⟩
        refine ⟨fun x => !(b x) && hitX x, hitY, q, Protocol.alice b q' hi, hq1, hq2, ?_,
          fun x y => ?_⟩
        · simp only [Protocol.leafCount_alice]; omega
        · constructor
          · intro h1 h2
            cases hbx : b x
            · simp only [hbx, Bool.not_false, Bool.true_and] at h1
              simp [hbx, (hev x y).1 h1 h2]
            · simp [hbx] at h1
          · intro hnot
            cases hbx : b x
            · simp only [Protocol.run_alice, hbx, Bool.cond_false, Bool.not_false,
                Bool.true_and] at hnot ⊢
              exact (hev x y).2 hnot
            · simp [hbx]
    · by_cases hcut : 3 * hi.leafCount ≤ 2 * m
      · refine ⟨b, fun _ => true, hi, lo, hcut, ?_, ?_, fun x y => ?_⟩
        · simp only [Protocol.leafCount_alice] at hm
          omega
        · simp
        · constructor
          · intro h1 _; simp [h1]
          · intro hnot; cases hbx : b x <;> simp_all
      · have h2hi : 2 ≤ hi.leafCount := by have := lo.leafCount_pos; omega
        rcases ihHi m hm2 h2hi (by omega) with ⟨hitX, hitY, q, q', hq1, hq2, hqsum, hev⟩
        refine ⟨fun x => b x && hitX x, hitY, q, Protocol.alice b lo q', hq1, hq2, ?_,
          fun x y => ?_⟩
        · simp only [Protocol.leafCount_alice]; omega
        · constructor
          · intro h1 h2
            cases hbx : b x
            · simp [hbx] at h1
            · simp only [hbx, Bool.true_and] at h1
              simp [hbx, (hev x y).1 h1 h2]
          · intro hnot
            cases hbx : b x
            · simp [hbx]
            · simp only [Protocol.run_alice, hbx, Bool.cond_true, Bool.true_and] at hnot ⊢
              exact (hev x y).2 hnot
  | bob b lo hi ihLo ihHi =>
    intro m hm2 _ hm
    by_cases hcmp : hi.leafCount ≤ lo.leafCount
    · by_cases hcut : 3 * lo.leafCount ≤ 2 * m
      · refine ⟨fun _ => true, fun y => !(b y), lo, hi, hcut, ?_, ?_, fun x y => ?_⟩
        · simp only [Protocol.leafCount_bob] at hm
          omega
        · simp [Nat.add_comm]
        · constructor
          · intro _ h2; cases hby : b y <;> simp_all
          · intro hnot; cases hby : b y <;> simp_all
      · have h2lo : 2 ≤ lo.leafCount := by have := lo.leafCount_pos; omega
        rcases ihLo m hm2 h2lo (by omega) with ⟨hitX, hitY, q, q', hq1, hq2, hqsum, hev⟩
        refine ⟨hitX, fun y => !(b y) && hitY y, q, Protocol.bob b q' hi, hq1, hq2, ?_,
          fun x y => ?_⟩
        · simp only [Protocol.leafCount_bob]; omega
        · constructor
          · intro h1 h2
            cases hby : b y
            · simp only [hby, Bool.not_false, Bool.true_and] at h2
              simp [hby, (hev x y).1 h1 h2]
            · simp [hby] at h2
          · intro hnot
            cases hby : b y
            · simp only [Protocol.run_bob, hby, Bool.cond_false, Bool.not_false,
                Bool.true_and] at hnot ⊢
              exact (hev x y).2 hnot
            · simp [hby]
    · by_cases hcut : 3 * hi.leafCount ≤ 2 * m
      · refine ⟨fun _ => true, b, hi, lo, hcut, ?_, ?_, fun x y => ?_⟩
        · simp only [Protocol.leafCount_bob] at hm
          omega
        · simp
        · constructor
          · intro _ h2; simp [h2]
          · intro hnot; cases hby : b y <;> simp_all
      · have h2hi : 2 ≤ hi.leafCount := by have := lo.leafCount_pos; omega
        rcases ihHi m hm2 h2hi (by omega) with ⟨hitX, hitY, q, q', hq1, hq2, hqsum, hev⟩
        refine ⟨hitX, fun y => b y && hitY y, q, Protocol.bob b lo q', hq1, hq2, ?_,
          fun x y => ?_⟩
        · simp only [Protocol.leafCount_bob]; omega
        · constructor
          · intro h1 h2
            cases hby : b y
            · simp [hby] at h2
            · simp only [hby, Bool.true_and] at h2
              simp [hby, (hev x y).1 h1 h2]
          · intro hnot
            cases hby : b y
            · simp [hby]
            · simp only [Protocol.run_bob, hby, Bool.cond_true, Bool.true_and] at hnot ⊢
              exact (hev x y).2 hnot

private theorem pow_four_balance_arith {a m : ℕ} (h : 3 * a ≤ 2 * m) (d : ℕ)
    (hd : 2 ^ d ≤ a ^ 4) : 2 ^ (d + 2) ≤ m ^ 4 := by
  have hchain : 81 * 2 ^ (d + 2) ≤ 64 * m ^ 4 := by
    calc 81 * 2 ^ (d + 2) = 4 * (81 * 2 ^ d) := by rw [Nat.pow_add]; ring
      _ ≤ 4 * (81 * a ^ 4) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 81 hd)
      _ = 4 * (3 * a) ^ 4 := by ring
      _ ≤ 4 * (2 * m) ^ 4 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h 4)
      _ = 64 * m ^ 4 := by ring
  omega

/-- **Protocol tree rebalancing.** Every deterministic protocol of `L` leaves admits a semantically
identical protocol of depth `d` satisfying `2 ^ d ≤ L ^ 4`. -/
theorem protocol_rebalance {X Y Z : Type*} (p : Protocol X Y Z) :
    ∃ p' : Protocol X Y Z, (∀ x y, p'.run x y = p.run x y) ∧
      2 ^ p'.depth ≤ p.leafCount ^ 4 := by
  suffices hmain : ∀ N : ℕ, ∀ p0 : Protocol X Y Z, p0.leafCount ≤ N →
      ∃ p' : Protocol X Y Z, (∀ x y, p'.run x y = p0.run x y) ∧
        2 ^ p'.depth ≤ p0.leafCount ^ 4 from hmain p.leafCount p le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro p0 hle
    by_cases h1 : p0.leafCount ≤ 1
    · have hl1 : p0.leafCount = 1 := by have := p0.leafCount_pos; omega
      have ha : ∃ z, ∀ x y, p0.run x y = z := by
        cases p0 with
        | output z => exact ⟨z, fun _ _ => rfl⟩
        | alice _ lo hi =>
          simp only [Protocol.leafCount_alice] at hl1
          have := lo.leafCount_pos; have := hi.leafCount_pos; omega
        | bob _ lo hi =>
          simp only [Protocol.leafCount_bob] at hl1
          have := lo.leafCount_pos; have := hi.leafCount_pos; omega
      rcases ha with ⟨z, hz⟩
      exact ⟨Protocol.output z, fun x y => (hz x y).symm, by simp [hl1]⟩
    · have h2 : 2 ≤ p0.leafCount := by omega
      rcases protocol_balanced_cut p0 p0.leafCount h2 h2 (by omega) with
        ⟨hitX, hitY, q, q', hqle, hqgt, hsum, hev⟩
      have hqlt : q.leafCount < p0.leafCount := by omega
      have hq'le : 3 * q'.leafCount ≤ 2 * p0.leafCount := by omega
      have hq'lt : q'.leafCount < p0.leafCount := by have := q.leafCount_pos; omega
      rcases ih q.leafCount (Nat.lt_of_lt_of_le hqlt hle) q le_rfl with ⟨qbal, hqb_ev, hqb_d⟩
      rcases ih q'.leafCount (Nat.lt_of_lt_of_le hq'lt hle) q' le_rfl with ⟨q'bal, hq'b_ev, hq'b_d⟩
      let p' := Protocol.alice hitX q'bal (Protocol.bob hitY q'bal qbal)
      refine ⟨p', fun x y => ?_, ?_⟩
      · cases hx : hitX x
        · simp [p', hx, hq'b_ev, (hev x y).2 (by simp [hx])]
        · cases hy : hitY y
          · simp [p', hx, hy, hq'b_ev, (hev x y).2 (by simp [hx, hy])]
          · simp [p', hx, hy, hqb_ev, (hev x y).1 hx hy]
      · have hd : p'.depth ≤ max (q'bal.depth + 2) (qbal.depth + 2) := by
          change max q'bal.depth (max q'bal.depth qbal.depth + 1) + 1 ≤ _
          omega
        refine (Nat.pow_le_pow_right two_pos hd).trans ?_
        rw [max_def]
        split
        · exact pow_four_balance_arith hqle qbal.depth hqb_d
        · exact pow_four_balance_arith hq'le q'bal.depth hq'b_d

/-- Every deterministic protocol of `L` leaves admits a semantically identical protocol of depth at
most `4 * ⌈log₂ L⌉`. -/
theorem protocol_rebalance_clog {X Y Z : Type*} (p : Protocol X Y Z) :
    ∃ p' : Protocol X Y Z, (∀ x y, p'.run x y = p.run x y) ∧
      p'.depth ≤ 4 * Nat.clog 2 p.leafCount := by
  rcases protocol_rebalance p with ⟨p', hev, hpow⟩
  refine ⟨p', hev, ?_⟩
  have hclog : p.leafCount ≤ 2 ^ Nat.clog 2 p.leafCount := Nat.le_pow_clog one_lt_two p.leafCount
  have hpow2 : p.leafCount ^ 4 ≤ (2 ^ Nat.clog 2 p.leafCount) ^ 4 := Nat.pow_le_pow_left hclog 4
  have hpow3 : 2 ^ p'.depth ≤ 2 ^ (4 * Nat.clog 2 p.leafCount) := by
    have : (2 ^ Nat.clog 2 p.leafCount) ^ 4 = 2 ^ (4 * Nat.clog 2 p.leafCount) := by
      rw [← Nat.pow_mul, Nat.mul_comm]
    omega
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp hpow3

/-- Communication depth is at most `4 * ⌈log₂ (minLeaves R A B)⌉` whenever `R` is solvable. -/
theorem ecomplexity_le_four_mul_clog_minLeaves {X Y Z : Type*} {R : X → Y → Z → Prop}
    {A : Set X} {B : Set Y} (h : ∃ p : Protocol X Y Z, p.Solves R A B) :
    Protocol.ecomplexity R A B ≤ (4 * Nat.clog 2 (minLeaves R A B).toNat : ℕ) := by
  obtain ⟨p, hp, hL⟩ := exists_solves_leafCount_eq_minLeaves h
  have hpL : p.leafCount = (minLeaves R A B).toNat := by
    rw [← hL, ENat.toNat_natCast]
  rcases protocol_rebalance_clog p with ⟨p', hev, hd⟩
  have hp' : p'.Solves R A B := fun x hx y hy => by rw [hev]; exact hp x hx y hy
  exact (Protocol.ecomplexity_le_depth hp').trans (by exact_mod_cast hpL ▸ hd)

/-! ### Karchmer–Wigderson Games: Depth and Leaf-Size Equivalences -/

/-- Communication complexity of the Karchmer–Wigderson game `KW(f)`. -/
noncomputable abbrev kwComplexity {n : ℕ} (f : BooleanFunction n) : ℕ∞ :=
  Protocol.ecomplexity DiffersAt {x | f x = true} {y | f y = false}

/-- Communication complexity of the monotone Karchmer–Wigderson game `KW_mono(f)`. -/
noncomputable abbrev monoKWComplexity {n : ℕ} (f : BooleanFunction n) : ℕ∞ :=
  Protocol.ecomplexity ExceedsAt {x | f x = true} {y | f y = false}

/-- Minimum protocol leaf count for the Karchmer–Wigderson game `KW(f)`. -/
noncomputable abbrev kwMinLeaves {n : ℕ} (f : BooleanFunction n) : ℕ∞ :=
  minLeaves DiffersAt {x | f x = true} {y | f y = false}

/-- Minimum protocol leaf count for the monotone Karchmer–Wigderson game `KW_mono(f)`. -/
noncomputable abbrev monoKWMinLeaves {n : ℕ} (f : BooleanFunction n) : ℕ∞ :=
  minLeaves ExceedsAt {x | f x = true} {y | f y = false}

/-- **Karchmer–Wigderson depth equivalence.** For any Boolean function on `n ≥ 1` bits, its De
Morgan formula depth equals the communication complexity of `KW(f)`. -/
theorem kwComplexity_eq_formulaDepth {n : ℕ} [NeZero n] (f : BooleanFunction n) :
    kwComplexity f = (Boolean.formulaDepth f : ℕ∞) :=
  (Boolean.formulaDepth_eq_ecomplexity f).symm

/-- **Monotone Karchmer–Wigderson depth equivalence.** For any Boolean function on `n ≥ 1` bits,
its monotone formula depth equals the communication complexity of `KW_mono(f)`. -/
theorem monoKWComplexity_eq_eformulaDepth {n : ℕ} [NeZero n] (f : BooleanFunction n) :
    monoKWComplexity f = Monotone.eformulaDepth f :=
  (Monotone.eformulaDepth_eq_ecomplexity f).symm

/-- The non-monotone Karchmer–Wigderson game is no harder than the monotone one. -/
theorem kwComplexity_le_monoKWComplexity {n : ℕ} (f : BooleanFunction n) :
    kwComplexity f ≤ monoKWComplexity f :=
  Protocol.le_ecomplexity_iff.2 fun _ hp =>
    Protocol.ecomplexity_le_depth (hp.of_imp fun _ _ _ h => h.differsAt)

private theorem leafCount_kwProtocol_of_isSimplified {n : ℕ} [NeZero n]
    {F : Formula Boolean.signature n} (hS : F.IsSimplified) (onAlice : Bool) :
    (F.kwProtocol onAlice).leafCount = F.leafSize := by
  induction hS generalizing onAlice with
  | input i => rfl
  | not_input i => rfl
  | and hF hG ihF ihG =>
    cases onAlice <;>
      simp [Formula.kwProtocol, Formula.and, ihF, ihG, Fin.sum_univ_two]
  | or hF hG ihF ihG =>
    cases onAlice <;>
      simp [Formula.kwProtocol, Formula.or, ihF, ihG, Fin.sum_univ_two, Nat.add_comm]
  | not_and hF hG ihF ihG =>
    cases onAlice <;>
      simp [Formula.kwProtocol, Formula.not, Formula.and, ihF, ihG, Fin.sum_univ_two]
  | not_or hF hG ihF ihG =>
    cases onAlice <;>
      simp [Formula.kwProtocol, Formula.not, Formula.or, ihF, ihG, Fin.sum_univ_two, Nat.add_comm]

private theorem leafSize_kwFormula_le_leafCount {n : ℕ} (p : KWProtocol (Fin n))
    (A B : Set (BitString n)) : (p.kwFormula A B).leafSize ≤ p.leafCount := by
  induction p generalizing A B with
  | output i =>
    unfold Protocol.kwFormula
    split_ifs <;> simp
  | alice send p₀ p₁ ih₀ ih₁ =>
    simp only [Protocol.kwFormula, Formula.leafSize_or, Protocol.leafCount_alice]
    exact Nat.add_le_add (ih₀ _ _) (ih₁ _ _)
  | bob send p₀ p₁ ih₀ ih₁ =>
    simp only [Protocol.kwFormula, Formula.leafSize_and, Protocol.leafCount_bob]
    exact Nat.add_le_add (ih₀ _ _) (ih₁ _ _)

/-- **Karchmer–Wigderson leaf-size equivalence.** For every non-constant Boolean function `f`,
the minimum leaf count of a protocol solving `KW(f)` equals its De Morgan formula leaf size
`Boolean.formulaSize f`. -/
theorem kwMinLeaves_eq_formulaSize {n : ℕ} [NeZero n] {f : BooleanFunction n}
    (hf : IsNonConstant f) :
    kwMinLeaves f = (Boolean.formulaSize f : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨F0, hF0c, hF0L⟩ := Boolean.exists_computes_leafSize_eq f
    let F := F0.restrict BitString.PartialAssignment.empty
    have hFc : F.Computes Boolean.interpretation f := fun x => by
      rw [Formula.eval_restrict, BitString.PartialAssignment.fill_empty, hF0c]
    have hFL : F.leafSize = Boolean.formulaSize f :=
      le_antisymm
        (by simpa [F, hF0L] using
          Formula.leafSize_restrict_le BitString.PartialAssignment.empty F0)
        (Boolean.formulaSize_le hFc)
    have hS : F.IsSimplified := by
      rcases Formula.restrict_eq_const_or_isSimplified BitString.PartialAssignment.empty F0 with
        ⟨b, hb⟩ | hS
      · exfalso
        rcases hf with ⟨x, y, hne⟩
        have hx : f x = b := by rw [← hFc x]; dsimp only [F]; rw [hb]; rfl
        have hy : f y = b := by rw [← hFc y]; dsimp only [F]; rw [hb]; rfl
        exact hne (hx.trans hy.symm)
      · exact hS
    exact (minLeaves_le_leafCount (p := F.kwProtocol true) fun x hx y hy =>
      F.differsAt_run_kwProtocol true ((hFc x).trans hx) ((hFc y).trans hy)).trans_eq
      (by exact_mod_cast (leafCount_kwProtocol_of_isSimplified hS true).trans hFL)
  · refine le_minLeaves_iff.2 fun p hp => ?_
    have hF : (p.kwFormula {x | f x = true} {y | f y = false}).Computes
        Boolean.interpretation f := fun x => by
      cases hx : f x
      · exact Protocol.eval_kwFormula_of_mem_right hp hx
      · exact Protocol.eval_kwFormula_of_mem_left hp hx
    exact_mod_cast (Boolean.formulaSize_le hF).trans (leafSize_kwFormula_le_leafCount p _ _)

/-! ### Block Composition of Boolean Functions -/

/-- Block composition `f ⋄ g` of Boolean functions `f : BooleanFunction m` and
`g : BooleanFunction k` on `m * k` bits: applies `g` to each of the `m` consecutive `k`-bit
blocks and feeds the resulting `m` bits into `f`. -/
def blockCompose {m k : ℕ} (f : BooleanFunction m) (g : BooleanFunction k) :
    BooleanFunction (m * k) :=
  fun x => f fun i => g (BitString.block x i)

@[simp] theorem blockCompose_apply {m k : ℕ} (f : BooleanFunction m) (g : BooleanFunction k)
    (x : BitString (m * k)) :
    blockCompose f g x = f (fun i => g (BitString.block x i)) :=
  rfl

/-- Composing `parity m` with `g` is the `m`-fold XOR power `Boolean.xorPower g m`. -/
theorem blockCompose_parity_eq_xorPower {m k : ℕ} (g : BooleanFunction k) :
    blockCompose (parity m) g = Boolean.xorPower g m :=
  rfl

/-- Block-composing two parity functions yields the parity of `m * k` bits. -/
theorem blockCompose_parity_parity (m k : ℕ) :
    blockCompose (parity m) (parity k) = parity (m * k) := by
  funext x
  simp only [blockCompose_apply, parity, parityOn_eq_sum]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv finProdFinEquiv _ _ fun p => by simp [BitString.block]

/-- Block composition preserves non-constancy. -/
theorem isNonConstant_blockCompose {m k : ℕ} {f : BooleanFunction m} {g : BooleanFunction k}
    (hf : IsNonConstant f) (hg : IsNonConstant g) :
    IsNonConstant (blockCompose f g) := by
  rcases hf with ⟨a, b, hab⟩
  rcases hg.exists_true_false with ⟨u, v, hu, hv⟩
  let lift : BitString m → BitString (m * k) := fun z =>
    BitString.blocksEquiv.symm fun i => if z i then u else v
  have hlift : ∀ z : BitString m, (fun i => g (BitString.block (lift z) i)) = z := fun z => by
    funext i
    simp only [lift, BitString.block_blocksEquiv_symm]
    cases hzi : z i <;> simp [hu, hv]
  refine ⟨lift a, lift b, ?_⟩
  simp only [blockCompose_apply, hlift]
  exact hab

/-- Block composition preserves monotonicity. -/
theorem monotone_blockCompose {m k : ℕ} {f : BooleanFunction m} {g : BooleanFunction k}
    (hf : _root_.Monotone f) (hg : _root_.Monotone g) :
    _root_.Monotone (blockCompose f g) := by
  intro x y hxy
  exact hf fun i => hg fun j => hxy (finProdFinEquiv (i, j))

private theorem depthWith_rename {σ : Signature} {n m : ℕ} (cost : σ.Op → ℕ)
    (f : Fin n → Fin m) (F : Formula σ n) :
    (F.rename f).depthWith cost = F.depthWith cost := by
  induction F with
  | input _ => rfl
  | gate op args ih =>
    simp only [Formula.rename, Formula.gate_bind, Formula.depthWith_gate] at ih ⊢
    congr 1
    exact Finset.sup_congr rfl fun j _ => ih j

private theorem depthWith_bind_le {σ : Signature} {n m : ℕ} (cost : σ.Op → ℕ)
    {s : Fin n → Formula σ m} {c : ℕ} (hs : ∀ i, (s i).depthWith cost ≤ c)
    (F : Formula σ n) :
    (F.bind s).depthWith cost ≤ F.depthWith cost + c := by
  induction F with
  | input i => simpa using hs i
  | gate op args ih =>
    rw [Formula.gate_bind, Formula.depthWith_gate, Formula.depthWith_gate]
    have hsup : (Finset.univ.sup fun j => ((args j).bind s).depthWith cost) ≤
        (Finset.univ.sup fun j => (args j).depthWith cost) + c :=
      Finset.sup_le fun j _ => (ih j).trans (Nat.add_le_add_right
        (Finset.le_sup (f := fun j => (args j).depthWith cost) (Finset.mem_univ j)) c)
    omega

private theorem leafSize_bind_mul_le {σ : Signature} {n m : ℕ}
    {s : Fin n → Formula σ m} {L : ℕ} (hs : ∀ i, (s i).leafSize ≤ L)
    (F : Formula σ n) :
    (F.bind s).leafSize ≤ F.leafSize * L := by
  induction F with
  | input i => simpa using hs i
  | gate op args ih =>
    rw [Formula.gate_bind, Formula.leafSize_gate, Formula.leafSize_gate, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => ih j

/-- Formula composition `F ⋄ G`: substitute block-renamed copies of `G` into the input leaves of
`F`. Works uniformly over any signature `σ` (both De Morgan and monotone). -/
def formulaBlockCompose {σ : Signature} {m k : ℕ} (F : Formula σ m) (G : Formula σ k) :
    Formula σ (m * k) :=
  F.bind fun i => G.rename fun j => finProdFinEquiv (i, j)

@[simp] theorem eval_formulaBlockCompose {σ : Signature} {m k : ℕ}
    (I : Interpretation σ Bool) (F : Formula σ m) (G : Formula σ k) (x : BitString (m * k)) :
    (formulaBlockCompose F G).eval I x = blockCompose (F.eval I) (G.eval I) x := by
  simp only [formulaBlockCompose, blockCompose, Formula.eval_bind, Formula.eval_rename,
    Function.comp_def]
  rfl

/-- De Morgan formula depth is subadditive under block composition:
`formulaDepth (f ⋄ g) ≤ formulaDepth f + formulaDepth g`. -/
theorem formulaDepth_blockCompose_le {m k : ℕ} (f : BooleanFunction m) (g : BooleanFunction k) :
    Boolean.formulaDepth (blockCompose f g) ≤ Boolean.formulaDepth f + Boolean.formulaDepth g := by
  obtain ⟨F, hF, hdF⟩ := Boolean.exists_computes_depthWith_eq_formulaDepth f
  obtain ⟨G, hG, hdG⟩ := Boolean.exists_computes_depthWith_eq_formulaDepth g
  have hcomp : (formulaBlockCompose F G).Computes Boolean.interpretation (blockCompose f g) :=
    fun x => by
      rw [eval_formulaBlockCompose, blockCompose_apply, hF]
      congr 1; funext i; exact hG _
  have hd : (formulaBlockCompose F G).depthWith Boolean.binaryCost ≤
      F.depthWith Boolean.binaryCost + G.depthWith Boolean.binaryCost :=
    depthWith_bind_le Boolean.binaryCost
      (fun i => (depthWith_rename Boolean.binaryCost _ G).le) F
  exact (Boolean.formulaDepth_le hcomp).trans (hd.trans (by rw [hdF, hdG]))

/-- De Morgan formula leaf size is submultiplicative under block composition:
`formulaSize (f ⋄ g) ≤ formulaSize f * formulaSize g`. -/
theorem formulaSize_blockCompose_le {m k : ℕ} (f : BooleanFunction m) (g : BooleanFunction k) :
    Boolean.formulaSize (blockCompose f g) ≤ Boolean.formulaSize f * Boolean.formulaSize g := by
  obtain ⟨F, hF, hLF⟩ := Boolean.exists_computes_leafSize_eq f
  obtain ⟨G, hG, hLG⟩ := Boolean.exists_computes_leafSize_eq g
  have hcomp : (formulaBlockCompose F G).Computes Boolean.interpretation (blockCompose f g) :=
    fun x => by
      rw [eval_formulaBlockCompose, blockCompose_apply, hF]
      congr 1; funext i; exact hG _
  have hL : (formulaBlockCompose F G).leafSize ≤ F.leafSize * G.leafSize :=
    leafSize_bind_mul_le (fun i => (Formula.leafSize_rename _ G).le) F
  exact (Boolean.formulaSize_le hcomp).trans (hL.trans (by rw [hLF, hLG]))

/-- Monotone formula depth is subadditive under block composition:
`eformulaDepth (f ⋄ g) ≤ eformulaDepth f + eformulaDepth g`. -/
theorem eformulaDepth_blockCompose_le {m k : ℕ} (f : BooleanFunction m) (g : BooleanFunction k) :
    Monotone.eformulaDepth (blockCompose f g) ≤
      Monotone.eformulaDepth f + Monotone.eformulaDepth g := by
  by_cases hf : _root_.Monotone f
  · by_cases hg : _root_.Monotone g
    · obtain ⟨F, hF, hdF⟩ := Formula.exists_depthWith_eq_minDepthWith (cost := Monotone.binaryCost)
        (Monotone.exists_computes_of_monotone hf)
      obtain ⟨G, hG, hdG⟩ := Formula.exists_depthWith_eq_minDepthWith (cost := Monotone.binaryCost)
        (Monotone.exists_computes_of_monotone hg)
      have hcomp : (formulaBlockCompose F G).Computes Monotone.interpretation (blockCompose f g) :=
        fun x => by
          rw [eval_formulaBlockCompose, blockCompose_apply, hF]
          congr 1; funext i; exact hG _
      have hd : (formulaBlockCompose F G).depthWith Monotone.binaryCost ≤
          F.depthWith Monotone.binaryCost + G.depthWith Monotone.binaryCost :=
        depthWith_bind_le Monotone.binaryCost
          (fun i => (depthWith_rename Monotone.binaryCost _ G).le) F
      simp only [Monotone.eformulaDepth]
      rw [← hdF, ← hdG]
      exact (Formula.minDepthWith_le hcomp).trans (by exact_mod_cast hd)
    · have htop : Monotone.eformulaDepth g = ⊤ :=
        not_ne_iff.1 fun h => hg (Monotone.eformulaDepth_ne_top_iff.1 h)
      rw [htop, add_top]; exact le_top
  · have htop : Monotone.eformulaDepth f = ⊤ :=
      not_ne_iff.1 fun h => hf (Monotone.eformulaDepth_ne_top_iff.1 h)
    rw [htop, top_add]; exact le_top

/-- Iterated self-composition `g^{⋄ t}` on `b ^ t` bits (`g^{⋄ 0}` is the identity on 1 bit). -/
def iterBlockCompose {b : ℕ} (g : BooleanFunction b) : (t : ℕ) → BooleanFunction (b ^ t)
  | 0 => fun x => x ⟨0, Nat.zero_lt_one⟩
  | t + 1 => blockCompose (iterBlockCompose g t) g

@[simp] theorem iterBlockCompose_zero {b : ℕ} (g : BooleanFunction b) :
    iterBlockCompose g 0 = fun x : BitString (b ^ 0) => x ⟨0, Nat.zero_lt_one⟩ :=
  rfl

@[simp] theorem iterBlockCompose_succ {b : ℕ} (g : BooleanFunction b) (t : ℕ) :
    iterBlockCompose g (t + 1) = blockCompose (iterBlockCompose g t) g :=
  rfl

theorem isNonConstant_iterBlockCompose {b : ℕ} {g : BooleanFunction b} (hg : IsNonConstant g) :
    ∀ t : ℕ, IsNonConstant (iterBlockCompose g t)
  | 0 => ⟨fun _ => false, fun _ => true, by simp⟩
  | t + 1 => isNonConstant_blockCompose (isNonConstant_iterBlockCompose hg t) hg

/-! ### The Universal Relation `U_m` and Composed Relations `U_m ⋄ R` and `U_m ⋄ U_k` -/

/-- The Universal Relation `U_m`: promised Alice's `x : BitString m` and Bob's `y : BitString m`
are distinct, find a coordinate `i : Fin m` where `x i ≠ y i`. -/
def UnivRel (m : ℕ) : BitString m → BitString m → Fin m → Prop :=
  PromiseRel (· ≠ ·) DiffersAt

theorem ecomplexity_univRel_zero : Protocol.ecomplexity (UnivRel 0) Set.univ Set.univ = ⊤ := by
  refine not_ne_iff.1 fun h => ?_
  obtain ⟨p, -⟩ := Protocol.ecomplexity_ne_top_iff.1 h
  induction p with
  | output i => exact Fin.elim0 i
  | alice _ _ _ ih _ => exact ih
  | bob _ _ _ ih _ => exact ih

theorem ecomplexity_univRel_one : Protocol.ecomplexity (UnivRel 1) Set.univ Set.univ = 0 := by
  refine le_antisymm ?_ (zero_le)
  refine (Protocol.ecomplexity_le_depth (p := Protocol.output (0 : Fin 1)) ?_).trans_eq rfl
  intro x _ y _ hne heq
  apply hne
  funext j
  rw [Fin.eq_zero j]
  exact heq

/-- Bit-by-bit tree protocol solving `UnivRel (k + 1)` with `3 * 2 ^ k - 2` leaves and depth
`2 * k`. -/
def univRelBitByBit : (k : ℕ) → KWProtocol (Fin (k + 1))
  | 0 => Protocol.output 0
  | k + 1 =>
    let tailP := ((univRelBitByBit k).comap Fin.tail Fin.tail).map Fin.succ
    Protocol.alice (fun x => x 0)
      (Protocol.bob (fun y => y 0) tailP (Protocol.output 0))
      (Protocol.bob (fun y => y 0) (Protocol.output 0) tailP)

@[simp] theorem univRelBitByBit_zero : univRelBitByBit 0 = Protocol.output 0 := rfl

theorem leafCount_univRelBitByBit (k : ℕ) : (univRelBitByBit k).leafCount = 3 * 2 ^ k - 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [univRelBitByBit, Protocol.leafCount_alice, Protocol.leafCount_bob,
      Protocol.leafCount_output, Protocol.leafCount_map, Protocol.leafCount_comap, ih,
      Nat.pow_succ]
    have hge : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 two_pos
    omega

theorem depth_univRelBitByBit (k : ℕ) : (univRelBitByBit k).depth = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [univRelBitByBit, Protocol.depth_alice, Protocol.depth_bob,
      Protocol.depth_output, Protocol.depth_map, Protocol.depth_comap, ih]
    omega

theorem solves_univRelBitByBit (k : ℕ) :
    (univRelBitByBit k).Solves (UnivRel (k + 1)) Set.univ Set.univ := by
  induction k with
  | zero =>
    intro x _ y _ hne heq
    apply hne
    funext j
    rw [Fin.eq_zero j]
    exact heq
  | succ k ih =>
    intro x _ y _ hne
    simp only [univRelBitByBit, Protocol.run_alice, Protocol.run_bob, Protocol.run_output,
      Protocol.run_map, Protocol.run_comap]
    cases hx0 : x 0 <;> cases hy0 : y 0
    · have htail : Fin.tail x ≠ Fin.tail y := fun heq => hne <| funext fun i =>
        Fin.cases (by rw [hx0, hy0]) (fun j => congrFun heq j) i
      simpa [hx0, hy0, Fin.tail, DiffersAt] using ih (Fin.tail x) trivial (Fin.tail y) trivial htail
    · simp [hx0, hy0, DiffersAt]
    · simp [hx0, hy0, DiffersAt]
    · have htail : Fin.tail x ≠ Fin.tail y := fun heq => hne <| funext fun i =>
        Fin.cases (by rw [hx0, hy0]) (fun j => congrFun heq j) i
      simpa [hx0, hy0, Fin.tail, DiffersAt] using ih (Fin.tail x) trivial (Fin.tail y) trivial htail

theorem exists_solves_univRel {m : ℕ} (hm : 1 ≤ m) :
    ∃ p : KWProtocol (Fin m), p.Solves (UnivRel m) Set.univ Set.univ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact ⟨univRelBitByBit k, solves_univRelBitByBit k⟩

theorem minLeaves_univRel_le {m : ℕ} (hm : 1 ≤ m) :
    minLeaves (UnivRel m) Set.univ Set.univ ≤ (3 * 2 ^ (m - 1) - 2 : ℕ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact (minLeaves_le_leafCount (solves_univRelBitByBit k)).trans_eq
    (by simp [leafCount_univRelBitByBit])

open Classical in
private theorem univRel_rect_diag_card_le_two {m : ℕ} {A B : Set (BitString m)} {i : Fin m}
    (hrect : ∀ x ∈ A, ∀ y ∈ B, x ≠ y → x i ≠ y i) :
    (Finset.univ.filter fun x => x ∈ A ∧ x ∈ B).card ≤ 2 := by
  let D := Finset.univ.filter fun x => x ∈ A ∧ x ∈ B
  have hinj : Set.InjOn (fun x : BitString m => x i) (D : Set (BitString m)) := by
    intro x hx y hy heq
    simp only [Finset.mem_coe, D, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    by_contra hne
    exact hrect x hx.1 y hy.2 hne heq
  have hle := Finset.card_le_card_of_injOn (fun x : BitString m => x i)
    (t := (Finset.univ : Finset Bool)) (fun _ _ => Finset.mem_univ _) hinj
  simpa using hle

open Classical in
private theorem univRel_rect_eq_two_tight {m : ℕ} {A B : Set (BitString m)} {i : Fin m}
    (hrect : ∀ x ∈ A, ∀ y ∈ B, x ≠ y → x i ≠ y i)
    (hcard : (Finset.univ.filter fun x => x ∈ A ∧ x ∈ B).card = 2) :
    ∀ x, (x ∈ A ↔ (x ∈ A ∧ x ∈ B)) ∧ (x ∈ B ↔ (x ∈ A ∧ x ∈ B)) := by
  let D := Finset.univ.filter fun x => x ∈ A ∧ x ∈ B
  have htwo : 1 < D.card := by dsimp only [D]; omega
  rcases Finset.one_lt_card.mp htwo with ⟨x1, hx1, x2, hx2, hne⟩
  simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
  have hbit : x1 i ≠ x2 i := hrect x1 hx1.1 x2 hx2.2 hne
  intro z
  refine ⟨⟨fun hzA => ⟨hzA, ?_⟩, fun h => h.1⟩, ⟨fun hzB => ⟨?_, hzB⟩, fun h => h.2⟩⟩
  · by_cases h1 : z = x1
    · exact h1 ▸ hx1.2
    · by_cases h2 : z = x2
      · exact h2 ▸ hx2.2
      · exfalso
        have hd1 := hrect z hzA x1 hx1.2 h1
        have hd2 := hrect z hzA x2 hx2.2 h2
        cases hzi : z i <;> cases h1i : x1 i <;> cases h2i : x2 i <;> simp_all
  · by_cases h1 : z = x1
    · exact h1 ▸ hx1.1
    · by_cases h2 : z = x2
      · exact h2 ▸ hx2.1
      · exfalso
        have hd1 := hrect x1 hx1.1 z hzB (Ne.symm h1)
        have hd2 := hrect x2 hx2.1 z hzB (Ne.symm h2)
        cases hzi : z i <;> cases h1i : x1 i <;> cases h2i : x2 i <;> simp_all

/-- **Strict leaf lower bound for the universal relation `U_m`.** For `m ≥ 2`, every protocol
solving `UnivRel m` has strictly more than `2 ^ (m - 1)` leaves. -/
theorem minLeaves_univRel_gt {m : ℕ} (hm : 2 ≤ m) :
    (2 ^ (m - 1) : ℕ∞) < minLeaves (UnivRel m) Set.univ Set.univ := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
  rw [show k + 1 - 1 = k by omega]
  have hsol : ∃ p : KWProtocol (Fin (k + 1)), p.Solves (UnivRel (k + 1)) Set.univ Set.univ :=
    ⟨univRelBitByBit k, solves_univRelBitByBit k⟩
  obtain ⟨p, hp, hmin⟩ := exists_solves_leafCount_eq_minLeaves hsol
  rw [← hmin]
  norm_cast
  by_contra hle
  have hp_le : p.leafCount ≤ 2 ^ k := Nat.le_of_not_lt hle
  let D : Fin p.leafCount → Finset (BitString (k + 1)) := fun i =>
    Finset.univ.filter fun x => x ∈ p.leafAlice i ∧ x ∈ p.leafBob i
  have hrect : ∀ i : Fin p.leafCount, ∀ x ∈ p.leafAlice i, ∀ y ∈ p.leafBob i,
      x ≠ y → x (p.leafOutput i) ≠ y (p.leafOutput i) := fun i x hx y hy hne => by
    have hrun := Protocol.run_eq_leafOutput hx hy
    rw [← hrun]
    exact hp x trivial y trivial hne
  have hD_le : ∀ i : Fin p.leafCount, (D i).card ≤ 2 := fun i =>
    univRel_rect_diag_card_le_two (hrect i)
  have hD_cover : 2 ^ (k + 1) ≤ ∑ i : Fin p.leafCount, (D i).card := by
    have hcard_univ : (Finset.univ : Finset (BitString (k + 1))).card = 2 ^ (k + 1) := by
      simp
    rw [← hcard_univ]
    have hsub : (Finset.univ : Finset (BitString (k + 1))) ⊆ Finset.univ.biUnion D := fun x _ =>
      Finset.mem_biUnion.2 ⟨p.leaf x x, Finset.mem_univ _,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Protocol.mem_leafAlice_leaf,
          Protocol.mem_leafBob_leaf⟩⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hD_sum_le : ∑ i : Fin p.leafCount, (D i).card ≤ 2 * p.leafCount := by
    calc ∑ i : Fin p.leafCount, (D i).card ≤ ∑ _i : Fin p.leafCount, 2 :=
          Finset.sum_le_sum fun i _ => hD_le i
      _ = 2 * p.leafCount := by simp [Nat.mul_comm]
  have hsum_eq : ∑ i : Fin p.leafCount, (D i).card = 2 * p.leafCount := by
    rw [Nat.pow_succ] at hD_cover
    omega
  have hp_eq : p.leafCount = 2 ^ k := by
    rw [Nat.pow_succ] at hD_cover
    omega
  have hall_two : ∀ i : Fin p.leafCount, (D i).card = 2 := by
    intro i
    by_contra hne2
    have hlt2 : (D i).card < 2 := Nat.lt_of_le_of_ne (hD_le i) hne2
    have hlt_sum : ∑ j : Fin p.leafCount, (D j).card < ∑ _j : Fin p.leafCount, 2 :=
      Finset.sum_lt_sum (fun j _ => hD_le j) ⟨i, Finset.mem_univ i, hlt2⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt_sum
    omega
  let Rfin : Fin p.leafCount → Finset (BitString (k + 1) × BitString (k + 1)) := fun i =>
    (Finset.univ.filter fun x => x ∈ p.leafAlice i) ×ˢ
    (Finset.univ.filter fun y => y ∈ p.leafBob i)
  have hR_card : ∀ i : Fin p.leafCount, (Rfin i).card = 4 := by
    intro i
    have htight := univRel_rect_eq_two_tight (hrect i) (hall_two i)
    have hA : (Finset.univ.filter fun x => x ∈ p.leafAlice i) = D i := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, D]; exact (htight x).1
    have hB : (Finset.univ.filter fun y => y ∈ p.leafBob i) = D i := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, D]; exact (htight y).2
    simp only [Rfin, Finset.card_product, hA, hB, hall_two i]
  have hsq_cover : (Finset.univ : Finset (BitString (k + 1) × BitString (k + 1))).card ≤
      ∑ i : Fin p.leafCount, (Rfin i).card := by
    have hsub : (Finset.univ : Finset (BitString (k + 1) × BitString (k + 1))) ⊆
        Finset.univ.biUnion Rfin := fun ⟨x, y⟩ _ =>
      Finset.mem_biUnion.2 ⟨p.leaf x y, Finset.mem_univ _,
        Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, Protocol.mem_leafAlice_leaf⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, Protocol.mem_leafBob_leaf⟩⟩⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  simp only [hR_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, hp_eq] at hsq_cover
  have hk1 : 1 ≤ k := by omega
  have h2ge : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right two_pos hk1
  rw [Nat.pow_succ] at hsq_cover
  nlinarith

/-- **Communication depth lower bound for `U_m`.**
For all `m ≥ 2`, `m ≤ ecomplexity (UnivRel m)`. -/
theorem ecomplexity_univRel_ge {m : ℕ} (hm : 2 ≤ m) :
    (m : ℕ∞) ≤ Protocol.ecomplexity (UnivRel m) Set.univ Set.univ := by
  have hsol : ∃ p : KWProtocol (Fin m), p.Solves (UnivRel m) Set.univ Set.univ :=
    exists_solves_univRel (by omega)
  have hgt := minLeaves_univRel_gt hm
  have hle := minLeaves_le_two_pow_ecomplexity hsol
  obtain ⟨p, hp, hpd⟩ := Protocol.exists_solves_depth_eq_ecomplexity hsol
  rw [← hpd] at hle ⊢
  rw [ENat.toNat_natCast] at hle
  have hlt : (2 ^ (m - 1) : ℕ∞) < (2 ^ p.depth : ℕ∞) := lt_of_lt_of_le hgt hle
  have hlt' : 2 ^ (m - 1) < 2 ^ p.depth := by exact_mod_cast hlt
  have hexp : m - 1 < p.depth := (Nat.pow_lt_pow_iff_right one_lt_two).1 hlt'
  exact_mod_cast (by omega : m ≤ p.depth)

/-- Exact communication complexity of `U_2`: `ecomplexity (UnivRel 2) = 2`. -/
theorem ecomplexity_univRel_two : Protocol.ecomplexity (UnivRel 2) Set.univ Set.univ = 2 := by
  refine le_antisymm ?_ (ecomplexity_univRel_ge le_rfl)
  exact (Protocol.ecomplexity_le_depth (solves_univRelBitByBit 1)).trans_eq
    (by simp [depth_univRelBitByBit])

/-- One-round upper bound for `U_m` (`m ≥ 1`): Alice sends all `m` bits of `x` and Bob sends a
differing coordinate in `⌈log₂ m⌉` bits. -/
theorem ecomplexity_univRel_le_add_clog {m : ℕ} (hm : 1 ≤ m) :
    Protocol.ecomplexity (UnivRel m) Set.univ Set.univ ≤ (m + Nat.clog 2 m : ℕ) := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let findDiff (x y : BitString m) : Fin m :=
    if h : ∃ i : Fin m, x i ≠ y i then Classical.choose h else ⟨0, hm⟩
  let P : KWProtocol (Fin m) :=
    Protocol.aliceSend m id fun x' =>
      Protocol.bobSend (Nat.clog 2 m) (fun y => BitString.indexBits (findDiff x' y))
        fun w => Protocol.output (Function.invFun BitString.indexBits w)
  have hsol : P.Solves (UnivRel m) Set.univ Set.univ := by
    intro x _ y _ hne
    simp only [P, Protocol.run_aliceSend, id, Protocol.run_bobSend, Protocol.run_output]
    rw [Function.leftInverse_invFun BitString.indexBits_injective]
    have hex : ∃ i : Fin m, x i ≠ y i := by
      by_contra hnot
      apply hne; funext i; by_contra hdi; exact hnot ⟨i, hdi⟩
    simp only [findDiff, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  have hd : P.depth ≤ m + Nat.clog 2 m :=
    Protocol.depth_aliceSend_le fun x' =>
      Protocol.depth_bobSend_le (d := 0) fun _ => le_rfl
  exact (Protocol.ecomplexity_le_depth hsol).trans (by exact_mod_cast hd)

/-- Iterated block upper bound for `U_m` (`m ≥ 1`):
`ecomplexity (UnivRel m) ≤ m + 1 + ⌈log₂ ⌈log₂ m⌉⌉`. -/
theorem ecomplexity_univRel_le_iter {m : ℕ} (hm : 1 ≤ m) :
    Protocol.ecomplexity (UnivRel m) Set.univ Set.univ ≤
      (m + 1 + Nat.clog 2 (Nat.clog 2 m) : ℕ) := by
  classical
  by_cases hm2 : m ≤ 2
  · rcases Nat.lt_or_eq_of_le hm2 with hm1 | rfl
    · have : m = 1 := by omega
      subst this
      rw [ecomplexity_univRel_one]
      exact zero_le
    · rw [ecomplexity_univRel_two]
      exact_mod_cast (by omega : 2 ≤ 2 + 1 + Nat.clog 2 (Nat.clog 2 2))
  · have hm3 : 3 ≤ m := by omega
    let r := Nat.clog 2 m
    have hr_pos : 1 ≤ r := by
      have : 0 < Nat.clog 2 m := (Nat.lt_clog_iff_pow_lt one_lt_two).2 (by omega)
      omega
    have hr_lt : r < m := by
      have hlt_pow : ∀ k ≥ 3, k < 2 ^ (k - 1) := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
          rcases Nat.eq_or_lt_of_le hk with heq | hgt
          · have hk2 : k = 2 := by omega
            subst hk2; norm_num
          · have hk3 : 3 ≤ k := by omega
            have := ih hk3
            have hm1 : k - 1 + 1 = k := by omega
            rw [Nat.add_sub_cancel, ← hm1, Nat.pow_add, Nat.pow_one]
            omega
      have hr_le : r ≤ m - 1 :=
        (Nat.clog_le_iff_le_pow one_lt_two).2 (Nat.le_of_lt (hlt_pow m hm3))
      omega
    let p := m - r
    have hp_pos : 1 ≤ p := by omega
    have : Nonempty (Fin p) := ⟨⟨0, hp_pos⟩⟩
    have : Nonempty (Fin r) := ⟨⟨0, hr_pos⟩⟩
    let prefOf (x : BitString m) : BitString p := fun i => x ⟨i.val, by omega⟩
    let suffOf (x : BitString m) : BitString r := fun j => x ⟨p + j.val, by omega⟩
    let findPref (a b : BitString p) : Fin p :=
      if h : ∃ i : Fin p, a i ≠ b i then Classical.choose h else ⟨0, hp_pos⟩
    let findSuff (a b : BitString r) : Fin r :=
      if h : ∃ j : Fin r, a j ≠ b j then Classical.choose h else ⟨0, hr_pos⟩
    let subU : KWProtocol (Fin m) :=
      (Protocol.aliceSend r suffOf fun sx =>
        Protocol.bobSend (Nat.clog 2 r) (fun y => BitString.indexBits (findSuff sx (suffOf y)))
          fun w => Protocol.output (Function.invFun BitString.indexBits w)).map
        fun j : Fin r => (⟨p + j.val, by omega⟩ : Fin m)
    let P : KWProtocol (Fin m) :=
      Protocol.aliceSend p prefOf fun px =>
        Protocol.bob (fun y => decide (px = prefOf y))
          ((Protocol.bobSend (Nat.clog 2 p)
            (fun y => BitString.indexBits (findPref px (prefOf y)))
            fun w => Protocol.output (Function.invFun BitString.indexBits w)).map
            fun i : Fin p => (⟨i.val, by omega⟩ : Fin m))
          subU
    have hsol : P.Solves (UnivRel m) Set.univ Set.univ := by
      intro x _ y _ hne
      simp only [P, Protocol.run_aliceSend, Protocol.run_bob]
      by_cases hmatch : prefOf x = prefOf y
      · simp only [decide_eq_true hmatch, Bool.cond_true, subU, Protocol.run_map,
          Protocol.run_aliceSend, Protocol.run_bobSend, Protocol.run_output]
        have hinv : Function.invFun BitString.indexBits
            (BitString.indexBits (findSuff (suffOf x) (suffOf y))) =
            findSuff (suffOf x) (suffOf y) :=
          Function.leftInverse_invFun BitString.indexBits_injective _
        have hsne : suffOf x ≠ suffOf y := by
          intro heq
          apply hne; funext i
          by_cases hip : i.val < p
          · exact congrFun hmatch ⟨i.val, hip⟩
          · have hij : i.val - p < r := by have := i.isLt; omega
            have hsame : (⟨p + (i.val - p), by omega⟩ : Fin m) = i :=
              Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hip))
            have hj := congrFun heq ⟨i.val - p, hij⟩
            simpa [suffOf, hsame] using hj
        have hex : ∃ j : Fin r, suffOf x j ≠ suffOf y j := by
          by_contra hnot
          apply hsne; funext j; by_contra hdj; exact hnot ⟨j, hdj⟩
        have hf_eq : findSuff (suffOf x) (suffOf y) = Classical.choose hex := by
          simp only [findSuff, hex, ↓reduceDIte]
        have hfin : (⟨p + (Function.invFun BitString.indexBits
            (BitString.indexBits (findSuff (suffOf x) (suffOf y)))).val, by omega⟩ : Fin m) =
            ⟨p + (Classical.choose hex).val, by omega⟩ :=
          congrArg (fun j : Fin r => (⟨p + j.val, by omega⟩ : Fin m)) (hinv.trans hf_eq)
        rw [hfin]
        exact Classical.choose_spec hex
      · simp only [decide_eq_false hmatch, Bool.cond_false, Protocol.run_map,
          Protocol.run_bobSend, Protocol.run_output]
        have hinv : Function.invFun BitString.indexBits
            (BitString.indexBits (findPref (prefOf x) (prefOf y))) =
            findPref (prefOf x) (prefOf y) :=
          Function.leftInverse_invFun BitString.indexBits_injective _
        have hex : ∃ i : Fin p, prefOf x i ≠ prefOf y i := by
          by_contra hnot
          apply hmatch; funext i; by_contra hdi; exact hnot ⟨i, hdi⟩
        have hf_eq : findPref (prefOf x) (prefOf y) = Classical.choose hex := by
          simp only [findPref, hex, ↓reduceDIte]
        have hfin : (⟨(Function.invFun BitString.indexBits
            (BitString.indexBits (findPref (prefOf x) (prefOf y)))).val, by omega⟩ : Fin m) =
            ⟨(Classical.choose hex).val, by omega⟩ :=
          congrArg (fun i : Fin p => (⟨i.val, by omega⟩ : Fin m)) (hinv.trans hf_eq)
        rw [hfin]
        exact Classical.choose_spec hex
    have hsub_d : subU.depth ≤ r + Nat.clog 2 r := by
      simp only [subU, Protocol.depth_map]
      exact Protocol.depth_aliceSend_le fun _ => Protocol.depth_bobSend_le (d := 0) fun _ => le_rfl
    have hclog_p : Nat.clog 2 p ≤ r := Nat.clog_mono_right 2 (by omega)
    have hd : P.depth ≤ m + 1 + Nat.clog 2 r := by
      refine (Protocol.depth_aliceSend_le (d := max (Nat.clog 2 p) (r + Nat.clog 2 r) + 1)
        fun px => ?_).trans (by omega)
      simp only [Protocol.depth_bob, Protocol.depth_map]
      have h1 : (Protocol.bobSend (X := BitString m) (Nat.clog 2 p)
          (fun y => BitString.indexBits (findPref px (prefOf y)))
          fun w => Protocol.output (Function.invFun BitString.indexBits w)).depth ≤
          Nat.clog 2 p :=
        Protocol.depth_bobSend_le (d := 0) fun _ => le_rfl
      omega
    exact (Protocol.ecomplexity_le_depth hsol).trans (by exact_mod_cast hd)

/-- General composition `U_m ⋄ R` of the universal relation `U_m` with a promise search relation
`(P, R)`: Alice gets `(a, X)`, Bob gets `(b, Y)`, promised `a ≠ b` and every row satisfies `P`,
and output `(i, o)` must satisfy `a i ≠ b i` and `R (X i) (Y i) o`. -/
def UnivCompRel (m : ℕ) {X Y Z : Type*} (P : X → Y → Prop) (R : X → Y → Z → Prop) :
    (BitString m × (Fin m → X)) → (BitString m × (Fin m → Y)) → Fin m × Z → Prop :=
  PromiseRel
    (fun ax by_ => ax.1 ≠ by_.1 ∧ ∀ r : Fin m, P (ax.2 r) (by_.2 r))
    (fun ax by_ out => DiffersAt ax.1 by_.1 out.1 ∧ R (ax.2 out.1) (by_.2 out.1) out.2)

/-- Composition of two universal relations `U_m ⋄ U_k`. -/
def UnivComp (m k : ℕ) :
    (BitString m × (Fin m → BitString k)) →
    (BitString m × (Fin m → BitString k)) →
    Fin m × Fin k → Prop :=
  UnivCompRel m (· ≠ ·) DiffersAt

/-- Protocol composition upper bound for `U_m ⋄ R`:
`ecomplexity (U_m ⋄ R) ≤ ecomplexity U_m + ecomplexity R`. -/
theorem ecomplexity_univCompRel_le {m : ℕ} {X Y Z : Type*}
    (P : X → Y → Prop) (R : X → Y → Z → Prop) :
    Protocol.ecomplexity (UnivCompRel m P R) Set.univ Set.univ ≤
      Protocol.ecomplexity (UnivRel m) Set.univ Set.univ +
        Protocol.ecomplexity (PromiseRel P R) Set.univ Set.univ := by
  by_cases hU : ∃ pu : KWProtocol (Fin m), pu.Solves (UnivRel m) Set.univ Set.univ
  · by_cases hR : ∃ pr : Protocol X Y Z, pr.Solves (PromiseRel P R) Set.univ Set.univ
    · obtain ⟨pu, hpu, hdu⟩ := Protocol.exists_solves_depth_eq_ecomplexity hU
      obtain ⟨pr, hpr, hdr⟩ := Protocol.exists_solves_depth_eq_ecomplexity hR
      let liftedU : Protocol (BitString m × (Fin m → X)) (BitString m × (Fin m → Y)) (Fin m) :=
        pu.comap Prod.fst Prod.fst
      let comb : Protocol (BitString m × (Fin m → X)) (BitString m × (Fin m → Y)) (Fin m × Z) :=
        liftedU.bind fun i => (pr.comap (fun ax => ax.2 i) (fun by_ => by_.2 i)).map fun o => (i, o)
      have hsol : comb.Solves (UnivCompRel m P R) Set.univ Set.univ := by
        rintro ⟨a, Xvec⟩ _ ⟨b, Yvec⟩ _ ⟨hne, hall⟩
        simp only [comb, liftedU, Protocol.run_bind, Protocol.run_map, Protocol.run_comap]
        exact ⟨hpu a trivial b trivial hne,
          hpr (Xvec (pu.run a b)) trivial (Yvec (pu.run a b)) trivial (hall (pu.run a b))⟩
      have hd : comb.depth ≤ pu.depth + pr.depth :=
        (Protocol.depth_bind_le (d := pr.depth) fun _ => by simp).trans (by simp [liftedU])
      rw [← hdu, ← hdr]
      exact (Protocol.ecomplexity_le_depth hsol).trans (by exact_mod_cast hd)
    · have htop : Protocol.ecomplexity (PromiseRel P R) Set.univ Set.univ = ⊤ :=
        not_ne_iff.1 fun h => hR (Protocol.ecomplexity_ne_top_iff.1 h)
      rw [htop, add_top]; exact le_top
  · have htop : Protocol.ecomplexity (UnivRel m) Set.univ Set.univ = ⊤ :=
      not_ne_iff.1 fun h => hU (Protocol.ecomplexity_ne_top_iff.1 h)
    rw [htop, top_add]; exact le_top

/-! ### `ZMod 2` Involution Factorization Rank Bound and Tight Lower Bound for `U_m ⋄ U_k` -/

/-- Characteristic-2 identity in `ZMod 2`. -/
theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  have h1 : x + x = 2 * x := by ring
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h1, h2, zero_mul]

/-- **Involution matrix factorization bound over `ZMod 2`.** If `M * M = 1` and `M = P * Q` across
index type `Idx`, then `Fintype.card Ω ≤ Fintype.card Idx`. -/
theorem card_le_of_inv_factor {Ω Idx : Type*} [Fintype Ω] [Fintype Idx] [DecidableEq Ω]
    (M : Matrix Ω Ω (ZMod 2)) (hM : M * M = 1)
    (P : Matrix Ω Idx (ZMod 2)) (Q : Matrix Idx Ω (ZMod 2)) (hPQ : M = P * Q) :
    Fintype.card Ω ≤ Fintype.card Idx := by
  classical
  let φ : (Ω → ZMod 2) → (Idx → ZMod 2) := fun v s => ∑ q : Ω, Q s q * v q
  have hinj : Function.Injective φ := by
    intro v₁ v₂ hφ
    funext p
    have hM_mul : ∀ (v : Ω → ZMod 2) (r : Ω), ∑ q : Ω, M r q * v q =
        ∑ s : Idx, P r s * φ v s := fun v r => by
      calc ∑ q : Ω, M r q * v q
          = ∑ q : Ω, (∑ s : Idx, P r s * Q s q) * v q :=
            Finset.sum_congr rfl fun q _ => by rw [hPQ, Matrix.mul_apply]
        _ = ∑ q : Ω, ∑ s : Idx, P r s * (Q s q * v q) :=
            Finset.sum_congr rfl fun q _ => by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ s : Idx, ∑ q : Ω, P r s * (Q s q * v q) := Finset.sum_comm
        _ = ∑ s : Idx, P r s * φ v s :=
            Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
    have hMM : ∀ v : Ω → ZMod 2, ∑ r : Ω, M p r * (∑ q : Ω, M r q * v q) = v p := fun v => by
      calc ∑ r : Ω, M p r * (∑ q : Ω, M r q * v q)
          = ∑ r : Ω, ∑ q : Ω, (M p r * M r q) * v q :=
            Finset.sum_congr rfl fun _ _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ q : Ω, (∑ r : Ω, M p r * M r q) * v q := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul ..).symm
        _ = ∑ q : Ω, (if p = q then (1 : ZMod 2) else 0) * v q :=
            Finset.sum_congr rfl fun q _ => by
              have h1 : (∑ r : Ω, M p r * M r q) = (1 : Matrix Ω Ω (ZMod 2)) p q := by
                rw [← Matrix.mul_apply, hM]
              rw [h1, Matrix.one_apply]
        _ = v p := by simp
    have hcongr : (∑ r : Ω, M p r * ∑ q : Ω, M r q * v₁ q) =
        (∑ r : Ω, M p r * ∑ q : Ω, M r q * v₂ q) :=
      Finset.sum_congr rfl fun r _ => by rw [hM_mul v₁ r, hM_mul v₂ r, hφ]
    rw [← hMM v₁, ← hMM v₂, hcongr]
  have hpow := Fintype.card_le_of_injective φ hinj
  simp only [Fintype.card_fun, ZMod.card] at hpow
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp hpow

/-- Sum-of-factorizations form of `card_le_of_inv_factor`: if an involution matrix `M` over
`ZMod 2` decomposes as a sum of `L` matrices each of rank at most `B`, then
`Fintype.card Ω ≤ L * B`. -/
theorem card_le_of_sum_factor {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (M : Matrix Ω Ω (ZMod 2)) (hM : M * M = 1) (B L : ℕ)
    (P : Fin L → Matrix Ω (Fin B) (ZMod 2))
    (Q : Fin L → Matrix (Fin B) Ω (ZMod 2))
    (hsum : ∀ p q : Ω, M p q = ∑ s : Fin L, (P s * Q s) p q) :
    Fintype.card Ω ≤ L * B := by
  let P' : Matrix Ω (Fin L × Fin B) (ZMod 2) := fun p sb => P sb.1 p sb.2
  let Q' : Matrix (Fin L × Fin B) Ω (ZMod 2) := fun sb q => Q sb.1 sb.2 q
  have hPQ : M = P' * Q' := by
    ext p q
    rw [hsum p q, Matrix.mul_apply, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun s _ => Matrix.mul_apply
  simpa [Fintype.card_prod] using card_le_of_inv_factor M hM P' Q' hPQ

private theorem neq_involution_sum {d : ℕ} (hd : 1 ≤ d) (u v : BitString d) :
    (∑ w : BitString d,
      (if u = w then (0 : ZMod 2) else 1) * (if w = v then (0 : ZMod 2) else 1)) =
      if u = v then 1 else 0 := by
  have h1 : ∀ x y : BitString d,
      (if x = y then (0 : ZMod 2) else 1) = 1 + (if x = y then (1 : ZMod 2) else 0) := by
    intro x y
    by_cases h : x = y
    · simp only [h, ↓reduceIte]; exact (zmod2_add_self 1).symm
    · simp only [h, ↓reduceIte, add_zero]
  have hsum_one : (∑ _w : BitString d, (1 : ZMod 2)) = 0 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, mul_one]
    have hsplit : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
    have heven : 2 ^ d = 2 * 2 ^ (d - 1) := by
      conv_lhs => rw [hsplit]
      rw [Nat.pow_succ, mul_comm]
    rw [heven, Nat.cast_mul]
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := rfl
    rw [h2, zero_mul]
  have hsum_l : (∑ w : BitString d, (if u = w then (1 : ZMod 2) else 0)) = 1 := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro w _ hwu; simp [hwu.symm]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  have hsum_r : (∑ w : BitString d, (if w = v then (1 : ZMod 2) else 0)) = 1 := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro w _ hwv; simp [hwv]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  have hsum_lr : (∑ w : BitString d,
      (if u = w then (1 : ZMod 2) else 0) * (if w = v then (1 : ZMod 2) else 0)) =
      if u = v then 1 else 0 := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro w _ hwu; simp [hwu.symm]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  calc ∑ w : BitString d,
        (if u = w then (0 : ZMod 2) else 1) * (if w = v then (0 : ZMod 2) else 1)
      = ∑ w : BitString d,
          ((1 : ZMod 2) + (if u = w then 1 else 0) + (if w = v then 1 else 0) +
            (if u = w then (1 : ZMod 2) else 0) * (if w = v then (1 : ZMod 2) else 0)) :=
        Finset.sum_congr rfl fun w _ => by rw [h1 u w, h1 w v]; ring
    _ = (∑ _w : BitString d, (1 : ZMod 2)) +
          (∑ w : BitString d, if u = w then 1 else 0) +
          (∑ w : BitString d, if w = v then 1 else 0) +
          ∑ w : BitString d,
            (if u = w then (1 : ZMod 2) else 0) * (if w = v then (1 : ZMod 2) else 0) := by
        simp only [Finset.sum_add_distrib]
    _ = if u = v then 1 else 0 := by
        rw [hsum_one, hsum_l, hsum_r, hsum_lr, zero_add]
        have h11 : (1 : ZMod 2) + 1 = 0 := zmod2_add_self 1
        by_cases huv : u = v <;> simp [huv, h11]

/-- Kronecker off-diagonal matrix `(J_{2^m} + I_{2^m}) ⊗ (J_{2^k} + I_{2^k})^{⊗ m}` over
`ZMod 2`: supported exactly on the promise domain of `U_m ⋄ U_k`. -/
def univCompMatrix (m k : ℕ) :
    Matrix (BitString m × (Fin m → BitString k))
      (BitString m × (Fin m → BitString k)) (ZMod 2) :=
  fun p q => (if p.1 = q.1 then 0 else 1) * ∏ r : Fin m, (if p.2 r = q.2 r then 0 else 1)

/-- For `m ≥ 1` and `k ≥ 1`, `univCompMatrix m k` is an involution over `ZMod 2`. -/
theorem univCompMatrix_sq_eq_one {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    univCompMatrix m k * univCompMatrix m k = 1 := by
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  have hterm : ∀ z1 : BitString m,
      (∑ z2 : Fin m → BitString k, univCompMatrix m k p (z1, z2) * univCompMatrix m k (z1, z2) q) =
      ((if p.1 = z1 then (0 : ZMod 2) else 1) * (if z1 = q.1 then 0 else 1)) *
        ∑ z2 : Fin m → BitString k,
          ∏ r : Fin m,
            ((if p.2 r = z2 r then (0 : ZMod 2) else 1) * (if z2 r = q.2 r then 0 else 1)) := by
    intro z1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z2 _ => ?_
    simp only [univCompMatrix]
    have hassoc :
        ((if p.1 = z1 then (0 : ZMod 2) else 1) * ∏ r : Fin m, (if p.2 r = z2 r then 0 else 1)) *
        ((if z1 = q.1 then 0 else 1) * ∏ r : Fin m, (if z2 r = q.2 r then 0 else 1)) =
        ((if p.1 = z1 then 0 else 1) * (if z1 = q.1 then 0 else 1)) *
        ((∏ r : Fin m, (if p.2 r = z2 r then 0 else 1)) *
          ∏ r : Fin m, (if z2 r = q.2 r then 0 else 1)) := by ring
    rw [hassoc, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Finset.sum_mul]
  have hout : (∑ z1 : BitString m,
      (if p.1 = z1 then (0 : ZMod 2) else 1) * (if z1 = q.1 then 0 else 1)) =
      if p.1 = q.1 then 1 else 0 := neq_involution_sum hm p.1 q.1
  let f : Fin m → BitString k → ZMod 2 := fun r w =>
    (if p.2 r = w then 0 else 1) * (if w = q.2 r then 0 else 1)
  have hin : (∑ z2 : Fin m → BitString k,
      ∏ r : Fin m, ((if p.2 r = z2 r then (0 : ZMod 2) else 1) * (if z2 r = q.2 r then 0 else 1))) =
      if p.2 = q.2 then 1 else 0 := by
    calc (∑ z2 : Fin m → BitString k,
            ∏ r : Fin m,
              ((if p.2 r = z2 r then (0 : ZMod 2) else 1) * (if z2 r = q.2 r then 0 else 1)))
        = ∏ r : Fin m, ∑ w : BitString k, f r w := (Fintype.prod_sum f).symm
      _ = ∏ r : Fin m, (if p.2 r = q.2 r then (1 : ZMod 2) else 0) :=
          Finset.prod_congr rfl fun r _ => neq_involution_sum hk (p.2 r) (q.2 r)
      _ = if p.2 = q.2 then 1 else 0 := by
          by_cases h2 : p.2 = q.2
          · simp only [h2, ↓reduceIte]
            exact Finset.prod_eq_one fun r _ => by simp
          · have hex : ∃ r : Fin m, p.2 r ≠ q.2 r := by
              by_contra hnot; apply h2; funext r; by_contra hdr; exact hnot ⟨r, hdr⟩
            rcases hex with ⟨r, hr⟩
            simp only [h2, ↓reduceIte]
            exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
  rw [hout, hin]
  by_cases hpq : p = q
  · subst hpq; simp
  · have hne : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
      by_contra hnot; apply hpq
      exact Prod.ext (by_contra fun h1 => hnot (Or.inl h1)) (by_contra fun h2 => hnot (Or.inr h2))
    rcases hne with h1 | h2
    · simp [hpq, h1]
    · simp [hpq, h2]

private theorem tailIdx_card {m : ℕ} (i₀ : Fin m) :
    Fintype.card { i : Fin m // i ≠ i₀ } = m - 1 := by
  rw [Fintype.card_subtype, Finset.filter_ne']
  simp only [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]

private theorem univComp_leaf_factor_sum {m k : ℕ} (i₀ : Fin m) (j₀ : Fin k)
    (a b : BitString m) (X Y : Fin m → BitString k) :
    (∑ idx : Bool × Bool × ({ r : Fin m // r ≠ i₀ } → BitString k),
      ((if a i₀ = idx.1 then (1 : ZMod 2) else 0) * (if X i₀ j₀ = idx.2.1 then 1 else 0) *
        ∏ r : { r : Fin m // r ≠ i₀ }, (if X r.1 = idx.2.2 r then 0 else 1)) *
      ((if b i₀ = !idx.1 then (1 : ZMod 2) else 0) * (if Y i₀ j₀ = !idx.2.1 then 1 else 0) *
        ∏ r : { r : Fin m // r ≠ i₀ }, (if idx.2.2 r = Y r.1 then 1 else 0))) =
    (if a i₀ = b i₀ then (0 : ZMod 2) else 1) *
    (if X i₀ j₀ = Y i₀ j₀ then (0 : ZMod 2) else 1) *
    ∏ r : { r : Fin m // r ≠ i₀ }, (if X r.1 = Y r.1 then (0 : ZMod 2) else 1) := by
  let Tail := { r : Fin m // r ≠ i₀ }
  let gfn : Tail → BitString k → ZMod 2 := fun r w =>
    (if X r.1 = w then 0 else 1) * (if w = Y r.1 then 1 else 0)
  have htail : (∑ Z : Tail → BitString k,
      (∏ r : Tail, (if X r.1 = Z r then (0 : ZMod 2) else 1)) *
      (∏ r : Tail, (if Z r = Y r.1 then (1 : ZMod 2) else 0))) =
      ∏ r : Tail, (if X r.1 = Y r.1 then (0 : ZMod 2) else 1) := by
    calc (∑ Z : Tail → BitString k,
            (∏ r : Tail, (if X r.1 = Z r then (0 : ZMod 2) else 1)) *
            (∏ r : Tail, (if Z r = Y r.1 then (1 : ZMod 2) else 0)))
        = ∑ Z : Tail → BitString k, ∏ r : Tail, gfn r (Z r) :=
          Finset.sum_congr rfl fun Z _ => by rw [Finset.prod_mul_distrib]
      _ = ∏ r : Tail, ∑ w : BitString k, gfn r w := (Fintype.prod_sum gfn).symm
      _ = ∏ r : Tail, (if X r.1 = Y r.1 then (0 : ZMod 2) else 1) := by
          refine Finset.prod_congr rfl fun r _ => ?_
          rw [Finset.sum_eq_single (Y r.1)]
          · simp [gfn]
          · intro w _ hwy; simp [gfn, hwy]
          · intro hy; exact absurd (Finset.mem_univ _) hy
  have hbool1 : (∑ c₁ : Bool,
      (if a i₀ = c₁ then (1 : ZMod 2) else 0) * (if b i₀ = !c₁ then 1 else 0)) =
      if a i₀ = b i₀ then 0 else 1 := by
    cases a i₀ <;> cases b i₀ <;> simp
  have hbool2 : (∑ c₂ : Bool,
      (if X i₀ j₀ = c₂ then (1 : ZMod 2) else 0) * (if Y i₀ j₀ = !c₂ then 1 else 0)) =
      if X i₀ j₀ = Y i₀ j₀ then 0 else 1 := by
    cases X i₀ j₀ <;> cases Y i₀ j₀ <;> simp
  rw [Fintype.sum_prod_type]
  calc ∑ c₁ : Bool, ∑ p2 : Bool × (Tail → BitString k),
        ((if a i₀ = c₁ then (1 : ZMod 2) else 0) * (if X i₀ j₀ = p2.1 then 1 else 0) *
          ∏ r : Tail, (if X r.1 = p2.2 r then 0 else 1)) *
        ((if b i₀ = !c₁ then (1 : ZMod 2) else 0) * (if Y i₀ j₀ = !p2.1 then 1 else 0) *
          ∏ r : Tail, (if p2.2 r = Y r.1 then 1 else 0))
      = (∑ c₁ : Bool, (if a i₀ = c₁ then (1 : ZMod 2) else 0) * (if b i₀ = !c₁ then 1 else 0)) *
        ∑ p2 : Bool × (Tail → BitString k),
          ((if X i₀ j₀ = p2.1 then (1 : ZMod 2) else 0) * (if Y i₀ j₀ = !p2.1 then 1 else 0)) *
          ((∏ r : Tail, (if X r.1 = p2.2 r then (0 : ZMod 2) else 1)) *
            (∏ r : Tail, (if p2.2 r = Y r.1 then (1 : ZMod 2) else 0))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c₁ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = (if a i₀ = b i₀ then (0 : ZMod 2) else 1) *
        ((∑ c₂ : Bool,
            (if X i₀ j₀ = c₂ then (1 : ZMod 2) else 0) * (if Y i₀ j₀ = !c₂ then 1 else 0)) *
          ∑ Z : Tail → BitString k,
            (∏ r : Tail, (if X r.1 = Z r then (0 : ZMod 2) else 1)) *
            (∏ r : Tail, (if Z r = Y r.1 then (1 : ZMod 2) else 0))) := by
        rw [hbool1]
        congr 1
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]
    _ = (if a i₀ = b i₀ then (0 : ZMod 2) else 1) *
        (if X i₀ j₀ = Y i₀ j₀ then (0 : ZMod 2) else 1) *
        ∏ r : Tail, (if X r.1 = Y r.1 then (0 : ZMod 2) else 1) := by
        rw [hbool2, htail, mul_assoc]

open Classical in
private theorem univComp_leaf_rect (m k : ℕ)
    (entryA entryB : Set (BitString m × (Fin m → BitString k)))
    (i₀ : Fin m) (j₀ : Fin k)
    (hmono : ∀ p ∈ entryA, ∀ q ∈ entryB, p.1 ≠ q.1 → (∀ r : Fin m, p.2 r ≠ q.2 r) →
      p.1 i₀ ≠ q.1 i₀ ∧ p.2 i₀ j₀ ≠ q.2 i₀ j₀) :
    ∃ (Ps : Matrix (BitString m × (Fin m → BitString k)) (Fin (4 * (2 ^ k) ^ (m - 1))) (ZMod 2))
      (Qs : Matrix (Fin (4 * (2 ^ k) ^ (m - 1))) (BitString m × (Fin m → BitString k)) (ZMod 2)),
      ∀ p q : BitString m × (Fin m → BitString k),
        (if p ∈ entryA ∧ q ∈ entryB then univCompMatrix m k p q else 0) = (Ps * Qs) p q := by
  let Ω := BitString m × (Fin m → BitString k)
  let B := 4 * (2 ^ k) ^ (m - 1)
  let Tail := { r : Fin m // r ≠ i₀ }
  let Idx := Bool × Bool × (Tail → BitString k)
  have htail_card : Fintype.card Tail = m - 1 := tailIdx_card i₀
  have hcard_idx : Fintype.card Idx = B := by
    simp only [Idx, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, htail_card,
      Fintype.card_fin]
    dsimp only [B]
    ring
  let eIdx : Idx ≃ Fin B := Fintype.equivFinOfCardEq hcard_idx
  let Pidx : Matrix Ω Idx (ZMod 2) := fun p idx =>
    (if p ∈ entryA then 1 else 0) *
    (if p.1 i₀ = idx.1 then 1 else 0) *
    (if p.2 i₀ j₀ = idx.2.1 then 1 else 0) *
    ∏ r : Tail, (if p.2 r.1 = idx.2.2 r then 0 else 1)
  let Qidx : Matrix Idx Ω (ZMod 2) := fun idx q =>
    (if q ∈ entryB then 1 else 0) *
    (if q.1 i₀ = !idx.1 then 1 else 0) *
    (if q.2 i₀ j₀ = !idx.2.1 then 1 else 0) *
    ∏ r : Tail, (if idx.2.2 r = q.2 r.1 then 1 else 0)
  let Ps : Matrix Ω (Fin B) (ZMod 2) := fun p b => Pidx p (eIdx.symm b)
  let Qs : Matrix (Fin B) Ω (ZMod 2) := fun b q => Qidx (eIdx.symm b) q
  refine ⟨Ps, Qs, fun p q => ?_⟩
  have hmul_idx : (Ps * Qs) p q = ∑ idx : Idx, Pidx p idx * Qidx idx q := by
    rw [Matrix.mul_apply]
    exact Fintype.sum_equiv eIdx.symm _ (fun idx => Pidx p idx * Qidx idx q) (fun _ => rfl)
  rw [hmul_idx]
  by_cases hmem : p ∈ entryA ∧ q ∈ entryB
  · simp only [hmem]
    have hsum_rw : (∑ idx : Idx, Pidx p idx * Qidx idx q) =
        (if p.1 i₀ = q.1 i₀ then (0 : ZMod 2) else 1) *
        (if p.2 i₀ j₀ = q.2 i₀ j₀ then (0 : ZMod 2) else 1) *
        ∏ r : Tail, (if p.2 r.1 = q.2 r.1 then (0 : ZMod 2) else 1) := by
      have hrewrite : (∑ idx : Idx, Pidx p idx * Qidx idx q) =
          ∑ idx : Bool × Bool × (Tail → BitString k),
            ((if p.1 i₀ = idx.1 then (1 : ZMod 2) else 0) *
              (if p.2 i₀ j₀ = idx.2.1 then 1 else 0) *
              ∏ r : Tail, (if p.2 r.1 = idx.2.2 r then 0 else 1)) *
            ((if q.1 i₀ = !idx.1 then (1 : ZMod 2) else 0) *
              (if q.2 i₀ j₀ = !idx.2.1 then 1 else 0) *
              ∏ r : Tail, (if idx.2.2 r = q.2 r.1 then 1 else 0)) :=
        Finset.sum_congr rfl fun idx _ => by
          simp only [Pidx, Qidx, hmem.1, hmem.2, ↓reduceIte, one_mul]
      rw [hrewrite, univComp_leaf_factor_sum i₀ j₀ p.1 q.1 p.2 q.2]
    rw [hsum_rw]
    by_cases hp1 : p.1 i₀ = q.1 i₀
    · simp only [hp1, ↓reduceIte, zero_mul]
      by_cases hp_eq : p.1 = q.1
      · simp [univCompMatrix, hp_eq]
      · have hex_row : ∃ r : Fin m, p.2 r = q.2 r := by
          by_contra hnot
          exact absurd hp1 (hmono p hmem.1 q hmem.2 hp_eq (fun r h => hnot ⟨r, h⟩)).1
        rcases hex_row with ⟨r, hr⟩
        have hprod0 : (∏ s : Fin m, (if p.2 s = q.2 s then (0 : ZMod 2) else 1)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
        simp [univCompMatrix, hprod0]
    · have hp_ne : p.1 ≠ q.1 := fun h => hp1 (congrFun h i₀)
      by_cases hj : p.2 i₀ j₀ = q.2 i₀ j₀
      · simp only [hj, ↓reduceIte, mul_zero, zero_mul]
        have hex_row : ∃ r : Fin m, p.2 r = q.2 r := by
          by_contra hnot
          exact absurd hj (hmono p hmem.1 q hmem.2 hp_ne (fun r h => hnot ⟨r, h⟩)).2
        rcases hex_row with ⟨r, hr⟩
        have hprod0 : (∏ s : Fin m, (if p.2 s = q.2 s then (0 : ZMod 2) else 1)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
        simp [univCompMatrix, hprod0]
      · have hi_ne : p.2 i₀ ≠ q.2 i₀ := fun h => hj (congrFun h j₀)
        simp only [univCompMatrix, hp_ne, ↓reduceIte, one_mul, hp1, hj, mul_one]
        rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin m)) _ (Finset.mem_univ i₀)]
        simp only [hi_ne, ↓reduceIte, one_mul]
        exact Finset.prod_subtype (Finset.univ.erase i₀) (fun r => by simp) _
  · simp only [hmem, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun idx _ => ?_
    have hor : p ∉ entryA ∨ q ∉ entryB := by tauto
    rcases hor with hp | hq
    · simp [Pidx, hp]
    · simp [Qidx, hq]

theorem exists_solves_univComp {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∃ p : Protocol (BitString m × (Fin m → BitString k))
      (BitString m × (Fin m → BitString k)) (Fin m × Fin k),
      p.Solves (UnivComp m k) Set.univ Set.univ := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  let Ω := BitString (m' + 1) × (Fin (m' + 1) → BitString (k' + 1))
  let pu := univRelBitByBit m'
  let pk := univRelBitByBit k'
  let comb : Protocol Ω Ω (Fin (m' + 1) × Fin (k' + 1)) :=
    (pu.comap (fun ax : Ω => ax.1) (fun by_ : Ω => by_.1)).bind fun i =>
      (pk.comap (fun ax : Ω => ax.2 i) (fun by_ : Ω => by_.2 i)).map fun o => (i, o)
  refine ⟨comb, fun ⟨a, X⟩ _ ⟨b, Y⟩ _ ⟨hne, hall⟩ => ?_⟩
  simp only [comb, Protocol.run_bind, Protocol.run_map, Protocol.run_comap]
  exact ⟨solves_univRelBitByBit m' a trivial b trivial hne,
    solves_univRelBitByBit k' (X (pu.run a b)) trivial (Y (pu.run a b)) trivial (hall _)⟩

/-- **Unconditional additive leaf lower bound for `U_m ⋄ U_k`.** For all `m ≥ 1` and `k ≥ 1`,
every protocol solving `UnivComp m k` has at least `2 ^ (m + k - 2)` leaves (stated without
subtraction as `2 ^ (m + k) ≤ 4 * minLeaves (UnivComp m k)`). -/
theorem minLeaves_univComp_lb {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (2 ^ (m + k) : ℕ∞) ≤ 4 * minLeaves (UnivComp m k) Set.univ Set.univ := by
  classical
  let Ω := BitString m × (Fin m → BitString k)
  obtain ⟨prot, hprot, hmin⟩ := exists_solves_leafCount_eq_minLeaves (exists_solves_univComp hm hk)
  rw [← hmin]
  norm_cast
  let L := prot.leafCount
  let B := 4 * (2 ^ k) ^ (m - 1)
  have hrec_fact : ∀ s : Fin L, ∃ (Ps : Matrix Ω (Fin B) (ZMod 2))
      (Qs : Matrix (Fin B) Ω (ZMod 2)),
      ∀ p q : Ω, (if p ∈ prot.leafAlice s ∧ q ∈ prot.leafBob s then univCompMatrix m k p q else 0) =
        (Ps * Qs) p q := by
    intro s
    refine univComp_leaf_rect m k (prot.leafAlice s) (prot.leafBob s)
      (prot.leafOutput s).1 (prot.leafOutput s).2 fun p hp q hq hp1 hrows => ?_
    have hrun := Protocol.run_eq_leafOutput hp hq
    have hsol := hprot p trivial q trivial ⟨hp1, hrows⟩
    rw [hrun] at hsol
    exact hsol
  let Ps : Fin L → Matrix Ω (Fin B) (ZMod 2) := fun s => (hrec_fact s).choose
  let Qs : Fin L → Matrix (Fin B) Ω (ZMod 2) := fun s => (hrec_fact s).choose_spec.choose
  have hPsQs : ∀ s : Fin L, ∀ p q,
      (if p ∈ prot.leafAlice s ∧ q ∈ prot.leafBob s then univCompMatrix m k p q else 0) =
        (Ps s * Qs s) p q := fun s => (hrec_fact s).choose_spec.choose_spec
  have hsum_all : ∀ p q : Ω, univCompMatrix m k p q = ∑ s : Fin L, (Ps s * Qs s) p q := by
    intro p q
    calc univCompMatrix m k p q
        = ∑ s : Fin L, if s = prot.leaf p q then univCompMatrix m k p q else 0 := by
          symm
          rw [Finset.sum_eq_single (prot.leaf p q)]
          · simp
          · intro s _ hs; simp [hs]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
      _ = ∑ s : Fin L, (Ps s * Qs s) p q := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← hPsQs s p q]
          by_cases hs : s = prot.leaf p q
          · subst hs
            simp [Protocol.mem_leafAlice_leaf, Protocol.mem_leafBob_leaf]
          · have hnot : ¬(p ∈ prot.leafAlice s ∧ q ∈ prot.leafBob s) := fun h =>
              hs (Protocol.leaf_eq_iff.2 h).symm
            simp [hs, hnot]
  have hcard := card_le_of_sum_factor (univCompMatrix m k)
    (univCompMatrix_sq_eq_one hm hk) B L Ps Qs hsum_all
  have hcard_Ω : Fintype.card Ω = (2 ^ k) ^ (m - 1) * 2 ^ (m + k) := by
    simp only [Ω, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    have hm_split : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
    have hpow_m : (2 ^ k) ^ m = (2 ^ k) ^ (m - 1) * 2 ^ k := by
      conv_lhs => rw [hm_split]; rw [Nat.pow_succ]
    rw [hpow_m, Nat.pow_add]
    ring
  have hrhs_split : L * B = (2 ^ k) ^ (m - 1) * (4 * L) := by simp only [B]; ring
  rw [hcard_Ω, hrhs_split] at hcard
  exact Nat.le_of_mul_le_mul_left hcard (pow_pos (pow_pos two_pos k) _)

/-- **Unconditional additive communication depth lower bound for `U_m ⋄ U_k`.** -/
theorem ecomplexity_univComp_lb {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ((m + k - 2 : ℕ) : ℕ∞) ≤ Protocol.ecomplexity (UnivComp m k) Set.univ Set.univ := by
  have hL := minLeaves_univComp_lb hm hk
  obtain ⟨prot, hprot, hpd⟩ := Protocol.exists_solves_depth_eq_ecomplexity
    (exists_solves_univComp hm hk)
  rw [← hpd]
  have hle : minLeaves (UnivComp m k) Set.univ Set.univ ≤ (2 ^ prot.depth : ℕ∞) :=
    (minLeaves_le_leafCount hprot).trans (by exact_mod_cast prot.leafCount_le_two_pow_depth)
  have h4 : (2 ^ (m + k) : ℕ∞) ≤ 4 * (2 ^ prot.depth : ℕ∞) :=
    hL.trans (mul_le_mul_right hle 4)
  have h4' : 2 ^ (m + k) ≤ 4 * 2 ^ prot.depth := by exact_mod_cast h4
  have hpow_split : 2 ^ (m + k) = 4 * 2 ^ (m + k - 2) := by
    have hmk : m + k = (m + k - 2) + 2 := by omega
    conv_lhs => rw [hmk]
    rw [Nat.pow_add]
    ring
  rw [hpow_split] at h4'
  have hpow_le : 2 ^ (m + k - 2) ≤ 2 ^ prot.depth := Nat.le_of_mul_le_mul_left h4' (by omega)
  exact_mod_cast (Nat.pow_le_pow_iff_right one_lt_two).1 hpow_le

/-- Matching protocol upper bound for `U_m ⋄ U_k`. -/
theorem ecomplexity_univComp_le {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    Protocol.ecomplexity (UnivComp m k) Set.univ Set.univ ≤
      (m + k + 2 + Nat.clog 2 (Nat.clog 2 m) + Nat.clog 2 (Nat.clog 2 k) : ℕ) := by
  have hcomp := ecomplexity_univCompRel_le (m := m) (· ≠ ·) (DiffersAt (ι := Fin k))
  have hm_ub := ecomplexity_univRel_le_iter hm
  have hk_ub := ecomplexity_univRel_le_iter hk
  calc Protocol.ecomplexity (UnivComp m k) Set.univ Set.univ
      ≤ Protocol.ecomplexity (UnivRel m) Set.univ Set.univ +
          Protocol.ecomplexity (UnivRel k) Set.univ Set.univ := hcomp
    _ ≤ (m + 1 + Nat.clog 2 (Nat.clog 2 m) : ℕ) + (k + 1 + Nat.clog 2 (Nat.clog 2 k) : ℕ) :=
        add_le_add hm_ub hk_ub
    _ = (m + k + 2 + Nat.clog 2 (Nat.clog 2 m) + Nat.clog 2 (Nat.clog 2 k) : ℕ) := by
        push_cast; ring

/-- **Unconditional tight additive characterization of `U_m ⋄ U_k`.** -/
theorem ecomplexity_univComp_tight {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ((m + k - 2 : ℕ) : ℕ∞) ≤ Protocol.ecomplexity (UnivComp m k) Set.univ Set.univ ∧
    Protocol.ecomplexity (UnivComp m k) Set.univ Set.univ ≤
      (m + k + 2 + Nat.clog 2 (Nat.clog 2 m) + Nat.clog 2 (Nat.clog 2 k) : ℕ) :=
  ⟨ecomplexity_univComp_lb hm hk, ecomplexity_univComp_le hm hk⟩

/-! ### Unconditional XOR / Parity Gadget Composition Lower Bounds -/

/-- Exact leaf-size lower bound for `parity m ⋄ parity k`:
`(m * k) ^ 2 ≤ formulaSize (parity m ⋄ parity k)`. -/
theorem formulaSize_blockCompose_parity_parity_ge (m k : ℕ) :
    (m * k) ^ 2 ≤ Boolean.formulaSize (blockCompose (parity m) (parity k)) := by
  rw [blockCompose_parity_parity]
  exact Boolean.le_formulaSize_iff.2 fun _ hF => Boolean.sq_le_leafSize_of_computes_parity hF

/-- **Exact depth additivity for `parity (2^a) ⋄ parity (2^b)`.** -/
theorem formulaDepth_blockCompose_parity_two_pow (a b : ℕ) :
    Boolean.formulaDepth (blockCompose (parity (2 ^ a)) (parity (2 ^ b))) =
      Boolean.formulaDepth (parity (2 ^ a)) + Boolean.formulaDepth (parity (2 ^ b)) := by
  rw [blockCompose_parity_parity, ← Nat.pow_add, Boolean.formulaDepth_parity_two_pow,
    Boolean.formulaDepth_parity_two_pow, Boolean.formulaDepth_parity_two_pow]
  ring

/-- **Exact leaf-size multiplicativity for `parity (2^a) ⋄ parity (2^b)`.** -/
theorem formulaSize_blockCompose_parity_two_pow (a b : ℕ) :
    Boolean.formulaSize (blockCompose (parity (2 ^ a)) (parity (2 ^ b))) =
      Boolean.formulaSize (parity (2 ^ a)) * Boolean.formulaSize (parity (2 ^ b)) := by
  have hpow (r : ℕ) : Boolean.formulaSize (parity (2 ^ r)) = (2 ^ r) ^ 2 := by
    obtain ⟨hmem, hle⟩ := Boolean.isLeast_leafSize_parity_two_pow r
    rcases hmem with ⟨F, hF, hFL⟩
    exact le_antisymm ((Boolean.formulaSize_le hF).trans hFL.le)
      (Boolean.le_formulaSize_iff.2 fun _ hG => Boolean.sq_le_leafSize_of_computes_parity hG)
  rw [blockCompose_parity_parity, ← Nat.pow_add, hpow (a + b), hpow a, hpow b, Nat.pow_add, mul_pow]

private theorem card_parity_fiber {k : ℕ} (hk : 1 ≤ k) (b : Bool) :
    (Finset.univ.filter fun u : BitString k => parity k u = b).card = 2 ^ (k - 1) := by
  cases b
  · exact card_filter_parity_eq_false hk
  · exact card_filter_parity_eq_true hk

private theorem card_blockParity_fiber {m k : ℕ} (hk : 1 ≤ k) (a : BitString m) :
    (Finset.univ.filter fun X : BitString (m * k) =>
      (fun i => parity k (BitString.block X i)) = a).card = (2 ^ (k - 1)) ^ m := by
  classical
  let e := BitString.blocksEquiv (α := Bool) (m := m) (k := k)
  let S : Finset (Fin m → BitString k) :=
    Fintype.piFinset fun i => Finset.univ.filter fun u : BitString k => parity k u = a i
  have hcardS : S.card = (2 ^ (k - 1)) ^ m := by
    rw [Fintype.card_piFinset]
    calc ∏ i : Fin m, (Finset.univ.filter fun u : BitString k => parity k u = a i).card
        = ∏ _i : Fin m, 2 ^ (k - 1) := Finset.prod_congr rfl fun i _ => card_parity_fiber hk (a i)
      _ = (2 ^ (k - 1)) ^ m := by simp
  rw [← hcardS]
  refine Finset.card_bij (fun X _ => e X) ?_ (fun _ _ _ _ h => e.injective h) ?_
  · intro X hX
    have hEq := (Finset.mem_filter.1 hX).2
    exact Fintype.mem_piFinset.2 fun i =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, congrFun hEq i⟩
  · intro Z hZ
    refine ⟨e.symm Z, Finset.mem_filter.2 ⟨Finset.mem_univ _, funext fun i => ?_⟩,
      e.apply_symm_apply Z⟩
    have hi := Finset.mem_filter.1 (Fintype.mem_piFinset.1 hZ i)
    simpa [e] using hi.2

private theorem card_preimage_blockParity {m k : ℕ} (hk : 1 ≤ k) (A : Finset (BitString m)) :
    (Finset.univ.filter fun X : BitString (m * k) =>
      (fun i => parity k (BitString.block X i)) ∈ A).card = A.card * (2 ^ (k - 1)) ^ m := by
  classical
  let π : BitString (m * k) → BitString m := fun X i => parity k (BitString.block X i)
  have hfib : (Finset.univ.filter fun X => π X ∈ A).card =
      ∑ a ∈ A, (Finset.univ.filter fun X => π X = a).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := π)
      (fun X hX => (Finset.mem_filter.1 hX).2)]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ ha, h⟩⟩
  rw [hfib]
  calc ∑ a ∈ A, (Finset.univ.filter fun X => π X = a).card
      = ∑ _a ∈ A, (2 ^ (k - 1)) ^ m :=
        Finset.sum_congr rfl fun a _ => card_blockParity_fiber hk a
    _ = A.card * (2 ^ (k - 1)) ^ m := by simp

private theorem block_update_finProdFinEquiv {m k : ℕ} (X : BitString (m * k))
    (i : Fin m) (j : Fin k) (v : Bool) :
    (fun r => parity k (BitString.block (Function.update X (finProdFinEquiv (i, j)) v) r)) =
      Function.update (fun r => parity k (BitString.block X r)) i
        (parity k (Function.update (BitString.block X i) j v)) := by
  funext r
  by_cases hr : r = i
  · subst hr
    simp only [Function.update_self]
    congr 1; funext j'
    by_cases hj : j' = j
    · subst hj; simp [BitString.block]
    · have hne : finProdFinEquiv (r, j') ≠ finProdFinEquiv (r, j) := fun h =>
        hj (congrArg Prod.snd (finProdFinEquiv.injective h))
      simp [BitString.block, hne, hj]
  · simp only [Function.update_of_ne hr]
    congr 1; funext j'
    have hne : finProdFinEquiv (r, j') ≠ finProdFinEquiv (i, j) := fun h =>
      hr (congrArg Prod.fst (finProdFinEquiv.injective h))
    simp [BitString.block, hne]

/-- **Khrapchenko multiplicativity for composition with parity (`f ⋄ parity k`).** For any Boolean
function `f : BooleanFunction m`, any `k ≥ 1`, and any sets `A ⊆ f⁻¹(1)`, `B ⊆ f⁻¹(0)`, the
Khrapchenko lower bound on `f ⋄ parity k` scales by `k ^ 2`:
`k ^ 2 * |E(A, B)| ^ 2 ≤ formulaSize (f ⋄ parity k) * |A| * |B|`. -/
theorem khrapchenko_blockCompose_parity {m k : ℕ} (hk : 1 ≤ k) (f : BooleanFunction m)
    {A B : Finset (BitString m)}
    (hA : ∀ a ∈ A, f a = true) (hB : ∀ b ∈ B, f b = false) :
    k ^ 2 * (hammingEdges A B).card ^ 2 ≤
      Boolean.formulaSize (blockCompose f (parity k)) * A.card * B.card := by
  classical
  let π : BitString (m * k) → BitString m := fun X i => parity k (BitString.block X i)
  let A' : Finset (BitString (m * k)) := Finset.univ.filter fun X => π X ∈ A
  let B' : Finset (BitString (m * k)) := Finset.univ.filter fun X => π X ∈ B
  obtain ⟨F, hFc, hFL⟩ := Boolean.exists_computes_leafSize_eq (blockCompose f (parity k))
  have hKhrap := Formula.sq_card_hammingEdges_le (A := A') (B := B') F
    (fun X hX => by rw [hFc X]; exact hA (π X) (Finset.mem_filter.1 hX).2)
    (fun Y hY => by rw [hFc Y]; exact hB (π Y) (Finset.mem_filter.1 hY).2)
  rw [hFL] at hKhrap
  have hA' : A'.card = A.card * (2 ^ (k - 1)) ^ m := card_preimage_blockParity hk A
  have hB' : B'.card = B.card * (2 ^ (k - 1)) ^ m := card_preimage_blockParity hk B
  -- Every lifted point `X ∈ π⁻¹(a)` has at least `k * |{b ∈ B | d(a, b) = 1}|` Hamming-1
  -- neighbors in `B'`, by flipping any of the `k` bits in the coordinate where `a` and `b` differ.
  have hdeg : ∀ X ∈ A',
      k * (B.filter fun b => hammingDist (π X) b = 1).card ≤
        (B'.filter fun Y => hammingDist X Y = 1).card := by
    intro X hX
    let S := (B.filter fun b => hammingDist (π X) b = 1) ×ˢ (Finset.univ : Finset (Fin k))
    have hcardS : S.card = k * (B.filter fun b => hammingDist (π X) b = 1).card := by
      simp [S, Finset.card_product, Nat.mul_comm]
    rw [← hcardS]
    let diffCoord : (b : BitString m) → hammingDist (π X) b = 1 → Fin m := fun b hb =>
      (hammingDist_eq_one_iff.1 hb).choose
    have hdiff_spec : ∀ b (hb : hammingDist (π X) b = 1),
        π X (diffCoord b hb) ≠ b (diffCoord b hb) ∧
          ∀ r, r ≠ diffCoord b hb → π X r = b r := fun b hb =>
      (hammingDist_eq_one_iff.1 hb).choose_spec
    let mapFn : BitString m × Fin k → BitString (m * k) := fun p =>
      if hp : hammingDist (π X) p.1 = 1 then
        let i := diffCoord p.1 hp
        Function.update X (finProdFinEquiv (i, p.2)) (!X (finProdFinEquiv (i, p.2)))
      else X
    have hmap_mem : ∀ p ∈ S, mapFn p ∈ B'.filter fun Y => hammingDist X Y = 1 := by
      intro ⟨b, j⟩ hp
      rcases Finset.mem_product.1 hp with ⟨hbF, _⟩
      rcases Finset.mem_filter.1 hbF with ⟨hbB, hdb⟩
      simp only [mapFn, hdb, ↓reduceDIte, Finset.mem_filter]
      set i := diffCoord b hdb
      have hupd_ne : X (finProdFinEquiv (i, j)) ≠ !X (finProdFinEquiv (i, j)) := by simp
      refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hammingDist_update_of_ne hupd_ne⟩
      have hπ :
          π (Function.update X (finProdFinEquiv (i, j)) (!X (finProdFinEquiv (i, j)))) = b := by
        dsimp only [π]
        rw [block_update_finProdFinEquiv]
        have hflip : parity k (Function.update (BitString.block X i) j
            (!X (finProdFinEquiv (i, j)))) = !parity k (BitString.block X i) := by
          simpa [BitString.block] using parity_update_not (BitString.block X i) j
        rw [hflip]
        exact update_not_eq_of_hammingDist_le_one hdb.le (hdiff_spec b hdb).1
      rw [hπ]
      exact hbB
    have hmap_inj : Set.InjOn mapFn (S : Set (BitString m × Fin k)) := by
      intro ⟨b₁, j₁⟩ hp₁ ⟨b₂, j₂⟩ hp₂ heq
      rcases Finset.mem_product.1 (Finset.mem_coe.1 hp₁) with ⟨hb₁F, _⟩
      rcases Finset.mem_product.1 (Finset.mem_coe.1 hp₂) with ⟨hb₂F, _⟩
      have hdb₁ : hammingDist (π X) b₁ = 1 := (Finset.mem_filter.1 hb₁F).2
      have hdb₂ : hammingDist (π X) b₂ = 1 := (Finset.mem_filter.1 hb₂F).2
      simp only [mapFn, hdb₁, hdb₂, ↓reduceDIte] at heq
      set i₁ := diffCoord b₁ hdb₁
      set i₂ := diffCoord b₂ hdb₂
      have hidx_eq : finProdFinEquiv (i₁, j₁) = finProdFinEquiv (i₂, j₂) := by
        by_contra hne_idx
        have h1 := congrFun heq (finProdFinEquiv (i₁, j₁))
        simp only [Function.update_self, Function.update_of_ne hne_idx] at h1
        exact Bool.not_ne_self _ h1
      have hp_eq := finProdFinEquiv.injective hidx_eq
      have hi_eq : i₁ = i₂ := congrArg Prod.fst hp_eq
      have hj_eq : j₁ = j₂ := congrArg Prod.snd hp_eq
      have hb_eq : b₁ = b₂ := by
        dsimp only [i₁, i₂] at hi_eq
        rw [← update_not_eq_of_hammingDist_le_one hdb₁.le (hdiff_spec b₁ hdb₁).1,
          ← update_not_eq_of_hammingDist_le_one hdb₂.le (hdiff_spec b₂ hdb₂).1, hi_eq]
      exact Prod.ext hb_eq hj_eq
    exact Finset.card_le_card_of_injOn mapFn hmap_mem hmap_inj
  have hedges : k * (2 ^ (k - 1)) ^ m * (hammingEdges A B).card ≤ (hammingEdges A' B').card := by
    rw [card_hammingEdges_eq_sum_card_filter, card_hammingEdges_eq_sum_card_filter]
    have hsum1 : ∑ X ∈ A', k * (B.filter fun b => hammingDist (π X) b = 1).card ≤
        ∑ X ∈ A', (B'.filter fun Y => hammingDist X Y = 1).card :=
      Finset.sum_le_sum fun X hX => hdeg X hX
    have hsum2 : ∑ X ∈ A', k * (B.filter fun b => hammingDist (π X) b = 1).card =
        k * (2 ^ (k - 1)) ^ m * ∑ a ∈ A, (B.filter fun b => hammingDist a b = 1).card := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := π) (fun X hX => (Finset.mem_filter.1 hX).2)]
      have hinner : ∀ a ∈ A,
          (∑ X ∈ A'.filter fun X => π X = a,
            k * (B.filter fun b => hammingDist (π X) b = 1).card) =
          k * (2 ^ (k - 1)) ^ m * (B.filter fun b => hammingDist a b = 1).card := by
        intro a ha
        have hfilt : A'.filter (fun X => π X = a) = Finset.univ.filter fun X => π X = a := by
          ext X
          simp only [A', Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ ha, h⟩⟩
        rw [hfilt]
        calc ∑ X ∈ Finset.univ.filter fun X => π X = a,
              k * (B.filter fun b => hammingDist (π X) b = 1).card
            = ∑ _X ∈ Finset.univ.filter fun X => π X = a,
                k * (B.filter fun b => hammingDist a b = 1).card :=
              Finset.sum_congr rfl fun X hX => by rw [(Finset.mem_filter.1 hX).2]
          _ = (Finset.univ.filter fun X => π X = a).card *
                (k * (B.filter fun b => hammingDist a b = 1).card) := by
              simp
          _ = k * (2 ^ (k - 1)) ^ m * (B.filter fun b => hammingDist a b = 1).card := by
              rw [card_blockParity_fiber hk a]; ring
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    exact hsum2 ▸ hsum1
  set Fpow := ((2 ^ (k - 1)) ^ m) ^ 2
  have hFpos : 0 < Fpow := pow_pos (pow_pos (pow_pos two_pos _) m) 2
  have hmul : k ^ 2 * (hammingEdges A B).card ^ 2 * Fpow ≤
      Boolean.formulaSize (blockCompose f (parity k)) * A.card * B.card * Fpow := by
    calc k ^ 2 * (hammingEdges A B).card ^ 2 * Fpow
        = (k * (2 ^ (k - 1)) ^ m * (hammingEdges A B).card) ^ 2 := by dsimp only [Fpow]; ring
      _ ≤ (hammingEdges A' B').card ^ 2 := Nat.pow_le_pow_left hedges 2
      _ ≤ Boolean.formulaSize (blockCompose f (parity k)) * A'.card * B'.card := hKhrap
      _ = Boolean.formulaSize (blockCompose f (parity k)) * A.card * B.card * Fpow := by
          rw [hA', hB']; dsimp only [Fpow]; ring
  exact Nat.le_of_mul_le_mul_right hmul hFpos

/-- **Unconditional threshold-composed-with-parity lower bound.**
`t * (m + 1 - t) * k ^ 2 ≤ formulaSize (threshold m t ⋄ parity k)` for all `1 ≤ k` and `t ≤ m`. -/
theorem formulaSize_blockCompose_threshold_parity_ge {m t k : ℕ} (hk : 1 ≤ k) (ht : t ≤ m) :
    t * (m + 1 - t) * k ^ 2 ≤ Boolean.formulaSize (blockCompose (threshold m t) (parity k)) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp
  classical
  let A := BitString.weightLayer m t
  let B := BitString.weightLayer m (t - 1)
  have hA_val : ∀ a ∈ A, threshold m t a = true := fun a ha =>
    threshold_eq_true_iff.2 (BitString.mem_weightLayer.1 ha).ge
  have hB_val : ∀ b ∈ B, threshold m t b = false := fun b hb => by
    rw [← Bool.not_eq_true, threshold_eq_true_iff, BitString.mem_weightLayer.1 hb]
    omega
  have hAne : A.Nonempty := by
    let a0 : BitString m := fun i => decide (i.val < t)
    refine ⟨a0, BitString.mem_weightLayer.2 ?_⟩
    simp only [BitString.weight, a0, decide_eq_true_eq]
    have hcard : (Finset.univ.filter fun i : Fin m => i.val < t).card = t := by
      have hbij : (Finset.univ.filter fun i : Fin m => i.val < t).card = (Finset.range t).card :=
        Finset.card_bij (fun i _ => i.val)
          (fun i hi => Finset.mem_range.2 (Finset.mem_filter.1 hi).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun j hj => ⟨⟨j, Nat.lt_of_lt_of_le (Finset.mem_range.1 hj) ht⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hj⟩, rfl⟩)
      simpa using hbij
    exact hcard
  have hBne : B.Nonempty := by
    let b0 : BitString m := fun i => decide (i.val < t - 1)
    refine ⟨b0, BitString.mem_weightLayer.2 ?_⟩
    simp only [BitString.weight, b0, decide_eq_true_eq]
    have hcard : (Finset.univ.filter fun i : Fin m => i.val < t - 1).card = t - 1 := by
      have hbij : (Finset.univ.filter fun i : Fin m => i.val < t - 1).card =
          (Finset.range (t - 1)).card :=
        Finset.card_bij (fun i _ => i.val)
          (fun i hi => Finset.mem_range.2 (Finset.mem_filter.1 hi).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun j hj => ⟨⟨j, by have := Finset.mem_range.1 hj; omega⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hj⟩, rfl⟩)
      simpa using hbij
    exact hcard
  have hdegA : ∀ a ∈ A, t ≤ (B.filter fun b => hammingDist a b = 1).card := fun a ha => by
    have ha' : BitString.weight a = t := BitString.mem_weightLayer.1 ha
    calc t = (Finset.univ.filter fun j : Fin m => a j = true).card := ha'.symm
      _ ≤ _ := Finset.card_le_card_of_injOn (fun i => Function.update a i false)
          (fun i hi => by
            have hai : a i = true := (Finset.mem_filter.1 hi).2
            exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨BitString.mem_weightLayer.2
              (Nat.eq_sub_of_add_eq ((BitString.weight_update_false hai).trans ha')),
              hammingDist_update_of_ne (by simp [hai])⟩))
          (fun i hi j _ heq => by
            by_contra hij
            have := congrFun heq i
            simp only [Function.update_self, Function.update_of_ne hij] at this
            rw [(Finset.mem_filter.1 hi).2] at this
            exact Bool.noConfusion this)
  have hdegB : ∀ b ∈ B, m + 1 - t ≤ (A.filter fun a => hammingDist b a = 1).card := fun b hb => by
    have hb' : BitString.weight b = t - 1 := BitString.mem_weightLayer.1 hb
    have hzero : (Finset.univ.filter fun j : Fin m => b j = false).card = m + 1 - t := by
      have hnot := BitString.weight_not b
      simp only [Fintype.card_fin] at hnot
      have hfilt : (Finset.univ.filter fun j : Fin m => b j = false) =
          (Finset.univ.filter fun j : Fin m => (!b j) = true) := by ext j; cases b j <;> simp
      rw [hfilt]
      change BitString.weight (fun j => !b j) = m + 1 - t
      omega
    calc m + 1 - t = (Finset.univ.filter fun j : Fin m => b j = false).card := hzero.symm
      _ ≤ _ := Finset.card_le_card_of_injOn (fun i => Function.update b i true)
          (fun i hi => by
            have hbi : b i = false := (Finset.mem_filter.1 hi).2
            exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨BitString.mem_weightLayer.2
              (by rw [BitString.weight_update_true hbi, hb']; omega),
              hammingDist_update_of_ne (by simp [hbi])⟩))
          (fun i hi j _ heq => by
            by_contra hij
            have := congrFun heq i
            simp only [Function.update_self, Function.update_of_ne hij] at this
            rw [(Finset.mem_filter.1 hi).2] at this
            exact Bool.noConfusion this)
  have he1 : A.card * t ≤ (hammingEdges A B).card := by
    simpa only [smul_eq_mul, card_hammingEdges_eq_sum_card_filter] using
      Finset.card_nsmul_le_sum A _ t hdegA
  have he2 : B.card * (m + 1 - t) ≤ (hammingEdges A B).card := by
    rw [card_hammingEdges_comm, card_hammingEdges_eq_sum_card_filter, ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum B _ (m + 1 - t) hdegB
  have hK := khrapchenko_blockCompose_parity hk (threshold m t) hA_val hB_val
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos hAne.card_pos hBne.card_pos)
  calc t * (m + 1 - t) * k ^ 2 * (A.card * B.card)
      = k ^ 2 * ((A.card * t) * (B.card * (m + 1 - t))) := by ring
    _ ≤ k ^ 2 * ((hammingEdges A B).card * (hammingEdges A B).card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul he1 he2)
    _ = k ^ 2 * (hammingEdges A B).card ^ 2 := by ring
    _ ≤ Boolean.formulaSize (blockCompose (threshold m t) (parity k)) * A.card * B.card := hK
    _ = Boolean.formulaSize (blockCompose (threshold m t) (parity k)) * (A.card * B.card) := by
        ring

/-- Depth lower bound for `threshold m t ⋄ parity k`. -/
theorem clog_le_formulaDepth_blockCompose_threshold_parity {m t k : ℕ} (hk : 1 ≤ k) (ht : t ≤ m) :
    Nat.clog 2 (t * (m + 1 - t) * k ^ 2) ≤
      Boolean.formulaDepth (blockCompose (threshold m t) (parity k)) := by
  refine Boolean.clog_le_formulaDepth_of_le_leafSize fun F hF => ?_
  exact (formulaSize_blockCompose_threshold_parity_ge hk ht).trans (Boolean.formulaSize_le hF)

/-- **Unconditional majority-composed-with-parity lower bound.** -/
theorem formulaSize_blockCompose_majority_parity_ge {m k : ℕ} (hk : 1 ≤ k) :
    ((m + 1) ^ 2 / 4) * k ^ 2 ≤ Boolean.formulaSize (blockCompose (majority m) (parity k)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hle : (m + 1) / 2 ≤ m := by omega
  have hth := formulaSize_blockCompose_threshold_parity_ge (t := (m + 1) / 2) hk hle
  have harith : (m + 1) ^ 2 / 4 ≤ (m + 1) / 2 * (m + 1 - (m + 1) / 2) := by
    set q := (m + 1) / 2
    have hmod := Nat.div_add_mod (m + 1) 2
    rcases Nat.mod_two_eq_zero_or_one (m + 1) with h0 | h1
    · have hm1 : m + 1 = 2 * q := by omega
      have hsq : (m + 1) ^ 2 = 4 * (q * q) := by rw [hm1]; ring
      rw [hsq, Nat.mul_div_right _ (by decide)]
      have hsub : m + 1 - q = q := by omega
      rw [hsub]
    · have hm1 : m + 1 = 2 * q + 1 := by omega
      have hsq : (m + 1) ^ 2 = 4 * (q * (q + 1)) + 1 := by rw [hm1]; ring
      have hdiv : (m + 1) ^ 2 / 4 = q * (q + 1) := by rw [hsq]; omega
      rw [hdiv]
      have hsub : m + 1 - q = q + 1 := by omega
      rw [hsub]
  exact (Nat.mul_le_mul_right (k ^ 2) harith).trans hth

/-- **Unconditional `parity m ⋄ g` sensitivity composition lower bound.** If `g : BooleanFunction k`
has nonempty sets `A ⊆ g⁻¹(1)` and `B ⊆ g⁻¹(0)` where every input in `A` has at least `s`
Hamming-1 neighbors in `B` and every input in `B` has at least `s` Hamming-1 neighbors in `A`,
then `(m * s) ^ 2 ≤ formulaSize (parity m ⋄ g)`. -/
theorem formulaSize_blockCompose_parity_left_ge {m k s : ℕ} (hm : 1 ≤ m) {g : BooleanFunction k}
    {A B : Finset (BitString k)} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hA : ∀ a ∈ A, g a = true) (hB : ∀ b ∈ B, g b = false)
    (hdegA : ∀ a ∈ A, s ≤ (B.filter fun b => hammingDist a b = 1).card)
    (hdegB : ∀ b ∈ B, s ≤ (A.filter fun a => hammingDist b a = 1).card) :
    (m * s) ^ 2 ≤ Boolean.formulaSize (blockCompose (parity m) g) := by
  classical
  let U : Finset (BitString (m * k)) :=
    Finset.univ.filter fun X => ∀ i : Fin m, BitString.block X i ∈ A ∪ B
  let U1 : Finset (BitString (m * k)) := U.filter fun X => blockCompose (parity m) g X = true
  let U0 : Finset (BitString (m * k)) := U.filter fun X => blockCompose (parity m) g X = false
  obtain ⟨a₀, ha₀⟩ := hAne
  obtain ⟨b₀, hb₀⟩ := hBne
  have hU1ne : U1.Nonempty := by
    let X1 : BitString (m * k) :=
      BitString.blocksEquiv.symm fun i => if i = ⟨0, hm⟩ then a₀ else b₀
    refine ⟨X1, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i => ?_⟩, ?_⟩⟩
    · simp only [X1, BitString.block_blocksEquiv_symm]
      split_ifs <;> [exact Finset.mem_union_left _ ha₀; exact Finset.mem_union_right _ hb₀]
    · simp only [blockCompose_apply, X1, BitString.block_blocksEquiv_symm, parity, parityOn_eq_sum]
      rw [Finset.sum_eq_single ⟨0, hm⟩]
      · simp [hA a₀ ha₀]
      · intro i _ hi; simp [hi, hB b₀ hb₀]; rfl
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hflip_deg : ∀ X ∈ U, m * s ≤
      (U.filter fun Y => blockCompose (parity m) g Y = !blockCompose (parity m) g X ∧
        hammingDist X Y = 1).card := by
    intro X hX
    have hXmem : ∀ i : Fin m, BitString.block X i ∈ A ∪ B := (Finset.mem_filter.1 hX).2
    let nbr (i : Fin m) : Finset (BitString k) :=
      if BitString.block X i ∈ A then B.filter fun b => hammingDist (BitString.block X i) b = 1
      else A.filter fun a => hammingDist (BitString.block X i) a = 1
    have hnbr_card : ∀ i : Fin m, s ≤ (nbr i).card := fun i => by
      dsimp only [nbr]
      split_ifs with hiA
      · exact hdegA _ hiA
      · have hiB : BitString.block X i ∈ B := (Finset.mem_union.1 (hXmem i)).resolve_left hiA
        exact hdegB _ hiB
    let S : Finset (Σ i : Fin m, BitString k) := Finset.univ.sigma nbr
    have hScard : m * s ≤ S.card := by
      rw [Finset.card_sigma]
      calc m * s = ∑ _i : Fin m, s := by simp
        _ ≤ ∑ i : Fin m, (nbr i).card := Finset.sum_le_sum fun i _ => hnbr_card i
    refine hScard.trans ?_
    let replaceBlock : (Σ _i : Fin m, BitString k) → BitString (m * k) := fun ⟨i, w⟩ =>
      BitString.blocksEquiv.symm (Function.update (BitString.block X) i w)
    refine Finset.card_le_card_of_injOn replaceBlock ?_ ?_
    · rintro ⟨i, w⟩ hmem
      have hw : w ∈ nbr i := (Finset.mem_sigma.1 hmem).2
      have hdist_blk : hammingDist (BitString.block X i) w = 1 := by
        dsimp only [nbr] at hw; split_ifs at hw <;> exact (Finset.mem_filter.1 hw).2
      have hw_g : g w = !g (BitString.block X i) := by
        dsimp only [nbr] at hw
        split_ifs at hw with hiA
        · rw [hA _ hiA, hB _ (Finset.mem_filter.1 hw).1]; rfl
        · have hiB : BitString.block X i ∈ B := (Finset.mem_union.1 (hXmem i)).resolve_left hiA
          rw [hB _ hiB, hA _ (Finset.mem_filter.1 hw).1]; rfl
      have hw_AB : w ∈ A ∪ B := by
        dsimp only [nbr] at hw
        split_ifs at hw
        · exact Finset.mem_union_right _ (Finset.mem_filter.1 hw).1
        · exact Finset.mem_union_left _ (Finset.mem_filter.1 hw).1
      refine Finset.mem_coe.2
        (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, fun r => ?_⟩, ?_, ?_⟩)
      · simp only [replaceBlock, BitString.block_blocksEquiv_symm]
        by_cases hr : r = i
        · subst hr; simpa using hw_AB
        · simpa [hr] using hXmem r
      · simp only [blockCompose_apply, replaceBlock, BitString.block_blocksEquiv_symm]
        have hupd : (fun r => g (Function.update (BitString.block X) i w r)) =
            Function.update (fun r => g (BitString.block X r)) i (!g (BitString.block X i)) := by
          funext r
          by_cases hr : r = i
          · subst hr; simp [hw_g]
          · simp [hr]
        rw [hupd, parity_update_not]
      · obtain ⟨j, hjne, hjother⟩ := hammingDist_eq_one_iff.1 hdist_blk
        refine hammingDist_eq_one_iff.2 ⟨finProdFinEquiv (i, j), ?_, fun p hp => ?_⟩
        · simp only [replaceBlock, BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply,
            Function.update_self]
          exact hjne
        · simp only [replaceBlock, BitString.blocksEquiv_symm_apply]
          set q := finProdFinEquiv.symm p
          have hq : finProdFinEquiv q = p := finProdFinEquiv.apply_symm_apply p
          by_cases hq1 : q.1 = i
          · rw [hq1, Function.update_self]
            have hq2 : q.2 ≠ j := fun h =>
              hp (by rw [← hq]; exact congrArg finProdFinEquiv (Prod.ext hq1 h))
            have := hjother q.2 hq2
            simpa [BitString.block, ← hq1, Prod.mk.eta, hq] using this
          · rw [Function.update_of_ne hq1]
            simp [BitString.block, Prod.mk.eta, hq]
    · rintro ⟨i₁, w₁⟩ h₁ ⟨i₂, w₂⟩ h₂ heq
      have hupd_eq : Function.update (BitString.block X) i₁ w₁ =
          Function.update (BitString.block X) i₂ w₂ :=
        BitString.blocksEquiv.symm.injective heq
      have hne₁ : BitString.block X i₁ ≠ w₁ := fun h => by
        have hw₁ : w₁ ∈ nbr i₁ := (Finset.mem_sigma.1 (Finset.mem_coe.1 h₁)).2
        have hd : hammingDist (BitString.block X i₁) w₁ = 1 := by
          dsimp only [nbr] at hw₁; split_ifs at hw₁ <;> exact (Finset.mem_filter.1 hw₁).2
        rw [h, hammingDist_self] at hd; omega
      have hi_eq : i₁ = i₂ := by
        by_contra hne_i
        have h := congrFun hupd_eq i₁
        simp only [Function.update_self, Function.update_of_ne hne_i] at h
        exact hne₁ h.symm
      subst hi_eq
      have hw_eq : w₁ = w₂ := by
        have h := congrFun hupd_eq i₁
        simpa using h
      subst hw_eq
      rfl
  refine Boolean.le_formulaSize_iff.2 fun F hFc => ?_
  have hmul := Formula.mul_le_leafSize (A := U1) (B := U0) (s₀ := m * s) (s₁ := m * s) F
    (fun X hX => by rw [hFc X]; exact (Finset.mem_filter.1 hX).2)
    (fun Y hY => by rw [hFc Y]; exact (Finset.mem_filter.1 hY).2)
    hU1ne
    (fun X hX => by
      have hXU : X ∈ U := (Finset.mem_filter.1 hX).1
      have hXt : blockCompose (parity m) g X = true := (Finset.mem_filter.1 hX).2
      refine (hflip_deg X hXU).trans (Finset.card_le_card fun Y hY => ?_)
      simp only [Finset.mem_filter, U0, hXt, Bool.not_true] at hY ⊢
      exact ⟨⟨hY.1, hY.2.1⟩, hY.2.2⟩)
    (fun Y hY => by
      have hYU : Y ∈ U := (Finset.mem_filter.1 hY).1
      have hYf : blockCompose (parity m) g Y = false := (Finset.mem_filter.1 hY).2
      refine (hflip_deg Y hYU).trans (Finset.card_le_card fun X hX => ?_)
      simp only [Finset.mem_filter, U1, hYf, Bool.not_false] at hX ⊢
      exact ⟨⟨hX.1, hX.2.1⟩, hX.2.2⟩)
  simpa only [sq] using hmul

end Cslib.Communication.KRW
