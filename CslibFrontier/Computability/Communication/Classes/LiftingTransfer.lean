/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Classes.LowerBounds
public import CslibFrontier.Computability.Communication.Disjointness
public import CslibFrontier.Computability.Communication.Lifting.BitStringLifting
public import CslibFrontier.Computability.Communication.Lifting.Complexity
public import CslibFrontier.Computability.Communication.Lifting.Gadget
public import CslibFrontier.Computability.QueryComplexity.Randomized
import CslibFrontier.Foundations.Data.BitString.Parity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Query-to-communication lifting transfers and lifted class separations

This module connects query complexity (deterministic decision trees, randomized decision trees,
and width-bounded query certificate covers) to communication complexity classes between `P^cc` and
`NP^cc` via composition with inner-product and index gadgets:

1. **Inner-product gadget lifting (`IP_b`)**:
   - `discrepancy_dotProduct_le_rpow_neg_half`: bounds the uniform discrepancy of the `b`-bit
     inner product modulo 2 by `(2 ^ b) ^ (-1 / 2)`.
   - `ipLift_exists_decisionTree` and `ipLift_det_lb`: transfers any deterministic communication
     protocol for an `IP_b`-lifted search relation or Boolean function to a deterministic decision
     tree with `t.depth * b ≤ 768 * p.depth` whenever `2 ≤ n` and `n ^ 2048 ≤ 2 ^ b`.
2. **Query certificate lifting compilers**:
   - `QueryCert`: width-`w` query certificates on `BitString n`.
   - `liftQueryCertFamily` (`IP_b` gadget) and `liftQueryCertFamilyInd` (`IND_m` gadget): lift a
     family of `2 ^ k` width-`w` query certificates into a rectangle family of cost `k + w * b`
     (or `k + w * ⌈log₂ m⌉`) while preserving witness hit counts identically. Consequently,
     `NP^dt`, `coNP^dt`, `UP^dt`, `FewP_a^dt`, `US^dt`, `⊕P^dt`, and `TFNP^dt` upper bounds lift
     uniformly to their communication counterparts.
3. **Unconditional lifted separations**:
   - `liftedOr_np_vs_det`: `OR_n ∘ IP_b^n ∈ NP^cc \ P^cc` (`O(log n + b)` vs `Ω(n * b)`).
   - `liftedAnd_conp_vs_det`: `AND_n ∘ IP_b^n ∈ coNP^cc \ P^cc` (`O(log n + b)` vs `Ω(n * b)`).
   - `liftedPHP_tfnp_vs_det`: `PHP_k ∘ IP_b ∈ TFNP^cc \ P^cc` (`O(k * b)` vs `Ω(2^k * b)`),
     combining a first-principles `2 ^ k + 1` decision-tree depth lower bound for the pigeonhole
     collision search problem with inner-product discrepancy lifting.
4. **Randomized lifting and separations**:
   - `randomizedDecisionTree_to_bpp_ind`: lifts any bounded-error randomized decision tree through
     the index gadget into a `BPP^cc` protocol at multiplicative overhead `⌈log₂ m⌉ + 1`.
   - `liftedOr_ind_np_vs_bpp`: `OR_n ∘ IND_m^n ∈ NP^cc \ BPP^cc` (`O(log n + log m)` vs `Ω(n)`).
   - `liftedParity_ip_parityP_vs_bpp_pp`: `PARITY_n ∘ IP_b^n ∈ ⊕P^cc \ (PP^cc ∪ BPP^cc)`
     (`O(log(n * b))` vs `Ω(n * b)`).

## Main definitions

* `Cslib.Communication.Classes.ipLift`, `ipLiftRel`, `ipLiftFunc`: composition with the `b`-bit
  inner-product gadget.
* `Cslib.Communication.Classes.QueryCert`, `liftQueryCertRect`, `liftQueryCertFamily`,
  `liftQueryCertFamilyInd`: query certificates and hit-count-preserving rectangle lifters.
* `Cslib.Communication.Classes.orQueryFunc`, `andQueryFunc`, `phpColor`, `phpRel`: canonical
  outer query functions and the pigeonhole collision search problem.

## Main results

* `Cslib.Communication.Classes.ipLift_exists_decisionTree`,
  `Cslib.Communication.Classes.ipLift_det_lb`: deterministic query-to-communication lifting for
  `IP_b`-composed problems.
* `Cslib.Communication.Classes.hitCount_liftQueryCertFamily`,
  `Cslib.Communication.Classes.hitCount_liftQueryCertFamilyInd`: exact witness-count preservation.
* `Cslib.Communication.Classes.liftedOr_np_vs_det`,
  `Cslib.Communication.Classes.liftedAnd_conp_vs_det`,
  `Cslib.Communication.Classes.liftedPHP_tfnp_vs_det`: deterministic lifting separations.
* `Cslib.Communication.Classes.randomizedDecisionTree_to_bpp_ind`,
  `Cslib.Communication.Classes.liftedOr_ind_np_vs_bpp`,
  `Cslib.Communication.Classes.liftedParity_ip_parityP_vs_bpp_pp`: randomized lifting transfers
  and separations.
-/

@[expose] public section

namespace Cslib.Communication.Classes

open scoped BigOperators
open Cslib.Communication Probability

/-! ##. Inner-product gadget discrepancy and deterministic lifting transfer -/

/-- The `b`-bit inner product modulo 2 satisfies the discrepancy exponent `η = 1 / 2` under the
uniform distribution. -/
theorem discrepancy_dotProduct_le_rpow_neg_half (b : ℕ) :
    discrepancy (PMF.uniformOfFintype (BitString b × BitString b)) (fun x y => x ⬝ᵥ y) ≤
      ((2 : ℝ) ^ b) ^ (-(1 / 2 : ℝ)) := by
  let d := discrepancy (PMF.uniformOfFintype (BitString b × BitString b)) (fun x y => x ⬝ᵥ y)
  let r := ((2 : ℝ) ^ b) ^ (-(1 / 2 : ℝ))
  change d ≤ r
  have hd_nn : 0 ≤ d := discrepancy_nonneg
  have hpos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hr_nn : 0 ≤ r := by dsimp [r]; positivity
  have hsq : d ^ 2 * (2 : ℝ) ^ b ≤ 1 := discrepancy_dotProduct_sq_mul_two_pow_le b
  have hr_sq : r ^ 2 * (2 : ℝ) ^ b = 1 := by
    dsimp only [r]
    rw [← Real.rpow_natCast (((2 : ℝ) ^ b) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hpos.le]
    norm_num
    rw [Real.rpow_neg_one, inv_mul_cancel₀ hpos.ne']
  have hsq_le : d ^ 2 ≤ r ^ 2 := by
    have hmul : d ^ 2 * (2 : ℝ) ^ b ≤ r ^ 2 * (2 : ℝ) ^ b := hsq.trans_eq hr_sq.symm
    exact le_of_mul_le_mul_right hmul hpos
  by_contra hlt
  push Not at hlt
  nlinarith

/-- `n` copies of the `b`-bit inner-product gadget: coordinate `i` equals `x i ⬝ᵥ y i`. -/
def ipLift {n b : ℕ} (x y : Fin n → BitString b) : BitString n :=
  fun i => x i ⬝ᵥ y i

@[simp]
theorem ipLift_apply {n b : ℕ} (x y : Fin n → BitString b) (i : Fin n) :
    ipLift x y i = (x i ⬝ᵥ y i) := rfl

/-- Search relation `R` lifted by `n` copies of the `b`-bit inner-product gadget. -/
def ipLiftRel {n b : ℕ} {O : Type*} (R : BitString n → O → Prop) :
    (Fin n → BitString b) → (Fin n → BitString b) → O → Prop :=
  fun x y o => R (ipLift x y) o

/-- Function `f` lifted by `n` copies of the `b`-bit inner-product gadget. -/
def ipLiftFunc {n b : ℕ} {O : Type*} (f : BitString n → O) :
    (Fin n → BitString b) → (Fin n → BitString b) → O :=
  fun x y => f (ipLift x y)

/-- Compatibility between `BitString.dotProduct` and `ip2Func`. -/
theorem dotProduct_eq_ip2Func {b : ℕ} (x y : BitString b) :
    (x ⬝ᵥ y) = ip2Func b x y := by
  unfold dotProduct ip2Func
  have hterm : ∀ i : Fin b, x i * y i = (x i && y i) := fun _ => rfl
  simp_rw [hterm]
  rw [← Cslib.parityOn_eq_sum Finset.univ (fun i => x i && y i)]
  unfold Cslib.parityOn
  congr 2

/-- **Deterministic search lifting for `IP_b`**: for `2 ≤ n` and `n ^ 2048 ≤ 2 ^ b`, every
deterministic protocol solving `ipLiftRel R` induces a deterministic decision tree solving `R`
with `t.depth * b ≤ 768 * p.depth`. -/
theorem ipLift_exists_decisionTree {n b : ℕ} {O : Type*}
    (hn : 2 ≤ n) (hb : n ^ 2048 ≤ 2 ^ b)
    (R : BitString n → O → Prop)
    (p : Protocol (Fin n → BitString b) (Fin n → BitString b) O)
    (hp : ∀ x y, ipLiftRel R x y (p.run x y)) :
    ∃ t : DecisionTree (Fin n) O, (∀ z, R z (t.eval z)) ∧
      t.depth * b ≤ 768 * p.depth := by
  have hb' : n ^ (2048 * 1 ^ 2) ≤ 2 ^ b := by simpa using hb
  obtain ⟨t, ht, hd⟩ := Lifting.exists_decisionTree_bitString
    (k := 1) (η := (1 / 2 : ℝ)) le_rfl (by norm_num) hn hb'
    (fun x y => x ⬝ᵥ y) (discrepancy_dotProduct_le_rpow_neg_half b) R p hp
  exact ⟨t, ht, by simpa using hd⟩

/-- **Deterministic Boolean lifting for `IP_b`**: every deterministic `P^cc` protocol computing
`ipLiftFunc f` yields a decision tree computing `f` with `t.depth * b ≤ 768 * p.depth`, and hence
`DecisionTree.complexity f * b ≤ 768 * p.depth`. -/
theorem ipLift_det_lb {n b : ℕ} (hn : 2 ≤ n) (hb : n ^ 2048 ≤ 2 ^ b)
    (f : BitString n → Bool)
    (p : Protocol (Fin n → BitString b) (Fin n → BitString b) Bool)
    (hp : ComputesDet p (CommProb.ofTotal (ipLiftFunc f))) :
    (∃ t : DecisionTree (Fin n) Bool, (∀ z, t.eval z = f z) ∧
      t.depth * b ≤ 768 * p.depth) ∧
    DecisionTree.complexity f * b ≤ 768 * p.depth := by
  obtain ⟨t, ht, hd⟩ := ipLift_exists_decisionTree hn hb (fun z o => o = f z) p
    (fun x y => hp x y rfl)
  refine ⟨⟨t, ht, hd⟩, ?_⟩
  exact (Nat.mul_le_mul_right b (DecisionTree.complexity_le_depth ht)).trans hd

/-! ##. Query certificates and hit-count-preserving rectangle lifters -/

/-- A width-`w` query certificate (conjunction of `w` coordinate-value checks) on `BitString n`. -/
structure QueryCert (n w : ℕ) : Type where
  /-- Coordinates checked by the certificate. -/
  coords : Fin w → Fin n
  /-- Required Boolean value at each checked coordinate. -/
  vals : Fin w → Bool

/-- Whether an `n`-bit string `z` satisfies all `w` coordinate checks of `cert`. -/
def QueryCert.matches {n w : ℕ} (cert : QueryCert n w) (z : BitString n) : Bool :=
  decide (∀ j : Fin w, z (cert.coords j) = cert.vals j)

/-- Combinatorial rectangle lifting a width-`w` query certificate `cert` through `IP_b` with
Alice's `w` gadget inputs fixed to `a : Fin w → BitString b`. -/
def liftQueryCertRect {n b w : ℕ} (cert : QueryCert n w) (a : Fin w → BitString b) :
    CommRect (Fin n → BitString b) (Fin n → BitString b) where
  leftSet := Finset.univ.filter fun x => ∀ j : Fin w, x (cert.coords j) = a j
  rightSet := Finset.univ.filter fun y => ∀ j : Fin w, (a j ⬝ᵥ y (cert.coords j)) = cert.vals j

/-- Membership characterization for `liftQueryCertRect`. -/
theorem mem_liftQueryCertRect_iff {n b w : ℕ} (cert : QueryCert n w)
    (a : Fin w → BitString b) (x y : Fin n → BitString b) :
    (liftQueryCertRect cert a).mem x y = true ↔
      (∀ j : Fin w, x (cert.coords j) = a j) ∧ cert.matches (ipLift x y) = true := by
  unfold liftQueryCertRect QueryCert.matches
  simp only [CommRect.mem, Bool.and_eq_true, decide_eq_true_eq,
    Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [ipLift_apply]
  constructor
  · rintro ⟨hx, hy⟩
    refine ⟨hx, fun j => ?_⟩
    rw [hx j]
    exact hy j
  · rintro ⟨hx, hxy⟩
    refine ⟨hx, fun j => ?_⟩
    rw [← hx j]
    exact hxy j

/-- Canonical enumeration `(Fin (2 ^ k) × (Fin w → BitString b)) ≃ Fin (2 ^ (k + w * b))`. -/
noncomputable def queryCertLiftEquiv (k w b : ℕ) :
    (Fin (2 ^ k) × (Fin w → BitString b)) ≃ Fin (2 ^ (k + w * b)) :=
  Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
    rw [← pow_mul, Nat.mul_comm b w, pow_add])

/-- Lift a family of `2 ^ k` width-`w` query certificates through `IP_b` into a rectangle family
of witness length `k + w * b`. -/
noncomputable def liftQueryCertFamily {n b w k : ℕ} (fam : Fin (2 ^ k) → QueryCert n w) :
    RectFamily (Fin n → BitString b) (Fin n → BitString b) (k + w * b) where
  rects := fun idx =>
    let p := (queryCertLiftEquiv k w b).symm idx
    liftQueryCertRect (fam p.1) p.2

/-- **Exact hit-count preservation under `IP_b` certificate lifting**: on every `(x, y)`, the
number of lifted rectangles containing `(x, y)` equals the number of outer query certificates
matching `ipLift x y`. -/
theorem hitCount_liftQueryCertFamily {n b w k : ℕ} (fam : Fin (2 ^ k) → QueryCert n w)
    (x y : Fin n → BitString b) :
    (liftQueryCertFamily (b := b) fam).hitCount x y =
      (Finset.univ.filter fun i : Fin (2 ^ k) => (fam i).matches (ipLift x y) = true).card := by
  let eqv := queryCertLiftEquiv k w b
  unfold RectFamily.hitCount
  symm
  refine Finset.card_bij
    (fun i _ => eqv (i, fun j => x ((fam i).coords j)))
    (fun i hi => ?_)
    (fun i₁ _ i₂ _ h => (Prod.mk.inj (eqv.injective h)).1)
    (fun idx hidx => ?_)
  · have hm : (fam i).matches (ipLift x y) = true := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [liftQueryCertFamily]
    rw [eqv.symm_apply_apply]
    exact (mem_liftQueryCertRect_iff _ _ _ _).mpr ⟨fun _ => rfl, hm⟩
  · have hm := (Finset.mem_filter.mp hidx).2
    dsimp only [liftQueryCertFamily] at hm
    rcases hp : eqv.symm idx with ⟨i, a⟩
    rw [hp] at hm
    rcases (mem_liftQueryCertRect_iff _ _ _ _).mp hm with ⟨hx, hmatch⟩
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmatch⟩, ?_⟩
    have ha : (fun j : Fin w => x ((fam i).coords j)) = a := funext hx
    rw [ha, ← hp, eqv.apply_symm_apply]

/-- Lifting width-`w` nondeterministic, unambiguous, and parity query certificate covers via `IP_b`
gives `NP^cc`, `coNP^cc`, `UP^cc`, and `⊕P^cc` protocols of cost `k + w * b`. -/
theorem liftQueryCertFamily_classes {n b w k : ℕ} (fam : Fin (2 ^ k) → QueryCert n w)
    (f : BitString n → Bool) :
    ((∀ z : BitString n,
        decide (1 ≤ (Finset.univ.filter fun i => (fam i).matches z = true).card) = f z) →
      ComputesNP (liftQueryCertFamily (b := b) fam) (CommProb.ofTotal (ipLiftFunc f))) ∧
    ((∀ z : BitString n,
        decide (1 ≤ (Finset.univ.filter fun i => (fam i).matches z = true).card) = !(f z)) →
      ComputesCoNP (liftQueryCertFamily (b := b) fam) (CommProb.ofTotal (ipLiftFunc f))) ∧
    ((∀ z : BitString n,
        if f z then (Finset.univ.filter fun i => (fam i).matches z = true).card = 1
        else (Finset.univ.filter fun i => (fam i).matches z = true).card = 0) →
      ComputesUP (liftQueryCertFamily (b := b) fam) (CommProb.ofTotal (ipLiftFunc f))) ∧
    ((∀ z : BitString n,
        decide ((Finset.univ.filter fun i => (fam i).matches z = true).card % 2 = 1) = f z) →
      ComputesParityP (liftQueryCertFamily (b := b) fam) (CommProb.ofTotal (ipLiftFunc f))) := by
  refine ⟨fun h x y _ => ?_, fun h x y _ => ?_, fun h x y _ => ?_, fun h x y _ => ?_⟩
  · rw [hitCount_liftQueryCertFamily]; exact h (ipLift x y)
  · rw [hitCount_liftQueryCertFamily]; exact h (ipLift x y)
  · rw [hitCount_liftQueryCertFamily]; exact h (ipLift x y)
  · rw [hitCount_liftQueryCertFamily]; exact h (ipLift x y)

/-- Combinatorial rectangle lifting a width-`w` query certificate through the index gadget `IND_m`
with Alice's `w` pointers fixed to `a : Fin w → Fin m`. -/
def liftQueryCertRectInd {n m w : ℕ} (cert : QueryCert n w) (a : Fin w → Fin m) :
    CommRect (Fin n → Fin m) (Fin n → Fin m → Bool) where
  leftSet := Finset.univ.filter fun x => ∀ j : Fin w, x (cert.coords j) = a j
  rightSet := Finset.univ.filter fun y => ∀ j : Fin w, y (cert.coords j) (a j) = cert.vals j

theorem mem_liftQueryCertRectInd_iff {n m w : ℕ} (cert : QueryCert n w) (a : Fin w → Fin m)
    (x : Fin n → Fin m) (y : Fin n → Fin m → Bool) :
    (liftQueryCertRectInd cert a).mem x y = true ↔
      (∀ j : Fin w, x (cert.coords j) = a j) ∧ cert.matches (Lifting.ind x y) = true := by
  unfold liftQueryCertRectInd QueryCert.matches
  simp only [CommRect.mem, Bool.and_eq_true, decide_eq_true_eq,
    Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [Lifting.ind_apply]
  constructor
  · rintro ⟨hx, hy⟩
    refine ⟨hx, fun j => ?_⟩
    rw [hx j]
    exact hy j
  · rintro ⟨hx, hxy⟩
    refine ⟨hx, fun j => ?_⟩
    rw [← hx j]
    exact hxy j

/-- Canonical enumeration `(Fin (2 ^ k) × (Fin w → Fin (2 ^ r))) ≃ Fin (2 ^ (k + w * r))`. -/
noncomputable def queryCertIndEquiv (k w r : ℕ) :
    (Fin (2 ^ k) × (Fin w → Fin (2 ^ r))) ≃ Fin (2 ^ (k + w * r)) :=
  Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
    rw [← pow_mul, Nat.mul_comm r w, pow_add])

/-- Lift a family of `2 ^ k` width-`w` query certificates through `IND_m` into a rectangle family
of witness length `k + w * ⌈log₂ m⌉`. -/
noncomputable def liftQueryCertFamilyInd {n m w k : ℕ} (fam : Fin (2 ^ k) → QueryCert n w) :
    RectFamily (Fin n → Fin m) (Fin n → Fin m → Bool) (k + w * Nat.clog 2 m) where
  rects := fun idx =>
    let p := (queryCertIndEquiv k w (Nat.clog 2 m)).symm idx
    if h : ∀ j : Fin w, (p.2 j).val < m then
      liftQueryCertRectInd (fam p.1) (fun j => ⟨(p.2 j).val, h j⟩)
    else
      CommRect.empty _ _

/-- **Exact hit-count preservation under `IND_m` certificate lifting**. -/
theorem hitCount_liftQueryCertFamilyInd {n m w k : ℕ}
    (fam : Fin (2 ^ k) → QueryCert n w)
    (x : Fin n → Fin m) (y : Fin n → Fin m → Bool) :
    (liftQueryCertFamilyInd (m := m) fam).hitCount x y =
      (Finset.univ.filter fun i : Fin (2 ^ k) =>
        (fam i).matches (Lifting.ind x y) = true).card := by
  let r := Nat.clog 2 m
  let eqv := queryCertIndEquiv k w r
  have hm_le : m ≤ 2 ^ r := Nat.le_pow_clog (by omega) m
  unfold RectFamily.hitCount
  symm
  refine Finset.card_bij
    (fun i _ => eqv (i, fun j => ⟨(x ((fam i).coords j)).val,
      lt_of_lt_of_le (x ((fam i).coords j)).isLt hm_le⟩))
    (fun i hi => ?_)
    (fun i₁ _ i₂ _ h => (Prod.mk.inj (eqv.injective h)).1)
    (fun idx hidx => ?_)
  · have hmatch : (fam i).matches (Lifting.ind x y) = true := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [liftQueryCertFamilyInd]
    rw [show queryCertIndEquiv k w (Nat.clog 2 m) = eqv from rfl, eqv.symm_apply_apply]
    have hlt : ∀ j : Fin w, (x ((fam i).coords j)).val < m := fun j => (x ((fam i).coords j)).isLt
    split_ifs with h
    · exact (mem_liftQueryCertRectInd_iff _ _ _ _).mpr ⟨fun _ => rfl, hmatch⟩
    · exact absurd hlt h
  · have hmem := (Finset.mem_filter.mp hidx).2
    dsimp only [liftQueryCertFamilyInd] at hmem
    rw [show queryCertIndEquiv k w (Nat.clog 2 m) = eqv from rfl] at hmem
    rcases hp : eqv.symm idx with ⟨i, a⟩
    rw [hp] at hmem
    split_ifs at hmem with hlt
    · rcases (mem_liftQueryCertRectInd_iff _ _ _ _).mp hmem with ⟨hx, hmatch⟩
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmatch⟩, ?_⟩
      have ha : (fun j : Fin w => (⟨(x ((fam i).coords j)).val,
          lt_of_lt_of_le (x ((fam i).coords j)).isLt hm_le⟩ : Fin (2 ^ r))) = a := by
        funext j
        ext
        have hv := congrArg Fin.val (hx j)
        exact hv
      rw [ha, ← hp, eqv.apply_symm_apply]
    · simp only [CommRect.empty, CommRect.mem, Finset.notMem_empty,
        decide_false, Bool.and_self, Bool.false_eq_true] at hmem

/-! ##. Deterministic lifted separations (`NP^cc`, `coNP^cc`, and `TFNP^cc` vs `P^cc`) -/

/-- `n`-bit Boolean disjunction `OR_n(z) := decide (∃ i, z i = true)`. -/
def orQueryFunc (n : ℕ) (z : BitString n) : Bool :=
  decide (∃ i : Fin n, z i = true)

/-- `n`-bit Boolean conjunction `AND_n(z) := decide (∀ i, z i = true)`. -/
def andQueryFunc (n : ℕ) (z : BitString n) : Bool :=
  decide (∀ i : Fin n, z i = true)

/-- Every deterministic decision tree computing `OR_n` has depth at least `n`. -/
theorem decisionTree_or_depth_ge {n : ℕ} (t : DecisionTree (Fin n) Bool)
    (ht : ∀ z : BitString n, t.eval z = orQueryFunc n z) : n ≤ t.depth := by
  have hpath : ∀ (u : DecisionTree (Fin n) Bool),
      ∃ S : Finset (Fin n), S.card ≤ u.depth ∧
        ∀ z : BitString n, (∀ i ∈ S, z i = false) → u.eval z = u.eval (fun _ => false) := by
    intro u
    induction u with
    | leaf o =>
      exact ⟨∅, by simp, fun _ _ => rfl⟩
    | node i u₀ u₁ ih₀ _ =>
      rcases ih₀ with ⟨S₀, hcard₀, hagree₀⟩
      refine ⟨insert i S₀, ?_, fun z hz => ?_⟩
      · calc (insert i S₀).card ≤ S₀.card + 1 := Finset.card_insert_le i S₀
          _ ≤ u₀.depth + 1 := Nat.add_le_add_right hcard₀ 1
          _ ≤ (DecisionTree.node i u₀ u₁).depth := by
              rw [DecisionTree.depth_node]; omega
      · have hzi : z i = false := hz i (Finset.mem_insert_self i S₀)
        have hzS : ∀ j ∈ S₀, z j = false := fun j hj => hz j (Finset.mem_insert_of_mem hj)
        simp only [DecisionTree.eval_node, hzi, Bool.cond_false]
        exact hagree₀ z hzS
  rcases hpath t with ⟨S, hcard, hagree⟩
  by_contra hlt
  push Not at hlt
  have hlt_univ : S.card < (Finset.univ : Finset (Fin n)).card := by
    simpa using lt_of_le_of_lt hcard hlt
  rcases Finset.exists_mem_notMem_of_card_lt_card hlt_univ with ⟨i₀, _, hi₀⟩
  let z₁ : BitString n := fun i => decide (i = i₀)
  have hzero : ∀ i ∈ S, z₁ i = false := by
    intro i hi
    have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
    exact decide_eq_false hne
  have heq := hagree z₁ hzero
  rw [ht z₁, ht (fun _ => false)] at heq
  have h1 : orQueryFunc n z₁ = true := decide_eq_true ⟨i₀, by simp [z₁]⟩
  have h0 : orQueryFunc n (fun _ => false) = false := by simp [orQueryFunc]
  rw [h1, h0] at heq
  cases heq

private def flipDecisionTree {n : ℕ} :
    DecisionTree (Fin n) Bool → DecisionTree (Fin n) Bool
  | .leaf o => .leaf (!o)
  | .node i u₀ u₁ => .node i (flipDecisionTree u₁) (flipDecisionTree u₀)

/-- Every deterministic decision tree computing `AND_n` has depth at least `n`. -/
theorem decisionTree_and_depth_ge {n : ℕ} (t : DecisionTree (Fin n) Bool)
    (ht : ∀ z : BitString n, t.eval z = andQueryFunc n z) : n ≤ t.depth := by
  have hdepth_flip : ∀ u : DecisionTree (Fin n) Bool, (flipDecisionTree u).depth = u.depth := by
    intro u
    induction u with
    | leaf o => rfl
    | node i u₀ u₁ ih₀ ih₁ =>
      simp only [flipDecisionTree, DecisionTree.depth_node, ih₀, ih₁, max_comm]
  have heval_flip : ∀ (u : DecisionTree (Fin n) Bool) (z : BitString n),
      (flipDecisionTree u).eval z = !(u.eval (fun i => !(z i))) := by
    intro u z
    induction u with
    | leaf o => rfl
    | node i u₀ u₁ ih₀ ih₁ =>
      simp only [flipDecisionTree, DecisionTree.eval_node]
      cases hzi : z i
      · simp [ih₁]
      · simp [ih₀]
  have hor : ∀ z : BitString n, (flipDecisionTree t).eval z = orQueryFunc n z := by
    intro z
    rw [heval_flip t z, ht (fun i => !(z i))]
    unfold andQueryFunc orQueryFunc
    dsimp only
    by_cases hex : ∃ i : Fin n, z i = true
    · rcases hex with ⟨i, hi⟩
      have hnot : ¬(∀ j : Fin n, (!z j) = true) := fun hall => by
        have := hall i; rw [hi] at this; cases this
      rw [decide_eq_false hnot, decide_eq_true ⟨i, hi⟩]; rfl
    · push Not at hex
      have hall : ∀ j : Fin n, (!z j) = true := fun j => by
        cases h : z j
        · rfl
        · exact absurd h (hex j)
      rw [decide_eq_true hall, decide_eq_false (by push Not; exact hex)]; rfl
  rw [← hdepth_flip t]
  exact decisionTree_or_depth_ge (flipDecisionTree t) hor

/-- **Lifted `OR_n ∘ IP_b^n ∈ NP^cc \ P^cc`**:
1. Whenever `1 ≤ n` and `n ≤ 2 ^ k`, `OR_n ∘ IP_b^n` has an `NP^cc` protocol of witness length
   `k + b`;
2. Whenever `2 ≤ n` and `n ^ 2048 ≤ 2 ^ b`, every deterministic protocol computing `OR_n ∘ IP_b^n`
   satisfies `n * b ≤ 768 * P.depth`. -/
theorem liftedOr_np_vs_det :
    (∀ {n b k : ℕ}, 1 ≤ n → n ≤ 2 ^ k →
      ∃ PiFam : RectFamily (Fin n → BitString b) (Fin n → BitString b) (k + b),
        ComputesNP PiFam (CommProb.ofTotal (ipLiftFunc (b := b) (orQueryFunc n)))) ∧
    (∀ {n b : ℕ}, 2 ≤ n → n ^ 2048 ≤ 2 ^ b →
      ∀ P : Protocol (Fin n → BitString b) (Fin n → BitString b) Bool,
        ComputesDet P (CommProb.ofTotal (ipLiftFunc (b := b) (orQueryFunc n))) →
        n * b ≤ 768 * P.depth) := by
  refine ⟨fun {n b k} hn hnk => ?_, fun {n b} hn hb P hP => ?_⟩
  · let fam : Fin (2 ^ k) → QueryCert n 1 := fun i =>
      let idx : Fin n := if h : i.val < n then ⟨i.val, h⟩ else ⟨0, hn⟩
      ⟨fun _ => idx, fun _ => true⟩
    let PiFam0 := liftQueryCertFamily (b := b) fam
    have hpow : 2 ^ (k + b) = 2 ^ (k + 1 * b) := by rw [one_mul]
    refine ⟨⟨fun w => PiFam0.rects (Fin.cast hpow w)⟩, fun x y _ => ?_⟩
    have hhit_cast :
        (⟨fun w => PiFam0.rects (Fin.cast hpow w)⟩ :
          RectFamily (Fin n → BitString b) (Fin n → BitString b) (k + b)).hitCount x y =
        PiFam0.hitCount x y := by
      unfold RectFamily.hitCount
      refine Finset.card_bij (fun w _ => Fin.cast hpow w)
        (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
        (fun _ _ _ _ h => Fin.ext (by have hv := congrArg Fin.val h; simpa using hv))
        (fun u hu => ⟨Fin.cast hpow.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa using (Finset.mem_filter.mp hu).2⟩, by ext; rfl⟩)
    rw [hhit_cast]
    have hNP0 : ComputesNP PiFam0 (CommProb.ofTotal (ipLiftFunc (b := b) (orQueryFunc n))) := by
      refine (liftQueryCertFamily_classes fam (orQueryFunc n)).1 fun z => ?_
      simp only [orQueryFunc]
      by_cases hex : ∃ j : Fin n, z j = true
      · rcases hex with ⟨j, hj⟩
        have h1 : 1 ≤ (Finset.univ.filter fun i : Fin (2 ^ k) =>
            (fam i).matches z = true).card := by
          refine Finset.one_le_card.mpr ⟨⟨j.val, lt_of_lt_of_le j.isLt hnk⟩, ?_⟩
          simp [fam, j.isLt, QueryCert.matches, hj]
        rw [decide_eq_true h1, decide_eq_true ⟨j, hj⟩]
      · push Not at hex
        have h0 : ¬(1 ≤ (Finset.univ.filter fun i : Fin (2 ^ k) =>
            (fam i).matches z = true).card) := by
          intro h1
          rcases Finset.one_le_card.mp h1 with ⟨i, hi⟩
          have hm := (Finset.mem_filter.mp hi).2
          simp only [fam, QueryCert.matches, decide_eq_true_eq] at hm
          exact hex _ (hm 0)
        rw [decide_eq_false h0, decide_eq_false (by push Not; exact hex)]
    exact hNP0 x y rfl
  · obtain ⟨⟨t, ht, hd⟩, _⟩ := ipLift_det_lb hn hb (orQueryFunc n) P hP
    exact (Nat.mul_le_mul_right b (decisionTree_or_depth_ge t ht)).trans hd

/-- **Lifted `AND_n ∘ IP_b^n ∈ coNP^cc \ P^cc`**:
1. Whenever `1 ≤ n` and `n ≤ 2 ^ k`, `AND_n ∘ IP_b^n` has a `coNP^cc` protocol of witness length
   `k + b`;
2. Whenever `2 ≤ n` and `n ^ 2048 ≤ 2 ^ b`, every deterministic protocol computing `AND_n ∘ IP_b^n`
   satisfies `n * b ≤ 768 * P.depth`. -/
theorem liftedAnd_conp_vs_det :
    (∀ {n b k : ℕ}, 1 ≤ n → n ≤ 2 ^ k →
      ∃ PiFam : RectFamily (Fin n → BitString b) (Fin n → BitString b) (k + b),
        ComputesCoNP PiFam (CommProb.ofTotal (ipLiftFunc (b := b) (andQueryFunc n)))) ∧
    (∀ {n b : ℕ}, 2 ≤ n → n ^ 2048 ≤ 2 ^ b →
      ∀ P : Protocol (Fin n → BitString b) (Fin n → BitString b) Bool,
        ComputesDet P (CommProb.ofTotal (ipLiftFunc (b := b) (andQueryFunc n))) →
        n * b ≤ 768 * P.depth) := by
  refine ⟨fun {n b k} hn hnk => ?_, fun {n b} hn hb P hP => ?_⟩
  · let fam : Fin (2 ^ k) → QueryCert n 1 := fun i =>
      let idx : Fin n := if h : i.val < n then ⟨i.val, h⟩ else ⟨0, hn⟩
      ⟨fun _ => idx, fun _ => false⟩
    let PiFam0 := liftQueryCertFamily (b := b) fam
    have hpow : 2 ^ (k + b) = 2 ^ (k + 1 * b) := by rw [one_mul]
    refine ⟨⟨fun w => PiFam0.rects (Fin.cast hpow w)⟩, fun x y _ => ?_⟩
    have hhit_cast :
        (⟨fun w => PiFam0.rects (Fin.cast hpow w)⟩ :
          RectFamily (Fin n → BitString b) (Fin n → BitString b) (k + b)).hitCount x y =
        PiFam0.hitCount x y := by
      unfold RectFamily.hitCount
      refine Finset.card_bij (fun w _ => Fin.cast hpow w)
        (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
        (fun _ _ _ _ h => Fin.ext (by have hv := congrArg Fin.val h; simpa using hv))
        (fun u hu => ⟨Fin.cast hpow.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa using (Finset.mem_filter.mp hu).2⟩, by ext; rfl⟩)
    rw [hhit_cast]
    have hCo0 : ComputesCoNP PiFam0 (CommProb.ofTotal (ipLiftFunc (b := b) (andQueryFunc n))) := by
      refine (liftQueryCertFamily_classes fam (andQueryFunc n)).2.1 fun z => ?_
      simp only [andQueryFunc]
      by_cases hall : ∀ j : Fin n, z j = true
      · have h0 : ¬(1 ≤ (Finset.univ.filter fun i : Fin (2 ^ k) =>
            (fam i).matches z = true).card) := by
          intro h1
          rcases Finset.one_le_card.mp h1 with ⟨i, hi⟩
          have hm := (Finset.mem_filter.mp hi).2
          simp only [fam, QueryCert.matches, decide_eq_true_eq] at hm
          have hfalse := hm 0
          rw [hall _] at hfalse
          cases hfalse
        rw [decide_eq_false h0, decide_eq_true hall]; rfl
      · push Not at hall
        rcases hall with ⟨j, hj⟩
        have hjf : z j = false := Bool.eq_false_iff.mpr hj
        have h1 : 1 ≤ (Finset.univ.filter fun i : Fin (2 ^ k) =>
            (fam i).matches z = true).card := by
          refine Finset.one_le_card.mpr ⟨⟨j.val, lt_of_lt_of_le j.isLt hnk⟩, ?_⟩
          simp [fam, j.isLt, QueryCert.matches, hjf]
        have hnot : ¬(∀ i : Fin n, z i = true) := fun h => hj (h j)
        rw [decide_eq_true h1, decide_eq_false hnot]; rfl
    exact hCo0 x y rfl
  · obtain ⟨⟨t, ht, hd⟩, _⟩ := ipLift_det_lb hn hb (andQueryFunc n) P hP
    exact (Nat.mul_le_mul_right b (decisionTree_and_depth_ge t ht)).trans hd

/-- Bit-index of bit `r` of pigeon `i`'s `k`-bit color in `BitString ((2 ^ k + 1) * k)`. -/
def phpIdx (k : ℕ) (i : Fin (2 ^ k + 1)) (r : Fin k) : Fin ((2 ^ k + 1) * k) :=
  ⟨i.val * k + r.val, by
    have hi : i.val + 1 ≤ 2 ^ k + 1 := i.isLt
    have hr := r.isLt
    have hmul : (i.val + 1) * k ≤ (2 ^ k + 1) * k := Nat.mul_le_mul_right k hi
    have hexp : (i.val + 1) * k = i.val * k + k := by ring
    omega⟩

/-- The `k`-bit color of pigeon `i : Fin (2 ^ k + 1)` encoded in
`z : BitString ((2 ^ k + 1) * k)`. -/
def phpColor (k : ℕ) (z : BitString ((2 ^ k + 1) * k)) (i : Fin (2 ^ k + 1)) : BitString k :=
  fun r => z (phpIdx k i r)

/-- Total pigeonhole collision search relation `PHP_k`: given `2 ^ k + 1` pigeons with `k`-bit
colors, find two distinct pigeons `o.1 ≠ o.2` sharing the same color. -/
def phpRel (k : ℕ) (z : BitString ((2 ^ k + 1) * k))
    (o : Fin (2 ^ k + 1) × Fin (2 ^ k + 1)) : Prop :=
  o.1 ≠ o.2 ∧ phpColor k z o.1 = phpColor k z o.2

/-- Every instance of `phpRel k` admits a valid collision by the pigeonhole principle. -/
theorem phpRel_total (k : ℕ) (z : BitString ((2 ^ k + 1) * k)) : ∃ o, phpRel k z o := by
  have hlt : Fintype.card (BitString k) < Fintype.card (Fin (2 ^ k + 1)) := by
    simp
  rcases Fintype.exists_ne_map_eq_of_card_lt (phpColor k z) hlt with ⟨i, j, hne, heq⟩
  exact ⟨(i, j), hne, heq⟩

/-- **Adversary decision-tree lower bound for `PHP_k`**: for `1 ≤ k`, every deterministic decision
tree solving `phpRel k` has depth at least `2 ^ k + 1`. -/
theorem decisionTree_php_depth_ge {k : ℕ} (hk : 1 ≤ k)
    (t : DecisionTree (Fin ((2 ^ k + 1) * k)) (Fin (2 ^ k + 1) × Fin (2 ^ k + 1)))
    (ht : ∀ z, phpRel k z (t.eval z)) : 2 ^ k + 1 ≤ t.depth := by
  classical
  let m := 2 ^ k + 1
  have hadv : ∀ (u : DecisionTree (Fin (m * k)) (Fin m × Fin m))
      (assign : Fin m → Option (BitString k)),
      (∀ i j c, assign i = some c → assign j = some c → i = j) →
      (Finset.univ.filter fun i : Fin m => (assign i).isSome).card + u.depth ≤ 2 ^ k →
      ∃ z : BitString (m * k),
        (∀ i c, assign i = some c → phpColor k z i = c) ∧ ¬phpRel k z (u.eval z) := by
    intro u
    induction u with
    | leaf o =>
      intro assign hinj _
      rcases o with ⟨i, j⟩
      let mkInput : (Fin m → BitString k) → BitString (m * k) := fun col idx =>
        have hk0 : 0 < k := by omega
        have hlt : idx.val < k * m := by simpa [Nat.mul_comm] using idx.isLt
        have hp : idx.val / k < m := Nat.div_lt_of_lt_mul hlt
        col ⟨idx.val / k, hp⟩ ⟨idx.val % k, Nat.mod_lt _ hk0⟩
      have hcol_mk : ∀ (col : Fin m → BitString k) (p : Fin m),
          phpColor k (mkInput col) p = col p := by
        intro col p
        funext r
        dsimp only [phpColor, mkInput, phpIdx]
        have hdiv : (p.val * k + r.val) / k = p.val := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < k), Nat.div_eq_of_lt r.isLt, add_zero]
        have hmod : (p.val * k + r.val) % k = r.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
        have hlt_pr : p.val * k + r.val < k * m := by
          have h := (phpIdx k p r).isLt
          dsimp only [phpIdx] at h
          rw [Nat.mul_comm (2 ^ k + 1) k] at h
          exact h
        have hp_eq : (⟨(p.val * k + r.val) / k, Nat.div_lt_of_lt_mul hlt_pr⟩ : Fin m) = p :=
          Fin.ext hdiv
        have hr_eq : (⟨(p.val * k + r.val) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = r :=
          Fin.ext hmod
        rw [hp_eq, hr_eq]
      by_cases hij : i = j
      · let col : Fin m → BitString k := fun p => (assign p).getD (fun _ => false)
        refine ⟨mkInput col, fun p c hp => ?_, fun hrel => hrel.1 hij⟩
        rw [hcol_mk col p]; simp [col, hp]
      · cases hi : assign i with
        | some ci =>
          cases hj : assign j with
          | some cj =>
            let col : Fin m → BitString k := fun p => (assign p).getD (fun _ => false)
            refine ⟨mkInput col, fun p c hp => ?_, fun hrel => ?_⟩
            · rw [hcol_mk col p]; simp [col, hp]
            · have heq := hrel.2
              rw [DecisionTree.eval_leaf] at heq
              dsimp only at heq
              rw [hcol_mk col i, hcol_mk col j] at heq
              simp only [col, hi, hj, Option.getD_some] at heq
              exact hij (hinj i j ci hi (heq.symm ▸ hj))
          | none =>
            let cj : BitString k := flipBit ci ⟨0, by omega⟩
            have hne_c : ci ≠ cj := fun h => by
              have h0 := congrFun h ⟨0, by omega⟩
              simp [cj] at h0
            let col : Fin m → BitString k := fun p =>
              match assign p with
              | some c => c
              | none => if p = j then cj else ci
            refine ⟨mkInput col, fun p c hp => ?_, fun hrel => ?_⟩
            · rw [hcol_mk col p]; simp [col, hp]
            · have heq := hrel.2
              rw [DecisionTree.eval_leaf] at heq
              dsimp only at heq
              rw [hcol_mk col i, hcol_mk col j] at heq
              simp only [col, hi, hj, ↓reduceIte] at heq
              exact hne_c heq
        | none =>
          let cj : BitString k := (assign j).getD (fun _ => false)
          let ci : BitString k := flipBit cj ⟨0, by omega⟩
          have hne_c : ci ≠ cj := fun h => by
            have h0 := congrFun h ⟨0, by omega⟩
            simp [ci] at h0
          let col : Fin m → BitString k := fun p =>
            match assign p with
            | some c => c
            | none => if p = i then ci else cj
          refine ⟨mkInput col, fun p c hp => ?_, fun hrel => ?_⟩
          · rw [hcol_mk col p]; simp [col, hp]
          · have heq := hrel.2
            rw [DecisionTree.eval_leaf] at heq
            dsimp only at heq
            rw [hcol_mk col i, hcol_mk col j] at heq
            have hcj : col j = cj := by
              dsimp only [col, cj]
              cases hj : assign j
              · simp [Ne.symm hij]
              · simp
            have hci : col i = ci := by simp [col, hi]
            rw [hci, hcj] at heq
            exact hne_c heq
    | node idx u₀ u₁ ih₀ ih₁ =>
      intro assign hinj hbudget
      have hk0 : 0 < k := by omega
      have hlt_idx : idx.val < k * m := by simpa [Nat.mul_comm] using idx.isLt
      let p : Fin m := ⟨idx.val / k, Nat.div_lt_of_lt_mul hlt_idx⟩
      let r : Fin k := ⟨idx.val % k, Nat.mod_lt _ hk0⟩
      have hidx_eq : phpIdx k p r = idx := by
        ext
        dsimp only [phpIdx, p, r]
        rw [Nat.mul_comm, Nat.div_add_mod]
      have hdep0 : u₀.depth + 1 ≤ (DecisionTree.node idx u₀ u₁).depth := by
        rw [DecisionTree.depth_node]; omega
      have hdep1 : u₁.depth + 1 ≤ (DecisionTree.node idx u₀ u₁).depth := by
        rw [DecisionTree.depth_node]; omega
      cases hp : assign p with
      | some c =>
        cases hcr : c r
        · rcases ih₀ assign hinj (by omega) with ⟨z, hagree, hfail⟩
          refine ⟨z, hagree, ?_⟩
          have hz_idx : z idx = false := by
            rw [← hidx_eq]
            have := congrFun (hagree p c hp) r
            simpa [phpColor, hcr] using this
          simpa [DecisionTree.eval_node, hz_idx] using hfail
        · rcases ih₁ assign hinj (by omega) with ⟨z, hagree, hfail⟩
          refine ⟨z, hagree, ?_⟩
          have hz_idx : z idx = true := by
            rw [← hidx_eq]
            have := congrFun (hagree p c hp) r
            simpa [phpColor, hcr] using this
          simpa [DecisionTree.eval_node, hz_idx] using hfail
      | none =>
        let UsedP := Finset.univ.filter fun q : Fin m => (assign q).isSome
        have hUsed_lt : UsedP.card < (Finset.univ : Finset (BitString k)).card := by
          have hdep_pos : 1 ≤ (DecisionTree.node idx u₀ u₁).depth := by
            rw [DecisionTree.depth_node]; omega
          simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
          change UsedP.card + (DecisionTree.node idx u₀ u₁).depth ≤ 2 ^ k at hbudget
          omega
        let UsedC := UsedP.image fun q => (assign q).getD (fun _ => false)
        have hUsedC_lt : UsedC.card < (Finset.univ : Finset (BitString k)).card :=
          lt_of_le_of_lt Finset.card_image_le hUsed_lt
        rcases Finset.exists_mem_notMem_of_card_lt_card hUsedC_lt with ⟨c_new, _, hc_fresh⟩
        let assign' : Fin m → Option (BitString k) :=
          fun q => if q = p then some c_new else assign q
        have hinj' : ∀ i j c, assign' i = some c → assign' j = some c → i = j := by
          intro i j c hi hj
          dsimp only [assign'] at hi hj
          by_cases hip : i = p <;> by_cases hjp : j = p
          · exact hip.trans hjp.symm
          · simp only [hip, hjp, ↓reduceIte, Option.some.injEq] at hi hj
            subst hi
            exfalso
            apply hc_fresh
            refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simp [hj]⟩,
              by simp [hj]⟩
          · simp only [hip, hjp, ↓reduceIte, Option.some.injEq] at hi hj
            subst hj
            exfalso
            apply hc_fresh
            refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hi]⟩,
              by simp [hi]⟩
          · simp only [hip, hjp, ↓reduceIte] at hi hj
            exact hinj i j c hi hj
        have hcard' : (Finset.univ.filter fun q : Fin m => (assign' q).isSome).card =
            (Finset.univ.filter fun q : Fin m => (assign q).isSome).card + 1 := by
          have heq_set : (Finset.univ.filter fun q : Fin m => (assign' q).isSome) =
              insert p UsedP := by
            ext q
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, UsedP,
              assign']
            by_cases hqp : q = p
            · subst hqp; simp
            · simp [hqp]
          have hp_not : p ∉ UsedP := by simp [UsedP, hp]
          rw [heq_set, Finset.card_insert_of_notMem hp_not]
        have hagree_sub : ∀ (z : BitString (m * k)),
            (∀ q c, assign' q = some c → phpColor k z q = c) →
            ∀ q c, assign q = some c → phpColor k z q = c := by
          intro z hz q c hq
          have hqp : q ≠ p := fun h => by rw [h, hp] at hq; cases hq
          exact hz q c (by simp [assign', hqp, hq])
        cases hcr : c_new r
        · rcases ih₀ assign' hinj' (by rw [hcard']; omega) with ⟨z, hagree', hfail⟩
          refine ⟨z, hagree_sub z hagree', ?_⟩
          have hz_idx : z idx = false := by
            rw [← hidx_eq]
            have := congrFun (hagree' p c_new (by simp [assign'])) r
            simpa [phpColor, hcr] using this
          simpa [DecisionTree.eval_node, hz_idx] using hfail
        · rcases ih₁ assign' hinj' (by rw [hcard']; omega) with ⟨z, hagree', hfail⟩
          refine ⟨z, hagree_sub z hagree', ?_⟩
          have hz_idx : z idx = true := by
            rw [← hidx_eq]
            have := congrFun (hagree' p c_new (by simp [assign'])) r
            simpa [phpColor, hcr] using this
          simpa [DecisionTree.eval_node, hz_idx] using hfail
  by_contra hlt
  push Not at hlt
  have hle : t.depth ≤ 2 ^ k := by omega
  rcases hadv t (fun _ => none) (fun _ _ _ h => by cases h) (by simpa using hle) with ⟨z, _, hfail⟩
  exact hfail (ht z)

/-- **Exponential lifted separation `PHP_k ∘ IP_b ∈ TFNP^cc \ P^cc`**:
for every `1 ≤ k`:
1. `ipLiftRel (phpRel k)` has a `TFNP^cc` protocol of witness length `(3 * k + 2) + 2 * k * b`;
2. whenever `((2 ^ k + 1) * k) ^ 2048 ≤ 2 ^ b`, every deterministic protocol solving
   `ipLiftRel (phpRel k)` requires `(2 ^ k + 1) * b ≤ 768 * P.depth`. -/
theorem liftedPHP_tfnp_vs_det {k b : ℕ} (hk : 1 ≤ k) :
    (∃ PiFam : TFNPProtocol (Fin ((2 ^ k + 1) * k) → BitString b)
        (Fin ((2 ^ k + 1) * k) → BitString b)
        (Fin (2 ^ k + 1) × Fin (2 ^ k + 1)) ((3 * k + 2) + 2 * k * b),
      ComputesTFNP PiFam (ipLiftRel (b := b) (phpRel k))) ∧
    (((2 ^ k + 1) * k) ^ 2048 ≤ 2 ^ b →
      ∀ P : Protocol (Fin ((2 ^ k + 1) * k) → BitString b)
        (Fin ((2 ^ k + 1) * k) → BitString b) (Fin (2 ^ k + 1) × Fin (2 ^ k + 1)),
        (∀ x y, ipLiftRel (b := b) (phpRel k) x y (P.run x y)) →
        (2 ^ k + 1) * b ≤ 768 * P.depth) := by
  let m := 2 ^ k + 1
  let n := m * k
  refine ⟨?_, fun hb P hP => ?_⟩
  · let CertIdx := Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1)) × BitString k
    have hcard_idx : Fintype.card CertIdx = 2 ^ (3 * k + 2) := by
      simp only [CertIdx, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    let eqvIdx : CertIdx ≃ Fin (2 ^ (3 * k + 2)) := Fintype.equivFinOfCardEq hcard_idx
    let eqvAll : (Fin (2 ^ (3 * k + 2)) × (Fin (2 * k) → BitString b)) ≃
        Fin (2 ^ ((3 * k + 2) + 2 * k * b)) :=
      queryCertLiftEquiv (3 * k + 2) (2 * k) b
    let makeCert : Fin m → Fin m → BitString k → QueryCert n (2 * k) := fun i j c =>
      { coords := fun u =>
          if hu : u.val < k then phpIdx k i ⟨u.val, hu⟩
          else phpIdx k j ⟨u.val - k, by omega⟩
        vals := fun u =>
          if hu : u.val < k then c ⟨u.val, hu⟩
          else c ⟨u.val - k, by omega⟩ }
    have hmatch_makeCert : ∀ (i j : Fin m) (c : BitString k) (z : BitString n),
        (makeCert i j c).matches z = true ↔ phpColor k z i = c ∧ phpColor k z j = c := by
      intro i j c z
      simp only [QueryCert.matches, makeCert, decide_eq_true_eq]
      constructor
      · intro h
        refine ⟨funext fun r => ?_, funext fun r => ?_⟩
        · have hr := h ⟨r.val, by omega⟩
          simp only [r.isLt, ↓reduceDIte] at hr
          exact hr
        · have hr := h ⟨k + r.val, by omega⟩
          have hnot : ¬(k + r.val < k) := by omega
          simp only [hnot, ↓reduceDIte] at hr
          have hsub : (⟨k + r.val - k, by omega⟩ : Fin k) = r := Fin.ext (by dsimp; omega)
          rwa [hsub] at hr
      · rintro ⟨hi, hj⟩ u
        by_cases hu : u.val < k
        · simp only [hu, ↓reduceDIte]
          exact congrFun hi ⟨u.val, hu⟩
        · simp only [hu, ↓reduceDIte]
          exact congrFun hj ⟨u.val - k, by omega⟩
    let dflt : Fin m × Fin m := (⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩)
    let PiFam : TFNPProtocol (Fin n → BitString b) (Fin n → BitString b) (Fin m × Fin m)
        ((3 * k + 2) + 2 * k * b) :=
      { rects := fun w =>
          let pa := eqvAll.symm w
          let triple := eqvIdx.symm pa.1
          if h : triple.1.val < m ∧ triple.2.1.val < m ∧ triple.1.val ≠ triple.2.1.val then
            liftQueryCertRect
              (makeCert ⟨triple.1.val, h.1⟩ ⟨triple.2.1.val, h.2.1⟩ triple.2.2) pa.2
          else
            CommRect.empty _ _
        outputs := fun w =>
          let triple := eqvIdx.symm (eqvAll.symm w).1
          if h : triple.1.val < m ∧ triple.2.1.val < m ∧ triple.1.val ≠ triple.2.1.val then
            (⟨triple.1.val, h.1⟩, ⟨triple.2.1.val, h.2.1⟩)
          else
            dflt }
    refine ⟨PiFam, fun w x y hmem => ?_, fun x y => ?_⟩
    · dsimp only [PiFam] at hmem ⊢
      split_ifs at hmem ⊢ with h
      · rcases (mem_liftQueryCertRect_iff _ _ _ _).mp hmem with ⟨_, hmatch⟩
        rcases (hmatch_makeCert _ _ _ _).mp hmatch with ⟨h1, h2⟩
        exact ⟨fun heq => h.2.2 (by simpa using congrArg Fin.val heq), h1.trans h2.symm⟩
      · simp [CommRect.empty, CommRect.mem] at hmem
    · rcases phpRel_total k (ipLift x y) with ⟨⟨i, j⟩, hne, hcol⟩
      have hm_le : m ≤ 2 ^ (k + 1) := by
        dsimp [m]; rw [pow_succ]; have := Nat.two_pow_pos k; omega
      let i' : Fin (2 ^ (k + 1)) := ⟨i.val, lt_of_lt_of_le i.isLt hm_le⟩
      let j' : Fin (2 ^ (k + 1)) := ⟨j.val, lt_of_lt_of_le j.isLt hm_le⟩
      let c : BitString k := phpColor k (ipLift x y) i
      let cert := makeCert i j c
      let a : Fin (2 * k) → BitString b := fun u => x (cert.coords u)
      let w := eqvAll (eqvIdx (i', j', c), a)
      refine ⟨w, ?_⟩
      dsimp only [PiFam, w]
      rw [eqvAll.symm_apply_apply, eqvIdx.symm_apply_apply]
      have hcond : i'.val < m ∧ j'.val < m ∧ i'.val ≠ j'.val :=
        ⟨i.isLt, j.isLt, fun h => hne (Fin.ext h)⟩
      split_ifs with h
      · have hmake : makeCert ⟨i'.val, h.1⟩ ⟨j'.val, h.2.1⟩ c = cert := rfl
        rw [hmake]
        exact (mem_liftQueryCertRect_iff cert a x y).mpr
          ⟨fun _ => rfl, (hmatch_makeCert i j c (ipLift x y)).mpr ⟨rfl, hcol.symm⟩⟩
      · exact absurd hcond h
  · have hn2 : 2 ≤ (2 ^ k + 1) * k := by
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      calc 2 ≤ (2 ^ k + 1) * 1 := by rw [mul_one]; exact Nat.succ_le_succ h2k
        _ ≤ (2 ^ k + 1) * k := Nat.mul_le_mul_left _ hk
    obtain ⟨t, ht, hd⟩ := ipLift_exists_decisionTree hn2 hb (phpRel k) P hP
    exact (Nat.mul_le_mul_right b (decisionTree_php_depth_ge hk t ht)).trans hd

/-! ##. Randomized lifting transfers and separations -/

/-- **Randomized index-gadget lifting upper bound**: any randomized decision tree computing `f`
with error `≤ 1 / 4` lifts via `Lifting.ofDecisionTree` into a `ComputesBPP` protocol for
`fun x y => f (Lifting.ind x y)` of depth `≤ μ.depth * (Nat.clog 2 m + 1)`. -/
theorem randomizedDecisionTree_to_bpp_ind {n m : ℕ}
    (μ : Cslib.RandomizedDecisionTree (Fin n) Bool) (f : BitString n → Bool)
    (hμ : μ.Computes (1 / 4 : ℝ) f) :
    ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ)
      (PiFam : Ω → Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) Bool),
      (∀ ω, (PiFam ω).depth ≤ μ.depth * (Nat.clog 2 m + 1)) ∧
      ComputesBPP w PiFam (CommProb.ofTotal fun x y => f (Lifting.ind x y)) := by
  classical
  let Ω : Type := ↥μ.weights.support
  let w : Ω → ℝ := fun ω => μ.weights ω.1
  let PiFam : Ω → Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) Bool :=
    fun ω => Lifting.ofDecisionTree ω.1
  have hpw : IsProbWeight w := by
    refine ⟨fun ω => μ.weights_nonneg ω.1, ?_⟩
    dsimp only [w, Ω]
    rw [Finset.univ_eq_attach, Finset.sum_attach μ.weights.support (fun t => μ.weights t)]
    exact μ.total
  refine ⟨Ω, inferInstance, w, PiFam, fun ω => ?_, hpw, fun x y _ => ?_⟩
  · exact (Lifting.depth_ofDecisionTree_le ω.1).trans
      (Nat.mul_le_mul_right _ (Cslib.RandomizedDecisionTree.depth_le_depth ω.2))
  · let z := Lifting.ind x y
    have herr : μ.errorProb f z ≤ 1 / 4 := hμ z
    rw [Cslib.RandomizedDecisionTree.errorProb_eq_sum] at herr
    have hsum_err : (μ.weights.sum fun t v => v * if t.eval z = f z then (0 : ℝ) else 1) =
        ∑ ω ∈ Finset.univ.filter (fun ω : Ω => (PiFam ω).run x y ≠ f z), w ω := by
      rw [Finsupp.sum, ← Finset.sum_attach μ.weights.support, ← Finset.univ_eq_attach]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ => ?_
      dsimp only [PiFam, w, z]
      rw [Lifting.run_ofDecisionTree]
      by_cases heq : ω.1.eval (Lifting.ind x y) = f (Lifting.ind x y)
      · simp [heq]
      · simp [heq]
    let Good := Finset.univ.filter fun ω : Ω => (PiFam ω).run x y = f z
    let Bad := Finset.univ.filter fun ω : Ω => (PiFam ω).run x y ≠ f z
    have hd : Disjoint Good Bad := by
      rw [Finset.disjoint_filter]; intro ω _ h1 h2; exact h2 h1
    have hu : Good ∪ Bad = Finset.univ := by
      ext ω
      simp only [Good, Bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact eq_or_ne _ _
    have htot : (∑ ω ∈ Good, w ω) + (∑ ω ∈ Bad, w ω) = 1 := by
      rw [← Finset.sum_union hd, hu, hpw.2]
    change (3 / 4 : ℝ) ≤ ∑ ω ∈ Good, w ω
    rw [hsum_err] at herr
    linarith

/-- **Lifted randomized separation `OR_n ∘ IND_m^n ∈ NP^cc \ BPP^cc`**:
1. Whenever `1 ≤ n` and `n ≤ 2 ^ k`, `OR_n ∘ IND_m^n` has an `NP^cc` protocol of witness length
   `k + ⌈log₂ m⌉`;
2. Whenever `2 ≤ m`, every `BPP^cc` protocol of depth `≤ c` computing `OR_n ∘ IND_m^n` satisfies
   `n ≤ 2 ^ 16 * c + 2 ^ 12`. -/
theorem liftedOr_ind_np_vs_bpp :
    (∀ {n m k : ℕ}, 1 ≤ n → n ≤ 2 ^ k →
      ∃ PiFam : RectFamily (Fin n → Fin m) (Fin n → Fin m → Bool) (k + Nat.clog 2 m),
        ComputesNP PiFam (CommProb.ofTotal fun x y => orQueryFunc n (Lifting.ind x y))) ∧
    (∀ {n m c : ℕ} {Ω : Type} [Fintype Ω] (w : Ω → ℝ)
        (PiFam : Ω → Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) Bool),
      2 ≤ m →
      (∀ ω, (PiFam ω).depth ≤ c) →
      ComputesBPP w PiFam (CommProb.ofTotal fun x y => orQueryFunc n (Lifting.ind x y)) →
      n ≤ 2 ^ 16 * c + 2 ^ 12) := by
  refine ⟨fun {n m k} hn hnk => ?_, fun {n m c Ω} _ w PiFam hm hdepth hBPP => ?_⟩
  · let fam : Fin (2 ^ k) → QueryCert n 1 := fun i =>
      let idx : Fin n := if h : i.val < n then ⟨i.val, h⟩ else ⟨0, hn⟩
      ⟨fun _ => idx, fun _ => true⟩
    let PiFam0 := liftQueryCertFamilyInd (m := m) fam
    have hpow : 2 ^ (k + Nat.clog 2 m) = 2 ^ (k + 1 * Nat.clog 2 m) := by rw [one_mul]
    refine ⟨⟨fun w => PiFam0.rects (Fin.cast hpow w)⟩, fun x y _ => ?_⟩
    have hhit_cast :
        (⟨fun w => PiFam0.rects (Fin.cast hpow w)⟩ :
          RectFamily (Fin n → Fin m) (Fin n → Fin m → Bool) (k + Nat.clog 2 m)).hitCount x y =
        PiFam0.hitCount x y := by
      unfold RectFamily.hitCount
      refine Finset.card_bij (fun w _ => Fin.cast hpow w)
        (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
        (fun _ _ _ _ h => Fin.ext (by have hv := congrArg Fin.val h; simpa using hv))
        (fun u hu => ⟨Fin.cast hpow.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa using (Finset.mem_filter.mp hu).2⟩, by ext; rfl⟩)
    rw [hhit_cast, hitCount_liftQueryCertFamilyInd fam x y]
    simp only [CommProb.ofTotal, orQueryFunc]
    by_cases hex : ∃ j : Fin n, Lifting.ind x y j = true
    · rcases hex with ⟨j, hj⟩
      have h1 : 1 ≤ (Finset.univ.filter fun i : Fin (2 ^ k) =>
          (fam i).matches (Lifting.ind x y) = true).card := by
        refine Finset.one_le_card.mpr ⟨⟨j.val, lt_of_lt_of_le j.isLt hnk⟩, ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [fam, j.isLt, ↓reduceDIte, QueryCert.matches, decide_eq_true_eq]
        intro _
        exact hj
      rw [decide_eq_true h1, decide_eq_true ⟨j, hj⟩]
    · push Not at hex
      have h0 : ¬(1 ≤ (Finset.univ.filter fun i : Fin (2 ^ k) =>
          (fam i).matches (Lifting.ind x y) = true).card) := by
        intro h1
        rcases Finset.one_le_card.mp h1 with ⟨i, hi⟩
        have hm' := (Finset.mem_filter.mp hi).2
        simp only [fam, QueryCert.matches, decide_eq_true_eq] at hm'
        exact hex _ (hm' 0)
      rw [decide_eq_false h0, decide_eq_false (by push Not; exact hex)]
  · let gA : BitString n → Fin n → Fin m := fun x i =>
      if x i then ⟨1, hm⟩ else ⟨0, by omega⟩
    let gB : BitString n → Fin n → Fin m → Bool := fun y i a =>
      if a.val = 1 then y i else false
    have hred : ∀ x y : BitString n,
        (!orQueryFunc n (Lifting.ind (gA x) (gB y))) = disjointness x y := by
      intro x y
      unfold orQueryFunc disjointness Lifting.ind gA gB
      have hcoord : ∀ i : Fin n,
          (if (if x i = true then (⟨1, hm⟩ : Fin m) else ⟨0, by omega⟩).val = 1 then y i
            else false) = (x i && y i) := by
        intro i
        cases x i <;> simp
      simp_rw [hcoord]
      by_cases hex : ∃ i : Fin n, (x i && y i) = true
      · rcases hex with ⟨i, hi⟩
        have hnot : ¬(∀ j : Fin n, (x j && y j) = false) := fun h => by
          have := h i; rw [hi] at this; cases this
        rw [decide_eq_true ⟨i, hi⟩, Bool.not_true]
        symm
        rw [decide_eq_false_iff_not]
        exact hnot
      · push Not at hex
        have hall : ∀ j : Fin n, (x j && y j) = false := fun j => Bool.eq_false_iff.mpr (hex j)
        rw [decide_eq_false (by push Not; exact hex), Bool.not_false]
        symm
        exact @decide_eq_true _ Fintype.decidableForallFintype hall
    let PiDisj : Ω → Protocol (BitString n) (BitString n) Bool :=
      fun ω => ((PiFam ω).comap gA gB).map Bool.not
    have hdepth_disj : ∀ ω, (PiDisj ω).depth ≤ c := fun ω => by
      simpa [PiDisj] using hdepth ω
    have hBPP_disj : ComputesBPP w PiDisj (CommProb.ofTotal (disjointness : BitString n → _)) := by
      refine ⟨hBPP.1, fun x y _ => ?_⟩
      have h := hBPP.2 (gA x) (gB y) rfl
      have hfilt : (Finset.univ.filter fun ω : Ω =>
            (PiDisj ω).run x y = disjointness x y) =
          (Finset.univ.filter fun ω : Ω =>
            (PiFam ω).run (gA x) (gB y) = orQueryFunc n (Lifting.ind (gA x) (gB y))) := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, PiDisj, Protocol.run_map,
          Protocol.run_comap]
        rw [← hred x y]
        cases (PiFam ω).run (gA x) (gB y) <;>
          cases orQueryFunc n (Lifting.ind (gA x) (gB y)) <;> decide
      change (3 / 4 : ℝ) ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Ω =>
        (PiDisj ω).run x y = disjointness x y), w ω
      rw [hfilt]
      exact h
    obtain ⟨μ, hμ_depth, hμ_solves⟩ := computesBPP_to_publicCoin_solves hBPP_disj hdepth_disj
    have hμ_fun : μ.Solves (1 / 3 : ℝ) (fun x y b => disjointness x y = b) Set.univ Set.univ := by
      have h1 : μ.Solves (1 / 4 : ℝ) (fun x y b => disjointness x y = b) Set.univ Set.univ := by
        intro x hx y hy
        have h := hμ_solves x hx y hy
        have heq : (CommProb.ofTotal (disjointness : BitString n → _)).toRel =
            (fun x y b => disjointness x y = b) := by
          funext u v b; simp [CommProb.toRel, CommProb.ofTotal, eq_comm]
        rwa [heq] at h
      exact h1.mono (by norm_num) subset_rfl subset_rfl
    have hec : PublicCoin.ecomplexityFun (1 / 3 : ℝ)
        (disjointness : BitString n → BitString n → Bool) ≤ c :=
      (PublicCoin.ecomplexity_le_depth hμ_fun).trans hμ_depth
    have hlb := PublicCoin.le_mul_ecomplexityFun_disjointness_add n
    have hle : (n : ℕ∞) ≤ ((2 ^ 16 * c + 2 ^ 12 : ℕ) : ℕ∞) := by
      refine hlb.trans ?_
      have hmul : (2 ^ 16 : ℕ∞) * PublicCoin.ecomplexityFun (1 / 3)
            (disjointness : BitString n → BitString n → Bool) ≤ (2 ^ 16 : ℕ∞) * c :=
        mul_le_mul_right hec (2 ^ 16)
      calc (2 ^ 16 : ℕ∞) * PublicCoin.ecomplexityFun (1 / 3)
              (disjointness : BitString n → BitString n → Bool) + 2 ^ 12
          ≤ (2 ^ 16 : ℕ∞) * c + 2 ^ 12 := add_le_add_left hmul _
        _ = ((2 ^ 16 * c + 2 ^ 12 : ℕ) : ℕ∞) := by push_cast; rfl
    exact_mod_cast hle

/-- **Lifted parity separation `PARITY_n ∘ IP_b^n ∈ ⊕P^cc \ (PP^cc ∪ BPP^cc)`**:
1. Whenever `n * b ≤ 2 ^ k`, `PARITY_n ∘ IP_b^n` has a `⊕P^cc` protocol of cost `k`;
2. Every `BPP^cc` protocol of depth `≤ c` satisfies `n * b ≤ 2 * (c + 1)`;
3. Every `PP^cc` protocol over `Fin (2 ^ r)` of depth `≤ c` satisfies `n * b ≤ 2 * (r + c)`. -/
theorem liftedParity_ip_parityP_vs_bpp_pp (n b : ℕ) :
    (∀ {k : ℕ}, n * b ≤ 2 ^ k →
      ∃ PiFam : RectFamily (Fin n → BitString b) (Fin n → BitString b) k,
        ComputesParityP PiFam (CommProb.ofTotal (ipLiftFunc (b := b) (Cslib.parity n)))) ∧
    (∀ {Ω : Type} [Fintype Ω] {c : ℕ} (w : Ω → ℝ)
        (PiFam : Ω → Protocol (Fin n → BitString b) (Fin n → BitString b) Bool),
      (∀ ω, (PiFam ω).depth ≤ c) →
      ComputesBPP w PiFam (CommProb.ofTotal (ipLiftFunc (b := b) (Cslib.parity n))) →
      n * b ≤ 2 * (c + 1)) ∧
    (∀ {r c : ℕ}
        (PiFam : Fin (2 ^ r) → Protocol (Fin n → BitString b) (Fin n → BitString b) Bool),
      (∀ ω, (PiFam ω).depth ≤ c) →
      ComputesPP PiFam (CommProb.ofTotal (ipLiftFunc (b := b) (Cslib.parity n))) →
      n * b ≤ 2 * (r + c)) := by
  let eqvFlat : (Fin n × Fin b) ≃ Fin (n * b) := finProdFinEquiv
  let flat : (Fin n → BitString b) → BitString (n * b) :=
    fun x idx => x (eqvFlat.symm idx).1 (eqvFlat.symm idx).2
  let unflat : BitString (n * b) → (Fin n → BitString b) :=
    fun u i j => u (eqvFlat (i, j))
  have hflat_unflat : ∀ u : BitString (n * b), flat (unflat u) = u := fun u => by
    funext idx; simp [flat, unflat]
  have hunflat_flat : ∀ x : Fin n → BitString b, unflat (flat x) = x := fun x => by
    funext i j; simp [flat, unflat]
  have hparity_eq_ip : ∀ x y : Fin n → BitString b,
      ipLiftFunc (b := b) (Cslib.parity n) x y = ip2Func (n * b) (flat x) (flat y) := by
    intro x y
    rw [← dotProduct_eq_ip2Func]
    unfold ipLiftFunc ipLift Cslib.parity dotProduct
    rw [Cslib.parityOn_eq_sum]
    have hsum : (∑ i : Fin n, ∑ j : Fin b, x i j * y i j) =
        ∑ idx : Fin (n * b), flat x idx * flat y idx := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv eqvFlat _ _ fun p => ?_
      simp [flat]
    exact hsum
  have hip_eq_parity : ∀ u v : BitString (n * b),
      ip2Func (n * b) u v = ipLiftFunc (b := b) (Cslib.parity n) (unflat u) (unflat v) := by
    intro u v
    rw [hparity_eq_ip, hflat_unflat, hflat_unflat]
  have hip_sep := ip2_discrepancy_and_parityP_vs_pp_separation (n * b)
  refine ⟨fun {k} hk => ?_, fun {Ω} _ {c} w PiFam hd hBPP => ?_, fun {r c} PiFam hd hPP => ?_⟩
  · refine ⟨(interRectFamily hk).comap flat flat, fun x y _ => ?_⟩
    rw [RectFamily.hitCount_comap]
    have h := hip_sep.1 hk (flat x) (flat y) rfl
    simpa [CommProb.ofTotal, hparity_eq_ip x y] using h
  · let PiFlat : Ω → Protocol (BitString (n * b)) (BitString (n * b)) Bool :=
      fun ω => (PiFam ω).comap unflat unflat
    have hBPP_flat : ComputesBPP w PiFlat (CommProb.ofTotal (ip2Func (n * b))) := by
      refine ⟨hBPP.1, fun u v _ => ?_⟩
      have h := hBPP.2 (unflat u) (unflat v) rfl
      have hfilt : (Finset.univ.filter fun ω : Ω =>
            (PiFlat ω).run u v = ip2Func (n * b) u v) =
          (Finset.univ.filter fun ω : Ω =>
            (PiFam ω).run (unflat u) (unflat v) =
              ipLiftFunc (b := b) (Cslib.parity n) (unflat u) (unflat v)) := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, PiFlat, Protocol.run_comap,
          hip_eq_parity u v]
      change (3 / 4 : ℝ) ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Ω =>
        (PiFlat ω).run u v = ip2Func (n * b) u v), w ω
      rw [hfilt]
      exact h
    exact hip_sep.2.2.2 w PiFlat (fun ω => by simpa [PiFlat] using hd ω) hBPP_flat
  · let PiFlat : Fin (2 ^ r) → Protocol (BitString (n * b)) (BitString (n * b)) Bool :=
      fun ω => (PiFam ω).comap unflat unflat
    have hPP_flat : ComputesPP PiFlat (CommProb.ofTotal (ip2Func (n * b))) := by
      intro u v _
      have h := hPP (unflat u) (unflat v) rfl
      have hfilt : (Finset.univ.filter fun ω : Fin (2 ^ r) =>
            (PiFlat ω).run u v = ip2Func (n * b) u v) =
          (Finset.univ.filter fun ω : Fin (2 ^ r) =>
            (PiFam ω).run (unflat u) (unflat v) =
              ipLiftFunc (b := b) (Cslib.parity n) (unflat u) (unflat v)) := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, PiFlat, Protocol.run_comap,
          hip_eq_parity u v]
      change 2 ^ r < 2 * (Finset.univ.filter fun ω : Fin (2 ^ r) =>
        (PiFlat ω).run u v = ip2Func (n * b) u v).card
      rw [hfilt]
      exact h
    exact hip_sep.2.2.1 PiFlat (fun ω => by simpa [PiFlat] using hd ω) hPP_flat

end Cslib.Communication.Classes
