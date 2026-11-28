/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Communication.Rectangle
public import CslibFrontier.Computability.Communication.Operations
public import CslibFrontier.Computability.Communication.Nondeterministic.PartitionCover
public import CslibFrontier.Computability.Communication.Randomized
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Communication complexity classes and protocol models

This module defines partial and total two-party Boolean communication problems, finite
combinatorial rectangles, ternary outputs, finite probability weights, and protocol correctness
predicates spanning the structural hierarchy of two-party communication complexity classes:
deterministic (`P^cc`), nondeterministic (`NP^cc`, `coNP^cc`), unambiguous (`UP^cc`),
bounded-ambiguity (`FewP^cc`), unique-witness (`US^cc`), parity (`⊕P^cc`), difference (`DP^cc`,
`coDP^cc`), single-oracle (`P^{NP[1],cc}`, `ZPP^{NP[1],cc}`), randomized (`ZPP^cc`, `RP^cc`,
`coRP^cc`, `BPP^cc`), interactive proof (`MA^cc`, `AM^cc`), small bounded-error (`SBP^cc`),
postselected (`PostBPP^cc`, `UPostBPP_□^cc`), probabilistic (`PP^cc`, `UPP_□^cc`), symmetric
alternation (`S_2^cc`), and total functional nondeterministic search (`TFNP^cc`).

All deterministic and randomized protocol models are built directly on top of
`Cslib.Communication.Protocol` and include exact bridge lemmas to
`Cslib.Communication.Protocol.Solves`, `Cslib.Communication.Nondeterministic.HasCover`,
`Cslib.Communication.Nondeterministic.IsPartitionCover`, and
`Cslib.Communication.PublicCoin.Solves`.

## Main definitions

* `Cslib.Communication.Classes.CommProb`: partial two-party Boolean communication problem.
* `Cslib.Communication.Classes.CommRect`, `Cslib.Communication.Classes.protocolLeafRect`:
  finite combinatorial rectangles and the leaf rectangles of a `Protocol`.
* `Cslib.Communication.Classes.TernaryOut`, `Cslib.Communication.Classes.IsProbWeight`:
  ternary outputs `{0, 1, ⊥}` and finite probability weights.
* `Cslib.Communication.Classes.RectFamily`, `Cslib.Communication.Classes.DPProtocol`,
  `Cslib.Communication.Classes.PNP1Protocol`, `Cslib.Communication.Classes.LabeledRectFamily`,
  `Cslib.Communication.Classes.S2PProtocol`, `Cslib.Communication.Classes.TFNPProtocol`:
  protocol carriers across the communication complexity landscape.
* `Cslib.Communication.Classes.ComputesDet`, `ComputesNP`, `ComputesCoNP`, `ComputesUP`,
  `ComputesFewP`, `ComputesUS`, `ComputesParityP`, `ComputesDP`, `ComputesCoDP`,
  `ComputesPNP1`, `ComputesZPPNP1`, `ComputesZPP`, `ComputesRP`, `ComputesCoRP`,
  `ComputesBPP`, `ComputesMA`, `ComputesAM`, `ComputesSBP`, `ComputesPostBPP`,
  `ComputesUPostBPPRect`, `ComputesPP`, `ComputesUPPRect`, `ComputesS2P`, `ComputesTFNP`.

## Main results

* `Cslib.Communication.Classes.mem_protocolLeafRect_iff`: leaf rectangles characterize protocol
  transcripts.
* `Cslib.Communication.Classes.computesDet_iff_protocol_solves`: equivalence with
  `Protocol.Solves`.
* `Cslib.Communication.Classes.computesNP_iff_hasCover`: equivalence between `ComputesNP` and
  `Nondeterministic.HasCover`.
* `Cslib.Communication.Classes.computesUP_iff_isPartitionCover`: equivalence between `ComputesUP`
  and `Nondeterministic.IsPartitionCover`.
* `Cslib.Communication.Classes.computesBPP_to_publicCoin_solves`: conversion of `ComputesBPP`
  families to `PublicCoin.Solves` at error `1 / 4`.
-/

@[expose] public section

namespace Cslib.Communication.Classes

open scoped BigOperators
open Cslib.Communication

/-! ## Partial and total two-party communication problems -/

/-- Partial (promise) two-party Boolean communication problem with domain mask `dom` and target
value `val`. -/
structure CommProb (X Y : Type) : Type where
  /-- Indicator for the promise domain. -/
  dom : X → Y → Bool
  /-- Target Boolean output on the promise domain. -/
  val : X → Y → Bool

/-- Embed a total Boolean function `F : X → Y → Bool` as an everywhere-defined `CommProb X Y`. -/
def CommProb.ofTotal {X Y : Type} (F : X → Y → Bool) : CommProb X Y where
  dom := fun _ _ => true
  val := F

/-- Negated partial communication problem on the same domain. -/
def CommProb.neg {X Y : Type} (F : CommProb X Y) : CommProb X Y where
  dom := F.dom
  val := fun x y => !(F.val x y)

@[simp]
theorem CommProb.neg_neg {X Y : Type} (F : CommProb X Y) : F.neg.neg = F := by
  cases F
  simp [CommProb.neg]

/-- Pullback of a partial communication problem along local preprocessing maps `(gA, gB)`. -/
def CommProb.comap {X Y X' Y' : Type} (gA : X → X') (gB : Y → Y') (F : CommProb X' Y') :
    CommProb X Y where
  dom := fun x y => F.dom (gA x) (gB y)
  val := fun x y => F.val (gA x) (gB y)

/-- Predicate asserting that a communication problem is total (`dom x y = true` everywhere). -/
def IsTotalCommProb {X Y : Type} (F : CommProb X Y) : Prop :=
  ∀ (x : X) (y : Y), F.dom x y = true

theorem isTotalCommProb_ofTotal {X Y : Type} (F : X → Y → Bool) :
    IsTotalCommProb (CommProb.ofTotal F) :=
  fun _ _ => rfl

/-- View a partial communication problem as a Boolean relation accepting every output outside its
promise domain. -/
def CommProb.toRel {X Y : Type} (F : CommProb X Y) : X → Y → Bool → Prop :=
  fun x y b => F.dom x y = true → F.val x y = b

/-! ## Finite combinatorial rectangles and leaf partitions -/

/-- Finite combinatorial rectangle `leftSet × rightSet ⊆ X × Y`. -/
structure CommRect (X Y : Type) : Type where
  /-- Alice's side of the rectangle. -/
  leftSet : Finset X
  /-- Bob's side of the rectangle. -/
  rightSet : Finset Y

/-- Empty combinatorial rectangle `∅ × ∅`. -/
def CommRect.empty (X Y : Type) : CommRect X Y :=
  ⟨∅, ∅⟩

/-- Universal combinatorial rectangle `X × Y`. -/
def CommRect.univ (X Y : Type) [Fintype X] [Fintype Y] : CommRect X Y :=
  ⟨Finset.univ, Finset.univ⟩

/-- Boolean membership indicator `(x, y) ∈ R`. -/
def CommRect.mem {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (R : CommRect X Y) (x : X) (y : Y) : Bool :=
  decide (x ∈ R.leftSet) && decide (y ∈ R.rightSet)

/-- Intersection of two combinatorial rectangles `(A₁ ∩ A₂) × (B₁ ∩ B₂)`. -/
def CommRect.inter {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (R₁ R₂ : CommRect X Y) : CommRect X Y :=
  ⟨R₁.leftSet ∩ R₂.leftSet, R₁.rightSet ∩ R₂.rightSet⟩

/-- Pullback of a combinatorial rectangle along product maps `(fA, fB)`. -/
def CommRect.comap {X' Y' X Y : Type} [Fintype X'] [Fintype Y'] [DecidableEq X] [DecidableEq Y]
    (fA : X' → X) (fB : Y' → Y) (R : CommRect X Y) : CommRect X' Y' :=
  ⟨Finset.univ.filter (fun x' => fA x' ∈ R.leftSet),
   Finset.univ.filter (fun y' => fB y' ∈ R.rightSet)⟩

/-- Two-bit deterministic protocol testing membership in `R` and returning `hitVal` or `missVal`. -/
def CommRect.testProto {X Y α : Type} [DecidableEq X] [DecidableEq Y]
    (R : CommRect X Y) (hitVal missVal : α) : Protocol X Y α :=
  .alice (fun x => decide (x ∈ R.leftSet))
    (.output missVal)
    (.bob (fun y => decide (y ∈ R.rightSet)) (.output missVal) (.output hitVal))

@[simp]
theorem CommRect.run_testProto {X Y α : Type} [DecidableEq X] [DecidableEq Y]
    (R : CommRect X Y) (hitVal missVal : α) (x : X) (y : Y) :
    (R.testProto hitVal missVal).run x y = if R.mem x y then hitVal else missVal := by
  by_cases hx : x ∈ R.leftSet <;> by_cases hy : y ∈ R.rightSet <;>
    simp [CommRect.testProto, CommRect.mem, hx, hy]

theorem CommRect.depth_testProto_le {X Y α : Type} [DecidableEq X] [DecidableEq Y]
    (R : CommRect X Y) (hitVal missVal : α) :
    (R.testProto hitVal missVal).depth ≤ 2 := by
  simp [CommRect.testProto]

@[simp]
theorem CommRect.mem_inter {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (R₁ R₂ : CommRect X Y) (x : X) (y : Y) :
    (R₁.inter R₂).mem x y = (R₁.mem x y && R₂.mem x y) := by
  simp only [CommRect.inter, CommRect.mem, Finset.mem_inter]
  by_cases hx1 : x ∈ R₁.leftSet <;> by_cases hx2 : x ∈ R₂.leftSet <;>
    by_cases hy1 : y ∈ R₁.rightSet <;> by_cases hy2 : y ∈ R₂.rightSet <;> simp [*]

@[simp]
theorem CommRect.mem_comap {X' Y' X Y : Type} [Fintype X'] [Fintype Y']
    [DecidableEq X'] [DecidableEq Y'] [DecidableEq X] [DecidableEq Y]
    (fA : X' → X) (fB : Y' → Y) (R : CommRect X Y) (x' : X') (y' : Y') :
    (R.comap fA fB).mem x' y' = R.mem (fA x') (fB y') := by
  simp [CommRect.comap, CommRect.mem]

open Classical in
/-- Finite combinatorial rectangle associated with leaf `ℓ : Fin p.leafCount` of a deterministic
protocol `p : Protocol X Y α`. -/
noncomputable def protocolLeafRect {X Y α : Type} [Fintype X] [Fintype Y]
    (p : Protocol X Y α) (ℓ : Fin p.leafCount) : CommRect X Y where
  leftSet := Finset.univ.filter fun x => x ∈ p.leafAlice ℓ
  rightSet := Finset.univ.filter fun y => y ∈ p.leafBob ℓ

/-- Input `(x, y)` lies in `protocolLeafRect p ℓ` if and only if `p.leaf x y = ℓ`. -/
theorem mem_protocolLeafRect_iff {X Y α : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (p : Protocol X Y α) (ℓ : Fin p.leafCount) (x : X) (y : Y) :
    (protocolLeafRect p ℓ).mem x y = true ↔ p.leaf x y = ℓ := by
  classical
  rw [Protocol.leaf_eq_iff]
  simp [protocolLeafRect, CommRect.mem]

/-! ## Ternary outputs and finite probability weights -/

/-- Ternary output alphabet `{0, 1, ⊥}` for zero-error and postselected communication protocols. -/
inductive TernaryOut : Type
  /-- Output `0`. -/
  | zero : TernaryOut
  /-- Output `1`. -/
  | one : TernaryOut
  /-- Abort / abstain symbol `⊥`. -/
  | bot : TernaryOut
  deriving DecidableEq, Repr

/-- Embed `Bool` into `TernaryOut` (`false ↦ zero`, `true ↦ one`). -/
def TernaryOut.ofBool : Bool → TernaryOut
  | false => .zero
  | true => .one

theorem TernaryOut.ofBool_injective : Function.Injective TernaryOut.ofBool := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

/-- Predicate asserting that `w : Ω → ℝ` is a finite probability mass function. -/
def IsProbWeight {Ω : Type} [Fintype Ω] (w : Ω → ℝ) : Prop :=
  (∀ ω : Ω, 0 ≤ w ω) ∧ (∑ ω : Ω, w ω) = 1

/-- Canonical uniform probability weight `1 / 2^r` on `Fin (2 ^ r)`. -/
noncomputable def unifCoinWeight (r : ℕ) : Fin (2 ^ r) → ℝ :=
  fun _ => (1 : ℝ) / (2 ^ r : ℝ)

theorem isProbWeight_unifCoinWeight (r : ℕ) : IsProbWeight (unifCoinWeight r) := by
  refine ⟨fun _ => by unfold unifCoinWeight; positivity, ?_⟩
  unfold unifCoinWeight
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have hpos : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
  field_simp [hpos.ne']

/-- Product probability weight `(ω₁, ω₂) ↦ w₁ ω₁ * w₂ ω₂` on `Ω₁ × Ω₂`. -/
def prodWeight {Ω₁ Ω₂ : Type} (w₁ : Ω₁ → ℝ) (w₂ : Ω₂ → ℝ) : Ω₁ × Ω₂ → ℝ :=
  fun p => w₁ p.1 * w₂ p.2

theorem isProbWeight_prodWeight {Ω₁ Ω₂ : Type} [Fintype Ω₁] [Fintype Ω₂]
    {w₁ : Ω₁ → ℝ} {w₂ : Ω₂ → ℝ} (h₁ : IsProbWeight w₁) (h₂ : IsProbWeight w₂) :
    IsProbWeight (prodWeight w₁ w₂) := by
  refine ⟨fun p => mul_nonneg (h₁.1 p.1) (h₂.1 p.2), ?_⟩
  unfold prodWeight
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, h₂.2, mul_one]
  exact h₁.2

/-! ## Communication complexity classes and protocol carriers -/

/-- Deterministic communication correctness (`P^cc`) on `Cslib.Communication.Protocol`. -/
def ComputesDet {X Y : Type} (P : Protocol X Y Bool) (F : CommProb X Y) : Prop :=
  ∀ (x : X) (y : Y), F.dom x y = true → P.run x y = F.val x y

/-- Cost-`k` family of `2^k` combinatorial witness rectangles. -/
structure RectFamily (X Y : Type) (k : ℕ) : Type where
  /-- The `2^k` witness rectangles. -/
  rects : Fin (2 ^ k) → CommRect X Y

/-- Pullback a `RectFamily X' Y' k` along local preprocessing maps `(gA, gB)`. -/
def RectFamily.comap {X Y X' Y' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [DecidableEq X'] [DecidableEq Y'] {k : ℕ}
    (gA : X → X') (gB : Y → Y') (PiFam : RectFamily X' Y' k) : RectFamily X Y k where
  rects := fun i => (PiFam.rects i).comap gA gB

/-- Number of witness indices `w : Fin (2 ^ k)` whose rectangle contains `(x, y)`. -/
def RectFamily.hitCount {X Y : Type} [DecidableEq X] [DecidableEq Y] {k : ℕ}
    (PiFam : RectFamily X Y k) (x : X) (y : Y) : ℕ :=
  (Finset.univ.filter fun w : Fin (2 ^ k) => (PiFam.rects w).mem x y = true).card

@[simp]
theorem RectFamily.hitCount_comap {X Y X' Y' : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [DecidableEq X'] [DecidableEq Y'] {k : ℕ}
    (gA : X → X') (gB : Y → Y') (PiFam : RectFamily X' Y' k) (x : X) (y : Y) :
    (PiFam.comap gA gB).hitCount x y = PiFam.hitCount (gA x) (gB y) := by
  unfold RectFamily.comap RectFamily.hitCount
  congr 1
  ext w
  simp [CommRect.mem_comap]

/-- Nondeterministic `NP^cc` correctness (`hitCount ≥ 1 ↔ F(x, y) = 1`). -/
def ComputesNP {X Y : Type} [DecidableEq X] [DecidableEq Y] {k : ℕ}
    (PiFam : RectFamily X Y k) (F : CommProb X Y) : Prop :=
  ∀ (x : X) (y : Y), F.dom x y = true → decide (1 ≤ PiFam.hitCount x y) = F.val x y

/-- Co-nondeterministic `coNP^cc` correctness (`NP^cc` protocol for `¬F`). -/
def ComputesCoNP {X Y : Type} [DecidableEq X] [DecidableEq Y] {k : ℕ}
    (PiFam : RectFamily X Y k) (F : CommProb X Y) : Prop :=
  ComputesNP PiFam F.neg

/-- Unambiguous `UP^cc` correctness (`hitCount = 1` on `1`-inputs, `0` on `0`-inputs). -/
def ComputesUP {X Y : Type} [DecidableEq X] [DecidableEq Y] {k : ℕ}
    (PiFam : RectFamily X Y k) (F : CommProb X Y) : Prop :=
  ∀ (x : X) (y : Y), F.dom x y = true →
    if F.val x y then PiFam.hitCount x y = 1 else PiFam.hitCount x y = 0

/-- Bounded-ambiguity `FewP_a^cc` correctness (`1 ≤ hitCount ≤ a` on `1`-inputs, `0` on
`0`-inputs). -/
def ComputesFewP {X Y : Type} [DecidableEq X] [DecidableEq Y] (a : ℕ) {k : ℕ}
    (PiFam : RectFamily X Y k) (F : CommProb X Y) : Prop :=
  ∀ (x : X) (y : Y), F.dom x y = true →
    if F.val x y then 1 ≤ PiFam.hitCount x y ∧ PiFam.hitCount x y ≤ a else PiFam.hitCount x y = 0

/-- Unique-witness `US^cc` correctness (`hitCount = 1 ↔ F(x, y) = 1`). -/
def ComputesUS {X Y : Type} [DecidableEq X] [DecidableEq Y] {k : ℕ}
    (PiFam : RectFamily X Y k) (F : CommProb X Y) : Prop :=
  ∀ (x : X) (y : Y), F.dom x y = true → decide (PiFam.hitCount x y = 1) = F.val x y

/-- Parity `⊕P^cc` correctness (`hitCount % 2 = 1 ↔ F(x, y) = 1`). -/
def ComputesParityP {X Y : Type} [DecidableEq X] [DecidableEq Y] {k : ℕ}
    (PiFam : RectFamily X Y k) (F : CommProb X Y) : Prop :=
  ∀ (x : X) (y : Y), F.dom x y = true → decide (PiFam.hitCount x y % 2 = 1) = F.val x y

/-- Difference-class `DP^cc` protocol carrier: pair of covers `(pos, neg)` representing
`⋃ S_w \ ⋃ T_w`. -/
structure DPProtocol (X Y : Type) (k : ℕ) : Type where
  /-- Positive witness rectangle family. -/
  pos : RectFamily X Y k
  /-- Excluded negative witness rectangle family. -/
  neg : RectFamily X Y k

/-- Output of a `DPProtocol`: `true` iff `(x, y)` hits `pos` and avoids `neg`. -/
def DPProtocol.eval {X Y : Type} [DecidableEq X] [DecidableEq Y] {k : ℕ}
    (PiFam : DPProtocol X Y k) (x : X) (y : Y) : Bool :=
  decide (1 ≤ PiFam.pos.hitCount x y) && decide (PiFam.neg.hitCount x y = 0)

/-- `DP^cc` correctness. -/
def ComputesDP {X Y : Type} [DecidableEq X] [DecidableEq Y] {k : ℕ}
    (PiFam : DPProtocol X Y k) (F : CommProb X Y) : Prop :=
  ∀ (x : X) (y : Y), F.dom x y = true → PiFam.eval x y = F.val x y

/-- `coDP^cc` correctness (`DP^cc` for `¬F`). -/
def ComputesCoDP {X Y : Type} [DecidableEq X] [DecidableEq Y] {k : ℕ}
    (PiFam : DPProtocol X Y k) (F : CommProb X Y) : Prop :=
  ComputesDP PiFam F.neg

/-- Single-`NP`-oracle protocol carrier (`P^{NP[1],cc}` when `Out = Bool`, constituent of
`ZPP^{NP[1],cc}` when `Out = TernaryOut`). -/
structure PNP1Protocol (X Y Out : Type) (k : ℕ) : Type where
  /-- Base deterministic protocol selecting at each leaf a rectangle family and output map. -/
  base : Protocol X Y (RectFamily X Y k × (Bool → Out))

/-- Evaluation of a `PNP1Protocol`: run `base` to leaf `(fam, outFn)` and apply `outFn` to the
single `NP` oracle answer `decide (1 ≤ fam.hitCount x y)`. -/
def PNP1Protocol.eval {X Y Out : Type} [DecidableEq X] [DecidableEq Y] {k : ℕ}
    (PiFam : PNP1Protocol X Y Out k) (x : X) (y : Y) : Out :=
  let leafData := PiFam.base.run x y
  leafData.2 (decide (1 ≤ leafData.1.hitCount x y))

/-- Total communication plus oracle witness cost `k + base.depth` of a `PNP1Protocol`. -/
def PNP1Protocol.cost {X Y Out : Type} {k : ℕ} (PiFam : PNP1Protocol X Y Out k) : ℕ :=
  k + PiFam.base.depth

/-- `P^{NP[1],cc}` correctness. -/
def ComputesPNP1 {X Y : Type} [DecidableEq X] [DecidableEq Y] {k : ℕ}
    (PiFam : PNP1Protocol X Y Bool k) (F : CommProb X Y) : Prop :=
  ∀ (x : X) (y : Y), F.dom x y = true → PiFam.eval x y = F.val x y

/-- `ZPP^{NP[1],cc}` correctness: zero-sided error with abort probability `≤ abortBound`. -/
def ComputesZPPNP1 {X Y Ω : Type} [Fintype Ω] [DecidableEq X] [DecidableEq Y] {k : ℕ}
    (w : Ω → ℝ) (PiFam : Ω → PNP1Protocol X Y TernaryOut k)
    (F : CommProb X Y) (abortBound : ℝ) : Prop :=
  IsProbWeight w ∧
  ∀ (x : X) (y : Y), F.dom x y = true →
    (∀ ω : Ω, (PiFam ω).eval x y = TernaryOut.ofBool (F.val x y) ∨ (PiFam ω).eval x y = .bot) ∧
    (∑ ω ∈ Finset.univ.filter (fun ω => (PiFam ω).eval x y = .bot), w ω) ≤ abortBound

/-- Zero-error `ZPP^cc` correctness (success probability `≥ 3 / 4`). -/
def ComputesZPP {X Y Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (PiFam : Ω → Protocol X Y TernaryOut) (F : CommProb X Y) : Prop :=
  IsProbWeight w ∧
  ∀ (x : X) (y : Y), F.dom x y = true →
    (∀ ω : Ω, (PiFam ω).run x y = TernaryOut.ofBool (F.val x y) ∨ (PiFam ω).run x y = .bot) ∧
    (3 / 4 : ℝ) ≤ ∑ ω ∈ Finset.univ.filter
      (fun ω => (PiFam ω).run x y = TernaryOut.ofBool (F.val x y)), w ω

/-- One-sided-error `RP^cc` correctness (acceptance `≥ 1 / 2` on `1`-inputs, `0` error on
`0`-inputs). -/
def ComputesRP {X Y Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (PiFam : Ω → Protocol X Y Bool) (F : CommProb X Y) : Prop :=
  IsProbWeight w ∧
  ∀ (x : X) (y : Y), F.dom x y = true →
    if F.val x y then
      (1 / 2 : ℝ) ≤ ∑ ω ∈ Finset.univ.filter (fun ω => (PiFam ω).run x y = true), w ω
    else
      ∀ ω : Ω, (PiFam ω).run x y = false

/-- Co-one-sided-error `coRP^cc` correctness (`0` error on `1`-inputs, rejection `≥ 1 / 2` on
`0`-inputs). -/
def ComputesCoRP {X Y Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (PiFam : Ω → Protocol X Y Bool) (F : CommProb X Y) : Prop :=
  IsProbWeight w ∧
  ∀ (x : X) (y : Y), F.dom x y = true →
    if F.val x y then
      ∀ ω : Ω, (PiFam ω).run x y = true
    else
      (1 / 2 : ℝ) ≤ ∑ ω ∈ Finset.univ.filter (fun ω => (PiFam ω).run x y = false), w ω

/-- Two-sided bounded-error `BPP^cc` correctness (success probability `≥ 3 / 4`). -/
def ComputesBPP {X Y Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (PiFam : Ω → Protocol X Y Bool) (F : CommProb X Y) : Prop :=
  IsProbWeight w ∧
  ∀ (x : X) (y : Y), F.dom x y = true →
    (3 / 4 : ℝ) ≤ ∑ ω ∈ Finset.univ.filter (fun ω => (PiFam ω).run x y = F.val x y), w ω

/-- Merlin–Arthur `MA^cc` correctness: Merlin sends a `k`-bit witness `m`, then Alice and Bob run
a public-coin protocol with `≥ 3 / 4` completeness and soundness. -/
def ComputesMA {X Y Ω : Type} [Fintype Ω] {k : ℕ}
    (w : Ω → ℝ) (PiFam : Fin (2 ^ k) → Ω → Protocol X Y Bool) (F : CommProb X Y) : Prop :=
  IsProbWeight w ∧
  ∀ (x : X) (y : Y), F.dom x y = true →
    if F.val x y then
      ∃ m : Fin (2 ^ k),
        (3 / 4 : ℝ) ≤ ∑ ω ∈ Finset.univ.filter (fun ω => (PiFam m ω).run x y = true), w ω
    else
      ∀ m : Fin (2 ^ k),
        (3 / 4 : ℝ) ≤ ∑ ω ∈ Finset.univ.filter (fun ω => (PiFam m ω).run x y = false), w ω

/-- Arthur–Merlin `AM^cc` correctness: Arthur draws public coins `ω`, Merlin responds with a
`k`-bit message `m`, and Alice and Bob verify deterministically with `≥ 3 / 4` probability. -/
def ComputesAM {X Y Ω : Type} [Fintype Ω] {k : ℕ}
    (w : Ω → ℝ) (PiFam : Ω → Fin (2 ^ k) → Protocol X Y Bool) (F : CommProb X Y) : Prop :=
  IsProbWeight w ∧
  ∀ (x : X) (y : Y), F.dom x y = true →
    if F.val x y then
      (3 / 4 : ℝ) ≤ ∑ ω ∈ Finset.univ.filter
        (fun ω => ∃ m : Fin (2 ^ k), (PiFam ω m).run x y = true), w ω
    else
      (3 / 4 : ℝ) ≤ ∑ ω ∈ Finset.univ.filter
        (fun ω => ∀ m : Fin (2 ^ k), (PiFam ω m).run x y = false), w ω

/-- Small bounded-error probability `SBP^cc` correctness at threshold `θ > 0`: acceptance
probability is at least `θ` on `1`-inputs and at most `θ / 2` on `0`-inputs. -/
def ComputesSBP {X Y Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (PiFam : Ω → Protocol X Y Bool) (F : CommProb X Y) (θ : ℝ) : Prop :=
  IsProbWeight w ∧ 0 < θ ∧
  ∀ (x : X) (y : Y), F.dom x y = true →
    if F.val x y then
      θ ≤ ∑ ω ∈ Finset.univ.filter (fun ω => (PiFam ω).run x y = true), w ω
    else
      (∑ ω ∈ Finset.univ.filter (fun ω => (PiFam ω).run x y = true), w ω) ≤ θ / 2

/-- Postselected `PostBPP^cc` correctness over uniform public randomness `Fin (2 ^ r)`:
conditioned on not aborting, the correct output occurs with probability strictly above `2 / 3`. -/
def ComputesPostBPP {X Y : Type} {r : ℕ}
    (PiFam : Fin (2 ^ r) → Protocol X Y TernaryOut) (F : CommProb X Y) : Prop :=
  ∀ (x : X) (y : Y), F.dom x y = true →
    2 * (Finset.univ.filter
      (fun ω : Fin (2 ^ r) => (PiFam ω).run x y = TernaryOut.ofBool (!(F.val x y)))).card <
    (Finset.univ.filter
      (fun ω : Fin (2 ^ r) => (PiFam ω).run x y = TernaryOut.ofBool (F.val x y))).card

/-- Labeled family of `2^k` combinatorial rectangles for `UPostBPP_□^cc` normal form. -/
structure LabeledRectFamily (X Y : Type) (k : ℕ) : Type where
  /-- The `2^k` rectangles. -/
  rects : Fin (2 ^ k) → CommRect X Y
  /-- The Boolean output label of each rectangle. -/
  labels : Fin (2 ^ k) → Bool

/-- `UPostBPP_□^cc` correctness in weighted labeled-rectangle normal form. -/
def ComputesUPostBPPRect {X Y : Type} [DecidableEq X] [DecidableEq Y] {k : ℕ}
    (w : Fin (2 ^ k) → ℝ) (PiFam : LabeledRectFamily X Y k) (F : CommProb X Y) : Prop :=
  IsProbWeight w ∧
  ∀ (x : X) (y : Y), F.dom x y = true →
    2 * (∑ i ∈ Finset.univ.filter
      (fun i : Fin (2 ^ k) =>
        (PiFam.rects i).mem x y = true ∧ PiFam.labels i = !(F.val x y)), w i) <
    (∑ i ∈ Finset.univ.filter
      (fun i : Fin (2 ^ k) =>
        (PiFam.rects i).mem x y = true ∧ PiFam.labels i = F.val x y), w i)

/-- Majority probabilistic `PP^cc` correctness over uniform public randomness `Fin (2 ^ r)`. -/
def ComputesPP {X Y : Type} {r : ℕ}
    (PiFam : Fin (2 ^ r) → Protocol X Y Bool) (F : CommProb X Y) : Prop :=
  ∀ (x : X) (y : Y), F.dom x y = true →
    2 ^ r < 2 * (Finset.univ.filter (fun ω : Fin (2 ^ r) => (PiFam ω).run x y = F.val x y)).card

/-- Unbounded-error rectangle-weighted `UPP_□^cc` correctness over arbitrary coin weights. -/
def ComputesUPPRect {X Y : Type} {r : ℕ}
    (w : Fin (2 ^ r) → ℝ) (PiFam : Fin (2 ^ r) → Protocol X Y Bool) (F : CommProb X Y) : Prop :=
  IsProbWeight w ∧
  ∀ (x : X) (y : Y), F.dom x y = true →
    (1 / 2 : ℝ) < ∑ ω ∈ Finset.univ.filter (fun ω => (PiFam ω).run x y = F.val x y), w ω

/-- Symmetric alternation `S_2^cc` protocol carrier: `2^k × 2^k` matrix of deterministic
protocols. -/
structure S2PProtocol (X Y : Type) (k : ℕ) : Type where
  /-- Deterministic verifier protocol indexed by the two competing provers' witnesses. -/
  table : Fin (2 ^ k) → Fin (2 ^ k) → Protocol X Y Bool

/-- Maximum deterministic protocol depth across all `(w₀, w₁)` entries of an `S2PProtocol`. -/
noncomputable def S2PProtocol.commCost {X Y : Type} {k : ℕ} (PiFam : S2PProtocol X Y k) : ℕ :=
  (Finset.univ : Finset (Fin (2 ^ k) × Fin (2 ^ k))).sup fun p => (PiFam.table p.1 p.2).depth

/-- Symmetric alternation `S_2^cc` correctness. -/
def ComputesS2P {X Y : Type} {k : ℕ} (PiFam : S2PProtocol X Y k) (F : CommProb X Y) : Prop :=
  ∀ (x : X) (y : Y), F.dom x y = true →
    if F.val x y then
      ∃ w₁ : Fin (2 ^ k), ∀ w₀ : Fin (2 ^ k), (PiFam.table w₀ w₁).run x y = true
    else
      ∃ w₀ : Fin (2 ^ k), ∀ w₁ : Fin (2 ^ k), (PiFam.table w₀ w₁).run x y = false

/-- Total functional nondeterministic search (`TFNP^cc`) protocol carrier: `2^k` combinatorial
rectangles covering `X × Y`, each labeled by a candidate solution in `O`. -/
structure TFNPProtocol (X Y O : Type) (k : ℕ) : Type where
  /-- Covering rectangles indexed by `k`-bit witnesses. -/
  rects : Fin (2 ^ k) → CommRect X Y
  /-- Solution output certified by each witness rectangle. -/
  outputs : Fin (2 ^ k) → O

/-- `TFNP^cc` correctness for a two-party search relation `R : X → Y → O → Prop`: every rectangle
is monochromatic for its certified solution, and the rectangles cover all input pairs. -/
def ComputesTFNP {X Y O : Type} [DecidableEq X] [DecidableEq Y] {k : ℕ}
    (PiFam : TFNPProtocol X Y O k) (R : X → Y → O → Prop) : Prop :=
  (∀ (w : Fin (2 ^ k)) (x : X) (y : Y),
    (PiFam.rects w).mem x y = true → R x y (PiFam.outputs w)) ∧
  (∀ (x : X) (y : Y), ∃ w : Fin (2 ^ k), (PiFam.rects w).mem x y = true)

/-- Any `TFNP^cc` protocol certifies totality of its search relation `R`. -/
theorem ComputesTFNP.isTotal {X Y O : Type} [DecidableEq X] [DecidableEq Y] {k : ℕ}
    {PiFam : TFNPProtocol X Y O k} {R : X → Y → O → Prop}
    (h : ComputesTFNP PiFam R) (x : X) (y : Y) : ∃ o : O, R x y o := by
  rcases h.2 x y with ⟨w, hw⟩
  exact ⟨PiFam.outputs w, h.1 w x y hw⟩

/-! ## Library interoperability bridges -/

/-- `ComputesDet` is equivalent to `Protocol.Solves` for `F.toRel` on `Set.univ × Set.univ`. -/
theorem computesDet_iff_protocol_solves {X Y : Type} (P : Protocol X Y Bool) (F : CommProb X Y) :
    ComputesDet P F ↔ P.Solves F.toRel Set.univ Set.univ := by
  constructor
  · intro h x _ y _ hdom
    exact (h x y hdom).symm
  · intro h x y hdom
    exact (h x trivial y trivial hdom).symm

/-- Exact equivalence between `ComputesNP` over finite inputs and `Nondeterministic.HasCover`. -/
theorem computesNP_iff_hasCover {X Y : Type} [Finite X] [DecidableEq X]
    [Finite Y] [DecidableEq Y] {k : ℕ} (F : CommProb X Y) :
    (∃ PiFam : RectFamily X Y k, ComputesNP PiFam F) ↔
      Nondeterministic.HasCover true F.toRel Set.univ Set.univ k := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  let e := BitString.equivFin k
  constructor
  · rintro ⟨PiFam, hNP⟩
    refine ⟨fun w => ((PiFam.rects (e w)).leftSet, (PiFam.rects (e w)).rightSet), ?_, ?_⟩
    · intro w x _ hx y _ hy hdom
      have hmem : (PiFam.rects (e w)).mem x y = true := by
        simp [CommRect.mem, SetLike.mem_coe.mp hx, SetLike.mem_coe.mp hy]
      have hc : 1 ≤ PiFam.hitCount x y :=
        Finset.one_le_card.mpr ⟨e w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩
      have hval := hNP x y hdom
      simp only [hc, decide_true] at hval
      exact hval.symm
    · intro x _ y _ hnot
      simp only [Bool.not_true, CommProb.toRel, not_forall] at hnot
      rcases hnot with ⟨hdom, hne⟩
      have hval : F.val x y = true := by cases h : F.val x y <;> simp_all
      have hhit := hNP x y hdom
      rw [hval, decide_eq_true_eq, RectFamily.hitCount, Finset.one_le_card] at hhit
      rcases hhit with ⟨w, hw⟩
      have hmem := (Finset.mem_filter.mp hw).2
      simp only [CommRect.mem, Bool.and_eq_true, decide_eq_true_eq] at hmem
      exact ⟨e.symm w, by simpa using hmem.1, by simpa using hmem.2⟩
  · rintro ⟨C, hmem, hcov⟩
    refine ⟨⟨fun w => ⟨Finset.univ.filter (fun x => x ∈ (C (e.symm w)).1),
      Finset.univ.filter (fun y => y ∈ (C (e.symm w)).2)⟩⟩, fun x y hdom => ?_⟩
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, RectFamily.hitCount, Finset.one_le_card]
    constructor
    · rintro ⟨w, hw⟩
      have hm := (Finset.mem_filter.mp hw).2
      simp only [CommRect.mem, Bool.and_eq_true, decide_eq_true_eq, Finset.mem_filter,
        Finset.mem_univ, true_and] at hm
      exact hmem (e.symm w) x trivial hm.1 y trivial hm.2 hdom
    · intro hval
      have hnot : ¬F.toRel x y (!true) := by
        simp [CommProb.toRel, hdom, hval]
      rcases hcov x trivial y trivial hnot with ⟨w, hx, hy⟩
      refine ⟨e w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simp [CommRect.mem, hx, hy]

/-- Exact equivalence between `ComputesUP` over finite inputs and
`Nondeterministic.IsPartitionCover` indexed by `Fin (2 ^ k)`. -/
theorem computesUP_iff_isPartitionCover {X Y : Type} [Finite X] [DecidableEq X]
    [Finite Y] [DecidableEq Y] {k : ℕ} (F : CommProb X Y) :
    (∃ PiFam : RectFamily X Y k, ComputesUP PiFam F) ↔
      ∃ C : Fin (2 ^ k) → Set X × Set Y,
        Nondeterministic.IsPartitionCover true F.toRel Set.univ Set.univ C := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  constructor
  · rintro ⟨PiFam, hUP⟩
    refine ⟨fun w => ((PiFam.rects w).leftSet, (PiFam.rects w).rightSet), ?_, ?_⟩
    · intro w x _ hx y _ hy hdom
      have hmem : (PiFam.rects w).mem x y = true := by
        simp [CommRect.mem, SetLike.mem_coe.mp hx, SetLike.mem_coe.mp hy]
      have hpos : 1 ≤ PiFam.hitCount x y :=
        Finset.one_le_card.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩
      have h := hUP x y hdom
      cases hF : F.val x y
      · simp only [hF, Bool.false_eq_true, ↓reduceIte] at h
        omega
      · rfl
    · intro x _ y _ hnot
      simp only [Bool.not_true, CommProb.toRel, not_forall] at hnot
      rcases hnot with ⟨hdom, hne⟩
      have hval : F.val x y = true := by cases h : F.val x y <;> simp_all
      have h := hUP x y hdom
      simp only [hval, ↓reduceIte] at h
      rcases Finset.card_eq_one.mp h with ⟨w, hw⟩
      refine ⟨w, ?_, ?_⟩
      · have hmem : w ∈ Finset.univ.filter fun u => (PiFam.rects u).mem x y = true := by
          rw [hw]; exact Finset.mem_singleton_self w
        have hm := (Finset.mem_filter.mp hmem).2
        simp only [CommRect.mem, Bool.and_eq_true, decide_eq_true_eq] at hm
        exact ⟨hm.1, hm.2⟩
      · intro w' ⟨hx, hy⟩
        have hm : (PiFam.rects w').mem x y = true := by
          simp [CommRect.mem, SetLike.mem_coe.mp hx, SetLike.mem_coe.mp hy]
        have hmem : w' ∈ Finset.univ.filter fun u => (PiFam.rects u).mem x y = true :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
        rw [hw] at hmem
        exact Finset.mem_singleton.mp hmem
  · rintro ⟨C, hmem, hcov⟩
    refine ⟨⟨fun w => ⟨Finset.univ.filter (fun x => x ∈ (C w).1),
      Finset.univ.filter (fun y => y ∈ (C w).2)⟩⟩, fun x y hdom => ?_⟩
    cases hF : F.val x y
    · simp only [Bool.false_eq_true, ↓reduceIte, RectFamily.hitCount, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff, Finset.mem_univ, forall_true_left]
      intro w hm
      simp only [CommRect.mem, Bool.and_eq_true, decide_eq_true_eq, Finset.mem_filter,
        Finset.mem_univ, true_and] at hm
      have ht := hmem w x trivial hm.1 y trivial hm.2 hdom
      rw [hF] at ht
      cases ht
    · simp only [↓reduceIte, RectFamily.hitCount]
      have hnot : ¬F.toRel x y (!true) := by simp [CommProb.toRel, hdom, hF]
      rcases hcov x trivial y trivial hnot with ⟨w, ⟨hx, hy⟩, huniq⟩
      have hsing : (Finset.univ.filter fun u : Fin (2 ^ k) =>
          (⟨Finset.univ.filter (fun x => x ∈ (C u).1),
            Finset.univ.filter (fun y => y ∈ (C u).2)⟩ : CommRect X Y).mem x y = true) = {w} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, CommRect.mem, Bool.and_eq_true,
          decide_eq_true_eq, Finset.mem_singleton]
        exact ⟨fun hu => huniq u hu, fun hu => hu ▸ ⟨hx, hy⟩⟩
      rw [hsing, Finset.card_singleton]

/-- Every `ComputesBPP` protocol family of depth `≤ c` induces a `Cslib.Communication.PublicCoin`
protocol of depth `≤ c` solving `F.toRel` with error `1 / 4`. -/
theorem computesBPP_to_publicCoin_solves {X Y Ω : Type} [Fintype Ω] {c : ℕ}
    {w : Ω → ℝ} {PiFam : Ω → Protocol X Y Bool} {F : CommProb X Y}
    (hBPP : ComputesBPP w PiFam F) (hc : ∀ ω : Ω, (PiFam ω).depth ≤ c) :
    ∃ μ : PublicCoin X Y Bool,
      μ.depth ≤ c ∧ μ.Solves (1 / 4 : ℝ) F.toRel Set.univ Set.univ := by
  classical
  let ν : PMF Ω := PMF.ofFintype (fun ω => ENNReal.ofReal (w ω)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => hBPP.1.1 ω), hBPP.1.2, ENNReal.ofReal_one])
  let μ : PublicCoin X Y Bool := ν.map PiFam
  refine ⟨μ, ?_, fun x _ y _ => ?_⟩
  · refine PublicCoin.depth_le_iff.mpr fun p hp => ?_
    rw [PMF.mem_support_map_iff] at hp
    rcases hp with ⟨ω, _, rfl⟩
    exact_mod_cast hc ω
  · by_cases hdom : F.dom x y = true
    · have herr_eq : μ.errorProb F.toRel x y =
          ∑ ω ∈ Finset.univ.filter (fun ω : Ω => (PiFam ω).run x y ≠ F.val x y), w ω := by
        rw [PublicCoin.errorProb, Probability.PMF.errorProb]
        dsimp only [μ]
        rw [PMF.toOuterMeasure_map_apply]
        have hpre : PiFam ⁻¹' {p : Protocol X Y Bool | ¬F.toRel x y (p.run x y)} =
            {ω : Ω | (PiFam ω).run x y ≠ F.val x y} := by
          ext ω
          simp [CommProb.toRel, hdom, eq_comm]
        rw [hpre, Probability.PMF.toOuterMeasure_apply_toReal]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ω _ => ?_
        simp only [Set.mem_ofPred_eq, ν, PMF.ofFintype_apply,
          ENNReal.toReal_ofReal (hBPP.1.1 ω)]
      rw [herr_eq]
      let Good := Finset.univ.filter fun ω : Ω => (PiFam ω).run x y = F.val x y
      let Bad := Finset.univ.filter fun ω : Ω => (PiFam ω).run x y ≠ F.val x y
      have hd : Disjoint Good Bad := by
        rw [Finset.disjoint_filter]
        intro ω _ h1 h2
        exact h2 h1
      have hu : Good ∪ Bad = Finset.univ := by
        ext ω
        simp only [Good, Bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact eq_or_ne _ _
      have htot : (∑ ω ∈ Good, w ω) + (∑ ω ∈ Bad, w ω) = 1 := by
        rw [← Finset.sum_union hd, hu, hBPP.1.2]
      have hgood := hBPP.2 x y hdom
      change (3 / 4 : ℝ) ≤ ∑ ω ∈ Good, w ω at hgood
      change ∑ ω ∈ Bad, w ω ≤ (1 / 4 : ℝ)
      linarith
    · have hemp : {p : Protocol X Y Bool | ¬F.toRel x y (p.run x y)} = ∅ := by
        ext p
        simp [CommProb.toRel, hdom]
      rw [PublicCoin.errorProb, Probability.PMF.errorProb, hemp, MeasureTheory.measure_empty,
        ENNReal.toReal_zero]
      norm_num

end Cslib.Communication.Classes
