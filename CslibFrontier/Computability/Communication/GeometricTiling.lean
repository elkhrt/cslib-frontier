/-
Copyright (c) 2026 Cslib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib contributors
-/

module

public import CslibFrontier.Computability.Communication.Partition
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Communication.Rectangle
public import CslibFrontier.Computability.DecisionTree.Comparison
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparison communication protocols and geometric rectangle tilings

In two-party deterministic comparison communication over finite linear orders `α` and `β`,
Alice holds `x : α` and Bob holds `y : β`, and at each step one player sends the result of a
threshold test `a ≤ x` or `b ≤ y` (`ComparisonProtocol α β γ`). Every comparison protocol embeds
into a general deterministic communication protocol (`ComparisonProtocol.toProtocol`), so
classical communication complexity is bounded above by comparison communication complexity
(`ecomplexityFun_le_complexity`).

Because each threshold query splits one player's domain into two order-connected intervals, the
inputs reaching each leaf form a *geometric rectangle* — a Cartesian product `A ×ˢ B` of two
order-connected subsets (`IsGeomRect`). The minimum size of an `f`-monochromatic partition of
`α × β` into geometric rectangles is the *geometric tiling number* `geomTilingNumber f`.

## Main definitions

* `ComparisonProtocol`: two-party deterministic comparison communication protocols over linear
  orders.
* `ComparisonProtocol.complexity`, `ComparisonProtocol.complexityRel`: comparison communication
  complexity for functions and relations.
* `IsGeomRect`, `IsGeomTiling`, `geomTilingNumber`: geometric rectangles, monochromatic geometric
  tilings, and the geometric tiling number.
* `IsGeomTilingRel`, `geomTilingNumberRel`: relation generalizations of geometric tilings.
* `IsGeomTilingOn`, `regionGeomTilingNumber`: geometric tilings restricted to a subset or level
  set.

## Main results

* `ecomplexityFun_le_complexity`: classical deterministic communication complexity is at most
  comparison communication complexity.
* `tilingNumber_le_geomTilingNumber`: the combinatorial rectangle tiling number is at most the
  geometric tiling number.
* `clog_geomTilingNumber_le_complexity`: `⌈log₂ χ^geom(f)⌉ ≤ C^comp(f)`.
* `clog_geomTilingNumberRel_le_complexityRel`: `⌈log₂ χ^geom(R)⌉ ≤ C^comp(R)` for total relations.
* `complexity_le_two_mul_clog_geomTilingNumber`: grid refinement yields
  `C^comp(f) ≤ 2 ⌈log₂ χ^geom(f)⌉`.
* `complexity_theta_log_geomTilingNumber`: two-sided real-logarithm characterization
  `log₂ χ^geom(f) ≤ C^comp(f) ≤ 4 log₂ χ^geom(f)`.
* `geomTilingNumber_eq_sum_regionGeomTilingNumber`: exact decomposition
  `χ^geom(f) = ∑ z, χ^geom_z(f)` over output regions.
* `geomTilingNumber_xor_eq`: exact product formula `χ^geom(u(x) ⊕ v(y)) = μ(u) · μ(v)`.
-/

@[expose] public section

namespace CslibFrontier.Computability.Communication.GeometricTiling

open Cslib.Communication
open CslibFrontier.Computability.DecisionTree.Comparison

/-! ### Comparison communication protocols -/

/-- A two-party deterministic comparison communication protocol between Alice (holding `x : α`)
and Bob (holding `y : β`) with outputs in `γ`. At each internal node, one player tests whether
their input is at least a fixed threshold and branches accordingly. -/
inductive ComparisonProtocol (α β γ : Type*) : Type _
  /-- Output `val`. -/
  | output (val : γ) : ComparisonProtocol α β γ
  /-- Alice tests `threshold ≤ x`, continuing with `lt` if false and `ge` if true. -/
  | alice (threshold : α) (lt ge : ComparisonProtocol α β γ) : ComparisonProtocol α β γ
  /-- Bob tests `threshold ≤ y`, continuing with `lt` if false and `ge` if true. -/
  | bob (threshold : β) (lt ge : ComparisonProtocol α β γ) : ComparisonProtocol α β γ

namespace ComparisonProtocol

/-- Execute a comparison protocol on inputs `(x, y)`. -/
def run {α β γ : Type*} [LinearOrder α] [LinearOrder β] :
    ComparisonProtocol α β γ → α → β → γ
  | .output v, _, _ => v
  | .alice a lt ge, x, y => if a ≤ x then ge.run x y else lt.run x y
  | .bob b lt ge, x, y => if b ≤ y then ge.run x y else lt.run x y

/-- Worst-case depth (communication cost) of a comparison protocol. -/
def depth {α β γ : Type*} : ComparisonProtocol α β γ → ℕ
  | .output _ => 0
  | .alice _ lt ge => 1 + max lt.depth ge.depth
  | .bob _ lt ge => 1 + max lt.depth ge.depth

/-- Number of structural leaves of a comparison protocol. -/
def leafCount {α β γ : Type*} : ComparisonProtocol α β γ → ℕ
  | .output _ => 1
  | .alice _ lt ge => lt.leafCount + ge.leafCount
  | .bob _ lt ge => lt.leafCount + ge.leafCount

/-- A comparison protocol computes a function `f` if it agrees with `f` on all input pairs. -/
def Computes {α β γ : Type*} [LinearOrder α] [LinearOrder β]
    (p : ComparisonProtocol α β γ) (f : α → β → γ) : Prop :=
  ∀ x y, p.run x y = f x y

/-- A comparison protocol computes a relation `R` if `R x y (p.run x y)` holds for all `(x, y)`. -/
def ComputesRel {α β γ : Type*} [LinearOrder α] [LinearOrder β]
    (p : ComparisonProtocol α β γ) (R : α → β → γ → Prop) : Prop :=
  ∀ x y, R x y (p.run x y)

/-- Comparison communication complexity of a function `f`. -/
noncomputable def complexity {α β γ : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β → γ) : ℕ :=
  sInf {d : ℕ | ∃ p : ComparisonProtocol α β γ, p.Computes f ∧ p.depth ≤ d}

/-- Comparison communication complexity of a relation `R`. -/
noncomputable def complexityRel {α β γ : Type*} [LinearOrder α] [LinearOrder β]
    (R : α → β → γ → Prop) : ℕ :=
  sInf {d : ℕ | ∃ p : ComparisonProtocol α β γ, p.ComputesRel R ∧ p.depth ≤ d}

/-- Embed a comparison protocol into a general deterministic two-party communication protocol. -/
def toProtocol {α β γ : Type*} [LinearOrder α] [LinearOrder β] :
    ComparisonProtocol α β γ → Protocol α β γ
  | .output v => .output v
  | .alice a lt ge => .alice (fun x => decide (a ≤ x)) lt.toProtocol ge.toProtocol
  | .bob b lt ge => .bob (fun y => decide (b ≤ y)) lt.toProtocol ge.toProtocol

@[simp] theorem run_output {α β γ : Type*} [LinearOrder α] [LinearOrder β] (v : γ) (x : α)
    (y : β) : (ComparisonProtocol.output v : ComparisonProtocol α β γ).run x y = v :=
  rfl

@[simp] theorem run_alice {α β γ : Type*} [LinearOrder α] [LinearOrder β] (a : α)
    (lt ge : ComparisonProtocol α β γ) (x : α) (y : β) :
    (ComparisonProtocol.alice a lt ge).run x y = if a ≤ x then ge.run x y else lt.run x y :=
  rfl

@[simp] theorem run_bob {α β γ : Type*} [LinearOrder α] [LinearOrder β] (b : β)
    (lt ge : ComparisonProtocol α β γ) (x : α) (y : β) :
    (ComparisonProtocol.bob b lt ge).run x y = if b ≤ y then ge.run x y else lt.run x y :=
  rfl

@[simp] theorem depth_output {α β γ : Type*} (v : γ) :
    (ComparisonProtocol.output v : ComparisonProtocol α β γ).depth = 0 :=
  rfl

@[simp] theorem depth_alice {α β γ : Type*} (a : α) (lt ge : ComparisonProtocol α β γ) :
    (ComparisonProtocol.alice a lt ge).depth = 1 + max lt.depth ge.depth :=
  rfl

@[simp] theorem depth_bob {α β γ : Type*} (b : β) (lt ge : ComparisonProtocol α β γ) :
    (ComparisonProtocol.bob b lt ge).depth = 1 + max lt.depth ge.depth :=
  rfl

@[simp] theorem leafCount_output {α β γ : Type*} (v : γ) :
    (ComparisonProtocol.output v : ComparisonProtocol α β γ).leafCount = 1 :=
  rfl

@[simp] theorem leafCount_alice {α β γ : Type*} (a : α) (lt ge : ComparisonProtocol α β γ) :
    (ComparisonProtocol.alice a lt ge).leafCount = lt.leafCount + ge.leafCount :=
  rfl

@[simp] theorem leafCount_bob {α β γ : Type*} (b : β) (lt ge : ComparisonProtocol α β γ) :
    (ComparisonProtocol.bob b lt ge).leafCount = lt.leafCount + ge.leafCount :=
  rfl

/-- Embedding into a general communication protocol preserves execution outputs. -/
theorem run_toProtocol {α β γ : Type*} [LinearOrder α] [LinearOrder β]
    (p : ComparisonProtocol α β γ) (x : α) (y : β) :
    p.toProtocol.run x y = p.run x y := by
  induction p with
  | output _ => rfl
  | alice a lt ge ihlt ihge =>
    simp only [toProtocol, Protocol.run_alice, run_alice, ihlt, ihge]
    by_cases h : a ≤ x <;> simp [h]
  | bob b lt ge ihlt ihge =>
    simp only [toProtocol, Protocol.run_bob, run_bob, ihlt, ihge]
    by_cases h : b ≤ y <;> simp [h]

/-- Embedding into a general communication protocol preserves depth. -/
theorem depth_toProtocol {α β γ : Type*} [LinearOrder α] [LinearOrder β]
    (p : ComparisonProtocol α β γ) : p.toProtocol.depth = p.depth := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ihlt ihge =>
    simp only [toProtocol, Protocol.depth_alice, depth_alice, ihlt, ihge]
    omega
  | bob _ _ _ ihlt ihge =>
    simp only [toProtocol, Protocol.depth_bob, depth_bob, ihlt, ihge]
    omega

/-- Embedding into a general communication protocol preserves leaf count. -/
theorem leafCount_toProtocol {α β γ : Type*} [LinearOrder α] [LinearOrder β]
    (p : ComparisonProtocol α β γ) : p.toProtocol.leafCount = p.leafCount := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ihlt ihge => simp [toProtocol, ihlt, ihge]
  | bob _ _ _ ihlt ihge => simp [toProtocol, ihlt, ihge]

/-- Every comparison protocol has at least one leaf. -/
theorem leafCount_pos {α β γ : Type*} (p : ComparisonProtocol α β γ) : 0 < p.leafCount := by
  induction p with
  | output _ => exact Nat.zero_lt_one
  | alice _ _ _ ihlt _ => exact Nat.add_pos_left ihlt _
  | bob _ _ _ ihlt _ => exact Nat.add_pos_left ihlt _

/-- A comparison protocol of depth `d` has at most `2 ^ d` leaves. -/
theorem leafCount_le_two_pow_depth {α β γ : Type*} (p : ComparisonProtocol α β γ) :
    p.leafCount ≤ 2 ^ p.depth := by
  induction p with
  | output _ => simp
  | alice _ lt ge ihlt ihge | bob _ lt ge ihlt ihge =>
    simp only [leafCount_alice, leafCount_bob, depth_alice, depth_bob]
    have h1 : lt.leafCount ≤ 2 ^ max lt.depth ge.depth :=
      ihlt.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have h2 : ge.leafCount ≤ 2 ^ max lt.depth ge.depth :=
      ihge.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    rw [Nat.pow_add, Nat.pow_one]
    omega

/-- The list of finite input sets reaching each leaf of a comparison protocol. -/
def leafRects {α β γ : Type*} [LinearOrder α] [LinearOrder β] [Fintype α] [Fintype β] :
    ComparisonProtocol α β γ → List (Finset (α × β))
  | .output _ => [Finset.univ]
  | .alice a lt ge =>
    let left := lt.leafRects.map (· ∩ Finset.univ.filter (fun p => ¬ a ≤ p.1))
    let right := ge.leafRects.map (· ∩ Finset.univ.filter (fun p => a ≤ p.1))
    left ++ right
  | .bob b lt ge =>
    let left := lt.leafRects.map (· ∩ Finset.univ.filter (fun p => ¬ b ≤ p.2))
    let right := ge.leafRects.map (· ∩ Finset.univ.filter (fun p => b ≤ p.2))
    left ++ right

/-- The list of leaf rectangles has length equal to the leaf count. -/
theorem leafRects_length {α β γ : Type*} [LinearOrder α] [LinearOrder β] [Fintype α] [Fintype β]
    (p : ComparisonProtocol α β γ) : p.leafRects.length = p.leafCount := by
  induction p with
  | output _ => simp [leafRects]
  | alice _ _ _ ihlt ihge => simp [leafRects, ihlt, ihge]
  | bob _ _ _ ihlt ihge => simp [leafRects, ihlt, ihge]

end ComparisonProtocol

/-! ### Geometric rectangles and geometric tilings -/

section GeomTilings

variable {α β γ : Type*} [LinearOrder α] [LinearOrder β]

/-- A geometric rectangle in `α × β`: a Cartesian product `A ×ˢ B` of two order-connected
finite subsets. -/
def IsGeomRect (R : Finset (α × β)) : Prop :=
  ∃ A : Finset α, ∃ B : Finset β,
    (A : Set α).OrdConnected ∧ (B : Set β).OrdConnected ∧ R = A ×ˢ B

/-- A subset `R ⊆ α × β` is `f`-monochromatic if `f` is constant on `R`. -/
def IsMono (f : α → β → γ) (R : Finset (α × β)) : Prop :=
  ∃ z : γ, ∀ p ∈ R, f p.1 p.2 = z

/-- `T` is an `f`-monochromatic geometric tiling of `α × β`. -/
def IsGeomTiling [Fintype α] [Fintype β] (f : α → β → γ) (T : Finset (Finset (α × β))) : Prop :=
  (∀ R ∈ T, IsGeomRect R ∧ IsMono f R) ∧
    (T : Set (Finset (α × β))).PairwiseDisjoint id ∧
    T.biUnion id = Finset.univ

/-- The geometric tiling number `χ^geom(f)`: minimum size of an `f`-monochromatic geometric
tiling of `α × β`. -/
noncomputable def geomTilingNumber [Fintype α] [Fintype β] (f : α → β → γ) : ℕ :=
  sInf {k : ℕ | ∃ T, IsGeomTiling f T ∧ T.card = k}

/-- `S` is `R`-monochromatic for a relation `R : α → β → γ → Prop`. -/
def IsMonoRel (R : α → β → γ → Prop) (S : Finset (α × β)) : Prop :=
  ∃ z : γ, ∀ p ∈ S, R p.1 p.2 z

/-- `T` is an `R`-monochromatic geometric tiling of `α × β`. -/
def IsGeomTilingRel [Fintype α] [Fintype β] (R : α → β → γ → Prop)
    (T : Finset (Finset (α × β))) : Prop :=
  (∀ S ∈ T, IsGeomRect S ∧ IsMonoRel R S) ∧
    (T : Set (Finset (α × β))).PairwiseDisjoint id ∧
    T.biUnion id = Finset.univ

/-- Geometric tiling number `χ^geom(R)` for a relation `R`. -/
noncomputable def geomTilingNumberRel [Fintype α] [Fintype β] (R : α → β → γ → Prop) : ℕ :=
  sInf {k : ℕ | ∃ T, IsGeomTilingRel R T ∧ T.card = k}

/-- `T` is a geometric tiling of a finite subset `S ⊆ α × β`. -/
def IsGeomTilingOn (S : Finset (α × β)) (T : Finset (Finset (α × β))) : Prop :=
  (∀ R ∈ T, IsGeomRect R) ∧
    (T : Set (Finset (α × β))).PairwiseDisjoint id ∧
    T.biUnion id = S

/-- Minimum number of geometric rectangles needed to tile the `z`-region `f⁻¹(z)`. -/
noncomputable def regionGeomTilingNumber [Fintype α] [Fintype β] (f : α → β → γ) (z : γ) : ℕ :=
  open Classical in
  sInf {k : ℕ | ∃ T, IsGeomTilingOn (Finset.univ.filter (fun p : α × β => f p.1 p.2 = z)) T ∧
    T.card = k}

/-- Every finite subset `S ⊆ α × β` admits a geometric tiling by singletons. -/
theorem exists_geomTilingOn (S : Finset (α × β)) : ∃ T, IsGeomTilingOn S T := by
  refine ⟨S.image (fun p => {p}), ?_, ?_, ?_⟩
  · intro R hR
    simp only [Finset.mem_image] at hR
    obtain ⟨p, _, rfl⟩ := hR
    refine ⟨{p.1}, {p.2}, ?_, ?_, by ext ⟨a, b⟩; simp⟩ <;>
      simp [Set.ordConnected_singleton]
  · intro A hA B hB hAB
    simp only [Finset.mem_coe, Finset.mem_image] at hA hB
    obtain ⟨p, _, rfl⟩ := hA
    obtain ⟨q, _, rfl⟩ := hB
    change Disjoint {p} {q}
    rw [Finset.disjoint_singleton]
    intro h
    subst h
    exact hAB rfl
  · ext p
    simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, hp⟩
      rw [Finset.mem_singleton] at hp
      rwa [hp]
    · intro hp
      exact ⟨{p}, ⟨p, hp, rfl⟩, Finset.mem_singleton_self p⟩

/-- Every function on finite linear orders admits a monochromatic geometric tiling by singletons.
-/
theorem exists_geomTiling [Fintype α] [Fintype β] (f : α → β → γ) :
    ∃ T, IsGeomTiling f T := by
  refine ⟨Finset.univ.image (fun p : α × β => ({p} : Finset _)), ?_, ?_, ?_⟩
  · intro R hR
    rcases Finset.mem_image.mp hR with ⟨p, _, rfl⟩
    refine ⟨⟨{p.1}, {p.2}, ?_, ?_, ?_⟩, ⟨f p.1 p.2, fun q hq => by
      rw [Finset.mem_singleton.mp hq]⟩⟩
    · simpa using Set.ordConnected_singleton
    · simpa using Set.ordConnected_singleton
    · ext q
      simp [Prod.ext_iff]
  · intro R₁ hR₁ R₂ hR₂ hne
    rcases Finset.mem_image.mp hR₁ with ⟨p₁, _, rfl⟩
    rcases Finset.mem_image.mp hR₂ with ⟨p₂, _, rfl⟩
    exact Finset.disjoint_singleton.mpr (fun h => hne (by rw [h]))
  · ext p
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      id_eq, iff_true]
    exact ⟨{p}, ⟨p, rfl⟩, Finset.mem_singleton_self p⟩

/-- On nonempty finite linear orders, the geometric tiling number is positive. -/
theorem geomTilingNumber_pos [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] (f : α → β → γ) :
    0 < geomTilingNumber f := by
  refine Nat.lt_of_lt_of_le Nat.zero_lt_one (le_csInf ?_ ?_)
  · obtain ⟨T, hT⟩ := exists_geomTiling f
    exact ⟨T.card, T, hT, rfl⟩
  · rintro k ⟨T, hT, rfl⟩
    obtain ⟨x₀⟩ := ‹Nonempty α›
    obtain ⟨y₀⟩ := ‹Nonempty β›
    have hmem : (x₀, y₀) ∈ T.biUnion id := by
      rw [hT.2.2]
      exact Finset.mem_univ _
    obtain ⟨R, hR, _⟩ := Finset.mem_biUnion.mp hmem
    exact Finset.card_pos.mpr ⟨R, hR⟩

/-- Every monochromatic geometric tiling induces a combinatorial rectangle partition of the same
size, so `tilingNumber f ≤ geomTilingNumber f`. -/
theorem tilingNumber_le_geomTilingNumber [Fintype α] [Fintype β] (f : α → β → γ) :
    tilingNumber f ≤ (geomTilingNumber f : ℕ∞) := by
  classical
  obtain ⟨T₀, hT₀⟩ := exists_geomTiling f
  have hne : {k : ℕ | ∃ T, IsGeomTiling f T ∧ T.card = k}.Nonempty := ⟨T₀.card, T₀, hT₀, rfl⟩
  obtain ⟨T, hT, hTcard⟩ := Nat.sInf_mem hne
  change tilingNumber f ≤ ((sInf {k : ℕ | ∃ T, IsGeomTiling f T ∧ T.card = k} : ℕ) : ℕ∞)
  rw [← hTcard]
  let e : Fin T.card ≃ T := T.equivFin.symm
  have hrect : ∀ i : Fin T.card,
      ∃ (A : Finset α) (B : Finset β), (e i).1 = A ×ˢ B := fun i => by
    obtain ⟨A, B, _, _, hAB⟩ := (hT.1 (e i).1 (e i).2).1
    exact ⟨A, B, hAB⟩
  have hmono : ∀ i : Fin T.card, ∃ z : γ, ∀ p ∈ (e i).1, f p.1 p.2 = z :=
    fun i => (hT.1 (e i).1 (e i).2).2
  let A : Fin T.card → Finset α := fun i => (hrect i).choose
  let B : Fin T.card → Finset β := fun i => (hrect i).choose_spec.choose
  have hAB : ∀ i : Fin T.card, (e i).1 = A i ×ˢ B i :=
    fun i => (hrect i).choose_spec.choose_spec
  let z : Fin T.card → γ := fun i => (hmono i).choose
  have hz : ∀ i : Fin T.card, ∀ p ∈ (e i).1, f p.1 p.2 = z i :=
    fun i => (hmono i).choose_spec
  let part : RectanglePartition α β γ :=
    { size := T.card
      alice := fun i => (A i : Set α)
      bob := fun i => (B i : Set β)
      output := z
      partition := fun x y => by
        have huniv : (x, y) ∈ T.biUnion id := by rw [hT.2.2]; exact Finset.mem_univ _
        obtain ⟨R, hRT, hxyR⟩ := Finset.mem_biUnion.mp huniv
        let i₀ : Fin T.card := e.symm ⟨R, hRT⟩
        have hi₀ : (e i₀).1 = R := congrArg Subtype.val (e.apply_symm_apply ⟨R, hRT⟩)
        refine ⟨i₀, ?_, ?_⟩
        · have hmem : (x, y) ∈ A i₀ ×ˢ B i₀ := by rw [← hAB i₀, hi₀]; exact hxyR
          simpa [Finset.mem_product] using hmem
        · intro j hj
          have hmemj : (x, y) ∈ (e j).1 := by
            rw [hAB j]
            exact Finset.mem_product.mpr ⟨hj.1, hj.2⟩
          have hmemi : (x, y) ∈ (e i₀).1 := by rw [hi₀]; exact hxyR
          have heq : (e j).1 = (e i₀).1 := by
            by_contra hneR
            exact Finset.disjoint_left.mp (hT.2.1 (e j).2 (e i₀).2 hneR) hmemj hmemi
          exact e.injective (Subtype.ext heq) }
  have hrun : part.run = f := by
    funext x y
    rw [part.run_eq_output_part]
    obtain ⟨hx, hy⟩ := part.part_mem x y
    have hmem : (x, y) ∈ (e (part.part x y)).1 := by
      rw [hAB]
      exact Finset.mem_product.mpr ⟨hx, hy⟩
    exact (hz (part.part x y) (x, y) hmem).symm
  exact part.tilingNumber_le hrun

end GeomTilings

/-! ### Existence of comparison protocols and trivial upper bound -/

section Existence

variable {α β γ : Type*} [LinearOrder α] [LinearOrder β] [Fintype α] [Fintype β]

/-- Every function on nonempty finite linear orders is computed by a comparison protocol of depth
at most `⌈log₂ |α|⌉ + ⌈log₂ |β|⌉`. -/
theorem exists_comparisonProtocol_computes [Nonempty α] [Nonempty β] (f : α → β → γ) :
    ∃ p : ComparisonProtocol α β γ,
      p.Computes f ∧ p.depth ≤ Nat.clog 2 (Fintype.card α) + Nat.clog 2 (Fintype.card β) := by
  have hbob : ∀ (g : β → γ) (d a b : ℕ),
      a ≤ b → b < Fintype.card β → b + 1 - a ≤ 2 ^ d →
      ∃ p : ComparisonProtocol α β γ, p.depth ≤ d ∧
        ∀ (x : α) (y : β), a ≤ (orderIsoFin β y).1 → (orderIsoFin β y).1 ≤ b →
          p.run x y = g y := by
    intro g d
    induction d with
    | zero =>
      intro a b hab hb hlen
      have hab_eq : a = b := by omega
      subst hab_eq
      refine ⟨.output (g ((orderIsoFin β).symm ⟨a, hb⟩)), by simp, ?_⟩
      intro x y hya hyb
      have hy : orderIsoFin β y = ⟨a, hb⟩ := Fin.ext (by dsimp; omega)
      have hy' : y = (orderIsoFin β).symm ⟨a, hb⟩ := (orderIsoFin β).eq_symm_apply.mpr hy
      simp [hy']
    | succ d ih =>
      intro a b hab hb hlen
      by_cases hsplit : b < a + 2 ^ d
      · obtain ⟨p, hp_depth, hp_run⟩ := ih a b hab hb (by omega)
        exact ⟨p, hp_depth.trans (Nat.le_succ d), hp_run⟩
      · have hm_lt : a + 2 ^ d < Fintype.card β := by omega
        let m : β := (orderIsoFin β).symm ⟨a + 2 ^ d, hm_lt⟩
        obtain ⟨lo, hlo_depth, hlo_run⟩ :=
          ih a (a + 2 ^ d - 1) (by omega) (by omega) (by omega)
        obtain ⟨hi, hhi_depth, hhi_run⟩ := ih (a + 2 ^ d) b (by omega) hb (by omega)
        refine ⟨.bob m lo hi, ?_, ?_⟩
        · simp only [ComparisonProtocol.depth_bob]
          omega
        · intro x y hya hyb
          simp only [ComparisonProtocol.run_bob]
          by_cases hmy : m ≤ y
          · simp only [hmy, ↓reduceIte]
            have hmy' : a + 2 ^ d ≤ (orderIsoFin β y).1 := by
              simpa [m, Fin.le_def] using (orderIsoFin β).map_rel_iff.mpr hmy
            exact hhi_run x y hmy' hyb
          · simp only [hmy, ↓reduceIte]
            have hmy' : (orderIsoFin β y).1 ≤ a + 2 ^ d - 1 := by
              have : ¬ (a + 2 ^ d ≤ (orderIsoFin β y).1) := by
                intro h
                apply hmy
                exact (orderIsoFin β).map_rel_iff.mp (by simpa [m, Fin.le_def] using h)
              omega
            exact hlo_run x y hya hmy'
  have halice : ∀ (P : α → ComparisonProtocol α β γ) (k : ℕ),
      (∀ x, (P x).depth ≤ k) →
      ∀ (d a b : ℕ), a ≤ b → b < Fintype.card α → b + 1 - a ≤ 2 ^ d →
      ∃ p : ComparisonProtocol α β γ, p.depth ≤ k + d ∧
        ∀ (x : α) (y : β), a ≤ (orderIsoFin α x).1 → (orderIsoFin α x).1 ≤ b →
          p.run x y = (P x).run x y := by
    intro P k hP d
    induction d with
    | zero =>
      intro a b hab hb hlen
      have hab_eq : a = b := by omega
      subst hab_eq
      refine ⟨P ((orderIsoFin α).symm ⟨a, hb⟩), by simpa using hP _, ?_⟩
      intro x y hxa hxb
      have hx : orderIsoFin α x = ⟨a, hb⟩ := Fin.ext (by dsimp; omega)
      have hx' : x = (orderIsoFin α).symm ⟨a, hb⟩ := (orderIsoFin α).eq_symm_apply.mpr hx
      simp [hx']
    | succ d ih =>
      intro a b hab hb hlen
      by_cases hsplit : b < a + 2 ^ d
      · obtain ⟨p, hp_depth, hp_run⟩ := ih a b hab hb (by omega)
        exact ⟨p, hp_depth.trans (by omega), hp_run⟩
      · have hm_lt : a + 2 ^ d < Fintype.card α := by omega
        let m : α := (orderIsoFin α).symm ⟨a + 2 ^ d, hm_lt⟩
        obtain ⟨lo, hlo_depth, hlo_run⟩ :=
          ih a (a + 2 ^ d - 1) (by omega) (by omega) (by omega)
        obtain ⟨hi, hhi_depth, hhi_run⟩ := ih (a + 2 ^ d) b (by omega) hb (by omega)
        refine ⟨.alice m lo hi, ?_, ?_⟩
        · simp only [ComparisonProtocol.depth_alice]
          omega
        · intro x y hxa hxb
          simp only [ComparisonProtocol.run_alice]
          by_cases hmx : m ≤ x
          · simp only [hmx, ↓reduceIte]
            have hmx' : a + 2 ^ d ≤ (orderIsoFin α x).1 := by
              simpa [m, Fin.le_def] using (orderIsoFin α).map_rel_iff.mpr hmx
            exact hhi_run x y hmx' hxb
          · simp only [hmx, ↓reduceIte]
            have hmx' : (orderIsoFin α x).1 ≤ a + 2 ^ d - 1 := by
              have : ¬ (a + 2 ^ d ≤ (orderIsoFin α x).1) := by
                intro h
                apply hmx
                exact (orderIsoFin α).map_rel_iff.mp (by simpa [m, Fin.le_def] using h)
              omega
            exact hlo_run x y hxa hmx'
  have hposA : 0 < Fintype.card α := Fintype.card_pos
  have hposB : 0 < Fintype.card β := Fintype.card_pos
  have hclogA : Fintype.card α ≤ 2 ^ Nat.clog 2 (Fintype.card α) :=
    Nat.le_pow_clog (by decide) _
  have hclogB : Fintype.card β ≤ 2 ^ Nat.clog 2 (Fintype.card β) :=
    Nat.le_pow_clog (by decide) _
  have hP_ex : ∀ x : α, ∃ p : ComparisonProtocol α β γ,
      p.depth ≤ Nat.clog 2 (Fintype.card β) ∧ ∀ (x' : α) (y : β), p.run x' y = f x y := by
    intro x
    obtain ⟨p, hp_depth, hp_run⟩ := hbob (f x) (Nat.clog 2 (Fintype.card β)) 0
      (Fintype.card β - 1) (by omega) (by omega) (by omega)
    refine ⟨p, hp_depth, fun x' y => hp_run x' y (Nat.zero_le _) ?_⟩
    have hy := (orderIsoFin β y).isLt
    omega
  choose P hP_depth hP_run using hP_ex
  obtain ⟨p, hp_depth, hp_run⟩ := halice P (Nat.clog 2 (Fintype.card β)) hP_depth
    (Nat.clog 2 (Fintype.card α)) 0 (Fintype.card α - 1) (by omega) (by omega) (by omega)
  refine ⟨p, fun x y => ?_, by omega⟩
  rw [hp_run x y (Nat.zero_le _) (by have hx := (orderIsoFin α x).isLt; omega)]
  exact hP_run x x y

/-- Comparison communication complexity is at most `⌈log₂ |α|⌉ + ⌈log₂ |β|⌉`. -/
theorem complexity_le_clog_card_add [Nonempty α] [Nonempty β] (f : α → β → γ) :
    ComparisonProtocol.complexity f ≤
      Nat.clog 2 (Fintype.card α) + Nat.clog 2 (Fintype.card β) :=
  Nat.sInf_le (exists_comparisonProtocol_computes f)

end Existence

/-- Classical deterministic communication complexity is at most comparison communication
complexity. -/
theorem ecomplexityFun_le_complexity {α β γ : Type*} [LinearOrder α] [LinearOrder β]
    [Finite α] [Finite β] [Nonempty α] [Nonempty β] (f : α → β → γ) :
    Protocol.ecomplexityFun f ≤ (ComparisonProtocol.complexity f : ℕ∞) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  obtain ⟨p₀, hp₀, hd₀⟩ := exists_comparisonProtocol_computes f
  have hne : {d : ℕ | ∃ p : ComparisonProtocol α β γ, p.Computes f ∧ p.depth ≤ d}.Nonempty :=
    ⟨_, p₀, hp₀, hd₀⟩
  obtain ⟨p, hp, hpd⟩ := Nat.sInf_mem hne
  have hrun : p.toProtocol.run = f := funext₂ fun x y => by rw [p.run_toProtocol, hp x y]
  have h1 : Protocol.ecomplexityFun f ≤ (p.toProtocol.depth : ℕ∞) :=
    Protocol.ecomplexityFun_le_depth hrun
  rw [p.depth_toProtocol] at h1
  exact h1.trans (Nat.cast_le.mpr hpd)

/-! ### Geometric tiling lower bound: `⌈log₂ χ^geom(f)⌉ ≤ C^comp(f)` -/

section LowerBound

variable {α β γ : Type*} [LinearOrder α] [LinearOrder β] [Fintype α] [Fintype β]

/-- Every leaf rectangle of a comparison protocol is a geometric rectangle. -/
theorem ComparisonProtocol.leafRects_geomRect (p : ComparisonProtocol α β γ) :
    ∀ R ∈ p.leafRects, IsGeomRect R := by
  intro R hR
  induction p generalizing R with
  | output _ =>
    simp only [leafRects, List.mem_singleton] at hR
    subst hR
    exact ⟨Finset.univ, Finset.univ, by simp [Set.ordConnected_univ],
      by simp [Set.ordConnected_univ], by simp⟩
  | alice a lt ge ihlt ihge =>
    simp only [leafRects, List.mem_append, List.mem_map] at hR
    rcases hR with ⟨R', hR', rfl⟩ | ⟨R', hR', rfl⟩
    · obtain ⟨A, B, hA, hB, rfl⟩ := ihlt R' hR'
      refine ⟨A ∩ Finset.univ.filter (fun x => ¬ a ≤ x), B,
        ComparisonTree.ordConnected_inter_not_le A a hA, hB, ?_⟩
      ext ⟨x, y⟩
      simp only [Finset.mem_inter, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
        true_and]
      tauto
    · obtain ⟨A, B, hA, hB, rfl⟩ := ihge R' hR'
      refine ⟨A ∩ Finset.univ.filter (fun x => a ≤ x), B,
        ComparisonTree.ordConnected_inter_le A a hA, hB, ?_⟩
      ext ⟨x, y⟩
      simp only [Finset.mem_inter, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
        true_and]
      tauto
  | bob b lt ge ihlt ihge =>
    simp only [leafRects, List.mem_append, List.mem_map] at hR
    rcases hR with ⟨R', hR', rfl⟩ | ⟨R', hR', rfl⟩
    · obtain ⟨A, B, hA, hB, rfl⟩ := ihlt R' hR'
      refine ⟨A, B ∩ Finset.univ.filter (fun y => ¬ b ≤ y),
        hA, ComparisonTree.ordConnected_inter_not_le B b hB, ?_⟩
      ext ⟨x, y⟩
      simp only [Finset.mem_inter, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
        true_and]
      tauto
    · obtain ⟨A, B, hA, hB, rfl⟩ := ihge R' hR'
      refine ⟨A, B ∩ Finset.univ.filter (fun y => b ≤ y),
        hA, ComparisonTree.ordConnected_inter_le B b hB, ?_⟩
      ext ⟨x, y⟩
      simp only [Finset.mem_inter, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
        true_and]
      tauto

private lemma disjoint_leafRects_step {δ : Type*} [DecidableEq δ]
    (L₁ L₂ : List (Finset δ)) (A B : Finset δ) (hAB : Disjoint A B)
    (h₁ : ∀ i j : Fin L₁.length, i ≠ j → Disjoint L₁[i] L₁[j])
    (h₂ : ∀ i j : Fin L₂.length, i ≠ j → Disjoint L₂[i] L₂[j]) :
    ∀ i j : Fin (L₁.map (· ∩ A) ++ L₂.map (· ∩ B)).length, i ≠ j →
      Disjoint (L₁.map (· ∩ A) ++ L₂.map (· ∩ B))[i]
        (L₁.map (· ∩ A) ++ L₂.map (· ∩ B))[j] := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hne : i ≠ j := fun h => hij (Fin.ext h)
  simp only [Fin.getElem_fin]
  simp only [List.length_append, List.length_map] at hi hj
  by_cases hi1 : i < L₁.length <;> by_cases hj1 : j < L₁.length
  · rw [List.getElem_append_left (by simp [hi1]),
        List.getElem_append_left (by simp [hj1]),
        List.getElem_map, List.getElem_map]
    exact (h₁ ⟨i, hi1⟩ ⟨j, hj1⟩ (fun h => hne (congrArg Fin.val h))).mono
      Finset.inter_subset_left Finset.inter_subset_left
  · rw [List.getElem_append_left (by simp [hi1]),
        List.getElem_append_right (by simp; omega),
        List.getElem_map, List.getElem_map]
    exact hAB.mono Finset.inter_subset_right Finset.inter_subset_right
  · rw [List.getElem_append_right (by simp; omega),
        List.getElem_append_left (by simp [hj1]),
        List.getElem_map, List.getElem_map]
    exact hAB.symm.mono Finset.inter_subset_right Finset.inter_subset_right
  · rw [List.getElem_append_right (by simp; omega),
        List.getElem_append_right (by simp; omega),
        List.getElem_map, List.getElem_map]
    simp only [List.length_map]
    have hne' : (⟨i - L₁.length, by omega⟩ : Fin L₂.length) ≠ ⟨j - L₁.length, by omega⟩ := by
      intro h
      have hval : i - L₁.length = j - L₁.length := congrArg Fin.val h
      omega
    exact (h₂ ⟨i - L₁.length, by omega⟩ ⟨j - L₁.length, by omega⟩ hne').mono
      Finset.inter_subset_left Finset.inter_subset_left

/-- The leaf rectangles of a comparison protocol partition `α × β`. -/
theorem ComparisonProtocol.leafRects_partition (p : ComparisonProtocol α β γ) :
    (∀ i j : Fin p.leafRects.length, i ≠ j → Disjoint (p.leafRects[i]) (p.leafRects[j])) ∧
      (∀ x y, ∃ R ∈ p.leafRects, (x, y) ∈ R) := by
  induction p with
  | output _ =>
    refine ⟨?_, fun x y => ⟨Finset.univ, by simp [leafRects], Finset.mem_univ _⟩⟩
    intro i j hij
    have hi : i.1 < 1 := by simpa [leafRects] using i.2
    have hj : j.1 < 1 := by simpa [leafRects] using j.2
    exact absurd (Fin.ext (by omega)) hij
  | alice a lt ge ihlt ihge =>
    refine ⟨?_, fun x y => ?_⟩
    · apply disjoint_leafRects_step lt.leafRects ge.leafRects _ _ _ ihlt.1 ihge.1
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact hp1 hp2
    · by_cases hax : a ≤ x
      · obtain ⟨R, hR, hxy⟩ := ihge.2 x y
        refine ⟨R ∩ Finset.univ.filter (fun p => a ≤ p.1), ?_, ?_⟩
        · simp only [leafRects, List.mem_append, List.mem_map]
          exact Or.inr ⟨R, hR, rfl⟩
        · simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hxy, hax⟩
      · obtain ⟨R, hR, hxy⟩ := ihlt.2 x y
        refine ⟨R ∩ Finset.univ.filter (fun p => ¬ a ≤ p.1), ?_, ?_⟩
        · simp only [leafRects, List.mem_append, List.mem_map]
          exact Or.inl ⟨R, hR, rfl⟩
        · simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hxy, hax⟩
  | bob b lt ge ihlt ihge =>
    refine ⟨?_, fun x y => ?_⟩
    · apply disjoint_leafRects_step lt.leafRects ge.leafRects _ _ _ ihlt.1 ihge.1
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact hp1 hp2
    · by_cases hby : b ≤ y
      · obtain ⟨R, hR, hxy⟩ := ihge.2 x y
        refine ⟨R ∩ Finset.univ.filter (fun p => b ≤ p.2), ?_, ?_⟩
        · simp only [leafRects, List.mem_append, List.mem_map]
          exact Or.inr ⟨R, hR, rfl⟩
        · simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hxy, hby⟩
      · obtain ⟨R, hR, hxy⟩ := ihlt.2 x y
        refine ⟨R ∩ Finset.univ.filter (fun p => ¬ b ≤ p.2), ?_, ?_⟩
        · simp only [leafRects, List.mem_append, List.mem_map]
          exact Or.inl ⟨R, hR, rfl⟩
        · simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hxy, hby⟩

/-- A comparison protocol outputs a constant value on each leaf rectangle. -/
theorem ComparisonProtocol.leafRects_run_const (p : ComparisonProtocol α β γ) :
    ∀ R ∈ p.leafRects, ∃ z : γ, ∀ xy ∈ R, p.run xy.1 xy.2 = z := by
  induction p with
  | output v =>
    intro R hR
    simp only [leafRects, List.mem_singleton] at hR
    subst hR
    exact ⟨v, fun _ _ => rfl⟩
  | alice a lt ge ihlt ihge =>
    intro R hR
    simp only [leafRects, List.mem_append, List.mem_map] at hR
    rcases hR with ⟨R', hR', rfl⟩ | ⟨R', hR', rfl⟩
    · obtain ⟨z, hz⟩ := ihlt R' hR'
      refine ⟨z, fun xy hxy => ?_⟩
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      simp only [run_alice, hxy.2, ↓reduceIte]
      exact hz xy hxy.1
    · obtain ⟨z, hz⟩ := ihge R' hR'
      refine ⟨z, fun xy hxy => ?_⟩
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      simp only [run_alice, hxy.2, ↓reduceIte]
      exact hz xy hxy.1
  | bob b lt ge ihlt ihge =>
    intro R hR
    simp only [leafRects, List.mem_append, List.mem_map] at hR
    rcases hR with ⟨R', hR', rfl⟩ | ⟨R', hR', rfl⟩
    · obtain ⟨z, hz⟩ := ihlt R' hR'
      refine ⟨z, fun xy hxy => ?_⟩
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      simp only [run_bob, hxy.2, ↓reduceIte]
      exact hz xy hxy.1
    · obtain ⟨z, hz⟩ := ihge R' hR'
      refine ⟨z, fun xy hxy => ?_⟩
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      simp only [run_bob, hxy.2, ↓reduceIte]
      exact hz xy hxy.1

/-- Any comparison protocol computing `f` induces an `f`-monochromatic geometric tiling of size at
most `p.leafCount`. -/
theorem exists_geomTiling_of_comparisonProtocol (p : ComparisonProtocol α β γ) (f : α → β → γ)
    (hp : p.Computes f) : ∃ T, IsGeomTiling f T ∧ T.card ≤ p.leafCount := by
  refine ⟨p.leafRects.toFinset, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro R hR
    rw [List.mem_toFinset] at hR
    refine ⟨p.leafRects_geomRect R hR, ?_⟩
    obtain ⟨z, hz⟩ := p.leafRects_run_const R hR
    exact ⟨z, fun xy hxy => (hp xy.1 xy.2).symm.trans (hz xy hxy)⟩
  · intro R₁ hR₁ R₂ hR₂ hne
    rw [Finset.mem_coe, List.mem_toFinset] at hR₁ hR₂
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hR₁
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hR₂
    exact p.leafRects_partition.1 ⟨i, hi⟩ ⟨j, hj⟩ fun h =>
      hne (by obtain rfl : i = j := Fin.ext_iff.mp h; rfl)
  · ext ⟨x, y⟩
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true, List.mem_toFinset]
    exact p.leafRects_partition.2 x y
  · exact (List.toFinset_card_le _).trans_eq p.leafRects_length

/-- **Geometric tiling lower bound (ceiling-log form)**: `⌈log₂ χ^geom(f)⌉ ≤ C^comp(f)`. -/
theorem clog_geomTilingNumber_le_complexity [Nonempty α] [Nonempty β] (f : α → β → γ) :
    Nat.clog 2 (geomTilingNumber f) ≤ ComparisonProtocol.complexity f := by
  apply le_csInf
  · obtain ⟨p, hp, hd⟩ := exists_comparisonProtocol_computes f
    exact ⟨_, p, hp, hd⟩
  · rintro d ⟨p, hp, hd⟩
    obtain ⟨T, hT, hcard⟩ := exists_geomTiling_of_comparisonProtocol p f hp
    have hchi : geomTilingNumber f ≤ T.card := Nat.sInf_le ⟨T, hT, rfl⟩
    have hle : geomTilingNumber f ≤ 2 ^ d :=
      hchi.trans (hcard.trans (p.leafCount_le_two_pow_depth.trans
        (Nat.pow_le_pow_right (by decide) hd)))
    exact (Nat.clog_le_iff_le_pow (by decide)).mpr hle

/-- **Geometric tiling lower bound (real-log form)**: `log₂ χ^geom(f) ≤ C^comp(f)`. -/
theorem real_logb_geomTilingNumber_le_complexity [Nonempty α] [Nonempty β] (f : α → β → γ) :
    Real.logb 2 (geomTilingNumber f : ℝ) ≤ (ComparisonProtocol.complexity f : ℝ) := by
  have hpos : (0 : ℝ) < (geomTilingNumber f : ℝ) := Nat.cast_pos.mpr (geomTilingNumber_pos f)
  have hle : (geomTilingNumber f : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (geomTilingNumber f) := by
    exact_mod_cast Nat.le_pow_clog (by decide) (geomTilingNumber f)
  calc
    Real.logb 2 (geomTilingNumber f : ℝ)
      ≤ Real.logb 2 ((2 : ℝ) ^ Nat.clog 2 (geomTilingNumber f)) :=
        Real.logb_le_logb_of_le (by norm_num) hpos hle
    _ = (Nat.clog 2 (geomTilingNumber f) : ℝ) := by
        rw [Real.logb, Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']
    _ ≤ (ComparisonProtocol.complexity f : ℝ) :=
        Nat.cast_le.mpr (clog_geomTilingNumber_le_complexity f)

/-- Any comparison protocol computing a relation `R` induces an `R`-monochromatic geometric tiling
of size at most `p.leafCount`. -/
theorem exists_geomTilingRel_of_comparisonProtocol (p : ComparisonProtocol α β γ)
    (R : α → β → γ → Prop) (hp : p.ComputesRel R) :
    ∃ T, IsGeomTilingRel R T ∧ T.card ≤ p.leafCount := by
  refine ⟨p.leafRects.toFinset, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro S hS
    rw [List.mem_toFinset] at hS
    refine ⟨p.leafRects_geomRect S hS, ?_⟩
    obtain ⟨z, hz⟩ := p.leafRects_run_const S hS
    exact ⟨z, fun xy hxy => hz xy hxy ▸ hp xy.1 xy.2⟩
  · intro S₁ hS₁ S₂ hS₂ hne
    rw [Finset.mem_coe, List.mem_toFinset] at hS₁ hS₂
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hS₁
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hS₂
    exact p.leafRects_partition.1 ⟨i, hi⟩ ⟨j, hj⟩ fun h =>
      hne (by obtain rfl : i = j := Fin.ext_iff.mp h; rfl)
  · ext ⟨x, y⟩
    simp only [Finset.mem_biUnion, List.mem_toFinset, id_eq, Finset.mem_univ, iff_true]
    exact p.leafRects_partition.2 x y
  · exact (List.toFinset_card_le p.leafRects).trans p.leafRects_length.le

/-- **Geometric tiling lower bound for total relations**: `⌈log₂ χ^geom(R)⌉ ≤ C^comp(R)`. -/
theorem clog_geomTilingNumberRel_le_complexityRel [Nonempty α] [Nonempty β]
    (R : α → β → γ → Prop) (hR : ∀ x y, ∃ z, R x y z) :
    Nat.clog 2 (geomTilingNumberRel R) ≤ ComparisonProtocol.complexityRel R := by
  have hne : {d : ℕ | ∃ p : ComparisonProtocol α β γ, p.ComputesRel R ∧ p.depth ≤ d}.Nonempty := by
    let f : α → β → γ := fun x y => Classical.choose (hR x y)
    obtain ⟨p, hp, _⟩ := exists_comparisonProtocol_computes f
    refine ⟨p.depth, p, fun x y => ?_, le_rfl⟩
    rw [hp x y]
    exact Classical.choose_spec (hR x y)
  apply le_csInf hne
  rintro d ⟨p, hp, hpd⟩
  rw [Nat.clog_le_iff_le_pow (by decide)]
  obtain ⟨T, hT, hcard⟩ := exists_geomTilingRel_of_comparisonProtocol p R hp
  have h1 : geomTilingNumberRel R ≤ T.card := Nat.sInf_le ⟨T, hT, rfl⟩
  have h2 : p.leafCount ≤ 2 ^ d :=
    p.leafCount_le_two_pow_depth.trans (Nat.pow_le_pow_right (by decide) hpd)
  omega

end LowerBound

/-! ### Grid refinement and tight upper bound: `C^comp(f) ≤ 2 ⌈log₂ χ^geom(f)⌉` -/

section UpperBound

variable {α β γ : Type*} [LinearOrder α] [LinearOrder β] [Fintype α] [Fintype β]

private lemma exists_axis_cuts {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {n : ℕ} (hn : 0 < n) (proj : α × β → Fin n)
    {T : Finset (Finset (α × β))} (hcov : T.biUnion id = Finset.univ)
    (h0_ex : ∃ p : α × β, (proj p).1 = 0) :
    ∃ (m : ℕ) (cuts : Fin (m + 1) → ℕ),
      0 < m ∧ m ≤ T.card ∧ StrictMono cuts ∧
      cuts 0 = 0 ∧ cuts ⟨m, Nat.lt_succ_self m⟩ = n ∧
      ∀ R ∈ T, ∀ hR : R.Nonempty,
        ∃ k : Fin (m + 1), cuts k = (R.image (fun p => (proj p).1)).min' (hR.image _) := by
  classical
  let cutOf (R : Finset (α × β)) : ℕ :=
    if h : R.Nonempty then (R.image (fun p => (proj p).1)).min' (h.image _) else n
  let s : Finset ℕ := insert n (T.image cutOf)
  have hscard : s.card ≤ T.card + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
  have hn_mem : n ∈ s := Finset.mem_insert_self _ _
  have hle_n : ∀ c ∈ s, c ≤ n := by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact le_rfl
    · rcases Finset.mem_image.mp hc' with ⟨R, _, rfl⟩
      dsimp [cutOf]
      split_ifs with hR
      · have hmem := Finset.min'_mem (R.image (fun p => (proj p).1)) (hR.image _)
        rcases Finset.mem_image.mp hmem with ⟨p, _, hp⟩
        rw [← hp]
        exact (proj p).2.le
      · exact le_rfl
  have h0_mem : 0 ∈ s := by
    obtain ⟨p₀, hp₀⟩ := h0_ex
    have huniv : p₀ ∈ T.biUnion id := hcov ▸ Finset.mem_univ p₀
    rcases Finset.mem_biUnion.mp huniv with ⟨R, hR, hp₀R⟩
    have hRne : R.Nonempty := ⟨p₀, hp₀R⟩
    have hmin0 : cutOf R = 0 := by
      dsimp [cutOf]
      rw [dite_eq_left hRne]
      exact Nat.le_zero.mp (Finset.min'_le _ 0 (Finset.mem_image.mpr ⟨p₀, hp₀R, hp₀⟩))
    rw [← hmin0]
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hR)
  have hcard2 : 2 ≤ s.card :=
    Finset.one_lt_card.mpr ⟨0, h0_mem, n, hn_mem, hn.ne⟩
  set m := s.card - 1
  have hm_add : m + 1 = s.card := Nat.sub_add_cancel (by omega)
  let iso := s.orderIsoOfFin hm_add.symm
  let cuts : Fin (m + 1) → ℕ := fun i => (iso i).1
  have hmono : StrictMono cuts := fun i j hij => iso.strictMono hij
  have hcuts0 : cuts 0 = 0 := by
    have hle : (iso 0 : s) ≤ ⟨0, h0_mem⟩ := by
      rw [← iso.apply_symm_apply ⟨0, h0_mem⟩]
      exact iso.monotone (Fin.zero_le _)
    exact Nat.le_antisymm hle (Nat.zero_le _)
  have hcutsn : cuts ⟨m, Nat.lt_succ_self m⟩ = n := by
    have hge : (⟨n, hn_mem⟩ : s) ≤ iso ⟨m, Nat.lt_succ_self m⟩ := by
      rw [← iso.apply_symm_apply ⟨n, hn_mem⟩]
      exact iso.monotone (Fin.le_def.mpr (Nat.le_of_lt_succ (iso.symm _).2))
    exact Nat.le_antisymm (hle_n _ (iso ⟨m, Nat.lt_succ_self m⟩).2) hge
  refine ⟨m, cuts, by omega, by omega, hmono, hcuts0, hcutsn, ?_⟩
  intro R hR hRne
  have hmem : cutOf R ∈ s := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hR)
  refine ⟨iso.symm ⟨cutOf R, hmem⟩, ?_⟩
  have heq : cuts (iso.symm ⟨cutOf R, hmem⟩) = cutOf R :=
    congrArg Subtype.val (iso.apply_symm_apply ⟨cutOf R, hmem⟩)
  rw [heq]
  simp [cutOf, hRne]

/-- **Grid refinement lemma**: any `f`-monochromatic geometric tiling `T` of `α × β` induces
strictly increasing row and column cuts of sizes `m₁, m₂ ≤ T.card` such that every induced grid
block is `f`-monochromatic. -/
theorem tiling_grid_blocks_mono [Nonempty α] [Nonempty β] {f : α → β → γ}
    {T : Finset (Finset (α × β))} (hT : IsGeomTiling f T) :
    ∃ (m₁ m₂ : ℕ) (rowCuts : Fin (m₁ + 1) → ℕ) (colCuts : Fin (m₂ + 1) → ℕ),
      0 < m₁ ∧ 0 < m₂ ∧ m₁ ≤ T.card ∧ m₂ ≤ T.card ∧
      StrictMono rowCuts ∧ StrictMono colCuts ∧
      rowCuts 0 = 0 ∧ rowCuts ⟨m₁, Nat.lt_succ_self m₁⟩ = Fintype.card α ∧
      colCuts 0 = 0 ∧ colCuts ⟨m₂, Nat.lt_succ_self m₂⟩ = Fintype.card β ∧
      ∀ (i : Fin m₁) (j : Fin m₂), ∃ z : γ, ∀ (x : α) (y : β),
        rowCuts i.castSucc ≤ (orderIsoFin α x).1 → (orderIsoFin α x).1 < rowCuts i.succ →
        colCuts j.castSucc ≤ (orderIsoFin β y).1 → (orderIsoFin β y).1 < colCuts j.succ →
        f x y = z := by
  have hposA : 0 < Fintype.card α := Fintype.card_pos
  have hposB : 0 < Fintype.card β := Fintype.card_pos
  obtain ⟨m₁, rowCuts, hm₁_pos, hm₁_le, hrow_mono, hrow0, hrowN, hrow_cut⟩ :=
    exists_axis_cuts hposA (fun p : α × β => orderIsoFin α p.1) hT.2.2
      ⟨((orderIsoFin α).symm ⟨0, hposA⟩, (orderIsoFin β).symm ⟨0, hposB⟩), by simp⟩
  obtain ⟨m₂, colCuts, hm₂_pos, hm₂_le, hcol_mono, hcol0, hcolN, hcol_cut⟩ :=
    exists_axis_cuts hposB (fun p : α × β => orderIsoFin β p.2) hT.2.2
      ⟨((orderIsoFin α).symm ⟨0, hposA⟩, (orderIsoFin β).symm ⟨0, hposB⟩), by simp⟩
  refine ⟨m₁, m₂, rowCuts, colCuts, hm₁_pos, hm₂_pos, hm₁_le, hm₂_le,
    hrow_mono, hcol_mono, hrow0, hrowN, hcol0, hcolN, ?_⟩
  intro i j
  have hx0_lt : rowCuts i.castSucc < Fintype.card α := by
    calc rowCuts i.castSucc < rowCuts i.succ := hrow_mono i.castSucc_lt_succ
      _ ≤ rowCuts ⟨m₁, Nat.lt_succ_self m₁⟩ := hrow_mono.monotone (Fin.le_last _)
      _ = Fintype.card α := hrowN
  have hy0_lt : colCuts j.castSucc < Fintype.card β := by
    calc colCuts j.castSucc < colCuts j.succ := hcol_mono j.castSucc_lt_succ
      _ ≤ colCuts ⟨m₂, Nat.lt_succ_self m₂⟩ := hcol_mono.monotone (Fin.le_last _)
      _ = Fintype.card β := hcolN
  let x₀ : α := (orderIsoFin α).symm ⟨rowCuts i.castSucc, hx0_lt⟩
  let y₀ : β := (orderIsoFin β).symm ⟨colCuts j.castSucc, hy0_lt⟩
  have hp0_univ : (x₀, y₀) ∈ T.biUnion id := hT.2.2 ▸ Finset.mem_univ _
  rcases Finset.mem_biUnion.mp hp0_univ with ⟨R, hR, hp0R⟩
  change (x₀, y₀) ∈ R at hp0R
  obtain ⟨_, z, hz⟩ := hT.1 R hR
  refine ⟨z, fun x y hx_lo hx_hi hy_lo hy_hi => ?_⟩
  have hp_univ : (x, y) ∈ T.biUnion id := hT.2.2 ▸ Finset.mem_univ _
  rcases Finset.mem_biUnion.mp hp_univ with ⟨R', hR', hpR'⟩
  change (x, y) ∈ R' at hpR'
  have hR'ne : R'.Nonempty := ⟨(x, y), hpR'⟩
  obtain ⟨k₁, hk₁⟩ := hrow_cut R' hR' hR'ne
  obtain ⟨k₂, hk₂⟩ := hcol_cut R' hR' hR'ne
  have hrow_le_x : rowCuts k₁ ≤ (orderIsoFin α x).1 := by
    rw [hk₁]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(x, y), hpR', rfl⟩)
  have hcol_le_y : colCuts k₂ ≤ (orderIsoFin β y).1 := by
    rw [hk₂]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(x, y), hpR', rfl⟩)
  have hk₁_lt : k₁ < i.succ := by
    by_contra hnot
    have h1 : rowCuts i.succ ≤ rowCuts k₁ := hrow_mono.monotone (le_of_not_gt hnot)
    omega
  have hk₂_lt : k₂ < j.succ := by
    by_contra hnot
    have h1 : colCuts j.succ ≤ colCuts k₂ := hcol_mono.monotone (le_of_not_gt hnot)
    omega
  have hrow_le_x0 : rowCuts k₁ ≤ rowCuts i.castSucc :=
    hrow_mono.monotone (Fin.le_def.mpr (Nat.le_of_lt_succ hk₁_lt))
  have hcol_le_y0 : colCuts k₂ ≤ colCuts j.castSucc :=
    hcol_mono.monotone (Fin.le_def.mpr (Nat.le_of_lt_succ hk₂_lt))
  have hrow_mem := Finset.min'_mem (R'.image (fun p => (orderIsoFin α p.1).1)) (hR'ne.image _)
  rcases Finset.mem_image.mp hrow_mem with ⟨⟨x_min, y_min⟩, hp_xmin, hxmin_eq⟩
  have hcol_mem := Finset.min'_mem (R'.image (fun p => (orderIsoFin β p.2).1)) (hR'ne.image _)
  rcases Finset.mem_image.mp hcol_mem with ⟨⟨x_ymin, y_min'⟩, hp_ymin, hymin_eq⟩
  dsimp only at hxmin_eq hymin_eq
  obtain ⟨A', B', hA', hB', hR'eq⟩ := (hT.1 R' hR').1
  rw [hR'eq] at hp_xmin hpR' hp_ymin
  have hx0_A : x₀ ∈ A' := by
    have hle1 : x_min ≤ x₀ := by
      rw [← (orderIsoFin α).le_iff_le]
      have hval : (orderIsoFin α x₀).1 = rowCuts i.castSucc := by simp [x₀]
      exact Fin.le_def.mpr (by omega)
    have hle2 : x₀ ≤ x := by
      rw [← (orderIsoFin α).le_iff_le]
      have hval : (orderIsoFin α x₀).1 = rowCuts i.castSucc := by simp [x₀]
      exact Fin.le_def.mpr (by omega)
    exact hA'.out (Finset.mem_product.mp hp_xmin).1 (Finset.mem_product.mp hpR').1 ⟨hle1, hle2⟩
  have hy0_B : y₀ ∈ B' := by
    have hle1 : y_min' ≤ y₀ := by
      rw [← (orderIsoFin β).le_iff_le]
      have hval : (orderIsoFin β y₀).1 = colCuts j.castSucc := by simp [y₀]
      exact Fin.le_def.mpr (by omega)
    have hle2 : y₀ ≤ y := by
      rw [← (orderIsoFin β).le_iff_le]
      have hval : (orderIsoFin β y₀).1 = colCuts j.castSucc := by simp [y₀]
      exact Fin.le_def.mpr (by omega)
    exact hB'.out (Finset.mem_product.mp hp_ymin).2 (Finset.mem_product.mp hpR').2 ⟨hle1, hle2⟩
  have hp0R' : (x₀, y₀) ∈ R' := hR'eq ▸ Finset.mem_product.mpr ⟨hx0_A, hy0_B⟩
  have hReq : R = R' := by
    by_contra hne
    exact Finset.disjoint_left.mp (hT.2.1 hR hR' hne) hp0R hp0R'
  exact hz (x, y) (by rw [hReq, hR'eq]; exact hpR')

private lemma exists_bob_search_protocol {m₂ : ℕ} (f : α → β → γ)
    (rowLo rowHi : ℕ) (colCuts : Fin (m₂ + 1) → ℕ) (d₂ : ℕ)
    (hMono : ∀ j : Fin m₂, ∃ z : γ, ∀ (x : α) (y : β),
      rowLo ≤ (orderIsoFin α x).1 → (orderIsoFin α x).1 < rowHi →
      colCuts j.castSucc ≤ (orderIsoFin β y).1 → (orderIsoFin β y).1 < colCuts j.succ →
      f x y = z)
    (hSorted : StrictMono colCuts) (hLast : colCuts ⟨m₂, Nat.lt_succ_self m₂⟩ ≤ Fintype.card β) :
    ∀ (lo hi : ℕ) (_hlo : lo < hi) (_hhi : hi ≤ m₂), hi - lo ≤ 2 ^ d₂ →
      ∃ p : ComparisonProtocol α β γ, p.depth ≤ d₂ ∧
        ∀ (x : α) (y : β),
          rowLo ≤ (orderIsoFin α x).1 → (orderIsoFin α x).1 < rowHi →
          colCuts ⟨lo, by omega⟩ ≤ (orderIsoFin β y).1 →
          (orderIsoFin β y).1 < colCuts ⟨hi, by omega⟩ →
          p.run x y = f x y := by
  induction d₂ with
  | zero =>
    intro lo hi hlo hhi hle
    have hhi_eq : hi = lo + 1 := by omega
    obtain ⟨z, hz⟩ := hMono ⟨lo, by omega⟩
    refine ⟨.output z, by simp, fun x y hx1 hx2 hy1 hy2 => ?_⟩
    simp only [ComparisonProtocol.run_output]
    refine (hz x y hx1 hx2 ?_ ?_).symm
    · exact hy1
    · subst hhi_eq; exact hy2
  | succ d ih =>
    intro lo hi hlo hhi hle
    by_cases h1 : hi = lo + 1
    · obtain ⟨z, hz⟩ := hMono ⟨lo, by omega⟩
      refine ⟨.output z, by simp, fun x y hx1 hx2 hy1 hy2 => ?_⟩
      simp only [ComparisonProtocol.run_output]
      refine (hz x y hx1 hx2 ?_ ?_).symm
      · exact hy1
      · subst h1; exact hy2
    · set mid := (lo + hi) / 2
      have hlo_mid : lo < mid := by omega
      have hmid_hi : mid < hi := by omega
      have hle1 : mid - lo ≤ 2 ^ d := by
        have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
        omega
      have hle2 : hi - mid ≤ 2 ^ d := by
        have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
        omega
      obtain ⟨p₀, hp₀_depth, hp₀_run⟩ := ih lo mid hlo_mid (by omega) hle1
      obtain ⟨p₁, hp₁_depth, hp₁_run⟩ := ih mid hi hmid_hi hhi hle2
      have hmid_lt : colCuts ⟨mid, by omega⟩ < Fintype.card β := by
        have hlt : (⟨mid, by omega⟩ : Fin (m₂ + 1)) < ⟨m₂, Nat.lt_succ_self m₂⟩ := by
          simp [Fin.lt_def]; omega
        exact lt_of_lt_of_le (hSorted hlt) hLast
      let thresh : β := (orderIsoFin β).symm ⟨colCuts ⟨mid, by omega⟩, hmid_lt⟩
      refine ⟨.bob thresh p₀ p₁, ?_, ?_⟩
      · simp only [ComparisonProtocol.depth_bob]
        omega
      · intro x y hx1 hx2 hy1 hy2
        simp only [ComparisonProtocol.run_bob]
        by_cases hcmp : thresh ≤ y
        · simp only [hcmp, ↓reduceIte]
          have hle_mid : colCuts ⟨mid, by omega⟩ ≤ (orderIsoFin β y).1 := by
            have := (orderIsoFin β).monotone hcmp
            simpa [thresh, Fin.le_def] using this
          exact hp₁_run x y hx1 hx2 hle_mid hy2
        · simp only [hcmp, ↓reduceIte]
          have hlt_mid : (orderIsoFin β y).1 < colCuts ⟨mid, by omega⟩ := by
            have : ¬ ((orderIsoFin β thresh) ≤ orderIsoFin β y) := by
              rwa [(orderIsoFin β).le_iff_le]
            have hlt' : orderIsoFin β y < orderIsoFin β thresh := lt_of_not_ge this
            simpa [thresh, Fin.lt_def] using hlt'
          exact hp₀_run x y hx1 hx2 hy1 hlt_mid

omit [Fintype β] in
private lemma exists_alice_search_protocol {m₁ : ℕ} (f : α → β → γ)
    (rowCuts : Fin (m₁ + 1) → ℕ) (d₁ d₂ : ℕ)
    (hSorted : StrictMono rowCuts) (hLast : rowCuts ⟨m₁, Nat.lt_succ_self m₁⟩ ≤ Fintype.card α)
    (hSub : ∀ i : Fin m₁, ∃ p : ComparisonProtocol α β γ, p.depth ≤ d₂ ∧
      ∀ (x : α) (y : β),
        rowCuts i.castSucc ≤ (orderIsoFin α x).1 → (orderIsoFin α x).1 < rowCuts i.succ →
        p.run x y = f x y) :
    ∀ (lo hi : ℕ) (_hlo : lo < hi) (_hhi : hi ≤ m₁), hi - lo ≤ 2 ^ d₁ →
      ∃ p : ComparisonProtocol α β γ, p.depth ≤ d₁ + d₂ ∧
        ∀ (x : α) (y : β),
          rowCuts ⟨lo, by omega⟩ ≤ (orderIsoFin α x).1 →
          (orderIsoFin α x).1 < rowCuts ⟨hi, by omega⟩ →
          p.run x y = f x y := by
  induction d₁ with
  | zero =>
    intro lo hi hlo hhi hdiff
    have hEq : hi = lo + 1 := by
      simp only [pow_zero] at hdiff
      omega
    subst hEq
    obtain ⟨p, hpDepth, hpRun⟩ := hSub ⟨lo, by omega⟩
    refine ⟨p, by omega, fun x y hxlo hxhi => ?_⟩
    exact hpRun x y hxlo hxhi
  | succ d₁ ih =>
    intro lo hi hlo hhi hdiff
    by_cases hsmall : hi - lo ≤ 2 ^ d₁
    · obtain ⟨p, hpDepth, hpRun⟩ := ih lo hi hlo hhi hsmall
      exact ⟨p, by omega, hpRun⟩
    · set mid : ℕ := (lo + hi) / 2
      have hmid_lo : lo < mid := by omega
      have hmid_hi : mid < hi := by omega
      have h1 : mid - lo ≤ 2 ^ d₁ := by
        rw [Nat.pow_succ] at hdiff
        omega
      have h2 : hi - mid ≤ 2 ^ d₁ := by
        rw [Nat.pow_succ] at hdiff
        omega
      obtain ⟨pLo, hpLoDepth, hpLoRun⟩ := ih lo mid hmid_lo (by omega) h1
      obtain ⟨pHi, hpHiDepth, hpHiRun⟩ := ih mid hi hmid_hi hhi h2
      have hmid_lt_pow : rowCuts ⟨mid, by omega⟩ < Fintype.card α := by
        have hlt : (⟨mid, by omega⟩ : Fin (m₁ + 1)) < ⟨m₁, Nat.lt_succ_self m₁⟩ := by
          simp [Fin.lt_def]
          omega
        exact lt_of_lt_of_le (hSorted hlt) hLast
      let threshold : α := (orderIsoFin α).symm ⟨rowCuts ⟨mid, by omega⟩, hmid_lt_pow⟩
      refine ⟨ComparisonProtocol.alice threshold pLo pHi, ?_, ?_⟩
      · simp only [ComparisonProtocol.depth_alice]
        omega
      · intro x y hxlo hxhi
        simp only [ComparisonProtocol.run_alice]
        have hiff : threshold ≤ x ↔ rowCuts ⟨mid, by omega⟩ ≤ (orderIsoFin α x).1 := by
          rw [← (orderIsoFin α).le_iff_le]
          simp [threshold, Fin.le_def]
        by_cases hle : threshold ≤ x
        · simp only [hle, ↓reduceIte]
          exact hpHiRun x y (hiff.mp hle) hxhi
        · simp only [hle, ↓reduceIte]
          have hlt : (orderIsoFin α x).1 < rowCuts ⟨mid, by omega⟩ := by
            have := mt hiff.mpr hle
            omega
          exact hpLoRun x y hxlo hlt

/-- Any `f`-monochromatic geometric tiling `T` yields a comparison protocol of depth at most
`2 ⌈log₂ |T|⌉`. -/
theorem complexity_le_two_mul_clog_of_tiling [Nonempty α] [Nonempty β]
    {f : α → β → γ} {T : Finset (Finset (α × β))} (hT : IsGeomTiling f T) :
    ComparisonProtocol.complexity f ≤ 2 * Nat.clog 2 T.card := by
  obtain ⟨m₁, m₂, rowCuts, colCuts, hm₁_pos, hm₂_pos, hm₁_le, hm₂_le,
    hRowSorted, hColSorted, hRow0, hRowLast, hCol0, hColLast, hMono⟩ :=
    tiling_grid_blocks_mono hT
  have hT_clog : T.card ≤ 2 ^ Nat.clog 2 T.card := Nat.le_pow_clog (by decide) T.card
  have hSub : ∀ i : Fin m₁, ∃ p : ComparisonProtocol α β γ, p.depth ≤ Nat.clog 2 T.card ∧
      ∀ (x : α) (y : β),
        rowCuts i.castSucc ≤ (orderIsoFin α x).1 → (orderIsoFin α x).1 < rowCuts i.succ →
        p.run x y = f x y := by
    intro i
    obtain ⟨p, hp_depth, hp_run⟩ :=
      exists_bob_search_protocol f (rowCuts i.castSucc) (rowCuts i.succ) colCuts
        (Nat.clog 2 T.card) (hMono i) hColSorted hColLast.le 0 m₂ hm₂_pos le_rfl (by omega)
    refine ⟨p, hp_depth, fun x y hx_lo hx_hi => ?_⟩
    apply hp_run x y hx_lo hx_hi
    · change colCuts 0 ≤ (orderIsoFin β y).1
      rw [hCol0]
      exact Nat.zero_le _
    · rw [hColLast]
      exact (orderIsoFin β y).2
  obtain ⟨p, hp_depth, hp_run⟩ :=
    exists_alice_search_protocol f rowCuts (Nat.clog 2 T.card) (Nat.clog 2 T.card)
      hRowSorted hRowLast.le hSub 0 m₁ hm₁_pos le_rfl (by omega)
  have hp_computes : p.Computes f := by
    intro x y
    apply hp_run x y
    · change rowCuts 0 ≤ (orderIsoFin α x).1
      rw [hRow0]
      exact Nat.zero_le _
    · rw [hRowLast]
      exact (orderIsoFin α x).2
  exact Nat.sInf_le ⟨p, hp_computes, by omega⟩

/-- **Tight geometric tiling upper bound**: `C^comp(f) ≤ 2 ⌈log₂ χ^geom(f)⌉`. -/
theorem complexity_le_two_mul_clog_geomTilingNumber [Nonempty α] [Nonempty β] (f : α → β → γ) :
    ComparisonProtocol.complexity f ≤ 2 * Nat.clog 2 (geomTilingNumber f) := by
  obtain ⟨T₀, hT₀⟩ := exists_geomTiling f
  have hne : {k : ℕ | ∃ T, IsGeomTiling f T ∧ T.card = k}.Nonempty := ⟨T₀.card, T₀, hT₀, rfl⟩
  obtain ⟨T, hT, hcard⟩ := Nat.sInf_mem hne
  rw [geomTilingNumber, ← hcard]
  exact complexity_le_two_mul_clog_of_tiling hT

/-- **Two-sided logarithmic characterization**:
`log₂ χ^geom(f) ≤ C^comp(f) ≤ 4 log₂ χ^geom(f)`. -/
theorem complexity_theta_log_geomTilingNumber [Nonempty α] [Nonempty β] (f : α → β → γ) :
    Real.logb 2 (geomTilingNumber f : ℝ) ≤ (ComparisonProtocol.complexity f : ℝ) ∧
      (ComparisonProtocol.complexity f : ℝ) ≤ 4 * Real.logb 2 (geomTilingNumber f : ℝ) := by
  refine ⟨real_logb_geomTilingNumber_le_complexity f, ?_⟩
  have h_ub : (ComparisonProtocol.complexity f : ℝ) ≤
      2 * (Nat.clog 2 (geomTilingNumber f) : ℝ) := by
    exact_mod_cast complexity_le_two_mul_clog_geomTilingNumber f
  refine h_ub.trans ?_
  set m := geomTilingNumber f
  have h_clog : (Nat.clog 2 m : ℝ) ≤ 2 * Real.logb 2 (m : ℝ) := by
    rcases le_or_gt m 1 with hm | hm
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with hm0 | hm1
      · simp [hm0]
      · simp [hm1]
    · have hk_pos : 0 < Nat.clog 2 m := by
        by_contra h0
        have hk0 : Nat.clog 2 m = 0 := by omega
        have : m ≤ 2 ^ 0 := (Nat.clog_le_iff_le_pow (by decide)).mp hk0.le
        omega
      have h_pow_lt : 2 ^ (Nat.clog 2 m - 1) < m := by
        by_contra hle
        push Not at hle
        have : Nat.clog 2 m ≤ Nat.clog 2 m - 1 :=
          (Nat.clog_le_iff_le_pow (by decide)).mpr hle
        omega
      have h_real_lt : (2 : ℝ) ^ (Nat.clog 2 m - 1) < (m : ℝ) := by
        exact_mod_cast h_pow_lt
      have h_log_lt : ((Nat.clog 2 m - 1 : ℕ) : ℝ) < Real.logb 2 (m : ℝ) := by
        have h1 : Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 m - 1)) < Real.logb 2 (m : ℝ) :=
          Real.logb_lt_logb (by norm_num) (by positivity) h_real_lt
        rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_pos) with hk1 | hk1
      · rw [← hk1]
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have h1 : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
          have := (Real.logb_le_logb (b := 2) (by norm_num) (by norm_num) (by positivity)).mpr hm2
          rwa [Real.logb_self_eq_one (by norm_num)] at this
        norm_num
        linarith
      · have hk2 : (Nat.clog 2 m : ℝ) ≤ 2 * ((Nat.clog 2 m - 1 : ℕ) : ℝ) := by
          have : Nat.clog 2 m ≤ 2 * (Nat.clog 2 m - 1) := by omega
          exact_mod_cast this
        linarith
  linarith

end UpperBound

/-! ### Region decomposition and XOR product formula -/

section Structural

variable {α β γ : Type*} [LinearOrder α] [LinearOrder β] [Fintype α] [Fintype β]

/-- **Region decomposition of `χ^geom(f)`**: for any finite output alphabet `γ`, the geometric
tiling number decomposes as the sum of the geometric tiling numbers of the level sets `f⁻¹(z)`.
-/
theorem geomTilingNumber_eq_sum_regionGeomTilingNumber [Fintype γ] (f : α → β → γ) :
    geomTilingNumber f = ∑ z : γ, regionGeomTilingNumber f z := by
  classical
  let S (z : γ) : Finset (α × β) := Finset.univ.filter (fun p : α × β => f p.1 p.2 = z)
  have hSne : ∀ z : γ, {k : ℕ | ∃ T, IsGeomTilingOn (S z) T ∧ T.card = k}.Nonempty := fun z => by
    obtain ⟨T, hT⟩ := exists_geomTilingOn (S z)
    exact ⟨T.card, T, hT, rfl⟩
  have hmin : ∀ z : γ, ∃ T, IsGeomTilingOn (S z) T ∧ T.card = regionGeomTilingNumber f z :=
    fun z => by
      obtain ⟨T, hT, hcard⟩ := Nat.sInf_mem (hSne z)
      refine ⟨T, hT, ?_⟩
      rw [hcard]
      simp only [regionGeomTilingNumber, S]
  choose Tz hTz hTz_card using hmin
  let U : Finset (Finset (α × β)) := (Finset.univ : Finset γ).biUnion Tz
  have hUnion : IsGeomTiling f U := by
    refine ⟨?_, ?_, ?_⟩
    · intro R hR
      obtain ⟨z, _, hRz⟩ := Finset.mem_biUnion.mp hR
      refine ⟨(hTz z).1 R hRz, z, fun p hp => ?_⟩
      have hpS : p ∈ S z := (hTz z).2.2 ▸ Finset.mem_biUnion.mpr ⟨R, hRz, hp⟩
      exact (Finset.mem_filter.mp hpS).2
    · intro R₁ hR₁ R₂ hR₂ hne
      obtain ⟨z₁, _, hR₁z⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hR₁)
      obtain ⟨z₂, _, hR₂z⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hR₂)
      by_cases hz : z₁ = z₂
      · subst hz
        exact (hTz z₁).2.1 hR₁z hR₂z hne
      · simp only [Function.onFun, id, Finset.disjoint_left]
        intro p hp₁ hp₂
        have hpS₁ : p ∈ S z₁ := (hTz z₁).2.2 ▸ Finset.mem_biUnion.mpr ⟨R₁, hR₁z, hp₁⟩
        have hpS₂ : p ∈ S z₂ := (hTz z₂).2.2 ▸ Finset.mem_biUnion.mpr ⟨R₂, hR₂z, hp₂⟩
        have hf₁ := (Finset.mem_filter.mp hpS₁).2
        have hf₂ := (Finset.mem_filter.mp hpS₂).2
        exact hz (hf₁.symm.trans hf₂)
    · ext p
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      have hpS : p ∈ (Tz (f p.1 p.2)).biUnion id :=
        (hTz (f p.1 p.2)).2.2.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩
      obtain ⟨R, hR, hpR⟩ := Finset.mem_biUnion.mp hpS
      exact ⟨R, Finset.mem_biUnion.mpr ⟨f p.1 p.2, Finset.mem_univ _, hR⟩, hpR⟩
  have hle : geomTilingNumber f ≤ ∑ z : γ, regionGeomTilingNumber f z := by
    calc geomTilingNumber f
        ≤ U.card := Nat.sInf_le ⟨U, hUnion, rfl⟩
      _ ≤ ∑ z : γ, (Tz z).card := Finset.card_biUnion_le
      _ = ∑ z : γ, regionGeomTilingNumber f z := by simp [hTz_card]
  have hge : ∑ z : γ, regionGeomTilingNumber f z ≤ geomTilingNumber f := by
    have hne : {k : ℕ | ∃ T, IsGeomTiling f T ∧ T.card = k}.Nonempty :=
      ⟨U.card, U, hUnion, rfl⟩
    obtain ⟨T, hT, hT_card⟩ := Nat.sInf_mem hne
    let Uz (z : γ) := T.filter (fun R => R.Nonempty ∧ ∀ p ∈ R, f p.1 p.2 = z)
    have hUz : ∀ z : γ, IsGeomTilingOn (S z) (Uz z) := fun z => by
      refine ⟨?_, ?_, ?_⟩
      · intro R hR
        exact (hT.1 R (Finset.mem_filter.mp hR).1).1
      · intro R₁ hR₁ R₂ hR₂ hne
        exact hT.2.1 (Finset.mem_filter.mp (Finset.mem_coe.mp hR₁)).1
          (Finset.mem_filter.mp (Finset.mem_coe.mp hR₂)).1 hne
      · ext p
        simp only [Finset.mem_biUnion, Finset.mem_filter, S, Finset.mem_univ, true_and, Uz]
        constructor
        · rintro ⟨R, ⟨_, _, hRf⟩, hpR⟩
          exact hRf p hpR
        · intro hpf
          have hpU : p ∈ T.biUnion id := hT.2.2 ▸ Finset.mem_univ p
          obtain ⟨R, hRT, hpR⟩ := Finset.mem_biUnion.mp hpU
          obtain ⟨w, hw⟩ := (hT.1 R hRT).2
          have hwz : w = z := (hw p hpR).symm.trans hpf
          refine ⟨R, ⟨hRT, ⟨p, hpR⟩, fun q hq => ?_⟩, hpR⟩
          rw [hw q hq, hwz]
    have hdisj : ((Finset.univ : Finset γ) : Set γ).PairwiseDisjoint Uz := by
      intro z₁ _ z₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro R hR₁ hR₂
      obtain ⟨⟨p, hp⟩, hRf₁⟩ := (Finset.mem_filter.mp hR₁).2
      obtain ⟨_, hRf₂⟩ := (Finset.mem_filter.mp hR₂).2
      exact hne ((hRf₁ p hp).symm.trans (hRf₂ p hp))
    have hsub : (Finset.univ : Finset γ).biUnion Uz ⊆ T := by
      intro R hR
      obtain ⟨z, _, hRz⟩ := Finset.mem_biUnion.mp hR
      exact (Finset.mem_filter.mp hRz).1
    have hle_each : ∀ z : γ, regionGeomTilingNumber f z ≤ (Uz z).card := fun z => by
      refine Nat.sInf_le ⟨Uz z, ?_, rfl⟩
      convert hUz z using 1
    calc ∑ z : γ, regionGeomTilingNumber f z
        ≤ ∑ z : γ, (Uz z).card := Finset.sum_le_sum fun z _ => hle_each z
      _ = ((Finset.univ : Finset γ).biUnion Uz).card := (Finset.card_biUnion hdisj).symm
      _ ≤ T.card := Finset.card_le_card hsub
      _ = geomTilingNumber f := hT_card
  exact le_antisymm hle hge

/-- For Boolean functions, `χ^geom(f)` splits into the minimum geometric tilings of the `false`
and `true` regions. -/
theorem geomTilingNumber_bool_eq_add (f : α → β → Bool) :
    geomTilingNumber f = regionGeomTilingNumber f false + regionGeomTilingNumber f true := by
  rw [geomTilingNumber_eq_sum_regionGeomTilingNumber f]
  simp [add_comm]

private lemma xor_cancel_right (a b c : Bool) (h : xor a c = xor b c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma xor_cancel_left (a b c : Bool) (h : xor a b = xor a c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- **XOR product formula for geometric tilings**: for Boolean functions `u : α → Bool` and
`v : β → Bool` on nonempty finite linear orders, `χ^geom(u(x) ⊕ v(y)) = μ(u) · μ(v)`. -/
theorem geomTilingNumber_xor_eq [Nonempty α] [Nonempty β] (u : α → Bool) (v : β → Bool) :
    geomTilingNumber (fun x y => xor (u x) (v y)) = numBlocks u * numBlocks v := by
  let f : α → β → Bool := fun x y => xor (u x) (v y)
  change geomTilingNumber f = numBlocks u * numBlocks v
  apply le_antisymm
  · let A (a : ℕ) : Finset α := Finset.univ.filter (fun x => blockIdx u x = a)
    let B (b : ℕ) : Finset β := Finset.univ.filter (fun y => blockIdx v y = b)
    let R (p : ℕ × ℕ) : Finset (α × β) := A p.1 ×ˢ B p.2
    let idxSet : Finset (ℕ × ℕ) := Finset.range (numBlocks u) ×ˢ Finset.range (numBlocks v)
    let T : Finset (Finset (α × β)) := idxSet.image R
    have hT : IsGeomTiling f T := by
      refine ⟨?_, ?_, ?_⟩
      · intro S hS
        rw [Finset.mem_image] at hS
        obtain ⟨⟨a, b⟩, _, rfl⟩ := hS
        refine ⟨⟨A a, B b, ?_, ?_, rfl⟩, ?_⟩
        · rw [Set.ordConnected_iff]
          intro x hx y hy _ z hz
          simp only [Finset.mem_coe, A, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
          have h1 : blockIdx u x ≤ blockIdx u z := blockIdx_mono u hz.1
          have h2 : blockIdx u z ≤ blockIdx u y := blockIdx_mono u hz.2
          omega
        · rw [Set.ordConnected_iff]
          intro x hx y hy _ z hz
          simp only [Finset.mem_coe, B, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
          have h1 : blockIdx v x ≤ blockIdx v z := blockIdx_mono v hz.1
          have h2 : blockIdx v z ≤ blockIdx v y := blockIdx_mono v hz.2
          omega
        · by_cases hne : (A a ×ˢ B b).Nonempty
          · obtain ⟨⟨x0, y0⟩, hxy0⟩ := hne
            simp only [Finset.mem_product, A, B, Finset.mem_filter, Finset.mem_univ,
              true_and] at hxy0
            refine ⟨f x0 y0, ?_⟩
            intro ⟨x, y⟩ hxy
            simp only [R, Finset.mem_product, A, B, Finset.mem_filter, Finset.mem_univ,
              true_and] at hxy
            have hux : u x = u x0 := eq_of_blockIdx_eq u (hxy.1.trans hxy0.1.symm)
            have hvy : v y = v y0 := eq_of_blockIdx_eq v (hxy.2.trans hxy0.2.symm)
            simp only [f, hux, hvy]
          · refine ⟨false, ?_⟩
            intro p hp
            exact False.elim (hne ⟨p, hp⟩)
      · intro S1 hS1 S2 hS2 hne
        rw [Finset.mem_coe, Finset.mem_image] at hS1 hS2
        obtain ⟨p1, _, rfl⟩ := hS1
        obtain ⟨p2, _, rfl⟩ := hS2
        rw [Function.onFun, id, id, Finset.disjoint_left]
        intro ⟨x, y⟩ h1 h2
        simp only [R, Finset.mem_product, A, B, Finset.mem_filter, Finset.mem_univ,
          true_and] at h1 h2
        apply hne
        have hp : p1 = p2 := Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
        rw [hp]
      · ext ⟨x, y⟩
        simp only [Finset.mem_biUnion, id, Finset.mem_univ, iff_true]
        refine ⟨R (blockIdx u x, blockIdx v y), ?_, ?_⟩
        · rw [Finset.mem_image]
          refine ⟨(blockIdx u x, blockIdx v y), ?_, rfl⟩
          simp only [idxSet, Finset.mem_product, Finset.mem_range]
          exact ⟨blockIdx_lt u x, blockIdx_lt v y⟩
        · simp only [R, Finset.mem_product, A, B, Finset.mem_filter, Finset.mem_univ, true_and]
    have hcard : T.card ≤ numBlocks u * numBlocks v := by
      calc T.card ≤ idxSet.card := Finset.card_image_le
        _ = numBlocks u * numBlocks v := by
          simp only [idxSet, Finset.card_product, Finset.card_range]
    have hmem : T.card ∈ {k : ℕ | ∃ T, IsGeomTiling f T ∧ T.card = k} := ⟨T, hT, rfl⟩
    exact (Nat.sInf_le hmem).trans hcard
  · apply le_csInf
    · obtain ⟨T, hT⟩ := exists_geomTiling f
      exact ⟨T.card, T, hT, rfl⟩
    · rintro k ⟨T, hT, rfl⟩
      classical
      let idxSet : Finset (ℕ × ℕ) := Finset.range (numBlocks u) ×ˢ Finset.range (numBlocks v)
      let repU (a : ℕ) : α :=
        if h : a < numBlocks u then Classical.choose (exists_blockIdx_eq u a h)
        else Classical.arbitrary α
      let repV (b : ℕ) : β :=
        if h : b < numBlocks v then Classical.choose (exists_blockIdx_eq v b h)
        else Classical.arbitrary β
      have hrepU : ∀ a, a < numBlocks u → blockIdx u (repU a) = a := by
        intro a ha
        simp only [repU, dite_eq_left ha]
        exact Classical.choose_spec (exists_blockIdx_eq u a ha)
      have hrepV : ∀ b, b < numBlocks v → blockIdx v (repV b) = b := by
        intro b hb
        simp only [repV, dite_eq_left hb]
        exact Classical.choose_spec (exists_blockIdx_eq v b hb)
      let rectOf (p : ℕ × ℕ) : Finset (α × β) :=
        if h : ∃ R ∈ T, (repU p.1, repV p.2) ∈ R then Classical.choose h else ∅
      have hmaps : Set.MapsTo rectOf (idxSet : Set (ℕ × ℕ)) (T : Set (Finset (α × β))) := by
        intro p _
        have huniv : (repU p.1, repV p.2) ∈ T.biUnion id := by
          rw [hT.2.2]
          exact Finset.mem_univ _
        rw [Finset.mem_biUnion] at huniv
        have hex : ∃ R ∈ T, (repU p.1, repV p.2) ∈ R := huniv
        simp only [rectOf, dite_eq_left hex]
        exact (Classical.choose_spec hex).1
      have hmem_rectOf : ∀ p, (repU p.1, repV p.2) ∈ rectOf p := by
        intro p
        have huniv : (repU p.1, repV p.2) ∈ T.biUnion id := by
          rw [hT.2.2]
          exact Finset.mem_univ _
        rw [Finset.mem_biUnion] at huniv
        have hex : ∃ R ∈ T, (repU p.1, repV p.2) ∈ R := huniv
        simp only [rectOf, dite_eq_left hex]
        exact (Classical.choose_spec hex).2
      have hinj : Set.InjOn rectOf (idxSet : Set (ℕ × ℕ)) := by
        intro p1 hp1 p2 hp2 heq
        have hR : rectOf p1 ∈ T := hmaps hp1
        simp only [Finset.mem_coe, idxSet, Finset.mem_product, Finset.mem_range] at hp1 hp2
        have hp1_mem : (repU p1.1, repV p1.2) ∈ rectOf p1 := hmem_rectOf p1
        have hp2_mem : (repU p2.1, repV p2.2) ∈ rectOf p1 := by
          rw [heq]; exact hmem_rectOf p2
        obtain ⟨⟨A, B, hA, hB, hAB⟩, ⟨z, hz⟩⟩ := hT.1 (rectOf p1) hR
        rw [hAB] at hp1_mem hp2_mem
        simp only [Finset.mem_product] at hp1_mem hp2_mem
        have hu_const : ∀ x ∈ A, u x = u (repU p1.1) := by
          intro x hx
          have h1 : f x (repV p1.2) = z := hz (x, repV p1.2) (by
            rw [hAB]; exact Finset.mem_product.mpr ⟨hx, hp1_mem.2⟩)
          have h2 : f (repU p1.1) (repV p1.2) = z := hz (repU p1.1, repV p1.2) (by
            rw [hAB]; exact Finset.mem_product.mpr ⟨hp1_mem.1, hp1_mem.2⟩)
          exact xor_cancel_right _ _ _ (h1.trans h2.symm)
        have hv_const : ∀ y ∈ B, v y = v (repV p1.2) := by
          intro y hy
          have h1 : f (repU p1.1) y = z := hz (repU p1.1, y) (by
            rw [hAB]; exact Finset.mem_product.mpr ⟨hp1_mem.1, hy⟩)
          have h2 : f (repU p1.1) (repV p1.2) = z := hz (repU p1.1, repV p1.2) (by
            rw [hAB]; exact Finset.mem_product.mpr ⟨hp1_mem.1, hp1_mem.2⟩)
          exact xor_cancel_left _ _ _ (h1.trans h2.symm)
        have hu_blk : blockIdx u (repU p1.1) = blockIdx u (repU p2.1) := by
          rcases le_total (repU p1.1) (repU p2.1) with hle | hle
          · apply blockIdx_eq_of_const_le u hle
            intro w hw1 hw2
            exact hu_const w (hA.out hp1_mem.1 hp2_mem.1 ⟨hw1, hw2⟩)
          · symm
            apply blockIdx_eq_of_const_le u hle
            intro w hw1 hw2
            exact (hu_const w (hA.out hp2_mem.1 hp1_mem.1 ⟨hw1, hw2⟩)).trans
              (hu_const _ hp2_mem.1).symm
        have hv_blk : blockIdx v (repV p1.2) = blockIdx v (repV p2.2) := by
          rcases le_total (repV p1.2) (repV p2.2) with hle | hle
          · apply blockIdx_eq_of_const_le v hle
            intro w hw1 hw2
            exact hv_const w (hB.out hp1_mem.2 hp2_mem.2 ⟨hw1, hw2⟩)
          · symm
            apply blockIdx_eq_of_const_le v hle
            intro w hw1 hw2
            exact (hv_const w (hB.out hp2_mem.2 hp1_mem.2 ⟨hw1, hw2⟩)).trans
              (hv_const _ hp2_mem.2).symm
        rw [hrepU p1.1 hp1.1, hrepU p2.1 hp2.1] at hu_blk
        rw [hrepV p1.2 hp1.2, hrepV p2.2 hp2.2] at hv_blk
        exact Prod.ext hu_blk hv_blk
      calc numBlocks u * numBlocks v
          = idxSet.card := by simp only [idxSet, Finset.card_product, Finset.card_range]
        _ ≤ T.card := Finset.card_le_card_of_injOn rectOf hmaps hinj

end Structural

end CslibFrontier.Computability.Communication.GeometricTiling
