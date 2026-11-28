/-
Copyright (c) 2026 Cslib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib Contributors
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Boolean.Complexity
public import CslibFrontier.Computability.Circuit.Boolean.Encoding.Certificate
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Computability.Complexity.Classes.TFNP
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.Completeness
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.Principles
public import CslibFrontier.Computability.MCSP.Basic
public import CslibFrontier.Computability.MCSP.NP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Enumeration
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Foundations.Data.BitString.List.Dot
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity
public import CslibFrontier.Init
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.GetD

/-!
# Range Avoidance, Weak Pigeonhole Classes (`PEP`, `PWPP`, `APEPP`), and Explicit Constructions

This module formalizes the Range Avoidance problem (`Avoid`), the empty and weak pigeonhole total
search complexity classes (`PEP`, `PWPP`, and `APEPP`), their relationships to `PPP` and `TFNP`,
stretch amplification for the empty pigeonhole principle, and polynomial-time search reductions from
explicit construction problems—high-circuit-complexity Boolean truth tables and rigid matrices over
`ZMod 2`—to `Avoid`.

## Mathematical Overview

1. **Finite Pigeonhole Totality and Abundance on Boolean Cubes.**
   For any length-expanding function `f : (Fin n → Bool) → (Fin m → Bool)` with `n < m`, the image
   of `f` contains at most `2 ^ n` strings, leaving at least `2 ^ m - 2 ^ n ≥ 2 ^ (m - 1)` strings
   outside `Set.range f` (`two_pow_sub_le_card_avoidsRange`, `two_pow_pred_le_card_avoidsRange`,
   `exists_avoidsRange`). In particular, every length-expanding De Morgan circuit has an output
   string outside its range (`exists_circuit_avoidsRange`), and no pair of maps
   `g : (Fin n → Bool) → (Fin m → Bool)` and `f : (Fin m → Bool) → (Fin n → Bool)` with `n < m`
   satisfies `g (f y) = y` for all `y` (`exists_empty`).

2. **Combinatorial Search Relations and Weak Pigeonhole Classes.**
   Extending the `TFNP` framework of `Cslib.Complexity`:
   * `avoidRel n m G`: given a length-expanding family `G` from `n a` bits to `m a` bits
     (`n a < m a`), find an `m a`-bit string outside the image of `G (a, ·)`.
   * `weakPigeonRel m F`: given a compressing family `F` from `m a` bits to `n a` bits
     (`n a < m a`), find two distinct `m a`-bit strings on which `F` collides.
   * `emptyRel m G F`: given `G` (`n a → m a`) and `F` (`m a → n a`) with `n a < m a`, find an
     `m a`-bit string `y` witnessing `G (a, F (a, y)) ≠ y`.
   The corresponding complexity classes `PEP`, `PWPP`, and `APEPP` are defined by polynomial-time
   search reductions (`SearchReducible`) to uniform polynomial-time families, yielding the hierarchy
   `PEP ⊆ PWPP ⊆ PPP ⊆ TFNP`, `PEP ⊆ APEPP`, and `APEPP ∩ FNP ⊆ TFNP`.

3. **Canonical Circuit Problems, Completeness, and Stretch Equivalence.**
   The circuit-presented search problems `Avoid` (on `AvoidInstance`) and `Empty` (on
   `EmptyInstance`) are search-complete for `APEPP` and `PEP` respectively (`Avoid_searchComplete`,
   `Empty_searchComplete`), and `Empty` search-reduces to `Avoid` (`Empty_searchReducible_Avoid`).
   For `emptyRel`, arbitrary stretch `m a > n a` reduces to single-bit stretch `n a + 1` by output
   truncation (`emptyRel_searchReducible_succ`), and single-bit stretch reduces to arbitrary
   polynomial-time unary stretch `n a + (t a + 1)` by sequential iteration and reverse witness
   extraction (`emptyRel_succ_searchReducible_stretch`).

4. **Explicit Construction Reductions to `Avoid`.**
   * **Hard truth tables (`HardTruthTable`)**: given `1 ^ (2 ^ k)` and a gate threshold `s` with
     `certLength k s < 2 ^ k`, find a `2 ^ k`-bit truth table whose Boolean function has De Morgan
     circuit complexity strictly exceeding `s`. Evaluating circuit certificates over all `2 ^ k`
     inputs yields a polynomial-time length-expanding generator whose non-images are hard truth
     tables (`HardTruthTable_mem_APEPP`, `HardTruthTable_searchReducible_Avoid`). The family
     `s = 2 ^ (k / 2) / 4` satisfies the parameter bound for every `k ≥ 10`.
   * **Rigid matrices (`RigidMatrix`)**: given `(n, r, t)` in unary with
     `2 * n * r + 2 * t * (Nat.log 2 n + 1) < n * n`, find an `n × n` matrix over `ZMod 2` whose
     rigidity at target rank `r` strictly exceeds `t`. Combining rank factorization `B = U * V` with
     sparse perturbation lists yields a polynomial-time length-expanding generator whose non-images
     are rigid matrices (`RigidMatrix_mem_APEPP`, `RigidMatrix_searchReducible_Avoid`). The linear-
     rank family `r = n / 4`, `t = n ^ 2 / (5 * (Nat.log 2 n + 1))` satisfies the bound for every
     `n ≥ 1`.

## Main definitions

* `Cslib.Complexity.AvoidsRange`: predicate that a bit string lies outside the range of a map.
* `Cslib.Complexity.MapsWidth`, `Cslib.Complexity.avoidRel`, `Cslib.Complexity.weakPigeonRel`,
  `Cslib.Complexity.emptyRel`: uniform search relations for range avoidance, weak pigeonhole
  collisions, and empty pigeonhole retractions.
* `Cslib.Complexity.PEP`, `Cslib.Complexity.PWPP`, `Cslib.Complexity.APEPP`: weak and empty
  pigeonhole total search classes.
* `Cslib.Complexity.AvoidInstance`, `Cslib.Complexity.encAvoidInstance`, `Cslib.Complexity.Avoid`,
  `Cslib.Complexity.EmptyInstance`, `Cslib.Complexity.encEmptyInstance`, `Cslib.Complexity.Empty`:
  canonical circuit-presented search problems.
* `Cslib.Complexity.HardTruthTableInstance`, `Cslib.Complexity.encHardTruthTable`,
  `Cslib.Complexity.HardTruthTable`: explicit hard truth table search problem.
* `Cslib.Complexity.RigidMatrixInstance`, `Cslib.Complexity.encRigidMatrix`,
  `Cslib.Complexity.RigidMatrix`: explicit rigid matrix search problem over `ZMod 2`.

## Main results

* `Cslib.Complexity.two_pow_sub_le_card_avoidsRange`,
  `Cslib.Complexity.two_pow_pred_le_card_avoidsRange`, `Cslib.Complexity.exists_avoidsRange`,
  `Cslib.Complexity.exists_circuit_avoidsRange`: quantitative pigeonhole totality for range
  avoidance.
* `Cslib.Complexity.PEP_subset_PWPP`, `Cslib.Complexity.PWPP_subset_PPP`,
  `Cslib.Complexity.PEP_subset_PPP`, `Cslib.Complexity.PEP_subset_TFNP`,
  `Cslib.Complexity.PWPP_subset_TFNP`, `Cslib.Complexity.PEP_subset_APEPP`,
  `Cslib.Complexity.APEPP_inter_FNP_subset_TFNP`: complexity class inclusions.
* `Cslib.Complexity.Avoid_searchComplete`, `Cslib.Complexity.Empty_searchComplete`,
  `Cslib.Complexity.Empty_searchReducible_Avoid`: completeness of `Avoid` and `Empty`.
* `Cslib.Complexity.emptyRel_searchReducible_succ`,
  `Cslib.Complexity.emptyRel_succ_searchReducible_stretch`: stretch equivalence for `Empty`.
* `Cslib.Complexity.HardTruthTable_mem_APEPP`,
  `Cslib.Complexity.HardTruthTable_searchReducible_Avoid`: reduction of explicit hard truth tables
  to `Avoid`.
* `Cslib.Complexity.RigidMatrix_mem_APEPP`,
  `Cslib.Complexity.RigidMatrix_searchReducible_Avoid`: reduction of explicit rigid matrices over
  `ZMod 2` to `Avoid`.
-/

@[expose] public section

namespace Cslib.Complexity

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### : Finite pigeonhole totality and abundance on Boolean cubes -/

section BooleanCube

/-- A bit string `y : Fin m → Bool` avoids the range of `f : (Fin n → Bool) → (Fin m → Bool)`
when `y ∉ Set.range f`. -/
def AvoidsRange {n m : ℕ} (f : (Fin n → Bool) → (Fin m → Bool)) (y : Fin m → Bool) : Prop :=
  y ∉ Set.range f

/-- `y` avoids the range of `f` if and only if no input maps to `y`. -/
theorem avoidsRange_iff {n m : ℕ} {f : (Fin n → Bool) → (Fin m → Bool)} {y : Fin m → Bool} :
    AvoidsRange f y ↔ ∀ x : Fin n → Bool, f x ≠ y := by
  simp [AvoidsRange, Set.mem_range]

/-- The image of a map from `n`-bit strings has cardinality at most `2 ^ n`. -/
theorem card_image_le_two_pow {n m : ℕ} (f : (Fin n → Bool) → (Fin m → Bool)) :
    (Finset.univ.image f).card ≤ 2 ^ n := by
  calc (Finset.univ.image f).card
      ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_image_le
    _ = 2 ^ n := by simp

/-- **Quantitative pigeonhole lower bound for Range Avoidance.** For any map
`f : (Fin n → Bool) → (Fin m → Bool)`, at least `2 ^ m - 2 ^ n` strings of length `m` lie outside
the range of `f`. -/
theorem two_pow_sub_le_card_avoidsRange {n m : ℕ} (f : (Fin n → Bool) → (Fin m → Bool)) :
    2 ^ m - 2 ^ n ≤
      (Finset.univ.filter fun y : Fin m → Bool => ∀ x : Fin n → Bool, f x ≠ y).card := by
  have hcompl :
      (Finset.univ.filter fun y : Fin m → Bool => ∀ x : Fin n → Bool, f x ≠ y) =
        (Finset.univ.image f)ᶜ := by
    ext y
    simp
  rw [hcompl, Finset.card_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact Nat.sub_le_sub_left (card_image_le_two_pow f) (2 ^ m)

/-- **Abundance of range-avoiding strings.** Whenever `n < m`, at least `2 ^ (m - 1)` strings
(at least half of `{0, 1} ^ m`) lie outside the range of `f : (Fin n → Bool) → (Fin m → Bool)`. -/
theorem two_pow_pred_le_card_avoidsRange {n m : ℕ} (hnm : n < m)
    (f : (Fin n → Bool) → (Fin m → Bool)) :
    2 ^ (m - 1) ≤
      (Finset.univ.filter fun y : Fin m → Bool => ∀ x : Fin n → Bool, f x ≠ y).card := by
  have h1 : 2 ^ n ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 ^ (m - 1) + 2 ^ (m - 1) = 2 ^ m := by
    have hm : m = (m - 1) + 1 := by omega
    conv_rhs => rw [hm, pow_succ, Nat.mul_two]
  have h3 := two_pow_sub_le_card_avoidsRange f
  omega

/-- **Finite pigeonhole totality for Range Avoidance.** Every length-expanding map
`f : (Fin n → Bool) → (Fin m → Bool)` with `n < m` misses at least one string in `Fin m → Bool`. -/
theorem exists_avoidsRange {n m : ℕ} (hnm : n < m) (f : (Fin n → Bool) → (Fin m → Bool)) :
    ∃ y : Fin m → Bool, AvoidsRange f y := by
  have hpos :
      0 < (Finset.univ.filter fun y : Fin m → Bool => ∀ x : Fin n → Bool, f x ≠ y).card :=
    lt_of_lt_of_le (Nat.pow_pos (by omega)) (two_pow_pred_le_card_avoidsRange hnm f)
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  exact ⟨y, avoidsRange_iff.mpr (Finset.mem_filter.mp hy).2⟩

/-- Every length-expanding De Morgan circuit `c : Circuit signature n m` with `n < m` has an
`m`-bit output string outside its range. -/
theorem exists_circuit_avoidsRange {n m : ℕ} (hnm : n < m) (c : Circuit signature n m) :
    ∃ y : Fin m → Bool, AvoidsRange (c.eval interpretation) y :=
  exists_avoidsRange hnm (c.eval interpretation)

/-- **Output truncation for Range Avoidance.** If `k ≤ m` and `y : Fin k → Bool` avoids the first
`k` outputs of `f : (Fin n → Bool) → (Fin m → Bool)`, then any extension `z : Fin m → Bool`
agreeing with `y` on the first `k` coordinates avoids `f`. -/
theorem avoidsRange_of_prefix {n k m : ℕ} (hkm : k ≤ m)
    {f : (Fin n → Bool) → (Fin m → Bool)} {y : Fin k → Bool} {z : Fin m → Bool}
    (hprefix : ∀ i : Fin k, z (Fin.castLE hkm i) = y i)
    (hy : AvoidsRange (fun x => fun i : Fin k => f x (Fin.castLE hkm i)) y) :
    AvoidsRange f z := by
  rw [avoidsRange_iff] at hy ⊢
  intro x hfx
  apply hy x
  funext i
  rw [← hprefix i, ← hfx]

/-- Every range-avoiding string `y` for `g` witnesses non-retraction `g (f y) ≠ y` for any
candidate inverse `f`. -/
theorem avoidsRange_imp_ne_comp {n m : ℕ} {g : (Fin n → Bool) → (Fin m → Bool)}
    {f : (Fin m → Bool) → (Fin n → Bool)} {y : Fin m → Bool} (hy : AvoidsRange g y) :
    g (f y) ≠ y :=
  avoidsRange_iff.mp hy (f y)

/-- **Quantitative empty pigeonhole bound.** For any `g : (Fin n → Bool) → (Fin m → Bool)` and
`f : (Fin m → Bool) → (Fin n → Bool)`, at least `2 ^ m - 2 ^ n` strings satisfy `g (f y) ≠ y`. -/
theorem two_pow_sub_le_card_empty {n m : ℕ} (g : (Fin n → Bool) → (Fin m → Bool))
    (f : (Fin m → Bool) → (Fin n → Bool)) :
    2 ^ m - 2 ^ n ≤ (Finset.univ.filter fun y : Fin m → Bool => g (f y) ≠ y).card := by
  refine (two_pow_sub_le_card_avoidsRange g).trans (Finset.card_le_card ?_)
  intro y hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  exact hy (f y)

/-- **Finite empty pigeonhole principle.** Whenever `n < m`, no map
`f : (Fin m → Bool) → (Fin n → Bool)` is a right inverse of
`g : (Fin n → Bool) → (Fin m → Bool)`. -/
theorem exists_empty {n m : ℕ} (hnm : n < m) (g : (Fin n → Bool) → (Fin m → Bool))
    (f : (Fin m → Bool) → (Fin n → Bool)) :
    ∃ y : Fin m → Bool, g (f y) ≠ y := by
  obtain ⟨y, hy⟩ := exists_avoidsRange hnm g
  exact ⟨y, avoidsRange_imp_ne_comp hy⟩

end BooleanCube

/-! ### : Width-mapping families and total search relations -/

section SearchRelations

variable {α : Type}

/-- `F` maps bit strings of width `n a` to bit strings of width `m a` on every instance `a`. -/
def MapsWidth (n m : α → ℕ) (F : α × List Bool → List Bool) : Prop :=
  ∀ a u, u.length = n a → (F (a, u)).length = m a

/-- The **Range Avoidance** search relation for a family `G`: on instance `a`, a solution is an
`m a`-bit string `y` not equal to `G (a, x)` for any `n a`-bit string `x`. -/
def avoidRel (n m : α → ℕ) (G : α × List Bool → List Bool) (a : α) (y : List Bool) : Prop :=
  y.length = m a ∧ ∀ x : List Bool, x.length = n a → G (a, x) ≠ y

/-- **Totality of `avoidRel` on a single instance** via the finite pigeonhole principle. -/
theorem exists_avoidRel {n m : α → ℕ} {G : α × List Bool → List Bool} {a : α}
    (hnm : n a < m a) : ∃ y : List Bool, avoidRel n m G a y := by
  let g : (Fin (n a) → Bool) → (Fin (m a) → Bool) :=
    fun x => BitString.ofList (m a) (G (a, List.ofFn x))
  obtain ⟨y, hy⟩ := exists_avoidsRange hnm g
  refine ⟨List.ofFn y, List.length_ofFn, fun x hx hGx => ?_⟩
  apply avoidsRange_iff.mp hy (BitString.ofList (n a) x)
  dsimp only [g]
  rw [BitString.ofFn_ofList hx, hGx, BitString.ofList_ofFn]

/-- `avoidRel n m G` is a total search problem whenever `n a < m a` for every instance `a`. -/
theorem isTotalSearch_avoidRel {n m : α → ℕ} {G : α × List Bool → List Bool}
    (hnm : ∀ a, n a < m a) : IsTotalSearch (avoidRel n m G) :=
  fun a => exists_avoidRel (hnm a)

/-- The **Weak Pigeonhole** collision search relation (`PWPP`): on instance `a`, a solution is a
`2 * m a`-bit string encoding two distinct `m a`-bit strings on which `F (a, ·)` collides. -/
def weakPigeonRel (m : α → ℕ) (F : α × List Bool → List Bool) (a : α) (w : List Bool) : Prop :=
  w.length = 2 * m a ∧
    w.take (m a) ≠ w.drop (m a) ∧
    F (a, w.take (m a)) = F (a, w.drop (m a))

/-- The **Empty Pigeonhole** retraction search relation (`PEP`): on instance `a`, a solution is an
`m a`-bit string `y` witnessing `G (a, F (a, y)) ≠ y`. -/
def emptyRel (m : α → ℕ) (G F : α × List Bool → List Bool) (a : α) (y : List Bool) : Prop :=
  y.length = m a ∧ G (a, F (a, y)) ≠ y

/-- Any range-avoiding solution for `G` is automatically an empty-pigeonhole solution for `(G, F)`
whenever `F` maps `m a`-bit strings into `n a`-bit strings. -/
theorem emptyRel_of_avoidRel {n m : α → ℕ} {G F : α × List Bool → List Bool} {a : α}
    {y : List Bool} (hF : ∀ u, u.length = m a → (F (a, u)).length = n a)
    (hy : avoidRel n m G a y) : emptyRel m G F a y :=
  ⟨hy.1, hy.2 (F (a, y)) (hF y hy.1)⟩

/-- Given a collision `(u, v)` of `F`, whichever of `u` and `v` fails `G (a, F (a, ·)) = ·` solves
`emptyRel m G F`. -/
theorem emptyRel_of_weakPigeonRel {m : α → ℕ} {G F : α × List Bool → List Bool} {a : α}
    {w : List Bool} (hw : weakPigeonRel m F a w) :
    emptyRel m G F a
      (if decide (G (a, F (a, w.take (m a))) ≠ w.take (m a))
        then w.take (m a) else w.drop (m a)) := by
  obtain ⟨hwlen, hne, hcoll⟩ := hw
  have hu_len : (w.take (m a)).length = m a := by simp only [List.length_take, hwlen]; omega
  have hv_len : (w.drop (m a)).length = m a := by simp only [List.length_drop, hwlen]; omega
  by_cases h : G (a, F (a, w.take (m a))) ≠ w.take (m a)
  · rw [ite_eq_left (decide_eq_true h)]
    exact ⟨hu_len, h⟩
  · push Not at h
    rw [ite_eq_right (by simp [h])]
    refine ⟨hv_len, fun hv => hne ?_⟩
    rw [← h, hcoll, hv]

/-- Embed a compressing map `F (a, ·) : {0, 1} ^ (m a) → {0, 1} ^ (n a)` (`n a < m a`) into an
endomorphism of `{0, 1} ^ (m a)` that never hits `0 ^ (m a)`, by prepending `true` and zero-padding
the remaining `m a - n a - 1` bits. -/
def weakPigeonToPppMap (n m : α → ℕ) (F : α × List Bool → List Bool)
    (p : α × List Bool) : List Bool :=
  true :: F p ++ zeroVertex (m p.1 - n p.1 - 1)

theorem length_weakPigeonToPppMap {n m : α → ℕ} {F : α × List Bool → List Bool} {a : α}
    {u : List Bool} (hnm : n a < m a) (hF : (F (a, u)).length = n a) :
    (weakPigeonToPppMap n m F (a, u)).length = m a := by
  simp only [weakPigeonToPppMap, List.cons_append, List.length_cons, List.length_append, hF,
    length_zeroVertex]
  omega

theorem weakPigeonToPppMap_ne_zeroVertex {n m : α → ℕ} {F : α × List Bool → List Bool} {a : α}
    (hnm : n a < m a) (u : List Bool) :
    weakPigeonToPppMap n m F (a, u) ≠ zeroVertex (m a) := by
  have hm : ∃ k, m a = k + 1 := ⟨m a - 1, by omega⟩
  obtain ⟨k, hk⟩ := hm
  rw [hk]
  intro h
  simp only [weakPigeonToPppMap, zeroVertex, List.cons_append, List.replicate_succ,
    List.cons.injEq] at h
  exact Bool.noConfusion h.1

/-- Any `pigeonRel` solution for `weakPigeonToPppMap n m F` is directly a collision of `F`. -/
theorem weakPigeonRel_of_pigeonRel {n m : α → ℕ} {F : α × List Bool → List Bool} {a : α}
    {w : List Bool} (hnm : n a < m a) (hw : pigeonRel m (weakPigeonToPppMap n m F) a w) :
    weakPigeonRel m F a w := by
  obtain ⟨hwlen, hsol⟩ := hw
  rcases hsol with hz | ⟨hne, hcoll⟩
  · exact absurd hz (weakPigeonToPppMap_ne_zeroVertex hnm _)
  · refine ⟨hwlen, hne, ?_⟩
    simp only [weakPigeonToPppMap, List.cons_append, List.cons.injEq, List.append_cancel_right_eq]
      at hcoll
    exact hcoll.2

/-- **Totality of `weakPigeonRel`**: every compressing map `F` from `m a` bits to `n a` bits
(`n a < m a`) has a collision. -/
theorem isTotalSearch_weakPigeonRel {n m : α → ℕ} {F : α × List Bool → List Bool}
    (hnm : ∀ a, n a < m a) (hF : MapsWidth m n F) : IsTotalSearch (weakPigeonRel m F) := by
  intro a
  obtain ⟨w, hw⟩ := exists_pigeon (n := m) (F := weakPigeonToPppMap n m F) (a := a)
    (fun u hu => length_weakPigeonToPppMap (hnm a) (hF a u hu))
  exact ⟨w, weakPigeonRel_of_pigeonRel (hnm a) hw⟩

/-- **Totality of `emptyRel`**: whenever `n a < m a` and `F` maps `m a` bits to `n a` bits, some
`m a`-bit string satisfies `G (a, F (a, y)) ≠ y`. -/
theorem isTotalSearch_emptyRel {n m : α → ℕ} {G F : α × List Bool → List Bool}
    (hnm : ∀ a, n a < m a) (hF : MapsWidth m n F) : IsTotalSearch (emptyRel m G F) := by
  intro a
  obtain ⟨y, hy⟩ := exists_avoidRel (n := n) (m := m) (G := G) (hnm a)
  exact ⟨y, emptyRel_of_avoidRel (hF a) hy⟩

end SearchRelations

/-! ### : `FNP`/`TFNP` membership and the classes `PEP`, `PWPP`, and `APEPP` -/

section ComplexityClasses

attribute [local irreducible] ComputableInPolyTime

variable {α β : Type}

/-- A uniform polynomial-time weak-pigeonhole collision family defines an `FNP` relation. -/
theorem weakPigeonRel_mem_FNP {enc : α ↪ List Bool} {m : α → ℕ}
    {F : α × List Bool → List Bool}
    (hm : ComputableInPolyTime m enc encUnary)
    (hF : ComputableInPolyTime F (encPair enc encBits) encBits) :
    weakPigeonRel m F ∈ FNP enc := by
  obtain ⟨p, hp⟩ := (polyBounded hm).exists_polynomial
  refine mem_FNP.mpr ⟨⟨2 * p, fun a w h => by
      simp only [Polynomial.eval_mul, Polynomial.eval_ofNat]
      have := hp a; have := h.1; omega⟩,
    fun x => decide (x.2.length = 2 * m x.1) &&
      (decide (x.2.take (m x.1) ≠ x.2.drop (m x.1)) &&
        decide (F (x.1, x.2.take (m x.1)) = F (x.1, x.2.drop (m x.1)))),
    ?_, fun a w => ?_⟩
  · have h2 : ComputableInPolyTime (fun x : α × List Bool => 2 * m x.1)
        (encPair enc encBits) encUnary :=
      unary_mul.comp ((const 2).prod (hm.comp (fst enc encBits)))
    refine bool_and' (decide_eq' (length_bits.comp (snd enc encBits)) h2) ?_
    fun_prop
  · simp [weakPigeonRel]

/-- A uniform polynomial-time compressing family defines a `TFNP` relation via `weakPigeonRel`. -/
theorem weakPigeonRel_mem_TFNP {enc : α ↪ List Bool} {n m : α → ℕ}
    {F : α × List Bool → List Bool}
    (hm : ComputableInPolyTime m enc encUnary)
    (hF : ComputableInPolyTime F (encPair enc encBits) encBits)
    (hnm : ∀ a, n a < m a) (hlen : MapsWidth m n F) :
    weakPigeonRel m F ∈ TFNP enc :=
  ⟨weakPigeonRel_mem_FNP hm hF, isTotalSearch_weakPigeonRel hnm hlen⟩

/-- A uniform polynomial-time empty-pigeonhole family defines an `FNP` relation. -/
theorem emptyRel_mem_FNP {enc : α ↪ List Bool} {m : α → ℕ}
    {G F : α × List Bool → List Bool}
    (hm : ComputableInPolyTime m enc encUnary)
    (hG : ComputableInPolyTime G (encPair enc encBits) encBits)
    (hF : ComputableInPolyTime F (encPair enc encBits) encBits) :
    emptyRel m G F ∈ FNP enc := by
  obtain ⟨p, hp⟩ := (polyBounded hm).exists_polynomial
  refine mem_FNP.mpr ⟨⟨p, fun a y h => h.1 ▸ hp a⟩,
    fun x => decide (x.2.length = m x.1) && decide (G (x.1, F x) ≠ x.2),
    ?_, fun a y => ?_⟩
  · fun_prop
  · simp [emptyRel]

/-- A uniform polynomial-time empty-pigeonhole family with `n a < m a` defines a `TFNP` relation. -/
theorem emptyRel_mem_TFNP {enc : α ↪ List Bool} {n m : α → ℕ}
    {G F : α × List Bool → List Bool}
    (hm : ComputableInPolyTime m enc encUnary)
    (hG : ComputableInPolyTime G (encPair enc encBits) encBits)
    (hF : ComputableInPolyTime F (encPair enc encBits) encBits)
    (hnm : ∀ a, n a < m a) (hF_len : MapsWidth m n F) :
    emptyRel m G F ∈ TFNP enc :=
  ⟨emptyRel_mem_FNP hm hG hF, isTotalSearch_emptyRel hnm hF_len⟩

/-- **Polynomial Empty Pigeonhole Principle (`PEP`)**: `FNP` search problems polynomial-time
search-reducible to finding a non-retraction point `G (a, F (a, y)) ≠ y` of a uniform
polynomial-time pair `G : {0, 1} ^ (n a) → {0, 1} ^ (m a)` and
`F : {0, 1} ^ (m a) → {0, 1} ^ (n a)` with `n a < m a`. -/
def PEP (enc : α ↪ List Bool) : Set (α → List Bool → Prop) :=
  {R | R ∈ FNP enc ∧ ∃ (n m : α → ℕ) (G F : α × List Bool → List Bool),
    ComputableInPolyTime n enc encUnary ∧
    ComputableInPolyTime m enc encUnary ∧
    ComputableInPolyTime G (encPair enc encBits) encBits ∧
    ComputableInPolyTime F (encPair enc encBits) encBits ∧
    (∀ a, n a < m a) ∧
    MapsWidth n m G ∧
    MapsWidth m n F ∧
    SearchReducible enc enc R (emptyRel m G F)}

/-- **Polynomial Weak Pigeonhole Principle (`PWPP`)**: `FNP` search problems polynomial-time
search-reducible to finding a collision of a uniform polynomial-time compressing family
`F : {0, 1} ^ (m a) → {0, 1} ^ (n a)` with `n a < m a`. -/
def PWPP (enc : α ↪ List Bool) : Set (α → List Bool → Prop) :=
  {R | R ∈ FNP enc ∧ ∃ (n m : α → ℕ) (F : α × List Bool → List Bool),
    ComputableInPolyTime n enc encUnary ∧
    ComputableInPolyTime m enc encUnary ∧
    ComputableInPolyTime F (encPair enc encBits) encBits ∧
    (∀ a, n a < m a) ∧
    MapsWidth m n F ∧
    SearchReducible enc enc R (weakPigeonRel m F)}

/-- **Abundant Polynomial Empty Pigeonhole Principle (`APEPP`)**: total search problems
polynomial-time search-reducible to Range Avoidance (`avoidRel n m G`) for a uniform
polynomial-time length-expanding family `G : {0, 1} ^ (n a) → {0, 1} ^ (m a)` with `n a < m a`.
Because verifying `y ∉ range G` is a universal (`coNP`) condition, `APEPP` contains `PEP` and
also captures explicit construction problems whose witness check is not known to lie in `FNP`. -/
def APEPP (enc : α ↪ List Bool) : Set (α → List Bool → Prop) :=
  {R | ∃ (n m : α → ℕ) (G : α × List Bool → List Bool),
    ComputableInPolyTime n enc encUnary ∧
    ComputableInPolyTime m enc encUnary ∧
    ComputableInPolyTime G (encPair enc encBits) encBits ∧
    (∀ a, n a < m a) ∧
    MapsWidth n m G ∧
    SearchReducible enc enc R (avoidRel n m G)}

variable {enc : α ↪ List Bool} {encB : β ↪ List Bool} {R : α → List Bool → Prop}
  {T : β → List Bool → Prop}

theorem mem_PEP : R ∈ PEP enc ↔ R ∈ FNP enc ∧
    ∃ (n m : α → ℕ) (G F : α × List Bool → List Bool),
      ComputableInPolyTime n enc encUnary ∧
      ComputableInPolyTime m enc encUnary ∧
      ComputableInPolyTime G (encPair enc encBits) encBits ∧
      ComputableInPolyTime F (encPair enc encBits) encBits ∧
      (∀ a, n a < m a) ∧
      MapsWidth n m G ∧
      MapsWidth m n F ∧
      SearchReducible enc enc R (emptyRel m G F) :=
  Iff.rfl

theorem mem_PWPP : R ∈ PWPP enc ↔ R ∈ FNP enc ∧
    ∃ (n m : α → ℕ) (F : α × List Bool → List Bool),
      ComputableInPolyTime n enc encUnary ∧
      ComputableInPolyTime m enc encUnary ∧
      ComputableInPolyTime F (encPair enc encBits) encBits ∧
      (∀ a, n a < m a) ∧
      MapsWidth m n F ∧
      SearchReducible enc enc R (weakPigeonRel m F) :=
  Iff.rfl

theorem mem_APEPP : R ∈ APEPP enc ↔
    ∃ (n m : α → ℕ) (G : α × List Bool → List Bool),
      ComputableInPolyTime n enc encUnary ∧
      ComputableInPolyTime m enc encUnary ∧
      ComputableInPolyTime G (encPair enc encBits) encBits ∧
      (∀ a, n a < m a) ∧
      MapsWidth n m G ∧
      SearchReducible enc enc R (avoidRel n m G) :=
  Iff.rfl

/-- Every uniform polynomial-time empty-pigeonhole family belongs to `PEP`. -/
theorem emptyRel_mem_PEP {n m : α → ℕ} {G F : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hG : ComputableInPolyTime G (encPair enc encBits) encBits)
    (hF : ComputableInPolyTime F (encPair enc encBits) encBits)
    (hnm : ∀ a, n a < m a) (hG_len : MapsWidth n m G) (hF_len : MapsWidth m n F) :
    emptyRel m G F ∈ PEP enc :=
  mem_PEP.mpr ⟨emptyRel_mem_FNP hm hG hF, n, m, G, F, hn, hm, hG, hF, hnm, hG_len, hF_len,
    .refl _ _⟩

/-- Every uniform polynomial-time weak-pigeonhole family belongs to `PWPP`. -/
theorem weakPigeonRel_mem_PWPP {n m : α → ℕ} {F : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hF : ComputableInPolyTime F (encPair enc encBits) encBits)
    (hnm : ∀ a, n a < m a) (hF_len : MapsWidth m n F) :
    weakPigeonRel m F ∈ PWPP enc :=
  mem_PWPP.mpr ⟨weakPigeonRel_mem_FNP hm hF, n, m, F, hn, hm, hF, hnm, hF_len, .refl _ _⟩

/-- Every uniform polynomial-time length-expanding family belongs to `APEPP`. -/
theorem avoidRel_mem_APEPP {n m : α → ℕ} {G : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hG : ComputableInPolyTime G (encPair enc encBits) encBits)
    (hnm : ∀ a, n a < m a) (hG_len : MapsWidth n m G) :
    avoidRel n m G ∈ APEPP enc :=
  mem_APEPP.mpr ⟨n, m, G, hn, hm, hG, hnm, hG_len, .refl _ _⟩

/-- `PEP` is closed under polynomial-time search reductions across arbitrary instance types. -/
theorem SearchReducible.mem_PEP (h : SearchReducible enc encB R T) (hR : R ∈ FNP enc)
    (hT : T ∈ PEP encB) : R ∈ PEP enc := by
  obtain ⟨-, n, m, G, F, hn, hm, hG, hF, hnm, hG_len, hF_len, hT⟩ := Complexity.mem_PEP.mp hT
  obtain ⟨f, hf, h⟩ := (h.trans hT).exists_reindex
  exact Complexity.mem_PEP.mpr ⟨hR, n ∘ f, m ∘ f, fun p => G (f p.1, p.2),
    fun p => F (f p.1, p.2), hn.comp hf, hm.comp hf, by fun_prop, by fun_prop,
    fun a => hnm (f a), fun a => hG_len (f a), fun a => hF_len (f a), h⟩

/-- `PWPP` is closed under polynomial-time search reductions across arbitrary instance types. -/
theorem SearchReducible.mem_PWPP (h : SearchReducible enc encB R T) (hR : R ∈ FNP enc)
    (hT : T ∈ PWPP encB) : R ∈ PWPP enc := by
  obtain ⟨-, n, m, F, hn, hm, hF, hnm, hF_len, hT⟩ := Complexity.mem_PWPP.mp hT
  obtain ⟨f, hf, h⟩ := (h.trans hT).exists_reindex
  exact Complexity.mem_PWPP.mpr ⟨hR, n ∘ f, m ∘ f, fun p => F (f p.1, p.2),
    hn.comp hf, hm.comp hf, by fun_prop, fun a => hnm (f a), fun a => hF_len (f a), h⟩

/-- `APEPP` is closed under polynomial-time search reductions across arbitrary instance types. -/
theorem SearchReducible.mem_APEPP (h : SearchReducible enc encB R T) (hT : T ∈ APEPP encB) :
    R ∈ APEPP enc := by
  obtain ⟨n, m, G, hn, hm, hG, hnm, hG_len, hT⟩ := Complexity.mem_APEPP.mp hT
  obtain ⟨f, hf, h⟩ := (h.trans hT).exists_reindex
  exact Complexity.mem_APEPP.mpr ⟨n ∘ f, m ∘ f, fun p => G (f p.1, p.2),
    hn.comp hf, hm.comp hf, by fun_prop, fun a => hnm (f a), fun a => hG_len (f a), h⟩

/-- Every problem in `APEPP` is a total search problem. -/
theorem isTotalSearch_of_mem_APEPP (h : R ∈ APEPP enc) : IsTotalSearch R := by
  obtain ⟨n, m, G, -, -, -, hnm, -, hred⟩ := mem_APEPP.mp h
  exact hred.isTotalSearch (isTotalSearch_avoidRel hnm)

/-- **`APEPP ∩ FNP ⊆ TFNP`**: every `FNP` problem reducible to Range Avoidance is in `TFNP`. -/
theorem APEPP_inter_FNP_subset_TFNP : APEPP enc ∩ FNP enc ⊆ TFNP enc :=
  fun _ ⟨hA, hF⟩ => ⟨hF, isTotalSearch_of_mem_APEPP hA⟩

/-- **`PEP ⊆ PWPP`**: any collision of the candidate inverse `F` yields a non-retraction point of
`(G, F)`. -/
theorem PEP_subset_PWPP : PEP enc ⊆ PWPP enc := by
  intro R hR'
  obtain ⟨hR, n, m, G, F, hn, hm, hG, hF, hnm, -, hF_len, hred⟩ := mem_PEP.mp hR'
  have hcond : ComputableInPolyTime
      (fun p : α × List Bool => decide (G (p.1, F (p.1, p.2.take (m p.1))) ≠ p.2.take (m p.1)))
      (encPair enc encBits) encBool := by
    fun_prop
  have hdec : ComputableInPolyTime
      (fun p : α × List Bool =>
        if decide (G (p.1, F (p.1, p.2.take (m p.1))) ≠ p.2.take (m p.1))
          then p.2.take (m p.1) else p.2.drop (m p.1))
      (encPair enc encBits) encBits :=
    hcond.ite (by fun_prop) (by fun_prop)
  exact mem_PWPP.mpr ⟨hR, n, m, F, hn, hm, hF, hnm, hF_len,
    hred.trans (.of_isTotalSearch (isTotalSearch_weakPigeonRel hnm hF_len)
      ComputableInPolyTime.id' hdec fun _ _ hw => emptyRel_of_weakPigeonRel hw)⟩

/-- **`PWPP ⊆ PPP`**: prepending `true` and zero-padding turns a compressing map into a
zero-avoiding endomorphism whose `Pigeon` solutions are collisions of `F`. -/
theorem PWPP_subset_PPP : PWPP enc ⊆ PPP enc := by
  intro R hR'
  obtain ⟨hR, n, m, F, hn, hm, hF, hnm, hF_len, hred⟩ := mem_PWPP.mp hR'
  have hH : ComputableInPolyTime (weakPigeonToPppMap n m F) (encPair enc encBits) encBits := by
    have hpad : ComputableInPolyTime
        (fun p : α × List Bool => zeroVertex (m p.1 - n p.1 - 1))
        (encPair enc encBits) encBits := by
      have hdiff : ComputableInPolyTime (fun p : α × List Bool => m p.1 - n p.1 - 1)
          (encPair enc encBits) encUnary := by
        fun_prop
      exact computableInPolyTime_zeroVertex_comp hdiff
    have hcons : ComputableInPolyTime (fun p : α × List Bool => true :: F p)
        (encPair enc encBits) encBits := by
      have heq : (fun p : α × List Bool => true :: F p) = fun p => [true] ++ F p := rfl
      rw [heq]
      exact bitsAppend (const [true]) hF
    convert bitsAppend hcons hpad using 1
    funext p
    simp [weakPigeonToPppMap]
  have hH_len : PreservesWidth m (weakPigeonToPppMap n m F) :=
    fun a u hu => length_weakPigeonToPppMap (hnm a) (hF_len a u hu)
  exact mem_PPP.mpr ⟨hR, m, weakPigeonToPppMap n m F, hm, hH, hH_len,
    hred.trans (.of_isTotalSearch (isTotalSearch_pigeonRel hH_len)
      ComputableInPolyTime.id' (snd enc encBits)
      fun a _ hw => weakPigeonRel_of_pigeonRel (hnm a) hw)⟩

/-- **`PEP ⊆ PPP`**: empty pigeonhole problems reduce to the pigeonhole principle. -/
theorem PEP_subset_PPP : PEP enc ⊆ PPP enc :=
  fun _ h => PWPP_subset_PPP (PEP_subset_PWPP h)

/-- **`PWPP ⊆ TFNP`**: every problem in `PWPP` is total and in `FNP`. -/
theorem PWPP_subset_TFNP : PWPP enc ⊆ TFNP enc :=
  fun _ h => PPP_subset_TFNP (PWPP_subset_PPP h)

/-- **`PEP ⊆ TFNP`**: every problem in `PEP` is total and in `FNP`. -/
theorem PEP_subset_TFNP : PEP enc ⊆ TFNP enc :=
  fun _ h => PPP_subset_TFNP (PEP_subset_PPP h)

/-- **`PEP ⊆ APEPP`**: every empty-pigeonhole problem reduces to Range Avoidance for its generator
map `G`, since any `y` outside the range of `G` satisfies `G (a, F (a, y)) ≠ y`. -/
theorem PEP_subset_APEPP : PEP enc ⊆ APEPP enc := by
  intro R hR'
  obtain ⟨-, n, m, G, F, hn, hm, hG, -, hnm, hG_len, hF_len, hred⟩ := mem_PEP.mp hR'
  exact mem_APEPP.mpr ⟨n, m, G, hn, hm, hG, hnm, hG_len,
    hred.trans (.of_isTotalSearch (isTotalSearch_avoidRel hnm)
      ComputableInPolyTime.id' (snd enc encBits)
      fun a _ hy => emptyRel_of_avoidRel (hF_len a) hy)⟩

end ComplexityClasses

/-! ### : Canonical circuit problems `Avoid` and `Empty`, completeness, and stretch -/

section CanonicalProblems

attribute [local irreducible] ComputableInPolyTime

/-- An instance of the **Range Avoidance** (`Avoid`) circuit search problem: input width `inputLen`,
excess output bits `stretch` (so output width is `outputLen = inputLen + stretch + 1 > inputLen`),
and a raw De Morgan circuit code `code`. -/
structure AvoidInstance where
  /-- Input bit-length `n`. -/
  inputLen : ℕ
  /-- Excess output bits beyond `n + 1`, so the output bit-length is `n + stretch + 1`. -/
  stretch : ℕ
  /-- Raw De Morgan circuit code describing the expanding map. -/
  code : CircuitCode
  deriving DecidableEq

/-- The output bit-length `inputLen + stretch + 1` of an `AvoidInstance`. -/
def AvoidInstance.outputLen (inst : AvoidInstance) : ℕ :=
  inst.inputLen + inst.stretch + 1

theorem AvoidInstance.inputLen_lt_outputLen (inst : AvoidInstance) :
    inst.inputLen < inst.outputLen := by
  unfold outputLen
  omega

/-- Binary encoding of `AvoidInstance`: `inputLen` in unary, `stretch` in unary, and `code` via
`encCode`. -/
enc_structure encAvoidInstance : AvoidInstance where
  inputLen : encUnary, stretch : encUnary, code : encCode

attribute [fun_prop] encAvoidInstance_inputLen_polyTime encAvoidInstance_stretch_polyTime
  encAvoidInstance_code_polyTime encAvoidInstance_mk_polyTime

/-- Package a typed length-expanding De Morgan circuit `c : Circuit signature n m` (`n < m`) as an
`AvoidInstance`. -/
def AvoidInstance.ofCircuit {n m : ℕ} (c : Circuit signature n m) (_hnm : n < m) :
    AvoidInstance where
  inputLen := n
  stretch := m - n - 1
  code := c.code

@[simp]
theorem AvoidInstance.outputLen_ofCircuit {n m : ℕ} (c : Circuit signature n m) (hnm : n < m) :
    (AvoidInstance.ofCircuit c hnm).outputLen = m := by
  simp only [outputLen, ofCircuit]
  omega

/-- **Circuit Range Avoidance (`Avoid`)**: given an `AvoidInstance`, find an `inst.outputLen`-bit
string outside the image of `evalCircuitCode inst.outputLen inst.code` on `inst.inputLen`-bit
inputs. -/
def Avoid : AvoidInstance → List Bool → Prop :=
  avoidRel AvoidInstance.inputLen AvoidInstance.outputLen
    (fun p => evalCircuitCode p.1.outputLen p.1.code p.2)

/-- On the packaged instance of a typed De Morgan circuit `c : Circuit signature n m` (`n < m`),
`Avoid` solutions coincide with bit strings avoiding the range of `c.eval interpretation`. -/
theorem Avoid_ofCircuit_iff {n m : ℕ} (c : Circuit signature n m) (hnm : n < m)
    (y : Fin m → Bool) :
    Avoid (AvoidInstance.ofCircuit c hnm) (List.ofFn y) ↔
      AvoidsRange (c.eval interpretation) y := by
  dsimp only [Avoid, avoidRel]
  rw [AvoidInstance.outputLen_ofCircuit c hnm, avoidsRange_iff]
  simp only [AvoidInstance.ofCircuit, List.length_ofFn, true_and]
  constructor
  · intro h x hcx
    apply h (List.ofFn x) List.length_ofFn
    rw [evalCircuitCode, evalCircuitOutputs_code, padBits_of_length_eq List.length_ofFn, hcx]
  · intro h x hx hgx
    have hx' : List.ofFn (BitString.ofList n x) = x := BitString.ofFn_ofList hx
    rw [← hx', evalCircuitCode, evalCircuitOutputs_code,
      padBits_of_length_eq List.length_ofFn] at hgx
    exact h (BitString.ofList n x) (List.ofFn_injective hgx)

/-- `Avoid` is a total search problem. -/
theorem isTotalSearch_Avoid : IsTotalSearch Avoid :=
  isTotalSearch_avoidRel AvoidInstance.inputLen_lt_outputLen

@[fun_prop]
private theorem computableInPolyTime_avoidOutputLen :
    ComputableInPolyTime AvoidInstance.outputLen encAvoidInstance encUnary := by
  unfold AvoidInstance.outputLen
  fun_prop

/-- `Avoid` belongs to `APEPP`. -/
theorem Avoid_mem_APEPP : Avoid ∈ APEPP encAvoidInstance :=
  avoidRel_mem_APEPP (by fun_prop) (by fun_prop) (by fun_prop)
    AvoidInstance.inputLen_lt_outputLen (fun _ _ _ => length_evalCircuitCode _ _ _)

/-- Every uniform polynomial-time length-expanding family reduces to circuit `Avoid`. -/
theorem avoidRel_searchReducible_Avoid {α : Type} {enc : α ↪ List Bool}
    {n m : α → ℕ} {G : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hG : ComputableInPolyTime G (encPair enc encBits) encBits)
    (hnm : ∀ a, n a < m a) (hG_len : MapsWidth n m G) :
    SearchReducible enc encAvoidInstance (avoidRel n m G) Avoid := by
  obtain ⟨code, hcode, hsem⟩ := exists_uniformCircuitCodes hn hm hG hG_len
  let f : α → AvoidInstance := fun a => ⟨n a, m a - n a - 1, code a⟩
  have hf : ComputableInPolyTime f enc encAvoidInstance := by
    dsimp only [f]
    fun_prop
  refine SearchReducible.of_isTotalSearch isTotalSearch_Avoid hf (snd enc encBits) ?_
  intro a y hy
  have hout : (f a).outputLen = m a := by
    dsimp only [f, AvoidInstance.outputLen]
    have := hnm a
    omega
  refine ⟨by simpa only [hout] using hy.1, fun x hx => ?_⟩
  have hne := hy.2 x hx
  dsimp only at hne
  have heval : evalCircuitCode (f a).outputLen (f a).code x = G (a, x) := by
    rw [hout, evalCircuitCode, hsem a x hx, padBits_of_length_eq (hG_len a x hx)]
  rwa [heval] at hne

/-- **`Avoid` is complete for `APEPP`** under polynomial-time search reductions. -/
theorem Avoid_searchComplete : SearchComplete @APEPP encAvoidInstance Avoid := by
  refine ⟨Avoid_mem_APEPP, fun _ enc R hR => ?_⟩
  obtain ⟨n, m, G, hn, hm, hG, hnm, hG_len, hred⟩ := mem_APEPP.mp hR
  exact hred.trans (avoidRel_searchReducible_Avoid hn hm hG hnm hG_len)

/-- If `Avoid` has a deterministic polynomial-time solver, then every search problem in `APEPP`
has a deterministic polynomial-time solver. -/
theorem exists_polyTime_solver_of_mem_APEPP {α : Type} {enc : α ↪ List Bool}
    {R : α → List Bool → Prop} (hR : R ∈ APEPP enc)
    {solver : AvoidInstance → List Bool}
    (hsolver_pt : ComputableInPolyTime solver encAvoidInstance encBits)
    (hsolver : ∀ inst, Avoid inst (solver inst)) :
    ∃ s : α → List Bool, ComputableInPolyTime s enc encBits ∧ ∀ a, R a (s a) := by
  obtain ⟨f, g, hf, hg, -, hsol⟩ := Avoid_searchComplete.2 enc R hR
  exact ⟨fun a => g (a, solver (f a)), hg.comp (id'.prod (hsolver_pt.comp hf)),
    fun a => hsol a (solver (f a)) (hsolver (f a))⟩

/-- An instance of the **Empty Pigeonhole** (`Empty`) circuit search problem: input width
`inputLen`, excess output bits `stretch` (`outputLen = inputLen + stretch + 1`), expanding
generator circuit `generator`, and candidate inverse circuit `inverter`. -/
structure EmptyInstance where
  /-- Input bit-length `n` of the generator (and output bit-length of the inverter). -/
  inputLen : ℕ
  /-- Excess output bits beyond `n + 1`, so the output bit-length is `n + stretch + 1`. -/
  stretch : ℕ
  /-- Raw De Morgan circuit code for the expanding map `G : {0, 1} ^ n → {0, 1} ^ m`. -/
  generator : CircuitCode
  /-- Raw De Morgan circuit code for the candidate inverse `F : {0, 1} ^ m → {0, 1} ^ n`. -/
  inverter : CircuitCode
  deriving DecidableEq

/-- The output bit-length `inputLen + stretch + 1` of an `EmptyInstance`. -/
def EmptyInstance.outputLen (inst : EmptyInstance) : ℕ :=
  inst.inputLen + inst.stretch + 1

theorem EmptyInstance.inputLen_lt_outputLen (inst : EmptyInstance) :
    inst.inputLen < inst.outputLen := by
  unfold outputLen
  omega

/-- Binary encoding of `EmptyInstance`: `inputLen` and `stretch` in unary, then `generator` and
`inverter` via `encCode`. -/
enc_structure encEmptyInstance : EmptyInstance where
  inputLen : encUnary, stretch : encUnary, generator : encCode, inverter : encCode

attribute [fun_prop] encEmptyInstance_inputLen_polyTime encEmptyInstance_stretch_polyTime
  encEmptyInstance_generator_polyTime encEmptyInstance_inverter_polyTime
  encEmptyInstance_mk_polyTime

/-- **Circuit `Empty` (`PEP`)**: given an `EmptyInstance`, find an `inst.outputLen`-bit string `y`
such that `G (F y) ≠ y`. -/
def Empty : EmptyInstance → List Bool → Prop :=
  emptyRel EmptyInstance.outputLen
    (fun p => evalCircuitCode p.1.outputLen p.1.generator p.2)
    (fun p => evalCircuitCode p.1.inputLen p.1.inverter p.2)

/-- `Empty` is a total search problem. -/
theorem isTotalSearch_Empty : IsTotalSearch Empty :=
  isTotalSearch_emptyRel EmptyInstance.inputLen_lt_outputLen
    (fun _ _ _ => length_evalCircuitCode _ _ _)

@[fun_prop]
private theorem computableInPolyTime_emptyOutputLen :
    ComputableInPolyTime EmptyInstance.outputLen encEmptyInstance encUnary := by
  unfold EmptyInstance.outputLen
  fun_prop

/-- `Empty` belongs to `PEP`. -/
theorem Empty_mem_PEP : Empty ∈ PEP encEmptyInstance :=
  emptyRel_mem_PEP (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    EmptyInstance.inputLen_lt_outputLen
    (fun _ _ _ => length_evalCircuitCode _ _ _)
    (fun _ _ _ => length_evalCircuitCode _ _ _)

/-- `Empty` belongs to `TFNP`. -/
theorem Empty_mem_TFNP : Empty ∈ TFNP encEmptyInstance :=
  PEP_subset_TFNP Empty_mem_PEP

/-- `Empty` belongs to `PPP`. -/
theorem Empty_mem_PPP : Empty ∈ PPP encEmptyInstance :=
  PEP_subset_PPP Empty_mem_PEP

/-- `Empty` belongs to `APEPP`. -/
theorem Empty_mem_APEPP : Empty ∈ APEPP encEmptyInstance :=
  PEP_subset_APEPP Empty_mem_PEP

/-- Every uniform polynomial-time empty-pigeonhole family reduces to circuit `Empty`. -/
theorem emptyRel_searchReducible_Empty {α : Type} {enc : α ↪ List Bool}
    {n m : α → ℕ} {G F : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hG : ComputableInPolyTime G (encPair enc encBits) encBits)
    (hF : ComputableInPolyTime F (encPair enc encBits) encBits)
    (hnm : ∀ a, n a < m a) (hG_len : MapsWidth n m G) (hF_len : MapsWidth m n F) :
    SearchReducible enc encEmptyInstance (emptyRel m G F) Empty := by
  obtain ⟨cG, hcG, hGs⟩ := exists_uniformCircuitCodes hn hm hG hG_len
  obtain ⟨cF, hcF, hFs⟩ := exists_uniformCircuitCodes hm hn hF hF_len
  let f : α → EmptyInstance := fun a => ⟨n a, m a - n a - 1, cG a, cF a⟩
  have hf : ComputableInPolyTime f enc encEmptyInstance := by
    dsimp only [f]
    fun_prop
  refine SearchReducible.of_isTotalSearch isTotalSearch_Empty hf (snd enc encBits) ?_
  intro a y hy
  have hout : (f a).outputLen = m a := by
    dsimp only [f, EmptyInstance.outputLen]
    have := hnm a
    omega
  have hy_len : y.length = m a := by simpa only [hout] using hy.1
  have hFy : evalCircuitCode (f a).inputLen (f a).inverter y = F (a, y) := by
    dsimp only [f]
    rw [evalCircuitCode, hFs a y hy_len, padBits_of_length_eq (hF_len a y hy_len)]
  have hGy : evalCircuitCode (f a).outputLen (f a).generator (F (a, y)) = G (a, F (a, y)) := by
    rw [hout, evalCircuitCode, hGs a (F (a, y)) (hF_len a y hy_len),
      padBits_of_length_eq (hG_len a (F (a, y)) (hF_len a y hy_len))]
  refine ⟨hy_len, ?_⟩
  have hne := hy.2
  dsimp only at hne
  rw [hFy, hGy] at hne
  exact hne

/-- **`Empty` is complete for `PEP`** under polynomial-time search reductions. -/
theorem Empty_searchComplete : SearchComplete @PEP encEmptyInstance Empty := by
  refine ⟨Empty_mem_PEP, fun _ enc R hR => ?_⟩
  obtain ⟨-, n, m, G, F, hn, hm, hG, hF, hnm, hG_len, hF_len, hred⟩ := mem_PEP.mp hR
  exact hred.trans (emptyRel_searchReducible_Empty hn hm hG hF hnm hG_len hF_len)

/-- Circuit `Empty` directly search-reduces to circuit `Avoid` by forgetting the inverter. -/
theorem Empty_searchReducible_Avoid :
    SearchReducible encEmptyInstance encAvoidInstance Empty Avoid := by
  let f : EmptyInstance → AvoidInstance := fun inst => ⟨inst.inputLen, inst.stretch, inst.generator⟩
  have hf : ComputableInPolyTime f encEmptyInstance encAvoidInstance := by
    dsimp only [f]
    fun_prop
  refine SearchReducible.of_isTotalSearch isTotalSearch_Avoid hf (snd encEmptyInstance encBits) ?_
  intro inst y hy
  exact ⟨hy.1, hy.2 _ (length_evalCircuitCode _ _ _)⟩

/-! ### Stretch equivalence for `Empty` (`PEP`) -/

/-- **Output truncation for `emptyRel`**: any stretch `m a > n a` reduces in polynomial time to
single-bit stretch `n a + 1` by taking the first `n a + 1` output bits of `G` and zero-padding
the input to `F`. -/
theorem emptyRel_searchReducible_succ {α : Type} {enc : α ↪ List Bool}
    {n m : α → ℕ} {G F : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hnm : ∀ a, n a < m a) (hF_len : MapsWidth m n F) :
    SearchReducible enc enc (emptyRel m G F)
      (emptyRel (fun a => n a + 1)
        (fun p => (G p).take (n p.1 + 1))
        (fun p => F (p.1, p.2 ++ zeroVertex (m p.1 - (n p.1 + 1))))) := by
  have hF'_len : MapsWidth (fun a => n a + 1) n
      (fun p => F (p.1, p.2 ++ zeroVertex (m p.1 - (n p.1 + 1)))) := by
    intro a z hz
    apply hF_len a
    simp only [List.length_append, hz, length_zeroVertex]
    have := hnm a
    omega
  have hg : ComputableInPolyTime
      (fun p : α × List Bool => p.2 ++ zeroVertex (m p.1 - (n p.1 + 1)))
      (encPair enc encBits) encBits := by
    have hdiff : ComputableInPolyTime (fun p : α × List Bool => m p.1 - (n p.1 + 1))
        (encPair enc encBits) encUnary := by
      fun_prop
    exact bitsAppend (snd enc encBits) (computableInPolyTime_zeroVertex_comp hdiff)
  refine SearchReducible.of_isTotalSearch
    (isTotalSearch_emptyRel (fun a => Nat.lt_succ_self (n a)) hF'_len)
    ComputableInPolyTime.id' hg ?_
  intro a z ⟨hzlen, hne⟩
  refine ⟨by simp only [List.length_append, hzlen, length_zeroVertex]; have := hnm a; omega, ?_⟩
  intro heq
  apply hne
  have htake := congrArg (List.take (n a + 1)) heq
  rwa [List.take_left' hzlen] at htake

/-- Single sequential iteration step for stretch amplification of a single-bit-stretch generator
`G : {0, 1} ^ n → {0, 1} ^ (n + 1)`: append the head output bit and continue on the `n`-bit
tail. -/
def iterStepG {α : Type} (G : α × List Bool → List Bool) (a : α)
    (state : List Bool × List Bool) : List Bool × List Bool :=
  (state.1 ++ [(G (a, state.2)).headD false], (G (a, state.2)).tail)

/-- Iterated expanding generator `iterEmptyG t G : {0, 1} ^ (n a) → {0, 1} ^ (n a + t a)` built
from a single-bit-stretch generator `G : {0, 1} ^ (n a) → {0, 1} ^ (n a + 1)`. -/
def iterEmptyG {α : Type} (t : α → ℕ) (G : α × List Bool → List Bool)
    (p : α × List Bool) : List Bool :=
  let st := (iterStepG G p.1)^[t p.1] ([], p.2)
  st.1 ++ st.2

/-- Iterated candidate inverse `iterEmptyF t F : {0, 1} ^ (n a + t a) → {0, 1} ^ (n a)` built
from `F : {0, 1} ^ (n a + 1) → {0, 1} ^ (n a)`. -/
def iterEmptyF {α : Type} (t : α → ℕ) (F : α × List Bool → List Bool)
    (p : α × List Bool) : List Bool :=
  ((p.2.take (t p.1)).reverse).foldl (fun cur b => F (p.1, b :: cur)) (p.2.drop (t p.1))

/-- Reverse witness extractor turning a non-retraction point `w` of
`(iterEmptyG t G, iterEmptyF t F)` into a non-retraction point of the base single-bit-stretch pair
`(G, F)`. -/
def extractEmpty {α : Type} (n t : α → ℕ) (G F : α × List Bool → List Bool)
    (p : α × List Bool) : List Bool :=
  ((((p.2.take (t p.1)).reverse).foldl
    (fun (st : List Bool × Option (List Bool)) (b : Bool) =>
      let cand := b :: st.1
      let prev := F (p.1, cand)
      (prev, if decide (G (p.1, prev) ≠ cand) then some cand else st.2))
    (p.2.drop (t p.1), none)).2).getD (zeroVertex (n p.1 + 1))

private theorem iterStepG_iterate_append {α : Type} (G : α × List Bool → List Bool) (a : α) :
    ∀ (k : ℕ) (pfx bits cur : List Bool),
      (iterStepG G a)^[k] (pfx ++ bits, cur) =
        (pfx ++ ((iterStepG G a)^[k] (bits, cur)).1, ((iterStepG G a)^[k] (bits, cur)).2)
  | 0, _, _, _ => rfl
  | k + 1, pfx, bits, cur => by
      simp only [Function.iterate_succ_apply, iterStepG, List.append_assoc]
      exact iterStepG_iterate_append G a k pfx (bits ++ [(G (a, cur)).headD false])
        (G (a, cur)).tail

private theorem iterStepG_iterate_length {α : Type} {n : α → ℕ} {G : α × List Bool → List Bool}
    {a : α} (hG : ∀ u, u.length = n a → (G (a, u)).length = n a + 1) :
    ∀ (k : ℕ) (bits cur : List Bool), cur.length = n a →
      (((iterStepG G a)^[k] (bits, cur)).1.length = bits.length + k) ∧
        (((iterStepG G a)^[k] (bits, cur)).2.length = n a)
  | 0, _, _, hcur => ⟨by simp, hcur⟩
  | k + 1, bits, cur, hcur => by
      simp only [Function.iterate_succ_apply, iterStepG]
      have hGcur := hG cur hcur
      have htail : (G (a, cur)).tail.length = n a := by simp [hGcur]
      obtain ⟨h1, h2⟩ := iterStepG_iterate_length hG k
        (bits ++ [(G (a, cur)).headD false]) (G (a, cur)).tail htail
      refine ⟨?_, h2⟩
      simp only [List.length_append, List.length_singleton] at h1
      omega

theorem mapsWidth_iterEmptyG {α : Type} {n t : α → ℕ} {G : α × List Bool → List Bool}
    (hG : MapsWidth n (fun a => n a + 1) G) :
    MapsWidth n (fun a => n a + t a) (iterEmptyG t G) := by
  intro a u hu
  obtain ⟨h1, h2⟩ := iterStepG_iterate_length (hG a) (t a) [] u hu
  simp only [iterEmptyG, List.length_append, h1, h2, List.length_nil, zero_add]
  omega

private theorem foldl_iterEmptyF_length {α : Type} {n : α → ℕ} {F : α × List Bool → List Bool}
    {a : α} (hF : ∀ u, u.length = n a + 1 → (F (a, u)).length = n a) :
    ∀ (bs : List Bool) (cur : List Bool), cur.length = n a →
      (bs.foldl (fun c b => F (a, b :: c)) cur).length = n a
  | [], _, hcur => hcur
  | b :: bs, cur, hcur =>
      foldl_iterEmptyF_length hF bs (F (a, b :: cur)) (hF (b :: cur) (by simp [hcur]))

theorem mapsWidth_iterEmptyF {α : Type} {n t : α → ℕ} {F : α × List Bool → List Bool}
    (hF : MapsWidth (fun a => n a + 1) n F) :
    MapsWidth (fun a => n a + t a) n (iterEmptyF t F) := by
  intro a w hw
  apply foldl_iterEmptyF_length (hF a)
  simp only [List.length_drop, hw]
  omega

private theorem extractEmpty_fold_invariant {α : Type} {n : α → ℕ}
    {G F : α × List Bool → List Bool} {a : α}
    (hF : ∀ u, u.length = n a + 1 → (F (a, u)).length = n a)
    (tail : List Bool) (htail : tail.length = n a) (bs : List Bool) :
    let step : (List Bool × Option (List Bool)) → Bool → (List Bool × Option (List Bool)) :=
      fun st b =>
        let cand := b :: st.1
        let prev := F (a, cand)
        (prev, if decide (G (a, prev) ≠ cand) then some cand else st.2)
    let res := bs.foldl step (tail, none)
    res.1 = bs.foldl (fun cur b => F (a, b :: cur)) tail ∧
      res.1.length = n a ∧
      (∀ y, res.2 = some y → y.length = n a + 1 ∧ G (a, F (a, y)) ≠ y) ∧
      (res.2 = none → (iterStepG G a)^[bs.length] ([], res.1) = (bs.reverse, tail)) := by
  induction bs using List.reverseRecOn with
  | nil =>
      refine ⟨rfl, htail, (fun _ h => by cases h), (fun _ => rfl)⟩
  | append_singleton bs b ih =>
      obtain ⟨hcur, hlen, hsome, hnone⟩ := ih
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := bs.foldl
        (fun (st : List Bool × Option (List Bool)) (b : Bool) =>
          (F (a, b :: st.1),
            if decide (G (a, F (a, b :: st.1)) ≠ b :: st.1) then some (b :: st.1) else st.2))
        (tail, none)
      have hprev_len : (F (a, b :: st.1)).length = n a :=
        hF (b :: st.1) (by simp [hlen])
      refine ⟨by rw [hcur], hprev_len, ?_, ?_⟩
      · intro y hy
        by_cases hneq : G (a, F (a, b :: st.1)) ≠ b :: st.1
        · rw [ite_eq_left (decide_eq_true hneq)] at hy
          cases hy
          exact ⟨by simp [hlen], hneq⟩
        · rw [ite_eq_right (by simp [hneq])] at hy
          exact hsome y hy
      · intro hres_none
        by_cases hneq : G (a, F (a, b :: st.1)) ≠ b :: st.1
        · rw [ite_eq_left (decide_eq_true hneq)] at hres_none
          cases hres_none
        · push Not at hneq
          rw [ite_eq_right (by simp [hneq])] at hres_none
          have hst_iter := hnone hres_none
          rw [List.length_append, List.length_singleton, Function.iterate_succ_apply]
          simp only [iterStepG, hneq, List.headD_cons, List.tail_cons, List.nil_append]
          have happ := iterStepG_iterate_append G a bs.length [b] [] st.1
          simp only [List.append_nil] at happ
          rw [happ, hst_iter]
          simp [List.reverse_append]

/-- Any non-retraction point `w` of `(iterEmptyG t G, iterEmptyF t F)` yields a non-retraction
point of `(G, F)` via `extractEmpty`. -/
theorem emptyRel_extractEmpty_of_iterEmpty {α : Type} {n t : α → ℕ}
    {G F : α × List Bool → List Bool} {a : α} {w : List Bool}
    (hF : ∀ u, u.length = n a + 1 → (F (a, u)).length = n a)
    (hw : emptyRel (fun a => n a + t a) (iterEmptyG t G) (iterEmptyF t F) a w) :
    emptyRel (fun a => n a + 1) G F a (extractEmpty n t G F (a, w)) := by
  obtain ⟨hwlen, hne⟩ := hw
  have htail : (w.drop (t a)).length = n a := by simp only [List.length_drop, hwlen]; omega
  obtain ⟨hcur, -, hsome, hnone⟩ :=
    extractEmpty_fold_invariant (n := n) (G := G) (F := F) hF (w.drop (t a)) htail
      (w.take (t a)).reverse
  set res := ((w.take (t a)).reverse).foldl
    (fun (st : List Bool × Option (List Bool)) (b : Bool) =>
      let cand := b :: st.1
      let prev := F (a, cand)
      (prev, if decide (G (a, prev) ≠ cand) then some cand else st.2))
    (w.drop (t a), none)
  cases hres2 : res.2 with
  | none =>
      have hlen_bs : ((w.take (t a)).reverse).length = t a := by
        simp only [List.length_reverse, List.length_take, hwlen]; omega
      have hiter := hnone hres2
      rw [hlen_bs, List.reverse_reverse] at hiter
      exfalso
      apply hne
      simp only [iterEmptyG, iterEmptyF]
      rw [← hcur, hiter]
      exact List.take_append_drop (t a) w
  | some y =>
      have hy := hsome y hres2
      rw [extractEmpty]
      change emptyRel (fun a => n a + 1) G F a (res.2.getD (zeroVertex (n a + 1)))
      rw [hres2, Option.getD_some]
      exact hy

/-- `iterEmptyG` is polynomial-time whenever `n`, `t`, and `G` are polynomial-time and `G`
maps `n a` bits to `n a + 1` bits. -/
theorem computableInPolyTime_iterEmptyG {α : Type} {enc : α ↪ List Bool}
    {n t : α → ℕ} {G : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary)
    (hG : ComputableInPolyTime G (encPair enc encBits) encBits)
    (hG_len : MapsWidth n (fun a => n a + 1) G) :
    ComputableInPolyTime (fun p : α × List Bool => iterEmptyG t G (p.1, padBits (n p.1) p.2))
      (encPair enc encBits) encBits := by
  have hstep : ComputableInPolyTime
      (fun q : α × (List Bool × List Bool) => iterStepG G q.1 q.2)
      (encPair enc (encPair encBits encBits)) (encPair encBits encBits) := by
    have hGq : ComputableInPolyTime (fun q : α × (List Bool × List Bool) => G (q.1, q.2.2))
        (encPair enc (encPair encBits encBits)) encBits := by
      fun_prop
    have hhead : ComputableInPolyTime
        (fun q : α × (List Bool × List Bool) => [(G (q.1, q.2.2)).headD false])
        (encPair enc (encPair encBits encBits)) encBits := by
      have h1 : ComputableInPolyTime
          (fun q : α × (List Bool × List Bool) => (G (q.1, q.2.2)).headD false)
          (encPair enc (encPair encBits encBits)) encBool :=
        (headD (encA := encBool) (encL := encBits) false).comp hGq
      exact listToBits.comp (cons' h1 (const []))
    have hfst : ComputableInPolyTime
        (fun q : α × (List Bool × List Bool) => q.2.1 ++ [(G (q.1, q.2.2)).headD false])
        (encPair enc (encPair encBits encBits)) encBits :=
      bitsAppend ((fst encBits encBits).comp (snd enc (encPair encBits encBits))) hhead
    have hsnd : ComputableInPolyTime
        (fun q : α × (List Bool × List Bool) => (G (q.1, q.2.2)).tail)
        (encPair enc (encPair encBits encBits)) encBits :=
      bitsTail.comp hGq
    exact hfst.prod hsnd
  have hbound_fn : ComputableInPolyTime
      (fun p : α × List Bool => 2 * t p.1 + 1 + n p.1) (encPair enc encBits) encUnary := by
    fun_prop
  have hiter : ComputableInPolyTime
      (fun p : α × List Bool => (iterStepG G p.1)^[t p.1] ([], padBits (n p.1) p.2))
      (encPair enc encBits) (encPair encBits encBits) := by
    refine iterateWith (encIn := encPair enc encBits) (encState := encPair encBits encBits)
      (encPar := enc) (par := Prod.fst) (count := fun p => t p.1)
      (init := fun p => ([], padBits (n p.1) p.2)) (step := iterStepG G)
      (fst enc encBits) (ht.comp (fst enc encBits))
      ((const []).prod (computableInPolyTime_padBits (hn.comp (fst enc encBits)) (snd enc encBits)))
      hstep (polyBounded hbound_fn) ?_
    intro p i hi
    obtain ⟨h1, h2⟩ := iterStepG_iterate_length (hG_len p.1) i [] (padBits (n p.1) p.2)
      (length_padBits (n p.1) p.2)
    simp only [length_encPair, encBits_apply, h1, h2, List.length_nil, zero_add]
    omega
  exact bitsAppend hiter.fst' hiter.snd'

/-- `iterEmptyF` (with input normalized to length `n a + t a`) is polynomial-time whenever `n`,
`t`, and `F` are polynomial-time and `F` maps `n a + 1` bits to `n a` bits. -/
theorem computableInPolyTime_iterEmptyF {α : Type} {enc : α ↪ List Bool}
    {n t : α → ℕ} {F : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary)
    (hF : ComputableInPolyTime F (encPair enc encBits) encBits)
    (hF_len : MapsWidth (fun a => n a + 1) n F) :
    ComputableInPolyTime
      (fun p : α × List Bool => iterEmptyF t F (p.1, padBits (n p.1 + t p.1) p.2))
      (encPair enc encBits) encBits := by
  have hpad : ComputableInPolyTime
      (fun p : α × List Bool => padBits (n p.1 + t p.1) p.2)
      (encPair enc encBits) encBits := by
    refine computableInPolyTime_padBits ?_ (snd enc encBits)
    fun_prop
  have hlist : ComputableInPolyTime
      (fun p : α × List Bool => ((padBits (n p.1 + t p.1) p.2).take (t p.1)).reverse)
      (encPair enc encBits) encBits := by
    fun_prop
  have hinit : ComputableInPolyTime
      (fun p : α × List Bool => (padBits (n p.1 + t p.1) p.2).drop (t p.1))
      (encPair enc encBits) encBits := by
    fun_prop
  have hstep : ComputableInPolyTime
      (fun q : (α × List Bool) × Bool => F (q.1.1, q.2 :: q.1.2))
      (encPair (encPair enc encBits) encBool) encBits := by
    have hcons : ComputableInPolyTime
        (fun q : (α × List Bool) × Bool => q.2 :: q.1.2)
        (encPair (encPair enc encBits) encBool) encBits := by
      have heq : (fun q : (α × List Bool) × Bool => q.2 :: q.1.2) =
          fun q => [q.2] ++ q.1.2 := rfl
      rw [heq]
      exact bitsAppend (listToBits.comp (cons' (snd _ _) (const [])))
        ((snd enc encBits).comp (fst _ _))
    exact hF.comp (((fst enc encBits).comp (fst _ _)).prod hcons)
  refine foldlWith (encA := encBool) (encB := encBits) (encL := encBits) (encP := enc)
    (par := Prod.fst) (list := fun p => ((padBits (n p.1 + t p.1) p.2).take (t p.1)).reverse)
    (init := fun p => (padBits (n p.1 + t p.1) p.2).drop (t p.1))
    (step := fun a cur b => F (a, b :: cur))
    (fst enc encBits) hlist hinit hstep (polyBounded (hn.comp (fst enc encBits))) ?_
  intro p i _
  simp only [encBits_apply]
  have hdrop : ((padBits (n p.1 + t p.1) p.2).drop (t p.1)).length = n p.1 := by
    simp only [List.length_drop, length_padBits]
    omega
  exact (foldl_iterEmptyF_length (hF_len p.1) _ _ hdrop).le

/-- **Iterative stretch amplification for `emptyRel` (`PEP`)**: a single-bit-stretch family
`n a → n a + 1` search-reduces in polynomial time to the iterated family with arbitrary
polynomial-time unary stretch `n a → n a + (t a + 1)`. -/
theorem emptyRel_succ_searchReducible_stretch {α : Type} {enc : α ↪ List Bool}
    {n t : α → ℕ} {G F : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary)
    (hG : ComputableInPolyTime G (encPair enc encBits) encBits)
    (hF : ComputableInPolyTime F (encPair enc encBits) encBits)
    (hF_len : MapsWidth (fun a => n a + 1) n F) :
    SearchReducible enc enc
      (emptyRel (fun a => n a + 1) G F)
      (emptyRel (fun a => n a + (t a + 1))
        (fun p => iterEmptyG (fun a => t a + 1) G (p.1, padBits (n p.1) p.2))
        (fun p => iterEmptyF (fun a => t a + 1) F (p.1, padBits (n p.1 + (t p.1 + 1)) p.2))) := by
  let t' : α → ℕ := fun a => t a + 1
  have ht' : ComputableInPolyTime t' enc encUnary := by dsimp only [t']; fun_prop
  have hF'_len : MapsWidth (fun a => n a + t' a) n
      (fun p => iterEmptyF t' F (p.1, padBits (n p.1 + t' p.1) p.2)) := by
    intro a w _
    exact mapsWidth_iterEmptyF hF_len a _ (length_padBits _ _)
  have hpad : ComputableInPolyTime
      (fun p : α × List Bool => padBits (n p.1 + t' p.1) p.2)
      (encPair enc encBits) encBits := by
    refine computableInPolyTime_padBits ?_ (snd enc encBits)
    fun_prop
  have hlist : ComputableInPolyTime
      (fun p : α × List Bool => ((padBits (n p.1 + t' p.1) p.2).take (t' p.1)).reverse)
      (encPair enc encBits) encBits := by
    fun_prop
  have hinit : ComputableInPolyTime
      (fun p : α × List Bool => ((padBits (n p.1 + t' p.1) p.2).drop (t' p.1),
        (none : Option (List Bool))))
      (encPair enc encBits) (encPair encBits (encOption encBits)) :=
    (by fun_prop : ComputableInPolyTime
      (fun p : α × List Bool => (padBits (n p.1 + t' p.1) p.2).drop (t' p.1))
      (encPair enc encBits) encBits).prod (const none)
  have hstep : ComputableInPolyTime
      (fun q : (α × (List Bool × Option (List Bool))) × Bool =>
        let cand := q.2 :: q.1.2.1
        let prev := F (q.1.1, cand)
        (prev, if decide (G (q.1.1, prev) ≠ cand) then some cand else q.1.2.2))
      (encPair (encPair enc (encPair encBits (encOption encBits))) encBool)
      (encPair encBits (encOption encBits)) := by
    have ha : ComputableInPolyTime
        (fun q : (α × (List Bool × Option (List Bool))) × Bool => q.1.1)
        (encPair (encPair enc (encPair encBits (encOption encBits))) encBool) enc :=
      (fst _ _).comp (fst _ _)
    have hcur : ComputableInPolyTime
        (fun q : (α × (List Bool × Option (List Bool))) × Bool => q.1.2.1)
        (encPair (encPair enc (encPair encBits (encOption encBits))) encBool) encBits :=
      (fst _ _).comp ((snd _ _).comp (fst _ _))
    have hfound : ComputableInPolyTime
        (fun q : (α × (List Bool × Option (List Bool))) × Bool => q.1.2.2)
        (encPair (encPair enc (encPair encBits (encOption encBits))) encBool) (encOption encBits) :=
      (snd _ _).comp ((snd _ _).comp (fst _ _))
    have hcand : ComputableInPolyTime
        (fun q : (α × (List Bool × Option (List Bool))) × Bool => q.2 :: q.1.2.1)
        (encPair (encPair enc (encPair encBits (encOption encBits))) encBool) encBits := by
      have heq : (fun q : (α × (List Bool × Option (List Bool))) × Bool => q.2 :: q.1.2.1) =
          fun q => [q.2] ++ q.1.2.1 := rfl
      rw [heq]
      exact bitsAppend (listToBits.comp (cons' (snd _ _) (const []))) hcur
    have hprev : ComputableInPolyTime
        (fun q : (α × (List Bool × Option (List Bool))) × Bool => F (q.1.1, q.2 :: q.1.2.1))
        (encPair (encPair enc (encPair encBits (encOption encBits))) encBool) encBits :=
      hF.comp (ha.prod hcand)
    have hcond : ComputableInPolyTime
        (fun q : (α × (List Bool × Option (List Bool))) × Bool =>
          decide (G (q.1.1, F (q.1.1, q.2 :: q.1.2.1)) ≠ q.2 :: q.1.2.1))
        (encPair (encPair enc (encPair encBits (encOption encBits))) encBool) encBool :=
      bool_not.comp (decide_eq' (hG.comp (ha.prod hprev)) hcand)
    exact hprev.prod (hcond.ite ((optionSome encBits).comp hcand) hfound)
  have hbound_fn : ComputableInPolyTime
      (fun p : α × List Bool => 3 * n p.1 + 4) (encPair enc encBits) encUnary := by
    fun_prop
  have hfold : ComputableInPolyTime
      (fun p : α × List Bool =>
        (((padBits (n p.1 + t' p.1) p.2).take (t' p.1)).reverse).foldl
          (fun (st : List Bool × Option (List Bool)) (b : Bool) =>
            let cand := b :: st.1
            let prev := F (p.1, cand)
            (prev, if decide (G (p.1, prev) ≠ cand) then some cand else st.2))
          ((padBits (n p.1 + t' p.1) p.2).drop (t' p.1), none))
      (encPair enc encBits) (encPair encBits (encOption encBits)) := by
    refine foldlWith (encA := encBool) (encB := encPair encBits (encOption encBits))
      (encL := encBits) (encP := enc) (par := Prod.fst)
      (list := fun p => ((padBits (n p.1 + t' p.1) p.2).take (t' p.1)).reverse)
      (init := fun p => ((padBits (n p.1 + t' p.1) p.2).drop (t' p.1), none))
      (step := fun a st b =>
        let cand := b :: st.1
        let prev := F (a, cand)
        (prev, if decide (G (a, prev) ≠ cand) then some cand else st.2))
      (fst enc encBits) hlist hinit hstep (polyBounded hbound_fn) ?_
    intro p i _
    have hdrop : ((padBits (n p.1 + t' p.1) p.2).drop (t' p.1)).length = n p.1 := by
      simp only [List.length_drop, length_padBits]
      omega
    obtain ⟨-, hlen1, hsome, -⟩ :=
      extractEmpty_fold_invariant (n := n) (G := G) (F := F) (hF_len p.1)
        ((padBits (n p.1 + t' p.1) p.2).drop (t' p.1)) hdrop
        ((((padBits (n p.1 + t' p.1) p.2).take (t' p.1)).reverse).take i)
    set res := ((((padBits (n p.1 + t' p.1) p.2).take (t' p.1)).reverse).take i).foldl
      (fun (st : List Bool × Option (List Bool)) (b : Bool) =>
        let cand := b :: st.1
        let prev := F (p.1, cand)
        (prev, if decide (G (p.1, prev) ≠ cand) then some cand else st.2))
      ((padBits (n p.1 + t' p.1) p.2).drop (t' p.1), none)
    simp only [length_encPair, encBits_apply, hlen1]
    cases hres2 : res.2 with
    | none =>
        simp only [encOption_none, List.length_nil]
        omega
    | some y =>
        have hy := (hsome y hres2).1
        simp only [encOption_some, List.length_cons, encBits_apply, hy]
        omega
  have hg : ComputableInPolyTime
      (fun p : α × List Bool =>
        extractEmpty n t' G F (p.1, padBits (n p.1 + t' p.1) p.2))
      (encPair enc encBits) encBits := by
    have hzero : ComputableInPolyTime (fun p : α × List Bool => zeroVertex (n p.1 + 1))
        (encPair enc encBits) encBits :=
      computableInPolyTime_zeroVertex_comp (by fun_prop)
    exact optionGetDWithInput hfold.snd' hzero
  refine SearchReducible.of_isTotalSearch
    (isTotalSearch_emptyRel (n := n) (fun a => by omega) hF'_len)
    ComputableInPolyTime.id' hg ?_
  intro a w hw
  have hwlen : w.length = n a + t' a := hw.1
  have hpad_w : padBits (n a + t' a) w = w := padBits_of_length_eq hwlen
  rw [hpad_w]
  refine emptyRel_extractEmpty_of_iterEmpty (hF_len a) ⟨hwlen, ?_⟩
  have hFlen : (iterEmptyF t' F (a, w)).length = n a := mapsWidth_iterEmptyF hF_len a w hwlen
  have hne := hw.2
  dsimp only at hne
  change iterEmptyG t' G (a, padBits (n a) (iterEmptyF t' F (a, padBits (n a + t' a) w))) ≠ w
    at hne
  rw [hpad_w, padBits_of_length_eq hFlen] at hne
  exact hne

end CanonicalProblems

/-! ### : Reduction from explicit hard truth tables to `Avoid` -/

section HardTruthTables

attribute [local irreducible] ComputableInPolyTime

/-- An instance of the **Explicit Hard Truth Table** search problem: input arity `arity` (for
`2 ^ arity`-bit truth tables) and circuit-size threshold `sizeBound` such that circuit certificates
of size `sizeBound` are strictly shorter than `2 ^ arity`. -/
structure HardTruthTableInstance where
  /-- The number of input bits `k` of the target Boolean function. -/
  arity : ℕ
  /-- The De Morgan circuit-size threshold `s` to exceed. -/
  sizeBound : ℕ
  /-- Witness that the circuit certificate length is strictly smaller than `2 ^ arity`. -/
  hvalid : certLength arity sizeBound < 2 ^ arity

theorem HardTruthTableInstance.ext {a b : HardTruthTableInstance}
    (ha : a.arity = b.arity) (hs : a.sizeBound = b.sizeBound) : a = b := by
  cases a; cases b; cases ha; cases hs; rfl

/-- Binary encoding of a `HardTruthTableInstance` in unary length `N = 2 ^ arity` paired with
`sizeBound` in unary (so polynomial time in the encoded instance is polynomial time in the truth-
table length `N = 2 ^ k`). -/
def encHardTruthTable : HardTruthTableInstance ↪ List Bool :=
  ⟨fun inst => encPair encUnary encUnary (2 ^ inst.arity, inst.sizeBound), by
    intro a b h
    obtain ⟨hpow, hs⟩ := Prod.ext_iff.1 ((encPair encUnary encUnary).injective h)
    exact HardTruthTableInstance.ext (Nat.pow_right_injective le_rfl hpow) hs⟩

theorem encHardTruthTable_apply (inst : HardTruthTableInstance) :
    encHardTruthTable inst = encPair encUnary encUnary (2 ^ inst.arity, inst.sizeBound) := rfl

/-- **Explicit Hard Truth Table search problem (`HardTruthTable`)**: given `(k, s)` with
`certLength k s < 2 ^ k`, find a `2 ^ k`-bit truth table `T` whose Boolean function has De Morgan
circuit complexity strictly greater than `s` (equivalently, outside `MCSP` at threshold `s`). -/
def HardTruthTable (inst : HardTruthTableInstance) (T : List Bool) : Prop :=
  T.length = 2 ^ inst.arity ∧
    inst.sizeBound <
      complexity interpretation
        (single ((MCSP.truthTable inst.arity).symm (BitString.ofList (2 ^ inst.arity) T)))

/-- A truth table `T` of length `2 ^ inst.arity` solves `HardTruthTable inst` if and only if
`⟨inst.arity, BitString.ofList (2 ^ inst.arity) T, inst.sizeBound⟩ ∉ MCSP`. -/
theorem hardTruthTable_iff_notMem_MCSP {inst : HardTruthTableInstance} {T : List Bool} :
    HardTruthTable inst T ↔
      T.length = 2 ^ inst.arity ∧
        (⟨inst.arity, BitString.ofList (2 ^ inst.arity) T, inst.sizeBound⟩ : MCSP.Instance) ∉
          MCSP := by
  simp only [HardTruthTable, MCSP.mem_iff, MCSP.Instance.function, not_le]

/-- Generator mapping a circuit certificate `w` to the `2 ^ k`-bit truth table obtained by
evaluating `MCSP.evalCertificate k s w` on all `2 ^ k` inputs in `BitString.enumList k` order. -/
def truthTableGen (k s : ℕ) (w : List Bool) : List Bool :=
  (BitString.enumList k).map (fun x => MCSP.evalCertificate k s w x)

@[simp]
theorem length_truthTableGen (k s : ℕ) (w : List Bool) :
    (truthTableGen k s w).length = 2 ^ k := by
  simp [truthTableGen]

/-- Every Boolean function on `k` inputs of circuit complexity at most `s` has its truth table in
the range of `truthTableGen k s` on inputs of length `certLength k s`. -/
theorem exists_truthTableGen_eq_of_complexity_le {k s : ℕ} {f : BooleanFunction k}
    (hf : complexity interpretation (single f) ≤ s) :
    ∃ w : List Bool, w.length = certLength k s ∧
      truthTableGen k s w = List.ofFn (MCSP.truthTable k f) := by
  obtain ⟨C, hC, hCsize⟩ := complexity_le_iff.mp hf
  obtain ⟨w, hwlen, -, heval⟩ := MCSP.exists_validCertificate_of_circuit C hCsize
  refine ⟨w, hwlen, ?_⟩
  rw [truthTableGen, BitString.enumList_eq_ofFn, List.map_ofFn]
  refine List.ofFn_inj.mpr (funext fun i => ?_)
  simp only [Function.comp_apply, MCSP.truthTable_apply]
  rw [heval ((BitString.equivFin k).symm i), Circuit.computes_single_iff.mp hC]

/-- **Soundness of the truth-table avoidance reduction**: any `2 ^ k`-bit string avoiding the range
of `truthTableGen k s` on `certLength k s`-bit certificates is the truth table of a Boolean function
requiring strictly more than `s` De Morgan gates. -/
theorem hardTruthTable_of_avoidRel {inst : HardTruthTableInstance} {T : List Bool}
    (hT : avoidRel (fun a : HardTruthTableInstance => certLength a.arity a.sizeBound)
      (fun a : HardTruthTableInstance => 2 ^ a.arity)
      (fun p => truthTableGen p.1.arity p.1.sizeBound p.2) inst T) :
    HardTruthTable inst T := by
  refine ⟨hT.1, not_le.mp fun hle => ?_⟩
  obtain ⟨w, hwlen, hwgen⟩ := exists_truthTableGen_eq_of_complexity_le hle
  apply hT.2 w hwlen
  dsimp only
  rw [hwgen, Equiv.apply_symm_apply, BitString.ofFn_ofList hT.1]

private theorem computableInPolyTime_httTwoPow :
    ComputableInPolyTime (fun inst : HardTruthTableInstance => 2 ^ inst.arity)
      encHardTruthTable encUnary :=
  (fst encUnary encUnary).comp
    (of_eq (f := fun inst : HardTruthTableInstance => (2 ^ inst.arity, inst.sizeBound))
      (encIn := encHardTruthTable) (encOut := encPair encUnary encUnary) fun _ => rfl)

private theorem computableInPolyTime_httSizeBound :
    ComputableInPolyTime HardTruthTableInstance.sizeBound encHardTruthTable encUnary :=
  (snd encUnary encUnary).comp
    (of_eq (f := fun inst : HardTruthTableInstance => (2 ^ inst.arity, inst.sizeBound))
      (encIn := encHardTruthTable) (encOut := encPair encUnary encUnary) fun _ => rfl)

private theorem computableInPolyTime_httArity :
    ComputableInPolyTime HardTruthTableInstance.arity encHardTruthTable encUnary := by
  have h := unary_log_two.comp computableInPolyTime_httTwoPow
  convert h using 1
  funext inst
  simp [Nat.log_pow Nat.one_lt_two]

private theorem computableInPolyTime_httCertLength :
    ComputableInPolyTime (fun inst : HardTruthTableInstance => certLength inst.arity inst.sizeBound)
      encHardTruthTable encUnary := by
  have hk := computableInPolyTime_httArity
  have hs := computableInPolyTime_httSizeBound
  unfold certLength
  fun_prop

/-- Evaluating `truthTableGen` on `(inst, w)` is computable in polynomial time in the unary
truth-table length `2 ^ inst.arity`. -/
theorem computableInPolyTime_truthTableGen :
    ComputableInPolyTime
      (fun p : HardTruthTableInstance × List Bool => truthTableGen p.1.arity p.1.sizeBound p.2)
      (encPair encHardTruthTable encBits) encBits := by
  have hk : ComputableInPolyTime (fun p : HardTruthTableInstance × List Bool => p.1.arity)
      (encPair encHardTruthTable encBits) encUnary :=
    computableInPolyTime_httArity.comp (fst encHardTruthTable encBits)
  have hs : ComputableInPolyTime (fun p : HardTruthTableInstance × List Bool => p.1.sizeBound)
      (encPair encHardTruthTable encBits) encUnary :=
    computableInPolyTime_httSizeBound.comp (fst encHardTruthTable encBits)
  have h2k : ComputableInPolyTime (fun p : HardTruthTableInstance × List Bool => 2 ^ p.1.arity)
      (encPair encHardTruthTable encBits) encUnary :=
    computableInPolyTime_httTwoPow.comp (fst encHardTruthTable encBits)
  have henum : ComputableInPolyTime
      (fun p : HardTruthTableInstance × List Bool => BitString.enumList p.1.arity)
      (encPair encHardTruthTable encBits) (encList encBits) :=
    bitsEnumList_of_polyBounded hk (polyBounded h2k)
  have heval : ComputableInPolyTime
      (fun q : (HardTruthTableInstance × List Bool) × List Bool =>
        MCSP.evalCertificate q.1.1.arity q.1.1.sizeBound q.1.2 q.2)
      (encPair (encPair encHardTruthTable encBits) encBits) encBool :=
    MCSP.computableInPolyTime_evalCertificate
      (hk.comp (fst _ _)) (hs.comp (fst _ _))
      ((snd encHardTruthTable encBits).comp (fst _ _)) (snd _ _)
  exact mapToBitsWithInput henum heval

/-- **Explicit Hard Truth Tables belong to `APEPP`.** -/
theorem HardTruthTable_mem_APEPP : HardTruthTable ∈ APEPP encHardTruthTable := by
  refine mem_APEPP.mpr ⟨fun a => certLength a.arity a.sizeBound, fun a => 2 ^ a.arity,
    fun p => truthTableGen p.1.arity p.1.sizeBound p.2,
    computableInPolyTime_httCertLength, computableInPolyTime_httTwoPow,
    computableInPolyTime_truthTableGen,
    fun a => a.hvalid, fun a _ _ => length_truthTableGen _ _ _, ?_⟩
  exact SearchReducible.of_isTotalSearch (isTotalSearch_avoidRel fun a => a.hvalid)
    ComputableInPolyTime.id' (snd encHardTruthTable encBits)
    fun _ _ hT => hardTruthTable_of_avoidRel hT

/-- **Explicit Hard Truth Tables reduce in polynomial time to `Avoid`.** -/
theorem HardTruthTable_searchReducible_Avoid :
    SearchReducible encHardTruthTable encAvoidInstance HardTruthTable Avoid :=
  Avoid_searchComplete.2 encHardTruthTable HardTruthTable HardTruthTable_mem_APEPP

/-- Every valid `HardTruthTableInstance` has a hard truth table (totality derived from `Avoid`). -/
theorem isTotalSearch_HardTruthTable : IsTotalSearch HardTruthTable :=
  HardTruthTable_searchReducible_Avoid.isTotalSearch isTotalSearch_Avoid

/-- Every input arity `k` admits a valid `HardTruthTableInstance` at threshold `s = 0`. -/
def HardTruthTableInstance.ofZero (k : ℕ) : HardTruthTableInstance where
  arity := k
  sizeBound := 0
  hvalid := by simpa [certLength] using Nat.lt_two_pow_self (n := k)

private theorem two_mul_add_five_le_two_pow_half : ∀ k : ℕ, 10 ≤ k → 2 * k + 5 ≤ 2 ^ (k / 2)
  | k, hk => by
      have haux : ∀ m : ℕ, 5 ≤ m → 4 * m + 7 ≤ 2 ^ m := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
            rcases eq_or_lt_of_le (Nat.le_of_lt_succ (by omega : 4 < m + 1)) with rfl | hlt
            · decide
            · have hih := ih hlt
              rw [pow_succ]
              omega
      have hm : 5 ≤ k / 2 := by omega
      have h := haux (k / 2) hm
      omega

/-- **Exponential hard-truth-table family**: for every `k ≥ 10`, the gate threshold
`s = 2 ^ (k / 2) / 4` satisfies `certLength k s < 2 ^ k`, giving an infinite family of
`HardTruthTableInstance`s with `Ω(2 ^ (k / 2))` circuit complexity reduced to `Avoid`. -/
def HardTruthTableInstance.ofExp (k : ℕ) (hk : 10 ≤ k) : HardTruthTableInstance where
  arity := k
  sizeBound := 2 ^ (k / 2) / 4
  hvalid := by
    set h := 2 ^ (k / 2)
    set s := h / 4
    have h4s : 4 * s ≤ h := Nat.mul_div_le h 4
    have hh2 : h * h ≤ 2 ^ k := by
      calc h * h = 2 ^ (k / 2 + k / 2) := (pow_add 2 (k / 2) (k / 2)).symm
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hlin : 2 * k + 5 ≤ h := two_mul_add_five_le_two_pow_half k hk
    have hh_pos : 32 ≤ h := by
      have : 2 ^ 5 ≤ 2 ^ (k / 2) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hcert : certLength k s = 2 * s * s + (2 * k + 5) * s + k := by
      unfold certLength
      ring
    have h1 : 8 * (2 * s * s) ≤ h * h := by nlinarith
    have h2 : 4 * ((2 * k + 5) * s) ≤ h * h := by nlinarith
    have h3 : 8 * k < h * h := by nlinarith
    rw [hcert]
    omega

end HardTruthTables

/-! ### : Reduction from explicit rigid matrices over `ZMod 2` to `Avoid` -/

section RigidMatrices

attribute [local irreducible] ComputableInPolyTime

/-- Input bit-length of the low-rank-plus-sparse matrix generator over `ZMod 2` for `n × n`
matrices of target rank `r` and at most `t` sparse perturbations: `2 * n * r` bits for the
rank-`r` factors `U, Vᵀ`, plus `2 * (Nat.log 2 n + 1)` bits per sparse coordinate pair. -/
def rigidInputLen (n r t : ℕ) : ℕ :=
  2 * n * r + t * (2 * (Nat.log 2 n + 1))

/-- An instance of the **Explicit Rigid Matrix** search problem over `ZMod 2`: matrix dimension
`dim`, target rank `rankBound`, and sparsity threshold `sparsityBound` such that the low-rank-
plus-sparse representation is strictly shorter than `dim * dim` bits. -/
structure RigidMatrixInstance where
  /-- Matrix dimension `n` (producing an `n × n` matrix over `ZMod 2`). -/
  dim : ℕ
  /-- Target rank `r`. -/
  rankBound : ℕ
  /-- Sparsity threshold `t`: solutions have rigidity strictly greater than `t` at rank `r`. -/
  sparsityBound : ℕ
  /-- Witness that the low-rank-plus-sparse description is strictly shorter than `n * n` bits. -/
  hvalid : rigidInputLen dim rankBound sparsityBound < dim * dim

theorem RigidMatrixInstance.ext {a b : RigidMatrixInstance}
    (hd : a.dim = b.dim) (hr : a.rankBound = b.rankBound)
    (hs : a.sparsityBound = b.sparsityBound) : a = b := by
  cases a; cases b; cases hd; cases hr; cases hs; rfl

/-- Binary encoding of a `RigidMatrixInstance` as `(dim, rankBound, sparsityBound)` in unary
(linear in `dim * dim`, the size of the output matrix). -/
def encRigidMatrix : RigidMatrixInstance ↪ List Bool :=
  ⟨fun inst => encPair encUnary (encPair encUnary encUnary)
      (inst.dim, inst.rankBound, inst.sparsityBound), by
    intro a b h
    have h1 := (encPair encUnary (encPair encUnary encUnary)).injective h
    exact RigidMatrixInstance.ext (congrArg Prod.fst h1) (congrArg (fun p => p.2.1) h1)
      (congrArg (fun p => p.2.2) h1)⟩

theorem encRigidMatrix_apply (inst : RigidMatrixInstance) :
    encRigidMatrix inst =
      encPair encUnary (encPair encUnary encUnary) (inst.dim, inst.rankBound, inst.sparsityBound) :=
  rfl

/-- Decode an `n * n`-bit row-major list as an `n × n` matrix over `ZMod 2`. -/
def listToMatrix (n : ℕ) (bits : List Bool) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j => BitString.bitEquiv.symm (bits.getD (i.val * n + j.val) false)

/-- **Explicit Rigid Matrix search problem (`RigidMatrix`)**: given `(n, r, t)` with
`rigidInputLen n r t < n * n`, find an `n * n`-bit string encoding an `n × n` matrix over `ZMod 2`
whose rigidity at target rank `r` strictly exceeds `t`. -/
def RigidMatrix (inst : RigidMatrixInstance) (y : List Bool) : Prop :=
  y.length = inst.dim * inst.dim ∧
    inst.sparsityBound < (listToMatrix inst.dim y).rigidity inst.rankBound

/-- Single entry `(i, j)` of the low-rank-plus-sparse generator over `ZMod 2`: `x` stores an
`n × r` factor `U` (row-major, `n * r` bits), an `n × r` factor `Vᵀ` (row-major, `n * r` bits),
and `t` coordinate pairs encoded in `Nat.log 2 n + 1` bits each. -/
def rigidEntry (n r t : ℕ) (x : List Bool) (i j : ℕ) : Bool :=
  let uBits := x.take (n * r)
  let vBits := (x.drop (n * r)).take (n * r)
  let sBits := x.drop (2 * n * r)
  let b := Nat.log 2 n + 1
  let lowRank := BitString.listDot (BitString.listRow r i uBits) (BitString.listRow r j vBits)
  let hits := (BitString.listRows t (2 * b) sBits).map fun chunk =>
    decide (BitString.boundedBinaryValue n (chunk.take b) = i ∧
      BitString.boundedBinaryValue n (chunk.drop b) = j)
  let sparse := BitString.listDot hits (List.replicate t true)
  lowRank ^^ sparse

/-- Flattened row-major `n * n`-bit output of the low-rank-plus-sparse matrix generator. -/
def rigidMatrixGen (n r t : ℕ) (x : List Bool) : List Bool :=
  (List.range n).flatMap fun i => (List.range n).map fun j => rigidEntry n r t x i j

@[simp]
theorem length_rigidMatrixGen (n r t : ℕ) (x : List Bool) :
    (rigidMatrixGen n r t x).length = n * n := by
  simp [rigidMatrixGen, List.length_flatMap]

private theorem getD_flatMap_range {n : ℕ} (f : ℕ → ℕ → Bool) (i j : Fin n) :
    ((List.range n).flatMap fun a => (List.range n).map fun b => f a b).getD
      (i.val * n + j.val) false = f i.val j.val := by
  have hrow : ∀ a ∈ List.range n, ((List.range n).map fun b => f a b).length = n := by
    intro a _; simp
  have hrow_eq :
      BitString.listRow n i.val
        ((List.range n).flatMap fun a => (List.range n).map fun b => f a b) =
      (List.range n).map fun b => f i.val b := by
    have hflat := BitString.listRow_flatMap_append (width := n)
      (fun a => (List.range n).map fun b => f a b) (List.range n) hrow []
      i.val (by simp [i.isLt])
    simpa only [List.append_nil, List.getElem_range] using hflat
  have hget := BitString.getD_listRow (width := n) (row := i.val)
    (word := (List.range n).flatMap fun a => (List.range n).map fun b => f a b) j.isLt
  rw [hrow_eq] at hget
  rw [← hget]
  simp [List.getD_eq_getElem?_getD, j.isLt]

/-- Rank factorization to any target rank `r ≥ B.rank`: every `n × n` matrix of rank at most `r`
over a field factors as `U * V` with `U : Matrix (Fin n) (Fin r) K` and
`V : Matrix (Fin r) (Fin n) K`. -/
theorem exists_eq_mul_of_rank_le {n r : ℕ} {K : Type*} [Field K]
    {B : Matrix (Fin n) (Fin n) K} (hB : B.rank ≤ r) :
    ∃ (U : Matrix (Fin n) (Fin r) K) (V : Matrix (Fin r) (Fin n) K), B = U * V := by
  obtain ⟨C, D, hCD⟩ := B.exists_eq_mul_rank
  let U : Matrix (Fin n) (Fin r) K := Matrix.of fun i k =>
    if hk : k.val < B.rank then C i ⟨k.val, hk⟩ else 0
  let V : Matrix (Fin r) (Fin n) K := Matrix.of fun k j =>
    if hk : k.val < B.rank then D ⟨k.val, hk⟩ j else 0
  refine ⟨U, V, ?_⟩
  rw [hCD]
  ext i j
  simp only [Matrix.mul_apply, U, V, Matrix.of_apply]
  symm
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun k : Fin r => k.val < B.rank)
    (Finset.subset_univ _)]
  · refine Finset.sum_bij (fun k hk => (⟨k.val, (Finset.mem_filter.mp hk).2⟩ : Fin B.rank))
      ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_univ _
    · intro k₁ _ k₂ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro k _
      exact ⟨⟨k.val, lt_of_lt_of_le k.isLt hB⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩
    · intro k hk
      have hlt : k.val < B.rank := (Finset.mem_filter.mp hk).2
      simp [hlt]
  · intro k _ hk
    have hge : ¬ k.val < B.rank := by simpa using hk
    simp [hge]

private theorem listDot_replicate_true :
    ∀ (l : List Bool) {t : ℕ}, l.length ≤ t →
      BitString.listDot l (List.replicate t true) = l.foldl Bool.xor false
  | [], _, _ => rfl
  | b :: bs, 0, h => by simp at h
  | b :: bs, t + 1, h => by
      have hzip : ∀ (xs : List Bool) (m : ℕ), xs.length ≤ m →
          xs.zipWith Bool.and (List.replicate m true) = xs := by
        intro xs
        induction xs with
        | nil => intro _ _; rfl
        | cons x xs ih =>
            intro m hm
            cases m with
            | zero => simp at hm
            | succ m =>
                simp only [List.replicate_succ, List.zipWith_cons_cons, Bool.and_true]
                exact congrArg (List.cons x) (ih m (Nat.le_of_succ_le_succ hm))
      unfold BitString.listDot
      rw [hzip (b :: bs) (t + 1) h]

private theorem foldl_xor_cons_init (a : Bool) (l : List Bool) :
    l.foldl Bool.xor a = (a ^^ l.foldl Bool.xor false) := by
  induction l generalizing a with
  | nil => simp
  | cons b bs ih =>
      simp only [List.foldl_cons, Bool.false_xor]
      rw [ih (a ^^ b), ih b, Bool.xor_assoc]

private theorem foldl_xor_append (l₁ l₂ : List Bool) :
    (l₁ ++ l₂).foldl Bool.xor false =
      (l₁.foldl Bool.xor false ^^ l₂.foldl Bool.xor false) := by
  rw [List.foldl_append, foldl_xor_cons_init]

private theorem foldl_xor_eq_false_of_forall {l : List Bool} (hl : ∀ b ∈ l, b = false) :
    l.foldl Bool.xor false = false := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
      have hb : b = false := hl b List.mem_cons_self
      simp only [List.foldl_cons, hb, Bool.false_xor]
      exact ih fun x hx => hl x (List.mem_cons_of_mem b hx)

private theorem foldl_xor_map_decide_eq {α : Type*} [DecidableEq α] :
    ∀ {L : List α}, L.Nodup → ∀ q : α,
      (L.map fun p => decide (p = q)).foldl Bool.xor false = decide (q ∈ L)
  | [], _, _ => rfl
  | a :: L, hnd, q => by
      obtain ⟨haL, hndL⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.foldl_cons, Bool.false_xor]
      rw [foldl_xor_cons_init, foldl_xor_map_decide_eq hndL q]
      by_cases haq : a = q
      · subst haq
        simp [haL]
      · simp [haq, Ne.symm haq]

private theorem length_binaryWord_of_lt_pow {w a : ℕ} (ha : a < 2 ^ w) :
    (BitString.binaryWord w a).length = w :=
  BitString.length_binaryWord ha

/-- Every `n × n` matrix over `ZMod 2` of rigidity at most `t` at target rank `r` is produced by
`rigidMatrixGen n r t` from some input string of length `rigidInputLen n r t`. -/
theorem exists_rigidMatrixGen_eq_of_rigidity_le {n r t : ℕ}
    {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hA : A.rigidity r ≤ t) :
    ∃ x : List Bool, x.length = rigidInputLen n r t ∧
      listToMatrix n (rigidMatrixGen n r t x) = A := by
  obtain ⟨B, hBrank, hAB⟩ := Matrix.exists_rigidity_eq A r
  obtain ⟨U, V, rfl⟩ := exists_eq_mul_of_rank_le hBrank
  -- Encode U row-major and V column-major.
  let uRows : List (List Bool) :=
    List.ofFn fun i : Fin n => List.ofFn fun k : Fin r => BitString.bitEquiv (U i k)
  let vRows : List (List Bool) :=
    List.ofFn fun j : Fin n => List.ofFn fun k : Fin r => BitString.bitEquiv (V k j)
  let uBits : List Bool := uRows.flatten
  let vBits : List Bool := vRows.flatten
  have huLen : uBits.length = n * r := by
    simp [uBits, uRows, List.length_flatten, List.map_ofFn, Function.comp_def]
  have hvLen : vBits.length = n * r := by
    simp [vBits, vRows, List.length_flatten, List.map_ofFn, Function.comp_def]
  -- Collect the differing positions between A and U * V as a duplicate-free list of length ≤ t.
  let diffSet : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n => A p.1 p.2 ≠ (U * V) p.1 p.2
  have hdiffCard : diffSet.card ≤ t := by
    rw [← Matrix.diffCount_eq_card_filter, hAB]
    exact hA
  let diffList : List (Fin n × Fin n) := diffSet.toList
  have hdiffLen : diffList.length ≤ t := by
    simpa [diffList] using hdiffCard
  have hdiffNodup : diffList.Nodup := Finset.nodup_toList diffSet
  let b := Nat.log 2 n + 1
  have hn_lt : n < 2 ^ b := Nat.lt_pow_succ_log_self Nat.one_lt_two n
  let encPairCoord : ℕ × ℕ → List Bool :=
    fun p => BitString.binaryWord b p.1 ++ BitString.binaryWord b p.2
  let sRows : List (List Bool) :=
    diffList.map (fun p => encPairCoord (p.1.val, p.2.val)) ++
      List.replicate (t - diffList.length) (encPairCoord (n, n))
  let sBits : List Bool := sRows.flatten
  have hsRowLen : ∀ row ∈ sRows, row.length = 2 * b := by
    intro row hrow
    simp only [sRows, List.mem_append, List.mem_map, List.mem_replicate] at hrow
    rcases hrow with ⟨⟨i, j⟩, -, rfl⟩ | ⟨-, rfl⟩
    · simp only [encPairCoord, List.length_append,
        length_binaryWord_of_lt_pow (lt_trans i.isLt hn_lt),
        length_binaryWord_of_lt_pow (lt_trans j.isLt hn_lt)]
      omega
    · simp only [encPairCoord, List.length_append, length_binaryWord_of_lt_pow hn_lt]
      omega
  have hsRowsCard : sRows.length = t := by
    simp only [sRows, List.length_append, List.length_map, List.length_replicate]
    omega
  have hsLen : sBits.length = t * (2 * b) := by
    have hmap : sRows.map List.length = List.replicate sRows.length (2 * b) := by
      refine List.ext_getElem (by simp) fun k hk _ => ?_
      have hk' : k < sRows.length := by simpa using hk
      simp only [List.getElem_map, List.getElem_replicate]
      exact hsRowLen sRows[k] (List.getElem_mem hk')
    simp only [sBits, List.length_flatten, hmap, List.sum_replicate, smul_eq_mul, hsRowsCard]
  let x : List Bool := uBits ++ vBits ++ sBits
  have hxLen : x.length = rigidInputLen n r t := by
    simp only [x, rigidInputLen, List.length_append, huLen, hvLen, hsLen, b]
    ring
  refine ⟨x, hxLen, ?_⟩
  ext i j
  simp only [listToMatrix, Matrix.of_apply, rigidMatrixGen]
  rw [getD_flatMap_range]
  -- Unfold rigidEntry on x = uBits ++ vBits ++ sBits.
  have hx_u : x.take (n * r) = uBits := by
    simp only [x, List.append_assoc]
    exact List.take_left' huLen
  have hx_v : (x.drop (n * r)).take (n * r) = vBits := by
    simp only [x, List.append_assoc]
    rw [List.drop_left' huLen, List.take_left' hvLen]
  have hx_s : x.drop (2 * n * r) = sBits := by
    have huv : (uBits ++ vBits).length = 2 * n * r := by
      simp only [List.length_append, huLen, hvLen]
      ring
    exact List.drop_left' huv
  -- Low-rank bit matches bitEquiv ((U * V) i j).
  have huRow : BitString.listRow r i.val uBits =
      List.ofFn fun k : Fin r => BitString.bitEquiv (U i k) :=
    BitString.listRow_flatten_ofFn (fun i' : Fin n => List.ofFn fun k : Fin r =>
      BitString.bitEquiv (U i' k)) (fun _ => List.length_ofFn) i
  have hvRow : BitString.listRow r j.val vBits =
      List.ofFn fun k : Fin r => BitString.bitEquiv (V k j) :=
    BitString.listRow_flatten_ofFn (fun j' : Fin n => List.ofFn fun k : Fin r =>
      BitString.bitEquiv (V k j')) (fun _ => List.length_ofFn) j
  have hlow : BitString.listDot (BitString.listRow r i.val uBits)
      (BitString.listRow r j.val vBits) = BitString.bitEquiv ((U * V) i j) := by
    rw [huRow, hvRow, BitString.listDot_ofFn]
    simp only [dotProduct, Matrix.mul_apply, map_sum, map_mul]
  -- Sparse rows recover sRows.
  have hsRows_eq : BitString.listRows t (2 * b) sBits = sRows := by
    rw [← hsRowsCard]
    exact BitString.listRows_flatten sRows hsRowLen
  -- Evaluate hit predicate on each row of sRows.
  have hhit_coord : ∀ a c : ℕ, a < n → c < n →
      decide (BitString.boundedBinaryValue n ((encPairCoord (a, c)).take b) = i.val ∧
        BitString.boundedBinaryValue n ((encPairCoord (a, c)).drop b) = j.val) =
      decide (a = i.val ∧ c = j.val) := by
    intro a c ha hc
    have hba := length_binaryWord_of_lt_pow (lt_trans ha hn_lt)
    simp only [encPairCoord, List.take_left' hba, List.drop_left' hba,
      BitString.boundedBinaryValue_eq, BitString.binaryValue_binaryWord,
      Nat.min_eq_right ha.le, Nat.min_eq_right hc.le]
  have hhit_pad :
      decide (BitString.boundedBinaryValue n ((encPairCoord (n, n)).take b) = i.val ∧
        BitString.boundedBinaryValue n ((encPairCoord (n, n)).drop b) = j.val) = false := by
    have hbn := length_binaryWord_of_lt_pow hn_lt
    simp only [encPairCoord, List.take_left' hbn, List.drop_left' hbn,
      BitString.boundedBinaryValue_eq, BitString.binaryValue_binaryWord, Nat.min_self,
      decide_eq_false_iff_not, not_and]
    intro h
    exact absurd h (Nat.ne_of_gt i.isLt)
  have hhits_eq :
      (sRows.map fun chunk =>
        decide (BitString.boundedBinaryValue n (chunk.take b) = i.val ∧
          BitString.boundedBinaryValue n (chunk.drop b) = j.val)) =
      diffList.map (fun p => decide (p = (i, j))) ++
        List.replicate (t - diffList.length) false := by
    simp only [sRows, List.map_append, List.map_map, List.map_replicate, hhit_pad]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, hhit_coord p.1.val p.2.val p.1.isLt p.2.isLt,
      Prod.ext_iff, Fin.ext_iff]
  have hsparse :
      BitString.listDot
        ((BitString.listRows t (2 * b) sBits).map fun chunk =>
          decide (BitString.boundedBinaryValue n (chunk.take b) = i.val ∧
            BitString.boundedBinaryValue n (chunk.drop b) = j.val))
        (List.replicate t true) = decide (A i j ≠ (U * V) i j) := by
    rw [hsRows_eq, listDot_replicate_true _ (by simp [hsRowsCard]), hhits_eq, foldl_xor_append,
      foldl_xor_map_decide_eq hdiffNodup (i, j),
      foldl_xor_eq_false_of_forall (fun _ hb => List.eq_of_mem_replicate hb), Bool.xor_false]
    simp only [diffList, Finset.mem_toList, diffSet, Finset.mem_filter, Finset.mem_univ, true_and]
  -- Combine lowRank ^^ sparse and decode back to ZMod 2.
  have hentry : rigidEntry n r t x i.val j.val =
      (BitString.bitEquiv ((U * V) i j) ^^ decide (A i j ≠ (U * V) i j)) := by
    simp only [rigidEntry, hx_u, hx_v, hx_s]
    rw [hlow, hsparse]
  rw [hentry]
  have hzmod : ∀ (a c : ZMod 2),
      BitString.bitEquiv.symm (BitString.bitEquiv c ^^ decide (a ≠ c)) = a := by
    decide
  exact hzmod (A i j) ((U * V) i j)

/-- **Soundness of the rigid-matrix avoidance reduction**: any `n * n`-bit string avoiding the
range of `rigidMatrixGen n r t` on inputs of length `rigidInputLen n r t` decodes to an `n × n`
matrix over `ZMod 2` of rigidity strictly greater than `t` at target rank `r`. -/
theorem rigidMatrix_of_avoidRel {inst : RigidMatrixInstance} {y : List Bool}
    (hy : avoidRel (fun a : RigidMatrixInstance => rigidInputLen a.dim a.rankBound a.sparsityBound)
      (fun a : RigidMatrixInstance => a.dim * a.dim)
      (fun p => rigidMatrixGen p.1.dim p.1.rankBound p.1.sparsityBound p.2) inst y) :
    RigidMatrix inst y := by
  refine ⟨hy.1, not_le.mp fun hle => ?_⟩
  obtain ⟨x, hxlen, hmat⟩ := exists_rigidMatrixGen_eq_of_rigidity_le hle
  apply hy.2 x hxlen
  refine List.ext_getElem (by rw [length_rigidMatrixGen, hy.1]) fun k hk1 hk2 => ?_
  have hdim_pos : 0 < inst.dim := Nat.pos_of_ne_zero fun h0 => by
    rw [length_rigidMatrixGen, h0, zero_mul] at hk1
    exact Nat.not_lt_zero k hk1
  have hdiv : k / inst.dim < inst.dim := by
    rw [length_rigidMatrixGen] at hk1
    exact Nat.div_lt_of_lt_mul hk1
  have hmod : k % inst.dim < inst.dim := Nat.mod_lt k hdim_pos
  let i : Fin inst.dim := ⟨k / inst.dim, hdiv⟩
  let j : Fin inst.dim := ⟨k % inst.dim, hmod⟩
  have hk_eq : i.val * inst.dim + j.val = k := by
    dsimp only [i, j]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod k inst.dim
  have hij := congrArg (fun M => BitString.bitEquiv (M i j)) hmat
  simp only [listToMatrix, Matrix.of_apply, hk_eq, RingEquiv.apply_symm_apply] at hij
  simpa only [List.getD_eq_getElem _ _ hk1, List.getD_eq_getElem _ _ hk2] using hij

private theorem computableInPolyTime_rigidDim :
    ComputableInPolyTime RigidMatrixInstance.dim encRigidMatrix encUnary :=
  (fst encUnary (encPair encUnary encUnary)).comp
    (of_eq (f := fun inst : RigidMatrixInstance => (inst.dim, inst.rankBound, inst.sparsityBound))
      (encIn := encRigidMatrix) (encOut := encPair encUnary (encPair encUnary encUnary))
      fun _ => rfl)

private theorem computableInPolyTime_rigidRank :
    ComputableInPolyTime RigidMatrixInstance.rankBound encRigidMatrix encUnary :=
  ((fst encUnary encUnary).comp (snd encUnary (encPair encUnary encUnary))).comp
    (of_eq (f := fun inst : RigidMatrixInstance => (inst.dim, inst.rankBound, inst.sparsityBound))
      (encIn := encRigidMatrix) (encOut := encPair encUnary (encPair encUnary encUnary))
      fun _ => rfl)

private theorem computableInPolyTime_rigidSparsity :
    ComputableInPolyTime RigidMatrixInstance.sparsityBound encRigidMatrix encUnary :=
  ((snd encUnary encUnary).comp (snd encUnary (encPair encUnary encUnary))).comp
    (of_eq (f := fun inst : RigidMatrixInstance => (inst.dim, inst.rankBound, inst.sparsityBound))
      (encIn := encRigidMatrix) (encOut := encPair encUnary (encPair encUnary encUnary))
      fun _ => rfl)

private theorem computableInPolyTime_rigidInputLen :
    ComputableInPolyTime
      (fun inst : RigidMatrixInstance =>
        rigidInputLen inst.dim inst.rankBound inst.sparsityBound)
      encRigidMatrix encUnary := by
  have hn := computableInPolyTime_rigidDim
  have hr := computableInPolyTime_rigidRank
  have ht := computableInPolyTime_rigidSparsity
  unfold rigidInputLen
  fun_prop

private theorem computableInPolyTime_rigidEntry :
    ComputableInPolyTime
      (fun q : ((RigidMatrixInstance × List Bool) × ℕ) × ℕ =>
        rigidEntry q.1.1.1.dim q.1.1.1.rankBound q.1.1.1.sparsityBound q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encRigidMatrix encBits) encUnary) encUnary) encBool := by
  let encQ := encPair (encPair (encPair encRigidMatrix encBits) encUnary) encUnary
  have hinst : ComputableInPolyTime
      (fun q : ((RigidMatrixInstance × List Bool) × ℕ) × ℕ => q.1.1.1) encQ encRigidMatrix :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hx : ComputableInPolyTime
      (fun q : ((RigidMatrixInstance × List Bool) × ℕ) × ℕ => q.1.1.2) encQ encBits :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hi : ComputableInPolyTime
      (fun q : ((RigidMatrixInstance × List Bool) × ℕ) × ℕ => q.1.2) encQ encUnary :=
    (snd _ _).comp (fst _ _)
  have hj : ComputableInPolyTime
      (fun q : ((RigidMatrixInstance × List Bool) × ℕ) × ℕ => q.2) encQ encUnary :=
    snd _ _
  have hn : ComputableInPolyTime
      (fun q : ((RigidMatrixInstance × List Bool) × ℕ) × ℕ => q.1.1.1.dim) encQ encUnary :=
    computableInPolyTime_rigidDim.comp hinst
  have hr : ComputableInPolyTime
      (fun q : ((RigidMatrixInstance × List Bool) × ℕ) × ℕ => q.1.1.1.rankBound) encQ encUnary :=
    computableInPolyTime_rigidRank.comp hinst
  have ht : ComputableInPolyTime
      (fun q : ((RigidMatrixInstance × List Bool) × ℕ) × ℕ => q.1.1.1.sparsityBound)
      encQ encUnary :=
    computableInPolyTime_rigidSparsity.comp hinst
  have hb : ComputableInPolyTime
      (fun q : ((RigidMatrixInstance × List Bool) × ℕ) × ℕ => Nat.log 2 q.1.1.1.dim + 1)
      encQ encUnary := by
    fun_prop
  have huBits : ComputableInPolyTime
      (fun q : ((RigidMatrixInstance × List Bool) × ℕ) × ℕ =>
        q.1.1.2.take (q.1.1.1.dim * q.1.1.1.rankBound)) encQ encBits := by
    fun_prop
  have hvBits : ComputableInPolyTime
      (fun q : ((RigidMatrixInstance × List Bool) × ℕ) × ℕ =>
        (q.1.1.2.drop (q.1.1.1.dim * q.1.1.1.rankBound)).take (q.1.1.1.dim * q.1.1.1.rankBound))
      encQ encBits := by
    fun_prop
  have hsBits : ComputableInPolyTime
      (fun q : ((RigidMatrixInstance × List Bool) × ℕ) × ℕ =>
        q.1.1.2.drop (2 * q.1.1.1.dim * q.1.1.1.rankBound)) encQ encBits := by
    fun_prop
  have hlow : ComputableInPolyTime
      (fun q : ((RigidMatrixInstance × List Bool) × ℕ) × ℕ =>
        BitString.listDot
          (BitString.listRow q.1.1.1.rankBound q.1.2
            (q.1.1.2.take (q.1.1.1.dim * q.1.1.1.rankBound)))
          (BitString.listRow q.1.1.1.rankBound q.2
            ((q.1.1.2.drop (q.1.1.1.dim * q.1.1.1.rankBound)).take
              (q.1.1.1.dim * q.1.1.1.rankBound)))) encQ encBool :=
    bitsListDot (bitsRowWithInput hr hi huBits) (bitsRowWithInput hr hj hvBits)
  have hsRows : ComputableInPolyTime
      (fun q : ((RigidMatrixInstance × List Bool) × ℕ) × ℕ =>
        BitString.listRows q.1.1.1.sparsityBound (2 * (Nat.log 2 q.1.1.1.dim + 1))
          (q.1.1.2.drop (2 * q.1.1.1.dim * q.1.1.1.rankBound))) encQ (encList encBits) :=
    bitsRowsWithInput ht (by fun_prop) hsBits
  have hhit : ComputableInPolyTime
      (fun r : (((RigidMatrixInstance × List Bool) × ℕ) × ℕ) × List Bool =>
        decide (BitString.boundedBinaryValue r.1.1.1.1.dim
            (r.2.take (Nat.log 2 r.1.1.1.1.dim + 1)) = r.1.1.2 ∧
          BitString.boundedBinaryValue r.1.1.1.1.dim
            (r.2.drop (Nat.log 2 r.1.1.1.1.dim + 1)) = r.1.2))
      (encPair encQ encBits) encBool := by
    have hn' := hn.comp (fst encQ encBits)
    have hb' := hb.comp (fst encQ encBits)
    have hi' := hi.comp (fst encQ encBits)
    have hj' := hj.comp (fst encQ encBits)
    have hchunk := snd encQ encBits
    have hv1 : ComputableInPolyTime
        (fun r : (((RigidMatrixInstance × List Bool) × ℕ) × ℕ) × List Bool =>
          BitString.boundedBinaryValue r.1.1.1.1.dim
            (r.2.take (Nat.log 2 r.1.1.1.1.dim + 1)))
        (encPair encQ encBits) encUnary :=
      bitsBoundedBinaryValueWithInput hn' (bitsTakeWithInput hchunk hb')
    have hv2 : ComputableInPolyTime
        (fun r : (((RigidMatrixInstance × List Bool) × ℕ) × ℕ) × List Bool =>
          BitString.boundedBinaryValue r.1.1.1.1.dim
            (r.2.drop (Nat.log 2 r.1.1.1.1.dim + 1)))
        (encPair encQ encBits) encUnary :=
      bitsBoundedBinaryValueWithInput hn' (bitsDropWithInput hchunk hb')
    have hbe : (fun r : (((RigidMatrixInstance × List Bool) × ℕ) × ℕ) × List Bool =>
        decide (BitString.boundedBinaryValue r.1.1.1.1.dim
            (r.2.take (Nat.log 2 r.1.1.1.1.dim + 1)) = r.1.1.2 ∧
          BitString.boundedBinaryValue r.1.1.1.1.dim
            (r.2.drop (Nat.log 2 r.1.1.1.1.dim + 1)) = r.1.2)) =
        fun r =>
          decide (BitString.boundedBinaryValue r.1.1.1.1.dim
              (r.2.take (Nat.log 2 r.1.1.1.1.dim + 1)) = r.1.1.2) &&
          decide (BitString.boundedBinaryValue r.1.1.1.1.dim
              (r.2.drop (Nat.log 2 r.1.1.1.1.dim + 1)) = r.1.2) := by
      funext r
      simp
    rw [hbe]
    exact bool_and' (decide_eq' hv1 hi') (decide_eq' hv2 hj')
  have hhits : ComputableInPolyTime
      (fun q : ((RigidMatrixInstance × List Bool) × ℕ) × ℕ =>
        (BitString.listRows q.1.1.1.sparsityBound (2 * (Nat.log 2 q.1.1.1.dim + 1))
          (q.1.1.2.drop (2 * q.1.1.1.dim * q.1.1.1.rankBound))).map fun chunk =>
          decide (BitString.boundedBinaryValue q.1.1.1.dim
              (chunk.take (Nat.log 2 q.1.1.1.dim + 1)) = q.1.2 ∧
            BitString.boundedBinaryValue q.1.1.1.dim
              (chunk.drop (Nat.log 2 q.1.1.1.dim + 1)) = q.2))
      encQ encBits :=
    mapToBitsWithInput hsRows hhit
  have hsparse : ComputableInPolyTime
      (fun q : ((RigidMatrixInstance × List Bool) × ℕ) × ℕ =>
        BitString.listDot
          ((BitString.listRows q.1.1.1.sparsityBound (2 * (Nat.log 2 q.1.1.1.dim + 1))
            (q.1.1.2.drop (2 * q.1.1.1.dim * q.1.1.1.rankBound))).map fun chunk =>
            decide (BitString.boundedBinaryValue q.1.1.1.dim
                (chunk.take (Nat.log 2 q.1.1.1.dim + 1)) = q.1.2 ∧
              BitString.boundedBinaryValue q.1.1.1.dim
                (chunk.drop (Nat.log 2 q.1.1.1.dim + 1)) = q.2))
          (List.replicate q.1.1.1.sparsityBound true)) encQ encBool :=
    bitsListDot hhits ((bitsReplicate true).comp ht)
  unfold rigidEntry
  exact bool_xor.comp (hlow.prod hsparse)

/-- Evaluating `rigidMatrixGen` is computable in polynomial time in the unary dimension `n`. -/
theorem computableInPolyTime_rigidMatrixGen :
    ComputableInPolyTime
      (fun p : RigidMatrixInstance × List Bool =>
        rigidMatrixGen p.1.dim p.1.rankBound p.1.sparsityBound p.2)
      (encPair encRigidMatrix encBits) encBits := by
  have hn : ComputableInPolyTime (fun p : RigidMatrixInstance × List Bool => p.1.dim)
      (encPair encRigidMatrix encBits) encUnary :=
    computableInPolyTime_rigidDim.comp (fst encRigidMatrix encBits)
  have hrow : ComputableInPolyTime
      (fun r : (RigidMatrixInstance × List Bool) × ℕ =>
        (List.range r.1.1.dim).map fun j =>
          rigidEntry r.1.1.dim r.1.1.rankBound r.1.1.sparsityBound r.1.2 r.2 j)
      (encPair (encPair encRigidMatrix encBits) encUnary) encBits :=
    mapToBitsWithInput (range.comp (hn.comp (fst _ _))) computableInPolyTime_rigidEntry
  exact flatMapToBitsWithInput (range.comp hn) hrow

/-- **Explicit Rigid Matrices over `ZMod 2` belong to `APEPP`.** -/
theorem RigidMatrix_mem_APEPP : RigidMatrix ∈ APEPP encRigidMatrix := by
  refine mem_APEPP.mpr ⟨fun a => rigidInputLen a.dim a.rankBound a.sparsityBound,
    fun a => a.dim * a.dim,
    fun p => rigidMatrixGen p.1.dim p.1.rankBound p.1.sparsityBound p.2,
    computableInPolyTime_rigidInputLen,
    by have hn := computableInPolyTime_rigidDim; fun_prop,
    computableInPolyTime_rigidMatrixGen,
    fun a => a.hvalid, fun a _ _ => length_rigidMatrixGen _ _ _ _, ?_⟩
  exact SearchReducible.of_isTotalSearch (isTotalSearch_avoidRel fun a => a.hvalid)
    ComputableInPolyTime.id' (snd encRigidMatrix encBits)
    fun _ _ hy => rigidMatrix_of_avoidRel hy

/-- **Explicit Rigid Matrices over `ZMod 2` reduce in polynomial time to `Avoid`.** -/
theorem RigidMatrix_searchReducible_Avoid :
    SearchReducible encRigidMatrix encAvoidInstance RigidMatrix Avoid :=
  Avoid_searchComplete.2 encRigidMatrix RigidMatrix RigidMatrix_mem_APEPP

/-- Every valid `RigidMatrixInstance` has a rigid matrix solution (totality derived from
`Avoid`). -/
theorem isTotalSearch_RigidMatrix : IsTotalSearch RigidMatrix :=
  RigidMatrix_searchReducible_Avoid.isTotalSearch isTotalSearch_Avoid

/-- **Linear-rank rigid matrix family**: for every `n ≥ 1`, target rank `r = n / 4` and sparsity
threshold `t = n * n / (5 * (Nat.log 2 n + 1))` satisfy `rigidInputLen n r t < n * n`, yielding
an infinite family of `RigidMatrixInstance`s with linear rank `Ω(n)` and rigidity
`Ω(n ^ 2 / log n)` reduced to `Avoid`. -/
def RigidMatrixInstance.valiantFamily (n : ℕ) (hn : 1 ≤ n) : RigidMatrixInstance where
  dim := n
  rankBound := n / 4
  sparsityBound := n * n / (5 * (Nat.log 2 n + 1))
  hvalid := by
    unfold rigidInputLen
    set L := Nat.log 2 n + 1
    have h4 : 4 * (n / 4) ≤ n := Nat.mul_div_le n 4
    have h5 : (5 * L) * (n * n / (5 * L)) ≤ n * n := Nat.mul_div_le (n * n) (5 * L)
    have hpos : 1 ≤ n * n := Nat.mul_pos hn hn
    nlinarith

end RigidMatrices

/-! ### : Concrete non-vacuity witnesses -/

section ConcreteWitnesses

/-- The 1-to-2-bit duplicating wiring circuit `x ↦ (x, x)` as a concrete `AvoidInstance`. -/
def dupAvoidInstance : AvoidInstance :=
  AvoidInstance.ofCircuit (Circuit.wiring signature (fun _ : Fin 2 => (0 : Fin 1))) (by omega)

/-- `[false, true]` avoids the range of the duplicating circuit `x ↦ (x, x)`. -/
theorem dupAvoidInstance_sol : Avoid dupAvoidInstance [false, true] := by
  have heq : ([false, true] : List Bool) = List.ofFn (fun i : Fin 2 => decide (i.val = 1)) := by
    decide
  rw [heq, dupAvoidInstance, Avoid_ofCircuit_iff, avoidsRange_iff]
  intro x h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Circuit.eval_wiring, Function.comp_apply] at h0 h1
  rw [h0] at h1
  exact Bool.noConfusion h1

/-- `[false, false]` does not avoid the range of `x ↦ (x, x)` (hit by `x = fun _ => false`). -/
theorem dupAvoidInstance_not_sol : ¬ Avoid dupAvoidInstance [false, false] := by
  have heq : ([false, false] : List Bool) = List.ofFn (fun _ : Fin 2 => false) := by decide
  rw [heq, dupAvoidInstance, Avoid_ofCircuit_iff, avoidsRange_iff]
  push Not
  exact ⟨fun _ => false, funext fun _ => rfl⟩

/-- Concrete `EmptyInstance`: generator `x ↦ (x, x)` and first-coordinate projection
`(y₀, y₁) ↦ y₀`. -/
def dupEmptyInstance : EmptyInstance where
  inputLen := 1
  stretch := 0
  generator := (Circuit.wiring signature (fun _ : Fin 2 => (0 : Fin 1))).code
  inverter := (Circuit.wiring signature (fun _ : Fin 1 => (0 : Fin 2))).code

/-- `[false, true]` solves `dupEmptyInstance` because
`G (F [false, true]) = [false, false] ≠ [false, true]`. -/
theorem dupEmptyInstance_sol : Empty dupEmptyInstance [false, true] := by
  refine ⟨rfl, ?_⟩
  have hf : evalCircuitCode 1 dupEmptyInstance.inverter [false, true] = [false] := by
    have h1 : ([false, true] : List Bool) = List.ofFn (fun i : Fin 2 => decide (i.val = 1)) := by
      decide
    rw [h1, dupEmptyInstance, evalCircuitCode, evalCircuitOutputs_code,
      padBits_of_length_eq List.length_ofFn]
    decide
  have hg : evalCircuitCode 2 dupEmptyInstance.generator [false] = [false, false] := by
    have h1 : ([false] : List Bool) = List.ofFn (fun _ : Fin 1 => false) := by decide
    rw [h1, dupEmptyInstance, evalCircuitCode, evalCircuitOutputs_code,
      padBits_of_length_eq List.length_ofFn]
    decide
  change evalCircuitCode 2 dupEmptyInstance.generator
    (evalCircuitCode 1 dupEmptyInstance.inverter [false, true]) ≠ [false, true]
  rw [hf, hg]
  decide

/-- `[false, false]` does not solve `dupEmptyInstance` because
`G (F [false, false]) = [false, false]`. -/
theorem dupEmptyInstance_not_sol : ¬ Empty dupEmptyInstance [false, false] := by
  intro h
  apply h.2
  have hf : evalCircuitCode 1 dupEmptyInstance.inverter [false, false] = [false] := by
    have h1 : ([false, false] : List Bool) = List.ofFn (fun _ : Fin 2 => false) := by decide
    rw [h1, dupEmptyInstance, evalCircuitCode, evalCircuitOutputs_code,
      padBits_of_length_eq List.length_ofFn]
    decide
  have hg : evalCircuitCode 2 dupEmptyInstance.generator [false] = [false, false] := by
    have h1 : ([false] : List Bool) = List.ofFn (fun _ : Fin 1 => false) := by decide
    rw [h1, dupEmptyInstance, evalCircuitCode, evalCircuitOutputs_code,
      padBits_of_length_eq List.length_ofFn]
    decide
  change evalCircuitCode 2 dupEmptyInstance.generator
    (evalCircuitCode 1 dupEmptyInstance.inverter [false, false]) = [false, false]
  rw [hf, hg]

/-- Concrete small non-vacuous `HardTruthTableInstance` at arity `5` and threshold `1`
(`certLength 5 1 = 22 < 32 = 2 ^ 5`). -/
def concreteHardTruthTableInstance : HardTruthTableInstance where
  arity := 5
  sizeBound := 1
  hvalid := by decide

/-- Concrete small non-vacuous `RigidMatrixInstance` at dimension `4`, target rank `1`, and
sparsity `1` (`rigidInputLen 4 1 1 = 14 < 16 = 4 * 4`). -/
def concreteRigidMatrixInstance : RigidMatrixInstance :=
  RigidMatrixInstance.valiantFamily 4 (by omega)

theorem concreteRigidMatrixInstance_params :
    concreteRigidMatrixInstance.dim = 4 ∧
      concreteRigidMatrixInstance.rankBound = 1 ∧
      concreteRigidMatrixInstance.sparsityBound = 1 := by
  decide

end ConcreteWitnesses

end Cslib.Complexity
