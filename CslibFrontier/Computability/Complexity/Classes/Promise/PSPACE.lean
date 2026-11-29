module

public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Classes.Space

/-!
# PSPACE-Hardness for Promise Problems

This module defines polynomial-time many-one `PSPACE`-hardness for promise problems and provides
its basic closure and reduction lemmas.

## Main definitions

* `CslibFrontier.Computability.Complexity.PromisePSPACEHard`: a promise problem is `PSPACE`-hard
  when every language in `PSPACE` admits a polynomial-time many-one promise reduction to it.

## Main results

* `CslibFrontier.Computability.Complexity.PromisePSPACEHard.trans`: transitivity along
  polynomial-time promise reductions.
* `CslibFrontier.Computability.Complexity.PromisePSPACEHard.mono`: monotonicity under enlarging
  the yes- and no-sets of a promise problem.
* `CslibFrontier.Computability.Complexity.promisePSPACEHard_ofSet_iff`: equivalence with standard
  decision-problem `PSPACE`-hardness on `PromiseProblem.ofSet`.
* `CslibFrontier.Computability.Complexity.promisePSPACEHard_of_pspaceHard`: certifying
  `PSPACE`-hardness of a promise problem by reducing from a `PSPACE`-hard decision problem.
-/

public section

namespace CslibFrontier.Computability.Complexity

open Cslib.Complexity

/-- A promise problem `Y` is `PSPACE`-hard when every language in `PSPACE` reduces to `Y` in
polynomial time (`PromiseProblem.PolyTimeReducible` from `PromiseProblem.ofSet`). -/
@[expose] def PromisePSPACEHard {β : Type*} (encB : β ↪ List Bool) (Y : PromiseProblem β) : Prop :=
  HardUnder (fun enc A Y => PromiseProblem.PolyTimeReducible enc encB (PromiseProblem.ofSet A) Y)
    @PSPACE Y

/-- `PSPACE`-hardness of a promise problem transfers along polynomial-time promise reductions. -/
theorem PromisePSPACEHard.trans {α β : Type*} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {X : PromiseProblem α} {Y : PromiseProblem β}
    (hX : PromisePSPACEHard encA X)
    (hXY : PromiseProblem.PolyTimeReducible encA encB X Y) :
    PromisePSPACEHard encB Y :=
  HardUnder.trans (fun _ _ h₁ h₂ => h₁.trans h₂) hX hXY

/-- Enlarging the yes- and no-sets of a promise problem preserves `PSPACE`-hardness. -/
theorem PromisePSPACEHard.mono {β : Type*} {encB : β ↪ List Bool} {Y Y' : PromiseProblem β}
    (hY : PromisePSPACEHard encB Y) (hyes : Y.yes ⊆ Y'.yes) (hno : Y.no ⊆ Y'.no) :
    PromisePSPACEHard encB Y' :=
  hY.trans (.of_subset hyes hno)

/-- On decision problems, `PromisePSPACEHard` agrees with `Cslib.Complexity.PSPACEHard`. -/
theorem promisePSPACEHard_ofSet_iff {β : Type*} {encB : β ↪ List Bool} {B : Set β} :
    PromisePSPACEHard encB (PromiseProblem.ofSet B) ↔ PSPACEHard encB B :=
  ⟨fun h _ enc A hA => PromiseProblem.polyTimeReducible_ofSet_iff.1 (h enc A hA),
    fun h _ enc A hA => PromiseProblem.polyTimeReducible_ofSet_iff.2 (h enc A hA)⟩

/-- A polynomial-time promise reduction from a `PSPACE`-hard decision problem certifies
`PromisePSPACEHard`. -/
theorem promisePSPACEHard_of_pspaceHard {α β : Type*} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {A : Set α} {Y : PromiseProblem β}
    (hA : PSPACEHard encA A)
    (hred : PromiseProblem.PolyTimeReducible encA encB (PromiseProblem.ofSet A) Y) :
    PromisePSPACEHard encB Y :=
  (promisePSPACEHard_ofSet_iff.2 hA).trans hred

end CslibFrontier.Computability.Complexity
