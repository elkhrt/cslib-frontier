/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Complexity.Problems.NCL.Encoding

import CslibFrontier.Computability.Complexity.Problems.NCL.Hardness

/-!
# PSPACE-Hardness for Promise Problems

A promise problem `Y : PromiseProblem β` with instance encoding `encB : β ↪ List Bool` is
**PSPACE-hard** (`PSPACEHardPromise encB Y`) when every decision problem in `PSPACE` (over any
instance type and encoding) admits a deterministic polynomial-time promise reduction to `Y`.

This extends `Cslib.Complexity.PSPACEHard` from decision problems to promise and gap problems,
mirroring `Cslib.Complexity.PromiseProblem.NPHard` for `NP`.

## Main definitions

* `CslibFrontier.Complexity.PromiseProblem.PSPACEHardPromise`: polynomial-time promise
  PSPACE-hardness.

## Main results

* `CslibFrontier.Complexity.PromiseProblem.pspaceHardPromise_ofSet_iff`: on decision problems,
  promise PSPACE-hardness coincides with `Cslib.Complexity.PSPACEHard`.
* `CslibFrontier.Complexity.PromiseProblem.PSPACEHardPromise.trans`,
  `CslibFrontier.Complexity.PromiseProblem.PSPACEHardPromise.mono`: composition along
  polynomial-time promise reductions and monotonicity in the yes/no sets.
* `CslibFrontier.Complexity.PromiseProblem.pspaceHardPromise_of_polyTimeReducible_AndOrNCL`:
  a polynomial-time reduction from `AndOrNCL` establishes promise PSPACE-hardness.
-/

public section

namespace CslibFrontier.Complexity.PromiseProblem

open Cslib.Complexity Turing.MultiTapeTM

/-- A promise problem is **PSPACE-hard** when every decision problem in `PSPACE`, with any
encoding of its instances, reduces to it in polynomial time. -/
def PSPACEHardPromise {β : Type} (encB : β ↪ List Bool) (Y : PromiseProblem β) : Prop :=
  HardUnder (fun enc A Y => PromiseProblem.PolyTimeReducible enc encB (.ofSet A) Y) @PSPACE Y

/-- Characterization of `PSPACEHardPromise` in terms of `HardUnder`. -/
theorem pspaceHardPromise_iff_hardUnder {β : Type} {encB : β ↪ List Bool}
    {Y : PromiseProblem β} :
    PSPACEHardPromise encB Y ↔
      HardUnder (fun enc A Y => PromiseProblem.PolyTimeReducible enc encB (.ofSet A) Y)
        @PSPACE Y :=
  Iff.rfl

/-- On decision problems, promise PSPACE-hardness coincides with `Cslib.Complexity.PSPACEHard`. -/
theorem pspaceHardPromise_ofSet_iff {β : Type} {encB : β ↪ List Bool} {B : Set β} :
    PSPACEHardPromise encB (.ofSet B) ↔ PSPACEHard encB B :=
  ⟨fun h _ enc A hA => PromiseProblem.polyTimeReducible_ofSet_iff.1 (h enc A hA),
    fun h _ enc A hA => PromiseProblem.polyTimeReducible_ofSet_iff.2 (h enc A hA)⟩

/-- Promise PSPACE-hardness transfers along polynomial-time promise reductions. -/
theorem PSPACEHardPromise.trans {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {X : PromiseProblem α} {Y : PromiseProblem β}
    (hX : PSPACEHardPromise encA X) (h : PromiseProblem.PolyTimeReducible encA encB X Y) :
    PSPACEHardPromise encB Y :=
  HardUnder.trans (fun _ _ h' h'' => h'.trans h'') hX h

/-- Enlarging the yes and no sets preserves promise PSPACE-hardness. -/
theorem PSPACEHardPromise.mono {β : Type} {encB : β ↪ List Bool} {Y Y' : PromiseProblem β}
    (hY : PSPACEHardPromise encB Y) (hyes : Y.yes ⊆ Y'.yes) (hno : Y.no ⊆ Y'.no) :
    PSPACEHardPromise encB Y' :=
  hY.trans (.of_subset hyes hno)

/-- A polynomial-time reduction from `AndOrNCL` establishes promise PSPACE-hardness. -/
theorem pspaceHardPromise_of_polyTimeReducible_AndOrNCL {β : Type} {encB : β ↪ List Bool}
    {Y : PromiseProblem β}
    (h : PromiseProblem.PolyTimeReducible NCL.encAndOrNCL encB (.ofSet NCL.AndOrNCL) Y) :
    PSPACEHardPromise encB Y :=
  (pspaceHardPromise_ofSet_iff.2 NCL.AndOrNCL_pspaceHard).trans h

end CslibFrontier.Complexity.PromiseProblem
