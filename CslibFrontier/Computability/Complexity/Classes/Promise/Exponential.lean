module

public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Classes.Promise.Time

/-!
# Exponential-Time Promise Classes

This module defines the linear-exponential-time promise complexity classes `PromiseE` and
`PromiseBPE` on top of `Cslib.Complexity.E`, `Cslib.Complexity.promiseClass`, and
`Cslib.Complexity.PromiseBPTIME`, together with basic monotonicity and decision-problem
specialization lemmas.

## Main definitions

* `CslibFrontier.Complexity.PromiseE`: deterministic linear-exponential-time promise problems,
  defined as `promiseClass (E enc)`.
* `CslibFrontier.Complexity.PromiseBPE`: bounded-error probabilistic linear-exponential-time
  promise problems, defined as the union of `PromiseBPTIME enc (fun n => 2 ^ (d * n))` over `d`.

## Main results

* `CslibFrontier.Complexity.ofSet_mem_PromiseE`: a decision problem belongs to `PromiseE` iff it
  belongs to `E`.
* `CslibFrontier.Complexity.mem_PromiseBPE_of_subset`: shrinking either side of a promise preserves
  membership in `PromiseBPE`.
* `CslibFrontier.Complexity.ofSet_mem_PromiseBPE`: a decision problem belongs to `PromiseBPE` iff
  it belongs to `BPTIME enc (fun n => 2 ^ (d * n))` for some `d`.
-/

public section

namespace CslibFrontier.Complexity

open Cslib.Complexity

variable {α : Type*} {enc : α ↪ List Bool}

/-- Deterministic linear-exponential-time promise problems `Promise-E = promiseClass (E enc)`. -/
@[expose] def PromiseE (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  promiseClass (E enc)

/-- Bounded-error probabilistic linear-exponential-time promise problems `Promise-BPE`. -/
@[expose] def PromiseBPE (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  { Q | ∃ d : ℕ, Q ∈ PromiseBPTIME enc fun n => 2 ^ (d * n) }

/-- A decision problem belongs to `PromiseE` if and only if it belongs to `E`. -/
@[simp] theorem ofSet_mem_PromiseE {A : Set α} :
    PromiseProblem.ofSet A ∈ PromiseE enc ↔ A ∈ E enc :=
  ofSet_mem_promiseClass

/-- Shrinking either side of a promise preserves membership in `PromiseBPE`. -/
theorem mem_PromiseBPE_of_subset {Q Q' : PromiseProblem α} (hQ : Q ∈ PromiseBPE enc)
    (hyes : Q'.yes ⊆ Q.yes) (hno : Q'.no ⊆ Q.no) : Q' ∈ PromiseBPE enc :=
  let ⟨d, hd⟩ := hQ
  ⟨d, mem_PromiseBPTIME_of_subset hd hyes hno⟩

/-- On total decision problems, `PromiseBPE` specializes to linear-exponential `BPTIME`. -/
theorem ofSet_mem_PromiseBPE {A : Set α} :
    PromiseProblem.ofSet A ∈ PromiseBPE enc ↔
      ∃ d : ℕ, A ∈ BPTIME enc fun n => 2 ^ (d * n) := by
  simp only [PromiseBPE, Set.mem_ofPred_eq, ofSet_mem_PromiseBPTIME]

end CslibFrontier.Complexity
