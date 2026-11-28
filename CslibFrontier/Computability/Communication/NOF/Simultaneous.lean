module

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.RandomizedCost
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Equiv.Fin.Basic
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic

/-!
# Three-Party Simultaneous Number-on-Forehead Protocols and Local Independentization

In the three-party simultaneous Number-on-Forehead (NOF) communication model, players Alice, Bob,
and Charlie hold a joint input `(x, y, z) : X × Y × Z`, where Alice sees `(y, z)`, Bob sees
`(x, z)`, and Charlie sees `(x, y)`. Alice and Bob simultaneously transmit bit strings to Charlie,
who computes the output from both messages and `(x, y)`.

This module formalizes deterministic and public-coin randomized three-party simultaneous NOF
protocols (instantiating `Cslib.RandomizedCost`), together with **local independentization** over
finite subsets `S ⊆ X` and `T ⊆ Y`: by enumerating all messages over `T` and `S`, Alice's and
Bob's transcripts become functions of `z` alone while preserving outputs on `S × T × Z` and
scaling communication cost by `|T|` and `|S|`.

## Main definitions

* `CslibFrontier.Communication.NOF.Simultaneous.DetProtocol`: deterministic three-party
  simultaneous NOF protocols, with `commCost`, `run`, `randomizedCost`, and `distributionalError`.
* `CslibFrontier.Communication.NOF.Simultaneous.PublicCoin`: public-coin randomized protocols.
* `CslibFrontier.Communication.NOF.Simultaneous.ecomplexity`: public-coin randomized complexity.
* `CslibFrontier.Communication.NOF.Simultaneous.DetProtocol.localIndependentize`: local
  independentization with respect to `S : Finset X` and `T : Finset Y`.

## Main results

* `CslibFrontier.Communication.NOF.Simultaneous.DetProtocol.localIndependentize_run_eq`:
  preservation of outputs on `S × T × Z`.
* `CslibFrontier.Communication.NOF.Simultaneous.DetProtocol.localIndependentize_commCost`:
  exact communication scaling `s * commCost` when `|S| = |T| = s`.
* `CslibFrontier.Communication.NOF.Simultaneous.DetProtocol.localIndependentize_alice_indep`,
  `CslibFrontier.Communication.NOF.Simultaneous.DetProtocol.localIndependentize_bob_indep`:
  independence of Alice's and Bob's messages from `y` and `x`, respectively.
-/

public section

namespace CslibFrontier.Communication.NOF.Simultaneous

open Cslib Cslib.Probability

/-- A deterministic three-party simultaneous NOF protocol on inputs `(x, y, z) : X × Y × Z`
with output in `Q`. -/
structure DetProtocol (X Y Z Q : Type*) where
  /-- Number of bits sent by Alice. -/
  aliceBits : ℕ
  /-- Number of bits sent by Bob. -/
  bobBits : ℕ
  /-- Alice's message computed from `(y, z)`. -/
  alice : Y → Z → BitString aliceBits
  /-- Bob's message computed from `(x, z)`. -/
  bob : X → Z → BitString bobBits
  /-- Charlie's output computed from `(m_A, m_B, x, y)`. -/
  charlie : BitString aliceBits → BitString bobBits → X → Y → Q

namespace DetProtocol

variable {X Y Z Q : Type*}

/-- Total worst-case communication cost in bits. -/
def commCost (P : DetProtocol X Y Z Q) : ℕ :=
  P.aliceBits + P.bobBits

/-- Output of the deterministic protocol on `(x, y, z)`. -/
def run (P : DetProtocol X Y Z Q) (x : X) (y : Y) (z : Z) : Q :=
  P.charlie (P.alice y z) (P.bob x z) x y

/-- Simultaneous NOF protocols as a `Cslib.RandomizedCost` model. -/
def randomizedCost (X Y Z Q : Type*) :
    RandomizedCost (DetProtocol X Y Z Q) (X × Y × Z) Q :=
  ⟨fun P xyz ↦ P.run xyz.1 xyz.2.1 xyz.2.2, DetProtocol.commCost⟩

/-- Distributional error of a deterministic simultaneous NOF protocol under `ν`. -/
noncomputable def distributionalError (P : DetProtocol X Y Z Q)
    (ν : PMF (X × Y × Z)) (R : X × Y × Z → Q → Prop) : ℝ :=
  (randomizedCost X Y Z Q).distributionalError P ν R

/-- Protocols agreeing on the support of `ν` have equal distributional error under `ν`. -/
theorem distributionalError_congr_on_support {P₁ P₂ : DetProtocol X Y Z Q}
    {ν : PMF (X × Y × Z)} {R : X × Y × Z → Q → Prop}
    (h : ∀ xyz ∈ ν.support,
      P₁.run xyz.1 xyz.2.1 xyz.2.2 = P₂.run xyz.1 xyz.2.1 xyz.2.2) :
    P₁.distributionalError ν R = P₂.distributionalError ν R := by
  classical
  change (ν.toOuterMeasure {xyz | ¬ R xyz (P₁.run xyz.1 xyz.2.1 xyz.2.2)}).toReal =
    (ν.toOuterMeasure {xyz | ¬ R xyz (P₂.run xyz.1 xyz.2.1 xyz.2.2)}).toReal
  congr 1
  simp only [PMF.toOuterMeasure_apply]
  refine tsum_congr fun xyz ↦ ?_
  by_cases hsupp : xyz ∈ ν.support
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, h xyz hsupp]
  · have hz : ν xyz = 0 := (PMF.mem_support_iff ν xyz).not.mp hsupp |> not_not.mp
    simp [Set.indicator_apply, hz]

/-- Local independentization of a deterministic simultaneous NOF protocol with respect to finite
sets `S ⊆ X` and `T ⊆ Y`: Alice enumerates her messages over `u ∈ T` and Bob enumerates his
messages over `v ∈ S`, making both messages depend only on `z`. -/
@[expose] noncomputable def localIndependentize (P : DetProtocol X Y Z Q)
    (S : Finset X) (T : Finset Y) : DetProtocol X Y Z Q where
  aliceBits := T.card * P.aliceBits
  bobBits := S.card * P.bobBits
  alice := fun _ z idx ↦
    let p := finProdFinEquiv.symm idx
    P.alice (T.equivFin.symm p.1).1 z p.2
  bob := fun _ z idx ↦
    let p := finProdFinEquiv.symm idx
    P.bob (S.equivFin.symm p.1).1 z p.2
  charlie := fun mA mB x y ↦ by
    classical
    exact if hx : x ∈ S then
      if hy : y ∈ T then
        P.charlie
          (fun k ↦ mA (finProdFinEquiv (T.equivFin ⟨y, hy⟩, k)))
          (fun k ↦ mB (finProdFinEquiv (S.equivFin ⟨x, hx⟩, k)))
          x y
      else
        P.charlie (fun _ ↦ false) (fun _ ↦ false) x y
    else
      P.charlie (fun _ ↦ false) (fun _ ↦ false) x y

/-- Local independentization preserves outputs on `S × T × Z`. -/
theorem localIndependentize_run_eq (P : DetProtocol X Y Z Q)
    (S : Finset X) (T : Finset Y) {x : X} {y : Y} (hx : x ∈ S) (hy : y ∈ T) (z : Z) :
    (P.localIndependentize S T).run x y z = P.run x y z := by
  simp only [run, localIndependentize, hx, hy, dite_true, Equiv.symm_apply_apply]

/-- When `|S| = |T| = s`, local independentization multiplies communication cost by `s`. -/
theorem localIndependentize_commCost (P : DetProtocol X Y Z Q)
    (S : Finset X) (T : Finset Y) {s : ℕ} (hS : S.card = s) (hT : T.card = s) :
    (P.localIndependentize S T).commCost = s * P.commCost := by
  simp only [commCost, localIndependentize, hS, hT]
  ring

/-- Alice's message in the local independentized protocol is independent of `y`. -/
theorem localIndependentize_alice_indep (P : DetProtocol X Y Z Q)
    (S : Finset X) (T : Finset Y) (y₁ y₂ : Y) (z : Z) :
    (P.localIndependentize S T).alice y₁ z = (P.localIndependentize S T).alice y₂ z := by
  rfl

/-- Bob's message in the local independentized protocol is independent of `x`. -/
theorem localIndependentize_bob_indep (P : DetProtocol X Y Z Q)
    (S : Finset X) (T : Finset Y) (x₁ x₂ : X) (z : Z) :
    (P.localIndependentize S T).bob x₁ z = (P.localIndependentize S T).bob x₂ z := by
  rfl

end DetProtocol

/-- A public-coin randomized three-party simultaneous NOF protocol. -/
abbrev PublicCoin (X Y Z Q : Type*) : Type _ :=
  PMF (DetProtocol X Y Z Q)

/-- Public-coin randomized three-party simultaneous NOF complexity of a search relation `R`
with error `ε` on promise set `A`. -/
noncomputable def ecomplexity {X Y Z Q : Type*} (ε : ℝ) (R : X × Y × Z → Q → Prop)
    (A : Set (X × Y × Z)) : ℕ∞ :=
  (DetProtocol.randomizedCost X Y Z Q).ecomplexity ε R A

end CslibFrontier.Communication.NOF.Simultaneous
