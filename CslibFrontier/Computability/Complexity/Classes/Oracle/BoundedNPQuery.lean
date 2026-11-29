module

-- upstream: candidate

public import CslibFrontier.Computability.Complexity.AcceptCount
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
public import CslibFrontier.Logics.Propositional.DNF
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Basic.Real.Basic

import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Complexity.Classes.P.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Set.Finite.List

/-!
# Randomized Complexity Classes with Bounded Nonadaptive NP Oracle Queries

Definitions and basic structural properties of randomized polynomial-time complexity classes and
decision-tree complexity models with `q` nonadaptive queries to an `NP` oracle (equivalently, `q`
nonadaptive DNF queries in the decision-tree setting), parameterized by an arbitrary advantage
threshold `ε` and an arbitrary base oracle `A : Set (List Bool)`:

- **Time complexity classes**: `BPPNPWithOracle`, `RPNPWithOracle`, and `ZPPNPWithOracle` (with
  `A = ∅` giving `BPPNP`, `RPNP`, `ZPPNP`), together with asymptotic advantage classes
  `BPPNPAboveWithOracle`, `BPPNPBelowWithOracle`, and their one-sided and zero-sided analogues.
- **Basic closure and structural theorems**: equivalence of `A = ∅` with plain polynomial time and
  `NP`, monotonicity in the advantage parameter, complement closure of `ZPPNPWithOracle`,
  `ZPPNPWithOracle ⊆ RPNPWithOracle`, emptiness above advantage `1`, and finite-prefix lookup
  patching for asymptotic thresholds.
- **DNF-oracle decision trees**: deterministic and randomized decision trees making `q`
  nonadaptive DNF oracle queries at each leaf (`NPOracleLeaf`, `NPOracleDTree`,
  `RandNPOracleDTree`), width/depth cost measures (`bppNPdtCost`, `rpNPdtCost`, `zppNPdtCost`),
  and polylogarithmic-cost decision-tree complexity classes (`BPPNPdt`, `RPNPdt`, `ZPPNPdt`).

## Main definitions

* `Cslib.Complexity.QueryPlan`, `Cslib.Complexity.evalQueryPlan`
* `Cslib.Complexity.BPPNPWithOracle`, `Cslib.Complexity.RPNPWithOracle`,
  `Cslib.Complexity.ZPPNPWithOracle`
* `Cslib.Complexity.BPPNP`, `Cslib.Complexity.RPNP`, `Cslib.Complexity.ZPPNP`
* `Cslib.Complexity.BPPNPAboveWithOracle`, `Cslib.Complexity.BPPNPBelowWithOracle`
  (and one-sided / zero-sided analogues)
* `Cslib.Complexity.NPOracleLeaf`, `Cslib.Complexity.NPOracleDTree`,
  `Cslib.Complexity.RandNPOracleDTree`
* `Cslib.Complexity.PartialBoolFn`, `Cslib.Complexity.bppNPdtCost`, `Cslib.Complexity.rpNPdtCost`,
  `Cslib.Complexity.zppNPdtCost`
* `Cslib.Complexity.BPPNPdt`, `Cslib.Complexity.RPNPdt`, `Cslib.Complexity.ZPPNPdt`
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Time Complexity Classes with `q` Nonadaptive NP Oracle Queries -/

/-- A nonadaptive `q`-query plan with output type `β`: a `q`-tuple of query strings together with
a truth table mapping the `q` Boolean oracle answers to `β`. -/
abbrev QueryPlan (q : ℕ) (β : Type) : Type :=
  (Fin q → List Bool) × ((Fin q → Bool) → β)

/-- Encoding of a `q`-query nonadaptive plan whose truth table produces values encoded by
`encOut`. -/
noncomputable abbrev encQueryPlan (q : ℕ) {β : Type} (encOut : β ↪ List Bool) :
    QueryPlan q β ↪ List Bool :=
  encPair (encPi encBits) (encPi encOut)

/-- Evaluate a nonadaptive `q`-query plan against an oracle language `L'`. -/
noncomputable def evalQueryPlan {q : ℕ} {β : Type} (L' : Set (List Bool))
    (plan : QueryPlan q β) : β :=
  plan.2 (fun i => @decide (plan.1 i ∈ L') (Classical.propDecidable _))

/-- Evaluating a query plan depends only on the membership of its `q` query strings in `L'`. -/
theorem evalQueryPlan_eq {q : ℕ} {β : Type} (L' : Set (List Bool)) (plan : QueryPlan q β)
    [DecidablePred (· ∈ L')] :
    evalQueryPlan L' plan = plan.2 (fun i => decide (plan.1 i ∈ L')) := by
  unfold evalQueryPlan
  exact congrArg plan.2 (funext fun i => decide_eq_decide.mpr Iff.rfl)

/-- Evaluating a query plan with a constant truth table returns that constant. -/
@[simp]
theorem evalQueryPlan_const {q : ℕ} {β : Type} (L' : Set (List Bool))
    (zs : Fin q → List Bool) (b : β) :
    evalQueryPlan L' (zs, fun _ => b) = b := by
  unfold evalQueryPlan
  rfl

/-- Evaluating a query plan whose truth table is post-composed with `g`. -/
theorem evalQueryPlan_comp {q : ℕ} {β γ : Type} (L' : Set (List Bool))
    (plan : QueryPlan q β) (g : β → γ) :
    evalQueryPlan L' (plan.1, g ∘ plan.2) = g (evalQueryPlan L' plan) := by
  unfold evalQueryPlan
  rfl

/-- Indicator that the Boolean output of `M` against `L'` matches membership in `L`. -/
noncomputable def bppCorrect {q : ℕ} (M : List Bool × List Bool → QueryPlan q Bool)
    (L' L : Set (List Bool)) (p : List Bool × List Bool) : Bool :=
  @decide (evalQueryPlan L' (M p) = @decide (p.1 ∈ L) (Classical.propDecidable _))
    (inferInstance)

/-- `bppCorrect M L' L p = true` iff `evalQueryPlan L' (M p)` matches `decide (p.1 ∈ L)`. -/
theorem bppCorrect_eq_true_iff {q : ℕ} (M : List Bool × List Bool → QueryPlan q Bool)
    (L' L : Set (List Bool)) (p : List Bool × List Bool) [Decidable (p.1 ∈ L)] :
    bppCorrect M L' L p = true ↔ evalQueryPlan L' (M p) = decide (p.1 ∈ L) := by
  unfold bppCorrect
  rw [decide_eq_true_eq]
  exact ⟨fun h => h.trans (decide_eq_decide.mpr Iff.rfl),
    fun h => h.trans (decide_eq_decide.mpr Iff.rfl)⟩

/-- Two-sided error correctness for a `q`-query nonadaptive `NP^A` algorithm `M` with coin
polynomial `r`, oracle language `L'`, and advantage function `ε : ℕ → ℝ`. On every input `x` of
length `n`, the output matches `x ∈ L` on at least a `1/2 + ε(n)/2` fraction of the `2^{r(n)}`
coin strings. -/
@[expose]
def DecidesBPPNP (r : Polynomial ℕ) {q : ℕ}
    (M : List Bool × List Bool → QueryPlan q Bool) (L' : Set (List Bool))
    (ε : ℕ → ℝ) (L : Set (List Bool)) : Prop :=
  ∀ x : List Bool,
    ((1 : ℝ) / 2 + (1 / 2) * ε x.length) * (2 : ℝ) ^ (r.eval x.length) ≤
      (acceptCount (bppCorrect M L' L) x (r.eval x.length) : ℝ)

/-- `BPP_ε^{NP||[q], A}`: languages decided by a polynomial-time `A`-oracle randomized algorithm
making `q` nonadaptive queries to an `NP^A` oracle with two-sided error advantage `ε(n)`. -/
def BPPNPWithOracle (A : Set (List Bool)) (q : ℕ) (ε : ℕ → ℝ) : Set (Set (List Bool)) :=
  {L | ∃ (r : Polynomial ℕ) (M : List Bool × List Bool → QueryPlan q Bool)
      (L' : Set (List Bool)),
    ComputableInPolyTimeWithOracle A M (encPair encBits encBits) (encQueryPlan q encBool) ∧
    L' ∈ NPWithOracle A encBits ∧
    DecidesBPPNP r M L' ε L}

/-- Membership characterization for `BPPNPWithOracle`. -/
theorem mem_BPPNPWithOracle_iff {A : Set (List Bool)} {q : ℕ} {ε : ℕ → ℝ} {L : Set (List Bool)} :
    L ∈ BPPNPWithOracle A q ε ↔
      ∃ (r : Polynomial ℕ) (M : List Bool × List Bool → QueryPlan q Bool)
        (L' : Set (List Bool)),
        ComputableInPolyTimeWithOracle A M (encPair encBits encBits) (encQueryPlan q encBool) ∧
        L' ∈ NPWithOracle A encBits ∧
        DecidesBPPNP r M L' ε L := Iff.rfl

/-- Unrelativized `BPP_ε^{NP||[q]}` (`A = ∅`). -/
abbrev BPPNP (q : ℕ) (ε : ℕ → ℝ) : Set (Set (List Bool)) :=
  BPPNPWithOracle ∅ q ε

/-- One-sided error correctness for a `q`-query nonadaptive `NP^A` algorithm `M` with coin
polynomial `r`, oracle language `L'`, and advantage function `ε : ℕ → ℝ`: always outputs `false`
when `x ∉ L`, and outputs `true` with probability at least `ε(|x|)` when `x ∈ L`. -/
@[expose]
def DecidesRPNP (r : Polynomial ℕ) {q : ℕ}
    (M : List Bool × List Bool → QueryPlan q Bool) (L' : Set (List Bool))
    (ε : ℕ → ℝ) (L : Set (List Bool)) : Prop :=
  ∀ x : List Bool,
    (x ∉ L → ∀ s : Fin (r.eval x.length) → Bool,
      evalQueryPlan L' (M (x, List.ofFn s)) = false) ∧
    (x ∈ L → ε x.length * (2 : ℝ) ^ (r.eval x.length) ≤
      (acceptCount (fun p => evalQueryPlan L' (M p)) x (r.eval x.length) : ℝ))

/-- `RP_ε^{NP||[q], A}`: languages decided with one-sided error and advantage `ε(n)` using `q`
nonadaptive queries to an `NP^A` oracle. -/
def RPNPWithOracle (A : Set (List Bool)) (q : ℕ) (ε : ℕ → ℝ) : Set (Set (List Bool)) :=
  {L | ∃ (r : Polynomial ℕ) (M : List Bool × List Bool → QueryPlan q Bool)
      (L' : Set (List Bool)),
    ComputableInPolyTimeWithOracle A M (encPair encBits encBits) (encQueryPlan q encBool) ∧
    L' ∈ NPWithOracle A encBits ∧
    DecidesRPNP r M L' ε L}

/-- Membership characterization for `RPNPWithOracle`. -/
theorem mem_RPNPWithOracle_iff {A : Set (List Bool)} {q : ℕ} {ε : ℕ → ℝ} {L : Set (List Bool)} :
    L ∈ RPNPWithOracle A q ε ↔
      ∃ (r : Polynomial ℕ) (M : List Bool × List Bool → QueryPlan q Bool)
        (L' : Set (List Bool)),
        ComputableInPolyTimeWithOracle A M (encPair encBits encBits) (encQueryPlan q encBool) ∧
        L' ∈ NPWithOracle A encBits ∧
        DecidesRPNP r M L' ε L := Iff.rfl

/-- Unrelativized `RP_ε^{NP||[q]}` (`A = ∅`). -/
abbrev RPNP (q : ℕ) (ε : ℕ → ℝ) : Set (Set (List Bool)) :=
  RPNPWithOracle ∅ q ε

/-- Zero-sided error correctness for a `q`-query nonadaptive `NP^A` algorithm `M` with coin
polynomial `r`, oracle language `L'`, and advantage function `ε : ℕ → ℝ`: any `some b` answer is
always correct (`b = true ↔ x ∈ L`), and `isSome` holds with probability at least `ε(|x|)`. -/
@[expose]
def DecidesZPPNP (r : Polynomial ℕ) {q : ℕ}
    (M : List Bool × List Bool → QueryPlan q (Option Bool)) (L' : Set (List Bool))
    (ε : ℕ → ℝ) (L : Set (List Bool)) : Prop :=
  ∀ x : List Bool,
    (∀ s : Fin (r.eval x.length) → Bool, ∀ b : Bool,
      evalQueryPlan L' (M (x, List.ofFn s)) = some b → (b = true ↔ x ∈ L)) ∧
    ε x.length * (2 : ℝ) ^ (r.eval x.length) ≤
      (acceptCount (fun p => (evalQueryPlan L' (M p)).isSome) x (r.eval x.length) : ℝ)

/-- `ZPP_ε^{NP||[q], A}`: languages decided with zero-sided error and advantage `ε(n)` using `q`
nonadaptive queries to an `NP^A` oracle. -/
def ZPPNPWithOracle (A : Set (List Bool)) (q : ℕ) (ε : ℕ → ℝ) : Set (Set (List Bool)) :=
  {L | ∃ (r : Polynomial ℕ) (M : List Bool × List Bool → QueryPlan q (Option Bool))
      (L' : Set (List Bool)),
    ComputableInPolyTimeWithOracle A M (encPair encBits encBits)
      (encQueryPlan q (encOption encBool)) ∧
    L' ∈ NPWithOracle A encBits ∧
    DecidesZPPNP r M L' ε L}

/-- Membership characterization for `ZPPNPWithOracle`. -/
theorem mem_ZPPNPWithOracle_iff {A : Set (List Bool)} {q : ℕ} {ε : ℕ → ℝ} {L : Set (List Bool)} :
    L ∈ ZPPNPWithOracle A q ε ↔
      ∃ (r : Polynomial ℕ) (M : List Bool × List Bool → QueryPlan q (Option Bool))
        (L' : Set (List Bool)),
        ComputableInPolyTimeWithOracle A M (encPair encBits encBits)
          (encQueryPlan q (encOption encBool)) ∧
        L' ∈ NPWithOracle A encBits ∧
        DecidesZPPNP r M L' ε L := Iff.rfl

/-- Unrelativized `ZPP_ε^{NP||[q]}` (`A = ∅`). -/
abbrev ZPPNP (q : ℕ) (ε : ℕ → ℝ) : Set (Set (List Bool)) :=
  ZPPNPWithOracle ∅ q ε

/-! ### Asymptotic Advantage Classes (`C_{>ε}` and `C_{ε>}`) -/

/-- `BPP_{>ε}^{NP||[q], A}`: languages in `BPP_{ε + n^{-c}}^{NP||[q], A}` for some constant `c`
on all sufficiently long inputs. -/
noncomputable def BPPNPAboveWithOracle (A : Set (List Bool)) (q : ℕ) (ε : ℝ) :
    Set (Set (List Bool)) :=
  ⋃ (c : ℕ) (N : ℕ), BPPNPWithOracle A q (fun n => if n < N then -1 else ε + ((n : ℝ) ^ c)⁻¹)

/-- Membership characterization for `BPPNPAboveWithOracle`. -/
theorem mem_BPPNPAboveWithOracle_iff {A : Set (List Bool)} {q : ℕ} {ε : ℝ} {L : Set (List Bool)} :
    L ∈ BPPNPAboveWithOracle A q ε ↔
      ∃ c N : ℕ, L ∈ BPPNPWithOracle A q (fun n => if n < N then -1 else ε + ((n : ℝ) ^ c)⁻¹) := by
  simp only [BPPNPAboveWithOracle, Set.mem_iUnion]

/-- Unrelativized `BPP_{>ε}^{NP||[q]}`. -/
noncomputable abbrev BPPNPAbove (q : ℕ) (ε : ℝ) : Set (Set (List Bool)) :=
  BPPNPAboveWithOracle ∅ q ε

/-- `BPP_{ε>}^{NP||[q], A}`: languages in `BPP_{ε - 2^{-n^d}}^{NP||[q], A}` for every constant
`d : ℕ`. -/
noncomputable def BPPNPBelowWithOracle (A : Set (List Bool)) (q : ℕ) (ε : ℝ) :
    Set (Set (List Bool)) :=
  ⋂ (d : ℕ), BPPNPWithOracle A q (fun n => ε - ((2 : ℝ) ^ (n ^ d))⁻¹)

/-- Membership characterization for `BPPNPBelowWithOracle`. -/
theorem mem_BPPNPBelowWithOracle_iff {A : Set (List Bool)} {q : ℕ} {ε : ℝ} {L : Set (List Bool)} :
    L ∈ BPPNPBelowWithOracle A q ε ↔
      ∀ d : ℕ, L ∈ BPPNPWithOracle A q (fun n => ε - ((2 : ℝ) ^ (n ^ d))⁻¹) := by
  simp only [BPPNPBelowWithOracle, Set.mem_iInter]

/-- Unrelativized `BPP_{ε>}^{NP||[q]}`. -/
noncomputable abbrev BPPNPBelow (q : ℕ) (ε : ℝ) : Set (Set (List Bool)) :=
  BPPNPBelowWithOracle ∅ q ε

/-- `RP_{>ε}^{NP||[q], A}`: languages in `RP_{ε + n^{-c}}^{NP||[q], A}` for some constant `c`
on all sufficiently long inputs. -/
noncomputable def RPNPAboveWithOracle (A : Set (List Bool)) (q : ℕ) (ε : ℝ) :
    Set (Set (List Bool)) :=
  ⋃ (c : ℕ) (N : ℕ), RPNPWithOracle A q (fun n => if n < N then 0 else ε + ((n : ℝ) ^ c)⁻¹)

/-- Membership characterization for `RPNPAboveWithOracle`. -/
theorem mem_RPNPAboveWithOracle_iff {A : Set (List Bool)} {q : ℕ} {ε : ℝ} {L : Set (List Bool)} :
    L ∈ RPNPAboveWithOracle A q ε ↔
      ∃ c N : ℕ, L ∈ RPNPWithOracle A q (fun n => if n < N then 0 else ε + ((n : ℝ) ^ c)⁻¹) := by
  simp only [RPNPAboveWithOracle, Set.mem_iUnion]

/-- Unrelativized `RP_{>ε}^{NP||[q]}`. -/
noncomputable abbrev RPNPAbove (q : ℕ) (ε : ℝ) : Set (Set (List Bool)) :=
  RPNPAboveWithOracle ∅ q ε

/-- `RP_{ε>}^{NP||[q], A}`: languages in `RP_{ε - 2^{-n^d}}^{NP||[q], A}` for every constant
`d : ℕ`. -/
noncomputable def RPNPBelowWithOracle (A : Set (List Bool)) (q : ℕ) (ε : ℝ) :
    Set (Set (List Bool)) :=
  ⋂ (d : ℕ), RPNPWithOracle A q (fun n => ε - ((2 : ℝ) ^ (n ^ d))⁻¹)

/-- Membership characterization for `RPNPBelowWithOracle`. -/
theorem mem_RPNPBelowWithOracle_iff {A : Set (List Bool)} {q : ℕ} {ε : ℝ} {L : Set (List Bool)} :
    L ∈ RPNPBelowWithOracle A q ε ↔
      ∀ d : ℕ, L ∈ RPNPWithOracle A q (fun n => ε - ((2 : ℝ) ^ (n ^ d))⁻¹) := by
  simp only [RPNPBelowWithOracle, Set.mem_iInter]

/-- Unrelativized `RP_{ε>}^{NP||[q]}`. -/
noncomputable abbrev RPNPBelow (q : ℕ) (ε : ℝ) : Set (Set (List Bool)) :=
  RPNPBelowWithOracle ∅ q ε

/-- `ZPP_{>ε}^{NP||[q], A}`: languages in `ZPP_{ε + n^{-c}}^{NP||[q], A}` for some constant `c`
on all sufficiently long inputs. -/
noncomputable def ZPPNPAboveWithOracle (A : Set (List Bool)) (q : ℕ) (ε : ℝ) :
    Set (Set (List Bool)) :=
  ⋃ (c : ℕ) (N : ℕ), ZPPNPWithOracle A q (fun n => if n < N then 0 else ε + ((n : ℝ) ^ c)⁻¹)

/-- Membership characterization for `ZPPNPAboveWithOracle`. -/
theorem mem_ZPPNPAboveWithOracle_iff {A : Set (List Bool)} {q : ℕ} {ε : ℝ} {L : Set (List Bool)} :
    L ∈ ZPPNPAboveWithOracle A q ε ↔
      ∃ c N : ℕ, L ∈ ZPPNPWithOracle A q (fun n => if n < N then 0 else ε + ((n : ℝ) ^ c)⁻¹) := by
  simp only [ZPPNPAboveWithOracle, Set.mem_iUnion]

/-- Unrelativized `ZPP_{>ε}^{NP||[q]}`. -/
noncomputable abbrev ZPPNPAbove (q : ℕ) (ε : ℝ) : Set (Set (List Bool)) :=
  ZPPNPAboveWithOracle ∅ q ε

/-- `ZPP_{ε>}^{NP||[q], A}`: languages in `ZPP_{ε - 2^{-n^d}}^{NP||[q], A}` for every constant
`d : ℕ`. -/
noncomputable def ZPPNPBelowWithOracle (A : Set (List Bool)) (q : ℕ) (ε : ℝ) :
    Set (Set (List Bool)) :=
  ⋂ (d : ℕ), ZPPNPWithOracle A q (fun n => ε - ((2 : ℝ) ^ (n ^ d))⁻¹)

/-- Membership characterization for `ZPPNPBelowWithOracle`. -/
theorem mem_ZPPNPBelowWithOracle_iff {A : Set (List Bool)} {q : ℕ} {ε : ℝ} {L : Set (List Bool)} :
    L ∈ ZPPNPBelowWithOracle A q ε ↔
      ∀ d : ℕ, L ∈ ZPPNPWithOracle A q (fun n => ε - ((2 : ℝ) ^ (n ^ d))⁻¹) := by
  simp only [ZPPNPBelowWithOracle, Set.mem_iInter]

/-- Unrelativized `ZPP_{ε>}^{NP||[q]}`. -/
noncomputable abbrev ZPPNPBelow (q : ℕ) (ε : ℝ) : Set (Set (List Bool)) :=
  ZPPNPBelowWithOracle ∅ q ε

/-! ### Basic Properties of the Time Complexity Classes -/

/-- Unrelativized `BPP_ε^{NP||[q]}` is characterized by plain polynomial-time algorithms and plain
`NP` oracle languages. -/
theorem mem_BPPNP_iff {q : ℕ} {ε : ℕ → ℝ} {L : Set (List Bool)} :
    L ∈ BPPNP q ε ↔
      ∃ (r : Polynomial ℕ) (M : List Bool × List Bool → QueryPlan q Bool)
        (L' : Set (List Bool)),
        ComputableInPolyTime M (encPair encBits encBits) (encQueryPlan q encBool) ∧
        L' ∈ NP encBits ∧
        DecidesBPPNP r M L' ε L := by
  constructor
  · rintro ⟨r, M, L', hM, hL', hdec⟩
    exact ⟨r, M, L', hM.computableInPolyTime empty_mem_P,
      (NPWithOracle_eq_NP empty_mem_P encBits) ▸ hL', hdec⟩
  · rintro ⟨r, M, L', hM, hL', hdec⟩
    exact ⟨r, M, L', hM.computableInPolyTimeWithOracle ∅,
      NP_subset_NPWithOracle ∅ encBits hL', hdec⟩

/-- Unrelativized `RP_ε^{NP||[q]}` is characterized by plain polynomial-time algorithms and plain
`NP` oracle languages. -/
theorem mem_RPNP_iff {q : ℕ} {ε : ℕ → ℝ} {L : Set (List Bool)} :
    L ∈ RPNP q ε ↔
      ∃ (r : Polynomial ℕ) (M : List Bool × List Bool → QueryPlan q Bool)
        (L' : Set (List Bool)),
        ComputableInPolyTime M (encPair encBits encBits) (encQueryPlan q encBool) ∧
        L' ∈ NP encBits ∧
        DecidesRPNP r M L' ε L := by
  constructor
  · rintro ⟨r, M, L', hM, hL', hdec⟩
    exact ⟨r, M, L', hM.computableInPolyTime empty_mem_P,
      (NPWithOracle_eq_NP empty_mem_P encBits) ▸ hL', hdec⟩
  · rintro ⟨r, M, L', hM, hL', hdec⟩
    exact ⟨r, M, L', hM.computableInPolyTimeWithOracle ∅,
      NP_subset_NPWithOracle ∅ encBits hL', hdec⟩

/-- Unrelativized `ZPP_ε^{NP||[q]}` is characterized by plain polynomial-time algorithms and plain
`NP` oracle languages. -/
theorem mem_ZPPNP_iff {q : ℕ} {ε : ℕ → ℝ} {L : Set (List Bool)} :
    L ∈ ZPPNP q ε ↔
      ∃ (r : Polynomial ℕ) (M : List Bool × List Bool → QueryPlan q (Option Bool))
        (L' : Set (List Bool)),
        ComputableInPolyTime M (encPair encBits encBits)
          (encQueryPlan q (encOption encBool)) ∧
        L' ∈ NP encBits ∧
        DecidesZPPNP r M L' ε L := by
  constructor
  · rintro ⟨r, M, L', hM, hL', hdec⟩
    exact ⟨r, M, L', hM.computableInPolyTime empty_mem_P,
      (NPWithOracle_eq_NP empty_mem_P encBits) ▸ hL', hdec⟩
  · rintro ⟨r, M, L', hM, hL', hdec⟩
    exact ⟨r, M, L', hM.computableInPolyTimeWithOracle ∅,
      NP_subset_NPWithOracle ∅ encBits hL', hdec⟩

/-- Monotonicity of `BPPNPWithOracle` in the advantage function. -/
theorem BPPNPWithOracle_mono {A : Set (List Bool)} {q : ℕ} {ε₁ ε₂ : ℕ → ℝ}
    (h : ∀ n, ε₂ n ≤ ε₁ n) : BPPNPWithOracle A q ε₁ ⊆ BPPNPWithOracle A q ε₂ := by
  rintro L ⟨r, M, L', hM, hL', hdec⟩
  refine ⟨r, M, L', hM, hL', fun x => ?_⟩
  have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ (r.eval x.length) := by positivity
  exact (mul_le_mul_of_nonneg_right (by linarith [h x.length]) hpow).trans (hdec x)

/-- Monotonicity of `RPNPWithOracle` in the advantage function. -/
theorem RPNPWithOracle_mono {A : Set (List Bool)} {q : ℕ} {ε₁ ε₂ : ℕ → ℝ}
    (h : ∀ n, ε₂ n ≤ ε₁ n) : RPNPWithOracle A q ε₁ ⊆ RPNPWithOracle A q ε₂ := by
  rintro L ⟨r, M, L', hM, hL', hdec⟩
  refine ⟨r, M, L', hM, hL', fun x => ⟨(hdec x).1, fun hx => ?_⟩⟩
  have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ (r.eval x.length) := by positivity
  exact (mul_le_mul_of_nonneg_right (h x.length) hpow).trans ((hdec x).2 hx)

/-- Monotonicity of `ZPPNPWithOracle` in the advantage function. -/
theorem ZPPNPWithOracle_mono {A : Set (List Bool)} {q : ℕ} {ε₁ ε₂ : ℕ → ℝ}
    (h : ∀ n, ε₂ n ≤ ε₁ n) : ZPPNPWithOracle A q ε₁ ⊆ ZPPNPWithOracle A q ε₂ := by
  rintro L ⟨r, M, L', hM, hL', hdec⟩
  refine ⟨r, M, L', hM, hL', fun x => ⟨(hdec x).1, ?_⟩⟩
  have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ (r.eval x.length) := by positivity
  exact (mul_le_mul_of_nonneg_right (h x.length) hpow).trans (hdec x).2

/-- Monotonicity of `BPPNPAboveWithOracle` in the threshold `ε`. -/
theorem BPPNPAboveWithOracle_mono {A : Set (List Bool)} {q : ℕ} {ε₁ ε₂ : ℝ}
    (h : ε₂ ≤ ε₁) : BPPNPAboveWithOracle A q ε₁ ⊆ BPPNPAboveWithOracle A q ε₂ := by
  rintro L hL
  simp only [BPPNPAboveWithOracle, Set.mem_iUnion] at hL ⊢
  obtain ⟨c, N, hmem⟩ := hL
  refine ⟨c, N, BPPNPWithOracle_mono (fun n => ?_) hmem⟩
  split_ifs <;> linarith

/-- Monotonicity of `ZPPNPAboveWithOracle` in the threshold `ε`. -/
theorem ZPPNPAboveWithOracle_mono {A : Set (List Bool)} {q : ℕ} {ε₁ ε₂ : ℝ}
    (h : ε₂ ≤ ε₁) : ZPPNPAboveWithOracle A q ε₁ ⊆ ZPPNPAboveWithOracle A q ε₂ := by
  rintro L hL
  simp only [ZPPNPAboveWithOracle, Set.mem_iUnion] at hL ⊢
  obtain ⟨c, N, hmem⟩ := hL
  refine ⟨c, N, ZPPNPWithOracle_mono (fun n => ?_) hmem⟩
  split_ifs <;> linarith

/-- Exact advantage `ε` implies `ε>`. -/
theorem ZPPNPWithOracle_subset_ZPPNPBelowWithOracle {A : Set (List Bool)} {q : ℕ} {ε : ℝ} :
    ZPPNPWithOracle A q (fun _ => ε) ⊆ ZPPNPBelowWithOracle A q ε := by
  intro L hL
  simp only [ZPPNPBelowWithOracle, Set.mem_iInter]
  intro d
  exact ZPPNPWithOracle_mono (fun n => by
    have : (0 : ℝ) ≤ ((2 : ℝ) ^ (n ^ d))⁻¹ := by positivity
    linarith) hL

/-- `ZPPNPWithOracle` is closed under complement. -/
theorem compl_mem_ZPPNPWithOracle {A : Set (List Bool)} {q : ℕ} {ε : ℕ → ℝ}
    {L : Set (List Bool)} (hL : L ∈ ZPPNPWithOracle A q ε) :
    Lᶜ ∈ ZPPNPWithOracle A q ε := by
  obtain ⟨r, M, L', hM, hL', hdec⟩ := hL
  let post : QueryPlan q (Option Bool) → QueryPlan q (Option Bool) :=
    fun p => (p.1, fun ans => (p.2 ans).map Bool.not)
  have hpost : ComputableInPolyTime post (encQueryPlan q (encOption encBool))
      (encQueryPlan q (encOption encBool)) := by
    refine (ComputableInPolyTime.fst _ _).prod ?_
    refine ComputableInPolyTime.pi fun ans => ?_
    have happ : ComputableInPolyTime (fun p : QueryPlan q (Option Bool) => p.2 ans)
        (encQueryPlan q (encOption encBool)) (encOption encBool) :=
      (ComputableInPolyTime.pi_apply (encOption encBool) ans).comp (.snd _ _)
    fun_prop
  refine ⟨r, post ∘ M, L', hM.map hpost, hL', fun x => ⟨?_, ?_⟩⟩
  · intro s b hb
    have hcomp : evalQueryPlan L' (post (M (x, List.ofFn s))) =
        (evalQueryPlan L' (M (x, List.ofFn s))).map Bool.not := rfl
    change evalQueryPlan L' (post (M (x, List.ofFn s))) = some b at hb
    rw [hcomp, Option.map_eq_some_iff] at hb
    obtain ⟨b', hb', rfl⟩ := hb
    have hiff := (hdec x).1 s b' hb'
    cases b' <;> simp_all
  · have hacc : acceptCount (fun p => (evalQueryPlan L' ((post ∘ M) p)).isSome) x
        (r.eval x.length) =
        acceptCount (fun p => (evalQueryPlan L' (M p)).isSome) x (r.eval x.length) := by
      refine acceptCount_congr (fun w => ?_) _
      change ((evalQueryPlan L' (M (x, w))).map Bool.not).isSome = _
      exact Option.isSome_map
    rw [hacc]
    exact (hdec x).2

/-- `ZPP_{>ε}^{NP||[q], A}` is closed under complement. -/
theorem compl_mem_ZPPNPAboveWithOracle {A : Set (List Bool)} {q : ℕ} {ε : ℝ}
    {L : Set (List Bool)} (hL : L ∈ ZPPNPAboveWithOracle A q ε) :
    Lᶜ ∈ ZPPNPAboveWithOracle A q ε := by
  simp only [ZPPNPAboveWithOracle, Set.mem_iUnion] at hL ⊢
  obtain ⟨c, N, hmem⟩ := hL
  exact ⟨c, N, compl_mem_ZPPNPWithOracle hmem⟩

/-- `ZPP_ε^{NP||[q], A} ⊆ RP_ε^{NP||[q], A}`: map `none` to `false`. -/
theorem ZPPNPWithOracle_subset_RPNPWithOracle {A : Set (List Bool)} {q : ℕ} {ε : ℕ → ℝ} :
    ZPPNPWithOracle A q ε ⊆ RPNPWithOracle A q ε := by
  rintro L ⟨r, M, L', hM, hL', hdec⟩
  let post : QueryPlan q (Option Bool) → QueryPlan q Bool :=
    fun p => (p.1, fun ans => (p.2 ans).getD false)
  have hpost : ComputableInPolyTime post (encQueryPlan q (encOption encBool))
      (encQueryPlan q encBool) := by
    refine (ComputableInPolyTime.fst _ _).prod ?_
    refine ComputableInPolyTime.pi fun ans => ?_
    have happ : ComputableInPolyTime (fun p : QueryPlan q (Option Bool) => p.2 ans)
        (encQueryPlan q (encOption encBool)) (encOption encBool) :=
      (ComputableInPolyTime.pi_apply (encOption encBool) ans).comp (.snd _ _)
    exact ComputableInPolyTime.optionGetDWithInput happ (.const false)
  refine ⟨r, post ∘ M, L', hM.map hpost, hL', fun x => ⟨?_, ?_⟩⟩
  · intro hx s
    change (evalQueryPlan L' (M (x, List.ofFn s))).getD false = false
    cases hv : evalQueryPlan L' (M (x, List.ofFn s)) with
    | none => rfl
    | some b =>
      have hiff := (hdec x).1 s b hv
      cases b
      · rfl
      · exact absurd (hiff.mp rfl) hx
  · intro hx
    refine (hdec x).2.trans ?_
    exact_mod_cast Finset.card_le_card fun s hs => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hs ⊢
      obtain ⟨b, hb⟩ := hs
      have hbt : b = true := ((hdec x).1 s b hb).mpr hx
      change (evalQueryPlan L' (M (x, List.ofFn s))).getD false = true
      rw [hb, hbt]
      rfl

/-- `ZPP_{>ε}^{NP||[q], A} ⊆ RP_{>ε}^{NP||[q], A}`. -/
theorem ZPPNPAboveWithOracle_subset_RPNPAboveWithOracle {A : Set (List Bool)} {q : ℕ} {ε : ℝ} :
    ZPPNPAboveWithOracle A q ε ⊆ RPNPAboveWithOracle A q ε := by
  rintro L hL
  simp only [ZPPNPAboveWithOracle, RPNPAboveWithOracle, Set.mem_iUnion] at hL ⊢
  obtain ⟨c, N, hmem⟩ := hL
  exact ⟨c, N, ZPPNPWithOracle_subset_RPNPWithOracle hmem⟩

/-- The empty language is in `BPP_1^{NP||[q], A}` for every oracle `A` and `q`. -/
theorem empty_mem_BPPNPWithOracle (A : Set (List Bool)) (q : ℕ) :
    (∅ : Set (List Bool)) ∈ BPPNPWithOracle A q (fun _ => 1) := by
  refine ⟨0, fun _ => (fun _ => [], fun _ => false), ∅,
    (ComputableInPolyTime.const _).computableInPolyTimeWithOracle A,
    NP_subset_NPWithOracle A encBits (P_subset_NP empty_mem_P), fun x => ?_⟩
  simp [bppCorrect, evalQueryPlan_const, acceptCount_zero]
  norm_num

/-- The empty language is in `ZPP_1^{NP||[q], A}`. -/
theorem empty_mem_ZPPNPWithOracle (A : Set (List Bool)) (q : ℕ) :
    (∅ : Set (List Bool)) ∈ ZPPNPWithOracle A q (fun _ => 1) := by
  refine ⟨0, fun _ => (fun _ => [], fun _ => some false), ∅,
    (ComputableInPolyTime.const _).computableInPolyTimeWithOracle A,
    NP_subset_NPWithOracle A encBits (P_subset_NP empty_mem_P), fun x => ?_⟩
  refine ⟨fun s b hb => ?_, ?_⟩
  · rw [evalQueryPlan_const, Option.some.injEq] at hb
    subst hb
    simp
  · simp [evalQueryPlan_const, acceptCount_zero]

/-- No language has advantage strictly greater than `1` on infinitely many lengths (`BPP`). -/
theorem BPPNPAboveWithOracle_one_eq_empty (A : Set (List Bool)) (q : ℕ) :
    BPPNPAboveWithOracle A q 1 = ∅ := by
  ext L
  simp only [Set.mem_empty_iff_false, iff_false, BPPNPAboveWithOracle, Set.mem_iUnion, not_exists]
  intro c N ⟨r, M, L', _, _, hdec⟩
  let x := List.replicate (max N 1) true
  have hxlen : x.length = max N 1 := List.length_replicate
  have hgeN : ¬ x.length < N := by omega
  have hpos : (0 : ℝ) < (x.length : ℝ) := by exact_mod_cast (by omega : 0 < x.length)
  have hinv : (0 : ℝ) < ((x.length : ℝ) ^ c)⁻¹ := inv_pos.mpr (pow_pos hpos c)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (r.eval x.length) := by positivity
  have hlo := hdec x
  simp only [hgeN, ↓reduceIte] at hlo
  have hhi : (acceptCount (bppCorrect M L' L) x (r.eval x.length) : ℝ) ≤
      (2 : ℝ) ^ (r.eval x.length) := by
    have hnat := acceptCount_le_two_pow (V := bppCorrect M L' L) (a := x) (n := r.eval x.length)
    exact_mod_cast hnat
  nlinarith

/-- No language has advantage strictly greater than `1` on infinitely many lengths (`ZPP`). -/
theorem ZPPNPAboveWithOracle_one_eq_empty (A : Set (List Bool)) (q : ℕ) :
    ZPPNPAboveWithOracle A q 1 = ∅ := by
  ext L
  simp only [Set.mem_empty_iff_false, iff_false, ZPPNPAboveWithOracle, Set.mem_iUnion, not_exists]
  intro c N ⟨r, M, L', _, _, hdec⟩
  let x := List.replicate (max N 1) true
  have hxlen : x.length = max N 1 := List.length_replicate
  have hgeN : ¬ x.length < N := by omega
  have hpos : (0 : ℝ) < (x.length : ℝ) := by exact_mod_cast (by omega : 0 < x.length)
  have hinv : (0 : ℝ) < ((x.length : ℝ) ^ c)⁻¹ := inv_pos.mpr (pow_pos hpos c)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (r.eval x.length) := by positivity
  have hlo := (hdec x).2
  simp only [hgeN, ↓reduceIte] at hlo
  have hhi : (acceptCount (fun p => (evalQueryPlan L' (M p)).isSome) x (r.eval x.length) : ℝ) ≤
      (2 : ℝ) ^ (r.eval x.length) := by
    have hnat := acceptCount_le_two_pow
      (V := fun p => (evalQueryPlan L' (M p)).isSome) (a := x) (n := r.eval x.length)
    exact_mod_cast hnat
  nlinarith

/-! ### Finite-Prefix Patching for Asymptotic Thresholds -/

/-- Patching a `BPP_ε^{NP||[q], A}` algorithm below length `N` by a hardcoded finite lookup table
achieves exact probability `1` on all inputs of length `< N`. -/
theorem mem_BPPNPWithOracle_of_ge {A : Set (List Bool)} {q : ℕ} {ε : ℕ → ℝ}
    {L : Set (List Bool)} (N : ℕ) (hε : ∀ n < N, ε n ≤ 1)
    (hL : ∃ (r : Polynomial ℕ) (M : List Bool × List Bool → QueryPlan q Bool)
      (L' : Set (List Bool)),
      ComputableInPolyTimeWithOracle A M (encPair encBits encBits) (encQueryPlan q encBool) ∧
      L' ∈ NPWithOracle A encBits ∧
      ∀ x : List Bool, N ≤ x.length →
        ((1 : ℝ) / 2 + (1 / 2) * ε x.length) * (2 : ℝ) ^ (r.eval x.length) ≤
          (acceptCount (bppCorrect M L' L) x (r.eval x.length) : ℝ)) :
    L ∈ BPPNPWithOracle A q ε := by
  classical
  obtain ⟨r, M, L', hM, hL', hdec⟩ := hL
  have hfin : (L ∩ {x : List Bool | x.length < N}).Finite :=
    (List.finite_length_lt Bool N).subset Set.inter_subset_right
  obtain ⟨tbl, htbl, htbl_iff⟩ := hfin.mem_P (enc := encBits)
  let M' : List Bool × List Bool → QueryPlan q Bool := fun p =>
    if decide (N ≤ p.1.length) then M p else (fun _ => [], fun _ => tbl p.1)
  have hcond : ComputableInPolyTime (fun p : List Bool × List Bool => decide (N ≤ p.1.length))
      (encPair encBits encBits) encBool := by
    have hlen : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length)
        (encPair encBits encBits) encUnary :=
      (ComputableInPolyTime.encoding_length encBits).comp (ComputableInPolyTime.fst _ _)
    exact ComputableInPolyTime.unary_le' (.const N) hlen
  have hM' : ComputableInPolyTimeWithOracle A M' (encPair encBits encBits)
      (encQueryPlan q encBool) := by
    let combine : (List Bool × List Bool) → QueryPlan q Bool → QueryPlan q Bool := fun p res =>
      if decide (N ≤ p.1.length) then res else (fun _ => [], fun _ => tbl p.1)
    have hcomb : ComputableInPolyTime (fun pair : (List Bool × List Bool) × QueryPlan q Bool =>
        combine pair.1 pair.2)
        (encPair (encPair encBits encBits) (encQueryPlan q encBool)) (encQueryPlan q encBool) := by
      refine ComputableInPolyTime.ite' (hcond.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) ?_
      refine (ComputableInPolyTime.const _).prod ?_
      refine ComputableInPolyTime.pi fun _ =>
        htbl.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    exact hM.map_with hcomb
  refine ⟨r, M', L', hM', hL', fun x => ?_⟩
  by_cases hx : N ≤ x.length
  · have hacc : acceptCount (bppCorrect M' L' L) x (r.eval x.length) =
        acceptCount (bppCorrect M L' L) x (r.eval x.length) := by
      refine acceptCount_congr (fun w => ?_) _
      simp [bppCorrect, M', hx]
    rw [hacc]
    exact hdec x hx
  · have hxlt : x.length < N := Nat.lt_of_not_ge hx
    have htbl_eq : tbl x = @decide (x ∈ L) (Classical.propDecidable _) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact (htbl_iff x).symm.trans ⟨fun h => h.1, fun h => ⟨h, hxlt⟩⟩
    have hacc : acceptCount (bppCorrect M' L' L) x (r.eval x.length) =
        2 ^ (r.eval x.length) := by
      have : acceptCount (bppCorrect M' L' L) x (r.eval x.length) =
          acceptCount (fun _ => true) x (r.eval x.length) := by
        refine acceptCount_congr (fun w => ?_) _
        simp [bppCorrect, M', hx, evalQueryPlan_const, htbl_eq]
      rw [this, acceptCount_true]
    rw [hacc, Nat.cast_pow, Nat.cast_ofNat]
    have h1 : (1 : ℝ) / 2 + (1 / 2) * ε x.length ≤ 1 := by linarith [hε x.length hxlt]
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (r.eval x.length) := by positivity
    nlinarith

/-- Patching an `RP_ε^{NP||[q], A}` algorithm below length `N` by a hardcoded finite lookup table
achieves exact probability `1` and one-sided error on all inputs of length `< N`. -/
theorem mem_RPNPWithOracle_of_ge {A : Set (List Bool)} {q : ℕ} {ε : ℕ → ℝ}
    {L : Set (List Bool)} (N : ℕ) (hε : ∀ n < N, ε n ≤ 1)
    (hL : ∃ (r : Polynomial ℕ) (M : List Bool × List Bool → QueryPlan q Bool)
      (L' : Set (List Bool)),
      ComputableInPolyTimeWithOracle A M (encPair encBits encBits) (encQueryPlan q encBool) ∧
      L' ∈ NPWithOracle A encBits ∧
      ∀ x : List Bool, N ≤ x.length →
        (x ∉ L → ∀ s : Fin (r.eval x.length) → Bool,
          evalQueryPlan L' (M (x, List.ofFn s)) = false) ∧
        (x ∈ L → ε x.length * (2 : ℝ) ^ (r.eval x.length) ≤
          (acceptCount (fun p => evalQueryPlan L' (M p)) x (r.eval x.length) : ℝ))) :
    L ∈ RPNPWithOracle A q ε := by
  classical
  obtain ⟨r, M, L', hM, hL', hdec⟩ := hL
  have hfin : (L ∩ {x : List Bool | x.length < N}).Finite :=
    (List.finite_length_lt Bool N).subset Set.inter_subset_right
  obtain ⟨tbl, htbl, htbl_iff⟩ := hfin.mem_P (enc := encBits)
  let M' : List Bool × List Bool → QueryPlan q Bool := fun p =>
    if decide (N ≤ p.1.length) then M p else (fun _ => [], fun _ => tbl p.1)
  have hcond : ComputableInPolyTime (fun p : List Bool × List Bool => decide (N ≤ p.1.length))
      (encPair encBits encBits) encBool := by
    have hlen : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length)
        (encPair encBits encBits) encUnary :=
      (ComputableInPolyTime.encoding_length encBits).comp (ComputableInPolyTime.fst _ _)
    exact ComputableInPolyTime.unary_le' (.const N) hlen
  have hM' : ComputableInPolyTimeWithOracle A M' (encPair encBits encBits)
      (encQueryPlan q encBool) := by
    let combine : (List Bool × List Bool) → QueryPlan q Bool → QueryPlan q Bool := fun p res =>
      if decide (N ≤ p.1.length) then res else (fun _ => [], fun _ => tbl p.1)
    have hcomb : ComputableInPolyTime (fun pair : (List Bool × List Bool) × QueryPlan q Bool =>
        combine pair.1 pair.2)
        (encPair (encPair encBits encBits) (encQueryPlan q encBool)) (encQueryPlan q encBool) := by
      refine ComputableInPolyTime.ite' (hcond.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) ?_
      refine (ComputableInPolyTime.const _).prod ?_
      refine ComputableInPolyTime.pi fun _ =>
        htbl.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    exact hM.map_with hcomb
  refine ⟨r, M', L', hM', hL', fun x => ?_⟩
  by_cases hx : N ≤ x.length
  · refine ⟨fun hnot s => ?_, fun hmem => ?_⟩
    · simpa [M', hx] using (hdec x hx).1 hnot s
    · have hacc : acceptCount (fun p => evalQueryPlan L' (M' p)) x (r.eval x.length) =
          acceptCount (fun p => evalQueryPlan L' (M p)) x (r.eval x.length) :=
        acceptCount_congr (fun w => by simp [M', hx]) _
      rw [hacc]
      exact (hdec x hx).2 hmem
  · have hxlt : x.length < N := Nat.lt_of_not_ge hx
    have htbl_eq : tbl x = decide (x ∈ L) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact (htbl_iff x).symm.trans ⟨fun h => h.1, fun h => ⟨h, hxlt⟩⟩
    refine ⟨fun hnot s => by simp [M', hx, evalQueryPlan_const, htbl_eq, hnot], fun hmem => ?_⟩
    have hacc : acceptCount (fun p => evalQueryPlan L' (M' p)) x (r.eval x.length) =
        2 ^ (r.eval x.length) := by
      have : acceptCount (fun p => evalQueryPlan L' (M' p)) x (r.eval x.length) =
          acceptCount (fun _ => true) x (r.eval x.length) :=
        acceptCount_congr (fun w => by simp [M', hx, evalQueryPlan_const, htbl_eq, hmem]) _
      rw [this, acceptCount_true]
    rw [hacc, Nat.cast_pow, Nat.cast_ofNat]
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (r.eval x.length) := by positivity
    nlinarith [hε x.length hxlt]

/-- Patching a `ZPP_ε^{NP||[q], A}` algorithm below length `N` by a hardcoded finite lookup table
achieves exact probability `1` and zero-sided error on all inputs of length `< N`. -/
theorem mem_ZPPNPWithOracle_of_ge {A : Set (List Bool)} {q : ℕ} {ε : ℕ → ℝ}
    {L : Set (List Bool)} (N : ℕ) (hε : ∀ n < N, ε n ≤ 1)
    (hL : ∃ (r : Polynomial ℕ) (M : List Bool × List Bool → QueryPlan q (Option Bool))
      (L' : Set (List Bool)),
      ComputableInPolyTimeWithOracle A M (encPair encBits encBits)
        (encQueryPlan q (encOption encBool)) ∧
      L' ∈ NPWithOracle A encBits ∧
      ∀ x : List Bool, N ≤ x.length →
        (∀ s : Fin (r.eval x.length) → Bool, ∀ b : Bool,
          evalQueryPlan L' (M (x, List.ofFn s)) = some b → (b = true ↔ x ∈ L)) ∧
        ε x.length * (2 : ℝ) ^ (r.eval x.length) ≤
          (acceptCount (fun p => (evalQueryPlan L' (M p)).isSome) x (r.eval x.length) : ℝ)) :
    L ∈ ZPPNPWithOracle A q ε := by
  classical
  obtain ⟨r, M, L', hM, hL', hdec⟩ := hL
  have hfin : (L ∩ {x : List Bool | x.length < N}).Finite :=
    (List.finite_length_lt Bool N).subset Set.inter_subset_right
  obtain ⟨tbl, htbl, htbl_iff⟩ := hfin.mem_P (enc := encBits)
  let M' : List Bool × List Bool → QueryPlan q (Option Bool) := fun p =>
    if decide (N ≤ p.1.length) then M p else (fun _ => [], fun _ => some (tbl p.1))
  have hcond : ComputableInPolyTime (fun p : List Bool × List Bool => decide (N ≤ p.1.length))
      (encPair encBits encBits) encBool := by
    have hlen : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length)
        (encPair encBits encBits) encUnary :=
      (ComputableInPolyTime.encoding_length encBits).comp (ComputableInPolyTime.fst _ _)
    exact ComputableInPolyTime.unary_le' (.const N) hlen
  have hM' : ComputableInPolyTimeWithOracle A M' (encPair encBits encBits)
      (encQueryPlan q (encOption encBool)) := by
    let combine : (List Bool × List Bool) → QueryPlan q (Option Bool) →
        QueryPlan q (Option Bool) := fun p res =>
      if decide (N ≤ p.1.length) then res else (fun _ => [], fun _ => some (tbl p.1))
    have hcomb : ComputableInPolyTime
        (fun pair : (List Bool × List Bool) × QueryPlan q (Option Bool) =>
          combine pair.1 pair.2)
        (encPair (encPair encBits encBits) (encQueryPlan q (encOption encBool)))
        (encQueryPlan q (encOption encBool)) := by
      refine ComputableInPolyTime.ite' (hcond.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) ?_
      refine (ComputableInPolyTime.const _).prod ?_
      refine ComputableInPolyTime.pi fun _ => ?_
      have ht : ComputableInPolyTime
          (fun pair : (List Bool × List Bool) × QueryPlan q (Option Bool) => tbl pair.1.1)
          (encPair (encPair encBits encBits) (encQueryPlan q (encOption encBool))) encBool :=
        htbl.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
      fun_prop
    exact hM.map_with hcomb
  refine ⟨r, M', L', hM', hL', fun x => ?_⟩
  by_cases hx : N ≤ x.length
  · refine ⟨fun s b hb => ?_, ?_⟩
    · exact (hdec x hx).1 s b (by simpa [M', hx] using hb)
    · have hacc : acceptCount (fun p => (evalQueryPlan L' (M' p)).isSome) x (r.eval x.length) =
          acceptCount (fun p => (evalQueryPlan L' (M p)).isSome) x (r.eval x.length) :=
        acceptCount_congr (fun w => by simp [M', hx]) _
      rw [hacc]
      exact (hdec x hx).2
  · have hxlt : x.length < N := Nat.lt_of_not_ge hx
    have htbl_eq : tbl x = decide (x ∈ L) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact (htbl_iff x).symm.trans ⟨fun h => h.1, fun h => ⟨h, hxlt⟩⟩
    refine ⟨fun s b hb => ?_, ?_⟩
    · simp only [M', hx, decide_false, Bool.false_eq_true, ↓reduceIte, evalQueryPlan_const,
        Option.some.injEq] at hb
      rw [← hb, htbl_eq, decide_eq_true_eq]
    · have hacc : acceptCount (fun p => (evalQueryPlan L' (M' p)).isSome) x (r.eval x.length) =
          2 ^ (r.eval x.length) := by
        have : acceptCount (fun p => (evalQueryPlan L' (M' p)).isSome) x (r.eval x.length) =
            acceptCount (fun _ => true) x (r.eval x.length) :=
          acceptCount_congr (fun w => by simp [M', hx, evalQueryPlan_const]) _
        rw [this, acceptCount_true]
      rw [hacc, Nat.cast_pow, Nat.cast_ofNat]
      have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (r.eval x.length) := by positivity
      nlinarith [hε x.length hxlt]

/-! ### Decision Tree Complexity with DNF Oracle Queries -/

/-- The width of a DNF formula: the maximum number of literals in any of its terms (`0` if
empty). -/
def dnfWidth {ι : Type*} (φ : DNF ι) : ℕ :=
  φ.foldr (fun t acc => max t.length acc) 0

/-- Every term in `φ` has length at most `dnfWidth φ`. -/
theorem length_le_dnfWidth {ι : Type*} {φ : DNF ι} {t : Term ι} (ht : t ∈ φ) :
    t.length ≤ dnfWidth φ := by
  induction φ with
  | nil => cases ht
  | cons hd tl ih =>
    simp only [dnfWidth, List.foldr_cons]
    rcases List.mem_cons.mp ht with rfl | htl
    · exact le_max_left _ _
    · exact (ih htl).trans (le_max_right _ _)

/-- `dnfWidth φ ≤ w` iff every term in `φ` has length at most `w`. -/
theorem dnfWidth_le_iff {ι : Type*} {φ : DNF ι} {w : ℕ} :
    dnfWidth φ ≤ w ↔ ∀ t ∈ φ, t.length ≤ w := by
  constructor
  · intro h t ht
    exact (length_le_dnfWidth ht).trans h
  · intro h
    induction φ with
    | nil => simp [dnfWidth]
    | cons hd tl ih =>
      simp only [dnfWidth, List.foldr_cons, max_le_iff]
      exact ⟨h hd List.mem_cons_self, ih fun t ht => h t (List.mem_cons_of_mem _ ht)⟩

/-- The width of the concatenation of two DNFs is the maximum of their widths. -/
@[simp]
theorem dnfWidth_append {ι : Type*} (φ ψ : DNF ι) :
    dnfWidth (φ ++ ψ) = max (dnfWidth φ) (dnfWidth ψ) := by
  apply le_antisymm
  · rw [dnfWidth_le_iff]
    intro t ht
    rcases List.mem_append.mp ht with hφ | hψ
    · exact (length_le_dnfWidth hφ).trans (le_max_left _ _)
    · exact (length_le_dnfWidth hψ).trans (le_max_right _ _)
  · exact max_le
      (dnfWidth_le_iff.mpr fun t ht => length_le_dnfWidth (List.mem_append_left _ ht))
      (dnfWidth_le_iff.mpr fun t ht => length_le_dnfWidth (List.mem_append_right _ ht))

/-- A leaf label of a `q`-query DNF-oracle decision tree: a `q`-tuple of DNFs and an output truth
table `out : (Fin q → Bool) → β`. -/
@[ext]
structure NPOracleLeaf (ι : Type*) (q : ℕ) (β : Type*) where
  /-- The `q` nonadaptive DNF queries evaluated at this leaf. -/
  dnfs : Fin q → DNF ι
  /-- The output truth table applied to the `q` DNF answers. -/
  out : (Fin q → Bool) → β

namespace NPOracleLeaf

/-- Evaluate a leaf on input `x : ι → Bool`. -/
@[expose]
def eval {ι : Type*} {q : ℕ} {β : Type*} (leaf : NPOracleLeaf ι q β) (x : ι → Bool) : β :=
  leaf.out (fun i => (leaf.dnfs i).eval x)

/-- The maximum width of the `q` DNFs at this leaf. -/
def maxWidth {ι : Type*} {q : ℕ} {β : Type*} (leaf : NPOracleLeaf ι q β) : ℕ :=
  Finset.univ.sup (fun i => dnfWidth (leaf.dnfs i))

/-- Every DNF at a leaf has width at most `leaf.maxWidth`. -/
theorem dnfWidth_le_maxWidth {ι : Type*} {q : ℕ} {β : Type*}
    (leaf : NPOracleLeaf ι q β) (i : Fin q) :
    dnfWidth (leaf.dnfs i) ≤ leaf.maxWidth :=
  Finset.le_sup (f := fun j => dnfWidth (leaf.dnfs j)) (Finset.mem_univ i)

/-- `leaf.maxWidth ≤ w` iff every DNF at the leaf has width at most `w`. -/
theorem maxWidth_le_iff {ι : Type*} {q : ℕ} {β : Type*}
    {leaf : NPOracleLeaf ι q β} {w : ℕ} :
    leaf.maxWidth ≤ w ↔ ∀ i : Fin q, dnfWidth (leaf.dnfs i) ≤ w := by
  simp [maxWidth, Finset.sup_le_iff]

end NPOracleLeaf

/-- A deterministic decision tree with `q` nonadaptive DNF oracle queries at each leaf. -/
abbrev NPOracleDTree (ι : Type*) (q : ℕ) (β : Type*) : Type _ :=
  DecisionTree ι (NPOracleLeaf ι q β)

/-- Evaluate a deterministic DNF-oracle decision tree on input `x`. -/
@[expose]
def npOracleDTreeEval {ι : Type*} {q : ℕ} {β : Type*}
    (t : NPOracleDTree ι q β) (x : ι → Bool) : β :=
  (t.eval x).eval x

/-- The maximum DNF width across all leaves of a deterministic DNF-oracle decision tree. -/
@[expose]
def npOracleDTreeMaxWidth {ι : Type*} {q : ℕ} {β : Type*} : NPOracleDTree ι q β → ℕ
  | .leaf l => l.maxWidth
  | .node _ t₀ t₁ => max (npOracleDTreeMaxWidth t₀) (npOracleDTreeMaxWidth t₁)

/-- The leaf reached on input `x` has width at most `npOracleDTreeMaxWidth t`. -/
theorem maxWidth_eval_le {ι : Type*} {q : ℕ} {β : Type*}
    (t : NPOracleDTree ι q β) (x : ι → Bool) :
    (t.eval x).maxWidth ≤ npOracleDTreeMaxWidth t := by
  induction t with
  | leaf l => exact le_rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.eval_node, npOracleDTreeMaxWidth]
    cases x i
    · exact ih₀.trans (le_max_left _ _)
    · exact ih₁.trans (le_max_right _ _)

/-- The leaf reached by a deterministic DNF-oracle decision tree on the all-false input. -/
@[expose]
def npOracleDTreeAllZeroLeaf {ι : Type*} {q : ℕ} {β : Type*} (t : NPOracleDTree ι q β) :
    NPOracleLeaf ι q β :=
  t.eval (fun _ => false)

/-- If `x` is `false` on every bit queried on the all-zero path of `t`, then `t` reaches the
all-zero leaf on `x`. -/
theorem eval_eq_allZeroLeaf {ι : Type*} [DecidableEq ι] {q : ℕ} {β : Type*}
    (t : NPOracleDTree ι q β) {x : ι → Bool}
    (hx : ∀ i ∈ t.queries (fun _ => false), x i = false) :
    t.eval x = npOracleDTreeAllZeroLeaf t :=
  DecisionTree.eval_eq_of_forall_mem_queries t hx

/-- The cost of a deterministic DNF-oracle decision tree: height plus maximum DNF width. -/
@[expose]
def npOracleDTreeCost {ι : Type*} {q : ℕ} {β : Type*} (t : NPOracleDTree ι q β) : ℕ :=
  t.depth + npOracleDTreeMaxWidth t

/-- A randomized decision tree with `q` nonadaptive DNF oracle queries: the uniform distribution
over a nonempty finite multiset of deterministic `NPOracleDTree`s. -/
@[ext]
structure RandNPOracleDTree (ι : Type*) (q : ℕ) (β : Type*) where
  /-- Size of the uniform multiset of deterministic trees. -/
  size : ℕ
  /-- The multiset is nonempty. -/
  size_pos : 0 < size
  /-- The indexed deterministic trees. -/
  tree : Fin size → NPOracleDTree ι q β

namespace RandNPOracleDTree

/-- Maximum height among all deterministic trees in the multiset. -/
def height {ι : Type*} {q : ℕ} {β : Type*} (T : RandNPOracleDTree ι q β) : ℕ :=
  Finset.univ.sup (fun s => (T.tree s).depth)

/-- `T.height ≤ h` iff every deterministic tree in `T` has depth at most `h`. -/
theorem height_le_iff {ι : Type*} {q : ℕ} {β : Type*}
    {T : RandNPOracleDTree ι q β} {h : ℕ} :
    T.height ≤ h ↔ ∀ s : Fin T.size, (T.tree s).depth ≤ h := by
  simp [height, Finset.sup_le_iff]

/-- Maximum DNF width across all leaves of all trees in the multiset. -/
def maxWidth {ι : Type*} {q : ℕ} {β : Type*} (T : RandNPOracleDTree ι q β) : ℕ :=
  Finset.univ.sup (fun s => npOracleDTreeMaxWidth (T.tree s))

/-- `T.maxWidth ≤ w` iff every deterministic tree in `T` has max DNF width at most `w`. -/
theorem maxWidth_le_iff {ι : Type*} {q : ℕ} {β : Type*}
    {T : RandNPOracleDTree ι q β} {w : ℕ} :
    T.maxWidth ≤ w ↔ ∀ s : Fin T.size, npOracleDTreeMaxWidth (T.tree s) ≤ w := by
  simp [maxWidth, Finset.sup_le_iff]

/-- Cost of a randomized DNF-oracle decision tree: maximum height plus maximum DNF width. -/
@[expose]
def cost {ι : Type*} {q : ℕ} {β : Type*} (T : RandNPOracleDTree ι q β) : ℕ :=
  T.height + T.maxWidth

/-- Every deterministic component tree has cost at most `T.cost`. -/
theorem tree_cost_le {ι : Type*} {q : ℕ} {β : Type*}
    (T : RandNPOracleDTree ι q β) (s : Fin T.size) :
    npOracleDTreeCost (T.tree s) ≤ T.cost :=
  Nat.add_le_add
    (Finset.le_sup (f := fun i => (T.tree i).depth) (Finset.mem_univ s))
    (Finset.le_sup (f := fun i => npOracleDTreeMaxWidth (T.tree i)) (Finset.mem_univ s))

end RandNPOracleDTree

/-- A partial Boolean function on bit strings `ι → Bool`. -/
@[ext]
structure PartialBoolFn (ι : Type*) where
  /-- The promise domain of valid inputs. -/
  dom : Set (ι → Bool)
  /-- The Boolean output on valid inputs. -/
  val : (ι → Bool) → Bool

/-- Two-sided error correctness of a randomized `q`-query DNF-oracle decision tree for a partial
Boolean function `f` with advantage `ε`. -/
@[expose]
def RandNPOracleDTree.ComputesBPP {ι : Type*} {q : ℕ}
    (T : RandNPOracleDTree ι q Bool) (ε : ℝ) (f : PartialBoolFn ι) : Prop :=
  ∀ x ∈ f.dom,
    ((1 : ℝ) / 2 + (1 / 2) * ε) * (T.size : ℝ) ≤
      ((Finset.univ.filter fun s : Fin T.size =>
        npOracleDTreeEval (T.tree s) x = f.val x).card : ℝ)

/-- One-sided error correctness of a randomized `q`-query DNF-oracle decision tree for a partial
Boolean function `f` with advantage `ε`. -/
@[expose]
def RandNPOracleDTree.ComputesRP {ι : Type*} {q : ℕ}
    (T : RandNPOracleDTree ι q Bool) (ε : ℝ) (f : PartialBoolFn ι) : Prop :=
  ∀ x ∈ f.dom,
    (f.val x = false → ∀ s : Fin T.size, npOracleDTreeEval (T.tree s) x = false) ∧
    (f.val x = true →
      ε * (T.size : ℝ) ≤
        ((Finset.univ.filter fun s : Fin T.size =>
          npOracleDTreeEval (T.tree s) x = true).card : ℝ))

/-- Zero-sided error correctness of a randomized `q`-query DNF-oracle decision tree for a partial
Boolean function `f` with advantage `ε`. -/
@[expose]
def RandNPOracleDTree.ComputesZPP {ι : Type*} {q : ℕ}
    (T : RandNPOracleDTree ι q (Option Bool)) (ε : ℝ) (f : PartialBoolFn ι) : Prop :=
  ∀ x ∈ f.dom,
    (∀ s : Fin T.size, ∀ b : Bool, npOracleDTreeEval (T.tree s) x = some b → b = f.val x) ∧
    ε * (T.size : ℝ) ≤
      ((Finset.univ.filter fun s : Fin T.size =>
        (npOracleDTreeEval (T.tree s) x).isSome).card : ℝ)

/-- Minimum cost of a `BPP_ε^{NP||[q]}`-type decision tree for `f` (in `ℕ∞`). -/
noncomputable def bppNPdtCost {ι : Type*} (q : ℕ) (ε : ℝ) (f : PartialBoolFn ι) : ℕ∞ :=
  ⨅ (T : RandNPOracleDTree ι q Bool) (_ : T.ComputesBPP ε f), (T.cost : ℕ∞)

/-- Minimum cost of an `RP_ε^{NP||[q]}`-type decision tree for `f` (in `ℕ∞`). -/
noncomputable def rpNPdtCost {ι : Type*} (q : ℕ) (ε : ℝ) (f : PartialBoolFn ι) : ℕ∞ :=
  ⨅ (T : RandNPOracleDTree ι q Bool) (_ : T.ComputesRP ε f), (T.cost : ℕ∞)

/-- Minimum cost of a `ZPP_ε^{NP||[q]}`-type decision tree for `f` (in `ℕ∞`). -/
noncomputable def zppNPdtCost {ι : Type*} (q : ℕ) (ε : ℝ) (f : PartialBoolFn ι) : ℕ∞ :=
  ⨅ (T : RandNPOracleDTree ι q (Option Bool)) (_ : T.ComputesZPP ε f), (T.cost : ℕ∞)

/-- Upper bound witness lemma for `bppNPdtCost`. -/
theorem bppNPdtCost_le {ι : Type*} {q : ℕ} {ε : ℝ} {f : PartialBoolFn ι}
    (T : RandNPOracleDTree ι q Bool) (hT : T.ComputesBPP ε f) :
    bppNPdtCost q ε f ≤ T.cost :=
  iInf₂_le T hT

/-- Lower bound lemma for `bppNPdtCost`. -/
theorem le_bppNPdtCost {ι : Type*} {q : ℕ} {ε : ℝ} {f : PartialBoolFn ι} {c : ℕ}
    (h : ∀ T : RandNPOracleDTree ι q Bool, T.ComputesBPP ε f → c ≤ T.cost) :
    (c : ℕ∞) ≤ bppNPdtCost q ε f :=
  le_iInf₂ fun T hT => Nat.cast_le.mpr (h T hT)

/-- Upper bound witness lemma for `rpNPdtCost`. -/
theorem rpNPdtCost_le {ι : Type*} {q : ℕ} {ε : ℝ} {f : PartialBoolFn ι}
    (T : RandNPOracleDTree ι q Bool) (hT : T.ComputesRP ε f) :
    rpNPdtCost q ε f ≤ T.cost :=
  iInf₂_le T hT

/-- Lower bound lemma for `rpNPdtCost`. -/
theorem le_rpNPdtCost {ι : Type*} {q : ℕ} {ε : ℝ} {f : PartialBoolFn ι} {c : ℕ}
    (h : ∀ T : RandNPOracleDTree ι q Bool, T.ComputesRP ε f → c ≤ T.cost) :
    (c : ℕ∞) ≤ rpNPdtCost q ε f :=
  le_iInf₂ fun T hT => Nat.cast_le.mpr (h T hT)

/-- Upper bound witness lemma for `zppNPdtCost`. -/
theorem zppNPdtCost_le {ι : Type*} {q : ℕ} {ε : ℝ} {f : PartialBoolFn ι}
    (T : RandNPOracleDTree ι q (Option Bool)) (hT : T.ComputesZPP ε f) :
    zppNPdtCost q ε f ≤ T.cost :=
  iInf₂_le T hT

/-- Lower bound lemma for `zppNPdtCost`. -/
theorem le_zppNPdtCost {ι : Type*} {q : ℕ} {ε : ℝ} {f : PartialBoolFn ι} {c : ℕ}
    (h : ∀ T : RandNPOracleDTree ι q (Option Bool), T.ComputesZPP ε f → c ≤ T.cost) :
    (c : ℕ∞) ≤ zppNPdtCost q ε f :=
  le_iInf₂ fun T hT => Nat.cast_le.mpr (h T hT)

/-- `BPP_ε^{NP||[q]dt}`: families of partial Boolean functions on `{0,1}^n` with
`BPP_ε^{NP||[q]dt}(F_n) ≤ polylog(n)`. -/
def BPPNPdt (q : ℕ) (ε : ℕ → ℝ) : Set ((n : ℕ) → PartialBoolFn (Fin n)) :=
  {F | ∃ (C N : ℕ), ∀ n ≥ N, bppNPdtCost q (ε n) (F n) ≤ ((Nat.log 2 n + 1) ^ C : ℕ)}

/-- Membership characterization for `BPPNPdt`. -/
theorem mem_BPPNPdt_iff {q : ℕ} {ε : ℕ → ℝ} {F : (n : ℕ) → PartialBoolFn (Fin n)} :
    F ∈ BPPNPdt q ε ↔
      ∃ (C N : ℕ), ∀ n ≥ N, bppNPdtCost q (ε n) (F n) ≤ ((Nat.log 2 n + 1) ^ C : ℕ) := Iff.rfl

/-- `BPP_{>ε}^{NP||[q]dt}`: union over constants `c` of `BPP_{ε + log^{-c} n}^{NP||[q]dt}`. -/
noncomputable def BPPNPdtAbove (q : ℕ) (ε : ℝ) : Set ((n : ℕ) → PartialBoolFn (Fin n)) :=
  ⋃ (c : ℕ) (N : ℕ), BPPNPdt q (fun n => if n < N then -1 else ε + ((Nat.log 2 n : ℝ) ^ c)⁻¹)

/-- Membership characterization for `BPPNPdtAbove`. -/
theorem mem_BPPNPdtAbove_iff {q : ℕ} {ε : ℝ} {F : (n : ℕ) → PartialBoolFn (Fin n)} :
    F ∈ BPPNPdtAbove q ε ↔
      ∃ c N : ℕ, F ∈ BPPNPdt q (fun n => if n < N then -1 else ε + ((Nat.log 2 n : ℝ) ^ c)⁻¹) := by
  simp only [BPPNPdtAbove, Set.mem_iUnion]

/-- `BPP_{ε>}^{NP||[q]dt}`: intersection over constants `d` of `BPP_{ε - n^{-d}}^{NP||[q]dt}`. -/
noncomputable def BPPNPdtBelow (q : ℕ) (ε : ℝ) : Set ((n : ℕ) → PartialBoolFn (Fin n)) :=
  ⋂ (d : ℕ), BPPNPdt q (fun n => ε - ((n : ℝ) ^ d)⁻¹)

/-- Membership characterization for `BPPNPdtBelow`. -/
theorem mem_BPPNPdtBelow_iff {q : ℕ} {ε : ℝ} {F : (n : ℕ) → PartialBoolFn (Fin n)} :
    F ∈ BPPNPdtBelow q ε ↔ ∀ d : ℕ, F ∈ BPPNPdt q (fun n => ε - ((n : ℝ) ^ d)⁻¹) := by
  simp only [BPPNPdtBelow, Set.mem_iInter]

/-- `RP_ε^{NP||[q]dt}`: families with `RP_ε^{NP||[q]dt}(F_n) ≤ polylog(n)`. -/
def RPNPdt (q : ℕ) (ε : ℕ → ℝ) : Set ((n : ℕ) → PartialBoolFn (Fin n)) :=
  {F | ∃ (C N : ℕ), ∀ n ≥ N, rpNPdtCost q (ε n) (F n) ≤ ((Nat.log 2 n + 1) ^ C : ℕ)}

/-- Membership characterization for `RPNPdt`. -/
theorem mem_RPNPdt_iff {q : ℕ} {ε : ℕ → ℝ} {F : (n : ℕ) → PartialBoolFn (Fin n)} :
    F ∈ RPNPdt q ε ↔
      ∃ (C N : ℕ), ∀ n ≥ N, rpNPdtCost q (ε n) (F n) ≤ ((Nat.log 2 n + 1) ^ C : ℕ) := Iff.rfl

/-- `RP_{>ε}^{NP||[q]dt}`. -/
noncomputable def RPNPdtAbove (q : ℕ) (ε : ℝ) : Set ((n : ℕ) → PartialBoolFn (Fin n)) :=
  ⋃ (c : ℕ) (N : ℕ), RPNPdt q (fun n => if n < N then 0 else ε + ((Nat.log 2 n : ℝ) ^ c)⁻¹)

/-- Membership characterization for `RPNPdtAbove`. -/
theorem mem_RPNPdtAbove_iff {q : ℕ} {ε : ℝ} {F : (n : ℕ) → PartialBoolFn (Fin n)} :
    F ∈ RPNPdtAbove q ε ↔
      ∃ c N : ℕ, F ∈ RPNPdt q (fun n => if n < N then 0 else ε + ((Nat.log 2 n : ℝ) ^ c)⁻¹) := by
  simp only [RPNPdtAbove, Set.mem_iUnion]

/-- `RP_{ε>}^{NP||[q]dt}`. -/
noncomputable def RPNPdtBelow (q : ℕ) (ε : ℝ) : Set ((n : ℕ) → PartialBoolFn (Fin n)) :=
  ⋂ (d : ℕ), RPNPdt q (fun n => ε - ((n : ℝ) ^ d)⁻¹)

/-- Membership characterization for `RPNPdtBelow`. -/
theorem mem_RPNPdtBelow_iff {q : ℕ} {ε : ℝ} {F : (n : ℕ) → PartialBoolFn (Fin n)} :
    F ∈ RPNPdtBelow q ε ↔ ∀ d : ℕ, F ∈ RPNPdt q (fun n => ε - ((n : ℝ) ^ d)⁻¹) := by
  simp only [RPNPdtBelow, Set.mem_iInter]

/-- `ZPP_ε^{NP||[q]dt}`: families with `ZPP_ε^{NP||[q]dt}(F_n) ≤ polylog(n)`. -/
def ZPPNPdt (q : ℕ) (ε : ℕ → ℝ) : Set ((n : ℕ) → PartialBoolFn (Fin n)) :=
  {F | ∃ (C N : ℕ), ∀ n ≥ N, zppNPdtCost q (ε n) (F n) ≤ ((Nat.log 2 n + 1) ^ C : ℕ)}

/-- Membership characterization for `ZPPNPdt`. -/
theorem mem_ZPPNPdt_iff {q : ℕ} {ε : ℕ → ℝ} {F : (n : ℕ) → PartialBoolFn (Fin n)} :
    F ∈ ZPPNPdt q ε ↔
      ∃ (C N : ℕ), ∀ n ≥ N, zppNPdtCost q (ε n) (F n) ≤ ((Nat.log 2 n + 1) ^ C : ℕ) := Iff.rfl

/-- `ZPP_{>ε}^{NP||[q]dt}`. -/
noncomputable def ZPPNPdtAbove (q : ℕ) (ε : ℝ) : Set ((n : ℕ) → PartialBoolFn (Fin n)) :=
  ⋃ (c : ℕ) (N : ℕ), ZPPNPdt q (fun n => if n < N then 0 else ε + ((Nat.log 2 n : ℝ) ^ c)⁻¹)

/-- Membership characterization for `ZPPNPdtAbove`. -/
theorem mem_ZPPNPdtAbove_iff {q : ℕ} {ε : ℝ} {F : (n : ℕ) → PartialBoolFn (Fin n)} :
    F ∈ ZPPNPdtAbove q ε ↔
      ∃ c N : ℕ, F ∈ ZPPNPdt q (fun n => if n < N then 0 else ε + ((Nat.log 2 n : ℝ) ^ c)⁻¹) := by
  simp only [ZPPNPdtAbove, Set.mem_iUnion]

/-- `ZPP_{ε>}^{NP||[q]dt}`. -/
noncomputable def ZPPNPdtBelow (q : ℕ) (ε : ℝ) : Set ((n : ℕ) → PartialBoolFn (Fin n)) :=
  ⋂ (d : ℕ), ZPPNPdt q (fun n => ε - ((n : ℝ) ^ d)⁻¹)

/-- Membership characterization for `ZPPNPdtBelow`. -/
theorem mem_ZPPNPdtBelow_iff {q : ℕ} {ε : ℝ} {F : (n : ℕ) → PartialBoolFn (Fin n)} :
    F ∈ ZPPNPdtBelow q ε ↔ ∀ d : ℕ, F ∈ ZPPNPdt q (fun n => ε - ((n : ℝ) ^ d)⁻¹) := by
  simp only [ZPPNPdtBelow, Set.mem_iInter]

end Cslib.Complexity
