module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# One-Way Partition Bound and Public-Coin Communication Complexity

This module formalizes the one-way partition bound linear program and proves that its logarithm
characterizes public-coin randomized one-way communication complexity for arbitrary partial
functions `f : X → Y → Option Z` on finite alphabets (with `X` and `Z` nonempty).

## Main definitions

* `DetOneWayProtocol`, `PublicCoinOneWay`, `oneWayMinMessages`, `oneWayCommComplexity`:
  one-way deterministic and public-coin randomized protocols with finite message alphabet `Fin M`,
  and logarithmic communication cost `log₂ M`.
* `DetOneWayBitProtocol`, `PublicCoinOneWayBit`, `oneWayBitComplexity`: fixed-length bitstring
  one-way protocols using `Cslib.BitString c`, linked to `oneWayCommComplexity` by
  `oneWayBitComplexity_eq_clog` and `oneWayBitComplexity_eq_ceil_comm`.
* `DetZeroCommProtocol`, `PublicCoinZeroComm`, `HasUniformEfficiency`, `oneWayEfficiency`:
  one-way zero-communication protocols with abort and their optimal uniform non-abort efficiency.
* `PrimalSolution`, `DualSolution`, `oneWayPartitionBound`, `oneWayPartitionDual`: the primal
  and dual linear programs defining the one-way `ε`-partition bound.

## Main results

* `dual_obj_le_primal_obj`, `exists_optimal_primal_dual`, `oneWayPartitionBound_eq_dual`:
  weak duality, primal/dual attainment, and strong LP duality for the one-way partition bound.
* `oneWayEfficiency_eq_inv_partitionBound`, `oneWayPartitionBound_eq_inv_efficiency`:
  exact reciprocal identity between the one-way partition bound and zero-communication efficiency.
* `logb_inv_efficiency_le_oneWayCommComplexity`, `oneWayCommComplexity_le_logb_inv_efficiency`:
  mutual simulations between public-coin one-way protocols and zero-communication protocols.
* `oneWayCommComplexity_partitionBound_characterization` and
  `oneWayBitComplexity_partitionBound_characterization`: tight characterization of public-coin
  one-way randomized communication complexity via the logarithm of the one-way partition bound.
-/

public section

namespace CslibFrontier.Computability.Communication

open Cslib Cslib.Probability Matrix

/-! ### One-way communication protocols -/

/-- A deterministic one-way communication protocol in which Alice sends a message in `Fin M` and
Bob outputs an element of `Z`. -/
@[ext]
structure DetOneWayProtocol (X Y Z : Type*) (M : ℕ) where
  /-- Alice's message function into `Fin M`. -/
  send : X → Fin M
  /-- Bob's output function given Alice's message and Bob's input `y`. -/
  output : Fin M → Y → Z

namespace DetOneWayProtocol

variable {X Y Z : Type*} {M : ℕ}

/-- Output of a deterministic one-way protocol on inputs `x` and `y`. -/
@[expose] def run (p : DetOneWayProtocol X Y Z M) (x : X) (y : Y) : Z :=
  p.output (p.send x) y

/-- Equivalence between `DetOneWayProtocol X Y Z M` and its pair of component functions. -/
def toProdEquiv (X Y Z : Type*) (M : ℕ) :
    DetOneWayProtocol X Y Z M ≃ (X → Fin M) × (Fin M → Y → Z) :=
  ⟨fun p => (p.send, p.output), fun q => ⟨q.1, q.2⟩, fun _ => rfl, fun _ => rfl⟩

instance instFinite [Finite X] [Finite Y] [Finite Z] : Finite (DetOneWayProtocol X Y Z M) :=
  Finite.of_equiv _ (toProdEquiv X Y Z M).symm

end DetOneWayProtocol

/-- Public-coin one-way communication protocol with message alphabet `Fin M`. -/
abbrev PublicCoinOneWay (X Y Z : Type*) (M : ℕ) : Type _ :=
  PMF (DetOneWayProtocol X Y Z M)

/-- Worst-case error probability of a public-coin one-way protocol on `(x, y)` against `z`. -/
noncomputable def oneWayErrorProb {X Y Z : Type*} {M : ℕ} (μ : PublicCoinOneWay X Y Z M)
    (x : X) (y : Y) (z : Z) : ℝ :=
  (μ.toOuterMeasure {p | p.run x y ≠ z}).toReal

/-- A public-coin one-way protocol solves partial function `f` with worst-case error at most `ε`. -/
def OneWaySolves {X Y Z : Type*} {M : ℕ} (μ : PublicCoinOneWay X Y Z M) (ε : ℝ)
    (f : X → Y → Option Z) : Prop :=
  ∀ x y z, f x y = some z → oneWayErrorProb μ x y z ≤ ε

/-- Minimum positive message-alphabet size of a public-coin one-way protocol solving `f` with
worst-case error at most `ε`. -/
noncomputable def oneWayMinMessages {X Y Z : Type*} (ε : ℝ) (f : X → Y → Option Z) : ℕ :=
  sInf {M : ℕ | 0 < M ∧ ∃ μ : PublicCoinOneWay X Y Z M, OneWaySolves μ ε f}

/-- Logarithmic one-way public-coin randomized communication complexity `log₂ M`. -/
noncomputable def oneWayCommComplexity {X Y Z : Type*} (ε : ℝ) (f : X → Y → Option Z) : ℝ :=
  Real.logb 2 (oneWayMinMessages ε f : ℝ)

/-! ### Fixed-length bitstring one-way protocols -/

/-- A deterministic one-way communication protocol in which Alice sends a `c`-bit string
(`Cslib.BitString c`) and Bob outputs an element of `Z`. -/
@[ext]
structure DetOneWayBitProtocol (X Y Z : Type*) (c : ℕ) where
  /-- Alice's `c`-bit message function. -/
  send : X → BitString c
  /-- Bob's output function upon receiving Alice's `c`-bit message and `y`. -/
  output : BitString c → Y → Z

namespace DetOneWayBitProtocol

variable {X Y Z : Type*} {c : ℕ}

/-- Output of a deterministic one-way bitstring protocol on inputs `x` and `y`. -/
@[expose] def run (p : DetOneWayBitProtocol X Y Z c) (x : X) (y : Y) : Z :=
  p.output (p.send x) y

/-- Equivalence between `c`-bit one-way protocols and `2 ^ c`-message one-way protocols. -/
noncomputable def equivMsg (X Y Z : Type*) (c : ℕ) :
    DetOneWayBitProtocol X Y Z c ≃ DetOneWayProtocol X Y Z (2 ^ c) :=
  let e : BitString c ≃ Fin (2 ^ c) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])
  { toFun p := ⟨fun x => e (p.send x), fun m y => p.output (e.symm m) y⟩
    invFun p := ⟨fun x => e.symm (p.send x), fun m y => p.output (e m) y⟩
    left_inv p := by
      apply DetOneWayBitProtocol.ext
      · funext x; exact e.symm_apply_apply (p.send x)
      · funext m y; exact congrArg (fun m' => p.output m' y) (e.symm_apply_apply m)
    right_inv p := by
      apply DetOneWayProtocol.ext
      · funext x; exact e.apply_symm_apply (p.send x)
      · funext m y; exact congrArg (fun m' => p.output m' y) (e.apply_symm_apply m) }

@[simp] theorem run_equivMsg (p : DetOneWayBitProtocol X Y Z c) (x : X) (y : Y) :
    (equivMsg X Y Z c p).run x y = p.run x y := by
  simp [equivMsg, DetOneWayProtocol.run, DetOneWayBitProtocol.run]

@[simp] theorem run_equivMsg_symm (p : DetOneWayProtocol X Y Z (2 ^ c)) (x : X) (y : Y) :
    ((equivMsg X Y Z c).symm p).run x y = p.run x y := by
  simp [equivMsg, DetOneWayProtocol.run, DetOneWayBitProtocol.run]

instance instFinite [Finite X] [Finite Y] [Finite Z] : Finite (DetOneWayBitProtocol X Y Z c) :=
  Finite.of_equiv _ (equivMsg X Y Z c).symm

end DetOneWayBitProtocol

/-- Public-coin one-way bitstring protocol sending `c` bits. -/
abbrev PublicCoinOneWayBit (X Y Z : Type*) (c : ℕ) : Type _ :=
  PMF (DetOneWayBitProtocol X Y Z c)

/-- Error probability of a `c`-bit public-coin one-way protocol on `(x, y)` against `z`. -/
noncomputable def oneWayBitErrorProb {X Y Z : Type*} {c : ℕ} (μ : PublicCoinOneWayBit X Y Z c)
    (x : X) (y : Y) (z : Z) : ℝ :=
  (μ.toOuterMeasure {p | p.run x y ≠ z}).toReal

/-- A `c`-bit public-coin one-way protocol solves `f` with worst-case error at most `ε`. -/
def OneWayBitSolves {X Y Z : Type*} {c : ℕ} (μ : PublicCoinOneWayBit X Y Z c) (ε : ℝ)
    (f : X → Y → Option Z) : Prop :=
  ∀ x y z, f x y = some z → oneWayBitErrorProb μ x y z ≤ ε

/-- Minimum integer bit-length of a public-coin one-way protocol solving `f` with error `≤ ε`. -/
noncomputable def oneWayBitComplexity {X Y Z : Type*} (ε : ℝ) (f : X → Y → Option Z) : ℕ :=
  sInf {c : ℕ | ∃ μ : PublicCoinOneWayBit X Y Z c, OneWayBitSolves μ ε f}

section OneWayBasic

variable {X Y Z : Type*}

/-- Embedding a `Fin M` protocol into a larger alphabet `Fin N` (`M ≤ N`) preserves error. -/
theorem exists_oneWaySolves_of_le {M N : ℕ} (hMN : M ≤ N) {ε : ℝ} {f : X → Y → Option Z}
    (hM : 0 < M) (μ : PublicCoinOneWay X Y Z M) (hμ : OneWaySolves μ ε f) :
    ∃ ν : PublicCoinOneWay X Y Z N, OneWaySolves ν ε f := by
  let embed : DetOneWayProtocol X Y Z M → DetOneWayProtocol X Y Z N := fun p =>
    { send := fun x => Fin.castLE hMN (p.send x)
      output := fun m y =>
        if h : m.val < M then p.output ⟨m.val, h⟩ y else p.output ⟨0, hM⟩ y }
  refine ⟨μ.map embed, fun x y z hxyz => ?_⟩
  have hrun (p : DetOneWayProtocol X Y Z M) : (embed p).run x y = p.run x y := by
    simp [embed, DetOneWayProtocol.run, (p.send x).isLt]
  have hpre : embed ⁻¹' {q | q.run x y ≠ z} = {p | p.run x y ≠ z} := by ext p; simp [hrun p]
  have herr : oneWayErrorProb (μ.map embed) x y z = oneWayErrorProb μ x y z := by
    rw [oneWayErrorProb, oneWayErrorProb, PMF.toOuterMeasure_map_apply, hpre]
  rw [herr]; exact hμ x y z hxyz

/-- Existence of a `c`-bit protocol is equivalent to existence of a `2 ^ c`-message protocol. -/
theorem exists_oneWayBitSolves_iff {c : ℕ} {ε : ℝ} {f : X → Y → Option Z} :
    (∃ μ : PublicCoinOneWayBit X Y Z c, OneWayBitSolves μ ε f) ↔
      ∃ ν : PublicCoinOneWay X Y Z (2 ^ c), OneWaySolves ν ε f := by
  constructor
  · rintro ⟨μ, hμ⟩
    refine ⟨μ.map (DetOneWayBitProtocol.equivMsg X Y Z c), fun x y z hxyz => ?_⟩
    rw [oneWayErrorProb, PMF.toOuterMeasure_map_apply,
      show (DetOneWayBitProtocol.equivMsg X Y Z c) ⁻¹' {q | q.run x y ≠ z} =
        {p | p.run x y ≠ z} by ext p; simp]
    exact hμ x y z hxyz
  · rintro ⟨ν, hν⟩
    refine ⟨ν.map (DetOneWayBitProtocol.equivMsg X Y Z c).symm, fun x y z hxyz => ?_⟩
    rw [oneWayBitErrorProb, PMF.toOuterMeasure_map_apply,
      show (DetOneWayBitProtocol.equivMsg X Y Z c).symm ⁻¹' {q | q.run x y ≠ z} =
        {p | p.run x y ≠ z} by ext p; simp]
    exact hν x y z hxyz

/-- Alice sending her entire input solves `f` with zero error using `|X|` messages. -/
theorem exists_oneWaySolves_card [Fintype X] [Nonempty Z]
    {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Option Z) :
    ∃ μ : PublicCoinOneWay X Y Z (Fintype.card X), OneWaySolves μ ε f := by
  classical
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let p : DetOneWayProtocol X Y Z (Fintype.card X) :=
    { send := fun x => e x, output := fun m y => (f (e.symm m) y).getD (Classical.arbitrary Z) }
  refine ⟨PMF.pure p, fun x y z hxyz => ?_⟩
  have hrun : p.run x y = z := by simp [p, DetOneWayProtocol.run, hxyz]
  have h0 : oneWayErrorProb (PMF.pure p) x y z = 0 := by
    rw [oneWayErrorProb, PMF.toOuterMeasure_pure_apply]; simp [hrun]
  linarith

/-- On finite nonempty types with `0 ≤ ε`, `oneWayMinMessages ε f` is positive and attained. -/
theorem oneWayMinMessages_spec [Finite X] [Nonempty X] [Nonempty Z]
    {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Option Z) :
    0 < oneWayMinMessages ε f ∧
      ∃ μ : PublicCoinOneWay X Y Z (oneWayMinMessages ε f), OneWaySolves μ ε f := by
  let := Fintype.ofFinite X
  have hne : {M : ℕ | 0 < M ∧ ∃ μ : PublicCoinOneWay X Y Z M, OneWaySolves μ ε f}.Nonempty :=
    ⟨Fintype.card X, Fintype.card_pos, exists_oneWaySolves_card hε f⟩
  exact Nat.sInf_mem hne

/-- Any feasible positive message count upper-bounds `oneWayMinMessages ε f`. -/
theorem oneWayMinMessages_le {M : ℕ} (hM : 0 < M) {ε : ℝ} {f : X → Y → Option Z}
    (μ : PublicCoinOneWay X Y Z M) (hμ : OneWaySolves μ ε f) :
    oneWayMinMessages ε f ≤ M :=
  Nat.sInf_le ⟨hM, μ, hμ⟩

/-- Bit-length complexity equals `Nat.clog 2` of minimum message-alphabet size. -/
theorem oneWayBitComplexity_eq_clog [Finite X] [Nonempty X] [Nonempty Z]
    {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Option Z) :
    oneWayBitComplexity ε f = Nat.clog 2 (oneWayMinMessages ε f) := by
  obtain ⟨hpos, μ₀, hμ₀⟩ := oneWayMinMessages_spec hε f
  have hmem : Nat.clog 2 (oneWayMinMessages ε f) ∈
      {c : ℕ | ∃ μ : PublicCoinOneWayBit X Y Z c, OneWayBitSolves μ ε f} := by
    rw [Set.mem_ofPred_eq, exists_oneWayBitSolves_iff]
    exact exists_oneWaySolves_of_le (Nat.le_pow_clog (by decide) _) hpos μ₀ hμ₀
  apply le_antisymm (Nat.sInf_le hmem)
  obtain ⟨μ, hμ⟩ := Nat.sInf_mem ⟨_, hmem⟩
  obtain ⟨ν, hν⟩ := exists_oneWayBitSolves_iff.mp ⟨μ, hμ⟩
  exact (Nat.clog_le_iff_le_pow (by decide)).mpr (oneWayMinMessages_le (by positivity) ν hν)

/-- Ceiling identity linking bit-length and logarithmic one-way communication complexity. -/
theorem oneWayBitComplexity_eq_ceil_comm [Finite X] [Nonempty X] [Nonempty Z]
    {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Option Z) :
    (oneWayBitComplexity ε f : ℤ) = ⌈oneWayCommComplexity ε f⌉ := by
  rw [oneWayBitComplexity_eq_clog hε f, oneWayCommComplexity]
  set M := oneWayMinMessages ε f
  have hMpos : 0 < M := (oneWayMinMessages_spec hε f).1
  have hMreal : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  have h2pos : (1 : ℝ) < 2 := by norm_num
  have hle : Real.logb 2 (M : ℝ) ≤ (Nat.clog 2 M : ℤ) := by
    rw [Real.logb_le_iff_le_rpow h2pos hMreal]; norm_cast; exact Nat.le_pow_clog (by decide) M
  symm; rw [Int.ceil_eq_iff]; refine ⟨?_, hle⟩
  by_cases h0 : Nat.clog 2 M = 0
  · have hM1 : M ≤ 1 := by
      simpa using (Nat.clog_le_iff_le_pow (b := 2) (by decide) (x := M) (y := 0)).mp (by omega)
    simp [show M = 1 by omega]
  · have h1 : 1 ≤ Nat.clog 2 M := Nat.one_le_iff_ne_zero.mpr h0
    have hlt : 2 ^ (Nat.clog 2 M - 1) < M := by
      by_contra hge; push Not at hge
      have := (Nat.clog_le_iff_le_pow (b := 2) (by decide)).mpr hge; omega
    rw [show ((Nat.clog 2 M : ℤ) - 1 : ℝ) = ((Nat.clog 2 M - 1 : ℕ) : ℝ) by
      rw [Int.cast_natCast, Nat.cast_sub h1, Nat.cast_one], Real.lt_logb_iff_rpow_lt h2pos hMreal]
    exact_mod_cast hlt

end OneWayBasic

/-! ### One-way zero-communication protocols with abort -/

/-- A deterministic one-way zero-communication protocol with abort: Alice decides whether not to
abort (`accept x = true`) and Bob independently outputs `output y : Z`. -/
@[ext]
structure DetZeroCommProtocol (X Y Z : Type*) where
  /-- Alice's non-abort indicator (`true` = do not abort, `false` = abort). -/
  accept : X → Bool
  /-- Bob's output function on input `y`. -/
  output : Y → Z

namespace DetZeroCommProtocol

variable {X Y Z : Type*}

/-- Equivalence between `DetZeroCommProtocol X Y Z` and `(X → Bool) × (Y → Z)`. -/
def toProdEquiv (X Y Z : Type*) :
    DetZeroCommProtocol X Y Z ≃ (X → Bool) × (Y → Z) :=
  ⟨fun p => (p.accept, p.output), fun q => ⟨q.1, q.2⟩, fun _ => rfl, fun _ => rfl⟩

instance instFinite [Finite X] [Finite Y] [Finite Z] : Finite (DetZeroCommProtocol X Y Z) :=
  Finite.of_equiv _ (toProdEquiv X Y Z).symm

end DetZeroCommProtocol

/-- A public-coin one-way zero-communication protocol with abort. -/
abbrev PublicCoinZeroComm (X Y Z : Type*) : Type _ :=
  PMF (DetZeroCommProtocol X Y Z)

/-- Non-abort probability on Alice's input `x`. -/
noncomputable def nonAbortProb {X Y Z : Type*} (μ : PublicCoinZeroComm X Y Z) (x : X) : ℝ :=
  (μ.toOuterMeasure {p | p.accept x = true}).toReal

/-- Uniform positive non-abort efficiency `η` across all inputs `x : X`. -/
structure HasUniformEfficiency {X Y Z : Type*} (μ : PublicCoinZeroComm X Y Z) (η : ℝ) : Prop where
  /-- Strict positivity of the uniform non-abort probability. -/
  pos : 0 < η
  /-- Input-independence of the non-abort probability. -/
  eq : ∀ x : X, nonAbortProb μ x = η

/-- Conditional error probability given non-abort on `(x, y)` against target `z`. -/
noncomputable def condErrorProb {X Y Z : Type*} (μ : PublicCoinZeroComm X Y Z)
    (x : X) (y : Y) (z : Z) : ℝ :=
  (μ.toOuterMeasure {p | p.accept x = true ∧ p.output y ≠ z}).toReal / nonAbortProb μ x

/-- A public-coin zero-communication protocol solves `f` with conditional error at most `ε`. -/
def ZeroCommSolves {X Y Z : Type*} (μ : PublicCoinZeroComm X Y Z) (ε : ℝ)
    (f : X → Y → Option Z) : Prop :=
  ∀ x y z, f x y = some z → condErrorProb μ x y z ≤ ε

/-- Optimal uniform non-abort efficiency over zero-communication protocols solving `f` with
conditional error at most `ε`. -/
noncomputable def oneWayEfficiency {X Y Z : Type*} (ε : ℝ) (f : X → Y → Option Z) : ℝ :=
  sSup {η : ℝ | ∃ μ : PublicCoinZeroComm X Y Z, HasUniformEfficiency μ η ∧ ZeroCommSolves μ ε f}

theorem nonAbortProb_le_one {X Y Z : Type*} (μ : PublicCoinZeroComm X Y Z) (x : X) :
    nonAbortProb μ x ≤ 1 :=
  Cslib.Probability.PMF.toOuterMeasure_toReal_le_one μ _

/-! ### Primal and dual linear programs for the one-way partition bound -/

/-- Primal variable assignment `(w_A, w_{A, y, z})` for the one-way partition bound LP. -/
@[ext]
structure PrimalSolution (X Y Z : Type*) where
  /-- Weight assigned to each subset `A ⊆ X`. -/
  wSet : Finset X → ℝ
  /-- Weight assigned to each triple `(A, y, z)`. -/
  wOut : Finset X → Y → Z → ℝ

namespace PrimalSolution

variable {X Y Z : Type*}

/-- Primal objective `∑_{A ⊆ X} w_A`. -/
def obj [Fintype X] (s : PrimalSolution X Y Z) : ℝ :=
  ∑ A : Finset X, s.wSet A

/-- Primal feasibility constraints for the one-way `ε`-partition bound LP. -/
structure IsFeasible [Fintype X] [Fintype Z] (s : PrimalSolution X Y Z) (ε : ℝ)
    (f : X → Y → Option Z) : Prop where
  /-- Every `x ∈ X` has total covering weight `1`. -/
  cover : ∀ x : X, (let := Classical.decEq X; ∑ A : Finset X with x ∈ A, s.wSet A) = 1
  /-- For every `A ⊆ X` and `y ∈ Y`, the output weights sum to `w_A`. -/
  marginal : ∀ (A : Finset X) (y : Y), ∑ z : Z, s.wOut A y z = s.wSet A
  /-- For every defined `(x, y)` with `f x y = some z`, the correct weight is at least `1 - ε`. -/
  correct : ∀ (x : X) (y : Y) (z : Z), f x y = some z →
    1 - ε ≤ (let := Classical.decEq X; ∑ A : Finset X with x ∈ A, s.wOut A y z)
  /-- Nonnegativity of subset weights. -/
  wSet_nonneg : ∀ A : Finset X, 0 ≤ s.wSet A
  /-- Nonnegativity of output weights. -/
  wOut_nonneg : ∀ (A : Finset X) (y : Y) (z : Z), 0 ≤ s.wOut A y z

/-- Every feasible primal solution has objective at least `1` when `X` is nonempty. -/
theorem one_le_obj [Fintype X] [Fintype Z] [Nonempty X] {s : PrimalSolution X Y Z} {ε : ℝ}
    {f : X → Y → Option Z} (hs : s.IsFeasible ε f) : 1 ≤ s.obj := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have h1 : ∑ A : Finset X with x₀ ∈ A, s.wSet A = 1 := by convert hs.cover x₀
  calc (1 : ℝ) = ∑ A : Finset X with x₀ ∈ A, s.wSet A := h1.symm
    _ ≤ ∑ A : Finset X, s.wSet A := Finset.sum_le_univ_sum_of_nonneg hs.wSet_nonneg
    _ = s.obj := rfl

/-- Singleton primal solution assigning weight `1` to each `{x}` and `0` elsewhere. -/
noncomputable def singleton [Nonempty Z] (f : X → Y → Option Z) : PrimalSolution X Y Z :=
  let := Classical.decEq X
  let := Classical.decEq Z
  let z₀ : Z := Classical.arbitrary Z
  { wSet := fun A => if A.card = 1 then 1 else 0
    wOut := fun A y z =>
      if h : A.card = 1 then
        if (f (Finset.card_eq_one.mp h).choose y).getD z₀ = z then 1 else 0
      else 0 }

theorem singleton_isFeasible [Fintype X] [Fintype Z] [Nonempty Z]
    {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Option Z) :
    (singleton f).IsFeasible ε f := by
  classical
  have hne_card {x : X} {A : Finset X} (hx : x ∈ A) (hne : A ≠ {x}) : A.card ≠ 1 := fun hc => by
    obtain ⟨x', rfl⟩ := Finset.card_eq_one.mp hc
    rw [Finset.mem_singleton] at hx; subst hx; exact hne rfl
  refine ⟨?_, fun A y => by simp only [singleton]; split_ifs <;> simp, ?_,
    fun A => by simp only [singleton]; split_ifs <;> norm_num,
    fun A y z => by simp only [singleton]; split_ifs <;> norm_num⟩
  · intro x
    rw [Finset.sum_eq_single ({x} : Finset X)
      (fun A hA hAne => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
        simp [singleton, hne_card hA hAne]) (by simp)]
    simp [singleton]
  · intro x y z hxyz
    rw [Finset.sum_eq_single ({x} : Finset X)
      (fun A hA hAne => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
        simp [singleton, hne_card hA hAne]) (by simp)]
    have hcard : ({x} : Finset X).card = 1 := Finset.card_singleton x
    have hchoose : (Finset.card_eq_one.mp hcard).choose = x :=
      Finset.singleton_injective (Finset.card_eq_one.mp hcard).choose_spec.symm
    have hval : (singleton f).wOut {x} y z = 1 := by
      simp only [singleton, hcard, ↓reduceDIte, hchoose, hxyz, Option.getD_some, ↓reduceIte]
    linarith

end PrimalSolution

/-- One-way `ε`-partition bound: infimum of primal LP objectives over feasible primal solutions. -/
noncomputable def oneWayPartitionBound {X Y Z : Type*} [Fintype X] [Fintype Z]
    (ε : ℝ) (f : X → Y → Option Z) : ℝ :=
  sInf (PrimalSolution.obj '' {s : PrimalSolution X Y Z | s.IsFeasible ε f})

/-- Dual variable assignment `(μ_{x, y}, λ_{A, y}, λ_x)` for the one-way partition bound LP. -/
@[ext]
structure DualSolution (X Y Z : Type*) where
  /-- Dual variable `μ_{x, y} ≥ 0`. -/
  mu : X → Y → ℝ
  /-- Dual variable `λ_{A, y} ≥ 0`. -/
  lamSet : Finset X → Y → ℝ
  /-- Dual variable `λ_x ∈ ℝ`. -/
  lamX : X → ℝ

namespace DualSolution

variable {X Y Z : Type*}

/-- Dual objective `∑_{(x, y) ∈ dom f} (1 - ε) μ_{x, y} - ∑_{x ∈ X} λ_x`. -/
def obj [Fintype X] [Fintype Y] (d : DualSolution X Y Z) (ε : ℝ) (f : X → Y → Option Z) : ℝ :=
  (∑ p : X × Y with (f p.1 p.2).isSome, (1 - ε) * d.mu p.1 p.2) - ∑ x : X, d.lamX x

/-- Dual feasibility constraints for the one-way partition bound LP. -/
structure IsFeasible [Fintype Y] (d : DualSolution X Y Z) (f : X → Y → Option Z) : Prop where
  /-- Fiber constraint `∑_{x ∈ A : f x y = some z} μ_{x, y} ≤ λ_{A, y}`. -/
  fiber_le : ∀ (A : Finset X) (y : Y) (z : Z),
    (let := Classical.decEq Z; ∑ x ∈ A with f x y = some z, d.mu x y) ≤ d.lamSet A y
  /-- Subset constraint `∑_{y ∈ Y} λ_{A, y} ≤ 1 + ∑_{x ∈ A} λ_x`. -/
  sum_lamSet_le : ∀ A : Finset X, (∑ y : Y, d.lamSet A y) ≤ 1 + ∑ x ∈ A, d.lamX x
  /-- Nonnegativity of `μ_{x, y}`. -/
  mu_nonneg : ∀ (x : X) (y : Y), 0 ≤ d.mu x y
  /-- Nonnegativity of `λ_{A, y}`. -/
  lamSet_nonneg : ∀ (A : Finset X) (y : Y), 0 ≤ d.lamSet A y

/-- The all-zero dual solution, which is always dual-feasible. -/
def zero : DualSolution X Y Z where
  mu _ _ := 0
  lamSet _ _ := 0
  lamX _ := 0

theorem zero_isFeasible [Fintype Y] (f : X → Y → Option Z) :
    (zero (X := X) (Y := Y) (Z := Z)).IsFeasible f := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [zero]

end DualSolution

/-- Dual optimum for the one-way `ε`-partition bound linear program. -/
noncomputable def oneWayPartitionDual {X Y Z : Type*} [Fintype X] [Fintype Y]
    (ε : ℝ) (f : X → Y → Option Z) : ℝ :=
  sSup ((fun d : DualSolution X Y Z => d.obj ε f) '' {d | d.IsFeasible f})

/-! ### Weak and strong linear programming duality -/

section Duality

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

private abbrev LPIdxRow (X Y Z : Type*) := (Finset X × Y × Z) ⊕ Finset X ⊕ (X × Y)
private abbrev LPIdxCol (X Y : Type*) := (X × Y) ⊕ (Finset X × Y) ⊕ X

private noncomputable def lpMatrix (f : X → Y → Option Z) :
    Matrix (LPIdxRow X Y Z) (LPIdxCol X Y) ℝ :=
  let := Classical.decEq X; let := Classical.decEq Y; let := Classical.decEq Z
  fun i j =>
    match i, j with
    | .inl (A, y, z), .inl (x, y') => if y' = y ∧ x ∈ A ∧ f x y = some z then 1 else 0
    | .inl (A, y, _), .inr (.inl (A', y')) => if A' = A ∧ y' = y then -1 else 0
    | .inl _, .inr (.inr _) => 0
    | .inr (.inl _), .inl _ => 0
    | .inr (.inl A), .inr (.inl (A', _)) => if A' = A then 1 else 0
    | .inr (.inl A), .inr (.inr x) => if x ∈ A then -1 else 0
    | .inr (.inr (x, y)), .inl (x', y') => if x' = x ∧ y' = y then -1 else 0
    | .inr (.inr _), .inr _ => 0

private def lpRhs : LPIdxRow X Y Z → ℝ
  | .inl _ => 0 | .inr (.inl _) => 1 | .inr (.inr _) => 0

private def lpObj (ε : ℝ) (f : X → Y → Option Z) : LPIdxCol X Y → ℝ
  | .inl (x, y) => if (f x y).isSome then 1 - ε else 0
  | .inr (.inl _) => 0 | .inr (.inr _) => -1

private def encodeDual (d : DualSolution X Y Z) : LPIdxCol X Y → ℝ
  | .inl (x, y) => d.mu x y | .inr (.inl (A, y)) => d.lamSet A y | .inr (.inr x) => d.lamX x

private def decodeDual (v : LPIdxCol X Y → ℝ) : DualSolution X Y Z where
  mu x y := v (.inl (x, y))
  lamSet A y := v (.inr (.inl (A, y)))
  lamX x := v (.inr (.inr x))

private noncomputable def encodePrimal (ε : ℝ) (f : X → Y → Option Z)
    (s : PrimalSolution X Y Z) : LPIdxRow X Y Z → ℝ :=
  let := Classical.decEq X
  fun
  | .inl (A, y, z) => s.wOut A y z
  | .inr (.inl A) => s.wSet A
  | .inr (.inr (x, y)) =>
      match f x y with
      | some z => (∑ A : Finset X with x ∈ A, s.wOut A y z) - (1 - ε)
      | none => 0

private def decodePrimal (u : LPIdxRow X Y Z → ℝ) : PrimalSolution X Y Z where
  wSet A := u (.inr (.inl A))
  wOut A y z := u (.inl (A, y, z))

omit [Fintype Z] in
private theorem lpObj_dotProduct_encodeDual (ε : ℝ) (f : X → Y → Option Z)
    (d : DualSolution X Y Z) :
    lpObj ε f ⬝ᵥ encodeDual d = d.obj ε f := by
  classical
  rw [DualSolution.obj]
  simp only [dotProduct, Fintype.sum_sum_type, lpObj, encodeDual, zero_mul, Finset.sum_const_zero,
    zero_add, neg_mul, one_mul, Finset.sum_neg_distrib]
  rw [sub_eq_add_neg]; congr 1; rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp

omit [Fintype Z] in
private theorem lpMatrix_mulVec_encodeDual_eval (f : X → Y → Option Z) (d : DualSolution X Y Z) :
    (∀ A y z, (lpMatrix f *ᵥ encodeDual d) (.inl (A, y, z)) =
      (let := Classical.decEq Z; ∑ x ∈ A with f x y = some z, d.mu x y) - d.lamSet A y) ∧
    (∀ A, (lpMatrix f *ᵥ encodeDual d) (.inr (.inl A)) =
      (∑ y : Y, d.lamSet A y) - ∑ x ∈ A, d.lamX x) ∧
    (∀ x y, (lpMatrix f *ᵥ encodeDual d) (.inr (.inr (x, y))) = -d.mu x y) := by
  classical
  refine ⟨fun A y z => ?_, fun A => ?_, fun x y => ?_⟩
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, lpMatrix, encodeDual, zero_mul,
      Finset.sum_const_zero, add_zero]
    rw [sub_eq_add_neg]; congr 1
    · rw [Fintype.sum_prod_type]
      have hsub :
          (∑ x : X, ∑ y' : Y,
            (if y' = y ∧ x ∈ A ∧ f x y = some z then (1 : ℝ) else 0) * d.mu x y') =
          ∑ x : X, if x ∈ A ∧ f x y = some z then d.mu x y else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single y (fun y' _ hy' => by simp [hy'])
          (fun hy => absurd (Finset.mem_univ y) hy)]
        by_cases h : x ∈ A ∧ f x y = some z <;> simp [h]
      rw [hsub, Finset.sum_filter, ← Finset.sum_subset (Finset.subset_univ A)]
      · exact Finset.sum_congr rfl fun x hx => by simp [hx]
      · intro x _ hx; simp [hx]
    · rw [Finset.sum_eq_single (A, y) (fun p _ hp => by
        have : ¬(p.1 = A ∧ p.2 = y) := fun h => hp (Prod.ext h.1 h.2); simp [this]) (by simp)]
      simp
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, lpMatrix, encodeDual, zero_mul,
      Finset.sum_const_zero, zero_add]
    rw [sub_eq_add_neg]; congr 1
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single A (fun A' _ hA' => by simp [hA']) (by simp)]
      simp
    · rw [← Finset.sum_neg_distrib, ← Finset.sum_subset (Finset.subset_univ A)]
      · exact Finset.sum_congr rfl fun x hx => by simp [hx]
      · intro x _ hx; simp [hx]
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, lpMatrix, encodeDual, zero_mul,
      Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single (x, y) (fun p _ hp => by
      have : ¬(p.1 = x ∧ p.2 = y) := fun h => hp (Prod.ext h.1 h.2); simp [this]) (by simp)]
    simp

omit [Fintype Z] in
private theorem lpMatrix_mulVec_encodeDual_le {f : X → Y → Option Z} {d : DualSolution X Y Z}
    (hd : d.IsFeasible f) : lpMatrix f *ᵥ encodeDual d ≤ lpRhs := by
  obtain ⟨hrow1, hrow2, hrow3⟩ := lpMatrix_mulVec_encodeDual_eval f d
  rintro (⟨A, y, z⟩ | A | ⟨x, y⟩)
  · rw [hrow1, lpRhs]; linarith [hd.fiber_le A y z]
  · rw [hrow2, lpRhs]; linarith [hd.sum_lamSet_le A]
  · rw [hrow3, lpRhs]; linarith [hd.mu_nonneg x y]

omit [Fintype Z] in
private theorem lpMatrix_mulVec_encodeDual_le_iff [Nonempty Z] (f : X → Y → Option Z)
    (d : DualSolution X Y Z) :
    lpMatrix f *ᵥ encodeDual d ≤ lpRhs ↔ d.IsFeasible f := by
  refine ⟨fun h => ?_, lpMatrix_mulVec_encodeDual_le⟩
  obtain ⟨hrow1, hrow2, hrow3⟩ := lpMatrix_mulVec_encodeDual_eval f d
  have h1 (A : Finset X) (y : Y) (z : Z) :
      (let := Classical.decEq Z; ∑ x ∈ A with f x y = some z, d.mu x y) ≤ d.lamSet A y := by
    have hi := h (.inl (A, y, z)); rw [hrow1, lpRhs] at hi; linarith
  have h2 (A : Finset X) : (∑ y : Y, d.lamSet A y) ≤ 1 + ∑ x ∈ A, d.lamX x := by
    have hi := h (.inr (.inl A)); rw [hrow2, lpRhs] at hi; linarith
  have h3 (x : X) (y : Y) : 0 ≤ d.mu x y := by
    have hi := h (.inr (.inr (x, y))); rw [hrow3, lpRhs] at hi; linarith
  have h4 (A : Finset X) (y : Y) : 0 ≤ d.lamSet A y := by
    obtain ⟨z₀⟩ := ‹Nonempty Z›
    exact (Finset.sum_nonneg fun x _ => h3 x y).trans (h1 A y z₀)
  exact ⟨h1, h2, h3, h4⟩

private theorem dotProduct_lpRhs (u : LPIdxRow X Y Z → ℝ) :
    u ⬝ᵥ lpRhs = (decodePrimal u).obj := by
  rw [PrimalSolution.obj]
  simp only [dotProduct, Fintype.sum_sum_type, lpRhs, mul_zero, Finset.sum_const_zero, zero_add,
    add_zero, mul_one, decodePrimal]

private theorem vecMul_lpMatrix_iff [DecidableEq X] [DecidableEq Z]
    (ε : ℝ) (f : X → Y → Option Z) (u : LPIdxRow X Y Z → ℝ) :
    u ᵥ* lpMatrix f = lpObj ε f ↔
      (∀ x y, (∑ A : Finset X with x ∈ A,
          ∑ z : Z with f x y = some z, u (.inl (A, y, z))) - u (.inr (.inr (x, y))) =
          if (f x y).isSome then 1 - ε else 0) ∧
      (∀ A y, ∑ z : Z, u (.inl (A, y, z)) = u (.inr (.inl A))) ∧
      (∀ x : X, ∑ A : Finset X with x ∈ A, u (.inr (.inl A)) = 1) := by
  classical
  have hcol1 (x : X) (y : Y) :
      (u ᵥ* lpMatrix f) (.inl (x, y)) =
        (∑ A : Finset X with x ∈ A,
          ∑ z : Z with f x y = some z, u (.inl (A, y, z))) - u (.inr (.inr (x, y))) := by
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, lpMatrix, mul_zero,
      Finset.sum_const_zero, zero_add]
    rw [sub_eq_add_neg]; congr 1
    · rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.sum_eq_single y (fun y' _ hy' => Finset.sum_eq_zero fun z _ => by simp [hy'.symm])
        (by simp)]
      by_cases hxA : x ∈ A
      · simp only [hxA, true_and, ↓reduceIte, Finset.sum_filter]
        exact Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
      · simp [hxA]
    · rw [Finset.sum_eq_single (x, y) (fun p _ hp => by
        have : ¬(x = p.1 ∧ y = p.2) := fun h => hp (Prod.ext h.1.symm h.2.symm); simp [this])
        (by simp)]
      simp
  have hcol2 (A : Finset X) (y : Y) :
      (u ᵥ* lpMatrix f) (.inr (.inl (A, y))) =
        -(∑ z : Z, u (.inl (A, y, z))) + u (.inr (.inl A)) := by
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, lpMatrix, mul_zero,
      Finset.sum_const_zero, add_zero]
    congr 1
    · rw [Fintype.sum_prod_type,
        Finset.sum_eq_single A (fun A' _ hA' => Finset.sum_eq_zero fun p _ => by simp [hA'.symm])
          (by simp),
        Fintype.sum_prod_type,
        Finset.sum_eq_single y (fun y' _ hy' => Finset.sum_eq_zero fun z _ => by simp [hy'.symm])
          (by simp)]
      simp [Finset.sum_neg_distrib]
    · rw [Finset.sum_eq_single A (fun A' _ hA' => by simp [hA'.symm]) (by simp)]
      simp
  have hcol3 (x : X) :
      (u ᵥ* lpMatrix f) (.inr (.inr x)) = -(∑ A : Finset X with x ∈ A, u (.inr (.inl A))) := by
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, lpMatrix, mul_zero,
      Finset.sum_const_zero, zero_add, add_zero]
    rw [← Finset.sum_neg_distrib, Finset.sum_filter]
    exact Finset.sum_congr rfl fun A _ => by split_ifs <;> simp
  constructor
  · intro h
    refine ⟨fun x y => ?_, fun A y => ?_, fun x => ?_⟩
    · have h1 := congr_fun h (.inl (x, y)); rw [hcol1, lpObj] at h1; exact h1
    · have h2 := congr_fun h (.inr (.inl (A, y))); rw [hcol2, lpObj] at h2; linarith
    · have h3 := congr_fun h (.inr (.inr x)); rw [hcol3, lpObj] at h3; linarith
  · rintro ⟨h1, h2, h3⟩; funext j
    rcases j with ⟨x, y⟩ | ⟨A, y⟩ | x
    · rw [hcol1, lpObj]; exact h1 x y
    · rw [hcol2, lpObj]; linarith [h2 A y]
    · rw [hcol3, lpObj]; linarith [h3 x]

omit [Fintype X] [Fintype Y] in
private theorem sum_filter_eq_some [DecidableEq Z] {o : Option Z} {z : Z} (ho : o = some z)
    (g : Z → ℝ) : (∑ z' : Z with o = some z', g z') = g z := by
  refine Finset.sum_eq_single z (fun z' hz' hne => ?_) (by simp [ho])
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ho, Option.some.injEq] at hz'
  exact absurd hz'.symm hne

private theorem decodePrimal_isFeasible {ε : ℝ} {f : X → Y → Option Z}
    {u : LPIdxRow X Y Z → ℝ} (hu0 : 0 ≤ u) (hu : u ᵥ* lpMatrix f = lpObj ε f) :
    (decodePrimal u).IsFeasible ε f := by
  classical
  obtain ⟨h1, h2, h3⟩ := (vecMul_lpMatrix_iff ε f u).mp hu
  refine ⟨fun x => by dsimp only [decodePrimal]; convert h3 x, h2, ?_,
    fun A => hu0 (.inr (.inl A)), fun A y z => hu0 (.inl (A, y, z))⟩
  intro x y z hxyz
  have hxy := h1 x y
  simp_rw [sum_filter_eq_some hxyz] at hxy
  simp only [hxyz, Option.isSome_some, ↓reduceIte] at hxy
  have hslack : 0 ≤ u (.inr (.inr (x, y))) := hu0 (.inr (.inr (x, y)))
  have hle : 1 - ε ≤ ∑ A : Finset X with x ∈ A, u (.inl (A, y, z)) := by linarith
  dsimp only [decodePrimal]; convert hle

private theorem encodePrimal_valid {ε : ℝ} {f : X → Y → Option Z}
    {s : PrimalSolution X Y Z} (hs : s.IsFeasible ε f) :
    0 ≤ encodePrimal ε f s ∧ encodePrimal ε f s ᵥ* lpMatrix f = lpObj ε f ∧
      encodePrimal ε f s ⬝ᵥ lpRhs = s.obj := by
  classical
  obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := hs
  refine ⟨?_, ?_, by rw [dotProduct_lpRhs]; rfl⟩
  · intro i; rcases i with ⟨A, y, z⟩ | A | ⟨x, y⟩
    · exact hs5 A y z
    · exact hs4 A
    · change 0 ≤ encodePrimal ε f s (.inr (.inr (x, y))); dsimp only [encodePrimal]
      cases hxy : f x y with
      | none => exact le_rfl
      | some z =>
        have hle : 1 - ε ≤ ∑ A : Finset X with x ∈ A, s.wOut A y z := by convert hs3 x y z hxy
        dsimp only; linarith
  · rw [vecMul_lpMatrix_iff]
    refine ⟨fun x y => ?_, hs2, fun x => by dsimp only [encodePrimal]; convert hs1 x⟩
    dsimp only [encodePrimal]
    cases hxy : f x y with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, sub_zero]
      exact Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun z hz => by simp at hz
    | some z =>
      simp only [Option.isSome_some, ↓reduceIte]
      simp_rw [sum_filter_eq_some (o := some z) rfl]
      have heq : (∑ A : Finset X with x ∈ A, s.wOut A y z) =
          (let := Classical.decEq X; ∑ A : Finset X with x ∈ A, s.wOut A y z) := by convert rfl
      rw [← heq]; ring

/-- Weak LP duality: any feasible dual objective is at most any feasible primal objective. -/
theorem dual_obj_le_primal_obj {ε : ℝ} {f : X → Y → Option Z}
    {s : PrimalSolution X Y Z} {d : DualSolution X Y Z}
    (hs : s.IsFeasible ε f) (hd : d.IsFeasible f) :
    d.obj ε f ≤ s.obj := by
  obtain ⟨hu0, huM, huobj⟩ := encodePrimal_valid hs
  have hv := lpMatrix_mulVec_encodeDual_le hd
  calc d.obj ε f = lpObj ε f ⬝ᵥ encodeDual d := (lpObj_dotProduct_encodeDual ε f d).symm
    _ = (encodePrimal ε f s ᵥ* lpMatrix f) ⬝ᵥ encodeDual d := by rw [huM]
    _ = encodePrimal ε f s ⬝ᵥ (lpMatrix f *ᵥ encodeDual d) := (Matrix.dotProduct_mulVec ..).symm
    _ ≤ encodePrimal ε f s ⬝ᵥ lpRhs :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv i) (hu0 i)
    _ = s.obj := huobj

/-- Strong duality and attainment for the one-way partition bound LP. -/
theorem exists_optimal_primal_dual [Nonempty Z] {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Option Z) :
    ∃ v : ℝ,
      IsLeast (PrimalSolution.obj '' {s : PrimalSolution X Y Z | s.IsFeasible ε f}) v ∧
      IsGreatest ((fun d : DualSolution X Y Z => d.obj ε f) '' {d | d.IsFeasible f}) v := by
  have hP : ∃ x, lpMatrix f *ᵥ x ≤ lpRhs :=
    ⟨encodeDual DualSolution.zero,
      (lpMatrix_mulVec_encodeDual_le_iff f DualSolution.zero).mpr (DualSolution.zero_isFeasible f)⟩
  obtain ⟨hu0, huM, _⟩ := encodePrimal_valid (PrimalSolution.singleton_isFeasible hε f)
  have hD : ∃ y, 0 ≤ y ∧ y ᵥ* lpMatrix f = lpObj ε f :=
    ⟨encodePrimal ε f (PrimalSolution.singleton f), hu0, huM⟩
  obtain ⟨v, hmax, hmin⟩ :=
    Matrix.exists_isGreatest_isLeast_dotProduct (lpMatrix f) lpRhs (lpObj ε f) hP hD
  refine ⟨v, ?_, ?_⟩
  · constructor
    · obtain ⟨u, ⟨hu0', huM'⟩, huv⟩ := hmin.1
      dsimp only at huv
      exact ⟨decodePrimal u, decodePrimal_isFeasible hu0' huM', by rw [← dotProduct_lpRhs, huv]⟩
    · rintro _ ⟨s, hs, rfl⟩
      obtain ⟨hu0', huM', huobj⟩ := encodePrimal_valid hs
      exact huobj ▸ hmin.2 ⟨encodePrimal ε f s, ⟨hu0', huM'⟩, rfl⟩
  · constructor
    · obtain ⟨x, hx, hxv⟩ := hmax.1
      dsimp only at hxv
      have hxe : encodeDual (decodeDual (Z := Z) x) = x := by
        funext j; rcases j with ⟨_, _⟩ | ⟨_, _⟩ | _ <;> rfl
      refine ⟨decodeDual (Z := Z) x, (lpMatrix_mulVec_encodeDual_le_iff f _).mp (hxe.symm ▸ hx), ?_⟩
      dsimp only; rw [← lpObj_dotProduct_encodeDual, hxe, hxv]
    · rintro _ ⟨d, hd, rfl⟩
      dsimp only; rw [← lpObj_dotProduct_encodeDual]
      exact hmax.2 ⟨encodeDual d, (lpMatrix_mulVec_encodeDual_le_iff f d).mpr hd, rfl⟩

/-- Strong LP duality: primal and dual one-way partition bound optima coincide. -/
theorem oneWayPartitionBound_eq_dual [Nonempty Z] {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Option Z) :
    oneWayPartitionBound ε f = oneWayPartitionDual ε f := by
  obtain ⟨v, hleast, hgreatest⟩ := exists_optimal_primal_dual hε f
  rw [oneWayPartitionBound, hleast.csInf_eq, oneWayPartitionDual, hgreatest.csSup_eq]

end Duality

section Attainment

/-- The dual LP optimum is attained by a feasible dual solution. -/
theorem oneWayPartitionDual_isGreatest {X Y Z : Type*} [Fintype X] [Fintype Y] [Finite Z]
    [Nonempty Z] {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Option Z) :
    IsGreatest ((fun d : DualSolution X Y Z => d.obj ε f) '' {d | d.IsFeasible f})
      (oneWayPartitionDual ε f) := by
  let := Fintype.ofFinite Z
  obtain ⟨v, _, hgreatest⟩ := exists_optimal_primal_dual hε f
  rwa [oneWayPartitionDual, hgreatest.csSup_eq]

/-- The primal LP optimum is attained by a feasible primal solution. -/
theorem oneWayPartitionBound_isLeast {X Y Z : Type*} [Fintype X] [Finite Y] [Fintype Z]
    [Nonempty Z] {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Option Z) :
    IsLeast (PrimalSolution.obj '' {s : PrimalSolution X Y Z | s.IsFeasible ε f})
      (oneWayPartitionBound ε f) := by
  let := Fintype.ofFinite Y
  obtain ⟨v, hleast, _⟩ := exists_optimal_primal_dual hε f
  rwa [oneWayPartitionBound, hleast.csInf_eq]

/-- For nonempty `X` and `Z` and `ε ≥ 0`, `1 ≤ oneWayPartitionBound ε f`. -/
theorem one_le_oneWayPartitionBound {X Y Z : Type*} [Fintype X] [Finite Y] [Fintype Z]
    [Nonempty X] [Nonempty Z] {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Option Z) :
    1 ≤ oneWayPartitionBound ε f := by
  obtain ⟨s, hs, hsobj⟩ := (oneWayPartitionBound_isLeast hε f).1
  rw [← hsobj]; exact PrimalSolution.one_le_obj hs

/-- For nonempty `X` and `Z` and `ε ≥ 0`, `0 < oneWayPartitionBound ε f`. -/
theorem oneWayPartitionBound_pos {X Y Z : Type*} [Fintype X] [Finite Y] [Fintype Z]
    [Nonempty X] [Nonempty Z] {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Option Z) :
    0 < oneWayPartitionBound ε f :=
  lt_of_lt_of_le zero_lt_one (one_le_oneWayPartitionBound hε f)

/-- Every feasible primal solution upper-bounds `oneWayPartitionBound ε f`. -/
theorem oneWayPartitionBound_le_obj {X Y Z : Type*} [Fintype X] [Finite Y] [Fintype Z]
    [Nonempty Z] {ε : ℝ} (hε : 0 ≤ ε) {f : X → Y → Option Z} {s : PrimalSolution X Y Z}
    (hs : s.IsFeasible ε f) :
    oneWayPartitionBound ε f ≤ s.obj :=
  (oneWayPartitionBound_isLeast hε f).2 ⟨s, hs, rfl⟩

end Attainment

/-! ### Equivalence between partition bound and zero-communication efficiency -/

section Efficiency

private theorem nonAbortProb_eq_succ_add_err {X Y Z : Type*} [Finite X] [Finite Y] [Finite Z]
    (μ : PublicCoinZeroComm X Y Z) (x : X) (y : Y) (z : Z) :
    nonAbortProb μ x =
      (μ.toOuterMeasure {p | p.accept x = true ∧ p.output y = z}).toReal +
      (μ.toOuterMeasure {p | p.accept x = true ∧ p.output y ≠ z}).toReal := by
  classical
  let := Fintype.ofFinite (DetZeroCommProtocol X Y Z)
  rw [nonAbortProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases ha : p.accept x = true
  · by_cases hz : p.output y = z <;> simp [ha, hz]
  · simp [ha]

variable {X Y Z : Type*} [Fintype X] [Finite Y] [Fintype Z]

/-- Every feasible primal solution `s` yields a zero-communication protocol of efficiency
`1 / s.obj` and conditional error at most `ε`. -/
theorem exists_zeroComm_of_primal [Nonempty X] [Nonempty Z] {ε : ℝ} {f : X → Y → Option Z}
    {s : PrimalSolution X Y Z} (hs : s.IsFeasible ε f) :
    ∃ μ : PublicCoinZeroComm X Y Z,
      HasUniformEfficiency μ (1 / s.obj) ∧ ZeroCommSolves μ ε f := by
  classical
  let := Fintype.ofFinite Y
  have hobj_pos : 0 < s.obj := lt_of_lt_of_le zero_lt_one (PrimalSolution.one_le_obj hs)
  let aliceMass : Finset X → ENNReal := fun A => ENNReal.ofReal (s.wSet A / s.obj)
  have haliceSum : ∑ A : Finset X, aliceMass A = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun A _ => div_nonneg (hs.wSet_nonneg A) hobj_pos.le),
      ← Finset.sum_div, ← PrimalSolution.obj, div_self hobj_pos.ne', ENNReal.ofReal_one]
  let aliceDist : PMF (Finset X) := PMF.ofFintype aliceMass haliceSum
  let bobCoord : ∀ (A : Finset X), 0 < s.wSet A → Y → PMF Z := fun A hA y =>
    PMF.ofFintype (fun z => ENNReal.ofReal (s.wOut A y z / s.wSet A)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => div_nonneg (hs.wOut_nonneg A y z) hA.le),
        ← Finset.sum_div, hs.marginal A y, div_self hA.ne', ENNReal.ofReal_one])
  let bobDist : Finset X → PMF (Y → Z) := fun A =>
    if hA : 0 < s.wSet A then Cslib.Probability.PMF.pi (bobCoord A hA)
    else PMF.pure (fun _ => Classical.arbitrary Z)
  let protOf : Finset X → (Y → Z) → DetZeroCommProtocol X Y Z := fun A g =>
    ⟨fun x => decide (x ∈ A), g⟩
  let μ : PublicCoinZeroComm X Y Z := aliceDist.bind fun A => (bobDist A).map (protOf A)
  have halice_toReal (A : Finset X) : (aliceDist A).toReal = s.wSet A / s.obj :=
    ENNReal.toReal_ofReal (div_nonneg (hs.wSet_nonneg A) hobj_pos.le)
  have hnonAbort (x : X) : nonAbortProb μ x = 1 / s.obj := by
    rw [nonAbortProb, Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
    have hterm (A : Finset X) :
        (aliceDist A).toReal *
          (((bobDist A).map (protOf A)).toOuterMeasure {p | p.accept x = true}).toReal =
          if x ∈ A then s.wSet A / s.obj else 0 := by
      rw [halice_toReal, PMF.toOuterMeasure_map_apply]
      by_cases hxA : x ∈ A
      · have hpre : protOf A ⁻¹' {p | p.accept x = true} = Set.univ := by ext g; simp [protOf, hxA]
        rw [hpre, ((bobDist A).toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _)]
        simp [hxA]
      · have hpre : protOf A ⁻¹' {p | p.accept x = true} = ∅ := by ext g; simp [protOf, hxA]
        rw [hpre, MeasureTheory.measure_empty]; simp [hxA]
    simp_rw [hterm]; rw [← Finset.sum_filter, ← Finset.sum_div]
    have hx1 : (∑ A : Finset X with x ∈ A, s.wSet A) = 1 := by convert hs.cover x
    rw [hx1]
  refine ⟨μ, ⟨one_div_pos.mpr hobj_pos, hnonAbort⟩, fun x y z hxyz => ?_⟩
  have hsucc :
      (μ.toOuterMeasure {p | p.accept x = true ∧ p.output y = z}).toReal =
        (∑ A : Finset X with x ∈ A, s.wOut A y z) / s.obj := by
    rw [Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
    have hterm (A : Finset X) :
        (aliceDist A).toReal *
          (((bobDist A).map (protOf A)).toOuterMeasure
            {p | p.accept x = true ∧ p.output y = z}).toReal =
          if x ∈ A then s.wOut A y z / s.obj else 0 := by
      rw [halice_toReal, PMF.toOuterMeasure_map_apply]
      by_cases hxA : x ∈ A
      · simp only [hxA, ↓reduceIte]
        by_cases hA : 0 < s.wSet A
        · have hpre : protOf A ⁻¹' {p | p.accept x = true ∧ p.output y = z} =
              (fun g : Y → Z => g y) ⁻¹' {z} := by ext g; simp [protOf, hxA]
          rw [hpre, ← PMF.toOuterMeasure_map_apply]
          have hmap : (bobDist A).map (fun g => g y) = bobCoord A hA y := by
            simp only [bobDist, hA, ↓reduceDIte]
            exact Cslib.Probability.PMF.pi_map_eval (bobCoord A hA) y
          rw [hmap, PMF.toOuterMeasure_apply_singleton]
          have hcoord : (bobCoord A hA y z).toReal = s.wOut A y z / s.wSet A :=
            ENNReal.toReal_ofReal (div_nonneg (hs.wOut_nonneg A y z) hA.le)
          rw [hcoord]
          field_simp [hA.ne', hobj_pos.ne']
        · have hAw0 : s.wSet A = 0 := le_antisymm (not_lt.mp hA) (hs.wSet_nonneg A)
          have hsum0 : ∑ z' : Z, s.wOut A y z' = 0 := by rw [hs.marginal A y, hAw0]
          have hout0 : s.wOut A y z = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun z' _ => hs.wOut_nonneg A y z').mp
              hsum0 z (Finset.mem_univ z)
          simp [hAw0, hout0]
      · have hpre : protOf A ⁻¹' {p | p.accept x = true ∧ p.output y = z} = ∅ := by
          ext g; simp [protOf, hxA]
        rw [hpre, MeasureTheory.measure_empty]; simp [hxA]
    simp_rw [hterm]; rw [← Finset.sum_filter, ← Finset.sum_div]
  have hfeas : 1 - ε ≤ ∑ A : Finset X with x ∈ A, s.wOut A y z := by convert hs.correct x y z hxyz
  have hdecomp := nonAbortProb_eq_succ_add_err μ x y z
  rw [hnonAbort x, hsucc] at hdecomp
  have herr : (μ.toOuterMeasure {p | p.accept x = true ∧ p.output y ≠ z}).toReal ≤ ε / s.obj := by
    have hdiv := div_le_div_of_nonneg_right hfeas hobj_pos.le
    linarith [show (1 : ℝ) / s.obj - (1 - ε) / s.obj = ε / s.obj by ring]
  rw [condErrorProb, hnonAbort x]
  calc (μ.toOuterMeasure {p | p.accept x = true ∧ p.output y ≠ z}).toReal / (1 / s.obj)
      ≤ (ε / s.obj) / (1 / s.obj) := div_le_div_of_nonneg_right herr (one_div_pos.mpr hobj_pos).le
    _ = ε := by field_simp [hobj_pos.ne']

/-- Every zero-communication protocol with uniform efficiency `η` and conditional error `≤ ε`
induces a feasible primal solution of objective `1 / η`. -/
theorem exists_primal_of_zeroComm {ε η : ℝ} {f : X → Y → Option Z}
    {μ : PublicCoinZeroComm X Y Z}
    (hη : HasUniformEfficiency μ η) (hsol : ZeroCommSolves μ ε f) :
    ∃ s : PrimalSolution X Y Z, s.IsFeasible ε f ∧ s.obj = 1 / η := by
  classical
  let := Fintype.ofFinite (DetZeroCommProtocol X Y Z)
  have hηpos : 0 < η := hη.pos
  let acceptSet : DetZeroCommProtocol X Y Z → Finset X := fun p =>
    Finset.univ.filter fun x => p.accept x = true
  have hsum_acc (S : Finset (Finset X)) (P : DetZeroCommProtocol X Y Z → Prop) :
      (∑ A ∈ S, (μ.toOuterMeasure {p | acceptSet p = A ∧ P p}).toReal) =
        (μ.toOuterMeasure {p | acceptSet p ∈ S ∧ P p}).toReal := by
    simp_rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hS : acceptSet p ∈ S
    · rw [Finset.sum_eq_single (acceptSet p) (fun A _ hAne => by simp [Ne.symm hAne])
        (fun h => absurd hS h)]
      by_cases hP : P p <;> simp [hS, hP]
    · simp only [Set.mem_ofPred_eq, hS, false_and, ↓reduceIte]
      exact Finset.sum_eq_zero fun A hA => by
        have hne : acceptSet p ≠ A := fun heq => hS (heq ▸ hA); simp [hne]
  let s : PrimalSolution X Y Z :=
    { wSet := fun A => (1 / η) * (μ.toOuterMeasure {p | acceptSet p = A}).toReal
      wOut := fun A y z =>
        (1 / η) * (μ.toOuterMeasure {p | acceptSet p = A ∧ p.output y = z}).toReal }
  refine ⟨s, ⟨?_, ?_, ?_, fun _ => mul_nonneg (one_div_pos.mpr hηpos).le ENNReal.toReal_nonneg,
    fun _ _ _ => mul_nonneg (one_div_pos.mpr hηpos).le ENNReal.toReal_nonneg⟩, ?_⟩
  · intro x
    have hsum := hsum_acc (Finset.univ.filter fun A : Finset X => x ∈ A) (fun _ => True)
    have hset : {p | acceptSet p ∈ Finset.univ.filter (fun A : Finset X => x ∈ A)} =
        {p | p.accept x = true} := by ext p; simp [acceptSet]
    simp only [and_true] at hsum
    rw [hset, ← nonAbortProb] at hsum
    have hsum' : (∑ A : Finset X with x ∈ A, s.wSet A) = (1 / η) * nonAbortProb μ x := by
      simp only [s, ← Finset.mul_sum, hsum]
    convert hsum'.trans (by rw [hη.eq x, one_div_mul_cancel hηpos.ne'])
  · intro A y
    have hsum :
        (∑ z : Z, (μ.toOuterMeasure {p | acceptSet p = A ∧ p.output y = z}).toReal) =
          (μ.toOuterMeasure {p | acceptSet p = A}).toReal := by
      simp_rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single (p.output y) (fun z _ hzne => by simp [Ne.symm hzne])
        (fun hnot => absurd (Finset.mem_univ (p.output y)) hnot)]
      by_cases hA : acceptSet p = A <;> simp [hA]
    simp only [s, ← Finset.mul_sum, hsum]
  · intro x y z hxyz
    have hsum := hsum_acc (Finset.univ.filter fun A : Finset X => x ∈ A) (fun p => p.output y = z)
    have hset : {p | acceptSet p ∈ Finset.univ.filter (fun A : Finset X => x ∈ A) ∧
          p.output y = z} = {p | p.accept x = true ∧ p.output y = z} := by
      ext p; simp [acceptSet]
    rw [hset] at hsum
    have hcond : condErrorProb μ x y z ≤ ε := hsol x y z hxyz
    rw [condErrorProb, hη.eq x, div_le_iff₀ hηpos] at hcond
    have hdecomp := nonAbortProb_eq_succ_add_err μ x y z
    rw [hη.eq x] at hdecomp
    have hsucc_ge : (1 - ε) * η ≤
        (μ.toOuterMeasure {p | p.accept x = true ∧ p.output y = z}).toReal := by linarith
    have hgoal : 1 - ε ≤ ∑ A : Finset X with x ∈ A, s.wOut A y z := by
      simp only [s, ← Finset.mul_sum, hsum]
      calc 1 - ε = (1 / η) * ((1 - ε) * η) := by field_simp [hηpos.ne']
        _ ≤ (1 / η) * (μ.toOuterMeasure {p | p.accept x = true ∧ p.output y = z}).toReal :=
          mul_le_mul_of_nonneg_left hsucc_ge (one_div_pos.mpr hηpos).le
    convert hgoal
  · have htot := hsum_acc Finset.univ (fun _ => True)
    have huniv : {p : DetZeroCommProtocol X Y Z |
        acceptSet p ∈ (Finset.univ : Finset (Finset X))} = Set.univ := by ext p; simp
    simp only [and_true] at htot
    rw [huniv, (μ.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _),
      ENNReal.toReal_one] at htot
    rw [PrimalSolution.obj]; dsimp only [s]; rw [← Finset.mul_sum, htot, mul_one]

/-- Optimal zero-communication efficiency is attained and equals `1 / oneWayPartitionBound ε f`. -/
theorem oneWayEfficiency_isGreatest_inv_partitionBound [Nonempty X] [Nonempty Z]
    {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Option Z) :
    IsGreatest
      {η : ℝ | ∃ μ : PublicCoinZeroComm X Y Z, HasUniformEfficiency μ η ∧ ZeroCommSolves μ ε f}
      (1 / oneWayPartitionBound ε f) := by
  have hprt_pos : 0 < oneWayPartitionBound ε f := oneWayPartitionBound_pos hε f
  obtain ⟨s, hs, hsobj⟩ := (oneWayPartitionBound_isLeast hε f).1
  constructor
  · obtain ⟨μ, hμeff, hμsol⟩ := exists_zeroComm_of_primal hs
    exact ⟨μ, hsobj ▸ hμeff, hμsol⟩
  · rintro η ⟨μ, hμeff, hμsol⟩
    obtain ⟨s', hs', hs'obj⟩ := exists_primal_of_zeroComm hμeff hμsol
    have hle : oneWayPartitionBound ε f ≤ 1 / η := hs'obj ▸ oneWayPartitionBound_le_obj hε hs'
    rw [le_div_iff₀ hμeff.pos] at hle
    exact (le_div_iff₀ hprt_pos).mpr (by linarith)

/-- Exact identity `oneWayEfficiency ε f = 1 / oneWayPartitionBound ε f`. -/
theorem oneWayEfficiency_eq_inv_partitionBound [Nonempty X] [Nonempty Z]
    {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Option Z) :
    oneWayEfficiency ε f = 1 / oneWayPartitionBound ε f := by
  rw [oneWayEfficiency]
  exact (oneWayEfficiency_isGreatest_inv_partitionBound hε f).csSup_eq

/-- Exact reciprocal identity `oneWayPartitionBound ε f = 1 / oneWayEfficiency ε f`. -/
theorem oneWayPartitionBound_eq_inv_efficiency [Nonempty X] [Nonempty Z]
    {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Option Z) :
    oneWayPartitionBound ε f = 1 / oneWayEfficiency ε f := by
  rw [oneWayEfficiency_eq_inv_partitionBound hε f, one_div_one_div]

end Efficiency

section EfficiencyFinite

variable {X Y Z : Type*} [Finite X] [Finite Y] [Finite Z]

/-- Attainment of `oneWayEfficiency ε f`. -/
theorem oneWayEfficiency_isGreatest [Nonempty X] [Nonempty Z]
    {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Option Z) :
    IsGreatest
      {η : ℝ | ∃ μ : PublicCoinZeroComm X Y Z, HasUniformEfficiency μ η ∧ ZeroCommSolves μ ε f}
      (oneWayEfficiency ε f) := by
  let := Fintype.ofFinite X; let := Fintype.ofFinite Z
  rw [oneWayEfficiency_eq_inv_partitionBound hε f]
  exact oneWayEfficiency_isGreatest_inv_partitionBound hε f

/-- Strict positivity of `oneWayEfficiency ε f`. -/
theorem oneWayEfficiency_pos [Nonempty X] [Nonempty Z]
    {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Option Z) :
    0 < oneWayEfficiency ε f := by
  let := Fintype.ofFinite X; let := Fintype.ofFinite Z
  rw [oneWayEfficiency_eq_inv_partitionBound hε f]
  exact one_div_pos.mpr (oneWayPartitionBound_pos hε f)

/-- Upper bound `oneWayEfficiency ε f ≤ 1`. -/
theorem oneWayEfficiency_le_one [Nonempty X] [Nonempty Z]
    {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Option Z) :
    oneWayEfficiency ε f ≤ 1 := by
  let := Fintype.ofFinite X; let := Fintype.ofFinite Z
  rw [oneWayEfficiency_eq_inv_partitionBound hε f]
  exact div_le_one_of_le₀ (one_le_oneWayPartitionBound hε f) (oneWayPartitionBound_pos hε f).le

end EfficiencyFinite

/-! ### Mutual simulations between one-way and zero-communication protocols -/

section Analytic

private theorem one_sub_le_exp_neg_sub_sq_div_two {u : ℝ} (hu : 0 ≤ u) :
    1 - u ≤ Real.exp (-u - u ^ 2 / 2) := by
  let g : ℝ → ℝ := fun t => (1 - t) * Real.exp (t + t ^ 2 / 2)
  have hderiv (t : ℝ) : HasDerivAt g (-t ^ 2 * Real.exp (t + t ^ 2 / 2)) t := by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => x + x ^ 2 / 2) (1 + t) t :=
      (hasDerivAt_id t).add (by simpa [mul_div_cancel_left₀] using (hasDerivAt_pow 2 t).div_const 2)
    convert h1.mul h2.exp using 1; ring
  have hanti : AntitoneOn g (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt) fun t _ => by
        rw [(hderiv t).deriv]; nlinarith [sq_nonneg t, Real.exp_pos (t + t ^ 2 / 2)]
  have hmul : (1 - u) * Real.exp (u + u ^ 2 / 2) ≤ 1 := by
    simpa [g] using hanti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu hu
  calc 1 - u = (1 - u) * Real.exp (u + u ^ 2 / 2) * Real.exp (-(u + u ^ 2 / 2)) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp (-(u + u ^ 2 / 2)) := mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
    _ = Real.exp (-u - u ^ 2 / 2) := by rw [one_mul]; congr 1; ring

private theorem one_sub_div_succ_pow_le_two_rpow_neg {T : ℕ} (hT : 1 ≤ T) {L : ℝ}
    (hL1 : 1 < L) (hLT : L ≤ (T : ℝ) + 1) :
    (1 - L / ((T : ℝ) + 1)) ^ T ≤ Real.exp (-L * Real.log 2) := by
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hTpos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have hu_le_one : L / ((T : ℝ) + 1) ≤ 1 := (div_le_one hTpos).mpr hLT
  by_cases hT1 : T = 1
  · subst hT1; simp only [Nat.cast_one, pow_one]
    have hhalf : (1 / 2 : ℝ) * Real.exp (-(L - 1) * Real.log 2) = Real.exp (-L * Real.log 2) := by
      rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div], ← Real.exp_add]
      congr 1; ring
    calc 1 - L / (1 + 1) ≤ (1 / 2) * (1 - (L - 1) * Real.log 2) := by nlinarith
      _ ≤ (1 / 2) * Real.exp (-(L - 1) * Real.log 2) := by
          gcongr; linarith [Real.add_one_le_exp (-(L - 1) * Real.log 2)]
      _ = Real.exp (-L * Real.log 2) := hhalf
  · by_cases hT2 : T = 2
    · subst hT2; simp only [Nat.cast_ofNat]
      have h1 : 1 - L / (2 + 1) ≤ Real.exp (-(L / 3) - (L / 3) ^ 2 / 2) := by
        have h := one_sub_le_exp_neg_sub_sq_div_two (u := L / 3) (by positivity)
        norm_num at h ⊢; exact h
      calc (1 - L / (2 + 1)) ^ 2 ≤ (Real.exp (-(L / 3) - (L / 3) ^ 2 / 2)) ^ 2 :=
            pow_le_pow_left₀ (by linarith) h1 2
        _ = Real.exp (2 * (-(L / 3) - (L / 3) ^ 2 / 2)) := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (-L * Real.log 2) := Real.exp_le_exp.mpr (by nlinarith)
    · have hT3r : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 3 ≤ T)
      have hfrac : (3 : ℝ) / 4 ≤ (T : ℝ) / ((T : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hTpos]; linarith
      calc (1 - L / ((T : ℝ) + 1)) ^ T ≤ (Real.exp (-(L / ((T : ℝ) + 1)))) ^ T :=
            pow_le_pow_left₀ (sub_nonneg.mpr hu_le_one)
              (by linarith [Real.add_one_le_exp (-(L / ((T : ℝ) + 1)))]) T
        _ = Real.exp (-((T : ℝ) / ((T : ℝ) + 1)) * L) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-L * Real.log 2) := Real.exp_le_exp.mpr (by nlinarith)

/-- For any `p ∈ (0, 1]` and `δ ∈ (0, 1/2)`, choosing the integer trial count
`T = ⌊log₂(1 / δ) / p⌋₊` satisfies `1 ≤ T`, `(1 - p) ^ T ≤ δ`, and `(T : ℝ) ≤ log₂(1 / δ) / p`. -/
theorem floor_logb_div_trial_bound {p δ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let T := ⌊Real.logb 2 (1 / δ) / p⌋₊
    1 ≤ T ∧ (1 - p) ^ T ≤ δ ∧ (T : ℝ) ≤ Real.logb 2 (1 / δ) / p := by
  set L : ℝ := Real.logb 2 (1 / δ)
  have hL1 : 1 < L := by
    rw [show L = Real.logb 2 (1 / δ) from rfl,
      Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (one_div_pos.mpr hδ0)]
    simpa using (lt_div_iff₀ hδ0).mpr (by linarith : (2 : ℝ) * δ < 1)
  have hLp1 : 1 < L / p := (lt_div_iff₀ hp0).mpr (by linarith)
  set T : ℕ := ⌊L / p⌋₊
  have hT1 : 1 ≤ T := Nat.one_le_iff_ne_zero.mpr fun h0 => by
    have hlt0 : L / p < (T : ℝ) + 1 := Nat.lt_floor_add_one (L / p)
    rw [h0] at hlt0; norm_num at hlt0; linarith
  refine ⟨hT1, ?_, Nat.floor_le (by positivity)⟩
  by_cases hp_eq : p = 1
  · rw [hp_eq, sub_self, zero_pow (Nat.one_le_iff_ne_zero.mp hT1)]; exact hδ0.le
  · have hlt : L / p < (T : ℝ) + 1 := Nat.lt_floor_add_one (L / p)
    have hTpos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
    have hdiv_lt : L / ((T : ℝ) + 1) < p :=
      (div_lt_iff₀ hTpos).mpr (by linarith [(div_lt_iff₀ hp0).mp hlt])
    have hδ_eq : Real.exp (-L * Real.log 2) = δ := by
      rw [neg_mul, show L * Real.log 2 = Real.log (1 / δ) by
          rw [show L = Real.logb 2 (1 / δ) from rfl, Real.logb,
            div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'],
        Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ0), one_div, inv_inv]
    calc (1 - p) ^ T ≤ (1 - L / ((T : ℝ) + 1)) ^ T :=
          pow_le_pow_left₀ (sub_nonneg.mpr hp1) (by linarith) T
      _ ≤ Real.exp (-L * Real.log 2) :=
          one_sub_div_succ_pow_le_two_rpow_neg hT1 hL1
            ((div_le_one hTpos).mp (hdiv_lt.le.trans hp1))
      _ = δ := hδ_eq

end Analytic

section Simulation

variable {X Y Z : Type*} [Finite X] [Finite Y] [Finite Z]

/-- Guessing Alice's message uniformly converts an `M`-message one-way protocol with error `≤ ε`
into a zero-communication protocol of efficiency `1 / M` and conditional error `≤ ε`. -/
theorem exists_zeroComm_of_oneWay {M : ℕ} (hM : 0 < M) {ε : ℝ} {f : X → Y → Option Z}
    {μ : PublicCoinOneWay X Y Z M} (hμ : OneWaySolves μ ε f) :
    ∃ ν : PublicCoinZeroComm X Y Z,
      HasUniformEfficiency ν (1 / (M : ℝ)) ∧ ZeroCommSolves ν ε f := by
  classical
  let : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let := Fintype.ofFinite (DetOneWayProtocol X Y Z M)
  have hMreal : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let step : Fin M → DetOneWayProtocol X Y Z M → DetZeroCommProtocol X Y Z := fun m p =>
    ⟨fun x => decide (p.send x = m), fun y => p.output m y⟩
  let ν : PublicCoinZeroComm X Y Z := (PMF.uniformOfFintype (Fin M)).bind fun m => μ.map (step m)
  have hunif (m : Fin M) : ((PMF.uniformOfFintype (Fin M)) m).toReal = 1 / (M : ℝ) := by
    simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, one_div]
  have hmeas (S : Set (DetZeroCommProtocol X Y Z)) :
      (ν.toOuterMeasure S).toReal =
        (1 / (M : ℝ)) * ∑ p : DetOneWayProtocol X Y Z M,
          ∑ m : Fin M, if p ∈ step m ⁻¹' S then (μ p).toReal else 0 := by
    rw [Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
    simp_rw [hunif, PMF.toOuterMeasure_map_apply,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Finset.mul_sum]
    rw [Finset.sum_comm]
  have hnonAbort (x : X) : nonAbortProb ν x = 1 / (M : ℝ) := by
    rw [nonAbortProb, hmeas]
    have hinner (p : DetOneWayProtocol X Y Z M) :
        (∑ m : Fin M, if p ∈ step m ⁻¹' {q | q.accept x = true} then (μ p).toReal else 0) =
          (μ p).toReal := by
      rw [Finset.sum_eq_single (p.send x) (fun m _ hmne => by simp [step, hmne.symm]) (by simp)]
      simp [step]
    simp_rw [hinner]
    have h1 : (μ.toOuterMeasure Set.univ).toReal = 1 := by
      rw [(μ.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _), ENNReal.toReal_one]
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at h1
    rw [show (∑ p : DetOneWayProtocol X Y Z M, (μ p).toReal) = 1 by simpa using h1, mul_one]
  refine ⟨ν, ⟨one_div_pos.mpr hMreal, hnonAbort⟩, fun x y z hxyz => ?_⟩
  have hjerr :
      (ν.toOuterMeasure {q | q.accept x = true ∧ q.output y ≠ z}).toReal =
        (1 / (M : ℝ)) * oneWayErrorProb μ x y z := by
    rw [hmeas, oneWayErrorProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    congr 1; refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single (p.send x) (fun m _ hmne => by simp [step, hmne.symm]) (by simp)]
    by_cases herr : p.output (p.send x) y = z <;> simp [step, DetOneWayProtocol.run, herr]
  rw [condErrorProb, hnonAbort x, hjerr, mul_div_cancel_left₀ _ (one_div_pos.mpr hMreal).ne']
  exact hμ x y z hxyz

/-- Lower bound on logarithmic one-way communication complexity via zero-communication efficiency:
`log₂(1 / oneWayEfficiency ε f) ≤ oneWayCommComplexity ε f`. -/
theorem logb_inv_efficiency_le_oneWayCommComplexity [Nonempty X] [Nonempty Z]
    (f : X → Y → Option Z) {ε : ℝ} (hε : 0 ≤ ε) :
    Real.logb 2 (1 / oneWayEfficiency ε f) ≤ oneWayCommComplexity ε f := by
  obtain ⟨hMpos, μ, hμ⟩ := oneWayMinMessages_spec hε f
  obtain ⟨ν, hνeff, hνsol⟩ := exists_zeroComm_of_oneWay hMpos hμ
  have heff_ge : 1 / (oneWayMinMessages ε f : ℝ) ≤ oneWayEfficiency ε f :=
    (oneWayEfficiency_isGreatest hε f).2 ⟨ν, hνeff, hνsol⟩
  have heff_pos : 0 < oneWayEfficiency ε f := oneWayEfficiency_pos hε f
  have hinv_le : 1 / oneWayEfficiency ε f ≤ (oneWayMinMessages ε f : ℝ) := by
    rw [div_le_iff₀ heff_pos]
    have hmul := (div_le_iff₀ (Nat.cast_pos.mpr hMpos : (0 : ℝ) < _)).mp heff_ge
    linarith
  rw [oneWayCommComplexity]
  exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (one_div_pos.mpr heff_pos) hinv_le

/-- Lower bound on bit-length one-way communication complexity via zero-communication efficiency. -/
theorem logb_inv_efficiency_le_oneWayBitComplexity [Nonempty X] [Nonempty Z]
    (f : X → Y → Option Z) {ε : ℝ} (hε : 0 ≤ ε) :
    Real.logb 2 (1 / oneWayEfficiency ε f) ≤ (oneWayBitComplexity ε f : ℝ) := by
  have h1 := logb_inv_efficiency_le_oneWayCommComplexity f hε
  have hceil : (oneWayBitComplexity ε f : ℤ) = ⌈oneWayCommComplexity ε f⌉ :=
    oneWayBitComplexity_eq_ceil_comm hε f
  have h2 : oneWayCommComplexity ε f ≤ (oneWayBitComplexity ε f : ℝ) := by
    have : oneWayCommComplexity ε f ≤ ((⌈oneWayCommComplexity ε f⌉ : ℤ) : ℝ) := Int.le_ceil _
    rw [← hceil] at this; exact_mod_cast this
  exact h1.trans h2

private def firstGoodBadEvent (x : X) (y : Y) (z : Z) (k : ℕ) :
    Set (Fin k → DetZeroCommProtocol X Y Z) :=
  {v | (∃ j : Fin k, (v j).accept x = true ∧
          (∀ i : Fin k, i < j → (v i).accept x = false) ∧ (v j).output y ≠ z) ∨
        (∀ j : Fin k, (v j).accept x = false)}

omit [Finite X] [Finite Y] [Finite Z] in
private theorem mem_firstGoodBadEvent_cons {x : X} {y : Y} {z : Z} {k : ℕ}
    (p₀ : DetZeroCommProtocol X Y Z) (v : Fin k → DetZeroCommProtocol X Y Z) :
    Fin.cons p₀ v ∈ firstGoodBadEvent x y z (k + 1) ↔
      (p₀.accept x = true ∧ p₀.output y ≠ z) ∨
      (p₀.accept x = false ∧ v ∈ firstGoodBadEvent x y z k) := by
  by_cases hp : p₀.accept x = true
  · constructor
    · rintro (⟨j, _, hjmin, hjerr⟩ | hall)
      · refine Or.inl ⟨hp, ?_⟩
        cases j using Fin.cases with
        | zero => simpa using hjerr
        | succ j' => have h0 := hjmin 0 (Fin.succ_pos j'); simp [hp] at h0
      · have h0 := hall 0; simp [hp] at h0
    · rintro (⟨_, herr⟩ | ⟨hf, _⟩)
      · exact Or.inl ⟨0, by simpa using hp, fun i hi => absurd hi (Fin.not_lt_zero i),
          by simpa using herr⟩
      · simp [hp] at hf
  · have hpf : p₀.accept x = false := Bool.eq_false_iff.mpr hp
    constructor
    · rintro (⟨j, hjacc, hjmin, hjerr⟩ | hall)
      · refine Or.inr ⟨hpf, Or.inl ?_⟩
        cases j using Fin.cases with
        | zero => simp [hpf] at hjacc
        | succ j' =>
          exact ⟨j', by simpa using hjacc,
            fun i hi => by simpa using hjmin i.succ (Fin.succ_lt_succ_iff.mpr hi),
            by simpa using hjerr⟩
      · exact Or.inr ⟨hpf, Or.inr fun j => by simpa using hall j.succ⟩
    · rintro (⟨ht, _⟩ | ⟨_, (⟨j', hjacc, hjmin, hjerr⟩ | hall)⟩)
      · exact absurd ht hp
      · refine Or.inl ⟨j'.succ, by simpa using hjacc, fun i hi => ?_, by simpa using hjerr⟩
        cases i using Fin.cases with
        | zero => simpa using hpf
        | succ i' => simpa using hjmin i' (Fin.succ_lt_succ_iff.mp hi)
      · refine Or.inr fun j => ?_
        cases j using Fin.cases with
        | zero => simpa using hpf
        | succ j' => simpa using hall j'

private theorem iid_firstGoodBadEvent_le {μ : PublicCoinZeroComm X Y Z} {η ε : ℝ}
    {x : X} {y : Y} {z : Z} (hηpos : 0 < η) (hηx : nonAbortProb μ x = η)
    (herr : condErrorProb μ x y z ≤ ε) :
    ∀ k : ℕ,
      ((Cslib.Probability.PMF.iid μ k).toOuterMeasure
        (firstGoodBadEvent x y z k)).toReal ≤ (1 - (1 - η) ^ k) * ε + (1 - η) ^ k
  | 0 => by
    simp only [pow_zero, sub_self, zero_mul, zero_add]
    exact Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _
  | k + 1 => by
    classical
    let := Fintype.ofFinite (DetZeroCommProtocol X Y Z)
    have ih := iid_firstGoodBadEvent_le hηpos hηx herr k
    set q : ℝ := ((Cslib.Probability.PMF.iid μ k).toOuterMeasure
      (firstGoodBadEvent x y z k)).toReal
    change (((μ.bind fun p₀ => (Cslib.Probability.PMF.iid μ k).map (Fin.cons p₀)).toOuterMeasure
      (firstGoodBadEvent x y z (k + 1))).toReal) ≤ _
    rw [Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
    have hterm (p₀ : DetZeroCommProtocol X Y Z) :
        (((Cslib.Probability.PMF.iid μ k).map (Fin.cons p₀)).toOuterMeasure
          (firstGoodBadEvent x y z (k + 1))).toReal =
        if p₀.accept x = true then (if p₀.output y ≠ z then 1 else 0) else q := by
      rw [PMF.toOuterMeasure_map_apply]
      by_cases hp : p₀.accept x = true
      · rw [ite_eq_left hp]
        by_cases hne : p₀.output y ≠ z
        · rw [ite_eq_left hne,
            show Fin.cons p₀ ⁻¹' firstGoodBadEvent x y z (k + 1) = Set.univ by
              ext v; simp [mem_firstGoodBadEvent_cons, hp, hne],
            ((Cslib.Probability.PMF.iid μ k).toOuterMeasure_apply_eq_one_iff Set.univ).mpr
              (Set.subset_univ _), ENNReal.toReal_one]
        · rw [ite_eq_right hne,
            show Fin.cons p₀ ⁻¹' firstGoodBadEvent x y z (k + 1) = ∅ by
              ext v; simp [mem_firstGoodBadEvent_cons, hp, hne],
            MeasureTheory.measure_empty, ENNReal.toReal_zero]
      · rw [ite_eq_right hp,
          show Fin.cons p₀ ⁻¹' firstGoodBadEvent x y z (k + 1) = firstGoodBadEvent x y z k by
            ext v; simp [mem_firstGoodBadEvent_cons, hp]]
    simp_rw [hterm]
    have hsplit :
        (∑ p₀ : DetZeroCommProtocol X Y Z,
          (μ p₀).toReal *
            (if p₀.accept x = true then (if p₀.output y ≠ z then (1 : ℝ) else 0) else q)) =
        (μ.toOuterMeasure {p | p.accept x = true ∧ p.output y ≠ z}).toReal +
        (μ.toOuterMeasure {p | p.accept x = false}).toReal * q := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
        Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p₀ _ => ?_
      by_cases hp : p₀.accept x = true
      · by_cases hne : p₀.output y ≠ z <;> simp [hp, hne]
      · simp [hp]
    rw [hsplit]
    have hjerr : (μ.toOuterMeasure {p | p.accept x = true ∧ p.output y ≠ z}).toReal ≤ η * ε := by
      rw [condErrorProb, hηx, div_le_iff₀ hηpos] at herr; linarith
    have habort : (μ.toOuterMeasure {p | p.accept x = false}).toReal = 1 - η := by
      have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ
        {p : DetZeroCommProtocol X Y Z | p.accept x = true}
      rw [show ({p : DetZeroCommProtocol X Y Z | p.accept x = true})ᶜ =
          {p | p.accept x = false} by ext p; cases h : p.accept x <;> simp [h],
        ← nonAbortProb] at hcompl
      linarith
    have h1sub_nonneg : 0 ≤ 1 - η := by have : η ≤ 1 := hηx ▸ nonAbortProb_le_one μ x; linarith
    rw [habort]
    calc (μ.toOuterMeasure {p | p.accept x = true ∧ p.output y ≠ z}).toReal + (1 - η) * q
        ≤ η * ε + (1 - η) * ((1 - (1 - η) ^ k) * ε + (1 - η) ^ k) :=
          add_le_add hjerr (mul_le_mul_of_nonneg_left ih h1sub_nonneg)
      _ = (1 - (1 - η) ^ (k + 1)) * ε + (1 - η) ^ (k + 1) := by rw [pow_succ]; ring

/-- Running `T ≥ 1` independent copies of a zero-communication protocol with uniform efficiency `η`
and error `≤ ε` yields a `T`-message one-way protocol with error at most `ε + (1 - η) ^ T`. -/
theorem exists_oneWay_of_zeroComm {T : ℕ} (hT : 0 < T) {ε η : ℝ} (hε : 0 ≤ ε)
    {f : X → Y → Option Z} {μ : PublicCoinZeroComm X Y Z}
    (hη : HasUniformEfficiency μ η) (hsol : ZeroCommSolves μ ε f) :
    ∃ ν : PublicCoinOneWay X Y Z T, OneWaySolves ν (ε + (1 - η) ^ T) f := by
  classical
  let toOneWay : (Fin T → DetZeroCommProtocol X Y Z) → DetOneWayProtocol X Y Z T := fun v =>
    { send := fun x =>
        if hex : ∃ j : Fin T, (v j).accept x = true then
          Fin.find (fun j : Fin T => (v j).accept x = true) hex
        else ⟨0, hT⟩
      output := fun j y => (v j).output y }
  refine ⟨(Cslib.Probability.PMF.iid μ T).map toOneWay, fun x y z hxyz => ?_⟩
  rw [oneWayErrorProb, PMF.toOuterMeasure_map_apply]
  have hsub : toOneWay ⁻¹' {p | p.run x y ≠ z} ⊆ firstGoodBadEvent x y z T := by
    intro v hv
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, toOneWay, DetOneWayProtocol.run] at hv
    by_cases hex : ∃ j : Fin T, (v j).accept x = true
    · rw [dite_eq_left hex] at hv
      set j := Fin.find (fun j : Fin T => (v j).accept x = true) hex
      exact Or.inl ⟨j, Fin.find_spec hex, fun i hi => Bool.eq_false_iff.mpr (Fin.find_min hex hi),
        hv⟩
    · exact Or.inr fun j => Bool.eq_false_iff.mpr fun h => hex ⟨j, h⟩
  have hmono := Cslib.Probability.PMF.toOuterMeasure_toReal_mono
    (Cslib.Probability.PMF.iid μ T) hsub
  have hbound := iid_firstGoodBadEvent_le hη.pos (hη.eq x) (hsol x y z hxyz) T
  have hpow_nonneg : 0 ≤ (1 - η) ^ T :=
    pow_nonneg (by have : η ≤ 1 := hη.eq x ▸ nonAbortProb_le_one μ x; linarith) T
  nlinarith [hmono.trans hbound]

/-- Upper bound on logarithmic one-way communication complexity via zero-communication efficiency:
`oneWayCommComplexity (ε + δ) f ≤ log₂(1 / oneWayEfficiency ε f) + log₂(log₂(1 / δ))`. -/
theorem oneWayCommComplexity_le_logb_inv_efficiency [Nonempty X] [Nonempty Z]
    (f : X → Y → Option Z) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    oneWayCommComplexity (ε + δ) f ≤
      Real.logb 2 (1 / oneWayEfficiency ε f) + Real.logb 2 (Real.logb 2 (1 / δ)) := by
  set η : ℝ := oneWayEfficiency ε f
  have hηpos : 0 < η := oneWayEfficiency_pos hε f
  obtain ⟨μ, hμeff, hμsol⟩ := (oneWayEfficiency_isGreatest hε f).1
  obtain ⟨hT1, hpow, hTle⟩ :=
    floor_logb_div_trial_bound hηpos (oneWayEfficiency_le_one hε f) hδ0 hδ1
  set T : ℕ := ⌊Real.logb 2 (1 / δ) / η⌋₊
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  obtain ⟨ν, hν⟩ := exists_oneWay_of_zeroComm hTpos hε hμeff hμsol
  have hMle : oneWayMinMessages (ε + δ) f ≤ T :=
    oneWayMinMessages_le hTpos ν fun x y z hxyz => (hν x y z hxyz).trans (by linarith)
  have hMpos : 0 < oneWayMinMessages (ε + δ) f := (oneWayMinMessages_spec (by linarith) f).1
  have hlog2pos : 0 < Real.logb 2 (1 / δ) := by
    have h1lt : (1 : ℝ) < Real.logb 2 (1 / δ) := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (one_div_pos.mpr hδ0)]
      simpa using (lt_div_iff₀ hδ0).mpr (by linarith : (2 : ℝ) * δ < 1)
    linarith
  have hMleR : (oneWayMinMessages (ε + δ) f : ℝ) ≤ (1 / η) * Real.logb 2 (1 / δ) :=
    calc (oneWayMinMessages (ε + δ) f : ℝ) ≤ (T : ℝ) := by exact_mod_cast hMle
      _ ≤ Real.logb 2 (1 / δ) / η := hTle
      _ = (1 / η) * Real.logb 2 (1 / δ) := by ring
  rw [oneWayCommComplexity]
  calc Real.logb 2 (oneWayMinMessages (ε + δ) f : ℝ)
      ≤ Real.logb 2 ((1 / η) * Real.logb 2 (1 / δ)) :=
        Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (Nat.cast_pos.mpr hMpos) hMleR
    _ = Real.logb 2 (1 / η) + Real.logb 2 (Real.logb 2 (1 / δ)) :=
        Real.logb_mul (one_div_pos.mpr hηpos).ne' hlog2pos.ne'

/-- Ceiling upper bound on bit-length one-way communication complexity via efficiency. -/
theorem oneWayBitComplexity_le_ceil_logb_inv_efficiency [Nonempty X] [Nonempty Z]
    (f : X → Y → Option Z) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (oneWayBitComplexity (ε + δ) f : ℝ) ≤
      ((⌈Real.logb 2 (1 / oneWayEfficiency ε f) + Real.logb 2 (Real.logb 2 (1 / δ))⌉ : ℤ) : ℝ) := by
  have hmono := Int.ceil_mono (oneWayCommComplexity_le_logb_inv_efficiency f hε hδ0 hδ1)
  rw [← oneWayBitComplexity_eq_ceil_comm (by linarith : 0 ≤ ε + δ) f] at hmono
  exact_mod_cast hmono

/-- Additive-`+1` upper bound on bit-length one-way communication complexity via efficiency. -/
theorem oneWayBitComplexity_le_logb_inv_efficiency_add_one [Nonempty X] [Nonempty Z]
    (f : X → Y → Option Z) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (oneWayBitComplexity (ε + δ) f : ℝ) ≤
      Real.logb 2 (1 / oneWayEfficiency ε f) + Real.logb 2 (Real.logb 2 (1 / δ)) + 1 := by
  linarith [oneWayBitComplexity_le_ceil_logb_inv_efficiency f hε hδ0 hδ1,
    Int.ceil_lt_add_one
      (Real.logb 2 (1 / oneWayEfficiency ε f) + Real.logb 2 (Real.logb 2 (1 / δ)))]

end Simulation

/-! ### Partition bound characterization of one-way communication complexity -/

section Characterization

variable {X Y Z : Type*} [Fintype X] [Finite Y] [Fintype Z] [Nonempty X] [Nonempty Z]

/-- Characterization of logarithmic public-coin one-way communication complexity by the one-way
partition bound: for every `ε ≥ 0` and `δ ∈ (0, 1/2)`,
`log₂(oneWayPartitionBound ε f) ≤ oneWayCommComplexity ε f` and
`oneWayCommComplexity (ε + δ) f ≤ log₂(oneWayPartitionBound ε f) + log₂(log₂(1 / δ))`. -/
theorem oneWayCommComplexity_partitionBound_characterization (f : X → Y → Option Z) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    Real.logb 2 (oneWayPartitionBound ε f) ≤ oneWayCommComplexity ε f ∧
    oneWayCommComplexity (ε + δ) f ≤
      Real.logb 2 (oneWayPartitionBound ε f) + Real.logb 2 (Real.logb 2 (1 / δ)) := by
  rw [oneWayPartitionBound_eq_inv_efficiency hε f]
  exact ⟨logb_inv_efficiency_le_oneWayCommComplexity f hε,
    oneWayCommComplexity_le_logb_inv_efficiency f hε hδ0 hδ1⟩

/-- Fixed-length bitstring ceiling characterization of public-coin one-way communication complexity
by the one-way partition bound. -/
theorem oneWayBitComplexity_partitionBound_characterization (f : X → Y → Option Z) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    Real.logb 2 (oneWayPartitionBound ε f) ≤ (oneWayBitComplexity ε f : ℝ) ∧
    (oneWayBitComplexity (ε + δ) f : ℝ) ≤
      ((⌈Real.logb 2 (oneWayPartitionBound ε f) + Real.logb 2 (Real.logb 2 (1 / δ))⌉ : ℤ) : ℝ) := by
  rw [oneWayPartitionBound_eq_inv_efficiency hε f]
  exact ⟨logb_inv_efficiency_le_oneWayBitComplexity f hε,
    oneWayBitComplexity_le_ceil_logb_inv_efficiency f hε hδ0 hδ1⟩

/-- Fixed-length bitstring additive-`+1` characterization of public-coin one-way communication
complexity by the one-way partition bound. -/
theorem oneWayBitComplexity_partitionBound_characterization_add_one (f : X → Y → Option Z) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    Real.logb 2 (oneWayPartitionBound ε f) ≤ (oneWayBitComplexity ε f : ℝ) ∧
    (oneWayBitComplexity (ε + δ) f : ℝ) ≤
      Real.logb 2 (oneWayPartitionBound ε f) + Real.logb 2 (Real.logb 2 (1 / δ)) + 1 := by
  rw [oneWayPartitionBound_eq_inv_efficiency hε f]
  exact ⟨logb_inv_efficiency_le_oneWayBitComplexity f hε,
    oneWayBitComplexity_le_logb_inv_efficiency_add_one f hε hδ0 hδ1⟩

end Characterization

end CslibFrontier.Computability.Communication
