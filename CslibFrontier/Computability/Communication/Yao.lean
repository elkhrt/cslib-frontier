/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Communication.Randomized
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Yao's Min-Max Principle and Bounded-Round Communication Complexity

This module establishes the full two-sided Yao min-max principle for finite two-party
public-coin communication protocols (`PublicCoin`), complementing the averaging direction in
`CslibFrontier.Computability.Communication.Randomized`.

## Main definitions

* `Cslib.Communication.Protocol.rounds`: the number of alternating speaker rounds of a
  deterministic protocol `Protocol X Y Z`.
* `Cslib.Communication.PublicCoin.HasCost`, `Cslib.Communication.PublicCoin.HasCostRounds`:
  real-valued depth and bounded-round predicates on public-coin protocols.
* `Cslib.Communication.PublicCoin.successAt`, `Cslib.Communication.PublicCoin.advAt`,
  `Cslib.Communication.PublicCoin.successDist`, `Cslib.Communication.PublicCoin.advDist`:
  pointwise and distributional success probability and Boolean advantage of a public-coin protocol.
* `Cslib.Communication.worstCaseAdv`, `Cslib.Communication.distAdv`,
  `Cslib.Communication.worstCaseSuc`, `Cslib.Communication.distSuc`, and their bounded-round
  counterparts `worstCaseAdvRounds`, `distAdvRounds`, `worstCaseSucRounds`, `distSucRounds`.

## Main results

* `Cslib.Communication.finite_protoDepthLe` and `Cslib.Communication.finite_protoDepthRoundsLe`:
  finiteness of the set of deterministic protocols of depth at most `d` (and at most `r` rounds)
  over finite input and output alphabets.
* `Cslib.Communication.exists_det_proto_ge_advDist`: deterministic averaging for distributional
  advantage.
* `Cslib.Communication.minmax_farkas`: finite zero-sum matrix min-max theorem over `ℝ` proved
  algebraically from Farkas' lemma (`Matrix.not_exists_mulVec_le_iff`).
* `Cslib.Communication.yao_adv`, `Cslib.Communication.yao_suc`,
  `Cslib.Communication.yao_advRounds`, `Cslib.Communication.yao_sucRounds`: Yao's min-max
  identities equating worst-case public-coin advantage and success probability to the infimum over
  all input distributions of distributional advantage and success probability, in both the
  unrestricted and bounded-round settings.
-/

public section

namespace Cslib.Communication

open Cslib.Probability Cslib.Probability.PMF Matrix
open scoped ENNReal

/-! ### Boolean sign, round complexity, advantage, and success probability -/

/-- Sign encoding `(-1)^b ∈ {-1, 1}` of a Boolean value (`false ↦ 1`, `true ↦ -1`). -/
@[expose] def boolSign (b : Bool) : ℝ :=
  if b then -1 else 1

@[simp] theorem boolSign_false : boolSign false = 1 := rfl
@[simp] theorem boolSign_true : boolSign true = -1 := rfl

theorem boolSign_eq_two_mul_indicator_sub_one (a b : Bool) :
    boolSign (xor a b) = 2 * (if a = b then (1 : ℝ) else 0) - 1 := by
  cases a <;> cases b <;> norm_num [boolSign]

/-- Auxiliary round counter tracking the previous speaker (`none` = start, `some false` = Alice,
`some true` = Bob). -/
@[expose] def Protocol.roundsAux {X Y Z : Type*} : Option Bool → Protocol X Y Z → ℕ
  | _, .output _ => 0
  | some false, .alice _ p₀ p₁ =>
    max (p₀.roundsAux (some false)) (p₁.roundsAux (some false))
  | _, .alice _ p₀ p₁ =>
    max (p₀.roundsAux (some false)) (p₁.roundsAux (some false)) + 1
  | some true, .bob _ p₀ p₁ =>
    max (p₀.roundsAux (some true)) (p₁.roundsAux (some true))
  | _, .bob _ p₀ p₁ =>
    max (p₀.roundsAux (some true)) (p₁.roundsAux (some true)) + 1

/-- Number of alternating message rounds of a deterministic communication protocol. -/
@[expose] def Protocol.rounds {X Y Z : Type*} (p : Protocol X Y Z) : ℕ :=
  p.roundsAux none

@[simp] theorem Protocol.rounds_output {X Y Z : Type*} (z : Z) :
    (Protocol.output z : Protocol X Y Z).rounds = 0 := rfl

theorem Protocol.roundsAux_comap {X Y X' Y' Z : Type*} (a : X' → X) (b : Y' → Y)
    (p : Protocol X Y Z) :
    ∀ prev, (p.comap a b).roundsAux prev = p.roundsAux prev := by
  induction p with
  | output _ => intro _; rfl
  | alice _ p₀ p₁ ih₀ ih₁ =>
    intro prev; cases prev with
    | none => simp [Protocol.comap, Protocol.roundsAux, ih₀, ih₁]
    | some s => cases s <;> simp [Protocol.comap, Protocol.roundsAux, ih₀, ih₁]
  | bob _ p₀ p₁ ih₀ ih₁ =>
    intro prev; cases prev with
    | none => simp [Protocol.comap, Protocol.roundsAux, ih₀, ih₁]
    | some s => cases s <;> simp [Protocol.comap, Protocol.roundsAux, ih₀, ih₁]

theorem Protocol.rounds_comap {X Y X' Y' Z : Type*} (a : X' → X) (b : Y' → Y)
    (p : Protocol X Y Z) : (p.comap a b).rounds = p.rounds :=
  p.roundsAux_comap a b none

theorem Protocol.roundsAux_swap {X Y Z : Type*} (p : Protocol X Y Z) :
    ∀ prev, p.swap.roundsAux (prev.map Bool.not) = p.roundsAux prev := by
  induction p with
  | output _ => intro _; rfl
  | alice _ p₀ p₁ ih₀ ih₁ =>
    intro prev; cases prev with
    | none =>
      simpa [Protocol.swap, Protocol.roundsAux] using
        congrArg₂ max (ih₀ (some false)) (ih₁ (some false))
    | some s =>
      cases s <;>
        simpa [Protocol.swap, Protocol.roundsAux] using
          congrArg₂ max (ih₀ (some false)) (ih₁ (some false))
  | bob _ p₀ p₁ ih₀ ih₁ =>
    intro prev; cases prev with
    | none =>
      simpa [Protocol.swap, Protocol.roundsAux] using
        congrArg₂ max (ih₀ (some true)) (ih₁ (some true))
    | some s =>
      cases s <;>
        simpa [Protocol.swap, Protocol.roundsAux] using
          congrArg₂ max (ih₀ (some true)) (ih₁ (some true))

theorem Protocol.rounds_swap {X Y Z : Type*} (p : Protocol X Y Z) :
    p.swap.rounds = p.rounds := by
  simpa [Protocol.rounds] using p.roundsAux_swap none

/-- Whether every deterministic protocol in the support of `π` has depth at most `C : ℝ`. -/
@[expose] def PublicCoin.HasCost {X Y Z : Type*} (π : PublicCoin X Y Z) (C : ℝ) : Prop :=
  ∀ p ∈ π.support, (p.depth : ℝ) ≤ C

/-- Whether every deterministic protocol in the support of `π` has depth at most `C : ℝ` and at
most `r` rounds. -/
@[expose] def PublicCoin.HasCostRounds {X Y Z : Type*} (π : PublicCoin X Y Z)
    (C : ℝ) (r : ℕ) : Prop :=
  π.HasCost C ∧ ∀ p ∈ π.support, p.rounds ≤ r

/-- Pointwise success probability of a public-coin protocol `π` computing `f` on `(x, y)`. -/
@[expose] noncomputable def PublicCoin.successAt {X Y Z : Type*} (π : PublicCoin X Y Z)
    (f : X → Y → Z) (x : X) (y : Y) : ℝ :=
  1 - π.errorProb (fun a b z => f a b = z) x y

/-- Pointwise Boolean advantage `𝔼[(-1)^{π(x,y) ⊕ f(x,y)}]` of a public-coin protocol. -/
@[expose] noncomputable def PublicCoin.advAt {X Y : Type*} (π : PublicCoin X Y Bool)
    (f : X → Y → Bool) (x : X) (y : Y) : ℝ :=
  1 - 2 * π.errorProb (fun a b z => f a b = z) x y

/-- Distributional success probability of `π` for `f` under input distribution `μ`. -/
@[expose] noncomputable def PublicCoin.successDist {X Y Z : Type*} [Fintype X] [Fintype Y]
    (π : PublicCoin X Y Z) (μ : PMF (X × Y)) (f : X → Y → Z) : ℝ :=
  ∑ xy : X × Y, (μ xy).toReal * π.successAt f xy.1 xy.2

/-- Distributional Boolean advantage of `π` for `f` under input distribution `μ`. -/
@[expose] noncomputable def PublicCoin.advDist {X Y : Type*} [Fintype X] [Fintype Y]
    (π : PublicCoin X Y Bool) (μ : PMF (X × Y)) (f : X → Y → Bool) : ℝ :=
  ∑ xy : X × Y, (μ xy).toReal * π.advAt f xy.1 xy.2

/-- Worst-case public-coin Boolean advantage at communication budget `C`. -/
@[expose] noncomputable def worstCaseAdv {X Y : Type*}
    (C : ℝ) (f : X → Y → Bool) : ℝ :=
  sSup { v : ℝ | ∃ π : PublicCoin X Y Bool, π.HasCost C ∧ ∀ x y, v ≤ π.advAt f x y }

/-- Distributional public-coin Boolean advantage under `μ` at communication budget `C`. -/
@[expose] noncomputable def distAdv {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : PMF (X × Y)) (C : ℝ) (f : X → Y → Bool) : ℝ :=
  sSup { v : ℝ | ∃ π : PublicCoin X Y Bool, π.HasCost C ∧ v = π.advDist μ f }

/-- Worst-case public-coin success probability at communication budget `C`. -/
@[expose] noncomputable def worstCaseSuc {X Y Z : Type*}
    (C : ℝ) (f : X → Y → Z) : ℝ :=
  sSup { v : ℝ | ∃ π : PublicCoin X Y Z, π.HasCost C ∧ ∀ x y, v ≤ π.successAt f x y }

/-- Distributional public-coin success probability under `μ` at communication budget `C`. -/
@[expose] noncomputable def distSuc {X Y Z : Type*} [Fintype X] [Fintype Y]
    (μ : PMF (X × Y)) (C : ℝ) (f : X → Y → Z) : ℝ :=
  sSup { v : ℝ | ∃ π : PublicCoin X Y Z, π.HasCost C ∧ v = π.successDist μ f }

/-- Bounded-round worst-case public-coin Boolean advantage. -/
@[expose] noncomputable def worstCaseAdvRounds {X Y : Type*}
    (r : ℕ) (C : ℝ) (f : X → Y → Bool) : ℝ :=
  sSup { v : ℝ | ∃ π : PublicCoin X Y Bool, π.HasCostRounds C r ∧ ∀ x y, v ≤ π.advAt f x y }

/-- Bounded-round distributional public-coin Boolean advantage under `μ`. -/
@[expose] noncomputable def distAdvRounds {X Y : Type*} [Fintype X] [Fintype Y]
    (r : ℕ) (μ : PMF (X × Y)) (C : ℝ) (f : X → Y → Bool) : ℝ :=
  sSup { v : ℝ | ∃ π : PublicCoin X Y Bool, π.HasCostRounds C r ∧ v = π.advDist μ f }

/-- Bounded-round worst-case public-coin success probability. -/
@[expose] noncomputable def worstCaseSucRounds {X Y Z : Type*}
    (r : ℕ) (C : ℝ) (f : X → Y → Z) : ℝ :=
  sSup { v : ℝ | ∃ π : PublicCoin X Y Z, π.HasCostRounds C r ∧ ∀ x y, v ≤ π.successAt f x y }

/-- Bounded-round distributional public-coin success probability under `μ`. -/
@[expose] noncomputable def distSucRounds {X Y Z : Type*} [Fintype X] [Fintype Y]
    (r : ℕ) (μ : PMF (X × Y)) (C : ℝ) (f : X → Y → Z) : ℝ :=
  sSup { v : ℝ | ∃ π : PublicCoin X Y Z, π.HasCostRounds C r ∧ v = π.successDist μ f }

/-! ### Finite bounded-depth canonical protocol trees -/

private theorem pmf_toOuterMeasure_map {α β : Type*} (p : PMF α) (f : α → β) (s : Set β) :
    (p.map f).toOuterMeasure s = p.toOuterMeasure (f ⁻¹' s) := by
  classical
  change (p.bind fun a => PMF.pure (f a)).toOuterMeasure s = _
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun a => ?_
  rw [PMF.toOuterMeasure_pure_apply]
  by_cases ha : f a ∈ s <;> simp [Set.indicator, Set.mem_preimage, ha]

/-- Canonical depth-indexed family of deterministic protocols of depth at most `d`. -/
inductive CanonProto.{u, v, w} (X : Type u) (Y : Type v) (Z : Type w) : ℕ → Type (max u v w)
  | output {d : ℕ} (z : Z) : CanonProto X Y Z d
  | alice {d : ℕ} (send : X → Bool) (p₀ p₁ : CanonProto X Y Z d) : CanonProto X Y Z (d + 1)
  | bob {d : ℕ} (send : Y → Bool) (p₀ p₁ : CanonProto X Y Z d) : CanonProto X Y Z (d + 1)

/-- Interpret a canonical bounded-depth tree as a `Protocol X Y Z`. -/
def CanonProto.toProto {X Y Z : Type*} : ∀ {d : ℕ}, CanonProto X Y Z d → Protocol X Y Z
  | _, .output z => .output z
  | _, .alice send c₀ c₁ => .alice send c₀.toProto c₁.toProto
  | _, .bob send c₀ c₁ => .bob send c₀.toProto c₁.toProto

theorem CanonProto.depth_toProto {X Y Z : Type*} :
    ∀ {d : ℕ} (c : CanonProto X Y Z d), c.toProto.depth ≤ d
  | _, .output _ => by simp [CanonProto.toProto]
  | _, .alice _ c₀ c₁ => by
    simp only [CanonProto.toProto, Protocol.depth_alice]
    have h₀ := c₀.depth_toProto; have h₁ := c₁.depth_toProto; omega
  | _, .bob _ c₀ c₁ => by
    simp only [CanonProto.toProto, Protocol.depth_bob]
    have h₀ := c₀.depth_toProto; have h₁ := c₁.depth_toProto; omega

/-- Convert any deterministic protocol of depth at most `d` into a `CanonProto X Y Z d`. -/
def protocolToCanon {X Y Z : Type*} :
    ∀ (p : Protocol X Y Z) {d : ℕ}, p.depth ≤ d → CanonProto X Y Z d
  | .output z, _, _ => .output z
  | .alice _ _ _, 0, hd => absurd hd (by simp)
  | .alice send p₀ p₁, _ + 1, hd =>
    .alice send (protocolToCanon p₀ (by simp at hd; omega))
      (protocolToCanon p₁ (by simp at hd; omega))
  | .bob _ _ _, 0, hd => absurd hd (by simp)
  | .bob send p₀ p₁, _ + 1, hd =>
    .bob send (protocolToCanon p₀ (by simp at hd; omega))
      (protocolToCanon p₁ (by simp at hd; omega))

theorem toProto_protocolToCanon {X Y Z : Type*} (p : Protocol X Y Z) :
    ∀ {d : ℕ} (hd : p.depth ≤ d), (protocolToCanon p hd).toProto = p := by
  induction p with
  | output _ => intro _ _; rfl
  | alice _ _ _ ih₀ ih₁ =>
    intro d hd; cases d with
    | zero => simp at hd
    | succ d => simp only [protocolToCanon, CanonProto.toProto, ih₀, ih₁]
  | bob _ _ _ ih₀ ih₁ =>
    intro d hd; cases d with
    | zero => simp at hd
    | succ d => simp only [protocolToCanon, CanonProto.toProto, ih₀, ih₁]

private theorem finite_canonProto (X Y Z : Type*) [Finite X] [Finite Y] [Finite Z] :
    ∀ d : ℕ, Finite (CanonProto X Y Z d)
  | 0 => by
    refine Finite.of_surjective (fun z : Z => CanonProto.output (X := X) (Y := Y) (d := 0) z) ?_
    intro c; cases c with | output z => exact ⟨z, rfl⟩
  | d + 1 => by
    have := finite_canonProto X Y Z d
    refine Finite.of_surjective
      (fun s : Z ⊕ ((X → Bool) × CanonProto X Y Z d × CanonProto X Y Z d) ⊕
          ((Y → Bool) × CanonProto X Y Z d × CanonProto X Y Z d) =>
        match s with
        | .inl z => CanonProto.output z
        | .inr (.inl (send, c₀, c₁)) => CanonProto.alice send c₀ c₁
        | .inr (.inr (send, c₀, c₁)) => CanonProto.bob send c₀ c₁) ?_
    intro c; cases c with
    | output z => exact ⟨.inl z, rfl⟩
    | alice send c₀ c₁ => exact ⟨.inr (.inl (send, c₀, c₁)), rfl⟩
    | bob send c₀ c₁ => exact ⟨.inr (.inr (send, c₀, c₁)), rfl⟩

/-- The subtype of deterministic protocols of depth at most `d` is finite whenever `X, Y, Z` are
finite. -/
theorem finite_protoDepthLe (X Y Z : Type*) [Finite X] [Finite Y] [Finite Z] (d : ℕ) :
    Finite { p : Protocol X Y Z // p.depth ≤ d } := by
  have := finite_canonProto X Y Z d
  refine Finite.of_surjective
    (fun c : CanonProto X Y Z d => (⟨c.toProto, c.depth_toProto⟩ : { p // p.depth ≤ d })) ?_
  rintro ⟨p, hp⟩
  exact ⟨protocolToCanon p hp, Subtype.ext (toProto_protocolToCanon p hp)⟩

/-- The subtype of deterministic protocols of depth at most `d` and at most `r` rounds is finite. -/
theorem finite_protoDepthRoundsLe (X Y Z : Type*) [Finite X] [Finite Y] [Finite Z] (d r : ℕ) :
    Finite { p : Protocol X Y Z // p.depth ≤ d ∧ p.rounds ≤ r } := by
  have := finite_protoDepthLe X Y Z d
  let e : { p : Protocol X Y Z // p.depth ≤ d ∧ p.rounds ≤ r } ≃
      { q : { p : Protocol X Y Z // p.depth ≤ d } // q.1.rounds ≤ r } :=
    { toFun := fun ⟨p, hp, hr⟩ => ⟨⟨p, hp⟩, hr⟩
      invFun := fun ⟨⟨p, hp⟩, hr⟩ => ⟨p, hp, hr⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Finite.of_equiv _ e.symm

/-- Restrict a `PublicCoin` supported on `{ p // P p }` to a `PMF { p // P p }`. -/
@[expose] noncomputable def restrictPublicCoin {X Y Z : Type*} {P : Protocol X Y Z → Prop}
    (π : PublicCoin X Y Z) (hP : ∀ p ∈ π.support, P p) : PMF { p : Protocol X Y Z // P p } :=
  ⟨fun q => π q.1, by
    have hsupp : Function.support (fun p => π p) ⊆ { p | P p } := fun p hp =>
      hP p ((PMF.mem_support_iff π p).mpr hp)
    have htsum : ∑' q : { p : Protocol X Y Z // P p }, π q.1 = 1 := by
      change ∑' q : ({ p | P p } : Set _), π q.1 = 1
      rw [tsum_subtype_eq_of_support_subset hsupp, π.tsum_coe]
    rw [← htsum]
    exact CompleteLattice.summable.hasSum⟩

/-- Embed a `PMF { p // P p }` back into `PublicCoin X Y Z`. -/
@[expose] noncomputable def embedPublicCoin {X Y Z : Type*} {P : Protocol X Y Z → Prop}
    (w : PMF { p : Protocol X Y Z // P p }) : PublicCoin X Y Z :=
  w.map Subtype.val

private theorem embedPublicCoin_support {X Y Z : Type*} {P : Protocol X Y Z → Prop}
    (w : PMF { p : Protocol X Y Z // P p }) {p : Protocol X Y Z}
    (hp : p ∈ (embedPublicCoin w).support) : P p := by
  rw [embedPublicCoin, PMF.mem_support_map_iff] at hp
  rcases hp with ⟨q, _, rfl⟩; exact q.2

open Classical in
private theorem errorProb_eq_sum_subtype {X Y Z : Type*}
    {P : Protocol X Y Z → Prop} [Fintype { p : Protocol X Y Z // P p }]
    (π : PublicCoin X Y Z) (hP : ∀ p ∈ π.support, P p)
    (R : X → Y → Z → Prop) (x : X) (y : Y) :
    π.errorProb R x y =
      ∑ q : { p : Protocol X Y Z // P p },
        (restrictPublicCoin π hP q).toReal * (if R x y (q.1.run x y) then (0 : ℝ) else 1) := by
  let w := restrictPublicCoin π hP
  have hmap : w.map Subtype.val = π := by
    ext p; rw [PMF.map_apply]
    by_cases hp : P p
    · rw [tsum_eq_single (⟨p, hp⟩ : { p // P p })]
      · simp [w]; rfl
      · intro q hq; simp [show p ≠ q.1 from fun h => hq (Subtype.ext h.symm)]
    · have h0 : π p = 0 := (π.apply_eq_zero_iff p).mpr fun hmem => hp (hP p hmem)
      rw [h0]
      exact tsum_eq_zero_iff.mpr fun q => by simp [show p ≠ q.1 from fun h => hp (h ▸ q.2)]
  conv_lhs => rw [← hmap]
  rw [PublicCoin.errorProb, PMF.errorProb, pmf_toOuterMeasure_map,
    PMF.toOuterMeasure_apply_toReal]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  by_cases hR : R x y (q.1.run x y) <;> simp [hR, w]

open Classical in
private theorem successAt_eq_sum_subtype {X Y Z : Type*}
    {P : Protocol X Y Z → Prop} [Fintype { p : Protocol X Y Z // P p }]
    (π : PublicCoin X Y Z) (hP : ∀ p ∈ π.support, P p) (f : X → Y → Z) (x : X) (y : Y) :
    π.successAt f x y =
      ∑ q : { p : Protocol X Y Z // P p },
        (restrictPublicCoin π hP q).toReal * (if f x y = q.1.run x y then (1 : ℝ) else 0) := by
  unfold PublicCoin.successAt
  rw [errorProb_eq_sum_subtype π hP]
  have h1 : (1 : ℝ) = ∑ q : { p : Protocol X Y Z // P p }, (restrictPublicCoin π hP q).toReal :=
    (PMF.sum_toReal (restrictPublicCoin π hP)).symm
  conv_lhs => arg 1; rw [h1]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : f x y = q.1.run x y <;> simp [h]

private theorem advAt_eq_sum_subtype {X Y : Type*}
    {P : Protocol X Y Bool → Prop} [Fintype { p : Protocol X Y Bool // P p }]
    (π : PublicCoin X Y Bool) (hP : ∀ p ∈ π.support, P p) (f : X → Y → Bool) (x : X) (y : Y) :
    π.advAt f x y =
      ∑ q : { p : Protocol X Y Bool // P p },
        (restrictPublicCoin π hP q).toReal * boolSign (xor (q.1.run x y) (f x y)) := by
  have hrel : π.advAt f x y = 2 * π.successAt f x y - 1 := by
    unfold PublicCoin.advAt PublicCoin.successAt; ring
  rw [hrel, successAt_eq_sum_subtype π hP, Finset.mul_sum]
  have h1 : (1 : ℝ) = ∑ q : { p : Protocol X Y Bool // P p }, (restrictPublicCoin π hP q).toReal :=
    (PMF.sum_toReal (restrictPublicCoin π hP)).symm
  conv_lhs => arg 2; rw [h1]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [boolSign_eq_two_mul_indicator_sub_one]
  by_cases h : q.1.run x y = f x y
  · rw [h]; simp; ring
  · have h' : ¬(f x y = q.1.run x y) := Ne.symm h
    simp only [h, h', ↓reduceIte]; ring

private theorem advAt_pure {X Y : Type*} (p : Protocol X Y Bool) (f : X → Y →
    Bool) (x : X) (y : Y) :
    PublicCoin.advAt (PMF.pure p) f x y = boolSign (xor (p.run x y) (f x y)) := by
  classical
  unfold PublicCoin.advAt
  rw [PublicCoin.errorProb_pure, boolSign_eq_two_mul_indicator_sub_one]
  by_cases h : p.run x y = f x y
  · rw [h]; simp; norm_num
  · have h' : ¬(f x y = p.run x y) := Ne.symm h
    simp only [h, h', ↓reduceIte]; norm_num

private theorem advAt_embedPublicCoin {X Y : Type*}
    {P : Protocol X Y Bool → Prop} [Fintype { p : Protocol X Y Bool // P p }]
    (w : PMF { p : Protocol X Y Bool // P p }) (f : X → Y → Bool) (x : X) (y : Y) :
    (embedPublicCoin w).advAt f x y =
      ∑ q : { p : Protocol X Y Bool // P p },
        (w q).toReal * boolSign (xor (q.1.run x y) (f x y)) := by
  rw [advAt_eq_sum_subtype (embedPublicCoin w) (fun _ hp => embedPublicCoin_support w hp)]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 2
  change (embedPublicCoin w q.1) = w q
  rw [embedPublicCoin, PMF.map_apply_of_injective _ Subtype.val_injective]

open Classical in
private theorem successAt_embedPublicCoin {X Y Z : Type*}
    {P : Protocol X Y Z → Prop} [Fintype { p : Protocol X Y Z // P p }]
    (w : PMF { p : Protocol X Y Z // P p }) (f : X → Y → Z) (x : X) (y : Y) :
    (embedPublicCoin w).successAt f x y =
      ∑ q : { p : Protocol X Y Z // P p },
        (w q).toReal * (if f x y = q.1.run x y then 1 else 0) := by
  rw [successAt_eq_sum_subtype (embedPublicCoin w) (fun _ hp => embedPublicCoin_support w hp)]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 2
  change (embedPublicCoin w q.1) = w q
  rw [embedPublicCoin, PMF.map_apply_of_injective _ Subtype.val_injective]

/-- **Deterministic averaging for distributional advantage**: every bounded-cost public-coin
protocol `π` contains a deterministic protocol `p ∈ π.support` whose distributional advantage under
`μ` is at least that of `π`. -/
theorem exists_det_proto_ge_advDist {X Y : Type*} [Fintype X] [Fintype Y]
    {μ : PMF (X × Y)} {C : ℝ} {f : X → Y → Bool}
    {π : PublicCoin X Y Bool} (hπ : π.HasCost C) :
    ∃ p ∈ π.support, π.advDist μ f ≤ PublicCoin.advDist (PMF.pure p) μ f := by
  classical
  obtain ⟨p0, hp0⟩ := π.support_nonempty
  have hC0 : 0 ≤ C := (Nat.cast_nonneg p0.depth).trans (hπ p0 hp0)
  let d := ⌊C⌋₊
  have hP : ∀ p ∈ π.support, p.depth ≤ d := fun p hp => (Nat.le_floor_iff hC0).mpr (hπ p hp)
  have := finite_protoDepthLe X Y Bool d
  have := Fintype.ofFinite { p : Protocol X Y Bool // p.depth ≤ d }
  let w := restrictPublicCoin π hP
  have hsum : π.advDist μ f =
      ∑ q : { p : Protocol X Y Bool // p.depth ≤ d },
        (w q).toReal * PublicCoin.advDist (PMF.pure q.1) μ f := by
    unfold PublicCoin.advDist
    simp_rw [advAt_eq_sum_subtype π hP, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun xy _ => ?_
    rw [advAt_pure]; dsimp only [w]; ring
  by_contra hlt
  push Not at hlt
  have hstrict : ∑ q : { p : Protocol X Y Bool // p.depth ≤ d },
      (w q).toReal * PublicCoin.advDist (PMF.pure q.1) μ f <
      ∑ q : { p : Protocol X Y Bool // p.depth ≤ d }, (w q).toReal * π.advDist μ f := by
    refine Finset.sum_lt_sum (fun q _ => ?_) ?_
    · by_cases hmem : q.1 ∈ π.support
      · exact mul_le_mul_of_nonneg_left (hlt q.1 hmem).le ENNReal.toReal_nonneg
      · have hw0 : (w q).toReal = 0 := by
          change (π q.1).toReal = 0
          rw [(π.apply_eq_zero_iff q.1).mpr hmem, ENNReal.toReal_zero]
        simp [hw0]
    · refine ⟨⟨p0, hP p0 hp0⟩, Finset.mem_univ _, ?_⟩
      have hw_pos : 0 < (w ⟨p0, hP p0 hp0⟩).toReal := by
        change 0 < (π p0).toReal
        exact ENNReal.toReal_pos ((PMF.mem_support_iff π p0).mp hp0) (PMF.apply_ne_top π p0)
      exact mul_lt_mul_of_pos_left (hlt p0 hp0) hw_pos
  rw [← Finset.sum_mul, PMF.sum_toReal w, one_mul, ← hsum] at hstrict
  exact lt_irrefl _ hstrict

/-! ### Finite zero-sum matrix min-max theorem and Yao's principle -/

/-- **Finite zero-sum matrix min-max theorem**: for every real payoff matrix `G : κ → ι → ℝ` on
nonempty finite types `κ` and `ι`,
$$\sup_{w \in \Delta(\kappa)} \min_{i \in \iota} \mathbb{E}_{c \sim w}[G(c, i)]
  = \inf_{\mu \in \Delta(\iota)} \sup_{w \in \Delta(\kappa)}
      \mathbb{E}_{i \sim \mu, c \sim w}[G(c, i)].$$ -/
theorem minmax_farkas {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (G : κ → ι → ℝ) :
    sSup { v : ℝ | ∃ w : PMF κ, ∀ i : ι, v ≤ ∑ c : κ, (w c).toReal * G c i } =
      sInf { u : ℝ | ∃ μ : PMF ι,
        u = sSup { v : ℝ | ∃ w : PMF κ,
          v = ∑ i : ι, (μ i).toReal * ∑ c : κ, (w c).toReal * G c i } } := by
  classical
  let LHS_set : Set ℝ := { v : ℝ | ∃ w : PMF κ, ∀ i : ι, v ≤ ∑ c : κ, (w c).toReal * G c i }
  let valDist : PMF ι → ℝ := fun μ =>
    sSup { v : ℝ | ∃ w : PMF κ, v = ∑ i : ι, (μ i).toReal * ∑ c : κ, (w c).toReal * G c i }
  let RHS_set : Set ℝ := { u : ℝ | ∃ μ : PMF ι, u = valDist μ }
  obtain ⟨c₀⟩ := ‹Nonempty κ›
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let B_hi : ℝ := Finset.univ.sup' ⟨(c₀, i₀), Finset.mem_univ _⟩ (fun ci : κ × ι => |G ci.1 ci.2|)
  have hG_abs : ∀ c i, |G c i| ≤ B_hi := fun c i =>
    Finset.le_sup' (f := fun ci : κ × ι => |G ci.1 ci.2|) (Finset.mem_univ (c, i))
  have hG_ub : ∀ c i, G c i ≤ B_hi := fun c i => (le_abs_self _).trans (hG_abs c i)
  have hG_lb : ∀ c i, -B_hi ≤ G c i := fun c i => neg_le_of_abs_le (hG_abs c i)
  have hLHS_ne : LHS_set.Nonempty := by
    refine ⟨-B_hi, PMF.pure c₀, fun i => ?_⟩
    rw [Finset.sum_eq_single c₀]
    · simpa using hG_lb c₀ i
    · intro c _ hc; simp [PMF.pure_apply_of_ne _ _ hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hLHS_bdd : BddAbove LHS_set := by
    refine ⟨B_hi, ?_⟩
    rintro v ⟨w, hw⟩
    calc
      v ≤ ∑ c : κ, (w c).toReal * G c i₀ := hw i₀
      _ ≤ ∑ c : κ, (w c).toReal * B_hi :=
        Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hG_ub c i₀) ENNReal.toReal_nonneg
      _ = B_hi := by rw [← Finset.sum_mul, PMF.sum_toReal w, one_mul]
  have hvalDist_bdd : ∀ μ : PMF ι, BddAbove { v : ℝ | ∃ w : PMF κ,
      v = ∑ i : ι, (μ i).toReal * ∑ c : κ, (w c).toReal * G c i } := fun μ => by
    refine ⟨B_hi, ?_⟩
    rintro v ⟨w, rfl⟩
    calc
      ∑ i : ι, (μ i).toReal * ∑ c : κ, (w c).toReal * G c i
        ≤ ∑ i : ι, (μ i).toReal * B_hi :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum fun c _ =>
              mul_le_mul_of_nonneg_left (hG_ub c i) ENNReal.toReal_nonneg).trans
              (le_of_eq (by rw [← Finset.sum_mul, PMF.sum_toReal w, one_mul])))
            ENNReal.toReal_nonneg
      _ = B_hi := by rw [← Finset.sum_mul, PMF.sum_toReal μ, one_mul]
  have hRHS_ne : RHS_set.Nonempty := ⟨valDist (PMF.pure i₀), PMF.pure i₀, rfl⟩
  have hRHS_bdd : BddBelow RHS_set := by
    refine ⟨-B_hi, ?_⟩
    rintro u ⟨μ, rfl⟩
    have h1 : -B_hi ≤ ∑ i : ι, (μ i).toReal * ∑ c : κ, (PMF.pure c₀ c).toReal * G c i := by
      calc
        -B_hi = ∑ i : ι, (μ i).toReal * (-B_hi) := by
          rw [← Finset.sum_mul, PMF.sum_toReal μ, one_mul]
        _ ≤ ∑ i : ι, (μ i).toReal * ∑ c : κ, (PMF.pure c₀ c).toReal * G c i := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          rw [Finset.sum_eq_single c₀]
          · simpa using hG_lb c₀ i
          · intro c _ hc; simp [PMF.pure_apply_of_ne _ _ hc]
          · intro h; exact absurd (Finset.mem_univ _) h
    exact h1.trans (le_csSup (hvalDist_bdd μ) ⟨PMF.pure c₀, rfl⟩)
  apply le_antisymm
  · refine csSup_le hLHS_ne ?_
    rintro v ⟨w, hw⟩
    refine le_csInf hRHS_ne ?_
    rintro u ⟨μ, rfl⟩
    calc
      v = ∑ i : ι, (μ i).toReal * v := by rw [← Finset.sum_mul, PMF.sum_toReal μ, one_mul]
      _ ≤ ∑ i : ι, (μ i).toReal * ∑ c : κ, (w c).toReal * G c i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw i) ENNReal.toReal_nonneg
      _ ≤ valDist μ := le_csSup (hvalDist_bdd μ) ⟨w, rfl⟩
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    set t : ℝ := sSup LHS_set + ε
    have ht_gt : sSup LHS_set < t := by linarith
    let A : Matrix (ι ⊕ Unit ⊕ Unit ⊕ κ) κ ℝ := fun r c =>
      match r with
      | .inl i => -G c i
      | .inr (.inl ()) => 1
      | .inr (.inr (.inl ())) => -1
      | .inr (.inr (.inr c')) => if c' = c then -1 else 0
    let b : ι ⊕ Unit ⊕ Unit ⊕ κ → ℝ := fun r =>
      match r with
      | .inl _ => -t
      | .inr (.inl ()) => 1
      | .inr (.inr (.inl ())) => -1
      | .inr (.inr (.inr _)) => 0
    have hinfeas : ¬∃ x : κ → ℝ, A *ᵥ x ≤ b := by
      rintro ⟨x, hx⟩
      have hx_nn : ∀ c, 0 ≤ x c := fun c => by
        have h := hx (.inr (.inr (.inr c)))
        simp only [A, b, mulVec, dotProduct] at h
        rw [Finset.sum_eq_single c] at h
        · simp at h; linarith
        · intro c' _ hc'; simp [Ne.symm hc']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hx_sum_le : ∑ c : κ, x c ≤ 1 := by
        have h := hx (.inr (.inl ()))
        simpa [A, b, mulVec, dotProduct] using h
      have hx_sum_ge : 1 ≤ ∑ c : κ, x c := by
        have h := hx (.inr (.inr (.inl ())))
        simp only [A, b, mulVec, dotProduct, neg_mul, one_mul, Finset.sum_neg_distrib] at h
        linarith
      have hx_sum : ∑ c : κ, x c = 1 := le_antisymm hx_sum_le hx_sum_ge
      let w : PMF κ := PMF.ofFintype (fun c => ENNReal.ofReal (x c)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => hx_nn c), hx_sum, ENNReal.ofReal_one])
      have hw_mem : t ∈ LHS_set := by
        refine ⟨w, fun i => ?_⟩
        have h := hx (.inl i)
        simp only [A, b, mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib] at h
        have hw_eq : ∑ c : κ, (w c).toReal * G c i = ∑ c : κ, G c i * x c := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hx_nn c), mul_comm]
        rw [hw_eq]; linarith
      linarith [le_csSup hLHS_bdd hw_mem]
    obtain ⟨y, hy_nn, hyA, hyb⟩ := (Matrix.not_exists_mulVec_le_iff A b).mp hinfeas
    let α : ι → ℝ := fun i => y (.inl i)
    let s₁ : ℝ := y (.inr (.inl ()))
    let s₂ : ℝ := y (.inr (.inr (.inl ())))
    let u : κ → ℝ := fun c => y (.inr (.inr (.inr c)))
    have hα_nn : ∀ i, 0 ≤ α i := fun i => hy_nn (.inl i)
    have hu_nn : ∀ c, 0 ≤ u c := fun c => hy_nn (.inr (.inr (.inr c)))
    have hcol : ∀ c : κ, ∑ i : ι, α i * G c i ≤ s₁ - s₂ := fun c => by
      have h0 : (y ᵥ* A) c = 0 := congrFun hyA c
      simp only [vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, A] at h0
      have hsum_u : (∑ c' : κ, y (.inr (.inr (.inr c'))) * (if c' = c then (-1 : ℝ) else 0)) =
          -u c := by
        rw [Finset.sum_eq_single c]
        · simp [u]
        · intro c' _ hc'; simp [hc']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hsum_u] at h0
      have hneg : ∑ i : ι, y (.inl i) * -G c i = -(∑ i : ι, α i * G c i) := by
        simp [α, Finset.sum_neg_distrib]
      rw [hneg] at h0
      have hu := hu_nn c; dsimp only [s₁, s₂]; linarith
    have hdot : s₁ - s₂ < t * ∑ i : ι, α i := by
      simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, b] at hyb
      have h0 : (∑ c : κ, y (.inr (.inr (.inr c))) * (0 : ℝ)) = 0 := by simp
      rw [h0, add_zero] at hyb
      have h1 : ∑ i : ι, y (.inl i) * -t = -(t * ∑ i : ι, α i) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by dsimp [α]; ring
      rw [h1] at hyb; dsimp only [s₁, s₂]; linarith
    have hS_pos : 0 < ∑ i : ι, α i := by
      have hS_nn : 0 ≤ ∑ i : ι, α i := Finset.sum_nonneg fun i _ => hα_nn i
      rcases lt_or_eq_of_le hS_nn with hpos | heq
      · exact hpos
      · exfalso
        have hα0 : ∀ i, α i = 0 := fun i =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hα_nn j)).mp heq.symm i (Finset.mem_univ i)
        have hcol0 := hcol c₀
        simp only [hα0, zero_mul, Finset.sum_const_zero] at hcol0
        rw [← heq, mul_zero] at hdot; linarith
    let S : ℝ := ∑ i : ι, α i
    let μ : PMF ι := PMF.ofFintype (fun i => ENNReal.ofReal (α i / S)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (hα_nn i) hS_pos.le),
        ← Finset.sum_div, div_self hS_pos.ne', ENNReal.ofReal_one])
    have hval_le : valDist μ ≤ t := by
      refine csSup_le ⟨_, PMF.pure c₀, rfl⟩ ?_
      rintro v ⟨w, rfl⟩
      rw [show (∑ i : ι, (μ i).toReal * ∑ c : κ, (w c).toReal * G c i) =
          ∑ c : κ, (w c).toReal * ∑ i : ι, (μ i).toReal * G c i by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => by ring]
      calc
        ∑ c : κ, (w c).toReal * ∑ i : ι, (μ i).toReal * G c i
          ≤ ∑ c : κ, (w c).toReal * t := by
            refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have hμ_eq : ∑ i : ι, (μ i).toReal * G c i = (∑ i : ι, α i * G c i) / S := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg (hα_nn i) hS_pos.le)]
              ring
            rw [hμ_eq, div_le_iff₀ hS_pos]; linarith [hcol c]
        _ = t := by rw [← Finset.sum_mul, PMF.sum_toReal w, one_mul]
    exact (csInf_le hRHS_bdd ⟨μ, rfl⟩).trans hval_le

/-- **Yao's min-max principle for Boolean advantage**:
`worstCaseAdv C f = sInf { u | ∃ μ, u = distAdv μ C f }`. -/
theorem yao_adv {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (C : ℝ) (f : X → Y → Bool) :
    worstCaseAdv C f = sInf { u : ℝ | ∃ μ : PMF (X × Y), u = distAdv μ C f } := by
  classical
  by_cases hC : 0 ≤ C
  · let d := ⌊C⌋₊
    have := finite_protoDepthLe X Y Bool d
    have := Fintype.ofFinite { p : Protocol X Y Bool // p.depth ≤ d }
    have : Nonempty { p : Protocol X Y Bool // p.depth ≤ d } := ⟨⟨Protocol.output false, by simp⟩⟩
    have hcost_iff : ∀ π : PublicCoin X Y Bool,
        π.HasCost C ↔ ∀ p ∈ π.support, p.depth ≤ d := fun π =>
      ⟨fun h p hp => (Nat.le_floor_iff hC).mpr (h p hp),
       fun h p hp => (Nat.le_floor_iff hC).mp (h p hp)⟩
    let G : { p : Protocol X Y Bool // p.depth ≤ d } → X × Y → ℝ :=
      fun c xy => boolSign (xor (c.1.run xy.1 xy.2) (f xy.1 xy.2))
    have hLHS : worstCaseAdv C f =
      sSup { v : ℝ | ∃ w : PMF { p : Protocol X Y Bool // p.depth ≤ d },
        ∀ xy : X × Y, v ≤ ∑ c, (w c).toReal * G c xy } := by
      unfold worstCaseAdv; congr 1; ext v; constructor
      · rintro ⟨π, hπ, hv⟩
        refine ⟨restrictPublicCoin π ((hcost_iff π).mp hπ), fun ⟨x, y⟩ => ?_⟩
        rw [← advAt_eq_sum_subtype π ((hcost_iff π).mp hπ) f x y]; exact hv x y
      · rintro ⟨w, hv⟩
        refine ⟨embedPublicCoin w, (hcost_iff _).mpr (fun _ hp => embedPublicCoin_support w hp),
          fun x y => ?_⟩
        rw [advAt_embedPublicCoin w f x y]; exact hv (x, y)
    have hRHS : ∀ μ : PMF (X × Y), distAdv μ C f =
        sSup { v : ℝ | ∃ w : PMF { p : Protocol X Y Bool // p.depth ≤ d },
          v = ∑ xy : X × Y, (μ xy).toReal * ∑ c, (w c).toReal * G c xy } := fun μ => by
      unfold distAdv; congr 1; ext v; constructor
      · rintro ⟨π, hπ, rfl⟩
        refine ⟨restrictPublicCoin π ((hcost_iff π).mp hπ), ?_⟩
        unfold PublicCoin.advDist
        exact Finset.sum_congr rfl fun xy _ => by
          rw [advAt_eq_sum_subtype π ((hcost_iff π).mp hπ) f xy.1 xy.2]
      · rintro ⟨w, rfl⟩
        refine ⟨embedPublicCoin w, (hcost_iff _).mpr (fun _ hp => embedPublicCoin_support w hp), ?_⟩
        unfold PublicCoin.advDist
        exact Finset.sum_congr rfl fun xy _ => by rw [advAt_embedPublicCoin w f xy.1 xy.2]
    rw [hLHS, minmax_farkas G]; congr 1; ext u; simp only [Set.mem_ofPred_eq, hRHS]
  · have hemp_adv : worstCaseAdv C f = 0 := by
      unfold worstCaseAdv
      have hemp : { v : ℝ | ∃ π : PublicCoin X Y Bool, π.HasCost C ∧
          ∀ x y, v ≤ π.advAt f x y } = ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨π, hπ, _⟩; obtain ⟨p, hp⟩ := π.support_nonempty
        linarith [hπ p hp, (Nat.cast_nonneg p.depth : (0 : ℝ) ≤ p.depth)]
      rw [hemp, Real.sSup_empty]
    have hemp_dist : ∀ μ : PMF (X × Y), distAdv μ C f = 0 := fun μ => by
      unfold distAdv
      have hemp : { v : ℝ | ∃ π : PublicCoin X Y Bool, π.HasCost C ∧
          v = π.advDist μ f } = ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨π, hπ, _⟩; obtain ⟨p, hp⟩ := π.support_nonempty
        linarith [hπ p hp, (Nat.cast_nonneg p.depth : (0 : ℝ) ≤ p.depth)]
      rw [hemp, Real.sSup_empty]
    have hset : { u : ℝ | ∃ μ : PMF (X × Y), u = distAdv μ C f } = {0} := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hemp_dist]
      obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨y₀⟩ := ‹Nonempty Y›
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨PMF.pure (x₀, y₀), h⟩⟩
    rw [hemp_adv, hset, csInf_singleton]

/-- **Yao's min-max principle for success probability**:
`worstCaseSuc C f = sInf { u | ∃ μ, u = distSuc μ C f }`. -/
theorem yao_suc {X Y Z : Type*} [Fintype X] [Fintype Y] [Finite Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z] (C : ℝ) (f : X → Y → Z) :
    worstCaseSuc C f = sInf { u : ℝ | ∃ μ : PMF (X × Y), u = distSuc μ C f } := by
  classical
  by_cases hC : 0 ≤ C
  · let d := ⌊C⌋₊
    have := finite_protoDepthLe X Y Z d
    have := Fintype.ofFinite { p : Protocol X Y Z // p.depth ≤ d }
    obtain ⟨z₀⟩ := ‹Nonempty Z›
    have : Nonempty { p : Protocol X Y Z // p.depth ≤ d } := ⟨⟨Protocol.output z₀, by simp⟩⟩
    have hcost_iff : ∀ π : PublicCoin X Y Z,
        π.HasCost C ↔ ∀ p ∈ π.support, p.depth ≤ d := fun π =>
      ⟨fun h p hp => (Nat.le_floor_iff hC).mpr (h p hp),
       fun h p hp => (Nat.le_floor_iff hC).mp (h p hp)⟩
    let G : { p : Protocol X Y Z // p.depth ≤ d } → X × Y → ℝ :=
      fun c xy => if f xy.1 xy.2 = c.1.run xy.1 xy.2 then 1 else 0
    have hLHS : worstCaseSuc C f = sSup { v : ℝ | ∃ w : PMF { p : Protocol X Y Z // p.depth ≤ d },
        ∀ xy : X × Y, v ≤ ∑ c, (w c).toReal * G c xy } := by
      unfold worstCaseSuc; congr 1; ext v; constructor
      · rintro ⟨π, hπ, hv⟩
        refine ⟨restrictPublicCoin π ((hcost_iff π).mp hπ), fun ⟨x, y⟩ => ?_⟩
        rw [← successAt_eq_sum_subtype π ((hcost_iff π).mp hπ) f x y]; exact hv x y
      · rintro ⟨w, hv⟩
        refine ⟨embedPublicCoin w, (hcost_iff _).mpr (fun _ hp => embedPublicCoin_support w hp),
          fun x y => ?_⟩
        rw [successAt_embedPublicCoin w f x y]; exact hv (x, y)
    have hRHS : ∀ μ : PMF (X × Y), distSuc μ C f =
        sSup { v : ℝ | ∃ w : PMF { p : Protocol X Y Z // p.depth ≤ d },
          v = ∑ xy : X × Y, (μ xy).toReal * ∑ c, (w c).toReal * G c xy } := fun μ => by
      unfold distSuc; congr 1; ext v; constructor
      · rintro ⟨π, hπ, rfl⟩
        refine ⟨restrictPublicCoin π ((hcost_iff π).mp hπ), ?_⟩
        unfold PublicCoin.successDist
        exact Finset.sum_congr rfl fun xy _ => by
          rw [successAt_eq_sum_subtype π ((hcost_iff π).mp hπ) f xy.1 xy.2]
      · rintro ⟨w, rfl⟩
        refine ⟨embedPublicCoin w, (hcost_iff _).mpr (fun _ hp => embedPublicCoin_support w hp), ?_⟩
        unfold PublicCoin.successDist
        exact Finset.sum_congr rfl fun xy _ => by rw [successAt_embedPublicCoin w f xy.1 xy.2]
    rw [hLHS, minmax_farkas G]; congr 1; ext u; simp only [Set.mem_ofPred_eq, hRHS]
  · have hemp_suc : worstCaseSuc C f = 0 := by
      unfold worstCaseSuc
      have hemp : { v : ℝ | ∃ π : PublicCoin X Y Z, π.HasCost C ∧
          ∀ x y, v ≤ π.successAt f x y } = ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨π, hπ, _⟩; obtain ⟨p, hp⟩ := π.support_nonempty
        linarith [hπ p hp, (Nat.cast_nonneg p.depth : (0 : ℝ) ≤ p.depth)]
      rw [hemp, Real.sSup_empty]
    have hemp_dist : ∀ μ : PMF (X × Y), distSuc μ C f = 0 := fun μ => by
      unfold distSuc
      have hemp : { v : ℝ | ∃ π : PublicCoin X Y Z, π.HasCost C ∧
          v = π.successDist μ f } = ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨π, hπ, _⟩; obtain ⟨p, hp⟩ := π.support_nonempty
        linarith [hπ p hp, (Nat.cast_nonneg p.depth : (0 : ℝ) ≤ p.depth)]
      rw [hemp, Real.sSup_empty]
    have hset : { u : ℝ | ∃ μ : PMF (X × Y), u = distSuc μ C f } = {0} := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hemp_dist]
      obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨y₀⟩ := ‹Nonempty Y›
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨PMF.pure (x₀, y₀), h⟩⟩
    rw [hemp_suc, hset, csInf_singleton]

/-- **Yao's min-max principle for bounded-round Boolean advantage**:
`worstCaseAdvRounds r C f = sInf { u | ∃ μ, u = distAdvRounds r μ C f }`. -/
theorem yao_advRounds {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (r : ℕ) (C : ℝ) (f : X → Y → Bool) :
    worstCaseAdvRounds r C f = sInf { u : ℝ | ∃ μ : PMF (X × Y), u = distAdvRounds r μ C f } := by
  classical
  by_cases hC : 0 ≤ C
  · let d := ⌊C⌋₊
    have := finite_protoDepthRoundsLe X Y Bool d r
    have := Fintype.ofFinite { p : Protocol X Y Bool // p.depth ≤ d ∧ p.rounds ≤ r }
    have : Nonempty { p : Protocol X Y Bool // p.depth ≤ d ∧ p.rounds ≤ r } :=
      ⟨⟨Protocol.output false, by simp, by simp⟩⟩
    have hcost_iff : ∀ π : PublicCoin X Y Bool,
        π.HasCostRounds C r ↔ ∀ p ∈ π.support, p.depth ≤ d ∧ p.rounds ≤ r := fun π =>
      ⟨fun ⟨hc, hr⟩ p hp => ⟨(Nat.le_floor_iff hC).mpr (hc p hp), hr p hp⟩,
       fun h => ⟨fun p hp => (Nat.le_floor_iff hC).mp (h p hp).1, fun p hp => (h p hp).2⟩⟩
    let G : { p : Protocol X Y Bool // p.depth ≤ d ∧ p.rounds ≤ r } → X × Y → ℝ :=
      fun c xy => boolSign (xor (c.1.run xy.1 xy.2) (f xy.1 xy.2))
    have hLHS : worstCaseAdvRounds r C f =
        sSup { v : ℝ | ∃ w : PMF { p : Protocol X Y Bool // p.depth ≤ d ∧ p.rounds ≤ r },
          ∀ xy : X × Y, v ≤ ∑ c, (w c).toReal * G c xy } := by
      unfold worstCaseAdvRounds; congr 1; ext v; constructor
      · rintro ⟨π, hπ, hv⟩
        refine ⟨restrictPublicCoin π ((hcost_iff π).mp hπ), fun ⟨x, y⟩ => ?_⟩
        rw [← advAt_eq_sum_subtype π ((hcost_iff π).mp hπ) f x y]; exact hv x y
      · rintro ⟨w, hv⟩
        refine ⟨embedPublicCoin w, (hcost_iff _).mpr (fun _ hp => embedPublicCoin_support w hp),
          fun x y => ?_⟩
        rw [advAt_embedPublicCoin w f x y]; exact hv (x, y)
    have hRHS : ∀ μ : PMF (X × Y), distAdvRounds r μ C f =
        sSup { v : ℝ | ∃ w : PMF { p : Protocol X Y Bool // p.depth ≤ d ∧ p.rounds ≤ r },
          v = ∑ xy : X × Y, (μ xy).toReal * ∑ c, (w c).toReal * G c xy } := fun μ => by
      unfold distAdvRounds; congr 1; ext v; constructor
      · rintro ⟨π, hπ, rfl⟩
        refine ⟨restrictPublicCoin π ((hcost_iff π).mp hπ), ?_⟩
        unfold PublicCoin.advDist
        exact Finset.sum_congr rfl fun xy _ => by
          rw [advAt_eq_sum_subtype π ((hcost_iff π).mp hπ) f xy.1 xy.2]
      · rintro ⟨w, rfl⟩
        refine ⟨embedPublicCoin w, (hcost_iff _).mpr (fun _ hp => embedPublicCoin_support w hp), ?_⟩
        unfold PublicCoin.advDist
        exact Finset.sum_congr rfl fun xy _ => by rw [advAt_embedPublicCoin w f xy.1 xy.2]
    rw [hLHS, minmax_farkas G]; congr 1; ext u; simp only [Set.mem_ofPred_eq, hRHS]
  · have hemp_adv : worstCaseAdvRounds r C f = 0 := by
      unfold worstCaseAdvRounds
      have hemp : { v : ℝ | ∃ π : PublicCoin X Y Bool, π.HasCostRounds C r ∧
          ∀ x y, v ≤ π.advAt f x y } = ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨π, ⟨hπ, _⟩, _⟩; obtain ⟨p, hp⟩ := π.support_nonempty
        linarith [hπ p hp, (Nat.cast_nonneg p.depth : (0 : ℝ) ≤ p.depth)]
      rw [hemp, Real.sSup_empty]
    have hemp_dist : ∀ μ : PMF (X × Y), distAdvRounds r μ C f = 0 := fun μ => by
      unfold distAdvRounds
      have hemp : { v : ℝ | ∃ π : PublicCoin X Y Bool, π.HasCostRounds C r ∧
          v = π.advDist μ f } = ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨π, ⟨hπ, _⟩, _⟩; obtain ⟨p, hp⟩ := π.support_nonempty
        linarith [hπ p hp, (Nat.cast_nonneg p.depth : (0 : ℝ) ≤ p.depth)]
      rw [hemp, Real.sSup_empty]
    have hset : { u : ℝ | ∃ μ : PMF (X × Y), u = distAdvRounds r μ C f } = {0} := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hemp_dist]
      obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨y₀⟩ := ‹Nonempty Y›
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨PMF.pure (x₀, y₀), h⟩⟩
    rw [hemp_adv, hset, csInf_singleton]

/-- **Yao's min-max principle for bounded-round success probability**:
`worstCaseSucRounds r C f = sInf { u | ∃ μ, u = distSucRounds r μ C f }`. -/
theorem yao_sucRounds {X Y Z : Type*} [Fintype X] [Fintype Y] [Finite Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z] (r : ℕ) (C : ℝ) (f : X → Y → Z) :
    worstCaseSucRounds r C f =
      sInf { u : ℝ | ∃ μ : PMF (X × Y), u = distSucRounds r μ C f } := by
  classical
  by_cases hC : 0 ≤ C
  · let d := ⌊C⌋₊
    have := finite_protoDepthRoundsLe X Y Z d r
    have := Fintype.ofFinite { p : Protocol X Y Z // p.depth ≤ d ∧ p.rounds ≤ r }
    obtain ⟨z₀⟩ := ‹Nonempty Z›
    have : Nonempty { p : Protocol X Y Z // p.depth ≤ d ∧ p.rounds ≤ r } :=
      ⟨⟨Protocol.output z₀, by simp, by simp⟩⟩
    have hcost_iff : ∀ π : PublicCoin X Y Z,
        π.HasCostRounds C r ↔ ∀ p ∈ π.support, p.depth ≤ d ∧ p.rounds ≤ r := fun π =>
      ⟨fun ⟨hc, hr⟩ p hp => ⟨(Nat.le_floor_iff hC).mpr (hc p hp), hr p hp⟩,
       fun h => ⟨fun p hp => (Nat.le_floor_iff hC).mp (h p hp).1, fun p hp => (h p hp).2⟩⟩
    let G : { p : Protocol X Y Z // p.depth ≤ d ∧ p.rounds ≤ r } → X × Y → ℝ :=
      fun c xy => if f xy.1 xy.2 = c.1.run xy.1 xy.2 then 1 else 0
    have hLHS : worstCaseSucRounds r C f =
        sSup { v : ℝ | ∃ w : PMF { p : Protocol X Y Z // p.depth ≤ d ∧ p.rounds ≤ r },
          ∀ xy : X × Y, v ≤ ∑ c, (w c).toReal * G c xy } := by
      unfold worstCaseSucRounds; congr 1; ext v; constructor
      · rintro ⟨π, hπ, hv⟩
        refine ⟨restrictPublicCoin π ((hcost_iff π).mp hπ), fun ⟨x, y⟩ => ?_⟩
        rw [← successAt_eq_sum_subtype π ((hcost_iff π).mp hπ) f x y]; exact hv x y
      · rintro ⟨w, hv⟩
        refine ⟨embedPublicCoin w, (hcost_iff _).mpr (fun _ hp => embedPublicCoin_support w hp),
          fun x y => ?_⟩
        rw [successAt_embedPublicCoin w f x y]; exact hv (x, y)
    have hRHS : ∀ μ : PMF (X × Y), distSucRounds r μ C f =
        sSup { v : ℝ | ∃ w : PMF { p : Protocol X Y Z // p.depth ≤ d ∧ p.rounds ≤ r },
          v = ∑ xy : X × Y, (μ xy).toReal * ∑ c, (w c).toReal * G c xy } := fun μ => by
      unfold distSucRounds; congr 1; ext v; constructor
      · rintro ⟨π, hπ, rfl⟩
        refine ⟨restrictPublicCoin π ((hcost_iff π).mp hπ), ?_⟩
        unfold PublicCoin.successDist
        exact Finset.sum_congr rfl fun xy _ => by
          rw [successAt_eq_sum_subtype π ((hcost_iff π).mp hπ) f xy.1 xy.2]
      · rintro ⟨w, rfl⟩
        refine ⟨embedPublicCoin w, (hcost_iff _).mpr (fun _ hp => embedPublicCoin_support w hp), ?_⟩
        unfold PublicCoin.successDist
        exact Finset.sum_congr rfl fun xy _ => by rw [successAt_embedPublicCoin w f xy.1 xy.2]
    rw [hLHS, minmax_farkas G]; congr 1; ext u; simp only [Set.mem_ofPred_eq, hRHS]
  · have hemp_suc : worstCaseSucRounds r C f = 0 := by
      unfold worstCaseSucRounds
      have hemp : { v : ℝ | ∃ π : PublicCoin X Y Z, π.HasCostRounds C r ∧
          ∀ x y, v ≤ π.successAt f x y } = ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨π, ⟨hπ, _⟩, _⟩; obtain ⟨p, hp⟩ := π.support_nonempty
        linarith [hπ p hp, (Nat.cast_nonneg p.depth : (0 : ℝ) ≤ p.depth)]
      rw [hemp, Real.sSup_empty]
    have hemp_dist : ∀ μ : PMF (X × Y), distSucRounds r μ C f = 0 := fun μ => by
      unfold distSucRounds
      have hemp : { v : ℝ | ∃ π : PublicCoin X Y Z, π.HasCostRounds C r ∧
          v = π.successDist μ f } = ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨π, ⟨hπ, _⟩, _⟩; obtain ⟨p, hp⟩ := π.support_nonempty
        linarith [hπ p hp, (Nat.cast_nonneg p.depth : (0 : ℝ) ≤ p.depth)]
      rw [hemp, Real.sSup_empty]
    have hset : { u : ℝ | ∃ μ : PMF (X × Y), u = distSucRounds r μ C f } = {0} := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hemp_dist]
      obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨y₀⟩ := ‹Nonempty Y›
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨PMF.pure (x₀, y₀), h⟩⟩
    rw [hemp_suc, hset, csInf_singleton]

end Cslib.Communication
