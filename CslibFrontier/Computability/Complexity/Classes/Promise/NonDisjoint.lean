module

public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.RP
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Complexity.Classes.Space.Basic
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Non-Disjoint Promise Problems, Hitting Set Generators, and Meta-Computational Promises

This module defines *non-disjoint promise problems* (pairs of yes-instance and no-instance sets
without a disjointness requirement), their complexity classes, reductions, monotonicity
properties, and finite-length hitting set and pseudorandomness notions on bit strings, under
standard Lean axioms.

While a classical promise problem (`Cslib.Complexity.PromiseProblem`) requires the yes- and
no-instance sets to be disjoint, dropping the disjointness requirement yields a strictly more
general framework in which:
* solvability by any total Boolean function (or bounded-error algorithm) forces disjointness;
* non-disjointness implies trivial universal reducibility via constant maps; and
* comparison problems (`E vs D`) are monotone in the yes-class and antitone in the no-class.

## Main definitions

* `CslibFrontier.Computability.Complexity.NonDisjointPromise`: a pair `(yes, no)` of instance sets
  without a
  disjointness constraint.
* `CslibFrontier.Computability.Complexity.NonDisjointPromise.SolvedBy`: total decision solvability
  on the promise.
* `CslibFrontier.Computability.Complexity.NonDisjointPromise.ManyOneReducibleBy`: many-one
  reducibility between
  non-disjoint promise problems via a class of reduction maps.
* `CslibFrontier.Computability.Complexity.NonDisjointPromiseP`, `NonDisjointPromiseBPP`,
  `NonDisjointPromiseCoRP`, `NonDisjointPromiseDTIME`, `NonDisjointPromiseCoRTIME`: uniform
  complexity classes for non-disjoint promise problems.
* `CslibFrontier.Computability.Complexity.Distinguishes`, `Fools`, `Avoids`: finite-length
  pseudorandomness and
  hitting-set avoidance predicates on bit strings.
* `CslibFrontier.Computability.Complexity.HittingSetGenerator`: a family of generators secure
  against a class of
  Boolean tests.

## Main results

* `CslibFrontier.Computability.Complexity.NonDisjointPromise.disjoint_of_solvedBy`: any solvable
  non-disjoint
  promise problem has disjoint yes- and no-sets.
* `CslibFrontier.Computability.Complexity.NonDisjointPromise.manyOneReducibleBy_of_not_disjoint`:
  any non-disjoint
  promise problem is hard for every problem under any reduction class containing constant maps.
* `CslibFrontier.Computability.Complexity.NonDisjointPromise.id_reduces_of_subset`: identity
  monotonicity with
  respect to inclusion of yes-sets and reverse inclusion of no-sets.
* `CslibFrontier.Computability.Complexity.distinguishes_of_avoids_and_prob_lt`: converting an
  avoider of a target
  distribution into a distinguisher for a generator with small rejection probability.
-/

public section

namespace CslibFrontier.Computability.Complexity

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Non-disjoint promise problems -/

/-- A non-disjoint promise problem on `α`: a pair of yes-instance and no-instance sets without
assuming disjointness. -/
@[ext]
structure NonDisjointPromise (α : Type*) where
  /-- Instances on which a solver must accept. -/
  yes : Set α
  /-- Instances on which a solver must reject. -/
  no : Set α

namespace NonDisjointPromise

variable {α β γ : Type*}

/-- The promise region `yes ∪ no`. -/
def promise (P : NonDisjointPromise α) : Set α :=
  P.yes ∪ P.no

/-- Disjointness predicate: no instance belongs to both `yes` and `no`. -/
@[expose] def IsDisjoint (P : NonDisjointPromise α) : Prop :=
  Disjoint P.yes P.no

/-- Characterization of `IsDisjoint`. -/
theorem isDisjoint_iff (P : NonDisjointPromise α) :
    P.IsDisjoint ↔ Disjoint P.yes P.no :=
  Iff.rfl

/-- A total Boolean function `f` solves `P` if it outputs `true` on `P.yes` and `false` on `P.no`.
-/
@[expose] def SolvedBy (P : NonDisjointPromise α) (f : α → Bool) : Prop :=
  (∀ x ∈ P.yes, f x = true) ∧ (∀ x ∈ P.no, f x = false)

/-- Embed a classical disjoint `Cslib.Complexity.PromiseProblem` as a `NonDisjointPromise`. -/
@[expose, simps]
def ofPromiseProblem (Q : PromiseProblem α) : NonDisjointPromise α where
  yes := Q.yes
  no := Q.no

/-- Lift a disjoint `NonDisjointPromise` to a classical `Cslib.Complexity.PromiseProblem`. -/
@[expose, simps]
def toPromiseProblem (P : NonDisjointPromise α) (h : P.IsDisjoint) : PromiseProblem α where
  yes := P.yes
  no := P.no
  disjoint := (isDisjoint_iff P).mp h

/-- Embed a decision language as a `NonDisjointPromise`. -/
@[expose, simps]
def ofSet (A : Set α) : NonDisjointPromise α where
  yes := A
  no := Aᶜ

/-- Swap the yes- and no-instance sets. -/
@[expose, simps]
def flip (P : NonDisjointPromise α) : NonDisjointPromise α where
  yes := P.no
  no := P.yes

/-- Characterization of `SolvedBy`. -/
theorem solvedBy_iff (P : NonDisjointPromise α) (f : α → Bool) :
    P.SolvedBy f ↔ (∀ x ∈ P.yes, f x = true) ∧ (∀ x ∈ P.no, f x = false) :=
  Iff.rfl

/-- Every classical `PromiseProblem` embeds as a disjoint `NonDisjointPromise`. -/
theorem isDisjoint_ofPromiseProblem (Q : PromiseProblem α) :
    (ofPromiseProblem Q).IsDisjoint :=
  Q.disjoint

/-- Every decision language embeds as a disjoint `NonDisjointPromise`. -/
theorem isDisjoint_ofSet (A : Set α) : (ofSet A).IsDisjoint :=
  disjoint_compl_right

/-- Round-trip from a classical `PromiseProblem` back via `toPromiseProblem`. -/
@[simp]
theorem toPromiseProblem_ofPromiseProblem (Q : PromiseProblem α) :
    (ofPromiseProblem Q).toPromiseProblem (isDisjoint_ofPromiseProblem Q) = Q := by
  ext <;> rfl

/-- Solvability of `ofPromiseProblem Q` agrees with `PromiseProblem.SolvedBy`. -/
theorem solvedBy_ofPromiseProblem_iff (Q : PromiseProblem α) (f : α → Bool) :
    (ofPromiseProblem Q).SolvedBy f ↔ Q.SolvedBy f :=
  Iff.rfl

/-- Solvability of a disjoint `NonDisjointPromise` agrees with its classical lift. -/
theorem solvedBy_toPromiseProblem_iff (P : NonDisjointPromise α) (h : P.IsDisjoint)
    (f : α → Bool) : (P.toPromiseProblem h).SolvedBy f ↔ P.SolvedBy f :=
  Iff.rfl

/-- If any Boolean function solves `P`, then `P` is necessarily disjoint. -/
theorem disjoint_of_solvedBy {P : NonDisjointPromise α} {f : α → Bool}
    (h : P.SolvedBy f) : P.IsDisjoint := by
  rw [isDisjoint_iff, Set.disjoint_left]
  intro x hxy hxn
  have ht := h.1 x hxy
  have hf := h.2 x hxn
  rw [ht] at hf
  exact Bool.noConfusion hf

/-- A non-disjoint promise problem admits no total Boolean solver. -/
theorem not_solvedBy_of_not_isDisjoint {P : NonDisjointPromise α} (h : ¬P.IsDisjoint)
    (f : α → Bool) : ¬P.SolvedBy f :=
  fun hf => h (disjoint_of_solvedBy hf)

/-- Solving a larger promise problem also solves any sub-promise problem. -/
theorem SolvedBy.of_subset {P Q : NonDisjointPromise α} {f : α → Bool}
    (hf : Q.SolvedBy f) (hyes : P.yes ⊆ Q.yes) (hno : P.no ⊆ Q.no) : P.SolvedBy f :=
  ⟨fun x hx => hf.1 x (hyes hx), fun x hx => hf.2 x (hno hx)⟩

/-- Negating a solver solves the flipped promise problem. -/
theorem solvedBy_flip_iff {P : NonDisjointPromise α} {f : α → Bool} :
    P.flip.SolvedBy f ↔ P.SolvedBy (fun x => !f x) := by
  simp only [solvedBy_iff, flip_yes, flip_no, Bool.not_eq_true', Bool.not_eq_false']
  exact and_comm

/-- Many-one reducibility between non-disjoint promise problems via a class of maps `R`. -/
@[expose] def ManyOneReducibleBy (R : (α → β) → Prop) (P : NonDisjointPromise α)
    (Q : NonDisjointPromise β) : Prop :=
  ∃ g : α → β, R g ∧ Set.MapsTo g P.yes Q.yes ∧ Set.MapsTo g P.no Q.no

/-- Characterization of `ManyOneReducibleBy`. -/
theorem manyOneReducibleBy_iff {R : (α → β) → Prop} {P : NonDisjointPromise α}
    {Q : NonDisjointPromise β} :
    ManyOneReducibleBy R P Q ↔
      ∃ g : α → β, R g ∧ Set.MapsTo g P.yes Q.yes ∧ Set.MapsTo g P.no Q.no :=
  Iff.rfl

/-- Pulling back a solver along a many-one reduction solves the source problem. -/
theorem SolvedBy.comp_reduction {P : NonDisjointPromise α}
    {Q : NonDisjointPromise β} {g : α → β} {f : β → Bool}
    (hyes : Set.MapsTo g P.yes Q.yes) (hno : Set.MapsTo g P.no Q.no)
    (hf : Q.SolvedBy f) : P.SolvedBy (f ∘ g) :=
  ⟨fun x hx => hf.1 (g x) (hyes hx), fun x hx => hf.2 (g x) (hno hx)⟩

/-- Monotonicity under the identity map: shrinking `yes` and `no` yields an identity reduction. -/
theorem id_reduces_of_subset {R : (α → α) → Prop} (hid : R id)
    {P Q : NonDisjointPromise α} (hyes : P.yes ⊆ Q.yes) (hno : P.no ⊆ Q.no) :
    ManyOneReducibleBy R P Q :=
  ⟨id, hid, hyes, hno⟩

/-- If `Q` is non-disjoint, every problem `P` reduces to `Q` via a constant map into
`Q.yes ∩ Q.no`. -/
theorem manyOneReducibleBy_of_not_disjoint {R : (α → β) → Prop}
    (hconst : ∀ y : β, R (fun _ => y)) {P : NonDisjointPromise α}
    {Q : NonDisjointPromise β} (hnd : ¬Q.IsDisjoint) :
    ManyOneReducibleBy R P Q := by
  rw [isDisjoint_iff, Set.not_disjoint_iff] at hnd
  obtain ⟨y, hyes, hno⟩ := hnd
  exact ⟨fun _ => y, hconst y, fun _ _ => hyes, fun _ _ => hno⟩

/-- Transitivity of many-one reducibility under composition of reduction classes. -/
theorem ManyOneReducibleBy.trans {R₁ : (α → β) → Prop} {R₂ : (β → γ) → Prop}
    {R₃ : (α → γ) → Prop} (hcomp : ∀ g₁ g₂, R₁ g₁ → R₂ g₂ → R₃ (g₂ ∘ g₁))
    {P : NonDisjointPromise α} {Q : NonDisjointPromise β} {S : NonDisjointPromise γ}
    (hPQ : ManyOneReducibleBy R₁ P Q) (hQS : ManyOneReducibleBy R₂ Q S) :
    ManyOneReducibleBy R₃ P S := by
  obtain ⟨g₁, hg₁, hy₁, hn₁⟩ := hPQ
  obtain ⟨g₂, hg₂, hy₂, hn₂⟩ := hQS
  exact ⟨g₂ ∘ g₁, hcomp g₁ g₂ hg₁ hg₂, hy₂.comp hy₁, hn₂.comp hn₁⟩

end NonDisjointPromise

/-! ### Uniform complexity classes for non-disjoint promise problems -/

/-- Polynomial-time many-one reducibility between non-disjoint promise problems. -/
@[expose] def NonDisjointPolyTimeReducible {α β : Type} (encA : α ↪ List Bool)
    (encB : β ↪ List Bool) (P : NonDisjointPromise α) (Q : NonDisjointPromise β) : Prop :=
  NonDisjointPromise.ManyOneReducibleBy (fun g => ComputableInPolyTime g encA encB) P Q

/-- Any problem reduces in polynomial time to any non-disjoint promise problem via a constant map.
-/
theorem nonDisjointPolyTimeReducible_of_not_disjoint {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {P : NonDisjointPromise α} {Q : NonDisjointPromise β}
    (hnd : ¬Q.IsDisjoint) : NonDisjointPolyTimeReducible encA encB P Q :=
  NonDisjointPromise.manyOneReducibleBy_of_not_disjoint (fun y => ComputableInPolyTime.const y) hnd

/-- Non-disjoint promise problems solvable in deterministic polynomial time. -/
@[expose] def NonDisjointPromiseP {α : Type} (enc : α ↪ List Bool) : Set (NonDisjointPromise α) :=
  {P | ∃ f : α → Bool, ComputableInPolyTime f enc encBool ∧ P.SolvedBy f}

/-- Non-disjoint promise problems solvable in deterministic time `O(t(n))`. -/
@[expose] def NonDisjointPromiseDTIME {α : Type} (enc : α ↪ List Bool) (t : ℕ → ℕ) :
    Set (NonDisjointPromise α) :=
  {P | ∃ f : α → Bool,
    (∃ S : α → ℕ, ComputableInO f enc encBool (fun a => t (enc a).length) S) ∧ P.SolvedBy f}

/-- Non-disjoint promise problems solvable in bounded-error polynomial time (`Promise-BPP`). -/
@[expose] def NonDisjointPromiseBPP {α : Type} (enc : α ↪ List Bool) : Set (NonDisjointPromise α) :=
  {P | ∃ (h : P.IsDisjoint), P.toPromiseProblem h ∈ PromiseBPP enc}

/-- Non-disjoint promise problems solvable in one-sided-error co-randomized polynomial time
(`Promise-coRP`). -/
@[expose] def NonDisjointPromiseCoRP {α : Type} (enc : α ↪ List Bool) :
    Set (NonDisjointPromise α) :=
  {P | ∃ (h : P.IsDisjoint), P.toPromiseProblem h ∈ PromiseCoRP enc}

/-- Non-disjoint promise problems solvable by a one-sided-error randomized verifier running in time
`O(t(n))`: accepts every yes-instance with probability `1` and rejects every no-instance with
probability at least `1/4` (or equivalently `1/2` after amplification). -/
@[expose] def NonDisjointPromiseCoRTIME {α : Type} (enc : α ↪ List Bool) (t : ℕ → ℕ) :
    Set (NonDisjointPromise α) :=
  {P | ∃ (r : ℕ → ℕ) (V : α × List Bool → Bool),
    (∃ S : α × List Bool → ℕ,
      ComputableInO V (encPair enc encBits) encBool (fun p => t (enc p.1).length) S) ∧
    (∀ a, r (enc a).length ≤ t (enc a).length) ∧
    (∀ a ∈ P.yes, ∀ z : BitString (r (enc a).length), V (a, List.ofFn z) = true) ∧
    (∀ a ∈ P.no, 2 ^ r (enc a).length ≤
      4 * (Finset.univ.filter fun z : BitString (r (enc a).length) =>
        V (a, List.ofFn z) = false).card)}

/-- Every problem in `NonDisjointPromiseP` is disjoint. -/
theorem isDisjoint_of_mem_NonDisjointPromiseP {α : Type} {enc : α ↪ List Bool}
    {P : NonDisjointPromise α} (hP : P ∈ NonDisjointPromiseP enc) : P.IsDisjoint := by
  obtain ⟨f, _, hsol⟩ := hP
  exact NonDisjointPromise.disjoint_of_solvedBy hsol

/-- Every problem in `NonDisjointPromiseDTIME` is disjoint. -/
theorem isDisjoint_of_mem_NonDisjointPromiseDTIME {α : Type} {enc : α ↪ List Bool}
    {t : ℕ → ℕ} {P : NonDisjointPromise α} (hP : P ∈ NonDisjointPromiseDTIME enc t) :
    P.IsDisjoint := by
  obtain ⟨f, _, hsol⟩ := hP
  exact NonDisjointPromise.disjoint_of_solvedBy hsol

/-- Every problem in `NonDisjointPromiseCoRTIME` is disjoint. -/
theorem isDisjoint_of_mem_NonDisjointPromiseCoRTIME {α : Type} {enc : α ↪ List Bool}
    {t : ℕ → ℕ} {P : NonDisjointPromise α} (hP : P ∈ NonDisjointPromiseCoRTIME enc t) :
    P.IsDisjoint := by
  obtain ⟨r, V, _, _, hyes, hno⟩ := hP
  rw [NonDisjointPromise.isDisjoint_iff, Set.disjoint_left]
  intro a hya hna
  have hzero : (Finset.univ.filter fun z : BitString (r (enc a).length) =>
      V (a, List.ofFn z) = false).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z _
    simp [hyes a hya z]
  have hle := hno a hna
  rw [hzero, mul_zero] at hle
  exact absurd hle (Nat.not_le_of_gt (Nat.two_pow_pos _))

/-- `NonDisjointPromiseP` matches classical `PromiseP` on disjoint problems. -/
theorem mem_NonDisjointPromiseP_iff_exists_mem_PromiseP {α : Type} {enc : α ↪ List Bool}
    {P : NonDisjointPromise α} :
    P ∈ NonDisjointPromiseP enc ↔ ∃ h : P.IsDisjoint, P.toPromiseProblem h ∈ PromiseP enc := by
  constructor
  · intro hP
    have hdisj := isDisjoint_of_mem_NonDisjointPromiseP hP
    obtain ⟨f, hf, hsol⟩ := hP
    exact ⟨hdisj, (mem_PromiseP_iff).mpr ⟨f, hf, hsol⟩⟩
  · rintro ⟨hdisj, hQ⟩
    obtain ⟨f, hf, hsol⟩ := (mem_PromiseP_iff).mp hQ
    exact ⟨f, hf, hsol⟩

/-- `NonDisjointPromiseP` is closed downward under polynomial-time many-one reductions. -/
theorem mem_NonDisjointPromiseP_of_polyTimeReducible {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {P : NonDisjointPromise α} {Q : NonDisjointPromise β}
    (hred : NonDisjointPolyTimeReducible encA encB P Q)
    (hQ : Q ∈ NonDisjointPromiseP encB) : P ∈ NonDisjointPromiseP encA := by
  obtain ⟨g, hg, hyes, hno⟩ := hred
  obtain ⟨f, hf, hsol⟩ := hQ
  exact ⟨f ∘ g, hf.comp hg, hsol.comp_reduction hyes hno⟩

/-- Non-disjointness implies universal polynomial-time many-one hardness. -/
theorem nonDisjointPolyTimeReducible_of_not_isDisjoint {α β : Type}
    (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    {P : NonDisjointPromise α} {Q : NonDisjointPromise β} (hnd : ¬Q.IsDisjoint) :
    NonDisjointPolyTimeReducible encA encB P Q :=
  NonDisjointPromise.manyOneReducibleBy_of_not_disjoint
    (fun y => ComputableInPolyTime.const y) hnd

/-- Monotonicity of `NonDisjointPromiseP` with respect to promise shrinkage. -/
theorem mem_NonDisjointPromiseP_of_subset {α : Type} {enc : α ↪ List Bool}
    {P Q : NonDisjointPromise α} (hQ : Q ∈ NonDisjointPromiseP enc)
    (hyes : P.yes ⊆ Q.yes) (hno : P.no ⊆ Q.no) : P ∈ NonDisjointPromiseP enc := by
  obtain ⟨f, hf, hsol⟩ := hQ
  exact ⟨f, hf, hsol.of_subset hyes hno⟩

/-- Monotonicity of `NonDisjointPromiseDTIME` with respect to promise shrinkage. -/
theorem mem_NonDisjointPromiseDTIME_of_subset {α : Type} {enc : α ↪ List Bool} {t : ℕ → ℕ}
    {P Q : NonDisjointPromise α} (hQ : Q ∈ NonDisjointPromiseDTIME enc t)
    (hyes : P.yes ⊆ Q.yes) (hno : P.no ⊆ Q.no) : P ∈ NonDisjointPromiseDTIME enc t := by
  obtain ⟨f, hf, hsol⟩ := hQ
  exact ⟨f, hf, hsol.of_subset hyes hno⟩

/-! ### Finite-length pseudorandomness and hitting set generators -/

/-- Uniform acceptance probability of a Boolean predicate on `BitString m`. -/
@[expose] noncomputable def acceptProb {m : ℕ} (D : BitString m → Bool) : ℝ :=
  ((Finset.univ.filter fun w : BitString m => D w = true).card : ℝ) / (2 : ℝ) ^ m

/-- Acceptance probability of a Boolean predicate on the output of `G : BitString d → BitString m`.
-/
@[expose] noncomputable def genAcceptProb {d m : ℕ} (G : BitString d → BitString m)
    (D : BitString m → Bool) : ℝ :=
  acceptProb (fun z => D (G z))

/-- `D` `ε`-distinguishes `G` from the uniform distribution on `{0, 1}^m` (one-sided sign matching
standard one-sided distinguishing advantage `Pr_z[D(G(z)) = 1] - Pr_w[D(w) = 1] ≥ ε`). -/
@[expose] def Distinguishes {d m : ℕ} (D : BitString m → Bool) (G : BitString d → BitString m)
    (ε : ℝ) : Prop :=
  ε ≤ genAcceptProb G D - acceptProb D

/-- `G` `ε`-fools `D` if `D` does not `ε`-distinguish `G` from the uniform distribution. -/
@[expose] def Fools {d m : ℕ} (G : BitString d → BitString m) (D : BitString m → Bool)
    (ε : ℝ) : Prop :=
  ¬Distinguishes D G ε

/-- `D` `ε`-avoids `G` if `D` accepts at least an `ε`-fraction of `{0, 1}^m` while rejecting every
output in the image of `G`. -/
@[expose] def Avoids {d m : ℕ} (D : BitString m → Bool) (G : BitString d → BitString m)
    (ε : ℝ) : Prop :=
  ε ≤ acceptProb D ∧ ∀ z : BitString d, D (G z) = false

/-- Unfolding formula for `acceptProb`. -/
theorem acceptProb_eq_card_div {m : ℕ} (D : BitString m → Bool) :
    acceptProb D =
      ((Finset.univ.filter fun w : BitString m => D w = true).card : ℝ) / (2 : ℝ) ^ m := by
  unfold acceptProb
  rfl

/-- Unfolding formula for `genAcceptProb`. -/
theorem genAcceptProb_eq_acceptProb {d m : ℕ} (G : BitString d → BitString m)
    (D : BitString m → Bool) :
    genAcceptProb G D = acceptProb (fun z => D (G z)) := by
  unfold genAcceptProb
  rfl

/-- Characterization of `Distinguishes`. -/
theorem distinguishes_iff {d m : ℕ} (D : BitString m → Bool) (G : BitString d → BitString m)
    (ε : ℝ) :
    Distinguishes D G ε ↔ ε ≤ genAcceptProb G D - acceptProb D := by
  unfold Distinguishes
  rfl

/-- Characterization of `Avoids`. -/
theorem avoids_iff {d m : ℕ} (D : BitString m → Bool) (G : BitString d → BitString m) (ε : ℝ) :
    Avoids D G ε ↔ ε ≤ acceptProb D ∧ ∀ z : BitString d, D (G z) = false := by
  unfold Avoids
  rfl

/-- Acceptance probability lies in `[0, 1]`. -/
theorem acceptProb_nonneg {m : ℕ} (D : BitString m → Bool) : 0 ≤ acceptProb D := by
  unfold acceptProb
  positivity

/-- Acceptance probability is at most `1`. -/
theorem acceptProb_le_one {m : ℕ} (D : BitString m → Bool) : acceptProb D ≤ 1 := by
  unfold acceptProb
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [div_le_one hpos]
  have hcard : (Finset.univ.filter fun w : BitString m => D w = true).card ≤ 2 ^ m := by
    calc (Finset.univ.filter fun w : BitString m => D w = true).card
        ≤ (Finset.univ : Finset (BitString m)).card := Finset.card_filter_le _ _
      _ = 2 ^ m := BitString.card
  exact_mod_cast hcard

/-- Complement identity for `acceptProb`. -/
theorem acceptProb_not {m : ℕ} (D : BitString m → Bool) :
    acceptProb (fun w => !D w) = 1 - acceptProb D := by
  unfold acceptProb
  have hpos : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hsplit :
      (Finset.univ.filter fun w : BitString m => (!D w) = true).card +
      (Finset.univ.filter fun w : BitString m => D w = true).card = 2 ^ m := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BitString m)))
      (p := fun w => D w = true)
    have heq : (Finset.univ.filter fun w : BitString m => (!D w) = true) =
        Finset.univ.filter fun w : BitString m => ¬(D w = true) := by
      ext w; simp
    rw [heq, add_comm]
    simpa [BitString.card] using h1
  have hsplitR :
      ((Finset.univ.filter fun w : BitString m => (!D w) = true).card : ℝ) +
      ((Finset.univ.filter fun w : BitString m => D w = true).card : ℝ) = (2 : ℝ) ^ m := by
    exact_mod_cast hsplit
  field_simp [hpos]
  linarith

/-- If `D` accepts at least `ε` of `{0, 1}^m` and accepts `G(z)` with probability at most `δ`,
then `!D` `(ε - δ)`-distinguishes `G` from uniform. -/
theorem distinguishes_not_of_acceptProb_ge_and_genAcceptProb_le {d m : ℕ}
    {D : BitString m → Bool} {G : BitString d → BitString m} {ε δ : ℝ}
    (hD : ε ≤ acceptProb D) (hG : genAcceptProb G D ≤ δ) :
    Distinguishes (fun w => !D w) G (ε - δ) := by
  unfold Distinguishes genAcceptProb at *
  rw [acceptProb_not (fun z => D (G z)), acceptProb_not D]
  linarith

/-- If `D` `ε`-avoids `G`, then `!D` `ε`-distinguishes `G` from uniform. -/
theorem distinguishes_not_of_avoids {d m : ℕ} {D : BitString m → Bool}
    {G : BitString d → BitString m} {ε : ℝ} (h : Avoids D G ε) :
    Distinguishes (fun w => !D w) G ε := by
  have h0 : genAcceptProb G D = 0 := by
    unfold genAcceptProb acceptProb
    have hemp : (Finset.univ.filter fun z : BitString d => D (G z) = true) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro z _
      simp [h.2 z]
    simp [hemp]
  have := distinguishes_not_of_acceptProb_ge_and_genAcceptProb_le h.1 (le_of_eq h0)
  simpa using this

/-- If `D` `ε`-avoids `H`, and `Pr_z[D(G(z)) = 1] ≤ ε / 2`, then `!D` `(ε / 2)`-distinguishes
`G` from uniform. -/
theorem distinguishes_of_avoids_and_prob_lt {d₁ d₂ m : ℕ} {D : BitString m → Bool}
    {H : BitString d₁ → BitString m} {G : BitString d₂ → BitString m} {ε : ℝ}
    (hH : Avoids D H ε) (hG : genAcceptProb G D ≤ ε / 2) :
    Distinguishes (fun w => !D w) G (ε / 2) := by
  have := distinguishes_not_of_acceptProb_ge_and_genAcceptProb_le hH.1 hG
  have hsub : ε - ε / 2 = ε / 2 := by ring
  rwa [hsub] at this

/-- A hitting set generator family `G_n : {0, 1}^{s(n)} → {0, 1}^n` secure against a class `𝒞` of
finite-length Boolean tests (default avoidance threshold `1/2`). -/
@[expose] def IsSecureHSG (s : ℕ → ℕ) (G : ∀ n, BitString (s n) → BitString n)
    (𝒞 : ∀ n, Set (BitString n → Bool)) : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ D ∈ 𝒞 n, ¬Avoids D (G n) (1 / 2)

/-- A non-uniform class `𝒞` solves a sequence of finite-length non-disjoint promise problems
infinitely often (`i.o. 𝒞`). -/
@[expose] def InIOSolved (P : ∀ n, NonDisjointPromise (BitString n))
    (𝒞 : ∀ n, Set (BitString n → Bool)) : Prop :=
  ∀ n₀ : ℕ, ∃ n ≥ n₀, ∃ f ∈ 𝒞 n, (P n).SolvedBy f

/-! ### Private non-vacuity and sharpness examples -/

private example :
    let P : NonDisjointPromise Bool := ⟨{true}, {true}⟩
    ¬P.IsDisjoint ∧ ∀ f : Bool → Bool, ¬P.SolvedBy f := by
  refine ⟨?_, ?_⟩
  · rw [NonDisjointPromise.isDisjoint_iff, Set.not_disjoint_iff]
    exact ⟨true, rfl, rfl⟩
  · intro f
    apply NonDisjointPromise.not_solvedBy_of_not_isDisjoint
    rw [NonDisjointPromise.isDisjoint_iff, Set.not_disjoint_iff]
    exact ⟨true, rfl, rfl⟩

private example :
    let D : BitString 1 → Bool := fun w => w 0
    let G : BitString 1 → BitString 1 := fun _ => fun _ => false
    Avoids D G (1 / 2) ∧ Distinguishes (fun w => !D w) G (1 / 2) := by
  dsimp only
  have hA : Avoids (fun w : BitString 1 => w 0)
      (fun _ : BitString 1 => fun _ => false) (1 / 2) := by
    refine ⟨?_, fun _ => rfl⟩
    unfold acceptProb
    have hcard : (Finset.univ.filter fun w : BitString 1 => w 0 = true).card = 1 := by decide
    rw [hcard]
    norm_num
  exact ⟨hA, distinguishes_not_of_avoids hA⟩

end CslibFrontier.Computability.Complexity
