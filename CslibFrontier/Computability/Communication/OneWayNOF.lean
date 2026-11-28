module

public import CslibFrontier.Computability.Communication.NOF.Discrepancy
public import CslibFrontier.Computability.RandomizedCost
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Foundations.Data.Nat.Power
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic

/-!
# One-way and two-round number-on-forehead communication protocols

This module defines deterministic and public-coin randomized one-way two-party communication
protocols (`OneWayTwoParty`, `occ`, `orccPromise`, `orcc`), deterministic and public-coin
one-way multiparty number-on-forehead (NOF) protocols (`OneWayNOF`, `occNOF`, `orccNOFPromise`,
`orccNOF`), and deterministic two-round multiparty NOF protocols (`TwoRoundNOF`, `twoRoundNOF`).

## Main definitions

* `CslibFrontier.Computability.Communication.OneWayTwoParty`: two-party one-way protocol trees
  with `occ`, `orccPromise`, and `orcc`.
* `CslibFrontier.Computability.Communication.PairwiseDistinctRows`,
  `CslibFrontier.Computability.Communication.numDistinctRows`: distinct-row count of a two-party
  communication matrix.
* `CslibFrontier.Computability.Communication.OneWayNOF`: `(k + 1)`-player one-way NOF protocols
  where players `0, …, k - 1` speak in non-decreasing order and player `k` produces the output.
* `CslibFrontier.Computability.Communication.TwoRoundNOF`: `(k + 1)`-player two-round NOF
  protocols.
* `CslibFrontier.Computability.Communication.LiftedInput`,
  `CslibFrontier.Computability.Communication.liftNOF`: `(k + 1)`-player lifted functions
  `(x₁, …, xₖ, z) ↦ f z (g (x₁, …, xₖ))`.

## Main results

* `CslibFrontier.Computability.Communication.occ_eq_clog_numDistinctRows`: exact characterization
  `occ f = Nat.clog 2 (numDistinctRows f)` for finite Alice domain and nonempty output type.
* `CslibFrontier.Computability.Communication.OneWayNOF.isCylinderIntersection_leaf_slice`:
  for fixed last-player input `z`, each leaf slice forms a `k`-player cylinder intersection.
* `CslibFrontier.Computability.Communication.occNOF_liftNOF_le_occ`,
  `CslibFrontier.Computability.Communication.orccNOFPromise_liftNOF_le`: deterministic and
  public-coin randomized lifting upper bounds.
* `CslibFrontier.Computability.Communication.one_le_occNOF_liftNOF_of_surjective`: surjective
  gadgets preserve nontriviality (`occ f ≥ 1 → occNOF (f ∘ g) ≥ 1`).
-/

public section

namespace CslibFrontier.Computability.Communication

open Finset
open Cslib (BitString RandomizedCost)
open Cslib.Communication
open Cslib.Probability


/-- A deterministic two-party one-way communication protocol from Alice (holding `x : X`) to Bob
(holding `y : Y`) with outputs in `Z`. Alice sends a binary tree of bits computed from `x`, and at
each leaf Bob computes the output from `y` and the received transcript. -/
inductive OneWayTwoParty (X Y Z : Type*) where
  /-- Alice stops sending and Bob outputs `out y`. -/
  | output (out : Y → Z)
  /-- Alice sends `send x` and continues with `ifFalse` or `ifTrue`. -/
  | alice (send : X → Bool) (ifFalse ifTrue : OneWayTwoParty X Y Z)

namespace OneWayTwoParty

variable {X Y Z : Type*}

/-- Output of a two-party one-way protocol on inputs `x` and `y`. -/
@[expose] def run : OneWayTwoParty X Y Z → X → Y → Z
  | output out, _, y => out y
  | alice send p₀ p₁, x, y => cond (send x) (p₁.run x y) (p₀.run x y)

/-- Worst-case number of bits sent by Alice (the tree depth). -/
@[expose] def depth : OneWayTwoParty X Y Z → ℕ
  | output _ => 0
  | alice _ p₀ p₁ => max p₀.depth p₁.depth + 1

/-- Number of transcript leaves of a two-party one-way protocol. -/
@[expose] def leafCount : OneWayTwoParty X Y Z → ℕ
  | output _ => 1
  | alice _ p₀ p₁ => p₀.leafCount + p₁.leafCount

/-- Leaf (transcript) reached by Alice's input `x`. -/
def leaf : (p : OneWayTwoParty X Y Z) → X → Fin p.leafCount
  | output _, _ => ⟨0, Nat.one_pos⟩
  | alice send p₀ p₁, x =>
    cond (send x) (Fin.natAdd p₀.leafCount (p₁.leaf x)) (Fin.castAdd p₁.leafCount (p₀.leaf x))

/-- Bob's output function at each leaf. -/
def leafOut : (p : OneWayTwoParty X Y Z) → Fin p.leafCount → Y → Z
  | output out => fun _ => out
  | alice _ p₀ p₁ => Fin.append p₀.leafOut p₁.leafOut

@[simp] theorem run_output (out : Y → Z) (x : X) (y : Y) :
    (output out : OneWayTwoParty X Y Z).run x y = out y := rfl

@[simp] theorem run_alice (send : X → Bool) (p₀ p₁ : OneWayTwoParty X Y Z) (x : X) (y : Y) :
    (alice send p₀ p₁).run x y = cond (send x) (p₁.run x y) (p₀.run x y) := rfl

@[simp] theorem depth_output (out : Y → Z) : (output out : OneWayTwoParty X Y Z).depth = 0 := rfl

@[simp] theorem depth_alice (send : X → Bool) (p₀ p₁ : OneWayTwoParty X Y Z) :
    (alice send p₀ p₁).depth = max p₀.depth p₁.depth + 1 := rfl

@[simp] theorem leafCount_output (out : Y → Z) :
    (output out : OneWayTwoParty X Y Z).leafCount = 1 := rfl

@[simp] theorem leafCount_alice (send : X → Bool) (p₀ p₁ : OneWayTwoParty X Y Z) :
    (alice send p₀ p₁).leafCount = p₀.leafCount + p₁.leafCount := rfl

/-- A two-party one-way protocol of depth `d` has at most `2 ^ d` leaves. -/
theorem leafCount_le_two_pow_depth (p : OneWayTwoParty X Y Z) : p.leafCount ≤ 2 ^ p.depth := by
  induction p with
  | output _ => simp
  | alice _ _ _ ih₀ ih₁ => exact Nat.add_le_two_pow_max_succ ih₀ ih₁

/-- The protocol output equals Bob's output function at the leaf reached by Alice's input. -/
theorem run_eq_leafOut_leaf (p : OneWayTwoParty X Y Z) (x : X) (y : Y) :
    p.run x y = p.leafOut (p.leaf x) y := by
  induction p with
  | output _ => rfl
  | alice send p₀ p₁ ih₀ ih₁ =>
    cases h : send x <;> simp [leaf, leafOut, h, ih₀, ih₁]

/-- Alice sends `n` bits `msg x`, and Bob computes `out (msg x) y`. -/
def sendBits : (n : ℕ) → (X → BitString n) → (BitString n → Y → Z) → OneWayTwoParty X Y Z
  | 0, _, out => output (out Fin.elim0)
  | n + 1, msg, out => alice (fun x => msg x 0)
      (sendBits n (fun x => Fin.tail (msg x)) fun m => out (Fin.cons false m))
      (sendBits n (fun x => Fin.tail (msg x)) fun m => out (Fin.cons true m))

@[simp] theorem run_sendBits (n : ℕ) (msg : X → BitString n) (out : BitString n → Y → Z)
    (x : X) (y : Y) : (sendBits n msg out).run x y = out (msg x) y := by
  induction n with
  | zero => rw [sendBits, run_output, Subsingleton.elim (msg x) Fin.elim0]
  | succ n ih =>
    simp only [sendBits, run_alice, ih]
    conv_rhs => rw [← Fin.cons_self_tail (msg x)]
    cases msg x 0 <;> rfl

/-- Sending `n` bits has depth `n`. -/
theorem depth_sendBits (n : ℕ) (msg : X → BitString n) (out : BitString n → Y → Z) :
    (sendBits n msg out).depth = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sendBits, depth_alice, ih (fun x => Fin.tail (msg x)) _, max_self]

/-- Two-party one-way protocols as a `RandomizedCost` model on `X × Y`. -/
def randomizedCost (X Y Z : Type*) : RandomizedCost (OneWayTwoParty X Y Z) (X × Y) Z where
  eval p q := p.run q.1 q.2
  cost := OneWayTwoParty.depth

end OneWayTwoParty

/-- Deterministic two-party one-way communication complexity `OCC(f)`. -/
noncomputable def occ {X Y Z : Type*} (f : X → Y → Z) : ℕ∞ :=
  ⨅ p : {p : OneWayTwoParty X Y Z // p.run = f}, (p.1.depth : ℕ∞)

/-- Public-coin randomized two-party one-way communication complexity `ORCC_ε(f)` on a promise
set `A ⊆ X × Y`. -/
noncomputable def orccPromise {X Y Z : Type*} (ε : ℝ) (f : X → Y → Z) (A : Set (X × Y)) : ℕ∞ :=
  (OneWayTwoParty.randomizedCost X Y Z).ecomplexity ε (fun q z => f q.1 q.2 = z) A

/-- Public-coin randomized two-party one-way communication complexity `ORCC_ε(f)` for a total
function. -/
noncomputable def orcc {X Y Z : Type*} (ε : ℝ) (f : X → Y → Z) : ℕ∞ :=
  orccPromise ε f Set.univ

theorem occ_le_depth {X Y Z : Type*} {f : X → Y → Z} {p : OneWayTwoParty X Y Z} (hp : p.run = f) :
    occ f ≤ p.depth :=
  ENat.iInf_subtype_natCast_le hp

theorem occ_le_iff {X Y Z : Type*} {f : X → Y → Z} {c : ℕ} :
    occ f ≤ c ↔ ∃ p : OneWayTwoParty X Y Z, p.run = f ∧ p.depth ≤ c :=
  ENat.iInf_subtype_natCast_le_natCast_iff

theorem le_occ_iff {X Y Z : Type*} {f : X → Y → Z} {k : ℕ∞} :
    k ≤ occ f ↔ ∀ p : OneWayTwoParty X Y Z, p.run = f → k ≤ p.depth :=
  ENat.le_iInf_subtype_natCast_iff

/-! ## Distinct-rows characterization -/

/-- A subset `Z ⊆ X` indexes pairwise distinct rows of the communication matrix of `f`. -/
def PairwiseDistinctRows {X Y Z : Type*} (f : X → Y → Z) (S : Finset X) : Prop :=
  ∀ z₀ ∈ S, ∀ z₁ ∈ S, z₀ ≠ z₁ → ∃ y : Y, f z₀ y ≠ f z₁ y

/-- Unfolding characterization of `PairwiseDistinctRows`. -/
theorem pairwiseDistinctRows_iff {X Y Z : Type*} {f : X → Y → Z} {S : Finset X} :
    PairwiseDistinctRows f S ↔ ∀ z₀ ∈ S, ∀ z₁ ∈ S, z₀ ≠ z₁ → ∃ y : Y, f z₀ y ≠ f z₁ y := by
  rfl

/-- The number of distinct rows of the communication matrix of `f : X → Y → Z`. -/
noncomputable def numDistinctRows {X Y Z : Type*} [Fintype X] (f : X → Y → Z) : ℕ := by
  classical
  exact #(Finset.univ.image f)

/-- A communication matrix has at most as many distinct rows as its row domain has elements. -/
theorem numDistinctRows_le_card {X Y Z : Type*} [Fintype X] (f : X → Y → Z) :
    numDistinctRows f ≤ Fintype.card X := by
  classical
  unfold numDistinctRows
  convert (Finset.card_image_le (f := f) (s := Finset.univ)).trans_eq Finset.card_univ

/-- There exists a subset `Z ⊆ X` of size `numDistinctRows f` whose rows in `M(f)` are pairwise
distinct. -/
theorem exists_pairwiseDistinctRows_card_eq {X Y Z : Type*} [Fintype X] (f : X → Y → Z) :
    ∃ S : Finset X, #S = numDistinctRows f ∧ PairwiseDistinctRows f S := by
  classical
  have hmem : ∀ r ∈ (Finset.univ.image f), ∃ x : X, f x = r := fun r hr => by
    obtain ⟨x, -, hfx⟩ := Finset.mem_image.mp hr
    exact ⟨x, hfx⟩
  choose g hg using hmem
  let S : Finset X := (Finset.univ.image f).attach.image fun r => g r.1 r.2
  have hinj : Function.Injective (fun r : {r // r ∈ Finset.univ.image f} => g r.1 r.2) := by
    intro r₁ r₂ h
    dsimp only at h
    apply Subtype.ext
    rw [← hg r₁.1 r₁.2, ← hg r₂.1 r₂.2, h]
  refine ⟨S, ?_, ?_⟩
  · simp only [S, Finset.card_image_of_injective _ hinj, Finset.card_attach, numDistinctRows]
  · intro z₀ hz₀ z₁ hz₁ hne
    obtain ⟨⟨r₀, hr₀⟩, -, rfl⟩ := Finset.mem_image.mp hz₀
    obtain ⟨⟨r₁, hr₁⟩, -, rfl⟩ := Finset.mem_image.mp hz₁
    have hneq : r₀ ≠ r₁ := fun h => hne (by subst h; rfl)
    have hfneq : f (g r₀ hr₀) ≠ f (g r₁ hr₁) := by rwa [hg r₀ hr₀, hg r₁ hr₁]
    exact Function.ne_iff.mp hfneq

/-- Every pairwise-distinct-row subset has size at most `numDistinctRows f`. -/
theorem card_le_numDistinctRows {X Y Z : Type*} [Fintype X] {f : X → Y → Z} {S : Finset X}
    (hS : PairwiseDistinctRows f S) : #S ≤ numDistinctRows f := by
  classical
  have hinj : Set.InjOn f S := by
    intro z₀ hz₀ z₁ hz₁ heq
    by_contra hne
    obtain ⟨y, hy⟩ := hS z₀ hz₀ z₁ hz₁ hne
    exact hy (congrFun heq y)
  calc #S = #(S.image f) := (Finset.card_image_of_injOn hinj).symm
    _ ≤ #(Finset.univ.image f) := Finset.card_le_card (Finset.image_subset_image (subset_univ S))
    _ = numDistinctRows f := rfl

/-- If a two-party one-way protocol computes `f`, then `numDistinctRows f ≤ p.leafCount`. -/
theorem numDistinctRows_le_leafCount {X Y Z : Type*} [Fintype X] {f : X → Y → Z}
    {p : OneWayTwoParty X Y Z} (hp : p.run = f) : numDistinctRows f ≤ p.leafCount := by
  classical
  have hsub : Finset.univ.image f ⊆ Finset.univ.image p.leafOut := by
    intro r hr
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hr
    refine Finset.mem_image.mpr ⟨p.leaf x, Finset.mem_univ _, ?_⟩
    funext y
    rw [← p.run_eq_leafOut_leaf x y, hp]
  calc numDistinctRows f = #(Finset.univ.image f) := rfl
    _ ≤ #(Finset.univ.image p.leafOut) := Finset.card_le_card hsub
    _ ≤ #(Finset.univ : Finset (Fin p.leafCount)) := Finset.card_image_le
    _ = p.leafCount := by simp

/-- Sharp characterization of `occ f`:
for any finite Alice domain `X` and nonempty output type `Z`,
`occ f = ⌈log₂ (numDistinctRows f)⌉`. -/
theorem occ_eq_clog_numDistinctRows {X Y Z : Type*} [Fintype X] [Nonempty Z] (f : X → Y → Z) :
    occ f = (Nat.clog 2 (numDistinctRows f) : ℕ∞) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [occ_le_iff]
    set d := numDistinctRows f
    set c := Nat.clog 2 d
    have hdc : d ≤ 2 ^ c := Nat.le_pow_clog Nat.one_lt_two d
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · have hXempty : IsEmpty X := by
        refine ⟨fun x => ?_⟩
        have hpos : 0 < #(Finset.univ.image f) :=
          Finset.card_pos.mpr ⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩
        exact absurd hd0 hpos.ne'
      refine ⟨OneWayTwoParty.output fun _ => Classical.arbitrary Z, ?_, ?_⟩
      · funext x; exact hXempty.elim x
      · simp
    · let rows := (Finset.univ.image f)
      have hrows_card : #rows = d := rfl
      let e : rows ≃ Fin d := rows.equivFin.trans (finCongr hrows_card)
      let encodeRow (x : X) : BitString c :=
        (BitString.equivFin c).symm ⟨(e ⟨f x, Finset.mem_image_of_mem f (mem_univ x)⟩).val,
          lt_of_lt_of_le (e _).isLt hdc⟩
      let decodeRow (m : BitString c) : Y → Z :=
        if hm : (BitString.equivFin c m).val < d then
          (e.symm ⟨(BitString.equivFin c m).val, hm⟩).1
        else
          (e.symm ⟨0, hdpos⟩).1
      refine ⟨OneWayTwoParty.sendBits c encodeRow decodeRow, funext₂ fun x y => ?_,
        (OneWayTwoParty.depth_sendBits c encodeRow decodeRow).le⟩
      rw [OneWayTwoParty.run_sendBits]
      have hval : (BitString.equivFin c (encodeRow x)).val =
          (e ⟨f x, Finset.mem_image_of_mem f (mem_univ x)⟩).val := by
        simp [encodeRow]
      simp only [decodeRow, hval, (e _).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
  · rw [le_occ_iff]
    intro p hp
    have hle : numDistinctRows f ≤ 2 ^ p.depth :=
      (numDistinctRows_le_leafCount hp).trans p.leafCount_le_two_pow_depth
    exact_mod_cast Nat.clog_le_of_le_pow hle

/-- Equivalent budget form: `occ f ≤ c` iff `numDistinctRows f ≤ 2 ^ c`. -/
theorem occ_le_iff_numDistinctRows_le {X Y Z : Type*} [Fintype X] [Nonempty Z] (f : X → Y → Z)
    (c : ℕ) :
    occ f ≤ c ↔ numDistinctRows f ≤ 2 ^ c := by
  rw [occ_eq_clog_numDistinctRows, Nat.cast_le]
  exact Nat.clog_le_iff_le_pow Nat.one_lt_two

/-- If `f : X → Y → Z` is injective (all rows distinct), then
`numDistinctRows f = Fintype.card X`. -/
theorem numDistinctRows_eq_card_of_injective {X Y Z : Type*} [Fintype X] {f : X → Y → Z}
    (hf : Function.Injective f) : numDistinctRows f = Fintype.card X := by
  classical
  unfold numDistinctRows
  convert (Finset.card_image_of_injective Finset.univ hf).trans Finset.card_univ

/-- Every function on a finite Alice domain has `occ f = 0` iff all rows are identical. -/
theorem occ_eq_zero_iff {X Y Z : Type*} [Finite X] [Nonempty Z] (f : X → Y → Z) :
    occ f = 0 ↔ ∀ x₀ x₁ y, f x₀ y = f x₁ y := by
  have := Fintype.ofFinite X
  rw [← le_zero_iff, show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, occ_le_iff_numDistinctRows_le,
    pow_zero]
  classical
  have hdef : numDistinctRows f = #(Finset.univ.image f) := by
    unfold numDistinctRows; convert rfl
  rw [hdef]
  constructor
  · intro h x₀ x₁ y
    have h0 : f x₀ ∈ Finset.univ.image f := Finset.mem_image_of_mem f (mem_univ x₀)
    have h1 : f x₁ ∈ Finset.univ.image f := Finset.mem_image_of_mem f (mem_univ x₁)
    exact congrFun (Finset.card_le_one.mp h _ h0 _ h1) y
  · intro h
    refine Finset.card_le_one.mpr fun r₀ hr₀ r₁ hr₁ => ?_
    obtain ⟨x₀, -, rfl⟩ := Finset.mem_image.mp hr₀
    obtain ⟨x₁, -, rfl⟩ := Finset.mem_image.mp hr₁
    funext y
    exact h x₀ x₁ y

/-! ## One-way and two-round NOF protocols -/

/-- A deterministic `(k + 1)`-player one-way NOF protocol with players `Fin (k + 1)`, starting from
speaker lower bound `s`: players `0, 1, …, k - 1` (`i.castSucc` for `i : Fin k`) speak in
non-decreasing order, each bit depending only on what the speaking player sees (`NOF.view`), and at
each leaf the last player `Fin.last k` outputs a value in `Z` computed from their view. -/
inductive OneWayNOF {k : ℕ} (X : Fin (k + 1) → Type*) (Z : Type*) : ℕ → Type _ where
  /-- Players `0, …, k - 1` have finished speaking, and player `Fin.last k` outputs `out`. -/
  | output {s : ℕ} (out : NOF.View X (Fin.last k) → Z) : OneWayNOF X Z s
  /-- Player `i.castSucc` (with `s ≤ i.val`) sends a bit computed from their view. -/
  | speak {s : ℕ} (i : Fin k) (hi : s ≤ i.val) (send : NOF.View X i.castSucc → Bool)
      (ifFalse ifTrue : OneWayNOF X Z i.val) : OneWayNOF X Z s

namespace OneWayNOF

variable {k : ℕ} {X : Fin (k + 1) → Type*} {Z : Type*}

/-- Output of a one-way NOF protocol on input `x`. -/
@[expose] def run : {s : ℕ} → OneWayNOF X Z s → (∀ j, X j) → Z
  | _, output out, x => out (NOF.view (Fin.last k) x)
  | _, speak i _ send p₀ p₁, x => cond (send (NOF.view i.castSucc x)) (p₁.run x) (p₀.run x)

/-- Worst-case total number of bits sent by players `0, …, k - 1`. -/
@[expose] def depth : {s : ℕ} → OneWayNOF X Z s → ℕ
  | _, output _ => 0
  | _, speak _ _ _ p₀ p₁ => max p₀.depth p₁.depth + 1

/-- Number of transcript leaves of a one-way NOF protocol. -/
@[expose] def leafCount : {s : ℕ} → OneWayNOF X Z s → ℕ
  | _, output _ => 1
  | _, speak _ _ _ p₀ p₁ => p₀.leafCount + p₁.leafCount

/-- Leaf (transcript) reached on input `x`. -/
def leaf : {s : ℕ} → (p : OneWayNOF X Z s) → (∀ j, X j) → Fin p.leafCount
  | _, output _, _ => ⟨0, Nat.one_pos⟩
  | _, speak i _ send p₀ p₁, x =>
    cond (send (NOF.view i.castSucc x))
      (Fin.natAdd p₀.leafCount (p₁.leaf x))
      (Fin.castAdd p₁.leafCount (p₀.leaf x))

/-- Output function of player `Fin.last k` at each leaf. -/
def leafOut : {s : ℕ} → (p : OneWayNOF X Z s) → Fin p.leafCount → NOF.View X (Fin.last k) → Z
  | _, output out => fun _ => out
  | _, speak _ _ _ p₀ p₁ => Fin.append p₀.leafOut p₁.leafOut

@[simp] theorem run_output {s : ℕ} (out : NOF.View X (Fin.last k) → Z) (x : ∀ j, X j) :
    (output out : OneWayNOF X Z s).run x = out (NOF.view (Fin.last k) x) := rfl

@[simp] theorem run_speak {s : ℕ} (i : Fin k) (hi : s ≤ i.val)
    (send : NOF.View X i.castSucc → Bool) (p₀ p₁ : OneWayNOF X Z i.val) (x : ∀ j, X j) :
    (speak i hi send p₀ p₁).run x =
      cond (send (NOF.view i.castSucc x)) (p₁.run x) (p₀.run x) := rfl

@[simp] theorem depth_output {s : ℕ} (out : NOF.View X (Fin.last k) → Z) :
    (output out : OneWayNOF X Z s).depth = 0 := rfl

@[simp] theorem depth_speak {s : ℕ} (i : Fin k) (hi : s ≤ i.val)
    (send : NOF.View X i.castSucc → Bool) (p₀ p₁ : OneWayNOF X Z i.val) :
    (speak i hi send p₀ p₁).depth = max p₀.depth p₁.depth + 1 := rfl

@[simp] theorem leafCount_output {s : ℕ} (out : NOF.View X (Fin.last k) → Z) :
    (output out : OneWayNOF X Z s).leafCount = 1 := rfl

@[simp] theorem leafCount_speak {s : ℕ} (i : Fin k) (hi : s ≤ i.val)
    (send : NOF.View X i.castSucc → Bool) (p₀ p₁ : OneWayNOF X Z i.val) :
    (speak i hi send p₀ p₁).leafCount = p₀.leafCount + p₁.leafCount := rfl

/-- A one-way NOF protocol of depth `d` has at most `2 ^ d` leaves. -/
theorem leafCount_le_two_pow_depth {s : ℕ} (p : OneWayNOF X Z s) : p.leafCount ≤ 2 ^ p.depth := by
  induction p with
  | output _ => simp
  | speak _ _ _ _ _ ih₀ ih₁ => exact Nat.add_le_two_pow_max_succ ih₀ ih₁

/-- Every one-way NOF protocol has at least one leaf. -/
theorem leafCount_pos {s : ℕ} (p : OneWayNOF X Z s) : 0 < p.leafCount := by
  induction p with
  | output _ => exact Nat.one_pos
  | speak _ _ _ _ _ ih₀ _ => exact Nat.add_pos_left ih₀ _

/-- The protocol output equals player `Fin.last k`'s leaf output function applied to their view. -/
theorem run_eq_leafOut_leaf {s : ℕ} (p : OneWayNOF X Z s) (x : ∀ j, X j) :
    p.run x = p.leafOut (p.leaf x) (NOF.view (Fin.last k) x) := by
  induction p with
  | output _ => rfl
  | speak i _ send p₀ p₁ ih₀ ih₁ =>
    cases h : send (NOF.view i.castSucc x) <;> simp [leaf, leafOut, h, ih₀, ih₁]

/-- Two inputs that agree on the first `k` coordinates and reach the same leaf yield the same
output, because the last player does not see their own coordinate `z`. -/
theorem run_snoc_eq_of_leaf_eq {s : ℕ} (p : OneWayNOF X Z s)
    (x : ∀ i : Fin k, X i.castSucc) (z₀ z₁ : X (Fin.last k))
    (hl : p.leaf (Fin.snoc x z₀) = p.leaf (Fin.snoc x z₁)) :
    p.run (Fin.snoc x z₀) = p.run (Fin.snoc x z₁) := by
  rw [p.run_eq_leafOut_leaf, p.run_eq_leafOut_leaf, hl]
  congr 1
  funext ⟨j, hj⟩
  obtain ⟨m, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
  simp [NOF.view, Fin.snoc_castSucc]

/-- Player `i.castSucc` sends `n` bits `msg (NOF.view i.castSucc x)`, continuing with `cont`. -/
def sendBits {s : ℕ} (i : Fin k) (hi : s ≤ i.val) :
    (n : ℕ) → (NOF.View X i.castSucc → BitString n) → (BitString n → OneWayNOF X Z i.val) →
      OneWayNOF X Z s
  | 0, _, cont =>
    match cont Fin.elim0 with
    | output out => output out
    | speak j hj send p₀ p₁ => speak j (hi.trans hj) send p₀ p₁
  | n + 1, msg, cont => speak i hi (fun v => msg v 0)
      (sendBits i le_rfl n (fun v => Fin.tail (msg v)) fun m => cont (Fin.cons false m))
      (sendBits i le_rfl n (fun v => Fin.tail (msg v)) fun m => cont (Fin.cons true m))

@[simp] theorem run_sendBits {s : ℕ} (i : Fin k) (hi : s ≤ i.val) (n : ℕ)
    (msg : NOF.View X i.castSucc → BitString n) (cont : BitString n → OneWayNOF X Z i.val)
    (x : ∀ j, X j) :
    (sendBits i hi n msg cont).run x = (cont (msg (NOF.view i.castSucc x))).run x := by
  induction n generalizing s with
  | zero =>
    rw [Subsingleton.elim (msg (NOF.view i.castSucc x)) Fin.elim0]
    simp only [sendBits]
    cases cont Fin.elim0 <;> rfl
  | succ n ih =>
    simp only [sendBits, run_speak, ih]
    conv_rhs => rw [← Fin.cons_self_tail (msg (NOF.view i.castSucc x))]
    cases msg (NOF.view i.castSucc x) 0 <;> rfl

/-- Sending `n` bits adds at most `n` to the depth. -/
theorem depth_sendBits_le {s : ℕ} (i : Fin k) (hi : s ≤ i.val) {n d : ℕ}
    {msg : NOF.View X i.castSucc → BitString n} {cont : BitString n → OneWayNOF X Z i.val}
    (h : ∀ m, (cont m).depth ≤ d) :
    (sendBits i hi n msg cont).depth ≤ n + d := by
  induction n generalizing s d with
  | zero =>
    have h0 := h Fin.elim0
    simp only [sendBits, Nat.zero_add]
    cases hc : cont Fin.elim0 with
    | output out => simp [hc] at h0 ⊢
    | speak j hj send p₀ p₁ => simp only [hc, depth_speak] at h0 ⊢; exact h0
  | succ n ih =>
    have h₀ := ih le_rfl (msg := fun v => Fin.tail (msg v))
      (cont := fun m => cont (Fin.cons false m)) fun _ => h _
    have h₁ := ih le_rfl (msg := fun v => Fin.tail (msg v))
      (cont := fun m => cont (Fin.cons true m)) fun _ => h _
    simp only [sendBits, depth_speak]
    omega

/-- Intersection of two cylinder intersections is a cylinder intersection. -/
theorem isCylinderIntersection_inter {ι : Type*} [DecidableEq ι] {Y : ι → Type*}
    {S T : Set (∀ i, Y i)} (hS : NOF.IsCylinderIntersection S) (hT : NOF.IsCylinderIntersection T) :
    NOF.IsCylinderIntersection (S ∩ T) := by
  obtain ⟨φ, rfl⟩ := NOF.isCylinderIntersection_iff.mp hS
  obtain ⟨ψ, rfl⟩ := NOF.isCylinderIntersection_iff.mp hT
  refine NOF.isCylinderIntersection_iff.mpr ⟨fun i v => φ i v && ψ i v, Set.ext fun x => ?_⟩
  simp [NOF.mem_cylinderIntersection, forall_and]

/-- **Cylinder-intersection structure of leaf slices**: for any fixed last-player input `z`, the
set of first-`k` inputs reaching a given leaf of a one-way NOF protocol forms a cylinder
intersection. -/
theorem isCylinderIntersection_leaf_slice {s : ℕ} (p : OneWayNOF X Z s) (t : Fin p.leafCount)
    (z : X (Fin.last k)) :
    NOF.IsCylinderIntersection (X := fun i : Fin k => X i.castSucc)
      {x | p.leaf (Fin.snoc x z) = t} := by
  induction p with
  | output out =>
    refine NOF.isCylinderIntersection_iff.mpr ⟨fun _ _ => true, Set.ext fun x => ?_⟩
    simp only [Set.mem_ofPred_eq, NOF.mem_cylinderIntersection, implies_true, iff_true]
    exact Subsingleton.elim (α := Fin 1) _ t
  | speak i hi send p₀ p₁ ih₀ ih₁ =>
    have hcyl (b : Bool) : NOF.IsCylinder (X := fun j : Fin k => X j.castSucc) i
        {x | send (NOF.view i.castSucc (Fin.snoc x z)) = b} := by
      intro x a
      have hupd : Fin.snoc (Function.update x i a) z =
          Function.update (Fin.snoc x z) i.castSucc a := by
        funext j
        refine Fin.lastCases ?_ (fun m => ?_) j
        · simp [Fin.snoc_last, Function.update_of_ne (Fin.castSucc_ne_last i).symm]
        · by_cases hm : m = i
          · subst hm; simp [Fin.snoc_castSucc]
          · have hne : m.castSucc ≠ i.castSucc := fun h => hm (Fin.castSucc_inj.mp h)
            simp [Fin.snoc_castSucc, hm, hne]
      simp only [Set.mem_ofPred_eq, hupd, NOF.view_update_self]
    have hcylInter (b : Bool) :
        NOF.IsCylinderIntersection (X := fun j : Fin k => X j.castSucc)
          {x | send (NOF.view i.castSucc (Fin.snoc x z)) = b} := by
      refine ⟨fun j => if j = i then {x | send (NOF.view i.castSucc (Fin.snoc x z)) = b}
        else Set.univ, fun j => ?_, Set.ext fun x => ?_⟩
      · dsimp only
        split_ifs with hji
        · subst hji; exact hcyl b
        · intro y a; simp
      · simp
    refine Fin.addCases (fun t₀ => ?_) (fun t₁ => ?_) t
    · have hset : {x : ∀ j : Fin k, X j.castSucc |
          (speak i hi send p₀ p₁).leaf (Fin.snoc x z) = Fin.castAdd p₁.leafCount t₀} =
          {x | send (NOF.view i.castSucc (Fin.snoc x z)) = false} ∩
            {x | p₀.leaf (Fin.snoc x z) = t₀} := by
        ext x
        simp only [leaf, Set.mem_ofPred_eq, Set.mem_inter_iff]
        cases h : send (NOF.view i.castSucc (Fin.snoc x z))
        · simp [Fin.castAdd_inj]
        · simp only [Bool.true_eq_false, false_and, iff_false]
          intro heq
          have hval : p₀.leafCount + (p₁.leaf (Fin.snoc x z)).val = t₀.val := by
            simpa [Fin.ext_iff] using heq
          have := t₀.isLt
          omega
      rw [hset]
      exact isCylinderIntersection_inter (hcylInter false) (ih₀ t₀)
    · have hset : {x : ∀ j : Fin k, X j.castSucc |
          (speak i hi send p₀ p₁).leaf (Fin.snoc x z) = Fin.natAdd p₀.leafCount t₁} =
          {x | send (NOF.view i.castSucc (Fin.snoc x z)) = true} ∩
            {x | p₁.leaf (Fin.snoc x z) = t₁} := by
        ext x
        simp only [leaf, Set.mem_ofPred_eq, Set.mem_inter_iff]
        cases h : send (NOF.view i.castSucc (Fin.snoc x z))
        · simp only [Bool.false_eq_true, false_and, iff_false]
          intro heq
          have hval : (p₀.leaf (Fin.snoc x z)).val = p₀.leafCount + t₁.val := by
            simpa [Fin.ext_iff] using heq
          have := (p₀.leaf (Fin.snoc x z)).isLt
          omega
        · simp [Fin.natAdd_inj]
      rw [hset]
      exact isCylinderIntersection_inter (hcylInter true) (ih₁ t₁)

/-- One-way NOF protocols as a `RandomizedCost` model. -/
def randomizedCost (X : Fin (k + 1) → Type*) (Z : Type*) :
    RandomizedCost (OneWayNOF X Z 0) (∀ i, X i) Z where
  eval p x := p.run x
  cost p := p.depth

end OneWayNOF

/-- Deterministic `(k + 1)`-player one-way NOF communication complexity `OCC^{NOF}(f)`. -/
noncomputable def occNOF {k : ℕ} {X : Fin (k + 1) → Type*} {Z : Type*} (f : (∀ i, X i) → Z) : ℕ∞ :=
  ⨅ p : {p : OneWayNOF X Z 0 // p.run = f}, (p.1.depth : ℕ∞)

/-- Public-coin randomized `(k + 1)`-player one-way NOF communication complexity `ORCC^{NOF}_ε(f)`
on a promise set `A`. -/
noncomputable def orccNOFPromise {k : ℕ} {X : Fin (k + 1) → Type*} {Z : Type*} (ε : ℝ)
    (f : (∀ i, X i) → Z) (A : Set (∀ i, X i)) : ℕ∞ :=
  (OneWayNOF.randomizedCost X Z).ecomplexity ε (fun x z => f x = z) A

/-- Public-coin randomized `(k + 1)`-player one-way NOF communication complexity `ORCC^{NOF}_ε(f)`
for a total function. -/
noncomputable def orccNOF {k : ℕ} {X : Fin (k + 1) → Type*} {Z : Type*} (ε : ℝ)
    (f : (∀ i, X i) → Z) : ℕ∞ :=
  orccNOFPromise ε f Set.univ

/-- Allowing larger error cannot increase `orccNOF`. -/
theorem orccNOF_anti {k : ℕ} {X : Fin (k + 1) → Type*} {Z : Type*} {ε ε' : ℝ} (hε : ε ≤ ε')
    (f : (∀ i, X i) → Z) :
    orccNOF ε' f ≤ orccNOF ε f :=
  RandomizedCost.ecomplexity_anti hε

/-- Upper bound on `orccNOF` from a public-coin distribution over one-way NOF protocols. -/
theorem orccNOF_le_of_errorProb_le {k : ℕ} {X : Fin (k + 1) → Type*} {Z : Type*} {ε : ℝ}
    {f : (∀ i, X i) → Z} {μ : PMF (OneWayNOF X Z 0)} {c : ℕ∞}
    (herr : ∀ x, PMF.errorProb (fun (p : OneWayNOF X Z 0) y => f y = p.run y) μ x ≤ ε)
    (hcost : PMF.maxCost OneWayNOF.depth μ ≤ c) :
    orccNOF ε f ≤ c :=
  (RandomizedCost.ecomplexity_le_maxCost fun x _ => herr x).trans hcost

theorem occNOF_le_depth {k : ℕ} {X : Fin (k + 1) → Type*} {Z : Type*} {f : (∀ i, X i) → Z}
    {p : OneWayNOF X Z 0} (hp : p.run = f) : occNOF f ≤ p.depth :=
  ENat.iInf_subtype_natCast_le hp

theorem occNOF_le_iff {k : ℕ} {X : Fin (k + 1) → Type*} {Z : Type*} {f : (∀ i, X i) → Z} {c : ℕ} :
    occNOF f ≤ c ↔ ∃ p : OneWayNOF X Z 0, p.run = f ∧ p.depth ≤ c :=
  ENat.iInf_subtype_natCast_le_natCast_iff

theorem le_occNOF_iff {k : ℕ} {X : Fin (k + 1) → Type*} {Z : Type*} {f : (∀ i, X i) → Z} {m : ℕ∞} :
    m ≤ occNOF f ↔ ∀ p : OneWayNOF X Z 0, p.run = f → m ≤ p.depth :=
  ENat.le_iInf_subtype_natCast_iff

/-- A deterministic two-round `(k + 1)`-player NOF protocol: in Round 1 players `0, 1, …, k` speak
in non-decreasing order; in Round 2 a one-way NOF protocol runs (players `0, …, k - 1` speak in
order and player `k` outputs). -/
inductive TwoRoundNOF {k : ℕ} (X : Fin (k + 1) → Type*) (Z : Type*) : ℕ → Type _ where
  /-- Round 1 finishes and Round 2 begins as a one-way NOF protocol. -/
  | roundTwo {s : ℕ} (next : OneWayNOF X Z 0) : TwoRoundNOF X Z s
  /-- In Round 1, player `i` (with `s ≤ i.val`) sends a bit computed from their view. -/
  | speak {s : ℕ} (i : Fin (k + 1)) (hi : s ≤ i.val) (send : NOF.View X i → Bool)
      (ifFalse ifTrue : TwoRoundNOF X Z i.val) : TwoRoundNOF X Z s

namespace TwoRoundNOF

variable {k : ℕ} {X : Fin (k + 1) → Type*} {Z : Type*}

/-- Output of a two-round NOF protocol on input `x`. -/
@[expose] def run : {s : ℕ} → TwoRoundNOF X Z s → (∀ j, X j) → Z
  | _, roundTwo next, x => next.run x
  | _, speak i _ send p₀ p₁, x => cond (send (NOF.view i x)) (p₁.run x) (p₀.run x)

/-- Worst-case total number of bits sent across both rounds. -/
@[expose] def depth : {s : ℕ} → TwoRoundNOF X Z s → ℕ
  | _, roundTwo next => next.depth
  | _, speak _ _ _ p₀ p₁ => max p₀.depth p₁.depth + 1

@[simp] theorem run_roundTwo {s : ℕ} (next : OneWayNOF X Z 0) (x : ∀ j, X j) :
    (roundTwo next : TwoRoundNOF X Z s).run x = next.run x := rfl

@[simp] theorem run_speak {s : ℕ} (i : Fin (k + 1)) (hi : s ≤ i.val) (send : NOF.View X i → Bool)
    (p₀ p₁ : TwoRoundNOF X Z i.val) (x : ∀ j, X j) :
    (speak i hi send p₀ p₁).run x = cond (send (NOF.view i x)) (p₁.run x) (p₀.run x) := rfl

@[simp] theorem depth_roundTwo {s : ℕ} (next : OneWayNOF X Z 0) :
    (roundTwo next : TwoRoundNOF X Z s).depth = next.depth := rfl

@[simp] theorem depth_speak {s : ℕ} (i : Fin (k + 1)) (hi : s ≤ i.val) (send : NOF.View X i → Bool)
    (p₀ p₁ : TwoRoundNOF X Z i.val) :
    (speak i hi send p₀ p₁).depth = max p₀.depth p₁.depth + 1 := rfl

/-- In Round 1, player `i` sends `n` bits `msg (NOF.view i x)`, then continues with `cont`. -/
def sendBits {s : ℕ} (i : Fin (k + 1)) (hi : s ≤ i.val) :
    (n : ℕ) → (NOF.View X i → BitString n) → (BitString n → TwoRoundNOF X Z i.val) →
      TwoRoundNOF X Z s
  | 0, _, cont =>
    match cont Fin.elim0 with
    | roundTwo next => roundTwo next
    | speak j hj send p₀ p₁ => speak j (hi.trans hj) send p₀ p₁
  | n + 1, msg, cont => speak i hi (fun v => msg v 0)
      (sendBits i le_rfl n (fun v => Fin.tail (msg v)) fun m => cont (Fin.cons false m))
      (sendBits i le_rfl n (fun v => Fin.tail (msg v)) fun m => cont (Fin.cons true m))

@[simp] theorem run_sendBits {s : ℕ} (i : Fin (k + 1)) (hi : s ≤ i.val) (n : ℕ)
    (msg : NOF.View X i → BitString n) (cont : BitString n → TwoRoundNOF X Z i.val)
    (x : ∀ j, X j) :
    (sendBits i hi n msg cont).run x = (cont (msg (NOF.view i x))).run x := by
  induction n generalizing s with
  | zero =>
    rw [Subsingleton.elim (msg (NOF.view i x)) Fin.elim0]
    simp only [sendBits]
    cases cont Fin.elim0 <;> rfl
  | succ n ih =>
    simp only [sendBits, run_speak, ih]
    conv_rhs => rw [← Fin.cons_self_tail (msg (NOF.view i x))]
    cases msg (NOF.view i x) 0 <;> rfl

/-- Sending `n` bits in Round 1 adds at most `n` to the depth. -/
theorem depth_sendBits_le {s : ℕ} (i : Fin (k + 1)) (hi : s ≤ i.val) {n d : ℕ}
    {msg : NOF.View X i → BitString n} {cont : BitString n → TwoRoundNOF X Z i.val}
    (h : ∀ m, (cont m).depth ≤ d) :
    (sendBits i hi n msg cont).depth ≤ n + d := by
  induction n generalizing s d with
  | zero =>
    have h0 := h Fin.elim0
    simp only [sendBits, Nat.zero_add]
    cases hc : cont Fin.elim0 with
    | roundTwo next => simp only [hc, depth_roundTwo] at h0 ⊢; exact h0
    | speak j hj send p₀ p₁ => simp only [hc, depth_speak] at h0 ⊢; exact h0
  | succ n ih =>
    have h₀ := ih le_rfl (msg := fun v => Fin.tail (msg v))
      (cont := fun m => cont (Fin.cons false m)) fun _ => h _
    have h₁ := ih le_rfl (msg := fun v => Fin.tail (msg v))
      (cont := fun m => cont (Fin.cons true m)) fun _ => h _
    simp only [sendBits, depth_speak]
    omega

end TwoRoundNOF

/-- Deterministic two-round `(k + 1)`-player NOF communication complexity. -/
noncomputable def twoRoundNOF {k : ℕ} {X : Fin (k + 1) → Type*} {Z : Type*} (f : (∀ i, X i) → Z) :
    ℕ∞ :=
  ⨅ p : {p : TwoRoundNOF X Z 0 // p.run = f}, (p.1.depth : ℕ∞)

theorem twoRoundNOF_le_depth {k : ℕ} {X : Fin (k + 1) → Type*} {Z : Type*} {f : (∀ i, X i) → Z}
    {p : TwoRoundNOF X Z 0} (hp : p.run = f) : twoRoundNOF f ≤ p.depth :=
  ENat.iInf_subtype_natCast_le hp

/-- Two-round NOF complexity is at most one-way NOF complexity. -/
theorem twoRoundNOF_le_occNOF {k : ℕ} {X : Fin (k + 1) → Type*} {Z : Type*} (f : (∀ i, X i) → Z) :
    twoRoundNOF f ≤ occNOF f :=
  le_occNOF_iff.mpr fun p hp => twoRoundNOF_le_depth (p := TwoRoundNOF.roundTwo p) hp

/-! ## Lifted problems and lifted functions -/

section LiftedInputs

universe u

/-- The `(k + 1)`-player input family for a lifted NOF problem: players `0, …, k - 1` hold inputs
in `A`, and player `k` (`Fin.last k`) holds an input in `B`. -/
@[expose] def LiftedInput (k : ℕ) (A B : Type u) (i : Fin (k + 1)) : Type u :=
  if i.val < k then A else B

/-- Extract the first `k` coordinates of a `LiftedInput` as a tuple `Fin k → A`. -/
def liftedFirst {k : ℕ} {A B : Type u} (x : ∀ i, LiftedInput k A B i) : Fin k → A :=
  fun i => cast (by simp [LiftedInput, i.isLt]) (x i.castSucc)

/-- Extract the last coordinate `z : B` of a `LiftedInput`. -/
def liftedLast {k : ℕ} {A B : Type u} (x : ∀ i, LiftedInput k A B i) : B :=
  cast (by simp [LiftedInput]) (x (Fin.last k))

/-- Construct a `LiftedInput` from `(x₁, …, xₖ) : Fin k → A` and `z : B`. -/
def mkLiftedInput {k : ℕ} {A B : Type u} (x : Fin k → A) (z : B) : ∀ i, LiftedInput k A B i :=
  fun i =>
    if h : i.val < k then
      cast (by simp [LiftedInput, h]) (x ⟨i.val, h⟩)
    else
      cast (by simp [LiftedInput, h]) z

@[simp] theorem liftedFirst_mkLiftedInput {k : ℕ} {A B : Type u} (x : Fin k → A) (z : B) :
    liftedFirst (mkLiftedInput x z) = x := by
  funext i
  simp [liftedFirst, mkLiftedInput, i.isLt]

@[simp] theorem liftedLast_mkLiftedInput {k : ℕ} {A B : Type u} (x : Fin k → A) (z : B) :
    liftedLast (mkLiftedInput x z) = z := by
  simp [liftedLast, mkLiftedInput]

/-- `mkLiftedInput x z` as `Fin.snoc` over `LiftedInput k A B`. -/
theorem mkLiftedInput_eq_snoc {k : ℕ} {A B : Type u} (x : Fin k → A) (z : B) :
    mkLiftedInput x z =
      Fin.snoc (α := LiftedInput k A B)
        (fun i => cast (by simp [LiftedInput, i.isLt]) (x i))
        (cast (by simp [LiftedInput]) z) := by
  funext j
  refine Fin.lastCases ?_ (fun m => ?_) j
  · simp [mkLiftedInput, Fin.snoc_last]
  · simp [mkLiftedInput, Fin.snoc_castSucc, m.isLt]

/-- For any fixed last-player input `z : B`, the set of first-`k` inputs `x : Fin k → A` reaching a
given leaf `t` of a one-way NOF protocol on `LiftedInput k A B` forms a cylinder intersection. -/
theorem OneWayNOF.isCylinderIntersection_mkLiftedInput_leaf {k : ℕ} {A B : Type u} {Z : Type*}
    (p : OneWayNOF (LiftedInput k A B) Z 0) (t : Fin p.leafCount) (z : B) :
    NOF.IsCylinderIntersection (X := fun _ : Fin k => A)
      {x : Fin k → A | p.leaf (mkLiftedInput x z) = t} := by
  let z' : LiftedInput k A B (Fin.last k) := cast (by simp [LiftedInput]) z
  have hbase := p.isCylinderIntersection_leaf_slice t z'
  obtain ⟨D, hD, hEq⟩ := hbase
  let emb : (Fin k → A) → (∀ i : Fin k, LiftedInput k A B i.castSucc) :=
    fun x i => cast (by simp [LiftedInput, i.isLt]) (x i)
  refine ⟨fun i => {x : Fin k → A | emb x ∈ D i}, fun i x a => ?_, Set.ext fun x => ?_⟩
  · have hupd : emb (Function.update x i a) =
        Function.update (emb x) i (cast (by simp [LiftedInput, i.isLt]) a) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [emb]
      · simp [emb, hj]
    simp only [Set.mem_ofPred_eq, hupd]
    exact hD i (emb x) _
  · have hmem : x ∈ {x : Fin k → A | p.leaf (mkLiftedInput x z) = t} ↔
        emb x ∈ {y : ∀ i : Fin k, LiftedInput k A B i.castSucc | p.leaf (Fin.snoc y z') = t} := by
      simp only [Set.mem_ofPred_eq, mkLiftedInput_eq_snoc]
      rfl
    rw [hmem, hEq]
    simp

/-- Extract the first `k` coordinates from player `Fin.last k`'s view. -/
def viewLastToFirst {k : ℕ} {A B : Type u} (v : NOF.View (LiftedInput k A B) (Fin.last k)) :
    Fin k → A :=
  fun i => cast (by simp [LiftedInput, i.isLt]) (v ⟨i.castSucc, Fin.castSucc_ne_last i⟩)

@[simp] theorem viewLastToFirst_view {k : ℕ} {A B : Type u} (x : ∀ i, LiftedInput k A B i) :
    viewLastToFirst (NOF.view (Fin.last k) x) = liftedFirst x := by rfl

/-- Extract the last coordinate `z : B` from player `0`'s view (when `k ≥ 1`). -/
def viewZeroToLast {k : ℕ} {A B : Type u} (hk : 0 < k)
    (v : NOF.View (LiftedInput k A B) (Fin.castSucc ⟨0, hk⟩)) : B :=
  cast (by simp [LiftedInput]) (v ⟨Fin.last k, (Fin.castSucc_ne_last ⟨0, hk⟩).symm⟩)

/-- Applying `viewZeroToLast` to player `0`'s view recovers `liftedLast`. -/
theorem viewZeroToLast_view {k : ℕ} {A B : Type u} (hk : 0 < k)
    (x : ∀ i, LiftedInput k A B i) :
    viewZeroToLast hk (NOF.view (Fin.castSucc ⟨0, hk⟩) x) = liftedLast x := by rfl

/-- Player `Fin.last k`'s view of `mkLiftedInput x z` is independent of `z`. -/
theorem view_last_mkLiftedInput {k : ℕ} {A B : Type u} (x : Fin k → A) (z₀ z₁ : B) :
    NOF.view (Fin.last k) (mkLiftedInput x z₀) = NOF.view (Fin.last k) (mkLiftedInput x z₁) := by
  funext ⟨j, hj⟩
  obtain ⟨m, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
  simp [NOF.view, mkLiftedInput, m.isLt]

/-- The lifted `(k + 1)`-player NOF function `f ∘ g^k`:
`(f ∘ g^k)(x₁, …, xₖ, z) = f(z, g(x₁, …, xₖ))`. -/
def liftNOF {k : ℕ} {A B : Type u} {C Z : Type*} (f : B → C → Z) (g : (Fin k → A) → C)
    (x : ∀ i, LiftedInput k A B i) : Z :=
  f (liftedLast x) (g (liftedFirst x))

/-- Pointwise evaluation of `liftNOF`. -/
theorem liftNOF_apply {k : ℕ} {A B : Type u} {C Z : Type*} (f : B → C → Z)
    (g : (Fin k → A) → C) (x : ∀ i, LiftedInput k A B i) :
    liftNOF f g x = f (liftedLast x) (g (liftedFirst x)) := by rfl

@[simp] theorem liftNOF_mkLiftedInput {k : ℕ} {A B : Type u} {C Z : Type*} (f : B → C → Z)
    (g : (Fin k → A) → C) (x : Fin k → A) (z : B) :
    liftNOF f g (mkLiftedInput x z) = f z (g x) := by
  simp [liftNOF]

/-- Lift a two-party one-way protocol for `f` to a `(k + 1)`-player one-way NOF protocol for
`f ∘ g` of the exact same depth (when `k ≥ 1`): player `0` sees `z` and runs Alice's side, while
player `k` sees `(x₁, …, xₖ)`, computes `g`, and runs Bob's output function. -/
def OneWayTwoParty.toOneWayNOF {k : ℕ} (hk : 0 < k) {A B : Type u} {C Z : Type*}
    (g : (Fin k → A) → C) :
    OneWayTwoParty B C Z → OneWayNOF (LiftedInput k A B) Z 0
  | .output out => .output fun v => out (g (viewLastToFirst v))
  | .alice send p₀ p₁ =>
    .speak ⟨0, hk⟩ (Nat.zero_le 0) (fun v => send (viewZeroToLast hk v))
      (p₀.toOneWayNOF hk g) (p₁.toOneWayNOF hk g)

@[simp] theorem OneWayTwoParty.run_toOneWayNOF {k : ℕ} (hk : 0 < k) {A B : Type u} {C Z : Type*}
    (g : (Fin k → A) → C) (p : OneWayTwoParty B C Z) (x : ∀ i, LiftedInput k A B i) :
    (p.toOneWayNOF hk g).run x = p.run (liftedLast x) (g (liftedFirst x)) := by
  induction p with
  | output out =>
    change out (g (viewLastToFirst (NOF.view (Fin.last k) x))) = out (g (liftedFirst x))
    rw [viewLastToFirst_view]
  | alice send p₀ p₁ ih₀ ih₁ =>
    change cond (send (viewZeroToLast hk (NOF.view (Fin.castSucc ⟨0, hk⟩) x)))
      ((p₁.toOneWayNOF hk g).run x) ((p₀.toOneWayNOF hk g).run x) = _
    rw [viewZeroToLast_view, ih₀, ih₁]
    rfl

@[simp] theorem OneWayTwoParty.depth_toOneWayNOF {k : ℕ} (hk : 0 < k) {A B : Type u} {C Z : Type*}
    (g : (Fin k → A) → C) (p : OneWayTwoParty B C Z) :
    (p.toOneWayNOF hk g).depth = p.depth := by
  induction p with
  | output _ => rfl
  | alice _ p₀ p₁ ih₀ ih₁ =>
    change max (p₀.toOneWayNOF hk g).depth (p₁.toOneWayNOF hk g).depth + 1 =
      max p₀.depth p₁.depth + 1
    rw [ih₀, ih₁]

/-- **Deterministic lifting upper bound**: for any `k ≥ 1`, any base function `f`,
and any gadget `g`, `OCC^{NOF}(f ∘ g) ≤ OCC(f)`. -/
theorem occNOF_liftNOF_le_occ {k : ℕ} (hk : 0 < k) {A B : Type u} {C Z : Type*} (f : B → C → Z)
    (g : (Fin k → A) → C) :
    occNOF (liftNOF f g) ≤ occ f := by
  refine le_occ_iff.mpr fun p hp => ?_
  refine (occNOF_le_depth (p := p.toOneWayNOF hk g) (funext fun x => ?_)).trans_eq
    (by rw [p.depth_toOneWayNOF])
  rw [p.run_toOneWayNOF, hp, liftNOF]

/-- **Randomized lifting upper bound**: for any `k ≥ 1`, error `ε`, promise set `S ⊆ B × C`, base
function `f`, and gadget `g`, `ORCC^{NOF}_ε(f ∘ g) ≤ ORCC_ε(f)`. -/
theorem orccNOFPromise_liftNOF_le {k : ℕ} (hk : 0 < k) {A B : Type u} {C Z : Type*} (ε : ℝ)
    (f : B → C → Z) (g : (Fin k → A) → C) (S : Set (B × C)) :
    orccNOFPromise ε (liftNOF f g) {x | (liftedLast x, g (liftedFirst x)) ∈ S} ≤
      orccPromise ε f S := by
  exact RandomizedCost.ecomplexity_comap_le
    (C := OneWayNOF.randomizedCost (LiftedInput k A B) Z)
    (C' := OneWayTwoParty.randomizedCost B C Z)
    (S := fun q z => f q.1 q.2 = z)
    (A := {x | (liftedLast x, g (liftedFirst x)) ∈ S})
    (B := S) (ε := ε)
    (OneWayTwoParty.toOneWayNOF hk g)
    (fun x => (liftedLast x, g (liftedFirst x)))
    (fun p x => p.run_toOneWayNOF hk g x)
    (fun p => (p.depth_toOneWayNOF hk g).le)
    (fun _ hx => hx)

/-- **Surjective-gadget 0-bit lower bound**: if `g` is surjective and `OCC(f) ≥ 1`, then
`OCC^{NOF}(f ∘ g) ≥ 1`. -/
theorem one_le_occNOF_liftNOF_of_surjective {k : ℕ} {A B : Type u} {C Z : Type*} [Finite B]
    [Nonempty Z] {f : B → C → Z} {g : (Fin k → A) → C} (hg : Function.Surjective g)
    (hf : 1 ≤ occ f) :
    1 ≤ occNOF (liftNOF f g) := by
  rw [le_occNOF_iff]
  intro p hp
  by_contra hlt
  have hd0 : p.depth = 0 := by
    have : (p.depth : ℕ∞) < (1 : ℕ) := lt_of_not_ge hlt
    exact_mod_cast Nat.lt_one_iff.mp (Nat.cast_lt.mp this)
  have hlc : p.leafCount = 1 :=
    le_antisymm (p.leafCount_le_two_pow_depth.trans (by simp [hd0])) p.leafCount_pos
  have hall : ∀ z₀ z₁ c, f z₀ c = f z₁ c := by
    intro z₀ z₁ c
    obtain ⟨x, rfl⟩ := hg c
    have hl : p.leaf (mkLiftedInput x z₀) = p.leaf (mkLiftedInput x z₁) := by
      apply Fin.ext
      have h0 := (p.leaf (mkLiftedInput x z₀)).isLt
      have h1 := (p.leaf (mkLiftedInput x z₁)).isLt
      omega
    have hrun := p.run_eq_leafOut_leaf (mkLiftedInput x z₀)
    have hrun' := p.run_eq_leafOut_leaf (mkLiftedInput x z₁)
    have hview : NOF.view (Fin.last k) (mkLiftedInput x z₀) =
        NOF.view (Fin.last k) (mkLiftedInput x z₁) := by
      funext ⟨j, hj⟩
      obtain ⟨m, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
      simp [NOF.view, mkLiftedInput, m.isLt]
    have hEq : p.run (mkLiftedInput x z₀) = p.run (mkLiftedInput x z₁) := by
      rw [hrun, hrun', hl, hview]
    simpa [hp] using hEq
  have h0 : occ f = 0 := (occ_eq_zero_iff f).mpr hall
  rw [h0] at hf
  exact absurd hf (by decide)

end LiftedInputs

end CslibFrontier.Computability.Communication
