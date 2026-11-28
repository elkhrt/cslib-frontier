/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.FiniteVariable.PebbleGame

/-!
# Pebble games with blocking

The `k`-pebble game with blocking on two `L`-structures `M` and `N` extends the classical finite-
variable `k`-pebble game (`Cslib.Logic.FO.PebbleWins`) with *blocking moves*. Each placed pebble
pair carries a mark (`PebbleMark.regular` or `PebbleMark.blocking`). A position is valid
(`PartialIsoWithBlocking`) when its regular pebbles induce a partial isomorphism between `M` and
`N` and no regular pebble pair coincides with a blocking pebble pair.

In each round from a valid position, Spoiler may either:

* make a **regular move**, placing one pebble of pair `p` in `M` (or `N`), to which Duplicator
  responds with the matching pebble in `N` (or `M`) marked `regular`, ending the round; or
* make a **blocking move**, proposing a pair `(u, v) ∈ M × N` for pebble `p`, to which Duplicator
  may either mark `(u, v)` as `regular` (ending the round) or mark `(u, v)` as `blocking` (forbid-
  ding `(u, v)` as a regular pebble while keeping the same round budget).

## Main definitions

* `CslibFrontier.Logics.FirstOrder.FiniteVariable.BlockingPebbleGame.PebbleMark`: regular vs.
  blocking pebble marks.
* `CslibFrontier.Logics.FirstOrder.FiniteVariable.BlockingPebbleGame.BlockingPos`: marked
  `k`-pebble positions, with `empty`, `place`, `remove`, `SubPos`, and `regularSet`.
* `CslibFrontier.Logics.FirstOrder.FiniteVariable.BlockingPebbleGame.PartialIsoWithBlocking`:
  validity of a blocking position on two `L`-structures.
* `CslibFrontier.Logics.FirstOrder.FiniteVariable.BlockingPebbleGame.SpoilerBlockingWins`,
  `CslibFrontier.Logics.FirstOrder.FiniteVariable.BlockingPebbleGame.DuplicatorBlockingWins`,
  `CslibFrontier.Logics.FirstOrder.FiniteVariable.BlockingPebbleGame.BlockingEquiv`: winning
  predicates and `r`-round `k`-pebble equivalence with blocking.

## Main results

* `BlockingPebbleGame.duplicatorBlockingWins_of_invariant`: invariant principle for constructing
  Duplicator winning strategies.
* `BlockingPebbleGame.DuplicatorBlockingWins.toPebbleWins`: winning the blocking `k`-pebble game
  implies winning the ordinary `k`-pebble game (`Cslib.Logic.FO.PebbleWins`).
* `BlockingPebbleGame.BlockingEquiv.realize_iff`: structures equivalent in the `r`-round
  `k`-pebble game with blocking satisfy the same `k`-variable sentences of quantifier rank at most
  `r`.
* `BlockingPebbleGame.equiv_blockingEquiv`: isomorphic `L`-structures are equivalent in the
  blocking pebble game for all `k` and `r`.
-/

public section

universe u v w w'

open FirstOrder Language Structure Cslib.Logic.FO

namespace CslibFrontier.Logics.FirstOrder.FiniteVariable.BlockingPebbleGame

/-- The mark of a placed pebble pair in the `k`-pebble game with blocking. -/
inductive PebbleMark : Type
  /-- A regular pebble pair contributing to the partial isomorphism. -/
  | regular : PebbleMark
  /-- A blocking pebble pair forbidding regular pebbles from occupying the same pair. -/
  | blocking : PebbleMark
  deriving DecidableEq

/-- A position in the `k`-pebble game with blocking on structures `M` and `N`. -/
abbrev BlockingPos (k : ℕ) (M : Type w) (N : Type w') :=
  Fin k → Option (M × N × PebbleMark)

namespace BlockingPos

variable {k : ℕ} {M : Type w} {N : Type w'}

/-- The initial empty position with no pebbles placed. -/
@[expose] def empty : BlockingPos k M N :=
  fun _ ↦ none

/-- Place pebble `p` on `(x, y)` with mark `m`. -/
@[expose] def place (P : BlockingPos k M N) (p : Fin k) (x : M) (y : N) (m : PebbleMark) :
    BlockingPos k M N :=
  Function.update P p (some (x, y, m))

/-- Remove pebble `p` from position `P`. -/
@[expose] def remove (P : BlockingPos k M N) (p : Fin k) : BlockingPos k M N :=
  Function.update P p none

/-- Subposition order: every placed pebble of `P₁` appears identically in `P₂`. -/
def SubPos (P₁ P₂ : BlockingPos k M N) : Prop :=
  ∀ i x, P₁ i = some x → P₂ i = some x

/-- Characterization of `BlockingPos.SubPos`. -/
theorem subPos_iff {P₁ P₂ : BlockingPos k M N} :
    P₁.SubPos P₂ ↔ ∀ i x, P₁ i = some x → P₂ i = some x :=
  Iff.rfl

/-- `SubPos` is preserved by placing the same marked pebble pair. -/
theorem SubPos.place {P₁ P₂ : BlockingPos k M N} (hsub : P₁.SubPos P₂) (p : Fin k)
    (x : M) (y : N) (m : PebbleMark) :
    (P₁.place p x y m).SubPos (P₂.place p x y m) := by
  intro i z hi
  by_cases hip : i = p
  · subst hip; simpa [BlockingPos.place] using hi
  · simp only [BlockingPos.place, Function.update_of_ne hip] at hi ⊢
    exact hsub i z hi

/-- The set of pebble indices currently placed as regular pebbles. -/
def regularSet (P : BlockingPos k M N) : Set (Fin k) :=
  {i | ∃ x y, P i = some (x, y, .regular)}

/-- Membership characterization for `regularSet`. -/
theorem mem_regularSet {P : BlockingPos k M N} {i : Fin k} :
    i ∈ P.regularSet ↔ ∃ x y, P i = some (x, y, .regular) :=
  Iff.rfl

/-- The empty position has no regular pebbles. -/
@[simp] theorem regularSet_empty : (empty (k := k) (M := M) (N := N)).regularSet = ∅ := by
  ext i; simp [regularSet, empty]

/-- Placing a regular pebble inserts its index into `regularSet`. -/
@[simp] theorem regularSet_place_regular (P : BlockingPos k M N) (p : Fin k) (x : M) (y : N) :
    (P.place p x y .regular).regularSet = insert p P.regularSet := by
  ext i
  by_cases hip : i = p
  · subst hip; simp [regularSet, place]
  · simp [regularSet, place, hip]

end BlockingPos

section Game

variable (L : Language.{u, v}) {M : Type w} {N : Type w'}
  [L.Structure M] [L.Structure N] {k : ℕ}

/-- A blocking position is valid when its regular pebbles induce a partial isomorphism between `M`
and `N` and no regular pebble pair coincides with a blocking pebble pair. -/
structure PartialIsoWithBlocking (P : BlockingPos k M N) : Prop where
  /-- Two regular pebbles coincide in `M` exactly when they coincide in `N`. -/
  eq_iff : ∀ {i j x₁ y₁ x₂ y₂},
    P i = some (x₁, y₁, .regular) → P j = some (x₂, y₂, .regular) →
    (x₁ = x₂ ↔ y₁ = y₂)
  /-- Regular pebbles preserve and reflect every relation symbol of `L`. -/
  relMap_iff : ∀ {l} (R : L.Relations l) (f : Fin l → Fin k)
    (x : Fin l → M) (y : Fin l → N),
    (∀ t, P (f t) = some (x t, y t, .regular)) →
    (RelMap R x ↔ RelMap R y)
  /-- No regular pebble pair coincides with a blocking pebble pair. -/
  disjoint_blocking : ∀ {i j x y},
    P i = some (x, y, .regular) → P j = some (x, y, .blocking) → False

variable {L}

/-- With no pebbles placed, the empty position is valid provided `L` has no nullary relations. -/
theorem partialIsoWithBlocking_empty [IsEmpty (L.Relations 0)] :
    PartialIsoWithBlocking L (BlockingPos.empty (k := k) (M := M) (N := N)) :=
  ⟨fun h ↦ by simp [BlockingPos.empty] at h,
   fun {l} R f _ _ hf ↦ by
     cases l with
     | zero => exact isEmptyElim R
     | succ _ => have := hf 0; simp [BlockingPos.empty] at this,
   fun h ↦ by simp [BlockingPos.empty] at h⟩

/-- `PartialIsoWithBlocking` is downward-closed under lifting pebbles. -/
theorem PartialIsoWithBlocking.of_subPos {P₁ P₂ : BlockingPos k M N} (hsub : P₁.SubPos P₂)
    (h : PartialIsoWithBlocking L P₂) : PartialIsoWithBlocking L P₁ :=
  ⟨fun hi hj ↦ h.eq_iff (hsub _ _ hi) (hsub _ _ hj),
   fun R f x y hf ↦ h.relMap_iff R f x y fun t ↦ hsub _ _ (hf t),
   fun hi hj ↦ h.disjoint_blocking (hsub _ _ hi) (hsub _ _ hj)⟩

/-- Any total assignments `a, b` agreeing with the regular pebbles of a valid blocking position
induce a `Cslib.Logic.FO.PartialIsoOn` on `P.regularSet`. -/
theorem PartialIsoWithBlocking.toPartialIsoOn {P : BlockingPos k M N}
    (h : PartialIsoWithBlocking L P) {a : Fin k → M} {b : Fin k → N}
    (hag : ∀ i x y, P i = some (x, y, .regular) → a i = x ∧ b i = y) :
    PartialIsoOn L P.regularSet a b := by
  refine ⟨fun i hi j hj ↦ ?_, fun R f hf ↦ ?_⟩
  · obtain ⟨x₁, y₁, h1⟩ := hi
    obtain ⟨x₂, y₂, h2⟩ := hj
    obtain ⟨ha1, hb1⟩ := hag i x₁ y₁ h1
    obtain ⟨ha2, hb2⟩ := hag j x₂ y₂ h2
    rw [ha1, hb1, ha2, hb2]
    exact h.eq_iff h1 h2
  · refine h.relMap_iff R f (a ∘ f) (b ∘ f) fun t ↦ ?_
    obtain ⟨x, y, ht⟩ := hf t
    obtain ⟨ha, hb⟩ := hag (f t) x y ht
    simpa [Function.comp_apply, ha, hb] using ht

variable (L) in
/-- Spoiler's winning predicate in the `r`-round `k`-pebble game with blocking from position `P`.
A regular move consumes `1` round; a blocking move marked `regular` consumes `1` round, whereas a
blocking move marked `blocking` leaves the remaining round budget unchanged. -/
inductive SpoilerBlockingWins : ℕ → BlockingPos k M N → Prop
  /-- Spoiler wins immediately if `P` is not a valid partial isomorphism with blocking. -/
  | invalid {r : ℕ} {P : BlockingPos k M N} (h : ¬ PartialIsoWithBlocking L P) :
      SpoilerBlockingWins r P
  /-- Spoiler makes a regular move in `M` on pebble `p`, winning against every reply in `N`. -/
  | regularLeft {r : ℕ} {P : BlockingPos k M N} (p : Fin k) (x : M)
      (h : ∀ y : N, SpoilerBlockingWins r (P.place p x y .regular)) :
      SpoilerBlockingWins (r + 1) P
  /-- Spoiler makes a regular move in `N` on pebble `p`, winning against every reply in `M`. -/
  | regularRight {r : ℕ} {P : BlockingPos k M N} (p : Fin k) (y : N)
      (h : ∀ x : M, SpoilerBlockingWins r (P.place p x y .regular)) :
      SpoilerBlockingWins (r + 1) P
  /-- Spoiler makes a blocking move `(p, x, y)`, winning both if Duplicator marks it `regular`
  (consuming a round) and if Duplicator marks it `blocking` (keeping the round budget). -/
  | blocking {r : ℕ} {P : BlockingPos k M N} (p : Fin k) (x : M) (y : N)
      (hreg : SpoilerBlockingWins r (P.place p x y .regular))
      (hblk : SpoilerBlockingWins (r + 1) (P.place p x y .blocking)) :
      SpoilerBlockingWins (r + 1) P

variable (L) in
/-- Duplicator wins the `r`-round `k`-pebble game with blocking from position `P`. -/
def DuplicatorBlockingWins (r : ℕ) (P : BlockingPos k M N) : Prop :=
  ¬ SpoilerBlockingWins L r P

/-- Unfolding characterization of `DuplicatorBlockingWins`. -/
theorem duplicatorBlockingWins_iff {r : ℕ} {P : BlockingPos k M N} :
    DuplicatorBlockingWins L r P ↔ ¬ SpoilerBlockingWins L r P :=
  Iff.rfl

variable (L) in
/-- `M` and `N` are equivalent in the `r`-round `k`-pebble game with blocking starting from the
empty position. -/
def BlockingEquiv (k r : ℕ) (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] : Prop :=
  DuplicatorBlockingWins L r (BlockingPos.empty (k := k) (M := M) (N := N))

/-- `SpoilerBlockingWins` is monotone in the round budget. -/
theorem SpoilerBlockingWins.mono {m n : ℕ} {P : BlockingPos k M N}
    (h : SpoilerBlockingWins L m P) (hmn : m ≤ n) : SpoilerBlockingWins L n P := by
  induction h generalizing n with
  | invalid hi => exact .invalid hi
  | regularLeft p x _ ih =>
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    exact .regularLeft p x fun y ↦ ih y (by omega)
  | regularRight p y _ ih =>
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    exact .regularRight p y fun x ↦ ih x (by omega)
  | blocking p x y _ _ ihReg ihBlk =>
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    exact .blocking p x y (ihReg (by omega)) (ihBlk (by omega))

/-- `SpoilerBlockingWins` is upward-closed under adding pebbles (`SubPos`). -/
theorem SpoilerBlockingWins.of_subPos {r : ℕ} {P₁ P₂ : BlockingPos k M N}
    (h : SpoilerBlockingWins L r P₁) (hsub : P₁.SubPos P₂) :
    SpoilerBlockingWins L r P₂ := by
  induction h generalizing P₂ with
  | invalid hi => exact .invalid fun h2 ↦ hi (h2.of_subPos hsub)
  | regularLeft p x _ ih =>
    exact .regularLeft p x fun y ↦ ih y (hsub.place p x y .regular)
  | regularRight p y _ ih =>
    exact .regularRight p y fun x ↦ ih x (hsub.place p x y .regular)
  | blocking p x y _ _ ihReg ihBlk =>
    exact .blocking p x y (ihReg (hsub.place p x y .regular))
      (ihBlk (hsub.place p x y .blocking))

/-- Lifting pebbles preserves Duplicator's winning strategy in the blocking pebble game. -/
theorem DuplicatorBlockingWins.of_subPos {r : ℕ} {P₁ P₂ : BlockingPos k M N}
    (hsub : P₁.SubPos P₂) (h : DuplicatorBlockingWins L r P₂) :
    DuplicatorBlockingWins L r P₁ :=
  fun hS ↦ h (hS.of_subPos hsub)

/-- Winning a longer blocking pebble game implies winning every shorter one. -/
theorem DuplicatorBlockingWins.mono {m n : ℕ} {P : BlockingPos k M N} (hmn : m ≤ n)
    (h : DuplicatorBlockingWins L n P) : DuplicatorBlockingWins L m P :=
  fun hS ↦ h (hS.mono hmn)

/-- Every Duplicator winning position is a valid partial isomorphism with blocking. -/
theorem DuplicatorBlockingWins.partialIso {r : ℕ} {P : BlockingPos k M N}
    (h : DuplicatorBlockingWins L r P) : PartialIsoWithBlocking L P := by
  by_contra hi
  exact h (.invalid hi)

/-- Extracting Duplicator's response to a regular move in `M`. -/
theorem DuplicatorBlockingWins.regularLeft {r : ℕ} {P : BlockingPos k M N}
    (h : DuplicatorBlockingWins L (r + 1) P) (p : Fin k) (x : M) :
    ∃ y : N, DuplicatorBlockingWins L r (P.place p x y .regular) := by
  by_contra hno
  push Not at hno
  simp only [DuplicatorBlockingWins, not_not] at hno
  exact h (.regularLeft p x hno)

/-- Extracting Duplicator's response to a regular move in `N`. -/
theorem DuplicatorBlockingWins.regularRight {r : ℕ} {P : BlockingPos k M N}
    (h : DuplicatorBlockingWins L (r + 1) P) (p : Fin k) (y : N) :
    ∃ x : M, DuplicatorBlockingWins L r (P.place p x y .regular) := by
  by_contra hno
  push Not at hno
  simp only [DuplicatorBlockingWins, not_not] at hno
  exact h (.regularRight p y hno)

/-- Extracting Duplicator's response to a blocking move `(p, x, y)`. -/
theorem DuplicatorBlockingWins.blocking {r : ℕ} {P : BlockingPos k M N}
    (h : DuplicatorBlockingWins L (r + 1) P) (p : Fin k) (x : M) (y : N) :
    DuplicatorBlockingWins L r (P.place p x y .regular) ∨
      DuplicatorBlockingWins L (r + 1) (P.place p x y .blocking) := by
  by_contra hno
  push Not at hno
  simp only [DuplicatorBlockingWins, not_not] at hno
  exact h (.blocking p x y hno.1 hno.2)

/-- Coinductive-style invariant principle for proving `DuplicatorBlockingWins`: a family `I r P`
of valid positions closed under regular moves (dropping `r + 1` to `r`) and blocking moves (either
marking `regular` and dropping to `r`, or marking `blocking` and staying at `r + 1`) certifies
Duplicator's winning strategy. -/
theorem duplicatorBlockingWins_of_invariant (I : ℕ → BlockingPos k M N → Prop)
    (hvalid : ∀ r P, I r P → PartialIsoWithBlocking L P)
    (hregL : ∀ r P, I (r + 1) P → ∀ p x, ∃ y, I r (P.place p x y .regular))
    (hregR : ∀ r P, I (r + 1) P → ∀ p y, ∃ x, I r (P.place p x y .regular))
    (hblk : ∀ r P, I (r + 1) P → ∀ p x y,
      I r (P.place p x y .regular) ∨ I (r + 1) (P.place p x y .blocking))
    {r : ℕ} {P : BlockingPos k M N} (hI : I r P) : DuplicatorBlockingWins L r P := by
  intro hS
  induction hS with
  | invalid hi => exact hi (hvalid _ _ hI)
  | regularLeft p x _ ih =>
    obtain ⟨y, hy⟩ := hregL _ _ hI p x
    exact ih y hy
  | regularRight p y _ ih =>
    obtain ⟨x, hx⟩ := hregR _ _ hI p y
    exact ih x hx
  | blocking p x y _ _ ihReg ihBlk =>
    rcases hblk _ _ hI p x y with h1 | h2
    · exact ihReg h1
    · exact ihBlk h2

/-- **Blocking game refines the ordinary pebble game.** If Duplicator wins the `r`-round
`k`-pebble game with blocking from `P`, then she wins the ordinary `r`-round `k`-pebble game
(`Cslib.Logic.FO.PebbleWins`) from any total assignments `a, b` agreeing with the regular pebbles
of `P`. -/
theorem DuplicatorBlockingWins.toPebbleWins :
    ∀ {r : ℕ} {P : BlockingPos k M N} {a : Fin k → M} {b : Fin k → N},
      DuplicatorBlockingWins L r P →
      (∀ i x y, P i = some (x, y, .regular) → a i = x ∧ b i = y) →
      PebbleWins L r P.regularSet a b
  | 0, _, _, _, h, hag => pebbleWins_zero.2 (h.partialIso.toPartialIsoOn hag)
  | r + 1, P, a, b, h, hag => by
    have hag_upd : ∀ (p : Fin k) (c : M) (d : N) (i : Fin k) (x : M) (y : N),
        (P.place p c d .regular) i = some (x, y, .regular) →
        Function.update a p c i = x ∧ Function.update b p d i = y := by
      intro p c d i x y hi
      by_cases hip : i = p
      · subst hip
        simp only [BlockingPos.place, Function.update_self, Option.some.injEq,
          Prod.mk.injEq] at hi
        simp [hi.1, hi.2.1]
      · simp only [BlockingPos.place, Function.update_of_ne hip] at hi ⊢
        exact hag i x y hi
    refine pebbleWins_succ.2 ⟨h.partialIso.toPartialIsoOn hag, fun p c ↦ ?_, fun p d ↦ ?_⟩
    · obtain ⟨d, hd⟩ := h.regularLeft p c
      exact ⟨d, BlockingPos.regularSet_place_regular P p c d ▸ hd.toPebbleWins (hag_upd p c d)⟩
    · obtain ⟨c, hc⟩ := h.regularRight p d
      exact ⟨c, BlockingPos.regularSet_place_regular P p c d ▸ hc.toPebbleWins (hag_upd p c d)⟩

/-- Structures equivalent in the `r`-round `k`-pebble game with blocking satisfy the same
`k`-variable sentences of quantifier rank at most `r`. -/
theorem BlockingEquiv.realize_iff {k r : ℕ}
    (h : BlockingEquiv L k r M N) {φ : Cslib.Logic.FO.FiniteVariable.Formula L k}
    (hr : φ.quantifierRank ≤ r) (hfv : φ.freeVars = ∅) (a : Fin k → M) (b : Fin k → N) :
    φ.Realize a ↔ φ.Realize b := by
  have hpw : PebbleWins L r ∅ a b := by
    have h1 := h.toPebbleWins (a := a) (b := b) (fun _ _ _ hp ↦ by simp [BlockingPos.empty] at hp)
    simpa [BlockingPos.regularSet_empty] using h1
  exact hpw.realize_iff hr (by simp [hfv])

/-- An isomorphism `e : M ≃[L] N` certifies Duplicator's winning strategy in the `r`-round
`k`-pebble game with blocking from every position compatible with `e`. -/
theorem equiv_duplicatorBlockingWins (e : M ≃[L] N) {r : ℕ} {P : BlockingPos k M N}
    (hreg : ∀ i x y, P i = some (x, y, .regular) → e x = y)
    (hblk : ∀ i x y, P i = some (x, y, .blocking) → e x ≠ y) :
    DuplicatorBlockingWins L r P := by
  refine duplicatorBlockingWins_of_invariant
    (fun _ Q ↦ (∀ i x y, Q i = some (x, y, .regular) → e x = y) ∧
               (∀ i x y, Q i = some (x, y, .blocking) → e x ≠ y))
    ?_ ?_ ?_ ?_ ⟨hreg, hblk⟩
  · rintro _ Q ⟨hR, hB⟩
    refine ⟨fun {i j x₁ y₁ x₂ y₂} h1 h2 ↦ ?_, fun R f x y hf ↦ ?_, fun h1 h2 ↦ ?_⟩
    · rw [← hR _ _ _ h1, ← hR _ _ _ h2, e.injective.eq_iff]
    · have hy : y = e ∘ x := funext fun t ↦ (hR _ _ _ (hf t)).symm
      rw [hy, e.map_rel]
    · exact hB _ _ _ h2 (hR _ _ _ h1)
  · rintro _ Q ⟨hR, hB⟩ p x
    refine ⟨e x, fun i u v hi ↦ ?_, fun i u v hi ↦ ?_⟩
    · by_cases hip : i = p
      · subst hip
        simp only [BlockingPos.place, Function.update_self, Option.some.injEq,
          Prod.mk.injEq] at hi
        rw [← hi.1, ← hi.2.1]
      · simp only [BlockingPos.place, Function.update_of_ne hip] at hi
        exact hR i u v hi
    · by_cases hip : i = p
      · subst hip; simp [BlockingPos.place] at hi
      · simp only [BlockingPos.place, Function.update_of_ne hip] at hi
        exact hB i u v hi
  · rintro _ Q ⟨hR, hB⟩ p y
    refine ⟨e.symm y, fun i u v hi ↦ ?_, fun i u v hi ↦ ?_⟩
    · by_cases hip : i = p
      · subst hip
        simp only [BlockingPos.place, Function.update_self, Option.some.injEq,
          Prod.mk.injEq] at hi
        rw [← hi.1, ← hi.2.1, e.apply_symm_apply]
      · simp only [BlockingPos.place, Function.update_of_ne hip] at hi
        exact hR i u v hi
    · by_cases hip : i = p
      · subst hip; simp [BlockingPos.place] at hi
      · simp only [BlockingPos.place, Function.update_of_ne hip] at hi
        exact hB i u v hi
  · rintro _ Q ⟨hR, hB⟩ p x y
    by_cases he : e x = y
    · left
      refine ⟨fun i u v hi ↦ ?_, fun i u v hi ↦ ?_⟩
      · by_cases hip : i = p
        · subst hip
          simp only [BlockingPos.place, Function.update_self, Option.some.injEq,
            Prod.mk.injEq] at hi
          rw [← hi.1, ← hi.2.1, he]
        · simp only [BlockingPos.place, Function.update_of_ne hip] at hi
          exact hR i u v hi
      · by_cases hip : i = p
        · subst hip; simp [BlockingPos.place] at hi
        · simp only [BlockingPos.place, Function.update_of_ne hip] at hi
          exact hB i u v hi
    · right
      refine ⟨fun i u v hi ↦ ?_, fun i u v hi ↦ ?_⟩
      · by_cases hip : i = p
        · subst hip; simp [BlockingPos.place] at hi
        · simp only [BlockingPos.place, Function.update_of_ne hip] at hi
          exact hR i u v hi
      · by_cases hip : i = p
        · subst hip
          simp only [BlockingPos.place, Function.update_self, Option.some.injEq,
            Prod.mk.injEq] at hi
          rw [← hi.1, ← hi.2.1]; exact he
        · simp only [BlockingPos.place, Function.update_of_ne hip] at hi
          exact hB i u v hi

/-- Isomorphic `L`-structures are equivalent in the `r`-round `k`-pebble game with blocking. -/
theorem equiv_blockingEquiv (e : M ≃[L] N) (k r : ℕ) : BlockingEquiv L k r M N :=
  equiv_duplicatorBlockingWins e
    (fun _ _ _ h ↦ by simp [BlockingPos.empty] at h)
    (fun _ _ _ h ↦ by simp [BlockingPos.empty] at h)

/-- Reflexivity of `BlockingEquiv`. -/
theorem BlockingEquiv.refl (k r : ℕ) (M : Type w) [L.Structure M] : BlockingEquiv L k r M M :=
  equiv_blockingEquiv (FirstOrder.Language.Equiv.refl L M) k r

end Game

end CslibFrontier.Logics.FirstOrder.FiniteVariable.BlockingPebbleGame
