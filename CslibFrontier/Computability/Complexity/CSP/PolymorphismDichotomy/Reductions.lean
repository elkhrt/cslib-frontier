/-
Copyright (c) 2026 Cslib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.CSP.PolymorphismDichotomy.Identities
public import CslibFrontier.Computability.Complexity.Problems.CSP.Basic
public import CslibFrontier.Computability.Complexity.FineGrained.CountingFiniteCSP
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.PolyTime.CSP.DistinctVars
import CslibFrontier.Computability.PolyTime.CSP.Gadget
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.List.Enum
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Relation

/-!
# Finite-Domain CSPs, Native Polytime Equality Elimination, and pp-Reductions

This module develops the computational-complexity layer of the algebraic CSP framework in native
multi-tape polynomial time (`Cslib.Complexity.PolyTimeReducible`, `Cslib.Complexity.NP`):

* `FiniteCSPSAT`: exact-arity satisfiability for any fixed finite-domain constraint language
  `(arity, sem)` over a finite domain `D` and finite relation alphabet `Rel`, matching Boolean
  `CSPSAT` definitionally when `D = Bool`, together with unconditional native `NP` membership
  (`FiniteCSPSAT.mem_NP`).
* Native polynomial-time equality elimination (`elimEqualities`): contracts a finite list of
  variable equalities via dense indexing and an iterative equivalence-class merge table certified
  by `ComputableInPolyTime.foldl'`.
* Concrete syntactic pp-gadgets with equality (`PPEqGadget`) and equivalence with semantic
  pp-definability (`ppDefinable_iff_nonempty_ppEqGadget`).
* Native polynomial-time reductions preserved by arbitrary `d`-dimensional pp-interpretations
  (`polyTimeReducible_of_ppInterpretation`), by pp-definitions (`polyTimeReducible_of_ppDefinable`),
  and by polymorphism inclusion `Pol(Γ₂) ≤ Pol(Γ₁)` (`polyTimeReducible_of_pol_le`).

## Main definitions

* `Cslib.Complexity.CSP.langRelation`, `Cslib.Complexity.CSP.langRelFamily`,
  `Cslib.Complexity.CSP.FiniteCSPSAT`.
* `Cslib.Complexity.CSP.elimEqualities`: polynomial-time variable-equality elimination.
* `Cslib.Complexity.CSP.PPEqGadget`: syntactic primitive-positive gadget with equality atoms.

## Main results

* `Cslib.Complexity.CSP.FiniteCSPSAT.mem_NP`: every fixed finite-domain CSP is in native `NP`.
* `Cslib.Complexity.CSP.satisfiable_elimEqualities_iff`,
  `Cslib.Complexity.CSP.computableInPolyTime_elimEqualities`: semantic soundness, completeness,
  and native polynomial-time computability of equality elimination.
* `Cslib.Complexity.CSP.polyTimeReducible_of_ppInterpretation`,
  `Cslib.Complexity.CSP.polyTimeReducible_of_ppDefinable`,
  `Cslib.Complexity.CSP.polyTimeReducible_of_pol_le`: native polynomial-time reductions from
  pp-interpretations, pp-definitions, and polymorphism clone containment.
-/

public section

namespace Cslib.Complexity.CSP

open Cslib.Logic Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-! ### Fixed finite-domain constraint languages and `NP` membership -/

/-- The `arity r`-ary relation interpreting symbol `r` under list semantics `sem` on domain `D`. -/
@[expose] def langRelation {D Rel : Type*} (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    (r : Rel) : Set (Fin (arity r) → D) :=
  {a | sem r (List.ofFn a) = true}

/-- The relation family `Γ` determined by declared arities `arity` and semantics `sem`. -/
@[expose] def langRelFamily {D Rel : Type*} (arity : Rel → ℕ) (sem : Rel → List D → Bool) :
    RelFamily D :=
  fun k => {R | ∃ r : Rel, arity r = k ∧ R = {a : Fin k → D | sem r (List.ofFn a) = true}}

/-- The exact-arity satisfiability problem `CSP(Γ)` over domain `D` and relation alphabet `Rel`.
On `D = Bool` this is definitionally equal to `Cslib.Complexity.CSPSAT`. -/
@[expose] def FiniteCSPSAT {D : Type*} {Rel : Type}
    (arity : Rel → ℕ) (sem : Rel → List D → Bool) : Set (PL.CSP Rel ℕ) :=
  {F | F.WellFormed arity ∧ F.Satisfiable sem}

/-- Over `Bool`, `FiniteCSPSAT` coincides definitionally with `Cslib.Complexity.CSPSAT`. -/
theorem finiteCSPSAT_bool_eq {Rel : Type} (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    FiniteCSPSAT arity sem = CSPSAT arity sem := rfl

/-- Membership in `langRelFamily` for a relation symbol `r`. -/
theorem langRelation_mem_langRelFamily {D Rel : Type*} (arity : Rel → ℕ)
    (sem : Rel → List D → Bool) (r : Rel) :
    langRelation arity sem r ∈ langRelFamily arity sem (arity r) :=
  ⟨r, rfl, rfl⟩

/-- An operation `f` belongs to `Pol (langRelFamily arity sem)` iff it preserves every
`langRelation arity sem r`. -/
theorem mem_Pol_langRelFamily_iff {D Rel : Type*} (arity : Rel → ℕ)
    (sem : Rel → List D → Bool) {m : ℕ} (f : (Fin m → D) → D) :
    f ∈ Pol (langRelFamily arity sem) m ↔
      ∀ r : Rel, IsPolymorphism f (langRelation arity sem r) := by
  constructor
  · intro hf r
    exact hf (arity r) (langRelation arity sem r) (langRelation_mem_langRelFamily arity sem r)
  · rintro hf k R ⟨r, rfl, rfl⟩
    exact hf r

/-- Dense variable relabeling preserves CSP satisfiability over any domain `D` (with nonempty
variable type `V`). -/
theorem satisfiable_denseRelabel_iff {D Rel V : Type*} [DecidableEq V] [Nonempty V]
    (sem : Rel → List D → Bool) (F : PL.CSP Rel V) :
    F.denseRelabel.Satisfiable sem ↔ F.Satisfiable sem := by
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨τ ∘ F.distinctVars.idxOf, ?_⟩
    simpa only [PL.CSP.denseRelabel, PL.CSP.eval_relabel] using hτ
  · rintro ⟨σ, hσ⟩
    let d₀ : D := σ (Classical.arbitrary V)
    refine ⟨fun i => if hi : i < F.distinctVars.length then σ F.distinctVars[i] else d₀, ?_⟩
    rw [PL.CSP.denseRelabel, PL.CSP.eval_relabel]
    refine (PL.CSP.eval_congr fun v hv => ?_).trans hσ
    have hmem : v ∈ F.distinctVars := PL.CSP.mem_distinctVars.mpr hv
    have hlt : F.distinctVars.idxOf v < F.distinctVars.length :=
      List.idxOf_lt_length_iff.mpr hmem
    simp only [Function.comp_apply, hlt, dite_true, List.getElem_idxOf]

/-- Dense variable relabeling preserves exact-arity well-formedness. -/
theorem wellFormed_denseRelabel_iff {Rel V : Type*} [DecidableEq V]
    (arity : Rel → ℕ) (F : PL.CSP Rel V) :
    F.denseRelabel.WellFormed arity ↔ F.WellFormed arity := by
  simp [PL.CSP.WellFormed, PL.CSP.denseRelabel, PL.CSP.relabel, Constraint.relabel]

/-- **Every fixed finite-domain CSP belongs to native `NP`** under framed CSP encodings with
binary variable labels. -/
theorem FiniteCSPSAT.mem_NP {D : Type*} [Finite D] {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List D → Bool) :
    FiniteCSPSAT arity sem ∈ NP (encCSP encRel encNat) := by
  classical
  by_cases hne : Nonempty D
  · let _ : Fintype D := Fintype.ofFinite D
    let q := Fintype.card D
    have hq : 0 < q := Fintype.card_pos
    let _ : Inhabited (Fin q) := ⟨⟨0, hq⟩⟩
    let e : D ≃ Fin q := Fintype.equivFin D
    let semFin : Rel → List (Fin q) → Bool := fun r l => sem r (l.map e.symm)
    let b := PL.CSP.bitWidth q
    let arity' : Option Rel → ℕ := Option.elim' b (fun r => arity r * b)
    let sem' : Option Rel → List Bool → Bool := PL.CSP.semBoolean q semFin
    let reject : PL.CSP (Option Rel) ℕ := [⟨none, []⟩]
    let compile : PL.CSP Rel ℕ → PL.CSP (Option Rel) ℕ := fun F =>
      if PL.CSP.validArity arity F then F.denseRelabel.toBoolean q F.numVars else reject
    have hdecl : ComputableInPolyTime
        (fun F : PL.CSP Rel ℕ =>
          { numVars := F.numVars, formula := F.denseRelabel : DeclaredCSP Rel })
        (encCSP encRel encNat) (encDeclaredCSP encRel) :=
      encDeclaredCSP_mk_polyTime encRel (by fun_prop) (by fun_prop)
    have hpoly : ComputableInPolyTime compile
        (encCSP encRel encNat) (encCSP (encOption encRel) encNat) :=
      (computableInPolyTime_validArity encRel arity).ite
        ((computableInPolyTime_toBoolean encRel q).comp hdecl)
        (const reject)
    have hred : PolyTimeReducible (encCSP encRel encNat) (encCSP (encOption encRel) encNat)
        (FiniteCSPSAT arity sem) (CSPSAT arity' sem') := by
      refine ⟨compile, hpoly, fun F => ?_⟩
      dsimp only [compile]
      split_ifs with hv
      · have hw : F.WellFormed arity := (PL.CSP.validArity_eq_true_iff arity F).mp hv
        have hw' : (F.denseRelabel.toBoolean q F.numVars).WellFormed arity' := by
          intro c hc
          simp only [PL.CSP.toBoolean, List.mem_append, List.mem_map] at hc
          rcases hc with ⟨v, _, rfl⟩ | ⟨c₀, hc₀, rfl⟩
          · simp [arity', b, PL.CSP.bitScope_length]
          · have hc₀w := (wellFormed_denseRelabel_iff arity F).mpr hw c₀ hc₀
            simp [arity', b, List.length_flatMap, PL.CSP.bitScope_length, hc₀w]
        have hvars : ∀ v ∈ F.denseRelabel.vars, v < F.numVars := fun v hv => by
          have : v ∈ F.denseRelabel.vars.toFinset := List.mem_toFinset.mpr hv
          rw [PL.CSP.vars_denseRelabel_toFinset] at this
          exact Finset.mem_range.mp this
        have hsatFin : F.denseRelabel.Satisfiable semFin ↔ F.denseRelabel.Satisfiable sem := by
          constructor
          · rintro ⟨σ, hσ⟩
            refine ⟨e.symm ∘ σ, ?_⟩
            simpa only [PL.CSP.eval, List.all_eq_true, Constraint.eval, List.map_map,
              semFin] using hσ
          · rintro ⟨σ, hσ⟩
            refine ⟨e ∘ σ, ?_⟩
            have hcomp : ∀ c : Constraint Rel ℕ,
                (c.scope.map (e ∘ σ)).map e.symm = c.scope.map σ := fun c => by
              simp [List.map_map, Function.comp_def]
            simpa only [PL.CSP.eval, List.all_eq_true, Constraint.eval, semFin, hcomp] using hσ
        rw [CSPSAT.mem_iff, and_iff_right hw',
          PL.CSP.satisfiable_toBoolean q F.numVars semFin F.denseRelabel hvars,
          hsatFin, satisfiable_denseRelabel_iff]
        exact ⟨And.right, fun h => ⟨hw, h⟩⟩
      · have hnotw : ¬ F.WellFormed arity := mt (PL.CSP.validArity_eq_true_iff arity F).mpr hv
        have hbad : ¬ PL.CSP.WellFormed arity' reject := by
          intro hw'
          have h0 := hw' ⟨none, []⟩ (List.mem_singleton.mpr rfl)
          have hb := PL.CSP.one_le_bitWidth q
          simp only [arity', Option.elim', List.length_nil, b] at h0
          omega
        simp [FiniteCSPSAT, CSPSAT, hnotw, hbad]
    exact hred.mem_NP (CSPSAT.mem_NP (encOption encRel) arity' sem')
  · have hempty : FiniteCSPSAT arity sem = ∅ := by
      ext F
      simp only [FiniteCSPSAT, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro _ ⟨σ, _⟩
      exact hne ⟨σ 0⟩
    rw [hempty]
    exact empty_mem_NP

/-! ### Native polynomial-time equality elimination -/

/-- One merge step in the equivalence-class representative table: map every occurrence of
`rep.getD e.2 0` to `rep.getD e.1 0`. -/
@[expose] def mergeEqStep (rep : List ℕ) (e : ℕ × ℕ) : List ℕ :=
  let ru := rep.getD e.1 0
  let rv := rep.getD e.2 0
  rep.map fun x => if x == rv then ru else x

/-- Build the equivalence-class representative table on `{0, …, N - 1}` for equality edges `E`. -/
@[expose] def buildRepTable (N : ℕ) (E : List (ℕ × ℕ)) : List ℕ :=
  E.foldl mergeEqStep (List.range N)

/-- Eliminate a list of variable equalities `E` from a CSP instance `G` by contracting each
connected component of `E` to its representative index. -/
@[expose] def elimEqualities {Rel : Type} (G : PL.CSP Rel ℕ) (E : List (ℕ × ℕ)) : PL.CSP Rel ℕ :=
  let V := G.vars ++ E.flatMap fun p => [p.1, p.2]
  let E' := E.map fun p => (V.idxOf p.1, V.idxOf p.2)
  let rep := buildRepTable V.length E'
  G.relabel fun v => rep.getD (V.idxOf v) 0

private theorem mergeEqStep_length (rep : List ℕ) (e : ℕ × ℕ) :
    (mergeEqStep rep e).length = rep.length := by
  simp [mergeEqStep]

private theorem mergeEqStep_getD {rep : List ℕ} {e : ℕ × ℕ} {i : ℕ} (hi : i < rep.length) :
    (mergeEqStep rep e).getD i 0 =
      if rep.getD i 0 == rep.getD e.2 0 then rep.getD e.1 0 else rep.getD i 0 := by
  have hi' : i < (mergeEqStep rep e).length := by rw [mergeEqStep_length]; exact hi
  rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hi]
  simp [mergeEqStep]

/-- Inductive invariant of `buildRepTable N E`: length `N`, entries `< N`, idempotent
representatives, and exact agreement with `Relation.EqvGen` on `{0, …, N - 1}`. -/
private theorem buildRepTable_invariant (N : ℕ) (E : List (ℕ × ℕ))
    (hE : ∀ p ∈ E, p.1 < N ∧ p.2 < N) :
    let rep := buildRepTable N E
    rep.length = N ∧
    (∀ x ∈ rep, x < N) ∧
    (∀ i < N, rep.getD (rep.getD i 0) 0 = rep.getD i 0) ∧
    (∀ i < N, ∀ j < N,
      rep.getD i 0 = rep.getD j 0 ↔ Relation.EqvGen (fun a b => (a, b) ∈ E) i j) := by
  induction E using List.reverseRecOn with
  | nil =>
    refine ⟨by simp [buildRepTable], fun x hx => by simpa [buildRepTable] using hx,
      fun i hi => by
        have hget : (List.range N).getD i 0 = i := by
          rw [List.getD_eq_getElem _ _ (by simp [hi])]; simp
        change (List.range N).getD ((List.range N).getD i 0) 0 = (List.range N).getD i 0
        rw [hget, hget],
      fun i hi j hj => ?_⟩
    have hgi : (List.range N).getD i 0 = i := by
      rw [List.getD_eq_getElem _ _ (by simp [hi])]; simp
    have hgj : (List.range N).getD j 0 = j := by
      rw [List.getD_eq_getElem _ _ (by simp [hj])]; simp
    simp only [buildRepTable, List.foldl_nil, hgi, hgj]
    constructor
    · rintro rfl; exact Relation.EqvGen.refl _
    · have hnil : ∀ a b, Relation.EqvGen (fun x y => (x, y) ∈ ([] : List (ℕ × ℕ))) a b → a = b := by
        intro a b h
        induction h with
        | rel _ _ hr => exact absurd hr List.not_mem_nil
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      exact hnil i j
  | append_singleton E₀ e ih =>
    have hE₀ : ∀ p ∈ E₀, p.1 < N ∧ p.2 < N := fun p hp =>
      hE p (List.mem_append_left _ hp)
    have he : e.1 < N ∧ e.2 < N := hE e (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    obtain ⟨hlen, hlt, hidem, heqv⟩ := ih hE₀
    let rep := buildRepTable N E₀
    have hlen_rep : rep.length = N := hlen
    have hstep : buildRepTable N (E₀ ++ [e]) = mergeEqStep rep e := by
      simp [buildRepTable, rep]
    rw [hstep]
    have hru_lt : rep.getD e.1 0 < N := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact hlt _ (List.getElem_mem _)
    have hrv_lt : rep.getD e.2 0 < N := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact hlt _ (List.getElem_mem _)
    have hlen' : (mergeEqStep rep e).length = N := by rw [mergeEqStep_length, hlen_rep]
    have hlt' : ∀ x ∈ mergeEqStep rep e, x < N := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      split_ifs
      · exact hru_lt
      · exact hlt y hy
    have hget (i : ℕ) (hi : i < N) :
        (mergeEqStep rep e).getD i 0 =
          if rep.getD i 0 = rep.getD e.2 0 then rep.getD e.1 0 else rep.getD i 0 := by
      rw [mergeEqStep_getD (by omega)]
      simp only [beq_iff_eq]
    have hidem' : ∀ i < N,
        (mergeEqStep rep e).getD ((mergeEqStep rep e).getD i 0) 0 =
          (mergeEqStep rep e).getD i 0 := by
      intro i hi
      rw [hget i hi]
      split_ifs with h1
      · rw [hget _ hru_lt, hidem _ he.1]
        split_ifs with h2
        · rfl
        · rfl
      · have hri_lt : rep.getD i 0 < N := by
          rw [List.getD_eq_getElem _ _ (by omega)]
          exact hlt _ (List.getElem_mem _)
        rw [hget _ hri_lt, hidem i hi, ite_eq_right h1]
    have hmono : ∀ a b, Relation.EqvGen (fun x y => (x, y) ∈ E₀) a b →
        Relation.EqvGen (fun x y => (x, y) ∈ E₀ ++ [e]) a b := by
      intro a b hab
      induction hab with
      | rel x y hxy => exact Relation.EqvGen.rel x y (List.mem_append_left _ hxy)
      | refl x => exact Relation.EqvGen.refl x
      | symm x y _ ih => exact Relation.EqvGen.symm x y ih
      | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans x y z ih1 ih2
    have heqv' : ∀ i < N, ∀ j < N,
        (mergeEqStep rep e).getD i 0 = (mergeEqStep rep e).getD j 0 ↔
          Relation.EqvGen (fun a b => (a, b) ∈ E₀ ++ [e]) i j := by
      intro i hi j hj
      constructor
      · intro h
        rw [hget i hi, hget j hj] at h
        split_ifs at h with h1 h2 h2
        · exact hmono i j ((heqv i hi j hj).mp (h1.trans h2.symm))
        · have hiv : Relation.EqvGen (fun a b => (a, b) ∈ E₀ ++ [e]) i e.2 :=
            hmono i e.2 ((heqv i hi e.2 he.2).mp h1)
          have hvu : Relation.EqvGen (fun a b => (a, b) ∈ E₀ ++ [e]) e.2 e.1 :=
            Relation.EqvGen.symm _ _ (Relation.EqvGen.rel e.1 e.2
              (List.mem_append_right _ (List.mem_singleton.mpr rfl)))
          have huj : Relation.EqvGen (fun a b => (a, b) ∈ E₀ ++ [e]) e.1 j :=
            hmono e.1 j ((heqv e.1 he.1 j hj).mp h)
          exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ hiv hvu) huj
        · have hiu : Relation.EqvGen (fun a b => (a, b) ∈ E₀ ++ [e]) i e.1 :=
            hmono i e.1 ((heqv i hi e.1 he.1).mp h)
          have huv : Relation.EqvGen (fun a b => (a, b) ∈ E₀ ++ [e]) e.1 e.2 :=
            Relation.EqvGen.rel e.1 e.2 (List.mem_append_right _ (List.mem_singleton.mpr rfl))
          have hvj : Relation.EqvGen (fun a b => (a, b) ∈ E₀ ++ [e]) e.2 j :=
            hmono e.2 j ((heqv e.2 he.2 j hj).mp h2.symm)
          exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ hiu huv) hvj
        · exact hmono i j ((heqv i hi j hj).mp h)
      · intro h
        -- Prove for all `a b` (without needing `< N` in the middle of `trans`).
        have hgen : ∀ a b, Relation.EqvGen (fun x y => (x, y) ∈ E₀ ++ [e]) a b →
            (mergeEqStep rep e).getD a 0 = (mergeEqStep rep e).getD b 0 := by
          intro a b hab
          induction hab with
          | rel x y hxy =>
            have hx : x < N := (hE (x, y) hxy).1
            have hy : y < N := (hE (x, y) hxy).2
            rw [hget x hx, hget y hy]
            rcases List.mem_append.mp hxy with h0 | h1
            · have hxy0 := (heqv x hx y hy).mpr (Relation.EqvGen.rel x y h0)
              rw [hxy0]
            · have hpe : (x, y) = e := List.mem_singleton.mp h1
              obtain ⟨rfl, rfl⟩ : x = e.1 ∧ y = e.2 := Prod.ext_iff.mp hpe
              simp
          | refl x => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
        exact hgen i j h
    exact ⟨hlen', hlt', hidem', heqv'⟩

/-- Equality elimination preserves exact-arity well-formedness. -/
theorem wellFormed_elimEqualities {Rel : Type} (arity : Rel → ℕ)
    (G : PL.CSP Rel ℕ) (E : List (ℕ × ℕ)) (hG : G.WellFormed arity) :
    (elimEqualities G E).WellFormed arity := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  simpa [Constraint.relabel] using hG d hd

/-- **Correctness of equality elimination:** `elimEqualities G E` is satisfiable iff `G` has a
satisfying assignment respecting every equality in `E`. -/
theorem satisfiable_elimEqualities_iff {D : Type*} {Rel : Type}
    (sem : Rel → List D → Bool) (G : PL.CSP Rel ℕ) (E : List (ℕ × ℕ)) :
    (elimEqualities G E).Satisfiable sem ↔
      ∃ σ : ℕ → D, G.eval sem σ = true ∧ ∀ p ∈ E, σ p.1 = σ p.2 := by
  let V := G.vars ++ E.flatMap fun p => [p.1, p.2]
  let E' := E.map fun p => (V.idxOf p.1, V.idxOf p.2)
  let rep := buildRepTable V.length E'
  have hE'_lt : ∀ p ∈ E', p.1 < V.length ∧ p.2 < V.length := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hq1 : q.1 ∈ V := List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq, by simp⟩)
    have hq2 : q.2 ∈ V := List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq, by simp⟩)
    exact ⟨List.idxOf_lt_length_iff.mpr hq1, List.idxOf_lt_length_iff.mpr hq2⟩
  obtain ⟨hlen, hlt, hidem, heqv⟩ := buildRepTable_invariant V.length E' hE'_lt
  have hlen_rep : rep.length = V.length := hlen
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨fun v => τ (rep.getD (V.idxOf v) 0), ?_, ?_⟩
    · simpa only [elimEqualities, PL.CSP.eval_relabel, Function.comp_def] using hτ
    · intro p hp
      have hp1 : p.1 ∈ V := List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, by simp⟩)
      have hp2 : p.2 ∈ V := List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, by simp⟩)
      have hi1 : V.idxOf p.1 < V.length := List.idxOf_lt_length_iff.mpr hp1
      have hi2 : V.idxOf p.2 < V.length := List.idxOf_lt_length_iff.mpr hp2
      have hrel : (V.idxOf p.1, V.idxOf p.2) ∈ E' := List.mem_map.mpr ⟨p, hp, rfl⟩
      have hrep : rep.getD (V.idxOf p.1) 0 = rep.getD (V.idxOf p.2) 0 :=
        (heqv _ hi1 _ hi2).mpr (Relation.EqvGen.rel _ _ hrel)
      exact congrArg τ hrep
  · rintro ⟨σ, hσ, hEσ⟩
    refine ⟨fun k => σ (V.getD k 0), ?_⟩
    rw [elimEqualities, PL.CSP.eval_relabel]
    refine (PL.CSP.eval_congr fun v hv => ?_).trans hσ
    have hvV : v ∈ V := List.mem_append_left _ hv
    have hi : V.idxOf v < V.length := List.idxOf_lt_length_iff.mpr hvV
    let r := rep.getD (V.idxOf v) 0
    have hr : r < V.length := by
      change rep.getD (V.idxOf v) 0 < V.length
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact hlt _ (List.getElem_mem _)
    have hEqv : Relation.EqvGen (fun a b => (a, b) ∈ E') (V.idxOf v) r :=
      (heqv (V.idxOf v) hi r hr).mp (hidem (V.idxOf v) hi).symm
    have hσ_eq : ∀ a b, Relation.EqvGen (fun x y => (x, y) ∈ E') a b →
        σ (V.getD a 0) = σ (V.getD b 0) := by
      intro a b hab
      induction hab with
      | rel x y hxy =>
        obtain ⟨q, hq, hqeq⟩ := List.mem_map.mp hxy
        obtain ⟨rfl, rfl⟩ : V.idxOf q.1 = x ∧ V.idxOf q.2 = y := Prod.ext_iff.mp hqeq
        have hq1 : q.1 ∈ V := List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq, by simp⟩)
        have hq2 : q.2 ∈ V := List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq, by simp⟩)
        have hg1 : V.getD (V.idxOf q.1) 0 = q.1 := by
          rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.mpr hq1), List.getElem_idxOf]
        have hg2 : V.getD (V.idxOf q.2) 0 = q.2 := by
          rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.mpr hq2), List.getElem_idxOf]
        rw [hg1, hg2]
        exact hEσ q hq
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    have hgv : V.getD (V.idxOf v) 0 = v := by
      rw [List.getD_eq_getElem _ _ hi, List.getElem_idxOf]
    exact (hσ_eq _ _ hEqv).symm.trans (congrArg σ hgv)

/-- **Native polynomial-time computability of equality elimination.** -/
theorem computableInPolyTime_elimEqualities {Rel : Type} (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime
      (fun p : PL.CSP Rel ℕ × List (ℕ × ℕ) => elimEqualities p.1 p.2)
      (encPair (encCSP encRel encNat) (encList (encPair encNat encNat)))
      (encCSP encRel encNat) := by
  let encIn := encPair (encCSP encRel encNat) (encList (encPair encNat encNat))
  let allV : PL.CSP Rel ℕ × List (ℕ × ℕ) → List ℕ :=
    fun p => p.1.vars ++ p.2.flatMap fun q => [q.1, q.2]
  have hallV : ComputableInPolyTime allV encIn (encList encNat) := by
    unfold allV
    fun_prop
  have hlenV : ComputableInPolyTime (fun p => (allV p).length) encIn encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hallV
  let edges : PL.CSP Rel ℕ × List (ℕ × ℕ) → List (ℕ × ℕ) :=
    fun p => p.2.map fun q => ((allV p).idxOf q.1, (allV p).idxOf q.2)
  have hedges : ComputableInPolyTime edges encIn (encList (encPair encUnary encUnary)) := by
    unfold edges
    refine mapWithInput (encA := encPair encNat encNat)
      (ComputableInPolyTime.snd (encCSP encRel encNat) (encList (encPair encNat encNat))) ?_
    have h1 : ComputableInPolyTime
        (fun x : (PL.CSP Rel ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => (allV x.1).idxOf x.2.1)
        (encPair encIn (encPair encNat encNat)) encUnary :=
      idxOfWithInput (hallV.comp (ComputableInPolyTime.fst encIn (encPair encNat encNat)))
        ((ComputableInPolyTime.fst encNat encNat).comp
          (ComputableInPolyTime.snd encIn (encPair encNat encNat)))
    have h2 : ComputableInPolyTime
        (fun x : (PL.CSP Rel ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => (allV x.1).idxOf x.2.2)
        (encPair encIn (encPair encNat encNat)) encUnary :=
      idxOfWithInput (hallV.comp (ComputableInPolyTime.fst encIn (encPair encNat encNat)))
        ((ComputableInPolyTime.snd encNat encNat).comp
          (ComputableInPolyTime.snd encIn (encPair encNat encNat)))
    exact h1.prod h2
  have hstep : ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) => mergeEqStep p.1 p.2)
      (encPair (encList encUnary) (encPair encUnary encUnary)) (encList encUnary) := by
    unfold mergeEqStep
    have hru : ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) => p.1.getD p.2.1 0)
        (encPair (encList encUnary) (encPair encUnary encUnary)) encUnary :=
      listGetDWithInput (encA := encUnary) (fallback := 0)
        (ComputableInPolyTime.fst _ _) (by fun_prop)
    have hrv : ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) => p.1.getD p.2.2 0)
        (encPair (encList encUnary) (encPair encUnary encUnary)) encUnary :=
      listGetDWithInput (encA := encUnary) (fallback := 0)
        (ComputableInPolyTime.fst _ _) (by fun_prop)
    refine mapWithInput (encA := encUnary) (ComputableInPolyTime.fst _ _) ?_
    have hcond : ComputableInPolyTime
        (fun q : (List ℕ × (ℕ × ℕ)) × ℕ => q.2 == q.1.1.getD q.1.2.2 0)
        (encPair (encPair (encList encUnary) (encPair encUnary encUnary)) encUnary) encBool :=
      ComputableInPolyTime.beq (ComputableInPolyTime.snd _ _)
        (hrv.comp (ComputableInPolyTime.fst _ _))
    exact hcond.ite (hru.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _)
  have hinit : ComputableInPolyTime (fun p => List.range (allV p).length)
      encIn (encList encUnary) := by
    fun_prop
  have hlenV_pb : PolyBounded (fun p => (encIn p).length) (fun p => (allV p).length) := by
    have h := hlenV.polyBounded_length
    simpa only [encUnary_apply, List.length_replicate] using h
  have hB : PolyBounded (fun p => (encIn p).length)
      (fun p => (allV p).length * (2 * (allV p).length + 1)) :=
    hlenV_pb.mul (((PolyBounded.const 2).mul hlenV_pb).add (PolyBounded.const 1))
  have hrep : ComputableInPolyTime (fun p => buildRepTable (allV p).length (edges p))
      encIn (encList encUnary) := by
    unfold buildRepTable
    refine foldl' (encA := encPair encUnary encUnary)
      (encL := encList (encPair encUnary encUnary)) (encB := encList encUnary)
      hedges hinit hstep hB fun p i _ => ?_
    have htake_lt : ∀ q ∈ (edges p).take i, q.1 < (allV p).length ∧ q.2 < (allV p).length := by
      intro q hq
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hq)
      have hr1 : r.1 ∈ allV p := List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, by simp⟩)
      have hr2 : r.2 ∈ allV p := List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, by simp⟩)
      exact ⟨List.idxOf_lt_length_iff.mpr hr1, List.idxOf_lt_length_iff.mpr hr2⟩
    obtain ⟨hl, hmem, _, _⟩ := buildRepTable_invariant (allV p).length ((edges p).take i) htake_lt
    have hle := length_encList_le encUnary (((edges p).take i).foldl mergeEqStep
        (List.range (allV p).length)) (b := (allV p).length) fun x hx => by
      simp only [encUnary_apply, List.length_replicate]
      exact (hmem x hx).le
    have hl' : (((edges p).take i).foldl mergeEqStep (List.range (allV p).length)).length =
        (allV p).length := hl
    rwa [hl'] at hle
  have hrelabelUnary : ComputableInPolyTime
      (fun p : PL.CSP Rel ℕ × List (ℕ × ℕ) => elimEqualities p.1 p.2)
      encIn (encCSP encRel encUnary) := by
    unfold elimEqualities PL.CSP.relabel Constraint.relabel
    refine mapWithInput (encA := encConstraint encRel encNat)
      (ComputableInPolyTime.fst (encCSP encRel encNat) (encList (encPair encNat encNat))) ?_
    refine encConstraint_mk_polyTime (encRel := encRel) (encV := encUnary) (by fun_prop) ?_
    refine mapWithInput (encA := encNat) (by fun_prop) ?_
    refine listGetDWithInput (encA := encUnary) (fallback := 0)
      (hrep.comp (ComputableInPolyTime.fst _ _ |>.comp (ComputableInPolyTime.fst _ _))) ?_
    exact idxOfWithInput
      (hallV.comp (ComputableInPolyTime.fst _ _ |>.comp (ComputableInPolyTime.fst _ _)))
      (ComputableInPolyTime.snd _ _)
  exact (computableInPolyTime_unary_to_binary encRel).comp hrelabelUnary

/-! ### Syntactic pp-gadgets with equality and pp-interpretation polytime reductions -/

/-- A concrete syntactic primitive-positive gadget with equality atoms over `(arity, sem)`. -/
structure PPEqGadget {D : Type*} {Rel : Type} (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    {k : ℕ} (R : Set (Fin k → D)) where
  /-- Number of existentially quantified auxiliary ports. -/
  numAux : ℕ
  /-- Well-formed conjunction of language constraints on free and auxiliary ports. -/
  body : PL.CSP Rel (Fin k ⊕ Fin numAux)
  /-- Equality constraints among free and auxiliary ports. -/
  equalities : List ((Fin k ⊕ Fin numAux) × (Fin k ⊕ Fin numAux))
  /-- Exact-arity well-formedness of every constraint in `body`. -/
  wellFormed : body.WellFormed arity
  /-- Exact semantic characterization of `R`. -/
  correct : ∀ a : Fin k → D, a ∈ R ↔
    ∃ b : Fin numAux → D,
      body.eval sem (Sum.elim a b) = true ∧
      ∀ p ∈ equalities, Sum.elim a b p.1 = Sum.elim a b p.2

/-- Semantic pp-definability over `langRelFamily arity sem` is equivalent to the existence of a
concrete `PPEqGadget`. -/
theorem ppDefinable_iff_nonempty_ppEqGadget {D : Type*} {Rel : Type}
    (arity : Rel → ℕ) (sem : Rel → List D → Bool) {k : ℕ} (R : Set (Fin k → D)) :
    PPDefinable (langRelFamily arity sem) R ↔ Nonempty (PPEqGadget arity sem R) := by
  constructor
  · rintro ⟨⟨q, atoms⟩, rfl⟩
    classical
    let body : PL.CSP Rel (Fin k ⊕ Fin q) :=
      atoms.filterMap fun atom =>
        match atom with
        | .eq _ _ => none
        | .rel r S hS scope =>
          let sym := hS.choose
          let har : arity sym = r := hS.choose_spec.1
          some ⟨sym, List.ofFn fun i : Fin (arity sym) => scope (i.cast har)⟩
    let eqs : List ((Fin k ⊕ Fin q) × (Fin k ⊕ Fin q)) :=
      atoms.filterMap fun atom =>
        match atom with
        | .eq u v => some (u, v)
        | .rel _ _ _ _ => none
    refine ⟨⟨q, body, eqs, ?_, ?_⟩⟩
    · intro c hc
      obtain ⟨atom, _, hmatch⟩ := List.mem_filterMap.mp hc
      cases atom with
      | eq u v => simp at hmatch
      | rel r S hS scope =>
        simp only [Option.some.injEq] at hmatch
        subst hmatch
        simp
    · intro a
      refine exists_congr fun b => ?_
      constructor
      · intro hall
        refine ⟨?_, ?_⟩
        · rw [PL.CSP.eval, List.all_eq_true]
          intro c hc
          obtain ⟨atom, hatom, hmatch⟩ := List.mem_filterMap.mp hc
          cases atom with
          | eq u v => simp at hmatch
          | rel r S hS scope =>
            simp only [Option.some.injEq] at hmatch
            subst hmatch
            have hev := hall _ hatom
            rcases hS.choose_spec with ⟨har, hSeq⟩
            change (Sum.elim a b ∘ scope) ∈ S at hev
            rw [hSeq] at hev
            change sem hS.choose ((List.ofFn fun i : Fin (arity hS.choose) =>
              scope (i.cast har)).map (Sum.elim a b)) = true
            rw [List.map_ofFn]
            have hlist : List.ofFn ((Sum.elim a b) ∘ fun i : Fin (arity hS.choose) =>
                scope (i.cast har)) = List.ofFn (Sum.elim a b ∘ scope) := by
              refine List.ext_getElem (by simp [har]) fun i hi1 hi2 => ?_
              simp only [List.getElem_ofFn, Function.comp_apply, Fin.cast]
            rw [hlist]
            exact hev
        · intro p hp
          obtain ⟨atom, hatom, hmatch⟩ := List.mem_filterMap.mp hp
          cases atom with
          | eq u v =>
            simp only [Option.some.injEq] at hmatch
            subst hmatch
            exact hall _ hatom
          | rel _ _ _ _ => simp at hmatch
      · rintro ⟨hbody, heq⟩ atom hatom
        cases atom with
        | eq u v =>
          exact heq (u, v) (List.mem_filterMap.mpr ⟨.eq u v, hatom, rfl⟩)
        | rel r S hS scope =>
          rcases hS.choose_spec with ⟨har, hSeq⟩
          change (Sum.elim a b ∘ scope) ∈ S
          rw [hSeq]
          have hmem : (⟨hS.choose, List.ofFn fun i : Fin (arity hS.choose) =>
              scope (i.cast har)⟩ : Constraint Rel (Fin k ⊕ Fin q)) ∈ body :=
            List.mem_filterMap.mpr ⟨.rel r S hS scope, hatom, rfl⟩
          have hc := (List.all_eq_true.mp hbody) _ hmem
          change sem hS.choose ((List.ofFn fun i : Fin (arity hS.choose) =>
              scope (i.cast har)).map (Sum.elim a b)) = true at hc
          rw [List.map_ofFn] at hc
          have hlist : List.ofFn ((Sum.elim a b) ∘ fun i : Fin (arity hS.choose) =>
              scope (i.cast har)) = List.ofFn (Sum.elim a b ∘ scope) := by
            refine List.ext_getElem (by simp [har]) fun i hi1 hi2 => ?_
            simp only [List.getElem_ofFn, Function.comp_apply, Fin.cast]
          rwa [hlist] at hc
  · rintro ⟨g⟩
    let relAtoms : List (PPAtom (langRelFamily arity sem) (Fin k ⊕ Fin g.numAux)) :=
      g.body.pmap (fun c hc =>
        PPAtom.rel (arity c.rel) (langRelation arity sem c.rel)
          (langRelation_mem_langRelFamily arity sem c.rel)
          (fun i => c.scope[i.val]'(by have := g.wellFormed c hc; omega)))
        (fun _ hc => hc)
    let eqAtoms : List (PPAtom (langRelFamily arity sem) (Fin k ⊕ Fin g.numAux)) :=
      g.equalities.map fun p => PPAtom.eq p.1 p.2
    refine ⟨⟨g.numAux, relAtoms ++ eqAtoms⟩, ?_⟩
    ext a
    rw [g.correct a]
    refine exists_congr fun b => ?_
    simp only [List.mem_append, PL.CSP.eval, List.all_eq_true]
    constructor
    · intro h
      refine ⟨fun c hc => ?_, fun p hp => h _ (Or.inr (List.mem_map.mpr ⟨p, hp, rfl⟩))⟩
      have hat := h _ (Or.inl (List.mem_pmap.mpr ⟨c, hc, rfl⟩))
      have hsc : List.ofFn (fun i : Fin (arity c.rel) =>
          c.scope[i.val]'(by have := g.wellFormed c hc; omega)) = c.scope :=
        List.ext_getElem (by simp [g.wellFormed c hc]) fun i hi1 hi2 => by simp
      change sem c.rel (c.scope.map (Sum.elim a b)) = true
      rw [← hsc, List.map_ofFn]
      exact hat
    · rintro ⟨hb, he⟩ atom (hr | hq)
      · obtain ⟨c, hc, rfl⟩ := List.mem_pmap.mp hr
        have hsc : List.ofFn (fun i : Fin (arity c.rel) =>
            c.scope[i.val]'(by have := g.wellFormed c hc; omega)) = c.scope :=
          List.ext_getElem (by simp [g.wellFormed c hc]) fun i hi1 hi2 => by simp
        change sem c.rel (List.ofFn ((Sum.elim a b) ∘ fun i : Fin (arity c.rel) =>
          c.scope[i.val]'(by have := g.wellFormed c hc; omega))) = true
        rw [← List.map_ofFn, hsc]
        exact hb c hc
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        exact he p hp

/-- Uniform port template for a `PPEqGadget`: `(false, i)` is free port `i`, `(true, j)` is
auxiliary port `j`. -/
@[expose] def PPEqGadget.bodyTemplate {D : Type*} {Rel : Type} {arity : Rel → ℕ}
    {sem : Rel → List D → Bool} {k : ℕ} {R : Set (Fin k → D)}
    (g : PPEqGadget arity sem R) : PL.CSP Rel (Bool × ℕ) :=
  g.body.relabel (Sum.elim (fun i => (false, i.val)) (fun j => (true, j.val)))

/-- Uniform equality template for a `PPEqGadget`. -/
@[expose] def PPEqGadget.eqTemplate {D : Type*} {Rel : Type} {arity : Rel → ℕ}
    {sem : Rel → List D → Bool} {k : ℕ} {R : Set (Fin k → D)}
    (g : PPEqGadget arity sem R) : List ((Bool × ℕ) × (Bool × ℕ)) :=
  let port : Fin k ⊕ Fin g.numAux → Bool × ℕ :=
    Sum.elim (fun i => (false, i.val)) (fun j => (true, j.val))
  g.equalities.map fun p => (port p.1, port p.2)

/-- Map a template port `(isAux, idx)` using free-port lookup `freeVars` and auxiliary offset
`auxBase`. -/
@[expose] def mapPort (freeVars : List ℕ) (auxBase : ℕ) (p : Bool × ℕ) : ℕ :=
  if p.1 then auxBase + p.2 else freeVars.getD p.2 0

/-- **Polynomial-time reducibility from pp-interpretations:** if a fixed finite-domain constraint
language `(arity₁, sem₁)` over nonempty `D₁` has a `d`-dimensional pp-interpretation in
`(arity₂, sem₂)` over `D₂` (with nonempty `Rel₂`), then `CSP(Γ₁)` reduces in native polynomial
time to `CSP(Γ₂)`. -/
theorem polyTimeReducible_of_ppInterpretation {D₁ D₂ : Type*} [Nonempty D₁]
    {Rel₁ Rel₂ : Type} [Finite Rel₁] [Finite Rel₂] [Nonempty Rel₂]
    (encRel₁ : Rel₁ ↪ List Bool) (encRel₂ : Rel₂ ↪ List Bool)
    (arity₁ : Rel₁ → ℕ) (sem₁ : Rel₁ → List D₁ → Bool)
    (arity₂ : Rel₂ → ℕ) (sem₂ : Rel₂ → List D₂ → Bool)
    (I : PPInterpretation (langRelFamily arity₁ sem₁) (langRelFamily arity₂ sem₂)) :
    PolyTimeReducible (encCSP encRel₁ encNat) (encCSP encRel₂ encNat)
      (FiniteCSPSAT arity₁ sem₁) (FiniteCSPSAT arity₂ sem₂) := by
  classical
  let _ : Fintype Rel₁ := Fintype.ofFinite Rel₁
  let d := I.dim
  have hd : 0 < d := I.dim_pos
  -- Extract concrete syntactic pp-gadgets for `I.dom` and each relation `r : Rel₁`.
  let gDom : PPEqGadget arity₂ sem₂ I.dom :=
    Classical.choice ((ppDefinable_iff_nonempty_ppEqGadget arity₂ sem₂ I.dom).mp I.dom_pp)
  let gRel (r : Rel₁) :
      PPEqGadget arity₂ sem₂ (interpPreimage I.dom I.coord (langRelation arity₁ sem₁ r)) :=
    Classical.choice ((ppDefinable_iff_nonempty_ppEqGadget arity₂ sem₂ _).mp
      (I.preimage_pp (langRelation_mem_langRelFamily arity₁ sem₁ r)))
  let Bdom := gDom.numAux
  let Brel := Finset.univ.sup (fun r : Rel₁ => (gRel r).numAux)
  have hBrel (r : Rel₁) : (gRel r).numAux ≤ Brel :=
    Finset.le_sup (f := fun r : Rel₁ => (gRel r).numAux) (Finset.mem_univ r)
  let domBodyTpl : PL.CSP Rel₂ (Bool × ℕ) := gDom.bodyTemplate
  let domEqTpl : List ((Bool × ℕ) × (Bool × ℕ)) := gDom.eqTemplate
  let relBodyTpl (r : Rel₁) : PL.CSP Rel₂ (Bool × ℕ) := (gRel r).bodyTemplate
  let relEqTpl (r : Rel₁) : List ((Bool × ℕ) × (Bool × ℕ)) := (gRel r).eqTemplate
  let r₂ : Rel₂ := Classical.arbitrary Rel₂
  let reject : PL.CSP Rel₂ ℕ := PL.CSP.malformedReject arity₂ r₂
  -- Helper: expand a variable `v` into its `d`-block `[v * d, …, v * d + (d - 1)]`.
  let varBlock (v : ℕ) : List ℕ := (List.range d).map fun j => v * d + j
  -- Compile a well-formed `F` into `(G, E)` over unary-sized variable indices `< ...`.
  let compileRaw (F : PL.CSP Rel₁ ℕ) : PL.CSP Rel₂ ℕ × List (ℕ × ℕ) :=
    let Fd := F.denseRelabel
    let N := F.numVars
    let domG : PL.CSP Rel₂ ℕ := (List.range N).flatMap fun v =>
      domBodyTpl.relabel (mapPort (varBlock v) (N * d + v * Bdom))
    let domE : List (ℕ × ℕ) := (List.range N).flatMap fun v =>
      domEqTpl.map fun p =>
        (mapPort (varBlock v) (N * d + v * Bdom) p.1,
         mapPort (varBlock v) (N * d + v * Bdom) p.2)
    let relG : PL.CSP Rel₂ ℕ := Fd.zipIdx.flatMap fun (c, idx) =>
      (relBodyTpl c.rel).relabel
        (mapPort (c.scope.flatMap varBlock) (N * d + N * Bdom + idx * Brel))
    let relE : List (ℕ × ℕ) := Fd.zipIdx.flatMap fun (c, idx) =>
      (relEqTpl c.rel).map fun p =>
        (mapPort (c.scope.flatMap varBlock) (N * d + N * Bdom + idx * Brel) p.1,
         mapPort (c.scope.flatMap varBlock) (N * d + N * Bdom + idx * Brel) p.2)
    (domG ++ relG, domE ++ relE)
  let compile (F : PL.CSP Rel₁ ℕ) : PL.CSP Rel₂ ℕ :=
    if PL.CSP.validArity arity₁ F then
      let raw := compileRaw F
      elimEqualities raw.1 raw.2
    else reject
  -- Step 1: Polynomial-time computability of `compile`.
  have hpoly : ComputableInPolyTime compile (encCSP encRel₁ encNat) (encCSP encRel₂ encNat) := by
    let encPort := encPair encBool encUnary
    have hmapPort : ComputableInPolyTime
        (fun x : (List ℕ × ℕ) × (Bool × ℕ) => mapPort x.1.1 x.1.2 x.2)
        (encPair (encPair (encList encNat) encNat) encPort) encNat := by
      unfold mapPort
      have hcond : ComputableInPolyTime (fun x : (List ℕ × ℕ) × (Bool × ℕ) => x.2.1)
          (encPair (encPair (encList encNat) encNat) encPort) encBool := by fun_prop
      have htrue : ComputableInPolyTime (fun x : (List ℕ × ℕ) × (Bool × ℕ) => x.1.2 + x.2.2)
          (encPair (encPair (encList encNat) encNat) encPort) encNat :=
        ComputableInPolyTime.binary_add.comp
          ((by fun_prop : ComputableInPolyTime (fun x : (List ℕ × ℕ) × (Bool × ℕ) => x.1.2)
              (encPair (encPair (encList encNat) encNat) encPort) encNat).prod
           (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)))
      have hfalse : ComputableInPolyTime
          (fun x : (List ℕ × ℕ) × (Bool × ℕ) => x.1.1.getD x.2.2 0)
          (encPair (encPair (encList encNat) encNat) encPort) encNat :=
        listGetDWithInput (encA := encNat) (fallback := 0) (by fun_prop) (by fun_prop)
      exact hcond.ite htrue hfalse
    have hvarBlock : ComputableInPolyTime varBlock encNat (encList encNat) := by
      unfold varBlock
      refine mapWithInput (encA := encUnary) (const (List.range d)) ?_
      exact ComputableInPolyTime.binary_add.comp
        ((ComputableInPolyTime.binary_mul' (ComputableInPolyTime.fst encNat encUnary)
            (const d)).prod
          (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encNat encUnary)))
    have hvarBlockU : ComputableInPolyTime varBlock encUnary (encList encNat) :=
      hvarBlock.comp ComputableInPolyTime.unary_to_binary
    have hnumVarsU : ComputableInPolyTime (PL.CSP.numVars (Rel := Rel₁) (V := ℕ))
        (encCSP encRel₁ encNat) encUnary := by
      have heq : (PL.CSP.numVars (Rel := Rel₁) (V := ℕ)) = fun F => F.distinctVars.length :=
        funext fun F => (PL.CSP.length_distinctVars F).symm
      rw [heq]
      exact (ComputableInPolyTime.length_list encNat).comp
        (computableInPolyTime_distinctVars encRel₁ encNat)
    have hnumVarsB : ComputableInPolyTime (PL.CSP.numVars (Rel := Rel₁) (V := ℕ))
        (encCSP encRel₁ encNat) encNat :=
      ComputableInPolyTime.unary_to_binary.comp hnumVarsU
    have hFd : ComputableInPolyTime (PL.CSP.denseRelabel (Rel := Rel₁) (V := ℕ))
        (encCSP encRel₁ encNat) (encCSP encRel₁ encNat) := by
      fun_prop
    have hrelabelTpl : ComputableInPolyTime
        (fun x : (List ℕ × ℕ) × PL.CSP Rel₂ (Bool × ℕ) =>
          x.2.relabel (mapPort x.1.1 x.1.2))
        (encPair (encPair (encList encNat) encNat) (encCSP encRel₂ encPort))
        (encCSP encRel₂ encNat) := by
      unfold PL.CSP.relabel Constraint.relabel
      refine mapWithInput (encA := encConstraint encRel₂ encPort)
        (ComputableInPolyTime.snd _ _) ?_
      refine encConstraint_mk_polyTime (encRel := encRel₂) (encV := encNat) (by fun_prop) ?_
      refine mapWithInput (encA := encPort) (by fun_prop) ?_
      exact hmapPort.comp
        (((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))).prod
          (ComputableInPolyTime.snd _ _))
    have hmapEqTpl : ComputableInPolyTime
        (fun x : (List ℕ × ℕ) × List ((Bool × ℕ) × (Bool × ℕ)) =>
          x.2.map fun p => (mapPort x.1.1 x.1.2 p.1, mapPort x.1.1 x.1.2 p.2))
        (encPair (encPair (encList encNat) encNat) (encList (encPair encPort encPort)))
        (encList (encPair encNat encNat)) := by
      let encOuter := encPair (encPair (encList encNat) encNat) (encList (encPair encPort encPort))
      let encPairIn := encPair encOuter (encPair encPort encPort)
      refine mapWithInput (encA := encPair encPort encPort)
        (ComputableInPolyTime.snd (encPair (encList encNat) encNat)
          (encList (encPair encPort encPort))) ?_
      have harg : ComputableInPolyTime
          (fun y : ((List ℕ × ℕ) × List ((Bool × ℕ) × (Bool × ℕ))) × ((Bool × ℕ) × (Bool × ℕ)) =>
            y.1.1) encPairIn (encPair (encList encNat) encNat) :=
        (ComputableInPolyTime.fst (encPair (encList encNat) encNat)
          (encList (encPair encPort encPort))).comp
          (ComputableInPolyTime.fst encOuter (encPair encPort encPort))
      have hp1 : ComputableInPolyTime
          (fun y : ((List ℕ × ℕ) × List ((Bool × ℕ) × (Bool × ℕ))) × ((Bool × ℕ) × (Bool × ℕ)) =>
            mapPort y.1.1.1 y.1.1.2 y.2.1) encPairIn encNat :=
        hmapPort.comp (harg.prod ((ComputableInPolyTime.fst encPort encPort).comp
          (ComputableInPolyTime.snd encOuter (encPair encPort encPort))))
      have hp2 : ComputableInPolyTime
          (fun y : ((List ℕ × ℕ) × List ((Bool × ℕ) × (Bool × ℕ))) × ((Bool × ℕ) × (Bool × ℕ)) =>
            mapPort y.1.1.1 y.1.1.2 y.2.2) encPairIn encNat :=
        hmapPort.comp (harg.prod ((ComputableInPolyTime.snd encPort encPort).comp
          (ComputableInPolyTime.snd encOuter (encPair encPort encPort))))
      exact hp1.prod hp2
    have hdomArg : ComputableInPolyTime
        (fun x : PL.CSP Rel₁ ℕ × ℕ => (varBlock x.2, x.1.numVars * d + x.2 * Bdom))
        (encPair (encCSP encRel₁ encNat) encUnary) (encPair (encList encNat) encNat) := by
      have h1 := hvarBlockU.comp (ComputableInPolyTime.snd (encCSP encRel₁ encNat) encUnary)
      have h2 : ComputableInPolyTime
          (fun x : PL.CSP Rel₁ ℕ × ℕ => x.1.numVars * d + x.2 * Bdom)
          (encPair (encCSP encRel₁ encNat) encUnary) encNat :=
        ComputableInPolyTime.binary_add.comp
          ((ComputableInPolyTime.binary_mul'
              (hnumVarsB.comp (ComputableInPolyTime.fst _ _)) (const d)).prod
            (ComputableInPolyTime.binary_mul'
              (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
              (const Bdom)))
      exact h1.prod h2
    have hrangeN : ComputableInPolyTime (fun F : PL.CSP Rel₁ ℕ => List.range F.numVars)
        (encCSP encRel₁ encNat) (encList encUnary) := by fun_prop
    have hdomG : ComputableInPolyTime
        (fun F : PL.CSP Rel₁ ℕ => (List.range F.numVars).flatMap fun v =>
          domBodyTpl.relabel (mapPort (varBlock v) (F.numVars * d + v * Bdom)))
        (encCSP encRel₁ encNat) (encCSP encRel₂ encNat) :=
      flatMapWithInput (encA := encUnary) hrangeN
        (hrelabelTpl.comp (hdomArg.prod (const domBodyTpl)))
    have hdomE : ComputableInPolyTime
        (fun F : PL.CSP Rel₁ ℕ => (List.range F.numVars).flatMap fun v =>
          domEqTpl.map fun p =>
            (mapPort (varBlock v) (F.numVars * d + v * Bdom) p.1,
             mapPort (varBlock v) (F.numVars * d + v * Bdom) p.2))
        (encCSP encRel₁ encNat) (encList (encPair encNat encNat)) :=
      flatMapWithInput (encA := encUnary) hrangeN
        (hmapEqTpl.comp (hdomArg.prod (const domEqTpl)))
    have hzip : ComputableInPolyTime (fun F : PL.CSP Rel₁ ℕ => F.denseRelabel.zipIdx)
        (encCSP encRel₁ encNat) (encList (encPair (encConstraint encRel₁ encNat) encUnary)) :=
      (ComputableInPolyTime.zipIdx _).comp hFd
    have hrelArg : ComputableInPolyTime
        (fun x : PL.CSP Rel₁ ℕ × (Constraint Rel₁ ℕ × ℕ) =>
          (x.2.1.scope.flatMap varBlock, x.1.numVars * d + x.1.numVars * Bdom + x.2.2 * Brel))
        (encPair (encCSP encRel₁ encNat) (encPair (encConstraint encRel₁ encNat) encUnary))
        (encPair (encList encNat) encNat) := by
      have hsc : ComputableInPolyTime
          (fun x : PL.CSP Rel₁ ℕ × (Constraint Rel₁ ℕ × ℕ) => x.2.1.scope.flatMap varBlock)
          (encPair (encCSP encRel₁ encNat) (encPair (encConstraint encRel₁ encNat) encUnary))
          (encList encNat) :=
        flatMapWithInput (encA := encNat) (by fun_prop)
          (hvarBlock.comp (ComputableInPolyTime.snd _ _))
      have hoff : ComputableInPolyTime
          (fun x : PL.CSP Rel₁ ℕ × (Constraint Rel₁ ℕ × ℕ) =>
            x.1.numVars * d + x.1.numVars * Bdom + x.2.2 * Brel)
          (encPair (encCSP encRel₁ encNat) (encPair (encConstraint encRel₁ encNat) encUnary))
          encNat := by
        have hN := hnumVarsB.comp (ComputableInPolyTime.fst (encCSP encRel₁ encNat)
          (encPair (encConstraint encRel₁ encNat) encUnary))
        have hidx : ComputableInPolyTime
            (fun x : PL.CSP Rel₁ ℕ × (Constraint Rel₁ ℕ × ℕ) => x.2.2)
            (encPair (encCSP encRel₁ encNat) (encPair (encConstraint encRel₁ encNat) encUnary))
            encNat :=
          ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
        exact ComputableInPolyTime.binary_add.comp
          ((ComputableInPolyTime.binary_add.comp
            ((ComputableInPolyTime.binary_mul' hN (const d)).prod
             (ComputableInPolyTime.binary_mul' hN (const Bdom)))).prod
            (ComputableInPolyTime.binary_mul' hidx (const Brel)))
      exact hsc.prod hoff
    have hrelBodyLookup : ComputableInPolyTime
        (fun x : PL.CSP Rel₁ ℕ × (Constraint Rel₁ ℕ × ℕ) => relBodyTpl x.2.1.rel)
        (encPair (encCSP encRel₁ encNat) (encPair (encConstraint encRel₁ encNat) encUnary))
        (encCSP encRel₂ encPort) :=
      (of_finite relBodyTpl).comp (by fun_prop)
    have hrelEqLookup : ComputableInPolyTime
        (fun x : PL.CSP Rel₁ ℕ × (Constraint Rel₁ ℕ × ℕ) => relEqTpl x.2.1.rel)
        (encPair (encCSP encRel₁ encNat) (encPair (encConstraint encRel₁ encNat) encUnary))
        (encList (encPair encPort encPort)) :=
      (of_finite relEqTpl).comp (by fun_prop)
    have hrelG : ComputableInPolyTime
        (fun F : PL.CSP Rel₁ ℕ => F.denseRelabel.zipIdx.flatMap fun (c, idx) =>
          (relBodyTpl c.rel).relabel
            (mapPort (c.scope.flatMap varBlock)
              (F.numVars * d + F.numVars * Bdom + idx * Brel)))
        (encCSP encRel₁ encNat) (encCSP encRel₂ encNat) :=
      flatMapWithInput (encA := encPair (encConstraint encRel₁ encNat) encUnary) hzip
        (hrelabelTpl.comp (hrelArg.prod hrelBodyLookup))
    have hrelE : ComputableInPolyTime
        (fun F : PL.CSP Rel₁ ℕ => F.denseRelabel.zipIdx.flatMap fun (c, idx) =>
          (relEqTpl c.rel).map fun p =>
            (mapPort (c.scope.flatMap varBlock)
                (F.numVars * d + F.numVars * Bdom + idx * Brel) p.1,
             mapPort (c.scope.flatMap varBlock)
                (F.numVars * d + F.numVars * Bdom + idx * Brel) p.2))
        (encCSP encRel₁ encNat) (encList (encPair encNat encNat)) :=
      flatMapWithInput (encA := encPair (encConstraint encRel₁ encNat) encUnary) hzip
        (hmapEqTpl.comp (hrelArg.prod hrelEqLookup))
    have hraw : ComputableInPolyTime compileRaw (encCSP encRel₁ encNat)
        (encPair (encCSP encRel₂ encNat) (encList (encPair encNat encNat))) :=
      (listAppend' hdomG hrelG).prod (listAppend' hdomE hrelE)
    exact (computableInPolyTime_validArity encRel₁ arity₁).ite
      ((computableInPolyTime_elimEqualities encRel₂).comp hraw) (const reject)
  -- Step 2: Semantic correctness of `compile`.
  refine ⟨compile, hpoly, fun F => ?_⟩
  dsimp only [compile]
  split_ifs with hv
  · have hw : F.WellFormed arity₁ := (PL.CSP.validArity_eq_true_iff arity₁ F).mp hv
    have hwf_raw : (compileRaw F).1.WellFormed arity₂ := by
      intro c hc
      rcases List.mem_append.mp hc with hdom | hrel
      · obtain ⟨v, _, hvmem⟩ := List.mem_flatMap.mp hdom
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hvmem
        obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.mp hc₀
        simpa [Constraint.relabel] using gDom.wellFormed c₁ hc₁
      · obtain ⟨⟨c₀, idx⟩, _, hmem⟩ := List.mem_flatMap.mp hrel
        obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.mp hmem
        obtain ⟨c₂, hc₂, rfl⟩ := List.mem_map.mp hc₁
        simpa [Constraint.relabel] using (gRel c₀.rel).wellFormed c₂ hc₂
    have hwf_out : (elimEqualities (compileRaw F).1 (compileRaw F).2).WellFormed arity₂ :=
      wellFormed_elimEqualities arity₂ _ _ hwf_raw
    rw [FiniteCSPSAT, FiniteCSPSAT, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      and_iff_right hw, and_iff_right hwf_out,
      satisfiable_elimEqualities_iff, ← satisfiable_denseRelabel_iff sem₁ F]
    let Fd := F.denseRelabel
    let N := F.numVars
    have hFd_w : Fd.WellFormed arity₁ := (wellFormed_denseRelabel_iff arity₁ F).mpr hw
    have hFd_vars : ∀ c ∈ Fd, ∀ v ∈ c.scope, v < N := fun c hc v hv => by
      have : v ∈ Fd.vars.toFinset := List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c, hc, hv⟩)
      rw [PL.CSP.vars_denseRelabel_toFinset] at this
      exact Finset.mem_range.mp this
    -- Key lookup lemmas for `varBlock` and `scope.flatMap varBlock`.
    have hget_varBlock (v : ℕ) (j : Fin d) : (varBlock v).getD j.val 0 = v * d + j.val := by
      rw [List.getD_eq_getElem _ _ (by simp [varBlock, j.isLt])]
      simp [varBlock]
    have hget_flatBlock (scope : List ℕ) (i : ℕ) (hi : i < scope.length) (j : Fin d) :
        (scope.flatMap varBlock).getD (i * d + j.val) 0 = scope[i] * d + j.val := by
      have hlen_each : ∀ x ∈ scope, (varBlock x).length = d := fun x _ => by simp [varBlock]
      have hlen_flat : (scope.flatMap varBlock).length = scope.length * d := by
        rw [List.length_flatMap]
        have hmap : scope.map (fun x => (varBlock x).length) = List.replicate scope.length d := by
          refine List.ext_getElem (by simp) fun k hk1 hk2 => by simp [varBlock]
        rw [hmap, List.sum_replicate, smul_eq_mul]
      have hlt : i * d + j.val < (scope.flatMap varBlock).length := by
        rw [hlen_flat]
        calc i * d + j.val < i * d + d := Nat.add_lt_add_left j.isLt _
          _ = (i + 1) * d := by rw [Nat.succ_mul]
          _ ≤ scope.length * d := Nat.mul_le_mul_right d hi
      rw [List.getD_eq_getElem _ _ hlt]
      induction scope generalizing i with
      | nil => simp at hi
      | cons a tl ih =>
        cases i with
        | zero =>
          simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
          have hj_lt : j.val < (varBlock a).length := by simp [varBlock, j.isLt]
          rw [List.getElem_append_left hj_lt]
          simp [varBlock]
        | succ i' =>
          have hi' : i' < tl.length := Nat.lt_of_succ_lt_succ hi
          have hge : (varBlock a).length ≤ (i' + 1) * d + j.val := by
            simp only [varBlock, List.length_map, List.length_range]
            have : 1 * d ≤ (i' + 1) * d := Nat.mul_le_mul_right d (Nat.succ_pos i')
            omega
          simp only [List.flatMap_cons, List.getElem_cons_succ]
          rw [List.getElem_append_right hge]
          have hsub : (i' + 1) * d + j.val - (varBlock a).length = i' * d + j.val := by
            simp only [varBlock, List.length_map, List.length_range]
            rw [Nat.succ_mul]
            omega
          have hih := ih i' hi' (fun x hx => hlen_each x (List.mem_cons_of_mem a hx))
          simp only [hsub]
          have hlen_tl : (tl.flatMap varBlock).length = tl.length * d := by
            rw [List.length_flatMap]
            have hmap : tl.map (fun x => (varBlock x).length) = List.replicate tl.length d :=
              List.ext_getElem (by simp) fun k hk1 hk2 => by simp [varBlock]
            rw [hmap, List.sum_replicate, smul_eq_mul]
          have hlt' : i' * d + j.val < (tl.flatMap varBlock).length := by
            rw [hlen_tl]
            calc i' * d + j.val < i' * d + d := Nat.add_lt_add_left j.isLt _
              _ = (i' + 1) * d := by rw [Nat.succ_mul]
              _ ≤ tl.length * d := Nat.mul_le_mul_right d hi'
          have hih' := hih hlen_tl hlt'
          exact hih'
    -- Evaluate instantiated gadget templates cleanly.
    have heval_tpl {k : ℕ} {R : Set (Fin k → D₂)} (g : PPEqGadget arity₂ sem₂ R)
        (freeVars : List ℕ) (auxBase : ℕ) (τ : ℕ → D₂) :
        ((g.bodyTemplate.relabel (mapPort freeVars auxBase)).eval sem₂ τ = true ∧
          ∀ p ∈ g.eqTemplate.map fun q =>
            (mapPort freeVars auxBase q.1, mapPort freeVars auxBase q.2), τ p.1 = τ p.2) ↔
        (g.body.eval sem₂
            (Sum.elim (fun i : Fin k => τ (freeVars.getD i.val 0))
              (fun j : Fin g.numAux => τ (auxBase + j.val))) = true ∧
          ∀ p ∈ g.equalities,
            Sum.elim (fun i : Fin k => τ (freeVars.getD i.val 0))
              (fun j : Fin g.numAux => τ (auxBase + j.val)) p.1 =
            Sum.elim (fun i : Fin k => τ (freeVars.getD i.val 0))
              (fun j : Fin g.numAux => τ (auxBase + j.val)) p.2) := by
      have hcomp : τ ∘ mapPort freeVars auxBase ∘
          Sum.elim (fun i : Fin k => (false, i.val)) (fun j : Fin g.numAux => (true, j.val)) =
          Sum.elim (fun i : Fin k => τ (freeVars.getD i.val 0))
            (fun j : Fin g.numAux => τ (auxBase + j.val)) := by
        funext x; cases x <;> rfl
      constructor
      · rintro ⟨hb, he⟩
        refine ⟨?_, fun p hp => ?_⟩
        · rw [PPEqGadget.bodyTemplate, PL.CSP.eval_relabel, PL.CSP.eval_relabel] at hb
          rwa [Function.comp_assoc, hcomp] at hb
        · have hmem : (mapPort freeVars auxBase
              (Sum.elim (fun i : Fin k => (false, i.val))
                (fun j : Fin g.numAux => (true, j.val)) p.1),
            mapPort freeVars auxBase
              (Sum.elim (fun i : Fin k => (false, i.val))
                (fun j : Fin g.numAux => (true, j.val)) p.2)) ∈
              g.eqTemplate.map fun q =>
                (mapPort freeVars auxBase q.1, mapPort freeVars auxBase q.2) :=
            List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩
          have h := he _ hmem
          have h1 := congrFun hcomp p.1
          have h2 := congrFun hcomp p.2
          exact h1.symm.trans (h.trans h2)
      · rintro ⟨hb, he⟩
        refine ⟨?_, fun p hp => ?_⟩
        · rw [PPEqGadget.bodyTemplate, PL.CSP.eval_relabel, PL.CSP.eval_relabel,
            Function.comp_assoc, hcomp]
          exact hb
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hq
          have h := he p₀ hp₀
          have h1 := congrFun hcomp p₀.1
          have h2 := congrFun hcomp p₀.2
          exact h1.trans (h.trans h2.symm)
    constructor
    · -- Forward: a satisfying assignment `σ` of `Fd` lifts to `τ` satisfying `compileRaw F`.
      rintro ⟨σ, hσ⟩
      choose lift hliftDom hliftCoord using fun v : ℕ => I.surj (σ v)
      choose bDom hbDomBody hbDomEq using fun v : ℕ => (gDom.correct (lift v)).mp (hliftDom v)
      have hrelSat (idx : ℕ) (hi : idx < Fd.length) :
          (fun p : Fin (arity₁ Fd[idx].rel * d) =>
            let pr := finProdFinEquiv.symm p
            lift (Fd[idx].scope[pr.1.val]'(by
              have := hFd_w Fd[idx] (List.getElem_mem hi); omega)) pr.2) ∈
          interpPreimage I.dom I.coord (langRelation arity₁ sem₁ Fd[idx].rel) := by
        have hlen := hFd_w Fd[idx] (List.getElem_mem hi)
        refine ⟨fun i => ?_, ?_⟩
        · have heq : (fun j : Fin d =>
              lift (Fd[idx].scope[(finProdFinEquiv.symm (finProdFinEquiv (i, j))).1.val]'(by
                omega)) (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2) =
              lift (Fd[idx].scope[i.val]'(by omega)) := by
            funext j; simp only [Equiv.symm_apply_apply]
          rw [heq]
          exact hliftDom _
        · have hceval := (List.all_eq_true.mp hσ) Fd[idx] (List.getElem_mem hi)
          have hsc : List.ofFn (fun i : Fin (arity₁ Fd[idx].rel) =>
              I.coord fun j : Fin d =>
                lift (Fd[idx].scope[(finProdFinEquiv.symm (finProdFinEquiv (i, j))).1.val]'(by
                  omega)) (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2) =
              Fd[idx].scope.map σ := by
            refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
            rw [List.length_map] at hi2
            simp only [List.getElem_ofFn, List.getElem_map]
            have hblk : (fun j : Fin d =>
                lift (Fd[idx].scope[(finProdFinEquiv.symm
                  (finProdFinEquiv (⟨i, by simpa using hi1⟩, j))).1.val]'(by
                    simp only [Equiv.symm_apply_apply]; exact hi2))
                  (finProdFinEquiv.symm
                    (finProdFinEquiv (⟨i, by simpa using hi1⟩, j))).2) =
                lift (Fd[idx].scope[i]'hi2) := by
              funext j; simp only [Equiv.symm_apply_apply]
            exact (congrArg I.coord hblk).trans (hliftCoord _)
          change sem₁ Fd[idx].rel _ = true
          rw [hsc]
          exact hceval
      choose bRel hbRelBody hbRelEq using fun idx (hi : idx < Fd.length) =>
        ((gRel Fd[idx].rel).correct _).mp (hrelSat idx hi)
      let d₂ : D₂ := (I.surj (Classical.arbitrary D₁)).choose ⟨0, hd⟩
      let τ : ℕ → D₂ := fun x =>
        if h1 : x < N * d then
          lift (x / d) ⟨x % d, Nat.mod_lt x hd⟩
        else if h2 : x < N * d + N * Bdom then
          let y := x - N * d
          if hB : 0 < Bdom then
            bDom (y / Bdom) ⟨y % Bdom, Nat.mod_lt y hB⟩
          else d₂
        else
          let y := x - (N * d + N * Bdom)
          if hB : 0 < Brel then
            if hi : y / Brel < Fd.length then
              if hq : y % Brel < (gRel Fd[y / Brel].rel).numAux then
                bRel (y / Brel) hi ⟨y % Brel, hq⟩
              else d₂
            else d₂
          else d₂
      have hτ_var (v : ℕ) (hv : v < N) (j : Fin d) : τ (v * d + j.val) = lift v j := by
        have hlt1 : v * d + j.val < N * d :=
          (Nat.add_lt_add_left j.isLt _).trans_le
            (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right d hv)
        have hdiv : (v * d + j.val) / d = v := by
          rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
        have hmod : (v * d + j.val) % d = j.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        simp only [τ, hlt1, ↓reduceDIte, hdiv, hmod, Fin.eta]
      have hτ_domAux (v : ℕ) (hv : v < N) (q : Fin Bdom) :
          τ (N * d + v * Bdom + q.val) = bDom v q := by
        have hB : 0 < Bdom := Nat.zero_lt_of_lt q.isLt
        have hlt2 : N * d + v * Bdom + q.val < N * d + N * Bdom := by
          have : v * Bdom + q.val < N * Bdom :=
            (Nat.add_lt_add_left q.isLt _).trans_le
              (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right Bdom hv)
          omega
        have hnot1 : ¬ (N * d + v * Bdom + q.val < N * d) := by omega
        have hsub : N * d + v * Bdom + q.val - N * d = v * Bdom + q.val := by omega
        have hdiv : (v * Bdom + q.val) / Bdom = v := by
          rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt q.isLt, Nat.add_zero]
        have hmod : (v * Bdom + q.val) % Bdom = q.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt q.isLt]
        simp only [τ, hnot1, hlt2, hB, ↓reduceDIte, hsub, hdiv, hmod, Fin.eta]
      have hτ_relAux (idx : ℕ) (hi : idx < Fd.length) (q : Fin (gRel Fd[idx].rel).numAux) :
          τ (N * d + N * Bdom + idx * Brel + q.val) = bRel idx hi q := by
        have hqB : q.val < Brel := q.isLt.trans_le (hBrel Fd[idx].rel)
        have hB : 0 < Brel := Nat.zero_lt_of_lt hqB
        have hnot1 : ¬ (N * d + N * Bdom + idx * Brel + q.val < N * d) := by omega
        have hnot2 : ¬ (N * d + N * Bdom + idx * Brel + q.val < N * d + N * Bdom) := by omega
        have hsub : N * d + N * Bdom + idx * Brel + q.val - (N * d + N * Bdom) =
            idx * Brel + q.val := by omega
        have hdiv : (idx * Brel + q.val) / Brel = idx := by
          rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt hqB, Nat.add_zero]
        have hmod : (idx * Brel + q.val) % Brel = q.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hqB]
        have hmatch : ∀ a b, a = idx → b = q.val →
            (if hi' : a < Fd.length then
              if hq' : b < (gRel Fd[a].rel).numAux then bRel a hi' ⟨b, hq'⟩ else d₂
            else d₂) = bRel idx hi q := by
          rintro _ _ rfl rfl
          simp [hi, q.isLt]
        have hdiv' : (N * d + N * Bdom + idx * Brel + q.val - (N * d + N * Bdom)) / Brel = idx := by
          rw [hsub, hdiv]
        have hmod' : (N * d + N * Bdom + idx * Brel + q.val - (N * d + N * Bdom)) % Brel =
            q.val := by
          rw [hsub, hmod]
        simp only [τ, hnot1, hnot2, hB, ↓reduceDIte]
        exact hmatch _ _ hdiv' hmod'
      have hdomPair (v : ℕ) (hv : v < N) :
          ((domBodyTpl.relabel (mapPort (varBlock v) (N * d + v * Bdom))).eval sem₂ τ = true ∧
           ∀ p ∈ domEqTpl.map fun q =>
             (mapPort (varBlock v) (N * d + v * Bdom) q.1,
              mapPort (varBlock v) (N * d + v * Bdom) q.2), τ p.1 = τ p.2) := by
        rw [heval_tpl gDom]
        have hf1 : (fun j : Fin d => τ ((varBlock v).getD j.val 0)) = lift v :=
          funext fun j => by rw [hget_varBlock, hτ_var v hv j]
        have hf2 : (fun q : Fin Bdom => τ (N * d + v * Bdom + q.val)) = bDom v :=
          funext fun q => hτ_domAux v hv q
        rw [hf1, hf2]
        exact ⟨hbDomBody v, hbDomEq v⟩
      have hrelPair (idx : ℕ) (hi : idx < Fd.length) :
          (((relBodyTpl Fd[idx].rel).relabel
              (mapPort (Fd[idx].scope.flatMap varBlock)
                (N * d + N * Bdom + idx * Brel))).eval sem₂ τ = true ∧
           ∀ p ∈ (relEqTpl Fd[idx].rel).map fun q =>
             (mapPort (Fd[idx].scope.flatMap varBlock)
                (N * d + N * Bdom + idx * Brel) q.1,
              mapPort (Fd[idx].scope.flatMap varBlock)
                (N * d + N * Bdom + idx * Brel) q.2), τ p.1 = τ p.2) := by
        rw [heval_tpl (gRel Fd[idx].rel)]
        have hlen := hFd_w Fd[idx] (List.getElem_mem hi)
        have hf1 : (fun p : Fin (arity₁ Fd[idx].rel * d) =>
            τ ((Fd[idx].scope.flatMap varBlock).getD p.val 0)) =
            fun p : Fin (arity₁ Fd[idx].rel * d) =>
              let pr := finProdFinEquiv.symm p
              lift (Fd[idx].scope[pr.1.val]'(by omega)) pr.2 := by
          funext p
          obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
          have hval : (finProdFinEquiv (i, j)).val = i.val * d + j.val := by
            simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
            rw [Nat.add_comm, Nat.mul_comm]
          have hi_lt : i.val < Fd[idx].scope.length := by omega
          have hv_lt : Fd[idx].scope[i.val]'hi_lt < N :=
            hFd_vars Fd[idx] (List.getElem_mem hi) _ (List.getElem_mem hi_lt)
          rw [hval, hget_flatBlock Fd[idx].scope i.val hi_lt j, hτ_var _ hv_lt j]
          simp only [Equiv.symm_apply_apply]
        have hf2 : (fun q : Fin (gRel Fd[idx].rel).numAux =>
            τ (N * d + N * Bdom + idx * Brel + q.val)) = bRel idx hi :=
          funext fun q => hτ_relAux idx hi q
        rw [hf1, hf2]
        exact ⟨hbRelBody idx hi, hbRelEq idx hi⟩
      refine ⟨τ, ?_, ?_⟩
      · rw [PL.CSP.eval, List.all_append, Bool.and_eq_true]
        constructor
        · rw [List.all_flatMap, List.all_eq_true]
          intro v hv
          exact (hdomPair v (List.mem_range.mp hv)).1
        · rw [List.all_flatMap, List.all_eq_true, List.forall_mem_zipIdx']
          intro idx hi
          exact (hrelPair idx hi).1
      · intro p hp
        rcases List.mem_append.mp hp with hd' | hr'
        · obtain ⟨v, hv, hpv⟩ := List.mem_flatMap.mp hd'
          exact (hdomPair v (List.mem_range.mp hv)).2 p hpv
        · obtain ⟨⟨c, idx⟩, hmem, hpc⟩ := List.mem_flatMap.mp hr'
          obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
          have hk' : k < Fd.length := by simpa using hk
          have hpair : (Fd[k], k) = (c, idx) := by simpa using hget
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hpair
          exact (hrelPair k hk').2 p hpc
    · -- Backward: a satisfying assignment `τ` of `compileRaw F` projects to `σ` satisfying `Fd`.
      rintro ⟨τ, hτG, hτE⟩
      rw [PL.CSP.eval, List.all_append, Bool.and_eq_true] at hτG
      let σ : ℕ → D₁ := fun v => I.coord fun j : Fin d => τ (v * d + j.val)
      refine ⟨σ, ?_⟩
      rw [PL.CSP.eval, List.all_eq_true, List.forall_mem_iff_getElem]
      intro idx hi
      have hlen := hFd_w Fd[idx] (List.getElem_mem hi)
      have hbody : ((relBodyTpl Fd[idx].rel).relabel
          (mapPort (Fd[idx].scope.flatMap varBlock)
            (N * d + N * Bdom + idx * Brel))).eval sem₂ τ = true := by
        have hmain := hτG.2
        rw [List.all_flatMap, List.all_eq_true, List.forall_mem_zipIdx'] at hmain
        exact hmain idx hi
      have heq : ∀ p ∈ (relEqTpl Fd[idx].rel).map fun q =>
          (mapPort (Fd[idx].scope.flatMap varBlock) (N * d + N * Bdom + idx * Brel) q.1,
           mapPort (Fd[idx].scope.flatMap varBlock) (N * d + N * Bdom + idx * Brel) q.2),
          τ p.1 = τ p.2 := fun p hp =>
        hτE p (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨(Fd[idx], idx),
            List.mem_iff_getElem.mpr ⟨idx, by simp [hi], by simp [Fd]⟩, hp⟩))
      have hsat := (heval_tpl (gRel Fd[idx].rel) _ _ τ).mp ⟨hbody, heq⟩
      have hpre := ((gRel Fd[idx].rel).correct _).mpr ⟨_, hsat⟩
      have hmemR := hpre.2
      have hsc : List.ofFn (fun i : Fin (arity₁ Fd[idx].rel) =>
          I.coord fun j : Fin d =>
            τ ((Fd[idx].scope.flatMap varBlock).getD (finProdFinEquiv (i, j)).val 0)) =
          Fd[idx].scope.map σ := by
        refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
        rw [List.length_map] at hi2
        simp only [List.getElem_ofFn, List.getElem_map, σ]
        apply congrArg I.coord
        funext j
        have hval : (finProdFinEquiv ((⟨i, by omega⟩ : Fin (arity₁ Fd[idx].rel)), j)).val =
            i * d + j.val := by
          simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
          rw [Nat.add_comm, Nat.mul_comm]
        rw [hval, hget_flatBlock Fd[idx].scope i hi2 j]
      change sem₁ Fd[idx].rel (Fd[idx].scope.map σ) = true
      rw [← hsc]
      exact hmemR
  · have hnotw : ¬ F.WellFormed arity₁ := mt (PL.CSP.validArity_eq_true_iff arity₁ F).mpr hv
    have hbad : ¬ reject.WellFormed arity₂ := PL.CSP.not_wellFormed_malformedReject arity₂ r₂
    simp [FiniteCSPSAT, hnotw, hbad]

/-- **Polynomial-time reducibility from pp-definitions:** if every relation of `(arity₁, sem₁)`
is pp-definable in `(arity₂, sem₂)` on the same domain `D`, then `CSP(Γ₁) ≤_p CSP(Γ₂)`. -/
theorem polyTimeReducible_of_ppDefinable {D : Type*} [Nonempty D]
    {Rel₁ Rel₂ : Type} [Finite Rel₁] [Finite Rel₂] [Nonempty Rel₂]
    (encRel₁ : Rel₁ ↪ List Bool) (encRel₂ : Rel₂ ↪ List Bool)
    (arity₁ : Rel₁ → ℕ) (sem₁ : Rel₁ → List D → Bool)
    (arity₂ : Rel₂ → ℕ) (sem₂ : Rel₂ → List D → Bool)
    (h : langRelFamily arity₁ sem₁ ≤ PPClosure (langRelFamily arity₂ sem₂)) :
    PolyTimeReducible (encCSP encRel₁ encNat) (encCSP encRel₂ encNat)
      (FiniteCSPSAT arity₁ sem₁) (FiniteCSPSAT arity₂ sem₂) :=
  polyTimeReducible_of_ppInterpretation encRel₁ encRel₂ arity₁ sem₁ arity₂ sem₂
    (PPInterpretation.of_ppDefinable h)

/-- **Polymorphism-containment reducibility (Jeavons's Theorem):** on a finite nonempty domain `D`,
whenever `Pol(Γ₂) ≤ Pol(Γ₁)`, `CSP(Γ₁)` reduces in native polynomial time to `CSP(Γ₂)`. -/
theorem polyTimeReducible_of_pol_le {D : Type*} [Finite D] [Nonempty D]
    {Rel₁ Rel₂ : Type} [Finite Rel₁] [Finite Rel₂] [Nonempty Rel₂]
    (encRel₁ : Rel₁ ↪ List Bool) (encRel₂ : Rel₂ ↪ List Bool)
    (arity₁ : Rel₁ → ℕ) (sem₁ : Rel₁ → List D → Bool)
    (arity₂ : Rel₂ → ℕ) (sem₂ : Rel₂ → List D → Bool)
    (hpol : Pol (langRelFamily arity₂ sem₂) ≤ Pol (langRelFamily arity₁ sem₁)) :
    PolyTimeReducible (encCSP encRel₁ encNat) (encCSP encRel₂ encNat)
      (FiniteCSPSAT arity₁ sem₁) (FiniteCSPSAT arity₂ sem₂) := by
  have hpp : langRelFamily arity₁ sem₁ ≤ PPClosure (langRelFamily arity₂ sem₂) := by
    rw [← PPDefinable.inv_pol_eq_ppClosure]
    exact (le_inv_pol (langRelFamily arity₁ sem₁)).trans (inv_antitone hpol)
  exact polyTimeReducible_of_ppDefinable encRel₁ encRel₂ arity₁ sem₁ arity₂ sem₂ hpp

end Cslib.Complexity.CSP
