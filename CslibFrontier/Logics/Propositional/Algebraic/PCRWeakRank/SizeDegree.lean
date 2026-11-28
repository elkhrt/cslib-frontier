/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.PCR
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Composition
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Tseitin
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.TseitinExpander
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Combinatorics.Expander.MultigraphExistence
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Foundations.Data.MvPolynomial.Support
import CslibFrontier.Logics.Propositional.Algebraic.CNF.Parity
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial Calculus with Resolution: degree preservation and size–degree tradeoffs

This module develops general Polynomial Calculus with Resolution (PCR) over commutative rings
and fields with twin variables `X (v, true)` and `X (v, false)`, Boolean axioms
`X l ^ 2 - X l`, and complementarity axioms `X (v, true) + X (v, false) - 1`.

## Main definitions

* `Cslib.Logic.PL.PCR.RefutableInDegree`, `Cslib.Logic.PL.PCR.RefutableInSize`: PCR refutability
  in bounded degree or monomial size for general twin-variable polynomial systems.
* `Cslib.Logic.PL.PCR.eliminateTwin`: the degree-non-increasing algebra homomorphism substituting
  `X (v, true) ↦ X v` and `X (v, false) ↦ 1 - X v`.
* `Cslib.Logic.PL.PCR.embedPos`: the degree- and size-preserving embedding of single-variable
  polynomials into positive twin variables.
* `Cslib.Logic.PL.PCR.restrictPoly`: restriction of twin-variable polynomials by assigning a
  Boolean value to one variable (`X (v, b) ↦ 1`, `X (v, !b) ↦ 0`).
* `Cslib.Logic.PL.PCR.multilinearize`: the linear map reducing each monomial to its squarefree
  radical.

## Main results

* `Cslib.Logic.PL.PC.RefutableInDegree.of_pcr_eliminateTwin`: over any integral domain, twin
  variable elimination translates PCR refutations into single-variable PC refutations without
  increasing degree.
* `Cslib.Logic.PL.PCR.RefutableInDegree.of_restrict`: variable-restriction degree lifting for PCR.
* `Cslib.Logic.PL.PCR.exists_refutableInDegree_le_of_refutableInSize` and
  `Cslib.Logic.PL.PCR.exp_le_of_refutableInSize`: the PCR size–degree tradeoff and resulting
  exponential monomial-size lower bound from degree lower bounds.
* `Cslib.Logic.PL.Tseitin.minBalancedCut_le_two_mul_of_pcr_refutableInDegree`,
  `Cslib.Logic.PL.Tseitin.exp_le_of_pcr_refutableInSize`, and
  `Cslib.Logic.PL.CNF.exists_forall_pcr_tseitin_degree_and_size_lower_bound`: linear degree and
  exponential monomial-size lower bounds for PCR refutations of Tseitin formulas over fields of
  characteristic other than `2`.
-/

public section

namespace Cslib.Logic.PL

open MvPolynomial Finset
open Cslib.Logic.PL.Algebraic

/-! ### Zero-axiom elimination in Polynomial Calculus -/

namespace PC

variable {V R : Type*} [CommSemiring R]

private theorem exists_isProof_of_cons_zero {F ls : List (MvPolynomial V R)}
    (h : IsProof (0 :: F) ls) :
    ∃ ls', IsProof F ls' ∧ degree ls' ≤ degree ls ∧ ∀ p ∈ ls, p ≠ 0 → p ∈ ls' := by
  induction h with
  | nil => exact ⟨[], .nil, le_rfl, by simp⟩
  | @mem ls p _ hp ih =>
    obtain ⟨ls', hls', hdeg, hmem⟩ := ih
    rcases List.mem_cons.1 hp with rfl | hpF
    · refine ⟨ls', hls', hdeg.trans (by simp [degree_cons]), fun q hq hq0 => ?_⟩
      rcases List.mem_cons.1 hq with rfl | hqls
      · exact absurd rfl hq0
      · exact hmem q hqls hq0
    · refine ⟨p :: ls', hls'.mem hpF, ?_, fun q hq hq0 => ?_⟩
      · simp only [degree_cons]
        exact max_le_max_left _ hdeg
      · rcases List.mem_cons.1 hq with rfl | hqls
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem q hqls hq0)
  | @linear ls p q a b _ hp hq ih =>
    obtain ⟨ls', hls', hdeg, hmem⟩ := ih
    by_cases hr0 : C a * p + C b * q = 0
    · refine ⟨ls', hls', hdeg.trans (by simp [degree_cons]), fun r hr hr0' => ?_⟩
      rcases List.mem_cons.1 hr with rfl | hrls
      · exact absurd hr0 hr0'
      · exact hmem r hrls hr0'
    · have hproof : IsProof F ((C a * p + C b * q) :: ls') := by
        by_cases hp0 : p = 0
        · have hq0 : q ≠ 0 := fun hq0 => hr0 (by simp [hp0, hq0])
          have hq' := hmem q hq hq0
          have heq : C (0 : R) * q + C b * q = C a * p + C b * q := by simp [hp0]
          exact heq ▸ hls'.linear 0 b hq' hq'
        · by_cases hq0 : q = 0
          · have hp' := hmem p hp hp0
            have heq : C a * p + C (0 : R) * p = C a * p + C b * q := by simp [hq0]
            exact heq ▸ hls'.linear a 0 hp' hp'
          · exact hls'.linear a b (hmem p hp hp0) (hmem q hq hq0)
      refine ⟨(C a * p + C b * q) :: ls', hproof, ?_, fun r hr hr0' => ?_⟩
      · simp only [degree_cons]
        exact max_le_max_left _ hdeg
      · rcases List.mem_cons.1 hr with rfl | hrls
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem r hrls hr0')
  | @mulVar ls p v _ hp ih =>
    obtain ⟨ls', hls', hdeg, hmem⟩ := ih
    by_cases hr0 : X v * p = 0
    · refine ⟨ls', hls', hdeg.trans (by simp [degree_cons]), fun r hr hr0' => ?_⟩
      rcases List.mem_cons.1 hr with rfl | hrls
      · exact absurd hr0 hr0'
      · exact hmem r hrls hr0'
    · have hp0 : p ≠ 0 := fun hp0 => hr0 (by simp [hp0])
      refine ⟨(X v * p) :: ls', hls'.mulVar v (hmem p hp hp0), ?_, fun r hr hr0' => ?_⟩
      · simp only [degree_cons]
        exact max_le_max_left _ hdeg
      · rcases List.mem_cons.1 hr with rfl | hrls
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem r hrls hr0')

/-- Over a nontrivial commutative semiring, removing a redundant `0` axiom from the input list
preserves Polynomial Calculus refutability in the same degree. -/
theorem RefutableInDegree.of_cons_zero [Nontrivial R] {F : List (MvPolynomial V R)} {d : ℕ}
    (h : RefutableInDegree (0 :: F) d) : RefutableInDegree F d := by
  obtain ⟨ls, hls, h1, hdeg⟩ := h
  obtain ⟨ls', hls', hdeg', hmem⟩ := exists_isProof_of_cons_zero hls
  exact ⟨ls', hls', hmem 1 h1 one_ne_zero, hdeg'.trans hdeg⟩

end PC

/-! ### General PCR definitions, twin-variable elimination, and embeddings -/

namespace PCR

variable {V R : Type*}

/-- `F` has a PCR refutation of degree at most `d` over `R`. -/
@[expose] def RefutableInDegree [CommRing R] [Fintype V]
    (F : List (MvPolynomial (Literal V) R)) (d : ℕ) : Prop :=
  PC.RefutableInDegree (F ++ PCR.axioms V R) d

/-- `F` has a PCR refutation of monomial size at most `s` over `R`. -/
@[expose] def RefutableInSize [CommRing R] [Fintype V]
    (F : List (MvPolynomial (Literal V) R)) (s : ℕ) : Prop :=
  PC.RefutableInSize (F ++ PCR.axioms V R) s

/-- Twin-variable elimination: the `R`-algebra homomorphism substituting `X v` for `(v, true)`
and `1 - X v` for `(v, false)`. -/
@[expose] noncomputable def eliminateTwin (R : Type*) [CommRing R] :
    MvPolynomial (Literal V) R →ₐ[R] MvPolynomial V R :=
  aeval (Literal.truthPoly R)

/-- Embed single-variable polynomials into positive twin variables `v ↦ (v, true)`. -/
@[expose] noncomputable def embedPos (R : Type*) [CommSemiring R] :
    MvPolynomial V R →ₐ[R] MvPolynomial (Literal V) R :=
  rename fun v => (v, true)

section TwinElim

variable [CommRing R]

@[simp] theorem eliminateTwin_X_pos (v : V) :
    eliminateTwin R (X (v, true)) = (X v : MvPolynomial V R) := by
  simp [eliminateTwin, Literal.truthPoly]

@[simp] theorem eliminateTwin_X_neg (v : V) :
    eliminateTwin R (X (v, false)) = (1 - X v : MvPolynomial V R) := by
  simp [eliminateTwin, Literal.truthPoly]

@[simp] theorem eliminateTwin_complementAxiom (v : V) :
    eliminateTwin R (complementAxiom v : MvPolynomial (Literal V) R) = 0 := by
  simp [complementAxiom]

@[simp] theorem eliminateTwin_boolAxiom (l : Literal V) :
    eliminateTwin R (boolAxiom l : MvPolynomial (Literal V) R) = boolAxiom l.1 := by
  obtain ⟨v, b⟩ := l
  cases b
  · simp only [boolAxiom, map_sub, map_pow, eliminateTwin_X_neg]
    ring
  · simp only [boolAxiom, map_sub, map_pow, eliminateTwin_X_pos]

/-- Twin-variable elimination never increases total degree. -/
theorem totalDegree_eliminateTwin_le (p : MvPolynomial (Literal V) R) :
    (eliminateTwin R p).totalDegree ≤ p.totalDegree :=
  MvPolynomial.totalDegree_aeval_le (fun l => Literal.totalDegree_truthPoly_le l) p

/-- Embedding into positive twin variables is a right inverse to twin-variable elimination. -/
@[simp] theorem eliminateTwin_embedPos (p : MvPolynomial V R) :
    eliminateTwin R (embedPos R p) = p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [eliminateTwin, embedPos]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, hp]
    simp [embedPos]

/-- Embedding into positive twin variables maps Boolean axioms to positive-literal Boolean
axioms. -/
@[simp] theorem embedPos_boolAxiom (v : V) :
    embedPos R (boolAxiom v : MvPolynomial V R) = boolAxiom (v, true) := by
  simp [embedPos, boolAxiom]

/-- Embedding into positive twin variables preserves total degree. -/
theorem totalDegree_embedPos_le (p : MvPolynomial V R) :
    (embedPos R p).totalDegree ≤ p.totalDegree :=
  MvPolynomial.totalDegree_rename_le _ p

/-- Embedding into positive twin variables does not increase support cardinality. -/
theorem card_support_embedPos_le (p : MvPolynomial V R) :
    (embedPos R p).support.card ≤ p.support.card := by
  classical
  have hinj : Function.Injective (fun v : V => (v, true)) := fun _ _ h => (Prod.mk.inj h).1
  rw [embedPos, MvPolynomial.support_rename_of_injective hinj]
  exact Finset.card_image_le

/-- On a clause without duplicate literals, twin-variable elimination sends the squarefree PCR
clause polynomial to the standard Boolean clause polynomial. -/
theorem eliminateTwin_toPCRPoly_of_nodup [DecidableEq V] {c : Clause V} (hnd : c.Nodup) :
    eliminateTwin R (c.toPCRPoly R) = c.toBoolPoly R := by
  induction c with
  | nil => simp
  | cons l c ih =>
    obtain ⟨hl, hnd'⟩ := List.nodup_cons.1 hnd
    rw [Clause.toPCRPoly_cons_of_not_mem hl, map_mul, ih hnd', Clause.toBoolPoly_cons]
    congr 1
    rw [eliminateTwin, aeval_X, Literal.truthPoly_negate]

/-- Twin-variable elimination sends the PCR polynomial of an exclusion clause `Clause.exclude B y`
directly to its Boolean clause polynomial. -/
theorem eliminateTwin_toPCRPoly_exclude [DecidableEq V] (B : Finset V) (y : V → Bool) :
    eliminateTwin R ((Clause.exclude B y).toPCRPoly R) = (Clause.exclude B y).toBoolPoly R := by
  refine eliminateTwin_toPCRPoly_of_nodup ?_
  exact (Finset.nodup_toList B).map fun a b h => (Prod.mk.inj h).1

private theorem exists_pc_of_pcr_eliminateTwin [Fintype V] [IsDomain R]
    {F ls : List (MvPolynomial (Literal V) R)} {d : ℕ}
    (h : PC.IsProof (F ++ PCR.axioms V R) ls) (hd : PC.degree ls ≤ d) :
    ∃ ls', PC.IsProof (0 :: (F.map (eliminateTwin R) ++ boolAxioms V R)) ls' ∧
      PC.degree ls' ≤ d ∧ ∀ p ∈ ls, eliminateTwin R p ∈ ls' := by
  induction h with
  | nil => exact ⟨[], .nil, Nat.zero_le d, by simp⟩
  | @mem ls p _ hp ih =>
    rw [PC.degree_cons, max_le_iff] at hd
    obtain ⟨ls', hls', hdeg', hmem'⟩ := ih hd.2
    have hmemG : eliminateTwin R p ∈ 0 :: (F.map (eliminateTwin R) ++ boolAxioms V R) := by
      rcases List.mem_append.1 hp with hpF | hpA
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.2 ⟨p, hpF, rfl⟩))
      · rcases List.mem_append.1 hpA with hpC | hpB
        · obtain ⟨v, _, rfl⟩ := List.mem_map.1 hpC
          simp only [eliminateTwin_complementAxiom, List.mem_cons, true_or]
        · obtain ⟨l, rfl⟩ := Algebraic.mem_boolAxioms.1 hpB
          refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
          rw [eliminateTwin_boolAxiom]
          exact boolAxiom_mem_boolAxioms l.1
    refine ⟨eliminateTwin R p :: ls', hls'.mem hmemG, ?_, fun q hq => ?_⟩
    · rw [PC.degree_cons, max_le_iff]
      exact ⟨(totalDegree_eliminateTwin_le p).trans hd.1, hdeg'⟩
    · rcases List.mem_cons.1 hq with rfl | hqls
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hmem' q hqls)
  | @linear ls p q a b _ hp hq ih =>
    rw [PC.degree_cons, max_le_iff] at hd
    obtain ⟨ls', hls', hdeg', hmem'⟩ := ih hd.2
    have heq : eliminateTwin R (C a * p + C b * q) =
        C a * eliminateTwin R p + C b * eliminateTwin R q := by
      simp [map_add, map_mul, eliminateTwin]
    refine ⟨eliminateTwin R (C a * p + C b * q) :: ls',
      heq ▸ hls'.linear a b (hmem' p hp) (hmem' q hq), ?_, fun r hr => ?_⟩
    · rw [PC.degree_cons, max_le_iff]
      exact ⟨(totalDegree_eliminateTwin_le _).trans hd.1, hdeg'⟩
    · rcases List.mem_cons.1 hr with rfl | hrls
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hmem' r hrls)
  | @mulVar ls p l _ hp ih =>
    rw [PC.degree_cons, max_le_iff] at hd
    obtain ⟨ls', hls', hdeg', hmem'⟩ := ih hd.2
    obtain ⟨v, b⟩ := l
    cases b with
    | true =>
      have heq : eliminateTwin R (X (v, true) * p) = X v * eliminateTwin R p := by
        simp [map_mul]
      refine ⟨eliminateTwin R (X (v, true) * p) :: ls',
        heq ▸ hls'.mulVar v (hmem' p hp), ?_, fun r hr => ?_⟩
      · rw [PC.degree_cons, max_le_iff]
        exact ⟨(totalDegree_eliminateTwin_le _).trans hd.1, hdeg'⟩
      · rcases List.mem_cons.1 hr with rfl | hrls
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem' r hrls)
    | false =>
      have heq : eliminateTwin R (X (v, false) * p) =
          C (1 : R) * eliminateTwin R p + C (-1 : R) * (X v * eliminateTwin R p) := by
        simp only [map_mul, eliminateTwin_X_neg, map_one, map_neg, one_mul, neg_one_mul]
        ring
      have hdegXv : (X v * eliminateTwin R p).totalDegree ≤ d := by
        by_cases hp0 : p = 0
        · simp [hp0]
        · have hpd : 1 + p.totalDegree ≤ d := by
            have := hd.1
            rw [totalDegree_mul_of_isDomain (X_ne_zero (v, false)) hp0, totalDegree_X] at this
            exact this
          calc (X v * eliminateTwin R p).totalDegree
              ≤ (X v : MvPolynomial V R).totalDegree + (eliminateTwin R p).totalDegree :=
                totalDegree_mul _ _
            _ ≤ 1 + p.totalDegree :=
                Nat.add_le_add (MvPolynomial.totalDegree_X_le v) (totalDegree_eliminateTwin_le p)
            _ ≤ d := hpd
      let ms := (X v * eliminateTwin R p) :: ls'
      have hms : PC.IsProof (0 :: (F.map (eliminateTwin R) ++ boolAxioms V R)) ms :=
        hls'.mulVar v (hmem' p hp)
      have hfinal : PC.IsProof (0 :: (F.map (eliminateTwin R) ++ boolAxioms V R))
          (eliminateTwin R (X (v, false) * p) :: ms) :=
        heq ▸ hms.linear 1 (-1) (List.mem_cons_of_mem _ (hmem' p hp)) List.mem_cons_self
      refine ⟨eliminateTwin R (X (v, false) * p) :: ms, hfinal, ?_, fun r hr => ?_⟩
      · simp only [ms, PC.degree_cons, max_le_iff]
        exact ⟨(totalDegree_eliminateTwin_le _).trans hd.1, hdegXv, hdeg'⟩
      · rcases List.mem_cons.1 hr with rfl | hrls
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmem' r hrls))

/-- **PCR-to-PC degree preservation**: over any integral domain (in particular any field), twin
variable elimination translates a degree-`d` PCR refutation into a degree-`d` single-variable PC
refutation. -/
theorem _root_.Cslib.Logic.PL.PC.RefutableInDegree.of_pcr_eliminateTwin [Fintype V] [IsDomain R]
    {F : List (MvPolynomial (Literal V) R)} {d : ℕ}
    (h : PC.RefutableInDegree (F ++ PCR.axioms V R) d) :
    PC.RefutableInDegree (F.map (eliminateTwin R) ++ boolAxioms V R) d := by
  obtain ⟨ls, hls, h1, hd⟩ := h
  obtain ⟨ls', hls', hd', hmem⟩ := exists_pc_of_pcr_eliminateTwin hls hd
  exact PC.RefutableInDegree.of_cons_zero ⟨ls', hls', by simpa using hmem 1 h1, hd'⟩

private theorem isProof_embedPos [Fintype V] {F ls : List (MvPolynomial V R)}
    (h : PC.IsProof (F ++ boolAxioms V R) ls) :
    PC.IsProof (F.map (embedPos R) ++ PCR.axioms V R) (ls.map (embedPos R)) := by
  induction h with
  | nil => exact .nil
  | @mem ls p _ hp ih =>
    refine ih.mem ?_
    rcases List.mem_append.1 hp with hpF | hpB
    · exact List.mem_append_left _ (List.mem_map.2 ⟨p, hpF, rfl⟩)
    · obtain ⟨v, rfl⟩ := Algebraic.mem_boolAxioms.1 hpB
      refine List.mem_append_right _ ?_
      rw [embedPos_boolAxiom]
      exact boolAxiom_mem_axioms (v, true)
  | @linear ls p q a b _ hp hq ih =>
    have heq : embedPos R (C a * p + C b * q) =
        C a * embedPos R p + C b * embedPos R q := by
      simp [embedPos, map_add, map_mul]
    rw [List.map_cons, heq]
    exact ih.linear a b (List.mem_map.2 ⟨p, hp, rfl⟩) (List.mem_map.2 ⟨q, hq, rfl⟩)
  | @mulVar ls p v _ hp ih =>
    have heq : embedPos R (X v * p) = X (v, true) * embedPos R p := by
      simp [embedPos, map_mul]
    rw [List.map_cons, heq]
    exact ih.mulVar (v, true) (List.mem_map.2 ⟨p, hp, rfl⟩)

/-- **PC-to-PCR degree preservation**: any degree-`d` single-variable PC refutation embeds into a
degree-`d` PCR refutation via positive twin variables. -/
theorem RefutableInDegree.of_pc [Fintype V] {F : List (MvPolynomial V R)} {d : ℕ}
    (h : PC.RefutableInDegree (F ++ boolAxioms V R) d) :
    PCR.RefutableInDegree (F.map (embedPos R)) d := by
  obtain ⟨ls, hls, h1, hd⟩ := h
  refine ⟨ls.map (embedPos R), isProof_embedPos hls, List.mem_map.2 ⟨1, h1, map_one _⟩, ?_⟩
  rw [PC.degree_le_iff] at hd ⊢
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
  exact (totalDegree_embedPos_le p).trans (hd p hp)

/-- **PC-to-PCR size preservation**: any monomial-size-`s` single-variable PC refutation embeds
into a PCR refutation of monomial size at most `s`. -/
theorem RefutableInSize.of_pc [Fintype V] {F : List (MvPolynomial V R)} {s : ℕ}
    (h : PC.RefutableInSize (F ++ boolAxioms V R) s) :
    PCR.RefutableInSize (F.map (embedPos R)) s := by
  obtain ⟨ls, hls, h1, hs⟩ := h
  refine ⟨ls.map (embedPos R), isProof_embedPos hls, List.mem_map.2 ⟨1, h1, map_one _⟩, ?_⟩
  have hle : ∀ ms : List (MvPolynomial V R), PC.size (ms.map (embedPos R)) ≤ PC.size ms := by
    intro ms
    induction ms with
    | nil => simp
    | cons p ms ih =>
      simp only [List.map_cons, PC.size_cons]
      exact Nat.add_le_add (card_support_embedPos_le p) ih
  exact (hle ls).trans hs

/-- Over an integral domain, a single-variable polynomial system and its positive-variable PCR
embedding have the exact same refutation degree. -/
theorem refutableInDegree_embedPos_iff [Fintype V] [IsDomain R]
    {F : List (MvPolynomial V R)} {d : ℕ} :
    PCR.RefutableInDegree (F.map (embedPos R)) d ↔
      PC.RefutableInDegree (F ++ boolAxioms V R) d := by
  refine ⟨fun h => ?_, RefutableInDegree.of_pc⟩
  have h' := PC.RefutableInDegree.of_pcr_eliminateTwin h
  simpa [List.map_map, Function.comp_def] using h'

/-- Over a field, every polynomial system of degree at most `D` with no Boolean solution has a
PCR refutation of degree at most `card V + D`. -/
theorem refutableInDegree_of_forall_not_isBoolSolution {K : Type*} [Field K] [Fintype V]
    {F : List (MvPolynomial V K)} {D : ℕ} (hF : ∀ f ∈ F, f.totalDegree ≤ D)
    (h : ∀ x, ¬ IsBoolSolution F x) :
    PCR.RefutableInDegree (F.map (embedPos K)) (Fintype.card V + D) :=
  RefutableInDegree.of_pc ((PC.refutableInDegree_iff hF).2 h)

end TwinElim

/-! ### Variable restriction and multilinearization in PCR -/

section RestrictAndMultilinear

variable [CommRing R]

/-- The single-variable assignment substituting `1` for `(v, b)` and `0` for `(v, !b)`. -/
@[expose] noncomputable def restrictAssign [DecidableEq V] (v : V) (b : Bool) (l : Literal V) :
    MvPolynomial (Literal V) R :=
  if l = (v, b) then 1 else if l = (v, !b) then 0 else X l

/-- Restrict a twin-variable polynomial by setting variable `v` to `b`. -/
@[expose] noncomputable def restrictPoly [DecidableEq V] (v : V) (b : Bool) :
    MvPolynomial (Literal V) R →ₐ[R] MvPolynomial (Literal V) R :=
  aeval (restrictAssign v b)

@[simp] theorem restrictPoly_X_same [DecidableEq V] (v : V) (b : Bool) :
    restrictPoly (R := R) v b (X (v, b)) = 1 := by
  simp [restrictPoly, restrictAssign]

@[simp] theorem restrictPoly_X_neg [DecidableEq V] (v : V) (b : Bool) :
    restrictPoly (R := R) v b (X (v, !b)) = 0 := by
  have hne : (v, !b) ≠ (v, b) := by cases b <;> simp
  simp [restrictPoly, restrictAssign, hne]

theorem restrictPoly_X_of_ne [DecidableEq V] {v u : V} (h : u ≠ v) (b c : Bool) :
    restrictPoly (R := R) v b (X (u, c)) = X (u, c) := by
  have h1 : (u, c) ≠ (v, b) := fun e => h (Prod.mk.inj e).1
  have h2 : (u, c) ≠ (v, !b) := fun e => h (Prod.mk.inj e).1
  simp [restrictPoly, restrictAssign, h1, h2]

theorem restrictPoly_complementAxiom_self [DecidableEq V] (v : V) (b : Bool) :
    restrictPoly (R := R) v b (complementAxiom v) = 0 := by
  cases b
  · have h1 := restrictPoly_X_neg (R := R) v false
    simp only [Bool.not_false] at h1
    simp [complementAxiom, h1]
  · have h1 := restrictPoly_X_neg (R := R) v true
    simp only [Bool.not_true] at h1
    simp [complementAxiom, h1]

theorem restrictPoly_complementAxiom_ne [DecidableEq V] {v u : V} (h : u ≠ v) (b : Bool) :
    restrictPoly (R := R) v b (complementAxiom u) = complementAxiom u := by
  simp [complementAxiom, restrictPoly_X_of_ne h]

theorem restrictPoly_boolAxiom_self [DecidableEq V] (v : V) (b c : Bool) :
    restrictPoly (R := R) v b (boolAxiom (v, c)) = 0 := by
  cases b <;> cases c
  · simp [boolAxiom]
  · have h1 := restrictPoly_X_neg (R := R) v false
    simp only [Bool.not_false] at h1
    simp [boolAxiom, h1]
  · have h1 := restrictPoly_X_neg (R := R) v true
    simp only [Bool.not_true] at h1
    simp [boolAxiom, h1]
  · simp [boolAxiom]

theorem restrictPoly_boolAxiom_ne [DecidableEq V] {v u : V} (h : u ≠ v) (b c : Bool) :
    restrictPoly (R := R) v b (boolAxiom (u, c)) = boolAxiom (u, c) := by
  simp [boolAxiom, restrictPoly_X_of_ne h]

/-- Restricting a variable never increases total degree. -/
theorem totalDegree_restrictPoly_le [DecidableEq V] (v : V) (b : Bool)
    (p : MvPolynomial (Literal V) R) :
    (restrictPoly v b p).totalDegree ≤ p.totalDegree := by
  refine MvPolynomial.totalDegree_aeval_le (fun l => ?_) p
  unfold restrictAssign
  split_ifs
  · simp
  · simp
  · exact MvPolynomial.totalDegree_X_le l

theorem restrictPoly_monomial [DecidableEq V] (v : V) (b : Bool) (m : Literal V →₀ ℕ) (a : R) :
    restrictPoly v b (monomial m a) =
      if m (v, !b) = 0 then monomial (m.erase (v, b)) a else 0 := by
  classical
  rw [restrictPoly, aeval_monomial, algebraMap_eq]
  by_cases hneg : m (v, !b) = 0
  · rw [ite_eq_left hneg]
    have hprod : (m.prod fun l e => restrictAssign (R := R) v b l ^ e) =
        (m.erase (v, b)).prod fun l e => (X l : MvPolynomial (Literal V) R) ^ e := by
      rw [Finsupp.prod, Finsupp.prod]
      have hsub : (m.erase (v, b)).support ⊆ m.support := by
        intro l hl
        rw [Finsupp.mem_support_iff, Finsupp.erase_apply] at hl
        split_ifs at hl with hlv
        · exact absurd rfl hl
        · exact Finsupp.mem_support_iff.2 hl
      rw [← Finset.prod_subset hsub]
      · refine Finset.prod_congr rfl fun l hl => ?_
        have hl' : l ≠ (v, b) := by
          intro hEq
          rw [Finsupp.mem_support_iff, hEq, Finsupp.erase_same] at hl
          exact hl rfl
        have hlneg : l ≠ (v, !b) := by
          intro hEq
          have hm := Finsupp.mem_support_iff.1 (hsub hl)
          rw [hEq, hneg] at hm
          exact hm rfl
        simp [restrictAssign, hl', hlneg, Finsupp.erase_ne hl']
      · intro l hl hnot
        have hlv : l = (v, b) := by
          by_contra hne
          apply hnot
          rw [Finsupp.mem_support_iff, Finsupp.erase_ne hne]
          exact Finsupp.mem_support_iff.1 hl
        subst hlv
        simp [restrictAssign]
    rw [hprod, ← monomial_eq]
  · rw [ite_eq_right hneg]
    have hmem : (v, !b) ∈ m.support := Finsupp.mem_support_iff.2 hneg
    have hzero : (m.prod fun l e => restrictAssign (R := R) v b l ^ e) = 0 := by
      rw [Finsupp.prod]
      refine Finset.prod_eq_zero hmem ?_
      have hne : (v, !b) ≠ (v, b) := by cases b <;> simp
      simp [restrictAssign, hne, zero_pow hneg]
    rw [hzero, mul_zero]

private theorem exists_mem_support_of_mem_support_restrictPoly [DecidableEq V] (v : V) (b : Bool)
    {p : MvPolynomial (Literal V) R} {m' : Literal V →₀ ℕ}
    (hm' : m' ∈ (restrictPoly v b p).support) :
    ∃ m ∈ p.support, m (v, !b) = 0 ∧ m' = m.erase (v, b) := by
  classical
  have hmem : m' ∈ (∑ m ∈ p.support, restrictPoly v b (monomial m (p.coeff m))).support := by
    rw [← map_sum, ← p.as_sum]
    exact hm'
  obtain ⟨m, hm, hm''⟩ := Finset.mem_biUnion.1 (support_sum hmem)
  rw [restrictPoly_monomial] at hm''
  split_ifs at hm'' with hneg
  · exact ⟨m, hm, hneg, Finset.mem_singleton.1 (support_monomial_subset hm'')⟩
  · simp at hm''

/-- The squarefree radical of a monomial exponent vector: every nonzero exponent becomes `1`. -/
@[expose] noncomputable def sqfree {σ : Type*} [DecidableEq σ] (m : σ →₀ ℕ) : σ →₀ ℕ :=
  ∑ v ∈ m.support, Finsupp.single v 1

theorem sqfree_apply {σ : Type*} [DecidableEq σ] (m : σ →₀ ℕ) (v : σ) :
    sqfree m v = if m v = 0 then 0 else 1 := by
  classical
  have hsum : (∑ u ∈ m.support, Finsupp.single u (1 : ℕ)) v =
      ∑ u ∈ m.support, (Finsupp.single u (1 : ℕ)) v := by
    induction m.support using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha]
  rw [sqfree, hsum]
  by_cases h : m v = 0
  · rw [ite_eq_left h]
    refine Finset.sum_eq_zero fun u hu => ?_
    have huv : v ≠ u := fun e => Finsupp.mem_support_iff.1 hu (e ▸ h)
    exact Finsupp.single_eq_of_ne huv
  · rw [ite_eq_right h, Finset.sum_eq_single v]
    · simp
    · intro u _ huv
      exact Finsupp.single_eq_of_ne (Ne.symm huv)
    · intro hv
      exact absurd (Finsupp.mem_support_iff.2 h) hv

@[simp] theorem support_sqfree {σ : Type*} [DecidableEq σ] (m : σ →₀ ℕ) :
    (sqfree m).support = m.support := by
  ext v
  simp only [Finsupp.mem_support_iff, sqfree_apply]
  split_ifs <;> simp_all

@[simp] theorem sqfree_zero {σ : Type*} [DecidableEq σ] : sqfree (0 : σ →₀ ℕ) = 0 := by
  simp [sqfree]

@[simp] theorem sqfree_sqfree {σ : Type*} [DecidableEq σ] (m : σ →₀ ℕ) :
    sqfree (sqfree m) = sqfree m := by
  ext v
  simp only [sqfree_apply]
  split_ifs <;> simp_all

theorem sqfree_add_sqfree {σ : Type*} [DecidableEq σ] (m₁ m₂ : σ →₀ ℕ) :
    sqfree (m₁ + sqfree m₂) = sqfree (m₁ + m₂) := by
  ext v
  simp only [sqfree_apply, Finsupp.add_apply]
  by_cases h1 : m₁ v = 0 <;> by_cases h2 : m₂ v = 0 <;> simp [h1, h2]

theorem sqfree_erase {σ : Type*} [DecidableEq σ] (m : σ →₀ ℕ) (v : σ) :
    sqfree (m.erase v) = (sqfree m).erase v := by
  ext u
  by_cases huv : u = v
  · subst huv
    simp [sqfree_apply]
  · simp [sqfree_apply, Finsupp.erase_ne huv]

theorem degree_sqfree_eq_card_support {σ : Type*} [DecidableEq σ] (m : σ →₀ ℕ) :
    (sqfree m).degree = m.support.card := by
  change ∑ v ∈ (sqfree m).support, sqfree m v = m.support.card
  rw [support_sqfree]
  calc ∑ v ∈ m.support, sqfree m v
      = ∑ _v ∈ m.support, 1 := Finset.sum_congr rfl fun v hv => by
        rw [sqfree_apply, ite_eq_right (Finsupp.mem_support_iff.1 hv)]
    _ = m.support.card := by simp

theorem degree_sqfree_le {σ : Type*} [DecidableEq σ] (m : σ →₀ ℕ) :
    (sqfree m).degree ≤ m.degree := by
  change ∑ v ∈ (sqfree m).support, sqfree m v ≤ ∑ v ∈ m.support, m v
  rw [support_sqfree]
  refine Finset.sum_le_sum fun v hv => ?_
  rw [sqfree_apply, ite_eq_right (Finsupp.mem_support_iff.1 hv)]
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hv)

theorem sqfree_eq_self_of_le_one {σ : Type*} [DecidableEq σ] {m : σ →₀ ℕ}
    (hm : ∀ v, m v ≤ 1) : sqfree m = m := by
  ext v
  rw [sqfree_apply]
  have := hm v
  split_ifs with h <;> omega

/-- The `R`-linear multilinearization map reducing every monomial to its squarefree radical. -/
@[expose] noncomputable def multilinearize {σ : Type*} [DecidableEq σ] (R : Type*) [CommRing R] :
    MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  (basisMonomials σ R).constr R fun m => monomial (sqfree m) 1

theorem multilinearize_monomial {σ : Type*} [DecidableEq σ] (m : σ →₀ ℕ) (a : R) :
    multilinearize R (monomial m a) = monomial (sqfree m) a := by
  have h : monomial m a = a • basisMonomials σ R m := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, multilinearize, Module.Basis.constr_basis, smul_monomial, smul_eq_mul, mul_one]

@[simp] theorem multilinearize_one {σ : Type*} [DecidableEq σ] :
    multilinearize R (1 : MvPolynomial σ R) = 1 := by
  rw [← C_1, C_apply, multilinearize_monomial, sqfree_zero, ← C_apply, C_1]

theorem multilinearize_X_mul {σ : Type*} [DecidableEq σ] (v : σ) (p : MvPolynomial σ R) :
    multilinearize R (X v * p) = multilinearize R (X v * multilinearize R p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [X, monomial_mul_monomial, one_mul, multilinearize_monomial, multilinearize_monomial,
      monomial_mul_monomial, one_mul, multilinearize_monomial, sqfree_add_sqfree]
  | add p q hp hq =>
    simp only [mul_add, map_add, hp, hq]

theorem multilinearize_boolAxiom {σ : Type*} [DecidableEq σ] (v : σ) :
    multilinearize R (boolAxiom v : MvPolynomial σ R) = 0 := by
  rw [boolAxiom, map_sub, X_pow_eq_monomial, X, multilinearize_monomial, multilinearize_monomial]
  have hsq : sqfree (Finsupp.single v 2) = sqfree (Finsupp.single v 1) := by
    ext u
    by_cases h : u = v
    · subst h; simp [sqfree_apply]
    · simp [sqfree_apply, Finsupp.single_eq_of_ne h]
  rw [hsq, sub_self]

theorem multilinearize_complementAxiom [DecidableEq V] (v : V) :
    multilinearize R (complementAxiom v : MvPolynomial (Literal V) R) = complementAxiom v := by
  have hX (l : Literal V) : multilinearize R (X l : MvPolynomial (Literal V) R) = X l := by
    rw [X, multilinearize_monomial, sqfree_eq_self_of_le_one]
    intro u
    by_cases h : u = l
    · subst h; simp
    · rw [Finsupp.single_eq_of_ne h]; exact Nat.zero_le 1
  rw [complementAxiom, map_sub, map_add, hX, hX, multilinearize_one]

theorem totalDegree_multilinearize_le_of_forall {σ : Type*} [DecidableEq σ]
    {p : MvPolynomial σ R} {d : ℕ} (hp : ∀ m ∈ p.support, (sqfree m).degree ≤ d) :
    (multilinearize R p).totalDegree ≤ d := by
  rw [p.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [multilinearize_monomial]
  exact (totalDegree_monomial_le _ _).trans (hp m hm)

/-! ### Degree-bounded derivations of reduction identities -/

private theorem exists_isProof_linear_sum {ι σ : Type*} {F : List (MvPolynomial σ R)}
    (t : Finset ι) (p : ι → MvPolynomial σ R) (a : ι → R) (d : ℕ)
    (hp : ∀ i ∈ t, ∃ ls, PC.IsProof (0 :: F) ls ∧ p i ∈ ls ∧ PC.degree ls ≤ d) :
    ∃ ls, PC.IsProof (0 :: F) ls ∧ (∑ i ∈ t, C (a i) * p i) ∈ ls ∧ PC.degree ls ≤ d := by
  classical
  induction t using Finset.induction with
  | empty =>
    exact ⟨[0], PC.IsProof.nil.mem List.mem_cons_self, by simp, by simp⟩
  | @insert i t hit ih =>
    obtain ⟨ls₁, h₁, hm₁, hd₁⟩ := hp i (Finset.mem_insert_self i t)
    obtain ⟨ls₂, h₂, hm₂, hd₂⟩ := ih fun j hj => hp j (Finset.mem_insert_of_mem hj)
    have hcomb := (h₁.append h₂).linear (a i) 1 (List.mem_append_left _ hm₁)
      (List.mem_append_right _ hm₂)
    rw [map_one, one_mul] at hcomb
    refine ⟨(C (a i) * p i + ∑ j ∈ t, C (a j) * p j) :: (ls₁ ++ ls₂), hcomb,
      by rw [Finset.sum_insert hit]; exact List.mem_cons_self, ?_⟩
    rw [PC.degree_cons, PC.degree_append, max_le_iff, max_le_iff]
    have hdi : (C (a i) * p i).totalDegree ≤ d :=
      (totalDegree_mul _ _).trans (by simpa using PC.degree_le_iff.1 hd₁ _ hm₁)
    have hdt : (∑ j ∈ t, C (a j) * p j).totalDegree ≤ d := PC.degree_le_iff.1 hd₂ _ hm₂
    exact ⟨(totalDegree_add _ _).trans (max_le hdi hdt), hd₁, hd₂⟩

private theorem exists_isProof_monomial_sub_sqfree {σ : Type*} [DecidableEq σ] [Fintype σ]
    (m : σ →₀ ℕ) :
    ∃ ls, PC.IsProof (0 :: boolAxioms σ R) ls ∧
      (monomial m (1 : R) - monomial (sqfree m) 1) ∈ ls ∧ PC.degree ls ≤ m.degree := by
  classical
  induction hdeg : m.degree using Nat.strong_induction_on generalizing m with
  | ind k ih =>
    by_cases hsq : ∀ v, m v ≤ 1
    · rw [sqfree_eq_self_of_le_one hsq, sub_self]
      exact ⟨[0], PC.IsProof.nil.mem List.mem_cons_self, List.mem_cons_self, by simp⟩
    · push Not at hsq
      obtain ⟨v, hv⟩ := hsq
      let m' : σ →₀ ℕ := m - Finsupp.single v 2
      let m₁ : σ →₀ ℕ := m - Finsupp.single v 1
      have hm_eq : Finsupp.single v 2 + m' = m := by
        ext u
        simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with h
        · subst h; omega
        · omega
      have hm₁_eq : Finsupp.single v 1 + m' = m₁ := by
        ext u
        simp only [m', m₁, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with h
        · subst h; omega
        · omega
      have hdeg' : m'.degree + 2 = k := by
        have := congrArg Finsupp.degree hm_eq
        simp only [map_add, Finsupp.degree_single] at this
        omega
      have hdeg₁ : m₁.degree < k := by
        have := congrArg Finsupp.degree hm₁_eq
        simp only [map_add, Finsupp.degree_single] at this
        omega
      have hsq₁ : sqfree m₁ = sqfree m := by
        ext u
        by_cases h : u = v
        · subst h
          have h1 : m u ≠ 0 := by omega
          have h2 : m u - 1 ≠ 0 := by omega
          simp [m₁, sqfree_apply, h1, h2]
        · simp [m₁, sqfree_apply, Finsupp.single_eq_of_ne h]
      have hstep_eq : monomial m' (1 : R) * boolAxiom v = monomial m 1 - monomial m₁ 1 := by
        rw [boolAxiom, mul_sub, X_pow_eq_monomial, X, monomial_mul_monomial, monomial_mul_monomial,
          one_mul, add_comm m', hm_eq, add_comm m', hm₁_eq]
      obtain ⟨ls₁, h₁, hm1, _, hd₁⟩ := PC.exists_isProof_monomial_mul
        (F := 0 :: boolAxioms σ R) (List.mem_cons_of_mem _ (boolAxiom_mem_boolAxioms v)) m'
      obtain ⟨ls₂, h₂, hm2, hd₂⟩ := ih m₁.degree hdeg₁ m₁ rfl
      have hcomb := (h₁.append h₂).linear 1 1 (List.mem_append_left _ hm1)
        (List.mem_append_right _ hm2)
      have hsum : C (1 : R) * (monomial m' 1 * boolAxiom v) +
          C (1 : R) * (monomial m₁ 1 - monomial (sqfree m₁) 1) =
          monomial m 1 - monomial (sqfree m) 1 := by
        rw [map_one, one_mul, one_mul, hstep_eq, hsq₁]
        ring
      rw [hsum] at hcomb
      have hd1' : PC.degree ls₁ ≤ k :=
        hd₁.trans (Nat.add_le_add_right (totalDegree_boolAxiom_le v) _ |>.trans (by omega))
      have hd2' : PC.degree ls₂ ≤ k := hd₂.trans (by omega)
      refine ⟨(monomial m 1 - monomial (sqfree m) 1) :: (ls₁ ++ ls₂), hcomb,
        List.mem_cons_self, ?_⟩
      rw [PC.degree_cons, PC.degree_append, max_le_iff, max_le_iff]
      have hm_le : (monomial m (1 : R)).totalDegree ≤ k :=
        (totalDegree_monomial_le m (1 : R)).trans (by change m.degree ≤ k; omega)
      have hsq_le : (monomial (sqfree m) (1 : R)).totalDegree ≤ k :=
        (totalDegree_monomial_le (sqfree m) (1 : R)).trans
          (by change (sqfree m).degree ≤ k; exact (degree_sqfree_le m).trans (by omega))
      have hdsub : (monomial m (1 : R) - monomial (sqfree m) 1).totalDegree ≤ k :=
        (totalDegree_sub _ _).trans (max_le hm_le hsq_le)
      exact ⟨hdsub, hd1', hd2'⟩

private theorem exists_isProof_sub_multilinearize {σ : Type*} [DecidableEq σ] [Fintype σ]
    (p : MvPolynomial σ R) :
    ∃ ls, PC.IsProof (0 :: boolAxioms σ R) ls ∧
      (p - multilinearize R p) ∈ ls ∧ PC.degree ls ≤ p.totalDegree := by
  classical
  have hsum : p - multilinearize R p =
      ∑ m ∈ p.support, C (p.coeff m) * (monomial m 1 - monomial (sqfree m) 1) := by
    conv_lhs => rw [p.as_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [multilinearize_monomial, mul_sub, C_mul_monomial, C_mul_monomial, mul_one]
  rw [hsum]
  refine exists_isProof_linear_sum p.support (fun m => monomial m 1 - monomial (sqfree m) 1)
    (fun m => p.coeff m) p.totalDegree fun m hm => ?_
  obtain ⟨ls, hls, hmem, hd⟩ := exists_isProof_monomial_sub_sqfree (R := R) m
  exact ⟨ls, hls, hmem, hd.trans (le_totalDegree hm)⟩

private theorem refutableInDegree_of_forall_multilinearize_degree_le [DecidableEq V] [Fintype V]
    [Nontrivial R] {F ls : List (MvPolynomial (Literal V) R)} {d k : ℕ}
    (h : PC.IsProof (0 :: (F ++ PCR.axioms V R)) ls) (h1 : 1 ∈ ls)
    (hF : ∀ f ∈ F, f.totalDegree ≤ k)
    (hml : ∀ p ∈ ls, ∀ m ∈ p.support, (sqfree m).degree ≤ d) :
    PCR.RefutableInDegree F (max (d + 1) (max k 2)) := by
  set D := max (d + 1) (max k 2)
  have hsubB : 0 :: boolAxioms (Literal V) R ⊆ 0 :: (F ++ PCR.axioms V R) := by
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ hq))
  have hmain : ∀ ms, PC.IsProof (0 :: (F ++ PCR.axioms V R)) ms →
      (∀ p ∈ ms, ∀ m ∈ p.support, (sqfree m).degree ≤ d) →
      ∃ ls', PC.IsProof (0 :: (F ++ PCR.axioms V R)) ls' ∧ PC.degree ls' ≤ D ∧
        ∀ p ∈ ms, multilinearize R p ∈ ls' := by
    intro ms hms
    induction hms with
    | nil => intro _; exact ⟨[], .nil, Nat.zero_le D, by simp⟩
    | @mem ms p _ hp ih =>
      intro hml'
      obtain ⟨ls', hls', hd', hmem'⟩ := ih fun q hq => hml' q (List.mem_cons_of_mem _ hq)
      have hdegp : p.totalDegree ≤ D := by
        rcases List.mem_cons.1 hp with rfl | hp'
        · simp
        · rcases List.mem_append.1 hp' with hpF | hpA
          · exact (hF p hpF).trans (by omega)
          · rcases List.mem_append.1 hpA with hpC | hpB
            · obtain ⟨v, _, rfl⟩ := List.mem_map.1 hpC
              exact (totalDegree_complementAxiom_le v).trans (by omega)
            · obtain ⟨l, rfl⟩ := Algebraic.mem_boolAxioms.1 hpB
              exact (totalDegree_boolAxiom_le l).trans (by omega)
      obtain ⟨ks, hks, hsubm, hdk⟩ := exists_isProof_sub_multilinearize (R := R) p
      have hks' : PC.IsProof (0 :: (F ++ PCR.axioms V R)) ks := hks.mono hsubB
      let ls1 := p :: (ks ++ ls')
      have hls1 : PC.IsProof (0 :: (F ++ PCR.axioms V R)) ls1 := (hks'.append hls').mem hp
      have heq : C (1 : R) * p + C (-1 : R) * (p - multilinearize R p) = multilinearize R p := by
        simp only [map_one, map_neg, one_mul, neg_one_mul]
        ring
      have hls2 : PC.IsProof (0 :: (F ++ PCR.axioms V R)) (multilinearize R p :: ls1) :=
        heq ▸ hls1.linear 1 (-1) List.mem_cons_self
          (List.mem_cons_of_mem _ (List.mem_append_left _ hsubm))
      have hdml : (multilinearize R p).totalDegree ≤ D :=
        (totalDegree_multilinearize_le_of_forall (hml' p List.mem_cons_self)).trans (by omega)
      refine ⟨multilinearize R p :: ls1, hls2, ?_, fun q hq => ?_⟩
      · simp only [ls1, PC.degree_cons, PC.degree_append, max_le_iff]
        exact ⟨hdml, hdegp, hdk.trans hdegp, hd'⟩
      · rcases List.mem_cons.1 hq with rfl | hqms
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_append_right _ (hmem' q hqms)))
    | @linear ms p q a b _ hp hq ih =>
      intro hml'
      obtain ⟨ls', hls', hd', hmem'⟩ := ih fun r hr => hml' r (List.mem_cons_of_mem _ hr)
      have heq : multilinearize R (C a * p + C b * q) =
          C a * multilinearize R p + C b * multilinearize R q := by
        rw [map_add, C_mul', C_mul', map_smul, map_smul, ← C_mul', ← C_mul']
      have hdeg : (multilinearize R (C a * p + C b * q)).totalDegree ≤ D :=
        (totalDegree_multilinearize_le_of_forall (hml' _ List.mem_cons_self)).trans (by omega)
      refine ⟨multilinearize R (C a * p + C b * q) :: ls',
        heq ▸ hls'.linear a b (hmem' p hp) (hmem' q hq), ?_, fun r hr => ?_⟩
      · rw [PC.degree_cons, max_le_iff]
        exact ⟨hdeg, hd'⟩
      · rcases List.mem_cons.1 hr with rfl | hrms
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem' r hrms)
    | @mulVar ms p l _ hp ih =>
      intro hml'
      obtain ⟨ls', hls', hd', hmem'⟩ := ih fun r hr => hml' r (List.mem_cons_of_mem _ hr)
      let q := X l * multilinearize R p
      have hdq : q.totalDegree ≤ D := by
        dsimp only [q]
        have hdp : (multilinearize R p).totalDegree ≤ d :=
          totalDegree_multilinearize_le_of_forall (hml' p (List.mem_cons_of_mem _ hp))
        have h1' := totalDegree_mul (X l : MvPolynomial (Literal V) R) (multilinearize R p)
        have h2' := MvPolynomial.totalDegree_X_le (R := R) l
        omega
      obtain ⟨ks, hks, hsubm, hdk⟩ := exists_isProof_sub_multilinearize (R := R) q
      have hks' : PC.IsProof (0 :: (F ++ PCR.axioms V R)) ks := hks.mono hsubB
      let ls1 := q :: (ks ++ ls')
      have hls1 : PC.IsProof (0 :: (F ++ PCR.axioms V R)) ls1 :=
        (hks'.append hls').mulVar l (List.mem_append_right _ (hmem' p hp))
      have heq : C (1 : R) * q + C (-1 : R) * (q - multilinearize R q) =
          multilinearize R (X l * p) := by
        simp only [q, map_one, map_neg, one_mul, neg_one_mul, ← multilinearize_X_mul]
        ring
      have hls2 : PC.IsProof (0 :: (F ++ PCR.axioms V R)) (multilinearize R (X l * p) :: ls1) :=
        heq ▸ hls1.linear 1 (-1) List.mem_cons_self
          (List.mem_cons_of_mem _ (List.mem_append_left _ hsubm))
      have hdml : (multilinearize R (X l * p)).totalDegree ≤ D :=
        (totalDegree_multilinearize_le_of_forall (hml' _ List.mem_cons_self)).trans (by omega)
      refine ⟨multilinearize R (X l * p) :: ls1, hls2, ?_, fun r hr => ?_⟩
      · simp only [ls1, PC.degree_cons, PC.degree_append, max_le_iff]
        exact ⟨hdml, hdq, hdk.trans hdq, hd'⟩
      · rcases List.mem_cons.1 hr with rfl | hrms
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_append_right _ (hmem' r hrms)))
  obtain ⟨ls', hls', hd', hmem'⟩ := hmain ls h hml
  exact PC.RefutableInDegree.of_cons_zero ⟨ls', hls', by simpa using hmem' 1 h1, hd'⟩

/-! ### PCR variable-restriction lifting lemma -/

private theorem exists_isProof_X_mul_complement [Fintype V] (v : V) (b : Bool) :
    ∃ ls, PC.IsProof (0 :: PCR.axioms V R) ls ∧
      (X (v, b) * X (v, !b) : MvPolynomial (Literal V) R) ∈ ls ∧ PC.degree ls ≤ 2 := by
  let ls1 : List (MvPolynomial (Literal V) R) :=
    [X (v, b) * complementAxiom v, complementAxiom v, boolAxiom (v, b)]
  have h0 : PC.IsProof (0 :: PCR.axioms V R) [boolAxiom (v, b)] :=
    PC.IsProof.nil.mem (List.mem_cons_of_mem _ (boolAxiom_mem_axioms (v, b)))
  have h1 : PC.IsProof (0 :: PCR.axioms V R) [complementAxiom v, boolAxiom (v, b)] :=
    h0.mem (List.mem_cons_of_mem _ (complementAxiom_mem_axioms v))
  have h2 : PC.IsProof (0 :: PCR.axioms V R) ls1 := h1.mulVar (v, b) List.mem_cons_self
  have heq : C (1 : R) * (X (v, b) * complementAxiom v) + C (-1 : R) * boolAxiom (v, b) =
      X (v, b) * X (v, !b) := by
    cases b <;>
      simp only [complementAxiom, boolAxiom, map_one, map_neg, one_mul, neg_one_mul,
        Bool.not_false, Bool.not_true] <;> ring
  have h3 := heq ▸ h2.linear 1 (-1) List.mem_cons_self
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine ⟨(X (v, b) * X (v, !b)) :: ls1, h3, List.mem_cons_self, ?_⟩
  have hXX : (X (v, b) * X (v, !b) : MvPolynomial (Literal V) R).totalDegree ≤ 2 :=
    (totalDegree_mul _ _).trans
      (Nat.add_le_add (MvPolynomial.totalDegree_X_le _) (MvPolynomial.totalDegree_X_le _))
  have hXC : (X (v, b) * complementAxiom v : MvPolynomial (Literal V) R).totalDegree ≤ 2 :=
    (totalDegree_mul _ _).trans
      (Nat.add_le_add (MvPolynomial.totalDegree_X_le _) (totalDegree_complementAxiom_le v))
  simp only [ls1, PC.degree_cons, PC.degree_nil, max_le_iff]
  exact ⟨hXX, hXC, (totalDegree_complementAxiom_le v).trans (by decide),
    totalDegree_boolAxiom_le (v, b), Nat.zero_le 2⟩

private theorem exists_isProof_X_mul_pow_sub_X [Fintype V] (v : V) (b : Bool) (r : ℕ)
    (m' : Literal V →₀ ℕ) :
    ∃ ls, PC.IsProof (0 :: PCR.axioms V R) ls ∧
      (monomial (Finsupp.single (v, b) (r + 1) + m') (1 : R) -
        monomial (Finsupp.single (v, b) 1 + m') 1) ∈ ls ∧
      PC.degree ls ≤ r + m'.degree + 1 := by
  classical
  induction r with
  | zero =>
    rw [sub_self]
    exact ⟨[0], PC.IsProof.nil.mem List.mem_cons_self, List.mem_cons_self, by simp⟩
  | succ r ih =>
    obtain ⟨ls₁, h₁, hm₁, hd₁⟩ := ih
    let s : Literal V →₀ ℕ := Finsupp.single (v, b) r + m'
    have hstep_eq : monomial s (1 : R) * boolAxiom (v, b) =
        monomial (Finsupp.single (v, b) (r + 2) + m') 1 -
          monomial (Finsupp.single (v, b) (r + 1) + m') 1 := by
      rw [boolAxiom, mul_sub, X_pow_eq_monomial, X, monomial_mul_monomial, monomial_mul_monomial,
        one_mul]
      have h1 : s + Finsupp.single (v, b) 2 = Finsupp.single (v, b) (r + 2) + m' := by
        ext u; simp [s, Finsupp.single_apply]; split_ifs <;> omega
      have h2 : s + Finsupp.single (v, b) 1 = Finsupp.single (v, b) (r + 1) + m' := by
        ext u; simp [s, Finsupp.single_apply]; split_ifs <;> omega
      rw [h1, h2]
    obtain ⟨ls₂, h₂, hm₂, _, hd₂⟩ := PC.exists_isProof_monomial_mul
      (F := 0 :: PCR.axioms V R) (List.mem_cons_of_mem _ (boolAxiom_mem_axioms (v, b))) s
    have hcomb := (h₂.append h₁).linear 1 1 (List.mem_append_left _ hm₂)
      (List.mem_append_right _ hm₁)
    have hsum : C (1 : R) * (monomial s 1 * boolAxiom (v, b)) +
        C (1 : R) * (monomial (Finsupp.single (v, b) (r + 1) + m') 1 -
          monomial (Finsupp.single (v, b) 1 + m') 1) =
        monomial (Finsupp.single (v, b) (r + 2) + m') 1 -
          monomial (Finsupp.single (v, b) 1 + m') 1 := by
      rw [map_one, one_mul, one_mul, hstep_eq]
      ring
    rw [hsum] at hcomb
    have hsdeg : s.degree = r + m'.degree := by simp [s]
    have hdeg_step : PC.degree ls₂ ≤ r + 1 + m'.degree + 1 := by
      have := totalDegree_boolAxiom_le (R := R) (v, b)
      omega
    have hdeg_final :
        (monomial (Finsupp.single (v, b) (r + 2) + m') (1 : R) -
          monomial (Finsupp.single (v, b) 1 + m') 1).totalDegree ≤ r + 1 + m'.degree + 1 := by
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_monomial_le _ _).trans ?_
        change (Finsupp.single (v, b) (r + 2) + m').degree ≤ r + 1 + m'.degree + 1
        simp only [map_add, Finsupp.degree_single]
        omega
      · refine (totalDegree_monomial_le _ _).trans ?_
        change (Finsupp.single (v, b) 1 + m').degree ≤ r + 1 + m'.degree + 1
        simp only [map_add, Finsupp.degree_single]
        omega
    refine ⟨_ :: (ls₂ ++ ls₁), hcomb, List.mem_cons_self, ?_⟩
    rw [PC.degree_cons, PC.degree_append, max_le_iff, max_le_iff]
    exact ⟨hdeg_final, hdeg_step, hd₁.trans (by omega)⟩

private theorem exists_isProof_X_mul_sub_restrictPoly [DecidableEq V] [Fintype V] (v : V)
    (b : Bool) (p : MvPolynomial (Literal V) R) :
    ∃ ls, PC.IsProof (0 :: PCR.axioms V R) ls ∧
      (X (v, b) * p - X (v, b) * restrictPoly v b p) ∈ ls ∧
      PC.degree ls ≤ p.totalDegree + 1 := by
  classical
  have hsum : X (v, b) * p - X (v, b) * restrictPoly v b p =
      ∑ m ∈ p.support, C (p.coeff m) *
        (X (v, b) * monomial m 1 - X (v, b) * restrictPoly v b (monomial m 1)) := by
    conv_lhs => rw [p.as_sum, map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hcm : monomial m (p.coeff m) = C (p.coeff m) * monomial m 1 := by
      rw [C_mul_monomial, mul_one]
    rw [mul_sub, ← mul_assoc, mul_comm (C (p.coeff m)) (X (v, b)), mul_assoc, C_mul_monomial,
      mul_one]
    congr 1
    rw [← mul_assoc, mul_comm (C (p.coeff m)) (X (v, b)), mul_assoc, hcm, map_mul,
      restrictPoly, aeval_C, algebraMap_eq]
  rw [hsum]
  refine exists_isProof_linear_sum p.support _ _ (p.totalDegree + 1) fun m hm => ?_
  have hmdeg : m.degree ≤ p.totalDegree := le_totalDegree hm
  rw [restrictPoly_monomial]
  by_cases hneg : m (v, !b) = 0
  · rw [ite_eq_left hneg]
    let r := m (v, b)
    let m' := m.erase (v, b)
    have hm_eq : Finsupp.single (v, b) r + m' = m := by
      ext u
      by_cases hu : u = (v, b)
      · subst hu; simp [r, m']
      · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hu, zero_add, Finsupp.erase_ne hu]
    have hdeg_rm' : r + m'.degree = m.degree := by
      have := congrArg Finsupp.degree hm_eq
      simpa using this
    obtain ⟨ls, hls, hmem, hd⟩ := exists_isProof_X_mul_pow_sub_X (R := R) v b r m'
    have htarget : monomial (Finsupp.single (v, b) (r + 1) + m') (1 : R) -
        monomial (Finsupp.single (v, b) 1 + m') 1 =
        X (v, b) * monomial m 1 - X (v, b) * monomial m' 1 := by
      rw [X, monomial_mul_monomial, monomial_mul_monomial, one_mul]
      have h1 : Finsupp.single (v, b) 1 + m = Finsupp.single (v, b) (r + 1) + m' := by
        rw [← hm_eq, ← add_assoc, ← Finsupp.single_add, Nat.add_comm 1 r]
      rw [h1]
    exact ⟨ls, hls, htarget ▸ hmem, hd.trans (by omega)⟩
  · rw [ite_eq_right hneg, mul_zero, sub_zero]
    let m' := m - Finsupp.single (v, !b) 1
    have hm_eq : Finsupp.single (v, !b) 1 + m' = m := by
      ext u
      simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hu
      · subst hu; omega
      · omega
    have hdeg' : m'.degree + 1 = m.degree := by
      have := congrArg Finsupp.degree hm_eq
      simpa [Nat.add_comm] using this
    obtain ⟨ls₀, h₀, hm₀, hd₀⟩ := exists_isProof_X_mul_complement (R := R) v b
    obtain ⟨ls₁, h₁, hm₁, _, hd₁⟩ := PC.exists_isProof_monomial_mul
      (F := ([X (v, b) * X (v, !b)] : List (MvPolynomial (Literal V) R)))
      (List.mem_singleton_self _) m'
    have hcomp := h₀.comp h₁ (by simpa using hm₀)
    have hprod : monomial m' (1 : R) * (X (v, b) * X (v, !b)) = X (v, b) * monomial m 1 := by
      rw [X, X, monomial_mul_monomial, monomial_mul_monomial, monomial_mul_monomial, one_mul]
      have hmeq : m' + (Finsupp.single (v, b) 1 + Finsupp.single (v, !b) 1) =
          Finsupp.single (v, b) 1 + m := by
        ext u
        have := congrArg (fun f : Literal V →₀ ℕ => f u) hm_eq
        simp only [Finsupp.add_apply] at this ⊢
        omega
      rw [hmeq]
    have hXX : (X (v, b) * X (v, !b) : MvPolynomial (Literal V) R).totalDegree ≤ 2 :=
      (totalDegree_mul _ _).trans
        (Nat.add_le_add (MvPolynomial.totalDegree_X_le _) (MvPolynomial.totalDegree_X_le _))
    refine ⟨ls₁ ++ ls₀, hcomp, hprod ▸ List.mem_append_left _ hm₁, ?_⟩
    rw [PC.degree_append, max_le_iff]
    exact ⟨hd₁.trans (by omega), hd₀.trans (by omega)⟩

private theorem exists_isProof_pow_sub_one_mul (v : V) (b : Bool) (r : ℕ) (m' : Literal V →₀ ℕ) :
    ∃ ls, PC.IsProof ([0, X (v, b), X (v, !b) - 1] : List (MvPolynomial (Literal V) R)) ls ∧
      (monomial (Finsupp.single (v, !b) r + m') (1 : R) - monomial m' 1) ∈ ls ∧
      PC.degree ls ≤ r + m'.degree := by
  classical
  induction r with
  | zero =>
    simp only [Finsupp.single_zero, zero_add, sub_self]
    exact ⟨[0], PC.IsProof.nil.mem List.mem_cons_self, List.mem_cons_self, by simp⟩
  | succ r ih =>
    obtain ⟨ls₁, h₁, hm₁, hd₁⟩ := ih
    let s := Finsupp.single (v, !b) r + m'
    have hstep_eq : monomial s (1 : R) * (X (v, !b) - 1) =
        monomial (Finsupp.single (v, !b) (r + 1) + m') 1 -
          monomial (Finsupp.single (v, !b) r + m') 1 := by
      rw [mul_sub, mul_one, X, monomial_mul_monomial, one_mul]
      have hs1 : s + Finsupp.single (v, !b) 1 = Finsupp.single (v, !b) (r + 1) + m' := by
        ext u
        simp only [s, Finsupp.add_apply, Finsupp.single_apply]
        split_ifs <;> omega
      rw [hs1]
    obtain ⟨ls₂, h₂, hm₂, _, hd₂⟩ := PC.exists_isProof_monomial_mul
      (F := ([0, X (v, b), X (v, !b) - 1] : List (MvPolynomial (Literal V) R)))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) s
    have hcomb := (h₂.append h₁).linear 1 1 (List.mem_append_left _ hm₂)
      (List.mem_append_right _ hm₁)
    have hsum : C (1 : R) * (monomial s 1 * (X (v, !b) - 1)) +
        C (1 : R) * (monomial (Finsupp.single (v, !b) r + m') 1 - monomial m' 1) =
        monomial (Finsupp.single (v, !b) (r + 1) + m') 1 - monomial m' 1 := by
      rw [map_one, one_mul, one_mul, hstep_eq]
      ring
    rw [hsum] at hcomb
    have hdegX1 : (X (v, !b) - 1 : MvPolynomial (Literal V) R).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le (MvPolynomial.totalDegree_X_le _) (by simp))
    have hsdeg : s.degree = r + m'.degree := by simp [s]
    have hdeg_final : (monomial (Finsupp.single (v, !b) (r + 1) + m') (1 : R) -
        monomial m' 1).totalDegree ≤ r + 1 + m'.degree := by
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_monomial_le _ _).trans ?_
        change (Finsupp.single (v, !b) (r + 1) + m').degree ≤ r + 1 + m'.degree
        simp only [map_add, Finsupp.degree_single]
        omega
      · refine (totalDegree_monomial_le _ _).trans ?_
        change m'.degree ≤ r + 1 + m'.degree
        omega
    refine ⟨_ :: (ls₂ ++ ls₁), hcomb, List.mem_cons_self, ?_⟩
    rw [PC.degree_cons, PC.degree_append, max_le_iff, max_le_iff]
    exact ⟨hdeg_final, hd₂.trans (by omega), hd₁.trans (by omega)⟩

private theorem exists_isProof_sub_restrictPoly_neg [DecidableEq V] (v : V) (b : Bool)
    (p : MvPolynomial (Literal V) R) :
    ∃ ls, PC.IsProof ([0, X (v, b), X (v, !b) - 1] : List (MvPolynomial (Literal V) R)) ls ∧
      (p - restrictPoly v (!b) p) ∈ ls ∧ PC.degree ls ≤ p.totalDegree := by
  classical
  have hsum : p - restrictPoly v (!b) p =
      ∑ m ∈ p.support, C (p.coeff m) * (monomial m 1 - restrictPoly v (!b) (monomial m 1)) := by
    conv_lhs => rw [p.as_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hcm : monomial m (p.coeff m) = C (p.coeff m) * monomial m 1 := by
      rw [C_mul_monomial, mul_one]
    rw [mul_sub, C_mul_monomial, mul_one, hcm, map_mul, restrictPoly, aeval_C, algebraMap_eq]
  rw [hsum]
  refine exists_isProof_linear_sum p.support _ _ p.totalDegree fun m hm => ?_
  have hmdeg : m.degree ≤ p.totalDegree := le_totalDegree hm
  rw [restrictPoly_monomial, Bool.not_not]
  by_cases hpos : m (v, b) = 0
  · rw [ite_eq_left hpos]
    let r := m (v, !b)
    let m' := m.erase (v, !b)
    have hm_eq : Finsupp.single (v, !b) r + m' = m := by
      ext u
      by_cases hu : u = (v, !b)
      · subst hu; simp [r, m']
      · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hu, zero_add, Finsupp.erase_ne hu]
    have hdeg_rm' : r + m'.degree = m.degree := by
      have := congrArg Finsupp.degree hm_eq
      simpa using this
    obtain ⟨ls, hls, hmem, hd⟩ := exists_isProof_pow_sub_one_mul (R := R) v b r m'
    have hmem' : monomial m (1 : R) - monomial m' 1 ∈ ls := by rwa [← hm_eq]
    exact ⟨ls, hls, hmem', hd.trans (by omega)⟩
  · rw [ite_eq_right hpos, sub_zero]
    let m' := m - Finsupp.single (v, b) 1
    have hm_eq : Finsupp.single (v, b) 1 + m' = m := by
      ext u
      simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hu
      · subst hu; omega
      · omega
    have hdeg' : m'.degree + 1 = m.degree := by
      have := congrArg Finsupp.degree hm_eq
      simpa [Nat.add_comm] using this
    obtain ⟨ls, hls, hmem, _, hd⟩ := PC.exists_isProof_monomial_mul
      (F := ([0, X (v, b), X (v, !b) - 1] : List (MvPolynomial (Literal V) R)))
      (List.mem_cons_of_mem _ List.mem_cons_self) m'
    have hprod : monomial m' (1 : R) * X (v, b) = monomial m 1 := by
      rw [X, monomial_mul_monomial, one_mul, add_comm, hm_eq]
    have hdegX : (X (v, b) : MvPolynomial (Literal V) R).totalDegree ≤ 1 :=
      MvPolynomial.totalDegree_X_le _
    exact ⟨ls, hls, hprod ▸ hmem, hd.trans (by omega)⟩

/-- **PCR variable-restriction lifting lemma**: if every input of `F` has degree at most `d` with
`2 ≤ d`, restricting `v ↦ b` yields a degree-`d` PCR refutation, and restricting `v ↦ !b` yields
a degree-`(d + 1)` PCR refutation, then `F` itself has a degree-`(d + 1)` PCR refutation. -/
theorem RefutableInDegree.of_restrict [DecidableEq V] [Fintype V] [Nontrivial R]
    {F : List (MvPolynomial (Literal V) R)} {v : V} {b : Bool} {d : ℕ}
    (hd2 : 2 ≤ d) (hF : ∀ f ∈ F, f.totalDegree ≤ d)
    (h₁ : PCR.RefutableInDegree (F.map (restrictPoly v b)) d)
    (h₂ : PCR.RefutableInDegree (F.map (restrictPoly v (!b))) (d + 1)) :
    PCR.RefutableInDegree F (d + 1) := by
  have hsubA : 0 :: PCR.axioms V R ⊆ 0 :: (F ++ PCR.axioms V R) := fun q hq =>
    (List.mem_cons.1 hq).elim (fun e => e ▸ List.mem_cons_self) fun hq' =>
      List.mem_cons_of_mem _ (List.mem_append_right _ hq')
  -- Step 1: lift `ls₁` by multiplying every line by `X (v, b)`
  obtain ⟨ls₁, hls₁, h1₁, hdeg₁⟩ := h₁
  have hstep1 : ∀ ls, PC.IsProof (F.map (restrictPoly v b) ++ PCR.axioms V R) ls →
      PC.degree ls ≤ d →
      ∃ ms, PC.IsProof (0 :: (F ++ PCR.axioms V R)) ms ∧ PC.degree ms ≤ d + 1 ∧
        ∀ p ∈ ls, X (v, b) * p ∈ ms := by
    intro ls hls
    induction hls with
    | nil => intro _; exact ⟨[], .nil, Nat.zero_le _, by simp⟩
    | @mem ls p _ hp ih =>
      intro hd
      rw [PC.degree_cons, max_le_iff] at hd
      obtain ⟨ms, hms, hdm, hmem⟩ := ih hd.2
      rcases List.mem_append.1 hp with hpF | hpA
      · obtain ⟨f, hfF, rfl⟩ := List.mem_map.1 hpF
        obtain ⟨ks, hks, hdiff, hdk⟩ := exists_isProof_X_mul_sub_restrictPoly (R := R) v b f
        have hks' := hks.mono hsubA
        let ms1 := f :: (ks ++ ms)
        have hms1 : PC.IsProof (0 :: (F ++ PCR.axioms V R)) ms1 :=
          (hks'.append hms).mem (List.mem_cons_of_mem _ (List.mem_append_left _ hfF))
        let ms2 := (X (v, b) * f) :: ms1
        have hms2 : PC.IsProof (0 :: (F ++ PCR.axioms V R)) ms2 :=
          hms1.mulVar (v, b) List.mem_cons_self
        have heq : C (1 : R) * (X (v, b) * f) +
            C (-1 : R) * (X (v, b) * f - X (v, b) * restrictPoly v b f) =
            X (v, b) * restrictPoly v b f := by
          simp only [map_one, map_neg, one_mul, neg_one_mul]
          ring
        have hms3 : PC.IsProof (0 :: (F ++ PCR.axioms V R))
            ((X (v, b) * restrictPoly v b f) :: ms2) :=
          heq ▸ hms2.linear 1 (-1) List.mem_cons_self
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hdiff)))
        have hdf := hF f hfF
        have hdegXf : (X (v, b) * f).totalDegree ≤ d + 1 :=
          (totalDegree_mul _ _).trans (by
            have := MvPolynomial.totalDegree_X_le (R := R) (v, b); omega)
        have hdegXr : (X (v, b) * restrictPoly v b f).totalDegree ≤ d + 1 :=
          (totalDegree_mul _ _).trans (by
            have := MvPolynomial.totalDegree_X_le (R := R) (v, b)
            have := totalDegree_restrictPoly_le v b f
            omega)
        refine ⟨(X (v, b) * restrictPoly v b f) :: ms2, hms3, ?_, fun q hq => ?_⟩
        · simp only [ms2, ms1, PC.degree_cons, PC.degree_append, max_le_iff]
          exact ⟨hdegXr, hdegXf, hdf.trans (by omega), hdk.trans (by omega), hdm⟩
        · rcases List.mem_cons.1 hq with rfl | hqls
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (hmem q hqls))))
      · let ms1 := p :: ms
        have hms1 : PC.IsProof (0 :: (F ++ PCR.axioms V R)) ms1 :=
          hms.mem (List.mem_cons_of_mem _ (List.mem_append_right _ hpA))
        have hms2 : PC.IsProof (0 :: (F ++ PCR.axioms V R)) ((X (v, b) * p) :: ms1) :=
          hms1.mulVar (v, b) List.mem_cons_self
        have hdegXp : (X (v, b) * p).totalDegree ≤ d + 1 :=
          (totalDegree_mul _ _).trans (by
            have := MvPolynomial.totalDegree_X_le (R := R) (v, b); omega)
        refine ⟨(X (v, b) * p) :: ms1, hms2, ?_, fun q hq => ?_⟩
        · simp only [ms1, PC.degree_cons, max_le_iff]
          exact ⟨hdegXp, hd.1.trans (by omega), hdm⟩
        · rcases List.mem_cons.1 hq with rfl | hqls
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmem q hqls))
    | @linear ls p q a c _ hp hq ih =>
      intro hd
      rw [PC.degree_cons, max_le_iff] at hd
      obtain ⟨ms, hms, hdm, hmem⟩ := ih hd.2
      have heq : C a * (X (v, b) * p) + C c * (X (v, b) * q) =
          X (v, b) * (C a * p + C c * q) := by ring
      have hdegL : (X (v, b) * (C a * p + C c * q)).totalDegree ≤ d + 1 :=
        (totalDegree_mul _ _).trans (by
          have := MvPolynomial.totalDegree_X_le (R := R) (v, b); omega)
      refine ⟨(X (v, b) * (C a * p + C c * q)) :: ms,
        heq ▸ hms.linear a c (hmem p hp) (hmem q hq), ?_, fun r hr => ?_⟩
      · rw [PC.degree_cons, max_le_iff]
        exact ⟨hdegL, hdm⟩
      · rcases List.mem_cons.1 hr with rfl | hrls
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem r hrls)
    | @mulVar ls p l _ hp ih =>
      intro hd
      rw [PC.degree_cons, max_le_iff] at hd
      obtain ⟨ms, hms, hdm, hmem⟩ := ih hd.2
      have heq : X l * (X (v, b) * p) = X (v, b) * (X l * p) := by ring
      have hdegM : (X (v, b) * (X l * p)).totalDegree ≤ d + 1 :=
        (totalDegree_mul _ _).trans (by
          have := MvPolynomial.totalDegree_X_le (R := R) (v, b); omega)
      refine ⟨(X (v, b) * (X l * p)) :: ms, heq ▸ hms.mulVar l (hmem p hp), ?_, fun r hr => ?_⟩
      · rw [PC.degree_cons, max_le_iff]
        exact ⟨hdegM, hdm⟩
      · rcases List.mem_cons.1 hr with rfl | hrls
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem r hrls)
  obtain ⟨ms₀, hms₀, hdm₀, hmem₀⟩ := hstep1 ls₁ hls₁ hdeg₁
  have hXb : X (v, b) ∈ ms₀ := by simpa using hmem₀ 1 h1₁
  -- Derive `0`, `X (v, b)`, and `X (v, !b) - 1`
  let ms₁ := 0 :: complementAxiom v :: ms₀
  have hms₁ : PC.IsProof (0 :: (F ++ PCR.axioms V R)) ms₁ :=
    (hms₀.mem (List.mem_cons_of_mem _ (List.mem_append_right _ (complementAxiom_mem_axioms v)))).mem
      List.mem_cons_self
  have hcomp_eq : C (1 : R) * complementAxiom v + C (-1 : R) * X (v, b) = X (v, !b) - 1 := by
    cases b <;>
      simp only [complementAxiom, map_one, map_neg, one_mul, neg_one_mul,
        Bool.not_false, Bool.not_true] <;> ring
  let base := (X (v, !b) - 1) :: ms₁
  have hbase : PC.IsProof (0 :: (F ++ PCR.axioms V R)) base := by
    change PC.IsProof (0 :: (F ++ PCR.axioms V R)) ((X (v, !b) - 1) :: ms₁)
    rw [← hcomp_eq]
    exact hms₁.linear 1 (-1) (List.mem_cons_of_mem _ List.mem_cons_self)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hXb))
  have hbase_deg : PC.degree base ≤ d + 1 := by
    have hdegX1 : (X (v, !b) - 1 : MvPolynomial (Literal V) R).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le (MvPolynomial.totalDegree_X_le _) (by simp))
    have hdegC := totalDegree_complementAxiom_le (R := R) v
    simp only [base, ms₁, PC.degree_cons, max_le_iff]
    exact ⟨hdegX1.trans (by omega), by simp, hdegC.trans (by omega), hdm₀⟩
  have hsubBase : [0, X (v, b), X (v, !b) - 1] ⊆ base := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hXb))
    · exact List.mem_cons_self
  -- Step 2: derive every `restrictPoly v (!b) f` for `f ∈ F`, and replay `ls₂`
  have hstep2 : ∀ G : List (MvPolynomial (Literal V) R), G ⊆ F →
      ∃ ms, PC.IsProof (0 :: (F ++ PCR.axioms V R)) ms ∧ PC.degree ms ≤ d + 1 ∧
        ∀ f ∈ G, restrictPoly v (!b) f ∈ ms := by
    intro G
    induction G with
    | nil => intro _; exact ⟨base, hbase, hbase_deg, by simp⟩
    | cons f G ih =>
      intro hGF
      have hfF : f ∈ F := hGF List.mem_cons_self
      obtain ⟨ms, hms, hdm, hmem⟩ := ih fun g hg => hGF (List.mem_cons_of_mem _ hg)
      obtain ⟨ks, hks, hdiff, hdk⟩ := exists_isProof_sub_restrictPoly_neg (R := R) v b f
      have hks' := hbase.comp hks hsubBase
      let ms1 := f :: ((ks ++ base) ++ ms)
      have hms1 : PC.IsProof (0 :: (F ++ PCR.axioms V R)) ms1 :=
        (hks'.append hms).mem (List.mem_cons_of_mem _ (List.mem_append_left _ hfF))
      have heq : C (1 : R) * f + C (-1 : R) * (f - restrictPoly v (!b) f) =
          restrictPoly v (!b) f := by
        simp only [map_one, map_neg, one_mul, neg_one_mul]
        ring
      have hms2 : PC.IsProof (0 :: (F ++ PCR.axioms V R)) (restrictPoly v (!b) f :: ms1) :=
        heq ▸ hms1.linear 1 (-1) List.mem_cons_self
          (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hdiff)))
      have hdf := hF f hfF
      refine ⟨restrictPoly v (!b) f :: ms1, hms2, ?_, fun g hg => ?_⟩
      · simp only [ms1, PC.degree_cons, PC.degree_append, max_le_iff]
        exact ⟨(totalDegree_restrictPoly_le v (!b) f).trans (by omega), hdf.trans (by omega),
          ⟨hdk.trans (by omega), hbase_deg⟩, hdm⟩
      · rcases List.mem_cons.1 hg with rfl | hgG
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_append_right _ (hmem g hgG)))
  obtain ⟨msF, hmsF, hdmF, hmemF⟩ := hstep2 F (List.Subset.refl _)
  have haddAxioms : ∀ A : List (MvPolynomial (Literal V) R),
      A ⊆ PCR.axioms V R → (∀ a ∈ A, a.totalDegree ≤ 2) →
      ∃ ms, PC.IsProof (0 :: (F ++ PCR.axioms V R)) ms ∧ PC.degree ms ≤ d + 1 ∧
        msF ⊆ ms ∧ A ⊆ ms := by
    intro A
    induction A with
    | nil => intro _ _; exact ⟨msF, hmsF, hdmF, List.Subset.refl _, by simp⟩
    | cons a A ih =>
      intro hA hdA
      obtain ⟨ms, hms, hdm, hsubF, hsubA'⟩ := ih (fun x hx => hA (List.mem_cons_of_mem _ hx))
        (fun x hx => hdA x (List.mem_cons_of_mem _ hx))
      have ha_mem := List.mem_cons_of_mem (0 : MvPolynomial (Literal V) R)
        (List.mem_append_right F (hA List.mem_cons_self))
      refine ⟨a :: ms, hms.mem ha_mem, ?_,
        fun x hx => List.mem_cons_of_mem _ (hsubF hx), fun x hx => ?_⟩
      · rw [PC.degree_cons, max_le_iff]
        exact ⟨(hdA a List.mem_cons_self).trans (by omega), hdm⟩
      · rcases List.mem_cons.1 hx with rfl | hxA
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsubA' hxA)
  obtain ⟨msAll, hmsAll, hdmAll, hsubF, hsubAx⟩ := haddAxioms (PCR.axioms V R) (List.Subset.refl _)
    (fun a ha => by
      rcases List.mem_append.1 ha with haC | haB
      · obtain ⟨u, _, rfl⟩ := List.mem_map.1 haC
        exact (totalDegree_complementAxiom_le u).trans (by decide)
      · obtain ⟨l, rfl⟩ := Algebraic.mem_boolAxioms.1 haB
        exact totalDegree_boolAxiom_le l)
  obtain ⟨ls₂, hls₂, h1₂, hdeg₂⟩ := h₂
  have hsub₂ : F.map (restrictPoly v (!b)) ++ PCR.axioms V R ⊆ msAll := by
    intro q hq
    rcases List.mem_append.1 hq with hqF | hqA
    · obtain ⟨f, hfF, rfl⟩ := List.mem_map.1 hqF
      exact hsubF (hmemF f hfF)
    · exact hsubAx hqA
  refine PC.RefutableInDegree.of_cons_zero ⟨ls₂ ++ msAll, hmsAll.comp hls₂ hsub₂,
    List.mem_append_left _ h1₂, ?_⟩
  rw [PC.degree_append, max_le_iff]
  exact ⟨hdeg₂, hdmAll⟩

/-! ### High-degree monomial counting and the PCR size–degree tradeoff -/

private noncomputable def allSqfreeMonomials [DecidableEq V]
    (ls : List (MvPolynomial (Literal V) R)) : Finset (Literal V →₀ ℕ) :=
  ls.foldr (fun (p : MvPolynomial (Literal V) R) (acc : Finset (Literal V →₀ ℕ)) =>
    p.support.image sqfree ∪ acc) ∅

private noncomputable def highMonomials [DecidableEq V] (d : ℕ)
    (ls : List (MvPolynomial (Literal V) R)) : Finset (Literal V →₀ ℕ) :=
  (allSqfreeMonomials ls).filter fun m => d < m.degree

private theorem mem_allSqfreeMonomials [DecidableEq V]
    {ls : List (MvPolynomial (Literal V) R)} {m : Literal V →₀ ℕ} :
    m ∈ allSqfreeMonomials ls ↔ ∃ p ∈ ls, ∃ m₀ ∈ p.support, sqfree m₀ = m := by
  induction ls with
  | nil => simp [allSqfreeMonomials]
  | cons p ls ih =>
    simp only [allSqfreeMonomials, List.foldr_cons, Finset.mem_union, Finset.mem_image,
      List.mem_cons] at ih ⊢
    rw [ih]
    constructor
    · rintro (⟨m₀, hm₀, rfl⟩ | ⟨q, hq, m₀, hm₀, rfl⟩)
      · exact ⟨p, Or.inl rfl, m₀, hm₀, rfl⟩
      · exact ⟨q, Or.inr hq, m₀, hm₀, rfl⟩
    · rintro ⟨q, rfl | hq, m₀, hm₀, rfl⟩
      · exact Or.inl ⟨m₀, hm₀, rfl⟩
      · exact Or.inr ⟨q, hq, m₀, hm₀, rfl⟩

private theorem mem_highMonomials [DecidableEq V] {d : ℕ}
    {ls : List (MvPolynomial (Literal V) R)} {m : Literal V →₀ ℕ} :
    m ∈ highMonomials d ls ↔
      (∃ p ∈ ls, ∃ m₀ ∈ p.support, sqfree m₀ = m) ∧ d < m.degree := by
  simp only [highMonomials, Finset.mem_filter, mem_allSqfreeMonomials]

private theorem card_highMonomials_le_size [DecidableEq V] (d : ℕ)
    (ls : List (MvPolynomial (Literal V) R)) :
    (highMonomials d ls).card ≤ PC.size ls := by
  have h1 : (highMonomials d ls).card ≤ (allSqfreeMonomials ls).card :=
    Finset.card_filter_le _ _
  refine h1.trans ?_
  clear h1
  induction ls with
  | nil => simp [allSqfreeMonomials]
  | cons p ls ih =>
    simp only [allSqfreeMonomials, List.foldr_cons, PC.size_cons] at ih ⊢
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le ih)

private theorem isProof_map_restrictPoly [DecidableEq V] [Fintype V] (v : V) (b : Bool)
    {F ls : List (MvPolynomial (Literal V) R)}
    (h : PC.IsProof (0 :: (F ++ PCR.axioms V R)) ls) :
    PC.IsProof (0 :: (F.map (restrictPoly v b) ++ PCR.axioms V R))
      (ls.map (restrictPoly v b)) := by
  induction h with
  | nil => exact .nil
  | @mem ls p _ hp ih =>
    refine ih.mem ?_
    rcases List.mem_cons.1 hp with rfl | hp'
    · simp
    · rcases List.mem_append.1 hp' with hpF | hpA
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.2 ⟨p, hpF, rfl⟩))
      · rcases List.mem_append.1 hpA with hpC | hpB
        · obtain ⟨u, _, rfl⟩ := List.mem_map.1 hpC
          by_cases huv : u = v
          · subst huv
            rw [restrictPoly_complementAxiom_self]
            exact List.mem_cons_self
          · rw [restrictPoly_complementAxiom_ne huv]
            exact List.mem_cons_of_mem _ (List.mem_append_right _ (complementAxiom_mem_axioms u))
        · obtain ⟨⟨u, c⟩, rfl⟩ := Algebraic.mem_boolAxioms.1 hpB
          by_cases huv : u = v
          · subst huv
            rw [restrictPoly_boolAxiom_self]
            exact List.mem_cons_self
          · rw [restrictPoly_boolAxiom_ne huv]
            exact List.mem_cons_of_mem _ (List.mem_append_right _ (boolAxiom_mem_axioms (u, c)))
  | @linear ls p q a c _ hp hq ih =>
    have heq : restrictPoly v b (C a * p + C c * q) =
        C a * restrictPoly v b p + C c * restrictPoly v b q := by
      simp [restrictPoly, map_add, map_mul]
    rw [List.map_cons, heq]
    exact ih.linear a c (List.mem_map.2 ⟨p, hp, rfl⟩) (List.mem_map.2 ⟨q, hq, rfl⟩)
  | @mulVar ls p l _ hp ih =>
    rw [List.map_cons, map_mul]
    obtain ⟨u, c⟩ := l
    by_cases huv : u = v
    · subst huv
      by_cases hcb : c = b
      · subst hcb
        rw [restrictPoly_X_same, one_mul]
        have heq : restrictPoly u c p = C (1 : R) * restrictPoly u c p +
            C (0 : R) * restrictPoly u c p := by simp
        exact heq ▸ ih.linear 1 0 (List.mem_map.2 ⟨p, hp, rfl⟩) (List.mem_map.2 ⟨p, hp, rfl⟩)
      · have hcb' : c = !b := by cases b <;> cases c <;> simp_all
        subst hcb'
        rw [restrictPoly_X_neg, zero_mul]
        exact ih.mem List.mem_cons_self
    · rw [restrictPoly_X_of_ne huv]
      exact ih.mulVar (u, c) (List.mem_map.2 ⟨p, hp, rfl⟩)

private theorem highMonomials_restrictPoly_subset [DecidableEq V] (d : ℕ) (v : V) (b : Bool)
    (ls : List (MvPolynomial (Literal V) R)) :
    highMonomials d (ls.map (restrictPoly v b)) ⊆
      ((highMonomials d ls).filter fun m => (v, !b) ∉ m.support).image
        fun m => m.erase (v, b) := by
  classical
  intro m hm
  obtain ⟨⟨q, hq, m', hm', rfl⟩, hdeg⟩ := mem_highMonomials.1 hm
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
  obtain ⟨m₀, hm₀, hneg0, rfl⟩ := exists_mem_support_of_mem_support_restrictPoly v b hm'
  rw [Finset.mem_image]
  refine ⟨sqfree m₀, Finset.mem_filter.2 ⟨mem_highMonomials.2 ⟨⟨p, hp, m₀, hm₀, rfl⟩, ?_⟩, ?_⟩,
    (sqfree_erase m₀ (v, b)).symm⟩
  · have hle : (sqfree (m₀.erase (v, b))).degree ≤ (sqfree m₀).degree := by
      rw [degree_sqfree_eq_card_support, degree_sqfree_eq_card_support]
      exact Finset.card_le_card fun l hl => by
        rw [Finsupp.mem_support_iff, Finsupp.erase_apply] at hl
        split_ifs at hl with heq
        · exact absurd rfl hl
        · exact Finsupp.mem_support_iff.2 hl
    omega
  · rw [support_sqfree, Finsupp.mem_support_iff]
    exact fun h => h hneg0

private theorem exists_lt_card_filter_support [DecidableEq V] (L : Finset (Literal V))
    (M : Finset (Literal V →₀ ℕ)) (d : ℕ)
    (hM : ∀ m ∈ M, m.support ⊆ L) (hwide : ∀ m ∈ M, d < m.support.card) (hne : M.Nonempty) :
    ∃ l ∈ L, d * M.card < (M.filter fun m => l ∈ m.support).card * L.card := by
  classical
  by_contra! h
  have hsum : ∑ l ∈ L, (M.filter fun m => l ∈ m.support).card = ∑ m ∈ M, m.support.card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hfilt : (L.filter fun l => l ∈ m.support) = m.support := by
      ext l
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hl => hM m hm hl
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, smul_eq_mul, mul_one]
  have hle : (∑ m ∈ M, m.support.card) * L.card ≤ L.card * (d * M.card) := by
    rw [← hsum, Finset.sum_mul]
    exact (Finset.sum_le_sum h).trans (by simp)
  have hge : M.card * (d + 1) ≤ ∑ m ∈ M, m.support.card := by
    calc M.card * (d + 1) = ∑ _m ∈ M, (d + 1) := by simp
      _ ≤ ∑ m ∈ M, m.support.card := Finset.sum_le_sum fun m hm => hwide m hm
  obtain ⟨m, hm⟩ := hne
  have hL : 0 < L.card := by
    have hms : 0 < m.support.card := by have := hwide m hm; omega
    obtain ⟨l, hl⟩ := Finset.card_pos.1 hms
    exact Finset.card_pos.2 ⟨l, hM m hm hl⟩
  have hMpos : 0 < M.card := Finset.card_pos.2 ⟨m, hm⟩
  have key := (Nat.mul_le_mul_right L.card hge).trans hle
  have := Nat.mul_pos hMpos hL
  nlinarith

private theorem refutableInDegree_of_highMonomials [DecidableEq V] [Fintype V] [Nontrivial R]
    (N d k : ℕ) :
    ∀ (n : ℕ) (U : Finset V) (F ls : List (MvPolynomial (Literal V) R)) (b : ℕ),
      U.card ≤ n → n ≤ N →
      PC.IsProof (0 :: (F ++ PCR.axioms V R)) ls → 1 ∈ ls →
      (∀ f ∈ F, f.totalDegree ≤ k) →
      (∀ p ∈ ls, ∀ m ∈ p.support, ∀ l ∈ m.support, l.1 ∈ U) →
      (highMonomials d ls).card * (2 * N - d) ^ b < (2 * N) ^ b →
      PCR.RefutableInDegree F (max (d + 1) (max k 2) + b) := by
  intro n
  induction n with
  | zero =>
    intro U F ls b hU _ hls h1 hF hvars _
    have hU0 : U = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hU)
    have hml : ∀ p ∈ ls, ∀ m ∈ p.support, (sqfree m).degree ≤ d := fun p hp m hm => by
      rw [degree_sqfree_eq_card_support]
      have hemp : m.support = ∅ := Finset.eq_empty_of_forall_notMem fun l hl => by
        have := hvars p hp m hm l hl
        simp [hU0] at this
      simp [hemp]
    exact (refutableInDegree_of_forall_multilinearize_degree_le hls h1 hF hml).mono
      (List.Subset.refl _) (by omega)
  | succ n ih =>
    intro U F ls b hU hnN hls h1 hF hvars hcount
    set M := highMonomials d ls with hMdef
    rcases Nat.eq_zero_or_pos M.card with hM0 | hMpos
    · have hml : ∀ p ∈ ls, ∀ m ∈ p.support, (sqfree m).degree ≤ d := fun p hp m hm => by
        by_contra! hgt
        have hmem : sqfree m ∈ M := mem_highMonomials.2 ⟨⟨p, hp, m, hm, rfl⟩, hgt⟩
        have := Finset.card_pos.2 ⟨sqfree m, hmem⟩
        omega
      exact (refutableInDegree_of_forall_multilinearize_degree_le hls h1 hF hml).mono
        (List.Subset.refl _) (by omega)
    let L : Finset (Literal V) := U ×ˢ (Finset.univ : Finset Bool)
    have hML : ∀ m ∈ M, m.support ⊆ L := fun m hm => by
      obtain ⟨⟨p, hp, m₀, hm₀, rfl⟩, _⟩ := mem_highMonomials.1 hm
      intro l hl
      rw [support_sqfree] at hl
      exact Finset.mem_product.2 ⟨hvars p hp m₀ hm₀ l hl, Finset.mem_univ _⟩
    have hMwide : ∀ m ∈ M, d < m.support.card := fun m hm => by
      obtain ⟨⟨_, _, m₀, _, rfl⟩, hdeg⟩ := mem_highMonomials.1 hm
      rwa [support_sqfree, ← degree_sqfree_eq_card_support]
    obtain ⟨⟨v, β⟩, hlL, hmany⟩ := exists_lt_card_filter_support L M d hML hMwide
      (Finset.card_pos.1 hMpos)
    have hvU : v ∈ U := (Finset.mem_product.1 hlL).1
    have hLcard : L.card = 2 * U.card := by
      simp [L, Finset.card_product, mul_comm]
    rw [hLcard] at hmany
    have hdN : d < 2 * N := by
      obtain ⟨m, hm⟩ := Finset.card_pos.1 hMpos
      have := hMwide m hm
      have := Finset.card_le_card (hML m hm)
      rw [hLcard] at this
      omega
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := b) fun hb => by
      simp only [hb, pow_zero, mul_one, Nat.lt_one_iff] at hcount
      omega
    have hU' : (U.erase v).card ≤ n := by
      rw [Finset.card_erase_of_mem hvU]; omega
    have hF' (γ : Bool) : ∀ f ∈ F.map (restrictPoly v γ), f.totalDegree ≤ k := fun f hf => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
      exact (totalDegree_restrictPoly_le v γ g).trans (hF g hg)
    have hvars' (γ : Bool) : ∀ q ∈ ls.map (restrictPoly v γ),
        ∀ m' ∈ q.support, ∀ l ∈ m'.support, l.1 ∈ U.erase v := fun q hq m' hm' l hl => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      obtain ⟨m₀, hm₀, hneg0, rfl⟩ := exists_mem_support_of_mem_support_restrictPoly v γ hm'
      have hlv : l ≠ (v, γ) := by
        intro hEq
        rw [Finsupp.mem_support_iff, hEq, Finsupp.erase_same] at hl
        exact hl rfl
      have hlm₀ : l ∈ m₀.support := by
        rw [Finsupp.mem_support_iff, Finsupp.erase_ne hlv] at hl
        exact Finsupp.mem_support_iff.2 hl
      have hlneg : l ≠ (v, !γ) := fun hEq =>
        Finsupp.mem_support_iff.1 hlm₀ (hEq ▸ hneg0)
      have hl1 : l.1 ≠ v := fun hEq => by
        obtain ⟨u, c⟩ := l
        dsimp at hEq
        subst hEq
        cases γ <;> cases c <;> simp_all
      exact Finset.mem_erase.2 ⟨hl1, hvars p hp m₀ hm₀ l hlm₀⟩
    have h1' (γ : Bool) : (1 : MvPolynomial (Literal V) R) ∈ ls.map (restrictPoly v γ) :=
      List.mem_map.2 ⟨1, h1, map_one _⟩
    -- Branch 1: `v ↦ !β`
    have hdeg1 : PCR.RefutableInDegree (F.map (restrictPoly v (!β)))
        (max (d + 1) (max k 2) + b) := by
      refine ih (U.erase v) (F.map (restrictPoly v (!β))) (ls.map (restrictPoly v (!β))) b
        hU' (by omega) (isProof_map_restrictPoly v (!β) hls) (h1' (!β)) (hF' (!β))
        (hvars' (!β)) ?_
      have hcard1 : (highMonomials d (ls.map (restrictPoly v (!β)))).card ≤
          (M.filter fun m => (v, β) ∉ m.support).card := by
        have hsub := highMonomials_restrictPoly_subset d v (!β) ls
        rw [Bool.not_not] at hsub
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      have hsplit : (M.filter fun m => (v, β) ∈ m.support).card +
          (M.filter fun m => (v, β) ∉ m.support).card = M.card :=
        Finset.card_filter_add_card_filter_not _
      have hstep : (highMonomials d (ls.map (restrictPoly v (!β)))).card * (2 * N) <
          M.card * (2 * N - d) := by
        rw [Nat.mul_sub, Nat.lt_sub_iff_add_lt]
        have hUle : 2 * U.card ≤ 2 * N := by omega
        have hmany' : d * M.card < (M.filter fun m => (v, β) ∈ m.support).card * (2 * N) :=
          hmany.trans_le (Nat.mul_le_mul_left _ hUle)
        nlinarith
      refine Nat.lt_of_mul_lt_mul_right (a := 2 * N) ?_
      rw [pow_succ, pow_succ] at hcount
      linarith [Nat.mul_lt_mul_of_pos_right hstep (Nat.pow_pos (n := b) (by omega : 0 < 2 * N - d))]
    -- Branch 2: `v ↦ β`
    have hdeg2 : PCR.RefutableInDegree (F.map (restrictPoly v β))
        (max (d + 1) (max k 2) + (b + 1)) := by
      refine ih (U.erase v) (F.map (restrictPoly v β)) (ls.map (restrictPoly v β)) (b + 1)
        hU' (by omega) (isProof_map_restrictPoly v β hls) (h1' β) (hF' β) (hvars' β) ?_
      have hcard2 : (highMonomials d (ls.map (restrictPoly v β))).card ≤ M.card :=
        ((Finset.card_le_card (highMonomials_restrictPoly_subset d v β ls)).trans
          Finset.card_image_le).trans (Finset.card_filter_le _ _)
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hcard2) hcount
    set w := max (d + 1) (max k 2) + b
    have hw2 : 2 ≤ w := by omega
    have hFw : ∀ f ∈ F, f.totalDegree ≤ w := fun f hf => (hF f hf).trans (by omega)
    have hdeg2' : PCR.RefutableInDegree (F.map (restrictPoly v (!(!β)))) (w + 1) := by
      rw [Bool.not_not]
      exact hdeg2
    have hres := RefutableInDegree.of_restrict (v := v) (b := !β) (d := w) hw2 hFw hdeg1 hdeg2'
    simpa only [w, Nat.add_assoc] using hres

private theorem support_card_le_size_of_mem {σ : Type*} {p : MvPolynomial σ R}
    {ls : List (MvPolynomial σ R)} (hp : p ∈ ls) : p.support.card ≤ PC.size ls := by
  induction ls with
  | nil => simp at hp
  | cons q ls ih =>
    rcases List.mem_cons.1 hp with rfl | hp'
    · simp only [PC.size_cons]; omega
    · simp only [PC.size_cons]; have := ih hp'; omega

private theorem add_support_card_le_size_of_ne {σ : Type*} {p q : MvPolynomial σ R}
    {ls : List (MvPolynomial σ R)} (hp : p ∈ ls) (hq : q ∈ ls) (hne : p ≠ q) :
    p.support.card + q.support.card ≤ PC.size ls := by
  induction ls with
  | nil => simp at hp
  | cons r ls ih =>
    rcases List.mem_cons.1 hp with rfl | hp'
    · rcases List.mem_cons.1 hq with rfl | hq'
      · exact absurd rfl hne
      · simp only [PC.size_cons]
        exact Nat.add_le_add_left (support_card_le_size_of_mem hq') _
    · rcases List.mem_cons.1 hq with rfl | hq'
      · simp only [PC.size_cons]
        have := support_card_le_size_of_mem hp'
        omega
      · simp only [PC.size_cons]
        have := ih hp' hq'
        omega

/-- **Combinatorial PCR size–degree reduction**: if `F` over `N` variables has initial degree at
most `k`, a PCR refutation of monomial size at most `s`, and `s * (2 * N - d) ^ b < (2 * N) ^ b`,
then `F` has a PCR refutation of degree at most `max (d + 1) (max k 2) + b`. -/
theorem RefutableInDegree.of_refutableInSize [Fintype V] [Nontrivial R]
    {F : List (MvPolynomial (Literal V) R)} {k s N d b : ℕ}
    (hF : ∀ f ∈ F, f.totalDegree ≤ k) (hN : Fintype.card V ≤ N)
    (hs : PCR.RefutableInSize F s) (hsdb : s * (2 * N - d) ^ b < (2 * N) ^ b) :
    PCR.RefutableInDegree F (max (d + 1) (max k 2) + b) := by
  classical
  obtain ⟨ls, hls, h1, hsize⟩ := hs
  refine refutableInDegree_of_highMonomials N d k N Finset.univ F ls b (by simpa using hN) le_rfl
    (hls.mono (List.subset_cons_self 0 _)) h1 hF (fun _ _ _ _ l _ => Finset.mem_univ l.1) ?_
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ ((card_highMonomials_le_size d ls).trans hsize)) hsdb

/-- **The PCR size–degree tradeoff**: over any nontrivial commutative ring (in particular any
field), if `F` over at most `N` variables has initial degree at most `k` and a PCR refutation of
monomial size at most `s`, then `F` has a PCR refutation of degree `d` satisfying
`(d : ℝ) ≤ max k 2 + 2 * √(2 * N * Real.log s) + 3`. -/
theorem exists_refutableInDegree_le_of_refutableInSize [Fintype V] [Nontrivial R]
    {F : List (MvPolynomial (Literal V) R)} {k s N : ℕ}
    (hF : ∀ f ∈ F, f.totalDegree ≤ k) (hN : Fintype.card V ≤ N)
    (hs : PCR.RefutableInSize F s) :
    ∃ d : ℕ, PCR.RefutableInDegree F d ∧
      (d : ℝ) ≤ (max k 2 : ℕ) + 2 * √(2 * N * Real.log s) + 3 := by
  classical
  obtain ⟨ls, hls, h1, hsize⟩ := hs
  have hs1 : (1 : ℝ) ≤ s := by
    have hcard1 : 1 ≤ (1 : MvPolynomial (Literal V) R).support.card := by
      simp [MvPolynomial.support_one]
    exact_mod_cast (hcard1.trans (support_card_le_size_of_mem h1)).trans hsize
  have hlog : 0 ≤ Real.log s := Real.log_nonneg hs1
  by_cases htriv : N = 0 ∨ s ≤ 1
  · refine ⟨max 1 (max k 2), ?_, ?_⟩
    · rcases htriv with rfl | hs_le1
      · have hcard0 : Fintype.card V = 0 := Nat.le_zero.1 hN
        have hVemp : (Finset.univ : Finset V) = ∅ := Finset.card_eq_zero.1 hcard0
        have hml : ∀ p ∈ ls, ∀ m ∈ p.support, (sqfree m).degree ≤ 0 := fun _ _ m _ => by
          rw [degree_sqfree_eq_card_support]
          have hemp : m.support = ∅ := Finset.eq_empty_of_forall_notMem fun l _ => by
            have := Finset.mem_univ l.1
            simp [hVemp] at this
          simp [hemp]
        exact refutableInDegree_of_forall_multilinearize_degree_le
          (hls.mono (List.subset_cons_self 0 _)) h1 hF hml
      · have hml : ∀ p ∈ ls, ∀ m ∈ p.support, (sqfree m).degree ≤ 0 := fun p hp m hm => by
          have hcard1 : 1 ≤ (1 : MvPolynomial (Literal V) R).support.card := by
            simp [MvPolynomial.support_one]
          have hcardp : 1 ≤ p.support.card := Finset.card_pos.2 ⟨m, hm⟩
          have hpeq : p = 1 := by
            by_contra hne
            have h2 := add_support_card_le_size_of_ne hp h1 hne
            omega
          subst hpeq
          have hm0 : m = 0 := by simpa [MvPolynomial.support_one] using hm
          simp [hm0]
        exact refutableInDegree_of_forall_multilinearize_degree_le
          (hls.mono (List.subset_cons_self 0 _)) h1 hF hml
    · have hsq0 : 0 ≤ √(2 * (N : ℝ) * Real.log s) := Real.sqrt_nonneg _
      have hmax : ((max 1 (max k 2) : ℕ) : ℝ) ≤ (max k 2 : ℕ) + 1 := by
        exact_mod_cast (show max 1 (max k 2) ≤ max k 2 + 1 by omega)
      linarith
  push Not at htriv
  obtain ⟨hN0, hs_gt1⟩ := htriv
  set L := 2 * (N : ℝ) * Real.log s
  have hLpos : 0 < L := by
    have : 0 < Real.log s := Real.log_pos (by exact_mod_cast hs_gt1)
    positivity
  set d := ⌈√L⌉₊
  set b := ⌊L / d⌋₊ + 1
  have hsqrt : 0 < √L := Real.sqrt_pos.2 hLpos
  have hdpos : (0 : ℝ) < d := hsqrt.trans_le (Nat.le_ceil _)
  have hLd : L / d ≤ √L := by
    rw [div_le_iff₀ hdpos]
    calc L = √L * √L := (Real.mul_self_sqrt hLpos.le).symm
      _ ≤ √L * d := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hsqrt.le
  have hsdb : s * (2 * N - d) ^ b < (2 * N) ^ b := by
    rcases le_or_gt (2 * N) d with hdN | hdN
    · rw [Nat.sub_eq_zero_of_le hdN, zero_pow (by omega), mul_zero]
      positivity
    have hN' : (0 : ℝ) < 2 * N := by positivity
    have hdb : L < d * b := by
      rw [← div_lt_iff₀' hdpos]
      exact_mod_cast Nat.lt_floor_add_one (L / d)
    have h1eq : ((2 * N - d : ℕ) : ℝ) = 2 * N * (1 - d / (2 * N)) := by
      rw [Nat.cast_sub hdN.le]
      field_simp
      push_cast
      ring
    have hx0 : 0 ≤ 1 - (d : ℝ) / (2 * N) := by
      rw [sub_nonneg, div_le_one hN']
      exact_mod_cast hdN.le
    have hx1 : 1 - (d : ℝ) / (2 * N) ≤ Real.exp (-(d / (2 * N))) := by
      linarith [Real.add_one_le_exp (-((d : ℝ) / (2 * N)))]
    have hexp : ((2 * N - d : ℕ) : ℝ) ^ b ≤ (2 * N) ^ b * Real.exp (b * -(d / (2 * N))) := by
      rw [h1eq, mul_pow, Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx1 b) (by positivity)
    have hlt : (s : ℝ) * Real.exp (b * -(d / (2 * N))) < 1 := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < s), ← Real.exp_add, Real.exp_lt_one_iff]
      have : Real.log s < d * b / (2 * N) := by
        rw [lt_div_iff₀ hN']
        linarith
      have h2 : (b : ℝ) * -(d / (2 * N)) = -(d * b / (2 * N)) := by ring
      linarith
    have : (s : ℝ) * ((2 * N - d : ℕ) : ℝ) ^ b < (2 * N) ^ b := by
      calc (s : ℝ) * ((2 * N - d : ℕ) : ℝ) ^ b
          ≤ s * ((2 * N) ^ b * Real.exp (b * -(d / (2 * N)))) := by gcongr
        _ = (2 * N) ^ b * (s * Real.exp (b * -(d / (2 * N)))) := by ring
        _ < (2 * N) ^ b * 1 := mul_lt_mul_of_pos_left hlt (by positivity)
        _ = (2 * N) ^ b := mul_one _
    exact_mod_cast this
  refine ⟨_, RefutableInDegree.of_refutableInSize hF hN ⟨ls, hls, h1, hsize⟩ hsdb, ?_⟩
  have hd' : (d : ℝ) ≤ √L + 1 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg L)).le
  have hb' : (b : ℝ) ≤ √L + 1 := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith [(Nat.floor_le (div_nonneg hLpos.le hdpos.le)).trans hLd]
  have hmax : ((max (d + 1) (max k 2) + b : ℕ) : ℝ) ≤ (d : ℝ) + 1 + (max k 2 : ℕ) + b := by
    have : max (d + 1) (max k 2) + b ≤ d + 1 + max k 2 + b := by omega
    exact_mod_cast this
  linarith

/-- **Degree lower bounds imply exponential PCR monomial-size lower bounds**: if `F` over at most
`N` variables has initial degree at most `k` and every PCR refutation requires degree at least
`D ≥ max k 2 + 3`, then every PCR refutation has monomial size at least
`exp (((D - max k 2 - 3) ^ 2) / (8 * N))`. -/
theorem exp_le_of_refutableInSize [Fintype V] [Nontrivial R]
    {F : List (MvPolynomial (Literal V) R)} {k N D s : ℕ}
    (hF : ∀ f ∈ F, f.totalDegree ≤ k) (hN : Fintype.card V ≤ N)
    (hD : ∀ d, PCR.RefutableInDegree F d → D ≤ d) (hkD : max k 2 + 3 ≤ D)
    (hs : PCR.RefutableInSize F s) :
    Real.exp (((D : ℝ) - (max k 2 : ℕ) - 3) ^ 2 / (8 * N)) ≤ s := by
  obtain ⟨d, hd, hdle⟩ := exists_refutableInDegree_le_of_refutableInSize hF hN hs
  have he : (D : ℝ) ≤ d := by exact_mod_cast hD d hd
  have hs1 : (1 : ℝ) ≤ s := by
    obtain ⟨ls, -, h1, hsize⟩ := hs
    have hcard1 : 1 ≤ (1 : MvPolynomial (Literal V) R).support.card := by
      simp [MvPolynomial.support_one]
    exact_mod_cast (hcard1.trans (support_card_le_size_of_mem h1)).trans hsize
  have hlog := Real.log_nonneg hs1
  have hkD' : ((max k 2 : ℕ) : ℝ) + 3 ≤ D := by exact_mod_cast hkD
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · simpa using hs1
  rw [← Real.exp_log (by linarith : (0 : ℝ) < s), Real.exp_le_exp, div_le_iff₀ (by positivity)]
  have hx : (D : ℝ) - (max k 2 : ℕ) - 3 ≤ 2 * √(2 * N * Real.log s) := by linarith
  have hsq := pow_le_pow_left₀ (by linarith) hx 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  nlinarith

end RestrictAndMultilinear

end PCR

/-! ### PCR degree and exponential size lower bounds for Tseitin formulas -/

namespace Tseitin

variable {V E K : Type*} [Field K] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- **PCR degree lower bound for Tseitin formulas**: over any field of characteristic other than
`2`, on a connected multigraph, every PCR refutation of a Tseitin formula has degree at least half
the minimum balanced cut `e(G)`. -/
theorem minBalancedCut_le_two_mul_of_pcr_refutableInDegree {ends : E → Sym2 V} {χ : V → Bool}
    (h2 : (2 : K) ≠ 0) (hG : (Multigraph.toSimpleGraph ends).Connected) {d : ℕ}
    (h : PC.RefutableInDegree ((CNF.tseitinFormula ends χ).toPCRPolys K) d) :
    Multigraph.minBalancedCut ends ≤ 2 * d := by
  have hpc := PC.RefutableInDegree.of_pcr_eliminateTwin h
  have hmap : ((CNF.tseitinFormula ends χ).map fun c => c.toPCRPoly K).map (PCR.eliminateTwin K) =
      (CNF.tseitinFormula ends χ).toBoolPolys K := by
    rw [List.map_map, CNF.toBoolPolys]
    refine List.map_congr_left fun c hc => ?_
    obtain ⟨v, hv⟩ := CNF.mem_tseitinFormula.1 hc
    obtain ⟨A, _, rfl⟩ := List.mem_map.1 hv
    exact PCR.eliminateTwin_toPCRPoly_exclude _ _
  rw [hmap] at hpc
  exact minBalancedCut_le_two_mul_of_pc_refutableInDegree h2 hG hpc

/-- **PCR exponential monomial-size lower bound for Tseitin formulas**: over a field of
characteristic other than `2`, on a connected multigraph with vertex degrees at most `Δ` and `M`
edges, if `e(G) / 2 ≥ max Δ 2 + 3`, every PCR refutation of the Tseitin formula has monomial size
at least `exp (((e(G) / 2 - max Δ 2 - 3) ^ 2) / (8 * M))`. -/
theorem exp_le_of_pcr_refutableInSize {ends : E → Sym2 V} {χ : V → Bool}
    (h2 : (2 : K) ≠ 0) (hG : (Multigraph.toSimpleGraph ends).Connected) {Δ M s : ℕ}
    (hΔ : ∀ v, #(Multigraph.incidence ends v) ≤ Δ) (hM : Fintype.card E ≤ M)
    (hcut : max Δ 2 + 3 ≤ (Multigraph.minBalancedCut ends + 1) / 2)
    (hs : PC.RefutableInSize ((CNF.tseitinFormula ends χ).toPCRPolys K) s) :
    Real.exp ((((Multigraph.minBalancedCut ends + 1) / 2 : ℕ) - (max Δ 2 : ℕ) - 3 : ℝ) ^ 2 /
        (8 * M)) ≤ s := by
  refine PCR.exp_le_of_refutableInSize (k := Δ) (N := M)
    (D := (Multigraph.minBalancedCut ends + 1) / 2) ?_ hM ?_ hcut hs
  · intro f hf
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
    exact (c.totalDegree_toPCRPoly_le (R := K)).trans
      ((List.toFinset_card_le c).trans (CNF.length_le_of_mem_tseitinFormula hΔ hc))
  · intro d hd
    have hle := minBalancedCut_le_two_mul_of_pcr_refutableInDegree h2 hG hd
    omega

end Tseitin

namespace CNF

universe u

/-- **Expander Tseitin formulas require linear PCR degree and exponential PCR monomial size**:
for every `n ≥ 10000000`, there is an unsatisfiable `120`-CNF on `m ≤ 120 * n` variables such that
over every field `K` of characteristic other than `2`, every PCR refutation has degree at least
`n / 36000` and monomial size at least `exp (n / 10000000000000)`. -/
theorem exists_forall_pcr_tseitin_degree_and_size_lower_bound :
    ∀ n ≥ 10000000, ∃ m ≤ 120 * n, ∃ φ : CNF (Fin m),
      φ.length ≤ 2 ^ 120 * n ∧ (∀ c ∈ φ, c.length ≤ 120) ∧ ¬ φ.Satisfiable ∧
      ∀ (K : Type u) [Field K], (2 : K) ≠ 0 →
        (∀ d, PC.RefutableInDegree (φ.toPCRPolys K) d → n ≤ 36000 * d) ∧
        (∀ s, PC.RefutableInSize (φ.toPCRPolys K) s →
          Real.exp ((n : ℝ) / 10000000000000) ≤ s) := by
  intro n hn
  have : NeZero n := ⟨by omega⟩
  obtain ⟨m, hm, ends, hdeg, hG, he⟩ := Multigraph.exists_expander n (by omega)
  let χ : Fin n → Bool := fun v => decide (v = 0)
  refine ⟨m, hm, tseitinFormula ends χ, ?_, fun c hc => ?_, not_satisfiable_tseitinFormula ?_,
    fun K _ h2 => ⟨fun d hd => ?_, fun s hs => ?_⟩⟩
  · simpa [mul_comm] using length_tseitinFormula_le (χ := χ) hdeg
  · exact length_le_of_mem_tseitinFormula hdeg hc
  · simp [χ, parityOn, filter_eq']
  · have h' : (Multigraph.minBalancedCut ends : ℝ) ≤ 2 * d := by
      exact_mod_cast Tseitin.minBalancedCut_le_two_mul_of_pcr_refutableInDegree h2 hG hd
    have : (n : ℝ) ≤ 36000 * d := by linarith
    exact_mod_cast this
  · set D := (Multigraph.minBalancedCut ends + 1) / 2
    have hcutNat : n ≤ 36000 * D := by
      have h1 : (n : ℝ) ≤ 18000 * Multigraph.minBalancedCut ends := by linarith
      have h2' : Multigraph.minBalancedCut ends ≤ 2 * D := by omega
      have h3 : (Multigraph.minBalancedCut ends : ℝ) ≤ 2 * D := by exact_mod_cast h2'
      have h4 : (n : ℝ) ≤ 36000 * D := by linarith
      exact_mod_cast h4
    have hDge : max 120 2 + 3 ≤ D := by omega
    have hexp := Tseitin.exp_le_of_pcr_refutableInSize (M := 120 * n) h2 hG hdeg
      (by simpa using hm) hDge hs
    refine le_trans (Real.exp_le_exp.2 ?_) hexp
    change (n : ℝ) / 10000000000000 ≤
      ((D : ℝ) - (max 120 2 : ℕ) - 3) ^ 2 / (8 * (120 * n : ℕ))
    have hnR : (10000000 : ℝ) ≤ n := by exact_mod_cast hn
    have hDR : (n : ℝ) / 36000 ≤ D := by
      have : (n : ℝ) ≤ 36000 * D := by exact_mod_cast hcutNat
      linarith
    have hmax : ((max 120 2 : ℕ) : ℝ) = 120 := by norm_num
    have hdiff : (n : ℝ) / 72000 ≤ (D : ℝ) - (max 120 2 : ℕ) - 3 := by linarith
    have hsq : ((n : ℝ) / 72000) ^ 2 ≤ ((D : ℝ) - (max 120 2 : ℕ) - 3) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdiff 2
    have hden : (0 : ℝ) < 8 * (120 * n : ℕ) := by positivity
    rw [div_le_div_iff₀ (by norm_num) hden]
    have hcast : (8 * ((120 * n : ℕ) : ℝ)) = 960 * (n : ℝ) := by push_cast; ring
    rw [hcast]
    nlinarith

end CNF

end Cslib.Logic.PL
