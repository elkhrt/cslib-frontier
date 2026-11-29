module

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.US
public import CslibFrontier.Computability.Complexity.Problems.CSP.Basic
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Problems.CountingSAT
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.Problems.USAT
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Unique-Solution Constraint Satisfaction Problems

Defines the unique-solution constraint satisfaction problem `UCSP` over an arbitrary finite domain
and establishes its baseline complexity upper bounds via a polynomial-time equimodel one-hot CNF
compilation:
- `ucsp_mem_US`: for every finite constraint language over a nonempty finite domain `D`,
  `UCSP arity sem ∈ US`.
- `ucsp_mem_coNP_of_const`: if a constant value `d₀ : D` satisfies every relation in the
  constraint language, then `UCSP arity sem ∈ coNP`.
-/

public section

namespace CslibFrontier.Computability.Complexity.Problems.CSP

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-- The unique-solution constraint satisfaction problem over domain `D`: well-formed CSP instances
admitting a unique satisfying assignment on their occurring variables `F.vars`. -/
@[expose] def UCSP {Rel D : Type*} (arity : Rel → ℕ) (sem : Rel → List D → Bool) :
    Set (CSP Rel ℕ) :=
  {F | F.WellFormed arity ∧
    ∃ σ : ℕ → D, F.eval sem σ = true ∧
      ∀ τ : ℕ → D, F.eval sem τ = true → ∀ v ∈ F.vars, τ v = σ v}

/-- Membership characterization for `UCSP`. -/
theorem mem_UCSP {Rel D : Type*} {arity : Rel → ℕ} {sem : Rel → List D → Bool} {F : CSP Rel ℕ} :
    F ∈ UCSP arity sem ↔ F.WellFormed arity ∧
      ∃ σ : ℕ → D, F.eval sem σ = true ∧
        ∀ τ : ℕ → D, F.eval sem τ = true → ∀ v ∈ F.vars, τ v = σ v :=
  Iff.rfl

/-- One-hot clauses enforcing that a variable `v` takes exactly one value in `Fin d`. -/
@[expose] def oneHotVarClauses (d : ℕ) (v : ℕ) : CNF ℕ :=
  ((List.range d).map fun a => (d * v + a, true)) ::
    (List.range d).flatMap fun a =>
      ((List.range d).filter fun b => decide (a < b)).map fun b =>
        [(d * v + a, false), (d * v + b, false)]

/-- Compile a finite-domain CSP instance into an equimodel one-hot CNF over `ℕ`. -/
@[expose] def oneHotCompile {Rel : Type*} (d : ℕ) (forbidTable : Rel → List (List ℕ))
    (F : CSP Rel ℕ) : CNF ℕ :=
  F.vars.flatMap (oneHotVarClauses d) ++
    F.flatMap fun c =>
      (forbidTable c.rel).map fun t =>
        (c.scope.zip t).map fun (v, a) => (d * v + a, false)

private theorem eval_oneHotVarClauses {d : ℕ} (v : ℕ) (σ : ℕ → Bool) :
    (oneHotVarClauses d v).eval σ = true ↔
      ∃! a : Fin d, σ (d * v + a.val) = true := by
  unfold oneHotVarClauses
  rw [CNF.eval_cons, Bool.and_eq_true]
  simp only [CNF.eval, List.all_eq_true, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hatleast, hatmost⟩
    simp only [Clause.eval, List.any_map, List.any_eq_true, List.mem_range,
      Function.comp_apply, Literal.eval, beq_true] at hatleast
    obtain ⟨a, ha, hσa⟩ := hatleast
    refine ⟨⟨a, ha⟩, hσa, fun b hb => Fin.ext ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hcl := hatmost [(d * v + b.val, false), (d * v + a, false)]
        ⟨b.val, b.isLt, a, ⟨ha, hlt⟩, rfl⟩
      simp [Clause.eval, Literal.eval, hb, hσa] at hcl
    · have hcl := hatmost [(d * v + a, false), (d * v + b.val, false)]
        ⟨a, ha, b.val, ⟨b.isLt, hlt⟩, rfl⟩
      simp [Clause.eval, Literal.eval, hb, hσa] at hcl
  · rintro ⟨a, ha, huniq⟩
    refine ⟨?_, ?_⟩
    · simp only [Clause.eval, List.any_map, List.any_eq_true, List.mem_range,
        Function.comp_apply, Literal.eval, beq_true]
      exact ⟨a.val, a.isLt, ha⟩
    · rintro _ ⟨i, hi, j, ⟨hj, hij⟩, rfl⟩
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Literal.eval,
        Bool.or_eq_true, beq_false, Bool.not_eq_true']
      by_cases h1 : σ (d * v + i) = true
      · right
        by_contra h2
        have h2' : σ (d * v + j) = true := Bool.eq_true_of_not_eq_false h2
        have hi' : (⟨i, hi⟩ : Fin d) = a := huniq ⟨i, hi⟩ h1
        have hj' : (⟨j, hj⟩ : Fin d) = a := huniq ⟨j, hj⟩ h2'
        have hEq : i = j := congrArg Fin.val (hi'.trans hj'.symm)
        omega
      · left; exact Bool.eq_false_iff.mpr h1

private theorem computableInPolyTime_oneHotCompile {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (d : ℕ) (forbidTable : Rel → List (List ℕ)) :
    ComputableInPolyTime (oneHotCompile d forbidTable)
      (encCSP encRel encNat) encCNF := by
  have hvar : ComputableInPolyTime (oneHotVarClauses d) encNat encCNF := by
    let encLit := encPair encNat encBool
    let encClause := encList encLit
    have hfirst : ComputableInPolyTime
        (fun v : ℕ => (List.range d).map fun a => (d * v + a, true))
        encNat encClause := by
      refine ComputableInPolyTime.mapWithInput (encA := encUnary)
        (ComputableInPolyTime.const (encOut := encList encUnary) (List.range d)) ?_
      have hdv : ComputableInPolyTime (fun p : ℕ × ℕ => d * p.1)
          (encPair encNat encUnary) encNat :=
        ComputableInPolyTime.of_enc_eq
          (ComputableInPolyTime.binary_mul.comp
            ((ComputableInPolyTime.const d).prod (ComputableInPolyTime.fst encNat encUnary)))
          fun _ => rfl
      have ha : ComputableInPolyTime (fun p : ℕ × ℕ => p.2)
          (encPair encNat encUnary) encNat :=
        ComputableInPolyTime.of_enc_eq
          (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encNat encUnary))
          fun _ => rfl
      have hsum : ComputableInPolyTime (fun p : ℕ × ℕ => d * p.1 + p.2)
          (encPair encNat encUnary) encNat :=
        ComputableInPolyTime.of_enc_eq
          (ComputableInPolyTime.binary_add.comp (hdv.prod ha)) fun _ => rfl
      exact hsum.prod (ComputableInPolyTime.const true)
    have hrest : ComputableInPolyTime
        (fun v : ℕ => (List.range d).flatMap fun a =>
          ((List.range d).filter fun b => decide (a < b)).map fun b =>
            [(d * v + a, false), (d * v + b, false)])
        encNat encCNF := by
      refine ComputableInPolyTime.flatMapWithInput (encA := encUnary)
        (ComputableInPolyTime.const (encOut := encList encUnary) (List.range d)) ?_
      have hfilt' : ComputableInPolyTime
          (fun p : ℕ × ℕ => (List.range d).filter fun b => decide (p.2 < b))
          (encPair encNat encUnary) (encList encUnary) := by
        refine ComputableInPolyTime.filterWithInput (encA := encUnary)
          (ComputableInPolyTime.const (encOut := encList encUnary) (List.range d)) ?_
        have hp2 := ComputableInPolyTime.of_enc_eq
          ((ComputableInPolyTime.snd encNat encUnary).comp
            (ComputableInPolyTime.fst (encPair encNat encUnary) encUnary)) fun _ => rfl
        exact ComputableInPolyTime.unary_lt' hp2
          (ComputableInPolyTime.snd (encPair encNat encUnary) encUnary)
      refine ComputableInPolyTime.mapWithInput hfilt' ?_
      let encQ := encPair (encPair encNat encUnary) encUnary
      have hdv : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => d * q.1.1) encQ encNat :=
        ComputableInPolyTime.of_enc_eq
          (ComputableInPolyTime.binary_mul.comp
            ((ComputableInPolyTime.const d).prod
              ((ComputableInPolyTime.fst encNat encUnary).comp
                (ComputableInPolyTime.fst (encPair encNat encUnary) encUnary))))
          fun _ => rfl
      have ha : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.2) encQ encNat :=
        ComputableInPolyTime.of_enc_eq
          (ComputableInPolyTime.unary_to_binary.comp
            ((ComputableInPolyTime.snd encNat encUnary).comp
              (ComputableInPolyTime.fst (encPair encNat encUnary) encUnary)))
          fun _ => rfl
      have hb : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.2) encQ encNat :=
        ComputableInPolyTime.of_enc_eq
          (ComputableInPolyTime.unary_to_binary.comp
            (ComputableInPolyTime.snd (encPair encNat encUnary) encUnary))
          fun _ => rfl
      have hl1 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => (d * q.1.1 + q.1.2, false))
          encQ encLit :=
        (ComputableInPolyTime.of_enc_eq
          (ComputableInPolyTime.binary_add.comp (hdv.prod ha)) fun _ => rfl).prod
          (ComputableInPolyTime.const false)
      have hl2 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => (d * q.1.1 + q.2, false))
          encQ encLit :=
        (ComputableInPolyTime.of_enc_eq
          (ComputableInPolyTime.binary_add.comp (hdv.prod hb)) fun _ => rfl).prod
          (ComputableInPolyTime.const false)
      have htail : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => [(d * q.1.1 + q.2, false)])
          encQ encClause :=
        ComputableInPolyTime.of_enc_eq
          ((ComputableInPolyTime.cons encLit).comp (hl2.prod (ComputableInPolyTime.const [])))
          fun _ => rfl
      exact ComputableInPolyTime.of_enc_eq
        ((ComputableInPolyTime.cons encLit).comp (hl1.prod htail)) fun _ => rfl
    exact ComputableInPolyTime.of_enc_eq
      ((ComputableInPolyTime.cons encClause).comp (hfirst.prod hrest)) fun _ => rfl
  have hpart1 : ComputableInPolyTime (fun F : CSP Rel ℕ => F.vars.flatMap (oneHotVarClauses d))
      (encCSP encRel encNat) encCNF := by
    have hvars : ComputableInPolyTime (fun F : CSP Rel ℕ => F.vars)
        (encCSP encRel encNat) (encList encNat) :=
      ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.id'
        (encConstraint_scope_polyTime
          (ComputableInPolyTime.snd (encCSP encRel encNat) (encConstraint encRel encNat)))
    have hvar2 := ComputableInPolyTime.of_enc_eq
      (hvar.comp (ComputableInPolyTime.snd (encCSP encRel encNat) encNat)) fun _ => rfl
    exact ComputableInPolyTime.flatMapWithInput hvars hvar2
  have hpart2 : ComputableInPolyTime
      (fun F : CSP Rel ℕ => F.flatMap fun c =>
        (forbidTable c.rel).map fun t =>
          (c.scope.zip t).map fun p => (d * p.1 + p.2, false))
      (encCSP encRel encNat) encCNF := by
    have ht : ComputableInPolyTime forbidTable encRel (encList (encList encUnary)) :=
      ComputableInPolyTime.of_finite _
    refine ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.id' ?_
    have hft : ComputableInPolyTime
        (fun p : CSP Rel ℕ × Constraint Rel ℕ => forbidTable p.2.rel)
        (encPair (encCSP encRel encNat) (encConstraint encRel encNat))
        (encList (encList encUnary)) :=
      ComputableInPolyTime.of_enc_eq
        (ht.comp (encConstraint_rel_polyTime
          (ComputableInPolyTime.snd (encCSP encRel encNat) (encConstraint encRel encNat))))
        fun _ => rfl
    refine ComputableInPolyTime.mapWithInput hft ?_
    let encP := encPair (encCSP encRel encNat) (encConstraint encRel encNat)
    let encQ := encPair encP (encList encUnary)
    have hscope : ComputableInPolyTime
        (fun q : (CSP Rel ℕ × Constraint Rel ℕ) × List ℕ => q.1.2.scope)
        encQ (encList encNat) :=
      encConstraint_scope_polyTime
        (ComputableInPolyTime.of_enc_eq
          ((ComputableInPolyTime.snd (encCSP encRel encNat) (encConstraint encRel encNat)).comp
            (ComputableInPolyTime.fst encP (encList encUnary)))
          fun _ => rfl)
    have hzip : ComputableInPolyTime
        (fun q : (CSP Rel ℕ × Constraint Rel ℕ) × List ℕ => q.1.2.scope.zip q.2)
        encQ (encList (encPair encNat encUnary)) :=
      ComputableInPolyTime.of_enc_eq
        ((ComputableInPolyTime.zip encNat encUnary).comp
          (hscope.prod (ComputableInPolyTime.snd encP (encList encUnary))))
        fun _ => rfl
    refine ComputableInPolyTime.mapWithInput hzip ?_
    let encR := encPair encQ (encPair encNat encUnary)
    have hdv : ComputableInPolyTime
        (fun r : ((CSP Rel ℕ × Constraint Rel ℕ) × List ℕ) × (ℕ × ℕ) => d * r.2.1) encR encNat :=
      ComputableInPolyTime.of_enc_eq
        (ComputableInPolyTime.binary_mul.comp
          ((ComputableInPolyTime.const d).prod
            ((ComputableInPolyTime.fst encNat encUnary).comp
              (ComputableInPolyTime.snd encQ (encPair encNat encUnary)))))
        fun _ => rfl
    have ha : ComputableInPolyTime
        (fun r : ((CSP Rel ℕ × Constraint Rel ℕ) × List ℕ) × (ℕ × ℕ) => r.2.2) encR encNat :=
      ComputableInPolyTime.of_enc_eq
        (ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.snd encNat encUnary).comp
            (ComputableInPolyTime.snd encQ (encPair encNat encUnary))))
        fun _ => rfl
    exact (ComputableInPolyTime.of_enc_eq
      (ComputableInPolyTime.binary_add.comp (hdv.prod ha)) fun _ => rfl).prod
      (ComputableInPolyTime.const false)
  exact ComputableInPolyTime.of_enc_eq
    ((ComputableInPolyTime.listAppend (encList (encPair encNat encBool))).comp
      (hpart1.prod hpart2))
    fun F => by
      simp only [oneHotCompile, Function.comp_apply]
      rfl

/-- Every fixed finite-domain constraint language has `UCSP arity sem ∈ US`. -/
theorem ucsp_mem_US {Rel D : Type} [Finite Rel] [Finite D] [Nonempty D]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List D → Bool) :
    UCSP arity sem ∈ US (encCSP encRel encNat) := by
  classical
  let _ : Fintype D := Fintype.ofFinite D
  let d : ℕ := Fintype.card D
  have hd : 0 < d := Fintype.card_pos
  let e : D ≃ Fin d := Fintype.equivFin D
  let forbidTable : Rel → List (List ℕ) := fun r =>
    ((Finset.univ : Finset (Fin (arity r) → Fin d)).toList.filter
      fun t => !sem r (List.ofFn fun i => e.symm (t i))).map fun t =>
        List.ofFn fun i => (t i).val
  let reduce : CSP Rel ℕ → CNF ℕ := fun F =>
    if F.validArity arity then oneHotCompile d forbidTable F else [[]]
  have hpoly : ComputableInPolyTime reduce (encCSP encRel encNat) encCNF :=
    (Cslib.Complexity.CSP.computableInPolyTime_validArity encRel arity).ite
      (computableInPolyTime_oneHotCompile encRel d forbidTable) (ComputableInPolyTime.const [[]])
  have hred : PolyTimeReducible (encCSP encRel encNat) encCNF (UCSP arity sem) USAT := by
    refine ⟨reduce, hpoly, fun F => ?_⟩
    dsimp only [reduce]
    by_cases hwf : F.WellFormed arity
    · have hvalid : F.validArity arity = true := (CSP.validArity_eq_true_iff arity F).mpr hwf
      simp only [hvalid, ↓reduceIte, mem_UCSP, hwf, true_and, mem_USAT]
      have hvars : ∀ w, w ∈ (oneHotCompile d forbidTable F).vars ↔
          ∃ v ∈ F.vars, ∃ a < d, w = d * v + a := by
        intro w
        simp only [oneHotCompile, CNF.vars, List.flatten_append, List.map_append, List.mem_append,
          List.mem_map, List.mem_flatten, List.mem_flatMap]
        constructor
        · rintro (⟨l, ⟨cl, ⟨v, hv, hcl⟩, hl⟩, rfl⟩ | ⟨l, ⟨cl, ⟨c, hc, t, ht, rfl⟩, hl⟩, rfl⟩)
          · simp only [oneHotVarClauses, List.mem_cons, List.mem_flatMap, List.mem_map,
              List.mem_filter, List.mem_range] at hcl
            rcases hcl with rfl | ⟨a, ha, b, ⟨hb, _⟩, rfl⟩
            · simp only [List.mem_map, List.mem_range] at hl
              obtain ⟨a, ha, rfl⟩ := hl
              exact ⟨v, hv, a, ha, rfl⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl
              · exact ⟨v, hv, a, ha, rfl⟩
              · exact ⟨v, hv, b, hb, rfl⟩
          · simp only [List.mem_map] at hl
            obtain ⟨⟨v, a⟩, hva, rfl⟩ := hl
            have hv : v ∈ F.vars := List.mem_flatMap.mpr ⟨c, hc, (List.of_mem_zip hva).1⟩
            have ha : a < d := by
              simp only [forbidTable, List.mem_map, List.mem_filter] at ht
              obtain ⟨tf, _, rfl⟩ := ht
              have hamem := (List.of_mem_zip hva).2
              simp only [List.mem_ofFn] at hamem
              obtain ⟨i, rfl⟩ := hamem
              exact (tf i).isLt
            exact ⟨v, hv, a, ha, rfl⟩
        · rintro ⟨v, hv, a, ha, rfl⟩
          left
          refine ⟨(d * v + a, true), ⟨(List.range d).map fun x => (d * v + x, true),
            ⟨v, hv, List.mem_cons_self⟩, List.mem_map.mpr ⟨a, List.mem_range.mpr ha, rfl⟩⟩, rfl⟩
      have heval_iff : ∀ σ : ℕ → Bool,
          (oneHotCompile d forbidTable F).eval σ = true ↔
          (∀ v ∈ F.vars, ∃! a : Fin d, σ (d * v + a.val) = true) ∧
          (∀ α : ℕ → D, (∀ v ∈ F.vars, σ (d * v + (e (α v)).val) = true) →
            F.eval sem α = true) := by
        intro σ
        rw [oneHotCompile, CNF.eval_append, Bool.and_eq_true]
        have h1 : CNF.eval σ (F.vars.flatMap (oneHotVarClauses d)) = true ↔
            ∀ v ∈ F.vars, ∃! a : Fin d, σ (d * v + a.val) = true := by
          simp only [CNF.eval, List.all_flatMap, List.all_eq_true]
          refine forall₂_congr fun v _ => ?_
          simpa only [CNF.eval, List.all_eq_true] using eval_oneHotVarClauses (d := d) v σ
        rw [h1]
        constructor
        · rintro ⟨hoh, hcons⟩
          refine ⟨hoh, fun α hα => ?_⟩
          rw [CSP.eval, List.all_eq_true]
          intro c hc
          by_contra hfalse
          have hsemf : sem c.rel (c.scope.map α) = false := Bool.eq_false_iff.mpr hfalse
          have hlen := hwf c hc
          let tf : Fin (arity c.rel) → Fin d := fun i => e (α (c.scope.getD i.val 0))
          have hofFn : (List.ofFn fun i : Fin (arity c.rel) => e.symm (tf i)) = c.scope.map α := by
            refine List.ext_getElem (by simp [hlen]) fun i hi hk => ?_
            have hlt : i < c.scope.length := by simpa using hk
            simp only [tf, List.getElem_ofFn, Equiv.symm_apply_apply, List.getElem_map]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
            rfl
          have hmem_ft :
              (List.ofFn fun i : Fin (arity c.rel) => (tf i).val) ∈ forbidTable c.rel := by
            simp only [forbidTable, List.mem_map, List.mem_filter, Finset.mem_toList,
              Finset.mem_univ, true_and, Bool.not_eq_true']
            exact ⟨tf, hofFn.symm ▸ hsemf, rfl⟩
          simp only [CNF.eval, List.all_eq_true, List.mem_flatMap, List.mem_map] at hcons
          have hcl := hcons _ ⟨c, hc, _, hmem_ft, rfl⟩
          simp only [Clause.eval, List.any_map, List.any_eq_true, Function.comp_apply,
            Literal.eval, beq_false, Bool.not_eq_true'] at hcl
          obtain ⟨⟨v, a⟩, hva, hfa⟩ := hcl
          rw [List.mem_iff_getElem] at hva
          obtain ⟨j, hj, hj_eq⟩ := hva
          rw [List.length_zip, List.length_ofFn, hlen, min_self] at hj
          rw [List.getElem_zip, List.getElem_ofFn] at hj_eq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hj_eq
          have hv : c.scope[j]'(by omega) ∈ F.vars :=
            List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem _⟩
          have hget : c.scope.getD j 0 = c.scope[j]'(by omega) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
            rfl
          dsimp only [tf] at hfa
          rw [hget] at hfa
          exact Bool.false_ne_true (hfa.symm.trans (hα _ hv))
        · rintro ⟨hoh, hsat⟩
          refine ⟨hoh, ?_⟩
          let α : ℕ → D := fun v =>
            if hv : v ∈ F.vars then e.symm (Classical.choose (hoh v hv)) else Classical.arbitrary D
          have hα : ∀ v ∈ F.vars, σ (d * v + (e (α v)).val) = true := fun v hv => by
            simp only [α, hv, ↓reduceDIte, Equiv.apply_symm_apply]
            exact (Classical.choose_spec (hoh v hv)).1
          have hF := hsat α hα
          simp only [CNF.eval, List.all_eq_true, List.mem_flatMap, List.mem_map,
            forall_exists_index, and_imp]
          rintro _ c hc t ht rfl
          simp only [forbidTable, List.mem_map, List.mem_filter, Finset.mem_toList,
            Finset.mem_univ, true_and, Bool.not_eq_true'] at ht
          obtain ⟨tf, htf, rfl⟩ := ht
          have hlen := hwf c hc
          have hceval : sem c.rel (c.scope.map α) = true := (List.all_eq_true.mp hF) c hc
          have hne : (List.ofFn fun i : Fin (arity c.rel) => e.symm (tf i)) ≠ c.scope.map α := by
            intro heq; rw [heq, hceval] at htf; exact Bool.false_ne_true htf.symm
          have hex : ∃ i : Fin (arity c.rel), tf i ≠ e (α (c.scope[i.val]'(by omega))) := by
            by_contra hall
            push Not at hall
            apply hne
            refine List.ext_getElem (by simp [hlen]) fun j hj hk => ?_
            simp only [List.getElem_ofFn, List.getElem_map]
            have h1 := hall ⟨j, by simpa using hj⟩
            simp only [h1, Equiv.symm_apply_apply]
          obtain ⟨i, hi⟩ := hex
          simp only [Clause.eval, List.any_map, List.any_eq_true, Function.comp_apply,
            Literal.eval, beq_false, Bool.not_eq_true']
          refine ⟨(c.scope[i.val]'(by omega), (tf i).val), ?_, ?_⟩
          · rw [List.mem_iff_getElem]
            refine ⟨i.val, by simp [hlen, i.isLt], by simp⟩
          · have hv : c.scope[i.val]'(by omega) ∈ F.vars :=
              List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem _⟩
            by_contra htrue
            have htrue' := Bool.eq_true_of_not_eq_false htrue
            have huniq := (hoh _ hv).unique htrue' (hα _ hv)
            exact hi huniq
      let encode : (ℕ → D) → (ℕ → Bool) := fun α w =>
        decide (w % d = (e (α (w / d))).val)
      have hencode_at : ∀ (α : ℕ → D) (v : ℕ) (a : Fin d),
          encode α (d * v + a.val) = true ↔ a = e (α v) := fun α v a => by
        simp only [encode, decide_eq_true_eq, Nat.mul_add_mod_self_left,
          Nat.mod_eq_of_lt a.isLt, Nat.mul_add_div hd, Nat.div_eq_of_lt a.isLt, Nat.add_zero]
        exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      constructor
      · rintro ⟨α, hα, hα_uniq⟩
        refine ⟨encode α, (heval_iff (encode α)).mpr ⟨fun v _ => ⟨e (α v),
          (hencode_at α v _).mpr rfl, fun a ha => (hencode_at α v a).mp ha⟩, fun β hβ => ?_⟩, ?_⟩
        · have hagree : ∀ v ∈ F.vars, β v = α v := fun v hv =>
            e.injective ((hencode_at α v (e (β v))).mp (hβ v hv))
          rwa [CSP.eval_congr hagree]
        · intro σ hσ w hw
          obtain ⟨hoh, hsat⟩ := (heval_iff σ).mp hσ
          let β : ℕ → D := fun v =>
            if hv : v ∈ F.vars then e.symm (Classical.choose (hoh v hv)) else α v
          have hβ : ∀ v ∈ F.vars, σ (d * v + (e (β v)).val) = true := fun v hv => by
            simp only [β, hv, ↓reduceDIte, Equiv.apply_symm_apply]
            exact (Classical.choose_spec (hoh v hv)).1
          have hβ_eq : ∀ v ∈ F.vars, β v = α v := hα_uniq β (hsat β hβ)
          obtain ⟨v, hv, a, ha, rfl⟩ := (hvars w).mp hw
          rw [Bool.eq_iff_iff, hencode_at α v ⟨a, ha⟩]
          constructor
          · intro htrue
            have h1 : (⟨a, ha⟩ : Fin d) = e (β v) :=
              (hoh v hv).unique (y₁ := ⟨a, ha⟩) htrue (hβ v hv)
            rw [hβ_eq v hv] at h1
            exact h1
          · intro heq
            have h1 : (⟨a, ha⟩ : Fin d) = e (β v) := heq.trans (congrArg e (hβ_eq v hv).symm)
            have hval : a = (e (β v)).val := congrArg Fin.val h1
            rw [hval]
            exact hβ v hv
      · rintro ⟨σ, hσ, hσ_uniq⟩
        obtain ⟨hoh, hsat⟩ := (heval_iff σ).mp hσ
        let α : ℕ → D := fun v =>
          if hv : v ∈ F.vars then e.symm (Classical.choose (hoh v hv)) else Classical.arbitrary D
        have hα : ∀ v ∈ F.vars, σ (d * v + (e (α v)).val) = true := fun v hv => by
          simp only [α, hv, ↓reduceDIte, Equiv.apply_symm_apply]
          exact (Classical.choose_spec (hoh v hv)).1
        refine ⟨α, hsat α hα, fun β hβ v hv => ?_⟩
        have hβ_eval : (oneHotCompile d forbidTable F).eval (encode β) = true :=
          (heval_iff (encode β)).mpr ⟨fun u _ => ⟨e (β u),
            (hencode_at β u _).mpr rfl, fun a ha => (hencode_at β u a).mp ha⟩, fun γ hγ => by
              have hagree : ∀ u ∈ F.vars, γ u = β u := fun u hu =>
                e.injective ((hencode_at β u (e (γ u))).mp (hγ u hu))
              rwa [CSP.eval_congr hagree]⟩
        have hmem_w : d * v + (e (β v)).val ∈ (oneHotCompile d forbidTable F).vars :=
          (hvars _).mpr ⟨v, hv, (e (β v)).val, (e (β v)).isLt, rfl⟩
        have hbit := hσ_uniq (encode β) hβ_eval _ hmem_w
        have htrue : σ (d * v + (e (β v)).val) = true :=
          hbit.symm.trans ((hencode_at β v (e (β v))).mpr rfl)
        exact e.injective ((hoh v hv).unique htrue (hα v hv))
    · have hinvalid : F.validArity arity = false := by
        cases h : F.validArity arity
        · rfl
        · exact absurd ((CSP.validArity_eq_true_iff arity F).mp h) hwf
      simp only [hinvalid, Bool.false_eq_true, ↓reduceIte, mem_UCSP, hwf, false_and, false_iff]
      rintro ⟨σ, hσ, _⟩
      simp [CNF.eval, Clause.eval] at hσ
  exact PolyTimeReducible.mem_US hred USAT_usComplete.1

/-- If a fixed finite-domain constraint language is preserved by a constant `d₀`, then
`UCSP arity sem ∈ coNP`. -/
theorem ucsp_mem_coNP_of_const {Rel D : Type} [Finite Rel] [Finite D]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    (d₀ : D)
    (hconst : ∀ r, sem r (List.replicate (arity r) d₀) = true) :
    UCSP arity sem ∈ coNP (encCSP encRel encNat) := by
  classical
  have : Nonempty D := ⟨d₀⟩
  let _ : Fintype D := Fintype.ofFinite D
  let d : ℕ := Fintype.card D
  have hd : 0 < d := Fintype.card_pos
  let e : D ≃ Fin d := Fintype.equivFin D
  let forbidTable : Rel → List (List ℕ) := fun r =>
    ((Finset.univ : Finset (Fin (arity r) → Fin d)).toList.filter
      fun t => !sem r (List.ofFn fun i => e.symm (t i))).map fun t =>
        List.ofFn fun i => (t i).val
  let a₀ : ℕ := (e d₀).val
  let reduce : CSP Rel ℕ → CNF ℕ := fun F =>
    if F.validArity arity then
      (F.vars.map fun v => (d * v + a₀, false)) :: oneHotCompile d forbidTable F
    else []
  have hvars : ComputableInPolyTime (fun F : CSP Rel ℕ => F.vars)
      (encCSP encRel encNat) (encList encNat) := by
    unfold CSP.vars
    exact ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.id'
      (encConstraint_scope_polyTime (ComputableInPolyTime.snd _ _))
  have hcl : ComputableInPolyTime (fun F : CSP Rel ℕ => F.vars.map fun v => (d * v + a₀, false))
      (encCSP encRel encNat) (encList (encPair encNat encBool)) := by
    refine ComputableInPolyTime.mapWithInput hvars ?_
    have hdv : ComputableInPolyTime (fun p : CSP Rel ℕ × ℕ => d * p.2)
        (encPair (encCSP encRel encNat) encNat) encNat :=
      ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const d).prod (by fun_prop))
    exact (ComputableInPolyTime.binary_add.comp (hdv.prod (ComputableInPolyTime.const a₀))).prod
      (ComputableInPolyTime.const false)
  have hpoly : ComputableInPolyTime reduce (encCSP encRel encNat) encCNF :=
    (Cslib.Complexity.CSP.computableInPolyTime_validArity encRel arity).ite
      ((ComputableInPolyTime.cons _).comp
        (hcl.prod (computableInPolyTime_oneHotCompile encRel d forbidTable)))
      (ComputableInPolyTime.const [])
  have hred : PolyTimeReducible (encCSP encRel encNat) encCNF (UCSP arity sem)ᶜ SAT := by
    refine ⟨reduce, hpoly, fun F => ?_⟩
    dsimp only [reduce]
    by_cases hwf : F.WellFormed arity
    · have hvalid : F.validArity arity = true := (CSP.validArity_eq_true_iff arity F).mpr hwf
      simp only [hvalid, ↓reduceIte, Set.mem_compl_iff, mem_UCSP, hwf, true_and, mem_SAT,
        CNF.Satisfiable, CNF.eval_cons, Bool.and_eq_true]
      have hconst_sat : F.eval sem (fun _ => d₀) = true := by
        rw [CSP.eval, List.all_eq_true]
        intro c hc
        simp only [Constraint.eval, List.map_const', hwf c hc]
        exact hconst c.rel
      have hnot_uniq : (¬ ∃ σ : ℕ → D, F.eval sem σ = true ∧
          ∀ τ : ℕ → D, F.eval sem τ = true → ∀ v ∈ F.vars, τ v = σ v) ↔
          ∃ τ : ℕ → D, F.eval sem τ = true ∧ ∃ v ∈ F.vars, τ v ≠ d₀ := by
        constructor
        · intro h
          by_contra hall
          push Not at hall
          exact h ⟨fun _ => d₀, hconst_sat, hall⟩
        · rintro ⟨τ, hτ, v, hv, hne⟩ ⟨σ, _, hσ_uniq⟩
          exact hne ((hσ_uniq τ hτ v hv).trans (hσ_uniq (fun _ => d₀) hconst_sat v hv).symm)
      rw [hnot_uniq]
      let encode : (ℕ → D) → (ℕ → Bool) := fun α w => decide (w % d = (e (α (w / d))).val)
      have hencode_at : ∀ (α : ℕ → D) (v : ℕ) (a : Fin d),
          encode α (d * v + a.val) = true ↔ a = e (α v) := fun α v a => by
        simp only [encode, decide_eq_true_eq, Nat.mul_add_mod_self_left,
          Nat.mod_eq_of_lt a.isLt, Nat.mul_add_div hd, Nat.div_eq_of_lt a.isLt, Nat.add_zero]
        exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      constructor
      · rintro ⟨τ, hτ, v₀, hv₀, hne⟩
        refine ⟨encode τ, ?_, ?_⟩
        · simp only [Clause.eval, List.any_map, List.any_eq_true, Function.comp_apply,
            Literal.eval, beq_false, Bool.not_eq_true']
          refine ⟨v₀, hv₀, Bool.eq_false_iff.mpr fun ht => hne ?_⟩
          exact e.injective ((hencode_at τ v₀ (e d₀)).mp ht).symm
        · rw [oneHotCompile, CNF.eval_append, Bool.and_eq_true]
          refine ⟨?_, ?_⟩
          · simp only [CNF.eval, List.all_flatMap, List.all_eq_true]
            intro v _
            have := (eval_oneHotVarClauses (d := d) v (encode τ)).mpr
              ⟨e (τ v), (hencode_at τ v _).mpr rfl, fun a ha => (hencode_at τ v a).mp ha⟩
            simpa only [CNF.eval, List.all_eq_true] using this
          · simp only [CNF.eval, List.all_eq_true, List.mem_flatMap, List.mem_map,
              forall_exists_index, and_imp]
            rintro _ c hc t ht rfl
            simp only [forbidTable, List.mem_map, List.mem_filter, Finset.mem_toList,
              Finset.mem_univ, true_and, Bool.not_eq_true'] at ht
            obtain ⟨tf, htf, rfl⟩ := ht
            have hlen := hwf c hc
            have hceval : sem c.rel (c.scope.map τ) = true := (List.all_eq_true.mp hτ) c hc
            have hne' : (List.ofFn fun i : Fin (arity c.rel) => e.symm (tf i)) ≠ c.scope.map τ := by
              intro heq; rw [heq, hceval] at htf; exact Bool.false_ne_true htf.symm
            have hex : ∃ i : Fin (arity c.rel), tf i ≠ e (τ (c.scope[i.val]'(by omega))) := by
              by_contra hall
              push Not at hall
              apply hne'
              refine List.ext_getElem (by simp [hlen]) fun j hj hk => ?_
              simp only [List.getElem_ofFn, List.getElem_map]
              have h1 := hall ⟨j, by simpa using hj⟩
              simp only [h1, Equiv.symm_apply_apply]
            obtain ⟨i, hi⟩ := hex
            simp only [Clause.eval, List.any_map, List.any_eq_true, Function.comp_apply,
              Literal.eval, beq_false, Bool.not_eq_true']
            refine ⟨(c.scope[i.val]'(by omega), (tf i).val),
              List.mem_iff_getElem.mpr ⟨i.val, by simp [hlen, i.isLt], by simp⟩,
              Bool.eq_false_iff.mpr fun ht => hi ((hencode_at τ _ _).mp ht)⟩
      · rintro ⟨σ, hnecl, hoh_all⟩
        rw [oneHotCompile, CNF.eval_append, Bool.and_eq_true] at hoh_all
        have hoh : ∀ v ∈ F.vars, ∃! a : Fin d, σ (d * v + a.val) = true := by
          simp only [CNF.eval, List.all_flatMap, List.all_eq_true] at hoh_all
          intro v hv
          exact (eval_oneHotVarClauses (d := d) v σ).mp (by
            simpa only [CNF.eval, List.all_eq_true] using hoh_all.1 v hv)
        let τ : ℕ → D := fun v =>
          if hv : v ∈ F.vars then e.symm (Classical.choose (hoh v hv)) else d₀
        have hτ : ∀ v ∈ F.vars, σ (d * v + (e (τ v)).val) = true := fun v hv => by
          simp only [τ, hv, ↓reduceDIte, Equiv.apply_symm_apply]
          exact (Classical.choose_spec (hoh v hv)).1
        refine ⟨τ, ?_, ?_⟩
        · rw [CSP.eval, List.all_eq_true]
          intro c hc
          by_contra hfalse
          have hsemf : sem c.rel (c.scope.map τ) = false := Bool.eq_false_iff.mpr hfalse
          have hlen := hwf c hc
          let tf : Fin (arity c.rel) → Fin d := fun i => e (τ (c.scope.getD i.val 0))
          have hofFn : (List.ofFn fun i : Fin (arity c.rel) => e.symm (tf i)) = c.scope.map τ := by
            refine List.ext_getElem (by simp [hlen]) fun i hi hk => ?_
            have hlt : i < c.scope.length := by simpa using hk
            simp only [tf, List.getElem_ofFn, Equiv.symm_apply_apply, List.getElem_map]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
            rfl
          have hmem_ft :
              (List.ofFn fun i : Fin (arity c.rel) => (tf i).val) ∈ forbidTable c.rel := by
            simp only [forbidTable, List.mem_map, List.mem_filter, Finset.mem_toList,
              Finset.mem_univ, true_and, Bool.not_eq_true']
            exact ⟨tf, hofFn.symm ▸ hsemf, rfl⟩
          have hcons := hoh_all.2
          simp only [CNF.eval, List.all_eq_true, List.mem_flatMap, List.mem_map] at hcons
          have hcl := hcons _ ⟨c, hc, _, hmem_ft, rfl⟩
          simp only [Clause.eval, List.any_map, List.any_eq_true, Function.comp_apply,
            Literal.eval, beq_false, Bool.not_eq_true'] at hcl
          obtain ⟨⟨v, a⟩, hva, hfa⟩ := hcl
          rw [List.mem_iff_getElem] at hva
          obtain ⟨j, hj, hj_eq⟩ := hva
          rw [List.length_zip, List.length_ofFn, hlen, min_self] at hj
          rw [List.getElem_zip, List.getElem_ofFn] at hj_eq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hj_eq
          have hv : c.scope[j]'(by omega) ∈ F.vars :=
            List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem _⟩
          have hget : c.scope.getD j 0 = c.scope[j]'(by omega) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
            rfl
          dsimp only [tf] at hfa
          rw [hget] at hfa
          exact Bool.false_ne_true (hfa.symm.trans (hτ _ hv))
        · simp only [Clause.eval, List.any_map, List.any_eq_true, Function.comp_apply,
            Literal.eval, beq_false, Bool.not_eq_true'] at hnecl
          obtain ⟨v, hv, hfv⟩ := hnecl
          refine ⟨v, hv, fun heq => ?_⟩
          have ht := hτ v hv
          rw [heq] at ht
          exact Bool.false_ne_true (hfv.symm.trans ht)
    · have hinvalid : F.validArity arity = false := by
        cases h : F.validArity arity
        · rfl
        · exact absurd ((CSP.validArity_eq_true_iff arity F).mp h) hwf
      simp only [hinvalid, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff, mem_UCSP, hwf,
        false_and, not_false_eq_true, true_iff, mem_SAT]
      exact ⟨fun _ => false, rfl⟩
  exact PolyTimeReducible.mem_NP hred SAT.mem_NP

end CslibFrontier.Computability.Complexity.Problems.CSP
