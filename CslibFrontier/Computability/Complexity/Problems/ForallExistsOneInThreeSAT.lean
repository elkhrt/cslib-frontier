module

public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.PH.Reduction
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Logics.Propositional.CNF.ExactOne

import CslibFrontier.Computability.Complexity.Classes.PH.Closure
import CslibFrontier.Computability.Complexity.Problems.QuantifiedSAT.Completeness
import CslibFrontier.Computability.Complexity.Problems.QuantifiedSAT.Membership
import CslibFrontier.Computability.Complexity.Problems.TQBF.QuantifierFree
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Logics.Propositional.CNF.ExactOne.FromSAT
import CslibFrontier.Logics.Propositional.CNF.ExactOne.PolyTime
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# `Π₂^p`-Completeness of `∀∃ 1-in-3-SAT`

Defines the quantified exact-one satisfiability language `ForallExistsOneInThreeSAT`
(`∀ u ∈ {0, 1}^k ∃ v ∈ {0, 1}^t : ψ(u, v)` evaluated in the 1-in-3 sense) and establishes
its `Π₂^p`-completeness via a polynomial-time Tseitin translation from `Π₂-SAT` followed by
exact-one clause compilation.
-/

public section

namespace CslibFrontier.Complexity

open Cslib.Complexity Cslib.Complexity.TQBF Cslib.Logic.PL Turing.MultiTapeTM
  ComputableInPolyTime
open scoped Matrix

/-- An instance of `∀∃ 1-in-3-SAT`: `numUniv` universally quantified variables,
`numExist` existentially quantified variables, and a 3-CNF formula `clauses` over
`< numUniv + numExist`. -/
@[ext]
structure ForallExistsOneInThreeSATInstance where
  numUniv : ℕ
  numExist : ℕ
  clauses : CNF ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of `ForallExistsOneInThreeSATInstance`. -/
enc_structure encForallExistsOneInThreeSATInstance : ForallExistsOneInThreeSATInstance where
  numUniv : encUnary,
  numExist : encUnary,
  clauses : encCNF

attribute [fun_prop] encForallExistsOneInThreeSATInstance_numUniv_polyTime
  encForallExistsOneInThreeSATInstance_numExist_polyTime
  encForallExistsOneInThreeSATInstance_clauses_polyTime
  encForallExistsOneInThreeSATInstance_mk_polyTime

/-- Combine universal assignment `u : Fin k → Bool` and existential `v : Fin t → Bool`. -/
@[expose] def combineAssign (k t : ℕ) (u : Fin k → Bool) (v : Fin t → Bool) (idx : ℕ) : Bool :=
  if h : idx < k then u ⟨idx, h⟩ else if h2 : idx - k < t then v ⟨idx - k, h2⟩ else false

/-- Well-formedness: every clause has length 3 and variable indices `< numUniv + numExist`. -/
@[expose] def ForallExistsOneInThreeSATInstance.WellFormed
    (inst : ForallExistsOneInThreeSATInstance) : Prop :=
  ∀ c ∈ inst.clauses, c.length = 3 ∧ ∀ l ∈ c, l.1 < inst.numUniv + inst.numExist

/-- The `Π₂^p`-complete decision problem `∀∃ 1-in-3-SAT`. -/
@[expose] def ForallExistsOneInThreeSAT : Set ForallExistsOneInThreeSATInstance :=
  { inst | inst.WellFormed ∧
    ∀ u : Fin inst.numUniv → Bool, ∃ v : Fin inst.numExist → Bool,
      inst.clauses.evalOne (combineAssign inst.numUniv inst.numExist u v) = true }

/-! ### Part 1: Membership in `Π₂^p` -/

/-- Decidable Boolean check for `ForallExistsOneInThreeSATInstance.WellFormed`. -/
@[expose] def satWellFormedBool (inst : ForallExistsOneInThreeSATInstance) : Bool :=
  inst.clauses.all fun c =>
    c.length == 3 && c.all fun l => decide (l.1 < inst.numUniv + inst.numExist)

theorem satWellFormedBool_eq_true_iff (inst : ForallExistsOneInThreeSATInstance) :
    satWellFormedBool inst = true ↔ inst.WellFormed := by
  simp [satWellFormedBool, ForallExistsOneInThreeSATInstance.WellFormed, List.all_eq_true]

theorem satWellFormedBool_polyTime :
    ComputableInPolyTime satWellFormedBool encForallExistsOneInThreeSATInstance encBool := by
  unfold satWellFormedBool
  have hbound : ComputableInPolyTime
      (fun inst : ForallExistsOneInThreeSATInstance => inst.numUniv + inst.numExist)
      encForallExistsOneInThreeSATInstance encNat :=
    unary_to_binary.comp (by fun_prop)
  fun_prop

/-- Evaluates a literal using packed universal bits `uBits` and existential bits `vBits`. -/
private def evalLit13 (inst : ForallExistsOneInThreeSATInstance) (uBits vBits : List Bool)
    (l : ℕ × Bool) : Bool :=
  let idx := l.1
  let val :=
    if decide (idx < inst.numUniv) then uBits.getD (min inst.numUniv idx) false
    else if decide (idx - inst.numUniv < inst.numExist) then
      vBits.getD (min inst.numExist (idx - inst.numUniv)) false
    else false
  val == l.2

private theorem evalLit13_eq (inst : ForallExistsOneInThreeSATInstance)
    (u : Fin inst.numUniv → Bool) (v : Fin inst.numExist → Bool)
    {uBits vBits : List Bool}
    (hu' : ∀ i : Fin inst.numUniv, uBits.getD i.val false = u i)
    (hv' : ∀ j : Fin inst.numExist, vBits.getD j.val false = v j)
    (l : Literal ℕ) :
    evalLit13 inst uBits vBits l =
      Literal.eval (combineAssign inst.numUniv inst.numExist u v) l := by
  unfold evalLit13 Literal.eval combineAssign
  by_cases h1 : l.1 < inst.numUniv
  · have hmin : min inst.numUniv l.1 = l.1 := Nat.min_eq_right h1.le
    simp only [h1, decide_true, ↓reduceIte, ↓reduceDIte, hmin, hu' ⟨l.1, h1⟩]
  · by_cases h2 : l.1 - inst.numUniv < inst.numExist
    · have hmin : min inst.numExist (l.1 - inst.numUniv) = l.1 - inst.numUniv :=
        Nat.min_eq_right h2.le
      simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, h2, decide_true,
        hmin, hv' ⟨l.1 - inst.numUniv, h2⟩]
    · simp [h1, h2]

private def checkOneInThree (p : (ForallExistsOneInThreeSATInstance × List Bool) × List Bool) :
    Bool :=
  p.1.1.clauses.all fun c => c.countP (evalLit13 p.1.1 p.1.2 p.2) == 1

private theorem evalLit13_polyTime :
    ComputableInPolyTime
      (fun q : ((ForallExistsOneInThreeSATInstance × List Bool) × List Bool) × Literal ℕ =>
        evalLit13 q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encForallExistsOneInThreeSATInstance encBits) encBits)
        (encPair encNat encBool)) encBool := by
  let dom := ((ForallExistsOneInThreeSATInstance × List Bool) × List Bool) × Literal ℕ
  let encP := encPair (encPair encForallExistsOneInThreeSATInstance encBits) encBits
  let encDom := encPair encP (encPair encNat encBool)
  have hfst : ComputableInPolyTime (fun q : dom => q.1) encDom encP := fst _ _
  have hp1 := (fst (encPair encForallExistsOneInThreeSATInstance encBits) encBits).comp hfst
  have hinst := (fst encForallExistsOneInThreeSATInstance encBits).comp hp1
  have huBits := (snd encForallExistsOneInThreeSATInstance encBits).comp hp1
  have hvBits := (snd (encPair encForallExistsOneInThreeSATInstance encBits) encBits).comp hfst
  have hsnd : ComputableInPolyTime (fun q : dom => q.2) encDom (encPair encNat encBool) :=
    snd _ _
  have hidx := (fst encNat encBool).comp hsnd
  have hpol := (snd encNat encBool).comp hsnd
  have hkUn := encForallExistsOneInThreeSATInstance_numUniv_polyTime hinst
  have htUn := encForallExistsOneInThreeSATInstance_numExist_polyTime hinst
  have hkBin := unary_to_binary.comp hkUn
  have htBin := unary_to_binary.comp htUn
  have hc1 := binary_lt' hidx hkBin
  have hsub := binary_sub' hidx hkBin
  have hc2 := binary_lt' hsub htBin
  have hmin1 := binary_min_unary' hkUn hidx
  have hmin2 := binary_min_unary' htUn hsub
  have hg1 := bitsGetDWithInput huBits hmin1 false
  have hg2 := bitsGetDWithInput hvBits hmin2 false
  have hval := hc1.ite_decide hg1 (hc2.ite_decide hg2 (const false))
  have hbeq : ComputableInPolyTime (fun p : Bool × Bool => p.1 == p.2)
      (encPair encBool encBool) encBool := of_finite _
  exact (hbeq.comp (hval.prod hpol)).of_enc_eq fun q => by
    simp [evalLit13]

private theorem checkOneInThree_polyTime :
    ComputableInPolyTime checkOneInThree
      (encPair (encPair encForallExistsOneInThreeSATInstance encBits) encBits) encBool := by
  let encInput := encPair (encPair encForallExistsOneInThreeSATInstance encBits) encBits
  have hcount : ComputableInPolyTime
      (fun p : ((ForallExistsOneInThreeSATInstance × List Bool) × List Bool) × Clause ℕ =>
        decide (p.2.countP (evalLit13 p.1.1.1 p.1.1.2 p.1.2) = 1))
      (encPair encInput (encList (encPair encNat encBool))) encBool := by
    have hc : ComputableInPolyTime
        (fun p : ((ForallExistsOneInThreeSATInstance × List Bool) × List Bool) × Clause ℕ =>
          p.2.countP (evalLit13 p.1.1.1 p.1.1.2 p.1.2))
        (encPair encInput (encList (encPair encNat encBool))) encUnary :=
      countPWith evalLit13_polyTime (fst _ _) (snd _ _)
    exact decide_eq' hc (const 1)
  have hcount' : ComputableInPolyTime
      (fun p : ((ForallExistsOneInThreeSATInstance × List Bool) × List Bool) × Clause ℕ =>
        p.2.countP (evalLit13 p.1.1.1 p.1.1.2 p.1.2) == 1)
      (encPair encInput (encList (encPair encNat encBool))) encBool := by
    simpa only [Bool.beq_eq_decide_eq] using hcount
  have hclauses : ComputableInPolyTime
      (fun p : (ForallExistsOneInThreeSATInstance × List Bool) × List Bool => p.1.1.clauses)
      encInput (encList (encList (encPair encNat encBool))) :=
    encForallExistsOneInThreeSATInstance_clauses_polyTime ((fst _ _).comp (fst _ _))
  exact allWith hcount' id' hclauses

theorem mem_piP_two :
    ForallExistsOneInThreeSAT ∈ PiP 2 encForallExistsOneInThreeSATInstance := by
  have hwfMem : { inst : ForallExistsOneInThreeSATInstance | inst.WellFormed } ∈
      PiP 2 encForallExistsOneInThreeSATInstance := by
    refine PiP_mono (Nat.zero_le 2) ?_
    change { inst : ForallExistsOneInThreeSATInstance | inst.WellFormed } ∈
      PiP 0 encForallExistsOneInThreeSATInstance
    rw [PiP_zero]
    exact ⟨satWellFormedBool, satWellFormedBool_polyTime, fun inst =>
      (satWellFormedBool_eq_true_iff inst).symm⟩
  let baseSet : Set ((ForallExistsOneInThreeSATInstance × List Bool) × List Bool) :=
    { p | checkOneInThree p = true }
  have hbase_mem : baseSet ∈
      SigmaP 1 (encPair (encPair encForallExistsOneInThreeSATInstance encBits) encBits) := by
    refine SigmaP_mono (Nat.zero_le 1) (P_subset_SigmaP_zero ?_)
    exact ⟨checkOneInThree, checkOneInThree_polyTime, fun _ => Iff.rfl⟩
  have hex_mem : { p : ForallExistsOneInThreeSATInstance × List Bool |
      ∃ w₂ : List Bool, w₂.length = p.1.numExist ∧ (p, w₂) ∈ baseSet } ∈
      SigmaP 1 (encPair encForallExistsOneInThreeSATInstance encBits) :=
    mem_SigmaP_of_exists_length (by decide : 1 ≤ 1)
      (N := fun p : ForallExistsOneInThreeSATInstance × List Bool => p.1.numExist)
      (by fun_prop) hbase_mem
  have hpi_mem : { inst : ForallExistsOneInThreeSATInstance |
      ∀ w₁ : List Bool, w₁.length = inst.numUniv →
        ∃ w₂ : List Bool, w₂.length = inst.numExist ∧ checkOneInThree ((inst, w₁), w₂) = true } ∈
      PiP 2 encForallExistsOneInThreeSATInstance :=
    mem_PiP_of_forall_length (by decide : 1 ≤ 2)
      (N := fun inst : ForallExistsOneInThreeSATInstance => inst.numUniv)
      (by fun_prop) (SigmaP_subset_PiP_succ 1 hex_mem)
  have hsat_mem := inter_mem_PiP hwfMem hpi_mem
  refine Eq.mp (congrArg (· ∈ PiP 2 encForallExistsOneInThreeSATInstance) ?_) hsat_mem
  ext inst
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, ForallExistsOneInThreeSAT]
  have hgetD : ∀ {m : ℕ} (f : Fin m → Bool) (i : Fin m), (List.ofFn f).getD i.val false = f i := by
    intro m f i
    simp [List.getD_eq_getElem?_getD]
  refine and_congr Iff.rfl ⟨fun h u => ?_, fun h w₁ hw₁ => ?_⟩
  · obtain ⟨w₂, _, hchk⟩ := h (List.ofFn u) (by simp)
    refine ⟨fun j => w₂.getD j.val false, ?_⟩
    rw [CNF.evalOne_eq_true_iff]
    intro c hc
    have hc' := (List.all_eq_true.mp hchk) c hc
    have hcnt : c.countP (Literal.eval (combineAssign inst.numUniv inst.numExist u
        (fun j => w₂.getD j.val false))) = c.countP (evalLit13 inst (List.ofFn u) w₂) := by
      refine List.countP_congr fun l _ => ?_
      rw [evalLit13_eq inst u (fun j => w₂.getD j.val false) (hgetD u) (fun _ => rfl) l]
    rw [Clause.evalOne_eq_true_iff, hcnt]
    exact beq_iff_eq.mp hc'
  · let u : Fin inst.numUniv → Bool := fun i => w₁.getD i.val false
    obtain ⟨v, hv⟩ := h u
    refine ⟨List.ofFn v, by simp, ?_⟩
    rw [checkOneInThree, List.all_eq_true]
    intro c hc
    have hc' := (CNF.evalOne_eq_true_iff _ _).mp hv c hc
    have hcnt : c.countP (evalLit13 inst w₁ (List.ofFn v)) =
        c.countP (Literal.eval (combineAssign inst.numUniv inst.numExist u v)) := by
      refine List.countP_congr fun l _ => ?_
      rw [evalLit13_eq inst u v (fun _ => rfl) (hgetD v) l]
    rw [beq_iff_eq, hcnt]
    exact (Clause.evalOne_eq_true_iff _ c).mp hc'

/-! ### Part 2: `Π₂^p`-Hardness via `PiSAT 2` and `FromSAT` -/

/-- Last index of `x` in `uv`, or `none` if absent. -/
private def findLastIdx? (uv : List ℕ) (x : ℕ) : Option ℕ :=
  (uv.zipIdx.reverse.find? fun p => p.1 == x).map Prod.snd

private theorem findLastIdx?_lt {uv : List ℕ} {x idx : ℕ} (h : findLastIdx? uv x = some idx) :
    idx < uv.length := by
  simp only [findLastIdx?, Option.map_eq_some_iff] at h
  rcases h with ⟨⟨y, i⟩, hfind, hidx⟩
  have hmem : (y, i) ∈ uv.zipIdx := List.mem_reverse.mp (List.mem_of_find?_eq_some hfind)
  have hlen : i < uv.length := by
    have hz := List.mem_zipIdx hmem
    omega
  cases hidx
  exact hlen

private def qbfValOfVec (uv : List ℕ) (σ : ℕ → Bool) (x : ℕ) : Bool :=
  match findLastIdx? uv x with
  | some idx => σ idx
  | none => false

private theorem findLastIdx?_none_of_notMem {uv : List ℕ} {x : ℕ} (hx : x ∉ uv) :
    findLastIdx? uv x = none := by
  unfold findLastIdx?
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro ⟨y, i⟩ hmem
  have hxy : y ∈ uv := List.fst_mem_of_mem_zipIdx (List.mem_reverse.mp hmem)
  intro hbeq
  rw [beq_iff_eq] at hbeq
  subst hbeq
  exact hx hxy

private theorem qbfValOfVec_eq_updates_aux :
    ∀ {uv : List ℕ} {w : List Bool} {σ σ₀ : ℕ → Bool},
      w.length = uv.length →
      (∀ i < uv.length, σ i = w.getD i false) →
      ∀ x, (match findLastIdx? uv x with
        | some idx => σ idx
        | none => σ₀ x) = QBF.updates σ₀ uv w x
  | [], w, σ, σ₀, hw, _, x => by
    have : w = [] := List.length_eq_zero_iff.mp hw
    subst this
    simp [findLastIdx?, QBF.updates]
  | a :: uv, w, σ, σ₀, hw, hσ, x => by
    rcases w with _ | ⟨b, w⟩
    · simp at hw
    · simp only [List.length_cons, Nat.succ.injEq] at hw
      have ih := qbfValOfVec_eq_updates_aux (uv := uv) (w := w) (σ := fun i => σ (i + 1))
        (σ₀ := Function.update σ₀ a b) hw (fun i hi => hσ (i + 1) (Nat.succ_lt_succ hi)) x
      unfold findLastIdx? at ih ⊢
      rw [List.zipIdx_cons', List.reverse_cons, List.find?_append, Option.map_or]
      have hmap : ((uv.zipIdx.map (Prod.map id (· + 1))).reverse.find? fun p =>
          p.1 == x).map Prod.snd =
          ((uv.zipIdx.reverse.find? fun p => p.1 == x).map Prod.snd).map (· + 1) := by
        rw [← List.map_reverse, List.find?_map]
        have hcomp : ((fun p : ℕ × ℕ => p.1 == x) ∘ Prod.map id (· + 1)) =
            (fun p : ℕ × ℕ => p.1 == x) := rfl
        rw [hcomp]
        cases uv.zipIdx.reverse.find? fun p => p.1 == x <;> rfl
      rw [hmap]
      cases hfl : (uv.zipIdx.reverse.find? fun p => p.1 == x).map Prod.snd with
      | some idx =>
        simp only [hfl] at ih
        simpa [Option.or, QBF.updates] using ih
      | none =>
        simp only [hfl] at ih
        rw [QBF.updates, ← ih]
        by_cases hax : a = x
        · subst hax
          simp [hσ 0 (Nat.zero_lt_succ _)]
        · have hne : (a == x) = false := beq_false_of_ne hax
          simp [hne, Function.update_of_ne (Ne.symm hax)]

private theorem qbfValOfVec_eq_updates {uv : List ℕ} {w : List Bool} {σ : ℕ → Bool}
    (hw : w.length = uv.length) (hσ : ∀ i < uv.length, σ i = w.getD i false) (x : ℕ) :
    qbfValOfVec uv σ x = QBF.updates (fun _ => false) uv w x := by
  unfold qbfValOfVec
  exact qbfValOfVec_eq_updates_aux (σ₀ := fun _ => false) hw hσ x

/-- Compiler state: `(nextGateVar, literalStack, clauses)`. -/
private abbrev TseitinState := ℕ × List (Literal ℕ) × CNF ℕ

private def encTseitinState : TseitinState ↪ List Bool :=
  encPair encUnary
    (encPair (encList (encPair encUnary encBool)) (encList (encList (encPair encUnary encBool))))

private def tseitinStepAt (uv : List ℕ) (k : QBF.Kind) (v : ℕ) (st : TseitinState) :
    TseitinState :=
  let base := uv.length
  let nv := st.1
  let stk := st.2.1
  let cls := st.2.2
  match k with
  | .var =>
    match findLastIdx? uv v with
    | some idx => (nv, (idx, true) :: stk, cls)
    | none => let w := base + nv; (nv + 1, (w, true) :: stk, [(w, false)] :: cls)
  | .top =>
    let w := base + nv; (nv + 1, (w, true) :: stk, [(w, true)] :: cls)
  | .bot =>
    let w := base + nv; (nv + 1, (w, true) :: stk, [(w, false)] :: cls)
  | .not =>
    let a := stk.headD (0, true)
    (nv, (a.1, !a.2) :: stk.tail, cls)
  | .and =>
    let a := stk.headD (0, true)
    let b := stk.tail.headD (0, true)
    let w := base + nv
    (nv + 1, (w, true) :: stk.tail.tail,
      [(w, false), a] :: [(w, false), b] :: [(w, true), (a.1, !a.2), (b.1, !b.2)] :: cls)
  | .or =>
    let a := stk.headD (0, true)
    let b := stk.tail.headD (0, true)
    let w := base + nv
    (nv + 1, (w, true) :: stk.tail.tail,
      [(w, true), (a.1, !a.2)] :: [(w, true), (b.1, !b.2)] :: [(w, false), a, b] :: cls)
  | .ex | .all => st

private def tseitinStep (uv : List ℕ) (st : TseitinState) (t : QBF.Kind × ℕ) : TseitinState :=
  tseitinStepAt uv t.1 t.2 st

private theorem findLastIdx?_polyTime :
    ComputableInPolyTime (fun p : List ℕ × ℕ => findLastIdx? p.1 p.2)
      (encPair (encList encNat) encNat) (encOption encUnary) := by
  have hzip : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.zipIdx)
      (encPair (encList encNat) encNat) (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp (fst _ _)
  have hrev := listReverseWithInput hzip
  have htest : ComputableInPolyTime
      (fun q : (List ℕ × ℕ) × (ℕ × ℕ) => decide (q.2.1 = q.1.2))
      (encPair (encPair (encList encNat) encNat) (encPair encNat encUnary)) encBool :=
    decide_eq' ((fst _ _).comp (snd _ _)) ((snd _ _).comp (fst _ _))
  have htest' : ComputableInPolyTime
      (fun q : (List ℕ × ℕ) × (ℕ × ℕ) => q.2.1 == q.1.2)
      (encPair (encPair (encList encNat) encNat) (encPair encNat encUnary)) encBool := by
    simpa only [Bool.beq_eq_decide_eq] using htest
  have hfind := findWithInput (test := fun (p : List ℕ × ℕ) (q : ℕ × ℕ) => q.1 == p.2) hrev htest'
  exact hfind.optionMapWithInput ((snd encNat encUnary).comp (snd _ _))

private theorem tseitinStepAt_pt (k : QBF.Kind) :
    ComputableInPolyTime (fun p : (List ℕ × TseitinState) × (QBF.Kind × ℕ) =>
      tseitinStepAt p.1.1 k p.2.2 p.1.2)
      (encPair (encPair (encList encNat) encTseitinState) encToken) encTseitinState := by
  let encLit := encPair encUnary encBool
  let encDom := encPair (encPair (encList encNat) encTseitinState) encToken
  have huv : ComputableInPolyTime (fun p : (List ℕ × TseitinState) × (QBF.Kind × ℕ) => p.1.1)
      encDom (encList encNat) := (fst _ _).comp (fst _ _)
  have hst : ComputableInPolyTime (fun p : (List ℕ × TseitinState) × (QBF.Kind × ℕ) => p.1.2)
      encDom encTseitinState := (snd _ _).comp (fst _ _)
  have hnv : ComputableInPolyTime (fun p : (List ℕ × TseitinState) × (QBF.Kind × ℕ) => p.1.2.1)
      encDom encUnary := (fst _ _).comp hst
  have hstk : ComputableInPolyTime
      (fun p : (List ℕ × TseitinState) × (QBF.Kind × ℕ) => p.1.2.2.1)
      encDom (encList encLit) := (fst _ _).comp ((snd _ _).comp hst)
  have hcls : ComputableInPolyTime
      (fun p : (List ℕ × TseitinState) × (QBF.Kind × ℕ) => p.1.2.2.2)
      encDom (encList (encList encLit)) := (snd _ _).comp ((snd _ _).comp hst)
  have hv : ComputableInPolyTime (fun p : (List ℕ × TseitinState) × (QBF.Kind × ℕ) => p.2.2)
      encDom encNat := (snd _ _).comp (snd _ _)
  have hfind : ComputableInPolyTime
      (fun p : (List ℕ × TseitinState) × (QBF.Kind × ℕ) => findLastIdx? p.1.1 p.2.2)
      encDom (encOption encUnary) := findLastIdx?_polyTime.comp (huv.prod hv)
  have hbase : ComputableInPolyTime
      (fun p : (List ℕ × TseitinState) × (QBF.Kind × ℕ) => p.1.1.length) encDom encUnary :=
    (length_list encNat).comp huv
  have hw : ComputableInPolyTime
      (fun p : (List ℕ × TseitinState) × (QBF.Kind × ℕ) => p.1.1.length + p.1.2.1)
      encDom encUnary := unary_add.comp (hbase.prod hnv)
  have hnv1 : ComputableInPolyTime
      (fun p : (List ℕ × TseitinState) × (QBF.Kind × ℕ) => p.1.2.1 + 1)
      encDom encUnary := unary_add.comp (hnv.prod (const 1))
  have hhead : ComputableInPolyTime
      (fun p : (List ℕ × TseitinState) × (QBF.Kind × ℕ) => p.1.2.2.1.headD (0, true))
      encDom encLit := (ComputableInPolyTime.headD (0, true)).comp hstk
  have htail1 : ComputableInPolyTime
      (fun p : (List ℕ × TseitinState) × (QBF.Kind × ℕ) => p.1.2.2.1.tail)
      encDom (encList encLit) :=
    (listDropWithInput hstk (const 1)).of_enc_eq fun p => congrArg _ (by cases p.1.2.2.1 <;> rfl)
  have hhead2 : ComputableInPolyTime
      (fun p : (List ℕ × TseitinState) × (QBF.Kind × ℕ) => p.1.2.2.1.tail.headD (0, true))
      encDom encLit := (ComputableInPolyTime.headD (0, true)).comp htail1
  have htail2 : ComputableInPolyTime
      (fun p : (List ℕ × TseitinState) × (QBF.Kind × ℕ) => p.1.2.2.1.tail.tail)
      encDom (encList encLit) :=
    (listDropWithInput htail1 (const 1)).of_enc_eq fun p =>
      congrArg _ (by cases p.1.2.2.1.tail <;> rfl)
  have haNeg : ComputableInPolyTime
      (fun p : (List ℕ × TseitinState) × (QBF.Kind × ℕ) =>
        ((p.1.2.2.1.headD (0, true)).1, !(p.1.2.2.1.headD (0, true)).2))
      encDom encLit :=
    ((fst _ _).comp hhead).prod (bool_not.comp ((snd _ _).comp hhead))
  have hbNeg : ComputableInPolyTime
      (fun p : (List ℕ × TseitinState) × (QBF.Kind × ℕ) =>
        ((p.1.2.2.1.tail.headD (0, true)).1, !(p.1.2.2.1.tail.headD (0, true)).2))
      encDom encLit :=
    ((fst _ _).comp hhead2).prod (bool_not.comp ((snd _ _).comp hhead2))
  have hmk : ∀ {fnv : (List ℕ × TseitinState) × (QBF.Kind × ℕ) → ℕ}
      {fstk : (List ℕ × TseitinState) × (QBF.Kind × ℕ) → List (ℕ × Bool)}
      {fcls : (List ℕ × TseitinState) × (QBF.Kind × ℕ) → List (List (ℕ × Bool))},
      ComputableInPolyTime fnv encDom encUnary →
      ComputableInPolyTime fstk encDom (encList encLit) →
      ComputableInPolyTime fcls encDom (encList (encList encLit)) →
      ComputableInPolyTime (fun p => ((fnv p, fstk p, fcls p) : TseitinState))
        encDom encTseitinState := fun h1 h2 h3 => h1.prod (h2.prod h3)
  let cT : ComputableInPolyTime (fun _ : (List ℕ × TseitinState) × (QBF.Kind × ℕ) => true)
      encDom encBool := const true
  let cF : ComputableInPolyTime (fun _ : (List ℕ × TseitinState) × (QBF.Kind × ℕ) => false)
      encDom encBool := const false
  let hwT := hw.prod cT
  let hwF := hw.prod cF
  let nilL : ComputableInPolyTime (fun _ : (List ℕ × TseitinState) × (QBF.Kind × ℕ) =>
      ([] : List (ℕ × Bool))) encDom (encList encLit) := const []
  cases k with
  | var =>
    have hnone := hmk hnv1 (cons' hwT hstk) (cons' (cons' hwF nilL) hcls)
    have hsome : ComputableInPolyTime
        (fun q : ((List ℕ × TseitinState) × (QBF.Kind × ℕ)) × ℕ =>
          (q.1.1.2.1, (q.2, true) :: q.1.1.2.2.1, q.1.1.2.2.2))
        (encPair encDom encUnary) encTseitinState :=
      (hnv.comp (fst _ _)).prod
        ((cons' ((snd _ _).prod (cT.comp (fst _ _))) (hstk.comp (fst _ _))).prod
          (hcls.comp (fst _ _)))
    exact (hfind.optionElimWithInput hnone hsome).of_enc_eq fun q => by
      simp only [tseitinStepAt]
      cases findLastIdx? q.1.1 q.2.2 <;> rfl
  | top =>
    simp only [tseitinStepAt]
    exact hmk hnv1 (cons' hwT hstk) (cons' (cons' hwT nilL) hcls)
  | bot =>
    simp only [tseitinStepAt]
    exact hmk hnv1 (cons' hwT hstk) (cons' (cons' hwF nilL) hcls)
  | not =>
    simp only [tseitinStepAt]
    exact hmk hnv (cons' haNeg htail1) hcls
  | and =>
    simp only [tseitinStepAt]
    let c1 := cons' hwF (cons' hhead nilL)
    let c2 := cons' hwF (cons' hhead2 nilL)
    let c3 := cons' hwT (cons' haNeg (cons' hbNeg nilL))
    exact hmk hnv1 (cons' hwT htail2) (cons' c1 (cons' c2 (cons' c3 hcls)))
  | or =>
    simp only [tseitinStepAt]
    let c1 := cons' hwT (cons' haNeg nilL)
    let c2 := cons' hwT (cons' hbNeg nilL)
    let c3 := cons' hwF (cons' hhead (cons' hhead2 nilL))
    exact hmk hnv1 (cons' hwT htail2) (cons' c1 (cons' c2 (cons' c3 hcls)))
  | ex => exact hst
  | all => exact hst

private theorem tseitinStep_pt :
    ComputableInPolyTime (fun p : (List ℕ × TseitinState) × (QBF.Kind × ℕ) =>
      tseitinStep p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) encTseitinState) encToken) encTseitinState :=
  finite_cases (tagEncoding := encKind)
    (tag := fun p : (List ℕ × TseitinState) × (QBF.Kind × ℕ) => p.2.1)
    (branch := fun k p => tseitinStepAt p.1.1 k p.2.2 p.1.2)
    (by fun_prop) tseitinStepAt_pt

private def tseitinRun (uv : List ℕ) (M : QBF ℕ) : TseitinState :=
  M.tokens.reverse.foldl (tseitinStep uv) (0, [], [])

private theorem tseitinStep_preserves_bound (uv : List ℕ) (st : TseitinState)
    (t : QBF.Kind × ℕ)
    (hstk : ∀ l ∈ st.2.1, l.1 < uv.length + st.1 + 1)
    (hcls : ∀ c ∈ st.2.2, c.length ≤ 3 ∧ ∀ l ∈ c, l.1 < uv.length + st.1 + 1) :
    st.1 ≤ (tseitinStep uv st t).1 ∧
    (tseitinStep uv st t).1 ≤ st.1 + 1 ∧
    (tseitinStep uv st t).2.1.length ≤ st.2.1.length + 1 ∧
    (tseitinStep uv st t).2.2.length ≤ st.2.2.length + 3 ∧
    (∀ l ∈ (tseitinStep uv st t).2.1,
      l.1 < uv.length + (tseitinStep uv st t).1 + 1) ∧
    (∀ c ∈ (tseitinStep uv st t).2.2,
      c.length ≤ 3 ∧ ∀ l ∈ c, l.1 < uv.length + (tseitinStep uv st t).1 + 1) := by
  have ha : (st.2.1.headD (0, true)).1 < uv.length + st.1 + 1 := by
    cases h : st.2.1 with
    | nil => simp
    | cons a _ => exact hstk a (h ▸ List.mem_cons_self)
  have hb : (st.2.1.tail.headD (0, true)).1 < uv.length + st.1 + 1 := by
    cases h : st.2.1 with
    | nil => simp
    | cons _ t =>
      cases ht : t with
      | nil => simp
      | cons b _ => exact hstk b (h ▸ List.mem_cons_of_mem _ (ht ▸ List.mem_cons_self))
  have htail1 : ∀ l ∈ st.2.1.tail, l.1 < uv.length + st.1 + 1 := fun l hl =>
    hstk l (List.mem_of_mem_tail hl)
  have htail2 : ∀ l ∈ st.2.1.tail.tail, l.1 < uv.length + st.1 + 1 := fun l hl =>
    htail1 l (List.mem_of_mem_tail hl)
  rcases t with ⟨k, v⟩
  cases k with
  | var =>
    simp only [tseitinStep, tseitinStepAt]
    cases hfl : findLastIdx? uv v with
    | some idx =>
      have hidx := findLastIdx?_lt hfl
      simp only
      refine ⟨le_rfl, Nat.le_succ _, by simp, by omega, ?_, hcls⟩
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · omega
      · exact hstk l hl
    | none =>
      simp only
      refine ⟨Nat.le_succ _, le_rfl, by simp, by simp only [List.length_cons]; omega, ?_, ?_⟩
      · intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · omega
        · exact Nat.lt_trans (hstk l hl) (by omega)
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · refine ⟨by simp, fun l hl => ?_⟩
          simp only [List.mem_singleton] at hl; subst hl; simp
        · exact ⟨(hcls c hc).1, fun l hl => Nat.lt_trans ((hcls c hc).2 l hl) (by omega)⟩
  | top | bot =>
    simp only [tseitinStep, tseitinStepAt]
    refine ⟨Nat.le_succ _, le_rfl, by simp, by simp only [List.length_cons]; omega, ?_, ?_⟩
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · omega
      · exact Nat.lt_trans (hstk l hl) (by omega)
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · refine ⟨by simp, fun l hl => ?_⟩
        simp only [List.mem_singleton] at hl; subst hl; simp
      · exact ⟨(hcls c hc).1, fun l hl => Nat.lt_trans ((hcls c hc).2 l hl) (by omega)⟩
  | not =>
    simp only [tseitinStep, tseitinStepAt]
    refine ⟨le_rfl, Nat.le_succ _, ?_, by omega, ?_, hcls⟩
    · cases st.2.1 <;> simp
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact ha
      · exact htail1 l hl
  | and | or =>
    simp only [tseitinStep, tseitinStepAt]
    refine ⟨Nat.le_succ _, le_rfl, ?_, by simp only [List.length_cons]; omega, ?_, ?_⟩
    · rcases st.2.1 with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · omega
      · exact Nat.lt_trans (htail2 l hl) (by omega)
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · refine ⟨by simp, fun l hl => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> [simp; exact Nat.lt_trans ha (by omega)]
      · rcases List.mem_cons.mp hc with rfl | hc
        · refine ⟨by simp, fun l hl => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> [simp; exact Nat.lt_trans hb (by omega)]
        · rcases List.mem_cons.mp hc with rfl | hc
          · refine ⟨by simp, fun l hl => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl <;>
              [simp; exact Nat.lt_trans ha (by omega); exact Nat.lt_trans hb (by omega)]
          · exact ⟨(hcls c hc).1, fun l hl => Nat.lt_trans ((hcls c hc).2 l hl) (by omega)⟩
  | ex | all =>
    simp only [tseitinStep, tseitinStepAt]
    exact ⟨le_rfl, Nat.le_succ _, Nat.le_succ _, by omega, hstk, hcls⟩

private theorem tseitinState_enc_length_le {n m : ℕ} {st : TseitinState}
    (h1 : st.1 ≤ m) (h2 : st.2.1.length ≤ m) (h3 : st.2.2.length ≤ 3 * m)
    (hstk : ∀ l ∈ st.2.1, l.1 < n + st.1 + 1)
    (hcls : ∀ c ∈ st.2.2, c.length ≤ 3 ∧ ∀ l ∈ c, l.1 < n + st.1 + 1) :
    (encTseitinState st).length ≤ (n + m + 10) * (n + m + 10) * 100 := by
  let M := n + m + 1
  have hvar_lt : ∀ v < n + st.1 + 1, (encUnary v).length ≤ M := fun v hv => by
    simp only [encUnary_apply, List.length_replicate, M]; omega
  have hlit_le : ∀ l : ℕ × Bool,
      l.1 < n + st.1 + 1 → (encPair encUnary encBool l).length ≤ 2 * M + 4 := fun l hl => by
    have hv := hvar_lt l.1 hl
    have hb : (encBool l.2).length = 1 := by simp [encBool_apply]
    simp only [length_encPair, hb]; omega
  have hstk_len : (encList (encPair encUnary encBool) st.2.1).length ≤ M * (4 * M + 9) := by
    have h0 := length_encList_le _ _ fun l hl => hlit_le l (hstk l hl)
    have hle : st.2.1.length * (2 * (2 * M + 4) + 1) ≤ M * (2 * (2 * M + 4) + 1) :=
      Nat.mul_le_mul_right _ (by dsimp only [M]; omega)
    calc _ ≤ st.2.1.length * (2 * (2 * M + 4) + 1) := h0
      _ ≤ M * (2 * (2 * M + 4) + 1) := hle
      _ = M * (4 * M + 9) := by ring
  have hcls_len : (encList (encList (encPair encUnary encBool)) st.2.2).length ≤
      3 * M * (24 * M + 55) := by
    have hclause_len : ∀ c ∈ st.2.2,
        (encList (encPair encUnary encBool) c).length ≤ 3 * (2 * (2 * M + 4) + 1) := fun c hc =>
      (length_encList_le (encPair encUnary encBool) c fun l hl =>
        hlit_le l ((hcls c hc).2 l hl)).trans (Nat.mul_le_mul_right _ (hcls c hc).1)
    have h0 := length_encList_le _ _ hclause_len
    have hle : st.2.2.length * (2 * (3 * (2 * (2 * M + 4) + 1)) + 1) ≤
        (3 * M) * (2 * (3 * (2 * (2 * M + 4) + 1)) + 1) :=
      Nat.mul_le_mul_right _ (by dsimp only [M]; omega)
    calc _ ≤ st.2.2.length * (2 * (3 * (2 * (2 * M + 4) + 1)) + 1) := h0
      _ ≤ (3 * M) * (2 * (3 * (2 * (2 * M + 4) + 1)) + 1) := hle
      _ = 3 * M * (24 * M + 55) := by ring
  have hnv_len : (encUnary st.1).length ≤ M := by
    simp only [encUnary_apply, List.length_replicate, M]; omega
  unfold encTseitinState
  simp only [length_encPair]
  have hM : (n + m + 10) * (n + m + 10) * 100 = (M + 9) * (M + 9) * 100 := by
    dsimp only [M]
  rw [hM]
  nlinarith

private theorem tseitinRun_polyTime :
    ComputableInPolyTime (fun p : List ℕ × QBF ℕ => tseitinRun p.1 p.2)
      (encPair (encList encNat) encQBF) encTseitinState := by
  let encIn := encPair (encList encNat) encQBF
  let inv (p : List ℕ × QBF ℕ) (consumed : List (QBF.Kind × ℕ)) (st : TseitinState) : Prop :=
    st.1 ≤ consumed.length ∧ st.2.1.length ≤ consumed.length ∧
      st.2.2.length ≤ 3 * consumed.length ∧
      (∀ l ∈ st.2.1, l.1 < p.1.length + st.1 + 1) ∧
      (∀ c ∈ st.2.2, c.length ≤ 3 ∧ ∀ l ∈ c, l.1 < p.1.length + st.1 + 1)
  have htokPT :
      ComputableInPolyTime (fun p : List ℕ × QBF ℕ => p.2.tokens.length) encIn encUnary :=
    (length_list encToken).comp
      (TQBF.computableInPolyTime_tokens.comp (snd (encList encNat) encQBF))
  have huvPT : ComputableInPolyTime (fun p : List ℕ × QBF ℕ => p.1.length) encIn encUnary :=
    (length_list encNat).comp (fst (encList encNat) encQBF)
  have hsum : PolyBounded (fun p : List ℕ × QBF ℕ => (encIn p).length)
      (fun p => p.1.length + p.2.tokens.length + 10) :=
    (huvPT.polyBounded.add htokPT.polyBounded).add (.const 10)
  have hB : PolyBounded (fun p : List ℕ × QBF ℕ => (encIn p).length)
      (fun p => (p.1.length + p.2.tokens.length + 10) *
        (p.1.length + p.2.tokens.length + 10) * 100) :=
    (hsum.mul hsum).mul (.const 100)
  have hres := foldlWith_spec (encIn := encIn) (encA := encToken)
    (encL := encList encToken) (encB := encTseitinState) (encP := encList encNat)
    (par := Prod.fst) (list := fun p => p.2.tokens.reverse) (init := fun _ => (0, [], []))
    (step := tseitinStep) (fst _ _)
    (listReverseWithInput (TQBF.computableInPolyTime_tokens.comp (snd _ _)))
    (const (0, [], [])) tseitinStep_pt inv
    (fun _ => ⟨le_rfl, le_rfl, le_rfl, by simp, by simp⟩)
    (fun p consumed st t _ hinv => by
      dsimp only [inv] at hinv ⊢
      have hst := tseitinStep_preserves_bound p.1 st t hinv.2.2.2.1 hinv.2.2.2.2
      simp only [List.length_append, List.length_singleton]
      exact ⟨by omega, by omega, by omega, hst.2.2.2.2.1, hst.2.2.2.2.2⟩)
    hB
    (fun p consumed st hpref hinv => by
      have hcl : consumed.length ≤ p.2.tokens.length := by simpa using hpref.length_le
      exact tseitinState_enc_length_le (hinv.1.trans hcl) (hinv.2.1.trans hcl)
        (hinv.2.2.1.trans (Nat.mul_le_mul_left 3 hcl)) hinv.2.2.2.1 hinv.2.2.2.2)
  exact hres.1

private theorem tseitinRun_inv (uv : List ℕ) (M : QBF ℕ) :
    (∀ l ∈ (tseitinRun uv M).2.1, l.1 < uv.length + (tseitinRun uv M).1 + 1) ∧
    (∀ c ∈ (tseitinRun uv M).2.2,
      c.length ≤ 3 ∧ ∀ l ∈ c, l.1 < uv.length + (tseitinRun uv M).1 + 1) := by
  suffices h : ∀ (l : List (QBF.Kind × ℕ)) (st : TseitinState),
      (∀ lit ∈ st.2.1, lit.1 < uv.length + st.1 + 1) →
      (∀ c ∈ st.2.2, c.length ≤ 3 ∧ ∀ lit ∈ c, lit.1 < uv.length + st.1 + 1) →
      (∀ lit ∈ (l.foldl (tseitinStep uv) st).2.1,
        lit.1 < uv.length + (l.foldl (tseitinStep uv) st).1 + 1) ∧
      (∀ c ∈ (l.foldl (tseitinStep uv) st).2.2,
        c.length ≤ 3 ∧ ∀ lit ∈ c, lit.1 < uv.length + (l.foldl (tseitinStep uv) st).1 + 1) from
    h M.tokens.reverse (0, [], []) (by simp) (by simp)
  intro l
  induction l with
  | nil => intro st h1 h2; exact ⟨h1, h2⟩
  | cons t l ih =>
    intro st h1 h2
    have hstep := tseitinStep_preserves_bound uv st t h1 h2
    exact ih (tseitinStep uv st t) hstep.2.2.2.2.1 hstep.2.2.2.2.2

private theorem eval_and_clauses_sound {σ : ℕ → Bool} {w : ℕ} {a b : Literal ℕ}
    (h1 : Clause.eval σ [(w, false), a] = true)
    (h2 : Clause.eval σ [(w, false), b] = true)
    (h3 : Clause.eval σ [(w, true), (a.1, !a.2), (b.1, !b.2)] = true) :
    σ w = (a.eval σ && b.eval σ) := by
  simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk] at h1 h2 h3
  cases hw : σ w <;> cases ha : σ a.1 <;> cases ha2 : a.2 <;>
    cases hb : σ b.1 <;> cases hb2 : b.2 <;> simp_all [Literal.eval]

private theorem eval_or_clauses_sound {σ : ℕ → Bool} {w : ℕ} {a b : Literal ℕ}
    (h1 : Clause.eval σ [(w, true), (a.1, !a.2)] = true)
    (h2 : Clause.eval σ [(w, true), (b.1, !b.2)] = true)
    (h3 : Clause.eval σ [(w, false), a, b] = true) :
    σ w = (a.eval σ || b.eval σ) := by
  simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk] at h1 h2 h3
  cases hw : σ w <;> cases ha : σ a.1 <;> cases ha2 : a.2 <;>
    cases hb : σ b.1 <;> cases hb2 : b.2 <;> simp_all [Literal.eval]

private theorem eval_and_clauses_complete {σ : ℕ → Bool} {w : ℕ} {a b : Literal ℕ}
    {va vb : Bool} (ha : a.eval σ = va) (hb : b.eval σ = vb) (hw : σ w = (va && vb)) :
    Clause.eval σ [(w, false), a] = true ∧
    Clause.eval σ [(w, false), b] = true ∧
    Clause.eval σ [(w, true), (a.1, !a.2), (b.1, !b.2)] = true := by
  simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk, hw]
  simp only [Literal.eval] at ha hb
  cases hva : va <;> cases hvb : vb <;> cases ha2 : a.2 <;> cases hb2 : b.2 <;>
    cases hσa : σ a.1 <;> cases hσb : σ b.1 <;> simp_all

private theorem eval_or_clauses_complete {σ : ℕ → Bool} {w : ℕ} {a b : Literal ℕ}
    {va vb : Bool} (ha : a.eval σ = va) (hb : b.eval σ = vb) (hw : σ w = (va || vb)) :
    Clause.eval σ [(w, true), (a.1, !a.2)] = true ∧
    Clause.eval σ [(w, true), (b.1, !b.2)] = true ∧
    Clause.eval σ [(w, false), a, b] = true := by
  simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk, hw]
  simp only [Literal.eval] at ha hb
  cases hva : va <;> cases hvb : vb <;> cases ha2 : a.2 <;> cases hb2 : b.2 <;>
    cases hσa : σ a.1 <;> cases hσb : σ b.1 <;> simp_all

/-- Soundness of the Tseitin stack compiler for quantifier-free formulas. -/
private theorem tseitin_sound_aux (uv : List ℕ) {F : QBF ℕ} (hF : F.QuantifierFree) :
    ∀ st : TseitinState,
      let res := F.tokens.reverse.foldl (tseitinStep uv) st
      (∃ lit, res.2.1 = lit :: st.2.1) ∧
      ∀ σ : ℕ → Bool, CNF.eval σ res.2.2 = true →
        CNF.eval σ st.2.2 = true ∧
        Literal.eval σ (res.2.1.headD (0, true)) = F.eval (qbfValOfVec uv σ) := by
  induction F with
  | var x =>
    intro st
    simp only [QBF.tokens, List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      List.foldl_nil, tseitinStep, tseitinStepAt]
    cases hfl : findLastIdx? uv x with
    | some idx =>
      refine ⟨⟨(idx, true), rfl⟩, fun σ hσ => ⟨hσ, ?_⟩⟩
      simp [qbfValOfVec, hfl, Literal.eval]
    | none =>
      refine ⟨⟨(uv.length + st.1, true), rfl⟩, fun σ hσ => ?_⟩
      simp only [CNF.eval_cons, Clause.eval_cons, Literal.eval_mk, Clause.eval_nil, Bool.or_false,
        beq_iff_eq, Bool.and_eq_true] at hσ
      refine ⟨hσ.2, ?_⟩
      simp [qbfValOfVec, hfl, Literal.eval, hσ.1]
  | top =>
    intro st
    simp only [QBF.tokens, List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      List.foldl_nil, tseitinStep, tseitinStepAt]
    refine ⟨⟨(uv.length + st.1, true), rfl⟩, fun σ hσ => ?_⟩
    simp only [CNF.eval_cons, Clause.eval_cons, Literal.eval_mk, Clause.eval_nil, Bool.or_false,
      beq_iff_eq, Bool.and_eq_true] at hσ
    exact ⟨hσ.2, by simp [Literal.eval, hσ.1]⟩
  | bot =>
    intro st
    simp only [QBF.tokens, List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      List.foldl_nil, tseitinStep, tseitinStepAt]
    refine ⟨⟨(uv.length + st.1, true), rfl⟩, fun σ hσ => ?_⟩
    simp only [CNF.eval_cons, Clause.eval_cons, Literal.eval_mk, Clause.eval_nil, Bool.or_false,
      beq_iff_eq, Bool.and_eq_true] at hσ
    exact ⟨hσ.2, by simp [Literal.eval, hσ.1]⟩
  | not F ih =>
    intro st
    have hF' : F.QuantifierFree := QBF.quantifierFree_not.mp hF
    obtain ⟨⟨lit, hlit⟩, hs⟩ := ih hF' st
    simp only [QBF.tokens, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      tseitinStep, tseitinStepAt]
    rw [hlit]
    refine ⟨⟨(lit.1, !lit.2), rfl⟩, fun σ hσ => ?_⟩
    obtain ⟨hcls, hval⟩ := hs σ hσ
    refine ⟨hcls, ?_⟩
    simp only [hlit, List.headD_cons] at hval
    simp only [List.headD_cons, Literal.eval_mk, QBF.eval_not, ← hval]
    cases h1 : σ lit.1 <;> cases h2 : lit.2 <;> simp [Literal.eval, h1, h2]
  | and F₁ F₂ ih₁ ih₂ =>
    intro st
    have hF1 := (QBF.quantifierFree_and.mp hF).1
    have hF2 := (QBF.quantifierFree_and.mp hF).2
    simp only [QBF.tokens, List.reverse_cons, List.reverse_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    set res₂ := F₂.tokens.reverse.foldl (tseitinStep uv) st
    obtain ⟨⟨lit₂, hlit₂⟩, hs₂⟩ := ih₂ hF2 st
    set res₁ := F₁.tokens.reverse.foldl (tseitinStep uv) res₂
    obtain ⟨⟨lit₁, hlit₁⟩, hs₁⟩ := ih₁ hF1 res₂
    have hstk1 : res₁.2.1 = lit₁ :: lit₂ :: st.2.1 := by rw [hlit₁, hlit₂]
    simp only [tseitinStep, tseitinStepAt, hstk1, List.headD_cons, List.tail_cons]
    refine ⟨⟨(uv.length + res₁.1, true), rfl⟩, fun σ hσ => ?_⟩
    simp only [CNF.eval_cons, Bool.and_eq_true] at hσ
    obtain ⟨hc1, hc2, hc3, hcls1⟩ := hσ
    obtain ⟨hcls2, hv1⟩ := hs₁ σ hcls1
    obtain ⟨hcls0, hv2⟩ := hs₂ σ hcls2
    rw [hlit₁, List.headD_cons] at hv1
    rw [hlit₂, List.headD_cons] at hv2
    refine ⟨hcls0, ?_⟩
    simp only [Literal.eval_mk, QBF.eval_and, beq_true, ← hv1, ← hv2]
    exact eval_and_clauses_sound hc1 hc2 hc3
  | or F₁ F₂ ih₁ ih₂ =>
    intro st
    have hF1 := (QBF.quantifierFree_or.mp hF).1
    have hF2 := (QBF.quantifierFree_or.mp hF).2
    simp only [QBF.tokens, List.reverse_cons, List.reverse_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    set res₂ := F₂.tokens.reverse.foldl (tseitinStep uv) st
    obtain ⟨⟨lit₂, hlit₂⟩, hs₂⟩ := ih₂ hF2 st
    set res₁ := F₁.tokens.reverse.foldl (tseitinStep uv) res₂
    obtain ⟨⟨lit₁, hlit₁⟩, hs₁⟩ := ih₁ hF1 res₂
    have hstk1 : res₁.2.1 = lit₁ :: lit₂ :: st.2.1 := by rw [hlit₁, hlit₂]
    simp only [tseitinStep, tseitinStepAt, hstk1, List.headD_cons, List.tail_cons]
    refine ⟨⟨(uv.length + res₁.1, true), rfl⟩, fun σ hσ => ?_⟩
    simp only [CNF.eval_cons, Bool.and_eq_true] at hσ
    obtain ⟨hc1, hc2, hc3, hcls1⟩ := hσ
    obtain ⟨hcls2, hv1⟩ := hs₁ σ hcls1
    obtain ⟨hcls0, hv2⟩ := hs₂ σ hcls2
    rw [hlit₁, List.headD_cons] at hv1
    rw [hlit₂, List.headD_cons] at hv2
    refine ⟨hcls0, ?_⟩
    simp only [Literal.eval_mk, QBF.eval_or, beq_true, ← hv1, ← hv2]
    exact eval_or_clauses_sound hc1 hc2 hc3
  | ex _ _ => exact False.elim ((QBF.not_quantifierFree_ex _ _) hF)
  | all _ _ => exact False.elim ((QBF.not_quantifierFree_all _ _) hF)

private theorem cnf_eval_congr_lt {c_bound : ℕ} {cls : CNF ℕ}
    (hb : ∀ c ∈ cls, ∀ l ∈ c, l.1 < c_bound) {σ τ : ℕ → Bool}
    (heq : ∀ v < c_bound, σ v = τ v) : CNF.eval σ cls = CNF.eval τ cls := by
  apply CNF.eval_congr
  intro v hv
  obtain ⟨c, hc, b, hl⟩ := CNF.mem_vars.mp hv
  exact heq v (hb c hc (v, b) hl)

private theorem qbfValOfVec_eq_of_lt {uv : List ℕ} {b : ℕ} (hb : uv.length ≤ b) {σ τ : ℕ → Bool}
    (h : ∀ v < b, σ v = τ v) : qbfValOfVec uv σ = qbfValOfVec uv τ := by
  ext x; unfold qbfValOfVec
  cases hfl : findLastIdx? uv x with
  | none => rfl
  | some idx => exact h idx (Nat.lt_of_lt_of_le (findLastIdx?_lt hfl) hb)

private theorem tseitin_bool_complete (uv : List ℕ) (b : Bool) (st : TseitinState) (σ₀ : ℕ → Bool)
    (hstk : ∀ l ∈ st.2.1, l.1 < uv.length + st.1)
    (hcls : ∀ c ∈ st.2.2, ∀ l ∈ c, l.1 < uv.length + st.1) (hev : CNF.eval σ₀ st.2.2 = true) :
    let res := (st.1 + 1, (uv.length + st.1, true) :: st.2.1,
      [(uv.length + st.1, b)] :: st.2.2)
    st.1 ≤ res.1 ∧ (∀ l ∈ res.2.1, l.1 < uv.length + res.1) ∧
    (∀ c ∈ res.2.2, ∀ l ∈ c, l.1 < uv.length + res.1) ∧
    ∃ σ' : ℕ → Bool, (∀ v < uv.length + st.1, σ' v = σ₀ v) ∧
      CNF.eval σ' res.2.2 = true ∧ Literal.eval σ' (res.2.1.headD (0, true)) = b := by
  let w := uv.length + st.1
  let σ' : ℕ → Bool := fun v => if v = w then b else σ₀ v
  have hagree : ∀ v < w, σ' v = σ₀ v := fun v hv => by simp [σ', Nat.ne_of_lt hv]
  have hev' : CNF.eval σ' st.2.2 = true := (cnf_eval_congr_lt hcls hagree).trans hev
  refine ⟨Nat.le_succ _, ?_, ?_, σ', hagree, ?_, ?_⟩
  · intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · simp
    · exact Nat.lt_trans (hstk l hl) (Nat.add_lt_add_left (Nat.lt_succ_self _) _)
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · intro l hl; simp only [List.mem_singleton] at hl; subst hl
      exact Nat.add_lt_add_left (Nat.lt_succ_self _) _
    · intro l hl
      exact Nat.lt_trans (hcls c hc l hl) (Nat.add_lt_add_left (Nat.lt_succ_self _) _)
  · rw [CNF.eval_cons, Bool.and_eq_true]
    exact ⟨by simp [Clause.eval, Literal.eval, σ', w], hev'⟩
  · simp [σ', w, Literal.eval]

private theorem tseitin_binop_complete (uv : List ℕ) {F₁ F₂ : QBF ℕ}
    (hF1 : F₁.QuantifierFree) (hF2 : F₂.QuantifierFree)
    (ih1 : ∀ (st : TseitinState) (σ₀ : ℕ → Bool),
      (∀ l ∈ st.2.1, l.1 < uv.length + st.1) →
      (∀ c ∈ st.2.2, ∀ l ∈ c, l.1 < uv.length + st.1) → CNF.eval σ₀ st.2.2 = true →
      let res := F₁.tokens.reverse.foldl (tseitinStep uv) st
      st.1 ≤ res.1 ∧ (∀ l ∈ res.2.1, l.1 < uv.length + res.1) ∧
      (∀ c ∈ res.2.2, ∀ l ∈ c, l.1 < uv.length + res.1) ∧
      ∃ σ' : ℕ → Bool, (∀ v < uv.length + st.1, σ' v = σ₀ v) ∧
        CNF.eval σ' res.2.2 = true ∧
        Literal.eval σ' (res.2.1.headD (0, true)) = F₁.eval (qbfValOfVec uv σ₀))
    (ih2 : ∀ (st : TseitinState) (σ₀ : ℕ → Bool),
      (∀ l ∈ st.2.1, l.1 < uv.length + st.1) →
      (∀ c ∈ st.2.2, ∀ l ∈ c, l.1 < uv.length + st.1) → CNF.eval σ₀ st.2.2 = true →
      let res := F₂.tokens.reverse.foldl (tseitinStep uv) st
      st.1 ≤ res.1 ∧ (∀ l ∈ res.2.1, l.1 < uv.length + res.1) ∧
      (∀ c ∈ res.2.2, ∀ l ∈ c, l.1 < uv.length + res.1) ∧
      ∃ σ' : ℕ → Bool, (∀ v < uv.length + st.1, σ' v = σ₀ v) ∧
        CNF.eval σ' res.2.2 = true ∧
        Literal.eval σ' (res.2.1.headD (0, true)) = F₂.eval (qbfValOfVec uv σ₀))
    (k : QBF.Kind) (hk : k = .and ∨ k = .or) (st : TseitinState) (σ₀ : ℕ → Bool)
    (hstk : ∀ l ∈ st.2.1, l.1 < uv.length + st.1)
    (hcls : ∀ c ∈ st.2.2, ∀ l ∈ c, l.1 < uv.length + st.1) (hev : CNF.eval σ₀ st.2.2 = true) :
    let res := F₁.tokens.reverse.foldl (tseitinStep uv)
      (F₂.tokens.reverse.foldl (tseitinStep uv) st)
    let res' := tseitinStep uv res (k, 0)
    st.1 ≤ res'.1 ∧ (∀ l ∈ res'.2.1, l.1 < uv.length + res'.1) ∧
    (∀ c ∈ res'.2.2, ∀ l ∈ c, l.1 < uv.length + res'.1) ∧
    ∃ σ' : ℕ → Bool, (∀ v < uv.length + st.1, σ' v = σ₀ v) ∧ CNF.eval σ' res'.2.2 = true ∧
      Literal.eval σ' (res'.2.1.headD (0, true)) =
        (if k = .and then F₁.eval (qbfValOfVec uv σ₀) && F₂.eval (qbfValOfVec uv σ₀)
         else F₁.eval (qbfValOfVec uv σ₀) || F₂.eval (qbfValOfVec uv σ₀)) := by
  set res₂ := F₂.tokens.reverse.foldl (tseitinStep uv) st
  obtain ⟨hle₂, hstk₂, hcls₂, σ₂, hagree₂, hev₂, hlit₂⟩ := ih2 st σ₀ hstk hcls hev
  set res₁ := F₁.tokens.reverse.foldl (tseitinStep uv) res₂
  obtain ⟨hle₁, hstk₁, hcls₁, σ₁, hagree₁, hev₁, hlit₁⟩ := ih1 res₂ σ₂ hstk₂ hcls₂ hev₂
  obtain ⟨lit₂, hhd₂⟩ := (tseitin_sound_aux uv hF2 st).1
  obtain ⟨lit₁, hhd₁⟩ := (tseitin_sound_aux uv hF1 res₂).1
  have hstk_eq : res₁.2.1 = lit₁ :: lit₂ :: st.2.1 := by rw [hhd₁, hhd₂]
  have hq₂ := qbfValOfVec_eq_of_lt (Nat.le_add_right _ _) hagree₂
  have hl₁_lt : lit₁.1 < uv.length + res₁.1 := hstk₁ lit₁ (hhd₁ ▸ List.mem_cons_self)
  have hl₂_lt : lit₂.1 < uv.length + res₁.1 :=
    Nat.lt_of_lt_of_le (hstk₂ lit₂ (hhd₂ ▸ List.mem_cons_self)) (Nat.add_le_add_left hle₁ _)
  let w := uv.length + res₁.1
  let val := if k = .and then F₁.eval (qbfValOfVec uv σ₀) && F₂.eval (qbfValOfVec uv σ₀)
    else F₁.eval (qbfValOfVec uv σ₀) || F₂.eval (qbfValOfVec uv σ₀)
  let σ' : ℕ → Bool := fun v => if v = w then val else σ₁ v
  have hσ'lt : ∀ v < w, σ' v = σ₁ v := fun v hv => by simp [σ', Nat.ne_of_lt hv]
  have hσw : σ' w = val := by simp [σ']
  have hev' : CNF.eval σ' res₁.2.2 = true := (cnf_eval_congr_lt hcls₁ hσ'lt).trans hev₁
  have hv1 : Literal.eval σ' lit₁ = F₁.eval (qbfValOfVec uv σ₀) := by
    have hs : σ' lit₁.1 = σ₁ lit₁.1 := hσ'lt lit₁.1 hl₁_lt
    rw [hhd₁, List.headD_cons, hq₂] at hlit₁
    simpa [Literal.eval, hs] using hlit₁
  have hv2 : Literal.eval σ' lit₂ = F₂.eval (qbfValOfVec uv σ₀) := by
    have hs1 : σ₁ lit₂.1 = σ₂ lit₂.1 := hagree₁ lit₂.1 (hstk₂ lit₂ (hhd₂ ▸ List.mem_cons_self))
    have hs' : σ' lit₂.1 = σ₁ lit₂.1 := hσ'lt lit₂.1 hl₂_lt
    rw [hhd₂, List.headD_cons] at hlit₂
    simpa [Literal.eval, hs', hs1] using hlit₂
  have hagree_all : ∀ v < uv.length + st.1, σ' v = σ₀ v := fun v hv => by
    have hv2_lt : v < uv.length + res₂.1 := Nat.lt_of_lt_of_le hv (Nat.add_le_add_left hle₂ _)
    have hv1_lt : v < uv.length + res₁.1 := Nat.lt_of_lt_of_le hv2_lt (Nat.add_le_add_left hle₁ _)
    rw [hσ'lt v hv1_lt, hagree₁ v hv2_lt, hagree₂ v hv]
  have hw1 : w < uv.length + (res₁.1 + 1) := Nat.add_lt_add_left (Nat.lt_succ_self _) _
  have h1s : lit₁.1 < uv.length + (res₁.1 + 1) :=
    Nat.lt_trans hl₁_lt (Nat.add_lt_add_left (Nat.lt_succ_self _) _)
  have h2s : lit₂.1 < uv.length + (res₁.1 + 1) :=
    Nat.lt_trans hl₂_lt (Nat.add_lt_add_left (Nat.lt_succ_self _) _)
  have hstk_ok : ∀ l ∈ (w, true) :: st.2.1, l.1 < uv.length + (res₁.1 + 1) := fun l hl => by
    rcases List.mem_cons.mp hl with rfl | hl
    · exact hw1
    · exact Nat.lt_of_lt_of_le (hstk l hl)
        (Nat.add_le_add_left (hle₂.trans (hle₁.trans (Nat.le_succ _))) _)
  have hlt_aux : ∀ l : Literal ℕ,
      (l.1 = w ∨ l.1 = lit₁.1 ∨ l.1 = lit₂.1) → l.1 < uv.length + (res₁.1 + 1) := by
    rintro l (h | h | h) <;> rw [h] <;> assumption
  have hcl_mem : ∀ c ∈ [
      [(w, false), lit₁], [(w, false), lit₂], [(w, true), (lit₁.1, !lit₁.2), (lit₂.1, !lit₂.2)],
      [(w, true), (lit₁.1, !lit₁.2)], [(w, true), (lit₂.1, !lit₂.2)], [(w, false), lit₁, lit₂]],
      ∀ l ∈ c, l.1 < uv.length + (res₁.1 + 1) := by
    intro c hc l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
      exact hlt_aux l (by rcases hl with rfl | rfl | rfl <;> simp [w])
  rcases hk with rfl | rfl <;>
    simp only [tseitinStep, tseitinStepAt, hstk_eq, List.headD_cons, List.tail_cons] <;>
    refine ⟨le_trans hle₂ (le_trans hle₁ (Nat.le_succ _)), hstk_ok, ?_, σ', hagree_all, ?_, ?_⟩
  · intro c hc l hl
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | hc
    · exact hcl_mem _ (by simp [w]) l hl
    · exact hcl_mem _ (by simp [w]) l hl
    · exact hcl_mem _ (by simp [w]) l hl
    · exact Nat.lt_trans (hcls₁ c hc l hl) (Nat.add_lt_add_left (Nat.lt_succ_self _) _)
  · simp only [CNF.eval_cons, Bool.and_eq_true, hev', and_true]
    exact eval_and_clauses_complete hv1 hv2 (by simpa [val] using hσw)
  · simpa [Literal.eval, val, w] using hσw
  · intro c hc l hl
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | hc
    · exact hcl_mem _ (by simp [w]) l hl
    · exact hcl_mem _ (by simp [w]) l hl
    · exact hcl_mem _ (by simp [w]) l hl
    · exact Nat.lt_trans (hcls₁ c hc l hl) (Nat.add_lt_add_left (Nat.lt_succ_self _) _)
  · simp only [CNF.eval_cons, Bool.and_eq_true, hev', and_true]
    exact eval_or_clauses_complete hv1 hv2 (by simpa [val] using hσw)
  · simpa [Literal.eval, val, w] using hσw

/-- Completeness of the Tseitin stack compiler for quantifier-free formulas. -/
private theorem tseitin_complete_aux (uv : List ℕ) {F : QBF ℕ} (hF : F.QuantifierFree) :
    ∀ (st : TseitinState) (σ₀ : ℕ → Bool),
      (∀ l ∈ st.2.1, l.1 < uv.length + st.1) →
      (∀ c ∈ st.2.2, ∀ l ∈ c, l.1 < uv.length + st.1) →
      CNF.eval σ₀ st.2.2 = true →
      let res := F.tokens.reverse.foldl (tseitinStep uv) st
      st.1 ≤ res.1 ∧
      (∀ l ∈ res.2.1, l.1 < uv.length + res.1) ∧
      (∀ c ∈ res.2.2, ∀ l ∈ c, l.1 < uv.length + res.1) ∧
      ∃ σ' : ℕ → Bool,
        (∀ v < uv.length + st.1, σ' v = σ₀ v) ∧
        CNF.eval σ' res.2.2 = true ∧
        Literal.eval σ' (res.2.1.headD (0, true)) = F.eval (qbfValOfVec uv σ₀) := by
  induction F with
  | var x =>
    intro st σ₀ hstk hcls hev
    simp only [QBF.tokens, List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      List.foldl_nil, tseitinStep, tseitinStepAt]
    cases hfl : findLastIdx? uv x with
    | some idx =>
      have hidx := findLastIdx?_lt hfl
      refine ⟨le_rfl, ?_, hcls, σ₀, fun _ _ => rfl, hev, by simp [qbfValOfVec, hfl, Literal.eval]⟩
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · simp; omega
      · exact hstk l hl
    | none =>
      simpa only [QBF.eval_var, qbfValOfVec, hfl] using
        tseitin_bool_complete uv false st σ₀ hstk hcls hev
  | top =>
    intro st σ₀ hstk hcls hev
    simpa only [QBF.tokens, List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      List.foldl_nil, tseitinStep, tseitinStepAt, QBF.eval_top] using
      tseitin_bool_complete uv true st σ₀ hstk hcls hev
  | bot =>
    intro st σ₀ hstk hcls hev
    simpa only [QBF.tokens, List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      List.foldl_nil, tseitinStep, tseitinStepAt, QBF.eval_bot] using
      tseitin_bool_complete uv false st σ₀ hstk hcls hev
  | not F ih =>
    intro st σ₀ hstk hcls hev
    have hF' : F.QuantifierFree := QBF.quantifierFree_not.mp hF
    obtain ⟨hle, hstk1, hcls1, σ', hagree, hev', hlit⟩ := ih hF' st σ₀ hstk hcls hev
    obtain ⟨lit, hlhead⟩ := (tseitin_sound_aux uv hF' st).1
    simp only [QBF.tokens, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      tseitinStep, tseitinStepAt]
    rw [hlhead]
    refine ⟨hle, ?_, hcls1, σ', hagree, hev', ?_⟩
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact hstk1 lit (hlhead ▸ List.mem_cons_self)
      · exact hstk1 l (hlhead ▸ List.mem_cons_of_mem _ hl)
    · simp only [hlhead, List.headD_cons] at hlit
      simp only [List.headD_cons, QBF.eval_not, ← hlit, Literal.eval_mk]
      cases h1 : σ' lit.1 <;> cases h2 : lit.2 <;> simp [Literal.eval, h1, h2]
  | and F₁ F₂ ih₁ ih₂ =>
    intro st σ₀ hstk hcls hev
    have hF1 := (QBF.quantifierFree_and.mp hF).1
    have hF2 := (QBF.quantifierFree_and.mp hF).2
    simpa only [QBF.tokens, List.reverse_cons, List.reverse_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil, QBF.eval_and, ↓reduceIte] using
      tseitin_binop_complete uv hF1 hF2 (ih₁ hF1) (ih₂ hF2) .and (Or.inl rfl) st σ₀ hstk hcls hev
  | or F₁ F₂ ih₁ ih₂ =>
    intro st σ₀ hstk hcls hev
    have hF1 := (QBF.quantifierFree_or.mp hF).1
    have hF2 := (QBF.quantifierFree_or.mp hF).2
    have hor := tseitin_binop_complete uv hF1 hF2 (ih₁ hF1) (ih₂ hF2) .or (Or.inr rfl)
      st σ₀ hstk hcls hev
    simpa [QBF.tokens, List.reverse_cons, List.reverse_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil, QBF.eval_or] using hor
  | ex _ _ => exact False.elim ((QBF.not_quantifierFree_ex _ _) hF)
  | all _ _ => exact False.elim ((QBF.not_quantifierFree_all _ _) hF)

private def relabelFromSAT (offset : ℕ) : CNF.FromSAT.Variable ℕ → ℕ
  | .inl x => x
  | .inr (i, k) => offset + 17 * i + k

private theorem mem_disjunctionClauses_vars {V : Type*} {p q r : Literal V} {u v w t x : V}
    {c : Clause V} (hc : c ∈ CNF.ExactOneGadget.disjunctionClauses p q r u v w t x)
    {l : Literal V} (hl : l ∈ c) :
    l.1 = p.1 ∨ l.1 = q.1 ∨ l.1 = r.1 ∨
      l.1 = u ∨ l.1 = v ∨ l.1 = w ∨ l.1 = t ∨ l.1 = x := by
  simp only [CNF.ExactOneGadget.disjunctionClauses, Std.Sat.Literal.negate,
    List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
    rcases hl with rfl | rfl | rfl <;> tauto

private theorem mem_forceFalseClauses_vars {V : Type*} {a b c d : V}
    {cl : Clause V} (hcl : cl ∈ CNF.ExactOneGadget.forceFalseClauses a b c d)
    {l : Literal V} (hl : l ∈ cl) :
    l.1 = a ∨ l.1 = b ∨ l.1 = c ∨ l.1 = d := by
  simp only [CNF.ExactOneGadget.forceFalseClauses, List.mem_cons, List.not_mem_nil,
    or_false] at hcl
  rcases hcl with rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
    rcases hl with rfl | rfl | rfl <;> tauto

private theorem fromSAT_clause_vars_bound {i : ℕ} {c₀ : Clause ℕ} {offset : ℕ}
    (hb : ∀ l ∈ c₀, l.1 < offset) :
    ∀ c ∈ CNF.FromSAT.clause i c₀, ∀ l ∈ c,
      match l.1 with
      | .inl x => x < offset
      | .inr (j, k) => j = i ∧ k < 17 := by
  have hcore : ∀ {p q r : Literal (CNF.FromSAT.Variable ℕ)} {c : Clause _},
      c ∈ CNF.FromSAT.core i p q r → ∀ l ∈ c,
        l.1 = p.1 ∨ l.1 = q.1 ∨ l.1 = r.1 ∨ ∃ k < 17, l.1 = .inr (i, k) := by
    intro p q r c hc l hl
    rcases mem_disjunctionClauses_vars hc hl with h | h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨3, by omega, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨4, by omega, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨5, by omega, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨6, by omega, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨7, by omega, h⟩))
  have hfp : ∀ {k₀ : ℕ} (hk₀ : k₀ < 3) {c : Clause (CNF.FromSAT.Variable ℕ)},
      c ∈ CNF.FromSAT.forcePadding i k₀ → ∀ l ∈ c, ∃ k < 17, l.1 = .inr (i, k) := by
    intro k₀ hk₀ c hc l hl
    rcases mem_forceFalseClauses_vars hc hl with h | h | h | h
    · exact ⟨k₀, by omega, h⟩
    · exact ⟨8 + 3 * k₀, by omega, h⟩
    · exact ⟨9 + 3 * k₀, by omega, h⟩
    · exact ⟨10 + 3 * k₀, by omega, h⟩
  intro c hc l hl
  have hdisj : (∃ q ∈ c₀, l.1 = .inl q.1) ∨ ∃ k < 17, l.1 = .inr (i, k) := by
    rcases c₀ with _ | ⟨p, _ | ⟨q, _ | ⟨r, rest⟩⟩⟩ <;>
      simp only [CNF.FromSAT.clause, List.mem_append] at hc
    · rcases hc with ((hc | hc) | hc) | hc
      · rcases hcore hc l hl with h | h | h | h
        · exact Or.inr ⟨0, by omega, h⟩
        · exact Or.inr ⟨1, by omega, h⟩
        · exact Or.inr ⟨2, by omega, h⟩
        · exact Or.inr h
      · exact Or.inr (hfp (by omega) hc l hl)
      · exact Or.inr (hfp (by omega) hc l hl)
      · exact Or.inr (hfp (by omega) hc l hl)
    · rcases hc with (hc | hc) | hc
      · rcases hcore hc l hl with h | h | h | h
        · exact Or.inl ⟨p, List.mem_cons_self, h⟩
        · exact Or.inr ⟨1, by omega, h⟩
        · exact Or.inr ⟨2, by omega, h⟩
        · exact Or.inr h
      · exact Or.inr (hfp (by omega) hc l hl)
      · exact Or.inr (hfp (by omega) hc l hl)
    · rcases hc with hc | hc
      · rcases hcore hc l hl with h | h | h | h
        · exact Or.inl ⟨p, List.mem_cons_self, h⟩
        · exact Or.inl ⟨q, by simp, h⟩
        · exact Or.inr ⟨2, by omega, h⟩
        · exact Or.inr h
      · exact Or.inr (hfp (by omega) hc l hl)
    · rcases hcore hc l hl with h | h | h | h
      · exact Or.inl ⟨p, List.mem_cons_self, h⟩
      · exact Or.inl ⟨q, by simp, h⟩
      · exact Or.inl ⟨r, by simp, h⟩
      · exact Or.inr h
  rcases hdisj with ⟨q, hq, hEq⟩ | ⟨k, hk, hEq⟩ <;> rw [hEq]
  · exact hb q hq
  · exact ⟨rfl, hk⟩

private theorem fromSAT_vars_bound {cnf0 : CNF ℕ} {offset : ℕ}
    (hb : ∀ c ∈ cnf0, ∀ l ∈ c, l.1 < offset) :
    ∀ c ∈ CNF.FromSAT.formula cnf0, ∀ l ∈ c,
      match l.1 with
      | .inl x => x < offset
      | .inr (i, k) => i < cnf0.length ∧ k < 17 := by
  intro c hc l hl
  obtain ⟨⟨c₀, i⟩, hi, hc_clause⟩ := List.mem_flatMap.mp hc
  have hi_lt : i < cnf0.length := by
    have hz := List.mem_zipIdx hi
    omega
  have hc₀ : c₀ ∈ cnf0 := List.fst_mem_of_mem_zipIdx hi
  have hbound := fromSAT_clause_vars_bound (i := i) (hb c₀ hc₀) c hc_clause l hl
  rcases l with ⟨v, b⟩
  cases v with
  | inl x => exact hbound
  | inr jk => exact ⟨hbound.1 ▸ hi_lt, hbound.2⟩

/-- Unsatisfiable dummy `∀∃ 1-in-3-SAT` instance used for malformed inputs. -/
private def dummyUnsat13 : ForallExistsOneInThreeSATInstance :=
  ⟨0, 1, [[(0, true), (0, true), (0, true)], [(0, false), (0, false), (0, false)]]⟩

private theorem dummyUnsat13_not_mem : dummyUnsat13 ∉ ForallExistsOneInThreeSAT := by
  rintro ⟨_, h⟩
  obtain ⟨v, hv⟩ := h Fin.elim0
  simp only [dummyUnsat13, CNF.evalOne_cons, CNF.evalOne_nil, Bool.and_true, Bool.and_eq_true,
    Clause.evalOne_eq_true_iff] at hv
  have h0 : combineAssign 0 1 Fin.elim0 v 0 = v ⟨0, by decide⟩ := rfl
  cases hv0 : v ⟨0, by decide⟩ <;> simp [Literal.eval, h0, hv0] at hv

/-- Polynomial-time many-one reduction from `Π₂-SAT` (`PiSAT 2`) to `∀∃ 1-in-3-SAT`. -/
private def qbfToOneInThreeSAT (φ : QBF ℕ) : ForallExistsOneInThreeSATInstance :=
  let pq := PrenexQBF.parse false 2 φ
  if !(PrenexQBF.startsCorrectly false φ && decide (pq.WellFormed 2)) then dummyUnsat13
  else
    let us := pq.blocks.getD 0 []
    let vs := pq.blocks.getD 1 []
    let uv := us ++ vs
    let st := tseitinRun uv pq.matrix
    let cnf0 := [st.2.1.headD (0, true)] :: st.2.2
    let offset := uv.length + st.1 + 1
    let cnf1 := (CNF.FromSAT.formula cnf0).relabel (relabelFromSAT offset)
    ⟨us.length, vs.length + st.1 + 1 + 17 * cnf0.length, cnf1⟩

private theorem qbfToOneInThreeSAT_cnf0_polyTime :
    ComputableInPolyTime
      (fun φ : QBF ℕ =>
        let pq := PrenexQBF.parse false 2 φ
        let uv := pq.blocks.getD 0 [] ++ pq.blocks.getD 1 []
        let st := tseitinRun uv pq.matrix
        [st.2.1.headD (0, true)] :: st.2.2)
      encQBF (encCNFOver encUnary) := by
  let encLit := encPair encUnary encBool
  have hparse := PrenexQBF.parse_polyTime false 2
  have huv : ComputableInPolyTime
      (fun φ : QBF ℕ =>
        (PrenexQBF.parse false 2 φ).blocks.getD 0 [] ++
          (PrenexQBF.parse false 2 φ).blocks.getD 1 [])
      encQBF (encList encNat) := by fun_prop
  have hrun := tseitinRun_polyTime.comp (huv.prod (encPrenexQBF_matrix_polyTime hparse))
  have hstk := (fst (encList encLit) (encList (encList encLit))).comp ((snd _ _).comp hrun)
  have hcls := (snd (encList encLit) (encList (encList encLit))).comp ((snd _ _).comp hrun)
  have hhead := (ComputableInPolyTime.headD (encA := encLit) (0, true)).comp hstk
  exact cons' (encA := encList encLit) (cons' (encA := encLit) hhead (const [])) hcls

private theorem relabelFromSAT_polyTime :
    ComputableInPolyTime (fun q : ℕ × CNF.FromSAT.Variable ℕ => relabelFromSAT q.1 q.2)
      (encPair encUnary (CNF.FromSAT.encVariable encUnary)) encNat := by
  have hinl : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encUnary) encNat :=
    unary_to_binary.comp (snd encUnary encUnary)
  have hmul17 : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => 17 * p.2.1)
      (encPair encUnary (encPair encUnary encUnary)) encUnary :=
    unary_mul.comp ((const 17).prod ((fst _ _).comp (snd _ _)))
  have hadd1 : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.1 + 17 * p.2.1)
      (encPair encUnary (encPair encUnary encUnary)) encUnary :=
    unary_add.comp ((fst _ _).prod hmul17)
  have hinr : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.1 + 17 * p.2.1 + p.2.2)
      (encPair encUnary (encPair encUnary encUnary)) encNat :=
    unary_to_binary.comp (unary_add.comp (hadd1.prod ((snd _ _).comp (snd _ _))))
  exact (sumElimSnd (left := fun (_ : ℕ) (x : ℕ) => x)
    (right := fun (off : ℕ) (ik : ℕ × ℕ) => off + 17 * ik.1 + ik.2)
    hinl hinr).of_enc_eq fun ⟨_, v⟩ => by cases v <;> rfl

@[local fun_prop]
private theorem relabelFromSAT_comp_polyTime {α : Type} {encIn : α ↪ List Bool}
    {off : α → ℕ} {v : α → CNF.FromSAT.Variable ℕ}
    (hoff : ComputableInPolyTime off encIn encUnary)
    (hv : ComputableInPolyTime v encIn (CNF.FromSAT.encVariable encUnary)) :
    ComputableInPolyTime (fun a => relabelFromSAT (off a) (v a)) encIn encNat :=
  relabelFromSAT_polyTime.comp (hoff.prod hv)

private theorem relabelFromSAT_cnf_polyTime :
    ComputableInPolyTime
      (fun q : ℕ × CNF (CNF.FromSAT.Variable ℕ) => q.2.relabel (relabelFromSAT q.1))
      (encPair encUnary (encCNFOver (CNF.FromSAT.encVariable encUnary))) encCNF := by
  unfold CNF.relabel Clause.relabel Prod.map
  fun_prop

private theorem qbfToOneInThreeSAT_polyTime :
    ComputableInPolyTime qbfToOneInThreeSAT encQBF encForallExistsOneInThreeSATInstance := by
  have hparse := PrenexQBF.parse_polyTime false 2
  have hstart := PrenexQBF.startsCorrectly_polyTime false
  have hwf := (PrenexQBF.wellFormed_polyTime 2).comp hparse
  have hus : ComputableInPolyTime (fun φ => (PrenexQBF.parse false 2 φ).blocks.getD 0 [])
      encQBF (encList encNat) := by fun_prop
  have hvs : ComputableInPolyTime (fun φ => (PrenexQBF.parse false 2 φ).blocks.getD 1 [])
      encQBF (encList encNat) := by fun_prop
  have huv := (listAppend encNat).comp (hus.prod hvs)
  have hrun := tseitinRun_polyTime.comp (huv.prod (encPrenexQBF_matrix_polyTime hparse))
  have hnv := (fst _ _).comp hrun
  have hcnf0 := qbfToOneInThreeSAT_cnf0_polyTime
  have hfrom := (CNF.FromSAT.computableInPolyTime_formula encUnary).comp hcnf0
  have huvLen := (length_list encNat).comp huv
  have husLen := (length_list encNat).comp hus
  have hvsLen := (length_list encNat).comp hvs
  have hoff := unary_add.comp ((unary_add.comp (huvLen.prod hnv)).prod (const 1))
  have hcnf1 := relabelFromSAT_cnf_polyTime.comp (hoff.prod hfrom)
  have hcnf0Len := (length_list (encList (encPair encUnary encBool))).comp hcnf0
  have hexist1 := unary_add.comp ((unary_add.comp (hvsLen.prod hnv)).prod (const 1))
  have hexist := unary_add.comp (hexist1.prod (unary_mul.comp ((const 17).prod hcnf0Len)))
  have hgood := encForallExistsOneInThreeSATInstance_mk_polyTime husLen hexist hcnf1
  have hcond := bool_not.comp (bool_and.comp (hstart.prod hwf))
  exact ComputableInPolyTime.ite' hcond (const dummyUnsat13) hgood

private theorem combineAssign_eq_getD_ofFn {m₁ m₂ : ℕ} (u : Fin m₁ → Bool) (v : Fin m₂ → Bool)
    {i : ℕ} (hi : i < m₁ + m₂) :
    combineAssign m₁ m₂ u v i = (List.ofFn u ++ List.ofFn v).getD i false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi])]
  by_cases h1 : i < m₁
  · have hl : i < (List.ofFn u).length := by simpa using h1
    simp [combineAssign, h1, List.getElem_append_left hl]
  · have h2 : i - m₁ < m₂ := by omega
    have hge : (List.ofFn u).length ≤ i := by simpa using Nat.le_of_not_lt h1
    simp [combineAssign, h1, h2, List.getElem_append_right hge]

private theorem list_ofFn_getElem_eq_self {m : ℕ} (l : List Bool) (hl : l.length = m) :
    List.ofFn (fun j : Fin m => l[j.val]'(hl ▸ j.isLt)) = l :=
  List.ext_getElem (by simp [hl]) fun i hi _ => by simp

private theorem qbfToOneInThreeSAT_iff (φ : QBF ℕ) :
    φ ∈ PiSAT 2 ↔ qbfToOneInThreeSAT φ ∈ ForallExistsOneInThreeSAT := by
  by_cases hgood :
      PrenexQBF.startsCorrectly false φ = true ∧ (PrenexQBF.parse false 2 φ).WellFormed 2
  · set pq := PrenexQBF.parse false 2 φ
    have hwf : pq.WellFormed 2 := hgood.2
    have hblocks : pq.blocks.length = 2 := hwf.1
    set us := pq.blocks.getD 0 []; set vs := pq.blocks.getD 1 []
    have hbp : pq.blocks = [us, vs] := by
      rcases hb : pq.blocks with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, bs⟩⟩⟩ <;> simp [hb] at hblocks
      simp [us, vs, hb]
    have hflat : pq.blocks.flatten = us ++ vs := by simp [hbp]
    have hmaplen : pq.blocks.map List.length = [us.length, vs.length] := by simp [hbp]
    set uv := us ++ vs; have huv_len : uv.length = us.length + vs.length := List.length_append
    set st := tseitinRun uv pq.matrix; set cnf0 : CNF ℕ := [st.2.1.headD (0, true)] :: st.2.2
    set offset := uv.length + st.1 + 1
    set cnf1 := (CNF.FromSAT.formula cnf0).relabel (relabelFromSAT offset)
    have hcond : (!(PrenexQBF.startsCorrectly false φ &&
        decide ((PrenexQBF.parse false 2 φ).WellFormed 2))) = false := by
      have hw2 : (PrenexQBF.parse false 2 φ).WellFormed 2 := hgood.2; simp [hgood.1, hw2]
    have hred_eq : qbfToOneInThreeSAT φ =
        ⟨us.length, vs.length + st.1 + 1 + 17 * cnf0.length, cnf1⟩ := by
      have hred0 : qbfToOneInThreeSAT φ =
          if (!(PrenexQBF.startsCorrectly false φ &&
              decide ((PrenexQBF.parse false 2 φ).WellFormed 2))) = true then
            dummyUnsat13 else ⟨us.length, vs.length + st.1 + 1 + 17 * cnf0.length, cnf1⟩ := rfl
      rw [hred0, hcond]; rfl
    rw [hred_eq]
    have hcnf0_width : ∀ c ∈ cnf0, c.length ≤ 3 := fun c hc => by
      rcases List.mem_cons.mp hc with rfl | hc
      · simp
      · exact (tseitinRun_inv uv pq.matrix).2 c hc |>.1
    have hcnf0_bound : ∀ c ∈ cnf0, ∀ l ∈ c, l.1 < offset := fun c hc l hl => by
      rcases List.mem_cons.mp hc with rfl | hc
      · simp only [List.mem_singleton] at hl; subst hl
        cases hstk : st.2.1 with
        | nil => simp [offset]
        | cons a _ => exact (tseitinRun_inv uv pq.matrix).1 a (hstk ▸ List.mem_cons_self)
      · exact ((tseitinRun_inv uv pq.matrix).2 c hc).2 l hl
    have hinstWF : ForallExistsOneInThreeSATInstance.WellFormed
          ⟨us.length, vs.length + st.1 + 1 + 17 * cnf0.length, cnf1⟩ := fun c hc => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      refine ⟨by simpa only [Clause.relabel, List.length_map] using
          CNF.FromSAT.width_formula cnf0 d hd, fun l hl => ?_⟩
      obtain ⟨⟨v, b⟩, hv, hrel⟩ := List.mem_map.mp hl
      have hvb := fromSAT_vars_bound hcnf0_bound d hd (v, b) hv
      rw [show l.1 = relabelFromSAT offset v by cases hrel; rfl]
      rcases v with x | ⟨i, k⟩ <;> simp only [relabelFromSAT] <;>
        dsimp only [offset] at hvb ⊢ <;> omega
    have hpi : φ ∈ PiSAT 2 ↔
        ∀ u : Fin us.length → Bool, ∃ v : Fin vs.length → Bool,
          pq.matrix.eval (QBF.updates (fun _ => false) uv (List.ofFn u ++ List.ofFn v)) = true := by
      change (PrenexQBF.startsCorrectly false φ = true ∧
          pq.WellFormed 2 ∧ ((pq.formula false).eval (fun _ => false) = true)) ↔ _
      rw [and_iff_right hgood.1, and_iff_right hwf, PrenexQBF.eval_formula, hflat, hmaplen]
      simp only [alternation_false_cons, alternation_true_cons, alternation_nil, List.append_nil]
      refine ⟨fun h u => ?_, fun h wu hwu => ?_⟩
      · obtain ⟨wv, hwv, heval⟩ := h (List.ofFn u) (by simp)
        exact ⟨fun j => wv[j.val]'(by omega), by rwa [list_ofFn_getElem_eq_self wv hwv]⟩
      · obtain ⟨v, hv⟩ := h (fun i => wu[i.val]'(by omega))
        exact ⟨List.ofFn v, by simp, by rwa [← list_ofFn_getElem_eq_self wu hwu]⟩
    rw [hpi]
    simp only [ForallExistsOneInThreeSAT, Set.mem_ofPred_eq, hinstWF, true_and]
    constructor
    · intro h u; obtain ⟨v, hv⟩ := h u
      let σ₀ := combineAssign us.length vs.length u v
      have hσ₀_eq : ∀ i < uv.length, σ₀ i = (List.ofFn u ++ List.ofFn v).getD i false :=
        fun i hi => combineAssign_eq_getD_ofFn u v (huv_len ▸ hi)
      have hqeq : qbfValOfVec uv σ₀ =
          QBF.updates (fun _ => false) uv (List.ofFn u ++ List.ofFn v) :=
        funext (qbfValOfVec_eq_updates (by simp [uv]) hσ₀_eq)
      obtain ⟨_, _, _, σ₁, hagree₁, hev₁, hhd₁⟩ :=
        tseitin_complete_aux uv hwf.2.1 (0, [], []) σ₀ (by simp) (by simp) rfl
      have hq₁ : qbfValOfVec uv σ₁ = qbfValOfVec uv σ₀ :=
        qbfValOfVec_eq_of_lt (Nat.le_refl uv.length) hagree₁
      have hhd₁' : Literal.eval σ₁ (st.2.1.headD (0, true)) =
          pq.matrix.eval (qbfValOfVec uv σ₀) := hhd₁
      have hcnf0_sat : CNF.eval σ₁ cnf0 = true := by
        simp only [cnf0, CNF.eval_cons, Clause.eval_cons, Clause.eval_nil, Bool.or_false,
          Bool.and_eq_true]
        exact ⟨by rw [hhd₁', hqeq, hv], hev₁⟩
      have hfromSAT : (CNF.FromSAT.formula cnf0).evalOne (CNF.FromSAT.assignment cnf0 σ₁) =
          true := by
        rw [CNF.FromSAT.evalOne_formula_assignment cnf0 σ₁ hcnf0_width]; exact hcnf0_sat
      let τ : ℕ → Bool := fun idx =>
        if idx < us.length + vs.length then σ₀ idx else if idx < offset then σ₁ idx
        else CNF.FromSAT.assignment cnf0 σ₁ (.inr ((idx - offset) / 17, (idx - offset) % 17))
      let vEx : Fin (vs.length + st.1 + 1 + 17 * cnf0.length) → Bool :=
        fun j => τ (us.length + j.val)
      refine ⟨vEx, ?_⟩; rw [CNF.evalOne_relabel]
      have hagree_fs : ∀ a ∈ (CNF.FromSAT.formula cnf0).vars,
          (combineAssign us.length (vs.length + st.1 + 1 + 17 * cnf0.length) u vEx ∘
            relabelFromSAT offset) a = CNF.FromSAT.assignment cnf0 σ₁ a := by
        intro a ha; obtain ⟨c, hc, b, hl⟩ := CNF.mem_vars.mp ha
        have hab := fromSAT_vars_bound hcnf0_bound c hc (a, b) hl
        rcases a with x | ⟨i, k⟩
        · simp only [Function.comp_apply, relabelFromSAT, CNF.FromSAT.assignment]
          by_cases h1 : x < us.length
          · rw [show combineAssign us.length _ u vEx x = u ⟨x, h1⟩ by simp [combineAssign, h1],
              ← show σ₀ x = u ⟨x, h1⟩ by simp [σ₀, combineAssign, h1], ← hagree₁ x (by omega)]
          · have h2 : x - us.length < vs.length + st.1 + 1 + 17 * cnf0.length := by
              dsimp only [offset] at hab; omega
            rw [show combineAssign us.length _ u vEx x = τ (us.length + (x - us.length)) by
              simp [combineAssign, h1, h2, vEx], show us.length + (x - us.length) = x by omega]
            dsimp only [τ]
            by_cases h3 : x < us.length + vs.length
            · simp [h3, hagree₁ x (by omega)]
            · simp [h3, show x < offset from hab]
        · simp only [Function.comp_apply, relabelFromSAT]
          have h1 : ¬ offset + 17 * i + k < us.length := by dsimp only [offset]; omega
          have h2 : offset + 17 * i + k - us.length <
              vs.length + st.1 + 1 + 17 * cnf0.length := by dsimp only [offset] at hab ⊢; omega
          rw [show combineAssign us.length _ u vEx (offset + 17 * i + k) =
              τ (us.length + (offset + 17 * i + k - us.length)) by
              simp [combineAssign, h1, h2, vEx],
            show us.length + (offset + 17 * i + k - us.length) = offset + 17 * i + k by
              dsimp only [offset]; omega]
          dsimp only [τ]
          have hn1 : ¬ offset + 17 * i + k < us.length + vs.length := by
            dsimp only [offset]; omega
          simp only [hn1, ↓reduceIte, show ¬ offset + 17 * i + k < offset by omega]
          rw [show (offset + 17 * i + k - offset) / 17 = i by
              rw [show offset + 17 * i + k - offset = k + 17 * i by omega,
                Nat.add_mul_div_left k i (by omega), Nat.div_eq_of_lt hab.2, Nat.zero_add],
            show (offset + 17 * i + k - offset) % 17 = k by
              rw [show offset + 17 * i + k - offset = k + 17 * i by omega,
                Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hab.2]]
      rw [CNF.evalOne_congr hagree_fs]; exact hfromSAT
    · intro h u; obtain ⟨vEx, hvEx⟩ := h u
      let σ : ℕ → Bool := combineAssign us.length (vs.length + st.1 + 1 + 17 * cnf0.length) u vEx
      rw [CNF.evalOne_relabel] at hvEx
      have hsat0 := CNF.FromSAT.formula_sound cnf0 hcnf0_width (σ ∘ relabelFromSAT offset) hvEx
      rw [show (fun v => (σ ∘ relabelFromSAT offset) (Sum.inl v)) = σ from rfl] at hsat0
      simp only [cnf0, CNF.eval_cons, Clause.eval_cons, Clause.eval_nil, Bool.or_false,
        Bool.and_eq_true] at hsat0
      let v : Fin vs.length → Bool := fun j => vEx ⟨j.val, by omega⟩
      refine ⟨v, ?_⟩
      have hsnd := (tseitin_sound_aux uv hwf.2.1 (0, [], [])).2 σ hsat0.2
      have hσ_eq : ∀ i < uv.length, σ i = (List.ofFn u ++ List.ofFn v).getD i false :=
        fun i hi => by
        rw [← combineAssign_eq_getD_ofFn u v (huv_len ▸ hi)]
        by_cases h1 : i < us.length
        · simp [σ, combineAssign, h1]
        · have h2 : i - us.length < vs.length := by omega
          have h2' : i - us.length < vs.length + st.1 + 1 + 17 * cnf0.length := by omega
          simp [σ, combineAssign, h1, h2, h2', v]
      have hqeq : qbfValOfVec uv σ = QBF.updates (fun _ => false) uv (List.ofFn u ++ List.ofFn v) :=
        funext (qbfValOfVec_eq_updates (by simp [uv]) hσ_eq)
      rw [← hqeq, ← hsnd.2]; exact hsat0.1
  · have hcond : (!(PrenexQBF.startsCorrectly false φ &&
        decide ((PrenexQBF.parse false 2 φ).WellFormed 2))) = true := by
      by_cases h1 : PrenexQBF.startsCorrectly false φ = true
      · have h2 : ¬(PrenexQBF.parse false 2 φ).WellFormed 2 := fun hw => hgood ⟨h1, hw⟩
        simp [h1, h2]
      · simp [h1]
    have hred_eq : qbfToOneInThreeSAT φ = dummyUnsat13 := by
      change (if (!(PrenexQBF.startsCorrectly false φ &&
          decide ((PrenexQBF.parse false 2 φ).WellFormed 2))) = true then
        dummyUnsat13 else _) = dummyUnsat13
      rw [hcond]; rfl
    rw [hred_eq]
    have hnot : φ ∉ PiSAT 2 := fun hmem => hgood ⟨hmem.1, hmem.2.1⟩
    exact ⟨fun hm => (hnot hm).elim, fun hm => (dummyUnsat13_not_mem hm).elim⟩

/-- `∀∃ 1-in-3-SAT` is `Π₂^p`-hard. -/
theorem piPHard :
    PiPHard 2 encForallExistsOneInThreeSATInstance ForallExistsOneInThreeSAT := by
  intro α enc A hA
  obtain ⟨f, hf, hspec⟩ := PiSAT_piPHard (by decide : 1 ≤ 2) enc A hA
  exact ⟨fun a => qbfToOneInThreeSAT (f a), qbfToOneInThreeSAT_polyTime.comp hf,
    fun a => (hspec a).trans (qbfToOneInThreeSAT_iff (f a))⟩

/-- `∀∃ 1-in-3-SAT` is `Π₂^p`-complete. -/
theorem piPComplete :
    PiPComplete 2 encForallExistsOneInThreeSATInstance ForallExistsOneInThreeSAT :=
  ⟨mem_piP_two, piPHard⟩

end CslibFrontier.Complexity
