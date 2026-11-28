module
public import CslibFrontier.Computability.Complexity.Parameterized.CrossComposition
public import CslibFrontier.Computability.Complexity.Parameterized.Hardness
public import CslibFrontier.Computability.Complexity.Problems.SetCover
public import CslibFrontier.Computability.Complexity.Classes.NP.Nondeterministic

import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.CookLevin.PolyTime
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Primitives
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

/-!
# Parameterized Reductions, Set Cover Kernel Lower Bounds, and `para-NP`

Under standard Lean axioms, this module develops core parameterized complexity machinery on top of
multi-tape Turing machines:

1. **Polynomial parameter transformations (`PolyParamTransform`)**: closure under composition,
   induced polynomial-time and fixed-parameter tractable reductions, and transfer of
   `ORCrossComposes`, `¬ HasPolyCompression`, and `¬ HasPolyKernel` under `¬ coNP ⊆ NP/poly`.
2. **`SAT` and `SetCover` OR-cross-composition**: `SAT` OR-cross-composes into `(SAT, CNF.numVars)`
   via binary clause-selector literals, and `SAT` reduces via a polynomial parameter transformation
   to `SetCover` parameterized by family size `sets.length` (producing proper covering set systems
   with nonempty subsets), establishing `NPComplete encSetCover SetCover` and `¬ HasPolyKernel` for
   `SetCover` parameterized by `sets.length` unless `coNP ⊆ NP/poly`.
3. **`para-NP` (`ParaNP`, `ParaNPHard`, `ParaNPComplete`)**: nondeterministic fixed-parameter time,
   `NP ⊆ ParaNP`, FPT-reducibility of `ParaNP` to constant-parameter `SAT` via the Cook–Levin
   tableau, and the constant-slice `NP`-hardness criterion for `ParaNPComplete`.
-/

public section

open Cslib Cslib.Complexity Cslib.Logic.PL Turing Turing.MultiTapeTM ComputableInPolyTime

namespace CslibFrontier.Complexity

/-! ### : Polynomial Parameter Transformations -/

/-- A *polynomial parameter transformation* from `(A, encA, κA)` to `(B, encB, κB)` is a
polynomial-time many-one reduction `f : α → β` whose output parameter is bounded by a
polynomially bounded function of the input parameter. -/
@[expose]
def PolyParamTransform {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (κA : α → ℕ) (κB : β → ℕ) (A : Set α) (B : Set β) : Prop :=
  ∃ (f : α → β) (h : ℕ → ℕ),
    ComputableInPolyTime f encA encB ∧
    PolynomiallyBounded h ∧
    (∀ a, κB (f a) ≤ h (κA a)) ∧
    ∀ a, a ∈ A ↔ f a ∈ B

/-- Every polynomial parameter transformation is a polynomial-time many-one reduction. -/
theorem PolyParamTransform.polyTimeReducible {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {κA : α → ℕ} {κB : β → ℕ}
    {A : Set α} {B : Set β}
    (h : PolyParamTransform encA encB κA κB A B) :
    PolyTimeReducible encA encB A B := by
  obtain ⟨f, _, hf, _, _, hmem⟩ := h
  exact ⟨f, hf, hmem⟩

/-- Every polynomial parameter transformation is an FPT reduction. -/
theorem PolyParamTransform.fptReducible {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {κA : α → ℕ} {κB : β → ℕ}
    {A : Set α} {B : Set β}
    (h : PolyParamTransform encA encB κA κB A B) :
    FPTReducible encA encB κA κB A B := by
  obtain ⟨f, bnd, hf, _, hκ, hmem⟩ := h
  exact FPTReducible.of_computableInPolyTime hf hκ hmem

/-- Polynomial parameter transformations compose. -/
theorem PolyParamTransform.trans {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {κA : α → ℕ} {κB : β → ℕ} {κC : γ → ℕ}
    {A : Set α} {B : Set β} {C : Set γ}
    (hAB : PolyParamTransform encA encB κA κB A B)
    (hBC : PolyParamTransform encB encC κB κC B C) :
    PolyParamTransform encA encC κA κC A C := by
  obtain ⟨f, h₁, hf, hh₁, hκ₁, hmem₁⟩ := hAB
  obtain ⟨g, h₂, hg, hh₂, hκ₂, hmem₂⟩ := hBC
  obtain ⟨c₂, d₂, hc₂⟩ := polynomiallyBounded_iff_le.mp hh₂
  refine ⟨g ∘ f, fun k => c₂ * (h₁ k + 1) ^ d₂, hg.comp hf, by fun_prop, fun a => ?_,
    fun a => (hmem₁ a).trans (hmem₂ (f a))⟩
  calc κC (g (f a))
      ≤ h₂ (κB (f a)) := hκ₂ (f a)
    _ ≤ c₂ * (κB (f a) + 1) ^ d₂ := hc₂ _
    _ ≤ c₂ * (h₁ (κA a) + 1) ^ d₂ :=
        Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (Nat.add_le_add_right (hκ₁ a) 1) d₂)

/-- `NP`-hardness transfers forward along a polynomial parameter transformation. -/
theorem PolyParamTransform.npHard {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {κA : α → ℕ} {κB : β → ℕ}
    {A : Set α} {B : Set β}
    (hA : NPHard encA A) (ht : PolyParamTransform encA encB κA κB A B) :
    NPHard encB B :=
  hA.trans ht.polyTimeReducible

/-- OR-cross-compositions compose on the right with polynomial parameter transformations
.
-/
theorem orCrossComposes_of_polyParamTransform {χ α β : Type}
    {encX : χ ↪ List Bool} {X : Set χ}
    {encA : α ↪ List Bool} {κA : α → ℕ} {A : Set α}
    {encB : β ↪ List Bool} {κB : β → ℕ} {B : Set β}
    (hXA : ORCrossComposes encX X encA κA A)
    (hAB : PolyParamTransform encA encB κA κB A B) :
    ORCrossComposes encX X encB κB B := by
  obtain ⟨r, C, g, hr, hg, hC⟩ := hXA
  obtain ⟨f, h, hf, hh, hκ, hmem⟩ := hAB
  obtain ⟨ch, dh, hch⟩ := polynomiallyBounded_iff_le.mp hh
  refine ⟨r, f ∘ C, fun m => ch * (g m + 1) ^ dh, hr, by fun_prop,
    hf.comp hC.polyTime, fun l hl hrel => ?_, fun n l hl hrel hlen => ?_⟩
  · exact (hmem (C l)).symm.trans (hC.mem_iff l hl hrel)
  · calc κB (f (C l))
        ≤ h (κA (C l)) := hκ (C l)
      _ ≤ ch * (κA (C l) + 1) ^ dh := hch _
      _ ≤ ch * (g (n + Nat.log 2 l.length) + 1) ^ dh :=
          Nat.mul_le_mul_left ch
            (Nat.pow_le_pow_left (Nat.add_le_add_right (hC.parameter_le n l hl hrel hlen) 1) dh)

/-- Kernelization lower bound transfer along a polynomial parameter transformation. -/
theorem not_hasPolyKernel_of_polyParamTransform {χ α β δ : Type}
    {encX : χ ↪ List Bool} {X : Set χ}
    {encA : α ↪ List Bool} {κA : α → ℕ} {A : Set α}
    {encB : β ↪ List Bool} {κB : β → ℕ} {B : Set β}
    {encC : δ ↪ List Bool}
    (hX : NPHard encX X)
    (hXA : ORCrossComposes encX X encA κA A)
    (hAB : PolyParamTransform encA encB κA κB A B)
    (hcoNP : ¬ coNP encC ⊆ NPPoly encC) :
    ¬ HasPolyKernel encB κB B :=
  not_hasPolyKernel_of_orCrossComposes hX (orCrossComposes_of_polyParamTransform hXA hAB) hcoNP

/-- Compression lower bound transfer along a polynomial parameter transformation. -/
theorem not_hasPolyCompression_of_polyParamTransform {χ α β δ : Type}
    {encX : χ ↪ List Bool} {X : Set χ}
    {encA : α ↪ List Bool} {κA : α → ℕ} {A : Set α}
    {encB : β ↪ List Bool} {κB : β → ℕ} {B : Set β}
    {encC : δ ↪ List Bool}
    (hX : NPHard encX X)
    (hXA : ORCrossComposes encX X encA κA A)
    (hAB : PolyParamTransform encA encB κA κB A B)
    (hcoNP : ¬ coNP encC ⊆ NPPoly encC) :
    ¬ HasPolyCompression encB κB B :=
  not_hasPolyCompression_of_orCrossComposes hX
    (orCrossComposes_of_polyParamTransform hXA hAB) hcoNP

/-! ### : `SAT` OR-Cross-Composes into `(SAT, CNF.numVars)` -/

private theorem nat_bits_getD (n i : ℕ) : n.bits.getD i false = n.testBit i := by
  induction n using Nat.binaryRec' generalizing i with
  | zero => simp
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h]
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.getD_cons_succ, Nat.testBit_bit_succ]
      exact ih i

private theorem clause_eval_append (σ : ℕ → Bool) (c₁ c₂ : Clause ℕ) :
    Clause.eval σ (c₁ ++ c₂) = (Clause.eval σ c₁ || Clause.eval σ c₂) := by
  simp [Clause.eval, List.any_append]

/-- Guard clause selecting index `i` out of `2 ^ b` via selector variables `v, ..., v + b - 1`:
evaluates to `false` under `σ` iff `∀ j < b, σ (v + j) = i.testBit j`. -/
private def satGuardClause (v b i : ℕ) : Clause ℕ :=
  (List.range b).map fun j => (v + j, !(encNat i).getD j false)

private theorem satGuardClause_eq_testBit (v b i : ℕ) :
    satGuardClause v b i = (List.range b).map fun j => (v + j, !i.testBit j) := by
  unfold satGuardClause
  refine List.map_congr_left fun j _ => ?_
  rw [encNat_apply, nat_bits_getD]

private theorem eval_satGuardClause_iff {v b i : ℕ} {σ : ℕ → Bool} :
    Clause.eval σ (satGuardClause v b i) = false ↔
      ∀ j < b, σ (v + j) = i.testBit j := by
  rw [satGuardClause_eq_testBit]
  induction b with
  | zero => simp [Clause.eval]
  | succ b ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, clause_eval_append,
      Bool.or_eq_false_iff, ih]
    simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Literal.eval]
    constructor
    · rintro ⟨hprev, hlast⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hprev j hlt
      · cases hb : σ (v + j) <;> cases ht : i.testBit j <;> simp_all
    · intro hall
      refine ⟨fun j hj => hall j (Nat.lt_succ_of_lt hj), ?_⟩
      have hlast := hall b (Nat.lt_succ_self b)
      cases hb : σ (v + b) <;> cases ht : i.testBit b <;> simp_all

/-- Compact a `CNF ℕ` formula onto `{0, ..., φ.numVars - 1}` by `φ.distinctVars.idxOf`. -/
private def compactDistinct (φ : CNF ℕ) : CNF ℕ :=
  φ.relabel φ.distinctVars.idxOf

private theorem computableInPolyTime_compactDistinct :
    ComputableInPolyTime compactDistinct encCNF encCNF := by
  have hdv := SAT.computableInPolyTime_distinctVars
  have hidx : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1.distinctVars.idxOf p.2)
      (encPair encCNF encNat) encUnary :=
    idxOfWithInput (hdv.comp (fst _ _)) (snd _ _)
  have hidx_bin : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1.distinctVars.idxOf p.2)
      (encPair encCNF encNat) encNat :=
    unary_to_binary.comp hidx
  have hlit : ComputableInPolyTime
      (fun q : (CNF ℕ × Clause ℕ) × Literal ℕ => (q.1.1.distinctVars.idxOf q.2.1, q.2.2))
      (encPair (encPair encCNF (encClause encNat)) (encPair encNat encBool))
      (encPair encNat encBool) :=
    (hidx_bin.comp (((fst _ _).comp (fst _ _)).prod ((fst _ _).comp (snd _ _)))).prod
      ((snd _ _).comp (snd _ _))
  have hcl : ComputableInPolyTime
      (fun p : CNF ℕ × Clause ℕ => Clause.relabel p.1.distinctVars.idxOf p.2)
      (encPair encCNF (encClause encNat)) (encClause encNat) :=
    mapWithInput (snd _ _) hlit
  exact mapWithInput id' hcl

private theorem satisfiable_compactDistinct (φ : CNF ℕ) :
    (compactDistinct φ).Satisfiable ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨fun x => σ (φ.distinctVars.idxOf x), ?_⟩
    rw [compactDistinct, CNF.eval_relabel] at hσ
    exact hσ
  · rintro ⟨σ, hσ⟩
    refine ⟨fun i => σ (φ.distinctVars.getD i 0), ?_⟩
    rw [compactDistinct, CNF.eval_relabel, CNF.eval, List.all_eq_true]
    intro c hc
    have hc_true := (List.all_eq_true.mp hσ) c hc
    rw [Clause.eval, List.any_eq_true] at hc_true ⊢
    obtain ⟨lit, hlit, heval⟩ := hc_true
    refine ⟨lit, hlit, ?_⟩
    have hv_mem : lit.1 ∈ φ.distinctVars :=
      (CNF.mem_distinctVars).mpr (List.mem_map.mpr ⟨lit, List.mem_flatten.mpr ⟨c, hc, hlit⟩, rfl⟩)
    have hlt := List.idxOf_lt_length_of_mem hv_mem
    have hget : φ.distinctVars.getD (φ.distinctVars.idxOf lit.1) 0 = lit.1 := by
      rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt]
    rw [Literal.eval, Function.comp_apply, hget]
    exact heval

private theorem mem_vars_compactDistinct_lt (φ : CNF ℕ) {x : ℕ}
    (hx : x ∈ (compactDistinct φ).vars) : x < φ.numVars := by
  rw [← CNF.length_distinctVars]
  simp only [compactDistinct, CNF.vars, CNF.relabel] at hx
  obtain ⟨_, hmem, rfl⟩ := List.mem_map.mp hx
  obtain ⟨_, hc, hmem⟩ := List.mem_flatten.mp hmem
  obtain ⟨c, hclause, rfl⟩ := List.mem_map.mp hc
  obtain ⟨lit, hlit, rfl⟩ := List.mem_map.mp hmem
  exact List.idxOf_lt_length_of_mem
    ((CNF.mem_distinctVars).mpr
      (List.mem_map.mpr ⟨lit, List.mem_flatten.mpr ⟨c, hclause, hlit⟩, rfl⟩))

/-- Cross-composition of a list of `CNF ℕ` formulas sharing the same `numVars` into a single
`CNF ℕ` formula with `numVars + ⌈log₂ |l|⌉` variables. -/
private def satCrossCompose (l : List (CNF ℕ)) : CNF ℕ :=
  let v := (l.headD []).numVars
  let t := l.length
  let b := t.size
  let cap := 2 * t + 1
  (l.zipIdx.flatMap fun p =>
      (compactDistinct p.1).map fun c => c ++ satGuardClause v b p.2) ++
    ((List.range cap).filter fun i => decide (t ≤ i) && decide (i < 2 ^ b)).map
      (satGuardClause v b)

private theorem two_pow_size_le_two_mul_add_one (t : ℕ) : 2 ^ t.size ≤ 2 * t + 1 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · decide
  · have hs : 1 ≤ t.size := Nat.size_pos.mpr ht
    have hnot : ¬ (t < 2 ^ (t.size - 1)) := fun h => by
      have := Nat.size_le.mpr h; omega
    have hle : 2 ^ (t.size - 1) ≤ t := Nat.le_of_not_lt hnot
    have heq : 2 ^ t.size = 2 * 2 ^ (t.size - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hs, Nat.pow_succ, Nat.mul_comm]
    omega

private theorem computableInPolyTime_satCrossCompose :
    ComputableInPolyTime satCrossCompose (encList encCNF) encCNF := by
  have hv : ComputableInPolyTime (fun l : List (CNF ℕ) => (l.headD []).numVars)
      (encList encCNF) encUnary :=
    SAT.computableInPolyTime_numVars.comp (headD (encA := encCNF) [])
  have ht : ComputableInPolyTime (fun l : List (CNF ℕ) => l.length)
      (encList encCNF) encUnary :=
    length_list encCNF
  have hb : ComputableInPolyTime (fun l : List (CNF ℕ) => l.length.size)
      (encList encCNF) encUnary :=
    binary_size.comp (unary_to_binary.comp ht)
  have hcap : ComputableInPolyTime (fun l : List (CNF ℕ) => 2 * l.length + 1)
      (encList encCNF) encUnary := by fun_prop
  have h2b : ComputableInPolyTime (fun l : List (CNF ℕ) => 2 ^ l.length.size)
      (encList encCNF) encNat :=
    binary_two_pow.comp hb
  have hguard : ∀ {γ : Type} {encG : γ ↪ List Bool} {fv fb fi : γ → ℕ},
      ComputableInPolyTime fv encG encUnary →
      ComputableInPolyTime fb encG encUnary →
      ComputableInPolyTime fi encG encNat →
      ComputableInPolyTime (fun g => satGuardClause (fv g) (fb g) (fi g))
        encG (encClause encNat) := by
    intro γ encG fv fb fi hfv hfb hfi
    refine mapWithInput (ComputableInPolyTime.range.comp hfb) ?_
    have hj : ComputableInPolyTime (fun q : γ × ℕ => q.2) (encPair encG encUnary) encUnary :=
      snd _ _
    have hvj : ComputableInPolyTime (fun q : γ × ℕ => fv q.1 + q.2)
        (encPair encG encUnary) encNat :=
      unary_to_binary.comp (unary_add' (hfv.comp (fst _ _)) hj)
    have hbit : ComputableInPolyTime (fun q : γ × ℕ => !(encNat (fi q.1)).getD q.2 false)
        (encPair encG encUnary) encBool :=
      bool_not.comp (bitsGetDWithInput (natBits.comp (hfi.comp (fst _ _))) hj false)
    exact hvj.prod hbit
  have hzip := (ComputableInPolyTime.zipIdx encCNF)
  have hpart1 : ComputableInPolyTime
      (fun l : List (CNF ℕ) => l.zipIdx.flatMap fun p =>
        (compactDistinct p.1).map fun c =>
          c ++ satGuardClause (l.headD []).numVars l.length.size p.2)
      (encList encCNF) encCNF := by
    refine flatMapWithInput hzip ?_
    let E1 := encPair (encList encCNF) (encPair encCNF encUnary)
    have hc_list : ComputableInPolyTime
        (fun q : List (CNF ℕ) × (CNF ℕ × ℕ) => compactDistinct q.2.1) E1 encCNF :=
      computableInPolyTime_compactDistinct.comp ((fst _ _).comp (snd _ _))
    refine mapWithInput hc_list ?_
    let E2 := encPair E1 (encClause encNat)
    have hfst1 : ComputableInPolyTime
        (fun r : (List (CNF ℕ) × (CNF ℕ × ℕ)) × Clause ℕ => r.1.1) E2 (encList encCNF) :=
      (fst (encList encCNF) (encPair encCNF encUnary)).comp (fst E1 (encClause encNat))
    have hidx1 : ComputableInPolyTime
        (fun r : (List (CNF ℕ) × (CNF ℕ × ℕ)) × Clause ℕ => r.1.2.2) E2 encNat :=
      unary_to_binary.comp ((snd encCNF encUnary).comp
        ((snd (encList encCNF) (encPair encCNF encUnary)).comp (fst E1 (encClause encNat))))
    have hg1 := hguard (encG := E2) (hv.comp hfst1) (hb.comp hfst1) hidx1
    exact (listAppend (encPair encNat encBool)).comp ((snd E1 (encClause encNat)).prod hg1)
  have hfilt : ComputableInPolyTime
      (fun l : List (CNF ℕ) => (List.range (2 * l.length + 1)).filter fun i =>
        decide (l.length ≤ i) && decide (i < 2 ^ l.length.size))
      (encList encCNF) (encList encUnary) := by
    refine filterWithInput (ComputableInPolyTime.range.comp hcap) ?_
    have hi_un : ComputableInPolyTime (fun q : List (CNF ℕ) × ℕ => q.2)
        (encPair (encList encCNF) encUnary) encUnary := snd _ _
    have ht_q := ht.comp (fst (encList encCNF) encUnary)
    have h2b_q := h2b.comp (fst (encList encCNF) encUnary)
    have h1 : ComputableInPolyTime (fun q : List (CNF ℕ) × ℕ => decide (q.1.length ≤ q.2))
        (encPair (encList encCNF) encUnary) encBool :=
      unary_le' ht_q hi_un
    have h2 : ComputableInPolyTime (fun q : List (CNF ℕ) × ℕ => decide (q.2 < 2 ^ q.1.length.size))
        (encPair (encList encCNF) encUnary) encBool :=
      binary_lt' (unary_to_binary.comp hi_un) h2b_q
    exact bool_and' h1 h2
  have hpart2 : ComputableInPolyTime
      (fun l : List (CNF ℕ) =>
        ((List.range (2 * l.length + 1)).filter fun i =>
          decide (l.length ≤ i) && decide (i < 2 ^ l.length.size)).map
          (satGuardClause (l.headD []).numVars l.length.size))
      (encList encCNF) encCNF := by
    refine mapWithInput hfilt ?_
    exact hguard (hv.comp (fst _ _)) (hb.comp (fst _ _)) (unary_to_binary.comp (snd _ _))
  exact (listAppend (encClause encNat)).comp (hpart1.prod hpart2)

private theorem satCrossCompose_mem_SAT_iff {l : List (CNF ℕ)} (hl : l ≠ [])
    (hkey : ∀ φ ∈ l, ∀ ψ ∈ l, φ.numVars = ψ.numVars) :
    satCrossCompose l ∈ SAT ↔ ∃ φ ∈ l, φ ∈ SAT := by
  set v := (l.headD []).numVars
  set t := l.length
  set b := t.size
  have ht_pos : 0 < t := List.length_pos_iff.mpr hl
  have hhead_mem : l.headD [] ∈ l := by
    obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hl
    exact List.mem_cons_self
  have hv_eq : ∀ φ ∈ l, φ.numVars = v := fun φ hφ => hkey φ hφ _ hhead_mem
  rw [mem_SAT]
  constructor
  · rintro ⟨σ, hσ⟩
    let sel : ℕ := (BitVec.ofBoolListLE ((List.range b).map fun j => σ (v + j))).toNat
    have hsel_lt : sel < 2 ^ b := (BitVec.isLt _).trans_eq (by simp)
    have hsel_bit : ∀ j < b, sel.testBit j = σ (v + j) := by
      intro j hj
      simp only [sel, BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
        Option.map_some, Option.getD_some]
    have hguard_sel : Clause.eval σ (satGuardClause v b sel) = false :=
      eval_satGuardClause_iff.mpr fun j hj => (hsel_bit j hj).symm
    have h_all :
        CNF.eval σ (l.zipIdx.flatMap fun p =>
          (compactDistinct p.1).map fun c => c ++ satGuardClause v b p.2) = true ∧
        CNF.eval σ (((List.range (2 * t + 1)).filter fun i =>
          decide (t ≤ i) && decide (i < 2 ^ b)).map (satGuardClause v b)) = true := by
      rw [satCrossCompose, CNF.eval_append, Bool.and_eq_true] at hσ
      exact hσ
    have hsel_lt_t : sel < t := by
      by_contra hge
      have hge' : t ≤ sel := Nat.le_of_not_lt hge
      have h2b_le : 2 ^ b ≤ 2 * t + 1 := two_pow_size_le_two_mul_add_one t
      have hmem_filt : sel ∈ (List.range (2 * t + 1)).filter
          (fun i => decide (t ≤ i) && decide (i < 2 ^ b)) := by
        simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by omega, hge', hsel_lt⟩
      have hcl_mem : satGuardClause v b sel ∈
          ((List.range (2 * t + 1)).filter
            (fun i => decide (t ≤ i) && decide (i < 2 ^ b))).map (satGuardClause v b) :=
        List.mem_map_of_mem hmem_filt
      have heval_true := (List.all_eq_true.mp h_all.2) _ hcl_mem
      rw [hguard_sel] at heval_true
      exact Bool.false_ne_true heval_true
    let φ := l[sel]
    have hφ_mem : φ ∈ l := List.getElem_mem hsel_lt_t
    refine ⟨φ, hφ_mem, (mem_SAT).mpr ((satisfiable_compactDistinct φ).mp ⟨σ, ?_⟩)⟩
    rw [CNF.eval, List.all_eq_true]
    intro c hc
    have hpair_mem : (φ, sel) ∈ l.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hsel_lt_t)
    have hc_app_mem : c ++ satGuardClause v b sel ∈
        l.zipIdx.flatMap
          (fun p => (compactDistinct p.1).map fun c' => c' ++ satGuardClause v b p.2) :=
      List.mem_flatMap.mpr ⟨(φ, sel), hpair_mem, List.mem_map_of_mem hc⟩
    have heval_app := (List.all_eq_true.mp h_all.1) _ hc_app_mem
    rw [clause_eval_append, hguard_sel, Bool.or_false] at heval_app
    exact heval_app
  · rintro ⟨φ, hφ_mem, hφ_sat⟩
    obtain ⟨i₀, hi₀_lt, rfl⟩ := List.mem_iff_getElem.mp hφ_mem
    obtain ⟨σ₀, hσ₀⟩ := (satisfiable_compactDistinct l[i₀]).mpr ((mem_SAT).mp hφ_sat)
    let σ : ℕ → Bool := fun x => if x < v then σ₀ x else i₀.testBit (x - v)
    refine ⟨σ, ?_⟩
    have hi₀_2b : i₀ < 2 ^ b := hi₀_lt.trans (Nat.lt_size_self t)
    have hguard_ne : ∀ {i : ℕ}, i < 2 ^ b → i ≠ i₀ →
        Clause.eval σ (satGuardClause v b i) = true := by
      intro i hi hne
      by_contra hfalse
      rw [Bool.not_eq_true] at hfalse
      have hbits := eval_satGuardClause_iff.mp hfalse
      apply hne
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases hj : j < b
      · have h1 := hbits j hj
        have h2 : σ (v + j) = i₀.testBit j := by
          dsimp only [σ]
          rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
        exact h1.symm.trans h2
      · have hge : b ≤ j := Nat.le_of_not_lt hj
        rw [Nat.testBit_lt_two_pow (hi.trans_le (Nat.pow_le_pow_right (by omega) hge)),
            Nat.testBit_lt_two_pow (hi₀_2b.trans_le (Nat.pow_le_pow_right (by omega) hge))]
    rw [satCrossCompose, CNF.eval_append]
    simp only [Bool.and_eq_true, CNF.eval, List.all_eq_true, List.mem_flatMap, List.mem_map,
      List.mem_filter, List.mem_range, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨⟨ψ, i⟩, hzip, c, hc, rfl⟩
      obtain ⟨hi_lt, hψ_eq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hzip)
      dsimp only at hi_lt hψ_eq hc ⊢
      rw [← hψ_eq] at hc
      rw [clause_eval_append]
      by_cases hi_eq : i = i₀
      · subst hi_eq
        have hc_eq : Clause.eval σ c = Clause.eval σ₀ c := by
          refine Bool.eq_iff_iff.mpr ?_
          simp only [Clause.eval, List.any_eq_true]
          refine exists_congr fun lit => and_congr_right fun hlit => ?_
          have hx_lt : lit.1 < v := by
            rw [← hv_eq l[i] (List.getElem_mem hi_lt)]
            exact mem_vars_compactDistinct_lt l[i]
              (List.mem_map.mpr ⟨lit, List.mem_flatten.mpr ⟨c, hc, hlit⟩, rfl⟩)
          simp [Literal.eval, σ, hx_lt]
        rw [hc_eq, (List.all_eq_true.mp hσ₀) c hc, Bool.true_or]
      · rw [hguard_ne (hi_lt.trans (Nat.lt_size_self t)) hi_eq, Bool.or_true]
    · rintro _ ⟨i, ⟨_, hti, hi2b⟩, rfl⟩
      exact hguard_ne hi2b (by omega)

private theorem numVars_le_length_encCNF (φ : CNF ℕ) :
    φ.numVars ≤ (encCNF φ).length := by
  rw [← CNF.length_distinctVars]
  have h1 : φ.distinctVars.length ≤ φ.vars.length := by
    rw [← List.toFinset_card_of_nodup (CNF.nodup_distinctVars φ)]
    exact (Finset.card_le_card fun x hx =>
      List.mem_toFinset.mpr ((CNF.mem_distinctVars).mp (List.mem_toFinset.mp hx))).trans
      (List.toFinset_card_le _)
  have h2 : φ.vars.length ≤ (encCNF φ).length := by
    clear h1
    unfold CNF.vars encCNF
    induction φ with
    | nil => simp
    | cons c cs ih =>
      rw [List.flatten_cons, List.map_append, List.length_append, List.length_map,
        encList_cons, List.length_append, length_frame]
      have hc : c.length ≤ (encList (encPair encNat encBool) c).length :=
        length_le_length_encList (encPair encNat encBool) c
      omega
  exact h1.trans h2

private theorem satCrossCompose_numVars_le {n : ℕ} {l : List (CNF ℕ)} (hl : l ≠ [])
    (hkey : ∀ φ ∈ l, ∀ ψ ∈ l, φ.numVars = ψ.numVars)
    (hlen : ∀ φ ∈ l, (encCNF φ).length ≤ n) :
    (satCrossCompose l).numVars ≤ n + Nat.log 2 l.length + 1 := by
  set v := (l.headD []).numVars
  set t := l.length
  set b := t.size
  have ht_pos : 1 ≤ t := List.length_pos_iff.mpr hl
  have hhead_mem : l.headD [] ∈ l := by
    obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hl
    exact List.mem_cons_self
  have hv_le : v ≤ n := (numVars_le_length_encCNF _).trans (hlen _ hhead_mem)
  have hb_le : b ≤ Nat.log 2 t + 1 :=
    Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) t)
  have hvars_lt : ∀ x ∈ (satCrossCompose l).distinctVars, x < v + b := by
    intro x hx
    have hx_vars := (CNF.mem_distinctVars).mp hx
    simp only [CNF.vars, satCrossCompose, List.mem_map, List.mem_flatten, List.mem_append,
      List.mem_flatMap, List.mem_filter, List.mem_range] at hx_vars
    rcases hx_vars with ⟨lit, ⟨c_full, hcf, hlit⟩, rfl⟩
    rcases hcf with ⟨⟨ψ, i⟩, hzip, c, hc, rfl⟩ | ⟨i, _, rfl⟩
    · obtain ⟨hi_lt, hψ_eq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hzip)
      dsimp only at hi_lt hψ_eq hc hlit
      rw [← hψ_eq] at hc
      rcases List.mem_append.mp hlit with hlit_c | hlit_g
      · have hlt := mem_vars_compactDistinct_lt l[i]
          (List.mem_map.mpr ⟨lit, List.mem_flatten.mpr ⟨c, hc, hlit_c⟩, rfl⟩)
        rw [hkey l[i] (List.getElem_mem hi_lt) _ hhead_mem] at hlt
        omega
      · simp only [satGuardClause, List.mem_map, List.mem_range] at hlit_g
        obtain ⟨j, hj, rfl⟩ := hlit_g
        change v + j < v + b
        have hj' : j < b := hj
        omega
    · simp only [satGuardClause, List.mem_map, List.mem_range] at hlit
      obtain ⟨j, hj, rfl⟩ := hlit
      change v + j < v + b
      have hj' : j < b := hj
      omega
  have hcard : (satCrossCompose l).distinctVars.length ≤ v + b := by
    have hnd := CNF.nodup_distinctVars (satCrossCompose l)
    rw [← List.toFinset_card_of_nodup hnd]
    calc (satCrossCompose l).distinctVars.toFinset.card
        ≤ (Finset.range (v + b)).card := Finset.card_le_card fun x hx =>
            Finset.mem_range.mpr (hvars_lt x (List.mem_toFinset.mp hx))
      _ = v + b := Finset.card_range _
  rw [← CNF.length_distinctVars] at *
  omega

/-- **`SAT` OR-cross-composes into `(SAT, CNF.numVars)`**. -/
theorem SAT_orCrossComposes_numVars :
    ORCrossComposes encCNF SAT encCNF CNF.numVars SAT := by
  refine ⟨_, satCrossCompose, fun m => m + 1,
    IsPolyEquivalence.of_key SAT.computableInPolyTime_numVars, by fun_prop,
    computableInPolyTime_satCrossCompose,
    fun l hl hrel => satCrossCompose_mem_SAT_iff hl fun φ hφ ψ hψ =>
      of_decide_eq_true (hrel φ hφ ψ hψ),
    fun n l hl hrel hlen => satCrossCompose_numVars_le hl
      (fun φ hφ ψ hψ => of_decide_eq_true (hrel φ hφ ψ hψ)) hlen⟩

/-! ### : `SetCover` NP-Completeness and Family-Size Kernel Lower Bound -/

private def yesSetCoverInst : SetSystem × ℕ := (⟨[0], [[0]]⟩, 1)

private def noSetCoverInst : SetSystem × ℕ := (⟨[0, 1], [[0], [1]]⟩, 1)

private theorem yesSetCoverInst_mem : yesSetCoverInst ∈ SetCover := by
  refine ⟨{(⟨0, by decide⟩ : Fin yesSetCoverInst.1.sets.length)}, ?_, by decide⟩
  intro u hu
  simp only [yesSetCoverInst, List.mem_singleton] at hu
  subst hu
  exact ⟨⟨0, by decide⟩, Finset.mem_singleton_self _, by decide⟩

private theorem noSetCoverInst_notMem : noSetCoverInst ∉ SetCover := by
  rintro ⟨C, hcov, hcard⟩
  obtain ⟨i₀, hi₀C, h0⟩ := hcov 0 (by decide)
  obtain ⟨i₁, hi₁C, h1⟩ := hcov 1 (by decide)
  have hne : i₀ ≠ i₁ := by
    intro heq
    subst heq
    fin_cases i₀ <;> simp [noSetCoverInst] at h0 h1
  have htwo : 2 ≤ C.card := Finset.one_lt_card.mpr ⟨i₀, hi₀C, i₁, hi₁C, hne⟩
  change C.card ≤ 1 at hcard
  omega

/-- Polynomial parameter transformation from `(SAT, CNF.numVars)` to `(SetCover, sets.length)`:
each variable `x < v` gets two candidate sets `S_{x, true}` and `S_{x, false}` covering choice
element `x`, anchor `v + m`, and the satisfied clause elements `v + c`. -/
private def satToSetCover (φ : CNF ℕ) : SetSystem × ℕ :=
  let ψ := compactDistinct φ
  if ψ.any (fun c => decide (c.isEmpty)) then noSetCoverInst
  else if ψ.isEmpty then yesSetCoverInst
  else
    let v := φ.numVars
    let m := ψ.length
    let ground := List.range (v + m + 1)
    let mkSet (x : ℕ) (pol : Bool) : List ℕ :=
      x :: (v + m) ::
        ((List.range m).filter fun c => decide ((x, pol) ∈ ψ.getD c [])).map (fun c => v + c)
    let sets := (List.range v).flatMap fun x => [mkSet x true, mkSet x false]
    (⟨ground, sets⟩, v)

private theorem computableInPolyTime_satToSetCover :
    ComputableInPolyTime satToSetCover encCNF encSetCover := by
  have hψ := computableInPolyTime_compactDistinct
  have hv := SAT.computableInPolyTime_numVars
  have hm : ComputableInPolyTime (fun φ : CNF ℕ => (compactDistinct φ).length) encCNF encUnary :=
    SAT.computableInPolyTime_length hψ
  have hhasEmpty : ComputableInPolyTime
      (fun φ : CNF ℕ => (compactDistinct φ).any fun c => decide c.isEmpty) encCNF encBool := by
    refine anyWithInput hψ ?_
    have hise : ComputableInPolyTime (fun q : CNF ℕ × Clause ℕ => q.2.isEmpty)
        (encPair encCNF (encClause encNat)) encBool :=
      (listIsEmpty' (encPair encNat encBool)).comp (snd _ _)
    exact hise.of_enc_eq fun q => by congr 1
  have hisEmpty : ComputableInPolyTime (fun φ : CNF ℕ => (compactDistinct φ).isEmpty)
      encCNF encBool :=
    (listIsEmpty' (encClause encNat)).comp hψ
  have hground : ComputableInPolyTime
      (fun φ : CNF ℕ => List.range (φ.numVars + (compactDistinct φ).length + 1))
      encCNF (encList encNat) := by
    have hsum : ComputableInPolyTime
        (fun φ : CNF ℕ => φ.numVars + (compactDistinct φ).length + 1) encCNF encUnary := by
      fun_prop
    exact ((map unary_to_binary).comp (ComputableInPolyTime.range.comp hsum)).of_enc_eq fun φ => by
      simp
  have hmkSet (pol : Bool) : ComputableInPolyTime
      (fun q : CNF ℕ × ℕ =>
        q.2 :: (q.1.numVars + (compactDistinct q.1).length) ::
          ((List.range (compactDistinct q.1).length).filter fun c =>
            decide ((q.2, pol) ∈ (compactDistinct q.1).getD c [])).map
            (fun c => q.1.numVars + c))
      (encPair encCNF encUnary) (encList encNat) := by
    let E := encPair encCNF encUnary
    have hx_bin : ComputableInPolyTime (fun q : CNF ℕ × ℕ => q.2) E encNat :=
      unary_to_binary.comp (snd _ _)
    have hvm_bin : ComputableInPolyTime
        (fun q : CNF ℕ × ℕ => q.1.numVars + (compactDistinct q.1).length) E encNat :=
      unary_to_binary.comp (unary_add' (hv.comp (fst _ _)) (hm.comp (fst _ _)))
    have hfilt : ComputableInPolyTime
        (fun q : CNF ℕ × ℕ => (List.range (compactDistinct q.1).length).filter fun c =>
          decide ((q.2, pol) ∈ (compactDistinct q.1).getD c []))
        E (encList encUnary) := by
      refine filterWithInput (ComputableInPolyTime.range.comp (hm.comp (fst _ _))) ?_
      let E2 := encPair E encUnary
      have hcl_get : ComputableInPolyTime
          (fun r : (CNF ℕ × ℕ) × ℕ => (compactDistinct r.1.1).getD r.2 [])
          E2 (encClause encNat) :=
        listGetDWithInput (hψ.comp ((fst _ _).comp (fst _ _))) (snd _ _) []
      have hlit_r : ComputableInPolyTime
          (fun r : (CNF ℕ × ℕ) × ℕ => (r.1.2, pol)) E2 (encPair encNat encBool) :=
        (hx_bin.comp (fst _ _)).prod (const pol)
      exact decide_mem hcl_get hlit_r
    have htail : ComputableInPolyTime
        (fun q : CNF ℕ × ℕ =>
          ((List.range (compactDistinct q.1).length).filter fun c =>
            decide ((q.2, pol) ∈ (compactDistinct q.1).getD c [])).map
            (fun c => q.1.numVars + c))
        E (encList encNat) :=
      mapWithInput hfilt (unary_to_binary.comp
        (unary_add' (hv.comp ((fst _ _).comp (fst _ _))) (snd _ _)))
    exact (cons encNat).comp (hx_bin.prod ((cons encNat).comp (hvm_bin.prod htail)))
  have hsets : ComputableInPolyTime
      (fun φ : CNF ℕ => (List.range φ.numVars).flatMap fun x =>
        [x :: (φ.numVars + (compactDistinct φ).length) ::
          ((List.range (compactDistinct φ).length).filter fun c =>
            decide ((x, true) ∈ (compactDistinct φ).getD c [])).map (fun c => φ.numVars + c),
         x :: (φ.numVars + (compactDistinct φ).length) ::
          ((List.range (compactDistinct φ).length).filter fun c =>
            decide ((x, false) ∈ (compactDistinct φ).getD c [])).map (fun c => φ.numVars + c)])
      encCNF (encList (encList encNat)) := by
    refine flatMapWithInput (ComputableInPolyTime.range.comp hv) ?_
    exact (cons (encList encNat)).comp ((hmkSet true).prod
      ((cons (encList encNat)).comp ((hmkSet false).prod (const []))))
  have hmain : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        (SetSystem.mk (List.range (φ.numVars + (compactDistinct φ).length + 1))
          ((List.range φ.numVars).flatMap fun x =>
            [x :: (φ.numVars + (compactDistinct φ).length) ::
              ((List.range (compactDistinct φ).length).filter fun c =>
                decide ((x, true) ∈ (compactDistinct φ).getD c [])).map (fun c => φ.numVars + c),
             x :: (φ.numVars + (compactDistinct φ).length) ::
              ((List.range (compactDistinct φ).length).filter fun c =>
                decide ((x, false) ∈ (compactDistinct φ).getD c [])).map (fun c => φ.numVars + c)]),
          φ.numVars))
      encCNF encSetCover :=
    (computableInPolyTime_setSystemMk hground hsets).prod (unary_to_binary.comp hv)
  unfold satToSetCover
  exact ite hhasEmpty (const noSetCoverInst) (ite hisEmpty (const yesSetCoverInst) hmain)

private theorem flatMap_two_length {α β : Type} (l : List α) (f g : α → β) :
    (l.flatMap fun x => [f x, g x]).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, ih]; omega

private theorem flatMap_two_getElem {α β : Type} (l : List α) (f g : α → β)
    (i : ℕ) (hi : i < 2 * l.length) :
    (l.flatMap fun x => [f x, g x])[i]'(by rwa [flatMap_two_length]) =
      if i % 2 = 0 then f (l[i / 2]'(by omega)) else g (l[i / 2]'(by omega)) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rcases i with _ | _ | i'
    · simp [List.flatMap_cons]
    · simp [List.flatMap_cons]
    · simp only [List.length_cons] at hi
      have hi' : i' < 2 * xs.length := by omega
      have hmod : (i' + 2) % 2 = i' % 2 := Nat.add_mod_right i' 2
      have hdiv : (i' + 2) / 2 = i' / 2 + 1 := by omega
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ,
        ih i' hi', hmod, hdiv]

private theorem satToSetCover_mem_iff (φ : CNF ℕ) :
    satToSetCover φ ∈ SetCover ↔ φ ∈ SAT := by
  classical
  dsimp only [satToSetCover]
  set ψ := compactDistinct φ
  by_cases hemp : (ψ.any fun c => decide c.isEmpty) = true
  · rw [ite_eq_left hemp]
    refine ⟨fun h => False.elim (noSetCoverInst_notMem h), fun hsat => ?_⟩
    obtain ⟨σ, hσ⟩ := (satisfiable_compactDistinct φ).mpr ((mem_SAT).mp hsat)
    simp only [List.any_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hemp
    obtain ⟨c, hc, rfl⟩ := hemp
    have hc_true := (List.all_eq_true.mp hσ) [] hc
    simp [Clause.eval] at hc_true
  · rw [ite_eq_right hemp]
    by_cases hnil : ψ.isEmpty = true
    · rw [ite_eq_left hnil]
      have hψ_nil : compactDistinct φ = [] := List.isEmpty_iff.mp hnil
      refine ⟨fun _ => (mem_SAT).mpr ((satisfiable_compactDistinct φ).mp
        ⟨fun _ => false, by rw [hψ_nil]; simp [CNF.eval]⟩), fun _ => yesSetCoverInst_mem⟩
    · rw [ite_eq_right hnil]
      have hψ_ne : ψ ≠ [] := fun h => hnil (List.isEmpty_iff.mpr h)
      have hno_empty : ∀ c ∈ ψ, c ≠ [] := by
        intro c hc rfl
        apply hemp
        simp only [List.any_eq_true, decide_eq_true_eq, List.isEmpty_iff]
        exact ⟨[], hc, rfl⟩
      set v := φ.numVars
      set m := ψ.length
      have hm_pos : 1 ≤ m := List.length_pos_iff.mpr hψ_ne
      have hv_pos : 1 ≤ v := by
        obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil ψ hψ_ne
        obtain ⟨lit, hlit⟩ := List.exists_mem_of_ne_nil c (hno_empty c hc)
        have hlt := mem_vars_compactDistinct_lt φ
          (List.mem_map.mpr ⟨lit, List.mem_flatten.mpr ⟨c, hc, hlit⟩, rfl⟩)
        omega
      let mkSet (x : ℕ) (pol : Bool) : List ℕ :=
        x :: (v + m) ::
          ((List.range m).filter fun c => decide ((x, pol) ∈ ψ.getD c [])).map (fun c => v + c)
      let sets := (List.range v).flatMap fun x => [mkSet x true, mkSet x false]
      have hsets_len : sets.length = 2 * v := by
        dsimp only [sets]
        rw [flatMap_two_length, List.length_range]
      have hsets_get : ∀ (i : Fin sets.length),
          sets[i] = mkSet (i.val / 2) (decide (i.val % 2 = 0)) := by
        intro i
        have hi : i.val < 2 * (List.range v).length := by simpa [hsets_len] using i.isLt
        have h := flatMap_two_getElem (List.range v) (fun x => mkSet x true)
          (fun x => mkSet x false) i.val hi
        change sets[i.val] = _
        dsimp only [sets]
        rw [h]
        split_ifs with hm2 <;> simp [hm2]
      let sys : SetSystem := ⟨List.range (v + m + 1), sets⟩
      have hsys_len : sys.sets.length = 2 * v := hsets_len
      change (sys, v) ∈ SetCover ↔ φ ∈ SAT
      rw [mem_SetCover_iff, mem_SAT, ← satisfiable_compactDistinct]
      constructor
      · rintro ⟨C, hcov, hcard⟩
        have hmem_var : ∀ (x : ℕ) (hx : x < v) (i : Fin sets.length),
            x ∈ sets[i] → i.val / 2 = x := by
          intro x hx i hxi
          rw [hsets_get i] at hxi
          simp only [mkSet, List.mem_cons, List.mem_map, List.mem_filter, List.mem_range] at hxi
          rcases hxi with h1 | h2 | ⟨c, _, h3⟩ <;> omega
        let pairSet (x : ℕ) : Finset (Fin sets.length) :=
          Finset.univ.filter fun i : Fin sets.length => i ∈ C ∧ i.val / 2 = x
        have hpair_pos : ∀ x ∈ Finset.range v, 1 ≤ (pairSet x).card := by
          intro x hx
          have hxv : x < v := Finset.mem_range.mp hx
          obtain ⟨i, hiC, hxi⟩ := hcov x (List.mem_range.mpr (by omega))
          exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiC,
            hmem_var x hxv i hxi⟩⟩
        have hdisj : (Finset.range v : Set ℕ).PairwiseDisjoint pairSet := by
          intro x _ y _ hxy
          refine Finset.disjoint_left.mpr fun i hix hiy => hxy ?_
          exact (Finset.mem_filter.mp hix).2.2.symm.trans (Finset.mem_filter.mp hiy).2.2
        have hsub : (Finset.range v).biUnion pairSet ⊆ C := by
          intro i hi
          obtain ⟨x, _, hix⟩ := Finset.mem_biUnion.mp hi
          exact (Finset.mem_filter.mp hix).2.1
        have hsum_le : ∑ x ∈ Finset.range v, (pairSet x).card ≤ v := by
          rw [← Finset.card_biUnion hdisj]
          exact (Finset.card_le_card hsub).trans hcard
        have hpair_le_one : ∀ x < v, (pairSet x).card ≤ 1 := by
          intro x hxv
          by_contra! hgt
          have hsum_gt : v < ∑ y ∈ Finset.range v, (pairSet y).card := by
            have hmem_x : x ∈ Finset.range v := Finset.mem_range.mpr hxv
            rw [← Finset.add_sum_erase _ _ hmem_x]
            have hrest : v - 1 ≤ ∑ y ∈ (Finset.range v).erase x, (pairSet y).card := by
              calc v - 1 = ((Finset.range v).erase x).card := by
                    rw [Finset.card_erase_of_mem hmem_x, Finset.card_range]
                _ = ∑ _ ∈ (Finset.range v).erase x, 1 := by simp
                _ ≤ ∑ y ∈ (Finset.range v).erase x, (pairSet y).card :=
                    Finset.sum_le_sum fun y hy => hpair_pos y (Finset.mem_of_mem_erase hy)
            omega
          omega
        let σ : ℕ → Bool := fun x =>
          if hxv : x < v then decide ((⟨2 * x, by omega⟩ : Fin sets.length) ∈ C) else false
        refine ⟨σ, ?_⟩
        rw [CNF.eval, List.all_eq_true]
        intro cl hcl
        obtain ⟨c, hc_lt, rfl⟩ := List.mem_iff_getElem.mp hcl
        have hc_lt_m : c < m := hc_lt
        obtain ⟨i, hiC, hcov_c⟩ := hcov (v + c) (List.mem_range.mpr (by omega))
        change (v + c) ∈ sets[i] at hcov_c
        rw [hsets_get i] at hcov_c
        have hi_lt : i.val < 2 * v := by have := i.isLt; omega
        set x := i.val / 2 with hx_def
        have hxv : x < v := by omega
        simp only [mkSet, List.mem_cons, List.mem_map, List.mem_filter, List.mem_range,
          decide_eq_true_eq] at hcov_c
        rcases hcov_c with h1 | h2 | ⟨c', ⟨hc'_lt, hlit_mem⟩, hvc_eq⟩
        · omega
        · omega
        · have hc_eq : c' = c := by omega
          subst hc_eq
          rw [List.getD_eq_getElem _ _ hc_lt] at hlit_mem
          rw [Clause.eval, List.any_eq_true]
          refine ⟨(x, decide (i.val % 2 = 0)), hlit_mem, ?_⟩
          simp only [Literal.eval, σ, dite_eq_left hxv]
          by_cases hm0 : i.val % 2 = 0
          · have hi_eq : i = ⟨2 * x, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [← hi_eq]
            simp [hm0, hiC]
          · have hnot_even : (⟨2 * x, by omega⟩ : Fin sets.length) ∉ C := by
              intro heven
              have hcard2 : 2 ≤ (pairSet x).card := by
                refine Finset.one_lt_card.mpr ⟨⟨2 * x, by omega⟩, ?_, i, ?_, ?_⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heven, by dsimp only; omega⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiC, hx_def.symm⟩
                · intro h; have hval : 2 * x = i.val := congrArg Fin.val h; omega
              have := hpair_le_one x hxv
              omega
            simp [hm0, hnot_even]
      · rintro ⟨σ, hσ⟩
        let pick (x : Fin v) : Fin sets.length :=
          ⟨2 * x.val + if σ x.val then 0 else 1, by
            have := x.isLt; split_ifs <;> omega⟩
        let C : Finset (Fin sets.length) := Finset.univ.image pick
        refine ⟨C, fun u hu => ?_, ?_⟩
        · have hu_lt : u < v + m + 1 := List.mem_range.mp hu
          by_cases huv : u < v
          · refine ⟨pick ⟨u, huv⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
            change u ∈ sets[pick ⟨u, huv⟩]
            rw [hsets_get]
            have hdiv : (pick ⟨u, huv⟩).val / 2 = u := by
              dsimp only [pick]; split_ifs <;> omega
            rw [hdiv]
            exact List.mem_cons_self
          · by_cases hum : u = v + m
            · subst hum
              refine ⟨pick ⟨0, hv_pos⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
              change v + m ∈ sets[pick ⟨0, hv_pos⟩]
              rw [hsets_get]
              exact List.mem_cons_of_mem _ List.mem_cons_self
            · set c := u - v
              have hc_lt : c < m := by omega
              have hu_eq : u = v + c := by omega
              rw [hu_eq]
              have hcl_sat := (List.all_eq_true.mp hσ) ψ[c] (List.getElem_mem hc_lt)
              rw [Clause.eval, List.any_eq_true] at hcl_sat
              obtain ⟨⟨x, pol⟩, hlit_mem, hlit_eval⟩ := hcl_sat
              have hxv : x < v := mem_vars_compactDistinct_lt φ
                (List.mem_map.mpr ⟨(x, pol),
                  List.mem_flatten.mpr ⟨ψ[c], List.getElem_mem hc_lt, hlit_mem⟩, rfl⟩)
              have hpol : pol = σ x := by
                simp only [Literal.eval] at hlit_eval
                cases pol <;> cases hσx : σ x <;> simp_all
              subst hpol
              refine ⟨pick ⟨x, hxv⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
              change v + c ∈ sets[pick ⟨x, hxv⟩]
              rw [hsets_get]
              have hdiv : (pick ⟨x, hxv⟩).val / 2 = x := by
                dsimp only [pick]; split_ifs <;> omega
              have hmod : decide ((pick ⟨x, hxv⟩).val % 2 = 0) = σ x := by
                dsimp only [pick]
                by_cases hσx : σ x = true
                · simp [hσx]
                · have hσf : σ x = false := Bool.eq_false_iff.mpr hσx
                  simp [hσf]
              rw [hdiv, hmod]
              refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
              refine List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨List.mem_range.mpr hc_lt, ?_⟩, rfl⟩
              rw [decide_eq_true_eq, List.getD_eq_getElem _ _ hc_lt]
              exact hlit_mem
        · calc C.card ≤ (Finset.univ : Finset (Fin v)).card := Finset.card_image_le
            _ = v := by simp

private theorem satToSetCover_sets_length_le (φ : CNF ℕ) :
    (satToSetCover φ).1.sets.length ≤ 2 * φ.numVars + 2 := by
  dsimp only [satToSetCover]
  split_ifs
  · simp [noSetCoverInst]
  · simp [yesSetCoverInst]
  · simp only [flatMap_two_length, List.length_range]
    omega

/-- Polynomial parameter transformation from `(SAT, CNF.numVars)` to `(SetCover, sets.length)`. -/
theorem polyParamTransform_SAT_SetCover :
    PolyParamTransform encCNF encSetCover CNF.numVars (fun p => p.1.sets.length) SAT SetCover :=
  ⟨satToSetCover, fun k => 2 * k + 2, computableInPolyTime_satToSetCover, by fun_prop,
    satToSetCover_sets_length_le, fun φ => (satToSetCover_mem_iff φ).symm⟩

/-- **`SetCover` is `NP`-hard.** -/
theorem SetCover_npHard : NPHard encSetCover SetCover :=
  CookLevin.SAT_npHard.trans polyParamTransform_SAT_SetCover.polyTimeReducible

/-- **`SetCover` is `NP`-complete.** -/
theorem SetCover_npComplete : NPComplete encSetCover SetCover :=
  ⟨SetCover_mem_NP, SetCover_npHard⟩

/-- **`SAT` OR-cross-composes into `SetCover` parameterized by family size `sets.length`.** -/
theorem SAT_orCrossComposes_SetCover :
    ORCrossComposes encCNF SAT encSetCover (fun p => p.1.sets.length) SetCover :=
  orCrossComposes_of_polyParamTransform SAT_orCrossComposes_numVars
    polyParamTransform_SAT_SetCover

/-- **OR-cross-composition**: `SetCover` parameterized by family size `sets.length`
admits no polynomial kernel unless `coNP ⊆ NP/poly`. -/
theorem not_hasPolyKernel_SetCover_numSets {δ : Type} {encC : δ ↪ List Bool}
    (hcoNP : ¬ coNP encC ⊆ NPPoly encC) :
    ¬ HasPolyKernel encSetCover (fun p => p.1.sets.length) SetCover :=
  not_hasPolyKernel_of_orCrossComposes CookLevin.SAT_npHard SAT_orCrossComposes_SetCover hcoNP

/-! ### : `para-NP` (`ParaNP`, `ParaNPHard`, `ParaNPComplete`) -/

/-- **Nondeterministic fixed-parameter time**:
a parameterized problem `(A, enc, κ)` belongs to `ParaNP enc κ` when there exist a clock
`t : α → ℕ` computable in FPT time in unary and a finite-state nondeterministic multi-tape Turing
machine deciding `A` within `t` steps.
-/
def ParaNP {α : Type} (enc : α ↪ List Bool) (κ : α → ℕ) : Set (Set α) :=
  {A | ∃ t : α → ℕ, ComputableInFPTTime t enc encUnary κ ∧
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (ntm : MultiTapeNTM k Bool State),
      ntm.DecidesInTime enc A t}

/-- `para-NP`-hardness under FPT reductions (`FPTHard ParaNP`). -/
def ParaNPHard {β : Type} (enc : β ↪ List Bool) (κ : β → ℕ) (B : Set β) : Prop :=
  FPTHard ParaNP enc κ B

/-- `para-NP`-completeness under FPT reductions. -/
def ParaNPComplete {β : Type} (enc : β ↪ List Bool) (κ : β → ℕ) (B : Set β) : Prop :=
  B ∈ ParaNP enc κ ∧ ParaNPHard enc κ B

/-- Every classical `NP` problem belongs to `ParaNP` for every parameterization `κ`. -/
theorem NP_subset_ParaNP {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ} :
    NP enc ⊆ ParaNP enc κ := by
  intro A hA
  obtain ⟨t₀, ht₀, k, State, hfin, ntm, hdec⟩ := mem_NP_iff_decidableInPolyTime.mp hA
  obtain ⟨c, d, hle⟩ := ht₀.exists_le
  have ht_poly : ComputableInPolyTime (fun a : α => c * ((enc a).length + 1) ^ d) enc encUnary := by
    have hL := ComputableInPolyTime.encoding_length enc
    fun_prop
  exact ⟨fun a => c * ((enc a).length + 1) ^ d, ht_poly.computableInFPTTime κ,
    k, State, hfin, ntm, hdec.mono hle⟩

/-- Every `ParaNP` problem FPT-reduces to `SAT` with constant target parameter `0` via the
Cook–Levin tableau unrolled to its FPT-computable clock. -/
theorem fptReducible_SAT_of_mem_ParaNP {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ} {A : Set α}
    (hA : A ∈ ParaNP enc κ) :
    FPTReducible enc encCNF κ (fun _ => 0) A SAT := by
  classical
  obtain ⟨t, ht_fpt, k, State, hfin, ntm, hdec⟩ := hA
  let V : α × List Bool → Bool := ntm.checkChoices enc
  have hV_poly : ComputableInPolyTime V (encPair enc encBits) encBool :=
    ntm.computableInPolyTime_checkChoices
  obtain ⟨tV, _, htV, -, kV, StateV, hfinV, tmV, htmV⟩ := hV_poly
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp htV
  have := Fintype.ofFinite StateV
  let M : ℕ := Nat.card (Turing.Action k Bool State)
  let mkParams : α × ℕ → List Bool × ℕ × ℕ := fun p =>
    (frame (enc p.1), M * p.2, c * (2 * (enc p.1).length + 1 + M * p.2 + 1) ^ d)
  let post : α × ℕ → CNF ℕ := fun p =>
    (CookLevin.tableau tmV (mkParams p).1 (mkParams p).2.1 (mkParams p).2.2).relabel
      CookLevin.Var.index
  let red : α → CNF ℕ := fun a => post (a, t a)
  have hpair_fpt : ComputableInFPTTime (fun a : α => (a, t a)) enc (encPair enc encUnary) κ := by
    obtain ⟨F₁, c₁, ht_ts⟩ := ht_fpt
    have htO : ComputableInO t enc encUnary
        (fun a => F₁ (κ a) * ((enc a).length + 1) ^ c₁)
        (fun a => F₁ (κ a) * ((enc a).length + 1) ^ c₁) :=
      .of_bounds ht_ts 1 (fun _ => by omega) (fun _ => by omega) fun a =>
        (ht_ts.length_le a).trans (by omega)
    have hidO : ComputableInO (fun a : α => a) enc enc
        (fun a => (enc a).length) (fun a => (enc a).length) :=
      ComputableInO.of_eq fun _ => rfl
    have hbound (a : α) :
        (enc a).length + F₁ (κ a) * ((enc a).length + 1) ^ c₁ ≤
          (F₁ (κ a) + 1) * ((enc a).length + 1) ^ (c₁ + 1) := by
      have h1 : (enc a).length ≤ ((enc a).length + 1) ^ (c₁ + 1) :=
        (Nat.le_succ _).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)
      have h2 : ((enc a).length + 1) ^ c₁ ≤ ((enc a).length + 1) ^ (c₁ + 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)
      have h3 := Nat.mul_le_mul_left (F₁ (κ a)) h2
      rw [Nat.add_mul, Nat.one_mul]
      omega
    exact ComputableInO.computableInFPTTime (F := fun m => F₁ m + 1) (c := c₁ + 1)
      ((hidO.prod htO).mono_le hbound hbound)
  have hmkParams : ComputableInPolyTime mkParams (encPair enc encUnary)
      (encPair encBits (encPair encUnary encUnary)) := by
    have hfr : ComputableInPolyTime (fun p : α × ℕ => frame (enc p.1))
        (encPair enc encUnary) encBits :=
      (ComputableInPolyTime.bitsFrame enc).comp (fst enc encUnary)
    have hlen : ComputableInPolyTime (fun p : α × ℕ => (enc p.1).length)
        (encPair enc encUnary) encUnary :=
      (ComputableInPolyTime.encoding_length enc).comp (fst enc encUnary)
    have hn : ComputableInPolyTime (fun p : α × ℕ => p.2)
        (encPair enc encUnary) encUnary := snd enc encUnary
    have hL : ComputableInPolyTime (fun p : α × ℕ => M * p.2)
        (encPair enc encUnary) encUnary :=
      unary_mul' (const M) hn
    have hbase : ComputableInPolyTime
        (fun p : α × ℕ => 2 * (enc p.1).length + 1 + M * p.2 + 1)
        (encPair enc encUnary) encUnary :=
      unary_add' (unary_add' (unary_add' (unary_mul' (const 2) hlen) (const 1)) hL) (const 1)
    have hT : ComputableInPolyTime
        (fun p : α × ℕ => c * (2 * (enc p.1).length + 1 + M * p.2 + 1) ^ d)
        (encPair enc encUnary) encUnary :=
      unary_mul' (const c) ((unary_pow d).comp hbase)
    exact hfr.prod (hL.prod hT)
  have hpost : ComputableInPolyTime post (encPair enc encUnary) encCNF :=
    CookLevin.computableInPolyTime_relabel.comp
      ((CookLevin.computableInPolyTime_tableau tmV).comp hmkParams)
  have hred_fpt : ComputableInFPTTime red enc encCNF κ :=
    (hpost.computableInFPTTime (fun _ => 0)).comp hpair_fpt (h := fun _ => 0) (fun _ => le_rfl)
  refine ⟨red, ⟨hred_fpt, fun _ => 0, fun _ => le_rfl⟩, fun a => ?_⟩
  rw [mem_SAT]
  dsimp only [red, post, mkParams]
  rw [CNF.satisfiable_relabel CookLevin.Var.index_injective, CookLevin.tableau_satisfiable_iff,
    hdec.mem_iff_exists_checkChoices (a := a) (L := M * t a) le_rfl]
  refine exists_congr fun w => and_congr_right fun hw => ?_
  have hlen : (encPair enc encBits (a, w)).length = 2 * (enc a).length + 1 + M * t a := by
    rw [length_encPair, encBits_apply, hw]
  obtain ⟨hhalt, hout⟩ := (htmV (a, w)).runFrom_of_le (hcd (encPair enc encBits (a, w)).length)
  rw [hlen, encPair_apply, encBits_apply] at hhalt hout
  rw [hhalt, hout]
  dsimp only [V]
  simp

/-- `SAT` with constant parameter `0` is `para-NP`-hard. -/
theorem paraNPHard_SAT_zero : ParaNPHard encCNF (fun _ => 0) SAT :=
  fun _ _ _ _ hA => fptReducible_SAT_of_mem_ParaNP hA

/-- `SAT` with constant parameter `0` is `para-NP`-complete. -/
theorem paraNPComplete_SAT_zero : ParaNPComplete encCNF (fun _ => 0) SAT :=
  ⟨NP_subset_ParaNP CookLevin.SAT_npComplete.1, paraNPHard_SAT_zero⟩

/-- **Constant-slice `NP`-hardness implies `para-NP`-hardness**:
if an `NP`-hard problem `X` reduces in polynomial time to `B` with output parameter bounded by a
constant `c`, then `(B, κB)` is `para-NP`-hard.
-/
theorem paraNPHard_of_slice_npHard {χ β : Type}
    {encX : χ ↪ List Bool} {X : Set χ}
    {encB : β ↪ List Bool} {κB : β → ℕ} {B : Set β}
    {f : χ → β} {c : ℕ}
    (hX : NPHard encX X)
    (hf : ComputableInPolyTime f encX encB)
    (hκ : ∀ x, κB (f x) ≤ c)
    (hmem : ∀ x, x ∈ X ↔ f x ∈ B) :
    ParaNPHard encB κB B := by
  obtain ⟨g, hg, hg_mem⟩ := hX encCNF SAT CookLevin.SAT_npComplete.1
  have hSAT_X : FPTReducible encCNF encX (fun _ => 0) (fun _ => 0) SAT X :=
    FPTReducible.of_computableInPolyTime hg (h := fun _ => 0) (fun _ => le_rfl) hg_mem
  have hX_B : FPTReducible encX encB (fun _ => 0) κB X B :=
    FPTReducible.of_computableInPolyTime hf (h := fun _ => c) hκ hmem
  exact paraNPHard_SAT_zero.trans (hSAT_X.trans hX_B)

/-- **Constant-slice `NP`-hardness implies `para-NP`-completeness** for problems in `NP`. -/
theorem paraNPComplete_of_slice_npHard {χ β : Type}
    {encX : χ ↪ List Bool} {X : Set χ}
    {encB : β ↪ List Bool} {κB : β → ℕ} {B : Set β}
    {f : χ → β} {c : ℕ}
    (hB_NP : B ∈ NP encB)
    (hX : NPHard encX X)
    (hf : ComputableInPolyTime f encX encB)
    (hκ : ∀ x, κB (f x) ≤ c)
    (hmem : ∀ x, x ∈ X ↔ f x ∈ B) :
    ParaNPComplete encB κB B :=
  ⟨NP_subset_ParaNP hB_NP, paraNPHard_of_slice_npHard hX hf hκ hmem⟩

/-- If a `para-NP`-hard problem lies in `XP`, then `NP ⊆ P` for every encoding. -/
theorem ParaNPHard.NP_subset_P {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {κB : β → ℕ} {B : Set β}
    (hB : ParaNPHard encB κB B) (hXP : B ∈ XP encB κB) :
    NP encA ⊆ P encA := by
  intro A hA
  have hPara : A ∈ ParaNP encA (fun _ => 0) := NP_subset_ParaNP hA
  have hRed : FPTReducible encA encB (fun _ => 0) κB A B := hB encA (fun _ => 0) A hPara
  have hAXP : A ∈ XP encA (fun _ => 0) := hRed.mem_XP hXP
  rwa [XP_eq_P_of_le (K := 0) (fun _ => le_rfl)] at hAXP

/-- No `para-NP`-hard problem belongs to `XP` unless `P = NP`. -/
theorem ParaNPHard.not_mem_XP {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {κB : β → ℕ} {B : Set β}
    (hB : ParaNPHard encB κB B) (hPNP : ¬ NP encA ⊆ P encA) :
    B ∉ XP encB κB :=
  fun hXP => hPNP (hB.NP_subset_P hXP)

end CslibFrontier.Complexity
