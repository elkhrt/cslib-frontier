module

public import CslibFrontier.Computability.Complexity.Problems.PCSP.Basic
public import CslibFrontier.Computability.Complexity.Problems.PCSP.ComponentRep
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.PolyTime.CSP.ToCNF
import CslibFrontier.Computability.PCP.Approximation.LabelCover.SmallSoundness
import CslibFrontier.Computability.PolyTime.CSP.Vars
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Chain-of-Minors NP-Hardness Criterion for Promise CSPs

Unconditional proof under standard Lean axioms of the chain-of-minors NP-hardness criterion for
finite-template Promise Constraint Satisfaction Problems: if a finite PCSP template `(A, B)` admits
bounded-size coordinate selections `I(f) ⊆ [ar(f)]` (`|I(f)| ≤ k`) such that every chain of minors
of length `l` has indices `i < j` with `I(f_i) ∩ π_{i,j}⁻¹(I(f_j)) ≠ ∅`, then `PCSP(A, B)` is
NP-hard.

## Main results

* `CslibFrontier.Complexity.PCSP.pcsp_npHard_of_minorChain`: polynomial-time reduction from Gap
  Label Cover with arbitrarily small soundness (`Cslib.Complexity.exists_GapLabelCover_npHard`) to
  `pcspProblem T` via the layered long-code / equality-contraction construction, followed by finite
  pigeonhole decoding.
-/

public section

namespace CslibFrontier.Complexity.PCSP

open Cslib.Complexity Cslib.Logic.PL Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM Finset

/-! ### Reduction Construction and Polynomial-Time Certificate -/

/-- Maximum vertex index plus one appearing in `g.edges`, floored at `1`. -/
private def vertexBound {β γ : Type} (g : Graph (β → γ)) : ℕ :=
  max 1 (g.edges.foldl (fun acc e ↦ max acc (max e.src e.dst + 1)) 0)

private lemma one_le_vertexBound {β γ : Type} (g : Graph (β → γ)) : 1 ≤ vertexBound g :=
  le_max_left _ _

private lemma foldl_max_ge {β γ : Type} (es : List (Edge (β → γ))) (acc : ℕ) :
    acc ≤ es.foldl (fun a e ↦ max a (max e.src e.dst + 1)) acc := by
  induction es generalizing acc with
  | nil => exact le_rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    exact (le_max_left _ _).trans (ih _)

private lemma mem_edges_lt_vertexBound {β γ : Type} {g : Graph (β → γ)} {e : Edge (β → γ)}
    (he : e ∈ g.edges) :
    e.src < vertexBound g ∧ e.dst < vertexBound g := by
  suffices h : max e.src e.dst + 1 ≤
      g.edges.foldl (fun a d ↦ max a (max d.src d.dst + 1)) 0 by
    have hle : max e.src e.dst + 1 ≤ vertexBound g := h.trans (le_max_right _ _)
    omega
  have hgen : ∀ (es : List (Edge (β → γ))) (acc : ℕ), e ∈ es →
      max e.src e.dst + 1 ≤ es.foldl (fun a d ↦ max a (max d.src d.dst + 1)) acc := by
    intro es
    induction es with
    | nil => intro _ h; simp at h
    | cons d ds ih =>
      intro acc h
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact (le_max_right _ _).trans (foldl_max_ge ds _)
      · exact ih _ hmem
  exact hgen g.edges 0 he

private lemma edge_endpoints_lt_encoding {β γ : Type} [Fintype β] (encG : γ ↪ List Bool)
    (e : Edge (β → γ)) :
    max e.src e.dst + 1 ≤ (Edge.encoding (encPi encG) e).length := by
  have h1 : (Edge.encoding (encPi encG) e).length =
      2 * (encUnary e.src).length + 1 +
        (2 * (encUnary e.dst).length + 1 + (encPi encG e.constraint).length) := by
    change (encPair encUnary (encPair encUnary (encPi encG))
      (e.src, e.dst, e.constraint)).length = _
    rw [length_encPair, length_encPair]
  simp only [encUnary_apply, List.length_replicate] at h1
  omega

private theorem isPolyTime_vertexBound {β γ : Type} [Fintype β] (encG : γ ↪ List Bool) :
    ComputableInPolyTime (vertexBound (β := β) (γ := γ))
      (Graph.encoding (encPi encG)) encUnary := by
  let encE := Edge.encoding (encPi (Index := β) encG)
  let encIn := Graph.encoding (encPi (Index := β) encG)
  have hstep : ComputableInPolyTime
      (fun p : ℕ × Edge (β → γ) ↦ max p.1 (max p.2.src p.2.dst + 1))
      (encPair encUnary encE) encUnary := by
    have hacc : ComputableInPolyTime (fun p : ℕ × Edge (β → γ) ↦ p.1)
        (encPair encUnary encE) encUnary :=
      ComputableInPolyTime.fst _ _
    have hsrc := Edge.isPolyTime_src (ComputableInPolyTime.snd encUnary encE)
    have hdst := Edge.isPolyTime_dst (ComputableInPolyTime.snd encUnary encE)
    have hmax1 := ComputableInPolyTime.unary_max.comp (hsrc.prod hdst)
    have hsucc := ComputableInPolyTime.unary_succ.comp hmax1
    exact ComputableInPolyTime.unary_max.comp (hacc.prod hsucc)
  have hinit0 : ComputableInPolyTime (fun _ : Graph (β → γ) ↦ 0) encIn encUnary :=
    ComputableInPolyTime.const 0
  have hfold := ComputableInPolyTime.foldl_spec
    (Graph.isPolyTime_edges (ComputableInPolyTime.id' (encIn := encIn)))
    hinit0 hstep
    (fun g _ acc ↦ acc ≤ (encIn g).length)
    (fun _ ↦ Nat.zero_le _)
    (fun g _ acc e hpre hacc ↦ by
      have he : e ∈ g.edges := hpre.subset (by simp)
      have h1 := edge_endpoints_lt_encoding encG e
      have h2 : (Edge.encoding (encPi encG) e).length ≤
          (g.edges.map fun d ↦ (Edge.encoding (encPi encG) d).length).sum :=
        List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem he)
      have h3 := h2.trans
        (sum_length_le_length_encList (enc := Edge.encoding (encPi (Index := β) encG)) g.edges)
      have h4 : (encIn g).length =
          2 * (encUnary g.vertices).length + 1 +
            (encList (Edge.encoding (encPi encG)) g.edges).length := by
        change (encPair encUnary (encList (Edge.encoding (encPi encG)))
          (g.vertices, g.edges)).length = _
        exact length_encPair (g.vertices, g.edges)
      exact max_le hacc (h1.trans (h3.trans (by omega))))
    PolyBounded.self
    (fun g _ acc _ hacc ↦ by simpa [encUnary_apply] using hacc)
  exact ComputableInPolyTime.unary_max.comp ((ComputableInPolyTime.const 1).prod hfold.1)

/-- Long-code block type at layer `r`. -/
private abbrev Block (A β γ : Type) (m : ℕ) (r : Fin (m + 1)) : Type :=
  LayerLabel β γ m r → A

private noncomputable local instance instFintypeIte {p : Prop} [Decidable p] {α₁ α₂ : Type}
    [Fintype α₁] [Fintype α₂] : Fintype (if p then α₁ else α₂) := by
  split_ifs <;> assumption

private noncomputable local instance instFintypeBlock {A β γ : Type}
    [Fintype A] [Fintype β] [Fintype γ] {m : ℕ} {r : Fin (m + 1)} :
    Fintype (Block A β γ m r) := by
  classical
  exact Pi.instFintype

/-- Block stride `C`: strictly larger than `|Block A β γ m r|` for every layer `r`. -/
private noncomputable def blockStride (A β γ : Type) [Fintype A] [Fintype β] [Fintype γ]
    (m : ℕ) : ℕ :=
  (Finset.univ.sup fun r : Fin (m + 1) ↦ Fintype.card (Block A β γ m r)) + 1

private lemma card_block_lt_stride {A β γ : Type} [Fintype A] [Fintype β] [Fintype γ]
    (m : ℕ) (r : Fin (m + 1)) :
    Fintype.card (Block A β γ m r) < blockStride A β γ m := by
  have hle : Fintype.card (Block A β γ m r) ≤
      Finset.univ.sup fun s : Fin (m + 1) ↦ Fintype.card (Block A β γ m s) :=
    Finset.le_sup (f := fun s : Fin (m + 1) ↦ Fintype.card (Block A β γ m s)) (Finset.mem_univ r)
  simp only [blockStride]; omega

/-- Fixed rank of a long-code function `α : Block A β γ m r` inside `[0, blockStride)`. -/
private noncomputable def blockRank {A β γ : Type} [Fintype A] [Fintype β] [Fintype γ]
    {m : ℕ} (r : Fin (m + 1)) (α : Block A β γ m r) : ℕ :=
  (Fintype.equivFin (Block A β γ m r) α).1

private lemma blockRank_lt {A β γ : Type} [Fintype A] [Fintype β] [Fintype γ]
    {m : ℕ} (r : Fin (m + 1)) (α : Block A β γ m r) :
    blockRank r α < blockStride A β γ m :=
  lt_trans (Fintype.equivFin (Block A β γ m r) α).2 (card_block_lt_stride m r)

/-- Total number of long-code variable slots before equality contraction. -/
private noncomputable def totalSlots (A β γ : Type) [Fintype A] [Fintype β] [Fintype γ]
    (m N : ℕ) : ℕ :=
  (m + 1) * N ^ m * blockStride A β γ m

/-- Slot index for layer `r`, base-`N` vertex-tuple code `code`, and block entry `α`. -/
private noncomputable def slotIdx {A β γ : Type} [Fintype A] [Fintype β] [Fintype γ]
    {m : ℕ} (N : ℕ) (r : Fin (m + 1)) (code : ℕ) (α : Block A β γ m r) : ℕ :=
  (r.1 * N ^ m + code) * blockStride A β γ m + blockRank r α

private lemma slotIdx_lt_totalSlots {A β γ : Type} [Fintype A] [Fintype β] [Fintype γ]
    {m N : ℕ} (r : Fin (m + 1)) {code : ℕ} (hcode : code < N ^ m) (α : Block A β γ m r) :
    slotIdx N r code α < totalSlots A β γ m N := by
  simp only [slotIdx, totalSlots]
  have hbr := blockRank_lt r α
  have hr : r.1 + 1 ≤ m + 1 := r.2
  have h1 : r.1 * N ^ m + code + 1 ≤ (m + 1) * N ^ m := by
    calc r.1 * N ^ m + code + 1 ≤ r.1 * N ^ m + N ^ m := by omega
      _ = (r.1 + 1) * N ^ m := by ring
      _ ≤ (m + 1) * N ^ m := Nat.mul_le_mul_right _ hr
  nlinarith

/-- List of all equality edges between adjacent layers induced by `g`. -/
private noncomputable def buildEqEdges (A : Type) [Fintype A] {β γ : Type} [Fintype β] [Fintype γ]
    (m : ℕ) (g : Graph (β → γ)) : List (ℕ × ℕ) :=
  let N := vertexBound g
  (List.finRange m).flatMap fun r ↦
    let blocks := (Finset.univ : Finset (Block A β γ m r.succ)).toList
    (List.range (N ^ r.1)).flatMap fun c₁ ↦
      (List.range (N ^ (m - 1 - r.1))).flatMap fun c₂ ↦
        g.edges.flatMap fun e ↦
          blocks.map fun α ↦
            (slotIdx N r.castSucc (c₁ + N ^ r.1 * (e.src + N * c₂))
                (fun σ ↦ α (stepProj r e.constraint σ)),
             slotIdx N r.succ (c₁ + N ^ r.1 * (e.dst + N * c₂)) α)

/-- Polynomial-time certificate for `buildEqEdges`. -/
private theorem isPolyTime_buildEqEdges (A : Type) [Fintype A] {β γ : Type} [Fintype β] [Fintype γ]
    (encG : γ ↪ List Bool) (m : ℕ) :
    ComputableInPolyTime (buildEqEdges (β := β) (γ := γ) A m)
      (Graph.encoding (encPi encG)) (encList (encPair encUnary encUnary)) := by
  let encGph := Graph.encoding (encPi (Index := β) encG)
  have hN : ComputableInPolyTime (vertexBound (β := β) (γ := γ)) encGph encUnary :=
    isPolyTime_vertexBound encG
  refine ComputableInPolyTime.flatMapConst (List.finRange m) fun r _ ↦ ?_
  have hR1 : ComputableInPolyTime (fun g : Graph (β → γ) ↦ List.range (vertexBound g ^ r.1))
      encGph (encList encUnary) :=
    ComputableInPolyTime.range.comp ((ComputableInPolyTime.unary_pow r.1).comp hN)
  refine ComputableInPolyTime.flatMapWithInput hR1 ?_
  let enc1 := encPair encGph encUnary
  have hN1 : ComputableInPolyTime (fun p : Graph (β → γ) × ℕ ↦ vertexBound p.1) enc1 encUnary :=
    hN.comp (ComputableInPolyTime.fst encGph encUnary)
  have hR2 : ComputableInPolyTime
      (fun p : Graph (β → γ) × ℕ ↦ List.range (vertexBound p.1 ^ (m - 1 - r.1)))
      enc1 (encList encUnary) :=
    ComputableInPolyTime.range.comp ((ComputableInPolyTime.unary_pow (m - 1 - r.1)).comp hN1)
  refine ComputableInPolyTime.flatMapWithInput hR2 ?_
  let encE := Edge.encoding (encPi (Index := β) encG)
  let enc2 := encPair enc1 encUnary
  have hedges : ComputableInPolyTime
      (fun q : (Graph (β → γ) × ℕ) × ℕ ↦ q.1.1.edges) enc2
      (encList encE) :=
    Graph.isPolyTime_edges ((ComputableInPolyTime.fst enc1 encUnary).fst')
  refine ComputableInPolyTime.flatMapWithInput hedges ?_
  let enc3 := encPair enc2 encE
  refine ComputableInPolyTime.mapConst (Finset.univ : Finset (Block A β γ m r.succ)).toList
    fun α _ ↦ ?_
  have hG3 : ComputableInPolyTime
      (fun w : ((Graph (β → γ) × ℕ) × ℕ) × Edge (β → γ) ↦ w.1.1.1) enc3 encGph :=
    ((ComputableInPolyTime.fst enc2 encE).fst').fst'
  have hN3 := hN.comp hG3
  have hc1 : ComputableInPolyTime
      (fun w : ((Graph (β → γ) × ℕ) × ℕ) × Edge (β → γ) ↦ w.1.1.2) enc3 encUnary :=
    ((ComputableInPolyTime.fst enc2 encE).fst').snd'
  have hc2 : ComputableInPolyTime
      (fun w : ((Graph (β → γ) × ℕ) × ℕ) × Edge (β → γ) ↦ w.1.2) enc3 encUnary :=
    (ComputableInPolyTime.fst enc2 encE).snd'
  have hE3 := ComputableInPolyTime.snd enc2 encE
  have hsrc := Edge.isPolyTime_src hE3
  have hdst := Edge.isPolyTime_dst hE3
  have hcon := Edge.isPolyTime_constraint hE3
  have hNm := (ComputableInPolyTime.unary_pow m).comp hN3
  have hNr := (ComputableInPolyTime.unary_pow r.1).comp hN3
  have hrankL : ComputableInPolyTime
      (fun w : ((Graph (β → γ) × ℕ) × ℕ) × Edge (β → γ) ↦
        blockRank r.castSucc (fun σ ↦ α (stepProj r w.2.constraint σ))) enc3 encUnary :=
    (ComputableInPolyTime.of_finite (encIn := encPi encG) (encOut := encUnary)
      fun π : β → γ ↦ blockRank r.castSucc (fun σ ↦ α (stepProj r π σ))).comp hcon
  have hcodeL := ComputableInPolyTime.unary_add' hc1
    (ComputableInPolyTime.unary_mul' hNr
      (ComputableInPolyTime.unary_add' hsrc (ComputableInPolyTime.unary_mul' hN3 hc2)))
  have hcodeR := ComputableInPolyTime.unary_add' hc1
    (ComputableInPolyTime.unary_mul' hNr
      (ComputableInPolyTime.unary_add' hdst (ComputableInPolyTime.unary_mul' hN3 hc2)))
  have hL := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const r.castSucc.1) hNm) hcodeL)
      (ComputableInPolyTime.const (blockStride A β γ m)))
    hrankL
  have hR := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const r.succ.1) hNm) hcodeR)
      (ComputableInPolyTime.const (blockStride A β γ m)))
    (ComputableInPolyTime.const (blockRank r.succ α))
  exact hL.prod hR

/-- Fixed finite list of all valid constraint matrices for relation `R` at layer `r`. -/
private noncomputable def validMatrices {Rel : Type} {arity : Rel → ℕ} {A B : Type}
    [Fintype A] {β γ : Type} [Fintype β] [Fintype γ]
    (T : PCSPTemplate Rel arity A B) (m : ℕ) (r : Fin (m + 1)) (R : Rel) :
    List (Fin (arity R) → Block A β γ m r) := by
  classical
  exact (Finset.univ.filter fun M : Fin (arity R) → Block A β γ m r ↦
    ∀ σ : LayerLabel β γ m r, (fun i ↦ M i σ) ∈ T.left.rel R).toList

/-- The layered long-code reduction from `Graph (β → γ)` to `CSP Rel ℕ` (with `m = l - 1`). -/
private noncomputable def reduceLabelCover {Rel : Type} [Finite Rel] {arity : Rel → ℕ}
    {A B : Type} [Fintype A] {β γ : Type} [Fintype β] [Fintype γ]
    (T : PCSPTemplate Rel arity A B) (m : ℕ) (g : Graph (β → γ)) : CSP Rel ℕ := by
  classical
  let _ : Fintype Rel := Fintype.ofFinite Rel
  exact
    if g.edges.isEmpty then []
    else
      let N := vertexBound g
      let K := totalSlots A β γ m N
      let rep := componentRep K (buildEqEdges A m g)
      (List.finRange (m + 1)).flatMap fun r ↦
        (List.range (N ^ m)).flatMap fun code ↦
          (Finset.univ : Finset Rel).toList.flatMap fun R ↦
            (validMatrices (β := β) (γ := γ) T m r R).map fun M ↦
              ⟨R, (List.finRange (arity R)).map fun i ↦ rep.getD (slotIdx N r code (M i)) 0⟩

/-- Polynomial-time certificate for `reduceLabelCover` (unary variables). -/
private theorem isPolyTime_reduceLabelCover_unary {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) {arity : Rel → ℕ} {A B : Type} [Fintype A]
    {β γ : Type} [Fintype β] [Fintype γ] (T : PCSPTemplate Rel arity A B)
    (encG : γ ↪ List Bool) (m : ℕ) :
    ComputableInPolyTime (reduceLabelCover (β := β) (γ := γ) T m)
      (Graph.encoding (encPi encG)) (encCSP encRel encUnary) := by
  classical
  let _ : Fintype Rel := Fintype.ofFinite Rel
  let encGph := Graph.encoding (encPi (Index := β) encG)
  have hN : ComputableInPolyTime (vertexBound (β := β) (γ := γ)) encGph encUnary :=
    isPolyTime_vertexBound encG
  have hNm : ComputableInPolyTime (fun g : Graph (β → γ) ↦ vertexBound g ^ m) encGph encUnary :=
    (ComputableInPolyTime.unary_pow m).comp hN
  have hK : ComputableInPolyTime (fun g : Graph (β → γ) ↦ totalSlots A β γ m (vertexBound g))
      encGph encUnary :=
    ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (m + 1)) hNm)
      (ComputableInPolyTime.const (blockStride A β γ m))
  have hrep : ComputableInPolyTime
      (fun g : Graph (β → γ) ↦
        componentRep (totalSlots A β γ m (vertexBound g)) (buildEqEdges A m g))
      encGph (encList encUnary) :=
    isPolyTime_componentRep hK (isPolyTime_buildEqEdges A encG m)
  have hpair := hNm.prod hrep
  let encPar := encPair encUnary (encList encUnary)
  have hmain : ComputableInPolyTime
      (fun p : ℕ × List ℕ ↦
        (List.finRange (m + 1)).flatMap fun r ↦
          (List.range p.1).flatMap fun code ↦
            (Finset.univ : Finset Rel).toList.flatMap fun R ↦
              (validMatrices (β := β) (γ := γ) T m r R).map fun M ↦
                (⟨R, (List.finRange (arity R)).map fun i ↦
                  p.2.getD ((r.1 * p.1 + code) * blockStride A β γ m + blockRank r (M i)) 0⟩ :
                  Constraint Rel ℕ))
      encPar (encCSP encRel encUnary) := by
    refine ComputableInPolyTime.flatMapConst (List.finRange (m + 1)) fun r _ ↦ ?_
    have hrange : ComputableInPolyTime (fun p : ℕ × List ℕ ↦ List.range p.1)
        encPar (encList encUnary) :=
      ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary (encList encUnary))
    refine ComputableInPolyTime.flatMapWithInput hrange ?_
    let encQ := encPair encPar encUnary
    have hP1 : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ ↦ q.1.1) encQ encUnary :=
      (ComputableInPolyTime.fst encPar encUnary).fst'
    have hRepQ : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ ↦ q.1.2) encQ (encList encUnary) :=
      (ComputableInPolyTime.fst encPar encUnary).snd'
    have hCodeQ : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ ↦ q.2) encQ encUnary :=
      ComputableInPolyTime.snd encPar encUnary
    refine ComputableInPolyTime.flatMapConst (Finset.univ : Finset Rel).toList fun R _ ↦ ?_
    refine ComputableInPolyTime.mapConst (validMatrices (β := β) (γ := γ) T m r R) fun M _ ↦ ?_
    refine encConstraint_mk_polyTime (ComputableInPolyTime.const R) ?_
    refine ComputableInPolyTime.mapConst (List.finRange (arity R)) fun i _ ↦ ?_
    have hidx := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const r.1) hP1) hCodeQ)
        (ComputableInPolyTime.const (blockStride A β γ m)))
      (ComputableInPolyTime.const (blockRank r (M i)))
    exact ComputableInPolyTime.listGetDWithInput hRepQ hidx 0
  have hempty : ComputableInPolyTime (fun g : Graph (β → γ) ↦ g.edges.isEmpty) encGph encBool :=
    (ComputableInPolyTime.listIsEmpty' (Edge.encoding (encPi (Index := β) encG))).comp
      (Graph.isPolyTime_edges (ComputableInPolyTime.id' (encIn := encGph)))
  refine (hempty.ite (ComputableInPolyTime.const []) (hmain.comp hpair)).of_enc_eq fun g ↦ ?_
  rfl

/-- Polynomial-time certificate for `reduceLabelCover` (binary variables). -/
private theorem isPolyTime_reduceLabelCover {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    {arity : Rel → ℕ} {A B : Type} [Fintype A] {β γ : Type} [Fintype β] [Fintype γ]
    (T : PCSPTemplate Rel arity A B) (encG : γ ↪ List Bool) (m : ℕ) :
    ComputableInPolyTime (reduceLabelCover (β := β) (γ := γ) T m)
      (Graph.encoding (encPi encG)) (encCSP encRel encNat) :=
  (CSP.computableInPolyTime_unary_to_binary encRel).comp
    (isPolyTime_reduceLabelCover_unary encRel T encG m)

/-- Every instance produced by `reduceLabelCover` is well-formed for `arity`. -/
private lemma reduceLabelCover_wellFormed {Rel : Type} [Finite Rel] {arity : Rel → ℕ}
    {A B : Type} [Fintype A] {β γ : Type} [Fintype β] [Fintype γ]
    (T : PCSPTemplate Rel arity A B) (m : ℕ) (g : Graph (β → γ)) :
    (reduceLabelCover (β := β) (γ := γ) T m g).WellFormed arity := by
  classical
  intro c hc
  unfold reduceLabelCover at hc
  split_ifs at hc with hempty
  · simp at hc
  · simp only [List.mem_flatMap, List.mem_map] at hc
    obtain ⟨r, -, code, -, R, -, M, -, rfl⟩ := hc
    simp

/-! ### Completeness of `reduceLabelCover` -/

private lemma reduceLabelCover_yes {Rel : Type} [Finite Rel] {arity : Rel → ℕ}
    {A B : Type} [Fintype A] [Nonempty A] {β γ : Type} [Fintype β] [Fintype γ] [DecidableEq γ]
    (T : PCSPTemplate Rel arity A B) (m : ℕ) {g : Graph (β → γ)}
    (hsat : (g.toGraph projectionEval).Satisfiable) :
    reduceLabelCover (β := β) (γ := γ) T m g ∈ (pcspProblem T).yes := by
  classical
  refine ⟨reduceLabelCover_wellFormed T m g, ?_⟩
  rw [hasHom_cspToRelStruct_iff (reduceLabelCover_wellFormed T m g)]
  unfold reduceLabelCover
  split_ifs with hempty
  · exact ⟨fun _ ↦ Classical.arbitrary A, fun c hc ↦ by simp at hc⟩
  · obtain ⟨ℓ, ρ, hlr⟩ := (satisfiable_toGraph_projectionEval_iff g).mp hsat
    let N := vertexBound g
    let K := totalSlots A β γ m N
    let eqE := buildEqEdges (β := β) (γ := γ) A m g
    let rep := componentRep K eqE
    have hN : 1 ≤ N := one_le_vertexBound g
    let labelAt (r : Fin (m + 1)) (x : Fin m → Fin N) : LayerLabel β γ m r :=
      mkLayerLabel r (fun j ↦ ρ (x j).1) (fun j ↦ ℓ (x j).1)
    let h₀ : ℕ → A := fun v ↦
      if h : ∃ (r : Fin (m + 1)) (x : Fin m → Fin N) (α : Block A β γ m r),
          slotIdx N r (tupleCode N x) α = v then
        let r := h.choose
        let x := h.choose_spec.choose
        let α := h.choose_spec.choose_spec.choose
        α (labelAt r x)
      else Classical.arbitrary A
    have hslot_inj : ∀ {r₁ r₂ : Fin (m + 1)} {x₁ x₂ : Fin m → Fin N}
        {α₁ : Block A β γ m r₁} {α₂ : Block A β γ m r₂},
        slotIdx N r₁ (tupleCode N x₁) α₁ = slotIdx N r₂ (tupleCode N x₂) α₂ →
        r₁ = r₂ ∧ tupleCode N x₁ = tupleCode N x₂ ∧ HEq α₁ α₂ := by
      intro r₁ r₂ x₁ x₂ α₁ α₂ heq
      simp only [slotIdx] at heq
      set C := blockStride A β γ m
      have hCpos : 0 < C := by simp only [C, blockStride]; omega
      have hbr₁ : blockRank r₁ α₁ < C := blockRank_lt r₁ α₁
      have hbr₂ : blockRank r₂ α₂ < C := blockRank_lt r₂ α₂
      have hq : r₁.1 * N ^ m + tupleCode N x₁ = r₂.1 * N ^ m + tupleCode N x₂ ∧
          blockRank r₁ α₁ = blockRank r₂ α₂ := by
        have h1 : (blockRank r₁ α₁ + C * (r₁.1 * N ^ m + tupleCode N x₁)) / C =
            r₁.1 * N ^ m + tupleCode N x₁ := by
          rw [Nat.add_mul_div_left _ _ hCpos, Nat.div_eq_of_lt hbr₁, zero_add]
        have h2 : (blockRank r₂ α₂ + C * (r₂.1 * N ^ m + tupleCode N x₂)) / C =
            r₂.1 * N ^ m + tupleCode N x₂ := by
          rw [Nat.add_mul_div_left _ _ hCpos, Nat.div_eq_of_lt hbr₂, zero_add]
        have hdiv : blockRank r₁ α₁ + C * (r₁.1 * N ^ m + tupleCode N x₁) =
            blockRank r₂ α₂ + C * (r₂.1 * N ^ m + tupleCode N x₂) := by linarith
        have hqeq : r₁.1 * N ^ m + tupleCode N x₁ = r₂.1 * N ^ m + tupleCode N x₂ := by
          rw [← h1, ← h2, hdiv]
        exact ⟨hqeq, by nlinarith⟩
      have hc₁ := tupleCode_lt x₁
      have hc₂ := tupleCode_lt x₂
      have hNm : 0 < N ^ m := Nat.pow_pos (by omega)
      have hrval : r₁.1 = r₂.1 := by
        have h1 : (tupleCode N x₁ + N ^ m * r₁.1) / N ^ m = r₁.1 := by
          rw [Nat.add_mul_div_left _ _ hNm, Nat.div_eq_of_lt hc₁, zero_add]
        have h2 : (tupleCode N x₂ + N ^ m * r₂.1) / N ^ m = r₂.1 := by
          rw [Nat.add_mul_div_left _ _ hNm, Nat.div_eq_of_lt hc₂, zero_add]
        have hsum : tupleCode N x₁ + N ^ m * r₁.1 = tupleCode N x₂ + N ^ m * r₂.1 := by
          linarith [hq.1]
        rw [← h1, ← h2, hsum]
      have hreq : r₁ = r₂ := Fin.ext hrval
      subst hreq
      have hceq : tupleCode N x₁ = tupleCode N x₂ := by linarith [hq.1]
      have hαeq : α₁ = α₂ := by
        apply (Fintype.equivFin (Block A β γ m r₁)).injective
        exact Fin.ext hq.2
      exact ⟨rfl, hceq, heq_of_eq hαeq⟩
    have hh₀_eval : ∀ (r : Fin (m + 1)) (x : Fin m → Fin N) (α : Block A β γ m r),
        h₀ (slotIdx N r (tupleCode N x) α) = α (labelAt r x) := by
      intro r x α
      have hex : ∃ (r' : Fin (m + 1)) (x' : Fin m → Fin N) (α' : Block A β γ m r'),
          slotIdx N r' (tupleCode N x') α' = slotIdx N r (tupleCode N x) α := ⟨r, x, α, rfl⟩
      simp only [h₀, hex, ↓reduceDIte]
      have ⟨hr, hcx, hα⟩ := hslot_inj hex.choose_spec.choose_spec.choose_spec
      have hx : hex.choose_spec.choose = x := tupleCode_injective hcx
      have heval_eq : ∀ {r₁ r₂ : Fin (m + 1)} {x₁ x₂ : Fin m → Fin N}
          {α₁ : Block A β γ m r₁} {α₂ : Block A β γ m r₂},
          r₁ = r₂ → x₁ = x₂ → HEq α₁ α₂ → α₁ (labelAt r₁ x₁) = α₂ (labelAt r₂ x₂) := by
        rintro _ _ _ _ _ _ rfl rfl h; rw [eq_of_heq h]
      exact heval_eq hr hx hα
    have hresp : ∀ p ∈ eqE, p.1 < K → p.2 < K → h₀ p.1 = h₀ p.2 := by
      intro p hp _ _
      simp only [eqE, buildEqEdges, List.mem_flatMap, List.mem_map, List.mem_range,
        List.mem_finRange, Finset.mem_toList, Finset.mem_univ, true_and] at hp
      obtain ⟨r, c₁, hc₁, c₂, hc₂, e, he, α, rfl⟩ := hp
      obtain ⟨hsrc, hdst⟩ := mem_edges_lt_vertexBound he
      obtain ⟨y₁, hy₁⟩ := tupleCode_surj hN r.1 hc₁
      obtain ⟨y₂, hy₂⟩ := tupleCode_surj hN (m - 1 - r.1) hc₂
      let mkX (v : Fin N) : Fin m → Fin N := fun j ↦
        if hlt : j.1 < r.1 then y₁ ⟨j.1, hlt⟩
        else if heq : j.1 = r.1 then v
        else y₂ ⟨j.1 - r.1 - 1, by have := j.2; have := r.2; omega⟩
      let xU := mkX ⟨e.src, hsrc⟩
      let xV := mkX ⟨e.dst, hdst⟩
      have hcodeU : tupleCode N xU = c₁ + N ^ r.1 * (e.src + N * c₂) := by
        rw [tupleCode_split N r xU]
        have hpU : prefixCode N r xU = c₁ := by
          rw [← hy₁]; apply prefixCode_eq_tupleCode; intro i
          simp only [xU, mkX, i.2, ↓reduceDIte, Fin.eta]
        have hsU : suffixCode N r xU = c₂ := by
          rw [← hy₂]; apply suffixCode_eq_tupleCode; intro i
          have h1 : ¬ r.1 + 1 + i.1 < r.1 := by omega
          have h2 : r.1 + 1 + i.1 ≠ r.1 := by omega
          simp only [xU, mkX, h1, h2, ↓reduceDIte]
          congr 1; apply Fin.ext; simp; omega
        have hrU : (xU r).1 = e.src := by simp [xU, mkX]
        rw [hpU, hsU, hrU]
      have hcodeV : tupleCode N xV = c₁ + N ^ r.1 * (e.dst + N * c₂) := by
        rw [tupleCode_split N r xV]
        have hpV : prefixCode N r xV = c₁ := by
          rw [← hy₁]; apply prefixCode_eq_tupleCode; intro i
          simp only [xV, mkX, i.2, ↓reduceDIte, Fin.eta]
        have hsV : suffixCode N r xV = c₂ := by
          rw [← hy₂]; apply suffixCode_eq_tupleCode; intro i
          have h1 : ¬ r.1 + 1 + i.1 < r.1 := by omega
          have h2 : r.1 + 1 + i.1 ≠ r.1 := by omega
          simp only [xV, mkX, h1, h2, ↓reduceDIte]
          congr 1; apply Fin.ext; simp; omega
        have hrV : (xV r).1 = e.dst := by simp [xV, mkX]
        rw [hpV, hsV, hrV]
      rw [← hcodeU, ← hcodeV, hh₀_eval, hh₀_eval]
      congr 1
      apply layerLabel_ext
      · intro j hj
        by_cases hlt : j.1 < r.1
        · have hx : xU j = xV j := by simp only [xU, xV, mkX, hlt, ↓reduceDIte]
          rw [getGamma_stepProj_lt r e.constraint (labelAt r.castSucc xU) j hlt]
          simp only [labelAt, getGamma_mkLayerLabel, hx]
        · have heq : j.1 = r.1 := by simp only [Fin.val_succ] at hj; omega
          have hjr : j = r := Fin.ext heq
          subst hjr
          have hxU : (xU j).1 = e.src := by simp [xU, mkX]
          have hxV : (xV j).1 = e.dst := by simp [xV, mkX]
          rw [getGamma_stepProj_eq]
          simp only [labelAt, getBeta_mkLayerLabel, getGamma_mkLayerLabel, hxU, hxV, hlr e he]
      · intro j hj
        have hgt : r.1 < j.1 := by simp only [Fin.val_succ] at hj; omega
        have hlt : ¬ j.1 < r.1 := by omega
        have heq : j.1 ≠ r.1 := by omega
        have hx : xU j = xV j := by simp only [xU, xV, mkX, hlt, heq, ↓reduceDIte]
        rw [getBeta_stepProj_gt r e.constraint (labelAt r.castSucc xU) j hgt]
        simp only [labelAt, getBeta_mkLayerLabel, hx]
    refine ⟨h₀, fun c hc ↦ ?_⟩
    simp only [List.mem_flatMap, List.mem_map, List.mem_range, List.mem_finRange,
      Finset.mem_toList, Finset.mem_univ, true_and] at hc
    obtain ⟨r, code, hcode, R, M, hM, rfl⟩ := hc
    obtain ⟨x, hx⟩ := tupleCode_surj hN m hcode
    simp only [validMatrices, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hM
    have hrel := hM (labelAt r x)
    have hvec : (fun i : Fin (arity R) ↦
        h₀ (((List.finRange (arity R)).map fun j ↦
          rep.getD (slotIdx N r code (M j)) 0).get ⟨i.1, by simp⟩)) =
        (fun i : Fin (arity R) ↦ M i (labelAt r x)) := by
      funext i
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta]
      rw [map_componentRep_eq_of_respects K eqE h₀ hresp (slotIdx_lt_totalSlots r hcode (M i)),
        ← hx, hh₀_eval]
    exact hvec.symm ▸ hrel

/-! ### Soundness of `reduceLabelCover` -/

/-- Pure finite pigeonhole: if `t` is non-empty and every `a ∈ s` has a witness `b ∈ t` with
`P a b`, then some `b ∈ t` witnesses at least `|s| / |t|` elements of `s`. -/
private lemma exists_pigeonhole {ι κ : Type*}
    (s : Finset ι) (t : Finset κ) (ht : t.Nonempty) (P : ι → κ → Prop)
    [∀ a b, Decidable (P a b)] (hex : ∀ a ∈ s, ∃ b ∈ t, P a b) :
    ∃ b ∈ t, s.card ≤ t.card * (s.filter fun a ↦ P a b).card := by
  classical
  have hsub : s ⊆ t.biUnion fun b ↦ s.filter fun a ↦ P a b := by
    intro a ha
    obtain ⟨b, hb, hP⟩ := hex a ha
    exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_filter.mpr ⟨ha, hP⟩⟩
  have hsum : s.card ≤ ∑ b ∈ t, (s.filter fun a ↦ P a b).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  by_contra hno
  push Not at hno
  have hmul : t.card * (∑ b ∈ t, (s.filter fun a ↦ P a b).card) < t.card * s.card := by
    calc t.card * (∑ b ∈ t, (s.filter fun a ↦ P a b).card)
        = ∑ b ∈ t, t.card * (s.filter fun a ↦ P a b).card := Finset.mul_sum _ _ _
      _ < ∑ _b ∈ t, s.card := Finset.sum_lt_sum_of_nonempty ht fun b hb ↦ hno b hb
      _ = t.card * s.card := by rw [Finset.sum_const, smul_eq_mul]
  have hle : t.card * s.card ≤ t.card * (∑ b ∈ t, (s.filter fun a ↦ P a b).card) :=
    Nat.mul_le_mul_left t.card hsum
  omega

/-- Soundness of `reduceLabelCover`: if `reduceLabelCover T m g` maps homomorphically to `T.right`,
then the Label Cover instance `g` has value at least `1 / (k^2 * (m + 1)^2)`. -/
private lemma reduceLabelCover_sound {Rel : Type} [Finite Rel] {arity : Rel → ℕ}
    {A B : Type} [Fintype A] {β γ : Type} [Fintype β] [Fintype γ] [DecidableEq γ]
    [Nonempty β] [Nonempty γ]
    (T : PCSPTemplate Rel arity A B) (m k : ℕ) (hk : 1 ≤ k)
    (sel : ∀ {n : ℕ}, Polymorphism T n → Finset (Fin n))
    (hcard : ∀ {n : ℕ} (f : Polymorphism T n), (sel f).card ≤ k)
    (hchain : ∀ c : MinorChain T (m + 1),
      ∃ (i j : Fin (m + 1)) (hij : i < j),
        ∃ a ∈ sel (c.pol i), c.compMap (le_of_lt hij) a ∈ sel (c.pol j))
    {g : Graph (β → γ)}
    (hhom : RelStruct.HasHom (cspToRelStruct arity (reduceLabelCover (β := β) (γ := γ) T m g))
      T.right) :
    1 / ((k : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2) ≤ 1 - (g.toGraph projectionEval).unsatVal := by
  classical
  by_cases hempty : g.edges = []
  · have : IsEmpty (Fin g.edges.length) := by rw [hempty]; simp
    rw [(g.toGraph projectionEval).unsatVal_of_isEmpty, sub_zero]
    have hdenom : (1 : ℝ) ≤ (k : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      have hm2 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      nlinarith
    exact div_le_one_of_le₀ hdenom (by positivity)
  · have hMpos : 0 < g.edges.length := List.length_pos_iff.mpr hempty
    set M := g.edges.length
    have hnotEmpty : g.edges.isEmpty = false := by
      cases he : g.edges with
      | nil => exact absurd he hempty
      | cons _ _ => rfl
    obtain ⟨h, hh⟩ := (hasHom_cspToRelStruct_iff (reduceLabelCover_wellFormed T m g)).mp hhom
    let N := vertexBound g
    have hN : 1 ≤ N := one_le_vertexBound g
    let K := totalSlots A β γ m N
    let eqE := buildEqEdges (β := β) (γ := γ) A m g
    let rep := componentRep K eqE
    let eSig (r : Fin (m + 1)) := Fintype.equivFin (LayerLabel β γ m r)
    let polAt (r : Fin (m + 1)) (x : Fin m → Fin N) :
        Polymorphism T (Fintype.card (LayerLabel β γ m r)) :=
      { toFun := fun v ↦ h (rep.getD (slotIdx N r (tupleCode N x) (v ∘ eSig r)) 0)
        map_rel' := fun R Mat hMat ↦ by
          let Mat' : Fin (arity R) → Block A β γ m r := fun i σ ↦ Mat i (eSig r σ)
          have hMat'_mem : Mat' ∈ validMatrices (β := β) (γ := γ) T m r R := by
            simp only [validMatrices, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
              true_and]
            intro σ; exact hMat (eSig r σ)
          have hc_mem : (⟨R, (List.finRange (arity R)).map fun i ↦
                rep.getD (slotIdx N r (tupleCode N x) (Mat' i)) 0⟩ : Constraint Rel ℕ) ∈
              reduceLabelCover (β := β) (γ := γ) T m g := by
            unfold reduceLabelCover
            simp only [hnotEmpty, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_map,
              List.mem_range, List.mem_finRange, Finset.mem_toList, Finset.mem_univ, true_and]
            exact ⟨r, tupleCode N x, tupleCode_lt x, R, Mat', hMat'_mem, rfl⟩
          have hrel := hh _ hc_mem
          have hvec : (fun i : Fin (arity R) ↦
              h (((List.finRange (arity R)).map fun j ↦
                rep.getD (slotIdx N r (tupleCode N x) (Mat' j)) 0).get ⟨i.1, by simp⟩)) =
              (fun i : Fin (arity R) ↦ h (rep.getD (slotIdx N r (tupleCode N x)
                (Mat i ∘ eSig r)) 0)) := by
            funext i
            simp only [List.get_eq_getElem, List.getElem_map, List.getElem_finRange, Fin.cast_mk,
              Fin.eta]
            rfl
          exact hvec ▸ hrel }
    let stepFin (r : Fin m) (π : β → γ) :
        Fin (Fintype.card (LayerLabel β γ m r.castSucc)) →
        Fin (Fintype.card (LayerLabel β γ m r.succ)) :=
      fun a ↦ eSig r.succ (stepProj r π ((eSig r.castSucc).symm a))
    let vx (es : Fin m → Fin M) (r : Fin (m + 1)) : Fin m → Fin N := fun j ↦
      let e := g.edges.get (es j)
      have he : e ∈ g.edges := List.get_mem _ _
      if j.1 < r.1 then ⟨e.dst, (mem_edges_lt_vertexBound he).2⟩
      else ⟨e.src, (mem_edges_lt_vertexBound he).1⟩
    let mkChain (es : Fin m → Fin M) : MinorChain T (m + 1) :=
      { ar := fun r ↦ Fintype.card (LayerLabel β γ m r)
        pol := fun r ↦ polAt r (vx es r)
        map := fun r hr ↦ stepFin ⟨r, by omega⟩ (g.edges.get (es ⟨r, by omega⟩)).constraint
        isMinor := fun r hr ↦ by
          let rF : Fin m := ⟨r, by omega⟩
          let e := g.edges.get (es rF)
          have he : e ∈ g.edges := List.get_mem _ _
          apply Polymorphism.ext; funext v
          change ((polAt rF.castSucc (vx es rF.castSucc)).minor (stepFin rF e.constraint)) v =
            polAt rF.succ (vx es rF.succ) v
          rw [Polymorphism.minor_apply]
          change h (rep.getD (slotIdx N rF.castSucc (tupleCode N (vx es rF.castSucc))
            ((fun a ↦ v (stepFin rF e.constraint a)) ∘ eSig rF.castSucc)) 0) =
            h (rep.getD (slotIdx N rF.succ (tupleCode N (vx es rF.succ)) (v ∘ eSig rF.succ)) 0)
          congr 1
          have hfun : ((fun a ↦ v (stepFin rF e.constraint a)) ∘ eSig rF.castSucc) =
              (fun σ ↦ (v ∘ eSig rF.succ) (stepProj rF e.constraint σ)) := by
            funext σ; simp [stepFin]
          rw [hfun]
          have hpre : prefixCode N rF (vx es rF.castSucc) = prefixCode N rF (vx es rF.succ) := by
            apply prefixCode_eq_of_eq_lt
            intro j hj
            have h1 : j.1 < rF.castSucc.1 := by simp only [Fin.val_castSucc]; exact hj
            have h2 : j.1 < rF.succ.1 := by simp only [Fin.val_succ]; omega
            simp only [vx, h1, h2, ↓reduceIte]
          have hsuf : suffixCode N rF (vx es rF.castSucc) = suffixCode N rF (vx es rF.succ) := by
            apply suffixCode_eq_of_eq_gt
            intro j hj
            have h1 : ¬ j.1 < rF.castSucc.1 := by simp only [Fin.val_castSucc]; omega
            have h2 : ¬ j.1 < rF.succ.1 := by simp only [Fin.val_succ]; omega
            simp only [vx, h1, h2, ↓reduceIte]
          have hcodeL : tupleCode N (vx es rF.castSucc) =
              prefixCode N rF (vx es rF.castSucc) +
                N ^ rF.1 * (e.src + N * suffixCode N rF (vx es rF.castSucc)) := by
            rw [tupleCode_split N rF (vx es rF.castSucc)]
            have hrL : (vx es rF.castSucc rF).1 = e.src := by simp [vx, rF, e]
            rw [hrL]
          have hcodeR : tupleCode N (vx es rF.succ) =
              prefixCode N rF (vx es rF.castSucc) +
                N ^ rF.1 * (e.dst + N * suffixCode N rF (vx es rF.castSucc)) := by
            rw [tupleCode_split N rF (vx es rF.succ), ← hpre, ← hsuf]
            have hrR : (vx es rF.succ rF).1 = e.dst := by simp [vx, rF, e]
            rw [hrR]
          have hmem_eq :
              (slotIdx N rF.castSucc (tupleCode N (vx es rF.castSucc))
                (fun σ ↦ (v ∘ eSig rF.succ) (stepProj rF e.constraint σ)),
               slotIdx N rF.succ (tupleCode N (vx es rF.succ)) (v ∘ eSig rF.succ)) ∈ eqE := by
            rw [hcodeL, hcodeR]
            simp only [eqE, buildEqEdges, List.mem_flatMap, List.mem_map, List.mem_range,
              List.mem_finRange, Finset.mem_toList, Finset.mem_univ, true_and]
            exact ⟨rF, prefixCode N rF (vx es rF.castSucc), prefixCode_lt rF _,
              suffixCode N rF (vx es rF.castSucc), suffixCode_lt rF _, e, he,
              v ∘ eSig rF.succ, rfl⟩
          exact componentRep_eq_of_mem K eqE
            (slotIdx_lt_totalSlots rF.castSucc (tupleCode_lt _) _)
            (slotIdx_lt_totalSlots rF.succ (tupleCode_lt _) _) hmem_eq }
    have hcomp_proj : ∀ (es : Fin m → Fin M) (r s : Fin (m + 1)) (hrs : r < s)
        (a : Fin (Fintype.card (LayerLabel β γ m r))),
        let rF : Fin m := ⟨r.1, by omega⟩
        let σa := (eSig r).symm a
        let σb := (eSig s).symm ((mkChain es).compMap (le_of_lt hrs) a)
        (g.edges.get (es rF)).constraint (getBeta σa rF (by simp [rF])) =
          getGamma σb rF hrs := by
      intro es r s hrs a
      let rF : Fin m := ⟨r.1, by omega⟩
      have hstep := (mkChain es).compMap_step hrs
      have h1 : (mkChain es).compMap (le_of_lt hrs) a =
          (mkChain es).compMap (i := ⟨r.1 + 1, lt_of_le_of_lt hrs s.2⟩) (j := s) hrs
            (stepFin rF (g.edges.get (es rF)).constraint a) :=
        congrFun hstep a
      have hpres : ∀ (d : ℕ) (t : Fin (m + 1)) (htr : r.1 < t.1) (hts : t ≤ s)
          (htd : s.1 - t.1 = d) (u : Fin (Fintype.card (LayerLabel β γ m t))),
          getGamma ((eSig s).symm ((mkChain es).compMap hts u)) rF hrs =
            getGamma ((eSig t).symm u) rF htr := by
        intro d
        induction d with
        | zero =>
          intro t htr hts htd u
          have heq : t = s := Fin.ext (by omega)
          subst heq
          simp only [MinorChain.compMap_refl, id_eq]
        | succ d ih =>
          intro t htr hts htd u
          have hlt : t < s := lt_of_le_of_ne hts (fun h ↦ by subst h; omega)
          have hst := congrFun ((mkChain es).compMap_step hlt) u
          rw [hst]
          dsimp only [Function.comp_apply]
          let t' : Fin (m + 1) := ⟨t.1 + 1, lt_of_le_of_lt hlt s.2⟩
          have hrec := ih t' (by simp [t']; omega) hlt (by simp [t']; omega)
            ((mkChain es).map t.1 (lt_of_le_of_lt hlt s.2) u)
          rw [hrec]
          let tF : Fin m := ⟨t.1, by omega⟩
          change getGamma ((eSig tF.succ).symm (stepFin tF _ u)) rF _ = _
          simp only [stepFin, Equiv.symm_apply_apply]
          exact getGamma_stepProj_lt tF _ _ rF htr
      dsimp only
      rw [h1, hpres (s.1 - (r.1 + 1)) ⟨r.1 + 1, lt_of_le_of_lt hrs s.2⟩ (by simp) hrs rfl]
      change _ = getGamma ((eSig rF.succ).symm (stepFin rF _ a)) rF _
      simp only [stepFin, Equiv.symm_apply_apply]
      exact (getGamma_stepProj_eq rF _ _).symm
    let pairs : Finset (Fin (m + 1) × Fin (m + 1)) := Finset.univ.filter fun p ↦ p.1 < p.2
    have hpairs_ne : pairs.Nonempty := by
      have hex0 := hchain (mkChain fun _ ↦ ⟨0, hMpos⟩)
      obtain ⟨i, j, hij, -⟩ := hex0
      exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
    have hpairs_card : pairs.card ≤ (m + 1) ^ 2 := by
      calc pairs.card ≤ (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).card :=
            Finset.card_le_univ _
        _ = (m + 1) ^ 2 := by simp [sq]
    let hitPair (es : Fin m → Fin M) (p : Fin (m + 1) × Fin (m + 1)) : Prop :=
      ∃ hp : p.1 < p.2,
        let rF : Fin m := ⟨p.1.1, by omega⟩
        ∃ a ∈ sel (polAt p.1 (vx es p.1)), ∃ b ∈ sel (polAt p.2 (vx es p.2)),
          (g.edges.get (es rF)).constraint (getBeta ((eSig p.1).symm a) rF (by simp [rF])) =
            getGamma ((eSig p.2).symm b) rF hp
    have hex_pair : ∀ es ∈ (Finset.univ : Finset (Fin m → Fin M)),
        ∃ p ∈ pairs, hitPair es p := by
      intro es _
      obtain ⟨r, s, hrs, a, ha, hb⟩ := hchain (mkChain es)
      refine ⟨(r, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrs⟩, hrs, a, ha,
        (mkChain es).compMap (le_of_lt hrs) a, hb, hcomp_proj es r s hrs a⟩
    obtain ⟨⟨r, s⟩, hrs_mem, hcount1⟩ :=
      exists_pigeonhole Finset.univ pairs hpairs_ne hitPair hex_pair
    have hrs : r < s := (Finset.mem_filter.mp hrs_mem).2
    let rF : Fin m := ⟨r.1, by omega⟩
    let S1 : Finset (Fin m → Fin M) := Finset.univ.filter fun es ↦ hitPair es (r, s)
    have hS1_card : M ^ m ≤ (m + 1) ^ 2 * S1.card := by
      have hu : (Finset.univ : Finset (Fin m → Fin M)).card = M ^ m := by simp
      rw [hu] at hcount1
      exact hcount1.trans (Nat.mul_le_mul_right _ hpairs_card)
    let Rest := {j : Fin m // j ≠ rF} → Fin M
    let combine (rest : Rest) (eIdx : Fin M) : Fin m → Fin M := fun j ↦
      if h : j = rF then eIdx else rest ⟨j, h⟩
    have hRest_ne : (Finset.univ : Finset Rest).Nonempty :=
      ⟨fun _ ↦ ⟨0, hMpos⟩, Finset.mem_univ _⟩
    let goodFor (rest : Rest) : Finset (Fin M) :=
      Finset.univ.filter fun eIdx ↦ hitPair (combine rest eIdx) (r, s)
    have hS1_sum : S1.card = ∑ rest : Rest, (goodFor rest).card := by
      let eSplit : (Fin m → Fin M) ≃ Rest × Fin M :=
        { toFun := fun es ↦ (fun j ↦ es j.1, es rF)
          invFun := fun p ↦ combine p.1 p.2
          left_inv := fun es ↦ by funext j; simp only [combine]; split_ifs with h <;> simp [h]
          right_inv := fun ⟨rest, eIdx⟩ ↦ by
            ext j
            · simp [combine, j.2]
            · simp [combine] }
      have hcard_eq : S1.card =
          (Finset.univ.filter fun p : Rest × Fin M ↦ hitPair (combine p.1 p.2) (r, s)).card := by
        refine Finset.card_bij (fun es _ ↦ eSplit es) ?_ ?_ ?_
        · intro es hes
          simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hes ⊢
          have : combine (eSplit es).1 (eSplit es).2 = es := eSplit.left_inv es
          rwa [this]
        · intro es₁ _ es₂ _ h; exact eSplit.injective h
        · intro p hp
          refine ⟨eSplit.symm p, ?_, eSplit.right_inv p⟩
          simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp
      rw [hcard_eq, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun rest _ ↦ ?_
      rw [Finset.card_filter]
    have hRest_card : Fintype.card Rest = M ^ (m - 1) := by
      have hc : Fintype.card {j : Fin m // j ≠ rF} = m - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      rw [Fintype.card_fun, Fintype.card_fin, hc]
    have hex_rest : ∃ rest : Rest, M ≤ (m + 1) ^ 2 * (goodFor rest).card := by
      by_contra hno
      push Not at hno
      have hlt : (m + 1) ^ 2 * S1.card < Fintype.card Rest * M := by
        rw [hS1_sum, Finset.mul_sum]
        calc ∑ rest : Rest, (m + 1) ^ 2 * (goodFor rest).card
            < ∑ _rest : Rest, M := Finset.sum_lt_sum_of_nonempty hRest_ne fun rest _ ↦ hno rest
          _ = Fintype.card Rest * M := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      rw [hRest_card] at hlt
      have hm1 : 1 ≤ m := by omega
      have hpow : M ^ (m - 1) * M = M ^ m := by
        rw [← pow_succ, Nat.sub_add_cancel hm1]
      omega
    obtain ⟨rest, hGood_card⟩ := hex_rest
    let vxL (u : Fin N) : Fin m → Fin N := fun j ↦
      if h : j = rF then u
      else
        let e := g.edges.get (rest ⟨j, h⟩)
        have he : e ∈ g.edges := List.get_mem _ _
        if j.1 < r.1 then ⟨e.dst, (mem_edges_lt_vertexBound he).2⟩
        else ⟨e.src, (mem_edges_lt_vertexBound he).1⟩
    let vxR (v : Fin N) : Fin m → Fin N := fun j ↦
      if h : j = rF then v
      else
        let e := g.edges.get (rest ⟨j, h⟩)
        have he : e ∈ g.edges := List.get_mem _ _
        if j.1 < s.1 then ⟨e.dst, (mem_edges_lt_vertexBound he).2⟩
        else ⟨e.src, (mem_edges_lt_vertexBound he).1⟩
    have hvxL_eq : ∀ (eIdx : Fin M),
        vx (combine rest eIdx) r =
          vxL ⟨(g.edges.get eIdx).src, (mem_edges_lt_vertexBound (List.get_mem _ _)).1⟩ := by
      intro eIdx; funext j
      by_cases hj : j = rF
      · subst hj; simp [vx, vxL, combine, rF]
      · simp [vx, vxL, combine, hj]
    have hvxR_eq : ∀ (eIdx : Fin M),
        vx (combine rest eIdx) s =
          vxR ⟨(g.edges.get eIdx).dst, (mem_edges_lt_vertexBound (List.get_mem _ _)).2⟩ := by
      intro eIdx; funext j
      by_cases hj : j = rF
      · subst hj
        have hlt : rF.1 < s.1 := hrs
        simp [vx, vxR, combine, hlt]
      · simp [vx, vxR, combine, hj]
    let bDef : β := Classical.arbitrary β
    let gDef : γ := Classical.arbitrary γ
    let candL (u : ℕ) (p : Fin k) : β :=
      if hu : u < N then
        let L := (sel (polAt r (vxL ⟨u, hu⟩))).toList
        if hp : p.1 < L.length then
          getBeta ((eSig r).symm (L[p.1]'hp)) rF (by simp [rF])
        else bDef
      else bDef
    let candR (v : ℕ) (q : Fin k) : γ :=
      if hv : v < N then
        let L := (sel (polAt s (vxR ⟨v, hv⟩))).toList
        if hq : q.1 < L.length then
          getGamma ((eSig s).symm (L[q.1]'hq)) rF hrs
        else gDef
      else gDef
    let satPQ (eIdx : Fin M) (pq : Fin k × Fin k) : Prop :=
      (g.edges.get eIdx).constraint (candL (g.edges.get eIdx).src pq.1) =
        candR (g.edges.get eIdx).dst pq.2
    have hex_pq : ∀ eIdx ∈ goodFor rest,
        ∃ pq ∈ (Finset.univ : Finset (Fin k × Fin k)), satPQ eIdx pq := by
      intro eIdx heIdx
      have hhit := (Finset.mem_filter.mp heIdx).2
      obtain ⟨_, a, ha, b, hb, hsat_e⟩ := hhit
      have hsrc_lt : (g.edges.get eIdx).src < N := (mem_edges_lt_vertexBound (List.get_mem _ _)).1
      have hdst_lt : (g.edges.get eIdx).dst < N := (mem_edges_lt_vertexBound (List.get_mem _ _)).2
      rw [hvxL_eq eIdx] at ha
      rw [hvxR_eq eIdx] at hb
      have ha_list : a ∈ (sel (polAt r (vxL ⟨(g.edges.get eIdx).src, hsrc_lt⟩))).toList :=
        Finset.mem_toList.mpr ha
      have hb_list : b ∈ (sel (polAt s (vxR ⟨(g.edges.get eIdx).dst, hdst_lt⟩))).toList :=
        Finset.mem_toList.mpr hb
      obtain ⟨pVal, hpLen, hpa⟩ := List.mem_iff_getElem.mp ha_list
      obtain ⟨qVal, hqLen, hqb⟩ := List.mem_iff_getElem.mp hb_list
      have hp_lt_k : pVal < k := by
        have := hcard (polAt r (vxL ⟨(g.edges.get eIdx).src, hsrc_lt⟩))
        rw [Finset.length_toList] at hpLen; omega
      have hq_lt_k : qVal < k := by
        have := hcard (polAt s (vxR ⟨(g.edges.get eIdx).dst, hdst_lt⟩))
        rw [Finset.length_toList] at hqLen; omega
      refine ⟨(⟨pVal, hp_lt_k⟩, ⟨qVal, hq_lt_k⟩), Finset.mem_univ _, ?_⟩
      simp only [satPQ, candL, candR, hsrc_lt, hdst_lt, hpLen, hqLen, ↓reduceDIte, hpa, hqb]
      simpa [combine, rF] using hsat_e
    have hkk_ne : (Finset.univ : Finset (Fin k × Fin k)).Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
    obtain ⟨⟨p, q⟩, -, hcount3⟩ :=
      exists_pigeonhole (goodFor rest) Finset.univ hkk_ne satPQ hex_pq
    have hkk_card : (Finset.univ : Finset (Fin k × Fin k)).card = k ^ 2 := by simp [sq]
    rw [hkk_card] at hcount3
    let σ : ℕ → β × γ := fun u ↦ (candL u p, candR u q)
    let satSet := (goodFor rest).filter fun eIdx ↦ satPQ eIdx (p, q)
    have hsat_sub : satSet ⊆ ((g.toGraph projectionEval).unsatEdges σ)ᶜ := by
      intro eIdx heIdx
      rw [Finset.mem_compl, ConstraintGraph.mem_unsatEdges, not_not,
        satisfies_toGraph_projectionEval_iff]
      exact (Finset.mem_filter.mp heIdx).2
    have hcard_sat : satSet.card ≤ M - ((g.toGraph projectionEval).unsatEdges σ).card := by
      have h1 := Finset.card_le_card hsat_sub
      rw [Finset.card_compl, Fintype.card_fin] at h1
      exact h1
    have hM_le : M ≤ k ^ 2 * (m + 1) ^ 2 * satSet.card := by
      calc M ≤ (m + 1) ^ 2 * (goodFor rest).card := hGood_card
        _ ≤ (m + 1) ^ 2 * (k ^ 2 * satSet.card) := Nat.mul_le_mul_left _ hcount3
        _ = k ^ 2 * (m + 1) ^ 2 * satSet.card := by ring
    have hunsat_le : ((g.toGraph projectionEval).unsatEdges σ).card ≤ M := by
      simpa [M] using (g.toGraph projectionEval).card_unsatEdges_le σ
    have hreal_bound : (1 : ℝ) / ((k : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2) ≤
        1 - (g.toGraph projectionEval).unsatFrac σ := by
      have hM_real : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
      have hdenom_pos : (0 : ℝ) < (k : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        positivity
      have h1 : (M : ℝ) ≤ ((k : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2) *
          ((M : ℝ) - (((g.toGraph projectionEval).unsatEdges σ).card : ℝ)) := by
        have hnat : M ≤ k ^ 2 * (m + 1) ^ 2 *
            (M - ((g.toGraph projectionEval).unsatEdges σ).card) :=
          hM_le.trans (Nat.mul_le_mul_left _ hcard_sat)
        have hcast : (M : ℝ) ≤ (((k ^ 2 * (m + 1) ^ 2 *
            (M - ((g.toGraph projectionEval).unsatEdges σ).card) : ℕ)) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
          Nat.cast_sub hunsat_le] at hcast
        exact hcast
      have hfrac : 1 - (g.toGraph projectionEval).unsatFrac σ =
          ((M : ℝ) - (((g.toGraph projectionEval).unsatEdges σ).card : ℝ)) / (M : ℝ) := by
        have hM_eq : (g.edges.length : ℝ) = (M : ℝ) := rfl
        simp only [ConstraintGraph.unsatFrac, Fintype.card_fin, hM_eq]
        field_simp [hM_real.ne']
      rw [hfrac, div_le_div_iff₀ hdenom_pos hM_real, one_mul]
      linarith
    have hval_le := (g.toGraph projectionEval).unsatVal_le σ
    linarith

/-! ### Chain-of-Minors NP-Hardness Theorem -/

/-- Chain-of-minors NP-hardness criterion for finite-template PCSPs: let `(A, B)` be a finite
PCSP template. Suppose there exist constants `k, l : ℕ` and an assignment `sel` mapping each
`f ∈ Pol(A, B)` to a subset `sel f ⊆ Fin (ar f)` of size at most `k`, such that for every chain of
minors `f_0 → f_1 → ... → f_{l-1}` of length `l` in `Pol(A, B)`, there exist `i < j` with
`sel f_i ∩ π_{i,j}⁻¹(sel f_j) ≠ ∅`. Then `PCSP(A, B)` is NP-hard.

Proved unconditionally under standard Lean axioms by reducing Gap Label Cover with arbitrarily
small soundness (`Cslib.Complexity.exists_GapLabelCover_npHard`). -/
theorem pcsp_npHard_of_minorChain {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    {arity : Rel → ℕ} {A B : Type} [Finite A]
    (T : PCSPTemplate Rel arity A B) (k l : ℕ)
    (sel : ∀ {n : ℕ}, Polymorphism T n → Finset (Fin n))
    (hcard : ∀ {n : ℕ} (f : Polymorphism T n), (sel f).card ≤ k)
    (hchain : ∀ c : MinorChain T l,
      ∃ (i j : Fin l) (hij : i < j),
        ∃ a ∈ sel (c.pol i), c.compMap (le_of_lt hij) a ∈ sel (c.pol j)) :
    PromiseProblem.NPHard (encCSP encRel encNat) (pcspProblem T) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  obtain ⟨φ⟩ := T.hom
  let f1 : Polymorphism T 1 := Polymorphism.ofHom φ 0
  let constChain : MinorChain T l :=
    { ar := fun _ ↦ 1
      pol := fun _ ↦ f1
      map := fun _ _ ↦ id
      isMinor := fun _ _ ↦ Polymorphism.minor_id f1 }
  obtain ⟨i₀, j₀, hij₀, a₀, ha₀, -⟩ := hchain constChain
  have hl2 : 2 ≤ l := by omega
  have hk1 : 1 ≤ k := by
    have hpos : 1 ≤ (sel f1).card := Finset.card_pos.mpr ⟨a₀, ha₀⟩
    exact hpos.trans (hcard f1)
  have hAne : Nonempty A := by
    by_contra hEmpty
    rw [not_nonempty_iff] at hEmpty
    let fBad : Polymorphism T (k + 1) := Polymorphism.ofHom φ ⟨0, Nat.succ_pos k⟩
    have hlt : (sel fBad).card < (Finset.univ : Finset (Fin (k + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact Nat.lt_succ_of_le (hcard fBad)
    have hne : (Finset.univ \ sel fBad).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      omega
    obtain ⟨z, hz⟩ := hne
    have hz_not : z ∉ sel fBad := (Finset.mem_sdiff.mp hz).2
    let badChain : MinorChain T l :=
      { ar := fun _ ↦ k + 1
        pol := fun _ ↦ fBad
        map := fun _ _ _ ↦ z
        isMinor := fun _ _ ↦ by
          apply Polymorphism.ext; funext v
          exact isEmptyElim (v ⟨0, Nat.succ_pos k⟩) }
    obtain ⟨i, j, hij, a, -, hb⟩ := hchain badChain
    have hcomp_z : ∀ (d : ℕ) (u v : Fin l) (huv : u < v) (hd : v.1 - u.1 = d) (x : Fin (k + 1)),
        badChain.compMap (le_of_lt huv) x = z := by
      intro d
      induction d with
      | zero => intro u v huv hd; omega
      | succ d ih =>
        intro u v huv hd x
        rw [congrFun (badChain.compMap_step huv) x]
        by_cases h1 : u.1 + 1 = v.1
        · have heq : (⟨u.1 + 1, lt_of_le_of_lt huv v.2⟩ : Fin l) = v := Fin.ext h1
          have hrefl : ∀ (a b : Fin l) (hab : a ≤ b), a = b →
              ∀ y : Fin (k + 1), badChain.compMap hab y = y := by
            rintro a _ _ rfl y; simp
          dsimp only [Function.comp_apply]
          rw [hrefl _ _ huv heq]
        · exact ih ⟨u.1 +
          1, lt_of_le_of_lt huv v.2⟩ v (by simp [Fin.lt_def]; omega) (by simp; omega) _
    rw [hcomp_z (j.1 - i.1) i j hij rfl a] at hb
    exact hz_not hb
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  let δ : ℝ := 1 / (2 * (k : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2)
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hl_real : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hl2
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    simp only [δ]
    rw [div_lt_one (by positivity)]
    have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hl2' : (4 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    nlinarith
  obtain ⟨rRep, _, hLC⟩ := exists_GapLabelCover_npHard hδ0 hδ1
  let β := Fin rRep → (Bool × (Fin 6 → Bool)) × (Bool × (Fin 6 → Bool))
  let γ := Fin rRep → Bool × (Fin 6 → Bool)
  let encG : γ ↪ List Bool := encPi (encPair encBool (encPi encBool))
  have hred : PromiseProblem.PolyTimeReducible (Graph.encoding (encPi encG))
      (encCSP encRel encNat) (GapLabelCover β γ 1 δ) (pcspProblem T) := by
    refine ⟨reduceLabelCover (β := β) (γ := γ) T m,
      isPolyTime_reduceLabelCover encRel T encG m, fun g hg ↦ ?_, fun g hg ↦ ?_⟩
    · rw [GapLabelCover, PromiseProblem.mem_yes_gapMax] at hg
      have h0 : (g.toGraph projectionEval).unsatVal = 0 := by
        have hnn := (g.toGraph projectionEval).unsatVal_nonneg
        linarith
      exact reduceLabelCover_yes T m ((ConstraintGraph.unsatVal_eq_zero_iff _).mp h0)
    · rw [GapLabelCover, PromiseProblem.mem_no_gapMax] at hg
      refine ⟨reduceLabelCover_wellFormed T m g, fun hhom ↦ ?_⟩
      have hge := reduceLabelCover_sound T m k hk1 sel hcard hchain hhom
      have hlt : δ < 1 / ((k : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2) := by
        simp only [δ]
        have hpos : (0 : ℝ) < (k : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
        have hmul : 2 * (k : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 =
            2 * ((k : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2) := by ring
        rw [hmul]
        exact one_div_lt_one_div_of_lt hpos (by linarith)
      linarith [hg.1]
  exact hLC.trans hred

end CslibFrontier.Complexity.PCSP
