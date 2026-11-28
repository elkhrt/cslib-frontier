module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import CslibFrontier.Logics.Propositional.Resolution.ExistentialPebble
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Resolution Depth, Index-Width, and Prover–Adversary Games

This module defines DAG-like resolution refutations with explicit size, depth, width, and
block-level index-width bounds over `Cslib.Logic.PL.CNF`, together with:

1. Equivalence between DAG refutations (`ResDAG`) and inductive bounded-measure/depth derivations
   (`DerivesInMeasureDepth`, `DerivesInWidthDepth`, `DerivesInIndexWidthDepth`), and soundness
   into `Cslib.Logic.PL.CNF.IsProof`.
2. Depth-bounded existential pebble Duplicator strategies (`BoundedDuplicatorStrategy`) used in
   DAG-like query-to-communication lifting.
3. Block-structured Prover–Adversary games (`ProverStrategy`, `PlayMove`), converting Prover
   strategies into low-index-width, bounded-depth resolution refutations and proving that
   any bounded index-width, bounded-depth resolution DAG yields a bounded-round Prover walk.

## Main definitions

* `CslibFrontier.Logics.Propositional.Resolution.ResDAG`: DAG-like resolution refutation with
  explicit size and depth.
* `CslibFrontier.Logics.Propositional.Resolution.RefutableInSizeDepth`,
  `CslibFrontier.Logics.Propositional.Resolution.RefutableInWidthDepth`,
  `CslibFrontier.Logics.Propositional.Resolution.RefutableInIndexWidthDepth`:
  size/width/index-width and depth refutability predicates.
* `CslibFrontier.Logics.Propositional.Resolution.BoundedDuplicatorStrategy`:
  depth-bounded existential pebble strategy.
* `CslibFrontier.Logics.Propositional.Resolution.ProverStrategy`,
  `CslibFrontier.Logics.Propositional.Resolution.PlayMove`:
  block-structured Prover–Adversary game primitives.

## Main results

* `CslibFrontier.Logics.Propositional.Resolution.ResDAG.toIsProof`:
  every `ResDAG` translates to `CNF.IsProof`.
* `BoundedDuplicatorStrategy.ofNotRefutableInWidthDepth`: absence of width-`w`, depth-`D`
  refutations yields a `(w + 1)`-pebble, `D`-step Duplicator strategy.
* `CslibFrontier.Logics.Propositional.Resolution.exists_resDAG_of_proverStrategy`:
  Prover strategies yield low index-width, bounded-depth resolution refutations.
* `CslibFrontier.Logics.Propositional.Resolution.resDAG_wins_in_two_mul_depth`:
  any `ResDAG` of index-width `≤ W - 1` and depth `≤ D` produces a memory-`W` Prover winning
  in at most `2 * D` rounds.
-/

public section

namespace CslibFrontier.Logics.Propositional.Resolution

open Cslib.Logic.PL
open scoped Finset

/-! ### DAG Resolution Refutations with Size, Depth, and Width -/

section ResDAG

variable {V : Type*} [DecidableEq V]

/-- A DAG-like resolution refutation of `φ` in bottom-up topological order, with an explicit
depth upper bound `depthAt` at every node and the empty clause at the root `size - 1`. -/
structure ResDAG (φ : CNF V) where
  /-- Number of lines (nodes) in the DAG. -/
  size : ℕ
  /-- The DAG has at least one node. -/
  size_pos : 0 < size
  /-- The clause derived at each node. -/
  clause : Fin size → Clause V
  /-- An upper bound on the longest root-to-leaf path height at each node. -/
  depthAt : Fin size → ℕ
  /-- Each node is either an axiom of `φ` or a resolution step from two strictly earlier nodes
  with strictly smaller `depthAt`. -/
  valid : ∀ k : Fin size, clause k ∈ φ ∨
    ∃ (u₁ u₂ : Fin size) (v : V),
      u₁.val < k.val ∧ u₂.val < k.val ∧
      (v, true) ∈ clause u₁ ∧ (v, false) ∈ clause u₂ ∧
      clause k = (clause u₁).resolvent (clause u₂) v ∧
      depthAt u₁ + 1 ≤ depthAt k ∧ depthAt u₂ + 1 ≤ depthAt k
  /-- The root node derives the empty clause. -/
  root_nil : clause ⟨size - 1, Nat.sub_lt size_pos Nat.one_pos⟩ = []

/-- The depth of a resolution DAG is the depth bound at its root node. -/
@[expose] def ResDAG.depth {φ : CNF V} (π : ResDAG φ) : ℕ :=
  π.depthAt ⟨π.size - 1, Nat.sub_lt π.size_pos Nat.one_pos⟩

/-- The maximum clause width among all nodes of a resolution DAG. -/
@[expose] def ResDAG.width {φ : CNF V} (π : ResDAG φ) : ℕ :=
  Finset.univ.sup fun k : Fin π.size => (π.clause k).width

/-- Every node's clause width is bounded by `π.width`. -/
theorem ResDAG.clause_width_le {φ : CNF V} (π : ResDAG φ) (k : Fin π.size) :
    (π.clause k).width ≤ π.width :=
  Finset.le_sup (f := fun k : Fin π.size => (π.clause k).width) (Finset.mem_univ k)

/-- `φ` admits a resolution DAG refutation of size at most `s` and depth at most `d`. -/
@[expose] def RefutableInSizeDepth (φ : CNF V) (s d : ℕ) : Prop :=
  ∃ π : ResDAG φ, π.size ≤ s ∧ π.depth ≤ d

/-- `φ` admits a resolution DAG refutation of width at most `w` and depth at most `d`. -/
@[expose] def RefutableInWidthDepth (φ : CNF V) (w d : ℕ) : Prop :=
  ∃ π : ResDAG φ, π.width ≤ w ∧ π.depth ≤ d

/-- Monotonicity of `RefutableInSizeDepth`. -/
theorem RefutableInSizeDepth.mono {φ : CNF V} {s s' d d' : ℕ}
    (h : RefutableInSizeDepth φ s d) (hs : s ≤ s') (hd : d ≤ d') :
    RefutableInSizeDepth φ s' d' :=
  let ⟨π, hπs, hπd⟩ := h
  ⟨π, hπs.trans hs, hπd.trans hd⟩

/-- Monotonicity of `RefutableInWidthDepth`. -/
theorem RefutableInWidthDepth.mono {φ : CNF V} {w w' d d' : ℕ}
    (h : RefutableInWidthDepth φ w d) (hw : w ≤ w') (hd : d ≤ d') :
    RefutableInWidthDepth φ w' d' :=
  let ⟨π, hπw, hπd⟩ := h
  ⟨π, hπw.trans hw, hπd.trans hd⟩

/-- Prefix list of clauses of a resolution DAG, in reverse-chronological order for `CNF.IsProof`. -/
private def ResDAG.prefixList {φ : CNF V} (π : ResDAG φ) : (m : ℕ) → m ≤ π.size → List (Clause V)
  | 0, _ => []
  | m + 1, hm => π.clause ⟨m, hm⟩ :: π.prefixList m (Nat.le_of_succ_le hm)

private theorem ResDAG.length_prefixList {φ : CNF V} (π : ResDAG φ) (m : ℕ) (hm : m ≤ π.size) :
    (π.prefixList m hm).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [prefixList, ih (Nat.le_of_succ_le hm)]

private theorem ResDAG.mem_prefixList_iff {φ : CNF V} (π : ResDAG φ) (m : ℕ) (hm : m ≤ π.size)
    (c : Clause V) :
    c ∈ π.prefixList m hm ↔ ∃ k : Fin π.size, k.val < m ∧ π.clause k = c := by
  induction m with
  | zero => simp [prefixList]
  | succ m ih =>
    simp only [prefixList, List.mem_cons, ih (Nat.le_of_succ_le hm)]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, rfl⟩
      · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
      · exact Or.inr ⟨k, hlt, rfl⟩
      · left; congr; exact Fin.ext heq

private theorem ResDAG.isProof_prefixList {φ : CNF V} (π : ResDAG φ) (m : ℕ) (hm : m ≤ π.size) :
    φ.IsProof (π.prefixList m hm) := by
  induction m with
  | zero => exact .nil
  | succ m ih =>
    have hprev := ih (Nat.le_of_succ_le hm)
    rcases π.valid ⟨m, hm⟩ with hax | ⟨u₁, u₂, v, hu₁, hu₂, hv₁, hv₂, hres, -, -⟩
    · exact hprev.mem hax
    · rw [prefixList, hres]
      exact hprev.resolvent v
        ((π.mem_prefixList_iff m (Nat.le_of_succ_le hm) _).mpr ⟨u₁, hu₁, rfl⟩)
        ((π.mem_prefixList_iff m (Nat.le_of_succ_le hm) _).mpr ⟨u₂, hu₂, rfl⟩)
        hv₁ hv₂

/-- Every `ResDAG` converts to a `Cslib.Logic.PL.CNF.IsProof` refutation of the same size and
at most the same width. -/
theorem ResDAG.toIsProof {φ : CNF V} (π : ResDAG φ) :
    ∃ ls, φ.IsProof ls ∧ [] ∈ ls ∧ ls.length = π.size ∧
      ∀ c ∈ ls, ∃ k : Fin π.size, c = π.clause k := by
  refine ⟨π.prefixList π.size le_rfl, π.isProof_prefixList π.size le_rfl, ?_,
    π.length_prefixList π.size le_rfl, fun c hc => ?_⟩
  · rw [π.mem_prefixList_iff]
    exact ⟨⟨π.size - 1, Nat.sub_lt π.size_pos Nat.one_pos⟩,
      Nat.sub_lt π.size_pos Nat.one_pos, π.root_nil⟩
  · obtain ⟨k, -, rfl⟩ := (π.mem_prefixList_iff π.size le_rfl c).mp hc
    exact ⟨k, rfl⟩

/-- A `ResDAG` refutation of size `s` implies `CNF.RefutableInSize φ s`. -/
theorem RefutableInSizeDepth.toRefutableInSize {φ : CNF V} {s d : ℕ}
    (h : RefutableInSizeDepth φ s d) : φ.RefutableInSize s := by
  obtain ⟨π, hπs, -⟩ := h
  obtain ⟨ls, hls, hnil, hlen, -⟩ := π.toIsProof
  exact ⟨ls, hls, hnil, hlen.le.trans hπs⟩

/-- A `ResDAG` refutation of width `w` implies `CNF.RefutableInWidth φ w`. -/
theorem RefutableInWidthDepth.toRefutableInWidth {φ : CNF V} {w d : ℕ}
    (h : RefutableInWidthDepth φ w d) : φ.RefutableInWidth w := by
  obtain ⟨π, hπw, -⟩ := h
  obtain ⟨ls, hls, hnil, -, hcl⟩ := π.toIsProof
  refine ⟨ls, hls, hnil, fun c hc => ?_⟩
  obtain ⟨k, rfl⟩ := hcl c hc
  exact (π.clause_width_le k).trans hπw

/-- A `ResDAG` refutation implies unsatisfiability. -/
theorem ResDAG.not_satisfiable {φ : CNF V} (π : ResDAG φ) : ¬ φ.Satisfiable := by
  obtain ⟨ls, hls, hnil, -, -⟩ := π.toIsProof
  exact (hls.derives hnil).not_satisfiable

/-- Relabeling a `ResDAG` along an injective map preserves size, width, and depth. -/
def ResDAG.relabel {W : Type*} [DecidableEq W] {φ : CNF V} {f : V → W}
    (hf : Function.Injective f) (π : ResDAG φ) : ResDAG (φ.relabel f) where
  size := π.size
  size_pos := π.size_pos
  clause k := (π.clause k).relabel f
  depthAt := π.depthAt
  valid k := by
    rcases π.valid k with hax | ⟨u₁, u₂, v, hu₁, hu₂, hv₁, hv₂, hres, hd₁, hd₂⟩
    · exact Or.inl (List.mem_map.mpr ⟨π.clause k, hax, rfl⟩)
    · refine Or.inr ⟨u₁, u₂, f v, hu₁, hu₂,
        List.mem_map.mpr ⟨(v, true), hv₁, rfl⟩,
        List.mem_map.mpr ⟨(v, false), hv₂, rfl⟩, ?_, hd₁, hd₂⟩
      rw [hres, Clause.relabel_resolvent hf]
  root_nil := by simp [π.root_nil, Clause.relabel]

/-- Monotonicity of `ResDAG` under adding clauses to the formula. -/
def ResDAG.mono {φ ψ : CNF V} (π : ResDAG φ) (hφψ : φ ⊆ ψ) : ResDAG ψ where
  size := π.size
  size_pos := π.size_pos
  clause := π.clause
  depthAt := π.depthAt
  valid k := (π.valid k).imp (fun h => hφψ h) id
  root_nil := π.root_nil

/-- A `ResDAG` over `φ.relabel f` pulls back along injective `f` with the same size and depth. -/
theorem RefutableInSizeDepth.of_relabel {W : Type*} [DecidableEq W] {φ : CNF V} {f : V → W}
    (hf : Function.Injective f) {s d : ℕ} (h : RefutableInSizeDepth (φ.relabel f) s d) :
    RefutableInSizeDepth φ s d := by
  classical
  obtain ⟨π, hπs, hπd⟩ := h
  have hex : ∀ k : Fin π.size, ∃ c : Clause V, c.relabel f = π.clause k := by
    intro k
    induction hkn : k.val using Nat.strong_induction_on generalizing k with
    | ind idx ih =>
      rcases π.valid k with hax | ⟨u₁, u₂, w, hu₁, hu₂, hv₁, hv₂, hres, -, -⟩
      · obtain ⟨c, -, hc⟩ := List.mem_map.mp hax
        exact ⟨c, hc⟩
      · obtain ⟨c₁, hc₁⟩ := ih u₁.val (hkn ▸ hu₁) u₁ rfl
        obtain ⟨c₂, hc₂⟩ := ih u₂.val (hkn ▸ hu₂) u₂ rfl
        rw [← hc₁] at hv₁
        obtain ⟨⟨v, b⟩, hvb, hmap⟩ := List.mem_map.mp hv₁
        simp only [Prod.map, id, Prod.mk.injEq] at hmap
        obtain ⟨rfl, rfl⟩ := hmap
        exact ⟨c₁.resolvent c₂ v, by rw [Clause.relabel_resolvent hf, hc₁, hc₂, hres]⟩
  choose cfun hcfun using hex
  have hrel_inj : Function.Injective (Clause.relabel f) := by
    intro c₁ c₂ hEq
    exact List.map_injective_iff.mpr (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
      simp only [Prod.map, id, Prod.mk.injEq] at h
      exact Prod.ext (hf h.1) h.2) hEq
  refine ⟨{
    size := π.size
    size_pos := π.size_pos
    clause := cfun
    depthAt := π.depthAt
    valid := fun k => by
      rcases π.valid k with hax | ⟨u₁, u₂, w, hu₁, hu₂, hv₁, hv₂, hres, hd₁, hd₂⟩
      · obtain ⟨c, hcφ, hc⟩ := List.mem_map.mp hax
        exact Or.inl (by rwa [hrel_inj (hcfun k |>.trans hc.symm)])
      · rw [← hcfun u₁] at hv₁
        rw [← hcfun u₂] at hv₂
        obtain ⟨⟨v₁, b₁⟩, h₁, hm₁⟩ := List.mem_map.mp hv₁
        obtain ⟨⟨v₂, b₂⟩, h₂, hm₂⟩ := List.mem_map.mp hv₂
        simp only [Prod.map, id, Prod.mk.injEq] at hm₁ hm₂
        obtain ⟨rfl, rfl⟩ := hm₁
        obtain ⟨hvEq, rfl⟩ := hm₂
        have hv12 : v₂ = v₁ := hf hvEq
        subst hv12
        refine Or.inr ⟨u₁, u₂, v₂, hu₁, hu₂, h₁, h₂, ?_, hd₁, hd₂⟩
        apply hrel_inj
        rw [Clause.relabel_resolvent hf, hcfun k, hcfun u₁, hcfun u₂, hres]
    root_nil := by
      apply hrel_inj
      rw [hcfun, π.root_nil]
      rfl
  }, hπs, hπd⟩

/-! ### Inductive Width/Depth Derivations and Equivalence with `ResDAG` -/

/-- Inductive resolution derivation of `c` from `φ` with every derived clause satisfying
`measure c ≤ w` and derivation depth at most `d`. -/
inductive DerivesInMeasureDepth (φ : CNF V) (measure : Clause V → ℕ) (w : ℕ) :
    ℕ → Clause V → Prop
  | ax {c : Clause V} {d : ℕ} (hc : c ∈ φ) (hw : measure c ≤ w) :
      DerivesInMeasureDepth φ measure w d c
  | resolve {c₁ c₂ : Clause V} {d₁ d₂ d : ℕ} (v : V)
      (h₁ : DerivesInMeasureDepth φ measure w d₁ c₁)
      (h₂ : DerivesInMeasureDepth φ measure w d₂ c₂)
      (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂)
      (hw : measure (c₁.resolvent c₂ v) ≤ w)
      (hd₁ : d₁ + 1 ≤ d) (hd₂ : d₂ + 1 ≤ d) :
      DerivesInMeasureDepth φ measure w d (c₁.resolvent c₂ v)

/-- Monotonicity of `DerivesInMeasureDepth` in width and depth. -/
theorem DerivesInMeasureDepth.mono {φ : CNF V} {measure : Clause V → ℕ}
    {w w' d d' : ℕ} {c : Clause V}
    (h : DerivesInMeasureDepth φ measure w d c) (hw : w ≤ w') (hd : d ≤ d') :
    DerivesInMeasureDepth φ measure w' d' c := by
  induction h generalizing d' with
  | ax hc hmw => exact .ax hc (hmw.trans hw)
  | resolve v _ _ hv₁ hv₂ hmw hd₁ hd₂ ih₁ ih₂ =>
    exact .resolve v (ih₁ le_rfl) (ih₂ le_rfl) hv₁ hv₂ (hmw.trans hw)
      (hd₁.trans hd) (hd₂.trans hd)

/-- Every clause derived by `DerivesInMeasureDepth` satisfies the measure bound. -/
theorem DerivesInMeasureDepth.measure_le {φ : CNF V} {measure : Clause V → ℕ}
    {w d : ℕ} {c : Clause V} (h : DerivesInMeasureDepth φ measure w d c) :
    measure c ≤ w := by
  cases h with
  | ax _ hw => exact hw
  | resolve _ _ _ _ _ hw _ _ => exact hw

/-- Helper DAG without the empty-clause root requirement, used to flatten inductive derivations. -/
private structure PreResDAG (φ : CNF V) (measure : Clause V → ℕ) (w d : ℕ) (target : Clause V) where
  size : ℕ
  size_pos : 0 < size
  clause : Fin size → Clause V
  depthAt : Fin size → ℕ
  valid : ∀ k : Fin size, clause k ∈ φ ∨
    ∃ (u₁ u₂ : Fin size) (v : V),
      u₁.val < k.val ∧ u₂.val < k.val ∧
      (v, true) ∈ clause u₁ ∧ (v, false) ∈ clause u₂ ∧
      clause k = (clause u₁).resolvent (clause u₂) v ∧
      depthAt u₁ + 1 ≤ depthAt k ∧ depthAt u₂ + 1 ≤ depthAt k
  measure_le : ∀ k : Fin size, measure (clause k) ≤ w
  root_eq : clause ⟨size - 1, Nat.sub_lt size_pos Nat.one_pos⟩ = target
  root_depth_le : depthAt ⟨size - 1, Nat.sub_lt size_pos Nat.one_pos⟩ ≤ d

private theorem PreResDAG.nonempty_ofDerives {φ : CNF V} {measure : Clause V → ℕ}
    {w d : ℕ} {c : Clause V} (h : DerivesInMeasureDepth φ measure w d c) :
    Nonempty (PreResDAG φ measure w d c) := by
  induction h with
  | @ax c d hc hw =>
    exact ⟨{
      size := 1
      size_pos := Nat.one_pos
      clause := fun _ => c
      depthAt := fun _ => 0
      valid := fun _ => Or.inl hc
      measure_le := fun _ => hw
      root_eq := rfl
      root_depth_le := Nat.zero_le d
    }⟩
  | @resolve c₁ c₂ d₁ d₂ d v _ _ hv₁ hv₂ hw hd₁ hd₂ ih₁ ih₂ =>
    obtain ⟨p₁⟩ := ih₁
    obtain ⟨p₂⟩ := ih₂
    let N := p₁.size + p₂.size + 1
    let cl : Fin N → Clause V := fun k =>
      if h₁ : k.val < p₁.size then p₁.clause ⟨k.val, h₁⟩
      else if h₂ : k.val < p₁.size + p₂.size then p₂.clause ⟨k.val - p₁.size, by omega⟩
      else c₁.resolvent c₂ v
    let dp : Fin N → ℕ := fun k =>
      if h₁ : k.val < p₁.size then p₁.depthAt ⟨k.val, h₁⟩
      else if h₂ : k.val < p₁.size + p₂.size then p₂.depthAt ⟨k.val - p₁.size, by omega⟩
      else d
    refine ⟨{
      size := N
      size_pos := by omega
      clause := cl
      depthAt := dp
      valid := fun k => by
        by_cases h₁ : k.val < p₁.size
        · simp only [cl, dp, h₁, ↓reduceDIte]
          rcases p₁.valid ⟨k.val, h₁⟩ with hax | ⟨u₁, u₂, u, hu₁, hu₂, hv₁', hv₂', hres, hdu₁, hdu₂⟩
          · exact Or.inl hax
          · refine Or.inr ⟨⟨u₁.val, by omega⟩, ⟨u₂.val, by omega⟩, u, hu₁, hu₂, ?_, ?_, ?_, ?_, ?_⟩
            · simp [u₁.isLt, hv₁']
            · simp [u₂.isLt, hv₂']
            · simp [u₁.isLt, u₂.isLt, hres]
            · simp [u₁.isLt, hdu₁]
            · simp [u₂.isLt, hdu₂]
        · by_cases h₂ : k.val < p₁.size + p₂.size
          · simp only [cl, dp, h₁, h₂, ↓reduceDIte]
            rcases p₂.valid ⟨k.val - p₁.size, by omega⟩ with
              hax | ⟨u₁, u₂, u, hu₁, hu₂, hv₁', hv₂', hres, hdu₁, hdu₂⟩
            · exact Or.inl hax
            · dsimp at hu₁ hu₂
              let a₁ : Fin N := ⟨p₁.size + u₁.val, by omega⟩
              let a₂ : Fin N := ⟨p₁.size + u₂.val, by omega⟩
              have ha₁_not : ¬ a₁.val < p₁.size := by simp [a₁]
              have ha₂_not : ¬ a₂.val < p₁.size := by simp [a₂]
              have ha₁_lt : a₁.val < p₁.size + p₂.size := by simp [a₁]
              have ha₂_lt : a₂.val < p₁.size + p₂.size := by simp [a₂]
              have ha₁_k : a₁.val < k.val := by simp [a₁]; omega
              have ha₂_k : a₂.val < k.val := by simp [a₂]; omega
              have e₁ : a₁.val - p₁.size = u₁.val := by simp [a₁]
              have e₂ : a₂.val - p₁.size = u₂.val := by simp [a₂]
              refine Or.inr ⟨a₁, a₂, u, ha₁_k, ha₂_k, ?_, ?_, ?_, ?_, ?_⟩
              · simp only [ha₁_not, ha₁_lt, ↓reduceDIte]; simpa [e₁] using hv₁'
              · simp only [ha₂_not, ha₂_lt, ↓reduceDIte]; simpa [e₂] using hv₂'
              · simp only [ha₁_not, ha₂_not, ha₁_lt, ha₂_lt, ↓reduceDIte]
                simpa [e₁, e₂] using hres
              · simp only [ha₁_not, ha₁_lt, ↓reduceDIte]; simpa [e₁] using hdu₁
              · simp only [ha₂_not, ha₂_lt, ↓reduceDIte]; simpa [e₂] using hdu₂
          · simp only [cl, dp, h₁, h₂, ↓reduceDIte]
            let r₁ : Fin N := ⟨p₁.size - 1, by omega⟩
            let r₂ : Fin N := ⟨p₁.size + (p₂.size - 1), by omega⟩
            have hr₁ : r₁.val < p₁.size := by simp [r₁, p₁.size_pos]
            have hr₂_not : ¬ r₂.val < p₁.size := by simp [r₂]
            have hr₂_lt : r₂.val < p₁.size + p₂.size := by simp [r₂, p₂.size_pos]
            have e₂ : r₂.val - p₁.size = p₂.size - 1 := by simp [r₂]
            refine Or.inr ⟨r₁, r₂, v, by simp [r₁]; omega, by simp [r₂]; omega, ?_, ?_, ?_, ?_, ?_⟩
            · simp only [hr₁, ↓reduceDIte]
              simpa [r₁, p₁.root_eq] using hv₁
            · simp only [hr₂_not, hr₂_lt, ↓reduceDIte]
              simpa [e₂, p₂.root_eq] using hv₂
            · simp only [hr₁, hr₂_not, hr₂_lt, ↓reduceDIte]
              simp [r₁, e₂, p₁.root_eq, p₂.root_eq]
            · simp only [hr₁, ↓reduceDIte]
              exact (Nat.add_le_add_right p₁.root_depth_le 1).trans hd₁
            · simp only [hr₂_not, hr₂_lt, ↓reduceDIte]
              simpa [e₂] using (Nat.add_le_add_right p₂.root_depth_le 1).trans hd₂
      measure_le := fun k => by
        simp only [cl]
        split_ifs with h₁ h₂
        · exact p₁.measure_le _
        · exact p₂.measure_le _
        · exact hw
      root_eq := by
        have h1 : ¬ N - 1 < p₁.size := by omega
        have h2 : ¬ N - 1 < p₁.size + p₂.size := by omega
        simp [cl, h1, h2]
      root_depth_le := by
        have h1 : ¬ N - 1 < p₁.size := by omega
        have h2 : ¬ N - 1 < p₁.size + p₂.size := by omega
        simp [dp, h1, h2]
    }⟩

/-- Every `DerivesInMeasureDepth` derivation of `[]` flattens to a `ResDAG` satisfying the
same measure and depth bounds. -/
theorem DerivesInMeasureDepth.exists_resDAG {φ : CNF V} {measure : Clause V → ℕ} {w d : ℕ}
    (h : DerivesInMeasureDepth φ measure w d []) :
    ∃ π : ResDAG φ, (∀ k, measure (π.clause k) ≤ w) ∧ π.depth ≤ d := by
  obtain ⟨p⟩ := PreResDAG.nonempty_ofDerives h
  exact ⟨⟨p.size, p.size_pos, p.clause, p.depthAt, p.valid, p.root_eq⟩,
    p.measure_le, p.root_depth_le⟩

/-- Conversely, every `ResDAG` yields a `DerivesInMeasureDepth` derivation of every node. -/
theorem ResDAG.toDerivesInMeasureDepth {φ : CNF V} {measure : Clause V → ℕ} {w : ℕ}
    (π : ResDAG φ) (hw : ∀ k, measure (π.clause k) ≤ w) (k : Fin π.size) :
    DerivesInMeasureDepth φ measure w (π.depthAt k) (π.clause k) := by
  induction hkn : k.val using Nat.strong_induction_on generalizing k with
  | ind m ih =>
    rcases π.valid k with hax | ⟨u₁, u₂, v, hu₁, hu₂, hv₁, hv₂, hres, hd₁, hd₂⟩
    · exact .ax hax (hw k)
    · rw [hres]
      exact .resolve v (ih u₁.val (hkn ▸ hu₁) u₁ rfl) (ih u₂.val (hkn ▸ hu₂) u₂ rfl)
        hv₁ hv₂ (hres ▸ hw k) hd₁ hd₂

/-- Inductive derivation of `c` in width `w` and depth `d`. -/
abbrev DerivesInWidthDepth (φ : CNF V) (w d : ℕ) (c : Clause V) : Prop :=
  DerivesInMeasureDepth φ Clause.width w d c

/-- Equivalence between `RefutableInWidthDepth` and `DerivesInWidthDepth _ _ _ []`. -/
theorem refutableInWidthDepth_iff_derives {φ : CNF V} {w d : ℕ} :
    RefutableInWidthDepth φ w d ↔ DerivesInWidthDepth φ w d [] := by
  constructor
  · rintro ⟨π, hπw, hπd⟩
    have hroot := π.toDerivesInMeasureDepth
      (fun k => (π.clause_width_le k).trans hπw) ⟨π.size - 1, Nat.sub_lt π.size_pos Nat.one_pos⟩
    rw [π.root_nil] at hroot
    exact hroot.mono le_rfl hπd
  · intro h
    obtain ⟨π, hπw, hπd⟩ := h.exists_resDAG
    exact ⟨π, Finset.sup_le fun k _ => hπw k, hπd⟩

/-! ### Depth-Bounded Existential Pebble Game -/

/-- A depth-bounded Duplicator strategy with `k` pebbles lasting `D` single-variable extension
steps: `Mem t σ d` holds when `(σ, d)` can survive `t` more extension steps without falsifying
any clause of `φ`. -/
structure BoundedDuplicatorStrategy (φ : CNF V) (k D : ℕ) where
  /-- Set of surviving positions `(t, σ, d)`: `σ` read on `d` survives `t` extension steps. -/
  memSet : Set (ℕ × (V → Bool) × Finset V)
  /-- The empty assignment survives `D` steps. -/
  empty_mem : ∀ σ : V → Bool, (D, σ, ∅) ∈ memSet
  /-- Monotonicity in remaining step budget. -/
  mono_step {t₁ t₂ : ℕ} {σ : V → Bool} {d : Finset V} :
    t₁ ≤ t₂ → (t₂, σ, d) ∈ memSet → (t₁, σ, d) ∈ memSet
  /-- Every position uses at most `k` pebbles. -/
  card_le {t : ℕ} {σ : V → Bool} {d : Finset V} : (t, σ, d) ∈ memSet → #d ≤ k
  /-- Positions are closed under restriction. -/
  restrict {t : ℕ} {σ : V → Bool} {d e : Finset V} :
    (t, σ, d) ∈ memSet → e ⊆ d → (t, σ, e) ∈ memSet
  /-- Congruence on the pebbled variables. -/
  congr {t : ℕ} {σ τ : V → Bool} {d : Finset V} :
    (t, σ, d) ∈ memSet → (∀ x ∈ d, τ x = σ x) → (t, τ, d) ∈ memSet
  /-- A position with budget `t + 1` on fewer than `k` variables extends to any variable with
  budget `t`. -/
  extend {t : ℕ} {σ : V → Bool} {d : Finset V} :
    (t + 1, σ, d) ∈ memSet → #d < k → ∀ v : V,
      ∃ τ : V → Bool, (∀ x ∈ d, τ x = σ x) ∧ (t, τ, insert v d) ∈ memSet
  /-- No position falsifies a clause of `φ`. -/
  not_falsifies {t : ℕ} {σ : V → Bool} {d : Finset V} :
    (t, σ, d) ∈ memSet → ∀ c ∈ φ, ¬ CNF.Falsifies σ d c

/-- Membership predicate of a `BoundedDuplicatorStrategy`. -/
@[expose] def BoundedDuplicatorStrategy.Mem {φ : CNF V} {k D : ℕ}
    (S : BoundedDuplicatorStrategy φ k D) (t : ℕ) (σ : V → Bool) (d : Finset V) : Prop :=
  (t, σ, d) ∈ S.memSet

/-- Extending a `BoundedDuplicatorStrategy` position along an entire set `e` of variables costs
at most `#(e \ d)` steps. -/
theorem BoundedDuplicatorStrategy.exists_extend_union {φ : CNF V} {k D : ℕ}
    (S : BoundedDuplicatorStrategy φ k D) {t : ℕ} {σ : V → Bool} {d : Finset V}
    (hσ : S.Mem t σ d) (e : Finset V) (hcard : #(d ∪ e) ≤ k) (hsteps : #(e \ d) ≤ t) :
    ∃ σ' : V → Bool, S.Mem (t - #(e \ d)) σ' (d ∪ e) ∧ ∀ x ∈ d, σ' x = σ x := by
  have hsub_eq : d ∪ (e \ d) = d ∪ e := Finset.union_sdiff_self_eq_union
  rw [← hsub_eq] at hcard ⊢
  generalize hs : e \ d = s at hcard hsteps ⊢
  have hdisj : Disjoint d s := by rw [← hs]; exact Finset.disjoint_sdiff
  clear hsub_eq hs e
  induction s using Finset.induction_on generalizing t σ with
  | empty =>
    refine ⟨σ, ?_, fun _ _ => rfl⟩
    simpa using hσ
  | @insert x s hxs ih =>
    have hx_not_d : x ∉ d := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self x s)
    have hdisj' : Disjoint d s :=
      Finset.disjoint_of_subset_right (Finset.subset_insert x s) hdisj
    have hcard_ins : #(insert x s) = #s + 1 := Finset.card_insert_of_notMem hxs
    have hx_not_ds : x ∉ d ∪ s := by simp [hx_not_d, hxs]
    have hcard_ds : #(d ∪ s) < k := by
      rw [Finset.union_insert, Finset.card_insert_of_notMem hx_not_ds] at hcard
      omega
    obtain ⟨σ₁, hσ₁, hag₁⟩ := ih hσ (le_of_lt hcard_ds) (by omega) hdisj'
    have hstep_pos : 1 ≤ t - #s := by omega
    have hσ₁' : S.Mem ((t - #s - 1) + 1) σ₁ (d ∪ s) := by
      have : (t - #s - 1) + 1 = t - #s := by omega
      rwa [this]
    obtain ⟨τ, hτag, hτmem⟩ := S.extend hσ₁' hcard_ds x
    have hsub_arith : t - #s - 1 = t - #(insert x s) := by omega
    rw [hsub_arith] at hτmem
    refine ⟨τ, ?_, fun y hy => (hτag y (Finset.mem_union_left s hy)).trans (hag₁ y hy)⟩
    rwa [Finset.union_insert]

private theorem width_le_of_falsifies' {σ : V → Bool} {d : Finset V} {c : Clause V}
    (h : CNF.Falsifies σ d c) : c.width ≤ #d := by
  refine Finset.card_le_card_of_injOn Prod.fst (fun l hl => (h l (List.mem_toFinset.1 hl)).1) ?_
  rintro ⟨v, b₁⟩ hl₁ ⟨_, b₂⟩ hl₂ (rfl : v = _)
  have h₁ := (h _ (List.mem_toFinset.1 hl₁)).2
  have h₂ := (h _ (List.mem_toFinset.1 hl₂)).2
  cases hσ : σ v <;> cases b₁ <;> cases b₂ <;> simp_all

private theorem falsifies_update' {σ : V → Bool} {d : Finset V} {x : V} {b : Bool} {c : Clause V}
    (h : CNF.Falsifies (Function.update σ x b) (insert x d) c) {l : Literal V} (hl : l ∈ c)
    (hlx : l ≠ (x, !b)) : l.1 ∈ d ∧ σ l.1 ≠ l.2 := by
  rcases l with ⟨v, b'⟩
  obtain ⟨h₁, h₂⟩ := h (v, b') hl
  obtain rfl | hv := eq_or_ne v x
  · cases b <;> cases b' <;> simp_all
  · exact ⟨(Finset.mem_insert.1 h₁).resolve_left hv, by rwa [Function.update_of_ne hv] at h₂⟩

/-- Depth-bounded existential pebble characterization: if `φ` has no clause of width `w + 1` and
no resolution refutation of width `w` and depth `D`, then Duplicator has a `(w + 1)`-pebble
strategy lasting `D` steps. -/
def BoundedDuplicatorStrategy.ofNotRefutableInWidthDepth {φ : CNF V} {w D : ℕ}
    (hk : ∀ c ∈ φ, c.width ≠ w + 1) (h : ¬ RefutableInWidthDepth φ w D) :
    BoundedDuplicatorStrategy φ (w + 1) D where
  memSet := {p | #p.2.2 ≤ w + 1 ∧
    ∀ c, DerivesInWidthDepth φ w p.1 c → ¬ CNF.Falsifies p.2.1 p.2.2 c}
  empty_mem σ := by
    refine ⟨Nat.zero_le _, fun c hc hf => ?_⟩
    have hnil : c = [] := List.eq_nil_iff_forall_not_mem.mpr fun l hl => by
      simpa using (hf l hl).1
    subst hnil
    exact h (refutableInWidthDepth_iff_derives.mpr hc)
  mono_step hle hmem :=
    ⟨hmem.1, fun c hc => hmem.2 c (hc.mono le_rfl hle)⟩
  card_le hmem := hmem.1
  restrict hmem hed :=
    ⟨(Finset.card_le_card hed).trans hmem.1,
      fun c hc hf => hmem.2 c hc fun l hl => ⟨hed (hf l hl).1, (hf l hl).2⟩⟩
  congr hmem hστ :=
    ⟨hmem.1, fun c hc hf => hmem.2 c hc (hf.congr fun x hx => (hστ x hx).symm)⟩
  extend {t σ d} hmem hd v := by
    by_cases hv : v ∈ d
    · refine ⟨σ, fun _ _ => rfl, ?_⟩
      rw [Finset.insert_eq_of_mem hv]
      exact ⟨hmem.1, fun c hc => hmem.2 c (hc.mono le_rfl (Nat.le_succ t))⟩
    · have hdw : #d ≤ w := Nat.lt_succ_iff.mp hd
      have hex : ∃ b : Bool, ∀ c, DerivesInWidthDepth φ w t c →
          ¬ CNF.Falsifies (Function.update σ v b) (insert v d) c := by
        by_contra hne
        have hb (b : Bool) : ∃ c, DerivesInWidthDepth φ w t c ∧
            CNF.Falsifies (Function.update σ v b) (insert v d) c ∧ (v, !b) ∈ c := by
          by_contra hc
          refine hne ⟨b, fun c hwc hf => hc ⟨c, hwc, hf, ?_⟩⟩
          by_contra hv'
          exact hmem.2 c (hwc.mono le_rfl (Nat.le_succ t)) fun l hl =>
            falsifies_update' hf hl fun he => hv' (he ▸ hl)
        obtain ⟨c₀, hc₀, hf₀, hv₀⟩ := hb false
        obtain ⟨c₁, hc₁, hf₁, hv₁⟩ := hb true
        have hf : CNF.Falsifies σ d (c₀.resolvent c₁ v) := fun l hl =>
          (Clause.mem_resolvent.mp hl).elim
            (fun ⟨hl, hne'⟩ => falsifies_update' hf₀ hl hne')
            (fun ⟨hl, hne'⟩ => falsifies_update' hf₁ hl hne')
        have hwres : (c₀.resolvent c₁ v).width ≤ w := (width_le_of_falsifies' hf).trans hdw
        exact hmem.2 _ (.resolve v hc₀ hc₁ hv₀ hv₁ hwres le_rfl le_rfl) hf
      obtain ⟨b, hb⟩ := hex
      refine ⟨Function.update σ v b,
        fun x hx => Function.update_of_ne (fun (h : x = v) => hv (h ▸ hx)) _ _, ?_, hb⟩
      rw [Finset.card_insert_of_notMem hv]
      exact hd
  not_falsifies hmem c hc hf := by
    have hcw : c.width ≤ w :=
      Nat.le_of_lt_succ (lt_of_le_of_ne ((width_le_of_falsifies' hf).trans hmem.1) (hk c hc))
    exact hmem.2 c (.ax hc hcw) hf

end ResDAG

/-! ### Block Index-Width and the Symbol-Query Prover–Adversary Game -/

section IndexWidth

variable {n m : ℕ}

/-- The set of block indices `i : Fin n` mentioned by a clause over `Fin n × Fin m`. -/
@[expose] def clauseIndices (c : Clause (Fin n × Fin m)) : Finset (Fin n) :=
  c.toFinset.image fun l => l.1.1

/-- The **index-width** of a clause over `Fin n × Fin m`: the number of distinct block indices
mentioned. -/
@[expose] def clauseIndexWidth (c : Clause (Fin n × Fin m)) : ℕ :=
  (clauseIndices c).card

/-- A partial symbol assignment `(ρ, I)` falsifies a clause `c` over `Fin n × Fin m`. -/
@[expose] def SymbolFalsifies (ρ : Fin n → Fin m → Bool) (I : Finset (Fin n))
    (c : Clause (Fin n × Fin m)) : Prop :=
  ∀ l ∈ c, l.1.1 ∈ I ∧ ρ l.1.1 l.1.2 ≠ l.2

/-- Every clause falsified on `I` has index-width at most `#I`. -/
theorem clauseIndexWidth_le_of_symbolFalsifies {ρ : Fin n → Fin m → Bool} {I : Finset (Fin n)}
    {c : Clause (Fin n × Fin m)} (h : SymbolFalsifies ρ I c) :
    clauseIndexWidth c ≤ #I := by
  refine Finset.card_le_card fun i hi => ?_
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hi
  exact (h l (List.mem_toFinset.mp hl)).1

/-- `SymbolFalsifies` is preserved by enlarging the domain `I`. -/
theorem SymbolFalsifies.mono {ρ : Fin n → Fin m → Bool} {I J : Finset (Fin n)}
    {c : Clause (Fin n × Fin m)} (h : SymbolFalsifies ρ I c) (hIJ : I ⊆ J) :
    SymbolFalsifies ρ J c :=
  fun l hl => ⟨hIJ (h l hl).1, (h l hl).2⟩

/-- `SymbolFalsifies` depends only on `ρ` on `I`. -/
theorem SymbolFalsifies.congr {ρ ρ' : Fin n → Fin m → Bool} {I : Finset (Fin n)}
    {c : Clause (Fin n × Fin m)} (h : SymbolFalsifies ρ I c)
    (hcon : ∀ i ∈ I, ρ' i = ρ i) : SymbolFalsifies ρ' I c := by
  intro l hl
  obtain ⟨hi, hne⟩ := h l hl
  exact ⟨hi, by rw [hcon l.1.1 hi]; exact hne⟩

/-- Inductive derivation of `c` in index-width `w` and depth `d`. -/
abbrev DerivesInIndexWidthDepth (φ : CNF (Fin n × Fin m)) (w d : ℕ)
    (c : Clause (Fin n × Fin m)) : Prop :=
  DerivesInMeasureDepth φ clauseIndexWidth w d c

/-- `φ` admits a resolution DAG refutation of index-width at most `w` and depth at most `d`. -/
@[expose] def RefutableInIndexWidthDepth (φ : CNF (Fin n × Fin m)) (w d : ℕ) : Prop :=
  ∃ π : ResDAG φ, (∀ k, clauseIndexWidth (π.clause k) ≤ w) ∧ π.depth ≤ d

/-- Equivalence between `RefutableInIndexWidthDepth` and `DerivesInIndexWidthDepth _ _ _ []`. -/
theorem refutableInIndexWidthDepth_iff_derives {φ : CNF (Fin n × Fin m)} {w d : ℕ} :
    RefutableInIndexWidthDepth φ w d ↔ DerivesInIndexWidthDepth φ w d [] := by
  constructor
  · rintro ⟨π, hπw, hπd⟩
    have hroot := π.toDerivesInMeasureDepth hπw ⟨π.size - 1, Nat.sub_lt π.size_pos Nat.one_pos⟩
    rw [π.root_nil] at hroot
    exact hroot.mono le_rfl hπd
  · intro h
    exact h.exists_resDAG

/-- A winning top-down Prover strategy in the symbol-query Prover–Adversary game on `φ` using
memory at most `W` (indices simultaneously remembered) and at most `T` symbol queries. -/
inductive ProverStrategy (φ : CNF (Fin n × Fin m)) (W : ℕ) :
    ℕ → (Fin n → Fin m → Bool) → Finset (Fin n) → Prop
  | leaf {T : ℕ} {ρ : Fin n → Fin m → Bool} {I : Finset (Fin n)} (hI : #I ≤ W)
      (c : Clause (Fin n × Fin m)) (hc : c ∈ φ) (hf : SymbolFalsifies ρ I c) :
      ProverStrategy φ W T ρ I
  | forget {T : ℕ} {ρ : Fin n → Fin m → Bool} {I I' : Finset (Fin n)}
      (hsub : I' ⊆ I) (hnext : ProverStrategy φ W T ρ I') :
      ProverStrategy φ W T ρ I
  | query {T T' : ℕ} {ρ : Fin n → Fin m → Bool} {I : Finset (Fin n)} (i : Fin n)
      (hcard : #(insert i I) ≤ W) (hT : T' + 1 ≤ T)
      (hnext : ∀ b : Fin m → Bool, ProverStrategy φ W T' (Function.update ρ i b) (insert i I)) :
      ProverStrategy φ W T ρ I

/-- Monotonicity of `ProverStrategy` in the query budget `T`. -/
theorem ProverStrategy.mono_rounds {φ : CNF (Fin n × Fin m)} {W T₁ T₂ : ℕ}
    {ρ : Fin n → Fin m → Bool} {I : Finset (Fin n)}
    (h : ProverStrategy φ W T₁ ρ I) (hle : T₁ ≤ T₂) : ProverStrategy φ W T₂ ρ I := by
  induction h generalizing T₂ with
  | leaf hI c hc hf => exact .leaf hI c hc hf
  | forget hsub _ ih => exact .forget hsub (ih hle)
  | query i hcard hT _ ih => exact .query i hcard (hT.trans hle) (fun b => ih b le_rfl)

/-- Helper: resolving over the remaining `k` bits of block `i` turns a family of clauses
falsified under all extensions of bits `0..(m - k - 1)` into a single clause falsified when
bits `0..(m - k - 1)` are fixed. -/
private theorem resolve_block_bits {φ : CNF (Fin n × Fin m)} {W d : ℕ}
    {ρ : Fin n → Fin m → Bool} {I : Finset (Fin n)} (i : Fin n) (hcard : #(insert i I) ≤ W) :
    ∀ (k : ℕ), k ≤ m → ∀ (b₀ : Fin m → Bool),
      (∀ b : Fin m → Bool, (∀ j : Fin m, j.val < m - k → b j = b₀ j) →
        ∃ c, DerivesInIndexWidthDepth φ W d c ∧
          SymbolFalsifies (Function.update ρ i b) (insert i I) c) →
      ∃ c, DerivesInIndexWidthDepth φ W (d + k) c ∧
        (∀ l ∈ c, l.1.1 ∈ insert i I ∧
          (l.1.1 ≠ i → ρ l.1.1 l.1.2 ≠ l.2) ∧
          (l.1.1 = i → l.1.2.val < m - k ∧ b₀ l.1.2 ≠ l.2)) := by
  intro k
  induction k with
  | zero =>
    intro _ b₀ h
    obtain ⟨c, hc, hf⟩ := h b₀ (fun _ _ => rfl)
    refine ⟨c, hc, fun l hl => ?_⟩
    obtain ⟨hi, hne⟩ := hf l hl
    refine ⟨hi, fun hne_i => ?_, fun heq_i => ?_⟩
    · simpa [Function.update_of_ne hne_i] using hne
    · refine ⟨by omega, ?_⟩
      simpa [heq_i] using hne
  | succ k ih =>
    intro hk b₀ h
    let j : Fin m := ⟨m - (k + 1), by omega⟩
    let bF : Fin m → Bool := Function.update b₀ j false
    let bT : Fin m → Bool := Function.update b₀ j true
    have hF : ∀ b : Fin m → Bool, (∀ j' : Fin m, j'.val < m - k → b j' = bF j') →
        ∃ c, DerivesInIndexWidthDepth φ W d c ∧
          SymbolFalsifies (Function.update ρ i b) (insert i I) c := by
      intro b hb
      apply h b
      intro j' hj'
      have hlt : j'.val < m - k := by omega
      have hne : j' ≠ j := fun heq => by
        have hval := congrArg Fin.val heq
        dsimp [j] at hval
        omega
      simpa [bF, Function.update_of_ne hne] using hb j' hlt
    have hT : ∀ b : Fin m → Bool, (∀ j' : Fin m, j'.val < m - k → b j' = bT j') →
        ∃ c, DerivesInIndexWidthDepth φ W d c ∧
          SymbolFalsifies (Function.update ρ i b) (insert i I) c := by
      intro b hb
      apply h b
      intro j' hj'
      have hlt : j'.val < m - k := by omega
      have hne : j' ≠ j := fun heq => by
        have hval := congrArg Fin.val heq
        dsimp [j] at hval
        omega
      simpa [bT, Function.update_of_ne hne] using hb j' hlt
    obtain ⟨cF, hcF, hfF⟩ := ih (by omega) bF hF
    obtain ⟨cT, hcT, hfT⟩ := ih (by omega) bT hT
    have hcheck (c : Clause (Fin n × Fin m)) (val : Bool)
        (hf : ∀ l ∈ c, l.1.1 ∈ insert i I ∧ (l.1.1 ≠ i → ρ l.1.1 l.1.2 ≠ l.2) ∧
          (l.1.1 = i → l.1.2.val < m - k ∧ Function.update b₀ j val l.1.2 ≠ l.2))
        {l : Literal (Fin n × Fin m)} (hl : l ∈ c) (hne_lit : l ≠ ((i, j), !val)) :
        l.1.1 ∈ insert i I ∧ (l.1.1 ≠ i → ρ l.1.1 l.1.2 ≠ l.2) ∧
          (l.1.1 = i → l.1.2.val < m - (k + 1) ∧ b₀ l.1.2 ≠ l.2) := by
      obtain ⟨hmem, hne_i, heq_i⟩ := hf l hl
      refine ⟨hmem, hne_i, fun hi => ?_⟩
      obtain ⟨hlt, hval⟩ := heq_i hi
      by_cases hj : l.1.2 = j
      · exfalso
        have hpol : l.2 = !val := by
          rw [hj, Function.update_self] at hval
          cases val <;> cases hpol' : l.2 <;> simp_all
        exact hne_lit (Prod.ext (Prod.ext hi hj) hpol)
      · have hlt' : l.1.2.val < m - (k + 1) := by
          have : l.1.2.val ≠ j.val := fun he => hj (Fin.ext he)
          dsimp [j] at this
          omega
        rw [Function.update_of_ne hj] at hval
        exact ⟨hlt', hval⟩
    by_cases h1 : ((i, j), true) ∈ cF
    · by_cases h2 : ((i, j), false) ∈ cT
      · have hfR : ∀ l ∈ cF.resolvent cT (i, j), l.1.1 ∈ insert i I ∧
            (l.1.1 ≠ i → ρ l.1.1 l.1.2 ≠ l.2) ∧
            (l.1.1 = i → l.1.2.val < m - (k + 1) ∧ b₀ l.1.2 ≠ l.2) := by
          intro l hl
          rcases Clause.mem_resolvent.mp hl with ⟨hl', hne⟩ | ⟨hl', hne⟩
          · exact hcheck cF false hfF hl' hne
          · exact hcheck cT true hfT hl' hne
        have hwR : clauseIndexWidth (cF.resolvent cT (i, j)) ≤ W := by
          have hsub : clauseIndices (cF.resolvent cT (i, j)) ⊆ insert i I := by
            intro idx hidx
            obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hidx
            exact (hfR l (List.mem_toFinset.mp hl)).1
          exact (Finset.card_le_card hsub).trans hcard
        exact ⟨cF.resolvent cT (i, j),
          .resolve (i, j) hcF hcT h1 h2 hwR (by omega) (by omega), hfR⟩
      · exact ⟨cT, hcT.mono le_rfl (by omega), fun l hl =>
          hcheck cT true hfT hl (fun he => h2 (he ▸ hl))⟩
    · exact ⟨cF, hcF.mono le_rfl (by omega), fun l hl =>
        hcheck cF false hfF hl (fun he => h1 (he ▸ hl))⟩

/-- A `ProverStrategy` from `(ρ, I)` yields an inductive resolution derivation of a clause
falsified by `(ρ, I)` in index-width `≤ W` and depth `≤ T * m`. -/
theorem derives_of_proverStrategy {φ : CNF (Fin n × Fin m)} {W T : ℕ}
    {ρ : Fin n → Fin m → Bool} {I : Finset (Fin n)}
    (h : ProverStrategy φ W T ρ I) :
    ∃ c, DerivesInIndexWidthDepth φ W (T * m) c ∧ SymbolFalsifies ρ I c := by
  induction h with
  | leaf hI c hc hf =>
    exact ⟨c, .ax hc ((clauseIndexWidth_le_of_symbolFalsifies hf).trans hI), hf⟩
  | forget hsub _ ih =>
    obtain ⟨c, hc, hf⟩ := ih
    exact ⟨c, hc, hf.mono hsub⟩
  | @query T T' ρ I i hcard hT _ ih =>
    obtain ⟨c, hc, hf⟩ := resolve_block_bits i hcard m le_rfl (fun _ => false)
      (fun b _ => ih b)
    have hfin : SymbolFalsifies ρ I c := by
      intro l hl
      obtain ⟨hmem, hne_i, heq_i⟩ := hf l hl
      by_cases hi : l.1.1 = i
      · exfalso
        have hlt := (heq_i hi).1
        omega
      · exact ⟨(Finset.mem_insert.mp hmem).resolve_left hi, hne_i hi⟩
    have hdepth : T' * m + m ≤ T * m := by
      have : (T' + 1) * m = T' * m + m := by rw [Nat.add_mul, one_mul]
      rw [← this]
      exact Nat.mul_le_mul_right m hT
    exact ⟨c, hc.mono le_rfl hdepth, hfin⟩

/-- Prover strategies yield bounded index-width and depth resolution refutations. -/
theorem exists_resDAG_of_proverStrategy {φ : CNF (Fin n × Fin m)} {W T : ℕ}
    (h : ProverStrategy φ W T (fun _ _ => false) ∅) :
    RefutableInIndexWidthDepth φ W (T * m) := by
  obtain ⟨c, hc, hf⟩ := derives_of_proverStrategy h
  have hnil : c = [] := List.eq_nil_iff_forall_not_mem.mpr fun l hl => by
    simpa using (hf l hl).1
  subst hnil
  exact refutableInIndexWidthDepth_iff_derives.mpr hc

/-- A single round move by the Prover in the symbol-query game: either forgetting to a subset
`I'` or querying a single index `i`. -/
inductive PlayMove (n : ℕ) where
  /-- Forget all indices outside `I'`. -/
  | forget (I' : Finset (Fin n))
  /-- Query block index `i`. -/
  | query (i : Fin n)

/-- Any `ResDAG` of index-width `≤ W - 1` and depth `≤ D` produces a deterministic memory-`W`
Prover play that reaches a falsified clause of `φ` in at most `2 * D` `PlayMove` rounds against
any Adversary transition function `step`. -/
theorem resDAG_wins_in_two_mul_depth {φ : CNF (Fin n × Fin m)} {W D : ℕ}
    (π : ResDAG φ)
    (hw : ∀ k, clauseIndexWidth (π.clause k) + 1 ≤ W) (hd : π.depth ≤ D)
    {State : Type*}
    (step : State → (Fin n → Fin m → Bool) → Finset (Fin n) → PlayMove n →
      State × (Fin n → Fin m → Bool) × Finset (Fin n))
    (hstep_forget : ∀ s ρ I I', I' ⊆ I →
      (step s ρ I (.forget I')).2 = (ρ, I'))
    (hstep_query : ∀ s ρ I i, ∃ b,
      (step s ρ I (.query i)).2 = (Function.update ρ i b, insert i I))
    (init : State) :
    ∃ (r : ℕ) (s : State) (ρ : Fin n → Fin m → Bool) (I : Finset (Fin n)),
      r ≤ 2 * D ∧
      (∃ c ∈ φ, SymbolFalsifies ρ I c) ∧
      Relation.ReflTransGen
        (fun a b : ℕ × State × (Fin n → Fin m → Bool) × Finset (Fin n) =>
          ∃ mv : PlayMove n,
            (match mv with
             | .forget I' => I' ⊆ a.2.2.2
             | .query i => #(insert i a.2.2.2) ≤ W) ∧
            b.1 = a.1 + 1 ∧ b.2 = step a.2.1 a.2.2.1 a.2.2.2 mv)
        (0, init, fun _ _ => false, ∅) (r, s, ρ, I) := by
  let R := fun a b : ℕ × State × (Fin n → Fin m → Bool) × Finset (Fin n) =>
    ∃ mv : PlayMove n,
      (match mv with
       | .forget I' => I' ⊆ a.2.2.2
       | .query i => #(insert i a.2.2.2) ≤ W) ∧
      b.1 = a.1 + 1 ∧ b.2 = step a.2.1 a.2.2.1 a.2.2.2 mv
  have hwalk : ∀ (k : Fin π.size) (t : ℕ) (s : State) (ρ : Fin n → Fin m → Bool)
      (I : Finset (Fin n)),
      SymbolFalsifies ρ I (π.clause k) →
      ∃ (r : ℕ) (s' : State) (ρ' : Fin n → Fin m → Bool) (I' : Finset (Fin n)),
        r ≤ t + 2 * π.depthAt k ∧
        (∃ c ∈ φ, SymbolFalsifies ρ' I' c) ∧
        Relation.ReflTransGen R (t, s, ρ, I) (r, s', ρ', I') := by
    intro k
    induction hkn : k.val using Nat.strong_induction_on generalizing k with
    | ind idx ih =>
      intro t s ρ I hf
      rcases π.valid k with hax | ⟨u₁, u₂, v, hu₁, hu₂, hv₁, hv₂, hres, hd₁, hd₂⟩
      · exact ⟨t, s, ρ, I, by omega, ⟨π.clause k, hax, hf⟩, .refl⟩
      · let I₀ := clauseIndices (π.clause k)
        have hI₀_sub : I₀ ⊆ I := by
          intro idx hidx
          obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hidx
          exact (hf l (List.mem_toFinset.mp hl)).1
        have hI₀_card : #I₀ + 1 ≤ W := hw k
        let res₁ := step s ρ I (.forget I₀)
        have hres₁_snd : res₁.2 = (ρ, I₀) := hstep_forget s ρ I I₀ hI₀_sub
        have hstep₁ : Relation.ReflTransGen R (t, s, ρ, I) (t + 1, res₁.1, ρ, I₀) := by
          refine .single ⟨.forget I₀, hI₀_sub, rfl, ?_⟩
          exact Prod.ext rfl hres₁_snd.symm
        have hf₀ : SymbolFalsifies ρ I₀ (π.clause k) := fun l hl =>
          ⟨Finset.mem_image.mpr ⟨l, List.mem_toFinset.mpr hl, rfl⟩, (hf l hl).2⟩
        have hgo : ∀ (t₂ : ℕ) (s₂ : State) (ρ₂ : Fin n → Fin m → Bool) (I₂ : Finset (Fin n)),
            t₂ ≤ t + 2 → v.1 ∈ I₂ → SymbolFalsifies ρ₂ I₂ (π.clause k) →
            Relation.ReflTransGen R (t, s, ρ, I) (t₂, s₂, ρ₂, I₂) →
            ∃ (r : ℕ) (s' : State) (ρ' : Fin n → Fin m → Bool) (I' : Finset (Fin n)),
              r ≤ t + 2 * π.depthAt k ∧
              (∃ c ∈ φ, SymbolFalsifies ρ' I' c) ∧
              Relation.ReflTransGen R (t, s, ρ, I) (r, s', ρ', I') := by
          intro t₂ s₂ ρ₂ I₂ ht₂ hvI₂ hf₂ hreach
          cases hval : ρ₂ v.1 v.2
          · have hf₁ : SymbolFalsifies ρ₂ I₂ (π.clause u₁) := by
              intro l hl
              by_cases hlv : l = (v, true)
              · rw [hlv]; exact ⟨hvI₂, by simp [hval]⟩
              · exact hf₂ l (hres ▸ Clause.mem_resolvent.mpr (Or.inl ⟨hl, hlv⟩))
            obtain ⟨r, s', ρ', I', hr, hwin, hreach'⟩ :=
              ih u₁.val (hkn ▸ hu₁) u₁ rfl t₂ s₂ ρ₂ I₂ hf₁
            exact ⟨r, s', ρ', I', by omega, hwin, hreach.trans hreach'⟩
          · have hf₂' : SymbolFalsifies ρ₂ I₂ (π.clause u₂) := by
              intro l hl
              by_cases hlv : l = (v, false)
              · rw [hlv]; exact ⟨hvI₂, by simp [hval]⟩
              · exact hf₂ l (hres ▸ Clause.mem_resolvent.mpr (Or.inr ⟨hl, hlv⟩))
            obtain ⟨r, s', ρ', I', hr, hwin, hreach'⟩ :=
              ih u₂.val (hkn ▸ hu₂) u₂ rfl t₂ s₂ ρ₂ I₂ hf₂'
            exact ⟨r, s', ρ', I', by omega, hwin, hreach.trans hreach'⟩
        by_cases hvI₀ : v.1 ∈ I₀
        · exact hgo (t + 1) res₁.1 ρ I₀ (by omega) hvI₀ hf₀ hstep₁
        · have hins_card : #(insert v.1 I₀) ≤ W := by
            rw [Finset.card_insert_of_notMem hvI₀]; exact hI₀_card
          let res₂ := step res₁.1 ρ I₀ (.query v.1)
          obtain ⟨b, hb⟩ := hstep_query res₁.1 ρ I₀ v.1
          have hstep₂ : Relation.ReflTransGen R (t + 1, res₁.1, ρ, I₀)
              (t + 2, res₂.1, Function.update ρ v.1 b, insert v.1 I₀) := by
            refine .single ⟨.query v.1, hins_card, rfl, ?_⟩
            exact Prod.ext rfl hb.symm
          have hf₂ : SymbolFalsifies (Function.update ρ v.1 b) (insert v.1 I₀) (π.clause k) := by
            intro l hl
            obtain ⟨hli, hlne⟩ := hf₀ l hl
            have hne : l.1.1 ≠ v.1 := fun heq => hvI₀ (heq ▸ hli)
            exact ⟨Finset.mem_insert_of_mem hli, by simpa [Function.update_of_ne hne] using hlne⟩
          exact hgo (t + 2) res₂.1 (Function.update ρ v.1 b) (insert v.1 I₀) (by omega)
            (Finset.mem_insert_self _ _) hf₂ (hstep₁.trans hstep₂)
  let root : Fin π.size := ⟨π.size - 1, Nat.sub_lt π.size_pos Nat.one_pos⟩
  have hroot_f : SymbolFalsifies (fun _ _ => false) ∅ (π.clause root) := by
    rw [π.root_nil]; intro l hl; cases hl
  obtain ⟨r, s', ρ', I', hr, hwin, hreach⟩ := hwalk root 0 init (fun _ _ => false) ∅ hroot_f
  have hd_root : π.depthAt root ≤ D := hd
  exact ⟨r, s', ρ', I', by omega, hwin, hreach⟩

end IndexWidth

end CslibFrontier.Logics.Propositional.Resolution
