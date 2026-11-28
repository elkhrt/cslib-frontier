module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Hastad
public import CslibFrontier.Computability.DecisionTree.Restrict
public import CslibFrontier.Computability.DecisionTree.Switching
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Common decision trees and full-term multi-DNF block encoding

This module defines common partial decision trees (`CommonTree`, `CommonShallow`) for families of
Boolean functions under partial restrictions, proves depth bounds for compositions of
common-shallow families, and develops the invertible full-term multi-DNF block encoding, decoding,
and code-counting bounds underlying multi-switching lemmas.

## Main definitions

* `Cslib.Circuits.Boolean.CommonTree`: common partial decision tree making every function in a
  family `t`-shallow at every leaf.
* `Cslib.Circuits.Boolean.CommonShallow`: existence of a `CommonTree` of depth at most `R`.
* `Cslib.Circuits.Boolean.MultiStep`, `Cslib.Circuits.Boolean.MultiCode`,
  `Cslib.Circuits.Boolean.decodeMultiDNF`: multi-DNF block encoding and decoder combining
  full-term blocks with a final truncated switching block.

## Main results

* `Cslib.Circuits.Boolean.shallow_comp_of_commonShallow`: any Boolean combination of a
  `CommonShallow R t` family of `m₀` functions is `(R + m₀ * t + 1)`-shallow.
* `Cslib.Circuits.Boolean.exists_multiDNF_encoding`: invertible length-`b` multi-DNF encoding.
* `Cslib.Circuits.Boolean.card_multiCode_le`: counting upper bound `G^q * (16 * w)^b` on valid
  multi-DNF codes.
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib Cslib.BitString Cslib.DecisionTree Cslib.Logic.PL Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.Unbounded Finset
open scoped BigOperators

/-! ### Common partial decision trees and composition -/

section CommonTrees

variable {n : ℕ} {ιG : Type*}

/-- A decision tree `T : DecisionTree (Fin n) Unit` is a `t`-shallow common tree for a family of
Boolean functions `f` under restriction `ρ` if it only queries free coordinates of `ρ` and at every
leaf every `f g` is `t`-shallow. -/
@[expose] def CommonTree (t : ℕ) : PartialAssignment (Fin n) → (ιG → BitString n → Bool) →
    DecisionTree (Fin n) Unit → Prop
  | ρ, f, .leaf () => ∀ g, Shallow t ρ (f g)
  | ρ, f, .node v T₀ T₁ => ρ v = none ∧
      CommonTree t (Function.update ρ v (some false)) f T₀ ∧
      CommonTree t (Function.update ρ v (some true)) f T₁

/-- Existence of a common partial decision tree of depth at most `R` making every `f g`
`t`-shallow at every leaf. -/
@[expose] def CommonShallow (R t : ℕ) (ρ : PartialAssignment (Fin n))
    (f : ιG → BitString n → Bool) : Prop :=
  ∃ T : DecisionTree (Fin n) Unit, T.depth ≤ R ∧ CommonTree t ρ f T

theorem commonShallow_of_forall_shallow {R t : ℕ} {ρ : PartialAssignment (Fin n)}
    {f : ιG → BitString n → Bool} (h : ∀ g, Shallow t ρ (f g)) :
    CommonShallow R t ρ f :=
  ⟨.leaf (), Nat.zero_le R, h⟩

theorem commonShallow_of_le {R R' t : ℕ} {ρ : PartialAssignment (Fin n)}
    {f : ιG → BitString n → Bool} (h : CommonShallow R t ρ f) (hRR' : R ≤ R') :
    CommonShallow R' t ρ f :=
  let ⟨T, hd, hT⟩ := h
  ⟨T, hd.trans hRR', hT⟩

private theorem commonTree_restrict_update_eq {t : ℕ} {ρ ρ' : PartialAssignment (Fin n)}
    {f : ιG → BitString n → Bool} {T : DecisionTree (Fin n) Unit} {v : Fin n} {b : Bool}
    (hT : CommonTree t ρ f T) (hv : ρ v ≠ none) :
    T.restrict (Function.update ρ' v (some b)) = T.restrict ρ' := by
  induction T generalizing ρ with
  | leaf _ => rfl
  | node u T₀ T₁ ih₀ ih₁ =>
    obtain ⟨hu, h0, h1⟩ := hT
    have huv : u ≠ v := fun h => hv (h ▸ hu)
    simp only [DecisionTree.restrict, Function.update_of_ne huv]
    cases ρ' u with
    | none =>
      rw [ih₀ h0 (by rw [Function.update_of_ne huv.symm]; exact hv),
        ih₁ h1 (by rw [Function.update_of_ne huv.symm]; exact hv)]
    | some c =>
      cases c
      · exact ih₀ h0 (by rw [Function.update_of_ne huv.symm]; exact hv)
      · exact ih₁ h1 (by rw [Function.update_of_ne huv.symm]; exact hv)

theorem commonTree_restrict {t : ℕ} {ρ ρ' : PartialAssignment (Fin n)}
    {f : ιG → BitString n → Bool} {T : DecisionTree (Fin n) Unit}
    (hT : CommonTree t ρ f T) (hext : ρ'.Extends ρ) :
    CommonTree t ρ' f (T.restrict ρ') := by
  induction T generalizing ρ ρ' with
  | leaf u =>
    cases u
    intro g
    exact (hT g).mono hext
  | node v T₀ T₁ ih₀ ih₁ =>
    obtain ⟨hv, h0, h1⟩ := hT
    simp only [DecisionTree.restrict]
    cases hρ' : ρ' v with
    | none =>
      refine ⟨hρ', ?_, ?_⟩
      · rw [← commonTree_restrict_update_eq h0 (v := v) (b := false) (by simp)]
        exact ih₀ (ρ' := Function.update ρ' v (some false)) h0 (fun i b hi => by
          rcases eq_or_ne i v with rfl | hne
          · rw [Function.update_self] at hi ⊢; exact hi
          · simp only [Function.update_of_ne hne] at hi ⊢; exact hext i b hi)
      · rw [← commonTree_restrict_update_eq h1 (v := v) (b := true) (by simp)]
        exact ih₁ (ρ' := Function.update ρ' v (some true)) h1 (fun i b hi => by
          rcases eq_or_ne i v with rfl | hne
          · rw [Function.update_self] at hi ⊢; exact hi
          · simp only [Function.update_of_ne hne] at hi ⊢; exact hext i b hi)
    | some b =>
      cases b
      · exact ih₀ h0 (fun i c hi => by
          rcases eq_or_ne i v with rfl | hne
          · simp only [Function.update_self, Option.some.injEq] at hi; subst hi; exact hρ'
          · simp only [Function.update_of_ne hne] at hi; exact hext i c hi)
      · exact ih₁ h1 (fun i c hi => by
          rcases eq_or_ne i v with rfl | hne
          · simp only [Function.update_self, Option.some.injEq] at hi; subst hi; exact hρ'
          · simp only [Function.update_of_ne hne] at hi; exact hext i c hi)

theorem commonShallow_mono {R t : ℕ} {ρ ρ' : PartialAssignment (Fin n)}
    {f : ιG → BitString n → Bool} (h : CommonShallow R t ρ f) (hext : ρ'.Extends ρ) :
    CommonShallow R t ρ' f := by
  obtain ⟨T, hd, hT⟩ := h
  exact ⟨T.restrict ρ', (DecisionTree.depth_restrict_le ρ' T).trans hd, commonTree_restrict hT hext⟩

theorem commonShallow_of_update {R t : ℕ} {ρ : PartialAssignment (Fin n)}
    {f : ιG → BitString n → Bool} {v : Fin n} (hv : ρ v = none)
    (h0 : CommonShallow R t (Function.update ρ v (some false)) f)
    (h1 : CommonShallow R t (Function.update ρ v (some true)) f) :
    CommonShallow (R + 1) t ρ f := by
  obtain ⟨T₀, hd₀, hT₀⟩ := h0
  obtain ⟨T₁, hd₁, hT₁⟩ := h1
  refine ⟨.node v T₀ T₁, ?_, hv, hT₀, hT₁⟩
  simp only [DecisionTree.depth_node]
  omega

theorem commonShallow_of_assign {R t : ℕ} {f : ιG → BitString n → Bool}
    (V : Finset (Fin n)) :
    ∀ {ρ : PartialAssignment (Fin n)}, V ⊆ ρ.free →
      (∀ β : BitString n, CommonShallow R t (ρ.assign V β) f) →
      CommonShallow (R + #V) t ρ f := by
  classical
  induction V using Finset.induction_on with
  | empty =>
    intro ρ _ h
    simpa [PartialAssignment.assign, piecewise_empty] using h (fun _ => false)
  | insert v V hv ih =>
    intro ρ hsub h
    have hv_free : ρ v = none := PartialAssignment.mem_free.1 (hsub (mem_insert_self v V))
    rw [card_insert_of_notMem hv, ← Nat.add_assoc]
    refine commonShallow_of_update hv_free ?_ ?_
    · refine ih (fun w hw => ?_) (fun β => ?_)
      · have hwne : w ≠ v := fun heq => hv (heq ▸ hw)
        rw [PartialAssignment.mem_free, Function.update_of_ne hwne]
        exact PartialAssignment.mem_free.1 (hsub (mem_insert_of_mem hw))
      · have heq : PartialAssignment.assign (Function.update ρ v (some false)) V β =
            ρ.assign (insert v V) (Function.update β v false) := by
          funext i
          by_cases hi : i ∈ V
          · have hine : i ≠ v := fun h' => hv (h' ▸ hi)
            simp [hi, hine]
          · rcases eq_or_ne i v with rfl | hine
            · simp [hi]
            · simp [hi, hine]
        rw [heq]
        exact h (Function.update β v false)
    · refine ih (fun w hw => ?_) (fun β => ?_)
      · have hwne : w ≠ v := fun heq => hv (heq ▸ hw)
        rw [PartialAssignment.mem_free, Function.update_of_ne hwne]
        exact PartialAssignment.mem_free.1 (hsub (mem_insert_of_mem hw))
      · have heq : PartialAssignment.assign (Function.update ρ v (some true)) V β =
            ρ.assign (insert v V) (Function.update β v true) := by
          funext i
          by_cases hi : i ∈ V
          · have hine : i ≠ v := fun h' => hv (h' ▸ hi)
            simp [hi, hine]
          · rcases eq_or_ne i v with rfl | hine
            · simp [hi]
            · simp [hi, hine]
        rw [heq]
        exact h (Function.update β v true)

/-- Monadic bind on decision trees: replace each leaf `a` by `k a`. -/
private def dtBind {ι α β : Type*} :
    DecisionTree ι α → (α → DecisionTree ι β) → DecisionTree ι β
  | .leaf a, k => k a
  | .node v t₀ t₁, k => .node v (dtBind t₀ k) (dtBind t₁ k)

private theorem eval_dtBind {ι α β : Type*} (t : DecisionTree ι α) (k : α → DecisionTree ι β)
    (x : ι → Bool) : (dtBind t k).eval x = (k (t.eval x)).eval x := by
  induction t with
  | leaf a => rfl
  | node v t₀ t₁ ih₀ ih₁ => cases hx : x v <;> simp [dtBind, hx, ih₀, ih₁]

private theorem depth_dtBind_le {ι α β : Type*} (t : DecisionTree ι α) (k : α → DecisionTree ι β)
    {d : ℕ} (hk : ∀ a, (k a).depth ≤ d) : (dtBind t k).depth ≤ t.depth + d := by
  induction t with
  | leaf a => simpa [dtBind] using hk a
  | node v t₀ t₁ ih₀ ih₁ => simp only [dtBind, DecisionTree.depth_node]; omega

/-- Sequence `m` Boolean decision trees into a single tree outputting `Fin m → Bool`. -/
private def seqTrees {ι : Type*} :
    {m : ℕ} → (Fin m → DecisionTree ι Bool) → DecisionTree ι (Fin m → Bool)
  | 0, _ => .leaf Fin.elim0
  | _ + 1, ts => dtBind (ts 0) fun b => (seqTrees fun i => ts i.succ).map (Fin.cons b)

private theorem eval_seqTrees {ι : Type*} :
    ∀ {m : ℕ} (ts : Fin m → DecisionTree ι Bool) (x : ι → Bool),
      (seqTrees ts).eval x = fun i => (ts i).eval x
  | 0, _, _ => funext fun i => i.elim0
  | _ + 1, ts, x => by
    funext i
    simp only [seqTrees, eval_dtBind, DecisionTree.eval_map, eval_seqTrees]
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

private theorem depth_seqTrees_le {ι : Type*} :
    ∀ {m : ℕ} (ts : Fin m → DecisionTree ι Bool) {d : ℕ},
      (∀ i, (ts i).depth ≤ d) → (seqTrees ts).depth ≤ m * d
  | 0, _, _, _ => by simp [seqTrees]
  | m + 1, ts, d, hd => by
    have ih := depth_seqTrees_le (fun i => ts i.succ) (fun i => hd i.succ)
    refine (depth_dtBind_le (ts 0) _ (d := m * d) fun b => ?_).trans ?_
    · rw [DecisionTree.depth_map]; exact ih
    · have h0 := hd 0
      rw [Nat.add_mul, one_mul]; omega

/-- If `m₀` Boolean functions have a `CommonShallow R t` tree under `ρ`, then ANY Boolean
combination `comb` of them is `(R + m₀ * t + 1)`-shallow under `ρ`. -/
theorem shallow_comp_of_commonShallow {m₀ R t : ℕ} {ρ : PartialAssignment (Fin n)}
    {f : Fin m₀ → BitString n → Bool} (h : CommonShallow R t ρ f)
    (comb : (Fin m₀ → Bool) → Bool) :
    Shallow (R + m₀ * t + 1) ρ fun x => comb fun c => f c x := by
  obtain ⟨T, hd, hT⟩ := h
  have hbuild : ∀ (T : DecisionTree (Fin n) Unit) (ρ : PartialAssignment (Fin n)),
      CommonTree t ρ f T →
      ∃ T' : DecisionTree (Fin n) Bool,
        (∀ x, T'.eval x = comb fun c => f c (ρ.fill x)) ∧ T'.depth ≤ T.depth + m₀ * t := by
    intro T
    induction T with
    | leaf u =>
      cases u
      intro ρ hleaf
      choose ts hts htd using fun c => (hleaf c).exists_tree
      refine ⟨(seqTrees ts).map comb, fun x => ?_, ?_⟩
      · simp [eval_seqTrees, hts]
      · rw [DecisionTree.depth_map, DecisionTree.depth_leaf, zero_add]
        exact depth_seqTrees_le ts fun c => (htd c).le
    | node v T₀ T₁ ih₀ ih₁ =>
      intro ρ ⟨hv, h0, h1⟩
      obtain ⟨S₀, hS₀e, hS₀d⟩ := ih₀ _ h0
      obtain ⟨S₁, hS₁e, hS₁d⟩ := ih₁ _ h1
      refine ⟨.node v S₀ S₁, fun x => ?_, ?_⟩
      · simp only [DecisionTree.eval_node]
        cases hxv : x v
        · simp only [Bool.cond_false, hS₀e, PartialAssignment.fill_update]
          congr 1; funext c; congr 1
          funext j
          rcases eq_or_ne j v with rfl | hj
          · simp [PartialAssignment.fill_of_eq_none hv, hxv]
          · simp [hj]
        · simp only [Bool.cond_true, hS₁e, PartialAssignment.fill_update]
          congr 1; funext c; congr 1
          funext j
          rcases eq_or_ne j v with rfl | hj
          · simp [PartialAssignment.fill_of_eq_none hv, hxv]
          · simp [hj]
      · simp only [DecisionTree.depth_node]; omega
  obtain ⟨T', hT'e, hT'd⟩ := hbuild T ρ hT
  exact (DecisionTree.complexity_le_depth (t := T') hT'e).trans_lt (by omega)

end CommonTrees

/-! ### Full-term block encoding and decoding for DNFs -/

section FullTermBlock

variable {ι : Type*} [DecidableEq ι]

/-- Full-stage code recording position in term, `x`-value, `β`-value, and end-of-stage bit. -/
private def fullStageCode (t : Term ι) (x β : ι → Bool) :
    List ι → List (ℕ × Bool × Bool × Bool)
  | [] => []
  | v :: W => ((t.map Prod.fst).idxOf v, x v, β v, W.isEmpty) :: fullStageCode t x β W

private theorem length_fullStageCode (t : Term ι) (x β : ι → Bool) (W : List ι) :
    (fullStageCode t x β W).length = W.length := by
  induction W <;> simp_all [fullStageCode]

private theorem fullStageCode_eq_nil_iff {t : Term ι} {x β : ι → Bool} {W : List ι} :
    fullStageCode t x β W = [] ↔ W = [] := by
  cases W <;> simp [fullStageCode]

private theorem fst_lt_of_mem_fullStageCode {t : Term ι} {x β : ι → Bool} {W : List ι}
    (hW : ∀ v ∈ W, v ∈ t.map Prod.fst) {e : ℕ × Bool × Bool × Bool}
    (he : e ∈ fullStageCode t x β W) : e.1 < t.length := by
  induction W with
  | nil => simp [fullStageCode] at he
  | cons v W ih =>
    rcases List.mem_cons.1 he with rfl | he
    · simpa using List.idxOf_lt_length_iff.2 (hW v List.mem_cons_self)
    · exact ih (fun w hw => hW w (List.mem_cons_of_mem _ hw)) he

private theorem satisfying_of_mem_nodup {t : Term ι} (ht : (t.map Prod.fst).Nodup)
    {l : Literal ι} (hl : l ∈ t) : t.satisfying l.1 = l.2 := by
  induction t with
  | nil => simp at hl
  | cons a t ih =>
    obtain ⟨w, c⟩ := a
    obtain ⟨hat, ht⟩ := List.nodup_cons.1 ht
    rcases List.mem_cons.1 hl with rfl | hl'
    · simp [Term.satisfying]
    · simpa [Term.satisfying, List.lookup_cons, beq_eq_false_iff_ne.2 fun h =>
        hat (List.mem_map.2 ⟨l, hl', h⟩)] using ih ht hl'

omit [DecidableEq ι] in
private theorem firstTerm_eq_of_extends_aux {F : DNF ι} {ρ θ : PartialAssignment ι} {t : Term ι}
    (ht : F.firstTerm ρ = some t) (h : θ.Extends ρ) (hθ : ¬ t.FalsifiedBy θ) :
    F.firstTerm θ = some t := by
  rw [DNF.firstTerm, List.find?_eq_some_iff_append] at ht ⊢
  obtain ⟨-, as, bs, rfl, has⟩ := ht
  refine ⟨by simp [hθ], as, bs, rfl, fun a ha => ?_⟩
  have haρ : a.FalsifiedBy ρ := by simpa using has a ha
  simpa using haρ.mono h

private theorem firstTerm_assign_satisfying_full {F : DNF ι} {ρ θ : PartialAssignment ι}
    {t : Term ι} (hF : ∀ u ∈ F, (u.map Prod.fst).Nodup) (ht : F.firstTerm ρ = some t)
    (h : θ.Extends ρ) :
    F.firstTerm (θ.assign (F.queried ρ).toFinset t.satisfying) = some t := by
  refine firstTerm_eq_of_extends_aux ht (fun i b hi => ?_) ?_
  · have hiV : i ∉ (F.queried ρ).toFinset := fun hiV => by
      simp [DNF.free_of_mem_queried (List.mem_toFinset.1 hiV)] at hi
    simpa [hiV] using h i b hi
  · rintro ⟨l, hl, hθ⟩
    by_cases hlV : l.1 ∈ (F.queried ρ).toFinset
    · simp [hlV, satisfying_of_mem_nodup (hF t (List.mem_of_find?_eq_some ht)) hl] at hθ
    · rw [PartialAssignment.assign_of_notMem hlV] at hθ
      cases hρl : ρ l.1 with
      | none =>
        have hmem : l.1 ∈ F.queried ρ := by
          simp only [DNF.queried, ht, Option.map_some, Option.getD_some]
          exact Term.mem_freeVars.2 ⟨l.2, hl, hρl⟩
        exact hlV (List.mem_toFinset.2 hmem)
      | some c =>
        have hnotf : ¬ t.FalsifiedBy ρ := by simpa using List.find?_some ht
        exact hnotf ⟨l, hl, (h _ _ hρl ▸ hθ) ▸ hρl⟩

omit [DecidableEq ι] in
private theorem nodup_queried_aux {F : DNF ι} (hF : ∀ u ∈ F, (u.map Prod.fst).Nodup)
    (ρ : PartialAssignment ι) : (F.queried ρ).Nodup := by
  unfold DNF.queried
  cases ht : F.firstTerm ρ with
  | none => simp
  | some t =>
    simpa [Term.freeVars] using
      ((List.filter_sublist (l := t)).map Prod.fst).nodup (hF t (List.mem_of_find?_eq_some ht))

/-- The set of variables queried by full terms of `F` along `x` starting from `ρ` until at least
`s` variables have been queried. -/
private def blockVars [Fintype ι] (F : DNF ι) (s : ℕ) (ρ : PartialAssignment ι) (x : ι → Bool) :
    Finset ι :=
  if h : s = 0 ∨ F.queried ρ = [] then ∅
  else
    have hq : F.queried ρ ≠ [] := fun h' => h (Or.inr h')
    have := DNF.card_free_assign_lt hq x
    (F.queried ρ).toFinset ∪ blockVars F (s - (F.queried ρ).length)
      (ρ.assign (F.queried ρ).toFinset x) x
termination_by #ρ.free
decreasing_by exact this

private theorem blockVars_of_stop [Fintype ι] {F : DNF ι} {s : ℕ} {ρ : PartialAssignment ι}
    {x : ι → Bool} (h : s = 0 ∨ F.queried ρ = []) : blockVars F s ρ x = ∅ := by
  rw [blockVars, dite_eq_left h]

private theorem blockVars_of_step [Fintype ι] {F : DNF ι} {s : ℕ} {ρ : PartialAssignment ι}
    {x : ι → Bool} (hs : s ≠ 0) (hq : F.queried ρ ≠ []) :
    blockVars F s ρ x =
      (F.queried ρ).toFinset ∪ blockVars F (s - (F.queried ρ).length)
        (ρ.assign (F.queried ρ).toFinset x) x := by
  rw [blockVars, dite_eq_right (by tauto)]

private theorem blockVars_subset_free [Fintype ι] (F : DNF ι) (s : ℕ) (ρ : PartialAssignment ι)
    (x : ι → Bool) : blockVars F s ρ x ⊆ ρ.free := by
  by_cases h : s = 0 ∨ F.queried ρ = []
  · rw [blockVars_of_stop h]; exact empty_subset _
  · push Not at h
    rw [blockVars_of_step h.1 h.2]
    refine union_subset DNF.toFinset_queried_subset_free ?_
    exact (blockVars_subset_free F _ _ x).trans
      (by rw [PartialAssignment.free_assign]; exact sdiff_subset)
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt (fun hq => h (Or.inr hq)) x

private theorem card_blockVars_le_pathLength [Fintype ι] (F : DNF ι) (s : ℕ)
    (ρ : PartialAssignment ι) (x : ι → Bool) : #(blockVars F s ρ x) ≤ F.pathLength ρ x := by
  by_cases h : s = 0 ∨ F.queried ρ = []
  · rw [blockVars_of_stop h]; simp
  · push Not at h
    rw [blockVars_of_step h.1 h.2, DNF.pathLength_of_queried_ne_nil h.2]
    exact (card_union_le _ _).trans (Nat.add_le_add (List.toFinset_card_le _)
      (card_blockVars_le_pathLength F _ _ x))
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt (fun hq => h (Or.inr hq)) x

private theorem le_card_blockVars [Fintype ι] {F : DNF ι} (hF : ∀ u ∈ F, (u.map Prod.fst).Nodup)
    (s : ℕ) (ρ : PartialAssignment ι) (x : ι → Bool) (hs : s ≤ F.pathLength ρ x) :
    s ≤ #(blockVars F s ρ x) := by
  by_cases h0 : s = 0
  · subst h0; exact Nat.zero_le _
  · by_cases hq : F.queried ρ = []
    · rw [DNF.pathLength_of_queried_eq_nil hq] at hs; omega
    · rw [blockVars_of_step h0 hq]
      have hdisj : Disjoint (F.queried ρ).toFinset
          (blockVars F (s - (F.queried ρ).length) (ρ.assign (F.queried ρ).toFinset x) x) := by
        refine disjoint_right.2 fun v hv hv' => ?_
        have hfr := blockVars_subset_free F _ _ x hv
        rw [PartialAssignment.free_assign] at hfr
        exact (mem_sdiff.1 hfr).2 hv'
      rw [card_union_of_disjoint hdisj, List.toFinset_card_of_nodup (nodup_queried_aux hF ρ)]
      rw [DNF.pathLength_of_queried_ne_nil hq] at hs
      have ih := le_card_blockVars hF (s - (F.queried ρ).length)
        (ρ.assign (F.queried ρ).toFinset x) x (by omega)
      omega
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt hq x

/-- Full-term block encoder: given `θ_after` (extending `ρ.assign (blockVars F s ρ x) β`),
overwrites the queried terms with their satisfying assignments and emits the `fullStageCode`
steps. -/
private def blockEncode [Fintype ι] (F : DNF ι) (s : ℕ) (ρ : PartialAssignment ι)
    (x β : ι → Bool) (θ_after : PartialAssignment ι) :
    PartialAssignment ι × List (ℕ × Bool × Bool × Bool) :=
  if h : s = 0 ∨ F.queried ρ = [] then (θ_after, [])
  else
    have hq : F.queried ρ ≠ [] := fun h' => h (Or.inr h')
    have := DNF.card_free_assign_lt hq x
    let res := blockEncode F (s - (F.queried ρ).length)
      (ρ.assign (F.queried ρ).toFinset x) x β θ_after
    (res.1.assign (F.queried ρ).toFinset ((F.firstTerm ρ).getD []).satisfying,
      fullStageCode ((F.firstTerm ρ).getD []) x β (F.queried ρ) ++ res.2)
termination_by #ρ.free
decreasing_by exact this

private theorem blockEncode_of_stop [Fintype ι] {F : DNF ι} {s : ℕ} {ρ : PartialAssignment ι}
    {x β : ι → Bool} {θ_after : PartialAssignment ι} (h : s = 0 ∨ F.queried ρ = []) :
    blockEncode F s ρ x β θ_after = (θ_after, []) := by
  rw [blockEncode, dite_eq_left h]

private theorem blockEncode_of_step [Fintype ι] {F : DNF ι} {s : ℕ} {ρ : PartialAssignment ι}
    {x β : ι → Bool} {θ_after : PartialAssignment ι} (hs : s ≠ 0) (hq : F.queried ρ ≠ []) :
    blockEncode F s ρ x β θ_after =
      ((blockEncode F (s - (F.queried ρ).length) (ρ.assign (F.queried ρ).toFinset x) x β
          θ_after).1.assign (F.queried ρ).toFinset ((F.firstTerm ρ).getD []).satisfying,
        fullStageCode ((F.firstTerm ρ).getD []) x β (F.queried ρ) ++
          (blockEncode F (s - (F.queried ρ).length) (ρ.assign (F.queried ρ).toFinset x) x β
            θ_after).2) := by
  rw [blockEncode, dite_eq_right (by tauto)]

private theorem blockEncode_snd_eq [Fintype ι] (F : DNF ι) (s : ℕ) (ρ : PartialAssignment ι)
    (x β : ι → Bool) (θ₁ θ₂ : PartialAssignment ι) :
    (blockEncode F s ρ x β θ₁).2 = (blockEncode F s ρ x β θ₂).2 := by
  by_cases h : s = 0 ∨ F.queried ρ = []
  · rw [blockEncode_of_stop h, blockEncode_of_stop h]
  · push Not at h
    rw [blockEncode_of_step h.1 h.2, blockEncode_of_step h.1 h.2]
    dsimp only
    rw [blockEncode_snd_eq F _ _ x β θ₁ θ₂]
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt (fun hq => h (Or.inr hq)) x

/-- `blockEncode` only modifies coordinates in `blockVars`. -/
private theorem blockEncode_apply_of_notMem [Fintype ι] (F : DNF ι) (s : ℕ)
    (ρ : PartialAssignment ι) (x β : ι → Bool) (θ_after : PartialAssignment ι) {i : ι}
    (hi : i ∉ blockVars F s ρ x) :
    (blockEncode F s ρ x β θ_after).1 i = θ_after i := by
  by_cases h : s = 0 ∨ F.queried ρ = []
  · rw [blockEncode_of_stop h]
  · push Not at h
    rw [blockVars_of_step h.1 h.2, mem_union, not_or] at hi
    rw [blockEncode_of_step h.1 h.2]
    dsimp only
    rw [PartialAssignment.assign_of_notMem hi.1]
    exact blockEncode_apply_of_notMem F _ _ x β θ_after hi.2
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt (fun hq => h (Or.inr hq)) x

/-- `blockEncode` commutes with assigning coordinates disjoint from `blockVars`. -/
private theorem blockEncode_assign_disjoint [Fintype ι] (F : DNF ι) (s : ℕ)
    (ρ : PartialAssignment ι) (x β : ι → Bool) (θ_after : PartialAssignment ι) {S : Finset ι}
    (a : ι → Bool) (hS : Disjoint S (blockVars F s ρ x)) :
    (blockEncode F s ρ x β (θ_after.assign S a)).1 =
      (blockEncode F s ρ x β θ_after).1.assign S a := by
  by_cases h : s = 0 ∨ F.queried ρ = []
  · rw [blockEncode_of_stop h, blockEncode_of_stop h]
  · push Not at h
    rw [blockVars_of_step h.1 h.2, disjoint_union_right] at hS
    rw [blockEncode_of_step h.1 h.2, blockEncode_of_step h.1 h.2]
    dsimp only
    rw [blockEncode_assign_disjoint F _ _ x β θ_after a hS.2]
    funext i
    by_cases hiV : i ∈ (F.queried ρ).toFinset
    · have hiS : i ∉ S := disjoint_right.1 hS.1 hiV
      simp [hiV, hiS]
    · by_cases hiS : i ∈ S <;> simp [hiV, hiS]
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt (fun hq => h (Or.inr hq)) x

private theorem blockEncode_extends [Fintype ι] (F : DNF ι) (s : ℕ) (ρ : PartialAssignment ι)
    (x β : ι → Bool) (θ_after : PartialAssignment ι) (hθ : θ_after.Extends ρ) :
    (blockEncode F s ρ x β θ_after).1.Extends ρ := by
  intro i b hi
  have hiB : i ∉ blockVars F s ρ x := fun hmem => by
    have hfr := blockVars_subset_free F s ρ x hmem
    simp [PartialAssignment.mem_free, hi] at hfr
  rw [blockEncode_apply_of_notMem F s ρ x β θ_after hiB]
  exact hθ i b hi

private theorem blockEncode_free_eq [Fintype ι] (F : DNF ι) (s : ℕ) (ρ : PartialAssignment ι)
    (x β : ι → Bool) (θ_after : PartialAssignment ι)
    (hfix : ∀ i ∈ blockVars F s ρ x, θ_after i ≠ none) :
    (blockEncode F s ρ x β θ_after).1.free = θ_after.free := by
  ext i
  by_cases hi : i ∈ blockVars F s ρ x
  · have h1 : (blockEncode F s ρ x β θ_after).1 i ≠ none := by
      clear hfix
      induction s, ρ using blockVars.induct F x with
      | case1 s ρ h =>
        rw [blockVars_of_stop h] at hi; exact absurd hi (notMem_empty _)
      | case2 s ρ h hq _ ih =>
        have hs : s ≠ 0 := fun h0 => h (Or.inl h0)
        rw [blockVars_of_step hs hq, mem_union] at hi
        rw [blockEncode_of_step hs hq]
        dsimp only
        rcases hi with hiV | hiR
        · rw [PartialAssignment.assign_of_mem hiV]; exact Option.some_ne_none _
        · by_cases hiV' : i ∈ (F.queried ρ).toFinset
          · rw [PartialAssignment.assign_of_mem hiV']; exact Option.some_ne_none _
          · rw [PartialAssignment.assign_of_notMem hiV']; exact ih hiR
    simp [PartialAssignment.mem_free, h1, hfix i hi]
  · simp [PartialAssignment.mem_free, blockEncode_apply_of_notMem F s ρ x β θ_after hi]

private theorem length_blockEncode [Fintype ι] {F : DNF ι} (hF : ∀ u ∈ F, (u.map Prod.fst).Nodup)
    (s : ℕ) (ρ : PartialAssignment ι) (x β : ι → Bool) (θ_after : PartialAssignment ι) :
    (blockEncode F s ρ x β θ_after).2.length = #(blockVars F s ρ x) := by
  by_cases h : s = 0 ∨ F.queried ρ = []
  · rw [blockEncode_of_stop h, blockVars_of_stop h]; simp
  · push Not at h
    rw [blockEncode_of_step h.1 h.2, blockVars_of_step h.1 h.2]
    dsimp only
    have hdisj : Disjoint (F.queried ρ).toFinset
        (blockVars F (s - (F.queried ρ).length) (ρ.assign (F.queried ρ).toFinset x) x) := by
      refine disjoint_right.2 fun v hv hv' => ?_
      have hfr := blockVars_subset_free F _ _ x hv
      rw [PartialAssignment.free_assign] at hfr
      exact (mem_sdiff.1 hfr).2 hv'
    rw [List.length_append, length_fullStageCode, card_union_of_disjoint hdisj,
      List.toFinset_card_of_nodup (nodup_queried_aux hF ρ),
      length_blockEncode hF _ _ x β θ_after]
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt (fun hq => h (Or.inr hq)) x

private theorem fst_lt_of_mem_blockEncode [Fintype ι] {F : DNF ι} {w : ℕ}
    (hw : ∀ u ∈ F, u.length ≤ w) (s : ℕ) (ρ : PartialAssignment ι) (x β : ι → Bool)
    (θ_after : PartialAssignment ι) {e : ℕ × Bool × Bool × Bool}
    (he : e ∈ (blockEncode F s ρ x β θ_after).2) : e.1 < w := by
  by_cases h : s = 0 ∨ F.queried ρ = []
  · rw [blockEncode_of_stop h] at he; simp at he
  · push Not at h
    rw [blockEncode_of_step h.1 h.2] at he
    dsimp only at he
    rcases List.mem_append.1 he with he | he
    · cases ht : F.firstTerm ρ with
      | none => simp [DNF.queried, ht] at h
      | some t =>
        rw [ht, Option.getD_some] at he
        have htV : ∀ v ∈ F.queried ρ, v ∈ t.map Prod.fst := fun v hv => by
          simp only [DNF.queried, ht, Option.map_some, Option.getD_some] at hv
          obtain ⟨b, hb, -⟩ := Term.mem_freeVars.1 hv
          exact List.mem_map.2 ⟨_, hb, rfl⟩
        exact (fst_lt_of_mem_fullStageCode htV he).trans_le (hw t (List.mem_of_find?_eq_some ht))
    · exact fst_lt_of_mem_blockEncode hw _ _ x β θ_after he
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt (fun hq => h (Or.inr hq)) x

/-- Apply a list of `(v, b)` assignments onto `θ`. -/
private def applyBetaLog (θ : PartialAssignment ι) : List (ι × Bool) → PartialAssignment ι
  | [] => θ
  | (v, b) :: rest => Function.update (applyBetaLog θ rest) v (some b)

private theorem applyBetaLog_append (θ : PartialAssignment ι) (l₁ l₂ : List (ι × Bool)) :
    applyBetaLog θ (l₁ ++ l₂) = applyBetaLog (applyBetaLog θ l₂) l₁ := by
  induction l₁ with
  | nil => rfl
  | cons p l₁ ih => cases p; simp [applyBetaLog, ih]

private theorem applyBetaLog_eq_assign (θ : PartialAssignment ι) (β : ι → Bool) (W : List ι) :
    applyBetaLog θ (W.map fun v => (v, β v)) = θ.assign W.toFinset β := by
  induction W with
  | nil => funext i; simp [applyBetaLog, PartialAssignment.assign, Finset.piecewise]
  | cons v W ih =>
    simp only [List.map_cons, applyBetaLog, ih]
    funext i
    by_cases hi : i = v
    · subst hi; simp
    · by_cases hiW : i ∈ W <;> simp [hi, hiW]

private theorem applyBetaLog_apply_of_notMem (θ : PartialAssignment ι) (log : List (ι × Bool))
    {i : ι} (hi : ∀ p ∈ log, p.1 ≠ i) : applyBetaLog θ log i = θ i := by
  induction log with
  | nil => rfl
  | cons p log ih =>
    rcases p with ⟨v, b⟩
    have hv : i ≠ v := (hi (v, b) List.mem_cons_self).symm
    simp only [applyBetaLog, Function.update_of_ne hv]
    exact ih fun q hq => hi q (List.mem_cons_of_mem _ hq)

private theorem applyBetaLog_apply_of_agree (θ₁ θ₂ : PartialAssignment ι) (log : List (ι × Bool))
    {i : ι} (h : θ₁ i = θ₂ i) : applyBetaLog θ₁ log i = applyBetaLog θ₂ log i := by
  induction log with
  | nil => exact h
  | cons p log ih =>
    rcases p with ⟨v, b⟩
    by_cases hv : i = v
    · subst hv; simp [applyBetaLog]
    · simp only [applyBetaLog, Function.update_of_ne hv]; exact ih

/-- Full-term block decoder: replays `fullStageCode` steps with `x` to identify all queried terms,
records `(v, β v)` in `log`, and at the end restores `V` to `β` and returns `(θ_after, V)`. -/
private def blockDecodeAux (F : DNF ι) :
    Option (Term ι) → PartialAssignment ι → List (ι × Bool) →
    List (ℕ × Bool × Bool × Bool) → PartialAssignment ι × Finset ι
  | _, θ, log, [] => (applyBetaLog θ log, (log.map Prod.fst).toFinset)
  | cur, θ, log, (j, xv, βv, e) :: c =>
    match ((cur.getD ((F.firstTerm θ).getD [])).map Prod.fst)[j]? with
    | none => (θ, ∅)
    | some v => blockDecodeAux F (if e then none else some (cur.getD ((F.firstTerm θ).getD [])))
        (Function.update θ v (some xv)) ((v, βv) :: log) c

private def blockDecode (F : DNF ι) (θ : PartialAssignment ι)
    (c : List (ℕ × Bool × Bool × Bool)) : PartialAssignment ι × Finset ι :=
  blockDecodeAux F none θ [] c

private theorem blockDecodeAux_stageCode (F : DNF ι) {t : Term ι} {W : List ι}
    (hW : ∀ v ∈ W, v ∈ t.map Prod.fst) (hne : W ≠ []) (x β : ι → Bool)
    (θ : PartialAssignment ι) (log : List (ι × Bool)) (c : List (ℕ × Bool × Bool × Bool)) :
    blockDecodeAux F (some t) θ log (fullStageCode t x β W ++ c) =
      blockDecodeAux F none (θ.assign W.toFinset x)
        ((W.map fun v => (v, β v)).reverse ++ log) c := by
  induction W generalizing θ log with
  | nil => exact absurd rfl hne
  | cons v W ih =>
    rw [fullStageCode, List.cons_append]
    have hget : (t.map Prod.fst)[(t.map Prod.fst).idxOf v]? = some v :=
      List.getElem?_idxOf (hW v List.mem_cons_self)
    simp only [blockDecodeAux, Option.getD_some, hget]
    have hass (W : List ι) :
        PartialAssignment.assign (Function.update θ v (some (x v))) W.toFinset x =
          θ.assign (v :: W).toFinset x := by
      funext i
      by_cases hi : i ∈ W.toFinset
      · simp [PartialAssignment.assign_of_mem, hi]
      · rcases eq_or_ne i v with rfl | hne <;>
          simp [PartialAssignment.assign_of_mem, PartialAssignment.assign_of_notMem, hi, hne]
    cases W with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte, List.nil_append, fullStageCode, List.map_cons,
        List.map_nil, List.reverse_singleton, List.singleton_append, ← hass [],
        List.toFinset_nil]
      rw [PartialAssignment.assign, piecewise_empty]
    | cons w W =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      rw [ih (fun u hu => hW u (List.mem_cons_of_mem _ hu)) (List.cons_ne_nil _ _), hass (w :: W)]
      simp [List.reverse_cons, List.append_assoc]

private theorem blockDecodeAux_none (F : DNF ι) {c : List (ℕ × Bool × Bool × Bool)}
    (hc : c ≠ []) (θ : PartialAssignment ι) (log : List (ι × Bool)) :
    blockDecodeAux F none θ log c = blockDecodeAux F (some ((F.firstTerm θ).getD [])) θ log c := by
  obtain ⟨⟨j, xv, βv, e⟩, c, rfl⟩ := List.exists_cons_of_ne_nil hc
  simp only [blockDecodeAux, Option.getD_none, Option.getD_some]

private theorem blockDecodeAux_blockEncode [Fintype ι] {F : DNF ι}
    (hF : ∀ u ∈ F, (u.map Prod.fst).Nodup) (s : ℕ) (ρ : PartialAssignment ι) (x β : ι → Bool)
    (θ_after : PartialAssignment ι) (hθ : θ_after.Extends (ρ.assign (blockVars F s ρ x) β))
    (log : List (ι × Bool)) (hlog : ∀ p ∈ log, p.1 ∉ blockVars F s ρ x) :
    blockDecodeAux F none (blockEncode F s ρ x β θ_after).1 log
      (blockEncode F s ρ x β θ_after).2 =
      (applyBetaLog θ_after log, blockVars F s ρ x ∪ (log.map Prod.fst).toFinset) := by
  by_cases h : s = 0 ∨ F.queried ρ = []
  · rw [blockEncode_of_stop h, blockVars_of_stop h]
    simp [blockDecodeAux]
  · push Not at h
    obtain ⟨hs, hq⟩ := h
    have hfirst : ∃ t, F.firstTerm ρ = some t := by
      cases ht : F.firstTerm ρ with
      | none => simp [DNF.queried, ht] at hq
      | some t => exact ⟨t, rfl⟩
    obtain ⟨t, ht⟩ := hfirst
    have htV : ∀ v ∈ F.queried ρ, v ∈ t.map Prod.fst := fun v hv => by
      simp only [DNF.queried, ht, Option.map_some, Option.getD_some] at hv
      obtain ⟨b, hb, -⟩ := Term.mem_freeVars.1 hv
      exact List.mem_map.2 ⟨_, hb, rfl⟩
    set V := (F.queried ρ).toFinset
    set ρ₁ := ρ.assign V x
    set V_rest := blockVars F (s - (F.queried ρ).length) ρ₁ x
    have hB : blockVars F s ρ x = V ∪ V_rest := blockVars_of_step hs hq
    have hdisj : Disjoint V V_rest := by
      refine disjoint_right.2 fun v hv hv' => ?_
      have hfr := blockVars_subset_free F _ ρ₁ x hv
      rw [PartialAssignment.free_assign] at hfr
      exact (mem_sdiff.1 hfr).2 hv'
    have hθ_ext_ρ : θ_after.Extends ρ := hθ.trans
      (PartialAssignment.extends_assign (blockVars_subset_free F s ρ x) β)
    have hrec_ext_ρ : (blockEncode F (s - (F.queried ρ).length) ρ₁ x β θ_after).1.Extends ρ := by
      intro i b hi
      have hiR : i ∉ V_rest := fun hmem => by
        have hfr := blockVars_subset_free F _ ρ₁ x hmem
        rw [PartialAssignment.free_assign] at hfr
        have hfr' := (mem_sdiff.1 hfr).1
        simp [PartialAssignment.mem_free, hi] at hfr'
      rw [blockEncode_apply_of_notMem F _ ρ₁ x β θ_after hiR]
      exact hθ_ext_ρ i b hi
    have hne_code : fullStageCode t x β (F.queried ρ) ++
        (blockEncode F (s - (F.queried ρ).length) ρ₁ x β θ_after).2 ≠ [] :=
      List.append_ne_nil_of_left_ne_nil (fullStageCode_eq_nil_iff.not.2 hq) _
    rw [blockEncode_of_step hs hq, ht, Option.getD_some]
    dsimp only
    rw [blockDecodeAux_none F hne_code,
      firstTerm_assign_satisfying_full hF ht hrec_ext_ρ, Option.getD_some,
      blockDecodeAux_stageCode F htV hq x β, PartialAssignment.assign_assign]
    rw [← blockEncode_assign_disjoint F (s - (F.queried ρ).length) ρ₁ x β θ_after x hdisj,
      blockEncode_snd_eq F (s - (F.queried ρ).length) ρ₁ x β θ_after (θ_after.assign V x)]
    have hθ₁ : (θ_after.assign V x).Extends (ρ₁.assign V_rest β) := by
      intro i b hi
      by_cases hiR : i ∈ V_rest
      · have hiV : i ∉ V := disjoint_right.1 hdisj hiR
        simp only [PartialAssignment.assign_of_mem hiR] at hi
        rw [PartialAssignment.assign_of_notMem hiV]
        exact hθ i b (by rw [hB, PartialAssignment.assign_of_mem (mem_union_right V hiR)]; exact hi)
      · rw [PartialAssignment.assign_of_notMem hiR] at hi
        by_cases hiV : i ∈ V
        · simp only [ρ₁, PartialAssignment.assign_of_mem hiV] at hi ⊢
          exact hi
        · simp only [ρ₁, PartialAssignment.assign_of_notMem hiV] at hi
          rw [PartialAssignment.assign_of_notMem hiV]
          exact hθ_ext_ρ i b hi
    have hlog₁ : ∀ p ∈ ((F.queried ρ).map fun v => (v, β v)).reverse ++ log, p.1 ∉ V_rest := by
      intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · rw [List.mem_reverse, List.mem_map] at hp
        obtain ⟨v, hv, rfl⟩ := hp
        exact disjoint_left.1 hdisj (List.mem_toFinset.2 hv)
      · exact fun hmem => hlog p hp (hB ▸ mem_union_right V hmem)
    rw [blockDecodeAux_blockEncode hF (s - (F.queried ρ).length) ρ₁ x β (θ_after.assign V x) hθ₁
      _ hlog₁]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [applyBetaLog_append]
      have hmap_rev : ((F.queried ρ).map fun v => (v, β v)).reverse =
          (F.queried ρ).reverse.map fun v => (v, β v) := (List.map_reverse ..).symm
      rw [hmap_rev, applyBetaLog_eq_assign, List.toFinset_reverse]
      funext i
      by_cases hi : i ∈ V
      · rw [PartialAssignment.assign_of_mem hi]
        have hi_not_log : ∀ p ∈ log, p.1 ≠ i := fun p hp heq =>
          hlog p hp (hB ▸ heq ▸ mem_union_left V_rest hi)
        rw [applyBetaLog_apply_of_notMem θ_after log hi_not_log]
        exact (hθ i (β i)
          (by rw [hB, PartialAssignment.assign_of_mem (mem_union_left V_rest hi)])).symm
      · rw [PartialAssignment.assign_of_notMem hi]
        exact applyBetaLog_apply_of_agree (θ_after.assign V x) θ_after log
          (PartialAssignment.assign_of_notMem hi x)
    · dsimp only
      simp only [List.map_append, List.map_reverse, List.map_map, Function.comp_def,
        List.toFinset_append, List.toFinset_reverse, hB, V, V_rest]
      ext i; simp [or_left_comm, or_comm, or_assoc]
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt (fun hq => h (Or.inr hq)) x

private theorem blockDecode_blockEncode [Fintype ι] {F : DNF ι}
    (hF : ∀ u ∈ F, (u.map Prod.fst).Nodup) (s : ℕ) (ρ : PartialAssignment ι) (x β : ι → Bool)
    (θ_after : PartialAssignment ι) (hθ : θ_after.Extends (ρ.assign (blockVars F s ρ x) β)) :
    blockDecode F (blockEncode F s ρ x β θ_after).1 (blockEncode F s ρ x β θ_after).2 =
      (θ_after, blockVars F s ρ x) := by
  simpa [blockDecode, applyBetaLog] using
    blockDecodeAux_blockEncode hF s ρ x β θ_after hθ [] (by simp)

end FullTermBlock

/-! ### Multi-DNF encoding and counting -/

section MultiDNF

variable {n G : ℕ}

/-- Step alphabet for multi-DNF encoding: `(pos, xBit, βBit, endStage)`. -/
abbrev MultiStep := ℕ × Bool × Bool × Bool

/-- A multi-DNF code is a list of `(dnfIndex, steps)` blocks. -/
abbrev MultiCode (G : ℕ) := List (Fin G × List MultiStep)

/-- Total number of encoded steps across all blocks of a multi-DNF code. -/
@[expose] def multiCodeLen {G : ℕ} (c : MultiCode G) : ℕ :=
  (c.map fun blk => blk.2.length).sum

/-- Multi-DNF decoder: decodes full-term blocks recursively and the final truncated block via
Razborov's `DNF.decode`. -/
def decodeMultiDNF (D : Fin G → DNF (Fin n)) :
    PartialAssignment (Fin n) → MultiCode G → PartialAssignment (Fin n)
  | θ, [] => θ
  | θ, [(g, c4)] => (D g).decode θ (c4.map fun e => (e.1, e.2.1, e.2.2.2))
  | θ, (g, c4) :: blk :: rest =>
    let p := blockDecode (D g) θ c4
    (decodeMultiDNF D p.1 (blk :: rest)).unassign p.2

private theorem length_dnf_encode (F : DNF (Fin n)) (x : BitString n) (b : ℕ)
    (ρ : PartialAssignment (Fin n)) (hb : b ≤ F.pathLength ρ x) :
    (F.encode b ρ x).2.length = b := by
  rw [DNF.encode]
  by_cases hq : F.queried ρ = []
  · rw [DNF.pathLength_of_queried_eq_nil hq] at hb
    have hb0 : b = 0 := Nat.le_zero.1 hb
    simp [hq, hb0]
  · by_cases hle : b ≤ (F.queried ρ).length
    · simp [hq, hle]
    · rw [DNF.pathLength_of_queried_ne_nil hq] at hb
      have hrec := length_dnf_encode F x (b - (F.queried ρ).length)
        (ρ.assign (F.queried ρ).toFinset x) (by omega)
      simp only [dite_eq_right hq, ite_eq_right hle, List.length_append, Term.length_stageCode]
      rw [hrec]; omega
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt hq x

private theorem dnf_encode_extends (F : DNF (Fin n)) (x : BitString n) (b : ℕ)
    (ρ : PartialAssignment (Fin n)) : (F.encode b ρ x).1.Extends ρ := by
  intro i c hi
  rw [DNF.encode]
  by_cases hq : F.queried ρ = []
  · simp [hq, hi]
  · by_cases hle : b ≤ (F.queried ρ).length
    · simp only [dite_eq_right hq, ite_eq_left hle]
      have hiW : i ∉ ((F.queried ρ).take b).toFinset := fun hmem => by
        simp [DNF.free_of_mem_queried (List.mem_of_mem_take (List.mem_toFinset.1 hmem))] at hi
      rwa [PartialAssignment.assign_of_notMem hiW]
    · simp only [dite_eq_right hq, ite_eq_right hle]
      have hiV : i ∉ (F.queried ρ).toFinset := fun hmem => by
        simp [DNF.free_of_mem_queried (List.mem_toFinset.1 hmem)] at hi
      rw [PartialAssignment.assign_of_notMem hiV]
      exact dnf_encode_extends F x (b - (F.queried ρ).length)
        (ρ.assign (F.queried ρ).toFinset x) i c (by simp [hiV, hi])
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt hq x

private theorem card_free_dnf_encode {F : DNF (Fin n)} (hF : ∀ u ∈ F, (u.map Prod.fst).Nodup)
    (x : BitString n) (b : ℕ) (ρ : PartialAssignment (Fin n)) (hb : b ≤ F.pathLength ρ x) :
    #(F.encode b ρ x).1.free = #ρ.free - b := by
  rw [DNF.encode]
  by_cases hq : F.queried ρ = []
  · rw [DNF.pathLength_of_queried_eq_nil hq] at hb
    simp [hq, Nat.le_zero.1 hb]
  · have hnd := nodup_queried_aux hF ρ
    by_cases hle : b ≤ (F.queried ρ).length
    · have hsub : ((F.queried ρ).take b).toFinset ⊆ ρ.free := fun _ hv =>
        DNF.toFinset_queried_subset_free
          (List.mem_toFinset.2 (List.mem_of_mem_take (List.mem_toFinset.1 hv)))
      simp [dite_eq_right hq, ite_eq_left hle, PartialAssignment.free_assign,
        card_sdiff_of_subset hsub, List.toFinset_card_of_nodup ((List.take_sublist _ _).nodup hnd),
        min_eq_left hle]
    · rw [DNF.pathLength_of_queried_ne_nil hq] at hb
      have hrec := card_free_dnf_encode hF x (b - (F.queried ρ).length)
        (ρ.assign (F.queried ρ).toFinset x) (by omega)
      simp only [dite_eq_right hq, ite_eq_right hle, PartialAssignment.free_assign]
      have hdisj : Disjoint
          ((F.encode (b - (F.queried ρ).length) (ρ.assign (F.queried ρ).toFinset x) x).1.free)
          (F.queried ρ).toFinset := by
        refine disjoint_left.2 fun i hi hiV => ?_
        have hfix : (F.encode (b - (F.queried ρ).length)
            (ρ.assign (F.queried ρ).toFinset x) x).1 i = some (x i) :=
          dnf_encode_extends F x _ _ i (x i) (by simp [hiV])
        simp [PartialAssignment.mem_free, hfix] at hi
      rw [sdiff_eq_self_of_disjoint hdisj, hrec, PartialAssignment.free_assign,
        card_sdiff_of_subset DNF.toFinset_queried_subset_free, List.toFinset_card_of_nodup hnd]
      have hlen_le := (List.toFinset_card_of_nodup hnd).symm.trans_le
        (card_le_card (DNF.toFinset_queried_subset_free (F := F) (ρ := ρ)))
      omega
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt hq x

private theorem fst_lt_of_mem_stageCode {t : Term (Fin n)} {x : BitString n} {W : List (Fin n)}
    (hW : ∀ v ∈ W, v ∈ t.map Prod.fst) {a : ℕ × Bool × Bool} (ha : a ∈ t.stageCode x W) :
    a.1 < t.length := by
  induction W with
  | nil => simp [Term.stageCode] at ha
  | cons v W ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · simpa using List.idxOf_lt_length_iff.2 (hW v List.mem_cons_self)
    · exact ih (fun u hu => hW u (List.mem_cons_of_mem _ hu)) ha

private theorem fst_lt_of_mem_dnf_encode {F : DNF (Fin n)} {w : ℕ} (hw : ∀ u ∈ F, u.length ≤ w)
    (x : BitString n) (b : ℕ) (ρ : PartialAssignment (Fin n))
    {e : ℕ × Bool × Bool} (he : e ∈ (F.encode b ρ x).2) : e.1 < w := by
  rw [DNF.encode] at he
  by_cases hq : F.queried ρ = []
  · simp [hq] at he
  · by_cases hle : b ≤ (F.queried ρ).length
    · simp only [dite_eq_right hq, ite_eq_left hle] at he
      cases ht' : F.firstTerm ρ with
      | none => simp [DNF.queried, ht'] at hq
      | some term =>
        rw [ht', Option.getD_some] at he
        have htV : ∀ v ∈ F.queried ρ, v ∈ term.map Prod.fst := fun v hv => by
          simp only [DNF.queried, ht', Option.map_some, Option.getD_some] at hv
          obtain ⟨c, hc, -⟩ := Term.mem_freeVars.1 hv
          exact List.mem_map.2 ⟨_, hc, rfl⟩
        exact (fst_lt_of_mem_stageCode (fun v hv => htV v (List.mem_of_mem_take hv)) he).trans_le
          (hw term (List.mem_of_find?_eq_some ht'))
    · simp only [dite_eq_right hq, ite_eq_right hle] at he
      rcases List.mem_append.1 he with he | he
      · cases ht' : F.firstTerm ρ with
        | none => simp [DNF.queried, ht'] at hq
        | some term =>
          rw [ht', Option.getD_some] at he
          have htV : ∀ v ∈ F.queried ρ, v ∈ term.map Prod.fst := fun v hv => by
            simp only [DNF.queried, ht', Option.map_some, Option.getD_some] at hv
            obtain ⟨c, hc, -⟩ := Term.mem_freeVars.1 hv
            exact List.mem_map.2 ⟨_, hc, rfl⟩
          exact (fst_lt_of_mem_stageCode htV he).trans_le (hw term (List.mem_of_find?_eq_some ht'))
      · exact fst_lt_of_mem_dnf_encode hw x (b - (F.queried ρ).length)
          (ρ.assign (F.queried ρ).toFinset x) he
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt hq x

/-- Existence of an invertible multi-DNF encoding of exact length `b` whenever `ρ` fails
`CommonShallow b t` on functions whose non-`t`-shallow members have `t`-long canonical DNF paths. -/
theorem exists_multiDNF_encoding {D : Fin G → DNF (Fin n)} {w t : ℕ}
    (hw : ∀ g, ∀ u ∈ D g, u.length ≤ w ∧ (u.map Prod.fst).Nodup)
    {f : Fin G → BitString n → Bool} {ρ₀ : PartialAssignment (Fin n)}
    (himp : ∀ g (ρ : PartialAssignment (Fin n)), ρ.Extends ρ₀ →
      ¬ Shallow t ρ (f g) → ∃ x, t ≤ (D g).pathLength ρ x) (ht : 1 ≤ t) :
    ∀ (b : ℕ) (ρ : PartialAssignment (Fin n)), ρ.Extends ρ₀ → ¬ CommonShallow b t ρ f →
      ∃ (θ : PartialAssignment (Fin n)) (c : MultiCode G),
        θ.Extends ρ ∧ #θ.free = #ρ.free - b ∧
        decodeMultiDNF D θ c = ρ ∧
        multiCodeLen c = b ∧
        (∀ blk ∈ c, blk.2 ≠ [] ∧ ∀ e ∈ blk.2, e.1 < w) ∧
        (b = 0 → c = []) ∧
        (1 ≤ b → c.length ≤ b / t + 1) := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro ρ hext hbad
    rcases eq_or_ne b 0 with rfl | hb0
    · exact ⟨ρ, [], PartialAssignment.Extends.refl ρ, by simp, rfl, rfl,
        by simp, fun _ => rfl, by omega⟩
    · have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
      have hex_g : ∃ g : Fin G, ¬ Shallow t ρ (f g) := by
        by_contra hall
        push Not at hall
        exact hbad (commonShallow_of_forall_shallow hall)
      obtain ⟨g, hg⟩ := hex_g
      obtain ⟨x, hx⟩ := himp g ρ hext hg
      have hnd_g : ∀ u ∈ D g, (u.map Prod.fst).Nodup := fun u hu => (hw g u hu).2
      have hw_g : ∀ u ∈ D g, u.length ≤ w := fun u hu => (hw g u hu).1
      set V := blockVars (D g) t ρ x
      have hV_sub : V ⊆ ρ.free := blockVars_subset_free (D g) t ρ x
      have hV_ge_t : t ≤ #V := le_card_blockVars hnd_g t ρ x hx
      have hV_le_path : #V ≤ (D g).pathLength ρ x := card_blockVars_le_pathLength (D g) t ρ x
      by_cases hbV : b ≤ #V
      · have hb_path : b ≤ (D g).pathLength ρ x := hbV.trans hV_le_path
        let enc := (D g).encode b ρ x
        let c4 : List MultiStep := enc.2.map fun e => (e.1, e.2.1, false, e.2.2)
        have hlen3 : enc.2.length = b := length_dnf_encode (D g) x b ρ hb_path
        have hext_enc : enc.1.Extends ρ := dnf_encode_extends (D g) x b ρ
        have hfree_enc : #enc.1.free = #ρ.free - b := card_free_dnf_encode hnd_g x b ρ hb_path
        have hfst_enc : ∀ e ∈ enc.2, e.1 < w := fun _ he =>
          fst_lt_of_mem_dnf_encode hw_g x b ρ he
        refine ⟨enc.1, [(g, c4)], hext_enc, hfree_enc, ?_, ?_, ?_, fun h0 => absurd h0 hb0, ?_⟩
        · simp only [decodeMultiDNF, c4, List.map_map]
          simpa [Function.comp_def] using DNF.decode_encode hnd_g hb_path
        · simp [multiCodeLen, c4, hlen3]
        · intro blk hblk
          simp only [List.mem_singleton] at hblk; subst hblk
          refine ⟨by intro hnil; have := congrArg List.length hnil; simp [c4, hlen3] at this; omega,
            fun e he => ?_⟩
          obtain ⟨e3, he3, rfl⟩ := List.mem_map.1 he
          exact hfst_enc e3 he3
        · intro _; simp
      · -- Recursive full-term block: `#V < b` and `t ≤ #V`!
        have hlt_b : #V < b := Nat.lt_of_not_ge hbV
        have hex_β : ∃ β : BitString n, ¬ CommonShallow (b - #V) t (ρ.assign V β) f := by
          by_contra hall
          push Not at hall
          have hc := commonShallow_of_assign V hV_sub hall
          rw [Nat.sub_add_cancel hlt_b.le] at hc
          exact hbad hc
        obtain ⟨β, hβ⟩ := hex_β
        have hrem_pos : 1 ≤ b - #V := by omega
        have hrem_lt : b - #V < b := by omega
        have hρ₁_ext : (ρ.assign V β).Extends ρ₀ :=
          (PartialAssignment.extends_assign hV_sub β).trans hext
        obtain ⟨θ_after, rest, hθ_ext, hθ_free, hθ_dec, hrest_len, hrest_ok, _, hrest_cnt⟩ :=
          ih (b - #V) hrem_lt (ρ.assign V β) hρ₁_ext hβ
        have hrest_ne : rest ≠ [] := by
          intro hnil; subst hnil; simp [multiCodeLen] at hrest_len; omega
        obtain ⟨blk₁, rest', rfl⟩ := List.exists_cons_of_ne_nil hrest_ne
        let benc := blockEncode (D g) t ρ x β θ_after
        have hbenc_ext : benc.1.Extends ρ :=
          blockEncode_extends (D g) t ρ x β θ_after
            (hθ_ext.trans (PartialAssignment.extends_assign hV_sub β))
        have hbenc_free : #benc.1.free = #ρ.free - b := by
          have hfix : ∀ i ∈ V, θ_after i ≠ none := fun i hi => by
            have := hθ_ext i (β i) (by simp [hi])
            simp [this]
          rw [blockEncode_free_eq (D g) t ρ x β θ_after hfix, hθ_free,
            PartialAssignment.free_assign, card_sdiff_of_subset hV_sub]
          omega
        have hbenc_len : benc.2.length = #V := length_blockEncode hnd_g t ρ x β θ_after
        have hbenc_dec : decodeMultiDNF D benc.1 ((g, benc.2) :: blk₁ :: rest') = ρ := by
          simp only [decodeMultiDNF, benc, blockDecode_blockEncode hnd_g t ρ x β θ_after hθ_ext,
            hθ_dec]
          funext i
          by_cases hi : i ∈ V
          · rw [PartialAssignment.unassign_of_mem hi]
            exact (PartialAssignment.mem_free.1 (hV_sub hi)).symm
          · rw [PartialAssignment.unassign_of_notMem hi, PartialAssignment.assign_of_notMem hi]
        refine ⟨benc.1, (g, benc.2) :: blk₁ :: rest', hbenc_ext, hbenc_free, hbenc_dec, ?_, ?_,
          fun h0 => absurd h0 hb0, ?_⟩
        · simp only [multiCodeLen, List.map_cons, List.sum_cons] at hrest_len ⊢
          rw [hbenc_len]; omega
        · intro blk hblk
          rcases List.mem_cons.1 hblk with rfl | hblk'
          · refine ⟨fun hnil => ?_,
              fun e he => fst_lt_of_mem_blockEncode hw_g t ρ x β θ_after he⟩
            have h0 : #V = 0 := by
              have := congrArg List.length hnil
              rw [hbenc_len, List.length_nil] at this
              exact this
            omega
          · exact hrest_ok blk hblk'
        · intro _
          have hcnt := hrest_cnt hrem_pos
          have hdiv : (b - #V) / t + 1 ≤ b / t := by
            have h1 : (b - #V) / t ≤ (b - t) / t := Nat.div_le_div_right (by omega)
            have h2 : (b - t) / t + 1 = b / t := by
              have := Nat.div_eq_sub_div (by omega : 0 < t) (by omega : t ≤ b)
              omega
            omega
          simp only [List.length_cons] at hcnt ⊢
          omega

/-- Helper: reconstruct a `MultiCode G` from flattened `(step, isNewBlock)` entries and block
indices. -/
private def rebuildMultiCodeGo {G q : ℕ} (hG : 1 ≤ G) (idxs : Fin q → Fin G) :
    List (MultiStep × Bool) → ℕ → Option (Fin G × List MultiStep) → MultiCode G
  | [], _, none => []
  | [], _, some cur => [(cur.1, cur.2.reverse)]
  | (st, isNew) :: rest, k, cur =>
    if isNew then
      let g := if h : k < q then idxs ⟨k, h⟩ else ⟨0, hG⟩
      match cur with
      | none => rebuildMultiCodeGo hG idxs rest (k + 1) (some (g, [st]))
      | some prev => (prev.1, prev.2.reverse) ::
          rebuildMultiCodeGo hG idxs rest (k + 1) (some (g, [st]))
    else
      match cur with
      | none =>
        let g := if h : k < q then idxs ⟨k, h⟩ else ⟨0, hG⟩
        rebuildMultiCodeGo hG idxs rest (k + 1) (some (g, [st]))
      | some prev => rebuildMultiCodeGo hG idxs rest k (some (prev.1, st :: prev.2))

/-- Counting upper bound on valid `MultiCode G` of exact step length `b` with positions `< w` and
at most `q` blocks. -/
theorem card_multiCode_le (G w b q : ℕ) (hG : 1 ≤ G) (_hb1 : 1 ≤ b) :
    ∃ S : Finset (MultiCode G),
      #S ≤ G ^ q * (16 * w) ^ b ∧
      ∀ c : MultiCode G, multiCodeLen c = b → c.length ≤ q →
        (∀ blk ∈ c, blk.2 ≠ [] ∧ ∀ e ∈ blk.2, e.1 < w) → c ∈ S := by
  classical
  let αStep := (Finset.range w ×ˢ (Finset.univ : Finset (Bool × Bool × Bool))) ×ˢ
    (Finset.univ : Finset Bool)
  let Steps := Fintype.piFinset fun _ : Fin b => αStep
  let Idxs := (Finset.univ : Finset (Fin q → Fin G))
  let rebuild (idxs : Fin q → Fin G) (steps : Fin b → MultiStep × Bool) : MultiCode G :=
    rebuildMultiCodeGo hG idxs (List.ofFn steps) 0 none
  refine ⟨(Idxs ×ˢ Steps).image fun p => rebuild p.1 p.2, ?_, ?_⟩
  · refine card_image_le.trans ?_
    rw [card_product, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_piFinset]
    simp only [αStep, card_product, card_range, card_univ, Fintype.card_prod, Fintype.card_bool,
      prod_const, Fintype.card_fin]
    have h16 : w * (2 * (2 * 2)) * 2 = 16 * w := by ring
    rw [h16]
  · intro c hlen hq hok
    let flatBlk (blk : Fin G × List MultiStep) : List (MultiStep × Bool) :=
      match blk.2 with
      | [] => []
      | st :: rest => (st, true) :: rest.map (·, false)
    let flat : List (MultiStep × Bool) := (c.map flatBlk).flatten
    have hflat_len : flat.length = b := by
      have h1 : ∀ l : MultiCode G, ((l.map flatBlk).flatten).length = multiCodeLen l := by
        intro l
        induction l with
        | nil => rfl
        | cons blk l ihl =>
          simp only [List.map_cons, List.flatten_cons, List.length_append, ihl, multiCodeLen,
            List.sum_cons]
          cases h2 : blk.2 <;> simp [flatBlk, h2]
      exact (h1 c).trans hlen
    let idxs : Fin q → Fin G := fun i =>
      if h : i.val < c.length then (c[i.val]).1 else ⟨0, hG⟩
    let steps : Fin b → MultiStep × Bool := fun i => flat[i.val]'(by omega)
    refine mem_image.2 ⟨(idxs, steps),
      mem_product.2 ⟨mem_univ _, Fintype.mem_piFinset.2 fun i => ?_⟩, ?_⟩
    · have hmem : flat[i.val]'(by omega) ∈ flat := List.getElem_mem _
      obtain ⟨l, hl, hst⟩ := List.mem_flatten.1 hmem
      obtain ⟨blk, hblk, rfl⟩ := List.mem_map.1 hl
      have hst_in : (steps i).1 ∈ blk.2 := by
        dsimp only [steps]
        cases h2 : blk.2 with
        | nil => simp [flatBlk, h2] at hst
        | cons s0 rest =>
          simp only [flatBlk, h2, List.mem_cons, List.mem_map] at hst
          rcases hst with h1 | ⟨s', hs', h1⟩
          · rw [h1]; exact List.mem_cons_self
          · rw [← h1]; exact List.mem_cons_of_mem _ hs'
      have hlt := (hok blk hblk).2 _ hst_in
      simp [αStep, hlt]
    · have hofFn : List.ofFn steps = flat := by
        apply List.ext_getElem (by simp [hflat_len])
        intro i hi1 hi2
        simp [steps]
      dsimp only [rebuild]
      rw [hofFn]
      have hgo : ∀ (l : MultiCode G) (k : ℕ) (hkl : k + l.length ≤ q)
          (hidx : ∀ (i : ℕ) (hi : i < l.length), idxs ⟨k + i, by omega⟩ = (l[i]).1)
          (hne : ∀ blk ∈ l, blk.2 ≠ []) (cur : Option (Fin G × List MultiStep)),
          rebuildMultiCodeGo hG idxs ((l.map flatBlk).flatten) k cur =
            (match cur with | none => [] | some p => [(p.1, p.2.reverse)]) ++ l := by
        intro l
        induction l with
        | nil =>
          intro k _ _ _ cur
          cases cur <;> simp [rebuildMultiCodeGo]
        | cons blk l ihl =>
          intro k hkl hidx hne cur
          have hblk_ne : blk.2 ≠ [] := hne blk List.mem_cons_self
          obtain ⟨s0, rest, hblk2⟩ := List.exists_cons_of_ne_nil hblk_ne
          have hgo_false : ∀ (xs : List MultiStep) (acc : List MultiStep) (g0 : Fin G)
              (tail : List (MultiStep × Bool)) (k' : ℕ),
              rebuildMultiCodeGo hG idxs (xs.map (·, false) ++ tail) k' (some (g0, acc)) =
                rebuildMultiCodeGo hG idxs tail k' (some (g0, xs.reverse ++ acc)) := by
            intro xs
            induction xs with
            | nil => intro acc g0 tail k'; simp
            | cons a xs ihx =>
              intro acc g0 tail k'
              simp only [List.map_cons, List.cons_append, rebuildMultiCodeGo, Bool.false_eq_true,
                ↓reduceIte, ihx, List.reverse_cons, List.append_assoc, List.nil_append]
          simp only [List.map_cons, List.flatten_cons, flatBlk, hblk2, List.cons_append,
            rebuildMultiCodeGo, ↓reduceIte]
          have hk_lt : k < q := by simp only [List.length_cons] at hkl; omega
          have hgk : idxs ⟨k, hk_lt⟩ = blk.1 := by
            have h0 := hidx 0 (by simp)
            simpa only [Nat.add_zero, List.getElem_cons_zero] using h0
          simp only [hk_lt, ↓reduceDIte, hgk, hgo_false]
          have hidx' : ∀ (i : ℕ) (hi : i < l.length),
              idxs ⟨k + 1 + i, by simp only [List.length_cons] at hkl; omega⟩ = (l[i]).1 := by
            intro i hi
            have := hidx (i + 1) (by simp; omega)
            simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
          have hrec := ihl (k + 1) (by simp only [List.length_cons] at hkl; omega) hidx'
            (fun b hb => hne b (List.mem_cons_of_mem _ hb)) (some (blk.1, rest.reverse ++ [s0]))
          have hrev : (rest.reverse ++ [s0]).reverse = blk.2 := by
            simp [hblk2]
          cases cur with
          | none =>
            dsimp only
            rw [hrec]
            simp [hrev]
          | some p =>
            dsimp only
            rw [hrec]
            simp [hrev]
      have hres := hgo c 0 (by omega) (fun i hi => by simp [idxs, hi])
        (fun blk hblk => (hok blk hblk).1) none
      simpa using hres

end MultiDNF

end Cslib.Circuits.Boolean
