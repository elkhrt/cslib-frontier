module

public import CslibFrontier.Computability.Circuit.Boolean.Hastad
public import CslibFrontier.Computability.DecisionTree.CanonicalTree
public import CslibFrontier.Computability.DecisionTree.Switching
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment.Counting
import CslibFrontier.Foundations.Data.Nat.Choose
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Switching Lemma for Narrow DNF Families

Extends the single-DNF switching lemma (`CslibFrontier.Computability.DecisionTree.Switching`) to
families of `n` narrow DNFs `F : Fin n → DNF ι` (each term of length at most `s` with distinct
variables). Constructs a common partial decision tree `commonTree` of depth at most `M * (D + s)`
and proves via Razborov's multi-block forward decoding argument that the fraction of restrictions
failing to collapse every DNF in the family to canonical path length `< D` at all leaves decays
exponentially in `M * D`.

## Main definitions

- `CslibFrontier.Computability.DecisionTree.commonTree`: common partial decision tree querying
  blocks of canonical-tree terms for a DNF family.
- `CslibFrontier.Computability.DecisionTree.MultiSwitchGood`: predicate that every leaf of
  `commonTree` reduces all `n` DNFs to canonical path length `< D`.

## Main results

- `CslibFrontier.Computability.DecisionTree.depth_commonTree_le`: depth bound `M * (D + s)`.
- `CslibFrontier.Computability.DecisionTree.eval_commonTree_extends_and_fill`: leaf extension and
  fill invariance.
- `CslibFrontier.Computability.DecisionTree.card_filter_multiSwitch_bad_le`: Razborov counting
  bound for bad restrictions.
- `CslibFrontier.Computability.DecisionTree.multiSwitch_card_mul_le`: fractional upper bound on
  bad restrictions.
-/

public section

namespace CslibFrontier.Computability.DecisionTree

open Cslib Cslib.BitString Cslib.DecisionTree Cslib.Logic.PL Finset

section TermHelpers

variable {ι : Type*}

private theorem nodup_queried_of_nodup {F : DNF ι} (hnd : ∀ t ∈ F, (t.map Prod.fst).Nodup)
    (ρ : PartialAssignment ι) : (F.queried ρ).Nodup := by
  unfold DNF.queried
  cases ht : F.firstTerm ρ with
  | none => simp
  | some t =>
    simpa [Term.freeVars] using
      ((List.filter_sublist (l := t)).map Prod.fst).nodup
        (hnd t (List.mem_of_find?_eq_some ht))

private theorem length_queried_le {F : DNF ι} {s : ℕ} (hs : ∀ t ∈ F, t.length ≤ s)
    (ρ : PartialAssignment ι) : (F.queried ρ).length ≤ s := by
  unfold DNF.queried
  cases ht : F.firstTerm ρ with
  | none => simp
  | some t =>
    simp only [Option.map_some, Option.getD_some, Term.freeVars, List.length_map]
    exact (List.length_filter_le _ _).trans (hs t (List.mem_of_find?_eq_some ht))

private theorem firstTerm_eq_of_extends_aux {F : DNF ι} {ρ θ : PartialAssignment ι}
    {t : Term ι} (ht : F.firstTerm ρ = some t) (h : θ.Extends ρ) (hθ : ¬ t.FalsifiedBy θ) :
    F.firstTerm θ = some t := by
  rw [DNF.firstTerm, List.find?_eq_some_iff_append] at ht ⊢
  obtain ⟨-, as, bs, rfl, has⟩ := ht
  refine ⟨by simp [hθ], as, bs, rfl, fun a ha => ?_⟩
  have haρ : a.FalsifiedBy ρ := by simpa using has a ha
  simpa using haρ.mono h

private theorem fst_lt_of_mem_stageCode_aux [DecidableEq ι] {t : Term ι} {y : ι → Bool}
    {W : List ι} (hW : ∀ v ∈ W, v ∈ t.map Prod.fst) {e : ℕ × Bool × Bool}
    (he : e ∈ t.stageCode y W) : e.1 < t.length := by
  induction W with
  | nil => simp [Term.stageCode] at he
  | cons v W ih =>
    rcases List.mem_cons.1 he with rfl | he
    · simpa using List.idxOf_lt_length_iff.2 (hW v (by simp))
    · exact ih (fun w hw => hW w (by simp [hw])) he

private theorem satisfying_of_mem_aux [DecidableEq ι] {t : Term ι} (ht : (t.map Prod.fst).Nodup)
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

/-- Whole-term key lemma: if `θ` extends `ρ` AND sets every variable in `W = F.queried ρ` to
`t.satisfying`, then `F.firstTerm θ = some t` regardless of what `θ` assigns outside `W`. -/
private theorem firstTerm_eq_of_extends_and_sat [DecidableEq ι] {F : DNF ι}
    (hnd : ∀ t ∈ F, (t.map Prod.fst).Nodup) {ρ θ : PartialAssignment ι} {t : Term ι}
    (ht : F.firstTerm ρ = some t)
    (hθ_ext : ∀ i b, ρ i = some b → θ i = some b)
    (hθ_sat : ∀ v ∈ F.queried ρ, θ v = some (t.satisfying v)) :
    F.firstTerm θ = some t := by
  refine firstTerm_eq_of_extends_aux ht hθ_ext ?_
  rintro ⟨l, hl, hθl⟩
  cases hρl : ρ l.1 with
  | none =>
    have hmem : l.1 ∈ F.queried ρ := by
      simp only [DNF.queried, ht, Option.map_some, Option.getD_some]
      exact Term.mem_freeVars.2 ⟨l.2, hl, hρl⟩
    have hsat := hθ_sat l.1 hmem
    rw [satisfying_of_mem_aux (hnd t (List.mem_of_find?_eq_some ht)) hl] at hsat
    rw [hsat] at hθl
    exact Bool.not_ne_self l.2 (Option.some.inj hθl).symm
  | some c =>
    have hnotF : ¬ t.FalsifiedBy ρ := by simpa using List.find?_some ht
    have hce : θ l.1 = some c := hθ_ext l.1 c hρl
    rw [hce] at hθl
    exact hnotF ⟨l, hl, hθl ▸ hρl⟩

/-- Forward single-block decoder: replays `code` on `F`, updating `θy` with `y` values to locate
successive terms and updating `θx` with `x` values to advance the common tree. -/
private def blockDecodeAux [DecidableEq ι] (F : DNF ι) :
    Option (Term ι) → PartialAssignment ι → PartialAssignment ι → Finset ι →
      List (ℕ × Bool × Bool × Bool) → PartialAssignment ι × Finset ι
  | _, _, θx, Q, [] => (θx, Q)
  | cur, θy, θx, Q, (j, by_, e, bx) :: c =>
    let t := cur.getD ((F.firstTerm θy).getD [])
    match (t.map Prod.fst)[j]? with
    | none => (θx, Q)
    | some v =>
      blockDecodeAux F (if e then none else some t)
        (Function.update θy v (some by_))
        (Function.update θx v (some bx))
        (insert v Q) c

private def blockDecode [DecidableEq ι] (F : DNF ι) (θ : PartialAssignment ι)
    (c : List (ℕ × Bool × Bool × Bool)) : PartialAssignment ι × Finset ι :=
  blockDecodeAux F none θ θ ∅ c

private theorem blockDecodeAux_stage [DecidableEq ι] {F : DNF ι} {t : Term ι} {W : List ι}
    (hW : ∀ v ∈ W, v ∈ t.map Prod.fst) (hne : W ≠ []) (y x : ι → Bool)
    (θy θx : PartialAssignment ι) (Q : Finset ι) (c : List (ℕ × Bool × Bool × Bool)) :
    blockDecodeAux F (some t) θy θx Q
        ((t.stageCode y W).zipWith (fun p v => (p.1, p.2.1, p.2.2, x v)) W ++ c) =
      blockDecodeAux F none (θy.assign W.toFinset y) (θx.assign W.toFinset x)
        (Q ∪ W.toFinset) c := by
  induction W generalizing θy θx Q with
  | nil => exact absurd rfl hne
  | cons v W ih =>
    have hidx : (t.map Prod.fst)[(t.map Prod.fst).idxOf v]? = some v :=
      List.getElem?_idxOf (hW v List.mem_cons_self)
    have hass (θ : PartialAssignment ι) (g : ι → Bool) (L : List ι) :
        PartialAssignment.assign (Function.update θ v (some (g v))) L.toFinset g =
          θ.assign (v :: L).toFinset g := by
      funext i
      by_cases hi : i ∈ L.toFinset
      · simp [PartialAssignment.assign_of_mem, hi]
      · rcases eq_or_ne i v with rfl | hne <;>
          simp [PartialAssignment.assign_of_mem, PartialAssignment.assign_of_notMem, hi, hne]
    have hset (L : List ι) : insert v Q ∪ L.toFinset = Q ∪ (v :: L).toFinset := by
      rw [List.toFinset_cons, Finset.union_insert, Finset.insert_union]
    simp only [Term.stageCode, List.zipWith_cons_cons, List.cons_append, blockDecodeAux,
      Option.getD_some, hidx]
    cases W with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte, Term.stageCode, List.zipWith_nil_left,
        List.nil_append, ← hass θy y [], ← hass θx x [], ← hset [], List.toFinset_nil,
        Finset.union_empty]
      rw [PartialAssignment.assign, Finset.piecewise_empty, PartialAssignment.assign,
        Finset.piecewise_empty]
    | cons w W =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      rw [ih (fun u hu => hW u (List.mem_cons_of_mem _ hu)) (List.cons_ne_nil _ _),
        hass θy y (w :: W), hass θx x (w :: W), hset (w :: W)]

private theorem graft_ind [DecidableEq ι] {V : List ι} {ρ : PartialAssignment ι}
    (hnd : V.Nodup) (hfree : ∀ v ∈ V, ρ v = none)
    (k : (ι → Bool) → DecisionTree ι (PartialAssignment ι)) (a : ι → Bool)
    (P : PartialAssignment ι → DecisionTree ι (PartialAssignment ι) → Prop)
    (hnode : ∀ ρ' i t₀ t₁, ρ' i = none →
      P (Function.update ρ' i (some false)) t₀ →
      P (Function.update ρ' i (some true)) t₁ →
      P ρ' (.node i t₀ t₁))
    (hk : ∀ b : ι → Bool, P (ρ.assign V.toFinset b) (k (fun j => if j ∈ V then b j else a j))) :
    P ρ (DecisionTree.graft V k a) := by
  induction V generalizing ρ a with
  | nil =>
    have hass : ρ.assign ([] : List ι).toFinset a = ρ := by
      rw [List.toFinset_nil, PartialAssignment.assign, Finset.piecewise_empty]
    have hfun : (fun j => if j ∈ ([] : List ι) then a j else a j) = a := by
      funext j; simp
    have h0 := hk a
    rw [hass, hfun] at h0
    exact h0
  | cons i l ih =>
    obtain ⟨hil, hl_nd⟩ := List.nodup_cons.1 hnd
    have hifree : ρ i = none := hfree i List.mem_cons_self
    have hlfree : ∀ b : Bool, ∀ v ∈ l, (Function.update ρ i (some b)) v = none := fun b v hv => by
      have hne : v ≠ i := fun h => hil (h ▸ hv)
      rw [Function.update_of_ne hne]
      exact hfree v (List.mem_cons_of_mem _ hv)
    have hstep (b : Bool) : P (Function.update ρ i (some b))
        (DecisionTree.graft l k (Function.update a i b)) := by
      refine ih hl_nd (hlfree b) (Function.update a i b) fun c => ?_
      have heq_ρ : PartialAssignment.assign (Function.update ρ i (some b)) l.toFinset c =
          ρ.assign (i :: l).toFinset (Function.update c i b) := by
        funext j
        by_cases hj : j ∈ l.toFinset
        · have hne : j ≠ i := fun h => hil (h ▸ List.mem_toFinset.1 hj)
          have hj' : j ∈ (i :: l).toFinset := by simp [List.mem_toFinset.1 hj]
          rw [PartialAssignment.assign_of_mem hj, PartialAssignment.assign_of_mem hj',
            Function.update_of_ne hne]
        · rcases eq_or_ne j i with rfl | hne
          · have hj' : j ∈ (j :: l).toFinset := by simp
            rw [PartialAssignment.assign_of_notMem hj, PartialAssignment.assign_of_mem hj',
              Function.update_self, Function.update_self]
          · have hj' : j ∉ (i :: l).toFinset := by simp [hne, List.mem_toFinset.not.1 hj]
            rw [PartialAssignment.assign_of_notMem hj, PartialAssignment.assign_of_notMem hj',
              Function.update_of_ne hne]
      have heq_f : (fun j => if j ∈ l then c j else Function.update a i b j) =
          (fun j => if j ∈ i :: l then Function.update c i b j else a j) := by
        funext j
        by_cases hj : j ∈ l
        · have hne : j ≠ i := fun h => hil (h ▸ hj)
          simp [hj, hne]
        · rcases eq_or_ne j i with rfl | hne
          · simp [hj]
          · simp [hj, hne]
      rw [heq_ρ, heq_f]
      exact hk (Function.update c i b)
    exact hnode ρ i _ _ hifree (hstep false) (hstep true)

end TermHelpers

section SingleBlock

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Whole-term block encoding of a DNF `F` starting at `ρ` along witness `y` until at least `D`
variables are queried (never splitting a term mid-way). -/
private def blockEncode (F : DNF ι) (D : ℕ) (ρ : PartialAssignment ι) (y x : ι → Bool) :
    List ι × (ι → Bool) × List (ℕ × Bool × Bool × Bool) :=
  if D = 0 then ([], fun _ => false, [])
  else if hq : F.queried ρ = [] then ([], fun _ => false, [])
  else
    let W := F.queried ρ
    let t := (F.firstTerm ρ).getD []
    have := DNF.card_free_assign_lt hq y
    let recRes := blockEncode F (D - W.length) (ρ.assign W.toFinset y) y x
    let sat : ι → Bool := fun v => if v ∈ W.toFinset then t.satisfying v else recRes.2.1 v
    let stCode : List (ℕ × Bool × Bool × Bool) :=
      (t.stageCode y W).zipWith (fun p v => (p.1, p.2.1, p.2.2, x v)) W
    (W ++ recRes.1, sat, stCode ++ recRes.2.2)
termination_by #ρ.free
decreasing_by exact this

/-- The list of variables queried in one whole-term block along witness `y` (independent of `x`). -/
private def blockVars (F : DNF ι) (D : ℕ) (ρ : PartialAssignment ι) (y : ι → Bool) : List ι :=
  (blockEncode F D ρ y (fun _ => false)).1

private theorem blockEncode_fst_eq (F : DNF ι) (D : ℕ) (ρ : PartialAssignment ι)
    (y x₁ x₂ : ι → Bool) :
    (blockEncode F D ρ y x₁).1 = (blockEncode F D ρ y x₂).1 := by
  by_cases hD : D = 0
  · simp [blockEncode, hD]
  · by_cases hq : F.queried ρ = []
    · simp [blockEncode, hD, hq]
    · unfold blockEncode
      simp only [hD, hq, ↓reduceIte, ↓reduceDIte]
      exact congrArg (F.queried ρ ++ ·)
        (blockEncode_fst_eq F (D - (F.queried ρ).length)
          (ρ.assign (F.queried ρ).toFinset y) y x₁ x₂)
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt hq y

private theorem blockEncode_fst_eq_blockVars (F : DNF ι) (D : ℕ) (ρ : PartialAssignment ι)
    (y x : ι → Bool) : (blockEncode F D ρ y x).1 = blockVars F D ρ y :=
  blockEncode_fst_eq F D ρ y x _

private theorem mem_free_of_mem_blockEncode {F : DNF ι} {D : ℕ} {ρ : PartialAssignment ι}
    {y x : ι → Bool} {v : ι} (hv : v ∈ (blockEncode F D ρ y x).1) : v ∈ ρ.free := by
  by_cases hD : D = 0
  · simp [blockEncode, hD] at hv
  · by_cases hq : F.queried ρ = []
    · simp [blockEncode, hD, hq] at hv
    · unfold blockEncode at hv
      simp only [hD, hq, ↓reduceIte, ↓reduceDIte, List.mem_append] at hv
      rcases hv with hW | hrec
      · exact DNF.toFinset_queried_subset_free (List.mem_toFinset.2 hW)
      · have hmem := mem_free_of_mem_blockEncode hrec
        rw [PartialAssignment.free_assign] at hmem
        exact (Finset.mem_sdiff.1 hmem).1
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt hq y

private theorem nodup_blockEncode {F : DNF ι} (hnd : ∀ t ∈ F, (t.map Prod.fst).Nodup)
    (D : ℕ) (ρ : PartialAssignment ι) (y x : ι → Bool) :
    (blockEncode F D ρ y x).1.Nodup := by
  by_cases hD : D = 0
  · simp [blockEncode, hD]
  · by_cases hq : F.queried ρ = []
    · simp [blockEncode, hD, hq]
    · unfold blockEncode
      simp only [hD, hq, ↓reduceIte, ↓reduceDIte]
      refine List.nodup_append.2 ⟨nodup_queried_of_nodup hnd ρ,
        nodup_blockEncode hnd _ _ y x, fun v hvW w hwrec hEq => ?_⟩
      subst hEq
      have hfree := mem_free_of_mem_blockEncode hwrec
      rw [PartialAssignment.free_assign] at hfree
      exact (Finset.mem_sdiff.1 hfree).2 (List.mem_toFinset.2 hvW)
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt hq y

private theorem length_blockEncode_bounds {F : DNF ι} {s : ℕ} (hs : ∀ t ∈ F, t.length ≤ s)
    {D : ℕ} {ρ : PartialAssignment ι} {y x : ι → Bool} (hD : D ≤ F.pathLength ρ y) :
    D ≤ (blockEncode F D ρ y x).1.length ∧ (blockEncode F D ρ y x).1.length ≤ D + s := by
  by_cases hD0 : D = 0
  · subst hD0; simp [blockEncode]
  · by_cases hq : F.queried ρ = []
    · rw [DNF.pathLength_of_queried_eq_nil hq] at hD; omega
    · unfold blockEncode
      simp only [hD0, hq, ↓reduceIte, ↓reduceDIte, List.length_append]
      have hW_le := length_queried_le hs ρ
      by_cases hle : D ≤ (F.queried ρ).length
      · have hsub : D - (F.queried ρ).length = 0 := Nat.sub_eq_zero_of_le hle
        rw [hsub]; simp only [blockEncode, ↓reduceIte, List.length_nil, add_zero]; omega
      · have hrec := length_blockEncode_bounds hs (D := D - (F.queried ρ).length)
          (ρ := ρ.assign (F.queried ρ).toFinset y) (y := y) (x := x)
          (by rw [DNF.pathLength_of_queried_ne_nil hq] at hD; omega)
        omega
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt hq y

private theorem length_blockEncode_le {F : DNF ι} {s : ℕ} (hs : ∀ t ∈ F, t.length ≤ s)
    (D : ℕ) (ρ : PartialAssignment ι) (y x : ι → Bool) :
    (blockEncode F D ρ y x).1.length ≤ D + s := by
  by_cases hD0 : D = 0
  · subst hD0; simp [blockEncode]
  · by_cases hq : F.queried ρ = []
    · simp [blockEncode, hD0, hq]
    · unfold blockEncode
      simp only [hD0, hq, ↓reduceIte, ↓reduceDIte, List.length_append]
      have hW_le := length_queried_le hs ρ
      have hrec := length_blockEncode_le hs (D - (F.queried ρ).length)
        (ρ.assign (F.queried ρ).toFinset y) y x
      by_cases hle : D ≤ (F.queried ρ).length
      · have hsub : D - (F.queried ρ).length = 0 := Nat.sub_eq_zero_of_le hle
        rw [hsub]; simp only [blockEncode, ↓reduceIte, List.length_nil, add_zero]; omega
      · omega
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt hq y

private theorem length_blockEncode_code_eq (F : DNF ι) (D : ℕ) (ρ : PartialAssignment ι)
    (y x : ι → Bool) :
    (blockEncode F D ρ y x).2.2.length = (blockEncode F D ρ y x).1.length := by
  by_cases hD0 : D = 0
  · simp [blockEncode, hD0]
  · by_cases hq : F.queried ρ = []
    · simp [blockEncode, hD0, hq]
    · unfold blockEncode
      simp only [hD0, hq, ↓reduceIte, ↓reduceDIte, List.length_append, List.length_zipWith,
        Term.length_stageCode, min_self]
      rw [length_blockEncode_code_eq F (D - (F.queried ρ).length)
        (ρ.assign (F.queried ρ).toFinset y) y x]
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt hq y

private theorem fst_lt_of_mem_blockEncode_code {F : DNF ι} {s : ℕ} (hs : ∀ t ∈ F, t.length ≤ s)
    (D : ℕ) (ρ : PartialAssignment ι) (y x : ι → Bool) {e : ℕ × Bool × Bool × Bool}
    (he : e ∈ (blockEncode F D ρ y x).2.2) : e.1 < s := by
  by_cases hD0 : D = 0
  · simp [blockEncode, hD0] at he
  · by_cases hq : F.queried ρ = []
    · simp [blockEncode, hD0, hq] at he
    · unfold blockEncode at he
      simp only [hD0, hq, ↓reduceIte, ↓reduceDIte, List.mem_append] at he
      rcases he with he | he
      · cases ht : F.firstTerm ρ with
        | none => simp [DNF.queried, ht] at hq
        | some t =>
          rw [ht, Option.getD_some] at he
          obtain ⟨i, hi1, _, rfl⟩ := List.mem_iff_getElem.1 he
          rw [List.getElem_zipWith]
          have hmem : (t.stageCode y (F.queried ρ))[i]'(by
              rw [List.length_zipWith, Term.length_stageCode, min_self] at hi1
              rw [Term.length_stageCode]; exact hi1) ∈ t.stageCode y (F.queried ρ) :=
            List.getElem_mem _
          have hW : ∀ v ∈ F.queried ρ, v ∈ t.map Prod.fst := by
            intro v hv
            simp only [DNF.queried, ht, Option.map_some, Option.getD_some] at hv
            obtain ⟨b, hb, -⟩ := Term.mem_freeVars.1 hv
            exact List.mem_map.2 ⟨(v, b), hb, rfl⟩
          exact (fst_lt_of_mem_stageCode_aux hW hmem).trans_le
            (hs t (List.mem_of_find?_eq_some ht))
      · exact fst_lt_of_mem_blockEncode_code hs (D - (F.queried ρ).length)
          (ρ.assign (F.queried ρ).toFinset y) y x he
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt hq y

private theorem blockDecodeAux_encode {F : DNF ι} (hnd : ∀ t ∈ F, (t.map Prod.fst).Nodup)
    (D : ℕ) (ρ θy θx : PartialAssignment ι) (y x : ι → Bool) (Q : Finset ι)
    (hθ_ext : θy.Extends ρ)
    (hθ_sat : ∀ v ∈ (blockEncode F D ρ y x).1, θy v = some ((blockEncode F D ρ y x).2.1 v)) :
    blockDecodeAux F none θy θx Q (blockEncode F D ρ y x).2.2 =
      (θx.assign (blockEncode F D ρ y x).1.toFinset x,
       Q ∪ (blockEncode F D ρ y x).1.toFinset) := by
  by_cases hD0 : D = 0
  · simp only [blockEncode, hD0, ↓reduceIte, blockDecodeAux, List.toFinset_nil,
      Finset.union_empty]
    rw [PartialAssignment.assign, Finset.piecewise_empty]
  · by_cases hq : F.queried ρ = []
    · simp only [blockEncode, hD0, hq, ↓reduceIte, ↓reduceDIte, blockDecodeAux, List.toFinset_nil,
        Finset.union_empty]
      rw [PartialAssignment.assign, Finset.piecewise_empty]
    · cases ht : F.firstTerm ρ with
      | none => simp [DNF.queried, ht] at hq
      | some t =>
        have hW_sub : ∀ v ∈ F.queried ρ, v ∈ t.map Prod.fst := by
          intro v hv
          simp only [DNF.queried, ht, Option.map_some, Option.getD_some] at hv
          obtain ⟨b, hb, -⟩ := Term.mem_freeVars.1 hv
          exact List.mem_map.2 ⟨(v, b), hb, rfl⟩
        have hθ_satW : ∀ v ∈ F.queried ρ, θy v = some (t.satisfying v) := by
          intro v hv
          have h1 := hθ_sat v (by
            rw [blockEncode]
            simp only [hD0, hq, ↓reduceIte, ↓reduceDIte, List.mem_append]; exact Or.inl hv)
          conv_rhs at h1 => rw [blockEncode]
          simpa [hD0, hq, ht, hv] using h1
        have hft : F.firstTerm θy = some t :=
          firstTerm_eq_of_extends_and_sat hnd ht hθ_ext hθ_satW
        have hzip_ne :
            ((t.stageCode y (F.queried ρ)).zipWith
              (fun p v => (p.1, p.2.1, p.2.2, x v)) (F.queried ρ)) ≠ [] := by
          intro hnil
          have hlen := congrArg List.length hnil
          simp only [List.length_zipWith, Term.length_stageCode, min_self, List.length_nil] at hlen
          exact hq (List.eq_nil_of_length_eq_zero hlen)
        have hnone_eq : ∀ c,
            blockDecodeAux F none θy θx Q
              (((t.stageCode y (F.queried ρ)).zipWith
                (fun p v => (p.1, p.2.1, p.2.2, x v)) (F.queried ρ)) ++ c) =
            blockDecodeAux F (some t) θy θx Q
              (((t.stageCode y (F.queried ρ)).zipWith
                (fun p v => (p.1, p.2.1, p.2.2, x v)) (F.queried ρ)) ++ c) := by
          intro c
          obtain ⟨⟨j, by_, e, bx⟩, tl, hcons⟩ := List.exists_cons_of_ne_nil hzip_ne
          rw [hcons, List.cons_append]
          simp only [blockDecodeAux, Option.getD_none, Option.getD_some, hft]
        have hθy'_ext : (θy.assign (F.queried ρ).toFinset y).Extends
            (ρ.assign (F.queried ρ).toFinset y) := by
          intro i b hi
          by_cases hiW : i ∈ (F.queried ρ).toFinset
          · simp only [PartialAssignment.assign_of_mem hiW] at hi ⊢; exact hi
          · simp only [PartialAssignment.assign_of_notMem hiW] at hi ⊢; exact hθ_ext i b hi
        have hθy'_sat : ∀ v ∈ (blockEncode F (D - (F.queried ρ).length)
              (ρ.assign (F.queried ρ).toFinset y) y x).1,
            (θy.assign (F.queried ρ).toFinset y) v =
              some ((blockEncode F (D - (F.queried ρ).length)
                (ρ.assign (F.queried ρ).toFinset y) y x).2.1 v) := by
          intro v hv
          have hv_notW : v ∉ (F.queried ρ).toFinset := by
            have hf := mem_free_of_mem_blockEncode hv
            rw [PartialAssignment.free_assign] at hf
            exact (Finset.mem_sdiff.1 hf).2
          rw [PartialAssignment.assign_of_notMem hv_notW]
          have h1 := hθ_sat v (by
            rw [blockEncode]
            simp only [hD0, hq, ↓reduceIte, ↓reduceDIte, List.mem_append]; exact Or.inr hv)
          conv_rhs at h1 => rw [blockEncode]
          have hv_notL : v ∉ F.queried ρ := fun h => hv_notW (List.mem_toFinset.2 h)
          simpa [hD0, hq, hv_notL] using h1
        have hrec := blockDecodeAux_encode hnd (D - (F.queried ρ).length)
          (ρ.assign (F.queried ρ).toFinset y) (θy.assign (F.queried ρ).toFinset y)
          (θx.assign (F.queried ρ).toFinset x) y x (Q ∪ (F.queried ρ).toFinset)
          hθy'_ext hθy'_sat
        have hstep_lhs :
            blockDecodeAux F none θy θx Q (blockEncode F D ρ y x).2.2 =
              ((θx.assign (F.queried ρ).toFinset x).assign
                  (blockEncode F (D - (F.queried ρ).length)
                    (ρ.assign (F.queried ρ).toFinset y) y x).1.toFinset x,
               Q ∪ (F.queried ρ).toFinset ∪
                  (blockEncode F (D - (F.queried ρ).length)
                    (ρ.assign (F.queried ρ).toFinset y) y x).1.toFinset) := by
          conv_lhs => rw [blockEncode]
          simp only [hD0, hq, ↓reduceIte, ↓reduceDIte, ht, Option.getD_some]
          rw [hnone_eq, blockDecodeAux_stage hW_sub hq, hrec]
        rw [hstep_lhs]
        have hvars_eq : (blockEncode F D ρ y x).1 =
            F.queried ρ ++ (blockEncode F (D - (F.queried ρ).length)
              (ρ.assign (F.queried ρ).toFinset y) y x).1 := by
          conv_lhs => rw [blockEncode]
          simp only [hD0, hq, ↓reduceIte, ↓reduceDIte]
        rw [hvars_eq]
        refine Prod.ext ?_ ?_
        · funext i; dsimp only
          by_cases hi : i ∈ (F.queried ρ ++ (blockEncode F (D - (F.queried ρ).length)
              (ρ.assign (F.queried ρ).toFinset y) y x).1).toFinset
          · rw [PartialAssignment.assign_of_mem hi]
            simp only [List.toFinset_append, Finset.mem_union] at hi
            by_cases h2 : i ∈ (blockEncode F (D - (F.queried ρ).length)
                (ρ.assign (F.queried ρ).toFinset y) y x).1.toFinset
            · rw [PartialAssignment.assign_of_mem h2]
            · rw [PartialAssignment.assign_of_notMem h2,
                PartialAssignment.assign_of_mem (hi.resolve_right h2)]
          · rw [PartialAssignment.assign_of_notMem hi]
            simp only [List.toFinset_append, Finset.mem_union, not_or] at hi
            rw [PartialAssignment.assign_of_notMem hi.2, PartialAssignment.assign_of_notMem hi.1]
        · dsimp only; rw [List.toFinset_append, Finset.union_assoc]
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt hq y

end SingleBlock

section MultiBlock

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Canonical choice of witness `(j, y)` for a DNF `F j` having a canonical path of length at
least `D` under `ρ`, or `none` if all DNFs already have path length `< D`. -/
private noncomputable def firstDeepDNF {n : ℕ} (F : Fin n → DNF ι) (D : ℕ)
    (ρ : PartialAssignment ι) : Option (Fin n × (ι → Bool)) := by
  classical
  exact if h : ∃ j : Fin n, ∃ y : ι → Bool, D ≤ (F j).pathLength ρ y then
    some (Classical.choose h, Classical.choose (Classical.choose_spec h))
  else none

private theorem firstDeepDNF_eq_none_iff {n : ℕ} (F : Fin n → DNF ι) (D : ℕ)
    (ρ : PartialAssignment ι) :
    firstDeepDNF F D ρ = none ↔ ∀ j : Fin n, ∀ y : ι → Bool, (F j).pathLength ρ y < D := by
  classical
  unfold firstDeepDNF
  split_ifs with h
  · simp only [false_iff, not_forall, not_lt]
    exact h
  · push Not at h
    exact ⟨fun _ => h, fun _ => rfl⟩

private theorem firstDeepDNF_spec {n : ℕ} {F : Fin n → DNF ι} {D : ℕ}
    {ρ : PartialAssignment ι} {j : Fin n} {y : ι → Bool}
    (h : firstDeepDNF F D ρ = some (j, y)) : D ≤ (F j).pathLength ρ y := by
  classical
  unfold firstDeepDNF at h
  split_ifs at h with hex
  rcases Prod.ext_iff.1 (Option.some.inj h) with ⟨rfl, rfl⟩
  exact Classical.choose_spec (Classical.choose_spec hex)

/-- Common decision tree for a DNF family `F : Fin n → DNF ι` with depth target `D` and budget
`M` blocks: at each node, picks a deep DNF, queries its whole-term block variables `blockVars`,
and recurses on the remaining budget. Leaves hold the accumulated partial assignment. -/
noncomputable def commonTree {n : ℕ} (F : Fin n → DNF ι) (D : ℕ) :
    ℕ → PartialAssignment ι → DecisionTree ι (PartialAssignment ι)
  | 0, ρ => DecisionTree.leaf ρ
  | M + 1, ρ =>
    match firstDeepDNF F D ρ with
    | none => DecisionTree.leaf ρ
    | some (j, y) =>
      let V := blockVars (F j) D ρ y
      DecisionTree.graft V (fun a => commonTree F D M (ρ.assign V.toFinset a)) (fun _ => false)

/-- Depth bound for `commonTree`: at most `M * (D + s)` when every term in every `F j` has length
at most `s`. -/
theorem depth_commonTree_le {n s : ℕ} {F : Fin n → DNF ι}
    (hs : ∀ j, ∀ t ∈ F j, t.length ≤ s) (D M : ℕ) (ρ : PartialAssignment ι) :
    (commonTree F D M ρ).depth ≤ M * (D + s) := by
  induction M generalizing ρ with
  | zero => simp [commonTree]
  | succ M ih =>
    unfold commonTree
    cases hfd : firstDeepDNF F D ρ with
    | none => simp
    | some jy =>
      rcases jy with ⟨j, y⟩
      have hV : (blockVars (F j) D ρ y).length ≤ D + s :=
        length_blockEncode_le (hs j) D ρ y _
      refine (DecisionTree.depth_graft_le _ _ _ (d := M * (D + s)) (fun a => ih _)).trans ?_
      calc (blockVars (F j) D ρ y).length + M * (D + s)
          ≤ (D + s) + M * (D + s) := Nat.add_le_add_right hV _
        _ = (M + 1) * (D + s) := by ring

/-- At every input `x`, `(commonTree F D M ρ).eval x` extends `ρ` and agrees with `ρ.fill x`. -/
theorem eval_commonTree_extends_and_fill {n : ℕ} (F : Fin n → DNF ι) (D M : ℕ)
    (ρ : PartialAssignment ι) (x : ι → Bool) :
    ((commonTree F D M ρ).eval x).Extends ρ ∧
      ((commonTree F D M ρ).eval x).fill x = ρ.fill x := by
  induction M generalizing ρ with
  | zero => exact ⟨PartialAssignment.Extends.refl ρ, rfl⟩
  | succ M ih =>
    unfold commonTree
    cases hfd : firstDeepDNF F D ρ with
    | none => exact ⟨PartialAssignment.Extends.refl ρ, rfl⟩
    | some jy =>
      rcases jy with ⟨j, y⟩
      rw [DecisionTree.eval_graft]
      set V := blockVars (F j) D ρ y
      have hV_free : V.toFinset ⊆ ρ.free := fun v hv =>
        mem_free_of_mem_blockEncode (List.mem_toFinset.1 hv)
      have hassign_eq :
          ρ.assign V.toFinset (fun v => if v ∈ V then x v else false) = ρ.assign V.toFinset x := by
        funext i
        by_cases hi : i ∈ V.toFinset
        · simp only [PartialAssignment.assign_of_mem hi, List.mem_toFinset.1 hi, ↓reduceIte]
        · simp only [PartialAssignment.assign_of_notMem hi]
      rw [hassign_eq]
      have hstep := ih (ρ.assign V.toFinset x)
      refine ⟨hstep.1.trans (PartialAssignment.extends_assign hV_free x), hstep.2.trans ?_⟩
      funext i
      by_cases hi : i ∈ V.toFinset
      · rw [PartialAssignment.fill_of_eq_some (PartialAssignment.assign_of_mem hi x),
          PartialAssignment.fill_of_eq_none (PartialAssignment.mem_free.1 (hV_free hi))]
      · simp only [PartialAssignment.fill, PartialAssignment.assign_of_notMem hi]

/-- Structural path-tree induction principle for `commonTree`: any relation `P ρ t` closed under
`leaf ρ` and `node i t₀ t₁` at free coordinates `ρ i = none` holds for `commonTree F D M ρ`
whenever every term of every `F j` has distinct variables. -/
theorem commonTree_ind {n : ℕ} {F : Fin n → DNF ι}
    (hnd : ∀ j, ∀ t ∈ F j, (t.map Prod.fst).Nodup) (D M : ℕ) (ρ : PartialAssignment ι)
    (P : PartialAssignment ι → DecisionTree ι (PartialAssignment ι) → Prop)
    (hleaf : ∀ ρ', P ρ' (.leaf ρ'))
    (hnode : ∀ ρ' i t₀ t₁, ρ' i = none →
      P (Function.update ρ' i (some false)) t₀ →
      P (Function.update ρ' i (some true)) t₁ →
      P ρ' (.node i t₀ t₁)) :
    P ρ (commonTree F D M ρ) := by
  induction M generalizing ρ with
  | zero => exact hleaf ρ
  | succ M ih =>
    unfold commonTree
    cases hfd : firstDeepDNF F D ρ with
    | none => exact hleaf ρ
    | some jy =>
      rcases jy with ⟨j, y⟩
      set V := blockVars (F j) D ρ y
      have hV_nd : V.Nodup := nodup_blockEncode (hnd j) D ρ y _
      have hV_free : ∀ v ∈ V, ρ v = none := fun v hv =>
        PartialAssignment.mem_free.1 (mem_free_of_mem_blockEncode hv)
      refine graft_ind hV_nd hV_free
        (fun a => commonTree F D M (ρ.assign V.toFinset a)) (fun _ => false) P hnode fun b => ?_
      have hass : ρ.assign V.toFinset (fun u => if u ∈ V then b u else false) =
          ρ.assign V.toFinset b := by
        funext u
        by_cases hu : u ∈ V.toFinset
        · simp only [PartialAssignment.assign_of_mem hu, List.mem_toFinset.1 hu, ↓reduceIte]
        · simp only [PartialAssignment.assign_of_notMem hu]
      rw [hass]
      exact ih (ρ.assign V.toFinset b)

/-- `ρ` is **multi-switching good** for `(F, D, M)` if at every leaf
`ρ' = (commonTree F D M ρ).eval x`, every DNF `F j` has canonical path length `< D` (hence
decision tree complexity `< D`). -/
def MultiSwitchGood {n : ℕ} (F : Fin n → DNF ι) (D M : ℕ) (ρ : PartialAssignment ι) : Prop :=
  ∀ x : ι → Bool, ∀ j : Fin n, ∀ y : ι → Bool,
    (F j).pathLength ((commonTree F D M ρ).eval x) y < D

/-- Classical decidability of `MultiSwitchGood`. -/
noncomputable local instance instDecidableMultiSwitchGood {n : ℕ} (F : Fin n → DNF ι)
    (D M : ℕ) (ρ : PartialAssignment ι) : Decidable (MultiSwitchGood F D M ρ) :=
  Classical.propDecidable _

/-- At every leaf of a multi-switching-good restriction, every `F j` has decision tree complexity
below `D`. -/
theorem complexity_lt_of_multiSwitchGood {n : ℕ} {F : Fin n → DNF ι} {D M : ℕ}
    {ρ : PartialAssignment ι} (hgood : MultiSwitchGood F D M ρ) (x : ι → Bool) (j : Fin n) :
    DecisionTree.complexity
      (fun z => DNF.eval (((commonTree F D M ρ).eval x).fill z) (F j)) < D :=
  DNF.complexity_lt_of_forall_pathLength_lt (hgood x j)

/-- Multi-block encoder: runs `M` successive `blockEncode` steps along `x`. -/
private noncomputable def multiEncode {n : ℕ} (F : Fin n → DNF ι) (D : ℕ) :
    ℕ → PartialAssignment ι → (ι → Bool) →
      PartialAssignment ι × List (Fin n × List (ℕ × Bool × Bool × Bool))
  | 0, ρ, _ => (ρ, [])
  | M + 1, ρ, x =>
    match firstDeepDNF F D ρ with
    | none => (ρ, [])
    | some (j, y) =>
      let res := blockEncode (F j) D ρ y x
      let V := res.1.toFinset
      let recOut := multiEncode F D M (ρ.assign V x) x
      (recOut.1.assign V res.2.1, (j, res.2.2) :: recOut.2)

/-- Multi-block forward decoder: decodes each `(j_b, code_b)` in order, accumulating the union `Q`
of all decoded variables and finally unassigning `Q` to recover `ρ`. -/
private def multiDecodeAux {n : ℕ} (F : Fin n → DNF ι) :
    PartialAssignment ι → Finset ι → List (Fin n × List (ℕ × Bool × Bool × Bool)) →
      PartialAssignment ι
  | θ, Q, [] => θ.unassign Q
  | θ, Q, (j, code) :: rest =>
    let step := blockDecode (F j) θ code
    multiDecodeAux F step.1 (Q ∪ step.2) rest

private def multiDecode {n : ℕ} (F : Fin n → DNF ι) (θ : PartialAssignment ι)
    (codes : List (Fin n × List (ℕ × Bool × Bool × Bool))) : PartialAssignment ι :=
  multiDecodeAux F θ ∅ codes

/-- Predicate that `(ρ, x)` executes `M` full blocks in `commonTree F D M ρ`. -/
private def RunsFullBlocks {n : ℕ} (F : Fin n → DNF ι) (D : ℕ) :
    ℕ → PartialAssignment ι → (ι → Bool) → Prop
  | 0, _, _ => True
  | M + 1, ρ, x =>
    ∃ j y, firstDeepDNF F D ρ = some (j, y) ∧
      RunsFullBlocks F D M (ρ.assign (blockVars (F j) D ρ y).toFinset x) x

/-- If `¬ MultiSwitchGood F D M ρ`, then some `x` completes `M` full blocks. -/
private theorem exists_runsFullBlocks_of_not_multiSwitchGood {n : ℕ} {F : Fin n → DNF ι}
    {D M : ℕ} {ρ : PartialAssignment ι} (hbad : ¬ MultiSwitchGood F D M ρ) :
    ∃ x : ι → Bool, RunsFullBlocks F D M ρ x := by
  unfold MultiSwitchGood at hbad
  push Not at hbad
  obtain ⟨x, j, y, hlen⟩ := hbad
  refine ⟨x, ?_⟩
  induction M generalizing ρ with
  | zero => trivial
  | succ M ih =>
    unfold commonTree at hlen
    cases hfd : firstDeepDNF F D ρ with
    | none =>
      rw [hfd] at hlen
      simp only [DecisionTree.eval_leaf] at hlen
      have hlt := (firstDeepDNF_eq_none_iff F D ρ).1 hfd j y
      omega
    | some jy =>
      rcases jy with ⟨j₀, y₀⟩
      rw [hfd] at hlen
      simp only [DecisionTree.eval_graft] at hlen
      set V := blockVars (F j₀) D ρ y₀
      have hassign_eq :
          ρ.assign V.toFinset (fun v => if v ∈ V then x v else false) = ρ.assign V.toFinset x := by
        funext i
        by_cases hi : i ∈ V.toFinset
        · simp only [PartialAssignment.assign_of_mem hi, List.mem_toFinset.1 hi, ↓reduceIte]
        · simp only [PartialAssignment.assign_of_notMem hi]
      rw [hassign_eq] at hlen
      exact ⟨j₀, y₀, hfd, ih hlen⟩

private theorem multiEncode_extends {n : ℕ} (F : Fin n → DNF ι) (D M : ℕ)
    (ρ : PartialAssignment ι) (x : ι → Bool) :
    (multiEncode F D M ρ x).1.Extends ρ := by
  induction M generalizing ρ with
  | zero => exact PartialAssignment.Extends.refl ρ
  | succ M ih =>
    cases hfd : firstDeepDNF F D ρ with
    | none => simp only [multiEncode, hfd]; exact PartialAssignment.Extends.refl ρ
    | some jy =>
      rcases jy with ⟨j, y⟩
      simp only [multiEncode, hfd]
      set res := blockEncode (F j) D ρ y x
      set V := res.1.toFinset
      intro i b hi
      have hiV : i ∉ V := fun hiV => by
        have hf := mem_free_of_mem_blockEncode (List.mem_toFinset.1 hiV)
        rw [PartialAssignment.mem_free] at hf
        rw [hf] at hi; cases hi
      rw [PartialAssignment.assign_of_notMem hiV]
      exact ih (ρ.assign V x) i b (by rw [PartialAssignment.assign_of_notMem hiV]; exact hi)

/-- `multiDecodeAux` inverts `multiEncode` whenever `(ρ, x)` runs `M` full blocks. -/
private theorem multiDecodeAux_multiEncode {n : ℕ} {F : Fin n → DNF ι}
    (hnd : ∀ j, ∀ t ∈ F j, (t.map Prod.fst).Nodup) {D M : ℕ} {ρ : PartialAssignment ι}
    {x : ι → Bool} (hrun : RunsFullBlocks F D M ρ x) (Q : Finset ι) :
    multiDecodeAux F (multiEncode F D M ρ x).1 Q (multiEncode F D M ρ x).2 = ρ.unassign Q := by
  induction M generalizing ρ Q with
  | zero => rfl
  | succ M ih =>
    obtain ⟨j, y, hfd, hrun'⟩ := hrun
    set res := blockEncode (F j) D ρ y x
    set V := res.1.toFinset
    set recOut := multiEncode F D M (ρ.assign V x) x
    have hV_eq : V = (blockVars (F j) D ρ y).toFinset :=
      congrArg List.toFinset (blockEncode_fst_eq_blockVars (F j) D ρ y x)
    have hV_free : V ⊆ ρ.free := fun v hv => mem_free_of_mem_blockEncode (List.mem_toFinset.1 hv)
    have hθ_ext : (recOut.1.assign V res.2.1).Extends ρ := by
      intro i b hi
      have hiV : i ∉ V := fun hiV => by
        have hf := hV_free hiV; rw [PartialAssignment.mem_free] at hf; rw [hf] at hi; cases hi
      rw [PartialAssignment.assign_of_notMem hiV]
      exact multiEncode_extends F D M (ρ.assign V x) x i b
        (by rw [PartialAssignment.assign_of_notMem hiV]; exact hi)
    have hθ_sat : ∀ v ∈ res.1, (recOut.1.assign V res.2.1) v = some (res.2.1 v) := fun v hv =>
      PartialAssignment.assign_of_mem (List.mem_toFinset.2 hv) res.2.1
    have hstep : blockDecode (F j) (recOut.1.assign V res.2.1) res.2.2 =
        ((recOut.1.assign V res.2.1).assign V x, V) := by
      simpa only [blockDecode, Finset.empty_union] using
        blockDecodeAux_encode (hnd j) D ρ (recOut.1.assign V res.2.1) (recOut.1.assign V res.2.1)
          y x ∅ hθ_ext hθ_sat
    have hassign_rec : (recOut.1.assign V res.2.1).assign V x = recOut.1 := by
      funext i
      by_cases hi : i ∈ V
      · rw [PartialAssignment.assign_of_mem hi]
        exact (multiEncode_extends F D M (ρ.assign V x) x i (x i)
          (PartialAssignment.assign_of_mem hi x)).symm
      · rw [PartialAssignment.assign_of_notMem hi, PartialAssignment.assign_of_notMem hi]
    have hme : multiEncode F D (M + 1) ρ x =
        (recOut.1.assign V res.2.1, (j, res.2.2) :: recOut.2) := by
      simp only [multiEncode, hfd, res, V, recOut]
    rw [hme]
    simp only [multiDecodeAux, hstep, hassign_rec]
    rw [ih (hV_eq ▸ hrun') (Q ∪ V)]
    exact PartialAssignment.unassign_union_assign hV_free x

private theorem multiDecode_multiEncode {n : ℕ} {F : Fin n → DNF ι}
    (hnd : ∀ j, ∀ t ∈ F j, (t.map Prod.fst).Nodup) {D M : ℕ} {ρ : PartialAssignment ι}
    {x : ι → Bool} (hrun : RunsFullBlocks F D M ρ x) :
    multiDecode F (multiEncode F D M ρ x).1 (multiEncode F D M ρ x).2 = ρ := by
  rw [multiDecode, multiDecodeAux_multiEncode hnd hrun, PartialAssignment.unassign_empty]

private theorem multiEncode_props {n s : ℕ} {F : Fin n → DNF ι}
    (hs : ∀ j, ∀ t ∈ F j, t.length ≤ s) (hnd : ∀ j, ∀ t ∈ F j, (t.map Prod.fst).Nodup)
    {D M : ℕ} {ρ : PartialAssignment ι} {x : ι → Bool} (hrun : RunsFullBlocks F D M ρ x) :
    let out := multiEncode F D M ρ x
    let Q := (out.2.map fun p => p.2.length).sum
    out.2.length = M ∧
      M * D ≤ Q ∧ Q ≤ M * (D + s) ∧
      #out.1.free = #ρ.free - Q ∧
      (∀ p ∈ out.2, D ≤ p.2.length ∧ p.2.length ≤ D + s ∧ ∀ e ∈ p.2, e.1 < s) := by
  induction M generalizing ρ with
  | zero => simp [multiEncode]
  | succ M ih =>
    obtain ⟨j, y, hfd, hrun'⟩ := hrun
    have hpath := firstDeepDNF_spec hfd
    set res := blockEncode (F j) D ρ y x
    set V := res.1.toFinset
    have hV_eq : V = (blockVars (F j) D ρ y).toFinset :=
      congrArg List.toFinset (blockEncode_fst_eq_blockVars (F j) D ρ y x)
    have hV_free : V ⊆ ρ.free := fun v hv => mem_free_of_mem_blockEncode (List.mem_toFinset.1 hv)
    have hV_card : #V = res.1.length := List.toFinset_card_of_nodup (nodup_blockEncode (hnd j) ..)
    have hlen_c : res.2.2.length = res.1.length := length_blockEncode_code_eq (F j) D ρ y x
    have hbounds := length_blockEncode_bounds (hs j) hpath (x := x)
    have hrec := ih (hV_eq ▸ hrun')
    dsimp only at hrec ⊢
    rcases hrec with ⟨hM, hQlo, hQhi, hfree_rec, hall_rec⟩
    have hme : multiEncode F D (M + 1) ρ x =
        ((multiEncode F D M (ρ.assign V x) x).1.assign V res.2.1,
         (j, res.2.2) :: (multiEncode F D M (ρ.assign V x) x).2) := by
      simp only [multiEncode, hfd, res, V]
    rw [hme]
    dsimp only
    have hfree_assign : #(ρ.assign V x).free = #ρ.free - #V := by
      rw [PartialAssignment.free_assign, Finset.card_sdiff_of_subset hV_free]
    have hfree_out :
        #((multiEncode F D M (ρ.assign V x) x).1.assign V res.2.1).free =
          #(multiEncode F D M (ρ.assign V x) x).1.free := by
      rw [PartialAssignment.free_assign, Finset.sdiff_eq_self_of_disjoint]
      refine Finset.disjoint_left.2 fun v hv hvV => ?_
      have hv_set := multiEncode_extends F D M (ρ.assign V x) x v (x v)
        (PartialAssignment.assign_of_mem hvV x)
      rw [PartialAssignment.mem_free] at hv; rw [hv] at hv_set; cases hv_set
    have hV_le : #V ≤ #ρ.free := Finset.card_le_card hV_free
    refine ⟨by simp [hM], ?_, ?_, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons]; rw [hlen_c]; nlinarith
    · simp only [List.map_cons, List.sum_cons]; rw [hlen_c]; nlinarith
    · simp only [List.map_cons, List.sum_cons]
      rw [hfree_out, hfree_rec, hfree_assign, hV_card, hlen_c]; omega
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨by rw [hlen_c]; exact hbounds.1, by rw [hlen_c]; exact hbounds.2,
          fun e he => fst_lt_of_mem_blockEncode_code (hs j) D ρ y x he⟩
      · exact hall_rec p hp

/-- Cardinality of valid multi-block code lists of total letter length `Q` across `M` blocks. -/
private theorem card_multiCodes_le {n s D M Q : ℕ}
    [DecidableEq (List (Fin n × List (ℕ × Bool × Bool × Bool)))] :
    let Alpha : Finset (ℕ × Bool × Bool × Bool) :=
      Finset.range s ×ˢ (Finset.univ : Finset (Bool × Bool × Bool))
    let CodeSet (L : ℕ) : Finset (List (ℕ × Bool × Bool × Bool)) :=
      (Fintype.piFinset fun _ : Fin L => Alpha).image List.ofFn
    let IdxSet : Finset (Fin M → Fin n × ℕ) :=
      (Fintype.piFinset fun _ : Fin M =>
        (Finset.univ : Finset (Fin n)) ×ˢ Finset.Icc D (D + s)).filter
          fun idxLen => (∑ b : Fin M, (idxLen b).2) = Q
    let BigSet : Finset (List (Fin n × List (ℕ × Bool × Bool × Bool))) :=
      IdxSet.biUnion fun idxLen =>
        (Fintype.piFinset fun b : Fin M => CodeSet (idxLen b).2).image fun cs =>
          List.ofFn fun b : Fin M => ((idxLen b).1, cs b)
    #BigSet ≤ n ^ M * (s + 1) ^ M * (8 * s) ^ Q := by
  classical
  intro Alpha CodeSet IdxSet BigSet
  have hAlpha : #Alpha = 8 * s := by
    simp only [Alpha, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_prod,
      Fintype.card_bool]
    ring
  have hCodeSet (L : ℕ) : #(CodeSet L) ≤ (8 * s) ^ L := by
    refine Finset.card_image_le.trans ?_
    simp [Fintype.card_piFinset, hAlpha]
  have hpi (idxLen : Fin M → Fin n × ℕ) (hsum : ∑ b : Fin M, (idxLen b).2 = Q) :
      #((Fintype.piFinset fun b : Fin M => CodeSet (idxLen b).2).image fun cs =>
          List.ofFn fun b : Fin M => ((idxLen b).1, cs b)) ≤ (8 * s) ^ Q := by
    refine Finset.card_image_le.trans ?_
    rw [Fintype.card_piFinset]
    calc ∏ b : Fin M, #(CodeSet (idxLen b).2)
        ≤ ∏ b : Fin M, (8 * s) ^ (idxLen b).2 :=
          Finset.prod_le_prod fun b _ => hCodeSet _
      _ = (8 * s) ^ (∑ b : Fin M, (idxLen b).2) := Finset.prod_pow_eq_pow_sum _ _ _
      _ = (8 * s) ^ Q := by rw [hsum]
  have hIdx : #IdxSet ≤ n ^ M * (s + 1) ^ M := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Fintype.card_piFinset]
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.card_Icc,
      Finset.prod_const]
    have hsub : D + s + 1 - D = s + 1 := by omega
    rw [hsub, mul_pow]
  calc #BigSet
      ≤ ∑ idxLen ∈ IdxSet,
          #((Fintype.piFinset fun b : Fin M => CodeSet (idxLen b).2).image fun cs =>
              List.ofFn fun b : Fin M => ((idxLen b).1, cs b)) := Finset.card_biUnion_le
    _ ≤ ∑ _idxLen ∈ IdxSet, (8 * s) ^ Q :=
          Finset.sum_le_sum fun idxLen h => hpi idxLen (Finset.mem_filter.1 h).2
    _ = #IdxSet * (8 * s) ^ Q := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ n ^ M * (s + 1) ^ M * (8 * s) ^ Q := Nat.mul_le_mul_right _ hIdx

/-- **Multi-Switching Lemma (counting version)**: for `n` narrow DNFs `F : Fin n → DNF ι` whose
terms each have length `≤ s` and distinct variables, the number of extensions `ρ ∈ ρ₀.extensions ℓ`
that fail `MultiSwitchGood F D M ρ` is at most the multi-block Razborov encoding sum. -/
theorem card_filter_multiSwitch_bad_le {n s : ℕ} {F : Fin n → DNF ι}
    (hs : ∀ j, ∀ t ∈ F j, t.length ≤ s) (hnd : ∀ j, ∀ t ∈ F j, (t.map Prod.fst).Nodup)
    (ρ₀ : PartialAssignment ι) (ℓ D M : ℕ) :
    #((ρ₀.extensions ℓ).filter fun ρ => ¬ MultiSwitchGood F D M ρ) ≤
      ∑ Q ∈ Finset.Icc (M * D) (M * (D + s)),
        #(ρ₀.extensions (ℓ - Q)) * (n ^ M * (s + 1) ^ M * (8 * s) ^ Q) := by
  classical
  let Alpha : Finset (ℕ × Bool × Bool × Bool) :=
    Finset.range s ×ˢ (Finset.univ : Finset (Bool × Bool × Bool))
  let CodeSet (L : ℕ) : Finset (List (ℕ × Bool × Bool × Bool)) :=
    (Fintype.piFinset fun _ : Fin L => Alpha).image List.ofFn
  let IdxSet (Q : ℕ) : Finset (Fin M → Fin n × ℕ) :=
    (Fintype.piFinset fun _ : Fin M =>
      (Finset.univ : Finset (Fin n)) ×ˢ Finset.Icc D (D + s)).filter
        fun idxLen => (∑ b : Fin M, (idxLen b).2) = Q
  let BigSet (Q : ℕ) : Finset (List (Fin n × List (ℕ × Bool × Bool × Bool))) :=
    (IdxSet Q).biUnion fun idxLen =>
      (Fintype.piFinset fun b : Fin M => CodeSet (idxLen b).2).image fun cs =>
        List.ofFn fun b : Fin M => ((idxLen b).1, cs b)
  have hsub : (ρ₀.extensions ℓ).filter (fun ρ => ¬ MultiSwitchGood F D M ρ) ⊆
      (Finset.Icc (M * D) (M * (D + s))).biUnion fun Q =>
        (ρ₀.extensions (ℓ - Q) ×ˢ BigSet Q).image fun p => multiDecode F p.1 p.2 := by
    intro ρ hρ
    obtain ⟨hρext, hbad⟩ := Finset.mem_filter.1 hρ
    obtain ⟨hext0, hfree0⟩ := PartialAssignment.mem_extensions.1 hρext
    obtain ⟨x, hrun⟩ := exists_runsFullBlocks_of_not_multiSwitchGood hbad
    have hprops := multiEncode_props hs hnd hrun
    dsimp only at hprops
    rcases hprops with ⟨hMlen, hQlo, hQhi, hfree_out, hall⟩
    set out := multiEncode F D M ρ x
    set Q := (out.2.map fun p => p.2.length).sum
    refine Finset.mem_biUnion.2 ⟨Q, Finset.mem_Icc.2 ⟨hQlo, hQhi⟩, Finset.mem_image.2
      ⟨out, Finset.mem_product.2 ⟨?_, ?_⟩, multiDecode_multiEncode hnd hrun⟩⟩
    · refine PartialAssignment.mem_extensions.2 ⟨(multiEncode_extends F D M ρ x).trans hext0, ?_⟩
      rw [hfree_out, hfree0]
    · let idxLen : Fin M → Fin n × ℕ := fun b =>
        let p := out.2[b.1]'(by omega)
        (p.1, p.2.length)
      refine Finset.mem_biUnion.2 ⟨idxLen, Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun b => ?_,
        ?_⟩, Finset.mem_image.2 ⟨fun (b : Fin M) => (out.2[b.1]'(by omega)).2,
          Fintype.mem_piFinset.2 fun b => ?_, ?_⟩⟩
      · have hp := hall (out.2[b.1]'(by omega)) (List.getElem_mem _)
        exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_Icc.2 ⟨hp.1, hp.2.1⟩⟩
      · change (∑ b : Fin M, (out.2[b.1]'(by omega)).2.length) = Q
        dsimp only [Q]
        have hlist : out.2.map (fun p => p.2.length) =
            List.ofFn (fun b : Fin M => (out.2[b.1]'(by omega)).2.length) := by
          apply List.ext_getElem (by simp [hMlen])
          intro i h1 h2; simp
        rw [hlist, List.sum_ofFn]
      · have hp := hall (out.2[b.1]'(by omega)) (List.getElem_mem _)
        set L := (out.2[b.1]'(by omega)).2
        refine Finset.mem_image.2 ⟨fun i => L[i], Fintype.mem_piFinset.2 fun i => ?_,
          List.ofFn_getElem⟩
        exact Finset.mem_product.2 ⟨Finset.mem_range.2 (hp.2.2 _ (List.getElem_mem _)),
          Finset.mem_univ _⟩
      · apply List.ext_getElem (by simp [hMlen])
        intro i h1 h2
        simp [idxLen]
  calc #((ρ₀.extensions ℓ).filter fun ρ => ¬ MultiSwitchGood F D M ρ)
      ≤ #((Finset.Icc (M * D) (M * (D + s))).biUnion fun Q =>
          (ρ₀.extensions (ℓ - Q) ×ˢ BigSet Q).image fun p => multiDecode F p.1 p.2) :=
        Finset.card_le_card hsub
    _ ≤ ∑ Q ∈ Finset.Icc (M * D) (M * (D + s)),
          #((ρ₀.extensions (ℓ - Q) ×ˢ BigSet Q).image fun p => multiDecode F p.1 p.2) :=
        Finset.card_biUnion_le
    _ ≤ ∑ Q ∈ Finset.Icc (M * D) (M * (D + s)),
          #(ρ₀.extensions (ℓ - Q)) * (n ^ M * (s + 1) ^ M * (8 * s) ^ Q) := by
        refine Finset.sum_le_sum fun Q _ => ?_
        exact Finset.card_image_le.trans (by
          rw [Finset.card_product]
          exact Nat.mul_le_mul_left _
            (card_multiCodes_le (n := n) (s := s) (D := D) (M := M) (Q := Q)))

private theorem sum_half_pow_le_two (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ k ≤ 2 := by
  have h (m : ℕ) : ∑ k ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ k = 2 - (1 / 2 : ℝ) ^ m := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [h K]
  have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
  linarith

/-- **Multi-Switching fractional bound**: if `M * (D + s) ≤ ℓ` and
`(16 * s * B + 1) * ℓ ≤ #ρ₀.free` with `B ≥ 2`, then
`B ^ (M * D) * #{bad ρ ∈ ρ₀.extensions ℓ} ≤ 2 * (n ^ M * (s + 1) ^ M) * #(ρ₀.extensions ℓ)`. -/
theorem multiSwitch_card_mul_le {n s B : ℕ} {F : Fin n → DNF ι}
    (hs : ∀ j, ∀ t ∈ F j, t.length ≤ s) (hnd : ∀ j, ∀ t ∈ F j, (t.map Prod.fst).Nodup)
    (hB : 2 ≤ B) (ρ₀ : PartialAssignment ι) {ℓ D M : ℕ}
    (hQℓ : M * (D + s) ≤ ℓ) (hℓ : (16 * s * B + 1) * ℓ ≤ #ρ₀.free) :
    B ^ (M * D) * #((ρ₀.extensions ℓ).filter fun ρ => ¬ MultiSwitchGood F D M ρ) ≤
      2 * (n ^ M * (s + 1) ^ M) * #(ρ₀.extensions ℓ) := by
  have hstep (Q : ℕ) (hQ : Q ≤ ℓ) :
      B ^ Q * (#(ρ₀.extensions (ℓ - Q)) * (8 * s) ^ Q) ≤ #(ρ₀.extensions ℓ) := by
    rw [PartialAssignment.card_extensions, PartialAssignment.card_extensions]
    set m := #ρ₀.free
    have hℓm : ℓ ≤ m := le_trans (Nat.le_mul_of_pos_left ℓ (by omega)) hℓ
    have h2 : 2 ^ (m - (ℓ - Q)) = 2 ^ (m - ℓ) * 2 ^ Q :=
      (congrArg (2 ^ ·) (by omega)).trans (pow_add 2 (m - ℓ) Q)
    have h16 : (16 * s * B) ^ Q = B ^ Q * 2 ^ Q * (8 * s) ^ Q := by
      rw [← mul_pow, ← mul_pow]; ring_nf
    calc B ^ Q * (m.choose (ℓ - Q) * 2 ^ (m - (ℓ - Q)) * (8 * s) ^ Q)
        = (16 * s * B) ^ Q * m.choose (ℓ - Q) * 2 ^ (m - ℓ) := by rw [h2, h16]; ring
      _ ≤ m.choose ℓ * 2 ^ (m - ℓ) :=
          Nat.mul_le_mul_right _ (Nat.pow_mul_choose_sub_le_choose_of_mul_le hQ hℓ)
  have hcnt := card_filter_multiSwitch_bad_le hs hnd ρ₀ ℓ D M
  have hreal :
      ((B ^ (M * D) * #((ρ₀.extensions ℓ).filter fun ρ => ¬ MultiSwitchGood F D M ρ) : ℕ) : ℝ) ≤
        ((2 * (n ^ M * (s + 1) ^ M) * #(ρ₀.extensions ℓ) : ℕ) : ℝ) := by
    have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    have hgeom (K : ℕ) : ∑ k ∈ Finset.range (K + 1), ((B : ℝ)⁻¹) ^ k ≤ 2 := by
      have hhalf : (B : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hB)
      exact (Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (by positivity) hhalf k).trans
        (sum_half_pow_le_two K)
    calc ((B ^ (M * D) * #((ρ₀.extensions ℓ).filter fun ρ => ¬ MultiSwitchGood F D M ρ) : ℕ) : ℝ)
        ≤ (B : ℝ) ^ (M * D) *
            ∑ Q ∈ Finset.Icc (M * D) (M * (D + s)),
              (#(ρ₀.extensions (ℓ - Q)) : ℝ) *
                ((n : ℝ) ^ M * ((s + 1 : ℕ) : ℝ) ^ M * ((8 * s : ℕ) : ℝ) ^ Q) := by
          push_cast
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcnt) (by positivity)
      _ = ((n : ℝ) ^ M * ((s + 1 : ℕ) : ℝ) ^ M) *
            ∑ Q ∈ Finset.Icc (M * D) (M * (D + s)),
              (B : ℝ) ^ (M * D) * ((#(ρ₀.extensions (ℓ - Q)) : ℝ) * ((8 * s : ℕ) : ℝ) ^ Q) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun Q _ => by ring
      _ ≤ ((n : ℝ) ^ M * ((s + 1 : ℕ) : ℝ) ^ M) *
            ∑ Q ∈ Finset.Icc (M * D) (M * (D + s)),
              ((B : ℝ)⁻¹) ^ (Q - M * D) * (#(ρ₀.extensions ℓ) : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun Q hQ => ?_) (by positivity)
          obtain ⟨hQlo, hQhi⟩ := Finset.mem_Icc.1 hQ
          have hst : (B : ℝ) ^ Q * ((#(ρ₀.extensions (ℓ - Q)) : ℝ) * ((8 * s : ℕ) : ℝ) ^ Q) ≤
              (#(ρ₀.extensions ℓ) : ℝ) := by
            exact_mod_cast hstep Q (hQhi.trans hQℓ)
          have hpow : (B : ℝ) ^ Q = (B : ℝ) ^ (M * D) * (B : ℝ) ^ (Q - M * D) := by
            rw [← pow_add, Nat.add_sub_of_le hQlo]
          rw [hpow, mul_assoc] at hst
          have hinv := mul_le_mul_of_nonneg_left hst
            (show (0 : ℝ) ≤ ((B : ℝ)⁻¹) ^ (Q - M * D) by positivity)
          have hcancel : ((B : ℝ)⁻¹) ^ (Q - M * D) *
              ((B : ℝ) ^ (M * D) * ((B : ℝ) ^ (Q - M * D) *
                ((#(ρ₀.extensions (ℓ - Q)) : ℝ) * ((8 * s : ℕ) : ℝ) ^ Q))) =
              (B : ℝ) ^ (M * D) * ((#(ρ₀.extensions (ℓ - Q)) : ℝ) * ((8 * s : ℕ) : ℝ) ^ Q) := by
            have h1 : ((B : ℝ)⁻¹) ^ (Q - M * D) * (B : ℝ) ^ (Q - M * D) = 1 := by
              rw [← mul_pow, inv_mul_cancel₀ hBpos.ne', one_pow]
            calc ((B : ℝ)⁻¹) ^ (Q - M * D) *
                    ((B : ℝ) ^ (M * D) * ((B : ℝ) ^ (Q - M * D) *
                      ((#(ρ₀.extensions (ℓ - Q)) : ℝ) * ((8 * s : ℕ) : ℝ) ^ Q)))
                = (B : ℝ) ^ (M * D) * (((B : ℝ)⁻¹) ^ (Q - M * D) * (B : ℝ) ^ (Q - M * D)) *
                    ((#(ρ₀.extensions (ℓ - Q)) : ℝ) * ((8 * s : ℕ) : ℝ) ^ Q) := by ring
              _ = _ := by rw [h1, mul_one]
          rwa [hcancel] at hinv
      _ = ((n : ℝ) ^ M * ((s + 1 : ℕ) : ℝ) ^ M) *
            ((∑ k ∈ Finset.range (M * s + 1), ((B : ℝ)⁻¹) ^ k) * (#(ρ₀.extensions ℓ) : ℝ)) := by
          rw [← Finset.sum_mul]
          congr 2
          refine Finset.sum_bij (fun Q _ => Q - M * D) ?_ ?_ ?_ ?_
          · intro Q hQ; obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.1 hQ
            rw [Finset.mem_range]; have : M * (D + s) = M * D + M * s := by ring
            omega
          · intro Q₁ h₁ Q₂ h₂ heq
            have := (Finset.mem_Icc.1 h₁).1; have := (Finset.mem_Icc.1 h₂).1; omega
          · intro k hk; rw [Finset.mem_range] at hk
            refine ⟨M * D + k, Finset.mem_Icc.2 ⟨by omega, ?_⟩, by omega⟩
            have : M * (D + s) = M * D + M * s := by ring
            omega
          · intro Q _; rfl
      _ ≤ ((n : ℝ) ^ M * ((s + 1 : ℕ) : ℝ) ^ M) * (2 * (#(ρ₀.extensions ℓ) : ℝ)) := by
          gcongr; exact hgeom (M * s)
      _ = ((2 * (n ^ M * (s + 1) ^ M) * #(ρ₀.extensions ℓ) : ℕ) : ℝ) := by
          push_cast; ring
  exact_mod_cast hreal

end MultiBlock

end CslibFrontier.Computability.DecisionTree
