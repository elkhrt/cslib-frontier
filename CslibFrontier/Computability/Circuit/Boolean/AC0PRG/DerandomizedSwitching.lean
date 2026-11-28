module

public import CslibFrontier.Computability.DecisionTree.NormalForm
public import CslibFrontier.Computability.DecisionTree.Restrict
public import CslibFrontier.Logics.Propositional.DNF
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import CslibFrontier.Computability.Circuit.Boolean.AC0PRG.LiftedRestriction
import CslibFrontier.Computability.DecisionTree.CanonicalTree
import CslibFrontier.Probability.PMF
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Trevisan–Xue Derandomized Switching Lemma

This module proves the Trevisan–Xue derandomized switching lemma for bounded-width DNFs and CNFs
under block-decoded pseudorandom restrictions (`liftRestriction q`).

## Main results

* `CslibFrontier.Circuit.derandomized_switching_lemma_dnf_sharp`: sharp transcript-counting bound
for
  `t`-DNFs of at most `M` terms under any distribution `E` fooling `(M * 2 ^ (t * (q + 1)))`-clause
  CNFs within error `ε`.
* `CslibFrontier.Circuit.derandomized_switching_lemma_sharp`: sharp derandomized switching lemma for
  `t`-CNFs of at most `M` clauses.
* `CslibFrontier.Circuit.derandomized_switching_lemma`: standard Trevisan–Xue form
  `2 ^ (s + t + 1) * (5 * t / 2 ^ q) ^ s + ε * 2 ^ ((s + 1) * (2 * t + log₂ M))`.

-/

public section

namespace CslibFrontier.Circuit

open Cslib Cslib.BitString Cslib.Logic.PL Finset
open scoped BigOperators

/-! ### Clean DNFs and canonical transcript shapes -/

private noncomputable def finFind {n : ℕ} (P : Fin n → Prop) (h : ∃ i : Fin n, P i) : Fin n :=
  let hex : ∃ k : ℕ, ∃ hk : k < n, P ⟨k, hk⟩ :=
    let ⟨i, hi⟩ := h
    ⟨i.val, i.isLt, hi⟩
  let _ : DecidablePred (fun k : ℕ => ∃ hk : k < n, P ⟨k, hk⟩) := Classical.decPred _
  ⟨Nat.find hex, (Nat.find_spec hex).1⟩

private theorem finFind_spec {n : ℕ} (P : Fin n → Prop) (h : ∃ i : Fin n, P i) :
    P (finFind P h) := by
  let hex : ∃ k : ℕ, ∃ hk : k < n, P ⟨k, hk⟩ :=
    let ⟨i, hi⟩ := h
    ⟨i.val, i.isLt, hi⟩
  let _ : DecidablePred (fun k : ℕ => ∃ hk : k < n, P ⟨k, hk⟩) := Classical.decPred _
  exact (Nat.find_spec hex).2

private theorem finFind_min' {n : ℕ} {P : Fin n → Prop} (h : ∃ i : Fin n, P i)
    {j : Fin n} (hj : P j) : finFind P h ≤ j := by
  let hex : ∃ k : ℕ, ∃ hk : k < n, P ⟨k, hk⟩ :=
    let ⟨i, hi⟩ := h
    ⟨i.val, i.isLt, hi⟩
  let _ : DecidablePred (fun k : ℕ => ∃ hk : k < n, P ⟨k, hk⟩) := Classical.decPred _
  exact Nat.find_min' hex ⟨j.isLt, hj⟩

private abbrev Stage (t : ℕ) := List (Fin t × Bool)

private abbrev RawShape (t s : ℕ) :=
  (Fin (s + 1) → Fin t) × (Fin s → Bool) × (Fin s → Bool)

private def toStages {t : ℕ} : {s : ℕ} → RawShape t s → List (Stage t)
  | 0, (pos, _, _) => [[(pos 0, false)]]
  | _ + 1, (pos, isEnd, β) =>
    let rest := toStages (fun i => pos i.succ, fun i => isEnd i.succ, fun i => β i.succ)
    if isEnd 0 then
      [(pos 0, β 0)] :: rest
    else
      match rest with
      | [] => [[(pos 0, β 0)]]
      | hd :: tl => ((pos 0, β 0) :: hd) :: tl

private theorem toStages_nonempty {t : ℕ} : ∀ {s : ℕ} (sh : RawShape t s), toStages sh ≠ []
  | 0, _ => by simp [toStages]
  | _ + 1, (pos, isEnd, β) => by
    simp only [toStages]
    split_ifs
    · simp
    · cases toStages (fun i => pos i.succ, fun i => isEnd i.succ, fun i => β i.succ) <;> simp

private theorem length_flatten_toStages {t : ℕ} :
    ∀ {s : ℕ} (sh : RawShape t s), (toStages sh).flatten.length = s + 1
  | 0, _ => by simp [toStages]
  | s + 1, (pos, isEnd, β) => by
    let sh' : RawShape t s := (fun i => pos i.succ, fun i => isEnd i.succ, fun i => β i.succ)
    have ih := length_flatten_toStages sh'
    simp only [toStages]
    split_ifs
    · simp [sh', ih, Nat.add_comm]
    · cases hrest_eq : toStages sh' with
      | nil => exact absurd hrest_eq (toStages_nonempty sh')
      | cons hd tl =>
        rw [hrest_eq] at ih
        simp only [List.flatten_cons, List.cons_append, List.length_cons,
          List.length_append] at ih ⊢
        omega

private theorem length_toStages_le {t : ℕ} :
    ∀ {s : ℕ} (sh : RawShape t s), (toStages sh).length ≤ s + 1
  | 0, _ => by simp [toStages]
  | s + 1, (pos, isEnd, β) => by
    let sh' : RawShape t s := (fun i => pos i.succ, fun i => isEnd i.succ, fun i => β i.succ)
    have ih : (toStages (fun i => pos i.succ, fun i => isEnd i.succ, fun i => β i.succ)).length ≤
        s + 1 := length_toStages_le sh'
    simp only [toStages]
    split_ifs
    · simp only [List.length_cons]
      omega
    · cases hrest_eq : toStages (fun i => pos i.succ, fun i => isEnd i.succ, fun i => β i.succ) with
      | nil => exact absurd hrest_eq (toStages_nonempty sh')
      | cons hd tl =>
        rw [hrest_eq] at ih
        simp only [List.length_cons] at ih ⊢
        omega

private def zeroLastStage {t : ℕ} : List (Stage t) → List (Stage t)
  | [] => []
  | [stg] => [stg.map fun p => (p.1, false)]
  | stg :: rest => stg :: zeroLastStage rest

private theorem zeroLastStage_eq_nil_iff {t : ℕ} :
    ∀ (stages : List (Stage t)), zeroLastStage stages = [] ↔ stages = []
  | [] => by simp [zeroLastStage]
  | [_] => by simp [zeroLastStage]
  | _ :: _ :: _ => by simp [zeroLastStage]

private theorem exists_rawShape_of_stages {t : ℕ} :
    ∀ (stages : List (Stage t)) {s : ℕ},
      stages ≠ [] → (∀ stg ∈ stages, stg ≠ []) → stages.flatten.length = s + 1 →
        ∃ sh : RawShape t s, toStages sh = zeroLastStage stages
  | [], _, hne, _, _ => absurd rfl hne
  | [stg], s, _, hmem, hlen => by
    cases stg with
    | nil => exact absurd rfl (hmem [] (List.mem_singleton.2 rfl))
    | cons p tl =>
      cases tl with
      | nil =>
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
          List.length_singleton] at hlen
        have hs0 : s = 0 := by omega
        subst hs0
        exact ⟨(fun _ => p.1, Fin.elim0, Fin.elim0), rfl⟩
      | cons p₂ tl₂ =>
        cases s with
        | zero =>
          simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_cons] at hlen
          omega
        | succ s' =>
          simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_cons,
            Nat.add_right_cancel_iff] at hlen
          obtain ⟨⟨pos', isEnd', β'⟩, hsh'⟩ := exists_rawShape_of_stages [p₂ :: tl₂]
            (by simp) (by simp) (by simpa using hlen)
          refine ⟨(Fin.cons p.1 pos', Fin.cons false isEnd', Fin.cons false β'), ?_⟩
          simp only [toStages, Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, ↓reduceIte]
          rw [hsh']
          rfl
  | stg :: stg₂ :: stgs, s, _, hmem, hlen => by
    cases stg with
    | nil => exact absurd rfl (hmem [] List.mem_cons_self)
    | cons p tl =>
      have hrest_len : 1 ≤ ((stg₂ :: stgs).flatten).length := by
        have h2 : stg₂ ≠ [] := hmem stg₂ (List.mem_cons_of_mem _ List.mem_cons_self)
        cases stg₂ with
        | nil => exact absurd rfl h2
        | cons _ _ => simp
      cases s with
      | zero =>
        simp only [List.flatten_cons, List.length_cons, List.length_append] at hrest_len hlen
        omega
      | succ s' =>
        cases tl with
        | nil =>
          simp only [List.flatten_cons, List.singleton_append, List.length_cons,
            Nat.add_right_cancel_iff] at hlen
          obtain ⟨⟨pos', isEnd', β'⟩, hsh'⟩ := exists_rawShape_of_stages (stg₂ :: stgs)
            (by simp) (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
            (by rw [List.flatten_cons]; exact hlen)
          refine ⟨(Fin.cons p.1 pos', Fin.cons true isEnd', Fin.cons p.2 β'), ?_⟩
          simp only [toStages, Fin.cons_zero, Fin.cons_succ, ↓reduceIte]
          rw [hsh']
          rfl
        | cons p₂ tl₂ =>
          simp only [List.flatten_cons, List.cons_append, List.length_cons,
            Nat.add_right_cancel_iff] at hlen
          obtain ⟨⟨pos', isEnd', β'⟩, hsh'⟩ := exists_rawShape_of_stages (s := s')
            ((p₂ :: tl₂) :: stg₂ :: stgs) (by simp)
            (fun x hx => by
              rcases List.mem_cons.1 hx with rfl | hx'
              · simp
              · exact hmem x (List.mem_cons_of_mem _ hx'))
            (by simp only [List.flatten_cons, List.cons_append, List.length_cons,
              List.length_append] at hlen ⊢; omega)
          refine ⟨(Fin.cons p.1 pos', Fin.cons false isEnd', Fin.cons p.2 β'), ?_⟩
          simp only [toStages, Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, ↓reduceIte]
          rw [hsh']
          rfl

private def stageCoords {ι : Type*} {t : ℕ} (T : Term ι) (stg : Stage t) : List ι :=
  stg.filterMap fun p => if h : p.1.val < T.length then some (T[p.1.val]'h).1 else none

private def assignStage {ι : Type*} [DecidableEq ι] {t : ℕ} (T : Term ι) :
    Stage t → PartialAssignment ι → PartialAssignment ι
  | [], ρ => ρ
  | (pos, b) :: rest, ρ =>
    if h : pos.val < T.length then
      Function.update (assignStage T rest ρ) (T[pos.val]'h).1 (some b)
    else
      assignStage T rest ρ

private theorem assignStage_of_notMem_stageCoords {ι : Type*} [DecidableEq ι] {t : ℕ}
    (T : Term ι) (stg : Stage t) (ρ : PartialAssignment ι) {u : ι}
    (hu : u ∉ stageCoords T stg) :
    assignStage T stg ρ u = ρ u := by
  induction stg with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨pos, b⟩
    have hu' : u ∉ stageCoords T rest := by
      intro hm
      apply hu
      simp only [stageCoords, List.mem_filterMap] at hm ⊢
      obtain ⟨q, hq, hget⟩ := hm
      exact ⟨q, List.mem_cons_of_mem _ hq, hget⟩
    simp only [assignStage]
    split_ifs with hlt
    · have hne : u ≠ (T[pos.val]'hlt).1 := fun heq => hu (by simp [stageCoords, hlt, heq])
      rw [Function.update_of_ne hne, ih hu']
    · exact ih hu'

private theorem assignStage_mem_of_nodup {ι : Type*} [DecidableEq ι] {t : ℕ}
    {T : Term ι} (hT : (T.map Prod.fst).Nodup) {stg : Stage t}
    (hnd : (stg.map Prod.fst).Nodup) (hbnd : ∀ p ∈ stg, p.1.val < T.length)
    (ρ : PartialAssignment ι) {pos : Fin t} {b : Bool} (hp : (pos, b) ∈ stg) :
    assignStage T stg ρ (T[pos.val]'(hbnd (pos, b) hp)).1 = some b := by
  induction stg with
  | nil => cases hp
  | cons p₀ rest ih =>
    rcases p₀ with ⟨pos₀, b₀⟩
    have hlt₀ : pos₀.val < T.length := hbnd (pos₀, b₀) List.mem_cons_self
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.1 hp with heq | hmem
    · cases heq
      simp [assignStage, hlt₀]
    · have hne_pos : pos ≠ pos₀ := fun h => hnd.1 ⟨(pos, b), hmem, h⟩
      have hlt : pos.val < T.length := hbnd (pos, b) hp
      have hne_coord : (T[pos.val]'hlt).1 ≠ (T[pos₀.val]'hlt₀).1 := by
        intro hc
        have hinj := List.nodup_iff_injective_get.1 hT
        have hget : (T.map Prod.fst).get ⟨pos.val, by simp [hlt]⟩ =
            (T.map Prod.fst).get ⟨pos₀.val, by simp [hlt₀]⟩ := by simpa using hc
        exact hne_pos (Fin.ext (Fin.mk.inj (hinj hget)))
      simp only [assignStage, hlt₀, ↓reduceDIte]
      rw [Function.update_of_ne hne_coord]
      exact ih hnd.2 (fun q hq => hbnd q (List.mem_cons_of_mem _ hq)) hmem

private theorem assignStage_compRestriction {ι : Type*} [DecidableEq ι] {t : ℕ}
    (T : Term ι) (stg : Stage t) (θ ρ : PartialAssignment ι) :
    assignStage T stg (compRestriction θ ρ) = compRestriction (assignStage T stg θ) ρ := by
  funext u
  induction stg with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨pos, b⟩
    simp only [assignStage]
    split_ifs with hlt
    · by_cases hu : u = (T[pos.val]'hlt).1
      · subst hu
        simp [compRestriction_apply]
      · rw [Function.update_of_ne hu, ih]
        simp [compRestriction_apply, Function.update_of_ne hu]
    · exact ih

/-- Stage-by-stage canonical transcript validity of `(stages, idx)` on `(F, ρ)`. -/
private def ValidPath {ι : Type*} [DecidableEq ι] {t : ℕ} (F : DNF ι) :
    PartialAssignment ι → List (Stage t) → List (Fin F.length) → Prop
  | _, [], [] => True
  | ρ, stg :: stgs, j :: js =>
    (∀ j' : Fin F.length, j' < j → (F[j'.val]).FalsifiedBy ρ) ∧
    ¬ (F[j.val]).FalsifiedBy ρ ∧
    stg ≠ [] ∧
    (stg.map Prod.fst).Nodup ∧
    (∀ p ∈ stg, p.1.val < (F[j.val]).length) ∧
    (∀ u ∈ stageCoords (F[j.val]) stg, ρ u = none) ∧
    (stgs ≠ [] → ∀ pos : Fin (F[j.val]).length, ρ ((F[j.val])[pos.val]).1 = none →
      ∃ p ∈ stg, p.1.val = pos.val) ∧
    ValidPath F (assignStage (F[j.val]) stg ρ) stgs js
  | _, _, _ => False

private theorem validPath_length_eq {ι : Type*} [DecidableEq ι] {t : ℕ} (F : DNF ι) :
    ∀ {ρ : PartialAssignment ι} {stgs : List (Stage t)} {idxL : List (Fin F.length)},
      ValidPath F ρ stgs idxL → idxL.length = stgs.length
  | _, [], [], _ => rfl
  | _, [], _ :: _, h => False.elim h
  | _, _ :: _, [], h => False.elim h
  | _, _ :: _, _ :: _, ⟨_, _, _, _, _, _, _, hvp'⟩ =>
    congrArg (· + 1) (validPath_length_eq F hvp')

private theorem length_zeroLastStage {t : ℕ} :
    ∀ (stages : List (Stage t)), (zeroLastStage stages).length = stages.length
  | [] => rfl
  | [_] => rfl
  | _ :: stg₂ :: tl => congrArg (· + 1) (length_zeroLastStage (stg₂ :: tl))

private theorem validPath_zeroLastStage {ι : Type*} [DecidableEq ι] {t : ℕ} (F : DNF ι) :
    ∀ {ρ : PartialAssignment ι} {stgs : List (Stage t)} {idxL : List (Fin F.length)},
      ValidPath F ρ (zeroLastStage stgs) idxL ↔ ValidPath F ρ stgs idxL
  | _, [], [] => Iff.rfl
  | _, [], _ :: _ => Iff.rfl
  | _, _ :: _, [] =>
    iff_of_false (fun h => by
      have := validPath_length_eq F h
      rw [length_zeroLastStage] at this
      simp at this) (fun h => False.elim h)
  | ρ, [stg], [j] => by
    have hmap_fst : (stg.map fun p => (p.1, false)).map Prod.fst = stg.map Prod.fst := by
      simp [Function.comp_def]
    have hsc : stageCoords (F[j.val]) (stg.map fun p => (p.1, false)) =
      stageCoords (F[j.val]) stg := by
      simp [stageCoords, List.filterMap_map]
    have hbnd_eq : (∀ p ∈ stg.map (fun q => (q.1, false)), p.1.val < (F[j.val]).length) ↔
        (∀ p ∈ stg, p.1.val < (F[j.val]).length) :=
          ⟨fun h p hp => h (p.1, false) (List.mem_map_of_mem hp),
      fun h _ hp => by obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; exact h q hq⟩
    have hne_eq : stg.map (fun q => (q.1, false)) ≠ [] ↔ stg ≠ [] := by simp
    simp only [zeroLastStage, ValidPath, hmap_fst, hsc, hbnd_eq, hne_eq, ne_eq, not_true_eq_false,
      false_implies]
  | _, [_], _ :: _ :: _ => by simp [zeroLastStage, ValidPath]
  | _, _ :: stg₂ :: tl, [_] =>
    iff_of_false
      (fun h => by have := validPath_length_eq F h; rw [length_zeroLastStage] at this; simp at this)
      (fun h => by have := validPath_length_eq F h; simp at this)
  | ρ, stg :: stg₂ :: tl, j :: j₂ :: js => by
    have hne : zeroLastStage (stg₂ :: tl) ≠ [] := by rw [ne_eq, zeroLastStage_eq_nil_iff]; simp
    have ih := validPath_zeroLastStage F (ρ := assignStage (F[j.val]) stg ρ)
      (stgs := stg₂ :: tl) (idxL := j₂ :: js)
    simp only [zeroLastStage, ValidPath, hne, ne_eq, reduceCtorEq, not_false_eq_true,
      forall_true_left]
    exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        and_congr_right fun _ => ih

private theorem complexity_le_of_forall_not_validPath {ι : Type*} [Finite ι] [DecidableEq ι]
    {t : ℕ} (F : DNF ι) (ht : ∀ T ∈ F, T.length ≤ t ∧ (T.map Prod.fst).Nodup) :
    ∀ (s : ℕ) (ρ : PartialAssignment ι),
      (∀ (stages : List (Stage t)) (idx : List (Fin F.length)),
        stages ≠ [] → (∀ stg ∈ stages, stg ≠ []) → stages.flatten.length = s + 1 →
        ¬ ValidPath F ρ stages idx) →
      DecisionTree.complexity (fun x => DNF.eval (ρ.fill x) F) ≤ s := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro ρ hno
    by_cases hall_false : ∀ j : Fin F.length, (F[j.val]).FalsifiedBy ρ
    · have hconst : (fun x => DNF.eval (ρ.fill x) F) = fun _ => false := by
        funext x
        rw [Bool.eq_false_iff]
        intro hev
        obtain ⟨T, hT, hTev⟩ := (DNF.eval_eq_true_iff _ _).1 hev
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hT
        have hf := Term.eval_fill_of_falsifiedBy (hall_false ⟨j, hj⟩) x
        rw [hf] at hTev
        exact Bool.false_ne_true hTev
      rw [hconst]
      have h0 : DecisionTree.complexity (fun _ : ι → Bool => false) = 0 :=
        DecisionTree.complexity_eq_zero_iff.2 fun _ _ => rfl
      omega
    · push Not at hall_false
      classical
      let j₀ : Fin F.length := finFind (fun j : Fin F.length => ¬ (F[j.val]).FalsifiedBy ρ)
        hall_false
      have hj₀_spec : ¬ (F[j₀.val]).FalsifiedBy ρ := finFind_spec _ hall_false
      have hj₀_min : ∀ j' : Fin F.length, j' < j₀ → (F[j'.val]).FalsifiedBy ρ := by
        intro j' hj'
        by_contra hnf
        exact absurd (finFind_min' hall_false hnf) (not_le_of_gt hj')
      have hFj₀_mem : F[j₀.val] ∈ F := List.getElem_mem _
      have hFj₀_len : (F[j₀.val]).length ≤ t := (ht _ hFj₀_mem).1
      have hFj₀_nd : ((F[j₀.val]).map Prod.fst).Nodup := (ht _ hFj₀_mem).2
      let freePos : List (Fin (F[j₀.val]).length) :=
        (List.finRange (F[j₀.val]).length).filter fun pos =>
          decide (ρ ((F[j₀.val])[pos.val]).1 = none)
      by_cases hfp_nil : freePos = []
      · have hfv_nil : (F[j₀.val]).freeVars ρ = [] := by
          rw [List.eq_nil_iff_forall_not_mem]
          intro v hv
          rw [Term.mem_freeVars] at hv
          obtain ⟨b, hvb, hnone⟩ := hv
          obtain ⟨pos, hpos, heq⟩ := List.getElem_of_mem hvb
          have hmem : (⟨pos, hpos⟩ : Fin (F[j₀.val]).length) ∈ freePos := by
            have h1 : ((F[j₀.val])[pos]).1 = v := congrArg Prod.fst heq
            simp [freePos, List.mem_filter, h1, hnone]
          rw [hfp_nil] at hmem
          exact List.not_mem_nil hmem
        have hconst : (fun x => DNF.eval (ρ.fill x) F) = fun _ => true := by
          funext x
          rw [DNF.eval_eq_true_iff]
          exact ⟨F[j₀.val], hFj₀_mem, Term.eval_fill_of_freeVars_eq_nil hj₀_spec hfv_nil x⟩
        rw [hconst]
        have h0 : DecisionTree.complexity (fun _ : ι → Bool => true) = 0 :=
          DecisionTree.complexity_eq_zero_iff.2 fun _ _ => rfl
        omega
      · have hk_pos : 1 ≤ freePos.length := List.length_pos_iff.2 hfp_nil
        by_cases hbig : s + 1 ≤ freePos.length
        · let pfx := freePos.take (s + 1)
          let stg : Stage t := pfx.map fun pos => (⟨pos.val, pos.isLt.trans_le hFj₀_len⟩, false)
          have hstg_len : stg.length = s + 1 := by
            simp only [stg, pfx, List.length_map, List.length_take]
            omega
          have hstg_ne : stg ≠ [] := by
            intro hnil; rw [hnil] at hstg_len; simp at hstg_len
          have hpfx_nd : pfx.Nodup :=
            (List.take_sublist _ _).nodup (List.Nodup.filter _ (List.nodup_finRange _))
          have hstg_nd : (stg.map Prod.fst).Nodup := by
            have hmap : stg.map Prod.fst =
                pfx.map (fun pos : Fin (F[j₀.val]).length =>
                  (⟨pos.val, pos.isLt.trans_le hFj₀_len⟩ : Fin t)) := by simp [stg]
            rw [hmap, List.nodup_map_iff_inj_on hpfx_nd]
            intro a _ b _ hab
            exact Fin.ext (Fin.mk.inj hab)
          have hvp : ValidPath F ρ [stg] [j₀] := by
            refine ⟨hj₀_min, hj₀_spec, hstg_ne, hstg_nd, ?_, ?_, by simp, trivial⟩
            · intro p hp
              simp only [stg, List.mem_map] at hp
              obtain ⟨pos, _, rfl⟩ := hp
              exact pos.isLt
            · intro u hu
              simp only [stageCoords, stg, List.mem_filterMap, List.mem_map] at hu
              obtain ⟨_, ⟨pos, hpos_pfx, rfl⟩, hget⟩ := hu
              simp only [pos.isLt, ↓reduceDIte, Option.some.injEq] at hget
              subst hget
              have hpos_fp : pos ∈ freePos := List.mem_of_mem_take hpos_pfx
              simp only [freePos, List.mem_filter, decide_eq_true_iff] at hpos_fp
              exact hpos_fp.2
          exact absurd hvp (hno [stg] [j₀] (by simp) (by simp [hstg_ne]) (by simp [hstg_len]))
        · push Not at hbig
          let k := freePos.length
          have hks : k ≤ s := by omega
          let s' := s - k
          have hs'_lt : s' < s := by omega
          let V : List ι := freePos.map fun pos => ((F[j₀.val])[pos.val]).1
          have hsub : ∀ a : ι → Bool,
              ∃ tree_a : DecisionTree ι Bool,
                tree_a.Computes (fun x => DNF.eval ((ρ.assign V.toFinset a).fill x) F) ∧
                tree_a.depth ≤ s' := by
            intro a
            let stg_a : Stage t := freePos.map fun pos =>
              (⟨pos.val, pos.isLt.trans_le hFj₀_len⟩, a ((F[j₀.val])[pos.val]).1)
            have hstg_len : stg_a.length = k := by simp [stg_a, k]
            have hstg_ne : stg_a ≠ [] := by
              intro hnil; rw [hnil] at hstg_len; simp at hstg_len; omega
            have hfp_nd : freePos.Nodup := List.Nodup.filter _ (List.nodup_finRange _)
            have hstg_nd : (stg_a.map Prod.fst).Nodup := by
              have hmap : stg_a.map Prod.fst =
                  freePos.map (fun pos : Fin (F[j₀.val]).length =>
                    (⟨pos.val, pos.isLt.trans_le hFj₀_len⟩ : Fin t)) := by simp [stg_a]
              rw [hmap, List.nodup_map_iff_inj_on hfp_nd]
              intro p₁ _ p₂ _ hp
              exact Fin.ext (Fin.mk.inj hp)
            have hbnd_a : ∀ p ∈ stg_a, p.1.val < (F[j₀.val]).length := by
              intro p hp
              simp only [stg_a, List.mem_map] at hp
              obtain ⟨pos, _, rfl⟩ := hp
              exact pos.isLt
            have hassign_eq : assignStage (F[j₀.val]) stg_a ρ = ρ.assign V.toFinset a := by
              funext u
              by_cases hu : u ∈ V.toFinset
              · rw [PartialAssignment.assign_of_mem hu]
                rw [List.mem_toFinset] at hu
                simp only [V, List.mem_map] at hu
                obtain ⟨pos, hpos, rfl⟩ := hu
                have hp_mem : ((⟨pos.val, pos.isLt.trans_le hFj₀_len⟩ : Fin t),
                    a ((F[j₀.val])[pos.val]).1) ∈ stg_a :=
                  List.mem_map_of_mem hpos
                exact assignStage_mem_of_nodup hFj₀_nd hstg_nd hbnd_a ρ hp_mem
              · rw [PartialAssignment.assign_of_notMem hu]
                apply assignStage_of_notMem_stageCoords
                intro hsc
                apply hu
                rw [List.mem_toFinset]
                simp only [stageCoords, stg_a, List.mem_filterMap, List.mem_map] at hsc
                obtain ⟨_, ⟨pos, hpos, rfl⟩, hget⟩ := hsc
                simp only [pos.isLt, ↓reduceDIte, Option.some.injEq] at hget
                subst hget
                exact List.mem_map_of_mem hpos
            have hcomp_le :=
              ih s' hs'_lt (ρ.assign V.toFinset a) fun stgs js _ hmem_ne hfl hvp' => by
              refine hno (stg_a :: stgs) (j₀ :: js) (by simp) ?_ ?_ ?_
              · intro stg hstg
                rcases List.mem_cons.1 hstg with rfl | hm
                · exact hstg_ne
                · exact hmem_ne stg hm
              · simp only [List.flatten_cons, List.length_append, hstg_len, hfl]
                omega
              · refine ⟨hj₀_min, hj₀_spec, hstg_ne, hstg_nd, hbnd_a, ?_, ?_, ?_⟩
                · intro u hu
                  simp only [stageCoords, stg_a, List.mem_filterMap, List.mem_map] at hu
                  obtain ⟨_, ⟨pos, hpos, rfl⟩, hget⟩ := hu
                  simp only [pos.isLt, ↓reduceDIte, Option.some.injEq] at hget
                  subst hget
                  simp only [freePos, List.mem_filter, decide_eq_true_iff] at hpos
                  exact hpos.2
                · intro _ pos hnone
                  have hpos_fp : pos ∈ freePos := by simp [freePos, List.mem_filter, hnone]
                  exact ⟨(⟨pos.val, pos.isLt.trans_le hFj₀_len⟩, a ((F[j₀.val])[pos.val]).1),
                    List.mem_map_of_mem hpos_fp, rfl⟩
                · rwa [hassign_eq]
            exact DecisionTree.complexity_le_iff.1 hcomp_le
          choose trees htrees_comp htrees_depth using hsub
          let fullTree : DecisionTree ι Bool := DecisionTree.graft V trees (fun _ => false)
          refine DecisionTree.complexity_le_iff.2 ⟨fullTree, ?_, ?_⟩
          · rw [DecisionTree.computes_iff]
            funext x
            simp only [fullTree, DecisionTree.eval_graft]
            let b : ι → Bool := fun j => if j ∈ V then x j else false
            have hev := congrFun (DecisionTree.computes_iff.1 (htrees_comp b)) x
            rw [hev]
            congr 1
            funext u
            by_cases hu : u ∈ V.toFinset
            · have huV : u ∈ V := List.mem_toFinset.1 hu
              have hfree_u : ρ u = none := by
                simp only [V, List.mem_map] at huV
                obtain ⟨pos, hpos, rfl⟩ := huV
                simp only [freePos, List.mem_filter, decide_eq_true_iff] at hpos
                exact hpos.2
              have hbu : b u = x u := by simp [b, huV]
              rw [PartialAssignment.fill_of_eq_some (PartialAssignment.assign_of_mem hu b),
                PartialAssignment.fill_of_eq_none hfree_u, hbu]
            · cases hρu : ρ u with
              | none =>
                rw [PartialAssignment.fill_of_eq_none
                    (by rw [PartialAssignment.assign_of_notMem hu, hρu]),
                  PartialAssignment.fill_of_eq_none hρu]
              | some val =>
                rw [PartialAssignment.fill_of_eq_some
                    (by rw [PartialAssignment.assign_of_notMem hu, hρu]),
                  PartialAssignment.fill_of_eq_some hρu]
          · calc fullTree.depth ≤ V.length + s' :=
                  DecisionTree.depth_graft_le V trees _ htrees_depth
              _ = k + s' := by simp [V, k]
              _ = s := by omega

/-! ### Stage planting injection for the uniform distribution -/

private def matchStageIdx {ι : Type*} {t : ℕ} (T : Term ι) (stg : Stage t)
    (u : ι) (i : Fin stg.length) : Prop :=
  ∃ h : (stg[i.val]).1.val < T.length, (T[(stg[i.val]).1.val]'h).1 = u

private instance {ι : Type*} [DecidableEq ι] {t : ℕ} (T : Term ι) (stg : Stage t)
    (u : ι) (i : Fin stg.length) : Decidable (matchStageIdx T stg u i) :=
  if h : (stg[i.val]).1.val < T.length then
    decidable_of_iff ((T[(stg[i.val]).1.val]'h).1 = u) ⟨fun heq => ⟨h, heq⟩, fun ⟨_, heq⟩ => heq⟩
  else
    isFalse fun ⟨h', _⟩ => h h'

private theorem matchStageIdx_unique {ι : Type*} {t : ℕ}
    {T : Term ι} (hT : (T.map Prod.fst).Nodup) {stg : Stage t} (hnd : (stg.map Prod.fst).Nodup)
    {u : ι} {i₁ i₂ : Fin stg.length}
    (h₁ : matchStageIdx T stg u i₁) (h₂ : matchStageIdx T stg u i₂) : i₁ = i₂ := by
  obtain ⟨hlt₁, heq₁⟩ := h₁
  obtain ⟨hlt₂, heq₂⟩ := h₂
  have hinjT := List.nodup_iff_injective_get.1 hT
  have hgT : (T.map Prod.fst).get ⟨(stg[i₁.val]).1.val, by simp [hlt₁]⟩ =
      (T.map Prod.fst).get ⟨(stg[i₂.val]).1.val, by simp [hlt₂]⟩ := by
    simpa using heq₁.trans heq₂.symm
  have hpos : (stg[i₁.val]).1 = (stg[i₂.val]).1 := Fin.ext (Fin.mk.inj (hinjT hgT))
  have hinjS := List.nodup_iff_injective_get.1 hnd
  have hgS : (stg.map Prod.fst).get ⟨i₁.val, by simp⟩ =
      (stg.map Prod.fst).get ⟨i₂.val, by simp⟩ := by simpa using hpos
  exact Fin.ext (Fin.mk.inj (hinjS hgS))

private theorem exists_matchStageIdx_iff_mem_stageCoords {ι : Type*} {t : ℕ}
    (T : Term ι) (stg : Stage t) (u : ι) :
    (∃ i : Fin stg.length, matchStageIdx T stg u i) ↔ u ∈ stageCoords T stg := by
  constructor
  · rintro ⟨i, hlt, rfl⟩
    simp only [stageCoords, List.mem_filterMap]
    exact ⟨stg[i.val], List.getElem_mem _, by simp [hlt]⟩
  · intro hm
    simp only [stageCoords, List.mem_filterMap] at hm
    obtain ⟨p, hp, hget⟩ := hm
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hp
    by_cases hlt : (stg[idx]).1.val < T.length
    · simp only [hlt, ↓reduceDIte, Option.some.injEq] at hget
      exact ⟨⟨idx, hidx⟩, hlt, hget⟩
    · simp [hlt] at hget

private noncomputable def plantStage {ι : Type*} [DecidableEq ι] {q t : ℕ} (T : Term ι)
    (stg : Stage t) (w : Fin stg.length → NonStar q) (r : ι × Fin (q + 1) → Bool) :
    ι × Fin (q + 1) → Bool := fun ⟨u, l⟩ =>
  if hex : ∃ i : Fin stg.length, matchStageIdx T stg u i then
    let i := finFind (matchStageIdx T stg u) hex
    let hlt := (finFind_spec (matchStageIdx T stg u) hex).1
    Fin.lastCases (T[(stg[i.val]).1.val]'hlt).2 (w i).1 l
  else
    r (u, l)

private noncomputable def unplantStage {ι : Type*} [DecidableEq ι] {q t : ℕ} (T : Term ι)
    (stg : Stage t) (old : Fin stg.length → Bool) (r' : ι × Fin (q + 1) → Bool) :
    ι × Fin (q + 1) → Bool := fun ⟨u, l⟩ =>
  if hex : ∃ i : Fin stg.length, matchStageIdx T stg u i then
    let i := finFind (matchStageIdx T stg u) hex
    Fin.lastCases (old i) (fun _ => true) l
  else
    r' (u, l)

private def readStageOld {ι : Type*} {q t : ℕ} (T : Term ι) (stg : Stage t)
    (r : ι × Fin (q + 1) → Bool) : Fin stg.length → Bool := fun i =>
  if h : (stg[i.val]).1.val < T.length then
    r ((T[(stg[i.val]).1.val]'h).1, Fin.last q)
  else
    false

private def readStageW {ι : Type*} {q t : ℕ} (hq : 1 ≤ q) (T : Term ι) (stg : Stage t)
    (r' : ι × Fin (q + 1) → Bool) : Fin stg.length → NonStar q := fun i =>
  if h : (stg[i.val]).1.val < T.length then
    let fn : Fin q → Bool := fun j => r' ((T[(stg[i.val]).1.val]'h).1, j.castSucc)
    if hns : ¬ ∀ j : Fin q, fn j = true then ⟨fn, hns⟩ else defaultNonStar hq
  else
    defaultNonStar hq

private theorem plantStage_outside {ι : Type*} [DecidableEq ι] {q t : ℕ}
    (T : Term ι) (stg : Stage t) (w : Fin stg.length → NonStar q)
    (r : ι × Fin (q + 1) → Bool) {u : ι} (hu : u ∉ stageCoords T stg) (l : Fin (q + 1)) :
    plantStage T stg w r (u, l) = r (u, l) := by
  have hno : ¬ ∃ i : Fin stg.length, matchStageIdx T stg u i :=
    fun hex => hu ((exists_matchStageIdx_iff_mem_stageCoords T stg u).1 hex)
  simp [plantStage, hno]

private theorem plantStage_at_idx {ι : Type*} [DecidableEq ι] {q t : ℕ}
    {T : Term ι} (hT : (T.map Prod.fst).Nodup) {stg : Stage t} (hnd : (stg.map Prod.fst).Nodup)
    (hbnd : ∀ p ∈ stg, p.1.val < T.length)
    (w : Fin stg.length → NonStar q) (r : ι × Fin (q + 1) → Bool)
    (i : Fin stg.length) (l : Fin (q + 1)) :
    plantStage T stg w r ((T[(stg[i.val]).1.val]'(hbnd (stg[i.val]) (List.getElem_mem i.isLt))).1,
      l) = Fin.lastCases
        (T[(stg[i.val]).1.val]'(hbnd (stg[i.val]) (List.getElem_mem i.isLt))).2 (w i).1 l := by
  let hlt := hbnd (stg[i.val]) (List.getElem_mem i.isLt)
  let u := (T[(stg[i.val]).1.val]'hlt).1
  have hi : matchStageIdx T stg u i := ⟨hlt, rfl⟩
  have hex : ∃ k : Fin stg.length, matchStageIdx T stg u k := ⟨i, hi⟩
  have heq : finFind (matchStageIdx T stg u) hex = i :=
    matchStageIdx_unique hT hnd (finFind_spec _ hex) hi
  dsimp only [u] at heq
  simp only [plantStage, u, dite_eq_left hex]
  cases l using Fin.lastCases with
  | last => simp only [Fin.lastCases_last, heq]
  | cast j => simp only [Fin.lastCases_castSucc]; rw [heq]

private theorem readStageW_plantStage {ι : Type*} [DecidableEq ι] {q t : ℕ}
    (hq : 1 ≤ q) {T : Term ι} (hT : (T.map Prod.fst).Nodup)
    {stg : Stage t} (hnd : (stg.map Prod.fst).Nodup) (hbnd : ∀ p ∈ stg, p.1.val < T.length)
    (w : Fin stg.length → NonStar q) (r : ι × Fin (q + 1) → Bool) :
    readStageW hq T stg (plantStage T stg w r) = w := by
  funext i
  have hlt := hbnd (stg[i.val]) (List.getElem_mem i.isLt)
  simp only [readStageW, hlt, ↓reduceDIte]
  have hfn : (fun j : Fin q =>
      plantStage T stg w r ((T[(stg[i.val]).1.val]'hlt).1, j.castSucc)) = (w i).1 := by
    funext j
    simpa [Fin.lastCases_castSucc] using plantStage_at_idx hT hnd hbnd w r i j.castSucc
  have hns_pf : ¬ ∀ j : Fin q,
      plantStage T stg w r ((T[(stg[i.val]).1.val]'hlt).1, j.castSucc) = true := by
    intro hall
    exact (w i).2 fun j => (congrFun hfn j).symm.trans (hall j)
  rw [dite_eq_left hns_pf]
  exact Subtype.ext hfn

private theorem unplantStage_plantStage {ι : Type*} [DecidableEq ι] {q t : ℕ}
    (T : Term ι) (stg : Stage t)
    (w : Fin stg.length → NonStar q) (r r_rest : ι × Fin (q + 1) → Bool)
    (hstar : ∀ u ∈ stageCoords T stg, ∀ j : Fin q, r (u, j.castSucc) = true)
    (hag : ∀ u ∈ stageCoords T stg, ∀ l : Fin (q + 1), r_rest (u, l) = r (u, l)) :
    unplantStage T stg (readStageOld T stg r) (plantStage T stg w r_rest) = r_rest := by
  funext ⟨u, l⟩
  by_cases hex : ∃ i : Fin stg.length, matchStageIdx T stg u i
  · have hu : u ∈ stageCoords T stg := (exists_matchStageIdx_iff_mem_stageCoords T stg u).1 hex
    rw [hag u hu l]
    simp only [unplantStage, dite_eq_left hex]
    obtain ⟨hlt, hequ⟩ := finFind_spec (matchStageIdx T stg u) hex
    cases l using Fin.lastCases with
    | last => simp [readStageOld, hlt, hequ]
    | cast j => simp [hstar u hu j]
  · simp [unplantStage, plantStage, hex]

private def splitHead {α : Type*} {m n : ℕ} (f : Fin (m + n) → α) : Fin m → α :=
  fun i => f (Fin.castAdd n i)

private def splitTail {α : Type*} {m n : ℕ} (f : Fin (m + n) → α) : Fin n → α :=
  fun i => f (Fin.natAdd m i)

private abbrev joinFin {α : Type*} {m n : ℕ} := @Fin.append m n α

private theorem joinFin_split {α : Type*} {m n : ℕ} (f : Fin (m + n) → α) :
    joinFin (splitHead f) (splitTail f) = f :=
  funext fun k => Fin.addCases (fun i => by simp [joinFin, splitHead])
    (fun j => by simp [joinFin, splitTail]) k

private def castFlattenCons {α : Type*} {t : ℕ} {stg : Stage t} {stgs : List (Stage t)}
    (f : Fin ((stg :: stgs).flatten.length) → α) : Fin (stg.length + stgs.flatten.length) → α :=
  fun i => f (Fin.cast (by simp) i)

private def uncastFlattenCons {α : Type*} {t : ℕ} {stg : Stage t} {stgs : List (Stage t)}
    (f : Fin (stg.length + stgs.flatten.length) → α) : Fin ((stg :: stgs).flatten.length) → α :=
  fun i => f (Fin.cast (by simp) i)

private noncomputable def plantAll {ι : Type*} [DecidableEq ι] {q t : ℕ} (F : DNF ι) :
    (stages : List (Stage t)) → List (Fin F.length) →
      (Fin stages.flatten.length → NonStar q) → (ι × Fin (q + 1) → Bool) → (ι × Fin (q + 1) → Bool)
  | [], _, _, r => r
  | _ :: _, [], _, r => r
  | stg :: stgs, j :: js, w, r =>
    let wc := castFlattenCons w
    plantStage (F[j.val]) stg (splitHead wc) (plantAll F stgs js (splitTail wc) r)

private def readAllOld {ι : Type*} {q t : ℕ} (F : DNF ι) :
    (stages : List (Stage t)) → List (Fin F.length) → (ι × Fin (q + 1) → Bool) →
      (Fin stages.flatten.length → Bool)
  | [], _, _ => fun i => i.elim0
  | stg :: stgs, [], _ =>
    uncastFlattenCons (joinFin (fun _ => false)
      (readAllOld (q := q) F stgs [] (fun _ => false)))
  | stg :: stgs, j :: js, r =>
    uncastFlattenCons (joinFin (readStageOld (F[j.val]) stg r) (readAllOld F stgs js r))

private noncomputable def recoverAll {ι : Type*} [DecidableEq ι] {q t : ℕ}
    (hq : 1 ≤ q) (F : DNF ι) :
    PartialAssignment ι → (stages : List (Stage t)) → (ι × Fin (q + 1) → Bool) →
      (Fin stages.flatten.length → Bool) →
        List (Fin F.length) × (ι × Fin (q + 1) → Bool) × (Fin stages.flatten.length → NonStar q)
  | _, [], r', _ => ([], r', fun i => i.elim0)
  | θ, stg :: stgs, r', old =>
    let oldc := castFlattenCons old
    let ρ' := compRestriction θ (liftRestriction q r')
    if hex : ∃ j : Fin F.length, ¬ (F[j.val]).FalsifiedBy ρ' then
      let j := finFind (fun j : Fin F.length => ¬ (F[j.val]).FalsifiedBy ρ') hex
      let w_hd := readStageW hq (F[j.val]) stg r'
      let r_rest := unplantStage (F[j.val]) stg (splitHead oldc) r'
      let θ' := assignStage (F[j.val]) stg θ
      let (js, r_out, w_tl) := recoverAll hq F θ' stgs r_rest (splitTail oldc)
      (j :: js, r_out, uncastFlattenCons (joinFin w_hd w_tl))
    else
      let (_, r_out, w_tl) := recoverAll hq F θ stgs r' (splitTail oldc)
      ([], r_out, uncastFlattenCons (joinFin (fun _ => defaultNonStar hq) w_tl))

private theorem plantAll_eq_of_assigned {ι : Type*} [DecidableEq ι] {q t : ℕ}
    (F : DNF ι) :
    ∀ {stages : List (Stage t)} {idx : List (Fin F.length)} {θ : PartialAssignment ι}
      {r : ι × Fin (q + 1) → Bool} (w : Fin stages.flatten.length → NonStar q),
      ValidPath F (compRestriction θ (liftRestriction q r)) stages idx →
      ∀ {u : ι}, compRestriction θ (liftRestriction q r) u ≠ none →
      ∀ l : Fin (q + 1), plantAll F stages idx w r (u, l) = r (u, l)
  | [], [], _, _, _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, hvp, _, _, _ => False.elim hvp
  | _ :: _, [], _, _, _, hvp, _, _, _ => False.elim hvp
  | stg :: stgs, j :: js, θ, r, w, hvp, u, hne, l => by
    obtain ⟨_, _, _, _, _, hfree, _, hvp'⟩ := hvp
    rw [assignStage_compRestriction] at hvp'
    have hu_not_sc : u ∉ stageCoords (F[j.val]) stg := fun hm => hne (hfree u hm)
    have hne' : compRestriction (assignStage (F[j.val]) stg θ) (liftRestriction q r) u ≠ none := by
      simpa [compRestriction_apply, assignStage_of_notMem_stageCoords _ _ _ hu_not_sc] using hne
    simp only [plantAll]
    rw [plantStage_outside _ _ _ _ hu_not_sc]
    exact plantAll_eq_of_assigned F (splitTail (castFlattenCons w)) hvp' hne' l

private theorem recoverAll_plantAll {ι : Type*} [DecidableEq ι] {q t : ℕ}
    (hq : 1 ≤ q) (F : DNF ι) (ht : ∀ T ∈ F, T.length ≤ t ∧ (T.map Prod.fst).Nodup) :
    ∀ {stages : List (Stage t)} {idx : List (Fin F.length)} {θ : PartialAssignment ι}
      {r : ι × Fin (q + 1) → Bool} (w : Fin stages.flatten.length → NonStar q),
      ValidPath F (compRestriction θ (liftRestriction q r)) stages idx →
      recoverAll hq F θ stages (plantAll F stages idx w r) (readAllOld F stages idx r) =
        (idx, r, w)
  | [], [], _, _, _, _ => Prod.ext rfl (Prod.ext rfl (funext fun i => i.elim0))
  | [], _ :: _, _, _, _, hvp => False.elim hvp
  | _ :: _, [], _, _, _, hvp => False.elim hvp
  | stg :: stgs, j :: js, θ, r, w, hvp => by
    obtain ⟨hmin, hnf, _, hnd, hbnd, hfree, hcov, hvp'⟩ := hvp
    rw [assignStage_compRestriction] at hvp'
    have hFj_nd : ((F[j.val]).map Prod.fst).Nodup := (ht _ (List.getElem_mem _)).2
    let wc := castFlattenCons w
    let r_rest := plantAll F stgs js (splitTail wc) r
    let r' := plantStage (F[j.val]) stg (splitHead wc) r_rest
    have hag_sc : ∀ u ∈ stageCoords (F[j.val]) stg, ∀ l : Fin (q + 1),
        r_rest (u, l) = r (u, l) := by
      intro u hu l
      apply plantAll_eq_of_assigned F (splitTail wc) hvp'
      simp only [stageCoords, List.mem_filterMap] at hu
      obtain ⟨p, hp, hget⟩ := hu
      have hp_lt := hbnd p hp
      simp only [hp_lt, ↓reduceDIte, Option.some.injEq] at hget
      subst hget
      rw [compRestriction_apply, assignStage_mem_of_nodup hFj_nd hnd hbnd θ hp]
      simp
    have hstar_sc : ∀ u ∈ stageCoords (F[j.val]) stg, ∀ k : Fin q,
        r (u, k.castSucc) = true := by
      intro u hu
      have hc := hfree u hu
      rw [compRestriction_apply] at hc
      cases hθu : θ u with
      | some _ => rw [hθu] at hc; simp at hc
      | none => rw [hθu] at hc; exact liftRestriction_eq_none_iff.1 hc
    let ρ' := compRestriction θ (liftRestriction q r')
    have hmin' : ∀ j' : Fin F.length, j' < j → (F[j'.val]).FalsifiedBy ρ' := by
      intro j' hj'
      obtain ⟨l, hl, hfal⟩ := hmin j' hj'
      refine ⟨l, hl, ?_⟩
      have hne_none : compRestriction θ (liftRestriction q r) l.1 ≠ none := by rw [hfal]; simp
      have hnot_sc : l.1 ∉ stageCoords (F[j.val]) stg := fun hm => hne_none (hfree l.1 hm)
      have hne_next :
          compRestriction (assignStage (F[j.val]) stg θ) (liftRestriction q r) l.1 ≠ none := by
        simpa [compRestriction_apply, assignStage_of_notMem_stageCoords _ _ _ hnot_sc]
          using hne_none
      have hsame_r : ∀ m : Fin (q + 1), r' (l.1, m) = r (l.1, m) := fun m => by
        rw [show r' (l.1, m) = plantStage (F[j.val]) stg (splitHead wc) r_rest (l.1, m) from rfl,
          plantStage_outside _ _ _ _ hnot_sc]
        exact plantAll_eq_of_assigned F (splitTail wc) hvp' hne_next m
      have hlr : liftRestriction q r' l.1 = liftRestriction q r l.1 :=
        liftRestriction_eq_of_forall hsame_r
      simpa [ρ', compRestriction_apply, hlr] using hfal
    have hnf' : ¬ (F[j.val]).FalsifiedBy ρ' := by
      rintro ⟨l, hl, hfal⟩
      obtain ⟨pos, hpos, rfl⟩ := List.getElem_of_mem hl
      let u := ((F[j.val])[pos]).1
      let lit := ((F[j.val])[pos]).2
      by_cases hu_sc : u ∈ stageCoords (F[j.val]) stg
      · have hθu : θ u = none := by
          have hc := hfree u hu_sc
          rw [compRestriction_apply] at hc
          cases hθ : θ u with
          | none => rfl
          | some _ => rw [hθ] at hc; simp at hc
        obtain ⟨i, hlt_i, heq_u⟩ :=
          (exists_matchStageIdx_iff_mem_stageCoords (F[j.val]) stg u).2 hu_sc
        have hinjT := List.nodup_iff_injective_get.1 hFj_nd
        have hgT : ((F[j.val]).map Prod.fst).get ⟨(stg[i.val]).1.val, by simp [hlt_i]⟩ =
            ((F[j.val]).map Prod.fst).get ⟨pos, by simp [hpos]⟩ := by simpa [u] using heq_u
        have hpos_eq : (stg[i.val]).1.val = pos := Fin.mk.inj (hinjT hgT)
        have hlr_some : liftRestriction q r' u = some lit := by
          rw [liftRestriction_eq_some_iff]
          constructor
          · intro hall
            apply (splitHead wc i).2
            intro k
            have hp := plantStage_at_idx hFj_nd hnd hbnd (splitHead wc) r_rest i k.castSucc
            rw [heq_u] at hp
            simpa [Fin.lastCases_castSucc] using hp.symm.trans (hall k)
          · have hp := plantStage_at_idx hFj_nd hnd hbnd (splitHead wc) r_rest i (Fin.last q)
            rw [heq_u] at hp
            simpa [Fin.lastCases_last, hpos_eq, lit] using hp
        have hρ'u : ρ' u = some lit := by simp [ρ', compRestriction_apply, hθu, hlr_some]
        rw [hρ'u] at hfal
        dsimp only [lit] at hfal
        cases ((F[j.val])[pos]).2 <;> simp at hfal
      · by_cases hnone : compRestriction θ (liftRestriction q r) u = none
        · by_cases hstgs : stgs = []
          · subst hstgs
            have hc_nil : js = [] := by
              cases js with
              | nil => rfl
              | cons _ _ => exact False.elim hvp'
            subst hc_nil
            have hsame : ∀ m : Fin (q + 1), r' (u, m) = r (u, m) := fun m => by
              simp [r', r_rest, plantAll, plantStage_outside _ _ _ _ hu_sc]
            have hlr : liftRestriction q r' u = liftRestriction q r u :=
              liftRestriction_eq_of_forall hsame
            have hρ'u : ρ' u = none := by simpa [ρ', compRestriction_apply, hlr] using hnone
            rw [hρ'u] at hfal
            simp at hfal
          · obtain ⟨p, hp, hpeq⟩ := hcov hstgs ⟨pos, hpos⟩ hnone
            apply hu_sc
            simp only [stageCoords, List.mem_filterMap]
            exact ⟨p, hp, by simp [hpeq, hpos, u]⟩
        · have hne_next :
              compRestriction (assignStage (F[j.val]) stg θ) (liftRestriction q r) u ≠ none := by
            simpa [compRestriction_apply, assignStage_of_notMem_stageCoords _ _ _ hu_sc]
              using hnone
          have hsame : ∀ m : Fin (q + 1), r' (u, m) = r (u, m) := fun m => by
            rw [show r' (u, m) = plantStage (F[j.val]) stg (splitHead wc) r_rest (u, m) from rfl,
              plantStage_outside _ _ _ _ hu_sc]
            exact plantAll_eq_of_assigned F (splitTail wc) hvp' hne_next m
          have hlr : liftRestriction q r' u = liftRestriction q r u :=
            liftRestriction_eq_of_forall hsame
          have hρ'u : ρ' u = compRestriction θ (liftRestriction q r) u := by
            simp [ρ', compRestriction_apply, hlr]
          rw [hρ'u] at hfal
          exact hnf ⟨(F[j.val])[pos], List.getElem_mem _, hfal⟩
    have hex : ∃ k : Fin F.length, ¬ (F[k.val]).FalsifiedBy ρ' := ⟨j, hnf'⟩
    have hfind : finFind (fun k : Fin F.length => ¬ (F[k.val]).FalsifiedBy ρ') hex = j := by
      apply le_antisymm (finFind_min' hex hnf')
      by_contra hlt
      push Not at hlt
      exact finFind_spec _ hex (hmin' _ hlt)
    have hcast_old : castFlattenCons (readAllOld F (stg :: stgs) (j :: js) r) =
        joinFin (readStageOld (F[j.val]) stg r) (readAllOld F stgs js r) := by
      funext i; simp [castFlattenCons, readAllOld, uncastFlattenCons]
    have hsplit_hd : splitHead (castFlattenCons (readAllOld F (stg :: stgs) (j :: js) r)) =
        readStageOld (F[j.val]) stg r := by rw [hcast_old]; funext i; simp [splitHead, joinFin]
    have hsplit_tl : splitTail (castFlattenCons (readAllOld F (stg :: stgs) (j :: js) r)) =
        readAllOld F stgs js r := by rw [hcast_old]; funext i; simp [splitTail, joinFin]
    have hunplant : unplantStage (F[j.val]) stg (readStageOld (F[j.val]) stg r) r' = r_rest :=
      unplantStage_plantStage (F[j.val]) stg (splitHead wc) r r_rest hstar_sc hag_sc
    have hw_hd : readStageW hq (F[j.val]) stg r' = splitHead wc :=
      readStageW_plantStage hq hFj_nd hnd hbnd (splitHead wc) r_rest
    have ih := recoverAll_plantAll hq F ht (splitTail wc) hvp'
    dsimp only [ρ'] at hex hfind
    change recoverAll hq F θ (stg :: stgs) r' (readAllOld F (stg :: stgs) (j :: js) r) =
      (j :: js, r, w)
    simp only [recoverAll]
    rw [dite_eq_left hex]
    simp only [hfind]
    rw [hsplit_hd, hsplit_tl, hunplant, hw_hd, ih]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    rw [joinFin_split]
    funext i
    simp [wc, uncastFlattenCons, castFlattenCons]

private theorem unif_sum_validPath_le {ι : Type*} [Fintype ι] [DecidableEq ι] {q t : ℕ}
    (hq : 1 ≤ q) (F : DNF ι) (ht : ∀ T ∈ F, T.length ≤ t ∧ (T.map Prod.fst).Nodup)
    (stages : List (Stage t)) :
    (∑ idx : Fin stages.length → Fin F.length,
      unifAcceptProb (fun r : ι × Fin (q + 1) → Bool =>
        @decide (ValidPath F (liftRestriction q r) stages (List.ofFn idx))
          (Classical.propDecidable _))) ≤
      (2 / ((2 : ℝ) ^ q - 1)) ^ stages.flatten.length := by
  classical
  let D := stages.flatten.length
  let LHS := { p : (Fin stages.length → Fin F.length) × (ι × Fin (q + 1) → Bool) //
    ValidPath F (liftRestriction q p.2) stages (List.ofFn p.1) } × (Fin D → NonStar q)
  let RHS := (ι × Fin (q + 1) → Bool) × (Fin D → Bool)
  let φ : LHS → RHS := fun ⟨⟨⟨idx, r⟩, _⟩, w⟩ =>
    (plantAll F stages (List.ofFn idx) w r, readAllOld F stages (List.ofFn idx) r)
  have hinj : Function.Injective φ := by
    rintro ⟨⟨⟨idx₁, r₁⟩, h₁⟩, w₁⟩ ⟨⟨⟨idx₂, r₂⟩, h₂⟩, w₂⟩ heq
    have h₁' : ValidPath F (compRestriction PartialAssignment.empty (liftRestriction q r₁))
        stages (List.ofFn idx₁) := by rwa [compRestriction_empty_left]
    have h₂' : ValidPath F (compRestriction PartialAssignment.empty (liftRestriction q r₂))
        stages (List.ofFn idx₂) := by rwa [compRestriction_empty_left]
    have hr₁ := recoverAll_plantAll hq F ht w₁ h₁'
    have hr₂ := recoverAll_plantAll hq F ht w₂ h₂'
    have heq1 := Prod.mk.inj heq
    rw [heq1.1, heq1.2] at hr₁
    have hcomb := hr₁.symm.trans hr₂
    have hidxeq : idx₁ = idx₂ := List.ofFn_injective (Prod.mk.inj hcomb).1
    rcases Prod.mk.inj (Prod.mk.inj hcomb).2 with ⟨hreq, hweq⟩
    subst hidxeq hreq hweq
    rfl
  have hcard_le := Fintype.card_le_of_injective φ hinj
  have hcard_lhs : Fintype.card LHS =
      (#(univ.filter fun p : (Fin stages.length → Fin F.length) × (ι × Fin (q + 1) → Bool) =>
        ValidPath F (liftRestriction q p.2) stages (List.ofFn p.1))) *
      (2 ^ q - 1) ^ D := by
    dsimp only [LHS]
    rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_fun, card_nonStar, Fintype.card_fin]
  have hcard_rhs : Fintype.card RHS = Fintype.card (ι × Fin (q + 1) → Bool) * 2 ^ D := by
    simp [RHS, Fintype.card_prod]
  rw [hcard_lhs, hcard_rhs] at hcard_le
  have hcast : ((#(univ.filter fun p : (Fin stages.length → Fin F.length) ×
        (ι × Fin (q + 1) → Bool) =>
          ValidPath F (liftRestriction q p.2) stages (List.ofFn p.1)) : ℝ) *
        ((2 : ℝ) ^ q - 1) ^ D) ≤
      (2 : ℝ) ^ D * (Fintype.card (ι × Fin (q + 1) → Bool) : ℝ) := by
    have h1q : (1 : ℕ) ≤ 2 ^ q := Nat.one_le_pow q 2 (by omega)
    have hcast_nat : ((#(univ.filter fun p : (Fin stages.length → Fin F.length) ×
        (ι × Fin (q + 1) → Bool) =>
          ValidPath F (liftRestriction q p.2) stages (List.ofFn p.1)) * (2 ^ q - 1) ^ D : ℕ) : ℝ) ≤
        ((Fintype.card (ι × Fin (q + 1) → Bool) * 2 ^ D : ℕ) : ℝ) :=
      Nat.cast_le.2 hcard_le
    rw [mul_comm ((2 : ℝ) ^ D)]
    simpa [Nat.cast_sub h1q] using hcast_nat
  have h2q_gt1 : (1 : ℝ) < (2 : ℝ) ^ q := one_lt_pow₀ (by norm_num) (by omega)
  have hpos_den : (0 : ℝ) < ((2 : ℝ) ^ q - 1) ^ D := by positivity
  have hpos_card : (0 : ℝ) < Fintype.card (ι × Fin (q + 1) → Bool) := by positivity
  have hsum_eq : (∑ idx : Fin stages.length → Fin F.length,
      unifAcceptProb (fun r : ι × Fin (q + 1) → Bool =>
        decide (ValidPath F (liftRestriction q r) stages (List.ofFn idx)))) =
      (#(univ.filter fun p : (Fin stages.length → Fin F.length) × (ι × Fin (q + 1) → Bool) =>
        ValidPath F (liftRestriction q p.2) stages (List.ofFn p.1)) : ℝ) /
      Fintype.card (ι × Fin (q + 1) → Bool) := by
    have hunif_eq (idx : Fin stages.length → Fin F.length) :
        unifAcceptProb (fun r : ι × Fin (q + 1) → Bool =>
          decide (ValidPath F (liftRestriction q r) stages (List.ofFn idx))) =
        (∑ r : ι × Fin (q + 1) → Bool,
          bitVal ℝ (decide (ValidPath F (liftRestriction q r) stages (List.ofFn idx)))) /
          Fintype.card (ι × Fin (q + 1) → Bool) := by
      rw [unifAcceptProb_eq_expect, ← sum_uniformOfFintype_mul]
      simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, ← Finset.mul_sum, div_eq_inv_mul]
    simp_rw [hunif_eq, ← Finset.sum_div]
    rw [← Fintype.sum_prod_type (f := fun p : (Fin stages.length → Fin F.length) ×
      (ι × Fin (q + 1) → Bool) =>
      bitVal ℝ (decide (ValidPath F (liftRestriction q p.2) stages (List.ofFn p.1))))]
    congr 1
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : ValidPath F (liftRestriction q p.2) stages (List.ofFn p.1) <;>
      simp [hp, bitVal]
  rw [hsum_eq, div_pow, div_le_div_iff₀ hpos_card hpos_den]
  exact hcast

/-! ### Transcript CNF construction -/

private def thetaFrom {ι : Type*} [DecidableEq ι] {t : ℕ} (F : DNF ι) :
    PartialAssignment ι → List (Stage t) → List (Fin F.length) → ℕ → PartialAssignment ι
  | θ, _, _, 0 => θ
  | θ, [], _, _ + 1 => θ
  | θ, _ :: _, [], _ + 1 => θ
  | θ, stg :: stgs, j :: js, a + 1 =>
    thetaFrom F (assignStage (F[j.val]) stg θ) stgs js a

private theorem validPath_iff_forall_stage {ι : Type*} [DecidableEq ι] {t : ℕ}
    (F : DNF ι) :
    ∀ (stages : List (Stage t)) (idx : List (Fin F.length)) (θ ρ : PartialAssignment ι)
      (hlen : idx.length = stages.length),
      (ValidPath F (compRestriction θ ρ) stages idx ↔
        ∀ a : Fin stages.length,
          let stg := stages[a.val]
          let j := idx[a.val]'(a.isLt.trans_eq hlen.symm)
          let ρ_a := compRestriction (thetaFrom F θ stages idx a.val) ρ
          (∀ j' : Fin F.length, j' < j → (F[j'.val]).FalsifiedBy ρ_a) ∧
          ¬ (F[j.val]).FalsifiedBy ρ_a ∧
          stg ≠ [] ∧
          (stg.map Prod.fst).Nodup ∧
          (∀ p ∈ stg, p.1.val < (F[j.val]).length) ∧
          (∀ u ∈ stageCoords (F[j.val]) stg, ρ_a u = none) ∧
          (a.val + 1 < stages.length → ∀ pos : Fin (F[j.val]).length,
            ρ_a ((F[j.val])[pos.val]).1 = none → ∃ p ∈ stg, p.1.val = pos.val))
  | [], [], _, _, _ => by simp [ValidPath]
  | [], _ :: _, _, _, hlen => by simp at hlen
  | _ :: _, [], _, _, hlen => by simp at hlen
  | stg :: stgs, j :: js, θ, ρ, hlen => by
    have hlen' : js.length = stgs.length := by simpa using hlen
    have ih := validPath_iff_forall_stage F stgs js (assignStage (F[j.val]) stg θ) ρ hlen'
    simp only [ValidPath, assignStage_compRestriction, ih]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, hall⟩ a
      refine Fin.cases ?_ (fun i => ?_) a
      · exact ⟨h1, h2, h3, h4, h5, h6, fun hp => h7 (List.length_pos_iff.1 (by simpa using hp))⟩
      · simpa [thetaFrom] using hall i
    · intro hall
      have h0 := hall ⟨0, by simp⟩
      exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1,
        fun hne => h0.2.2.2.2.2.2 (by simpa using List.length_pos_iff.2 hne),
        fun i => by simpa [thetaFrom] using hall i.succ⟩

private theorem exists_validPath_cnf {ι : Type*} [DecidableEq ι] {q M t : ℕ}
    (hM1 : 1 ≤ M) (F : DNF ι) (hFM : F.length ≤ M)
    (ht : ∀ T ∈ F, T.length ≤ t ∧ (T.map Prod.fst).Nodup)
    (stages : List (Stage t)) (idx : List (Fin F.length)) (hlen : idx.length = stages.length) :
    ∃ Ψ : CNF (ι × Fin (q + 1)),
      Ψ.length ≤ M * 2 ^ (t * (q + 1)) ∧
      ∀ r : ι × Fin (q + 1) → Bool,
        Ψ.eval r = @decide (ValidPath F (liftRestriction q r) stages idx)
          (Classical.propDecidable _) := by
  classical
  let staticOK : Prop := ∀ a : Fin stages.length,
    stages[a.val] ≠ [] ∧
    (stages[a.val].map Prod.fst).Nodup ∧
    (∀ p ∈ stages[a.val], p.1.val < (F[(idx[a.val]'(a.isLt.trans_eq hlen.symm)).val]).length)
  by_cases hstat : staticOK
  · let termPred (j₀ : Fin F.length) (r : ι × Fin (q + 1) → Bool) : Bool :=
      decide (∀ a : Fin stages.length,
        let j := idx[a.val]'(a.isLt.trans_eq hlen.symm)
        let stg := stages[a.val]
        let ρ_a := compRestriction (thetaFrom F PartialAssignment.empty stages idx a.val)
          (liftRestriction q r)
        (j₀ < j → (F[j₀.val]).FalsifiedBy ρ_a) ∧
        (j₀ = j →
          ¬ (F[j₀.val]).FalsifiedBy ρ_a ∧
          (∀ u ∈ stageCoords (F[j₀.val]) stg, ρ_a u = none) ∧
          (a.val + 1 < stages.length → ∀ pos : Fin (F[j₀.val]).length,
            ρ_a ((F[j₀.val])[pos.val]).1 = none → ∃ p ∈ stg, p.1.val = pos.val)))
    have hex_j : ∀ j₀ : Fin F.length,
        ∃ φ_j : CNF (ι × Fin (q + 1)),
          φ_j.length ≤ 2 ^ (t * (q + 1)) ∧
          ∀ r : ι × Fin (q + 1) → Bool, φ_j.eval r = termPred j₀ r := by
      intro j₀
      let B : Finset (ι × Fin (q + 1)) := ((F[j₀.val]).map Prod.fst).toFinset ×ˢ univ
      have hcardB : #B ≤ t * (q + 1) := by
        calc #B = ((F[j₀.val]).map Prod.fst).toFinset.card * (q + 1) := by
                simp [B, card_product]
          _ ≤ ((F[j₀.val]).map Prod.fst).length * (q + 1) :=
                Nat.mul_le_mul_right _ (List.toFinset_card_le _)
          _ ≤ t * (q + 1) := by
                simp only [List.length_map]
                exact Nat.mul_le_mul_right _ (ht _ (List.getElem_mem _)).1
      have hdep : ∀ r₁ r₂ : ι × Fin (q + 1) → Bool,
          (∀ v ∈ B, r₁ v = r₂ v) → termPred j₀ r₁ = termPred j₀ r₂ := by
        intro r₁ r₂ hag
        have hlr (u : ι) (hu : u ∈ (F[j₀.val]).map Prod.fst) :
            liftRestriction q r₁ u = liftRestriction q r₂ u := by
          have hall : ∀ m : Fin (q + 1), r₁ (u, m) = r₂ (u, m) := fun m =>
            hag (u, m) (mem_product.2 ⟨List.mem_toFinset.2 hu, mem_univ _⟩)
          exact liftRestriction_eq_of_forall hall
        have hfal_eq (θ : PartialAssignment ι) :
            (F[j₀.val]).FalsifiedBy (compRestriction θ (liftRestriction q r₁)) ↔
              (F[j₀.val]).FalsifiedBy (compRestriction θ (liftRestriction q r₂)) := by
          refine exists_congr fun l => and_congr_right fun hl => ?_
          have hu : l.1 ∈ (F[j₀.val]).map Prod.fst := List.mem_map_of_mem hl
          simp [compRestriction_apply, hlr l.1 hu]
        have hsc_mem {stg : Stage t} {u : ι} (hu : u ∈ stageCoords (F[j₀.val]) stg) :
            u ∈ (F[j₀.val]).map Prod.fst := by
          simp only [stageCoords, List.mem_filterMap] at hu
          obtain ⟨p, _, hget⟩ := hu
          by_cases hlt : p.1.val < (F[j₀.val]).length
          · simp only [hlt, ↓reduceDIte, Option.some.injEq] at hget
            subst hget
            exact List.mem_map_of_mem (List.getElem_mem _)
          · simp [hlt] at hget
        rw [Bool.eq_iff_iff]
        simp only [termPred, decide_eq_true_iff]
        refine forall_congr' fun a => and_congr ?_ (imp_congr_right fun _ => ?_)
        · exact imp_congr_right fun _ => hfal_eq _
        · refine and_congr (not_congr (hfal_eq _)) (and_congr ?_ ?_)
          · refine forall_congr' fun u => imp_congr_right fun hu => ?_
            simp [compRestriction_apply, hlr u (hsc_mem hu)]
          · refine imp_congr_right fun _ => forall_congr' fun pos => ?_
            have hu : ((F[j₀.val])[pos.val]).1 ∈ (F[j₀.val]).map Prod.fst :=
              List.mem_map_of_mem (List.getElem_mem _)
            simp [compRestriction_apply, hlr _ hu]
      obtain ⟨φ_j, hlen_j, hev_j⟩ := exists_cnf_of_dependsOn B (termPred j₀) hdep
      exact ⟨φ_j, hlen_j.trans (Nat.pow_le_pow_right (by omega) hcardB), hev_j⟩
    choose φs hφs_len hφs_ev using hex_j
    let Ψ : CNF (ι × Fin (q + 1)) := (List.finRange F.length).flatMap φs
    refine ⟨Ψ, ?_, ?_⟩
    · have hsum_le : ((List.finRange F.length).map (fun j₀ => (φs j₀).length)).sum ≤
          F.length * 2 ^ (t * (q + 1)) := by
        have := List.sum_le_length_nsmul ((List.finRange F.length).map fun j₀ => (φs j₀).length)
          (2 ^ (t * (q + 1))) (by
            intro x hx
            rw [List.mem_map] at hx
            obtain ⟨j₀, _, rfl⟩ := hx
            exact hφs_len j₀)
        simpa [List.length_map, List.length_finRange] using this
      have hlenΨ : Ψ.length =
          ((List.finRange F.length).map (fun j₀ => (φs j₀).length)).sum := by
        simp [Ψ, List.length_flatMap]
      exact (hlenΨ.trans_le hsum_le).trans (Nat.mul_le_mul_right _ hFM)
    · intro r
      rw [Bool.eq_iff_iff, CNF.eval_flatMap_eq_true_iff, decide_eq_true_iff,
        ← compRestriction_empty_left (liftRestriction q r),
        validPath_iff_forall_stage F stages idx PartialAssignment.empty (liftRestriction q r) hlen]
      simp only [List.mem_finRange, true_implies, hφs_ev, termPred, decide_eq_true_iff]
      constructor
      · intro hall a
        obtain ⟨hs_ne, hs_nd, hs_bnd⟩ := hstat a
        let j := idx[a.val]'(a.isLt.trans_eq hlen.symm)
        have hja := (hall j a).2 rfl
        exact ⟨fun j' hj' => (hall j' a).1 hj', hja.1, hs_ne, hs_nd, hs_bnd, hja.2.1, hja.2.2⟩
      · intro hall j₀ a
        obtain ⟨hmin, hnf, _, _, _, hfree, hcov⟩ := hall a
        refine ⟨fun hj => hmin j₀ hj, ?_⟩
        rintro rfl
        exact ⟨hnf, hfree, hcov⟩
  · refine ⟨[[]], ?_, ?_⟩
    · have h1 : 1 ≤ 2 ^ (t * (q + 1)) := Nat.one_le_pow _ 2 (by omega)
      exact Nat.mul_pos hM1 h1
    · intro r
      have hnv : ¬ ValidPath F (liftRestriction q r) stages idx := fun hvp => by
        rw [← compRestriction_empty_left (liftRestriction q r),
          validPath_iff_forall_stage F stages idx _ _ hlen] at hvp
        exact hstat fun a => ⟨(hvp a).2.2.1, (hvp a).2.2.2.1, (hvp a).2.2.2.2.1⟩
      simp [CNF.eval_cons, CNF.eval_nil, Clause.eval_nil, hnv]

/-! ### Sharp and standard Trevisan–Xue derandomized switching lemmas -/

/-- **Sharp Trevisan–Xue Derandomized Switching Lemma (DNF form)**:
For any `t`-DNF `F₀` of at most `M` terms on `ι`, block parameter `q ≥ 1`, depth threshold `s`,
and distribution `E` on `ι × Fin (q + 1) → Bool` that `ε`-fools all CNFs of at most
`M * 2 ^ (t * (q + 1))` clauses, the probability under `r ~ E` that
`DecisionTree.complexity (fun x => DNF.eval ((liftRestriction q r).fill x) F₀) > s` is at most
`(2 * t / (2 ^ q - 1)) * (8 * t / (2 ^ q - 1)) ^ s + ε * (4 * t * M) ^ (s + 1)`. -/
theorem derandomized_switching_lemma_dnf_sharp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q M t s : ℕ} (hq : 1 ≤ q) {ε : ℝ}
    {E : PMF (ι × Fin (q + 1) → Bool)}
    (hE : ∀ ψ : CNF (ι × Fin (q + 1)), ψ.length ≤ M * 2 ^ (t * (q + 1)) →
      |acceptProb E ψ.eval - unifAcceptProb ψ.eval| ≤ ε)
    (F₀ : DNF ι) (hM : F₀.length ≤ M) (ht : ∀ T ∈ F₀, T.length ≤ t) :
    acceptProb E (fun r =>
      decide (s < DecisionTree.complexity (fun x =>
        DNF.eval ((liftRestriction q r).fill x) F₀))) ≤
      (2 * (t : ℝ) / ((2 : ℝ) ^ q - 1)) * (8 * (t : ℝ) / ((2 : ℝ) ^ q - 1)) ^ s +
        ε * (4 * (t : ℝ) * (M : ℝ)) ^ (s + 1) := by
  classical
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hE [] (by simp))
  have h2q_gt1 : (1 : ℝ) < (2 : ℝ) ^ q := one_lt_pow₀ (by norm_num) (by omega)
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ q - 1 := by linarith
  obtain ⟨hFM, hFclean, hFev⟩ := cleanDNF_spec F₀ hM ht
  let F := cleanDNF F₀
  simp_rw [← hFev]
  change acceptProb E (fun r => decide (s < DecisionTree.complexity (fun x =>
    DNF.eval ((liftRestriction q r).fill x) F))) ≤ _
  by_cases hF_nil : F = []
  · rw [acceptProb_eq_zero_of_forall E fun r => by
      have hc0 : DecisionTree.complexity (fun x =>
          DNF.eval ((liftRestriction q r).fill x) F) = 0 := by
        rw [hF_nil]; exact DecisionTree.complexity_eq_zero_iff.2 fun _ _ => rfl
      simp [hc0]]
    positivity
  · have hM1 : 1 ≤ M := (List.length_pos_iff.2 hF_nil).trans_le hFM
    by_cases ht0 : t = 0
    · rw [acceptProb_eq_zero_of_forall E fun r => by
        have hc0 : DecisionTree.complexity (fun x =>
            DNF.eval ((liftRestriction q r).fill x) F) = 0 := by
          apply DecisionTree.complexity_eq_zero_iff.2; intro x y
          rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff, DNF.eval_eq_true_iff]
          refine exists_congr fun T => and_congr_right fun hT => ?_
          have hT0 := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero
            ((hFclean T hT).1.trans (by omega)))
          simp [hT0]
        simp [hc0]]
      positivity
    · have ht1 : 1 ≤ t := by omega
      have hcov_r (r : ι × Fin (q + 1) → Bool)
          (hbad : s < DecisionTree.complexity (fun x =>
            DNF.eval ((liftRestriction q r).fill x) F)) :
          ∃ (sh : RawShape t s) (idx : Fin (toStages sh).length → Fin F.length),
            ValidPath F (liftRestriction q r) (toStages sh) (List.ofFn idx) := by
        by_contra hnone
        push Not at hnone
        have hle := complexity_le_of_forall_not_validPath F hFclean s (liftRestriction q r)
          fun stages idxL hne hmem_ne hfl hvp => by
            have hvp_z : ValidPath F (liftRestriction q r) (zeroLastStage stages) idxL :=
              (validPath_zeroLastStage F).2 hvp
            obtain ⟨sh, hsh⟩ := exists_rawShape_of_stages stages hne hmem_ne hfl
            rw [← hsh] at hvp_z
            have hlen_eq : idxL.length = (toStages sh).length := validPath_length_eq F hvp_z
            let idxFn : Fin (toStages sh).length → Fin F.length :=
              fun i => idxL[i.val]'(by omega)
            have hofFn : List.ofFn idxFn = idxL := by
              apply List.ext_getElem (by simp [hlen_eq])
              intro i h1 h2
              simp [idxFn]
            rw [← hofFn] at hvp_z
            exact hnone sh idxFn hvp_z
        exact absurd hle (not_le_of_gt hbad)
      have hex_cnf : ∀ (sh : RawShape t s) (idx : Fin (toStages sh).length → Fin F.length),
          ∃ Ψ : CNF (ι × Fin (q + 1)),
            Ψ.length ≤ M * 2 ^ (t * (q + 1)) ∧
            ∀ r : ι × Fin (q + 1) → Bool,
              Ψ.eval r = decide (ValidPath F (liftRestriction q r) (toStages sh) (List.ofFn idx)) :=
        fun sh idx => exists_validPath_cnf hM1 F hFM hFclean (toStages sh) (List.ofFn idx) (by simp)
      choose Ψs hΨs_len hΨs_ev using hex_cnf
      have hind_le (r : ι × Fin (q + 1) → Bool) :
          bitVal ℝ (decide (s < DecisionTree.complexity (fun x =>
            DNF.eval ((liftRestriction q r).fill x) F))) ≤
          ∑ sh : RawShape t s, ∑ idx : Fin (toStages sh).length → Fin F.length,
            bitVal ℝ ((Ψs sh idx).eval r) := by
        by_cases hbad : s < DecisionTree.complexity (fun x =>
            DNF.eval ((liftRestriction q r).fill x) F)
        · obtain ⟨sh₀, idx₀, hvp₀⟩ := hcov_r r hbad
          have h1 : bitVal ℝ (decide (s < DecisionTree.complexity (fun x =>
              DNF.eval ((liftRestriction q r).fill x) F))) = 1 := by simp [hbad, bitVal]
          have hterm1 : bitVal ℝ ((Ψs sh₀ idx₀).eval r) = 1 := by
            simp [hΨs_ev, hvp₀, bitVal]
          rw [h1, ← hterm1]
          have hs1 := single_le_sum (f := fun idx : Fin (toStages sh₀).length → Fin F.length =>
            bitVal ℝ ((Ψs sh₀ idx).eval r))
            (fun _ _ => by simp only [bitVal]; split_ifs <;> norm_num) (mem_univ idx₀)
          refine hs1.trans ?_
          exact single_le_sum (f := fun sh : RawShape t s =>
            ∑ idx : Fin (toStages sh).length → Fin F.length, bitVal ℝ ((Ψs sh idx).eval r))
            (fun _ _ => Finset.sum_nonneg fun _ _ => by simp only [bitVal]; split_ifs <;> norm_num)
            (mem_univ sh₀)
        · have h0 : bitVal ℝ (decide (s < DecisionTree.complexity (fun x =>
              DNF.eval ((liftRestriction q r).fill x) F))) = 0 := by simp [hbad, bitVal]
          rw [h0]
          exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
            simp only [bitVal]; split_ifs <;> norm_num
      have hstep1 : acceptProb E (fun r =>
          decide (s < DecisionTree.complexity (fun x =>
            DNF.eval ((liftRestriction q r).fill x) F))) ≤
          ∑ sh : RawShape t s, ∑ idx : Fin (toStages sh).length → Fin F.length,
            acceptProb E (Ψs sh idx).eval := by
        simp_rw [acceptProb_eq_sum]
        calc ∑ r, (E r).toReal * bitVal ℝ (decide (s < DecisionTree.complexity (fun x =>
                DNF.eval ((liftRestriction q r).fill x) F)))
            ≤ ∑ r, (E r).toReal * ∑ sh : RawShape t s,
                ∑ idx : Fin (toStages sh).length → Fin F.length,
                  bitVal ℝ ((Ψs sh idx).eval r) :=
              Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hind_le r)
                ENNReal.toReal_nonneg
          _ = ∑ sh : RawShape t s, ∑ idx : Fin (toStages sh).length → Fin F.length,
                ∑ r, (E r).toReal * bitVal ℝ ((Ψs sh idx).eval r) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun sh _ => Finset.sum_comm
      have hstep2 : ∀ sh : RawShape t s,
          (∑ idx : Fin (toStages sh).length → Fin F.length, acceptProb E (Ψs sh idx).eval) ≤
            (2 / ((2 : ℝ) ^ q - 1)) ^ (s + 1) + ε * (M : ℝ) ^ (s + 1) := by
        intro sh
        have hfool_each (idx : Fin (toStages sh).length → Fin F.length) :
            acceptProb E (Ψs sh idx).eval ≤
              unifAcceptProb (fun r => decide (ValidPath F (liftRestriction q r)
                (toStages sh) (List.ofFn idx))) + ε := by
          have habs := hE (Ψs sh idx) (hΨs_len sh idx)
          have hle := (le_abs_self _).trans habs
          have hu_eq : unifAcceptProb (Ψs sh idx).eval =
              unifAcceptProb (fun r => decide (ValidPath F (liftRestriction q r)
                (toStages sh) (List.ofFn idx))) := by
            simp_rw [unifAcceptProb_eq_expect]
            simp_rw [hΨs_ev]
          linarith
        have hcard_idx : (Fintype.card (Fin (toStages sh).length → Fin F.length) : ℝ) ≤
            (M : ℝ) ^ (s + 1) := by
          have hnat : Fintype.card (Fin (toStages sh).length → Fin F.length) ≤ M ^ (s + 1) := by
            rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
            calc F.length ^ (toStages sh).length
                ≤ M ^ (toStages sh).length := Nat.pow_le_pow_left hFM _
              _ ≤ M ^ (s + 1) := Nat.pow_le_pow_right hM1 (length_toStages_le sh)
          exact_mod_cast hnat
        calc ∑ idx, acceptProb E (Ψs sh idx).eval
            ≤ ∑ idx, (unifAcceptProb (fun r => decide (ValidPath F (liftRestriction q r)
                (toStages sh) (List.ofFn idx))) + ε) :=
              Finset.sum_le_sum fun idx _ => hfool_each idx
          _ = (∑ idx, unifAcceptProb (fun r => decide (ValidPath F (liftRestriction q r)
                (toStages sh) (List.ofFn idx)))) +
                (Fintype.card (Fin (toStages sh).length → Fin F.length) : ℝ) * ε := by
              rw [Finset.sum_add_distrib, Finset.sum_const, card_univ, nsmul_eq_mul]
          _ ≤ (2 / ((2 : ℝ) ^ q - 1)) ^ (s + 1) + ε * (M : ℝ) ^ (s + 1) := by
              have hunif_sh := unif_sum_validPath_le hq F hFclean (toStages sh)
              rw [length_flatten_toStages sh] at hunif_sh
              have hmul_le : (Fintype.card (Fin (toStages sh).length → Fin F.length) : ℝ) * ε ≤
                  (M : ℝ) ^ (s + 1) * ε := mul_le_mul_of_nonneg_right hcard_idx hε0
              linarith
      have hcard_sh : (Fintype.card (RawShape t s) : ℝ) = (t : ℝ) ^ (s + 1) * 4 ^ s := by
        have hnat : Fintype.card (RawShape t s) = t ^ (s + 1) * 4 ^ s := by
          dsimp only [RawShape]
          rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, ← mul_pow, Fintype.card_fin]
          rfl
        exact_mod_cast hnat
      calc acceptProb E (fun r => decide (s < DecisionTree.complexity (fun x =>
              DNF.eval ((liftRestriction q r).fill x) F)))
          ≤ ∑ sh : RawShape t s, ((2 / ((2 : ℝ) ^ q - 1)) ^ (s + 1) + ε * (M : ℝ) ^ (s + 1)) :=
            hstep1.trans (Finset.sum_le_sum fun sh _ => hstep2 sh)
        _ = (Fintype.card (RawShape t s) : ℝ) *
              ((2 / ((2 : ℝ) ^ q - 1)) ^ (s + 1) + ε * (M : ℝ) ^ (s + 1)) := by
            rw [Finset.sum_const, card_univ, nsmul_eq_mul]
        _ ≤ (2 * (t : ℝ) / ((2 : ℝ) ^ q - 1)) * (8 * (t : ℝ) / ((2 : ℝ) ^ q - 1)) ^ s +
              ε * (4 * (t : ℝ) * (M : ℝ)) ^ (s + 1) := by
            rw [hcard_sh, mul_add]
            have htermA : (t : ℝ) ^ (s + 1) * 4 ^ s * (2 / ((2 : ℝ) ^ q - 1)) ^ (s + 1) =
                (2 * (t : ℝ) / ((2 : ℝ) ^ q - 1)) * (8 * (t : ℝ) / ((2 : ℝ) ^ q - 1)) ^ s := by
              rw [pow_succ (t : ℝ) s, pow_succ (2 / ((2 : ℝ) ^ q - 1)) s, div_pow, div_pow]
              field_simp [hden_pos.ne']
              rw [← mul_pow, ← mul_pow]; congr 1; ring
            have htermB : (t : ℝ) ^ (s + 1) * 4 ^ s * (ε * (M : ℝ) ^ (s + 1)) ≤
                ε * (4 * (t : ℝ) * (M : ℝ)) ^ (s + 1) := by
              have h4 : (4 : ℝ) ^ s ≤ (4 : ℝ) ^ (s + 1) :=
                pow_le_pow_right₀ (by norm_num) (Nat.le_succ s)
              calc (t : ℝ) ^ (s + 1) * 4 ^ s * (ε * (M : ℝ) ^ (s + 1))
                  ≤ (t : ℝ) ^ (s + 1) * (4 : ℝ) ^ (s + 1) * (ε * (M : ℝ) ^ (s + 1)) := by gcongr
                _ = ε * (4 * (t : ℝ) * (M : ℝ)) ^ (s + 1) := by ring
            linarith

/-- **Sharp Trevisan–Xue Derandomized Switching Lemma (CNF form)**:
For any `t`-CNF `C` of at most `M` clauses on `ι`, block parameter `q ≥ 1`, depth threshold `s`,
and distribution `E` on `ι × Fin (q + 1) → Bool` that `ε`-fools all CNFs of at most
`M * 2 ^ (t * (q + 1))` clauses, the probability under `r ~ E` that
`DecisionTree.complexity (fun x => CNF.eval ((liftRestriction q r).fill x) C) > s` is at most
`(2 * t / (2 ^ q - 1)) * (8 * t / (2 ^ q - 1)) ^ s + ε * (4 * t * M) ^ (s + 1)`. -/
theorem derandomized_switching_lemma_sharp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q M t s : ℕ} (hq : 1 ≤ q) {ε : ℝ}
    {E : PMF (ι × Fin (q + 1) → Bool)}
    (hE : ∀ ψ : CNF (ι × Fin (q + 1)), ψ.length ≤ M * 2 ^ (t * (q + 1)) →
      |acceptProb E ψ.eval - unifAcceptProb ψ.eval| ≤ ε)
    (C : CNF ι) (hM : C.length ≤ M) (ht : ∀ c ∈ C, c.length ≤ t) :
    acceptProb E (fun r =>
      decide (s < DecisionTree.complexity (fun x =>
        CNF.eval ((liftRestriction q r).fill x) C))) ≤
      (2 * (t : ℝ) / ((2 : ℝ) ^ q - 1)) * (8 * (t : ℝ) / ((2 : ℝ) ^ q - 1)) ^ s +
        ε * (4 * (t : ℝ) * (M : ℝ)) ^ (s + 1) := by
  have hneg_len : C.negate.length ≤ M := by simpa [CNF.negate] using hM
  have hneg_w : ∀ T ∈ C.negate, T.length ≤ t := fun T hT => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hT
    simpa [Clause.length_negate] using ht c hc
  have hcomp_eq (r : ι × Fin (q + 1) → Bool) :
      DecisionTree.complexity (fun x => CNF.eval ((liftRestriction q r).fill x) C) =
        DecisionTree.complexity (fun x => DNF.eval ((liftRestriction q r).fill x) C.negate) := by
    rw [show (fun x => DNF.eval ((liftRestriction q r).fill x) C.negate) =
      fun x => !CNF.eval ((liftRestriction q r).fill x) C from funext fun x => CNF.eval_negate _ C,
      DecisionTree.complexity_not]
  simp_rw [hcomp_eq]
  exact derandomized_switching_lemma_dnf_sharp hq hE C.negate hneg_len hneg_w

private theorem four_mul_le_four_pow : ∀ t : ℕ, 1 ≤ t → 4 * t ≤ 4 ^ t
  | 0, h => absurd h (by omega)
  | 1, _ => by omega
  | t + 2, _ => by
    have ih := four_mul_le_four_pow (t + 1) (by omega)
    have h1 := Nat.one_le_pow (t + 1) 4 (by omega)
    have hpow : 4 ^ (t + 2) = 4 * 4 ^ (t + 1) := by ring
    omega

/-- **The Trevisan–Xue Derandomized Switching Lemma**:
Let `C` be a `t`-CNF (`t ≥ 1`) of at most `M` (`M ≥ 1`) clauses on `ι`, let `s ≥ 1` and `q ≥ 1`,
and let `E` be a distribution on `ι × Fin (q + 1) → Bool` that `ε`-fools all CNFs of at most
`M * 2 ^ (t * (q + 1))` clauses. Then
`Pr_{r ~ E}[complexity (C|_{liftRestriction q r}) > s] ≤
  2 ^ (s + t + 1) * (5 * t / 2 ^ q) ^ s + ε * 2 ^ ((s + 1) * (2 * t + log₂ M))`. -/
theorem derandomized_switching_lemma {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q M t s : ℕ} (hq : 1 ≤ q) (hM1 : 1 ≤ M) (ht1 : 1 ≤ t) {ε : ℝ}
    {E : PMF (ι × Fin (q + 1) → Bool)}
    (hE : ∀ ψ : CNF (ι × Fin (q + 1)), ψ.length ≤ M * 2 ^ (t * (q + 1)) →
      |acceptProb E ψ.eval - unifAcceptProb ψ.eval| ≤ ε)
    (C : CNF ι) (hM : C.length ≤ M) (ht : ∀ c ∈ C, c.length ≤ t) :
    acceptProb E (fun r =>
      decide (s < DecisionTree.complexity (fun x =>
        CNF.eval ((liftRestriction q r).fill x) C))) ≤
      (2 : ℝ) ^ (s + t + 1) * (5 * (t : ℝ) / (2 : ℝ) ^ q) ^ s +
        ε * (2 : ℝ) ^ (((s + 1 : ℕ) : ℝ) * (2 * (t : ℝ) + Real.logb 2 M)) := by
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hE [] (by simp))
  have hM_pos : (0 : ℝ) < M := by positivity
  have herr_le : ε * (4 * (t : ℝ) * (M : ℝ)) ^ (s + 1) ≤
      ε * (2 : ℝ) ^ (((s + 1 : ℕ) : ℝ) * (2 * (t : ℝ) + Real.logb 2 M)) := by
    refine mul_le_mul_of_nonneg_left ?_ hε0
    have h4t : 4 * (t : ℝ) ≤ (2 : ℝ) ^ (2 * (t : ℝ)) := by
      have hn : 4 * (t : ℝ) ≤ (4 : ℝ) ^ t := by exact_mod_cast four_mul_le_four_pow t ht1
      refine hn.trans_eq ?_
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_natCast ((2 : ℝ) ^ (2 : ℝ)),
        ← Real.rpow_mul (by norm_num)]
    have hbase : 4 * (t : ℝ) * (M : ℝ) ≤ (2 : ℝ) ^ (2 * (t : ℝ) + Real.logb 2 M) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hM_pos]
      exact mul_le_mul_of_nonneg_right h4t hM_pos.le
    exact (pow_le_pow_left₀ (by positivity) hbase (s + 1)).trans_eq
      (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm])
  have hrhs_unif_rewrite : (2 : ℝ) ^ (s + t + 1) * (5 * (t : ℝ) / (2 : ℝ) ^ q) ^ s =
      (2 : ℝ) ^ (t + 1) * (10 * (t : ℝ) / (2 : ℝ) ^ q) ^ s := by
    rw [show (2 : ℝ) ^ (s + t + 1) = (2 : ℝ) ^ (t + 1) * (2 : ℝ) ^ s by
      rw [← pow_add]; congr 1; omega, mul_assoc, ← mul_pow]
    congr 2
    ring
  by_cases hsmall : 2 ^ q ≤ 10 * t
  · have hprob_le1 := acceptProb_le_one E fun r =>
      decide (s < DecisionTree.complexity fun x => CNF.eval ((liftRestriction q r).fill x) C)
    have h10 : 1 ≤ 10 * (t : ℝ) / (2 : ℝ) ^ q :=
      (one_le_div (by positivity)).2 (by exact_mod_cast hsmall)
    have hpow1 : 1 ≤ (10 * (t : ℝ) / (2 : ℝ) ^ q) ^ s := one_le_pow₀ h10
    have h2t : (1 : ℝ) ≤ (2 : ℝ) ^ (t + 1) := one_le_pow₀ (by norm_num)
    have hge1 : 1 ≤ (2 : ℝ) ^ (s + t + 1) * (5 * (t : ℝ) / (2 : ℝ) ^ q) ^ s := by
      rw [hrhs_unif_rewrite]; nlinarith
    have herr_nonneg : 0 ≤ ε * (2 : ℝ) ^ (((s + 1 : ℕ) : ℝ) * (2 * (t : ℝ) + Real.logb 2 M)) :=
      by positivity
    linarith
  · push Not at hsmall
    have hq4 : 4 ≤ q := by
      have h10 : 10 < 2 ^ q := lt_of_le_of_lt (by omega : 10 ≤ 10 * t) hsmall
      by_contra hlt4; interval_cases q <;> omega
    have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ q := by
      exact_mod_cast (show 16 = 2 ^ 4 by norm_num) ▸ Nat.pow_le_pow_right (by omega) hq4
    have h10_sub : 10 * (t : ℝ) ≤ (2 : ℝ) ^ q - 1 := by
      have hr : 10 * (t : ℝ) + 1 ≤ (2 : ℝ) ^ q := by exact_mod_cast hsmall
      linarith
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ q - 1 := by linarith
    have hfac1 : 2 * (t : ℝ) / ((2 : ℝ) ^ q - 1) ≤ (2 : ℝ) ^ (t + 1) :=
      ((div_le_one hden_pos).2 (by linarith)).trans (one_le_pow₀ (by norm_num))
    have hfac2 : 8 * (t : ℝ) / ((2 : ℝ) ^ q - 1) ≤ 10 * (t : ℝ) / (2 : ℝ) ^ q := by
      rw [div_le_div_iff₀ hden_pos (by positivity)]
      nlinarith
    have hunif_le :
        (2 * (t : ℝ) / ((2 : ℝ) ^ q - 1)) * (8 * (t : ℝ) / ((2 : ℝ) ^ q - 1)) ^ s ≤
          (2 : ℝ) ^ (s + t + 1) * (5 * (t : ℝ) / (2 : ℝ) ^ q) ^ s := by
      rw [hrhs_unif_rewrite]
      exact mul_le_mul hfac1 (pow_le_pow_left₀ (by positivity) hfac2 s)
        (by positivity) (by positivity)
    exact (derandomized_switching_lemma_sharp hq hE C hM ht).trans
      (add_le_add hunif_le herr_le)

-- Private non-vacuity check on a 1-clause 1-CNF under the uniform distribution
example : acceptProb (Cslib.Probability.PMF.uniformOfFintype (Fin 1 × Fin 2 → Bool))
    (fun r => decide (1 < DecisionTree.complexity (fun x =>
      CNF.eval ((liftRestriction 1 r).fill x) [[(0, true)]]))) ≤
    (2 : ℝ) ^ (1 + 1 + 1) * (5 * ((1 : ℕ) : ℝ) / (2 : ℝ) ^ 1) ^ 1 +
      0 * (2 : ℝ) ^ (((1 + 1 : ℕ) : ℝ) * (2 * ((1 : ℕ) : ℝ) + Real.logb 2 (1 : ℕ))) := by
  refine derandomized_switching_lemma (q := 1) (M := 1) (t := 1) (s := 1) (ε := 0)
    le_rfl le_rfl le_rfl (fun ψ _ => ?_) [[(0, true)]] le_rfl (by simp)
  rw [acceptProb_eq_sum, unifAcceptProb_eq_expect, sum_uniformOfFintype_mul, sub_self, abs_zero]

end CslibFrontier.Circuit
