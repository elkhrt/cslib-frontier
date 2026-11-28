/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Allocation
public import CslibFrontier.Computability.WordRAM.ListOutput

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

/-!
# Word-RAM Clean-Memory Reductions and Uninspected-Slot Lower Bounds

General `Cslib.WordRAM` (`Basis.standard`) combinators for deterministic read/write footprint
lower bounds and clean-memory sequential program composition:

1. **Determinism, read/write footprint bounds, and uninspected-slot indistinguishability**:
   - `runs_halt_unique`: deterministic halting runs reach a unique pre-halt state, output, and step
     count.
   - `exists_readSet_mem_eq_of_runs`, `exists_readSet_of_runs`, `exists_readSet_of_executes`: an
     `n`-instruction halting execution inspects strictly fewer than `n` memory cells.
   - `executes_eq_of_disjoint_blocks`: pigeonhole indistinguishability on pairwise-disjoint input
     blocks when `n ≤ M`.
   - `exists_writeSet_of_runs`, `nonzero_output_le_length_add_steps`: output-sparsity lower bound
     for `ExecutesList`.
2. **Clean-memory relocation and sequential flat-program pipelines**:
   - `shiftDownAndClear`, `cleanResetCode`: in-place downward array relocation, trailing-memory
     clearing, and register zeroing that reconstruct `Data.init out` on the nose.
   - `composeCleanProg`, `executes_cleanReduction`: sequential composition of a structured
     `Code .standard R` preprocessing reduction with an arbitrary flat `Program .standard r`.
   - `redirectHalts`, `composeCleanListPipe`, `executes_cleanListPipe`, `composeCleanScalarPipe`,
     `executes_cleanScalarPipe`: three-stage `pre → sub → post` pipelines for list-valued and
     scalar-valued flat subroutines.
-/

public section

namespace CslibFrontier.Computability.WordRAM

open Cslib Cslib.WordRAM Finset

/-! ### 1. Determinism, Memory Read/Write Footprints, and Uninspected-Slot Bounds -/

/-- Deterministic halting runs of a Word-RAM program from the same initial state reach the exact
same pre-halt state, halting value, and step count. -/
theorem runs_halt_unique {B : Basis} {r w m₁ m₂ v₁ v₂ : ℕ} {p : Program B r}
    {s t₁ t₂ : State r}
    (hr₁ : Runs w p s t₁ m₁) (hh₁ : step w p t₁ = .halt v₁)
    (hr₂ : Runs w p s t₂ m₂) (hh₂ : step w p t₂ = .halt v₂) :
    t₁ = t₂ ∧ v₁ = v₂ ∧ m₁ = m₂ := by
  induction hr₁ using Relation.RelatesInSteps.head_induction_on generalizing t₂ m₂ with
  | hrefl =>
    cases hr₂ using Relation.RelatesInSteps.head_induction_on with
    | hrefl =>
      rw [hh₁] at hh₂
      cases hh₂
      exact ⟨rfl, rfl, rfl⟩
    | hhead hstep₂ _ =>
      unfold Next at hstep₂
      rw [hh₁] at hstep₂
      cases hstep₂
  | @hhead a c₁ m₁ hstep₁ _ ih =>
    cases hr₂ using Relation.RelatesInSteps.head_induction_on with
    | hrefl =>
      unfold Next at hstep₁
      rw [hh₂] at hstep₁
      cases hstep₁
    | @hhead _ c₂ m₂ hstep₂ hr₂' =>
      unfold Next at hstep₁ hstep₂
      rw [hstep₁] at hstep₂
      cases hstep₂
      obtain ⟨ht, hv, hm⟩ := ih hr₂' hh₂
      exact ⟨ht, hv, congrArg Nat.succ hm⟩

/-- A deterministic `m`-step Word-RAM run reads at most `m` memory addresses: any alternative
initial memory `mem'` agreeing with `s.data.mem` on those `≤ m` addresses reaches the exact same
program counter and register file after `m` steps, and preserves agreement on every cell where
`mem'` agreed initially with `s.data.mem`. -/
theorem exists_readSet_mem_eq_of_runs {B : Basis} {r w m : ℕ} {p : Program B r} {s t : State r}
    (h : Runs w p s t m) :
    ∃ S : Finset ℕ, S.card ≤ m ∧
      ∀ mem' : ℕ → ℕ, (∀ a ∈ S, mem' a = s.data.mem a) →
        ∃ mem'' : ℕ → ℕ,
          Runs w p ⟨s.pc, ⟨s.data.regs, mem'⟩⟩ ⟨t.pc, ⟨t.data.regs, mem''⟩⟩ m ∧
          ∀ addr, mem' addr = s.data.mem addr → mem'' addr = t.data.mem addr := by
  classical
  induction h using Relation.RelatesInSteps.head_induction_on with
  | hrefl =>
    exact ⟨∅, Nat.zero_le _, fun mem' _ ↦ ⟨mem', .refl _, fun _ hEq ↦ hEq⟩⟩
  | @hhead a c m hstep _ ih =>
    obtain ⟨Sc, hSc_card, hSc⟩ := ih
    unfold Next step at hstep
    cases hp : p[a.pc]? with
    | none => simp [hp] at hstep
    | some ins =>
      rw [hp] at hstep
      cases ins with
      | halt _ => simp at hstep
      | rand _ _ => simp at hstep
      | jump target =>
        cases hstep
        refine ⟨Sc, hSc_card.trans (Nat.le_succ m), fun mem' hmem' ↦ ?_⟩
        obtain ⟨mem'', hrun, hdiff⟩ := hSc mem' hmem'
        exact ⟨mem'', hrun.head _ _ _ m (step_jump hp), hdiff⟩
      | branch cond target =>
        cases hstep
        refine ⟨Sc, hSc_card.trans (Nat.le_succ m), fun mem' hmem' ↦ ?_⟩
        have hcond : cond.Holds ⟨a.data.regs, mem'⟩ ↔ cond.Holds a.data := by
          cases cond <;> rfl
        obtain ⟨mem'', hrun, hdiff⟩ := hSc mem' hmem'
        refine ⟨mem'', hrun.head _ _ _ m ?_, hdiff⟩
        simpa only [Next, hcond] using step_branch (w := w) (s := ⟨a.pc, ⟨a.data.regs, mem'⟩⟩) hp
      | op o =>
        cases o with
        | const d v =>
          simp only [Op.eval_const] at hstep
          cases hput : a.data.put w d v with
          | none => simp [hput] at hstep
          | some x =>
            rw [hput] at hstep
            cases hstep
            obtain ⟨hfit, rfl⟩ := Data.put_eq_some.mp hput
            refine ⟨Sc, hSc_card.trans (Nat.le_succ m), fun mem' hmem' ↦ ?_⟩
            obtain ⟨mem'', hrun, hdiff⟩ := hSc mem' hmem'
            exact ⟨mem'', hrun.head _ _ _ m
              (step_op (s := ⟨a.pc, ⟨a.data.regs, mem'⟩⟩) hp (Data.put_of_fits hfit)), hdiff⟩
        | copy d sReg =>
          simp only [Op.eval_copy] at hstep
          cases hstep
          refine ⟨Sc, hSc_card.trans (Nat.le_succ m), fun mem' hmem' ↦ ?_⟩
          obtain ⟨mem'', hrun, hdiff⟩ := hSc mem' hmem'
          exact ⟨mem'', hrun.head _ _ _ m
            (step_op (s := ⟨a.pc, ⟨a.data.regs, mem'⟩⟩) hp rfl), hdiff⟩
        | alu f d args =>
          cases hev : (Op.alu f d args).eval w a.data with
          | none => simp [hev] at hstep
          | some x =>
            simp only [hev] at hstep
            cases hstep
            obtain ⟨v, hinterp, hfit, rfl⟩ := Op.eval_alu_eq_some.mp hev
            refine ⟨Sc, hSc_card.trans (Nat.le_succ m), fun mem' hmem' ↦ ?_⟩
            obtain ⟨mem'', hrun, hdiff⟩ := hSc mem' hmem'
            exact ⟨mem'', hrun.head _ _ _ m (step_op (s := ⟨a.pc, ⟨a.data.regs, mem'⟩⟩) hp
              (Op.eval_alu_eq_some.mpr ⟨v, hinterp, hfit, rfl⟩)), hdiff⟩
        | load d addrReg =>
          simp only [Op.eval_load] at hstep
          cases hstep
          refine ⟨insert (a.data.regs addrReg) Sc,
            (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hSc_card 1),
            fun mem' hmem' ↦ ?_⟩
          have hread : mem' (a.data.regs addrReg) = a.data.mem (a.data.regs addrReg) :=
            hmem' _ (Finset.mem_insert_self _ _)
          obtain ⟨mem'', hrun, hdiff⟩ := hSc mem' fun addr haddr ↦
            hmem' addr (Finset.mem_insert_of_mem haddr)
          have hop : (Op.load (B := B) d addrReg).eval w ⟨a.data.regs, mem'⟩ =
              some ⟨Function.update a.data.regs d (a.data.mem (a.data.regs addrReg)), mem'⟩ := by
            simp [Op.eval_load, Data.set, hread]
          exact ⟨mem'', hrun.head _ _ _ m (step_op (s := ⟨a.pc, ⟨a.data.regs, mem'⟩⟩) hp hop),
            hdiff⟩
        | store addrReg valReg =>
          simp only [Op.eval_store] at hstep
          cases hstep
          refine ⟨Sc.erase (a.data.regs addrReg),
            (Finset.card_erase_le.trans hSc_card).trans (Nat.le_succ m),
            fun mem' hmem' ↦ ?_⟩
          obtain ⟨mem'', hrun, hdiff⟩ := hSc
            (Function.update mem' (a.data.regs addrReg) (a.data.regs valReg)) fun addr haddr ↦ by
              by_cases hEq : addr = a.data.regs addrReg
              · subst hEq; simp
              · simp [Function.update_of_ne hEq, hmem' addr (Finset.mem_erase.mpr ⟨hEq, haddr⟩)]
          refine ⟨mem'', hrun.head _ _ _ m (step_op (s := ⟨a.pc, ⟨a.data.regs, mem'⟩⟩) hp rfl),
            fun addr hEq ↦ hdiff addr ?_⟩
          by_cases hA : addr = a.data.regs addrReg
          · subst hA; simp
          · simp [Function.update_of_ne hA, hEq]

/-- A deterministic `m`-step Word-RAM run reads at most `m` memory addresses. -/
theorem exists_readSet_of_runs {B : Basis} {r w m : ℕ} {p : Program B r} {s t : State r}
    (h : Runs w p s t m) :
    ∃ S : Finset ℕ, S.card ≤ m ∧
      ∀ mem' : ℕ → ℕ, (∀ a ∈ S, mem' a = s.data.mem a) →
        ∃ mem'' : ℕ → ℕ,
          Runs w p ⟨s.pc, ⟨s.data.regs, mem'⟩⟩ ⟨t.pc, ⟨t.data.regs, mem''⟩⟩ m := by
  obtain ⟨S, hcard, hS⟩ := exists_readSet_mem_eq_of_runs h
  exact ⟨S, hcard, fun mem' hm ↦ let ⟨mem'', hr, _⟩ := hS mem' hm; ⟨mem'', hr⟩⟩

/-- A halting `n`-instruction execution reads strictly fewer than `n` memory cells: replacing
memory outside a set `S` of size `< n` preserves the exact halting output `v` and step count `n`. -/
theorem exists_readSet_of_executes {B : Basis} {r w v n : ℕ} {p : Program B r} {s : State r}
    (h : Executes w p s v n) :
    ∃ S : Finset ℕ, S.card < n ∧
      ∀ mem' : ℕ → ℕ, (∀ a ∈ S, mem' a = s.data.mem a) →
        Executes w p ⟨s.pc, ⟨s.data.regs, mem'⟩⟩ v n := by
  obtain ⟨t, m, hruns, hhalt, rfl⟩ := h
  obtain ⟨S, hScard, hS⟩ := exists_readSet_of_runs hruns
  refine ⟨S, Nat.lt_succ_of_le hScard, fun mem' hmem' ↦ ?_⟩
  obtain ⟨mem'', hrun'⟩ := hS mem' hmem'
  have hhalt' : step w p ⟨t.pc, ⟨t.data.regs, mem''⟩⟩ = .halt v := by
    unfold step at hhalt ⊢
    cases hp : p[t.pc]? with
    | none => simp [hp] at hhalt
    | some ins =>
      rw [hp] at hhalt
      cases ins with
      | halt i => exact hhalt
      | op o => cases ho : o.eval w t.data <;> simp [ho] at hhalt
      | _ => simp at hhalt
  exact ⟨⟨t.pc, ⟨t.data.regs, mem''⟩⟩, m, hrun', hhalt', rfl⟩

/-- Pigeonhole uninspected-block theorem: if a deterministic Word-RAM program halts in `n ≤ M`
instructions on `State.init inp` and `blocks : Fin M → Finset ℕ` is a pairwise-disjoint family of
input index blocks (`∀ i, ∀ idx ∈ blocks i, idx < inp.length`), then some block `i₀ : Fin M` is
completely uninspected, so modifying `inp` arbitrarily inside `blocks i₀` (preserving length)
produces the exact same halting output `v` in `n` instructions. -/
theorem executes_eq_of_disjoint_blocks {B : Basis} {r w v n M : ℕ} {p : Program B r}
    {inp : List ℕ} (hexec : Executes w p (.init inp) v n) (hn : n ≤ M)
    (blocks : Fin M → Finset ℕ)
    (hdisj : Pairwise fun i j : Fin M ↦ Disjoint (blocks i) (blocks j))
    (hin : ∀ i : Fin M, ∀ idx ∈ blocks i, idx < inp.length) :
    ∃ i₀ : Fin M, ∀ inp' : List ℕ, inp'.length = inp.length →
      (∀ idx < inp.length, idx ∉ blocks i₀ → inp'.getD idx 0 = inp.getD idx 0) →
      Executes w p (.init inp') v n := by
  classical
  have _ := hin
  obtain ⟨S, hScard, hS⟩ := exists_readSet_of_executes hexec
  let addrBlocks : Fin M → Finset ℕ := fun i ↦ (blocks i).image (· + 1)
  have hhit_lt : #(Finset.univ.filter fun i : Fin M ↦ ¬ Disjoint S (addrBlocks i)) < M := by
    let hit := Finset.univ.filter fun i : Fin M ↦ ¬ Disjoint S (addrBlocks i)
    have hsub : hit.biUnion (fun i ↦ S ∩ addrBlocks i) ⊆ S :=
      Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_left
    have hpw : (hit : Set (Fin M)).PairwiseDisjoint (fun i ↦ S ∩ addrBlocks i) := by
      intro i _ j _ hij
      refine Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right ?_
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp ha1
      obtain ⟨x2, hx2, hEq⟩ := Finset.mem_image.mp ha2
      have hxEq : x1 = x2 := by omega
      subst hxEq
      exact Finset.disjoint_left.mp (hdisj hij) hx1 hx2
    have hcard_le : hit.card ≤ (hit.biUnion fun i ↦ S ∩ addrBlocks i).card := by
      rw [Finset.card_biUnion hpw]
      calc hit.card = ∑ _i ∈ hit, 1 := by simp
        _ ≤ ∑ i ∈ hit, (S ∩ addrBlocks i).card := Finset.sum_le_sum fun i hi ↦ by
            obtain ⟨a, haS, haB⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
            exact Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨haS, haB⟩⟩
    exact (hcard_le.trans (Finset.card_le_card hsub)).trans_lt (hScard.trans_le hn)
  have hexists : ∃ i₀ : Fin M, Disjoint S (addrBlocks i₀) := by
    by_contra hall
    push Not at hall
    have heq : (Finset.univ.filter fun i : Fin M ↦ ¬ Disjoint S (addrBlocks i)) = Finset.univ :=
      Finset.eq_univ_of_forall fun i ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hall i⟩
    rw [heq, Finset.card_univ, Fintype.card_fin] at hhit_lt
    exact Nat.lt_irrefl M hhit_lt
  obtain ⟨i₀, hi₀⟩ := hexists
  refine ⟨i₀, fun inp' hlen hagree ↦ hS (Data.init inp' : Data r).mem fun a haS ↦ ?_⟩
  cases a with
  | zero => simp [State.init, Data.init_mem_zero, hlen]
  | succ idx =>
    simp only [State.init, Data.init_mem_succ]
    by_cases hlt : idx < inp.length
    · refine hagree idx hlt fun hmem ↦ ?_
      exact Finset.disjoint_left.mp hi₀ haS (Finset.mem_image_of_mem (· + 1) hmem)
    · have h1 : inp.length ≤ idx := Nat.le_of_not_lt hlt
      have h2 : inp'.length ≤ idx := hlen ▸ h1
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none h2, List.getElem?_eq_none h1]

/-- A deterministic `m`-step Word-RAM run modifies at most `m` memory cells. -/
theorem exists_writeSet_of_runs {B : Basis} {r w m : ℕ} {p : Program B r} {s t : State r}
    (h : Runs w p s t m) :
    ∃ W : Finset ℕ, W.card ≤ m ∧ ∀ a, a ∉ W → t.data.mem a = s.data.mem a := by
  classical
  induction h with
  | refl => exact ⟨∅, Nat.zero_le _, fun _ _ ↦ rfl⟩
  | tail u t k _ hstep ih =>
    obtain ⟨Wu, hWu_card, hWu⟩ := ih
    unfold Next step at hstep
    cases hp : p[u.pc]? with
    | none => simp [hp] at hstep
    | some ins =>
      rw [hp] at hstep
      cases ins with
      | halt _ => simp at hstep
      | rand _ _ => simp at hstep
      | jump _ =>
        cases hstep
        exact ⟨Wu, hWu_card.trans (Nat.le_succ k), hWu⟩
      | branch _ _ =>
        cases hstep
        exact ⟨Wu, hWu_card.trans (Nat.le_succ k), hWu⟩
      | op o =>
        cases o with
        | const d v =>
          simp only [Op.eval_const] at hstep
          cases hput : u.data.put w d v with
          | none => simp [hput] at hstep
          | some x =>
            rw [hput] at hstep
            cases hstep
            obtain ⟨_, rfl⟩ := Data.put_eq_some.mp hput
            exact ⟨Wu, hWu_card.trans (Nat.le_succ k), hWu⟩
        | copy _ _ =>
          simp only [Op.eval_copy] at hstep
          cases hstep
          exact ⟨Wu, hWu_card.trans (Nat.le_succ k), hWu⟩
        | load _ _ =>
          simp only [Op.eval_load] at hstep
          cases hstep
          exact ⟨Wu, hWu_card.trans (Nat.le_succ k), hWu⟩
        | alu f d args =>
          cases hev : (Op.alu f d args).eval w u.data with
          | none => simp [hev] at hstep
          | some x =>
            simp only [hev] at hstep
            cases hstep
            obtain ⟨_, _, _, rfl⟩ := Op.eval_alu_eq_some.mp hev
            exact ⟨Wu, hWu_card.trans (Nat.le_succ k), hWu⟩
        | store addrReg valReg =>
          simp only [Op.eval_store] at hstep
          cases hstep
          refine ⟨insert (u.data.regs addrReg) Wu,
            (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hWu_card 1),
            fun a ha ↦ ?_⟩
          have hne : a ≠ u.data.regs addrReg := fun hEq ↦ ha (hEq ▸ Finset.mem_insert_self _ _)
          have hnot : a ∉ Wu := fun hm ↦ ha (Finset.mem_insert_of_mem hm)
          simpa [Function.update_of_ne hne] using hWu a hnot

/-- Any `ExecutesList` run from `State.init inp` outputting a list `out` with `K` nonzero entries
requires at least `K - inp.length` instructions. -/
theorem nonzero_output_le_length_add_steps {B : Basis} {r w n : ℕ} {p : Program B r}
    {inp out : List ℕ} (h : ExecutesList w p (.init inp) out n) :
    #((Finset.range out.length).filter fun j ↦ out.getD j 0 ≠ 0) ≤ inp.length + n := by
  classical
  obtain ⟨t, m, v, hruns, _, hout, _, rfl⟩ := h
  obtain ⟨W, hWcard, hW⟩ := exists_writeSet_of_runs hruns
  let nz := (Finset.range out.length).filter fun j ↦ out.getD j 0 ≠ 0
  let low := nz.filter fun j ↦ v + 1 + j < inp.length + 1
  let high := nz.filter fun j ↦ inp.length + 1 ≤ v + 1 + j
  have hunion : nz = low ∪ high := by
    ext j
    simp only [nz, low, high, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hj ↦ (lt_or_ge (v + 1 + j) (inp.length + 1)).imp (⟨hj, ·⟩) (⟨hj, ·⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hlow_card : low.card ≤ inp.length := by
    have hinj : ∀ j₁ ∈ low, ∀ j₂ ∈ low, (v + 1 + j₁) - 1 = (v + 1 + j₂) - 1 → j₁ = j₂ := by
      intro j₁ _ j₂ _ hEq; omega
    have himg : low.image (fun j ↦ (v + 1 + j) - 1) ⊆ Finset.range inp.length := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hlt := (Finset.mem_filter.mp hj).2
      exact Finset.mem_range.mpr (by omega)
    calc low.card = (low.image fun j ↦ (v + 1 + j) - 1).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range inp.length).card := Finset.card_le_card himg
      _ = inp.length := Finset.card_range _
  have hhigh_card : high.card ≤ W.card := by
    have himg : high.image (fun j ↦ v + 1 + j) ⊆ W := by
      intro a ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hj_nz, hge⟩ := Finset.mem_filter.mp hj
      obtain ⟨hj_lt, hj_ne⟩ := Finset.mem_filter.mp hj_nz
      have hj_lt' : j < (outputList t.data.mem v).length := by
        simpa [hout] using Finset.mem_range.mp hj_lt
      have hmem_ne : t.data.mem (v + 1 + j) ≠ 0 := by
        have hget := getElem_outputList t.data.mem v j hj_lt'
        simp only [hout] at hget
        rw [← hget]
        simpa [List.getD_eq_getElem?_getD, Finset.mem_range.mp hj_lt] using hj_ne
      have hinit_zero : (Data.init inp : Data r).mem (v + 1 + j) = 0 := by
        have hsub : inp.length ≤ v + j := by omega
        have heq : v + 1 + j = (v + j) + 1 := by omega
        rw [heq, Data.init_mem_succ]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hsub]
      by_contra hnotW
      exact hmem_ne ((hW _ hnotW).trans hinit_zero)
    calc high.card = (high.image fun j ↦ v + 1 + j).card :=
          (Finset.card_image_of_injective _ fun _ _ h ↦ by omega).symm
      _ ≤ W.card := Finset.card_le_card himg
  calc nz.card ≤ low.card + high.card := hunion ▸ Finset.card_union_le low high
    _ ≤ inp.length + W.card := Nat.add_le_add hlow_card hhigh_card
    _ ≤ inp.length + (m + 1) := by omega

/-! ### 2. Clean-Memory Relocation and Flat-Program Sequential Composition -/

/-- Memory after copying `k` words downward from `src` to `0`. Because `0 ≤ src`, forward copying
`j = 0, 1, ..., k - 1` never overwrites unread source cells `src + j`, even when `k > src`. -/
def shiftDownPrefix (mem : ℕ → ℕ) (src k : ℕ) : ℕ → ℕ :=
  fun a ↦ if a < k then mem (src + a) else mem a

private lemma shiftDownPrefix_zero (mem : ℕ → ℕ) (src : ℕ) :
    shiftDownPrefix mem src 0 = mem := by
  funext a; simp [shiftDownPrefix]

private lemma shiftDownPrefix_succ (mem : ℕ → ℕ) (src j : ℕ) :
    shiftDownPrefix mem src (j + 1) =
      Function.update (shiftDownPrefix mem src j) j (mem (src + j)) := by
  funext a
  by_cases ha : a = j
  · subst ha; simp [shiftDownPrefix]
  · rw [Function.update_of_ne ha]
    simp only [shiftDownPrefix]
    split_ifs <;> omega

/-- Loop body copying `mem[r0 + r3]` into `mem[r3]` and incrementing `r3` by `r6 = 1`. -/
def shiftDownBody : Code .standard 7 :=
  .seq (.op (.bin .add 4 0 3)) <|
  .seq (.op (.load 5 4)) <|
  .seq (.op (.store 3 5)) <|
  .op (.bin .add 3 3 6)

/-- Structured routine on 7 registers (`0 = src`, `1 = bound`) that reads `L = mem[src]`, copies
`[src, src + L + 1)` downward to `[0, L + 1)`, and zeroes `[L + 1, bound)`. -/
def shiftDownAndClear : Code .standard 7 :=
  .seq (.op (.const 6 1)) <|
  .seq (.op (.load 2 0)) <|
  .seq (.op (.bin .add 2 2 6)) <|
  .seq (.op (.const 3 0)) <|
  .seq (.loop (.lt 3 2) shiftDownBody) <|
  .seq (.op (.const 5 0)) <|
  zeroFill 3 1 5 6

/-- `shiftDownAndClear` reconstructs `(Data.init out).mem` pointwise on all of `ℕ` within
`6 * x.regs 1 + 9` instructions whenever `outputList x.mem (x.regs 0) = out`,
`x.regs 0 + out.length + 1 ≤ x.regs 1`, all cells `≥ x.regs 1` are `0`, and `Fits w (x.regs 1)`. -/
theorem exec_shiftDownAndClear {w : ℕ} (x : Data 7) (out : List ℕ)
    (hout : outputList x.mem (x.regs 0) = out)
    (hbnd : x.regs 0 + out.length + 1 ≤ x.regs 1)
    (hzero : ∀ a, x.regs 1 ≤ a → x.mem a = 0)
    (hfit : Fits w (x.regs 1)) :
    ∃ y : Data 7, ExecWithin w shiftDownAndClear x y (6 * x.regs 1 + 9) ∧
      y.mem = (Data.init out : Data 7).mem := by
  have hlen_mem : x.mem (x.regs 0) = out.length := (outputList_eq_iff.mp hout).1
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hlen1_fit : Fits w (out.length + 1) := hfit.of_le (by omega)
  let src := x.regs 0
  let bnd := x.regs 1
  let L1 := out.length + 1
  let x1 := x.set 6 1
  let x2 := x1.set 2 (x1.mem (x1.regs 0))
  let x3 := x2.set 2 (BinOp.add.eval (x2.regs 2) (x2.regs 6))
  let x4 := x3.set 3 0
  have hx2_r2 : x2.regs 2 = out.length := by simp [x2, x1, hlen_mem]
  have hx2_r6 : x2.regs 6 = 1 := by simp [x2, x1]
  have hx3_r2 : x3.regs 2 = L1 := by simp [x3, BinOp.eval, hx2_r2, hx2_r6, L1]
  have hx4_r2 : x4.regs 2 = L1 := by simp [x4, hx3_r2]
  let regAt : ℕ → Fin 7 → ℕ
    | 0 => x4.regs
    | j + 1 =>
      Function.update
        (Function.update (Function.update x4.regs 4 (src + j)) 5 (x.mem (src + j))) 3 (j + 1)
  let xs : ℕ → Data 7 := fun j ↦ ⟨regAt j, shiftDownPrefix x.mem src j⟩
  have hpres (j : ℕ) (r : Fin 7) (hr3 : r ≠ 3) (hr4 : r ≠ 4) (hr5 : r ≠ 5) :
      (xs j).regs r = x4.regs r := by
    cases j <;> simp [xs, regAt, Function.update_of_ne hr3, Function.update_of_ne hr4,
      Function.update_of_ne hr5]
  have hidx (j : ℕ) : (xs j).regs 3 = j := by
    cases j <;> simp [xs, regAt, x4]
  have hbody (j : ℕ) (hj : j < L1) : Exec w shiftDownBody (xs j) (xs (j + 1)) 4 := by
    have hr0 : (xs j).regs 0 = src := by
      rw [hpres j 0 (by decide) (by decide) (by decide)]; simp [x4, x3, x2, x1, src]
    have hr6 : (xs j).regs 6 = 1 := by
      rw [hpres j 6 (by decide) (by decide) (by decide)]; simp [x4, x3, x2, x1]
    have hadd_fit : Fits w (BinOp.add.eval ((xs j).regs 0) ((xs j).regs 3)) := by
      simp only [BinOp.eval, hr0, hidx]
      exact hfit.of_le (by omega)
    have hread : (xs j).mem (src + j) = x.mem (src + j) := by
      simp only [xs, shiftDownPrefix, show ¬(src + j < j) from by omega, ↓reduceIte]
    let u1 := (xs j).set 4 (BinOp.add.eval ((xs j).regs 0) ((xs j).regs 3))
    let u2 := u1.set 5 (u1.mem (u1.regs 4))
    let u3 := u2.write (u2.regs 3) (u2.regs 5)
    let u4 := u3.set 3 (BinOp.add.eval (u3.regs 3) (u3.regs 6))
    have hu1_r4 : u1.regs 4 = src + j := by simp [u1, BinOp.eval, hr0, hidx]
    have hu2_r5 : u2.regs 5 = x.mem (src + j) := by
      have h5 : u2.regs 5 = u1.mem (u1.regs 4) := by simp [u2]
      rw [h5, hu1_r4]
      exact hread
    have hu2_r3 : u2.regs 3 = j := by simp [u2, u1, hidx]
    have hu3_r3 : u3.regs 3 = j := by simp [u3, hu2_r3]
    have hu3_r6 : u3.regs 6 = 1 := by simp [u3, u2, u1, hr6]
    have s1 : Exec w (.op (.bin .add 4 0 3)) (xs j) u1 1 := Exec.bin hadd_fit
    have s2 : Exec (B := .standard) w (.op (.load 5 4)) u1 u2 1 := Exec.load
    have s3 : Exec (B := .standard) w (.op (.store 3 5)) u2 u3 1 := Exec.store
    have hinc_fit : Fits w (j + 1) := hfit.of_le (by omega)
    have s4 : Exec w (.op (.bin .add 3 3 6)) u3 u4 1 :=
      Exec.bin (by simpa [BinOp.eval, hu3_r3, hu3_r6] using hinc_fit)
    have hu4_eq : u4 = xs (j + 1) := by
      ext r
      · have hr_lhs : u4.regs r =
            Function.update (Function.update (Function.update (xs j).regs 4 (src + j))
              5 (x.mem (src + j))) 3 (j + 1) r := by
          change Function.update
              (Function.update
                (Function.update (xs j).regs 4 ((xs j).regs 0 + (xs j).regs 3))
                5 (u1.mem (u1.regs 4)))
              3 (u3.regs 3 + u3.regs 6) r = _
          rw [hu1_r4, hu3_r3, hu3_r6, hr0, hidx]
          have hm1 : u1.mem (src + j) = x.mem (src + j) := hread
          rw [hm1]
        rw [hr_lhs]
        by_cases h3 : r = 3
        · subst h3; simp [xs, regAt]
        · by_cases h5 : r = 5
          · subst h5; simp [xs, regAt, h3]
          · by_cases h4 : r = 4
            · subst h4; simp [xs, regAt, h3, h5]
            · simpa [xs, regAt, h3, h5, h4] using hpres j r h3 h4 h5
      · have hm_lhs : u4.mem r = Function.update (shiftDownPrefix x.mem src j) j
            (x.mem (src + j)) r := by
          change Function.update (shiftDownPrefix x.mem src j) (u2.regs 3) (u2.regs 5) r = _
          rw [hu2_r3, hu2_r5]
        rw [hm_lhs]
        exact (congrFun (shiftDownPrefix_succ x.mem src j) r).symm
    unfold shiftDownBody
    rw [← hu4_eq]
    exact s1.seq (s2.seq (s3.seq s4))
  have hloop := Exec.loop (cond := .lt 3 2) xs L1 4
    (fun j hj ↦ by
      simp only [Cond.holds_lt, hidx, hpres j 2 (by decide) (by decide) (by decide), hx4_r2]
      exact hj)
    (by
      simp only [Cond.holds_lt, hidx, hpres L1 2 (by decide) (by decide) (by decide), hx4_r2]
      exact Nat.lt_irrefl L1)
    hbody
  have hx0 : xs 0 = x4 := by ext a <;> simp [xs, regAt, shiftDownPrefix_zero, x4, x3, x2, x1]
  rw [hx0] at hloop
  let x6 := (xs L1).set 5 0
  have eZeroReg : Exec (B := .standard) w (.op (.const 5 0)) (xs L1) x6 1 :=
    Exec.const (fits_zero w)
  have hx6_r3 : x6.regs 3 = L1 := by simp [x6, hidx]
  have hx6_r1 : x6.regs 1 = bnd := by
    simp only [x6, Data.set_regs, Function.update_of_ne (by decide : (1 : Fin 7) ≠ 5),
      hpres L1 1 (by decide) (by decide) (by decide)]
    simp [x4, x3, x2, x1, bnd]
  have hx6_r5 : x6.regs 5 = 0 := by simp [x6]
  have hx6_r6 : x6.regs 6 = 1 := by
    simp only [x6, Data.set_regs, Function.update_of_ne (by decide : (6 : Fin 7) ≠ 5),
      hpres L1 6 (by decide) (by decide) (by decide)]
    simp [x4, x3, x2, x1]
  have ezf := zeroFill_exec (w := w) (cur := (3 : Fin 7)) (stop := 1) (zero := 5) (one := 6)
    (x := x6) (by decide) (by decide) (by decide) hx6_r5 hx6_r6
    (by rw [hx6_r3, hx6_r1]; omega) (by simpa [hx6_r1] using hfit)
  have eAll : Exec w shiftDownAndClear x
      ⟨Function.update x6.regs 3 (x6.regs 1), clear x6.mem (x6.regs 3) (x6.regs 1 - x6.regs 3)⟩
      (1 + (1 + (1 + (1 + (L1 * (4 + 2) + 2 + (1 + (4 * (x6.regs 1 - x6.regs 3) + 2))))))) := by
    unfold shiftDownAndClear
    exact ((Exec.const h1).seq <| Exec.load.seq <|
      (Exec.bin (by simpa [BinOp.eval, hlen_mem] using hlen1_fit)).seq <|
      (Exec.const (fits_zero w)).seq <| hloop.seq <| eZeroReg.seq ezf)
  refine ⟨_, eAll.within.mono (by rw [hx6_r1, hx6_r3]; omega), ?_⟩
  funext a
  simp only [hx6_r3, hx6_r1, x6, Data.set_mem, xs, clear, shiftDownPrefix]
  cases a with
  | zero =>
    have hnot : ¬(L1 ≤ 0 ∧ 0 < L1 + (bnd - L1)) := by omega
    simp only [hnot, ↓reduceIte, show (0 : ℕ) < L1 from by omega, Nat.add_zero, src, hlen_mem,
      Data.init_mem_zero]
  | succ i =>
    by_cases hi : i < out.length
    · have hnot : ¬(L1 ≤ i + 1 ∧ i + 1 < L1 + (bnd - L1)) := by omega
      have hlt1 : i + 1 < L1 := by omega
      simp only [hnot, ↓reduceIte, hlt1, Data.init_mem_succ]
      have hget := getElem_outputList x.mem src i (by simpa [src, hout] using hi)
      simp only [src, hout] at hget
      rw [show src + (i + 1) = src + 1 + i from by omega, ← hget]
      simp [List.getD_eq_getElem?_getD, hi]
    · have hge : out.length ≤ i := Nat.le_of_not_lt hi
      simp only [Data.init_mem_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge,
        Option.getD_none]
      by_cases hlt_bnd : i + 1 < bnd
      · have howns : L1 ≤ i + 1 ∧ i + 1 < L1 + (bnd - L1) := by omega
        simp only [howns, and_self, ↓reduceIte]
      · have hnot_owns : ¬(L1 ≤ i + 1 ∧ i + 1 < L1 + (bnd - L1)) := by omega
        have hnot_L1 : ¬(i + 1 < L1) := by omega
        simp only [hnot_owns, ↓reduceIte, hnot_L1]
        exact hzero (i + 1) (by omega)

/-- Structured code zeroing the first `k` registers of `Data R` (`0 < R`). -/
def zeroFirstRegs {R : ℕ} (hR : 0 < R) : (k : ℕ) → k ≤ R → Code .standard R
  | 0, _ => .op (.const ⟨0, hR⟩ 0)
  | 1, _ => .op (.const ⟨0, hR⟩ 0)
  | k + 2, hk =>
    .seq (zeroFirstRegs hR (k + 1) (Nat.le_of_succ_le hk)) (.op (.const ⟨k + 1, hk⟩ 0))

/-- `zeroFirstRegs` sets registers `0, ..., k - 1` to `0` in `max k 1` instructions without
modifying memory. -/
theorem exec_zeroFirstRegs {R w : ℕ} (hR : 0 < R) (k : ℕ) (hk : k ≤ R) (x : Data R) :
    ∃ y : Data R, ExecWithin w (zeroFirstRegs hR k hk) x y (max k 1) ∧
      y.mem = x.mem ∧ ∀ i : Fin R, i.val < k → y.regs i = 0 := by
  match k with
  | 0 =>
    exact ⟨x.set ⟨0, hR⟩ 0, (Exec.const (fits_zero w)).within, rfl,
      fun _ hi ↦ absurd hi (by omega)⟩
  | 1 =>
    refine ⟨x.set ⟨0, hR⟩ 0, (Exec.const (fits_zero w)).within, rfl, fun i hi ↦ ?_⟩
    have hi0 : i = ⟨0, hR⟩ := Fin.ext (by simp; omega)
    subst hi0; simp
  | k + 2 =>
    obtain ⟨y, hy, hymem, hyregs⟩ := exec_zeroFirstRegs hR (k + 1) (Nat.le_of_succ_le hk) x
    have hmax : max (k + 1) 1 + 1 = max (k + 2) 1 := by omega
    refine ⟨y.set ⟨k + 1, hk⟩ 0,
      hmax ▸ (hy.seq (Exec.const (fits_zero w)).within), hymem, fun i hi ↦ ?_⟩
    by_cases hik : i = ⟨k + 1, hk⟩
    · subst hik; simp
    · have hlt : i.val < k + 1 := by
        have hne : i.val ≠ k + 1 := fun h ↦ hik (Fin.ext h)
        omega
      simpa [Function.update_of_ne hik] using hyregs i hlt

/-- Structured routine on `R ≥ 7` registers that moves `srcReg` and `boundReg` into registers `0`
and `1` (swap-safely via scratch register `2`), runs `shiftDownAndClear`, and zeroes all `R`
registers, producing `Data.init out` on the nose. -/
def cleanResetCode {R : ℕ} (hR : 7 ≤ R) (srcReg boundReg : Fin R) : Code .standard R :=
  let bank : Fin 7 → Fin R := Fin.castLE hR
  let r0 : Fin R := ⟨0, by omega⟩
  let r1 : Fin R := ⟨1, by omega⟩
  let r2 : Fin R := ⟨2, by omega⟩
  let copyArgs : Code .standard R :=
    if boundReg = r0 then
      if srcReg = r1 then
        .seq (.op (.copy r2 r0)) (.seq (.op (.copy r0 r1)) (.op (.copy r1 r2)))
      else
        .seq (.op (.copy r1 r0)) (.op (.copy r0 srcReg))
    else
      .seq (.op (.copy r0 srcReg)) (.op (.copy r1 boundReg))
  .seq copyArgs <|
  .seq (shiftDownAndClear.rename bank) <|
  zeroFirstRegs (by omega) R le_rfl

/-- `cleanResetCode` transforms any state `x : Data R` holding `out` at `x.regs srcReg` with dirty
memory bounded by `x.regs boundReg` into exact `Data.init out` within `6 * x.regs boundReg + R + 12`
instructions. -/
theorem exec_cleanResetCode {R w : ℕ} (hR : 7 ≤ R) (srcReg boundReg : Fin R)
    (x : Data R) (out : List ℕ)
    (hout : outputList x.mem (x.regs srcReg) = out)
    (hbnd : x.regs srcReg + out.length + 1 ≤ x.regs boundReg)
    (hzero : ∀ a, x.regs boundReg ≤ a → x.mem a = 0)
    (hfit : Fits w (x.regs boundReg)) :
    ExecWithin w (cleanResetCode hR srcReg boundReg) x (.init out)
      (6 * x.regs boundReg + R + 12) := by
  let bank : Fin 7 → Fin R := Fin.castLE hR
  have hbank_inj : Function.Injective bank := Fin.castLE_injective hR
  let r0 : Fin R := ⟨0, by omega⟩
  let r1 : Fin R := ⟨1, by omega⟩
  let r2 : Fin R := ⟨2, by omega⟩
  have h01 : r0 ≠ r1 := fun h ↦ by have := congrArg Fin.val h; simp [r0, r1] at this
  have h02 : r0 ≠ r2 := fun h ↦ by have := congrArg Fin.val h; simp [r0, r2] at this
  have h12 : r1 ≠ r2 := fun h ↦ by have := congrArg Fin.val h; simp [r1, r2] at this
  let copyArgs : Code .standard R :=
    if boundReg = r0 then
      if srcReg = r1 then
        .seq (.op (.copy r2 r0)) (.seq (.op (.copy r0 r1)) (.op (.copy r1 r2)))
      else
        .seq (.op (.copy r1 r0)) (.op (.copy r0 srcReg))
    else
      .seq (.op (.copy r0 srcReg)) (.op (.copy r1 boundReg))
  have hcopy : ∃ x1 : Data R,
      ExecWithin w copyArgs x x1 3 ∧
      x1.mem = x.mem ∧ x1.regs (bank 0) = x.regs srcReg ∧ x1.regs (bank 1) = x.regs boundReg := by
    dsimp only [copyArgs]
    by_cases hb0 : boundReg = r0
    · by_cases hs1 : srcReg = r1
      · let xm1 := x.set r2 (x.regs r0)
        let xm2 := xm1.set r0 (xm1.regs r1)
        let x1 := xm2.set r1 (xm2.regs r2)
        refine ⟨x1, by
            simp only [hb0, hs1, ↓reduceIte]
            exact (Exec.copy.seq (Exec.copy.seq Exec.copy)).within,
          rfl, ?_, ?_⟩
        · change x1.regs r0 = x.regs srcReg
          simp [x1, xm2, xm1, Function.update_of_ne h01, Function.update_of_ne h12, hs1]
        · change x1.regs r1 = x.regs boundReg
          simp [x1, xm2, xm1, Function.update_of_ne h02.symm, hb0]
      · let xm1 := x.set r1 (x.regs r0)
        let x1 := xm1.set r0 (xm1.regs srcReg)
        refine ⟨x1, by
            simp only [hb0, hs1, ↓reduceIte]
            exact ((Exec.copy.seq Exec.copy).within).mono (by omega),
          rfl, ?_, ?_⟩
        · change x1.regs r0 = x.regs srcReg
          simp [x1, xm1, Function.update_of_ne hs1]
        · change x1.regs r1 = x.regs boundReg
          simp [x1, xm1, Function.update_of_ne h01.symm, hb0]
    · let xm1 := x.set r0 (x.regs srcReg)
      let x1 := xm1.set r1 (xm1.regs boundReg)
      refine ⟨x1, by
          simp only [hb0, ↓reduceIte]
          exact ((Exec.copy.seq Exec.copy).within).mono (by omega),
        rfl, ?_, ?_⟩
      · change x1.regs r0 = x.regs srcReg
        simp [x1, xm1, Function.update_of_ne h01]
      · change x1.regs r1 = x.regs boundReg
        simp [x1, xm1, Function.update_of_ne hb0]
  obtain ⟨x1, he1, hx1_mem, hx1_0, hx1_1⟩ := hcopy
  have hsc := exec_shiftDownAndClear (w := w) (x1.comap bank) out
    (by simpa [hx1_mem, hx1_0] using hout)
    (by simpa [hx1_0, hx1_1] using hbnd)
    (by simpa [hx1_mem, hx1_1] using hzero)
    (by simpa [hx1_1] using hfit)
  obtain ⟨y7, he_sc, hy7_mem⟩ := hsc
  let y1 := y7.extend bank x1
  have he2 : ExecWithin w (shiftDownAndClear.rename bank) x1 y1 (6 * x.regs boundReg + 9) := by
    simpa only [Data.comap_regs, hx1_1] using he_sc.rename hbank_inj
  have hy1_mem : y1.mem = (Data.init out : Data 7).mem := hy7_mem
  obtain ⟨y2, he3, hy2_mem, hy2_regs⟩ := exec_zeroFirstRegs (w := w) (by omega) R le_rfl y1
  have hy2_eq : y2 = Data.init out := by
    ext i
    · exact (hy2_regs i i.isLt).trans rfl
    · exact congrFun (hy2_mem.trans hy1_mem) i
  rw [hy2_eq] at he3
  exact (he1.seq (he2.seq he3)).mono (by omega)

/-- Widen register indices of `Instr B r` to `Fin R` (`r ≤ R`) and shift static jump/branch targets
by `offset`. -/
def widenAndShiftInstr {B : Basis} {r R : ℕ} (h : r ≤ R) (offset : ℕ) : Instr B r → Instr B R
  | .op o => .op (o.rename (Fin.castLE h))
  | .jump t => .jump (offset + t)
  | .branch c t => .branch (c.rename (Fin.castLE h)) (offset + t)
  | .halt i => .halt (Fin.castLE h i)
  | .rand d s => .rand (Fin.castLE h d) (Fin.castLE h s)

private noncomputable def embedData {r R : ℕ} (h : r ≤ R) (d : Data r) : Data R :=
  d.extend (Fin.castLE h) (.init [])

private lemma embedData_init {r R : ℕ} (h : r ≤ R) (out : List ℕ) :
    embedData h (Data.init out : Data r) = (Data.init out : Data R) := by
  ext j
  · simp only [embedData, Data.extend]
    by_cases hj : ∃ i : Fin r, Fin.castLE h i = j
    · obtain ⟨i, rfl⟩ := hj
      exact (Fin.castLE_injective h).extend_apply _ _ i
    · exact Function.extend_apply' _ _ _ hj
  · rfl

private lemma step_widenAndShift_of_contains {B : Basis} {r R w offset : ℕ} (h : r ≤ R)
    {full : Program B R} {p : Program B r}
    (hcont : full.Contains offset (p.map (widenAndShiftInstr h offset))) (s : State r) :
    (∀ t, step w p s = .next t →
      step w full ⟨offset + s.pc, embedData h s.data⟩ =
        .next ⟨offset + t.pc, embedData h t.data⟩) ∧
    (∀ v, step w p s = .halt v →
      step w full ⟨offset + s.pc, embedData h s.data⟩ = .halt v) := by
  have hinj : Function.Injective (Fin.castLE h) := Fin.castLE_injective h
  have hcomap : (embedData h s.data).comap (Fin.castLE h) = s.data :=
    Data.comap_extend hinj s.data (.init [])
  constructor
  · intro t hstep
    unfold step at hstep
    cases hp : p[s.pc]? with
    | none => simp [hp] at hstep
    | some ins =>
      rw [hp] at hstep
      have hlt : s.pc < (p.map (widenAndShiftInstr h offset)).length := by
        rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp hp).1
      have hfull : full[offset + s.pc]? = some (widenAndShiftInstr h offset ins) := by
        rw [hcont.getElem? hlt, List.getElem?_map, hp]; rfl
      cases ins with
      | halt _ => simp at hstep
      | rand _ _ => simp at hstep
      | jump target =>
        cases hstep
        exact step_jump hfull
      | branch c target =>
        cases hstep
        have hc : (c.rename (Fin.castLE h)).Holds (embedData h s.data) ↔ c.Holds s.data := by
          rw [Cond.holds_rename, hcomap]
        have hsb := step_branch (w := w) (s := ⟨offset + s.pc, embedData h s.data⟩) hfull
        by_cases hch : c.Holds s.data
        · have hch' := hc.mpr hch
          simpa [hch, hch'] using hsb
        · have hch' : ¬(c.rename (Fin.castLE h)).Holds (embedData h s.data) := mt hc.mp hch
          simpa [hch, hch', Nat.add_assoc] using hsb
      | op o =>
        cases ho : o.eval w s.data with
        | none => simp [ho] at hstep
        | some y =>
          simp only [ho] at hstep
          cases hstep
          have hev : (o.rename (Fin.castLE h)).eval w (embedData h s.data) =
              some (embedData h y) := by
            rw [Op.eval_rename hinj, hcomap, ho]
            simp [embedData, Data.extend_extend hinj]
          exact step_op hfull hev
  · intro v hhalt
    unfold step at hhalt
    cases hp : p[s.pc]? with
    | none => simp [hp] at hhalt
    | some ins =>
      rw [hp] at hhalt
      have hlt : s.pc < (p.map (widenAndShiftInstr h offset)).length := by
        rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp hp).1
      have hfull : full[offset + s.pc]? = some (widenAndShiftInstr h offset ins) := by
        rw [hcont.getElem? hlt, List.getElem?_map, hp]; rfl
      cases ins with
      | halt i =>
        cases hhalt
        have hreg : (embedData h s.data).regs (Fin.castLE h i) = s.data.regs i :=
          congrFun (congrArg Data.regs hcomap) i
        simpa [hreg] using step_halt (w := w) (s := ⟨offset + s.pc, embedData h s.data⟩) hfull
      | op o =>
        cases ho : o.eval w s.data <;> simp [ho] at hhalt
      | _ => simp at hhalt

private lemma runs_widenAndShift_of_contains {B : Basis} {r R w offset m : ℕ} (h : r ≤ R)
    {full : Program B R} {p : Program B r}
    (hcont : full.Contains offset (p.map (widenAndShiftInstr h offset)))
    {s t : State r} (hruns : Runs w p s t m) :
    Runs w full ⟨offset + s.pc, embedData h s.data⟩ ⟨offset + t.pc, embedData h t.data⟩ m := by
  induction hruns with
  | refl => exact .refl _
  | tail u t k _ hstep ih =>
    exact ih.tail _ _ _ k ((step_widenAndShift_of_contains h hcont u).1 t hstep)

/-- Flat program executing `red` (`Code .standard R`), running `cleanResetCode` to reconstruct
`State.init out`, and transferring control directly into `p : Program .standard r` (`r ≤ R`). -/
def composeCleanProg {r R : ℕ} (hR : 7 ≤ R) (hr : r ≤ R)
    (red : Code .standard R) (srcReg boundReg : Fin R) (p : Program .standard r) :
    Program .standard R :=
  let prep := Code.seq red (cleanResetCode hR srcReg boundReg)
  prep.assemble 0 ++ p.map (widenAndShiftInstr hr prep.size)

/-- Instruction length of `composeCleanProg`. -/
theorem length_composeCleanProg {r R : ℕ} (hR : 7 ≤ R) (hr : r ≤ R)
    (red : Code .standard R) (srcReg boundReg : Fin R) (p : Program .standard r) :
    (composeCleanProg hR hr red srcReg boundReg p).length =
      (Code.seq red (cleanResetCode hR srcReg boundReg)).size + p.length := by
  simp [composeCleanProg]

/-- Clean-memory sequential reduction theorem: if `red` maps `Data.init inp` to a state holding
`out` at `srcReg` with dirty memory bounded by `boundReg` within `T_red` instructions, and `p`
halts with `v` on `State.init out` in `n` instructions, then `composeCleanProg` halts with `v` on
`State.init inp` within `T_red + 6 * bnd + R + 12 + n` instructions. -/
theorem executes_cleanReduction {r R w T_red bnd v n : ℕ} (hR : 7 ≤ R) (hr : r ≤ R)
    (red : Code .standard R) (srcReg boundReg : Fin R) (p : Program .standard r)
    (inp out : List ℕ)
    (hred : ∃ y : Data R, ExecWithin w red (.init inp) y T_red ∧
      outputList y.mem (y.regs srcReg) = out ∧
      y.regs srcReg + out.length + 1 ≤ y.regs boundReg ∧
      y.regs boundReg ≤ bnd ∧
      ∀ a, y.regs boundReg ≤ a → y.mem a = 0)
    (hfit : Fits w bnd)
    (hp : Executes w p (.init out) v n) :
    ∃ totalSteps,
      Executes w (composeCleanProg hR hr red srcReg boundReg p) (.init inp) v totalSteps ∧
      totalSteps ≤ T_red + 6 * bnd + R + 12 + n := by
  obtain ⟨y, hred_exec, hout, hbnd_le, hy_bnd, hzero⟩ := hred
  have hreset := exec_cleanResetCode hR srcReg boundReg y out hout hbnd_le hzero
    (hfit.of_le hy_bnd)
  obtain ⟨m₀, hm₀, he_prep⟩ := hred_exec.seq hreset
  let prep := Code.seq red (cleanResetCode hR srcReg boundReg)
  let full := composeCleanProg hR hr red srcReg boundReg p
  have hcont_prep : full.Contains 0 (prep.assemble 0) :=
    (Program.Contains.self full).append_left
  have hruns_prep : Runs w full (.init inp) ⟨prep.size, .init out⟩ m₀ := by
    have hr0 := he_prep.runs (pc := 0) (p := full) hcont_prep
    simpa only [State.init, Nat.zero_add] using hr0
  have hcont_p : full.Contains prep.size (p.map (widenAndShiftInstr hr prep.size)) := by
    have h1 := (Program.Contains.self full).append_right
    simpa [prep, Code.length_assemble] using h1
  obtain ⟨t, m, hp_runs, hp_halt, rfl⟩ := hp
  have hp_runs' := runs_widenAndShift_of_contains hr hcont_p hp_runs
  have hp_halt' := (step_widenAndShift_of_contains hr hcont_p t).2 v hp_halt
  simp only [State.init, Nat.add_zero, embedData_init] at hp_runs'
  have hexec_p : Executes w full ⟨prep.size, .init out⟩ v (m + 1) :=
    ⟨⟨prep.size + t.pc, embedData hr t.data⟩, m, hp_runs', hp_halt', rfl⟩
  exact ⟨m₀ + (m + 1), Executes.of_runs hruns_prep hexec_p, by omega⟩

/-- Redirect every `.halt i` of `p : Program B r` to copy `regs i` into `resReg` and jump to
`base + p.length + 2 * r`, allowing a subsequent structured post-processor to inspect the list
output of `p`. -/
@[expose] def redirectHalts {B : Basis} {r R : ℕ} (hr : r ≤ R) (resReg : Fin R) (base : ℕ)
    (p : Program B r) : Program B R :=
  let bodyLen := p.length
  let exitPC := base + bodyLen + 2 * r
  (p.map fun
    | .op o => .op (o.rename (Fin.castLE hr))
    | .jump t => .jump (base + t)
    | .branch c t => .branch (c.rename (Fin.castLE hr)) (base + t)
    | .halt i => .jump (base + bodyLen + 2 * i.val)
    | .rand d s => .rand (Fin.castLE hr d) (Fin.castLE hr s)) ++
  (List.finRange r).flatMap fun i ↦ [.op (.copy resReg (Fin.castLE hr i)), .jump exitPC]

/-- Instruction length of `redirectHalts`. -/
theorem length_redirectHalts {B : Basis} {r R : ℕ} (hr : r ≤ R) (resReg : Fin R) (base : ℕ)
    (p : Program B r) :
    (redirectHalts hr resReg base p).length = p.length + 2 * r := by
  have hflat : ((List.finRange r).flatMap fun i : Fin r ↦
      ([Instr.op (.copy resReg (Fin.castLE hr i)), .jump (base + p.length + 2 * r)] :
        Program B R)).length = 2 * r := by
    rw [List.length_flatMap]
    simp [Nat.mul_comm]
  simp [redirectHalts, hflat]

private lemma step_redirectHalts_of_contains {B : Basis} {r R w base : ℕ} (hr : r ≤ R)
    (resReg : Fin R) {full : Program B R} {p : Program B r}
    (hcont : full.Contains base (redirectHalts hr resReg base p)) (s : State r) :
    (∀ t, step w p s = .next t →
      step w full ⟨base + s.pc, embedData hr s.data⟩ =
        .next ⟨base + t.pc, embedData hr t.data⟩) ∧
    (∀ v, step w p s = .halt v →
      ∃ z : Data R,
        Runs w full ⟨base + s.pc, embedData hr s.data⟩ ⟨base + p.length + 2 * r, z⟩ 3 ∧
        z.regs resReg = v ∧ z.mem = s.data.mem) := by
  have hinj : Function.Injective (Fin.castLE hr) := Fin.castLE_injective hr
  have hcomap : (embedData hr s.data).comap (Fin.castLE hr) = s.data :=
    Data.comap_extend hinj s.data (.init [])
  have hbody_cont : full.Contains base (p.map fun
      | .op o => .op (o.rename (Fin.castLE hr))
      | .jump t => .jump (base + t)
      | .branch c t => .branch (c.rename (Fin.castLE hr)) (base + t)
      | .halt i => .jump (base + p.length + 2 * i.val)
      | .rand d s => .rand (Fin.castLE hr d) (Fin.castLE hr s)) := hcont.append_left
  constructor
  · intro t hstep
    unfold step at hstep
    cases hp : p[s.pc]? with
    | none => simp [hp] at hstep
    | some ins =>
      rw [hp] at hstep
      have hlt : s.pc < p.length := (List.getElem?_eq_some_iff.mp hp).1
      have hfull := hbody_cont.getElem? (by simpa using hlt)
      rw [List.getElem?_map, hp] at hfull
      dsimp only [Option.map] at hfull
      cases ins with
      | halt _ => simp at hstep
      | rand _ _ => simp at hstep
      | jump target =>
        cases hstep
        exact step_jump hfull
      | branch c target =>
        cases hstep
        have hc : (c.rename (Fin.castLE hr)).Holds (embedData hr s.data) ↔ c.Holds s.data := by
          rw [Cond.holds_rename, hcomap]
        have hsb := step_branch (w := w) (s := ⟨base + s.pc, embedData hr s.data⟩) hfull
        by_cases hch : c.Holds s.data
        · have hch' := hc.mpr hch
          simpa [hch, hch'] using hsb
        · have hch' : ¬(c.rename (Fin.castLE hr)).Holds (embedData hr s.data) := mt hc.mp hch
          simpa [hch, hch', Nat.add_assoc] using hsb
      | op o =>
        cases ho : o.eval w s.data with
        | none => simp [ho] at hstep
        | some y =>
          simp only [ho] at hstep
          cases hstep
          have hev : (o.rename (Fin.castLE hr)).eval w (embedData hr s.data) =
              some (embedData hr y) := by
            rw [Op.eval_rename hinj, hcomap, ho]
            simp [embedData, Data.extend_extend hinj]
          exact step_op hfull hev
  · intro v hhalt
    unfold step at hhalt
    cases hp : p[s.pc]? with
    | none => simp [hp] at hhalt
    | some ins =>
      rw [hp] at hhalt
      have hlt : s.pc < p.length := (List.getElem?_eq_some_iff.mp hp).1
      have hfull := hbody_cont.getElem? (by simpa using hlt)
      rw [List.getElem?_map, hp] at hfull
      dsimp only [Option.map] at hfull
      cases ins with
      | halt i =>
        cases hhalt
        have hstub_cont := hcont.append_right
        simp only [List.length_map] at hstub_cont
        let stubs : Program B R := (List.finRange r).flatMap fun j : Fin r ↦
          [.op (.copy resReg (Fin.castLE hr j)), .jump (base + p.length + 2 * r)]
        have hstubs_idx : stubs[2 * i.val]? = some (.op (.copy resReg (Fin.castLE hr i))) ∧
            stubs[2 * i.val + 1]? = some (.jump (base + p.length + 2 * r)) := by
          have hsplit : List.finRange r =
              (List.finRange r).take i.val ++ i :: (List.finRange r).drop (i.val + 1) := by
            have hi_get : (List.finRange r)[i.val]'(by simp) = i := by simp
            conv_lhs => rw [← List.take_append_drop i.val (List.finRange r)]
            rw [List.drop_eq_getElem_cons (by simp), hi_get]
          have htake_len : (((List.finRange r).take i.val).flatMap fun j : Fin r ↦
              ([Instr.op (.copy resReg (Fin.castLE hr j)),
                .jump (base + p.length + 2 * r)] : Program B R)).length = 2 * i.val := by
            rw [List.length_flatMap]
            simp [Nat.mul_comm]
          dsimp only [stubs]
          rw [hsplit, List.flatMap_append, List.flatMap_cons]
          constructor
          · rw [List.getElem?_append_right (by omega), htake_len, Nat.sub_self]; rfl
          · rw [List.getElem?_append_right (by omega), htake_len,
              show 2 * i.val + 1 - 2 * i.val = 1 from by omega]; rfl
        have hstubs_len : 2 * i.val + 1 < stubs.length := by
          have : stubs.length = 2 * r := by
            dsimp only [stubs]; rw [List.length_flatMap]; simp [Nat.mul_comm]
          have := i.isLt
          omega
        have hf1 : full[base + p.length + 2 * i.val]? =
            some (.op (.copy resReg (Fin.castLE hr i))) := by
          rw [show base + p.length + 2 * i.val = (base + p.length) + 2 * i.val from by omega,
            hstub_cont.getElem? (Nat.lt_of_succ_lt hstubs_len)]
          exact hstubs_idx.1
        have hf2 : full[base + p.length + 2 * i.val + 1]? =
            some (.jump (base + p.length + 2 * r)) := by
          rw [show base + p.length + 2 * i.val + 1 =
              (base + p.length) + (2 * i.val + 1) from by omega,
            hstub_cont.getElem? hstubs_len]
          exact hstubs_idx.2
        have hreg : (embedData hr s.data).regs (Fin.castLE hr i) = s.data.regs i :=
          congrFun (congrArg Data.regs hcomap) i
        have st1 : Next w full ⟨base + s.pc, embedData hr s.data⟩
            ⟨base + p.length + 2 * i.val, embedData hr s.data⟩ := step_jump hfull
        let z := (embedData hr s.data).set resReg ((embedData hr s.data).regs (Fin.castLE hr i))
        have st2 : Next w full ⟨base + p.length + 2 * i.val, embedData hr s.data⟩
            ⟨base + p.length + 2 * i.val + 1, z⟩ := step_op hf1 rfl
        have st3 : Next w full ⟨base + p.length + 2 * i.val + 1, z⟩
            ⟨base + p.length + 2 * r, z⟩ := step_jump hf2
        refine ⟨z, .head _ _ _ 2 st1 (.head _ _ _ 1 st2 (.single st3)), ?_, rfl⟩
        simp [z, hreg]
      | op o =>
        cases ho : o.eval w s.data <;> simp [ho] at hhalt
      | _ => simp at hhalt

/-- Three-stage pipeline `pre → mm → post`: `pre` builds `subInp` cleanly, `cleanResetCode` sets up
`State.init subInp`, `redirectHalts` runs any flat `mm : Program .standard r` producing list output
`subOut` at `resReg`, and structured `post` computes the final scalar answer from `resReg` and
halts with `ansReg`. -/
def composeCleanListPipe {r R : ℕ} (hR : 7 ≤ R) (hr : r ≤ R)
    (pre : Code .standard R) (srcReg boundReg : Fin R)
    (mm : Program .standard r) (resReg : Fin R)
    (post : Code .standard R) (ansReg : Fin R) : Program .standard R :=
  let stage1 := Code.seq pre (cleanResetCode hR srcReg boundReg)
  let stage2 := redirectHalts hr resReg stage1.size mm
  let postPC := stage1.size + stage2.length
  stage1.assemble 0 ++ stage2 ++ post.assemble postPC ++ [.halt ansReg]

/-- Instruction length of `composeCleanListPipe`. -/
theorem length_composeCleanListPipe {r R : ℕ} (hR : 7 ≤ R) (hr : r ≤ R)
    (pre : Code .standard R) (srcReg boundReg : Fin R)
    (mm : Program .standard r) (resReg : Fin R)
    (post : Code .standard R) (ansReg : Fin R) :
    (composeCleanListPipe hR hr pre srcReg boundReg mm resReg post ansReg).length =
      (Code.seq pre (cleanResetCode hR srcReg boundReg)).size + mm.length + 2 * r +
        post.size + 1 := by
  simp only [composeCleanListPipe, List.length_append, Code.length_assemble, length_redirectHalts,
    List.length_cons, List.length_nil]
  omega

/-- Execution theorem for `composeCleanListPipe`. -/
theorem executes_cleanListPipe {r R w T_pre bnd n_mm T_post ans : ℕ} (hR : 7 ≤ R) (hr : r ≤ R)
    (pre : Code .standard R) (srcReg boundReg : Fin R)
    (mm : Program .standard r) (resReg : Fin R)
    (post : Code .standard R) (ansReg : Fin R)
    (inp subInp subOut : List ℕ)
    (hpre : ∃ y : Data R, ExecWithin w pre (.init inp) y T_pre ∧
      outputList y.mem (y.regs srcReg) = subInp ∧
      y.regs srcReg + subInp.length + 1 ≤ y.regs boundReg ∧
      y.regs boundReg ≤ bnd ∧
      ∀ a, y.regs boundReg ≤ a → y.mem a = 0)
    (hfit : Fits w bnd)
    (hmm : ExecutesList w mm (.init subInp) subOut n_mm)
    (hpost : ∀ z : Data R,
      outputList z.mem (z.regs resReg) = subOut →
      Fits w (z.regs resReg + subOut.length) →
      ∃ u : Data R, ExecWithin w post z u T_post ∧ u.regs ansReg = ans) :
    ∃ totalSteps,
      Executes w (composeCleanListPipe hR hr pre srcReg boundReg mm resReg post ansReg)
        (.init inp) ans totalSteps ∧
      totalSteps ≤ T_pre + 6 * bnd + R + 15 + n_mm + T_post := by
  obtain ⟨y, hpre_exec, hout_pre, hbnd_le, hy_bnd, hzero⟩ := hpre
  have hreset := exec_cleanResetCode hR srcReg boundReg y subInp hout_pre hbnd_le hzero
    (hfit.of_le hy_bnd)
  obtain ⟨m₁, hm₁, he_stage1⟩ := hpre_exec.seq hreset
  let stage1 := Code.seq pre (cleanResetCode hR srcReg boundReg)
  let stage2 := redirectHalts hr resReg stage1.size mm
  let postPC := stage1.size + stage2.length
  let full := composeCleanListPipe hR hr pre srcReg boundReg mm resReg post ansReg
  have hcont1 : full.Contains 0 (stage1.assemble 0) :=
    (Program.Contains.self full).append_left.append_left.append_left
  have hruns1 : Runs w full (.init inp) ⟨stage1.size, .init subInp⟩ m₁ := by
    have hr0 := he_stage1.runs (pc := 0) (p := full) hcont1
    simpa only [State.init, Nat.zero_add] using hr0
  have hcont2 : full.Contains stage1.size stage2 := by
    have h := (Program.Contains.self full).append_left.append_left.append_right
    simpa only [Nat.zero_add, Code.length_assemble] using h
  obtain ⟨t_mm, m_mm, v_mm, hmm_runs, hmm_halt, hmm_out, hmm_fit, rfl⟩ := hmm
  have hmm_runs' : Runs w full ⟨stage1.size, .init subInp⟩
      ⟨stage1.size + t_mm.pc, embedData hr t_mm.data⟩ m_mm := by
    have h : ∀ {s t : State r} {k : ℕ}, Runs w mm s t k →
        Runs w full ⟨stage1.size + s.pc, embedData hr s.data⟩
          ⟨stage1.size + t.pc, embedData hr t.data⟩ k := by
      intro s t k hrk
      induction hrk with
      | refl => exact .refl _
      | tail u t j _ hst ih =>
        exact ih.tail _ _ _ j ((step_redirectHalts_of_contains hr resReg hcont2 u).1 t hst)
    simpa [State.init, Nat.add_zero, embedData_init] using h hmm_runs
  obtain ⟨z, hz_runs, hz_reg, hz_mem⟩ :=
    (step_redirectHalts_of_contains hr resReg hcont2 t_mm).2 v_mm hmm_halt
  have hpostPC_eq : stage1.size + mm.length + 2 * r = postPC := by
    dsimp only [postPC, stage2]; rw [length_redirectHalts]; omega
  rw [hpostPC_eq] at hz_runs
  obtain ⟨u, ⟨m₃, hm₃, he_post⟩, hu_ans⟩ := hpost z
    (by rw [hz_mem, hz_reg]; exact hmm_out) (by rw [hz_reg]; exact hmm_fit)
  have hcont3 : full.Contains postPC (post.assemble postPC) := by
    have h := (Program.Contains.self full).append_left.append_right
    simpa only [Nat.zero_add, List.length_append, Code.length_assemble] using h
  have hruns3 : Runs w full ⟨postPC, z⟩ ⟨postPC + post.size, u⟩ m₃ :=
    he_post.runs (pc := postPC) (p := full) hcont3
  have hhalt_end : step w full ⟨postPC + post.size, u⟩ = .halt ans := by
    rw [← hu_ans]
    refine step_halt ?_
    have h := ((Program.Contains.self full).append_right).head
    simpa only [Nat.zero_add, List.length_append, Code.length_assemble] using h
  have hruns_all := (hruns1.trans (hmm_runs'.trans hz_runs)).trans hruns3
  exact ⟨m₁ + m_mm + 3 + m₃ + 1,
    Executes.of_runs hruns_all (Executes.halt hhalt_end), by omega⟩

/-- Three-stage pipeline `pre → sub → post` for a scalar subroutine `sub`: `pre` builds `subInp`
cleanly, `cleanResetCode` reconstructs `State.init subInp`, `redirectHalts` runs `sub` producing
scalar value `subVal` in `resReg`, and `post` computes final answer `ans` in `ansReg`. -/
abbrev composeCleanScalarPipe {r R : ℕ} (hR : 7 ≤ R) (hr : r ≤ R)
    (pre : Code .standard R) (srcReg boundReg : Fin R)
    (sub : Program .standard r) (resReg : Fin R)
    (post : Code .standard R) (ansReg : Fin R) : Program .standard R :=
  composeCleanListPipe hR hr pre srcReg boundReg sub resReg post ansReg

/-- Execution theorem for `composeCleanScalarPipe`. -/
theorem executes_cleanScalarPipe {r R w T_pre bnd n_sub T_post subVal ans : ℕ}
    (hR : 7 ≤ R) (hr : r ≤ R)
    (pre : Code .standard R) (srcReg boundReg : Fin R)
    (sub : Program .standard r) (resReg : Fin R)
    (post : Code .standard R) (ansReg : Fin R)
    (inp subInp : List ℕ)
    (hpre : ∃ y : Data R, ExecWithin w pre (.init inp) y T_pre ∧
      outputList y.mem (y.regs srcReg) = subInp ∧
      y.regs srcReg + subInp.length + 1 ≤ y.regs boundReg ∧
      y.regs boundReg ≤ bnd ∧
      ∀ a, y.regs boundReg ≤ a → y.mem a = 0)
    (hfit : Fits w bnd)
    (hsub : Executes w sub (.init subInp) subVal n_sub)
    (hpost : ∀ z : Data R,
      z.regs resReg = subVal →
      ∃ u : Data R, ExecWithin w post z u T_post ∧ u.regs ansReg = ans) :
    ∃ totalSteps,
      Executes w (composeCleanScalarPipe hR hr pre srcReg boundReg sub resReg post ansReg)
        (.init inp) ans totalSteps ∧
      totalSteps ≤ T_pre + 6 * bnd + R + 15 + n_sub + T_post := by
  obtain ⟨y, hpre_exec, hout_pre, hbnd_le, hy_bnd, hzero⟩ := hpre
  have hreset := exec_cleanResetCode hR srcReg boundReg y subInp hout_pre hbnd_le hzero
    (hfit.of_le hy_bnd)
  obtain ⟨m₁, hm₁, he_stage1⟩ := hpre_exec.seq hreset
  let stage1 := Code.seq pre (cleanResetCode hR srcReg boundReg)
  let stage2 := redirectHalts hr resReg stage1.size sub
  let postPC := stage1.size + stage2.length
  let full := composeCleanScalarPipe hR hr pre srcReg boundReg sub resReg post ansReg
  have hcont1 : full.Contains 0 (stage1.assemble 0) :=
    (Program.Contains.self full).append_left.append_left.append_left
  have hruns1 : Runs w full (.init inp) ⟨stage1.size, .init subInp⟩ m₁ := by
    have hr0 := he_stage1.runs (pc := 0) (p := full) hcont1
    simpa only [State.init, Nat.zero_add] using hr0
  have hcont2 : full.Contains stage1.size stage2 := by
    have h := (Program.Contains.self full).append_left.append_left.append_right
    simpa only [Nat.zero_add, Code.length_assemble] using h
  obtain ⟨t_s, m_s, hsub_runs, hsub_halt, rfl⟩ := hsub
  have hsub_runs' : Runs w full ⟨stage1.size, .init subInp⟩
      ⟨stage1.size + t_s.pc, embedData hr t_s.data⟩ m_s := by
    have h : ∀ {s t : State r} {k : ℕ}, Runs w sub s t k →
        Runs w full ⟨stage1.size + s.pc, embedData hr s.data⟩
          ⟨stage1.size + t.pc, embedData hr t.data⟩ k := by
      intro s t k hrk
      induction hrk with
      | refl => exact .refl _
      | tail u t j _ hst ih =>
        exact ih.tail _ _ _ j ((step_redirectHalts_of_contains hr resReg hcont2 u).1 t hst)
    simpa [State.init, Nat.add_zero, embedData_init] using h hsub_runs
  obtain ⟨z, hz_runs, hz_reg, _⟩ :=
    (step_redirectHalts_of_contains hr resReg hcont2 t_s).2 subVal hsub_halt
  have hpostPC_eq : stage1.size + sub.length + 2 * r = postPC := by
    dsimp only [postPC, stage2]; rw [length_redirectHalts]; omega
  rw [hpostPC_eq] at hz_runs
  obtain ⟨u, ⟨m₃, hm₃, he_post⟩, hu_ans⟩ := hpost z hz_reg
  have hcont3 : full.Contains postPC (post.assemble postPC) := by
    have h := (Program.Contains.self full).append_left.append_right
    simpa only [Nat.zero_add, List.length_append, Code.length_assemble] using h
  have hruns3 : Runs w full ⟨postPC, z⟩ ⟨postPC + post.size, u⟩ m₃ :=
    he_post.runs (pc := postPC) (p := full) hcont3
  have hhalt_end : step w full ⟨postPC + post.size, u⟩ = .halt ans := by
    rw [← hu_ans]
    refine step_halt ?_
    have h := ((Program.Contains.self full).append_right).head
    simpa only [Nat.zero_add, List.length_append, Code.length_assemble] using h
  have hruns_all := (hruns1.trans (hsub_runs'.trans hz_runs)).trans hruns3
  exact ⟨m₁ + m_s + 3 + m₃ + 1,
    Executes.of_runs hruns_all (Executes.halt hhalt_end), by omega⟩

end CslibFrontier.Computability.WordRAM

end
