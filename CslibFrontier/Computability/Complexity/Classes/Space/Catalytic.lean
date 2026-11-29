module
-- upstream: candidate

public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Cslib.Computability.Machines.Turing.MultiTape.Space
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Sequential
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ForwardWork
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.RewindWork
public import CslibFrontier.Computability.Complexity.Classes.Space.Basic
import CslibFrontier.Foundations.Data.Nat.AffineBound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Catalytic Multi-Tape Turing Machines and `CSPACE`

Formalizes catalytic multi-tape Turing machines on top of `Turing.MultiTapeTM` (`Cslib`),
the catalytic space complexity classes `CSPACE(s, c)` and `CL`, basic inclusions
`DSPACE(s) ⊆ CSPACE(s, 1)` and `CSPACE(s, c) ⊆ DSPACE(s + c)`, finite-catalyst invariance,
and the `CatTransformsTapes` combinator layer (lifting ordinary work-tape transformers,
sequential composition, repeat-until-blank loops, reading the catalytic bit under the head,
and applying single-step catalytic write/move actions).

## Main definitions

* `CslibFrontier.Catalytic.catInitCfg`: initial configuration with `k` blank regular work tapes
  and a catalytic tape (`Fin.last k`) initialized to an arbitrary Boolean configuration `cat`.
* `CslibFrontier.Catalytic.workSpace`, `CslibFrontier.Catalytic.catalyticSpace`: cells visited
  on regular work tapes vs. on the catalytic tape.
* `CslibFrontier.Catalytic.ComputesCatalyticallyInTimeAndSpace`: catalytic computation requiring
  identical output and exact restoration of the catalytic tape for every initial catalyst `cat`.
* `CslibFrontier.Catalytic.CSPACE`, `CslibFrontier.Catalytic.CL`: catalytic space classes.
* `CslibFrontier.Catalytic.CatTransformsTapes`: word-level catalytic tape-transformer interface.
* `CslibFrontier.Catalytic.appendCatBit`, `CslibFrontier.Catalytic.applyCatOp`: concrete
  catalytic-tape read and write/move gadgets.

## Main results

* `CslibFrontier.Catalytic.DSPACE_subset_CSPACE`: `DSPACE enc s ⊆ CSPACE enc s (fun _ => 1)`.
* `CslibFrontier.Catalytic.CSPACE_subset_DSPACE`:
  `CSPACE enc s c ⊆ DSPACE enc (fun n => s n + c n)`.
* `CslibFrontier.Catalytic.runFrom_eq_of_cat_agree_on_visited`: finite-catalyst locality.
* `CslibFrontier.Catalytic.catTransformsTapes_liftWork`, `catTransformsTapes_seq`,
  `catTransformsTapes_repeatUntilBlank`, `catTransformsTapes_appendCatBit`,
  `catTransformsTapes_applyCatOp`: compositional catalytic machine combinators.
-/

public section

namespace CslibFrontier.Catalytic

open Turing Turing.MultiTapeTM Turing.MultiTapeNTM Cslib.Complexity

/-! ### Part 1: Catalytic Multi-Tape Turing Machines and `CSPACE` -/

/-- The initial configuration of a `(k + 1)`-tape catalytic Turing machine on input `input` with
initial catalytic tape contents `cat : ℤ → Bool`. Regular work tapes `Fin.castSucc i` start blank,
the catalytic tape `Fin.last k` starts filled with `fun z => some (cat z)`, and all work/catalytic
heads start at cell `0`. -/
@[expose] def catInitCfg {k : ℕ} {State : Type*} (tm : MultiTapeTM (k + 1) Bool State)
    (input : List Bool) (cat : ℤ → Bool) : Cfg (k + 1) Bool State input where
  state := some tm.q₀
  inputPos := 1
  workTapes l := if l = Fin.last k then fun z => some (cat z) else fun _ => none
  workTapePos _ := 0
  output := []

/-- Regular workspace used along a run path of a `(k + 1)`-tape catalytic machine: the sum of
distinct cells visited on the `k` regular work tapes `Fin.castSucc i`. -/
@[expose] def workSpace {k : ℕ} {State : Type*} {tm : MultiTapeTM (k + 1) Bool State}
    {input : List Bool} (p : tm.RunPath input) : ℕ :=
  ∑ i : Fin k, p.spaceUsedByTape i.castSucc

/-- Catalytic space used along a run path of a `(k + 1)`-tape catalytic machine: the number of
distinct cells visited by the catalytic head on tape `Fin.last k`. -/
@[expose] def catalyticSpace {k : ℕ} {State : Type*} {tm : MultiTapeTM (k + 1) Bool State}
    {input : List Bool} (p : tm.RunPath input) : ℕ :=
  p.spaceUsedByTape (Fin.last k)

theorem workSpace_add_catalyticSpace {k : ℕ} {State : Type*}
    {tm : MultiTapeTM (k + 1) Bool State} {input : List Bool} (p : tm.RunPath input) :
    workSpace p + catalyticSpace p = p.space := by
  change ∑ i : Fin k, p.spaceUsedByTape i.castSucc + p.spaceUsedByTape (Fin.last k) =
    ∑ l : Fin (k + 1), p.spaceUsedByTape l
  exact (Fin.sum_univ_castSucc (fun l => p.spaceUsedByTape l)).symm

/-- A `(k + 1)`-tape machine `tm` computes `output` from `input` catalytically within time `t`,
regular workspace `s`, and catalytic space `c` when for **every** initial catalyst `cat : ℤ → Bool`
it has a halted run path from `catInitCfg tm input cat` producing `output`, restoring the catalytic
tape identically to `fun z => some (cat z)`, taking at most `t` steps, visiting at most `s` regular
work cells, and visiting at most `c` catalytic cells. -/
@[expose] def ComputesCatalyticallyInTimeAndSpace {k : ℕ} {State : Type*}
    (tm : MultiTapeTM (k + 1) Bool State) (input output : List Bool) (t s c : ℕ) : Prop :=
  ∀ cat : ℤ → Bool, ∃ p : tm.RunPath input,
    p.head = catInitCfg tm input cat ∧
    p.last.Halted ∧
    p.last.output = output ∧
    p.last.workTapes (Fin.last k) = (fun z => some (cat z)) ∧
    p.length ≤ t ∧
    workSpace p ≤ s ∧
    catalyticSpace p ≤ c

theorem ComputesCatalyticallyInTimeAndSpace.mono {k : ℕ} {State : Type*}
    {tm : MultiTapeTM (k + 1) Bool State} {input output : List Bool}
    {t s c t' s' c' : ℕ}
    (h : ComputesCatalyticallyInTimeAndSpace tm input output t s c)
    (ht : t ≤ t') (hs : s ≤ s') (hc : c ≤ c') :
    ComputesCatalyticallyInTimeAndSpace tm input output t' s' c' := by
  intro cat
  obtain ⟨p, hh, hl, ho, hrest, hpt, hps, hpc⟩ := h cat
  exact ⟨p, hh, hl, ho, hrest, hpt.trans ht, hps.trans hs, hpc.trans hc⟩

/-- Deterministic uniqueness: if `tm` computes `output` catalytically within `(t, s, c)`, then
running `tm` for `t` steps from `catInitCfg tm input cat` halts with `output` and restores the
catalytic tape identically. -/
theorem ComputesCatalyticallyInTimeAndSpace.runFrom_spec {k : ℕ} {State : Type*}
    {tm : MultiTapeTM (k + 1) Bool State} {input output : List Bool} {t s c : ℕ}
    (h : ComputesCatalyticallyInTimeAndSpace tm input output t s c) (cat : ℤ → Bool) :
    let cfg := tm.runFrom (catInitCfg tm input cat) t
    cfg.Halted ∧ cfg.output = output ∧
      cfg.workTapes (Fin.last k) = (fun z => some (cat z)) := by
  obtain ⟨p, hh, hl, ho, hrest, hpt, -, -⟩ := h cat
  have hlast : tm.runFrom (catInitCfg tm input cat) p.length = p.last := by
    rw [← hh, runPath_last_eq_runFrom]
  have heq : tm.runFrom (catInitCfg tm input cat) t = p.last := by
    rw [tm.runFrom_eq_of_halt (catInitCfg tm input cat) hpt (hlast ▸ hl), hlast]
  exact ⟨heq ▸ hl, heq ▸ ho, heq ▸ hrest⟩

/-- A function `f` is catalytically computable in input-indexed time `t`, work space `s`, and
catalytic space `c` by a binary multi-tape Turing machine with finitely many states. -/
@[expose] def ComputableInCatalyticTimeAndSpace {α β : Type*} (f : α → β)
    (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) (t s c : α → ℕ) : Prop :=
  ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM (k + 1) Bool State),
    ∀ a, ComputesCatalyticallyInTimeAndSpace tm (encIn a) (encOut (f a)) (t a) (s a) (c a)

theorem ComputableInCatalyticTimeAndSpace.mono {α β : Type*} {f : α → β}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {t s c t' s' c' : α → ℕ}
    (h : ComputableInCatalyticTimeAndSpace f encIn encOut t s c)
    (ht : ∀ a, t a ≤ t' a) (hs : ∀ a, s a ≤ s' a) (hc : ∀ a, c a ≤ c' a) :
    ComputableInCatalyticTimeAndSpace f encIn encOut t' s' c' := by
  obtain ⟨k, State, hfin, tm, htm⟩ := h
  exact ⟨k, State, hfin, tm, fun a => (htm a).mono (ht a) (hs a) (hc a)⟩

/-- A decision problem `A` is catalytically decidable in time `t`, work space `s`, and catalytic
space `c` when its Boolean indicator is catalytically computable within those bounds. -/
@[expose] def DecidableInCatalyticTimeAndSpace {α : Type*} (A : Set α) (enc : α ↪ List Bool)
    (t s c : α → ℕ) : Prop :=
  ComputableInCatalyticTimeAndSpace (MultiTapeTM.indicator A) enc
    ⟨fun b => [b], by intro a b h; simpa using h⟩ t s c

/-- Catalytic space class `CSPACE(O(s(n)), O(c(n)))`: problems decidable by a binary catalytic
multi-tape Turing machine using `c₁ * s n + c₂` regular work cells and `c₃ * c n + c₄` catalytic
cells on inputs of encoded length `n`, restoring the catalytic tape identically for every initial
catalyst. -/
@[expose] def CSPACE {α : Type*} (enc : α ↪ List Bool) (s c : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ c₁ c₂ c₃ c₄ : ℕ, ∃ t : α → ℕ,
    DecidableInCatalyticTimeAndSpace A enc t
      (fun a => c₁ * s (enc a).length + c₂)
      (fun a => c₃ * c (enc a).length + c₄)}

/-- Catalytic logspace `CL = CSPACE(O(log n), poly(n))`. -/
@[expose] def CL {α : Type*} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ d : ℕ, A ∈ CSPACE enc (fun n => Nat.log2 n + 1) (fun n => (n + 1) ^ d)}

theorem CSPACE_mono_of_le_mul_add {α : Type*} {enc : α ↪ List Bool}
    {s₁ s₂ c₁ c₂ : ℕ → ℕ} {Cs Cc : ℕ}
    (hs : ∀ n, s₁ n ≤ Cs * s₂ n + Cs) (hc : ∀ n, c₁ n ≤ Cc * c₂ n + Cc) :
    CSPACE enc s₁ c₁ ⊆ CSPACE enc s₂ c₂ := by
  rintro A ⟨a₁, a₂, b₁, b₂, t, hA⟩
  refine ⟨a₁ * Cs, a₁ * Cs + a₂, b₁ * Cc, b₁ * Cc + b₂, t, hA.mono (fun _ => le_rfl)
    (fun a => Nat.mul_add_le_mul_add_of_le_mul_add (hs _) a₁ a₂)
    (fun a => Nat.mul_add_le_mul_add_of_le_mul_add (hc _) b₁ b₂)⟩

theorem CSPACE_mono {α : Type*} {enc : α ↪ List Bool}
    {s₁ s₂ c₁ c₂ : ℕ → ℕ} (hs : ∀ n, s₁ n ≤ s₂ n) (hc : ∀ n, c₁ n ≤ c₂ n) :
    CSPACE enc s₁ c₁ ⊆ CSPACE enc s₂ c₂ :=
  CSPACE_mono_of_le_mul_add (Cs := 1) (Cc := 1)
    (fun n => by have := hs n; omega) (fun n => by have := hc n; omega)

theorem CSPACE_mono_of_eventually_le {α : Type*} {enc : α ↪ List Bool}
    {s₁ s₂ c₁ c₂ : ℕ → ℕ}
    (hs : ∀ᶠ n in Filter.atTop, s₁ n ≤ s₂ n) (hc : ∀ᶠ n in Filter.atTop, c₁ n ≤ c₂ n) :
    CSPACE enc s₁ c₁ ⊆ CSPACE enc s₂ c₂ := by
  obtain ⟨_, hCs⟩ := Nat.exists_le_mul_add_of_eventually_le hs
  obtain ⟨_, hCc⟩ := Nat.exists_le_mul_add_of_eventually_le hc
  exact CSPACE_mono_of_le_mul_add hCs hCc

/-- Every deterministic space-`s` problem lies in `CSPACE(s, 1)`: ignore the catalytic tape via
`extendTapes Fin.castSuccEmb`. -/
theorem DSPACE_subset_CSPACE {α : Type*} {enc : α ↪ List Bool} {s : ℕ → ℕ} :
    DSPACE enc s ⊆ CSPACE enc s (fun _ => 1) := by
  rintro A ⟨c₁, c₂, t, k, State, hfin, tm, htm⟩
  refine ⟨c₁, c₂, 0, 1, fun a => t (enc a).length, k, State, hfin,
    tm.extendTapes Fin.castSuccEmb, fun a cat => ?_⟩
  obtain ⟨p, hh, hl, ho, ht, hs⟩ := computesInTimeAndSpace_iff_exists_runPath.mp (htm a)
  let extraTapes : Fin (k + 1) → ℤ → Option Bool := fun _ z => some (cat z)
  let extraPos : Fin (k + 1) → ℤ := fun _ => 0
  let q := p.map (embedHom tm Fin.castSuccEmb extraTapes extraPos)
  have hnotmem : Fin.last k ∉ Set.range (Fin.castSuccEmb : Fin k ↪ Fin (k + 1)) := by
    rintro ⟨i, hi⟩
    exact Fin.castSucc_ne_last i hi
  have hhead : q.head = catInitCfg (tm.extendTapes Fin.castSuccEmb) (enc a) cat := by
    change embed Fin.castSuccEmb p.head extraTapes extraPos = _
    rw [hh]
    refine Cfg.ext rfl rfl ?_ ?_ rfl
    · funext l
      refine Fin.lastCases ?_ (fun i => ?_) l
      · simp [catInitCfg, extraTapes]
      · change (embed Fin.castSuccEmb (tm.initCfg (enc a)) extraTapes extraPos).workTapes
          (Fin.castSuccEmb i) = _
        rw [embed_workTapes_embed]
        simp [catInitCfg, Fin.castSucc_ne_last, MultiTapeNTM.initCfg, Cfg.init]
    · funext l
      refine Fin.lastCases ?_ (fun i => ?_) l
      · simp [catInitCfg, extraPos]
      · change (embed Fin.castSuccEmb (tm.initCfg (enc a)) extraTapes extraPos).workTapePos
          (Fin.castSuccEmb i) = _
        rw [embed_workTapePos_embed]
        simp [catInitCfg, MultiTapeNTM.initCfg, Cfg.init]
  have hlast_halted : q.last.Halted := by
    change (embed Fin.castSuccEmb p.last extraTapes extraPos).state = none
    exact hl
  have hlast_out : q.last.output = [MultiTapeTM.indicator A a] := ho
  have hlast_cat : q.last.workTapes (Fin.last k) = fun z => some (cat z) := by
    change (embed Fin.castSuccEmb p.last extraTapes extraPos).workTapes (Fin.last k) = _
    simp [extraTapes]
  have hwork : workSpace q ≤ c₁ * s (enc a).length + c₂ := by
    have hEq : workSpace q = p.space := by
      change ∑ i : Fin k, (q.visitedByTapeHead i.castSucc).card =
        ∑ i : Fin k, (p.visitedByTapeHead i).card
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      exact p.visitedByTapeHead_map (embedHom tm Fin.castSuccEmb extraTapes extraPos)
        (fun c _ => embed_workTapePos_embed Fin.castSuccEmb c extraTapes extraPos i)
    exact hEq ▸ hs
  have hcat : catalyticSpace q ≤ 0 * 1 + 1 := by
    unfold catalyticSpace
    refine (q.spaceUsedByTape_le_card (S := {0}) ?_).trans (by simp)
    intro c hc
    obtain ⟨c₀, _, rfl⟩ := RelSeries.exists_of_mem_map hc
    simp [extraPos]
  exact ⟨q, hhead, hlast_halted, hlast_out, hlast_cat, ht, hwork, hcat⟩

/-- Adapter simulating a `(k + 1)`-tape catalytic machine on `k + 2` ordinary initially-blank work
tapes (representing the all-`false` initial catalyst): tape `Fin.last (k + 1)` tracks whether each
catalytic cell has been written, moving in lockstep with tape `(Fin.last k).castSucc`. -/
private def zeroCatSimAdapter (k : ℕ) (State : Type*) :
    MultiTapeNTM.Adapter (k + 1) (k + 2) Bool State State where
  read heads :=
    ⟨heads.inputSymbol, fun l =>
      if l = Fin.last k then
        match heads.workTapeSymbols (Fin.last (k + 1)) with
        | none => some false
        | some _ => heads.workTapeSymbols l.castSucc
      else heads.workTapeSymbols l.castSucc⟩
  action _ a :=
    { a with
      workTapes := fun l =>
        Fin.lastCases
          (if (a.workTapes (Fin.last k)).1.isSome then some (some true) else none,
           (a.workTapes (Fin.last k)).2)
          (fun j => a.workTapes j) l }

/-- Configuration projection from the `(k + 2)`-tape simulator (with `visited` shadow tape) back to
the `(k + 1)`-tape catalytic machine initialized with all `false`. -/
private def projectZeroCat {k : ℕ} {State : Type*} {input : List Bool}
    (c : Cfg (k + 2) Bool State input) : Cfg (k + 1) Bool State input where
  state := c.state
  inputPos := c.inputPos
  workTapes l :=
    if l = Fin.last k then
      fun z => match c.workTapes (Fin.last (k + 1)) z with
        | none => some false
        | some _ => c.workTapes l.castSucc z
    else c.workTapes l.castSucc
  workTapePos l := c.workTapePos l.castSucc
  output := c.output

private theorem tm_runFrom_zero {k : ℕ} {Symbol State : Type*} {input : List Symbol}
    (tm : MultiTapeTM k Symbol State) (cfg : Cfg k Symbol State input) :
    tm.runFrom cfg 0 = cfg := rfl

/-- Any catalytic computation in work space `s` and catalytic space `c` can be simulated
deterministically in ordinary space `O(s + c)` by initializing the catalytic tape to all `false`
using a lockstep `visited` shadow tape. -/
theorem CSPACE_subset_DSPACE {α : Type*} {enc : α ↪ List Bool} {s c : ℕ → ℕ} :
    CSPACE enc s c ⊆ DSPACE enc (fun n => s n + c n) := by
  rintro A ⟨c₁, c₂, c₃, c₄, t, k, State, hfin, tm, htm⟩
  rw [mem_DSPACE_iff]
  let tm' : MultiTapeTM (k + 2) Bool State := tm.adapt (zeroCatSimAdapter k State)
  refine ⟨max c₁ (2 * c₃), c₂ + 2 * c₄, t, k + 2, State, hfin, tm', fun a => ?_⟩
  obtain ⟨p, hh, hl, ho, -, hpt, hps, hpc⟩ := htm a (fun _ => false)
  have hsim : ∀ n,
      projectZeroCat (tm'.runFrom (tm'.initCfg (enc a)) n) =
        tm.runFrom (catInitCfg tm (enc a) (fun _ => false)) n ∧
      (tm'.runFrom (tm'.initCfg (enc a)) n).workTapePos (Fin.last (k + 1)) =
        (tm'.runFrom (tm'.initCfg (enc a)) n).workTapePos (Fin.last k).castSucc := by
    intro n
    induction n with
    | zero =>
      constructor
      · rw [tm_runFrom_zero, tm_runFrom_zero]
        refine Cfg.ext rfl rfl ?_ rfl rfl
        funext l
        by_cases hl' : l = Fin.last k
        · subst hl'
          funext z
          simp [projectZeroCat, catInitCfg, MultiTapeNTM.initCfg, Cfg.init]
        · simp [projectZeroCat, catInitCfg, MultiTapeNTM.initCfg, Cfg.init, hl']
      · rw [tm_runFrom_zero]
        simp [MultiTapeNTM.initCfg, Cfg.init]
    | succ n ih =>
      obtain ⟨hproj, hlock⟩ := ih
      rw [runFrom_succ, runFrom_succ, ← hproj]
      generalize tm'.runFrom (tm'.initCfg (enc a)) n = cfg at hlock ⊢
      cases hq : cfg.state with
      | none =>
        have hq' : (projectZeroCat cfg).state = none := hq
        rw [tm'.step_of_halt hq, tm.step_of_halt hq']
        exact ⟨rfl, hlock⟩
      | some q =>
        have hq' : (projectZeroCat cfg).state = some q := hq
        rw [tm'.step_of_state hq, tm.step_of_state hq']
        have hread : (zeroCatSimAdapter k State).read ⟨cfg.inputSymbol, cfg.workTapeSymbols⟩ =
            ⟨(projectZeroCat cfg).inputSymbol, (projectZeroCat cfg).workTapeSymbols⟩ := by
          refine HeadSymbols.ext rfl ?_
          funext l
          by_cases hl' : l = Fin.last k
          · subst hl'
            simp only [zeroCatSimAdapter, projectZeroCat, Cfg.workTapeSymbols,
              ↓reduceIte, hlock]
          · simp [zeroCatSimAdapter, projectZeroCat, Cfg.workTapeSymbols, hl']
        have htr : tm'.tr q cfg.inputSymbol cfg.workTapeSymbols =
            (zeroCatSimAdapter k State).action ⟨cfg.inputSymbol, cfg.workTapeSymbols⟩
              (tm.tr q (projectZeroCat cfg).inputSymbol (projectZeroCat cfg).workTapeSymbols) := by
          have htr0 : tm'.tr q cfg.inputSymbol cfg.workTapeSymbols =
              (zeroCatSimAdapter k State).action ⟨cfg.inputSymbol, cfg.workTapeSymbols⟩
                (tm.tr q
                  ((zeroCatSimAdapter k State).read ⟨cfg.inputSymbol, cfg.workTapeSymbols⟩).1
                  ((zeroCatSimAdapter k State).read ⟨cfg.inputSymbol, cfg.workTapeSymbols⟩).2) :=
            tr_iff.mp rfl
          rw [htr0, hread]
        rw [htr]
        generalize tm.tr q (projectZeroCat cfg).inputSymbol
          (projectZeroCat cfg).workTapeSymbols = act
        constructor
        · refine Cfg.ext rfl rfl ?_ ?_ rfl
          · funext l
            by_cases hl' : l = Fin.last k
            · subst hl'
              funext z
              simp only [projectZeroCat, ↓reduceIte, Action.apply_workTapes, zeroCatSimAdapter,
                Fin.lastCases_last, Fin.lastCases_castSucc]
              cases hw : (act.workTapes (Fin.last k)).1 with
              | none => simp
              | some sym =>
                simp only [Option.isSome_some, ↓reduceIte]
                by_cases hz : z = cfg.workTapePos (Fin.last k).castSucc
                · subst hz
                  simp [hlock]
                · have hz' : z ≠ cfg.workTapePos (Fin.last (k + 1)) := by
                    rw [hlock]; exact hz
                  simp [hz, hz']
            · simp [projectZeroCat, hl', Action.apply_workTapes, zeroCatSimAdapter,
                Fin.lastCases_castSucc]
          · funext l
            simp [projectZeroCat, Action.apply_workTapePos, zeroCatSimAdapter,
              Fin.lastCases_castSucc]
        · simp [Action.apply_workTapePos, zeroCatSimAdapter, Fin.lastCases_last,
            Fin.lastCases_castSucc, hlock]
  let q : tm'.RunPath (enc a) := RunPath.ofDeterministic tm' (tm'.initCfg (enc a)) p.length
  have hlast_p : tm.runFrom (catInitCfg tm (enc a) (fun _ => false)) p.length = p.last := by
    rw [← hh, runPath_last_eq_runFrom]
  have hproj_last : projectZeroCat q.last = p.last := by
    change projectZeroCat (tm'.runFrom (tm'.initCfg (enc a)) p.length) = p.last
    rw [(hsim p.length).1, hlast_p]
  rw [computesInTimeAndSpace_iff_exists_runPath]
  refine ⟨q, rfl, ?_, ?_, hpt, ?_⟩
  · change q.last.state = none
    have := congrArg Cfg.state hproj_last
    exact this.trans hl
  · have := congrArg Cfg.output hproj_last
    exact this.trans ho
  · have hvis_cast : ∀ j : Fin (k + 1),
        q.visitedByTapeHead j.castSucc = p.visitedByTapeHead j := by
      intro j
      ext z
      simp only [RunPath.mem_visitedByTapeHead]
      constructor
      · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
        refine ⟨p m, ⟨m, rfl⟩, ?_⟩
        have hp := runPath_apply_eq_runFrom (p := p) m
        have hq := runPath_apply_eq_runFrom (p := q) m
        change (p m).workTapePos j = (q m).workTapePos j.castSucc
        rw [hp, hq, hh]
        change (tm.runFrom (catInitCfg tm (enc a) (fun _ => false)) m.val).workTapePos j =
          (tm'.runFrom (tm'.initCfg (enc a)) m.val).workTapePos j.castSucc
        rw [← (hsim m.val).1]
        rfl
      · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
        refine ⟨q m, ⟨m, rfl⟩, ?_⟩
        have hp := runPath_apply_eq_runFrom (p := p) m
        have hq := runPath_apply_eq_runFrom (p := q) m
        change (q m).workTapePos j.castSucc = (p m).workTapePos j
        rw [hp, hq, hh]
        change (tm'.runFrom (tm'.initCfg (enc a)) m.val).workTapePos j.castSucc =
          (tm.runFrom (catInitCfg tm (enc a) (fun _ => false)) m.val).workTapePos j
        rw [← (hsim m.val).1]
        rfl
    have hvis_shadow : q.visitedByTapeHead (Fin.last (k + 1)) =
        p.visitedByTapeHead (Fin.last k) := by
      rw [← hvis_cast (Fin.last k)]
      ext z
      simp only [RunPath.mem_visitedByTapeHead]
      constructor <;> rintro ⟨_, ⟨m, rfl⟩, rfl⟩ <;> refine ⟨q m, ⟨m, rfl⟩, ?_⟩
      · exact ((hsim m.val).2).symm
      · exact (hsim m.val).2
    have hsp_eq : q.space = workSpace p + 2 * catalyticSpace p := by
      change ∑ l : Fin (k + 2), (q.visitedByTapeHead l).card =
        (∑ i : Fin k, (p.visitedByTapeHead i.castSucc).card) +
        2 * (p.visitedByTapeHead (Fin.last k)).card
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [hvis_cast, hvis_shadow]
      omega
    rw [hsp_eq]
    have hle1 : c₁ ≤ max c₁ (2 * c₃) := le_max_left _ _
    have hle2 : 2 * c₃ ≤ max c₁ (2 * c₃) := le_max_right _ _
    nlinarith

/-- **Finite-catalyst locality**: if two initial catalysts `cat₁, cat₂ : ℤ → Bool` agree on every
cell visited by the catalytic head along the `t`-step run from `cat₁`, then the two runs visit the
exact same configurations on all regular tapes, head positions, output, and visited catalytic cells,
and leave every unvisited catalytic cell untouched. -/
theorem runFrom_eq_of_cat_agree_on_visited {k : ℕ} {State : Type*}
    (tm : MultiTapeTM (k + 1) Bool State) (input : List Bool) (cat₁ cat₂ : ℤ → Bool) (t : ℕ)
    (hagree : ∀ z ∈ (RunPath.ofDeterministic tm (catInitCfg tm input cat₁) t).visitedByTapeHead
        (Fin.last k), cat₁ z = cat₂ z) :
    let c₁ := tm.runFrom (catInitCfg tm input cat₁) t
    let c₂ := tm.runFrom (catInitCfg tm input cat₂) t
    c₁.state = c₂.state ∧ c₁.inputPos = c₂.inputPos ∧ c₁.output = c₂.output ∧
    c₁.workTapePos = c₂.workTapePos ∧
    (∀ i : Fin k, c₁.workTapes i.castSucc = c₂.workTapes i.castSucc) ∧
    (∀ z ∈ (RunPath.ofDeterministic tm (catInitCfg tm input cat₁) t).visitedByTapeHead
        (Fin.last k), c₁.workTapes (Fin.last k) z = c₂.workTapes (Fin.last k) z) ∧
    (∀ z ∉ (RunPath.ofDeterministic tm (catInitCfg tm input cat₁) t).visitedByTapeHead
        (Fin.last k), c₂.workTapes (Fin.last k) z = some (cat₂ z)) := by
  let S := (RunPath.ofDeterministic tm (catInitCfg tm input cat₁) t).visitedByTapeHead (Fin.last k)
  have hstep : ∀ m ≤ t,
      let c₁ := tm.runFrom (catInitCfg tm input cat₁) m
      let c₂ := tm.runFrom (catInitCfg tm input cat₂) m
      c₁.state = c₂.state ∧ c₁.inputPos = c₂.inputPos ∧ c₁.output = c₂.output ∧
      c₁.workTapePos = c₂.workTapePos ∧
      (∀ i : Fin k, c₁.workTapes i.castSucc = c₂.workTapes i.castSucc) ∧
      (∀ z ∈ S, c₁.workTapes (Fin.last k) z = c₂.workTapes (Fin.last k) z) ∧
      (∀ z ∉ S, c₂.workTapes (Fin.last k) z = some (cat₂ z)) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨rfl, rfl, rfl, rfl, fun i => ?_, fun z hz => ?_, fun z _ => ?_⟩
      · rw [tm_runFrom_zero, tm_runFrom_zero]; simp [catInitCfg, Fin.castSucc_ne_last]
      · rw [tm_runFrom_zero, tm_runFrom_zero]; simp [catInitCfg, hagree z hz]
      · rw [tm_runFrom_zero]; simp [catInitCfg]
    | succ m ih =>
      obtain ⟨hst, hip, hout, hpos, hwork, hcatIn, hcatOut⟩ := ih (by omega)
      have hposMem : (tm.runFrom (catInitCfg tm input cat₁) m).workTapePos (Fin.last k) ∈ S := by
        refine (RunPath.mem_visitedByTapeHead _).mpr ?_
        have hmlt : m < (RunPath.ofDeterministic tm (catInitCfg tm input cat₁) t).length + 1 := by
          change m < t + 1; omega
        exact ⟨_, ⟨⟨m, hmlt⟩, rfl⟩, rfl⟩
      rw [runFrom_succ, runFrom_succ]
      set d₁ := tm.runFrom (catInitCfg tm input cat₁) m
      set d₂ := tm.runFrom (catInitCfg tm input cat₂) m
      cases hq : d₁.state with
      | none =>
        have hq₂ : d₂.state = none := hst.symm.trans hq
        rw [tm.step_of_halt hq, tm.step_of_halt hq₂]
        exact ⟨hst, hip, hout, hpos, hwork, hcatIn, hcatOut⟩
      | some q =>
        have hq₂ : d₂.state = some q := hst.symm.trans hq
        rw [tm.step_of_state hq, tm.step_of_state hq₂]
        have hinp : d₁.inputSymbol = d₂.inputSymbol := by
          simp [Cfg.inputSymbol, hip]
        have hsyms : d₁.workTapeSymbols = d₂.workTapeSymbols := by
          funext l
          refine Fin.lastCases ?_ (fun i => ?_) l
          · simp only [Cfg.workTapeSymbols, ← hpos]
            exact hcatIn _ hposMem
          · simp [Cfg.workTapeSymbols, hpos, hwork i]
        rw [hinp, hsyms]
        generalize tm.tr q d₂.inputSymbol d₂.workTapeSymbols = act
        refine ⟨rfl, ?_, ?_, ?_, fun i => ?_, fun z hz => ?_, fun z hz => ?_⟩
        · simp [Action.apply, hip]
        · simp [Action.apply, hout]
        · funext l; simp [Action.apply_workTapePos, hpos]
        · simp [Action.apply_workTapes, hpos, hwork i]
        · simp only [Action.apply_workTapes, ← hpos]
          cases hw : (act.workTapes (Fin.last k)).1 with
          | none => exact hcatIn z hz
          | some sym =>
            by_cases hzm : z = d₁.workTapePos (Fin.last k)
            · subst hzm; simp
            · simp [hzm, hcatIn z hz]
        · have hne : z ≠ d₂.workTapePos (Fin.last k) := by
            rw [← hpos]; intro h; exact hz (h ▸ hposMem)
          simp only [Action.apply_workTapes]
          cases hw : (act.workTapes (Fin.last k)).1 with
          | none => exact hcatOut z hz
          | some sym => simp [hne, hcatOut z hz]
  exact hstep t le_rfl

/-! ### Part 2: `CatTransformsTapes` Combinator Layer -/

/-- The configuration of a `(k + 1)`-tape catalytic machine whose regular work tapes `i.castSucc`
hold words `ws i` with heads at `0`, whose catalytic tape `Fin.last k` holds `fun z => some (cat z)`
with head at `pos`, whose input head is at `1`, in state `q`, with output `out`. -/
@[expose] def catWordsCfg {k : ℕ} {State : Type*} (input : List Bool) (q : Option State)
    (ws : Fin k → List Bool) (cat : ℤ → Bool) (pos : ℤ) (out : List Bool) :
    Cfg (k + 1) Bool State input where
  state := q
  inputPos := 1
  workTapes l := Fin.lastCases (fun z => some (cat z)) (fun i => tapeOfList (ws i)) l
  workTapePos l := Fin.lastCases pos (fun _ => 0) l
  output := out

@[simp] theorem catWordsCfg_state {k : ℕ} {State : Type*} (input : List Bool) (q : Option State)
    (ws : Fin k → List Bool) (cat : ℤ → Bool) (pos : ℤ) (out : List Bool) :
    (catWordsCfg input q ws cat pos out).state = q := rfl

@[simp] theorem catWordsCfg_inputPos {k : ℕ} {State : Type*} (input : List Bool)
    (q : Option State) (ws : Fin k → List Bool) (cat : ℤ → Bool) (pos : ℤ) (out : List Bool) :
    (catWordsCfg input q ws cat pos out).inputPos = 1 := rfl

@[simp] theorem catWordsCfg_output {k : ℕ} {State : Type*} (input : List Bool) (q : Option State)
    (ws : Fin k → List Bool) (cat : ℤ → Bool) (pos : ℤ) (out : List Bool) :
    (catWordsCfg input q ws cat pos out).output = out := rfl

@[simp] theorem catWordsCfg_workTapes_castSucc {k : ℕ} {State : Type*} (input : List Bool)
    (q : Option State) (ws : Fin k → List Bool) (cat : ℤ → Bool) (pos : ℤ) (out : List Bool)
    (i : Fin k) :
    (catWordsCfg input q ws cat pos out).workTapes i.castSucc = tapeOfList (ws i) := by
  simp [catWordsCfg]

@[simp] theorem catWordsCfg_workTapes_last {k : ℕ} {State : Type*} (input : List Bool)
    (q : Option State) (ws : Fin k → List Bool) (cat : ℤ → Bool) (pos : ℤ) (out : List Bool) :
    (catWordsCfg input q ws cat pos out).workTapes (Fin.last k) = fun z => some (cat z) := by
  simp [catWordsCfg]

@[simp] theorem catWordsCfg_workTapePos_castSucc {k : ℕ} {State : Type*} (input : List Bool)
    (q : Option State) (ws : Fin k → List Bool) (cat : ℤ → Bool) (pos : ℤ) (out : List Bool)
    (i : Fin k) :
    (catWordsCfg input q ws cat pos out).workTapePos i.castSucc = 0 := by
  simp [catWordsCfg]

@[simp] theorem catWordsCfg_workTapePos_last {k : ℕ} {State : Type*} (input : List Bool)
    (q : Option State) (ws : Fin k → List Bool) (cat : ℤ → Bool) (pos : ℤ) (out : List Bool) :
    (catWordsCfg input q ws cat pos out).workTapePos (Fin.last k) = pos := by
  simp [catWordsCfg]

theorem catInitCfg_eq_catWordsCfg {k : ℕ} {State : Type*} (tm : MultiTapeTM (k + 1) Bool State)
    (input : List Bool) (cat : ℤ → Bool) :
    catInitCfg tm input cat = catWordsCfg input (some tm.q₀) (fun _ => []) cat 0 [] := by
  refine Cfg.ext rfl rfl ?_ ?_ rfl
  · funext l
    refine Fin.lastCases ?_ (fun i => ?_) l
    · simp [catInitCfg, catWordsCfg]
    · simp [catInitCfg, catWordsCfg, Fin.castSucc_ne_last]
  · funext l
    refine Fin.lastCases ?_ (fun i => ?_) l <;> simp [catInitCfg, catWordsCfg]

/-- Every regular work-tape head (`i.castSucc`) stays within `[-r, r]` along the run path `p`. -/
@[expose] def WorkInWindow {k : ℕ} {State : Type*} {tm : MultiTapeTM (k + 1) Bool State}
    {input : List Bool} (p : tm.RunPath input) (r : ℕ) : Prop :=
  ∀ c ∈ p, ∀ i : Fin k, c.workTapePos i.castSucc ∈ window r

theorem WorkInWindow.mono {k : ℕ} {State : Type*} {tm : MultiTapeTM (k + 1) Bool State}
    {input : List Bool} {p : tm.RunPath input} {r r' : ℕ}
    (h : WorkInWindow p r) (hrr' : r ≤ r') : WorkInWindow p r' :=
  fun c hc i => mem_window.mpr ((mem_window.mp (h c hc i)).trans hrr')

theorem WorkInWindow.workSpace_le {k : ℕ} {State : Type*} {tm : MultiTapeTM (k + 1) Bool State}
    {input : List Bool} {p : tm.RunPath input} {r : ℕ} (h : WorkInWindow p r) :
    workSpace p ≤ k * (2 * r + 1) := by
  unfold workSpace
  calc ∑ i : Fin k, p.spaceUsedByTape i.castSucc
      ≤ ∑ _i : Fin k, (window r).card :=
        Finset.sum_le_sum fun i _ => p.spaceUsedByTape_le_card fun c hc => h c hc i
    _ = k * (2 * r + 1) := by simp

theorem WorkInWindow.smash {k : ℕ} {State : Type*} {tm : MultiTapeTM (k + 1) Bool State}
    {input : List Bool} {p q : tm.RunPath input} {h : p.last = q.head} {r : ℕ}
    (hp : WorkInWindow p r) (hq : WorkInWindow q r) : WorkInWindow (p.smash q h) r :=
  fun _ hc => (RelSeries.mem_or_mem_of_mem_smash hc).elim (hp _) (hq _)

/-- Catalytic word-level tape-transformer specification: starting in `catWordsCfg` on regular words
`ws` and catalytic tape `(cat, pos)` satisfying `P`, the machine halts in `catWordsCfg` with updated
`(ws', cat', pos')` and appended output `emitted` satisfying `Q`, taking at most `t` steps, keeping
all regular work heads inside `[-workRad, workRad]`, and visiting only catalytic cells in `catSet`.
-/
@[expose] def CatTransformsTapes {k : ℕ} {State : Type*} (tm : MultiTapeTM (k + 1) Bool State)
    (P : List Bool → (Fin k → List Bool) → (ℤ → Bool) → ℤ → Prop)
    (Q : List Bool → (Fin k → List Bool) → (ℤ → Bool) → ℤ →
      (Fin k → List Bool) → (ℤ → Bool) → ℤ → List Bool → Prop)
    (t workRad : ℕ) (catSet : Finset ℤ) : Prop :=
  ∀ (input : List Bool) (ws : Fin k → List Bool) (cat : ℤ → Bool) (pos : ℤ) (out : List Bool),
    P input ws cat pos →
    ∃ ws' cat' pos' emitted, Q input ws cat pos ws' cat' pos' emitted ∧
      ∃ p : tm.RunPath input,
        p.head = catWordsCfg input (some tm.q₀) ws cat pos out ∧
        p.last = catWordsCfg input none ws' cat' pos' (out ++ emitted) ∧
        p.length ≤ t ∧
        WorkInWindow p workRad ∧
        p.visitedByTapeHead (Fin.last k) ⊆ catSet

theorem CatTransformsTapes.imp {k : ℕ} {State : Type*} {tm : MultiTapeTM (k + 1) Bool State}
    {P P' : List Bool → (Fin k → List Bool) → (ℤ → Bool) → ℤ → Prop}
    {Q Q' : List Bool → (Fin k → List Bool) → (ℤ → Bool) → ℤ →
      (Fin k → List Bool) → (ℤ → Bool) → ℤ → List Bool → Prop}
    {t t' r r' : ℕ} {C C' : Finset ℤ}
    (h : CatTransformsTapes tm P Q t r C)
    (hP : ∀ input ws cat pos, P' input ws cat pos → P input ws cat pos)
    (hQ : ∀ input ws cat pos ws' cat' pos' e, P' input ws cat pos →
      Q input ws cat pos ws' cat' pos' e → Q' input ws cat pos ws' cat' pos' e)
    (ht : t ≤ t') (hr : r ≤ r') (hC : C ⊆ C') :
    CatTransformsTapes tm P' Q' t' r' C' := by
  intro input ws cat pos out hP'
  obtain ⟨ws', cat', pos', e, hq, p, hh, hl, hpt, hwin, hcat⟩ :=
    h input ws cat pos out (hP input ws cat pos hP')
  exact ⟨ws', cat', pos', e, hQ input ws cat pos ws' cat' pos' e hP' hq, p, hh, hl,
    hpt.trans ht, hwin.mono hr, hcat.trans hC⟩

theorem CatTransformsTapes.mono {k : ℕ} {State : Type*} {tm : MultiTapeTM (k + 1) Bool State}
    {P : List Bool → (Fin k → List Bool) → (ℤ → Bool) → ℤ → Prop}
    {Q : List Bool → (Fin k → List Bool) → (ℤ → Bool) → ℤ →
      (Fin k → List Bool) → (ℤ → Bool) → ℤ → List Bool → Prop}
    {t t' r r' : ℕ} {C C' : Finset ℤ}
    (h : CatTransformsTapes tm P Q t r C)
    (ht : t ≤ t') (hr : r ≤ r') (hC : C ⊆ C') :
    CatTransformsTapes tm P Q t' r' C' :=
  h.imp (fun _ _ _ _ => id) (fun _ _ _ _ _ _ _ _ _ => id) ht hr hC

/-- **Lifting an ordinary work-tape transformer** onto a catalytic machine via `extendTapes
Fin.castSuccEmb`: leaves the catalytic tape and head completely untouched (`catSet = {pos}`), and
keeps every regular work head within `[-s, s]`. -/
theorem catTransformsTapes_liftWork {k : ℕ} {State : Type*} {tm : MultiTapeTM k Bool State}
    {P : List Bool → (Fin k → List Bool) → Prop}
    {Q : List Bool → (Fin k → List Bool) → (Fin k → List Bool) → List Bool → Prop}
    {t s : ℕ} (h : TransformsTapes tm P Q t s) (pos₀ : ℤ) :
    CatTransformsTapes (tm.extendTapes Fin.castSuccEmb)
      (fun input ws _ pos => P input ws ∧ pos = pos₀)
      (fun input ws cat pos ws' cat' pos' e =>
        Q input ws ws' e ∧ cat' = cat ∧ pos' = pos)
      t s {pos₀} := by
  intro input ws cat pos out ⟨hP, rfl⟩
  obtain ⟨ws', e, hQ, p, hh, hl, hpt, hps⟩ := h input ws out hP
  let extraTapes : Fin (k + 1) → ℤ → Option Bool := fun _ z => some (cat z)
  let extraPos : Fin (k + 1) → ℤ := fun _ => pos
  let q := p.map (embedHom tm Fin.castSuccEmb extraTapes extraPos)
  have hnotmem : Fin.last k ∉ Set.range (Fin.castSuccEmb : Fin k ↪ Fin (k + 1)) := by
    rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi
  have hcfg_eq : ∀ (st : Option State) (w : Fin k → List Bool) (o : List Bool),
      embed Fin.castSuccEmb (wordsCfg input st w o) extraTapes extraPos =
        catWordsCfg input st w cat pos o := by
    intro st w o
    refine Cfg.ext rfl rfl ?_ ?_ rfl
    · funext l
      refine Fin.lastCases ?_ (fun i => ?_) l
      · simp [extraTapes]
      · simpa [wordsCfg] using embed_workTapes_embed Fin.castSuccEmb
          (wordsCfg input st w o) extraTapes extraPos i
    · funext l
      refine Fin.lastCases ?_ (fun i => ?_) l
      · simp [extraPos]
      · simpa [wordsCfg] using embed_workTapePos_embed Fin.castSuccEmb
          (wordsCfg input st w o) extraTapes extraPos i
  have hwinP : p.InWindow s :=
    RunPath.inWindow_of_space_le (fun i => by rw [hh]; rfl) hps
  refine ⟨ws', cat, pos, e, ⟨hQ, rfl, rfl⟩, q, ?_, ?_, hpt, ?_, ?_⟩
  · change embed Fin.castSuccEmb p.head extraTapes extraPos = _
    rw [hh, hcfg_eq]; rfl
  · change embed Fin.castSuccEmb p.last extraTapes extraPos = _
    rw [hl, hcfg_eq]
  · intro c hc i
    obtain ⟨c₀, hc₀, rfl⟩ := RelSeries.exists_of_mem_map hc
    change (embed Fin.castSuccEmb c₀ extraTapes extraPos).workTapePos (Fin.castSuccEmb i) ∈ window s
    rw [embed_workTapePos_embed Fin.castSuccEmb c₀ extraTapes extraPos i]
    exact hwinP c₀ hc₀ i
  · intro z hz
    obtain ⟨c, hc, rfl⟩ := q.mem_visitedByTapeHead.mp hz
    obtain ⟨c₀, _, rfl⟩ := RelSeries.exists_of_mem_map hc
    change (embed Fin.castSuccEmb c₀ extraTapes extraPos).workTapePos (Fin.last k) ∈ {pos}
    rw [embed_workTapePos_of_notMem_range _ _ _ _ hnotmem]
    simp [extraPos]

/-- **Sequential composition of catalytic tape transformers**: time adds, work-head window takes
the maximum (never blows up across steps), and visited catalytic cells take the union. -/
theorem catTransformsTapes_seq {k : ℕ} {S₀ S₁ : Type*}
    {tm₀ : MultiTapeTM (k + 1) Bool S₀} {tm₁ : MultiTapeTM (k + 1) Bool S₁}
    {P₀ P₁ : List Bool → (Fin k → List Bool) → (ℤ → Bool) → ℤ → Prop}
    {Q₀ Q₁ : List Bool → (Fin k → List Bool) → (ℤ → Bool) → ℤ →
      (Fin k → List Bool) → (ℤ → Bool) → ℤ → List Bool → Prop}
    {t₀ r₀ t₁ r₁ : ℕ} {C₀ C₁ : Finset ℤ}
    (h₀ : CatTransformsTapes tm₀ P₀ Q₀ t₀ r₀ C₀)
    (h₁ : CatTransformsTapes tm₁ P₁ Q₁ t₁ r₁ C₁)
    (hmid : ∀ input ws cat pos ws' cat' pos' e,
      P₀ input ws cat pos → Q₀ input ws cat pos ws' cat' pos' e → P₁ input ws' cat' pos') :
    CatTransformsTapes (tm₀.seq tm₁) P₀
      (fun input ws cat pos ws'' cat'' pos'' e =>
        ∃ ws' cat' pos' e₀ e₁,
          Q₀ input ws cat pos ws' cat' pos' e₀ ∧
          Q₁ input ws' cat' pos' ws'' cat'' pos'' e₁ ∧
          e = e₀ ++ e₁)
      (t₀ + t₁) (max r₀ r₁) (C₀ ∪ C₁) := by
  intro input ws cat pos out hP₀
  obtain ⟨ws', cat', pos', e₀, hQ₀, p₀, hh₀, hl₀, ht₀, hwin₀, hcat₀⟩ :=
    h₀ input ws cat pos out hP₀
  obtain ⟨ws'', cat'', pos'', e₁, hQ₁, p₁, hh₁, hl₁, ht₁, hwin₁, hcat₁⟩ :=
    h₁ input ws' cat' pos' (out ++ e₀) (hmid input ws cat pos ws' cat' pos' e₀ hP₀ hQ₀)
  obtain ⟨p, hh, hl, ht, -, hvis⟩ := exists_runPath_seq (p₀ := p₀) (p₁ := p₁)
    (by rw [hl₀]; rfl) (by rw [hh₁, hl₀]; rfl)
  refine ⟨ws'', cat'', pos'', e₀ ++ e₁, ⟨ws', cat', pos', e₀, e₁, hQ₀, hQ₁, rfl⟩, p, ?_, ?_,
    ht.trans (Nat.add_le_add ht₀ ht₁), ?_,
    (hvis (Fin.last k)).trans (Finset.union_subset_union hcat₀ hcat₁)⟩
  · rw [hh, hh₀]; rfl
  · rw [hl, hl₁, List.append_assoc]; rfl
  · intro c hc i
    have hmem : c.workTapePos i.castSucc ∈ p.visitedByTapeHead i.castSucc :=
      p.mem_visitedByTapeHead.mpr ⟨c, hc, rfl⟩
    rcases Finset.mem_union.mp (hvis i.castSucc hmem) with hm | hm
    · obtain ⟨c₀, hc₀, heq⟩ := p₀.mem_visitedByTapeHead.mp hm
      exact heq ▸ (hwin₀.mono (le_max_left r₀ r₁)) c₀ hc₀ i
    · obtain ⟨c₁, hc₁, heq⟩ := p₁.mem_visitedByTapeHead.mp hm
      exact heq ▸ (hwin₁.mono (le_max_right r₀ r₁)) c₁ hc₁ i

/-- One-state blank test on regular work tape `i.castSucc` of a `(k + 1)`-tape catalytic machine. -/
@[expose] def catBlankTest {k : ℕ} (i : Fin k) : MultiTapeTM (k + 1) Bool Unit :=
  ofTr () fun _ _ work =>
    { inputTape := 0, workTapes := fun _ => (none, 0), output := none,
      state := (work i.castSucc).map fun _ => () }

/-- Repeat `tm` until regular work tape `i.castSucc` is blank at cell `0`. -/
noncomputable abbrev catRepeatUntilBlank {k : ℕ} {State : Type*} (i : Fin k)
    (tm : MultiTapeTM (k + 1) Bool State) : MultiTapeTM (k + 1) Bool (State ⊕ Unit) :=
  combine tm (catBlankTest i) (handOver ()) (Option.map fun _ => .inl tm.q₀) (.inl tm.q₀)

/-- One round of `catRepeatUntilBlank i tm` on a catalytic machine. -/
private theorem catRepeatUntilBlank_exists_round {k : ℕ} {State : Type*}
    {tm : MultiTapeTM (k + 1) Bool State} (i : Fin k)
    {P : List Bool → (Fin k → List Bool) → (ℤ → Bool) → ℤ → Prop}
    {Q : List Bool → (Fin k → List Bool) → (ℤ → Bool) → ℤ →
      (Fin k → List Bool) → (ℤ → Bool) → ℤ → List Bool → Prop}
    {t r : ℕ} {C : Finset ℤ}
    (h : CatTransformsTapes tm P Q t r C) {input : List Bool}
    {ws : Fin k → List Bool} {cat : ℤ → Bool} {pos : ℤ} (out : List Bool)
    (hP : P input ws cat pos) :
    ∃ ws' cat' pos' e, Q input ws cat pos ws' cat' pos' e ∧
      ∃ p : (catRepeatUntilBlank i tm).RunPath input,
        p.head = catWordsCfg input (some (.inl tm.q₀)) ws cat pos out ∧
        p.last = catWordsCfg input (if ws' i = [] then none else some (.inl tm.q₀))
          ws' cat' pos' (out ++ e) ∧
        p.length ≤ t + 1 ∧
        WorkInWindow p r ∧
        p.visitedByTapeHead (Fin.last k) ⊆ insert pos' C := by
  obtain ⟨ws', cat', pos', e, hQ, p, hhead, hlast, htime, hwin, hcat⟩ :=
    h input ws cat pos out hP
  obtain ⟨q, hqhead, hqlast, hqlen, hqmem⟩ := p.exists_running (by rw [hlast]; rfl)
  let f : (tm.runningStepRel input).Hom ((catRepeatUntilBlank i tm).stepRel input) :=
    combineLeftHom (handOver_some _)
  have hcheck : (catRepeatUntilBlank i tm).step
      (catWordsCfg input (some (.inr () : State ⊕ Unit)) ws' cat' pos' (out ++ e)) =
      catWordsCfg input (if ws' i = [] then none else some (.inl tm.q₀))
        ws' cat' pos' (out ++ e) := by
    rw [step_of_state rfl]
    set cfg' := catWordsCfg input (some (.inr () : State ⊕ Unit)) ws' cat' pos' (out ++ e)
    have hsym : cfg'.workTapeSymbols i.castSucc = (ws' i).head? := by
      simp [cfg', Cfg.workTapeSymbols, tapeOfList_zero]
    have htr : (catRepeatUntilBlank i tm).tr (.inr ()) cfg'.inputSymbol cfg'.workTapeSymbols =
        { inputTape := 0, workTapes := fun _ => (none, 0), output := none,
          state := Option.map (fun _ => .inl tm.q₀)
            ((cfg'.workTapeSymbols i.castSucc).map fun _ => ()) } := by
      have hbt : (catBlankTest i).tr () cfg'.inputSymbol cfg'.workTapeSymbols =
          { inputTape := 0, workTapes := fun _ => (none, 0), output := none,
            state := (cfg'.workTapeSymbols i.castSucc).map fun _ => () } :=
        tr_iff.mp rfl
      refine (tr_iff.mp (rfl : (catRepeatUntilBlank i tm).Tr (.inr ()) cfg'.inputSymbol
        cfg'.workTapeSymbols _)).trans ?_
      change (Adapter.mapState (Option.map fun (_ : Unit) => (Sum.inl tm.q₀ : State ⊕ Unit))).action
        ⟨cfg'.inputSymbol, cfg'.workTapeSymbols⟩
        ((catBlankTest i).tr () cfg'.inputSymbol cfg'.workTapeSymbols) = _
      rw [hbt]
      rfl
    rw [htr, hsym]
    cases hw : ws' i <;>
      refine Cfg.ext ?_ ?_ ?_ ?_ ?_
    · simp [Action.apply]
    · simp [Action.apply, cfg']
    · funext l
      simp [Action.apply_workTapes, cfg', catWordsCfg]
    · funext l
      simp [Action.apply_workTapePos, cfg', catWordsCfg]
    · simp [Action.apply, cfg']
    · simp [Action.apply]
    · simp [Action.apply, cfg']
    · funext l
      simp [Action.apply_workTapes, cfg', catWordsCfg]
    · funext l
      simp [Action.apply_workTapePos, cfg', catWordsCfg]
    · simp [Action.apply, cfg']
  have hstepLast : (catRepeatUntilBlank i tm).Step (f q.last)
      (catWordsCfg input (if ws' i = [] then none else some (.inl tm.q₀))
        ws' cat' pos' (out ++ e)) := by
    have hfl : f q.last = catWordsCfg input (some (.inr ())) ws' cat' pos' (out ++ e) := by
      simp [f, hqlast, hlast, Cfg.mapState, handOver_none, catWordsCfg]
    rw [hfl]
    exact MultiTapeTM.step_iff.mpr hcheck
  let rpath : (catRepeatUntilBlank i tm).RunPath input :=
    (q.map f).snoc
      (catWordsCfg input (if ws' i = [] then none else some (.inl tm.q₀))
        ws' cat' pos' (out ++ e)) hstepLast
  refine ⟨ws', cat', pos', e, hQ, rpath, ?_, ?_, ?_, ?_, ?_⟩
  · simp [rpath, f, hqhead, hhead, Cfg.mapState, handOver_some, catWordsCfg]
  · exact RelSeries.last_snoc _ _ _
  · change q.length + 1 ≤ t + 1
    omega
  · intro c hc j
    rcases RelSeries.mem_snoc.mp hc with hc | rfl
    · obtain ⟨c₀, hc₀, rfl⟩ := RelSeries.exists_of_mem_map hc
      exact hwin c₀ (hqmem c₀ hc₀) j
    · simp [mem_window]
  · intro z hz
    obtain ⟨c, hc, rfl⟩ := rpath.mem_visitedByTapeHead.mp hz
    rcases RelSeries.mem_snoc.mp hc with hc | rfl
    · obtain ⟨c₀, hc₀, rfl⟩ := RelSeries.exists_of_mem_map hc
      exact Finset.mem_insert_of_mem (hcat (p.mem_visitedByTapeHead.mpr ⟨c₀, hqmem c₀ hc₀, rfl⟩))
    · simp only [catWordsCfg_workTapePos_last]
      exact Finset.mem_insert_self _ _

/-- **Catalytic repeat-until-blank loop**: preserves the uniform regular work-head window `r`
(with zero blowup in `r`!) and stays inside the catalytic cell set `C`. -/
theorem catTransformsTapes_repeatUntilBlank {k : ℕ} {State : Type*}
    (i : Fin k) {tm : MultiTapeTM (k + 1) Bool State}
    {P : ℕ → List Bool → (Fin k → List Bool) → (ℤ → Bool) → ℤ → List Bool → Prop}
    {R : List Bool → (Fin k → List Bool) → (ℤ → Bool) → ℤ → List Bool → Prop}
    {rounds t r : ℕ} {C : Finset ℤ}
    (hround : ∀ n < rounds, ∀ emitted, CatTransformsTapes tm
      (fun input ws cat pos => P n input ws cat pos emitted)
      (fun input _ _ _ ws' cat' pos' e =>
        P (n + 1) input ws' cat' pos' (emitted ++ e) ∧ ws' i ≠ [] ∧ pos' ∈ C) t r C)
    (hstop : ∀ emitted, CatTransformsTapes tm
      (fun input ws cat pos => P rounds input ws cat pos emitted)
      (fun input _ _ _ ws' cat' pos' e =>
        R input ws' cat' pos' (emitted ++ e) ∧ ws' i = [] ∧ pos' ∈ C) t r C)
    (hinitPos : ∀ input ws cat pos, P 0 input ws cat pos [] → pos ∈ C) :
    CatTransformsTapes (catRepeatUntilBlank i tm)
      (fun input ws cat pos => P 0 input ws cat pos [])
      (fun input _ _ _ ws' cat' pos' emitted => R input ws' cat' pos' emitted)
      ((rounds + 1) * (t + 1)) r C := by
  intro input ws cat pos out hP0
  set start := catWordsCfg (State := State ⊕ Unit) input (some (.inl tm.q₀)) ws cat pos out
    with hstart
  have hrec : ∀ n ≤ rounds,
      ∃ (p : (catRepeatUntilBlank i tm).RunPath input)
        (wsn : Fin k → List Bool) (catn : ℤ → Bool) (posn : ℤ) (acc : List Bool),
        p.head = start ∧
        p.last = catWordsCfg input (some (.inl tm.q₀)) wsn catn posn (out ++ acc) ∧
        p.length ≤ n * (t + 1) ∧
        WorkInWindow p r ∧
        p.visitedByTapeHead (Fin.last k) ⊆ C ∧
        P n input wsn catn posn acc := by
    intro n hn
    induction n with
    | zero =>
      refine ⟨.singleton _ start, ws, cat, pos, [], rfl, by simp [hstart], by simp, ?_, ?_, hP0⟩
      · rintro _ ⟨_, h⟩ j
        rw [← h]; simp [RelSeries.singleton, hstart, mem_window]
      · intro z hz
        obtain ⟨_, ⟨m, rfl⟩, rfl⟩ := (RunPath.mem_visitedByTapeHead _).mp hz
        have hpos_eq :
            (RelSeries.singleton ((catRepeatUntilBlank i tm).stepRel input) start m).workTapePos
              (Fin.last k) = pos := by
          simp [RelSeries.singleton, hstart]
        rw [hpos_eq]
        exact hinitPos input ws cat pos hP0
    | succ n ih =>
      obtain ⟨p, wsn, catn, posn, acc, hhead, hlast, hlen, hwin, hcatp, hPn⟩ := ih (by omega)
      obtain ⟨wsn', catn', posn', e, hQ, q, hqhead, hqlast, hqlen, hqwin, hcatq⟩ :=
        catRepeatUntilBlank_exists_round i (hround n (by omega) acc) (out ++ acc) hPn
      have hne : wsn' i ≠ [] := hQ.2.1
      simp only [hne, ↓reduceIte, List.append_assoc] at hqlast
      have hcatq' : q.visitedByTapeHead (Fin.last k) ⊆ C :=
        hcatq.trans (Finset.insert_subset hQ.2.2 Finset.Subset.rfl)
      let pq : (catRepeatUntilBlank i tm).RunPath input := p.smash q (hlast.trans hqhead.symm)
      refine ⟨pq, wsn', catn', posn', acc ++ e,
        by simp [pq, hhead], by simp [pq, hqlast], ?_, hwin.smash hqwin, ?_, hQ.1⟩
      · have hlenpq : pq.length = p.length + q.length := RelSeries.smash_length p q _
        nlinarith
      · intro z hz
        obtain ⟨c, hc, rfl⟩ := pq.mem_visitedByTapeHead.mp hz
        rcases RelSeries.mem_or_mem_of_mem_smash hc with hc | hc
        · exact hcatp (p.mem_visitedByTapeHead.mpr ⟨c, hc, rfl⟩)
        · exact hcatq' (q.mem_visitedByTapeHead.mpr ⟨c, hc, rfl⟩)
  obtain ⟨p, wsLast, catLast, posLast, acc, hhead, hlast, hlen, hwin, hcatp, hPlast⟩ :=
    hrec rounds le_rfl
  obtain ⟨ws', cat', pos', e, hQ, q, hqhead, hqlast, hqlen, hqwin, hcatq⟩ :=
    catRepeatUntilBlank_exists_round i (hstop acc) (out ++ acc) hPlast
  have heqNil : ws' i = [] := hQ.2.1
  simp only [heqNil, ↓reduceIte, List.append_assoc] at hqlast
  have hcatq' : q.visitedByTapeHead (Fin.last k) ⊆ C :=
    hcatq.trans (Finset.insert_subset hQ.2.2 Finset.Subset.rfl)
  let pq : (catRepeatUntilBlank i tm).RunPath input := p.smash q (hlast.trans hqhead.symm)
  refine ⟨ws', cat', pos', acc ++ e, hQ.1, pq,
    by simp [pq, hhead, hstart]; rfl, by simp [pq, hqlast], ?_, hwin.smash hqwin, ?_⟩
  · have hlenpq : pq.length = p.length + q.length := RelSeries.smash_length p q _
    nlinarith
  · intro z hz
    obtain ⟨c, hc, rfl⟩ := pq.mem_visitedByTapeHead.mp hz
    rcases RelSeries.mem_or_mem_of_mem_smash hc with hc | hc
    · exact hcatp (p.mem_visitedByTapeHead.mpr ⟨c, hc, rfl⟩)
    · exact hcatq' (q.mem_visitedByTapeHead.mpr ⟨c, hc, rfl⟩)

/-! ### Part 3: Concrete Catalytic-Tape Read (`appendCatBit`) and Write/Move (`applyCatOp`) -/

/-- One-step gadget that copies the symbol under the catalytic head (`Fin.last k`) to the current
cell of regular work tape `V.castSucc`, moving no heads and halting immediately. -/
private def writeCatAtHead {k : ℕ} (V : Fin k) : MultiTapeTM (k + 1) Bool Unit :=
  ofTr () fun _ _ work =>
    { inputTape := 0
      workTapes := fun l =>
        if l = V.castSucc then (some (work (Fin.last k)), 0) else (none, 0)
      output := none
      state := none }

/-- Concrete catalytic read gadget: appends `[cat pos]` to the end of the word on regular tape
`V.castSucc`, leaving all other regular tapes and the catalytic tape/head unchanged. -/
noncomputable def appendCatBit {k : ℕ} (V : Fin k) :
    MultiTapeTM (k + 1) Bool (Unit ⊕ (Unit ⊕ RewindWorkState)) :=
  ((forwardWork Bool).extendTapes (tapeEmb V.castSucc)).seq
    ((writeCatAtHead V).seq ((rewindWork Bool).extendTapes (tapeEmb V.castSucc)))

/-- Specification of `appendCatBit V`: appends `[cat pos]` to tape `V`, keeping all work heads
within `[-((ws V).length + 1), (ws V).length + 1]` and never moving the catalytic head. -/
theorem catTransformsTapes_appendCatBit {k : ℕ} (V : Fin k) (w : List Bool) (pos₀ : ℤ) :
    CatTransformsTapes (appendCatBit V)
      (fun _ ws _ pos => ws V = w ∧ pos = pos₀)
      (fun _ ws cat pos ws' cat' pos' emitted =>
        ws' = Function.update ws V (w ++ [cat pos]) ∧ cat' = cat ∧ pos' = pos ∧ emitted = [])
      (2 * w.length + 4) (w.length + 1) {pos₀} := by
  intro input ws cat pos out ⟨hV, rfl⟩
  let m₀ := (forwardWork Bool).extendTapes (tapeEmb V.castSucc)
  let m₁ := writeCatAtHead V
  let m₂ := (rewindWork Bool).extendTapes (tapeEmb V.castSucc)
  let baseCfg := catWordsCfg input (some m₀.q₀) ws cat pos out
  let midCfg₁ : Cfg (k + 1) Bool Unit input :=
    ⟨some (), 1, baseCfg.workTapes,
      Function.update baseCfg.workTapePos V.castSucc (w.length : ℤ), out⟩
  let ws' := Function.update ws V (w ++ [cat pos])
  let midCfg₂ : Cfg (k + 1) Bool RewindWorkState input :=
    ⟨some (rewindWork Bool).q₀, 1,
      (catWordsCfg input (none : Option Unit) ws' cat pos out).workTapes,
      Function.update baseCfg.workTapePos V.castSucc (w.length : ℤ), out⟩
  let p₀ := RunPath.ofDeterministic m₀ baseCfg (w.length + 1)
  let p₁ := RunPath.ofDeterministic m₁ midCfg₁ 1
  let p₂ := RunPath.ofDeterministic m₂ midCfg₂ (w.length + 2)
  have hfwd_tape : baseCfg.workTapes V.castSucc = tapeOfList w := by
    simp [baseCfg, hV]
  have hfwd_pos : baseCfg.workTapePos V.castSucc = (0 : ℕ) := by
    simp [baseCfg]
  have hlast_ne_V : Fin.last k ≠ V.castSucc := (Fin.castSucc_ne_last V).symm
  have hone₀ : oneTapeCfg V.castSucc baseCfg =
      ⟨some (forwardWork Bool).q₀, 1, fun _ => tapeOfList w, fun _ => (0 : ℕ), out⟩ := by
    refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext x <;> rw [Fin.fin_one_eq_zero x]
    · exact hfwd_tape
    · exact hfwd_pos
  have hw' : midCfg₂.workTapes V.castSucc = tapeOfList (w ++ [cat pos]) := by
    simp [midCfg₂, ws']
  have hone₂ : oneTapeCfg V.castSucc midCfg₂ =
      ⟨some (rewindWork Bool).q₀, 1, fun _ => tapeOfList (w ++ [cat pos]),
        fun _ => (w.length : ℤ), out⟩ := by
    refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext x <;> rw [Fin.fin_one_eq_zero x]
    · exact hw'
    · exact show midCfg₂.workTapePos V.castSucc = (w.length : ℤ) by simp [midCfg₂]
  have hp₀_last : p₀.last = midCfg₁.withState none := by
    change m₀.runFrom baseCfg (w.length + 1) = _
    rw [runFrom_tapeEmb (i := V.castSucc) (tm := forwardWork Bool), hone₀]
    rw [runFrom_forwardWork (Symbol := Bool) (input := input) 1 w out (p := 0) (n := w.length)
      (by omega)]
    let end₀ : Cfg 1 Bool Unit input :=
      ⟨none, 1, fun _ => tapeOfList w, fun _ => ((0 + w.length : ℕ) : ℤ), out⟩
    refine Cfg.ext rfl rfl ?_ ?_ rfl
    · funext l
      by_cases hl : l = V.castSucc
      · subst hl
        exact (embed_workTapes_embed (tapeEmb V.castSucc) end₀
          baseCfg.workTapes baseCfg.workTapePos 0).trans
            (by simp [end₀, midCfg₁, Cfg.withState, hfwd_tape])
      · have hnm : l ∉ Set.range (tapeEmb V.castSucc) := by
          rintro ⟨x, hx⟩; rw [Fin.fin_one_eq_zero x] at hx; exact hl hx.symm
        rw [embed_workTapes_of_notMem_range _ _ _ _ hnm]
        rfl
    · funext l
      by_cases hl : l = V.castSucc
      · subst hl
        change (embed (tapeEmb V.castSucc) _ _ _).workTapePos (tapeEmb V.castSucc 0) = _
        rw [embed_workTapePos_embed]
        simp [midCfg₁, Cfg.withState]
      · have hnm : l ∉ Set.range (tapeEmb V.castSucc) := by
          rintro ⟨x, hx⟩; rw [Fin.fin_one_eq_zero x] at hx; exact hl hx.symm
        rw [embed_workTapePos_of_notMem_range _ _ _ _ hnm]
        simp [midCfg₁, Cfg.withState, hl]
  have hp₁_last : p₁.last = midCfg₂.withState none := by
    change m₁.runFrom midCfg₁ 1 = _
    rw [runFrom_succ, tm_runFrom_zero, step_of_state rfl]
    have hcatSym : midCfg₁.workTapeSymbols (Fin.last k) = some (cat pos) := by
      simp [midCfg₁, baseCfg, Cfg.workTapeSymbols, hlast_ne_V]
    refine Cfg.ext ?_ ?_ ?_ ?_ ?_
    · simp [m₁, writeCatAtHead, Action.apply, Cfg.withState]
    · simp [m₁, writeCatAtHead, Action.apply, midCfg₁, midCfg₂, Cfg.withState]
    · funext l
      refine Fin.lastCases ?_ (fun i => ?_) l
      · simp [m₁, writeCatAtHead, Action.apply_workTapes, hlast_ne_V, midCfg₁, midCfg₂, baseCfg,
          Cfg.withState]
      · by_cases hi : i = V
        · subst hi
          simp only [m₁, writeCatAtHead, tr_ofTr, Action.apply_workTapes, ↓reduceIte, hcatSym]
          rw [show midCfg₁.workTapes i.castSucc = tapeOfList w from hfwd_tape]
          rw [show midCfg₁.workTapePos i.castSucc = (w.length : ℤ) by simp [midCfg₁]]
          rw [← tapeOfList_append_single]
          simp [midCfg₂, Cfg.withState, ws']
        · have hi' : i.castSucc ≠ V.castSucc := fun h => hi (Fin.castSucc_inj.mp h)
          simp [m₁, writeCatAtHead, Action.apply_workTapes, hi', midCfg₁, midCfg₂, baseCfg,
            Cfg.withState, ws', hi]
    · funext l
      by_cases hl : l = V.castSucc <;>
        simp [m₁, writeCatAtHead, Action.apply_workTapePos, hl, midCfg₁, midCfg₂, Cfg.withState]
    · simp [m₁, writeCatAtHead, Action.apply, midCfg₁, midCfg₂, Cfg.withState]
  have hp₂_last : p₂.last = catWordsCfg input none ws' cat pos out := by
    change m₂.runFrom midCfg₂ (w.length + 2) = _
    rw [runFrom_tapeEmb (i := V.castSucc) (tm := rewindWork Bool), hone₂]
    rw [runFrom_rewindWork_none (Symbol := Bool) (input := input) 1
      (tapeOfList (w ++ [cat pos])) out rfl (p := w.length) (by simp)]
    let end₂ : Cfg 1 Bool RewindWorkState input :=
      ⟨none, 1, fun _ => tapeOfList (w ++ [cat pos]), fun _ => 0, out⟩
    refine Cfg.ext rfl rfl ?_ ?_ rfl
    · funext l
      by_cases hl : l = V.castSucc
      · subst hl
        exact (embed_workTapes_embed (tapeEmb V.castSucc) end₂
          midCfg₂.workTapes midCfg₂.workTapePos 0).trans (by simp [end₂, ws'])
      · have hnm : l ∉ Set.range (tapeEmb V.castSucc) := by
          rintro ⟨x, hx⟩; rw [Fin.fin_one_eq_zero x] at hx; exact hl hx.symm
        rw [embed_workTapes_of_notMem_range _ _ _ _ hnm]
        rfl
    · funext l
      by_cases hl : l = V.castSucc
      · subst hl
        exact (embed_workTapePos_embed (tapeEmb V.castSucc) end₂
          midCfg₂.workTapes midCfg₂.workTapePos 0).trans (by simp [end₂])
      · have hnm : l ∉ Set.range (tapeEmb V.castSucc) := by
          rintro ⟨x, hx⟩; rw [Fin.fin_one_eq_zero x] at hx; exact hl hx.symm
        rw [embed_workTapePos_of_notMem_range _ _ _ _ hnm]
        simp [midCfg₂, baseCfg, hl, catWordsCfg]
  obtain ⟨p₁₂, hh₁₂, hl₁₂, ht₁₂, -, hvis₁₂⟩ := exists_runPath_seq (p₀ := p₁) (p₁ := p₂)
    (by rw [hp₁_last]; rfl) (by rw [hp₁_last]; rfl)
  obtain ⟨p, hh, hl, ht, -, hvis⟩ := exists_runPath_seq (p₀ := p₀) (p₁ := p₁₂)
    (by rw [hp₀_last]; rfl) (by rw [hh₁₂, hp₀_last]; rfl)
  have hpos₀ : ∀ m (l : Fin (k + 1)),
      (m₀.runFrom baseCfg m).workTapePos l ∈
        if l = V.castSucc then window (w.length + 1)
        else if l = Fin.last k then {pos} else {0} := by
    intro m l
    rw [runFrom_tapeEmb (i := V.castSucc) (tm := forwardWork Bool), hone₀]
    by_cases hl : l = V.castSucc
    · subst hl
      have hwb := workTapePos_runFrom_forwardWork (Symbol := Bool) (input := input) 1 w out
        (p := 0) (Nat.zero_le w.length) m
      simp only [↓reduceIte, mem_window]
      change ((embed (tapeEmb V.castSucc) _ baseCfg.workTapes baseCfg.workTapePos).workTapePos
        (tapeEmb V.castSucc 0)).natAbs ≤ w.length + 1
      rw [embed_workTapePos_embed]
      rcases Set.mem_Icc.mp hwb with ⟨h1, h2⟩
      omega
    · have hnm : l ∉ Set.range (tapeEmb V.castSucc) := by
        rintro ⟨x, hx⟩; rw [Fin.fin_one_eq_zero x] at hx; exact hl hx.symm
      rw [embed_workTapePos_of_notMem_range _ _ _ _ hnm]
      simp only [hl, ↓reduceIte]
      refine Fin.lastCases ?_ (fun i => ?_) l
      · simp [baseCfg]
      · simp [baseCfg, Fin.castSucc_ne_last]
  have hpos₁ : ∀ m (l : Fin (k + 1)),
      (m₁.runFrom midCfg₁ m).workTapePos l = midCfg₁.workTapePos l := by
    intro m l
    cases m with
    | zero => rfl
    | succ m =>
      have h1 : m₁.runFrom midCfg₁ 1 = midCfg₂.withState none := hp₁_last
      rw [m₁.runFrom_eq_of_halt midCfg₁ (by omega : 1 ≤ m + 1) (by rw [h1]; rfl), h1]
      rfl
  have hpos₂ : ∀ m (l : Fin (k + 1)),
      (m₂.runFrom midCfg₂ m).workTapePos l ∈
        if l = V.castSucc then window (w.length + 1)
        else if l = Fin.last k then {pos} else {0} := by
    intro m l
    rw [runFrom_tapeEmb (i := V.castSucc) (tm := rewindWork Bool), hone₂]
    by_cases hl : l = V.castSucc
    · subst hl
      have hwb := workTapePos_runFrom_rewindWork none (Symbol := Bool) (input := input) 1
        (tapeOfList (w ++ [cat pos])) out rfl (p := w.length) (by simp) m
      simp only [↓reduceIte, mem_window]
      change ((embed (tapeEmb V.castSucc) _ midCfg₂.workTapes midCfg₂.workTapePos).workTapePos
        (tapeEmb V.castSucc 0)).natAbs ≤ w.length + 1
      rw [embed_workTapePos_embed]
      rcases Set.mem_Icc.mp hwb with ⟨h1, h2⟩
      omega
    · have hnm : l ∉ Set.range (tapeEmb V.castSucc) := by
        rintro ⟨x, hx⟩; rw [Fin.fin_one_eq_zero x] at hx; exact hl hx.symm
      rw [embed_workTapePos_of_notMem_range _ _ _ _ hnm]
      simp only [hl, ↓reduceIte]
      revert hl
      refine Fin.lastCases ?_ (fun i => ?_) l
      · intro _; simp [midCfg₂, baseCfg, hlast_ne_V]
      · intro hi; simp [midCfg₂, baseCfg, hi, Fin.castSucc_ne_last]
  refine ⟨ws', cat, pos, [], ⟨rfl, rfl, rfl, rfl⟩, p, ?_, ?_, ?_, ?_, ?_⟩
  · change p.head = _
    rw [hh]
    rfl
  · change p.last = _
    rw [hl, hl₁₂, hp₂_last, List.append_nil]
    rfl
  · have hlen₀ : p₀.length = w.length + 1 := rfl
    have hlen₁ : p₁.length = 1 := rfl
    have hlen₂ : p₂.length = w.length + 2 := rfl
    omega
  · intro c hc i
    have hm := hvis i.castSucc (p.mem_visitedByTapeHead.mpr ⟨c, hc, rfl⟩)
    rcases Finset.mem_union.mp hm with hm | hm
    · obtain ⟨_, ⟨n, rfl⟩, heq⟩ := p₀.mem_visitedByTapeHead.mp hm
      rw [← heq]
      change (m₀.runFrom baseCfg n.val).workTapePos i.castSucc ∈ window (w.length + 1)
      have h := hpos₀ n.val i.castSucc
      by_cases hi : i.castSucc = V.castSucc
      · simpa [hi] using h
      · simp only [hi, Fin.castSucc_ne_last, ↓reduceIte, Finset.mem_singleton] at h
        rw [h]; exact mem_window.mpr (by omega)
    · rcases Finset.mem_union.mp (hvis₁₂ i.castSucc hm) with hm | hm
      · obtain ⟨_, ⟨n, rfl⟩, heq⟩ := p₁.mem_visitedByTapeHead.mp hm
        rw [← heq]
        change (m₁.runFrom midCfg₁ n.val).workTapePos i.castSucc ∈ window (w.length + 1)
        rw [hpos₁]
        by_cases hi : i.castSucc = V.castSucc
        · have hi' : i = V := Fin.castSucc_inj.mp hi
          subst hi'
          simp [midCfg₁, mem_window]
        · simp [midCfg₁, baseCfg, hi, mem_window]
      · obtain ⟨_, ⟨n, rfl⟩, heq⟩ := p₂.mem_visitedByTapeHead.mp hm
        rw [← heq]
        change (m₂.runFrom midCfg₂ n.val).workTapePos i.castSucc ∈ window (w.length + 1)
        have h := hpos₂ n.val i.castSucc
        by_cases hi : i.castSucc = V.castSucc
        · simpa [hi] using h
        · simp only [hi, Fin.castSucc_ne_last, ↓reduceIte, Finset.mem_singleton] at h
          rw [h]; exact mem_window.mpr (by omega)
  · intro z hz
    rcases Finset.mem_union.mp (hvis (Fin.last k) hz) with hm | hm
    · obtain ⟨_, ⟨n, rfl⟩, heq⟩ := p₀.mem_visitedByTapeHead.mp hm
      rw [← heq]
      change (m₀.runFrom baseCfg n.val).workTapePos (Fin.last k) ∈ {pos}
      have h := hpos₀ n.val (Fin.last k)
      simpa [hlast_ne_V] using h
    · rcases Finset.mem_union.mp (hvis₁₂ (Fin.last k) hm) with hm | hm
      · obtain ⟨_, ⟨n, rfl⟩, heq⟩ := p₁.mem_visitedByTapeHead.mp hm
        rw [← heq]
        change (m₁.runFrom midCfg₁ n.val).workTapePos (Fin.last k) ∈ {pos}
        rw [hpos₁]
        simp [midCfg₁, baseCfg, hlast_ne_V]
      · obtain ⟨_, ⟨n, rfl⟩, heq⟩ := p₂.mem_visitedByTapeHead.mp hm
        rw [← heq]
        change (m₂.runFrom midCfg₂ n.val).workTapePos (Fin.last k) ∈ {pos}
        have h := hpos₂ n.val (Fin.last k)
        simpa [hlast_ne_V] using h

/-- Direction decoding from `Option Bool` to `SignType`:
`none ↦ 0` (stay), `some false ↦ -1` (left), `some true ↦ 1` (right). -/
@[expose] def signOfOptionBool : Option Bool → SignType
  | none => 0
  | some false => -1
  | some true => 1

theorem signOfOptionBool_none : signOfOptionBool none = 0 := rfl

theorem signOfOptionBool_some_false : signOfOptionBool (some false) = -1 := rfl

theorem signOfOptionBool_some_true : signOfOptionBool (some true) = 1 := rfl

/-- Two-cell word encoding a catalytic write bit `w` and movement direction `d : Option Bool`:
cell `0` holds `some w`, cell `1` holds `d`. -/
@[expose] def catOpWord (w : Bool) (d : Option Bool) : List Bool :=
  match d with
  | none => [w]
  | some b => [w, b]

theorem length_catOpWord_le (w : Bool) (d : Option Bool) : (catOpWord w d).length ≤ 2 := by
  cases d <;> simp [catOpWord]

/-- Concrete 2-step catalytic update gadget: reads cell `0` (`w`) and cell `1` (`d`) of regular tape
`W.castSucc`, returns the head of `W.castSucc` to `0`, writes `w` to the catalytic tape at `pos`,
and moves the catalytic head by `signOfOptionBool d`. Leaves all regular work tapes untouched. -/
def applyCatOp {k : ℕ} (W : Fin k) : MultiTapeTM (k + 1) Bool (Option Bool) :=
  ofTr none fun q _ work =>
    match q with
    | none =>
      { inputTape := 0
        workTapes := fun l => if l = W.castSucc then (none, 1) else (none, 0)
        output := none
        state := some (some ((work W.castSucc).getD false)) }
    | some w =>
      { inputTape := 0
        workTapes := fun l =>
          if l = W.castSucc then (none, -1)
          else if l = Fin.last k then (some (some w), signOfOptionBool (work W.castSucc))
          else (none, 0)
        output := none
        state := none }

/-- Specification of `applyCatOp W`: in exactly 2 steps and work window `1`, writes `w` at `pos` on
the catalytic tape and moves the catalytic head to `pos + signOfOptionBool d`. -/
theorem catTransformsTapes_applyCatOp {k : ℕ} (W : Fin k) (w : Bool) (d : Option Bool) (pos₀ : ℤ) :
    CatTransformsTapes (applyCatOp W)
      (fun _ ws _ pos => ws W = catOpWord w d ∧ pos = pos₀)
      (fun _ ws cat pos ws' cat' pos' emitted =>
        ws' = ws ∧ cat' = Function.update cat pos w ∧
        pos' = pos + (signOfOptionBool d : ℤ) ∧ emitted = [])
      2 1 {pos₀, pos₀ + (signOfOptionBool d : ℤ)} := by
  intro input ws cat pos out ⟨hW, rfl⟩
  let tm := applyCatOp W
  let start := catWordsCfg input (some (none : Option Bool)) ws cat pos out
  let mid : Cfg (k + 1) Bool (Option Bool) input :=
    ⟨some (some w), 1, start.workTapes, Function.update start.workTapePos W.castSucc 1, out⟩
  let finish : Cfg (k + 1) Bool (Option Bool) input :=
    catWordsCfg input none ws (Function.update cat pos w)
      (pos + (signOfOptionBool d : ℤ)) out
  have hlast_ne_W : Fin.last k ≠ W.castSucc := (Fin.castSucc_ne_last W).symm
  have hcell0 : start.workTapeSymbols W.castSucc = some w := by
    cases d <;> simp [start, Cfg.workTapeSymbols, hW, catOpWord, tapeOfList]
  have hcell1 : mid.workTapeSymbols W.castSucc = d := by
    cases d <;> simp [mid, start, Cfg.workTapeSymbols, hW, catOpWord, tapeOfList]
  have hstep1 : tm.step start = mid := by
    rw [step_of_state rfl]
    refine Cfg.ext ?_ ?_ ?_ ?_ ?_
    · simp [tm, applyCatOp, Action.apply, hcell0, mid]
    · simp [tm, applyCatOp, Action.apply, start, mid]
    · funext l
      by_cases hl : l = W.castSucc <;>
        simp [tm, applyCatOp, Action.apply_workTapes, hl, mid]
    · funext l
      by_cases hl : l = W.castSucc
      · subst hl; simp [tm, applyCatOp, Action.apply_workTapePos, start, mid]
      · simp [tm, applyCatOp, Action.apply_workTapePos, hl, start, mid]
    · simp [tm, applyCatOp, Action.apply, start, mid]
  have hstep2 : tm.step mid = finish := by
    rw [step_of_state rfl]
    refine Cfg.ext ?_ ?_ ?_ ?_ ?_
    · simp [tm, applyCatOp, Action.apply, finish]
    · simp [tm, applyCatOp, Action.apply, mid, finish]
    · funext l
      refine Fin.lastCases ?_ (fun i => ?_) l
      · funext z
        simp only [tm, applyCatOp, tr_ofTr, Action.apply_workTapes, hlast_ne_W,
          ↓reduceIte, finish, catWordsCfg_workTapes_last]
        have hpos_last : mid.workTapePos (Fin.last k) = pos := by
          simp [mid, start, hlast_ne_W]
        rw [hpos_last]
        by_cases hz : z = pos
        · subst hz; simp
        · simp [mid, start, hz]
      · by_cases hi : i.castSucc = W.castSucc <;>
          simp [tm, applyCatOp, Action.apply_workTapes, hi, Fin.castSucc_ne_last,
            mid, start, finish]
    · funext l
      refine Fin.lastCases ?_ (fun i => ?_) l
      · simp [tm, applyCatOp, Action.apply_workTapePos, hlast_ne_W,
          hcell1, mid, start, finish]
      · by_cases hi : i.castSucc = W.castSucc
        · have hi' : i = W := Fin.castSucc_inj.mp hi
          subst hi'
          simp [tm, applyCatOp, Action.apply_workTapePos, mid, start, finish]
        · simp [tm, applyCatOp, Action.apply_workTapePos, hi, Fin.castSucc_ne_last,
            mid, start, finish]
    · simp [tm, applyCatOp, Action.apply, mid, finish]
  let p := RunPath.ofDeterministic tm start 2
  have hp0 : p ⟨0, by change 0 < 3; omega⟩ = start := rfl
  have hp1 : p ⟨1, by change 1 < 3; omega⟩ = mid := by
    change tm.runFrom start 1 = mid
    rw [runFrom_succ, tm_runFrom_zero]
    exact hstep1
  have hp2 : p ⟨2, by change 2 < 3; omega⟩ = finish := by
    change tm.runFrom start 2 = finish
    rw [runFrom_succ, show tm.runFrom start 1 = mid from hp1, hstep2]
  refine ⟨ws, Function.update cat pos w, pos + (signOfOptionBool d : ℤ), [],
    ⟨rfl, rfl, rfl, rfl⟩, p, rfl, ?_, le_rfl, ?_, ?_⟩
  · change p ⟨2, by change 2 < 3; omega⟩ = _
    rw [hp2, List.append_nil]
  · rintro _ ⟨⟨m, hm⟩, rfl⟩ i
    change m < 3 at hm
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
    · rw [hp0]; simp [start, mem_window]
    · rw [hp1]
      by_cases hi : i.castSucc = W.castSucc
      · have hi' : i = W := Fin.castSucc_inj.mp hi
        subst hi'
        simp [mid, start, mem_window]
      · simp [mid, start, hi, mem_window]
    · rw [hp2]; simp [finish, mem_window]
  · intro z hz
    obtain ⟨_, ⟨⟨m, hm⟩, rfl⟩, rfl⟩ := p.mem_visitedByTapeHead.mp hz
    change m < 3 at hm
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
    · rw [hp0]; simp [start]
    · rw [hp1]; simp [mid, start, hlast_ne_W]
    · rw [hp2]; simp [finish]

end CslibFrontier.Catalytic
