module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Catalytic.QueryMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen

/-!
# Random-Access Catalytic Bit-Array Machines (`CatalyticRAM`)

Defines `CatalyticRAM`, a high-level catalytic machine model with random access to both its
read-only binary input (`query : σ → ℕ`) and a catalytic bit array (`catIdx : σ → ℕ`), and
compiles it to `CatalyticQueryMachine` (and hence to a genuine `MultiTapeTM`) by storing the
catalytic head position in `O(log C)` workspace bits and walking step-by-step between accessed
catalytic cells.

## Main definitions

* `CslibFrontier.Catalytic.CatalyticRAM`: abstract random-access catalytic bit-array machine.

## Main results

* `CslibFrontier.Catalytic.CatalyticRAM.computableInCatalyticSpaceFrom`: compiles a
  `CatalyticRAM` accessing indices `< cap a` into a genuine catalytic `MultiTapeTM` with work
  space `O(S a)` and exact catalytic space `≤ max (cap a) 1`.
-/

public section

namespace CslibFrontier.Catalytic

open Turing Turing.MultiTapeTM Turing.MultiTapeNTM

/-- A **random-access catalytic bit-array machine** (`CatalyticRAM`): from state `s`, it queries
input bit `w[M.query s]?` and catalytic tape bit `cat (M.catIdx s)`, writes
`M.catWrite (s, inp, b)` at catalytic cell `M.catIdx s`, emits `M.emit (s, inp, b)`, and steps
to `M.next (s, inp, b)`, until `M.halted s`; at the end it emits `M.finish s`. -/
structure CatalyticRAM (σ : Type*) where
  /-- Default initial workspace state. -/
  init : σ
  /-- Input bit position queried in state `s`. -/
  query : σ → ℕ
  /-- Catalytic bit index accessed in state `s`. -/
  catIdx : σ → ℕ
  /-- Next workspace state given `(s, inputBit, catBit)`. -/
  next : σ × Option Bool × Bool → σ
  /-- Bit written to catalytic cell `catIdx s` given `(s, inputBit, catBit)`. -/
  catWrite : σ × Option Bool × Bool → Bool
  /-- Output word emitted by a non-halted step. -/
  emit : σ × Option Bool × Bool → List Bool
  /-- Halting predicate on workspace states. -/
  halted : σ → Bool
  /-- Final output word emitted upon halting. -/
  finish : σ → List Bool

namespace CatalyticRAM

variable {σ : Type*} (M : CatalyticRAM σ) (w : List Bool)

/-- One step of `CatalyticRAM` on input `w`; halted states remain fixed. -/
@[expose] def step (cfg : σ × (ℤ → Bool)) : σ × (ℤ → Bool) :=
  if M.halted cfg.1 then cfg
  else
    let inp := w[M.query cfg.1]?
    let idx : ℤ := (M.catIdx cfg.1 : ℤ)
    let cb := cfg.2 idx
    (M.next (cfg.1, inp, cb), Function.update cfg.2 idx (M.catWrite (cfg.1, inp, cb)))

theorem step_of_halted {cfg : σ × (ℤ → Bool)} (h : M.halted cfg.1 = true) :
    M.step w cfg = cfg := by
  simp [step, h]

theorem step_of_not_halted {cfg : σ × (ℤ → Bool)} (h : M.halted cfg.1 = false) :
    M.step w cfg =
      (M.next (cfg.1, w[M.query cfg.1]?, cfg.2 (M.catIdx cfg.1 : ℤ)),
       Function.update cfg.2 (M.catIdx cfg.1 : ℤ)
         (M.catWrite (cfg.1, w[M.query cfg.1]?, cfg.2 (M.catIdx cfg.1 : ℤ)))) := by
  simp [step, h]

/-- Configuration after `t` steps from `(start, cat₀)`. -/
@[expose] def runFrom (start : σ) (cat₀ : ℤ → Bool) (t : ℕ) : σ × (ℤ → Bool) :=
  (M.step w)^[t] (start, cat₀)

@[simp] theorem runFrom_zero (start : σ) (cat₀ : ℤ → Bool) :
    M.runFrom w start cat₀ 0 = (start, cat₀) := rfl

theorem runFrom_succ (start : σ) (cat₀ : ℤ → Bool) (t : ℕ) :
    M.runFrom w start cat₀ (t + 1) = M.step w (M.runFrom w start cat₀ t) :=
  Function.iterate_succ_apply' _ _ _

theorem runFrom_add (start : σ) (cat₀ : ℤ → Bool) (m n : ℕ) :
    let cfg := M.runFrom w start cat₀ m
    M.runFrom w start cat₀ (m + n) = M.runFrom w cfg.1 cfg.2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only at ih ⊢
    rw [← Nat.add_assoc, runFrom_succ, ih, runFrom_succ]

/-- Output of `CatalyticRAM` after `t` steps from `(start, cat₀)`. -/
@[expose] def outputFrom (start : σ) (cat₀ : ℤ → Bool) (t : ℕ) : List Bool :=
  ((List.range t).map fun i =>
    let cfg := M.runFrom w start cat₀ i
    if M.halted cfg.1 then []
    else M.emit (cfg.1, w[M.query cfg.1]?, cfg.2 (M.catIdx cfg.1 : ℤ))).flatten ++
    M.finish (M.runFrom w start cat₀ t).1

theorem outputFrom_eq_flatten_append (start : σ) (cat₀ : ℤ → Bool) (t : ℕ) :
    M.outputFrom w start cat₀ t =
      ((List.range t).map fun i =>
        let cfg := M.runFrom w start cat₀ i
        if M.halted cfg.1 then []
        else M.emit (cfg.1, w[M.query cfg.1]?, cfg.2 (M.catIdx cfg.1 : ℤ))).flatten ++
        M.finish (M.runFrom w start cat₀ t).1 := rfl

/-- Compile a `CatalyticRAM σ` into a `CatalyticQueryMachine (σ × ℕ)` by storing the current
catalytic head position `pos : ℕ` in workspace and walking `±1` toward `M.catIdx s`. -/
@[expose] def toQueryMachine (M : CatalyticRAM σ) : CatalyticQueryMachine (σ × ℕ) where
  init := (M.init, 0)
  query p := M.query p.1
  next p :=
    let s := p.1.1
    let pos := p.1.2
    let tgt := M.catIdx s
    if pos < tgt then (s, pos + 1)
    else if tgt < pos then (s, pos - 1)
    else (M.next (s, p.2.1, p.2.2), pos)
  catWrite p :=
    if p.1.2 = M.catIdx p.1.1 then M.catWrite (p.1.1, p.2.1, p.2.2) else p.2.2
  catMove p :=
    let tgt := M.catIdx p.1.1
    if p.1.2 < tgt then some true
    else if tgt < p.1.2 then some false
    else none
  emit p :=
    if p.1.2 = M.catIdx p.1.1 then M.emit (p.1.1, p.2.1, p.2.2) else []
  halted p := M.halted p.1
  finish p := M.finish p.1

/-- Walking `d` steps to the right when `pos + d ≤ tgt` leaves `s` and `cat` untouched and emits
nothing. -/
private theorem toQueryMachine_walkRight {s : σ} {cat : ℤ → Bool}
    (hnh : M.halted s = false) (pos d : ℕ) (hd : pos + d ≤ M.catIdx s) :
    M.toQueryMachine.runFrom w (s, pos) cat (pos : ℤ) d =
      ((s, pos + d), cat, ((pos + d : ℕ) : ℤ)) ∧
    (∀ k < d,
      let c := M.toQueryMachine.runFrom w (s, pos) cat (pos : ℤ) k
      c.1.1 = s ∧ c.1.2 = pos + k ∧ c.2.1 = cat ∧ c.2.2 = ((pos + k : ℕ) : ℤ) ∧
      M.toQueryMachine.halted c.1 = false ∧
      M.toQueryMachine.emit (c.1, w[M.toQueryMachine.query c.1]?, c.2.1 c.2.2) = []) := by
  induction d with
  | zero => simp
  | succ d ih =>
    obtain ⟨hrun, hmid⟩ := ih (by omega)
    have hlt : pos + d < M.catIdx s := by omega
    have hne : pos + d ≠ M.catIdx s := by omega
    have hstep : M.toQueryMachine.runFrom w (s, pos) cat (pos : ℤ) (d + 1) =
        ((s, pos + (d + 1)), cat, ((pos + (d + 1) : ℕ) : ℤ)) := by
      rw [CatalyticQueryMachine.runFrom_succ, hrun,
        CatalyticQueryMachine.step_of_not_halted _ _ hnh]
      simp only [toQueryMachine, hlt, hne, ↓reduceIte, signOfOptionBool_some_true,
        SignType.coe_one]
      refine Prod.ext (Prod.ext rfl (by dsimp only; omega)) (Prod.ext ?_ ?_)
      · exact Function.update_eq_self _ _
      · dsimp only; push_cast; omega
    refine ⟨hstep, fun k hk => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt' | rfl
    · exact hmid k hlt'
    · rw [hrun]
      simp [toQueryMachine, hnh, hne]

/-- Walking `d` steps to the left when `M.catIdx s + d ≤ pos` leaves `s` and `cat` untouched and
emits nothing. -/
private theorem toQueryMachine_walkLeft {s : σ} {cat : ℤ → Bool}
    (hnh : M.halted s = false) (pos d : ℕ) (hd : M.catIdx s + d ≤ pos) :
    M.toQueryMachine.runFrom w (s, pos) cat (pos : ℤ) d =
      ((s, pos - d), cat, ((pos - d : ℕ) : ℤ)) ∧
    (∀ k < d,
      let c := M.toQueryMachine.runFrom w (s, pos) cat (pos : ℤ) k
      c.1.1 = s ∧ c.1.2 = pos - k ∧ c.2.1 = cat ∧ c.2.2 = ((pos - k : ℕ) : ℤ) ∧
      M.toQueryMachine.halted c.1 = false ∧
      M.toQueryMachine.emit (c.1, w[M.toQueryMachine.query c.1]?, c.2.1 c.2.2) = []) := by
  induction d with
  | zero => simp
  | succ d ih =>
    obtain ⟨hrun, hmid⟩ := ih (by omega)
    have hgt : M.catIdx s < pos - d := by omega
    have hnotlt : ¬ pos - d < M.catIdx s := by omega
    have hne : pos - d ≠ M.catIdx s := by omega
    have hstep : M.toQueryMachine.runFrom w (s, pos) cat (pos : ℤ) (d + 1) =
        ((s, pos - (d + 1)), cat, ((pos - (d + 1) : ℕ) : ℤ)) := by
      rw [CatalyticQueryMachine.runFrom_succ, hrun,
        CatalyticQueryMachine.step_of_not_halted _ _ hnh]
      simp only [toQueryMachine, hnotlt, hgt, hne, ↓reduceIte, signOfOptionBool_some_false,
        SignType.coe_neg, SignType.coe_one]
      refine Prod.ext (Prod.ext rfl (by dsimp only; omega)) (Prod.ext ?_ ?_)
      · exact Function.update_eq_self _ _
      · have hposge : d + 1 ≤ pos := by omega
        dsimp only; omega
    refine ⟨hstep, fun k hk => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt' | rfl
    · exact hmid k hlt'
    · rw [hrun]
      simp [toQueryMachine, hnh, hne]

/-- Exact simulation of one non-halted `CatalyticRAM` step by `|pos - M.catIdx s| + 1` steps of
`M.toQueryMachine`. -/
private theorem toQueryMachine_simStep {s : σ} {cat : ℤ → Bool}
    (hnh : M.halted s = false) (pos : ℕ) :
    let d := (pos - M.catIdx s) + (M.catIdx s - pos)
    let tgt := M.catIdx s
    let nextCfg := M.step w (s, cat)
    M.toQueryMachine.runFrom w (s, pos) cat (pos : ℤ) (d + 1) =
      ((nextCfg.1, tgt), nextCfg.2, (tgt : ℤ)) ∧
    (∀ k ≤ d,
      let c := M.toQueryMachine.runFrom w (s, pos) cat (pos : ℤ) k
      c.1.1 = s ∧ c.1.2 ≤ max pos tgt ∧ c.2.2 = (c.1.2 : ℤ) ∧
      M.toQueryMachine.halted c.1 = false) ∧
    ((List.range (d + 1)).map fun k =>
      let c := M.toQueryMachine.runFrom w (s, pos) cat (pos : ℤ) k
      if M.toQueryMachine.halted c.1 then []
      else M.toQueryMachine.emit (c.1, w[M.toQueryMachine.query c.1]?, c.2.1 c.2.2)).flatten =
      M.emit (s, w[M.query s]?, cat (tgt : ℤ)) := by
  dsimp only
  set tgt := M.catIdx s
  set d := (pos - tgt) + (tgt - pos)
  have hwalk : M.toQueryMachine.runFrom w (s, pos) cat (pos : ℤ) d = ((s, tgt), cat, (tgt : ℤ)) ∧
      (∀ k < d,
        let c := M.toQueryMachine.runFrom w (s, pos) cat (pos : ℤ) k
        c.1.1 = s ∧ c.1.2 ≤ max pos tgt ∧ c.2.2 = (c.1.2 : ℤ) ∧
        M.toQueryMachine.halted c.1 = false ∧
        M.toQueryMachine.emit (c.1, w[M.toQueryMachine.query c.1]?, c.2.1 c.2.2) = []) := by
    by_cases hle : pos ≤ tgt
    · have hd : d = tgt - pos := by omega
      rw [hd]
      obtain ⟨h1, h2⟩ := M.toQueryMachine_walkRight w hnh pos (tgt - pos) (by omega)
      refine ⟨by simpa [show pos + (tgt - pos) = tgt by omega] using h1, fun k hk => ?_⟩
      obtain ⟨a1, a2, _, a4, a5, a6⟩ := h2 k hk
      exact ⟨a1, by omega, by omega, a5, a6⟩
    · have hd : d = pos - tgt := by omega
      rw [hd]
      obtain ⟨h1, h2⟩ := M.toQueryMachine_walkLeft w hnh pos (pos - tgt) (by omega)
      refine ⟨by simpa [show pos - (pos - tgt) = tgt by omega] using h1, fun k hk => ?_⟩
      obtain ⟨a1, a2, _, a4, a5, a6⟩ := h2 k hk
      exact ⟨a1, by omega, by omega, a5, a6⟩
  have hfinal : M.toQueryMachine.runFrom w (s, pos) cat (pos : ℤ) (d + 1) =
      (((M.step w (s, cat)).1, tgt), (M.step w (s, cat)).2, (tgt : ℤ)) := by
    rw [CatalyticQueryMachine.runFrom_succ, hwalk.1,
      CatalyticQueryMachine.step_of_not_halted _ _ hnh, M.step_of_not_halted w hnh]
    simp [toQueryMachine, tgt, signOfOptionBool_none]
  refine ⟨hfinal, fun k hk => ?_, ?_⟩
  · rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · obtain ⟨a1, a2, a3, a4, _⟩ := hwalk.2 k hlt
      exact ⟨a1, a2, a3, a4⟩
    · rw [hwalk.1]
      exact ⟨rfl, le_max_right _ _, rfl, hnh⟩
  · rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
      List.flatten_singleton]
    have hpreNil : ((List.range d).map fun k =>
        let c := M.toQueryMachine.runFrom w (s, pos) cat (pos : ℤ) k
        if M.toQueryMachine.halted c.1 then []
        else M.toQueryMachine.emit (c.1, w[M.toQueryMachine.query c.1]?, c.2.1 c.2.2)).flatten =
        [] := by
      rw [List.flatten_eq_nil_iff]
      intro l hl
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
      obtain ⟨_, _, _, a4, a5⟩ := hwalk.2 k (List.mem_range.mp hk)
      simp [a4, a5]
    rw [hpreNil, List.nil_append, hwalk.1]
    simp [toQueryMachine, hnh, tgt]

/-- **Random-Access Catalytic Machine (`CatalyticRAM`) Compilation Theorem.**
If a `CatalyticRAM σ` starts from `start a` (computable in space `O(S a)`), accesses only
catalytic indices `< cap a` (where `Nat.log2 (enc a).length + 1 ≤ S a` and
`Nat.log2 (cap a) + 1 ≤ S a`), restores the catalytic tape identically, halts at `timeCat a cat`,
and keeps encoded state lengths within `c * S a`, then `f` is computed by a genuine catalytic
multi-tape Turing machine in work space `O(S a)` and exact catalytic space `max (cap a) 1`. -/
theorem computableInCatalyticSpaceFrom {α β : Type} {enc : α ↪ List Bool}
    {encOut : β ↪ List Bool} {σ : Type} {encS : σ ↪ List Bool} (M : CatalyticRAM σ)
    (hquery : ComputableInSpace M.query encS encNat fun s => (encS s).length)
    (hcatIdx : ComputableInSpace M.catIdx encS encNat fun s => (encS s).length)
    (hnext : ComputableInSpace M.next (CatalyticQueryMachine.encCatStateRead encS) encS
      fun p => (CatalyticQueryMachine.encCatStateRead encS p).length)
    (hcatWrite : ComputableInSpace M.catWrite (CatalyticQueryMachine.encCatStateRead encS) encBool
      fun p => (CatalyticQueryMachine.encCatStateRead encS p).length)
    (hemit : ComputableInSpace M.emit (CatalyticQueryMachine.encCatStateRead encS) encBits
      fun p => (CatalyticQueryMachine.encCatStateRead encS p).length)
    (hhalted : ComputableInSpace M.halted encS encBool fun s => (encS s).length)
    (hfinish : ComputableInSpace M.finish encS encBits fun s => (encS s).length)
    {start : α → σ} {f : α → β} (timeCat : α → (ℤ → Bool) → ℕ) (timeBound S cap : α → ℕ)
    (hinit : ComputableInSpace start enc encS S)
    (htimeLe : ∀ a cat, timeCat a cat ≤ timeBound a)
    (hhalt : ∀ a cat, M.halted (M.runFrom (enc a) (start a) cat (timeCat a cat)).1 = true)
    (hpre : ∀ a cat, ∀ t < timeCat a cat, M.halted (M.runFrom (enc a) (start a) cat t).1 = false)
    (hrestore : ∀ a cat, (M.runFrom (enc a) (start a) cat (timeCat a cat)).2 = cat)
    (hf : ∀ a cat, encOut (f a) = M.outputFrom (enc a) (start a) cat (timeCat a cat))
    (hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ S a)
    (hlogCap : ∀ a, Nat.log2 (cap a) + 1 ≤ S a)
    (hidx : ∀ a cat, ∀ t < timeCat a cat,
      M.catIdx (M.runFrom (enc a) (start a) cat t).1 < cap a)
    (hsize : ∃ c, ∀ a cat, ∀ t ≤ timeCat a cat,
      (encS (M.runFrom (enc a) (start a) cat t).1).length ≤ c * S a) :
    ∃ t c, ComputableInCatalyticTimeAndSpace f enc encOut t (fun a => c * S a)
      (fun a => max (cap a) 1) := by
  let Q := M.toQueryMachine
  let encQ : σ × ℕ ↪ List Bool := encPair encS encNat
  -- Linear-space proofs for the compiled `CatalyticQueryMachine` parts.
  have hQ_query : ComputableInSpace Q.query encQ encNat fun p => (encQ p).length :=
    ComputableInSpace.budget_comp_linear (f := fun p : σ × ℕ => p.1) hquery
      (ComputableInSpace.fst encS encNat)
  have hQ_halted : ComputableInSpace Q.halted encQ encBool fun p => (encQ p).length :=
    ComputableInSpace.budget_comp_linear (f := fun p : σ × ℕ => p.1) hhalted
      (ComputableInSpace.fst encS encNat)
  have hQ_finish : ComputableInSpace Q.finish encQ encBits fun p => (encQ p).length :=
    ComputableInSpace.budget_comp_linear (f := fun p : σ × ℕ => p.1) hfinish
      (ComputableInSpace.fst encS encNat)
  have hQ_next : ComputableInSpace Q.next (CatalyticQueryMachine.encCatStateRead encQ) encQ
      fun p => (CatalyticQueryMachine.encCatStateRead encQ p).length := by
    open ComputableInSpace in
    have hp1 := fst encQ (encPair (encOption encBool) encBool)
    have hs := fst' hp1
    have hpos := snd' hp1
    have hrest := snd encQ (encPair (encOption encBool) encBool)
    have htgt := budget_comp_linear hcatIdx hs
    have harg := budget_prod hs hrest
    convert budget_ite (budget_natLt hpos htgt)
      (budget_prod hs (budget_natSucc hpos))
      (budget_ite (budget_natLt htgt hpos)
        (budget_prod hs (budget_natPred hpos))
        (budget_prod (budget_comp_linear hnext harg) hpos)) using 1
    funext ⟨⟨s, pos⟩, inp, cb⟩
    simp [Q, toQueryMachine]
  have hQ_catWrite : ComputableInSpace Q.catWrite (CatalyticQueryMachine.encCatStateRead encQ)
      encBool fun p => (CatalyticQueryMachine.encCatStateRead encQ p).length := by
    open ComputableInSpace in
    have hp1 := fst encQ (encPair (encOption encBool) encBool)
    have hs := fst' hp1
    have hpos := snd' hp1
    have hrest := snd encQ (encPair (encOption encBool) encBool)
    have hcb := snd' hrest
    have htgt := budget_comp_linear hcatIdx hs
    convert budget_ite (budget_natEq hpos htgt)
      (budget_comp_linear hcatWrite (budget_prod hs hrest)) hcb using 1
    funext ⟨⟨s, pos⟩, inp, cb⟩
    simp [Q, toQueryMachine]
  have hQ_catMove : ComputableInSpace Q.catMove (CatalyticQueryMachine.encCatStateRead encQ)
      (encOption encBool) fun p => (CatalyticQueryMachine.encCatStateRead encQ p).length := by
    open ComputableInSpace in
    have hp1 := fst encQ (encPair (encOption encBool) encBool)
    have hs := fst' hp1
    have hpos := snd' hp1
    have htgt := budget_comp_linear hcatIdx hs
    convert budget_ite (budget_natLt hpos htgt) (budget_const (some true))
      (budget_ite (budget_natLt htgt hpos) (budget_const (some false)) (budget_const none)) using 1
    funext ⟨⟨s, pos⟩, inp, cb⟩
    simp [Q, toQueryMachine]
  have hQ_emit : ComputableInSpace Q.emit (CatalyticQueryMachine.encCatStateRead encQ) encBits
      fun p => (CatalyticQueryMachine.encCatStateRead encQ p).length := by
    open ComputableInSpace in
    have hp1 := fst encQ (encPair (encOption encBool) encBool)
    have hs := fst' hp1
    have hpos := snd' hp1
    have hrest := snd encQ (encPair (encOption encBool) encBool)
    have htgt := budget_comp_linear hcatIdx hs
    convert budget_ite (budget_natEq hpos htgt)
      (budget_comp_linear hemit (budget_prod hs hrest)) (budget_const []) using 1
    funext ⟨⟨s, pos⟩, inp, cb⟩
    simp [Q, toQueryMachine]
  have hQ_init : ComputableInSpace (fun a => (start a, 0)) enc encQ S :=
    ComputableInSpace.budget_prod hinit (ComputableInSpace.budget_const 0)
  -- Inductive simulation over `r ≤ timeCat a cat` steps of `M`.
  obtain ⟨cS, hcS⟩ := hsize
  have hsimAll : ∀ a cat, ∀ r ≤ timeCat a cat,
      ∃ (simT pos : ℕ),
        simT ≤ r * (max (cap a) 1 + 1) ∧
        pos < max (cap a) 1 ∧
        Q.runFrom (enc a) (start a, 0) cat 0 simT =
          (((M.runFrom (enc a) (start a) cat r).1, pos),
            (M.runFrom (enc a) (start a) cat r).2, (pos : ℤ)) ∧
        (∀ k < simT, Q.halted (Q.runFrom (enc a) (start a, 0) cat 0 k).1 = false) ∧
        (∀ k ≤ simT,
          let c := Q.runFrom (enc a) (start a, 0) cat 0 k
          (∃ i ≤ r, c.1.1 = (M.runFrom (enc a) (start a) cat i).1) ∧
          c.1.2 < max (cap a) 1 ∧ c.2.2 = (c.1.2 : ℤ)) ∧
        ((List.range simT).map fun k =>
          let c := Q.runFrom (enc a) (start a, 0) cat 0 k
          if Q.halted c.1 then []
          else Q.emit (c.1, (enc a)[Q.query c.1]?, c.2.1 c.2.2)).flatten =
          ((List.range r).map fun i =>
            let cfg := M.runFrom (enc a) (start a) cat i
            if M.halted cfg.1 then []
            else M.emit (cfg.1, (enc a)[M.query cfg.1]?, cfg.2 (M.catIdx cfg.1 : ℤ))).flatten := by
    intro a cat r
    induction r with
    | zero =>
      intro _
      refine ⟨0, 0, by simp, by omega, rfl, fun k hk => by omega, fun k hk => ?_, by simp⟩
      have hk0 : k = 0 := by omega
      subst hk0
      exact ⟨⟨0, le_rfl, rfl⟩, by simp, rfl⟩
    | succ r ih =>
      intro hr
      obtain ⟨simT, pos, hsimLe, hposLt, hrunEq, hpreQ, hinvQ, hemQ⟩ := ih (by omega)
      have hnh : M.halted (M.runFrom (enc a) (start a) cat r).1 = false := hpre a cat r (by omega)
      have htgtLt : M.catIdx (M.runFrom (enc a) (start a) cat r).1 < cap a :=
        hidx a cat r (by omega)
      obtain ⟨hstepRun, hstepInv, hstepEm⟩ :=
        M.toQueryMachine_simStep (enc a) hnh pos (cat := (M.runFrom (enc a) (start a) cat r).2)
      set tgt := M.catIdx (M.runFrom (enc a) (start a) cat r).1
      set d := (pos - tgt) + (tgt - pos)
      have hdLe : d + 1 ≤ max (cap a) 1 + 1 := by omega
      refine ⟨simT + (d + 1), tgt, ?_, by omega, ?_, ?_, ?_, ?_⟩
      · have := Nat.add_le_add hsimLe hdLe
        rw [Nat.succ_mul]; omega
      · rw [Q.runFrom_add, hrunEq, hstepRun, ← M.runFrom_succ]
      · intro k hk
        by_cases hk1 : k < simT
        · exact hpreQ k hk1
        · have hk' : k = simT + (k - simT) := by omega
          rw [hk', Q.runFrom_add, hrunEq]
          exact (hstepInv (k - simT) (by omega)).2.2.2
      · intro k hk
        by_cases hk1 : k ≤ simT
        · obtain ⟨⟨i, hi, his⟩, h1, h2⟩ := hinvQ k hk1
          exact ⟨⟨i, by omega, his⟩, h1, h2⟩
        · by_cases hk2 : k = simT + (d + 1)
          · subst hk2
            rw [Q.runFrom_add, hrunEq, hstepRun, ← M.runFrom_succ]
            exact ⟨⟨r + 1, le_rfl, rfl⟩, by dsimp only; omega, rfl⟩
          · have hk' : k = simT + (k - simT) := by omega
            rw [hk', Q.runFrom_add, hrunEq]
            obtain ⟨a1, a2, a3, _⟩ := hstepInv (k - simT) (by omega)
            exact ⟨⟨r, by omega, a1⟩, by dsimp only [Q] at a2 ⊢; omega, a3⟩
      · rw [List.range_add, List.map_append, List.flatten_append, hemQ]
        conv_rhs =>
          rw [List.range_succ, List.map_append, List.flatten_append,
            List.map_singleton, List.flatten_singleton]
        simp only [hnh, Bool.false_eq_true, ↓reduceIte]
        congr 1
        rw [List.map_map]
        have hcongr : List.map ((fun k =>
            let c := Q.runFrom (enc a) (start a, 0) cat 0 k
            if Q.halted c.1 then []
            else Q.emit (c.1, (enc a)[Q.query c.1]?, c.2.1 c.2.2)) ∘ (simT + ·))
            (List.range (d + 1)) =
            List.map (fun x =>
            let c := Q.runFrom (enc a) ((M.runFrom (enc a) (start a) cat r).1, pos)
              (M.runFrom (enc a) (start a) cat r).2 (pos : ℤ) x
            if Q.halted c.1 then []
            else Q.emit (c.1, (enc a)[Q.query c.1]?, c.2.1 c.2.2)) (List.range (d + 1)) := by
          refine List.map_congr_left fun x _ => ?_
          dsimp only [Function.comp_apply]
          rw [Q.runFrom_add, hrunEq]
        rw [hcongr]
        exact hstepEm
  -- Apply `CatalyticQueryMachine.computableInCatalyticSpaceFrom`.
  let simTimeCat (a : α) (cat : ℤ → Bool) : ℕ := (hsimAll a cat (timeCat a cat) le_rfl).choose
  refine Q.computableInCatalyticSpaceFrom hQ_query hQ_next hQ_catWrite hQ_catMove hQ_emit
    hQ_halted hQ_finish simTimeCat (fun a => timeBound a * (max (cap a) 1 + 1)) S
    (fun a => max (cap a) 1) hQ_init ?_ ?_ ?_ ?_ ?_ hlog ?_ ?_
  · intro a cat
    obtain ⟨_, hle, _, _, _, _, _⟩ := (hsimAll a cat (timeCat a cat) le_rfl).choose_spec
    exact hle.trans (Nat.mul_le_mul_right _ (htimeLe a cat))
  · intro a cat
    obtain ⟨_, _, _, hrun, _, _, _⟩ := (hsimAll a cat (timeCat a cat) le_rfl).choose_spec
    rw [hrun]
    exact hhalt a cat
  · intro a cat k hk
    obtain ⟨_, _, _, _, hpreQ, _, _⟩ := (hsimAll a cat (timeCat a cat) le_rfl).choose_spec
    exact hpreQ k hk
  · intro a cat
    obtain ⟨_, _, _, hrun, _, _, _⟩ := (hsimAll a cat (timeCat a cat) le_rfl).choose_spec
    rw [hrun]
    exact hrestore a cat
  · intro a cat
    obtain ⟨_, _, _, hrun, _, _, hem⟩ := (hsimAll a cat (timeCat a cat) le_rfl).choose_spec
    rw [hf a cat, CatalyticRAM.outputFrom_eq_flatten_append,
      CatalyticQueryMachine.outputFrom_eq_flatten_append, hem, hrun]
    rfl
  · intro a cat
    obtain ⟨_, _, _, _, _, hinv, _⟩ := (hsimAll a cat (timeCat a cat) le_rfl).choose_spec
    refine ⟨Finset.Ico (0 : ℤ) (max (cap a) 1 : ℤ), by simp, fun k hk => ?_⟩
    obtain ⟨_, hlt, heq⟩ := hinv k hk
    rw [heq, Finset.mem_Ico]
    omega
  · refine ⟨2 * cS + 4, fun a cat k hk => ?_⟩
    obtain ⟨_, _, _, _, _, hinv, _⟩ := (hsimAll a cat (timeCat a cat) le_rfl).choose_spec
    obtain ⟨⟨i, hi, his⟩, hlt, _⟩ := hinv k hk
    have h1 : (encS (Q.runFrom (enc a) (start a, 0) cat 0 k).1.1).length ≤ cS * S a := by
      rw [his]; exact hcS a cat i hi
    have h2 : (encNat (Q.runFrom (enc a) (start a, 0) cat 0 k).1.2).length ≤ S a + 1 := by
      rcases Nat.eq_zero_or_pos (cap a) with h0 | hpos
      · have hz : (Q.runFrom (enc a) (start a, 0) cat 0 k).1.2 = 0 := by omega
        rw [hz]; simp
      · have hle : (Q.runFrom (enc a) (start a, 0) cat 0 k).1.2 ≤ cap a := by omega
        exact (length_encNat_le_log2 hle).trans (by have := hlogCap a; omega)
    have hS1 : 1 ≤ S a := (Nat.le_add_left _ _).trans (hlog a)
    have hmul : (2 * cS + 4) * S a = 2 * (cS * S a) + 4 * S a := by ring
    simp only [encQ, encPair_apply, length_frame, List.length_append]
    omega

end CatalyticRAM

end CslibFrontier.Catalytic
