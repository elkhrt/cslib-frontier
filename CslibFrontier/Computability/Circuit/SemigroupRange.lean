module

public import Cslib.Algorithms.Lean.TimeM
public import Cslib.Computability.Circuit.Basic
public import CslibFrontier.Computability.Circuit.Prefix.Basic
public import Mathlib.Algebra.Free
public import Mathlib.Data.Nat.Log
import Mathlib.Data.List.FinRange

/-!
# Universal Semigroup Range-Query Circuits and Divide-and-Conquer Preprocessing

This module formalizes universal range-product circuits over arbitrary semigroups `(S, *)` using
`Cslib.Circuits.Circuit` over `Cslib.Circuits.Prefix.prefixSignature`:

- **Contiguous index ranges** (`Range n`): nonempty closed index intervals `[l, r]` in `Fin n`,
  their canonical words in `FreeSemigroup (Fin n)`, and universal semigroup evaluation
  `Range.eval`.
- **Interval straight-line programs** (`IntervalProg n`): binary straight-line programs over
  `prefixSignature` whose gates compute contiguous ranges by multiplying adjacent disjoint
  intervals, together with timed (`TimeM ℕ`) prefix and suffix chain builders (`buildPrefixes`,
  `buildSuffixes`).
- **Divide-and-conquer one-gate range preprocessing** (`alonSchieberBuild`,
  `alonSchieber_range_program`, `exists_alonSchieber_range_circuit`): for every `n : ℕ`, a
  deterministic `TimeM ℕ` algorithm running in time `≤ n * Nat.clog 2 n` builds an
  `IntervalProg n` of size `≤ n * Nat.clog 2 n` in which every contiguous range `q : Range n` is
  either already computed by a wire or equals the product of two adjacent precomputed wires.
  Consequently, any `m` range queries on `n` inputs have a universal `prefixSignature` circuit
  with `binaryComplexity c ≤ n * Nat.clog 2 n + m` computing all `m` range products simultaneously
  over every semigroup `(S, *)`.
-/

public section

namespace CslibFrontier.Computability.Circuit.SemigroupRange

open Cslib.Circuits
open Cslib.Circuits.Prefix
open Cslib.Algorithms.Lean

/-! ### Contiguous Index Ranges and Universal Semigroup Range Products -/

/-- A nonempty contiguous index range `[left, right]` in `Fin n`. -/
@[ext]
structure Range (n : ℕ) where
  /-- Left endpoint of the interval. -/
  left : Fin n
  /-- Right endpoint of the interval. -/
  right : Fin n
  /-- Ordering invariant `left ≤ right`. -/
  le : left ≤ right

namespace Range

/-- Singleton range `[j, j]`. -/
@[expose] def singleton {n : ℕ} (j : Fin n) : Range n :=
  ⟨j, j, le_refl j⟩

/-- Number of elements in `[left, right]`. -/
@[expose] def length {n : ℕ} (q : Range n) : ℕ :=
  q.right.val - q.left.val + 1

/-- Nonempty product of a nonempty list in a semigroup `S`. -/
def listProd {S : Type*} [Semigroup S] : (l : List S) → l ≠ [] → S
  | [], h => absurd rfl h
  | [x], _ => x
  | x :: y :: t, _ => x * listProd (y :: t) (List.cons_ne_nil y t)

private theorem listProd_append {S : Type*} [Semigroup S] :
    ∀ (l₁ l₂ : List S) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
      listProd (l₁ ++ l₂) (List.append_ne_nil_of_left_ne_nil h₁ l₂) =
        listProd l₁ h₁ * listProd l₂ h₂
  | [], _, h₁, _ => absurd rfl h₁
  | [x], y :: t, _, _ => rfl
  | [x], [], _, h₂ => absurd rfl h₂
  | x :: y :: t, l₂, _, h₂ => by
    simp only [List.cons_append, listProd]
    change x * listProd ((y :: t) ++ l₂) _ = _
    rw [listProd_append (y :: t) l₂ (List.cons_ne_nil y t) h₂, mul_assoc]

private theorem map_listProd {S T : Type*} [Semigroup S] [Semigroup T] (f : S →ₙ* T) :
    ∀ (l : List S) (hl : l ≠ []),
      f (listProd l hl) = listProd (l.map f) (by simpa using hl)
  | [], h => absurd rfl h
  | [x], _ => rfl
  | x :: y :: t, _ => by
    simp only [List.map_cons, listProd, map_mul]
    exact congrArg (f x * ·) (map_listProd f (y :: t) (List.cons_ne_nil y t))

/-- Ordered list of indices in `[q.left, q.right]`. -/
def toList {n : ℕ} (q : Range n) : List (Fin n) :=
  (List.finRange n).filter fun j ↦ decide (q.left ≤ j ∧ j ≤ q.right)

theorem toList_ne_nil {n : ℕ} (q : Range n) : q.toList ≠ [] := by
  intro h
  have hmem : q.left ∈ q.toList := by
    simp [toList, q.le]
  rw [h] at hmem
  cases hmem

/-- Canonical formal word `x_{left} * ⋯ * x_{right}` in `FreeSemigroup (Fin n)`. -/
def word {n : ℕ} (q : Range n) : FreeSemigroup (Fin n) :=
  listProd (q.toList.map FreeSemigroup.of) (by simpa using q.toList_ne_nil)

/-- Range product `x_{left} * ⋯ * x_{right}` over an arbitrary semigroup `(S, *)`. -/
@[expose] def eval {S : Type*} [Semigroup S] {n : ℕ} (q : Range n) (x : Fin n → S) : S :=
  FreeSemigroup.lift x q.word

theorem eval_eq_lift {S : Type*} [Semigroup S] {n : ℕ} (q : Range n) (x : Fin n → S) :
    q.eval x = FreeSemigroup.lift x q.word := rfl

theorem word_singleton {n : ℕ} (j : Fin n) :
    (singleton j).word = FreeSemigroup.of j := by
  have hlist : (singleton j).toList = [j] := by
    have hfilt : ∀ (l : List (Fin n)), l.Nodup → j ∈ l →
        l.filter (fun k ↦ decide (j ≤ k ∧ k ≤ j)) = [j] := by
      intro l
      induction l with
      | nil => intro _ hm; cases hm
      | cons a t ih =>
        intro hnd hm
        rw [List.nodup_cons] at hnd
        rw [List.filter_cons]
        by_cases haj : a = j
        · subst haj
          have hcond : decide (a ≤ a ∧ a ≤ a) = true := by simp
          simp only [hcond, ↓reduceIte]
          congr 1
          rw [List.filter_eq_nil_iff]
          intro b hb
          simp only [decide_eq_true_eq, not_and_or, not_le]
          by_contra h
          push Not at h
          exact hnd.1 ((le_antisymm h.2 h.1) ▸ hb)
        · have hcond : decide (j ≤ a ∧ a ≤ j) = false := by
            simp only [decide_eq_false_iff_not]
            intro ⟨h1, h2⟩
            exact haj (le_antisymm h2 h1)
          simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          exact ih hnd.2 ((List.mem_cons.mp hm).resolve_left (Ne.symm haj))
    exact hfilt (List.finRange n) (List.nodup_finRange n) (List.mem_finRange j)
  dsimp only [word]
  have hcongr : ∀ (l₁ l₂ : List (FreeSemigroup (Fin n))) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
      l₁ = l₂ → listProd l₁ h₁ = listProd l₂ h₂ := by
    rintro _ _ _ _ rfl; rfl
  exact hcongr _ [FreeSemigroup.of j] _ (List.cons_ne_nil _ _) (by rw [hlist]; rfl)

theorem toList_append_adjacent {n : ℕ} (q₁ q₂ q : Range n)
    (hl : q.left = q₁.left) (hr : q.right = q₂.right)
    (hadj : q₁.right.val + 1 = q₂.left.val) :
    q₁.toList ++ q₂.toList = q.toList := by
  have haux : ∀ (l : List (Fin n)), l.Pairwise (· < ·) →
      l.filter (fun j ↦ decide (q₁.left ≤ j ∧ j ≤ q₁.right)) ++
        l.filter (fun j ↦ decide (q₂.left ≤ j ∧ j ≤ q₂.right)) =
      l.filter (fun j ↦ decide (q.left ≤ j ∧ j ≤ q.right)) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a t ih =>
      intro hp
      rw [List.pairwise_cons] at hp
      have hle1 : q₁.left.val ≤ q₁.right.val := q₁.le
      have hle2 : q₂.left.val ≤ q₂.right.val := q₂.le
      have hl' : q.left.val = q₁.left.val := congrArg Fin.val hl
      have hr' : q.right.val = q₂.right.val := congrArg Fin.val hr
      by_cases h1 : q₁.left ≤ a ∧ a ≤ q₁.right
      · have h2 : ¬ (q₂.left ≤ a ∧ a ≤ q₂.right) := by
          intro ⟨h2l, _⟩
          have : a.val ≤ q₁.right.val := h1.2
          have : q₂.left.val ≤ a.val := h2l
          omega
        have hq : q.left ≤ a ∧ a ≤ q.right := by
          constructor
          · change q.left.val ≤ a.val; have : q₁.left.val ≤ a.val := h1.1; omega
          · change a.val ≤ q.right.val; have : a.val ≤ q₁.right.val := h1.2; omega
        simp only [List.filter_cons, decide_eq_true h1, decide_eq_false h2, decide_eq_true hq]
        exact congrArg (a :: ·) (ih hp.2)
      · by_cases h2 : q₂.left ≤ a ∧ a ≤ q₂.right
        · have hq : q.left ≤ a ∧ a ≤ q.right := by
            constructor
            · change q.left.val ≤ a.val; have : q₂.left.val ≤ a.val := h2.1; omega
            · change a.val ≤ q.right.val; have : a.val ≤ q₂.right.val := h2.2; omega
          have ht1 : t.filter (fun j ↦ decide (q₁.left ≤ j ∧ j ≤ q₁.right)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro b hb
            simp only [decide_eq_true_eq]
            intro ⟨_, hbr⟩
            have hab : a.val < b.val := hp.1 b hb
            have h2l : q₂.left.val ≤ a.val := h2.1
            have hbr' : b.val ≤ q₁.right.val := hbr
            omega
          simp only [List.filter_cons, decide_eq_false h1, decide_eq_true h2, decide_eq_true hq,
            ht1]
          have hih := ih hp.2
          rw [ht1, List.nil_append] at hih
          exact congrArg (a :: ·) hih
        · have hq : ¬ (q.left ≤ a ∧ a ≤ q.right) := by
            intro ⟨hql, hqr⟩
            change q.left.val ≤ a.val at hql
            change a.val ≤ q.right.val at hqr
            by_cases hle : a.val ≤ q₁.right.val
            · exact h1 ⟨by change q₁.left.val ≤ a.val; omega, hle⟩
            · exact h2 ⟨by change q₂.left.val ≤ a.val; omega, by change a.val ≤ q₂.right.val; omega⟩
          simp only [List.filter_cons, decide_eq_false h1, decide_eq_false h2, decide_eq_false hq]
          exact ih hp.2
  exact haux (List.finRange n) (List.pairwise_lt_finRange n)

theorem word_append_adjacent {n : ℕ} (q₁ q₂ q : Range n)
    (hl : q.left = q₁.left) (hr : q.right = q₂.right)
    (hadj : q₁.right.val + 1 = q₂.left.val) :
    q₁.word * q₂.word = q.word := by
  dsimp only [word]
  rw [← listProd_append]
  have hcongr : ∀ (l₁ l₂ : List (FreeSemigroup (Fin n))) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
      l₁ = l₂ → listProd l₁ h₁ = listProd l₂ h₂ := by
    rintro _ _ _ _ rfl; rfl
  refine hcongr _ _ _ _ ?_
  rw [← List.map_append, toList_append_adjacent q₁ q₂ q hl hr hadj]

end Range

/-! ### Interval Straight-Line Programs over `prefixSignature` -/

private theorem program_trace_lift {S : Type*} [Semigroup S] {n : ℕ} (x : Fin n → S) :
    ∀ {k : ℕ} (p : Program prefixSignature n k) (w : Wire n k),
      FreeSemigroup.lift x
        (p.trace (semigroupInterp (FreeSemigroup (Fin n))) FreeSemigroup.of w) =
      p.trace (semigroupInterp S) x w
  | _, .empty, .input j => FreeSemigroup.lift_of x j
  | _, .empty, .gate g => g.elim0
  | k + 1, .gate p l, .input j => FreeSemigroup.lift_of x j
  | k + 1, .gate p l, .gate g => by
    refine Fin.lastCases ?_ ?_ g
    · rw [Program.trace_gate_last, Program.trace_gate_last]
      cases l with
      | mk op wires =>
        cases op with
        | mul =>
          change FreeSemigroup.lift x
            (p.trace (semigroupInterp (FreeSemigroup (Fin n))) FreeSemigroup.of (wires 0) *
             p.trace (semigroupInterp (FreeSemigroup (Fin n))) FreeSemigroup.of (wires 1)) =
            p.trace (semigroupInterp S) x (wires 0) * p.trace (semigroupInterp S) x (wires 1)
          rw [map_mul, program_trace_lift x p (wires 0), program_trace_lift x p (wires 1)]
        | id =>
          exact program_trace_lift x p (wires 0)
    · intro g'
      change FreeSemigroup.lift x
          ((p.gate l).trace (semigroupInterp (FreeSemigroup (Fin n))) FreeSemigroup.of
            (Wire.gate g').castSucc) =
          (p.gate l).trace (semigroupInterp S) x (Wire.gate g').castSucc
      rw [Program.trace_gate_castSucc p l _ _ (.gate g'),
        Program.trace_gate_castSucc p l _ _ (.gate g')]
      exact program_trace_lift x p (.gate g')

/-- A straight-line binary semigroup program over `prefixSignature` whose gates compute contiguous
ranges by multiplying strictly adjacent disjoint intervals. -/
structure IntervalProg (n : ℕ) where
  /-- Number of binary gates in the program. -/
  size : ℕ
  /-- Underlying `Cslib.Circuits.Program` over `prefixSignature`. -/
  program : Program prefixSignature n size
  /-- Range computed by each internal gate. -/
  gateRange : Fin size → Range n
  /-- Every gate evaluates to its exact formal range word in `FreeSemigroup (Fin n)`. -/
  eval_gate_word : ∀ g : Fin size,
    program.trace (semigroupInterp (FreeSemigroup (Fin n))) FreeSemigroup.of (.gate g) =
      (gateRange g).word
  /-- Binary complexity of the underlying program is bounded by `size`. -/
  cost_le_size : program.cost (fun | .mul => 1 | .id => 0) ≤ size

namespace IntervalProg

/-- Range computed by any wire (input or internal gate) of an `IntervalProg`. -/
def wireRange {n : ℕ} (ip : IntervalProg n) : Wire n ip.size → Range n
  | .input j => Range.singleton j
  | .gate g => ip.gateRange g

theorem eval_wire_word {n : ℕ} (ip : IntervalProg n) (w : Wire n ip.size) :
    ip.program.trace (semigroupInterp (FreeSemigroup (Fin n))) FreeSemigroup.of w =
      (ip.wireRange w).word := by
  cases w with
  | input j =>
    rw [Program.trace_input, wireRange, Range.word_singleton]
  | gate g => exact ip.eval_gate_word g

theorem eval_wire {S : Type*} [Semigroup S] {n : ℕ} (ip : IntervalProg n) (x : Fin n → S)
    (w : Wire n ip.size) :
    ip.program.trace (semigroupInterp S) x w = (ip.wireRange w).eval x := by
  rw [← program_trace_lift x ip.program w, ip.eval_wire_word w, Range.eval_eq_lift]

/-- Empty `IntervalProg` with zero gates. -/
def empty (n : ℕ) : IntervalProg n where
  size := 0
  program := .empty
  gateRange := Fin.elim0
  eval_gate_word g := g.elim0
  cost_le_size := le_refl 0

/-- Append one binary `mul` gate combining two adjacent wires `w₁` and `w₂`. -/
def addGate {n : ℕ} (ip : IntervalProg n) (w₁ w₂ : Wire n ip.size)
    (hadj : (ip.wireRange w₁).right.val + 1 = (ip.wireRange w₂).left.val) :
    IntervalProg n where
  size := ip.size + 1
  program := ip.program.gate ⟨.mul, fun i ↦ if i.val = 0 then w₁ else w₂⟩
  gateRange := Fin.snoc ip.gateRange ⟨(ip.wireRange w₁).left, (ip.wireRange w₂).right, by
    have h1 : (ip.wireRange w₁).left.val ≤ (ip.wireRange w₁).right.val := (ip.wireRange w₁).le
    have h2 : (ip.wireRange w₂).left.val ≤ (ip.wireRange w₂).right.val := (ip.wireRange w₂).le
    change (ip.wireRange w₁).left.val ≤ (ip.wireRange w₂).right.val
    omega⟩
  eval_gate_word g := by
    refine Fin.lastCases ?_ ?_ g
    · rw [Program.trace_gate_last, Fin.snoc_last]
      change ip.program.trace (semigroupInterp (FreeSemigroup (Fin n))) FreeSemigroup.of w₁ *
          ip.program.trace (semigroupInterp (FreeSemigroup (Fin n))) FreeSemigroup.of w₂ = _
      rw [ip.eval_wire_word w₁, ip.eval_wire_word w₂]
      exact Range.word_append_adjacent (ip.wireRange w₁) (ip.wireRange w₂) _ rfl rfl hadj
    · intro g'
      change (ip.program.gate _).trace _ _ (Wire.gate g').castSucc = _
      rw [Program.trace_gate_castSucc, Fin.snoc_castSucc]
      exact ip.eval_gate_word g'
  cost_le_size := by
    rw [Program.cost_gate]
    exact Nat.add_le_add_right ip.cost_le_size 1

/-- `ip.Extends ip'` holds when every wire range of `ip` is preserved in `ip'`. -/
def Extends {n : ℕ} (ip ip' : IntervalProg n) : Prop :=
  ∃ f : Wire n ip.size → Wire n ip'.size, ∀ w, ip'.wireRange (f w) = ip.wireRange w

theorem extends_refl {n : ℕ} (ip : IntervalProg n) : ip.Extends ip :=
  ⟨id, fun _ ↦ rfl⟩

theorem extends_trans {n : ℕ} {a b c : IntervalProg n}
    (h₁ : a.Extends b) (h₂ : b.Extends c) : a.Extends c := by
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  exact ⟨g ∘ f, fun w ↦ (hg (f w)).trans (hf w)⟩

theorem extends_addGate {n : ℕ} (ip : IntervalProg n) (w₁ w₂ : Wire n ip.size)
    (hadj : (ip.wireRange w₁).right.val + 1 = (ip.wireRange w₂).left.val) :
    ip.Extends (ip.addGate w₁ w₂ hadj) := by
  refine ⟨Wire.castSucc, fun w ↦ ?_⟩
  cases w with
  | input j => rfl
  | gate g =>
    change (ip.addGate w₁ w₂ hadj).gateRange g.castSucc = ip.gateRange g
    simp [addGate]

/-- `ip.HasRange q` means some wire of `ip` computes `q`. -/
def HasRange {n : ℕ} (ip : IntervalProg n) (q : Range n) : Prop :=
  ∃ w : Wire n ip.size, ip.wireRange w = q

theorem HasRange.mono {n : ℕ} {ip ip' : IntervalProg n} {q : Range n}
    (hq : ip.HasRange q) (hext : ip.Extends ip') : ip'.HasRange q := by
  obtain ⟨w, hw⟩ := hq
  obtain ⟨f, hf⟩ := hext
  exact ⟨f w, (hf w).trans hw⟩

/-- `ip.AnswerableInOneGate q` means `q` is either already computed by a wire of `ip`, or equals
the product of two strictly adjacent wires of `ip`. -/
def AnswerableInOneGate {n : ℕ} (ip : IntervalProg n) (q : Range n) : Prop :=
  ip.HasRange q ∨
    ∃ w₁ w₂ : Wire n ip.size,
      (ip.wireRange w₁).left = q.left ∧
      (ip.wireRange w₂).right = q.right ∧
      (ip.wireRange w₁).right.val + 1 = (ip.wireRange w₂).left.val

theorem AnswerableInOneGate.mono {n : ℕ} {ip ip' : IntervalProg n} {q : Range n}
    (hq : ip.AnswerableInOneGate q) (hext : ip.Extends ip') :
    ip'.AnswerableInOneGate q := by
  rcases hq with h | ⟨w₁, w₂, h1, h2, hadj⟩
  · exact Or.inl (h.mono hext)
  · obtain ⟨f, hf⟩ := hext
    exact Or.inr ⟨f w₁, f w₂, by rw [hf, h1], by rw [hf, h2], by rw [hf, hf]; exact hadj⟩

/-! ### Prefix and Suffix Chain Builders -/

/-- Result of appending a prefix or suffix chain to an `IntervalProg`. -/
structure ChainResult (n : ℕ) where
  /-- Extended interval program. -/
  prog : IntervalProg n
  /-- Wire computing the longest built range. -/
  lastWire : Wire n prog.size

/-- Build all prefixes `[lo, lo + j]` (`0 ≤ j ≤ len`) starting from `lo` in `len` gates. -/
def buildPrefixes {n : ℕ} (lo : Fin n) :
    (len : ℕ) → lo.val + len < n → IntervalProg n → TimeM ℕ (ChainResult n)
  | 0, _, ip => pure ⟨ip, .input lo⟩
  | len + 1, hlt, ip => do
    let prev ← buildPrefixes lo len (by omega) ip
    TimeM.tick 1
    if h : (prev.prog.wireRange prev.lastWire).right.val + 1 = lo.val + len + 1 then
      let ip' := prev.prog.addGate prev.lastWire (.input ⟨lo.val + len + 1, hlt⟩) h
      pure ⟨ip', .gate (Fin.last prev.prog.size)⟩
    else
      pure prev

private theorem buildPrefixes_spec {n : ℕ} (lo : Fin n) :
    ∀ (len : ℕ) (hlt : lo.val + len < n) (ip : IntervalProg n),
      let r := (buildPrefixes lo len hlt ip).ret
      (buildPrefixes lo len hlt ip).time = len ∧
      r.prog.size = ip.size + len ∧
      ip.Extends r.prog ∧
      r.prog.wireRange r.lastWire = ⟨lo, ⟨lo.val + len, hlt⟩, by change lo.val ≤ lo.val + len; omega⟩ ∧
      ∀ (k : Fin n) (hk1 : lo ≤ k), k.val ≤ lo.val + len →
        r.prog.HasRange ⟨lo, k, hk1⟩
  | 0, hlt, ip => by
    refine ⟨rfl, rfl, extends_refl ip, ?_, fun k hk1 hk2 ↦ ?_⟩
    · simp only [buildPrefixes, TimeM.ret_pure, wireRange, Range.singleton]
      ext <;> simp
    · refine ⟨.input lo, ?_⟩
      have hkeq : k = lo := Fin.ext (by change lo.val ≤ k.val at hk1; omega)
      subst hkeq; rfl
  | len + 1, hlt, ip => by
    have ih := buildPrefixes_spec lo len (by omega) ip
    obtain ⟨htime, hsz, hext, hlast, hhas⟩ := ih
    let prev := (buildPrefixes lo len (by omega) ip).ret
    have hcond : (prev.prog.wireRange prev.lastWire).right.val + 1 = lo.val + len + 1 := by
      dsimp only [prev]; rw [hlast]
    have hstep_time : (buildPrefixes lo (len + 1) hlt ip).time =
        (buildPrefixes lo len (by omega) ip).time + 1 := by
      rw [buildPrefixes]
      simp only [TimeM.time_bind, TimeM.time_tick]
      change (buildPrefixes lo len (by omega) ip).time + (1 +
        (if h : (prev.prog.wireRange prev.lastWire).right.val + 1 = lo.val + len + 1 then
          (pure ⟨prev.prog.addGate prev.lastWire (.input ⟨lo.val + len + 1, hlt⟩) h,
            .gate (Fin.last prev.prog.size)⟩ : TimeM ℕ (ChainResult n))
        else pure prev).time) = _
      simp only [hcond, ↓reduceDIte, TimeM.time_pure, add_zero]
    have hstep_ret : (buildPrefixes lo (len + 1) hlt ip).ret =
        ⟨prev.prog.addGate prev.lastWire (.input ⟨lo.val + len + 1, hlt⟩) hcond,
         .gate (Fin.last prev.prog.size)⟩ := by
      rw [buildPrefixes]
      simp only [TimeM.ret_bind]
      change (if h : (prev.prog.wireRange prev.lastWire).right.val + 1 = lo.val + len + 1 then
          (pure ⟨prev.prog.addGate prev.lastWire (.input ⟨lo.val + len + 1, hlt⟩) h,
            .gate (Fin.last prev.prog.size)⟩ : TimeM ℕ (ChainResult n))
        else pure prev).ret = _
      simp only [hcond, ↓reduceDIte, TimeM.ret_pure]
    let wIn : Wire n prev.prog.size := .input ⟨lo.val + len + 1, hlt⟩
    refine ⟨by rw [hstep_time]; omega, ?_, ?_, ?_, fun k hk1 hk2 ↦ ?_⟩
    · rw [hstep_ret]
      change prev.prog.size + 1 = ip.size + (len + 1)
      dsimp only [prev] at *; omega
    · rw [hstep_ret]
      exact extends_trans hext (extends_addGate prev.prog prev.lastWire wIn hcond)
    · rw [hstep_ret]
      change (prev.prog.addGate prev.lastWire wIn hcond).gateRange (Fin.last prev.prog.size) = _
      simp only [addGate, Fin.snoc_last]
      ext
      · change (prev.prog.wireRange prev.lastWire).left.val = lo.val
        dsimp only [prev]; rw [hlast]
      · rfl
    · rw [hstep_ret]
      rcases Nat.lt_or_eq_of_le hk2 with hlt_k | heq_k
      · exact (hhas k hk1 (by omega)).mono (extends_addGate prev.prog prev.lastWire wIn hcond)
      · refine ⟨.gate (Fin.last prev.prog.size), ?_⟩
        change (prev.prog.addGate prev.lastWire wIn hcond).gateRange (Fin.last prev.prog.size) = _
        simp only [addGate, Fin.snoc_last]
        ext
        · change (prev.prog.wireRange prev.lastWire).left.val = lo.val
          dsimp only [prev]; rw [hlast]
        · exact heq_k.symm

/-- Build all suffixes `[hi - j, hi]` (`0 ≤ j ≤ len`) ending at `hi` in `len` gates. -/
def buildSuffixes {n : ℕ} (hi : Fin n) :
    (len : ℕ) → len ≤ hi.val → IntervalProg n → TimeM ℕ (ChainResult n)
  | 0, _, ip => pure ⟨ip, .input hi⟩
  | len + 1, hle, ip => do
    let prev ← buildSuffixes hi len (by omega) ip
    TimeM.tick 1
    let idx : Fin n := ⟨hi.val - (len + 1), by omega⟩
    if h : (prev.prog.wireRange (.input idx)).right.val + 1 =
        (prev.prog.wireRange prev.lastWire).left.val then
      let ip' := prev.prog.addGate (.input idx) prev.lastWire h
      pure ⟨ip', .gate (Fin.last prev.prog.size)⟩
    else
      pure prev

private theorem buildSuffixes_spec {n : ℕ} (hi : Fin n) :
    ∀ (len : ℕ) (hle : len ≤ hi.val) (ip : IntervalProg n),
      let r := (buildSuffixes hi len hle ip).ret
      (buildSuffixes hi len hle ip).time = len ∧
      r.prog.size = ip.size + len ∧
      ip.Extends r.prog ∧
      r.prog.wireRange r.lastWire =
        ⟨⟨hi.val - len, by omega⟩, hi, by change hi.val - len ≤ hi.val; omega⟩ ∧
      ∀ (k : Fin n), hi.val - len ≤ k.val → ∀ (hk2 : k ≤ hi),
        r.prog.HasRange ⟨k, hi, hk2⟩
  | 0, hle, ip => by
    refine ⟨rfl, rfl, extends_refl ip, ?_, fun k hk1 hk2 ↦ ?_⟩
    · simp only [buildSuffixes, TimeM.ret_pure, wireRange, Range.singleton]
      ext <;> simp
    · refine ⟨.input hi, ?_⟩
      have hkeq : k = hi := Fin.ext (by change k.val ≤ hi.val at hk2; omega)
      subst hkeq; rfl
  | len + 1, hle, ip => by
    have ih := buildSuffixes_spec hi len (by omega) ip
    obtain ⟨htime, hsz, hext, hlast, hhas⟩ := ih
    let prev := (buildSuffixes hi len (by omega) ip).ret
    let idx : Fin n := ⟨hi.val - (len + 1), by omega⟩
    have hcond : (prev.prog.wireRange (.input idx)).right.val + 1 =
        (prev.prog.wireRange prev.lastWire).left.val := by
      dsimp only [prev]; rw [hlast]; change (hi.val - (len + 1)) + 1 = hi.val - len; omega
    have hstep_time : (buildSuffixes hi (len + 1) hle ip).time =
        (buildSuffixes hi len (by omega) ip).time + 1 := by
      rw [buildSuffixes]
      simp only [TimeM.time_bind, TimeM.time_tick]
      change (buildSuffixes hi len (by omega) ip).time + (1 +
        (if h : (prev.prog.wireRange (.input idx)).right.val + 1 =
            (prev.prog.wireRange prev.lastWire).left.val then
          (pure ⟨prev.prog.addGate (.input idx) prev.lastWire h,
            .gate (Fin.last prev.prog.size)⟩ : TimeM ℕ (ChainResult n))
        else pure prev).time) = _
      simp only [hcond, ↓reduceDIte, TimeM.time_pure, add_zero]
    have hstep_ret : (buildSuffixes hi (len + 1) hle ip).ret =
        ⟨prev.prog.addGate (.input idx) prev.lastWire hcond,
         .gate (Fin.last prev.prog.size)⟩ := by
      rw [buildSuffixes]
      simp only [TimeM.ret_bind]
      change (if h : (prev.prog.wireRange (.input idx)).right.val + 1 =
            (prev.prog.wireRange prev.lastWire).left.val then
          (pure ⟨prev.prog.addGate (.input idx) prev.lastWire h,
            .gate (Fin.last prev.prog.size)⟩ : TimeM ℕ (ChainResult n))
        else pure prev).ret = _
      simp only [hcond, ↓reduceDIte, TimeM.ret_pure]
    refine ⟨by rw [hstep_time]; omega, ?_, ?_, ?_, fun k hk1 hk2 ↦ ?_⟩
    · rw [hstep_ret]
      change prev.prog.size + 1 = ip.size + (len + 1)
      dsimp only [prev] at *; omega
    · rw [hstep_ret]
      exact extends_trans hext (extends_addGate prev.prog (.input idx) prev.lastWire hcond)
    · rw [hstep_ret]
      change (prev.prog.addGate (.input idx) prev.lastWire hcond).gateRange
        (Fin.last prev.prog.size) = _
      simp only [addGate, Fin.snoc_last]
      ext
      · rfl
      · change (prev.prog.wireRange prev.lastWire).right.val = hi.val
        dsimp only [prev]; rw [hlast]
    · rw [hstep_ret]
      rcases Nat.lt_or_eq_of_le hk1 with hlt_k | heq_k
      · exact (hhas k (by omega) hk2).mono
          (extends_addGate prev.prog (.input idx) prev.lastWire hcond)
      · refine ⟨.gate (Fin.last prev.prog.size), ?_⟩
        change (prev.prog.addGate (.input idx) prev.lastWire hcond).gateRange
          (Fin.last prev.prog.size) = _
        simp only [addGate, Fin.snoc_last]
        ext
        · exact heq_k
        · change (prev.prog.wireRange prev.lastWire).right.val = hi.val
          dsimp only [prev]; rw [hlast]

end IntervalProg

/-! ### Divide-and-Conquer One-Gate Range Preprocessing (`O(n log n)`) -/

private theorem clog_two_div_two_le {len : ℕ} (h : 2 ≤ len) :
    Nat.clog 2 (len / 2) + 1 ≤ Nat.clog 2 len := by
  have h1 : 1 ≤ Nat.clog 2 len := Nat.clog_pos (by omega) (by omega)
  have hpow : len ≤ 2 ^ Nat.clog 2 len := Nat.le_pow_clog (by omega) len
  have hdiv : len / 2 ≤ 2 ^ (Nat.clog 2 len - 1) := by
    have : 2 * (len / 2) ≤ 2 * 2 ^ (Nat.clog 2 len - 1) := by
      have hp : 2 * 2 ^ (Nat.clog 2 len - 1) = 2 ^ Nat.clog 2 len := by
        rw [← pow_succ', Nat.sub_add_cancel h1]
      omega
    omega
  have := Nat.clog_le_of_le_pow hdiv
  omega

private theorem clog_two_sub_div_two_le {len : ℕ} (h : 2 ≤ len) :
    Nat.clog 2 (len - len / 2) + 1 ≤ Nat.clog 2 len := by
  have h1 : 1 ≤ Nat.clog 2 len := Nat.clog_pos (by omega) (by omega)
  have hpow : len ≤ 2 ^ Nat.clog 2 len := Nat.le_pow_clog (by omega) len
  have hdiv : len - len / 2 ≤ 2 ^ (Nat.clog 2 len - 1) := by
    have hp : 2 * 2 ^ (Nat.clog 2 len - 1) = 2 ^ Nat.clog 2 len := by
      rw [← pow_succ', Nat.sub_add_cancel h1]
    omega
  have := Nat.clog_le_of_le_pow hdiv
  omega

/-- Recursive midpoint suffix/prefix preprocessing on `[lo, lo + len)`. -/
def alonSchieberAux (n : ℕ) (lo len : ℕ) (hhi : lo + len ≤ n) (ip : IntervalProg n) :
    TimeM ℕ (IntervalProg n) :=
  if hlen : len ≤ 1 then
    pure ip
  else
    let mid := len / 2
    do
      let sRes ← IntervalProg.buildSuffixes ⟨lo + mid - 1, by omega⟩ (mid - 1)
        (by change mid - 1 ≤ lo + mid - 1; omega) ip
      let pRes ← IntervalProg.buildPrefixes ⟨lo + mid, by omega⟩ (len - mid - 1)
        (by change (lo + mid) + (len - mid - 1) < n; omega) sRes.prog
      TimeM.tick 2
      let ipL ← alonSchieberAux n lo mid (by omega) pRes.prog
      alonSchieberAux n (lo + mid) (len - mid) (by omega) ipL
termination_by len

/-- Construct a divide-and-conquer `IntervalProg n` of size `≤ n * Nat.clog 2 n` answering every
contiguous range query in at most one additional binary semigroup operation. -/
def alonSchieberBuild (n : ℕ) : TimeM ℕ (IntervalProg n) :=
  alonSchieberAux n 0 n (by omega) (.empty n)

private theorem alonSchieberAux_spec (n : ℕ) :
    ∀ (len lo : ℕ) (hhi : lo + len ≤ n) (ip : IntervalProg n),
      let res := alonSchieberAux n lo len hhi ip
      res.time ≤ len * Nat.clog 2 len ∧
      res.ret.size ≤ ip.size + len * Nat.clog 2 len ∧
      ip.Extends res.ret ∧
      ∀ q : Range n, lo ≤ q.left.val → q.right.val < lo + len →
        res.ret.AnswerableInOneGate q := by
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro lo hhi ip
    rw [alonSchieberAux]
    split_ifs with hlen
    · refine ⟨by simp, by simp, IntervalProg.extends_refl ip, fun q hlo hhi_q ↦ ?_⟩
      have heq : q.left = q.right := Fin.ext (by have := q.le; change q.left.val ≤ q.right.val at this; omega)
      left
      refine ⟨.input q.left, ?_⟩
      ext
      · rfl
      · exact congrArg Fin.val heq
    · have hge2 : 2 ≤ len := by omega
      let mid := len / 2
      have hS := IntervalProg.buildSuffixes_spec ⟨lo + mid - 1, by omega⟩ (mid - 1)
        (by change mid - 1 ≤ lo + mid - 1; omega) ip
      let sRes := (IntervalProg.buildSuffixes ⟨lo + mid - 1, by omega⟩ (mid - 1)
        (by change mid - 1 ≤ lo + mid - 1; omega) ip).ret
      have hP := IntervalProg.buildPrefixes_spec ⟨lo + mid, by omega⟩ (len - mid - 1)
        (by change (lo + mid) + (len - mid - 1) < n; omega) sRes.prog
      let pRes := (IntervalProg.buildPrefixes ⟨lo + mid, by omega⟩ (len - mid - 1)
        (by change (lo + mid) + (len - mid - 1) < n; omega) sRes.prog).ret
      have hL := ih mid (by omega) lo (by omega) pRes.prog
      let ipL := (alonSchieberAux n lo mid (by omega) pRes.prog).ret
      have hR := ih (len - mid) (by omega) (lo + mid) (by omega) ipL
      have hclog1 : Nat.clog 2 mid + 1 ≤ Nat.clog 2 len := clog_two_div_two_le hge2
      have hclog2 : Nat.clog 2 (len - mid) + 1 ≤ Nat.clog 2 len := clog_two_sub_div_two_le hge2
      have hm1 : mid * Nat.clog 2 mid ≤ mid * (Nat.clog 2 len - 1) :=
        Nat.mul_le_mul_left mid (by omega)
      have hm2 : (len - mid) * Nat.clog 2 (len - mid) ≤ (len - mid) * (Nat.clog 2 len - 1) :=
        Nat.mul_le_mul_left (len - mid) (by omega)
      have hsum : mid * (Nat.clog 2 len - 1) + (len - mid) * (Nat.clog 2 len - 1) =
          len * (Nat.clog 2 len - 1) := by
        rw [← Nat.add_mul]; congr 1; omega
      have hk1 : 1 ≤ Nat.clog 2 len := Nat.clog_pos (by omega) (by omega)
      have hmul : len + len * (Nat.clog 2 len - 1) = len * Nat.clog 2 len := by
        conv_rhs => rw [← Nat.sub_add_cancel hk1, Nat.mul_add, Nat.mul_one]
        omega
      have hs1 := hS.1; have hs2 := hS.2.1
      have hp1 := hP.1; have hp2 := hP.2.1
      have hl1 := hL.1; have hl2 := hL.2.1
      have hr1 := hR.1; have hr2 := hR.2.1
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind]
      refine ⟨?_, ?_, ?_, fun q hlo hhi_q ↦ ?_⟩
      · dsimp only [mid, sRes, pRes, ipL] at hs1 hp1 hl1 hr1 hm1 hm2 hsum
        omega
      · dsimp only [mid, sRes, pRes, ipL] at hs2 hp2 hl2 hr2 hm1 hm2 hsum
        omega
      · exact IntervalProg.extends_trans hS.2.2.1
          (IntervalProg.extends_trans hP.2.2.1 (IntervalProg.extends_trans hL.2.2.1 hR.2.2.1))
      · by_cases hleft : q.right.val < lo + mid
        · exact (hL.2.2.2 q hlo hleft).mono hR.2.2.1
        · by_cases hright : lo + mid ≤ q.left.val
          · exact hR.2.2.2 q hright (by omega)
          · have h1 : q.left ≤ ⟨lo + mid - 1, by omega⟩ := by
              change q.left.val ≤ lo + mid - 1; omega
            have h2 : ⟨lo + mid, by omega⟩ ≤ q.right := by
              change lo + mid ≤ q.right.val; omega
            have hsuf : sRes.prog.HasRange ⟨q.left, ⟨lo + mid - 1, by omega⟩, h1⟩ :=
              hS.2.2.2.2 q.left (by change (lo + mid - 1) - (mid - 1) ≤ q.left.val; omega) h1
            have hpre : pRes.prog.HasRange ⟨⟨lo + mid, by omega⟩, q.right, h2⟩ :=
              hP.2.2.2.2 q.right h2 (by change q.right.val ≤ (lo + mid) + (len - mid - 1); omega)
            have hextPR : pRes.prog.Extends (alonSchieberAux n (lo + mid) (len - mid)
                (by omega) ipL).ret :=
              IntervalProg.extends_trans hL.2.2.1 hR.2.2.1
            obtain ⟨w₁, hw₁⟩ := (hsuf.mono hP.2.2.1).mono hextPR
            obtain ⟨w₂, hw₂⟩ := hpre.mono hextPR
            exact Or.inr ⟨w₁, w₂, by rw [hw₁], by rw [hw₂],
              by rw [hw₁, hw₂]; change (lo + mid - 1) + 1 = lo + mid; omega⟩

/-- Divide-and-conquer one-gate range preprocessing: `alonSchieberBuild n` runs in `TimeM ℕ` time
`≤ n * Nat.clog 2 n` and constructs an `IntervalProg n` of size `≤ n * Nat.clog 2 n` in which every
contiguous range `q : Range n` is answerable in at most one additional binary semigroup gate. -/
theorem alonSchieber_range_program (n : ℕ) :
    (alonSchieberBuild n).time ≤ n * Nat.clog 2 n ∧
    (alonSchieberBuild n).ret.size ≤ n * Nat.clog 2 n ∧
    ∀ q : Range n, (alonSchieberBuild n).ret.AnswerableInOneGate q := by
  have h := alonSchieberAux_spec n n 0 (by omega) (.empty n)
  exact ⟨h.1, by simpa [alonSchieberBuild, IntervalProg.empty] using h.2.1,
    fun q ↦ h.2.2.2 q (Nat.zero_le _) (by simp)⟩

/-- Universal `O(n log n + m)` circuit for `m` arbitrary contiguous range queries on `n` inputs
over every semigroup `(S, *)`. -/
theorem exists_alonSchieber_range_circuit {m n : ℕ} (qs : Fin m → Range n) :
    ∃ c : Circuit prefixSignature n m,
      binaryComplexity c ≤ n * Nat.clog 2 n + m ∧
      ∀ (S : Type*) [Semigroup S], c.Computes (semigroupInterp S) (fun x i ↦ (qs i).eval x) := by
  obtain ⟨_, hsz0, hans⟩ := alonSchieber_range_program n
  let ip0 := (alonSchieberBuild n).ret
  have hbuild : ∀ (k : ℕ) (hk : k ≤ m),
      ∃ (ip : IntervalProg n) (outs : Fin k → Wire n ip.size),
        ip0.Extends ip ∧
        ip.size ≤ ip0.size + k ∧
        ∀ i : Fin k, ip.wireRange (outs i) = qs ⟨i.val, by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨ip0, Fin.elim0, IntervalProg.extends_refl ip0, le_refl _, fun i ↦ i.elim0⟩
    | succ k ih =>
      intro hk
      obtain ⟨ip, outs, hext, hsz, houts⟩ := ih (by omega)
      have hq := (hans (qs ⟨k, hk⟩)).mono hext
      rcases hq with ⟨w, hw⟩ | ⟨w₁, w₂, h1, h2, hadj⟩
      · refine ⟨ip, Fin.snoc outs w, hext, by omega, fun i ↦ ?_⟩
        refine Fin.lastCases ?_ ?_ i
        · simpa [Fin.snoc_last] using hw
        · intro i'; simpa [Fin.snoc_castSucc] using houts i'
      · refine ⟨ip.addGate w₁ w₂ hadj,
          fun i : Fin (k + 1) ↦
            if hi : i.val < k then (outs ⟨i.val, hi⟩).castSucc else .gate (Fin.last ip.size),
          IntervalProg.extends_trans hext (IntervalProg.extends_addGate ip w₁ w₂ hadj),
          by change ip.size + 1 ≤ ip0.size + (k + 1); omega, fun i ↦ ?_⟩
        by_cases hi : i.val < k
        · simp only [hi, ↓reduceDIte]
          have hcast : (ip.addGate w₁ w₂ hadj).wireRange (outs ⟨i.val, hi⟩).castSucc =
              ip.wireRange (outs ⟨i.val, hi⟩) := by
            cases outs ⟨i.val, hi⟩ with
            | input j => rfl
            | gate g =>
              change (ip.addGate w₁ w₂ hadj).gateRange g.castSucc = ip.gateRange g
              simp [IntervalProg.addGate]
          rw [hcast]
          exact houts ⟨i.val, hi⟩
        · simp only [hi, ↓reduceDIte]
          have hik : i.val = k := by omega
          change (ip.addGate w₁ w₂ hadj).gateRange (Fin.last ip.size) = qs ⟨i.val, by omega⟩
          simp only [IntervalProg.addGate, Fin.snoc_last, hik]
          ext
          · exact congrArg Fin.val h1
          · exact congrArg Fin.val h2
  obtain ⟨ip, outs, _, hsz, houts⟩ := hbuild m (le_refl m)
  refine ⟨{ size := ip.size, program := ip.program, outputs := outs }, ?_, fun S _ x ↦ ?_⟩
  · exact ip.cost_le_size.trans (hsz.trans (Nat.add_le_add_right hsz0 m))
  · funext i
    change ip.program.trace (semigroupInterp S) x (outs i) = (qs i).eval x
    rw [ip.eval_wire x (outs i), houts i]

end CslibFrontier.Computability.Circuit.SemigroupRange
