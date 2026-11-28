module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Random-Access Multi-Tape Turing Machines and `DLOGTIME`

Defines deterministic random-access multi-tape Turing machines (`RandomAccessTM`), the logarithmic
time complexity class `DLOGTIME`, direct-connection query words (`dclWord`), `DLOGTIME` predicate
decidability (`DecidesInDlogtime`), sequential composition (`RandomAccessTM.seq`), and logarithmic-
time binary search for input length (`binSearchLenTM`, `binSearchLenTM_spec`).
-/

public section

namespace CslibFrontier

open Finset Turing Turing.MultiTapeTM

private lemma bits_length_pos_of_ne_zero {n : ℕ} (hn : n ≠ 0) : 0 < n.bits.length := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : m ≠ 0 := by omega
    rw [Nat.bit0_bits m hm]; simp
  · rw [Nat.bit1_bits]; simp

private lemma lt_two_pow_bits_length (n : ℕ) : n < 2 ^ n.bits.length := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hm : 0 < m := by omega
        rw [Nat.bit0_bits m hm.ne', List.length_cons, pow_succ']
        have := ih m (by omega); omega
      · rw [Nat.bit1_bits, List.length_cons, pow_succ']
        have := ih m (by omega); omega

private lemma two_pow_bits_length_sub_one_le {n : ℕ} (hn : 0 < n) :
    2 ^ (n.bits.length - 1) ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hm : 0 < m := by omega
      rw [Nat.bit0_bits m hm.ne', List.length_cons]
      have hpos := bits_length_pos_of_ne_zero hm.ne'
      have h1 : m.bits.length + 1 - 1 = (m.bits.length - 1) + 1 := by omega
      rw [h1, pow_succ']
      have := ih m (by omega) hm; omega
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · rw [Nat.bit1_bits, List.length_cons]
        have hpos := bits_length_pos_of_ne_zero hm.ne'
        have h1 : m.bits.length + 1 - 1 = (m.bits.length - 1) + 1 := by omega
        rw [h1, pow_succ']
        have := ih m (by omega) hm; omega

private lemma bits_length_mono {a b : ℕ} (h : a ≤ b) : a.bits.length ≤ b.bits.length := by
  by_contra hlt
  push Not at hlt
  have ha : 0 < a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    subst ha0; simp at hlt
  have h1 := two_pow_bits_length_sub_one_le ha
  have h2 := lt_two_pow_bits_length b
  have h3 : 2 ^ b.bits.length ≤ 2 ^ (a.bits.length - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

private def raDropLeadingFalse : List Bool → List Bool
  | [] => []
  | false :: l => raDropLeadingFalse l
  | true :: l => true :: l

private def raStripTrailingZeros (l : List Bool) : List Bool :=
  (raDropLeadingFalse l.reverse).reverse

private lemma raStripTrailingZeros_cons (b : Bool) (l : List Bool) :
    raStripTrailingZeros (b :: l) =
      if raStripTrailingZeros l = [] ∧ b = false then [] else b :: raStripTrailingZeros l := by
  unfold raStripTrailingZeros
  rw [List.reverse_cons]
  have haux : ∀ u : List Bool,
      raDropLeadingFalse (u ++ [b]) =
        if raDropLeadingFalse u = [] ∧ b = false then [] else raDropLeadingFalse u ++ [b] := by
    intro u
    induction u with
    | nil => cases b <;> simp [raDropLeadingFalse]
    | cons x xs ih =>
      cases x with
      | false => exact ih
      | true => simp [raDropLeadingFalse]
  rw [haux l.reverse]
  by_cases h : raDropLeadingFalse l.reverse = [] ∧ b = false
  · have h' : (raDropLeadingFalse l.reverse).reverse = [] ∧ b = false := ⟨by simp [h.1], h.2⟩
    rw [ite_eq_left h, ite_eq_left h', List.reverse_nil]
  · have h' : ¬((raDropLeadingFalse l.reverse).reverse = [] ∧ b = false) := fun ⟨h1, h2⟩ =>
      h ⟨List.reverse_eq_nil_iff.mp h1, h2⟩
    rw [ite_eq_right h, ite_eq_right h', List.reverse_append]
    rfl


/-! ### Random-Access Multi-Tape Turing Machines and `DLOGTIME` -/

/-- First nonnegative cell index where a tape is blank (`none`), or `0` if none exists. -/
@[expose] noncomputable def firstBlank (t : ℤ → Option Bool) : ℕ := by
  classical
  exact if h : ∃ i : ℕ, t (i : ℤ) = none then Nat.find h else 0

/-- Natural number encoded in little-endian binary on cells `0 .. firstBlank t - 1` of the index
tape `t`. -/
@[expose] noncomputable def indexAddr (t : ℤ → Option Bool) : ℕ :=
  ∑ j ∈ range (firstBlank t), ((t (j : ℤ)).getD false).toNat * 2 ^ j

/-- One step action of a random-access Turing machine with `k + 1` tapes (tape `0` is the binary
index tape; tapes `1 .. k` are work tapes). -/
@[ext] structure RAAction (k : ℕ) (State : Type*) where
  /-- Next control state, or `none` to halt. -/
  nextState : Option State
  /-- Acceptance verdict when halting (`nextState = none`). -/
  accept : Bool
  /-- Optional write and head movement on each of the `k + 1` tapes. -/
  tapeOps : Fin (k + 1) → Option (Option Bool) × SignType

/-- A deterministic random-access Turing machine with `k + 1` binary work tapes (tape `0` is the
index tape). On each step, it queries `w[indexAddr (tapes 0)]? : Option Bool` on the input word
`w` alongside its `k + 1` work-tape head symbols. -/
@[ext] structure RandomAccessTM (k : ℕ) (State : Type*) where
  /-- Initial control state. -/
  q₀ : State
  /-- Deterministic transition function. -/
  tr : State → Option Bool → (Fin (k + 1) → Option Bool) → RAAction k State

/-- Instantaneous configuration of a `RandomAccessTM k State`. -/
@[ext] structure RACfg (k : ℕ) (State : Type*) where
  /-- Current control state (`none` when halted). -/
  state : Option State
  /-- Acceptance verdict (meaningful once `state = none`). -/
  accepted : Bool
  /-- Contents of the `k + 1` tapes (`0` = index tape). -/
  tapes : Fin (k + 1) → ℤ → Option Bool
  /-- Head positions on the `k + 1` tapes. -/
  heads : Fin (k + 1) → ℤ

/-- Initial configuration of a random-access Turing machine: state `some q₀`, all tapes blank,
all heads at cell `0`. -/
@[expose] def RACfg.init {k : ℕ} {State : Type*} (q₀ : State) : RACfg k State where
  state := some q₀
  accepted := false
  tapes _ _ := none
  heads _ := 0

/-- Single deterministic transition step of `M` on input word `w : List Bool`. -/
@[expose] noncomputable def RandomAccessTM.step {k : ℕ} {State : Type*}
    (M : RandomAccessTM k State) (w : List Bool) (cfg : RACfg k State) : RACfg k State :=
  match cfg.state with
  | none => cfg
  | some q =>
    let addr := indexAddr (cfg.tapes 0)
    let act := M.tr q (w[addr]?) (fun r => cfg.tapes r (cfg.heads r))
    { state := act.nextState
      accepted := if act.nextState.isNone then act.accept else false
      tapes := fun r =>
        match (act.tapeOps r).1 with
        | none => cfg.tapes r
        | some s => Function.update (cfg.tapes r) (cfg.heads r) s
      heads := fun r => cfg.heads r + ((act.tapeOps r).2.cast : ℤ) }

/-- Configuration reached by `M` on input `w` after `t` steps from `cfg`. -/
@[expose] noncomputable def RandomAccessTM.runFrom {k : ℕ} {State : Type*}
    (M : RandomAccessTM k State) (w : List Bool) (cfg : RACfg k State) (t : ℕ) : RACfg k State :=
  (M.step w)^[t] cfg

/-- Configuration reached by `M` on input `w` after `t` steps from the initial configuration. -/
@[expose] noncomputable def RandomAccessTM.run {k : ℕ} {State : Type*}
    (M : RandomAccessTM k State) (w : List Bool) (t : ℕ) : RACfg k State :=
  M.runFrom w (RACfg.init M.q₀) t

theorem RandomAccessTM.step_of_halted {k : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (w : List Bool) {cfg : RACfg k State} (h : cfg.state = none) :
    M.step w cfg = cfg := by
  simp [RandomAccessTM.step, h]

theorem RandomAccessTM.runFrom_of_halted {k : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (w : List Bool) {cfg : RACfg k State} (h : cfg.state = none) (t : ℕ) :
    M.runFrom w cfg t = cfg := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [RandomAccessTM.runFrom, Function.iterate_succ_apply', ← RandomAccessTM.runFrom, ih,
      M.step_of_halted w h]

theorem RandomAccessTM.runFrom_add {k : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (w : List Bool) (cfg : RACfg k State) (t₁ t₂ : ℕ) :
    M.runFrom w cfg (t₁ + t₂) = M.runFrom w (M.runFrom w cfg t₁) t₂ := by
  rw [RandomAccessTM.runFrom, RandomAccessTM.runFrom, RandomAccessTM.runFrom,
    Nat.add_comm, Function.iterate_add_apply]

theorem RandomAccessTM.runFrom_mono_of_halted {k : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (w : List Bool) (cfg : RACfg k State) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (h : (M.runFrom w cfg t₁).state = none) :
    M.runFrom w cfg t₂ = M.runFrom w cfg t₁ := by
  rw [show t₂ = t₁ + (t₂ - t₁) by omega, M.runFrom_add, M.runFrom_of_halted w h]

/-- `M` decides language `L : Set (List Bool)` within time bound `T : ℕ → ℕ`. -/
@[expose] def RandomAccessTM.DecidesInTime {k : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (L : Set (List Bool)) (T : ℕ → ℕ) : Prop :=
  ∀ w : List Bool,
    (M.run w (T w.length)).state = none ∧
    ((M.run w (T w.length)).accepted = true ↔ w ∈ L)

/-- The complexity class **`DLOGTIME`**: languages decided by a finite-state random-access
multi-tape Turing machine in deterministic time `c₁ * ℓ(|w|) + c₂`. -/
@[expose] def DLOGTIME : Set (Set (List Bool)) :=
  { L | ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : RandomAccessTM k State) (c₁ c₂ : ℕ),
      M.DecidesInTime L (fun N => c₁ * N.bits.length + c₂) }

/-- Direct-connection query word `frame (encA a) ++ 1^n` encoding query argument `a` together with
unary input length `n`. -/
@[expose] def dclWord {α : Type*} (encA : α ↪ List Bool) (a : α) (n : ℕ) : List Bool :=
  frame (encA a) ++ List.replicate n true

/-- A predicate `P : α × ℕ → Bool` is decided in `DLOGTIME` up to argument-encoding factor `B` if
some language `L ∈ DLOGTIME` agrees with `P (a, n)` on `dclWord encA a n` whenever
`(encA a).length ≤ B * (n.bits.length + 1)`. -/
@[expose] def DecidesInDlogtime {α : Type*} (encA : α ↪ List Bool) (B : ℕ)
    (P : α × ℕ → Bool) : Prop :=
  ∃ L ∈ DLOGTIME, ∀ a n, (encA a).length ≤ B * (n.bits.length + 1) →
    (dclWord encA a n ∈ L ↔ P (a, n) = true)

/-! ### Index-Tape Evaluation Lemmas -/

/-- Bit-list tape layout at cells `0 .. l.length - 1` (`none` elsewhere). -/
@[expose] def raListTape (l : List Bool) : ℤ → Option Bool :=
  fun z => if h : 0 ≤ z ∧ z.toNat < l.length then some l[z.toNat] else none

theorem raListTape_neg (l : List Bool) {z : ℤ} (hz : z < 0) : raListTape l z = none := by
  unfold raListTape; rw [dite_eq_right (by omega)]

theorem raListTape_of_lt (l : List Bool) {j : ℕ} (hj : j < l.length) :
    raListTape l (j : ℤ) = some l[j] := by
  unfold raListTape; rw [dite_eq_left ⟨Int.natCast_nonneg j, by simpa using hj⟩]; rfl

theorem raListTape_of_ge (l : List Bool) {j : ℕ} (hj : l.length ≤ j) :
    raListTape l (j : ℤ) = none := by
  unfold raListTape; rw [dite_eq_right (by omega)]

theorem raListTape_update_bit (l : List Bool) {j : ℕ} (hj : j < l.length) (b : Bool) :
    Function.update (raListTape l) (j : ℤ) (some b) = raListTape (l.set j b) := by
  funext z
  by_cases hz : z = (j : ℤ)
  · subst hz
    rw [Function.update_self, raListTape_of_lt (l.set j b) (by simpa using hj),
      List.getElem_set_self]
  · rw [Function.update_of_ne hz]
    unfold raListTape
    by_cases h1 : 0 ≤ z ∧ z.toNat < l.length
    · have h2 : 0 ≤ z ∧ z.toNat < (l.set j b).length := by simpa using h1
      rw [dite_eq_left h1, dite_eq_left h2, List.getElem_set_ne (by omega)]
    · have h2 : ¬(0 ≤ z ∧ z.toNat < (l.set j b).length) := by simpa using h1
      rw [dite_eq_right h1, dite_eq_right h2]

theorem raListTape_append (l : List Bool) (b : Bool) :
    Function.update (raListTape l) (l.length : ℤ) (some b) = raListTape (l ++ [b]) := by
  funext z
  by_cases hz : z = (l.length : ℤ)
  · subst hz
    rw [Function.update_self, raListTape_of_lt (l ++ [b]) (by simp)]
    simp
  · rw [Function.update_of_ne hz]
    unfold raListTape
    by_cases h1 : 0 ≤ z ∧ z.toNat < l.length
    · have h2 : 0 ≤ z ∧ z.toNat < (l ++ [b]).length := by simp; omega
      rw [dite_eq_left h1, dite_eq_left h2, List.getElem_append_left h1.2]
    · have h2 : ¬(0 ≤ z ∧ z.toNat < (l ++ [b]).length) := by simp; omega
      rw [dite_eq_right h1, dite_eq_right h2]

theorem raListTape_erase_last (l : List Bool) (b : Bool) :
    Function.update (raListTape (l ++ [b])) (l.length : ℤ) none = raListTape l := by
  funext z
  by_cases hz : z = (l.length : ℤ)
  · subst hz
    rw [Function.update_self, raListTape_of_ge l le_rfl]
  · rw [Function.update_of_ne hz]
    unfold raListTape
    by_cases h1 : 0 ≤ z ∧ z.toNat < l.length
    · have h2 : 0 ≤ z ∧ z.toNat < (l ++ [b]).length := by simp; omega
      rw [dite_eq_left h2, dite_eq_left h1, List.getElem_append_left h1.2]
    · have h2 : ¬(0 ≤ z ∧ z.toNat < (l ++ [b]).length) := by simp; omega
      rw [dite_eq_right h2, dite_eq_right h1]

theorem firstBlank_raListTape (l : List Bool) : firstBlank (raListTape l) = l.length := by
  unfold firstBlank
  have hex : ∃ i : ℕ, raListTape l (i : ℤ) = none := ⟨l.length, raListTape_of_ge l le_rfl⟩
  rw [dite_eq_left hex]
  refine le_antisymm (Nat.find_min' hex (raListTape_of_ge l le_rfl)) ?_
  by_contra hlt
  push Not at hlt
  have hspec := Nat.find_spec hex
  rw [raListTape_of_lt l hlt] at hspec
  simp at hspec

/-- Unsigned integer value of a little-endian bit list. -/
@[expose] def bitsVal (l : List Bool) : ℕ :=
  ∑ j ∈ range l.length, (if h : j < l.length then l[j].toNat else 0) * 2 ^ j

theorem indexAddr_raListTape (l : List Bool) : indexAddr (raListTape l) = bitsVal l := by
  unfold indexAddr bitsVal
  rw [firstBlank_raListTape]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hlt : j < l.length := Finset.mem_range.mp hj
  rw [raListTape_of_lt l hlt, dite_eq_left hlt]
  rfl

theorem bitsVal_nil : bitsVal [] = 0 := by simp [bitsVal]

theorem bitsVal_cons (b : Bool) (l : List Bool) :
    bitsVal (b :: l) = b.toNat + 2 * bitsVal l := by
  unfold bitsVal
  have h1 : ∑ j ∈ range (b :: l).length,
      (if h : j < (b :: l).length then (b :: l)[j].toNat else 0) * 2 ^ j =
      ∑ j ∈ range (l.length + 1),
        (if h : j < (b :: l).length then (b :: l)[j].toNat else 0) * 2 ^ j := rfl
  rw [h1, Finset.sum_range_succ']
  simp only [List.length_cons, Nat.zero_lt_succ, dite_eq_left, List.getElem_cons_zero, pow_zero,
    mul_one, Finset.mul_sum]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hlt : j < l.length := Finset.mem_range.mp hj
  rw [dite_eq_left (Nat.succ_lt_succ hlt), dite_eq_left hlt, List.getElem_cons_succ, pow_succ']
  ring

theorem bitsVal_bits (n : ℕ) : bitsVal n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [bitsVal_nil]
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h, bitsVal_cons, ih]
    cases b <;> simp [Nat.bit, Nat.add_comm]

theorem bitsVal_append (u v : List Bool) :
    bitsVal (u ++ v) = bitsVal u + 2 ^ u.length * bitsVal v := by
  induction u with
  | nil => simp [bitsVal_nil]
  | cons b u ih =>
    rw [List.cons_append, bitsVal_cons, bitsVal_cons, List.length_cons, pow_succ', ih]
    ring

theorem bitsVal_replicate_false (k : ℕ) : bitsVal (List.replicate k false) = 0 := by
  induction k with
  | zero => exact bitsVal_nil
  | succ k ih => rw [List.replicate_succ, bitsVal_cons, ih]; simp

theorem bitsVal_two_pow (e : ℕ) : bitsVal (List.replicate e false ++ [true]) = 2 ^ e := by
  rw [bitsVal_append, bitsVal_replicate_false, List.length_replicate, zero_add,
    bitsVal_cons, bitsVal_nil]
  simp

private theorem bitsVal_raStripTrailingZeros (l : List Bool) :
    bitsVal (raStripTrailingZeros l) = bitsVal l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [raStripTrailingZeros_cons, bitsVal_cons]
    by_cases h : raStripTrailingZeros l = [] ∧ b = false
    · rw [ite_eq_left h, bitsVal_nil, ← ih, h.1, h.2, bitsVal_nil]
      simp
    · rw [ite_eq_right h, bitsVal_cons, ih]

private theorem raStripTrailingZeros_eq_bits (l : List Bool) :
    raStripTrailingZeros l = (bitsVal l).bits := by
  rw [← bitsVal_raStripTrailingZeros]
  have hnoTrail : (raStripTrailingZeros l).getLast? ≠ some false := by
    unfold raStripTrailingZeros
    rw [List.getLast?_reverse]
    cases h : raDropLeadingFalse l.reverse with
    | nil => simp
    | cons b bs =>
      have hb : b = true := by
        have haux : ∀ u : List Bool, ∀ b bs, raDropLeadingFalse u = b :: bs → b = true := by
          intro u
          induction u with
          | nil => intro _ _ h; simp [raDropLeadingFalse] at h
          | cons x xs ihu =>
            intro b bs h
            cases x with
            | false => exact ihu b bs h
            | true => simp only [raDropLeadingFalse, List.cons.injEq] at h; exact h.1.symm
        exact haux l.reverse b bs h
      simp [hb]
  -- Any bit list without trailing `false` equals `(bitsVal u).bits`.
  have hcanon : ∀ u : List Bool, u.getLast? ≠ some false → u = (bitsVal u).bits := by
    intro u
    induction u with
    | nil => intro _; simp [bitsVal_nil]
    | cons b u ih =>
      intro hlast
      rw [bitsVal_cons]
      cases u with
      | nil =>
        cases b
        · simp at hlast
        · simp [bitsVal_nil]
      | cons b' u' =>
        have hlast' : (b' :: u').getLast? ≠ some false := by
          simpa using hlast
        have ih' := ih hlast'
        have hpos : 0 < bitsVal (b' :: u') := by
          by_contra h0
          have hv0 : bitsVal (b' :: u') = 0 := by omega
          rw [hv0] at ih'
          simp at ih'
        cases b with
        | false =>
          rw [Bool.toNat_false, zero_add, Nat.bit0_bits _ hpos.ne', ← ih']
        | true =>
          rw [Bool.toNat_true, add_comm, Nat.bit1_bits, ← ih']
  exact hcanon (raStripTrailingZeros l) hnoTrail

/-! ### Sequential Composition and Step Helpers for `RandomAccessTM` -/

/-- Lift a `RACfg` along a state-embedding function. -/
@[expose] def RACfg.mapState {k : ℕ} {S₁ S₂ : Type*} (f : S₁ → S₂) (cfg : RACfg k S₁) :
    RACfg k S₂ where
  state := cfg.state.map f
  accepted := cfg.accepted
  tapes := cfg.tapes
  heads := cfg.heads

/-- Sequential composition of two random-access Turing machines on the same `k + 1` tapes:
runs `M₁` until it halts; if `M₁` accepts, transfers control to `M₂.q₀` preserving all tapes and
heads; if `M₁` rejects, halts immediately with `accepted = false`. -/
@[expose] def RandomAccessTM.seq {k : ℕ} {S₁ S₂ : Type*}
    (M₁ : RandomAccessTM k S₁) (M₂ : RandomAccessTM k S₂) : RandomAccessTM k (S₁ ⊕ S₂) where
  q₀ := .inl M₁.q₀
  tr q inp ws :=
    match q with
    | .inl q₁ =>
      let act := M₁.tr q₁ inp ws
      match act.nextState with
      | some q₁' => ⟨some (.inl q₁'), false, act.tapeOps⟩
      | none =>
        if act.accept then ⟨some (.inr M₂.q₀), false, act.tapeOps⟩
        else ⟨none, false, act.tapeOps⟩
    | .inr q₂ =>
      let act := M₂.tr q₂ inp ws
      ⟨act.nextState.map Sum.inr, act.accept, act.tapeOps⟩

private lemma seq_step_inr {k : ℕ} {S₁ S₂ : Type*}
    (M₁ : RandomAccessTM k S₁) (M₂ : RandomAccessTM k S₂)
    (w : List Bool) (cfg : RACfg k S₂) :
    (M₁.seq M₂).step w (cfg.mapState .inr) = (M₂.step w cfg).mapState .inr := by
  cases h : cfg.state with
  | none =>
    simp [RandomAccessTM.step, RACfg.mapState, h]
  | some q₂ =>
    simp only [RandomAccessTM.step, RandomAccessTM.seq, RACfg.mapState, h, Option.map_some]
    cases (M₂.tr q₂ (w[indexAddr (cfg.tapes 0)]?)
      (fun r => cfg.tapes r (cfg.heads r))).nextState <;> simp

private lemma seq_runFrom_inr {k : ℕ} {S₁ S₂ : Type*}
    (M₁ : RandomAccessTM k S₁) (M₂ : RandomAccessTM k S₂)
    (w : List Bool) (cfg : RACfg k S₂) (t : ℕ) :
    (M₁.seq M₂).runFrom w (cfg.mapState .inr) t = (M₂.runFrom w cfg t).mapState .inr := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [RandomAccessTM.runFrom, Function.iterate_succ_apply', ← RandomAccessTM.runFrom, ih,
      seq_step_inr]
    conv_rhs => rw [RandomAccessTM.runFrom, Function.iterate_succ_apply', ← RandomAccessTM.runFrom]

private lemma seq_step_inl {k : ℕ} {S₁ S₂ : Type*}
    (M₁ : RandomAccessTM k S₁) (M₂ : RandomAccessTM k S₂)
    (w : List Bool) (cfg : RACfg k S₁) (q₁ : S₁) (hq : cfg.state = some q₁) :
    let cfg' := M₁.step w cfg
    (M₁.seq M₂).step w (cfg.mapState .inl) =
      match cfg'.state with
      | some _ => cfg'.mapState .inl
      | none =>
        if cfg'.accepted then ⟨some (.inr M₂.q₀), false, cfg'.tapes, cfg'.heads⟩
        else ⟨none, false, cfg'.tapes, cfg'.heads⟩ := by
  simp only [RandomAccessTM.step, RandomAccessTM.seq, RACfg.mapState, hq, Option.map_some]
  cases (M₁.tr q₁ (w[indexAddr (cfg.tapes 0)]?)
      (fun r => cfg.tapes r (cfg.heads r))).nextState with
  | some q₁' => simp
  | none =>
    cases (M₁.tr q₁ (w[indexAddr (cfg.tapes 0)]?)
      (fun r => cfg.tapes r (cfg.heads r))).accept <;> simp

private lemma seq_runFrom_inl_before_halt {k : ℕ} {S₁ S₂ : Type*}
    (M₁ : RandomAccessTM k S₁) (M₂ : RandomAccessTM k S₂)
    (w : List Bool) (cfg : RACfg k S₁) (t : ℕ)
    (hinit : cfg.state ≠ none)
    (hnh : ∀ u < t, (M₁.runFrom w cfg u).state ≠ none) :
    let c := M₁.runFrom w cfg t
    (M₁.seq M₂).runFrom w (cfg.mapState .inl) t =
      match c.state with
      | some _ => c.mapState .inl
      | none =>
        if c.accepted then ⟨some (.inr M₂.q₀), false, c.tapes, c.heads⟩
        else ⟨none, false, c.tapes, c.heads⟩ := by
  induction t with
  | zero =>
    dsimp only [RandomAccessTM.runFrom, Function.iterate_zero, id_eq]
    cases h0 : cfg.state with
    | some q => simp [RACfg.mapState, h0]
    | none => exact absurd h0 hinit
  | succ t ih =>
    have ht_nh : (M₁.runFrom w cfg t).state ≠ none := hnh t (Nat.lt_succ_self t)
    cases hq : (M₁.runFrom w cfg t).state with
    | none => exact absurd hq ht_nh
    | some q₁ =>
      have hprev := ih (fun u hu => hnh u (Nat.lt_trans hu (Nat.lt_succ_self t)))
      dsimp only at hprev
      rw [hq] at hprev
      have hsucc : M₁.runFrom w cfg (t + 1) = M₁.step w (M₁.runFrom w cfg t) := by
        rw [RandomAccessTM.runFrom, Function.iterate_succ_apply', ← RandomAccessTM.runFrom]
      dsimp only
      rw [RandomAccessTM.runFrom, Function.iterate_succ_apply', ← RandomAccessTM.runFrom,
        hprev, seq_step_inl M₁ M₂ w (M₁.runFrom w cfg t) q₁ hq, hsucc]

/-- Specification of sequential composition `M₁.seq M₂`: if `M₁` halts within `T₁` steps from
`cfg₁` (with `cfg₁.state ≠ none`), then within `T₁ + T₂` steps `M₁.seq M₂` either halts rejecting
(when `M₁` rejects) or runs `M₂` for `T₂` steps from `M₁`'s halting tapes/heads (when `M₁` accepts
and `M₂` halts within `T₂` steps). -/
theorem RandomAccessTM.seq_spec {k : ℕ} {S₁ S₂ : Type*}
    (M₁ : RandomAccessTM k S₁) (M₂ : RandomAccessTM k S₂)
    (w : List Bool) (cfg₁ : RACfg k S₁) (T₁ T₂ : ℕ)
    (hinit : cfg₁.state ≠ none)
    (h₁ : (M₁.runFrom w cfg₁ T₁).state = none) :
    let end₁ := M₁.runFrom w cfg₁ T₁
    (end₁.accepted = false →
      (M₁.seq M₂).runFrom w (cfg₁.mapState .inl) (T₁ + T₂) =
        ⟨none, false, end₁.tapes, end₁.heads⟩) ∧
    (end₁.accepted = true →
      (M₂.runFrom w ⟨some M₂.q₀, false, end₁.tapes, end₁.heads⟩ T₂).state = none →
      (M₁.seq M₂).runFrom w (cfg₁.mapState .inl) (T₁ + T₂) =
        (M₂.runFrom w ⟨some M₂.q₀, false, end₁.tapes, end₁.heads⟩ T₂).mapState .inr) := by
  classical
  have hex : ∃ u, (M₁.runFrom w cfg₁ u).state = none := ⟨T₁, h₁⟩
  set t₁ := Nat.find hex
  have ht₁_le : t₁ ≤ T₁ := Nat.find_min' hex h₁
  have ht₁_halt : (M₁.runFrom w cfg₁ t₁).state = none := Nat.find_spec hex
  have ht₁_nh : ∀ u < t₁, (M₁.runFrom w cfg₁ u).state ≠ none := fun u hu => Nat.find_min hex hu
  have hend_eq : M₁.runFrom w cfg₁ T₁ = M₁.runFrom w cfg₁ t₁ :=
    M₁.runFrom_mono_of_halted w cfg₁ ht₁_le ht₁_halt
  have hseq_t1 := seq_runFrom_inl_before_halt M₁ M₂ w cfg₁ t₁ hinit ht₁_nh
  dsimp only at hseq_t1
  rw [ht₁_halt] at hseq_t1
  dsimp only
  constructor
  · intro hfalse
    have hacc1 : (M₁.runFrom w cfg₁ t₁).accepted = false := by rw [← hend_eq]; exact hfalse
    rw [hacc1] at hseq_t1
    dsimp only at hseq_t1
    have hhalt_seq : ((M₁.seq M₂).runFrom w (cfg₁.mapState .inl) t₁).state = none := by
      rw [hseq_t1]; rfl
    rw [(M₁.seq M₂).runFrom_mono_of_halted w (cfg₁.mapState .inl) (by omega) hhalt_seq,
      hseq_t1, ← hend_eq]
    rfl
  · intro htrue h₂
    have hacc1 : (M₁.runFrom w cfg₁ t₁).accepted = true := by rw [← hend_eq]; exact htrue
    rw [hacc1, ← hend_eq] at hseq_t1
    dsimp only at hseq_t1
    let cfg₂ : RACfg k S₂ := ⟨some M₂.q₀, false, (M₁.runFrom w cfg₁ T₁).tapes,
      (M₁.runFrom w cfg₁ T₁).heads⟩
    have hmid : (M₁.seq M₂).runFrom w (cfg₁.mapState .inl) (t₁ + T₂) =
        (M₂.runFrom w cfg₂ T₂).mapState .inr := by
      rw [RandomAccessTM.runFrom_add, hseq_t1]
      exact seq_runFrom_inr M₁ M₂ w cfg₂ T₂
    have hhalt_mid : ((M₁.seq M₂).runFrom w (cfg₁.mapState .inl) (t₁ + T₂)).state = none := by
      rw [hmid]; simp [RACfg.mapState, cfg₂, h₂]
    rw [(M₁.seq M₂).runFrom_mono_of_halted w (cfg₁.mapState .inl) (by omega) hhalt_mid, hmid]

/-- Tape-operation tuple modifying a single tape `r` and leaving all others unchanged. -/
@[expose] def singleOp {k : ℕ} (r : Fin (k + 1)) (op : Option (Option Bool) × SignType) :
    Fin (k + 1) → Option (Option Bool) × SignType :=
  Function.update (fun _ => (none, 0)) r op

/-- Tape-operation tuple modifying two tapes `r₁`, `r₂`. -/
@[expose] def twoOps {k : ℕ} (r₁ : Fin (k + 1)) (op₁ : Option (Option Bool) × SignType)
    (r₂ : Fin (k + 1)) (op₂ : Option (Option Bool) × SignType) :
    Fin (k + 1) → Option (Option Bool) × SignType :=
  Function.update (singleOp r₁ op₁) r₂ op₂

/-- Tape-operation tuple modifying three tapes `r₁`, `r₂`, `r₃`. -/
@[expose] def threeOps {k : ℕ} (r₁ : Fin (k + 1)) (op₁ : Option (Option Bool) × SignType)
    (r₂ : Fin (k + 1)) (op₂ : Option (Option Bool) × SignType)
    (r₃ : Fin (k + 1)) (op₃ : Option (Option Bool) × SignType) :
    Fin (k + 1) → Option (Option Bool) × SignType :=
  Function.update (twoOps r₁ op₁ r₂ op₂) r₃ op₃

theorem raStep_eq {k : ℕ} {State : Type*} {M : RandomAccessTM k State}
    {w : List Bool} {q : State} {acc : Bool} {tapes tapes' : Fin (k + 1) → ℤ → Option Bool}
    {heads heads' : Fin (k + 1) → ℤ} {act : RAAction k State}
    {st' : Option State} {acc' : Bool}
    (hact : M.tr q (w[indexAddr (tapes 0)]?) (fun r => tapes r (heads r)) = act)
    (hst : act.nextState = st')
    (hacc : (if act.nextState.isNone then act.accept else false) = acc')
    (ht : ∀ r, (match (act.tapeOps r).1 with
      | none => tapes r
      | some s => Function.update (tapes r) (heads r) s) = tapes' r)
    (hh : ∀ r, heads r + ((act.tapeOps r).2.cast : ℤ) = heads' r) :
    M.step w ⟨some q, acc, tapes, heads⟩ = ⟨st', acc', tapes', heads'⟩ := by
  simp only [RandomAccessTM.step, hact]
  exact RACfg.ext hst hacc (funext ht) (funext hh)

theorem raRunFrom_one {k : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (w : List Bool) (cfg : RACfg k State) : M.runFrom w cfg 1 = M.step w cfg := by
  rw [RandomAccessTM.runFrom, Function.iterate_one]

theorem raRunFrom_add_one_add {k : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (w : List Bool) (cfg : RACfg k State) (t₁ t₂ : ℕ) :
    M.runFrom w cfg (t₁ + 1 + t₂) = M.runFrom w (M.step w (M.runFrom w cfg t₁)) t₂ := by
  rw [M.runFrom_add w cfg (t₁ + 1) t₂, M.runFrom_add w cfg t₁ 1, raRunFrom_one]

/-! ### Mini-Machine 1: `O(log N)` Binary Search for Input Length `N = w.length` -/

/-- Control states for computing `N = w.length` in binary on Tape `1`. -/
inductive BinSearchState
  | initCheck | expProbe | expSet | bsSet | bsTest | copyInc (carry : Bool) | rew01
  deriving DecidableEq

instance instFiniteBinSearchState : Finite BinSearchState :=
  Finite.of_equiv (Fin 8)
    { toFun := fun i => match i.val with
        | 0 => .initCheck | 1 => .expProbe | 2 => .expSet | 3 => .bsSet
        | 4 => .bsTest | 5 => .copyInc false | 6 => .copyInc true | _ => .rew01
      invFun := fun s => match s with
        | .initCheck => ⟨0, by decide⟩ | .expProbe => ⟨1, by decide⟩
        | .expSet => ⟨2, by decide⟩ | .bsSet => ⟨3, by decide⟩
        | .bsTest => ⟨4, by decide⟩ | .copyInc false => ⟨5, by decide⟩
        | .copyInc true => ⟨6, by decide⟩ | .rew01 => ⟨7, by decide⟩
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun s => by cases s with | copyInc b => cases b <;> rfl | _ => rfl }

/-- Random-access Turing machine on `k + 2` tapes computing `w.length.bits` onto Tape `1` in
`≤ 6 * w.length.bits.length + 5` steps while leaving Tape `0` blank and all heads at `0`. -/
@[expose] def binSearchLenTM (k : ℕ) : RandomAccessTM (k + 1) BinSearchState where
  q₀ := .initCheck
  tr q inp ws :=
    let t0 : Fin (k + 2) := ⟨0, by omega⟩
    let t1 : Fin (k + 2) := ⟨1, by omega⟩
    let stay : Fin (k + 2) → Option (Option Bool) × SignType := fun _ => (none, 0)
    match q with
    | .initCheck =>
      match inp with
      | none => ⟨none, true, stay⟩
      | some _ => ⟨some .expProbe, false, singleOp t0 (some (some true), 0)⟩
    | .expProbe =>
      match inp with
      | some _ => ⟨some .expSet, false, singleOp t0 (some (some false), 1)⟩
      | none => ⟨some .bsSet, false, singleOp t0 (some none, -1)⟩
    | .expSet => ⟨some .expProbe, false, singleOp t0 (some (some true), 0)⟩
    | .bsSet =>
      match ws t0 with
      | some _ => ⟨some .bsTest, false, singleOp t0 (some (some true), 0)⟩
      | none => ⟨some (.copyInc true), false, singleOp t0 (none, 1)⟩
    | .bsTest =>
      match inp with
      | some _ => ⟨some .bsSet, false, singleOp t0 (none, -1)⟩
      | none => ⟨some .bsSet, false, singleOp t0 (some (some false), -1)⟩
    | .copyInc carry =>
      match ws t0 with
      | some b =>
        ⟨some (.copyInc (b && carry)), false,
          twoOps t0 (some none, 1) t1 (some (some (b ^^ carry)), 1)⟩
      | none =>
        if carry then
          ⟨some .rew01, false, twoOps t0 (none, -1) t1 (some (some true), -1)⟩
        else
          ⟨some .rew01, false, twoOps t0 (none, -1) t1 (none, -1)⟩
    | .rew01 =>
      match ws t1 with
      | some _ => ⟨some .rew01, false, twoOps t0 (none, -1) t1 (none, -1)⟩
      | none => ⟨none, true, twoOps t0 (none, 1) t1 (none, 1)⟩

/-- Tape storing `l[j .. l.length - 1]` at cells `j .. l.length - 1` (`none` elsewhere). -/
private def shiftedTape (l : List Bool) (j : ℕ) : ℤ → Option Bool :=
  fun z => if h : (j : ℤ) ≤ z ∧ z.toNat < l.length then some l[z.toNat] else none

private lemma shiftedTape_zero (l : List Bool) : shiftedTape l 0 = raListTape l := by
  funext z; simp [shiftedTape, raListTape]

private lemma shiftedTape_of_le (l : List Bool) {j : ℕ} (hj : l.length ≤ j) :
    shiftedTape l j = raListTape [] := by
  funext z
  simp only [shiftedTape, raListTape, List.length_nil, Nat.not_lt_zero, and_false, ↓reduceDIte]
  rw [dite_eq_right (by omega)]

private lemma shiftedTape_at (l : List Bool) {j : ℕ} (hj : j < l.length) :
    shiftedTape l j (j : ℤ) = some l[j] := by
  unfold shiftedTape
  rw [dite_eq_left ⟨le_rfl, by simpa using hj⟩]; rfl

private lemma shiftedTape_erase (l : List Bool) {j : ℕ} (_hj : j < l.length) :
    Function.update (shiftedTape l j) (j : ℤ) none = shiftedTape l (j + 1) := by
  funext z
  by_cases hz : z = (j : ℤ)
  · subst hz
    rw [Function.update_self]
    unfold shiftedTape; rw [dite_eq_right (by omega)]
  · rw [Function.update_of_ne hz]
    unfold shiftedTape
    by_cases h1 : (j : ℤ) ≤ z ∧ z.toNat < l.length
    · have h2 : ((j + 1 : ℕ) : ℤ) ≤ z ∧ z.toNat < l.length := by omega
      rw [dite_eq_left h1, dite_eq_left h2]
    · have h2 : ¬(((j + 1 : ℕ) : ℤ) ≤ z ∧ z.toNat < l.length) := by omega
      rw [dite_eq_right h1, dite_eq_right h2]

private def bsList (e m r : ℕ) : List Bool :=
  List.replicate r false ++ (List.range (e - r)).map (fun j => m.testBit (r + j))

private lemma length_bsList (e m r : ℕ) (hr : r ≤ e) : (bsList e m r).length = e := by
  simp [bsList]; omega

private lemma bitsVal_bsList (e m r : ℕ) (hr : r ≤ e) (hm : m < 2 ^ e) :
    bitsVal (bsList e m r) = (m / 2 ^ r) * 2 ^ r := by
  unfold bsList
  rw [bitsVal_append, bitsVal_replicate_false, zero_add, List.length_replicate, mul_comm]
  congr 1
  have hgen : ∀ d a, a < 2 ^ d →
      bitsVal ((List.range d).map (fun j => a.testBit j)) = a := by
    intro d
    induction d with
    | zero =>
      intro a ha
      simp only [pow_zero, Nat.lt_one_iff] at ha
      subst ha; simp [bitsVal_nil]
    | succ d ih =>
      intro a ha
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, bitsVal_cons]
      have hmap : ((List.range d).map (fun j => a.testBit (j + 1))) =
          (List.range d).map (fun j => (a / 2).testBit j) := by
        refine List.map_congr_left fun j _ => ?_
        rw [Nat.testBit_succ]
      change (a.testBit 0).toNat + 2 * bitsVal ((List.range d).map (fun j => a.testBit (j + 1))) = a
      rw [hmap, ih (a / 2) (by rw [pow_succ'] at ha; omega), Nat.testBit_zero]
      have := Nat.div_add_mod a 2
      have hmod : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
      rcases hmod with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega
  have hshift : ((List.range (e - r)).map (fun j => m.testBit (r + j))) =
      (List.range (e - r)).map (fun j => (m / 2 ^ r).testBit j) := by
    refine List.map_congr_left fun j _ => ?_
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← pow_add]
  rw [hshift]
  apply hgen (e - r) (m / 2 ^ r)
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r), ← pow_add, Nat.sub_add_cancel hr]
  exact hm

private lemma bsList_set_true (e m r : ℕ) (hr : r < e) :
    (bsList e m (r + 1)).set r true =
      List.replicate r false ++ [true] ++
        (List.range (e - (r + 1))).map (fun j => m.testBit (r + 1 + j)) := by
  refine List.ext_getElem (by simp [bsList]; omega) fun j hj1 hj2 => ?_
  by_cases hjr : j = r
  · subst hjr
    rw [List.getElem_set_self, List.getElem_append_left (by simp),
      List.getElem_append_right (by simp)]
    simp
  · rw [List.getElem_set_ne (Ne.symm hjr)]
    by_cases hlt : j < r
    · unfold bsList
      rw [List.getElem_append_left (by simp; omega), List.getElem_replicate,
        List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_replicate]
    · unfold bsList
      have hgt : r + 1 ≤ j := by omega
      rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
      simp only [List.length_replicate, List.length_append, List.length_singleton, List.getElem_map,
        List.getElem_range]

private lemma bsList_step_eq (e m r : ℕ) (hr : r < e) :
    (bsList e m (r + 1)).set r (m.testBit r) = bsList e m r := by
  unfold bsList
  refine List.ext_getElem (by simp; omega) fun j hj1 hj2 => ?_
  by_cases hjr : j = r
  · subst hjr
    rw [List.getElem_set_self, List.getElem_append_right (by simp)]
    simp
  · rw [List.getElem_set_ne (Ne.symm hjr)]
    by_cases hlt : j < r
    · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate,
        List.getElem_append_left (by simp; omega), List.getElem_replicate]
    · have hgt : r + 1 ≤ j := by omega
      rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
      simp only [List.length_replicate, List.getElem_map, List.getElem_range]
      congr 1; omega

private lemma bitsVal_set_bit {l : List Bool} {r : ℕ} (hr : r < l.length) (h0 : l[r] = false) :
    bitsVal (l.set r true) = bitsVal l + 2 ^ r := by
  unfold bitsVal
  have h1 : ∑ j ∈ range (l.set r true).length,
      (if h : j < (l.set r true).length then (l.set r true)[j].toNat else 0) * 2 ^ j =
      ∑ j ∈ range l.length,
        (if h : j < (l.set r true).length then (l.set r true)[j].toNat else 0) * 2 ^ j :=
    Finset.sum_congr (congrArg range List.length_set) fun _ _ => rfl
  rw [h1]
  have hmem : r ∈ range l.length := Finset.mem_range.mpr hr
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have hr' : r < (l.set r true).length := by simpa using hr
  simp only [hr, hr', ↓reduceDIte, List.getElem_set_self, Bool.toNat_true, one_mul, h0,
    Bool.toNat_false, zero_mul, zero_add]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hne : j ≠ r := (Finset.mem_erase.mp hj).1
  have hjlt : j < l.length := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
  have hjlt' : j < (l.set r true).length := by simpa using hjlt
  rw [dite_eq_left hjlt', dite_eq_left hjlt, List.getElem_set_ne (Ne.symm hne)]

private lemma bits_getElem (n j : ℕ) (h : j < n.bits.length) : n.bits[j] = n.testBit j := by
  induction n using Nat.binaryRec' generalizing j with
  | zero => simp at h
  | bit b m hm ih =>
    simp only [Nat.bits_append_bit m b hm] at h ⊢
    cases j with
    | zero => simp
    | succ j => simp [Nat.testBit_bit_succ, ih j (by simpa using h)]

private lemma testBit_pred_add_carry {N : ℕ} (hN : 0 < N) (j : ℕ) :
    ((N - 1).testBit j ^^ decide (2 ^ j ∣ N)) = N.testBit j ∧
    ((N - 1).testBit j && decide (2 ^ j ∣ N)) = decide (2 ^ (j + 1) ∣ N) := by
  by_cases hdvd : 2 ^ j ∣ N
  · rcases hdvd with ⟨q, hq⟩
    have hqpos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hp
      · simp at hq; omega
      · exact hp
    have hpred : (N - 1) / 2 ^ j = q - 1 := by
      have hp := Nat.two_pow_pos j
      have hq1 : 2 ^ j * q = 2 ^ j * (q - 1) + 2 ^ j := by
        rw [Nat.mul_sub_one]; have : 2 ^ j ≤ 2 ^ j * q := Nat.le_mul_of_pos_right _ hqpos; omega
      have h1 : N - 1 = 2 ^ j * (q - 1) + (2 ^ j - 1) := by omega
      rw [h1, Nat.mul_add_div hp, Nat.div_eq_of_lt (Nat.sub_lt hp Nat.one_pos), add_zero]
    have hdiv : N / 2 ^ j = q := by rw [hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos j)]
    have hbitN : N.testBit j = decide (q % 2 = 1) := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, Nat.land_comm, Nat.and_one_is_mod]
      rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
      · simp [h0]
      · simp [h1]
    have hbitP : (N - 1).testBit j = decide ((q - 1) % 2 = 1) := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hpred, Nat.land_comm, Nat.and_one_is_mod]
      rcases Nat.mod_two_eq_zero_or_one (q - 1) with h0 | h1
      · simp [h0]
      · simp [h1]
    have hdvd1 : (2 ^ (j + 1) ∣ N) ↔ q % 2 = 0 := by
      rw [hq, pow_succ, Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos j)]
      exact Nat.dvd_iff_mod_eq_zero
    rw [decide_eq_true ⟨q, hq⟩, hbitN, hbitP]
    have hqmod : q % 2 = 0 ∨ q % 2 = 1 := Nat.mod_two_eq_zero_or_one q
    rcases hqmod with h0 | h1
    · have hp1 : (q - 1) % 2 = 1 := by omega
      simp [h0, hp1, hdvd1]
    · have hp0 : (q - 1) % 2 = 0 := by omega
      simp [h1, hp0, hdvd1]
  · have hmod : 0 < N % 2 ^ j := Nat.pos_of_ne_zero (fun h => hdvd (Nat.dvd_of_mod_eq_zero h))
    have hpred : (N - 1) / 2 ^ j = N / 2 ^ j := by
      have hp := Nat.two_pow_pos j
      have hdm := Nat.div_add_mod N (2 ^ j)
      have h1 : N - 1 = 2 ^ j * (N / 2 ^ j) + (N % 2 ^ j - 1) := by omega
      have hlt : N % 2 ^ j - 1 < 2 ^ j := lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt N hp)
      rw [h1, Nat.mul_add_div hp, Nat.div_eq_of_lt hlt, add_zero]
    have hndvd : ¬(2 ^ (j + 1) ∣ N) := fun h =>
      hdvd ((Nat.pow_dvd_pow 2 (Nat.le_succ j)).trans h)
    rw [decide_eq_false hdvd, decide_eq_false hndvd]
    simp only [Bool.bne_false, Bool.and_false, and_true]
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hpred]

/-- `binSearchLenTM k` computes `w.length.bits` onto Tape `1` in `≤ 6 * w.length.bits.length + 5`
steps for every word `w : List Bool`, leaving Tape `0` blank and all other tapes and heads
unchanged. -/
theorem binSearchLenTM_spec (k : ℕ) (w : List Bool)
    (tapes : Fin (k + 2) → ℤ → Option Bool) (heads : Fin (k + 2) → ℤ)
    (ht0 : tapes ⟨0, by omega⟩ = raListTape []) (ht1 : tapes ⟨1, by omega⟩ = raListTape [])
    (hh0 : heads ⟨0, by omega⟩ = 0) (hh1 : heads ⟨1, by omega⟩ = 0) :
    (binSearchLenTM k).runFrom w ⟨some .initCheck, false, tapes, heads⟩
        (6 * w.length.bits.length + 5) =
      ⟨none, true, Function.update tapes ⟨1, by omega⟩ (raListTape w.length.bits), heads⟩ := by
  let t0 : Fin (k + 2) := 0
  let t1 : Fin (k + 2) := 1
  have ht01 : t0 ≠ t1 :=
    Fin.ne_of_val_ne (by simp [t0, t1, Nat.mod_eq_of_lt (show 1 < k + 2 by omega)])
  have h00 : (0 : Fin (k + 2)) = t0 := rfl
  change tapes t0 = raListTape [] at ht0
  change tapes t1 = raListTape [] at ht1
  change heads t0 = 0 at hh0
  change heads t1 = 0 at hh1
  change (binSearchLenTM k).runFrom w ⟨some .initCheck, false, tapes, heads⟩
      (6 * w.length.bits.length + 5) =
    ⟨none, true, Function.update tapes t1 (raListTape w.length.bits), heads⟩
  rcases Nat.eq_zero_or_pos w.length with hN0 | hNpos
  · -- Case `N = 0`: halts in 1 step.
    have hstep1 : (binSearchLenTM k).step w ⟨some .initCheck, false, tapes, heads⟩ =
        ⟨none, true, tapes, heads⟩ := by
      have hidx : indexAddr (tapes 0) = 0 := by rw [h00, ht0, indexAddr_raListTape, bitsVal_nil]
      have hget : w[indexAddr (tapes 0)]? = none := by rw [hidx, List.getElem?_eq_none (by omega)]
      exact raStep_eq (act := ⟨none, true, fun _ => (none, 0)⟩)
        (by simp [binSearchLenTM, hget]) rfl rfl (fun _ => rfl) (fun _ => by simp)
    have hhalt : ((binSearchLenTM k).runFrom w ⟨some .initCheck, false, tapes, heads⟩ 1).state =
        none := by rw [raRunFrom_one, hstep1]
    rw [(binSearchLenTM k).runFrom_mono_of_halted w _ (by omega) hhalt, raRunFrom_one, hstep1]
    have hupd : Function.update tapes t1 (raListTape w.length.bits) = tapes := by
      rw [hN0, Nat.zero_bits, ← ht1, Function.update_eq_self]
    rw [hupd]
  · -- Case `N ≥ 1`: set `e := ell (w.length - 1) ≤ ell w.length`.
    set N := w.length
    set e := (N - 1).bits.length
    have he_le : e ≤ N.bits.length := bits_length_mono (Nat.sub_le N 1)
    have hN_le_pow : N ≤ 2 ^ e := by
      have h1 : N - 1 < 2 ^ e := lt_two_pow_bits_length (N - 1)
      omega
    have hpow_lt : ∀ j < e, 2 ^ j < N := by
      intro j hj
      have hN2 : 1 ≤ N - 1 := by
        by_contra hlt
        have h0 : N - 1 = 0 := by omega
        have he0 : e = 0 := by simp [e, h0]
        omega
      have h1 : 2 ^ (e - 1) ≤ N - 1 := two_pow_bits_length_sub_one_le (by omega)
      have h2 : 2 ^ j ≤ 2 ^ (e - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    -- Step 1 (`initCheck`): write `true` at `t0[0]`.
    have hst_init : (binSearchLenTM k).step w ⟨some .initCheck, false, tapes, heads⟩ =
        ⟨some .expProbe, false, Function.update tapes t0 (raListTape [true]), heads⟩ := by
      have hidx : indexAddr (tapes 0) = 0 := by rw [h00, ht0, indexAddr_raListTape, bitsVal_nil]
      have hget : w[indexAddr (tapes 0)]? = some (w[0]'hNpos) := by
        rw [hidx, List.getElem?_eq_getElem hNpos]
      exact raStep_eq (act := ⟨some .expProbe, false, singleOp t0 (some (some true), 0)⟩)
        (by simp [binSearchLenTM, hget, t0]) rfl rfl
        (fun r => by
          by_cases hr : r = t0
          · subst hr
            simp only [singleOp, Function.update_self, ht0, hh0]
            simpa using raListTape_append [] true
          · simp [singleOp, Function.update_of_ne hr])
        (fun r => by by_cases hr : r = t0 <;> simp [singleOp, hr])
    -- Phase 1a: exponential probe for `j = 0 .. e`.
    have hexp : ∀ j ≤ e,
        (binSearchLenTM k).runFrom w
          ⟨some .expProbe, false, Function.update tapes t0 (raListTape [true]), heads⟩ (2 * j) =
          ⟨some .expProbe, false,
            Function.update tapes t0 (raListTape (List.replicate j false ++ [true])),
            Function.update heads t0 (j : ℤ)⟩ := by
      intro j hj
      induction j with
      | zero =>
        simp only [mul_zero, RandomAccessTM.runFrom, Function.iterate_zero, id_eq,
          List.replicate_zero, List.nil_append, Nat.cast_zero]
        rw [← hh0, Function.update_eq_self]
      | succ j ih =>
        have hprev := ih (by omega)
        set lj := List.replicate j false ++ [true]
        have hlj_len : lj.length = j + 1 := by simp [lj]
        have hjlt : j < lj.length := by omega
        have hpowj : 2 ^ j < N := hpow_lt j (by omega)
        have hst1 : (binSearchLenTM k).step w
            ⟨some .expProbe, false, Function.update tapes t0 (raListTape lj),
              Function.update heads t0 (j : ℤ)⟩ =
            ⟨some .expSet, false,
              Function.update tapes t0 (raListTape (List.replicate (j + 1) false)),
              Function.update heads t0 ((j + 1 : ℕ) : ℤ)⟩ := by
          have hget : w[indexAddr (raListTape lj)]? = some (w[2 ^ j]'hpowj) := by
            rw [indexAddr_raListTape, bitsVal_two_pow, List.getElem?_eq_getElem hpowj]
          have hset : lj.set j false = List.replicate (j + 1) false := by
            refine List.ext_getElem (by simp [lj]) fun i hi1 _ => ?_
            by_cases hij : i = j
            · subst hij; simp
            · rw [List.getElem_set_ne (Ne.symm hij), List.getElem_replicate]
              have hilt : i < j := by simp [lj] at hi1; omega
              dsimp only [lj]
              rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
          exact raStep_eq (act := ⟨some .expSet, false, singleOp t0 (some (some false), 1)⟩)
            (by simp [binSearchLenTM, t0, hget]) rfl rfl
            (fun r => by
              by_cases hr : r = t0
              · subst hr
                simp only [singleOp, Function.update_self]
                rw [raListTape_update_bit lj hjlt false, hset]
              · simp [singleOp, Function.update_of_ne hr])
            (fun r => by by_cases hr : r = t0 <;> simp [singleOp, hr])
        have hst2 : (binSearchLenTM k).step w
            ⟨some .expSet, false,
              Function.update tapes t0 (raListTape (List.replicate (j + 1) false)),
              Function.update heads t0 ((j + 1 : ℕ) : ℤ)⟩ =
            ⟨some .expProbe, false,
              Function.update tapes t0 (raListTape (List.replicate (j + 1) false ++ [true])),
              Function.update heads t0 ((j + 1 : ℕ) : ℤ)⟩ := by
          exact raStep_eq (act := ⟨some .expProbe, false, singleOp t0 (some (some true), 0)⟩)
            (by simp [binSearchLenTM, t0]) rfl rfl
            (fun r => by
              by_cases hr : r = t0
              · subst hr
                simp only [singleOp, Function.update_self]
                have hlen : ((j + 1 : ℕ) : ℤ) = ((List.replicate (j + 1) false).length : ℤ) := by
                  simp
                rw [hlen, raListTape_append]
              · simp [singleOp, Function.update_of_ne hr])
            (fun r => by by_cases hr : r = t0 <;> simp [singleOp, hr])
        rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, raRunFrom_add_one_add, hprev, hst1,
          raRunFrom_one, hst2]
    have hexp_done := hexp e le_rfl
    -- Step entering binary search: `w[2^e]? = none`.
    have hst_enter_bs : (binSearchLenTM k).step w
        ⟨some .expProbe, false,
          Function.update tapes t0 (raListTape (List.replicate e false ++ [true])),
          Function.update heads t0 (e : ℤ)⟩ =
        ⟨some .bsSet, false, Function.update tapes t0 (raListTape (bsList e (N - 1) e)),
          Function.update heads t0 ((e : ℤ) - 1)⟩ := by
      have hget : w[indexAddr (raListTape (List.replicate e false ++ [true]))]? = none := by
        rw [indexAddr_raListTape, bitsVal_two_pow, List.getElem?_eq_none hN_le_pow]
      have hbs_e : bsList e (N - 1) e = List.replicate e false := by simp [bsList]
      exact raStep_eq (act := ⟨some .bsSet, false, singleOp t0 (some none, -1)⟩)
        (by simp [binSearchLenTM, t0, hget]) rfl rfl
        (fun r => by
          by_cases hr : r = t0
          · subst hr
            simp only [singleOp, Function.update_self, hbs_e]
            have hlen : (e : ℤ) = ((List.replicate e false).length : ℤ) := by simp
            rw [hlen, raListTape_erase_last]
          · simp [singleOp, Function.update_of_ne hr])
        (fun r => by by_cases hr : r = t0 <;> simp [singleOp, hr]; omega)
    -- Phase 1b: binary search for `N - 1` (`2 * e` steps, `r` from `e` down to `0`).
    have hbs : ∀ r ≤ e,
        (binSearchLenTM k).runFrom w
          ⟨some .bsSet, false, Function.update tapes t0 (raListTape (bsList e (N - 1) r)),
            Function.update heads t0 ((r : ℤ) - 1)⟩ (2 * r) =
          ⟨some .bsSet, false, Function.update tapes t0 (raListTape (bsList e (N - 1) 0)),
            Function.update heads t0 (-1)⟩ := by
      intro r hr
      induction r with
      | zero => simp [RandomAccessTM.runFrom]
      | succ r ih =>
        have hrlt : r < e := by omega
        set lcur := bsList e (N - 1) (r + 1)
        have hlen : lcur.length = e := length_bsList e (N - 1) (r + 1) hr
        have hlt : r < lcur.length := by omega
        have hlcur_r : lcur[r]'hlt = false := by
          have h1 : (bsList e (N - 1) (r + 1))[r]'(by rw [length_bsList _ _ _ hr]; omega) =
              false := by
            unfold bsList
            rw [List.getElem_append_left (by simp), List.getElem_replicate]
          exact h1
        have hst1 : (binSearchLenTM k).step w
            ⟨some .bsSet, false, Function.update tapes t0 (raListTape lcur),
              Function.update heads t0 (((r + 1 : ℕ) : ℤ) - 1)⟩ =
            ⟨some .bsTest, false, Function.update tapes t0 (raListTape (lcur.set r true)),
              Function.update heads t0 (r : ℤ)⟩ := by
          have hpos_eq : ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) := by omega
          have hws : raListTape lcur (r : ℤ) = some false := by
            rw [raListTape_of_lt lcur hlt, hlcur_r]
          exact raStep_eq (act := ⟨some .bsTest, false, singleOp t0 (some (some true), 0)⟩)
            (by simp [binSearchLenTM, t0, hws]) rfl rfl
            (fun i => by
              by_cases hi : i = t0
              · subst hi
                simp only [singleOp, Function.update_self, hpos_eq]
                exact raListTape_update_bit lcur hlt true
              · simp [singleOp, Function.update_of_ne hi])
            (fun i => by by_cases hi : i = t0 <;> simp [singleOp, hi])
        have hval_test : bitsVal (lcur.set r true) =
            ((N - 1) / 2 ^ (r + 1)) * 2 ^ (r + 1) + 2 ^ r := by
          rw [bitsVal_set_bit hlt hlcur_r]
          dsimp only [lcur]
          rw [bitsVal_bsList e (N - 1) (r + 1) hr (by omega)]
        have htest_iff : bitsVal (lcur.set r true) < N ↔ (N - 1).testBit r = true := by
          rw [hval_test]
          have hdecomp : N - 1 = ((N - 1) / 2 ^ (r + 1)) * 2 ^ (r + 1) +
              ((N - 1).testBit r).toNat * 2 ^ r + (N - 1) % 2 ^ r := by
            have hd1 := Nat.div_add_mod (N - 1) (2 ^ r)
            have hd2 := Nat.div_add_mod ((N - 1) / 2 ^ r) 2
            have hd3 : (N - 1) / 2 ^ (r + 1) = (N - 1) / 2 ^ r / 2 := by
              rw [pow_succ, Nat.div_div_eq_div_mul]
            have h3 : ((N - 1).testBit r).toNat = ((N - 1) / 2 ^ r) % 2 := by
              rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.land_comm, Nat.and_one_is_mod]
              rcases Nat.mod_two_eq_zero_or_one ((N - 1) / 2 ^ r) with h0 | h1
              · simp [h0]
              · simp [h1]
            rw [h3, hd3, pow_succ]
            have hstep : 2 ^ r * ((N - 1) / 2 ^ r) =
                2 ^ r * (2 * ((N - 1) / 2 ^ r / 2) + ((N - 1) / 2 ^ r) % 2) := by rw [hd2]
            linarith
          have hrem : (N - 1) % 2 ^ r < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos r)
          cases hb : (N - 1).testBit r <;> simp [hb] at hdecomp ⊢ <;> omega
        have hst2 : (binSearchLenTM k).step w
            ⟨some .bsTest, false, Function.update tapes t0 (raListTape (lcur.set r true)),
              Function.update heads t0 (r : ℤ)⟩ =
            ⟨some .bsSet, false, Function.update tapes t0 (raListTape (bsList e (N - 1) r)),
              Function.update heads t0 ((r : ℤ) - 1)⟩ := by
          cases hb : (N - 1).testBit r with
          | true =>
            have hltN : bitsVal (lcur.set r true) < N := htest_iff.mpr hb
            have hget : w[indexAddr (raListTape (lcur.set r true))]? =
                some (w[bitsVal (lcur.set r true)]'hltN) := by
              rw [indexAddr_raListTape, List.getElem?_eq_getElem hltN]
            have hnext : lcur.set r true = bsList e (N - 1) r := by
              rw [← hb]; exact bsList_step_eq e (N - 1) r hrlt
            exact raStep_eq (act := ⟨some .bsSet, false, singleOp t0 (none, -1)⟩)
              (by simp [binSearchLenTM, t0, hget]) rfl rfl
              (fun i => by by_cases hi : i = t0 <;> simp [singleOp, hi, hnext])
              (fun i => by by_cases hi : i = t0 <;> simp [singleOp, hi]; omega)
          | false =>
            have hgeN : N ≤ bitsVal (lcur.set r true) := by
              by_contra hltN
              have := htest_iff.mp (by omega)
              rw [hb] at this; exact Bool.false_ne_true this
            have hget : w[indexAddr (raListTape (lcur.set r true))]? = none := by
              rw [indexAddr_raListTape, List.getElem?_eq_none hgeN]
            have hnext : (lcur.set r true).set r false = bsList e (N - 1) r := by
              rw [List.set_set, ← hb]; exact bsList_step_eq e (N - 1) r hrlt
            exact raStep_eq (act := ⟨some .bsSet, false, singleOp t0 (some (some false), -1)⟩)
              (by simp [binSearchLenTM, t0, hget]) rfl rfl
              (fun i => by
                by_cases hi : i = t0
                · subst hi
                  simp only [singleOp, Function.update_self]
                  rw [raListTape_update_bit (lcur.set r true) (by simpa using hlt) false, hnext]
                · simp [singleOp, Function.update_of_ne hi])
              (fun i => by by_cases hi : i = t0 <;> simp [singleOp, hi]; omega)
        rw [show 2 * (r + 1) = 1 + 1 + 2 * r by omega, raRunFrom_add_one_add, raRunFrom_one,
          hst1, hst2]
        exact ih (by omega)
    have hbs_done := hbs e le_rfl
    set L0 := bsList e (N - 1) 0
    have hL0_len : L0.length = e := length_bsList e (N - 1) 0 (Nat.zero_le e)
    have hL0_get : ∀ j (hj : j < e), L0[j]'(by omega) = (N - 1).testBit j := by
      intro j hj; simp [L0, bsList]
    -- Step entering `copyInc true`.
    have hst_enter_copy : (binSearchLenTM k).step w
        ⟨some .bsSet, false, Function.update tapes t0 (raListTape L0),
          Function.update heads t0 (-1)⟩ =
        ⟨some (.copyInc true), false, Function.update tapes t0 (shiftedTape L0 0), heads⟩ := by
      have hws : raListTape L0 (-1) = none := raListTape_neg L0 (by omega)
      exact raStep_eq (act := ⟨some (.copyInc true), false, singleOp t0 (none, 1)⟩)
        (by simp [binSearchLenTM, t0, hws]) rfl rfl
        (fun i => by by_cases hi : i = t0 <;> simp [singleOp, hi, shiftedTape_zero])
        (fun i => by by_cases hi : i = t0 <;> simp [singleOp, hi, hh0])
    -- Phase 1c: `copyInc` loop (`e` steps).
    have hmk0 : (⟨0, by omega⟩ : Fin (k + 2)) = t0 := rfl
    have hmk1 : (⟨1, by omega⟩ : Fin (k + 2)) = t1 := by
      ext; simp [t1, Nat.mod_eq_of_lt (show 1 < k + 2 by omega)]
    let nBitsPref (j : ℕ) : List Bool := (List.range j).map (fun r => N.testBit r)
    have hcopy : ∀ j ≤ e,
        (binSearchLenTM k).runFrom w
          ⟨some (.copyInc true), false, Function.update tapes t0 (shiftedTape L0 0), heads⟩ j =
          ⟨some (.copyInc (decide (2 ^ j ∣ N))), false,
            Function.update (Function.update tapes t0 (shiftedTape L0 j)) t1
              (raListTape (nBitsPref j)),
            Function.update (Function.update heads t0 (j : ℤ)) t1 (j : ℤ)⟩ := by
      intro j hj
      induction j with
      | zero =>
        simp only [RandomAccessTM.runFrom, Function.iterate_zero, id_eq, pow_zero, one_dvd,
          decide_true, nBitsPref, List.range_zero, List.map_nil, Nat.cast_zero]
        refine RACfg.ext rfl rfl ?_ ?_
        · funext i
          by_cases h1 : i = t1
          · subst h1; simp [ht1, ht01.symm]
          · simp [Function.update_of_ne h1]
        · funext i
          by_cases h1 : i = t1
          · subst h1; simp [hh1]
          · by_cases h0 : i = t0
            · subst h0; simp [hh0, ht01]
            · simp [h0, h1]
      | succ j ih =>
        have hprev := ih (by omega)
        have hjlt : j < L0.length := by omega
        obtain ⟨hxor, hand⟩ := testBit_pred_add_carry hNpos j
        have hst : (binSearchLenTM k).step w
            ⟨some (.copyInc (decide (2 ^ j ∣ N))), false,
              Function.update (Function.update tapes t0 (shiftedTape L0 j)) t1
                (raListTape (nBitsPref j)),
              Function.update (Function.update heads t0 (j : ℤ)) t1 (j : ℤ)⟩ =
            ⟨some (.copyInc (decide (2 ^ (j + 1) ∣ N))), false,
              Function.update (Function.update tapes t0 (shiftedTape L0 (j + 1))) t1
                (raListTape (nBitsPref (j + 1))),
              Function.update (Function.update heads t0 ((j + 1 : ℕ) : ℤ)) t1
                ((j + 1 : ℕ) : ℤ)⟩ := by
          have hws : shiftedTape L0 j (j : ℤ) = some ((N - 1).testBit j) := by
            rw [shiftedTape_at L0 hjlt, hL0_get j (by omega)]
          have hpref_succ : nBitsPref j ++ [N.testBit j] = nBitsPref (j + 1) := by
            simp [nBitsPref, List.range_succ]
          exact raStep_eq
            (act := ⟨some (.copyInc (decide (2 ^ (j + 1) ∣ N))), false,
              twoOps t0 (some none, 1) t1 (some (some (N.testBit j)), 1)⟩)
            (by
              simp only [binSearchLenTM, hmk0, hmk1, Function.update_of_ne ht01,
                Function.update_self, hws, hxor, hand]) rfl rfl
            (fun i => by
              by_cases h1 : i = t1
              · subst h1
                simp only [twoOps, Function.update_self]
                have hlen : (j : ℤ) = ((nBitsPref j).length : ℤ) := by simp [nBitsPref]
                rw [hlen, raListTape_append, hpref_succ]
              · by_cases h0 : i = t0
                · subst h0
                  simp only [twoOps, singleOp, Function.update_of_ne ht01, Function.update_self]
                  exact shiftedTape_erase L0 hjlt
                · simp [twoOps, singleOp, h0, h1])
            (fun i => by
              by_cases h1 : i = t1
              · subst h1; simp [twoOps]
              · by_cases h0 : i = t0
                · subst h0; simp [twoOps, singleOp, ht01]
                · simp [twoOps, singleOp, h0, h1])
        rw [RandomAccessTM.runFrom, Function.iterate_succ_apply', ← RandomAccessTM.runFrom,
          hprev, hst]
    have hcopy_done := hcopy e le_rfl
    -- Step finishing `copyInc` and entering `rew01` with `Tape 1 = N.bits`.
    have hsh_empty : shiftedTape L0 e = tapes t0 := by
      rw [shiftedTape_of_le L0 (by rw [hL0_len]), ht0]
    have hst_finish_copy : (binSearchLenTM k).step w
        ⟨some (.copyInc (decide (2 ^ e ∣ N))), false,
          Function.update (Function.update tapes t0 (shiftedTape L0 e)) t1
            (raListTape (nBitsPref e)),
          Function.update (Function.update heads t0 (e : ℤ)) t1 (e : ℤ)⟩ =
        ⟨some .rew01, false, Function.update tapes t1 (raListTape N.bits),
          Function.update (Function.update heads t0 ((e : ℤ) - 1)) t1 ((e : ℤ) - 1)⟩ := by
      have hws0 : shiftedTape L0 e (e : ℤ) = none := by
        rw [hsh_empty, ht0]; rfl
      by_cases hdvd : 2 ^ e ∣ N
      · have hNeq : N = 2 ^ e := le_antisymm hN_le_pow (Nat.le_of_dvd hNpos hdvd)
        have hbits_pow : nBitsPref e ++ [true] = N.bits := by
          dsimp only [nBitsPref]
          rw [hNeq]
          have hrep : (List.range e).map (fun r => (2 ^ e).testBit r) =
              List.replicate e false := by
            refine List.ext_getElem (by simp) fun j hj1 _ => ?_
            simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
            exact Nat.testBit_two_pow_of_ne (by simp at hj1; omega)
          rw [hrep]
          clear hrep hNeq hdvd hws0 hsh_empty
          generalize e = m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [pow_succ', Nat.bit0_bits _ (Nat.two_pow_pos m).ne', List.replicate_succ,
              List.cons_append, ih]
        exact raStep_eq
          (act := ⟨some .rew01, false, twoOps t0 (none, -1) t1 (some (some true), -1)⟩)
          (by
            simp only [binSearchLenTM, hmk0, hmk1, Function.update_of_ne ht01,
              Function.update_self, hws0, decide_eq_true hdvd, ↓reduceIte]) rfl rfl
          (fun i => by
            by_cases h1 : i = t1
            · subst h1
              simp only [twoOps, Function.update_self]
              have hlen : (e : ℤ) = ((nBitsPref e).length : ℤ) := by simp [nBitsPref]
              rw [hlen, raListTape_append, hbits_pow]
            · by_cases h0 : i = t0
              · subst h0
                simp only [twoOps, singleOp, Function.update_of_ne ht01, Function.update_self,
                  hsh_empty]
              · simp [twoOps, singleOp, h0, h1])
          (fun i => by
            by_cases h1 : i = t1
            · subst h1; simp [twoOps]; omega
            · by_cases h0 : i = t0
              · subst h0; simp [twoOps, singleOp, ht01]; omega
              · simp [twoOps, singleOp, h0, h1])
      · have hNlt : N < 2 ^ e := by
          rcases lt_or_eq_of_le hN_le_pow with h | h
          · exact h
          · exact absurd (h ▸ dvd_refl _) hdvd
        have hell_eq : N.bits.length = e := by
          have hge : 2 ^ (e - 1) < N := hpow_lt (e - 1) (by
            by_contra hle
            have he0 : e = 0 := by omega
            simp [he0] at hNlt; omega)
          have h1 : e ≤ N.bits.length := by
            by_contra hlt
            have hle1 : N.bits.length ≤ e - 1 := by omega
            have h2 := lt_two_pow_bits_length N
            have h3 : 2 ^ N.bits.length ≤ 2 ^ (e - 1) := Nat.pow_le_pow_right (by decide) hle1
            omega
          exact le_antisymm (by
            have : N.bits.length ≤ e := by
              by_contra hgt
              have hle1 : e ≤ N.bits.length - 1 := by omega
              have h2 : 2 ^ (N.bits.length - 1) ≤ N := two_pow_bits_length_sub_one_le hNpos
              have h3 : 2 ^ e ≤ 2 ^ (N.bits.length - 1) := Nat.pow_le_pow_right (by decide) hle1
              omega
            exact this) h1
        have hbits_eq : nBitsPref e = N.bits := by
          refine List.ext_getElem (by simp [nBitsPref, hell_eq])
            fun j hj1 hj2 => ?_
          simp only [nBitsPref, List.getElem_map, List.getElem_range]
          exact (bits_getElem N j hj2).symm
        exact raStep_eq
          (act := ⟨some .rew01, false, twoOps t0 (none, -1) t1 (none, -1)⟩)
          (by
            simp only [binSearchLenTM, hmk0, hmk1, Function.update_of_ne ht01,
              Function.update_self, hws0, decide_eq_false hdvd, Bool.false_eq_true, ↓reduceIte])
          rfl rfl
          (fun i => by
            by_cases h1 : i = t1
            · subst h1; simp [twoOps, hbits_eq]
            · by_cases h0 : i = t0
              · subst h0
                simp [twoOps, singleOp, ht01, hsh_empty]
              · simp [twoOps, singleOp, h0, h1])
          (fun i => by
            by_cases h1 : i = t1
            · subst h1; simp [twoOps]; omega
            · by_cases h0 : i = t0
              · subst h0; simp [twoOps, singleOp, ht01]; omega
              · simp [twoOps, singleOp, h0, h1])
    -- Phase 1d: `rew01` rewinds both `t0` and `t1` from `e - 1` to `0` (`e + 1` steps).
    have hrew : ∀ pos ≤ N.bits.length,
        (binSearchLenTM k).runFrom w
          ⟨some .rew01, false, Function.update tapes t1 (raListTape N.bits),
            Function.update (Function.update heads t0 ((pos : ℤ) - 1)) t1 ((pos : ℤ) - 1)⟩
          (pos + 1) =
          ⟨none, true, Function.update tapes t1 (raListTape N.bits), heads⟩ := by
      intro pos hpos
      induction pos with
      | zero =>
        have hst : (binSearchLenTM k).step w
            ⟨some .rew01, false, Function.update tapes t1 (raListTape N.bits),
              Function.update (Function.update heads t0 (-1)) t1 (-1)⟩ =
            ⟨none, true, Function.update tapes t1 (raListTape N.bits), heads⟩ := by
          have hws : raListTape N.bits (-1) = none := raListTape_neg _ (by omega)
          exact raStep_eq (act := ⟨none, true, twoOps t0 (none, 1) t1 (none, 1)⟩)
            (by simp [binSearchLenTM, t0, t1, hws]) rfl rfl
            (fun i => by
              by_cases h1 : i = t1
              · subst h1; simp [twoOps]
              · by_cases h0 : i = t0
                · subst h0; simp [twoOps, singleOp, ht01]
                · simp [twoOps, singleOp, h0, h1])
            (fun i => by
              by_cases h1 : i = t1
              · subst h1; simp [twoOps, hh1]
              · by_cases h0 : i = t0
                · subst h0; simp [twoOps, singleOp, ht01, hh0]
                · simp [twoOps, singleOp, h0, h1])
        simpa [raRunFrom_one] using hst
      | succ pos ih =>
        have hlt : pos < N.bits.length := by omega
        have hst : (binSearchLenTM k).step w
            ⟨some .rew01, false, Function.update tapes t1 (raListTape N.bits),
              Function.update (Function.update heads t0 (((pos + 1 : ℕ) : ℤ) - 1)) t1
                (((pos + 1 : ℕ) : ℤ) - 1)⟩ =
            ⟨some .rew01, false, Function.update tapes t1 (raListTape N.bits),
              Function.update (Function.update heads t0 ((pos : ℤ) - 1)) t1 ((pos : ℤ) - 1)⟩ := by
          have hpos_eq : ((pos + 1 : ℕ) : ℤ) - 1 = (pos : ℤ) := by omega
          have hws : raListTape N.bits (pos : ℤ) = some N.bits[pos] := raListTape_of_lt _ hlt
          exact raStep_eq (act := ⟨some .rew01, false, twoOps t0 (none, -1) t1 (none, -1)⟩)
            (by simp [binSearchLenTM, t0, t1, hws]) rfl rfl
            (fun i => by
              by_cases h1 : i = t1
              · subst h1; simp [twoOps]
              · by_cases h0 : i = t0
                · subst h0; simp [twoOps, singleOp, ht01]
                · simp [twoOps, singleOp, h0, h1])
            (fun i => by
              by_cases h1 : i = t1
              · subst h1; simp [twoOps]; omega
              · by_cases h0 : i = t0
                · subst h0; simp [twoOps, singleOp, ht01]; omega
                · simp [twoOps, singleOp, h0, h1])
        rw [show pos + 1 + 1 = 1 + (pos + 1) by omega, RandomAccessTM.runFrom_add,
          raRunFrom_one, hst]
        exact ih (by omega)
    have he_le_bits : e ≤ N.bits.length := he_le
    have hrew_done := hrew e he_le_bits
    -- Assemble all 6*e + 5 steps and lift to `6 * N.bits.length + 5`.
    set T_act := 1 + 2 * e + 1 + 2 * e + 1 + e + 1 + (e + 1)
    have hfull : (binSearchLenTM k).runFrom w ⟨some .initCheck, false, tapes, heads⟩ T_act =
        ⟨none, true, Function.update tapes t1 (raListTape N.bits), heads⟩ := by
      dsimp only [T_act]
      rw [(binSearchLenTM k).runFrom_add w _ (1 + 2 * e + 1 + 2 * e + 1 + e + 1) (e + 1),
        (binSearchLenTM k).runFrom_add w _ (1 + 2 * e + 1 + 2 * e + 1 + e) 1,
        (binSearchLenTM k).runFrom_add w _ (1 + 2 * e + 1 + 2 * e + 1) e,
        (binSearchLenTM k).runFrom_add w _ (1 + 2 * e + 1 + 2 * e) 1,
        (binSearchLenTM k).runFrom_add w _ (1 + 2 * e + 1) (2 * e),
        (binSearchLenTM k).runFrom_add w _ (1 + 2 * e) 1,
        (binSearchLenTM k).runFrom_add w _ 1 (2 * e)]
      simp only [raRunFrom_one]
      rw [hst_init, hexp_done, hst_enter_bs, hbs_done, hst_enter_copy, hcopy_done,
        hst_finish_copy, hrew_done]
    have hhalt : ((binSearchLenTM k).runFrom w ⟨some .initCheck, false, tapes, heads⟩ T_act).state =
        none := by rw [hfull]
    rw [(binSearchLenTM k).runFrom_mono_of_halted w _ (by dsimp only [T_act]; omega) hhalt, hfull]

end CslibFrontier
