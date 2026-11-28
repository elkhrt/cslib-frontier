module

public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Computability.MCSP.Basic
public import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log

/-!
# Zero-Backtracking Recognition of Read-Once De Morgan Formulas

This module implements and verifies a deterministic, zero-backtracking recognition algorithm
(`isReadOnce`) deciding whether a truth table of length `2 ^ k` (`1 ≤ k`) is computed by a full
read-once De Morgan formula (`ROFormula k`) over `{∧, ∨, ¬}` in which every variable `i : Fin k`
appears exactly once. Polynomial-time computability is proved in
`CslibFrontier.Computability.Circuit.Boolean.ReadOncePolyTime`.

## Main definitions

- `ROFormula`: De Morgan formula trees over `k` variables with `eval`, `vars`, `binarySize`, and
  `IsFullReadOnce`.
- `truthTableBits`: the `2 ^ k`-bit truth table list of `f : BooleanFunction k` in
  `BitString.equivFin` order.
- `maskVars`, `scatterIdx`, `checkSplit`, `findSplit`, `roStep`, `isReadOnce`: iterative worklist
  recognizer for full read-once Boolean functions given `(k, tt)`.

## Main results

- `nonDegenerate_of_roFormula`: every full read-once formula depends on all `k` variables.
- `isReadOnce_eq_true_iff` and `isReadOnce_truthTableBits_iff`: exact soundness and completeness
  of `isReadOnce`.
-/

public section

namespace CslibFrontier.Circuits.Boolean

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Read-Once Formula Carrier and Semantic Properties -/

/-- Binary Boolean connective selected by `isAnd` (`true` = `AND`, `false` = `OR`). -/
@[expose] def combineOp (isAnd : Bool) (a b : Bool) : Bool :=
  if isAnd then a && b else a || b

/-- A De Morgan formula tree over `k` variables. -/
inductive ROFormula (k : ℕ) : Type
  | var (i : Fin k)
  | not (sub : ROFormula k)
  | bin (isAnd : Bool) (left right : ROFormula k)
  deriving DecidableEq

/-- Evaluate a formula tree on an assignment `x : BitString k`. -/
@[expose] def ROFormula.eval {k : ℕ} : ROFormula k → BitString k → Bool
  | .var i, x => x i
  | .not s, x => !(s.eval x)
  | .bin isAnd l r, x => combineOp isAnd (l.eval x) (r.eval x)

/-- List of variable occurrences at the leaves of a formula tree. -/
@[expose] def ROFormula.vars {k : ℕ} : ROFormula k → List (Fin k)
  | .var i => [i]
  | .not s => s.vars
  | .bin _ l r => l.vars ++ r.vars

/-- Number of binary (`AND`/`OR`) gates in a formula tree. -/
@[expose] def ROFormula.binarySize {k : ℕ} : ROFormula k → ℕ
  | .var _ => 0
  | .not s => s.binarySize
  | .bin _ l r => 1 + l.binarySize + r.binarySize

/-- A formula is full read-once on `Fin k` if every variable appears at most once and at least
once at its leaves. -/
@[expose] def ROFormula.IsFullReadOnce {k : ℕ} (T : ROFormula k) : Prop :=
  T.vars.Nodup ∧ ∀ i : Fin k, i ∈ T.vars

/-- Reindex the leaves of a formula tree along `φ : Fin k₁ → Fin k₂`. -/
@[expose] def ROFormula.mapVars {k₁ k₂ : ℕ} (φ : Fin k₁ → Fin k₂) : ROFormula k₁ → ROFormula k₂
  | .var i => .var (φ i)
  | .not s => .not (s.mapVars φ)
  | .bin isAnd l r => .bin isAnd (l.mapVars φ) (r.mapVars φ)

/-- A Boolean function on `k` variables is full read-once if it is computed by a full read-once
De Morgan formula. -/
@[expose] def IsFullReadOnceFn {k : ℕ} (f : BooleanFunction k) : Prop :=
  ∃ T : ROFormula k, T.IsFullReadOnce ∧ ∀ x : BitString k, T.eval x = f x

theorem ROFormula.vars_length_pos {k : ℕ} (T : ROFormula k) : 1 ≤ T.vars.length := by
  induction T with
  | var _ => simp [ROFormula.vars]
  | not _ ih => exact ih
  | bin _ _ _ ihl ihr => simp only [ROFormula.vars, List.length_append]; omega

theorem ROFormula.binarySize_add_one {k : ℕ} (T : ROFormula k) :
    T.binarySize + 1 = T.vars.length := by
  induction T with
  | var _ => simp [ROFormula.binarySize, ROFormula.vars]
  | not _ ih => exact ih
  | bin _ _ _ ihl ihr =>
    simp only [ROFormula.binarySize, ROFormula.vars, List.length_append]; omega

theorem ROFormula.vars_length_of_isFullReadOnce {k : ℕ} {T : ROFormula k}
    (hT : T.IsFullReadOnce) : T.vars.length = k := by
  have h1 : T.vars.toFinset = Finset.univ := by ext i; simp [hT.2 i]
  have h2 := List.toFinset_card_of_nodup hT.1
  rw [h1, Finset.card_univ, Fintype.card_fin] at h2
  exact h2.symm

theorem ROFormula.binarySize_of_isFullReadOnce {k : ℕ} {T : ROFormula k}
    (hT : T.IsFullReadOnce) : T.binarySize = k - 1 := by
  have h1 := T.binarySize_add_one
  rw [T.vars_length_of_isFullReadOnce hT] at h1
  omega

theorem ROFormula.eval_mapVars {k₁ k₂ : ℕ} (φ : Fin k₁ → Fin k₂) (T : ROFormula k₁)
    (x : BitString k₂) : (T.mapVars φ).eval x = T.eval (fun i => x (φ i)) := by
  induction T with
  | var _ => rfl
  | not _ ih => simp [ROFormula.mapVars, ROFormula.eval, ih]
  | bin _ _ _ ihl ihr => simp [ROFormula.mapVars, ROFormula.eval, ihl, ihr]

theorem ROFormula.vars_mapVars {k₁ k₂ : ℕ} (φ : Fin k₁ → Fin k₂) (T : ROFormula k₁) :
    (T.mapVars φ).vars = T.vars.map φ := by
  induction T with
  | var _ => rfl
  | not _ ih => exact ih
  | bin _ _ _ ihl ihr => simp [ROFormula.mapVars, ROFormula.vars, ihl, ihr]

/-- Formula evaluation depends only on the values of variables appearing in `T.vars`. -/
theorem ROFormula.eval_eq_of_agree {k : ℕ} (T : ROFormula k) {x y : BitString k}
    (h : ∀ i ∈ T.vars, x i = y i) : T.eval x = T.eval y := by
  induction T with
  | var i => exact h i (by simp [ROFormula.vars])
  | not _ ih => simp only [ROFormula.eval, ih (fun i hi => h i hi)]
  | bin _ _ _ ihl ihr =>
    simp only [ROFormula.eval,
      ihl (fun i hi => h i (List.mem_append_left _ hi)),
      ihr (fun i hi => h i (List.mem_append_right _ hi))]

/-- Any read-once formula depends on every variable appearing in its leaves and is surjective onto
`Bool`. -/
theorem ROFormula.depends_and_surjective {k : ℕ} (T : ROFormula k) (hnd : T.vars.Nodup) :
    (∀ i ∈ T.vars, ∃ x : BitString k, T.eval x ≠ T.eval (Function.update x i (!x i))) ∧
    (∀ b : Bool, ∃ x : BitString k, T.eval x = b) := by
  induction T with
  | var i =>
    refine ⟨fun j hj => ?_, fun b => ⟨fun _ => b, rfl⟩⟩
    simp only [ROFormula.vars, List.mem_singleton] at hj; subst hj
    exact ⟨fun _ => false, by simp [ROFormula.eval]⟩
  | not s ih =>
    obtain ⟨hdep, hsurj⟩ := ih hnd
    refine ⟨fun i hi => ?_, fun b => ?_⟩
    · obtain ⟨x, hx⟩ := hdep i hi
      exact ⟨x, by simp only [ROFormula.eval, ne_eq, Bool.not_inj_iff]; exact hx⟩
    · obtain ⟨x, hx⟩ := hsurj (!b)
      exact ⟨x, by simp [ROFormula.eval, hx]⟩
  | bin isAnd l r ihl ihr =>
    simp only [ROFormula.vars, List.nodup_append] at hnd
    obtain ⟨hndl, hndr, hdisj⟩ := hnd
    obtain ⟨hdepl, hsurjl⟩ := ihl hndl
    obtain ⟨hdepr, hsurjr⟩ := ihr hndr
    have hdep : ∀ i ∈ l.vars ++ r.vars,
        ∃ x : BitString k, (ROFormula.bin isAnd l r).eval x ≠
          (ROFormula.bin isAnd l r).eval (Function.update x i (!x i)) := by
      intro i hi
      rcases List.mem_append.mp hi with hil | hir
      · obtain ⟨xl, hxl⟩ := hdepl i hil
        obtain ⟨xr, hxr⟩ := hsurjr isAnd
        let x : BitString k := fun j => if j ∈ l.vars then xl j else xr j
        have hl1 : l.eval x = l.eval xl :=
          l.eval_eq_of_agree fun j hj => by simp [x, hj]
        have hl2 : l.eval (Function.update x i (!x i)) = l.eval (Function.update xl i (!xl i)) :=
          l.eval_eq_of_agree fun j hj => by
            by_cases hji : j = i
            · subst hji; simp [x, hil]
            · simp [x, hj, hji]
        have hr1 : r.eval x = isAnd := by
          rw [← hxr]; refine r.eval_eq_of_agree fun j hj => ?_
          have hnot : j ∉ l.vars := fun hjl => hdisj j hjl j hj rfl
          simp [x, hnot]
        have hr2 : r.eval (Function.update x i (!x i)) = isAnd := by
          rw [← hxr]; refine r.eval_eq_of_agree fun j hj => ?_
          have hji : j ≠ i := fun h => hdisj i hil j hj h.symm
          have hnot : j ∉ l.vars := fun hjl => hdisj j hjl j hj rfl
          simp [x, hji, hnot]
        refine ⟨x, ?_⟩
        simp only [ROFormula.eval, hl1, hl2, hr1, hr2, combineOp]
        cases isAnd <;> simpa using hxl
      · obtain ⟨xr, hxr⟩ := hdepr i hir
        obtain ⟨xl, hxl⟩ := hsurjl isAnd
        let x : BitString k := fun j => if j ∈ r.vars then xr j else xl j
        have hr1 : r.eval x = r.eval xr :=
          r.eval_eq_of_agree fun j hj => by simp [x, hj]
        have hr2 : r.eval (Function.update x i (!x i)) = r.eval (Function.update xr i (!xr i)) :=
          r.eval_eq_of_agree fun j hj => by
            by_cases hji : j = i
            · subst hji; simp [x, hir]
            · simp [x, hj, hji]
        have hl1 : l.eval x = isAnd := by
          rw [← hxl]; refine l.eval_eq_of_agree fun j hj => ?_
          have hnot : j ∉ r.vars := fun hjr => hdisj j hj j hjr rfl
          simp [x, hnot]
        have hl2 : l.eval (Function.update x i (!x i)) = isAnd := by
          rw [← hxl]; refine l.eval_eq_of_agree fun j hj => ?_
          have hji : j ≠ i := fun h => hdisj j hj i hir h
          have hnot : j ∉ r.vars := fun hjr => hdisj j hj j hjr rfl
          simp [x, hji, hnot]
        refine ⟨x, ?_⟩
        simp only [ROFormula.eval, hl1, hl2, hr1, hr2, combineOp]
        cases isAnd <;> simpa using hxr
    refine ⟨hdep, fun b => ?_⟩
    have h0 : 0 < (l.vars ++ r.vars).length := by
      have := l.vars_length_pos; simp only [List.length_append]; omega
    set i₀ := (l.vars ++ r.vars)[0]'h0
    obtain ⟨x, hx⟩ := hdep i₀ (List.getElem_mem h0)
    by_cases hbx : (ROFormula.bin isAnd l r).eval x = b
    · exact ⟨x, hbx⟩
    · refine ⟨Function.update x i₀ (!x i₀), ?_⟩
      cases b <;> cases h1 : (ROFormula.bin isAnd l r).eval x <;>
        cases h2 : (ROFormula.bin isAnd l r).eval (Function.update x i₀ (!x i₀)) <;> simp_all

/-- Every full read-once formula depends on all `k` variables. -/
theorem nonDegenerate_of_roFormula {k : ℕ} {T : ROFormula k} (hT : T.IsFullReadOnce)
    (i : Fin k) : ∃ x : BitString k, T.eval x ≠ T.eval (Function.update x i (!x i)) :=
  (T.depends_and_surjective hT.1).1 i (hT.2 i)

/-- Every formula with at least two leaves splits at the top into `combineOp isAnd l r`. -/
private theorem ROFormula.exists_top_bin {k : ℕ} (T : ROFormula k) (h : 2 ≤ T.vars.length) :
    ∃ (isAnd : Bool) (l r : ROFormula k),
      (∀ x : BitString k, T.eval x = combineOp isAnd (l.eval x) (r.eval x)) ∧
      l.vars ++ r.vars = T.vars := by
  induction T with
  | var _ => simp [ROFormula.vars] at h
  | not s ih =>
    obtain ⟨isAnd, l, r, hev, hvs⟩ := ih h
    refine ⟨!isAnd, .not l, .not r, fun x => ?_, hvs⟩
    simp only [ROFormula.eval, hev x, combineOp]
    cases isAnd <;> cases l.eval x <;> cases r.eval x <;> rfl
  | bin isAnd l r _ _ =>
    exact ⟨isAnd, l, r, fun _ => rfl, rfl⟩

/-- Restrict a formula by keeping variables with `keep i = true` and fixing the rest to `fix i`. -/
private def ROFormula.restrict {k : ℕ} (keep : Fin k → Bool) (fix : BitString k) :
    ROFormula k → Bool ⊕ ROFormula k
  | .var i => if keep i then .inr (.var i) else .inl (fix i)
  | .not s =>
      match s.restrict keep fix with
      | .inl b => .inl (!b)
      | .inr s' => .inr (.not s')
  | .bin isAnd l r =>
      match l.restrict keep fix, r.restrict keep fix with
      | .inl b₁, .inl b₂ => .inl (combineOp isAnd b₁ b₂)
      | .inl b₁, .inr r' => if b₁ == isAnd then .inr r' else .inl (!isAnd)
      | .inr l', .inl b₂ => if b₂ == isAnd then .inr l' else .inl (!isAnd)
      | .inr l', .inr r' => .inr (.bin isAnd l' r')

private theorem ROFormula.restrict_spec {k : ℕ} (keep : Fin k → Bool) (fix : BitString k)
    (T : ROFormula k) :
    (∀ x : BitString k,
      (T.restrict keep fix).elim (fun b => b) (fun T' => T'.eval x) =
        T.eval (fun i => if keep i then x i else fix i)) ∧
    (∀ T' : ROFormula k, T.restrict keep fix = .inr T' →
      T'.vars.Sublist T.vars ∧ ∀ i ∈ T'.vars, keep i = true) := by
  induction T with
  | var i =>
    constructor
    · intro x; cases hk : keep i <;> simp [ROFormula.restrict, ROFormula.eval, hk]
    · intro T' h
      cases hk : keep i
      · simp [ROFormula.restrict, hk] at h
      · simp only [ROFormula.restrict, hk, ↓reduceIte, Sum.inr.injEq] at h
        subst h; exact ⟨List.Sublist.refl _, by simp [ROFormula.vars, hk]⟩
  | not s ih =>
    obtain ⟨hev, hsub⟩ := ih
    simp only [ROFormula.restrict, ROFormula.eval, ROFormula.vars]
    cases hr : s.restrict keep fix with
    | inl b =>
      refine ⟨fun x => ?_, fun _ h => by cases h⟩
      have := hev x; rw [hr] at this; simpa using congrArg Bool.not this
    | inr s' =>
      refine ⟨fun x => ?_, fun T' h => ?_⟩
      · have := hev x; rw [hr] at this; simpa [ROFormula.eval] using congrArg Bool.not this
      · cases h; exact hsub s' hr
  | bin isAnd l r ihl ihr =>
    obtain ⟨hevl, hsubl⟩ := ihl
    obtain ⟨hevr, hsubr⟩ := ihr
    simp only [ROFormula.restrict, ROFormula.eval, ROFormula.vars]
    cases hl : l.restrict keep fix <;> cases hr : r.restrict keep fix
    · refine ⟨fun x => ?_, fun _ h => by cases h⟩
      have h1 := hevl x; rw [hl] at h1
      have h2 := hevr x; rw [hr] at h2
      simpa using congrArg₂ (combineOp isAnd) h1 h2
    · rename_i b₁ r'
      by_cases hb : b₁ = isAnd
      · subst hb
        refine ⟨fun x => ?_, fun T' h => ?_⟩
        · have h1 := hevl x; have h2 := hevr x; rw [hl] at h1; rw [hr] at h2
          simp only [beq_self_eq_true, ↓reduceIte, Sum.elim_inr]
          rw [← h1, ← h2]; cases b₁ <;> simp [combineOp]
        · simp only [beq_self_eq_true, ↓reduceIte, Sum.inr.injEq] at h; subst h
          obtain ⟨hs, hk⟩ := hsubr r' hr
          exact ⟨hs.trans (List.sublist_append_right _ _), hk⟩
      · have hbeq : (b₁ == isAnd) = false := beq_false_of_ne hb
        refine ⟨fun x => ?_, fun T' h => by simp [hbeq] at h⟩
        have h1 := hevl x; have h2 := hevr x; rw [hl] at h1; rw [hr] at h2
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Sum.elim_inl]
        rw [← h1, ← h2]; cases b₁ <;> cases isAnd <;> simp_all [combineOp]
    · rename_i l' b₂
      by_cases hb : b₂ = isAnd
      · subst hb
        refine ⟨fun x => ?_, fun T' h => ?_⟩
        · have h1 := hevl x; have h2 := hevr x; rw [hl] at h1; rw [hr] at h2
          simp only [beq_self_eq_true, ↓reduceIte, Sum.elim_inr]
          rw [← h1, ← h2]; cases b₂ <;> simp [combineOp]
        · simp only [beq_self_eq_true, ↓reduceIte, Sum.inr.injEq] at h; subst h
          obtain ⟨hs, hk⟩ := hsubl l' hl
          exact ⟨hs.trans (List.sublist_append_left _ _), hk⟩
      · have hbeq : (b₂ == isAnd) = false := beq_false_of_ne hb
        refine ⟨fun x => ?_, fun T' h => by simp [hbeq] at h⟩
        have h1 := hevl x; have h2 := hevr x; rw [hl] at h1; rw [hr] at h2
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Sum.elim_inl]
        rw [← h1, ← h2]; cases b₂ <;> cases isAnd <;> simp_all [combineOp]
    · rename_i l' r'
      refine ⟨fun x => ?_, fun T' h => ?_⟩
      · have h1 := hevl x; have h2 := hevr x; rw [hl] at h1; rw [hr] at h2
        simpa [ROFormula.eval] using congrArg₂ (combineOp isAnd) h1 h2
      · cases h; obtain ⟨hsl, hkl⟩ := hsubl l' hl; obtain ⟨hsr, hkr⟩ := hsubr r' hr
        exact ⟨hsl.append hsr, fun i hi =>
          (List.mem_append.mp hi).elim (hkl i) (hkr i)⟩

/-! ### Truth-Table Representation and Bitwise Indexing -/

/-- Truth table of `f : BooleanFunction k` as a list of `2 ^ k` bits in `BitString.equivFin`
order (index `idx` corresponds to `x i = idx.testBit i`). -/
@[expose] def truthTableBits {k : ℕ} (f : BooleanFunction k) : List Bool :=
  List.ofFn (MCSP.truthTable k f)

theorem truthTableBits_length {k : ℕ} (f : BooleanFunction k) :
    (truthTableBits f).length = 2 ^ k := by
  simp [truthTableBits]

/-- Bit `i` of `(BitString.equivFin k x : ℕ)` equals `x i` for `i < k` and `false` otherwise. -/
theorem testBit_val_equivFin {k : ℕ} (x : BitString k) (i : ℕ) :
    (BitString.equivFin k x : ℕ).testBit i = if h : i < k then x ⟨i, h⟩ else false := by
  induction k generalizing i with
  | zero =>
    have hlt : (BitString.equivFin 0 x : ℕ) < 1 := by simp
    have h0 : (BitString.equivFin 0 x : ℕ) = 0 := by omega
    rw [h0]; simp
  | succ k ih =>
    have hcons : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
    have hval : (BitString.equivFin (k + 1) x : ℕ) =
        (x 0).toNat + 2 * (BitString.equivFin k (Fin.tail x) : ℕ) := by
      conv_lhs => rw [hcons]
      exact BitString.val_equivFin_cons (x 0) (Fin.tail x)
    have hbit : (x 0).toNat + 2 * (BitString.equivFin k (Fin.tail x) : ℕ) =
        Nat.bit (x 0) (BitString.equivFin k (Fin.tail x) : ℕ) := by
      rw [Nat.bit_val]; omega
    rw [hval, hbit]
    cases i with
    | zero => simp
    | succ j =>
      rw [Nat.testBit_bit_succ, ih (Fin.tail x) j]
      by_cases hj : j < k
      · rw [dite_eq_left hj, dite_eq_left (Nat.succ_lt_succ hj)]; rfl
      · rw [dite_eq_right hj, dite_eq_right (by omega)]

theorem equivFin_symm_apply {k : ℕ} (idx : Fin (2 ^ k)) (i : Fin k) :
    ((BitString.equivFin k).symm idx) i = idx.1.testBit i.1 := by
  have h := testBit_val_equivFin ((BitString.equivFin k).symm idx) i.1
  simp only [Equiv.apply_symm_apply, i.2, ↓reduceDIte, Fin.eta] at h
  exact h.symm

theorem truthTableBits_getD {k : ℕ} (f : BooleanFunction k) {idx : ℕ} (hidx : idx < 2 ^ k) :
    (truthTableBits f).getD idx false = f ((BitString.equivFin k).symm ⟨idx, hidx⟩) := by
  rw [List.getD_eq_getElem _ _ (by rw [truthTableBits_length]; exact hidx)]
  simp [truthTableBits]

theorem val_equivFin_eq_of_testBit {k : ℕ} {x : BitString k} {idx : ℕ} (hidx : idx < 2 ^ k)
    (h : ∀ i : Fin k, idx.testBit i.1 = x i) :
    (BitString.equivFin k x : ℕ) = idx := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_val_equivFin]
  by_cases hi : i < k
  · rw [dite_eq_left hi]; exact (h ⟨i, hi⟩).symm
  · rw [dite_eq_right hi]
    exact (Nat.testBit_lt_two_pow (hidx.trans_le (Nat.pow_le_pow_right (by omega)
      (Nat.le_of_not_lt hi)))).symm

/-- Bitwise complement below `k` coincides with `(2 ^ k - 1) - mask` when `mask < 2 ^ k`. -/
theorem testBit_sub_one_two_pow :
    ∀ (k mask i : ℕ), mask < 2 ^ k →
      ((2 ^ k - 1) - mask).testBit i = (decide (i < k) && !mask.testBit i) := by
  intro k
  induction k with
  | zero =>
    intro mask i hmask
    have hm0 : mask = 0 := by omega
    simp [hm0]
  | succ k ih =>
    intro mask i hmask
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hdiv : mask / 2 < 2 ^ k := by rw [Nat.pow_succ] at hmask; omega
    have hbit : (2 ^ (k + 1) - 1) - mask =
        Nat.bit (!(decide (mask % 2 = 1))) ((2 ^ k - 1) - mask / 2) := by
      rw [Nat.bit_val, Nat.pow_succ]
      have hmod := Nat.div_add_mod mask 2
      have hlt2 : mask % 2 < 2 := Nat.mod_lt mask (by omega)
      by_cases h1 : mask % 2 = 1 <;> simp [h1] <;> omega
    rw [hbit]
    cases i with
    | zero =>
      rw [Nat.testBit_bit_zero, Nat.testBit_zero]
      simp
    | succ j =>
      rw [Nat.testBit_bit_succ, ih (mask / 2) j hdiv, Nat.testBit_succ]
      simp

/-- Variables selected by bitmask `mask` among `{0, ..., k - 1}` in ascending order. -/
@[expose] def maskVars (k mask : ℕ) : List ℕ :=
  (List.range k).filter fun i => mask.testBit i

/-- Scatter the bits of `u` onto the bit positions listed in `vars`. -/
@[expose] def scatterIdx (vars : List ℕ) (u : ℕ) : ℕ :=
  vars.zipIdx.foldl (fun acc p => if u.testBit p.2 then acc ||| 2 ^ p.1 else acc) 0

private theorem testBit_foldl_scatter (u j : ℕ) :
    ∀ (ps : List (ℕ × ℕ)) (init : ℕ),
      (ps.foldl (fun acc p => if u.testBit p.2 then acc ||| 2 ^ p.1 else acc) init).testBit j =
        (init.testBit j || ps.any fun p => u.testBit p.2 && decide (p.1 = j)) := by
  intro ps
  induction ps with
  | nil => intro init; simp
  | cons p ps ih =>
    intro init
    simp only [List.foldl_cons, ih, List.any_cons]
    cases hu : u.testBit p.2
    · simp
    · simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_two_pow, Bool.true_and]
      cases init.testBit j <;> cases decide (p.1 = j) <;> simp

theorem testBit_scatterIdx {vars : List ℕ} (hnd : vars.Nodup) (u j : ℕ) :
    (scatterIdx vars u).testBit j =
      if h : ∃ r : Fin vars.length, vars[r.1] = j then u.testBit h.choose.1 else false := by
  rw [scatterIdx, testBit_foldl_scatter, Nat.zero_testBit, Bool.false_or]
  by_cases h : ∃ r : Fin vars.length, vars[r.1] = j
  · rw [dite_eq_left h]
    set r₀ := h.choose
    have hr₀ : vars[r₀.1] = j := h.choose_spec
    cases hu : u.testBit r₀.1
    · rw [List.any_eq_false]
      rintro ⟨v, idx⟩ hmem
      have hget := List.mem_zipIdx hmem
      have hidx_lt : idx < vars.length := by omega
      have hv_eq : vars[idx]'hidx_lt = v := (by simpa using hget.2.2 : v = vars[idx]'hidx_lt).symm
      by_cases hvj : v = j
      · have heq : (⟨idx, hidx_lt⟩ : Fin vars.length) = r₀ :=
          List.nodup_iff_injective_getElem.mp hnd (by simpa [hv_eq, hr₀] using hvj)
        have hidx_eq : idx = r₀.1 := congrArg Fin.val heq
        simp [hidx_eq, hu]
      · simp [hvj]
    · rw [List.any_eq_true]
      refine ⟨(j, r₀.1), ?_, by simp [hu]⟩
      rw [← hr₀]
      have hmem := List.getElem_mem (l := vars.zipIdx) (n := r₀.1) (by simp)
      simpa [List.getElem_zipIdx] using hmem
  · rw [dite_eq_right h, List.any_eq_false]
    rintro ⟨v, idx⟩ hmem
    have hget := List.mem_zipIdx hmem
    have hidx_lt : idx < vars.length := by omega
    have hv_eq : vars[idx]'hidx_lt = v := (by simpa using hget.2.2 : v = vars[idx]'hidx_lt).symm
    have hne : v ≠ j := fun hvj => h ⟨⟨idx, hidx_lt⟩, hv_eq.trans hvj⟩
    simp [hne]

theorem scatterIdx_lt_two_pow {vars : List ℕ} {k : ℕ} (hlt : ∀ v ∈ vars, v < k) (u : ℕ) :
    scatterIdx vars u < 2 ^ k := by
  have haux : ∀ (ps : List (ℕ × ℕ)) (init : ℕ),
      init < 2 ^ k → (∀ p ∈ ps, p.1 < k) →
      ps.foldl (fun acc p => if u.testBit p.2 then acc ||| 2 ^ p.1 else acc) init < 2 ^ k := by
    intro ps
    induction ps with
    | nil => intro init h _; exact h
    | cons p ps ih =>
      intro init hinit hps
      simp only [List.foldl_cons]
      refine ih _ ?_ (fun q hq => hps q (List.mem_cons_of_mem _ hq))
      split_ifs
      · exact Nat.or_lt_two_pow hinit
          (Nat.pow_lt_pow_right (by omega) (hps p (List.mem_cons_self ..)))
      · exact hinit
  refine haux vars.zipIdx 0 (Nat.two_pow_pos k) fun p hp => ?_
  have hget := List.mem_zipIdx hp
  have hidx_lt : p.2 < vars.length := by omega
  have hp1 : vars[p.2]'hidx_lt = p.1 := (by simpa using hget.2.2 : p.1 = vars[p.2]'hidx_lt).symm
  exact hlt p.1 (hp1 ▸ List.getElem_mem hidx_lt)

/-! ### Zero-Backtracking Worklist Algorithm `isReadOnce` -/

/-- Test whether truth table `tt` (length `N`) splits along `(isAnd, mask)` via an anchor `x₀`
with `tt[x₀] = isAnd`. -/
@[expose] def checkSplit (tt : List Bool) (isAnd : Bool) (mask : ℕ) : Bool :=
  let N := tt.length
  if N == 0 then false
  else
    let compMask := (N - 1) - mask
    match (List.range N).find? (fun x => tt.getD x false == isAnd) with
    | none => false
    | some x₀ =>
      (List.range N).all fun x =>
        let xL := min N ((x &&& mask) ||| (x₀ &&& compMask))
        let xR := min N ((x₀ &&& mask) ||| (x &&& compMask))
        tt.getD x false == combineOp isAnd (tt.getD xL false) (tt.getD xR false)

/-- Find the first valid `(isAnd, mask)` with `1 ≤ mask < tt.length - 1` splitting `tt`. -/
@[expose] def findSplit (tt : List Bool) : Option (Bool × ℕ) :=
  let masks := (List.range (tt.length - 1)).drop 1
  match masks.find? (fun m => checkSplit tt true m) with
  | some m => some (true, m)
  | none =>
    match masks.find? (fun m => checkSplit tt false m) with
    | some m => some (false, m)
    | none => none

/-- Left sub-truth-table extracted from `tt` along `(mask, compMask, x₀)`. -/
@[expose] def extractLeftTT (k : ℕ) (tt : List Bool) (mask x₀ : ℕ) : ℕ × List Bool :=
  let N := tt.length
  let compMask := (N - 1) - mask
  let varsL := maskVars k mask
  let kL := varsL.length
  let NL := min N (2 ^ kL)
  (kL, (List.range NL).map fun u =>
    tt.getD (min N (scatterIdx varsL u ||| (x₀ &&& compMask))) false)

/-- Right sub-truth-table extracted from `tt` along `(mask, compMask, x₀)`. -/
@[expose] def extractRightTT (k : ℕ) (tt : List Bool) (mask x₀ : ℕ) : ℕ × List Bool :=
  let N := tt.length
  let compMask := (N - 1) - mask
  let varsR := maskVars k compMask
  let kR := varsR.length
  let NR := min N (2 ^ kR)
  (kR, (List.range NR).map fun v =>
    tt.getD (min N ((x₀ &&& mask) ||| scatterIdx varsR v)) false)

/-- One step of the iterative worklist recognizer for full read-once functions. -/
@[expose] def roStep (state : Bool × List (ℕ × List Bool)) : Bool × List (ℕ × List Bool) :=
  if !state.1 then (false, [])
  else if state.2.isEmpty then (true, [])
  else
    let item := state.2.headD (0, [])
    let rest := state.2.tail
    let k := item.1
    let tt := item.2
    if k ≤ 1 then
      if tt.getD 0 false != tt.getD 1 false then (true, rest) else (false, [])
    else
      match findSplit tt with
      | none => (false, [])
      | some sp =>
        match (List.range tt.length).find? (fun x => tt.getD x false == sp.1) with
        | none => (false, [])
        | some x₀ =>
          (true, extractLeftTT k tt sp.2 x₀ :: extractRightTT k tt sp.2 x₀ :: rest)

/-- Deterministic zero-backtracking recognizer deciding whether `tt` is the truth table of a full
read-once De Morgan formula on `k ≥ 1` variables. -/
@[expose] def isReadOnce (k : ℕ) (tt : List Bool) : Bool :=
  if decide (1 ≤ k) && (k == Nat.clog 2 tt.length) && (2 ^ Nat.clog 2 tt.length == tt.length) then
    let res := roStep^[2 * k] (true, [(k, tt)])
    res.1 && res.2.isEmpty
  else
    false

/-! ### Exact Soundness and Completeness of `isReadOnce` -/

/-- Truth-table-level predicate: `tt` has length `2 ^ k` (`1 ≤ k`) and represents a full
read-once Boolean function. -/
@[expose] def IsFullReadOnceBits (k : ℕ) (tt : List Bool) : Prop :=
  1 ≤ k ∧ tt.length = 2 ^ k ∧ ∃ f : BooleanFunction k, tt = truthTableBits f ∧ IsFullReadOnceFn f

private theorem length_filter_add_not {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter fun a => !p a).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => cases hp : p a <;> simp [hp] <;> omega

private theorem idxOf_getElem_of_nodup {α : Type*} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) (i : ℕ) (hi : i < l.length) : l.idxOf (l[i]'hi) = i := by
  have hlt : l.idxOf (l[i]'hi) < l.length := List.idxOf_lt_length_iff.mpr (List.getElem_mem hi)
  have hget : l[l.idxOf (l[i]'hi)]'hlt = l[i]'hi := List.getElem_idxOf hlt
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  exact congrArg Fin.val (@hinj ⟨l.idxOf (l[i]'hi), hlt⟩ ⟨i, hi⟩ hget)

private theorem mem_drop_one_range_iff {N m : ℕ} :
    m ∈ (List.range N).drop 1 ↔ 1 ≤ m ∧ m < N := by
  rw [List.mem_iff_getElem]
  simp only [List.length_drop, List.length_range, List.getElem_drop, List.getElem_range]
  exact ⟨fun ⟨r, hr, h⟩ => ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ => ⟨m - 1, by omega, by omega⟩⟩

theorem maskVars_props (k mask : ℕ) (hmask : mask < 2 ^ k) :
    let compMask := (2 ^ k - 1) - mask
    (maskVars k mask).Nodup ∧ (maskVars k compMask).Nodup ∧
    (∀ v ∈ maskVars k mask, v < k) ∧ (∀ v ∈ maskVars k compMask, v < k) ∧
    (∀ v < k, v ∈ maskVars k mask ↔ mask.testBit v = true) ∧
    (∀ v < k, v ∈ maskVars k compMask ↔ mask.testBit v = false) ∧
    (maskVars k mask).length + (maskVars k compMask).length = k := by
  intro compMask
  have hnd1 : (maskVars k mask).Nodup := List.nodup_range.filter _
  have hnd2 : (maskVars k compMask).Nodup := List.nodup_range.filter _
  have hlt1 : ∀ v ∈ maskVars k mask, v < k := fun v hv =>
    List.mem_range.mp (List.mem_filter.mp hv).1
  have hlt2 : ∀ v ∈ maskVars k compMask, v < k := fun v hv =>
    List.mem_range.mp (List.mem_filter.mp hv).1
  have hm1 : ∀ v < k, v ∈ maskVars k mask ↔ mask.testBit v = true := fun v hv => by
    simp [maskVars, hv]
  have hm2 : ∀ v < k, v ∈ maskVars k compMask ↔ mask.testBit v = false := fun v hv => by
    simp [maskVars, hv, compMask, testBit_sub_one_two_pow k mask v hmask]
  have hlen : (maskVars k mask).length + (maskVars k compMask).length = k := by
    have hcomp_eq : maskVars k compMask = (List.range k).filter (fun i => !mask.testBit i) := by
      refine List.filter_congr fun i hi => ?_
      have hik : i < k := List.mem_range.mp hi
      simp [compMask, testBit_sub_one_two_pow k mask i hmask, hik]
    rw [hcomp_eq, maskVars]
    simpa [List.length_range] using length_filter_add_not (fun i => mask.testBit i) (List.range k)
  exact ⟨hnd1, hnd2, hlt1, hlt2, hm1, hm2, hlen⟩

theorem maskVars_nonempty_of_proper {k mask : ℕ} (h1 : 1 ≤ mask) (h2 : mask < 2 ^ k - 1) :
    1 ≤ (maskVars k mask).length ∧ 1 ≤ (maskVars k ((2 ^ k - 1) - mask)).length := by
  have hmask_lt : mask < 2 ^ k := by omega
  obtain ⟨_, _, _, _, hm1, hm2, _⟩ := maskVars_props k mask hmask_lt
  constructor
  · by_contra h0
    have hnil : maskVars k mask = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hzero : mask = 0 := Nat.eq_of_testBit_eq fun i => by
      by_cases hi : i < k
      · have hnot : i ∉ maskVars k mask := by simp [hnil]
        cases hb : mask.testBit i
        · simp
        · exact absurd ((hm1 i hi).mpr hb) hnot
      · rw [Nat.zero_testBit]
        exact Nat.testBit_lt_two_pow (hmask_lt.trans_le (Nat.pow_le_pow_right (by omega)
          (Nat.le_of_not_lt hi)))
    omega
  · by_contra h0
    have hnil : maskVars k ((2 ^ k - 1) - mask) = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hall : mask = 2 ^ k - 1 := Nat.eq_of_testBit_eq fun i => by
      rw [show 2 ^ k - 1 = (2 ^ k - 1) - 0 by omega,
        testBit_sub_one_two_pow k 0 i (Nat.two_pow_pos k)]
      by_cases hi : i < k
      · have hnot : i ∉ maskVars k ((2 ^ k - 1) - mask) := by simp [hnil]
        cases hb : mask.testBit i
        · exact absurd ((hm2 i hi).mpr hb) hnot
        · simp [hi]
      · simp only [decide_eq_false hi, Bool.false_and]
        exact Nat.testBit_lt_two_pow (hmask_lt.trans_le (Nat.pow_le_pow_right (by omega)
          (Nat.le_of_not_lt hi)))
    omega

theorem findSplit_some_spec {tt : List Bool} {isAnd : Bool} {mask : ℕ}
    (hfs : findSplit tt = some (isAnd, mask)) :
    1 ≤ mask ∧ mask < tt.length - 1 ∧ checkSplit tt isAnd mask = true := by
  unfold findSplit at hfs
  dsimp only at hfs
  cases h1 : ((List.range (tt.length - 1)).drop 1).find? (fun m => checkSplit tt true m) with
  | some m1 =>
    rw [h1] at hfs; simp only [Option.some.injEq, Prod.mk.injEq] at hfs
    obtain ⟨rfl, rfl⟩ := hfs
    obtain ⟨hb1, hb2⟩ := mem_drop_one_range_iff.mp (List.mem_of_find?_eq_some h1)
    exact ⟨hb1, hb2, List.find?_some h1⟩
  | none =>
    rw [h1] at hfs
    cases h2 : ((List.range (tt.length - 1)).drop 1).find? (fun m => checkSplit tt false m) with
    | none => rw [h2] at hfs; cases hfs
    | some m2 =>
      rw [h2] at hfs; simp only [Option.some.injEq, Prod.mk.injEq] at hfs
      obtain ⟨rfl, rfl⟩ := hfs
      obtain ⟨hb1, hb2⟩ := mem_drop_one_range_iff.mp (List.mem_of_find?_eq_some h2)
      exact ⟨hb1, hb2, List.find?_some h2⟩

/-- Lift an assignment on `maskVars k mMask` to `BitString k` by filling off-mask coordinates from
`w₀`. -/
private def liftMask {k : ℕ} (mMask : ℕ) (w₀ : BitString k)
    (u : BitString (maskVars k mMask).length) : BitString k :=
  fun i =>
    if h : mMask.testBit i.1 = true then
      u ⟨(maskVars k mMask).idxOf i.1,
        List.idxOf_lt_length_iff.mpr (by simp [maskVars, i.2, h])⟩
    else w₀ i

private theorem val_equivFin_liftMask {k : ℕ} (mMask : ℕ) (hm : mMask < 2 ^ k)
    {x₀ : ℕ} (hx₀ : x₀ < 2 ^ k) (u : BitString (maskVars k mMask).length) :
    let cMask := (2 ^ k - 1) - mMask
    let w₀ := (BitString.equivFin k).symm ⟨x₀, hx₀⟩
    (BitString.equivFin k (liftMask mMask w₀ u) : ℕ) =
      scatterIdx (maskVars k mMask) (BitString.equivFin _ u : ℕ) ||| (x₀ &&& cMask) := by
  intro cMask w₀
  obtain ⟨hnd, _, hlt, _, hm_iff, _, _⟩ := maskVars_props k mMask hm
  refine val_equivFin_eq_of_testBit
    (Nat.or_lt_two_pow (scatterIdx_lt_two_pow hlt _)
      (Nat.and_lt_two_pow _ (by omega : cMask < 2 ^ k))) fun i => ?_
  rw [Nat.testBit_or, testBit_scatterIdx hnd _ i.1, Nat.testBit_and,
    testBit_sub_one_two_pow k mMask i.1 hm]
  by_cases hmi : mMask.testBit i.1 = true
  · have hiM : i.1 ∈ maskVars k mMask := (hm_iff i.1 i.2).mpr hmi
    set r := (maskVars k mMask).idxOf i.1
    have hr : r < (maskVars k mMask).length := List.idxOf_lt_length_iff.mpr hiM
    have hget : (maskVars k mMask)[r]'hr = i.1 := List.getElem_idxOf hr
    have hex : ∃ r' : Fin (maskVars k mMask).length, (maskVars k mMask)[r'.1] = i.1 :=
      ⟨⟨r, hr⟩, hget⟩
    rw [dite_eq_left hex]
    have hch : hex.choose = ⟨r, hr⟩ :=
      List.nodup_iff_injective_getElem.mp hnd (hex.choose_spec.trans hget.symm)
    rw [hch, testBit_val_equivFin, dite_eq_left hr]
    simp [liftMask, hmi, r]
  · have hnot : ¬∃ r' : Fin (maskVars k mMask).length, (maskVars k mMask)[r'.1] = i.1 := by
      rintro ⟨r', hr'⟩; exact hmi ((hm_iff i.1 i.2).mp (hr' ▸ List.getElem_mem r'.2))
    rw [dite_eq_right hnot]
    have hmf : mMask.testBit i.1 = false := Bool.eq_false_iff.mpr hmi
    simp [liftMask, hmf, i.2, w₀, equivFin_symm_apply]

private theorem scatterIdx_gather_eq_and {k : ℕ} (mMask : ℕ) (hm : mMask < 2 ^ k)
    {idx : ℕ} (hidx : idx < 2 ^ k) :
    let vs := maskVars k mMask
    let hlt : ∀ v ∈ vs, v < k := (maskVars_props k mMask hm).2.2.1
    let x := (BitString.equivFin k).symm ⟨idx, hidx⟩
    let u : BitString vs.length := fun r => x ⟨vs[r.1], hlt _ (List.getElem_mem r.2)⟩
    scatterIdx vs (BitString.equivFin vs.length u : ℕ) = idx &&& mMask := by
  intro vs hlt x u
  obtain ⟨hnd, _, _, _, hm_iff, _, _⟩ := maskVars_props k mMask hm
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_scatterIdx hnd _ j, Nat.testBit_and]
  by_cases hj : j < k
  · by_cases hjm : mMask.testBit j = true
    · have hjM : j ∈ vs := (hm_iff j hj).mpr hjm
      obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hjM
      have hex : ∃ r' : Fin vs.length, vs[r'.1] = j := ⟨⟨r, hr⟩, hget⟩
      rw [dite_eq_left hex]
      have hch : hex.choose = ⟨r, hr⟩ :=
        List.nodup_iff_injective_getElem.mp hnd (hex.choose_spec.trans hget.symm)
      rw [hch, testBit_val_equivFin, dite_eq_left hr]
      dsimp only [u, x]
      rw [equivFin_symm_apply]
      simp [hget, hjm]
    · have hnot : ¬∃ r' : Fin vs.length, vs[r'.1] = j := by
        rintro ⟨r', hr'⟩; exact hjm ((hm_iff j hj).mp (hr' ▸ List.getElem_mem r'.2))
      rw [dite_eq_right hnot, Bool.eq_false_iff.mpr hjm, Bool.and_false]
  · have hnot : ¬∃ r' : Fin vs.length, vs[r'.1] = j := by
      rintro ⟨r', hr'⟩; exact hj (hr' ▸ hlt _ (List.getElem_mem r'.2))
    rw [dite_eq_right hnot, Nat.testBit_lt_two_pow (hidx.trans_le
      (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hj))), Bool.false_and]

/-- Key single-step soundness: if `checkSplit tt isAnd mask = true` with `x₀` witnessing `isAnd`,
and both induced sub-truth-tables are full read-once, then `tt` is full read-once. -/
private theorem isFullReadOnceBits_of_split {k : ℕ} (hk : 2 ≤ k) {tt : List Bool}
    (hlen : tt.length = 2 ^ k) {isAnd : Bool} {mask x₀ : ℕ}
    (hmask1 : 1 ≤ mask) (hmask2 : mask < 2 ^ k - 1)
    (hchk : checkSplit tt isAnd mask = true)
    (hfind_x₀ : (List.range tt.length).find? (fun x => tt.getD x false == isAnd) = some x₀) :
    IsFullReadOnceBits (extractLeftTT k tt mask x₀).1 (extractLeftTT k tt mask x₀).2 →
    IsFullReadOnceBits (extractRightTT k tt mask x₀).1 (extractRightTT k tt mask x₀).2 →
    IsFullReadOnceBits k tt := by
  intro hL hR
  have hmask_lt : mask < 2 ^ k := by omega
  set compMask := (2 ^ k - 1) - mask
  set varsL := maskVars k mask
  set varsR := maskVars k compMask
  obtain ⟨hndL, hndR, hltL, hltR, hmL, hmR, hlenLR⟩ := maskVars_props k mask hmask_lt
  have hL_le : varsL.length ≤ k := by dsimp only [varsL, varsR, compMask] at hlenLR ⊢; omega
  have hR_le : varsR.length ≤ k := by dsimp only [varsL, varsR, compMask] at hlenLR ⊢; omega
  have hL' : IsFullReadOnceBits varsL.length (extractLeftTT k tt mask x₀).2 := by
    simpa [extractLeftTT, varsL] using hL
  have hR' : IsFullReadOnceBits varsR.length (extractRightTT k tt mask x₀).2 := by
    simpa [extractRightTT, varsR, compMask, hlen] using hR
  obtain ⟨_, _, fL, hL_eq, TL, hTL_ro, hTL_ev⟩ := hL'
  obtain ⟨_, _, fR, hR_eq, TR, hTR_ro, hTR_ev⟩ := hR'
  have hNpos : tt.length ≠ 0 := by rw [hlen]; exact Nat.ne_of_gt (Nat.two_pow_pos k)
  have hall : ∀ x < 2 ^ k,
      tt.getD x false = combineOp isAnd
        (tt.getD (min (2 ^ k) ((x &&& mask) ||| (x₀ &&& compMask))) false)
        (tt.getD (min (2 ^ k) ((x₀ &&& mask) ||| (x &&& compMask))) false) := by
    unfold checkSplit at hchk
    simp only [beq_iff_eq, hNpos, ↓reduceIte, hfind_x₀] at hchk
    rw [List.all_eq_true] at hchk
    intro x hx
    simpa [hlen, compMask] using hchk x (List.mem_range.mpr (hlen ▸ hx))
  let φL : Fin varsL.length → Fin k := fun r => ⟨varsL[r.1], hltL _ (List.getElem_mem r.2)⟩
  let φR : Fin varsR.length → Fin k := fun r => ⟨varsR[r.1], hltR _ (List.getElem_mem r.2)⟩
  let T : ROFormula k := .bin isAnd (TL.mapVars φL) (TR.mapVars φR)
  have hφL_inj : Function.Injective φL := fun a b hab =>
    List.nodup_iff_injective_getElem.mp hndL (congrArg Fin.val hab)
  have hφR_inj : Function.Injective φR := fun a b hab =>
    List.nodup_iff_injective_getElem.mp hndR (congrArg Fin.val hab)
  have hT_ro : T.IsFullReadOnce := by
    constructor
    · simp only [T, ROFormula.vars, ROFormula.vars_mapVars, List.nodup_append]
      refine ⟨hTL_ro.1.map hφL_inj, hTR_ro.1.map hφR_inj, ?_⟩
      intro a ha b hb hab; subst hab
      rw [List.mem_map] at ha hb
      obtain ⟨r₁, _, hr₁⟩ := ha; obtain ⟨r₂, _, hr₂⟩ := hb
      have h1 : a.1 ∈ varsL := hr₁ ▸ List.getElem_mem r₁.2
      have h2 : a.1 ∈ varsR := hr₂ ▸ List.getElem_mem r₂.2
      have hb1 := (hmL a.1 a.2).mp h1
      have hb2 := (hmR a.1 a.2).mp h2
      rw [hb1] at hb2; cases hb2
    · intro i
      simp only [T, ROFormula.vars, ROFormula.vars_mapVars, List.mem_append, List.mem_map]
      cases hb : mask.testBit i.1
      · right
        obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp ((hmR i.1 i.2).mpr hb)
        exact ⟨⟨r, hr⟩, hTR_ro.2 ⟨r, hr⟩, Fin.ext hget⟩
      · left
        obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp ((hmL i.1 i.2).mpr hb)
        exact ⟨⟨r, hr⟩, hTL_ro.2 ⟨r, hr⟩, Fin.ext hget⟩
  refine ⟨by omega, hlen, T.eval, ?_, T, hT_ro, fun _ => rfl⟩
  refine List.ext_getElem (by rw [hlen, truthTableBits_length]) fun idx h1 h2 => ?_
  have hidx : idx < 2 ^ k := hlen ▸ h1
  rw [← List.getD_eq_getElem tt false h1]
  simp only [truthTableBits, List.getElem_ofFn, MCSP.truthTable_apply]
  set x : BitString k := (BitString.equivFin k).symm ⟨idx, hidx⟩
  let uBit : BitString varsL.length := fun r => x (φL r)
  set u := (BitString.equivFin varsL.length uBit : ℕ)
  have hu_lt : u < 2 ^ varsL.length := (BitString.equivFin varsL.length uBit).isLt
  have h2L_le : 2 ^ varsL.length ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hL_le
  have hminL : min tt.length (2 ^ varsL.length) = 2 ^ varsL.length := by rw [hlen]; omega
  have hscL : scatterIdx varsL u = idx &&& mask := scatterIdx_gather_eq_and mask hmask_lt hidx
  have hTL_val : (TL.mapVars φL).eval x =
      tt.getD (min (2 ^ k) ((idx &&& mask) ||| (x₀ &&& compMask))) false := by
    rw [ROFormula.eval_mapVars, hTL_ev uBit]
    have hlenL_tt : (extractLeftTT k tt mask x₀).2.length = 2 ^ varsL.length := by
      simp [extractLeftTT, varsL, hminL]
    have hget : (extractLeftTT k tt mask x₀).2[u]'(by rw [hlenL_tt]; exact hu_lt) = fL uBit := by
      have h1' : (extractLeftTT k tt mask x₀).2[u]'(by rw [hlenL_tt]; exact hu_lt) =
          (truthTableBits fL)[u]'(by rw [truthTableBits_length]; exact hu_lt) := by
        simp only [hL_eq]
      rw [h1']
      simp only [truthTableBits, List.getElem_ofFn, MCSP.truthTable_apply]
      congr 1; exact (BitString.equivFin varsL.length).symm_apply_apply uBit
    rw [← hget]
    simp only [extractLeftTT, List.getElem_map, List.getElem_range, varsL, compMask, hlen, hscL]
  let vBit : BitString varsR.length := fun r => x (φR r)
  set v := (BitString.equivFin varsR.length vBit : ℕ)
  have hv_lt : v < 2 ^ varsR.length := (BitString.equivFin varsR.length vBit).isLt
  have h2R_le : 2 ^ varsR.length ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hR_le
  have hminR : min tt.length (2 ^ varsR.length) = 2 ^ varsR.length := by rw [hlen]; omega
  have hscR : scatterIdx varsR v = idx &&& compMask :=
    scatterIdx_gather_eq_and compMask (by omega) hidx
  have hTR_val : (TR.mapVars φR).eval x =
      tt.getD (min (2 ^ k) ((x₀ &&& mask) ||| (idx &&& compMask))) false := by
    rw [ROFormula.eval_mapVars, hTR_ev vBit]
    have hlenR_tt : (extractRightTT k tt mask x₀).2.length = 2 ^ varsR.length := by
      dsimp only [extractRightTT]
      rw [List.length_map, List.length_range, hlen]
      exact Nat.min_eq_right h2R_le
    have hget : (extractRightTT k tt mask x₀).2[v]'(by rw [hlenR_tt]; exact hv_lt) = fR vBit := by
      have h1' : (extractRightTT k tt mask x₀).2[v]'(by rw [hlenR_tt]; exact hv_lt) =
          (truthTableBits fR)[v]'(by rw [truthTableBits_length]; exact hv_lt) := by
        simp only [hR_eq]
      rw [h1']
      simp only [truthTableBits, List.getElem_ofFn, MCSP.truthTable_apply]
      congr 1; exact (BitString.equivFin varsR.length).symm_apply_apply vBit
    rw [← hget]
    simp only [extractRightTT, List.getElem_map, List.getElem_range, varsR, compMask, hlen, hscR]
  rw [hall idx hidx]
  simp only [T, ROFormula.eval, hTL_val, hTR_val]

/-- Shared restriction helper: if `T` is full read-once and `T.eval ∘ liftMask mMask w₀` depends on
every coordinate in `maskVars k mMask`, then it is itself full read-once. -/
private theorem isFullReadOnceFn_liftMask {k : ℕ} {T : ROFormula k} (hT_ro : T.IsFullReadOnce)
    (mMask : ℕ) (w₀ : BitString k) (hpos : 1 ≤ (maskVars k mMask).length)
    (hdep : ∀ r : Fin (maskVars k mMask).length,
      ∃ u : BitString (maskVars k mMask).length,
        T.eval (liftMask mMask w₀ u) ≠ T.eval (liftMask mMask w₀ (Function.update u r (!u r)))) :
    IsFullReadOnceFn (fun u => T.eval (liftMask mMask w₀ u)) := by
  set vs := maskVars k mMask
  have hnd_vs : vs.Nodup := List.nodup_range.filter _
  let keep : Fin k → Bool := fun i => mMask.testBit i.1
  obtain ⟨hev_r, hsub_r⟩ := T.restrict_spec keep w₀
  cases hres : T.restrict keep w₀ with
  | inl b =>
    exfalso
    obtain ⟨u, hu⟩ := hdep ⟨0, hpos⟩
    have h1 := hev_r (liftMask mMask w₀ u)
    have h2 := hev_r (liftMask mMask w₀ (Function.update u ⟨0, hpos⟩ (!u ⟨0, hpos⟩)))
    rw [hres, Sum.elim_inl] at h1 h2
    have h1' : (fun i => if keep i then liftMask mMask w₀ u i else w₀ i) = liftMask mMask w₀ u := by
      funext i; by_cases h : mMask.testBit i.1 = true <;> simp [keep, liftMask, h]
    have h2' : (fun i => if keep i then
        liftMask mMask w₀ (Function.update u ⟨0, hpos⟩ (!u ⟨0, hpos⟩)) i else w₀ i) =
        liftMask mMask w₀ (Function.update u ⟨0, hpos⟩ (!u ⟨0, hpos⟩)) := by
      funext i; by_cases h : mMask.testBit i.1 = true <;> simp [keep, liftMask, h]
    rw [h1'] at h1; rw [h2'] at h2
    exact hu (h1.symm.trans h2)
  | inr T' =>
    obtain ⟨hsub, hkeep⟩ := hsub_r T' hres
    let ψ : Fin k → Fin vs.length := fun i =>
      if h : mMask.testBit i.1 = true then
        ⟨vs.idxOf i.1, List.idxOf_lt_length_iff.mpr (by simp [vs, maskVars, i.2, h])⟩
      else ⟨0, hpos⟩
    have hψ_eq : ∀ u : BitString vs.length,
        (fun i => if keep i then u (ψ i) else w₀ i) = liftMask mMask w₀ u := fun u => by
      funext i; by_cases h : mMask.testBit i.1 = true <;> simp [keep, ψ, liftMask, vs, h]
    refine ⟨T'.mapVars ψ, ⟨?_, ?_⟩, fun u => ?_⟩
    · rw [ROFormula.vars_mapVars]
      refine (hsub.nodup hT_ro.1).map_on fun a ha b hb hab => ?_
      have hka : mMask.testBit a.1 = true := hkeep a ha
      have hkb : mMask.testBit b.1 = true := hkeep b hb
      dsimp only [ψ] at hab
      rw [dite_eq_left hka, dite_eq_left hkb] at hab
      simp only [Fin.mk.injEq] at hab
      have hgetA := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr
        (by simp [vs, maskVars, a.2, hka] : a.1 ∈ vs))
      have hgetB := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr
        (by simp [vs, maskVars, b.2, hkb] : b.1 ∈ vs))
      exact Fin.ext (hgetA.symm.trans (by simp [hab, hgetB]))
    · intro r
      rw [ROFormula.vars_mapVars, List.mem_map]
      have hr_lt : vs[r.1] < k := List.mem_range.mp (List.mem_filter.mp (List.getElem_mem r.2)).1
      have hr_bit : mMask.testBit vs[r.1] = true := (List.mem_filter.mp (List.getElem_mem r.2)).2
      set i₀ : Fin k := ⟨vs[r.1], hr_lt⟩
      have hψi₀ : ψ i₀ = r := by
        dsimp only [ψ, i₀]; rw [dite_eq_left hr_bit]
        exact Fin.ext (idxOf_getElem_of_nodup hnd_vs r.1 r.2)
      refine ⟨i₀, ?_, hψi₀⟩
      by_contra hnot
      obtain ⟨u, hu⟩ := hdep r
      have h1 := hev_r (fun i => u (ψ i))
      have h2 := hev_r (fun i => Function.update u r (!u r) (ψ i))
      rw [hres, Sum.elim_inr, hψ_eq] at h1 h2
      have heq_t' : T'.eval (fun i => u (ψ i)) =
          T'.eval (fun i => Function.update u r (!u r) (ψ i)) :=
        T'.eval_eq_of_agree fun j hj => by
          have hne : ψ j ≠ r := fun h => by
            have hkj : mMask.testBit j.1 = true := hkeep j hj
            dsimp only [ψ] at h; rw [dite_eq_left hkj] at h
            have hget := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr
              (by simp [vs, maskVars, j.2, hkj] : j.1 ∈ vs))
            have hj_eq : j = i₀ := Fin.ext (hget.symm.trans (by
              have hv := congrArg Fin.val h; dsimp only at hv; simp [hv, i₀]))
            exact hnot (hj_eq ▸ hj)
          simp [Function.update_of_ne hne]
      exact hu (h1.symm.trans (heq_t'.trans h2))
    · rw [ROFormula.eval_mapVars]
      have h1 := hev_r (fun i => u (ψ i))
      rw [hres, Sum.elim_inr, hψ_eq] at h1
      exact h1

/-- Shared dependency transfer: if `f` depends on all variables in `mMask` and factors as
`f(x) = op (f(x|_mMask, x₀|_cMask)) (f(x₀|_mMask, x|_cMask))`, then `f ∘ liftMask mMask w₀` depends
on every coordinate in `maskVars k mMask`. -/
private theorem dep_liftMask_of_split {k : ℕ} {f : BooleanFunction k} {op : Bool → Bool → Bool}
    {mMask x₀ : ℕ} (hm : mMask < 2 ^ k) (hx₀ : x₀ < 2 ^ k)
    (hndep : ∀ i : Fin k, ∃ x : BitString k, f x ≠ f (Function.update x i (!x i)))
    (hsplit : ∀ x (hx : x < 2 ^ k),
      f ((BitString.equivFin k).symm ⟨x, hx⟩) =
        op (f ((BitString.equivFin k).symm
              ⟨(x &&& mMask) ||| (x₀ &&& ((2 ^ k - 1) - mMask)),
                Nat.or_lt_two_pow (Nat.and_lt_two_pow _ hm)
                  (Nat.and_lt_two_pow _ (by have := Nat.two_pow_pos k; omega))⟩))
           (f ((BitString.equivFin k).symm
              ⟨(x₀ &&& mMask) ||| (x &&& ((2 ^ k - 1) - mMask)),
                Nat.or_lt_two_pow (Nat.and_lt_two_pow _ hm)
                  (Nat.and_lt_two_pow _ (by have := Nat.two_pow_pos k; omega))⟩))) :
    let w₀ := (BitString.equivFin k).symm ⟨x₀, hx₀⟩
    ∀ r : Fin (maskVars k mMask).length,
      ∃ u : BitString (maskVars k mMask).length,
        f (liftMask mMask w₀ u) ≠ f (liftMask mMask w₀ (Function.update u r (!u r))) := by
  intro w₀ r
  let cMask := (2 ^ k - 1) - mMask
  have hcm_lt : cMask < 2 ^ k := by dsimp only [cMask]; have := Nat.two_pow_pos k; omega
  let vs := maskVars k mMask
  obtain ⟨hnd, _, hlt, _, hm_iff, _, _⟩ := maskVars_props k mMask hm
  set i₀ : Fin k := ⟨vs[r.1], hlt _ (List.getElem_mem r.2)⟩
  have hi₀_m : mMask.testBit i₀.1 = true := (hm_iff i₀.1 i₀.2).mp (List.getElem_mem r.2)
  obtain ⟨x, hx⟩ := hndep i₀
  let u : BitString vs.length := fun r' => x ⟨vs[r'.1], hlt _ (List.getElem_mem r'.2)⟩
  refine ⟨u, ?_⟩
  set idx1 := (BitString.equivFin k x : ℕ)
  set idx2 := (BitString.equivFin k (Function.update x i₀ (!x i₀)) : ℕ)
  have h1 := hsplit idx1 (BitString.equivFin k x).isLt
  have h2 := hsplit idx2 (BitString.equivFin k (Function.update x i₀ (!x i₀))).isLt
  have hR_eq : (x₀ &&& mMask) ||| (idx1 &&& cMask) = (x₀ &&& mMask) ||| (idx2 &&& cMask) := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and]
    by_cases hj : j < k
    · by_cases hji : j = i₀.1
      · subst hji; simp [cMask, testBit_sub_one_two_pow k mMask _ hm, hi₀_m]
      · have hne_fin : (⟨j, hj⟩ : Fin k) ≠ i₀ := fun h => hji (congrArg Fin.val h)
        simp [cMask, idx1, idx2, testBit_val_equivFin, hj, Function.update_of_ne hne_fin]
    · simp [cMask, testBit_sub_one_two_pow k mMask j hm, hj]
  have hL1 : (idx1 &&& mMask) ||| (x₀ &&& cMask) =
    (BitString.equivFin k (liftMask mMask w₀ u) : ℕ) := by
    rw [val_equivFin_liftMask mMask hm hx₀ u]
    have hx1 : (BitString.equivFin k).symm ⟨idx1, (BitString.equivFin k x).isLt⟩ = x :=
      (BitString.equivFin k).symm_apply_apply x
    have hsc := scatterIdx_gather_eq_and mMask hm (BitString.equivFin k x).isLt
    simpa [u, hx1] using congrArg (· ||| (x₀ &&& cMask)) hsc.symm
  have hL2 : (idx2 &&& mMask) ||| (x₀ &&& cMask) =
      (BitString.equivFin k (liftMask mMask w₀ (Function.update u r (!u r))) : ℕ) := by
    rw [val_equivFin_liftMask mMask hm hx₀]
    have hx2 : (BitString.equivFin k).symm
        ⟨idx2, (BitString.equivFin k (Function.update x i₀ (!x i₀))).isLt⟩ =
        Function.update x i₀ (!x i₀) := (BitString.equivFin k).symm_apply_apply _
    have hsc := scatterIdx_gather_eq_and mMask hm
      (BitString.equivFin k (Function.update x i₀ (!x i₀))).isLt
    have hu_eq : (fun r' : Fin vs.length =>
        Function.update x i₀ (!x i₀) ⟨vs[r'.1], hlt _ (List.getElem_mem r'.2)⟩) =
        Function.update u r (!u r) := by
      funext r'
      by_cases hrr' : r' = r
      · subst hrr'; simp [u, i₀]
      · have hne : (⟨vs[r'.1], hlt _ (List.getElem_mem r'.2)⟩ : Fin k) ≠ i₀ := fun h =>
          hrr' (List.nodup_iff_injective_getElem.mp hnd (congrArg Fin.val h))
        simp [u, Function.update_of_ne hne, Function.update_of_ne hrr']
    have hsc' : scatterIdx vs (BitString.equivFin vs.length (Function.update u r (!u r)) : ℕ) =
        idx2 &&& mMask := by
      dsimp only [vs] at hu_eq ⊢
      simpa [idx2, hx2, hu_eq] using hsc
    rw [hsc']
  intro heq
  apply hx
  have hf1 : f x = f ((BitString.equivFin k).symm ⟨idx1, (BitString.equivFin k x).isLt⟩) := by
    simp [idx1]
  have hf2 : f (Function.update x i₀ (!x i₀)) =
      f ((BitString.equivFin k).symm
        ⟨idx2, (BitString.equivFin k (Function.update x i₀ (!x i₀))).isLt⟩) := by
    simp [idx2]
  rw [hf1, hf2, h1, h2]
  have hargR : (⟨(x₀ &&& mMask) ||| (idx1 &&& cMask),
      Nat.or_lt_two_pow (Nat.and_lt_two_pow _ hm) (Nat.and_lt_two_pow _ hcm_lt)⟩ :
      Fin (2 ^ k)) = ⟨(x₀ &&& mMask) ||| (idx2 &&& cMask),
      Nat.or_lt_two_pow (Nat.and_lt_two_pow _ hm) (Nat.and_lt_two_pow _ hcm_lt)⟩ :=
    Fin.ext hR_eq
  rw [hargR]
  congr 1
  have hargL1 : (⟨(idx1 &&& mMask) ||| (x₀ &&& cMask),
      Nat.or_lt_two_pow (Nat.and_lt_two_pow _ hm) (Nat.and_lt_two_pow _ hcm_lt)⟩ :
      Fin (2 ^ k)) = BitString.equivFin k (liftMask mMask w₀ u) := Fin.ext hL1
  have hargL2 : (⟨(idx2 &&& mMask) ||| (x₀ &&& cMask),
      Nat.or_lt_two_pow (Nat.and_lt_two_pow _ hm) (Nat.and_lt_two_pow _ hcm_lt)⟩ :
      Fin (2 ^ k)) = BitString.equivFin k (liftMask mMask w₀ (Function.update u r (!u r))) :=
    Fin.ext hL2
  rw [hargL1, hargL2, Equiv.symm_apply_apply, Equiv.symm_apply_apply, heq]

/-- Key single-step completeness: if `tt` is full read-once on `k ≥ 2` variables, then `findSplit`
succeeds AND the resulting left and right sub-truth-tables are BOTH full read-once! -/
private theorem split_of_isFullReadOnceBits {k : ℕ} (hk : 2 ≤ k) {tt : List Bool}
    (hro : IsFullReadOnceBits k tt) :
    ∃ (isAnd : Bool) (mask x₀ : ℕ),
      findSplit tt = some (isAnd, mask) ∧
      1 ≤ mask ∧ mask < 2 ^ k - 1 ∧
      (List.range tt.length).find? (fun x => tt.getD x false == isAnd) = some x₀ ∧
      IsFullReadOnceBits (extractLeftTT k tt mask x₀).1 (extractLeftTT k tt mask x₀).2 ∧
      IsFullReadOnceBits (extractRightTT k tt mask x₀).1 (extractRightTT k tt mask x₀).2 := by
  obtain ⟨_, hlen, f, hfeq, T, hT_ro, hT_ev⟩ := hro
  have hT_len : T.vars.length = k := T.vars_length_of_isFullReadOnce hT_ro
  obtain ⟨isAnd0, l0, r0, hbin0, hvars0⟩ := T.exists_top_bin (by omega)
  have hnd_lr : l0.vars.Nodup ∧ r0.vars.Nodup ∧ ∀ a ∈ l0.vars, ∀ b ∈ r0.vars, a ≠ b := by
    have := hT_ro.1; rw [← hvars0, List.nodup_append] at this; exact this
  let mask0 : ℕ := (BitString.equivFin k (fun i => decide (i ∈ l0.vars)) : ℕ)
  have hmask0_lt : mask0 < 2 ^ k := (BitString.equivFin k _).isLt
  have hmask0_bit : ∀ i : Fin k, mask0.testBit i.1 = decide (i ∈ l0.vars) := fun i => by
    simp [mask0, testBit_val_equivFin, i.2]
  have hmask0_pos : 1 ≤ mask0 := by
    by_contra h0
    have hm0 : mask0 = 0 := by omega
    have hlp := l0.vars_length_pos
    have hmem : l0.vars[0]'(by omega) ∈ l0.vars := List.getElem_mem (by omega)
    have hb := hmask0_bit (l0.vars[0]'(by omega))
    simp [hm0, hmem] at hb
  have hmask0_lt1 : mask0 < 2 ^ k - 1 := by
    by_contra hge
    have hm1 : mask0 = 2 ^ k - 1 := by omega
    have hrp := r0.vars_length_pos
    have hmem : r0.vars[0]'(by omega) ∈ r0.vars := List.getElem_mem (by omega)
    have hnot : r0.vars[0]'(by omega) ∉ l0.vars := fun h => hnd_lr.2.2 _ h _ hmem rfl
    have hb := hmask0_bit (r0.vars[0]'(by omega))
    have htb : (2 ^ k - 1).testBit (r0.vars[0]'(by omega)).1 = true := by
      have h := testBit_sub_one_two_pow k 0 (r0.vars[0]'(by omega)).1 (Nat.two_pow_pos k)
      rw [Nat.sub_zero, Nat.zero_testBit, Bool.not_false, Bool.and_true] at h
      rw [h, decide_eq_true_eq]; exact (r0.vars[0]'(by omega)).2
    rw [hm1, htb] at hb; simp [hnot] at hb
  have hNpos : tt.length ≠ 0 := by rw [hlen]; exact Nat.ne_of_gt (Nat.two_pow_pos k)
  have hchk0 : checkSplit tt isAnd0 mask0 = true := by
    obtain ⟨x_wit, hx_wit⟩ := (T.depends_and_surjective hT_ro.1).2 isAnd0
    have hfind_some : ((List.range tt.length).find? (fun x => tt.getD x false == isAnd0)).isSome =
        true := by
      rw [List.find?_isSome]
      refine ⟨(BitString.equivFin k x_wit : ℕ),
        List.mem_range.mpr (by rw [hlen]; exact (BitString.equivFin k x_wit).isLt), ?_⟩
      rw [hfeq, truthTableBits_getD f (BitString.equivFin k x_wit).isLt,
        Equiv.symm_apply_apply, ← hT_ev, hx_wit, beq_self_eq_true]
    obtain ⟨x₀, hx₀⟩ := Option.isSome_iff_exists.mp hfind_some
    have hx₀_lt : x₀ < 2 ^ k := by
      have := List.mem_of_find?_eq_some hx₀; rw [List.mem_range, hlen] at this; exact this
    have hx₀_val : T.eval ((BitString.equivFin k).symm ⟨x₀, hx₀_lt⟩) = isAnd0 := by
      have hp := List.find?_some hx₀
      rw [hfeq, truthTableBits_getD f hx₀_lt, ← hT_ev] at hp; simpa using hp
    set w₀ := (BitString.equivFin k).symm ⟨x₀, hx₀_lt⟩
    have hl0_w₀ : l0.eval w₀ = isAnd0 ∧ r0.eval w₀ = isAnd0 := by
      rw [hbin0 w₀] at hx₀_val
      cases isAnd0 <;> cases hl : l0.eval w₀ <;> cases hr : r0.eval w₀ <;> simp_all [combineOp]
    unfold checkSplit
    simp only [beq_iff_eq, hNpos, ↓reduceIte, hx₀]
    rw [List.all_eq_true]; intro x hx
    have hx_lt : x < 2 ^ k := by rw [List.mem_range, hlen] at hx; exact hx
    set wx := (BitString.equivFin k).symm ⟨x, hx_lt⟩
    set cm := (2 ^ k - 1) - mask0
    have hxL_lt : (x &&& mask0) ||| (x₀ &&& cm) < 2 ^ k :=
      Nat.or_lt_two_pow (Nat.and_lt_two_pow _ hmask0_lt) (Nat.and_lt_two_pow _ (by omega))
    have hxR_lt : (x₀ &&& mask0) ||| (x &&& cm) < 2 ^ k :=
      Nat.or_lt_two_pow (Nat.and_lt_two_pow _ hmask0_lt) (Nat.and_lt_two_pow _ (by omega))
    simp only [hlen, beq_iff_eq]
    rw [show min (2 ^ k) ((x &&& mask0) ||| (x₀ &&& cm)) = (x &&& mask0) ||| (x₀ &&& cm) by omega,
      show min (2 ^ k) ((x₀ &&& mask0) ||| (x &&& cm)) = (x₀ &&& mask0) ||| (x &&& cm) by omega,
      hfeq, truthTableBits_getD f hx_lt, truthTableBits_getD f hxL_lt,
      truthTableBits_getD f hxR_lt, ← hT_ev, ← hT_ev, ← hT_ev, hbin0, hbin0, hbin0]
    have hl_xL : l0.eval ((BitString.equivFin k).symm ⟨_, hxL_lt⟩) = l0.eval wx :=
      l0.eval_eq_of_agree fun i hi => by
        dsimp only [wx]; rw [equivFin_symm_apply, equivFin_symm_apply]
        simp [cm, Nat.testBit_or, Nat.testBit_and, hmask0_bit i, hi,
          testBit_sub_one_two_pow k mask0 i.1 hmask0_lt, i.2]
    have hr_xL : r0.eval ((BitString.equivFin k).symm ⟨_, hxL_lt⟩) = isAnd0 := by
      rw [← hl0_w₀.2]; exact r0.eval_eq_of_agree fun i hi => by
        have hnot : i ∉ l0.vars := fun h => hnd_lr.2.2 _ h _ hi rfl
        dsimp only [w₀]; rw [equivFin_symm_apply, equivFin_symm_apply]
        simp [cm, Nat.testBit_or, Nat.testBit_and, hmask0_bit i, hnot,
          testBit_sub_one_two_pow k mask0 i.1 hmask0_lt, i.2]
    have hl_xR : l0.eval ((BitString.equivFin k).symm ⟨_, hxR_lt⟩) = isAnd0 := by
      rw [← hl0_w₀.1]; exact l0.eval_eq_of_agree fun i hi => by
        dsimp only [w₀]; rw [equivFin_symm_apply, equivFin_symm_apply]
        simp [cm, Nat.testBit_or, Nat.testBit_and, hmask0_bit i, hi,
          testBit_sub_one_two_pow k mask0 i.1 hmask0_lt, i.2]
    have hr_xR : r0.eval ((BitString.equivFin k).symm ⟨_, hxR_lt⟩) = r0.eval wx :=
      r0.eval_eq_of_agree fun i hi => by
        have hnot : i ∉ l0.vars := fun h => hnd_lr.2.2 _ h _ hi rfl
        dsimp only [wx]; rw [equivFin_symm_apply, equivFin_symm_apply]
        simp [cm, Nat.testBit_or, Nat.testBit_and, hmask0_bit i, hnot,
          testBit_sub_one_two_pow k mask0 i.1 hmask0_lt, i.2]
    rw [hl_xL, hr_xL, hl_xR, hr_xR]
    cases isAnd0 <;> cases l0.eval wx <;> cases r0.eval wx <;> rfl
  have hfind_some : (findSplit tt).isSome = true := by
    have hmem_m0 : mask0 ∈ (List.range (tt.length - 1)).drop 1 :=
      mem_drop_one_range_iff.mpr ⟨hmask0_pos, by omega⟩
    unfold findSplit; dsimp only
    cases h1 : ((List.range (tt.length - 1)).drop 1).find? (fun m => checkSplit tt true m) with
    | some _ => simp
    | none =>
      cases h2 : ((List.range (tt.length - 1)).drop 1).find? (fun m => checkSplit tt false m) with
      | some _ => simp
      | none =>
        exfalso; cases isAnd0
        · exact absurd (List.find?_eq_none.mp h2 mask0 hmem_m0) (by simp [hchk0])
        · exact absurd (List.find?_eq_none.mp h1 mask0 hmem_m0) (by simp [hchk0])
  obtain ⟨⟨isAnd, mask⟩, hfs⟩ := Option.isSome_iff_exists.mp hfind_some
  obtain ⟨hmask1, hmask2', hchk⟩ := findSplit_some_spec hfs
  have hmask2 : mask < 2 ^ k - 1 := by omega
  have hmask_lt : mask < 2 ^ k := by omega
  have hx₀_ex : ∃ x₀, (List.range tt.length).find? (fun x => tt.getD x false == isAnd) =
      some x₀ := by
    unfold checkSplit at hchk
    simp only [beq_iff_eq, hNpos, ↓reduceIte] at hchk
    cases hf : (List.range tt.length).find? (fun x => tt.getD x false == isAnd) with
    | none => rw [hf] at hchk; simp at hchk
    | some x₀ => exact ⟨x₀, rfl⟩
  obtain ⟨x₀, hx₀⟩ := hx₀_ex
  have hx₀_lt : x₀ < 2 ^ k := by
    have := List.mem_of_find?_eq_some hx₀; rw [List.mem_range, hlen] at this; exact this
  set compMask := (2 ^ k - 1) - mask
  have hcm_lt : compMask < 2 ^ k := by dsimp only [compMask]; omega
  have hall : ∀ x (hx : x < 2 ^ k),
      T.eval ((BitString.equivFin k).symm ⟨x, hx⟩) = combineOp isAnd
        (T.eval ((BitString.equivFin k).symm
          ⟨(x &&& mask) ||| (x₀ &&& ((2 ^ k - 1) - mask)),
            Nat.or_lt_two_pow (Nat.and_lt_two_pow _ hmask_lt) (Nat.and_lt_two_pow _ hcm_lt)⟩))
        (T.eval ((BitString.equivFin k).symm
          ⟨(x₀ &&& mask) ||| (x &&& ((2 ^ k - 1) - mask)),
            Nat.or_lt_two_pow (Nat.and_lt_two_pow _ hmask_lt) (Nat.and_lt_two_pow _ hcm_lt)⟩)) := by
    unfold checkSplit at hchk
    simp only [beq_iff_eq, hNpos, ↓reduceIte, hx₀] at hchk
    rw [List.all_eq_true] at hchk
    intro x hx
    have h := hchk x (List.mem_range.mpr (hlen ▸ hx))
    have hL_lt : (x &&& mask) ||| (x₀ &&& compMask) < 2 ^ k :=
      Nat.or_lt_two_pow (Nat.and_lt_two_pow _ hmask_lt) (Nat.and_lt_two_pow _ hcm_lt)
    have hR_lt : (x₀ &&& mask) ||| (x &&& compMask) < 2 ^ k :=
      Nat.or_lt_two_pow (Nat.and_lt_two_pow _ hmask_lt) (Nat.and_lt_two_pow _ hcm_lt)
    simp only [hlen, beq_iff_eq] at h
    rw [Nat.min_eq_right hL_lt.le, Nat.min_eq_right hR_lt.le, hfeq,
      truthTableBits_getD f hx, truthTableBits_getD f hL_lt, truthTableBits_getD f hR_lt,
      ← hT_ev, ← hT_ev, ← hT_ev] at h
    exact h
  have hall_comm : ∀ x (hx : x < 2 ^ k),
      T.eval ((BitString.equivFin k).symm ⟨x, hx⟩) =
        (fun a b => combineOp isAnd b a)
          (T.eval ((BitString.equivFin k).symm
            ⟨(x &&& compMask) ||| (x₀ &&& ((2 ^ k - 1) - compMask)),
              Nat.or_lt_two_pow (Nat.and_lt_two_pow _ hcm_lt)
                (Nat.and_lt_two_pow _ (by dsimp only [compMask]; omega))⟩))
          (T.eval ((BitString.equivFin k).symm
            ⟨(x₀ &&& compMask) ||| (x &&& ((2 ^ k - 1) - compMask)),
              Nat.or_lt_two_pow (Nat.and_lt_two_pow _ hcm_lt)
                (Nat.and_lt_two_pow _ (by dsimp only [compMask]; omega))⟩)) := fun x hx => by
    have hcm2 : (2 ^ k - 1) - compMask = mask := by dsimp only [compMask]; omega
    have h1 := hall x hx
    have ha1 : (x &&& compMask) ||| (x₀ &&& ((2 ^ k - 1) - compMask)) =
        (x₀ &&& mask) ||| (x &&& compMask) := by rw [hcm2, Nat.or_comm]
    have ha2 : (x₀ &&& compMask) ||| (x &&& ((2 ^ k - 1) - compMask)) =
        (x &&& mask) ||| (x₀ &&& compMask) := by rw [hcm2, Nat.or_comm]
    rw [h1]
    congr 1
    · exact congrArg (fun z => T.eval ((BitString.equivFin k).symm z)) (Fin.ext ha2).symm
    · exact congrArg (fun z => T.eval ((BitString.equivFin k).symm z)) (Fin.ext ha1).symm
  obtain ⟨_, _, _, _, _, _, hlenLR⟩ := maskVars_props k mask hmask_lt
  obtain ⟨hLpos, hRpos⟩ := maskVars_nonempty_of_proper hmask1 hmask2
  set w₀ : BitString k := (BitString.equivFin k).symm ⟨x₀, hx₀_lt⟩
  have hdepL := dep_liftMask_of_split (op := combineOp isAnd) hmask_lt hx₀_lt
    (nonDegenerate_of_roFormula hT_ro) hall
  have hdepR := dep_liftMask_of_split (op := fun a b => combineOp isAnd b a) hcm_lt hx₀_lt
    (nonDegenerate_of_roFormula hT_ro) hall_comm
  have hL_le : (maskVars k mask).length ≤ k := by omega
  have hR_le : (maskVars k compMask).length ≤ k := by dsimp only [compMask]; omega
  have h2L_le : 2 ^ (maskVars k mask).length ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hL_le
  have h2R_le : 2 ^ (maskVars k compMask).length ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hR_le
  refine ⟨isAnd, mask, x₀, hfs, hmask1, hmask2, hx₀, ?_, ?_⟩
  · refine ⟨hLpos, by simp [extractLeftTT, hlen, Nat.min_eq_right h2L_le],
      fun u => T.eval (liftMask mask w₀ u), ?_,
      isFullReadOnceFn_liftMask hT_ro mask w₀ hLpos hdepL⟩
    refine List.ext_getElem (by simp [extractLeftTT, hlen, Nat.min_eq_right h2L_le,
      truthTableBits_length]) fun u h1 h2 => ?_
    have hu : u < 2 ^ (maskVars k mask).length := by
      simpa [extractLeftTT, hlen, Nat.min_eq_right h2L_le] using h1
    simp only [extractLeftTT, List.getElem_map, List.getElem_range, truthTableBits,
      List.getElem_ofFn]
    set uBit := (BitString.equivFin (maskVars k mask).length).symm ⟨u, hu⟩
    have hvu : (BitString.equivFin k (liftMask mask w₀ uBit) : ℕ) =
        scatterIdx (maskVars k mask) u ||| (x₀ &&& compMask) := by
      simpa [uBit] using val_equivFin_liftMask mask hmask_lt hx₀_lt uBit
    have hlt_sc : scatterIdx (maskVars k mask) u ||| (x₀ &&& compMask) < 2 ^ k := by
      rw [← hvu]; exact (BitString.equivFin k _).isLt
    rw [hlen, Nat.min_eq_right hlt_sc.le, hfeq, truthTableBits_getD f hlt_sc, ← hT_ev]
    congr 1; apply (BitString.equivFin k).injective
    exact Fin.ext (by dsimp only [uBit] at hvu; simpa using hvu.symm)
  · have hcm2 : (2 ^ k - 1) - compMask = mask := by omega
    have hR1 : (extractRightTT k tt mask x₀).1 = (maskVars k compMask).length := by
      simp [extractRightTT, hlen, compMask]
    rw [hR1]
    refine ⟨hRpos, by simp [extractRightTT, hlen, compMask, Nat.min_eq_right h2R_le],
      fun v => T.eval (liftMask compMask w₀ v), ?_,
      isFullReadOnceFn_liftMask hT_ro compMask w₀ hRpos hdepR⟩
    refine List.ext_getElem (by simp [extractRightTT, hlen, compMask, Nat.min_eq_right h2R_le,
      truthTableBits_length]) fun v h1 h2 => ?_
    have hv : v < 2 ^ (maskVars k compMask).length := by
      simpa [extractRightTT, hlen, compMask, Nat.min_eq_right h2R_le] using h1
    simp only [extractRightTT, List.getElem_map, List.getElem_range, truthTableBits,
      List.getElem_ofFn, hlen, compMask]
    set vBit := (BitString.equivFin (maskVars k compMask).length).symm ⟨v, hv⟩
    have hvv : (BitString.equivFin k (liftMask compMask w₀ vBit) : ℕ) =
        (x₀ &&& mask) ||| scatterIdx (maskVars k compMask) v := by
      have := val_equivFin_liftMask compMask hcm_lt hx₀_lt vBit
      simpa [vBit, hcm2, Nat.or_comm] using this
    have hlt_sc : (x₀ &&& mask) ||| scatterIdx (maskVars k compMask) v < 2 ^ k := by
      rw [← hvv]; exact (BitString.equivFin k _).isLt
    rw [Nat.min_eq_right hlt_sc.le, hfeq, truthTableBits_getD f hlt_sc, ← hT_ev]
    congr 1; apply (BitString.equivFin k).injective
    exact Fin.ext (by dsimp only [vBit] at hvv; simpa using hvv.symm)

/-- Potential function decreasing by `1` on every valid worklist step. -/
private def wlPotential (wl : List (ℕ × List Bool)) : ℕ :=
  (wl.map fun p => 2 * p.1 - 1).sum

private theorem roStep_iterate_false :
    ∀ t : ℕ, roStep^[t] (false, []) = (false, []) := by
  intro t; induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih]; rfl

private theorem roStep_iterate_done :
    ∀ t : ℕ, roStep^[t] (true, []) = (true, []) := by
  intro t; induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih]; rfl

private theorem isFullReadOnceBits_one_iff {tt : List Bool} (hlen : tt.length = 2) :
    (tt.getD 0 false != tt.getD 1 false) = true ↔ IsFullReadOnceBits 1 tt := by
  constructor
  · intro hne
    have hbne : tt.getD 0 false ≠ tt.getD 1 false := by simpa using hne
    refine ⟨le_rfl, by simpa using hlen,
      fun x => if x 0 then tt.getD 1 false else tt.getD 0 false, ?_, ?_⟩
    · refine List.ext_getElem (by rw [hlen, truthTableBits_length]; simp) fun idx h1 h2 => ?_
      have hidx2 : idx < 2 := by omega
      rw [← List.getD_eq_getElem tt false h1]
      simp only [truthTableBits, List.getElem_ofFn, MCSP.truthTable_apply]
      interval_cases idx
      · have hb0 : ((BitString.equivFin 1).symm 0) 0 = false := by rw [equivFin_symm_apply]; simp
        simp [hb0]
      · have hb1 : ((BitString.equivFin 1).symm 1) 0 = true := by rw [equivFin_symm_apply]; simp
        simp [hb1]
    · cases h0 : tt.getD 0 false with
      | false =>
        have h1 : tt.getD 1 false = true := by cases h1' : tt.getD 1 false <;> simp_all
        exact ⟨.var 0, ⟨by simp [ROFormula.vars], fun i => by fin_cases i; simp [ROFormula.vars]⟩,
          fun x => by rw [h1]; cases x 0 <;> simp [ROFormula.eval]⟩
      | true =>
        have h1 : tt.getD 1 false = false := by cases h1' : tt.getD 1 false <;> simp_all
        exact ⟨.not (.var 0),
          ⟨by simp [ROFormula.vars], fun i => by fin_cases i; simp [ROFormula.vars]⟩,
          fun x => by rw [h1]; cases x 0 <;> simp [ROFormula.eval]⟩
  · rintro ⟨_, _, f, hfeq, T, hT_ro, hT_ev⟩
    obtain ⟨x, hx⟩ := nonDegenerate_of_roFormula hT_ro 0
    have hne : f (fun _ => false) ≠ f (fun _ => true) := by
      have hupd0 : Function.update x 0 (!x 0) = fun _ => !x 0 := by
        funext i; fin_cases i; simp
      have hx0 : x = fun _ => x 0 := by funext i; fin_cases i; rfl
      rw [hT_ev, hT_ev, hupd0] at hx
      cases hxv : x 0 <;> rw [hx0, hxv] at hx
      · exact hx
      · exact hx.symm
    have h0v : tt.getD 0 false = f (fun _ => false) := by
      rw [hfeq, truthTableBits_getD f (by omega)]
      congr 1; funext i; fin_cases i; rw [equivFin_symm_apply]; simp
    have h1v : tt.getD 1 false = f (fun _ => true) := by
      rw [hfeq, truthTableBits_getD f (by omega)]
      congr 1; funext i; fin_cases i; rw [equivFin_symm_apply]; simp
    rw [h0v, h1v]; simpa using hne

private theorem roStep_iterate_iff :
    ∀ (t : ℕ) (wl : List (ℕ × List Bool)),
      (∀ p ∈ wl, 1 ≤ p.1 ∧ p.2.length = 2 ^ p.1) →
      wlPotential wl ≤ t →
      (((roStep^[t] (true, wl)).1 && (roStep^[t] (true, wl)).2.isEmpty) = true ↔
        ∀ p ∈ wl, IsFullReadOnceBits p.1 p.2) := by
  intro t
  induction t with
  | zero =>
    intro wl hwf hpot
    cases wl with
    | nil => simp
    | cons p rest =>
      exfalso
      have hp1 : 1 ≤ p.1 := (hwf p (List.mem_cons_self ..)).1
      simp only [wlPotential, List.map_cons, List.sum_cons] at hpot; omega
  | succ t ih =>
    intro wl hwf hpot
    cases wl with
    | nil =>
      rw [Function.iterate_succ_apply]
      have h0 : roStep (true, []) = (true, []) := rfl
      rw [h0, roStep_iterate_done]; simp
    | cons p rest =>
      rcases p with ⟨k, tt⟩
      have hk1 : 1 ≤ k := (hwf (k, tt) (List.mem_cons_self ..)).1
      have hlen : tt.length = 2 ^ k := (hwf (k, tt) (List.mem_cons_self ..)).2
      have hwf_rest : ∀ q ∈ rest, 1 ≤ q.1 ∧ q.2.length = 2 ^ q.1 := fun q hq =>
        hwf q (List.mem_cons_of_mem _ hq)
      rw [Function.iterate_succ_apply]
      by_cases hk_le1 : k ≤ 1
      · have hk_eq1 : k = 1 := by omega
        subst hk_eq1
        have hstep : roStep (true, (1, tt) :: rest) =
            if tt.getD 0 false != tt.getD 1 false then (true, rest) else (false, []) := by
          simp [roStep]
        rw [hstep]
        have h1_iff := isFullReadOnceBits_one_iff (by simpa using hlen)
        by_cases hne : (tt.getD 0 false != tt.getD 1 false) = true
        · have hpot' : wlPotential rest ≤ t := by
            simp only [wlPotential, List.map_cons, List.sum_cons] at hpot ⊢; omega
          rw [ite_eq_left hne, ih rest hwf_rest hpot']
          exact ⟨fun h q hq => by
            rcases List.mem_cons.mp hq with rfl | hqr
            · exact h1_iff.mp hne
            · exact h q hqr, fun h q hq => h q (List.mem_cons_of_mem _ hq)⟩
        · rw [ite_eq_right hne, roStep_iterate_false]
          simp only [Bool.false_and, Bool.false_eq_true, false_iff, not_forall]
          exact ⟨(1, tt), List.mem_cons_self .., fun h => hne (h1_iff.mpr h)⟩
      · have hk2 : 2 ≤ k := by omega
        cases hfs : findSplit tt with
        | none =>
          have hstep : roStep (true, (k, tt) :: rest) = (false, []) := by
            simp [roStep, show ¬(k ≤ 1) by omega, hfs]
          rw [hstep, roStep_iterate_false]
          simp only [Bool.false_and, Bool.false_eq_true, false_iff, not_forall]
          refine ⟨(k, tt), List.mem_cons_self .., fun h => ?_⟩
          obtain ⟨_, _, _, hfs', _⟩ := split_of_isFullReadOnceBits hk2 h
          rw [hfs] at hfs'; cases hfs'
        | some sp =>
          rcases sp with ⟨isAnd, mask⟩
          obtain ⟨hmask1, hmask2', hchk⟩ := findSplit_some_spec hfs
          have hmask2 : mask < 2 ^ k - 1 := by omega
          have hNpos : tt.length ≠ 0 := by rw [hlen]; exact Nat.ne_of_gt (Nat.two_pow_pos k)
          have hx₀_ex : ∃ x₀, (List.range tt.length).find? (fun x => tt.getD x false == isAnd) =
              some x₀ := by
            unfold checkSplit at hchk
            simp only [beq_iff_eq, hNpos, ↓reduceIte] at hchk
            cases hf : (List.range tt.length).find? (fun x => tt.getD x false == isAnd) with
            | none => rw [hf] at hchk; simp at hchk
            | some x₀ => exact ⟨x₀, rfl⟩
          obtain ⟨x₀, hx₀⟩ := hx₀_ex
          have hstep : roStep (true, (k, tt) :: rest) =
              (true, extractLeftTT k tt mask x₀ :: extractRightTT k tt mask x₀ :: rest) := by
            simp only [roStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons,
              List.headD_cons, List.tail_cons, show ¬(k ≤ 1) by omega, hfs, hx₀]
          rw [hstep]
          obtain ⟨_, _, _, _, _, _, hlenLR⟩ := maskVars_props k mask (by omega)
          obtain ⟨hLpos, hRpos⟩ := maskVars_nonempty_of_proper hmask1 hmask2
          have h2L_le : 2 ^ (maskVars k mask).length ≤ 2 ^ k :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have h2R_le : 2 ^ (maskVars k ((2 ^ k - 1) - mask)).length ≤ 2 ^ k :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have hwf' : ∀ q ∈ extractLeftTT k tt mask x₀ :: extractRightTT k tt mask x₀ :: rest,
              1 ≤ q.1 ∧ q.2.length = 2 ^ q.1 := by
            intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨hLpos, by simp [extractLeftTT, hlen, Nat.min_eq_right h2L_le]⟩
            · rcases List.mem_cons.mp hq with rfl | hq
              · exact ⟨by simpa [extractRightTT, hlen] using hRpos,
                  by simp [extractRightTT, hlen, Nat.min_eq_right h2R_le]⟩
              · exact hwf_rest q hq
          have hpot' :
              wlPotential (extractLeftTT k tt mask x₀ :: extractRightTT k tt mask x₀ :: rest) ≤
                t := by
            simp only [wlPotential, List.map_cons, List.sum_cons, extractLeftTT, extractRightTT,
              hlen] at hpot ⊢
            omega
          rw [ih _ hwf' hpot']
          constructor
          · intro hall' q hq
            rcases List.mem_cons.mp hq with rfl | hqr
            · exact isFullReadOnceBits_of_split hk2 hlen hmask1 hmask2 hchk hx₀
                (hall' _ (List.mem_cons_self ..))
                (hall' _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
            · exact hall' q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hqr))
          · intro hall' q hq
            have hro_k := hall' (k, tt) (List.mem_cons_self ..)
            obtain ⟨isAnd', mask', x₀', hfs', _, _, hx₀', hL', hR'⟩ :=
              split_of_isFullReadOnceBits hk2 hro_k
            rw [hfs, Option.some.injEq, Prod.mk.injEq] at hfs'
            obtain ⟨rfl, rfl⟩ := hfs'
            rw [hx₀, Option.some.injEq] at hx₀'; subst hx₀'
            rcases List.mem_cons.mp hq with rfl | hq
            · exact hL'
            · rcases List.mem_cons.mp hq with rfl | hq
              · exact hR'
              · exact hall' q (List.mem_cons_of_mem _ hq)

/-- **Exact soundness and completeness of `isReadOnce`**: `isReadOnce k tt = true` iff `1 ≤ k`,
`tt.length = 2 ^ k`, and `tt` is the truth table of a full read-once De Morgan formula on `k`
variables. -/
theorem isReadOnce_eq_true_iff (k : ℕ) (tt : List Bool) :
    isReadOnce k tt = true ↔ IsFullReadOnceBits k tt := by
  unfold isReadOnce
  by_cases hguard : (decide (1 ≤ k) && (k == Nat.clog 2 tt.length) &&
      (2 ^ Nat.clog 2 tt.length == tt.length)) = true
  · rw [ite_eq_left hguard]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hguard
    obtain ⟨⟨hk1, hklog⟩, hpow⟩ := hguard
    have hlen : tt.length = 2 ^ k := by rw [hklog, hpow]
    have hwf : ∀ p ∈ [(k, tt)], 1 ≤ p.1 ∧ p.2.length = 2 ^ p.1 := by
      intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact ⟨hk1, hlen⟩
    have hpot : wlPotential [(k, tt)] ≤ 2 * k := by simp [wlPotential]
    simpa using roStep_iterate_iff (2 * k) [(k, tt)] hwf hpot
  · rw [ite_eq_right hguard]
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨hk1, hlen, _⟩
    apply hguard
    have hclog : Nat.clog 2 tt.length = k := by rw [hlen]; exact Nat.clog_pow 2 k (by omega)
    rw [hclog, hlen]; simp [hk1]

/-- Specialization of `isReadOnce_eq_true_iff` to `truthTableBits f` (`1 ≤ k`). -/
theorem isReadOnce_truthTableBits_iff {k : ℕ} (hk : 1 ≤ k) (f : BooleanFunction k) :
    isReadOnce k (truthTableBits f) = true ↔ IsFullReadOnceFn f := by
  rw [isReadOnce_eq_true_iff]
  constructor
  · rintro ⟨_, _, g, hfg, hro⟩
    have hEq : g = f := by
      funext x
      have h1 := truthTableBits_getD g (BitString.equivFin k x).isLt
      have h2 := truthTableBits_getD f (BitString.equivFin k x).isLt
      rw [← hfg] at h1
      simpa using h1.symm.trans h2
    exact hEq ▸ hro
  · intro hro
    exact ⟨hk, truthTableBits_length f, f, rfl, hro⟩

end CslibFrontier.Circuits.Boolean
