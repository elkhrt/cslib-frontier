/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.NNReal.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Boolean Conjunctions and Conical Juntas

This module defines Boolean conjunctions, conical juntas (finite nonnegative real linear
combinations of conjunctions), exact conical junta degree `conicalJuntaDeg`, and `ε`-approximate
conical junta degree `approxConicalJuntaDeg`, together with closure properties, partition-of-unity
identities for conjunctions, and basic degree inequalities.
-/

public section

namespace CslibFrontier.Logics.Propositional.Algebraic

/-- A Boolean conjunction requiring every variable in `pos` to be `true` and every variable in
`neg` to be `false`, with `pos` and `neg` disjoint. -/
@[ext]
structure Conjunction (V : Type*) where
  /-- Variables required to be `true`. -/
  pos : Finset V
  /-- Variables required to be `false`. -/
  neg : Finset V
  /-- Positive and negative variable sets are disjoint. -/
  disjoint : Disjoint pos neg

namespace Conjunction

variable {V : Type*}

/-- The degree (width) of a conjunction is the number of literals it reads. -/
@[expose] def deg (c : Conjunction V) : ℕ :=
  c.pos.card + c.neg.card

/-- The empty conjunction, which evaluates to `1` on every assignment. -/
@[expose] def empty : Conjunction V :=
  ⟨∅, ∅, Finset.disjoint_empty_left ∅⟩

@[simp] theorem deg_empty : (empty : Conjunction V).deg = 0 := by
  simp [deg, empty]

/-- Real-valued `{0, 1}` evaluation of a conjunction on a Boolean assignment `x : V → Bool`. -/
@[expose] def eval (c : Conjunction V) (x : V → Bool) : ℝ :=
  if (∀ v ∈ c.pos, x v = true) ∧ (∀ v ∈ c.neg, x v = false) then 1 else 0

theorem eval_nonneg (c : Conjunction V) (x : V → Bool) : 0 ≤ c.eval x := by
  unfold eval
  split_ifs <;> norm_num

theorem eval_le_one (c : Conjunction V) (x : V → Bool) : c.eval x ≤ 1 := by
  unfold eval
  split_ifs <;> norm_num

@[simp] theorem eval_empty (x : V → Bool) : (empty : Conjunction V).eval x = 1 := by
  simp [eval, empty]

theorem eval_eq_one_iff (c : Conjunction V) (x : V → Bool) :
    c.eval x = 1 ↔ (∀ v ∈ c.pos, x v = true) ∧ (∀ v ∈ c.neg, x v = false) := by
  unfold eval
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h1 => by norm_num at h1, fun hc => absurd hc h⟩

theorem eval_eq_zero_iff (c : Conjunction V) (x : V → Bool) :
    c.eval x = 0 ↔ ¬((∀ v ∈ c.pos, x v = true) ∧ (∀ v ∈ c.neg, x v = false)) := by
  unfold eval
  split_ifs with h
  · exact ⟨fun h0 => by norm_num at h0, fun hnh => absurd h hnh⟩
  · exact ⟨fun _ => h, fun _ => rfl⟩

/-- The support (set of all variables read) of a conjunction. -/
@[expose] def vars [DecidableEq V] (c : Conjunction V) : Finset V :=
  c.pos ∪ c.neg

theorem card_vars [DecidableEq V] (c : Conjunction V) : c.vars.card = c.deg :=
  Finset.card_union_of_disjoint c.disjoint

/-- Conjunction associated with a partition `(S, U \ S)` of a finite variable set `U`. -/
@[expose] def ofPartition [DecidableEq V] (U S : Finset V) : Conjunction V :=
  ⟨S, U \ S, Finset.disjoint_sdiff⟩

theorem deg_ofPartition [DecidableEq V] {U S : Finset V} (hS : S ⊆ U) :
    (ofPartition U S).deg = U.card := by
  unfold deg ofPartition
  rw [Finset.card_sdiff_of_subset hS]
  exact Nat.add_sub_of_le (Finset.card_le_card hS)

/-- Product of two conjunctions in multilinear Boolean arithmetic; returns `none` if they assign
opposite values to some shared variable. -/
@[expose] def mulOption [DecidableEq V] (c₁ c₂ : Conjunction V) : Option (Conjunction V) :=
  if h : Disjoint (c₁.pos ∪ c₂.pos) (c₁.neg ∪ c₂.neg) then
    some ⟨c₁.pos ∪ c₂.pos, c₁.neg ∪ c₂.neg, h⟩
  else
    none

theorem eval_mulOption_none [DecidableEq V] {c₁ c₂ : Conjunction V}
    (h : c₁.mulOption c₂ = none) (x : V → Bool) :
    c₁.eval x * c₂.eval x = 0 := by
  unfold mulOption at h
  split_ifs at h with hd
  · rw [Finset.not_disjoint_iff] at hd
    obtain ⟨v, hv₁, hv₂⟩ := hd
    unfold eval
    split_ifs with h₁ h₂
    · exfalso
      rcases Finset.mem_union.mp hv₁ with hp₁ | hp₂ <;>
        rcases Finset.mem_union.mp hv₂ with hn₁ | hn₂
      · exact Finset.disjoint_left.mp c₁.disjoint hp₁ hn₁
      · have := h₁.1 v hp₁; have := h₂.2 v hn₂; simp_all
      · have := h₂.1 v hp₂; have := h₁.2 v hn₁; simp_all
      · exact Finset.disjoint_left.mp c₂.disjoint hp₂ hn₂
    · ring
    · ring
    · ring

theorem eval_mulOption_some [DecidableEq V] {c₁ c₂ c : Conjunction V}
    (h : c₁.mulOption c₂ = some c) (x : V → Bool) :
    c.eval x = c₁.eval x * c₂.eval x := by
  unfold mulOption at h
  split_ifs at h with hd
  injection h with hc
  subst hc
  unfold eval
  have hiff : ((∀ v ∈ c₁.pos ∪ c₂.pos, x v = true) ∧ (∀ v ∈ c₁.neg ∪ c₂.neg, x v = false)) ↔
      (((∀ v ∈ c₁.pos, x v = true) ∧ (∀ v ∈ c₁.neg, x v = false)) ∧
       ((∀ v ∈ c₂.pos, x v = true) ∧ (∀ v ∈ c₂.neg, x v = false))) := by
    simp only [Finset.mem_union]
    constructor
    · rintro ⟨hp, hn⟩
      exact ⟨⟨fun v hv => hp v (Or.inl hv), fun v hv => hn v (Or.inl hv)⟩,
        ⟨fun v hv => hp v (Or.inr hv), fun v hv => hn v (Or.inr hv)⟩⟩
    · rintro ⟨⟨hp₁, hn₁⟩, ⟨hp₂, hn₂⟩⟩
      exact ⟨fun v hv => hv.elim (hp₁ v) (hp₂ v), fun v hv => hv.elim (hn₁ v) (hn₂ v)⟩
  by_cases h1 : (∀ v ∈ c₁.pos, x v = true) ∧ (∀ v ∈ c₁.neg, x v = false) <;>
    by_cases h2 : (∀ v ∈ c₂.pos, x v = true) ∧ (∀ v ∈ c₂.neg, x v = false)
  · rw [ite_eq_left (hiff.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2, mul_one]
  · rw [ite_eq_right (fun h => h2 (hiff.mp h).2), ite_eq_left h1, ite_eq_right h2, mul_zero]
  · rw [ite_eq_right (fun h => h1 (hiff.mp h).1), ite_eq_right h1, ite_eq_left h2, zero_mul]
  · rw [ite_eq_right (fun h => h1 (hiff.mp h).1), ite_eq_right h1, ite_eq_right h2, zero_mul]

theorem deg_mulOption_some [DecidableEq V] {c₁ c₂ c : Conjunction V}
    (h : c₁.mulOption c₂ = some c) :
    c.deg = (c₁.vars ∪ c₂.vars).card := by
  unfold mulOption at h
  split_ifs at h with hd
  injection h with hc
  subst hc
  rw [← card_vars]
  congr 1
  ext v
  simp only [vars, Finset.mem_union]
  tauto

/-- Partition of unity: for any finite set `U` of Boolean variables, the partition conjunctions
over all `S ⊆ U` sum to `1` pointwise. -/
theorem sum_ofPartition_eval [DecidableEq V] (U : Finset V) (x : V → Bool) :
    ∑ S ∈ U.powerset, (ofPartition U S).eval x = 1 := by
  let S₀ : Finset V := U.filter fun v => x v = true
  have hS₀_mem : S₀ ∈ U.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  rw [Finset.sum_eq_single S₀]
  · rw [eval_eq_one_iff]
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · exact (Finset.mem_filter.mp hv).2
    · have hvU : v ∈ U := (Finset.mem_sdiff.mp hv).1
      have hvNot : v ∉ S₀ := (Finset.mem_sdiff.mp hv).2
      have : x v ≠ true := fun h => hvNot (Finset.mem_filter.mpr ⟨hvU, h⟩)
      exact Bool.eq_false_iff.mpr this
  · intro S hS hne
    rw [eval_eq_zero_iff]
    intro ⟨hpos, hneg⟩
    apply hne
    ext v
    simp only [S₀, Finset.mem_filter]
    constructor
    · intro hv
      exact ⟨Finset.mem_powerset.mp hS hv, hpos v hv⟩
    · rintro ⟨hvU, hxv⟩
      by_contra hvS
      have hfalse := hneg v (Finset.mem_sdiff.mpr ⟨hvU, hvS⟩)
      rw [hxv] at hfalse
      cases hfalse
  · intro h
    exact absurd hS₀_mem h

end Conjunction

/-- A conical junta over Boolean variables `V`: a finite nonnegative real linear combination of
conjunctions. -/
structure ConicalJunta (V : Type*) where
  /-- Weighted conjunction terms with nonnegative real coefficients. -/
  terms : List (NNReal × Conjunction V)

namespace ConicalJunta

variable {V : Type*}

/-- Evaluate a conical junta on a Boolean assignment `x : V → Bool`. -/
@[expose] def eval (J : ConicalJunta V) (x : V → Bool) : ℝ :=
  (J.terms.map fun t => (t.1 : ℝ) * t.2.eval x).sum

/-- The degree of a conical junta: maximum degree among its conjunctions (`0` for the empty sum). -/
@[expose] def deg (J : ConicalJunta V) : ℕ :=
  J.terms.foldr (fun t acc => max t.2.deg acc) 0

/-- The number of conjunction terms in a conical junta. -/
@[expose] def size (J : ConicalJunta V) : ℕ :=
  J.terms.length

/-- The zero conical junta. -/
@[expose] def zero : ConicalJunta V := ⟨[]⟩

/-- A single weighted conjunction as a conical junta. -/
@[expose] def single (w : NNReal) (c : Conjunction V) : ConicalJunta V :=
  ⟨[(w, c)]⟩

/-- Sum of two conical juntas. -/
@[expose] def add (J₁ J₂ : ConicalJunta V) : ConicalJunta V :=
  ⟨J₁.terms ++ J₂.terms⟩

/-- Nonnegative scalar multiple of a conical junta. -/
@[expose] def smul (a : NNReal) (J : ConicalJunta V) : ConicalJunta V :=
  ⟨J.terms.map fun t => (a * t.1, t.2)⟩

/-- Sum of a list of conical juntas. -/
@[expose] def sumList (Js : List (ConicalJunta V)) : ConicalJunta V :=
  ⟨Js.flatMap ConicalJunta.terms⟩

@[simp] theorem eval_zero (x : V → Bool) : (zero : ConicalJunta V).eval x = 0 := by
  simp [eval, zero]

@[simp] theorem deg_zero : (zero : ConicalJunta V).deg = 0 := rfl

@[simp] theorem size_zero : (zero : ConicalJunta V).size = 0 := rfl

@[simp] theorem eval_single (w : NNReal) (c : Conjunction V) (x : V → Bool) :
    (single w c).eval x = (w : ℝ) * c.eval x := by
  simp [eval, single]

@[simp] theorem deg_single (w : NNReal) (c : Conjunction V) :
    (single w c).deg = c.deg := by
  simp [deg, single]

@[simp] theorem size_single (w : NNReal) (c : Conjunction V) :
    (single w c).size = 1 := rfl

@[simp] theorem eval_add (J₁ J₂ : ConicalJunta V) (x : V → Bool) :
    (J₁.add J₂).eval x = J₁.eval x + J₂.eval x := by
  simp [eval, add, List.map_append, List.sum_append]

theorem deg_le_iff (J : ConicalJunta V) (d : ℕ) :
    J.deg ≤ d ↔ ∀ t ∈ J.terms, t.2.deg ≤ d := by
  rcases J with ⟨ts⟩
  induction ts with
  | nil => simp [deg]
  | cons t ts ih =>
    simp only [deg, List.foldr_cons, max_le_iff, List.mem_cons, forall_eq_or_imp]
    exact and_congr_right fun _ => ih

@[simp] theorem deg_add (J₁ J₂ : ConicalJunta V) :
    (J₁.add J₂).deg = max J₁.deg J₂.deg := by
  apply le_antisymm
  · rw [deg_le_iff]
    intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact le_trans ((deg_le_iff J₁ J₁.deg).mp le_rfl t h) (le_max_left _ _)
    · exact le_trans ((deg_le_iff J₂ J₂.deg).mp le_rfl t h) (le_max_right _ _)
  · refine max_le ?_ ?_
    · rw [deg_le_iff]
      intro t ht
      exact (deg_le_iff (J₁.add J₂) _).mp le_rfl t (List.mem_append_left _ ht)
    · rw [deg_le_iff]
      intro t ht
      exact (deg_le_iff (J₁.add J₂) _).mp le_rfl t (List.mem_append_right _ ht)

@[simp] theorem size_add (J₁ J₂ : ConicalJunta V) :
    (J₁.add J₂).size = J₁.size + J₂.size := by
  simp [size, add]

@[simp] theorem eval_smul (a : NNReal) (J : ConicalJunta V) (x : V → Bool) :
    (J.smul a).eval x = (a : ℝ) * J.eval x := by
  rcases J with ⟨ts⟩
  induction ts with
  | nil => simp [eval, smul]
  | cons t ts ih =>
    simp only [eval, smul, List.map_cons, List.sum_cons, NNReal.coe_mul] at ih ⊢
    rw [ih]
    ring

@[simp] theorem deg_smul (a : NNReal) (J : ConicalJunta V) :
    (J.smul a).deg = J.deg := by
  apply le_antisymm
  · rw [deg_le_iff]
    intro t ht
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    exact (deg_le_iff J J.deg).mp le_rfl t' ht'
  · rw [deg_le_iff]
    intro t ht
    exact (deg_le_iff (J.smul a) _).mp le_rfl (a * t.1, t.2)
      (List.mem_map.mpr ⟨t, ht, rfl⟩)

@[simp] theorem size_smul (a : NNReal) (J : ConicalJunta V) :
    (J.smul a).size = J.size := by
  simp [size, smul]

theorem eval_nonneg (J : ConicalJunta V) (x : V → Bool) : 0 ≤ J.eval x := by
  rcases J with ⟨ts⟩
  induction ts with
  | nil => simp [eval]
  | cons t ts ih =>
    simp only [eval, List.map_cons, List.sum_cons] at ih ⊢
    exact add_nonneg (mul_nonneg t.1.coe_nonneg (t.2.eval_nonneg x)) ih

theorem eval_sumList (Js : List (ConicalJunta V)) (x : V → Bool) :
    (sumList Js).eval x = (Js.map fun J => J.eval x).sum := by
  induction Js with
  | nil => simp [sumList, eval]
  | cons J Js ih =>
    simp only [sumList, List.flatMap_cons, eval, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

theorem deg_sumList_le {Js : List (ConicalJunta V)} {d : ℕ}
    (h : ∀ J ∈ Js, J.deg ≤ d) : (sumList Js).deg ≤ d := by
  rw [deg_le_iff]
  intro t ht
  obtain ⟨J, hJ, htJ⟩ := List.mem_flatMap.mp ht
  exact (deg_le_iff J d).mp (h J hJ) t htJ

theorem size_sumList (Js : List (ConicalJunta V)) :
    (sumList Js).size = (Js.map ConicalJunta.size).sum := by
  induction Js with
  | nil => simp [sumList, size]
  | cons J Js ih =>
    simp only [sumList, size, List.flatMap_cons, List.length_append, List.map_cons,
      List.sum_cons] at ih ⊢
    rw [ih]

/-- Multiply a conical junta by a conjunction, dropping terms whose literals conflict. -/
@[expose] def mulConjunction [DecidableEq V] (c : Conjunction V) (J : ConicalJunta V) :
    ConicalJunta V :=
  ⟨J.terms.filterMap fun t => (c.mulOption t.2).map fun c' => (t.1, c')⟩

theorem eval_mulConjunction [DecidableEq V] (c : Conjunction V) (J : ConicalJunta V)
    (x : V → Bool) :
    (J.mulConjunction c).eval x = c.eval x * J.eval x := by
  rcases J with ⟨ts⟩
  induction ts with
  | nil => simp [mulConjunction, eval]
  | cons t ts ih =>
    simp only [mulConjunction, eval, List.filterMap_cons, List.map_cons, List.sum_cons] at ih ⊢
    cases hopt : c.mulOption t.2 with
    | none =>
      simp only [Option.map_none, mul_add]
      rw [ih]
      have hz : c.eval x * ((t.1 : ℝ) * t.2.eval x) = 0 := by
        rw [← mul_assoc, mul_comm (c.eval x) (t.1 : ℝ), mul_assoc,
          Conjunction.eval_mulOption_none hopt x, mul_zero]
      rw [hz, zero_add]
    | some c' =>
      simp only [Option.map_some, List.map_cons, List.sum_cons, mul_add]
      rw [ih, Conjunction.eval_mulOption_some hopt x]
      ring

theorem size_mulConjunction_le [DecidableEq V] (c : Conjunction V) (J : ConicalJunta V) :
    (J.mulConjunction c).size ≤ J.size :=
  List.length_filterMap_le _ _

/-- For any conjunction `c`, construct a conical junta `J` of degree `≤ c.deg` and size
`≤ 2 ^ c.deg - 1` such that `c.eval x + J.eval x = 1` for all `x`. -/
theorem exists_complement [DecidableEq V] (c : Conjunction V) :
    ∃ J : ConicalJunta V,
      J.deg ≤ c.deg ∧ J.size ≤ 2 ^ c.deg - 1 ∧
      (∀ t ∈ J.terms, t.2.vars = c.vars) ∧
      ∀ x : V → Bool, c.eval x + J.eval x = 1 := by
  classical
  let U := c.vars
  let rem : Finset (Finset V) := U.powerset.erase c.pos
  have hpos_mem : c.pos ∈ U.powerset :=
    Finset.mem_powerset.mpr Finset.subset_union_left
  let ts : List (NNReal × Conjunction V) :=
    rem.toList.map fun S => (1, Conjunction.ofPartition U S)
  refine ⟨⟨ts⟩, ?_, ?_, ?_, ?_⟩
  · rw [deg_le_iff]
    intro t ht
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp ht
    have hSsub : S ⊆ U :=
      Finset.mem_powerset.mp (Finset.mem_of_mem_erase (Finset.mem_toList.mp hS))
    rw [Conjunction.deg_ofPartition hSsub, Conjunction.card_vars]
  · simp only [size, ts, List.length_map, Finset.length_toList, rem]
    rw [Finset.card_erase_of_mem hpos_mem, Finset.card_powerset, Conjunction.card_vars]
  · intro t ht
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp ht
    have hSsub : S ⊆ U :=
      Finset.mem_powerset.mp (Finset.mem_of_mem_erase (Finset.mem_toList.mp hS))
    change S ∪ (U \ S) = U
    exact Finset.union_sdiff_of_subset hSsub
  · intro x
    have hsum : (⟨ts⟩ : ConicalJunta V).eval x =
        ∑ S ∈ rem, (Conjunction.ofPartition U S).eval x := by
      simp only [eval, ts, List.map_map, Function.comp_def, NNReal.coe_one, one_mul]
      rw [Finset.sum_map_toList]
    rw [hsum]
    have hU : Conjunction.ofPartition U c.pos = c := by
      ext v
      · rfl
      · simp only [Conjunction.ofPartition, U, Conjunction.vars, Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hv | hv, hnp⟩
          · exact absurd hv hnp
          · exact hv
        · intro hvn
          exact ⟨Or.inr hvn, fun hvp => Finset.disjoint_left.mp c.disjoint hvp hvn⟩
    have htotal := Conjunction.sum_ofPartition_eval U x
    rw [← Finset.add_sum_erase _ _ hpos_mem, hU] at htotal
    exact htotal

end ConicalJunta

/-- The exact conical junta degree of a real-valued Boolean function `f : (V → Bool) → ℝ`. -/
noncomputable def conicalJuntaDeg {V : Type*} (f : (V → Bool) → ℝ) : ℕ∞ :=
  ⨅ (J : ConicalJunta V) (_ : ∀ x, J.eval x = f x), (J.deg : ℕ∞)

/-- The `ε`-approximate conical junta degree of `f : (V → Bool) → ℝ`: the minimum degree of a
conical junta `J` with `|J.eval x - f x| ≤ ε` for all `x`. -/
noncomputable def approxConicalJuntaDeg {V : Type*} (ε : ℝ) (f : (V → Bool) → ℝ) : ℕ∞ :=
  ⨅ (J : ConicalJunta V) (_ : ∀ x, |J.eval x - f x| ≤ ε), (J.deg : ℕ∞)

theorem conicalJuntaDeg_le_of_eq {V : Type*} {f : (V → Bool) → ℝ} (J : ConicalJunta V)
    (hJ : ∀ x, J.eval x = f x) : conicalJuntaDeg f ≤ J.deg :=
  iInf₂_le J hJ

theorem le_conicalJuntaDeg_iff {V : Type*} {f : (V → Bool) → ℝ} {d : ℕ∞} :
    d ≤ conicalJuntaDeg f ↔ ∀ J : ConicalJunta V, (∀ x, J.eval x = f x) → d ≤ J.deg := by
  simp [conicalJuntaDeg]

theorem approxConicalJuntaDeg_le_of_approx {V : Type*} {ε : ℝ} {f : (V → Bool) → ℝ}
    (J : ConicalJunta V) (hJ : ∀ x, |J.eval x - f x| ≤ ε) :
    approxConicalJuntaDeg ε f ≤ J.deg :=
  iInf₂_le J hJ

theorem le_approxConicalJuntaDeg_iff {V : Type*} {ε : ℝ} {f : (V → Bool) → ℝ} {d : ℕ∞} :
    d ≤ approxConicalJuntaDeg ε f ↔
      ∀ J : ConicalJunta V, (∀ x, |J.eval x - f x| ≤ ε) → d ≤ J.deg := by
  simp [approxConicalJuntaDeg]

theorem approxConicalJuntaDeg_le_conicalJuntaDeg {V : Type*} {ε : ℝ} (hε : 0 ≤ ε)
    (f : (V → Bool) → ℝ) : approxConicalJuntaDeg ε f ≤ conicalJuntaDeg f := by
  rw [le_conicalJuntaDeg_iff]
  intro J hJ
  exact approxConicalJuntaDeg_le_of_approx J fun x => by simp [hJ x, hε]

theorem approxConicalJuntaDeg_antitone {V : Type*} {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂)
    (f : (V → Bool) → ℝ) : approxConicalJuntaDeg ε₂ f ≤ approxConicalJuntaDeg ε₁ f := by
  rw [le_approxConicalJuntaDeg_iff]
  intro J hJ
  exact approxConicalJuntaDeg_le_of_approx J fun x => (hJ x).trans h

theorem approxConicalJuntaDeg_le_conicalJuntaDeg_add_const {V : Type*} {ε : ℝ} (hε : 0 ≤ ε)
    (f : (V → Bool) → ℝ) :
    approxConicalJuntaDeg ε f ≤ conicalJuntaDeg (fun x => f x + ε) := by
  rw [le_conicalJuntaDeg_iff]
  intro J hJ
  refine approxConicalJuntaDeg_le_of_approx J fun x => ?_
  rw [hJ x, add_sub_cancel_left, abs_of_nonneg hε]

theorem conicalJuntaDeg_smul {V : Type*} {c : ℝ} (hc : 0 < c) (f : (V → Bool) → ℝ) :
    conicalJuntaDeg (fun x => c * f x) = conicalJuntaDeg f := by
  apply le_antisymm
  · rw [le_conicalJuntaDeg_iff]
    intro J hJ
    let cnn : NNReal := ⟨c, hc.le⟩
    have hdeg : (J.smul cnn).deg = J.deg := ConicalJunta.deg_smul cnn J
    refine (conicalJuntaDeg_le_of_eq (J.smul cnn) fun x => ?_).trans_eq (by rw [hdeg])
    rw [ConicalJunta.eval_smul, hJ x]
    rfl
  · rw [le_conicalJuntaDeg_iff]
    intro J hJ
    let cinv : NNReal := ⟨c⁻¹, inv_nonneg.mpr hc.le⟩
    have hdeg : (J.smul cinv).deg = J.deg := ConicalJunta.deg_smul cinv J
    refine (conicalJuntaDeg_le_of_eq (J.smul cinv) fun x => ?_).trans_eq (by rw [hdeg])
    rw [ConicalJunta.eval_smul, hJ x]
    change c⁻¹ * (c * f x) = f x
    exact inv_mul_cancel_left₀ hc.ne' (f x)

end CslibFrontier.Logics.Propositional.Algebraic
