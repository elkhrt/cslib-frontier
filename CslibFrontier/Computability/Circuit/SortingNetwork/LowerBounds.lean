/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.SortingNetwork.Basic
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Logic.Relation

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# General Lower-Bound Techniques for Constant-Depth Sorting Networks

Establishes wire-connectivity bounds, the cell-access framework and access stability under
monotone input updates, the arbitrary-depth lower bound `k ≥ n^{1 / ⌈d / 2⌉} / 2`, the
growing-branch lower-bound criterion for the final layer, and the exact characterization
`k = n` for sorting networks of depth `1 ≤ d ≤ 2`.

## Main definitions

* `ComparatorNetwork.Connected`: wire reachability across layers.
* `ComparatorNetwork.HasAccess`: flip-sensitivity of an intermediate cell on a Boolean input.
* `IsGrowingBranch`: monotone sequence of Boolean inputs advancing by one `0 → 1` flip per step.

## Main results

* `ComparatorNetwork.access_stability`: access to a cell persists when flipping another input
  leaves that cell equal to `0`.
* `ComparatorNetwork.arity_ge_arbitrary_depth`: every depth-`d` (`d ≥ 1`) sorting network on `n`
  wires has arity at least `n^{1 / ⌈d / 2⌉} / 2`.
* `ComparatorNetwork.last_layer_arity_ge_of_growing_branch`: a growing branch of length `k - 1`
  maintaining `2` accessed cells before the final layer forces a final-layer comparator of arity
  at least `k`.
* `ComparatorNetwork.arity_eq_of_depth_le_two`: every sorting network of depth `1 ≤ d ≤ 2` on
  `n` wires has arity `n`.
-/

public section

namespace CslibFrontier.Computability.Circuit.SortingNetwork

/-! ### Directed cell connectedness -/

/-- One-step directed edge in the cell graph of `N`: cell `(a, i)` connects to `(a + 1, j)` iff
`i` and `j` lie in the same comparator of layer `a`. -/
def ComparatorNetwork.CellStep {n d : ℕ} (N : ComparatorNetwork n d)
    (u v : Fin (d + 1) × Fin n) : Prop :=
  ∃ a : Fin d, u.1 = a.castSucc ∧ v.1 = a.succ ∧ v.2 ∈ (N.layers a).part u.2

/-- Two cells are *connected* if there is a directed path between them in the comparator graph
. -/
def ComparatorNetwork.Connected {n d : ℕ} (N : ComparatorNetwork n d) :
    Fin (d + 1) × Fin n → Fin (d + 1) × Fin n → Prop :=
  Relation.ReflTransGen N.CellStep

theorem ComparatorNetwork.connected_refl {n d : ℕ} (N : ComparatorNetwork n d)
    (u : Fin (d + 1) × Fin n) : N.Connected u u :=
  Relation.ReflTransGen.refl

theorem ComparatorNetwork.connected_trans {n d : ℕ} (N : ComparatorNetwork n d)
    {u v w : Fin (d + 1) × Fin n} (h1 : N.Connected u v) (h2 : N.Connected v w) :
    N.Connected u w :=
  Relation.ReflTransGen.trans h1 h2

theorem ComparatorNetwork.connected_step {n d : ℕ} (N : ComparatorNetwork n d)
    (a : Fin d) {i j : Fin n} (hj : j ∈ (N.layers a).part i) :
    N.Connected (a.castSucc, i) (a.succ, j) :=
  Relation.ReflTransGen.single ⟨a, rfl, rfl, hj⟩

private theorem connected_fst_le {n d : ℕ} {N : ComparatorNetwork n d}
    {u v : Fin (d + 1) × Fin n} (h : N.Connected u v) : u.1 ≤ v.1 := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    obtain ⟨a, h1, h2, _⟩ := hstep
    exact ih.trans (by rw [h1, h2]; exact Fin.castSucc_le_succ a)

private theorem connected_eq_of_fst_eq {n d : ℕ} {N : ComparatorNetwork n d}
    {u v : Fin (d + 1) × Fin n} (h : N.Connected u v) (hfst : u.1 = v.1) : u = v := by
  induction h with
  | refl => rfl
  | tail hprev hstep _ =>
    obtain ⟨a, h1, h2, _⟩ := hstep
    have hle := connected_fst_le hprev
    rw [hfst, h2, h1] at hle
    exact absurd hle (not_le.mpr (@Fin.castSucc_lt_succ d a))

private theorem connected_succ_iff {n d : ℕ} {N : ComparatorNetwork n d}
    {a : Fin d} {u : Fin (d + 1) × Fin n} {b : Fin n} (hu : u.1 ≤ a.castSucc) :
    N.Connected u (a.succ, b) ↔
      ∃ c ∈ (N.layers a).part b, N.Connected u (a.castSucc, c) := by
  constructor
  · intro h
    cases h with
    | refl =>
      exact absurd hu (not_le.mpr (@Fin.castSucc_lt_succ d a))
    | @tail mid _ hprev hstep =>
      obtain ⟨a', ha1, ha2, hmem⟩ := hstep
      have haeq : a' = a := Fin.succ_injective d ha2.symm
      subst haeq
      have hmid : mid = (a'.castSucc, mid.2) := Prod.ext ha1 rfl
      rw [hmid] at hprev
      have hc : mid.2 ∈ (N.layers a').part b :=
        ((N.layers a').mem_part_iff_part_eq_part (Finset.mem_univ mid.2)
          (Finset.mem_univ b)).mpr
          (((N.layers a').mem_part_iff_part_eq_part (Finset.mem_univ b)
            (Finset.mem_univ mid.2)).mp hmem).symm
      exact ⟨mid.2, hc, hprev⟩
  · rintro ⟨c, hc, hprev⟩
    have hb : b ∈ (N.layers a).part c :=
      ((N.layers a).mem_part_iff_part_eq_part (Finset.mem_univ b) (Finset.mem_univ c)).mpr
        (((N.layers a).mem_part_iff_part_eq_part (Finset.mem_univ c) (Finset.mem_univ b)).mp
          hc).symm
    exact hprev.tail ⟨a, rfl, rfl, hb⟩

/-- Every cell at array `a` is connected from at most `N.arity ^ a.val` input cells. -/
theorem ComparatorNetwork.card_connected_inputs_le {n d : ℕ} (N : ComparatorNetwork n d)
    (a : Fin (d + 1)) (b : Fin n) [DecidablePred fun i : Fin n ↦ N.Connected (0, i) (a, b)] :
    (Finset.univ.filter fun i : Fin n ↦ N.Connected (0, i) (a, b)).card ≤ N.arity ^ a.val := by
  classical
  have hgen : ∀ a : Fin (d + 1), ∀ b : Fin n,
      (Finset.univ.filter fun i : Fin n ↦ N.Connected (0, i) (a, b)).card ≤ N.arity ^ a.val := by
    intro a
    refine Fin.induction ?_ ?_ a
    · intro b
      have hsub : (Finset.univ.filter fun i : Fin n ↦ N.Connected (0, i) (0, b)) ⊆ {b} := by
        intro i hi
        rw [Finset.mem_filter] at hi
        rw [Finset.mem_singleton]
        exact congrArg Prod.snd (connected_eq_of_fst_eq hi.2 rfl)
      calc (Finset.univ.filter fun i : Fin n ↦ N.Connected (0, i) (0, b)).card
          ≤ ({b} : Finset (Fin n)).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton b
        _ = N.arity ^ (0 : Fin (d + 1)).val := by simp
    · intro a ih b
      have hsub :
          (Finset.univ.filter fun i : Fin n ↦ N.Connected (0, i) (a.succ, b)) ⊆
            ((N.layers a).part b).biUnion fun c ↦
              Finset.univ.filter fun i : Fin n ↦ N.Connected (0, i) (a.castSucc, c) := by
        intro i hi
        rw [Finset.mem_filter] at hi
        obtain ⟨c, hc, hconn⟩ := (connected_succ_iff (Fin.zero_le a.castSucc)).mp hi.2
        exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hconn⟩⟩
      calc (Finset.univ.filter fun i : Fin n ↦ N.Connected (0, i) (a.succ, b)).card
          ≤ (((N.layers a).part b).biUnion fun c ↦
              Finset.univ.filter fun i : Fin n ↦ N.Connected (0, i) (a.castSucc, c)).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ c ∈ (N.layers a).part b,
              (Finset.univ.filter fun i : Fin n ↦ N.Connected (0, i) (a.castSucc, c)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ (N.layers a).part b, N.arity ^ a.val :=
            Finset.sum_le_sum fun c _ ↦ ih c
        _ = ((N.layers a).part b).card * N.arity ^ a.val := by
            simp [Finset.sum_const]
        _ ≤ N.arity * N.arity ^ a.val :=
            Nat.mul_le_mul_right _
              (N.card_le_arity ((N.layers a).part_mem.mpr (Finset.mem_univ b)))
        _ = N.arity ^ a.succ.val := by
            rw [Fin.val_succ, pow_succ']
  convert hgen a b

/-- Every cell at array `a` is connected to at most `N.arity ^ (d - a.val)` output cells. -/
theorem ComparatorNetwork.card_connected_outputs_le {n d : ℕ} (N : ComparatorNetwork n d)
    (a : Fin (d + 1)) (b : Fin n)
    [DecidablePred fun o : Fin n ↦ N.Connected (a, b) (Fin.last d, o)] :
    (Finset.univ.filter fun o : Fin n ↦ N.Connected (a, b) (Fin.last d, o)).card ≤
      N.arity ^ (d - a.val) := by
  classical
  have hgen : ∀ s : ℕ, ∀ hs : a.val + s ≤ d,
      (Finset.univ.filter fun o : Fin n ↦
        N.Connected (a, b) (⟨a.val + s, Nat.lt_succ_of_le hs⟩, o)).card ≤ N.arity ^ s := by
    intro s
    induction s with
    | zero =>
      intro hs
      have hsub :
          (Finset.univ.filter fun o : Fin n ↦
            N.Connected (a, b) (⟨a.val + 0, Nat.lt_succ_of_le hs⟩, o)) ⊆ {b} := by
        intro o ho
        rw [Finset.mem_filter] at ho
        rw [Finset.mem_singleton]
        exact (congrArg Prod.snd (connected_eq_of_fst_eq ho.2 (Fin.ext (by simp)))).symm
      calc _ ≤ ({b} : Finset (Fin n)).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton b
        _ = N.arity ^ 0 := by simp
    | succ s ih =>
      intro hs
      let lay : Fin d := ⟨a.val + s, by omega⟩
      have hle : a ≤ lay.castSucc := Fin.mk_le_mk.mpr (by dsimp [lay]; omega)
      have hsub :
          (Finset.univ.filter fun o : Fin n ↦
            N.Connected (a, b) (lay.succ, o)) ⊆
            (Finset.univ.filter fun c : Fin n ↦
              N.Connected (a, b) (lay.castSucc, c)).biUnion fun c ↦ (N.layers lay).part c := by
        intro o ho
        rw [Finset.mem_filter] at ho
        obtain ⟨c, hc, hconn⟩ := (connected_succ_iff hle).mp ho.2
        have ho_mem : o ∈ (N.layers lay).part c :=
          ((N.layers lay).mem_part_iff_part_eq_part (Finset.mem_univ o) (Finset.mem_univ c)).mpr
            (((N.layers lay).mem_part_iff_part_eq_part (Finset.mem_univ c)
              (Finset.mem_univ o)).mp hc).symm
        exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hconn⟩, ho_mem⟩
      have hcast_eq : (⟨a.val + (s + 1), Nat.lt_succ_of_le hs⟩ : Fin (d + 1)) = lay.succ :=
        Fin.ext (by dsimp [lay]; omega)
      rw [hcast_eq]
      calc (Finset.univ.filter fun o : Fin n ↦ N.Connected (a, b) (lay.succ, o)).card
          ≤ ((Finset.univ.filter fun c : Fin n ↦
              N.Connected (a, b) (lay.castSucc, c)).biUnion fun c ↦
              (N.layers lay).part c).card := Finset.card_le_card hsub
        _ ≤ ∑ c ∈ (Finset.univ.filter fun c : Fin n ↦
              N.Connected (a, b) (lay.castSucc, c)), ((N.layers lay).part c).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ (Finset.univ.filter fun c : Fin n ↦
              N.Connected (a, b) (lay.castSucc, c)), N.arity :=
            Finset.sum_le_sum fun c _ ↦
              N.card_le_arity ((N.layers lay).part_mem.mpr (Finset.mem_univ c))
        _ = (Finset.univ.filter fun c : Fin n ↦
              N.Connected (a, b) (lay.castSucc, c)).card * N.arity := by
            simp [Finset.sum_const]
        _ ≤ N.arity ^ s * N.arity :=
            Nat.mul_le_mul_right _ (by simpa [lay] using ih (by omega))
        _ = N.arity ^ (s + 1) := by rw [pow_succ]
  have hlast : (⟨a.val + (d - a.val), Nat.lt_succ_of_le (by omega)⟩ : Fin (d + 1)) = Fin.last d :=
    Fin.ext (by simp; omega)
  have hres := hgen (d - a.val) (by omega)
  rw [hlast] at hres
  convert hres

/-- If two inputs agree on all input cells connected to `(a, b)`, then `(a, b)` takes the same
value on both inputs. -/
theorem ComparatorNetwork.evalArray_eq_of_eq_on_connected {n d : ℕ} {α : Type*} [LinearOrder α]
    (N : ComparatorNetwork n d) {v w : Fin n → α} {a : Fin (d + 1)} {b : Fin n}
    (h : ∀ i : Fin n, N.Connected (0, i) (a, b) → v i = w i) :
    N.evalArray v a b = N.evalArray w a b := by
  induction a using Fin.induction generalizing b with
  | zero =>
    simpa using h b (N.connected_refl (0, b))
  | succ a ih =>
    rw [evalArray_succ, evalArray_succ]
    apply applyLayer_congr_on_part
    intro c hc
    apply ih
    intro i hi
    have hb : b ∈ (N.layers a).part c :=
      ((N.layers a).mem_part_iff_part_eq_part (Finset.mem_univ b) (Finset.mem_univ c)).mpr
        (((N.layers a).mem_part_iff_part_eq_part (Finset.mem_univ c) (Finset.mem_univ b)).mp
          hc).symm
    exact h i (hi.tail ⟨a, rfl, rfl, hb⟩)

/-! ### Single-flip propagation along a directed path -/

/-- When a single input bit flips from `false` to `true`, at every array `a` there is a unique
cell `b` flipping from `false` to `true`, propagating along comparator steps. -/
theorem ComparatorNetwork.evalArray_bool_update_true {n d : ℕ}
    (N : ComparatorNetwork n d) (x : Fin n → Bool) {j : Fin n} (hj : x j = false) :
    ∃ f : Fin (d + 1) → Fin n,
      f 0 = j ∧
      (∀ a : Fin d, f a.succ ∈ (N.layers a).part (f a.castSucc)) ∧
      (∀ a : Fin (d + 1),
        N.evalArray x a (f a) = false ∧
        N.evalArray (Function.update x j true) a =
          Function.update (N.evalArray x a) (f a) true) := by
  have hrec : ∀ a : Fin (d + 1),
      ∃ f : ∀ k : Fin (d + 1), k ≤ a → Fin n,
        f 0 (Fin.zero_le a) = j ∧
        (∀ (k : Fin d) (hk : k.succ ≤ a),
          f k.succ hk ∈ (N.layers k).part (f k.castSucc ((Fin.castSucc_le_succ k).trans hk))) ∧
        (∀ (k : Fin (d + 1)) (hk : k ≤ a),
          N.evalArray x k (f k hk) = false ∧
          N.evalArray (Function.update x j true) k =
            Function.update (N.evalArray x k) (f k hk) true) := by
    intro a
    refine Fin.induction ?_ ?_ a
    · refine ⟨fun _ _ ↦ j, rfl, fun k hk ↦ absurd hk (not_le.mpr (Fin.succ_pos k)), ?_⟩
      intro k hk
      have hk0 : k = 0 := le_antisymm hk (Fin.zero_le k)
      subst hk0
      simp [hj]
    · intro a ih
      obtain ⟨f, hf0, hstep, hval⟩ := ih
      have hlast := hval a.castSucc le_rfl
      obtain ⟨b, hb_part, hb0, _, hb_upd⟩ :=
        applyLayer_bool_update_true (N.layers a) (N.evalArray x a.castSucc) hlast.1
      let f' : ∀ k : Fin (d + 1), k ≤ a.succ → Fin n := fun k hk ↦
        if h : k ≤ a.castSucc then f k h else b
      have hf'_le : ∀ (k : Fin (d + 1)) (hk : k ≤ a.castSucc),
          f' k (hk.trans (Fin.castSucc_le_succ a)) = f k hk := by
        intro k hk
        simp [f', hk]
      have hf'_last : f' a.succ le_rfl = b := by
        simp [f', not_le.mpr (@Fin.castSucc_lt_succ d a)]
      refine ⟨f', ?_, ?_, ?_⟩
      · simpa [f', Fin.zero_le] using hf0
      · intro k hk
        by_cases hka : k.succ ≤ a.castSucc
        · rw [hf'_le k.succ hka, hf'_le k.castSucc ((Fin.castSucc_le_succ k).trans hka)]
          exact hstep k hka
        · have hkeq : k = a := by
            apply Fin.ext
            have h1 : k.val + 1 ≤ a.val + 1 := hk
            have h2 : ¬(k.val + 1 ≤ a.val) := hka
            omega
          subst hkeq
          rw [hf'_last, hf'_le k.castSucc le_rfl]
          exact hb_part
      · intro k hk
        by_cases hka : k ≤ a.castSucc
        · rw [hf'_le k hka]
          exact hval k hka
        · have hkeq : k = a.succ := by
            apply Fin.ext
            have h1 : k.val ≤ a.val + 1 := hk
            have h2 : ¬(k.val ≤ a.val) := hka
            simp only [Fin.val_succ]
            omega
          subst hkeq
          rw [hf'_last]
          refine ⟨by simpa [evalArray_succ] using hb0, ?_⟩
          rw [evalArray_succ, evalArray_succ, hlast.2, hb_upd]
  obtain ⟨f, hf0, hstep, hval⟩ := hrec (Fin.last d)
  exact ⟨fun k ↦ f k (Fin.le_last k), hf0, fun k ↦ hstep k (Fin.le_last k.succ),
    fun k ↦ hval k (Fin.le_last k)⟩

/-- Along a layer-by-layer path `f`, `(a₁, f a₁)` is connected to `(a₂, f a₂)` for `a₁ ≤ a₂`. -/
theorem ComparatorNetwork.connected_of_path {n d : ℕ} (N : ComparatorNetwork n d)
    {f : Fin (d + 1) → Fin n}
    (hstep : ∀ a : Fin d, f a.succ ∈ (N.layers a).part (f a.castSucc))
    {a₁ a₂ : Fin (d + 1)} (hle : a₁ ≤ a₂) :
    N.Connected (a₁, f a₁) (a₂, f a₂) := by
  induction a₂ using Fin.induction with
  | zero =>
    have h0 : a₁ = 0 := le_antisymm hle (Fin.zero_le a₁)
    subst h0
    exact N.connected_refl _
  | succ a ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact N.connected_refl _
    · have hle' : a₁ ≤ a.castSucc := Fin.le_castSucc_iff.mpr hlt
      exact (ih hle').tail ⟨a, rfl, rfl, hstep a⟩

/-- In a sorting network, on any binary input `x` with `z` zeros, flipping any `false` bit flips
the unique output cell at index `z - 1`. -/
theorem ComparatorNetwork.sorting_unique_output_flip {n d : ℕ}
    {N : ComparatorNetwork n d} (hN : N.IsSorting) (x : Fin n → Bool)
    {j : Fin n} (hj : x j = false) {o : Fin n}
    (ho0 : N.eval x o = false) (ho1 : N.eval (Function.update x j true) o = true) :
    o.val = (Finset.univ.filter fun i : Fin n ↦ x i = false).card - 1 := by
  have hmono0 : Monotone (N.eval x) := (N.isSorting_iff_bool.mp hN) x
  have hmono1 : Monotone (N.eval (Function.update x j true)) :=
    (N.isSorting_iff_bool.mp hN) (Function.update x j true)
  have h0 : o.val < (Finset.univ.filter fun i : Fin n ↦ N.eval x i = false).card :=
    (monotone_bool_eq_false_iff hmono0 o).mp ho0
  have h1 : ¬(o.val < (Finset.univ.filter fun i : Fin n ↦
      N.eval (Function.update x j true) i = false).card) := by
    rw [← monotone_bool_eq_false_iff hmono1 o, ho1]
    decide
  rw [ComparatorNetwork.eval_eq_evalArray_last, N.evalArray_bool_card_false] at h0 h1
  have hupd :
      (Finset.univ.filter fun i : Fin n ↦ Function.update x j true i = false) =
        (Finset.univ.filter fun i : Fin n ↦ x i = false).erase j := by
    ext i
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hupd, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)] at h1
  omega

/-! ### Access and Access Stability -/

/-- We have *access* to cell `(a, b)` on binary input `x` if its value on `x` is `false` (`0`)
and some input bit can be flipped from `false` to `true` to change `(a, b)` to `true` (`1`)
. -/
def ComparatorNetwork.HasAccess {n d : ℕ} (N : ComparatorNetwork n d)
    (x : Fin n → Bool) (a : Fin (d + 1)) (b : Fin n) : Prop :=
  N.evalArray x a b = false ∧
    ∃ i : Fin n, x i = false ∧ N.evalArray (Function.update x i true) a b = true

theorem ComparatorNetwork.hasAccess_iff {n d : ℕ} (N : ComparatorNetwork n d)
    (x : Fin n → Bool) (a : Fin (d + 1)) (b : Fin n) :
    N.HasAccess x a b ↔
      N.evalArray x a b = false ∧
        ∃ i : Fin n, x i = false ∧ N.evalArray (Function.update x i true) a b = true := by
  rfl

/-- Access stability: if we have access to cell
`(a, b)` on input `x` and change one input bit `i` from `0` to `1`, we can lose access to `(a, b)`
only if `(a, b)` becomes `1`. -/
theorem ComparatorNetwork.access_stability {n d : ℕ} (N : ComparatorNetwork n d)
    {x : Fin n → Bool} {a : Fin (d + 1)} {b : Fin n}
    (hacc : N.HasAccess x a b) {i : Fin n} (hi : x i = false)
    (hstill : N.evalArray (Function.update x i true) a b = false) :
    N.HasAccess (Function.update x i true) a b := by
  refine ⟨hstill, ?_⟩
  obtain ⟨_, j, hj0, hj1⟩ := hacc
  have hji : j ≠ i := by
    intro h
    subst h
    rw [hj1] at hstill
    exact absurd hstill (by decide)
  refine ⟨j, by simpa [hji] using hj0, ?_⟩
  have hle : Function.update x j true ≤ Function.update (Function.update x i true) j true := by
    intro k
    by_cases hkj : k = j
    · subst hkj; simp
    · by_cases hki : k = i
      · subst hki; simp [hji.symm]
      · simp [hkj, hki]
  have hmono : N.evalArray (Function.update x j true) a b ≤
      N.evalArray (Function.update (Function.update x i true) j true) a b :=
    N.evalArray_bool_monotone a hle b
  rw [hj1] at hmono
  cases hval : N.evalArray (Function.update (Function.update x i true) j true) a b
  · rw [hval] at hmono; exact absurd hmono (by decide)
  · rfl

/-- Access transfers across a comparator layer: if we have access to cell `(a, b)` before layer
`a`, then we have access to the last `0`-output of `(N.layers a).part b` after layer `a`. -/
theorem ComparatorNetwork.hasAccess_succ_of_hasAccess {n d : ℕ} (N : ComparatorNetwork n d)
    {x : Fin n → Bool} {a : Fin d} {b : Fin n} (hacc : N.HasAccess x a.castSucc b) :
    ∃ b' ∈ (N.layers a).part b, N.HasAccess x a.succ b' := by
  obtain ⟨hb0, i, hi0, hi1⟩ := hacc
  obtain ⟨f, _, hstep, hval⟩ := N.evalArray_bool_update_true x hi0
  have hfa : f a.castSucc = b := by
    by_contra hne
    have hupd := congrFun (hval a.castSucc).2 b
    rw [Function.update_of_ne (Ne.symm hne), hb0, hi1] at hupd
    exact absurd hupd (by decide)
  refine ⟨f a.succ, hfa ▸ hstep a, (hval a.succ).1, i, hi0, ?_⟩
  rw [(hval a.succ).2, Function.update_self]

/-! ### Arbitrary-Depth Lower Bound -/

/-- Exact natural-number form of the arbitrary-depth lower bound:
for every sorting network of positive depth `d` on `n` inputs, `n ≤ 2 * k ^ ⌈d / 2⌉`. -/
theorem ComparatorNetwork.two_mul_arity_pow_ceil_half_ge {n d : ℕ}
    (N : ComparatorNetwork n d) (hN : N.IsSorting) (hd : 0 < d) :
    n ≤ 2 * N.arity ^ ((d + 1) / 2) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · omega
  let m : Fin (d + 1) := ⟨d / 2, by omega⟩
  let x0 : Fin n → Bool := fun _ ↦ false
  let i0 : Fin n := ⟨0, hn⟩
  obtain ⟨f0, _, _, hf0_val⟩ := N.evalArray_bool_update_true x0 (j := i0) rfl
  let c : Fin n := f0 m
  have hc_acc0 : N.HasAccess x0 m c :=
    ⟨(hf0_val m).1, i0, rfl, by rw [(hf0_val m).2, Function.update_self]⟩
  let U : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ ¬N.Connected (0, i) (m, c)
  have hU_card : n - N.arity ^ (d / 2) ≤ U.card := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n ↦ N.Connected (0, i) (m, c))
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    have hconn := N.card_connected_inputs_le m c
    change (Finset.univ.filter fun i : Fin n ↦ N.Connected (0, i) (m, c)).card ≤ N.arity ^ (d / 2)
      at hconn
    change (Finset.univ.filter fun i : Fin n ↦ N.Connected (0, i) (m, c)).card + U.card = n at hsum
    omega
  let eU := U.orderIsoOfFin rfl
  let seq : Fin (U.card + 1) → Fin n → Bool := fun r i ↦
    if h : i ∈ U then decide ((eU.symm ⟨i, h⟩).val < r.val) else false
  have hseq_zero : seq 0 = x0 := by
    funext i
    by_cases h : i ∈ U <;> simp [seq, x0, h]
  have hseq_step : ∀ r : Fin U.card,
      seq r.castSucc (eU r).1 = false ∧
      seq r.succ = Function.update (seq r.castSucc) (eU r).1 true := by
    intro r
    refine ⟨by
      change (if h : (eU r).1 ∈ U then decide ((eU.symm ⟨(eU r).1, h⟩).val < r.val) else false) =
        false
      rw [dite_eq_left_of_eq_true (eq_true (eU r).2), Subtype.coe_eta, eU.symm_apply_apply]
      simp, ?_⟩
    funext i
    by_cases hi : i = (eU r).1
    · subst hi
      rw [Function.update_self]
      change (if h : (eU r).1 ∈ U then decide ((eU.symm ⟨(eU r).1, h⟩).val < r.val + 1)
        else false) = true
      rw [dite_eq_left_of_eq_true (eq_true (eU r).2), Subtype.coe_eta, eU.symm_apply_apply]
      simp
    · rw [Function.update_of_ne hi]
      by_cases hiU : i ∈ U
      · simp only [seq, hiU, ↓reduceDIte, Fin.val_succ, Fin.val_castSucc]
        have hne : (eU.symm ⟨i, hiU⟩).val ≠ r.val := by
          intro h
          apply hi
          have heq : eU.symm ⟨i, hiU⟩ = r := Fin.ext h
          have h1 : (eU (eU.symm ⟨i, hiU⟩)).1 = i :=
            congrArg Subtype.val (eU.apply_symm_apply ⟨i, hiU⟩)
          rw [heq] at h1
          exact h1.symm
        by_cases hlt : (eU.symm ⟨i, hiU⟩).val < r.val
        · have hlt' : (eU.symm ⟨i, hiU⟩).val < r.val + 1 := by omega
          simp [hlt, hlt']
        · have hge' : ¬((eU.symm ⟨i, hiU⟩).val < r.val + 1) := by omega
          simp [hlt, hge']
      · simp [seq, hiU]
  have hseq_eval_c : ∀ r : Fin (U.card + 1), N.evalArray (seq r) m c = false := by
    intro r
    have hsame : N.evalArray (seq r) m c = N.evalArray x0 m c := by
      apply N.evalArray_eq_of_eq_on_connected
      intro i hi
      have hnotU : i ∉ U := by simp [U, hi]
      simp [seq, x0, hnotU]
    rw [hsame]
    exact hc_acc0.1
  have hseq_acc : ∀ r : Fin (U.card + 1), N.HasAccess (seq r) m c := by
    intro r
    refine Fin.induction ?_ ?_ r
    · rwa [hseq_zero]
    · intro k ih
      obtain ⟨h0, hupd⟩ := hseq_step k
      rw [hupd]
      exact N.access_stability ih h0 (by rw [← hupd]; exact hseq_eval_c k.succ)
  have hseq_zeros : ∀ r : Fin (U.card + 1),
      (Finset.univ.filter fun i : Fin n ↦ seq r i = false).card = n - r.val := by
    intro r
    have hones : (Finset.univ.filter fun i : Fin n ↦ seq r i = true).card = r.val := by
      have hbij : (Finset.univ.filter fun i : Fin n ↦ seq r i = true).card =
          (Finset.range r.val).card := by
        refine Finset.card_bij (fun i hi ↦ ?_) ?_ ?_ ?_
        · have hiU : i ∈ U := by
            by_contra h
            simp [seq, h] at hi
          exact (eU.symm ⟨i, hiU⟩).val
        · intro i hi
          rw [Finset.mem_filter] at hi
          have hiU : i ∈ U := by
            by_contra h
            simp [seq, h] at hi
          rw [Finset.mem_range]
          simpa [seq, hiU] using hi.2
        · intro i₁ hi₁ i₂ hi₂ h
          have hi₁U : i₁ ∈ U := by by_contra h'; simp [seq, h'] at hi₁
          have hi₂U : i₂ ∈ U := by by_contra h'; simp [seq, h'] at hi₂
          have heq : eU.symm ⟨i₁, hi₁U⟩ = eU.symm ⟨i₂, hi₂U⟩ := Fin.ext h
          exact congrArg Subtype.val (eU.symm.injective heq)
        · intro k hk
          rw [Finset.mem_range] at hk
          have hkr : k < U.card := lt_of_lt_of_le hk (Nat.le_of_lt_succ r.isLt)
          let idx : Fin U.card := ⟨k, hkr⟩
          refine ⟨(eU idx).1, ?_, by simp [idx]⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          change (if h : (eU idx).1 ∈ U then decide ((eU.symm ⟨(eU idx).1, h⟩).val < r.val)
            else false) = true
          rw [dite_eq_left_of_eq_true (eq_true (eU idx).2), Subtype.coe_eta, eU.symm_apply_apply]
          simp [idx, hk]
      rw [hbij, Finset.card_range]
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n ↦ seq r i = false)
    have hneg : (Finset.univ.filter fun i : Fin n ↦ ¬seq r i = false) =
        (Finset.univ.filter fun i : Fin n ↦ seq r i = true) :=
      Finset.filter_congr fun i _ ↦ by cases seq r i <;> simp
    rw [hneg, hones, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  have hU_le_n : U.card ≤ n := by simpa using Finset.card_le_univ U
  have hout_conn : ∀ r : Fin U.card,
      N.Connected (m, c) (Fin.last d, ⟨n - 1 - r.val, by omega⟩) := by
    intro r
    obtain ⟨_, j, hj0, hj1⟩ := hseq_acc r.castSucc
    obtain ⟨f, _, hstep, hval⟩ := N.evalArray_bool_update_true (seq r.castSucc) hj0
    have hfm : f m = c := by
      by_contra hne
      have hupd := congrFun (hval m).2 c
      rw [Function.update_of_ne (Ne.symm hne), hseq_eval_c r.castSucc, hj1] at hupd
      exact absurd hupd (by decide)
    have hflast : (f (Fin.last d)).val = n - 1 - r.val := by
      have hflip := N.sorting_unique_output_flip hN (seq r.castSucc) hj0
        (by rw [ComparatorNetwork.eval_eq_evalArray_last]; exact (hval (Fin.last d)).1)
        (by rw [ComparatorNetwork.eval_eq_evalArray_last,
          (hval (Fin.last d)).2, Function.update_self])
      rw [hseq_zeros r.castSucc, Fin.val_castSucc] at hflip
      omega
    have hconn := N.connected_of_path hstep (Fin.le_last m)
    rw [hfm] at hconn
    convert hconn using 2
    exact Fin.ext hflast.symm
  have hU_le_out : U.card ≤ N.arity ^ (d - d / 2) := by
    have hinj : U.card ≤
        (Finset.univ.filter fun o : Fin n ↦ N.Connected (m, c) (Fin.last d, o)).card := by
      rw [← Fintype.card_fin U.card]
      refine Finset.card_le_card_of_injOn
        (fun r : Fin U.card ↦ (⟨n - 1 - r.val, by omega⟩ : Fin n)) ?_ ?_
      · intro r _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hout_conn r⟩
      · intro r₁ _ r₂ _ h
        have hv : n - 1 - r₁.val = n - 1 - r₂.val := congrArg Fin.val h
        exact Fin.ext (by omega)
    exact hinj.trans (by simpa [m] using N.card_connected_outputs_le m c)
  have hpow_le : N.arity ^ (d / 2) ≤ N.arity ^ ((d + 1) / 2) := by
    have hk1 : 1 ≤ N.arity := N.arity_pos_of_pos hn hd
    exact Nat.pow_le_pow_right hk1 (by omega)
  have hceil : d - d / 2 = (d + 1) / 2 := by omega
  rw [hceil] at hU_le_out
  omega

/-- Arbitrary-depth arity lower bound: for any sorting network
with `n` inputs, arity `k`, and depth `d ≥ 1`, we have `k ≥ (n / 2) ^ (1 / ⌈d / 2⌉)`. -/
theorem ComparatorNetwork.arity_ge_arbitrary_depth {n d : ℕ}
    (N : ComparatorNetwork n d) (hN : N.IsSorting) (hd : 0 < d) :
    ((n : ℝ) / 2) ^ (1 / (((d + 1) / 2 : ℕ) : ℝ)) ≤ (N.arity : ℝ) := by
  have hnat : n ≤ 2 * N.arity ^ ((d + 1) / 2) := N.two_mul_arity_pow_ceil_half_ge hN hd
  set q : ℕ := (d + 1) / 2
  have hq : 0 < q := by dsimp [q]; omega
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hreal : (n : ℝ) / 2 ≤ (N.arity : ℝ) ^ q := by
    have hnatR : (n : ℝ) ≤ 2 * (N.arity : ℝ) ^ q := by exact_mod_cast hnat
    linarith
  have hpow : ((n : ℝ) / 2) ^ (1 / (q : ℝ)) ≤ ((N.arity : ℝ) ^ q) ^ (1 / (q : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hreal (by positivity)
  refine hpow.trans_eq ?_
  rw [← Real.rpow_natCast (N.arity : ℝ) q, ← Real.rpow_mul (Nat.cast_nonneg _),
    mul_one_div_cancel (ne_of_gt hqR), Real.rpow_one]

/-! ### Growing Branches and the Last-Layer Lower Bound -/

/-- **Definition**: A sequence `xs` of `m` binary inputs
is a *growing branch* if each consecutive input `xs (t + 1)` is obtained from `xs t` by changing
one input bit from `0` (`false`) to `1` (`true`). -/
def IsGrowingBranch {n m : ℕ} (xs : Fin m → Fin n → Bool) : Prop :=
  ∀ (t : ℕ) (ht : t + 1 < m),
    ∃ j : Fin n,
      xs ⟨t, by omega⟩ j = false ∧
      xs ⟨t + 1, ht⟩ = Function.update (xs ⟨t, by omega⟩) j true

theorem isGrowingBranch_iff {n m : ℕ} (xs : Fin m → Fin n → Bool) :
    IsGrowingBranch xs ↔
      ∀ (t : ℕ) (ht : t + 1 < m),
        ∃ j : Fin n,
          xs ⟨t, by omega⟩ j = false ∧
          xs ⟨t + 1, ht⟩ = Function.update (xs ⟨t, by omega⟩) j true := by
  rfl

theorem IsGrowingBranch.monotone {n m : ℕ} {xs : Fin m → Fin n → Bool}
    (hxs : IsGrowingBranch xs) : Monotone xs := by
  intro a b hab
  have hrec : ∀ k : ℕ, ∀ hk : a.val + k < m, xs a ≤ xs ⟨a.val + k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact le_of_eq (congrArg xs (Fin.ext (by simp)))
    | succ k ih =>
      intro hk
      obtain ⟨j, _, hupd⟩ := hxs (a.val + k) (by omega)
      refine (ih (by omega)).trans ?_
      have hidx : (⟨a.val + (k + 1), hk⟩ : Fin m) = ⟨a.val + k + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx, hupd]
      intro u
      by_cases huj : u = j
      · subst huj; simp
      · simp [huj]
  have h := hrec (b.val - a.val) (by omega)
  have heq : (⟨a.val + (b.val - a.val), by omega⟩ : Fin m) = b :=
    Fin.ext (Nat.add_sub_of_le hab)
  rwa [heq] at h

/-- Growing-branch final-layer criterion: consider any sorting network of depth
`d + 1 ≥ 1`. If there exists a growing branch of length `k - 1` (`k ≥ 2`) such that for every input
in the branch there exist at least 2 distinct cells before the last layer to which we have access,
then some comparator in the last layer has arity at least `k`. -/
theorem ComparatorNetwork.last_layer_arity_ge_of_growing_branch {n d k : ℕ}
    (N : ComparatorNetwork n (d + 1)) (hN : N.IsSorting) (hk : 2 ≤ k)
    {xs : Fin (k - 1) → Fin n → Bool} (hbranch : IsGrowingBranch xs)
    (hacc : ∀ t : Fin (k - 1),
      ∃ b₁ b₂ : Fin n, b₁ ≠ b₂ ∧
        N.HasAccess (xs t) (Fin.last d).castSucc b₁ ∧
        N.HasAccess (xs t) (Fin.last d).castSucc b₂) :
    ∃ C ∈ (N.layers (Fin.last d)).parts, k ≤ C.card := by
  classical
  let prev : Fin (d + 2) := (Fin.last d).castSucc
  let lastLay : Fin (d + 1) := Fin.last d
  let S : Fin (k - 1) → Finset (Fin n) := fun t ↦
    Finset.univ.filter fun b : Fin n ↦ N.HasAccess (xs t) prev b
  have hS_ge : ∀ t : Fin (k - 1), 2 ≤ (S t).card := by
    intro t
    obtain ⟨b₁, b₂, hne, h1, h2⟩ := hacc t
    have hsub : ({b₁, b₂} : Finset (Fin n)) ⊆ S t := by
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      · rw [Finset.mem_singleton.mp hb]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
    calc 2 = ({b₁, b₂} : Finset (Fin n)).card := (Finset.card_pair hne).symm
      _ ≤ (S t).card := Finset.card_le_card hsub
 -- Step 1: On each input `xs t`, all cells in `S t` go to the same comparator in `lastLay`.
  have hsame_part : ∀ (t : Fin (k - 1)), ∀ b₁ ∈ S t, ∀ b₂ ∈ S t,
      (N.layers lastLay).part b₁ = (N.layers lastLay).part b₂ := by
    intro t b₁ hb₁ b₂ hb₂
    rw [Finset.mem_filter] at hb₁ hb₂
    obtain ⟨o₁, ho₁_part, ho₁_acc⟩ := N.hasAccess_succ_of_hasAccess hb₁.2
    obtain ⟨o₂, ho₂_part, ho₂_acc⟩ := N.hasAccess_succ_of_hasAccess hb₂.2
    obtain ⟨ho₁0, j₁, hj₁0, hj₁1⟩ := ho₁_acc
    obtain ⟨ho₂0, j₂, hj₂0, hj₂1⟩ := ho₂_acc
    have hval1 := N.sorting_unique_output_flip hN (xs t) hj₁0
      (by rw [ComparatorNetwork.eval_eq_evalArray_last, ← Fin.succ_last]; exact ho₁0)
      (by rw [ComparatorNetwork.eval_eq_evalArray_last, ← Fin.succ_last]; exact hj₁1)
    have hval2 := N.sorting_unique_output_flip hN (xs t) hj₂0
      (by rw [ComparatorNetwork.eval_eq_evalArray_last, ← Fin.succ_last]; exact ho₂0)
      (by rw [ComparatorNetwork.eval_eq_evalArray_last, ← Fin.succ_last]; exact hj₂1)
    have ho_eq : o₁ = o₂ := Fin.ext (hval1.trans hval2.symm)
    subst ho_eq
    exact (N.layers lastLay).eq_of_mem_parts
      ((N.layers lastLay).part_mem.mpr (Finset.mem_univ b₁))
      ((N.layers lastLay).part_mem.mpr (Finset.mem_univ b₂))
      ho₁_part ho₂_part
 -- Step 2: Consecutive sets `S t` and `S (t + 1)` intersect, and `S t` contains a cell lost
 -- forever from `t + 1` onwards.
  have hstep_info : ∀ (t : ℕ) (ht : t + 1 < k - 1),
      (∃ b ∈ S ⟨t, by omega⟩, ∀ (u : Fin (k - 1)), t + 1 ≤ u.val → b ∉ S u) ∧
      (S ⟨t, by omega⟩ ∩ S ⟨t + 1, ht⟩).Nonempty := by
    intro t ht
    obtain ⟨j, hj0, hupd⟩ := hbranch t ht
    obtain ⟨f, _, _, hval⟩ := N.evalArray_bool_update_true (xs ⟨t, by omega⟩) hj0
    let b0 : Fin n := f prev
    have hb0_mem : b0 ∈ S ⟨t, by omega⟩ := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (hval prev).1, j, hj0, by rw [(hval prev).2, Function.update_self]⟩
    refine ⟨⟨b0, hb0_mem, ?_⟩, ?_⟩
    · intro u hu hbu
      rw [Finset.mem_filter] at hbu
      have hle : xs ⟨t + 1, ht⟩ ≤ xs u := hbranch.monotone (Fin.mk_le_mk.mpr hu)
      have hmono : N.evalArray (xs ⟨t + 1, ht⟩) prev b0 ≤ N.evalArray (xs u) prev b0 :=
        N.evalArray_bool_monotone prev hle b0
      have h1 : N.evalArray (xs ⟨t + 1, ht⟩) prev b0 = true := by
        rw [hupd, (hval prev).2, Function.update_self]
      rw [h1, hbu.2.1] at hmono
      exact absurd hmono (by decide)
    · have hgt : 1 < (S ⟨t, by omega⟩).card := lt_of_lt_of_le (by decide) (hS_ge ⟨t, by omega⟩)
      obtain ⟨a₁, ha₁, a₂, ha₂, hne12⟩ := Finset.one_lt_card.mp hgt
      have hex_ne : ∃ b' ∈ S ⟨t, by omega⟩, b' ≠ b0 := by
        by_cases h : a₁ = b0
        · exact ⟨a₂, ha₂, fun h2 ↦ hne12 (h.trans h2.symm)⟩
        · exact ⟨a₁, ha₁, h⟩
      obtain ⟨b', hb'_mem, hb'_ne⟩ := hex_ne
      refine ⟨b', Finset.mem_inter.mpr ⟨hb'_mem, ?_⟩⟩
      rw [Finset.mem_filter] at hb'_mem ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hupd]
      have hstill : N.evalArray (Function.update (xs ⟨t, by omega⟩) j true) prev b' = false := by
        rw [(hval prev).2, Function.update_of_ne hb'_ne]
        exact hb'_mem.2.1
      exact N.access_stability hb'_mem.2 hj0 hstill
 -- Step 3: All `S t` lie in the same comparator `C` of `lastLay`.
  let t0 : Fin (k - 1) := ⟨0, by omega⟩
  obtain ⟨b_init, hb_init⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) (hS_ge t0))
  let C : Finset (Fin n) := (N.layers lastLay).part b_init
  have hC_mem : C ∈ (N.layers lastLay).parts :=
    (N.layers lastLay).part_mem.mpr (Finset.mem_univ b_init)
  have hall_in_C : ∀ t : Fin (k - 1), S t ⊆ C := by
    have hrec : ∀ r : ℕ, ∀ hr : r < k - 1, S ⟨r, hr⟩ ⊆ C := by
      intro r
      induction r with
      | zero =>
        intro hr b hb
        have heq : (N.layers lastLay).part b = C := hsame_part t0 b hb b_init hb_init
        rw [← heq]
        exact (N.layers lastLay).mem_part_self.mpr (Finset.mem_univ b)
      | succ r ih =>
        intro hr b hb
        obtain ⟨bmid, hbmid⟩ := (hstep_info r hr).2
        rw [Finset.mem_inter] at hbmid
        have hmidC : bmid ∈ C := ih (by omega) hbmid.1
        have hpart_mid : (N.layers lastLay).part bmid = C :=
          (N.layers lastLay).part_eq_of_mem hC_mem hmidC
        have heq : (N.layers lastLay).part b = C :=
          (hsame_part ⟨r + 1, hr⟩ b hb bmid hbmid.2).trans hpart_mid
        rw [← heq]
        exact (N.layers lastLay).mem_part_self.mpr (Finset.mem_univ b)
    intro t
    exact hrec t.val t.isLt
 -- Step 4: Cardinality of `⋃ t, S t` is at least `k`.
  let U : Finset (Fin n) := Finset.univ.biUnion S
  have hU_sub_C : U ⊆ C := Finset.biUnion_subset.mpr fun t _ ↦ hall_in_C t
  have htail_card : ∀ r : ℕ, ∀ hr : r < k - 1,
      k - r ≤ ((Finset.univ.filter fun u : Fin (k - 1) ↦ r ≤ u.val).biUnion S).card := by
    have hback : ∀ d' : ℕ, ∀ hd' : d' < k - 1,
        d' + 2 ≤
          ((Finset.univ.filter fun u : Fin (k - 1) ↦ k - 2 - d' ≤ u.val).biUnion S).card := by
      intro d'
      induction d' with
      | zero =>
        intro hd'
        let tlast : Fin (k - 1) := ⟨k - 2, by omega⟩
        have hsub : S tlast ⊆
            (Finset.univ.filter fun u : Fin (k - 1) ↦ k - 2 - 0 ≤ u.val).biUnion S :=
          Finset.subset_biUnion_of_mem S
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [tlast]⟩)
        exact (hS_ge tlast).trans (Finset.card_le_card hsub)
      | succ d' ih =>
        intro hd'
        let r : ℕ := k - 2 - (d' + 1)
        have hr_lt : r + 1 < k - 1 := by omega
        obtain ⟨b, hb_mem, hb_not⟩ := (hstep_info r hr_lt).1
        let tail_prev := (Finset.univ.filter fun u : Fin (k - 1) ↦ k - 2 - d' ≤ u.val).biUnion S
        let tail_cur := (Finset.univ.filter fun u : Fin (k - 1) ↦ r ≤ u.val).biUnion S
        have hb_not_prev : b ∉ tail_prev := by
          intro hmem
          obtain ⟨u, hu, hbu⟩ := Finset.mem_biUnion.mp hmem
          rw [Finset.mem_filter] at hu
          exact hb_not u (by omega) hbu
        have hsub : insert b tail_prev ⊆ tail_cur := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx_prev
          · exact Finset.mem_biUnion.mpr ⟨⟨r, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, hb_mem⟩
          · obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp hx_prev
            rw [Finset.mem_filter] at hu
            exact Finset.mem_biUnion.mpr ⟨u,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hxu⟩
        have hcard_ins : tail_prev.card + 1 ≤ tail_cur.card := by
          rw [← Finset.card_insert_of_notMem hb_not_prev]
          exact Finset.card_le_card hsub
        have hih : d' + 2 ≤ tail_prev.card := ih (by omega)
        change d' + 1 + 2 ≤ tail_cur.card
        omega
    intro r hr
    have h := hback (k - 2 - r) (by omega)
    have hidx : k - 2 - (k - 2 - r) = r := by omega
    rw [hidx] at h
    omega
  have hU_card : k ≤ U.card := by
    have h0 := htail_card 0 (by omega)
    have hfilt : (Finset.univ.filter fun u : Fin (k - 1) ↦ 0 ≤ u.val) = Finset.univ := by
      ext u; simp
    rw [hfilt] at h0
    simpa [U] using h0
  exact ⟨C, hC_mem, hU_card.trans (Finset.card_le_card hU_sub_C)⟩

/-! ### Depth `d ≤ 2` -/

private theorem two_parts_of_arity_lt_n {n : ℕ} {P : ComparatorLayer n}
    (hn : 2 ≤ n) (hlt : layerArity P < n) : 2 ≤ P.parts.card := by
  by_contra hle1
  have hcard1 : P.parts.card ≤ 1 := by omega
  have hne : P.parts.Nonempty := P.parts_nonempty (by
    rw [Finset.bot_eq_empty, ← Finset.nonempty_iff_ne_empty]
    exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
  obtain ⟨C, hC⟩ := hne
  have hparts_eq : P.parts = {C} := by
    have hsub := Finset.card_le_one.mp hcard1
    ext D
    simp only [Finset.mem_singleton]
    exact ⟨fun hD ↦ hsub D hD C hC, fun hD ↦ hD ▸ hC⟩
  have hsum := P.sum_card_parts
  rw [hparts_eq, Finset.sum_singleton, Finset.card_univ, Fintype.card_fin] at hsum
  have hle := card_le_layerArity hC
  omega

/-- Exact characterization for depth at most 2: every sorting network on `n`
inputs with depth `1 ≤ d ≤ 2` has arity `k = n`. -/
theorem ComparatorNetwork.arity_eq_of_depth_le_two {n d : ℕ}
    (N : ComparatorNetwork n d) (hN : N.IsSorting) (hd1 : 1 ≤ d) (hd2 : d ≤ 2) :
    N.arity = n := by
  classical
  apply le_antisymm N.arity_le_n
  by_contra hlt
  have hlt_n : N.arity < n := not_le.mp hlt
  have hn2 : 2 ≤ n := by
    rcases n with _ | _ | n'
    · omega
    · have := N.arity_pos_of_pos (by omega) (by omega); omega
    · omega
  have hd_cases : d = 1 ∨ d = 2 := by omega
  rcases hd_cases with rfl | rfl
  · -- Depth 1
    let P := N.layers 0
    have hparts2 : 2 ≤ P.parts.card :=
      two_parts_of_arity_lt_n hn2 ((N.layerArity_le_arity 0).trans_lt hlt_n)
    obtain ⟨C₁, hC₁, C₂, hC₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < P.parts.card)
    obtain ⟨i₁, hi₁⟩ := P.nonempty_of_mem_parts hC₁
    obtain ⟨i₂, hi₂⟩ := P.nonempty_of_mem_parts hC₂
    have hi_ne : i₁ ≠ i₂ := fun h ↦
      hne (P.eq_of_mem_parts hC₁ hC₂ hi₁ (h ▸ hi₂))
    wlog hlt_i : i₁ < i₂ generalizing C₁ C₂ i₁ i₂
    · exact this C₂ hC₂ C₁ hC₁ hne.symm i₂ hi₂ i₁ hi₁ hi_ne.symm
        (lt_of_le_of_ne (not_lt.mp hlt_i) hi_ne.symm)
    let x : Fin n → Bool := fun i ↦ decide (i ∈ C₁)
    have hfix : applyLayer P x = x := by
      apply applyLayer_eq_self_of_monotoneOn
      intro I hI a ha b hb _
      by_cases hIC : I = C₁
      · subst hIC; simp [x, ha, hb]
      · have ha' : a ∉ C₁ := fun h ↦ hIC (P.eq_of_mem_parts hI hC₁ ha h)
        have hb' : b ∉ C₁ := fun h ↦ hIC (P.eq_of_mem_parts hI hC₁ hb h)
        simp [x, ha', hb']
    have hmono := (N.isSorting_iff_bool.mp hN) x
    have heval : N.eval x = applyLayer P x := by
      rw [ComparatorNetwork.eval_eq_evalArray_last]
      have h1 : (Fin.last 1 : Fin 2) = (0 : Fin 1).succ := rfl
      rw [h1, ComparatorNetwork.evalArray_succ, Fin.castSucc_zero,
        ComparatorNetwork.evalArray_zero]
    rw [heval, hfix] at hmono
    have hle := hmono hlt_i.le
    have h1 : x i₁ = true := by simp [x, hi₁]
    have h2 : x i₂ = false := by
      have : i₂ ∉ C₁ := fun h ↦ hne (P.eq_of_mem_parts hC₁ hC₂ h hi₂)
      simp [x, this]
    rw [h1, h2] at hle
    exact absurd hle (by decide)
  · -- Depth 2
    let P := N.layers 0
    have hparts2 : 2 ≤ P.parts.card :=
      two_parts_of_arity_lt_n hn2 ((N.layerArity_le_arity 0).trans_lt hlt_n)
    obtain ⟨C₁, hC₁, C₂, hC₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < P.parts.card)
    obtain ⟨i₁, hi₁⟩ := P.nonempty_of_mem_parts hC₁
    obtain ⟨i₂, hi₂⟩ := P.nonempty_of_mem_parts hC₂
    have hi_ne : i₁ ≠ i₂ := fun h ↦
      hne (P.eq_of_mem_parts hC₁ hC₂ hi₁ (h ▸ hi₂))
    let rest : Finset (Fin n) := (Finset.univ.erase i₁).erase i₂
    have hrest_card : rest.card = n - 2 := by
      have hi₂_mem : i₂ ∈ (Finset.univ : Finset (Fin n)).erase i₁ :=
        Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ i₂⟩
      rw [Finset.card_erase_of_mem hi₂_mem, Finset.card_erase_of_mem (Finset.mem_univ i₁),
        Finset.card_univ, Fintype.card_fin]
      omega
    let eR := rest.orderIsoOfFin hrest_card
    let xs : Fin (n - 1) → Fin n → Bool := fun t i ↦
      if h : i ∈ rest then decide ((eR.symm ⟨i, h⟩).val < t.val) else false
    have hbranch : IsGrowingBranch xs := by
      intro t ht
      let r : Fin (n - 2) := ⟨t, by omega⟩
      refine ⟨(eR r).1, ?_, ?_⟩
      · change (if h : (eR r).1 ∈ rest then decide ((eR.symm ⟨(eR r).1, h⟩).val < t) else false) =
          false
        rw [dite_eq_left_of_eq_true (eq_true (eR r).2), Subtype.coe_eta, eR.symm_apply_apply]
        simp [r]
      · funext i
        by_cases hi : i = (eR r).1
        · subst hi
          rw [Function.update_self]
          change (if h : (eR r).1 ∈ rest then decide ((eR.symm ⟨(eR r).1, h⟩).val < t + 1)
            else false) = true
          rw [dite_eq_left_of_eq_true (eq_true (eR r).2), Subtype.coe_eta, eR.symm_apply_apply]
          simp [r]
        · rw [Function.update_of_ne hi]
          by_cases hiR : i ∈ rest
          · simp only [xs, hiR, ↓reduceDIte]
            have hne_val : (eR.symm ⟨i, hiR⟩).val ≠ t := by
              intro h
              apply hi
              have heq : eR.symm ⟨i, hiR⟩ = r := Fin.ext h
              have h1 : (eR (eR.symm ⟨i, hiR⟩)).1 = i :=
                congrArg Subtype.val (eR.apply_symm_apply ⟨i, hiR⟩)
              rw [heq] at h1
              exact h1.symm
            by_cases hlt' : (eR.symm ⟨i, hiR⟩).val < t
            · have hlt2 : (eR.symm ⟨i, hiR⟩).val < t + 1 := by omega
              simp [hlt', hlt2]
            · have hge2 : ¬((eR.symm ⟨i, hiR⟩).val < t + 1) := by omega
              simp [hlt', hge2]
          · simp [xs, hiR]
    have hacc : ∀ t : Fin (n - 1),
        ∃ b₁ b₂ : Fin n, b₁ ≠ b₂ ∧
          N.HasAccess (xs t) (Fin.last 1).castSucc b₁ ∧
          N.HasAccess (xs t) (Fin.last 1).castSucc b₂ := by
      intro t
      have hi₁_0 : xs t i₁ = false := by
        have : i₁ ∉ rest := by simp [rest]
        simp [xs, this]
      have hi₂_0 : xs t i₂ = false := by
        have : i₂ ∉ rest := by simp [rest]
        simp [xs, this]
      obtain ⟨b₁, hb₁_part, hb₁_0, _, hb₁_upd⟩ :=
        applyLayer_bool_update_true P (xs t) hi₁_0
      obtain ⟨b₂, hb₂_part, hb₂_0, _, hb₂_upd⟩ :=
        applyLayer_bool_update_true P (xs t) hi₂_0
      have hb₁_C₁ : b₁ ∈ C₁ := by rwa [P.part_eq_of_mem hC₁ hi₁] at hb₁_part
      have hb₂_C₂ : b₂ ∈ C₂ := by rwa [P.part_eq_of_mem hC₂ hi₂] at hb₂_part
      have hb_ne : b₁ ≠ b₂ := fun h ↦ hne (P.eq_of_mem_parts hC₁ hC₂ hb₁_C₁ (h ▸ hb₂_C₂))
      have hstep : (Fin.last 1 : Fin 2).castSucc = (0 : Fin 2).succ := Fin.ext rfl
      refine ⟨b₁, b₂, hb_ne, ?_, ?_⟩
      · rw [hstep]
        refine ⟨?_, i₁, hi₁_0, ?_⟩
        · rw [ComparatorNetwork.evalArray_succ, Fin.castSucc_zero,
            ComparatorNetwork.evalArray_zero]
          exact hb₁_0
        · rw [ComparatorNetwork.evalArray_succ, Fin.castSucc_zero,
            ComparatorNetwork.evalArray_zero]
          change applyLayer P (Function.update (xs t) i₁ true) b₁ = true
          rw [hb₁_upd, Function.update_self]
      · rw [hstep]
        refine ⟨?_, i₂, hi₂_0, ?_⟩
        · rw [ComparatorNetwork.evalArray_succ, Fin.castSucc_zero,
            ComparatorNetwork.evalArray_zero]
          exact hb₂_0
        · rw [ComparatorNetwork.evalArray_succ, Fin.castSucc_zero,
            ComparatorNetwork.evalArray_zero]
          change applyLayer P (Function.update (xs t) i₂ true) b₂ = true
          rw [hb₂_upd, Function.update_self]
    obtain ⟨C, hC_mem, hC_card⟩ :=
      N.last_layer_arity_ge_of_growing_branch hN hn2 hbranch hacc
    have hC_le := N.card_le_arity hC_mem
    omega

end CslibFrontier.Computability.Circuit.SortingNetwork
