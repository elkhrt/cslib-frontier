module

public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Raz–Reingold–Vadhan Weak Designs

This module constructs an explicit polynomial-time family of weak combinatorial designs, Reingold,
and Vadhan using the method of conditional expectations on an `ℓ`-block
partition of `{0, …, d - 1}` into blocks of size `r = d / ℓ` (for `1 ≤ ℓ` and `2 * ℓ ≤ d`):

* Each block `S_i ⊆ Fin d` selects one coordinate `u * r + a_{i, u}` from each block
  `{u * r, …, u * r + r - 1}` for `u < ℓ`, so `|S_i| = ℓ` and `S_i` is strictly increasing in `u`.
* Given rows `a_0, …, a_{i - 1}`, coordinates `a_{i, 0}, …, a_{i, ℓ - 1} ∈ {0, …, r - 1}` are chosen
  greedily to minimize the conditional collision weight, maintaining binary-encoded integer weights
  `w_j^{(u)} = 2 ^ |{v < u | a_{j, v} = a_{i, v}}|`.
* Every greedy step satisfies the exact integer potential inequality
  `r * W^{(u + 1)} ≤ (r + 1) * W^{(u)}`, yielding
  `r ^ ℓ * ∑_{j < i} 2 ^ |S_i ∩ S_j| ≤ (r + 1) ^ ℓ * i` and therefore
  `∑_{j < i} 2 ^ |S_i ∩ S_j| ≤ exp((2 * ℓ)² / d) * i`.
* Because every weight is at most `2 ^ ℓ` (hence `≤ ℓ + 1` binary bits), the entire construction
  `CslibFrontier.Crypto.PRG.rrvRows` and `CslibFrontier.Crypto.PRG.rrvDesign` runs in time
  polynomial
  in unary `(d, ℓ, m)`.

## Main definitions

* `CslibFrontier.Crypto.PRG.rrvRows`: greedy block-offset rows of length `ℓ` over `{0, …, r - 1}`.
* `CslibFrontier.Crypto.PRG.rrvDesign`: list of `m` strictly increasing size-`ℓ` subsets of `Fin d`.
* `CslibFrontier.Crypto.PRG.rrvNWDesign`: `Cslib.Crypto.PRG.NisanWigderson.Design d ℓ ℓ m` wrapper.

## Main results

* `CslibFrontier.Crypto.PRG.computableInPolyTime_rrvRows`: polynomial-time certificate for
  `rrvRows`.
* `CslibFrontier.Crypto.PRG.computableInPolyTime_rrvDesign`: polynomial-time certificate for
  `rrvDesign`.
* `CslibFrontier.Crypto.PRG.rrvNWDesign_sum_two_pow_overlap_le_nat`: exact integer weak-design
  bound.
* `CslibFrontier.Crypto.PRG.rrvNWDesign_sum_two_pow_overlap_le_real`: real exponential weak-design
  bound `∑_{j < i} 2 ^ |S_i ∩ S_j| ≤ exp((2 * ℓ)² / d) * i`.
-/

public section

namespace CslibFrontier.Crypto.PRG

open Cslib Cslib.Crypto.PRG.NisanWigderson
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Finset

/-! ### Greedy RRV weak-design algorithm -/

/-- Total weight of previous rows whose `u`-th coordinate equals `c` (using sentinel `r`). -/
def rrvColWeight (r : ℕ) (prev : List (List ℕ)) (weights : List ℕ) (u c : ℕ) : ℕ :=
  ((List.range prev.length).map fun j =>
    if decide ((prev.getD j []).getD u r = c) then weights.getD j 0 else 0).sum

/-- Greedy choice of coordinate `c ∈ {0, …, r - 1}` minimizing `rrvColWeight r prev weights u c`. -/
def rrvChooseCoord (r u : ℕ) (prev : List (List ℕ)) (weights : List ℕ) : ℕ :=
  ((List.range r).foldl
    (fun (best : ℕ × ℕ) (c : ℕ) =>
      let w := rrvColWeight r prev weights u c
      if decide (w < best.2) then (c, w) else best)
    (0, rrvColWeight r prev weights u 0)).1

/-- One coordinate step of the greedy row construction, doubling weights of colliding rows. -/
def rrvNextRowStep (r : ℕ) (prev : List (List ℕ)) (acc : List ℕ × List ℕ) (u : ℕ) :
    List ℕ × List ℕ :=
  let c := rrvChooseCoord r u prev acc.2
  let newW := (List.range prev.length).map fun j =>
    if decide ((prev.getD j []).getD u r = c) then 2 * acc.2.getD j 0 else acc.2.getD j 0
  (acc.1 ++ [c], newW)

/-- Greedy next block-offset row of length `ℓ` over `{0, …, r - 1}` given earlier rows `prev`. -/
def rrvNextRow (r ℓ : ℕ) (prev : List (List ℕ)) : List ℕ :=
  ((List.range ℓ).foldl (rrvNextRowStep r prev) ([], List.replicate prev.length 1)).1

/-- Build `m` greedy block-offset rows of length `ℓ` over `{0, …, r - 1}`. -/
def rrvRows (r ℓ m : ℕ) : List (List ℕ) :=
  (List.range m).foldl (fun prev _ => prev ++ [rrvNextRow r ℓ prev]) []

/-- Weak design of `m` size-`ℓ` subsets of `{0, …, d - 1}` partitioned into `ℓ` blocks of size
`d / ℓ`. -/
def rrvDesign (d ℓ m : ℕ) : List (List ℕ) :=
  let r := d / ℓ
  (rrvRows r ℓ m).map fun row => (List.range ℓ).map fun u => u * r + row.getD u 0

/-! ### Combinatorial invariants and the exact integer potential bound -/

private theorem getD_eq_getElem' {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem list_sum_map_range' (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

private theorem rrvChooseCoord_fold_inv (r u : ℕ) (prev : List (List ℕ)) (weights : List ℕ)
    (k : ℕ) (hk : k ≤ r) :
    let best := ((List.range r).take k).foldl
      (fun (best : ℕ × ℕ) (c : ℕ) =>
        let w := rrvColWeight r prev weights u c
        if decide (w < best.2) then (c, w) else best)
      (0, rrvColWeight r prev weights u 0)
    best.1 ≤ k ∧ (1 ≤ k → best.1 < k) ∧
      best.2 = rrvColWeight r prev weights u best.1 ∧
      (∀ c < k, best.2 ≤ rrvColWeight r prev weights u c) ∧
      best.2 ≤ rrvColWeight r prev weights u 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (Nat.le_of_succ_le hk)
    have htake : (List.range r).take (k + 1) = (List.range r).take k ++ [k] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set best := ((List.range r).take k).foldl
      (fun (best : ℕ × ℕ) (c : ℕ) =>
        let w := rrvColWeight r prev weights u c
        if decide (w < best.2) then (c, w) else best)
      (0, rrvColWeight r prev weights u 0)
    dsimp only
    split_ifs with hlt
    · have hlt' : rrvColWeight r prev weights u k < best.2 := of_decide_eq_true hlt
      refine ⟨Nat.le_succ k, fun _ => Nat.lt_succ_self k, rfl, ?_, le_trans hlt'.le h5⟩
      intro c hc
      rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hck | rfl
      · exact le_trans hlt'.le (h4 c hck)
      · exact le_rfl
    · have hge : best.2 ≤ rrvColWeight r prev weights u k := by
        have := of_decide_eq_false (Bool.eq_false_iff.mpr hlt); omega
      refine ⟨Nat.le_succ_of_le h1, fun _ => Nat.lt_succ_of_le h1, h3, ?_, h5⟩
      intro c hc
      rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hck | rfl
      · exact h4 c hck
      · exact hge

/-- `rrvChooseCoord r u prev weights < r` whenever `1 ≤ r`, and it achieves the minimum collision
weight over all `c < r`. -/
theorem rrvChooseCoord_spec {r : ℕ} (hr : 1 ≤ r) (u : ℕ) (prev : List (List ℕ))
    (weights : List ℕ) :
    rrvChooseCoord r u prev weights < r ∧
    ∀ c < r, rrvColWeight r prev weights u (rrvChooseCoord r u prev weights) ≤
      rrvColWeight r prev weights u c := by
  have h := rrvChooseCoord_fold_inv r u prev weights r le_rfl
  rw [show (List.range r).take r = List.range r by simp] at h
  obtain ⟨_, hlt, heq, hmin, _⟩ := h
  exact ⟨hlt hr, fun c hc => heq ▸ hmin c hc⟩

private theorem sum_rrvColWeight_le (r u : ℕ) (prev : List (List ℕ)) (weights : List ℕ)
    (hw : weights.length = prev.length) :
    ∑ c : Fin r, rrvColWeight r prev weights u c.val ≤ weights.sum := by
  have hterm : ∀ c : Fin r, rrvColWeight r prev weights u c.val =
      ∑ j : Fin prev.length,
        if (prev.getD j.val []).getD u r = c.val then weights.getD j.val 0 else 0 := by
    intro c
    rw [rrvColWeight, list_sum_map_range']
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : (prev.getD j.val []).getD u r = c.val
    · rw [decide_eq_true h, ite_eq_left rfl, ite_eq_left h]
    · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true, ite_eq_right h]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hweights : weights.sum = ∑ j : Fin prev.length, weights.getD j.val 0 := by
    have h1 : weights = (List.range prev.length).map fun j => weights.getD j 0 := by
      apply List.ext_getElem
      · simp [hw]
      · intro j hj1 hj2
        simp only [List.getElem_map, List.getElem_range]
        exact (getD_eq_getElem' weights 0 hj1).symm
    conv_lhs => rw [h1]
    exact list_sum_map_range' prev.length _
  rw [hweights]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hlt : (prev.getD j.val []).getD u r < r
  · rw [Finset.sum_eq_single ⟨(prev.getD j.val []).getD u r, hlt⟩]
    · rw [ite_eq_left rfl]
    · intro c _ hne
      have hne' : (prev.getD j.val []).getD u r ≠ c.val := fun h => hne (Fin.ext h.symm)
      rw [ite_eq_right hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero]
    · exact Nat.zero_le _
    · intro c _
      have hne' : (prev.getD j.val []).getD u r ≠ c.val := by omega
      rw [ite_eq_right hne']

/-- Pigeonhole bound for the greedy coordinate choice:
`r * rrvColWeight r prev weights u (rrvChooseCoord r u prev weights) ≤ weights.sum`. -/
theorem mul_rrvColWeight_chooseCoord_le {r : ℕ} (hr : 1 ≤ r) (u : ℕ) (prev : List (List ℕ))
    (weights : List ℕ) (hw : weights.length = prev.length) :
    r * rrvColWeight r prev weights u (rrvChooseCoord r u prev weights) ≤ weights.sum := by
  have hmin := (rrvChooseCoord_spec hr u prev weights).2
  calc r * rrvColWeight r prev weights u (rrvChooseCoord r u prev weights)
      = ∑ _c : Fin r, rrvColWeight r prev weights u (rrvChooseCoord r u prev weights) := by
          simp [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ c : Fin r, rrvColWeight r prev weights u c.val :=
          Finset.sum_le_sum fun c _ => hmin c.val c.isLt
    _ ≤ weights.sum := sum_rrvColWeight_le r u prev weights hw

private theorem rrvNextRow_fold_inv {r : ℕ} (hr : 1 ≤ r) (ℓ : ℕ) (prev : List (List ℕ))
    (u : ℕ) (hu : u ≤ ℓ) :
    let st := ((List.range ℓ).take u).foldl (rrvNextRowStep r prev)
      ([], List.replicate prev.length 1)
    st.1.length = u ∧
    (∀ v < u, st.1.getD v r < r) ∧
    st.2.length = prev.length ∧
    (∀ j < prev.length, st.2.getD j 0 =
      2 ^ ((List.range u).filter fun v =>
        decide ((prev.getD j []).getD v r = st.1.getD v r)).length) ∧
    r ^ u * st.2.sum ≤ (r + 1) ^ u * prev.length := by
  induction u with
  | zero =>
    refine ⟨by simp, by simp, by simp, fun j hj => ?_, by simp [List.sum_replicate]⟩
    rw [getD_eq_getElem' _ 0 (by simp [hj])]
    simp
  | succ u ih =>
    obtain ⟨hlen1, hlt1, hlen2, hw_eq, hpot⟩ := ih (Nat.le_of_succ_le hu)
    have htake : (List.range ℓ).take (u + 1) = (List.range ℓ).take u ++ [u] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := ((List.range ℓ).take u).foldl (rrvNextRowStep r prev)
      ([], List.replicate prev.length 1)
    dsimp only [rrvNextRowStep]
    set c := rrvChooseCoord r u prev st.2
    have hc_lt : c < r := (rrvChooseCoord_spec hr u prev st.2).1
    have hget_append : ∀ v < u + 1, (st.1 ++ [c]).getD v r =
        if v < u then st.1.getD v r else c := by
      intro v hv
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hvu | rfl
      · simp only [hvu, ↓reduceIte]
        rw [getD_eq_getElem' (st.1 ++ [c]) r (by simp [hlen1]; omega),
          List.getElem_append_left (by omega), getD_eq_getElem' st.1 r (by omega)]
      · simp only [lt_irrefl, ↓reduceIte]
        rw [getD_eq_getElem' (st.1 ++ [c]) r (by simp [hlen1]),
          List.getElem_append_right (by omega)]
        simp [hlen1]
    refine ⟨by simp [hlen1], ?_, by simp, ?_, ?_⟩
    · intro v hv
      rw [hget_append v hv]
      split_ifs with hvu
      · exact hlt1 v hvu
      · exact hc_lt
    · intro j hj
      rw [getD_eq_getElem' _ 0 (by simp [hj])]
      simp only [List.getElem_map, List.getElem_range]
      rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil,
        List.length_append]
      have hfilt_eq :
          ((List.range u).filter fun v => decide ((prev.getD j []).getD v r =
            (st.1 ++ [c]).getD v r)) =
          ((List.range u).filter fun v => decide ((prev.getD j []).getD v r = st.1.getD v r)) := by
        refine List.filter_congr fun v hv => ?_
        have hvu : v < u := List.mem_range.mp hv
        rw [hget_append v (Nat.lt_succ_of_lt hvu), ite_eq_left hvu]
      rw [hfilt_eq, hget_append u (Nat.lt_succ_self u), ite_eq_right (lt_irrefl u)]
      rw [hw_eq j hj]
      by_cases hmatch : (prev.getD j []).getD u r = c
      · rw [decide_eq_true hmatch, ite_eq_left rfl, ite_eq_left rfl, List.length_singleton,
          pow_succ']
      · rw [decide_eq_false hmatch, ite_eq_right Bool.false_ne_true,
          ite_eq_right Bool.false_ne_true, List.length_nil, add_zero]
    · have hsum_new :
          ((List.range prev.length).map fun j =>
            if decide ((prev.getD j []).getD u r = c) then 2 * st.2.getD j 0
            else st.2.getD j 0).sum =
          st.2.sum + rrvColWeight r prev st.2 u c := by
        rw [rrvColWeight, list_sum_map_range', list_sum_map_range']
        have hst_sum : st.2.sum = ∑ j : Fin prev.length, st.2.getD j.val 0 := by
          have h1 : st.2 = (List.range prev.length).map fun j => st.2.getD j 0 := by
            apply List.ext_getElem
            · simp [hlen2]
            · intro j hj1 _
              simp only [List.getElem_map, List.getElem_range]
              exact (getD_eq_getElem' st.2 0 hj1).symm
          conv_lhs => rw [h1]
          exact list_sum_map_range' prev.length _
        rw [hst_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : (prev.getD j.val []).getD u r = c
        · rw [decide_eq_true h, ite_eq_left rfl, ite_eq_left rfl, two_mul]
        · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true,
            add_zero]
      rw [hsum_new]
      have hpig := mul_rrvColWeight_chooseCoord_le hr u prev st.2 hlen2
      have hstep : r * (st.2.sum + rrvColWeight r prev st.2 u c) ≤ (r + 1) * st.2.sum := by
        rw [mul_add, add_mul, one_mul]
        exact Nat.add_le_add_left hpig _
      calc r ^ (u + 1) * (st.2.sum + rrvColWeight r prev st.2 u c)
          = r ^ u * (r * (st.2.sum + rrvColWeight r prev st.2 u c)) := by rw [pow_succ]; ring
        _ ≤ r ^ u * ((r + 1) * st.2.sum) := Nat.mul_le_mul_left _ hstep
        _ = (r + 1) * (r ^ u * st.2.sum) := by ring
        _ ≤ (r + 1) * ((r + 1) ^ u * prev.length) := Nat.mul_le_mul_left _ hpot
        _ = (r + 1) ^ (u + 1) * prev.length := by rw [pow_succ']; ring

/-- Specification of `rrvNextRow`: length `ℓ`, entries `< r`, and exact integer overlap-sum
bound against all earlier rows in `prev`. -/
theorem rrvNextRow_spec {r : ℕ} (hr : 1 ≤ r) (ℓ : ℕ) (prev : List (List ℕ)) :
    (rrvNextRow r ℓ prev).length = ℓ ∧
    (∀ u < ℓ, (rrvNextRow r ℓ prev).getD u r < r) ∧
    r ^ ℓ * ∑ j : Fin prev.length,
        2 ^ ((List.range ℓ).filter fun u =>
          decide ((prev.getD j.val []).getD u r = (rrvNextRow r ℓ prev).getD u r)).length ≤
      (r + 1) ^ ℓ * prev.length := by
  have h := rrvNextRow_fold_inv hr ℓ prev ℓ le_rfl
  rw [show (List.range ℓ).take ℓ = List.range ℓ by simp] at h
  obtain ⟨hlen1, hlt1, hlen2, hw_eq, hpot⟩ := h
  refine ⟨hlen1, hlt1, ?_⟩
  set st := (List.range ℓ).foldl (rrvNextRowStep r prev) ([], List.replicate prev.length 1)
  have hsum : st.2.sum = ∑ j : Fin prev.length,
      2 ^ ((List.range ℓ).filter fun u =>
        decide ((prev.getD j.val []).getD u r = st.1.getD u r)).length := by
    have h1 : st.2 = (List.range prev.length).map fun j => st.2.getD j 0 := by
      apply List.ext_getElem
      · simp [hlen2]
      · intro j hj1 _
        simp only [List.getElem_map, List.getElem_range]
        exact (getD_eq_getElem' st.2 0 hj1).symm
    conv_lhs => rw [h1]
    rw [list_sum_map_range']
    exact Finset.sum_congr rfl fun j _ => hw_eq j.val j.isLt
  have hst1 : st.1 = rrvNextRow r ℓ prev := rfl
  rw [hst1] at hsum
  rw [← hsum]
  exact hpot

theorem rrvRows_succ (r ℓ m : ℕ) :
    rrvRows r ℓ (m + 1) = rrvRows r ℓ m ++ [rrvNextRow r ℓ (rrvRows r ℓ m)] := by
  simp [rrvRows, List.range_succ]

theorem length_rrvRows (r ℓ m : ℕ) : (rrvRows r ℓ m).length = m := by
  induction m with
  | zero => simp [rrvRows]
  | succ m ih => simp [rrvRows_succ, ih]

theorem rrvRows_take (r ℓ m k : ℕ) (hk : k ≤ m) :
    (rrvRows r ℓ m).take k = rrvRows r ℓ k := by
  induction m with
  | zero =>
    have : k = 0 := by omega
    subst this; simp [rrvRows]
  | succ m ih =>
    rcases Nat.le_succ_iff_eq_or_le.mp hk with rfl | hkm
    · exact List.take_of_length_le (by rw [length_rrvRows])
    · rw [rrvRows_succ, List.take_append_of_le_length (by rw [length_rrvRows]; exact hkm), ih hkm]

theorem rrvRows_getD_eq {r ℓ m i : ℕ} (hi : i < m) :
    (rrvRows r ℓ m).getD i [] = rrvNextRow r ℓ (rrvRows r ℓ i) := by
  have htake := rrvRows_take r ℓ m (i + 1) hi
  have h1 : ((rrvRows r ℓ m).take (i + 1)).getD i [] = (rrvRows r ℓ m).getD i [] := by
    rw [getD_eq_getElem' _ [] (by rw [List.length_take, length_rrvRows]; omega),
      List.getElem_take, getD_eq_getElem' _ [] (by rw [length_rrvRows]; exact hi)]
  rw [← h1, htake, rrvRows_succ, getD_eq_getElem' _ [] (by simp [length_rrvRows]),
    List.getElem_append_right (by rw [length_rrvRows])]
  simp [length_rrvRows]

theorem rrvRows_row_spec {r : ℕ} (hr : 1 ≤ r) (ℓ m : ℕ) {i : ℕ} (hi : i < m) :
    ((rrvRows r ℓ m).getD i []).length = ℓ ∧
    (∀ u < ℓ, ((rrvRows r ℓ m).getD i []).getD u r < r) ∧
    (∀ u < ℓ, ((rrvRows r ℓ m).getD i []).getD u 0 = ((rrvRows r ℓ m).getD i []).getD u r) := by
  rw [rrvRows_getD_eq hi]
  obtain ⟨hlen, hlt, _⟩ := rrvNextRow_spec hr ℓ (rrvRows r ℓ i)
  refine ⟨hlen, hlt, fun u hu => ?_⟩
  rw [getD_eq_getElem' _ 0 (by omega), getD_eq_getElem' _ r (by omega)]

theorem length_rrvDesign (d ℓ m : ℕ) : (rrvDesign d ℓ m).length = m := by
  simp [rrvDesign, length_rrvRows]

/-! ### `NisanWigderson.Design` wrapper and real exponential overlap bound -/

/-- Strictly increasing position embedding of block `i` of `rrvDesign d ℓ m` into `Fin d`. -/
def rrvBlockEmb (d ℓ m : ℕ) (hℓ : 1 ≤ ℓ) (hd : 2 * ℓ ≤ d) (i : Fin m) : Fin ℓ ↪o Fin d :=
  let r := d / ℓ
  have hr : 2 ≤ r := (Nat.le_div_iff_mul_le hℓ).mpr (by omega)
  have hrl : ℓ * r ≤ d := by
    rw [mul_comm]; exact Nat.div_mul_le_self d ℓ
  have hspec := rrvRows_row_spec (by omega : 1 ≤ r) ℓ m i.isLt
  OrderEmbedding.ofStrictMono
    (fun u : Fin ℓ =>
      ⟨u.val * r + ((rrvRows r ℓ m).getD i.val []).getD u.val 0, by
        have hlt := hspec.2.1 u.val u.isLt
        rw [hspec.2.2 u.val u.isLt]
        have h1 : (u.val + 1) * r ≤ ℓ * r := Nat.mul_le_mul_right r u.isLt
        rw [add_mul, one_mul] at h1
        omega⟩)
    (fun u v huv => by
      change u.val * r + _ < v.val * r + _
      have hu := hspec.2.1 u.val u.isLt
      rw [hspec.2.2 u.val u.isLt]
      have hv_ge : (u.val + 1) * r ≤ v.val * r := Nat.mul_le_mul_right r huv
      rw [add_mul, one_mul] at hv_ge
      omega)

/-- The RRV weak design packaged as a `Cslib.Crypto.PRG.NisanWigderson.Design d ℓ ℓ m` (with
trivial worst-case pairwise overlap `ℓ`, while individual rows satisfy the sharp weak-design sum
bound `rrvNWDesign_sum_two_pow_overlap_le_real`). -/
def rrvNWDesign (d ℓ m : ℕ) (hℓ : 1 ≤ ℓ) (hd : 2 * ℓ ≤ d) : Design d ℓ ℓ m where
  block i := Finset.univ.map (rrvBlockEmb d ℓ m hℓ hd i).toEmbedding
  card_block i := by simp
  card_inter_le _ := by
    calc #(Finset.univ.map (rrvBlockEmb d ℓ m hℓ hd _).toEmbedding ∩ _)
        ≤ #(Finset.univ.map (rrvBlockEmb d ℓ m hℓ hd _).toEmbedding) :=
          Finset.card_le_card Finset.inter_subset_left
      _ = ℓ := by simp

theorem rrvNWDesign_orderEmbOfFin (d ℓ m : ℕ) (hℓ : 1 ≤ ℓ) (hd : 2 * ℓ ≤ d) (i : Fin m) :
    ((rrvNWDesign d ℓ m hℓ hd).block i).orderEmbOfFin
      ((rrvNWDesign d ℓ m hℓ hd).card_block i) =
    rrvBlockEmb d ℓ m hℓ hd i :=
  (Finset.orderEmbOfFin_unique' _ fun u => by simp [rrvNWDesign]).symm

theorem rrvNWDesign_restrict_apply (d ℓ m : ℕ) (hℓ : 1 ≤ ℓ) (hd : 2 * ℓ ≤ d)
    (i : Fin m) (z : Fin d → Bool) (u : Fin ℓ) :
    (rrvNWDesign d ℓ m hℓ hd).restrict i z u =
      z (rrvBlockEmb d ℓ m hℓ hd i u) := by
  rw [Design.restrict_apply, rrvNWDesign_orderEmbOfFin]

theorem rrvNWDesign_restrict_eq_design (d ℓ m : ℕ) (hℓ : 1 ≤ ℓ) (hd : 2 * ℓ ≤ d)
    (i : Fin m) (z : Fin d → Bool) :
    List.ofFn ((rrvNWDesign d ℓ m hℓ hd).restrict i z) =
      ((rrvDesign d ℓ m).getD i.val []).map fun pos => (List.ofFn z).getD pos false := by
  have hi_des : i.val < (rrvDesign d ℓ m).length := by rw [length_rrvDesign]; exact i.isLt
  have hi_rows : i.val < (rrvRows (d / ℓ) ℓ m).length := by rw [length_rrvRows]; exact i.isLt
  have hblock : (rrvDesign d ℓ m).getD i.val [] =
      (List.range ℓ).map fun u => u * (d / ℓ) + ((rrvRows (d / ℓ) ℓ m).getD i.val []).getD u 0 := by
    rw [getD_eq_getElem' _ [] hi_des]
    simp only [rrvDesign, List.getElem_map]
    rw [getD_eq_getElem' _ [] hi_rows]
  rw [hblock]
  apply List.ext_getElem
  · simp
  · intro u hu1 hu2
    have hu : u < ℓ := by simpa using hu1
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    rw [rrvNWDesign_restrict_apply]
    have hpos : (rrvBlockEmb d ℓ m hℓ hd i ⟨u, hu⟩).val =
        u * (d / ℓ) + ((rrvRows (d / ℓ) ℓ m).getD i.val []).getD u 0 := rfl
    rw [← hpos, getD_eq_getElem' (List.ofFn z) false (by simp), List.getElem_ofFn]

theorem rrvNWDesign_mem_overlap_iff (d ℓ m : ℕ) (hℓ : 1 ≤ ℓ) (hd : 2 * ℓ ≤ d)
    (i j : Fin m) (u : Fin ℓ) :
    u ∈ (rrvNWDesign d ℓ m hℓ hd).overlap i j ↔
      ((rrvRows (d / ℓ) ℓ m).getD j.val []).getD u.val (d / ℓ) =
        ((rrvRows (d / ℓ) ℓ m).getD i.val []).getD u.val (d / ℓ) := by
  set r := d / ℓ
  have hr : 2 ≤ r := (Nat.le_div_iff_mul_le hℓ).mpr (by omega)
  have hi_spec := rrvRows_row_spec (by omega : 1 ≤ r) ℓ m i.isLt
  have hj_spec := rrvRows_row_spec (by omega : 1 ≤ r) ℓ m j.isLt
  simp only [Design.overlap, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [rrvNWDesign_orderEmbOfFin]
  simp only [rrvNWDesign, Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
  constructor
  · rintro ⟨v, heq⟩
    have hval := congrArg Fin.val heq
    change v.val * r + ((rrvRows r ℓ m).getD j.val []).getD v.val 0 =
      u.val * r + ((rrvRows r ℓ m).getD i.val []).getD u.val 0 at hval
    rw [hj_spec.2.2 v.val v.isLt, hi_spec.2.2 u.val u.isLt] at hval
    have hv_lt := hj_spec.2.1 v.val v.isLt
    have hu_lt := hi_spec.2.1 u.val u.isLt
    have hdiv : v.val = u.val := by
      have h1 : (v.val * r + ((rrvRows r ℓ m).getD j.val []).getD v.val r) / r = v.val := by
        rw [mul_comm v.val r, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv_lt, add_zero]
      have h2 : (u.val * r + ((rrvRows r ℓ m).getD i.val []).getD u.val r) / r = u.val := by
        rw [mul_comm u.val r, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hu_lt, add_zero]
      rw [← h1, hval, h2]
    rw [hdiv] at hval
    omega
  · intro heq
    refine ⟨u, Fin.ext ?_⟩
    change u.val * r + ((rrvRows r ℓ m).getD j.val []).getD u.val 0 =
      u.val * r + ((rrvRows r ℓ m).getD i.val []).getD u.val 0
    rw [hj_spec.2.2 u.val u.isLt, hi_spec.2.2 u.val u.isLt, heq]

theorem rrvNWDesign_card_overlap (d ℓ m : ℕ) (hℓ : 1 ≤ ℓ) (hd : 2 * ℓ ≤ d) (i j : Fin m) :
    #((rrvNWDesign d ℓ m hℓ hd).overlap i j) =
      ((List.range ℓ).filter fun u =>
        decide (((rrvRows (d / ℓ) ℓ m).getD j.val []).getD u (d / ℓ) =
          ((rrvRows (d / ℓ) ℓ m).getD i.val []).getD u (d / ℓ))).length := by
  set r := d / ℓ
  have h1 : #((rrvNWDesign d ℓ m hℓ hd).overlap i j) =
      #(Finset.univ.filter fun u : Fin ℓ =>
        ((rrvRows r ℓ m).getD j.val []).getD u.val r =
          ((rrvRows r ℓ m).getD i.val []).getD u.val r) := by
    congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact rrvNWDesign_mem_overlap_iff d ℓ m hℓ hd i j u
  rw [h1]
  have hfilt_len : ∀ (p : ℕ → Bool) (l : List ℕ),
      (l.filter p).length = (l.map fun u => if p u then 1 else 0).sum := by
    intro p l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases p a <;> simp [ih]
      omega
  rw [hfilt_len, list_sum_map_range', Finset.card_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : ((rrvRows r ℓ m).getD j.val []).getD u.val r =
      ((rrvRows r ℓ m).getD i.val []).getD u.val r
  · rw [ite_eq_left h, decide_eq_true h, ite_eq_left rfl]
  · rw [ite_eq_right h, decide_eq_false h, ite_eq_right Bool.false_ne_true]

/-- Exact integer weak-design bound for `rrvNWDesign`. -/
theorem rrvNWDesign_sum_two_pow_overlap_le_nat (d ℓ m : ℕ) (hℓ : 1 ≤ ℓ) (hd : 2 * ℓ ≤ d)
    (i : Fin m) :
    (d / ℓ) ^ ℓ *
        ∑ j : Fin i.val,
          2 ^ #((rrvNWDesign d ℓ m hℓ hd).overlap i ⟨j.val, lt_trans j.isLt i.isLt⟩) ≤
      (d / ℓ + 1) ^ ℓ * i.val := by
  set r := d / ℓ
  have hr : 1 ≤ r := (Nat.le_div_iff_mul_le hℓ).mpr (by omega)
  have hspec := (rrvNextRow_spec hr ℓ (rrvRows r ℓ i.val)).2.2
  have hlen : (rrvRows r ℓ i.val).length = i.val := length_rrvRows r ℓ i.val
  have hsum_eq :
      ∑ j : Fin i.val,
          2 ^ #((rrvNWDesign d ℓ m hℓ hd).overlap i ⟨j.val, lt_trans j.isLt i.isLt⟩) =
      ∑ j : Fin (rrvRows r ℓ i.val).length,
          2 ^ ((List.range ℓ).filter fun u =>
            decide (((rrvRows r ℓ i.val).getD j.val []).getD u r =
              (rrvNextRow r ℓ (rrvRows r ℓ i.val)).getD u r)).length := by
    refine Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
      (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun j _ => ?_
    rw [rrvNWDesign_card_overlap d ℓ m hℓ hd i ⟨j.val, lt_trans j.isLt i.isLt⟩,
      rrvRows_getD_eq i.isLt, rrvRows_getD_eq (lt_trans j.isLt i.isLt), rrvRows_getD_eq j.isLt]
  rw [hsum_eq]
  simpa [hlen] using hspec

/-- Real exponential weak-design bound: for every `i : Fin m`,
`∑_{j < i} 2 ^ |S_i ∩ S_j| ≤ exp((2 * ℓ)² / d) * i`. -/
theorem rrvNWDesign_sum_two_pow_overlap_le_real (d ℓ m : ℕ) (hℓ : 1 ≤ ℓ) (hd : 2 * ℓ ≤ d)
    (i : Fin m) :
    ∑ j : Fin i.val,
        (2 : ℝ) ^ #((rrvNWDesign d ℓ m hℓ hd).overlap i ⟨j.val, lt_trans j.isLt i.isLt⟩) ≤
      Real.exp ((2 * (ℓ : ℝ)) ^ 2 / (d : ℝ)) * (i.val : ℝ) := by
  set r := d / ℓ
  have hr2 : 2 ≤ r := (Nat.le_div_iff_mul_le hℓ).mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hnat : ((r : ℝ) ^ ℓ) *
      ∑ j : Fin i.val,
        (2 : ℝ) ^ #((rrvNWDesign d ℓ m hℓ hd).overlap i ⟨j.val, lt_trans j.isLt i.isLt⟩) ≤
      ((r + 1 : ℝ) ^ ℓ) * (i.val : ℝ) := by
    exact_mod_cast rrvNWDesign_sum_two_pow_overlap_le_nat d ℓ m hℓ hd i
  have hdiv :
      ∑ j : Fin i.val,
        (2 : ℝ) ^ #((rrvNWDesign d ℓ m hℓ hd).overlap i ⟨j.val, lt_trans j.isLt i.isLt⟩) ≤
      (((r : ℝ) + 1) / (r : ℝ)) ^ ℓ * (i.val : ℝ) := by
    have hpow_pos : (0 : ℝ) < (r : ℝ) ^ ℓ := pow_pos hr_pos ℓ
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hpow_pos]
    linarith
  have hexp1 : (((r : ℝ) + 1) / (r : ℝ)) ^ ℓ ≤ Real.exp ((ℓ : ℝ) / (r : ℝ)) := by
    have h1 : ((r : ℝ) + 1) / (r : ℝ) = 1 / (r : ℝ) + 1 := by field_simp; ring
    rw [h1]
    calc (1 / (r : ℝ) + 1) ^ ℓ
        ≤ (Real.exp (1 / (r : ℝ))) ^ ℓ :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) ℓ
      _ = Real.exp ((ℓ : ℝ) * (1 / (r : ℝ))) := (Real.exp_nat_mul _ ℓ).symm
      _ = Real.exp ((ℓ : ℝ) / (r : ℝ)) := by ring_nf
  have hrat : (ℓ : ℝ) / (r : ℝ) ≤ (2 * (ℓ : ℝ)) ^ 2 / (d : ℝ) := by
    rw [div_le_div_iff₀ hr_pos hd_pos]
    have hd_lt : d < (r + 1) * ℓ := by
      have h1 := Nat.lt_mul_div_succ d hℓ
      rw [mul_comm] at h1; exact h1
    have hd_le_2r : d ≤ 2 * r * ℓ := by
      have : r + 1 ≤ 2 * r := by omega
      calc d ≤ (r + 1) * ℓ := hd_lt.le
        _ ≤ (2 * r) * ℓ := Nat.mul_le_mul_right ℓ this
    have hd_le_R : (d : ℝ) ≤ 2 * (r : ℝ) * (ℓ : ℝ) := by exact_mod_cast hd_le_2r
    have hℓ_nonneg : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
    nlinarith [mul_le_mul_of_nonneg_left hd_le_R hℓ_nonneg]
  exact hdiv.trans (mul_le_mul_of_nonneg_right
    (hexp1.trans (Real.exp_le_exp.mpr hrat)) (Nat.cast_nonneg _))

/-! ### Polynomial-time certificates for `rrvRows` and `rrvDesign` -/

private theorem length_encList_le_of_forall' {α : Type*} (enc : α ↪ List Bool) (l : List α)
    (B : ℕ) (h : ∀ x ∈ l, (enc x).length ≤ B) :
    (encList enc l).length ≤ l.length * (2 * B + 1) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha := h a (List.mem_cons_self ..)
    have hl := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    nlinarith

private theorem length_encList_sum_le_poly (l : List ℕ) :
    (encNat l.sum).length ≤ 2 * (encList encNat l).length := by
  have hsz := Nat.size_sum_le (l := l) (b := (encList encNat l).length) fun n hn => by
    have hmem : (encNat n).length ≤ (encList encNat l).length := by
      rw [length_encList]
      have h1 : 2 * (encNat n).length + 1 ≤
          (l.map fun a => 2 * (encNat a).length + 1).sum :=
        List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hn)
      omega
    rwa [encNat_apply, Nat.size_eq_bits_len] at hmem
  have hlen : l.length ≤ (encList encNat l).length := by
    rw [length_encList]
    have haux : ∀ ls : List ℕ, ls.length ≤ (ls.map fun a => 2 * (encNat a).length + 1).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons a ls ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    exact haux l
  rw [encNat_apply, Nat.size_eq_bits_len]
  have h1 : l.length.size ≤ l.length := Nat.size_le.mpr Nat.lt_two_pow_self
  omega

private theorem listGetDWithInputDyn {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {list : γ → List α} {index : γ → ℕ} {fallback : γ → α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hindex : ComputableInPolyTime index encIn encUnary)
    (hfallback : ComputableInPolyTime fallback encIn encA) :
    ComputableInPolyTime (fun x => (list x).getD (index x) (fallback x)) encIn encA :=
  (ComputableInPolyTime.optionGetDWithInput
    (ComputableInPolyTime.getElem? hlist hindex) hfallback).of_enc_eq fun _ => by
    simp only [List.getD_eq_getElem?_getD]

private theorem computableInPolyTime_rrvColWeight :
    ComputableInPolyTime
      (fun p : (((ℕ × List (List ℕ)) × List ℕ) × ℕ) × ℕ =>
        rrvColWeight p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encUnary (encList (encList encUnary)))
        (encList encNat)) encUnary) encUnary)
      encNat := by
  let e1 := encPair encUnary (encList (encList encUnary))
  let e2 := encPair e1 (encList encNat)
  let e3 := encPair e2 encUnary
  let eIn := encPair e3 encUnary
  have hp := ComputableInPolyTime.fst e3 encUnary
  have hc := ComputableInPolyTime.snd e3 encUnary
  have hp2 := (ComputableInPolyTime.fst e2 encUnary).comp hp
  have hu := (ComputableInPolyTime.snd e2 encUnary).comp hp
  have hp1 := (ComputableInPolyTime.fst e1 (encList encNat)).comp hp2
  have hw := (ComputableInPolyTime.snd e1 (encList encNat)).comp hp2
  have hr := (ComputableInPolyTime.fst encUnary (encList (encList encUnary))).comp hp1
  have hprev := (ComputableInPolyTime.snd encUnary (encList (encList encUnary))).comp hp1
  have hlen := (ComputableInPolyTime.length (enc := encList encUnary)).comp hprev
  have hrange := ComputableInPolyTime.unary_range' hlen
  have hbody : ComputableInPolyTime
      (fun q : ((((ℕ × List (List ℕ)) × List ℕ) × ℕ) × ℕ) × ℕ =>
        if decide (((q.1.1.1.1.2.getD q.2 []).getD q.1.1.2 q.1.1.1.1.1) = q.1.2) then
          q.1.1.1.2.getD q.2 0
        else 0)
      (encPair eIn encUnary) encNat := by
    have hq1 := ComputableInPolyTime.fst eIn encUnary
    have hqj := ComputableInPolyTime.snd eIn encUnary
    have hrow := (ComputableInPolyTime.listGetD (encA := encList encUnary) ([] : List ℕ)).comp
      ((hprev.comp hq1).prod hqj)
    have hentry := listGetDWithInputDyn hrow (hu.comp hq1) (hr.comp hq1)
    have hcond := ComputableInPolyTime.decide_eq' hentry (hc.comp hq1)
    have hwt := (ComputableInPolyTime.listGetD (encA := encNat) 0).comp ((hw.comp hq1).prod hqj)
    exact ComputableInPolyTime.ite_decide hcond hwt (.const 0)
  have hmap := ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id' hrange
  exact ComputableInPolyTime.binary_sum.comp hmap

private theorem computableInPolyTime_rrvChooseCoord :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (List ℕ)) × List ℕ =>
        rrvChooseCoord p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) (encList (encList encUnary))) (encList encNat))
      encUnary := by
  let e1 := encPair encUnary encUnary
  let e2 := encPair e1 (encList (encList encUnary))
  let eIn := encPair e2 (encList encNat)
  have h12 := ComputableInPolyTime.fst e2 (encList encNat)
  have hw := ComputableInPolyTime.snd e2 (encList encNat)
  have hru := (ComputableInPolyTime.fst e1 (encList (encList encUnary))).comp h12
  have hprev := (ComputableInPolyTime.snd e1 (encList (encList encUnary))).comp h12
  have hr := (ComputableInPolyTime.fst encUnary encUnary).comp hru
  have hu := (ComputableInPolyTime.snd encUnary encUnary).comp hru
  let encPar := encPair (encPair (encPair encUnary (encList (encList encUnary)))
    (encList encNat)) encUnary
  let encAcc := encPair encUnary encNat
  have hpar : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (List ℕ)) × List ℕ =>
        (((p.1.1.1, p.1.2), p.2), p.1.1.2))
      eIn encPar :=
    ((hr.prod hprev).prod hw).prod hu
  have hlist := ComputableInPolyTime.unary_range' hr
  have hinitW := computableInPolyTime_rrvColWeight.comp (hpar.prod (.const 0))
  have hinit : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (List ℕ)) × List ℕ =>
        (0, rrvColWeight p.1.1.1 p.1.2 p.2 p.1.1.2 0))
      eIn encAcc :=
    (ComputableInPolyTime.const 0).prod hinitW
  have hstep : ComputableInPolyTime
      (fun q : (((((ℕ × List (List ℕ)) × List ℕ) × ℕ) × (ℕ × ℕ)) × ℕ) =>
        let w := rrvColWeight q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.2
        if decide (w < q.1.2.2) then (q.2, w) else q.1.2)
      (encPair (encPair encPar encAcc) encUnary) encAcc := by
    have hq1 := ComputableInPolyTime.fst (encPair encPar encAcc) encUnary
    have hqc := ComputableInPolyTime.snd (encPair encPar encAcc) encUnary
    have hqp := (ComputableInPolyTime.fst encPar encAcc).comp hq1
    have hqbest := (ComputableInPolyTime.snd encPar encAcc).comp hq1
    have hqw := computableInPolyTime_rrvColWeight.comp (hqp.prod hqc)
    have hqbest2 := (ComputableInPolyTime.snd encUnary encNat).comp hqbest
    have hlt := ComputableInPolyTime.binary_lt' hqw hqbest2
    exact ComputableInPolyTime.ite_decide hlt (hqc.prod hqw) hqbest
  have hB : PolyBounded (fun p => (eIn p).length) (fun p => 4 * (eIn p).length + 8) :=
    PolyBounded.of_forall_le 8 1 fun _ => by simp only [pow_one]; omega
  let stepFn : (((ℕ × List (List ℕ)) × List ℕ) × ℕ) → ℕ × ℕ → ℕ → ℕ × ℕ :=
    fun par best c =>
      let w := rrvColWeight par.1.1.1 par.1.1.2 par.1.2 par.2 c
      if decide (w < best.2) then (c, w) else best
  have hfold := ComputableInPolyTime.foldlWith (step := stepFn) hpar hlist hinit hstep hB
    fun p k hk => by
    have hkr : k ≤ p.1.1.1 := by simpa using hk
    obtain ⟨h1, _, _, _, h5⟩ := rrvChooseCoord_fold_inv p.1.1.1 p.1.1.2 p.1.2 p.2 k hkr
    have hr_le : p.1.1.1 ≤ (eIn p).length := by
      simp only [eIn, e2, e1, length_encPair, encUnary_apply, List.length_replicate]; omega
    have hw_le : (encList encNat p.2).length ≤ (eIn p).length := by
      simp only [eIn, length_encPair]; omega
    have hcol0_le : rrvColWeight p.1.1.1 p.1.2 p.2 p.1.1.2 0 ≤
        ((List.range p.1.2.length).map fun j => p.2.getD j 0).sum := by
      rw [rrvColWeight, list_sum_map_range', list_sum_map_range']
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs <;> omega
    have hsum_le : ((List.range p.1.2.length).map fun j => p.2.getD j 0).sum ≤ p.2.sum := by
      have htake : ((List.range p.1.2.length).map fun j => p.2.getD j 0).sum =
          (p.2.take p.1.2.length).sum := by
        rw [list_sum_map_range']
        have hlen_t : (p.2.take p.1.2.length).length = min p.1.2.length p.2.length :=
          List.length_take
        have hsum_take : (p.2.take p.1.2.length).sum =
            ∑ j : Fin (min p.1.2.length p.2.length), p.2.getD j.val 0 := by
          have heq : p.2.take p.1.2.length =
              (List.range (min p.1.2.length p.2.length)).map fun j => p.2.getD j 0 := by
            apply List.ext_getElem
            · simp
            · intro j hj1 _
              simp only [List.getElem_take, List.getElem_map, List.getElem_range]
              rw [getD_eq_getElem' p.2 0 (by simp at hj1; omega)]
          conv_lhs => rw [heq]
          exact list_sum_map_range' _ _
        rw [hsum_take]
        have hsplit : ∑ j : Fin p.1.2.length, p.2.getD j.val 0 =
            ∑ j : Fin (min p.1.2.length p.2.length), p.2.getD j.val 0 := by
          refine Finset.sum_bij_ne_zero (fun j _ hj => ⟨j.val, by
              have hlt : j.val < p.2.length := by
                by_contra hge
                have : p.2.getD j.val 0 = 0 := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
                    Option.getD_none]
                exact hj this
              exact lt_min j.isLt hlt⟩)
            (fun _ _ _ => Finset.mem_univ _)
            (fun a _ _ b _ _ h => Fin.ext (Fin.mk.inj h))
            (fun b _ hb => ⟨⟨b.val, lt_of_lt_of_le b.isLt (min_le_left _ _)⟩,
              Finset.mem_univ _, hb, Fin.ext rfl⟩)
            fun _ _ _ => rfl
        exact hsplit
      rw [htake]
      have hsplit2 : p.2 = p.2.take p.1.2.length ++ p.2.drop p.1.2.length :=
        (List.take_append_drop _ _).symm
      conv_rhs => rw [hsplit2, List.sum_append]
      exact Nat.le_add_right _ _
    set best := ((List.range p.1.1.1).take k).foldl
      (stepFn (((p.1.1.1, p.1.2), p.2), p.1.1.2))
      (0, rrvColWeight p.1.1.1 p.1.2 p.2 p.1.1.2 0)
    have hbest2_len : (encNat best.2).length ≤ 2 * (eIn p).length := by
      have hle : best.2 ≤ p.2.sum := h5.trans (hcol0_le.trans hsum_le)
      have h1' : (encNat best.2).length ≤ (encNat p.2.sum).length := by
        rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
        exact Nat.size_le_size hle
      exact h1'.trans ((length_encList_sum_le_poly p.2).trans (by omega))
    simp only [encAcc, length_encPair, encUnary_apply, List.length_replicate, Function.comp_apply]
    change 2 * best.1 + 1 + (encNat best.2).length ≤ 4 * (eIn p).length + 8
    have h1' : best.1 ≤ k := h1
    omega
  exact (ComputableInPolyTime.fst encUnary encNat).comp hfold

private theorem computableInPolyTime_rrvNextRowStep :
    ComputableInPolyTime
      (fun q : (((ℕ × List (List ℕ)) × (List ℕ × List ℕ)) × ℕ) =>
        rrvNextRowStep q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary (encList (encList encUnary)))
        (encPair (encList encUnary) (encList encNat))) encUnary)
      (encPair (encList encUnary) (encList encNat)) := by
  let ePar := encPair encUnary (encList (encList encUnary))
  let eAcc := encPair (encList encUnary) (encList encNat)
  let eIn := encPair (encPair ePar eAcc) encUnary
  have hq1 := ComputableInPolyTime.fst (encPair ePar eAcc) encUnary
  have hu := ComputableInPolyTime.snd (encPair ePar eAcc) encUnary
  have hpar := (ComputableInPolyTime.fst ePar eAcc).comp hq1
  have hacc := (ComputableInPolyTime.snd ePar eAcc).comp hq1
  have hr := (ComputableInPolyTime.fst encUnary (encList (encList encUnary))).comp hpar
  have hprev := (ComputableInPolyTime.snd encUnary (encList (encList encUnary))).comp hpar
  have hrow := (ComputableInPolyTime.fst (encList encUnary) (encList encNat)).comp hacc
  have hw := (ComputableInPolyTime.snd (encList encUnary) (encList encNat)).comp hacc
  have hc := computableInPolyTime_rrvChooseCoord.comp (((hr.prod hu).prod hprev).prod hw)
  have hsnoc := (ComputableInPolyTime.listAppend encUnary).comp
    (hrow.prod ((ComputableInPolyTime.cons encUnary).comp (hc.prod (.const []))))
  have hlen := (ComputableInPolyTime.length (enc := encList encUnary)).comp hprev
  have hrange := ComputableInPolyTime.unary_range' hlen
  have hbody : ComputableInPolyTime
      (fun p : ((((ℕ × List (List ℕ)) × (List ℕ × List ℕ)) × ℕ) × ℕ) =>
        let c := rrvChooseCoord p.1.1.1.1 p.1.2 p.1.1.1.2 p.1.1.2.2
        if decide (((p.1.1.1.2.getD p.2 []).getD p.1.2 p.1.1.1.1) = c) then
          2 * p.1.1.2.2.getD p.2 0
        else p.1.1.2.2.getD p.2 0)
      (encPair eIn encUnary) encNat := by
    have hp1 := ComputableInPolyTime.fst eIn encUnary
    have hpj := ComputableInPolyTime.snd eIn encUnary
    have hrowj := (ComputableInPolyTime.listGetD (encA := encList encUnary) []).comp
      ((hprev.comp hp1).prod hpj)
    have hent := listGetDWithInputDyn hrowj (hu.comp hp1) (hr.comp hp1)
    have hcond := ComputableInPolyTime.decide_eq' hent (hc.comp hp1)
    have hwtj := (ComputableInPolyTime.listGetD (encA := encNat) 0).comp
      ((hw.comp hp1).prod hpj)
    have h2wtj := ComputableInPolyTime.binary_mul' (.const 2) hwtj
    exact ComputableInPolyTime.ite_decide hcond h2wtj hwtj
  have hnewW := ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id' hrange
  exact hsnoc.prod hnewW

private theorem computableInPolyTime_rrvNextRow :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℕ) => rrvNextRow p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList (encList encUnary)))
      (encList encUnary) := by
  let e1 := encPair encUnary encUnary
  let eIn := encPair e1 (encList (encList encUnary))
  have h1 := ComputableInPolyTime.fst e1 (encList (encList encUnary))
  have hprev := ComputableInPolyTime.snd e1 (encList (encList encUnary))
  have hr := (ComputableInPolyTime.fst encUnary encUnary).comp h1
  have hℓ := (ComputableInPolyTime.snd encUnary encUnary).comp h1
  have hpar := hr.prod hprev
  have hlist := ComputableInPolyTime.unary_range' hℓ
  have hlen := (ComputableInPolyTime.length (enc := encList encUnary)).comp hprev
  have hinitW := ComputableInPolyTime.replicate hlen (.const (encOut := encNat) 1)
  have hinit := (ComputableInPolyTime.const (encOut := encList encUnary) ([] : List ℕ)).prod hinitW
  have hB : PolyBounded (fun p => (eIn p).length)
      (fun p => 8 * ((eIn p).length + 1) ^ 2 + 8) :=
    PolyBounded.of_forall_le 16 2 fun x => by
      have : 1 ≤ ((eIn x).length + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
      omega
  have hfold := ComputableInPolyTime.foldlWith (encA := encUnary)
    (step := fun (par : ℕ × List (List ℕ)) (acc : List ℕ × List ℕ) (u : ℕ) =>
      rrvNextRowStep par.1 par.2 acc u)
    hpar hlist hinit computableInPolyTime_rrvNextRowStep hB fun p u hu => by
      have huℓ : u ≤ p.1.2 := by simpa using hu
      set L := (eIn p).length
      have hr_le : p.1.1 ≤ L := by
        simp only [L, eIn, e1, length_encPair, encUnary_apply, List.length_replicate]; omega
      have hℓ_le : p.1.2 ≤ L := by
        simp only [L, eIn, e1, length_encPair, encUnary_apply, List.length_replicate]; omega
      have hprev_le : p.2.length ≤ L := by
        have hlen_l : p.2.length ≤ (encList (encList encUnary) p.2).length := by
          rw [length_encList]
          induction p.2 with
          | nil => simp
          | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
        have : (encList (encList encUnary) p.2).length ≤ L := by
          simp only [L, eIn, length_encPair]; omega
        omega
      -- Even when `r = 0`, every chosen coordinate is `0 ≤ r` and every weight doubles at most `u`
      -- times from `1`, so `≤ 2 ^ u ≤ 2 ^ ℓ`!
      have hst_bound : ∀ k ≤ p.1.2,
          let st := ((List.range p.1.2).take k).foldl (rrvNextRowStep p.1.1 p.2)
            ([], List.replicate p.2.length 1)
          st.1.length = k ∧ (∀ x ∈ st.1, x ≤ p.1.1) ∧
          st.2.length = p.2.length ∧ (∀ w ∈ st.2, w ≤ 2 ^ k) := by
        intro k hk
        induction k with
        | zero =>
          refine ⟨by simp, by simp, by simp, ?_⟩
          intro w hw
          have : w = 1 := List.eq_of_mem_replicate hw
          omega
        | succ k ihk =>
          obtain ⟨h1', h2', h3', h4'⟩ := ihk (Nat.le_of_succ_le hk)
          have htake : (List.range p.1.2).take (k + 1) = (List.range p.1.2).take k ++ [k] := by
            rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
          rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
          set st := ((List.range p.1.2).take k).foldl (rrvNextRowStep p.1.1 p.2)
            ([], List.replicate p.2.length 1)
          dsimp only [rrvNextRowStep]
          have hc_le : rrvChooseCoord p.1.1 k p.2 st.2 ≤ p.1.1 := by
            have hinv := rrvChooseCoord_fold_inv p.1.1 k p.2 st.2 p.1.1 le_rfl
            rw [show (List.range p.1.1).take p.1.1 = List.range p.1.1 by simp] at hinv
            exact hinv.1
          refine ⟨by simp [h1'], ?_, by simp, ?_⟩
          · intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact h2' x hx
            · simp only [List.mem_singleton] at hx; omega
          · intro w hw
            simp only [List.mem_map, List.mem_range] at hw
            obtain ⟨j, hj, rfl⟩ := hw
            have hget : st.2.getD j 0 ≤ 2 ^ k := by
              rw [getD_eq_getElem' _ 0 (by omega)]
              exact h4' _ (List.getElem_mem _)
            rw [pow_succ']
            split_ifs <;> omega
      obtain ⟨hrow_len, hrow_le, hw_len, hw_le⟩ := hst_bound u huℓ
      have hrow_enc : (encList encUnary (((List.range p.1.2).take u).foldl
          (rrvNextRowStep p.1.1 p.2) ([], List.replicate p.2.length 1)).1).length ≤
          u * (2 * p.1.1 + 1) := by
        calc _ ≤ _ * (2 * p.1.1 + 1) :=
              length_encList_le_of_forall' encUnary _ p.1.1 fun x hx => by
                simpa [encUnary_apply] using hrow_le x hx
          _ = u * (2 * p.1.1 + 1) := by rw [hrow_len]
      have hw_enc : (encList encNat (((List.range p.1.2).take u).foldl
          (rrvNextRowStep p.1.1 p.2) ([], List.replicate p.2.length 1)).2).length ≤
          p.2.length * (2 * (u + 1) + 1) := by
        calc _ ≤ _ * (2 * (u + 1) + 1) :=
              length_encList_le_of_forall' encNat _ (u + 1) fun w hw => by
                rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
                exact (hw_le w hw).trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self u))
          _ = p.2.length * (2 * (u + 1) + 1) := by rw [hw_len]
      simp only [length_encPair, Function.comp_apply]
      have h1' : u * (2 * p.1.1 + 1) ≤ L * (2 * L + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h2' : p.2.length * (2 * (u + 1) + 1) ≤ L * (2 * L + 3) :=
        Nat.mul_le_mul hprev_le (by omega)
      nlinarith only [hrow_enc, hw_enc, h1', h2']
  exact (ComputableInPolyTime.fst (encList encUnary) (encList encNat)).comp hfold

/-- Polynomial-time certificate for `rrvRows` in unary `(r, ℓ, m)`. -/
theorem computableInPolyTime_rrvRows :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => rrvRows p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList (encList encUnary)) := by
  let e1 := encPair encUnary encUnary
  let eIn := encPair e1 encUnary
  have h1 := ComputableInPolyTime.fst e1 encUnary
  have hm := ComputableInPolyTime.snd e1 encUnary
  have hlist := ComputableInPolyTime.unary_range' hm
  have hinit := ComputableInPolyTime.const (α := (ℕ × ℕ) × ℕ) (encIn := eIn)
    (encOut := encList (encList encUnary)) ([] : List (List ℕ))
  have hstep : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × List (List ℕ)) × ℕ) =>
        q.1.2 ++ [rrvNextRow q.1.1.1 q.1.1.2 q.1.2])
      (encPair (encPair e1 (encList (encList encUnary))) encUnary)
      (encList (encList encUnary)) := by
    have hq1 := ComputableInPolyTime.fst (encPair e1 (encList (encList encUnary))) encUnary
    have hprev := (ComputableInPolyTime.snd e1 (encList (encList encUnary))).comp hq1
    have hnxt := computableInPolyTime_rrvNextRow.comp hq1
    exact (ComputableInPolyTime.listAppend (encList encUnary)).comp
      (hprev.prod ((ComputableInPolyTime.cons (encList encUnary)).comp (hnxt.prod (.const []))))
  have hB : PolyBounded (fun p => (eIn p).length)
      (fun p => 8 * ((eIn p).length + 1) ^ 3 + 8) :=
    PolyBounded.of_forall_le 16 3 fun x => by
      have : 1 ≤ ((eIn x).length + 1) ^ 3 := Nat.one_le_pow 3 _ (Nat.succ_pos _)
      omega
  exact ComputableInPolyTime.foldlWith (encA := encUnary)
    (step := fun (par : ℕ × ℕ) (prev : List (List ℕ)) (_ : ℕ) =>
      prev ++ [rrvNextRow par.1 par.2 prev])
    h1 hlist hinit hstep hB fun p k hk => by
    have hkm : k ≤ p.2 := by simpa using hk
    have htake : ((List.range p.2).take k).foldl
        (fun prev (_ : ℕ) => prev ++ [rrvNextRow p.1.1 p.1.2 prev]) [] =
        rrvRows p.1.1 p.1.2 k := by
      have : (List.range p.2).take k = List.range k := by
        apply List.ext_getElem <;> simp [hkm]
      rw [this]; rfl
    rw [htake]
    set L := (eIn p).length
    have hr_le : p.1.1 ≤ L := by
      simp only [L, eIn, e1, length_encPair, encUnary_apply, List.length_replicate]; omega
    have hℓ_le : p.1.2 ≤ L := by
      simp only [L, eIn, e1, length_encPair, encUnary_apply, List.length_replicate]; omega
    have hm_le : p.2 ≤ L := by
      simp only [L, eIn, length_encPair, encUnary_apply, List.length_replicate]; omega
    have hrow_bd : ∀ row ∈ rrvRows p.1.1 p.1.2 k,
        (encList encUnary row).length ≤ p.1.2 * (2 * p.1.1 + 1) := by
      intro row hmem
      have hspec_all : ∀ j, ∀ row' ∈ rrvRows p.1.1 p.1.2 j,
          row'.length = p.1.2 ∧ ∀ x ∈ row', x ≤ p.1.1 := by
        intro j
        induction j with
        | zero => simp [rrvRows]
        | succ j ihj =>
          intro row' hr'
          rw [rrvRows_succ] at hr'
          rcases List.mem_append.mp hr' with hr' | hr'
          · exact ihj row' hr'
          · simp only [List.mem_singleton] at hr'
            subst hr'
            have hinv : ∀ u ≤ p.1.2,
                let st := ((List.range p.1.2).take u).foldl
                  (rrvNextRowStep p.1.1 (rrvRows p.1.1 p.1.2 j))
                  ([], List.replicate (rrvRows p.1.1 p.1.2 j).length 1)
                st.1.length = u ∧ ∀ x ∈ st.1, x ≤ p.1.1 := by
              intro u hu
              induction u with
              | zero => simp
              | succ u ihu =>
                obtain ⟨h1', h2'⟩ := ihu (Nat.le_of_succ_le hu)
                have ht : (List.range p.1.2).take (u + 1) = (List.range p.1.2).take u ++ [u] := by
                  rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
                rw [ht, List.foldl_append, List.foldl_cons, List.foldl_nil]
                set st := ((List.range p.1.2).take u).foldl
                  (rrvNextRowStep p.1.1 (rrvRows p.1.1 p.1.2 j))
                  ([], List.replicate (rrvRows p.1.1 p.1.2 j).length 1)
                dsimp only [rrvNextRowStep]
                have hc_le : rrvChooseCoord p.1.1 u (rrvRows p.1.1 p.1.2 j) st.2 ≤ p.1.1 := by
                  have hi := rrvChooseCoord_fold_inv p.1.1 u (rrvRows p.1.1 p.1.2 j) st.2
                    p.1.1 le_rfl
                  rw [show (List.range p.1.1).take p.1.1 = List.range p.1.1 by simp] at hi
                  exact hi.1
                refine ⟨by simp [h1'], fun x hx => ?_⟩
                rcases List.mem_append.mp hx with hx | hx
                · exact h2' x hx
                · simp only [List.mem_singleton] at hx; omega
            have hfin := hinv p.1.2 le_rfl
            rw [show (List.range p.1.2).take p.1.2 = List.range p.1.2 by simp] at hfin
            exact hfin
      obtain ⟨hlen_r, hle_r⟩ := hspec_all k row hmem
      calc (encList encUnary row).length
          ≤ row.length * (2 * p.1.1 + 1) :=
            length_encList_le_of_forall' encUnary row p.1.1 fun x hx => by
              simpa [encUnary_apply] using hle_r x hx
        _ = p.1.2 * (2 * p.1.1 + 1) := by rw [hlen_r]
    have henc_le := length_encList_le_of_forall' (encList encUnary) (rrvRows p.1.1 p.1.2 k)
      (p.1.2 * (2 * p.1.1 + 1)) hrow_bd
    rw [length_rrvRows] at henc_le
    have hmul : k * (2 * (p.1.2 * (2 * p.1.1 + 1)) + 1) ≤
        L * (2 * (L * (2 * L + 1)) + 1) :=
      Nat.mul_le_mul (by omega)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hℓ_le (by omega))) 1)
    have hcub : L * (2 * (L * (2 * L + 1)) + 1) ≤ 8 * (L + 1) ^ 3 + 8 := by nlinarith
    exact henc_le.trans (hmul.trans hcub)

/-- Polynomial-time certificate for `rrvDesign` in unary `(d, ℓ, m)`. -/
theorem computableInPolyTime_rrvDesign :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => rrvDesign p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList (encList encUnary)) := by
  let e1 := encPair encUnary encUnary
  let eIn := encPair e1 encUnary
  have h1 := ComputableInPolyTime.fst e1 encUnary
  have hm := ComputableInPolyTime.snd e1 encUnary
  have hd := (ComputableInPolyTime.fst encUnary encUnary).comp h1
  have hℓ := (ComputableInPolyTime.snd encUnary encUnary).comp h1
  have hr := ComputableInPolyTime.unary_div.comp (hd.prod hℓ)
  have hrows := computableInPolyTime_rrvRows.comp ((hr.prod hℓ).prod hm)
  have hbody : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × List ℕ =>
        (List.range q.1.1.2).map fun u => u * (q.1.1.1 / q.1.1.2) + q.2.getD u 0)
      (encPair eIn (encList encUnary)) (encList encUnary) := by
    let eQ := encPair eIn (encList encUnary)
    have hq1 := ComputableInPolyTime.fst eIn (encList encUnary)
    have hqrow := ComputableInPolyTime.snd eIn (encList encUnary)
    have hqrange := ComputableInPolyTime.unary_range' (hℓ.comp hq1)
    have hinner : ComputableInPolyTime
        (fun s : (((ℕ × ℕ) × ℕ) × List ℕ) × ℕ =>
          s.2 * (s.1.1.1.1 / s.1.1.1.2) + s.1.2.getD s.2 0)
        (encPair eQ encUnary) encUnary := by
      have hs1 := ComputableInPolyTime.fst eQ encUnary
      have hsu := ComputableInPolyTime.snd eQ encUnary
      have hsr := (hr.comp hq1).comp hs1
      have hmul := ComputableInPolyTime.unary_mul' hsu hsr
      have hget := (ComputableInPolyTime.listGetD (encA := encUnary) 0).comp
        ((hqrow.comp hs1).prod hsu)
      exact ComputableInPolyTime.unary_add' hmul hget
    exact ComputableInPolyTime.mapWithInput hqrange hinner
  exact ComputableInPolyTime.mapWithInput hrows hbody

/-! ### Private sanity example -/

private example : (rrvDesign 6 2 3).length = 3 := length_rrvDesign 6 2 3

end CslibFrontier.Crypto.PRG
