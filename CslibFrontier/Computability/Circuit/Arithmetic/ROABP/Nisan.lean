module

public import CslibFrontier.Computability.Circuit.Arithmetic.ROABP
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Supported
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Layered Read-Once Oblivious Algebraic Branching Programs and Nisan Characterization

This module defines layered read-once oblivious algebraic branching programs (`ROABP`),
optimal ordered and unordered ROABP widths (`roWidthInOrder`, `roWidth`), and Nisan coefficient
matrices (`nisanMatrix`, `nisanRank`), proves equivalence with the matrix-product formulation
`Cslib.Circuits.Arithmetic.roabpProd`, and establishes Nisan's exact rank characterization of
layer widths over arbitrary fields.

## Main definitions

* `CslibFrontier.Circuits.Arithmetic.ROABP`: layered read-once oblivious algebraic
  branching program computing an `n`-variate polynomial in variable order `σ ∈ Equiv.Perm (Fin n)`.
* `CslibFrontier.Circuits.Arithmetic.ROABP.width`, `roWidthInOrder`, `roWidth`:
  program width, optimal width in a fixed variable order, and minimum width over all orders.
* `CslibFrontier.Circuits.Arithmetic.nisanMatrix`, `nisanRowSpace`, `nisanRank`:
  the Nisan partial-derivative / coefficient matrix for a variable subset and its rank.

## Main results

* `CslibFrontier.Circuits.Arithmetic.ROABP.exists_roabpProd`, `ROABP.ofRoabpProd`:
  equivalence between layered `ROABP` and `Cslib.Circuits.Arithmetic.roabpProd`.
* `CslibFrontier.Circuits.Arithmetic.ROABP.nisanRank_le_layerWidth`: lower bound on every
  layer width by the corresponding prefix Nisan rank.
* `CslibFrontier.Circuits.Arithmetic.exists_roabp_layerWidth_eq_nisanRank`: construction
  of an ROABP achieving exact Nisan rank at every layer.
* `CslibFrontier.Circuits.Arithmetic.roWidthInOrder_eq_sup_nisanRank`: exact equality
  between optimal ordered ROABP width and maximum prefix Nisan rank.
-/

public section

open scoped Polynomial Matrix

namespace CslibFrontier.Circuits.Arithmetic

open Finset MvPolynomial

section ROABPModel

variable {F : Type*} [Field F] {n : ℕ}

/-- A **Read-Once Oblivious Algebraic Branching Program (ROABP)** over a field `F` in `n`
variables: a layered directed acyclic graph with
layers `0, …, n`, a single source in layer `0`, a single sink in layer `n`, a variable ordering
`order : Equiv.Perm (Fin n)`, and univariate polynomial edge labels in `x_{order i}` between
layer `i` and layer `i + 1`. -/
structure ROABP (F : Type*) [Field F] (n : ℕ) where
  /-- The variable ordering `σ ∈ S_n` read by the layers. -/
  order : Equiv.Perm (Fin n)
  /-- The number of vertices in each layer `0, …, n`. -/
  layerWidth : Fin (n + 1) → ℕ
  /-- Layer `0` contains a single source vertex. -/
  source_eq : layerWidth 0 = 1
  /-- Layer `n` contains a single sink vertex. -/
  sink_eq : layerWidth (Fin.last n) = 1
  /-- Univariate polynomial weights on edges from layer `i` to layer `i + 1`. -/
  edge : (i : Fin n) →
    Matrix (Fin (layerWidth i.castSucc)) (Fin (layerWidth i.succ)) F[X]

namespace ROABP

/-- The width of an ROABP: the maximum number of vertices in any of its `n + 1` layers. -/
def width (R : ROABP F n) : ℕ :=
  Finset.univ.sup R.layerWidth

theorem layerWidth_le_width (R : ROABP F n) (i : Fin (n + 1)) : R.layerWidth i ≤ R.width :=
  Finset.le_sup (f := R.layerWidth) (Finset.mem_univ i)

theorem width_le_iff (R : ROABP F n) {w : ℕ} : R.width ≤ w ↔ ∀ i, R.layerWidth i ≤ w := by
  simp [width]

theorem one_le_width (R : ROABP F n) : 1 ≤ R.width := by
  rw [← R.source_eq]
  exact R.layerWidth_le_width 0

/-- The polynomial computed from the source vertex to vertex `j` of layer `k`. -/
noncomputable def prefixPoly (R : ROABP F n) :
    (k : ℕ) → (hk : k ≤ n) → Fin (R.layerWidth ⟨k, Nat.lt_succ_of_le hk⟩) →
      MvPolynomial (Fin n) F
  | 0, _, _ => 1
  | k + 1, hk, j =>
    ∑ i : Fin (R.layerWidth ⟨k, by omega⟩),
      R.prefixPoly k (by omega) i *
        Polynomial.aeval (X (R.order ⟨k, hk⟩) : MvPolynomial (Fin n) F)
          (R.edge ⟨k, hk⟩ i j)

/-- The polynomial computed from vertex `i` of layer `k` through the remaining `m` layers to
the sink, where `k + m = n`. -/
noncomputable def suffixPoly (R : ROABP F n) :
    (m k : ℕ) → (hkm : k + m = n) → Fin (R.layerWidth ⟨k, by omega⟩) →
      MvPolynomial (Fin n) F
  | 0, _, _, _ => 1
  | m + 1, k, hkm, i =>
    ∑ j : Fin (R.layerWidth ⟨k + 1, by omega⟩),
      Polynomial.aeval (X (R.order ⟨k, by omega⟩) : MvPolynomial (Fin n) F)
        (R.edge ⟨k, by omega⟩ i j) *
      R.suffixPoly m (k + 1) (by omega) j

/-- The polynomial computed by the ROABP: the value at the unique sink vertex in layer `n`. -/
noncomputable def evalPoly (R : ROABP F n) : MvPolynomial (Fin n) F :=
  ∑ j : Fin (R.layerWidth (Fin.last n)), R.prefixPoly n le_rfl j

theorem prefixPoly_zero (R : ROABP F n) (j : Fin (R.layerWidth 0)) :
    R.prefixPoly 0 (Nat.zero_le n) j = 1 := by
  simp [prefixPoly]

theorem prefixPoly_succ (R : ROABP F n) (k : ℕ) (hk : k + 1 ≤ n)
    (j : Fin (R.layerWidth ⟨k + 1, Nat.lt_succ_of_le hk⟩)) :
    R.prefixPoly (k + 1) hk j =
      ∑ i : Fin (R.layerWidth ⟨k, by omega⟩),
        R.prefixPoly k (by omega) i *
          Polynomial.aeval (X (R.order ⟨k, hk⟩) : MvPolynomial (Fin n) F)
            (R.edge ⟨k, hk⟩ i j) := by
  simp [prefixPoly]

theorem suffixPoly_zero (R : ROABP F n) (k : ℕ) (hk : k + 0 = n)
    (i : Fin (R.layerWidth ⟨k, by omega⟩)) :
    R.suffixPoly 0 k hk i = 1 := by
  simp [suffixPoly]

theorem suffixPoly_succ (R : ROABP F n) (m k : ℕ) (hkm : k + (m + 1) = n)
    (i : Fin (R.layerWidth ⟨k, by omega⟩)) :
    R.suffixPoly (m + 1) k hkm i =
      ∑ j : Fin (R.layerWidth ⟨k + 1, by omega⟩),
        Polynomial.aeval (X (R.order ⟨k, by omega⟩) : MvPolynomial (Fin n) F)
          (R.edge ⟨k, by omega⟩ i j) *
        R.suffixPoly m (k + 1) (by omega) j := by
  simp [suffixPoly]

/-- Cutting the ROABP at layer `k`: every source-to-sink path passes through a unique vertex of
layer `k`. -/
theorem evalPoly_eq_sum_prefix_mul_suffix (R : ROABP F n) (k m : ℕ) (hkm : k + m = n) :
    R.evalPoly = ∑ l : Fin (R.layerWidth ⟨k, by omega⟩),
      R.prefixPoly k (by omega) l * R.suffixPoly m k hkm l := by
  induction m generalizing k with
  | zero =>
    subst hkm
    simp [evalPoly, suffixPoly, Fin.last]
  | succ m ih =>
    rw [ih (k + 1) (by omega)]
    simp only [prefixPoly_succ, suffixPoly_succ, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

end ROABP

/-- The prefix variable set `T_k = {σ(0), …, σ(k - 1)}` for an ordering `σ ∈ S_n` and `k ≤ n`. -/
def prefixSet (σ : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x => (σ.symm x).val < k

@[simp]
theorem mem_prefixSet {σ : Equiv.Perm (Fin n)} {k : ℕ} {x : Fin n} :
    x ∈ prefixSet σ k ↔ (σ.symm x).val < k := by
  simp [prefixSet]

@[simp]
theorem prefixSet_zero (σ : Equiv.Perm (Fin n)) : prefixSet σ 0 = ∅ := by
  ext x; simp

@[simp]
theorem prefixSet_self (σ : Equiv.Perm (Fin n)) : prefixSet σ n = Finset.univ := by
  ext x; simp [(σ.symm x).isLt]

theorem prefixSet_succ (σ : Equiv.Perm (Fin n)) (k : ℕ) (hk : k < n) :
    prefixSet σ (k + 1) = insert (σ ⟨k, hk⟩) (prefixSet σ k) := by
  ext x
  simp only [mem_prefixSet, Finset.mem_insert]
  constructor
  · intro hx
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | heq
    · exact Or.inr hlt
    · left
      have : σ.symm x = ⟨k, hk⟩ := Fin.ext heq
      simpa using congrArg σ this
  · rintro (rfl | hx)
    · simp
    · omega

theorem notMem_prefixSet_of_eq (σ : Equiv.Perm (Fin n)) (k : ℕ) (hk : k < n) :
    σ ⟨k, hk⟩ ∉ prefixSet σ k := by
  simp

theorem card_prefixSet (σ : Equiv.Perm (Fin n)) (k : ℕ) (hk : k ≤ n) :
    (prefixSet σ k).card = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prefixSet_succ σ k hk, Finset.card_insert_of_notMem (notMem_prefixSet_of_eq σ k hk),
      ih (by omega)]

private theorem aeval_X_mem_supported {S : Set (Fin n)} {x : Fin n} (hx : x ∈ S) (p : F[X]) :
    Polynomial.aeval (X x : MvPolynomial (Fin n) F) p ∈ supported F S := by
  have hX : (X x : MvPolynomial (Fin n) F) ∈ supported F S :=
    Algebra.subset_adjoin ⟨x, hx, rfl⟩
  rw [← Subtype.coe_mk (X x) hX, ← Polynomial.aeval_subalgebra_coe]
  exact Subtype.coe_prop _

theorem ROABP.prefixPoly_mem_supported (R : ROABP F n) (k : ℕ) (hk : k ≤ n)
    (j : Fin (R.layerWidth ⟨k, Nat.lt_succ_of_le hk⟩)) :
    R.prefixPoly k hk j ∈ supported F (prefixSet R.order k : Set (Fin n)) := by
  induction k with
  | zero => exact one_mem _
  | succ k ih =>
    rw [prefixPoly_succ]
    refine sum_mem fun i _ => mul_mem ?_ ?_
    · refine supported_mono (fun x hx => ?_) (ih (by omega) i)
      simp only [Finset.mem_coe, mem_prefixSet] at hx ⊢
      omega
    · refine aeval_X_mem_supported ?_ _
      simp

theorem ROABP.suffixPoly_mem_supported (R : ROABP F n) (m k : ℕ) (hkm : k + m = n)
    (i : Fin (R.layerWidth ⟨k, by omega⟩)) :
    R.suffixPoly m k hkm i ∈
      supported F (((prefixSet R.order k)ᶜ : Finset (Fin n)) : Set (Fin n)) := by
  induction m generalizing k with
  | zero => exact one_mem _
  | succ m ih =>
    rw [suffixPoly_succ]
    refine sum_mem fun j _ => mul_mem ?_ ?_
    · refine aeval_X_mem_supported ?_ _
      simp
    · refine supported_mono (fun x hx => ?_) (ih (k + 1) (by omega) j)
      simp only [Finset.mem_coe, Finset.mem_compl, mem_prefixSet, not_lt] at hx ⊢
      omega

/-! ### Bridge to `Cslib.Circuits.Arithmetic.roabpProd` -/

private theorem prod_pad_eq_prefixPoly (R : ROABP F n) {w : ℕ} (hw : R.width ≤ w)
    (M : Fin n → Matrix (Fin w) (Fin w) F[X])
    (hM : ∀ (i : Fin n) (a b : Fin w),
      M (R.order i) a b =
        if ha : a.val < R.layerWidth i.castSucc then
          if hb : b.val < R.layerWidth i.succ then
            R.edge i ⟨a.val, ha⟩ ⟨b.val, hb⟩
          else 0
        else 0)
    (k : ℕ) (hk : k ≤ n) (j : Fin w) :
    Cslib.Circuits.Arithmetic.roabpProd M ((List.ofFn R.order).take k)
        ⟨0, lt_of_lt_of_le R.one_le_width hw⟩ j =
      if hj : j.val < R.layerWidth ⟨k, Nat.lt_succ_of_le hk⟩ then
        R.prefixPoly k hk ⟨j.val, hj⟩
      else 0 := by
  induction k generalizing j with
  | zero =>
    have h0 : R.layerWidth 0 = 1 := R.source_eq
    rw [List.take_zero, Cslib.Circuits.Arithmetic.roabpProd, List.map_nil, List.prod_nil,
      Matrix.one_apply]
    split_ifs with h1 h2 h2
    · simp [ROABP.prefixPoly_zero]
    · exfalso; apply h2; subst h1; simpa using h0.symm ▸ Nat.zero_lt_one
    · exfalso; apply h1; ext; change 0 = j.val
      have : j.val < 1 := h0 ▸ h2
      omega
    · rfl
  | succ k ih =>
    have htake : (List.ofFn R.order).take (k + 1) =
        (List.ofFn R.order).take k ++ [R.order ⟨k, hk⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp
    rw [htake, Cslib.Circuits.Arithmetic.roabpProd, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton, Matrix.mul_apply]
    have hsum :
        (∑ a : Fin w,
          Cslib.Circuits.Arithmetic.roabpProd M ((List.ofFn R.order).take k)
              ⟨0, lt_of_lt_of_le R.one_le_width hw⟩ a *
            ((M (R.order ⟨k, hk⟩)).map
              (Polynomial.aeval (X (R.order ⟨k, hk⟩) : MvPolynomial (Fin n) F))) a j) =
        ∑ a : Fin w,
          (if ha : a.val < R.layerWidth ⟨k, by omega⟩ then
            if hj : j.val < R.layerWidth ⟨k + 1, Nat.lt_succ_of_le hk⟩ then
              R.prefixPoly k (by omega) ⟨a.val, ha⟩ *
                Polynomial.aeval (X (R.order ⟨k, hk⟩) : MvPolynomial (Fin n) F)
                  (R.edge ⟨k, hk⟩ ⟨a.val, ha⟩ ⟨j.val, hj⟩)
            else 0
          else 0) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ih (by omega) a, Matrix.map_apply, hM ⟨k, hk⟩ a j]
      by_cases ha : a.val < R.layerWidth ⟨k, by omega⟩
      · by_cases hj : j.val < R.layerWidth ⟨k + 1, Nat.lt_succ_of_le hk⟩
        · simp [ha, hj, Fin.castSucc, Fin.succ]
        · simp [ha, hj, Fin.castSucc, Fin.succ]
      · simp [ha, Fin.castSucc]
    rw [show (List.map (fun i => (M i).map (Polynomial.aeval (X i : MvPolynomial (Fin n) F)))
        ((List.ofFn R.order).take k)).prod =
        Cslib.Circuits.Arithmetic.roabpProd M ((List.ofFn R.order).take k) from rfl, hsum]
    by_cases hj : j.val < R.layerWidth ⟨k + 1, Nat.lt_succ_of_le hk⟩
    · rw [dite_eq_left hj, ROABP.prefixPoly_succ]
      have hle : R.layerWidth ⟨k, by omega⟩ ≤ w :=
        (R.layerWidth_le_width ⟨k, by omega⟩).trans hw
      have hfilt :
          (∑ a : Fin w, if ha : a.val < R.layerWidth ⟨k, by omega⟩ then
              if hj' : j.val < R.layerWidth ⟨k + 1, Nat.lt_succ_of_le hk⟩ then
                R.prefixPoly k (by omega) ⟨a.val, ha⟩ *
                  Polynomial.aeval (X (R.order ⟨k, hk⟩) : MvPolynomial (Fin n) F)
                    (R.edge ⟨k, hk⟩ ⟨a.val, ha⟩ ⟨j.val, hj'⟩)
              else 0
            else 0) =
          ∑ a ∈ Finset.univ.filter (fun a : Fin w => a.val < R.layerWidth ⟨k, by omega⟩),
            if ha : a.val < R.layerWidth ⟨k, by omega⟩ then
              R.prefixPoly k (by omega) ⟨a.val, ha⟩ *
                Polynomial.aeval (X (R.order ⟨k, hk⟩) : MvPolynomial (Fin n) F)
                  (R.edge ⟨k, hk⟩ ⟨a.val, ha⟩ ⟨j.val, hj⟩)
            else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : a.val < R.layerWidth ⟨k, by omega⟩ <;> simp [ha, hj]
      rw [hfilt]
      symm
      refine Finset.sum_bij (fun (a : Fin (R.layerWidth ⟨k, by omega⟩)) _ =>
        ⟨a.val, lt_of_lt_of_le a.isLt hle⟩)
        (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩)
        (fun a₁ _ a₂ _ h => Fin.ext (Fin.mk.inj h))
        (fun b hb => ⟨⟨b.val, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun a _ => by simp [a.isLt])
    · rw [dite_eq_right hj]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases ha : a.val < R.layerWidth ⟨k, by omega⟩ <;> simp [ha, hj]

/-- Every layered `ROABP` of width at most `w` is realized by `Cslib.Circuits.Arithmetic.roabpProd`
over `w × w` matrices in the same variable ordering. -/
theorem ROABP.exists_roabpProd (R : ROABP F n) {w : ℕ} (hw : R.width ≤ w) :
    ∃ (M : Fin n → Matrix (Fin w) (Fin w) F[X]) (s t : Fin w),
      R.evalPoly = Cslib.Circuits.Arithmetic.roabpProd M (List.ofFn R.order) s t := by
  have hw1 : 0 < w := lt_of_lt_of_le R.one_le_width hw
  let M : Fin n → Matrix (Fin w) (Fin w) F[X] := fun x =>
    let i := R.order.symm x
    Matrix.of fun a b =>
      if ha : a.val < R.layerWidth i.castSucc then
        if hb : b.val < R.layerWidth i.succ then
          R.edge i ⟨a.val, ha⟩ ⟨b.val, hb⟩
        else 0
      else 0
  refine ⟨M, ⟨0, hw1⟩, ⟨0, hw1⟩, ?_⟩
  have hM : ∀ (i : Fin n) (a b : Fin w),
      M (R.order i) a b =
        if ha : a.val < R.layerWidth i.castSucc then
          if hb : b.val < R.layerWidth i.succ then
            R.edge i ⟨a.val, ha⟩ ⟨b.val, hb⟩
          else 0
        else 0 := by
    intro i a b
    dsimp only [M]
    simp only [Matrix.of_apply]
    generalize h : R.order.symm (R.order i) = j
    have hij : j = i := by rw [← h]; exact R.order.symm_apply_apply i
    subst hij
    rfl
  have htake := prod_pad_eq_prefixPoly R hw M hM n le_rfl ⟨0, hw1⟩
  rw [List.take_of_length_le (by simp)] at htake
  have hsink : (⟨0, hw1⟩ : Fin w).val < R.layerWidth ⟨n, Nat.lt_succ_self n⟩ := by
    change 0 < R.layerWidth (Fin.last n); rw [R.sink_eq]; omega
  rw [htake, dite_eq_left hsink, ROABP.evalPoly]
  have hcard : ∀ j : Fin (R.layerWidth (Fin.last n)), j = ⟨0, hsink⟩ := fun j =>
    Fin.ext (by have := j.isLt; have hs := R.sink_eq; change j.val = 0; omega)
  rw [Finset.sum_eq_single ⟨0, hsink⟩ (fun j _ hj => (hj (hcard j)).elim)
    (fun h => (h (Finset.mem_univ _)).elim)]

/-- Conversely, when `0 < n`, any entry of `Cslib.Circuits.Arithmetic.roabpProd` in order `σ`
is computed by a layered `ROABP` of width at most `w`. -/
theorem ROABP.ofRoabpProd {w : ℕ} (hn : 0 < n) (M : Fin n → Matrix (Fin w) (Fin w) F[X])
    (σ : Equiv.Perm (Fin n)) (s t : Fin w) :
    ∃ R : ROABP F n, R.order = σ ∧ R.width ≤ w ∧
      R.evalPoly = Cslib.Circuits.Arithmetic.roabpProd M (List.ofFn σ) s t := by
  have hwpos : 0 < w := s.pos
  let lw : Fin (n + 1) → ℕ := fun i =>
    if i.val = 0 ∨ i.val = n then 1 else w
  have h0 : lw 0 = 1 := by simp [lw]
  have hn' : lw (Fin.last n) = 1 := by simp [lw]
  let idx (i : Fin (n + 1)) (a : Fin (lw i)) : Fin w :=
    if h : i.val = 0 then s
    else if h' : i.val = n then t
    else ⟨a.val, by
      have ha : a.val < lw i := a.isLt
      have hlw : lw i = w := by
        dsimp only [lw]
        rw [ite_eq_right (by push Not; exact ⟨h, h'⟩)]
      omega⟩
  let R : ROABP F n :=
    { order := σ
      layerWidth := lw
      source_eq := h0
      sink_eq := hn'
      edge := fun i => Matrix.of fun a b => M (σ i) (idx i.castSucc a) (idx i.succ b) }
  refine ⟨R, rfl, ?_, ?_⟩
  · rw [ROABP.width_le_iff]
    intro i
    change lw i ≤ w
    dsimp only [lw]
    split_ifs <;> omega
  · have hpref : ∀ (k : ℕ) (hk : k ≤ n) (hkp : 0 < k)
        (j : Fin (R.layerWidth ⟨k, Nat.lt_succ_of_le hk⟩)),
        R.prefixPoly k hk j =
          Cslib.Circuits.Arithmetic.roabpProd M ((List.ofFn σ).take k)
            s (idx ⟨k, Nat.lt_succ_of_le hk⟩ j) := by
      intro k hk hkp
      induction k with
      | zero => omega
      | succ k ih =>
        intro j
        rw [ROABP.prefixPoly_succ]
        have htake : (List.ofFn σ).take (k + 1) = (List.ofFn σ).take k ++ [σ ⟨k, hk⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
        rw [htake, Cslib.Circuits.Arithmetic.roabpProd, List.map_append, List.prod_append,
          List.map_singleton, List.prod_singleton, Matrix.mul_apply]
        by_cases hk0 : k = 0
        · subst hk0
          have h0pos : 0 < R.layerWidth ⟨0, by omega⟩ := by change 0 < lw 0; omega
          have h1 : ∀ a : Fin (R.layerWidth ⟨0, by omega⟩), a = ⟨0, h0pos⟩ := fun a =>
            Fin.ext (by have := a.isLt; change a.val < lw 0 at this; change a.val = 0; omega)
          rw [Finset.sum_eq_single ⟨0, h0pos⟩
            (fun a _ ha => (ha (h1 a)).elim) (fun h => (h (Finset.mem_univ _)).elim)]
          have hp0 : R.prefixPoly 0 (by omega) ⟨0, h0pos⟩ = 1 := by simp [ROABP.prefixPoly]
          rw [hp0, one_mul, List.take_zero, List.map_nil, List.prod_nil]
          rw [Finset.sum_eq_single s (fun b _ hb => by simp [hb.symm])
            (fun h => (h (Finset.mem_univ _)).elim)]
          simp [R, idx, Matrix.map_apply]
          rfl
        · have hkl : lw ⟨k, by omega⟩ = w := by
            dsimp only [lw]
            rw [ite_eq_right (by push Not; exact ⟨hk0, Nat.ne_of_lt hk⟩)]
          refine Finset.sum_bij (fun a _ => idx ⟨k, by omega⟩ a) (fun _ _ => Finset.mem_univ _)
            (fun a₁ _ a₂ _ h => by
              simp only [idx, hk0, Nat.ne_of_lt hk, dite_false, Fin.mk.injEq] at h
              exact Fin.ext h)
            (fun b _ => ⟨⟨b.val, by change b.val < lw ⟨k, by omega⟩; rw [hkl]; exact b.isLt⟩,
              Finset.mem_univ _, by simp [idx, hk0, Nat.ne_of_lt hk]⟩)
            (fun a _ => by
              rw [ih (by omega) (by omega) a]
              simp [R, Cslib.Circuits.Arithmetic.roabpProd])
    rw [ROABP.evalPoly]
    have hsink : 0 < R.layerWidth (Fin.last n) := by change 0 < lw (Fin.last n); omega
    have hcard : ∀ j : Fin (R.layerWidth (Fin.last n)), j = ⟨0, hsink⟩ := fun j =>
      Fin.ext (by have := j.isLt; have hs := R.sink_eq; change j.val = 0; omega)
    rw [Finset.sum_eq_single ⟨0, hsink⟩ (fun j _ hj => (hj (hcard j)).elim)
      (fun h => (h (Finset.mem_univ _)).elim)]
    have hres := hpref n le_rfl hn ⟨0, hsink⟩
    rw [List.take_of_length_le (by simp)] at hres
    simpa [idx, Nat.ne_of_gt hn] using hres

/-- Fixed-order ROABP width `RO-width_σ(f)`. -/
noncomputable def roWidthInOrder (σ : Equiv.Perm (Fin n)) (f : MvPolynomial (Fin n) F) : ℕ :=
  sInf { w : ℕ | ∃ R : ROABP F n, R.order = σ ∧ R.evalPoly = f ∧ R.width ≤ w }

/-- Minimal ROABP width `RO-width(f)` over all variable orders `σ ∈ S_n`. -/
noncomputable def roWidth (f : MvPolynomial (Fin n) F) : ℕ :=
  sInf { w : ℕ | ∃ R : ROABP F n, R.evalPoly = f ∧ R.width ≤ w }

end ROABPModel

/-! ### Nisan Matrix and Nisan Rank -/

section NisanMatrix

variable {F : Type*} [Field F] {n : ℕ}

/-- Monomials supported on a subset `S` of variables in `Fin n`. -/
abbrev MonOn (S : Finset (Fin n)) : Type :=
  { m : Fin n →₀ ℕ // ∀ i, i ∉ S → m i = 0 }

/-- Restrict a monomial `m : Fin n →₀ ℕ` to the variables in `S`. -/
noncomputable def splitLeft (S : Finset (Fin n)) (m : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  m.filter (· ∈ S)

/-- Restrict a monomial `m : Fin n →₀ ℕ` to the variables outside `S`. -/
noncomputable def splitRight (S : Finset (Fin n)) (m : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  m.filter (· ∉ S)

theorem splitLeft_eq_zero_of_notMem (S : Finset (Fin n)) (m : Fin n →₀ ℕ) {i : Fin n}
    (hi : i ∉ S) : splitLeft S m i = 0 := by
  simp [splitLeft, hi]

theorem splitRight_eq_zero_of_mem (S : Finset (Fin n)) (m : Fin n →₀ ℕ) {i : Fin n}
    (hi : i ∈ S) : splitRight S m i = 0 := by
  simp [splitRight, hi]

@[simp]
theorem splitLeft_add_splitRight (S : Finset (Fin n)) (m : Fin n →₀ ℕ) :
    splitLeft S m + splitRight S m = m := by
  ext i
  by_cases hi : i ∈ S <;> simp [splitLeft, splitRight]

theorem splitLeft_add_of_support {S : Finset (Fin n)} {u v : Fin n →₀ ℕ}
    (hu : ∀ i, i ∉ S → u i = 0) (hv : ∀ i, i ∈ S → v i = 0) :
    splitLeft S (u + v) = u := by
  ext i
  by_cases hi : i ∈ S
  · simp [splitLeft, hi, hv i hi]
  · simp [splitLeft, hi, hu i hi]

theorem splitRight_add_of_support {S : Finset (Fin n)} {u v : Fin n →₀ ℕ}
    (hu : ∀ i, i ∉ S → u i = 0) (hv : ∀ i, i ∈ S → v i = 0) :
    splitRight S (u + v) = v := by
  ext i
  by_cases hi : i ∈ S
  · simp [splitRight, hi, hv i hi]
  · simp [splitRight, hi, hu i hi]

/-- A single row of the Nisan matrix `M_S(f)` viewed in the uniform ambient space
`(Fin n →₀ ℕ) → F`: supported on column monomials vanishing on `S`. -/
noncomputable def nisanRow (f : MvPolynomial (Fin n) F) (S : Finset (Fin n)) (u : Fin n →₀ ℕ) :
    (Fin n →₀ ℕ) → F :=
  fun v => if (∀ i, i ∉ S → u i = 0) ∧ (∀ i, i ∈ S → v i = 0) then f.coeff (u + v) else 0

/-- The **Nisan Matrix** `M_S(f)`: rows are indexed
by monomials in `X_S`, columns by monomials in `X_{Sᶜ}`, and entry `(u, v)` is the coefficient
of `u · v` in `f`. -/
noncomputable def nisanMatrix (f : MvPolynomial (Fin n) F) (S : Finset (Fin n)) :
    Matrix (MonOn S) (MonOn Sᶜ) F :=
  Matrix.of fun u v => f.coeff (u.1 + v.1)

@[simp]
theorem nisanMatrix_apply (f : MvPolynomial (Fin n) F) (S : Finset (Fin n))
    (u : MonOn S) (v : MonOn Sᶜ) :
    nisanMatrix f S u v = f.coeff (u.1 + v.1) := by
  simp [nisanMatrix]

/-- The row space of the Nisan matrix `M_S(f)` inside `(Fin n →₀ ℕ) → F`. -/
noncomputable def nisanRowSpace (f : MvPolynomial (Fin n) F) (S : Finset (Fin n)) :
    Submodule F ((Fin n →₀ ℕ) → F) :=
  Submodule.span F (Set.range (nisanRow f S))

/-- The rank of the Nisan matrix `M_S(f)` over `F`: the `F`-dimension of its row space. -/
noncomputable def nisanRank (f : MvPolynomial (Fin n) F) (S : Finset (Fin n)) : ℕ :=
  Module.finrank F (nisanRowSpace f S)

theorem nisanRow_apply (f : MvPolynomial (Fin n) F) (S : Finset (Fin n)) (u v : Fin n →₀ ℕ) :
    nisanRow f S u v =
      if (∀ i, i ∉ S → u i = 0) ∧ (∀ i, i ∈ S → v i = 0) then f.coeff (u + v) else 0 := by
  rfl

theorem nisanRowSpace_eq_span (f : MvPolynomial (Fin n) F) (S : Finset (Fin n)) :
    nisanRowSpace f S = Submodule.span F (Set.range (nisanRow f S)) := by
  rfl

theorem nisanRank_eq_finrank (f : MvPolynomial (Fin n) F) (S : Finset (Fin n)) :
    nisanRank f S = Module.finrank F (nisanRowSpace f S) := by
  rfl

theorem nisanRowSpace_eq_span_support (f : MvPolynomial (Fin n) F) (S : Finset (Fin n)) :
    nisanRowSpace f S =
      Submodule.span F
        ((fun m => nisanRow f S (splitLeft S m)) '' (f.support : Set (Fin n →₀ ℕ))) := by
  apply le_antisymm
  · rw [nisanRowSpace, Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    by_cases h0 : nisanRow f S u = 0
    · rw [h0]; exact Submodule.zero_mem _
    · have hex : ∃ v : Fin n →₀ ℕ, nisanRow f S u v ≠ 0 := by
        by_contra hall
        push Not at hall
        exact h0 (funext hall)
      obtain ⟨v, hv⟩ := hex
      dsimp only [nisanRow] at hv
      split_ifs at hv with hsupp
      · refine Submodule.subset_span ⟨u + v, mem_support_iff.mpr hv, ?_⟩
        dsimp only
        rw [splitLeft_add_of_support hsupp.1 hsupp.2]
      · exact (hv rfl).elim
  · rw [Submodule.span_le]
    rintro _ ⟨m, -, rfl⟩
    exact Submodule.subset_span ⟨splitLeft S m, rfl⟩

instance instFiniteDimensionalNisanRowSpace (f : MvPolynomial (Fin n) F) (S : Finset (Fin n)) :
    FiniteDimensional F (nisanRowSpace f S) := by
  rw [nisanRowSpace_eq_span_support]
  exact FiniteDimensional.span_of_finite F ((f.support.finite_toSet).image _)

theorem nisanRank_zero (S : Finset (Fin n)) : nisanRank (0 : MvPolynomial (Fin n) F) S = 0 := by
  have h : nisanRowSpace (0 : MvPolynomial (Fin n) F) S = ⊥ := by
    rw [nisanRowSpace, Submodule.span_eq_bot]
    rintro _ ⟨u, rfl⟩
    funext v
    simp [nisanRow]
  simp [nisanRank, h]

theorem one_le_nisanRank_of_ne_zero {f : MvPolynomial (Fin n) F} (hf : f ≠ 0)
    (S : Finset (Fin n)) : 1 ≤ nisanRank f S := by
  rw [nisanRank]
  refine Nat.one_le_iff_ne_zero.mpr (Module.finrank_pos_iff_exists_ne_zero.mpr ?_).ne'
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hf
  refine ⟨⟨nisanRow f S (splitLeft S m), Submodule.subset_span ⟨splitLeft S m, rfl⟩⟩, fun h => ?_⟩
  have hv := congrFun (congrArg Subtype.val h) (splitRight S m)
  dsimp only [nisanRow, ZeroMemClass.coe_zero, Pi.zero_apply] at hv
  rw [ite_eq_left ⟨fun i hi => splitLeft_eq_zero_of_notMem S m hi,
    fun i hi => splitRight_eq_zero_of_mem S m hi⟩, splitLeft_add_splitRight] at hv
  exact MvPolynomial.mem_support_iff.mp hm hv

theorem nisanRank_empty {f : MvPolynomial (Fin n) F} (hf : f ≠ 0) :
    nisanRank f ∅ = 1 := by
  refine le_antisymm ?_ (one_le_nisanRank_of_ne_zero hf ∅)
  have hle : nisanRowSpace f ∅ ≤ Submodule.span F {nisanRow f ∅ 0} := by
    rw [nisanRowSpace, Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    by_cases hu : u = 0
    · subst hu; exact Submodule.subset_span rfl
    · have hzero : nisanRow f ∅ u = 0 := by
        funext v
        have hnot : ¬(∀ i : Fin n, i ∉ (∅ : Finset (Fin n)) → u i = 0) := by
          intro hall; exact hu (Finsupp.ext fun i => hall i (by simp))
        dsimp only [nisanRow, Pi.zero_apply]
        rw [ite_eq_right fun h => hnot h.1]
      rw [hzero]; exact Submodule.zero_mem _
  have hfin := finrank_span_le_card (R := F) ({nisanRow f ∅ 0} : Set ((Fin n →₀ ℕ) → F))
  exact (Submodule.finrank_mono hle).trans (by simpa using hfin)

theorem nisanRank_univ {f : MvPolynomial (Fin n) F} (hf : f ≠ 0) :
    nisanRank f Finset.univ = 1 := by
  refine le_antisymm ?_ (one_le_nisanRank_of_ne_zero hf Finset.univ)
  let e0 : (Fin n →₀ ℕ) → F := fun v => if v = 0 then 1 else 0
  have hle : nisanRowSpace f Finset.univ ≤ Submodule.span F {e0} := by
    rw [nisanRowSpace, Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    have heq : nisanRow f Finset.univ u = (f.coeff u) • e0 := by
      funext v
      by_cases hv : v = 0
      · subst hv
        dsimp only [nisanRow, e0, Pi.smul_apply, smul_eq_mul]
        rw [ite_eq_left ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun _ _ => rfl⟩,
          add_zero, ite_eq_left rfl, mul_one]
      · have hnot : ¬(∀ i : Fin n, i ∈ (Finset.univ : Finset (Fin n)) → v i = 0) := by
          intro hall; exact hv (Finsupp.ext fun i => hall i (Finset.mem_univ i))
        dsimp only [nisanRow, e0, Pi.smul_apply, smul_eq_mul]
        rw [ite_eq_right fun h => hnot h.2, ite_eq_right hv, mul_zero]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hfin := finrank_span_le_card (R := F) ({e0} : Set ((Fin n →₀ ℕ) → F))
  exact (Submodule.finrank_mono hle).trans (by simpa using hfin)

/-- Subadditivity of Nisan rank under polynomial addition. -/
theorem nisanRank_add_le (f g : MvPolynomial (Fin n) F) (S : Finset (Fin n)) :
    nisanRank (f + g) S ≤ nisanRank f S + nisanRank g S := by
  have hle : nisanRowSpace (f + g) S ≤ nisanRowSpace f S ⊔ nisanRowSpace g S := by
    rw [nisanRowSpace, Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    have hrow : nisanRow (f + g) S u = nisanRow f S u + nisanRow g S u := by
      funext v
      dsimp only [nisanRow, Pi.add_apply]
      split_ifs <;> simp
    rw [hrow]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨u, rfl⟩) (Submodule.subset_span ⟨u, rfl⟩)
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (nisanRowSpace f S) (nisanRowSpace g S)
  have hm := Submodule.finrank_mono hle
  unfold nisanRank
  omega

/-- Subadditivity of Nisan rank over finite sums. -/
theorem nisanRank_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) F)
    (S : Finset (Fin n)) :
    nisanRank (∑ i ∈ s, f i) S ≤ ∑ i ∈ s, nisanRank (f i) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nisanRank_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (nisanRank_add_le _ _ S).trans (Nat.add_le_add_left ih _)

/-- Coefficient of `u + v` in `g * h` when `g` is supported on `S` and `h` on `Sᶜ`. -/
theorem coeff_mul_of_mem_supported_compl {S : Finset (Fin n)} {g h : MvPolynomial (Fin n) F}
    (hg : g ∈ supported F (S : Set (Fin n)))
    (hh : h ∈ supported F ((Sᶜ : Finset (Fin n)) : Set (Fin n)))
    {u v : Fin n →₀ ℕ} (hu : ∀ i, i ∉ S → u i = 0) (hv : ∀ i, i ∈ S → v i = 0) :
    (g * h).coeff (u + v) = g.coeff u * h.coeff v := by
  classical
  rw [MvPolynomial.coeff_mul]
  have hg0 : ∀ m : Fin n →₀ ℕ, (∃ i, i ∉ S ∧ m i ≠ 0) → g.coeff m = 0 := by
    intro m ⟨i, hi, hmi⟩
    by_contra hne
    exact hi (Finset.mem_coe.mp (mem_supported.mp hg
      (Finset.mem_coe.mpr ((mem_vars_iff_mem_support i).mpr
        ⟨m, mem_support_iff.mpr hne, Finsupp.mem_support_iff.mpr hmi⟩))))
  have hh0 : ∀ m : Fin n →₀ ℕ, (∃ i, i ∈ S ∧ m i ≠ 0) → h.coeff m = 0 := by
    intro m ⟨i, hi, hmi⟩
    by_contra hne
    have hmem := Finset.mem_coe.mp (mem_supported.mp hh
      (Finset.mem_coe.mpr ((mem_vars_iff_mem_support i).mpr
        ⟨m, mem_support_iff.mpr hne, Finsupp.mem_support_iff.mpr hmi⟩)))
    exact (Finset.mem_compl.mp hmem) hi
  refine Finset.sum_eq_single_of_mem (u, v) (Finset.mem_antidiagonal.mpr rfl) ?_
  rintro ⟨m₁, m₂⟩ hm hne
  have hsum : m₁ + m₂ = u + v := Finset.mem_antidiagonal.mp hm
  by_cases h1 : ∃ i, i ∉ S ∧ m₁ i ≠ 0
  · rw [hg0 m₁ h1, zero_mul]
  · by_cases h2 : ∃ i, i ∈ S ∧ m₂ i ≠ 0
    · rw [hh0 m₂ h2, mul_zero]
    · exfalso
      push Not at h1 h2
      have hm1 : m₁ = u := by
        have hL := splitLeft_add_of_support h1 h2
        rw [hsum, splitLeft_add_of_support hu hv] at hL
        exact hL.symm
      have hm2 : m₂ = v := by
        have hR := splitRight_add_of_support h1 h2
        rw [hsum, splitRight_add_of_support hu hv] at hR
        exact hR.symm
      exact hne (Prod.ext hm1 hm2)

/-- Factorizing `f = ∑ l, g l * h l` with `g l` on `S` and `h l` on `Sᶜ` bounds `nisanRank f S`
by the number of summands. -/
theorem nisanRank_le_of_sum_mul {ι : Type*} [Fintype ι] {S : Finset (Fin n)}
    {f : MvPolynomial (Fin n) F} (g h : ι → MvPolynomial (Fin n) F)
    (hf : f = ∑ l : ι, g l * h l)
    (hg : ∀ l, g l ∈ supported F (S : Set (Fin n)))
    (hh : ∀ l, h l ∈ supported F ((Sᶜ : Finset (Fin n)) : Set (Fin n))) :
    nisanRank f S ≤ Fintype.card ι := by
  classical
  let vecs : ι → ((Fin n →₀ ℕ) → F) := fun l v =>
    if ∀ i, i ∈ S → v i = 0 then (h l).coeff v else 0
  have hle : nisanRowSpace f S ≤ Submodule.span F (Finset.univ.image vecs : Set _) := by
    rw [nisanRowSpace, Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    by_cases hu : ∀ i, i ∉ S → u i = 0
    · have hrow : nisanRow f S u = ∑ l : ι, (g l).coeff u • vecs l := by
        funext v
        by_cases hv : ∀ i, i ∈ S → v i = 0
        · dsimp only [nisanRow, vecs]
          rw [ite_eq_left ⟨hu, hv⟩, hf, coeff_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul, ite_eq_left hv]
          exact coeff_mul_of_mem_supported_compl (hg l) (hh l) hu hv
        · dsimp only [nisanRow, vecs]
          rw [ite_eq_right fun h => hv h.2, Finset.sum_apply]
          exact (Finset.sum_eq_zero fun l _ => by
            simp only [Pi.smul_apply, smul_eq_mul, ite_eq_right hv, mul_zero]).symm
      rw [hrow]
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
        (Submodule.subset_span
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem vecs (Finset.mem_univ l))))
    · have hzero : nisanRow f S u = 0 := by
        funext v
        dsimp only [nisanRow, Pi.zero_apply]
        rw [ite_eq_right fun h => hu h.1]
      rw [hzero]
      exact Submodule.zero_mem _
  have hcard := finrank_span_le_card (R := F) (s := (↑(Finset.univ.image vecs) :
    Set ((Fin n →₀ ℕ) → F)))
  exact (Submodule.finrank_mono hle).trans
    (hcard.trans (by simpa using Finset.card_image_le (s := (Finset.univ : Finset ι)) (f := vecs)))

/-- A product of a polynomial in `S` and a polynomial in `Sᶜ` has Nisan rank at most `1`. -/
theorem nisanRank_mul_disjoint_le_one {S : Finset (Fin n)} {g h : MvPolynomial (Fin n) F}
    (hg : g ∈ supported F (S : Set (Fin n)))
    (hh : h ∈ supported F ((Sᶜ : Finset (Fin n)) : Set (Fin n))) :
    nisanRank (g * h) S ≤ 1 := by
  simpa using nisanRank_le_of_sum_mul (ι := Fin 1) (f := g * h) (fun _ => g) (fun _ => h)
    (by simp) (fun _ => hg) (fun _ => hh)

/-- Every single monomial has Nisan rank at most `1` across any variable partition. -/
theorem nisanRank_monomial_le_one (m : Fin n →₀ ℕ) (a : F) (S : Finset (Fin n)) :
    nisanRank (monomial m a) S ≤ 1 := by
  have heq : monomial m a = monomial (splitLeft S m) a * monomial (splitRight S m) 1 := by
    rw [MvPolynomial.monomial_mul_monomial, mul_one, splitLeft_add_splitRight]
  rw [heq]
  refine nisanRank_mul_disjoint_le_one ?_ ?_
  · rw [mem_supported]
    intro i hi
    have hmi : splitLeft S m i ≠ 0 := by
      obtain ⟨d, hd, hdi⟩ := (mem_vars_iff_mem_support i).mp (Finset.mem_coe.mp hi)
      have hdm : d = splitLeft S m :=
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
      subst hdm
      exact Finsupp.mem_support_iff.mp hdi
    by_contra hnot
    exact hmi (splitLeft_eq_zero_of_notMem S m hnot)
  · rw [mem_supported]
    intro i hi
    have hmi : splitRight S m i ≠ 0 := by
      obtain ⟨d, hd, hdi⟩ := (mem_vars_iff_mem_support i).mp (Finset.mem_coe.mp hi)
      have hdm : d = splitRight S m :=
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
      subst hdm
      exact Finsupp.mem_support_iff.mp hdi
    by_contra hnot
    exact hmi (splitRight_eq_zero_of_mem S m (by simpa using hnot))

/-- The rank of any finite submatrix of `M_S(f)` is at most `nisanRank f S`. -/
theorem rank_submatrix_le_nisanRank {k m : ℕ} (f : MvPolynomial (Fin n) F) (S : Finset (Fin n))
    (r : Fin k → Fin n →₀ ℕ) (c : Fin m → Fin n →₀ ℕ)
    (hr : ∀ i, ∀ x, x ∉ S → r i x = 0) (hc : ∀ j, ∀ x, x ∈ S → c j x = 0) :
    (Matrix.of fun i j => f.coeff (r i + c j)).rank ≤ nisanRank f S := by
  let A : Matrix (Fin k) (Fin m) F := Matrix.of fun i j => f.coeff (r i + c j)
  let restr : (nisanRowSpace f S) →ₗ[F] (Fin m → F) :=
    (LinearMap.funLeft F F c).domRestrict (nisanRowSpace f S)
  have hrow : Submodule.span F (Set.range A.row) ≤ LinearMap.range restr := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨⟨nisanRow f S (r i), Submodule.subset_span ⟨r i, rfl⟩⟩, ?_⟩
    funext j
    dsimp only [restr, LinearMap.domRestrict_apply, LinearMap.funLeft_apply, nisanRow,
      Matrix.row, A, Matrix.of_apply]
    rw [ite_eq_left ⟨hr i, hc j⟩]
  rw [Matrix.rank_eq_finrank_span_row]
  exact (Submodule.finrank_mono hrow).trans (LinearMap.finrank_range_le restr)

/-- If `M_S(f)` contains a `k × k` upper-triangular submatrix with nonzero diagonal entries,
then `k ≤ nisanRank f S`. -/
theorem card_le_nisanRank_of_upperTriangular {k : ℕ} (f : MvPolynomial (Fin n) F)
    (S : Finset (Fin n)) (r c : Fin k → Fin n →₀ ℕ)
    (hr : ∀ i, ∀ x, x ∉ S → r i x = 0) (hc : ∀ j, ∀ x, x ∈ S → c j x = 0)
    (hupper : ∀ i j : Fin k, j < i → f.coeff (r i + c j) = 0)
    (hdiag : ∀ i : Fin k, f.coeff (r i + c i) ≠ 0) :
    k ≤ nisanRank f S := by
  let A : Matrix (Fin k) (Fin k) F := Matrix.of fun i j => f.coeff (r i + c j)
  have htri : A.IsUpperTriangular := fun i j hij => hupper i j hij
  have hdet : A.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hdiag i
  have hrank : A.rank = k := by
    have hsurj : A.mulVec.Surjective := by
      have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
      intro y
      exact ⟨A⁻¹ *ᵥ y, by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hu, Matrix.one_mulVec]⟩
    simpa using Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj
  rw [← hrank]
  exact rank_submatrix_le_nisanRank f S r c hr hc

/-- If `M_S(f)` contains a `k × k` lower-triangular submatrix with nonzero diagonal entries,
then `k ≤ nisanRank f S`. -/
theorem card_le_nisanRank_of_lowerTriangular {k : ℕ} (f : MvPolynomial (Fin n) F)
    (S : Finset (Fin n)) (r c : Fin k → Fin n →₀ ℕ)
    (hr : ∀ i, ∀ x, x ∉ S → r i x = 0) (hc : ∀ j, ∀ x, x ∈ S → c j x = 0)
    (hlower : ∀ i j : Fin k, i < j → f.coeff (r i + c j) = 0)
    (hdiag : ∀ i : Fin k, f.coeff (r i + c i) ≠ 0) :
    k ≤ nisanRank f S := by
  let A : Matrix (Fin k) (Fin k) F := Matrix.of fun i j => f.coeff (r i + c j)
  have htri : A.IsLowerTriangular := fun i j hij => hlower i j hij
  have hdet : A.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular A htri]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hdiag i
  have hrank : A.rank = k := by
    have hsurj : A.mulVec.Surjective := by
      have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
      intro y
      exact ⟨A⁻¹ *ᵥ y, by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hu, Matrix.one_mulVec]⟩
    simpa using Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj
  rw [← hrank]
  exact rank_submatrix_le_nisanRank f S r c hr hc

/-- If `M_S(f)` contains a `k × k` diagonal submatrix with nonzero diagonal entries,
then `k ≤ nisanRank f S`. -/
theorem card_le_nisanRank_of_diag {k : ℕ} (f : MvPolynomial (Fin n) F) (S : Finset (Fin n))
    (r c : Fin k → Fin n →₀ ℕ)
    (hr : ∀ i, ∀ x, x ∉ S → r i x = 0) (hc : ∀ j, ∀ x, x ∈ S → c j x = 0)
    (hoff : ∀ i j : Fin k, i ≠ j → f.coeff (r i + c j) = 0)
    (hdiag : ∀ i : Fin k, f.coeff (r i + c i) ≠ 0) :
    k ≤ nisanRank f S :=
  card_le_nisanRank_of_upperTriangular f S r c hr hc (fun i j hij => hoff i j (ne_of_gt hij)) hdiag

private theorem apply_eq_zero_of_mem_nisanRowSpace {f : MvPolynomial (Fin n) F}
    {S : Finset (Fin n)} {C : Set (Fin n →₀ ℕ)}
    (hC : ∀ m ∈ f.support, splitRight S m ∈ C) {φ : (Fin n →₀ ℕ) → F}
    (hφ : φ ∈ nisanRowSpace f S) {v : Fin n →₀ ℕ} (hv : v ∉ C) : φ v = 0 := by
  induction hφ using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u, rfl⟩ := h
    dsimp only [nisanRow]
    split_ifs with hsupp
    · by_contra hne
      have hmem := hC (u + v) (MvPolynomial.mem_support_iff.mpr hne)
      rw [splitRight_add_of_support hsupp.1 hsupp.2] at hmem
      exact hv hmem
    · rfl
  | zero => rfl
  | add _ _ _ _ h1 h2 => simp [h1, h2]
  | smul _ _ _ h1 => simp [h1]

/-- Block-diagonal additivity of Nisan rank: if `f = ∑ a ∈ t, g a` where the row monomial
supports and column monomial supports of `g a` lie in pairwise disjoint sets `rowSet a` and
`colSet a`, then `nisanRank (∑ a ∈ t, g a) S = ∑ a ∈ t, nisanRank (g a) S`. -/
theorem nisanRank_sum_eq_of_disjoint_blocks {ι : Type*} (t : Finset ι)
    (g : ι → MvPolynomial (Fin n) F) (S : Finset (Fin n))
    (rowSet colSet : ι → Set (Fin n →₀ ℕ))
    (hrow : ∀ a ∈ t, ∀ m ∈ (g a).support, splitLeft S m ∈ rowSet a)
    (hcol : ∀ a ∈ t, ∀ m ∈ (g a).support, splitRight S m ∈ colSet a)
    (hdisjRow : (t : Set ι).PairwiseDisjoint rowSet)
    (hdisjCol : (t : Set ι).PairwiseDisjoint colSet) :
    nisanRank (∑ a ∈ t, g a) S = ∑ a ∈ t, nisanRank (g a) S := by
  classical
  refine le_antisymm (nisanRank_sum_le t g S) ?_
  have hsub : ∀ a ∈ t, nisanRowSpace (g a) S ≤ nisanRowSpace (∑ b ∈ t, g b) S := by
    intro a ha
    rw [nisanRowSpace, Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    by_cases hu : u ∈ rowSet a
    · have hrow_eq : nisanRow (g a) S u = nisanRow (∑ b ∈ t, g b) S u := by
        funext v
        dsimp only [nisanRow]
        split_ifs with hsupp
        · rw [coeff_sum]
          symm
          refine Finset.sum_eq_single a (fun b hb hba => ?_) (fun h => (h ha).elim)
          by_contra hne
          have hmem := hrow b hb (u + v) (MvPolynomial.mem_support_iff.mpr hne)
          rw [splitLeft_add_of_support hsupp.1 hsupp.2] at hmem
          exact Set.disjoint_left.mp (hdisjRow ha hb (Ne.symm hba)) hu hmem
        · rfl
      rw [hrow_eq]
      exact Submodule.subset_span ⟨u, rfl⟩
    · have hzero : nisanRow (g a) S u = 0 := by
        funext v
        dsimp only [nisanRow, Pi.zero_apply]
        split_ifs with hsupp
        · by_contra hne
          have hmem := hrow a ha (u + v) (MvPolynomial.mem_support_iff.mpr hne)
          rw [splitLeft_add_of_support hsupp.1 hsupp.2] at hmem
          exact hu hmem
        · rfl
      rw [hzero]
      exact Submodule.zero_mem _
  have hle_sup : ⨆ a ∈ t, nisanRowSpace (g a) S ≤ nisanRowSpace (∑ b ∈ t, g b) S :=
    iSup₂_le hsub
  have hsum_eq :
      ∀ s : Finset ι, s ⊆ t →
        ∑ a ∈ s, nisanRank (g a) S =
          Module.finrank F (⨆ a ∈ s, nisanRowSpace (g a) S : Submodule F ((Fin n →₀ ℕ) → F)) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      have hbot : (⨆ a ∈ (∅ : Finset ι), nisanRowSpace (g a) S :
          Submodule F ((Fin n →₀ ℕ) → F)) = ⊥ := by
        simp
      rw [Finset.sum_empty, hbot, finrank_bot]
    | insert a s has ih =>
      have ha : a ∈ t := hs (Finset.mem_insert_self a s)
      have hs' : s ⊆ t := fun x hx => hs (Finset.mem_insert_of_mem hx)
      rw [Finset.sum_insert has, ih hs']
      have hsup_ins :
          (⨆ x ∈ insert a s, nisanRowSpace (g x) S : Submodule F ((Fin n →₀ ℕ) → F)) =
            nisanRowSpace (g a) S ⊔ (⨆ b ∈ s, nisanRowSpace (g b) S) := by
        apply le_antisymm
        · refine iSup₂_le fun x hx => ?_
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact le_sup_left
          · exact le_sup_of_le_right (le_iSup₂ (f := fun b _ => nisanRowSpace (g b) S) x hxs)
        · exact sup_le (le_iSup₂ (f := fun x _ => nisanRowSpace (g x) S) a
            (Finset.mem_insert_self a s))
            (iSup₂_le fun b hb => le_iSup₂ (f := fun x _ => nisanRowSpace (g x) S) b
              (Finset.mem_insert_of_mem hb))
      rw [hsup_ins]
      have _ : FiniteDimensional F
          (⨆ b ∈ s, nisanRowSpace (g b) S : Submodule F ((Fin n →₀ ℕ) → F)) :=
        FiniteDimensional.of_injective
          (Submodule.inclusion (iSup₂_le fun b hb => hsub b (hs' hb)))
          (Submodule.inclusion_injective _)
      have hinf : nisanRowSpace (g a) S ⊓ (⨆ b ∈ s, nisanRowSpace (g b) S) = ⊥ := by
        rw [eq_bot_iff]
        intro φ ⟨hφa, hφs⟩
        rw [Submodule.mem_bot]
        funext v
        by_cases hv : v ∈ colSet a
        · let Z : Submodule F ((Fin n →₀ ℕ) → F) :=
            { carrier := { ψ | ψ v = 0 }
              add_mem' := fun h1 h2 => by simp [Set.mem_ofPred_eq] at h1 h2 ⊢; simp [h1, h2]
              zero_mem' := rfl
              smul_mem' := fun c _ h1 => by simp [Set.mem_ofPred_eq] at h1 ⊢; simp [h1] }
          have hleZ : (⨆ b ∈ s, nisanRowSpace (g b) S :
              Submodule F ((Fin n →₀ ℕ) → F)) ≤ Z :=
            iSup₂_le fun b hbs ψ hψ => by
              have hba : a ≠ b := fun h => has (h ▸ hbs)
              exact apply_eq_zero_of_mem_nisanRowSpace (hcol b (hs' hbs)) hψ
                (Set.disjoint_left.mp (hdisjCol ha (hs' hbs) hba) hv)
          exact hleZ hφs
        · exact apply_eq_zero_of_mem_nisanRowSpace (hcol a ha) hφa hv
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
        (nisanRowSpace (g a) S) (⨆ b ∈ s, nisanRowSpace (g b) S)
      rw [hinf, finrank_bot, add_zero] at hgrass
      exact hgrass.symm
  rw [hsum_eq t Subset.rfl]
  exact Submodule.finrank_mono hle_sup

end NisanMatrix

/-! ### Nisan's Characterization of ROABP Width -/

section NisanCharacterization

variable {F : Type*} [Field F] {n : ℕ}

/-- **Nisan's lower bound**: layer `k` of any
ROABP computing `f` in order `σ` has at least `nisanRank f (prefixSet σ k)` vertices. -/
theorem ROABP.nisanRank_le_layerWidth (R : ROABP F n) (k : Fin (n + 1)) :
    nisanRank R.evalPoly (prefixSet R.order k.val) ≤ R.layerWidth k := by
  have hkm : k.val + (n - k.val) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)
  have heq := R.evalPoly_eq_sum_prefix_mul_suffix k.val (n - k.val) hkm
  simpa using nisanRank_le_of_sum_mul
    (g := R.prefixPoly k.val (Nat.le_of_lt_succ k.isLt))
    (h := R.suffixPoly (n - k.val) k.val hkm)
    heq
    (fun l => R.prefixPoly_mem_supported k.val (Nat.le_of_lt_succ k.isLt) l)
    (fun l => R.suffixPoly_mem_supported (n - k.val) k.val hkm l)

/-- Every prefix Nisan rank bounds the width of any ROABP computing `f` in order `σ`. -/
theorem ROABP.nisanRank_le_width (R : ROABP F n) (k : Fin (n + 1)) :
    nisanRank R.evalPoly (prefixSet R.order k.val) ≤ R.width :=
  (R.nisanRank_le_layerWidth k).trans (R.layerWidth_le_width k)

/-- Left-shifting a Nisan row in `(Fin n →₀ ℕ) → F` by variable `x` raised to exponent `e`
and restricting to column monomials vanishing on `insert x S`. -/
private noncomputable def shiftVar (S : Finset (Fin n)) (x : Fin n) (e : ℕ) :
    ((Fin n →₀ ℕ) → F) →ₗ[F] ((Fin n →₀ ℕ) → F) where
  toFun φ v := if ∀ i, i ∈ insert x S → v i = 0 then φ (v + Finsupp.single x e) else 0
  map_add' φ ψ := by funext v; dsimp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c φ := by funext v; dsimp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

private theorem shiftVar_nisanRow (f : MvPolynomial (Fin n) F) {S : Finset (Fin n)} {x : Fin n}
    (hx : x ∉ S) (e : ℕ) (u : Fin n →₀ ℕ) :
    shiftVar S x e (nisanRow f S u) =
      if ∀ i, i ∉ S → u i = 0 then nisanRow f (insert x S) (u + Finsupp.single x e) else 0 := by
  funext v
  by_cases hu : ∀ i, i ∉ S → u i = 0
  · rw [ite_eq_left hu]
    have hu' : ∀ i, i ∉ insert x S → (u + Finsupp.single x e) i = 0 := by
      intro i hi
      simp only [Finset.mem_insert, not_or] at hi
      simp [hu i hi.2, Ne.symm hi.1]
    by_cases hv : ∀ i, i ∈ insert x S → v i = 0
    · have hv' : ∀ i, i ∈ S → (v + Finsupp.single x e) i = 0 := by
        intro i hi
        have hix : x ≠ i := fun h => hx (h ▸ hi)
        simp [hv i (Finset.mem_insert_of_mem hi), hix]
      dsimp only [shiftVar, LinearMap.coe_mk, AddHom.coe_mk, nisanRow]
      rw [ite_eq_left hv, ite_eq_left ⟨hu, hv'⟩, ite_eq_left ⟨hu', hv⟩]
      congr 1
      abel
    · dsimp only [shiftVar, LinearMap.coe_mk, AddHom.coe_mk, nisanRow]
      rw [ite_eq_right hv, ite_eq_right fun h => hv h.2]
  · rw [ite_eq_right hu]
    dsimp only [shiftVar, LinearMap.coe_mk, AddHom.coe_mk, nisanRow, Pi.zero_apply]
    by_cases hv : ∀ i, i ∈ insert x S → v i = 0
    · rw [ite_eq_left hv, ite_eq_right fun h => hu h.1]
    · rw [ite_eq_right hv]

private theorem shiftVar_mem_nisanRowSpace (f : MvPolynomial (Fin n) F) {S : Finset (Fin n)}
    {x : Fin n} (hx : x ∉ S) (e : ℕ) :
    ∀ φ ∈ nisanRowSpace f S, shiftVar S x e φ ∈ nisanRowSpace f (insert x S) := by
  intro φ hφ
  induction hφ using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u, rfl⟩ := h
    rw [shiftVar_nisanRow f hx e u]
    split_ifs
    · exact Submodule.subset_span ⟨u + Finsupp.single x e, rfl⟩
    · exact Submodule.zero_mem _
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul _ _ _ h1 => rw [map_smul]; exact Submodule.smul_mem _ _ h1

private theorem shiftVar_eq_zero_of_gt_degreeOf (f : MvPolynomial (Fin n) F) {S : Finset (Fin n)}
    {x : Fin n} (hx : x ∉ S) {e : ℕ} (he : f.degreeOf x < e)
    {φ : (Fin n →₀ ℕ) → F} (hφ : φ ∈ nisanRowSpace f S) :
    shiftVar S x e φ = 0 := by
  induction hφ using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u, rfl⟩ := h
    rw [shiftVar_nisanRow f hx e u]
    split_ifs with hu
    · funext v
      dsimp only [nisanRow, Pi.zero_apply]
      split_ifs with hsupp
      · by_contra hne
        have hmem : u + Finsupp.single x e + v ∈ f.support := MvPolynomial.mem_support_iff.mpr hne
        have hle : (u + Finsupp.single x e + v) x ≤ f.degreeOf x := by
          rw [MvPolynomial.degreeOf_eq_sup]
          exact Finset.le_sup (f := fun m : Fin n →₀ ℕ => m x) hmem
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
        omega
      · rfl
    · rfl
  | zero => simp
  | add _ _ _ _ h1 h2 => simp [h1, h2]
  | smul _ _ _ h1 => simp [h1]

private noncomputable def optBasis (f : MvPolynomial (Fin n) F) (σ : Equiv.Perm (Fin n))
    (k : Fin (n + 1)) :
    Module.Basis (Fin (nisanRank f (prefixSet σ k.val))) F (nisanRowSpace f (prefixSet σ k.val)) :=
  Module.finBasis F (nisanRowSpace f (prefixSet σ k.val))

private noncomputable def nonzeroMon (f : MvPolynomial (Fin n) F) : Fin n →₀ ℕ :=
  Classical.epsilon fun m => f.coeff m ≠ 0

private theorem coeff_nonzeroMon {f : MvPolynomial (Fin n) F} (hf : f ≠ 0) :
    f.coeff (nonzeroMon f) ≠ 0 := by
  have hex : ∃ m, f.coeff m ≠ 0 := by
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hf
    exact ⟨m, MvPolynomial.mem_support_iff.mp hm⟩
  exact Classical.epsilon_spec hex

private noncomputable def rowScale (f : MvPolynomial (Fin n) F) (σ : Equiv.Perm (Fin n))
    (k : Fin (n + 1)) (i : Fin (nisanRank f (prefixSet σ k.val))) : F :=
  if k.val = 0 then
    f.coeff (nonzeroMon f) / ((optBasis f σ k i : (Fin n →₀ ℕ) → F) (nonzeroMon f))
  else if k.val = n then
    (((optBasis f σ k i : (Fin n →₀ ℕ) → F) 0))⁻¹
  else 1

private theorem smul_eq_nisanRow_zero {f : MvPolynomial (Fin n) F} (hf : f ≠ 0)
    {σ : Equiv.Perm (Fin n)} {g : (Fin n →₀ ℕ) → F}
    (hg : g ∈ nisanRowSpace f (prefixSet σ 0)) (hg0 : g ≠ 0) :
    g (nonzeroMon f) ≠ 0 ∧
      (f.coeff (nonzeroMon f) / g (nonzeroMon f)) • g = nisanRow f (prefixSet σ 0) 0 := by
  have hsp : nisanRowSpace f (prefixSet σ 0) =
      Submodule.span F {nisanRow f (prefixSet σ 0) 0} := by
    apply le_antisymm
    · rw [nisanRowSpace, Submodule.span_le]
      rintro _ ⟨u, rfl⟩
      by_cases hu : u = 0
      · subst hu; exact Submodule.subset_span rfl
      · have hzero : nisanRow f (prefixSet σ 0) u = 0 := by
          funext v
          have hnot : ¬(∀ i, i ∉ prefixSet σ 0 → u i = 0) := by
            intro hall; exact hu (Finsupp.ext fun i => hall i (by simp))
          dsimp only [nisanRow, Pi.zero_apply]
          rw [ite_eq_right fun h => hnot h.1]
        rw [hzero]; exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ rfl
      exact Submodule.subset_span ⟨0, rfl⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hsp ▸ hg)
  have ha : a ≠ 0 := fun h => hg0 (h ▸ zero_smul F _)
  have hc : f.coeff (nonzeroMon f) ≠ 0 := coeff_nonzeroMon hf
  have hm : nisanRow f (prefixSet σ 0) 0 (nonzeroMon f) = f.coeff (nonzeroMon f) := by
    dsimp only [nisanRow]
    rw [ite_eq_left ⟨fun _ _ => rfl, fun _ hi => by simp at hi⟩, zero_add]
  refine ⟨by rw [Pi.smul_apply, smul_eq_mul, hm]; exact mul_ne_zero ha hc, ?_⟩
  rw [smul_smul, Pi.smul_apply, smul_eq_mul, hm, div_mul_eq_div_div_swap, div_self hc,
    one_div_mul_cancel ha, one_smul]

private theorem optBasis_last_zero_ne_zero {f : MvPolynomial (Fin n) F} {σ : Equiv.Perm (Fin n)}
    (i : Fin (nisanRank f (prefixSet σ (Fin.last n).val))) :
    ((optBasis f σ (Fin.last n) i : (Fin n →₀ ℕ) → F) 0) ≠ 0 := by
  intro h
  apply (optBasis f σ (Fin.last n)).ne_zero i
  apply Subtype.ext
  funext v
  by_cases hv : v = 0
  · subst hv; exact h
  · exact apply_eq_zero_of_mem_nisanRowSpace (C := {(0 : Fin n →₀ ℕ)})
      (fun m _ => by
        simp only [Set.mem_singleton_iff]
        ext j
        exact splitRight_eq_zero_of_mem (prefixSet σ (Fin.last n).val) m (by simp [Fin.last]))
      (optBasis f σ (Fin.last n) i).2 (by simpa using hv)

private theorem rowScale_ne_zero {f : MvPolynomial (Fin n) F} (hf : f ≠ 0)
    (σ : Equiv.Perm (Fin n)) (k : Fin (n + 1)) (i : Fin (nisanRank f (prefixSet σ k.val))) :
    rowScale f σ k i ≠ 0 := by
  unfold rowScale
  split_ifs with h0 hn
  · have hk : k = 0 := Fin.ext h0
    subst hk
    exact div_ne_zero (coeff_nonzeroMon hf)
      (smul_eq_nisanRow_zero hf (optBasis f σ 0 i).2
        fun h => (optBasis f σ 0).ne_zero i (Subtype.ext h)).1
  · have hk : k = Fin.last n := Fin.ext hn
    subst hk
    exact inv_ne_zero (optBasis_last_zero_ne_zero i)
  · exact one_ne_zero

private noncomputable def scaledRow (f : MvPolynomial (Fin n) F) (σ : Equiv.Perm (Fin n))
    (k : Fin (n + 1)) (i : Fin (nisanRank f (prefixSet σ k.val))) : (Fin n →₀ ℕ) → F :=
  rowScale f σ k i • (optBasis f σ k i : (Fin n →₀ ℕ) → F)

private theorem scaledRow_zero {f : MvPolynomial (Fin n) F} (hf : f ≠ 0)
    (σ : Equiv.Perm (Fin n)) (i : Fin (nisanRank f (prefixSet σ (0 : Fin (n + 1)).val))) :
    scaledRow f σ 0 i = nisanRow f (prefixSet σ 0) 0 := by
  dsimp only [scaledRow, rowScale]
  rw [ite_eq_left (Fin.val_zero _)]
  exact (smul_eq_nisanRow_zero hf (optBasis f σ 0 i).2
    fun h => (optBasis f σ 0).ne_zero i (Subtype.ext h)).2

private theorem scaledRow_last {f : MvPolynomial (Fin n) F} (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) (i : Fin (nisanRank f (prefixSet σ (Fin.last n).val))) :
    scaledRow f σ (Fin.last n) i 0 = 1 := by
  dsimp only [scaledRow, rowScale]
  rw [ite_eq_right (by simp [Fin.last]; omega), ite_eq_left (by simp [Fin.last])]
  exact inv_mul_cancel₀ (optBasis_last_zero_ne_zero i)

/-- **Nisan's Characterization of ROABPs**: for every nonzero polynomial `f ∈ F[x_1, …, x_n]`
(`0 < n`) and every variable ordering `σ ∈ S_n`, there exists an ROABP computing `f` in order `σ`
whose `k`-th layer has size *exactly* `nisanRank f (prefixSet σ k)` for every `0 ≤ k ≤ n`. -/
theorem exists_roabp_layerWidth_eq_nisanRank (hn : 0 < n) {f : MvPolynomial (Fin n) F}
    (hf : f ≠ 0) (σ : Equiv.Perm (Fin n)) :
    ∃ R : ROABP F n, R.order = σ ∧ R.evalPoly = f ∧
      ∀ k : Fin (n + 1), R.layerWidth k = nisanRank f (prefixSet σ k.val) := by
  have hlw0 : nisanRank f (prefixSet σ (0 : Fin (n + 1)).val) = 1 := by
    simpa using nisanRank_empty hf
  have hlwn : nisanRank f (prefixSet σ (Fin.last n).val) = 1 := by
    simpa [Fin.last] using nisanRank_univ hf
  have hshift_mem : ∀ (k : Fin n) (e : ℕ) (φ : (Fin n →₀ ℕ) → F),
      φ ∈ nisanRowSpace f (prefixSet σ k.val) →
        shiftVar (prefixSet σ k.val) (σ k) e φ ∈ nisanRowSpace f (prefixSet σ k.succ.val) := by
    intro k e φ hφ
    rw [show k.succ.val = k.val + 1 from rfl, prefixSet_succ σ k.val k.isLt]
    exact shiftVar_mem_nisanRowSpace f (notMem_prefixSet_of_eq σ k.val k.isLt) e φ hφ
  let edgeCoeff (k : Fin n) (e : ℕ)
      (i : Fin (nisanRank f (prefixSet σ k.castSucc.val)))
      (j : Fin (nisanRank f (prefixSet σ k.succ.val))) : F :=
    rowScale f σ k.castSucc i *
      ((optBasis f σ k.succ).repr
        ⟨shiftVar (prefixSet σ k.val) (σ k) e (optBasis f σ k.castSucc i).1,
          hshift_mem k e _ (optBasis f σ k.castSucc i).2⟩ j) /
      rowScale f σ k.succ j
  let R : ROABP F n :=
    { order := σ
      layerWidth := fun k => nisanRank f (prefixSet σ k.val)
      source_eq := hlw0
      sink_eq := hlwn
      edge := fun k => Matrix.of fun i j =>
        ∑ e ∈ Finset.range (f.degreeOf (σ k) + 1),
          Polynomial.monomial e (edgeCoeff k e i j) }
  have hshift_scaled : ∀ (k : Fin n) (e : ℕ)
      (i : Fin (nisanRank f (prefixSet σ k.castSucc.val))),
      shiftVar (prefixSet σ k.val) (σ k) e (scaledRow f σ k.castSucc i) =
        ∑ j : Fin (nisanRank f (prefixSet σ k.succ.val)),
          edgeCoeff k e i j • scaledRow f σ k.succ j := by
    intro k e i
    have hrepr := congrArg Subtype.val <| (optBasis f σ k.succ).sum_repr
      ⟨shiftVar (prefixSet σ k.val) (σ k) e (optBasis f σ k.castSucc i).1,
        hshift_mem k e _ (optBasis f σ k.castSucc i).2⟩
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hrepr
    rw [scaledRow, map_smul, ← hrepr, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [scaledRow, edgeCoeff, smul_smul,
      div_mul_cancel₀ _ (rowScale_ne_zero hf σ k.succ j)]
  have hmain : ∀ (k : ℕ) (hk : k ≤ n) (u : Fin n →₀ ℕ),
      (∀ i, i ∉ prefixSet σ k → u i = 0) →
        nisanRow f (prefixSet σ k) u =
          ∑ j : Fin (R.layerWidth ⟨k, Nat.lt_succ_of_le hk⟩),
            (R.prefixPoly k hk j).coeff u •
              scaledRow f σ ⟨k, Nat.lt_succ_of_le hk⟩ j := by
    intro k hk
    induction k with
    | zero =>
      intro u hu
      have hu0 : u = 0 := Finsupp.ext fun j => hu j (by simp)
      subst hu0
      have h0 : 0 < R.layerWidth 0 := by rw [R.source_eq]; omega
      have huniq : ∀ j : Fin (R.layerWidth 0), j = ⟨0, h0⟩ := fun j =>
        Fin.ext (by have := j.isLt; have hs := R.source_eq; change j.val = 0; omega)
      change nisanRow f (prefixSet σ 0) 0 =
        ∑ j : Fin (R.layerWidth 0), (R.prefixPoly 0 hk j).coeff 0 • scaledRow f σ 0 j
      rw [Finset.sum_eq_single ⟨0, h0⟩ (fun j _ hj => (hj (huniq j)).elim)
        (fun h => (h (Finset.mem_univ _)).elim)]
      rw [ROABP.prefixPoly_zero, MvPolynomial.coeff_one, ite_eq_left rfl, one_smul]
      exact (scaledRow_zero hf σ ⟨0, h0⟩).symm
    | succ k ih =>
      intro u hu
      let x := σ ⟨k, hk⟩
      let e := u x
      let u0 : Fin n →₀ ℕ := u.erase x
      have hu0 : ∀ j, j ∉ prefixSet σ k → u0 j = 0 := by
        intro j hj
        by_cases hjx : j = x
        · simp [u0, hjx]
        · rw [Finsupp.erase_ne hjx]
          exact hu j (by
            rw [prefixSet_succ σ k hk, Finset.mem_insert]
            push Not
            exact ⟨hjx, hj⟩)
      have hu_eq : u = u0 + Finsupp.single x e := by
        ext j
        by_cases hjx : j = x
        · subst hjx; simp [u0, e]
        · simp [u0, Finsupp.erase_ne hjx, Ne.symm hjx]
      have hshift_u : nisanRow f (prefixSet σ (k + 1)) u =
          shiftVar (prefixSet σ k) x e (nisanRow f (prefixSet σ k) u0) := by
        rw [shiftVar_nisanRow f (notMem_prefixSet_of_eq σ k hk) e u0, ite_eq_left hu0,
          ← prefixSet_succ σ k hk, ← hu_eq]
      rw [hshift_u, ih (by omega) u0 hu0, map_sum]
      have hterm : ∀ i : Fin (R.layerWidth ⟨k, by omega⟩),
          shiftVar (prefixSet σ k) x e
            ((R.prefixPoly k (by omega) i).coeff u0 • scaledRow f σ ⟨k, by omega⟩ i) =
          (R.prefixPoly k (by omega) i).coeff u0 •
            ∑ j : Fin (R.layerWidth ⟨k + 1, Nat.lt_succ_of_le hk⟩),
              edgeCoeff ⟨k, hk⟩ e i j • scaledRow f σ ⟨k + 1, Nat.lt_succ_of_le hk⟩ j := fun i => by
        rw [map_smul]
        exact congrArg (_ • ·) (hshift_scaled ⟨k, hk⟩ e i)
      simp_rw [hterm, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ROABP.prefixPoly_succ, coeff_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcoeff :
          (R.prefixPoly k (by omega) i *
            Polynomial.aeval (X x : MvPolynomial (Fin n) F) (R.edge ⟨k, hk⟩ i j)).coeff u =
          (R.prefixPoly k (by omega) i).coeff u0 *
            (if e ≤ f.degreeOf x then edgeCoeff ⟨k, hk⟩ e i j else 0) := by
        rw [mul_comm, Cslib.Circuits.Arithmetic.coeff_aeval_X_mul_of_mem_supported
          (S := (prefixSet σ k : Set (Fin n))) (by simp [x, notMem_prefixSet_of_eq σ k hk])
          _ (R.prefixPoly_mem_supported k (by omega) i) u]
        rw [mul_comm]
        congr 1
        dsimp only [R, e]
        rw [Matrix.of_apply, ← Polynomial.lcoeff_apply, map_sum]
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
        by_cases he : u x ≤ f.degreeOf x
        · rw [ite_eq_left he, Finset.sum_eq_single (u x)
            (fun d _ hd => Finsupp.single_eq_of_ne (Ne.symm hd))
            (fun h => (h (Finset.mem_range.mpr (Nat.lt_succ_of_le he))).elim),
            Finsupp.single_eq_same]
        · rw [ite_eq_right he, Finset.sum_eq_zero fun d hd => Finsupp.single_eq_of_ne (by
            have := Finset.mem_range.mp hd; dsimp only [x] at he ⊢; omega)]
      rw [hcoeff]
      by_cases he : e ≤ f.degreeOf x
      · rw [ite_eq_left he, smul_smul]
      · rw [ite_eq_right he, mul_zero, zero_smul]
        have hzero : shiftVar (prefixSet σ k) (σ ⟨k, hk⟩) e
            (optBasis f σ (⟨k, hk⟩ : Fin n).castSucc i).1 = 0 :=
          shiftVar_eq_zero_of_gt_degreeOf f (notMem_prefixSet_of_eq σ k hk)
            (Nat.lt_of_not_le he)
            (optBasis f σ (⟨k, hk⟩ : Fin n).castSucc i).2
        have hec0 : edgeCoeff ⟨k, hk⟩ e i j = 0 := by
          dsimp only [edgeCoeff]
          have hsub0 : (⟨shiftVar (prefixSet σ k) (σ ⟨k, hk⟩) e
              (optBasis f σ (⟨k, hk⟩ : Fin n).castSucc i).1,
              hshift_mem ⟨k, hk⟩ e _ (optBasis f σ (⟨k, hk⟩ : Fin n).castSucc i).2⟩ :
              nisanRowSpace f (prefixSet σ (⟨k, hk⟩ : Fin n).succ.val)) = 0 := Subtype.ext hzero
          rw [hsub0, map_zero, Finsupp.zero_apply, mul_zero, zero_div]
        simp [hec0]
  refine ⟨R, rfl, ?_, fun _ => rfl⟩
  ext m
  have hlast := congrFun (hmain n le_rfl m (fun j hj => by simp at hj)) 0
  simp only [nisanRow, add_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finsupp.coe_zero, Pi.zero_apply, implies_true, and_true] at hlast
  have hcond : ∀ j : Fin n, j ∉ prefixSet σ n → m j = 0 := fun j hj => by simp at hj
  rw [ite_eq_left hcond] at hlast
  rw [ROABP.evalPoly, coeff_sum]
  symm
  refine hlast.trans (Finset.sum_congr rfl fun j _ => ?_)
  have h1 := scaledRow_last (f := f) hn σ j
  simpa [Fin.last] using congrArg ((R.prefixPoly n le_rfl j).coeff m * ·) h1

/-- Fixed-order ROABP width equals the maximum Nisan rank over all prefix cuts of `σ`
for every nonzero polynomial when `0 < n`. -/
theorem roWidthInOrder_eq_sup_nisanRank (hn : 0 < n) {f : MvPolynomial (Fin n) F} (hf : f ≠ 0)
    (σ : Equiv.Perm (Fin n)) :
    roWidthInOrder σ f =
      Finset.univ.sup fun k : Fin (n + 1) => nisanRank f (prefixSet σ k.val) := by
  apply le_antisymm
  · obtain ⟨R, hord, heval, hlw⟩ := exists_roabp_layerWidth_eq_nisanRank hn hf σ
    refine Nat.sInf_le ⟨R, hord, heval, ?_⟩
    rw [ROABP.width_le_iff]
    intro k
    rw [hlw k]
    exact Finset.le_sup (f := fun k : Fin (n + 1) => nisanRank f (prefixSet σ k.val))
      (Finset.mem_univ k)
  · obtain ⟨R, hord, heval, hlw⟩ := exists_roabp_layerWidth_eq_nisanRank hn hf σ
    have hne : { w : ℕ | ∃ R : ROABP F n, R.order = σ ∧ R.evalPoly = f ∧ R.width ≤ w }.Nonempty :=
      ⟨R.width, R, hord, heval, le_rfl⟩
    refine le_csInf hne ?_
    rintro w ⟨R', hord', heval', hw'⟩
    refine Finset.sup_le fun k _ => ?_
    rw [← hord', ← heval']
    exact (R'.nisanRank_le_width k).trans hw'

/-- Optimal ROABP width characterization via prefix Nisan ranks. -/
theorem roWidth_le_iff (hn : 0 < n) {f : MvPolynomial (Fin n) F} (hf : f ≠ 0) {w : ℕ} :
    roWidth f ≤ w ↔
      ∃ σ : Equiv.Perm (Fin n), ∀ k : Fin (n + 1), nisanRank f (prefixSet σ k.val) ≤ w := by
  constructor
  · intro h
    obtain ⟨R0, _, heval0, _⟩ := exists_roabp_layerWidth_eq_nisanRank hn hf (Equiv.refl (Fin n))
    have hne : { w' : ℕ | ∃ R : ROABP F n, R.evalPoly = f ∧ R.width ≤ w' }.Nonempty :=
      ⟨R0.width, R0, heval0, le_rfl⟩
    obtain ⟨R, heval, hRw⟩ := Nat.sInf_mem hne
    refine ⟨R.order, fun k => ?_⟩
    rw [← heval]
    exact (R.nisanRank_le_width k).trans (hRw.trans h)
  · rintro ⟨σ, hσ⟩
    obtain ⟨R, _, heval, hlw⟩ := exists_roabp_layerWidth_eq_nisanRank hn hf σ
    refine Nat.sInf_le ⟨R, heval, ?_⟩
    rw [ROABP.width_le_iff]
    intro k
    rw [hlw k]
    exact hσ k

theorem roWidthInOrder_le_iff (hn : 0 < n) {f : MvPolynomial (Fin n) F} (hf : f ≠ 0)
    (σ : Equiv.Perm (Fin n)) {w : ℕ} :
    roWidthInOrder σ f ≤ w ↔ ∀ k : Fin (n + 1), nisanRank f (prefixSet σ k.val) ≤ w := by
  rw [roWidthInOrder_eq_sup_nisanRank hn hf σ, Finset.sup_le_iff]
  simp

theorem nisanRank_le_roWidthInOrder (hn : 0 < n) {f : MvPolynomial (Fin n) F} (hf : f ≠ 0)
    (σ : Equiv.Perm (Fin n)) (k : Fin (n + 1)) :
    nisanRank f (prefixSet σ k.val) ≤ roWidthInOrder σ f := by
  rw [roWidthInOrder_eq_sup_nisanRank hn hf σ]
  exact Finset.le_sup (f := fun k : Fin (n + 1) => nisanRank f (prefixSet σ k.val))
    (Finset.mem_univ k)

theorem roWidth_le_roWidthInOrder (hn : 0 < n) {f : MvPolynomial (Fin n) F} (hf : f ≠ 0)
    (σ : Equiv.Perm (Fin n)) : roWidth f ≤ roWidthInOrder σ f := by
  rw [roWidth_le_iff hn hf]
  exact ⟨σ, fun k => nisanRank_le_roWidthInOrder hn hf σ k⟩

theorem exists_roWidthInOrder_eq_roWidth (hn : 0 < n) {f : MvPolynomial (Fin n) F} (hf : f ≠ 0) :
    ∃ σ : Equiv.Perm (Fin n), roWidthInOrder σ f = roWidth f := by
  obtain ⟨σ, hσ⟩ := (roWidth_le_iff hn hf).mp le_rfl
  exact ⟨σ, le_antisymm ((roWidthInOrder_le_iff hn hf σ).mpr hσ)
    (roWidth_le_roWidthInOrder hn hf σ)⟩

/-- For `n ≥ 2` and `f ≠ 0`, `roWidthInOrder σ f` equals the maximum Nisan rank over proper
nonempty prefixes `1 ≤ k ≤ n - 1`. -/
theorem roWidthInOrder_eq_sup_proper (hn : 2 ≤ n) {f : MvPolynomial (Fin n) F} (hf : f ≠ 0)
    (σ : Equiv.Perm (Fin n)) :
    roWidthInOrder σ f =
      (Finset.Icc 1 (n - 1)).sup fun k => nisanRank f (prefixSet σ k) := by
  rw [roWidthInOrder_eq_sup_nisanRank (by omega) hf σ]
  apply le_antisymm
  · refine Finset.sup_le fun k _ => ?_
    by_cases h0 : k.val = 0
    · rw [h0, prefixSet_zero, nisanRank_empty hf]
      exact (one_le_nisanRank_of_ne_zero hf (prefixSet σ 1)).trans
        (Finset.le_sup (f := fun k => nisanRank f (prefixSet σ k))
          (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
    · by_cases hlast : k.val = n
      · rw [hlast, prefixSet_self, nisanRank_univ hf]
        exact (one_le_nisanRank_of_ne_zero hf (prefixSet σ 1)).trans
          (Finset.le_sup (f := fun k => nisanRank f (prefixSet σ k))
            (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
      · exact Finset.le_sup (f := fun k => nisanRank f (prefixSet σ k))
          (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · refine Finset.sup_le fun k hk => ?_
    have hklt : k < n + 1 := by have := (Finset.mem_Icc.mp hk).2; omega
    exact Finset.le_sup (f := fun j : Fin (n + 1) => nisanRank f (prefixSet σ j.val))
      (b := (⟨k, hklt⟩ : Fin (n + 1))) (Finset.mem_univ _)

end NisanCharacterization

end CslibFrontier.Circuits.Arithmetic
