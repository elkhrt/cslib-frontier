module
-- upstream: candidate

public import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Three-by-Three Permanent Two-Entry Boolean-Sum Gadget

A `3 × 3` block-matrix gadget for the matrix permanent over an arbitrary commutative ring `R`
containing an element `half` with `2 * half = 1`. Given any square matrix `X` and two entries
`(r₀, c₀)` and `(r₁, c₁)` in distinct columns (`c₀ ≠ c₁`), bordering `X` by three rows and three
columns yields a `(3 + |ι|) × (3 + |ι|)` matrix whose permanent equals
`perm(X[0, 0]) + perm(X[1, 1])`, where `X[v, v]` replaces both entries by `v`.

## Main definitions

* `Cslib.Circuits.Arithmetic.permGadgetU`: the `3 × 3` upper-left gadget matrix `U`.
* `Cslib.Circuits.Arithmetic.setTwoEntries`: matrix with entries `(r₀, c₀)` and `(r₁, c₁)`
  replaced by a given value.
* `Cslib.Circuits.Arithmetic.permTwoEntryGadgetBlock`: the `(3 + |ι|) × (3 + |ι|)` block matrix
  on `Fin 3 ⊕ ι`.

## Main results

* `Cslib.Circuits.Arithmetic.permanent_permTwoEntryGadgetBlock`:
  `perm(E) = perm(X[0, 0]) + perm(X[1, 1])` for any `c₀ ≠ c₁` whenever `2 * half = 1`.
-/

public section

namespace Cslib.Circuits.Arithmetic

open Matrix Finset

section PermGadget

variable {R : Type*} [CommRing R]

/-- The `3 × 3` upper-left gadget block `U` with rows `[1, 1, 1]`, `[1, 0, -1]`, and
`[-half, half, 3 * half]`. -/
@[expose] def permGadgetU (half : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun r c =>
    match r, c with
    | 0, 0 => 1
    | 0, 1 => 1
    | 0, 2 => 1
    | 1, 0 => 1
    | 1, 1 => 0
    | 1, 2 => -1
    | 2, 0 => -half
    | 2, 1 => half
    | 2, 2 => 3 * half

/-- Replace entries `(r₀, c₀)` and `(r₁, c₁)` of `X` with `v`. -/
@[expose] def setTwoEntries {ι : Type*} [DecidableEq ι] (X : Matrix ι ι R)
    (r₀ c₀ r₁ c₁ : ι) (v : R) : Matrix ι ι R :=
  Matrix.of fun r c => if (r = r₀ ∧ c = c₀) ∨ (r = r₁ ∧ c = c₁) then v else X r c

/-- The `(3 + |ι|) × (3 + |ι|)` block permanent gadget `E` on `Fin 3 ⊕ ι` for summing out
two entries `(r₀, c₀)` and `(r₁, c₁)` in distinct columns (`c₀ ≠ c₁`). -/
@[expose] def permTwoEntryGadgetBlock {ι : Type*} [DecidableEq ι] (half : R) (X : Matrix ι ι R)
    (r₀ c₀ r₁ c₁ : ι) : Matrix (Fin 3 ⊕ ι) (Fin 3 ⊕ ι) R :=
  Matrix.of fun x y =>
    match x, y with
    | Sum.inl i, Sum.inl j => permGadgetU half i j
    | Sum.inl i, Sum.inr c => if (i = 1 ∧ c = c₀) ∨ (i = 2 ∧ c = c₁) then 1 else 0
    | Sum.inr r, Sum.inl j => if (r = r₀ ∧ j = 1) ∨ (r = r₁ ∧ j = 2) then 1 else 0
    | Sum.inr r, Sum.inr c => setTwoEntries X r₀ c₀ r₁ c₁ 0 r c

theorem permGadgetU_zero (half : R) (j : Fin 3) : permGadgetU half 0 j = 1 := by
  fin_cases j <;> rfl

theorem permGadgetU_one_zero (half : R) : permGadgetU half 1 0 = 1 := rfl
theorem permGadgetU_one_one (half : R) : permGadgetU half 1 1 = 0 := rfl
theorem permGadgetU_one_two (half : R) : permGadgetU half 1 2 = -1 := rfl
theorem permGadgetU_two_zero (half : R) : permGadgetU half 2 0 = -half := rfl
theorem permGadgetU_two_one (half : R) : permGadgetU half 2 1 = half := rfl
theorem permGadgetU_two_two (half : R) : permGadgetU half 2 2 = 3 * half := rfl

omit [CommRing R] in
theorem setTwoEntries_apply {ι : Type*} [DecidableEq ι] (X : Matrix ι ι R)
    (r₀ c₀ r₁ c₁ : ι) (v : R) (r c : ι) :
    setTwoEntries X r₀ c₀ r₁ c₁ v r c =
      if (r = r₀ ∧ c = c₀) ∨ (r = r₁ ∧ c = c₁) then v else X r c :=
  rfl

theorem permTwoEntryGadgetBlock_inl_inl {ι : Type*} [DecidableEq ι] (half : R) (X : Matrix ι ι R)
    (r₀ c₀ r₁ c₁ : ι) (i j : Fin 3) :
    permTwoEntryGadgetBlock half X r₀ c₀ r₁ c₁ (.inl i) (.inl j) = permGadgetU half i j :=
  rfl

theorem permTwoEntryGadgetBlock_inl_inr {ι : Type*} [DecidableEq ι] (half : R) (X : Matrix ι ι R)
    (r₀ c₀ r₁ c₁ : ι) (i : Fin 3) (c : ι) :
    permTwoEntryGadgetBlock half X r₀ c₀ r₁ c₁ (.inl i) (.inr c) =
      if (i = 1 ∧ c = c₀) ∨ (i = 2 ∧ c = c₁) then 1 else 0 :=
  rfl

theorem permTwoEntryGadgetBlock_inr_inl {ι : Type*} [DecidableEq ι] (half : R) (X : Matrix ι ι R)
    (r₀ c₀ r₁ c₁ : ι) (r : ι) (j : Fin 3) :
    permTwoEntryGadgetBlock half X r₀ c₀ r₁ c₁ (.inr r) (.inl j) =
      if (r = r₀ ∧ j = 1) ∨ (r = r₁ ∧ j = 2) then 1 else 0 :=
  rfl

theorem permTwoEntryGadgetBlock_inr_inr {ι : Type*} [DecidableEq ι] (half : R) (X : Matrix ι ι R)
    (r₀ c₀ r₁ c₁ : ι) (r c : ι) :
    permTwoEntryGadgetBlock half X r₀ c₀ r₁ c₁ (.inr r) (.inr c) =
      setTwoEntries X r₀ c₀ r₁ c₁ 0 r c :=
  rfl

/-- Involution cancellation over a commutative ring where `2 * half = 1`. -/
private theorem sum_eq_zero_of_involution {α : Type*} (S : Finset α)
    (f : α → R) (inv : α → α) (half : R) (hhalf : 2 * half = 1)
    (hmem : ∀ x ∈ S, inv x ∈ S) (hinv : ∀ x ∈ S, inv (inv x) = x)
    (hneg : ∀ x ∈ S, f (inv x) = -f x) :
    ∑ x ∈ S, f x = 0 := by
  have hsum : ∑ x ∈ S, f x = ∑ x ∈ S, f (inv x) := by
    refine Finset.sum_bij (fun x _ => inv x) hmem ?_ ?_ (fun x hx => by rw [hinv x hx])
    · intro a ha b hb hab
      rw [← hinv a ha, ← hinv b hb, hab]
    · intro b hb
      exact ⟨inv b, hmem b hb, hinv b hb⟩
  have hsum_neg : ∑ x ∈ S, f x = -(∑ x ∈ S, f x) := by
    calc ∑ x ∈ S, f x
        = ∑ x ∈ S, f (inv x) := hsum
      _ = ∑ x ∈ S, -f x := Finset.sum_congr rfl hneg
      _ = -(∑ x ∈ S, f x) := by rw [Finset.sum_neg_distrib]
  have h2sum : (2 : R) * (∑ x ∈ S, f x) = 0 := by
    rw [two_mul]
    nth_rw 2 [hsum_neg]
    exact add_neg_cancel _
  calc ∑ x ∈ S, f x
      = 1 * ∑ x ∈ S, f x := (one_mul _).symm
    _ = (2 * half) * ∑ x ∈ S, f x := by rw [hhalf]
    _ = half * (2 * ∑ x ∈ S, f x) := by ring
    _ = 0 := by rw [h2sum, mul_zero]

/-- Explicit evaluation `(permGadgetU half).permanent = 2`. -/
private theorem permanent_permGadgetU (half : R) (hhalf : 2 * half = 1) :
    (permGadgetU half).permanent = 2 := by
  let p0 : Equiv.Perm (Fin 3) := 1
  let p1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let p2 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let p3 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let p4 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let p5 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
  have h12_0 : Equiv.swap (1 : Fin 3) 2 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have h01_2 : Equiv.swap (0 : Fin 3) 1 2 = 2 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have h02_1 : Equiv.swap (0 : Fin 3) 2 1 = 1 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {p0, p1, p2, p3, p4, p5} := by
    ext σ
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    rcases h0 : σ 0 with ⟨v0, hv0⟩
    rcases h1 : σ 1 with ⟨v1, hv1⟩
    rcases h2 : σ 2 with ⟨v2, hv2⟩
    have h01 : σ 0 ≠ σ 1 := fun h => by have := σ.injective h; simp at this
    have h02 : σ 0 ≠ σ 2 := fun h => by have := σ.injective h; simp at this
    have h12 : σ 1 ≠ σ 2 := fun h => by have := σ.injective h; simp at this
    rw [h0, h1] at h01; rw [h0, h2] at h02; rw [h1, h2] at h12
    interval_cases v0 <;> interval_cases v1 <;> interval_cases v2
    all_goals try (exfalso; exact h01 rfl)
    all_goals try (exfalso; exact h02 rfl)
    all_goals try (exfalso; exact h12 rfl)
    · left; ext i; fin_cases i <;> simp [p0, h0, h1, h2]
    · right; right; right; left; ext i; fin_cases i <;> simp [p3, h0, h1, h2, h12_0]
    · right; left; ext i; fin_cases i <;> simp [p1, h0, h1, h2, h01_2]
    · right; right; right; right; left; ext i; fin_cases i <;> simp [p4, h0, h1, h2, h12_0, h01_2]
    · right; right; right; right; right; ext i; fin_cases i <;> simp [p5, h0, h1, h2, h12_0, h01_2]
    · right; right; left; ext i; fin_cases i <;> simp [p2, h0, h1, h2, h02_1]
  have hnd : ([p0, p1, p2, p3, p4, p5] : List (Equiv.Perm (Fin 3))).Nodup := by decide
  change ∑ σ : Equiv.Perm (Fin 3), ∏ i : Fin 3, permGadgetU half (σ i) i = 2
  rw [huniv]
  change ∑ σ ∈ ([p0, p1, p2, p3, p4, p5] : List (Equiv.Perm (Fin 3))).toFinset,
      ∏ i : Fin 3, permGadgetU half (σ i) i = 2
  rw [List.sum_toFinset _ hnd]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.prod_univ_three,
    p0, p1, p2, p3, p4, p5, Equiv.Perm.one_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right, h12_0, h01_2, h02_1, Fin.isValue, permGadgetU, Matrix.of_apply]
  linear_combination 2 * hhalf

/-- Any permutation of `Fin 3 ⊕ ι` preserving `Sum.inl` and `Sum.inr` factors as
`Equiv.Perm.sumCongr τ π`. -/
private theorem exists_sumCongr_of_preserves {ι : Type*} (σ : Equiv.Perm (Fin 3 ⊕ ι))
    (hL : ∀ i : Fin 3, (σ (Sum.inl i)).isLeft) (hR : ∀ c : ι, (σ (Sum.inr c)).isRight) :
    ∃ (τ : Equiv.Perm (Fin 3)) (π : Equiv.Perm ι), σ = Equiv.Perm.sumCongr τ π := by
  have hL_symm : ∀ i : Fin 3, (σ.symm (Sum.inl i)).isLeft := by
    intro i
    rcases h : σ.symm (Sum.inl i) with j | c
    · simp
    · have := hR c
      rw [show σ (Sum.inr c) = Sum.inl i from by rw [← h, σ.apply_symm_apply]] at this
      simp at this
  have hR_symm : ∀ r : ι, (σ.symm (Sum.inr r)).isRight := by
    intro r
    rcases h : σ.symm (Sum.inr r) with j | c
    · have := hL j
      rw [show σ (Sum.inl j) = Sum.inr r from by rw [← h, σ.apply_symm_apply]] at this
      simp at this
    · simp
  let τ : Equiv.Perm (Fin 3) :=
    { toFun := fun i => (σ (Sum.inl i)).getLeft (hL i)
      invFun := fun i => (σ.symm (Sum.inl i)).getLeft (hL_symm i)
      left_inv := fun i => by
        have h1 : (Sum.inl ((σ (Sum.inl i)).getLeft (hL i)) : Fin 3 ⊕ ι) = σ (Sum.inl i) :=
          Sum.inl_getLeft (σ (Sum.inl i)) (hL i)
        have h2 : (Sum.inl ((σ.symm (Sum.inl ((σ (Sum.inl i)).getLeft (hL i)))).getLeft
            (hL_symm _)) : Fin 3 ⊕ ι) = Sum.inl i := by
          rw [Sum.inl_getLeft, h1, σ.symm_apply_apply]
        exact Sum.inl.inj h2
      right_inv := fun i => by
        have h1 : (Sum.inl ((σ.symm (Sum.inl i)).getLeft (hL_symm i)) : Fin 3 ⊕ ι) =
            σ.symm (Sum.inl i) :=
          Sum.inl_getLeft (σ.symm (Sum.inl i)) (hL_symm i)
        have h2 : (Sum.inl ((σ (Sum.inl ((σ.symm (Sum.inl i)).getLeft (hL_symm i)))).getLeft
            (hL _)) : Fin 3 ⊕ ι) = Sum.inl i := by
          rw [Sum.inl_getLeft, h1, σ.apply_symm_apply]
        exact Sum.inl.inj h2 }
  let π : Equiv.Perm ι :=
    { toFun := fun c => (σ (Sum.inr c)).getRight (hR c)
      invFun := fun r => (σ.symm (Sum.inr r)).getRight (hR_symm r)
      left_inv := fun c => by
        have h1 : (Sum.inr ((σ (Sum.inr c)).getRight (hR c)) : Fin 3 ⊕ ι) = σ (Sum.inr c) :=
          Sum.inr_getRight (σ (Sum.inr c)) (hR c)
        have h2 : (Sum.inr ((σ.symm (Sum.inr ((σ (Sum.inr c)).getRight (hR c)))).getRight
            (hR_symm _)) : Fin 3 ⊕ ι) = Sum.inr c := by
          rw [Sum.inr_getRight, h1, σ.symm_apply_apply]
        exact Sum.inr.inj h2
      right_inv := fun r => by
        have h1 : (Sum.inr ((σ.symm (Sum.inr r)).getRight (hR_symm r)) : Fin 3 ⊕ ι) =
            σ.symm (Sum.inr r) :=
          Sum.inr_getRight (σ.symm (Sum.inr r)) (hR_symm r)
        have h2 : (Sum.inr ((σ (Sum.inr ((σ.symm (Sum.inr r)).getRight (hR_symm r)))).getRight
            (hR _)) : Fin 3 ⊕ ι) = Sum.inr r := by
          rw [Sum.inr_getRight, h1, σ.apply_symm_apply]
        exact Sum.inr.inj h2 }
  refine ⟨τ, π, ?_⟩
  ext x
  rcases x with i | c
  · exact (Sum.inl_getLeft (σ (Sum.inl i)) (hL i)).symm
  · exact (Sum.inr_getRight (σ (Sum.inr c)) (hR c)).symm

/-- Decidable admissibility predicate for permutations contributing to `permTwoEntryGadgetBlock`. -/
private def gadgetGood {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r₀ c₀ r₁ c₁ : ι) (σ : Equiv.Perm (Fin 3 ⊕ ι)) : Bool :=
  (σ (Sum.inl 0)).isLeft &&
  ((σ (Sum.inl 1)).isLeft || decide (σ (Sum.inl 1) = Sum.inr r₀)) &&
  ((σ (Sum.inl 2)).isLeft || decide (σ (Sum.inl 2) = Sum.inr r₁)) &&
  ((σ (Sum.inr c₀)).isRight || decide (σ (Sum.inr c₀) = Sum.inl 1)) &&
  ((σ (Sum.inr c₁)).isRight || decide (σ (Sum.inr c₁) = Sum.inl 2)) &&
  decide (∀ c : ι, c ≠ c₀ → c ≠ c₁ → (σ (Sum.inr c)).isRight)

private theorem gadgetGood_eq_true_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r₀ c₀ r₁ c₁ : ι) (σ : Equiv.Perm (Fin 3 ⊕ ι)) :
    gadgetGood r₀ c₀ r₁ c₁ σ = true ↔
      (σ (Sum.inl 0)).isLeft ∧
      ((σ (Sum.inl 1)).isLeft ∨ σ (Sum.inl 1) = Sum.inr r₀) ∧
      ((σ (Sum.inl 2)).isLeft ∨ σ (Sum.inl 2) = Sum.inr r₁) ∧
      ((σ (Sum.inr c₀)).isRight ∨ σ (Sum.inr c₀) = Sum.inl 1) ∧
      ((σ (Sum.inr c₁)).isRight ∨ σ (Sum.inr c₁) = Sum.inl 2) ∧
      (∀ c : ι, c ≠ c₀ → c ≠ c₁ → (σ (Sum.inr c)).isRight) := by
  simp only [gadgetGood, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]

/-- 4-bit crossing tag classifying permutations of `Fin 3 ⊕ ι`. -/
private def gadgetTag {ι : Type*} [DecidableEq ι] (r₀ c₀ r₁ c₁ : ι)
    (σ : Equiv.Perm (Fin 3 ⊕ ι)) : (Bool × Bool) × (Bool × Bool) :=
  ((decide (σ (Sum.inl 1) = Sum.inr r₀), decide (σ (Sum.inl 2) = Sum.inr r₁)),
   (decide (σ (Sum.inr c₀) = Sum.inl 1), decide (σ (Sum.inr c₁) = Sum.inl 2)))

private theorem gadgetFib_TF_FT_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (half : R) (hhalf : 2 * half = 1) (X : Matrix ι ι R) {r₀ c₀ r₁ c₁ : ι} :
    ∑ σ ∈ (univ.filter fun σ => gadgetGood r₀ c₀ r₁ c₁ σ = true).filter
        (fun σ => gadgetTag r₀ c₀ r₁ c₁ σ = ((true, false), (false, true))),
      ∏ x, permTwoEntryGadgetBlock half X r₀ c₀ r₁ c₁ (σ x) x = 0 := by
  let E := permTwoEntryGadgetBlock half X r₀ c₀ r₁ c₁
  let w : Equiv.Perm (Fin 3 ⊕ ι) → R := fun σ => ∏ x, E (σ x) x
  let S := (univ.filter fun σ => gadgetGood r₀ c₀ r₁ c₁ σ = true).filter
    (fun σ => gadgetTag r₀ c₀ r₁ c₁ σ = ((true, false), (false, true)))
  let sw : Equiv.Perm (Fin 3 ⊕ ι) := Equiv.swap (Sum.inl 0) (Sum.inl 1)
  have hsw_inr (r : ι) : sw (Sum.inr r) = Sum.inr r :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  have hsw_2 : sw (Sum.inl 2) = Sum.inl 2 :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  have hsw_pres_right (y : Fin 3 ⊕ ι) (hy : y.isRight) : (sw y).isRight := by
    rcases y with i | r
    · simp at hy
    · simp [hsw_inr]
  have hsw_pres_left (y : Fin 3 ⊕ ι) (hy : y.isLeft) : (sw y).isLeft := by
    rcases y with i | r
    · fin_cases i
      · simp [sw]
      · simp [sw]
      · simp [hsw_2]
    · simp at hy
  have hsw_val (σ : Equiv.Perm (Fin 3 ⊕ ι)) (hσ : σ ∈ S) :
      σ (Sum.inl 1) = Sum.inr r₀ ∧ σ (Sum.inr c₁) = Sum.inl 2 ∧
      ((σ (Sum.inl 0) = Sum.inl 0 ∧ σ (Sum.inl 2) = Sum.inl 1) ∨
       (σ (Sum.inl 0) = Sum.inl 1 ∧ σ (Sum.inl 2) = Sum.inl 0)) := by
    simp only [S, mem_filter, mem_univ, true_and, gadgetGood_eq_true_iff, gadgetTag,
      Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not] at hσ
    obtain ⟨⟨hg0, -, hg2, -, -, -⟩, ⟨ht1, ht2⟩, ⟨-, ht4⟩⟩ := hσ
    refine ⟨ht1, ht4, ?_⟩
    rcases h0 : σ (Sum.inl 0) with i0 | r
    · rcases h2 : σ (Sum.inl 2) with i2 | r
      · have h0ne2 : i0 ≠ 2 := fun h => by
          have := σ.injective ((h0.trans (congrArg Sum.inl h)).trans ht4.symm)
          simp at this
        have h2ne2 : i2 ≠ 2 := fun h => by
          have := σ.injective ((h2.trans (congrArg Sum.inl h)).trans ht4.symm)
          simp at this
        have h02 : i0 ≠ i2 := fun h => by
          have := σ.injective (h0.trans (congrArg Sum.inl h) |>.trans h2.symm)
          simp at this
        fin_cases i0 <;> fin_cases i2 <;> simp_all
      · exact absurd (hg2.resolve_left (by simp [h2])) ht2
    · simp [h0] at hg0
  refine sum_eq_zero_of_involution S w (fun σ => sw * σ) half hhalf ?_ ?_ ?_
  · intro σ hσ
    obtain ⟨ht1, ht4, -⟩ := hsw_val σ hσ
    simp only [S, mem_filter, mem_univ, true_and, gadgetGood_eq_true_iff, gadgetTag,
      Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not] at hσ ⊢
    obtain ⟨⟨hg0, -, hg2, hg3, -, hg5⟩, ⟨-, ht2⟩, ⟨ht3, -⟩⟩ := hσ
    have hσc0_R : (σ (Sum.inr c₀)).isRight := hg3.resolve_right ht3
    refine ⟨⟨hsw_pres_left _ hg0, Or.inr (by simp [ht1, hsw_inr]),
      Or.inl (hsw_pres_left _ (hg2.resolve_right ht2)),
      Or.inl (hsw_pres_right _ hσc0_R), Or.inr (by simp [ht4, hsw_2]),
      fun c hc0 hc1 => hsw_pres_right _ (hg5 c hc0 hc1)⟩,
      ⟨by simp [ht1, hsw_inr], fun h => by
        have : σ (Sum.inl 2) = Sum.inr r₁ := by
          have := congrArg sw h; simpa [sw, hsw_inr] using this
        exact ht2 this⟩,
      ⟨fun h => by
        have hR := hsw_pres_right _ hσc0_R
        rw [Equiv.Perm.mul_apply] at h
        rw [h] at hR
        simp at hR,
       by simp [ht4, hsw_2]⟩⟩
  · intro σ _
    ext x; simp [sw]
  · intro σ hσ
    obtain ⟨-, -, h02⟩ := hsw_val σ hσ
    have hother : ∀ x : Fin 3 ⊕ ι, x ≠ Sum.inl 0 → x ≠ Sum.inl 2 →
        E ((sw * σ) x) x = E (σ x) x := by
      intro x hx0 hx2
      have hne0 : σ x ≠ Sum.inl 0 := fun h => by
        rcases h02 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact hx0 (σ.injective (h.trans ha.symm))
        · exact hx2 (σ.injective (h.trans hb.symm))
      have hne1 : σ x ≠ Sum.inl 1 := fun h => by
        rcases h02 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact hx2 (σ.injective (h.trans hb.symm))
        · exact hx0 (σ.injective (h.trans ha.symm))
      simp [sw, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
    have hprod_split (τ : Equiv.Perm (Fin 3 ⊕ ι)) :
        w τ = E (τ (Sum.inl 0)) (Sum.inl 0) * E (τ (Sum.inl 2)) (Sum.inl 2) *
          ∏ x ∈ (univ.erase (Sum.inl 0)).erase (Sum.inl 2), E (τ x) x := by
      dsimp only [w]
      rw [← Finset.mul_prod_erase _ _ (mem_univ (Sum.inl 0)),
        ← Finset.mul_prod_erase _ _ (mem_erase.2 ⟨by simp, mem_univ (Sum.inl 2)⟩), mul_assoc]
    rw [hprod_split (sw * σ), hprod_split σ]
    have hrest :
        (∏ x ∈ (univ.erase (Sum.inl 0)).erase (Sum.inl 2), E ((sw * σ) x) x) =
        ∏ x ∈ (univ.erase (Sum.inl 0)).erase (Sum.inl 2), E (σ x) x :=
      Finset.prod_congr rfl fun x hx =>
        hother x (mem_erase.1 (mem_erase.1 hx).2).1 (mem_erase.1 hx).1
    rw [hrest, ← neg_mul]
    congr 1
    rcases h02 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      simp [sw, ha, hb, E, permTwoEntryGadgetBlock, permGadgetU]

private theorem gadgetFib_FT_TF_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (half : R) (hhalf : 2 * half = 1) (X : Matrix ι ι R) {r₀ c₀ r₁ c₁ : ι} :
    ∑ σ ∈ (univ.filter fun σ => gadgetGood r₀ c₀ r₁ c₁ σ = true).filter
        (fun σ => gadgetTag r₀ c₀ r₁ c₁ σ = ((false, true), (true, false))),
      ∏ x, permTwoEntryGadgetBlock half X r₀ c₀ r₁ c₁ (σ x) x = 0 := by
  let E := permTwoEntryGadgetBlock half X r₀ c₀ r₁ c₁
  let w : Equiv.Perm (Fin 3 ⊕ ι) → R := fun σ => ∏ x, E (σ x) x
  let S := (univ.filter fun σ => gadgetGood r₀ c₀ r₁ c₁ σ = true).filter
    (fun σ => gadgetTag r₀ c₀ r₁ c₁ σ = ((false, true), (true, false)))
  let sw : Equiv.Perm (Fin 3 ⊕ ι) := Equiv.swap (Sum.inl 0) (Sum.inl 2)
  have hsw_inr (r : ι) : sw (Sum.inr r) = Sum.inr r :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  have hsw_1 : sw (Sum.inl 1) = Sum.inl 1 :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  have hsw_pres_right (y : Fin 3 ⊕ ι) (hy : y.isRight) : (sw y).isRight := by
    rcases y with i | r
    · simp at hy
    · simp [hsw_inr]
  have hsw_pres_left (y : Fin 3 ⊕ ι) (hy : y.isLeft) : (sw y).isLeft := by
    rcases y with i | r
    · fin_cases i
      · simp [sw]
      · simp [hsw_1]
      · simp [sw]
    · simp at hy
  have hsw_val (σ : Equiv.Perm (Fin 3 ⊕ ι)) (hσ : σ ∈ S) :
      σ (Sum.inl 2) = Sum.inr r₁ ∧ σ (Sum.inr c₀) = Sum.inl 1 ∧
      ((σ (Sum.inl 0) = Sum.inl 0 ∧ σ (Sum.inl 1) = Sum.inl 2) ∨
       (σ (Sum.inl 0) = Sum.inl 2 ∧ σ (Sum.inl 1) = Sum.inl 0)) := by
    simp only [S, mem_filter, mem_univ, true_and, gadgetGood_eq_true_iff, gadgetTag,
      Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not] at hσ
    obtain ⟨⟨hg0, hg1, -, -, -, -⟩, ⟨ht1, ht2⟩, ⟨ht3, -⟩⟩ := hσ
    refine ⟨ht2, ht3, ?_⟩
    rcases h0 : σ (Sum.inl 0) with i0 | r
    · rcases h1 : σ (Sum.inl 1) with i1 | r
      · have h0ne1 : i0 ≠ 1 := fun h => by
          have := σ.injective ((h0.trans (congrArg Sum.inl h)).trans ht3.symm)
          simp at this
        have h1ne1 : i1 ≠ 1 := fun h => by
          have := σ.injective ((h1.trans (congrArg Sum.inl h)).trans ht3.symm)
          simp at this
        have h01 : i0 ≠ i1 := fun h => by
          have := σ.injective (h0.trans (congrArg Sum.inl h) |>.trans h1.symm)
          simp at this
        fin_cases i0 <;> fin_cases i1 <;> simp_all
      · exact absurd (hg1.resolve_left (by simp [h1])) ht1
    · simp [h0] at hg0
  refine sum_eq_zero_of_involution S w (fun σ => sw * σ) half hhalf ?_ ?_ ?_
  · intro σ hσ
    obtain ⟨ht2, ht3, -⟩ := hsw_val σ hσ
    simp only [S, mem_filter, mem_univ, true_and, gadgetGood_eq_true_iff, gadgetTag,
      Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not] at hσ ⊢
    obtain ⟨⟨hg0, hg1, -, -, hg4, hg5⟩, ⟨ht1, -⟩, ⟨-, ht4⟩⟩ := hσ
    have hσc1_R : (σ (Sum.inr c₁)).isRight := hg4.resolve_right ht4
    refine ⟨⟨hsw_pres_left _ hg0, Or.inl (hsw_pres_left _ (hg1.resolve_right ht1)),
      Or.inr (by simp [ht2, hsw_inr]),
      Or.inr (by simp [ht3, hsw_1]), Or.inl (hsw_pres_right _ hσc1_R),
      fun c hc0 hc1 => hsw_pres_right _ (hg5 c hc0 hc1)⟩,
      ⟨fun h => by
        have : σ (Sum.inl 1) = Sum.inr r₀ := by
          have := congrArg sw h; simpa [sw, hsw_inr] using this
        exact ht1 this,
       by simp [ht2, hsw_inr]⟩,
      ⟨by simp [ht3, hsw_1], fun h => by
        have hR := hsw_pres_right _ hσc1_R
        rw [Equiv.Perm.mul_apply] at h
        rw [h] at hR
        simp at hR⟩⟩
  · intro σ _
    ext x; simp [sw]
  · intro σ hσ
    obtain ⟨-, -, h01⟩ := hsw_val σ hσ
    have hother : ∀ x : Fin 3 ⊕ ι, x ≠ Sum.inl 0 → x ≠ Sum.inl 1 →
        E ((sw * σ) x) x = E (σ x) x := by
      intro x hx0 hx1
      have hne0 : σ x ≠ Sum.inl 0 := fun h => by
        rcases h01 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact hx0 (σ.injective (h.trans ha.symm))
        · exact hx1 (σ.injective (h.trans hb.symm))
      have hne2 : σ x ≠ Sum.inl 2 := fun h => by
        rcases h01 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact hx1 (σ.injective (h.trans hb.symm))
        · exact hx0 (σ.injective (h.trans ha.symm))
      simp [sw, Equiv.swap_apply_of_ne_of_ne hne0 hne2]
    have hprod_split (τ : Equiv.Perm (Fin 3 ⊕ ι)) :
        w τ = E (τ (Sum.inl 0)) (Sum.inl 0) * E (τ (Sum.inl 1)) (Sum.inl 1) *
          ∏ x ∈ (univ.erase (Sum.inl 0)).erase (Sum.inl 1), E (τ x) x := by
      dsimp only [w]
      rw [← Finset.mul_prod_erase _ _ (mem_univ (Sum.inl 0)),
        ← Finset.mul_prod_erase _ _ (mem_erase.2 ⟨by simp, mem_univ (Sum.inl 1)⟩), mul_assoc]
    rw [hprod_split (sw * σ), hprod_split σ]
    have hrest :
        (∏ x ∈ (univ.erase (Sum.inl 0)).erase (Sum.inl 1), E ((sw * σ) x) x) =
        ∏ x ∈ (univ.erase (Sum.inl 0)).erase (Sum.inl 1), E (σ x) x :=
      Finset.prod_congr rfl fun x hx =>
        hother x (mem_erase.1 (mem_erase.1 hx).2).1 (mem_erase.1 hx).1
    rw [hrest, ← neg_mul]
    congr 1
    rcases h01 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      simp [sw, ha, hb, E, permTwoEntryGadgetBlock, permGadgetU]

private theorem gadgetFib_FFFF_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (half : R) (hhalf : 2 * half = 1) (X : Matrix ι ι R) {r₀ c₀ r₁ c₁ : ι} :
    ∑ σ ∈ (univ.filter fun σ => gadgetGood r₀ c₀ r₁ c₁ σ = true).filter
        (fun σ => gadgetTag r₀ c₀ r₁ c₁ σ = ((false, false), (false, false))),
      ∏ x, permTwoEntryGadgetBlock half X r₀ c₀ r₁ c₁ (σ x) x =
      ∑ π : Equiv.Perm ι, (2 : R) * ∏ c : ι, setTwoEntries X r₀ c₀ r₁ c₁ 0 (π c) c := by
  let E := permTwoEntryGadgetBlock half X r₀ c₀ r₁ c₁
  let X₀ := setTwoEntries X r₀ c₀ r₁ c₁ 0
  let w : Equiv.Perm (Fin 3 ⊕ ι) → R := fun σ => ∏ x, E (σ x) x
  have hbij :
      ∑ σ ∈ (univ.filter fun σ => gadgetGood r₀ c₀ r₁ c₁ σ = true).filter
          (fun σ => gadgetTag r₀ c₀ r₁ c₁ σ = ((false, false), (false, false))), w σ =
        ∑ p : Equiv.Perm (Fin 3) × Equiv.Perm ι, w (Equiv.Perm.sumCongr p.1 p.2) := by
    symm
    refine Finset.sum_bij (fun p _ => Equiv.Perm.sumCongr p.1 p.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro ⟨τ, π⟩ _
      simp [gadgetGood_eq_true_iff, gadgetTag, Equiv.Perm.sumCongr]
    · intro ⟨τ₁, π₁⟩ _ ⟨τ₂, π₂⟩ _ h
      exact Prod.ext
        (Equiv.ext fun i => by simpa using Equiv.congr_fun h (Sum.inl i))
        (Equiv.ext fun c => by simpa using Equiv.congr_fun h (Sum.inr c))
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and, gadgetGood_eq_true_iff, gadgetTag,
        Prod.mk.injEq, decide_eq_false_iff_not] at hσ
      obtain ⟨⟨hg0, hg1, hg2, hg3, hg4, hg5⟩, ⟨ht1, ht2⟩, ⟨ht3, ht4⟩⟩ := hσ
      have hL : ∀ i : Fin 3, (σ (Sum.inl i)).isLeft := by
        intro i; fin_cases i
        · exact hg0
        · exact hg1.resolve_right ht1
        · exact hg2.resolve_right ht2
      have hR : ∀ c : ι, (σ (Sum.inr c)).isRight := by
        intro c
        by_cases hc0 : c = c₀
        · subst hc0; exact hg3.resolve_right ht3
        · by_cases hc1 : c = c₁
          · subst hc1; exact hg4.resolve_right ht4
          · exact hg5 c hc0 hc1
      obtain ⟨τ, π, rfl⟩ := exists_sumCongr_of_preserves σ hL hR
      exact ⟨(τ, π), mem_univ _, rfl⟩
  rw [hbij, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun π _ => ?_
  have hw (τ : Equiv.Perm (Fin 3)) :
      w (Equiv.Perm.sumCongr τ π) =
        (∏ i : Fin 3, permGadgetU half (τ i) i) * ∏ c : ι, X₀ (π c) c := by
    simp [w, Fintype.prod_sum_type, E, permTwoEntryGadgetBlock, X₀]
  simp_rw [hw, ← Finset.sum_mul]
  congr 1
  exact permanent_permGadgetU half hhalf

private theorem gadgetFib_TFTF_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (half : R) (hhalf : 2 * half = 1) (X : Matrix ι ι R)
    {r₀ c₀ r₁ c₁ : ι} (hc : c₀ ≠ c₁) :
    ∑ σ ∈ (univ.filter fun σ => gadgetGood r₀ c₀ r₁ c₁ σ = true).filter
        (fun σ => gadgetTag r₀ c₀ r₁ c₁ σ = ((true, false), (true, false))),
      ∏ x, permTwoEntryGadgetBlock half X r₀ c₀ r₁ c₁ (σ x) x =
      ∑ π : Equiv.Perm ι,
        if π c₀ = r₀ then ∏ c ∈ univ.erase c₀, setTwoEntries X r₀ c₀ r₁ c₁ 0 (π c) c else 0 := by
  let E := permTwoEntryGadgetBlock half X r₀ c₀ r₁ c₁
  let X₀ := setTwoEntries X r₀ c₀ r₁ c₁ 0
  let w : Equiv.Perm (Fin 3 ⊕ ι) → R := fun σ => ∏ x, E (σ x) x
  let sw0 : Equiv.Perm (Fin 3 ⊕ ι) := Equiv.swap (Sum.inl 1) (Sum.inr c₀)
  let P3 : Finset (Equiv.Perm (Fin 3)) := univ.filter fun τ => τ 1 = 1
  let Pι : Finset (Equiv.Perm ι) := univ.filter fun π => π c₀ = r₀
  have hbij :
      ∑ σ ∈ (univ.filter fun σ => gadgetGood r₀ c₀ r₁ c₁ σ = true).filter
          (fun σ => gadgetTag r₀ c₀ r₁ c₁ σ = ((true, false), (true, false))), w σ =
        ∑ p ∈ P3 ×ˢ Pι, w (Equiv.Perm.sumCongr p.1 p.2 * sw0) := by
    symm
    refine Finset.sum_bij (fun p _ => Equiv.Perm.sumCongr p.1 p.2 * sw0) ?_ ?_ ?_
      (fun _ _ => rfl)
    · intro ⟨τ, π⟩ hp
      simp only [mem_product, P3, Pι, mem_filter, mem_univ, true_and] at hp
      obtain ⟨hτ1, hπ0⟩ := hp
      simp only [mem_filter, mem_univ, true_and, gadgetGood_eq_true_iff, gadgetTag,
        Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not]
      have h0 : (Equiv.Perm.sumCongr τ π * sw0) (Sum.inl 0) = Sum.inl (τ 0) := by
        simp [sw0, Equiv.swap_apply_of_ne_of_ne]
      have h1 : (Equiv.Perm.sumCongr τ π * sw0) (Sum.inl 1) = Sum.inr r₀ := by
        simp [sw0, hπ0]
      have h2 : (Equiv.Perm.sumCongr τ π * sw0) (Sum.inl 2) = Sum.inl (τ 2) := by
        simp [sw0, Equiv.swap_apply_of_ne_of_ne]
      have hc0' : (Equiv.Perm.sumCongr τ π * sw0) (Sum.inr c₀) = Sum.inl 1 := by
        simp [sw0, hτ1]
      have hc_ne : ∀ c : ι, c ≠ c₀ →
          (Equiv.Perm.sumCongr τ π * sw0) (Sum.inr c) = Sum.inr (π c) := fun c hne => by
        have hsw : sw0 (Sum.inr c) = Sum.inr c :=
          Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hne])
        simp [Equiv.Perm.mul_apply, hsw]
      refine ⟨⟨by simp [h0], Or.inr h1, Or.inl (by simp [h2]), Or.inr hc0',
        Or.inl (by simp [hc_ne c₁ hc.symm]),
        fun c h0' _ => by simp [hc_ne c h0']⟩,
        ⟨h1, by simp [h2]⟩, ⟨hc0', by simp [hc_ne c₁ hc.symm]⟩⟩
    · intro ⟨τ₁, π₁⟩ _ ⟨τ₂, π₂⟩ _ h
      have h' : Equiv.Perm.sumCongr τ₁ π₁ = Equiv.Perm.sumCongr τ₂ π₂ := mul_right_cancel h
      exact Prod.ext
        (Equiv.ext fun i => by simpa using Equiv.congr_fun h' (Sum.inl i))
        (Equiv.ext fun c => by simpa using Equiv.congr_fun h' (Sum.inr c))
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and, gadgetGood_eq_true_iff, gadgetTag,
        Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not] at hσ
      obtain ⟨⟨hg0, -, hg2, -, hg4, hg5⟩, ⟨ht1, ht2⟩, ⟨ht3, ht4⟩⟩ := hσ
      let σ' := σ * sw0
      have hL : ∀ i : Fin 3, (σ' (Sum.inl i)).isLeft := by
        intro i; fin_cases i
        · simpa [σ', sw0, Equiv.swap_apply_of_ne_of_ne] using hg0
        · simp [σ', sw0, ht3]
        · simpa [σ', sw0, Equiv.swap_apply_of_ne_of_ne] using hg2.resolve_right ht2
      have hR : ∀ c : ι, (σ' (Sum.inr c)).isRight := by
        intro c
        by_cases hc0' : c = c₀
        · subst hc0'; simp [σ', sw0, ht1]
        · have hsw : sw0 (Sum.inr c) = Sum.inr c :=
            Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hc0'])
          dsimp only [σ']
          rw [Equiv.Perm.mul_apply, hsw]
          by_cases hc1' : c = c₁
          · subst hc1'; exact hg4.resolve_right ht4
          · exact hg5 c hc0' hc1'
      obtain ⟨τ, π, hσ'⟩ := exists_sumCongr_of_preserves σ' hL hR
      have hτ1 : τ 1 = 1 := by
        have := Equiv.congr_fun hσ' (Sum.inl 1)
        simpa [σ', sw0, ht3] using this.symm
      have hπ0 : π c₀ = r₀ := by
        have := Equiv.congr_fun hσ' (Sum.inr c₀)
        simpa [σ', sw0, ht1] using this.symm
      refine ⟨(τ, π), by simp [P3, Pι, hτ1, hπ0], ?_⟩
      rw [← hσ']
      ext x; simp [σ', sw0]
  rw [hbij, Finset.sum_product_right, Finset.sum_filter]
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases hπ0 : π c₀ = r₀
  · rw [ite_eq_left_iff.2 fun h => absurd hπ0 h, ite_eq_left_iff.2 fun h => absurd hπ0 h]
    have hw (τ : Equiv.Perm (Fin 3)) (hτ1 : τ 1 = 1) :
        w (Equiv.Perm.sumCongr τ π * sw0) =
          (permGadgetU half (τ 0) 0 * permGadgetU half (τ 2) 2) *
            ∏ c ∈ univ.erase c₀, X₀ (π c) c := by
      dsimp only [w]
      rw [Fintype.prod_sum_type, Fin.prod_univ_three,
        ← Finset.mul_prod_erase univ _ (mem_univ c₀)]
      have h0 : (Equiv.Perm.sumCongr τ π * sw0) (Sum.inl 0) = Sum.inl (τ 0) := by
        simp [sw0, Equiv.swap_apply_of_ne_of_ne]
      have h1 : (Equiv.Perm.sumCongr τ π * sw0) (Sum.inl 1) = Sum.inr r₀ := by
        simp [sw0, hπ0]
      have h2 : (Equiv.Perm.sumCongr τ π * sw0) (Sum.inl 2) = Sum.inl (τ 2) := by
        simp [sw0, Equiv.swap_apply_of_ne_of_ne]
      have hc0' : (Equiv.Perm.sumCongr τ π * sw0) (Sum.inr c₀) = Sum.inl 1 := by
        simp [sw0, hτ1]
      have hrest : (∏ c ∈ univ.erase c₀,
          E ((Equiv.Perm.sumCongr τ π * sw0) (Sum.inr c)) (Sum.inr c)) =
          ∏ c ∈ univ.erase c₀, X₀ (π c) c := by
        refine Finset.prod_congr rfl fun c hc' => ?_
        have hne := ne_of_mem_erase hc'
        have hsw : sw0 (Sum.inr c) = Sum.inr c :=
          Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hne])
        simp [Equiv.Perm.mul_apply, hsw, E, permTwoEntryGadgetBlock, X₀]
      rw [h0, h1, h2, hc0', hrest]
      simp [E, permTwoEntryGadgetBlock]
    have hP3 : P3 = {1, Equiv.swap 0 2} := by
      ext τ
      simp only [P3, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · intro h1
        by_cases h0 : τ 0 = 0
        · left; ext i; fin_cases i
          · simp [h0]
          · simp [h1]
          · have h20 : τ 2 ≠ 0 := fun h => by have := τ.injective (h.trans h0.symm); simp at this
            have h21 : τ 2 ≠ 1 := fun h => by have := τ.injective (h.trans h1.symm); simp at this
            rcases h2 : τ 2 with ⟨v, hv⟩; interval_cases v <;> simp_all
        · right
          have h02 : τ 0 = 2 := by
            have h01 : τ 0 ≠ 1 := fun h => by have := τ.injective (h.trans h1.symm); simp at this
            rcases h0' : τ 0 with ⟨v, hv⟩; interval_cases v <;> simp_all
          have h20 : τ 2 = 0 := by
            have h21 : τ 2 ≠ 1 := fun h => by have := τ.injective (h.trans h1.symm); simp at this
            have h22 : τ 2 ≠ 2 := fun h => by have := τ.injective (h.trans h02.symm); simp at this
            rcases h2' : τ 2 with ⟨v, hv⟩; interval_cases v <;> simp_all
          have hsw1 : Equiv.swap (0 : Fin 3) 2 1 = 1 :=
            Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
          ext i; fin_cases i <;> simp [h02, h1, h20, hsw1]
      · rintro (rfl | rfl)
        · simp
        · exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    have hsw_ne : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 2 := by
      intro h; have := Equiv.congr_fun h 0; simp at this
    have hsumP3 : (∑ τ ∈ P3, permGadgetU half (τ 0) 0 * permGadgetU half (τ 2) 2) = 1 := by
      rw [hP3, Finset.sum_pair hsw_ne]
      simp only [Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
        permGadgetU, Matrix.of_apply]
      linear_combination hhalf
    rw [Finset.sum_congr rfl fun τ hτ => hw τ (mem_filter.1 hτ).2, ← Finset.sum_mul]
    change (∑ τ ∈ P3, permGadgetU half (τ 0) 0 * permGadgetU half (τ 2) 2) *
      ∏ c ∈ univ.erase c₀, X₀ (π c) c = _
    rw [hsumP3, one_mul]
  · rw [ite_eq_right_iff.2 fun h => absurd h hπ0, ite_eq_right_iff.2 fun h => absurd h hπ0]

private theorem gadgetFib_FTFT_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (half : R) (X : Matrix ι ι R) {r₀ c₀ r₁ c₁ : ι} (hc : c₀ ≠ c₁) :
    ∑ σ ∈ (univ.filter fun σ => gadgetGood r₀ c₀ r₁ c₁ σ = true).filter
        (fun σ => gadgetTag r₀ c₀ r₁ c₁ σ = ((false, true), (false, true))),
      ∏ x, permTwoEntryGadgetBlock half X r₀ c₀ r₁ c₁ (σ x) x =
      ∑ π : Equiv.Perm ι,
        if π c₁ = r₁ then ∏ c ∈ univ.erase c₁, setTwoEntries X r₀ c₀ r₁ c₁ 0 (π c) c else 0 := by
  let E := permTwoEntryGadgetBlock half X r₀ c₀ r₁ c₁
  let X₀ := setTwoEntries X r₀ c₀ r₁ c₁ 0
  let w : Equiv.Perm (Fin 3 ⊕ ι) → R := fun σ => ∏ x, E (σ x) x
  let sw1 : Equiv.Perm (Fin 3 ⊕ ι) := Equiv.swap (Sum.inl 2) (Sum.inr c₁)
  let P3 : Finset (Equiv.Perm (Fin 3)) := univ.filter fun τ => τ 2 = 2
  let Pι : Finset (Equiv.Perm ι) := univ.filter fun π => π c₁ = r₁
  have hbij :
      ∑ σ ∈ (univ.filter fun σ => gadgetGood r₀ c₀ r₁ c₁ σ = true).filter
          (fun σ => gadgetTag r₀ c₀ r₁ c₁ σ = ((false, true), (false, true))), w σ =
        ∑ p ∈ P3 ×ˢ Pι, w (Equiv.Perm.sumCongr p.1 p.2 * sw1) := by
    symm
    refine Finset.sum_bij (fun p _ => Equiv.Perm.sumCongr p.1 p.2 * sw1) ?_ ?_ ?_
      (fun _ _ => rfl)
    · intro ⟨τ, π⟩ hp
      simp only [mem_product, P3, Pι, mem_filter, mem_univ, true_and] at hp
      obtain ⟨hτ2, hπ1⟩ := hp
      simp only [mem_filter, mem_univ, true_and, gadgetGood_eq_true_iff, gadgetTag,
        Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not]
      have h0 : (Equiv.Perm.sumCongr τ π * sw1) (Sum.inl 0) = Sum.inl (τ 0) := by
        simp [sw1, Equiv.swap_apply_of_ne_of_ne]
      have h1 : (Equiv.Perm.sumCongr τ π * sw1) (Sum.inl 1) = Sum.inl (τ 1) := by
        simp [sw1, Equiv.swap_apply_of_ne_of_ne]
      have h2 : (Equiv.Perm.sumCongr τ π * sw1) (Sum.inl 2) = Sum.inr r₁ := by
        simp [sw1, hπ1]
      have hc1' : (Equiv.Perm.sumCongr τ π * sw1) (Sum.inr c₁) = Sum.inl 2 := by
        simp [sw1, hτ2]
      have hc_ne : ∀ c : ι, c ≠ c₁ →
          (Equiv.Perm.sumCongr τ π * sw1) (Sum.inr c) = Sum.inr (π c) := fun c hne => by
        have hsw : sw1 (Sum.inr c) = Sum.inr c :=
          Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hne])
        simp [Equiv.Perm.mul_apply, hsw]
      refine ⟨⟨by simp [h0], Or.inl (by simp [h1]), Or.inr h2,
        Or.inl (by simp [hc_ne c₀ hc]), Or.inr hc1',
        fun c _ h1' => by simp [hc_ne c h1']⟩,
        ⟨by simp [h1], h2⟩, ⟨by simp [hc_ne c₀ hc], hc1'⟩⟩
    · intro ⟨τ₁, π₁⟩ _ ⟨τ₂, π₂⟩ _ h
      have h' : Equiv.Perm.sumCongr τ₁ π₁ = Equiv.Perm.sumCongr τ₂ π₂ := mul_right_cancel h
      exact Prod.ext
        (Equiv.ext fun i => by simpa using Equiv.congr_fun h' (Sum.inl i))
        (Equiv.ext fun c => by simpa using Equiv.congr_fun h' (Sum.inr c))
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and, gadgetGood_eq_true_iff, gadgetTag,
        Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not] at hσ
      obtain ⟨⟨hg0, hg1, -, hg3, -, hg5⟩, ⟨ht1, ht2⟩, ⟨ht3, ht4⟩⟩ := hσ
      let σ' := σ * sw1
      have hL : ∀ i : Fin 3, (σ' (Sum.inl i)).isLeft := by
        intro i; fin_cases i
        · simpa [σ', sw1, Equiv.swap_apply_of_ne_of_ne] using hg0
        · simpa [σ', sw1, Equiv.swap_apply_of_ne_of_ne] using hg1.resolve_right ht1
        · simp [σ', sw1, ht4]
      have hR : ∀ c : ι, (σ' (Sum.inr c)).isRight := by
        intro c
        by_cases hc1' : c = c₁
        · subst hc1'; simp [σ', sw1, ht2]
        · have hsw : sw1 (Sum.inr c) = Sum.inr c :=
            Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hc1'])
          dsimp only [σ']
          rw [Equiv.Perm.mul_apply, hsw]
          by_cases hc0' : c = c₀
          · subst hc0'; exact hg3.resolve_right ht3
          · exact hg5 c hc0' hc1'
      obtain ⟨τ, π, hσ'⟩ := exists_sumCongr_of_preserves σ' hL hR
      have hτ2 : τ 2 = 2 := by
        have := Equiv.congr_fun hσ' (Sum.inl 2)
        simpa [σ', sw1, ht4] using this.symm
      have hπ1 : π c₁ = r₁ := by
        have := Equiv.congr_fun hσ' (Sum.inr c₁)
        simpa [σ', sw1, ht2] using this.symm
      refine ⟨(τ, π), by simp [P3, Pι, hτ2, hπ1], ?_⟩
      rw [← hσ']
      ext x; simp [σ', sw1]
  rw [hbij, Finset.sum_product_right, Finset.sum_filter]
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases hπ1 : π c₁ = r₁
  · rw [ite_eq_left_iff.2 fun h => absurd hπ1 h, ite_eq_left_iff.2 fun h => absurd hπ1 h]
    have hw (τ : Equiv.Perm (Fin 3)) (hτ2 : τ 2 = 2) :
        w (Equiv.Perm.sumCongr τ π * sw1) =
          (permGadgetU half (τ 0) 0 * permGadgetU half (τ 1) 1) *
            ∏ c ∈ univ.erase c₁, X₀ (π c) c := by
      dsimp only [w]
      rw [Fintype.prod_sum_type, Fin.prod_univ_three,
        ← Finset.mul_prod_erase univ _ (mem_univ c₁)]
      have h0 : (Equiv.Perm.sumCongr τ π * sw1) (Sum.inl 0) = Sum.inl (τ 0) := by
        simp [sw1, Equiv.swap_apply_of_ne_of_ne]
      have h1 : (Equiv.Perm.sumCongr τ π * sw1) (Sum.inl 1) = Sum.inl (τ 1) := by
        simp [sw1, Equiv.swap_apply_of_ne_of_ne]
      have h2 : (Equiv.Perm.sumCongr τ π * sw1) (Sum.inl 2) = Sum.inr r₁ := by
        simp [sw1, hπ1]
      have hc1' : (Equiv.Perm.sumCongr τ π * sw1) (Sum.inr c₁) = Sum.inl 2 := by
        simp [sw1, hτ2]
      have hrest : (∏ c ∈ univ.erase c₁,
          E ((Equiv.Perm.sumCongr τ π * sw1) (Sum.inr c)) (Sum.inr c)) =
          ∏ c ∈ univ.erase c₁, X₀ (π c) c := by
        refine Finset.prod_congr rfl fun c hc' => ?_
        have hne := ne_of_mem_erase hc'
        have hsw : sw1 (Sum.inr c) = Sum.inr c :=
          Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hne])
        simp [Equiv.Perm.mul_apply, hsw, E, permTwoEntryGadgetBlock, X₀]
      rw [h0, h1, h2, hc1', hrest]
      simp [E, permTwoEntryGadgetBlock]
    have hP3 : P3 = {1, Equiv.swap 0 1} := by
      ext τ
      simp only [P3, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · intro h2
        by_cases h0 : τ 0 = 0
        · left; ext i; fin_cases i
          · simp [h0]
          · have h10 : τ 1 ≠ 0 := fun h => by have := τ.injective (h.trans h0.symm); simp at this
            have h12 : τ 1 ≠ 2 := fun h => by have := τ.injective (h.trans h2.symm); simp at this
            rcases h1 : τ 1 with ⟨v, hv⟩; interval_cases v <;> simp_all
          · simp [h2]
        · right
          have h01 : τ 0 = 1 := by
            have h02 : τ 0 ≠ 2 := fun h => by have := τ.injective (h.trans h2.symm); simp at this
            rcases h0' : τ 0 with ⟨v, hv⟩; interval_cases v <;> simp_all
          have h10 : τ 1 = 0 := by
            have h11 : τ 1 ≠ 1 := fun h => by have := τ.injective (h.trans h01.symm); simp at this
            have h12 : τ 1 ≠ 2 := fun h => by have := τ.injective (h.trans h2.symm); simp at this
            rcases h1' : τ 1 with ⟨v, hv⟩; interval_cases v <;> simp_all
          have hsw2 : Equiv.swap (0 : Fin 3) 1 2 = 2 :=
            Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
          ext i; fin_cases i <;> simp [h01, h10, h2, hsw2]
      · rintro (rfl | rfl)
        · simp
        · exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    have hsw_ne : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 := by
      intro h; have := Equiv.congr_fun h 0; simp at this
    have hsumP3 : (∑ τ ∈ P3, permGadgetU half (τ 0) 0 * permGadgetU half (τ 1) 1) = 1 := by
      rw [hP3, Finset.sum_pair hsw_ne]
      simp [permGadgetU]
    rw [Finset.sum_congr rfl fun τ hτ => hw τ (mem_filter.1 hτ).2, ← Finset.sum_mul]
    change (∑ τ ∈ P3, permGadgetU half (τ 0) 0 * permGadgetU half (τ 1) 1) *
      ∏ c ∈ univ.erase c₁, X₀ (π c) c = _
    rw [hsumP3, one_mul]
  · rw [ite_eq_right_iff.2 fun h => absurd h hπ1, ite_eq_right_iff.2 fun h => absurd h hπ1]

private theorem gadgetFib_TTTT_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (half : R) (X : Matrix ι ι R) {r₀ c₀ r₁ c₁ : ι} (hc : c₀ ≠ c₁) :
    ∑ σ ∈ (univ.filter fun σ => gadgetGood r₀ c₀ r₁ c₁ σ = true).filter
        (fun σ => gadgetTag r₀ c₀ r₁ c₁ σ = ((true, true), (true, true))),
      ∏ x, permTwoEntryGadgetBlock half X r₀ c₀ r₁ c₁ (σ x) x =
      ∑ π : Equiv.Perm ι,
        if π c₀ = r₀ ∧ π c₁ = r₁ then
          ∏ c ∈ (univ.erase c₀).erase c₁, setTwoEntries X r₀ c₀ r₁ c₁ 0 (π c) c
        else 0 := by
  let E := permTwoEntryGadgetBlock half X r₀ c₀ r₁ c₁
  let X₀ := setTwoEntries X r₀ c₀ r₁ c₁ 0
  let w : Equiv.Perm (Fin 3 ⊕ ι) → R := fun σ => ∏ x, E (σ x) x
  let sw01 : Equiv.Perm (Fin 3 ⊕ ι) :=
    Equiv.swap (Sum.inl 1) (Sum.inr c₀) * Equiv.swap (Sum.inl 2) (Sum.inr c₁)
  have hsw01_0 : sw01 (Sum.inl 0) = Sum.inl 0 := by
    simp [sw01, Equiv.swap_apply_of_ne_of_ne]
  have hsw01_1 : sw01 (Sum.inl 1) = Sum.inr c₀ := by
    simp [sw01, Equiv.swap_apply_of_ne_of_ne]
  have hsw01_2 : sw01 (Sum.inl 2) = Sum.inr c₁ := by
    have h1 : Equiv.swap (Sum.inl (2 : Fin 3)) (Sum.inr c₁) (Sum.inl 2) = Sum.inr c₁ :=
      Equiv.swap_apply_left _ _
    have h2 : Equiv.swap (Sum.inl (1 : Fin 3)) (Sum.inr c₀) (Sum.inr c₁) = Sum.inr c₁ :=
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hc.symm])
    simp [sw01, h1, h2]
  have hsw01_c0 : sw01 (Sum.inr c₀) = Sum.inl 1 := by
    have h1 : Equiv.swap (Sum.inl (2 : Fin 3)) (Sum.inr c₁) (Sum.inr c₀) = Sum.inr c₀ :=
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hc])
    have h2 : Equiv.swap (Sum.inl (1 : Fin 3)) (Sum.inr c₀) (Sum.inr c₀) = Sum.inl 1 :=
      Equiv.swap_apply_right _ _
    simp [sw01, h1, h2]
  have hsw01_c1 : sw01 (Sum.inr c₁) = Sum.inl 2 := by
    simp [sw01, Equiv.swap_apply_of_ne_of_ne]
  have hsw01_other : ∀ c : ι, c ≠ c₀ → c ≠ c₁ → sw01 (Sum.inr c) = Sum.inr c := fun c h0 h1 => by
    have ha : Equiv.swap (Sum.inl (2 : Fin 3)) (Sum.inr c₁) (Sum.inr c) = Sum.inr c :=
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [h1])
    have hb : Equiv.swap (Sum.inl (1 : Fin 3)) (Sum.inr c₀) (Sum.inr c) = Sum.inr c :=
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [h0])
    simp [sw01, ha, hb]
  have hsw01_sq : sw01 * sw01 = 1 := by
    ext x
    rcases x with i | c
    · fin_cases i
      · simp [hsw01_0]
      · simp [hsw01_1, hsw01_c0]
      · simp [hsw01_2, hsw01_c1]
    · by_cases h0 : c = c₀
      · subst h0; simp [hsw01_c0, hsw01_1]
      · by_cases h1 : c = c₁
        · subst h1; simp [hsw01_c1, hsw01_2]
        · simp [hsw01_other c h0 h1]
  let Pι : Finset (Equiv.Perm ι) := univ.filter fun π => π c₀ = r₀ ∧ π c₁ = r₁
  have hbij :
      ∑ σ ∈ (univ.filter fun σ => gadgetGood r₀ c₀ r₁ c₁ σ = true).filter
          (fun σ => gadgetTag r₀ c₀ r₁ c₁ σ = ((true, true), (true, true))), w σ =
        ∑ π ∈ Pι, w (Equiv.Perm.sumCongr 1 π * sw01) := by
    symm
    refine Finset.sum_bij (fun π _ => Equiv.Perm.sumCongr 1 π * sw01) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro π hπ
      simp only [Pι, mem_filter, mem_univ, true_and] at hπ
      simp only [mem_filter, mem_univ, true_and, gadgetGood_eq_true_iff, gadgetTag,
        Prod.mk.injEq, decide_eq_true_eq]
      refine ⟨⟨by simp [hsw01_0], Or.inr (by simp [hsw01_1, hπ.1]),
        Or.inr (by simp [hsw01_2, hπ.2]), Or.inr (by simp [hsw01_c0]),
        Or.inr (by simp [hsw01_c1]),
        fun c h0 h1 => by simp [hsw01_other c h0 h1]⟩,
        ⟨by simp [hsw01_1, hπ.1], by simp [hsw01_2, hπ.2]⟩,
        ⟨by simp [hsw01_c0], by simp [hsw01_c1]⟩⟩
    · intro π₁ _ π₂ _ h
      have h' : Equiv.Perm.sumCongr (1 : Equiv.Perm (Fin 3)) π₁ =
          Equiv.Perm.sumCongr 1 π₂ := mul_right_cancel h
      exact Equiv.ext fun c => by simpa using Equiv.congr_fun h' (Sum.inr c)
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and, gadgetGood_eq_true_iff, gadgetTag,
        Prod.mk.injEq, decide_eq_true_eq] at hσ
      obtain ⟨⟨hg0, -, -, -, -, hg5⟩, ⟨ht1, ht2⟩, ⟨ht3, ht4⟩⟩ := hσ
      let σ' := σ * sw01
      have hL : ∀ i : Fin 3, (σ' (Sum.inl i)).isLeft := by
        intro i; fin_cases i
        · simpa [σ', hsw01_0] using hg0
        · simp [σ', hsw01_1, ht3]
        · simp [σ', hsw01_2, ht4]
      have hR : ∀ c : ι, (σ' (Sum.inr c)).isRight := by
        intro c
        by_cases h0 : c = c₀
        · subst h0; simp [σ', hsw01_c0, ht1]
        · by_cases h1 : c = c₁
          · subst h1; simp [σ', hsw01_c1, ht2]
          · simpa [σ', hsw01_other c h0 h1] using hg5 c h0 h1
      obtain ⟨τ, π, hσ'⟩ := exists_sumCongr_of_preserves σ' hL hR
      have hτ1 : τ 1 = 1 := by
        have := Equiv.congr_fun hσ' (Sum.inl 1)
        simpa [σ', hsw01_1, ht3] using this.symm
      have hτ2 : τ 2 = 2 := by
        have := Equiv.congr_fun hσ' (Sum.inl 2)
        simpa [σ', hsw01_2, ht4] using this.symm
      have hτ_eq : τ = 1 := by
        ext i; fin_cases i
        · have h01 : τ 0 ≠ 1 := fun h => by have := τ.injective (h.trans hτ1.symm); simp at this
          have h02 : τ 0 ≠ 2 := fun h => by have := τ.injective (h.trans hτ2.symm); simp at this
          rcases h0 : τ 0 with ⟨v, hv⟩; interval_cases v <;> simp_all
        · simp [hτ1]
        · simp [hτ2]
      subst hτ_eq
      have hπ0 : π c₀ = r₀ := by
        have := Equiv.congr_fun hσ' (Sum.inr c₀)
        simpa [σ', hsw01_c0, ht1] using this.symm
      have hπ1 : π c₁ = r₁ := by
        have := Equiv.congr_fun hσ' (Sum.inr c₁)
        simpa [σ', hsw01_c1, ht2] using this.symm
      refine ⟨π, by simp [Pι, hπ0, hπ1], ?_⟩
      rw [← hσ', mul_assoc, hsw01_sq, mul_one]
  rw [hbij, Finset.sum_filter]
  refine Finset.sum_congr rfl fun π _ => ?_
  split_ifs with hπ
  · dsimp only [w]
    rw [Fintype.prod_sum_type, Fin.prod_univ_three,
      ← Finset.mul_prod_erase univ _ (mem_univ c₀),
      ← Finset.mul_prod_erase _ _ (mem_erase.2 ⟨hc.symm, mem_univ c₁⟩)]
    have hrest : (∏ c ∈ (univ.erase c₀).erase c₁,
        E ((Equiv.Perm.sumCongr (1 : Equiv.Perm (Fin 3)) π * sw01) (Sum.inr c)) (Sum.inr c)) =
        ∏ c ∈ (univ.erase c₀).erase c₁, X₀ (π c) c := by
      refine Finset.prod_congr rfl fun c hc' => ?_
      have hc1' := ne_of_mem_erase hc'
      have hc0' := ne_of_mem_erase (mem_erase.1 hc').2
      rw [Equiv.Perm.mul_apply, hsw01_other c hc0' hc1']
      simp [E, permTwoEntryGadgetBlock, X₀]
    rw [hrest]
    simp [hsw01_0, hsw01_1, hsw01_2, hsw01_c0, hsw01_c1, hπ.1, hπ.2,
      E, permTwoEntryGadgetBlock, permGadgetU, X₀]
  · rfl

/-- Permanent two-entry gadget identity: over any commutative ring `R` with `2 * half = 1`, for
any `c₀ ≠ c₁` (and arbitrary `r₀, r₁`),
`perm(permTwoEntryGadgetBlock half X r₀ c₀ r₁ c₁) = perm(X[0, 0]) + perm(X[1, 1])`. -/
theorem permanent_permTwoEntryGadgetBlock {ι : Type*} [Fintype ι] [DecidableEq ι]
    (half : R) (hhalf : 2 * half = 1) (X : Matrix ι ι R)
    {r₀ c₀ r₁ c₁ : ι} (hc : c₀ ≠ c₁) :
    (permTwoEntryGadgetBlock half X r₀ c₀ r₁ c₁).permanent =
      (setTwoEntries X r₀ c₀ r₁ c₁ 0).permanent +
      (setTwoEntries X r₀ c₀ r₁ c₁ 1).permanent := by
  let E := permTwoEntryGadgetBlock half X r₀ c₀ r₁ c₁
  let X₀ := setTwoEntries X r₀ c₀ r₁ c₁ 0
  let X₁ := setTwoEntries X r₀ c₀ r₁ c₁ 1
  let w : Equiv.Perm (Fin 3 ⊕ ι) → R := fun σ => ∏ x, E (σ x) x
  change ∑ σ : Equiv.Perm (Fin 3 ⊕ ι), w σ = X₀.permanent + X₁.permanent
  have hbad : ∀ σ : Equiv.Perm (Fin 3 ⊕ ι), gadgetGood r₀ c₀ r₁ c₁ σ ≠ true → w σ = 0 := by
    intro σ hng
    rw [ne_eq, gadgetGood_eq_true_iff] at hng
    by_cases h0 : (σ (Sum.inl 0)).isLeft
    · by_cases h1 : (σ (Sum.inl 1)).isLeft ∨ σ (Sum.inl 1) = Sum.inr r₀
      · by_cases h2 : (σ (Sum.inl 2)).isLeft ∨ σ (Sum.inl 2) = Sum.inr r₁
        · by_cases h3 : (σ (Sum.inr c₀)).isRight ∨ σ (Sum.inr c₀) = Sum.inl 1
          · by_cases h4 : (σ (Sum.inr c₁)).isRight ∨ σ (Sum.inr c₁) = Sum.inl 2
            · have h5 : ¬∀ c : ι, c ≠ c₀ → c ≠ c₁ → (σ (Sum.inr c)).isRight := fun h =>
                hng ⟨h0, h1, h2, h3, h4, h⟩
              push Not at h5
              obtain ⟨c, hc0, hc1, hleft⟩ := h5
              rcases hσc : σ (Sum.inr c) with i | r
              · refine Finset.prod_eq_zero (mem_univ (Sum.inr c)) ?_
                simp [E, permTwoEntryGadgetBlock, hσc, hc0, hc1]
              · simp [hσc] at hleft
            · rcases hσ : σ (Sum.inr c₁) with i | r
              · have hi2 : i ≠ 2 := fun h => h4 (Or.inr (hσ.trans (congrArg Sum.inl h)))
                refine Finset.prod_eq_zero (mem_univ (Sum.inr c₁)) ?_
                simp [E, permTwoEntryGadgetBlock, hσ, hi2, hc.symm]
              · exact absurd (Or.inl (by simp [hσ])) h4
          · rcases hσ : σ (Sum.inr c₀) with i | r
            · have hi1 : i ≠ 1 := fun h => h3 (Or.inr (hσ.trans (congrArg Sum.inl h)))
              refine Finset.prod_eq_zero (mem_univ (Sum.inr c₀)) ?_
              simp [E, permTwoEntryGadgetBlock, hσ, hi1, hc]
            · exact absurd (Or.inl (by simp [hσ])) h3
        · rcases hσ : σ (Sum.inl 2) with i | r
          · exact absurd (Or.inl (by simp [hσ])) h2
          · have hr1 : r ≠ r₁ := fun h => h2 (Or.inr (hσ.trans (congrArg Sum.inr h)))
            refine Finset.prod_eq_zero (mem_univ (Sum.inl 2)) ?_
            simp [E, permTwoEntryGadgetBlock, hσ, hr1]
      · rcases hσ : σ (Sum.inl 1) with i | r
        · exact absurd (Or.inl (by simp [hσ])) h1
        · have hr0 : r ≠ r₀ := fun h => h1 (Or.inr (hσ.trans (congrArg Sum.inr h)))
          refine Finset.prod_eq_zero (mem_univ (Sum.inl 1)) ?_
          simp [E, permTwoEntryGadgetBlock, hσ, hr0]
    · rcases hσ : σ (Sum.inl 0) with i | r
      · simp [hσ] at h0
      · refine Finset.prod_eq_zero (mem_univ (Sum.inl 0)) ?_
        simp [E, permTwoEntryGadgetBlock, hσ]
  have hbal : ∀ σ : Equiv.Perm (Fin 3 ⊕ ι), gadgetGood r₀ c₀ r₁ c₁ σ = true →
      (if σ (Sum.inl 1) = Sum.inr r₀ then (1 : ℕ) else 0) +
        (if σ (Sum.inl 2) = Sum.inr r₁ then 1 else 0) =
      (if σ (Sum.inr c₀) = Sum.inl 1 then 1 else 0) +
        (if σ (Sum.inr c₁) = Sum.inl 2 then 1 else 0) := by
    intro σ hgood
    obtain ⟨hg0, hg1, hg2, hg3, hg4, hg5⟩ := (gadgetGood_eq_true_iff r₀ c₀ r₁ c₁ σ).1 hgood
    have hcard_eq :
        (univ.filter fun x : Fin 3 ⊕ ι => x.isLeft).card =
        (univ.filter fun x : Fin 3 ⊕ ι => (σ x).isLeft).card := by
      refine Finset.card_bij (fun x _ => σ.symm x) ?_ ?_ ?_
      · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢; simpa using hx
      · intro a _ b _ h; exact σ.symm.injective h
      · intro b hb; exact ⟨σ b, by simp only [mem_filter, mem_univ, true_and] at hb ⊢; exact hb,
          σ.symm_apply_apply b⟩
    have hsplit1 :
        (univ.filter fun x : Fin 3 ⊕ ι => x.isLeft).card =
        (univ.filter fun x : Fin 3 ⊕ ι => x.isLeft ∧ (σ x).isLeft).card +
        (univ.filter fun x : Fin 3 ⊕ ι => x.isLeft ∧ ¬(σ x).isLeft).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
      · rw [Finset.disjoint_filter]; intro x _ h1 h2; exact h2.2 h1.2
    have hsplit2 :
        (univ.filter fun x : Fin 3 ⊕ ι => (σ x).isLeft).card =
        (univ.filter fun x : Fin 3 ⊕ ι => x.isLeft ∧ (σ x).isLeft).card +
        (univ.filter fun x : Fin 3 ⊕ ι => ¬x.isLeft ∧ (σ x).isLeft).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
      · rw [Finset.disjoint_filter]; intro x _ h1 h2; exact h2.1 h1.1
    have hlr : (univ.filter fun x : Fin 3 ⊕ ι => x.isLeft ∧ ¬(σ x).isLeft).card =
        (univ.filter fun x : Fin 3 ⊕ ι => ¬x.isLeft ∧ (σ x).isLeft).card := by omega
    have hL : (univ.filter fun x : Fin 3 ⊕ ι => x.isLeft ∧ ¬(σ x).isLeft).card =
        (if σ (Sum.inl 1) = Sum.inr r₀ then 1 else 0) +
        (if σ (Sum.inl 2) = Sum.inr r₁ then 1 else 0) := by
      have hset : (univ.filter fun x : Fin 3 ⊕ ι => x.isLeft ∧ ¬(σ x).isLeft) =
          ({Sum.inl 1, Sum.inl 2} : Finset (Fin 3 ⊕ ι)).filter (fun x => ¬(σ x).isLeft) := by
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hxL, hσR⟩
          rcases x with i | c
          · fin_cases i
            · exact absurd hg0 hσR
            · exact ⟨Or.inl rfl, hσR⟩
            · exact ⟨Or.inr rfl, hσR⟩
          · simp at hxL
        · rintro ⟨rfl | rfl, hσR⟩ <;> exact ⟨by simp, hσR⟩
      rw [hset, Finset.filter_insert, Finset.filter_singleton]
      have h1_iff : ¬(σ (Sum.inl 1)).isLeft ↔ σ (Sum.inl 1) = Sum.inr r₀ :=
        ⟨fun h => hg1.resolve_left h, fun h => by simp [h]⟩
      have h2_iff : ¬(σ (Sum.inl 2)).isLeft ↔ σ (Sum.inl 2) = Sum.inr r₁ :=
        ⟨fun h => hg2.resolve_left h, fun h => by simp [h]⟩
      have hne12 : (Sum.inl (1 : Fin 3) : Fin 3 ⊕ ι) ≠ Sum.inl 2 := by simp
      simp only [h1_iff, h2_iff]
      split_ifs <;> simp [hne12]
    have hR : (univ.filter fun x : Fin 3 ⊕ ι => ¬x.isLeft ∧ (σ x).isLeft).card =
        (if σ (Sum.inr c₀) = Sum.inl 1 then 1 else 0) +
        (if σ (Sum.inr c₁) = Sum.inl 2 then 1 else 0) := by
      have hset : (univ.filter fun x : Fin 3 ⊕ ι => ¬x.isLeft ∧ (σ x).isLeft) =
          ({Sum.inr c₀, Sum.inr c₁} : Finset (Fin 3 ⊕ ι)).filter (fun x => (σ x).isLeft) := by
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hxR, hσL⟩
          rcases x with i | c
          · simp at hxR
          · by_cases hc0' : c = c₀
            · exact ⟨Or.inl (congrArg Sum.inr hc0'), hσL⟩
            · by_cases hc1' : c = c₁
              · exact ⟨Or.inr (congrArg Sum.inr hc1'), hσL⟩
              · have := hg5 c hc0' hc1'
                rcases hσc : σ (Sum.inr c) with i | r <;> simp [hσc] at hσL this
        · rintro ⟨rfl | rfl, hσL⟩ <;> exact ⟨by simp, hσL⟩
      rw [hset, Finset.filter_insert, Finset.filter_singleton]
      have hc0_iff : (σ (Sum.inr c₀)).isLeft ↔ σ (Sum.inr c₀) = Sum.inl 1 :=
        ⟨fun h => hg3.resolve_left (by rcases hσ : σ (Sum.inr c₀) with i | r <;> simp [hσ] at h ⊢),
         fun h => by simp [h]⟩
      have hc1_iff : (σ (Sum.inr c₁)).isLeft ↔ σ (Sum.inr c₁) = Sum.inl 2 :=
        ⟨fun h => hg4.resolve_left (by rcases hσ : σ (Sum.inr c₁) with i | r <;> simp [hσ] at h ⊢),
         fun h => by simp [h]⟩
      have hnec : (Sum.inr c₀ : Fin 3 ⊕ ι) ≠ Sum.inr c₁ := fun h => hc (Sum.inr.inj h)
      simp only [hc0_iff, hc1_iff]
      split_ifs <;> simp [hnec]
    omega
  let G := univ.filter fun σ => gadgetGood r₀ c₀ r₁ c₁ σ = true
  let fib (t : (Bool × Bool) × (Bool × Bool)) := G.filter fun σ => gadgetTag r₀ c₀ r₁ c₁ σ = t
  have hfilt : ∑ σ : Equiv.Perm (Fin 3 ⊕ ι), w σ = ∑ σ ∈ G, w σ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs with h
    · rfl
    · exact hbad σ h
  have hempty : ∀ t : (Bool × Bool) × (Bool × Bool),
      t ≠ ((false, false), (false, false)) → t ≠ ((true, false), (true, false)) →
      t ≠ ((false, true), (false, true)) → t ≠ ((true, true), (true, true)) →
      t ≠ ((true, false), (false, true)) → t ≠ ((false, true), (true, false)) →
      fib t = ∅ := by
    intro ⟨⟨b0, b1⟩, ⟨d0, d1⟩⟩ h1 h2 h3 h4 h5 h6
    rw [Finset.eq_empty_iff_forall_notMem]
    intro σ hσ
    have hσ1 : σ ∈ G := (Finset.mem_filter.1 hσ).1
    have hσ2 : gadgetTag r₀ c₀ r₁ c₁ σ = ((b0, b1), (d0, d1)) := (Finset.mem_filter.1 hσ).2
    have hb := hbal σ (Finset.mem_filter.1 hσ1).2
    simp only [gadgetTag] at hσ2
    cases b0 <;> cases b1 <;> cases d0 <;> cases d1 <;> simp_all
  rw [hfilt, ← Finset.sum_fiberwise G (gadgetTag r₀ c₀ r₁ c₁) w]
  have hsum16 : (∑ t : (Bool × Bool) × (Bool × Bool), ∑ σ ∈ fib t, w σ) =
      (∑ σ ∈ fib ((false, false), (false, false)), w σ) +
      (∑ σ ∈ fib ((true, false), (true, false)), w σ) +
      (∑ σ ∈ fib ((false, true), (false, true)), w σ) +
      (∑ σ ∈ fib ((true, true), (true, true)), w σ) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    have e1 := hempty ((true, true), (true, false)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have e2 := hempty ((true, true), (false, true)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have e3 := hempty ((true, true), (false, false)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have e4 := hempty ((true, false), (true, true)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have e5 := hempty ((true, false), (false, false)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have e6 := hempty ((false, true), (true, true)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have e7 := hempty ((false, true), (false, false)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have e8 := hempty ((false, false), (true, true)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have e9 := hempty ((false, false), (true, false)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have e10 := hempty ((false, false), (false, true)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have c1 : ∑ σ ∈ fib ((true, false), (false, true)), w σ = 0 :=
      gadgetFib_TF_FT_eq_zero half hhalf X
    have c2 : ∑ σ ∈ fib ((false, true), (true, false)), w σ = 0 :=
      gadgetFib_FT_TF_eq_zero half hhalf X
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, c1, c2]
    simp only [Finset.sum_empty]
    ring
  rw [hsum16, gadgetFib_FFFF_eq half hhalf X, gadgetFib_TFTF_eq half hhalf X hc,
    gadgetFib_FTFT_eq half X hc, gadgetFib_TTTT_eq half X hc]
  change _ = (∑ π : Equiv.Perm ι, ∏ c : ι, X₀ (π c) c) +
      (∑ π : Equiv.Perm ι, ∏ c : ι, X₁ (π c) c)
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun π _ => ?_
  dsimp only [X₀, X₁]
  by_cases h0 : π c₀ = r₀ <;> by_cases h1 : π c₁ = r₁
  · have hX0_zero : ∏ c : ι, setTwoEntries X r₀ c₀ r₁ c₁ 0 (π c) c = 0 :=
      Finset.prod_eq_zero (mem_univ c₀) (by simp [setTwoEntries, h0])
    have hX0_er0 : ∏ c ∈ univ.erase c₀, setTwoEntries X r₀ c₀ r₁ c₁ 0 (π c) c = 0 :=
      Finset.prod_eq_zero (mem_erase.2 ⟨hc.symm, mem_univ c₁⟩) (by simp [setTwoEntries, h1])
    have hX0_er1 : ∏ c ∈ univ.erase c₁, setTwoEntries X r₀ c₀ r₁ c₁ 0 (π c) c = 0 :=
      Finset.prod_eq_zero (mem_erase.2 ⟨hc, mem_univ c₀⟩) (by simp [setTwoEntries, h0])
    have hX1_eq : ∏ c : ι, setTwoEntries X r₀ c₀ r₁ c₁ 1 (π c) c =
        ∏ c ∈ (univ.erase c₀).erase c₁, setTwoEntries X r₀ c₀ r₁ c₁ 0 (π c) c := by
      rw [← Finset.mul_prod_erase univ _ (mem_univ c₀),
        ← Finset.mul_prod_erase _ _ (mem_erase.2 ⟨hc.symm, mem_univ c₁⟩)]
      simp only [setTwoEntries, Matrix.of_apply, h0, h1, and_self, true_or, or_true,
        ↓reduceIte, one_mul]
      refine Finset.prod_congr rfl fun c hc' => ?_
      have hc1' := ne_of_mem_erase hc'
      have hc0' := ne_of_mem_erase (mem_erase.1 hc').2
      simp [hc0', hc1']
    simp [h0, h1, hX0_zero, hX0_er0, hX0_er1, hX1_eq]
  · have hX0_zero : ∏ c : ι, setTwoEntries X r₀ c₀ r₁ c₁ 0 (π c) c = 0 :=
      Finset.prod_eq_zero (mem_univ c₀) (by simp [setTwoEntries, h0])
    have hX1_eq : ∏ c : ι, setTwoEntries X r₀ c₀ r₁ c₁ 1 (π c) c =
        ∏ c ∈ univ.erase c₀, setTwoEntries X r₀ c₀ r₁ c₁ 0 (π c) c := by
      rw [← Finset.mul_prod_erase univ _ (mem_univ c₀)]
      simp only [setTwoEntries, Matrix.of_apply, h0, and_self, true_or, ↓reduceIte, one_mul]
      refine Finset.prod_congr rfl fun c hc' => ?_
      have hc0' := ne_of_mem_erase hc'
      by_cases hc1' : c = c₁
      · subst hc1'; simp [hc0', h1]
      · simp [hc0', hc1']
    simp [h0, h1, hX0_zero, hX1_eq]
  · have hX0_zero : ∏ c : ι, setTwoEntries X r₀ c₀ r₁ c₁ 0 (π c) c = 0 :=
      Finset.prod_eq_zero (mem_univ c₁) (by simp [setTwoEntries, h1])
    have hX1_eq : ∏ c : ι, setTwoEntries X r₀ c₀ r₁ c₁ 1 (π c) c =
        ∏ c ∈ univ.erase c₁, setTwoEntries X r₀ c₀ r₁ c₁ 0 (π c) c := by
      rw [← Finset.mul_prod_erase univ _ (mem_univ c₁)]
      simp only [setTwoEntries, Matrix.of_apply, h1, and_self, or_true, ↓reduceIte, one_mul]
      refine Finset.prod_congr rfl fun c hc' => ?_
      have hc1' := ne_of_mem_erase hc'
      by_cases hc0' : c = c₀
      · subst hc0'; simp [hc1', h0]
      · simp [hc0', hc1']
    simp [h0, h1, hX0_zero, hX1_eq]
  · have hX1_eq : ∏ c : ι, setTwoEntries X r₀ c₀ r₁ c₁ 1 (π c) c =
        ∏ c : ι, setTwoEntries X r₀ c₀ r₁ c₁ 0 (π c) c := by
      refine Finset.prod_congr rfl fun c _ => ?_
      by_cases hc0' : c = c₀
      · subst hc0'; simp [setTwoEntries, h0, hc]
      · by_cases hc1' : c = c₁
        · subst hc1'; simp [setTwoEntries, h1, hc.symm]
        · simp [setTwoEntries, hc0', hc1']
    simp only [h0, h1, and_self, ↓reduceIte, add_zero, hX1_eq]
    ring

end PermGadget

end Cslib.Circuits.Arithmetic
