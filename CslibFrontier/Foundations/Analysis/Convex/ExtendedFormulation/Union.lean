module

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disjunctive Programming Union Bound for Extension Complexity

This module proves Balas's disjunctive programming upper bound on the extension complexity of
the convex hull of a finite union of bounded polytopes:

* For bounded nontrivial sets `P a ⊆ ℝ^ι`,
  `extensionComplexity (convexHull ℝ (⋃ a, P a)) ≤ ∑ a, extensionComplexity (P a)`.
* Allowing singleton bounded sets as well,
  `extensionComplexity (convexHull ℝ (⋃ a, P a)) ≤ ∑ a, max (extensionComplexity (P a)) 1`.

## Main results

* `CslibFrontier.extensionComplexity_convexHull_iUnion_le`: union bound for finitely many
  bounded nontrivial sets.
* `CslibFrontier.extensionComplexity_convexHull_iUnion_le_sum_max_one`: union bound for
  finitely many bounded nonempty sets.
-/

public section

namespace CslibFrontier

open Finset Matrix

variable {ι α : Type*} [Fintype ι] [Fintype α]

/-- An extended formulation of a bounded set has trivial recession projection. -/
private theorem recession_eq_zero_of_bounded {σ κ τ : Type*} [Fintype κ]
    {P : Set (ι → ℝ)} {E : Matrix σ ι ℝ} {F : Matrix σ κ ℝ} {g : σ → ℝ}
    {E' : Matrix τ ι ℝ} {F' : Matrix τ κ ℝ} {g' : τ → ℝ}
    (hEF : IsExtendedFormulation P E F g E' F' g')
    (hne : P.Nonempty) (hbdd : ∃ B : ℝ, ∀ x ∈ P, ∀ j : ι, |x j| ≤ B)
    {x : ι → ℝ} {y : κ → ℝ} (h1 : E *ᵥ x + F *ᵥ y ≤ 0) (h2 : E' *ᵥ x + F' *ᵥ y = 0) :
    x = 0 := by
  rcases hne with ⟨x₀, hx₀⟩
  rcases (hEF x₀).mp hx₀ with ⟨y₀, hy₀1, hy₀2⟩
  rcases hbdd with ⟨B, hB⟩
  ext j
  by_contra hne0
  have habs : 0 < |x j| := abs_pos.mpr hne0
  let B' : ℝ := max B 0
  have hB' : ∀ z ∈ P, |z j| ≤ B' := fun z hz ↦ (hB z hz j).trans (le_max_left _ _)
  let t : ℝ := (B' + 1 + |x₀ j|) / |x j|
  have ht0 : 0 ≤ t := by
    have : 0 ≤ B' := le_max_right _ _
    positivity
  have hmem : x₀ + t • x ∈ P := by
    refine (hEF (x₀ + t • x)).mpr ⟨y₀ + t • y, ?_, ?_⟩
    · intro i
      have hi1 := hy₀1 i
      have hi2 := h1 i
      simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hi1 hi2 ⊢
      nlinarith
    · ext i
      have hi1 := congrFun hy₀2 i
      have hi2 := congrFun h2 i
      simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hi1 hi2 ⊢
      nlinarith
  have hbound := hB' (x₀ + t • x) hmem
  have hlow : B' + 1 ≤ |(x₀ + t • x) j| := by
    have htri : |t * x j| - |x₀ j| ≤ |x₀ j + t * x j| := by
      have := abs_sub_abs_le_abs_sub (t * x j) (-x₀ j)
      simpa [sub_neg_eq_add, add_comm, abs_neg] using this
    have htx : |t * x j| = B' + 1 + |x₀ j| := by
      rw [abs_mul, abs_of_nonneg ht0]
      dsimp only [t]
      field_simp [habs.ne']
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  linarith

/-- For a nontrivial bounded set `P` with an extended formulation, any homogenized feasible triple
`(x, y, lam)` satisfies `0 ≤ lam`. -/
private theorem lam_nonneg_of_homog_of_nontrivial {σ κ τ : Type*}
    [Finite σ] [Fintype κ] [Finite τ]
    {P : Set (ι → ℝ)} {E : Matrix σ ι ℝ} {F : Matrix σ κ ℝ} {g : σ → ℝ}
    {E' : Matrix τ ι ℝ} {F' : Matrix τ κ ℝ} {g' : τ → ℝ}
    (hEF : IsExtendedFormulation P E F g E' F' g')
    (hnt : P.Nontrivial) (hbdd : ∃ B : ℝ, ∀ x ∈ P, ∀ j : ι, |x j| ≤ B)
    {x : ι → ℝ} {y : κ → ℝ} {lam : ℝ}
    (h1 : E *ᵥ x + F *ᵥ y ≤ lam • g) (h2 : E' *ᵥ x + F' *ᵥ y = lam • g') :
    0 ≤ lam := by
  classical
  have := Fintype.ofFinite σ
  rcases hnt with ⟨x₁, hx₁, x₂, hx₂, hne⟩
  rcases Function.ne_iff.mp hne with ⟨j₀, hj₀⟩
  rcases hbdd with ⟨B, hB⟩
  obtain ⟨u, xA, xB, hxA, hxB, hlt⟩ :
      ∃ (u : ι → ℝ) (xA xB : ι → ℝ), xA ∈ P ∧ xB ∈ P ∧ u ⬝ᵥ xA < u ⬝ᵥ xB := by
    rcases lt_or_gt_of_ne hj₀ with hlt | hgt
    · exact ⟨Pi.single j₀ 1, x₁, x₂, hx₁, hx₂, by simpa [single_dotProduct] using hlt⟩
    · exact ⟨Pi.single j₀ 1, x₂, x₁, hx₂, hx₁, by simpa [single_dotProduct] using hgt⟩
  have hB0 : 0 ≤ B := (abs_nonneg (x₁ j₀)).trans (hB x₁ hx₁ j₀)
  obtain ⟨w, hw0, hw1⟩ := hEF.exists_nonneg_dotProduct_eq_one u
    (β := ∑ j : ι, |u j| * B) (β' := -(∑ j : ι, |u j| * B))
    (fun z hz ↦ by
      change ∑ j : ι, u j * z j ≤ ∑ j : ι, |u j| * B
      refine Finset.sum_le_sum fun j _ ↦ ?_
      calc u j * z j ≤ |u j * z j| := le_abs_self _
        _ = |u j| * |z j| := abs_mul _ _
        _ ≤ |u j| * B := mul_le_mul_of_nonneg_left (hB z hz j) (abs_nonneg _))
    (fun z hz ↦ by
      change -(∑ j : ι, |u j| * B) ≤ ∑ j : ι, u j * z j
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1 : |u j * z j| ≤ |u j| * B := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hB z hz j) (abs_nonneg _)
      linarith [(neg_abs_le (u j * z j))])
    hxA hxB hlt
  by_contra hneg
  push Not at hneg
  have hlam_ne : lam ≠ 0 := hneg.ne
  have hscaled_eq : E' *ᵥ (lam⁻¹ • x) + F' *ᵥ (lam⁻¹ • y) = g' := by
    rw [mulVec_smul, mulVec_smul, ← smul_add, h2, inv_smul_smul₀ hlam_ne]
  have hw_eq := hw1 (lam⁻¹ • x) (lam⁻¹ • y) hscaled_eq
  have hdot : w ⬝ᵥ (lam • g - (E *ᵥ x + F *ᵥ y)) = lam := by
    have hvec : lam • g - (E *ᵥ x + F *ᵥ y) =
        lam • (g - (E *ᵥ (lam⁻¹ • x) + F *ᵥ (lam⁻¹ • y))) := by
      rw [smul_sub, mulVec_smul, mulVec_smul, ← smul_add, smul_inv_smul₀ hlam_ne]
    rw [hvec, dotProduct_smul, hw_eq, smul_eq_mul, mul_one]
  have hnonneg : 0 ≤ w ⬝ᵥ (lam • g - (E *ᵥ x + F *ᵥ y)) :=
    dotProduct_nonneg_of_nonneg hw0 (sub_nonneg.mpr h1)
  linarith

/-- Disjunctive extended formulation builder given per-component formulations whose homogenized
systems enforce `0 ≤ lam`. -/
private theorem hasExtendedFormulation_convexHull_iUnion_of_homog
    (P : α → Set (ι → ℝ)) (r : α → ℕ)
    (hne : ∀ a, (P a).Nonempty)
    (hbdd : ∀ a, ∃ B : ℝ, ∀ x ∈ P a, ∀ j : ι, |x j| ≤ B)
    (hnorm : ∀ a : α, ∃ (d e : ℕ) (E : Matrix (Fin (r a)) ι ℝ)
      (F : Matrix (Fin (r a)) (Fin d) ℝ)
      (g : Fin (r a) → ℝ) (E' : Matrix (Fin e) ι ℝ) (F' : Matrix (Fin e) (Fin d) ℝ)
      (g' : Fin e → ℝ),
      IsExtendedFormulation (P a) E F g E' F' g' ∧
      ∀ x y (lam : ℝ), E *ᵥ x + F *ᵥ y ≤ lam • g → E' *ᵥ x + F' *ᵥ y = lam • g' → 0 ≤ lam) :
    HasExtendedFormulation (convexHull ℝ (⋃ a : α, P a)) (∑ a : α, r a) := by
  classical
  choose d e E F g E' F' g' hsys hlam_pos using hnorm
  let σ := Σ a : α, Fin (r a)
  let κIdx := (α × ι) ⊕ (Σ a : α, Fin (d a)) ⊕ α
  let τIdx := ι ⊕ Unit ⊕ (Σ a : α, Fin (e a))
  let E_all : Matrix σ ι ℝ := 0
  let F_all : Matrix σ κIdx ℝ := Matrix.of fun ⟨a, i⟩ k ↦
    match k with
    | .inl (a', j) => if a' = a then E a i j else 0
    | .inr (.inl ⟨a', l⟩) => if h : a' = a then F a i (h ▸ l) else 0
    | .inr (.inr a') => if a' = a then -g a i else 0
  let g_all : σ → ℝ := 0
  let E'_all : Matrix τIdx ι ℝ := Matrix.of fun t j ↦
    match t with
    | .inl j' => if j' = j then -1 else 0
    | .inr (.inl ()) => 0
    | .inr (.inr _) => 0
  let F'_all : Matrix τIdx κIdx ℝ := Matrix.of fun t k ↦
    match t, k with
    | .inl j', .inl (_, j) => if j' = j then 1 else 0
    | .inr (.inl ()), .inr (.inr _) => 1
    | .inr (.inr ⟨a, i⟩), .inl (a', j) => if a' = a then E' a i j else 0
    | .inr (.inr ⟨a, i⟩), .inr (.inl ⟨a', l⟩) => if h : a' = a then F' a i (h ▸ l) else 0
    | .inr (.inr ⟨a, i⟩), .inr (.inr a') => if a' = a then -g' a i else 0
    | _, _ => 0
  let g'_all : τIdx → ℝ := fun t ↦
    match t with
    | .inl _ => 0
    | .inr (.inl ()) => 1
    | .inr (.inr _) => 0
  let unpackX (w : κIdx → ℝ) (a : α) (j : ι) : ℝ := w (.inl (a, j))
  let unpackY (w : κIdx → ℝ) (a : α) (l : Fin (d a)) : ℝ := w (.inr (.inl ⟨a, l⟩))
  let unpackL (w : κIdx → ℝ) (a : α) : ℝ := w (.inr (.inr a))
  have hineq (x : ι → ℝ) (w : κIdx → ℝ) :
      (E_all *ᵥ x + F_all *ᵥ w ≤ g_all) ↔
        ∀ a : α, E a *ᵥ unpackX w a + F a *ᵥ unpackY w a ≤ unpackL w a • g a := by
    constructor
    · intro h a i
      have hi := h ⟨a, i⟩
      simp only [E_all, g_all, zero_mulVec, zero_add, Pi.zero_apply, mulVec, dotProduct,
        F_all, Matrix.of_apply] at hi
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hi
      have h1 : (∑ p : α × ι, (if p.1 = a then E a i p.2 else 0) * w (.inl p)) =
          (E a *ᵥ unpackX w a) i := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
        · simp [mulVec, dotProduct, unpackX]
        · intro a' _ ha'; simp [ha']
        · intro ha; exact absurd (Finset.mem_univ a) ha
      have h2 : (∑ p : Σ a' : α, Fin (d a'),
          (if h : p.1 = a then F a i (h ▸ p.2) else 0) * w (.inr (.inl p))) =
          (F a *ᵥ unpackY w a) i := by
        rw [Fintype.sum_sigma, Finset.sum_eq_single a]
        · simp [mulVec, dotProduct, unpackY]
        · intro a' _ ha'; simp [ha']
        · intro ha; exact absurd (Finset.mem_univ a) ha
      have h3 : (∑ a' : α, (if a' = a then -g a i else 0) * w (.inr (.inr a'))) =
          -(unpackL w a * g a i) := by
        rw [Finset.sum_eq_single a]
        · simp [unpackL]; ring
        · intro a' _ ha'; simp [ha']
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [h1, h2, h3] at hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    · intro h ⟨a, i⟩
      have hi := h a i
      simp only [E_all, g_all, zero_mulVec, zero_add, Pi.zero_apply, mulVec, dotProduct,
        F_all, Matrix.of_apply]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      have h1 : (∑ p : α × ι, (if p.1 = a then E a i p.2 else 0) * w (.inl p)) =
          (E a *ᵥ unpackX w a) i := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
        · simp [mulVec, dotProduct, unpackX]
        · intro a' _ ha'; simp [ha']
        · intro ha; exact absurd (Finset.mem_univ a) ha
      have h2 : (∑ p : Σ a' : α, Fin (d a'),
          (if h : p.1 = a then F a i (h ▸ p.2) else 0) * w (.inr (.inl p))) =
          (F a *ᵥ unpackY w a) i := by
        rw [Fintype.sum_sigma, Finset.sum_eq_single a]
        · simp [mulVec, dotProduct, unpackY]
        · intro a' _ ha'; simp [ha']
        · intro ha; exact absurd (Finset.mem_univ a) ha
      have h3 : (∑ a' : α, (if a' = a then -g a i else 0) * w (.inr (.inr a'))) =
          -(unpackL w a * g a i) := by
        rw [Finset.sum_eq_single a]
        · simp [unpackL]; ring
        · intro a' _ ha'; simp [ha']
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [h1, h2, h3]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
      linarith
  have heq (x : ι → ℝ) (w : κIdx → ℝ) :
      (E'_all *ᵥ x + F'_all *ᵥ w = g'_all) ↔
        (∑ a : α, unpackX w a = x) ∧ (∑ a : α, unpackL w a = 1) ∧
          ∀ a : α, E' a *ᵥ unpackX w a + F' a *ᵥ unpackY w a = unpackL w a • g' a := by
    have hE'F' : ∀ t : τIdx, (E'_all *ᵥ x + F'_all *ᵥ w) t = g'_all t ↔
        match t with
        | .inl j' => ∑ a : α, unpackX w a j' = x j'
        | .inr (.inl ()) => ∑ a : α, unpackL w a = 1
        | .inr (.inr ⟨a, i⟩) =>
            (E' a *ᵥ unpackX w a + F' a *ᵥ unpackY w a) i = unpackL w a * g' a i := by
      intro t
      cases t with
      | inl j' =>
        simp only [Pi.add_apply, mulVec, dotProduct, E'_all, F'_all, g'_all, Matrix.of_apply]
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        have hEx : (∑ j : ι, (if j' = j then (-1 : ℝ) else 0) * x j) = -x j' := by
          rw [Finset.sum_eq_single j']
          · simp
          · intro j _ hj; simp [Ne.symm hj]
          · intro h; exact absurd (Finset.mem_univ j') h
        have hF1 : (∑ p : α × ι, (if j' = p.2 then (1 : ℝ) else 0) * w (.inl p)) =
            ∑ a : α, unpackX w a j' := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_eq_single j']
          · simp [unpackX]
          · intro j _ hj; simp [Ne.symm hj]
          · intro h; exact absurd (Finset.mem_univ j') h
        rw [hEx, hF1]
        simp only [zero_mul, Finset.sum_const_zero, add_zero]
        constructor <;> intro h <;> linarith
      | inr t' =>
        cases t' with
        | inl u =>
          cases u
          simp only [Pi.add_apply, mulVec, dotProduct, E'_all, F'_all, g'_all, Matrix.of_apply,
            zero_mul, Finset.sum_const_zero, zero_add]
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
          simp [unpackL]
        | inr ai =>
          rcases ai with ⟨a, i⟩
          simp only [Pi.add_apply, mulVec, dotProduct, E'_all, F'_all, g'_all, Matrix.of_apply,
            zero_mul, Finset.sum_const_zero, zero_add]
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
          have h1 : (∑ p : α × ι, (if p.1 = a then E' a i p.2 else 0) * w (.inl p)) =
              (E' a *ᵥ unpackX w a) i := by
            rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
            · simp [mulVec, dotProduct, unpackX]
            · intro a' _ ha'; simp [ha']
            · intro ha; exact absurd (Finset.mem_univ a) ha
          have h2 : (∑ p : Σ a' : α, Fin (d a'),
              (if h : p.1 = a then F' a i (h ▸ p.2) else 0) * w (.inr (.inl p))) =
              (F' a *ᵥ unpackY w a) i := by
            rw [Fintype.sum_sigma, Finset.sum_eq_single a]
            · simp [mulVec, dotProduct, unpackY]
            · intro a' _ ha'; simp [ha']
            · intro ha; exact absurd (Finset.mem_univ a) ha
          have h3 : (∑ a' : α, (if a' = a then -g' a i else 0) * w (.inr (.inr a'))) =
              -(unpackL w a * g' a i) := by
            rw [Finset.sum_eq_single a]
            · simp [unpackL]; ring
            · intro a' _ ha'; simp [ha']
            · intro ha; exact absurd (Finset.mem_univ a) ha
          dsimp only [mulVec, dotProduct] at h1 h2
          rw [h1, h2, h3]
          constructor <;> intro h <;> linarith
    constructor
    · intro h
      refine ⟨funext fun j ↦ ?_, (hE'F' (.inr (.inl ()))).mp (congrFun h _),
        fun a ↦ funext fun i ↦ ?_⟩
      · simpa only [Finset.sum_apply] using (hE'F' (.inl j)).mp (congrFun h (.inl j))
      · simpa only [Pi.smul_apply, smul_eq_mul] using
          (hE'F' (.inr (.inr ⟨a, i⟩))).mp (congrFun h (.inr (.inr ⟨a, i⟩)))
    · rintro ⟨hx, hl, hsys'⟩
      ext t
      rw [hE'F' t]
      cases t with
      | inl j' => simpa only [Finset.sum_apply] using congrFun hx j'
      | inr t' =>
        cases t' with
        | inl u => cases u; exact hl
        | inr ai =>
          rcases ai with ⟨a, i⟩
          simpa only [Pi.smul_apply, smul_eq_mul] using congrFun (hsys' a) i
  have hEF_all : IsExtendedFormulation (convexHull ℝ (⋃ a : α, P a))
      E_all F_all g_all E'_all F'_all g'_all := by
    intro x
    constructor
    · intro hx
      rw [mem_convexHull_iff_exists_fintype] at hx
      rcases hx with ⟨γ, _, wt, z, hwt0, hwt1, hz, rfl⟩
      have hidx : ∀ k : γ, ∃ a : α, z k ∈ P a := fun k ↦ Set.mem_iUnion.mp (hz k)
      choose idx hidx_mem using hidx
      choose yz hyz using fun k : γ ↦ (hsys (idx k) (z k)).mp (hidx_mem k)
      let w : κIdx → ℝ := fun
        | .inl (a, j) => ∑ k : γ, if idx k = a then wt k * z k j else 0
        | .inr (.inl ⟨a, l⟩) =>
            ∑ k : γ, if h : idx k = a then wt k * yz k (h ▸ l) else 0
        | .inr (.inr a) => ∑ k : γ, if idx k = a then wt k else 0
      refine ⟨w, (hineq _ w).mpr fun a i ↦ ?_, (heq _ w).mpr ⟨?_, ?_, fun a ↦ funext fun i ↦ ?_⟩⟩
      · have hEsum : (E a *ᵥ unpackX w a) i =
            ∑ k : γ, if idx k = a then wt k * (E a *ᵥ z k) i else 0 := by
          simp only [mulVec, dotProduct, unpackX, w, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk : idx k = a
          · simp only [hk, ↓reduceIte]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          · simp [hk]
        have hFsum : (F a *ᵥ unpackY w a) i =
            ∑ k : γ, if h : idx k = a then wt k * (F a *ᵥ (fun l ↦ yz k (h ▸ l))) i else 0 := by
          simp only [mulVec, dotProduct, unpackY, w, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk : idx k = a
          · simp only [hk, ↓reduceDIte]
            exact Finset.sum_congr rfl fun l _ ↦ by ring
          · simp [hk]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hEsum, hFsum, unpackL, w,
          Finset.sum_mul]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases hk : idx k = a
        · subst hk
          simp only [↓reduceIte, ↓reduceDIte]
          have hle := (hyz k).1 i
          simp only [Pi.add_apply] at hle
          nlinarith [hwt0 k]
        · simp [hk]
      · ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, unpackX, w]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      · simp only [unpackL, w]
        rw [Finset.sum_comm]
        simpa [Finset.sum_ite_eq] using hwt1
      · have hEsum : (E' a *ᵥ unpackX w a) i =
            ∑ k : γ, if idx k = a then wt k * (E' a *ᵥ z k) i else 0 := by
          simp only [mulVec, dotProduct, unpackX, w, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk : idx k = a
          · simp only [hk, ↓reduceIte]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          · simp [hk]
        have hFsum : (F' a *ᵥ unpackY w a) i =
            ∑ k : γ, if h : idx k = a then wt k * (F' a *ᵥ (fun l ↦ yz k (h ▸ l))) i else 0 := by
          simp only [mulVec, dotProduct, unpackY, w, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk : idx k = a
          · simp only [hk, ↓reduceDIte]
            exact Finset.sum_congr rfl fun l _ ↦ by ring
          · simp [hk]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hEsum, hFsum, unpackL, w,
          Finset.sum_mul]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : idx k = a
        · subst hk
          simp only [↓reduceIte, ↓reduceDIte]
          have heqk := congrFun (hyz k).2 i
          simp only [Pi.add_apply] at heqk
          rw [← mul_add, heqk]
        · simp [hk]
    · rintro ⟨w, hw1, hw2⟩
      have h1 := (hineq x w).mp hw1
      rcases (heq x w).mp hw2 with ⟨hxsum, hlsum, h2⟩
      have hlam0 : ∀ a : α, 0 ≤ unpackL w a := fun a ↦ hlam_pos a _ _ _ (h1 a) (h2 a)
      let S : Finset α := Finset.univ.filter fun a ↦ unpackL w a ≠ 0
      have hS_sum : ∑ a ∈ S, unpackL w a = 1 := by
        rw [Finset.sum_filter_ne_zero]
        exact hlsum
      have hzero : ∀ a : α, unpackL w a = 0 → unpackX w a = 0 := fun a ha ↦ by
        have h1a := h1 a
        have h2a := h2 a
        rw [ha, zero_smul] at h1a h2a
        exact recession_eq_zero_of_bounded (hsys a) (hne a) (hbdd a) h1a h2a
      have hmemP : ∀ a ∈ S, (unpackL w a)⁻¹ • unpackX w a ∈ P a := by
        intro a ha
        have hne' : unpackL w a ≠ 0 := (Finset.mem_filter.mp ha).2
        have hpos : 0 < unpackL w a := lt_of_le_of_ne (hlam0 a) (Ne.symm hne')
        refine (hsys a _).mpr ⟨(unpackL w a)⁻¹ • unpackY w a, ?_, ?_⟩
        · intro i
          have hi := h1 a i
          simp only [mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
          have hinv : 0 ≤ (unpackL w a)⁻¹ := inv_nonneg.mpr hpos.le
          have hmul := mul_le_mul_of_nonneg_left hi hinv
          rw [mul_add, inv_mul_cancel_left₀ hne'] at hmul
          exact hmul
        · rw [mulVec_smul, mulVec_smul, ← smul_add, h2 a, inv_smul_smul₀ hne']
      have hx_eq : S.centerMass (unpackL w) (fun a ↦ (unpackL w a)⁻¹ • unpackX w a) = x := by
        rw [Finset.centerMass_eq_of_sum_1 _ _ hS_sum, ← hxsum]
        calc ∑ a ∈ S, unpackL w a • (unpackL w a)⁻¹ • unpackX w a
            = ∑ a ∈ S, unpackX w a :=
              Finset.sum_congr rfl fun a ha ↦ smul_inv_smul₀ (Finset.mem_filter.mp ha).2 _
          _ = ∑ a : α, unpackX w a :=
              Finset.sum_subset (Finset.subset_univ S) fun a _ ha ↦
                hzero a (by
                  by_contra hne'
                  exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne'⟩))
      rw [← hx_eq]
      exact S.centerMass_mem_convexHull (fun a _ ↦ hlam0 a) (hS_sum ▸ zero_lt_one)
        fun a ha ↦ Set.mem_iUnion.mpr ⟨a, hmemP a ha⟩
  have hcard : Fintype.card σ = ∑ a : α, r a := by
    simp [σ, Fintype.card_sigma, Fintype.card_fin]
  simpa only [hcard] using hEF_all.hasExtendedFormulation

/-- Extract an explicit extended formulation attaining `extensionComplexity P` whenever it is
finite. -/
private theorem exists_hasExtendedFormulation_of_ne_top {P : Set (ι → ℝ)}
    (h : extensionComplexity P ≠ ⊤) :
    ∃ r : ℕ, (r : ℕ∞) = extensionComplexity P ∧ HasExtendedFormulation P r := by
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp h
  refine ⟨r, hr, ?_⟩
  have hex_le : ∃ s : ℕ, HasExtendedFormulation P s ∧ s ≤ r := by
    by_contra hno
    push Not at hno
    have hge : ((r + 1 : ℕ) : ℕ∞) ≤ extensionComplexity P := by
      rw [le_extensionComplexity_iff]
      intro s hs
      have hgt : r < s := hno s hs
      exact_mod_cast Nat.succ_le_of_lt hgt
    rw [← hr] at hge
    have hnat : r + 1 ≤ r := by exact_mod_cast hge
    omega
  rcases hex_le with ⟨s, hs, hsr⟩
  have hle : extensionComplexity P ≤ s := by
    rcases hs with ⟨_, _, _, _, _, _, _, _, hsys⟩
    simpa only [Fintype.card_fin] using hsys.extensionComplexity_le
  rw [← hr] at hle
  have hrs : r ≤ s := by exact_mod_cast hle
  exact (le_antisymm hsr hrs) ▸ hs

/-- Balas's disjunctive programming bound for finitely many bounded nontrivial sets:
`extensionComplexity (convexHull ℝ (⋃ a, P a)) ≤ ∑ a, extensionComplexity (P a)`. -/
theorem extensionComplexity_convexHull_iUnion_le (P : α → Set (ι → ℝ))
    (hnt : ∀ a, (P a).Nontrivial)
    (hbdd : ∀ a, ∃ B : ℝ, ∀ x ∈ P a, ∀ j : ι, |x j| ≤ B) :
    extensionComplexity (convexHull ℝ (⋃ a : α, P a)) ≤ ∑ a : α, extensionComplexity (P a) := by
  by_cases htop : ∃ a : α, extensionComplexity (P a) = ⊤
  · rcases htop with ⟨a, ha⟩
    have hsum : ∑ b : α, extensionComplexity (P b) = ⊤ :=
      top_le_iff.mp (ha ▸ Finset.single_le_sum (f := fun b ↦ extensionComplexity (P b))
        (fun _ _ ↦ bot_le) (Finset.mem_univ a))
    rw [hsum]
    exact le_top
  · push Not at htop
    choose r hr_eq hr_EF using fun a ↦ exists_hasExtendedFormulation_of_ne_top (htop a)
    have hnorm : ∀ a : α, ∃ (d e : ℕ) (E : Matrix (Fin (r a)) ι ℝ)
        (F : Matrix (Fin (r a)) (Fin d) ℝ)
        (g : Fin (r a) → ℝ) (E' : Matrix (Fin e) ι ℝ) (F' : Matrix (Fin e) (Fin d) ℝ)
        (g' : Fin e → ℝ),
        IsExtendedFormulation (P a) E F g E' F' g' ∧
        ∀ x y (lam : ℝ), E *ᵥ x + F *ᵥ y ≤ lam • g → E' *ᵥ x + F' *ᵥ y = lam • g' → 0 ≤ lam := by
      intro a
      rcases hr_EF a with ⟨d, e, E, F, g, E', F', g', hsys⟩
      exact ⟨d, e, E, F, g, E', F', g', hsys, fun _ _ _ h1 h2 ↦
        lam_nonneg_of_homog_of_nontrivial hsys (hnt a) (hbdd a) h1 h2⟩
    have hEF := hasExtendedFormulation_convexHull_iUnion_of_homog P r
      (fun a ↦ (hnt a).nonempty) hbdd hnorm
    have hsum : (∑ a : α, extensionComplexity (P a)) = ((∑ a : α, r a : ℕ) : ℕ∞) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun a _ ↦ (hr_eq a).symm
    rw [hsum]
    rcases hEF with ⟨_, _, _, _, _, _, _, _, hsys⟩
    simpa only [Fintype.card_fin] using hsys.extensionComplexity_le

/-- General disjunctive programming bound allowing singleton bounded sets:
`extensionComplexity (convexHull ℝ (⋃ a, P a)) ≤ ∑ a, max (extensionComplexity (P a)) 1`. -/
theorem extensionComplexity_convexHull_iUnion_le_sum_max_one (P : α → Set (ι → ℝ))
    (hne : ∀ a, (P a).Nonempty)
    (hbdd : ∀ a, ∃ B : ℝ, ∀ x ∈ P a, ∀ j : ι, |x j| ≤ B) :
    extensionComplexity (convexHull ℝ (⋃ a : α, P a)) ≤
      ∑ a : α, max (extensionComplexity (P a)) 1 := by
  classical
  by_cases htop : ∃ a : α, extensionComplexity (P a) = ⊤
  · rcases htop with ⟨a, ha⟩
    have hsum : ∑ b : α, max (extensionComplexity (P b)) 1 = ⊤ :=
      top_le_iff.mp ((by simp [ha] : (⊤ : ℕ∞) = max (extensionComplexity (P a)) 1) ▸
        Finset.single_le_sum (f := fun b ↦ max (extensionComplexity (P b)) 1)
          (fun _ _ ↦ bot_le) (Finset.mem_univ a))
    rw [hsum]
    exact le_top
  · push Not at htop
    have hex : ∀ a : α, ∃ r : ℕ, (r : ℕ∞) = max (extensionComplexity (P a)) 1 ∧
        1 ≤ r ∧ HasExtendedFormulation (P a) r := by
      intro a
      obtain ⟨r₀, hr₀, hEF₀⟩ := exists_hasExtendedFormulation_of_ne_top (htop a)
      rcases eq_or_ne r₀ 0 with rfl | hr0
      · rcases hEF₀ with ⟨d, e, E, F, g, E', F', g', hsys⟩
        refine ⟨1, by simp [← hr₀], le_rfl, d, e, 0, 0, 0, E', F', g', fun x ↦ ?_⟩
        rw [hsys x]
        refine exists_congr fun y ↦ and_congr ?_ Iff.rfl
        simp
      · refine ⟨r₀, ?_, Nat.pos_of_ne_zero hr0, hEF₀⟩
        rw [← hr₀]
        have h1 : (1 : ℕ∞) ≤ (r₀ : ℕ∞) := by exact_mod_cast Nat.pos_of_ne_zero hr0
        exact (max_eq_left h1).symm
    choose r hr_eq hr_pos hr_EF using hex
    have hnorm : ∀ a : α, ∃ (d e : ℕ) (E : Matrix (Fin (r a)) ι ℝ)
        (F : Matrix (Fin (r a)) (Fin d) ℝ)
        (g : Fin (r a) → ℝ) (E' : Matrix (Fin e) ι ℝ) (F' : Matrix (Fin e) (Fin d) ℝ)
        (g' : Fin e → ℝ),
        IsExtendedFormulation (P a) E F g E' F' g' ∧
        ∀ x y (lam : ℝ), E *ᵥ x + F *ᵥ y ≤ lam • g → E' *ᵥ x + F' *ᵥ y = lam • g' → 0 ≤ lam := by
      intro a
      rcases (P a).subsingleton_or_nontrivial with hsub | hnt
      · rcases hne a with ⟨p, hp⟩
        refine ⟨0, Fintype.card ι, 0, 0, (fun _ ↦ 1),
          Matrix.of (fun i j ↦ if (Fintype.equivFin ι).symm i = j then 1 else 0), 0,
          (fun i ↦ p ((Fintype.equivFin ι).symm i)), ?_, ?_⟩
        · intro x
          have hlin : (Matrix.of (fun i j ↦ if (Fintype.equivFin ι).symm i = j then (1 : ℝ) else 0))
              *ᵥ x = fun i ↦ x ((Fintype.equivFin ι).symm i) := by
            ext i
            simp [mulVec, dotProduct]
          constructor
          · intro hx
            have hxp : x = p := hsub hx hp
            refine ⟨0, fun _ ↦ by simp, ?_⟩
            rw [hlin, zero_mulVec, add_zero, hxp]
          · rintro ⟨_, _, h2⟩
            rw [hlin, zero_mulVec, add_zero] at h2
            have hxp : x = p := funext fun j ↦ by
              simpa using congrFun h2 (Fintype.equivFin ι j)
            exact hxp ▸ hp
        · intro _ _ _ h1 _
          have h0 := h1 ⟨0, hr_pos a⟩
          simp only [zero_mulVec, add_zero, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
            mul_one] at h0
          exact h0
      · rcases hr_EF a with ⟨d, e, E, F, g, E', F', g', hsys⟩
        exact ⟨d, e, E, F, g, E', F', g', hsys, fun _ _ _ h1 h2 ↦
          lam_nonneg_of_homog_of_nontrivial hsys hnt (hbdd a) h1 h2⟩
    have hEF := hasExtendedFormulation_convexHull_iUnion_of_homog P r hne hbdd hnorm
    have hsum : (∑ a : α, max (extensionComplexity (P a)) 1) = ((∑ a : α, r a : ℕ) : ℕ∞) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun a _ ↦ (hr_eq a).symm
    rw [hsum]
    rcases hEF with ⟨_, _, _, _, _, _, _, _, hsys⟩
    simpa only [Fintype.card_fin] using hsys.extensionComplexity_le

end CslibFrontier
