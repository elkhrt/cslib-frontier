module

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.BorderRank
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Topology.Instances.Matrix

/-!
# Koszul Flattenings and Border-Rank Lower Bounds

This module defines the `p`-th Koszul flattening `T_A^{∧ p} : ∧^p A ⊗ B* → ∧^{p+1} A ⊗ C` of a
3-way tensor `T : Cslib.Tensor R (Fin m) Y Z`, proves the Koszul complex vanishing identity
`W_{p+1}(a) * W_p(a) = 0`, deduces the rank-1 bound `rank (koszulFlattening p (a ⊗ b ⊗ c)) ≤
(m - 1).choose p`, and establishes the Landsberg–Ottaviani Koszul flattening border-rank lower
bound together with its propagation under Kronecker products with `1_A`-generic tensors.

All results are proved under standard Lean axioms.

## Main definitions

* `CslibFrontier.Foundations.LinearAlgebra.Tensor.ExtIdx`: `p`-element subsets of `Fin m` indexing a
  basis of `∧^p K^m`.
* `CslibFrontier.Foundations.LinearAlgebra.Tensor.wedgeCoeff`: signed exterior multiplication
  coefficient `e_i ∧ e_s = ± e_t`.
* `CslibFrontier.Foundations.LinearAlgebra.Tensor.wedgeMat`: exterior multiplication matrix `a ∧ - :
  ∧^p K^m → ∧^{p+1} K^m`.
* `CslibFrontier.Foundations.LinearAlgebra.Tensor.koszulFlattening`: the `p`-th Koszul flattening
  matrix
  `∧^p K^m ⊗ B* → ∧^{p+1} K^m ⊗ C`.
* `CslibFrontier.Foundations.LinearAlgebra.Tensor.sliceA`,
  `CslibFrontier.Foundations.LinearAlgebra.Tensor.IsOneAGeneric`: `A`-slices and `1_A`-genericity.

## Main results

* `CslibFrontier.Foundations.LinearAlgebra.Tensor.wedgeMat_mul_wedgeMat_eq_zero`: `a ∧ (a ∧ -) = 0`.
* `CslibFrontier.Foundations.LinearAlgebra.Tensor.rank_koszulFlattening_rank1_le`: a rank-1 tensor
  has `p`-th Koszul
  flattening of rank at most `(m - 1).choose p`.
* `CslibFrontier.Foundations.LinearAlgebra.Tensor.rank_koszulFlattening_le_borderRank_mul`: for `T :
  Cslib.Tensor ℂ (Fin m) Y Z`,
  `(koszulFlattening p T).rank ≤ borderRank T * (m - 1).choose p`.
* `CslibFrontier.Foundations.LinearAlgebra.Tensor.koszul_borderRank_lower_bound`: any restriction
  `S` of `T` on `Fin m` gives
  `(koszulFlattening p S).rank ≤ borderRank T * (m - 1).choose p`.
* `CslibFrontier.Foundations.LinearAlgebra.Tensor.koszul_borderRank_tprod_lower_bound`: propagation
  of Koszul flattening border
  rank lower bounds under Kronecker product with a `1_A`-generic tensor.

-/

public section

namespace CslibFrontier.Foundations.LinearAlgebra.Tensor

open Cslib.Tensor Filter Topology
open scoped Matrix Kronecker

/-- Index type for the standard basis of `∧^p K^m`: `p`-element subsets of `Fin m`. -/
abbrev ExtIdx (m p : ℕ) := { s : Finset (Fin m) // s.card = p }

/-- Signed coefficient of `e_t` in `e_i ∧ e_s`: `(-1)^{|{j ∈ s | j < i}|}` if `i ∉ s` and
`insert i s = t`, and `0` otherwise. -/
def wedgeCoeff {R : Type*} [Ring R] {m : ℕ} (i : Fin m) (s t : Finset (Fin m)) : R :=
  if i ∉ s ∧ insert i s = t then (-1 : R) ^ (s.filter (· < i)).card else 0

/-- Evaluation formula for `wedgeCoeff`. -/
theorem wedgeCoeff_apply {R : Type*} [Ring R] {m : ℕ} (i : Fin m) (s t : Finset (Fin m)) :
    wedgeCoeff (R := R) i s t =
      if i ∉ s ∧ insert i s = t then (-1 : R) ^ (s.filter (· < i)).card else 0 := by
  rfl

/-- Matrix of exterior left-multiplication `a ∧ - : ∧^p R^m → ∧^{p+1} R^m`. -/
def wedgeMat {R : Type*} [Ring R] {m : ℕ} (p : ℕ) (a : Fin m → R) :
    Matrix (ExtIdx m (p + 1)) (ExtIdx m p) R :=
  Matrix.of fun t s => ∑ i : Fin m, a i * wedgeCoeff i s.1 t.1

/-- The `p`-th Koszul flattening `T_A^{∧ p} : ∧^p R^m ⊗ B* → ∧^{p+1} R^m ⊗ C` as a matrix
with rows indexed by `ExtIdx m (p + 1) × Z` and columns indexed by `ExtIdx m p × Y`. -/
def koszulFlattening {R : Type*} [Ring R] {m : ℕ} {Y Z : Type*} (p : ℕ)
    (T : Cslib.Tensor R (Fin m) Y Z) :
    Matrix (ExtIdx m (p + 1) × Z) (ExtIdx m p × Y) R :=
  Matrix.of fun tz sy => ∑ i : Fin m, wedgeCoeff i sy.1.1 tz.1.1 * T i sy.2 tz.2

/-- Entry formula for `koszulFlattening`. -/
theorem koszulFlattening_apply {R : Type*} [Ring R] {m : ℕ} {Y Z : Type*} (p : ℕ)
    (T : Cslib.Tensor R (Fin m) Y Z) (tz : ExtIdx m (p + 1) × Z) (sy : ExtIdx m p × Y) :
    koszulFlattening p T tz sy = ∑ i : Fin m, wedgeCoeff i sy.1.1 tz.1.1 * T i sy.2 tz.2 := by
  rfl

/-- Additivity of the Koszul flattening in the tensor argument. -/
theorem koszulFlattening_add {R : Type*} [Ring R] {m : ℕ} {Y Z : Type*} (p : ℕ)
    (T₁ T₂ : Cslib.Tensor R (Fin m) Y Z) :
    koszulFlattening p (T₁ + T₂) = koszulFlattening p T₁ + koszulFlattening p T₂ := by
  ext tz sy
  simp [koszulFlattening, mul_add, Finset.sum_add_distrib]

/-- Zero tensor maps to zero Koszul flattening. -/
theorem koszulFlattening_zero {R : Type*} [Ring R] {m : ℕ} {Y Z : Type*} (p : ℕ) :
    koszulFlattening p (0 : Cslib.Tensor R (Fin m) Y Z) = 0 := by
  ext tz sy
  simp [koszulFlattening]

/-- Finite sum of tensors maps to the sum of their Koszul flattenings. -/
theorem koszulFlattening_sum {R : Type*} [Ring R] {m : ℕ} {ι Y Z : Type*} (p : ℕ)
    (s : Finset ι) (T : ι → Cslib.Tensor R (Fin m) Y Z) :
    koszulFlattening p (∑ k ∈ s, T k) = ∑ k ∈ s, koszulFlattening p (T k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using koszulFlattening_zero (R := R) (m := m) (Y := Y) (Z := Z) p
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, koszulFlattening_add, ih]

/-- Helper: in any commutative ring, `∑_i ∑_j f i j = 0` when `f i i = 0` and
`f i j + f j i = 0` (valid in every characteristic, including characteristic 2). -/
private theorem sum_sum_eq_zero_of_skew {R : Type*} [AddCommGroup R] {m : ℕ}
    (f : Fin m → Fin m → R) (hdiag : ∀ i, f i i = 0)
    (hskew : ∀ i j, i ≠ j → f i j + f j i = 0) :
    ∑ i : Fin m, ∑ j : Fin m, f i j = 0 := by
  rw [← Fintype.sum_prod_type']
  let Slt : Finset (Fin m × Fin m) := Finset.univ.filter fun p => p.1 < p.2
  let Sgt : Finset (Fin m × Fin m) := Finset.univ.filter fun p => p.2 < p.1
  let Seq : Finset (Fin m × Fin m) := Finset.univ.filter fun p => p.1 = p.2
  have hunion : (Finset.univ : Finset (Fin m × Fin m)) = (Slt ∪ Sgt) ∪ Seq := by
    ext ⟨i, j⟩
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, Slt, Sgt, Seq]
    exact ⟨fun _ => by
      rcases lt_trichotomy i j with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h), fun _ => trivial⟩
  have hdisj1 : Disjoint Slt Sgt := Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
  have hdisj2 : Disjoint (Slt ∪ Sgt) Seq := Finset.disjoint_left.mpr fun p hp1 hp2 => by
    simp only [Finset.mem_union, Finset.mem_filter, Slt, Sgt, Seq] at hp1 hp2
    rcases hp1 with ⟨_, h⟩ | ⟨_, h⟩
    · exact ne_of_lt h hp2.2
    · exact ne_of_lt h hp2.2.symm
  rw [hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have heq0 : ∑ p ∈ Seq, f p.1 p.2 = 0 :=
    Finset.sum_eq_zero fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Seq] at hp
      rw [hp, hdiag]
  have hswap : ∑ p ∈ Sgt, f p.1 p.2 = ∑ p ∈ Slt, f p.2 p.1 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simpa [Slt, Sgt] using hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simpa [Slt, Sgt] using hp
    · intro _ _; rfl
  rw [heq0, add_zero, hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Slt] at hp
  exact hskew p.1 p.2 (ne_of_lt hp)

/-- Koszul complex identity `a ∧ (a ∧ -) = 0`: `wedgeMat (p + 1) a * wedgeMat p a = 0`. -/
theorem wedgeMat_mul_wedgeMat_eq_zero {R : Type*} [CommRing R] {m : ℕ} (p : ℕ)
    (a : Fin m → R) :
    wedgeMat (p + 1) a * wedgeMat p a = 0 := by
  ext u r
  simp only [Matrix.mul_apply, Matrix.zero_apply, wedgeMat, Matrix.of_apply]
  have hexpand : ∑ s : ExtIdx m (p + 1),
      (∑ i : Fin m, a i * wedgeCoeff i s.1 u.1) *
        (∑ j : Fin m, a j * wedgeCoeff j r.1 s.1) =
      ∑ i : Fin m, ∑ j : Fin m,
        a i * a j * ∑ s : ExtIdx m (p + 1), wedgeCoeff i s.1 u.1 * wedgeCoeff j r.1 s.1 := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun s _ => by ring
  rw [hexpand]
  let C : Fin m → Fin m → R := fun i j =>
    ∑ s : ExtIdx m (p + 1), wedgeCoeff i s.1 u.1 * wedgeCoeff j r.1 s.1
  have hC_eval : ∀ i j : Fin m,
      C i j = if j ∉ r.1 then
        wedgeCoeff i (insert j r.1) u.1 * (-1 : R) ^ (r.1.filter (· < j)).card
      else 0 := by
    intro i j
    by_cases hj : j ∈ r.1
    · simp only [hj, not_true_eq_false, ↓reduceIte, C]
      refine Finset.sum_eq_zero fun s _ => ?_
      simp [wedgeCoeff, hj]
    · simp only [hj, not_false_eq_true, ↓reduceIte, C]
      let s0 : ExtIdx m (p + 1) :=
        ⟨insert j r.1, by rw [Finset.card_insert_of_notMem hj, r.2]⟩
      rw [Finset.sum_eq_single s0]
      · simp [wedgeCoeff, s0, hj]
      · intro s _ hsne
        have hne : insert j r.1 ≠ s.1 := fun heq => hsne (Subtype.ext heq.symm)
        simp [wedgeCoeff, hne]
      · intro h; exact absurd (Finset.mem_univ s0) h
  refine sum_sum_eq_zero_of_skew (fun i j => a i * a j * C i j) ?_ ?_
  · intro i
    rw [hC_eval i i]
    split_ifs with hi
    · simp only [mul_zero]
    · have hw : wedgeCoeff (R := R) i (insert i r.1) u.1 = 0 := by
        simp [wedgeCoeff]
      rw [hw, zero_mul, mul_zero]
  · intro i j hij
    have hC_skew : C i j + C j i = 0 := by
      rw [hC_eval i j, hC_eval j i]
      by_cases hi : i ∈ r.1
      · by_cases hj : j ∈ r.1
        · simp [hi, hj]
        · simp [hi, hj, wedgeCoeff, Finset.mem_insert]
      · by_cases hj : j ∈ r.1
        · simp [hi, hj, wedgeCoeff, Finset.mem_insert]
        · simp only [hi, hj, not_false_eq_true, ↓reduceIte, wedgeCoeff, Finset.mem_insert,
            hij, hij.symm, false_or, true_and]
          have hins : insert i (insert j r.1) = insert j (insert i r.1) :=
            Finset.insert_comm i j r.1
          by_cases hu : insert i (insert j r.1) = u.1
          · have hu' : insert j (insert i r.1) = u.1 := hins ▸ hu
            simp only [hu, hu', ↓reduceIte]
            have hlt_or : i < j ∨ j < i := lt_or_gt_of_ne hij
            rcases hlt_or with hlt | hlt
            · have hf1 : (insert j r.1).filter (· < i) = r.1.filter (· < i) := by
                ext x; simp only [Finset.mem_filter, Finset.mem_insert]
                constructor
                · rintro ⟨rfl | hx, hxi⟩
                  · exact absurd (lt_trans hlt hxi) (lt_irrefl i)
                  · exact ⟨hx, hxi⟩
                · rintro ⟨hx, hxi⟩; exact ⟨Or.inr hx, hxi⟩
              have hf2 : (insert i r.1).filter (· < j) = insert i (r.1.filter (· < j)) := by
                ext x; simp only [Finset.mem_filter, Finset.mem_insert]
                constructor
                · rintro ⟨rfl | hx, hxj⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hx, hxj⟩
                · rintro (rfl | ⟨hx, hxj⟩)
                  · exact ⟨Or.inl rfl, hlt⟩
                  · exact ⟨Or.inr hx, hxj⟩
              have hnot : i ∉ r.1.filter (· < j) := fun hm => hi (Finset.mem_filter.mp hm).1
              rw [hf1, hf2, Finset.card_insert_of_notMem hnot, pow_succ]
              ring
            · have hf1 : (insert j r.1).filter (· < i) = insert j (r.1.filter (· < i)) := by
                ext x; simp only [Finset.mem_filter, Finset.mem_insert]
                constructor
                · rintro ⟨rfl | hx, hxi⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hx, hxi⟩
                · rintro (rfl | ⟨hx, hxi⟩)
                  · exact ⟨Or.inl rfl, hlt⟩
                  · exact ⟨Or.inr hx, hxi⟩
              have hf2 : (insert i r.1).filter (· < j) = r.1.filter (· < j) := by
                ext x; simp only [Finset.mem_filter, Finset.mem_insert]
                constructor
                · rintro ⟨rfl | hx, hxj⟩
                  · exact absurd (lt_trans hlt hxj) (lt_irrefl j)
                  · exact ⟨hx, hxj⟩
                · rintro ⟨hx, hxj⟩; exact ⟨Or.inr hx, hxj⟩
              have hnot : j ∉ r.1.filter (· < i) := fun hm => hj (Finset.mem_filter.mp hm).1
              rw [hf1, hf2, Finset.card_insert_of_notMem hnot, pow_succ]
              ring
          · have hu' : insert j (insert i r.1) ≠ u.1 := fun h => hu (hins.trans h)
            simp [hu, hu']
    calc a i * a j * C i j + a j * a i * C j i
        = a i * a j * (C i j + C j i) := by ring
      _ = 0 := by rw [hC_skew, mul_zero]

/-- Cardinality of `{ u : ExtIdx m p // i₀ ∉ u.1 }` is `(m - 1).choose p`. -/
private theorem card_extIdx_notMem {m p : ℕ} (i₀ : Fin m) :
    Fintype.card { u : ExtIdx m p // i₀ ∉ u.1 } = (m - 1).choose p := by
  let S : Finset (Finset (Fin m)) := (Finset.univ.erase i₀).powersetCard p
  have hcardS : S.card = (m - 1).choose p := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, Fintype.card_fin]
  rw [← hcardS, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun u => ⟨u.1.1, Finset.mem_powersetCard.mpr
        ⟨fun x hx => Finset.mem_erase.mpr ⟨fun heq => u.2 (heq ▸ hx), Finset.mem_univ x⟩, u.1.2⟩⟩
      invFun := fun s =>
        ⟨⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩, fun hm =>
          (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp s.2).1 hm)).1 rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- A rank-1 tensor `fun i y z => a i * b y * c z` has `p`-th Koszul flattening of rank at most
`(m - 1).choose p` over any field. -/
theorem rank_koszulFlattening_rank1_le {K : Type*} [Field K] {m : ℕ} {Y Z : Type*}
    [Fintype Y] (p : ℕ) (a : Fin m → K) (b : Y → K) (c : Z → K) :
    (koszulFlattening p (fun i y z => a i * b y * c z : Cslib.Tensor K (Fin m) Y Z)).rank ≤
      (m - 1).choose p := by
  classical
  by_cases ha : ∀ i, a i = 0
  · have h0 : koszulFlattening p
        (fun i y z => a i * b y * c z : Cslib.Tensor K (Fin m) Y Z) = 0 := by
      ext tz sy
      simp [koszulFlattening, ha]
    rw [h0, Matrix.rank_zero]
    exact Nat.zero_le _
  · push Not at ha
    obtain ⟨i₀, hi₀⟩ := ha
    let V := { u : ExtIdx m p // i₀ ∉ u.1 }
    let L : Matrix (ExtIdx m (p + 1) × Z) V K :=
      Matrix.of fun tz u => wedgeMat p a tz.1 u.1 * c tz.2
    let R : Matrix V (ExtIdx m p × Y) K :=
      Matrix.of fun u sy =>
        if i₀ ∉ sy.1.1 then
          if u.1 = sy.1 then b sy.2 else 0
        else
          -(a i₀)⁻¹ * (-1 : K) ^ ((sy.1.1.erase i₀).filter (· < i₀)).card *
            (∑ j : Fin m, a j * wedgeCoeff j (sy.1.1.erase i₀) u.1.1) * b sy.2
    have hfac : koszulFlattening p (fun i y z => a i * b y * c z : Cslib.Tensor K (Fin m) Y Z) =
        L * R := by
      ext ⟨t, z⟩ ⟨s, y⟩
      simp only [koszulFlattening, Matrix.of_apply, Matrix.mul_apply, L, R]
      have hLHS : ∑ i : Fin m, wedgeCoeff i s.1 t.1 * (a i * b y * c z) =
          wedgeMat p a t s * b y * c z := by
        simp only [wedgeMat, Matrix.of_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hLHS]
      by_cases hs : i₀ ∈ s.1
      · simp only [hs, not_true_eq_false, ↓reduceIte]
        have hp_pos : 1 ≤ p := by
          have := Finset.card_pos.mpr ⟨i₀, hs⟩
          omega
        obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
        let r : ExtIdx m q := ⟨s.1.erase i₀, by rw [Finset.card_erase_of_mem hs, s.2]; omega⟩
        have hr_not : i₀ ∉ r.1 := Finset.notMem_erase i₀ s.1
        have hzero := congrFun (congrFun (wedgeMat_mul_wedgeMat_eq_zero q a) t) r
        simp only [Matrix.mul_apply, Matrix.zero_apply] at hzero
        have hsplit : ∑ u : ExtIdx m (q + 1), wedgeMat (q + 1) a t u * wedgeMat q a u r =
            (∑ u ∈ Finset.univ.filter (fun u : ExtIdx m (q + 1) => i₀ ∉ u.1),
              wedgeMat (q + 1) a t u * wedgeMat q a u r) +
            (∑ u ∈ Finset.univ.filter (fun u : ExtIdx m (q + 1) => i₀ ∈ u.1),
              wedgeMat (q + 1) a t u * wedgeMat q a u r) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun u : ExtIdx m (q + 1) => i₀ ∉ u.1)]
          congr 2
          ext u; simp
        have hmem_sum : ∑ u ∈ Finset.univ.filter (fun u : ExtIdx m (q + 1) => i₀ ∈ u.1),
            wedgeMat (q + 1) a t u * wedgeMat q a u r =
            wedgeMat (q + 1) a t s * (a i₀ * (-1 : K) ^ (r.1.filter (· < i₀)).card) := by
          rw [Finset.sum_eq_single s]
          · congr 1
            simp only [wedgeMat, Matrix.of_apply]
            rw [Finset.sum_eq_single i₀]
            · simp [wedgeCoeff, r, hr_not, Finset.insert_erase hs]
            · intro j _ hji
              by_cases hjr : j ∈ r.1
              · simp [wedgeCoeff, hjr]
              · have hne : insert j r.1 ≠ s.1 := fun heq => by
                  have : i₀ ∈ insert j r.1 := heq.symm ▸ hs
                  rcases Finset.mem_insert.mp this with rfl | hmem
                  · exact hji rfl
                  · exact hr_not hmem
                simp [wedgeCoeff, hne]
            · intro h; exact absurd (Finset.mem_univ i₀) h
          · intro u hu hne
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            have hw0 : wedgeMat q a u r = 0 := by
              simp only [wedgeMat, Matrix.of_apply]
              refine Finset.sum_eq_zero fun j _ => ?_
              by_cases hj : j = i₀
              · rw [hj]
                have hne' : insert i₀ r.1 ≠ u.1 := by
                  rw [show insert i₀ r.1 = s.1 from Finset.insert_erase hs]
                  exact fun h => hne (Subtype.ext h.symm)
                simp [wedgeCoeff, hne']
              · have hne' : insert j r.1 ≠ u.1 := fun heq => by
                  have : i₀ ∈ insert j r.1 := heq.symm ▸ hu
                  rcases Finset.mem_insert.mp this with hji | hmem
                  · exact hj hji.symm
                  · exact hr_not hmem
                simp [wedgeCoeff, hne']
            rw [hw0, mul_zero]
          · intro h
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩) h
        have hnot_sum : ∑ u : V, wedgeMat (q + 1) a t u.1 * wedgeMat q a u.1 r =
            ∑ u ∈ Finset.univ.filter (fun u : ExtIdx m (q + 1) => i₀ ∉ u.1),
              wedgeMat (q + 1) a t u * wedgeMat q a u r :=
          (Finset.sum_subtype (Finset.univ.filter (fun u : ExtIdx m (q + 1) => i₀ ∉ u.1))
            (p := fun u => i₀ ∉ u.1) (by intro x; simp)
            (fun u => wedgeMat (q + 1) a t u * wedgeMat q a u r)).symm
        have hsum_val : ∑ u : V, wedgeMat (q + 1) a t u.1 * wedgeMat q a u.1 r =
            -(wedgeMat (q + 1) a t s * (a i₀ * (-1 : K) ^ (r.1.filter (· < i₀)).card)) := by
          rw [hnot_sum]
          rw [hsplit, hmem_sum] at hzero
          exact eq_neg_of_add_eq_zero_left hzero
        have hRHS : ∑ u : V,
            wedgeMat (q + 1) a t u.1 * c z *
              (-(a i₀)⁻¹ * (-1 : K) ^ (r.1.filter (· < i₀)).card *
                (∑ j : Fin m, a j * wedgeCoeff j r.1 u.1.1) * b y) =
            -(a i₀)⁻¹ * (-1 : K) ^ (r.1.filter (· < i₀)).card * b y * c z *
              ∑ u : V, wedgeMat (q + 1) a t u.1 * wedgeMat q a u.1 r := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp only [wedgeMat, Matrix.of_apply]
          ring
        change wedgeMat (q + 1) a t s * b y * c z = _
        rw [show s.1.erase i₀ = r.1 from rfl, hRHS, hsum_val]
        have hsign : ((-1 : K) ^ (r.1.filter (· < i₀)).card) *
            ((-1 : K) ^ (r.1.filter (· < i₀)).card) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]
          norm_num
        calc wedgeMat (q + 1) a t s * b y * c z
            = (a i₀)⁻¹ * a i₀ * (((-1 : K) ^ (r.1.filter (· < i₀)).card) *
                ((-1 : K) ^ (r.1.filter (· < i₀)).card)) *
                (wedgeMat (q + 1) a t s * b y * c z) := by
              rw [inv_mul_cancel₀ hi₀, hsign, mul_one, one_mul]
          _ = -(a i₀)⁻¹ * (-1 : K) ^ (r.1.filter (· < i₀)).card * b y * c z *
                -(wedgeMat (q + 1) a t s * (a i₀ * (-1 : K) ^ (r.1.filter (· < i₀)).card)) := by
              ring
      · simp only [hs, not_false_eq_true, ↓reduceIte]
        let u0 : V := ⟨s, hs⟩
        rw [Finset.sum_eq_single u0]
        · simp only [u0, ↓reduceIte]; ring
        · intro u _ hne
          have : u.1 ≠ s := fun h => hne (Subtype.ext h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ u0) h
    rw [hfac]
    calc (L * R).rank ≤ L.rank := Matrix.rank_mul_le_left L R
      _ ≤ Fintype.card V := Matrix.rank_le_card_width L
      _ = (m - 1).choose p := card_extIdx_notMem i₀

private theorem matrix_rank_add_le {K m n : Type*} [Field K] [Fintype n]
    (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rw [Matrix.mulVecLin_add]; exact LinearMap.range_add_le _ _
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- A tensor of exact rank at most `r` has `p`-th Koszul flattening of rank at most
`r * (m - 1).choose p`. -/
theorem rank_koszulFlattening_le_of_rank {K : Type*} [Field K] {m : ℕ} {Y Z : Type*}
    [Fintype Y] {r : ℕ} {T : Cslib.Tensor K (Fin m) Y Z}
    (h : Cslib.Tensor.Rank r T) (p : ℕ) :
    (koszulFlattening p T).rank ≤ r * (m - 1).choose p := by
  obtain ⟨α, β, γ, rfl⟩ := h
  have hsum : restrict α β γ (unit r) =
      ∑ k : Fin r, (fun i y z => α k i * β k y * γ z k : Cslib.Tensor K (Fin m) Y Z) := by
    funext i y z
    rw [restrict_unit, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
  rw [hsum, koszulFlattening_sum]
  have hind : ∀ s : Finset (Fin r),
      (∑ k ∈ s, koszulFlattening p (fun i y z => α k i * β k y * γ z k :
        Cslib.Tensor K (Fin m) Y Z)).rank ≤ s.card * (m - 1).choose p := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, add_comm s.card 1,
        Nat.add_mul, one_mul]
      exact (matrix_rank_add_le _ _).trans
        (Nat.add_le_add (rank_koszulFlattening_rank1_le p (α a) (β a) (fun z => γ z a)) ih)
  simpa using hind Finset.univ

/-- The `p`-th Koszul flattening map is continuous over any topological ring. -/
@[fun_prop]
theorem continuous_koszulFlattening {𝕜 : Type*} [Ring 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalRing 𝕜] {m : ℕ} {Y Z : Type*} (p : ℕ) :
    Continuous (fun T : Cslib.Tensor 𝕜 (Fin m) Y Z ↦ koszulFlattening p T) := by
  refine continuous_matrix fun tz sy => ?_
  change Continuous (fun T : Cslib.Tensor 𝕜 (Fin m) Y Z ↦
    ∑ i : Fin m, wedgeCoeff i sy.1.1 tz.1.1 * T i sy.2 tz.2)
  fun_prop

/-- **Koszul flattening border-rank lower bound** (Landsberg–Ottaviani):
for any tensor `T : Cslib.Tensor ℂ (Fin m) Y Z`,
`(koszulFlattening p T).rank ≤ borderRank T * (m - 1).choose p`. -/
theorem rank_koszulFlattening_le_borderRank_mul {m : ℕ} {Y Z : Type*}
    [Fintype Y] [Finite Z] (T : Cslib.Tensor ℂ (Fin m) Y Z) (p : ℕ) :
    (koszulFlattening p T).rank ≤ borderRank T * (m - 1).choose p :=
  (hasBorderRankLe_borderRank T).of_closed_of_rank
    ((isClosed_matrix_rank_le (𝕜 := ℂ) (borderRank T * (m - 1).choose p)).preimage
      (continuous_koszulFlattening p))
    (fun _ hS => rank_koszulFlattening_le_of_rank hS p)

/-- **Projected Koszul flattening lower bound**: if `S : Cslib.Tensor ℂ (Fin m) Y' Z'` is any
restriction of `T : Cslib.Tensor ℂ X Y Z` (for instance, a projection `φ : A → A'` of dimension
`m = 2p + 1`), then `(koszulFlattening p S).rank ≤ borderRank T * (m - 1).choose p`. -/
theorem koszul_borderRank_lower_bound {X Y Z Y' Z' : Type*} {m : ℕ}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype Y'] [Finite Z']
    {T : Cslib.Tensor ℂ X Y Z} {S : Cslib.Tensor ℂ (Fin m) Y' Z'}
    (h : IsRestriction S T) (p : ℕ) :
    (koszulFlattening p S).rank ≤ borderRank T * (m - 1).choose p :=
  (rank_koszulFlattening_le_borderRank_mul S p).trans
    (Nat.mul_le_mul_right _ (borderRank_le_of_isRestriction h))

section OneAGenericity

/-- The `A`-slice of a tensor `T : Cslib.Tensor R X Y Z` contracted with `α : X → R`, viewed
as a `Y × Z` matrix `(sliceA T α) y z = ∑ x, α x * T x y z`. -/
def sliceA {R X Y Z : Type*} [CommSemiring R] [Fintype X]
    (T : Cslib.Tensor R X Y Z) (α : X → R) : Matrix Y Z R :=
  Matrix.of fun y z => ∑ x : X, α x * T x y z

/-- Entry formula for `sliceA`. -/
theorem sliceA_apply {R X Y Z : Type*} [CommSemiring R] [Fintype X]
    (T : Cslib.Tensor R X Y Z) (α : X → R) (y : Y) (z : Z) :
    sliceA T α y z = ∑ x : X, α x * T x y z := by
  rfl

/-- A tensor `T : Cslib.Tensor K X Y Z` with `card Y = card Z` is `1_A`-generic if its space of
`A`-slices `T(A*) ⊆ B ⊗ C` contains a matrix of full rank `card Y`. -/
def IsOneAGeneric {K X Y Z : Type*} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
    (T : Cslib.Tensor K X Y Z) : Prop :=
  Fintype.card Y = Fintype.card Z ∧ ∃ α : X → K, (sliceA T α).rank = Fintype.card Y

/-- Constructor for `IsOneAGeneric`. -/
theorem isOneAGeneric_mk {K X Y Z : Type*} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
    {T : Cslib.Tensor K X Y Z} (hcard : Fintype.card Y = Fintype.card Z)
    (α : X → K) (hα : (sliceA T α).rank = Fintype.card Y) : IsOneAGeneric T :=
  ⟨hcard, α, hα⟩

/-- A `1_A`-generic tensor has equal `B`- and `C`-dimensions. -/
theorem IsOneAGeneric.card_eq {K X Y Z : Type*} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
    {T : Cslib.Tensor K X Y Z} (h : IsOneAGeneric T) :
    Fintype.card Y = Fintype.card Z :=
  h.1

/-- A `1_A`-generic tensor admits a full-rank `A`-slice. -/
theorem IsOneAGeneric.exists_slice_full_rank {K X Y Z : Type*} [Field K]
    [Fintype X] [Fintype Y] [Fintype Z] {T : Cslib.Tensor K X Y Z} (h : IsOneAGeneric T) :
    ∃ α : X → K, (sliceA T α).rank = Fintype.card Y :=
  h.2

/-- Exact multiplicativity of matrix rank under Kronecker product when the right factor is square
and full-rank (invertible). -/
theorem rank_kronecker_of_right_full {K l m n : Type*} [Field K]
    [Finite l] [Fintype m] [Fintype n]
    (A : Matrix l m K) (B : Matrix n n K) (hB : B.rank = Fintype.card n) :
    (A ⊗ₖ B).rank = A.rank * Fintype.card n := by
  classical
  have hBunit : IsUnit B := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    have hker : Module.finrank K (LinearMap.ker B.mulVecLin) = 0 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
      rw [Module.finrank_fintype_fun_eq_card] at hrn
      have hr : Module.finrank K (LinearMap.range B.mulVecLin) = Fintype.card n := hB
      omega
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker)
  obtain ⟨Binv, hBinv⟩ := hBunit.exists_right_inv
  have hle : (A ⊗ₖ B).rank ≤ A.rank * Fintype.card n := by
    have h1 : A ⊗ₖ B = (A ⊗ₖ (1 : Matrix n n K)) * ((1 : Matrix m m K) ⊗ₖ B) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [h1]
    refine (Matrix.rank_mul_le_left _ _).trans ?_
    let r := A.rank
    have hfin : Module.finrank K (LinearMap.range A.mulVecLin) = r := rfl
    let b := Module.finBasis K (LinearMap.range A.mulVecLin)
    have hcol_mem : ∀ j : m, A.col j ∈ LinearMap.range A.mulVecLin := fun j =>
      ⟨Pi.single j 1, by ext i; simp [Matrix.mulVec_single, Matrix.col]⟩
    let C : Matrix l (Fin r) K := Matrix.of fun i k => (b (Fin.cast hfin.symm k)).1 i
    let D : Matrix (Fin r) m K := Matrix.of fun k j =>
      b.repr ⟨A.col j, hcol_mem j⟩ (Fin.cast hfin.symm k)
    have hCD : A = C * D := by
      ext i j
      have hcol : A.col j = ∑ k : Fin r,
          (b.repr ⟨A.col j, hcol_mem j⟩ (Fin.cast hfin.symm k)) •
            (b (Fin.cast hfin.symm k)).1 := by
        have hsum := b.sum_repr ⟨A.col j, hcol_mem j⟩
        have hval : (∑ k, b.repr ⟨A.col j, hcol_mem j⟩ k • (b k).1) = A.col j := by
          have := congrArg Subtype.val hsum
          simpa only [Submodule.coe_sum, Submodule.coe_smul] using this
        exact hval.symm.trans (Fintype.sum_equiv (finCongr hfin) _ _ fun k => by simp)
      have hi := congrFun hcol i
      simp only [Matrix.col_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
      rw [hi, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => by
        simp only [C, D, Matrix.of_apply]
        ring
    have hfac : A ⊗ₖ (1 : Matrix n n K) =
        (C ⊗ₖ (1 : Matrix n n K)) * (D ⊗ₖ (1 : Matrix n n K)) := by
      rw [← Matrix.mul_kronecker_mul, ← hCD, Matrix.one_mul]
    rw [hfac]
    calc ((C ⊗ₖ (1 : Matrix n n K)) * (D ⊗ₖ (1 : Matrix n n K))).rank
        ≤ (C ⊗ₖ (1 : Matrix n n K)).rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card (Fin r × n) := Matrix.rank_le_card_width _
      _ = r * Fintype.card n := by simp [Fintype.card_prod]
  have hge : A.rank * Fintype.card n ≤ (A ⊗ₖ B).rank := by
    have h1 : A ⊗ₖ (1 : Matrix n n K) = (A ⊗ₖ B) * ((1 : Matrix m m K) ⊗ₖ Binv) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hBinv]
    suffices hA1 : A.rank * Fintype.card n ≤ (A ⊗ₖ (1 : Matrix n n K)).rank by
      exact hA1.trans (h1 ▸ Matrix.rank_mul_le_left _ _)
    -- Extract a nonzero `A.rank × A.rank` minor of `A`, then take its Kronecker product with `1`.
    obtain ⟨f, g, hdet⟩ := (le_rank_iff_exists_det_submatrix_ne_zero (A := A)
      (p := A.rank)).mp le_rfl
    let M : Matrix (Fin A.rank × n) (Fin A.rank × n) K :=
      (A ⊗ₖ (1 : Matrix n n K)).submatrix (fun p => (f p.1, p.2)) (fun q => (g q.1, q.2))
    have hM_eq : M = (A.submatrix f g) ⊗ₖ (1 : Matrix n n K) := by
      ext p q
      simp [M, Matrix.kroneckerMap_apply]
    have hM_det : M.det ≠ 0 := by
      rw [hM_eq, Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one]
      exact pow_ne_zero _ hdet
    let e : Fin (A.rank * Fintype.card n) ≃ Fin A.rank × n :=
      (finCongr (by simp [Fintype.card_prod])).trans (Fintype.equivFin (Fin A.rank × n)).symm
    have hsub_det : ((A ⊗ₖ (1 : Matrix n n K)).submatrix
        (fun i => (f (e i).1, (e i).2)) (fun j => (g (e j).1, (e j).2))).det ≠ 0 := by
      have hre : (A ⊗ₖ (1 : Matrix n n K)).submatrix
          (fun i => (f (e i).1, (e i).2)) (fun j => (g (e j).1, (e j).2)) =
          M.reindex e.symm e.symm := by
        ext i j; simp [M]
      rw [hre, Matrix.det_reindex_self]
      exact hM_det
    refine (le_rank_iff_exists_det_submatrix_ne_zero (A := A ⊗ₖ (1 : Matrix n n K))
      (p := A.rank * Fintype.card n)).mpr ?_
    exact ⟨⟨fun i => (f (e i).1, (e i).2), fun i j h => e.injective (Prod.ext
        (f.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2)⟩,
      ⟨fun i => (g (e i).1, (e i).2), fun i j h => e.injective (Prod.ext
        (g.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2)⟩, hsub_det⟩
  exact le_antisymm hle hge

/-- The Kronecker product of two `1_A`-generic tensors is `1_A`-generic. -/
theorem isOneAGeneric_tprod {K X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*} [Field K]
    [Fintype X₁] [Fintype Y₁] [Fintype Z₁] [Fintype X₂] [Fintype Y₂] [Fintype Z₂]
    {T₁ : Cslib.Tensor K X₁ Y₁ Z₁} {T₂ : Cslib.Tensor K X₂ Y₂ Z₂}
    (h₁ : IsOneAGeneric T₁) (h₂ : IsOneAGeneric T₂) :
    IsOneAGeneric (tprod T₁ T₂) := by
  classical
  rcases h₁ with ⟨hc1, α1, hα1⟩
  rcases h₂ with ⟨hc2, α2, hα2⟩
  refine ⟨by simp [Fintype.card_prod, hc1, hc2], fun x => α1 x.1 * α2 x.2, ?_⟩
  have hslice : sliceA (tprod T₁ T₂) (fun x => α1 x.1 * α2 x.2) =
      sliceA T₁ α1 ⊗ₖ sliceA T₂ α2 := by
    ext ⟨y1, y2⟩ ⟨z1, z2⟩
    simp only [sliceA_apply, tprod_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun x1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x2 _ => by ring
  rw [hslice]
  let e2 : Y₂ ≃ Z₂ := Fintype.equivOfCardEq hc2
  have hB2 : ((sliceA T₂ α2).reindex (Equiv.refl Y₂) e2.symm).rank = Fintype.card Y₂ := by
    rw [Matrix.rank_reindex, hα2]
  have hre : (sliceA T₁ α1 ⊗ₖ sliceA T₂ α2).reindex (Equiv.refl (Y₁ × Y₂))
      (Equiv.prodCongr (Equiv.refl Z₁) e2.symm) =
      sliceA T₁ α1 ⊗ₖ (sliceA T₂ α2).reindex (Equiv.refl Y₂) e2.symm := by
    ext ⟨y1, y2⟩ ⟨z1, y2'⟩; simp [Matrix.kroneckerMap_apply]
  calc (sliceA T₁ α1 ⊗ₖ sliceA T₂ α2).rank
      = ((sliceA T₁ α1 ⊗ₖ sliceA T₂ α2).reindex (Equiv.refl (Y₁ × Y₂))
          (Equiv.prodCongr (Equiv.refl Z₁) e2.symm)).rank := (Matrix.rank_reindex _ _ _).symm
    _ = (sliceA T₁ α1 ⊗ₖ (sliceA T₂ α2).reindex (Equiv.refl Y₂) e2.symm).rank := by rw [hre]
    _ = (sliceA T₁ α1).rank * Fintype.card Y₂ := rank_kronecker_of_right_full _ _ hB2
    _ = Fintype.card (Y₁ × Y₂) := by rw [hα1, Fintype.card_prod]

/-- Every Kronecker power `tpow k T` of a `1_A`-generic tensor is `1_A`-generic. -/
theorem isOneAGeneric_tpow {K X Y Z : Type*} [Field K]
    [Fintype X] [Fintype Y] [Fintype Z]
    {T : Cslib.Tensor K X Y Z} (hT : IsOneAGeneric T) (k : ℕ) :
    IsOneAGeneric (tpow k T) := by
  classical
  induction k with
  | zero =>
    refine ⟨by simp, fun _ => 1, ?_⟩
    let e0 : (Fin 0 → Y) ≃ (Fin 0 → Z) := Fintype.equivOfCardEq (by simp)
    have h1 : (sliceA (tpow 0 T) (fun _ => (1 : K))).reindex (Equiv.refl _) e0.symm = 1 := by
      ext y y'
      have hy : y = y' := Subsingleton.elim y y'
      subst hy
      simp [sliceA_apply, tpow_apply]
    rw [← Matrix.rank_reindex (Equiv.refl _) e0.symm, h1, Matrix.rank_one]
  | succ k ih =>
    have hprod := isOneAGeneric_tprod hT ih
    rcases hprod with ⟨_, α, hα⟩
    let eX : (Fin (k + 1) → X) ≃ (X × (Fin k → X)) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun ⟨x0, f⟩ => Fin.cons x0 f
        left_inv := fun f => by funext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨_, _⟩ => rfl }
    let eY : (Fin (k + 1) → Y) ≃ (Y × (Fin k → Y)) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun ⟨y0, f⟩ => Fin.cons y0 f
        left_inv := fun f => by funext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨_, _⟩ => rfl }
    let eZ : (Fin (k + 1) → Z) ≃ (Z × (Fin k → Z)) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun ⟨z0, f⟩ => Fin.cons z0 f
        left_inv := fun f => by funext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨_, _⟩ => rfl }
    refine ⟨by simp [hT.1], fun x => α (eX x), ?_⟩
    have hre : (sliceA (tpow (k + 1) T) (fun x => α (eX x))).reindex eY eZ =
        sliceA (tprod T (tpow k T)) α := by
      ext y z
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, sliceA_apply]
      refine Fintype.sum_equiv eX _ _ fun x => ?_
      simp [tpow_apply, tprod_apply, Fin.prod_univ_succ, eX, eY, eZ]
    calc (sliceA (tpow (k + 1) T) (fun x => α (eX x))).rank
        = ((sliceA (tpow (k + 1) T) (fun x => α (eX x))).reindex eY eZ).rank :=
            (Matrix.rank_reindex _ _ _).symm
      _ = (sliceA (tprod T (tpow k T)) α).rank := by rw [hre]
      _ = Fintype.card (Y × (Fin k → Y)) := hα
      _ = Fintype.card (Fin (k + 1) → Y) := (Fintype.card_congr eY).symm

/-- **Propagation of Koszul flattening border-rank lower bounds under Kronecker products**:
if `S₁ : Cslib.Tensor ℂ (Fin m) Y₁' Z₁'` is a restriction of `T₁` and `T₂` is `1_A`-generic with
`card Y₂ = card Z₂`, then
`(koszulFlattening p S₁).rank * card Y₂ ≤ borderRank (tprod T₁ T₂) * (m - 1).choose p`. -/
theorem koszul_borderRank_tprod_lower_bound {X₁ Y₁ Z₁ Y₁' Z₁' X₂ Y₂ Z₂ : Type*} {m : ℕ}
    [Fintype X₁] [Fintype Y₁] [Fintype Z₁] [Fintype Y₁'] [Finite Z₁']
    [Fintype X₂] [Fintype Y₂] [Fintype Z₂]
    {T₁ : Cslib.Tensor ℂ X₁ Y₁ Z₁} {S₁ : Cslib.Tensor ℂ (Fin m) Y₁' Z₁'}
    (hS₁ : IsRestriction S₁ T₁) {T₂ : Cslib.Tensor ℂ X₂ Y₂ Z₂}
    (hgen : IsOneAGeneric T₂) (p : ℕ) :
    (koszulFlattening p S₁).rank * Fintype.card Y₂ ≤
      borderRank (tprod T₁ T₂) * (m - 1).choose p := by
  classical
  cases nonempty_fintype Z₁'
  rcases hgen with ⟨hcard, α, hα⟩
  -- Build the contracted tensor `S : Cslib.Tensor ℂ (Fin m) (Y₁' × Y₂) (Z₁' × Z₂)`.
  let S : Cslib.Tensor ℂ (Fin m) (Y₁' × Y₂) (Z₁' × Z₂) :=
    fun i y z => S₁ i y.1 z.1 * sliceA T₂ α y.2 z.2
  have hS_rest : IsRestriction S (tprod T₁ T₂) := by
    let S₂ : Cslib.Tensor ℂ (Fin 1) Y₂ Z₂ := fun _ y z => sliceA T₂ α y z
    have hS₂_rest : IsRestriction S₂ T₂ := by
      refine ⟨Matrix.of fun x _ => α x, 1, 1, ?_⟩
      funext _ y z
      simp [S₂, sliceA, restrict, Matrix.one_apply]
    have hprod : IsRestriction (tprod S₁ S₂) (tprod T₁ T₂) := hS₁.tprod hS₂_rest
    let eA : Fin m × Fin 1 ≃ Fin m := Equiv.prodUnique (Fin m) (Fin 1)
    have hS_eq : S = reindex eA (Equiv.refl _) (Equiv.refl _) (tprod S₁ S₂) := by
      funext i y z
      simp [S, S₂, reindex, eA]
    rw [hS_eq]
    exact (isRestriction_reindex eA (Equiv.refl _) (Equiv.refl _) _).trans hprod
  have hlb := koszul_borderRank_lower_bound hS_rest p
  -- Identify `koszulFlattening p S` as a reindexing of `koszulFlattening p S₁ ⊗ₖ (sliceA T₂ α)ᵀ`.
  let eYZ : Y₂ ≃ Z₂ := Fintype.equivOfCardEq hcard
  let B : Matrix Y₂ Y₂ ℂ := (sliceA T₂ α).submatrix id eYZ
  have hB_rk : B.rank = Fintype.card Y₂ := by
    have hre : B = (sliceA T₂ α).reindex (Equiv.refl Y₂) eYZ.symm := by
      ext y₁ y₂; simp [B]
    rw [hre, Matrix.rank_reindex, hα]
  have hBT_rk : Bᵀ.rank = Fintype.card Y₂ := by
    rw [Matrix.rank_transpose, hB_rk]
  let eRow : (ExtIdx m (p + 1) × (Z₁' × Z₂)) ≃ (ExtIdx m (p + 1) × Z₁') × Y₂ :=
    (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr (Equiv.refl _) eYZ.symm)
  let eCol : (ExtIdx m p × (Y₁' × Y₂)) ≃ (ExtIdx m p × Y₁') × Y₂ :=
    (Equiv.prodAssoc _ _ _).symm
  have hmat : (koszulFlattening p S).reindex eRow eCol = koszulFlattening p S₁ ⊗ₖ Bᵀ := by
    ext ⟨⟨t, z₁⟩, y₂⟩ ⟨⟨s, y₁⟩, y₂'⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, koszulFlattening, Matrix.of_apply,
      Matrix.kroneckerMap_apply, Matrix.transpose_apply, B, S, eRow, eCol, Equiv.symm_trans_apply,
      Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.refl_apply,
      Equiv.symm_symm, Equiv.prodAssoc_apply, Prod.map_apply, id_eq]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hrk_eq : (koszulFlattening p S).rank = (koszulFlattening p S₁).rank * Fintype.card Y₂ := by
    calc (koszulFlattening p S).rank
        = ((koszulFlattening p S).reindex eRow eCol).rank := (Matrix.rank_reindex _ _ _).symm
      _ = (koszulFlattening p S₁ ⊗ₖ Bᵀ).rank := by rw [hmat]
      _ = (koszulFlattening p S₁).rank * Fintype.card Y₂ :=
            rank_kronecker_of_right_full _ Bᵀ hBT_rk
  rwa [hrk_eq] at hlb

end OneAGenericity

end CslibFrontier.Foundations.LinearAlgebra.Tensor
