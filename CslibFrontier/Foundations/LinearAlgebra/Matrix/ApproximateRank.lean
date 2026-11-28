module

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.NonnegRank
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate Rank, PSD Rank, and Perturbed-Identity Rank Lower Bounds

This module defines entrywise `ε`-approximation of real matrices, approximate real rank,
approximate nonnegative rank, complex positive semidefinite (PSD) factorizations, PSD rank, and
approximate PSD rank, and establishes their fundamental inequalities together with Alon's lower
bound on the rank of perturbed identity matrices via Hadamard powering and the trace–Frobenius
inequality.

## Main definitions

* `CslibFrontier.Matrix.IsApproxMatrix`: entrywise `ε`-approximation `|M' x y - M x y| ≤ ε`.
* `CslibFrontier.Matrix.approxRank`: `ε`-approximate real rank `rk_ε(M)`.
* `CslibFrontier.Matrix.approxNonnegRank`: `ε`-approximate nonnegative rank `rk⁺_ε(M)`.
* `CslibFrontier.Matrix.HasPsdFactorization`, `CslibFrontier.Matrix.psdRank`,
  `CslibFrontier.Matrix.approxPsdRank`: complex PSD factorizations, PSD rank, and approximate PSD
  rank.
* `CslibFrontier.Matrix.entryPow`: entrywise (Hadamard) `k`-th power of a real matrix.

## Main results

* `CslibFrontier.Matrix.psdRank_le_nonnegRank`,
  `CslibFrontier.Matrix.approxPsdRank_le_approxNonnegRank`: PSD rank is at most nonnegative rank.
* `CslibFrontier.Matrix.rank_le_psdRank_sq`,
  `CslibFrontier.Matrix.approxRank_le_approxPsdRank_sq`: real rank is at most squared PSD rank.
* `CslibFrontier.Matrix.nonnegRank_add_le`, `CslibFrontier.Matrix.psdRank_add_le`:
  subadditivity of nonnegative rank and PSD rank.
* `CslibFrontier.Matrix.trace_sq_le_rank_mul_trace_mul_transpose`:
  `(tr A)² ≤ rk(A) · tr(A Aᵀ)` for every real square matrix `A`.
* `CslibFrontier.Matrix.rank_entryPow_le_choose`:
  `rk(M^{∘ k}) ≤ (rk(M) + k - 1).choose k`.
* `CslibFrontier.Matrix.rank_ge_of_diag_one_offDiag_le`:
  rank lower bound `Ω(log₂ N / (θ² log₂(1 / θ)))` for any `N × N` real matrix with unit diagonal
  and off-diagonal entries bounded in magnitude by `θ ∈ [1 / √N, 7 / 8]`.
* `CslibFrontier.Matrix.approxRank_identity_lower_bound`:
  approximate-rank lower bound `rk_ε(I_{2^n}) ≥ c n / (ε² log₂(1 / ε))` for `2^(-n/2) ≤ ε ≤ 1/4`.
-/

public section

open Cslib Matrix Finset
open scoped ComplexOrder

namespace CslibFrontier.Matrix

section Definitions

variable {X Y X' Y' : Type*}

/-- Entrywise `ε`-approximation of real matrices: `|M' x y - M x y| ≤ ε` for all entries. -/
@[expose] def IsApproxMatrix (ε : ℝ) (M M' : Matrix X Y ℝ) : Prop :=
  ∀ x y, |M' x y - M x y| ≤ ε

theorem isApproxMatrix_refl {ε : ℝ} (hε : 0 ≤ ε) (M : Matrix X Y ℝ) :
    IsApproxMatrix ε M M := fun _ _ => by simpa using hε

theorem IsApproxMatrix.mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {M M' : Matrix X Y ℝ}
    (h : IsApproxMatrix ε₁ M M') : IsApproxMatrix ε₂ M M' :=
  fun x y => (h x y).trans hε

theorem IsApproxMatrix.submatrix {ε : ℝ} {M M' : Matrix X Y ℝ} (h : IsApproxMatrix ε M M')
    (f : X' → X) (g : Y' → Y) :
    IsApproxMatrix ε (M.submatrix f g) (M'.submatrix f g) :=
  fun x y => h (f x) (g y)

theorem IsApproxMatrix.add {ε₁ ε₂ : ℝ} {M₁ M₁' M₂ M₂' : Matrix X Y ℝ}
    (h₁ : IsApproxMatrix ε₁ M₁ M₁') (h₂ : IsApproxMatrix ε₂ M₂ M₂') :
    IsApproxMatrix (ε₁ + ε₂) (M₁ + M₂) (M₁' + M₂') := by
  intro x y
  have hrew : (M₁' + M₂') x y - (M₁ + M₂) x y =
      (M₁' x y - M₁ x y) + (M₂' x y - M₂ x y) := by
    simp only [Matrix.add_apply]; ring
  rw [hrew]
  exact (abs_add_le _ _).trans (add_le_add (h₁ x y) (h₂ x y))

/-- The `ε`-approximate rank `rk_ε(M)` of a real matrix `M`: the minimum rank among all real
matrices entrywise `ε`-close to `M`. -/
noncomputable def approxRank [Fintype Y] (ε : ℝ) (M : Matrix X Y ℝ) : ℕ∞ :=
  ⨅ M' : {M' : Matrix X Y ℝ // IsApproxMatrix ε M M'}, (M'.1.rank : ℕ∞)

theorem approxRank_le_rank [Fintype Y] {ε : ℝ} {M M' : Matrix X Y ℝ}
    (h : IsApproxMatrix ε M M') : approxRank ε M ≤ M'.rank :=
  ENat.iInf_subtype_natCast_le h

theorem le_approxRank_iff [Fintype Y] {ε : ℝ} {M : Matrix X Y ℝ} {k : ℕ∞} :
    k ≤ approxRank ε M ↔ ∀ M', IsApproxMatrix ε M M' → k ≤ M'.rank :=
  ENat.le_iInf_subtype_natCast_iff

theorem approxRank_le_iff [Fintype Y] {ε : ℝ} {M : Matrix X Y ℝ} {r : ℕ} :
    approxRank ε M ≤ r ↔ ∃ M', IsApproxMatrix ε M M' ∧ M'.rank ≤ r :=
  ENat.iInf_subtype_natCast_le_natCast_iff

theorem approxRank_ne_top [Fintype Y] {ε : ℝ} (hε : 0 ≤ ε) (M : Matrix X Y ℝ) :
    approxRank ε M ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top M.rank) (approxRank_le_rank (isApproxMatrix_refl hε M))

theorem approxRank_anti [Fintype Y] {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (M : Matrix X Y ℝ) :
    approxRank ε₂ M ≤ approxRank ε₁ M :=
  ENat.iInf_subtype_natCast_mono fun _ h => h.mono hε

/-- The `ε`-approximate nonnegative rank `rk⁺_ε(M)` of a real matrix `M`: the minimum nonnegative
rank among all real matrices entrywise `ε`-close to `M`. -/
noncomputable def approxNonnegRank (ε : ℝ) (M : Matrix X Y ℝ) : ℕ∞ :=
  ⨅ M' : {M' : Matrix X Y ℝ // IsApproxMatrix ε M M'}, M'.1.nonnegRank

theorem approxNonnegRank_le_nonnegRank {ε : ℝ} {M M' : Matrix X Y ℝ}
    (h : IsApproxMatrix ε M M') : approxNonnegRank ε M ≤ M'.nonnegRank :=
  ENat.iInf_subtype_le h

theorem le_approxNonnegRank_iff {ε : ℝ} {M : Matrix X Y ℝ} {k : ℕ∞} :
    k ≤ approxNonnegRank ε M ↔ ∀ M', IsApproxMatrix ε M M' → k ≤ M'.nonnegRank :=
  ENat.le_iInf_subtype_iff

theorem approxNonnegRank_le_iff {ε : ℝ} {M : Matrix X Y ℝ} {r : ℕ} :
    approxNonnegRank ε M ≤ r ↔ ∃ M', IsApproxMatrix ε M M' ∧ M'.nonnegRank ≤ r :=
  ENat.iInf_subtype_le_natCast_iff

theorem approxRank_le_approxNonnegRank [Fintype Y] (ε : ℝ) (M : Matrix X Y ℝ) :
    approxRank ε M ≤ approxNonnegRank ε M :=
  le_iInf fun ⟨M', hM'⟩ => (approxRank_le_rank hM').trans M'.rank_le_nonnegRank

theorem approxNonnegRank_ne_top [Finite X] {ε : ℝ} (hε : 0 ≤ ε) {M : Matrix X Y ℝ}
    (hM : ∀ x y, 0 ≤ M x y) : approxNonnegRank ε M ≠ ⊤ := by
  have hfin : M.nonnegRank ≠ ⊤ := Matrix.nonnegRank_ne_top_iff.mpr hM
  exact ne_top_of_le_ne_top hfin (approxNonnegRank_le_nonnegRank (isApproxMatrix_refl hε M))

theorem approxNonnegRank_submatrix_le (ε : ℝ) (M : Matrix X Y ℝ) (f : X' → X) (g : Y' → Y) :
    approxNonnegRank ε (M.submatrix f g) ≤ approxNonnegRank ε M :=
  le_iInf fun ⟨M', hM'⟩ =>
    (approxNonnegRank_le_nonnegRank (hM'.submatrix f g)).trans (M'.nonnegRank_submatrix_le f g)

theorem nonnegRank_add_le (M₁ M₂ : Matrix X Y ℝ) :
    (M₁ + M₂).nonnegRank ≤ M₁.nonnegRank + M₂.nonnegRank := by
  cases h₁ : M₁.nonnegRank using ENat.recTopCoe with
  | top => simp
  | coe r₁ =>
    cases h₂ : M₂.nonnegRank using ENat.recTopCoe with
    | top => simp
    | coe r₂ =>
      obtain ⟨T₁, U₁, hT₁, hU₁, hM₁⟩ := Matrix.nonnegRank_le_iff.mp h₁.le
      obtain ⟨T₂, U₂, hT₂, hU₂, hM₂⟩ := Matrix.nonnegRank_le_iff.mp h₂.le
      have hfac : (M₁ + M₂).HasNonnegFactorization (Fin r₁ ⊕ Fin r₂) := by
        refine ⟨Matrix.of fun i k => Sum.elim (T₁ i) (T₂ i) k,
          Matrix.of fun k j => Sum.elim (fun a => U₁ a j) (fun b => U₂ b j) k,
          fun i k => by cases k <;> simp [hT₁, hT₂],
          fun k j => by cases k <;> simp [hU₁, hU₂], ?_⟩
        ext i j
        simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl,
          Sum.elim_inr, Matrix.add_apply, ← hM₁, ← hM₂]
      calc (M₁ + M₂).nonnegRank ≤ Fintype.card (Fin r₁ ⊕ Fin r₂) := hfac.nonnegRank_le
        _ = (r₁ : ℕ∞) + (r₂ : ℕ∞) := by simp

theorem approxNonnegRank_add_le {ε₁ ε₂ : ℝ} (M₁ M₂ : Matrix X Y ℝ) :
    approxNonnegRank (ε₁ + ε₂) (M₁ + M₂) ≤
      approxNonnegRank ε₁ M₁ + approxNonnegRank ε₂ M₂ := by
  cases h₁ : approxNonnegRank ε₁ M₁ using ENat.recTopCoe with
  | top => simp
  | coe r₁ =>
    cases h₂ : approxNonnegRank ε₂ M₂ using ENat.recTopCoe with
    | top => simp
    | coe r₂ =>
      obtain ⟨M₁', hM₁', hr₁⟩ := approxNonnegRank_le_iff.mp h₁.le
      obtain ⟨M₂', hM₂', hr₂⟩ := approxNonnegRank_le_iff.mp h₂.le
      calc approxNonnegRank (ε₁ + ε₂) (M₁ + M₂)
          ≤ (M₁' + M₂').nonnegRank := approxNonnegRank_le_nonnegRank (hM₁'.add hM₂')
        _ ≤ M₁'.nonnegRank + M₂'.nonnegRank := nonnegRank_add_le M₁' M₂'
        _ ≤ (r₁ : ℕ∞) + (r₂ : ℕ∞) := add_le_add hr₁ hr₂

/-- A rank-`d` complex PSD factorization of a real matrix `M`: families `A x`, `B y` of `d × d`
complex positive semidefinite matrices satisfying `M x y = tr(A x * B y)`. -/
@[expose] def HasPsdFactorization (M : Matrix X Y ℝ) (d : ℕ) : Prop :=
  ∃ (A : X → Matrix (Fin d) (Fin d) ℂ) (B : Y → Matrix (Fin d) (Fin d) ℂ),
    (∀ x, (A x).PosSemidef) ∧ (∀ y, (B y).PosSemidef) ∧
    (∀ x y, (M x y : ℂ) = (A x * B y).trace)

/-- The complex PSD rank `rk^psd(M)` of a real matrix `M`: the minimum `d` for which `M` admits
a rank-`d` complex PSD factorization, or `⊤` if none exists. -/
noncomputable def psdRank (M : Matrix X Y ℝ) : ℕ∞ :=
  ⨅ d : {d : ℕ // HasPsdFactorization M d}, (d.1 : ℕ∞)

/-- The `ε`-approximate PSD rank `rk^psd_ε(M)` of a real matrix `M`: the minimum PSD rank among
all real matrices entrywise `ε`-close to `M`. -/
noncomputable def approxPsdRank (ε : ℝ) (M : Matrix X Y ℝ) : ℕ∞ :=
  ⨅ M' : {M' : Matrix X Y ℝ // IsApproxMatrix ε M M'}, psdRank M'.1

theorem HasPsdFactorization.of_le {M : Matrix X Y ℝ} {d d' : ℕ} (hdd' : d ≤ d')
    (h : HasPsdFactorization M d) : HasPsdFactorization M d' := by
  classical
  obtain ⟨A, B, hA, hB, hM⟩ := h
  let pad (C : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d') (Fin d') ℂ :=
    Matrix.of fun i j =>
      if hi : i.1 < d then if hj : j.1 < d then C ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0
  have hpad_psd : ∀ C : Matrix (Fin d) (Fin d) ℂ, C.PosSemidef → (pad C).PosSemidef := by
    intro C hC
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, pad, Matrix.of_apply]
      by_cases hi : i.1 < d <;> by_cases hj : j.1 < d <;> simp [hi, hj]
      have hH := congr_fun (congr_fun hC.1 ⟨i.1, hi⟩) ⟨j.1, hj⟩
      simpa [Matrix.conjTranspose_apply] using hH
    · let w : Fin d → ℂ := fun i => v (Fin.castLE hdd' i)
      have heq : star v ⬝ᵥ (pad C).mulVec v = star w ⬝ᵥ C.mulVec w := by
        simp only [dotProduct, Matrix.mulVec, pad, Matrix.of_apply, Pi.star_apply, w]
        have hsum : ∀ i : Fin d',
            (∑ j : Fin d', (if hi : i.1 < d then
                if hj : j.1 < d then C ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0) * v j) =
            if hi : i.1 < d then
              ∑ j : Fin d, C ⟨i.1, hi⟩ j * v (Fin.castLE hdd' j)
            else 0 := by
          intro i
          by_cases hi : i.1 < d
          · simp only [hi, dite_true]
            have hfilt : ∑ j : Fin d',
                (if hj : j.1 < d then C ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0) * v j =
                ∑ j ∈ Finset.univ.filter (fun j : Fin d' => j.1 < d),
                  (if hj : j.1 < d then C ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0) * v j := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases hj : j.1 < d <;> simp [hj]
            rw [hfilt]
            refine (Finset.sum_bij (fun j _ => Fin.castLE hdd' j)
              (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
              (fun _ _ _ _ h => Fin.castLE_injective hdd' h)
              (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun j _ => by simp [Fin.castLE])).symm
          · simp [hi]
        simp_rw [hsum]
        have hfilt2 : ∑ i : Fin d',
            star (v i) * (if hi : i.1 < d then
              ∑ j : Fin d, C ⟨i.1, hi⟩ j * v (Fin.castLE hdd' j) else 0) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin d' => i.1 < d),
              star (v i) * (if hi : i.1 < d then
                ∑ j : Fin d, C ⟨i.1, hi⟩ j * v (Fin.castLE hdd' j) else 0) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : i.1 < d <;> simp [hi]
        rw [hfilt2]
        refine Finset.sum_bij (fun i _ => Fin.castLE hdd' i)
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
          (fun _ _ _ _ h => Fin.castLE_injective hdd' h)
          (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun i _ => by simp [Fin.castLE]) |>.symm
      rw [heq]
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC).2 w
  refine ⟨fun x => pad (A x), fun y => pad (B y),
    fun x => hpad_psd (A x) (hA x), fun y => hpad_psd (B y) (hB y), fun x y => ?_⟩
  rw [hM x y]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pad, Matrix.of_apply]
  have htr : ∑ i : Fin d', ∑ k : Fin d',
      (if hi : i.1 < d then if hk : k.1 < d then A x ⟨i.1, hi⟩ ⟨k.1, hk⟩ else 0 else 0) *
      (if hk : k.1 < d then if hi : i.1 < d then B y ⟨k.1, hk⟩ ⟨i.1, hi⟩ else 0 else 0) =
      ∑ i : Fin d, ∑ k : Fin d, A x i k * B y k i := by
    have hinner : ∀ i : Fin d',
        (∑ k : Fin d',
          (if hi : i.1 < d then if hk : k.1 < d then A x ⟨i.1, hi⟩ ⟨k.1, hk⟩ else 0 else 0) *
          (if hk : k.1 < d then if hi : i.1 < d then B y ⟨k.1, hk⟩ ⟨i.1, hi⟩ else 0 else 0)) =
        if hi : i.1 < d then ∑ k : Fin d, A x ⟨i.1, hi⟩ k * B y k ⟨i.1, hi⟩ else 0 := by
      intro i
      by_cases hi : i.1 < d
      · simp only [hi, dite_true]
        have hf : ∑ k : Fin d',
            (if hk : k.1 < d then A x ⟨i.1, hi⟩ ⟨k.1, hk⟩ else 0) *
            (if hk : k.1 < d then B y ⟨k.1, hk⟩ ⟨i.1, hi⟩ else 0) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin d' => k.1 < d),
              (if hk : k.1 < d then A x ⟨i.1, hi⟩ ⟨k.1, hk⟩ else 0) *
              (if hk : k.1 < d then B y ⟨k.1, hk⟩ ⟨i.1, hi⟩ else 0) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : k.1 < d <;> simp [hk]
        rw [hf]
        refine Finset.sum_bij (fun k _ => Fin.castLE hdd' k)
          (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
          (fun _ _ _ _ h => Fin.castLE_injective hdd' h)
          (fun k hk => ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun k _ => by simp [Fin.castLE]) |>.symm
      · simp [hi]
    simp_rw [hinner]
    have hf2 : ∑ i : Fin d',
        (if hi : i.1 < d then ∑ k : Fin d, A x ⟨i.1, hi⟩ k * B y k ⟨i.1, hi⟩ else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin d' => i.1 < d),
          (if hi : i.1 < d then ∑ k : Fin d, A x ⟨i.1, hi⟩ k * B y k ⟨i.1, hi⟩ else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.1 < d <;> simp [hi]
    rw [hf2]
    refine Finset.sum_bij (fun i _ => Fin.castLE hdd' i)
      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun _ _ _ _ h => Fin.castLE_injective hdd' h)
      (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun i _ => by simp [Fin.castLE]) |>.symm
  exact htr.symm

theorem HasPsdFactorization.psdRank_le {M : Matrix X Y ℝ} {d : ℕ}
    (h : HasPsdFactorization M d) : psdRank M ≤ d :=
  iInf_le (fun w : {d : ℕ // HasPsdFactorization M d} => (w.1 : ℕ∞)) ⟨d, h⟩

theorem le_psdRank_iff {M : Matrix X Y ℝ} {k : ℕ∞} :
    k ≤ psdRank M ↔ ∀ d, HasPsdFactorization M d → k ≤ d := by
  simp [psdRank, le_iInf_iff, Subtype.forall]

theorem psdRank_le_iff {M : Matrix X Y ℝ} {d : ℕ} :
    psdRank M ≤ d ↔ HasPsdFactorization M d := by
  refine ⟨fun h => ?_, fun h => h.psdRank_le⟩
  obtain ⟨⟨s, hs⟩, hsd⟩ := ENat.iInf_natCast_le_natCast_iff.mp h
  exact hs.of_le hsd

theorem HasPsdFactorization.nonneg {M : Matrix X Y ℝ} {d : ℕ}
    (h : HasPsdFactorization M d) (x : X) (y : Y) : 0 ≤ M x y := by
  obtain ⟨A, B, hA, hB, hM⟩ := h
  have htr := (hA x).trace_mul_nonneg (hB y)
  rw [← hM x y] at htr
  exact_mod_cast htr

theorem HasPsdFactorization.submatrix {M : Matrix X Y ℝ} {d : ℕ}
    (h : HasPsdFactorization M d) (f : X' → X) (g : Y' → Y) :
    HasPsdFactorization (M.submatrix f g) d := by
  obtain ⟨A, B, hA, hB, hM⟩ := h
  exact ⟨fun x => A (f x), fun y => B (g y), fun x => hA (f x), fun y => hB (g y),
    fun x y => hM (f x) (g y)⟩

theorem psdRank_submatrix_le (M : Matrix X Y ℝ) (f : X' → X) (g : Y' → Y) :
    psdRank (M.submatrix f g) ≤ psdRank M :=
  le_iInf fun ⟨_, hd⟩ => (hd.submatrix f g).psdRank_le

theorem approxPsdRank_le_psdRank {ε : ℝ} {M M' : Matrix X Y ℝ} (h : IsApproxMatrix ε M M') :
    approxPsdRank ε M ≤ psdRank M' :=
  ENat.iInf_subtype_le h

theorem le_approxPsdRank_iff {ε : ℝ} {M : Matrix X Y ℝ} {k : ℕ∞} :
    k ≤ approxPsdRank ε M ↔ ∀ M', IsApproxMatrix ε M M' → k ≤ psdRank M' :=
  ENat.le_iInf_subtype_iff

theorem approxPsdRank_le_iff {ε : ℝ} {M : Matrix X Y ℝ} {d : ℕ} :
    approxPsdRank ε M ≤ d ↔ ∃ M', IsApproxMatrix ε M M' ∧ HasPsdFactorization M' d := by
  simp_rw [approxPsdRank, ENat.iInf_subtype_le_natCast_iff, psdRank_le_iff]

theorem approxPsdRank_submatrix_le (ε : ℝ) (M : Matrix X Y ℝ) (f : X' → X) (g : Y' → Y) :
    approxPsdRank ε (M.submatrix f g) ≤ approxPsdRank ε M :=
  le_iInf fun ⟨M', hM'⟩ =>
    (approxPsdRank_le_psdRank (hM'.submatrix f g)).trans (psdRank_submatrix_le M' f g)

theorem psdRank_le_nonnegRank (M : Matrix X Y ℝ) : psdRank M ≤ M.nonnegRank := by
  rw [Matrix.le_nonnegRank_iff]
  intro r hr
  obtain ⟨T, U, hT, hU, rfl⟩ := hr
  refine HasPsdFactorization.psdRank_le
    ⟨fun x => Matrix.diagonal (fun k : Fin r => (T x k : ℂ)),
     fun y => Matrix.diagonal (fun k : Fin r => (U k y : ℂ)), ?_, ?_, ?_⟩
  · intro x
    refine Matrix.posSemidef_diagonal_iff.mpr fun k => ?_
    exact_mod_cast hT x k
  · intro y
    refine Matrix.posSemidef_diagonal_iff.mpr fun k => ?_
    exact_mod_cast hU k y
  · intro x y
    simp only [Matrix.mul_apply, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      Complex.ofReal_sum, Complex.ofReal_mul]

theorem approxPsdRank_le_approxNonnegRank (ε : ℝ) (M : Matrix X Y ℝ) :
    approxPsdRank ε M ≤ approxNonnegRank ε M :=
  le_iInf fun ⟨M', hM'⟩ => (approxPsdRank_le_psdRank hM').trans (psdRank_le_nonnegRank M')

theorem approxPsdRank_ne_top [Finite X] {ε : ℝ} (hε : 0 ≤ ε) {M : Matrix X Y ℝ}
    (hM : ∀ x y, 0 ≤ M x y) : approxPsdRank ε M ≠ ⊤ :=
  ne_top_of_le_ne_top (approxNonnegRank_ne_top hε hM) (approxPsdRank_le_approxNonnegRank ε M)

/-- Any real matrix admitting a rank-`d` complex PSD factorization has real rank at most `d ^ 2`. -/
theorem rank_le_sq_of_hasPsdFactorization [Fintype Y] {M : Matrix X Y ℝ} {d : ℕ}
    (h : HasPsdFactorization M d) : M.rank ≤ d ^ 2 := by
  classical
  obtain ⟨A, B, hA, hB, hM⟩ := h
  let T : Matrix X (Fin d × Fin d) ℝ := Matrix.of fun x p =>
    if p.1 < p.2 then (A x p.1 p.2).re
    else if p.2 < p.1 then (A x p.2 p.1).im
    else (A x p.1 p.1).re
  let U : Matrix (Fin d × Fin d) Y ℝ := Matrix.of fun p y =>
    if p.1 < p.2 then 2 * (B y p.1 p.2).re
    else if p.2 < p.1 then 2 * (B y p.2 p.1).im
    else (B y p.1 p.1).re
  have hTU : T * U = M := by
    ext x y
    have hMre : M x y = ((A x * B y).trace).re := by
      have := congrArg Complex.re (hM x y)
      simpa using this
    rw [hMre, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum, T, U, Matrix.of_apply]
    have hAh : ∀ i j, A x j i = star (A x i j) := fun i j => by
      have := congr_fun (congr_fun (hA x).isHermitian j) i
      simpa [Matrix.conjTranspose_apply] using this.symm
    have hBh : ∀ i j, B y j i = star (B y i j) := fun i j => by
      have := congr_fun (congr_fun (hB y).isHermitian j) i
      simpa [Matrix.conjTranspose_apply] using this.symm
    have hterm : ∀ i j : Fin d,
        (A x i j * B y j i).re =
          (A x i j).re * (B y i j).re + (A x i j).im * (B y i j).im := by
      intro i j
      rw [hBh i j, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have hdiag_im : ∀ i : Fin d, (A x i i).im = 0 := fun i => by
      have := congrArg Complex.im (hAh i i)
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    have hsym_re : ∀ i j : Fin d,
        (A x j i).re * (B y j i).re + (A x j i).im * (B y j i).im =
          (A x i j).re * (B y i j).re + (A x i j).im * (B y i j).im := by
      intro i j
      rw [hAh i j, hBh i j]
      simp only [Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    rw [Fintype.sum_prod_type]
    have hsplit : ∑ i : Fin d, ∑ j : Fin d,
        (if i < j then (A x i j).re else if j < i then (A x j i).im else (A x i i).re) *
        (if i < j then 2 * (B y i j).re else if j < i then 2 * (B y j i).im
          else (B y i i).re) =
        (∑ i : Fin d, (A x i i).re * (B y i i).re) +
        2 * (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          (A x i j).re * (B y i j).re) +
        2 * (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j => j < i),
          (A x j i).im * (B y j i).im) := by
      have hrow : ∀ i : Fin d,
          (∑ j : Fin d,
            (if i < j then (A x i j).re else if j < i then (A x j i).im else (A x i i).re) *
            (if i < j then 2 * (B y i j).re else if j < i then 2 * (B y j i).im
              else (B y i i).re)) =
          (A x i i).re * (B y i i).re +
          2 * (∑ j ∈ Finset.univ.filter (fun j => i < j), (A x i j).re * (B y i j).re) +
          2 * (∑ j ∈ Finset.univ.filter (fun j => j < i), (A x j i).im * (B y j i).im) := by
        intro i
        have hpart : ∀ j : Fin d,
            (if i < j then (A x i j).re else if j < i then (A x j i).im else (A x i i).re) *
            (if i < j then 2 * (B y i j).re else if j < i then 2 * (B y j i).im
              else (B y i i).re) =
            (if j = i then (A x i i).re * (B y i i).re else 0) +
            (if i < j then 2 * ((A x i j).re * (B y i j).re) else 0) +
            (if j < i then 2 * ((A x j i).im * (B y j i).im) else 0) := by
          intro j
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · simp only [hlt, ne_of_gt hlt, not_lt.mpr hlt.le, ite_true, ite_false]; ring
          · simp
          · simp only [hgt, ne_of_lt hgt, not_lt.mpr hgt.le, ite_true, ite_false]; ring
        simp_rw [hpart, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          ← Finset.sum_filter, ← Finset.mul_sum]
      simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit]
    have hswap : (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j => j < i),
          (A x j i).im * (B y j i).im) =
        ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          (A x i j).im * (B y i j).im := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    rw [hswap]
    have hrhs : ∑ i : Fin d, ∑ j : Fin d, (A x i j * B y j i).re =
        (∑ i : Fin d, (A x i i).re * (B y i i).re) +
        2 * (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          ((A x i j).re * (B y i j).re + (A x i j).im * (B y i j).im)) := by
      simp_rw [hterm]
      have hrow : ∀ i : Fin d,
          (∑ j : Fin d, ((A x i j).re * (B y i j).re + (A x i j).im * (B y i j).im)) =
          (A x i i).re * (B y i i).re +
          (∑ j ∈ Finset.univ.filter (fun j => i < j),
            ((A x i j).re * (B y i j).re + (A x i j).im * (B y i j).im)) +
          (∑ j ∈ Finset.univ.filter (fun j => j < i),
            ((A x i j).re * (B y i j).re + (A x i j).im * (B y i j).im)) := by
        intro i
        have hpart : ∀ j : Fin d,
            (A x i j).re * (B y i j).re + (A x i j).im * (B y i j).im =
            (if j = i then (A x i i).re * (B y i i).re else 0) +
            (if i < j then (A x i j).re * (B y i j).re + (A x i j).im * (B y i j).im else 0) +
            (if j < i then (A x i j).re * (B y i j).re + (A x i j).im * (B y i j).im else 0) := by
          intro j
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · simp [hlt, ne_of_gt hlt, not_lt.mpr hlt.le]
          · simp [hdiag_im i]
          · simp [hgt, ne_of_lt hgt, not_lt.mpr hgt.le]
        rw [Finset.sum_congr rfl fun j _ => hpart j, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, ← Finset.sum_filter]
      rw [Finset.sum_congr rfl fun i _ => hrow i, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hswap2 : (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j => j < i),
            ((A x i j).re * (B y i j).re + (A x i j).im * (B y i j).im)) =
          ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            ((A x i j).re * (B y i j).re + (A x i j).im * (B y i j).im) := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · exact hsym_re i j
        · rfl
      rw [hswap2]; ring
    rw [hrhs]
    have hadd : (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          ((A x i j).re * (B y i j).re + (A x i j).im * (B y i j).im)) =
        (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j => i < j), (A x i j).re * (B y i j).re) +
        (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j => i < j), (A x i j).im * (B y i j).im) := by
      simp_rw [Finset.sum_add_distrib]
    rw [hadd]; ring
  rw [← hTU]
  calc (T * U).rank ≤ T.rank := Matrix.rank_mul_le_left T U
    _ = Module.finrank ℝ (LinearMap.range T.mulVecLin) := rfl
    _ ≤ Module.finrank ℝ (Fin d × Fin d → ℝ) := LinearMap.finrank_range_le T.mulVecLin
    _ = Fintype.card (Fin d × Fin d) := Module.finrank_pi ℝ
    _ = d ^ 2 := by simp [sq]

theorem rank_le_psdRank_sq [Fintype Y] (M : Matrix X Y ℝ) :
    (M.rank : ℕ∞) ≤ psdRank M ^ 2 := by
  cases h : psdRank M using ENat.recTopCoe with
  | top => simp
  | coe d =>
    have hd : HasPsdFactorization M d := psdRank_le_iff.mp h.le
    exact_mod_cast rank_le_sq_of_hasPsdFactorization hd

theorem approxRank_le_approxPsdRank_sq [Fintype Y] (ε : ℝ) (M : Matrix X Y ℝ) :
    approxRank ε M ≤ approxPsdRank ε M ^ 2 := by
  cases h : approxPsdRank ε M using ENat.recTopCoe with
  | top => simp
  | coe d =>
    obtain ⟨M', hM', hd⟩ := approxPsdRank_le_iff.mp h.le
    calc approxRank ε M ≤ M'.rank := approxRank_le_rank hM'
      _ ≤ (d ^ 2 : ℕ) := by exact_mod_cast rank_le_sq_of_hasPsdFactorization hd
      _ = (d : ℕ∞) ^ 2 := by norm_cast

/-- Subadditivity of PSD rank via block-diagonal direct sum. -/
theorem psdRank_add_le (M₁ M₂ : Matrix X Y ℝ) :
    psdRank (M₁ + M₂) ≤ psdRank M₁ + psdRank M₂ := by
  cases h₁ : psdRank M₁ using ENat.recTopCoe with
  | top => simp
  | coe d₁ =>
    cases h₂ : psdRank M₂ using ENat.recTopCoe with
    | top => simp
    | coe d₂ =>
      obtain ⟨A₁, B₁, hA₁, hB₁, hM₁⟩ := psdRank_le_iff.mp h₁.le
      obtain ⟨A₂, B₂, hA₂, hB₂, hM₂⟩ := psdRank_le_iff.mp h₂.le
      let e : Fin d₁ ⊕ Fin d₂ ≃ Fin (d₁ + d₂) := finSumFinEquiv
      let blk (C₁ : Matrix (Fin d₁) (Fin d₁) ℂ) (C₂ : Matrix (Fin d₂) (Fin d₂) ℂ) :
          Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℂ :=
        (Matrix.fromBlocks C₁ 0 0 C₂).submatrix e.symm e.symm
      have hblk_psd : ∀ C₁ C₂, C₁.PosSemidef → C₂.PosSemidef → (blk C₁ C₂).PosSemidef := by
        intro C₁ C₂ hC₁ hC₂
        have hfb : (Matrix.fromBlocks C₁ 0 0 C₂).PosSemidef := by
          rw [Matrix.posSemidef_iff_dotProduct_mulVec]
          refine ⟨by
            rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hC₁.isHermitian,
              hC₂.isHermitian]
            simp, fun v => ?_⟩
          have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC₁).2 (v ∘ Sum.inl)
          have h2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC₂).2 (v ∘ Sum.inr)
          have hsum : star v ⬝ᵥ (Matrix.fromBlocks C₁ 0 0 C₂).mulVec v =
              star (v ∘ Sum.inl) ⬝ᵥ C₁.mulVec (v ∘ Sum.inl) +
              star (v ∘ Sum.inr) ⬝ᵥ C₂.mulVec (v ∘ Sum.inr) := by
            simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Pi.star_apply,
              Function.comp_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
              Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
              zero_mul, Finset.sum_const_zero, add_zero, zero_add]
          rw [hsum]
          exact add_nonneg h1 h2
        exact hfb.submatrix e.symm
      have hfac : HasPsdFactorization (M₁ + M₂) (d₁ + d₂) := by
        refine ⟨fun x => blk (A₁ x) (A₂ x), fun y => blk (B₁ y) (B₂ y),
          fun x => hblk_psd _ _ (hA₁ x) (hA₂ x),
          fun y => hblk_psd _ _ (hB₁ y) (hB₂ y), fun x y => ?_⟩
        simp only [Matrix.add_apply, Complex.ofReal_add, hM₁ x y, hM₂ x y, blk]
        rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
        simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
        have htr : ((Matrix.fromBlocks (A₁ x * B₁ y) 0 0 (A₂ x * B₂ y)).submatrix
            e.symm e.symm).trace =
            (A₁ x * B₁ y).trace + (A₂ x * B₂ y).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
          rw [Equiv.sum_comp e.symm (fun j =>
            (Matrix.fromBlocks (A₁ x * B₁ y) 0 0 (A₂ x * B₂ y)) j j)]
          simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]
        rw [htr]
      exact_mod_cast hfac.psdRank_le

theorem approxPsdRank_add_le {ε₁ ε₂ : ℝ} (M₁ M₂ : Matrix X Y ℝ) :
    approxPsdRank (ε₁ + ε₂) (M₁ + M₂) ≤ approxPsdRank ε₁ M₁ + approxPsdRank ε₂ M₂ := by
  cases h₁ : approxPsdRank ε₁ M₁ using ENat.recTopCoe with
  | top => simp
  | coe d₁ =>
    cases h₂ : approxPsdRank ε₂ M₂ using ENat.recTopCoe with
    | top => simp
    | coe d₂ =>
      obtain ⟨M₁', hM₁', hd₁⟩ := approxPsdRank_le_iff.mp h₁.le
      obtain ⟨M₂', hM₂', hd₂⟩ := approxPsdRank_le_iff.mp h₂.le
      calc approxPsdRank (ε₁ + ε₂) (M₁ + M₂)
          ≤ psdRank (M₁' + M₂') := approxPsdRank_le_psdRank (hM₁'.add hM₂')
        _ ≤ psdRank M₁' + psdRank M₂' := psdRank_add_le M₁' M₂'
        _ ≤ (d₁ : ℕ∞) + (d₂ : ℕ∞) := add_le_add hd₁.psdRank_le hd₂.psdRank_le

end Definitions

section PerturbedIdentityLowerBound

variable {ι : Type*} [Fintype ι]

/-- Entrywise (Hadamard) `k`-th power of a matrix. -/
@[expose] def entryPow {m n : Type*} (M : Matrix m n ℝ) (k : ℕ) : Matrix m n ℝ :=
  Matrix.of fun i j => (M i j) ^ k

/-- Trace-rank inequality for real square matrices: `(tr A)² ≤ rk(A) · tr(A Aᵀ)`. -/
theorem trace_sq_le_rank_mul_trace_mul_transpose (A : Matrix ι ι ℝ) :
    (A.trace) ^ 2 ≤ (A.rank : ℝ) * (A * Aᵀ).trace := by
  classical
  let e : (ι → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ ι := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
  let T : (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ ι := e.toLinearMap.comp A.mulVecLin
  let S : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.range T
  have hfinrank : Module.finrank ℝ S = A.rank := by
    have hr : S = Submodule.map e.toLinearMap (LinearMap.range A.mulVecLin) := by
      ext v; simp [S, T, LinearMap.range_comp]
    rw [hr, LinearEquiv.finrank_map_eq, Matrix.rank]
  let b : OrthonormalBasis (Fin (Module.finrank ℝ S)) ℝ S := stdOrthonormalBasis ℝ S
  let u : Fin (Module.finrank ℝ S) → EuclideanSpace ℝ ι := fun k => (b k : EuclideanSpace ℝ ι)
  have hcol_mem : ∀ j : ι, T (Pi.single j 1) ∈ S := fun j => ⟨Pi.single j 1, rfl⟩
  have hcol_repr : ∀ j : ι,
      T (Pi.single j 1) =
        ∑ k : Fin (Module.finrank ℝ S),
          @inner ℝ (EuclideanSpace ℝ ι) _ (u k) (T (Pi.single j 1)) • u k := by
    intro j
    let s : S := ⟨T (Pi.single j 1), hcol_mem j⟩
    have hval := congrArg (Subtype.val : S → EuclideanSpace ℝ ι) (b.sum_repr' s).symm
    simpa [u, s, Submodule.coe_sum, Submodule.coe_smul_of_tower] using hval
  have htrace_eq : A.trace =
      ∑ p : Fin (Module.finrank ℝ S) × ι,
        (u p.1).ofLp p.2 * @inner ℝ (EuclideanSpace ℝ ι) _ (u p.1) (T (Pi.single p.2 1)) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hjj : A j j = (T (Pi.single j 1)).ofLp j := by simp [T, e, Matrix.mulVec_single]
    rw [hjj]
    conv_lhs => rw [hcol_repr j]
    simp [mul_comm]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (Module.finrank ℝ S) × ι))
    (fun p => (u p.1).ofLp p.2)
    (fun p => @inner ℝ (EuclideanSpace ℝ ι) _ (u p.1) (T (Pi.single p.2 1)))
  rw [← htrace_eq] at hcs
  have hfirst : ∑ p : Fin (Module.finrank ℝ S) × ι, ((u p.1).ofLp p.2) ^ 2 = (A.rank : ℝ) := by
    rw [Fintype.sum_prod_type]
    have hnorm : ∀ k : Fin (Module.finrank ℝ S), ∑ j : ι, ((u k).ofLp j) ^ 2 = 1 := by
      intro k
      have h1 : ‖u k‖ = 1 := b.orthonormal.1 k
      have hsq : ‖u k‖ ^ 2 = ∑ j : ι, ‖(u k).ofLp j‖ ^ 2 := EuclideanSpace.norm_sq_eq (u k)
      simpa [h1, Real.norm_eq_abs, sq_abs] using hsq.symm
    simp [hnorm, hfinrank]
  have hsecond : ∑ p : Fin (Module.finrank ℝ S) × ι,
      (@inner ℝ (EuclideanSpace ℝ ι) _ (u p.1) (T (Pi.single p.2 1))) ^ 2 = (A * Aᵀ).trace := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hparseval : ∀ j : ι,
        ∑ k : Fin (Module.finrank ℝ S),
          (@inner ℝ (EuclideanSpace ℝ ι) _ (u k) (T (Pi.single j 1))) ^ 2 =
          ∑ i : ι, (A i j) ^ 2 := by
      intro j
      let s : S := ⟨T (Pi.single j 1), hcol_mem j⟩
      have hp := b.sum_sq_norm_inner_right s
      have hsq : ‖s‖ ^ 2 = ∑ i : ι, (A i j) ^ 2 := by
        have h1 : ‖s‖ ^ 2 = ‖T (Pi.single j 1)‖ ^ 2 := rfl
        rw [h1, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hij : (T (Pi.single j 1)).ofLp i = A i j := by simp [T, e, Matrix.mulVec_single]
        rw [hij, Real.norm_eq_abs, sq_abs]
      rw [← hsq, ← hp]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hi : @inner ℝ S _ (b k) s = @inner ℝ (EuclideanSpace ℝ ι) _ (u k) (T (Pi.single j 1)) :=
        rfl
      rw [hi, Real.norm_eq_abs, sq_abs]
    simp_rw [hparseval]
    rw [Finset.sum_comm]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [hfirst, hsecond] at hcs
  exact hcs

private theorem exists_factorization_of_rank (M : Matrix ι ι ℝ) :
    ∃ (T : Matrix ι (Fin M.rank) ℝ) (U : Matrix (Fin M.rank) ι ℝ), T * U = M := by
  classical
  let S : Submodule ℝ (ι → ℝ) := LinearMap.range M.mulVecLin
  have hfin : Module.finrank ℝ S = M.rank := rfl
  let b : Module.Basis (Fin M.rank) ℝ S := (Module.finBasis ℝ S).reindex (finCongr hfin)
  let T : Matrix ι (Fin M.rank) ℝ := Matrix.of fun i a => (b a : ι → ℝ) i
  let U : Matrix (Fin M.rank) ι ℝ := Matrix.of fun a j =>
    b.repr ⟨M.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ a
  refine ⟨T, U, ?_⟩
  ext i j
  have hcol : M.mulVec (Pi.single j 1) =
      ∑ a : Fin M.rank,
        (b.repr ⟨M.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ a) • (b a : ι → ℝ) := by
    let s : S := ⟨M.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
    have hval := congrArg (Subtype.val : S → (ι → ℝ)) (b.sum_repr s).symm
    simpa only [s, Submodule.coe_sum, Submodule.coe_smul_of_tower] using hval
  have hij : M i j = (M.mulVec (Pi.single j 1)) i := by simp [Matrix.mulVec_single]
  rw [hij, hcol]
  simp only [Matrix.mul_apply, T, U, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm]

/-- Entrywise (Hadamard) `k`-th power rank bound:
`rk(M^{∘ k}) ≤ (rk(M) + k - 1).choose k`. -/
theorem rank_entryPow_le_choose (M : Matrix ι ι ℝ) (k : ℕ) :
    (entryPow M k).rank ≤ (M.rank + k - 1).choose k := by
  classical
  obtain ⟨T, U, hTU⟩ := exists_factorization_of_rank M
  let r := M.rank
  let toSym : (Fin k → Fin r) → Sym (Fin r) k := fun f =>
    ⟨Multiset.ofList (List.ofFn f), by simp⟩
  let fibCard (s : Sym (Fin r) k) : ℕ :=
    (Finset.univ.filter fun f : Fin k → Fin r => toSym f = s).card
  let Tk : Matrix ι (Sym (Fin r) k) ℝ := Matrix.of fun i s =>
    (fibCard s : ℝ) * (s.1.map (fun a => T i a)).prod
  let Uk : Matrix (Sym (Fin r) k) ι ℝ := Matrix.of fun s j =>
    (s.1.map (fun a => U a j)).prod
  have hfac : Tk * Uk = entryPow M k := by
    ext i j
    simp only [entryPow, Matrix.of_apply, ← hTU, Matrix.mul_apply]
    rw [Finset.sum_pow', Fintype.piFinset_univ]
    have hprod_eq : ∀ f : Fin k → Fin r,
        (∏ t : Fin k, T i (f t) * U (f t) j) =
          ((toSym f).1.map (fun a => T i a)).prod *
          ((toSym f).1.map (fun a => U a j)).prod := by
      intro f
      rw [Finset.prod_mul_distrib]
      congr 1 <;> simp [toSym, Multiset.map_coe, List.prod_ofFn]
    simp_rw [hprod_eq]
    rw [← Finset.sum_fiberwise_of_maps_to (g := toSym) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hconst : ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin r => toSym f = s),
        ((toSym f).1.map (fun a => T i a)).prod * ((toSym f).1.map (fun a => U a j)).prod =
        ∑ _f ∈ Finset.univ.filter (fun f : Fin k → Fin r => toSym f = s),
          (s.1.map (fun a => T i a)).prod * (s.1.map (fun a => U a j)).prod :=
      Finset.sum_congr rfl fun f hf => by rw [(Finset.mem_filter.mp hf).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
    simp only [Tk, Uk, Matrix.of_apply, fibCard]; ring
  rw [← hfac]
  calc (Tk * Uk).rank ≤ Tk.rank := Matrix.rank_mul_le_left Tk Uk
    _ = Module.finrank ℝ (LinearMap.range Tk.mulVecLin) := rfl
    _ ≤ Module.finrank ℝ (Sym (Fin r) k → ℝ) := LinearMap.finrank_range_le Tk.mulVecLin
    _ = Fintype.card (Sym (Fin r) k) := Module.finrank_pi ℝ
    _ = (r + k - 1).choose k := by rw [Sym.card_sym_eq_choose, Fintype.card_fin]

private theorem choose_le_exp_mul_div_pow (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (m.choose k : ℝ) ≤ (Real.exp 1 * m / k) ^ k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hfact_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
  have h1 : (m.choose k : ℝ) * (Nat.factorial k : ℝ) ≤ (m : ℝ) ^ k := by
    have hnat : m.choose k * k.factorial ≤ m ^ k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow m k
    exact_mod_cast hnat
  have h2 : (k : ℝ) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp k :=
    Real.pow_div_factorial_le_exp (k : ℝ) hkpos.le k
  have h3 : (k : ℝ) ^ k ≤ Real.exp 1 ^ k * (Nat.factorial k : ℝ) := by
    have hmul := (div_le_iff₀ hfact_pos).mp h2
    rwa [show Real.exp (k : ℝ) = Real.exp 1 ^ k by rw [← Real.exp_nat_mul, mul_one]] at hmul
  rw [div_pow, mul_pow, le_div_iff₀ (pow_pos hkpos k)]
  have hcomb : (m.choose k : ℝ) * (Nat.factorial k : ℝ) * (k : ℝ) ^ k ≤
      (Real.exp 1 ^ k * (m : ℝ) ^ k) * (Nat.factorial k : ℝ) := by
    calc (m.choose k : ℝ) * (Nat.factorial k : ℝ) * (k : ℝ) ^ k
        ≤ (m : ℝ) ^ k * (k : ℝ) ^ k := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ (m : ℝ) ^ k * (Real.exp 1 ^ k * (Nat.factorial k : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (Real.exp 1 ^ k * (m : ℝ) ^ k) * (Nat.factorial k : ℝ) := by ring
  nlinarith [hfact_pos]

private theorem log_24_mul_lt_half {x : ℝ} (hx : 16 ≤ x) :
    Real.log (24 * x) < x / 2 := by
  have hxpos : 0 < x := by linarith
  have hlog2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
  have h384 : Real.log 384 < 6.3 := by
    have h1 : Real.log 384 < Real.log ((2 : ℝ) ^ (9 : ℕ)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h1; norm_num at h1; linarith
  have hsplit : Real.log (24 * x) = Real.log 384 + Real.log (x / 16) := by
    rw [← Real.log_mul (by norm_num) (div_pos hxpos (by norm_num)).ne']; congr 1; ring
  have hlin : Real.log (x / 16) ≤ x / 16 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hxpos (by norm_num))
  linarith

/-- Alon's rank lower bound for any `N × N` real matrix with unit diagonal and off-diagonal entries
bounded in magnitude by `θ ∈ [1 / √N, 7 / 8]`:
`rk(M) ≥ (1 / (600 * Real.exp 1)) * Real.logb 2 N / (θ ^ 2 * Real.logb 2 (1 / θ))`. -/
theorem rank_ge_of_diag_one_offDiag_le (M : Matrix ι ι ℝ) {θ : ℝ}
    (hN : 2 ≤ Fintype.card ι) (hθ_lo : 1 / Real.sqrt (Fintype.card ι) ≤ θ) (hθ_hi : θ ≤ 7 / 8)
    (hdiag : ∀ i, M i i = 1) (hoff : ∀ i j, i ≠ j → |M i j| ≤ θ) :
    (1 / (600 * Real.exp 1)) * Real.logb 2 (Fintype.card ι) /
        (θ ^ 2 * Real.logb 2 (1 / θ)) ≤ (M.rank : ℝ) := by
  classical
  set N : ℕ := Fintype.card ι
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by positivity) hθ_lo
  have hinv_gt_one : 1 < 1 / θ := by rw [one_lt_div hθ_pos]; linarith
  have hlog_inv_pos : 0 < Real.log (1 / θ) := Real.log_pos hinv_gt_one
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogb_eq : Real.logb 2 (N : ℝ) / Real.logb 2 (1 / θ) =
      Real.log (N : ℝ) / Real.log (1 / θ) := by simp only [Real.logb]; field_simp
  have htarget_eq : (1 / (600 * Real.exp 1)) * Real.logb 2 (N : ℝ) /
      (θ ^ 2 * Real.logb 2 (1 / θ)) =
      (1 / (600 * Real.exp 1)) * Real.log (N : ℝ) / (θ ^ 2 * Real.log (1 / θ)) := by
    have h1 : Real.logb 2 (N : ℝ) / (θ ^ 2 * Real.logb 2 (1 / θ)) =
        (Real.logb 2 (N : ℝ) / Real.logb 2 (1 / θ)) / θ ^ 2 := by ring
    have h2 : Real.log (N : ℝ) / (θ ^ 2 * Real.log (1 / θ)) =
        (Real.log (N : ℝ) / Real.log (1 / θ)) / θ ^ 2 := by ring
    rw [show (1 / (600 * Real.exp 1)) * Real.logb 2 (N : ℝ) / (θ ^ 2 * Real.logb 2 (1 / θ)) =
        (1 / (600 * Real.exp 1)) * (Real.logb 2 (N : ℝ) / (θ ^ 2 * Real.logb 2 (1 / θ))) by ring,
      h1, hlogb_eq, ← h2]; ring
  rw [htarget_eq]
  have hr_pos : 1 ≤ M.rank := by
    by_contra h0
    have h0' : M.rank = 0 := by omega
    have hbot : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0'
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
    have hzero : M.mulVec (Pi.single i 1) = 0 := by
      have hmem : M.mulVec (Pi.single i 1) ∈ (⊥ : Submodule ℝ (ι → ℝ)) :=
        hbot ▸ ⟨Pi.single i 1, rfl⟩
      exact (Submodule.mem_bot ℝ).mp hmem
    have h1 := congr_fun hzero i
    simp [Matrix.mulVec_single, hdiag i] at h1
  have hr_real_pos : (0 : ℝ) < (M.rank : ℝ) := by exact_mod_cast hr_pos
  have hquot_ge_one : 1 ≤ Real.log (N : ℝ) / (2 * Real.log (1 / θ)) := by
    rw [le_div_iff₀ (by positivity), one_mul]
    have hsq : 1 / θ ≤ Real.sqrt (N : ℝ) := by
      rw [div_le_iff₀ hθ_pos]
      have := (div_le_iff₀ (Real.sqrt_pos.mpr hNpos)).mp hθ_lo
      linarith
    have hlog_le := Real.log_le_log (by positivity) hsq
    rw [Real.log_sqrt hNpos.le] at hlog_le; linarith
  set k : ℕ := ⌊Real.log (N : ℝ) / (2 * Real.log (1 / θ))⌋₊
  have hk_ge_one : 1 ≤ k := Nat.le_floor (by simpa using hquot_ge_one)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk_ge_one
  have hk_le : (k : ℝ) ≤ Real.log (N : ℝ) / (2 * Real.log (1 / θ)) := Nat.floor_le (by linarith)
  have hk_gt_sub : Real.log (N : ℝ) / (2 * Real.log (1 / θ)) - 1 < (k : ℝ) := by
    linarith [Nat.lt_floor_add_one (Real.log (N : ℝ) / (2 * Real.log (1 / θ)))]
  have hk_ge_quarter : Real.log (N : ℝ) / (4 * Real.log (1 / θ)) ≤ (k : ℝ) := by
    have hk2 : Real.log (N : ℝ) / (2 * Real.log (1 / θ)) ≤ 2 * (k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_one
      linarith
    have hrew : Real.log (N : ℝ) / (4 * Real.log (1 / θ)) =
        (Real.log (N : ℝ) / (2 * Real.log (1 / θ))) / 2 := by ring
    linarith
  have hpow_le_N : (1 / θ) ^ (2 * k) ≤ (N : ℝ) := by
    rw [← Real.exp_log (pow_pos (by positivity) (2 * k)), ← Real.exp_log hNpos]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.log_pow]
    have h1 := (le_div_iff₀ (by positivity)).mp hk_le
    push_cast; linarith
  set N₀ : ℕ := ⌊(1 / θ) ^ (2 * k)⌋₊
  have hN₀_le_N : N₀ ≤ N := by
    exact_mod_cast (Nat.floor_le (by positivity)).trans hpow_le_N
  have hN₀_le_pow : (N₀ : ℝ) ≤ (1 / θ) ^ (2 * k) := Nat.floor_le (by positivity)
  have hN₀_gt : (1 / θ) ^ (2 * k) - 1 < (N₀ : ℝ) := by
    linarith [Nat.lt_floor_add_one ((1 / θ) ^ (2 * k))]
  let emb : Fin N₀ → ι := fun j => (Fintype.equivFin ι).symm (Fin.castLE hN₀_le_N j)
  have hemb_inj : Function.Injective emb :=
    (Fintype.equivFin ι).symm.injective.comp (Fin.castLE_injective hN₀_le_N)
  let M₀ : Matrix (Fin N₀) (Fin N₀) ℝ := M.submatrix emb emb
  let B : Matrix (Fin N₀) (Fin N₀) ℝ := entryPow M₀ k
  have hM₀_rank_le : M₀.rank ≤ M.rank := by
    obtain ⟨T, U, hTU⟩ := exists_factorization_of_rank M
    have hsub : T.submatrix emb id * U.submatrix id emb = M₀ := by
      ext i j; simpa [M₀, Matrix.mul_apply] using congr_fun (congr_fun hTU (emb i)) (emb j)
    rw [← hsub]
    calc (T.submatrix emb id * U.submatrix id emb).rank
        ≤ (T.submatrix emb id).rank := Matrix.rank_mul_le_left _ _
      _ = Module.finrank ℝ (LinearMap.range (T.submatrix emb id).mulVecLin) := rfl
      _ ≤ Module.finrank ℝ (Fin M.rank → ℝ) := LinearMap.finrank_range_le _
      _ = M.rank := by rw [Module.finrank_pi ℝ, Fintype.card_fin]
  have hB_rank_ge : (N₀ : ℝ) / 2 ≤ (B.rank : ℝ) := by
    have hB_trace : B.trace = (N₀ : ℝ) := by
      simp [B, entryPow, M₀, Matrix.trace, Matrix.diag, hdiag]
    have hB_frob : (B * Bᵀ).trace ≤ 2 * (N₀ : ℝ) := by
      have hsum : (B * Bᵀ).trace = ∑ i : Fin N₀, ∑ j : Fin N₀, (B i j) ^ 2 := by
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]
      rw [hsum]
      have hrow : ∀ i : Fin N₀, ∑ j : Fin N₀, (B i j) ^ 2 ≤ 1 + (N₀ : ℝ) * θ ^ (2 * k) := by
        intro i
        have hle : ∑ j : Fin N₀, (B i j) ^ 2 ≤
            ∑ j : Fin N₀, (if j = i then (1 : ℝ) else θ ^ (2 * k)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hji : j = i
          · subst hji; simp [B, entryPow, M₀, hdiag]
          · simp only [hji, ite_false, B, entryPow, M₀, Matrix.of_apply, Matrix.submatrix_apply]
            have habs : |M (emb i) (emb j)| ≤ θ := hoff _ _ (fun h => hji (hemb_inj h).symm)
            calc ((M (emb i) (emb j)) ^ k) ^ 2 = |M (emb i) (emb j)| ^ (2 * k) := by
                  rw [← pow_mul, mul_comm k 2, pow_mul, ← sq_abs, ← pow_mul]
              _ ≤ θ ^ (2 * k) := pow_le_pow_left₀ (abs_nonneg _) habs (2 * k)
        refine hle.trans ?_
        have h1 : ∀ j : Fin N₀, (if j = i then (1 : ℝ) else θ ^ (2 * k)) ≤
            (if j = i then (1 : ℝ) else 0) + θ ^ (2 * k) := fun j => by
          split_ifs <;> linarith [pow_nonneg hθ_pos.le (2 * k)]
        calc ∑ j : Fin N₀, (if j = i then (1 : ℝ) else θ ^ (2 * k))
            ≤ ∑ j : Fin N₀, ((if j = i then (1 : ℝ) else 0) + θ ^ (2 * k)) :=
              Finset.sum_le_sum fun j _ => h1 j
          _ = 1 + (N₀ : ℝ) * θ ^ (2 * k) := by
              rw [Finset.sum_add_distrib]
              simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hprod_le : (N₀ : ℝ) * θ ^ (2 * k) ≤ 1 := by
        have h1 : (N₀ : ℝ) ≤ 1 / θ ^ (2 * k) := by simpa [div_pow, one_pow] using hN₀_le_pow
        exact (le_div_iff₀ (pow_pos hθ_pos (2 * k))).mp h1
      calc ∑ i : Fin N₀, ∑ j : Fin N₀, (B i j) ^ 2
          ≤ ∑ _i : Fin N₀, (1 + (N₀ : ℝ) * θ ^ (2 * k)) := Finset.sum_le_sum fun i _ => hrow i
        _ = (N₀ : ℝ) * (1 + (N₀ : ℝ) * θ ^ (2 * k)) := by simp; ring
        _ ≤ 2 * (N₀ : ℝ) := by nlinarith
    have htr := trace_sq_le_rank_mul_trace_mul_transpose B
    rw [hB_trace] at htr
    rcases Nat.eq_zero_or_pos N₀ with hN0 | hN0
    · simp [hN0]
    · have hN0p : (0 : ℝ) < N₀ := by exact_mod_cast hN0
      have h2 := htr.trans (mul_le_mul_of_nonneg_left hB_frob (Nat.cast_nonneg _))
      nlinarith
  have hB_rank_le : (B.rank : ℝ) ≤ ((M.rank + k - 1).choose k : ℝ) := by
    exact_mod_cast (rank_entryPow_le_choose M₀ k).trans (Nat.choose_le_choose k (by omega))
  by_cases hθ_small : θ ≤ 1 / 3
  · have hinv_ge : (3 : ℝ) ≤ 1 / θ := by rw [le_div_iff₀ hθ_pos]; linarith
    have hpow_ge9 : (9 : ℝ) ≤ (1 / θ) ^ (2 * k) := by
      have hsq : (9 : ℝ) ≤ (1 / θ) ^ 2 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num]; exact pow_le_pow_left₀ (by norm_num) hinv_ge 2
      calc (9 : ℝ) ≤ ((1 / θ) ^ 2) ^ 1 := by simpa using hsq
        _ ≤ ((1 / θ) ^ 2) ^ k := pow_le_pow_right₀ (by linarith) hk_ge_one
        _ = (1 / θ) ^ (2 * k) := by rw [← pow_mul]
    have hN₀_half_ge : ((4 / 9 : ℝ) * (1 / θ) ^ 2) ^ k ≤ (N₀ : ℝ) / 2 := by
      have h49 : (4 / 9 : ℝ) ^ k ≤ 4 / 9 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
      calc ((4 / 9 : ℝ) * (1 / θ) ^ 2) ^ k = (4 / 9 : ℝ) ^ k * ((1 / θ) ^ 2) ^ k := mul_pow _ _ _
        _ ≤ (4 / 9 : ℝ) * (1 / θ) ^ (2 * k) := by
            rw [← pow_mul]; exact mul_le_mul_of_nonneg_right h49 (by positivity)
        _ ≤ (N₀ : ℝ) / 2 := by linarith
    have hchoose_le : ((M.rank + k - 1).choose k : ℝ) ≤
        (Real.exp 1 * ((M.rank : ℝ) + k) / k) ^ k := by
      refine (choose_le_exp_mul_div_pow (M.rank + k - 1) hk_ge_one).trans ?_
      refine pow_le_pow_left₀ (by positivity) ?_ k
      have hle : ((M.rank + k - 1 : ℕ) : ℝ) ≤ (M.rank : ℝ) + (k : ℝ) := by
        exact_mod_cast (by omega : M.rank + k - 1 ≤ M.rank + k)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (Real.exp_pos 1).le) hk_pos.le
    have hpow_cmp := hN₀_half_ge.trans (hB_rank_ge.trans (hB_rank_le.trans hchoose_le))
    have hroot : (4 / 9 : ℝ) * (1 / θ) ^ 2 ≤ Real.exp 1 * ((M.rank : ℝ) + k) / k := by
      by_contra hlt; push Not at hlt
      have := pow_lt_pow_left₀ hlt (by positivity) (by omega : k ≠ 0); linarith
    have he_lt_3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hinv_sq_ge9 : (9 : ℝ) ≤ (1 / θ) ^ 2 := by
      linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hinv_ge 2]
    have hdiff : (1 / 9 : ℝ) * (1 / θ) ^ 2 ≤ Real.exp 1 * (M.rank : ℝ) / k := by
      have h1 : Real.exp 1 * ((M.rank : ℝ) + k) / k =
          Real.exp 1 * (M.rank : ℝ) / k + Real.exp 1 := by field_simp
      rw [h1] at hroot; linarith only [hroot, he_lt_3, hinv_sq_ge9]
    have hr_ge : (1 / (9 * Real.exp 1)) * (k : ℝ) / θ ^ 2 ≤ (M.rank : ℝ) := by
      have h1 := (le_div_iff₀ hk_pos).mp hdiff
      have hepos : 0 < Real.exp 1 := Real.exp_pos 1
      rw [div_le_iff₀ (pow_pos hθ_pos 2)]
      rw [show (1 / θ) ^ 2 = 1 / θ ^ 2 by rw [one_div, inv_pow, one_div]] at h1
      have h3 : (1 / 9 : ℝ) * (k : ℝ) ≤ Real.exp 1 * (M.rank : ℝ) * θ ^ 2 := by
        have := mul_le_mul_of_nonneg_right h1 (pow_pos hθ_pos 2).le
        field_simp at this; linarith only [this]
      field_simp; linarith only [h3]
    calc (1 / (600 * Real.exp 1)) * Real.log (N : ℝ) / (θ ^ 2 * Real.log (1 / θ))
        ≤ (1 / (36 * Real.exp 1)) * Real.log (N : ℝ) / (θ ^ 2 * Real.log (1 / θ)) := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by
            exact_mod_cast (by omega : 1 ≤ N)))) (by positivity)
          exact one_div_le_one_div_of_le (by positivity) (by linarith only [Real.exp_pos 1])
      _ = (1 / (9 * Real.exp 1)) * (Real.log (N : ℝ) / (4 * Real.log (1 / θ))) / θ ^ 2 := by ring
      _ ≤ (1 / (9 * Real.exp 1)) * (k : ℝ) / θ ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk_ge_quarter (by positivity))
            (by positivity)
      _ ≤ (M.rank : ℝ) := hr_ge
  · push Not at hθ_small
    have hdenom_ge : (1 / 72 : ℝ) ≤ θ ^ 2 * Real.log (1 / θ) := by
      have hθ2 : (1 / 9 : ℝ) ≤ θ ^ 2 := by
        linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 3) hθ_small.le 2]
      have hlog87 : (1 / 8 : ℝ) ≤ Real.log (1 / θ) := by
        have h1 : (8 / 7 : ℝ) ≤ 1 / θ := by rw [le_div_iff₀ hθ_pos]; linarith only [hθ_hi]
        have h2 : (1 / 8 : ℝ) ≤ Real.log (8 / 7) := by
          linarith only [Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 8 / 7 by norm_num)]
        exact h2.trans (Real.log_le_log (by norm_num) h1)
      calc (1 / 72 : ℝ) = (1 / 9 : ℝ) * (1 / 8) := by norm_num
        _ ≤ θ ^ 2 * Real.log (1 / θ) := mul_le_mul hθ2 hlog87 (by norm_num) (by positivity)
    suffices hlog16 : Real.log (N : ℝ) / 16 ≤ (M.rank : ℝ) by
      have he_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hlogN_nn : 0 ≤ Real.log (N : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
      calc (1 / (600 * Real.exp 1)) * Real.log (N : ℝ) / (θ ^ 2 * Real.log (1 / θ))
          ≤ (1 / 1200) * Real.log (N : ℝ) / (1 / 72) := by
            refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ hlogN_nn)
              (by norm_num) hdenom_ge
            exact one_div_le_one_div_of_le (by norm_num) (by linarith only [he_ge2])
        _ ≤ Real.log (N : ℝ) / 16 := by linarith only [hlogN_nn]
        _ ≤ (M.rank : ℝ) := hlog16
    by_cases hN_small : N < 4096
    · have hlog_lt : Real.log (N : ℝ) < 16 := by
        have h1 : Real.log (N : ℝ) < Real.log ((2 : ℝ) ^ (12 : ℕ)) :=
          Real.log_lt_log hNpos (by exact_mod_cast hN_small)
        rw [Real.log_pow] at h1; norm_num at h1
        have hlog2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
        linarith only [h1, hlog2]
      have hr1 : (1 : ℝ) ≤ (M.rank : ℝ) := by exact_mod_cast hr_pos
      linarith only [hlog_lt, hr1]
    · push Not at hN_small
      have hlogN_ge : (8.3 : ℝ) ≤ Real.log (N : ℝ) := by
        have h2 := Real.log_le_log (by positivity) (by exact_mod_cast hN_small : (2 : ℝ) ^ 12 ≤ N)
        rw [Real.log_pow] at h2; norm_num at h2
        have hlog2 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        linarith only [h2, hlog2]
      by_cases hrk : k ≤ M.rank
      · have hlog3 : Real.log (1 / θ) < 1.2 := by
          have h1 : 1 / θ < 3 := by rw [div_lt_iff₀ hθ_pos]; linarith only [hθ_small]
          have h2 := Real.log_lt_log (by positivity) h1
          have h3 : Real.log 3 < 1.2 := by
            have h3lt : (3 : ℝ) < Real.exp 1.2 := by
              have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
              have h02 : (1.2 : ℝ) ≤ Real.exp 0.2 := by linarith [Real.add_one_le_exp (0.2 : ℝ)]
              rw [show Real.exp 1.2 = Real.exp 1 * Real.exp 0.2 by rw [← Real.exp_add]; norm_num]
              nlinarith only [he, h02]
            exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h3lt
          linarith only [h2, h3]
        have hk_ge : Real.log (N : ℝ) / 16 ≤ (k : ℝ) :=
          (div_le_div_of_nonneg_left (by linarith only [hlogN_ge]) (by positivity)
            (by linarith only [hlog3])).trans hk_ge_quarter
        have hcast : (k : ℝ) ≤ (M.rank : ℝ) := by exact_mod_cast hrk
        linarith only [hk_ge, hcast]
      · push Not at hrk
        have hN₀_ge_N : (N : ℝ) / 36 ≤ (N₀ : ℝ) / 2 := by
          have hpow_ge : (N : ℝ) * θ ^ 2 ≤ (1 / θ) ^ (2 * k) := by
            rw [← Real.exp_log (mul_pos hNpos (pow_pos hθ_pos 2)),
              ← Real.exp_log (pow_pos (div_pos one_pos hθ_pos) (2 * k))]
            refine Real.exp_le_exp.mpr ?_
            rw [Real.log_mul hNpos.ne' (pow_pos hθ_pos 2).ne', Real.log_pow, Real.log_pow]
            have hlog_inv : Real.log (1 / θ) = -Real.log θ := by rw [one_div, Real.log_inv]
            have h1 := (div_lt_iff₀ (show (0 : ℝ) < 2 * Real.log (1 / θ) by positivity)).mp
              (by linarith only [hk_gt_sub] : Real.log (N : ℝ) / (2 * Real.log (1 / θ)) < k + 1)
            push_cast; linarith only [h1, hlog_inv]
          have hθ2 : (1 / 9 : ℝ) ≤ θ ^ 2 := by
            linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 3) hθ_small.le 2]
          have hpow_ge_18 : (N : ℝ) / 9 ≤ (1 / θ) ^ (2 * k) := by
            linarith only [mul_le_mul_of_nonneg_left hθ2 hNpos.le, hpow_ge]
          have hN_ge : (4096 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_small
          linarith only [hpow_ge_18, hN₀_gt, hN_ge]
        have hchoose_symm : ((M.rank + k - 1).choose k : ℝ) ≤
            (Real.exp 1 * (2 * (k : ℝ)) / (M.rank : ℝ)) ^ M.rank := by
          have hsym : (M.rank + k - 1).choose k = (M.rank + k - 1).choose (M.rank - 1) := by
            rw [← Nat.choose_symm (by omega : k ≤ M.rank + k - 1)]; congr 1; omega
          have hle_choose : (M.rank + k - 1).choose (M.rank - 1) ≤ (M.rank + k).choose M.rank := by
            have heq : (M.rank + k - 1).choose (M.rank - 1) + (M.rank + k - 1).choose M.rank =
                (M.rank + k).choose M.rank := by
              conv_rhs => rw [show M.rank + k = (M.rank + k - 1) + 1 by omega,
                show M.rank = (M.rank - 1) + 1 by omega, Nat.choose_succ_succ]
              rw [Nat.succ_eq_add_one, show M.rank - 1 + 1 = M.rank by omega]
            omega
          have hcast : ((M.rank + k - 1).choose k : ℝ) ≤ ((M.rank + k).choose M.rank : ℝ) := by
            rw [hsym]; exact_mod_cast hle_choose
          refine hcast.trans ((choose_le_exp_mul_div_pow (M.rank + k) hr_pos).trans ?_)
          refine pow_le_pow_left₀ (by positivity) ?_ M.rank
          have hle2k : ((M.rank + k : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
            exact_mod_cast (by omega : M.rank + k ≤ 2 * k)
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hle2k (Real.exp_pos 1).le) hr_real_pos.le
        have hmain_le := hN₀_ge_N.trans (hB_rank_ge.trans (hB_rank_le.trans hchoose_symm))
        have hk_le_4log : (k : ℝ) ≤ 4 * Real.log (N : ℝ) := by
          have hlog87 : (1 / 8 : ℝ) ≤ Real.log (1 / θ) := by
            have h1 : (8 / 7 : ℝ) ≤ 1 / θ := by rw [le_div_iff₀ hθ_pos]; linarith only [hθ_hi]
            have h2 : (1 / 8 : ℝ) ≤ Real.log (8 / 7) := by
              linarith only [Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 8 / 7 by norm_num)]
            exact h2.trans (Real.log_le_log (by norm_num) h1)
          calc (k : ℝ) ≤ Real.log (N : ℝ) / (2 * Real.log (1 / θ)) := hk_le
            _ ≤ Real.log (N : ℝ) / (1 / 4) :=
                div_le_div_of_nonneg_left (by linarith only [hlogN_ge]) (by norm_num)
                  (by linarith only [hlog87])
            _ = 4 * Real.log (N : ℝ) := by ring
        have hbase_le : Real.exp 1 * (2 * (k : ℝ)) / (M.rank : ℝ) ≤
            24 * (Real.log (N : ℝ) / (M.rank : ℝ)) := by
          have he_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
          have hnum : Real.exp 1 * (2 * (k : ℝ)) ≤ 24 * Real.log (N : ℝ) := by
            calc Real.exp 1 * (2 * (k : ℝ)) ≤ 3 * (2 * (4 * Real.log (N : ℝ))) :=
                  mul_le_mul he_lt3.le (by linarith only [hk_le_4log]) (by positivity) (by norm_num)
              _ = 24 * Real.log (N : ℝ) := by ring
          calc Real.exp 1 * (2 * (k : ℝ)) / (M.rank : ℝ)
              ≤ (24 * Real.log (N : ℝ)) / (M.rank : ℝ) :=
                div_le_div_of_nonneg_right hnum hr_real_pos.le
            _ = 24 * (Real.log (N : ℝ) / (M.rank : ℝ)) := by ring
        have hpow_bound := hmain_le.trans (pow_le_pow_left₀ (by positivity) hbase_le M.rank)
        have hlog_bound := Real.log_le_log (by positivity) hpow_bound
        rw [Real.log_div hNpos.ne' (by norm_num), Real.log_pow] at hlog_bound
        have hlog36 : Real.log 36 < 4.15 := by
          have hlt : (36 : ℝ) < Real.exp 4 := by
            have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have h4 := pow_lt_pow_left₀ he (by norm_num) (by norm_num : 4 ≠ 0)
            rw [show Real.exp 1 ^ (4 : ℕ) = Real.exp 4 by rw [← Real.exp_nat_mul]; norm_num] at h4
            norm_num at h4; linarith only [h4]
          linarith only [(Real.log_lt_iff_lt_exp (by norm_num)).mpr hlt]
        have hhalf_le : Real.log (N : ℝ) / 2 ≤
            (M.rank : ℝ) * Real.log (24 * (Real.log (N : ℝ) / (M.rank : ℝ))) := by
          linarith only [hlog_bound, hlog36, hlogN_ge]
        by_contra hlt; push Not at hlt
        have hx16 : 16 ≤ Real.log (N : ℝ) / (M.rank : ℝ) := by
          rw [le_div_iff₀ hr_real_pos]; linarith only [hlt]
        have hmul := mul_lt_mul_of_pos_left (log_24_mul_lt_half hx16) hr_real_pos
        rw [show (M.rank : ℝ) * (Real.log (N : ℝ) / (M.rank : ℝ) / 2) =
            Real.log (N : ℝ) / 2 by field_simp] at hmul
        linarith only [hhalf_le, hmul]

/-- Approximate-rank lower bound for the `2^n × 2^n` identity matrix:
there exists `c > 0` such that for all `n > 0` and all `1 / 2^(n/2) ≤ ε ≤ 1 / 4`,
`rk_ε(I_{2^n}) ≥ c * n / (ε² * log₂(1 / ε))`. -/
theorem approxRank_identity_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 0 < n → ∀ (ε : ℝ),
      1 / (2 : ℝ) ^ ((n : ℝ) / 2) ≤ ε → ε ≤ 1 / 4 →
      approxRank ε (1 : Matrix (BitString n) (BitString n) ℝ) ≠ ⊤ ∧
      c * (n : ℝ) / (ε ^ 2 * Real.logb 2 (1 / ε)) ≤
        ((approxRank ε (1 : Matrix (BitString n) (BitString n) ℝ)).toNat : ℝ) := by
  refine ⟨1 / (1800 * Real.exp 1), by positivity, ?_⟩
  intro n hn ε hε_lo hε_hi
  have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity) hε_lo
  have hfin : approxRank ε (1 : Matrix (BitString n) (BitString n) ℝ) ≠ ⊤ :=
    approxRank_ne_top hε_pos.le _
  refine ⟨hfin, ?_⟩
  have hle_self : approxRank ε (1 : Matrix (BitString n) (BitString n) ℝ) ≤
      (approxRank ε (1 : Matrix (BitString n) (BitString n) ℝ)).toNat := by
    rw [ENat.natCast_toNat hfin]
  obtain ⟨M, hM_approx, hM_rank⟩ := approxRank_le_iff.mp hle_self
  have hdiag_ge : ∀ x : BitString n, 3 / 4 ≤ M x x := fun x => by
    have h := hM_approx x x; simp only [Matrix.one_apply_eq] at h; linarith [(abs_le.mp h).1]
  let D : Matrix (BitString n) (BitString n) ℝ := Matrix.diagonal fun x => (M x x)⁻¹
  let M' : Matrix (BitString n) (BitString n) ℝ := D * M
  have hM'_rank : M'.rank ≤ M.rank := Matrix.rank_mul_le_right D M
  have hM'_diag : ∀ x : BitString n, M' x x = 1 := fun x => by
    have hpos : M x x ≠ 0 := by linarith [hdiag_ge x]
    simp [M', D, Matrix.diagonal_mul, inv_mul_cancel₀ hpos]
  set θ : ℝ := ε / (1 - ε)
  have h1e_pos : 0 < 1 - ε := by linarith
  have hθ_pos : 0 < θ := div_pos hε_pos h1e_pos
  have hM'_off : ∀ x y : BitString n, x ≠ y → |M' x y| ≤ θ := by
    intro x y hxy
    have hpos : 0 < M x x := by linarith [hdiag_ge x]
    have hge : 1 - ε ≤ M x x := by
      have h := hM_approx x x; simp only [Matrix.one_apply_eq] at h; linarith [(abs_le.mp h).1]
    have hoff : |M x y| ≤ ε := by
      have h := hM_approx x y; simp only [Matrix.one_apply_ne hxy, sub_zero] at h; exact h
    simp only [M', D, Matrix.diagonal_mul, inv_mul_eq_div, abs_div, abs_of_pos hpos]
    exact div_le_div₀ hε_pos.le hoff h1e_pos hge
  have hcard : Fintype.card (BitString n) = 2 ^ n := by simp
  have hN2 : 2 ≤ Fintype.card (BitString n) := by
    rw [hcard]; exact (by norm_num : 2 = 2 ^ 1).le.trans (Nat.pow_le_pow_right (by norm_num) hn)
  have hsqrt_eq : Real.sqrt (Fintype.card (BitString n)) = (2 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]; congr 1; ring
  have hθ_lo : 1 / Real.sqrt (Fintype.card (BitString n)) ≤ θ := by
    rw [hsqrt_eq]
    exact hε_lo.trans (by rw [le_div_iff₀ h1e_pos]; nlinarith)
  have hθ_hi : θ ≤ 7 / 8 := by rw [div_le_iff₀ h1e_pos]; linarith
  have halon := rank_ge_of_diag_one_offDiag_le M' hN2 hθ_lo hθ_hi hM'_diag hM'_off
  have hθ_le : θ ≤ 4 / 3 * ε := by rw [div_le_iff₀ h1e_pos]; nlinarith
  have hlog_inv_le : Real.logb 2 (1 / θ) ≤ Real.logb 2 (1 / ε) :=
    Real.logb_le_logb_of_le one_lt_two (div_pos one_pos hθ_pos)
      (one_div_le_one_div_of_le hε_pos (by rw [le_div_iff₀ h1e_pos]; nlinarith))
  have hlog_inv_pos : 0 < Real.logb 2 (1 / θ) :=
    Real.logb_pos one_lt_two (by rw [one_lt_div hθ_pos]; linarith)
  have hlogN : Real.logb 2 (Fintype.card (BitString n)) = (n : ℝ) := by
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
      mul_one]
  rw [hlogN] at halon
  have hdenom : θ ^ 2 * Real.logb 2 (1 / θ) ≤ 3 * (ε ^ 2 * Real.logb 2 (1 / ε)) := by
    have hθ2 : θ ^ 2 ≤ (16 / 9 : ℝ) * ε ^ 2 := by
      linarith [pow_le_pow_left₀ hθ_pos.le hθ_le 2]
    have h1 := mul_le_mul hθ2 hlog_inv_le hlog_inv_pos.le (by positivity)
    have hlog_ε_pos : 0 < Real.logb 2 (1 / ε) :=
      Real.logb_pos one_lt_two (by rw [one_lt_div hε_pos]; linarith)
    nlinarith [mul_pos (pow_pos hε_pos 2) hlog_ε_pos]
  have hcast : (M'.rank : ℝ) ≤
      ((approxRank ε (1 : Matrix (BitString n) (BitString n) ℝ)).toNat : ℝ) := by
    exact_mod_cast hM'_rank.trans hM_rank
  calc (1 / (1800 * Real.exp 1)) * (n : ℝ) / (ε ^ 2 * Real.logb 2 (1 / ε))
      = (1 / (600 * Real.exp 1)) * (n : ℝ) / (3 * (ε ^ 2 * Real.logb 2 (1 / ε))) := by ring
    _ ≤ (1 / (600 * Real.exp 1)) * (n : ℝ) / (θ ^ 2 * Real.logb 2 (1 / θ)) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos (pow_pos hθ_pos 2) hlog_inv_pos) hdenom
    _ ≤ (M'.rank : ℝ) := halon
    _ ≤ ((approxRank ε (1 : Matrix (BitString n) (BitString n) ℝ)).toNat : ℝ) := hcast

end PerturbedIdentityLowerBound

end CslibFrontier.Matrix
