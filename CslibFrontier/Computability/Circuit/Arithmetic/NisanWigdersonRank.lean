module

public import CslibFrontier.Computability.Circuit.Arithmetic.RelativeRank
public import CslibFrontier.Computability.Circuit.Arithmetic.Word
public import CslibFrontier.Foundations.Data.MvPolynomial.SetMultilinearProd
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Nisan–Wigderson Set-Multilinear Polynomials and Full Relative Rank

Defines the family of set-multilinear Nisan–Wigderson polynomials over an arbitrary commutative
semiring `K` indexed by univariate polynomials of degree strictly less than `d / 2` over a finite
field `E`, and proves that their relative-rank matrices attain full column rank for every balanced
or near-balanced partition of the variable blocks.

## Main definitions

* `CslibFrontier.Computability.Circuit.Arithmetic.polyOfCoeffs`: the univariate polynomial of
  degree `< m` associated to a coefficient vector `Fin m → E`.
* `CslibFrontier.Computability.Circuit.Arithmetic.nwPoly`: the Nisan–Wigderson set-multilinear
  polynomial on `Fin d × E` summing over all polynomials of degree `< (d + 1) / 2`.

## Main results

* `CslibFrontier.Computability.Circuit.Arithmetic.isSetMultilinear_nwPoly`: `nwPoly` is
  set-multilinear across all `d` variable blocks.
* `CslibFrontier.Computability.Circuit.Arithmetic.rank_relMatrix_nwPoly_of_card`: for any
  partition `A ⊔ B = Finset.univ` with `|A| = (d + 1) / 2`, the relative-rank matrix of `nwPoly`
  has full column rank `|E| ^ (d / 2)`.
* `CslibFrontier.Computability.Circuit.Arithmetic.relRank_nwPoly_of_card`: exact relative rank
  `|E| ^ (-(d % 2) / 2)` on balanced and near-balanced partitions.
* `CslibFrontier.Computability.Circuit.Arithmetic.nwPoly_full_relRank_balanced`: for any balanced
  symmetric word `w ∈ {k, -k}^d` (`k ≥ 1`, `∑ w_i = 0`), `nwPoly` attains relative rank `1`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open Cslib.Circuits.Arithmetic MvPolynomial

section Definitions

variable {K E : Type*}

/-- The polynomial `∑ r, c r * X ^ r` of degree strictly less than `m` associated to a coefficient
vector `c : Fin m → E`. -/
noncomputable def polyOfCoeffs [CommSemiring E] {m : ℕ} (c : Fin m → E) : Polynomial E :=
  ((Polynomial.degreeLTEquiv E m).symm c).1

/-- `polyOfCoeffs c` has degree strictly less than `m`. -/
theorem degree_polyOfCoeffs_lt [CommSemiring E] {m : ℕ} (c : Fin m → E) :
    (polyOfCoeffs c).degree < m :=
  Polynomial.mem_degreeLT.mp ((Polynomial.degreeLTEquiv E m).symm c).2

/-- Every polynomial of degree strictly less than `m` is `polyOfCoeffs c` for a unique `c`. -/
theorem existsUnique_polyOfCoeffs [CommSemiring E] {m : ℕ} {f : Polynomial E}
    (hf : f.degree < m) : ∃! c : Fin m → E, polyOfCoeffs c = f := by
  refine ⟨Polynomial.degreeLTEquiv E m ⟨f, Polynomial.mem_degreeLT.mpr hf⟩, ?_, ?_⟩
  · simp [polyOfCoeffs]
  · intro c hc
    have hsub : ((Polynomial.degreeLTEquiv E m).symm c) = ⟨f, Polynomial.mem_degreeLT.mpr hf⟩ :=
      Subtype.ext hc
    exact (LinearEquiv.symm_apply_eq _).mp hsub

/-- Two polynomials of degree strictly less than `m ≤ d` agreeing on `d` distinct points are
equal. -/
theorem polyOfCoeffs_eval_injective [Field E] {d m : ℕ} (hm : m ≤ d) (emb : Fin d ↪ E) :
    Function.Injective (fun c : Fin m → E => fun j : Fin d => (polyOfCoeffs c).eval (emb j)) := by
  intro c₁ c₂ h
  have hdeg₁ : (polyOfCoeffs c₁).degree < (Finset.univ : Finset (Fin d)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_lt_of_le (degree_polyOfCoeffs_lt c₁) (WithBot.coe_le_coe.mpr hm)
  have hdeg₂ : (polyOfCoeffs c₂).degree < (Finset.univ : Finset (Fin d)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_lt_of_le (degree_polyOfCoeffs_lt c₂) (WithBot.coe_le_coe.mpr hm)
  have hpoly : polyOfCoeffs c₁ = polyOfCoeffs c₂ :=
    Polynomial.eq_of_degrees_lt_of_eval_index_eq (Finset.univ : Finset (Fin d))
      (fun _ _ _ _ heq => emb.injective heq) hdeg₁ hdeg₂ fun j _ => congrFun h j
  have hsub : ((Polynomial.degreeLTEquiv E m).symm c₁) = (Polynomial.degreeLTEquiv E m).symm c₂ :=
    Subtype.ext hpoly
  exact (Polynomial.degreeLTEquiv E m).symm.injective hsub

/-- The set-multilinear Nisan–Wigderson polynomial over `K` associated to an embedding
`emb : Fin d ↪ E` into a finite field `E`, summing over all univariate polynomials over `E` of
degree strictly less than `(d + 1) / 2`. -/
noncomputable def nwPoly (K : Type*) [CommSemiring K] {E : Type*} [Field E] [Fintype E]
    {d : ℕ} (emb : Fin d ↪ E) : MvPolynomial (Fin d × E) K :=
  ∑ c : Fin ((d + 1) / 2) → E,
    ∏ j : Fin d, MvPolynomial.X (j, (polyOfCoeffs c).eval (emb j))

/-- `nwPoly K emb` is set-multilinear on all `d` blocks. -/
theorem isSetMultilinear_nwPoly [CommSemiring K] [Field E] [Fintype E] {d : ℕ}
    (emb : Fin d ↪ E) :
    MvPolynomial.IsSetMultilinear Prod.fst Finset.univ (nwPoly K emb) := by
  refine MvPolynomial.IsSetMultilinear.sum Finset.univ fun c _ => ?_
  have hprod := MvPolynomial.IsSetMultilinear.prod (K := K) (blk := (Prod.fst : Fin d × E → Fin d))
    (s := (Finset.univ : Finset (Fin d))) (T := fun j => {j})
    (fun j₁ _ j₂ _ hne => Finset.disjoint_singleton.mpr hne)
    (fun j _ => MvPolynomial.isSetMultilinear_X Prod.fst (j, (polyOfCoeffs c).eval (emb j)))
  simpa using hprod

/-- The coefficient of a set-multilinear monomial `y : Fin d → E` in `nwPoly K emb` is `1` when
`y` is the evaluation table of a polynomial of degree `< (d + 1) / 2`. -/
theorem coeff_nwPoly_blockMonomial_eq_one [CommSemiring K] [Field E] [Fintype E] {d : ℕ}
    (emb : Fin d ↪ E) (y : Fin d → E)
    (hy : ∃ f : Polynomial E, f.degree < ((d + 1) / 2 : ℕ) ∧ ∀ j, f.eval (emb j) = y j) :
    (nwPoly K emb).coeff (blockMonomial Prod.fst Finset.univ (BlockChoice.ofProd Finset.univ y)) =
      1 := by
  classical
  have hmd : (d + 1) / 2 ≤ d := by omega
  obtain ⟨f, hfdeg, hfeval⟩ := hy
  obtain ⟨c₀, hc₀, -⟩ := existsUnique_polyOfCoeffs hfdeg
  rw [nwPoly, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.prod_X_eq_monomial_blockMonomial_ofProd, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single c₀]
  · rw [ite_eq_left]
    congr 2
    funext j
    rw [hc₀, hfeval j]
  · intro c _ hne
    rw [ite_eq_right]
    intro h
    apply hne
    have h' := BlockChoice.ofProd_injective (blockMonomial_injective _ _ h)
    apply polyOfCoeffs_eval_injective hmd emb
    funext j
    dsimp only
    rw [congrFun h' j, hc₀, hfeval j]
  · intro hmem
    exact absurd (Finset.mem_univ c₀) hmem

/-- The coefficient of a set-multilinear monomial `y : Fin d → E` in `nwPoly K emb` is `0` when
no polynomial of degree `< (d + 1) / 2` evaluates to `y`. -/
theorem coeff_nwPoly_blockMonomial_eq_zero [CommSemiring K] [Field E] [Fintype E] {d : ℕ}
    (emb : Fin d ↪ E) (y : Fin d → E)
    (hy : ¬ ∃ f : Polynomial E, f.degree < ((d + 1) / 2 : ℕ) ∧ ∀ j, f.eval (emb j) = y j) :
    (nwPoly K emb).coeff (blockMonomial Prod.fst Finset.univ (BlockChoice.ofProd Finset.univ y)) =
      0 := by
  classical
  rw [nwPoly, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.prod_X_eq_monomial_blockMonomial_ofProd, MvPolynomial.coeff_monomial]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [ite_eq_right]
  intro h
  have h' := BlockChoice.ofProd_injective (blockMonomial_injective _ _ h)
  exact hy ⟨polyOfCoeffs c, degree_polyOfCoeffs_lt c, fun j => congrFun h' j⟩

end Definitions

section FullRank

private theorem blockMonomial_add_eq_ofProd {E : Type*} {d : ℕ} {A B : Finset (Fin d)}
    (hAB : Disjoint A B) (hU : A ∪ B = Finset.univ)
    (r : BlockChoice (Prod.fst : Fin d × E → Fin d) A)
    (c : BlockChoice (Prod.fst : Fin d × E → Fin d) B) :
    blockMonomial Prod.fst A r + blockMonomial Prod.fst B c =
      blockMonomial Prod.fst Finset.univ (BlockChoice.ofProd Finset.univ fun j =>
        if hA : j ∈ A then (r ⟨j, hA⟩).1.2
        else (c ⟨j, (Finset.mem_union.mp (hU.symm ▸ Finset.mem_univ j)).resolve_left hA⟩).1.2) := by
  classical
  ext ⟨j, x⟩
  rw [Finsupp.add_apply, blockMonomial_apply, blockMonomial_apply, blockMonomial_apply]
  simp only [Finset.mem_univ, dite_true, BlockChoice.ofProd]
  by_cases hA : j ∈ A
  · have hB : j ∉ B := Finset.disjoint_left.mp hAB hA
    rw [dite_eq_left hA, dite_eq_right hB, add_zero]
    have hr1 : (r ⟨j, hA⟩).1.1 = j := (r ⟨j, hA⟩).2
    have hpair : (r ⟨j, hA⟩ : Fin d × E) = (j, (r ⟨j, hA⟩).1.2) := Prod.ext hr1 rfl
    rw [dite_eq_left hA]
    conv_lhs => rw [hpair]
  · have hB : j ∈ B := (Finset.mem_union.mp (hU.symm ▸ Finset.mem_univ j)).resolve_left hA
    rw [dite_eq_right hA, dite_eq_left hB, zero_add]
    have hc1 : (c ⟨j, hB⟩).1.1 = j := (c ⟨j, hB⟩).2
    have hpair : (c ⟨j, hB⟩ : Fin d × E) = (j, (c ⟨j, hB⟩).1.2) := Prod.ext hc1 rfl
    rw [dite_eq_right hA]
    conv_lhs => rw [hpair]

variable {K E : Type*} [Field K] [Field E] [Fintype E]

/-- Full column rank of the relative-rank matrix of `nwPoly K emb` on any partition `A ⊔ B = univ`
with `|A| = (d + 1) / 2`. -/
theorem rank_relMatrix_nwPoly_of_card {d : ℕ} (emb : Fin d ↪ E) {A B : Finset (Fin d)}
    (hAB : Disjoint A B) (hU : A ∪ B = Finset.univ) (hAcard : A.card = (d + 1) / 2) :
    (relMatrix Prod.fst A B (nwPoly K emb)).rank = Fintype.card E ^ (d / 2) := by
  classical
  have hBcard : B.card = d / 2 := by
    have htot := Finset.card_union_of_disjoint hAB
    rw [hU, Finset.card_univ, Fintype.card_fin, hAcard] at htot
    omega
  have hcardB_choice :
      Fintype.card (BlockChoice (Prod.fst : Fin d × E → Fin d) B) = Fintype.card E ^ (d / 2) := by
    rw [card_blockChoice, ← hBcard]
    have hfib : ∀ i : Fin d, Fintype.card {x : Fin d × E // x.1 = i} = Fintype.card E := fun i =>
      Fintype.card_congr
        { toFun := fun x => x.1.2
          invFun := fun e => ⟨(i, e), rfl⟩
          left_inv := fun ⟨⟨j, e⟩, hj⟩ => by subst hj; rfl
          right_inv := fun _ => rfl }
    simp [hfib]
  refine le_antisymm ((Matrix.rank_le_card_width _).trans hcardB_choice.le) ?_
  rw [← hcardB_choice]
  have hexS : ∃ S : Finset (Fin d), B ⊆ S ∧ S.card = (d + 1) / 2 := by
    by_cases he : d % 2 = 0
    · exact ⟨B, Finset.Subset.refl B, by omega⟩
    · have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨j₀, hj₀⟩ := hAne
      have hj₀B : j₀ ∉ B := Finset.disjoint_left.mp hAB hj₀
      refine ⟨insert j₀ B, Finset.subset_insert j₀ B, ?_⟩
      rw [Finset.card_insert_of_notMem hj₀B, hBcard]
      omega
  obtain ⟨S, hBS, hScard⟩ := hexS
  have hemb_inj : ∀ T : Finset (Fin d), Set.InjOn emb (T : Set (Fin d)) :=
    fun _ _ _ _ _ h => emb.injective h
  let val : BlockChoice (Prod.fst : Fin d × E → Fin d) B → Fin d → E :=
    fun c j => if hj : j ∈ B then (c ⟨j, hj⟩).1.2 else 0
  let interpPoly : BlockChoice (Prod.fst : Fin d × E → Fin d) B → Polynomial E :=
    fun c => Lagrange.interpolate S emb (val c)
  let ρ : BlockChoice (Prod.fst : Fin d × E → Fin d) B →
      BlockChoice (Prod.fst : Fin d × E → Fin d) A :=
    fun c i => ⟨(i.1, (interpPoly c).eval (emb i.1)), rfl⟩
  have hsub : (relMatrix Prod.fst A B (nwPoly K emb)).submatrix ρ id = 1 := by
    ext c c'
    rw [Matrix.submatrix_apply, id, relMatrix_apply, blockMonomial_add_eq_ofProd hAB hU,
      Matrix.one_apply]
    by_cases hcc' : c = c'
    · subst hcc'
      rw [ite_eq_left rfl]
      refine coeff_nwPoly_blockMonomial_eq_one emb _ ⟨interpPoly c, ?_, fun j => ?_⟩
      · rw [← hScard]
        exact Lagrange.degree_interpolate_lt (val c) (hemb_inj S)
      · by_cases hA : j ∈ A
        · simp [hA, ρ]
        · have hB : j ∈ B := (Finset.mem_union.mp (hU.symm ▸ Finset.mem_univ j)).resolve_left hA
          simp only [dite_eq_right hA]
          rw [Lagrange.eval_interpolate_at_node (val c) (hemb_inj S) (hBS hB)]
          simp [val, hB]
    · rw [ite_eq_right hcc']
      refine coeff_nwPoly_blockMonomial_eq_zero emb _ ?_
      rintro ⟨f, hfdeg, hfeval⟩
      apply hcc'
      have hdeg_f : f.degree < A.card := by rwa [hAcard]
      have hdeg_fc : (interpPoly c).degree < A.card := by
        rw [hAcard, ← hScard]
        exact Lagrange.degree_interpolate_lt (val c) (hemb_inj S)
      have hagreeA : ∀ j ∈ A, f.eval (emb j) = (interpPoly c).eval (emb j) := fun j hj => by
        simpa [hj, ρ] using hfeval j
      have hfeq : f = interpPoly c :=
        Polynomial.eq_of_degrees_lt_of_eval_index_eq A (hemb_inj A) hdeg_f hdeg_fc hagreeA
      funext ⟨j, hjB⟩
      have hjA : j ∉ A := Finset.disjoint_right.mp hAB hjB
      have h1 : f.eval (emb j) = (c' ⟨j, hjB⟩).1.2 := by simpa [hjA] using hfeval j
      have h2 : (interpPoly c).eval (emb j) = (c ⟨j, hjB⟩).1.2 := by
        rw [Lagrange.eval_interpolate_at_node (val c) (hemb_inj S) (hBS hjB)]
        simp [val, hjB]
      apply Subtype.ext
      apply Prod.ext
      · exact (c ⟨j, hjB⟩).2.trans (c' ⟨j, hjB⟩).2.symm
      · rw [← h2, ← hfeq, h1]
  calc Fintype.card (BlockChoice (Prod.fst : Fin d × E → Fin d) B)
      = (1 : Matrix (BlockChoice (Prod.fst : Fin d × E → Fin d) B) _ K).rank := by
          rw [Matrix.rank_one]
    _ = ((relMatrix Prod.fst A B (nwPoly K emb)).submatrix ρ id).rank := by rw [hsub]
    _ ≤ (relMatrix Prod.fst A B (nwPoly K emb)).rank := Matrix.rank_submatrix_le _ _ _

/-- Exact relative rank `|E| ^ (-(d % 2) / 2)` of `nwPoly K emb` on balanced and near-balanced
partitions. -/
theorem relRank_nwPoly_of_card {d : ℕ} (emb : Fin d ↪ E) {A B : Finset (Fin d)}
    (hAB : Disjoint A B) (hU : A ∪ B = Finset.univ) (hAcard : A.card = (d + 1) / 2) :
    relRank Prod.fst A B (nwPoly K emb) =
      (Fintype.card E : ℝ) ^ (-((d % 2 : ℕ) : ℝ) / 2) := by
  have hBcard : B.card = d / 2 := by
    have htot := Finset.card_union_of_disjoint hAB
    rw [hU, Finset.card_univ, Fintype.card_fin, hAcard] at htot
    omega
  have hfib : ∀ i : Fin d, Fintype.card {x : Fin d × E // x.1 = i} = Fintype.card E := fun i =>
    Fintype.card_congr
      { toFun := fun x => x.1.2
        invFun := fun e => ⟨(i, e), rfl⟩
        left_inv := fun ⟨⟨j, e⟩, hj⟩ => by subst hj; rfl
        right_inv := fun _ => rfl }
  have hcardA : Fintype.card (BlockChoice (Prod.fst : Fin d × E → Fin d) A) =
      Fintype.card E ^ ((d + 1) / 2) := by
    rw [card_blockChoice, ← hAcard]
    simp [hfib]
  have hcardB : Fintype.card (BlockChoice (Prod.fst : Fin d × E → Fin d) B) =
      Fintype.card E ^ (d / 2) := by
    rw [card_blockChoice, ← hBcard]
    simp [hfib]
  have hEpos : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
  rw [relRank, rank_relMatrix_nwPoly_of_card emb hAB hU hAcard, hcardA, hcardB,
    ← pow_add, Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
    Real.sqrt_eq_rpow, ← Real.rpow_mul hEpos.le, ← Real.rpow_sub hEpos]
  congr 1
  have hdiv : (d + 1) / 2 = d / 2 + d % 2 := by omega
  rw [hdiv]
  push_cast
  ring

/-- For any balanced symmetric word `w ∈ {k, -k}^d` (`k ≥ 1`, `∑ w_i = 0`), `nwPoly K emb` attains
full relative rank `1` and matrix rank `|E| ^ (d / 2)`. -/
theorem nwPoly_full_relRank_balanced {k d : ℕ} (hk : 1 ≤ k) (emb : Fin d ↪ E)
    (w : Fin d → ℤ) (hw : ∀ i, w i = (k : ℤ) ∨ w i = -(k : ℤ)) (hsum : ∑ i, w i = 0) :
    relRank Prod.fst (wordPos w) (wordNeg w) (nwPoly K emb) = 1 ∧
      (relMatrix Prod.fst (wordPos w) (wordNeg w) (nwPoly K emb)).rank =
        Fintype.card E ^ (d / 2) := by
  have hdisj : Disjoint (wordPos w) (wordNeg w) := by
    rw [← compl_wordPos]
    exact disjoint_compl_right
  have hunion : wordPos w ∪ wordNeg w = Finset.univ := by
    rw [← compl_wordPos]
    exact Finset.union_compl (wordPos w)
  have hsum_eq : ∑ i : Fin d, w i =
      (k : ℤ) * ((wordPos w).card : ℤ) - (k : ℤ) * ((wordNeg w).card : ℤ) := by
    have hP : ∑ i ∈ wordPos w, w i = (k : ℤ) * ((wordPos w).card : ℤ) := by
      have hval : ∀ i ∈ wordPos w, w i = (k : ℤ) := fun i hi => by
        have h0 : 0 ≤ w i := mem_wordBlocks.mp hi
        rcases hw i with h | h <;> omega
      rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hN : ∑ i ∈ wordNeg w, w i = -((k : ℤ) * ((wordNeg w).card : ℤ)) := by
      have hval : ∀ i ∈ wordNeg w, w i = -(k : ℤ) := fun i hi => by
        have h0 : w i < 0 := mem_wordBlocks.mp hi
        rcases hw i with h | h <;> omega
      rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [← hunion, Finset.sum_union hdisj, hP, hN, sub_eq_add_neg]
  have hcard_eq : (wordPos w).card = (wordNeg w).card := by
    have hk0 : (k : ℤ) ≠ 0 := by omega
    have hdiff : (k : ℤ) * (((wordPos w).card : ℤ) - ((wordNeg w).card : ℤ)) = 0 := by
      linarith
    have h0 := (mul_eq_zero.mp hdiff).resolve_left hk0
    omega
  have htot : (wordPos w).card + (wordNeg w).card = d := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hAcard : (wordPos w).card = (d + 1) / 2 := by omega
  have hmod : d % 2 = 0 := by omega
  constructor
  · rw [relRank_nwPoly_of_card emb hdisj hunion hAcard, hmod]
    simp
  · exact rank_relMatrix_nwPoly_of_card emb hdisj hunion hAcard

end FullRank

end CslibFrontier.Computability.Circuit.Arithmetic
