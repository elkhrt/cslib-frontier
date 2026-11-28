module

public import CslibFrontier.Computability.Circuit.Arithmetic.SetMultilinear
public import CslibFrontier.Foundations.Data.MvPolynomial.SetMultilinearProjection
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Semantic-to-Syntactic Normalization and Product Decomposition for Set-Multilinear Formulas

Develops structural normal-form theorems for unbounded fan-in set-multilinear arithmetic formulas
over an integral domain or field:

1. **Semantic-to-syntactic normalization**: any formula whose gates each compute a polynomial
   set-multilinear on some block subset (`IsSemSetMultilinear`) can be normalized into a
   syntactically set-multilinear formula (`SPFormula.IsSetMultilinear`) computing the same
   polynomial without increasing `nodeCount`, `leafSize`, or `productDepth`.
2. **Geometric-decay product decomposition (Product Lemma)**: any semantically (or syntactically)
   set-multilinear formula over a field with at most `s` leaves on `d ≥ 6` blocks can be written
   as a sum of `t ≤ s` products of set-multilinear polynomials whose factor degrees decay
   geometrically in `[(1 / 3) ^ (j + 1) * d, (2 / 3) ^ (j + 1) * d]` down to degree `1`.

## Main definitions

* `CslibFrontier.Computability.Circuit.Arithmetic.IsSemSetMultilinear`: semantic
  set-multilinearity of an unbounded fan-in arithmetic formula.

## Main results

* `CslibFrontier.Computability.Circuit.Arithmetic.isSemSetMultilinear_of_isSetMultilinear`:
  syntactic set-multilinearity implies semantic set-multilinearity.
* `CslibFrontier.Computability.Circuit.Arithmetic.exists_isSetMultilinear_of_isSemSetMultilinear`:
  size- and product-depth-preserving normalization from semantic to syntactic set-multilinearity.
* `CslibFrontier.Computability.Circuit.Arithmetic.exists_product_decomp_of_isSemSetMultilinear`:
  geometric-decay product decomposition of arbitrary-depth set-multilinear formulas.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open Cslib.Circuits Cslib.Circuits.Arithmetic Function MvPolynomial

section SemanticNormalization

variable {K : Type*} {N d : ℕ}

/-- Semantic set-multilinearity: every internal gate of an unbounded fan-in arithmetic formula
computes a polynomial set-multilinear on some subset of the variable blocks. -/
def IsSemSetMultilinear [CommSemiring K] (blk : Fin N → Fin d) : SPFormula K N → Prop
  | .input _ => True
  | .gate op args =>
      (∃ S : Finset (Fin d),
        MvPolynomial.IsSetMultilinear blk S (SPFormula.polynomial (Formula.gate op args)))
      ∧ ∀ j, IsSemSetMultilinear blk (args j)

/-- Every syntactically set-multilinear formula is semantically set-multilinear. -/
theorem isSemSetMultilinear_of_isSetMultilinear [CommSemiring K] {blk : Fin N → Fin d}
    {F : SPFormula K N} {S : Finset (Fin d)} (h : F.IsSetMultilinear blk S) :
    IsSemSetMultilinear blk F := by
  induction h with
  | input _ => exact trivial
  | const a => exact ⟨⟨∅, isSetMultilinear_C blk a⟩, fun j => j.elim0⟩
  | add c F S hF ih =>
    refine ⟨⟨S, (SPFormula.IsSetMultilinear.add c F S hF).isSetMultilinear_polynomial⟩, ih⟩
  | mul F T hT hF ih =>
    refine ⟨⟨Finset.univ.biUnion T,
      (SPFormula.IsSetMultilinear.mul F T hT hF).isSetMultilinear_polynomial⟩, ih⟩

private theorem blockSet_eq_of_isSetMultilinear_ne_zero [CommSemiring K] {σ : Type*}
    {blk : σ → Fin d} {S₁ S₂ : Finset (Fin d)} {f : MvPolynomial σ K}
    (hf : f ≠ 0) (h₁ : MvPolynomial.IsSetMultilinear blk S₁ f)
    (h₂ : MvPolynomial.IsSetMultilinear blk S₂ f) : S₁ = S₂ := by
  classical
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hf
  have hm₁ : m.mapDomain blk = ∑ i ∈ S₁, Finsupp.single i 1 :=
    (MvPolynomial.mem_range_blockMonomial_iff (blk := blk) (S := S₁)).mp (h₁ m hm)
  have hm₂ : m.mapDomain blk = ∑ i ∈ S₂, Finsupp.single i 1 :=
    (MvPolynomial.mem_range_blockMonomial_iff (blk := blk) (S := S₂)).mp (h₂ m hm)
  ext i
  have hval := DFunLike.congr_fun (hm₁.symm.trans hm₂) i
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq'] at hval
  by_cases hi₁ : i ∈ S₁ <;> by_cases hi₂ : i ∈ S₂ <;> simp_all

private theorem pairwiseDisjoint_and_biUnion_of_prod_isSetMultilinear [CommRing K] [IsDomain K]
    {σ : Type*} {blk : σ → Fin d} {m : ℕ} {T : Fin m → Finset (Fin d)}
    {f : Fin m → MvPolynomial σ K} {S : Finset (Fin d)}
    (hne : ∀ j, f j ≠ 0) (hT : ∀ j, MvPolynomial.IsSetMultilinear blk (T j) (f j))
    (hprod : MvPolynomial.IsSetMultilinear blk S (∏ j, f j)) :
    Pairwise (Disjoint on T) ∧ S = Finset.univ.biUnion T := by
  classical
  have hprod_ne : (∏ j, f j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hne j
  have hwh_j : ∀ j, (f j).IsWeightedHomogeneous (fun v => Finsupp.single (blk v) (1 : ℕ))
      (∑ i ∈ T j, Finsupp.single i 1) :=
    fun j => (MvPolynomial.isSetMultilinear_iff_isWeightedHomogeneous (blk := blk)).mp (hT j)
  have hwh_prod : (∏ j, f j).IsWeightedHomogeneous (fun v => Finsupp.single (blk v) (1 : ℕ))
      (∑ j, ∑ i ∈ T j, Finsupp.single i 1) :=
    MvPolynomial.IsWeightedHomogeneous.prod Finset.univ f _ fun j _ => hwh_j j
  have hwh_S : (∏ j, f j).IsWeightedHomogeneous (fun v => Finsupp.single (blk v) (1 : ℕ))
      (∑ i ∈ S, Finsupp.single i 1) :=
    (MvPolynomial.isSetMultilinear_iff_isWeightedHomogeneous (blk := blk)).mp hprod
  obtain ⟨mon, hmon⟩ := MvPolynomial.support_nonempty.mpr hprod_ne
  have h1 := hwh_S (MvPolynomial.mem_support_iff.mp hmon)
  have h2 := hwh_prod (MvPolynomial.mem_support_iff.mp hmon)
  have heq : (∑ i ∈ S, Finsupp.single i (1 : ℕ)) = ∑ j, ∑ i ∈ T j, Finsupp.single i 1 :=
    h1.symm.trans h2
  have hpt : ∀ i : Fin d, (if i ∈ S then (1 : ℕ) else 0) =
      ∑ j : Fin m, if i ∈ T j then 1 else 0 := fun i => by
    have := DFunLike.congr_fun heq i
    simpa [Finsupp.finsetSum_apply, Finsupp.single_apply] using this
  constructor
  · intro j₁ j₂ hne_j
    change Disjoint (T j₁) (T j₂)
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have hsum := hpt i
    have hge : 2 ≤ ∑ j : Fin m, if i ∈ T j then 1 else 0 := by
      have hpair : ({j₁, j₂} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset (f := fun j => if i ∈ T j then 1 else 0) hpair
      rw [Finset.sum_pair hne_j, ite_eq_left hi₁, ite_eq_left hi₂] at hle
      exact hle
    by_cases hiS : i ∈ S
    · rw [ite_eq_left hiS] at hsum; omega
    · rw [ite_eq_right hiS] at hsum; omega
  · ext i
    have hsum := hpt i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro hiS
      rw [ite_eq_left hiS] at hsum
      by_contra hall
      push Not at hall
      have hzero : (∑ j : Fin m, if i ∈ T j then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => ite_eq_right (hall j)
      omega
    · rintro ⟨j₀, hj₀⟩
      by_contra hiS
      rw [ite_eq_right hiS] at hsum
      have hpos : 1 ≤ ∑ j : Fin m, if i ∈ T j then 1 else 0 := by
        have hle := Finset.single_le_sum (f := fun j => if i ∈ T j then 1 else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀)
        simpa [hj₀] using hle
      omega

/-- Semantic-to-syntactic normalization: over any integral domain, every semantically
set-multilinear formula computing a polynomial set-multilinear on `S` can be normalized into a
syntactically set-multilinear formula on `S` computing the same polynomial without increasing
`nodeCount`, `leafSize`, or `productDepth`. -/
theorem exists_isSetMultilinear_of_isSemSetMultilinear [CommRing K] [IsDomain K]
    {blk : Fin N → Fin d} {F : SPFormula K N} {S : Finset (Fin d)}
    (hsem : IsSemSetMultilinear blk F)
    (hS : MvPolynomial.IsSetMultilinear blk S F.polynomial) :
    ∃ F' : SPFormula K N,
      F'.IsSetMultilinear blk S ∧
      F'.polynomial = F.polynomial ∧
      F'.nodeCount ≤ F.nodeCount ∧
      F'.leafSize ≤ F.leafSize ∧
      F'.productDepth ≤ F.productDepth := by
  classical
  induction F generalizing S with
  | input i =>
    have hne : (MvPolynomial.X i : MvPolynomial (Fin N) K) ≠ 0 := MvPolynomial.X_ne_zero i
    have hSeq : S = {blk i} :=
      blockSet_eq_of_isSetMultilinear_ne_zero hne hS (MvPolynomial.isSetMultilinear_X blk i)
    subst hSeq
    exact ⟨.input i, .input i, rfl, le_rfl, le_rfl, le_rfl⟩
  | gate op args ih =>
    by_cases hzero : SPFormula.polynomial (Formula.gate op args) = 0
    · refine ⟨SPFormula.zero, SPFormula.isSetMultilinear_zero S,
        SPFormula.polynomial_zero.trans hzero.symm, ?_, ?_, ?_⟩
      · rw [SPFormula.nodeCount_zero]
        exact Formula.nodeCount_pos _
      · simp [SPFormula.zero, Formula.leafSize_gate]
      · rw [SPFormula.productDepth_zero]
        exact Nat.zero_le _
    · cases op with
      | const a =>
        have hSeq : S = ∅ :=
          blockSet_eq_of_isSetMultilinear_ne_zero hzero hS (MvPolynomial.isSetMultilinear_C blk a)
        subst hSeq
        have heq : Formula.gate (SigmaPiOp.const a) args = SPFormula.const a := by
          congr 1
          exact Subsingleton.elim args Fin.elim0
        rw [heq]
        exact ⟨SPFormula.const a, .const a, rfl, le_rfl, le_rfl, le_rfl⟩
      | add m c =>
        have hargs_sem : ∀ j, IsSemSetMultilinear blk (args j) := hsem.2
        set J : Finset (Fin m) :=
          Finset.univ.filter fun j =>
            SPFormula.polynomial (args j) ≠ 0 ∧
              MvPolynomial.IsSetMultilinear blk S (SPFormula.polynomial (args j))
        have hchild : ∀ j : J,
            ∃ G : SPFormula K N,
              G.IsSetMultilinear blk S ∧
              G.polynomial = SPFormula.polynomial (args j.1) ∧
              G.nodeCount ≤ (args j.1).nodeCount ∧
              G.leafSize ≤ (args j.1).leafSize ∧
              G.productDepth ≤ SPFormula.productDepth (args j.1) := fun j =>
          ih j.1 (hargs_sem j.1) (Finset.mem_filter.mp j.2).2.2
        choose G hGsm hGpoly hGnode hGleaf hGdepth using hchild
        let eJ := J.equivFin
        let F' : SPFormula K N :=
          SPFormula.add (fun r : Fin J.card => c (eJ.symm r).1) fun r => G (eJ.symm r)
        refine ⟨F', .add _ _ S fun r => hGsm (eJ.symm r), ?_, ?_, ?_, ?_⟩
        · have hproj : smProj blk S (SPFormula.polynomial (Formula.gate (SigmaPiOp.add m c) args)) =
              SPFormula.polynomial (Formula.gate (SigmaPiOp.add m c) args) :=
            MvPolynomial.smProj_eq_self_iff.mpr hS
          rw [← hproj]
          change (∑ r : Fin J.card,
              MvPolynomial.C (c (eJ.symm r).1) * (G (eJ.symm r)).polynomial) =
            smProj blk S (∑ j : Fin m, MvPolynomial.C (c j) * SPFormula.polynomial (args j))
          rw [map_sum]
          have hterm : ∀ j : Fin m,
              smProj blk S (MvPolynomial.C (c j) * SPFormula.polynomial (args j)) =
                if j ∈ J then MvPolynomial.C (c j) * SPFormula.polynomial (args j) else 0 :=
            fun j => by
              rw [MvPolynomial.C_mul', map_smul]
              by_cases hj : j ∈ J
              · rw [ite_eq_left hj,
                  MvPolynomial.smProj_eq_self_iff.mpr (Finset.mem_filter.mp hj).2.2]
              · rw [ite_eq_right hj]
                by_cases hj0 : SPFormula.polynomial (args j) = 0
                · simp [hj0]
                · have hnotS : ¬ MvPolynomial.IsSetMultilinear blk S
                      (SPFormula.polynomial (args j)) := by
                    intro hsmS
                    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0, hsmS⟩)
                  have hexT : ∃ T, MvPolynomial.IsSetMultilinear blk T
                      (SPFormula.polynomial (args j)) := by
                    cases hgj : args j with
                    | input v => exact ⟨{blk v}, MvPolynomial.isSetMultilinear_X blk v⟩
                    | gate op' args' =>
                      have := hargs_sem j
                      rw [hgj] at this
                      exact this.1
                  obtain ⟨T, hT⟩ := hexT
                  have hneST : S ≠ T := by
                    rintro rfl
                    exact hnotS hT
                  rw [hT.smProj_eq_zero hneST, smul_zero]
          simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [← Finset.sum_coe_sort J (fun j =>
            MvPolynomial.C (c j) * SPFormula.polynomial (args j))]
          refine Fintype.sum_equiv eJ.symm _ _ fun r => ?_
          rw [hGpoly]
        · rw [Formula.nodeCount_gate, Formula.nodeCount_gate]
          refine Nat.add_le_add_right ?_ 1
          calc ∑ r : Fin J.card, (G (eJ.symm r)).nodeCount
              ≤ ∑ r : Fin J.card, (args (eJ.symm r).1).nodeCount :=
                Finset.sum_le_sum fun r _ => hGnode (eJ.symm r)
            _ = ∑ j ∈ J, (args j).nodeCount := by
                rw [← Finset.sum_coe_sort J (fun j => (args j).nodeCount)]
                exact Fintype.sum_equiv eJ.symm _ _ fun _ => rfl
            _ ≤ ∑ j : Fin m, (args j).nodeCount :=
                Finset.sum_le_sum_of_subset (Finset.subset_univ J)
        · rw [Formula.leafSize_gate, Formula.leafSize_gate]
          calc ∑ r : Fin J.card, (G (eJ.symm r)).leafSize
              ≤ ∑ r : Fin J.card, (args (eJ.symm r).1).leafSize :=
                Finset.sum_le_sum fun r _ => hGleaf (eJ.symm r)
            _ = ∑ j ∈ J, (args j).leafSize := by
                rw [← Finset.sum_coe_sort J (fun j => (args j).leafSize)]
                exact Fintype.sum_equiv eJ.symm _ _ fun _ => rfl
            _ ≤ ∑ j : Fin m, (args j).leafSize :=
                Finset.sum_le_sum_of_subset (Finset.subset_univ J)
        · rw [SPFormula.productDepth_add, SPFormula.productDepth_add]
          refine Finset.sup_le fun r _ => ?_
          exact (hGdepth (eJ.symm r)).trans
            (Finset.le_sup (f := fun j => SPFormula.productDepth (args j))
              (Finset.mem_univ (eJ.symm r).1))
      | mul m =>
        have hargs_sem : ∀ j, IsSemSetMultilinear blk (args j) := hsem.2
        have hargs_ne : ∀ j : Fin m, SPFormula.polynomial (args j) ≠ 0 := by
          intro j hj
          apply hzero
          change ∏ i : Fin m, SPFormula.polynomial (args i) = 0
          exact Finset.prod_eq_zero (Finset.mem_univ j) hj
        have hexT : ∀ j : Fin m,
            ∃ T, MvPolynomial.IsSetMultilinear blk T (SPFormula.polynomial (args j)) := by
          intro j
          cases hgj : args j with
          | input v => exact ⟨{blk v}, MvPolynomial.isSetMultilinear_X blk v⟩
          | gate op' args' =>
            have := hargs_sem j
            rw [hgj] at this
            exact this.1
        choose T hT using hexT
        obtain ⟨hdisj, hSU⟩ :=
          pairwiseDisjoint_and_biUnion_of_prod_isSetMultilinear hargs_ne hT hS
        have hchild : ∀ j : Fin m,
            ∃ G : SPFormula K N,
              G.IsSetMultilinear blk (T j) ∧
              G.polynomial = SPFormula.polynomial (args j) ∧
              G.nodeCount ≤ (args j).nodeCount ∧
              G.leafSize ≤ (args j).leafSize ∧
              G.productDepth ≤ SPFormula.productDepth (args j) :=
          fun j => ih j (hargs_sem j) (hT j)
        choose G hGsm hGpoly hGnode hGleaf hGdepth using hchild
        refine ⟨SPFormula.mul G, hSU ▸ SPFormula.IsSetMultilinear.mul G T hdisj hGsm, ?_, ?_,
          ?_, ?_⟩
        · simp [hGpoly]
        · rw [Formula.nodeCount_gate, Formula.nodeCount_gate]
          exact Nat.add_le_add_right (Finset.sum_le_sum fun j _ => hGnode j) 1
        · rw [Formula.leafSize_gate, Formula.leafSize_gate]
          exact Finset.sum_le_sum fun j _ => hGleaf j
        · rw [SPFormula.productDepth_mul, SPFormula.productDepth_mul]
          exact Nat.add_le_add_right (Finset.sup_mono_fun fun j _ => hGdepth j) 1

end SemanticNormalization

section ProductDecomposition

variable {K : Type*} {N d : ℕ}

private theorem polynomial_eq_zero_of_leafSize_eq_zero [CommSemiring K] {blk : Fin N → Fin d}
    {F : SPFormula K N} {S : Finset (Fin d)} (hF : F.IsSetMultilinear blk S)
    (hS : S.Nonempty) (hleaf : F.leafSize = 0) : F.polynomial = 0 := by
  induction hF with
  | input i => simp [Formula.leafSize_input] at hleaf
  | const a => exact absurd hS Finset.not_nonempty_empty
  | add c G S' _ ih =>
    rw [Formula.leafSize_gate] at hleaf
    rw [SPFormula.polynomial_add]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : (G j).leafSize = 0 :=
      (Finset.sum_eq_zero_iff.mp hleaf) j (Finset.mem_univ j)
    rw [ih j hS hj, mul_zero]
  | mul G T _ _ ih =>
    rw [Formula.leafSize_gate] at hleaf
    obtain ⟨x, hx⟩ := hS
    obtain ⟨j₀, -, hxT⟩ := Finset.mem_biUnion.mp hx
    have hj₀ : (G j₀).leafSize = 0 :=
      (Finset.sum_eq_zero_iff.mp hleaf) j₀ (Finset.mem_univ j₀)
    rw [SPFormula.polynomial_mul]
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ih j₀ ⟨x, hxT⟩ hj₀)

private theorem exists_single_split [CommSemiring K] {blk : Fin N → Fin d} {D : ℕ}
    (hD : 2 ≤ D) {S : Finset (Fin d)} {F : SPFormula K N}
    (hF : F.IsSetMultilinear blk S) (hSlow : (2 / 3 : ℝ) * D < S.card) :
    ∃ L : List (Σ _ : Finset (Fin d), SPFormula K N × MvPolynomial (Fin N) K),
      (∀ x ∈ L, x.1 ⊆ S ∧ (1 / 3 : ℝ) * D ≤ x.1.card ∧ (x.1.card : ℝ) ≤ (2 / 3 : ℝ) * D ∧
        x.2.1.IsSetMultilinear blk x.1 ∧ MvPolynomial.IsSetMultilinear blk (S \ x.1) x.2.2) ∧
      F.polynomial = (L.map fun x => x.2.1.polynomial * x.2.2).sum ∧
      (L.map fun x => x.2.1.leafSize).sum ≤ F.leafSize := by
  classical
  induction hF with
  | input i =>
    rw [Finset.card_singleton, Nat.cast_one] at hSlow
    have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  | const a =>
    rw [Finset.card_empty, Nat.cast_zero] at hSlow
    have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  | @add m c G S' _ ih =>
    choose Lj hLj_prop hLj_poly hLj_leaf using fun j => ih j hSlow
    let scale : (Fin m → K) → (j : Fin m) →
        (Σ U : Finset (Fin d), SPFormula K N × MvPolynomial (Fin N) K) →
        (Σ U : Finset (Fin d), SPFormula K N × MvPolynomial (Fin N) K) :=
      fun c j x => ⟨x.1, (x.2.1, MvPolynomial.C (c j) * x.2.2)⟩
    let L := (List.finRange m).flatMap fun j => (Lj j).map (scale c j)
    refine ⟨L, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨j, -, hx'⟩ := List.mem_flatMap.mp hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx'
      obtain ⟨hsub, hlo, hhi, hH, hR⟩ := hLj_prop j y hy
      refine ⟨hsub, hlo, hhi, hH, ?_⟩
      dsimp only [scale]
      rw [MvPolynomial.C_mul']
      exact hR.smul (c j)
    · have hflat_sum : ∀ (M : List (Fin m)) (g : Fin m → List (MvPolynomial (Fin N) K)),
          (M.flatMap g).sum = (M.map fun a => (g a).sum).sum := by
        intro M g
        induction M with
        | nil => simp
        | cons a M ihM => simp [ihM]
      rw [SPFormula.polynomial_add, Fin.sum_univ_def]
      simp only [L, List.map_flatMap]
      rw [hflat_sum]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      rw [hLj_poly j]
      have hmul : ∀ M : List (Σ U : Finset (Fin d), SPFormula K N × MvPolynomial (Fin N) K),
          MvPolynomial.C (c j) * (M.map fun x => x.2.1.polynomial * x.2.2).sum =
            (M.map fun x => x.2.1.polynomial * (MvPolynomial.C (c j) * x.2.2)).sum := by
        intro M
        induction M with
        | nil => simp
        | cons a M ihM =>
          simp only [List.map_cons, List.sum_cons, mul_add, ihM]
          ring
      simpa [List.map_map, Function.comp_def, scale] using hmul (Lj j)
    · have hflat_sum : ∀ (M : List (Fin m)) (g : Fin m → List ℕ),
          (M.flatMap g).sum = (M.map fun a => (g a).sum).sum := by
        intro M g
        induction M with
        | nil => simp
        | cons a M ihM => simp [ihM]
      rw [Formula.leafSize_gate, Fin.sum_univ_def]
      simp only [L, List.map_flatMap, SigmaPiOp.arity]
      rw [hflat_sum]
      have hle : ∀ (M : List (Fin m)),
          (M.map fun j => ((Lj j).map (fun x => (scale c j x).2.1.leafSize)).sum).sum ≤
            (M.map fun j => (G j).leafSize).sum := by
        intro M
        induction M with
        | nil => simp
        | cons j M ihM =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (by simpa [scale] using hLj_leaf j) ihM
      simpa [List.map_map, Function.comp_def] using hle (List.finRange m)
  | mul G T hT hG ih =>
    rename_i m
    set S' := Finset.univ.biUnion T
    by_cases hbig : ∃ j₀ : Fin m, (2 / 3 : ℝ) * D < (T j₀).card
    · obtain ⟨j₀, hj₀⟩ := hbig
      obtain ⟨L₀, hL₀_prop, hL₀_poly, hL₀_leaf⟩ := ih j₀ hj₀
      let restPoly : MvPolynomial (Fin N) K :=
        ∏ j ∈ Finset.univ.erase j₀, (G j).polynomial
      have hrest_sm : MvPolynomial.IsSetMultilinear blk (S' \ T j₀) restPoly := by
        have hU : (Finset.univ.erase j₀).biUnion T = S' \ T j₀ := by
          ext x
          simp only [S', Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_sdiff, true_and]
          constructor
          · rintro ⟨j, hjne, hxT⟩
            exact ⟨⟨j, hxT⟩, fun h => Finset.disjoint_left.mp (hT hjne) hxT h⟩
          · rintro ⟨⟨j, hxT⟩, hxnot⟩
            refine ⟨j, fun h => hxnot (h ▸ hxT), hxT⟩
        rw [← hU]
        exact MvPolynomial.IsSetMultilinear.prod _ (hT.set_pairwise _)
          fun j _ => (hG j).isSetMultilinear_polynomial
      let L : List (Σ U : Finset (Fin d), SPFormula K N × MvPolynomial (Fin N) K) :=
        L₀.map fun x => ⟨x.1, (x.2.1, x.2.2 * restPoly)⟩
      refine ⟨L, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        obtain ⟨hsub, hlo, hhi, hH, hR⟩ := hL₀_prop y hy
        have hsubS : y.1 ⊆ S' := hsub.trans (Finset.subset_biUnion_of_mem T (Finset.mem_univ j₀))
        have hdisj_rem : Disjoint (T j₀ \ y.1) (S' \ T j₀) := by
          rw [Finset.disjoint_left]
          intro a ha₁ ha₂
          exact (Finset.mem_sdiff.mp ha₂).2 (Finset.mem_sdiff.mp ha₁).1
        have hunion_rem : (T j₀ \ y.1) ∪ (S' \ T j₀) = S' \ y.1 := by
          ext a
          simp only [Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨Finset.subset_biUnion_of_mem T (Finset.mem_univ j₀) h1, h2⟩
            · exact ⟨h1, fun ha => h2 (hsub ha)⟩
          · rintro ⟨h1, h2⟩
            by_cases hT0 : a ∈ T j₀
            · exact Or.inl ⟨hT0, h2⟩
            · exact Or.inr ⟨h1, hT0⟩
        refine ⟨hsubS, hlo, hhi, hH, hunion_rem ▸ hR.mul hrest_sm hdisj_rem⟩
      · rw [SPFormula.polynomial_mul, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
          hL₀_poly]
        have hmul : ∀ M : List (Σ U : Finset (Fin d), SPFormula K N × MvPolynomial (Fin N) K),
            (M.map fun x => x.2.1.polynomial * x.2.2).sum * restPoly =
              (M.map fun x => x.2.1.polynomial * (x.2.2 * restPoly)).sum := by
          intro M
          induction M with
          | nil => simp
          | cons a M ihM =>
            simp only [List.map_cons, List.sum_cons, add_mul, ihM]
            ring
        simpa [L, List.map_map, Function.comp_def, restPoly] using hmul L₀
      · rw [Formula.leafSize_gate]
        have hle1 : (L.map fun x => x.2.1.leafSize).sum ≤ (G j₀).leafSize := by
          simpa [L, List.map_map, Function.comp_def] using hL₀_leaf
        exact hle1.trans (Finset.single_le_sum (f := fun j => (G j).leafSize)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀))
    · push Not at hbig
      by_cases hmid : ∃ j₀ : Fin m, (1 / 3 : ℝ) * D ≤ (T j₀).card
      · obtain ⟨j₀, hj₀⟩ := hmid
        let restPoly : MvPolynomial (Fin N) K :=
          ∏ j ∈ Finset.univ.erase j₀, (G j).polynomial
        have hrest_sm : MvPolynomial.IsSetMultilinear blk (S' \ T j₀) restPoly := by
          have hU : (Finset.univ.erase j₀).biUnion T = S' \ T j₀ := by
            ext x
            simp only [S', Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
              Finset.mem_sdiff, true_and]
            constructor
            · rintro ⟨j, hjne, hxT⟩
              exact ⟨⟨j, hxT⟩, fun h => Finset.disjoint_left.mp (hT hjne) hxT h⟩
            · rintro ⟨⟨j, hxT⟩, hxnot⟩
              refine ⟨j, fun h => hxnot (h ▸ hxT), hxT⟩
          rw [← hU]
          exact MvPolynomial.IsSetMultilinear.prod _ (hT.set_pairwise _)
            fun j _ => (hG j).isSetMultilinear_polynomial
        refine ⟨[⟨T j₀, (G j₀, restPoly)⟩], ?_, ?_, ?_⟩
        · intro x hx
          rw [List.mem_singleton.mp hx]
          exact ⟨Finset.subset_biUnion_of_mem T (Finset.mem_univ j₀), hj₀, hbig j₀, hG j₀, hrest_sm⟩
        · simp only [List.map_singleton, List.sum_singleton, SPFormula.polynomial_mul, restPoly]
          exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)).symm
        · simp only [List.map_singleton, List.sum_singleton, Formula.leafSize_gate]
          exact Finset.single_le_sum (f := fun j => (G j).leafSize)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀)
      · push Not at hmid
        have hex_pref : ∃ r : ℕ, r ≤ m ∧
            (1 / 3 : ℝ) * D ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m => (j : ℕ) < r),
              ((T j).card : ℝ) := by
          refine ⟨m, le_rfl, ?_⟩
          have hall : Finset.univ.filter (fun j : Fin m => (j : ℕ) < m) = Finset.univ := by
            ext j; simp
          rw [hall]
          have hsum_eq : ∑ j : Fin m, (T j).card = S'.card :=
            (Finset.card_biUnion (hT.set_pairwise _)).symm
          have hsumR : ∑ j : Fin m, ((T j).card : ℝ) = (S'.card : ℝ) := by exact_mod_cast hsum_eq
          linarith
        let r₀ : ℕ := Nat.find hex_pref
        have hr₀_spec := Nat.find_spec hex_pref
        have hr₀_le : r₀ ≤ m := hr₀_spec.1
        have hr₀_ge : (1 / 3 : ℝ) * D ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin m => (j : ℕ) < r₀), ((T j).card : ℝ) :=
          hr₀_spec.2
        have hr₀_pos : 1 ≤ r₀ := by
          by_contra h0
          have hr0 : r₀ = 0 := by omega
          rw [hr0] at hr₀_ge
          simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty] at hr₀_ge
          have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
          linarith
        have hprev_lt : ∑ j ∈ Finset.univ.filter (fun j : Fin m => (j : ℕ) < r₀ - 1),
            ((T j).card : ℝ) < (1 / 3 : ℝ) * D := by
          by_contra hge
          push Not at hge
          have hmin := Nat.find_min hex_pref (by omega : r₀ - 1 < r₀)
          exact hmin ⟨by omega, hge⟩
        have hr₀_hi : ∑ j ∈ Finset.univ.filter (fun j : Fin m => (j : ℕ) < r₀),
            ((T j).card : ℝ) ≤ (2 / 3 : ℝ) * D := by
          let jlast : Fin m := ⟨r₀ - 1, by omega⟩
          have hsplit : Finset.univ.filter (fun j : Fin m => (j : ℕ) < r₀) =
              insert jlast (Finset.univ.filter fun j : Fin m => (j : ℕ) < r₀ - 1) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, jlast]
            omega
          have hnot : jlast ∉ Finset.univ.filter (fun j : Fin m => (j : ℕ) < r₀ - 1) := by
            simp [jlast]
          rw [hsplit, Finset.sum_insert hnot]
          linarith [hmid jlast]
        let U : Finset (Fin d) :=
          Finset.univ.biUnion fun j : Fin r₀ => T (Fin.castLE hr₀_le j)
        let H : SPFormula K N := SPFormula.mul fun j : Fin r₀ => G (Fin.castLE hr₀_le j)
        let R : MvPolynomial (Fin N) K :=
          ∏ j ∈ Finset.univ.filter (fun j : Fin m => r₀ ≤ (j : ℕ)), (G j).polynomial
        have hUcard : (U.card : ℝ) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin m => (j : ℕ) < r₀), ((T j).card : ℝ) := by
          have hdisj_sub : Pairwise (Disjoint on fun j : Fin r₀ => T (Fin.castLE hr₀_le j)) :=
            fun a b hne => hT (fun h => hne (Fin.castLE_injective hr₀_le h))
          have h1 : U.card = ∑ j : Fin r₀, (T (Fin.castLE hr₀_le j)).card :=
            Finset.card_biUnion (hdisj_sub.set_pairwise _)
          have h2 : ∑ j : Fin r₀, (T (Fin.castLE hr₀_le j)).card =
              ∑ j ∈ Finset.univ.filter (fun j : Fin m => (j : ℕ) < r₀), (T j).card := by
            refine Finset.sum_bij (fun j _ => Fin.castLE hr₀_le j) ?_ ?_ ?_ ?_
            · intro j _; simp [j.2]
            · intro a _ b _ h; exact Fin.castLE_injective hr₀_le h
            · intro j hj
              exact ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
            · intro _ _; rfl
          rw [h1, h2]
          push_cast
          rfl
        have hHsm : H.IsSetMultilinear blk U :=
          SPFormula.IsSetMultilinear.mul _ (fun j : Fin r₀ => T (Fin.castLE hr₀_le j))
            (fun a b hne => hT (fun h => hne (Fin.castLE_injective hr₀_le h)))
            (fun j => hG (Fin.castLE hr₀_le j))
        have hRsm : MvPolynomial.IsSetMultilinear blk (S' \ U) R := by
          have hSU : (Finset.univ.filter fun j : Fin m => r₀ ≤ (j : ℕ)).biUnion T = S' \ U := by
            ext x
            simp only [S', U, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_sdiff]
            constructor
            · rintro ⟨j, hjge, hxT⟩
              refine ⟨⟨j, hxT⟩, ?_⟩
              rintro ⟨r, hxr⟩
              have hne : j ≠ Fin.castLE hr₀_le r := fun h => by
                have := congrArg Fin.val h; simp at this; omega
              exact Finset.disjoint_left.mp (hT hne) hxT hxr
            · rintro ⟨⟨j, hxT⟩, hxnot⟩
              refine ⟨j, ?_, hxT⟩
              by_contra hlt
              exact hxnot ⟨⟨j.1, by omega⟩, by simpa using hxT⟩
          rw [← hSU]
          exact MvPolynomial.IsSetMultilinear.prod _ (hT.set_pairwise _)
            fun j _ => (hG j).isSetMultilinear_polynomial
        refine ⟨[⟨U, (H, R)⟩], ?_, ?_, ?_⟩
        · intro x hx
          rw [List.mem_singleton.mp hx]
          have hsub : U ⊆ S' := by
            intro a ha
            obtain ⟨j, -, haj⟩ := Finset.mem_biUnion.mp ha
            exact Finset.mem_biUnion.mpr ⟨Fin.castLE hr₀_le j, Finset.mem_univ _, haj⟩
          exact ⟨hsub, hUcard ▸ hr₀_ge, hUcard ▸ hr₀_hi, hHsm, hRsm⟩
        · simp only [List.map_singleton, List.sum_singleton, SPFormula.polynomial_mul, H, R]
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin m => (j : ℕ) < r₀)]
          congr 1
          · refine (Finset.prod_bij (fun j _ => Fin.castLE hr₀_le j)
              (fun j _ => by simp [j.2])
              (fun a _ b _ h => Fin.castLE_injective hr₀_le h)
              (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun _ _ => rfl)).symm
          · refine Finset.prod_congr ?_ fun _ _ => rfl
            ext j
            simp
        · simp only [List.map_singleton, List.sum_singleton, Formula.leafSize_gate, H]
          have hle_sum : ∑ j : Fin r₀, (G (Fin.castLE hr₀_le j)).leafSize =
              ∑ j ∈ Finset.univ.filter (fun j : Fin m => (j : ℕ) < r₀), (G j).leafSize := by
            refine Finset.sum_bij (fun j _ => Fin.castLE hr₀_le j)
              (fun j _ => by simp [j.2])
              (fun a _ b _ h => Fin.castLE_injective hr₀_le h)
              (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun _ _ => rfl)
          rw [hle_sum]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem three_halves_pow_succ_le_of_chain :
    ∀ (L : ℕ) (a : ℕ → ℕ),
      a L = 1 → (∀ j < L, 3 * a (j + 1) ≤ 2 * a j) →
      (4 ≤ L ∨ 6 ≤ a 0) → (3 / 2 : ℝ) ^ (L + 1) ≤ (a 0 : ℝ) := by
  intro L
  induction L with
  | zero =>
    intro a _ _ hcase
    rcases hcase with h4 | h6
    · omega
    · have : (6 : ℝ) ≤ a 0 := by exact_mod_cast h6
      linarith [show (3 / 2 : ℝ) ^ (0 + 1) = 3 / 2 by norm_num]
  | succ L ih =>
    intro a haL hstep hcase
    rcases lt_or_ge L 3 with hLlt | hLge3
    · rcases hcase with h4 | h6
      · omega
      · have hpow : (3 / 2 : ℝ) ^ (L + 1 + 1) ≤ (3 / 2 : ℝ) ^ 4 :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h6R : (6 : ℝ) ≤ a 0 := by exact_mod_cast h6
        have h81 : (3 / 2 : ℝ) ^ 4 < (6 : ℝ) := by norm_num
        linarith
    · rcases eq_or_lt_of_le hLge3 with rfl | hLge4
      · have h3 : 2 ≤ a 3 := by have := hstep 3 (by omega); omega
        have h2 : 3 ≤ a 2 := by
          have := hstep 2 (by omega)
          change 3 * a 3 ≤ 2 * a 2 at this
          omega
        have h1 : 5 ≤ a 1 := by
          have := hstep 1 (by omega)
          change 3 * a 2 ≤ 2 * a 1 at this
          omega
        have h0 : 8 ≤ a 0 := by
          have := hstep 0 (by omega)
          change 3 * a 1 ≤ 2 * a 0 at this
          omega
        have h0R : (8 : ℝ) ≤ a 0 := by exact_mod_cast h0
        norm_num
        linarith
      · have h1 := ih (fun j => a (j + 1)) haL (fun j hj => hstep (j + 1) (by omega))
          (Or.inl hLge4)
        have h0 : (3 / 2 : ℝ) * (a 1 : ℝ) ≤ (a 0 : ℝ) := by
          have hnat := hstep 0 (by omega)
          have hR : (3 : ℝ) * (a 1 : ℝ) ≤ 2 * (a 0 : ℝ) := by exact_mod_cast hnat
          linarith
        rw [pow_succ']
        nlinarith

private theorem exists_peeled_decomp [CommSemiring K] {blk : Fin N → Fin d} :
    ∀ (m : ℕ) {S : Finset (Fin d)} {F : SPFormula K N},
      S.card ≤ m → 1 ≤ S.card → F.IsSetMultilinear blk S →
      ∃ L : List (Σ ℓ : ℕ, (Fin ℓ → Finset (Fin d)) × (Fin ℓ → MvPolynomial (Fin N) K)),
        L.length ≤ F.leafSize ∧
        F.polynomial = (L.map fun x => ∏ j : Fin x.1, x.2.2 j).sum ∧
        ∀ x ∈ L, ∃ hℓ : 0 < x.1,
          Pairwise (Disjoint on x.2.1) ∧
          Finset.univ.biUnion x.2.1 = S ∧
          (∀ j : Fin x.1, MvPolynomial.IsSetMultilinear blk (x.2.1 j) (x.2.2 j)) ∧
          (x.2.1 ⟨x.1 - 1, by omega⟩).card = 1 ∧
          (∀ j : Fin x.1, (j : ℕ) + 1 < x.1 →
            (1 / 3 : ℝ) ^ ((j : ℕ) + 1) * S.card ≤ (x.2.1 j).card ∧
            ((x.2.1 j).card : ℝ) ≤ (2 / 3 : ℝ) ^ ((j : ℕ) + 1) * S.card) ∧
          (1 / 3 : ℝ) ^ (x.1 - 1) * S.card ≤ 1 ∧
          (∃ chain : ℕ → ℕ, chain 0 = S.card ∧ chain (x.1 - 1) = 1 ∧
            ∀ t < x.1 - 1, 3 * chain (t + 1) ≤ 2 * chain t) := by
  intro m
  induction m with
  | zero => intro S _ hle h1 _; omega
  | succ m ih =>
    intro S F hle h1 hF
    by_cases hS1 : S.card = 1
    · by_cases hleaf : F.leafSize = 0
      · refine ⟨[], by simp, ?_, fun _ hx => absurd hx List.not_mem_nil⟩
        simpa using polynomial_eq_zero_of_leafSize_eq_zero hF (Finset.card_pos.mp (by omega)) hleaf
      · refine ⟨[⟨1, (fun _ => S, fun _ => F.polynomial)⟩], by simp; omega, by simp, fun x hx => ?_⟩
        rw [List.mem_singleton.mp hx]
        refine ⟨Nat.one_pos, fun a b h => absurd (Subsingleton.elim a b) h, by simp,
          fun _ => hF.isSetMultilinear_polynomial, hS1, fun j hj => by simp at hj, ?_,
          ⟨fun _ => 1, hS1.symm, rfl, fun t ht => by simp at ht⟩⟩
        simp [hS1]
    · have hS2 : 2 ≤ S.card := by omega
      have hSlow : (2 / 3 : ℝ) * S.card < S.card := by
        have : (2 : ℝ) ≤ S.card := by exact_mod_cast hS2
        linarith
      obtain ⟨splits, hsplits_prop, hsplits_poly, hsplits_leaf⟩ :=
        exists_single_split hS2 hF hSlow
      have hsub_decomp : ∀ x ∈ splits,
          ∃ Lx : List (Σ ℓ : ℕ, (Fin ℓ → Finset (Fin d)) × (Fin ℓ → MvPolynomial (Fin N) K)),
            Lx.length ≤ x.2.1.leafSize ∧
            x.2.1.polynomial * x.2.2 = (Lx.map fun y => ∏ j : Fin y.1, y.2.2 j).sum ∧
            ∀ y ∈ Lx, ∃ hℓ : 0 < y.1,
              Pairwise (Disjoint on y.2.1) ∧
              Finset.univ.biUnion y.2.1 = S ∧
              (∀ j : Fin y.1, MvPolynomial.IsSetMultilinear blk (y.2.1 j) (y.2.2 j)) ∧
              (y.2.1 ⟨y.1 - 1, by omega⟩).card = 1 ∧
              (∀ j : Fin y.1, (j : ℕ) + 1 < y.1 →
                (1 / 3 : ℝ) ^ ((j : ℕ) + 1) * S.card ≤ (y.2.1 j).card ∧
                ((y.2.1 j).card : ℝ) ≤ (2 / 3 : ℝ) ^ ((j : ℕ) + 1) * S.card) ∧
              (1 / 3 : ℝ) ^ (y.1 - 1) * S.card ≤ 1 ∧
              (∃ chain : ℕ → ℕ, chain 0 = S.card ∧ chain (y.1 - 1) = 1 ∧
                ∀ t < y.1 - 1, 3 * chain (t + 1) ≤ 2 * chain t) := by
        intro x hx
        obtain ⟨hUsub, hUlo, hUhi, hH, hR⟩ := hsplits_prop x hx
        have hUpos : 1 ≤ x.1.card := by
          by_contra h0
          have hc0 : x.1.card = 0 := by omega
          rw [hc0, Nat.cast_zero] at hUlo
          have : (2 : ℝ) ≤ S.card := by exact_mod_cast hS2
          linarith
        have hUlt : x.1.card < S.card := by
          have : (x.1.card : ℝ) < (S.card : ℝ) := by linarith
          exact_mod_cast this
        obtain ⟨Ly, hLy_len, hLy_poly, hLy_prop⟩ := ih (by omega) hUpos hH
        let prepend : (Σ ℓ : ℕ, (Fin ℓ → Finset (Fin d)) × (Fin ℓ → MvPolynomial (Fin N) K)) →
            (Σ ℓ : ℕ, (Fin ℓ → Finset (Fin d)) × (Fin ℓ → MvPolynomial (Fin N) K)) :=
          fun y => ⟨y.1 + 1, (Fin.cons (S \ x.1) y.2.1, Fin.cons x.2.2 y.2.2)⟩
        refine ⟨Ly.map prepend, by simpa using hLy_len, ?_, ?_⟩
        · rw [hLy_poly]
          have hmul : ∀ M : List
              (Σ ℓ : ℕ, (Fin ℓ → Finset (Fin d)) × (Fin ℓ → MvPolynomial (Fin N) K)),
              (M.map fun y => ∏ j : Fin y.1, y.2.2 j).sum * x.2.2 =
                ((M.map prepend).map fun z => ∏ j : Fin z.1, z.2.2 j).sum := by
            intro M
            induction M with
            | nil => simp
            | cons y M ihM =>
              simp only [List.map_cons, List.sum_cons, add_mul, ihM, prepend, Fin.prod_univ_succ,
                Fin.cons_zero, Fin.cons_succ]
              ring
          exact hmul Ly
        · intro z hz
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
          obtain ⟨hypos, hydisj, hyU, hysm, hylast, hygeom, hylow,
            ⟨ychain, hych0, hych_last, hych_step⟩⟩ := hLy_prop y hy
          dsimp only [prepend]
          refine ⟨Nat.succ_pos y.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro a b hne
            cases a using Fin.cases with
            | zero =>
              cases b using Fin.cases with
              | zero => exact absurd rfl hne
              | succ b =>
                change Disjoint (S \ x.1) (y.2.1 b)
                rw [Finset.disjoint_left]
                intro v hv1 hv2
                have hvx : v ∈ x.1 := hyU ▸ Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, hv2⟩
                exact (Finset.mem_sdiff.mp hv1).2 hvx
            | succ a =>
              cases b using Fin.cases with
              | zero =>
                change Disjoint (y.2.1 a) (S \ x.1)
                rw [Finset.disjoint_right]
                intro v hv1 hv2
                have hvx : v ∈ x.1 := hyU ▸ Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hv2⟩
                exact (Finset.mem_sdiff.mp hv1).2 hvx
              | succ b =>
                change Disjoint (y.2.1 a) (y.2.1 b)
                exact hydisj (fun h => hne (congrArg Fin.succ h))
          · ext v
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ,
              Fin.cons_zero, Fin.cons_succ, Finset.mem_sdiff]
            constructor
            · rintro (⟨hvS, _⟩ | ⟨j, hvj⟩)
              · exact hvS
              · exact hUsub (hyU ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hvj⟩)
            · intro hvS
              by_cases hvx : v ∈ x.1
              · rw [← hyU, Finset.mem_biUnion] at hvx
                obtain ⟨j, -, hvj⟩ := hvx
                exact Or.inr ⟨j, hvj⟩
              · exact Or.inl ⟨hvS, hvx⟩
          · intro j
            cases j using Fin.cases with
            | zero => simpa using hR
            | succ j => simpa using hysm j
          · have hidx : (⟨y.1 + 1 - 1, by omega⟩ : Fin (y.1 + 1)) =
                Fin.succ ⟨y.1 - 1, by omega⟩ := by
              ext; simp; omega
            rw [hidx, Fin.cons_succ]
            exact hylast
          · intro j hj
            cases j using Fin.cases with
            | zero =>
              simp only [Fin.val_zero, zero_add, pow_one, Fin.cons_zero]
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUsub,
                Nat.cast_sub (Finset.card_le_card hUsub)]
              constructor <;> linarith
            | succ j =>
              simp only [Fin.val_succ, Fin.cons_succ]
              have hj' : (j : ℕ) + 1 < y.1 := by simp only [Fin.val_succ] at hj; omega
              obtain ⟨hlo', hhi'⟩ := hygeom j hj'
              constructor
              · calc (1 / 3 : ℝ) ^ ((j : ℕ) + 1 + 1) * S.card
                    = (1 / 3 : ℝ) ^ ((j : ℕ) + 1) * ((1 / 3 : ℝ) * S.card) := by
                        rw [pow_succ]; ring
                  _ ≤ (1 / 3 : ℝ) ^ ((j : ℕ) + 1) * x.1.card := by gcongr
                  _ ≤ (y.2.1 j).card := hlo'
              · calc ((y.2.1 j).card : ℝ)
                    ≤ (2 / 3 : ℝ) ^ ((j : ℕ) + 1) * x.1.card := hhi'
                  _ ≤ (2 / 3 : ℝ) ^ ((j : ℕ) + 1) * ((2 / 3 : ℝ) * S.card) := by gcongr
                  _ = (2 / 3 : ℝ) ^ ((j : ℕ) + 1 + 1) * S.card := by rw [pow_succ]; ring
          · have hy1 : y.1 + 1 - 1 = (y.1 - 1) + 1 := by omega
            calc (1 / 3 : ℝ) ^ (y.1 + 1 - 1) * S.card
                = (1 / 3 : ℝ) ^ (y.1 - 1) * ((1 / 3 : ℝ) * S.card) := by
                    rw [hy1, pow_succ]; ring
              _ ≤ (1 / 3 : ℝ) ^ (y.1 - 1) * x.1.card := by gcongr
              _ ≤ 1 := hylow
          · refine ⟨fun t => match t with | 0 => S.card | t + 1 => ychain t, rfl, ?_, ?_⟩
            · have hy1 : y.1 + 1 - 1 = (y.1 - 1) + 1 := by omega
              rw [hy1]
              exact hych_last
            · intro t ht
              cases t with
              | zero =>
                simp only [hych0]
                have hR : (3 : ℝ) * (x.1.card : ℝ) ≤ 2 * (S.card : ℝ) := by linarith
                exact_mod_cast hR
              | succ t =>
                exact hych_step t (by omega)
      choose fLx hfLx_len hfLx_poly hfLx_prop using hsub_decomp
      let L := splits.attach.flatMap fun x => fLx x.1 x.2
      refine ⟨L, ?_, ?_, ?_⟩
      · have hlen_flat : L.length = (splits.attach.map fun x => (fLx x.1 x.2).length).sum := by
          simp [L, List.length_flatMap]
        have hlen_le : (splits.attach.map fun x => (fLx x.1 x.2).length).sum ≤
            (splits.map fun x => x.2.1.leafSize).sum := by
          have h1 : ∀ (M : List (Σ U : Finset (Fin d), SPFormula K N × MvPolynomial (Fin N) K))
              (g : ∀ x ∈ M, ℕ), (∀ x (hx : x ∈ M), g x hx ≤ x.2.1.leafSize) →
              (M.attach.map fun x => g x.1 x.2).sum ≤ (M.map fun x => x.2.1.leafSize).sum := by
            intro M
            induction M with
            | nil => intros; simp
            | cons a M ihM =>
              intro g hg
              simp only [List.attach_cons, List.map_cons, List.sum_cons, List.map_map,
                Function.comp_def]
              exact Nat.add_le_add (hg a List.mem_cons_self)
                (ihM (fun x hx => g x (List.mem_cons_of_mem a hx))
                  (fun x hx => hg x (List.mem_cons_of_mem a hx)))
          exact h1 splits (fun x hx => (fLx x hx).length) hfLx_len
        exact (hlen_flat.trans_le hlen_le).trans hsplits_leaf
      · rw [hsplits_poly]
        have hflat_sum : ∀ (M : List {x // x ∈ splits})
            (g : {x // x ∈ splits} → List (MvPolynomial (Fin N) K)),
            (M.flatMap g).sum = (M.map fun a => (g a).sum).sum := by
          intro M g
          induction M with
          | nil => simp
          | cons a M ihM => simp [ihM]
        simp only [L, List.map_flatMap]
        rw [hflat_sum splits.attach (fun a => (fLx a.1 a.2).map fun x => ∏ j, x.2.2 j)]
        have hsum_eq : ∀ (M : List (Σ U : Finset (Fin d), SPFormula K N × MvPolynomial (Fin N) K))
            (g : ∀ x ∈ M, List
              (Σ ℓ : ℕ, (Fin ℓ → Finset (Fin d)) × (Fin ℓ → MvPolynomial (Fin N) K))),
            (∀ x (hx : x ∈ M), x.2.1.polynomial * x.2.2 =
              ((g x hx).map fun y => ∏ j : Fin y.1, y.2.2 j).sum) →
            (M.map fun x => x.2.1.polynomial * x.2.2).sum =
              (M.attach.map fun x =>
                ((g x.1 x.2).map fun y => ∏ j : Fin y.1, y.2.2 j).sum).sum := by
          intro M
          induction M with
          | nil => intros; simp
          | cons a M ihM =>
            intro g hg
            simp only [List.attach_cons, List.map_cons, List.sum_cons, List.map_map,
              Function.comp_def]
            rw [hg a List.mem_cons_self,
              ihM (fun x hx => g x (List.mem_cons_of_mem a hx))
                (fun x hx => hg x (List.mem_cons_of_mem a hx))]
        exact hsum_eq splits fLx hfLx_poly
      · intro z hz
        obtain ⟨x, -, hzx⟩ := List.mem_flatMap.mp hz
        exact hfLx_prop x.1 x.2 z hzx

/-- Geometric-decay product decomposition for arbitrary-depth set-multilinear formulas: every
semantically (or syntactically) set-multilinear formula `F` over a field `K` with at most `s`
leaves on `d ≥ 6` blocks decomposes into a sum of `t ≤ s` products of set-multilinear polynomials
whose block-subset sizes decay geometrically in `[(1 / 3) ^ (j + 1) * d, (2 / 3) ^ (j + 1) * d]`
down to degree `1`. -/
theorem exists_product_decomp_of_isSemSetMultilinear [Field K] {blk : Fin N → Fin d} (hd : 6 ≤ d)
    {F : SPFormula K N} {s : ℕ} (hsem : IsSemSetMultilinear blk F)
    (hFsm : MvPolynomial.IsSetMultilinear blk Finset.univ F.polynomial) (hleaf : F.leafSize ≤ s) :
    ∃ (t : ℕ) (_ht : t ≤ s) (ℓ : Fin t → ℕ) (hℓpos : ∀ i, 0 < ℓ i)
      (T : ∀ i : Fin t, Fin (ℓ i) → Finset (Fin d))
      (P : ∀ i : Fin t, Fin (ℓ i) → MvPolynomial (Fin N) K),
      F.polynomial = ∑ i : Fin t, ∏ j : Fin (ℓ i), P i j ∧
      (∀ i, Real.logb 3 d ≤ (ℓ i : ℝ)) ∧
      (∀ i, Pairwise (Disjoint on T i)) ∧
      (∀ i, Finset.univ.biUnion (T i) = Finset.univ) ∧
      (∀ i j, MvPolynomial.IsSetMultilinear blk (T i j) (P i j)) ∧
      (∀ (i : Fin t) (j : Fin (ℓ i)), (1 / 3 : ℝ) ^ ((j : ℕ) + 1) * d ≤ (T i j).card ∧
        ((T i j).card : ℝ) ≤ (2 / 3 : ℝ) ^ ((j : ℕ) + 1) * d) ∧
      (∀ i, (T i ⟨ℓ i - 1, by have := hℓpos i; omega⟩).card = 1) := by
  obtain ⟨F', hF'sm, hF'poly, -, hF'leaf, -⟩ :=
    exists_isSetMultilinear_of_isSemSetMultilinear hsem hFsm
  obtain ⟨L, hLlen, hLpoly, hLprop⟩ :=
    exists_peeled_decomp d (S := Finset.univ) (F := F') (by simp) (by simp; omega) hF'sm
  refine ⟨L.length, hLlen.trans (hF'leaf.trans hleaf), fun i => L[i].1,
    fun i => (hLprop L[i] (List.getElem_mem i.2)).choose,
    fun i => L[i].2.1, fun i => L[i].2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hF'poly, hLpoly, Fin.sum_univ_def]
    congr 1
    have hL_eq : L = (List.finRange L.length).map fun i : Fin L.length => L[i] := by
      refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
      simp
    conv_lhs => rw [hL_eq]
    rw [List.map_map]
    rfl
  · intro i
    obtain ⟨hℓ, -, -, -, -, -, hlow, -⟩ := hLprop L[i] (List.getElem_mem i.2)
    simp only [Finset.card_univ, Fintype.card_fin] at hlow
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hpow : (d : ℝ) ≤ (3 : ℝ) ^ (L[i].1 - 1) := by
      rw [one_div, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one] at hlow
      exact hlow
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 3) hd_pos hpow
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    have hle : ((L[i].1 - 1 : ℕ) : ℝ) ≤ (L[i].1 : ℝ) := by
      exact_mod_cast Nat.sub_le L[i].1 1
    exact hlog.trans hle
  · intro i; exact (hLprop L[i] (List.getElem_mem i.2)).choose_spec.1
  · intro i; exact (hLprop L[i] (List.getElem_mem i.2)).choose_spec.2.1
  · intro i; exact (hLprop L[i] (List.getElem_mem i.2)).choose_spec.2.2.1
  · intro i j
    obtain ⟨hℓ, -, -, -, hlast, hgeom, hlow, ⟨chain, hch0, hch_last, hch_step⟩⟩ :=
      hLprop L[i] (List.getElem_mem i.2)
    simp only [Finset.card_univ, Fintype.card_fin] at hgeom hlow hch0
    by_cases hj : (j : ℕ) + 1 < L[i].1
    · exact hgeom j hj
    · have hjt : (j : ℕ) < L[i.1].1 := j.2
      have hj' : ¬ (j : ℕ) + 1 < L[i.1].1 := hj
      have hj_eq : j = ⟨L[i].1 - 1, by omega⟩ := by ext; simp; omega
      rw [hj_eq, hlast, Nat.cast_one]
      have hidx : (L[i].1 - 1) + 1 = L[i].1 := by omega
      rw [hidx]
      constructor
      · have hstep : (1 / 3 : ℝ) ^ L[i].1 * d ≤ (1 / 3 : ℝ) ^ (L[i].1 - 1) * d := by
          have : (1 / 3 : ℝ) ^ L[i].1 ≤ (1 / 3 : ℝ) ^ (L[i].1 - 1) :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.sub_le _ _)
          gcongr
        exact hstep.trans hlow
      · have h32 := three_halves_pow_succ_le_of_chain (L[i].1 - 1) chain hch_last hch_step
          (Or.inr (hch0.symm ▸ hd))
        rw [hidx, hch0] at h32
        have hmul : (2 / 3 : ℝ) ^ L[i].1 * (3 / 2 : ℝ) ^ L[i].1 = 1 := by
          rw [← mul_pow]; norm_num
        calc (1 : ℝ) = (2 / 3 : ℝ) ^ L[i].1 * (3 / 2 : ℝ) ^ L[i].1 := hmul.symm
          _ ≤ (2 / 3 : ℝ) ^ L[i].1 * (d : ℝ) := by gcongr
  · intro i; exact (hLprop L[i] (List.getElem_mem i.2)).choose_spec.2.2.2.1

end ProductDecomposition

end CslibFrontier.Computability.Circuit.Arithmetic
