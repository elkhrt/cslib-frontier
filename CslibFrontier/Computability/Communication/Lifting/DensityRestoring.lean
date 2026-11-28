module

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Probability.MinEntropy
public import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spread Distributions, Structured Rectangles, and Density-Restoring Partitions

Coordinate marginals, blockwise min-entropy spreadness, `(I, γ)`-structured distributions,
subcube-like combinatorial rectangles, entropy deficiency, and the density-restoring partition
for arbitrary finite distributions on Boolean hypercubes `{0, 1}^n`.

## Main definitions

* `CslibFrontier.Computability.Communication.Lifting.coordMarginal`: coordinate projection marginal
  of a distribution on `BitString n`.
* `CslibFrontier.Computability.Communication.Lifting.IsSpreadOn`, `IsSpread`, `IsStructured`,
  `fixedCoords`, `IsSubcubeLikeRect`, `rectDeficiency`: spreadness, structuredness, subcube-like
  rectangles, and min-entropy deficiency.
* `CslibFrontier.Computability.Communication.Lifting.DRPPiece`: pieces of a density-restoring
  partition.

## Main results

* `CslibFrontier.Computability.Communication.Lifting.eq_fixedCoords_of_isStructured`: for `γ > 0`,
  the fixed coordinate set of an `(I, γ)`-structured uniform distribution on `X` equals
  `fixedCoords X`.
* `CslibFrontier.Computability.Communication.Lifting.exists_densityRestoringPartition_on`,
  `exists_densityRestoringPartition`: every distribution `μ` on `BitString n` partitions into
  pairwise-disjoint `(I^j, γ)`-structured pieces whose min-entropy drop is bounded by
  `γ * |I^j| + log₂ (1 / p^{≥ j})`.
-/

public section

namespace CslibFrontier.Computability.Communication.Lifting

open Cslib Cslib.Probability

/-- Marginal distribution of a random Boolean vector `μ` on a coordinate subset `I ⊆ Fin n`. -/
noncomputable def coordMarginal {n : ℕ} (μ : PMF (BitString n)) (I : Finset (Fin n)) :
    PMF (I → Bool) :=
  μ.map I.restrict

/-- `coordMarginal` evaluated at `a` equals the cylinder probability `{ x | I.restrict x = a }`. -/
theorem coordMarginal_apply_toReal {n : ℕ} (ν : PMF (BitString n)) (I : Finset (Fin n))
    (a : I → Bool) :
    (coordMarginal ν I a).toReal =
      (ν.toOuterMeasure { x : BitString n | I.restrict x = a }).toReal := by
  classical
  rw [coordMarginal, PMF.map_apply_toReal, PMF.toOuterMeasure_apply_toReal]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : I.restrict x = a <;> simp [h, eq_comm]

/-- `coordMarginal` of a uniform distribution on `X` equals the fiber density in `X`. -/
theorem coordMarginal_uniformOfFinset_apply_toReal {n : ℕ} {X : Finset (BitString n)}
    (hX : X.Nonempty) (I : Finset (Fin n)) (a : I → Bool) :
    (coordMarginal (PMF.uniformOfFinset X hX) I a).toReal =
      ((X.filter fun x ↦ I.restrict x = a).card : ℝ) / X.card := by
  rw [coordMarginal_apply_toReal, PMF.toOuterMeasure_uniformOfFinset_toReal]
  rfl

/-- `μ` is `γ`-spread on a coordinate subset `F ⊆ Fin n` if `H_∞(x_I) ≥ γ |I|` for all `I ⊆ F`. -/
def IsSpreadOn {n : ℕ} (μ : PMF (BitString n)) (F : Finset (Fin n)) (γ : ℝ) : Prop :=
  ∀ I ⊆ F, γ * I.card ≤ PMF.minEntropy (coordMarginal μ I)

/-- Characterization of `IsSpreadOn`. -/
theorem isSpreadOn_iff {n : ℕ} {μ : PMF (BitString n)} {F : Finset (Fin n)} {γ : ℝ} :
    IsSpreadOn μ F γ ↔ ∀ I ⊆ F, γ * I.card ≤ PMF.minEntropy (coordMarginal μ I) :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- `μ` is `γ`-spread if `H_∞(x_I) ≥ γ |I|` for all `I ⊆ Fin n`. -/
def IsSpread {n : ℕ} (μ : PMF (BitString n)) (γ : ℝ) : Prop :=
  IsSpreadOn μ Finset.univ γ

/-- `μ` is `(I, γ)`-structured if it is deterministic on `I` and `γ`-spread on `Iᶜ`. -/
def IsStructured {n : ℕ} (μ : PMF (BitString n)) (I : Finset (Fin n)) (γ : ℝ) : Prop :=
  (∃ a : I → Bool, (coordMarginal μ I a).toReal = 1) ∧ IsSpreadOn μ Iᶜ γ

/-- Characterization of `IsStructured`. -/
theorem isStructured_iff {n : ℕ} {μ : PMF (BitString n)} {I : Finset (Fin n)} {γ : ℝ} :
    IsStructured μ I γ ↔ (∃ a : I → Bool, (coordMarginal μ I a).toReal = 1) ∧ IsSpreadOn μ Iᶜ γ :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- The coordinates on which a set `X ⊆ BitString n` is constant. -/
def fixedCoords {n : ℕ} (X : Finset (BitString n)) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ ∀ x ∈ X, ∀ x' ∈ X, x j = x' j

/-- Every `j ∈ fixedCoords X` takes a constant value on `X`. -/
theorem eq_of_mem_fixedCoords {n : ℕ} {X : Finset (BitString n)} {j : Fin n}
    (hj : j ∈ fixedCoords X) {x x' : BitString n} (hx : x ∈ X) (hx' : x' ∈ X) :
    x j = x' j :=
  (Finset.mem_filter.mp hj).2 x hx x' hx'

/-- Characterization of `IsSpreadOn` for the uniform distribution on a nonempty `Finset`. -/
theorem isSpreadOn_uniformOfFinset_iff {n : ℕ} {X : Finset (BitString n)} (hX : X.Nonempty)
    {F : Finset (Fin n)} {γ : ℝ} :
    IsSpreadOn (PMF.uniformOfFinset X hX) F γ ↔
      ∀ I ⊆ F, ∀ a : I → Bool,
        ((X.filter fun x ↦ I.restrict x = a).card : ℝ) ≤ (2 : ℝ) ^ (-(γ * I.card)) * X.card := by
  have hXpos : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos
  constructor
  · intro h I hIF a
    have hmin := (PMF.le_minEntropy_iff _).mp (h I hIF) a
    rw [coordMarginal_uniformOfFinset_apply_toReal hX I a, div_le_iff₀ hXpos] at hmin
    exact hmin
  · intro h I hIF
    rw [PMF.le_minEntropy_iff]
    intro a
    rw [coordMarginal_uniformOfFinset_apply_toReal hX I a, div_le_iff₀ hXpos]
    exact h I hIF a

/-- For `γ > 0`, the fixed set `I` of an `(I, γ)`-structured uniform distribution on `X` equals
`fixedCoords X`. -/
theorem eq_fixedCoords_of_isStructured {n : ℕ} {X : Finset (BitString n)} (hX : X.Nonempty)
    {I : Finset (Fin n)} {γ : ℝ} (hγ : 0 < γ)
    (hS : IsStructured (PMF.uniformOfFinset X hX) I γ) : I = fixedCoords X := by
  obtain ⟨⟨a, ha⟩, hspread⟩ := hS
  have hXpos : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos
  have hfix : ∀ x ∈ X, I.restrict x = a := by
    rw [coordMarginal_uniformOfFinset_apply_toReal hX I a, div_eq_one_iff_eq hXpos.ne'] at ha
    have hcardN : (X.filter fun x ↦ I.restrict x = a).card = X.card := Nat.cast_injective ha
    have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ X) hcardN.ge
    intro x hx
    rw [← heq] at hx
    exact (Finset.mem_filter.mp hx).2
  ext j
  constructor
  · intro hj
    simp only [fixedCoords, Finset.mem_filter, Finset.mem_univ, true_and]
    intro x hx x' hx'
    have h1 := congrFun (hfix x hx) ⟨j, hj⟩
    have h2 := congrFun (hfix x' hx') ⟨j, hj⟩
    exact h1.trans h2.symm
  · intro hj
    by_contra hjI
    have hsub : ({j} : Finset (Fin n)) ⊆ Iᶜ :=
      Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr hjI)
    have ⟨x₀, hx₀⟩ := hX
    have hbd :=
      (isSpreadOn_uniformOfFinset_iff hX).mp hspread {j} hsub (({j} : Finset _).restrict x₀)
    have hall :
        X.filter (fun x ↦ ({j} : Finset _).restrict x = ({j} : Finset _).restrict x₀) = X := by
      ext x
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hx
      funext ⟨k, hk⟩
      have hkj : k = j := Finset.mem_singleton.mp hk
      subst hkj
      exact eq_of_mem_fixedCoords hj hx hx₀
    rw [hall, Finset.card_singleton, Nat.cast_one, mul_one] at hbd
    have hlt : (2 : ℝ) ^ (-γ) < 1 := by
      rw [Real.rpow_neg zero_le_two]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hγ)
    nlinarith

/-- A rectangle `X × Y ⊆ BitString n × BitString n` is `γ`-subcube-like with respect to
`(I, J)`. -/
def IsSubcubeLikeRect {n : ℕ} (X Y : Finset (BitString n)) (I J : Finset (Fin n)) (γ : ℝ) : Prop :=
  ∃ (hX : X.Nonempty) (hY : Y.Nonempty),
    IsStructured (PMF.uniformOfFinset X hX) I γ ∧
      IsStructured (PMF.uniformOfFinset Y hY) J γ

/-- Entropy deficiency `D_∞(X) = n - |I| - log₂ |X|` of a nonempty subset `X` with fixed set
`I`. -/
noncomputable def rectDeficiency {n : ℕ} (X : Finset (BitString n)) (I : Finset (Fin n)) : ℝ :=
  (n : ℝ) - I.card - Real.logb 2 X.card

/-- A single piece of a density-restoring partition of a subset of `BitString n`. -/
@[ext]
structure DRPPiece (n : ℕ) where
  /-- The subset `X^j ⊆ BitString n`. -/
  subset : Finset (BitString n)
  /-- The newly fixed coordinates `I^j ⊆ F`. -/
  fixed : Finset (Fin n)
  /-- Representative assignment fixing `I^j`. -/
  rep : BitString n

/-- Tail union `X^j ⊔ ⋯ ⊔ X^r` starting from index `j` of a piece list `L`. -/
def DRPPiece.tailUnion {n : ℕ} (L : List (DRPPiece n)) (j : ℕ) : Finset (BitString n) :=
  (L.drop j).foldr (fun p acc ↦ p.subset ∪ acc) ∅

/-- Membership in `tailUnion` means membership in some piece at index `≥ j`. -/
theorem DRPPiece.mem_tailUnion_iff {n : ℕ} (L : List (DRPPiece n)) (j : ℕ) (x : BitString n) :
    x ∈ DRPPiece.tailUnion L j ↔ ∃ p ∈ L.drop j, x ∈ p.subset := by
  unfold tailUnion
  induction (L.drop j) with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, ih]
    constructor
    · rintro (hx | ⟨q, hq, hxq⟩)
      · exact ⟨p, Or.inl rfl, hx⟩
      · exact ⟨q, Or.inr hq, hxq⟩
    · rintro ⟨q, rfl | hq, hxq⟩
      · exact Or.inl hxq
      · exact Or.inr ⟨q, hq, hxq⟩

private theorem DRPPiece.tailUnion_zero_cons {n : ℕ} (p : DRPPiece n) (L : List (DRPPiece n)) :
    DRPPiece.tailUnion (p :: L) 0 = p.subset ∪ DRPPiece.tailUnion L 0 := by
  simp only [tailUnion, List.drop_zero, List.foldr_cons]

private theorem DRPPiece.tailUnion_succ_cons {n : ℕ} (p : DRPPiece n) (L : List (DRPPiece n))
    (j : ℕ) : DRPPiece.tailUnion (p :: L) (j + 1) = DRPPiece.tailUnion L j := by
  simp only [tailUnion, List.drop_succ_cons]

private theorem exists_drp_step {n : ℕ} (μ : PMF (BitString n)) (F : Finset (Fin n))
    {γ : ℝ} (_hγ : 0 < γ) {W : Finset (BitString n)} (hWsub : ∀ x ∈ W, x ∈ μ.support)
    (hWne : W.Nonempty) :
    ∃ (I : Finset (Fin n)) (rep : BitString n),
      let Xj := W.filter fun x ↦ I.restrict x = I.restrict rep
      I ⊆ F ∧ Xj.Nonempty ∧
      (∀ x ∈ Xj, I.restrict x = I.restrict rep) ∧
      (∃ hXj : ∃ x ∈ (Xj : Set (BitString n)), x ∈ μ.support,
        IsSpreadOn (μ.filter (Xj : Set (BitString n)) hXj) (F \ I) γ ∧
        (2 : ℝ) ^ (-(γ * I.card)) * (μ.toOuterMeasure (W : Set (BitString n))).toReal ≤
          (μ.toOuterMeasure (Xj : Set (BitString n))).toReal) := by
  classical
  have hWsupp : ∃ x ∈ (W : Set (BitString n)), x ∈ μ.support := by
    obtain ⟨x₀, hx₀⟩ := hWne
    exact ⟨x₀, hx₀, hWsub x₀ hx₀⟩
  have hWpos : 0 < (μ.toOuterMeasure (W : Set (BitString n))).toReal :=
    (PMF.toOuterMeasure_toReal_pos_iff μ W).mpr hWsupp
  let ν : PMF (BitString n) := μ.filter (W : Set (BitString n)) hWsupp
  let C : Finset (Finset (Fin n) × BitString n) :=
    (F.powerset ×ˢ Finset.univ).filter fun p ↦
      (2 : ℝ) ^ (-(γ * p.1.card)) ≤ (coordMarginal ν p.1 (p.1.restrict p.2)).toReal
  have hCne : C.Nonempty := by
    refine ⟨(∅, fun _ ↦ false), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
        Finset.mem_univ _⟩, ?_⟩⟩
    rw [Finset.card_empty, Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero,
      coordMarginal_apply_toReal]
    have huniv : { x : BitString n | (∅ : Finset (Fin n)).restrict x =
        (∅ : Finset (Fin n)).restrict (fun _ ↦ false) } = Set.univ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      funext ⟨_, h⟩; exact (Finset.notMem_empty _ h).elim
    rw [huniv]
    have h1 : (ν.toOuterMeasure Set.univ).toReal = 1 := by
      simpa using PMF.toOuterMeasure_toReal_add_compl ν Set.univ
    rw [h1]
  obtain ⟨⟨I, rep⟩, hmem, hmax⟩ := Finset.exists_max_image C (fun p ↦ p.1.card) hCne
  have hIF : I ⊆ F := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hmem).1).1
  have hge : (2 : ℝ) ^ (-(γ * I.card)) ≤ (coordMarginal ν I (I.restrict rep)).toReal :=
    (Finset.mem_filter.mp hmem).2
  set Xj := W.filter fun x ↦ I.restrict x = I.restrict rep
  have hmeas_Xj : (coordMarginal ν I (I.restrict rep)).toReal =
      (μ.toOuterMeasure (Xj : Set (BitString n))).toReal /
        (μ.toOuterMeasure (W : Set (BitString n))).toReal := by
    rw [coordMarginal_apply_toReal, PMF.toOuterMeasure_apply_toReal,
      PMF.toOuterMeasure_apply_toReal, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [PMF.filter_apply_toReal]
    by_cases hxW : x ∈ W <;> by_cases hxI : I.restrict x = I.restrict rep <;>
      simp [Xj, hxW, hxI]
  have hXj_mass : (2 : ℝ) ^ (-(γ * I.card)) * (μ.toOuterMeasure (W : Set (BitString n))).toReal ≤
      (μ.toOuterMeasure (Xj : Set (BitString n))).toReal := by
    rw [hmeas_Xj, le_div_iff₀ hWpos] at hge
    exact hge
  have hXj_pos : 0 < (μ.toOuterMeasure (Xj : Set (BitString n))).toReal :=
    lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos two_pos _) hWpos) hXj_mass
  have hXj_supp : ∃ x ∈ (Xj : Set (BitString n)), x ∈ μ.support :=
    (PMF.toOuterMeasure_toReal_pos_iff μ Xj).mp hXj_pos
  have hXj_ne : Xj.Nonempty := by
    obtain ⟨x, hx, _⟩ := hXj_supp
    exact ⟨x, hx⟩
  refine ⟨I, rep, hIF, hXj_ne, fun x hx ↦ (Finset.mem_filter.mp hx).2, hXj_supp, ?_, hXj_mass⟩
  rw [isSpreadOn_iff]
  intro K hKFI
  rw [PMF.le_minEntropy_iff]
  intro b
  by_cases hK : K = ∅
  · subst hK
    rw [Finset.card_empty, Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero]
    rw [coordMarginal_apply_toReal]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by rw [ENNReal.ofReal_one]; exact PMF.toOuterMeasure_le_one _ _)
  · have hKne : K.Nonempty := Finset.nonempty_iff_ne_empty.mpr hK
    have hdisj : Disjoint I K := by
      rw [Finset.disjoint_right]
      exact fun k hk ↦ (Finset.mem_sdiff.mp (hKFI hk)).2
    let rep' : BitString n := fun j ↦
      if hj : j ∈ K then b ⟨j, hj⟩ else rep j
    have hIK_sub : I ∪ K ⊆ F :=
      Finset.union_subset hIF (hKFI.trans Finset.sdiff_subset)
    have hIK_card : (I ∪ K).card = I.card + K.card := Finset.card_union_of_disjoint hdisj
    have hnot_mem : (I ∪ K, rep') ∉ C := by
      intro hmem'
      have hle := hmax (I ∪ K, rep') hmem'
      dsimp only at hle
      have hKpos : 0 < K.card := hKne.card_pos
      omega
    have hlt : (coordMarginal ν (I ∪ K) ((I ∪ K).restrict rep')).toReal <
        (2 : ℝ) ^ (-(γ * (I ∪ K).card)) := by
      by_contra hcon
      push Not at hcon
      exact hnot_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hIK_sub, Finset.mem_univ _⟩, hcon⟩)
    have hcyl_eq : { x : BitString n | (I ∪ K).restrict x = (I ∪ K).restrict rep' } =
        { x : BitString n | I.restrict x = I.restrict rep ∧ K.restrict x = b } := by
      ext x
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h
        refine ⟨funext fun ⟨j, hj⟩ ↦ ?_, funext fun ⟨j, hj⟩ ↦ ?_⟩
        · have hjK : j ∉ K := Finset.disjoint_left.mp hdisj hj
          have := congrFun h ⟨j, Finset.mem_union_left K hj⟩
          simpa [rep', hjK] using this
        · have := congrFun h ⟨j, Finset.mem_union_right I hj⟩
          simpa [rep', hj] using this
      · rintro ⟨h1, h2⟩
        funext ⟨j, hj⟩
        rcases Finset.mem_union.mp hj with hjI | hjK
        · have hjnotK : j ∉ K := Finset.disjoint_left.mp hdisj hjI
          have := congrFun h1 ⟨j, hjI⟩
          simpa [rep', hjnotK] using this
        · have := congrFun h2 ⟨j, hjK⟩
          simpa [rep', hjK] using this
    have hratio : (coordMarginal (μ.filter (Xj : Set (BitString n)) hXj_supp) K b).toReal =
        (coordMarginal ν (I ∪ K) ((I ∪ K).restrict rep')).toReal /
          (coordMarginal ν I (I.restrict rep)).toReal := by
      rw [hmeas_Xj, coordMarginal_apply_toReal, coordMarginal_apply_toReal, hcyl_eq]
      have hnum : (ν.toOuterMeasure { x : BitString n | I.restrict x = I.restrict rep ∧
            K.restrict x = b }).toReal =
          ((μ.filter (Xj : Set (BitString n)) hXj_supp).toOuterMeasure
            { x : BitString n | K.restrict x = b }).toReal *
            ((μ.toOuterMeasure (Xj : Set (BitString n))).toReal /
              (μ.toOuterMeasure (W : Set (BitString n))).toReal) := by
        rw [PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [PMF.filter_apply_toReal, PMF.filter_apply_toReal]
        by_cases hxW : x ∈ W <;> by_cases hxI : I.restrict x = I.restrict rep <;>
          by_cases hxK : K.restrict x = b <;>
          simp only [Set.mem_ofPred_eq, Finset.mem_coe, Xj, Finset.mem_filter,
            hxW, hxI, hxK, and_self, and_true, and_false, ↓reduceIte, zero_mul]
        field_simp [hWpos.ne']
        exact (mul_div_cancel_right₀ _ hXj_pos.ne').symm
      rw [hnum]
      have hden_pos : 0 < (μ.toOuterMeasure (Xj : Set (BitString n))).toReal /
          (μ.toOuterMeasure (W : Set (BitString n))).toReal := div_pos hXj_pos hWpos
      exact (mul_div_cancel_right₀ _ hden_pos.ne').symm
    rw [hratio]
    have hden_pos : 0 < (coordMarginal ν I (I.restrict rep)).toReal :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos _) hge
    rw [div_le_iff₀ hden_pos]
    have hpow : (2 : ℝ) ^ (-(γ * (I ∪ K).card)) =
        (2 : ℝ) ^ (-(γ * K.card)) * (2 : ℝ) ^ (-(γ * I.card)) := by
      rw [hIK_card, Nat.cast_add, mul_add, neg_add, Real.rpow_add two_pos, mul_comm]
    calc (coordMarginal ν (I ∪ K) ((I ∪ K).restrict rep')).toReal
        ≤ (2 : ℝ) ^ (-(γ * (I ∪ K).card)) := hlt.le
      _ = (2 : ℝ) ^ (-(γ * K.card)) * (2 : ℝ) ^ (-(γ * I.card)) := hpow
      _ ≤ (2 : ℝ) ^ (-(γ * K.card)) * (coordMarginal ν I (I.restrict rep)).toReal :=
          mul_le_mul_of_nonneg_left hge (Real.rpow_pos_of_pos two_pos _).le

/-- Density-restoring partition on an arbitrary free coordinate set `F ⊆ Fin n`:
every distribution `μ` on `BitString n` partitions its support into pairwise-disjoint pieces
`X^0, …, X^{r-1}` with `I^j ⊆ F` such that each conditioned distribution `μ | X^j` is constant on
`I^j`, `γ`-spread on `F \ I^j`, and satisfies
`H_∞(μ | X^j) ≥ H_∞(μ) - γ |I^j| - log₂ (1 / p^{≥ j})`. -/
theorem exists_densityRestoringPartition_on {n : ℕ} (μ : PMF (BitString n))
    (F : Finset (Fin n)) {γ : ℝ} (hγ : 0 < γ) :
    ∃ L : List (DRPPiece n),
      (∀ p ∈ L, p.subset.Nonempty ∧ p.fixed ⊆ F ∧
        (∀ x ∈ p.subset, x ∈ μ.support) ∧
        ∀ x ∈ p.subset, p.fixed.restrict x = p.fixed.restrict p.rep) ∧
      L.Pairwise (fun p q ↦ Disjoint p.subset q.subset) ∧
      (∀ x : BitString n, x ∈ μ.support ↔ x ∈ DRPPiece.tailUnion L 0) ∧
      ∀ (j : ℕ) (hj : j < L.length),
        let p := L[j]'hj
        ∃ hp : ∃ x ∈ (p.subset : Set (BitString n)), x ∈ μ.support,
          IsSpreadOn (μ.filter (p.subset : Set (BitString n)) hp) (F \ p.fixed) γ ∧
          PMF.minEntropy μ - γ * p.fixed.card -
            Real.logb 2
              (1 / (μ.toOuterMeasure (DRPPiece.tailUnion L j : Set (BitString n))).toReal) ≤
            PMF.minEntropy (μ.filter (p.subset : Set (BitString n)) hp) := by
  classical
  suffices h : ∀ k (W : Finset (BitString n)), W.card = k →
      (∀ x ∈ W, x ∈ μ.support) →
      ∃ L : List (DRPPiece n),
        (∀ p ∈ L, p.subset.Nonempty ∧ p.fixed ⊆ F ∧ p.subset ⊆ W ∧
          ∀ x ∈ p.subset, p.fixed.restrict x = p.fixed.restrict p.rep) ∧
        L.Pairwise (fun p q ↦ Disjoint p.subset q.subset) ∧
        DRPPiece.tailUnion L 0 = W ∧
        ∀ (j : ℕ) (hj : j < L.length),
          let p := L[j]'hj
          ∃ hp : ∃ x ∈ (p.subset : Set (BitString n)), x ∈ μ.support,
            IsSpreadOn (μ.filter (p.subset : Set (BitString n)) hp) (F \ p.fixed) γ ∧
            PMF.minEntropy μ - γ * p.fixed.card -
              Real.logb 2
                (1 / (μ.toOuterMeasure (DRPPiece.tailUnion L j : Set (BitString n))).toReal) ≤
              PMF.minEntropy (μ.filter (p.subset : Set (BitString n)) hp) by
    let suppFin : Finset (BitString n) := Finset.univ.filter fun x ↦ x ∈ μ.support
    obtain ⟨L, h1, h2, h3, h4⟩ := h suppFin.card suppFin rfl fun x hx ↦ (Finset.mem_filter.mp hx).2
    refine ⟨L, fun p hp ↦ ?_, h2, ?_, h4⟩
    · obtain ⟨hne, hsubF, hsubW, hfix⟩ := h1 p hp
      exact ⟨hne, hsubF, fun x hx ↦ (Finset.mem_filter.mp (hsubW hx)).2, hfix⟩
    · intro x
      rw [h3]
      simp [suppFin]
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro W hWk hWsub
  by_cases hWe : W = ∅
  · subst hWe
    refine ⟨[], by simp, by simp, rfl, fun j hj ↦ by simp at hj⟩
  · have hWne : W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hWe
    obtain ⟨I, rep, hIF, hXj_ne, hXj_fix, hXj_supp, hspread, hmass⟩ :=
      exists_drp_step μ F hγ hWsub hWne
    set Xj : Finset (BitString n) := W.filter fun x ↦ I.restrict x = I.restrict rep
    have hXj_sub : Xj ⊆ W := Finset.filter_subset _ W
    have hlt : (W \ Xj).card < k := by
      rw [← hWk]
      exact Finset.card_lt_card (Finset.sdiff_ssubset hXj_sub hXj_ne)
    obtain ⟨L', h1', h2', h3', h4'⟩ :=
      ih _ hlt (W \ Xj) rfl fun x hx ↦ hWsub x (Finset.sdiff_subset hx)
    let piece : DRPPiece n := ⟨Xj, I, rep⟩
    refine ⟨piece :: L', ?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨hXj_ne, hIF, hXj_sub, hXj_fix⟩
      · obtain ⟨hne, hsubF, hsubW, hfix⟩ := h1' p hp'
        exact ⟨hne, hsubF, hsubW.trans Finset.sdiff_subset, hfix⟩
    · refine List.Pairwise.cons (fun q hq ↦ ?_) h2'
      exact Finset.disjoint_of_subset_right (h1' q hq).2.2.1 Finset.disjoint_sdiff
    · rw [DRPPiece.tailUnion_zero_cons, h3', Finset.union_sdiff_of_subset hXj_sub]
    · intro j hj
      cases j with
      | zero =>
        dsimp only [List.getElem_cons_zero, piece]
        refine ⟨hXj_supp, hspread, ?_⟩
        have htail0 : DRPPiece.tailUnion (piece :: L') 0 = W := by
          rw [DRPPiece.tailUnion_zero_cons, h3', Finset.union_sdiff_of_subset hXj_sub]
        rw [htail0, PMF.le_minEntropy_iff]
        intro x
        rw [PMF.filter_apply_toReal]
        by_cases hx : x ∈ (Xj : Set (BitString n))
        · simp only [hx, ↓reduceIte]
          have hWpos : 0 < (μ.toOuterMeasure (W : Set (BitString n))).toReal :=
            (PMF.toOuterMeasure_toReal_pos_iff μ W).mpr (by
              obtain ⟨x₀, hx₀, hs₀⟩ := hXj_supp
              exact ⟨x₀, hXj_sub hx₀, hs₀⟩)
          have hμx : (μ x).toReal ≤ (2 : ℝ) ^ (-PMF.minEntropy μ) :=
            PMF.toReal_apply_le_rpow_neg_minEntropy μ x
          have hlog : (2 : ℝ) ^ Real.logb 2
              (1 / (μ.toOuterMeasure (W : Set (BitString n))).toReal) =
              1 / (μ.toOuterMeasure (W : Set (BitString n))).toReal :=
            Real.rpow_logb two_pos one_lt_two.ne' (one_div_pos.mpr hWpos)
          have hrhs : (2 : ℝ) ^ (-(PMF.minEntropy μ - γ * I.card -
              Real.logb 2 (1 / (μ.toOuterMeasure (W : Set (BitString n))).toReal))) =
              (2 : ℝ) ^ (-PMF.minEntropy μ) /
                ((2 : ℝ) ^ (-(γ * I.card)) *
                  (μ.toOuterMeasure (W : Set (BitString n))).toReal) := by
            have h1 : -(PMF.minEntropy μ - γ * I.card -
                Real.logb 2 (1 / (μ.toOuterMeasure (W : Set (BitString n))).toReal)) =
                (-PMF.minEntropy μ) + (γ * I.card) +
                  Real.logb 2 (1 / (μ.toOuterMeasure (W : Set (BitString n))).toReal) := by ring
            rw [h1, Real.rpow_add two_pos, Real.rpow_add two_pos, hlog,
              Real.rpow_neg zero_le_two (γ * I.card)]
            field_simp [hWpos.ne', (Real.rpow_pos_of_pos two_pos (γ * I.card)).ne']
          rw [hrhs]
          exact div_le_div₀ (by positivity) hμx
            (mul_pos (Real.rpow_pos_of_pos two_pos _) hWpos) hmass
        · simp only [hx, ↓reduceIte]
          positivity
      | succ j' =>
        rw [DRPPiece.tailUnion_succ_cons]
        exact h4' j' (Nat.lt_of_succ_lt_succ hj)

/-- Density-restoring partition on the full hypercube `{0, 1}^n`: specialization to
`F = Finset.univ`, producing `(I^j, γ)`-structured conditioned pieces with the min-entropy lower
bound on the unfixed coordinate marginal. -/
theorem exists_densityRestoringPartition {n : ℕ} (μ : PMF (BitString n)) {γ : ℝ} (hγ : 0 < γ) :
    ∃ L : List (DRPPiece n),
      (∀ p ∈ L, p.subset.Nonempty ∧ ∀ x ∈ p.subset, x ∈ μ.support) ∧
      L.Pairwise (fun p q ↦ Disjoint p.subset q.subset) ∧
      (∀ x : BitString n, x ∈ μ.support ↔ x ∈ DRPPiece.tailUnion L 0) ∧
      ∀ (j : ℕ) (hj : j < L.length),
        let p := L[j]'hj
        ∃ hp : ∃ x ∈ (p.subset : Set (BitString n)), x ∈ μ.support,
          IsStructured (μ.filter (p.subset : Set (BitString n)) hp) p.fixed γ ∧
          PMF.minEntropy μ - γ * p.fixed.card -
            Real.logb 2
              (1 / (μ.toOuterMeasure (DRPPiece.tailUnion L j : Set (BitString n))).toReal) ≤
            PMF.minEntropy
              (coordMarginal (μ.filter (p.subset : Set (BitString n)) hp) p.fixedᶜ) := by
  classical
  obtain ⟨L, h1, h2, h3, h4⟩ := exists_densityRestoringPartition_on μ Finset.univ hγ
  refine ⟨L, fun p hp ↦ ⟨(h1 p hp).1, (h1 p hp).2.2.1⟩, h2, h3, fun j hj ↦ ?_⟩
  obtain ⟨hp, hspread, hmin⟩ := h4 j hj
  set p := L[j]'hj
  have hpmem : p ∈ L := List.getElem_mem hj
  have hfix : ∀ x ∈ p.subset, p.fixed.restrict x = p.fixed.restrict p.rep := (h1 p hpmem).2.2.2
  refine ⟨hp, ?_, ?_⟩
  · rw [isStructured_iff]
    refine ⟨⟨p.fixed.restrict p.rep, ?_⟩, ?_⟩
    · rw [coordMarginal_apply_toReal, PMF.toOuterMeasure_apply_toReal]
      have hpos : 0 < (μ.toOuterMeasure (p.subset : Set (BitString n))).toReal :=
        (PMF.toOuterMeasure_toReal_pos_iff μ p.subset).mpr hp
      have hdiv : (μ.toOuterMeasure (p.subset : Set (BitString n))).toReal /
          (μ.toOuterMeasure (p.subset : Set (BitString n))).toReal = 1 := div_self hpos.ne'
      conv_rhs =>
        rw [← hdiv]
        lhs
        rw [PMF.toOuterMeasure_apply_toReal]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [PMF.filter_apply_toReal]
      by_cases hx : x ∈ p.subset
      · simp only [Set.mem_ofPred_eq, hfix x hx, Finset.mem_coe, hx, ↓reduceIte]
      · simp only [Finset.mem_coe, hx, ↓reduceIte, zero_div, ite_self]
    · simpa [Finset.compl_eq_univ_sdiff] using hspread
  · refine hmin.trans ?_
    rw [PMF.le_minEntropy_iff]
    intro y
    rw [coordMarginal_apply_toReal, PMF.toOuterMeasure_apply_toReal]
    have hcard_le : ∀ x₁ x₂ : BitString n, x₁ ∈ p.subset → x₂ ∈ p.subset →
        p.fixedᶜ.restrict x₁ = y → p.fixedᶜ.restrict x₂ = y → x₁ = x₂ := by
      intro x₁ x₂ hx₁ hx₂ hy₁ hy₂
      funext k
      by_cases hk : k ∈ p.fixed
      · exact (congrFun (hfix x₁ hx₁) ⟨k, hk⟩).trans (congrFun (hfix x₂ hx₂) ⟨k, hk⟩).symm
      · have hkc : k ∈ p.fixedᶜ := Finset.mem_compl.mpr hk
        exact (congrFun hy₁ ⟨k, hkc⟩).trans (congrFun hy₂ ⟨k, hkc⟩).symm
    by_cases hex : ∃ x₀ ∈ p.subset, p.fixedᶜ.restrict x₀ = y
    · obtain ⟨x₀, hx₀, hy₀⟩ := hex
      rw [Finset.sum_eq_single x₀]
      · simp only [Set.mem_ofPred_eq, hy₀, ↓reduceIte]
        exact PMF.toReal_apply_le_rpow_neg_minEntropy _ x₀
      · intro x _ hne
        by_cases hx : x ∈ p.subset
        · have hyx : p.fixedᶜ.restrict x ≠ y := fun h ↦ hne (hcard_le x x₀ hx hx₀ h hy₀)
          simp [hyx]
        · rw [PMF.filter_apply_toReal]; simp [hx]
      · intro hnm; exact (hnm (Finset.mem_univ _)).elim
    · push Not at hex
      refine le_trans (le_of_eq (Finset.sum_eq_zero fun x _ ↦ ?_)) (Real.rpow_nonneg two_pos.le _)
      by_cases hx : x ∈ p.subset
      · simp [hex x hx]
      · rw [PMF.filter_apply_toReal]; simp [hx]

end CslibFrontier.Computability.Communication.Lifting
