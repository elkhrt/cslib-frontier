module

public import CslibFrontier.Computability.Circuit.Arithmetic.SigmaPi
public import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Characteristic-Zero Depth-4 to Depth-3 Arithmetic Formula Reduction

This module formalizes depth-4 to depth-3 reduction for products of `ΣΠ` arithmetic formulas over
an arbitrary field `K` of characteristic zero (`[Field K] [CharZero K]`).

Given `a` polynomials `Q_i = ∑_{j < m_i} ∏_{r < b} ℓ_{i,j,r}` where each `ℓ_{i,j,r}` is an affine
linear form (`totalDegree ≤ 1`), we construct an alternating depth-3 (`ΣΠΣ`) formula over `K`
computing `∏_{i < a} Q_i` of size at most
`1 + 2 ^ a * (2 * b) * (b * M * 2 ^ b + 1) ^ 3 * (N + 3)` (where `M = ∑_i m_i`), via:

1. The Ryser–Fischer identity expressing `b! * ∏_{r < b} ℓ_r` as a signed sum of `2 ^ b` powers
   of affine linear forms;
2. Inclusion–exclusion expressing `(b!)^a * ∏_{i < a} Q_i` as the `w^a`-coefficient of an
   alternating sum of `2 ^ a` products of terms `1 ± w L^b`;
3. Factoring `1 ± (u L)^b` over the splitting field of the `(2b)`-th cyclotomic polynomial using
   a primitive `(2b)`-th root of unity `ξ`, descending back to `K` via `minpoly K ξ` remainder
   projection, and extracting coefficients via bivariate Lagrange interpolation over `K`.

## Main definitions

* `CslibFrontier.Computability.Circuit.Arithmetic.IsLeaf`: leaf predicate (input variable or
  constant gate) for `SPFormula`.
* `CslibFrontier.Computability.Circuit.Arithmetic.IsSigmaPiSigma`,
  `CslibFrontier.Computability.Circuit.Arithmetic.IsPiSigma`: alternating `(ΣΠ)^Δ Σ` and
  `Π (ΣΠ)^Δ Σ` formula predicates.

## Main results

* `CslibFrontier.Computability.Circuit.Arithmetic.ryser_prod_eq_sum_pow`: the Ryser–Fischer
  identity over any commutative ring.
* `CslibFrontier.Computability.Circuit.Arithmetic.exists_depth3_of_product_of_sigmaPi`: depth-3
  (`ΣΠΣ`) formula construction for `∏_{i < a} ∑_{j < m_i} ∏_{r < b} ℓ_{i,j,r}` over any
  characteristic-zero field `K`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open MvPolynomial Cslib.Circuits Cslib.Circuits.Arithmetic

section AlternatingPredicates

variable {K : Type*} {N : ℕ}

/-- A formula is a leaf if it is an input variable or a constant gate. -/
@[expose] def IsLeaf : SPFormula K N → Prop
  | .input _ => True
  | .gate (.const _) _ => True
  | _ => False

mutual
/-- A formula is an alternating `(ΣΠ)^Δ Σ` formula. -/
@[expose] def IsSigmaPiSigma : ℕ → SPFormula K N → Prop
  | 0, .gate (.add _ _) args => ∀ j, IsLeaf (args j)
  | Δ + 1, .gate (.add _ _) args => ∀ j, IsPiSigma Δ (args j)
  | _, _ => False

/-- A formula is an alternating `Π (ΣΠ)^Δ Σ` formula (a product gate of fan-in at least `1`
whose children are `(ΣΠ)^Δ Σ` formulas). -/
@[expose] def IsPiSigma : ℕ → SPFormula K N → Prop
  | Δ, .gate (.mul m) args => 1 ≤ m ∧ ∀ j, IsSigmaPiSigma Δ (args j)
  | _, _ => False
end

end AlternatingPredicates

section AffineSigmaFormula

variable {K : Type*} {N : ℕ}

/-- Every polynomial of total degree at most `1` is determined by its constant term and linear
coefficients. -/
private theorem eq_C_add_sum_X_of_totalDegree_le_one [CommSemiring K]
    (f : MvPolynomial (Fin N) K) (hf : f.totalDegree ≤ 1) :
    f = MvPolynomial.C (f.coeff 0) +
      ∑ i : Fin N, MvPolynomial.C (f.coeff (Finsupp.single i 1)) * MvPolynomial.X i := by
  classical
  ext μ
  conv_rhs =>
    rw [← MvPolynomial.lcoeff_apply, map_add, MvPolynomial.lcoeff_apply, MvPolynomial.lcoeff_apply]
  rw [MvPolynomial.coeff_C, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  by_cases h0 : μ = 0
  · subst h0
    simp only [↓reduceIte, Finsupp.single_ne_zero.mpr one_ne_zero, mul_zero, Finset.sum_const_zero,
      add_zero]
  · rw [ite_eq_right (fun h => absurd h.symm h0), zero_add]
    by_cases hsingle : ∃ i : Fin N, μ = Finsupp.single i 1
    · obtain ⟨i₀, rfl⟩ := hsingle
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hji
        have hne : Finsupp.single j (1 : ℕ) ≠ Finsupp.single i₀ 1 := fun h => by
          have h' := congrArg (fun g : Fin N →₀ ℕ => g j) h
          rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hji] at h'
          exact one_ne_zero h'
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    · push Not at hsingle
      have hsum0 : ∑ i : Fin N,
          f.coeff (Finsupp.single i 1) * (if Finsupp.single i 1 = μ then (1 : K) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [ite_eq_right (fun h => hsingle i h.symm), mul_zero]
      rw [hsum0]
      by_contra hne0
      have hmem : μ ∈ f.support := MvPolynomial.mem_support_iff.mpr hne0
      have hdeg : μ.sum (fun _ k => k) ≤ 1 :=
        (MvPolynomial.le_totalDegree hmem).trans hf
      have hsupp_ne : μ.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        exact h0 (Finsupp.support_eq_empty.mp hemp)
      obtain ⟨i₀, hi₀⟩ := hsupp_ne
      have hpos : 1 ≤ μ i₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀)
      have hsum_eq : μ.sum (fun _ k => k) = ∑ i ∈ μ.support, μ i := rfl
      have hrest0 : ∀ j ∈ μ.support.erase i₀, μ j = 0 := by
        intro j hj
        have hle := Finset.add_sum_erase μ.support (fun i => μ i) hi₀
        have hj_le : μ j ≤ ∑ i ∈ μ.support.erase i₀, μ i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
        omega
      have hmu_i0 : μ i₀ = 1 := by
        have hle := Finset.add_sum_erase μ.support (fun i => μ i) hi₀
        omega
      refine hsingle i₀ ?_
      ext j
      by_cases hji : j = i₀
      · subst hji; simp [hmu_i0]
      · rw [Finsupp.single_eq_of_ne hji]
        by_cases hj : j ∈ μ.support
        · exact hrest0 j (Finset.mem_erase.mpr ⟨hji, hj⟩)
        · exact Finsupp.notMem_support_iff.mp hj

/-- Canonical `Σ` (`IsSigmaPiSigma 0`) formula of `nodeCount = N + 2` computing any affine linear
polynomial `f` (`f.totalDegree ≤ 1`). -/
private noncomputable def affineSigmaFormula [CommSemiring K] (f : MvPolynomial (Fin N) K) :
    SPFormula K N :=
  SPFormula.add
    (fun j : Fin (N + 1) =>
      if hj : j.val < N then f.coeff (Finsupp.single ⟨j.val, hj⟩ 1) else f.coeff 0)
    (fun j : Fin (N + 1) =>
      if hj : j.val < N then Formula.input ⟨j.val, hj⟩ else SPFormula.const 1)

private theorem affineSigmaFormula_spec [CommSemiring K] (f : MvPolynomial (Fin N) K)
    (hf : f.totalDegree ≤ 1) :
    IsSigmaPiSigma 0 (affineSigmaFormula f) ∧
    (affineSigmaFormula f).polynomial = f ∧
    (affineSigmaFormula f).nodeCount = N + 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    dsimp only [affineSigmaFormula]
    split_ifs <;> trivial
  · rw [affineSigmaFormula, SPFormula.polynomial_add, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_irrefl,
      SPFormula.polynomial_const, map_one, mul_one, Fin.eta]
    have hX : ∀ i : Fin N,
        SPFormula.polynomial (Formula.input i : SPFormula K N) = MvPolynomial.X i := fun _ => rfl
    simp_rw [hX]
    rw [add_comm]
    exact (eq_C_add_sum_X_of_totalDegree_le_one f hf).symm
  · simp only [affineSigmaFormula, SPFormula.add, Formula.nodeCount_gate]
    have h1 : ∀ j : Fin (N + 1),
        (if hj : j.val < N then (Formula.input ⟨j.val, hj⟩ : SPFormula K N)
          else SPFormula.const 1).nodeCount = 1 := by
      intro j
      split_ifs <;> rfl
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      SigmaPiOp.arity]

end AffineSigmaFormula

section RyserAndInclusionExclusion

/-- **Ryser–Fischer identity**: over any commutative ring `R`,
`b! * ∏_{r < b} f r = ∑_{T ⊆ Fin b} (-1)^(b - |T|) * (∑_{r ∈ T} f r)^b`. -/
theorem ryser_prod_eq_sum_pow {R : Type*} [CommRing R] (b : ℕ) (f : Fin b → R) :
    (b.factorial : R) * ∏ r : Fin b, f r =
      ∑ T : Finset (Fin b), (-1 : R) ^ (b - T.card) * (∑ r ∈ T, f r) ^ b := by
  classical
  have hexp : ∀ T : Finset (Fin b),
      (∑ r ∈ T, f r) ^ b =
        ∑ g ∈ Fintype.piFinset (fun _ : Fin b => T), ∏ k : Fin b, f (g k) := by
    intro T
    rw [show (∑ r ∈ T, f r) ^ b = ∏ _ : Fin b, ∑ r ∈ T, f r by simp]
    simpa [Fintype.piFinset] using
      (Finset.prod_univ_sum (t := fun _ : Fin b => T) (f := fun _ r => f r))
  simp_rw [hexp, Finset.mul_sum]
  have hmem : ∀ (T : Finset (Fin b)) (g : Fin b → Fin b),
      g ∈ Fintype.piFinset (fun _ : Fin b => T) ↔ Finset.univ.image g ⊆ T := by
    intro T g
    simp only [Fintype.mem_piFinset, Finset.subset_iff, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact ⟨fun h x ⟨k, hk⟩ => hk ▸ h k, fun h k => h ⟨k, rfl⟩⟩
  have hswap :
      ∑ T : Finset (Fin b),
        ∑ g ∈ Fintype.piFinset (fun _ : Fin b => T),
          (-1 : R) ^ (b - T.card) * ∏ k : Fin b, f (g k) =
      ∑ g : Fin b → Fin b,
        (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin b) => Finset.univ.image g ⊆ T),
          (-1 : R) ^ (b - T.card)) * ∏ k : Fin b, f (g k) := by
    trans ∑ T : Finset (Fin b), ∑ g : Fin b → Fin b,
        if Finset.univ.image g ⊆ T then (-1 : R) ^ (b - T.card) * ∏ k : Fin b, f (g k) else 0
    · refine Finset.sum_congr rfl fun T _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_mul, ← Finset.sum_filter]
  rw [hswap]
  have hcancel : ∀ g : Fin b → Fin b, Finset.univ.image g ≠ Finset.univ →
      (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin b) => Finset.univ.image g ⊆ T),
        (-1 : R) ^ (b - T.card)) = 0 := by
    intro g hne
    have hnot : ∃ r₀ : Fin b, r₀ ∉ Finset.univ.image g := by
      by_contra hall
      push Not at hall
      exact hne (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨r₀, hr₀⟩ := hnot
    let S := Finset.univ.filter (fun T : Finset (Fin b) => Finset.univ.image g ⊆ T)
    let S_in := S.filter (fun T => r₀ ∈ T)
    let S_out := S.filter (fun T => r₀ ∉ T)
    have hdisj : Disjoint S_in S_out := by
      rw [Finset.disjoint_left]
      intro T h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : S_in ∪ S_out = S := by
      ext T
      simp only [S_in, S_out, Finset.mem_union, Finset.mem_filter]
      tauto
    have hbij : ∑ T ∈ S_in, (-1 : R) ^ (b - T.card) =
        ∑ T ∈ S_out, (-1 : R) ^ (b - (insert r₀ T).card) := by
      refine Finset.sum_nbij (fun T => T.erase r₀) ?_ ?_ ?_ ?_
      · intro T hT
        have hTS := (Finset.mem_filter.mp hT).1
        have hsub := (Finset.mem_filter.mp hTS).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Finset.notMem_erase r₀ T⟩
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun h => hr₀ (h ▸ hx), hsub hx⟩
      · intro T₁ hT₁ T₂ hT₂ heq
        have h1 := (Finset.mem_filter.mp hT₁).2
        have h2 := (Finset.mem_filter.mp hT₂).2
        dsimp only at heq
        rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
      · intro T hT
        have hTS := (Finset.mem_filter.mp hT).1
        have hsub := (Finset.mem_filter.mp hTS).2
        have hnot_in := (Finset.mem_filter.mp hT).2
        refine ⟨insert r₀ T, ?_, Finset.erase_insert hnot_in⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hsub.trans (Finset.subset_insert r₀ T)⟩, Finset.mem_insert_self r₀ T⟩
      · intro T hT
        rw [Finset.insert_erase (Finset.mem_filter.mp hT).2]
    change ∑ T ∈ S, (-1 : R) ^ (b - T.card) = 0
    rw [← hunion, Finset.sum_union hdisj, hbij, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun T hT => ?_
    have hnot_in := (Finset.mem_filter.mp hT).2
    have hcard_lt : T.card < b := by
      have h1 := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ T, fun h => hnot_in (h.symm ▸ Finset.mem_univ r₀)⟩)
      simpa using h1
    rw [Finset.card_insert_of_notMem hnot_in]
    have hsub1 : b - T.card = (b - (T.card + 1)) + 1 := by omega
    rw [hsub1, pow_succ]
    ring
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun g : Fin b → Fin b => Finset.univ.image g = Finset.univ)]
  have hzero_rest :
      ∑ g ∈ Finset.univ.filter (fun g : Fin b → Fin b => ¬Finset.univ.image g = Finset.univ),
        (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin b) => Finset.univ.image g ⊆ T),
          (-1 : R) ^ (b - T.card)) * ∏ k : Fin b, f (g k) = 0 := by
    refine Finset.sum_eq_zero fun g hg => ?_
    rw [hcancel g (Finset.mem_filter.mp hg).2, zero_mul]
  rw [hzero_rest, add_zero]
  have hbij_term : ∀ g ∈ Finset.univ.filter (fun g : Fin b → Fin b =>
      Finset.univ.image g = Finset.univ),
      (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin b) => Finset.univ.image g ⊆ T),
        (-1 : R) ^ (b - T.card)) * ∏ k : Fin b, f (g k) = ∏ r : Fin b, f r := by
    intro g hg
    have himg : Finset.univ.image g = Finset.univ := (Finset.mem_filter.mp hg).2
    have hfilt : Finset.univ.filter (fun T : Finset (Fin b) => Finset.univ.image g ⊆ T) =
        {Finset.univ} := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, himg, Finset.mem_singleton,
        Finset.univ_subset_iff]
    rw [hfilt, Finset.sum_singleton, Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero,
      one_mul]
    have hsurj : Function.Surjective g := fun y => by
      have hy : y ∈ Finset.univ.image g := himg.symm ▸ Finset.mem_univ y
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hy
      exact ⟨k, hk⟩
    have hbij_g : Function.Bijective g := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
    exact (Equiv.ofBijective g hbij_g).prod_comp f
  rw [Finset.sum_congr rfl hbij_term, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard_bij :
      (Finset.univ.filter (fun g : Fin b → Fin b => Finset.univ.image g = Finset.univ)).card =
        b.factorial := by
    trans Fintype.card (Equiv.Perm (Fin b))
    · refine Finset.card_bij (fun (g : Fin b → Fin b) hg =>
          Equiv.ofBijective g ⟨Finite.injective_iff_surjective.mpr fun y => by
            have hy : y ∈ Finset.univ.image g :=
              (Finset.mem_filter.mp hg).2.symm ▸ Finset.mem_univ y
            obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hy; exact ⟨k, hk⟩,
          fun y => by
            have hy : y ∈ Finset.univ.image g :=
              (Finset.mem_filter.mp hg).2.symm ▸ Finset.mem_univ y
            obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hy; exact ⟨k, hk⟩⟩)
        ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro g₁ _ g₂ _ heq
        funext x
        exact congrArg (fun e : Equiv.Perm (Fin b) => e x) heq
      · intro e _
        refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · ext y
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun _ => trivial, fun _ => ⟨e.symm y, e.apply_symm_apply y⟩⟩
        · ext x; rfl
    · rw [Fintype.card_perm, Fintype.card_fin]
  rw [hcard_bij]

/-- Inclusion–exclusion coefficient extraction: if each `F i : Polynomial R` satisfies
`(F i).coeff 0 = 1` and `(F i).coeff 1 = Q i`, then the `a`-th coefficient of
`∑_{S ⊆ Fin a} (-1)^(a - |S|) ∏_{i ∈ S} F i` equals `∏_{i < a} Q i`. -/
private theorem coeff_inclusion_exclusion {R : Type*} [CommRing R] {a : ℕ}
    (Q : Fin a → R) (F : Fin a → Polynomial R)
    (h0 : ∀ i, (F i).coeff 0 = 1) (h1 : ∀ i, (F i).coeff 1 = Q i) :
    (∑ S : Finset (Fin a), (-1 : Polynomial R) ^ (a - S.card) * ∏ i ∈ S, F i).coeff a =
      ∏ i : Fin a, Q i := by
  classical
  have hprod : ∑ S : Finset (Fin a), (-1 : Polynomial R) ^ (a - S.card) * ∏ i ∈ S, F i =
      ∏ i : Fin a, (F i - 1) := by
    have hadd := Finset.prod_add (s := (Finset.univ : Finset (Fin a)))
      (f := F) (g := fun _ => (-1 : Polynomial R))
    have hsub : ∀ i : Fin a, F i - 1 = F i + (-1 : Polynomial R) := fun _ => sub_eq_add_neg _ _
    simp_rw [hsub]
    rw [hadd]
    refine (Finset.sum_congr (by ext S; simp) fun S _ => ?_).symm
    rw [Finset.prod_const, mul_comm]
    congr 2
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [hprod]
  have hdvd : ∀ i : Fin a, ∃ H : Polynomial R, F i - 1 = Polynomial.X * H ∧ H.coeff 0 = Q i := by
    intro i
    have h0' : (F i - 1).coeff 0 = 0 := by simp [h0 i]
    obtain ⟨H, hH⟩ := Polynomial.X_dvd_iff.mpr h0'
    refine ⟨H, hH, ?_⟩
    have h1' := congrArg (fun p : Polynomial R => p.coeff 1) hH
    rw [Polynomial.coeff_sub, h1 i, Polynomial.coeff_one, ite_eq_right one_ne_zero, sub_zero,
      Polynomial.coeff_X_mul] at h1'
    exact h1'.symm
  choose H hH hH0 using hdvd
  have hprod_eq : ∏ i : Fin a, (F i - 1) = Polynomial.X ^ a * ∏ i : Fin a, H i := by
    simp_rw [hH, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod_eq]
  have hcoeff := Polynomial.coeff_X_pow_mul (∏ i : Fin a, H i) a 0
  rw [zero_add, Polynomial.coeff_zero_prod] at hcoeff
  rw [hcoeff]
  exact Finset.prod_congr rfl fun i _ => hH0 i

end RyserAndInclusionExclusion

section RootOfUnityFactorization

/-- Over the splitting field of `cyclotomic (2 * b) K` for a characteristic-zero field `K` and
`1 ≤ b`, there exists a primitive `(2 * b)`-th root of unity `ξ` satisfying
`∏_{r < b} (1 - ξ^(2r) y) = 1 - y^b` and `∏_{r < b} (1 - ξ^(2r+1) y) = 1 + y^b` in any commutative
algebra over the splitting field. -/
private theorem exists_root_factorization {K : Type*} [Field K] [CharZero K] {b : ℕ} (hb : 1 ≤ b) :
    let Kbar := (Polynomial.cyclotomic (2 * b) K).SplittingField
    ∃ ξ : Kbar,
      IsIntegral K ξ ∧
      (∀ {A : Type*} [CommRing A] [Algebra Kbar A] (y : A),
        (∏ r : Fin b, (1 - algebraMap Kbar A (ξ ^ (2 * r.val)) * y)) =
          1 - y ^ b) ∧
      (∀ {A : Type*} [CommRing A] [Algebra Kbar A] (y : A),
        (∏ r : Fin b, (1 - algebraMap Kbar A (ξ ^ (2 * r.val + 1)) * y)) =
          1 + y ^ b) := by
  classical
  intro Kbar
  have : CharZero Kbar := (RingHom.charZero_iff (algebraMap K Kbar).injective).mp ‹CharZero K›
  have h2b : 0 < 2 * b := by omega
  have : NeZero ((2 * b : ℕ) : Kbar) := ⟨Nat.cast_ne_zero.mpr h2b.ne'⟩
  have hsplits : (Polynomial.cyclotomic (2 * b) Kbar).Splits := by
    rw [← Polynomial.map_cyclotomic (2 * b) (algebraMap K Kbar)]
    exact Polynomial.SplittingField.splits (Polynomial.cyclotomic (2 * b) K)
  have hdeg_pos : 0 < (Polynomial.cyclotomic (2 * b) Kbar).natDegree := by
    rw [Polynomial.natDegree_cyclotomic]
    exact Nat.totient_pos.mpr h2b
  have hdeg_ne : (Polynomial.cyclotomic (2 * b) Kbar).degree ≠ 0 :=
    (Polynomial.natDegree_pos_iff_degree_pos.mp hdeg_pos).ne'
  obtain ⟨ξ, hξ_eval⟩ := hsplits.exists_eval_eq_zero hdeg_ne
  have hξ : IsPrimitiveRoot ξ (2 * b) := (Polynomial.isRoot_cyclotomic_iff).mp hξ_eval
  have hint : IsIntegral K ξ := by
    refine ⟨Polynomial.X ^ (2 * b) - 1, Polynomial.monic_X_pow_sub_C 1 h2b.ne', ?_⟩
    simp [hξ.pow_eq_one]
  have hξ_b : ξ ^ b = -1 := by
    have hsq : (ξ ^ b) ^ 2 = 1 := by
      rw [← pow_mul, show b * 2 = 2 * b by ring, hξ.pow_eq_one]
    have hmul : (ξ ^ b - 1) * (ξ ^ b + 1) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exfalso
      exact hξ.pow_ne_one_of_pos_of_lt (by omega) (by omega) (sub_eq_zero.mp h1)
    · exact eq_neg_of_add_eq_zero_left h2
  have hζ : IsPrimitiveRoot (ξ ^ 2) b := by
    refine ⟨by rw [← pow_mul, hξ.pow_eq_one], fun l hl => ?_⟩
    rw [← pow_mul] at hl
    have hdvd := hξ.dvd_of_pow_eq_one (2 * l) hl
    exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp hdvd
  have hpoly_sub :
      (∏ r : Fin b, (1 - Polynomial.C (ξ ^ (2 * r.val)) * (Polynomial.X : Polynomial Kbar))) =
        1 - Polynomial.X ^ b := by
    have hζ_poly : IsPrimitiveRoot (Polynomial.C (ξ ^ 2) : Polynomial Kbar) b :=
      hζ.map_of_injective Polynomial.C_injective
    have hfact := hζ_poly.pow_sub_pow_eq_prod_sub_mul (1 : Polynomial Kbar) Polynomial.X
      (by omega)
    rw [one_pow] at hfact
    rw [hfact]
    refine Finset.prod_nbij (fun r : Fin b => Polynomial.C (ξ ^ (2 * r.val))) ?_ ?_ ?_ ?_
    · intro r _
      rw [Polynomial.mem_nthRootsFinset (by omega)]
      rw [← map_pow, ← pow_mul]
      have hmul : 2 * r.val * b = (2 * b) * r.val := by ring
      rw [hmul, pow_mul, hξ.pow_eq_one, one_pow, map_one]
    · intro r₁ _ r₂ _ heq
      have h1 := Polynomial.C_injective heq
      simp_rw [pow_mul] at h1
      exact Fin.ext (hζ.injOn_pow (by simp [r₁.isLt]) (by simp [r₂.isLt]) h1)
    · intro μ hμ
      have hsub : Finset.univ.image (fun r : Fin b => Polynomial.C (ξ ^ (2 * r.val))) ⊆
          Polynomial.nthRootsFinset b (1 : Polynomial Kbar) := by
        intro z hz
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hz
        rw [Polynomial.mem_nthRootsFinset (by omega), ← map_pow, ← pow_mul]
        have hmul : 2 * r.val * b = (2 * b) * r.val := by ring
        rw [hmul, pow_mul, hξ.pow_eq_one, one_pow, map_one]
      have hcard_eq :
          (Finset.univ.image (fun r : Fin b => Polynomial.C (ξ ^ (2 * r.val)))).card =
            (Polynomial.nthRootsFinset b (1 : Polynomial Kbar)).card := by
        rw [Finset.card_image_of_injective _ (fun r₁ r₂ heq => by
          have h1 := Polynomial.C_injective heq
          simp_rw [pow_mul] at h1
          exact Fin.ext (hζ.injOn_pow (by simp [r₁.isLt]) (by simp [r₂.isLt]) h1)),
          Finset.card_univ, Fintype.card_fin, hζ_poly.card_nthRootsFinset]
      have heq_set := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
      rw [← heq_set] at hμ
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hμ
      exact ⟨r, Finset.mem_univ r, rfl⟩
    · intro r _; rfl
  refine ⟨ξ, hint, ?_, ?_⟩
  · intro A _ _ y
    have h := congrArg (Polynomial.aeval y) hpoly_sub
    simpa [map_prod, map_sub, map_one, map_mul, map_pow] using h
  · intro A _ _ y
    have h := congrArg (Polynomial.aeval (algebraMap Kbar A ξ * y)) hpoly_sub
    have hrhs : 1 - (algebraMap Kbar A ξ * y) ^ b = 1 + y ^ b := by
      rw [mul_pow, ← map_pow, hξ_b, map_neg, map_one, neg_one_mul, sub_neg_eq_add]
    rw [map_sub, map_one, map_pow, Polynomial.aeval_X, hrhs] at h
    rw [← h, map_prod]
    refine Finset.prod_congr rfl fun r _ => ?_
    simp only [map_sub, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [pow_succ, map_mul, mul_assoc]

end RootOfUnityFactorization

section LagrangeAndDegreeHelpers

/-- Coefficient extraction distributes over finite sums of univariate polynomials. -/
private theorem poly_coeff_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-- Bound the `t`-degree of every coefficient of a product of polynomials in `A[t][u]`. -/
private theorem coeff_natDegree_prod_le {A : Type*} [CommRing A] {ι : Type*}
    (s : Finset ι) (g : ι → Polynomial (Polynomial A)) (d : ι → ℕ)
    (hg : ∀ i ∈ s, ∀ k, ((g i).coeff k).natDegree ≤ d i) :
    ∀ k, ((∏ i ∈ s, g i).coeff k).natDegree ≤ ∑ i ∈ s, d i := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro k
    simp only [Finset.prod_empty, Finset.sum_empty]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [Polynomial.coeff_one, hk]
  | @insert i s hi ih =>
    intro k
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Polynomial.coeff_mul]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun x _ => ?_⟩
    exact (Polynomial.natDegree_mul_le).trans
      (Nat.add_le_add (hg i (Finset.mem_insert_self i s) x.1)
        (ih (fun j hj => hg j (Finset.mem_insert_of_mem hj)) x.2))

/-- Coefficient-wise Lagrange interpolation over a characteristic-zero field `K` lifted to
`Polynomial (MvPolynomial (Fin N) K)`: for `f` of `natDegree ≤ D`, `f.coeff k` is a `K`-linear
combination of the evaluations `f.eval (MvPolynomial.C (j : K))` for `j : Fin (D + 1)`. -/
private theorem mvPoly_coeff_eq_lagrange_sum {K : Type*} [Field K] [CharZero K] {N : ℕ}
    (D : ℕ) (f : Polynomial (MvPolynomial (Fin N) K)) (hdeg : f.natDegree ≤ D) (k : ℕ) :
    f.coeff k =
      ∑ j : Fin (D + 1),
        MvPolynomial.C ((Lagrange.basis Finset.univ (fun r : Fin (D + 1) => (r.val : K)) j).coeff k)
          * f.eval (MvPolynomial.C (j.val : K)) := by
  classical
  let pts : Fin (D + 1) → K := fun r => (r.val : K)
  have hinj : Set.InjOn pts (Finset.univ : Finset (Fin (D + 1))) := by
    intro a _ b _ h
    exact Fin.ext (Nat.cast_injective h)
  ext μ
  let pμ : Polynomial K :=
    ∑ r ∈ Finset.range (D + 1), Polynomial.C ((f.coeff r).coeff μ) * Polynomial.X ^ r
  have hpμ_coeff : ∀ r, pμ.coeff r = (f.coeff r).coeff μ := by
    intro r
    rw [poly_coeff_sum]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hr : r < D + 1
    · rw [Finset.sum_eq_single r]
      · simp
      · intro s _ hsr; simp [hsr.symm]
      · intro h; exact absurd (Finset.mem_range.mpr hr) h
    · rw [Finset.sum_eq_zero]
      · exact (congrArg (fun q : MvPolynomial (Fin N) K => q.coeff μ)
          (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < r))).symm.trans
          (by simp)
      · intro s hs
        have hlt : s < D + 1 := Finset.mem_range.mp hs
        rw [ite_eq_right (by omega)]
  have hpμ_deg : pμ.degree < ((Finset.univ : Finset (Fin (D + 1))).card : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    have hnd : pμ.natDegree ≤ D := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun r hr => ?_⟩
      have h1 := (Polynomial.natDegree_mul_le).trans
        (Nat.add_le_add (le_of_eq (Polynomial.natDegree_C ((f.coeff r).coeff μ)))
          (Polynomial.natDegree_X_pow_le r))
      have hr' := Finset.mem_range.mp hr
      dsimp only [Function.comp_apply]
      omega
    exact (Polynomial.degree_le_natDegree).trans_lt
      (by exact_mod_cast (by omega : pμ.natDegree < D + 1))
  have hpμ_eval : ∀ j : Fin (D + 1),
      pμ.eval (j.val : K) = (f.eval (MvPolynomial.C (j.val : K))).coeff μ := by
    intro j
    have hev : pμ.eval (j.val : K) = Polynomial.evalRingHom (j.val : K) pμ := rfl
    rw [hev, map_sum]
    have hfeval : f.eval (MvPolynomial.C (j.val : K)) =
        ∑ r ∈ Finset.range (D + 1), f.coeff r * MvPolynomial.C ((j.val : K) ^ r) := by
      rw [Polynomial.eval_eq_sum_range' (by omega : f.natDegree < D + 1)]
      refine Finset.sum_congr rfl fun r _ => by rw [map_pow]
    rw [hfeval, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, mul_comm (f.coeff r), MvPolynomial.coeff_C_mul, mul_comm]
  have hinterp := Lagrange.eq_interpolate (f := pμ) hinj hpμ_deg
  have hk_eq := congrArg (fun q : Polynomial K => q.coeff k) hinterp
  rw [hpμ_coeff k, Lagrange.interpolate_apply, poly_coeff_sum] at hk_eq
  rw [hk_eq, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_C_mul, hpμ_eval j, MvPolynomial.coeff_C_mul, mul_comm]

/-- Evaluate a polynomial in `A[t][u]` at `u = C α` and `t = C β`. -/
private noncomputable def evalUT {K : Type*} [CommRing K] {N : ℕ} (α β : K) :
    Polynomial (Polynomial (MvPolynomial (Fin N) K)) →+* MvPolynomial (Fin N) K :=
  (Polynomial.evalRingHom (MvPolynomial.C β)).comp
    (Polynomial.evalRingHom (Polynomial.C (MvPolynomial.C α)))

/-- Elementary bivariate factor `1 - t^e * L * u ∈ A[t][u]`. -/
private noncomputable def factorUT {A : Type*} [CommRing A] (e : ℕ) (L : A) :
    Polynomial (Polynomial A) :=
  1 - Polynomial.C (Polynomial.X ^ e * Polynomial.C L) * Polynomial.X

private theorem factorUT_natDegree_le {A : Type*} [CommRing A] (e : ℕ) (L : A) :
    (factorUT e L).natDegree ≤ 1 := by
  unfold factorUT
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  exact (Polynomial.natDegree_mul_le).trans
    (by rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_le)

private theorem factorUT_coeff_natDegree_le {A : Type*} [CommRing A] (e : ℕ) (L : A) (k : ℕ) :
    ((factorUT e L).coeff k).natDegree ≤ e := by
  unfold factorUT
  by_cases hk0 : k = 0
  · subst hk0; simp
  · by_cases hk1 : k = 1
    · subst hk1
      simp only [Polynomial.coeff_sub, Polynomial.coeff_one, one_ne_zero, ↓reduceIte,
        zero_sub, Polynomial.coeff_C_mul_X, Polynomial.natDegree_neg]
      exact (Polynomial.natDegree_mul_le).trans (by
        rw [Polynomial.natDegree_C, add_zero]
        exact Polynomial.natDegree_X_pow_le e)
    · have hzero : (1 - Polynomial.C (Polynomial.X ^ e * Polynomial.C L) *
          Polynomial.X).coeff k = 0 := by
        rw [Polynomial.coeff_sub, Polynomial.coeff_one, ite_eq_right hk0, zero_sub,
          Polynomial.coeff_C_mul, Polynomial.coeff_X, ite_eq_right (Ne.symm hk1),
          mul_zero, neg_zero]
      rw [hzero]; simp

private theorem evalUT_factorUT {K : Type*} [CommRing K] {N : ℕ} (α β : K) (e : ℕ)
    (L : MvPolynomial (Fin N) K) :
    evalUT α β (factorUT e L) = 1 - MvPolynomial.C (β ^ e * α) * L := by
  unfold factorUT evalUT
  simp only [RingHom.comp_apply, map_sub, map_one, map_mul, Polynomial.coe_evalRingHom,
    Polynomial.eval_C, Polynomial.eval_X, map_pow]
  ring

end LagrangeAndDegreeHelpers

section Depth4To3

/-- **Depth-4 to depth-3 reduction over characteristic zero**: given `b ≥ 1` and affine linear forms
`ℓ i j r` (`totalDegree ≤ 1`), there is a depth-3 (`IsSigmaPiSigma 1`) formula over `K` computing
`∏_{i < a} ∑_{j < m i} ∏_{r < b} ℓ i j r` of size at most
`1 + 2 ^ a * (2 * b) * (b * M * 2 ^ b + 1) ^ 3 * (N + 3)`, where `M = ∑ i, m i`. -/
theorem exists_depth3_of_product_of_sigmaPi {K : Type*} [Field K] [CharZero K] {N a b : ℕ}
    (hb : 1 ≤ b) (m : Fin a → ℕ)
    (ℓ : ∀ i : Fin a, Fin (m i) → Fin b → MvPolynomial (Fin N) K)
    (hdeg : ∀ i j r, (ℓ i j r).totalDegree ≤ 1) :
    ∃ F : SPFormula K N,
      IsSigmaPiSigma 1 F ∧
      F.polynomial = ∏ i : Fin a, ∑ j : Fin (m i), ∏ r : Fin b, ℓ i j r ∧
      F.nodeCount ≤
        1 + 2 ^ a * (2 * b) * (b * (∑ i : Fin a, m i) * 2 ^ b + 1) ^ 3 * (N + 3) := by
  classical
  let A := MvPolynomial (Fin N) K
  let Kbar := (Polynomial.cyclotomic (2 * b) K).SplittingField
  let Abar := MvPolynomial (Fin N) Kbar
  let M : ℕ := ∑ i : Fin a, m i
  let U : ℕ := b * M * 2 ^ b + 1
  obtain ⟨ξ, hξ_int, hfact_sub, hfact_add⟩ := exists_root_factorization (K := K) hb
  let Pmin : Polynomial K := minpoly K ξ
  have hPmin_monic : Pmin.Monic := minpoly.monic hξ_int
  have hPmin_pos : 0 < Pmin.natDegree := minpoly.natDegree_pos hξ_int
  let γ : ℕ → K := fun k => ((Polynomial.X ^ k : Polynomial K) %ₘ Pmin).coeff 0
  let Q : Fin a → A := fun i => ∑ j : Fin (m i), ∏ r : Fin b, ℓ i j r
  let Llin : ∀ i : Fin a, Fin (m i) → Finset (Fin b) → A :=
    fun i j T => ∑ r ∈ T, ℓ i j r
  have hLlin_deg : ∀ i j T, (Llin i j T).totalDegree ≤ 1 := by
    intro i j T
    refine (MvPolynomial.totalDegree_finsetSum T _).trans ?_
    rw [Finset.sup_le_iff]
    intro r _; exact hdeg i j r
  have hQ_ryser : ∀ i : Fin a,
      MvPolynomial.C (b.factorial : K) * Q i =
        ∑ j : Fin (m i), ∑ T : Finset (Fin b),
          MvPolynomial.C ((-1 : K) ^ (b - T.card)) * (Llin i j T) ^ b := by
    intro i
    simp only [Q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := ryser_prod_eq_sum_pow b (fun r => ℓ i j r)
    simpa [Llin] using h
  let Fpoly : Fin a → Polynomial A := fun i =>
    ∏ j : Fin (m i), ∏ T : Finset (Fin b),
      (1 + Polynomial.C (MvPolynomial.C ((-1 : K) ^ (b - T.card)) * (Llin i j T) ^ b) *
        Polynomial.X)
  have hF0 : ∀ i, (Fpoly i).coeff 0 = 1 := by
    intro i
    simp only [Fpoly, Polynomial.coeff_zero_prod, Polynomial.coeff_add, Polynomial.coeff_one,
      ↓reduceIte, Polynomial.coeff_C_mul_X, zero_ne_one, add_zero, Finset.prod_const_one]
  have hF1 : ∀ i, (Fpoly i).coeff 1 = MvPolynomial.C (b.factorial : K) * Q i := by
    intro i
    rw [hQ_ryser i]
    have hcoeff1_prod : ∀ {ι : Type} (s : Finset ι) (g : ι → A),
        (∏ x ∈ s, (1 + Polynomial.C (g x) * (Polynomial.X : Polynomial A))).coeff 1 =
          ∑ x ∈ s, g x := by
      intro ι s g
      induction s using Finset.induction with
      | empty => simp [Polynomial.coeff_one]
      | @insert x s hx ih =>
        rw [Finset.prod_insert hx, Finset.sum_insert hx]
        have h0s : (∏ y ∈ s, (1 + Polynomial.C (g y) * (Polynomial.X : Polynomial A))).coeff 0 =
            1 := by
          simp [Polynomial.coeff_zero_prod]
        rw [add_mul, one_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_mul, ih, h0s, mul_one, add_comm]
    have hFpoly_eq : Fpoly i =
        ∏ p ∈ (Finset.univ : Finset (Fin (m i))) ×ˢ (Finset.univ : Finset (Finset (Fin b))),
          (1 + Polynomial.C (MvPolynomial.C ((-1 : K) ^ (b - p.2.card)) * (Llin i p.1 p.2) ^ b) *
            Polynomial.X) := by
      rw [Finset.prod_product]
    rw [hFpoly_eq, hcoeff1_prod
      ((Finset.univ : Finset (Fin (m i))) ×ˢ (Finset.univ : Finset (Finset (Fin b))))
      (fun p => MvPolynomial.C ((-1 : K) ^ (b - p.2.card)) * (Llin i p.1 p.2) ^ b),
      Finset.sum_product]
  have hIE : (∑ S : Finset (Fin a),
        MvPolynomial.C ((-1 : K) ^ (a - S.card)) * (∏ i ∈ S, Fpoly i).coeff a) =
      MvPolynomial.C ((b.factorial : K) ^ a) * ∏ i : Fin a, Q i := by
    have h := coeff_inclusion_exclusion (fun i => MvPolynomial.C (b.factorial : K) * Q i)
      Fpoly hF0 hF1
    rw [poly_coeff_sum] at h
    have hprod_rhs : ∏ i : Fin a, (MvPolynomial.C (b.factorial : K) * Q i) =
        MvPolynomial.C ((b.factorial : K) ^ a) * ∏ i : Fin a, Q i := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_pow]
    rw [hprod_rhs] at h
    rw [← h]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hpow : (-1 : Polynomial A) ^ (a - S.card) =
        Polynomial.C (MvPolynomial.C ((-1 : K) ^ (a - S.card))) := by
      simp [map_pow]
    rw [hpow, Polynomial.coeff_C_mul]
  have hsubset : ∀ S : Finset (Fin a),
      ∃ (kS : ℕ) (wS : Fin kS → K) (GS : Fin kS → SPFormula K N),
        kS ≤ (2 * b * U) * U ∧
        (∀ q, IsPiSigma 0 (GS q)) ∧
        (∀ q, (GS q).nodeCount ≤ U * (N + 3)) ∧
        ∑ q : Fin kS, MvPolynomial.C (wS q) * (GS q).polynomial = (∏ i ∈ S, Fpoly i).coeff a := by
    intro S
    let ιS := Σ i : S, Fin (m i.1) × Finset (Fin b)
    let cardS : ℕ := Fintype.card ιS
    have hcardS_le : cardS ≤ M * 2 ^ b := by
      have h1 : cardS = ∑ i : S, m i.1 * 2 ^ b := by
        simp only [cardS, ιS, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_finset]
      rw [h1, ← Finset.sum_mul, Finset.sum_coe_sort S m]
      exact Nat.mul_le_mul_right _ (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
    let Du : ℕ := b * cardS
    let Dt : ℕ := 2 * b * Du
    have hDu_le : Du + 1 ≤ U := by
      have : b * cardS ≤ b * (M * 2 ^ b) := Nat.mul_le_mul_left b hcardS_le
      dsimp only [Du, U]; nlinarith
    have hDt_le : Dt + 1 ≤ 2 * b * U := by
      dsimp only [Dt]; nlinarith
    let expFn : ιS → Fin b → ℕ := fun q r =>
      if Even (b - q.2.2.card) then 2 * r.val + 1 else 2 * r.val
    have hexp_le : ∀ q r, expFn q r ≤ 2 * b := by
      intro q r; dsimp only [expFn]; split_ifs <;> omega
    let facS : ιS × Fin b → Polynomial (Polynomial A) := fun p =>
      factorUT (expFn p.1 p.2) (Llin p.1.1.1 p.1.2.1 p.1.2.2)
    let HS : Polynomial (Polynomial A) :=
      ∏ q : ιS, ∏ r : Fin b, facS (q, r)
    have hHS_eq_prod :
        HS = ∏ p ∈ (Finset.univ : Finset ιS) ×ˢ (Finset.univ : Finset (Fin b)), facS p := by
      dsimp only [HS]
      rw [Finset.prod_product]
    have hHS_u_deg : HS.natDegree ≤ Du := by
      rw [hHS_eq_prod]
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ 1 fun p _ =>
        factorUT_natDegree_le (expFn p.1 p.2) _).trans ?_
      simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      dsimp only [Du, cardS]
      rw [mul_comm]
    let CS : Polynomial A := HS.coeff (a * b)
    have hCS_t_deg : CS.natDegree ≤ Dt := by
      have h2 := coeff_natDegree_prod_le
        ((Finset.univ : Finset ιS) ×ˢ (Finset.univ : Finset (Fin b)))
        facS (fun _ => 2 * b)
        (fun p _ k => (factorUT_coeff_natDegree_le (expFn p.1 p.2) _ k).trans (hexp_le p.1 p.2))
        (a * b)
      rw [← hHS_eq_prod] at h2
      refine h2.trans ?_
      simp only [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      dsimp only [Dt, Du, cardS]
      nlinarith
    let RS : A := (∏ i ∈ S, Fpoly i).coeff a
    let evalTxi : Polynomial A →+* Abar :=
      Polynomial.eval₂RingHom (MvPolynomial.map (algebraMap K Kbar)) (MvPolynomial.C ξ)
    have heval_CS : evalTxi CS = RS.map (algebraMap K Kbar) := by
      have hmap_coeff : evalTxi CS = (HS.map evalTxi).coeff (a * b) :=
        (Polynomial.coeff_map evalTxi (a * b)).symm
      rw [hmap_coeff]
      have hHS_map : HS.map evalTxi =
          Polynomial.expand Abar b
            ((∏ i ∈ S, Fpoly i).map (MvPolynomial.map (algebraMap K Kbar))) := by
        have hmap_prod : HS.map evalTxi =
            ∏ q : ιS, ∏ r : Fin b,
              (1 - Polynomial.C (MvPolynomial.C (ξ ^ (expFn q r)) *
                (Llin q.1.1 q.2.1 q.2.2).map (algebraMap K Kbar)) * Polynomial.X) := by
          simp only [HS, facS, factorUT, Polynomial.map_prod, Polynomial.map_sub,
            Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
          refine Finset.prod_congr rfl fun q _ => Finset.prod_congr rfl fun r _ => ?_
          congr 2
          simp only [evalTxi, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul,
            Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_pow]
        rw [hmap_prod]
        have halg_poly : ∀ c : (Polynomial.cyclotomic (2 * b) K).SplittingField,
            algebraMap (Polynomial.cyclotomic (2 * b) K).SplittingField (Polynomial Abar) c =
              Polynomial.C (MvPolynomial.C c) := fun c => by
          rw [IsScalarTower.algebraMap_apply Kbar Abar (Polynomial Abar),
            MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq]
        have hinner : ∀ q : ιS,
            (∏ r : Fin b,
              (1 - Polynomial.C (MvPolynomial.C (ξ ^ (expFn q r)) *
                (Llin q.1.1 q.2.1 q.2.2).map (algebraMap K Kbar)) * Polynomial.X)) =
            1 + Polynomial.C (MvPolynomial.C (algebraMap K Kbar ((-1 : K) ^ (b - q.2.2.card))) *
              (Llin q.1.1 q.2.1 q.2.2).map (algebraMap K Kbar) ^ b) * Polynomial.X ^ b := by
          intro q
          let y : Polynomial Abar :=
            Polynomial.C ((Llin q.1.1 q.2.1 q.2.2).map (algebraMap K Kbar)) * Polynomial.X
          have hy_pow : y ^ b =
              Polynomial.C ((Llin q.1.1 q.2.1 q.2.2).map (algebraMap K Kbar) ^ b) *
                Polynomial.X ^ b := by
            simp only [y, mul_pow, map_pow]
          dsimp only [expFn]
          split_ifs with hev
          · have hsign : (-1 : K) ^ (b - q.2.2.card) = 1 := hev.neg_one_pow
            rw [hsign, map_one, map_one, one_mul]
            have h1 := hfact_add (A := Polynomial Abar) y
            rw [hy_pow] at h1
            rw [← h1]
            refine Finset.prod_congr rfl fun r _ => ?_
            simp only [y]
            rw [halg_poly, ← mul_assoc, ← map_mul]
          · have hodd : Odd (b - q.2.2.card) := Nat.not_even_iff_odd.mp hev
            have hsign : (-1 : K) ^ (b - q.2.2.card) = -1 := hodd.neg_one_pow
            have hrhs :
                1 + Polynomial.C (MvPolynomial.C (algebraMap K Kbar ((-1 : K) ^ (b - q.2.2.card))) *
                  (Llin q.1.1 q.2.1 q.2.2).map (algebraMap K Kbar) ^ b) * Polynomial.X ^ b =
                1 - Polynomial.C ((Llin q.1.1 q.2.1 q.2.2).map (algebraMap K Kbar) ^ b) *
                  Polynomial.X ^ b := by
              rw [hsign, map_neg, map_one, map_neg, map_one, neg_one_mul, map_neg]
              ring
            rw [hrhs]
            have h1 := hfact_sub (A := Polynomial Abar) y
            rw [hy_pow] at h1
            rw [← h1]
            refine Finset.prod_congr rfl fun r _ => ?_
            simp only [y]
            rw [halg_poly, ← mul_assoc, ← map_mul]
        simp_rw [hinner]
        rw [Polynomial.map_prod, map_prod]
        have hreidx :
            ∏ q : ιS,
              (1 + Polynomial.C (MvPolynomial.C (algebraMap K Kbar ((-1 : K) ^ (b - q.2.2.card))) *
                (Llin q.1.1 q.2.1 q.2.2).map (algebraMap K Kbar) ^ b) * Polynomial.X ^ b) =
            ∏ i ∈ S, ∏ j : Fin (m i), ∏ T : Finset (Fin b),
              (1 + Polynomial.C (MvPolynomial.C (algebraMap K Kbar ((-1 : K) ^ (b - T.card))) *
                (Llin i j T).map (algebraMap K Kbar) ^ b) * Polynomial.X ^ b) := by
          rw [Fintype.prod_sigma]
          trans ∏ i : S, ∏ j : Fin (m i.1), ∏ T : Finset (Fin b),
              (1 + Polynomial.C (MvPolynomial.C (algebraMap K Kbar ((-1 : K) ^ (b - T.card))) *
                (Llin i.1 j T).map (algebraMap K Kbar) ^ b) * Polynomial.X ^ b)
          · refine Finset.prod_congr rfl fun i _ => Fintype.prod_prod_type _
          · exact Finset.prod_coe_sort S fun i => ∏ j : Fin (m i), ∏ T : Finset (Fin b),
              (1 + Polynomial.C (MvPolynomial.C (algebraMap K Kbar ((-1 : K) ^ (b - T.card))) *
                (Llin i j T).map (algebraMap K Kbar) ^ b) * Polynomial.X ^ b)
        rw [hreidx]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [Fpoly, Polynomial.map_prod, map_prod]
        refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun T _ => ?_
        conv_rhs =>
          rw [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
            Polynomial.map_X, map_add, map_one, map_mul, Polynomial.expand_C, Polynomial.expand_X,
            map_mul, MvPolynomial.map_C, map_pow (MvPolynomial.map (algebraMap K Kbar))]
      rw [hHS_map, Polynomial.coeff_expand_mul (by omega : 0 < b), Polynomial.coeff_map]
    have hRS_proj : RS = ∑ k ∈ Finset.range (Dt + 1), MvPolynomial.C (γ k) * CS.coeff k := by
      ext μ
      let pμ : Polynomial K :=
        ∑ k ∈ Finset.range (Dt + 1), Polynomial.C ((CS.coeff k).coeff μ) * Polynomial.X ^ k
      have haeval_pμ : Polynomial.aeval ξ pμ = algebraMap K Kbar (RS.coeff μ) := by
        have h1 : (evalTxi CS).coeff μ = algebraMap K Kbar (RS.coeff μ) := by
          rw [heval_CS, MvPolynomial.coeff_map]
        rw [← h1]
        have hCS_sum : CS = ∑ k ∈ Finset.range (Dt + 1),
            Polynomial.C (CS.coeff k) * Polynomial.X ^ k := by
          conv_lhs => rw [Polynomial.as_sum_range' CS (Dt + 1) (by omega : CS.natDegree < Dt + 1)]
          refine Finset.sum_congr rfl fun k _ => Polynomial.C_mul_X_pow_eq_monomial.symm
        conv_rhs => rw [hCS_sum]
        rw [map_sum, map_sum, MvPolynomial.coeff_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [evalTxi, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
          Polynomial.eval₂_X, Polynomial.aeval_C, Polynomial.aeval_X]
        rw [mul_comm (MvPolynomial.map _ _), ← map_pow, MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_map]
        exact mul_comm _ _
      have hroot : Polynomial.aeval ξ (pμ - Polynomial.C (RS.coeff μ)) = 0 := by
        rw [map_sub, haeval_pμ, Polynomial.aeval_C]
        exact sub_self _
      have hdvd : Pmin ∣ pμ - Polynomial.C (RS.coeff μ) := minpoly.dvd K ξ hroot
      have hmod0 : (pμ - Polynomial.C (RS.coeff μ)) %ₘ Pmin = 0 :=
        (Polynomial.modByMonic_eq_zero_iff_dvd hPmin_monic).mpr hdvd
      have hmod_eq : pμ %ₘ Pmin = Polynomial.C (RS.coeff μ) := by
        have hlin : (pμ - Polynomial.C (RS.coeff μ)) %ₘ Pmin =
            pμ %ₘ Pmin - (Polynomial.C (RS.coeff μ)) %ₘ Pmin := by
          simpa using map_sub (Polynomial.modByMonicHom Pmin) pμ (Polynomial.C (RS.coeff μ))
        rw [hlin, sub_eq_zero] at hmod0
        rw [hmod0]
        refine Polynomial.modByMonic_eq_self_iff hPmin_monic |>.mpr ?_
        exact (Polynomial.degree_C_le).trans_lt
          (Polynomial.natDegree_pos_iff_degree_pos.mp hPmin_pos)
      have hcoeff0 := congrArg (fun q : Polynomial K => q.coeff 0) hmod_eq
      rw [Polynomial.coeff_C_zero] at hcoeff0
      rw [← hcoeff0, MvPolynomial.coeff_sum]
      have hmod_sum : pμ %ₘ Pmin = ∑ k ∈ Finset.range (Dt + 1),
          (CS.coeff k).coeff μ • ((Polynomial.X ^ k : Polynomial K) %ₘ Pmin) := by
        change Polynomial.modByMonicHom Pmin pμ = _
        simp only [pμ, map_sum, ← Polynomial.smul_eq_C_mul, map_smul]
        rfl
      rw [hmod_sum, poly_coeff_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, mul_comm]
    let lamT : Fin (Dt + 1) → ℕ → K := fun β k =>
      (Lagrange.basis Finset.univ (fun r : Fin (Dt + 1) => (r.val : K)) β).coeff k
    let lamU : Fin (Du + 1) → K := fun α =>
      (Lagrange.basis Finset.univ (fun r : Fin (Du + 1) => (r.val : K)) α).coeff (a * b)
    have hRS_2D : RS = ∑ β : Fin (Dt + 1), ∑ α : Fin (Du + 1),
        MvPolynomial.C ((∑ k ∈ Finset.range (Dt + 1), γ k * lamT β k) * lamU α) *
          evalUT (α.val : K) (β.val : K) HS := by
      rw [hRS_proj]
      have hCS_interp : ∀ k, CS.coeff k = ∑ β : Fin (Dt + 1),
          MvPolynomial.C (lamT β k) * CS.eval (MvPolynomial.C (β.val : K)) :=
        fun k => mvPoly_coeff_eq_lagrange_sum Dt CS hCS_t_deg k
      simp_rw [hCS_interp, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      have hCS_eval : CS.eval (MvPolynomial.C (β.val : K)) =
          (HS.map (Polynomial.evalRingHom (MvPolynomial.C (β.val : K)))).coeff (a * b) :=
        (Polynomial.coeff_map (Polynomial.evalRingHom (MvPolynomial.C (β.val : K))) (a * b)).symm
      have hHS_β_deg :
          (HS.map (Polynomial.evalRingHom (MvPolynomial.C (β.val : K)))).natDegree ≤ Du :=
        Polynomial.natDegree_map_le.trans hHS_u_deg
      have hHS_β_interp :=
        mvPoly_coeff_eq_lagrange_sum Du
          (HS.map (Polynomial.evalRingHom (MvPolynomial.C (β.val : K)))) hHS_β_deg (a * b)
      have heval_eq : ∀ α : Fin (Du + 1),
          (HS.map (Polynomial.evalRingHom (MvPolynomial.C (β.val : K)))).eval
            (MvPolynomial.C (α.val : K)) = evalUT (α.val : K) (β.val : K) HS := by
        intro α
        rw [Polynomial.eval_map, evalUT, RingHom.comp_apply, Polynomial.coe_evalRingHom,
          Polynomial.coe_evalRingHom]
        have hhom : ∀ p : Polynomial (Polynomial A),
            Polynomial.eval (MvPolynomial.C (β.val : K))
              (Polynomial.eval (Polynomial.C (MvPolynomial.C (α.val : K))) p) =
            Polynomial.eval₂ (Polynomial.evalRingHom (MvPolynomial.C (β.val : K)))
              (MvPolynomial.C (α.val : K)) p := by
          intro p
          induction p using Polynomial.induction_on' with
          | add p q ihp ihq =>
            rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval₂_add, ihp, ihq]
          | monomial n c =>
            simp [Polynomial.eval_monomial, Polynomial.eval₂_monomial]
        exact (hhom HS).symm
      simp_rw [heval_eq] at hHS_β_interp
      rw [hCS_eval, hHS_β_interp]
      trans (∑ k ∈ Finset.range (Dt + 1), MvPolynomial.C (γ k * lamT β k)) *
          (∑ α : Fin (Du + 1), MvPolynomial.C (lamU α) * evalUT (α.val : K) (β.val : K) HS)
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by rw [← mul_assoc, map_mul]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => by rw [← mul_assoc, ← map_sum, ← map_mul]
    have heval_formula : ∀ (α : Fin (Du + 1)) (β : Fin (Dt + 1)),
        ∃ G : SPFormula K N,
          IsPiSigma 0 G ∧
          G.polynomial = evalUT (α.val : K) (β.val : K) HS ∧
          G.nodeCount ≤ U * (N + 3) := by
      intro α β
      by_cases hDu0 : Du = 0
      · have hcard0 : cardS = 0 := by
          have : b * cardS = 0 := hDu0
          rcases mul_eq_zero.mp this with h | h
          · omega
          · exact h
        have : IsEmpty ιS := Fintype.card_eq_zero_iff.mp hcard0
        have hHS1 : HS = 1 := by simp [HS]
        let G1 : SPFormula K N := SPFormula.mul (fun _ : Fin 1 =>
          SPFormula.add (fun _ : Fin 1 => (1 : K)) (fun _ => SPFormula.const 1))
        refine ⟨G1, ⟨le_rfl, fun _ _ => trivial⟩, ?_, ?_⟩
        · simp [G1, hHS1, evalUT]
        · have hnc : G1.nodeCount = 3 := by
            simp [G1, SPFormula.mul, SPFormula.add, SPFormula.const, Formula.nodeCount_gate,
              SigmaPiOp.arity]
          rw [hnc]
          have hU1 : 1 ≤ U := Nat.succ_le_succ (Nat.zero_le _)
          calc 3 ≤ 1 * (N + 3) := by omega
            _ ≤ U * (N + 3) := Nat.mul_le_mul_right _ hU1
      · let eDu : Fin Du ≃ ιS × Fin b :=
          (Fintype.equivFinOfCardEq (by simp [Du, cardS, mul_comm])).symm
        let fac : Fin Du → A := fun idx =>
          let p := eDu idx
          1 - MvPolynomial.C ((β.val : K) ^ (expFn p.1 p.2) * (α.val : K)) *
            Llin p.1.1.1 p.1.2.1 p.1.2.2
        have hfac_deg : ∀ idx : Fin Du, (fac idx).totalDegree ≤ 1 := by
          intro idx
          dsimp only [fac]
          refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
          exact (MvPolynomial.totalDegree_mul _ _).trans (by
            rw [MvPolynomial.totalDegree_C, zero_add]
            exact hLlin_deg _ _ _)
        let G : SPFormula K N := SPFormula.mul fun idx => affineSigmaFormula (fac idx)
        refine ⟨G, ⟨Nat.pos_of_ne_zero hDu0,
          fun idx => (affineSigmaFormula_spec _ (hfac_deg idx)).1⟩, ?_, ?_⟩
        · rw [SPFormula.polynomial_mul]
          simp_rw [(affineSigmaFormula_spec _ (hfac_deg _)).2.1]
          have h1 : ∏ idx : Fin Du, fac idx =
              ∏ p : ιS × Fin b,
                (1 - MvPolynomial.C ((β.val : K) ^ (expFn p.1 p.2) * (α.val : K)) *
                  Llin p.1.1.1 p.1.2.1 p.1.2.2) :=
            eDu.prod_comp (fun p : ιS × Fin b =>
              1 - MvPolynomial.C ((β.val : K) ^ (expFn p.1 p.2) * (α.val : K)) *
                Llin p.1.1.1 p.1.2.1 p.1.2.2)
          rw [h1, Fintype.prod_prod_type]
          simp only [HS, facS, map_prod]
          refine Finset.prod_congr rfl fun q _ => Finset.prod_congr rfl fun r _ =>
            (evalUT_factorUT (α.val : K) (β.val : K) (expFn q r) _).symm
        · simp only [G, SPFormula.mul, Formula.nodeCount_gate, SigmaPiOp.arity]
          have hnc : ∀ idx : Fin Du, (affineSigmaFormula (fac idx)).nodeCount = N + 2 :=
            fun idx => (affineSigmaFormula_spec _ (hfac_deg idx)).2.2
          simp only [hnc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          have hDu_le' : Du ≤ U := by omega
          have hU1 : 1 ≤ U := Nat.succ_le_succ (Nat.zero_le _)
          calc Du * (N + 2) + 1 ≤ U * (N + 2) + U :=
                Nat.add_le_add (Nat.mul_le_mul_right _ hDu_le') hU1
            _ = U * (N + 3) := by ring
    choose Gmat hG_pi hG_poly hG_nc using heval_formula
    let kS := (Dt + 1) * (Du + 1)
    let ePair : Fin kS ≃ Fin (Dt + 1) × Fin (Du + 1) := finProdFinEquiv.symm
    refine ⟨kS,
      fun idx =>
        let p := ePair idx
        (∑ k ∈ Finset.range (Dt + 1), γ k * lamT p.1 k) * lamU p.2,
      fun idx => Gmat (ePair idx).2 (ePair idx).1,
      Nat.mul_le_mul hDt_le hDu_le,
      fun idx => hG_pi _ _,
      fun idx => hG_nc _ _, ?_⟩
    change _ = RS
    rw [hRS_2D]
    have hcomp := ePair.sum_comp (fun p : Fin (Dt + 1) × Fin (Du + 1) =>
      MvPolynomial.C ((∑ k ∈ Finset.range (Dt + 1), γ k * lamT p.1 k) * lamU p.2) *
        (Gmat p.2 p.1).polynomial)
    rw [hcomp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
    rw [hG_poly α β]
  choose kS wS GS hkS_le hGS_pi hGS_nc hGS_sum using hsubset
  let idxType := Σ S : Finset (Fin a), Fin (kS S)
  let totalK : ℕ := Fintype.card idxType
  let eIdx : Fin totalK ≃ idxType := (Fintype.equivFin idxType).symm
  let invFact : K := ((b.factorial : K) ^ a)⁻¹
  have hfact_ne : (b.factorial : K) ^ a ≠ 0 :=
    pow_ne_zero a (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b))
  let F : SPFormula K N :=
    SPFormula.add
      (fun r : Fin totalK =>
        let p := eIdx r
        invFact * (-1 : K) ^ (a - p.1.card) * wS p.1 p.2)
      (fun r : Fin totalK => GS (eIdx r).1 (eIdx r).2)
  refine ⟨F, fun r => hGS_pi _ _, ?_, ?_⟩
  · rw [SPFormula.polynomial_add]
    have h1 := eIdx.sum_comp (fun p : idxType =>
      MvPolynomial.C (invFact * (-1 : K) ^ (a - p.1.card) * wS p.1 p.2) *
        (GS p.1 p.2).polynomial)
    rw [h1, Fintype.sum_sigma]
    have hpull :
        ∑ S : Finset (Fin a), ∑ q : Fin (kS S),
          MvPolynomial.C (invFact * (-1 : K) ^ (a - S.card) * wS S q) * (GS S q).polynomial =
        MvPolynomial.C invFact *
          ∑ S : Finset (Fin a), MvPolynomial.C ((-1 : K) ^ (a - S.card)) *
            ∑ q : Fin (kS S), MvPolynomial.C (wS S q) * (GS S q).polynomial := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by
        simp only [map_mul]; ring
    rw [hpull]
    simp_rw [hGS_sum]
    rw [hIE, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hfact_ne, map_one, one_mul]
  · simp only [F, SPFormula.add, Formula.nodeCount_gate, SigmaPiOp.arity]
    have hsum_le : ∑ r : Fin totalK, (GS (eIdx r).1 (eIdx r).2).nodeCount ≤
        totalK * (U * (N + 3)) := by
      refine (Finset.sum_le_card_nsmul Finset.univ _ (U * (N + 3))
        fun r _ => hGS_nc _ _).trans ?_
      simp
    have htotalK_le : totalK ≤ 2 ^ a * ((2 * b * U) * U) := by
      have h1 : totalK = ∑ S : Finset (Fin a), kS S := by
        simp [totalK, idxType, Fintype.card_sigma]
      rw [h1]
      refine (Finset.sum_le_card_nsmul Finset.univ _ ((2 * b * U) * U)
        fun S _ => hkS_le S).trans ?_
      simp [Fintype.card_finset]
    have hbound : totalK * (U * (N + 3)) ≤
        2 ^ a * (2 * b) * U ^ 3 * (N + 3) := by
      calc totalK * (U * (N + 3))
          ≤ (2 ^ a * ((2 * b * U) * U)) * (U * (N + 3)) := Nat.mul_le_mul_right _ htotalK_le
        _ = 2 ^ a * (2 * b) * U ^ 3 * (N + 3) := by ring
    rw [add_comm]
    exact Nat.add_le_add_left (hsum_le.trans hbound) 1

end Depth4To3

end CslibFrontier.Computability.Circuit.Arithmetic
