/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.BorderDeterminantal.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Ring

/-!
# Block-Multidegree Submodules and Codimension Splitting for Multihomogeneous Bézout Bounds

Linear-algebraic core for elementary multihomogeneous Bézout bounds: bounded block-multidegree
polynomial submodules, Grassmann codimension subadditivity under polynomial products, and
codimension bounds for Vandermonde affine-linear forms.

## Main definitions

* `monomBlockDeg`, `HasBlockDegLE`, `allowedMonoms`, `blockDegSubmodule`: bounded block-multidegree
  monomials and finite-dimensional subspaces.
* `mulPolyLin`, `singleGenSubmodule`, `genSpan`: multiplication maps and bounded-degree ideal spans.
* `blockCard`, `blockEquiv`, `vandForm`: block cardinalities and Vandermonde affine-linear forms.

## Main results

* `codim_genSpan_mul_split`: codimension subadditivity for product generators.
* `codim_genSpan_vandermonde_leaf`: codimension bound at Vandermonde linear leaves.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic.BorderDeterminantal

open scoped Matrix

/-- Degree of a monomial `m: Fin D →₀ ℕ` in variable block `l: Fin p` under block partition
`blk: Fin D → Fin p`. -/
@[expose]
def monomBlockDeg {D p : ℕ} (blk : Fin D → Fin p) (m : Fin D →₀ ℕ) (l : Fin p) : ℕ :=
  ∑ i : Fin D, if blk i = l then m i else 0

/-- The zero monomial has block degree `0` in every block. -/
theorem monomBlockDeg_zero {D p : ℕ} (blk : Fin D → Fin p) (l : Fin p) :
    monomBlockDeg blk 0 l = 0 := by
  simp [monomBlockDeg]

/-- Block degree is additive on monomials. -/
theorem monomBlockDeg_add {D p : ℕ} (blk : Fin D → Fin p) (m₁ m₂ : Fin D →₀ ℕ) (l : Fin p) :
    monomBlockDeg blk (m₁ + m₂) l = monomBlockDeg blk m₁ l + monomBlockDeg blk m₂ l := by
  simp only [monomBlockDeg, Finsupp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> omega

/-- Block degree of a single-variable power `Finsupp.single i e`. -/
theorem monomBlockDeg_single {D p : ℕ} (blk : Fin D → Fin p) (i : Fin D) (e : ℕ) (l : Fin p) :
    monomBlockDeg blk (Finsupp.single i e) l = if blk i = l then e else 0 := by
  unfold monomBlockDeg
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ i))

/-- Each coordinate exponent `m i` is bounded by the block degree `monomBlockDeg blk m (blk i)`. -/
theorem apply_le_monomBlockDeg {D p : ℕ} (blk : Fin D → Fin p) (m : Fin D →₀ ℕ) (i : Fin D) :
    m i ≤ monomBlockDeg blk m (blk i) := by
  unfold monomBlockDeg
  have hterm : (if blk i = blk i then m i else 0) ≤
      ∑ j : Fin D, if blk j = blk i then m j else 0 :=
    Finset.single_le_sum (f := fun j ↦ if blk j = blk i then m j else 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  simpa using hterm

/-- A polynomial `f: MvPolynomial (Fin D) R` has block-multidegree bounded by `B: Fin p → ℕ`
if every nonzero monomial of `f` has `l`-th block degree `≤ B l` for all `l: Fin p`. -/
@[expose]
def HasBlockDegLE {R : Type*} [CommRing R] {D p : ℕ} (blk : Fin D → Fin p)
    (B : Fin p → ℕ) (f : MvPolynomial (Fin D) R) : Prop :=
  ∀ m : Fin D →₀ ℕ, f.coeff m ≠ 0 → ∀ l : Fin p, monomBlockDeg blk m l ≤ B l

/-- Zero polynomial has every block-multidegree bound. -/
theorem hasBlockDegLE_zero {R : Type*} [CommRing R] {D p : ℕ} (blk : Fin D → Fin p)
    (B : Fin p → ℕ) : HasBlockDegLE blk B (0 : MvPolynomial (Fin D) R) := by
  intro m hm
  simp at hm

/-- Constant polynomials have every block-multidegree bound. -/
theorem hasBlockDegLE_C {R : Type*} [CommRing R] {D p : ℕ} (blk : Fin D → Fin p)
    (B : Fin p → ℕ) (c : R) : HasBlockDegLE blk B (MvPolynomial.C c) := by
  intro m hm l
  rw [MvPolynomial.coeff_C] at hm
  by_cases hm0 : m = 0
  · subst hm0; simp [monomBlockDeg_zero]
  · rw [ite_eq_right (Ne.symm hm0)] at hm; exact False.elim (hm rfl)

/-- The unit polynomial `1` has every block-multidegree bound. -/
theorem hasBlockDegLE_one {R : Type*} [CommRing R] {D p : ℕ} (blk : Fin D → Fin p)
    (B : Fin p → ℕ) : HasBlockDegLE blk B (1 : MvPolynomial (Fin D) R) :=
  hasBlockDegLE_C blk B 1

/-- Sum preserves block-multidegree bounds. -/
theorem hasBlockDegLE_add {R : Type*} [CommRing R] {D p : ℕ} {blk : Fin D → Fin p}
    {B : Fin p → ℕ} {f g : MvPolynomial (Fin D) R}
    (hf : HasBlockDegLE blk B f) (hg : HasBlockDegLE blk B g) :
    HasBlockDegLE blk B (f + g) := by
  intro m hm l
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hm
  by_cases hfm : f.coeff m = 0
  · rw [hfm, zero_add] at hm; exact hg m hm l
  · exact hf m hfm l

/-- Scalar multiplication preserves block-multidegree bounds. -/
theorem hasBlockDegLE_smul {R : Type*} [CommRing R] {D p : ℕ} {blk : Fin D → Fin p}
    {B : Fin p → ℕ} (c : R) {f : MvPolynomial (Fin D) R}
    (hf : HasBlockDegLE blk B f) :
    HasBlockDegLE blk B (c • f) := by
  intro m hm l
  rw [MvPolynomial.coeff_smul, smul_eq_mul] at hm
  exact hf m (right_ne_zero_of_mul hm) l

/-- Multiplication by a constant polynomial preserves block-multidegree bounds. -/
theorem hasBlockDegLE_C_mul {R : Type*} [CommRing R] {D p : ℕ} {blk : Fin D → Fin p}
    {B : Fin p → ℕ} (c : R) {f : MvPolynomial (Fin D) R}
    (hf : HasBlockDegLE blk B f) :
    HasBlockDegLE blk B (MvPolynomial.C c * f) := by
  intro m hm l
  rw [MvPolynomial.coeff_C_mul] at hm
  exact hf m (right_ne_zero_of_mul hm) l

/-- Negation preserves block-multidegree bounds. -/
theorem hasBlockDegLE_neg {R : Type*} [CommRing R] {D p : ℕ} {blk : Fin D → Fin p}
    {B : Fin p → ℕ} {f : MvPolynomial (Fin D) R} (hf : HasBlockDegLE blk B f) :
    HasBlockDegLE blk B (-f) := by
  simpa using hasBlockDegLE_smul (-1 : R) hf

/-- Subtraction preserves block-multidegree bounds. -/
theorem hasBlockDegLE_sub {R : Type*} [CommRing R] {D p : ℕ} {blk : Fin D → Fin p}
    {B : Fin p → ℕ} {f g : MvPolynomial (Fin D) R}
    (hf : HasBlockDegLE blk B f) (hg : HasBlockDegLE blk B g) :
    HasBlockDegLE blk B (f - g) := by
  rw [sub_eq_add_neg]
  exact hasBlockDegLE_add hf (hasBlockDegLE_neg hg)

/-- Finite sums preserve block-multidegree bounds. -/
theorem hasBlockDegLE_sum {R : Type*} [CommRing R] {D p : ℕ} {ι : Type*}
    (s : Finset ι) {blk : Fin D → Fin p} {B : Fin p → ℕ}
    (f : ι → MvPolynomial (Fin D) R)
    (hf : ∀ i ∈ s, HasBlockDegLE blk B (f i)) :
    HasBlockDegLE blk B (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using hasBlockDegLE_zero blk B
  | cons a s has ih =>
    rw [Finset.sum_cons]
    exact hasBlockDegLE_add (hf a (Finset.mem_cons_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Monotonicity of block-multidegree bounds. -/
theorem hasBlockDegLE_mono {R : Type*} [CommRing R] {D p : ℕ} {blk : Fin D → Fin p}
    {B₁ B₂ : Fin p → ℕ} (hle : ∀ l : Fin p, B₁ l ≤ B₂ l)
    {f : MvPolynomial (Fin D) R} (hf : HasBlockDegLE blk B₁ f) :
    HasBlockDegLE blk B₂ f :=
  fun m hm l ↦ le_trans (hf m hm l) (hle l)

/-- Coefficient base-change preserves block-multidegree bounds. -/
theorem hasBlockDegLE_map {R S : Type*} [CommRing R] [CommRing S] {D p : ℕ}
    {blk : Fin D → Fin p} {B : Fin p → ℕ} (φ : R →+* S)
    {f : MvPolynomial (Fin D) R} (hf : HasBlockDegLE blk B f) :
    HasBlockDegLE blk B (MvPolynomial.map φ f) := by
  intro m hm l
  rw [MvPolynomial.coeff_map] at hm
  exact hf m (fun h0 ↦ hm (by rw [h0, map_zero])) l

/-- Block-multidegree bound for a single monomial. -/
theorem hasBlockDegLE_monomial {R : Type*} [CommRing R] {D p : ℕ} (blk : Fin D → Fin p)
    {B : Fin p → ℕ} (m₀ : Fin D →₀ ℕ) (c : R)
    (hm₀ : ∀ l : Fin p, monomBlockDeg blk m₀ l ≤ B l) :
    HasBlockDegLE blk B (MvPolynomial.monomial m₀ c) := by
  intro m hm l
  rw [MvPolynomial.coeff_monomial] at hm
  by_cases heq : m₀ = m
  · subst heq; exact hm₀ l
  · rw [ite_eq_right heq] at hm; exact False.elim (hm rfl)

/-- A variable `X i` has block-multidegree bounded by `Pi.single (blk i) 1`. -/
theorem hasBlockDegLE_X {R : Type*} [CommRing R] {D p : ℕ} (blk : Fin D → Fin p) (i : Fin D) :
    HasBlockDegLE blk (Pi.single (blk i) 1) (MvPolynomial.X i : MvPolynomial (Fin D) R) := by
  change HasBlockDegLE blk (Pi.single (blk i) 1) (MvPolynomial.monomial (Finsupp.single i 1) 1)
  refine hasBlockDegLE_monomial blk (Finsupp.single i 1) 1 fun l ↦ ?_
  rw [monomBlockDeg_single]
  by_cases h : blk i = l
  · subst h; simp
  · simp [h]

/-- Multiplication adds block-multidegree bounds. -/
theorem hasBlockDegLE_mul {R : Type*} [CommRing R] {D p : ℕ} {blk : Fin D → Fin p}
    {B₁ B₂ : Fin p → ℕ} {f g : MvPolynomial (Fin D) R}
    (hf : HasBlockDegLE blk B₁ f) (hg : HasBlockDegLE blk B₂ g) :
    HasBlockDegLE blk (B₁ + B₂) (f * g) := by
  conv_rhs => rw [MvPolynomial.as_sum f, MvPolynomial.as_sum g, Finset.sum_mul]
  refine hasBlockDegLE_sum f.support _ fun m₁ hm₁ ↦ ?_
  rw [Finset.mul_sum]
  refine hasBlockDegLE_sum g.support _ fun m₂ hm₂ ↦ ?_
  rw [MvPolynomial.monomial_mul_monomial]
  refine hasBlockDegLE_monomial blk (m₁ + m₂) _ fun l ↦ ?_
  rw [monomBlockDeg_add, Pi.add_apply]
  exact Nat.add_le_add (hf m₁ (MvPolynomial.mem_support_iff.mp hm₁) l)
    (hg m₂ (MvPolynomial.mem_support_iff.mp hm₂) l)

/-- Explicit finite set of multi-indices `m: Fin D →₀ ℕ` with `monomBlockDeg blk m l ≤ B l`
for all `l: Fin p`. -/
@[expose]
noncomputable def allowedMonoms {D p : ℕ} (blk : Fin D → Fin p) (B : Fin p → ℕ) :
    Finset (Fin D →₀ ℕ) := by
  classical
  exact ((Fintype.piFinset fun i : Fin D ↦ Finset.range (B (blk i) + 1)).image
    Finsupp.equivFunOnFinite.symm).filter fun m ↦ ∀ l : Fin p, monomBlockDeg blk m l ≤ B l

/-- Membership characterization for `allowedMonoms`. -/
theorem mem_allowedMonoms_iff {D p : ℕ} (blk : Fin D → Fin p) (B : Fin p → ℕ)
    (m : Fin D →₀ ℕ) :
    m ∈ allowedMonoms blk B ↔ ∀ l : Fin p, monomBlockDeg blk m l ≤ B l := by
  classical
  simp only [allowedMonoms, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
    Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨m, ?_, Finsupp.equivFunOnFinite.symm_apply_apply m⟩, h⟩⟩
  intro i
  have hle := le_trans (apply_le_monomBlockDeg blk m i) (h (blk i))
  omega

/-- Submodule of `MvPolynomial (Fin D) R` consisting of polynomials of block-multidegree `≤ B`. -/
@[expose]
noncomputable def blockDegSubmodule (R : Type*) [CommRing R] {D p : ℕ}
    (blk : Fin D → Fin p) (B : Fin p → ℕ) : Submodule R (MvPolynomial (Fin D) R) where
  carrier := { f | HasBlockDegLE blk B f }
  add_mem' hf hg := hasBlockDegLE_add hf hg
  zero_mem' := hasBlockDegLE_zero blk B
  smul_mem' c _ hf := hasBlockDegLE_smul c hf

/-- Membership in `blockDegSubmodule` is equivalent to `HasBlockDegLE`. -/
theorem mem_blockDegSubmodule_iff {R : Type*} [CommRing R] {D p : ℕ}
    {blk : Fin D → Fin p} {B : Fin p → ℕ} {f : MvPolynomial (Fin D) R} :
    f ∈ blockDegSubmodule R blk B ↔ HasBlockDegLE blk B f := Iff.rfl

/-- Coordinate isomorphism between `blockDegSubmodule R blk B` and `allowedMonoms blk B → R`. -/
@[expose]
noncomputable def blockDegEquiv (R : Type*) [CommRing R] {D p : ℕ}
    (blk : Fin D → Fin p) (B : Fin p → ℕ) :
    blockDegSubmodule R blk B ≃ₗ[R] (allowedMonoms blk B → R) where
  toFun f m := f.1.coeff m.1
  map_add' f g := by ext m; simp
  map_smul' c f := by ext m; simp
  invFun c := ⟨∑ m : allowedMonoms blk B, MvPolynomial.monomial m.1 (c m),
    (mem_blockDegSubmodule_iff).mpr (hasBlockDegLE_sum Finset.univ _ fun m _ ↦
      hasBlockDegLE_monomial blk m.1 (c m) ((mem_allowedMonoms_iff blk B m.1).mp m.2))⟩
  left_inv f := by
    classical
    apply Subtype.ext
    ext m
    dsimp only
    rw [MvPolynomial.coeff_sum]
    by_cases hm : m ∈ allowedMonoms blk B
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp
      · intro m' _ hm'
        have hne : m'.1 ≠ m := fun h ↦ hm' (Subtype.ext h)
        simp [MvPolynomial.coeff_monomial, hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · have hcoeff0 : f.1.coeff m = 0 := by
        by_contra hne
        exact hm ((mem_allowedMonoms_iff blk B m).mpr (f.2 m hne))
      rw [hcoeff0]
      refine Finset.sum_eq_zero fun m' _ ↦ ?_
      have hne : m'.1 ≠ m := fun h ↦ hm (h ▸ m'.2)
      simp [MvPolynomial.coeff_monomial, hne]
  right_inv c := by
    classical
    ext m
    dsimp only
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single m]
    · simp
    · intro m' _ hm'
      have hne : m'.1 ≠ m.1 := fun h ↦ hm' (Subtype.ext h)
      simp [MvPolynomial.coeff_monomial, hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ m))

instance instFiniteDimensionalBlockDeg (F : Type*) [Field F] {D p : ℕ}
    (blk : Fin D → Fin p) (B : Fin p → ℕ) :
    FiniteDimensional F (blockDegSubmodule F blk B) :=
  Module.Finite.equiv (blockDegEquiv F blk B).symm

/-- Dimension of `blockDegSubmodule F blk B` equals `(allowedMonoms blk B).card`. -/
theorem finrank_blockDegSubmodule (F : Type*) [Field F] {D p : ℕ}
    (blk : Fin D → Fin p) (B : Fin p → ℕ) :
    Module.finrank F (blockDegSubmodule F blk B) = (allowedMonoms blk B).card := by
  rw [LinearEquiv.finrank_eq (blockDegEquiv F blk B), Module.finrank_pi, Fintype.card_coe]

/-- Monomial basis expansion inside `blockDegSubmodule`. -/
theorem eq_sum_monomial_blockDegSubmodule {R : Type*} [CommRing R] {D p : ℕ}
    (blk : Fin D → Fin p) (B : Fin p → ℕ) (f : blockDegSubmodule R blk B) :
    f = ∑ m : allowedMonoms blk B,
      f.1.coeff m.1 •
        (⟨MvPolynomial.monomial m.1 1, mem_blockDegSubmodule_iff.mpr
          (hasBlockDegLE_monomial blk m.1 1 ((mem_allowedMonoms_iff blk B m.1).mp m.2))⟩ :
          blockDegSubmodule R blk B) := by
  have hlin := congrArg Subtype.val ((blockDegEquiv R blk B).left_inv f)
  dsimp only [blockDegEquiv] at hlin
  apply Subtype.ext
  conv_lhs => rw [← hlin]
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [SetLike.val_smul]
  dsimp only
  rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

/-- Any polynomial `A` with constant term `1` is a non-zero-divisor in `MvPolynomial (Fin D) R`. -/
theorem mul_eq_zero_of_coeff_zero_eq_one {R : Type*} [CommRing R] {D : ℕ}
    {A h : MvPolynomial (Fin D) R} (hA0 : A.coeff 0 = 1)
    (hmul : h * A = 0) : h = 0 := by
  classical
  by_contra hh_ne
  have hsupp_ne : h.support.Nonempty := MvPolynomial.support_nonempty.mpr hh_ne
  obtain ⟨m₀, hm₀_mem, hm₀_min⟩ :=
    Finset.exists_min_image h.support (fun m : Fin D →₀ ℕ ↦ m.sum fun _ e ↦ e) hsupp_ne
  have hcoeff_m₀ : (h * A).coeff m₀ = h.coeff m₀ := by
    conv_lhs => rw [MvPolynomial.as_sum h, MvPolynomial.as_sum A, Finset.sum_mul]
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single m₀]
    · rw [Finset.mul_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single 0]
      · rw [MvPolynomial.monomial_mul_monomial, add_zero, hA0, mul_one, MvPolynomial.coeff_monomial,
            ite_eq_left rfl]
      · intro m₂ _ hm₂_ne
        rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial, ite_eq_right]
        intro heq
        apply hm₂_ne
        ext i
        have hi := congrArg (fun f : Fin D →₀ ℕ ↦ f i) heq
        simp only [Finsupp.add_apply, Finsupp.zero_apply] at hi ⊢
        omega
      · intro hnot0
        have h0_zero : A.coeff 0 = 0 := MvPolynomial.notMem_support_iff.mp hnot0
        rw [hA0] at h0_zero
        have hm₀_ne : h.coeff m₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀_mem
        have hcm0 : h.coeff m₀ = 0 := by
          calc
            h.coeff m₀ = h.coeff m₀ * 1 := (mul_one _).symm
            _ = h.coeff m₀ * 0 := by rw [h0_zero]
            _ = 0 := mul_zero _
        exact False.elim (hm₀_ne hcm0)
    · intro m₁ hm₁ hm₁_ne
      rw [Finset.mul_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun m₂ _ ↦ ?_
      rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial, ite_eq_right]
      intro hsum_eq
      have hm₂_ne : m₂ ≠ 0 := by
        intro hm₂0; subst hm₂0; rw [add_zero] at hsum_eq; exact hm₁_ne hsum_eq
      have hm₂_pos : 0 < m₂.sum (fun _ e ↦ e) := by
        obtain ⟨i, hi⟩ : ∃ i : Fin D, m₂ i ≠ 0 := by
          by_contra hall; push Not at hall; exact hm₂_ne (Finsupp.ext hall)
        have hle : m₂ i ≤ m₂.sum (fun _ e ↦ e) := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
      have hadd : m₀.sum (fun _ e ↦ e) = m₁.sum (fun _ e ↦ e) + m₂.sum (fun _ e ↦ e) := by
        rw [← hsum_eq, Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
            Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        simp only [Finsupp.add_apply, Finset.sum_add_distrib]
      have hmin := hm₀_min m₁ hm₁
      omega
    · intro hnot; exact False.elim (hnot hm₀_mem)
  rw [hmul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff_m₀
  exact (MvPolynomial.mem_support_iff.mp hm₀_mem) hcoeff_m₀.symm

/-- Linear multiplication map `g ↦ g * q` from `blockDegSubmodule R blk (N - d)` to
`blockDegSubmodule R blk N` when `d ≤ N` and `HasBlockDegLE blk d q`. -/
@[expose]
noncomputable def mulPolyLin {R : Type*} [CommRing R] {D p : ℕ}
    (blk : Fin D → Fin p) {N d : Fin p → ℕ} {q : MvPolynomial (Fin D) R}
    (hd : ∀ l : Fin p, d l ≤ N l) (hq : HasBlockDegLE blk d q) :
    blockDegSubmodule R blk (N - d) →ₗ[R] blockDegSubmodule R blk N where
  toFun g := ⟨g.1 * q, mem_blockDegSubmodule_iff.mpr (hasBlockDegLE_mono
    (fun l ↦ by have := hd l; simp only [Pi.add_apply, Pi.sub_apply]; omega)
    (hasBlockDegLE_mul g.2 hq))⟩
  map_add' f g := by apply Subtype.ext; simp [add_mul]
  map_smul' c f := by apply Subtype.ext; simp

/-- Subspace of `blockDegSubmodule R blk N` generated by multiples `g * q` (`g ∈ V_{N - d}`). -/
@[expose]
noncomputable def singleGenSubmodule {R : Type*} [CommRing R] {D p : ℕ}
    (blk : Fin D → Fin p) (N d : Fin p → ℕ) (q : MvPolynomial (Fin D) R) :
    Submodule R (blockDegSubmodule R blk N) := by
  classical
  exact if h : (∀ l : Fin p, d l ≤ N l) ∧ HasBlockDegLE blk d q then
    LinearMap.range (mulPolyLin blk h.1 h.2)
  else ⊥

/-- Subspace of `blockDegSubmodule R blk N` generated by a list of `(degree, polynomial)` pairs. -/
@[expose]
noncomputable def genSpan {R : Type*} [CommRing R] {D p : ℕ}
    (blk : Fin D → Fin p) (N : Fin p → ℕ)
    (L : List ((Fin p → ℕ) × MvPolynomial (Fin D) R)) :
    Submodule R (blockDegSubmodule R blk N) :=
  L.foldr (fun dq acc ↦ singleGenSubmodule blk N dq.1 dq.2 ⊔ acc) ⊥

/-- Empty generator list spans `⊥`. -/
theorem genSpan_nil {R : Type*} [CommRing R] {D p : ℕ}
    (blk : Fin D → Fin p) (N : Fin p → ℕ) :
    genSpan blk N ([] : List ((Fin p → ℕ) × MvPolynomial (Fin D) R)) = ⊥ := rfl

/-- Cons unfolding for `genSpan`. -/
theorem genSpan_cons {R : Type*} [CommRing R] {D p : ℕ}
    (blk : Fin D → Fin p) (N : Fin p → ℕ)
    (dq : (Fin p → ℕ) × MvPolynomial (Fin D) R)
    (tail : List ((Fin p → ℕ) × MvPolynomial (Fin D) R)) :
    genSpan blk N (dq :: tail) = singleGenSubmodule blk N dq.1 dq.2 ⊔ genSpan blk N tail := rfl

/-- `genSpan` distributes over list append as supremum. -/
theorem genSpan_append {R : Type*} [CommRing R] {D p : ℕ}
    (blk : Fin D → Fin p) (N : Fin p → ℕ)
    (L₁ L₂ : List ((Fin p → ℕ) × MvPolynomial (Fin D) R)) :
    genSpan blk N (L₁ ++ L₂) = genSpan blk N L₁ ⊔ genSpan blk N L₂ := by
  induction L₁ with
  | nil => simp [genSpan]
  | cons dq rest ih =>
    simp only [List.cons_append, genSpan_cons, ih, sup_assoc]

/-- Product membership in `singleGenSubmodule`. -/
theorem mem_singleGenSubmodule_of_mul {R : Type*} [CommRing R] {D p : ℕ}
    (blk : Fin D → Fin p) {N d : Fin p → ℕ} {q g : MvPolynomial (Fin D) R}
    (hd : ∀ l : Fin p, d l ≤ N l) (hq : HasBlockDegLE blk d q)
    (hg : HasBlockDegLE blk (N - d) g) :
    (⟨g * q, mem_blockDegSubmodule_iff.mpr (hasBlockDegLE_mono
      (fun l ↦ by have := hd l; simp only [Pi.add_apply, Pi.sub_apply]; omega)
      (hasBlockDegLE_mul hg hq))⟩ : blockDegSubmodule R blk N) ∈
      singleGenSubmodule blk N d q := by
  classical
  unfold singleGenSubmodule
  rw [dite_eq_left ⟨hd, hq⟩]
  exact ⟨⟨g, mem_blockDegSubmodule_iff.mpr hg⟩, rfl⟩

/-- **Grassmann Codimension Splitting Lemma (`codim_genSpan_mul_split`)**:
Replacing a product generator `(d₁ + d₂, A * B)` (where `A` has constant term `1`) by `(d₁, A)`
at cap `N` and `(d₂, B)` at shifted cap `N - d₁` is codimension-subadditive. -/
theorem codim_genSpan_mul_split {F : Type*} [Field F] {D p : ℕ}
    (blk : Fin D → Fin p) (N d₁ d₂ : Fin p → ℕ)
    (A B : MvPolynomial (Fin D) F)
    (tail : List ((Fin p → ℕ) × MvPolynomial (Fin D) F))
    (hA0 : A.coeff 0 = 1)
    (hA : HasBlockDegLE blk d₁ A) (hB : HasBlockDegLE blk d₂ B)
    (hd12 : ∀ l : Fin p, d₁ l + d₂ l ≤ N l)
    (htail : ∀ dq ∈ tail, (∀ l : Fin p, dq.1 l + d₁ l ≤ N l) ∧ HasBlockDegLE blk dq.1 dq.2) :
    Module.finrank F (blockDegSubmodule F blk N) -
        Module.finrank F ↥(genSpan blk N ((d₁ + d₂, A * B) :: tail)) ≤
      (Module.finrank F (blockDegSubmodule F blk N) -
          Module.finrank F ↥(genSpan blk N ((d₁, A) :: tail))) +
        (Module.finrank F (blockDegSubmodule F blk (N - d₁)) -
          Module.finrank F ↥(genSpan blk (N - d₁) ((d₂, B) :: tail))) := by
  classical
  have hd₁ : ∀ l : Fin p, d₁ l ≤ N l := fun l ↦ le_trans (Nat.le_add_right _ _) (hd12 l)
  let μA := mulPolyLin blk hd₁ hA
  have hμA_inj : Function.Injective μA := by
    intro g₁ g₂ heq
    apply Subtype.ext
    have hsub : (g₁.1 - g₂.1) * A = 0 := by
      have hv := congrArg Subtype.val heq
      dsimp [μA, mulPolyLin] at hv
      rw [sub_mul, hv, sub_self]
    exact sub_eq_zero.mp (mul_eq_zero_of_coeff_zero_eq_one hA0 hsub)
  let W_AB : Submodule F (blockDegSubmodule F blk N) := genSpan blk N ((d₁ + d₂, A * B) :: tail)
  let W_A : Submodule F (blockDegSubmodule F blk N) := genSpan blk N ((d₁, A) :: tail)
  let W_B : Submodule F (blockDegSubmodule F blk (N - d₁)) :=
    genSpan blk (N - d₁) ((d₂, B) :: tail)
  have hWA_le : W_A ≤ W_AB ⊔ LinearMap.range μA := by
    dsimp only [W_A, W_AB]
    rw [genSpan_cons, genSpan_cons]
    have h1 : singleGenSubmodule blk N d₁ A ≤ LinearMap.range μA := by
      unfold singleGenSubmodule
      rw [dite_eq_left ⟨hd₁, hA⟩]
    exact sup_le (le_sup_of_le_right h1) (le_sup_of_le_left le_sup_right)
  have hWB_map_le : Submodule.map μA W_B ≤ W_AB ⊓ LinearMap.range μA := by
    refine le_inf ?_ (LinearMap.map_le_range)
    rw [Submodule.map_le_iff_le_comap]
    dsimp only [W_B]
    rw [genSpan_cons]
    refine sup_le ?_ ?_
    · have hd₂_sub : ∀ l : Fin p, d₂ l ≤ (N - d₁) l := by
        intro l; have := hd12 l; simp only [Pi.sub_apply]; omega
      unfold singleGenSubmodule
      rw [dite_eq_left ⟨hd₂_sub, hB⟩, LinearMap.range_eq_map, Submodule.map_le_iff_le_comap]
      intro g _
      change μA (mulPolyLin blk hd₂_sub hB g) ∈ W_AB
      have hg_deg : HasBlockDegLE blk (N - (d₁ + d₂)) g.1 := by
        refine hasBlockDegLE_mono (fun l ↦ ?_) g.2
        simp only [Pi.sub_apply, Pi.add_apply]; omega
      have hmem := mem_singleGenSubmodule_of_mul blk hd12 (hasBlockDegLE_mul hA hB) hg_deg
      have heq_el : μA (mulPolyLin blk hd₂_sub hB g) =
          ⟨g.1 * (A * B), mem_blockDegSubmodule_iff.mpr (hasBlockDegLE_mono
            (fun l ↦ by have := hd12 l; simp only [Pi.add_apply, Pi.sub_apply]; omega)
            (hasBlockDegLE_mul hg_deg (hasBlockDegLE_mul hA hB)))⟩ := by
        apply Subtype.ext
        dsimp [μA, mulPolyLin]
        ring
      rw [heq_el]
      exact (le_sup_left : singleGenSubmodule blk N (d₁ + d₂) (A * B) ≤ W_AB) hmem
    · have htail_sub : ∀ L : List ((Fin p → ℕ) × MvPolynomial (Fin D) F),
          (∀ dq ∈ L, dq ∈ tail) →
          genSpan blk (N - d₁) L ≤ Submodule.comap μA (genSpan blk N tail) := by
        intro L hL_sub
        induction L with
        | nil => simp [genSpan]
        | cons dq rest ih =>
          rw [genSpan_cons]
          refine sup_le ?_ (ih fun x hx ↦ hL_sub x (List.mem_cons_of_mem _ hx))
          have hdq_in : dq ∈ tail := hL_sub dq List.mem_cons_self
          rcases htail dq hdq_in with ⟨hdq_le, hdq_deg⟩
          have hdq_sub : ∀ l : Fin p, dq.1 l ≤ (N - d₁) l := by
            intro l; have := hdq_le l; simp only [Pi.sub_apply]; omega
          have hdq_N : ∀ l : Fin p, dq.1 l ≤ N l := by
            intro l; have := hdq_le l; omega
          unfold singleGenSubmodule
          rw [dite_eq_left ⟨hdq_sub, hdq_deg⟩, LinearMap.range_eq_map,
            Submodule.map_le_iff_le_comap]
          intro g _
          change μA (mulPolyLin blk hdq_sub hdq_deg g) ∈ genSpan blk N tail
          have hgA_deg : HasBlockDegLE blk (N - dq.1) (g.1 * A) := by
            refine hasBlockDegLE_mono (fun l ↦ ?_) (hasBlockDegLE_mul g.2 hA)
            have := hdq_le l
            simp only [Pi.add_apply, Pi.sub_apply]; omega
          have hmem := mem_singleGenSubmodule_of_mul blk hdq_N hdq_deg hgA_deg
          have heq_el : μA (mulPolyLin blk hdq_sub hdq_deg g) =
              ⟨(g.1 * A) * dq.2, mem_blockDegSubmodule_iff.mpr (hasBlockDegLE_mono
                (fun l ↦ by have := hdq_N l; simp only [Pi.add_apply, Pi.sub_apply]; omega)
                (hasBlockDegLE_mul hgA_deg hdq_deg))⟩ := by
            apply Subtype.ext
            dsimp [μA, mulPolyLin]
            ring
          rw [heq_el]
          have hle_tail : ∀ M : List ((Fin p → ℕ) × MvPolynomial (Fin D) F),
              dq ∈ M → singleGenSubmodule blk N dq.1 dq.2 ≤ genSpan blk N M := by
            intro M hM
            induction M with
            | nil => cases hM
            | cons x xs ihM =>
              rw [genSpan_cons]
              rcases List.mem_cons.mp hM with rfl | hxs
              · exact le_sup_left
              · exact le_sup_of_le_right (ihM hxs)
          exact hle_tail tail hdq_in hmem
      exact le_trans (htail_sub tail fun _ h ↦ h) (Submodule.comap_mono le_sup_right)
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq W_AB (LinearMap.range μA)
  have hsup_ge : Module.finrank F ↥W_A ≤ Module.finrank F ↥(W_AB ⊔ LinearMap.range μA) :=
    Submodule.finrank_mono hWA_le
  have hmap_eq : Submodule.map μA W_B = LinearMap.range (μA.comp W_B.subtype) := by
    ext x; simp
  have hmap_finrank : Module.finrank F ↥(Submodule.map μA W_B) = Module.finrank F ↥W_B := by
    rw [hmap_eq]
    exact LinearMap.finrank_range_of_inj (hμA_inj.comp Subtype.val_injective)
  have hinf_ge : Module.finrank F ↥W_B ≤ Module.finrank F ↥(W_AB ⊓ LinearMap.range μA) := by
    rw [← hmap_finrank]
    exact Submodule.finrank_mono hWB_map_le
  have hran_eq : Module.finrank F ↥(LinearMap.range μA) =
      Module.finrank F (blockDegSubmodule F blk (N - d₁)) :=
    LinearMap.finrank_range_of_inj hμA_inj
  have hle_VN : Module.finrank F ↥W_A ≤ Module.finrank F (blockDegSubmodule F blk N) :=
    Submodule.finrank_le W_A
  have hle_VNd : Module.finrank F ↥W_B ≤ Module.finrank F (blockDegSubmodule F blk (N - d₁)) :=
    Submodule.finrank_le W_B
  have hle_WAB : Module.finrank F ↥W_AB ≤ Module.finrank F (blockDegSubmodule F blk N) :=
    Submodule.finrank_le W_AB
  dsimp only [W_AB, W_A, W_B] at *
  omega

/-- Number of variables assigned to block `l: Fin p`. -/
@[expose]
def blockCard {D p : ℕ} (blk : Fin D → Fin p) (l : Fin p) : ℕ :=
  (Finset.univ.filter fun i : Fin D ↦ blk i = l).card

/-- The block cardinalities sum to the total number of variables `D`. -/
theorem sum_blockCard {D p : ℕ} (blk : Fin D → Fin p) :
    ∑ l : Fin p, blockCard blk l = D := by
  unfold blockCard
  have h := Finset.card_eq_sum_card_fiberwise
    (f := blk) (s := (Finset.univ : Finset (Fin D))) (t := Finset.univ)
    (fun i _ ↦ Finset.mem_univ (blk i))
  simpa using h.symm

/-- Canonical enumeration of the variables in block `l: Fin p`. -/
@[expose]
noncomputable def blockEquiv {D p : ℕ} (blk : Fin D → Fin p) (l : Fin p) :
    { i : Fin D // blk i = l } ≃ Fin (blockCard blk l) :=
  (Fintype.equivFin { i : Fin D // blk i = l }).trans
    (finCongr (by simp [blockCard, Fintype.card_subtype]))

/-- Vandermonde affine-linear form `1 + ∑_{u < a_l} α^{u + 1} X_{i_{l, u}}` on block `l`. -/
@[expose]
noncomputable def vandForm {R : Type*} [CommRing R] {D p : ℕ}
    (blk : Fin D → Fin p) (l : Fin p) (α : R) : MvPolynomial (Fin D) R :=
  1 + ∑ u : Fin (blockCard blk l),
    MvPolynomial.C (α ^ (u.val + 1)) * MvPolynomial.X ((blockEquiv blk l).symm u).1

/-- Constant term of `vandForm` is `1`. -/
theorem coeff_zero_vandForm {R : Type*} [CommRing R] {D p : ℕ}
    (blk : Fin D → Fin p) (l : Fin p) (α : R) :
    (vandForm blk l α).coeff 0 = 1 := by
  unfold vandForm
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_one, MvPolynomial.coeff_sum]
  have h0 : (∑ u : Fin (blockCard blk l),
      (MvPolynomial.C (α ^ (u.val + 1)) *
        MvPolynomial.X ((blockEquiv blk l).symm u).1).coeff 0) = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [MvPolynomial.coeff_C_mul]
    change _ * (MvPolynomial.monomial
      (Finsupp.single ((blockEquiv blk l).symm u).1 1) (1 : R)).coeff 0 = 0
    rw [MvPolynomial.coeff_monomial, ite_eq_right]
    · ring
    · intro h
      have hv := congrArg (fun f : Fin D →₀ ℕ ↦ f ((blockEquiv blk l).symm u).1) h
      simp at hv
  rw [h0, add_zero]
  simp

/-- `vandForm blk l α` has block-multidegree bounded by `Pi.single l 1`. -/
theorem hasBlockDegLE_vandForm {R : Type*} [CommRing R] {D p : ℕ}
    (blk : Fin D → Fin p) (l : Fin p) (α : R) :
    HasBlockDegLE blk (Pi.single l 1) (vandForm blk l α) := by
  unfold vandForm
  refine hasBlockDegLE_add (hasBlockDegLE_one blk _) ?_
  refine hasBlockDegLE_sum Finset.univ _ fun u _ ↦ ?_
  have hX := hasBlockDegLE_X (R := R) blk ((blockEquiv blk l).symm u).1
  rw [((blockEquiv blk l).symm u).2] at hX
  exact hasBlockDegLE_C_mul _ hX

/-- Vandermonde determinant is nonzero for injective node tuples. -/
theorem det_vandermonde_ne_zero_of_inj {F : Type*} [Field F] {k : ℕ}
    {β : Fin k → F} (hinj : Function.Injective β) :
    (Matrix.vandermonde β).det ≠ 0 := by
  rw [Matrix.det_vandermonde]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  have hlt : i < j := Finset.mem_Ioi.mp hj
  exact sub_ne_zero.mpr fun heq ↦ (ne_of_gt hlt) (hinj heq)

/-- Filtering a list preserves `Nodup` of a mapped projection. -/
theorem nodup_map_filter {α β : Type*} (f : α → β) (P : α → Bool) :
    ∀ L : List α, (L.map f).Nodup → ((L.filter P).map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.filter_cons]
    split_ifs with hP
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem ↦ h.1 ?_, nodup_map_filter f P xs h.2⟩
      rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
      exact List.mem_map.mpr ⟨y, (List.mem_filter.mp hy).1, hfy⟩
    · exact nodup_map_filter f P xs h.2

/-- Indexing into a `Nodup`-mapped list is injective. -/
theorem inj_get_map_of_nodup {α β : Type*} (f : α → β) (L : List α)
    (hnod : (L.map f).Nodup) :
    Function.Injective (fun i : Fin L.length ↦ f (L.get i)) := by
  induction L with
  | nil =>
    intro ⟨_, h⟩
    exact False.elim (Nat.not_lt_zero _ h)
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnod
    intro i j heq
    revert heq
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro heq
    · rfl
    · exfalso; apply hnod.1
      have h0 : f x = f (xs.get j') := heq
      rw [h0]
      exact List.mem_map.mpr ⟨xs.get j', List.get_mem xs j', rfl⟩
    · exfalso; apply hnod.1
      have h0 : f (xs.get i') = f x := heq
      rw [← h0]
      exact List.mem_map.mpr ⟨xs.get i', List.get_mem xs i', rfl⟩
    · exact congrArg Fin.succ (ih hnod.2 heq)

/-- Every generator in `L` generates a submodule contained in `genSpan blk N L`. -/
theorem mem_genSpan_of_mem {R : Type*} [CommRing R] {D p : ℕ}
    (blk : Fin D → Fin p) (N : Fin p → ℕ)
    {dq : (Fin p → ℕ) × MvPolynomial (Fin D) R}
    {L : List ((Fin p → ℕ) × MvPolynomial (Fin D) R)}
    (hmem : dq ∈ L) :
    singleGenSubmodule blk N dq.1 dq.2 ≤ genSpan blk N L := by
  induction L with
  | nil => cases hmem
  | cons x xs ih =>
    rw [genSpan_cons]
    rcases List.mem_cons.mp hmem with rfl | hxs
    · exact le_sup_left
    · exact le_sup_of_le_right (ih hxs)

/-- **Vandermonde Hyperplane Leaf Lemma (`codim_genSpan_vandermonde_leaf`)**:
Given `D` Vandermonde affine-linear forms `(l_r, vandForm blk l_r α_r)` with pairwise distinct
nonzero scalars `α_r`, if every block count `c_l < N l`, then the codimension of `genSpan` is `0`
whenever some block receives `≠ a_l` forms, and `≤ 1` when every block receives `= a_l` forms. -/
theorem codim_genSpan_vandermonde_leaf {F : Type*} [Field F] {D p : ℕ}
    (blk : Fin D → Fin p) (N : Fin p → ℕ)
    (lins : List (Fin p × F))
    (hlen : lins.length = D)
    (hnodup : (lins.map Prod.snd).Nodup)
    (hnz : ∀ x ∈ lins, x.2 ≠ 0)
    (hcap : ∀ l : Fin p, (lins.filter fun x ↦ decide (x.1 = l)).length + 1 ≤ N l) :
    Module.finrank F (blockDegSubmodule F blk N) -
        Module.finrank F
          ↥(genSpan blk N
            (lins.map fun x ↦ ((Pi.single x.1 (1 : ℕ) : Fin p → ℕ), vandForm blk x.1 x.2))) ≤
      if ∀ l : Fin p, (lins.filter fun x ↦ decide (x.1 = l)).length = blockCard blk l
      then 1 else 0 := by
  classical
  let leafList : List ((Fin p → ℕ) × MvPolynomial (Fin D) F) :=
    lins.map fun x ↦ ((Pi.single x.1 (1 : ℕ) : Fin p → ℕ), vandForm blk x.1 x.2)
  let W := genSpan blk N leafList
  let cnt : Fin p → ℕ := fun l ↦ (lins.filter fun x ↦ decide (x.1 = l)).length
  have hsum_cnt : ∑ l : Fin p, cnt l = D := by
    have hrec : ∀ M : List (Fin p × F),
        (∑ l : Fin p, (M.filter fun x ↦ decide (x.1 = l)).length) = M.length := by
      intro M
      induction M with
      | nil => simp
      | cons x xs ih =>
        have hstep : ∀ l : Fin p,
            ((x :: xs).filter fun y ↦ decide (y.1 = l)).length =
              (if x.1 = l then 1 else 0) + (xs.filter fun y ↦ decide (y.1 = l)).length := by
          intro l
          rw [List.filter_cons]
          by_cases hxl : x.1 = l
          · simp [hxl]; omega
          · simp [hxl]
        simp only [hstep, Finset.sum_add_distrib, ih, List.length_cons]
        rw [Finset.sum_eq_single x.1]
        · simp; omega
        · intro l _ hne; simp [Ne.symm hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    exact (hrec lins).trans hlen
  by_cases hall : ∀ l : Fin p, cnt l = blockCard blk l
  · rw [ite_eq_left hall]
    have hex_lin : ∀ i : Fin D, ∃ γ : F,
        ∀ (g : MvPolynomial (Fin D) F)
          (hg : HasBlockDegLE blk (N - (Pi.single (blk i) (1 : ℕ) : Fin p → ℕ)) g),
          (⟨g * (MvPolynomial.X i - MvPolynomial.C γ), mem_blockDegSubmodule_iff.mpr
            (hasBlockDegLE_mono
              (fun l ↦ by
                have := hcap (blk i)
                by_cases hbl : blk i = l
                · subst hbl; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
                · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne (Ne.symm hbl)]; omega)
              (hasBlockDegLE_mul hg
                (hasBlockDegLE_sub (hasBlockDegLE_X blk i) (hasBlockDegLE_C blk _ γ))))⟩ :
            blockDegSubmodule F blk N) ∈ W := by
      intro i
      let l := blk i
      let a := blockCard blk l
      let u : Fin a := blockEquiv blk l ⟨i, rfl⟩
      have hu_symm : ((blockEquiv blk l).symm u).1 = i := by simp [u]
      let sub := lins.filter fun x ↦ decide (x.1 = l)
      have hsub_len : sub.length = a := hall l
      let idx : Fin a → Fin sub.length := fun r ↦ ⟨r.val, by omega⟩
      let β : Fin a → F := fun r ↦ (sub.get (idx r)).2
      have hβ_inj : Function.Injective β := by
        have hsub_nodup := nodup_map_filter Prod.snd (fun x ↦ decide (x.1 = l)) lins hnodup
        have hinj0 := inj_get_map_of_nodup Prod.snd sub hsub_nodup
        intro r₁ r₂ heq
        have hidx := hinj0 heq
        exact Fin.ext (congrArg Fin.val hidx : (idx r₁).val = (idx r₂).val)
      have hβ_nz : ∀ r : Fin a, β r ≠ 0 := by
        intro r
        exact hnz (sub.get (idx r)) (List.mem_filter.mp (List.get_mem sub (idx r))).1
      let Vmat : Matrix (Fin a) (Fin a) F := Matrix.vandermonde β
      have hV_unit : IsUnit Vmat.transpose.det := by
        rw [Matrix.det_transpose]
        exact Ne.isUnit (det_vandermonde_ne_zero_of_inj hβ_inj)
      let dVec : Fin a → F := Vmat.transpose⁻¹ *ᵥ Pi.single u 1
      have hd_vand : Vmat.transpose *ᵥ dVec = Pi.single u 1 := by
        dsimp only [dVec]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hV_unit, Matrix.one_mulVec]
      let w : Fin a → F := fun r ↦ dVec r * (β r)⁻¹
      let γ : F := -∑ r : Fin a, w r
      have hform_id : MvPolynomial.X i - MvPolynomial.C γ =
          ∑ r : Fin a, MvPolynomial.C (w r) * vandForm blk l (β r) := by
        unfold vandForm
        simp only [mul_add, mul_one, Finset.sum_add_distrib, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hconst : (-MvPolynomial.C γ : MvPolynomial (Fin D) F) =
            ∑ r : Fin a, MvPolynomial.C (w r) := by
          dsimp only [γ]; rw [map_neg, neg_neg, map_sum]
        have hvars : MvPolynomial.X i =
            ∑ u' : Fin a, ∑ r : Fin a,
              MvPolynomial.C (w r) *
                (MvPolynomial.C (β r ^ (u'.val + 1)) *
                  MvPolynomial.X ((blockEquiv blk l).symm u').1) := by
          rw [Finset.sum_eq_single u]
          · have hcoeff1 : (∑ r : Fin a, w r * β r ^ (u.val + 1)) = 1 := by
              have hdu := congrFun hd_vand u
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Vmat,
                Matrix.vandermonde_apply, Pi.single_eq_same] at hdu
              rw [← hdu]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              dsimp only [w, Vmat]
              rw [pow_succ']
              calc
                dVec r * (β r)⁻¹ * (β r * β r ^ u.val)
                  = dVec r * ((β r)⁻¹ * β r) * β r ^ u.val := by ring
                _ = Matrix.vandermonde β r u * dVec r := by
                    rw [inv_mul_cancel₀ (hβ_nz r), mul_one, Matrix.vandermonde_apply]; ring
            have hpull : (∑ r : Fin a,
                MvPolynomial.C (w r) *
                  (MvPolynomial.C (β r ^ (u.val + 1)) *
                    MvPolynomial.X ((blockEquiv blk l).symm u).1)) =
                MvPolynomial.C (∑ r : Fin a, w r * β r ^ (u.val + 1)) *
                  MvPolynomial.X ((blockEquiv blk l).symm u).1 := by
              rw [map_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ ↦ by rw [← mul_assoc, ← map_mul]
            rw [hpull, hcoeff1, map_one, one_mul, hu_symm]
          · intro u' _ hu'
            have hcoeff0 : (∑ r : Fin a, w r * β r ^ (u'.val + 1)) = 0 := by
              have hdu := congrFun hd_vand u'
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Vmat,
                Matrix.vandermonde_apply, Pi.single_eq_of_ne hu'] at hdu
              rw [← hdu]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              dsimp only [w, Vmat]
              rw [pow_succ']
              calc
                dVec r * (β r)⁻¹ * (β r * β r ^ u'.val)
                  = dVec r * ((β r)⁻¹ * β r) * β r ^ u'.val := by ring
                _ = Matrix.vandermonde β r u' * dVec r := by
                    rw [inv_mul_cancel₀ (hβ_nz r), mul_one, Matrix.vandermonde_apply]; ring
            have hpull : (∑ r : Fin a,
                MvPolynomial.C (w r) *
                  (MvPolynomial.C (β r ^ (u'.val + 1)) *
                    MvPolynomial.X ((blockEquiv blk l).symm u').1)) =
                MvPolynomial.C (∑ r : Fin a, w r * β r ^ (u'.val + 1)) *
                  MvPolynomial.X ((blockEquiv blk l).symm u').1 := by
              rw [map_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ ↦ by rw [← mul_assoc, ← map_mul]
            rw [hpull, hcoeff0, map_zero, zero_mul]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ u))
        rw [sub_eq_add_neg, add_comm, hconst, ← hvars]
      refine ⟨γ, fun g hg ↦ ?_⟩
      have hd_le : ∀ l' : Fin p, (Pi.single l (1 : ℕ) : Fin p → ℕ) l' ≤ N l' := by
        intro l'
        by_cases hll : l = l'
        · subst hll; have := hcap l; simp only [Pi.single_eq_same]; omega
        · simp [Pi.single_eq_of_ne (Ne.symm hll)]
      have hsum_mem : (∑ r : Fin a,
          (⟨(MvPolynomial.C (w r) * g) * vandForm blk l (β r), mem_blockDegSubmodule_iff.mpr
            (hasBlockDegLE_mono
              (fun l' ↦ by
                have := hd_le l'
                dsimp only [l] at this ⊢
                simp only [Pi.add_apply, Pi.sub_apply]
                omega)
              (hasBlockDegLE_mul
                (hasBlockDegLE_C_mul (w r) hg)
                (hasBlockDegLE_vandForm blk l (β r))))⟩ : blockDegSubmodule F blk N)) ∈ W := by
        refine Submodule.sum_mem W fun r _ ↦ ?_
        have hmem_sub : sub.get (idx r) ∈ sub := List.get_mem sub (idx r)
        have hfst : (sub.get (idx r)).1 = l := by
          simpa using (List.mem_filter.mp hmem_sub).2
        have hmem_lins : (l, β r) ∈ lins := by
          have hm := (List.mem_filter.mp hmem_sub).1
          rwa [← Prod.eta (sub.get (idx r)), hfst] at hm
        have hmem_leaf : ((Pi.single l (1 : ℕ) : Fin p → ℕ), vandForm blk l (β r)) ∈ leafList :=
          List.mem_map.mpr ⟨(l, β r), hmem_lins, rfl⟩
        exact mem_genSpan_of_mem blk N hmem_leaf
          (mem_singleGenSubmodule_of_mul blk hd_le (hasBlockDegLE_vandForm blk l (β r))
            (hasBlockDegLE_C_mul (w r) hg))
      convert hsum_mem using 1
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      dsimp only
      rw [hform_id, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    choose γVec hγVec using hex_lin
    let oneEl : blockDegSubmodule F blk N :=
      ⟨1, mem_blockDegSubmodule_iff.mpr (hasBlockDegLE_one blk N)⟩
    let φ1 : F →ₗ[F] blockDegSubmodule F blk N := LinearMap.toSpanSingleton F _ oneEl
    let S1 : Submodule F (blockDegSubmodule F blk N) := LinearMap.range φ1
    have hmon_mem : ∀ (deg : ℕ) (m : Fin D →₀ ℕ),
        m.sum (fun _ e ↦ e) = deg →
        (hm : ∀ l : Fin p, monomBlockDeg blk m l ≤ N l) →
        (⟨MvPolynomial.monomial m 1, mem_blockDegSubmodule_iff.mpr
          (hasBlockDegLE_monomial blk m 1 hm)⟩ : blockDegSubmodule F blk N) ∈ S1 ⊔ W := by
      intro deg
      induction deg with
      | zero =>
        intro m hdeg hm
        have hm0 : m = 0 := by
          ext i
          have hle : m i ≤ m.sum (fun _ e ↦ e) := by
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
            exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          rw [Finsupp.zero_apply]
          omega
        subst hm0
        have heq1 : (⟨MvPolynomial.monomial 0 1, mem_blockDegSubmodule_iff.mpr
            (hasBlockDegLE_monomial blk 0 1 hm)⟩ : blockDegSubmodule F blk N) = oneEl := by
          apply Subtype.ext; rfl
        rw [heq1]
        exact (le_sup_left : S1 ≤ S1 ⊔ W) ⟨1, by simp [φ1]⟩
      | succ deg ih =>
        intro m hdeg hm
        obtain ⟨i, hi_pos⟩ : ∃ i : Fin D, 1 ≤ m i := by
          by_contra hall0
          push Not at hall0
          have hm0 : m = 0 := by ext j; have := hall0 j; rw [Finsupp.zero_apply]; omega
          subst hm0; simp at hdeg
        let m' : Fin D →₀ ℕ := m - Finsupp.single i 1
        have hm_split : m' + Finsupp.single i 1 = m := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [m']; omega
          · simp [m', Ne.symm hji]
        have hm'_deg : m'.sum (fun _ e ↦ e) = deg := by
          have hadd : m.sum (fun _ e ↦ e) =
              m'.sum (fun _ e ↦ e) + (Finsupp.single i 1).sum (fun _ e ↦ e) := by
            rw [← hm_split, Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
                Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
            simp only [Finsupp.add_apply, Finset.sum_add_distrib]
          have hs1 : (Finsupp.single i 1).sum (fun _ e ↦ e) = 1 := by simp
          omega
        have hm'_cap : ∀ l : Fin p,
            monomBlockDeg blk m' l ≤ (N - (Pi.single (blk i) (1 : ℕ) : Fin p → ℕ)) l := by
          intro l
          have hml := hm l
          rw [← hm_split, monomBlockDeg_add, monomBlockDeg_single] at hml
          by_cases hbl : blk i = l
          · subst hbl; simp only [↓reduceIte, Pi.sub_apply, Pi.single_eq_same] at hml ⊢; omega
          · simp only [hbl, ↓reduceIte, Pi.sub_apply, Pi.single_eq_of_ne (Ne.symm hbl)] at hml ⊢
            omega
        have hm'_N : ∀ l : Fin p, monomBlockDeg blk m' l ≤ N l :=
          fun l ↦ le_trans (hm'_cap l) (Nat.sub_le _ _)
        have hih := ih m' hm'_deg hm'_N
        have hdiff_deg : HasBlockDegLE blk N
            (MvPolynomial.monomial m' 1 * (MvPolynomial.X i - MvPolynomial.C (γVec i))) :=
          hasBlockDegLE_mono
            (fun l ↦ by
              have := hcap (blk i)
              by_cases hbl : blk i = l
              · subst hbl; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
              · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne (Ne.symm hbl)]; omega)
            (hasBlockDegLE_mul (hasBlockDegLE_monomial blk m' 1 hm'_cap)
              (hasBlockDegLE_sub (hasBlockDegLE_X blk i) (hasBlockDegLE_C blk _ (γVec i))))
        have hdiffW : (⟨MvPolynomial.monomial m' 1 * (MvPolynomial.X i - MvPolynomial.C (γVec i)),
            mem_blockDegSubmodule_iff.mpr hdiff_deg⟩ : blockDegSubmodule F blk N) ∈ W :=
          hγVec i (MvPolynomial.monomial m' 1) (hasBlockDegLE_monomial blk m' 1 hm'_cap)
        have hdecomp : (⟨MvPolynomial.monomial m 1, mem_blockDegSubmodule_iff.mpr
            (hasBlockDegLE_monomial blk m 1 hm)⟩ : blockDegSubmodule F blk N) =
            γVec i • ⟨MvPolynomial.monomial m' 1, mem_blockDegSubmodule_iff.mpr
              (hasBlockDegLE_monomial blk m' 1 hm'_N)⟩ +
            ⟨MvPolynomial.monomial m' 1 * (MvPolynomial.X i - MvPolynomial.C (γVec i)),
              mem_blockDegSubmodule_iff.mpr hdiff_deg⟩ := by
          apply Subtype.ext
          simp only [Submodule.coe_add, SetLike.val_smul, MvPolynomial.smul_monomial,
            smul_eq_mul, mul_one]
          change MvPolynomial.monomial m 1 =
            MvPolynomial.monomial m' (γVec i) +
              MvPolynomial.monomial m' 1 *
                (MvPolynomial.monomial (Finsupp.single i 1) 1 - MvPolynomial.C (γVec i))
          have hcm : MvPolynomial.monomial m' (γVec i) =
              MvPolynomial.C (γVec i) * MvPolynomial.monomial m' 1 := by
            rw [MvPolynomial.C_mul_monomial, mul_one]
          rw [hcm, mul_sub, MvPolynomial.monomial_mul_monomial, hm_split, mul_one]
          ring
        rw [hdecomp]
        exact Submodule.add_mem (S1 ⊔ W) (Submodule.smul_mem (S1 ⊔ W) (γVec i) hih)
          ((le_sup_right : W ≤ S1 ⊔ W) hdiffW)
    have htop_le : (⊤ : Submodule F (blockDegSubmodule F blk N)) ≤ S1 ⊔ W := by
      intro f _
      rw [eq_sum_monomial_blockDegSubmodule blk N f]
      exact Submodule.sum_mem (S1 ⊔ W) fun m _ ↦
        Submodule.smul_mem (S1 ⊔ W) _
          (hmon_mem _ m.1 rfl ((mem_allowedMonoms_iff blk N m.1).mp m.2))
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq S1 W
    have htop_fr : Module.finrank F (blockDegSubmodule F blk N) ≤
        Module.finrank F ↥(S1 ⊔ W) := by
      rw [← finrank_top F (blockDegSubmodule F blk N)]
      exact Submodule.finrank_mono htop_le
    have hS1_le : Module.finrank F ↥S1 ≤ 1 :=
      (LinearMap.finrank_range_le φ1).trans_eq (Module.finrank_self F)
    dsimp only [W, leafList] at hgrass htop_fr
    omega
  · rw [ite_eq_right hall]
    obtain ⟨l, hl_gt⟩ : ∃ l : Fin p, blockCard blk l + 1 ≤ cnt l := by
      by_contra hle_all
      push Not at hle_all
      have hle' : ∀ l : Fin p, cnt l ≤ blockCard blk l := fun l ↦ by have := hle_all l; omega
      push Not at hall
      rcases hall with ⟨l₀, hl₀_ne⟩
      have hlt₀ : cnt l₀ < blockCard blk l₀ := lt_of_le_of_ne (hle' l₀) hl₀_ne
      have hsum_lt : ∑ l : Fin p, cnt l < ∑ l : Fin p, blockCard blk l :=
        Finset.sum_lt_sum (fun l _ ↦ hle' l) ⟨l₀, Finset.mem_univ l₀, hlt₀⟩
      rw [hsum_cnt, sum_blockCard blk] at hsum_lt
      exact Nat.lt_irrefl D hsum_lt
    let a := blockCard blk l
    let sub := lins.filter fun x ↦ decide (x.1 = l)
    have hsub_ge : a + 1 ≤ sub.length := hl_gt
    let idx : Fin (a + 1) → Fin sub.length := fun r ↦ ⟨r.val, by omega⟩
    let β : Fin (a + 1) → F := fun r ↦ (sub.get (idx r)).2
    have hβ_inj : Function.Injective β := by
      have hsub_nodup := nodup_map_filter Prod.snd (fun x ↦ decide (x.1 = l)) lins hnodup
      have hinj0 := inj_get_map_of_nodup Prod.snd sub hsub_nodup
      intro r₁ r₂ heq
      exact Fin.ext (congrArg Fin.val (hinj0 heq) : (idx r₁).val = (idx r₂).val)
    let Vmat : Matrix (Fin (a + 1)) (Fin (a + 1)) F := Matrix.vandermonde β
    have hV_unit : IsUnit Vmat.transpose.det := by
      rw [Matrix.det_transpose]
      exact Ne.isUnit (det_vandermonde_ne_zero_of_inj hβ_inj)
    have hd_le : ∀ l' : Fin p, (Pi.single l (1 : ℕ) : Fin p → ℕ) l' ≤ N l' := by
      intro l'
      by_cases hll : l = l'
      · subst hll; have := hcap l; simp only [Pi.single_eq_same]; omega
      · simp [Pi.single_eq_of_ne (Ne.symm hll)]
    have hcomb_mem : ∀ (c : Fin (a + 1) → F) (g : MvPolynomial (Fin D) F)
        (hg : HasBlockDegLE blk (N - (Pi.single l (1 : ℕ) : Fin p → ℕ)) g),
        (⟨g * ∑ r : Fin (a + 1), MvPolynomial.C (c r) * vandForm blk l (β r),
          mem_blockDegSubmodule_iff.mpr (hasBlockDegLE_mono
            (fun l' ↦ by have := hd_le l'; simp only [Pi.add_apply, Pi.sub_apply]; omega)
            (hasBlockDegLE_mul hg
              (hasBlockDegLE_sum Finset.univ _ fun r _ ↦
                hasBlockDegLE_C_mul (c r) (hasBlockDegLE_vandForm blk l (β r)))))⟩ :
          blockDegSubmodule F blk N) ∈ W := by
      intro c g hg
      have hsum_mem : (∑ r : Fin (a + 1),
          (⟨(MvPolynomial.C (c r) * g) * vandForm blk l (β r),
            mem_blockDegSubmodule_iff.mpr (hasBlockDegLE_mono
              (fun l' ↦ by have := hd_le l'; simp only [Pi.add_apply, Pi.sub_apply]; omega)
              (hasBlockDegLE_mul
                (hasBlockDegLE_C_mul (c r) hg)
                (hasBlockDegLE_vandForm blk l (β r))))⟩ :
            blockDegSubmodule F blk N)) ∈ W := by
        refine Submodule.sum_mem W fun r _ ↦ ?_
        have hmem_sub : sub.get (idx r) ∈ sub := List.get_mem sub (idx r)
        have hfst : (sub.get (idx r)).1 = l := by
          simpa using (List.mem_filter.mp hmem_sub).2
        have hmem_lins : (l, β r) ∈ lins := by
          have hm := (List.mem_filter.mp hmem_sub).1
          rwa [← Prod.eta (sub.get (idx r)), hfst] at hm
        have hmem_leaf : ((Pi.single l (1 : ℕ) : Fin p → ℕ), vandForm blk l (β r)) ∈ leafList :=
          List.mem_map.mpr ⟨(l, β r), hmem_lins, rfl⟩
        exact mem_genSpan_of_mem blk N hmem_leaf
          (mem_singleGenSubmodule_of_mul blk hd_le (hasBlockDegLE_vandForm blk l (β r))
            (hasBlockDegLE_C_mul (c r) hg))
      convert hsum_mem using 1
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      dsimp only
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    let c₀ : Fin (a + 1) → F := Vmat.transpose⁻¹ *ᵥ Pi.single ⟨0, Nat.zero_lt_succ a⟩ 1
    have hc₀_vand : Vmat.transpose *ᵥ c₀ = Pi.single ⟨0, Nat.zero_lt_succ a⟩ 1 := by
      dsimp only [c₀]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hV_unit, Matrix.one_mulVec]
    have hone_id : (1 : MvPolynomial (Fin D) F) =
        ∑ r : Fin (a + 1), MvPolynomial.C (c₀ r) * vandForm blk l (β r) := by
      unfold vandForm
      simp only [mul_add, mul_one, Finset.sum_add_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hconst1 : (∑ r : Fin (a + 1), MvPolynomial.C (c₀ r) : MvPolynomial (Fin D) F) = 1 := by
        rw [← map_sum]
        have h0 := congrFun hc₀_vand ⟨0, Nat.zero_lt_succ a⟩
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Vmat,
          Matrix.vandermonde_apply, pow_zero, one_mul, Pi.single_eq_same] at h0
        rw [h0, map_one]
      have hvars0 : (∑ u : Fin a, ∑ r : Fin (a + 1),
          MvPolynomial.C (c₀ r) *
            (MvPolynomial.C (β r ^ (u.val + 1)) *
              MvPolynomial.X ((blockEquiv blk l).symm u).1)) = 0 := by
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        have hu_idx : (⟨u.val + 1, Nat.succ_lt_succ u.2⟩ : Fin (a + 1)) ≠
            ⟨0, Nat.zero_lt_succ a⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hu0 := congrFun hc₀_vand ⟨u.val + 1, Nat.succ_lt_succ u.2⟩
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Vmat,
          Matrix.vandermonde_apply, Pi.single_eq_of_ne hu_idx] at hu0
        have hpull : (∑ r : Fin (a + 1),
            MvPolynomial.C (c₀ r) *
              (MvPolynomial.C (β r ^ (u.val + 1)) *
                MvPolynomial.X ((blockEquiv blk l).symm u).1)) =
            MvPolynomial.C (∑ r : Fin (a + 1), β r ^ (u.val + 1) * c₀ r) *
              MvPolynomial.X ((blockEquiv blk l).symm u).1 := by
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ by rw [← mul_assoc, ← map_mul, mul_comm (c₀ r)]
        rw [hpull, hu0, map_zero, zero_mul]
      rw [hconst1, hvars0, add_zero]
    have hX_id : ∀ u : Fin a, ∃ cu : Fin (a + 1) → F,
        MvPolynomial.X ((blockEquiv blk l).symm u).1 =
          ∑ r : Fin (a + 1), MvPolynomial.C (cu r) * vandForm blk l (β r) := by
      intro u
      let u1 : Fin (a + 1) := ⟨u.val + 1, Nat.succ_lt_succ u.2⟩
      let cu : Fin (a + 1) → F := Vmat.transpose⁻¹ *ᵥ Pi.single u1 1
      have hcu_vand : Vmat.transpose *ᵥ cu = Pi.single u1 1 := by
        dsimp only [cu]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hV_unit, Matrix.one_mulVec]
      refine ⟨cu, ?_⟩
      unfold vandForm
      simp only [mul_add, mul_one, Finset.sum_add_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      have h0_ne : (⟨0, Nat.zero_lt_succ a⟩ : Fin (a + 1)) ≠ u1 := by
        intro h; have := congrArg Fin.val h; dsimp [u1] at this; omega
      have hconst0 : (∑ r : Fin (a + 1), MvPolynomial.C (cu r) : MvPolynomial (Fin D) F) = 0 := by
        rw [← map_sum]
        have h0 := congrFun hcu_vand ⟨0, Nat.zero_lt_succ a⟩
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Vmat,
          Matrix.vandermonde_apply, pow_zero, one_mul, Pi.single_eq_of_ne h0_ne] at h0
        rw [h0, map_zero]
      rw [hconst0, zero_add, Finset.sum_eq_single u]
      · have hu1 := congrFun hcu_vand u1
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Vmat,
          Matrix.vandermonde_apply, u1, Pi.single_eq_same] at hu1
        have hpull : (∑ r : Fin (a + 1),
            MvPolynomial.C (cu r) *
              (MvPolynomial.C (β r ^ (u.val + 1)) *
                MvPolynomial.X ((blockEquiv blk l).symm u).1)) =
            MvPolynomial.C (∑ r : Fin (a + 1), β r ^ (u.val + 1) * cu r) *
              MvPolynomial.X ((blockEquiv blk l).symm u).1 := by
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ by rw [← mul_assoc, ← map_mul, mul_comm (cu r)]
        rw [hpull, hu1, map_one, one_mul]
      · intro u' _ hu'
        have hu'_ne : (⟨u'.val + 1, Nat.succ_lt_succ u'.2⟩ : Fin (a + 1)) ≠ u1 := by
          intro h; apply hu'; ext; have := congrArg Fin.val h; dsimp [u1] at this; omega
        have hu'0 := congrFun hcu_vand ⟨u'.val + 1, Nat.succ_lt_succ u'.2⟩
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Vmat,
          Matrix.vandermonde_apply, Pi.single_eq_of_ne hu'_ne] at hu'0
        have hpull : (∑ r : Fin (a + 1),
            MvPolynomial.C (cu r) *
              (MvPolynomial.C (β r ^ (u'.val + 1)) *
                MvPolynomial.X ((blockEquiv blk l).symm u').1)) =
            MvPolynomial.C (∑ r : Fin (a + 1), β r ^ (u'.val + 1) * cu r) *
              MvPolynomial.X ((blockEquiv blk l).symm u').1 := by
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ by rw [← mul_assoc, ← map_mul, mul_comm (cu r)]
        rw [hpull, hu'0, map_zero, zero_mul]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ u))
    have hmon_W : ∀ m : allowedMonoms blk N,
        (⟨MvPolynomial.monomial m.1 1, mem_blockDegSubmodule_iff.mpr
          (hasBlockDegLE_monomial blk m.1 1 ((mem_allowedMonoms_iff blk N m.1).mp m.2))⟩ :
          blockDegSubmodule F blk N) ∈ W := by
      intro m
      have hm := (mem_allowedMonoms_iff blk N m.1).mp m.2
      by_cases hlt_N : monomBlockDeg blk m.1 l < N l
      · have hm_sub : ∀ l' : Fin p,
            monomBlockDeg blk m.1 l' ≤ (N - (Pi.single l (1 : ℕ) : Fin p → ℕ)) l' := by
          intro l'
          by_cases hll : l = l'
          · subst hll; simp only [Pi.sub_apply, Pi.single_eq_same]; omega
          · have := hm l'; simp only [Pi.sub_apply, Pi.single_eq_of_ne (Ne.symm hll)]; omega
        have hmem := hcomb_mem c₀ (MvPolynomial.monomial m.1 1)
          (hasBlockDegLE_monomial blk m.1 1 hm_sub)
        convert hmem using 1
        apply Subtype.ext
        dsimp only
        rw [← hone_id, mul_one]
      · have heq_N : monomBlockDeg blk m.1 l = N l := by have := hm l; omega
        have hNl_pos : 1 ≤ N l := by have := hcap l; omega
        obtain ⟨i, hbl_i, hi_pos⟩ : ∃ i : Fin D, blk i = l ∧ 1 ≤ m.1 i := by
          by_contra hall0
          push Not at hall0
          have hdeg0 : monomBlockDeg blk m.1 l = 0 := by
            unfold monomBlockDeg
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            split_ifs with hjl
            · have := hall0 j hjl; omega
            · rfl
          omega
        let u : Fin a := blockEquiv blk l ⟨i, hbl_i⟩
        have hu_symm : ((blockEquiv blk l).symm u).1 = i := by simp [u]
        rcases hX_id u with ⟨cu, hcu_eq⟩
        rw [hu_symm] at hcu_eq
        let m' : Fin D →₀ ℕ := m.1 - Finsupp.single i 1
        have hm_split : m' + Finsupp.single i 1 = m.1 := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [m']; omega
          · simp [m', Ne.symm hji]
        have hm'_sub : ∀ l' : Fin p,
            monomBlockDeg blk m' l' ≤ (N - (Pi.single l (1 : ℕ) : Fin p → ℕ)) l' := by
          intro l'
          have hml' := hm l'
          rw [← hm_split, monomBlockDeg_add, monomBlockDeg_single] at hml'
          by_cases hll : l = l'
          · subst hll; simp only [hbl_i, ↓reduceIte, Pi.sub_apply, Pi.single_eq_same] at hml' ⊢
            omega
          · have hbi_ne : blk i ≠ l' := fun h ↦ hll (hbl_i.symm.trans h)
            simp only [hbi_ne, ↓reduceIte, Pi.sub_apply, Pi.single_eq_of_ne (Ne.symm hll)] at hml' ⊢
            omega
        have hmem := hcomb_mem cu (MvPolynomial.monomial m' 1)
          (hasBlockDegLE_monomial blk m' 1 hm'_sub)
        convert hmem using 1
        apply Subtype.ext
        dsimp only
        rw [← hcu_eq]
        change MvPolynomial.monomial m.1 1 =
          MvPolynomial.monomial m' 1 * MvPolynomial.monomial (Finsupp.single i 1) 1
        rw [MvPolynomial.monomial_mul_monomial, hm_split, mul_one]
    have hW_top : W = ⊤ := by
      rw [eq_top_iff]
      intro f _
      rw [eq_sum_monomial_blockDegSubmodule blk N f]
      exact Submodule.sum_mem W fun m _ ↦ Submodule.smul_mem W _ (hmon_W m)
    dsimp only [W, leafList] at hW_top
    rw [hW_top, finrank_top, Nat.sub_self]

end CslibFrontier.Computability.Circuit.Arithmetic.BorderDeterminantal
