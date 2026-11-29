module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Character-Eigenspace Rank Decomposition over Splitting Fields

This module develops character-isotypic decompositions and rank comparison criteria for matrices
over prime fields `ZMod q` that are invariant under a finite elementary abelian `p`-group action
(`p ≠ q`), working over the splitting field `ZModSplitField p q` of `X ^ p - 1` over `ZMod q`.

## Main definitions

- `CslibFrontier.ZModSplitField`: the splitting field of `X ^ p - 1` over `ZMod q`.
- `CslibFrontier.charVal`: evaluation `ζ ^ c.val` of a `p`-th root of unity at `c : ZMod p`.
- `CslibFrontier.FiniteGroupAction`: an additive group action on an index type.
- `CslibFrontier.permLin`: the permutation linear operator induced by a group action on `S → K`.
- `CslibFrontier.charProj`: the idempotent projection onto the `χ`-isotypic component of a
  permutation representation of a finite `ZMod p`-vector space `G`.

## Main results

- `CslibFrontier.exists_primitiveRoot_zmodSplitField`: for distinct primes `p ≠ q`,
  `ZModSplitField p q` contains a primitive `p`-th root of unity of multiplicative order `p`.
- `CslibFrontier.charProj_comp_charProj` and `CslibFrontier.sum_charProj_apply`: orthogonality
  and completeness of the isotypic idempotents `charProj`.
- `CslibFrontier.mulVecLin_comp_charProj`: `G`-invariant matrices commute with `charProj`.
- `CslibFrontier.matrix_rank_eq_of_char_intertwiner`: if two `G`-invariant matrices over `ZMod q`
  possess character-wise intertwiners on every non-vanishing isotypic component over
  `ZModSplitField p q`, then they have the same rank over `ZMod q`.
-/

public section

namespace CslibFrontier

open Finset Polynomial
open scoped DirectSum

/-! ### Splitting Field and `p`-th Root of Unity -/

/-- Splitting field of `X ^ p - 1` over `ZMod q`. -/
noncomputable abbrev ZModSplitField (p q : ℕ) [Fact q.Prime] : Type :=
  Polynomial.SplittingField (Polynomial.X ^ p - 1 : (ZMod q)[X])

/-- Over `ZModSplitField p q` for distinct primes `p ≠ q`, there exists a primitive `p`-th root of
unity `ζ` (`ζ ^ p = 1` and `ζ ≠ 1`, hence `orderOf ζ = p`). -/
theorem exists_primitiveRoot_zmodSplitField {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) :
    ∃ ζ : ZModSplitField p q, ζ ^ p = 1 ∧ ζ ≠ 1 ∧ orderOf ζ = p := by
  classical
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  let f : (ZMod q)[X] := Polynomial.X ^ p - 1
  let K := ZModSplitField p q
  have hp_ne : ((p : ℕ) : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp h0
    rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | hEq
    · exact hq.ne_one h1
    · exact hpq hEq.symm
  have hsep : f.Separable := by
    simpa [f] using Polynomial.separable_X_pow_sub_C (F := ZMod q) (1 : ZMod q) hp_ne one_ne_zero
  let g : K[X] := f.map (algebraMap (ZMod q) K)
  have hg_eq : g = Polynomial.X ^ p - 1 := by
    simp [g, f]
  have hsep_g : g.Separable := hsep.map
  have hsplits : g.Splits := Polynomial.SplittingField.splits f
  have hnodup : g.roots.Nodup := Polynomial.nodup_roots hsep_g
  have hdeg : g.natDegree = p := by
    rw [hg_eq]
    simpa [Polynomial.C_1] using (Polynomial.natDegree_X_pow_sub_C (n := p) (a := (1 : K)))
  have hcard : g.roots.card = p := by
    rw [← hsplits.natDegree_eq_card_roots, hdeg]
  have htwo : 2 ≤ g.roots.card := by rw [hcard]; exact hp.two_le
  have hex : ∃ ζ ∈ g.roots, ζ ≠ 1 := by
    by_contra hall
    push Not at hall
    have hsub : g.roots.toFinset ⊆ {1} := fun x hx ↦
      Finset.mem_singleton.mpr (hall x (Multiset.mem_toFinset.mp hx))
    have hle : g.roots.toFinset.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    rw [Multiset.toFinset_card_of_nodup hnodup] at hle
    omega
  obtain ⟨ζ, hζ_mem, hζ_ne⟩ := hex
  have hg_ne : g ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    exact hp.ne_zero hdeg.symm
  have hroot : g.IsRoot ζ := (Polynomial.mem_roots hg_ne).mp hζ_mem
  have hpow : ζ ^ p = 1 := by
    rw [Polynomial.IsRoot.def, hg_eq] at hroot
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at hroot
    exact sub_eq_zero.mp hroot
  exact ⟨ζ, hpow, hζ_ne, orderOf_eq_prime hpow hζ_ne⟩

/-- Character value `ζ ^ c.val` for `c : ZMod p`. -/
def charVal {K : Type*} [Monoid K] (ζ : K) {p : ℕ} (c : ZMod p) : K :=
  ζ ^ c.val

/-- Evaluating `charVal` at `0 : ZMod p` yields `1`. -/
theorem charVal_zero {K : Type*} [Monoid K] (ζ : K) {p : ℕ} :
    charVal ζ (0 : ZMod p) = 1 := by
  simp [charVal]

/-- If `ζ ^ p = 1`, then `charVal ζ` is a homomorphism from `(ZMod p, +)` to `(K, *)`. -/
theorem charVal_add {K : Type*} [Monoid K] {ζ : K} {p : ℕ} [NeZero p]
    (hpow : ζ ^ p = 1) (a b : ZMod p) :
    charVal ζ (a + b) = charVal ζ a * charVal ζ b := by
  simp only [charVal, ZMod.val_add, ← pow_add]
  have hmod : ∀ n : ℕ, ζ ^ (n % p) = ζ ^ n := fun n ↦ by
    have hdiv := Nat.div_add_mod n p
    conv_rhs => rw [← hdiv, pow_add, pow_mul, hpow, one_pow, one_mul]
  exact hmod (a.val + b.val)

/-- Left inverse identity `charVal ζ (-a) * charVal ζ a = 1`. -/
theorem charVal_neg_mul {K : Type*} [Monoid K] {ζ : K} {p : ℕ} [NeZero p]
    (hpow : ζ ^ p = 1) (a : ZMod p) :
    charVal ζ (-a) * charVal ζ a = 1 := by
  rw [← charVal_add hpow, neg_add_cancel, charVal_zero]

/-- Right inverse identity `charVal ζ a * charVal ζ (-a) = 1`. -/
theorem charVal_mul_neg {K : Type*} [Monoid K] {ζ : K} {p : ℕ} [NeZero p]
    (hpow : ζ ^ p = 1) (a : ZMod p) :
    charVal ζ a * charVal ζ (-a) = 1 := by
  rw [← charVal_add hpow, add_neg_cancel, charVal_zero]

/-- For a primitive `p`-th root of unity `ζ`, `charVal ζ a ≠ 1` whenever `a ≠ 0`. -/
theorem charVal_ne_one {K : Type*} [GroupWithZero K] {ζ : K} {p : ℕ} [Fact p.Prime]
    (hord : orderOf ζ = p) {a : ZMod p} (ha : a ≠ 0) :
    charVal ζ a ≠ 1 := by
  intro h1
  have hdvd : orderOf ζ ∣ a.val := orderOf_dvd_of_pow_eq_one h1
  rw [hord] at hdvd
  have hlt : a.val < p := a.val_lt
  have h0 : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
  exact ha ((ZMod.val_eq_zero a).mp h0)

/-! ### Finite `ZMod p`-Vector Space Cardinality and Duals -/

private theorem card_zmod_space_eq_pow {p : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G]
    [Module (ZMod p) G] [Fintype G] :
    ∃ d : ℕ, Fintype.card G = p ^ d ∧
      Nat.card (G →ₗ[ZMod p] ZMod p) = Fintype.card G := by
  classical
  let b := Module.Basis.ofVectorSpace (ZMod p) G
  let ι := Module.Basis.ofVectorSpaceIndex (ZMod p) G
  have hfin_ι : Finite ι := by
    refine Finite.of_injective (fun i : ι ↦ b i) ?_
    intro i j hij
    exact b.linearIndependent.injective hij
  let _ : Fintype ι := Fintype.ofFinite ι
  have hcardG : Fintype.card G = p ^ Fintype.card ι := by
    rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, ZMod.card p]
  let eDual : (G →ₗ[ZMod p] ZMod p) ≃ (ι → ZMod p) :=
    { toFun := fun χ i ↦ χ (b i)
      invFun := fun f ↦ b.constr (ZMod p) f
      left_inv := fun χ ↦ b.ext fun i ↦ by simp
      right_inv := fun f ↦ funext fun i ↦ by simp }
  have hcardDual : Nat.card (G →ₗ[ZMod p] ZMod p) = p ^ Fintype.card ι := by
    rw [Nat.card_congr eDual, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card p]
  exact ⟨Fintype.card ι, hcardG, hcardDual.trans hcardG.symm⟩

private theorem card_zmod_space_ne_zero_in_split {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) {G : Type*} [AddCommGroup G] [Module (ZMod p) G] [Fintype G] :
    ((Fintype.card G : ℕ) : ZModSplitField p q) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  obtain ⟨d, hd, _⟩ := card_zmod_space_eq_pow (p := p) (G := G)
  rw [hd, Nat.cast_pow]
  refine pow_ne_zero d ?_
  have hp_ne : ((p : ℕ) : ZMod q) ≠ 0 := by
    intro h0
    rcases hp.eq_one_or_self_of_dvd q ((ZMod.natCast_eq_zero_iff p q).mp h0) with h1 | hEq
    · exact hq.ne_one h1
    · exact hpq hEq.symm
  intro hK
  apply hp_ne
  have hinj := (algebraMap (ZMod q) (ZModSplitField p q)).injective
  apply hinj
  simpa using hK

private theorem exists_dual_ne_zero {p : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G]
    [Module (ZMod p) G] {τ : G} (hτ : τ ≠ 0) :
    ∃ χ : G →ₗ[ZMod p] ZMod p, χ τ ≠ 0 := by
  classical
  let b := Module.Basis.ofVectorSpace (ZMod p) G
  have hne : ∃ i, b.repr τ i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hτ
    have h0 : b.repr τ = 0 := by ext i; exact hall i
    exact b.repr.injective (h0.trans (map_zero b.repr).symm)
  obtain ⟨i, hi⟩ := hne
  exact ⟨b.coord i, hi⟩

/-! ### Character Orthogonality and Isotypic Projections -/

private theorem sum_charVal_eq_zero_of_ne {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    {ζ : K} (hpow : ζ ^ p = 1) (hord : orderOf ζ = p)
    {G : Type*} [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
    {χ : G →ₗ[ZMod p] ZMod p} (hχ : χ ≠ 0) :
    ∑ τ : G, charVal ζ (χ τ) = 0 := by
  have hex : ∃ τ₀ : G, χ τ₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hχ (LinearMap.ext hall)
  obtain ⟨τ₀, hτ₀⟩ := hex
  have hshift : ∑ τ : G, charVal ζ (χ τ) =
      charVal ζ (χ τ₀) * ∑ τ : G, charVal ζ (χ τ) := by
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.addLeft τ₀) _ _ fun τ ↦ ?_).symm
    change charVal ζ (χ τ₀) * charVal ζ (χ τ) = charVal ζ (χ (τ₀ + τ))
    rw [map_add, charVal_add hpow]
  have hmul : (charVal ζ (χ τ₀) - 1) * ∑ τ : G, charVal ζ (χ τ) = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (charVal_ne_one hord hτ₀))

private theorem sum_dual_charVal_eq_zero_of_ne {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    {ζ : K} (hpow : ζ ^ p = 1) (hord : orderOf ζ = p)
    {G : Type*} [AddCommGroup G] [Module (ZMod p) G]
    [Fintype (G →ₗ[ZMod p] ZMod p)]
    {τ : G} (hτ : τ ≠ 0) :
    ∑ χ : G →ₗ[ZMod p] ZMod p, charVal ζ (-χ τ) = 0 := by
  obtain ⟨χ₀, hχ₀⟩ := exists_dual_ne_zero (p := p) hτ
  have hshift : ∑ χ : G →ₗ[ZMod p] ZMod p, charVal ζ (-χ τ) =
      charVal ζ (-χ₀ τ) * ∑ χ : G →ₗ[ZMod p] ZMod p, charVal ζ (-χ τ) := by
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.addLeft χ₀) _ _ fun χ ↦ ?_).symm
    change charVal ζ (-χ₀ τ) * charVal ζ (-χ τ) = charVal ζ (-(χ₀ + χ) τ)
    simp only [LinearMap.add_apply, neg_add, charVal_add hpow]
  have hmul : (charVal ζ (-χ₀ τ) - 1) * ∑ χ : G →ₗ[ZMod p] ZMod p, charVal ζ (-χ τ) = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left
    (sub_ne_zero.mpr (charVal_ne_one hord (neg_ne_zero.mpr hχ₀)))

/-- An additive group action of `G` on an index type `S`. -/
@[ext]
structure FiniteGroupAction (G S : Type*) [AddCommGroup G] where
  /-- Action map `G → S → S`. -/
  act : G → S → S
  /-- Zero acts trivially. -/
  act_zero : ∀ s, act 0 s = s
  /-- Action respects addition. -/
  act_add : ∀ g₁ g₂ s, act (g₁ + g₂) s = act g₁ (act g₂ s)

/-- Acting by `-g` cancels acting by `g`. -/
theorem FiniteGroupAction.act_neg_cancel {G S : Type*} [AddCommGroup G]
    (A : FiniteGroupAction G S) (g : G) (s : S) : A.act (-g) (A.act g s) = s := by
  rw [← A.act_add, neg_add_cancel, A.act_zero]

/-- Acting by `g` cancels acting by `-g`. -/
theorem FiniteGroupAction.act_cancel_neg {G S : Type*} [AddCommGroup G]
    (A : FiniteGroupAction G S) (g : G) (s : S) : A.act g (A.act (-g) s) = s := by
  rw [← A.act_add, add_neg_cancel, A.act_zero]

/-- Permutation operator `(P_g v)(s) = v(act (-g) s)` on `S → K`. -/
def permLin {G S K : Type*} [AddCommGroup G] [Field K] (A : FiniteGroupAction G S) (g : G) :
    (S → K) →ₗ[K] (S → K) where
  toFun v s := v (A.act (-g) s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation formula for `permLin`. -/
theorem permLin_apply {G S K : Type*} [AddCommGroup G] [Field K]
    (A : FiniteGroupAction G S) (g : G) (v : S → K) (s : S) :
    permLin A g v s = v (A.act (-g) s) := by
  unfold permLin; rfl

/-- Composition law for `permLin`. -/
theorem permLin_comp {G S K : Type*} [AddCommGroup G] [Field K]
    (A : FiniteGroupAction G S) (g₁ g₂ : G) :
    (permLin (K := K) A g₁).comp (permLin A g₂) = permLin A (g₁ + g₂) := by
  ext v s
  simp only [LinearMap.comp_apply, permLin_apply, ← A.act_add, neg_add, add_comm]

/-- Action of `permLin` on standard basis indicator vectors. -/
theorem permLin_single {G S K : Type*} [AddCommGroup G] [Field K] [DecidableEq S]
    (A : FiniteGroupAction G S) (g : G) (s : S) :
    permLin (K := K) A g (Pi.single s (1 : K)) = Pi.single (A.act g s) (1 : K) := by
  ext s'
  simp only [permLin_apply, Pi.single_apply]
  have hiff : A.act (-g) s' = s ↔ s' = A.act g s :=
    ⟨fun h ↦ by rw [← h, A.act_cancel_neg], fun h ↦ by rw [h, A.act_neg_cancel]⟩
  exact if_congr hiff rfl rfl

/-- Isotypic projection `charProj ζ A χ : (S → K) →ₗ[K] (S → K)` onto the `χ`-eigenspace. -/
noncomputable def charProj {p : ℕ} {G S K : Type*} [AddCommGroup G] [Module (ZMod p) G]
    [Fintype G] [Field K] (ζ : K) (A : FiniteGroupAction G S)
    (χ : G →ₗ[ZMod p] ZMod p) : (S → K) →ₗ[K] (S → K) :=
  ((Fintype.card G : K)⁻¹) • ∑ τ : G, charVal ζ (-χ τ) • permLin (K := K) A τ

/-- Pointwise evaluation formula for `charProj`. -/
theorem charProj_apply {p : ℕ} {G S K : Type*} [AddCommGroup G] [Module (ZMod p) G]
    [Fintype G] [Field K] (ζ : K) (A : FiniteGroupAction G S)
    (χ : G →ₗ[ZMod p] ZMod p) (v : S → K) (s : S) :
    charProj ζ A χ v s =
      (Fintype.card G : K)⁻¹ * ∑ τ : G, charVal ζ (-χ τ) * v (A.act (-τ) s) := by
  simp [charProj, permLin_apply]

/-- Left eigen-action of `permLin` on `charProj`. -/
theorem permLin_comp_charProj {p : ℕ} [Fact p.Prime] {G S K : Type*} [AddCommGroup G]
    [Module (ZMod p) G] [Fintype G] [Field K] {ζ : K} (hpow : ζ ^ p = 1)
    (A : FiniteGroupAction G S) (χ : G →ₗ[ZMod p] ZMod p) (g : G) :
    (permLin (K := K) A g).comp (charProj ζ A χ) = charVal ζ (χ g) • charProj ζ A χ := by
  ext v s
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    permLin_apply, charProj_apply]
  rw [← mul_assoc, mul_comm (charVal ζ (χ g)), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine (Fintype.sum_equiv (Equiv.addLeft (-g)) _ _ fun τ ↦ ?_).symm
  change charVal ζ (χ g) * (charVal ζ (-χ τ) * v (A.act (-τ) s)) =
    charVal ζ (-χ (-g + τ)) * v (A.act (-(-g + τ)) (A.act (-g) s))
  rw [← mul_assoc, ← charVal_add hpow, ← A.act_add]
  congr 2
  · rw [map_add, map_neg]; abel
  · congr 1; abel

/-- Right eigen-action of `permLin` on `charProj`. -/
theorem charProj_comp_permLin {p : ℕ} [Fact p.Prime] {G S K : Type*} [AddCommGroup G]
    [Module (ZMod p) G] [Fintype G] [Field K] {ζ : K} (hpow : ζ ^ p = 1)
    (A : FiniteGroupAction G S) (χ : G →ₗ[ZMod p] ZMod p) (g : G) :
    (charProj ζ A χ).comp (permLin (K := K) A g) = charVal ζ (χ g) • charProj ζ A χ := by
  ext v s
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    charProj_apply, permLin_apply]
  rw [← mul_assoc, mul_comm (charVal ζ (χ g)), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine (Fintype.sum_equiv (Equiv.addLeft (-g)) _ _ fun τ ↦ ?_).symm
  change charVal ζ (χ g) * (charVal ζ (-χ τ) * v (A.act (-τ) s)) =
    charVal ζ (-χ (-g + τ)) * v (A.act (-g) (A.act (-(-g + τ)) s))
  rw [← mul_assoc, ← charVal_add hpow, ← A.act_add]
  congr 2
  · rw [map_add, map_neg]; abel
  · congr 1; abel

/-- Orthogonality and idempotence of the isotypic projections `charProj`. -/
theorem charProj_comp_charProj {p : ℕ} [Fact p.Prime] {G S K : Type*} [AddCommGroup G]
    [Module (ZMod p) G] [Fintype G] [Field K] {ζ : K} (hpow : ζ ^ p = 1) (hord : orderOf ζ = p)
    (hcard : (Fintype.card G : K) ≠ 0) (A : FiniteGroupAction G S)
    (χ₁ χ₂ : G →ₗ[ZMod p] ZMod p) :
    let _ : Decidable (χ₁ = χ₂) := Classical.dec _
    (charProj ζ A χ₁).comp (charProj ζ A χ₂) = if χ₁ = χ₂ then charProj ζ A χ₁ else 0 := by
  classical
  dsimp only
  ext v s
  have hstep : ((charProj ζ A χ₁).comp (charProj ζ A χ₂)) v s =
      ((Fintype.card G : K)⁻¹ * ∑ τ : G, charVal ζ ((χ₂ - χ₁) τ)) * charProj ζ A χ₂ v s := by
    have h1 : ((charProj ζ A χ₁).comp (charProj ζ A χ₂)) v s =
        (Fintype.card G : K)⁻¹ * ∑ τ : G,
          charVal ζ (-χ₁ τ) * ((permLin (K := K) A τ).comp (charProj ζ A χ₂)) v s := by
      simp [charProj, permLin_apply]
    rw [h1]
    simp_rw [permLin_comp_charProj hpow A χ₂]
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Finset.sum_mul]
    congr 2
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [← charVal_add hpow]
    congr 1
    simp [sub_eq_add_neg, add_comm]
  rw [hstep]
  split_ifs with hEq
  · subst hEq
    simp [charVal_zero, hcard]
  · have hne : χ₂ - χ₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hEq)
    rw [sum_charVal_eq_zero_of_ne hpow hord hne]
    simp

/-- Resolution of the identity into isotypic projections `charProj`. -/
theorem sum_charProj_apply {p : ℕ} [Fact p.Prime] {G S K : Type*} [AddCommGroup G]
    [Module (ZMod p) G] [Fintype G] [Fintype (G →ₗ[ZMod p] ZMod p)] [Field K]
    {ζ : K} (hpow : ζ ^ p = 1) (hord : orderOf ζ = p)
    (hcard : (Fintype.card G : K) ≠ 0) (A : FiniteGroupAction G S) (v : S → K) :
    ∑ χ : G →ₗ[ZMod p] ZMod p, charProj ζ A χ v = v := by
  classical
  ext s
  simp only [Finset.sum_apply, charProj_apply]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ τ : G,
      ∑ χ : G →ₗ[ZMod p] ZMod p, charVal ζ (-χ τ) * v (A.act (-τ) s) =
        if τ = 0 then (Fintype.card G : K) * v s else 0 := by
    intro τ
    rw [← Finset.sum_mul]
    split_ifs with h0
    · subst h0
      simp only [map_zero, neg_zero, charVal_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, A.act_zero]
      obtain ⟨_, _, hcardDual⟩ := card_zmod_space_eq_pow (p := p) (G := G)
      rw [← Nat.card_eq_fintype_card, hcardDual]
    · rw [sum_dual_charVal_eq_zero_of_ne hpow hord h0, zero_mul]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq' Finset.univ (0 : G)]
  simp [hcard]

/-- Any `G`-invariant matrix commutes with the isotypic projections `charProj`. -/
theorem mulVecLin_comp_charProj {p : ℕ} [Fact p.Prime] {G I J K : Type*} [AddCommGroup G]
    [Module (ZMod p) G] [Fintype G] [Fintype J] [Field K] (ζ : K)
    (AI : FiniteGroupAction G I) (AJ : FiniteGroupAction G J)
    (M : Matrix I J K) (hM : ∀ g i j, M (AI.act g i) (AJ.act g j) = M i j)
    (χ : G →ₗ[ZMod p] ZMod p) :
    M.mulVecLin.comp (charProj ζ AJ χ) = (charProj ζ AI χ).comp M.mulVecLin := by
  have hcomm : ∀ g : G, M.mulVecLin.comp (permLin (K := K) AJ g) =
      (permLin (K := K) AI g).comp M.mulVecLin := by
    intro g
    ext v i
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      permLin_apply]
    let e : J ≃ J :=
      { toFun := AJ.act g
        invFun := AJ.act (-g)
        left_inv := AJ.act_neg_cancel g
        right_inv := AJ.act_cancel_neg g }
    refine (Fintype.sum_equiv e _ _ fun j ↦ ?_).symm
    change M (AI.act (-g) i) j * v j = M i (AJ.act g j) * v (AJ.act (-g) (AJ.act g j))
    rw [AJ.act_neg_cancel]
    congr 1
    have h1 := hM (-g) i (AJ.act g j)
    rw [AJ.act_neg_cancel] at h1
    exact h1
  ext v i
  simp only [charProj, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hc := LinearMap.congr_fun (hcomm τ) v
  simp only [LinearMap.comp_apply] at hc
  rw [congrFun hc i]

/-! ### Rank Decomposition and Intertwiner Theorem -/

/-- The `χ`-isotypic piece of `LinearMap.range M.mulVecLin`. -/
private noncomputable def rangeCharSub {p : ℕ} {G I J K : Type*} [AddCommGroup G]
    [Module (ZMod p) G] [Fintype G] [Fintype J] [Field K] (ζ : K)
    (AI : FiniteGroupAction G I) (M : Matrix I J K) (χ : G →ₗ[ZMod p] ZMod p) :
    Submodule K (LinearMap.range M.mulVecLin) :=
  (LinearMap.range (charProj ζ AI χ)).comap (LinearMap.range M.mulVecLin).subtype

private theorem finrank_eq_sum_finrank_of_isInternal {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] [Fintype ι] [DecidableEq ι]
    {S : ι → Submodule K V} (h : DirectSum.IsInternal S) :
    Module.finrank K V = ∑ i : ι, Module.finrank K (S i) := by
  let e1 : (⨁ i, S i) ≃ₗ[K] V := LinearEquiv.ofBijective (DirectSum.coeLinearMap S) h
  let e2 : (⨁ i, S i) ≃ₗ[K] (∀ i, S i) :=
    DirectSum.linearEquivFunOnFintype K ι (fun i ↦ S i)
  exact (e1.symm.trans e2).finrank_eq.trans (Module.finrank_pi_fintype K)

private theorem finrank_range_eq_sum_char {p : ℕ} [Fact p.Prime] {G I J K : Type*}
    [AddCommGroup G] [Module (ZMod p) G] [Fintype G] [Fintype (G →ₗ[ZMod p] ZMod p)]
    [Finite I] [Fintype J] [Field K]
    {ζ : K} (hpow : ζ ^ p = 1) (hord : orderOf ζ = p)
    (hcard : (Fintype.card G : K) ≠ 0)
    (AI : FiniteGroupAction G I) (AJ : FiniteGroupAction G J)
    (M : Matrix I J K) (hM : ∀ g i j, M (AI.act g i) (AJ.act g j) = M i j) :
    Module.finrank K (LinearMap.range M.mulVecLin) =
      ∑ χ : G →ₗ[ZMod p] ZMod p, Module.finrank K (rangeCharSub (p := p) ζ AI M χ) := by
  classical
  have hint : DirectSum.IsInternal (rangeCharSub (p := p) ζ AI M) := by
    refine ⟨?_, ?_⟩
    · intro f₁ f₂ hEq
      have hsum : ∀ f : DirectSum (G →ₗ[ZMod p] ZMod p) (fun χ ↦ rangeCharSub (p := p) ζ AI M χ),
          ∑ χ : G →ₗ[ZMod p] ZMod p, ((f χ : LinearMap.range M.mulVecLin) : I → K) =
            (DirectSum.coeAddMonoidHom (rangeCharSub (p := p) ζ AI M) f : I → K) := fun f ↦ by
        have hdecomp : f = ∑ χ : G →ₗ[ZMod p] ZMod p,
            DirectSum.of (fun χ ↦ rangeCharSub (p := p) ζ AI M χ) χ (f χ) := by
          conv_lhs => rw [← DirectSum.sum_support_of f]
          exact Finset.sum_subset (Finset.subset_univ _) fun χ _ hnot ↦ by
            have hz : f χ = 0 := DFinsupp.notMem_support_iff.mp hnot
            rw [hz, map_zero]
        conv_rhs => rw [hdecomp]
        simp [map_sum, DirectSum.coeAddMonoidHom_of]
      have hproj_eq : ∀ f : DirectSum (G →ₗ[ZMod p] ZMod p)
            (fun χ ↦ rangeCharSub (p := p) ζ AI M χ), ∀ χ₀,
          charProj ζ AI χ₀ (DirectSum.coeAddMonoidHom (rangeCharSub (p := p) ζ AI M) f : I → K) =
            ((f χ₀ : LinearMap.range M.mulVecLin) : I → K) := fun f χ₀ ↦ by
        rw [← hsum f, map_sum]
        have hterm : ∀ χ : G →ₗ[ZMod p] ZMod p,
            charProj ζ AI χ₀ ((f χ : LinearMap.range M.mulVecLin) : I → K) =
              if χ = χ₀ then ((f χ₀ : LinearMap.range M.mulVecLin) : I → K) else 0 := by
          intro χ
          obtain ⟨u, hu⟩ := (f χ).2
          have hu' : charProj ζ AI χ u = ((f χ : LinearMap.range M.mulVecLin) : I → K) := hu
          have hcomp := LinearMap.congr_fun (charProj_comp_charProj hpow hord hcard AI χ₀ χ) u
          rw [LinearMap.comp_apply, hu'] at hcomp
          rw [hcomp]
          by_cases h : χ = χ₀
          · subst h; simpa using hu'
          · have h' : χ₀ ≠ χ := Ne.symm h
            simp [h, h']
        simp_rw [hterm]
        rw [Finset.sum_ite_eq' Finset.univ χ₀]
        simp
      apply DFinsupp.ext
      intro χ₀
      apply Subtype.ext
      apply Subtype.ext
      rw [← hproj_eq f₁ χ₀, ← hproj_eq f₂ χ₀, hEq]
    · intro y
      obtain ⟨x, hx⟩ := y.2
      let f : DirectSum (G →ₗ[ZMod p] ZMod p) (fun χ ↦ rangeCharSub (p := p) ζ AI M χ) :=
        ∑ χ : G →ₗ[ZMod p] ZMod p, DirectSum.of (fun χ ↦ rangeCharSub (p := p) ζ AI M χ) χ
          ⟨⟨charProj ζ AI χ y.1, by
              rw [← hx]
              have hc := LinearMap.congr_fun (mulVecLin_comp_charProj ζ AI AJ M hM χ) x
              exact ⟨charProj ζ AJ χ x, hc⟩⟩,
            ⟨y.1, rfl⟩⟩
      refine ⟨f, Subtype.ext ?_⟩
      simp only [f, map_sum, DirectSum.coeAddMonoidHom_of, Submodule.coe_sum]
      exact sum_charProj_apply hpow hord hcard AI y.1
  exact finrank_eq_sum_finrank_of_isInternal hint

/-- **Character-Eigenspace Intertwiner Rank Equality**: Let `p ≠ q` be primes,
`K = ZModSplitField p q`, `ζ ∈ K` a primitive `p`-th root of unity, and `G` a finite `ZMod p`-space
acting on finite index sets `I₀, J₀` and `I₁, J₁`. If `M₀ : Matrix I₀ J₀ (ZMod q)` and
`M₁ : Matrix I₁ J₁ (ZMod q)` are `G`-invariant, and for every character `χ : G →ₗ[ZMod p] ZMod p`
such that `charProj ζ AI₀ χ ≠ 0` or `charProj ζ AI₁ χ ≠ 0` there exist linear maps intertwining
`M₀` and `M₁` on the `χ`-isotypic components, then `M₀.rank = M₁.rank`. -/
theorem matrix_rank_eq_of_char_intertwiner {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) {ζ : ZModSplitField p q} (hpow : ζ ^ p = 1) (hord : orderOf ζ = p)
    {G I₀ J₀ I₁ J₁ : Type*} [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
    [Finite I₀] [Fintype J₀] [Finite I₁] [Fintype J₁]
    (AI₀ : FiniteGroupAction G I₀) (AJ₀ : FiniteGroupAction G J₀)
    (AI₁ : FiniteGroupAction G I₁) (AJ₁ : FiniteGroupAction G J₁)
    (M₀ : Matrix I₀ J₀ (ZMod q)) (M₁ : Matrix I₁ J₁ (ZMod q))
    (hM₀ : ∀ g i j, M₀ (AI₀.act g i) (AJ₀.act g j) = M₀ i j)
    (hM₁ : ∀ g i j, M₁ (AI₁.act g i) (AJ₁.act g j) = M₁ i j)
    (hinter : ∀ χ : G →ₗ[ZMod p] ZMod p,
      ((∃ i : I₀, charProj ζ AI₀ χ (let _ := Classical.decEq I₀; Pi.single i 1) ≠ 0) ∨
       (∃ i : I₁, charProj ζ AI₁ χ (let _ := Classical.decEq I₁; Pi.single i 1) ≠ 0)) →
      ∃ (TI : (I₀ → ZModSplitField p q) →ₗ[ZModSplitField p q] (I₁ → ZModSplitField p q))
        (TIinv : (I₁ → ZModSplitField p q) →ₗ[ZModSplitField p q] (I₀ → ZModSplitField p q))
        (TJ : (J₀ → ZModSplitField p q) →ₗ[ZModSplitField p q] (J₁ → ZModSplitField p q))
        (TJinv : (J₁ → ZModSplitField p q) →ₗ[ZModSplitField p q] (J₀ → ZModSplitField p q)),
        TIinv.comp TI = charProj ζ AI₀ χ ∧
        TI.comp TIinv = charProj ζ AI₁ χ ∧
        (charProj ζ AI₁ χ).comp TI = TI ∧
        (charProj ζ AI₀ χ).comp TIinv = TIinv ∧
        TI.comp (M₀.map (algebraMap (ZMod q) (ZModSplitField p q))).mulVecLin =
          (M₁.map (algebraMap (ZMod q) (ZModSplitField p q))).mulVecLin.comp TJ ∧
        TIinv.comp (M₁.map (algebraMap (ZMod q) (ZModSplitField p q))).mulVecLin =
          (M₀.map (algebraMap (ZMod q) (ZModSplitField p q))).mulVecLin.comp TJinv) :
    M₀.rank = M₁.rank := by
  classical
  let _ : Fintype I₀ := Fintype.ofFinite I₀
  let _ : Fintype I₁ := Fintype.ofFinite I₁
  let K := ZModSplitField p q
  let emb : ZMod q →+* K := algebraMap (ZMod q) K
  let M₀K : Matrix I₀ J₀ K := M₀.map emb
  let M₁K : Matrix I₁ J₁ K := M₁.map emb
  have hr0 : M₀.rank = Module.finrank K (LinearMap.range M₀K.mulVecLin) := by
    rw [← Matrix.rank_map_of_field emb M₀, Matrix.rank_eq_finrank_range_toLin M₀K
      (Pi.basisFun K I₀) (Pi.basisFun K J₀)]
    rfl
  have hr1 : M₁.rank = Module.finrank K (LinearMap.range M₁K.mulVecLin) := by
    rw [← Matrix.rank_map_of_field emb M₁, Matrix.rank_eq_finrank_range_toLin M₁K
      (Pi.basisFun K I₁) (Pi.basisFun K J₁)]
    rfl
  have hM₀K : ∀ g i j, M₀K (AI₀.act g i) (AJ₀.act g j) = M₀K i j := fun g i j ↦ by
    simp [M₀K, hM₀ g i j]
  have hM₁K : ∀ g i j, M₁K (AI₁.act g i) (AJ₁.act g j) = M₁K i j := fun g i j ↦ by
    simp [M₁K, hM₁ g i j]
  have hcard : (Fintype.card G : K) ≠ 0 := card_zmod_space_ne_zero_in_split hpq
  have _ : Finite (G →ₗ[ZMod p] ZMod p) :=
    Finite.of_injective (fun f : G →ₗ[ZMod p] ZMod p ↦ (f : G → ZMod p)) DFunLike.coe_injective
  let _ : Fintype (G →ₗ[ZMod p] ZMod p) := Fintype.ofFinite _
  rw [hr0, hr1, finrank_range_eq_sum_char hpow hord hcard AI₀ AJ₀ M₀K hM₀K,
    finrank_range_eq_sum_char hpow hord hcard AI₁ AJ₁ M₁K hM₁K]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  by_cases hne :
      (∃ i : I₀, charProj ζ AI₀ χ (let _ := Classical.decEq I₀; Pi.single i 1) ≠ 0) ∨
      (∃ i : I₁, charProj ζ AI₁ χ (let _ := Classical.decEq I₁; Pi.single i 1) ≠ 0)
  · obtain ⟨TI, TIinv, TJ, TJinv, hlinv, hrinv, hTI_img, hTIinv_img, hint01, hint10⟩ :=
      hinter χ hne
    have hmem1 : ∀ y : rangeCharSub ζ AI₀ M₀K χ,
        TI y.1.1 ∈ LinearMap.range M₁K.mulVecLin ∧
        TI y.1.1 ∈ LinearMap.range (charProj ζ AI₁ χ) := by
      intro y
      obtain ⟨x, hx⟩ := y.1.2
      refine ⟨⟨TJ x, ?_⟩, ⟨TI y.1.1, LinearMap.congr_fun hTI_img y.1.1⟩⟩
      have h1 := LinearMap.congr_fun hint01 x
      simp only [LinearMap.comp_apply] at h1
      rw [← h1, hx]
    have hmem0 : ∀ z : rangeCharSub ζ AI₁ M₁K χ,
        TIinv z.1.1 ∈ LinearMap.range M₀K.mulVecLin ∧
        TIinv z.1.1 ∈ LinearMap.range (charProj ζ AI₀ χ) := by
      intro z
      obtain ⟨x, hx⟩ := z.1.2
      refine ⟨⟨TJinv x, ?_⟩, ⟨TIinv z.1.1, LinearMap.congr_fun hTIinv_img z.1.1⟩⟩
      have h1 := LinearMap.congr_fun hint10 x
      simp only [LinearMap.comp_apply] at h1
      rw [← h1, hx]
    have hfix0 : ∀ v : I₀ → K, v ∈ LinearMap.range (charProj ζ AI₀ χ) →
        charProj ζ AI₀ χ v = v := by
      rintro v ⟨u, rfl⟩
      have hc := LinearMap.congr_fun (charProj_comp_charProj hpow hord hcard AI₀ χ χ) u
      simpa using hc
    have hfix1 : ∀ v : I₁ → K, v ∈ LinearMap.range (charProj ζ AI₁ χ) →
        charProj ζ AI₁ χ v = v := by
      rintro v ⟨u, rfl⟩
      have hc := LinearMap.congr_fun (charProj_comp_charProj hpow hord hcard AI₁ χ χ) u
      simpa using hc
    let e : rangeCharSub ζ AI₀ M₀K χ ≃ₗ[K] rangeCharSub ζ AI₁ M₁K χ :=
      { toFun := fun y ↦ ⟨⟨TI y.1.1, (hmem1 y).1⟩, (hmem1 y).2⟩
        invFun := fun z ↦ ⟨⟨TIinv z.1.1, (hmem0 z).1⟩, (hmem0 z).2⟩
        map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (map_add TI _ _))
        map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext (map_smul TI _ _))
        left_inv := fun y ↦ Subtype.ext (Subtype.ext <| by
          have hc := LinearMap.congr_fun hlinv y.1.1
          simpa [hfix0 y.1.1 y.2] using hc)
        right_inv := fun z ↦ Subtype.ext (Subtype.ext <| by
          have hc := LinearMap.congr_fun hrinv z.1.1
          simpa [hfix1 z.1.1 z.2] using hc) }
    exact e.finrank_eq
  · push Not at hne
    have hzero0 : ∀ v : I₀ → K, charProj ζ AI₀ χ v = 0 := fun v ↦ by
      have hv : v = ∑ i : I₀, v i • (let _ := Classical.decEq I₀; Pi.single i (1 : K)) := by
        ext j
        simp [Pi.single_apply]
      rw [hv, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smul, hne.1 i, smul_zero]
    have hzero1 : ∀ v : I₁ → K, charProj ζ AI₁ χ v = 0 := fun v ↦ by
      have hv : v = ∑ i : I₁, v i • (let _ := Classical.decEq I₁; Pi.single i (1 : K)) := by
        ext j
        simp [Pi.single_apply]
      rw [hv, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smul, hne.2 i, smul_zero]
    have hsub0 : Subsingleton (rangeCharSub ζ AI₀ M₀K χ) := ⟨fun a b ↦ by
      apply Subtype.ext; apply Subtype.ext
      obtain ⟨ua, hua⟩ := a.2
      obtain ⟨ub, hub⟩ := b.2
      change M₀K.mulVecLin.range.subtype a.1 = M₀K.mulVecLin.range.subtype b.1
      rw [← hua, ← hub, hzero0 ua, hzero0 ub]⟩
    have hsub1 : Subsingleton (rangeCharSub ζ AI₁ M₁K χ) := ⟨fun a b ↦ by
      apply Subtype.ext; apply Subtype.ext
      obtain ⟨ua, hua⟩ := a.2
      obtain ⟨ub, hub⟩ := b.2
      change M₁K.mulVecLin.range.subtype a.1 = M₁K.mulVecLin.range.subtype b.1
      rw [← hua, ← hub, hzero1 ua, hzero1 ub]⟩
    rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]

end CslibFrontier
