module

public import Cslib.Computability.Circuit.Basic
public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import CslibFrontier.Foundations.BooleanAnalysis.BooleanQuotient
public import CslibFrontier.Foundations.Data.MvPolynomial.PartialDerivatives
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Matrix.Permanent

import Cslib.Computability.Circuit.Program
import Cslib.Computability.Circuit.Wire
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Shifted Partial Derivatives for Arithmetic Circuits and the Permanent

This module develops classical and multilinear (Boolean-quotient) shifted partial derivative
complexity measures for multivariate polynomials, together with general arithmetic-circuit upper
bounds and permanent high-order derivative lower bounds over arbitrary fields.

## Main definitions

* `stdMonomialIdx`: exponent vectors of total degree at most `D`, counted by stars-and-bars.
* `stdSPDPSpace`, `stdSPDPRank`: the classical shifted partial derivative space
  `span_F { m · ∂_α p : deg(m) ≤ ℓ, |α| = κ }` and its vector-space dimension.
* `subsetExponents`, `mlMonomial`, `multilinearReduce`: squarefree monomials and canonical
  multilinear reduction modulo the Boolean ideal `⟨xᵢ² - xᵢ⟩`.
* `setPDeriv`: squarefree mixed partial derivative `∏_{i ∈ S} ∂_{xᵢ}`.
* `spdpSpace`, `spdpRank`: the multilinear shifted partial derivative space modulo `⟨xᵢ² - xᵢ⟩`
  and its dimension.
* `permPoly`: the `n × n` permanent polynomial in `Fin n × Fin n` variables.

## Main results

* `card_stdMonomialIdx`: `|stdMonomialIdx σ D| = choose(|σ| + D, D)`.
* `spdpRank_le_stdSPDPRank`: multilinear SPDP rank is bounded above by classical SPD dimension.
* `stdSPDPRank_mono_shift`, `spdpRank_mono_shift`: monotonicity in the shift degree bound `ℓ`.
* `stdSPDPRank_perm_invariant`: variable-permutation invariance of classical SPD dimension.
* `finrank_partialDerivatives_circuit_le`: every arithmetic circuit `c` over any field `K` has
  order-`κ` partial-derivative rank at most `(c.size + 1) ^ (6 * κ)` (proved unconditionally in
  every characteristic via the formal gate-to-gate sensitivity algebra).
* `stdSPDPRank_circuit_le`, `spdpRank_circuit_le`, `spdpRank_circuit_le_size_pow`: general
  arithmetic-circuit shifted partial derivative upper bounds
  `(c.size + 1) ^ (6 * κ) * choose(n + ℓ, ℓ)`.
* `perm_high_order_der_rank`, `stdSPDPRank_perm_ge`, `perm_genericMatrix_high_order_der_rank`:
  for every field `F` and `n, κ : ℕ`, the `n × n` permanent has order-`κ` partial-derivative rank
  at least `choose(n, κ)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic.ShiftedPartialDerivatives

open MvPolynomial Cslib.Circuits

/-! ### Squarefree monomials and multilinear reduction modulo the Boolean ideal -/

/-- Characteristic exponent vector `1_S : σ →₀ ℕ` of a finite variable subset `S`. -/
noncomputable def subsetExponents {σ : Type*} (S : Finset σ) : σ →₀ ℕ := by
  classical
  exact Finsupp.onFinset S (fun i ↦ if i ∈ S then 1 else 0) (fun _ h ↦ by
    by_contra hi; simp [hi] at h)

theorem subsetExponents_apply {σ : Type*} [DecidableEq σ] (S : Finset σ) (i : σ) :
    subsetExponents S i = if i ∈ S then 1 else 0 := by
  classical
  simp only [subsetExponents, Finsupp.onFinset_apply]
  split_ifs <;> rfl

theorem subsetExponents_injective {σ : Type*} :
    Function.Injective (subsetExponents (σ := σ)) := by
  classical
  intro S T h
  ext i
  have hi := congrArg (fun f : σ →₀ ℕ ↦ f i) h
  simp only [subsetExponents_apply] at hi
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT] at hi ⊢

@[simp] theorem degree_subsetExponents {σ : Type*} (S : Finset σ) :
    (subsetExponents S).degree = S.card := by
  classical
  rw [Finsupp.degree_apply]
  have hsupp : (subsetExponents S).support = S := by
    ext i
    simp [Finsupp.mem_support_iff, subsetExponents_apply]
  rw [hsupp]
  calc ∑ i ∈ S, subsetExponents S i = ∑ _i ∈ S, 1 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [subsetExponents_apply, hi]
    _ = S.card := by simp

private lemma subsetExponents_empty {σ : Type*} :
    subsetExponents (∅ : Finset σ) = 0 := by
  classical
  ext i
  simp [subsetExponents_apply]

private lemma subsetExponents_insert {σ : Type*} [DecidableEq σ] {i : σ} {S : Finset σ}
    (hi : i ∉ S) :
    subsetExponents (insert i S) = subsetExponents S + Finsupp.single i 1 := by
  ext j
  rw [subsetExponents_apply, Finsupp.add_apply, subsetExponents_apply, Finsupp.single_apply]
  by_cases hj : j = i
  · subst hj; simp [hi]
  · simp [hj, Ne.symm hj]

/-- Squarefree multilinear monomial `∏ i ∈ S, X i`. -/
noncomputable def mlMonomial {σ R : Type*} [CommSemiring R] (S : Finset σ) : MvPolynomial σ R :=
  monomial (subsetExponents S) 1

theorem coeff_mlMonomial {σ R : Type*} [CommSemiring R] [DecidableEq σ]
    (S : Finset σ) (s : σ →₀ ℕ) :
    (mlMonomial (R := R) S).coeff s = if subsetExponents S = s then 1 else 0 := by
  simp [mlMonomial, coeff_monomial]

theorem mlMonomial_eq_prod {σ R : Type*} [CommSemiring R] (S : Finset σ) :
    mlMonomial (R := R) S = ∏ i ∈ S, X i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mlMonomial, subsetExponents_empty]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← ih, mlMonomial, mlMonomial, subsetExponents_insert ha,
      add_comm, X, monomial_mul_monomial, one_mul]

@[simp] theorem mlMonomial_empty {σ R : Type*} [CommSemiring R] :
    mlMonomial (R := R) (∅ : Finset σ) = 1 := by
  simp [mlMonomial, subsetExponents_empty]

theorem mlMonomial_mem_restrictDegree {σ R : Type*} [CommSemiring R] (S : Finset σ) :
    mlMonomial (R := R) S ∈ restrictDegree σ R 1 := by
  classical
  rw [mem_restrictDegree]
  intro s hs i
  have hEq : s = subsetExponents S := Finset.mem_singleton.1 (support_monomial_subset hs)
  subst hEq
  rw [subsetExponents_apply]
  split_ifs <;> omega

theorem rename_mlMonomial {σ τ R : Type*} [CommSemiring R] (e : σ ≃ τ) (S : Finset σ) :
    rename e (mlMonomial (R := R) S) = mlMonomial (S.map e.toEmbedding) := by
  rw [mlMonomial_eq_prod, mlMonomial_eq_prod, map_prod, Finset.prod_map]
  simp

/-- Canonical multilinear reduction modulo the Boolean ideal `⟨xᵢ² - xᵢ⟩`. -/
noncomputable def multilinearReduce {σ R : Type*} [CommRing R] [Finite σ] :
    MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  letI : Fintype σ := Fintype.ofFinite σ
  (restrictDegree σ R 1).subtype.comp
    ((Cslib.BitString.restrictDegreeOneQuotientEquiv σ R).symm.toLinearMap.comp
      (Ideal.Quotient.mkₐ R (Cslib.BitString.boolIdeal σ R)).toLinearMap)

theorem multilinearReduce_mem_restrictDegree {σ R : Type*} [CommRing R] [Finite σ]
    (p : MvPolynomial σ R) :
    multilinearReduce p ∈ restrictDegree σ R 1 := by
  let _ : Fintype σ := Fintype.ofFinite σ
  exact ((Cslib.BitString.restrictDegreeOneQuotientEquiv σ R).symm
    (Ideal.Quotient.mk (Cslib.BitString.boolIdeal σ R) p)).2

theorem eval_bitPoint_multilinearReduce {σ R : Type*} [CommRing R] [Finite σ]
    (p : MvPolynomial σ R) (x : σ → Bool) :
    eval (Cslib.BitString.bitPoint x) (multilinearReduce p) =
      eval (Cslib.BitString.bitPoint x) p := by
  let _ : Fintype σ := Fintype.ofFinite σ
  change eval (Cslib.BitString.bitPoint x)
      (((Cslib.BitString.restrictDegreeOneQuotientEquiv σ R).symm
        (Ideal.Quotient.mk (Cslib.BitString.boolIdeal σ R) p) : restrictDegree σ R 1) :
        MvPolynomial σ R) = _
  rw [Cslib.BitString.eval_coe_restrictDegreeOneQuotientEquiv_symm,
    Cslib.BitString.boolQuotientAlgEquiv_mk]

theorem multilinearReduce_eq_self {σ R : Type*} [CommRing R] [Finite σ]
    {p : MvPolynomial σ R} (hp : p ∈ restrictDegree σ R 1) :
    multilinearReduce p = p :=
  Cslib.BitString.eq_of_mem_restrictDegree_of_forall_eval_bitPoint
    (multilinearReduce_mem_restrictDegree p) hp (eval_bitPoint_multilinearReduce p)

theorem multilinearReduce_rename {σ τ R : Type*} [CommRing R] [Finite σ] [Finite τ]
    (e : σ ≃ τ) (p : MvPolynomial σ R) :
    rename e (multilinearReduce p) = multilinearReduce (rename e p) := by
  classical
  have hml : rename e (multilinearReduce p) ∈ restrictDegree τ R 1 := by
    rw [mem_restrictDegree]
    intro t ht j
    rw [support_rename_of_injective e.injective, Finset.mem_image] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    rw [Finsupp.mapDomain_equiv_apply]
    exact (mem_restrictDegree _ _ _).1 (multilinearReduce_mem_restrictDegree p) s hs (e.symm j)
  refine Cslib.BitString.eq_of_mem_restrictDegree_of_forall_eval_bitPoint
    hml (multilinearReduce_mem_restrictDegree _) fun y ↦ ?_
  rw [eval_bitPoint_multilinearReduce, eval_rename, eval_rename]
  exact eval_bitPoint_multilinearReduce p (y ∘ e)

/-! ### Squarefree mixed partial derivatives -/

/-- Squarefree mixed partial derivative `∏_{i ∈ S} ∂_{xᵢ}`. -/
noncomputable def setPDeriv {σ R : Type*} [CommSemiring R] (S : Finset σ) :
    Module.End R (MvPolynomial σ R) :=
  S.noncommProd (fun i ↦ (pderiv i).toLinearMap) fun i _ j _ _ ↦
    LinearMap.ext fun p ↦ pderiv_comm i j p

@[simp] theorem setPDeriv_empty {σ R : Type*} [CommSemiring R] :
    setPDeriv (σ := σ) (R := R) (∅ : Finset σ) = 1 :=
  Finset.noncommProd_empty _ _

@[simp] theorem setPDeriv_singleton {σ R : Type*} [CommSemiring R] (i : σ) (p : MvPolynomial σ R) :
    setPDeriv ({i} : Finset σ) p = pderiv i p := by
  simp [setPDeriv]

theorem setPDeriv_insert {σ R : Type*} [CommSemiring R] [DecidableEq σ] {i : σ} {S : Finset σ}
    (hi : i ∉ S) (p : MvPolynomial σ R) :
    setPDeriv (insert i S) p = pderiv i (setPDeriv S p) := by
  let f : σ → Module.End R (MvPolynomial σ R) := fun j ↦ (pderiv j).toLinearMap
  have hcomm : Set.Pairwise (↑(insert i S) : Set σ) (Function.onFun Commute f) :=
    fun a _ b _ _ ↦ LinearMap.ext fun q ↦ pderiv_comm a b q
  have h : (insert i S).noncommProd f hcomm =
      f i * S.noncommProd f (hcomm.mono (Finset.subset_insert i S)) :=
    Finset.noncommProd_insert_of_notMem S i f hcomm hi
  change ((insert i S).noncommProd f hcomm) p = _
  rw [h]
  rfl

theorem coeff_setPDeriv {σ R : Type*} [CommSemiring R] (S : Finset σ) (p : MvPolynomial σ R)
    (m : σ →₀ ℕ) :
    (setPDeriv S p).coeff m =
      p.coeff (m + subsetExponents S) * ∏ i ∈ S, ((m i + 1 : ℕ) : R) := by
  classical
  induction S using Finset.induction_on generalizing m with
  | empty => simp [subsetExponents_empty]
  | insert a s ha ih =>
    rw [setPDeriv_insert ha, coeff_pderiv, ih, subsetExponents_insert ha, Finset.prod_insert ha]
    have hEq : (m + Finsupp.single a 1) + subsetExponents s =
        m + (subsetExponents s + Finsupp.single a 1) := by abel
    rw [hEq]
    have hprod : ∏ i ∈ s, ((((m + Finsupp.single a 1 : σ →₀ ℕ) i) + 1 : ℕ) : R) =
        ∏ i ∈ s, ((m i + 1 : ℕ) : R) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hia, add_zero]
    rw [hprod]
    push_cast
    ring

theorem setPDeriv_mem_restrictDegree {σ R : Type*} [CommSemiring R] (S : Finset σ)
    {p : MvPolynomial σ R} (hp : p ∈ restrictDegree σ R 1) :
    setPDeriv S p ∈ restrictDegree σ R 1 := by
  rw [mem_restrictDegree] at hp ⊢
  intro m hm i
  rw [mem_support_iff, coeff_setPDeriv] at hm
  have hcoeff : p.coeff (m + subsetExponents S) ≠ 0 := left_ne_zero_of_mul hm
  have hle := hp _ (mem_support_iff.2 hcoeff) i
  have hmi : m i ≤ (m + subsetExponents S) i := Nat.le_add_right _ _
  exact hmi.trans hle

theorem setPDeriv_rename {σ τ R : Type*} [CommSemiring R] {f : σ → τ}
    (hf : Function.Injective f) (S : Finset σ) (p : MvPolynomial σ R) :
    setPDeriv (S.map ⟨f, hf⟩) (rename f p) = rename f (setPDeriv S p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hnot : f a ∉ s.map ⟨f, hf⟩ := by
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
      rintro ⟨b, hb, hba⟩
      exact ha (hf hba ▸ hb)
    rw [Finset.map_insert, Function.Embedding.coeFn_mk, setPDeriv_insert hnot, ih,
      setPDeriv_insert ha, pderiv_rename hf]

theorem setPDeriv_eq_iteratedPDeriv {σ R : Type*} [CommSemiring R] {k : ℕ}
    (S : Finset σ) (e : Fin k ≃ S) (p : MvPolynomial σ R) :
    setPDeriv S p = iteratedPDeriv (fun i ↦ (e i : σ)) p := by
  classical
  induction k generalizing S with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.1 (by simpa using Fintype.card_congr e.symm)
    subst hS
    simp
  | succ k ih =>
    let a : σ := (e 0).1
    have haMem : a ∈ S := (e 0).2
    let S' : Finset σ := S.erase a
    have haNot : a ∉ S' := Finset.notMem_erase a S
    have hIns : insert a S' = S := Finset.insert_erase haMem
    let e' : Fin k ≃ S' :=
      { toFun := fun i ↦ ⟨(e i.succ).1, Finset.mem_erase.2
          ⟨fun h ↦ Fin.succ_ne_zero i (e.injective (Subtype.ext h)), (e i.succ).2⟩⟩
        invFun := fun x ↦
          Fin.pred (e.symm ⟨x.1, Finset.mem_of_mem_erase x.2⟩) (fun h0 ↦ by
            have hx : (⟨x.1, Finset.mem_of_mem_erase x.2⟩ : S) = e 0 := by
              rw [← h0, Equiv.apply_symm_apply]
            exact (Finset.mem_erase.1 x.2).1 (congrArg Subtype.val hx))
        left_inv := fun i ↦ by simp
        right_inv := fun x ↦ by apply Subtype.ext; simp }
    have hset : setPDeriv S p = pderiv a (setPDeriv S' p) := by
      rw [← hIns, setPDeriv_insert haNot]
    rw [hset, iteratedPDeriv_succ_apply]
    congr 1
    exact ih S' e'

/-! ### Classical and multilinear shifted partial derivative spaces -/

/-- Index type of all exponent vectors in `σ →₀ ℕ` of total degree at most `D`. -/
abbrev stdMonomialIdx (σ : Type*) (D : ℕ) : Type _ :=
  { s : σ →₀ ℕ // s.degree ≤ D }

/-- Stars-and-bars bijection `stdMonomialIdx σ D ≃ Sym (Option σ) D`. -/
noncomputable def stdMonomialIdxEquivSym (σ : Type*) [Fintype σ] [DecidableEq σ] (D : ℕ) :
    stdMonomialIdx σ D ≃ Sym (Option σ) D where
  toFun s :=
    ⟨(Finset.univ.sum fun i : σ ↦ Multiset.replicate (s.1 i) (some i)) +
      Multiset.replicate (D - s.1.degree) none, by
      have hsum : (Finset.univ.sum fun i : σ ↦ s.1 i) = s.1.degree :=
        (Finsupp.degree_eq_sum s.1).symm
      have hcard : ((Finset.univ.sum fun i : σ ↦
          Multiset.replicate (s.1 i) (some i)) +
          Multiset.replicate (D - s.1.degree) none).card =
          (∑ i : σ, s.1 i) + (D - s.1.degree) := by
        simp [Multiset.card_sum]
      rw [hcard, hsum]
      exact Nat.add_sub_of_le s.2⟩
  invFun m :=
    ⟨Finsupp.equivFunOnFinite.symm (fun i : σ ↦ m.1.count (some i)), by
      have htot : m.1.count none + ∑ i : σ, m.1.count (some i) = D := by
        have hsum : ∑ x : Option σ, m.1.count x = m.1.card := by
          rw [← Multiset.toFinset_sum_count_eq m.1]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_
          exact Multiset.count_eq_zero.2 (by simpa using hy)
        rw [Fintype.sum_option] at hsum
        exact hsum.trans m.2
      rw [Finsupp.degree_eq_sum]
      have hval : (∑ i : σ, (Finsupp.equivFunOnFinite.symm
          (fun j : σ ↦ m.1.count (some j))) i) = ∑ i : σ, m.1.count (some i) := rfl
      rw [hval]
      omega⟩
  left_inv s := by
    ext i
    change ((Finset.univ.sum fun j : σ ↦ Multiset.replicate (s.1 j) (some j)) +
        Multiset.replicate (D - s.1.degree) none).count (some i) = s.1 i
    rw [Multiset.count_add, Multiset.count_replicate,
      ite_eq_right (fun h ↦ (Option.some_ne_none i h.symm).elim), add_zero,
      Multiset.count_sum', Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [Multiset.count_replicate]
      exact ite_eq_right fun h ↦ hji (Option.some_injective _ h)
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  right_inv m := by
    apply Subtype.ext
    rw [Multiset.ext]
    intro x
    cases x with
    | some i =>
      rw [Multiset.count_add, Multiset.count_replicate,
        ite_eq_right (fun h ↦ (Option.some_ne_none i h.symm).elim), add_zero,
        Multiset.count_sum', Finset.sum_eq_single i]
      · rw [Multiset.count_replicate_self]; rfl
      · intro j _ hji
        rw [Multiset.count_replicate]
        exact ite_eq_right fun h ↦ hji (Option.some_injective _ h)
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    | none =>
      have htot : m.1.count none + ∑ i : σ, m.1.count (some i) = D := by
        have hsum : ∑ y : Option σ, m.1.count y = m.1.card := by
          rw [← Multiset.toFinset_sum_count_eq m.1]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_
          exact Multiset.count_eq_zero.2 (by simpa using hy)
        rw [Fintype.sum_option] at hsum
        exact hsum.trans m.2
      have hdeg : (Finsupp.equivFunOnFinite.symm
          (fun i : σ ↦ m.1.count (some i))).degree = ∑ i : σ, m.1.count (some i) := by
        rw [Finsupp.degree_eq_sum]; rfl
      have hsum0 : (∑ i : σ, Multiset.count none
          (Multiset.replicate ((Finsupp.equivFunOnFinite.symm
            (fun j : σ ↦ m.1.count (some j))) i) (some i))) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [Multiset.count_replicate]
        exact ite_eq_right fun h ↦ (Option.some_ne_none i h).elim
      rw [Multiset.count_add, Multiset.count_sum', hsum0, zero_add,
        Multiset.count_replicate_self, hdeg]
      omega

noncomputable instance {σ : Type*} [Fintype σ] [DecidableEq σ] (D : ℕ) :
    Fintype (stdMonomialIdx σ D) :=
  Fintype.ofEquiv (Sym (Option σ) D) (stdMonomialIdxEquivSym σ D).symm

/-- Stars-and-bars count `|stdMonomialIdx σ D| = choose(|σ| + D, D)`. -/
theorem card_stdMonomialIdx {σ : Type*} [Fintype σ] [DecidableEq σ] (D : ℕ) :
    Fintype.card (stdMonomialIdx σ D) = (Fintype.card σ + D).choose D := by
  rw [Fintype.card_congr (stdMonomialIdxEquivSym σ D), Sym.card_sym_eq_choose,
    Fintype.card_option]
  have h : Fintype.card σ + 1 + D - 1 = Fintype.card σ + D := by omega
  rw [h]

/-- Classical unquotiented shifted partial derivative space `SPD_{κ,ℓ}(p)`. -/
noncomputable def stdSPDPSpace {σ F : Type*} [CommSemiring F]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) : Submodule F (MvPolynomial σ F) :=
  Submodule.span F
    { q | ∃ (α : Fin κ → σ) (m : stdMonomialIdx σ ℓ),
      q = monomial m.1 1 * iteratedPDeriv α p }

/-- Dimension of the classical shifted partial derivative space `SPD_{κ,ℓ}(p)`. -/
noncomputable def stdSPDPRank {σ F : Type*} [CommSemiring F]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) : ℕ :=
  Module.finrank F (stdSPDPSpace p κ ℓ)

/-- Multilinear shifted partial derivative space modulo the Boolean ideal `⟨xᵢ² - xᵢ⟩`. -/
noncomputable def spdpSpace {σ F : Type*} [CommRing F] [Finite σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) : Submodule F (MvPolynomial σ F) :=
  Submodule.span F
    { q | ∃ (S : { S : Finset σ // S.card = κ }) (T : { T : Finset σ // T.card ≤ ℓ }),
      q = multilinearReduce (mlMonomial T.1 * setPDeriv S.1 p) }

/-- Dimension of the multilinear shifted partial derivative space modulo `⟨xᵢ² - xᵢ⟩`. -/
noncomputable def spdpRank {σ F : Type*} [CommRing F] [Finite σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) : ℕ :=
  Module.finrank F (spdpSpace p κ ℓ)

theorem finite_stdSPDPSpace {σ F : Type*} [Field F] [Finite σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) : Module.Finite F (stdSPDPSpace p κ ℓ) := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  have hset : { q : MvPolynomial σ F | ∃ (α : Fin κ → σ) (m : stdMonomialIdx σ ℓ),
      q = monomial m.1 1 * iteratedPDeriv α p } =
      Set.range (fun pair : (Fin κ → σ) × stdMonomialIdx σ ℓ ↦
        monomial pair.2.1 1 * iteratedPDeriv pair.1 p) := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_range, Prod.exists]
    exact ⟨fun ⟨α, m, h⟩ ↦ ⟨α, m, h.symm⟩, fun ⟨α, m, h⟩ ↦ ⟨α, m, h.symm⟩⟩
  rw [stdSPDPSpace, hset]
  exact Module.Finite.span_of_finite F (Set.finite_range _)

theorem finite_spdpSpace {σ F : Type*} [Field F] [Finite σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) : Module.Finite F (spdpSpace p κ ℓ) := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  have hset : { q : MvPolynomial σ F |
      ∃ (S : { S : Finset σ // S.card = κ }) (T : { T : Finset σ // T.card ≤ ℓ }),
        q = multilinearReduce (mlMonomial T.1 * setPDeriv S.1 p) } =
      Set.range (fun pair : { S : Finset σ // S.card = κ } × { T : Finset σ // T.card ≤ ℓ } ↦
        multilinearReduce (mlMonomial pair.2.1 * setPDeriv pair.1.1 p)) := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_range, Prod.exists]
    exact ⟨fun ⟨S, T, h⟩ ↦ ⟨S, T, h.symm⟩, fun ⟨S, T, h⟩ ↦ ⟨S, T, h.symm⟩⟩
  rw [spdpSpace, hset]
  exact Module.Finite.span_of_finite F (Set.finite_range _)

/-- Multilinear SPDP rank is at most the classical unquotiented SPD dimension. -/
theorem spdpRank_le_stdSPDPRank {σ F : Type*} [Field F] [Finite σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) : spdpRank p κ ℓ ≤ stdSPDPRank p κ ℓ := by
  have : Module.Finite F (stdSPDPSpace p κ ℓ) := finite_stdSPDPSpace p κ ℓ
  have hle : spdpSpace p κ ℓ ≤ (stdSPDPSpace p κ ℓ).map multilinearReduce := by
    rw [spdpSpace, Submodule.span_le]
    rintro _ ⟨⟨S, hS⟩, ⟨T, hT⟩, rfl⟩
    have hcard : Fintype.card (Fin κ) = Fintype.card S := by simp [hS]
    obtain ⟨e⟩ := Fintype.card_eq.1 hcard
    refine ⟨mlMonomial T * setPDeriv S p, ?_, rfl⟩
    refine Submodule.subset_span ⟨fun i ↦ (e i : σ),
      ⟨subsetExponents T, (degree_subsetExponents T).symm ▸ hT⟩, ?_⟩
    rw [setPDeriv_eq_iteratedPDeriv S e p, mlMonomial]
  rw [spdpRank, stdSPDPRank]
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)

/-- Classical SPD dimension is monotone non-decreasing in the shift degree bound `ℓ`. -/
theorem stdSPDPRank_mono_shift {σ F : Type*} [Field F] [Finite σ]
    (p : MvPolynomial σ F) (κ : ℕ) {ℓ ℓ' : ℕ} (hℓ : ℓ ≤ ℓ') :
    stdSPDPRank p κ ℓ ≤ stdSPDPRank p κ ℓ' := by
  have : Module.Finite F (stdSPDPSpace p κ ℓ') := finite_stdSPDPSpace p κ ℓ'
  rw [stdSPDPRank, stdSPDPRank]
  refine Submodule.finrank_mono ?_
  rw [stdSPDPSpace, stdSPDPSpace, Submodule.span_le]
  rintro q ⟨α, m, rfl⟩
  exact Submodule.subset_span ⟨α, ⟨m.1, m.2.trans hℓ⟩, rfl⟩

/-- Multilinear SPDP rank is monotone non-decreasing in the shift degree bound `ℓ`. -/
theorem spdpRank_mono_shift {σ F : Type*} [Field F] [Finite σ]
    (p : MvPolynomial σ F) (κ : ℕ) {ℓ ℓ' : ℕ} (hℓ : ℓ ≤ ℓ') :
    spdpRank p κ ℓ ≤ spdpRank p κ ℓ' := by
  have : Module.Finite F (spdpSpace p κ ℓ') := finite_spdpSpace p κ ℓ'
  rw [spdpRank, spdpRank]
  refine Submodule.finrank_mono ?_
  rw [spdpSpace, spdpSpace, Submodule.span_le]
  rintro q ⟨S, T, rfl⟩
  exact Submodule.subset_span ⟨S, ⟨T.1, T.2.trans hℓ⟩, rfl⟩

/-- Variable permutations preserve classical SPD dimension. -/
theorem stdSPDPRank_perm_invariant {σ F : Type*} [Field F]
    (π : Equiv.Perm σ) (p : MvPolynomial σ F) (κ ℓ : ℕ) :
    stdSPDPRank (rename π p) κ ℓ = stdSPDPRank p κ ℓ := by
  rw [stdSPDPRank, stdSPDPRank]
  have hmap : (stdSPDPSpace p κ ℓ).map (rename π).toLinearMap = stdSPDPSpace (rename π p) κ ℓ := by
    rw [stdSPDPSpace, stdSPDPSpace, Submodule.map_span]
    congr 1
    ext q
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨α, m, rfl⟩, rfl⟩
      refine ⟨π ∘ α, ⟨m.1.mapDomain π, by simpa [Finsupp.degree_mapDomain] using m.2⟩, ?_⟩
      change rename π (monomial m.1 1 * iteratedPDeriv α p) = _
      rw [map_mul, rename_monomial, iteratedPDeriv_rename π.injective]
    · rintro ⟨α, m, rfl⟩
      refine ⟨monomial (m.1.mapDomain π.symm) 1 * iteratedPDeriv (π.symm ∘ α) p,
        ⟨π.symm ∘ α, ⟨m.1.mapDomain π.symm, by simpa [Finsupp.degree_mapDomain] using m.2⟩, rfl⟩,
        ?_⟩
      change rename π (monomial (m.1.mapDomain π.symm) 1 * iteratedPDeriv (π.symm ∘ α) p) = _
      rw [map_mul, rename_monomial, ← Finsupp.mapDomain_comp, Equiv.self_comp_symm,
        Finsupp.mapDomain_id, ← iteratedPDeriv_rename π.injective]
      have hcomp : (⇑π ∘ (⇑π.symm ∘ α)) = α := by funext i; simp
      rw [hcomp]
  rw [← hmap]
  exact ((Submodule.equivMapOfInjective (rename π).toLinearMap (rename_injective π π.injective)
    (stdSPDPSpace p κ ℓ)).finrank_eq).symm

/-- For a multilinear polynomial `p` at shift degree `ℓ = 0`, `spdpSpace p κ 0` is the span of all
squarefree order-`κ` partial derivatives `setPDeriv S p`. -/
theorem spdpSpace_ell_zero_of_multilinear {σ F : Type*} [CommRing F] [Finite σ]
    {p : MvPolynomial σ F} (hp : p ∈ restrictDegree σ F 1) (κ : ℕ) :
    spdpSpace p κ 0 =
      Submodule.span F (Set.range fun S : { S : Finset σ // S.card = κ } ↦ setPDeriv S.1 p) := by
  rw [spdpSpace]
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨S, T, rfl⟩
    have hT : T.1 = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero T.2)
    refine ⟨S, ?_⟩
    simp only [hT, mlMonomial_empty, one_mul]
    exact (multilinearReduce_eq_self (setPDeriv_mem_restrictDegree S.1 hp)).symm
  · rintro ⟨S, rfl⟩
    refine ⟨S, ⟨∅, Nat.zero_le 0⟩, ?_⟩
    simp only [mlMonomial_empty, one_mul]
    exact (multilinearReduce_eq_self (setPDeriv_mem_restrictDegree S.1 hp)).symm

/-! ### General arithmetic-circuit derivative-rank upper bound -/

private noncomputable abbrev polyInterp (K : Type*) [CommSemiring K] (n : ℕ) :
    Interpretation (arithSignature K) (MvPolynomial (Fin n) K) :=
  arithInterpretationWith K C

section CircuitUpperBound

variable {K : Type*} [CommSemiring K] {n : ℕ}

private noncomputable def wirePoly {g : ℕ} (p : Program (arithSignature K) n g)
    (w : Wire n g) : MvPolynomial (Fin n) K :=
  p.trace (polyInterp K n) X w

private noncomputable def gatePoly {g : ℕ} (p : Program (arithSignature K) n g)
    (v : Fin g) : MvPolynomial (Fin n) K :=
  p.eval (polyInterp K n) X v

private lemma wirePoly_input {g : ℕ} (p : Program (arithSignature K) n g) (i : Fin n) :
    wirePoly p (.input i) = X i := rfl

private lemma wirePoly_gate {g : ℕ} (p : Program (arithSignature K) n g) (v : Fin g) :
    wirePoly p (.gate v) = gatePoly p v := rfl

private lemma wirePoly_castSucc {g : ℕ} (p : Program (arithSignature K) n g)
    (line : Line (arithSignature K) n g) (w : Wire n g) :
    wirePoly (p.gate line) w.castSucc = wirePoly p w :=
  p.trace_gate_castSucc line (polyInterp K n) X w

private lemma castSucc_apply_eq {g : ℕ} (w : Wire n g) :
    Wire.Renaming.castSucc.apply w = w.castSucc := rfl

private noncomputable def gateSens :
    {g : ℕ} → Program (arithSignature K) n g → Fin g → Fin g → MvPolynomial (Fin n) K
  | 0, .empty, u, _ => Fin.elim0 u
  | g + 1, .gate p line, u, w =>
    Fin.lastCases
      (Fin.lastCases 1
        (fun u' ↦
          let ws : Wire n g → MvPolynomial (Fin n) K := fun x ↦
            match x with
            | .input _ => 0
            | .gate v => gateSens p u' v
          match line.op, line.wires with
          | .const _, _ => 0
          | .add, wires => ws (wires 0) + ws (wires 1)
          | .mul, wires =>
            ws (wires 0) * wirePoly p (wires 1) + ws (wires 1) * wirePoly p (wires 0))
        u)
      (fun w' ↦ Fin.lastCases 0 (fun u' ↦ gateSens p u' w') u)
      w

private noncomputable def wireSens {g : ℕ} (p : Program (arithSignature K) n g)
    (u : Fin g) : Wire n g → MvPolynomial (Fin n) K
  | .input _ => 0
  | .gate v => gateSens p u v

private lemma gateSens_castSucc_castSucc {g : ℕ} (p : Program (arithSignature K) n g)
    (line : Line (arithSignature K) n g) (u w : Fin g) :
    gateSens (p.gate line) u.castSucc w.castSucc = gateSens p u w := by simp [gateSens]

private lemma gateSens_last_castSucc {g : ℕ} (p : Program (arithSignature K) n g)
    (line : Line (arithSignature K) n g) (w : Fin g) :
    gateSens (p.gate line) (Fin.last g) w.castSucc = 0 := by simp [gateSens]

private lemma gateSens_last_last {g : ℕ} (p : Program (arithSignature K) n g)
    (line : Line (arithSignature K) n g) :
    gateSens (p.gate line) (Fin.last g) (Fin.last g) = 1 := by simp [gateSens]

private lemma wireSens_castSucc_castSucc {g : ℕ} (p : Program (arithSignature K) n g)
    (line : Line (arithSignature K) n g) (u : Fin g) (w : Wire n g) :
    wireSens (p.gate line) u.castSucc w.castSucc = wireSens p u w := by
  cases w with
  | input _ => rfl
  | gate v => exact gateSens_castSucc_castSucc p line u v

private lemma wireSens_last_castSucc {g : ℕ} (p : Program (arithSignature K) n g)
    (line : Line (arithSignature K) n g) (w : Wire n g) :
    wireSens (p.gate line) (Fin.last g) w.castSucc = 0 := by
  cases w with
  | input _ => rfl
  | gate v => exact gateSens_last_castSucc p line v

private noncomputable def lineSlotWeight {g : ℕ} (val : Wire n g → MvPolynomial (Fin n) K)
    (line : Line (arithSignature K) n g) (t : Fin 2) : MvPolynomial (Fin n) K :=
  match line.op, line.wires with
  | .const _, _ => 0
  | .add, _ => 1
  | .mul, wires => if t = 0 then val (wires 1) else val (wires 0)

private def lineInputInd {g : ℕ} (line : Line (arithSignature K) n g)
    (i : Fin n) (t : Fin 2) : K :=
  match line.op, line.wires with
  | .const _, _ => 0
  | .add, wires => if wires t = .input i then 1 else 0
  | .mul, wires => if wires t = .input i then 1 else 0

private lemma lineSlotWeight_mapWires_castSucc {g : ℕ} (p : Program (arithSignature K) n g)
    (line : Line (arithSignature K) n g) (old : Line (arithSignature K) n g) (t : Fin 2) :
    lineSlotWeight (wirePoly (p.gate line)) (old.mapWires Wire.Renaming.castSucc) t =
      lineSlotWeight (wirePoly p) old t := by
  cases old with
  | mk op wires =>
    cases op with
    | const c => rfl
    | add => rfl
    | mul =>
      dsimp only [lineSlotWeight, Line.mapWires, Function.comp_apply, Wire.Renaming.castSucc_apply]
      split_ifs <;> exact wirePoly_castSucc p line _

private lemma lineInputInd_mapWires_castSucc {g : ℕ} (old : Line (arithSignature K) n g)
    (i : Fin n) (t : Fin 2) :
    lineInputInd (old.mapWires Wire.Renaming.castSucc) i t = lineInputInd old i t := by
  cases old with
  | mk op wires =>
    cases op with
    | const c => rfl
    | add =>
      dsimp only [lineInputInd, Line.mapWires, Function.comp_apply]
      refine if_congr ?_ rfl rfl
      rw [castSucc_apply_eq]
      cases wires t <;> simp [Wire.castSucc]
    | mul =>
      dsimp only [lineInputInd, Line.mapWires, Function.comp_apply]
      refine if_congr ?_ rfl rfl
      rw [castSucc_apply_eq]
      cases wires t <;> simp [Wire.castSucc]

private lemma pderiv_gatePoly_eq_sum {g : ℕ} (p : Program (arithSignature K) n g)
    (i : Fin n) (w : Fin g) :
    pderiv i (gatePoly p w) =
      ∑ v : Fin g, ∑ t : Fin 2,
        lineInputInd (p.lines v) i t •
          (lineSlotWeight (wirePoly p) (p.lines v) t * gateSens p v w) := by
  induction p with
  | empty => exact Fin.elim0 w
  | @gate g q line ih =>
    refine Fin.lastCases ?_ (fun w' ↦ ?_) w
    · have heval : gatePoly (q.gate line) (Fin.last g) =
          line.eval (polyInterp K n) X (q.eval (polyInterp K n) X) :=
        q.eval_gate_last line (polyInterp K n) X
      rw [heval, Fin.sum_univ_castSucc]
      have hwire : ∀ x : Wire n g, pderiv i (wirePoly q x) =
          (if x = .input i then (1 : MvPolynomial (Fin n) K) else 0) +
            ∑ v' : Fin g, ∑ t : Fin 2,
              lineInputInd (q.lines v') i t •
                (lineSlotWeight (wirePoly q) (q.lines v') t * wireSens q v' x) := fun x ↦ by
        cases x with
        | input k =>
          simp only [wirePoly_input, wireSens, mul_zero, smul_zero, Finset.sum_const_zero,
            add_zero, pderiv_X, Pi.single_apply, Wire.input.injEq, eq_comm (a := k)]
        | gate u =>
          simp only [wirePoly_gate, wireSens, reduceCtorEq, ↓reduceIte, zero_add]
          exact ih u
      cases line with
      | mk op wires =>
        cases op with
        | const c =>
          simp only [Line.eval, polyInterp, arithInterpretationWith_const, pderiv_C]
          have hsum1 : (∑ v' : Fin g, ∑ t : Fin 2,
              lineInputInd ((q.gate ⟨.const c, wires⟩).lines v'.castSucc) i t •
                (lineSlotWeight (wirePoly (q.gate ⟨.const c, wires⟩))
                    ((q.gate ⟨.const c, wires⟩).lines v'.castSucc) t *
                  gateSens (q.gate ⟨.const c, wires⟩) v'.castSucc (Fin.last g))) = 0 := by
            refine Finset.sum_eq_zero fun v' _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
            have hgs : gateSens (q.gate ⟨.const c, wires⟩) v'.castSucc (Fin.last g) = 0 := by
              simp [gateSens]
            simp [hgs]
          have hsum2 : (∑ t : Fin 2,
              lineInputInd ((q.gate ⟨.const c, wires⟩).lines (Fin.last g)) i t •
                (lineSlotWeight (wirePoly (q.gate ⟨.const c, wires⟩))
                    ((q.gate ⟨.const c, wires⟩).lines (Fin.last g)) t *
                  gateSens (q.gate ⟨.const c, wires⟩) (Fin.last g) (Fin.last g))) = 0 := by
            refine Finset.sum_eq_zero fun t _ ↦ ?_
            rw [Program.lines_gate_last]
            simp [lineInputInd, Line.mapWires]
          rw [hsum1, hsum2, add_zero]
        | add =>
          change pderiv i (wirePoly q (wires 0) + wirePoly q (wires 1)) = _
          rw [map_add, hwire (wires 0), hwire (wires 1)]
          have hlast :
              (∑ t : Fin 2,
                lineInputInd ((q.gate ⟨.add, wires⟩).lines (Fin.last g)) i t •
                  (lineSlotWeight (wirePoly (q.gate ⟨.add, wires⟩))
                      ((q.gate ⟨.add, wires⟩).lines (Fin.last g)) t *
                    gateSens (q.gate ⟨.add, wires⟩) (Fin.last g) (Fin.last g))) =
              (if wires 0 = .input i then (1 : MvPolynomial (Fin n) K) else 0) +
                (if wires 1 = .input i then (1 : MvPolynomial (Fin n) K) else 0) := by
            rw [Fin.sum_univ_two, Program.lines_gate_last, lineInputInd_mapWires_castSucc,
              lineInputInd_mapWires_castSucc, lineSlotWeight_mapWires_castSucc,
              lineSlotWeight_mapWires_castSucc, gateSens_last_last]
            simp only [lineInputInd, lineSlotWeight, mul_one]
            split_ifs <;> simp
          have hcast :
              (∑ v' : Fin g, ∑ t : Fin 2,
                lineInputInd ((q.gate ⟨.add, wires⟩).lines v'.castSucc) i t •
                  (lineSlotWeight (wirePoly (q.gate ⟨.add, wires⟩))
                      ((q.gate ⟨.add, wires⟩).lines v'.castSucc) t *
                    gateSens (q.gate ⟨.add, wires⟩) v'.castSucc (Fin.last g))) =
              (∑ v' : Fin g, ∑ t : Fin 2,
                lineInputInd (q.lines v') i t •
                  (lineSlotWeight (wirePoly q) (q.lines v') t * wireSens q v' (wires 0))) +
              (∑ v' : Fin g, ∑ t : Fin 2,
                lineInputInd (q.lines v') i t •
                  (lineSlotWeight (wirePoly q) (q.lines v') t * wireSens q v' (wires 1))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v' _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [Program.lines_gate_castSucc, lineInputInd_mapWires_castSucc,
              lineSlotWeight_mapWires_castSucc]
            have hgs : gateSens (q.gate ⟨.add, wires⟩) v'.castSucc (Fin.last g) =
                wireSens q v' (wires 0) + wireSens q v' (wires 1) := by
              simp [gateSens, wireSens]
            rw [hgs, mul_add, smul_add]
          rw [hlast, hcast]
          abel
        | mul =>
          change pderiv i (wirePoly q (wires 0) * wirePoly q (wires 1)) = _
          rw [pderiv_mul, hwire (wires 0), hwire (wires 1)]
          have hlast :
              (∑ t : Fin 2,
                lineInputInd ((q.gate ⟨.mul, wires⟩).lines (Fin.last g)) i t •
                  (lineSlotWeight (wirePoly (q.gate ⟨.mul, wires⟩))
                      ((q.gate ⟨.mul, wires⟩).lines (Fin.last g)) t *
                    gateSens (q.gate ⟨.mul, wires⟩) (Fin.last g) (Fin.last g))) =
              (if wires 0 = .input i then (1 : MvPolynomial (Fin n) K) else 0) *
                  wirePoly q (wires 1) +
                wirePoly q (wires 0) *
                  (if wires 1 = .input i then (1 : MvPolynomial (Fin n) K) else 0) := by
            rw [Fin.sum_univ_two, Program.lines_gate_last, lineInputInd_mapWires_castSucc,
              lineInputInd_mapWires_castSucc, lineSlotWeight_mapWires_castSucc,
              lineSlotWeight_mapWires_castSucc, gateSens_last_last]
            have h10 : (1 : Fin 2) ≠ 0 := by decide
            simp only [lineInputInd, lineSlotWeight, ↓reduceIte, h10, mul_one]
            split_ifs <;> simp [mul_comm]
          have hcast :
              (∑ v' : Fin g, ∑ t : Fin 2,
                lineInputInd ((q.gate ⟨.mul, wires⟩).lines v'.castSucc) i t •
                  (lineSlotWeight (wirePoly (q.gate ⟨.mul, wires⟩))
                      ((q.gate ⟨.mul, wires⟩).lines v'.castSucc) t *
                    gateSens (q.gate ⟨.mul, wires⟩) v'.castSucc (Fin.last g))) =
              (∑ v' : Fin g, ∑ t : Fin 2,
                lineInputInd (q.lines v') i t •
                  (lineSlotWeight (wirePoly q) (q.lines v') t * wireSens q v' (wires 0))) *
                  wirePoly q (wires 1) +
              wirePoly q (wires 0) *
                (∑ v' : Fin g, ∑ t : Fin 2,
                  lineInputInd (q.lines v') i t •
                    (lineSlotWeight (wirePoly q) (q.lines v') t * wireSens q v' (wires 1))) := by
            rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v' _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [Program.lines_gate_castSucc, lineInputInd_mapWires_castSucc,
              lineSlotWeight_mapWires_castSucc]
            have hgs : gateSens (q.gate ⟨.mul, wires⟩) v'.castSucc (Fin.last g) =
                wireSens q v' (wires 0) * wirePoly q (wires 1) +
                  wireSens q v' (wires 1) * wirePoly q (wires 0) := by
              simp [gateSens, wireSens]
            rw [hgs, mul_add, smul_add, smul_mul_assoc, mul_smul_comm]
            congr 1
            · congr 1; ring
            · congr 1; ring
          rw [hlast, hcast, add_mul, mul_add]
          abel
    · rw [Fin.sum_univ_castSucc]
      have hcast_eval : gatePoly (q.gate line) w'.castSucc = gatePoly q w' :=
        q.eval_gate_castSucc line (polyInterp K n) X w'
      rw [hcast_eval, ih w']
      have hzero :
          (∑ t : Fin 2,
            lineInputInd ((q.gate line).lines (Fin.last g)) i t •
              (lineSlotWeight (wirePoly (q.gate line)) ((q.gate line).lines (Fin.last g)) t *
                gateSens (q.gate line) (Fin.last g) w'.castSucc)) = 0 := by
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        rw [gateSens_last_castSucc, mul_zero, smul_zero]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun v' _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Program.lines_gate_castSucc, lineInputInd_mapWires_castSucc,
        lineSlotWeight_mapWires_castSucc, gateSens_castSucc_castSucc]

private noncomputable def mulDerivTerm {g : ℕ} (p : Program (arithSignature K) n g)
    (u v : Fin g) (i : Fin n) : MvPolynomial (Fin n) K :=
  match (p.lines v).op, (p.lines v).wires with
  | .const _, _ => 0
  | .add, _ => 0
  | .mul, wires =>
    wireSens p u (wires 0) * pderiv i (wirePoly p (wires 1)) +
      wireSens p u (wires 1) * pderiv i (wirePoly p (wires 0))

private lemma mulDerivTerm_castSucc_castSucc {g : ℕ} (q : Program (arithSignature K) n g)
    (line : Line (arithSignature K) n g) (u v : Fin g) (i : Fin n) :
    mulDerivTerm (q.gate line) u.castSucc v.castSucc i = mulDerivTerm q u v i := by
  unfold mulDerivTerm
  rw [Program.lines_gate_castSucc]
  cases hline : q.lines v with
  | mk op wires =>
    cases op with
    | const c => rfl
    | add => rfl
    | mul =>
      dsimp only [Line.mapWires, Function.comp_apply]
      rw [castSucc_apply_eq, castSucc_apply_eq, wireSens_castSucc_castSucc,
        wireSens_castSucc_castSucc, wirePoly_castSucc, wirePoly_castSucc]

private lemma mulDerivTerm_last_eq_zero {g : ℕ} (q : Program (arithSignature K) n g)
    (line : Line (arithSignature K) n g) (v : Fin (g + 1)) (i : Fin n) :
    mulDerivTerm (q.gate line) (Fin.last g) v i = 0 := by
  unfold mulDerivTerm
  refine Fin.lastCases ?_ (fun v' ↦ ?_) v
  · rw [Program.lines_gate_last]
    cases line with
    | mk op wires =>
      cases op with
      | const c => rfl
      | add => rfl
      | mul =>
        dsimp only [Line.mapWires, Function.comp_apply]
        rw [castSucc_apply_eq, castSucc_apply_eq, wireSens_last_castSucc, wireSens_last_castSucc]
        simp
  · rw [Program.lines_gate_castSucc]
    cases hline : q.lines v' with
    | mk op wires =>
      cases op with
      | const c => rfl
      | add => rfl
      | mul =>
        dsimp only [Line.mapWires, Function.comp_apply]
        rw [castSucc_apply_eq, castSucc_apply_eq, wireSens_last_castSucc, wireSens_last_castSucc]
        simp

private lemma pderiv_gateSens_eq_sum {g : ℕ} (p : Program (arithSignature K) n g)
    (u w : Fin g) (i : Fin n) :
    pderiv i (gateSens p u w) =
      ∑ v : Fin g, mulDerivTerm p u v i * gateSens p v w := by
  induction p with
  | empty => exact Fin.elim0 u
  | @gate g q line ih =>
    refine Fin.lastCases ?_ (fun w' ↦ ?_) w
    · refine Fin.lastCases ?_ (fun u' ↦ ?_) u
      · rw [gateSens_last_last, pderiv_one]
        symm
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        rw [mulDerivTerm_last_eq_zero, zero_mul]
      · rw [Fin.sum_univ_castSucc]
        cases line with
        | mk op wires =>
          cases op with
          | const c =>
            have hgs0 : gateSens (q.gate ⟨.const c, wires⟩) u'.castSucc (Fin.last g) = 0 := by
              simp [gateSens]
            have hsum0 : (∑ v' : Fin g,
                mulDerivTerm (q.gate ⟨.const c, wires⟩) u'.castSucc v'.castSucc i *
                  gateSens (q.gate ⟨.const c, wires⟩) v'.castSucc (Fin.last g)) = 0 := by
              refine Finset.sum_eq_zero fun v' _ ↦ ?_
              have hgs' : gateSens (q.gate ⟨.const c, wires⟩) v'.castSucc (Fin.last g) = 0 := by
                simp [gateSens]
              rw [hgs', mul_zero]
            have hm0 : mulDerivTerm (q.gate ⟨.const c, wires⟩) u'.castSucc (Fin.last g) i = 0 := by
              unfold mulDerivTerm
              rw [Program.lines_gate_last]
              rfl
            rw [hgs0, map_zero, hsum0, hm0, zero_mul, add_zero]
          | add =>
            have hgs : gateSens (q.gate ⟨.add, wires⟩) u'.castSucc (Fin.last g) =
                wireSens q u' (wires 0) + wireSens q u' (wires 1) := by
              simp [gateSens, wireSens]
            have h0 : pderiv i (wireSens q u' (wires 0)) =
                ∑ v' : Fin g, mulDerivTerm q u' v' i * wireSens q v' (wires 0) := by
              cases h0w : wires 0 with
              | input _ => simp [wireSens]
              | gate t => exact ih u' t
            have h1 : pderiv i (wireSens q u' (wires 1)) =
                ∑ v' : Fin g, mulDerivTerm q u' v' i * wireSens q v' (wires 1) := by
              cases h1w : wires 1 with
              | input _ => simp [wireSens]
              | gate t => exact ih u' t
            have hm0 : mulDerivTerm (q.gate ⟨.add, wires⟩) u'.castSucc (Fin.last g) i = 0 := by
              unfold mulDerivTerm
              rw [Program.lines_gate_last]
              rfl
            rw [hgs, map_add, h0, h1, hm0, zero_mul, add_zero, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v' _ ↦ ?_
            rw [mulDerivTerm_castSucc_castSucc]
            have hgv : gateSens (q.gate ⟨.add, wires⟩) v'.castSucc (Fin.last g) =
                wireSens q v' (wires 0) + wireSens q v' (wires 1) := by
              simp [gateSens, wireSens]
            rw [hgv, mul_add]
          | mul =>
            have hgs : gateSens (q.gate ⟨.mul, wires⟩) u'.castSucc (Fin.last g) =
                wireSens q u' (wires 0) * wirePoly q (wires 1) +
                  wireSens q u' (wires 1) * wirePoly q (wires 0) := by
              simp [gateSens, wireSens]
            have h0 : pderiv i (wireSens q u' (wires 0)) =
                ∑ v' : Fin g, mulDerivTerm q u' v' i * wireSens q v' (wires 0) := by
              cases h0w : wires 0 with
              | input _ => simp [wireSens]
              | gate t => exact ih u' t
            have h1 : pderiv i (wireSens q u' (wires 1)) =
                ∑ v' : Fin g, mulDerivTerm q u' v' i * wireSens q v' (wires 1) := by
              cases h1w : wires 1 with
              | input _ => simp [wireSens]
              | gate t => exact ih u' t
            have hmLast : mulDerivTerm (q.gate ⟨.mul, wires⟩) u'.castSucc (Fin.last g) i =
                wireSens q u' (wires 0) * pderiv i (wirePoly q (wires 1)) +
                  wireSens q u' (wires 1) * pderiv i (wirePoly q (wires 0)) := by
              unfold mulDerivTerm
              rw [Program.lines_gate_last]
              dsimp only [Line.mapWires, Function.comp_apply]
              rw [castSucc_apply_eq, castSucc_apply_eq, wireSens_castSucc_castSucc,
                wireSens_castSucc_castSucc, wirePoly_castSucc, wirePoly_castSucc]
            rw [hgs, map_add, pderiv_mul, pderiv_mul, h0, h1, hmLast, gateSens_last_last, mul_one]
            have hsum :
                (∑ v' : Fin g, mulDerivTerm (q.gate ⟨.mul, wires⟩) u'.castSucc v'.castSucc i *
                    gateSens (q.gate ⟨.mul, wires⟩) v'.castSucc (Fin.last g)) =
                (∑ v' : Fin g, mulDerivTerm q u' v' i * wireSens q v' (wires 0)) *
                    wirePoly q (wires 1) +
                  (∑ v' : Fin g, mulDerivTerm q u' v' i * wireSens q v' (wires 1)) *
                    wirePoly q (wires 0) := by
              rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun v' _ ↦ ?_
              rw [mulDerivTerm_castSucc_castSucc]
              have hgv : gateSens (q.gate ⟨.mul, wires⟩) v'.castSucc (Fin.last g) =
                  wireSens q v' (wires 0) * wirePoly q (wires 1) +
                    wireSens q v' (wires 1) * wirePoly q (wires 0) := by
                simp [gateSens, wireSens]
              rw [hgv]
              ring
            rw [hsum]
            abel
    · refine Fin.lastCases ?_ (fun u' ↦ ?_) u
      · rw [gateSens_last_castSucc, map_zero]
        symm
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        rw [mulDerivTerm_last_eq_zero, zero_mul]
      · rw [gateSens_castSucc_castSucc, ih u' w', Fin.sum_univ_castSucc,
          gateSens_last_castSucc, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun v' _ ↦ ?_
        rw [mulDerivTerm_castSucc_castSucc, gateSens_castSucc_castSucc]

private abbrev CircuitGenIdx (g : ℕ) : Type :=
  Unit ⊕ (Fin g × Fin 2) ⊕ (Fin g × Fin g)

private lemma card_circuitGenIdx (g : ℕ) : Fintype.card (CircuitGenIdx g) = (g + 1) ^ 2 := by
  simp only [CircuitGenIdx, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod,
    Fintype.card_fin]
  ring

private noncomputable def circuitGen {g : ℕ} (p : Program (arithSignature K) n g) :
    CircuitGenIdx g → MvPolynomial (Fin n) K
  | .inl () => 1
  | .inr (.inl (v, t)) => lineSlotWeight (wirePoly p) (p.lines v) t
  | .inr (.inr (u, v)) => gateSens p u v

private noncomputable def prodSpan {g : ℕ} (p : Program (arithSignature K) n g) (r : ℕ) :
    Submodule K (MvPolynomial (Fin n) K) :=
  Submodule.span K (Set.range fun f : Fin r → CircuitGenIdx g ↦ ∏ t : Fin r, circuitGen p (f t))

private lemma one_mem_prodSpan {g : ℕ} (p : Program (arithSignature K) n g) (r : ℕ) :
    (1 : MvPolynomial (Fin n) K) ∈ prodSpan p r := by
  refine Submodule.subset_span ⟨fun _ ↦ .inl (), ?_⟩
  simp [circuitGen]

private lemma circuitGen_mem_prodSpan_one {g : ℕ} (p : Program (arithSignature K) n g)
    (idx : CircuitGenIdx g) : circuitGen p idx ∈ prodSpan p 1 := by
  refine Submodule.subset_span ⟨fun _ ↦ idx, ?_⟩
  simp

private lemma prodSpan_mul_mem {g : ℕ} (p : Program (arithSignature K) n g) {r₁ r₂ : ℕ}
    {q₁ q₂ : MvPolynomial (Fin n) K} (hq₁ : q₁ ∈ prodSpan p r₁) (hq₂ : q₂ ∈ prodSpan p r₂) :
    q₁ * q₂ ∈ prodSpan p (r₁ + r₂) := by
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [add_mul]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha) hq₁
  rintro _ ⟨f₁, rfl⟩
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [mul_add]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha) hq₂
  rintro _ ⟨f₂, rfl⟩
  refine Submodule.subset_span ⟨Fin.append f₁ f₂, ?_⟩
  dsimp only
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun t _ ↦ ?_
    simp [Fin.append_left]
  · refine Finset.prod_congr rfl fun t _ ↦ ?_
    simp [Fin.append_right]

private lemma prodSpan_mono {g : ℕ} (p : Program (arithSignature K) n g) {r₁ r₂ : ℕ}
    (h : r₁ ≤ r₂) : prodSpan p r₁ ≤ prodSpan p r₂ := by
  intro q hq
  have hmul := prodSpan_mul_mem p hq (one_mem_prodSpan p (r₂ - r₁))
  rwa [mul_one, Nat.add_sub_of_le h] at hmul

private lemma pderiv_wirePoly_mem_prodSpan_two {g : ℕ} (p : Program (arithSignature K) n g)
    (w : Wire n g) (i : Fin n) : pderiv i (wirePoly p w) ∈ prodSpan p 2 := by
  cases w with
  | input k =>
    rw [wirePoly_input, pderiv_X, Pi.single_apply]
    split_ifs
    · exact one_mem_prodSpan p 2
    · exact Submodule.zero_mem _
  | gate v =>
    rw [wirePoly_gate, pderiv_gatePoly_eq_sum]
    refine Submodule.sum_mem _ fun u _ ↦ Submodule.sum_mem _ fun t _ ↦
      Submodule.smul_mem _ _ ?_
    have h := prodSpan_mul_mem p (circuitGen_mem_prodSpan_one p (.inr (.inl (u, t))))
      (circuitGen_mem_prodSpan_one p (.inr (.inr (u, v))))
    rwa [show (1 + 1 : ℕ) = 2 from rfl] at h

private lemma pderiv_circuitGen_mem_prodSpan_four {g : ℕ} (p : Program (arithSignature K) n g)
    (idx : CircuitGenIdx g) (i : Fin n) : pderiv i (circuitGen p idx) ∈ prodSpan p 4 := by
  rcases idx with ⟨⟩ | ⟨v, t⟩ | ⟨u, w⟩
  · simp [circuitGen]
  · simp only [circuitGen, lineSlotWeight]
    cases hline : p.lines v with
    | mk op wires =>
      cases op with
      | const c => simp
      | add => simp
      | mul =>
        split_ifs
        · exact prodSpan_mono p (by omega : 2 ≤ 4) (pderiv_wirePoly_mem_prodSpan_two p _ i)
        · exact prodSpan_mono p (by omega : 2 ≤ 4) (pderiv_wirePoly_mem_prodSpan_two p _ i)
  · simp only [circuitGen]
    rw [pderiv_gateSens_eq_sum]
    refine Submodule.sum_mem _ fun v _ ↦ ?_
    have hmul : mulDerivTerm p u v i ∈ prodSpan p 3 := by
      unfold mulDerivTerm
      cases hline : p.lines v with
      | mk op wires =>
        cases op with
        | const c => exact Submodule.zero_mem _
        | add => exact Submodule.zero_mem _
        | mul =>
          have hws : ∀ w : Wire n g, wireSens p u w ∈ prodSpan p 1 := fun w ↦ by
            cases w with
            | input _ => exact Submodule.zero_mem _
            | gate v' => exact circuitGen_mem_prodSpan_one p (.inr (.inr (u, v')))
          refine Submodule.add_mem _ ?_ ?_
          · have h := prodSpan_mul_mem p (hws (wires 0))
              (pderiv_wirePoly_mem_prodSpan_two p (wires 1) i)
            rwa [show (1 + 2 : ℕ) = 3 from rfl] at h
          · have h := prodSpan_mul_mem p (hws (wires 1))
              (pderiv_wirePoly_mem_prodSpan_two p (wires 0) i)
            rwa [show (1 + 2 : ℕ) = 3 from rfl] at h
    have h4 := prodSpan_mul_mem p hmul (circuitGen_mem_prodSpan_one p (.inr (.inr (v, w))))
    rwa [show (3 + 1 : ℕ) = 4 from rfl] at h4

private lemma pderiv_finset_prod {ι : Type*} [DecidableEq ι] (i : Fin n) (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) K) :
    pderiv i (∏ t ∈ s, f t) = ∑ t ∈ s, (∏ t' ∈ s.erase t, f t') * pderiv i (f t) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, pderiv_mul, ih, Finset.mul_sum, Finset.sum_insert ha,
      Finset.erase_insert ha, mul_comm (pderiv i (f a))]
    congr 1
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hta : t ≠ a := fun h ↦ ha (h ▸ ht)
    have haNot : a ∉ s.erase t := fun h ↦ ha (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hta.symm, Finset.prod_insert haNot]
    ring

private lemma pderiv_mem_prodSpan_add_three {g : ℕ} (p : Program (arithSignature K) n g)
    {r : ℕ} {q : MvPolynomial (Fin n) K} (hq : q ∈ prodSpan p r) (i : Fin n) :
    pderiv i q ∈ prodSpan p (r + 3) := by
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha ↦ by rw [(pderiv i).map_smul]; exact Submodule.smul_mem _ _ ha) hq
  rintro _ ⟨f, rfl⟩
  rw [pderiv_finset_prod]
  refine Submodule.sum_mem _ fun t _ ↦ ?_
  have hprod_mem : (∏ t' ∈ Finset.univ.erase t, circuitGen p (f t')) ∈ prodSpan p (r - 1) := by
    have hcard : Fintype.card (Fin (r - 1)) =
      Fintype.card (Finset.univ.erase t : Finset (Fin r)) := by simp
    obtain ⟨e⟩ := Fintype.card_eq.1 hcard
    refine Submodule.subset_span ⟨fun j ↦ f (e j).1, ?_⟩
    rw [← Finset.prod_attach (Finset.univ.erase t)]
    exact Fintype.prod_equiv e (fun j ↦ circuitGen p (f (e j).1))
      (fun x ↦ circuitGen p (f x.1)) (fun _ ↦ rfl)
  have hmul := prodSpan_mul_mem p hprod_mem (pderiv_circuitGen_mem_prodSpan_four p (f t) i)
  have hle : r - 1 + 4 = r + 3 := by
    have hr : 1 ≤ r := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Fin.pos t).ne')
    omega
  rwa [hle] at hmul

private lemma iteratedPDeriv_wirePoly_mem_prodSpan {g : ℕ} (p : Program (arithSignature K) n g)
    (w : Wire n g) {k : ℕ} (hk : 1 ≤ k) (α : Fin k → Fin n) :
    iteratedPDeriv α (wirePoly p w) ∈ prodSpan p (3 * k - 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [iteratedPDeriv_succ_apply, iteratedPDeriv_zero]
      exact pderiv_wirePoly_mem_prodSpan_two p w (α 0)
    | succ k' =>
      rw [iteratedPDeriv_succ_apply]
      have hprev := ih (Nat.succ_le_succ (Nat.zero_le k')) (Fin.tail α)
      have hstep := pderiv_mem_prodSpan_add_three p hprev (α 0)
      have hEq : 3 * (k' + 1) - 1 + 3 = 3 * (k' + 2) - 1 := by omega
      rwa [hEq] at hstep

end CircuitUpperBound

section CircuitBoundsField

variable {K : Type*} [Field K]

/-- Every arithmetic circuit `c : Circuit (arithSignature K) n 1` has order-`κ` partial derivative
rank at most `(c.size + 1) ^ (6 * κ)` over any field `K` of arbitrary characteristic. -/
theorem finrank_partialDerivatives_circuit_le {n : ℕ} (c : Circuit (arithSignature K) n 1)
    (κ : ℕ) :
    Module.finrank K (LinearMap.range (partialDerivatives κ (c.polynomial 0))) ≤
      (c.size + 1) ^ (6 * κ) := by
  classical
  by_cases hκ : κ = 0
  · subst hκ
    rw [mul_zero, pow_zero, range_partialDerivatives]
    have hset : (Set.range fun α : Fin 0 → Fin n ↦ iteratedPDeriv α (c.polynomial 0)) ⊆
        {c.polynomial 0} := by
      rintro _ ⟨α, rfl⟩; simp
    have hle : Submodule.span K (Set.range fun α : Fin 0 → Fin n ↦
        iteratedPDeriv α (c.polynomial 0)) ≤ Submodule.span K ({c.polynomial 0} : Set _) :=
      Submodule.span_mono hset
    have hfin : Module.Finite K
        (Submodule.span K ({c.polynomial 0} : Set (MvPolynomial (Fin n) K))) :=
      Module.Finite.span_of_finite K (Set.finite_singleton _)
    exact (Submodule.finrank_mono hle).trans (by
      simpa using finrank_span_le_card ({c.polynomial 0} : Set (MvPolynomial (Fin n) K)))
  · have hk1 : 1 ≤ κ := Nat.one_le_iff_ne_zero.2 hκ
    have hrange : LinearMap.range (partialDerivatives κ (c.polynomial 0)) ≤
        prodSpan c.program (3 * κ - 1) := by
      rw [range_partialDerivatives, Submodule.span_le]
      rintro _ ⟨α, rfl⟩
      exact iteratedPDeriv_wirePoly_mem_prodSpan c.program (c.outputs 0) hk1 α
    have hfin : Module.Finite K (prodSpan c.program (3 * κ - 1)) :=
      Module.Finite.span_of_finite K (Set.finite_range _)
    have hdim : Module.finrank K (prodSpan c.program (3 * κ - 1)) ≤
        ((c.size + 1) ^ 2) ^ (3 * κ - 1) := by
      calc Module.finrank K (prodSpan c.program (3 * κ - 1))
          ≤ Fintype.card (Fin (3 * κ - 1) → CircuitGenIdx c.size) :=
            (finrank_span_le_card _).trans (by
              rw [Set.toFinset_range]; exact Finset.card_image_le)
        _ = ((c.size + 1) ^ 2) ^ (3 * κ - 1) := by
            rw [Fintype.card_fun, card_circuitGenIdx, Fintype.card_fin]
    calc Module.finrank K (LinearMap.range (partialDerivatives κ (c.polynomial 0)))
        ≤ Module.finrank K (prodSpan c.program (3 * κ - 1)) := Submodule.finrank_mono hrange
      _ ≤ ((c.size + 1) ^ 2) ^ (3 * κ - 1) := hdim
      _ = (c.size + 1) ^ (2 * (3 * κ - 1)) := (pow_mul _ _ _).symm
      _ ≤ (c.size + 1) ^ (6 * κ) := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)

/-- Shifting order-`κ` partial derivatives by monomials of degree at most `ℓ` multiplies dimension
by at most `choose(n + ℓ, ℓ)`. -/
theorem stdSPDPRank_le_finrank_partialDerivatives_mul {n : ℕ}
    (p : MvPolynomial (Fin n) K) (κ ℓ : ℕ) :
    stdSPDPRank p κ ℓ ≤
      Module.finrank K (LinearMap.range (partialDerivatives κ p)) * (n + ℓ).choose ℓ := by
  classical
  let V₀ : Submodule K (MvPolynomial (Fin n) K) := LinearMap.range (partialDerivatives κ p)
  have hfinV₀ : Module.Finite K V₀ := by
    have hfin : Module.Finite K
        (Submodule.span K (Set.range fun α : Fin κ → Fin n ↦ iteratedPDeriv α p)) :=
      Module.Finite.span_of_finite K (Set.finite_range _)
    rwa [← range_partialDerivatives] at hfin
  let b := Module.finBasis K V₀
  let gen : Fin (Module.finrank K V₀) × stdMonomialIdx (Fin n) ℓ → MvPolynomial (Fin n) K :=
    fun pair ↦ monomial pair.2.1 1 * (b pair.1 : MvPolynomial (Fin n) K)
  have hle : stdSPDPSpace p κ ℓ ≤ Submodule.span K (Set.range gen) := by
    rw [stdSPDPSpace, Submodule.span_le]
    rintro _ ⟨α, m, rfl⟩
    have hmem : iteratedPDeriv α p ∈ V₀ := by
      dsimp only [V₀]; rw [range_partialDerivatives]; exact Submodule.subset_span ⟨α, rfl⟩
    let v : V₀ := ⟨iteratedPDeriv α p, hmem⟩
    have hv : iteratedPDeriv α p = ∑ j : Fin (Module.finrank K V₀),
        b.repr v j • (b j : MvPolynomial (Fin n) K) := by
      have hv0 := (congrArg Subtype.val (b.sum_repr v)).symm
      simp only [Submodule.coe_sum, SetLike.val_smul] at hv0
      exact hv0
    rw [hv, Finset.mul_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, m), rfl⟩)
  have hfinSpan : Module.Finite K (Submodule.span K (Set.range gen)) :=
    Module.Finite.span_of_finite K (Set.finite_range _)
  rw [stdSPDPRank]
  calc Module.finrank K (stdSPDPSpace p κ ℓ)
      ≤ Module.finrank K (Submodule.span K (Set.range gen)) := Submodule.finrank_mono hle
    _ ≤ Fintype.card (Fin (Module.finrank K V₀) × stdMonomialIdx (Fin n) ℓ) :=
        (finrank_span_le_card _).trans (by
          rw [Set.toFinset_range]; exact Finset.card_image_le)
    _ = Module.finrank K V₀ * (n + ℓ).choose ℓ := by
        rw [Fintype.card_prod, Fintype.card_fin, card_stdMonomialIdx, Fintype.card_fin]

/-- Classical SPD rank upper bound for general arithmetic circuits. -/
theorem stdSPDPRank_circuit_le {n : ℕ} (c : Circuit (arithSignature K) n 1) (κ ℓ : ℕ) :
    stdSPDPRank (c.polynomial 0) κ ℓ ≤ (c.size + 1) ^ (6 * κ) * (n + ℓ).choose ℓ :=
  (stdSPDPRank_le_finrank_partialDerivatives_mul (c.polynomial 0) κ ℓ).trans
    (Nat.mul_le_mul_right _ (finrank_partialDerivatives_circuit_le c κ))

/-- Multilinear Boolean-quotient SPDP rank upper bound for general arithmetic circuits. -/
theorem spdpRank_circuit_le {n : ℕ} (c : Circuit (arithSignature K) n 1) (κ ℓ : ℕ) :
    spdpRank (c.polynomial 0) κ ℓ ≤ (c.size + 1) ^ (6 * κ) * (n + ℓ).choose ℓ :=
  (spdpRank_le_stdSPDPRank _ κ ℓ).trans (stdSPDPRank_circuit_le c κ ℓ)

/-- Size-power form of the arithmetic-circuit shifted partial derivative upper bound. -/
theorem spdpRank_circuit_le_size_pow {n s : ℕ} (c : Circuit (arithSignature K) n 1)
    (hs2 : 2 ≤ s) (hsize : c.size ≤ s) (κ ℓ : ℕ) :
    spdpRank (c.polynomial 0) κ ℓ ≤ s ^ (12 * κ) * (n + ℓ).choose ℓ := by
  have h1 : c.size + 1 ≤ s ^ 2 := by
    have h2s : s + 1 ≤ 2 * s := by omega
    have hss : 2 * s ≤ s * s := Nat.mul_le_mul_right s hs2
    calc c.size + 1 ≤ s + 1 := Nat.add_le_add_right hsize 1
      _ ≤ 2 * s := h2s
      _ ≤ s * s := hss
      _ = s ^ 2 := (sq s).symm
  have hpow : (c.size + 1) ^ (6 * κ) ≤ s ^ (12 * κ) := by
    calc (c.size + 1) ^ (6 * κ) ≤ (s ^ 2) ^ (6 * κ) := Nat.pow_le_pow_left h1 _
      _ = s ^ (2 * (6 * κ)) := (pow_mul _ _ _).symm
      _ = s ^ (12 * κ) := by ring_nf
  exact (spdpRank_circuit_le c κ ℓ).trans (Nat.mul_le_mul_right _ hpow)

end CircuitBoundsField

/-! ### High-order partial-derivative lower bound for the permanent -/

section PermanentLowerBound

/-- The `n × n` permanent polynomial in variables `Fin n × Fin n`. -/
noncomputable def permPoly (F : Type*) [CommSemiring F] (n : ℕ) :
    MvPolynomial (Fin n × Fin n) F :=
  (Matrix.mvPolynomialX (Fin n) (Fin n) F).permanent

private lemma prod_mvPolynomialX_eq_mlMonomial {F : Type*} [CommSemiring F] {n : ℕ}
    (π : Equiv.Perm (Fin n)) :
    (∏ i : Fin n, (Matrix.mvPolynomialX (Fin n) (Fin n) F) (π i) i) =
      mlMonomial (Finset.univ.image fun i : Fin n ↦ (π i, i)) := by
  have hinj : Function.Injective (fun i : Fin n ↦ (π i, i)) := fun _ _ h ↦ (Prod.mk.inj h).2
  rw [mlMonomial_eq_prod, Finset.prod_image (fun _ _ _ _ h ↦ hinj h)]
  rfl

/-- `permPoly F n` is multilinear over every commutative semiring `F`. -/
theorem permPoly_mem_restrictDegree (F : Type*) [CommSemiring F] (n : ℕ) :
    permPoly F n ∈ restrictDegree (Fin n × Fin n) F 1 := by
  rw [permPoly, Matrix.permanent]
  refine Submodule.sum_mem _ fun π _ ↦ ?_
  rw [prod_mvPolynomialX_eq_mlMonomial]
  exact mlMonomial_mem_restrictDegree _

/-- Diagonal variable subset `{(i, i) : i ∈ R}` for `R ⊆ Fin n`. -/
def diagSet {n : ℕ} (R : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  R.image fun i ↦ (i, i)

private lemma card_diagSet {n : ℕ} (R : Finset (Fin n)) : (diagSet R).card = R.card :=
  Finset.card_image_of_injective R fun _ _ h ↦ (Prod.mk.inj h).1

private noncomputable def diagComplExp {n : ℕ} (R₀ : Finset (Fin n)) :
    (Fin n × Fin n) →₀ ℕ :=
  subsetExponents (diagSet R₀ᶜ)

private lemma coeff_fullDiag_permPoly {F : Type*} [CommSemiring F] (n : ℕ) :
    (permPoly F n).coeff (subsetExponents (diagSet (Finset.univ : Finset (Fin n)))) = 1 := by
  rw [permPoly, Matrix.permanent, coeff_sum]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · rw [prod_mvPolynomialX_eq_mlMonomial, coeff_mlMonomial]
    have hEq : (Finset.univ.image fun i : Fin n ↦ ((1 : Equiv.Perm (Fin n)) i, i)) =
        diagSet Finset.univ := rfl
    rw [hEq, ite_eq_left rfl]
  · intro π _ hπ
    rw [prod_mvPolynomialX_eq_mlMonomial, coeff_mlMonomial]
    refine ite_eq_right fun h ↦ hπ ?_
    have hset := subsetExponents_injective h
    ext i
    have hmem : (π i, i) ∈ diagSet (Finset.univ : Finset (Fin n)) := by
      rw [← hset]
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hmem
    have h1 := (Prod.mk.inj hj).1
    have h2 := (Prod.mk.inj hj).2
    exact congrArg Fin.val (h1.symm.trans h2)
  · intro h1; exact (h1 (Finset.mem_univ 1)).elim

private lemma coeff_diagCompl_setPDeriv_permPoly {F : Type*} [CommSemiring F] {n : ℕ}
    {R R₀ : Finset (Fin n)} (hcard : R.card = R₀.card) :
    (setPDeriv (diagSet R) (permPoly F n)).coeff (diagComplExp R₀) =
      if R = R₀ then 1 else 0 := by
  rw [coeff_setPDeriv]
  split_ifs with hEq
  · subst hEq
    have hadd : diagComplExp R + subsetExponents (diagSet R) =
        subsetExponents (diagSet (Finset.univ : Finset (Fin n))) := by
      ext ⟨a, b⟩
      rw [Finsupp.add_apply, diagComplExp, subsetExponents_apply, subsetExponents_apply,
        subsetExponents_apply]
      by_cases hab : a = b
      · subst hab
        have hmem1 : (a, a) ∈ diagSet Rᶜ ↔ a ∉ R := by simp [diagSet]
        have hmem2 : (a, a) ∈ diagSet R ↔ a ∈ R := by simp [diagSet]
        have hmem3 : (a, a) ∈ diagSet (Finset.univ : Finset (Fin n)) := by simp [diagSet]
        by_cases ha : a ∈ R
        · simp [hmem1, hmem2, hmem3, ha]
        · simp [hmem1, hmem2, hmem3, ha]
      · have hn1 : (a, b) ∉ diagSet Rᶜ := by simp [diagSet, Ne.symm hab]
        have hn2 : (a, b) ∉ diagSet R := by simp [diagSet, Ne.symm hab]
        have hn3 : (a, b) ∉ diagSet (Finset.univ : Finset (Fin n)) := by simp [diagSet, hab]
        simp [hn1, hn2, hn3]
    have hprod : (∏ p ∈ diagSet R, ((diagComplExp R p + 1 : ℕ) : F)) = 1 := by
      refine Finset.prod_eq_one fun p hp ↦ ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
      have hnot : (i, i) ∉ diagSet Rᶜ := by simp [diagSet, hi]
      simp [diagComplExp, subsetExponents_apply, hnot]
    rw [hadd, coeff_fullDiag_permPoly, hprod, mul_one]
  · have hnotSub : ¬ R ⊆ R₀ := fun hsub ↦ hEq (Finset.eq_of_subset_of_card_le hsub hcard.ge)
    obtain ⟨i₀, hi₀R, hi₀R₀⟩ := Finset.not_subset.1 hnotSub
    have h2 : (diagComplExp R₀ + subsetExponents (diagSet R)) (i₀, i₀) = 2 := by
      rw [Finsupp.add_apply, diagComplExp, subsetExponents_apply, subsetExponents_apply]
      have hm1 : (i₀, i₀) ∈ diagSet R₀ᶜ := Finset.mem_image.2 ⟨i₀, Finset.mem_compl.2 hi₀R₀, rfl⟩
      have hm2 : (i₀, i₀) ∈ diagSet R := Finset.mem_image.2 ⟨i₀, hi₀R, rfl⟩
      simp [hm1, hm2]
    have hcoeff0 : (permPoly F n).coeff (diagComplExp R₀ + subsetExponents (diagSet R)) = 0 := by
      by_contra hne
      have hle := (mem_restrictDegree _ _ _).1 (permPoly_mem_restrictDegree F n)
        _ (mem_support_iff.2 hne) (i₀, i₀)
      omega
    rw [hcoeff0, zero_mul]

/-- The `choose(n, κ)` diagonal derivatives of the permanent are linearly independent over every
field `F`. -/
theorem linearIndependent_diag_setPDeriv_permPoly (F : Type*) [Field F] (n κ : ℕ) :
    LinearIndependent F
      (fun R : { R : Finset (Fin n) // R.card = κ } ↦ setPDeriv (diagSet R.1) (permPoly F n)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc R₀
  have h0 := congrArg (fun q : MvPolynomial (Fin n × Fin n) F ↦ q.coeff (diagComplExp R₀.1)) hc
  simp only [coeff_sum, coeff_smul, smul_eq_mul] at h0
  rw [show (0 : MvPolynomial (Fin n × Fin n) F).coeff (diagComplExp R₀.1) = 0 from rfl] at h0
  rw [Finset.sum_eq_single R₀] at h0
  · have h1 := coeff_diagCompl_setPDeriv_permPoly (F := F) (R := R₀.1) (R₀ := R₀.1) rfl
    simp only [↓reduceIte] at h1
    simpa [h1] using h0
  · intro R _ hne
    have h0' := coeff_diagCompl_setPDeriv_permPoly (F := F) (R := R.1) (R₀ := R₀.1)
      (R.2.trans R₀.2.symm)
    have hneVal : R.1 ≠ R₀.1 := fun h ↦ hne (Subtype.ext h)
    simp only [hneVal, ↓reduceIte] at h0'
    simp [h0']
  · intro hR₀; exact (hR₀ (Finset.mem_univ R₀)).elim

/-- High-order partial-derivative rank lower bound for the permanent over arbitrary fields. -/
theorem perm_high_order_der_rank (F : Type*) [Field F] (n κ : ℕ) :
    n.choose κ ≤ spdpRank (permPoly F n) κ 0 := by
  rw [spdpRank, spdpSpace_ell_zero_of_multilinear (permPoly_mem_restrictDegree F n)]
  let f : { R : Finset (Fin n) // R.card = κ } → MvPolynomial (Fin n × Fin n) F :=
    fun R ↦ setPDeriv (diagSet R.1) (permPoly F n)
  have hle : Submodule.span F (Set.range f) ≤
      Submodule.span F (Set.range fun S : { S : Finset (Fin n × Fin n) // S.card = κ } ↦
        setPDeriv S.1 (permPoly F n)) := by
    rw [Submodule.span_le]
    rintro _ ⟨R, rfl⟩
    exact Submodule.subset_span ⟨⟨diagSet R.1, (card_diagSet R.1).trans R.2⟩, rfl⟩
  have hfin : Module.Finite F
      (Submodule.span F (Set.range fun S : { S : Finset (Fin n × Fin n) // S.card = κ } ↦
        setPDeriv S.1 (permPoly F n))) :=
    Module.Finite.span_of_finite F (Set.finite_range _)
  have hcard : Fintype.card { R : Finset (Fin n) // R.card = κ } = n.choose κ := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun R : Finset (Fin n) ↦ R.card = κ) =
        Finset.powersetCard κ (Finset.univ : Finset (Fin n)) := by
      ext R; simp [Finset.mem_powersetCard]
    rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  calc n.choose κ
      = Fintype.card { R : Finset (Fin n) // R.card = κ } := hcard.symm
    _ = Module.finrank F (Submodule.span F (Set.range f)) :=
        (finrank_span_eq_card (linearIndependent_diag_setPDeriv_permPoly F n κ)).symm
    _ ≤ Module.finrank F
          (Submodule.span F (Set.range fun S : { S : Finset (Fin n × Fin n) // S.card = κ } ↦
            setPDeriv S.1 (permPoly F n))) := Submodule.finrank_mono hle

/-- Classical SPD rank lower bound for the permanent over arbitrary fields. -/
theorem stdSPDPRank_perm_ge (F : Type*) [Field F] (n κ : ℕ) :
    n.choose κ ≤ stdSPDPRank (permPoly F n) κ 0 :=
  (perm_high_order_der_rank F n κ).trans (spdpRank_le_stdSPDPRank _ κ 0)

/-- High-order partial-derivative lower bound for `Cslib.Circuits.Arithmetic.genericMatrix`. -/
theorem perm_genericMatrix_high_order_der_rank (F : Type*) [Field F] (n κ : ℕ) :
    n.choose κ ≤ spdpRank (Cslib.Circuits.Arithmetic.genericMatrix F n).permanent κ 0 := by
  have hperm : (Cslib.Circuits.Arithmetic.genericMatrix F n).permanent =
      rename finProdFinEquiv (permPoly F n) := by
    rw [Cslib.Circuits.Arithmetic.genericMatrix_eq_map_rename, permPoly,
      Matrix.permanent, Matrix.permanent, map_sum]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [map_prod]; rfl
  rw [hperm, spdpRank]
  have hmap : (spdpSpace (permPoly F n) κ 0).map (rename finProdFinEquiv).toLinearMap =
      spdpSpace (rename finProdFinEquiv (permPoly F n)) κ 0 := by
    rw [spdpSpace, spdpSpace, Submodule.map_span]
    congr 1
    ext q
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨S, T, rfl⟩, rfl⟩
      refine ⟨⟨S.1.map finProdFinEquiv.toEmbedding, by simp [S.2]⟩,
        ⟨T.1.map finProdFinEquiv.toEmbedding, by simp [T.2]⟩, ?_⟩
      change rename finProdFinEquiv
        (multilinearReduce (mlMonomial T.1 * setPDeriv S.1 (permPoly F n))) = _
      rw [multilinearReduce_rename finProdFinEquiv]
      congr 1
      rw [map_mul, rename_mlMonomial, ← setPDeriv_rename finProdFinEquiv.injective]
    · rintro ⟨S, T, rfl⟩
      let S' : { S : Finset (Fin n × Fin n) // S.card = κ } :=
        ⟨S.1.map finProdFinEquiv.symm.toEmbedding, by simp [S.2]⟩
      let T' : { T : Finset (Fin n × Fin n) // T.card ≤ 0 } :=
        ⟨T.1.map finProdFinEquiv.symm.toEmbedding, by simp [T.2]⟩
      refine ⟨multilinearReduce (mlMonomial T'.1 * setPDeriv S'.1 (permPoly F n)),
        ⟨S', T', rfl⟩, ?_⟩
      change rename finProdFinEquiv
        (multilinearReduce (mlMonomial T'.1 * setPDeriv S'.1 (permPoly F n))) = _
      rw [multilinearReduce_rename finProdFinEquiv]
      congr 1
      rw [map_mul, rename_mlMonomial, ← setPDeriv_rename finProdFinEquiv.injective]
      have hS : S'.1.map ⟨⇑finProdFinEquiv, finProdFinEquiv.injective⟩ = S.1 := by
        ext x
        simp only [S', Finset.mem_map, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨y, ⟨z, hz, hzy⟩, hyx⟩ ↦ by
            have : z = x := by rw [← hyx, ← hzy, finProdFinEquiv.apply_symm_apply]
            rwa [← this],
          fun hx ↦ ⟨finProdFinEquiv.symm x, ⟨x, hx, rfl⟩, finProdFinEquiv.apply_symm_apply x⟩⟩
      have hT : T'.1.map finProdFinEquiv.toEmbedding = T.1 := by
        ext x
        simp only [T', Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨y, ⟨z, hz, hzy⟩, hyx⟩ ↦ by
            have : z = x := by rw [← hyx, ← hzy, finProdFinEquiv.apply_symm_apply]
            rwa [← this],
          fun hx ↦ ⟨finProdFinEquiv.symm x, ⟨x, hx, rfl⟩, finProdFinEquiv.apply_symm_apply x⟩⟩
      rw [hS, hT]
  rw [← hmap,
    ((Submodule.equivMapOfInjective (rename finProdFinEquiv).toLinearMap
      (rename_injective _ finProdFinEquiv.injective) _).finrank_eq).symm, ← spdpRank]
  exact perm_high_order_der_rank F n κ

end PermanentLowerBound

end CslibFrontier.Computability.Circuit.Arithmetic.ShiftedPartialDerivatives
