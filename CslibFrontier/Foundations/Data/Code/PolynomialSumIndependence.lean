module

public import CslibFrontier.Probability.PMF.Independence
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Probability.Independence.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Independence of Subcube Sums and Point Evaluations for Random Low-Degree Polynomials

This module establishes a general finite-field linear-algebraic independence criterion and applies
it to uniformly random multivariate polynomials with bounded individual degrees:

## Main definitions

- `CslibFrontier.Code.uniLagrange`: univariate Lagrange basis polynomial on a finite subset
  `H ⊆ F`.
- `CslibFrontier.Code.mvLagrangePoly`: multivariate product Lagrange indicator on a subcube `H^k`.
- `CslibFrontier.Code.IndivDegCoeff`: finite coefficient space of `(m + k)`-variate polynomials over
  `F` with individual degrees at most `(d, d')`.
- `CslibFrontier.Code.indivPolyOfCoeff`: linear embedding of `IndivDegCoeff F m k d d'` into
  `MvPolynomial (Fin m ⊕ Fin k) F`.

## Main results

- `CslibFrontier.Code.linearMap_indep_pmf_of_surj_on_ker`: if `L₁ : V →ₗ[F] U` and
  `L₂ : V →ₗ[F] W` on finite `F`-vector spaces satisfy `L₁(ker L₂) = Im(L₁)`, then under the uniform
  distribution on `V`, `L₁` and `L₂` are independent (exact PMF product factorization).
- `CslibFrontier.Code.sum_indep_pmf`: for a finite field `F`, `H ⊆ F`, `d' ≥ 2 (|H| - 1)`, and any
  query set `Q ⊆ F^m × F^k` with `|Q| < |H|^k`, the subcube sums
  `(∑_{y ∈ H^k} Z(α, y))_{α ∈ F^m}` and the point evaluations `(Z(q))_{q ∈ Q}` of a uniformly random
  polynomial `Z` of individual degrees at most `(d, d')` factor as a product PMF.
- `CslibFrontier.Code.sum_indep`: measure-theoretic `ProbabilityTheory.IndepFun` formulation of
  `sum_indep_pmf` over discrete measurable spaces.
-/

public section

namespace CslibFrontier.Code

open Finset Cslib.Probability

/-- Lift a univariate polynomial `p` into the `i`-th variable of `MvPolynomial (Fin m) F`. -/
noncomputable def liftUni {F : Type*} [CommRing F] {m : ℕ} (i : Fin m) (p : Polynomial F) :
    MvPolynomial (Fin m) F :=
  Polynomial.aeval (MvPolynomial.X i) p

/-- Evaluating `liftUni i p` at `x` equals evaluating `p` at `x i`. -/
theorem eval_liftUni {F : Type*} [CommRing F] {m : ℕ} (i : Fin m) (p : Polynomial F)
    (x : Fin m → F) : MvPolynomial.eval x (liftUni i p) = p.eval (x i) := by
  unfold liftUni
  have hcomp : (MvPolynomial.eval x).comp (Polynomial.aeval (MvPolynomial.X i)).toRingHom =
      Polynomial.evalRingHom (x i) := by
    apply Polynomial.ringHom_ext
    · intro a; simp
    · simp
  simpa [Polynomial.coe_evalRingHom] using congrArg (fun h => h p) hcomp

/-- Individual degree bound for `liftUni i p`. -/
theorem degreeOf_liftUni_le {F : Type*} [CommRing F] {m : ℕ} (i j : Fin m) (p : Polynomial F) :
    (liftUni i p).degreeOf j ≤ if j = i then p.natDegree else 0 := by
  unfold liftUni
  have hX : (MvPolynomial.X (R := F) i).degreeOf j ≤ if j = i then 1 else 0 := by
    rw [MvPolynomial.degreeOf_eq_sup]
    refine Finset.sup_le fun s hs => ?_
    have hs_eq : s = Finsupp.single i 1 := by
      have hsub := MvPolynomial.support_monomial_subset (s := Finsupp.single i 1) (a := (1 : F))
      exact Finset.mem_singleton.mp (hsub hs)
    rw [hs_eq, Finsupp.single_apply]
    by_cases hji : j = i
    · subst hji; simp
    · have hij : i ≠ j := Ne.symm hji
      simp [hji, hij]
  have hpow : ∀ k : ℕ, (MvPolynomial.X (R := F) i ^ k).degreeOf j ≤
      k * (if j = i then 1 else 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ]
        refine (MvPolynomial.degreeOf_mul_le j _ _).trans ?_
        have := Nat.add_le_add ih hX
        linarith
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  refine (MvPolynomial.degreeOf_sum_le j _ _).trans ?_
  refine Finset.sup_le fun k hk => ?_
  have hk_le : k ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  refine (MvPolynomial.degreeOf_mul_le j _ _).trans ?_
  rw [← MvPolynomial.C_eq_algebraMap, MvPolynomial.degreeOf_C, zero_add]
  refine (hpow k).trans ?_
  split_ifs with hji
  · simpa using hk_le
  · simp

/-- Univariate Lagrange basis polynomial on a finite subset `H ⊆ F` centered at `h₀`. -/
noncomputable def uniLagrange {F : Type*} [Field F] [DecidableEq F]
    (H : Finset F) (h₀ : F) : Polynomial F :=
  ∏ b ∈ H.erase h₀, Polynomial.C ((h₀ - b)⁻¹) * (Polynomial.X - Polynomial.C b)

/-- Degree upper bound for `uniLagrange H h₀`. -/
theorem natDegree_uniLagrange_le {F : Type*} [Field F] [DecidableEq F]
    (H : Finset F) (h₀ : F) : (uniLagrange H h₀).natDegree ≤ (H.erase h₀).card := by
  unfold uniLagrange
  calc (∏ b ∈ H.erase h₀, Polynomial.C ((h₀ - b)⁻¹) * (Polynomial.X - Polynomial.C b)).natDegree
      ≤ ∑ b ∈ H.erase h₀,
          (Polynomial.C ((h₀ - b)⁻¹) * (Polynomial.X - Polynomial.C b)).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _b ∈ H.erase h₀, 1 := by
        refine Finset.sum_le_sum fun b _ => ?_
        calc (Polynomial.C ((h₀ - b)⁻¹) * (Polynomial.X - Polynomial.C b)).natDegree
            ≤ (Polynomial.C ((h₀ - b)⁻¹)).natDegree + (Polynomial.X - Polynomial.C b).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + max Polynomial.X.natDegree (Polynomial.C b).natDegree := by
              rw [Polynomial.natDegree_C]
              exact Nat.add_le_add_left (Polynomial.natDegree_sub_le _ _) 0
          _ ≤ 1 := by simp
    _ = (H.erase h₀).card := by simp

/-- `uniLagrange H h₀` evaluates to `1` at `h₀`. -/
theorem eval_uniLagrange_self {F : Type*} [Field F] [DecidableEq F]
    (H : Finset F) (h₀ : F) : (uniLagrange H h₀).eval h₀ = 1 := by
  unfold uniLagrange
  rw [← Polynomial.coe_evalRingHom, map_prod]
  refine Finset.prod_eq_one fun b hb => ?_
  have hne : h₀ - b ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hb).1.symm
  simp [Polynomial.coe_evalRingHom, inv_mul_cancel₀ hne]

/-- `uniLagrange H h₀` vanishes on every element of `H \ {h₀}`. -/
theorem eval_uniLagrange_of_ne {F : Type*} [Field F] [DecidableEq F]
    {H : Finset F} {h₀ b : F} (hb : b ∈ H) (hne : b ≠ h₀) :
    (uniLagrange H h₀).eval b = 0 := by
  unfold uniLagrange
  rw [← Polynomial.coe_evalRingHom, map_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hb⟩) ?_
  simp [Polynomial.coe_evalRingHom]

/-- Multivariate product Lagrange indicator on a subcube `H^k`, evaluating to `1` at `u` and `0` at
all other points of `H^k`, with individual degree at most `|H| - 1`. -/
noncomputable def mvLagrangePoly {F : Type*} [Field F] [DecidableEq F] {k : ℕ}
    (H : Finset F) (u : Fin k → H) : MvPolynomial (Fin k) F :=
  ∏ i : Fin k, liftUni i (uniLagrange H (u i : F))

/-- `mvLagrangePoly H u` evaluates to `1` at `u`. -/
theorem eval_mvLagrangePoly_self {F : Type*} [Field F] [DecidableEq F] {k : ℕ}
    (H : Finset F) (u : Fin k → H) :
    MvPolynomial.eval (fun i => (u i : F)) (mvLagrangePoly H u) = 1 := by
  unfold mvLagrangePoly
  rw [map_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [eval_liftUni, eval_uniLagrange_self]

/-- `mvLagrangePoly H u` vanishes at every point `v ≠ u` of `H^k`. -/
theorem eval_mvLagrangePoly_of_ne {F : Type*} [Field F] [DecidableEq F] {k : ℕ}
    (H : Finset F) {u v : Fin k → H} (hvu : v ≠ u) :
    MvPolynomial.eval (fun i => (v i : F)) (mvLagrangePoly H u) = 0 := by
  have hcoord : ∃ i : Fin k, (v i : F) ≠ (u i : F) := by
    by_contra h
    push Not at h
    exact hvu (funext fun i => Subtype.ext (h i))
  obtain ⟨i, hi⟩ := hcoord
  unfold mvLagrangePoly
  rw [map_prod]
  refine Finset.prod_eq_zero (mem_univ i) ?_
  rw [eval_liftUni]
  exact eval_uniLagrange_of_ne (v i).2 hi

/-- Each individual degree of `mvLagrangePoly H u` is at most `|H| - 1`. -/
theorem degreeOf_mvLagrangePoly_le {F : Type*} [Field F] [DecidableEq F] {k : ℕ}
    (H : Finset F) (u : Fin k → H) (j : Fin k) :
    (mvLagrangePoly H u).degreeOf j ≤ H.card - 1 := by
  unfold mvLagrangePoly
  have hprod_le : ∀ (s : Finset (Fin k)) (f : Fin k → MvPolynomial (Fin k) F),
      (∏ i ∈ s, f i).degreeOf j ≤ ∑ i ∈ s, (f i).degreeOf j := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.sum_cons]
        exact (MvPolynomial.degreeOf_mul_le j _ _).trans (Nat.add_le_add_left ih _)
  calc (∏ i : Fin k, liftUni i (uniLagrange H (u i : F))).degreeOf j
      ≤ ∑ i : Fin k, (liftUni i (uniLagrange H (u i : F))).degreeOf j := hprod_le _ _
    _ ≤ ∑ i : Fin k, (if j = i then (uniLagrange H (u i : F)).natDegree else 0) :=
        Finset.sum_le_sum fun i _ => degreeOf_liftUni_le i j _
    _ = (uniLagrange H (u j : F)).natDegree := by simp
    _ ≤ (H.erase (u j : F)).card := natDegree_uniLagrange_le H (u j : F)
    _ = H.card - 1 := Finset.card_erase_of_mem (u j).2

private noncomputable def partialEvalRight {F : Type*} [CommRing F] {m k : ℕ}
    (P : MvPolynomial (Fin m ⊕ Fin k) F) (y : Fin k → F) : MvPolynomial (Fin m) F :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun j => MvPolynomial.C (y j))) P

private theorem eval_partialEvalRight {F : Type*} [CommRing F] {m k : ℕ}
    (P : MvPolynomial (Fin m ⊕ Fin k) F) (x : Fin m → F) (y : Fin k → F) :
    MvPolynomial.eval x (partialEvalRight P y) = MvPolynomial.eval (Sum.elim x y) P := by
  unfold partialEvalRight
  have hcomp : (MvPolynomial.eval x).comp
      (MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun j => MvPolynomial.C (y j)))).toRingHom =
      MvPolynomial.eval (Sum.elim x y) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro v; cases v <;> simp
  exact congrArg (fun h => h P) hcomp

private theorem uniformOfFintype_map_apply {V α : Type*} [Fintype V] [Nonempty V]
    [DecidableEq α] (f : V → α) (y : α) :
    ((PMF.uniformOfFintype V).map f) y =
      (#(univ.filter fun v : V => f v = y) : ENNReal) * (Fintype.card V : ENNReal)⁻¹ := by
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, eq_comm (a := y)]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

private theorem card_filter_linearMap_eq {F V X : Type*} [Field F]
    [AddCommGroup V] [Module F V] [Fintype V]
    [AddCommGroup X] [Module F X] [DecidableEq X]
    (L : V →ₗ[F] X) (v₀ : V) :
    #(univ.filter fun v : V => L v = L v₀) = #(univ.filter fun v : V => L v = 0) := by
  refine Finset.card_bij (fun v _ => v - v₀)
    (fun v hv => by
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      rw [map_sub, hv, sub_self])
    (fun v₁ _ v₂ _ h => sub_left_injective h)
    (fun z hz => by
      simp only [mem_filter, mem_univ, true_and] at hz
      refine ⟨z + v₀, ?_, add_sub_cancel_right z v₀⟩
      simp only [mem_filter, mem_univ, true_and, map_add, hz, zero_add])

/-- Finite-field linear-map independence criterion: if `L₁ : V →ₗ[F] U` and `L₂ : V →ₗ[F] W` on
finite `F`-vector spaces satisfy `L₁(ker L₂) = Im(L₁)`, then under the uniform distribution on `V`,
`L₁` and `L₂` are independent (exact PMF product factorization). -/
theorem linearMap_indep_pmf_of_surj_on_ker {F V U W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [Fintype V]
    [AddCommGroup U] [Module F U]
    [AddCommGroup W] [Module F W]
    (L₁ : V →ₗ[F] U) (L₂ : V →ₗ[F] W)
    (hsurj : ∀ v : V, ∃ z ∈ LinearMap.ker L₂, L₁ z = L₁ v) :
    (PMF.uniformOfFintype V).map (fun v => (L₁ v, L₂ v)) =
      ((PMF.uniformOfFintype V).map L₁).bind fun u =>
        ((PMF.uniformOfFintype V).map L₂).map fun w => (u, w) := by
  classical
  ext ⟨u, w⟩
  have hcardV_ne : (Fintype.card V : ENNReal) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [uniformOfFintype_map_apply (fun v => (L₁ v, L₂ v)) (u, w), PMF.bind_apply]
  have hterm : ∀ u' : U,
      ((PMF.uniformOfFintype V).map L₁) u' *
        (((PMF.uniformOfFintype V).map L₂).map fun w' => (u', w')) (u, w) =
      if u' = u then
        ((PMF.uniformOfFintype V).map L₁) u * ((PMF.uniformOfFintype V).map L₂) w
      else 0 := by
    intro u'
    by_cases hu : u' = u
    · subst hu
      rw [ite_eq_left rfl]
      congr 1
      rw [PMF.map_apply, tsum_eq_single w]
      · simp
      · intro w' hne
        simp [hne.symm]
    · rw [ite_eq_right hu]
      have h0 : (((PMF.uniformOfFintype V).map L₂).map fun w' => (u', w')) (u, w) = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro w'
        split_ifs with h
        · exact absurd (Prod.mk.inj h).1.symm hu
        · rfl
      rw [h0, mul_zero]
  simp_rw [hterm]
  rw [tsum_ite_eq, uniformOfFintype_map_apply L₁ u, uniformOfFintype_map_apply L₂ w]
  have hfib_eq :
      #(univ.filter fun v : V => (L₁ v, L₂ v) = (u, w)) * Fintype.card V =
        #(univ.filter fun v : V => L₁ v = u) * #(univ.filter fun v : V => L₂ v = w) := by
    by_cases hu : ∃ v₁ : V, L₁ v₁ = u
    · by_cases hw : ∃ v₂ : V, L₂ v₂ = w
      · obtain ⟨v₁, rfl⟩ := hu
        obtain ⟨v₂, rfl⟩ := hw
        obtain ⟨z₀, hz₀_ker, hz₀_eq⟩ := hsurj (v₁ - v₂)
        have hv₀_L1 : L₁ (v₂ + z₀) = L₁ v₁ := by
          rw [map_add, hz₀_eq, map_sub]; abel
        have hv₀_L2 : L₂ (v₂ + z₀) = L₂ v₂ := by
          rw [map_add, LinearMap.mem_ker.mp hz₀_ker, add_zero]
        let L12 : V →ₗ[F] U × W := L₁.prod L₂
        have hfib12 : #(univ.filter fun v : V => (L₁ v, L₂ v) = (L₁ v₁, L₂ v₂)) =
            #(univ.filter fun v : V => L12 v = 0) := by
          have hEq : (L₁ v₁, L₂ v₂) = L12 (v₂ + z₀) := Prod.ext hv₀_L1.symm hv₀_L2.symm
          rw [hEq]
          exact card_filter_linearMap_eq L12 (v₂ + z₀)
        have hfib1 : #(univ.filter fun v : V => L₁ v = L₁ v₁) =
            #(univ.filter fun v : V => L₁ v = 0) := card_filter_linearMap_eq L₁ v₁
        have hfib2 : #(univ.filter fun v : V => L₂ v = L₂ v₂) =
            #(univ.filter fun v : V => L₂ v = 0) := card_filter_linearMap_eq L₂ v₂
        rw [hfib12, hfib1, hfib2]
        let Im1 : Finset U := univ.image L₁
        have hcardV : Fintype.card V = #Im1 * #(univ.filter fun v : V => L₁ v = 0) := by
          have hpart : Fintype.card V = ∑ u' ∈ Im1, #(univ.filter fun v : V => L₁ v = u') := by
            rw [← Finset.card_univ, ← Finset.card_biUnion]
            · congr 1; ext v; simp [Im1]
            · intro u₁ _ u₂ _ hne
              simp only [Function.onFun, Finset.disjoint_left]
              intro v hv1 hv2
              simp only [mem_filter, mem_univ, true_and] at hv1 hv2
              exact hne (hv1.symm.trans hv2)
          rw [hpart]
          have hconst : ∀ u' ∈ Im1, #(univ.filter fun v : V => L₁ v = u') =
              #(univ.filter fun v : V => L₁ v = 0) := by
            intro u' hu'
            obtain ⟨v', _, rfl⟩ := mem_image.mp hu'
            exact card_filter_linearMap_eq L₁ v'
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
        have hcardK2 : #(univ.filter fun v : V => L₂ v = 0) =
            #Im1 * #(univ.filter fun v : V => L12 v = 0) := by
          have hpart : #(univ.filter fun v : V => L₂ v = 0) =
              ∑ u' ∈ Im1, #(univ.filter fun v : V => L₂ v = 0 ∧ L₁ v = u') := by
            rw [← Finset.card_biUnion]
            · congr 1; ext v; simp [Im1]
            · intro u₁ _ u₂ _ hne
              simp only [Function.onFun, Finset.disjoint_left]
              intro v hv1 hv2
              simp only [mem_filter, mem_univ, true_and] at hv1 hv2
              exact hne (hv1.2.symm.trans hv2.2)
          rw [hpart]
          have hconst : ∀ u' ∈ Im1,
              #(univ.filter fun v : V => L₂ v = 0 ∧ L₁ v = u') =
                #(univ.filter fun v : V => L12 v = 0) := by
            intro u' hu'
            obtain ⟨v', _, rfl⟩ := mem_image.mp hu'
            obtain ⟨z', hz'_ker, hz'_eq⟩ := hsurj v'
            refine Finset.card_bij (fun v _ => v - z')
              (fun v hv => by
                simp only [mem_filter, mem_univ, true_and] at hv ⊢
                ext
                · simp [L12, map_sub, hv.2, hz'_eq]
                · simp [L12, map_sub, hv.1, LinearMap.mem_ker.mp hz'_ker])
              (fun v₁ _ v₂ _ h => sub_left_injective h)
              (fun k hk => by
                simp only [mem_filter, mem_univ, true_and] at hk
                have hk1 : L₁ k = 0 := congrArg Prod.fst hk
                have hk2 : L₂ k = 0 := congrArg Prod.snd hk
                refine ⟨k + z', ?_, add_sub_cancel_right k z'⟩
                simp only [mem_filter, mem_univ, true_and, map_add, hk1, hk2,
                  LinearMap.mem_ker.mp hz'_ker, hz'_eq, zero_add])
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
        rw [hcardV, hcardK2]
        ring
      · have h0L : #(univ.filter fun v : V => (L₁ v, L₂ v) = (u, w)) = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro v _ hEq
          exact hw ⟨v, (Prod.mk.inj hEq).2⟩
        have h0R : #(univ.filter fun v : V => L₂ v = w) = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro v _ hEq
          exact hw ⟨v, hEq⟩
        rw [h0L, h0R, zero_mul, mul_zero]
    · have h0L : #(univ.filter fun v : V => (L₁ v, L₂ v) = (u, w)) = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _ hEq
        exact hu ⟨v, (Prod.mk.inj hEq).1⟩
      have h0R : #(univ.filter fun v : V => L₁ v = u) = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _ hEq
        exact hu ⟨v, hEq⟩
      rw [h0L, h0R, zero_mul, zero_mul]
  have hcast :
      (#(univ.filter fun v : V => (L₁ v, L₂ v) = (u, w)) : ENNReal) * (Fintype.card V : ENNReal) =
        (#(univ.filter fun v : V => L₁ v = u) : ENNReal) *
          (#(univ.filter fun v : V => L₂ v = w) : ENNReal) := by
    exact_mod_cast hfib_eq
  calc (#(univ.filter fun v : V => (L₁ v, L₂ v) = (u, w)) : ENNReal) *
        (Fintype.card V : ENNReal)⁻¹
      = (#(univ.filter fun v : V => (L₁ v, L₂ v) = (u, w)) : ENNReal) *
          (Fintype.card V : ENNReal) * ((Fintype.card V : ENNReal)⁻¹ *
            (Fintype.card V : ENNReal)⁻¹) := by
          rw [mul_assoc, ← mul_assoc (Fintype.card V : ENNReal),
            ENNReal.mul_inv_cancel hcardV_ne (ENNReal.natCast_ne_top _), one_mul]
    _ = (#(univ.filter fun v : V => L₁ v = u) : ENNReal) *
          (#(univ.filter fun v : V => L₂ v = w) : ENNReal) *
          ((Fintype.card V : ENNReal)⁻¹ * (Fintype.card V : ENNReal)⁻¹) := by
          rw [hcast]
    _ = (#(univ.filter fun v : V => L₁ v = u) : ENNReal) * (Fintype.card V : ENNReal)⁻¹ *
          ((#(univ.filter fun v : V => L₂ v = w) : ENNReal) * (Fintype.card V : ENNReal)⁻¹) := by
          ring

/-- Coefficient space for `(m + k)`-variate polynomials over `F` with individual degree at most `d`
in the first `m` variables and at most `d'` in the remaining `k` variables. -/
abbrev IndivDegCoeff (F : Type*) (m k d d' : ℕ) : Type _ :=
  ((Fin m → Fin (d + 1)) × (Fin k → Fin (d' + 1))) → F

/-- Exponent vector in `(Fin m ⊕ Fin k) →₀ ℕ` corresponding to an individual-degree exponent
pair. -/
noncomputable def indivExpFinsupp {m k d d' : ℕ}
    (e : (Fin m → Fin (d + 1)) × (Fin k → Fin (d' + 1))) : (Fin m ⊕ Fin k) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (fun i => (e.1 i).1) (fun j => (e.2 j).1))

/-- Injectivity of `indivExpFinsupp`. -/
theorem indivExpFinsupp_injective {m k d d' : ℕ} :
    Function.Injective (indivExpFinsupp (m := m) (k := k) (d := d) (d' := d')) := by
  intro e₁ e₂ h
  have hfun := Finsupp.equivFunOnFinite.symm.injective h
  ext i
  · exact congrArg (fun f => f (.inl i)) hfun
  · exact congrArg (fun f => f (.inr i)) hfun

/-- Linear embedding of `IndivDegCoeff F m k d d'` into `MvPolynomial (Fin m ⊕ Fin k) F`. -/
noncomputable def indivPolyOfCoeff {F : Type*} [CommSemiring F] (m k d d' : ℕ) :
    IndivDegCoeff F m k d d' →ₗ[F] MvPolynomial (Fin m ⊕ Fin k) F where
  toFun c := ∑ e : (Fin m → Fin (d + 1)) × (Fin k → Fin (d' + 1)),
    MvPolynomial.monomial (indivExpFinsupp e) (c e)
  map_add' c₁ c₂ := by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' a c := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [MvPolynomial.smul_monomial, smul_eq_mul]

/-- Coefficient extraction from `indivPolyOfCoeff`. -/
theorem coeff_indivPolyOfCoeff {F : Type*} [CommSemiring F] {m k d d' : ℕ}
    (c : IndivDegCoeff F m k d d') (e : (Fin m → Fin (d + 1)) × (Fin k → Fin (d' + 1))) :
    (indivPolyOfCoeff m k d d' c).coeff (indivExpFinsupp e) = c e := by
  simp only [indivPolyOfCoeff, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single e]
  · simp
  · intro e' _ hne
    exact ite_eq_right fun h => hne (indivExpFinsupp_injective h)
  · intro h; exact absurd (mem_univ e) h

/-- Individual degree bound on the left block of variables for `indivPolyOfCoeff`. -/
theorem degreeOf_indivPolyOfCoeff_inl_le {F : Type*} [CommSemiring F] {m k d d' : ℕ}
    (c : IndivDegCoeff F m k d d') (i : Fin m) :
    (indivPolyOfCoeff m k d d' c).degreeOf (Sum.inl i) ≤ d := by
  simp only [indivPolyOfCoeff, LinearMap.coe_mk, AddHom.coe_mk]
  refine (MvPolynomial.degreeOf_sum_le (Sum.inl i) _ _).trans (Finset.sup_le fun e _ => ?_)
  rw [MvPolynomial.degreeOf_eq_sup]
  refine Finset.sup_le fun s hs => ?_
  have hEq : s = indivExpFinsupp e :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs)
  rw [hEq]
  simpa [indivExpFinsupp] using Nat.lt_succ_iff.mp (e.1 i).isLt

/-- Individual degree bound on the right block of variables for `indivPolyOfCoeff`. -/
theorem degreeOf_indivPolyOfCoeff_inr_le {F : Type*} [CommSemiring F] {m k d d' : ℕ}
    (c : IndivDegCoeff F m k d d') (j : Fin k) :
    (indivPolyOfCoeff m k d d' c).degreeOf (Sum.inr j) ≤ d' := by
  simp only [indivPolyOfCoeff, LinearMap.coe_mk, AddHom.coe_mk]
  refine (MvPolynomial.degreeOf_sum_le (Sum.inr j) _ _).trans (Finset.sup_le fun e _ => ?_)
  rw [MvPolynomial.degreeOf_eq_sup]
  refine Finset.sup_le fun s hs => ?_
  have hEq : s = indivExpFinsupp e :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs)
  rw [hEq]
  simpa [indivExpFinsupp] using Nat.lt_succ_iff.mp (e.2 j).isLt

/-- Surjectivity of `indivPolyOfCoeff` onto polynomials with individual degrees at most `(d, d')`.
-/
theorem exists_indivPolyOfCoeff_eq {F : Type*} [CommSemiring F] {m k d d' : ℕ}
    (P : MvPolynomial (Fin m ⊕ Fin k) F)
    (hP_inl : ∀ i : Fin m, P.degreeOf (.inl i) ≤ d)
    (hP_inr : ∀ j : Fin k, P.degreeOf (.inr j) ≤ d') :
    ∃ c : IndivDegCoeff F m k d d', indivPolyOfCoeff m k d d' c = P := by
  refine ⟨fun e => P.coeff (indivExpFinsupp e), ?_⟩
  ext s
  by_cases hs : (∀ i : Fin m, s (.inl i) ≤ d) ∧ (∀ j : Fin k, s (.inr j) ≤ d')
  · let e : (Fin m → Fin (d + 1)) × (Fin k → Fin (d' + 1)) :=
      (fun i => ⟨s (.inl i), Nat.lt_succ_of_le (hs.1 i)⟩,
       fun j => ⟨s (.inr j), Nat.lt_succ_of_le (hs.2 j)⟩)
    have hs_eq : indivExpFinsupp e = s := by
      ext v
      cases v <;> simp [indivExpFinsupp, e]
    rw [← hs_eq, coeff_indivPolyOfCoeff]
  · have hP0 : P.coeff s = 0 := by
      by_contra hne
      apply hs
      have hmem : s ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
      refine ⟨fun i => ?_, fun j => ?_⟩
      · exact (MvPolynomial.le_degreeOf_of_mem_support (Sum.inl i) hmem).trans (hP_inl i)
      · exact (MvPolynomial.le_degreeOf_of_mem_support (Sum.inr j) hmem).trans (hP_inr j)
    rw [hP0]
    simp only [indivPolyOfCoeff, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial]
    refine Finset.sum_eq_zero fun e _ => ?_
    refine ite_eq_right fun hEq => ?_
    exfalso
    apply hs
    rw [← hEq]
    refine ⟨fun i => ?_, fun j => ?_⟩
    · simpa [indivExpFinsupp] using Nat.lt_succ_iff.mp (e.1 i).isLt
    · simpa [indivExpFinsupp] using Nat.lt_succ_iff.mp (e.2 j).isLt

private theorem exists_eval_ne_zero_on_subcube {F : Type*} [Field F] {k : ℕ}
    (H : Finset F) (U : MvPolynomial (Fin k) F) (hU_ne : U ≠ 0)
    (hU_deg : ∀ j : Fin k, U.degreeOf j < H.card) :
    ∃ h₀ : Fin k → H, MvPolynomial.eval (fun j => (h₀ j : F)) U ≠ 0 := by
  induction k with
  | zero =>
      refine ⟨Fin.elim0, ?_⟩
      intro h0
      apply hU_ne
      have hconst := MvPolynomial.eq_C_of_isEmpty U
      rw [hconst, MvPolynomial.eval_C] at h0
      rw [hconst, h0, map_zero]
  | succ k ih =>
      let p : Polynomial (MvPolynomial (Fin k) F) := MvPolynomial.finSuccEquiv F k U
      have hp_ne : p ≠ 0 := fun h0 => hU_ne ((MvPolynomial.finSuccEquiv F k).map_eq_zero_iff.mp h0)
      have hp_deg : p.natDegree < H.card := by
        rw [show p.natDegree = U.degreeOf 0 from MvPolynomial.natDegree_finSuccEquiv U]
        exact hU_deg 0
      let c_top : MvPolynomial (Fin k) F := p.leadingCoeff
      have hc_ne : c_top ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
      have hc_deg : ∀ j : Fin k, c_top.degreeOf j < H.card := fun j =>
        lt_of_le_of_lt (MvPolynomial.degreeOf_coeff_finSuccEquiv U j p.natDegree) (hU_deg j.succ)
      obtain ⟨h_tail, hh_tail⟩ := ih c_top hc_ne hc_deg
      let q : Polynomial F := p.map (MvPolynomial.eval fun j => (h_tail j : F))
      have hq_ne : q ≠ 0 := by
        intro hq0
        have hcoeff := congrArg (fun r : Polynomial F => r.coeff p.natDegree) hq0
        simp only [q, Polynomial.coeff_map, Polynomial.coeff_zero,
          Polynomial.coeff_natDegree] at hcoeff
        exact hh_tail hcoeff
      have hq_deg : q.natDegree < H.card :=
        lt_of_le_of_lt Polynomial.natDegree_map_le hp_deg
      have hroot : ∃ a ∈ H, q.eval a ≠ 0 := by
        by_contra hall
        push Not at hall
        have hsub : H.val ⊆ q.roots := fun a ha =>
          (Polynomial.mem_roots hq_ne).mpr (hall a ha)
        have hle : H.card ≤ q.natDegree :=
          calc H.card = H.val.card := rfl
            _ ≤ q.roots.card := Multiset.card_le_card ((Multiset.le_iff_subset H.nodup).mpr hsub)
            _ ≤ q.natDegree := Polynomial.card_roots' q
        omega
      obtain ⟨a, haH, hqa⟩ := hroot
      let h_full : Fin (k + 1) → H := Fin.cons ⟨a, haH⟩ h_tail
      refine ⟨h_full, ?_⟩
      have heval_eq : MvPolynomial.eval (fun j => (h_full j : F)) U = q.eval a := by
        have hfun : (fun j : Fin (k + 1) => (h_full j : F)) =
            Fin.cons a (fun j : Fin k => (h_tail j : F)) := by
          funext j
          refine Fin.cases rfl (fun _ => rfl) j
        rw [hfun]
        exact MvPolynomial.eval_eq_eval_mv_eval' (fun j => (h_tail j : F)) a U
      rw [heval_eq]
      exact hqa

/-- Independence of subcube sums and bounded point evaluations (PMF product form): for any finite
field `F`, `H ⊆ F`, `d' ≥ 2 (|H| - 1)`, and query set `Q ⊆ F^m × F^k` with `|Q| < |H|^k`, when `Z`
is uniformly random in `IndivDegCoeff F m k d d'`, the subcube sums
`(∑_{y ∈ H^k} Z(α, y))_{α ∈ F^m}` and the point evaluations `(Z(q))_{q ∈ Q}` are independent. -/
theorem sum_indep_pmf {F : Type*} [Field F] [Fintype F]
    {m k d d' : ℕ} (H : Finset F) (hd' : 2 * (H.card - 1) ≤ d')
    (Q : Finset ((Fin m → F) × (Fin k → F))) (hQ : Q.card < H.card ^ k) :
    let sumMap : IndivDegCoeff F m k d d' → ((Fin m → F) → F) := fun c α =>
      ∑ y : Fin k → H,
        MvPolynomial.eval (Sum.elim α fun j => (y j : F)) (indivPolyOfCoeff m k d d' c)
    let evalMap : IndivDegCoeff F m k d d' → (Q → F) := fun c q =>
      MvPolynomial.eval (Sum.elim q.1.1 q.1.2) (indivPolyOfCoeff m k d d' c)
    (PMF.uniformOfFintype (IndivDegCoeff F m k d d')).map (fun c => (sumMap c, evalMap c)) =
      ((PMF.uniformOfFintype (IndivDegCoeff F m k d d')).map sumMap).bind fun s =>
        ((PMF.uniformOfFintype (IndivDegCoeff F m k d d')).map evalMap).map fun e => (s, e) := by
  classical
  let L₁ : IndivDegCoeff F m k d d' →ₗ[F] ((Fin m → F) → F) :=
    { toFun := fun c α =>
        ∑ y : Fin k → H,
          MvPolynomial.eval (Sum.elim α fun j => (y j : F)) (indivPolyOfCoeff m k d d' c)
      map_add' := fun c₁ c₂ => funext fun α => by
        simp only [map_add, Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := fun a c => funext fun α => by
        simp only [map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
          Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum] }
  let L₂ : IndivDegCoeff F m k d d' →ₗ[F] (Q → F) :=
    { toFun := fun c q =>
        MvPolynomial.eval (Sum.elim q.1.1 q.1.2) (indivPolyOfCoeff m k d d' c)
      map_add' := fun c₁ c₂ => funext fun q => by simp
      map_smul' := fun a c => funext fun q => by
        simp [MvPolynomial.smul_eq_C_mul] }
  refine linearMap_indep_pmf_of_surj_on_ker L₁ L₂ ?_
  intro c
  by_cases hQ_empty : Q = ∅
  · refine ⟨c, ?_, rfl⟩
    rw [LinearMap.mem_ker]
    funext q
    exact (Finset.notMem_empty q.1 (hQ_empty ▸ q.2)).elim
  have hQ_pos : 0 < Q.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hQ_empty)
  have hH_pos : 0 < H.card := by
    by_contra h0
    have hcard0 : H.card = 0 := by omega
    by_cases hk0 : k = 0
    · exact hQ_empty (by simpa [hk0] using hQ)
    · rw [hcard0, zero_pow hk0] at hQ; omega
  let S : Finset (Fin k → F) := Q.image Prod.snd
  have hS_lt : S.card < H.card ^ k := lt_of_le_of_lt Finset.card_image_le hQ
  let W₁ := (Fin k → Fin H.card) → F
  let polyW : W₁ →ₗ[F] MvPolynomial (Fin k) F :=
    { toFun := fun w => ∑ e : Fin k → Fin H.card,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j => (e j).1) (w e)
      map_add' := fun w₁ w₂ => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ =>
          map_add (MvPolynomial.monomial _) (w₁ e) (w₂ e)
      map_smul' := fun a w => by
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun e _ => by
          rw [MvPolynomial.smul_monomial, Pi.smul_apply, smul_eq_mul] }
  have hpolyW_inj : Function.Injective polyW := by
    intro w₁ w₂ hEq
    funext e
    have hc := congrArg (fun P : MvPolynomial (Fin k) F =>
      P.coeff (Finsupp.equivFunOnFinite.symm fun j => (e j).1)) hEq
    have hcoeff : ∀ w : W₁, (polyW w).coeff (Finsupp.equivFunOnFinite.symm fun j => (e j).1) =
        w e := fun w => by
      simp only [polyW, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single e]
      · simp
      · intro e' _ hne
        refine ite_eq_right fun h => hne ?_
        have hfun := Finsupp.equivFunOnFinite.symm.injective h
        exact funext fun j => Fin.ext (congrFun hfun j)
      · intro h; exact absurd (mem_univ e) h
    rwa [hcoeff w₁, hcoeff w₂] at hc
  let evS : W₁ →ₗ[F] (S → F) :=
    { toFun := fun w y => MvPolynomial.eval y.1 (polyW w)
      map_add' := fun w₁ w₂ => funext fun y => by simp
      map_smul' := fun a w => funext fun y => by simp }
  have hcard_lt : Fintype.card (S → F) < Fintype.card W₁ := by
    simp only [W₁, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    exact Nat.pow_lt_pow_right Fintype.one_lt_card hS_lt
  obtain ⟨w₁, w₂, hne_w, hev_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt evS hcard_lt
  let U : MvPolynomial (Fin k) F := polyW (w₁ - w₂)
  have hU_ne : U ≠ 0 :=
    fun h0 => hne_w (sub_eq_zero.mp (hpolyW_inj (h0.trans (map_zero polyW).symm)))
  have hU_vanish : ∀ y ∈ S, MvPolynomial.eval y U = 0 := by
    intro y hy
    have := congrFun hev_eq ⟨y, hy⟩
    simp only [evS, LinearMap.coe_mk, AddHom.coe_mk] at this
    simp [U, map_sub, this]
  have hU_deg : ∀ j : Fin k, U.degreeOf j < H.card := by
    intro j
    simp only [U, polyW, LinearMap.coe_mk, AddHom.coe_mk]
    refine lt_of_le_of_lt (MvPolynomial.degreeOf_sum_le j _ _) ?_
    refine lt_of_le_of_lt (Finset.sup_le fun e _ => ?_) (by omega : H.card - 1 < H.card)
    rw [MvPolynomial.degreeOf_eq_sup]
    refine Finset.sup_le fun s hs => ?_
    have hEq : s = Finsupp.equivFunOnFinite.symm (fun i => (e i).1) :=
      Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs)
    rw [hEq]
    simpa using Nat.le_sub_one_of_lt (e j).isLt
  obtain ⟨h₀, hh₀⟩ := exists_eval_ne_zero_on_subcube H U hU_ne hU_deg
  let G : MvPolynomial (Fin k) F :=
    MvPolynomial.C ((MvPolynomial.eval (fun j => (h₀ j : F)) U)⁻¹) * U * mvLagrangePoly H h₀
  have hG_vanish : ∀ y ∈ S, MvPolynomial.eval y G = 0 := fun y hy => by
    simp [G, hU_vanish y hy]
  have hG_sum : ∑ y : Fin k → H, MvPolynomial.eval (fun j => (y j : F)) G = 1 := by
    rw [Finset.sum_eq_single h₀]
    · simp only [G, map_mul, MvPolynomial.eval_C, eval_mvLagrangePoly_self, mul_one]
      exact inv_mul_cancel₀ hh₀
    · intro y _ hne
      simp [G, eval_mvLagrangePoly_of_ne H hne]
    · intro h; exact absurd (mem_univ h₀) h
  have hG_deg : ∀ j : Fin k, G.degreeOf j ≤ d' := by
    intro j
    calc G.degreeOf j
        ≤ (MvPolynomial.C ((MvPolynomial.eval (fun j => (h₀ j : F)) U)⁻¹) * U).degreeOf j +
            (mvLagrangePoly H h₀).degreeOf j := MvPolynomial.degreeOf_mul_le j _ _
      _ ≤ (0 + U.degreeOf j) + (H.card - 1) := by
          have h1 := (MvPolynomial.degreeOf_mul_le j
            (MvPolynomial.C ((MvPolynomial.eval (fun j => (h₀ j : F)) U)⁻¹)) U)
          rw [MvPolynomial.degreeOf_C] at h1
          exact Nat.add_le_add h1 (degreeOf_mvLagrangePoly_le H h₀ j)
      _ ≤ d' := by
          have := hU_deg j
          omega
  let pX : MvPolynomial (Fin m) F :=
    ∑ y : Fin k → H, partialEvalRight (indivPolyOfCoeff m k d d' c) (fun j => (y j : F))
  have hpX_eval : ∀ α : Fin m → F, MvPolynomial.eval α pX = L₁ c α := fun α => by
    simp only [pX, map_sum, eval_partialEvalRight, L₁, LinearMap.coe_mk, AddHom.coe_mk]
  have hpX_deg : ∀ i : Fin m, pX.degreeOf i ≤ d := by
    intro i
    refine (MvPolynomial.degreeOf_sum_le i _ _).trans (Finset.sup_le fun y _ => ?_)
    have hpar_le : ∀ (P : MvPolynomial (Fin m ⊕ Fin k) F),
        (partialEvalRight P (fun j => (y j : F))).degreeOf i ≤ P.degreeOf (.inl i) := by
      intro P
      simp only [partialEvalRight]
      conv_lhs => rw [P.as_sum]
      rw [map_sum]
      refine (MvPolynomial.degreeOf_sum_le i _ _).trans (Finset.sup_le fun s hs => ?_)
      simp only [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C,
        ← MvPolynomial.C_eq_algebraMap, Finsupp.prod, map_prod, map_pow, MvPolynomial.aeval_X]
      have hterm : (MvPolynomial.C (P.coeff s) *
          ∏ v ∈ s.support, (Sum.elim MvPolynomial.X (fun j => MvPolynomial.C (y j : F)) v) ^
            s v).degreeOf i ≤ s (.inl i) := by
        refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
        rw [MvPolynomial.degreeOf_C, zero_add]
        have hprod_le : ∀ (t : Finset (Fin m ⊕ Fin k))
            (f : (Fin m ⊕ Fin k) → MvPolynomial (Fin m) F),
            (∏ v ∈ t, f v).degreeOf i ≤ ∑ v ∈ t, (f v).degreeOf i := by
          intro t f
          induction t using Finset.cons_induction with
          | empty => simp
          | cons a t ha ih =>
              rw [Finset.prod_cons, Finset.sum_cons]
              exact (MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add_left ih _)
        refine (hprod_le _ _).trans ?_
        have hpow_le : ∀ v ∈ s.support,
            ((Sum.elim MvPolynomial.X (fun j => MvPolynomial.C (y j : F)) v) ^ s v).degreeOf i ≤
              if v = Sum.inl i then s (.inl i) else 0 := by
          intro v _
          cases v with
          | inl i' =>
              have hXpow : (MvPolynomial.X (R := F) i' ^ s (.inl i')).degreeOf i ≤
                  if i' = i then s (.inl i) else 0 := by
                by_cases hEq : i' = i
                · subst hEq
                  rw [ite_eq_left rfl]
                  induction s (.inl i') with
                  | zero => simp
                  | succ n ih =>
                      rw [pow_succ]
                      refine (MvPolynomial.degreeOf_mul_le i' _ _).trans ?_
                      rw [MvPolynomial.degreeOf_X]
                      simp
                · rw [ite_eq_right hEq]
                  induction s (.inl i') with
                  | zero => simp
                  | succ n ih =>
                      rw [pow_succ]
                      refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
                      rw [MvPolynomial.degreeOf_X, ite_eq_right (Ne.symm hEq)]
                      omega
              simpa using hXpow
          | inr j =>
              simp only [Sum.elim_inr, ← map_pow, MvPolynomial.degreeOf_C, reduceCtorEq, ↓reduceIte,
                le_refl]
        calc ∑ v ∈ s.support,
              ((Sum.elim MvPolynomial.X (fun j => MvPolynomial.C (y j : F)) v) ^ s v).degreeOf i
            ≤ ∑ v ∈ s.support, (if v = Sum.inl i then s (.inl i) else 0) :=
              Finset.sum_le_sum hpow_le
          _ ≤ s (.inl i) := by
              rw [Finset.sum_ite_eq']
              split_ifs <;> omega
      exact hterm.trans (MvPolynomial.le_degreeOf_of_mem_support (Sum.inl i) hs)
    exact (hpar_le _).trans (degreeOf_indivPolyOfCoeff_inl_le c i)
  let Z : MvPolynomial (Fin m ⊕ Fin k) F :=
    MvPolynomial.rename Sum.inl pX * MvPolynomial.rename Sum.inr G
  have hZ_inl : ∀ i : Fin m, Z.degreeOf (Sum.inl i) ≤ d := by
    intro i
    refine (MvPolynomial.degreeOf_mul_le (Sum.inl i) _ _).trans ?_
    have h1 : (MvPolynomial.rename (Sum.inl (β := Fin k)) pX).degreeOf (Sum.inl i) ≤
        pX.degreeOf i := by
      conv_lhs => rw [pX.as_sum]
      rw [map_sum]
      refine (MvPolynomial.degreeOf_sum_le (Sum.inl i) _ _).trans (Finset.sup_le fun s hs => ?_)
      rw [MvPolynomial.rename_monomial, MvPolynomial.degreeOf_eq_sup]
      refine Finset.sup_le fun u hu => ?_
      have hu_eq : u = Finsupp.mapDomain Sum.inl s :=
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hu)
      rw [hu_eq, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
      exact MvPolynomial.le_degreeOf_of_mem_support i hs
    have h2 : (MvPolynomial.rename (Sum.inr (α := Fin m)) G).degreeOf (Sum.inl i) = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun u hu => ?_)
      rw [G.as_sum, map_sum] at hu
      have ⟨s, _, hus⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hu)
      rw [MvPolynomial.rename_monomial] at hus
      have hu_eq : u = Finsupp.mapDomain Sum.inr s :=
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hus)
      rw [hu_eq, Finsupp.mapDomain_of_notMem_range]
      simp
    rw [h2, add_zero]
    exact h1.trans (hpX_deg i)
  have hZ_inr : ∀ j : Fin k, Z.degreeOf (Sum.inr j) ≤ d' := by
    intro j
    refine (MvPolynomial.degreeOf_mul_le (Sum.inr j) _ _).trans ?_
    have h1 : (MvPolynomial.rename (Sum.inl (β := Fin k)) pX).degreeOf (Sum.inr j) = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun u hu => ?_)
      rw [pX.as_sum, map_sum] at hu
      have ⟨s, _, hus⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hu)
      rw [MvPolynomial.rename_monomial] at hus
      have hu_eq : u = Finsupp.mapDomain Sum.inl s :=
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hus)
      rw [hu_eq, Finsupp.mapDomain_of_notMem_range]
      simp
    have h2 : (MvPolynomial.rename (Sum.inr (α := Fin m)) G).degreeOf (Sum.inr j) ≤
        G.degreeOf j := by
      conv_lhs => rw [G.as_sum]
      rw [map_sum]
      refine (MvPolynomial.degreeOf_sum_le (Sum.inr j) _ _).trans (Finset.sup_le fun s hs => ?_)
      rw [MvPolynomial.rename_monomial, MvPolynomial.degreeOf_eq_sup]
      refine Finset.sup_le fun u hu => ?_
      have hu_eq : u = Finsupp.mapDomain Sum.inr s :=
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hu)
      rw [hu_eq, Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
      exact MvPolynomial.le_degreeOf_of_mem_support j hs
    rw [h1, zero_add]
    exact h2.trans (hG_deg j)
  obtain ⟨z, hz_eq⟩ := exists_indivPolyOfCoeff_eq Z hZ_inl hZ_inr
  refine ⟨z, ?_, ?_⟩
  · rw [LinearMap.mem_ker]
    funext q
    simp only [L₂, LinearMap.coe_mk, AddHom.coe_mk, hz_eq, Z, map_mul, MvPolynomial.eval_rename,
      Function.comp_def, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
    rw [hG_vanish q.1.2 (Finset.mem_image_of_mem Prod.snd q.2), mul_zero]
  · funext α
    simp only [L₁, LinearMap.coe_mk, AddHom.coe_mk, hz_eq, Z, map_mul, MvPolynomial.eval_rename,
      Function.comp_def, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, hG_sum, mul_one, hpX_eval]

/-- Measure-theoretic `ProbabilityTheory.IndepFun` formulation of `sum_indep_pmf` over the uniform
probability measure on `IndivDegCoeff F m k d d'` with discrete measurable spaces. -/
theorem sum_indep {F : Type*} [Field F] [Fintype F]
    {m k d d' : ℕ} (H : Finset F) (hd' : 2 * (H.card - 1) ≤ d')
    (Q : Finset ((Fin m → F) × (Fin k → F))) (hQ : Q.card < H.card ^ k) :
    @ProbabilityTheory.IndepFun
      (IndivDegCoeff F m k d d') ((Fin m → F) → F) (Q → F)
      ⊤ ⊤ ⊤
      (fun c : IndivDegCoeff F m k d d' => fun α : Fin m → F =>
        ∑ y : Fin k → H,
          MvPolynomial.eval (Sum.elim α fun j => (y j : F)) (indivPolyOfCoeff m k d d' c))
      (fun c : IndivDegCoeff F m k d d' => fun q : Q =>
        MvPolynomial.eval (Sum.elim q.1.1 q.1.2) (indivPolyOfCoeff m k d d' c))
      (@PMF.toMeasure (IndivDegCoeff F m k d d') ⊤
        (PMF.uniformOfFintype (IndivDegCoeff F m k d d'))) := by
  exact (@Cslib.Probability.PMF.indepFun_iff_map_pair_eq_bind
    (IndivDegCoeff F m k d d') ((Fin m → F) → F) (Q → F)
    ⊤ ⊤ ⊤
    (@MeasurableSingletonClass.mk ((Fin m → F) → F) ⊤ fun _ => trivial)
    (@MeasurableSingletonClass.mk (Q → F) ⊤ fun _ => trivial)
    inferInstance inferInstance
    (PMF.uniformOfFintype (IndivDegCoeff F m k d d')) _ _
    (fun _ _ => trivial) (fun _ _ => trivial)).mpr
    (sum_indep_pmf H hd' Q hQ)

end CslibFrontier.Code

end
