module

public import CslibFrontier.Logics.Propositional.Algebraic.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Nullstellensatz
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder

import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Invariant
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pseudo-Reductions, Ideal Reduction, and the Alekhnovich–Razborov Support Method

This module formalizes core algebraic lower-bound machinery for Polynomial Calculus and
Nullstellensatz over an arbitrary field `K`:

* **Pseudo-reduction operators** (`IsPseudoReduction`) and the pseudo-reduction degree lower
  bound (`not_refutableInDegree_of_pseudoReduction`,
  `not_ns_refutableInDegree_of_pseudoReduction`).
* **Canonical linear ideal reduction** (`idealReduce`) modulo an arbitrary ideal with respect to
  a monomial order over a field, together with uniqueness and monotonicity properties.
* **Boolean Nullstellensatz** (`mem_ideal_span_iff_vanishes_common_roots`): a polynomial vanishes
  on all common zeros of a Boolean polynomial system iff it belongs to the generated ideal.
* **Support-based degree lower-bound framework** (`IsSupport`,
  `not_refutableInDegree_of_support`): constructing a degree-`D` pseudo-reduction operator from
  a monotone, variable-closed constraint support preserving irreducibility and local satisfiability.

## Main definitions

* `CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.IsPseudoReduction`:
  degree-bounded pseudo-reduction linear map for a polynomial system.
* `CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.IsReducible`:
  leading-monomial reducibility of a monomial modulo an ideal.
* `CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.idealReduce`:
  canonical linear normal-form reduction modulo an ideal over a field.
* `CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.IsSupport`:
  constraint support assignment satisfying monotonicity, variable closure, and leading-monomial
  membership.

## Main results

* `not_refutableInDegree_of_pseudoReduction`:
  a degree-`D` pseudo-reduction rules out degree-`D` Polynomial Calculus refutations.
* `mem_ideal_span_iff_vanishes_common_roots`:
  Boolean ideal membership coincides with vanishing on common roots.
* `not_refutableInDegree_of_support`:
  a locally satisfiable, irreducibility-preserving support yields a PC degree lower bound.
-/

public section

open MvPolynomial
open scoped Finset MonomialOrder

namespace CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus

variable {σ K : Type*} [Field K]

/-! ### Pseudo-Reduction Operators -/

/-- A degree-`D` pseudo-reduction operator `R` for a set of polynomials `P` over `K[σ]`. -/
structure IsPseudoReduction (D : ℕ) (P : Set (MvPolynomial σ K))
    (R : MvPolynomial σ K →ₗ[K] MvPolynomial σ K) : Prop where
  /-- `R(1) = 1`. -/
  map_one : R 1 = 1
  /-- `R(p) = 0` for every input polynomial `p ∈ P`. -/
  map_axiom : ∀ p ∈ P, R p = 0
  /-- `R(X_i * m) = R(X_i * R(m))` for every monomial `m` of degree `< D` and variable `i`. -/
  map_mul_X : ∀ (i : σ) (m : σ →₀ ℕ), m.degree < D →
    R (X i * monomial m 1) = R (X i * R (monomial m 1))

/-- If there exists a degree-`D` pseudo-reduction operator for `F`, then every Polynomial Calculus
refutation of `F` over `K` requires degree strictly greater than `D`. -/
theorem not_refutableInDegree_of_pseudoReduction {D : ℕ} {F : List (MvPolynomial σ K)}
    {R : MvPolynomial σ K →ₗ[K] MvPolynomial σ K}
    (hR : IsPseudoReduction D {p | p ∈ F} R) :
    ¬ Cslib.Logic.PL.PC.RefutableInDegree F D := by
  classical
  rintro ⟨ls, hls, h1, hdeg⟩
  have hzero : ∀ p ∈ ls, R p = 0 := by
    refine Cslib.Logic.PL.PC.IsProof.mem_of_degree_le hls hdeg (LinearMap.ker R) ?_ ?_
    · intro f hf _
      exact LinearMap.mem_ker.2 (hR.map_axiom f hf)
    · intro v p hp hXpdeg
      rw [LinearMap.mem_ker] at hp ⊢
      by_cases hp0 : p = 0
      · simp [hp0]
      · have hcdeg_lt : ∀ c ∈ p.support, c.degree < D := fun c hc => by
          have hcoeff : (X v * p).coeff (Finsupp.single v 1 + c) = p.coeff c := by
            conv_lhs => rw [p.as_sum, Finset.mul_sum, MvPolynomial.coeff_sum]
            have hterm : ∀ d ∈ p.support,
                (X v * monomial d (p.coeff d)).coeff (Finsupp.single v 1 + c) =
                  if d = c then p.coeff c else 0 := fun d _ => by
              rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
                MvPolynomial.coeff_monomial]
              have hinj : Finsupp.single v 1 + d = Finsupp.single v 1 + c ↔ d = c :=
                add_right_inj _
              simp only [hinj]
              split_ifs with h
              · subst h; rfl
              · rfl
            rw [Finset.sum_congr rfl hterm]
            simp [hc]
          have hc_supp : Finsupp.single v 1 + c ∈ (X v * p).support :=
            MvPolynomial.mem_support_iff.2 (hcoeff ▸ MvPolynomial.mem_support_iff.1 hc)
          have hle := (MvPolynomial.le_totalDegree hc_supp).trans hXpdeg
          change (Finsupp.single v 1 + c).degree ≤ D at hle
          rw [map_add, Finsupp.degree_single] at hle
          omega
        have hexp : p = ∑ c ∈ p.support, C (p.coeff c) * monomial c 1 := by
          conv_lhs => rw [p.as_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [MvPolynomial.C_mul_monomial, mul_one]
        have hstep : R (X v * p) = R (X v * R p) := by
          conv_lhs => rw [hexp, Finset.mul_sum, map_sum]
          have hterm : ∀ c ∈ p.support,
              R (X v * (C (p.coeff c) * monomial c 1)) =
              p.coeff c • R (X v * R (monomial c 1)) := fun c hc => by
            have hcdeg : c.degree < D := hcdeg_lt c hc
            rw [show X v * (C (p.coeff c) * monomial c 1) =
                p.coeff c • (X v * monomial c 1) by rw [Algebra.smul_def, algebraMap_eq]; ring]
            rw [map_smul, hR.map_mul_X v c hcdeg]
          rw [Finset.sum_congr rfl hterm]
          conv_rhs => rw [hexp, map_sum]
          rw [Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [show C (p.coeff c) * monomial c 1 = p.coeff c • monomial c 1 by
            rw [Algebra.smul_def, algebraMap_eq]]
          rw [map_smul, mul_smul_comm, map_smul]
        rw [hstep, hp, mul_zero, map_zero]
  have h10 := hzero 1 h1
  rw [hR.map_one] at h10
  exact one_ne_zero h10

/-- A degree-`D` pseudo-reduction operator also rules out Nullstellensatz refutations of degree
at most `D`. -/
theorem not_ns_refutableInDegree_of_pseudoReduction {D : ℕ} {F : List (MvPolynomial σ K)}
    {R : MvPolynomial σ K →ₗ[K] MvPolynomial σ K}
    (hR : IsPseudoReduction D {p | p ∈ F} R) :
    ¬ Cslib.Logic.PL.NS.RefutableInDegree F D := fun h =>
  not_refutableInDegree_of_pseudoReduction hR (Cslib.Logic.PL.PC.RefutableInDegree.of_ns h)

/-! ### Canonical Linear Ideal Reduction Modulo an Ideal -/

/-- A monomial `c : σ →₀ ℕ` is reducible modulo an ideal `I` with respect to a monomial order `m`
if `c` is the leading monomial of some nonzero polynomial `q ∈ I`. -/
def IsReducible (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ K)) (c : σ →₀ ℕ) : Prop :=
  ∃ q ∈ I, q ≠ 0 ∧ m.degree q = c

/-- Membership characterization for `IsReducible`. -/
theorem isReducible_iff {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ K)} {c : σ →₀ ℕ} :
    IsReducible m I c ↔ ∃ q ∈ I, q ≠ 0 ∧ m.degree q = c := Iff.rfl

private theorem exists_normalForm_monomial (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ K)) :
    ∀ c : σ →₀ ℕ, ∃ r : MvPolynomial σ K,
      (∀ d ∈ r.support, ¬ IsReducible m I d) ∧ monomial c 1 - r ∈ I := by
  classical
  have hwf : ∀ s : m.syn, ∃ r : MvPolynomial σ K,
      (∀ d ∈ r.support, ¬ IsReducible m I d) ∧ monomial (m.toSyn.symm s) 1 - r ∈ I := by
    intro s
    induction s using WellFoundedLT.induction with
    | ind s ih =>
      set c := m.toSyn.symm s
      by_cases hred : IsReducible m I c
      · obtain ⟨q, hqI, hq0, hqdeg⟩ := hred
        set a := m.leadingCoeff q
        have ha0 : a ≠ 0 := m.leadingCoeff_ne_zero_iff.2 hq0
        set p := monomial c 1 - C a⁻¹ * q
        have hp_sub : monomial c 1 - p ∈ I := by
          have : monomial c 1 - p = C a⁻¹ * q := by ring
          rw [this]
          exact I.mul_mem_left _ hqI
        have hp_lt : ∀ d ∈ p.support, m.toSyn d < s := by
          intro d hd
          have hne0 : p.coeff d ≠ 0 := MvPolynomial.mem_support_iff.1 hd
          have hdle : m.toSyn d ≤ s := by
            by_contra hgt
            push Not at hgt
            have h1 : (monomial c (1 : K)).coeff d = 0 := by
              rw [MvPolynomial.coeff_monomial]
              have hdc : c ≠ d := fun h => by
                subst h; simp [c] at hgt
              simp [hdc]
            have h2 : q.coeff d = 0 := by
              by_contra hqne
              have := m.le_degree (MvPolynomial.mem_support_iff.2 hqne)
              rw [hqdeg] at this
              have hsc : m.toSyn c = s := m.toSyn.apply_symm_apply s
              exact not_lt_of_ge (hsc ▸ this) hgt
            have hp0 : p.coeff d = 0 := by
              simp [p, h1, h2, MvPolynomial.coeff_C_mul]
            exact hne0 hp0
          refine lt_of_le_of_ne hdle fun hEq => hne0 ?_
          have hdc : d = c := m.toSyn.injective (hEq.trans (m.toSyn.apply_symm_apply s).symm)
          subst hdc
          have hqcoeff : q.coeff c = a := by rw [← hqdeg]; rfl
          simp [p, MvPolynomial.coeff_C_mul, hqcoeff, inv_mul_cancel₀ ha0]
        have hchoose : ∀ d ∈ p.support, ∃ r : MvPolynomial σ K,
            (∀ e ∈ r.support, ¬ IsReducible m I e) ∧ monomial d 1 - r ∈ I := fun d hd => by
          obtain ⟨r, hr1, hr2⟩ := ih (m.toSyn d) (hp_lt d hd)
          exact ⟨r, hr1, by simpa using hr2⟩
        choose red hred_irr hred_mem using hchoose
        refine ⟨∑ d ∈ p.support.attach, p.coeff d.1 • red d.1 d.2, ?_, ?_⟩
        · intro e he
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at he
          obtain ⟨⟨d, hd⟩, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
          rw [MvPolynomial.coeff_smul] at hne
          exact hred_irr d hd e (MvPolynomial.mem_support_iff.2 fun h0 => hne (by simp [h0]))
        · have hp_decomp : p - ∑ d ∈ p.support.attach, p.coeff d.1 • red d.1 d.2 =
              ∑ d ∈ p.support.attach, p.coeff d.1 • (monomial d.1 1 - red d.1 d.2) := by
            have hp_sum : p = ∑ d ∈ p.support.attach, p.coeff d.1 • monomial d.1 (1 : K) := by
              conv_lhs => rw [p.as_sum, ← Finset.sum_attach]
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [Algebra.smul_def, algebraMap_eq, C_mul_monomial, mul_one]
            conv_lhs => arg 1; rw [hp_sum]
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun d _ => by rw [smul_sub]
          have hp_rem : p - ∑ d ∈ p.support.attach, p.coeff d.1 • red d.1 d.2 ∈ I := by
            rw [hp_decomp]
            refine I.sum_mem fun d _ => ?_
            rw [Algebra.smul_def, algebraMap_eq]
            exact I.mul_mem_left _ (hred_mem d.1 d.2)
          have hEq : monomial c 1 - ∑ d ∈ p.support.attach, p.coeff d.1 • red d.1 d.2 =
              (monomial c 1 - p) + (p - ∑ d ∈ p.support.attach, p.coeff d.1 • red d.1 d.2) := by
            ring
          rw [hEq]
          exact I.add_mem hp_sub hp_rem
      · refine ⟨monomial c 1, ?_, by simp⟩
        intro d hd
        rw [MvPolynomial.support_monomial] at hd
        split_ifs at hd with h
        · exact (one_ne_zero h).elim
        · rw [Finset.mem_singleton.1 hd]; exact hred
  intro c
  obtain ⟨r, hr1, hr2⟩ := hwf (m.toSyn c)
  exact ⟨r, hr1, by simpa using hr2⟩

private theorem unique_normalForm {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ K)}
    {f r₁ r₂ : MvPolynomial σ K}
    (h1 : ∀ c ∈ r₁.support, ¬ IsReducible m I c) (hf1 : f - r₁ ∈ I)
    (h2 : ∀ c ∈ r₂.support, ¬ IsReducible m I c) (hf2 : f - r₂ ∈ I) : r₁ = r₂ := by
  classical
  by_contra hne
  have hsub0 : r₁ - r₂ ≠ 0 := sub_ne_zero.2 hne
  have hsubI : r₁ - r₂ ∈ I := by
    have : r₁ - r₂ = (f - r₂) - (f - r₁) := by ring
    rw [this]; exact I.sub_mem hf2 hf1
  have hmem := m.degree_mem_support hsub0
  have hred : IsReducible m I (m.degree (r₁ - r₂)) := ⟨r₁ - r₂, hsubI, hsub0, rfl⟩
  have hunion : (r₁ - r₂).support ⊆ r₁.support ∪ r₂.support := by
    rw [sub_eq_add_neg]
    exact MvPolynomial.support_add.trans (by simp)
  rcases Finset.mem_union.1 (hunion hmem) with hr1 | hr2
  · exact h1 _ hr1 hred
  · exact h2 _ hr2 hred

/-- Canonical linear normal-form reduction operator `R_I` modulo an ideal `I` with respect to a
monomial order `m` over a field `K`. -/
noncomputable def idealReduce (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ K)) :
    MvPolynomial σ K →ₗ[K] MvPolynomial σ K := by
  classical
  let redMon : (σ →₀ ℕ) → MvPolynomial σ K := fun c =>
    Classical.choose (exists_normalForm_monomial m I c)
  exact
    { toFun := fun p => ∑ c ∈ p.support, p.coeff c • redMon c
      map_add' := fun p q => by
        have hsub : ∀ f : MvPolynomial σ K, f.support ⊆ p.support ∪ q.support →
            ∑ c ∈ f.support, f.coeff c • redMon c =
            ∑ c ∈ p.support ∪ q.support, f.coeff c • redMon c := fun f hf =>
          Finset.sum_subset hf fun c _ hc => by
            rw [MvPolynomial.notMem_support_iff.1 hc, zero_smul]
        rw [hsub (p + q) MvPolynomial.support_add, hsub p Finset.subset_union_left,
          hsub q Finset.subset_union_right, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul]
      map_smul' := fun a p => by
        simp only [RingHom.id_apply]
        have hsub : (a • p).support ⊆ p.support := fun c hc => by
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul] at hc
          exact MvPolynomial.mem_support_iff.2 fun h0 => hc (by simp [h0])
        rw [Finset.sum_subset hsub fun c _ hc => by
          rw [MvPolynomial.notMem_support_iff.1 hc, zero_smul], Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul] }

/-- Every monomial in the support of `idealReduce m I f` is irreducible modulo `I`. -/
theorem not_isReducible_of_mem_support_idealReduce {m : MonomialOrder σ}
    {I : Ideal (MvPolynomial σ K)} {f : MvPolynomial σ K} {c : σ →₀ ℕ}
    (hc : c ∈ (idealReduce m I f).support) : ¬ IsReducible m I c := by
  classical
  change c ∈ (∑ d ∈ f.support,
    f.coeff d • Classical.choose (exists_normalForm_monomial m I d)).support at hc
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hc
  obtain ⟨d, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  rw [MvPolynomial.coeff_smul, smul_eq_mul] at hne
  exact (Classical.choose_spec (exists_normalForm_monomial m I d)).1 c
    (MvPolynomial.mem_support_iff.2 fun h0 => hne (by rw [h0, mul_zero]))

/-- `f - idealReduce m I f ∈ I`. -/
theorem sub_idealReduce_mem {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ K)}
    (f : MvPolynomial σ K) : f - idealReduce m I f ∈ I := by
  classical
  change f - ∑ d ∈ f.support, f.coeff d • Classical.choose (exists_normalForm_monomial m I d) ∈ I
  have hdecomp : f - ∑ d ∈ f.support,
        f.coeff d • Classical.choose (exists_normalForm_monomial m I d) =
      ∑ d ∈ f.support,
        f.coeff d • (monomial d 1 - Classical.choose (exists_normalForm_monomial m I d)) := by
    have hf : f = ∑ d ∈ f.support, f.coeff d • monomial d (1 : K) := by
      conv_lhs => rw [f.as_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Algebra.smul_def, algebraMap_eq, C_mul_monomial, mul_one]
    conv_lhs => arg 1; rw [hf]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => by rw [smul_sub]
  rw [hdecomp]
  refine I.sum_mem fun d _ => ?_
  rw [Algebra.smul_def, algebraMap_eq]
  exact I.mul_mem_left _ (Classical.choose_spec (exists_normalForm_monomial m I d)).2

/-- Characterization of `idealReduce m I f`: the unique polynomial supported on irreducible
monomials that is congruent to `f` modulo `I`. -/
theorem idealReduce_eq_iff {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ K)}
    {f r : MvPolynomial σ K} :
    idealReduce m I f = r ↔ (∀ c ∈ r.support, ¬ IsReducible m I c) ∧ f - r ∈ I := by
  constructor
  · rintro rfl
    exact ⟨fun _ hc => not_isReducible_of_mem_support_idealReduce hc, sub_idealReduce_mem f⟩
  · rintro ⟨hr, hmem⟩
    exact unique_normalForm (fun _ hc => not_isReducible_of_mem_support_idealReduce hc)
      (sub_idealReduce_mem f) hr hmem

/-- `idealReduce m I f = 0` iff `f ∈ I`. -/
theorem idealReduce_eq_zero_iff {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ K)}
    {f : MvPolynomial σ K} :
    idealReduce m I f = 0 ↔ f ∈ I := by
  rw [idealReduce_eq_iff]
  simp

/-- Two polynomials have the same reduction modulo `I` iff their difference lies in `I`. -/
theorem idealReduce_eq_idealReduce_iff {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ K)}
    {f g : MvPolynomial σ K} :
    idealReduce m I f = idealReduce m I g ↔ f - g ∈ I := by
  rw [← sub_eq_zero, ← map_sub, idealReduce_eq_zero_iff]

/-- If every monomial in `r` is irreducible modulo `I`, then `idealReduce m I r = r`. -/
theorem idealReduce_of_irreducible {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ K)}
    {r : MvPolynomial σ K} (hr : ∀ c ∈ r.support, ¬ IsReducible m I c) :
    idealReduce m I r = r :=
  idealReduce_eq_iff.2 ⟨hr, by simp⟩

/-- Monotonicity of ideal reduction under ideal inclusion: if `I₁ ≤ I₂`, then
`R_{I₂}(g * R_{I₁}(f)) = R_{I₂}(g * f)`. -/
theorem idealReduce_mul_idealReduce_of_le {m : MonomialOrder σ}
    {I₁ I₂ : Ideal (MvPolynomial σ K)} (hI : I₁ ≤ I₂) (f g : MvPolynomial σ K) :
    idealReduce m I₂ (g * idealReduce m I₁ f) = idealReduce m I₂ (g * f) := by
  rw [idealReduce_eq_idealReduce_iff]
  have hsub : g * idealReduce m I₁ f - g * f = -(g * (f - idealReduce m I₁ f)) := by ring
  rw [hsub]
  exact I₂.neg_mem (I₂.mul_mem_left g (hI (sub_idealReduce_mem f)))

/-- Every monomial appearing in `idealReduce m I (monomial c 1)` is `≤ c` in `m`. -/
theorem toSyn_le_of_mem_support_idealReduce_monomial {m : MonomialOrder σ}
    {I : Ideal (MvPolynomial σ K)} {c c' : σ →₀ ℕ}
    (hc' : c' ∈ (idealReduce m I (monomial c 1)).support) :
    m.toSyn c' ≤ m.toSyn c := by
  classical
  by_contra hlt
  push Not at hlt
  set r := idealReduce m I (monomial c 1)
  have hr0 : r ≠ 0 := MvPolynomial.support_nonempty.1 ⟨c', hc'⟩
  have hdeg_gt : m.toSyn c < m.toSyn (m.degree r) :=
    lt_of_lt_of_le hlt (m.le_degree hc')
  set q := monomial c 1 - r
  have hqI : q ∈ I := sub_idealReduce_mem (monomial c 1)
  have hdeg_q : m.degree q = m.degree r := by
    have hmc : m.toSyn (m.degree (monomial c (1 : K))) < m.toSyn (m.degree r) := by
      rw [m.degree_monomial]
      simpa using hdeg_gt
    have hneg : m.degree (-r) = m.degree r := m.degree_neg
    have hq_eq : q = -r + monomial c 1 := by simp [q, sub_eq_add_neg, add_comm]
    rw [hq_eq, m.degree_add_of_lt (by rwa [hneg]), hneg]
  have hq0 : q ≠ 0 := by
    intro h0
    have hrc : r = monomial c 1 := (sub_eq_zero.1 h0).symm
    rw [hrc, m.degree_monomial] at hdeg_gt
    simp at hdeg_gt
  have hred : IsReducible m I (m.degree r) := isReducible_iff.2 ⟨q, hqI, hq0, hdeg_q⟩
  exact not_isReducible_of_mem_support_idealReduce (m.degree_mem_support hr0) hred

/-! ### Boolean Nullstellensatz -/

/-- Boolean Nullstellensatz: if `Q ⊆ K[σ]` over a finite variable set contains all Boolean axioms
`X i ^ 2 - X i`, then `g ∈ Ideal.span Q` iff `g` vanishes on all common roots of `Q`. -/
theorem mem_ideal_span_iff_vanishes_common_roots [Finite σ] {Q : Set (MvPolynomial σ K)}
    (hbool : ∀ i : σ, (Cslib.Logic.PL.Algebraic.boolAxiom i : MvPolynomial σ K) ∈ Q)
    (g : MvPolynomial σ K) :
    (∀ x : σ → K, (∀ q ∈ Q, eval x q = 0) → eval x g = 0) ↔ g ∈ Ideal.span Q := by
  classical
  have := Fintype.ofFinite σ
  constructor
  · intro hvan
    let ind : (σ → Bool) → MvPolynomial σ K := fun ξ =>
      ∏ i : σ, if ξ i then X i else (1 - X i)
    have hind_eval : ∀ (ξ η : σ → Bool),
        eval (Cslib.BitString.bitPoint (R := K) η) (ind ξ) = if η = ξ then 1 else 0 := by
      intro ξ η
      simp only [ind, map_prod]
      by_cases hEq : η = ξ
      · subst hEq
        simp only [↓reduceIte]
        refine Finset.prod_eq_one fun i _ => ?_
        cases h : η i <;> simp [Cslib.BitString.bitPoint, Cslib.BitString.bitVal, h]
      · simp only [hEq, ↓reduceIte]
        have hex : ∃ i, η i ≠ ξ i := by
          by_contra hall; push Not at hall; exact hEq (funext hall)
        obtain ⟨i, hi⟩ := hex
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        cases h1 : η i <;> cases h2 : ξ i <;>
          simp_all [Cslib.BitString.bitPoint, Cslib.BitString.bitVal]
    let gInterp : MvPolynomial σ K :=
      ∑ ξ : σ → Bool, C (eval (Cslib.BitString.bitPoint ξ) g) * ind ξ
    have hdiff_zero : ∀ z : σ → K, (∀ i, z i ∈ ({0, 1} : Finset K)) →
        eval z (g - gInterp) = 0 := by
      intro z hz
      let η : σ → Bool := fun i => decide (z i = 1)
      have hzη : Cslib.BitString.bitPoint (R := K) η = z := by
        funext i
        rcases (by simpa using hz i : z i = 0 ∨ z i = 1) with h | h <;>
          simp [η, Cslib.BitString.bitPoint, Cslib.BitString.bitVal, h]
      rw [← hzη, map_sub, map_sum]
      have : ∑ ξ : σ → Bool,
          eval (Cslib.BitString.bitPoint (R := K) η)
            (C (eval (Cslib.BitString.bitPoint ξ) g) * ind ξ) =
          eval (Cslib.BitString.bitPoint η) g := by
        simp [hind_eval]
      rw [this, sub_self]
    have hbool_span : ∀ f : MvPolynomial σ K,
        (∀ z : σ → K, (∀ i, z i ∈ ({0, 1} : Finset K)) → eval z f = 0) →
        f ∈ Ideal.span Q := by
      intro f hf
      obtain ⟨h, _, hEq⟩ := combinatorial_nullstellensatz_exists_linearCombination
        (fun _ => ({0, 1} : Finset K)) (fun _ => Finset.insert_nonempty _ _) f hf
      rw [hEq, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
      refine Ideal.sum_mem _ fun i _ => ?_
      have hprod : ∏ r ∈ ({0, 1} : Finset K), (X i - C r : MvPolynomial σ K) =
          Cslib.Logic.PL.Algebraic.boolAxiom i := by
        rw [Finset.prod_pair zero_ne_one, Cslib.Logic.PL.Algebraic.boolAxiom, C_0, C_1, sub_zero]
        ring
      rw [hprod, smul_eq_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (hbool i))
    have hdiff_mem : g - gInterp ∈ Ideal.span Q := hbool_span (g - gInterp) hdiff_zero
    have hgInterp_mem : gInterp ∈ Ideal.span Q := by
      refine Ideal.sum_mem _ fun ξ _ => ?_
      by_cases hroot : ∀ q ∈ Q, eval (Cslib.BitString.bitPoint (R := K) ξ) q = 0
      · rw [hvan _ hroot, map_zero, zero_mul]
        exact (Ideal.span Q).zero_mem
      · push Not at hroot
        obtain ⟨q, hqQ, hqne⟩ := hroot
        have hscaled_mem : ind ξ * C (eval (Cslib.BitString.bitPoint ξ) q)⁻¹ * q ∈ Ideal.span Q :=
          Ideal.mul_mem_left _ _ (Ideal.subset_span hqQ)
        have hind_diff : ind ξ - ind ξ * C (eval (Cslib.BitString.bitPoint ξ) q)⁻¹ * q ∈
            Ideal.span Q := by
          refine hbool_span _ fun z hz => ?_
          let η : σ → Bool := fun i => decide (z i = 1)
          have hzη : Cslib.BitString.bitPoint (R := K) η = z := by
            funext i
            rcases (by simpa using hz i : z i = 0 ∨ z i = 1) with h | h <;>
              simp [η, Cslib.BitString.bitPoint, Cslib.BitString.bitVal, h]
          rw [← hzη, map_sub, map_mul, map_mul, eval_C, hind_eval]
          split_ifs with hEq
          · subst hEq
            rw [one_mul, inv_mul_cancel₀ hqne, sub_self]
          · simp
        have hind_mem : ind ξ ∈ Ideal.span Q := by
          have := (Ideal.span Q).add_mem hind_diff hscaled_mem
          rwa [sub_add_cancel] at this
        exact Ideal.mul_mem_left _ _ hind_mem
    have := (Ideal.span Q).add_mem hdiff_mem hgInterp_mem
    rwa [sub_add_cancel] at this
  · intro hg x hx
    refine Submodule.span_induction (s := Q) (p := fun p _ => eval x p = 0)
      (fun p hp => hx p hp) (by simp) (fun p q _ _ hp hq => by simp [hp, hq])
      (fun a p _ hp => by simp [smul_eq_mul, hp]) hg

/-! ### Alekhnovich–Razborov Support Framework -/

/-- The set of variables appearing in a set of polynomials `Q`. -/
noncomputable def polySetVars (Q : Set (MvPolynomial σ K)) : Set σ :=
  ⋃ p ∈ Q, (p.vars : Set σ)

/-- Membership characterization for `polySetVars`. -/
theorem mem_polySetVars_iff {Q : Set (MvPolynomial σ K)} {x : σ} :
    x ∈ polySetVars Q ↔ ∃ p ∈ Q, x ∈ p.vars := by
  simp [polySetVars]

/-- A constraint support mapping sets of variables to subsets of a polynomial system `P`,
evaluated on a monomial `c : σ →₀ ℕ` via its variable set `(c.support : Set σ)`. -/
structure IsSupport (m : MonomialOrder σ) (P : Set (MvPolynomial σ K))
    (S : Set σ → Set (MvPolynomial σ K)) : Prop where
  /-- Every image set is a subset of `P`. -/
  subset_axioms : ∀ Y, S Y ⊆ P
  /-- Monotonicity under variable multiplication. -/
  mul_mono : ∀ (x : σ) (c c' : σ →₀ ℕ), m.toSyn c' < m.toSyn c →
    S (c'.support : Set σ) ⊆ S (c.support : Set σ) →
    S ((Finsupp.single x 1 + c').support : Set σ) ⊆ S ((Finsupp.single x 1 + c).support : Set σ)
  /-- Closedness under variables appearing in `S(c)`. -/
  vars_closed : ∀ (c c' : σ →₀ ℕ), m.toSyn c' < m.toSyn c →
    (c'.support : Set σ) ⊆ polySetVars (S (c.support : Set σ)) →
    S (c'.support : Set σ) ⊆ S (c.support : Set σ)
  /-- Every nonzero input polynomial belongs to the support of its leading monomial. -/
  mem_leading : ∀ p ∈ P, p ≠ 0 → p ∈ S ((m.degree p).support : Set σ)

/-- If `S` is a `P`-support and `p ∈ P` is nonzero with leading monomial `m.degree p`, then
`p ∈ S(m.degree p)` and `S(c) ⊆ S(m.degree p)` for every `c ∈ p.support`. -/
theorem support_subset_of_mem_support {m : MonomialOrder σ} {P : Set (MvPolynomial σ K)}
    {S : Set σ → Set (MvPolynomial σ K)} (hS : IsSupport m P S) {p : MvPolynomial σ K}
    (hp : p ∈ P) (hp0 : p ≠ 0) :
    p ∈ S (m.degree p).support ∧
      ∀ c ∈ p.support, S (c.support : Set σ) ⊆ S (m.degree p).support := by
  have hpS : p ∈ S (m.degree p).support := hS.mem_leading p hp hp0
  refine ⟨hpS, fun c hc => ?_⟩
  rcases eq_or_ne c (m.degree p) with rfl | hne
  · exact Set.Subset.rfl
  · have hlt : m.toSyn c < m.toSyn (m.degree p) :=
      lt_of_le_of_ne (m.le_degree hc) (fun h => hne (m.toSyn.injective h))
    refine hS.vars_closed (m.degree p) c hlt ?_
    intro x hx
    exact mem_polySetVars_iff.2 ⟨p, hpS, (MvPolynomial.mem_vars_iff_mem_support x).2 ⟨c, hc, hx⟩⟩

/-- If `S` is a support and `vars(c') ⊆ vars(c)`, then `S(c') ⊆ S(c)`. -/
theorem support_subset_of_vars_subset {m : MonomialOrder σ} {P : Set (MvPolynomial σ K)}
    {S : Set σ → Set (MvPolynomial σ K)} (hS : IsSupport m P S) {c c' : σ →₀ ℕ}
    (hvars : (c'.support : Set σ) ⊆ (c.support : Set σ)) :
    S (c'.support : Set σ) ⊆ S (c.support : Set σ) := by
  classical
  rcases eq_or_ne c 0 with rfl | hc0
  · have hc'0 : c' = 0 := by
      ext x
      by_contra hx
      have : x ∈ (0 : σ →₀ ℕ).support := hvars (Finsupp.mem_support_iff.2 hx)
      simp at this
    subst hc'0
    exact Set.Subset.rfl
  · have h0lt : m.toSyn 0 < m.toSyn c :=
      lt_of_le_of_ne (by simp) (fun h => hc0 (m.toSyn.injective h).symm)
    have h0sub : S ((0 : σ →₀ ℕ).support : Set σ) ⊆ S (c.support : Set σ) :=
      hS.vars_closed c 0 h0lt (by simp)
    have hmul : ∀ ms : Multiset σ,
        S (ms.toFinsupp.support : Set σ) ⊆ S ((ms.toFinsupp + c).support : Set σ) := by
      intro ms
      induction ms using Multiset.induction_on with
      | empty => simpa [Multiset.toFinsupp_zero] using h0sub
      | cons x s ihs =>
        rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton,
          add_assoc]
        have hlt : m.toSyn s.toFinsupp < m.toSyn (s.toFinsupp + c) := by
          rw [map_add]
          simpa using add_lt_add_left h0lt (m.toSyn s.toFinsupp)
        exact hS.mul_mono x (s.toFinsupp + c) s.toFinsupp hlt ihs
    have hsupp : ((c' + c).support : Set σ) = (c.support : Set σ) := by
      ext x
      simp only [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.add_apply]
      constructor
      · intro hx
        by_contra hc0x
        have hc'0x : c' x = 0 := by
          by_contra hne
          exact Finsupp.mem_support_iff.1 (hvars (Finsupp.mem_support_iff.2 hne)) hc0x
        omega
      · intro hx; omega
    have hsub := hmul c'.toMultiset
    rw [Finsupp.toMultiset_toFinsupp] at hsub
    simpa [hsupp] using hsub

/-- If `c'` appears in the reduction of `monomial c 1` modulo `⟨S(c)⟩`, then `S(c') ⊆ S(c)` and
`S(x * c') ⊆ S(x * c)` for every variable `x`. -/
theorem support_subset_of_mem_support_idealReduce {m : MonomialOrder σ}
    {P : Set (MvPolynomial σ K)} {S : Set σ → Set (MvPolynomial σ K)} (hS : IsSupport m P S)
    {c c' : σ →₀ ℕ}
    (hc' : c' ∈ (idealReduce m (Ideal.span (S (c.support : Set σ))) (monomial c 1)).support) :
    S (c'.support : Set σ) ⊆ S (c.support : Set σ) ∧
      ∀ x : σ, S ((Finsupp.single x 1 + c').support : Set σ) ⊆
        S ((Finsupp.single x 1 + c).support : Set σ) := by
  classical
  rcases eq_or_ne c' c with rfl | hne
  · exact ⟨Set.Subset.rfl, fun _ => Set.Subset.rfl⟩
  · have hlt : m.toSyn c' < m.toSyn c :=
      lt_of_le_of_ne (toSyn_le_of_mem_support_idealReduce_monomial hc')
        (fun h => hne (m.toSyn.injective h))
    let V0 : Set σ := (c.support : Set σ) ∪ polySetVars (S (c.support : Set σ))
    let ρ : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
      MvPolynomial.aeval fun x => if x ∈ V0 then (X x : MvPolynomial σ K) else 0
    have hρ_mon : ∀ d : σ →₀ ℕ,
        ρ (monomial d 1) = if (d.support : Set σ) ⊆ V0 then monomial d 1 else 0 := by
      intro d
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, map_one, one_mul,
        Finsupp.prod, map_prod]
      split_ifs with hd
      · rw [map_one, one_mul]
        refine Finset.prod_congr rfl fun x hx => ?_
        rw [map_pow, MvPolynomial.aeval_X]
        simp [hd hx]
      · rw [Set.not_subset] at hd
        obtain ⟨x, hx, hxV0⟩ := hd
        refine Finset.prod_eq_zero hx ?_
        rw [map_pow, MvPolynomial.aeval_X]
        simp [hxV0, zero_pow (Finsupp.mem_support_iff.1 hx)]
    have hρ_id : ∀ p : MvPolynomial σ K, (p.vars : Set σ) ⊆ V0 → ρ p = p := by
      intro p hp
      conv_lhs => rw [p.as_sum]
      conv_rhs => rw [p.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdsub : (d.support : Set σ) ⊆ V0 := fun x hx =>
        hp ((MvPolynomial.mem_vars_iff_mem_support x).2 ⟨d, hd, hx⟩)
      rw [show monomial d (p.coeff d) = C (p.coeff d) * monomial d 1 by
        rw [C_mul_monomial, mul_one], map_mul, MvPolynomial.aeval_C, hρ_mon]
      simp [hdsub]
    set I := Ideal.span (S (c.support : Set σ))
    set r := idealReduce m I (monomial c 1)
    have hρ_I : ∀ q ∈ I, ρ q ∈ I := by
      intro q hq
      refine Submodule.span_induction (s := S (c.support : Set σ)) (p := fun q _ => ρ q ∈ I)
        (fun p hp => ?_) (by simp) (fun a b _ _ ha hb => by rw [map_add]; exact I.add_mem ha hb)
        (fun a b _ hb => by rw [smul_eq_mul, map_mul]; exact I.mul_mem_left _ hb) hq
      rw [hρ_id p (fun x hx => Or.inr (mem_polySetVars_iff.2 ⟨p, hp, hx⟩))]
      exact Ideal.subset_span hp
    have hρr_eq : ρ r = ∑ e ∈ r.support,
        if (e.support : Set σ) ⊆ V0 then monomial e (r.coeff e) else 0 := by
      conv_lhs => rw [r.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [show monomial e (r.coeff e) = C (r.coeff e) * monomial e 1 by
        rw [C_mul_monomial, mul_one], map_mul, MvPolynomial.aeval_C, hρ_mon]
      split_ifs <;> simp [C_mul_monomial]
    have hρ_r_supp : (ρ r).support ⊆ r.support := by
      intro d hd
      rw [hρr_eq, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hd
      obtain ⟨e, he, hne0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
      split_ifs at hne0 with hsub
      · rw [MvPolynomial.coeff_monomial] at hne0
        split_ifs at hne0 with hed
        · exact hed ▸ he
        · exact (hne0 rfl).elim
      · simp at hne0
    have hρ_r_eq : ρ r = r := by
      refine (idealReduce_eq_iff.2 ⟨fun d hd =>
        not_isReducible_of_mem_support_idealReduce (hρ_r_supp hd), ?_⟩).symm
      have h1 : monomial c 1 - ρ r = ρ (monomial c 1 - r) := by
        rw [map_sub, hρ_mon]
        simp [V0]
      rw [h1]
      exact hρ_I _ (sub_idealReduce_mem (monomial c 1))
    have hc'_vars : (c'.support : Set σ) ⊆ V0 := by
      have hcoeff : (ρ r).coeff c' ≠ 0 := by
        rw [hρ_r_eq]
        exact MvPolynomial.mem_support_iff.1 hc'
      rw [hρr_eq, MvPolynomial.coeff_sum] at hcoeff
      obtain ⟨e, _, hne0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
      split_ifs at hne0 with hsub
      · rw [MvPolynomial.coeff_monomial] at hne0
        split_ifs at hne0 with hed
        · exact hed ▸ hsub
        · exact (hne0 rfl).elim
      · simp at hne0
    let c₁' : σ →₀ ℕ := c'.filter (fun x => x ∈ c.support)
    let c₂' : σ →₀ ℕ := c'.filter (fun x => x ∉ c.support)
    have hsplit : c₁' + c₂' = c' := by
      ext x
      simp only [c₁', c₂', Finsupp.add_apply, Finsupp.filter_apply]
      split_ifs <;> omega
    have hc₁'_vars : (c₁'.support : Set σ) ⊆ (c.support : Set σ) := by
      intro x hx
      have := (Finsupp.mem_support_iff.1 hx)
      simp only [c₁', Finsupp.filter_apply] at this
      split_ifs at this with h
      · exact h
      · exact (this rfl).elim
    have hc₂'_vars : (c₂'.support : Set σ) ⊆ polySetVars (S (c.support : Set σ)) := by
      intro x hx
      have hne0 := Finsupp.mem_support_iff.1 hx
      simp only [c₂', Finsupp.filter_apply] at hne0
      split_ifs at hne0 with h
      · exact (hne0 rfl).elim
      · exact (hc'_vars (Finsupp.mem_support_iff.2 hne0)).resolve_left h
    have hc₂'_lt : m.toSyn c₂' < m.toSyn c := by
      have hle : m.toSyn c₂' ≤ m.toSyn c' := by
        rw [← hsplit, map_add]
        exact le_add_of_nonneg_left (by simp)
      exact lt_of_le_of_lt hle hlt
    have hSc₂' : S (c₂'.support : Set σ) ⊆ S (c.support : Set σ) :=
      hS.vars_closed c c₂' hc₂'_lt hc₂'_vars
    have hstep_mul : ∀ ms : Multiset σ,
        S ((ms.toFinsupp + c₂').support : Set σ) ⊆ S ((ms.toFinsupp + c).support : Set σ) := by
      intro ms
      induction ms using Multiset.induction_on with
      | empty => simpa [Multiset.toFinsupp_zero] using hSc₂'
      | cons x s ihs =>
        rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton,
          add_assoc, add_assoc]
        have hlt' : m.toSyn (s.toFinsupp + c₂') < m.toSyn (s.toFinsupp + c) := by
          rw [map_add, map_add]
          exact add_lt_add_right hc₂'_lt _
        exact hS.mul_mono x _ _ hlt' ihs
    have hSc' : S (c'.support : Set σ) ⊆ S (c.support : Set σ) := by
      have hsub := hstep_mul c₁'.toMultiset
      rw [Finsupp.toMultiset_toFinsupp, hsplit] at hsub
      have hsupp_eq : ((c₁' + c).support : Set σ) = (c.support : Set σ) := by
        ext x
        simp only [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.add_apply]
        constructor
        · intro hx
          by_contra hc0x
          have : c₁' x = 0 := by
            by_contra h1
            exact Finsupp.mem_support_iff.1 (hc₁'_vars (Finsupp.mem_support_iff.2 h1)) hc0x
          omega
        · intro hx; omega
      rwa [hsupp_eq] at hsub
    exact ⟨hSc', fun x => hS.mul_mono x c c' hlt hSc'⟩

/-- If every monomial `c` irreducible modulo `⟨S(c)⟩` with `S(c) ⊆ Q` remains irreducible modulo
`⟨Q⟩`, then `R_{⟨Q⟩}(c') = R_{⟨S(c')⟩}(c')` whenever `S(c') ⊆ Q`. -/
theorem idealReduce_eq_of_irreducible_preserved {m : MonomialOrder σ}
    {P : Set (MvPolynomial σ K)} {S : Set σ → Set (MvPolynomial σ K)} (hS : IsSupport m P S)
    {Q : Set (MvPolynomial σ K)}
    (hirr : ∀ c : σ →₀ ℕ, S (c.support : Set σ) ⊆ Q →
      ¬ IsReducible m (Ideal.span (S (c.support : Set σ))) c →
      ¬ IsReducible m (Ideal.span Q) c)
    {c' : σ →₀ ℕ} (hc' : S (c'.support : Set σ) ⊆ Q) :
    idealReduce m (Ideal.span Q) (monomial c' 1) =
      idealReduce m (Ideal.span (S (c'.support : Set σ))) (monomial c' 1) := by
  refine idealReduce_eq_iff.2 ⟨fun d hd => ?_, ?_⟩
  · have hSd : S (d.support : Set σ) ⊆ S (c'.support : Set σ) :=
      (support_subset_of_mem_support_idealReduce hS hd).1
    have hdirr : ¬ IsReducible m (Ideal.span (S (d.support : Set σ))) d := by
      rw [isReducible_iff]
      rintro ⟨q, hq, hq0, hdeg⟩
      exact not_isReducible_of_mem_support_idealReduce hd
        (isReducible_iff.2 ⟨q, Ideal.span_mono hSd hq, hq0, hdeg⟩)
    exact hirr d (hSd.trans hc') hdirr
  · exact Ideal.span_mono hc' (sub_idealReduce_mem (monomial c' 1))

private noncomputable def supportLinearMap (m : MonomialOrder σ)
    (S : Set σ → Set (MvPolynomial σ K)) : MvPolynomial σ K →ₗ[K] MvPolynomial σ K := by
  classical
  let redMon : (σ →₀ ℕ) → MvPolynomial σ K := fun c =>
    idealReduce m (Ideal.span (S (c.support : Set σ))) (monomial c 1)
  exact
    { toFun := fun p => ∑ c ∈ p.support, p.coeff c • redMon c
      map_add' := fun p q => by
        have hsub : ∀ f : MvPolynomial σ K, f.support ⊆ p.support ∪ q.support →
            ∑ c ∈ f.support, f.coeff c • redMon c =
            ∑ c ∈ p.support ∪ q.support, f.coeff c • redMon c := fun f hf =>
          Finset.sum_subset hf fun c _ hc => by
            rw [MvPolynomial.notMem_support_iff.1 hc, zero_smul]
        rw [hsub (p + q) MvPolynomial.support_add, hsub p Finset.subset_union_left,
          hsub q Finset.subset_union_right, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul]
      map_smul' := fun a p => by
        simp only [RingHom.id_apply]
        have hsub : (a • p).support ⊆ p.support := fun c hc => by
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul] at hc
          exact MvPolynomial.mem_support_iff.2 fun h0 => hc (by simp [h0])
        rw [Finset.sum_subset hsub fun c _ hc => by
          rw [MvPolynomial.notMem_support_iff.1 hc, zero_smul], Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul] }

private theorem supportLinearMap_apply (m : MonomialOrder σ)
    (S : Set σ → Set (MvPolynomial σ K)) (p : MvPolynomial σ K) :
    supportLinearMap m S p = ∑ c ∈ p.support, p.coeff c •
      idealReduce m (Ideal.span (S (c.support : Set σ))) (monomial c 1) := rfl

private theorem supportLinearMap_monomial (m : MonomialOrder σ)
    (S : Set σ → Set (MvPolynomial σ K)) (c : σ →₀ ℕ) :
    supportLinearMap m S (monomial c 1) =
      idealReduce m (Ideal.span (S (c.support : Set σ))) (monomial c 1) := by
  classical
  rw [supportLinearMap_apply]
  simp [MvPolynomial.support_monomial, MvPolynomial.coeff_monomial]

/-- Alekhnovich–Razborov support lower-bound criterion: if `F` has degree at most `D` and admits a
support `S` satisfying local satisfiability and irreducibility preservation up to degree `D`, then
every Polynomial Calculus refutation of `F` over `K` requires degree strictly greater than `D`. -/
theorem not_refutableInDegree_of_support {D : ℕ} {F : List (MvPolynomial σ K)}
    (hFdeg : ∀ p ∈ F, p.totalDegree ≤ D)
    {m : MonomialOrder σ} {S : Set σ → Set (MvPolynomial σ K)}
    (hS : IsSupport m {p | p ∈ F} S)
    (hsat : ∀ c : σ →₀ ℕ, c.degree ≤ D →
      ∃ α : σ → K, ∀ p ∈ S (c.support : Set σ), eval α p = 0)
    (hred : ∀ c : σ →₀ ℕ, c.degree ≤ D → ∀ c' : σ →₀ ℕ,
      S (c'.support : Set σ) ⊆ S (c.support : Set σ) →
      (IsReducible m (Ideal.span (S (c'.support : Set σ))) c' ↔
        IsReducible m (Ideal.span (S (c.support : Set σ))) c')) :
    ¬ Cslib.Logic.PL.PC.RefutableInDegree F D := by
  classical
  let R := supportLinearMap (K := K) m S
  have hR_mon : ∀ c : σ →₀ ℕ,
      R (monomial c 1) = idealReduce m (Ideal.span (S (c.support : Set σ))) (monomial c 1) :=
    supportLinearMap_monomial m S
  have hR_apply : ∀ p : MvPolynomial σ K,
      R p = ∑ c ∈ p.support, p.coeff c •
        idealReduce m (Ideal.span (S (c.support : Set σ))) (monomial c 1) :=
    supportLinearMap_apply m S
  refine not_refutableInDegree_of_pseudoReduction (R := R) ⟨?_, ?_, ?_⟩
  · have h1 : (1 : MvPolynomial σ K) = monomial 0 1 := rfl
    rw [h1, hR_mon]
    refine idealReduce_of_irreducible fun c hc => ?_
    have hc0 : c = 0 := by
      rw [MvPolynomial.support_monomial] at hc
      split_ifs at hc with h
      · exact (one_ne_zero h).elim
      · exact Finset.mem_singleton.1 hc
    subst hc0
    rw [isReducible_iff]
    rintro ⟨q, hqI, hq0, hdeg0⟩
    obtain ⟨α, hα⟩ := hsat 0 (by simp)
    have hq_eval : eval α q = 0 :=
      Submodule.span_induction (s := S ((0 : σ →₀ ℕ).support : Set σ))
        (p := fun f _ => eval α f = 0) (fun f hf => hα f hf) (by simp)
        (fun a b _ _ ha hb => by simp [ha, hb]) (fun a b _ hb => by simp [smul_eq_mul, hb]) hqI
    have hq_const : q = C (q.coeff 0) := by
      ext d
      by_cases hd : d = 0
      · subst hd; simp
      · rw [MvPolynomial.coeff_C]
        simp only [Ne.symm hd, ↓reduceIte]
        by_contra hne
        have hle : m.toSyn d ≤ m.toSyn (m.degree q) :=
          m.le_degree (MvPolynomial.mem_support_iff.2 hne)
        rw [hdeg0] at hle
        have h0le : m.toSyn 0 ≤ m.toSyn d := by simp
        exact hd (m.toSyn.injective (le_antisymm hle h0le))
    have hcne : q.coeff 0 ≠ 0 := by
      intro h0
      exact hq0 (by rw [hq_const, h0, map_zero])
    rw [hq_const, eval_C] at hq_eval
    exact hcne hq_eval
  · intro p hp
    by_cases hp0 : p = 0
    · simp [hp0]
    · set c1 := m.degree p
      have hc1deg : c1.degree ≤ D := (MvPolynomial.le_totalDegree (m.degree_mem_support hp0)).trans
        (hFdeg p hp)
      obtain ⟨hpS, hsub⟩ := support_subset_of_mem_support hS hp hp0
      rw [hR_apply]
      have hcongr : ∀ c ∈ p.support,
          idealReduce m (Ideal.span (S (c.support : Set σ))) (monomial c 1) =
          idealReduce m (Ideal.span (S (c1.support : Set σ))) (monomial c 1) := fun c hc => by
        refine (idealReduce_eq_of_irreducible_preserved hS (Q := S (c1.support : Set σ))
          (fun d hd => (hred c1 hc1deg d hd).not.1) (hsub c hc)).symm
      calc ∑ c ∈ p.support, p.coeff c •
              idealReduce m (Ideal.span (S (c.support : Set σ))) (monomial c 1)
          = ∑ c ∈ p.support, p.coeff c •
              idealReduce m (Ideal.span (S (c1.support : Set σ))) (monomial c 1) :=
            Finset.sum_congr rfl fun c hc => by rw [hcongr c hc]
        _ = idealReduce m (Ideal.span (S (c1.support : Set σ)))
              (∑ c ∈ p.support, p.coeff c • monomial c 1) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun c _ => (map_smul _ _ _).symm
        _ = idealReduce m (Ideal.span (S (c1.support : Set σ))) p := by
            congr 1
            conv_rhs => rw [p.as_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Algebra.smul_def, algebraMap_eq, C_mul_monomial, mul_one]
        _ = 0 := idealReduce_eq_zero_iff.2 (Ideal.subset_span hpS)
  · intro x c hcdeg
    have hxc_deg : (Finsupp.single x 1 + c).degree ≤ D := by
      rw [map_add, Finsupp.degree_single]
      omega
    have hX_mon : ∀ d : σ →₀ ℕ, X x * monomial d (1 : K) = monomial (Finsupp.single x 1 + d) 1 := by
      intro d
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    set r := idealReduce m (Ideal.span (S (c.support : Set σ))) (monomial c 1)
    have hSub_c : S (c.support : Set σ) ⊆ S ((Finsupp.single x 1 + c).support : Set σ) := by
      refine support_subset_of_vars_subset hS fun y hy => ?_
      simp only [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.add_apply] at hy ⊢
      omega
    have hrhs : R (X x * R (monomial c 1)) =
        idealReduce m (Ideal.span (S ((Finsupp.single x 1 + c).support : Set σ))) (X x * r) := by
      rw [hR_mon]
      have hXr_sum : X x * r =
          ∑ d ∈ r.support, r.coeff d • monomial (Finsupp.single x 1 + d) 1 := by
        conv_lhs => rw [r.as_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [show monomial d (r.coeff d) = r.coeff d • monomial d 1 by
          rw [Algebra.smul_def, algebraMap_eq, C_mul_monomial, mul_one],
          mul_smul_comm, hX_mon]
      rw [hXr_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [map_smul, map_smul, hR_mon]
      have hSxd : S ((Finsupp.single x 1 + d).support : Set σ) ⊆
          S ((Finsupp.single x 1 + c).support : Set σ) :=
        (support_subset_of_mem_support_idealReduce hS hd).2 x
      have hEq_d := (idealReduce_eq_of_irreducible_preserved hS
        (Q := S ((Finsupp.single x 1 + c).support : Set σ))
        (fun e he => (hred (Finsupp.single x 1 + c) hxc_deg e he).not.1) hSxd).symm
      rw [hEq_d]
    rw [hrhs, hX_mon, hR_mon, ← hX_mon]
    exact (idealReduce_mul_idealReduce_of_le (Ideal.span_mono hSub_c) (monomial c 1) (X x)).symm

end CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus
