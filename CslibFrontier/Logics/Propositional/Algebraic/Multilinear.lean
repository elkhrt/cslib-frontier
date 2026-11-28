module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.CNF
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real Multilinear Polynomials and Boolean Indicator Algebras

This module formalizes the commutative `ℝ`-algebra of real multilinear polynomials
`ℝ[xᵥ : v ∈ V] / ⟨xᵥ² - xᵥ⟩`, realized as `MonoidAlgebra ℝ (UnionMonoid V)` where `UnionMonoid V`
is the commutative idempotent monoid of finite variable subsets under set union.

The library provides the universal `ℝ`-algebra homomorphism `liftHom` from idempotent images of
variables, Boolean evaluation `eval`, partial restriction `restrict`, variable relabelling
`relabel`, multilinearization `multilinHom : MvPolynomial V ℝ →ₐ[ℝ] MultilinPoly V`, canonical
section `toMvPoly`, total degree `degree`, domain-indexed degree `domDegree`, monomial count
`monomialCount`, indicator polynomials `indicator` and `indicatorOn`, and linear CNF clause
encodings `clauseSumPoly` and `clauseIneqPoly`.

## Main definitions

* `CslibFrontier.Logics.Propositional.Algebraic.UnionMonoid`: finite sets of variables under union,
  indexing multilinear monomials.
* `CslibFrontier.Logics.Propositional.Algebraic.MultilinPoly`: the commutative `ℝ`-algebra of real
  multilinear polynomials, realized as `MonoidAlgebra ℝ (UnionMonoid V)`.
* `CslibFrontier.Logics.Propositional.Algebraic.MultilinPoly.liftHom`: universal `ℝ`-algebra
  homomorphism from idempotent images of variables.
* `CslibFrontier.Logics.Propositional.Algebraic.MultilinPoly.eval`, `restrict`, `relabel`,
  `multilinHom`, `toMvPoly`: Boolean evaluation, partial restriction, variable relabelling,
  multilinearization from `MvPolynomial V ℝ`, and canonical multilinear section.
* `CslibFrontier.Logics.Propositional.Algebraic.MultilinPoly.degree`, `domDegree`,
  `monomialCount`: total degree, domain-indexed degree, and monomial count.
* `CslibFrontier.Logics.Propositional.Algebraic.MultilinPoly.litPoly`, `indicator`, `indicatorOn`,
  `clauseSumPoly`, `clauseIneqPoly`: literal and partial-assignment indicators and linear CNF
  clause encodings.

## Main results

* `CslibFrontier.Logics.Propositional.Algebraic.MultilinPoly.sum_indicatorOn_eq_one`: indicator
  polynomials over all Boolean assignments to a finite variable set sum syntactically to `1`.
* `CslibFrontier.Logics.Propositional.Algebraic.MultilinPoly.multilinear_representation_unique`:
  every real-valued function on a finite Boolean hypercube has a unique multilinear polynomial
  representation.
* `CslibFrontier.Logics.Propositional.Algebraic.MultilinPoly.ext_eval_of_arbitrary`: multilinear
  polynomials over an arbitrary variable type are determined by their Boolean evaluations.
* `CslibFrontier.Logics.Propositional.Algebraic.MultilinPoly.pow_eq_self_of_eval_zero_or_one`:
  every `{0, 1}`-valued multilinear polynomial is syntactically idempotent.
* `CslibFrontier.Logics.Propositional.Algebraic.MultilinPoly.multilinHom_clause_toPoly` and
  `eval_clauseIneqPoly_nonneg_iff`: compatibility with linear cutting-planes / Positivstellensatz
  clause encodings and exact characterization of clause satisfaction.
-/

public section

namespace CslibFrontier.Logics.Propositional.Algebraic

open Cslib.Logic.PL Finset

/-- Finite sets of variables equipped with union as multiplication, indexing multilinear
monomials `∏_{v ∈ s} xᵥ` with `(∏_{v ∈ A} xᵥ) · (∏_{v ∈ B} xᵥ) = ∏_{v ∈ A ∪ B} xᵥ`. -/
@[ext]
structure UnionMonoid (V : Type*) where
  /-- The underlying finite set of variables in the multilinear monomial. -/
  sets : Finset V
  deriving DecidableEq

namespace UnionMonoid

variable {V : Type*}

instance : One (UnionMonoid V) := ⟨⟨∅⟩⟩
instance [DecidableEq V] : Mul (UnionMonoid V) := ⟨fun a b ↦ ⟨a.sets ∪ b.sets⟩⟩

@[simp] theorem one_sets : (1 : UnionMonoid V).sets = ∅ := rfl
@[simp] theorem mul_sets [DecidableEq V] (a b : UnionMonoid V) :
    (a * b).sets = a.sets ∪ b.sets := rfl

instance [DecidableEq V] : CommMonoid (UnionMonoid V) where
  mul_assoc a b c := UnionMonoid.ext (Finset.union_assoc _ _ _)
  one_mul a := UnionMonoid.ext (Finset.empty_union _)
  mul_one a := UnionMonoid.ext (Finset.union_empty _)
  mul_comm a b := UnionMonoid.ext (Finset.union_comm _ _)

@[simp] theorem mul_self [DecidableEq V] (a : UnionMonoid V) : a * a = a :=
  UnionMonoid.ext (Finset.union_idempotent _)

end UnionMonoid

/-- The commutative `ℝ`-algebra of real multilinear polynomials over variables `V`,
canonically isomorphic to `ℝ[xᵥ : v ∈ V] / ⟨xᵥ² - xᵥ⟩`. -/
abbrev MultilinPoly (V : Type*) : Type _ := MonoidAlgebra ℝ (UnionMonoid V)

namespace MultilinPoly

variable {V W D : Type*}

/-- The multilinear monomial `c · ∏_{v ∈ s} xᵥ`. -/
noncomputable def monomial (s : Finset V) (c : ℝ) : MultilinPoly V :=
  MonoidAlgebra.single ⟨s⟩ c

/-- The variable `xᵥ` as a multilinear polynomial. -/
noncomputable def var (v : V) : MultilinPoly V :=
  monomial {v} 1

/-- The constant polynomial `c` as a multilinear polynomial. -/
noncomputable def const (c : ℝ) : MultilinPoly V :=
  monomial ∅ c

@[simp] theorem const_eq_algebraMap [DecidableEq V] (c : ℝ) :
    const (V := V) c = algebraMap ℝ (MultilinPoly V) c := by
  have h1 : (⟨∅⟩ : UnionMonoid V) = 1 := rfl
  rw [const, monomial, h1, Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def,
    MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

theorem one_eq_monomial : (1 : MultilinPoly V) = monomial ∅ 1 := by
  have h1 : (⟨∅⟩ : UnionMonoid V) = 1 := rfl
  rw [monomial, h1, MonoidAlgebra.one_def]

@[simp] theorem monomial_zero (s : Finset V) : monomial s 0 = 0 := by
  simp [monomial]

theorem monomial_empty (c : ℝ) : monomial (∅ : Finset V) c = const c := by
  rw [const]

theorem monomial_mul_monomial [DecidableEq V] (s t : Finset V) (a b : ℝ) :
    monomial s a * monomial t b = monomial (s ∪ t) (a * b) := by
  rw [monomial, monomial, monomial, MonoidAlgebra.single_mul_single]
  rfl

@[simp] theorem var_mul_var [DecidableEq V] (v : V) : var v * var v = var v := by
  simp [var, monomial_mul_monomial]

@[simp] theorem var_sq [DecidableEq V] (v : V) : var v ^ 2 = var v := by
  rw [sq, var_mul_var]

private theorem var_pow_of_pos [DecidableEq V] (v : V) : ∀ {k : ℕ}, 1 ≤ k → var v ^ k = var v
  | 0, hk => absurd hk (by omega)
  | 1, _ => pow_one _
  | k + 2, _ => by rw [pow_succ, var_pow_of_pos v (by omega), var_mul_var]

theorem prod_var [DecidableEq V] (s : Finset V) : (∏ v ∈ s, var v) = monomial s 1 := by
  induction s using Finset.induction_on with
  | empty => exact one_eq_monomial
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, var, monomial_mul_monomial, one_mul, Finset.singleton_union]

theorem smul_monomial (a b : ℝ) (s : Finset V) :
    a • monomial s b = monomial s (a * b) := by
  simp [monomial, MonoidAlgebra.smul_single]

theorem as_sum (p : MultilinPoly V) :
    p = ∑ m ∈ p.coeff.support, monomial m.sets (p.coeff m) := by
  exact (MonoidAlgebra.sum_coeff_single p).symm

private theorem prod_union_of_idemp [DecidableEq V] {A : Type*} [CommRing A]
    (f : V → A) (hf : ∀ v, f v * f v = f v) (s t : Finset V) :
    (∏ v ∈ s ∪ t, f v) = (∏ v ∈ s, f v) * ∏ v ∈ t, f v := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.insert_union, Finset.prod_insert ha]
    by_cases hat : a ∈ t
    · have hu : a ∈ s ∪ t := Finset.mem_union_right s hat
      rw [Finset.insert_eq_of_mem hu, ih, ← Finset.mul_prod_erase t f hat]
      calc (∏ x ∈ s, f x) * (f a * ∏ x ∈ t.erase a, f x)
          = (∏ x ∈ s, f x) * ((f a * f a) * ∏ x ∈ t.erase a, f x) := by rw [hf a]
        _ = f a * (∏ x ∈ s, f x) * (f a * ∏ x ∈ t.erase a, f x) := by ring
    · have hu : a ∉ s ∪ t := fun h ↦ (Finset.mem_union.1 h).elim ha hat
      rw [Finset.prod_insert hu, ih, mul_assoc]

/-- Universal `ℝ`-algebra homomorphism `MultilinPoly V →ₐ[ℝ] A` determined by idempotent images
`f v * f v = f v` in a commutative `ℝ`-algebra `A`. -/
noncomputable def liftHom [DecidableEq V] {A : Type*} [CommRing A] [Algebra ℝ A]
    (f : V → A) (hf : ∀ v, f v * f v = f v) : MultilinPoly V →ₐ[ℝ] A :=
  let g : UnionMonoid V →* A :=
    { toFun := fun m ↦ ∏ v ∈ m.sets, f v
      map_one' := by simp
      map_mul' := fun a b ↦ prod_union_of_idemp f hf a.sets b.sets }
  { MonoidAlgebra.liftNCRingHom (algebraMap ℝ A) g (fun _ _ ↦ Commute.all _ _) with
    commutes' := fun r ↦ by
      rw [← const_eq_algebraMap, const, monomial]
      change MonoidAlgebra.liftNCRingHom (algebraMap ℝ A) g _ (MonoidAlgebra.single 1 r) = _
      rw [MonoidAlgebra.liftNCRingHom_single, map_one, mul_one] }

@[simp] theorem liftHom_monomial [DecidableEq V] {A : Type*} [CommRing A] [Algebra ℝ A]
    (f : V → A) (hf : ∀ v, f v * f v = f v) (s : Finset V) (c : ℝ) :
    liftHom f hf (monomial s c) = c • ∏ v ∈ s, f v := by
  simp [liftHom, monomial, Algebra.smul_def]
  rfl

@[simp] theorem liftHom_var [DecidableEq V] {A : Type*} [CommRing A] [Algebra ℝ A]
    (f : V → A) (hf : ∀ v, f v * f v = f v) (v : V) :
    liftHom f hf (var v) = f v := by
  simp [var, liftHom_monomial]

theorem liftHom_const [DecidableEq V] {A : Type*} [CommRing A] [Algebra ℝ A]
    (f : V → A) (hf : ∀ v, f v * f v = f v) (c : ℝ) :
    liftHom f hf (const c) = algebraMap ℝ A c := by
  rw [const, liftHom_monomial, Finset.prod_empty, Algebra.algebraMap_eq_smul_one]

/-- Evaluation of a multilinear polynomial at a `0`/`1`-assignment `α : V → Bool`. -/
noncomputable def eval [DecidableEq V] (α : V → Bool) : MultilinPoly V →ₐ[ℝ] ℝ :=
  liftHom (fun v ↦ if α v then (1 : ℝ) else 0) (fun v ↦ by cases α v <;> simp)

@[simp] theorem eval_var [DecidableEq V] (α : V → Bool) (v : V) :
    eval α (var v) = if α v then 1 else 0 :=
  liftHom_var _ _ v

theorem eval_monomial [DecidableEq V] (α : V → Bool) (s : Finset V) (c : ℝ) :
    eval α (monomial s c) = c * ∏ v ∈ s, (if α v then (1 : ℝ) else 0) := by
  simp [eval, liftHom_monomial]

/-- Partial restriction of a multilinear polynomial by a partial assignment
`ρ : V → Option Bool`. -/
noncomputable def restrict [DecidableEq V] (ρ : V → Option Bool) :
    MultilinPoly V →ₐ[ℝ] MultilinPoly V :=
  liftHom
    (fun v ↦ match ρ v with | none => var v | some false => 0 | some true => 1)
    (fun v ↦ by cases h : ρ v with | none => simp | some b => cases b <;> simp)

@[simp] theorem restrict_var [DecidableEq V] (ρ : V → Option Bool) (v : V) :
    restrict ρ (var v) =
      match ρ v with | none => var v | some false => 0 | some true => 1 :=
  liftHom_var _ _ v

theorem restrict_monomial [DecidableEq V] (ρ : V → Option Bool) (s : Finset V) (c : ℝ) :
    restrict ρ (monomial s c) =
      if ∃ v ∈ s, ρ v = some false then 0
      else monomial (s.filter fun v ↦ (ρ v).isNone) c := by
  rw [restrict, liftHom_monomial]
  by_cases hfalse : ∃ v ∈ s, ρ v = some false
  · simp only [hfalse, ↓reduceIte]
    obtain ⟨v, hv, hρv⟩ := hfalse
    rw [Finset.prod_eq_zero hv (by simp [hρv]), smul_zero]
  · simp only [hfalse, ↓reduceIte]
    push Not at hfalse
    have hprod : (∏ v ∈ s, match ρ v with | none => var v | some false => 0 | some true => 1) =
        ∏ v ∈ s.filter (fun v ↦ (ρ v).isNone), var v := by
      rw [← Finset.prod_filter_mul_prod_filter_not s (fun v ↦ (ρ v).isNone = true)]
      have hleft : (∏ v ∈ s.filter (fun v ↦ (ρ v).isNone = true),
          match ρ v with | none => var v | some false => 0 | some true => 1) =
          ∏ v ∈ s.filter (fun v ↦ (ρ v).isNone = true), var v := by
        refine Finset.prod_congr rfl fun v hv ↦ ?_
        have hn := (Finset.mem_filter.1 hv).2
        cases h : ρ v <;> simp_all
      have hright : (∏ v ∈ s.filter (fun v ↦ ¬(ρ v).isNone = true),
          match ρ v with | none => var v | some false => 0 | some true => 1) = 1 := by
        refine Finset.prod_eq_one fun v hv ↦ ?_
        have ⟨hvs, hn⟩ := Finset.mem_filter.1 hv
        cases h : ρ v with
        | none => simp [h] at hn
        | some b =>
          cases b with
          | false => exact absurd h (hfalse v hvs)
          | true => rfl
      rw [hleft, hright, mul_one]
    rw [hprod, prod_var, smul_monomial, mul_one]

/-- Relabelling variables of a multilinear polynomial along a map `f : V → W`. -/
noncomputable def relabel [DecidableEq V] [DecidableEq W] (f : V → W) :
    MultilinPoly V →ₐ[ℝ] MultilinPoly W :=
  liftHom (fun v ↦ var (f v)) (fun v ↦ var_mul_var (f v))

@[simp] theorem relabel_var [DecidableEq V] [DecidableEq W] (f : V → W) (v : V) :
    relabel f (var v) = var (f v) :=
  liftHom_var _ _ v

theorem relabel_monomial [DecidableEq V] [DecidableEq W] (f : V → W) (s : Finset V) (c : ℝ) :
    relabel f (monomial s c) = monomial (s.image f) c := by
  rw [relabel, liftHom_monomial]
  have hprod : (∏ v ∈ s, var (f v)) = monomial (s.image f) 1 := by
    induction s using Finset.induction_on with
    | empty => exact one_eq_monomial
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, var, monomial_mul_monomial, one_mul, Finset.image_insert,
        Finset.singleton_union]
  rw [hprod, smul_monomial, mul_one]

theorem eval_relabel [DecidableEq V] [DecidableEq W] (f : V → W) (α : W → Bool)
    (p : MultilinPoly V) : eval α (relabel f p) = eval (α ∘ f) p := by
  conv_lhs => rw [as_sum p]
  conv_rhs => rw [as_sum p]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [relabel_monomial, eval_monomial, eval_monomial]
  congr 1
  by_cases h : ∀ v ∈ m.sets, α (f v) = true
  · rw [Finset.prod_eq_one (fun w hw ↦ by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
        simp [h v hv]),
      Finset.prod_eq_one (fun v hv ↦ by simp [h v hv])]
  · push Not at h
    obtain ⟨v, hv, hfv⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_image_of_mem f hv) (by simp [hfv]),
      Finset.prod_eq_zero hv (by simp [hfv])]

theorem eval_restrict [DecidableEq V] (ρ : V → Option Bool) (α : V → Bool) (p : MultilinPoly V) :
    eval α (restrict ρ p) =
      eval (fun v ↦ match ρ v with | none => α v | some b => b) p := by
  conv_lhs => rw [as_sum p]
  conv_rhs => rw [as_sum p]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← mul_one (p.coeff m), ← smul_monomial, ← prod_var, map_smul, map_smul, map_smul,
    map_prod, map_prod, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  cases h : ρ v with
  | none => simp [h]
  | some b => cases b <;> simp [h]

/-- Multilinearization `ℝ[V] →ₐ[ℝ] MultilinPoly V`, reducing `X v ^ 2 - X v` to `0`. -/
noncomputable def multilinHom [DecidableEq V] : MvPolynomial V ℝ →ₐ[ℝ] MultilinPoly V :=
  MvPolynomial.aeval var

@[simp] theorem multilinHom_X [DecidableEq V] (v : V) :
    multilinHom (MvPolynomial.X v) = var v :=
  MvPolynomial.aeval_X var v

theorem multilinHom_C [DecidableEq V] (c : ℝ) :
    multilinHom (MvPolynomial.C c) = const (V := V) c := by
  rw [multilinHom, MvPolynomial.aeval_C, const_eq_algebraMap]

@[simp] theorem multilinHom_X_sq_sub_X [DecidableEq V] (v : V) :
    multilinHom (MvPolynomial.X v ^ 2 - MvPolynomial.X v) = 0 := by
  simp

theorem eval_multilinHom [DecidableEq V] (α : V → Bool) (p : MvPolynomial V ℝ) :
    eval α (multilinHom p) = MvPolynomial.eval (fun v ↦ if α v then (1 : ℝ) else 0) p := by
  have h : (eval α).comp multilinHom =
      MvPolynomial.aeval (fun v ↦ if α v then (1 : ℝ) else 0) := by
    apply MvPolynomial.algHom_ext
    intro v
    simp
  simpa [MvPolynomial.aeval_def] using AlgHom.congr_fun h p

/-- Canonical section `MultilinPoly V →ₗ[ℝ] MvPolynomial V ℝ` sending each multilinear monomial
`monomial s c` to `C c * ∏ v ∈ s, X v`. -/
noncomputable def toMvPoly : MultilinPoly V →ₗ[ℝ] MvPolynomial V ℝ :=
  let f := MonoidAlgebra.liftNC (R := MvPolynomial V ℝ)
    MvPolynomial.C.toAddMonoidHom
    (fun m : UnionMonoid V ↦ ∏ v ∈ m.sets, MvPolynomial.X v)
  { toFun := f
    map_add' := f.map_add
    map_smul' := fun c x ↦ by
      classical
      conv_lhs => rw [as_sum x]
      conv_rhs => rw [as_sum x]
      rw [Finset.smul_sum, map_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [smul_monomial, monomial, monomial]
      simp only [f, MonoidAlgebra.liftNC_single, RingHom.toAddMonoidHom_eq_coe,
        AddMonoidHom.coe_ofClass, map_mul, RingHom.id_apply, MvPolynomial.smul_eq_C_mul,
        mul_assoc] }

@[simp] theorem toMvPoly_monomial (s : Finset V) (c : ℝ) :
    toMvPoly (monomial s c) = MvPolynomial.C c * ∏ v ∈ s, MvPolynomial.X v := by
  change MonoidAlgebra.liftNC (R := MvPolynomial V ℝ) MvPolynomial.C.toAddMonoidHom
    (fun m : UnionMonoid V ↦ ∏ v ∈ m.sets, MvPolynomial.X v) (MonoidAlgebra.single ⟨s⟩ c) = _
  rw [MonoidAlgebra.liftNC_single]
  rfl

@[simp] theorem toMvPoly_var (v : V) : toMvPoly (var v) = MvPolynomial.X v := by
  simp [var, toMvPoly_monomial]

@[simp] theorem multilinHom_toMvPoly [DecidableEq V] (p : MultilinPoly V) :
    multilinHom (toMvPoly p) = p := by
  conv_lhs => rw [as_sum p]
  conv_rhs => rw [as_sum p]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [toMvPoly_monomial, map_mul, multilinHom_C, map_prod]
  simp_rw [multilinHom_X]
  rw [prod_var, const, monomial_mul_monomial, Finset.empty_union, mul_one]

theorem eval_toMvPoly [DecidableEq V] (α : V → Bool) (p : MultilinPoly V) :
    MvPolynomial.eval (fun v ↦ if α v then (1 : ℝ) else 0) (toMvPoly p) = eval α p := by
  rw [← eval_multilinHom, multilinHom_toMvPoly]

/-! ### Degree, domain-degree, and monomial count -/

/-- The degree of a multilinear polynomial: the maximum size of a monomial in its support. -/
noncomputable def degree (p : MultilinPoly V) : ℕ :=
  p.coeff.support.sup fun m ↦ m.sets.card

/-- The set of domain indices mentioned by a variable set `s` under `dom : V → Option D`. -/
def domIndices [DecidableEq D] (dom : V → Option D) (s : Finset V) : Finset D :=
  s.biUnion fun v ↦ (dom v).toFinset

/-- The domain-degree of a multilinear polynomial with respect to `dom : V → Option D`:
the maximum number of distinct domain indices mentioned by any monomial in its support. -/
noncomputable def domDegree [DecidableEq D] (dom : V → Option D) (p : MultilinPoly V) : ℕ :=
  p.coeff.support.sup fun m ↦ (domIndices dom m.sets).card

/-- The number of distinct monomials (with nonzero coefficient) in a multilinear polynomial. -/
noncomputable def monomialCount (p : MultilinPoly V) : ℕ :=
  p.coeff.support.card

theorem monomialCount_eq (p : MultilinPoly V) : monomialCount p = p.coeff.support.card := by rfl

@[simp] theorem degree_zero : degree (0 : MultilinPoly V) = 0 := by
  simp [degree]

theorem degree_le_iff {p : MultilinPoly V} {d : ℕ} :
    degree p ≤ d ↔ ∀ m ∈ p.coeff.support, m.sets.card ≤ d :=
  Finset.sup_le_iff

theorem degree_monomial_le (s : Finset V) (c : ℝ) : degree (monomial s c) ≤ s.card := by
  rw [degree_le_iff]
  intro m hm
  have h : m = ⟨s⟩ := Finset.mem_singleton.1
    (Finsupp.support_single_subset (a := (⟨s⟩ : UnionMonoid V)) (b := c) hm)
  simp [h]

theorem degree_monomial (s : Finset V) {c : ℝ} (hc : c ≠ 0) : degree (monomial s c) = s.card := by
  unfold degree monomial
  change (Finsupp.single (⟨s⟩ : UnionMonoid V) c).support.sup (fun m ↦ m.sets.card) = s.card
  simp [Finsupp.support_single, hc]

@[simp] theorem degree_const (c : ℝ) : degree (const (V := V) c) = 0 :=
  Nat.eq_zero_of_le_zero (by simpa [const] using degree_monomial_le (∅ : Finset V) c)

@[simp] theorem degree_one : degree (1 : MultilinPoly V) = 0 := by
  rw [one_eq_monomial, monomial_empty, degree_const]

@[simp] theorem degree_var (v : V) : degree (var v) = 1 := by
  rw [var, degree_monomial {v} one_ne_zero, Finset.card_singleton]

theorem degree_add_le (p q : MultilinPoly V) :
    degree (p + q) ≤ max (degree p) (degree q) := by
  classical
  rw [degree_le_iff]
  intro m hm
  rcases Finset.mem_union.1 (Finsupp.support_add hm) with hp | hq
  · exact le_trans (Finset.le_sup (f := fun m : UnionMonoid V ↦ m.sets.card) hp) (le_max_left _ _)
  · exact le_trans (Finset.le_sup (f := fun m : UnionMonoid V ↦ m.sets.card) hq) (le_max_right _ _)

@[simp] theorem degree_neg (p : MultilinPoly V) : degree (-p) = degree p := by
  unfold degree
  change (-p.coeff).support.sup _ = _
  rw [Finsupp.support_neg]

theorem degree_sub_le (p q : MultilinPoly V) :
    degree (p - q) ≤ max (degree p) (degree q) := by
  rw [sub_eq_add_neg]
  exact (degree_add_le p (-q)).trans (by simp)

theorem degree_smul_le (c : ℝ) (p : MultilinPoly V) : degree (c • p) ≤ degree p := by
  rw [degree_le_iff]
  intro m hm
  exact Finset.le_sup (f := fun m : UnionMonoid V ↦ m.sets.card) (Finsupp.support_smul hm)

theorem degree_sum_le {ι : Type*} (s : Finset ι) (f : ι → MultilinPoly V) {d : ℕ}
    (hf : ∀ i ∈ s, degree (f i) ≤ d) : degree (∑ i ∈ s, f i) ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (degree_add_le _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

theorem degree_mul_le [DecidableEq V] (p q : MultilinPoly V) :
    degree (p * q) ≤ degree p + degree q := by
  conv_lhs => rw [as_sum p, as_sum q]
  rw [Finset.sum_mul]
  refine degree_sum_le _ _ fun m₁ hm₁ ↦ ?_
  rw [Finset.mul_sum]
  refine degree_sum_le _ _ fun m₂ hm₂ ↦ ?_
  rw [monomial_mul_monomial]
  refine (degree_monomial_le _ _).trans ((Finset.card_union_le _ _).trans ?_)
  exact Nat.add_le_add
    (Finset.le_sup (f := fun m : UnionMonoid V ↦ m.sets.card) hm₁)
    (Finset.le_sup (f := fun m : UnionMonoid V ↦ m.sets.card) hm₂)

theorem degree_prod_le [DecidableEq V] {ι : Type*} (s : Finset ι) (f : ι → MultilinPoly V) :
    degree (∏ i ∈ s, f i) ≤ ∑ i ∈ s, degree (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (degree_mul_le _ _).trans (Nat.add_le_add_left ih _)

theorem totalDegree_toMvPoly_le (p : MultilinPoly V) :
    (toMvPoly p).totalDegree ≤ degree p := by
  conv_lhs => rw [as_sum p]
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ ?_
  rw [toMvPoly_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have hle : ∑ v ∈ m.sets, (MvPolynomial.X v : MvPolynomial V ℝ).totalDegree ≤ m.sets.card := by
    calc ∑ v ∈ m.sets, (MvPolynomial.X v : MvPolynomial V ℝ).totalDegree
        ≤ ∑ _v ∈ m.sets, 1 := Finset.sum_le_sum fun v _ ↦ by simp [MvPolynomial.totalDegree_X]
      _ = m.sets.card := by simp
  exact hle.trans (Finset.le_sup (f := fun m : UnionMonoid V ↦ m.sets.card) hm)

theorem degree_multilinHom_le [DecidableEq V] (p : MvPolynomial V ℝ) :
    degree (multilinHom p) ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine degree_sum_le _ _ fun m hm ↦ ?_
  rw [MvPolynomial.monomial_eq, map_mul, multilinHom_C, Finsupp.prod, map_prod]
  simp_rw [map_pow, multilinHom_X]
  have hpow : ∀ v ∈ m.support, (var v) ^ (m v) = var v := fun v hv ↦
    var_pow_of_pos v (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hv))
  rw [Finset.prod_congr rfl hpow, prod_var, const, monomial_mul_monomial, Finset.empty_union,
    mul_one]
  refine (degree_monomial_le _ _).trans ?_
  have hcard : m.support.card ≤ m.sum fun _ e ↦ e := by
    calc m.support.card = ∑ _v ∈ m.support, 1 := by simp
      _ ≤ ∑ v ∈ m.support, m v :=
          Finset.sum_le_sum fun v hv ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hv)
      _ = m.sum fun _ e ↦ e := rfl
  exact hcard.trans (MvPolynomial.le_totalDegree hm)

/-! ### Domain-degree lemmas -/

section DomDegree

variable [DecidableEq D]

@[simp] theorem domIndices_empty (dom : V → Option D) : domIndices dom ∅ = ∅ := by
  simp [domIndices]

theorem domIndices_union [DecidableEq V] (dom : V → Option D) (s t : Finset V) :
    domIndices dom (s ∪ t) = domIndices dom s ∪ domIndices dom t := by
  simp [domIndices, Finset.union_biUnion]

theorem domIndices_subset_of_subset (dom : V → Option D) {s t : Finset V} (h : s ⊆ t) :
    domIndices dom s ⊆ domIndices dom t :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

@[simp] theorem domDegree_zero (dom : V → Option D) : domDegree dom (0 : MultilinPoly V) = 0 := by
  simp [domDegree]

theorem domDegree_le_iff {dom : V → Option D} {p : MultilinPoly V} {d : ℕ} :
    domDegree dom p ≤ d ↔ ∀ m ∈ p.coeff.support, (domIndices dom m.sets).card ≤ d :=
  Finset.sup_le_iff

theorem domDegree_monomial_le (dom : V → Option D) (s : Finset V) (c : ℝ) :
    domDegree dom (monomial s c) ≤ (domIndices dom s).card := by
  rw [domDegree_le_iff]
  intro m hm
  have h : m = ⟨s⟩ :=
    Finset.mem_singleton.1 (Finsupp.support_single_subset (a := (⟨s⟩ : UnionMonoid V)) (b := c) hm)
  simp [h]

@[simp] theorem domDegree_const (dom : V → Option D) (c : ℝ) :
    domDegree dom (const (V := V) c) = 0 :=
  Nat.eq_zero_of_le_zero (by simpa [const] using domDegree_monomial_le dom ∅ c)

@[simp] theorem domDegree_one (dom : V → Option D) :
    domDegree dom (1 : MultilinPoly V) = 0 := by
  rw [one_eq_monomial, monomial_empty, domDegree_const]

theorem domDegree_var_le (dom : V → Option D) (v : V) : domDegree dom (var v) ≤ 1 := by
  refine (domDegree_monomial_le dom {v} 1).trans ?_
  cases h : dom v <;> simp [domIndices, h]

theorem domDegree_add_le (dom : V → Option D) (p q : MultilinPoly V) :
    domDegree dom (p + q) ≤ max (domDegree dom p) (domDegree dom q) := by
  classical
  rw [domDegree_le_iff]
  intro m hm
  rcases Finset.mem_union.1 (Finsupp.support_add hm) with hp | hq
  · exact le_trans (Finset.le_sup (f := fun m : UnionMonoid V ↦ (domIndices dom m.sets).card) hp)
      (le_max_left _ _)
  · exact le_trans (Finset.le_sup (f := fun m : UnionMonoid V ↦ (domIndices dom m.sets).card) hq)
      (le_max_right _ _)

@[simp] theorem domDegree_neg (dom : V → Option D) (p : MultilinPoly V) :
    domDegree dom (-p) = domDegree dom p := by
  unfold domDegree
  change (-p.coeff).support.sup _ = _
  rw [Finsupp.support_neg]

theorem domDegree_sub_le (dom : V → Option D) (p q : MultilinPoly V) :
    domDegree dom (p - q) ≤ max (domDegree dom p) (domDegree dom q) := by
  rw [sub_eq_add_neg]
  exact (domDegree_add_le dom p (-q)).trans (by simp)

theorem domDegree_smul_le (dom : V → Option D) (c : ℝ) (p : MultilinPoly V) :
    domDegree dom (c • p) ≤ domDegree dom p := by
  rw [domDegree_le_iff]
  intro m hm
  exact Finset.le_sup (f := fun m : UnionMonoid V ↦ (domIndices dom m.sets).card)
    (Finsupp.support_smul hm)

theorem domDegree_sum_le (dom : V → Option D) {ι : Type*} (s : Finset ι)
    (f : ι → MultilinPoly V) {d : ℕ} (hf : ∀ i ∈ s, domDegree dom (f i) ≤ d) :
    domDegree dom (∑ i ∈ s, f i) ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (domDegree_add_le dom _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

theorem domDegree_mul_le [DecidableEq V] (dom : V → Option D) (p q : MultilinPoly V) :
    domDegree dom (p * q) ≤ domDegree dom p + domDegree dom q := by
  conv_lhs => rw [as_sum p, as_sum q]
  rw [Finset.sum_mul]
  refine domDegree_sum_le dom _ _ fun m₁ hm₁ ↦ ?_
  rw [Finset.mul_sum]
  refine domDegree_sum_le dom _ _ fun m₂ hm₂ ↦ ?_
  rw [monomial_mul_monomial]
  refine (domDegree_monomial_le dom _ _).trans ?_
  rw [domIndices_union]
  refine (Finset.card_union_le _ _).trans ?_
  exact Nat.add_le_add
    (Finset.le_sup (f := fun m : UnionMonoid V ↦ (domIndices dom m.sets).card) hm₁)
    (Finset.le_sup (f := fun m : UnionMonoid V ↦ (domIndices dom m.sets).card) hm₂)

theorem domDegree_le_degree (dom : V → Option D) (p : MultilinPoly V) :
    domDegree dom p ≤ degree p := by
  rw [domDegree_le_iff]
  intro m hm
  have hcard : (domIndices dom m.sets).card ≤ m.sets.card := by
    calc (domIndices dom m.sets).card
        ≤ ∑ v ∈ m.sets, ((dom v).toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ m.sets, 1 := Finset.sum_le_sum fun v _ ↦ by cases dom v <;> simp
      _ = m.sets.card := by simp
  exact hcard.trans (Finset.le_sup (f := fun m : UnionMonoid V ↦ m.sets.card) hm)

theorem domDegree_restrict_le [DecidableEq V] (dom : V → Option D) (ρ : V → Option Bool)
    (p : MultilinPoly V) : domDegree dom (restrict ρ p) ≤ domDegree dom p := by
  conv_lhs => rw [as_sum p]
  rw [map_sum]
  refine domDegree_sum_le dom _ _ fun m hm ↦ ?_
  rw [restrict_monomial]
  split_ifs
  · simp
  · refine (domDegree_monomial_le dom _ _).trans ?_
    exact (Finset.card_le_card (domIndices_subset_of_subset dom (Finset.filter_subset _ _))).trans
      (Finset.le_sup (f := fun m : UnionMonoid V ↦ (domIndices dom m.sets).card) hm)

end DomDegree

theorem degree_restrict_le [DecidableEq V] (ρ : V → Option Bool) (p : MultilinPoly V) :
    degree (restrict ρ p) ≤ degree p := by
  conv_lhs => rw [as_sum p]
  rw [map_sum]
  refine degree_sum_le _ _ fun m hm ↦ ?_
  rw [restrict_monomial]
  split_ifs
  · simp
  · exact (degree_monomial_le _ _).trans
      ((Finset.card_le_card (Finset.filter_subset _ _)).trans
        (Finset.le_sup (f := fun m : UnionMonoid V ↦ m.sets.card) hm))

/-! ### Monomial count lemmas -/

@[simp] theorem monomialCount_zero : monomialCount (0 : MultilinPoly V) = 0 := by
  simp [monomialCount]

theorem monomialCount_monomial_le (s : Finset V) (c : ℝ) :
    monomialCount (monomial s c) ≤ 1 := by
  unfold monomialCount monomial
  exact (Finset.card_le_card Finsupp.support_single_subset).trans (by simp)

theorem monomialCount_monomial {s : Finset V} {c : ℝ} (hc : c ≠ 0) :
    monomialCount (monomial s c) = 1 := by
  unfold monomialCount monomial
  change (Finsupp.single (⟨s⟩ : UnionMonoid V) c).support.card = 1
  simp [Finsupp.support_single, hc]

theorem monomialCount_add_le (p q : MultilinPoly V) :
    monomialCount (p + q) ≤ monomialCount p + monomialCount q := by
  classical
  unfold monomialCount
  exact (Finset.card_le_card Finsupp.support_add).trans (Finset.card_union_le _ _)

@[simp] theorem monomialCount_neg (p : MultilinPoly V) :
    monomialCount (-p) = monomialCount p := by
  unfold monomialCount
  change (-p.coeff).support.card = _
  rw [Finsupp.support_neg]

theorem monomialCount_sub_le (p q : MultilinPoly V) :
    monomialCount (p - q) ≤ monomialCount p + monomialCount q := by
  rw [sub_eq_add_neg]
  exact (monomialCount_add_le p (-q)).trans (by simp)

theorem monomialCount_smul_le (c : ℝ) (p : MultilinPoly V) :
    monomialCount (c • p) ≤ monomialCount p :=
  Finset.card_le_card Finsupp.support_smul

theorem monomialCount_sum_le {ι : Type*} (s : Finset ι) (f : ι → MultilinPoly V) :
    monomialCount (∑ i ∈ s, f i) ≤ ∑ i ∈ s, monomialCount (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (monomialCount_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem monomialCount_mul_le [DecidableEq V] (p q : MultilinPoly V) :
    monomialCount (p * q) ≤ monomialCount p * monomialCount q := by
  conv_lhs => rw [as_sum p, as_sum q]
  rw [Finset.sum_mul]
  refine (monomialCount_sum_le _ _).trans ?_
  calc ∑ m₁ ∈ p.coeff.support, monomialCount
          (monomial m₁.sets (p.coeff m₁) * ∑ m₂ ∈ q.coeff.support, monomial m₂.sets (q.coeff m₂))
      ≤ ∑ _m₁ ∈ p.coeff.support, q.coeff.support.card := by
        refine Finset.sum_le_sum fun m₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine (monomialCount_sum_le _ _).trans ?_
        calc ∑ m₂ ∈ q.coeff.support,
              monomialCount (monomial m₁.sets (p.coeff m₁) * monomial m₂.sets (q.coeff m₂))
            ≤ ∑ _m₂ ∈ q.coeff.support, 1 := by
              refine Finset.sum_le_sum fun m₂ _ ↦ ?_
              rw [monomial_mul_monomial]
              exact monomialCount_monomial_le _ _
          _ = q.coeff.support.card := by simp
    _ = monomialCount p * monomialCount q := by simp [monomialCount]

theorem monomialCount_multilinHom_le [DecidableEq V] (p : MvPolynomial V ℝ) :
    monomialCount (multilinHom p) ≤ p.support.card := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (monomialCount_sum_le _ _).trans ?_
  calc ∑ m ∈ p.support, monomialCount (multilinHom (MvPolynomial.monomial m (p.coeff m)))
      ≤ ∑ _m ∈ p.support, 1 := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [MvPolynomial.monomial_eq, map_mul, multilinHom_C, Finsupp.prod, map_prod]
        simp_rw [map_pow, multilinHom_X]
        have hpow : ∀ v ∈ m.support, (var v) ^ (m v) = var v := fun v hv ↦
          var_pow_of_pos v (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hv))
        rw [Finset.prod_congr rfl hpow, prod_var, const, monomial_mul_monomial, Finset.empty_union,
          mul_one]
        exact monomialCount_monomial_le _ _
    _ = p.support.card := by simp

private theorem support_sum_subset {ι : Type*} (s : Finset ι) (f : ι → MultilinPoly V)
    {m : UnionMonoid V} (hm : m ∈ (∑ i ∈ s, f i).coeff.support) :
    ∃ i ∈ s, m ∈ (f i).coeff.support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hm
    rcases Finset.mem_union.1 (Finsupp.support_add hm) with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, him⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, him⟩

private theorem support_mul_subset [DecidableEq V] {p q : MultilinPoly V} {m : UnionMonoid V}
    (hm : m ∈ (p * q).coeff.support) :
    ∃ m₁ ∈ p.coeff.support, ∃ m₂ ∈ q.coeff.support, m = m₁ * m₂ := by
  rw [as_sum p, as_sum q, Finset.sum_mul] at hm
  obtain ⟨m₁, hm₁, h1⟩ := support_sum_subset _ _ hm
  rw [Finset.mul_sum] at h1
  obtain ⟨m₂, hm₂, h2⟩ := support_sum_subset _ _ h1
  rw [monomial_mul_monomial] at h2
  have heq : m = ⟨m₁.sets ∪ m₂.sets⟩ := Finset.mem_singleton.1
    (Finsupp.support_single_subset (a := (⟨m₁.sets ∪ m₂.sets⟩ : UnionMonoid V)) h2)
  exact ⟨m₁, hm₁, m₂, hm₂, heq⟩

/-! ### Indicator polynomials and multilinear representation -/

/-- The indicator polynomial `δ_{v = b}`: `xᵥ` if `b = true`, and `1 - xᵥ` if `b = false`. -/
noncomputable def litPoly [DecidableEq V] (v : V) (b : Bool) : MultilinPoly V :=
  if b then var v else 1 - var v

@[simp] theorem litPoly_true [DecidableEq V] (v : V) : litPoly v true = var v := by
  simp [litPoly]

@[simp] theorem litPoly_false [DecidableEq V] (v : V) : litPoly v false = 1 - var v := by
  simp [litPoly]

@[simp] theorem eval_litPoly [DecidableEq V] (α : V → Bool) (v : V) (b : Bool) :
    eval α (litPoly v b) = if α v = b then 1 else 0 := by
  cases b <;> cases h : α v <;> simp [litPoly, h]

@[simp] theorem litPoly_sq [DecidableEq V] (v : V) (b : Bool) :
    litPoly v b ^ 2 = litPoly v b := by
  cases b with
  | true => simp
  | false =>
    rw [litPoly_false, sq]
    calc (1 - var v) * (1 - var v) = 1 - 2 * var v + var v * var v := by ring
      _ = 1 - var v := by rw [var_mul_var]; ring

@[simp] theorem litPoly_mul_neg [DecidableEq V] (v : V) (b : Bool) :
    litPoly v b * litPoly v (!b) = 0 := by
  cases b with
  | true =>
    simp only [litPoly_true, Bool.not_true, litPoly_false]
    calc var v * (1 - var v) = var v - var v * var v := by ring
      _ = 0 := by rw [var_mul_var, sub_self]
  | false =>
    simp only [litPoly_false, Bool.not_false, litPoly_true]
    calc (1 - var v) * var v = var v - var v * var v := by ring
      _ = 0 := by rw [var_mul_var, sub_self]

theorem litPoly_add_neg [DecidableEq V] (v : V) : litPoly v false + litPoly v true = 1 := by
  simp [litPoly]

theorem degree_litPoly [DecidableEq V] (v : V) (b : Bool) : degree (litPoly v b) = 1 := by
  cases b with
  | true => simp
  | false =>
    rw [litPoly_false]
    refine le_antisymm ((degree_sub_le 1 (var v)).trans (by simp)) ?_
    have hmem : (⟨{v}⟩ : UnionMonoid V) ∈ (1 - var v : MultilinPoly V).coeff.support := by
      rw [Finsupp.mem_support_iff]
      change (1 : MultilinPoly V).coeff ⟨{v}⟩ - (var v).coeff ⟨{v}⟩ ≠ 0
      have h1 : (1 : MultilinPoly V).coeff ⟨{v}⟩ = 0 := by
        rw [one_eq_monomial, monomial, MonoidAlgebra.coeff_single]
        simp [UnionMonoid.ext_iff]
      have h2 : (var v).coeff ⟨{v}⟩ = 1 := by simp [var, monomial]
      rw [h1, h2]
      norm_num
    exact le_trans (by simp) (Finset.le_sup (f := fun m : UnionMonoid V ↦ m.sets.card) hmem)

theorem monomialCount_litPoly_le [DecidableEq V] (v : V) (b : Bool) :
    monomialCount (litPoly v b) ≤ 2 := by
  cases b with
  | true =>
    rw [litPoly_true, var]
    exact (monomialCount_monomial_le {v} 1).trans (by norm_num)
  | false =>
    rw [litPoly_false]
    have h1 : monomialCount (1 : MultilinPoly V) ≤ 1 := by
      rw [one_eq_monomial]; exact monomialCount_monomial_le ∅ 1
    exact (monomialCount_sub_le 1 (var v)).trans
      (Nat.add_le_add h1 (monomialCount_monomial_le {v} 1))

/-- The indicator polynomial `δ_{s = β} = ∏_{v ∈ s} δ_{v = β v}` for a variable set `s` and
assignment `β : V → Bool`. -/
noncomputable def indicator [DecidableEq V] (s : Finset V) (β : V → Bool) : MultilinPoly V :=
  ∏ v ∈ s, litPoly v (β v)

/-- The indicator polynomial `δ_{s = β}` indexed by `β : ↥s → Bool`. -/
noncomputable def indicatorOn [DecidableEq V] (s : Finset V) (β : ↥s → Bool) : MultilinPoly V :=
  ∏ v ∈ s.attach, litPoly v.1 (β v)

theorem indicator_eq_indicatorOn [DecidableEq V] (s : Finset V) (β : V → Bool) :
    indicator s β = indicatorOn s (fun v ↦ β v.1) := by
  unfold indicator indicatorOn
  exact (Finset.prod_attach s (fun v ↦ litPoly v (β v))).symm

@[simp] theorem indicator_empty [DecidableEq V] (β : V → Bool) :
    indicator (∅ : Finset V) β = 1 := by
  simp [indicator]

theorem indicator_insert [DecidableEq V] {a : V} {s : Finset V} (ha : a ∉ s) (β : V → Bool) :
    indicator (insert a s) β = litPoly a (β a) * indicator s β :=
  Finset.prod_insert ha

theorem eval_indicator [DecidableEq V] (α : V → Bool) (s : Finset V) (β : V → Bool) :
    eval α (indicator s β) = if ∀ v ∈ s, α v = β v then 1 else 0 := by
  rw [indicator, map_prod]
  simp_rw [eval_litPoly]
  split_ifs with h
  · exact Finset.prod_eq_one fun v hv ↦ by simp [h v hv]
  · push Not at h
    obtain ⟨v, hv, hne⟩ := h
    exact Finset.prod_eq_zero hv (by simp [hne])

theorem eval_indicatorOn [DecidableEq V] (α : V → Bool) (s : Finset V) (β : ↥s → Bool) :
    eval α (indicatorOn s β) = if ∀ v : ↥s, α v.1 = β v then 1 else 0 := by
  rw [indicatorOn, map_prod]
  simp_rw [eval_litPoly]
  split_ifs with h
  · exact Finset.prod_eq_one fun v _ ↦ by simp [h v]
  · push Not at h
    obtain ⟨v, hne⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_attach s v) (by simp [hne])

theorem indicator_sq [DecidableEq V] (s : Finset V) (β : V → Bool) :
    indicator s β ^ 2 = indicator s β := by
  rw [indicator, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun v _ ↦ litPoly_sq v (β v)

theorem indicator_mul_indicator_of_disagree [DecidableEq V] {s t : Finset V} {β γ : V → Bool}
    {v : V} (hvs : v ∈ s) (hvt : v ∈ t) (hne : β v ≠ γ v) :
    indicator s β * indicator t γ = 0 := by
  rw [indicator, indicator, ← Finset.mul_prod_erase s _ hvs, ← Finset.mul_prod_erase t _ hvt]
  have hγ : γ v = !(β v) := by cases h1 : β v <;> cases h2 : γ v <;> simp_all
  rw [hγ]
  calc litPoly v (β v) * (∏ x ∈ s.erase v, litPoly x (β x)) *
          (litPoly v (!(β v)) * ∏ x ∈ t.erase v, litPoly x (γ x))
      = (litPoly v (β v) * litPoly v (!(β v))) *
          ((∏ x ∈ s.erase v, litPoly x (β x)) * ∏ x ∈ t.erase v, litPoly x (γ x)) := by ring
    _ = 0 := by rw [litPoly_mul_neg, zero_mul]

theorem indicator_union_of_agree [DecidableEq V] {s t : Finset V} {β γ : V → Bool}
    (h : ∀ v ∈ s, v ∈ t → β v = γ v) :
    indicator s β * indicator t γ =
      indicator (s ∪ t) (fun v ↦ if v ∈ s then β v else γ v) := by
  induction s using Finset.induction_on with
  | empty => simp [indicator]
  | insert a s ha ih =>
    have hsub : ∀ v ∈ s, v ∈ t → β v = γ v := fun v hv ↦ h v (Finset.mem_insert_of_mem hv)
    have hcongr : indicator (s ∪ t) (fun v ↦ if v ∈ insert a s then β v else γ v) =
        indicator (s ∪ t) (fun v ↦ if v ∈ s then β v else γ v) := by
      unfold indicator
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      by_cases hva : v = a
      · have hvt : v ∈ t := (Finset.mem_union.1 hv).resolve_left (hva ▸ ha)
        simp [hva, ha, h a (Finset.mem_insert_self a s) (hva ▸ hvt)]
      · simp [hva]
    rw [indicator_insert ha, mul_assoc, ih hsub, Finset.insert_union]
    by_cases hat : a ∈ t
    · have hu : a ∈ s ∪ t := Finset.mem_union_right s hat
      rw [Finset.insert_eq_of_mem hu, hcongr]
      unfold indicator
      rw [← Finset.mul_prod_erase (s ∪ t) _ hu]
      dsimp only
      have hval : (if a ∈ s then β a else γ a) = β a := by
        simp [ha, h a (Finset.mem_insert_self a s) hat]
      rw [hval, ← mul_assoc, ← sq, litPoly_sq]
    · have hu : a ∉ s ∪ t := fun h' ↦ (Finset.mem_union.1 h').elim ha hat
      rw [indicator_insert hu, hcongr]
      simp

theorem degree_indicator_le [DecidableEq V] (s : Finset V) (β : V → Bool) :
    degree (indicator s β) ≤ s.card := by
  rw [indicator]
  exact (degree_prod_le s _).trans (by simp [degree_litPoly])

theorem domDegree_indicator_le [DecidableEq V] [DecidableEq D] (dom : V → Option D)
    (s : Finset V) (β : V → Bool) :
    domDegree dom (indicator s β) ≤ (domIndices dom s).card := by
  have hsub : ∀ m ∈ (indicator s β).coeff.support, m.sets ⊆ s := by
    induction s using Finset.induction_on with
    | empty =>
      intro m hm
      rw [indicator_empty, one_eq_monomial] at hm
      have heq : m = ⟨∅⟩ := Finset.mem_singleton.1
        (Finsupp.support_single_subset (a := (⟨∅⟩ : UnionMonoid V)) (b := 1) hm)
      simp [heq]
    | insert a s ha ih =>
      intro m hm
      rw [indicator_insert ha] at hm
      obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := support_mul_subset hm
      have h1 : m₁.sets ⊆ {a} := by
        cases hβ : β a with
        | true =>
          rw [hβ, litPoly_true, var, monomial] at hm₁
          have heq : m₁ = ⟨{a}⟩ := Finset.mem_singleton.1
            (Finsupp.support_single_subset (a := (⟨{a}⟩ : UnionMonoid V)) (b := 1) hm₁)
          simp [heq]
        | false =>
          rw [hβ, litPoly_false, sub_eq_add_neg] at hm₁
          rcases Finset.mem_union.1 (Finsupp.support_add hm₁) with h0 | hv
          · rw [one_eq_monomial, monomial] at h0
            have heq : m₁ = ⟨∅⟩ := Finset.mem_singleton.1
              (Finsupp.support_single_subset (a := (⟨∅⟩ : UnionMonoid V)) (b := 1) h0)
            simp [heq]
          · change m₁ ∈ (-(var a).coeff).support at hv
            rw [Finsupp.support_neg, var, monomial] at hv
            have heq : m₁ = ⟨{a}⟩ := Finset.mem_singleton.1
              (Finsupp.support_single_subset (a := (⟨{a}⟩ : UnionMonoid V)) (b := 1) hv)
            simp [heq]
      rw [UnionMonoid.mul_sets]
      exact Finset.union_subset
        (h1.trans (Finset.singleton_subset_iff.2 (Finset.mem_insert_self a s)))
        ((ih m₂ hm₂).trans (Finset.subset_insert a s))
  rw [domDegree_le_iff]
  intro m hm
  exact Finset.card_le_card (domIndices_subset_of_subset dom (hsub m hm))

theorem monomialCount_indicator_le [DecidableEq V] (s : Finset V) (β : V → Bool) :
    monomialCount (indicator s β) ≤ 2 ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    rw [indicator_empty, Finset.card_empty, pow_zero, one_eq_monomial]
    exact monomialCount_monomial_le ∅ 1
  | insert a s ha ih =>
    rw [indicator_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact (monomialCount_mul_le _ _).trans
      (Nat.mul_le_mul (monomialCount_litPoly_le a (β a)) ih)

theorem one_le_monomialCount_indicator [DecidableEq V] (s : Finset V) (β : V → Bool) :
    1 ≤ monomialCount (indicator s β) := by
  have hne : indicator s β ≠ 0 := by
    intro h
    have := congrArg (eval β) h
    rw [eval_indicator, map_zero] at this
    simp at this
  rw [monomialCount, Finset.one_le_card]
  exact Finsupp.support_nonempty_iff.2 fun h ↦ hne (MonoidAlgebra.ext h)

theorem restrict_indicator [DecidableEq V] (ρ : V → Option Bool) (s : Finset V) (β : V → Bool) :
    restrict ρ (indicator s β) =
      if ∀ v ∈ s, ∀ b, ρ v = some b → b = β v then
        indicator (s.filter fun v ↦ (ρ v).isNone) β
      else 0 := by
  rw [indicator, map_prod]
  split_ifs with hcompat
  · rw [indicator, ← Finset.prod_filter_mul_prod_filter_not s (fun v ↦ (ρ v).isNone = true)]
    have hleft : (∏ v ∈ s.filter (fun v ↦ (ρ v).isNone = true), restrict ρ (litPoly v (β v))) =
        ∏ v ∈ s.filter (fun v ↦ (ρ v).isNone = true), litPoly v (β v) := by
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hn := (Finset.mem_filter.1 hv).2
      cases h : ρ v with
      | none => cases β v <;> simp [litPoly, h]
      | some _ => simp [h] at hn
    have hright : (∏ v ∈ s.filter (fun v ↦ ¬(ρ v).isNone = true),
        restrict ρ (litPoly v (β v))) = 1 := by
      refine Finset.prod_eq_one fun v hv ↦ ?_
      obtain ⟨hvs, hn⟩ := Finset.mem_filter.1 hv
      cases h : ρ v with
      | none => simp [h] at hn
      | some b =>
        have hb := hcompat v hvs b h
        rw [← hb]
        cases b <;> simp [litPoly, h]
    rw [hleft, hright, mul_one]
  · push Not at hcompat
    obtain ⟨v, hvs, b, hρv, hne⟩ := hcompat
    refine Finset.prod_eq_zero hvs ?_
    cases b <;> cases hβ : β v <;> simp_all [litPoly]

/-- Completeness of Boolean indicators: for every finite set of variables `s`,
the indicator polynomials `δ_{s = β}` over all `β : ↥s → Bool` sum syntactically to `1`. -/
theorem sum_indicatorOn_eq_one [DecidableEq V] (s : Finset V) :
    ∑ β : ↥s → Bool, indicatorOn s β = 1 := by
  induction s using Finset.induction_on with
  | empty =>
    simp [indicatorOn]
  | insert a s ha ih =>
    let e : (↥(insert a s) → Bool) ≃ Bool × (↥s → Bool) :=
      { toFun := fun β ↦ (β ⟨a, Finset.mem_insert_self a s⟩,
          fun v ↦ β ⟨v.1, Finset.mem_insert_of_mem v.2⟩)
        invFun := fun p v ↦ if hv : v.1 = a then p.1 else
          p.2 ⟨v.1, (Finset.mem_insert.1 v.2).resolve_left hv⟩
        left_inv := fun β ↦ by
          funext v
          by_cases hv : v.1 = a
          · simp only [hv, ↓reduceDIte]
            congr 1; exact Subtype.ext hv.symm
          · simp only [hv, ↓reduceDIte]
        right_inv := fun ⟨b, γ⟩ ↦ by
          apply Prod.ext
          · simp
          · funext v
            have hne : v.1 ≠ a := fun h ↦ ha (h ▸ v.2)
            simp [hne] }
    rw [Fintype.sum_equiv e _ (fun p ↦ litPoly a p.1 * indicatorOn s p.2)]
    · rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [← Finset.mul_sum, ih, mul_one, add_comm, litPoly_add_neg]
    · intro β
      unfold indicatorOn
      let emb : ↥s ↪ ↥(insert a s) :=
        ⟨fun v ↦ ⟨v.1, Finset.mem_insert_of_mem v.2⟩,
          fun u v h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
      have hat : (insert a s).attach =
          insert ⟨a, Finset.mem_insert_self a s⟩ (s.attach.map emb) := by
        ext ⟨x, hx⟩
        simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_map, emb,
          Subtype.mk.injEq, true_iff]
        rcases Finset.mem_insert.1 hx with rfl | hxs
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨x, hxs⟩, trivial, rfl⟩
      rw [hat, Finset.prod_insert (by
        simp only [Finset.mem_map, Finset.mem_attach, emb, true_and, not_exists]
        intro v hv
        have hveq : v.1 = a := congrArg Subtype.val hv
        exact ha (hveq ▸ v.2)), Finset.prod_map]
      rfl

/-- Expansion of a multilinear polynomial in the indicator basis on a finite variable type. -/
theorem eq_sum_eval_mul_indicator [DecidableEq V] [Fintype V] (p : MultilinPoly V) :
    p = ∑ α : V → Bool, eval α p • indicator Finset.univ α := by
  have h1 : (∑ α : V → Bool, indicator Finset.univ α) = 1 := by
    let e : (V → Bool) ≃ (↥(Finset.univ : Finset V) → Bool) :=
      { toFun := fun α v ↦ α v.1
        invFun := fun β v ↦ β ⟨v, Finset.mem_univ v⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.sum_equiv e _ (fun β ↦ indicatorOn Finset.univ β)
      (fun α ↦ indicator_eq_indicatorOn Finset.univ α)]
    exact sum_indicatorOn_eq_one Finset.univ
  have hmul : ∀ α : V → Bool, p * indicator Finset.univ α =
      eval α p • indicator Finset.univ α := by
    intro α
    conv_lhs => rw [as_sum p]
    conv_rhs => rw [as_sum p]
    rw [Finset.sum_mul, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← mul_one (p.coeff m), ← smul_monomial, ← prod_var, smul_mul_assoc, map_smul, smul_assoc]
    congr 1
    rw [map_prod]
    simp_rw [eval_var]
    have hv : ∀ v : V, var v * indicator Finset.univ α =
        (if α v then (1 : ℝ) else 0) • indicator Finset.univ α := fun v ↦ by
      rw [indicator, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
      cases h : α v with
      | true =>
        simp only [ite_true, one_smul, litPoly_true, ← mul_assoc, var_mul_var]
      | false =>
        simp only [Bool.false_eq_true, ite_false, zero_smul, litPoly_false, ← mul_assoc]
        have : var v * (1 - var v) = 0 := by
          calc var v * (1 - var v) = var v - var v * var v := by ring
            _ = 0 := by rw [var_mul_var, sub_self]
        rw [this, zero_mul]
    clear h1
    induction m.sets using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_assoc, ih, mul_smul_comm, hv a,
        smul_smul, mul_comm]
  calc p = p * 1 := (mul_one p).symm
    _ = p * ∑ α : V → Bool, indicator Finset.univ α := by rw [h1]
    _ = ∑ α : V → Bool, p * indicator Finset.univ α := Finset.mul_sum _ _ _
    _ = ∑ α : V → Bool, eval α p • indicator Finset.univ α :=
        Finset.sum_congr rfl fun α _ ↦ hmul α

/-- Two multilinear polynomials over a finite variable type that agree on all Boolean assignments
are syntactically equal. -/
theorem ext_eval [DecidableEq V] [Finite V] {p q : MultilinPoly V}
    (h : ∀ α : V → Bool, eval α p = eval α q) : p = q := by
  have := Fintype.ofFinite V
  rw [eq_sum_eval_mul_indicator p, eq_sum_eval_mul_indicator q]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [h α]

/-- Uniqueness of multilinear representation: every function
`f : (V → Bool) → ℝ` on a finite variable type has a unique representation as a real multilinear
polynomial. -/
theorem multilinear_representation_unique [DecidableEq V] [Finite V] (f : (V → Bool) → ℝ) :
    ∃! p : MultilinPoly V, ∀ α : V → Bool, eval α p = f α := by
  have := Fintype.ofFinite V
  have heval_sum : ∀ α : V → Bool,
      eval α (∑ β : V → Bool, f β • indicator Finset.univ β) = f α := fun α ↦ by
    rw [map_sum]
    simp_rw [map_smul, eval_indicator, smul_eq_mul]
    refine (Finset.sum_congr rfl fun β _ ↦ ?_).trans (by simp : (∑ β : V → Bool,
      if β = α then f α else 0) = f α)
    by_cases h : β = α
    · subst h; simp
    · have hnot : ¬ ∀ v ∈ (Finset.univ : Finset V), α v = β v := fun hall ↦
        h (funext fun v ↦ (hall v (Finset.mem_univ v)).symm)
      split_ifs; simp_all
  exact ⟨∑ β : V → Bool, f β • indicator Finset.univ β, heval_sum,
    fun p hp ↦ ext_eval fun α ↦ by rw [hp α, heval_sum α]⟩

private theorem exists_relabel_of_support_subset [DecidableEq V] (S : Finset V)
    (p : MultilinPoly V) (hS : ∀ m ∈ p.coeff.support, m.sets ⊆ S) :
    ∃ p' : MultilinPoly ↥S, relabel Subtype.val p' = p := by
  refine ⟨∑ m ∈ p.coeff.support.attach,
      monomial (m.1.sets.attach.map ⟨fun v ↦ ⟨v.1, hS m.1 m.2 v.2⟩,
        fun a b hab ↦ Subtype.ext (by simpa using congrArg Subtype.val hab)⟩) (p.coeff m.1), ?_⟩
  rw [map_sum]
  conv_rhs => rw [as_sum p]
  rw [← Finset.sum_attach p.coeff.support (fun m ↦ monomial m.sets (p.coeff m))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [relabel_monomial]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨y, _, ⟨z, hz, heq⟩, rfl⟩
    have hzx : z = y := congrArg Subtype.val heq
    exact hzx ▸ hz
  · intro hx
    exact ⟨x, hS m.1 m.2 hx, ⟨x, hx, rfl⟩, rfl⟩

/-- Extensionality by Boolean evaluations on an arbitrary (possibly infinite) variable type `V`. -/
theorem ext_eval_of_arbitrary [DecidableEq V] {p q : MultilinPoly V}
    (h : ∀ α : V → Bool, eval α p = eval α q) : p = q := by
  let S : Finset V := p.coeff.support.biUnion UnionMonoid.sets ∪
    q.coeff.support.biUnion UnionMonoid.sets
  obtain ⟨p', hp'⟩ := exists_relabel_of_support_subset S p fun m hm v hv ↦
    Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨m, hm, hv⟩)
  obtain ⟨q', hq'⟩ := exists_relabel_of_support_subset S q fun m hm v hv ↦
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨m, hm, hv⟩)
  rw [← hp', ← hq']
  congr 1
  apply ext_eval
  intro β
  let α : V → Bool := fun v ↦ if hv : v ∈ S then β ⟨v, hv⟩ else false
  have hα : α ∘ Subtype.val = β := funext fun v ↦ by simp [α, v.2]
  have heq := h α
  rw [← hp', ← hq', eval_relabel, eval_relabel, hα] at heq
  exact heq

/-- Syntactic idempotence of Boolean-valued multilinear polynomials: if a multilinear polynomial
`p` evaluates in `{0, 1}` on every Boolean assignment, then `p ^ ℓ = p` syntactically for every
positive integer `ℓ`. -/
theorem pow_eq_self_of_eval_zero_or_one [DecidableEq V] {p : MultilinPoly V}
    (h : ∀ α : V → Bool, eval α p = 0 ∨ eval α p = 1) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    p ^ ℓ = p := by
  apply ext_eval_of_arbitrary
  intro α
  rw [map_pow]
  rcases h α with h0 | h1
  · rw [h0, zero_pow (by omega)]
  · rw [h1, one_pow]

/-! ### Clause encodings -/

/-- The linear clause sum polynomial `S(C) = ∑_{x ∈ C⁺} x + ∑_{¬x ∈ C⁻} (1 - x)` over the distinct
literals of `c`. -/
noncomputable def clauseSumPoly [DecidableEq V] (c : Clause V) : MultilinPoly V :=
  ∑ l ∈ c.toFinset, litPoly l.1 l.2

/-- The clause inequality polynomial `S(C) - 1`, encoding `S(C) ≥ 1`. -/
noncomputable def clauseIneqPoly [DecidableEq V] (c : Clause V) : MultilinPoly V :=
  clauseSumPoly c - 1

theorem multilinHom_clause_toPoly [DecidableEq V] (c : Clause V) :
    multilinHom (c.toIneq.toPoly (R := ℝ)) = clauseIneqPoly c := by
  rw [Clause.toPoly_toIneq, map_sub, map_one, map_sum, clauseIneqPoly, clauseSumPoly]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rcases l with ⟨v, _ | _⟩ <;> simp [litPoly]

theorem eval_clauseSumPoly [DecidableEq V] (α : V → Bool) (c : Clause V) :
    eval α (clauseSumPoly c) =
      ((c.toFinset.filter fun l ↦ α l.1 = l.2).card : ℝ) := by
  rw [clauseSumPoly, map_sum]
  simp_rw [eval_litPoly]
  rw [Finset.sum_boole]

theorem eval_clauseIneqPoly [DecidableEq V] (α : V → Bool) (c : Clause V) :
    eval α (clauseIneqPoly c) =
      ((c.toFinset.filter fun l ↦ α l.1 = l.2).card : ℝ) - 1 := by
  rw [clauseIneqPoly, map_sub, map_one, eval_clauseSumPoly]

theorem eval_clauseIneqPoly_nonneg_iff [DecidableEq V] (α : V → Bool) (c : Clause V) :
    0 ≤ eval α (clauseIneqPoly c) ↔ c.eval α = true := by
  rw [clauseIneqPoly, map_sub, map_one, eval_clauseSumPoly, sub_nonneg, Clause.eval_eq_true_iff]
  have hnat : (1 : ℝ) ≤ ((c.toFinset.filter fun l ↦ α l.1 = l.2).card : ℝ) ↔
      1 ≤ (c.toFinset.filter fun l ↦ α l.1 = l.2).card := by exact_mod_cast Iff.rfl
  rw [hnat, Finset.one_le_card]
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨hlc, hα⟩ := Finset.mem_filter.1 hl
    exact ⟨l, List.mem_toFinset.1 hlc, hα⟩
  · rintro ⟨l, hlc, hα⟩
    exact ⟨l, Finset.mem_filter.2 ⟨List.mem_toFinset.2 hlc, hα⟩⟩

theorem degree_clauseIneqPoly_le [DecidableEq V] (c : Clause V) :
    degree (clauseIneqPoly c) ≤ 1 := by
  refine (degree_sub_le _ _).trans (max_le ?_ (by simp))
  exact degree_sum_le _ _ fun l _ ↦ by rw [degree_litPoly]

theorem domDegree_clauseIneqPoly_le [DecidableEq V] [DecidableEq D] (dom : V → Option D)
    (c : Clause V) : domDegree dom (clauseIneqPoly c) ≤ 1 := by
  refine (domDegree_sub_le dom _ _).trans (max_le ?_ (by simp))
  refine domDegree_sum_le dom _ _ fun l _ ↦ ?_
  cases l.2 with
  | true => exact domDegree_var_le dom l.1
  | false =>
    exact (domDegree_sub_le dom 1 (var l.1)).trans (max_le (by simp) (domDegree_var_le dom l.1))

theorem clauseIneqPoly_congr [DecidableEq V] {c₁ c₂ : Clause V}
    (h : c₁.toFinset = c₂.toFinset) : clauseIneqPoly c₁ = clauseIneqPoly c₂ := by
  simp [clauseIneqPoly, clauseSumPoly, h]

theorem clauseIneqPoly_relabel [DecidableEq V] [DecidableEq W] {f : V → W}
    (hf : Function.Injective f) (c : Clause V) :
    relabel f (clauseIneqPoly c) = clauseIneqPoly (c.relabel f) := by
  rw [clauseIneqPoly, clauseIneqPoly, map_sub, map_one, clauseSumPoly, clauseSumPoly, map_sum]
  congr 1
  have hfin : (c.relabel f).toFinset = c.toFinset.image (Prod.map f id) := by
    ext ⟨w, b⟩
    simp [Clause.relabel]
  rw [hfin, Finset.sum_image]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rcases l with ⟨v, _ | _⟩ <;> simp [litPoly]
  · intro a _ b _ hab
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    exact Prod.ext (hf h1) h2

/-! ### Support, Coefficient, and Linear-Extension Helpers -/

/-- The unique `ℝ`-linear map out of `MultilinPoly V` determined on monomials by `f`. -/
noncomputable def liftLin {M : Type*} [AddCommGroup M] [Module ℝ M] (f : Finset V → M) :
    MultilinPoly V →ₗ[ℝ] M :=
  { toFun := fun p ↦ ∑ m ∈ p.coeff.support, p.coeff m • f m.sets
    map_add' := fun p q ↦ by
      classical
      have hsub : (p + q).coeff.support ⊆ p.coeff.support ∪ q.coeff.support :=
        Finsupp.support_add
      have hsum_eq : ∀ (r : MultilinPoly V) (S : Finset (UnionMonoid V)),
          r.coeff.support ⊆ S →
          ∑ m ∈ r.coeff.support, r.coeff m • f m.sets = ∑ m ∈ S, r.coeff m • f m.sets := by
        intro r S hS
        refine Finset.sum_subset hS fun m _ hm ↦ ?_
        rw [Finsupp.notMem_support_iff.1 hm, zero_smul]
      rw [hsum_eq (p + q) (p.coeff.support ∪ q.coeff.support) hsub,
        hsum_eq p (p.coeff.support ∪ q.coeff.support) Finset.subset_union_left,
        hsum_eq q (p.coeff.support ∪ q.coeff.support) Finset.subset_union_right,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      change (p.coeff m + q.coeff m) • f m.sets = p.coeff m • f m.sets + q.coeff m • f m.sets
      exact add_smul _ _ _
    map_smul' := fun c p ↦ by
      classical
      have hsub : (c • p).coeff.support ⊆ p.coeff.support := Finsupp.support_smul
      have hsum_eq : ∑ m ∈ (c • p).coeff.support, (c • p).coeff m • f m.sets =
          ∑ m ∈ p.coeff.support, (c • p).coeff m • f m.sets := by
        refine Finset.sum_subset hsub fun m _ hm ↦ ?_
        rw [Finsupp.notMem_support_iff.1 hm, zero_smul]
      rw [hsum_eq, RingHom.id_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      change (c * p.coeff m) • f m.sets = c • (p.coeff m • f m.sets)
      exact mul_smul c (p.coeff m) (f m.sets) }

theorem liftLin_monomial {M : Type*} [AddCommGroup M] [Module ℝ M] (f : Finset V → M)
    (s : Finset V) (c : ℝ) :
    liftLin f (monomial s c) = c • f s := by
  classical
  change ∑ m ∈ (Finsupp.single (⟨s⟩ : UnionMonoid V) c).support,
      (Finsupp.single (⟨s⟩ : UnionMonoid V) c) m • f m.sets = c • f s
  by_cases hc : c = 0
  · subst hc; simp
  · simp [Finsupp.support_single, hc]

theorem var_eq_monomial (v : V) : var v = monomial {v} 1 := by rw [var]

theorem const_eq_monomial (c : ℝ) : const (V := V) c = monomial ∅ c := by rw [const]

theorem coeff_monomial [DecidableEq V] (s t : Finset V) (c : ℝ) :
    (monomial s c).coeff ⟨t⟩ = if s = t then c else 0 := by
  change Finsupp.single (⟨s⟩ : UnionMonoid V) c ⟨t⟩ = if s = t then c else 0
  by_cases h : s = t
  · subst h; simp
  · have hne : (⟨t⟩ : UnionMonoid V) ≠ ⟨s⟩ := fun heq ↦ h (congrArg UnionMonoid.sets heq).symm
    simp [h, Finsupp.single_eq_of_ne hne]

theorem coeff_add (p q : MultilinPoly V) (m : UnionMonoid V) :
    (p + q).coeff m = p.coeff m + q.coeff m := by
  rfl

theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → MultilinPoly V) (m : UnionMonoid V) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

theorem le_degree_of_mem_support {p : MultilinPoly V} {m : UnionMonoid V}
    (hm : m ∈ p.coeff.support) : m.sets.card ≤ degree p :=
  Finset.le_sup (f := fun m : UnionMonoid V ↦ m.sets.card) hm

theorem support_nonempty_of_ne_zero {p : MultilinPoly V} (hp : p ≠ 0) :
    p.coeff.support.Nonempty := by
  rw [Finsupp.support_nonempty_iff]
  intro h0
  apply hp
  exact MonoidAlgebra.ext (Finsupp.ext fun m ↦ by change p.coeff m = 0; rw [h0]; rfl)

theorem support_litPoly_subset [DecidableEq V] (v : V) (b : Bool) :
    ∀ m ∈ (litPoly v b).coeff.support, m.sets ⊆ {v} := by
  intro m hm
  cases b with
  | true =>
    rw [litPoly_true, var_eq_monomial] at hm
    have heq : m = ⟨{v}⟩ :=
      Finset.mem_singleton.1 (Finsupp.support_single_subset hm)
    simp [heq]
  | false =>
    rw [litPoly_false, one_eq_monomial, var_eq_monomial] at hm
    rcases Finset.mem_union.1 (Finsupp.support_sub hm) with h1 | h2
    · have heq : m = ⟨∅⟩ := Finset.mem_singleton.1 (Finsupp.support_single_subset h1)
      simp [heq]
    · have heq : m = ⟨{v}⟩ := Finset.mem_singleton.1 (Finsupp.support_single_subset h2)
      simp [heq]

theorem support_mul_sets_subset [DecidableEq V] {p q : MultilinPoly V} {S T : Finset V}
    (hp : ∀ m ∈ p.coeff.support, m.sets ⊆ S) (hq : ∀ m ∈ q.coeff.support, m.sets ⊆ T) :
    ∀ m ∈ (p * q).coeff.support, m.sets ⊆ S ∪ T := by
  intro m hm
  rw [as_sum p, as_sum q, Finset.sum_mul] at hm
  obtain ⟨m₁, hm₁, hm'⟩ := support_sum_subset _ _ hm
  rw [Finset.mul_sum] at hm'
  obtain ⟨m₂, hm₂, hm''⟩ := support_sum_subset _ _ hm'
  rw [monomial_mul_monomial] at hm''
  have heq : m = ⟨m₁.sets ∪ m₂.sets⟩ :=
    Finset.mem_singleton.1 (Finsupp.support_single_subset hm'')
  rw [heq]
  exact Finset.union_subset_union (hp m₁ hm₁) (hq m₂ hm₂)

theorem support_restrict_subset [DecidableEq V] (ρ : V → Option Bool) (p : MultilinPoly V) :
    ∀ m ∈ (restrict ρ p).coeff.support, ∀ v ∈ m.sets, ρ v = none := by
  intro m hm
  rw [as_sum p, map_sum] at hm
  obtain ⟨m', _, hm'⟩ := support_sum_subset _ _ hm
  rw [restrict_monomial] at hm'
  split_ifs at hm'
  · simp at hm'
  · have heq : m = ⟨m'.sets.filter fun v ↦ (ρ v).isNone⟩ :=
      Finset.mem_singleton.1 (Finsupp.support_single_subset hm')
    rw [heq]
    intro v hv
    exact Option.isNone_iff_eq_none.1 (Finset.mem_filter.1 hv).2

theorem mem_domIndices [DecidableEq D] (dom : V → Option D) (s : Finset V) (d : D) :
    d ∈ domIndices dom s ↔ ∃ v ∈ s, dom v = some d := by
  simp [domIndices]

theorem domIndices_singleton [DecidableEq D] (dom : V → Option D) (v : V) :
    domIndices dom {v} = (dom v).toFinset := by
  simp [domIndices]

theorem le_domDegree_of_mem_support [DecidableEq D] (dom : V → Option D) {p : MultilinPoly V}
    {m : UnionMonoid V} (hm : m ∈ p.coeff.support) :
    (domIndices dom m.sets).card ≤ domDegree dom p :=
  Finset.le_sup (f := fun m : UnionMonoid V ↦ (domIndices dom m.sets).card) hm

theorem eq_of_mem_support_monomial {s : Finset V} {c : ℝ} {m : UnionMonoid V}
    (hm : m ∈ (monomial s c).coeff.support) : m = ⟨s⟩ :=
  Finset.mem_singleton.1 (Finsupp.support_single_subset (a := (⟨s⟩ : UnionMonoid V)) (b := c) hm)

theorem support_sum_exists {ι : Type*} (s : Finset ι) (f : ι → MultilinPoly V)
    {m : UnionMonoid V} (hm : m ∈ (∑ i ∈ s, f i).coeff.support) :
    ∃ i ∈ s, m ∈ (f i).coeff.support :=
  support_sum_subset s f hm

theorem support_mul_exists [DecidableEq V] {p q : MultilinPoly V} {m : UnionMonoid V}
    (hm : m ∈ (p * q).coeff.support) :
    ∃ m₁ ∈ p.coeff.support, ∃ m₂ ∈ q.coeff.support, m.sets = m₁.sets ∪ m₂.sets := by
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := support_mul_subset hm
  exact ⟨m₁, hm₁, m₂, hm₂, rfl⟩

theorem indicator_singleton [DecidableEq V] (v : V) (β : V → Bool) :
    indicator {v} β = litPoly v (β v) := by
  simp [indicator]

theorem indicator_true [DecidableEq V] (s : Finset V) :
    indicator s (fun _ ↦ true) = monomial s 1 := by
  simp [indicator, prod_var]

theorem support_indicator_subset [DecidableEq V] (s : Finset V) (β : V → Bool) :
    ∀ m ∈ (indicator s β).coeff.support, m.sets ⊆ s := by
  induction s using Finset.induction_on with
  | empty =>
    intro m hm
    rw [indicator_empty, one_eq_monomial] at hm
    simp [eq_of_mem_support_monomial hm]
  | insert a s ha ih =>
    intro m hm
    rw [indicator_insert ha] at hm
    simpa [Finset.singleton_union] using
      support_mul_sets_subset (support_litPoly_subset a (β a)) ih m hm

theorem clauseIneqPoly_eq [DecidableEq V] (c : Clause V) :
    clauseIneqPoly c = (∑ l ∈ c.toFinset, litPoly l.1 l.2) - 1 := by
  unfold clauseIneqPoly clauseSumPoly; rfl

end MultilinPoly

end CslibFrontier.Logics.Propositional.Algebraic
