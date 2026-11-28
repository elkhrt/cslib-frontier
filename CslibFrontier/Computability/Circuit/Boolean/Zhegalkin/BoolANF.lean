module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.BooleanQuotient
public import CslibFrontier.Foundations.BooleanAnalysis.SubsetZeta
public import CslibFrontier.Foundations.Data.BitString.ZModSpace
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Boolean Algebraic Normal Form (ANF) Algebra

This module formalizes the canonical Boolean ANF algebra `BoolANF ι` over `𝔽₂ = ZMod 2`,
its evaluation algebra isomorphism `evalAlgEquiv` to `(ι → Bool) → ZMod 2`, its algebra
isomorphism `quotientAlgEquiv` with
`MvPolynomial ι (ZMod 2) ⧸ Cslib.BitString.boolIdeal ι (ZMod 2)`, degree filtration
`degLe` / `homogSpace` / `homogPart` / `highPart`, linear/affine spaces `linSpace` / `affSpace`,
and linear coordinate automorphisms `linAut`.


## Main definitions

* `CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.BoolANF`: canonical squarefree
  polynomials over `ZMod 2`.
* `CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.BoolANF.evalAlgEquiv`: algebra
  isomorphism to `(ι → Bool) → ZMod 2`.
* `CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.BoolANF.quotientAlgEquiv`: algebra
  isomorphism from the Boolean
  polynomial quotient ring `MvPolynomial ι (ZMod 2) ⧸ boolIdeal ι (ZMod 2)`.
* `CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.BoolANF.homogPart`, `highPart`,
  `quadPart`, `degLe`, `homogSpace`,
  `linSpace`, `affSpace`: degree filtration and homogeneous projections.
* `CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.BoolANF.linAut`: ring automorphism
  induced by an invertible linear
  change of variables.
-/

public section

namespace CslibFrontier.Computability.Circuit.Boolean.Zhegalkin

open Finset Cslib.BitString

/-- Canonical Boolean Algebraic Normal Form (ANF) over `𝔽₂ = ZMod 2`: a map assigning a
`ZMod 2` coefficient to each squarefree monomial `S : Finset ι`. -/
@[ext]
structure BoolANF (ι : Type*) where
  /-- Coefficient of the squarefree monomial indexed by `S`. -/
  coeff : Finset ι → ZMod 2

namespace BoolANF

section Additive

variable {ι : Type*}

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

private theorem zmod2_neg_eq (a : ZMod 2) : -a = a := by
  revert a; decide

private theorem zmod2_mul_self (a : ZMod 2) : a * a = a := by
  revert a; decide

private theorem zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  revert a ha; decide

instance : Zero (BoolANF ι) := ⟨⟨0⟩⟩
instance : Add (BoolANF ι) := ⟨fun f g ↦ ⟨f.coeff + g.coeff⟩⟩
instance : Neg (BoolANF ι) := ⟨fun f ↦ ⟨-f.coeff⟩⟩
instance : Sub (BoolANF ι) := ⟨fun f g ↦ ⟨f.coeff - g.coeff⟩⟩
instance : SMul (ZMod 2) (BoolANF ι) := ⟨fun c f ↦ ⟨fun S ↦ c * f.coeff S⟩⟩

instance [Fintype ι] : DecidableEq (BoolANF ι) :=
  fun f g ↦ decidable_of_iff (f.coeff = g.coeff) BoolANF.ext_iff.symm

@[simp] theorem zero_coeff (S : Finset ι) : (0 : BoolANF ι).coeff S = 0 := rfl
@[simp] theorem add_coeff (f g : BoolANF ι) (S : Finset ι) :
    (f + g).coeff S = f.coeff S + g.coeff S := rfl
@[simp] theorem neg_coeff (f : BoolANF ι) (S : Finset ι) : (-f).coeff S = -f.coeff S := rfl
@[simp] theorem sub_coeff (f g : BoolANF ι) (S : Finset ι) :
    (f - g).coeff S = f.coeff S - g.coeff S := rfl
@[simp] theorem smul_coeff (c : ZMod 2) (f : BoolANF ι) (S : Finset ι) :
    (c • f).coeff S = c * f.coeff S := rfl

instance : AddCommGroup (BoolANF ι) where
  add_assoc a b c := by ext S; exact add_assoc _ _ _
  zero_add a := by ext S; exact zero_add _
  add_zero a := by ext S; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg a b := by ext S; exact sub_eq_add_neg _ _
  neg_add_cancel a := by ext S; exact neg_add_cancel _
  add_comm a b := by ext S; exact add_comm _ _

instance : Module (ZMod 2) (BoolANF ι) where
  one_smul a := by ext S; exact one_mul _
  mul_smul c d a := by ext S; exact mul_assoc _ _ _
  smul_zero c := by ext S; exact mul_zero _
  smul_add c a b := by ext S; exact mul_add _ _ _
  add_smul c d a := by ext S; exact add_mul _ _ _
  zero_smul a := by ext S; exact zero_mul _

/-- Every element of `BoolANF ι` satisfies `f + f = 0`. -/
@[simp] theorem add_self (f : BoolANF ι) : f + f = 0 := by
  ext S; exact zmod2_add_self _

/-- Negation is the identity in `BoolANF ι`. -/
@[simp] theorem neg_eq_self (f : BoolANF ι) : -f = f := by
  ext S; exact zmod2_neg_eq _

/-- Subtraction coincides with addition in `BoolANF ι`. -/
@[simp] theorem sub_eq_add (f g : BoolANF ι) : f - g = f + g := by
  rw [sub_eq_add_neg, neg_eq_self]

/-- Coefficient extraction is additive over finite sums. -/
@[simp] theorem sum_coeff {α : Type*} (s : Finset α) (f : α → BoolANF ι) (S : Finset ι) :
    (∑ a ∈ s, f a).coeff S = ∑ a ∈ s, (f a).coeff S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Linear equivalence identifying `BoolANF ι` with `Finset ι → ZMod 2`. -/
def coeffEquiv (ι : Type*) : BoolANF ι ≃ₗ[ZMod 2] (Finset ι → ZMod 2) where
  toFun := BoolANF.coeff
  invFun := BoolANF.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance [Finite ι] : Finite (BoolANF ι) :=
  Finite.of_equiv (Finset ι → ZMod 2) (coeffEquiv ι).symm.toEquiv

instance [DecidableEq ι] [Fintype ι] : Fintype (BoolANF ι) :=
  Fintype.ofEquiv (Finset ι → ZMod 2) (coeffEquiv ι).symm.toEquiv

/-- The single squarefree monomial `∏_{i ∈ S} x_i`. -/
def monomial [DecidableEq ι] (S : Finset ι) : BoolANF ι :=
  ⟨fun T ↦ if T = S then 1 else 0⟩

@[simp] theorem monomial_coeff [DecidableEq ι] (S T : Finset ι) :
    (monomial S).coeff T = if T = S then 1 else 0 := by
  rfl

/-- The coordinate variable `x_i`. -/
def var [DecidableEq ι] (i : ι) : BoolANF ι := monomial {i}

/-- `var i` is the singleton monomial `monomial {i}`. -/
theorem var_eq_monomial [DecidableEq ι] (i : ι) : var i = monomial {i} := by
  rfl

@[simp] theorem var_coeff [DecidableEq ι] (i : ι) (S : Finset ι) :
    (var i).coeff S = if S = {i} then 1 else 0 := by
  rfl

/-- Every ANF is the sum of its monomial terms. -/
theorem eq_sum_monomial [Fintype ι] [DecidableEq ι] (f : BoolANF ι) :
    f = ∑ S : Finset ι, f.coeff S • monomial S := by
  ext T
  simp [sum_coeff, monomial_coeff]

/-- The linear form `∑ i, v i • var i` associated to a coefficient vector `v : ι → ZMod 2`. -/
noncomputable def linForm (v : ι → ZMod 2) : BoolANF ι :=
  ⟨fun S ↦ if h : S.card = 1 then v (Finset.card_eq_one.mp h).choose else 0⟩

/-- Coefficient of `linForm v` on a singleton `{i}` equals `v i`. -/
theorem linForm_coeff_singleton (v : ι → ZMod 2) (i : ι) :
    (linForm v).coeff {i} = v i := by
  have h1 : ({i} : Finset ι).card = 1 := Finset.card_singleton i
  change (if h : ({i} : Finset ι).card = 1 then v (Finset.card_eq_one.mp h).choose else 0) = v i
  simp only [h1, ↓reduceDIte]
  have hspec := (Finset.card_eq_one.mp h1).choose_spec
  have heq : (Finset.card_eq_one.mp h1).choose = i := by
    have hmem : i ∈ ({(Finset.card_eq_one.mp h1).choose} : Finset ι) := by
      rw [← hspec]
      exact Finset.mem_singleton_self i
    exact (Finset.mem_singleton.mp hmem).symm
  rw [heq]

/-- `linForm v` vanishes on all monomials of cardinality `≠ 1`. -/
theorem linForm_coeff_of_card_ne_one (v : ι → ZMod 2) {S : Finset ι}
    (hS : S.card ≠ 1) : (linForm v).coeff S = 0 := by
  change (if h : S.card = 1 then v (Finset.card_eq_one.mp h).choose else 0) = 0
  simp [hS]

@[simp] theorem linForm_zero : linForm (0 : ι → ZMod 2) = 0 := by
  ext S
  by_cases h : S.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
    simp [linForm_coeff_singleton]
  · simp [linForm_coeff_of_card_ne_one _ h]

@[simp] theorem linForm_add (u v : ι → ZMod 2) :
    linForm (u + v) = linForm u + linForm v := by
  ext S
  by_cases h : S.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
    simp [linForm_coeff_singleton]
  · simp [linForm_coeff_of_card_ne_one _ h]

@[simp] theorem linForm_smul (c : ZMod 2) (v : ι → ZMod 2) :
    linForm (c • v) = c • linForm v := by
  ext S
  by_cases h : S.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
    simp [linForm_coeff_singleton]
  · simp [linForm_coeff_of_card_ne_one _ h]

/-- `linForm` bundled as a `ZMod 2`-linear map. -/
noncomputable def linFormLin : (ι → ZMod 2) →ₗ[ZMod 2] BoolANF ι where
  toFun := linForm
  map_add' := linForm_add
  map_smul' := linForm_smul

/-- Expansion of `linForm v` as `∑ i, v i • var i`. -/
theorem linForm_eq_sum_var [Fintype ι] [DecidableEq ι] (v : ι → ZMod 2) :
    linForm v = ∑ i : ι, v i • var i := by
  ext S
  rw [sum_coeff]
  by_cases h : S.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
    rw [linForm_coeff_singleton]
    simp [var_coeff]
  · rw [linForm_coeff_of_card_ne_one _ h]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hne : S ≠ {i} := fun heq ↦ h (by rw [heq, Finset.card_singleton])
    simp [var_coeff, hne]

/-- `linForm` is injective. -/
theorem linForm_injective : Function.Injective (linForm (ι := ι)) := by
  intro u v huv
  funext i
  have h := congr_arg (fun f : BoolANF ι ↦ f.coeff {i}) huv
  simpa [linForm_coeff_singleton] using h

/-- Linear coordinate vector of an ANF. -/
def linVec (f : BoolANF ι) : ι → ZMod 2 := fun i ↦ f.coeff {i}

@[simp] theorem linVec_apply (f : BoolANF ι) (i : ι) : linVec f i = f.coeff {i} := by
  rfl

@[simp] theorem linVec_linForm (v : ι → ZMod 2) : linVec (linForm v) = v := by
  funext i
  exact linForm_coeff_singleton v i

end Additive

section MultiplicationAndEval

variable {ι : Type*}

instance [DecidableEq ι] : One (BoolANF ι) := ⟨monomial ∅⟩

/-- Boolean ANF multiplication defined by set-union convolution over squarefree monomials. -/
instance [DecidableEq ι] : Mul (BoolANF ι) :=
  ⟨fun f g ↦ ⟨fun S ↦
    ∑ T ∈ S.powerset, f.coeff T * ∑ W ∈ T.powerset, g.coeff ((S \ T) ∪ W)⟩⟩

@[simp] theorem one_coeff [DecidableEq ι] (S : Finset ι) :
    (1 : BoolANF ι).coeff S = if S = ∅ then 1 else 0 := by
  rfl

/-- Explicit coefficient formula for the Boolean ANF product `f * g`. -/
theorem mul_coeff [DecidableEq ι] (f g : BoolANF ι) (S : Finset ι) :
    (f * g).coeff S =
      ∑ T ∈ S.powerset, f.coeff T * ∑ W ∈ T.powerset, g.coeff ((S \ T) ∪ W) := by
  rfl

/-- The support of a Boolean input vector `x : ι → Bool` as a `Finset ι`. -/
def bitSupport [Fintype ι] (x : ι → Bool) : Finset ι :=
  Finset.univ.filter (fun i ↦ x i = true)

/-- Bijection between `ι → Bool` and `Finset ι` given by `bitSupport`. -/
def bitSupportEquiv [Fintype ι] [DecidableEq ι] : (ι → Bool) ≃ Finset ι where
  toFun := bitSupport
  invFun S i := decide (i ∈ S)
  left_inv x := by
    funext i
    simp [bitSupport]
  right_inv S := by
    ext i
    simp [bitSupport]

/-- Membership in `bitSupport x` holds iff `x i = true`. -/
@[simp] theorem mem_bitSupport_iff [Fintype ι] (x : ι → Bool) (i : ι) :
    i ∈ bitSupport x ↔ x i = true := by
  simp [bitSupport]

/-- `bitSupport` cancels `bitSupportEquiv.symm`. -/
@[simp] theorem bitSupport_bitSupportEquiv_symm [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    bitSupport (bitSupportEquiv.symm S) = S :=
  bitSupportEquiv.right_inv S

/-- Simultaneous evaluation of a Boolean ANF at a Boolean point `x : ι → Bool` in `ZMod 2`. -/
def eval [Fintype ι] (f : BoolANF ι) (x : ι → Bool) : ZMod 2 :=
  subsetZeta f.coeff (bitSupport x)

/-- Evaluation formula as the sum of coefficients over subsets of `bitSupport x`. -/
theorem eval_eq_sum [Fintype ι] (f : BoolANF ι) (x : ι → Bool) :
    eval f x = ∑ S ∈ (bitSupport x).powerset, f.coeff S := by
  rfl

@[simp] theorem eval_zero [Fintype ι] (x : ι → Bool) : eval (0 : BoolANF ι) x = 0 := by
  simp [eval_eq_sum]

@[simp] theorem eval_one [Fintype ι] [DecidableEq ι] (x : ι → Bool) :
    eval (1 : BoolANF ι) x = 1 := by
  rw [eval_eq_sum]
  simp [one_coeff]

@[simp] theorem eval_add [Fintype ι] (f g : BoolANF ι) (x : ι → Bool) :
    eval (f + g) x = eval f x + eval g x := by
  simp [eval_eq_sum, Finset.sum_add_distrib]

@[simp] theorem eval_smul [Fintype ι] (c : ZMod 2) (f : BoolANF ι) (x : ι → Bool) :
    eval (c • f) x = c * eval f x := by
  simp [eval_eq_sum, Finset.mul_sum]

@[simp] theorem eval_monomial [Fintype ι] [DecidableEq ι] (S : Finset ι) (x : ι → Bool) :
    eval (monomial S) x = if S ⊆ bitSupport x then 1 else 0 := by
  rw [eval_eq_sum]
  by_cases h : S ⊆ bitSupport x
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_single S]
    · simp [monomial_coeff]
    · intro T _ hTS
      simp [monomial_coeff, hTS]
    · intro hnot
      exact absurd (Finset.mem_powerset.mpr h) hnot
  · simp only [h, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro T hT
    have hne : T ≠ S := fun heq ↦ h (heq ▸ Finset.mem_powerset.mp hT)
    simp [monomial_coeff, hne]

@[simp] theorem eval_var [Fintype ι] [DecidableEq ι] (i : ι) (x : ι → Bool) :
    eval (var i) x = bitEquiv.symm (x i) := by
  rw [var, eval_monomial]
  cases hxi : x i
  · have hnot : ¬ ({i} ⊆ bitSupport x) := by
      simp [bitSupport, hxi]
    simp only [hnot, ↓reduceIte]
    rfl
  · have hsub : {i} ⊆ bitSupport x := by
      simp [bitSupport, hxi]
    simp only [hsub, ↓reduceIte]
    rfl

private theorem union_sum_eq_mul_coeff [DecidableEq ι] (f g : BoolANF ι) (S : Finset ι) :
    ∑ p ∈ (S.powerset ×ˢ S.powerset).filter (fun p ↦ p.1 ∪ p.2 = S),
      f.coeff p.1 * g.coeff p.2 = (f * g).coeff S := by
  rw [mul_coeff]
  have hbij :
      ∑ T ∈ S.powerset, f.coeff T * ∑ W ∈ T.powerset, g.coeff ((S \ T) ∪ W) =
      ∑ q ∈ S.powerset.sigma Finset.powerset, f.coeff q.1 * g.coeff ((S \ q.1) ∪ q.2) := by
    rw [← Finset.sum_sigma' (f := fun T W ↦ f.coeff T * g.coeff ((S \ T) ∪ W))]
    refine Finset.sum_congr rfl fun T _ ↦ Finset.mul_sum _ _ _
  rw [hbij]
  refine Finset.sum_nbij' (fun p ↦ (⟨p.1, p.2 ∩ p.1⟩ : (T : Finset ι) × Finset ι))
    (fun q ↦ (q.1, (S \ q.1) ∪ q.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
    rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset]
    exact ⟨hp.1.1, Finset.inter_subset_right⟩
  · intro q hq
    rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset] at hq
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
    refine ⟨⟨hq.1, Finset.union_subset Finset.sdiff_subset (hq.2.trans hq.1)⟩, ?_⟩
    ext a
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (ha | ⟨haS, _⟩ | haW)
      · exact hq.1 ha
      · exact haS
      · exact hq.1 (hq.2 haW)
    · intro haS
      by_cases ha : a ∈ q.1
      · exact Or.inl ha
      · exact Or.inr (Or.inl ⟨haS, ha⟩)
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    ext a
    · rfl
    · simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      constructor
      · rintro (⟨haS, ha1⟩ | ⟨ha2, _⟩)
        · rw [← hp.2] at haS
          exact (Finset.mem_union.mp haS).resolve_left ha1
        · exact ha2
      · intro ha2
        by_cases ha1 : a ∈ p.1
        · exact Or.inr ⟨ha2, ha1⟩
        · exact Or.inl ⟨hp.2 ▸ Finset.mem_union_right _ ha2, ha1⟩
  · intro q hq
    rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset] at hq
    refine Sigma.ext rfl (heq_of_eq ?_)
    ext a
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨_, hnot⟩ | haW, ha1⟩
      · exact absurd ha1 hnot
      · exact haW
    · intro haW
      exact ⟨Or.inr haW, hq.2 haW⟩
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    have hEq : (S \ p.1) ∪ (p.2 ∩ p.1) = p.2 := by
      ext a
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      constructor
      · rintro (⟨haS, ha1⟩ | ⟨ha2, _⟩)
        · rw [← hp.2] at haS
          exact (Finset.mem_union.mp haS).resolve_left ha1
        · exact ha2
      · intro ha2
        by_cases ha1 : a ∈ p.1
        · exact Or.inr ⟨ha2, ha1⟩
        · exact Or.inl ⟨hp.2 ▸ Finset.mem_union_right _ ha2, ha1⟩
    simp [hEq]

/-- Evaluation is multiplicative with respect to Boolean ANF union multiplication. -/
@[simp] theorem eval_mul [Fintype ι] [DecidableEq ι] (f g : BoolANF ι) (x : ι → Bool) :
    eval (f * g) x = eval f x * eval g x := by
  rw [eval_eq_sum, eval_eq_sum, eval_eq_sum, Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Finset ι × Finset ι ↦ p.1 ∪ p.2)
    (t := (bitSupport x).powerset)]
  · refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [← union_sum_eq_mul_coeff]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨_, _⟩, hU⟩
      exact ⟨⟨hU ▸ Finset.subset_union_left, hU ▸ Finset.subset_union_right⟩, hU⟩
    · rintro ⟨⟨h1, h2⟩, hU⟩
      have hSx := Finset.mem_powerset.mp hS
      exact ⟨⟨h1.trans hSx, h2.trans hSx⟩, hU⟩
  · intro p hp
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
    exact Finset.mem_powerset.mpr (Finset.union_subset hp.1 hp.2)

/-- Evaluation `eval` is injective on `BoolANF ι` (via Möbius inversion). -/
theorem eval_injective [Fintype ι] :
    Function.Injective (eval (ι := ι)) := by
  classical
  intro f g hfg
  have hzeta : subsetZeta f.coeff = subsetZeta g.coeff := by
    funext S
    have hx := congr_fun hfg (bitSupportEquiv.symm S)
    have hsupp : bitSupport (bitSupportEquiv.symm S) = S := bitSupportEquiv.right_inv S
    simpa [eval, hsupp] using hx
  have hcoeff : f.coeff = g.coeff := by
    calc f.coeff = subsetMobius (subsetZeta f.coeff) := (subsetMobius_subsetZeta f.coeff).symm
      _ = subsetMobius (subsetZeta g.coeff) := by rw [hzeta]
      _ = g.coeff := subsetMobius_subsetZeta g.coeff
  exact BoolANF.ext hcoeff

/-- Evaluation `eval` is surjective onto `(ι → Bool) → ZMod 2` (via Möbius inversion). -/
theorem eval_surjective [Fintype ι] :
    Function.Surjective (eval (ι := ι)) := by
  classical
  intro F
  refine ⟨⟨subsetMobius (fun S ↦ F (bitSupportEquiv.symm S))⟩, ?_⟩
  funext x
  change subsetZeta (subsetMobius (fun S ↦ F (bitSupportEquiv.symm S))) (bitSupport x) = F x
  rw [subsetZeta_subsetMobius]
  exact congr_arg F (bitSupportEquiv.left_inv x)

instance [Fintype ι] [DecidableEq ι] : CommRing (BoolANF ι) where
  mul_assoc a b c := eval_injective (by funext x; simp [mul_assoc])
  one_mul a := eval_injective (by funext x; simp)
  mul_one a := eval_injective (by funext x; simp)
  left_distrib a b c := eval_injective (by funext x; simp [left_distrib])
  right_distrib a b c := eval_injective (by funext x; simp [right_distrib])
  zero_mul a := eval_injective (by funext x; simp)
  mul_zero a := eval_injective (by funext x; simp)
  mul_comm a b := eval_injective (by funext x; simp [mul_comm])

instance [Fintype ι] [DecidableEq ι] : Algebra (ZMod 2) (BoolANF ι) :=
  Algebra.ofModule (fun c f g ↦ eval_injective (by funext x; simp [mul_assoc]))
    (fun c f g ↦ eval_injective (by funext x; simp [mul_left_comm]))

/-- Boolean idempotence: `f * f = f` for every `f : BoolANF ι`. -/
@[simp] theorem mul_self [Finite ι] [DecidableEq ι] (f : BoolANF ι) : f * f = f := by
  let _ : Fintype ι := Fintype.ofFinite ι
  apply eval_injective
  funext x
  rw [eval_mul]
  exact zmod2_mul_self _

/-- Product of two squarefree monomials is the monomial of their union. -/
@[simp] theorem monomial_mul_monomial [Finite ι] [DecidableEq ι] (S T : Finset ι) :
    monomial S * monomial T = monomial (S ∪ T) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  apply eval_injective
  funext x
  simp only [eval_mul, eval_monomial, Finset.union_subset_iff]
  by_cases hS : S ⊆ bitSupport x <;> by_cases hT : T ⊆ bitSupport x <;> simp [hS, hT]

/-- The empty monomial equals `1`. -/
@[simp] theorem monomial_empty [DecidableEq ι] : monomial (∅ : Finset ι) = 1 := by
  rfl

/-- A pair monomial `monomial {i, j}` equals `var i * var j`. -/
theorem monomial_pair_eq_var_mul_var [Finite ι] [DecidableEq ι] (i j : ι) :
    monomial ({i, j} : Finset ι) = var i * var j := by
  rw [var_eq_monomial, var_eq_monomial, monomial_mul_monomial]
  rfl

/-- `BoolANF ι` is isomorphic as a `ZMod 2`-algebra to all `ZMod 2`-valued Boolean functions. -/
noncomputable def evalAlgEquiv [Fintype ι] [DecidableEq ι] :
    BoolANF ι ≃ₐ[ZMod 2] ((ι → Bool) → ZMod 2) :=
  AlgEquiv.ofBijective
    { toFun := eval
      map_one' := by funext x; simp
      map_mul' := fun f g ↦ by funext x; simp
      map_zero' := by funext x; simp
      map_add' := fun f g ↦ by funext x; simp
      commutes' := fun c ↦ by
        funext x
        change eval (c • (1 : BoolANF ι)) x = c
        simp }
    ⟨eval_injective, eval_surjective⟩

@[simp] theorem evalAlgEquiv_apply [Fintype ι] [DecidableEq ι] (f : BoolANF ι) (x : ι → Bool) :
    evalAlgEquiv f x = eval f x := by
  rfl

/-- Canonical `ZMod 2`-algebra isomorphism identifying the Boolean quotient ring
`MvPolynomial ι (ZMod 2) ⧸ Cslib.BitString.boolIdeal ι (ZMod 2)` with `BoolANF ι`. -/
noncomputable def quotientAlgEquiv [Fintype ι] [DecidableEq ι] :
    (MvPolynomial ι (ZMod 2) ⧸ boolIdeal ι (ZMod 2)) ≃ₐ[ZMod 2] BoolANF ι :=
  (boolQuotientAlgEquiv ι (ZMod 2)).trans evalAlgEquiv.symm

/-- Boolean-valued evaluation of an ANF, obtained via `bitEquiv : ZMod 2 ≃+* Bool`. -/
def evalBool [Fintype ι] (f : BoolANF ι) (x : ι → Bool) : Bool :=
  bitEquiv (eval f x)

/-- Bijection between `BoolANF ι` and `Bool`-valued Boolean functions `(ι → Bool) → Bool`. -/
noncomputable def evalBoolEquiv [Fintype ι] [DecidableEq ι] :
    BoolANF ι ≃ ((ι → Bool) → Bool) :=
  evalAlgEquiv.toEquiv.trans (Equiv.arrowCongr (Equiv.refl _) bitEquiv.toEquiv)

@[simp] theorem evalBoolEquiv_apply [Fintype ι] [DecidableEq ι] (f : BoolANF ι) (x : ι → Bool) :
    evalBoolEquiv f x = evalBool f x := by
  rfl

@[simp] theorem evalBool_zero [Fintype ι] (x : ι → Bool) :
    evalBool (0 : BoolANF ι) x = false := by
  simp only [evalBool, eval_zero, map_zero]
  rfl

@[simp] theorem evalBool_one [Fintype ι] [DecidableEq ι] (x : ι → Bool) :
    evalBool (1 : BoolANF ι) x = true := by
  simp only [evalBool, eval_one, map_one]
  rfl

@[simp] theorem evalBool_add [Fintype ι] (f g : BoolANF ι) (x : ι → Bool) :
    evalBool (f + g) x = (evalBool f x ^^ evalBool g x) := by
  simp only [evalBool, eval_add, map_add]
  rfl

@[simp] theorem evalBool_mul [Fintype ι] [DecidableEq ι] (f g : BoolANF ι) (x : ι → Bool) :
    evalBool (f * g) x = (evalBool f x && evalBool g x) := by
  simp only [evalBool, eval_mul, map_mul]
  rfl

@[simp] theorem evalBool_var [Fintype ι] [DecidableEq ι] (i : ι) (x : ι → Bool) :
    evalBool (var i) x = x i := by
  simp [evalBool]

end MultiplicationAndEval

section DegreeFiltration

variable {ι : Type*}

/-- Homogeneous degree-`d` projection `π_d : BoolANF ι →ₗ[ZMod 2] BoolANF ι`. -/
def homogPart (d : ℕ) : BoolANF ι →ₗ[ZMod 2] BoolANF ι where
  toFun f := ⟨fun S ↦ if S.card = d then f.coeff S else 0⟩
  map_add' f g := by ext S; dsimp only [add_coeff]; split_ifs <;> simp
  map_smul' c f := by ext S; dsimp only [smul_coeff, RingHom.id_apply]; split_ifs <;> simp

@[simp] theorem homogPart_coeff (d : ℕ) (f : BoolANF ι) (S : Finset ι) :
    (homogPart d f).coeff S = if S.card = d then f.coeff S else 0 := by
  rfl

/-- High-degree projection `π_{≥ d} : BoolANF ι →ₗ[ZMod 2] BoolANF ι`. -/
def highPart (d : ℕ) : BoolANF ι →ₗ[ZMod 2] BoolANF ι where
  toFun f := ⟨fun S ↦ if d ≤ S.card then f.coeff S else 0⟩
  map_add' f g := by ext S; dsimp only [add_coeff]; split_ifs <;> simp
  map_smul' c f := by ext S; dsimp only [smul_coeff, RingHom.id_apply]; split_ifs <;> simp

@[simp] theorem highPart_coeff (d : ℕ) (f : BoolANF ι) (S : Finset ι) :
    (highPart d f).coeff S = if d ≤ S.card then f.coeff S else 0 := by
  rfl

/-- Quadratic part `π₂ := homogPart 2`. -/
abbrev quadPart : BoolANF ι →ₗ[ZMod 2] BoolANF ι := homogPart 2

/-- Subspace of Boolean ANFs of algebraic degree at most `d`. -/
def degLe (ι : Type*) (d : ℕ) : Submodule (ZMod 2) (BoolANF ι) where
  carrier := {f | ∀ S : Finset ι, d < S.card → f.coeff S = 0}
  add_mem' ha hb S hS := by simp [ha S hS, hb S hS]
  zero_mem' S _ := rfl
  smul_mem' c f hf S hS := by simp [hf S hS]

/-- Membership characterization for `degLe`. -/
theorem mem_degLe_iff {d : ℕ} {f : BoolANF ι} :
    f ∈ degLe ι d ↔ ∀ S : Finset ι, d < S.card → f.coeff S = 0 := by
  rfl

/-- `f ∈ degLe ι d` iff its degree-`≥ d + 1` high part vanishes. -/
theorem mem_degLe_iff_highPart_eq_zero {d : ℕ} {f : BoolANF ι} :
    f ∈ degLe ι d ↔ highPart (d + 1) f = 0 := by
  constructor
  · intro hf
    ext S
    simp only [highPart_coeff, zero_coeff, ite_eq_right_iff]
    intro hle
    exact (mem_degLe_iff.mp hf) S (Nat.lt_of_succ_le hle)
  · intro h
    rw [mem_degLe_iff]
    intro S hS
    have hcoeff := congr_arg (fun g : BoolANF ι ↦ g.coeff S) h
    simp only [highPart_coeff, zero_coeff, Nat.succ_le_of_lt hS, ↓reduceIte] at hcoeff
    exact hcoeff

/-- Monotonicity of `degLe` in the degree bound. -/
theorem degLe_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : degLe ι d₁ ≤ degLe ι d₂ :=
  fun _ hf S hS ↦ (mem_degLe_iff.mp hf) S (lt_of_le_of_lt h hS)

/-- Homogeneous degree-`d` subspace of `BoolANF ι`. -/
def homogSpace (ι : Type*) (d : ℕ) : Submodule (ZMod 2) (BoolANF ι) where
  carrier := {f | ∀ S : Finset ι, S.card ≠ d → f.coeff S = 0}
  add_mem' ha hb S hS := by simp [ha S hS, hb S hS]
  zero_mem' S _ := rfl
  smul_mem' c f hf S hS := by simp [hf S hS]

/-- Membership characterization for `homogSpace`. -/
theorem mem_homogSpace_iff {d : ℕ} {f : BoolANF ι} :
    f ∈ homogSpace ι d ↔ ∀ S : Finset ι, S.card ≠ d → f.coeff S = 0 := by
  rfl

/-- `homogPart d f` always lies in `homogSpace ι d`. -/
theorem homogPart_mem_homogSpace (d : ℕ) (f : BoolANF ι) : homogPart d f ∈ homogSpace ι d := by
  rw [mem_homogSpace_iff]
  intro S hS
  simp [homogPart_coeff, hS]

/-- `homogPart d` acts as the identity on `homogSpace ι d`. -/
theorem homogPart_eq_self_of_mem {d : ℕ} {f : BoolANF ι} (hf : f ∈ homogSpace ι d) :
    homogPart d f = f := by
  ext S
  by_cases h : S.card = d
  · simp [homogPart_coeff, h]
  · simp [homogPart_coeff, h, (mem_homogSpace_iff.mp hf) S h]

/-- Homogeneous degree-`d` forms have degree at most `d`. -/
theorem homogSpace_le_degLe (d : ℕ) : homogSpace ι d ≤ degLe ι d :=
  fun _ hf S hS ↦ (mem_homogSpace_iff.mp hf) S (ne_of_gt hS)

/-- The homogeneous linear space `L = span{x_i}`. -/
abbrev linSpace (ι : Type*) : Submodule (ZMod 2) (BoolANF ι) := homogSpace ι 1

/-- The affine space `Aff = degLe 1 = span{1, x_i}`. -/
abbrev affSpace (ι : Type*) : Submodule (ZMod 2) (BoolANF ι) := degLe ι 1

theorem linForm_mem_linSpace (v : ι → ZMod 2) : linForm v ∈ linSpace ι :=
  fun _ hS ↦ linForm_coeff_of_card_ne_one v hS

theorem linForm_mem_affSpace (v : ι → ZMod 2) : linForm v ∈ affSpace ι :=
  homogSpace_le_degLe 1 (linForm_mem_linSpace v)

theorem one_mem_affSpace [DecidableEq ι] : (1 : BoolANF ι) ∈ affSpace ι := by
  rw [mem_degLe_iff]
  intro S hS
  have hne : S ≠ ∅ := fun h ↦ by simp [h] at hS
  simp [one_coeff, hne]

theorem var_mem_affSpace [DecidableEq ι] (i : ι) : var i ∈ affSpace ι := by
  rw [mem_degLe_iff]
  intro S hS
  have hne : S ≠ {i} := fun h ↦ by simp [h] at hS
  simp [var_coeff, hne]

/-- Every element of `linSpace ι` is `linForm (linVec f)`. -/
theorem eq_linForm_of_mem_linSpace {f : BoolANF ι} (hf : f ∈ linSpace ι) :
    f = linForm (linVec f) := by
  ext S
  by_cases h : S.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
    simp [linForm_coeff_singleton, linVec_apply]
  · simp [linForm_coeff_of_card_ne_one _ h, (mem_homogSpace_iff.mp hf) S h]

/-- Every element of `affSpace ι` decomposes uniquely as `c • 1 + linForm v`. -/
theorem eq_const_add_linForm_of_mem_affSpace [DecidableEq ι] {f : BoolANF ι}
    (hf : f ∈ affSpace ι) : f = f.coeff ∅ • (1 : BoolANF ι) + linForm (linVec f) := by
  ext S
  by_cases h0 : S = ∅
  · subst h0
    simp [one_coeff, linForm_coeff_of_card_ne_one (S := ∅) _ (by simp)]
  · by_cases h1 : S.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
      simp [one_coeff, h0, linForm_coeff_singleton, linVec_apply]
    · have hgt : 1 < S.card := by
        have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
        omega
      simp [one_coeff, h0, linForm_coeff_of_card_ne_one _ h1, (mem_degLe_iff.mp hf) S hgt]

/-- `affSpace ι` equals the `ZMod 2`-span of `1` and all variables `var i`. -/
theorem affSpace_eq_span [Fintype ι] [DecidableEq ι] :
    affSpace ι = Submodule.span (ZMod 2) (insert (1 : BoolANF ι) (Set.range var)) := by
  apply le_antisymm
  · intro f hf
    rw [eq_const_add_linForm_of_mem_affSpace hf, linForm_eq_sum_var]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
  · rw [Submodule.span_le]
    rintro f (rfl | ⟨i, rfl⟩)
    · exact one_mem_affSpace
    · exact var_mem_affSpace i

/-- Every element of `degLe ι 2` decomposes as `c • 1 + linForm v + quadPart f`. -/
theorem eq_const_add_linForm_add_quadPart [DecidableEq ι] {f : BoolANF ι}
    (hf : f ∈ degLe ι 2) :
    f = f.coeff ∅ • (1 : BoolANF ι) + linForm (linVec f) + quadPart f := by
  ext S
  by_cases h0 : S = ∅
  · subst h0
    simp [one_coeff, linForm_coeff_of_card_ne_one (S := ∅) _ (by simp), homogPart_coeff]
  · by_cases h1 : S.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
      simp [one_coeff, h0, linForm_coeff_singleton, linVec_apply, homogPart_coeff]
    · by_cases h2 : S.card = 2
      · simp [one_coeff, h0, linForm_coeff_of_card_ne_one _ h1, homogPart_coeff, h2]
      · have hgt : 2 < S.card := by
          have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
          omega
        simp [one_coeff, h0, linForm_coeff_of_card_ne_one _ h1, homogPart_coeff, h2,
          (mem_degLe_iff.mp hf) S hgt]

/-- Product of elements of degree `≤ p` and `≤ q` has degree `≤ p + q`. -/
theorem mul_mem_degLe [DecidableEq ι] {p q : ℕ} {f g : BoolANF ι}
    (hf : f ∈ degLe ι p) (hg : g ∈ degLe ι q) : f * g ∈ degLe ι (p + q) := by
  rw [mem_degLe_iff]
  intro S hS
  rw [mul_coeff]
  apply Finset.sum_eq_zero
  intro T hT
  by_cases hTp : p < T.card
  · simp [(mem_degLe_iff.mp hf) T hTp]
  · push Not at hTp
    have hzero : ∑ W ∈ T.powerset, g.coeff ((S \ T) ∪ W) = 0 := by
      apply Finset.sum_eq_zero
      intro W _
      have hsub := Finset.mem_powerset.mp hT
      have hcard : q < ((S \ T) ∪ W).card := by
        have h1 : (S \ T).card ≤ ((S \ T) ∪ W).card :=
          Finset.card_le_card Finset.subset_union_left
        have h2 := Finset.card_sdiff_add_card_eq_card hsub
        omega
      exact (mem_degLe_iff.mp hg) _ hcard
    simp [hzero]

end DegreeFiltration

section LinearAutomorphisms

variable {ι : Type*}

/-- Ring automorphism of `BoolANF ι` induced by precomposing Boolean evaluation with an
arbitrary bijection `e : (ι → Bool) ≃ (ι → Bool)`. -/
noncomputable def compEquiv [Fintype ι] [DecidableEq ι] (e : (ι → Bool) ≃ (ι → Bool)) :
    BoolANF ι ≃ₐ[ZMod 2] BoolANF ι :=
  evalAlgEquiv.trans
    (({ toFun := fun F x ↦ F (e x)
        invFun := fun G y ↦ G (e.symm y)
        left_inv := fun F ↦ funext fun y ↦ by simp
        right_inv := fun G ↦ funext fun x ↦ by simp
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl } :
        ((ι → Bool) → ZMod 2) ≃ₐ[ZMod 2] ((ι → Bool) → ZMod 2)).trans evalAlgEquiv.symm)

@[simp] theorem eval_compEquiv [Fintype ι] [DecidableEq ι] (e : (ι → Bool) ≃ (ι → Bool))
    (f : BoolANF ι) (x : ι → Bool) :
    eval (compEquiv e f) x = eval f (e x) := by
  change evalAlgEquiv (compEquiv e f) x = eval f (e x)
  simp only [compEquiv, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
  rfl

/-- Bijection on `ι → Bool` induced by a linear equivalence on `ι → ZMod 2`. -/
def linearToBoolEquiv (A : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) :
    (ι → Bool) ≃ (ι → Bool) :=
  (toZModSpace ι).toEquiv.trans (A.toEquiv.trans (toZModSpace ι).toEquiv.symm)

/-- `ZMod 2`-algebra automorphism of `BoolANF ι` induced by a linear change of coordinates
`A : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)`. -/
noncomputable def linAut [Fintype ι] [DecidableEq ι]
    (A : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) : BoolANF ι ≃ₐ[ZMod 2] BoolANF ι :=
  compEquiv (linearToBoolEquiv A)

@[simp] theorem eval_linAut [Fintype ι] [DecidableEq ι]
    (A : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) (f : BoolANF ι) (x : ι → Bool) :
    eval (linAut A f) x = eval f ((toZModSpace ι).symm (A (toZModSpace ι x))) :=
  eval_compEquiv (linearToBoolEquiv A) f x

/-- Evaluation of a linear form `linForm v` at `x` is the dot product `v ⬝ᵥ toZModSpace ι x`. -/
theorem eval_linForm [Fintype ι] (v : ι → ZMod 2) (x : ι → Bool) :
    eval (linForm v) x = v ⬝ᵥ toZModSpace ι x := by
  classical
  rw [linForm_eq_sum_var]
  have hsum : ∀ (s : Finset ι), eval (∑ i ∈ s, v i • var i) x = ∑ i ∈ s, v i * eval (var i) x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum Finset.univ, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval_var, toZModSpace_apply]

/-- `linAut A` maps a linear form `linForm v` to the pulled-back linear form
`linForm (fun j ↦ v ⬝ᵥ A (Pi.single j 1))`. -/
theorem linAut_linForm [Fintype ι] [DecidableEq ι]
    (A : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) (v : ι → ZMod 2) :
    linAut A (linForm v) = linForm (fun j ↦ v ⬝ᵥ A (Pi.single j 1)) := by
  apply eval_injective
  funext x
  rw [eval_linAut, eval_linForm, eval_linForm]
  have hsymm : toZModSpace ι ((toZModSpace ι).symm (A (toZModSpace ι x))) = A (toZModSpace ι x) :=
    (toZModSpace ι).apply_symm_apply _
  rw [hsymm]
  have hdecomp : toZModSpace ι x = ∑ j : ι, (toZModSpace ι x j) • Pi.single j (1 : ZMod 2) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hdecomp, map_sum]
  simp only [map_smul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Action of `linAut A` on a coordinate variable `var i`. -/
theorem linAut_var [Fintype ι] [DecidableEq ι]
    (A : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) (i : ι) :
    linAut A (var i) = linForm (fun j ↦ A (Pi.single j 1) i) := by
  have hvar : var i = linForm (Pi.single i 1) := by
    rw [linForm_eq_sum_var]
    simp [Pi.single_apply]
  rw [hvar, linAut_linForm]
  congr 1
  funext j
  simp [dotProduct, Pi.single_apply]

/-- `linAut A` preserves the degree filtration `degLe ι d`. -/
theorem linAut_mem_degLe [Fintype ι] [DecidableEq ι]
    (A : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) {d : ℕ} {f : BoolANF ι} (hf : f ∈ degLe ι d) :
    linAut A f ∈ degLe ι d := by
  rw [eq_sum_monomial f, map_sum]
  refine Submodule.sum_mem _ fun S _ ↦ ?_
  by_cases hS : d < S.card
  · rw [(mem_degLe_iff.mp hf) S hS, zero_smul, map_zero]
    exact Submodule.zero_mem _
  · push Not at hS
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    have hprod : ∀ T : Finset ι, monomial T = ∏ i ∈ T, var i := by
      intro T
      induction T using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, ← ih, var, monomial_mul_monomial, Finset.singleton_union]
    rw [hprod S, map_prod]
    have hdeg : ∀ (T : Finset ι), (∏ i ∈ T, linAut A (var i)) ∈ degLe ι T.card := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty, Finset.card_empty]
        rw [mem_degLe_iff]
        intro U hU
        have hne : U ≠ ∅ := fun h ↦ by simp [h] at hU
        simp [one_coeff, hne]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, linAut_var, add_comm]
        exact mul_mem_degLe (linForm_mem_affSpace _) ih
    exact degLe_mono hS (hdeg S)

/-- `linAut A` preserves the affine subspace `affSpace ι`. -/
theorem linAut_mem_affSpace [Fintype ι] [DecidableEq ι]
    (A : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) {f : BoolANF ι} (hf : f ∈ affSpace ι) :
    linAut A f ∈ affSpace ι :=
  linAut_mem_degLe A hf

end LinearAutomorphisms

end BoolANF

end CslibFrontier.Computability.Circuit.Boolean.Zhegalkin
