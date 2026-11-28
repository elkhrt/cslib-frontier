module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.ExteriorAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Affine Translations and Dickson Normal Form for Quadratic `2`-Forms over `𝔽₂`

This module provides affine translations `transAut` on `BoolANF ι`, linear/translation invariance
properties of `quadPart`, symplectic pivot involutions `symplecticPivotEquiv` and
`singlePivotEquiv`, and the Dickson normal form theorem `exists_dickson_normal_form` reducing any
homogeneous `2`-form over `𝔽₂` to a sum of disjoint variable pairs.

## Main definitions

* `CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.BoolANF.transAut`: ring automorphism
  induced by an affine shift
  `x ↦ x + a` on `ι → ZMod 2`.
* `CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.BoolANF.symplecticPivotEquiv`,
  `singlePivotEquiv`: explicit
  linear involutions over `𝔽₂`.

## Main results

* `CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.BoolANF.quadPart_transAut`,
  `quadPart_linAut_eq`,
  `quadPart_linAut_wedge_linForm`, `quadPart_linAut_symm_cancel`: quadratic-part invariance.
* `CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.BoolANF.exists_dickson_normal_form`:
  Dickson normal form for
  quadratic `2`-forms over `𝔽₂`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Boolean.Zhegalkin

open Finset Cslib.BitString

namespace BoolANF

section TranslationAndLinAut

variable {ι : Type*}

private theorem zmod2_add_self'' (a : ZMod 2) : a + a = 0 := by
  revert a; decide

private theorem zmod2_eq_one_of_ne_zero'' {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  revert a ha; decide

/-- Affine translation bijection `x ↦ x + a` on `ι → Bool` (in `ZMod 2` coordinates). -/
def transBoolEquiv (a : ι → ZMod 2) : (ι → Bool) ≃ (ι → Bool) where
  toFun x := (toZModSpace ι).symm (toZModSpace ι x + a)
  invFun x := (toZModSpace ι).symm (toZModSpace ι x + a)
  left_inv x := by
    apply (toZModSpace ι).injective
    simp only [LinearEquiv.apply_symm_apply]
    ext i
    simp only [Pi.add_apply, add_assoc, zmod2_add_self'', add_zero]
  right_inv x := by
    apply (toZModSpace ι).injective
    simp only [LinearEquiv.apply_symm_apply]
    ext i
    simp only [Pi.add_apply, add_assoc, zmod2_add_self'', add_zero]

/-- Ring automorphism of `BoolANF ι` induced by translating inputs by `a : ι → ZMod 2`. -/
noncomputable def transAut [Fintype ι] [DecidableEq ι] (a : ι → ZMod 2) :
    BoolANF ι ≃ₐ[ZMod 2] BoolANF ι :=
  compEquiv (transBoolEquiv a)

@[simp] theorem eval_transAut [Fintype ι] [DecidableEq ι] (a : ι → ZMod 2) (f : BoolANF ι)
    (x : ι → Bool) :
    eval (transAut a f) x = eval f ((toZModSpace ι).symm (toZModSpace ι x + a)) :=
  eval_compEquiv (transBoolEquiv a) f x

@[simp] theorem transAut_var [Fintype ι] [DecidableEq ι] (a : ι → ZMod 2) (i : ι) :
    transAut a (var i) = var i + a i • (1 : BoolANF ι) := by
  apply eval_injective
  funext x
  rw [eval_transAut, eval_add, eval_smul, eval_one, eval_var, eval_var, mul_one]
  have h1 : bitEquiv.symm ((toZModSpace ι).symm (toZModSpace ι x + a) i) =
      toZModSpace ι ((toZModSpace ι).symm (toZModSpace ι x + a)) i :=
    (toZModSpace_apply _ i).symm
  rw [h1, (toZModSpace ι).apply_symm_apply, Pi.add_apply, toZModSpace_apply]

/-- `transAut a` preserves `degLe ι d`. -/
theorem transAut_mem_degLe [Fintype ι] [DecidableEq ι] (a : ι → ZMod 2) {d : ℕ}
    {f : BoolANF ι} (hf : f ∈ degLe ι d) : transAut a f ∈ degLe ι d := by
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
      | empty => exact monomial_empty
      | insert x s hx ih =>
        rw [Finset.prod_insert hx, ← ih, var_eq_monomial, monomial_mul_monomial,
          Finset.singleton_union]
    rw [hprod S, map_prod]
    have hdeg : ∀ (T : Finset ι), (∏ i ∈ T, transAut a (var i)) ∈ degLe ι T.card := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty, Finset.card_empty, mem_degLe_iff]
        intro U hU
        have hne : U ≠ ∅ := fun h ↦ by simp [h] at hU
        simp [one_coeff, hne]
      | insert x s hx ih =>
        rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, transAut_var, add_comm]
        exact mul_mem_degLe
          (Submodule.add_mem _ (var_mem_affSpace x) (Submodule.smul_mem _ _ one_mem_affSpace)) ih
    exact degLe_mono hS (hdeg S)

/-- Translation leaves the top homogeneous part of a `degLe ι d` element unchanged. -/
theorem homogPart_transAut [Fintype ι] [DecidableEq ι] (a : ι → ZMod 2) {d : ℕ}
    {f : BoolANF ι} (hf : f ∈ degLe ι d) :
    homogPart d (transAut a f) = homogPart d f := by
  rw [eq_sum_monomial f, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hgt : d < S.card
  · rw [(mem_degLe_iff.mp hf) S hgt, zero_smul, map_zero, map_zero]
  · push Not at hgt
    rw [map_smul, map_smul, map_smul]
    congr 1
    by_cases hlt : S.card < d
    · have hmon : monomial S ∈ degLe ι S.card := by
        rw [mem_degLe_iff]
        intro T hT
        have hne : T ≠ S := fun h ↦ by rw [h] at hT; exact lt_irrefl _ hT
        simp [hne]
      have ht := transAut_mem_degLe a hmon
      ext T
      simp only [homogPart_coeff]
      split_ifs with hT
      · rw [(mem_degLe_iff.mp ht) T (by omega), (mem_degLe_iff.mp hmon) T (by omega)]
      · rfl
    · have heq : S.card = d := by omega
      subst heq
      have htop : ∀ T : Finset ι,
          homogPart T.card (transAut a (monomial T)) = monomial T := by
        intro T
        induction T using Finset.induction_on with
        | empty =>
          rw [monomial_empty, map_one, Finset.card_empty]
          ext U
          by_cases hU : U = ∅
          · subst hU; simp
          · have hne : U.card ≠ 0 := by simp [hU]
            simp [hU, hne]
        | insert x s hx ih =>
          have hmon : monomial (insert x s) = var x * monomial s := by
            rw [var_eq_monomial, monomial_mul_monomial, Finset.singleton_union]
          have hms : monomial s ∈ degLe ι s.card := by
            rw [mem_degLe_iff]
            intro U hU
            have hne : U ≠ s := fun h ↦ by rw [h] at hU; exact lt_irrefl _ hU
            simp [hne]
          rw [hmon, map_mul, Finset.card_insert_of_notMem hx, add_comm,
            homogPart_mul_top (transAut_mem_degLe a (var_mem_affSpace x))
              (transAut_mem_degLe a hms), ih, transAut_var, map_add, map_smul]
          have h1z : homogPart 1 (1 : BoolANF ι) = 0 := by
            ext U
            by_cases hU : U = ∅
            · subst hU; simp
            · simp [hU]
          have hv1 : homogPart 1 (var x) = var x :=
            homogPart_eq_self_of_mem (by
              rw [mem_homogSpace_iff]; intro U hU
              have hne : U ≠ {x} := fun h ↦ hU (by rw [h, Finset.card_singleton])
              simp [hne])
          rw [h1z, smul_zero, add_zero, hv1, var_eq_monomial, wedge_monomial]
          simp [hx]
      rw [htop S]
      symm
      exact homogPart_eq_self_of_mem (by
        rw [mem_homogSpace_iff]
        intro U hU
        have hne : U ≠ S := fun h ↦ hU (by rw [h])
        simp [hne])

/-- Translation preserves `quadPart` on elements of `degLe ι 2`. -/
theorem quadPart_transAut [Fintype ι] [DecidableEq ι] (a : ι → ZMod 2)
    {f : BoolANF ι} (hf : f ∈ degLe ι 2) : quadPart (transAut a f) = quadPart f :=
  homogPart_transAut a hf

/-- `linAut A` preserves `quadPart` up to applying `linAut A` to the quadratic part itself. -/
theorem quadPart_linAut_eq [Fintype ι] [DecidableEq ι]
    (A : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) {f : BoolANF ι} (hf : f ∈ degLe ι 2) :
    quadPart (linAut A f) = quadPart (linAut A (quadPart f)) := by
  have hdecomp := eq_const_add_linForm_add_quadPart hf
  have h1 : quadPart (1 : BoolANF ι) = 0 := by
    ext S
    by_cases hS : S = ∅
    · subst hS; simp
    · simp [hS]
  have h2 : ∀ v : ι → ZMod 2, quadPart (linForm v) = 0 := by
    intro v
    ext S
    simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
    intro hS
    exact linForm_coeff_of_card_ne_one v (by omega)
  conv_lhs => rw [hdecomp]
  simp only [map_add, map_smul, map_one, linAut_linForm, h1, h2, smul_zero, add_zero, zero_add]

/-- Action of `quadPart ∘ linAut A` on a wedge of two linear forms. -/
theorem quadPart_linAut_wedge_linForm [Fintype ι] [DecidableEq ι]
    (A : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) (u v : ι → ZMod 2) :
    quadPart (linAut A (wedge (linForm u) (linForm v))) =
      wedge (linForm (fun j ↦ u ⬝ᵥ A (Pi.single j 1)))
        (linForm (fun j ↦ v ⬝ᵥ A (Pi.single j 1))) := by
  have hprod : linForm u * linForm v ∈ degLe ι 2 :=
    mul_mem_degLe (linForm_mem_affSpace u) (linForm_mem_affSpace v)
  have hq : quadPart (linForm u * linForm v) = wedge (linForm u) (linForm v) :=
    quadPart_mul_lin (linForm_mem_linSpace u) (linForm_mem_linSpace v)
  rw [← hq, ← quadPart_linAut_eq A hprod, map_mul, linAut_linForm, linAut_linForm]
  exact quadPart_mul_lin (linForm_mem_linSpace _) (linForm_mem_linSpace _)

/-- `linAut (A.trans B) f = linAut A (linAut B f)`. -/
theorem linAut_trans [Fintype ι] [DecidableEq ι]
    (A B : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) (f : BoolANF ι) :
    linAut (A.trans B) f = linAut A (linAut B f) := by
  apply eval_injective
  funext x
  simp only [eval_linAut, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

/-- `linAut A (linAut A.symm f) = f`. -/
theorem linAut_symm_cancel [Fintype ι] [DecidableEq ι]
    (A : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) (f : BoolANF ι) :
    linAut A (linAut A.symm f) = f := by
  apply eval_injective
  funext x
  simp only [eval_linAut, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]

/-- `quadPart (linAut A (quadPart (linAut A.symm q))) = q` for `q ∈ homogSpace ι 2`. -/
theorem quadPart_linAut_symm_cancel [Fintype ι] [DecidableEq ι]
    (A : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) {q : BoolANF ι} (hq : q ∈ homogSpace ι 2) :
    quadPart (linAut A (quadPart (linAut A.symm q))) = q := by
  have hdeg : linAut A.symm q ∈ degLe ι 2 := linAut_mem_degLe A.symm (homogSpace_le_degLe 2 hq)
  rw [← quadPart_linAut_eq A hdeg, linAut_symm_cancel, homogPart_eq_self_of_mem hq]

end TranslationAndLinAut

section DicksonNormalForm

variable {ι : Type*}

/-- Involution on `ι → ZMod 2` clearing off-pivot entries in two rows `i₀ ≠ j₀` of an
alternating matrix `M` over `𝔽₂` with `M i₀ j₀ = 1` and `M i₀ i₀ = M j₀ j₀ = 0`. -/
def symplecticPivotEquiv [Fintype ι] [DecidableEq ι] (i₀ j₀ : ι) (hij : i₀ ≠ j₀)
    (v₁ v₂ : ι → ZMod 2) (hv₁i : v₁ i₀ = 1) (hv₁j : v₁ j₀ = 0)
    (hv₂i : v₂ i₀ = 0) (hv₂j : v₂ j₀ = 1) :
    (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2) :=
  LinearEquiv.ofInvolutive
    { toFun := fun x k ↦ if k = i₀ then v₁ ⬝ᵥ x else if k = j₀ then v₂ ⬝ᵥ x else x k
      map_add' := fun x y ↦ by
        ext k
        by_cases h1 : k = i₀
        · subst h1; simp [dotProduct_add]
        · by_cases h2 : k = j₀
          · subst h2; simp [hij.symm, dotProduct_add]
          · simp [h1, h2]
      map_smul' := fun c x ↦ by
        ext k
        by_cases h1 : k = i₀
        · subst h1; simp [dotProduct_smul]
        · by_cases h2 : k = j₀
          · subst h2; simp [hij.symm, dotProduct_smul]
          · simp [h1, h2] }
    (by
      intro x
      ext k
      let y : ι → ZMod 2 := fun m ↦ if m = i₀ then v₁ ⬝ᵥ x else if m = j₀ then v₂ ⬝ᵥ x else x m
      have hdot : ∀ (v : ι → ZMod 2) (c d : ZMod 2),
          v i₀ = c → v j₀ = d →
          v ⬝ᵥ y = c * (v₁ ⬝ᵥ x) + d * (v₂ ⬝ᵥ x) + (v ⬝ᵥ x) + c * x i₀ + d * x j₀ := by
        intro v c d hci hdj
        have hsplit : ∀ (g : ι → ZMod 2),
            ∑ m : ι, g m = g i₀ + g j₀ + ∑ m ∈ (Finset.univ.erase i₀).erase j₀, g m := by
          intro g
          have hj_mem : j₀ ∈ Finset.univ.erase i₀ :=
            Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ _ hj_mem, add_assoc]
        have hrest :
            ∑ m ∈ (Finset.univ.erase i₀).erase j₀, v m * y m =
            ∑ m ∈ (Finset.univ.erase i₀).erase j₀, v m * x m := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hm1 : m ≠ j₀ := (Finset.mem_erase.mp hm).1
          have hm2 : m ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
          simp [y, hm1, hm2]
        have hyi : y i₀ = v₁ ⬝ᵥ x := by simp [y]
        have hyj : y j₀ = v₂ ⬝ᵥ x := by simp [y, hij.symm]
        change (∑ m : ι, v m * y m) =
          c * (v₁ ⬝ᵥ x) + d * (v₂ ⬝ᵥ x) + (∑ m : ι, v m * x m) + c * x i₀ + d * x j₀
        rw [hsplit (fun m ↦ v m * y m), hsplit (fun m ↦ v m * x m), hyi, hyj, hci, hdj, hrest]
        have hadd : ∀ a : ZMod 2, a + a = 0 := zmod2_add_self''
        generalize ∑ m ∈ (Finset.univ.erase i₀).erase j₀, v m * x m = R
        calc c * (v₁ ⬝ᵥ x) + d * (v₂ ⬝ᵥ x) + R
            = c * (v₁ ⬝ᵥ x) + d * (v₂ ⬝ᵥ x) +
                (R + (c * x i₀ + c * x i₀) + (d * x j₀ + d * x j₀)) := by
              rw [hadd, hadd, add_zero, add_zero]
          _ = c * (v₁ ⬝ᵥ x) + d * (v₂ ⬝ᵥ x) +
                (c * x i₀ + d * x j₀ + R) + c * x i₀ + d * x j₀ := by
              abel
      change (if k = i₀ then v₁ ⬝ᵥ y else if k = j₀ then v₂ ⬝ᵥ y else y k) = x k
      by_cases h1 : k = i₀
      · rw [h1]
        simp only [↓reduceIte]
        rw [hdot v₁ 1 0 hv₁i hv₁j]
        simp only [one_mul, zero_mul, add_zero]
        have := zmod2_add_self'' (v₁ ⬝ᵥ x)
        calc v₁ ⬝ᵥ x + v₁ ⬝ᵥ x + x i₀ = 0 + x i₀ := by rw [this]
          _ = x i₀ := zero_add _
      · by_cases h2 : k = j₀
        · rw [h2]
          simp only [hij.symm, ↓reduceIte]
          rw [hdot v₂ 0 1 hv₂i hv₂j]
          simp only [zero_mul, one_mul, zero_add, add_zero]
          have := zmod2_add_self'' (v₂ ⬝ᵥ x)
          calc v₂ ⬝ᵥ x + v₂ ⬝ᵥ x + x j₀ = 0 + x j₀ := by rw [this]
            _ = x j₀ := zero_add _
        · simp [y, h1, h2])

private theorem linAut_symplecticPivot_var_i₀ [Fintype ι] [DecidableEq ι] (i₀ j₀ : ι)
    (hij : i₀ ≠ j₀) (v₁ v₂ : ι → ZMod 2)
    (hv₁i : v₁ i₀ = 1) (hv₁j : v₁ j₀ = 0) (hv₂i : v₂ i₀ = 0) (hv₂j : v₂ j₀ = 1) :
    linAut (symplecticPivotEquiv i₀ j₀ hij v₁ v₂ hv₁i hv₁j hv₂i hv₂j) (var i₀) = linForm v₁ := by
  rw [linAut_var]
  congr 1
  funext k
  simp [symplecticPivotEquiv, dotProduct, Pi.single_apply]

private theorem linAut_symplecticPivot_var_j₀ [Fintype ι] [DecidableEq ι] (i₀ j₀ : ι)
    (hij : i₀ ≠ j₀) (v₁ v₂ : ι → ZMod 2)
    (hv₁i : v₁ i₀ = 1) (hv₁j : v₁ j₀ = 0) (hv₂i : v₂ i₀ = 0) (hv₂j : v₂ j₀ = 1) :
    linAut (symplecticPivotEquiv i₀ j₀ hij v₁ v₂ hv₁i hv₁j hv₂i hv₂j) (var j₀) = linForm v₂ := by
  rw [linAut_var]
  congr 1
  funext k
  simp [symplecticPivotEquiv, hij.symm, dotProduct, Pi.single_apply]

private theorem linAut_symplecticPivot_var_other [Fintype ι] [DecidableEq ι] (i₀ j₀ : ι)
    (hij : i₀ ≠ j₀) (v₁ v₂ : ι → ZMod 2)
    (hv₁i : v₁ i₀ = 1) (hv₁j : v₁ j₀ = 0) (hv₂i : v₂ i₀ = 0) (hv₂j : v₂ j₀ = 1)
    {k : ι} (hki : k ≠ i₀) (hkj : k ≠ j₀) :
    linAut (symplecticPivotEquiv i₀ j₀ hij v₁ v₂ hv₁i hv₁j hv₂i hv₂j) (var k) = var k := by
  rw [linAut_var, linForm_eq_sum_var]
  have h : ∀ m : ι, (symplecticPivotEquiv i₀ j₀ hij v₁ v₂ hv₁i hv₁j hv₂i hv₂j) (Pi.single m 1) k =
      if m = k then 1 else 0 := by
    intro m
    change (if k = i₀ then _ else if k = j₀ then _ else Pi.single (M := fun _ ↦ ZMod 2) m 1 k) = _
    simp only [hki, hkj, ↓reduceIte, Pi.single_apply, eq_comm]
  simp [h]

/-- Involution on `ι → ZMod 2` replacing coordinate `k₀` by `v ⬝ᵥ x` when `v k₀ = 1`. -/
def singlePivotEquiv [Fintype ι] [DecidableEq ι] (k₀ : ι) (v : ι → ZMod 2) (hvk : v k₀ = 1) :
    (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2) :=
  LinearEquiv.ofInvolutive
    { toFun := fun x m ↦ if m = k₀ then v ⬝ᵥ x else x m
      map_add' := fun x y ↦ by
        ext m; by_cases hm : m = k₀ <;> simp [hm, dotProduct_add]
      map_smul' := fun c x ↦ by
        ext m; by_cases hm : m = k₀ <;> simp [hm, dotProduct_smul] }
    (by
      intro x
      ext m
      let y : ι → ZMod 2 := fun j ↦ if j = k₀ then v ⬝ᵥ x else x j
      change (if m = k₀ then v ⬝ᵥ y else y m) = x m
      by_cases hm : m = k₀
      · rw [hm]
        simp only [↓reduceIte, dotProduct]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
        have hyk : y k₀ = v ⬝ᵥ x := by simp [y]
        rw [hyk, hvk, one_mul]
        have hrest :
            ∑ j ∈ Finset.univ.erase k₀, v j * y j =
            ∑ j ∈ Finset.univ.erase k₀, v j * x j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp [y, (Finset.mem_erase.mp hj).1]
        rw [hrest, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), hvk, one_mul,
          add_assoc, zmod2_add_self'', add_zero]
      · simp [y, hm])

/-- Image of `var k₀` under `linAut (singlePivotEquiv k₀ v hvk)` is `linForm v`. -/
theorem linAut_singlePivot_var_eq [Fintype ι] [DecidableEq ι] (k₀ : ι) (v : ι → ZMod 2)
    (hvk : v k₀ = 1) :
    linAut (singlePivotEquiv k₀ v hvk) (var k₀) = linForm v := by
  rw [linAut_var]
  congr 1
  funext j
  simp [singlePivotEquiv, dotProduct, Pi.single_apply]

/-- `linAut (singlePivotEquiv k₀ v hvk)` fixes `var j` for `j ≠ k₀`. -/
theorem linAut_singlePivot_var_ne [Fintype ι] [DecidableEq ι] (k₀ : ι) (v : ι → ZMod 2)
    (hvk : v k₀ = 1) {j : ι} (hjk : j ≠ k₀) :
    linAut (singlePivotEquiv k₀ v hvk) (var j) = var j := by
  rw [linAut_var, linForm_eq_sum_var]
  have h : ∀ m : ι, (singlePivotEquiv k₀ v hvk) (Pi.single m 1) j = if m = j then 1 else 0 := by
    intro m
    change (if j = k₀ then _ else Pi.single (M := fun _ ↦ ZMod 2) m 1 j) = _
    simp only [hjk, ↓reduceIte, Pi.single_apply, eq_comm]
  simp [h]

/-- `singlePivotEquiv` is an involution. -/
theorem singlePivotEquiv_symm_eq [Fintype ι] [DecidableEq ι] (k₀ : ι) (v : ι → ZMod 2)
    (hvk : v k₀ = 1) :
    (singlePivotEquiv k₀ v hvk).symm = singlePivotEquiv k₀ v hvk := by
  rfl

/-- `symplecticPivotEquiv` is an involution. -/
theorem symplecticPivotEquiv_symm_eq [Fintype ι] [DecidableEq ι] (i₀ j₀ : ι) (hij : i₀ ≠ j₀)
    (v₁ v₂ : ι → ZMod 2) (hv₁i : v₁ i₀ = 1) (hv₁j : v₁ j₀ = 0)
    (hv₂i : v₂ i₀ = 0) (hv₂j : v₂ j₀ = 1) :
    (symplecticPivotEquiv i₀ j₀ hij v₁ v₂ hv₁i hv₁j hv₂i hv₂j).symm =
      symplecticPivotEquiv i₀ j₀ hij v₁ v₂ hv₁i hv₁j hv₂i hv₂j := by
  rfl

/-- The set of coordinates that appear in some nonzero degree-`2` monomial of `q`. -/
noncomputable def quadVars [Fintype ι] [DecidableEq ι] (q : BoolANF ι) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i ↦ ∃ j : ι, altMatrix q i j ≠ 0)

theorem mem_quadVars_iff [Fintype ι] [DecidableEq ι] {q : BoolANF ι} {i : ι} :
    i ∈ quadVars q ↔ ∃ j : ι, altMatrix q i j ≠ 0 := by
  classical
  simp [quadVars]

theorem mem_quadVars_of_coeff_ne_zero [Fintype ι] [DecidableEq ι] {q : BoolANF ι}
    {i j : ι} (hij : i ≠ j) (h : q.coeff {i, j} ≠ 0) : i ∈ quadVars q ∧ j ∈ quadVars q := by
  rw [mem_quadVars_iff, mem_quadVars_iff]
  refine ⟨⟨j, ?_⟩, ⟨i, ?_⟩⟩
  · simpa [altMatrix_apply, hij] using h
  · simpa [altMatrix_apply, hij.symm, Finset.pair_comm] using h

private theorem exists_dickson_normal_form_aux [Fintype ι] [DecidableEq ι] :
    ∀ (k : ℕ) (q : BoolANF ι), q ∈ homogSpace ι 2 → (quadVars q).card ≤ k →
      ∃ (A : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) (r : ℕ) (p : Fin (2 * r) ↪ ι),
        (∀ m ∉ quadVars q, linAut A (var m) = var m) ∧
        (∀ t : Fin (2 * r), p t ∈ quadVars q) ∧
        quadPart (linAut A q) =
          ∑ t : Fin r, monomial {p ⟨2 * t.1, by omega⟩, p ⟨2 * t.1 + 1, by omega⟩} := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro q hq hcard
    by_cases hq0 : q = 0
    · subst hq0
      refine ⟨LinearEquiv.refl (ZMod 2) _, 0, ⟨Fin.elim0, fun a ↦ a.elim0⟩, ?_, fun t ↦ t.elim0, ?_⟩
      · intro m _
        apply eval_injective
        funext x
        simp only [eval_linAut, LinearEquiv.refl_apply, LinearEquiv.symm_apply_apply]
      · simp
    · have hmat : altMatrix q ≠ 0 := by
        intro hm
        exact hq0 ((altMatrix_eq_zero_iff hq).mp hm)
      have hex : ∃ i₀ j₀ : ι, altMatrix q i₀ j₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hmat
        ext i j
        exact hall i j
      obtain ⟨i₀, j₀, hij_nz⟩ := hex
      have hij : i₀ ≠ j₀ := by
        intro heq; subst heq; simp at hij_nz
      have hqij : altMatrix q i₀ j₀ = 1 := zmod2_eq_one_of_ne_zero'' hij_nz
      have halt_comm : ∀ a b : ι, altMatrix q a b = altMatrix q b a := by
        intro a b
        have hsym := congr_fun (congr_fun (altMatrix_symm q) b) a
        exact hsym
      have hqji : altMatrix q j₀ i₀ = 1 := by
        rw [halt_comm, hqij]
      let v₁ : ι → ZMod 2 := altMatrix q j₀
      let v₂ : ι → ZMod 2 := altMatrix q i₀
      have hv₁i : v₁ i₀ = 1 := hqji
      have hv₁j : v₁ j₀ = 0 := altMatrix_diag q j₀
      have hv₂i : v₂ i₀ = 0 := altMatrix_diag q i₀
      have hv₂j : v₂ j₀ = 1 := hqij
      let B := symplecticPivotEquiv i₀ j₀ hij v₁ v₂ hv₁i hv₁j hv₂i hv₂j
      let q₁ : BoolANF ι := q + wedge (linForm v₁) (linForm v₂)
      have hq₁_homog : q₁ ∈ homogSpace ι 2 :=
        Submodule.add_mem _ hq (wedge_mem_homogSpace (linForm_mem_linSpace v₁)
          (linForm_mem_linSpace v₂))
      have hq₁_row_i : ∀ m : ι, altMatrix q₁ i₀ m = 0 := by
        intro m
        rw [altMatrix_add, Matrix.add_apply, altMatrix_wedge_linForm]
        simp only [v₁, v₂, hv₁i, hv₂i, one_mul, mul_zero, add_zero]
        exact zmod2_add_self'' _
      have hq₁_row_j : ∀ m : ι, altMatrix q₁ j₀ m = 0 := by
        intro m
        rw [altMatrix_add, Matrix.add_apply, altMatrix_wedge_linForm]
        simp only [v₁, v₂, hv₁j, hv₂j, zero_mul, mul_one, zero_add]
        exact zmod2_add_self'' _
      have hq₁_vars : quadVars q₁ ⊆ ((quadVars q).erase i₀).erase j₀ := by
        intro m hm
        rw [mem_quadVars_iff] at hm
        obtain ⟨n, hmn⟩ := hm
        have hmi : m ≠ i₀ := fun h ↦ by subst h; exact hmn (hq₁_row_i n)
        have hmj : m ≠ j₀ := fun h ↦ by subst h; exact hmn (hq₁_row_j n)
        refine Finset.mem_erase.mpr ⟨hmj, Finset.mem_erase.mpr ⟨hmi, ?_⟩⟩
        rw [mem_quadVars_iff]
        by_contra hnone
        push Not at hnone
        apply hmn
        rw [altMatrix_add, Matrix.add_apply, hnone n, zero_add, altMatrix_wedge_linForm]
        have h1 : v₁ m = 0 := by dsimp only [v₁]; rw [halt_comm]; exact hnone j₀
        have h2 : v₂ m = 0 := by dsimp only [v₂]; rw [halt_comm]; exact hnone i₀
        rw [h1, h2, zero_mul, mul_zero, add_zero]
      have hi₀_mem : i₀ ∈ quadVars q := mem_quadVars_iff.mpr ⟨j₀, hij_nz⟩
      have hj₀_mem : j₀ ∈ (quadVars q).erase i₀ :=
        Finset.mem_erase.mpr ⟨hij.symm, mem_quadVars_iff.mpr ⟨i₀, by rw [hqji]; decide⟩⟩
      have hcard_lt : (quadVars q₁).card < k := by
        have h1 : (quadVars q₁).card ≤ (((quadVars q).erase i₀).erase j₀).card :=
          Finset.card_le_card hq₁_vars
        have h2 : (((quadVars q).erase i₀).erase j₀).card < ((quadVars q).erase i₀).card :=
          Finset.card_erase_lt_of_mem hj₀_mem
        have h3 : ((quadVars q).erase i₀).card < (quadVars q).card :=
          Finset.card_erase_lt_of_mem hi₀_mem
        omega
      have hlinB_q₁ : linAut B q₁ = q₁ := by
        rw [eq_sum_monomial q₁, map_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        by_cases hS : q₁.coeff S = 0
        · simp [hS]
        · rw [map_smul]
          congr 1
          have h2 : S.card = 2 := by
            by_contra hne
            exact hS ((mem_homogSpace_iff.mp hq₁_homog) S hne)
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
          have ha_mem : a ∈ quadVars q₁ := (mem_quadVars_of_coeff_ne_zero hab hS).1
          have hb_mem : b ∈ quadVars q₁ := (mem_quadVars_of_coeff_ne_zero hab hS).2
          have hai : a ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp (hq₁_vars ha_mem)).2).1
          have haj : a ≠ j₀ := (Finset.mem_erase.mp (hq₁_vars ha_mem)).1
          have hbi : b ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp (hq₁_vars hb_mem)).2).1
          have hbj : b ≠ j₀ := (Finset.mem_erase.mp (hq₁_vars hb_mem)).1
          rw [monomial_pair_eq_var_mul_var, map_mul,
            linAut_symplecticPivot_var_other i₀ j₀ hij v₁ v₂ hv₁i hv₁j hv₂i hv₂j hai haj,
            linAut_symplecticPivot_var_other i₀ j₀ hij v₁ v₂ hv₁i hv₁j hv₂i hv₂j hbi hbj]
      have hlinB_q : quadPart (linAut B q) = monomial {i₀, j₀} + q₁ := by
        have hq_eq : q = wedge (linForm v₁) (linForm v₂) + q₁ := by
          dsimp only [q₁]
          rw [add_comm q, ← add_assoc, add_self, zero_add]
        have hwedge_eq : linAut B (var i₀ * var j₀) = linForm v₁ * linForm v₂ := by
          rw [map_mul, linAut_symplecticPivot_var_i₀, linAut_symplecticPivot_var_j₀]
        have hBinv : linAut B (linAut B (var i₀ * var j₀)) = var i₀ * var j₀ := by
          have hBs : B.symm = B := symplecticPivotEquiv_symm_eq i₀ j₀ hij v₁ v₂ hv₁i hv₁j hv₂i hv₂j
          simpa [hBs] using linAut_symm_cancel B (var i₀ * var j₀)
        have hlinB_prod : linAut B (linForm v₁ * linForm v₂) = monomial {i₀, j₀} := by
          rw [← hwedge_eq, hBinv, monomial_pair_eq_var_mul_var]
        have hq_w : quadPart (linAut B (wedge (linForm v₁) (linForm v₂))) = monomial {i₀, j₀} := by
          have hprod_deg : linForm v₁ * linForm v₂ ∈ degLe ι 2 :=
            mul_mem_degLe (linForm_mem_affSpace v₁) (linForm_mem_affSpace v₂)
          have hqw : quadPart (linForm v₁ * linForm v₂) = wedge (linForm v₁) (linForm v₂) :=
            quadPart_mul_lin (linForm_mem_linSpace v₁) (linForm_mem_linSpace v₂)
          rw [← hqw, ← quadPart_linAut_eq B hprod_deg, hlinB_prod]
          exact homogPart_eq_self_of_mem (by
            rw [mem_homogSpace_iff]
            intro S hS
            have hne : S ≠ {i₀, j₀} := fun h ↦ hS (by rw [h, Finset.card_pair hij])
            simp [hne])
        conv_lhs => rw [hq_eq]
        rw [map_add, map_add, hq_w, hlinB_q₁, homogPart_eq_self_of_mem hq₁_homog]
      obtain ⟨A₁, r₁, p₁, hA₁_fix, hp₁_mem, hA₁_eq⟩ :=
        ih (quadVars q₁).card hcard_lt q₁ hq₁_homog le_rfl
      have hi₀_not : i₀ ∉ quadVars q₁ := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp (hq₁_vars h)).2).1 rfl
      have hj₀_not : j₀ ∉ quadVars q₁ := fun h ↦
        (Finset.mem_erase.mp (hq₁_vars h)).1 rfl
      let p : Fin (2 * (r₁ + 1)) ↪ ι :=
        ⟨fun idx ↦ if h : idx.1 < 2 * r₁ then p₁ ⟨idx.1, h⟩
          else if idx.1 = 2 * r₁ then i₀ else j₀,
         by
           intro a b hab
           dsimp only at hab
           by_cases ha : a.1 < 2 * r₁ <;> by_cases hb : b.1 < 2 * r₁
           · simp only [ha, hb, ↓reduceDIte] at hab
             exact Fin.ext (by simpa using congr_arg Fin.val (p₁.injective hab))
           · simp only [ha, hb, ↓reduceDIte] at hab
             split_ifs at hab
             · exfalso; exact hi₀_not (hab ▸ hp₁_mem ⟨a.1, ha⟩)
             · exfalso; exact hj₀_not (hab ▸ hp₁_mem ⟨a.1, ha⟩)
           · simp only [ha, hb, ↓reduceDIte] at hab
             split_ifs at hab
             · exfalso; exact hi₀_not (hab.symm ▸ hp₁_mem ⟨b.1, hb⟩)
             · exfalso; exact hj₀_not (hab.symm ▸ hp₁_mem ⟨b.1, hb⟩)
           · simp only [ha, hb, ↓reduceDIte] at hab
             split_ifs at hab with ha1 hb1 hb2
             · exact Fin.ext (by omega)
             · exfalso; exact hij hab
             · exfalso; exact hij hab.symm
             · exact Fin.ext (by omega)⟩
      have hp_apply : ∀ (n : ℕ) (hn : n < 2 * (r₁ + 1)),
          p ⟨n, hn⟩ = if h : n < 2 * r₁ then p₁ ⟨n, h⟩ else if n = 2 * r₁ then i₀ else j₀ :=
        fun _ _ ↦ rfl
      refine ⟨A₁.trans B, r₁ + 1, p, ?_, ?_, ?_⟩
      · intro m hm
        have hmi : m ≠ i₀ := fun h ↦ hm (h ▸ hi₀_mem)
        have hmj : m ≠ j₀ := fun h ↦ hm (h ▸ (Finset.mem_erase.mp hj₀_mem).2)
        have hm₁ : m ∉ quadVars q₁ := fun h ↦
          hm (Finset.mem_erase.mp (Finset.mem_erase.mp (hq₁_vars h)).2).2
        rw [linAut_trans,
          linAut_symplecticPivot_var_other i₀ j₀ hij v₁ v₂ hv₁i hv₁j hv₂i hv₂j hmi hmj,
          hA₁_fix m hm₁]
      · intro t
        rw [show p t = p ⟨t.1, t.2⟩ from rfl, hp_apply]
        split_ifs with h1 h2
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hq₁_vars (hp₁_mem ⟨t.1, h1⟩))).2).2
        · exact hi₀_mem
        · exact (Finset.mem_erase.mp hj₀_mem).2
      · rw [linAut_trans, quadPart_linAut_eq A₁ (linAut_mem_degLe B (homogSpace_le_degLe 2 hq)),
          hlinB_q, map_add, map_add, hA₁_eq]
        have hmon_fix : quadPart (linAut A₁ (monomial {i₀, j₀})) = monomial {i₀, j₀} := by
          rw [monomial_pair_eq_var_mul_var, map_mul, hA₁_fix i₀ hi₀_not, hA₁_fix j₀ hj₀_not,
            ← monomial_pair_eq_var_mul_var]
          exact homogPart_eq_self_of_mem (by
            rw [mem_homogSpace_iff]
            intro S hS
            have hne : S ≠ {i₀, j₀} := fun h ↦ hS (by rw [h, Finset.card_pair hij])
            simp [hne])
        rw [hmon_fix, Fin.sum_univ_castSucc, add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun t _ ↦ ?_
          have h1 : 2 * t.1 < 2 * r₁ := by omega
          have h2 : 2 * t.1 + 1 < 2 * r₁ := by omega
          simp only [Fin.val_castSucc]
          rw [hp_apply, hp_apply]
          simp only [h1, h2, ↓reduceDIte]
        · have h1 : ¬ (2 * r₁ < 2 * r₁) := by omega
          have h2 : ¬ (2 * r₁ + 1 < 2 * r₁) := by omega
          have h4 : 2 * r₁ + 1 ≠ 2 * r₁ := by omega
          simp only [Fin.val_last]
          rw [hp_apply, hp_apply]
          simp only [h1, h2, h4, ↓reduceDIte, ↓reduceIte]

/-- **Dickson normal form for quadratic `2`-forms over `𝔽₂`**: every `q ∈ homogSpace ι 2` can be
transformed by a linear coordinate equivalence `A` so that `quadPart (linAut A q)` is a sum of
disjoint variable pairs. -/
theorem exists_dickson_normal_form [Fintype ι] [DecidableEq ι] {q : BoolANF ι}
    (hq : q ∈ homogSpace ι 2) :
    ∃ (A : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) (r : ℕ) (p : Fin (2 * r) ↪ ι),
      quadPart (linAut A q) =
        ∑ t : Fin r, monomial {p ⟨2 * t.1, by omega⟩, p ⟨2 * t.1 + 1, by omega⟩} := by
  obtain ⟨A, r, p, _, _, heq⟩ := exists_dickson_normal_form_aux (quadVars q).card q hq le_rfl
  exact ⟨A, r, p, heq⟩

end DicksonNormalForm

end BoolANF

end CslibFrontier.Computability.Circuit.Boolean.Zhegalkin
