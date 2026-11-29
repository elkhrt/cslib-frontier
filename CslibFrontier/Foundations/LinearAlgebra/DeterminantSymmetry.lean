module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Irreducibility and Frobenius Symmetry of the Symbolic Determinant

This module proves two classical algebraic theorems about the $w \times w$ symbolic determinant
polynomial $\det(X) \in F[X_{i,j}]$ over an arbitrary field $F$:

1. `CslibFrontier.irreducible_detPoly`: $\det(X)$ is irreducible in $F[X_{i,j}]$ for all $w \ge 1$.
2. `CslibFrontier.frobenius_det_symmetry` (Frobenius's theorem): every $F$-linear endomorphism
   $\varphi : M_w(F) \to M_w(F)$ ($w \ge 2$) satisfying the polynomial identity
   $\det(\varphi(X)) = \beta \det(X)$ for some $\beta \in F^\times$ has the form
   $X \mapsto C X D$ or $X \mapsto C X^T D$ for invertible matrices $C, D \in \mathrm{GL}(w, F)$.

The proof proceeds via rank-$\le 1$ preservation characterized through the degree of univariate
determinant pencils $\det(A + t B)$ and works over every field without characteristic restrictions.
-/

namespace CslibFrontier

open Matrix

public section

/-- The $w \times w$ symbolic matrix of indeterminates $X_{i,j}$. -/
@[expose] public noncomputable def detSymbolicMatrix (w : ℕ) (F : Type*) [CommRing F] :
    Matrix (Fin w) (Fin w) (MvPolynomial (Fin w × Fin w) F) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

/-- The symbolic determinant polynomial $\det(X)$ in $w^2$ variables. -/
@[expose] public noncomputable def detPoly (w : ℕ) (F : Type*) [CommRing F] :
    MvPolynomial (Fin w × Fin w) F :=
  (detSymbolicMatrix w F).det

/-! ### Part 1: Irreducibility of `detPoly w F` -/

private def equivOptionSubtypeNe {α : Type*} [DecidableEq α] (a : α) :
    α ≃ Option {x : α // x ≠ a} where
  toFun x := if h : x = a then none else some ⟨x, h⟩
  invFun o := match o with | none => a | some y => y.val
  left_inv x := by by_cases h : x = a <;> simp [h]
  right_inv o := by
    cases o with
    | none => simp
    | some y => simp [y.property]

private noncomputable def splitVarEquiv {α F : Type*} [DecidableEq α] [CommRing F] (a : α) :
    MvPolynomial α F ≃ₐ[F] Polynomial (MvPolynomial {x : α // x ≠ a} F) :=
  (MvPolynomial.renameEquiv F (equivOptionSubtypeNe a)).trans
    (MvPolynomial.optionEquivLeft F {x : α // x ≠ a})

private theorem splitVarEquiv_X_self {α F : Type*} [DecidableEq α] [CommRing F] (a : α) :
    splitVarEquiv a (MvPolynomial.X a : MvPolynomial α F) = Polynomial.X := by
  simp [splitVarEquiv, equivOptionSubtypeNe]

private theorem splitVarEquiv_X_ne {α F : Type*} [DecidableEq α] [CommRing F] {a b : α}
    (h : b ≠ a) :
    splitVarEquiv a (MvPolynomial.X b : MvPolynomial α F) =
      Polynomial.C (MvPolynomial.X ⟨b, h⟩) := by
  simp [splitVarEquiv, equivOptionSubtypeNe, h]

private theorem splitVarEquiv_C {α F : Type*} [DecidableEq α] [CommRing F] (a : α) (c : F) :
    splitVarEquiv a (MvPolynomial.C c : MvPolynomial α F) = Polynomial.C (MvPolynomial.C c) := by
  simp [splitVarEquiv]

private theorem splitVarEquiv_eq_C_of_not_mem {α F : Type*} [DecidableEq α] [CommRing F]
    {a : α} {p : MvPolynomial α F} (hp : ∀ m ∈ p.support, m a = 0) :
    ∃ q : MvPolynomial {x : α // x ≠ a} F, splitVarEquiv a p = Polynomial.C q := by
  have h1 : p = ∑ m ∈ p.support, MvPolynomial.C (p.coeff m) *
      ∏ x ∈ m.support, MvPolynomial.X x ^ m x := by
    conv_lhs => rw [p.as_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
  rw [h1, map_sum]
  refine ⟨∑ m ∈ p.support, MvPolynomial.C (p.coeff m) *
      ∏ x ∈ m.support, (if h : x = a then (1 : MvPolynomial {y : α // y ≠ a} F)
        else MvPolynomial.X ⟨x, h⟩ ^ m x), ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [map_mul, map_mul, splitVarEquiv_C, map_prod, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun x hx => ?_
  have hxa : x ≠ a := by
    intro heq; subst heq
    exact (Finsupp.mem_support_iff.mp hx) (hp m hm)
  simp only [hxa, ↓reduceDIte, map_pow, splitVarEquiv_X_ne hxa]

private theorem splitVarEquiv_rename_subtype {α F : Type*} [DecidableEq α] [CommRing F]
    (a : α) (q : MvPolynomial {x : α // x ≠ a} F) :
    splitVarEquiv a (MvPolynomial.rename Subtype.val q) = Polynomial.C q := by
  induction q using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.rename_C, splitVarEquiv_C]
  | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | mul_X p₁ x ih =>
    rw [map_mul, map_mul, map_mul, ih, MvPolynomial.rename_X, splitVarEquiv_X_ne x.property]

private theorem mem_support_zero_of_splitVarEquiv_eq_C {α F : Type*} [DecidableEq α] [CommRing F]
    {a : α} {p : MvPolynomial α F} {q : MvPolynomial {x : α // x ≠ a} F}
    (h : splitVarEquiv a p = Polynomial.C q) :
    ∀ m ∈ p.support, m a = 0 := by
  have hp_eq : p = MvPolynomial.rename Subtype.val q :=
    (splitVarEquiv a).injective (h.trans (splitVarEquiv_rename_subtype a q).symm)
  rw [hp_eq]
  intro m hm
  by_contra hma
  have hcoeff : (MvPolynomial.rename Subtype.val q).coeff m = 0 := by
    rw [MvPolynomial.coeff_rename_eq_zero]
    intro d hd
    have h0 : Finsupp.mapDomain Subtype.val d a = 0 := by
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨y, hy⟩; exact y.property hy
    have hval := congrFun (congrArg DFunLike.coe hd) a
    exact (hma (hval.symm.trans h0)).elim
  exact MvPolynomial.mem_support_iff.mp hm hcoeff

/-- If $p \in F[\mathbf{x}]$ is irreducible and $f : \alpha \hookrightarrow \beta$ is injective,
then $\mathrm{rename}_f(p)$ is irreducible in $F[\mathbf{y}]$. -/
public theorem irreducible_rename_of_injective {α β F : Type*} [Field F]
    {f : α → β} (hf : Function.Injective f) {p : MvPolynomial α F} (hp : Irreducible p) :
    Irreducible (MvPolynomial.rename f p) := by
  classical
  let π : MvPolynomial β F →ₐ[F] MvPolynomial α F :=
    MvPolynomial.aeval fun y =>
      if h : ∃ x : α, f x = y then MvPolynomial.X h.choose else 0
  have hπ_rename : ∀ q : MvPolynomial α F, π (MvPolynomial.rename f q) = q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [π]
    | add q₁ q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | mul_X q₁ x ih =>
      rw [map_mul, map_mul, ih, MvPolynomial.rename_X]
      have hex : ∃ x' : α, f x' = f x := ⟨x, rfl⟩
      simp only [π, MvPolynomial.aeval_X, hex, ↓reduceDIte]
      rw [hf hex.choose_spec]
  refine ⟨fun hu => ?_, ?_⟩
  · have hu' := hu.map π
    rw [hπ_rename] at hu'
    exact hp.not_isUnit hu'
  intro a b hab
  have ha0 : a ≠ 0 := fun h => by
    rw [h, zero_mul] at hab
    exact hp.ne_zero (by have := congrArg π hab; simpa [hπ_rename] using this)
  have hb0 : b ≠ 0 := fun h => by
    rw [h, mul_zero] at hab
    exact hp.ne_zero (by have := congrArg π hab; simpa [hπ_rename] using this)
  have hno_extra : ∀ (y : β), (y ∉ Set.range f) →
      ∀ m ∈ (MvPolynomial.rename f p).support, m y = 0 := by
    intro y hy m hm
    by_contra hmy
    have hcoeff : (MvPolynomial.rename f p).coeff m = 0 := by
      rw [MvPolynomial.coeff_rename_eq_zero]
      intro d hd
      have h0 : Finsupp.mapDomain f d y = 0 := Finsupp.mapDomain_of_notMem_range d y hy
      have hval := congrFun (congrArg DFunLike.coe hd) y
      exact (hmy (hval.symm.trans h0)).elim
    exact MvPolynomial.mem_support_iff.mp hm hcoeff
  have hdeg0 : ∀ y : β, y ∉ Set.range f →
      (∀ m ∈ a.support, m y = 0) ∧ (∀ m ∈ b.support, m y = 0) := by
    intro y hy
    obtain ⟨p', hp'⟩ := splitVarEquiv_eq_C_of_not_mem (a := y) (hno_extra y hy)
    have hmul : splitVarEquiv y a * splitVarEquiv y b = Polynomial.C p' := by
      rw [← map_mul, ← hab, hp']
    have ha_ne : splitVarEquiv y a ≠ 0 :=
      fun h => ha0 ((splitVarEquiv y).injective (by simpa using h))
    have hb_ne : splitVarEquiv y b ≠ 0 :=
      fun h => hb0 ((splitVarEquiv y).injective (by simpa using h))
    have hdeg_sum := Polynomial.natDegree_mul ha_ne hb_ne
    rw [hmul, Polynomial.natDegree_C] at hdeg_sum
    have hda : (splitVarEquiv y a).natDegree = 0 := by omega
    have hdb : (splitVarEquiv y b).natDegree = 0 := by omega
    rw [Polynomial.natDegree_eq_zero] at hda hdb
    rcases hda with ⟨qa, hqa⟩
    rcases hdb with ⟨qb, hqb⟩
    exact ⟨mem_support_zero_of_splitVarEquiv_eq_C hqa.symm,
           mem_support_zero_of_splitVarEquiv_eq_C hqb.symm⟩
  have hrename_π : ∀ q : MvPolynomial β F,
      (∀ y ∉ Set.range f, ∀ m ∈ q.support, m y = 0) → MvPolynomial.rename f (π q) = q := by
    intro q hq
    conv_rhs => rw [q.as_sum]
    conv_lhs => rw [q.as_sum]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
    simp only [map_mul, map_prod, map_pow, π, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.rename_C]
    congr 1
    refine Finset.prod_congr rfl fun y hy => ?_
    have hy_mem : y ∈ Set.range f := by
      by_contra hy_not
      exact (Finsupp.mem_support_iff.mp hy) (hq y hy_not m hm)
    simp only [MvPolynomial.aeval_X, Set.mem_range.mp hy_mem, ↓reduceDIte, MvPolynomial.rename_X]
    rw [(Set.mem_range.mp hy_mem).choose_spec]
  have ha_eq : MvPolynomial.rename f (π a) = a :=
    hrename_π a fun y hy => (hdeg0 y hy).1
  have hb_eq : MvPolynomial.rename f (π b) = b :=
    hrename_π b fun y hy => (hdeg0 y hy).2
  have hp_fac : p = π a * π b := by
    have := congrArg π hab
    simpa [hπ_rename, map_mul] using this
  rcases hp.isUnit_or_isUnit hp_fac with hu | hu
  · left; rw [← ha_eq]; exact hu.map (MvPolynomial.rename f)
  · right; rw [← hb_eq]; exact hu.map (MvPolynomial.rename f)

/-- **Determinant Irreducibility**: For every $w \ge 1$ and every field $F$,
$\mathrm{Det}_w = \det(X) \in F[X_{i,j}]$ is irreducible. -/
public theorem irreducible_detPoly {w : ℕ} {F : Type*} [Field F] (hw : 1 ≤ w) :
    Irreducible (detPoly w F) := by
  induction w with
  | zero => omega
  | succ w ih =>
    cases w with
    | zero =>
      let z : Fin 1 × Fin 1 := (⟨0, by omega⟩, ⟨0, by omega⟩)
      have h1 : detPoly 1 F = MvPolynomial.X z := by
        simp [detPoly, detSymbolicMatrix, z]
      rw [h1]
      have hX_ne : (MvPolynomial.X z : MvPolynomial (Fin 1 × Fin 1) F) ≠ 0 :=
        MvPolynomial.X_ne_zero _
      refine ⟨fun hu => ?_, fun a b hab => ?_⟩
      · rcases isUnit_iff_exists_inv.mp hu with ⟨v, hv⟩
        have hev := congrArg (MvPolynomial.eval (fun _ : Fin 1 × Fin 1 => (0 : F))) hv
        simp at hev
      · have ha0 : a ≠ 0 := fun h => by rw [h, zero_mul] at hab; exact hX_ne hab
        have hb0 : b ≠ 0 := fun h => by rw [h, mul_zero] at hab; exact hX_ne hab
        have hmul := congrArg (splitVarEquiv z) hab
        rw [map_mul, splitVarEquiv_X_self] at hmul
        have hdeg := Polynomial.natDegree_mul
          (fun h => ha0 ((splitVarEquiv z).injective (by rw [map_zero]; exact h)))
          (fun h => hb0 ((splitVarEquiv z).injective (by rw [map_zero]; exact h)))
        rw [← hmul, Polynomial.natDegree_X] at hdeg
        have hcases : (splitVarEquiv z a).natDegree = 0 ∨ (splitVarEquiv z b).natDegree = 0 := by
          omega
        have hunit_of_deg0 : ∀ q : MvPolynomial (Fin 1 × Fin 1) F, q ≠ 0 →
            (splitVarEquiv z q).natDegree = 0 → IsUnit q := by
          intro q hq0 hqdeg
          rcases Polynomial.natDegree_eq_zero.mp hqdeg with ⟨c, hc⟩
          have hsupp : ∀ m ∈ q.support, m z = 0 := mem_support_zero_of_splitVarEquiv_eq_C hc.symm
          have hqC : q = MvPolynomial.C (q.coeff 0) := by
            ext m
            by_cases hm : m = 0
            · subst hm; simp
            · simp only [MvPolynomial.coeff_C, Ne.symm hm, ↓reduceIte]
              by_contra hne
              have hm_supp := MvPolynomial.mem_support_iff.mpr hne
              have hmz := hsupp m hm_supp
              apply hm; ext ⟨i, j⟩
              have hi : i = ⟨0, by omega⟩ := Subsingleton.elim _ _
              have hj : j = ⟨0, by omega⟩ := Subsingleton.elim _ _
              rw [hi, hj]; exact hmz
          rw [hqC]
          have hc0' : q.coeff 0 ≠ 0 := fun h => hq0 (by rw [hqC, h, map_zero])
          exact (isUnit_iff_ne_zero.mpr hc0').map MvPolynomial.C
        rcases hcases with hda | hdb
        · exact Or.inl (hunit_of_deg0 a ha0 hda)
        · exact Or.inr (hunit_of_deg0 b hb0 hdb)
    | succ w =>
      have ih' : Irreducible (detPoly (w + 1) F) := ih (by omega)
      let z0 : Fin (w + 2) := 0
      let x0 : Fin (w + 2) × Fin (w + 2) := (z0, z0)
      let fSub : Fin (w + 1) × Fin (w + 1) → {p : Fin (w + 2) × Fin (w + 2) // p ≠ x0} :=
        fun p => ⟨(p.1.succ, p.2.succ), fun h => Fin.succ_ne_zero _ (congrArg Prod.fst h)⟩
      have hfSub_inj : Function.Injective fSub := by
        intro p q h
        have h' := congrArg Subtype.val h
        exact Prod.ext (Fin.succ_injective _ (congrArg Prod.fst h'))
          (Fin.succ_injective _ (congrArg Prod.snd h'))
      let M0 : MvPolynomial (Fin (w + 2) × Fin (w + 2)) F :=
        ((detSymbolicMatrix (w + 2) F).submatrix Fin.succ Fin.succ).det
      let M0' : MvPolynomial {p : Fin (w + 2) × Fin (w + 2) // p ≠ x0} F :=
        MvPolynomial.rename fSub (detPoly (w + 1) F)
      have hM0_split : splitVarEquiv x0 M0 = Polynomial.C M0' := by
        have hM0_ren : M0 = MvPolynomial.rename (fun p : Fin (w + 1) × Fin (w + 1) =>
            (p.1.succ, p.2.succ)) (detPoly (w + 1) F) := by
          simp only [M0, detPoly]
          rw [← AlgHom.coe_toRingHom, RingHom.map_det]
          congr 1; apply Matrix.ext; intro i j
          simp [detSymbolicMatrix, MvPolynomial.rename_X]
        rw [hM0_ren]
        have hcomp : ∀ q : MvPolynomial (Fin (w + 1) × Fin (w + 1)) F,
            splitVarEquiv x0 (MvPolynomial.rename (fun p => (p.1.succ, p.2.succ)) q) =
              Polynomial.C (MvPolynomial.rename fSub q) := by
          intro q
          induction q using MvPolynomial.induction_on with
          | C c =>
            rw [MvPolynomial.rename_C, MvPolynomial.rename_C, splitVarEquiv_C]
          | add q₁ q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
          | mul_X q₁ p ihq =>
            rw [map_mul, map_mul, map_mul, map_mul, ihq, MvPolynomial.rename_X,
              MvPolynomial.rename_X, splitVarEquiv_X_ne (fSub p).property]
        exact hcomp (detPoly (w + 1) F)
      let R : MvPolynomial (Fin (w + 2) × Fin (w + 2)) F :=
        ∑ j : Fin (w + 1), (-1 : MvPolynomial _ F) ^ (j.succ : ℕ) *
          MvPolynomial.X (z0, j.succ) *
          ((detSymbolicMatrix (w + 2) F).submatrix Fin.succ j.succ.succAbove).det
      have hdet_split : detPoly (w + 2) F = MvPolynomial.X x0 * M0 + R := by
        rw [detPoly, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, detSymbolicMatrix,
          Matrix.of_apply, z0, x0, M0, R]
      have hR_split : ∃ R' : MvPolynomial {p : Fin (w + 2) × Fin (w + 2) // p ≠ x0} F,
          splitVarEquiv x0 R = Polynomial.C R' := by
        have hR_supp : ∀ m ∈ R.support, m x0 = 0 := by
          have hsub_ne : ∀ (j : Fin (w + 1)),
              ∀ m ∈ ((detSymbolicMatrix (w + 2) F).submatrix
                Fin.succ j.succ.succAbove).det.support, m x0 = 0 := by
            intro j; rw [Matrix.det_apply]
            have hsum_supp : ∀ (s : Finset (Equiv.Perm (Fin (w + 1)))),
                ∀ m ∈ (∑ σ ∈ s, Equiv.Perm.sign σ •
                  ∏ i : Fin (w + 1), MvPolynomial.X ((σ i).succ, j.succ.succAbove i) :
                  MvPolynomial (Fin (w + 2) × Fin (w + 2)) F).support, m x0 = 0 := by
              classical
              intro s
              induction s using Finset.induction with
              | empty => intro m hm; simp at hm
              | insert σ s hσ ihs =>
                intro m hm; rw [Finset.sum_insert hσ] at hm
                rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
                · have h1' : m ∈ (∏ i : Fin (w + 1),
                      (MvPolynomial.X ((σ i).succ, j.succ.succAbove i) :
                        MvPolynomial (Fin (w + 2) × Fin (w + 2)) F)).support := by
                    rw [MvPolynomial.mem_support_iff] at h1 ⊢
                    intro h0; exact h1 (by simp [h0])
                  have hprod_eq : (∏ i : Fin (w + 1),
                      (MvPolynomial.X ((σ i).succ, j.succ.succAbove i) :
                        MvPolynomial (Fin (w + 2) × Fin (w + 2)) F)) =
                      MvPolynomial.monomial
                        (∑ i : Fin (w + 1), Finsupp.single ((σ i).succ, j.succ.succAbove i) 1)
                        1 := by
                    have : ∀ (t : Finset (Fin (w + 1))),
                        (∏ i ∈ t, (MvPolynomial.X ((σ i).succ, j.succ.succAbove i) :
                          MvPolynomial (Fin (w + 2) × Fin (w + 2)) F)) =
                        MvPolynomial.monomial
                          (∑ i ∈ t, Finsupp.single ((σ i).succ, j.succ.succAbove i) 1) 1 := by
                      intro t; induction t using Finset.induction with
                      | empty => simp [MvPolynomial.monomial_zero']
                      | insert a t ha iht =>
                        rw [Finset.prod_insert ha, Finset.sum_insert ha, iht, MvPolynomial.X,
                          MvPolynomial.monomial_mul_monomial, one_mul]
                    exact this Finset.univ
                  rw [hprod_eq] at h1'
                  have hm_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h1')
                  subst hm_eq
                  have hzero : ∀ s : Finset (Fin (w + 1)),
                      (∑ i ∈ s, Finsupp.single ((σ i).succ, j.succ.succAbove i) 1) x0 = 0 := by
                    intro s; induction s using Finset.induction with
                    | empty => simp
                    | insert a s ha ih =>
                      rw [Finset.sum_insert ha, Finsupp.add_apply, ih, add_zero,
                        Finsupp.single_apply]
                      have hne : ((σ a).succ, j.succ.succAbove a) ≠ x0 := fun h =>
                        Fin.succ_ne_zero (σ a) (congrArg Prod.fst h)
                      simp [hne]
                  exact hzero Finset.univ
                · exact ihs m h2
            simpa [detSymbolicMatrix] using hsum_supp Finset.univ
          have hR_ind : ∀ (s : Finset (Fin (w + 1))),
              ∀ m ∈ (∑ j ∈ s, (-1 : MvPolynomial _ F) ^ (j.succ : ℕ) *
                MvPolynomial.X (z0, j.succ) *
                ((detSymbolicMatrix (w + 2) F).submatrix Fin.succ j.succ.succAbove).det).support,
                m x0 = 0 := by
            classical
            intro s
            induction s using Finset.induction with
            | empty => intro m hm; simp at hm
            | insert j s hj ihs =>
              intro m hm; rw [Finset.sum_insert hj] at hm
              rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
              · rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ h1) with
                  ⟨m₁, hm₁, m₂, hm₂, rfl⟩
                have hm₂0 : m₂ x0 = 0 := hsub_ne j m₂ hm₂
                have hterm : (-1 : MvPolynomial (Fin (w + 2) × Fin (w + 2)) F) ^ (j.succ : ℕ) *
                    MvPolynomial.X (z0, j.succ) =
                    MvPolynomial.monomial (Finsupp.single (z0, j.succ) 1)
                      ((-1 : F) ^ (j.succ : ℕ)) := by
                  rw [show (-1 : MvPolynomial (Fin (w + 2) × Fin (w + 2)) F) =
                    MvPolynomial.C (-1) by simp, ← map_pow, MvPolynomial.X,
                    ← MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
                rw [hterm] at hm₁
                have hm₁_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm₁)
                subst hm₁_eq
                have hne : (z0, j.succ) ≠ x0 := fun h => Fin.succ_ne_zero j (congrArg Prod.snd h)
                simp [hne, hm₂0]
              · exact ihs m h2
          exact hR_ind Finset.univ
        exact splitVarEquiv_eq_C_of_not_mem hR_supp
      rcases hR_split with ⟨R', hR'⟩
      have hM0'_irred : Irreducible M0' := irreducible_rename_of_injective hfSub_inj ih'
      have hsplit_all : splitVarEquiv x0 (detPoly (w + 2) F) =
          Polynomial.C M0' * Polynomial.X + Polynomial.C R' := by
        rw [hdet_split, map_add, map_mul, splitVarEquiv_X_self, hM0_split, hR', mul_comm]
      have hdeg1 : (splitVarEquiv x0 (detPoly (w + 2) F)).natDegree = 1 := by
        rw [hsplit_all]
        have hlt : (Polynomial.C R').natDegree < (Polynomial.C M0' * Polynomial.X).natDegree := by
          rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X _ hM0'_irred.ne_zero]
          exact Nat.zero_lt_one
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
          Polynomial.natDegree_C_mul_X _ hM0'_irred.ne_zero]
      refine ⟨fun hu => ?_, fun a b hab => ?_⟩
      · have hu' := hu.map (splitVarEquiv x0)
        rcases Polynomial.isUnit_iff.mp hu' with ⟨c, _, hc⟩
        have h0 : (splitVarEquiv x0 (detPoly (w + 2) F)).natDegree = 0 := by
          rw [← hc, Polynomial.natDegree_C]
        omega
      · have hab' := congrArg (splitVarEquiv x0) hab
        rw [map_mul] at hab'
        have ha0 : splitVarEquiv x0 a ≠ 0 := fun h => by
          rw [h, zero_mul] at hab'
          rw [hab', Polynomial.natDegree_zero] at hdeg1; omega
        have hb0 : splitVarEquiv x0 b ≠ 0 := fun h => by
          rw [h, mul_zero] at hab'
          rw [hab', Polynomial.natDegree_zero] at hdeg1; omega
        have hdeg_sum := Polynomial.natDegree_mul ha0 hb0
        rw [← hab', hdeg1] at hdeg_sum
        have hcase : ∀ (f g : MvPolynomial (Fin (w + 2) × Fin (w + 2)) F),
            detPoly (w + 2) F = f * g →
            (splitVarEquiv x0 g).natDegree = 0 → IsUnit g := by
          intro f g hfg hg0
          rcases Polynomial.natDegree_eq_zero.mp hg0 with ⟨g₀, hg₀⟩
          have hfdeg : (splitVarEquiv x0 f).natDegree = 1 := by
            have h1 := congrArg (splitVarEquiv x0) hfg
            rw [map_mul] at h1
            have hf0 : splitVarEquiv x0 f ≠ 0 := fun h => by
              rw [h, zero_mul] at h1; rw [h1, Polynomial.natDegree_zero] at hdeg1; omega
            have hg0' : splitVarEquiv x0 g ≠ 0 := fun h => by
              rw [h, mul_zero] at h1; rw [h1, Polynomial.natDegree_zero] at hdeg1; omega
            have hm := Polynomial.natDegree_mul hf0 hg0'
            rw [← h1, hdeg1, hg0, add_zero] at hm
            exact hm.symm
          have hfg' := congrArg (splitVarEquiv x0) hfg
          rw [hsplit_all, map_mul, ← hg₀] at hfg'
          have hc1 : M0' = (splitVarEquiv x0 f).coeff 1 * g₀ := by
            have h := congrArg (fun p => p.coeff 1) hfg'
            simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
              Polynomial.coeff_C, Polynomial.coeff_mul_C] using h
          have hc0 : R' = (splitVarEquiv x0 f).coeff 0 * g₀ := by
            have h := congrArg (fun p => p.coeff 0) hfg'
            simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
              Polynomial.coeff_C, Polynomial.coeff_mul_C] using h
          rcases hM0'_irred.isUnit_or_isUnit hc1 with hu1 | hu2
          · exfalso
            have hM0_dvd_R' : M0' ∣ R' := by
              rcases isUnit_iff_exists_inv.mp hu1 with ⟨u, hu⟩
              refine ⟨(splitVarEquiv x0 f).coeff 0 * u, ?_⟩
              calc R' = (splitVarEquiv x0 f).coeff 0 * g₀ := hc0
                _ = ((splitVarEquiv x0 f).coeff 1 * u) * ((splitVarEquiv x0 f).coeff 0 * g₀) := by
                    rw [hu, one_mul]
                _ = ((splitVarEquiv x0 f).coeff 1 * g₀) * ((splitVarEquiv x0 f).coeff 0 * u) := by
                    ring
                _ = M0' * ((splitVarEquiv x0 f).coeff 0 * u) := by rw [← hc1]
            -- Evaluate at the `(0 1)` transposition matrix `A₀`: `M0'(A₀) = 0`, `R'(A₀) = -1 ≠ 0`!
            let A₀ : Matrix (Fin (w + 2)) (Fin (w + 2)) F :=
              Matrix.of fun i j =>
                if i.val = 0 then (if j.val = 1 then 1 else 0)
                else if i.val = 1 then (if j.val = 0 then 1 else 0)
                else if i = j then 1 else 0
            let ev : MvPolynomial {p : Fin (w + 2) × Fin (w + 2) // p ≠ x0} F →+* F :=
              MvPolynomial.eval fun p => A₀ p.val.1 p.val.2
            have hev_full : ∀ q : MvPolynomial (Fin (w + 2) × Fin (w + 2)) F,
                ∀ q' : MvPolynomial {p : Fin (w + 2) × Fin (w + 2) // p ≠ x0} F,
                splitVarEquiv x0 q = Polynomial.C q' →
                MvPolynomial.eval (fun p => A₀ p.1 p.2) q = ev q' := by
              intro q q' hq'
              have hq_eq : q = MvPolynomial.rename Subtype.val q' :=
                (splitVarEquiv x0).injective (hq'.trans (splitVarEquiv_rename_subtype x0 q').symm)
              rw [hq_eq, MvPolynomial.eval_rename]; rfl
            have hM0_ev : ev M0' = 0 := by
              rw [← hev_full M0 M0' hM0_split]
              have hdetM : MvPolynomial.eval (fun p => A₀ p.1 p.2) M0 =
                  (A₀.submatrix Fin.succ Fin.succ).det := by
                simp only [M0, RingHom.map_det]
                congr 1; apply Matrix.ext; intro i j; simp [detSymbolicMatrix]
              rw [hdetM]
              apply Matrix.det_eq_zero_of_row_eq_zero ⟨0, by omega⟩
              intro j
              simp [A₀]
            have hR_ev : ev R' = (-1 : F) := by
              rw [← hev_full R R' hR']
              have hdet_ev : MvPolynomial.eval (fun p => A₀ p.1 p.2) (detPoly (w + 2) F) =
                  A₀.det := by
                simp only [detPoly, RingHom.map_det]
                congr 1; apply Matrix.ext; intro i j; simp [detSymbolicMatrix]
              have hA0_det : A₀.det = (-1 : F) := by
                let i0 : Fin (w + 2) := ⟨0, by omega⟩
                let i1 : Fin (w + 2) := ⟨1, by omega⟩
                have hi01 : i0 ≠ i1 := fun h => by
                  have := congrArg Fin.val h; simp [i0, i1] at this
                let τ : Equiv.Perm (Fin (w + 2)) := Equiv.swap i0 i1
                have hA0_eq : ∀ i j : Fin (w + 2), A₀ i j = if i = τ j then 1 else 0 := by
                  intro i j
                  simp only [A₀, Matrix.of_apply, τ, Equiv.swap_apply_def, Fin.ext_iff, i0, i1]
                  by_cases hi0 : i.val = 0 <;> by_cases hi1 : i.val = 1 <;>
                    by_cases hj0 : j.val = 0 <;> by_cases hj1 : j.val = 1 <;>
                    simp [hi0, hi1, hj0, hj1] <;> omega
                rw [Matrix.det_apply, Finset.sum_eq_single τ]
                · have hprod1 : (∏ j : Fin (w + 2), A₀ (τ j) j) = 1 :=
                    Finset.prod_eq_one fun j _ => by rw [hA0_eq]; simp
                  rw [hprod1, Equiv.Perm.sign_swap hi01]; simp
                · intro σ _ hστ
                  obtain ⟨j, hj⟩ : ∃ j : Fin (w + 2), σ j ≠ τ j := by
                    by_contra hall; push Not at hall; exact hστ (Equiv.ext hall)
                  have hprod0 : (∏ i : Fin (w + 2), A₀ (σ i) i) = 0 :=
                    Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hA0_eq]; simp [hj])
                  rw [hprod0, smul_zero]
                · intro h; exact (h (Finset.mem_univ _)).elim
              have hsplit_ev := congrArg (MvPolynomial.eval (fun p => A₀ p.1 p.2)) hdet_split
              rw [hdet_ev, hA0_det, map_add, map_mul, MvPolynomial.eval_X] at hsplit_ev
              have hA0_00 : A₀ z0 z0 = 0 := by simp [A₀, z0]
              simpa [x0, hA0_00] using hsplit_ev.symm
            rcases hM0_dvd_R' with ⟨q, hq⟩
            have := congrArg ev hq
            rw [map_mul, hM0_ev, zero_mul, hR_ev] at this
            exact neg_ne_zero.mpr one_ne_zero this
          · have hu_poly : IsUnit (Polynomial.C g₀) := hu2.map Polynomial.C
            rw [hg₀] at hu_poly
            exact (AlgEquiv.symm_apply_apply (splitVarEquiv x0) g) ▸
              hu_poly.map (splitVarEquiv x0).symm
        rcases (show (splitVarEquiv x0 a).natDegree = 0 ∨ (splitVarEquiv x0 b).natDegree = 0 by
            omega) with hda | hdb
        · exact Or.inl (hcase b a (hab.trans (mul_comm a b)) hda)
        · exact Or.inr (hcase a b hab hdb)

/-! ### Part 2: Frobenius's Determinant Symmetry Theorem -/

/-- A matrix has rank $\le 1$ iff it is an outer product $u v^T$. -/
@[expose] public def IsRankLeOne {w : ℕ} {F : Type*} [CommRing F]
    (A : Matrix (Fin w) (Fin w) F) : Prop :=
  ∃ u v : Fin w → F, A = Matrix.of fun i j => u i * v j

public theorem isRankLeOne_iff_minor2_eq_zero {w : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin w) (Fin w) F) :
    IsRankLeOne A ↔ ∀ i₁ i₂ j₁ j₂ : Fin w, A i₁ j₁ * A i₂ j₂ = A i₁ j₂ * A i₂ j₁ := by
  constructor
  · rintro ⟨u, v, rfl⟩ i₁ i₂ j₁ j₂; simp only [Matrix.of_apply]; ring
  · intro h
    by_cases hA : A = 0
    · subst hA; exact ⟨0, 0, by ext i j; simp⟩
    · have hex : ∃ i₀ j₀ : Fin w, A i₀ j₀ ≠ 0 := by
        by_contra hall; push Not at hall
        exact hA (Matrix.ext fun i j => hall i j)
      rcases hex with ⟨i₀, j₀, hne⟩
      refine ⟨fun i => A i j₀, fun j => (A i₀ j₀)⁻¹ * A i₀ j, ?_⟩
      apply Matrix.ext; intro i j
      simp only [Matrix.of_apply]
      have hm := h i i₀ j j₀
      calc A i j = (A i j * A i₀ j₀) * (A i₀ j₀)⁻¹ := by field_simp [hne]
        _ = (A i j₀ * A i₀ j) * (A i₀ j₀)⁻¹ := by rw [hm]
        _ = A i j₀ * ((A i₀ j₀)⁻¹ * A i₀ j) := by ring

private lemma coeff_finset_sum {ι F : Type*} [Semiring F] (s : Finset ι) (f : ι → Polynomial F)
    (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma coeff_units_int_smul {F : Type*} [Ring F] (u : ℤˣ) (p : Polynomial F) (n : ℕ) :
    (u • p).coeff n = (u : F) * p.coeff n := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Rank $\le 1$ is characterized over ANY field $F$ (including $\mathbb{F}_2$) by the condition
that $\deg_T \det(T A + B) \le 1$ for all $B \in \mathcal{M}_w(F)$. -/
public theorem isRankLeOne_iff_det_natDegree_le_one {w : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin w) (Fin w) F) :
    IsRankLeOne A ↔ ∀ B : Matrix (Fin w) (Fin w) F,
      ((Polynomial.X : Polynomial F) • A.map Polynomial.C +
        B.map Polynomial.C).det.natDegree ≤ 1 := by
  constructor
  · rintro ⟨u, v, rfl⟩ B
    by_cases hu : u = 0
    · subst hu
      have h0 : (Polynomial.X : Polynomial F) •
          (Matrix.of fun i j : Fin w => (0 : Fin w → F) i * v j).map Polynomial.C +
          B.map Polynomial.C = (Polynomial.C (R := F)).mapMatrix B := by
        apply Matrix.ext; intro i j; simp
      rw [h0, ← RingHom.map_det, Polynomial.natDegree_C]; exact Nat.zero_le 1
    · have hex : ∃ i₀ : Fin w, u i₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hu (funext hall)
      rcases hex with ⟨i₀, hi₀⟩
      let M : Matrix (Fin w) (Fin w) (Polynomial F) :=
        (Polynomial.X : Polynomial F) • (Matrix.of fun i j => u i * v j).map Polynomial.C +
          B.map Polynomial.C
      let M' : Matrix (Fin w) (Fin w) (Polynomial F) :=
        Matrix.of fun i j =>
          if i = i₀ then M i₀ j
          else Polynomial.C (B i j - (u i * (u i₀)⁻¹) * B i₀ j)
      have hdet_eq : M.det = M'.det := by
        have hstep : ∀ (s : Finset (Fin w)), i₀ ∉ s →
            (Matrix.of fun i j =>
              if i ∈ s then Polynomial.C (B i j - (u i * (u i₀)⁻¹) * B i₀ j)
              else M i j).det = M.det := by
          classical
          intro s
          induction s using Finset.induction with
          | empty => intro _; simp only [Finset.notMem_empty, ↓reduceIte]; rfl
          | insert a s ha ih =>
            intro hi₀_not
            have ha_ne : a ≠ i₀ := fun h => hi₀_not (h ▸ Finset.mem_insert_self a s)
            have hi₀_not_s : i₀ ∉ s := fun h => hi₀_not (Finset.mem_insert_of_mem h)
            let N : Matrix (Fin w) (Fin w) (Polynomial F) :=
              Matrix.of fun i j =>
                if i ∈ s then Polynomial.C (B i j - (u i * (u i₀)⁻¹) * B i₀ j)
                else M i j
            have hupd : (Matrix.of fun i j =>
                if i ∈ insert a s then Polynomial.C (B i j - (u i * (u i₀)⁻¹) * B i₀ j)
                else M i j) =
                N.updateRow a (N a + Polynomial.C (-(u a * (u i₀)⁻¹)) • N i₀) := by
              apply Matrix.ext; intro i j
              by_cases hia : i = a
              · subst hia
                simp only [Matrix.of_apply, Finset.mem_insert_self, ↓reduceIte,
                  Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, N, ha,
                  hi₀_not_s, M, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply]
                have hc : Polynomial.C (-(u i * (u i₀)⁻¹)) *
                    (Polynomial.X * Polynomial.C (u i₀ * v j)) =
                    -(Polynomial.X * Polynomial.C (u i * v j)) := by
                  rw [← mul_assoc, mul_comm (Polynomial.C _), mul_assoc, ← Polynomial.C_mul]
                  have : -(u i * (u i₀)⁻¹) * (u i₀ * v j) = -(u i * v j) := by field_simp [hi₀]
                  rw [this, Polynomial.C_neg, mul_neg]
                rw [mul_add, hc, ← Polynomial.C_mul]
                simp [map_sub, map_mul, map_neg]; ring
              · simp [Finset.mem_insert, hia, N]
            rw [hupd, Matrix.det_updateRow_add_smul_self N ha_ne, ih hi₀_not_s]
        have hfull := hstep (Finset.univ.erase i₀) (Finset.notMem_erase i₀ _)
        rw [← hfull]
        congr 1; apply Matrix.ext; intro i j
        by_cases h : i = i₀ <;> simp [M', h]
      rw [hdet_eq, Matrix.det_apply]
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le 1, fun σ _ => ?_⟩
      have hsign_le : (Equiv.Perm.sign σ • ∏ i : Fin w, M' (σ i) i).natDegree ≤
          (∏ i : Fin w, M' (σ i) i).natDegree := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      refine hsign_le.trans ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (σ.symm i₀))]
      refine (Polynomial.natDegree_mul_le).trans ?_
      have hhead : (M' (σ (σ.symm i₀)) (σ.symm i₀)).natDegree ≤ 1 := by
        simp only [Equiv.apply_symm_apply, M', Matrix.of_apply, ↓reduceIte, M, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
        refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_X, Polynomial.natDegree_C]
      have htail : (∏ i ∈ Finset.univ.erase (σ.symm i₀), M' (σ i) i).natDegree = 0 := by
        have hC : ∃ c : F,
            (∏ i ∈ Finset.univ.erase (σ.symm i₀), M' (σ i) i) = Polynomial.C c := by
          refine ⟨∏ i ∈ Finset.univ.erase (σ.symm i₀),
            (B (σ i) i - (u (σ i) * (u i₀)⁻¹) * B i₀ i), ?_⟩
          rw [map_prod]; refine Finset.prod_congr rfl fun i hi => ?_
          have hne : σ i ≠ i₀ := fun h =>
            (Finset.mem_erase.mp hi).1 (σ.injective (by simpa using h))
          simp [M', hne]
        rcases hC with ⟨c, hc⟩; rw [hc, Polynomial.natDegree_C]
      omega
  · intro hdeg
    rw [isRankLeOne_iff_minor2_eq_zero]
    by_contra hall
    push Not at hall
    rcases hall with ⟨r₀, r₁, c₀, c₁, hdet2⟩
    have hr : r₀ ≠ r₁ := fun h => by subst h; apply hdet2; ring
    have hc : c₀ ≠ c₁ := fun h => by subst h; apply hdet2; ring
    have hcard : Fintype.card {i : Fin w // i ≠ r₀ ∧ i ≠ r₁} =
        Fintype.card {j : Fin w // j ≠ c₀ ∧ j ≠ c₁} := by
      have hpair : ∀ x y : Fin w, x ≠ y → Fintype.card {i : Fin w // i ≠ x ∧ i ≠ y} + 2 = w := by
        intro x y hxy
        have hcompl := Fintype.card_subtype_compl (fun i : Fin w => i ≠ x ∧ i ≠ y)
        have hle := Fintype.card_subtype_le (fun i : Fin w => i ≠ x ∧ i ≠ y)
        rw [Fintype.card_fin] at hcompl hle
        have h2 : Fintype.card {i : Fin w // ¬(i ≠ x ∧ i ≠ y)} = 2 := by
          have hs : ({i : Fin w | ¬(i ≠ x ∧ i ≠ y)} : Finset (Fin w)) = {x, y} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]; tauto
          rw [Fintype.card_subtype, hs, Finset.card_pair hxy]
        omega
      have h1 := hpair r₀ r₁ hr
      have h2 := hpair c₀ c₁ hc
      omega
    let π : {i : Fin w // i ≠ r₀ ∧ i ≠ r₁} ≃ {j : Fin w // j ≠ c₀ ∧ j ≠ c₁} :=
      Fintype.equivOfCardEq hcard
    let B : Matrix (Fin w) (Fin w) F := Matrix.of fun i j =>
      if h : i ≠ r₀ ∧ i ≠ r₁ then (if j = (π ⟨i, h⟩).val then 1 else 0) else 0
    have hcoeff2 :
        (((Polynomial.X : Polynomial F) • A.map Polynomial.C + B.map Polynomial.C).det).coeff 2 ≠
          0 := by
      rw [← Matrix.det_transpose, Matrix.det_apply, coeff_finset_sum]
      let σ₁ : Equiv.Perm (Fin w) :=
        { toFun := fun i =>
            if h0 : i = r₀ then c₀
            else if h1 : i = r₁ then c₁
            else (π ⟨i, h0, h1⟩).val
          invFun := fun j =>
            if h0 : j = c₀ then r₀
            else if h1 : j = c₁ then r₁
            else (π.symm ⟨j, h0, h1⟩).val
          left_inv := fun i => by
            by_cases h0 : i = r₀
            · subst h0; simp
            · by_cases h1 : i = r₁
              · subst h1; simp [h0, hc.symm]
              · have hp := (π ⟨i, h0, h1⟩).property
                simp [h0, h1, hp.1, hp.2]
          right_inv := fun j => by
            by_cases h0 : j = c₀
            · subst h0; simp
            · by_cases h1 : j = c₁
              · subst h1; simp [h0, hr.symm]
              · have hp := (π.symm ⟨j, h0, h1⟩).property
                simp [h0, h1, hp.1, hp.2] }
      let σ₂ : Equiv.Perm (Fin w) := σ₁ * Equiv.swap r₀ r₁
      have hσ12 : σ₁ ≠ σ₂ := fun h => by
        have := congrArg (fun τ : Equiv.Perm (Fin w) => τ r₀) h
        simp [σ₂, σ₁, Equiv.swap_apply_left, hc] at this
        exact hr this.symm
      have hterm : ∀ σ : Equiv.Perm (Fin w),
          ((Equiv.Perm.sign σ • ∏ i : Fin w,
            (Polynomial.X * Polynomial.C (A i (σ i)) + Polynomial.C (B i (σ i)))).coeff 2) =
          if σ = σ₁ then (Equiv.Perm.sign σ₁ : F) * (A r₀ c₀ * A r₁ c₁)
          else if σ = σ₂ then -(Equiv.Perm.sign σ₁ : F) * (A r₀ c₁ * A r₁ c₀)
          else 0 := by
        intro σ
        rw [coeff_units_int_smul]
        have hr0_in : r₀ ∈ (Finset.univ : Finset (Fin w)) := Finset.mem_univ _
        have hr1_in : r₁ ∈ (Finset.univ.erase r₀) :=
          Finset.mem_erase.mpr ⟨hr.symm, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase _ _ hr0_in, ← Finset.mul_prod_erase _ _ hr1_in]
        have hBr0 : B r₀ (σ r₀) = 0 := by simp [B]
        have hBr1 : B r₁ (σ r₁) = 0 := by simp [B]
        rw [hBr0, hBr1, map_zero, add_zero, add_zero]
        have hpull : Polynomial.X * Polynomial.C (A r₀ (σ r₀)) *
            (Polynomial.X * Polynomial.C (A r₁ (σ r₁)) *
              ∏ i ∈ (Finset.univ.erase r₀).erase r₁,
                (Polynomial.X * Polynomial.C (A i (σ i)) + Polynomial.C (B i (σ i)))) =
            Polynomial.X ^ 2 *
              (Polynomial.C (A r₀ (σ r₀) * A r₁ (σ r₁)) *
                ∏ i ∈ (Finset.univ.erase r₀).erase r₁,
                  (Polynomial.X * Polynomial.C (A i (σ i)) + Polynomial.C (B i (σ i)))) := by
          rw [Polynomial.C_mul]; ring
        rw [hpull, Polynomial.coeff_X_pow_mul, Polynomial.coeff_zero_eq_eval_zero,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        have heval0 : (∏ i ∈ (Finset.univ.erase r₀).erase r₁,
            Polynomial.eval 0 (Polynomial.X * Polynomial.C (A i (σ i)) +
              Polynomial.C (B i (σ i)))) =
            ∏ i ∈ (Finset.univ.erase r₀).erase r₁, B i (σ i) :=
          Finset.prod_congr rfl fun i _ => by simp
        rw [heval0]
        by_cases hmatch : ∀ i : Fin w, (h : i ≠ r₀ ∧ i ≠ r₁) → σ i = (π ⟨i, h⟩).val
        · have hprod1 : (∏ i ∈ (Finset.univ.erase r₀).erase r₁, B i (σ i)) = 1 :=
            Finset.prod_eq_one fun i hi => by
              have h1 : i ≠ r₁ := (Finset.mem_erase.mp hi).1
              have h0 : i ≠ r₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
              simp [B, h0, h1, hmatch i ⟨h0, h1⟩]
          rw [hprod1, mul_one]
          have hpair : (σ r₀ = c₀ ∧ σ r₁ = c₁) ∨ (σ r₀ = c₁ ∧ σ r₁ = c₀) := by
            have hmem : ∀ i : Fin w, i = r₀ ∨ i = r₁ → σ i = c₀ ∨ σ i = c₁ := by
              intro i hi; by_contra hnot; push Not at hnot
              let j := π.symm ⟨σ i, hnot.1, hnot.2⟩
              have hj : σ j.val = σ i := by rw [hmatch j.val j.property]; simp [j]
              have hji := σ.injective hj
              rcases hi with rfl | rfl
              · exact j.property.1 hji
              · exact j.property.2 hji
            rcases hmem r₀ (Or.inl rfl) with h0 | h0 <;>
              rcases hmem r₁ (Or.inr rfl) with h1 | h1
            · exact absurd (σ.injective (h0.trans h1.symm)) hr
            · exact Or.inl ⟨h0, h1⟩
            · exact Or.inr ⟨h0, h1⟩
            · exact absurd (σ.injective (h0.trans h1.symm)) hr
          rcases hpair with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · have hσ : σ = σ₁ := by
              ext i; by_cases hi0 : i = r₀
              · subst hi0; simp [σ₁, h0]
              · by_cases hi1 : i = r₁
                · subst hi1; simp [σ₁, hr.symm, h1]
                · simp [σ₁, hi0, hi1, hmatch i ⟨hi0, hi1⟩]
            subst hσ; simp [h0, h1]
          · have hσ : σ = σ₂ := by
              ext i; by_cases hi0 : i = r₀
              · subst hi0; simp [σ₂, σ₁, Equiv.swap_apply_left, hr.symm, h0]
              · by_cases hi1 : i = r₁
                · subst hi1; simp [σ₂, σ₁, Equiv.swap_apply_right, h1]
                · simp [σ₂, σ₁, Equiv.swap_apply_of_ne_of_ne hi0 hi1, hi0, hi1,
                    hmatch i ⟨hi0, hi1⟩]
            subst hσ
            have hsign2 : Equiv.Perm.sign σ₂ = -Equiv.Perm.sign σ₁ := by
              simp [σ₂, map_mul, Equiv.Perm.sign_swap hr]
            simp [hσ12.symm, hsign2, h0, h1]
        · push Not at hmatch; rcases hmatch with ⟨i₀, ⟨hi0, hi1⟩, hne_π⟩
          have hprod0 : (∏ i ∈ (Finset.univ.erase r₀).erase r₁, B i (σ i)) = 0 :=
            Finset.prod_eq_zero
              (Finset.mem_erase.mpr ⟨hi1, Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ _⟩⟩)
              (by simp [B, hi0, hi1, hne_π])
          have hne1 : σ ≠ σ₁ := fun h => hne_π (by rw [h]; simp [σ₁, hi0, hi1])
          have hne2 : σ ≠ σ₂ := fun h => hne_π (by
            rw [h]; simp [σ₂, σ₁, Equiv.swap_apply_of_ne_of_ne hi0 hi1, hi0, hi1])
          simp [hprod0, hne1, hne2]
      have hsum_eq : (∑ σ : Equiv.Perm (Fin w),
          ((Equiv.Perm.sign σ • ∏ i : Fin w,
            (Polynomial.X * Polynomial.C (A i (σ i)) + Polynomial.C (B i (σ i)))).coeff 2)) =
          (Equiv.Perm.sign σ₁ : F) * (A r₀ c₀ * A r₁ c₁ - A r₀ c₁ * A r₁ c₀) := by
        simp_rw [hterm]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σ₁), Finset.sum_eq_single σ₂]
        · simp [hσ12.symm]; ring
        · intro τ hτ hτ2
          have hτ1 : τ ≠ σ₁ := (Finset.mem_erase.mp hτ).1
          simp [hτ1, hτ2]
        · intro h; exact (h (Finset.mem_erase.mpr ⟨hσ12.symm, Finset.mem_univ _⟩)).elim
      have hsimp : (∑ σ : Equiv.Perm (Fin w),
          ((Equiv.Perm.sign σ • ∏ i : Fin w,
            ((Polynomial.X : Polynomial F) • A.map Polynomial.C +
              B.map Polynomial.C)ᵀ (σ i) i).coeff 2)) =
          (Equiv.Perm.sign σ₁ : F) * (A r₀ c₀ * A r₁ c₁ - A r₀ c₁ * A r₁ c₀) := by
        simpa [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.map_apply] using hsum_eq
      rw [hsimp]
      have hsign_ne : ((Equiv.Perm.sign σ₁ : ℤˣ) : F) ≠ 0 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ₁) with h | h <;> simp [h]
      exact mul_ne_zero hsign_ne (sub_ne_zero.mpr hdet2)
    have hle := hdeg B
    have hge : 2 ≤ ((Polynomial.X : Polynomial F) • A.map Polynomial.C +
        B.map Polynomial.C).det.natDegree := Polynomial.le_natDegree_of_ne_zero hcoeff2
    omega

/-- The polynomial matrix associated to a linear map on $\mathcal{M}_w(F)$. -/
@[expose] public noncomputable def linMapPolyMatrix {w : ℕ} {F : Type*} [CommRing F]
    (φ : Matrix (Fin w) (Fin w) F →ₗ[F] Matrix (Fin w) (Fin w) F) :
    Matrix (Fin w) (Fin w) (MvPolynomial (Fin w × Fin w) F) :=
  Matrix.of fun i j =>
    ∑ p : Fin w × Fin w,
      MvPolynomial.C (φ (Matrix.single p.1 p.2 1) i j) * MvPolynomial.X p

private theorem eval_linMapPolyMatrix_pencil {w : ℕ} {F : Type*} [CommRing F]
    (φ : Matrix (Fin w) (Fin w) F →ₗ[F] Matrix (Fin w) (Fin w) F)
    (A B : Matrix (Fin w) (Fin w) F) :
    (linMapPolyMatrix φ).map
      (MvPolynomial.eval₂ Polynomial.C (fun p => Polynomial.X * Polynomial.C (A p.1 p.2) +
        Polynomial.C (B p.1 p.2))) =
      (Polynomial.X : Polynomial F) • (φ A).map Polynomial.C + (φ B).map Polynomial.C := by
  have hexp : ∀ M : Matrix (Fin w) (Fin w) F,
      M = ∑ p : Fin w × Fin w, M p.1 p.2 • Matrix.single p.1 p.2 (1 : F) := by
    intro M; apply Matrix.ext; intro i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single, Matrix.of_apply]
    rw [Finset.sum_eq_single (i, j)]
    · simp
    · intro p _ hp
      have : ¬(p.1 = i ∧ p.2 = j) := fun h => hp (Prod.ext h.1 h.2)
      simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  apply Matrix.ext; intro i j
  simp only [Matrix.map_apply, linMapPolyMatrix, Matrix.of_apply, MvPolynomial.eval₂_sum,
    MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  conv_rhs => rw [hexp A, hexp B, map_sum, map_sum]
  simp only [map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => by ring

/-- Rank-1 sum lemma: if $u_1 v_1^T$ and $u_2 v_2^T$ are nonzero and their sum has rank $\le 1$,
then either $u_1, u_2$ are proportional or $v_1, v_2$ are proportional. -/
private theorem rank1_add_rank1_collinear {w : ℕ} {F : Type*} [Field F]
    {u₁ u₂ v₁ v₂ : Fin w → F}
    (hsum : IsRankLeOne (Matrix.of (fun i j => u₁ i * v₁ j) + Matrix.of (fun i j => u₂ i * v₂ j))) :
    (∀ i₁ i₂, u₁ i₁ * u₂ i₂ = u₁ i₂ * u₂ i₁) ∨ (∀ j₁ j₂, v₁ j₁ * v₂ j₂ = v₁ j₂ * v₂ j₁) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨⟨i₁, i₂, hu⟩, ⟨j₁, j₂, hv⟩⟩
  have hm := (isRankLeOne_iff_minor2_eq_zero _).mp hsum i₁ i₂ j₁ j₂
  simp only [Matrix.add_apply, Matrix.of_apply] at hm
  have hfac : (u₁ i₁ * u₂ i₂ - u₁ i₂ * u₂ i₁) * (v₁ j₁ * v₂ j₂ - v₁ j₂ * v₂ j₁) = 0 := by
    calc (u₁ i₁ * u₂ i₂ - u₁ i₂ * u₂ i₁) * (v₁ j₁ * v₂ j₂ - v₁ j₂ * v₂ j₁)
        = (u₁ i₁ * v₁ j₁ + u₂ i₁ * v₂ j₁) * (u₁ i₂ * v₁ j₂ + u₂ i₂ * v₂ j₂) -
          (u₁ i₁ * v₁ j₂ + u₂ i₁ * v₂ j₂) * (u₁ i₂ * v₁ j₁ + u₂ i₂ * v₂ j₁) := by ring
      _ = 0 := sub_eq_zero.mpr hm
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact hu (sub_eq_zero.mp h1)
  · exact hv (sub_eq_zero.mp h2)

/-- **Frobenius's Determinant Symmetry Theorem**: Let $w \ge 2$ and let
$\varphi : \mathcal{M}_w(F) \to \mathcal{M}_w(F)$ be an $F$-linear map satisfying the polynomial
identity $\det(\varphi(X)) = \beta \det(X)$ for some $\beta \in F^\times$. Then there exist
$C, D \in \mathrm{GL}(w, F)$ such that either $\varphi(X) = C X D$ for all $X$, or
$\varphi(X) = C X^T D$ for all $X$. Works over EVERY field $F$ (arbitrary characteristic). -/
public theorem frobenius_det_symmetry {w : ℕ} {F : Type*} [Field F] (hw : 2 ≤ w)
    (φ : Matrix (Fin w) (Fin w) F →ₗ[F] Matrix (Fin w) (Fin w) F)
    {β : F} (hβ : β ≠ 0)
    (hdet : (linMapPolyMatrix φ).det = MvPolynomial.C β * detPoly w F) :
    ∃ C D : GL (Fin w) F,
      (∀ X : Matrix (Fin w) (Fin w) F,
        φ X = (C : Matrix (Fin w) (Fin w) F) * X * (D : Matrix (Fin w) (Fin w) F)) ∨
      (∀ X : Matrix (Fin w) (Fin w) F,
        φ X = (C : Matrix (Fin w) (Fin w) F) * Xᵀ * (D : Matrix (Fin w) (Fin w) F)) := by
  have hpencil : ∀ A B : Matrix (Fin w) (Fin w) F,
      ((Polynomial.X : Polynomial F) • (φ A).map Polynomial.C + (φ B).map Polynomial.C).det =
        Polynomial.C β * ((Polynomial.X : Polynomial F) • A.map Polynomial.C +
          B.map Polynomial.C).det := by
    intro A B
    let ev := MvPolynomial.eval₂Hom (Polynomial.C (R := F))
      (fun p : Fin w × Fin w =>
        Polynomial.X * Polynomial.C (A p.1 p.2) + Polynomial.C (B p.1 p.2))
    have h1 := congrArg ev hdet
    rw [RingHom.map_det, map_mul, detPoly, RingHom.map_det] at h1
    have hL : ev.mapMatrix (linMapPolyMatrix φ) =
        (Polynomial.X : Polynomial F) • (φ A).map Polynomial.C + (φ B).map Polynomial.C :=
      eval_linMapPolyMatrix_pencil φ A B
    have hR : ev.mapMatrix (detSymbolicMatrix w F) =
        (Polynomial.X : Polynomial F) • A.map Polynomial.C + B.map Polynomial.C := by
      apply Matrix.ext; intro i j
      simp [ev, detSymbolicMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hL, hR] at h1
    simpa [ev] using h1
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro A hφA
    by_contra hA0
    have hex : ∃ r₀ c₀ : Fin w, A r₀ c₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hA0 (Matrix.ext fun i j => hall i j)
    rcases hex with ⟨r₀, c₀, hne⟩
    have hcard : Fintype.card {i : Fin w // i ≠ r₀} = Fintype.card {j : Fin w // j ≠ c₀} := by
      simp [Fintype.card_subtype_compl]
    let π : {i : Fin w // i ≠ r₀} ≃ {j : Fin w // j ≠ c₀} := Fintype.equivOfCardEq hcard
    let B : Matrix (Fin w) (Fin w) F := Matrix.of fun i j =>
      if h : i ≠ r₀ then (if j = (π ⟨i, h⟩).val then 1 else 0) else 0
    have hp := congrArg (fun p => p.coeff 1) (hpencil A B)
    have hL : (((Polynomial.X : Polynomial F) • (φ A).map Polynomial.C +
        (φ B).map Polynomial.C).det).coeff 1 = 0 := by
      have h0 : (Polynomial.X : Polynomial F) • (φ A).map Polynomial.C +
          (φ B).map Polynomial.C = (Polynomial.C (R := F)).mapMatrix (φ B) := by
        apply Matrix.ext; intro i j; simp [hφA]
      rw [h0, ← RingHom.map_det, Polynomial.coeff_C]; simp
    rw [hL, Polynomial.coeff_C_mul] at hp
    have hR_ne : (((Polynomial.X : Polynomial F) • A.map Polynomial.C +
        B.map Polynomial.C).det).coeff 1 ≠ 0 := by
      rw [← Matrix.det_transpose, Matrix.det_apply, coeff_finset_sum]
      let σ₀ : Equiv.Perm (Fin w) :=
        { toFun := fun i => if h : i = r₀ then c₀ else (π ⟨i, h⟩).val
          invFun := fun j => if h : j = c₀ then r₀ else (π.symm ⟨j, h⟩).val
          left_inv := fun i => by
            by_cases h : i = r₀
            · subst h; simp
            · simp [h, (π ⟨i, h⟩).property]
          right_inv := fun j => by
            by_cases h : j = c₀
            · subst h; simp
            · simp [h, (π.symm ⟨j, h⟩).property] }
      have hterm : ∀ σ : Equiv.Perm (Fin w),
          ((Equiv.Perm.sign σ • ∏ i : Fin w,
            (Polynomial.X * Polynomial.C (A i (σ i)) + Polynomial.C (B i (σ i)))).coeff 1) =
          if σ = σ₀ then (Equiv.Perm.sign σ₀ : F) * A r₀ c₀ else 0 := by
        intro σ
        rw [coeff_units_int_smul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ r₀)]
        have hBr0 : B r₀ (σ r₀) = 0 := by simp [B]
        rw [hBr0, map_zero, add_zero, mul_assoc, Polynomial.coeff_X_mul,
          Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_prod]
        have hev : (∏ i ∈ Finset.univ.erase r₀,
            Polynomial.eval 0 (Polynomial.X * Polynomial.C (A i (σ i)) +
              Polynomial.C (B i (σ i)))) = ∏ i ∈ Finset.univ.erase r₀, B i (σ i) :=
          Finset.prod_congr rfl fun i _ => by simp
        rw [hev]
        by_cases hmatch : ∀ i : Fin w, (h : i ≠ r₀) → σ i = (π ⟨i, h⟩).val
        · have hσ : σ = σ₀ := by
            ext i
            by_cases hi : i = r₀
            · by_contra hne_c0
              have hne' : σ r₀ ≠ c₀ := fun h => hne_c0 (by simp [σ₀, hi, h])
              let j := π.symm ⟨σ r₀, hne'⟩
              have hj : σ j.val = σ r₀ := by rw [hmatch j.val j.property]; simp [j]
              exact j.property (σ.injective hj)
            · simp [σ₀, hi, hmatch i hi]
          subst hσ
          have hprod1 : (∏ i ∈ Finset.univ.erase r₀, B i (σ₀ i)) = 1 :=
            Finset.prod_eq_one fun i hi => by simp [B, σ₀, (Finset.mem_erase.mp hi).1]
          rw [hprod1]; simp [σ₀]
        · push Not at hmatch
          rcases hmatch with ⟨i₀, hi0, hne_π⟩
          have hprod0 : (∏ i ∈ Finset.univ.erase r₀, B i (σ i)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ _⟩)
              (by simp [B, hi0, hne_π])
          have hne_σ : σ ≠ σ₀ := fun h => hne_π (by rw [h]; simp [σ₀, hi0])
          simp [hprod0, hne_σ]
      have hsimp : (∑ σ : Equiv.Perm (Fin w),
          ((Equiv.Perm.sign σ • ∏ i : Fin w,
            ((Polynomial.X : Polynomial F) • A.map Polynomial.C +
              B.map Polynomial.C)ᵀ (σ i) i).coeff 1)) =
          (Equiv.Perm.sign σ₀ : F) * A r₀ c₀ := by
        have h1 : (∑ σ : Equiv.Perm (Fin w),
            ((Equiv.Perm.sign σ • ∏ i : Fin w,
              (Polynomial.X * Polynomial.C (A i (σ i)) + Polynomial.C (B i (σ i)))).coeff 1)) =
            (Equiv.Perm.sign σ₀ : F) * A r₀ c₀ := by
          simp_rw [hterm]; simp
        simpa [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.map_apply] using h1
      rw [hsimp]
      have hsign_ne : ((Equiv.Perm.sign σ₀ : ℤˣ) : F) ≠ 0 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with h | h <;> simp [h]
      exact mul_ne_zero hsign_ne hne
    exact mul_ne_zero hβ hR_ne hp.symm
  have hφ_surj : Function.Surjective φ := LinearMap.injective_iff_surjective.mp hφ_inj
  have hφ_rank1 : ∀ A : Matrix (Fin w) (Fin w) F, IsRankLeOne A → IsRankLeOne (φ A) := by
    intro A hA; rw [isRankLeOne_iff_det_natDegree_le_one] at hA ⊢
    intro B'; obtain ⟨B, rfl⟩ := hφ_surj B'
    rw [hpencil A B, Polynomial.natDegree_C_mul hβ]; exact hA B
  let z0 : Fin w := ⟨0, by omega⟩
  let z1 : Fin w := ⟨1, by omega⟩
  have hz01 : z0 ≠ z1 := fun h => by have := congrArg Fin.val h; simp [z0, z1] at this
  have hsingle_eq : ∀ i j r c : Fin w, Matrix.single i j (1 : F) r c =
      Pi.single (M := fun _ => F) i 1 r * Pi.single (M := fun _ => F) j 1 c := by
    intro i j r c
    by_cases h1 : i = r <;> by_cases h2 : j = c <;> simp [Matrix.single, h1, h2]
  have hsingle_r1_raw : ∀ i j : Fin w, IsRankLeOne (Matrix.single i j (1 : F)) := fun i j =>
    ⟨Pi.single i 1, Pi.single j 1, by
      apply Matrix.ext; intro r c; simp only [Matrix.of_apply, hsingle_eq]⟩
  have hrow_r1_raw : ∀ i j₁ j₂ : Fin w,
      IsRankLeOne (Matrix.single i j₁ (1 : F) + Matrix.single i j₂ 1) := fun i j₁ j₂ =>
    ⟨Pi.single i 1, Pi.single j₁ 1 + Pi.single j₂ 1, by
      apply Matrix.ext; intro r c
      simp only [Matrix.add_apply, Matrix.of_apply, Pi.add_apply, hsingle_eq]; ring⟩
  have hcol_r1_raw : ∀ i₁ i₂ j : Fin w,
      IsRankLeOne (Matrix.single i₁ j (1 : F) + Matrix.single i₂ j 1) := fun i₁ i₂ j =>
    ⟨Pi.single i₁ 1 + Pi.single i₂ 1, Pi.single j 1, by
      apply Matrix.ext; intro r c
      simp only [Matrix.add_apply, Matrix.of_apply, Pi.add_apply, hsingle_eq]; ring⟩
  have hquad_r1_raw : ∀ i₁ i₂ j₁ j₂ : Fin w,
      IsRankLeOne (Matrix.single i₁ j₁ (1 : F) + Matrix.single i₁ j₂ 1 +
        Matrix.single i₂ j₁ 1 + Matrix.single i₂ j₂ 1) := fun i₁ i₂ j₁ j₂ =>
    ⟨Pi.single i₁ 1 + Pi.single i₂ 1, Pi.single j₁ 1 + Pi.single j₂ 1, by
      apply Matrix.ext; intro r c
      simp only [Matrix.add_apply, Matrix.of_apply, Pi.add_apply, hsingle_eq]; ring⟩
  have hsingle_r1 : ∀ i j : Fin w, IsRankLeOne (φ (Matrix.single i j 1)) := fun i j =>
    hφ_rank1 _ (hsingle_r1_raw i j)
  have hrow_sum_r1 : ∀ i j₁ j₂ : Fin w,
      IsRankLeOne (φ (Matrix.single i j₁ 1) + φ (Matrix.single i j₂ 1)) := fun i j₁ j₂ => by
    rw [← map_add]; exact hφ_rank1 _ (hrow_r1_raw i j₁ j₂)
  -- Helper: given a rank-1-preserving bijection `ψ` where `ψ(E_{0,0})` and `ψ(E_{0,1})` share
  -- a left vector `a₀`, prove `∃ C D : GL (Fin w) F, ∀ X, ψ X = C * X * D`.
  have hclassify : ∀ (ψ : Matrix (Fin w) (Fin w) F →ₗ[F] Matrix (Fin w) (Fin w) F),
      Function.Injective ψ →
      (∀ A, IsRankLeOne A → IsRankLeOne (ψ A)) →
      (∃ (a₀ b₀ b₁ : Fin w → F),
        ψ (Matrix.single z0 z0 1) = Matrix.of (fun r c => a₀ r * b₀ c) ∧
        ψ (Matrix.single z0 z1 1) = Matrix.of (fun r c => a₀ r * b₁ c)) →
      ∃ C D : GL (Fin w) F, ∀ X : Matrix (Fin w) (Fin w) F,
        ψ X = (C : Matrix (Fin w) (Fin w) F) * X * (D : Matrix (Fin w) (Fin w) F) := by
    intro ψ hψ_inj hψ_r1 ⟨a₀, b₀, b₁, h00, h01⟩
    have hψ_ne : ∀ i j : Fin w, ψ (Matrix.single i j 1) ≠ 0 := by
      intro i j h0
      have := hψ_inj (h0.trans (map_zero ψ).symm)
      have h1 := congrFun (congrFun this i) j
      simp [Matrix.single] at h1
    have ha₀_ne : a₀ ≠ 0 := fun h => hψ_ne z0 z0 (by rw [h00, h]; ext r c; simp)
    have hb₀_ne : b₀ ≠ 0 := fun h => hψ_ne z0 z0 (by rw [h00, h]; ext r c; simp)
    have hb₀₁_indep : ¬(∀ j₁ j₂, b₀ j₁ * b₁ j₂ = b₀ j₂ * b₁ j₁) := by
      intro hdep
      obtain ⟨c₀, hc₀⟩ : ∃ c₀, b₀ c₀ ≠ 0 := by
        by_contra h; push Not at h; exact hb₀_ne (funext h)
      let lam : F := b₁ c₀ * (b₀ c₀)⁻¹
      have hb₁_eq : b₁ = lam • b₀ := by
        funext j; simp only [Pi.smul_apply, smul_eq_mul, lam]
        have := hdep c₀ j
        calc b₁ j = (b₀ c₀ * b₁ j) * (b₀ c₀)⁻¹ := by field_simp [hc₀]
          _ = (b₀ j * b₁ c₀) * (b₀ c₀)⁻¹ := by rw [this]
          _ = b₁ c₀ * (b₀ c₀)⁻¹ * b₀ j := by ring
      have heq : ψ (Matrix.single z0 z1 1) = ψ (lam • Matrix.single z0 z0 1) := by
        rw [map_smul, h00, h01, hb₁_eq]; apply Matrix.ext; intro r c; simp; ring
      have := congrFun (congrFun (hψ_inj heq) z0) z1
      simp [Matrix.single, hz01] at this
    have hrow0 : ∀ j : Fin w, ∃ b : Fin w → F,
        ψ (Matrix.single z0 j 1) = Matrix.of fun r c => a₀ r * b c := by
      intro j
      by_cases hj0 : j = z0
      · subst hj0; exact ⟨b₀, h00⟩
      · by_cases hj1 : j = z1
        · subst hj1; exact ⟨b₁, h01⟩
        · obtain ⟨u, v, huv⟩ := hψ_r1 _ (hsingle_r1_raw z0 j)
          have hsum0 : IsRankLeOne (Matrix.of (fun r c => a₀ r * b₀ c) +
              Matrix.of (fun r c => u r * v c)) := by
            rw [← h00, ← huv, ← map_add]; exact hψ_r1 _ (hrow_r1_raw z0 z0 j)
          have hsum1 : IsRankLeOne (Matrix.of (fun r c => a₀ r * b₁ c) +
              Matrix.of (fun r c => u r * v c)) := by
            rw [← h01, ← huv, ← map_add]; exact hψ_r1 _ (hrow_r1_raw z0 z1 j)
          have hu_prop : ∀ i₁ i₂, a₀ i₁ * u i₂ = a₀ i₂ * u i₁ := by
            rcases rank1_add_rank1_collinear hsum0 with h | hv0
            · exact h
            · rcases rank1_add_rank1_collinear hsum1 with h | hv1
              · exact h
              · exfalso
                have hv_ne : v ≠ 0 := fun h => hψ_ne z0 j (by rw [huv, h]; ext r c; simp)
                obtain ⟨c₀, hc₀⟩ : ∃ c₀, v c₀ ≠ 0 := by
                  by_contra h; push Not at h; exact hv_ne (funext h)
                apply hb₀₁_indep; intro j₁ j₂
                have h1 := hv0 j₁ c₀; have h2 := hv0 j₂ c₀
                have h3 := hv1 j₁ c₀; have h4 := hv1 j₂ c₀
                have hmul : v c₀ * v c₀ * (b₀ j₁ * b₁ j₂ - b₀ j₂ * b₁ j₁) = 0 := by
                  calc v c₀ * v c₀ * (b₀ j₁ * b₁ j₂ - b₀ j₂ * b₁ j₁)
                      = (b₀ j₁ * v c₀) * (b₁ j₂ * v c₀) - (b₀ j₂ * v c₀) * (b₁ j₁ * v c₀) := by ring
                    _ = (b₀ c₀ * v j₁) * (b₁ c₀ * v j₂) - (b₀ c₀ * v j₂) * (b₁ c₀ * v j₁) := by
                        rw [h1, h2, h3, h4]
                    _ = 0 := by ring
                exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hc₀ hc₀))
          obtain ⟨r₀, hr₀⟩ : ∃ r₀, a₀ r₀ ≠ 0 := by
            by_contra h; push Not at h; exact ha₀_ne (funext h)
          refine ⟨fun c => (u r₀ * (a₀ r₀)⁻¹) * v c, ?_⟩
          rw [huv]; apply Matrix.ext; intro r c; simp only [Matrix.of_apply]
          have := hu_prop r₀ r
          calc u r * v c = (a₀ r₀ * u r) * (a₀ r₀)⁻¹ * v c := by field_simp [hr₀]
            _ = (a₀ r * u r₀) * (a₀ r₀)⁻¹ * v c := by rw [this]
            _ = a₀ r * (u r₀ * (a₀ r₀)⁻¹ * v c) := by ring
    choose b hb using hrow0
    have hb_linIndep : LinearIndependent F b := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0 : ψ (∑ j : Fin w, g j • Matrix.single z0 j 1) = 0 := by
        rw [map_sum]
        apply Matrix.ext; intro r c
        simp only [Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul, hb, Matrix.of_apply,
          Matrix.zero_apply]
        have hgc := congrFun hg c
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hgc
        calc ∑ j : Fin w, g j * (a₀ r * b j c)
            = a₀ r * ∑ j : Fin w, g j * b j c := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = 0 := by rw [hgc, mul_zero]
      have hsum0 := hψ_inj (h0.trans (map_zero ψ).symm)
      intro j
      have := congrFun (congrFun hsum0 z0) j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single, Matrix.of_apply,
        Matrix.zero_apply] at this
      rw [Finset.sum_eq_single j] at this
      · simpa using this
      · intro j' _ hj'; simp [hj']
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hcol0 : ∀ i : Fin w, ∃ a : Fin w → F,
        ψ (Matrix.single i z0 1) = Matrix.of fun r c => a r * b z0 c := by
      intro i
      by_cases hi0 : i = z0
      · subst hi0; exact ⟨a₀, hb z0⟩
      · obtain ⟨u, v, huv⟩ := hψ_r1 _ (hsingle_r1_raw i z0)
        have hsum : IsRankLeOne (Matrix.of (fun r c => a₀ r * b z0 c) +
            Matrix.of (fun r c => u r * v c)) := by
          rw [← hb z0, ← huv, ← map_add]; exact hψ_r1 _ (hcol_r1_raw z0 i z0)
        rcases rank1_add_rank1_collinear hsum with hu | hv
        · exfalso
          obtain ⟨r₀, hr₀⟩ : ∃ r₀, a₀ r₀ ≠ 0 := by
            by_contra h; push Not at h; exact ha₀_ne (funext h)
          let v' : Fin w → F := fun c => (u r₀ * (a₀ r₀)⁻¹) * v c
          have huv' : ψ (Matrix.single i z0 1) = Matrix.of fun r c => a₀ r * v' c := by
            rw [huv]; apply Matrix.ext; intro r c; simp only [Matrix.of_apply, v']
            have := hu r₀ r
            calc u r * v c = (a₀ r₀ * u r) * (a₀ r₀)⁻¹ * v c := by field_simp [hr₀]
              _ = (a₀ r * u r₀) * (a₀ r₀)⁻¹ * v c := by rw [this]
              _ = a₀ r * (u r₀ * (a₀ r₀)⁻¹ * v c) := by ring
          have hfin : Module.finrank F (Submodule.span F (Set.range b)) =
              Module.finrank F (Fin w → F) := by
            rw [finrank_span_eq_card hb_linIndep, Module.finrank_pi, Fintype.card_fin]
          have hspan : Submodule.span F (Set.range b) = ⊤ :=
            Submodule.eq_top_of_finrank_eq hfin
          have hv'_mem : v' ∈ Submodule.span F (Set.range b) := hspan ▸ Submodule.mem_top
          rw [Finsupp.mem_span_range_iff_exists_finsupp] at hv'_mem
          rcases hv'_mem with ⟨g, hg⟩
          rw [Finsupp.sum_fintype g (fun i a => a • b i) (fun i => zero_smul F (b i))] at hg
          have heq : ψ (Matrix.single i z0 1) = ψ (∑ j : Fin w, g j • Matrix.single z0 j 1) := by
            rw [huv', map_sum]
            apply Matrix.ext; intro r c
            simp only [Matrix.of_apply, Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul,
              hb]
            have hgc := congrFun hg c
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hgc
            calc a₀ r * v' c = a₀ r * ∑ j : Fin w, g j * b j c := by rw [← hgc]
              _ = ∑ j : Fin w, g j * (a₀ r * b j c) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          have := congrFun (congrFun (hψ_inj heq) i) z0
          simp [Matrix.single, Ne.symm hi0] at this
        · have hbz0_ne : b z0 ≠ 0 := fun h => hψ_ne z0 z0 (by rw [hb z0, h]; ext r c; simp)
          obtain ⟨c₀, hc₀⟩ : ∃ c₀, b z0 c₀ ≠ 0 := by
            by_contra h; push Not at h; exact hbz0_ne (funext h)
          refine ⟨fun r => u r * (v c₀ * (b z0 c₀)⁻¹), ?_⟩
          rw [huv]; apply Matrix.ext; intro r c; simp only [Matrix.of_apply]
          have := hv c₀ c
          calc u r * v c = u r * ((b z0 c₀ * v c) * (b z0 c₀)⁻¹) := by field_simp [hc₀]
            _ = u r * ((b z0 c * v c₀) * (b z0 c₀)⁻¹) := by rw [this]
            _ = u r * (v c₀ * (b z0 c₀)⁻¹) * b z0 c := by ring
    choose a_raw ha_raw using hcol0
    let a : Fin w → Fin w → F := fun i => if i = z0 then a₀ else a_raw i
    have ha : ∀ i : Fin w, ψ (Matrix.single i z0 1) = Matrix.of fun r c => a i r * b z0 c := by
      intro i; by_cases hi : i = z0
      · subst hi; simp [a, hb z0]
      · simp [a, hi, ha_raw i]
    have ha_linIndep : LinearIndependent F a := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0 : ψ (∑ i : Fin w, g i • Matrix.single i z0 1) = 0 := by
        rw [map_sum]
        apply Matrix.ext; intro r c
        simp only [Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul, ha, Matrix.of_apply,
          Matrix.zero_apply]
        have hgr := congrFun hg r
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hgr
        calc ∑ i : Fin w, g i * (a i r * b z0 c)
            = (∑ i : Fin w, g i * a i r) * b z0 c := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := by rw [hgr, zero_mul]
      have hsum0 := hψ_inj (h0.trans (map_zero ψ).symm)
      intro i
      have := congrFun (congrFun hsum0 i) z0
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single, Matrix.of_apply,
        Matrix.zero_apply] at this
      rw [Finset.sum_eq_single i] at this
      · simpa using this
      · intro i' _ hi'; simp [hi']
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hall : ∀ i j : Fin w, ψ (Matrix.single i j 1) = Matrix.of fun r c => a i r * b j c := by
      intro i j
      by_cases hi : i = z0
      · subst hi; simp [a, hb j]
      · by_cases hj : j = z0
        · subst hj; exact ha i
        · obtain ⟨u, v, huv⟩ := hψ_r1 _ (hsingle_r1_raw i j)
          have hsum_row : IsRankLeOne (Matrix.of (fun r c => a i r * b z0 c) +
              Matrix.of (fun r c => u r * v c)) := by
            rw [← ha i, ← huv, ← map_add]; exact hψ_r1 _ (hrow_r1_raw i z0 j)
          have hsum_col : IsRankLeOne (Matrix.of (fun r c => a z0 r * b j c) +
              Matrix.of (fun r c => u r * v c)) := by
            rw [show Matrix.of (fun r c => a z0 r * b j c) = ψ (Matrix.single z0 j 1) by
              simp [a, hb j], ← huv, ← map_add]
            exact hψ_r1 _ (hcol_r1_raw z0 i j)
          have ha_ind : ¬(∀ r₁ r₂, a i r₁ * a z0 r₂ = a i r₂ * a z0 r₁) := by
            intro hdep
            have haz0_ne : a z0 ≠ 0 := by simp [a, ha₀_ne]
            obtain ⟨r₀, hr₀⟩ : ∃ r₀, a z0 r₀ ≠ 0 := by
              by_contra h; push Not at h; exact haz0_ne (funext h)
            let μ : F := a i r₀ * (a z0 r₀)⁻¹
            have hlin : ∑ k : Fin w,
                (if k = i then (1 : F) else if k = z0 then -μ else 0) • a k = 0 := by
              funext r; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_eq_single z0]
              · simp only [↓reduceIte, one_mul, Ne.symm hi, neg_mul, μ]
                have := hdep r r₀
                have : a i r = a i r₀ * (a z0 r₀)⁻¹ * a z0 r := by
                  calc a i r = (a i r * a z0 r₀) * (a z0 r₀)⁻¹ := by field_simp [hr₀]
                    _ = (a i r₀ * a z0 r) * (a z0 r₀)⁻¹ := by rw [this]
                    _ = a i r₀ * (a z0 r₀)⁻¹ * a z0 r := by ring
                rw [this]; ring
              · intro k hk hkz; simp [(Finset.mem_erase.mp hk).1, hkz]
              · intro h; exact (h (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ _⟩)).elim
            have h1 := Fintype.linearIndependent_iff.mp ha_linIndep _ hlin i; simp at h1
          have hb_ind : ¬(∀ c₁ c₂, b z0 c₁ * b j c₂ = b z0 c₂ * b j c₁) := by
            intro hdep
            have hbz0_ne : b z0 ≠ 0 := fun h => hψ_ne z0 z0 (by rw [hb z0, h]; ext r c; simp)
            obtain ⟨c₀, hc₀⟩ : ∃ c₀, b z0 c₀ ≠ 0 := by
              by_contra h; push Not at h; exact hbz0_ne (funext h)
            let μ : F := b j c₀ * (b z0 c₀)⁻¹
            have hlin : ∑ k : Fin w,
                (if k = j then (1 : F) else if k = z0 then -μ else 0) • b k = 0 := by
              funext c; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Finset.sum_eq_single z0]
              · simp only [↓reduceIte, one_mul, Ne.symm hj, neg_mul, μ]
                have := hdep c₀ c
                have : b j c = b j c₀ * (b z0 c₀)⁻¹ * b z0 c := by
                  calc b j c = (b z0 c₀ * b j c) * (b z0 c₀)⁻¹ := by field_simp [hc₀]
                    _ = (b z0 c * b j c₀) * (b z0 c₀)⁻¹ := by rw [this]
                    _ = b j c₀ * (b z0 c₀)⁻¹ * b z0 c := by ring
                rw [this]; ring
              · intro k hk hkz; simp [(Finset.mem_erase.mp hk).1, hkz]
              · intro h; exact (h (Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ _⟩)).elim
            have h1 := Fintype.linearIndependent_iff.mp hb_linIndep _ hlin j; simp at h1
          have hpair : (∀ r₁ r₂, a i r₁ * u r₂ = a i r₂ * u r₁) ∧
              (∀ c₁ c₂, b j c₁ * v c₂ = b j c₂ * v c₁) := by
            have hu_ne : u ≠ 0 := fun h => hψ_ne i j (by rw [huv, h]; ext r c; simp)
            have hv_ne : v ≠ 0 := fun h => hψ_ne i j (by rw [huv, h]; ext r c; simp)
            rcases rank1_add_rank1_collinear hsum_row with hui | hvz0 <;>
            rcases rank1_add_rank1_collinear hsum_col with huz0 | hvj
            · exfalso
              obtain ⟨r₀, hr₀⟩ : ∃ r₀, u r₀ ≠ 0 := by
                by_contra h; push Not at h; exact hu_ne (funext h)
              apply ha_ind; intro r₁ r₂
              have h1 := hui r₁ r₀; have h2 := hui r₂ r₀
              have h3 := huz0 r₁ r₀; have h4 := huz0 r₂ r₀
              have hm : u r₀ * u r₀ * (a i r₁ * a z0 r₂ - a i r₂ * a z0 r₁) = 0 := by
                calc u r₀ * u r₀ * (a i r₁ * a z0 r₂ - a i r₂ * a z0 r₁)
                    = (a i r₁ * u r₀) * (a z0 r₂ * u r₀) -
                        (a i r₂ * u r₀) * (a z0 r₁ * u r₀) := by ring
                  _ = (a i r₀ * u r₁) * (a z0 r₀ * u r₂) -
                        (a i r₀ * u r₂) * (a z0 r₀ * u r₁) := by rw [h1, h2, h3, h4]
                  _ = 0 := by ring
              exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (mul_ne_zero hr₀ hr₀))
            · exact ⟨hui, hvj⟩
            · exfalso
              have haz0_ne : a z0 ≠ 0 := by simp [a, ha₀_ne]
              have hbz0_ne : b z0 ≠ 0 := fun h => hψ_ne z0 z0 (by rw [hb z0, h]; ext r c; simp)
              obtain ⟨r₀, hr₀⟩ : ∃ r₀, a z0 r₀ ≠ 0 := by
                by_contra h; push Not at h; exact haz0_ne (funext h)
              obtain ⟨c₀, hc₀⟩ : ∃ c₀, b z0 c₀ ≠ 0 := by
                by_contra h; push Not at h; exact hbz0_ne (funext h)
              let lam : F := (u r₀ * (a z0 r₀)⁻¹) * (v c₀ * (b z0 c₀)⁻¹)
              have heq : ψ (Matrix.single i j 1) = ψ (lam • Matrix.single z0 z0 1) := by
                rw [huv, map_smul, ha z0]; apply Matrix.ext; intro r c
                simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, lam]
                have h1 := huz0 r₀ r; have h2 := hvz0 c₀ c
                calc u r * v c = (a z0 r₀ * u r) * (a z0 r₀)⁻¹ *
                      ((b z0 c₀ * v c) * (b z0 c₀)⁻¹) := by field_simp [hr₀, hc₀]
                  _ = (a z0 r * u r₀) * (a z0 r₀)⁻¹ * ((b z0 c * v c₀) * (b z0 c₀)⁻¹) := by
                      rw [h1, h2]
                  _ = u r₀ * (a z0 r₀)⁻¹ * (v c₀ * (b z0 c₀)⁻¹) * (a z0 r * b z0 c) := by ring
              have := congrFun (congrFun (hψ_inj heq) i) j; simp [Matrix.single, Ne.symm hi] at this
            · exfalso
              obtain ⟨c₀, hc₀⟩ : ∃ c₀, v c₀ ≠ 0 := by
                by_contra h; push Not at h; exact hv_ne (funext h)
              apply hb_ind; intro c₁ c₂
              have h1 := hvz0 c₁ c₀; have h2 := hvz0 c₂ c₀
              have h3 := hvj c₁ c₀; have h4 := hvj c₂ c₀
              have hm : v c₀ * v c₀ * (b z0 c₁ * b j c₂ - b z0 c₂ * b j c₁) = 0 := by
                calc v c₀ * v c₀ * (b z0 c₁ * b j c₂ - b z0 c₂ * b j c₁)
                    = (b z0 c₁ * v c₀) * (b j c₂ * v c₀) -
                        (b z0 c₂ * v c₀) * (b j c₁ * v c₀) := by ring
                  _ = (b z0 c₀ * v c₁) * (b j c₀ * v c₂) -
                        (b z0 c₀ * v c₂) * (b j c₀ * v c₁) := by rw [h1, h2, h3, h4]
                  _ = 0 := by ring
              exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (mul_ne_zero hc₀ hc₀))
          have hai_ne : a i ≠ 0 := fun h => hψ_ne i z0 (by rw [ha i, h]; ext r c; simp)
          have hbj_ne : b j ≠ 0 := fun h => hψ_ne z0 j (by rw [hb j, h]; ext r c; simp)
          obtain ⟨r₀, hr₀⟩ : ∃ r₀, a i r₀ ≠ 0 := by
            by_contra h; push Not at h; exact hai_ne (funext h)
          obtain ⟨c₀, hc₀⟩ : ∃ c₀, b j c₀ ≠ 0 := by
            by_contra h; push Not at h; exact hbj_ne (funext h)
          let lam : F := (u r₀ * (a i r₀)⁻¹) * (v c₀ * (b j c₀)⁻¹)
          have hlam_eq : ψ (Matrix.single i j 1) = Matrix.of fun r c => lam * (a i r * b j c) := by
            rw [huv]; apply Matrix.ext; intro r c; simp only [Matrix.of_apply, lam]
            have h1 := hpair.1 r₀ r; have h2 := hpair.2 c₀ c
            calc u r * v c = (a i r₀ * u r) * (a i r₀)⁻¹ * ((b j c₀ * v c) * (b j c₀)⁻¹) := by
                  field_simp [hr₀, hc₀]
              _ = (a i r * u r₀) * (a i r₀)⁻¹ * ((b j c * v c₀) * (b j c₀)⁻¹) := by rw [h1, h2]
              _ = u r₀ * (a i r₀)⁻¹ * (v c₀ * (b j c₀)⁻¹) * (a i r * b j c) := by ring
          have hquad : IsRankLeOne (ψ (Matrix.single z0 z0 1 + Matrix.single z0 j 1 +
              Matrix.single i z0 1 + Matrix.single i j 1)) :=
            hψ_r1 _ (hquad_r1_raw z0 i z0 j)
          have hlam1 : lam = 1 := by
            push Not at ha_ind hb_ind
            rcases ha_ind with ⟨r₁, r₂, har⟩
            rcases hb_ind with ⟨c₁, c₂, hbc⟩
            have hm := (isRankLeOne_iff_minor2_eq_zero _).mp hquad r₁ r₂ c₁ c₂
            simp only [map_add, Matrix.add_apply, ha z0, show ψ (Matrix.single z0 j 1) =
              Matrix.of (fun r c => a z0 r * b j c) by simp [a, hb j], ha i, hlam_eq,
              Matrix.of_apply] at hm
            have hfac : (lam - 1) * (a i r₁ * a z0 r₂ - a i r₂ * a z0 r₁) *
                (b z0 c₁ * b j c₂ - b z0 c₂ * b j c₁) = 0 := by
              calc (lam - 1) * (a i r₁ * a z0 r₂ - a i r₂ * a z0 r₁) *
                    (b z0 c₁ * b j c₂ - b z0 c₂ * b j c₁)
                  = -((a z0 r₁ * b z0 c₁ + a z0 r₁ * b j c₁ + a i r₁ * b z0 c₁ +
                        lam * (a i r₁ * b j c₁)) *
                      (a z0 r₂ * b z0 c₂ + a z0 r₂ * b j c₂ + a i r₂ * b z0 c₂ +
                        lam * (a i r₂ * b j c₂)) -
                      (a z0 r₁ * b z0 c₂ + a z0 r₁ * b j c₂ + a i r₁ * b z0 c₂ +
                        lam * (a i r₁ * b j c₂)) *
                      (a z0 r₂ * b z0 c₁ + a z0 r₂ * b j c₁ + a i r₂ * b z0 c₁ +
                        lam * (a i r₂ * b j c₁))) := by ring
                _ = 0 := by rw [sub_eq_zero.mpr hm, neg_zero]
            have hnz : (a i r₁ * a z0 r₂ - a i r₂ * a z0 r₁) *
                (b z0 c₁ * b j c₂ - b z0 c₂ * b j c₁) ≠ 0 :=
              mul_ne_zero (sub_ne_zero.mpr har) (sub_ne_zero.mpr hbc)
            rw [mul_assoc] at hfac
            exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hnz)
          rw [hlam_eq, hlam1]; apply Matrix.ext; intro r c; simp
    let Cmat : Matrix (Fin w) (Fin w) F := Matrix.of fun r i => a i r
    let Dmat : Matrix (Fin w) (Fin w) F := Matrix.of fun j c => b j c
    have hdet_unit_of_inj : ∀ M : Matrix (Fin w) (Fin w) F,
        Function.Injective (Matrix.toLin' M) → IsUnit M.det := by
      intro M hinj
      have hbij : Function.Bijective (Matrix.toLin' M) :=
        ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      let e := LinearEquiv.ofBijective (Matrix.toLin' M) hbij
      let Minv : Matrix (Fin w) (Fin w) F := LinearMap.toMatrix' e.symm.toLinearMap
      have hmul : M * Minv = 1 := by
        apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
        exact LinearMap.ext fun v => e.apply_symm_apply v
      exact isUnit_iff_exists_inv.mpr ⟨Minv.det, by rw [← Matrix.det_mul, hmul, Matrix.det_one]⟩
    have hC_unit : IsUnit Cmat.det := by
      apply hdet_unit_of_inj Cmat
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hlin : ∑ i : Fin w, v i • a i = 0 := by
        funext r
        have := congrFun hv r
        simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Cmat, mul_comm] using this
      exact funext (Fintype.linearIndependent_iff.mp ha_linIndep v hlin)
    have hD_unit : IsUnit Dmat.det := by
      rw [← Matrix.det_transpose]
      apply hdet_unit_of_inj Dmatᵀ
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hlin : ∑ j : Fin w, v j • b j = 0 := by
        funext c
        have := congrFun hv c
        simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Dmat, mul_comm] using this
      exact funext (Fintype.linearIndependent_iff.mp hb_linIndep v hlin)
    let C : GL (Fin w) F := Matrix.GeneralLinearGroup.mkOfDetNeZero Cmat hC_unit.ne_zero
    let D : GL (Fin w) F := Matrix.GeneralLinearGroup.mkOfDetNeZero Dmat hD_unit.ne_zero
    refine ⟨C, D, fun X => ?_⟩
    have hX : X = ∑ i : Fin w, ∑ j : Fin w, X i j • Matrix.single i j (1 : F) := by
      apply Matrix.ext; intro r c
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single, Matrix.of_apply]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single c] <;> simp +contextual
      · intro i _ hir; exact Finset.sum_eq_zero fun j _ => by simp [hir]
      · intro h; exact (h (Finset.mem_univ _)).elim
    conv_lhs => rw [hX, map_sum]
    simp_rw [map_sum, map_smul, hall]
    apply Matrix.ext; intro r c
    have hCcoe : (C : Matrix (Fin w) (Fin w) F) = Cmat := rfl
    have hDcoe : (D : Matrix (Fin w) (Fin w) F) = Dmat := rfl
    rw [hCcoe, hDcoe]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.mul_apply,
      Cmat, Dmat, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  -- Step 5: Decide between non-transpose and transpose using `φ(E_{0,0})` and `φ(E_{0,1})`!
  obtain ⟨u₀, v₀, h00⟩ := hsingle_r1 z0 z0
  obtain ⟨u₁, v₁, h01⟩ := hsingle_r1 z0 z1
  have hsum01 : IsRankLeOne (Matrix.of (fun r c => u₀ r * v₀ c) +
      Matrix.of (fun r c => u₁ r * v₁ c)) := by
    rw [← h00, ← h01]; exact hrow_sum_r1 z0 z0 z1
  rcases rank1_add_rank1_collinear hsum01 with hu | hv
  · -- Same left vector `u₀` → non-transpose case!
    have hu₀_ne : u₀ ≠ 0 := fun h => by
      have h0 : φ (Matrix.single z0 z0 1) = 0 := by rw [h00, h]; ext r c; simp
      have := congrFun (congrFun (hφ_inj (h0.trans (map_zero φ).symm)) z0) z0
      simp [Matrix.single] at this
    obtain ⟨r₀, hr₀⟩ : ∃ r₀, u₀ r₀ ≠ 0 := by
      by_contra h; push Not at h; exact hu₀_ne (funext h)
    obtain ⟨C, D, hCD⟩ := hclassify φ hφ_inj hφ_rank1
      ⟨u₀, v₀, fun c => (u₁ r₀ * (u₀ r₀)⁻¹) * v₁ c, h00, by
        rw [h01]; apply Matrix.ext; intro r c; simp only [Matrix.of_apply]
        have := hu r₀ r
        calc u₁ r * v₁ c = (u₀ r₀ * u₁ r) * (u₀ r₀)⁻¹ * v₁ c := by field_simp [hr₀]
          _ = (u₀ r * u₁ r₀) * (u₀ r₀)⁻¹ * v₁ c := by rw [this]
          _ = u₀ r * (u₁ r₀ * (u₀ r₀)⁻¹ * v₁ c) := by ring⟩
    exact ⟨C, D, Or.inl hCD⟩
  · -- Same right vector `v₀` → transpose case! Apply `hclassify` to `X ↦ (φ X)ᵀ`!
    let transLin : Matrix (Fin w) (Fin w) F →ₗ[F] Matrix (Fin w) (Fin w) F :=
      { toFun := Matrix.transpose
        map_add' := Matrix.transpose_add
        map_smul' := Matrix.transpose_smul }
    let ψ := transLin.comp φ
    have hψ_inj : Function.Injective ψ := fun X Y h =>
      hφ_inj (by have := congrArg Matrix.transpose h; simpa [ψ, transLin] using this)
    have hψ_r1 : ∀ A, IsRankLeOne A → IsRankLeOne (ψ A) := fun A hA => by
      rcases hφ_rank1 A hA with ⟨u, v, huv⟩
      exact ⟨v, u, by
        change (φ A)ᵀ = _
        rw [huv]; apply Matrix.ext; intro r c; simp [mul_comm]⟩
    have hv₀_ne : v₀ ≠ 0 := fun h => by
      have h0 : φ (Matrix.single z0 z0 1) = 0 := by rw [h00, h]; ext r c; simp
      have := congrFun (congrFun (hφ_inj (h0.trans (map_zero φ).symm)) z0) z0
      simp [Matrix.single] at this
    obtain ⟨c₀, hc₀⟩ : ∃ c₀, v₀ c₀ ≠ 0 := by
      by_contra h; push Not at h; exact hv₀_ne (funext h)
    obtain ⟨C', D', hCD'⟩ := hclassify ψ hψ_inj hψ_r1
      ⟨v₀, u₀, fun c => (v₁ c₀ * (v₀ c₀)⁻¹) * u₁ c, by
        change (φ (Matrix.single z0 z0 1))ᵀ = _
        rw [h00]; apply Matrix.ext; intro r c; simp [mul_comm], by
        change (φ (Matrix.single z0 z1 1))ᵀ = _
        rw [h01]; apply Matrix.ext; intro r c; simp only [Matrix.transpose_apply, Matrix.of_apply]
        have := hv c₀ r
        calc u₁ c * v₁ r = v₁ r * u₁ c := mul_comm _ _
          _ = (v₀ c₀ * v₁ r) * (v₀ c₀)⁻¹ * u₁ c := by field_simp [hc₀]
          _ = (v₀ r * v₁ c₀) * (v₀ c₀)⁻¹ * u₁ c := by rw [this]
          _ = v₀ r * (v₁ c₀ * (v₀ c₀)⁻¹ * u₁ c) := by ring⟩
    let C : GL (Fin w) F :=
      { val := (D' : Matrix _ _ F)ᵀ
        inv := ((D'⁻¹ : GL _ F) : Matrix _ _ F)ᵀ
        val_inv := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
        inv_val := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one] }
    let D : GL (Fin w) F :=
      { val := (C' : Matrix _ _ F)ᵀ
        inv := ((C'⁻¹ : GL _ F) : Matrix _ _ F)ᵀ
        val_inv := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
        inv_val := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one] }
    refine ⟨C, D, Or.inr fun X => ?_⟩
    have h1 := congrArg Matrix.transpose (hCD' X)
    simp only [ψ, LinearMap.comp_apply, transLin, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.transpose_transpose, Matrix.transpose_mul] at h1
    simpa [C, D, Matrix.mul_assoc] using h1

end

end CslibFrontier
