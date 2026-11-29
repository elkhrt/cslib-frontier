module

public import CslibFrontier.Computability.Circuit.Arithmetic.Symmetric.ComplexityReduction
public import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.VNPComplete
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# VNP-Complete Symmetric Polynomial Families

Proves that symmetrizing any `VNP`-complete family over `ℂ` yields a symmetric polynomial family
that is `VNP`-complete under `c`-reductions:

* `symFamily_mem_VNP`: closure of `VNP R` under symmetrization over any commutative ring `R`.
* `isCReduction_self_symFamily`: every `p`-family over `ℂ` `c`-reduces to its symmetrization.
* `isVNPCComplete_symFamily`: symmetrizing any `VNP`-complete family over `ℂ` yields a symmetric
  family that is `VNP`-complete under `c`-reductions.
* `symPermFamily`, `symPermFamily_isVNPCComplete`, `symPermFamily_not_mem_VP_of_VP_ne_VNP`: the
  symmetrized permanent family is symmetric, `VNP`-complete under `c`-reductions, and outside
  `VP ℂ` whenever `VP ℂ ≠ VNP ℂ`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic Finset MvPolynomial

universe u

section HardSymmetric

/-- If `f ∈ VNP R` over any commutative ring `R`, then `symFamily f ∈ VNP R`. -/
theorem symFamily_mem_VNP {R : Type u} [CommRing R] {f : PolynomialFamily R} (hf : f ∈ VNP R) :
    symFamily f ∈ VNP R := by
  obtain ⟨m, g, ⟨⟨hvars, hdeg⟩, c, hc_size, hc_eq⟩, hfg⟩ := hf
  have hfv : PolynomiallyBounded f.vars := hvars.mono_of_le fun _ ↦ Nat.le_add_right _ _
  let subst : ∀ n, Fin (f.vars n + m n) → MvPolynomial (Fin (f.vars n + m n)) R := fun n ↦
    Fin.append
      (fun i : Fin (f.vars n) ↦ rename (Fin.castAdd (m n)) (esymm (Fin (f.vars n)) R (i.1 + 1)))
      (fun j : Fin (m n) ↦ X (Fin.natAdd (f.vars n) j))
  let gSym : ∀ n, MvPolynomial (Fin (f.vars n + m n)) R := fun n ↦ aeval (subst n) (g n)
  have hdeg_gSym : ∀ n, (gSym n).totalDegree ≤ (f.vars n + 1) * (g n).totalDegree := by
    intro n
    refine totalDegree_aeval_le_mul (fun v ↦ ?_) (g n)
    induction v using Fin.addCases with
    | left i =>
      simp only [subst, Fin.append_left]
      refine (totalDegree_rename_le _ _).trans ((totalDegree_esymm_le (R := R) _ _).trans ?_)
      have := i.2
      omega
    | right j =>
      simp only [subst, Fin.append_right]
      exact (totalDegree_monomial_le _ _).trans (by simp)
  have hcirc_gSym : ∀ n, ∃ c' : Circuit (arithSignature R) (f.vars n + m n) 1,
      c'.polynomial 0 = gSym n ∧ c'.size ≤ 2 * (f.vars n) ^ 2 + 2 + (c n).size := by
    intro n
    obtain ⟨ce, hce, hce_size⟩ := exists_circuit_esymm_all (K := R) (f.vars n)
    let cLeft : Circuit (arithSignature R) (f.vars n + m n) (f.vars n) :=
      ce.mapInputs (Fin.castAdd (m n))
    let cRight : Circuit (arithSignature R) (f.vars n + m n) (m n) :=
      Circuit.wiring (arithSignature R) (Fin.natAdd (f.vars n))
    let cSubst : Circuit (arithSignature R) (f.vars n + m n) (f.vars n + m n) :=
      cLeft.append cRight
    let cTot := (c n).comp cSubst
    refine ⟨cTot, ?_, ?_⟩
    · rw [Circuit.polynomial, Circuit.eval_comp, ← Circuit.aeval_polynomial_mvPolynomial, hc_eq n]
      refine congrArg (fun φ ↦ aeval φ (g n)) (funext fun v ↦ ?_)
      induction v using Fin.addCases with
      | left i =>
        simp only [cSubst, cLeft, Circuit.eval_append, Fin.append_left, Circuit.eval_mapInputs,
          subst]
        change ce.eval (arithInterpretationWith R C) (X ∘ Fin.castAdd (m n)) i = _
        rw [← Circuit.aeval_polynomial_mvPolynomial, hce i]
        have hren : aeval (X ∘ Fin.castAdd (m n)) =
            (rename (Fin.castAdd (m n)) :
              MvPolynomial (Fin (f.vars n)) R →ₐ[R] MvPolynomial (Fin (f.vars n + m n)) R) :=
          MvPolynomial.algHom_ext fun j ↦ by simp
        rw [hren]
      | right j =>
        simp [cSubst, cRight, Circuit.eval_append, Circuit.eval_wiring, subst]
    · simp only [cTot, cSubst, cLeft, cRight, Circuit.size_comp, Circuit.size_append,
        Circuit.mapInputs_size, Circuit.size_wiring, add_zero]
      omega
  choose cSym hcSym_eq hcSym_size using hcirc_gSym
  have hgSym_VP : (⟨fun n ↦ f.vars n + m n, gSym⟩ : PolynomialFamily R) ∈ VP R := by
    refine ⟨⟨hvars, ((hfv.add (PolynomiallyBounded.const 1)).mul hdeg).mono_of_le hdeg_gSym⟩,
      cSym, ?_, hcSym_eq⟩
    exact (((PolynomiallyBounded.const 2).mul (hfv.pow 2)).add
      (PolynomiallyBounded.const 2) |>.add hc_size).mono_of_le hcSym_size
  refine ⟨m, gSym, hgSym_VP, fun n ↦ ?_⟩
  change symPoly (f.poly n) = booleanSum (m n) (gSym n)
  rw [hfg n, symPoly_eq_aeval, booleanSum, booleanSum, map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  change ((aeval (fun i : Fin (f.vars n) ↦ esymm (Fin (f.vars n)) R (i.1 + 1))).comp
      (projection (booleanAssignment e))) (g n) =
    ((projection (booleanAssignment e)).comp (aeval (subst n))) (g n)
  congr 1
  refine MvPolynomial.algHom_ext fun v ↦ ?_
  induction v using Fin.addCases with
  | left i =>
    simp only [AlgHom.comp_apply, projection_X, booleanAssignment, Fin.append_left, Sum.elim_inl,
      aeval_X, subst]
    change esymm (Fin (f.vars n)) R (i.1 + 1) =
      ((projection (booleanAssignment e)).comp (rename (Fin.castAdd (m n))))
        (esymm (Fin (f.vars n)) R (i.1 + 1))
    have hcomp_id : (projection (booleanAssignment e)).comp (rename (Fin.castAdd (m n))) =
        AlgHom.id R (MvPolynomial (Fin (f.vars n)) R) := by
      refine MvPolynomial.algHom_ext fun k ↦ ?_
      simp [booleanAssignment]
    rw [hcomp_id, AlgHom.id_apply]
  | right j =>
    simp [booleanAssignment, subst]

/-- Every `p`-family over `ℂ` `c`-reduces to its symmetrization (`f ≤_c symFamily f`). -/
theorem isCReduction_self_symFamily {f : PolynomialFamily ℂ} (hf : f.IsPFamily) :
    IsCReduction f (symFamily f) := by
  refine ⟨id, PolynomiallyBounded.id, ?_⟩
  have hb : PolynomiallyBounded fun n ↦
      32 * (f.vars n + 1) ^ 2 * ((f.poly n).totalDegree + 1) ^ 4 + 4 :=
    (((PolynomiallyBounded.const 32).mul ((hf.1.add (PolynomiallyBounded.const 1)).pow 2)).mul
      ((hf.2.add (PolynomiallyBounded.const 1)).pow 4)).add (PolynomiallyBounded.const 4)
  exact hb.mono_of_le fun n ↦ oracleCircuitComplexity_symPoly_poly_bound (f.poly n)

/-- `VNP`-completeness of symmetrized families: let `f` be a `VNP`-complete family over
`ℂ`. Then `symFamily f` is a family of symmetric polynomials that is `VNP`-complete under
`c`-reductions. -/
theorem isVNPCComplete_symFamily {f : PolynomialFamily ℂ} (hf : IsVNPComplete f) :
    (∀ n, IsSymmetric ((symFamily f).poly n)) ∧ IsVNPCComplete (symFamily f) := by
  refine ⟨fun n ↦ isSymmetric_symPoly (f.poly n), symFamily_mem_VNP hf.1, fun g hg ↦ ?_⟩
  have hgf : IsCReduction g f := isCReduction_of_isPProjection (VNP.isPFamily hf.1) (hf.2 g hg)
  have hfs : IsCReduction f (symFamily f) := isCReduction_self_symFamily (VNP.isPFamily hf.1)
  exact hgf.trans hfs

/-- The symmetrized permanent family `((Perm_n)_Sym)_{n ∈ ℕ}` over `ℂ`. -/
@[expose] noncomputable def symPermFamily : PolynomialFamily ℂ :=
  symFamily (permFamily ℂ)

/-- Every member of `symPermFamily` is a symmetric polynomial. -/
theorem symPermFamily_isSymmetric (n : ℕ) : IsSymmetric (symPermFamily.poly n) :=
  isSymmetric_symPoly ((permFamily ℂ).poly n)

/-- The symmetrized permanent family `symPermFamily` is `VNP`-complete
under `c`-reductions over `ℂ`. -/
theorem symPermFamily_isVNPCComplete : IsVNPCComplete symPermFamily :=
  (isVNPCComplete_symFamily (permFamily_isVNPComplete (by norm_num : (2 : ℂ) ≠ 0))).2

/-- Assuming Valiant's hypothesis `VP ℂ ≠ VNP ℂ`, the symmetric
polynomial family `symPermFamily` does not belong to `VP ℂ`. -/
theorem symPermFamily_not_mem_VP_of_VP_ne_VNP (hsep : VP ℂ ≠ VNP ℂ) :
    symPermFamily ∉ VP ℂ :=
  symPermFamily_isVNPCComplete.not_mem_VP_of_VP_ne_VNP hsep

/-! ### Unconditional non-degenerate witnesses -/

/-- Concrete witness for `symPoly` on a non-symmetric bivariate polynomial `f = x_0^2 + x_1`:
`symPoly (x_0^2 + x_1) = (x_0 + x_1)^2 + x_0 * x_1`, which is symmetric and non-constant. -/
theorem witness_symPoly_quadratic :
    let f : MvPolynomial (Fin 2) ℂ := X 0 ^ 2 + X 1
    symPoly f = (X 0 + X 1) ^ 2 + X 0 * X 1 ∧
    IsSymmetric (symPoly f) ∧
    symPoly f ≠ 0 := by
  intro f
  have h1 : esymm (Fin 2) ℂ 1 = X 0 + X 1 := by
    rw [esymm_eq_sum_subtype]
    have hu : (Finset.univ : Finset { t : Finset (Fin 2) // t.card = 1 }) =
        {⟨{(0 : Fin 2)}, rfl⟩, ⟨{(1 : Fin 2)}, rfl⟩} := by decide
    rw [hu, Finset.sum_pair (by decide)]
    simp
  have h2 : esymm (Fin 2) ℂ 2 = X 0 * X 1 := by
    rw [esymm_eq_sum_subtype]
    have hu : (Finset.univ : Finset { t : Finset (Fin 2) // t.card = 2 }) =
        {⟨{(0 : Fin 2), (1 : Fin 2)}, rfl⟩} := by decide
    rw [hu, Finset.sum_singleton, Finset.prod_pair (by decide)]
  have hsym_eq : symPoly f = (X 0 + X 1) ^ 2 + X 0 * X 1 := by
    rw [symPoly_eq_aeval]
    simp [f, h1, h2]
  refine ⟨hsym_eq, isSymmetric_symPoly f, ?_⟩
  intro h0
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : ℂ))) (hsym_eq.symm.trans h0)
  norm_num at hev

private theorem eval_aeval_self {n m : ℕ} (v : Fin n → ℂ)
    (φ : Fin m → MvPolynomial (Fin n) ℂ) (p : MvPolynomial (Fin m) ℂ) :
    MvPolynomial.eval v (aeval φ p) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval v (φ i)) p := by
  have h1 : ∀ {k} (w : Fin k → ℂ) (q : MvPolynomial (Fin k) ℂ),
      MvPolynomial.eval w q = aeval w q := fun _ _ ↦ rfl
  rw [h1, h1]
  have hcomp : (MvPolynomial.aeval v).comp (MvPolynomial.aeval φ) =
      MvPolynomial.aeval (fun i ↦ MvPolynomial.eval v (φ i)) :=
    MvPolynomial.algHom_ext fun i ↦ by simp only [AlgHom.comp_apply, aeval_X, h1]
  exact congrArg (fun ψ ↦ ψ p) hcomp

/-- Concrete witness for `symPermFamily`: `symPermFamily.poly 2` is a non-constant symmetric
polynomial in `4` variables (vanishing at `0` and taking value `28 ≠ 0` at `(1, 1, 1, 1)`). -/
theorem witness_symPermFamily_two :
    IsSymmetric (symPermFamily.poly 2) ∧
    MvPolynomial.eval (fun _ : Fin 4 ↦ (0 : ℂ)) (symPermFamily.poly 2) = 0 ∧
    MvPolynomial.eval (fun _ : Fin 4 ↦ (1 : ℂ)) (symPermFamily.poly 2) ≠ 0 := by
  refine ⟨symPermFamily_isSymmetric 2, ?_, ?_⟩
  · change MvPolynomial.eval (fun _ : Fin 4 ↦ (0 : ℂ)) (symPoly (genericMatrix ℂ 2).permanent) = 0
    rw [symPoly_eq_aeval, eval_aeval_self]
    have hes : ∀ i : Fin 4, MvPolynomial.eval (fun _ : Fin 4 ↦ (0 : ℂ))
        (esymm (Fin 4) ℂ (i.1 + 1)) = 0 := by
      intro i
      rw [esymm_eq_sum_subtype, map_sum]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by have := s.2; omega : 0 < s.1.card)
      rw [map_prod]
      exact Finset.prod_eq_zero ha (by simp)
    simp only [hes, Matrix.permanent, map_sum]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 2)) (by simp [genericMatrix])
  · change MvPolynomial.eval (fun _ : Fin 4 ↦ (1 : ℂ)) (symPoly (genericMatrix ℂ 2).permanent) ≠ 0
    rw [symPoly_eq_aeval, eval_aeval_self]
    have hes : ∀ i : Fin 4, MvPolynomial.eval (fun _ : Fin 4 ↦ (1 : ℂ))
        (esymm (Fin 4) ℂ (i.1 + 1)) = (Nat.choose 4 (i.1 + 1) : ℂ) := by
      intro i
      rw [esymm_eq_sum_subtype, map_sum]
      have hcard : Fintype.card { s : Finset (Fin 4) // s.card = i.1 + 1 } =
          Nat.choose 4 (i.1 + 1) := by
        fin_cases i <;> decide
      simp [hcard]
    have hperm : (genericMatrix ℂ 2).permanent =
        X 0 * X 3 + X 1 * X 2 := by
      rw [Matrix.permanent]
      have hfin : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
      rw [hfin, Finset.sum_pair (by decide), Fin.prod_univ_two, Fin.prod_univ_two]
      simp only [Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
        genericMatrix, Matrix.of_apply]
      have h00 : finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) = 0 := by decide
      have h11 : finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)) = 3 := by decide
      have h10 : finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)) = 2 := by decide
      have h01 : finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) = 1 := by decide
      rw [h00, h11, h10, h01]
      ring
    rw [hperm]
    have hc2 : Nat.choose 4 2 = 6 := by decide
    simp [hes, hc2]
    norm_num

end HardSymmetric

end CslibFrontier.Computability.Circuit.Arithmetic
