module

public import Mathlib.LinearAlgebra.Lagrange
public import CslibFrontier.Computability.Circuit.Arithmetic.OracleComplexity
import CslibFrontier.Foundations.Data.Polynomial.InterpolationCoeff
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-!
# Homogeneous Component Extraction, Strassen Homogenization, and Elementary Symmetric Circuits

Establishes homogeneous-component extraction and elementary symmetric polynomial circuit bounds:

* Oracle homogeneous-component extraction (`oracleCircuitComplexity_homogeneousComponent_le`) via
  Lagrange interpolation over any field of characteristic zero, together with one-shot low-degree
  composition extraction (`oracleCircuitComplexity_lowDegree_comp_le`).
* Strassen's multi-output homogenization over any commutative semiring
  (`exists_homogenized_circuit`, `arithMultiComplexity_homogeneousComponents_le`,
  `arithCircuitComplexity_sum_homogeneousComponents_le`).
* Dynamic-programming arithmetic circuits computing `e_1^n, …, e_n^n` simultaneously in at most
  `2 n^2 + 2` gates (`exists_circuit_esymm_all`, `arithCircuitComplexity_symPoly_le`).
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open Cslib.Circuits Cslib.Circuits.Arithmetic Finset MvPolynomial

universe u

/-! ### Scaling polynomial and Lagrange interpolation of homogeneous components -/

section Interpolation

variable {K : Type u} [Field K]

/-- The univariate polynomial `f(Y · x_1, …, Y · x_n) ∈ (K[x_1, …, x_n])[Y]`, whose `m`-th
coefficient is the homogeneous component `homogeneousComponent m f`. -/
private noncomputable def scalePoly {n : ℕ} (f : MvPolynomial (Fin n) K) :
    Polynomial (MvPolynomial (Fin n) K) :=
  ∑ m ∈ range (f.totalDegree + 1), Polynomial.monomial m (homogeneousComponent m f)

private theorem coeff_scalePoly {n : ℕ} (f : MvPolynomial (Fin n) K) (m : ℕ) :
    (scalePoly f).coeff m = homogeneousComponent m f := by
  rw [scalePoly, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  by_cases hm : m < f.totalDegree + 1
  · rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm
      simp [Polynomial.coeff_monomial, hkm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hm) hnot
  · rw [Finset.sum_eq_zero]
    · symm
      ext d
      rw [coeff_homogeneousComponent]
      split_ifs with hdm
      · by_contra hne
        have hle : d.degree ≤ f.totalDegree := le_totalDegree (mem_support_iff.mpr hne)
        omega
      · rfl
    · intro k hk
      have hklt := Finset.mem_range.mp hk
      simp [Polynomial.coeff_monomial, show k ≠ m by omega]

private theorem natDegree_scalePoly_le {n : ℕ} (f : MvPolynomial (Fin n) K) :
    (scalePoly f).natDegree ≤ f.totalDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [coeff_scalePoly]
  ext d
  rw [coeff_homogeneousComponent]
  split_ifs with hdm
  · by_contra hne
    have hle : d.degree ≤ f.totalDegree := le_totalDegree (mem_support_iff.mpr hne)
    omega
  · rfl

/-- Evaluating a homogeneous polynomial of degree `m` at `α · X` multiplies it by `α ^ m`. -/
theorem aeval_C_mul_X_of_isHomogeneous {R : Type*} [CommSemiring R] {n m : ℕ}
    {p : MvPolynomial (Fin n) R} (hp : p.IsHomogeneous m) (α : R) :
    aeval (fun i : Fin n ↦ C α * X i) p = C (α ^ m) * p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [aeval_monomial, algebraMap_eq]
  have hdeg : d.degree = m := by
    have h := hp (mem_support_iff.mp hd)
    simpa [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum] using h
  have hprod : (d.prod fun i k ↦ (C α * X i) ^ k) = C (α ^ m) * monomial d 1 := by
    rw [Finsupp.prod]
    calc
      ∏ i ∈ d.support, (C α * X i) ^ d i
          = ∏ i ∈ d.support, (C α ^ d i * X i ^ d i) :=
            Finset.prod_congr rfl fun i _ ↦ mul_pow (C α) (X i) (d i)
      _ = (∏ i ∈ d.support, C α ^ d i) * ∏ i ∈ d.support, X i ^ d i :=
            Finset.prod_mul_distrib
      _ = C α ^ (∑ i ∈ d.support, d i) * ∏ i ∈ d.support, X i ^ d i := by
            rw [Finset.prod_pow_eq_pow_sum]
      _ = C (α ^ m) * monomial d 1 := by
            have hsum : ∑ i ∈ d.support, d i = m := by simpa [Finsupp.degree_apply] using hdeg
            rw [hsum, ← map_pow]
            congr 1
            rw [monomial_eq, map_one, one_mul, Finsupp.prod]
  rw [hprod]
  calc
    C (p.coeff d) * (C (α ^ m) * monomial d 1)
        = C (α ^ m) * (C (p.coeff d) * monomial d 1) := by ring
    _ = C (α ^ m) * monomial d (p.coeff d) := by rw [C_mul_monomial, mul_one]

private theorem eval_scalePoly {n : ℕ} (f : MvPolynomial (Fin n) K) (α : K) :
    (scalePoly f).eval (C α) = aeval (fun i : Fin n ↦ C α * X i) f := by
  have hsum : f = ∑ m ∈ range (f.totalDegree + 1), homogeneousComponent m f :=
    (sum_homogeneousComponent f).symm
  conv_rhs => rw [hsum]
  rw [scalePoly, ← Polynomial.coe_evalRingHom, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial,
    aeval_C_mul_X_of_isHomogeneous (homogeneousComponent_isHomogeneous m f), map_pow, mul_comm]

/-- Lagrange interpolation formula expressing `homogeneousComponent m f` as a `K`-linear
combination of the `D + 1` scaled evaluations `f(j · x_1, …, j · x_n)` (`0 ≤ j ≤ D`) whenever
`f.totalDegree ≤ D` and `CharZero K`. -/
theorem homogeneousComponent_eq_sum_lagrange [CharZero K] {n D : ℕ}
    {f : MvPolynomial (Fin n) K} (hD : f.totalDegree ≤ D) (m : ℕ) :
    homogeneousComponent m f =
      ∑ j ∈ range (D + 1),
        C ((Lagrange.basis (range (D + 1)) (fun j : ℕ ↦ (j : K)) j).coeff m) *
          aeval (fun i : Fin n ↦ C (j : K) * X i) f := by
  have hdeg : (scalePoly f).natDegree < #(range (D + 1)) := by
    rw [Finset.card_range]
    exact Nat.lt_succ_of_le ((natDegree_scalePoly_le f).trans hD)
  have hlag := Lagrange.coeff_eq_sum_coeff_basis_smul_eval
    (K := K) (R := MvPolynomial (Fin n) K)
    (s := range (D + 1)) (v := fun j : ℕ ↦ (j : K))
    Nat.cast_injective.injOn hdeg m
  rw [coeff_scalePoly] at hlag
  rw [hlag]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_C_mul, algebraMap_eq, eval_scalePoly]

/-- Oracle homogeneous component extraction via Lagrange interpolation: over any field `K` of
characteristic zero, for any `f ∈ K[x_1, …, x_n]` of degree `d = deg(f)` and any `m : ℕ`,
`L^f(f^{[m]}) ≤ (d + 1) · (n + 5) + 1 = O(n d)`. -/
theorem oracleCircuitComplexity_homogeneousComponent_le [CharZero K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) (m : ℕ) :
    oracleCircuitComplexity f (homogeneousComponent m f) ≤
      (f.totalDegree + 1) * (n + 5) + 1 := by
  set d := f.totalDegree
  let coeffL : ℕ → K := fun j ↦
    (Lagrange.basis (range (d + 1)) (fun j : ℕ ↦ (j : K)) j).coeff m
  let s₀ : Set ((Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K) :=
    inputs n ∪ {fun _ ↦ (0 : MvPolynomial (Fin n) K)}
  have h0 : Synthesis (arithOracleInterpretation f) (inputs n)
      {fun _ : Fin n → MvPolynomial (Fin n) K ↦ (0 : MvPolynomial (Fin n) K)} 1 := by
    simpa only [map_zero] using synthesis_oracle_const (g := f) (0 : K)
  have hterm : ∀ j ∈ range (d + 1),
      Synthesis (arithOracleInterpretation f) s₀
        {fun x ↦ C (coeffL j) * aeval (fun i ↦ C (j : K) * x i) f} (n + 4) := by
    intro j _
    let s₁ := s₀ ∪ {fun _ : Fin n → MvPolynomial (Fin n) K ↦ C (j : K)}
    have hcj : Synthesis (arithOracleInterpretation f) s₀
        {fun _ : Fin n → MvPolynomial (Fin n) K ↦ C (j : K)} 1 :=
      synthesis_oracle_const (j : K)
    have hmul : ∀ i : Fin n, Synthesis (arithOracleInterpretation f) s₁
        {fun x ↦ C (j : K) * x i} 1 := fun i ↦
      synthesis_oracle_mul (Set.mem_union_right _ rfl)
        (Set.mem_union_left _ (Set.mem_union_left _ ⟨i, rfl⟩))
    have hscaled : Synthesis (arithOracleInterpretation f) s₁
        (Set.range fun i : Fin n ↦ fun x ↦ C (j : K) * x i) n := by
      simpa using Synthesis.family (fun i : Fin n ↦ fun x ↦ C (j : K) * x i) (fun _ ↦ 1) hmul
    have horacle : Synthesis (arithOracleInterpretation f) s₀
        {fun x ↦ aeval (fun i ↦ C (j : K) * x i) f} (n + 2) := by
      have h12 := (hcj.trans (hscaled.trans
        (synthesis_oracle_call (fun i x ↦ C (j : K) * x i)
          (fun i ↦ Set.mem_union_right _ ⟨i, rfl⟩))))
      exact h12.mono Set.Subset.rfl Set.Subset.rfl (by omega)
    have hcl : Synthesis (arithOracleInterpretation f) s₀
        {fun _ : Fin n → MvPolynomial (Fin n) K ↦ C (coeffL j)} 1 :=
      synthesis_oracle_const (coeffL j)
    have hcomb := hcl.combine horacle
      (synthesis_oracle_mul (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    exact hcomb.mono Set.Subset.rfl Set.Subset.rfl (by omega)
  have hsum := synthesis_oracle_sum (range (d + 1))
    (fun j x ↦ C (coeffL j) * aeval (fun i ↦ C (j : K) * x i) f)
    (fun _ ↦ n + 4) (Set.mem_union_right _ rfl) hterm
  have hfull := h0.trans hsum
  refine (oracleCircuitComplexity_le_of_synthesis ?_ hfull).trans ?_
  · exact (homogeneousComponent_eq_sum_lagrange (le_refl d) m).symm
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring_nf
    omega

/-- **One-shot oracle low-degree extraction:** Suppose `cD` is a plain arithmetic circuit of size
`cD.size` computing all homogeneous components `D_p^{[r]}` (`p : Fin k`, `r : Fin (d + 1)`) of
polynomials `D_p = ∑ r, D_p^{[r]}`. Let `h = aeval D g` have total degree at most `degH`. Then
the low-degree truncation `∑ m ∈ range (d + 1), homogeneousComponent m h` has `g`-oracle
complexity at most `cD.size + (degH + 1) * (k * (3 * (d + 1)) + 4) + 1`. -/
theorem oracleCircuitComplexity_lowDegree_comp_le [CharZero K] {n k d degH : ℕ}
    (g : MvPolynomial (Fin k) K)
    (D : Fin k → MvPolynomial (Fin n) K)
    (cD : Circuit (arithSignature K) n (k * (d + 1)))
    (hcD : ∀ (p : Fin k) (r : Fin (d + 1)),
      cD.polynomial (finProdFinEquiv (p, r)) = homogeneousComponent r.1 (D p))
    (hD_eq : ∀ p : Fin k, D p = ∑ r : Fin (d + 1), homogeneousComponent r.1 (D p))
    (hdeg : (aeval D g).totalDegree ≤ degH) :
    oracleCircuitComplexity g
        (∑ m ∈ range (d + 1), homogeneousComponent m (aeval D g)) ≤
      cD.size + (degH + 1) * (k * (3 * (d + 1)) + 4) + 1 := by
  set h := aeval D g
  let wL : ℕ → K := fun j ↦
    ∑ m ∈ range (d + 1), (Lagrange.basis (range (degH + 1)) (fun j : ℕ ↦ (j : K)) j).coeff m
  have htrunc :
      ∑ m ∈ range (d + 1), homogeneousComponent m h =
        ∑ j ∈ range (degH + 1),
          C (wL j) * aeval (fun p : Fin k ↦
            ∑ r : Fin (d + 1), C ((j : K) ^ r.1) * homogeneousComponent r.1 (D p)) g := by
    have step1 : ∑ m ∈ range (d + 1), homogeneousComponent m h =
        ∑ j ∈ range (degH + 1),
          C (wL j) * aeval (fun i : Fin n ↦ C (j : K) * X i) h := by
      simp_rw [homogeneousComponent_eq_sum_lagrange hdeg]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul, ← map_sum]
    rw [step1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    change ((aeval (fun i : Fin n ↦ C (j : K) * X i)).comp (aeval D)) g = _
    congr 1
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    simp only [AlgHom.comp_apply, aeval_X]
    conv_lhs => rw [hD_eq p]
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact aeval_C_mul_X_of_isHomogeneous (homogeneousComponent_isHomogeneous r.1 (D p)) (j : K)
  let compFn : Fin (k * (d + 1)) →
      (Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K :=
    fun idx x ↦ cD.eval (arithInterpretationWith K C) x idx
  have hcomp_syn : Synthesis (arithOracleInterpretation g) (inputs n) (Set.range compFn)
      cD.size := by
    intro g₁ p₁ hp₁
    have := arithToOracleHom_preserves (n := n) g
    let cO := cD.mapOp (arithToOracleHom K k)
    let p₂ := p₁.append Wire.input cO.program
    refine ⟨g₁ + cO.size, p₂, by simp [cO], ?_, ?_⟩
    · intro fn hfn
      obtain ⟨w, hw⟩ := mem_available.mp hfn
      refine mem_available.mpr ⟨w.castAdd cO.size, fun x ↦ ?_⟩
      exact (Program.trace_append_castAdd p₁ Wire.input
        (arithOracleInterpretation g) x cO.program w).trans (hw x)
    · rintro _ ⟨idx, rfl⟩
      refine mem_available.mpr ⟨Program.appendedWire Wire.input (cO.outputs idx), fun x ↦ ?_⟩
      change (p₁.append Wire.input cO.program).trace (arithOracleInterpretation g) x
        (Program.appendedWire Wire.input (cO.outputs idx)) = compFn idx x
      rw [Program.trace_append_appendedWire]
      change cO.eval (arithOracleInterpretation g)
        (fun i ↦ p₁.trace (arithOracleInterpretation g) x (.input i)) idx = _
      simp only [Program.trace_input, cO, Circuit.eval_mapOp (I := arithInterpretationWith K C),
        compFn]
  let s₁ := (inputs n ∪ Set.range compFn) ∪ {fun _ : Fin n → MvPolynomial (Fin n) K ↦ (0 : _)}
  have h0 : Synthesis (arithOracleInterpretation g) (inputs n ∪ Set.range compFn)
      {fun _ : Fin n → MvPolynomial (Fin n) K ↦ (0 : MvPolynomial (Fin n) K)} 1 := by
    simpa only [map_zero] using synthesis_oracle_const (g := g) (0 : K)
  have hterm : ∀ j ∈ range (degH + 1),
      Synthesis (arithOracleInterpretation g) s₁
        {fun x ↦ C (wL j) * aeval (fun p : Fin k ↦
          ∑ r : Fin (d + 1), C ((j : K) ^ r.1) * compFn (finProdFinEquiv (p, r)) x) g}
        (k * (3 * (d + 1)) + 3) := by
    intro j _
    have hD_scaled : ∀ p : Fin k,
        Synthesis (arithOracleInterpretation g) s₁
          {fun x ↦ ∑ r : Fin (d + 1), C ((j : K) ^ r.1) * compFn (finProdFinEquiv (p, r)) x}
          (3 * (d + 1)) := by
      intro p
      have hsummand : ∀ r ∈ (Finset.univ : Finset (Fin (d + 1))),
          Synthesis (arithOracleInterpretation g) s₁
            {fun x ↦ C ((j : K) ^ r.1) * compFn (finProdFinEquiv (p, r)) x} 2 := by
        intro r _
        have hc : Synthesis (arithOracleInterpretation g) s₁
            {fun _ : Fin n → MvPolynomial (Fin n) K ↦ C ((j : K) ^ r.1)} 1 :=
          synthesis_oracle_const ((j : K) ^ r.1)
        have hm : Synthesis (arithOracleInterpretation g)
            (s₁ ∪ {fun _ ↦ C ((j : K) ^ r.1)})
            {fun x ↦ C ((j : K) ^ r.1) * compFn (finProdFinEquiv (p, r)) x} 1 :=
          synthesis_oracle_mul (Set.mem_union_right _ rfl)
            (Set.mem_union_left _ (Set.mem_union_left _
              (Set.mem_union_right _ ⟨finProdFinEquiv (p, r), rfl⟩)))
        exact hc.trans hm
      have hs := synthesis_oracle_sum Finset.univ
        (fun r : Fin (d + 1) ↦ fun x ↦ C ((j : K) ^ r.1) * compFn (finProdFinEquiv (p, r)) x)
        (fun _ ↦ 2) (Set.mem_union_right _ rfl) hsummand
      exact hs.mono Set.Subset.rfl Set.Subset.rfl (by simp [mul_comm])
    have hfam := Synthesis.family
      (fun p : Fin k ↦ fun x ↦
        ∑ r : Fin (d + 1), C ((j : K) ^ r.1) * compFn (finProdFinEquiv (p, r)) x)
      (fun _ ↦ 3 * (d + 1)) hD_scaled
    have hcall := hfam.trans (synthesis_oracle_call
      (fun p x ↦ ∑ r : Fin (d + 1), C ((j : K) ^ r.1) * compFn (finProdFinEquiv (p, r)) x)
      (fun p ↦ Set.mem_union_right _ ⟨p, rfl⟩))
    have hcw : Synthesis (arithOracleInterpretation g) s₁
        {fun _ : Fin n → MvPolynomial (Fin n) K ↦ C (wL j)} 1 :=
      synthesis_oracle_const (wL j)
    have hcomb := hcw.combine hcall
      (synthesis_oracle_mul (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    exact hcomb.mono Set.Subset.rfl Set.Subset.rfl (by simp; omega)
  have hsum := synthesis_oracle_sum (range (degH + 1))
    (fun j x ↦ C (wL j) * aeval (fun p : Fin k ↦
      ∑ r : Fin (d + 1), C ((j : K) ^ r.1) * compFn (finProdFinEquiv (p, r)) x) g)
    (fun _ ↦ k * (3 * (d + 1)) + 3) (Set.mem_union_right _ rfl) hterm
  have hfull := hcomp_syn.trans (h0.trans hsum)
  refine (oracleCircuitComplexity_le_of_synthesis ?_ hfull).trans ?_
  · rw [htrunc]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    refine congrArg (fun φ ↦ aeval φ g) (funext fun p ↦ ?_)
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← hcD p r]
    rfl
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring_nf
    omega

end Interpolation

/-! ### Strassen Homogenization -/

section StrassenHomogenization

variable {K : Type u} [CommSemiring K]

private theorem homogeneousComponent_mul {n : ℕ} (p q : MvPolynomial (Fin n) K) (r : ℕ) :
    homogeneousComponent r (p * q) =
      ∑ j ∈ Finset.antidiagonal r, homogeneousComponent j.1 p * homogeneousComponent j.2 q := by
  ext d
  rw [coeff_homogeneousComponent, coeff_sum]
  by_cases hdr : d.degree = r
  · simp only [hdr, ↓reduceIte, coeff_mul]
    have hsum : ∀ x ∈ Finset.antidiagonal d,
        p.coeff x.1 * q.coeff x.2 =
          ∑ j ∈ Finset.antidiagonal r,
            (homogeneousComponent j.1 p).coeff x.1 * (homogeneousComponent j.2 q).coeff x.2 := by
      intro x hx
      rw [Finset.mem_antidiagonal] at hx
      have hdeg_add : x.1.degree + x.2.degree = r := by
        rw [← map_add, hx, hdr]
      rw [Finset.sum_eq_single (x.1.degree, x.2.degree)]
      · simp [coeff_homogeneousComponent]
      · intro j _ hjne
        simp only [coeff_homogeneousComponent]
        by_cases h1 : x.1.degree = j.1
        · have h2 : x.2.degree ≠ j.2 := fun h2 ↦ hjne (Prod.ext h1.symm h2.symm)
          simp [h1, h2]
        · simp [h1]
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr hdeg_add) hnot
    calc
      ∑ x ∈ Finset.antidiagonal d, p.coeff x.1 * q.coeff x.2
          = ∑ x ∈ Finset.antidiagonal d, ∑ j ∈ Finset.antidiagonal r,
              (homogeneousComponent j.1 p).coeff x.1 * (homogeneousComponent j.2 q).coeff x.2 :=
            Finset.sum_congr rfl hsum
      _ = ∑ j ∈ Finset.antidiagonal r, ∑ x ∈ Finset.antidiagonal d,
              (homogeneousComponent j.1 p).coeff x.1 * (homogeneousComponent j.2 q).coeff x.2 :=
            Finset.sum_comm
  · simp only [hdr, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_antidiagonal] at hj
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    simp only [coeff_homogeneousComponent]
    split_ifs with h1 h2
    · exfalso
      apply hdr
      rw [← hx, map_add, h1, h2, hj]
    · simp
    · simp
    · simp

private theorem homogeneousComponent_mul_range {n : ℕ} (p q : MvPolynomial (Fin n) K) (r : ℕ) :
    homogeneousComponent r (p * q) =
      ∑ j ∈ range (r + 1), homogeneousComponent j p * homogeneousComponent (r - j) q := by
  rw [homogeneousComponent_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ homogeneousComponent a p * homogeneousComponent b q) r]

private theorem homogeneousComponent_X {n : ℕ} (i : Fin n) (r : ℕ) :
    homogeneousComponent r (X i : MvPolynomial (Fin n) K) = if r = 1 then X i else 0 := by
  ext d
  rw [coeff_homogeneousComponent]
  split_ifs with h1 h2 h2
  · rfl
  · rw [coeff_X, ite_eq_right]
    · simp
    · rintro rfl
      rw [Finsupp.degree_single] at h1
      exact h2 h1.symm
  · rw [coeff_X, ite_eq_right]
    rintro rfl
    rw [Finsupp.degree_single] at h1
    exact h1 h2.symm
  · simp

private theorem homogeneousComponent_C {n : ℕ} (a : K) (r : ℕ) :
    homogeneousComponent r (C a : MvPolynomial (Fin n) K) = if r = 0 then C a else 0 := by
  ext d
  rw [coeff_homogeneousComponent]
  split_ifs with h1 h2 h2
  · rfl
  · rw [coeff_C, ite_eq_right]
    · simp
    · rintro rfl
      rw [map_zero] at h1
      exact h2 h1.symm
  · rw [coeff_C, ite_eq_right]
    rintro rfl
    rw [map_zero] at h1
    exact h1 h2.symm
  · simp

/-- Helper appending a convolution sum `∑_{j=0}^r u_j * v_{r-j}` onto a straight-line program
using exactly `2 * r + 1` gates (`r + 1` multiplications and `r` additions). -/
private theorem program_append_conv {n s : ℕ} (p : Program (arithSignature K) n s)
    (r : ℕ) (u v : Fin (r + 1) → Wire n s) :
    ∃ (p' : Program (arithSignature K) n (s + (2 * r + 1))) (out : Wire n (s + (2 * r + 1))),
      (∀ w : Wire n s,
        p'.trace (arithInterpretationWith K C) X (w.castAdd (2 * r + 1)) =
          p.trace (arithInterpretationWith K C) X w) ∧
      p'.trace (arithInterpretationWith K C) X out =
        ∑ j : Fin (r + 1),
          p.trace (arithInterpretationWith K C) X (u j) *
            p.trace (arithInterpretationWith K C) X (v ⟨r - j.1, by omega⟩) := by
  induction r with
  | zero =>
    let l : Line (arithSignature K) n s := ⟨.mul, ![u 0, v 0]⟩
    refine ⟨p.gate l, .gate (Fin.last s), fun w ↦ Program.trace_gate_castSucc p l _ X w, ?_⟩
    change (p.gate l).eval (arithInterpretationWith K C) X (Fin.last s) = _
    rw [Program.eval_gate_last]
    simp [l, Line.eval]
    rfl
  | succ r ih =>
    obtain ⟨p₁, acc, hkeep₁, hacc⟩ :=
      ih (fun j ↦ u j.castSucc) (fun j ↦ v j.succ)
    let mulLine : Line (arithSignature K) n (s + (2 * r + 1)) :=
      ⟨.mul, ![(u (Fin.last (r + 1))).castAdd (2 * r + 1), (v 0).castAdd (2 * r + 1)]⟩
    let p₂ := p₁.gate mulLine
    let addLine : Line (arithSignature K) n (s + (2 * r + 1) + 1) :=
      ⟨.add, ![acc.castSucc, .gate (Fin.last (s + (2 * r + 1)))]⟩
    let p₃ := p₂.gate addLine
    have heq : s + (2 * (r + 1) + 1) = s + (2 * r + 1) + 1 + 1 := by omega
    refine ⟨heq ▸ p₃, heq ▸ .gate (Fin.last (s + (2 * r + 1) + 1)), ?_, ?_⟩
    · intro w
      have hcast : ∀ (a b : ℕ) (h : s + a = s + b + 1 + 1)
          (q : Program (arithSignature K) n (s + b + 1 + 1)),
          (h ▸ q : Program (arithSignature K) n (s + a)).trace
            (arithInterpretationWith K C) X (w.castAdd a) =
            q.trace (arithInterpretationWith K C) X (((w.castAdd b).castSucc).castSucc) := by
        intro a b h q
        have hab : a = b + 2 := by omega
        subst hab
        cases w <;> rfl
      rw [hcast (2 * (r + 1) + 1) (2 * r + 1) heq p₃,
        Program.trace_gate_castSucc, Program.trace_gate_castSucc, hkeep₁]
    · have hcast_out : ∀ (k₁ k₂ : ℕ) (h : k₁ = k₂)
          (q : Program (arithSignature K) n k₂) (w : Wire n k₂),
          (h ▸ q : Program (arithSignature K) n k₁).trace
            (arithInterpretationWith K C) X (h ▸ w) =
            q.trace (arithInterpretationWith K C) X w := by
        rintro k₁ _ rfl q w
        rfl
      rw [hcast_out (s + (2 * (r + 1) + 1)) (s + (2 * r + 1) + 1 + 1) heq p₃]
      change p₃.eval (arithInterpretationWith K C) X (Fin.last (s + (2 * r + 1) + 1)) = _
      rw [Program.eval_gate_last]
      change p₂.trace (arithInterpretationWith K C) X acc.castSucc +
        p₂.trace (arithInterpretationWith K C) X (.gate (Fin.last (s + (2 * r + 1)))) = _
      rw [Program.trace_gate_castSucc, hacc]
      have hmul_val : p₂.trace (arithInterpretationWith K C) X
          (.gate (Fin.last (s + (2 * r + 1)))) =
          p.trace (arithInterpretationWith K C) X (u (Fin.last (r + 1))) *
            p.trace (arithInterpretationWith K C) X (v 0) := by
        change p₂.eval (arithInterpretationWith K C) X (Fin.last (s + (2 * r + 1))) = _
        rw [Program.eval_gate_last]
        change p₁.trace (arithInterpretationWith K C) X
          ((u (Fin.last (r + 1))).castAdd (2 * r + 1)) *
          p₁.trace (arithInterpretationWith K C) X ((v 0).castAdd (2 * r + 1)) = _
        rw [hkeep₁, hkeep₁]
      rw [hmul_val]
      symm
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 3
        ext
        simp only [Fin.val_succ, Fin.val_castSucc]
        omega
      · congr 3
        ext
        simp

/-- Multi-output Strassen homogenization: for any
multi-output arithmetic circuit `c : Circuit (arithSignature K) n p` over a commutative semiring
`K` and any degree bound `m : ℕ`, there is a circuit `c' : Circuit (arithSignature K) n
(p * (m + 1))` computing all homogeneous components `homogeneousComponent r (c.polynomial j)`
(`j : Fin p`, `r : Fin (m + 1)`) with `c'.size ≤ (m + 1)^2 * c.size + 1`. -/
theorem exists_homogenized_circuit {n p : ℕ} (c : Circuit (arithSignature K) n p) (m : ℕ) :
    ∃ c' : Circuit (arithSignature K) n (p * (m + 1)),
      (∀ (j : Fin p) (r : Fin (m + 1)),
        c'.polynomial (finProdFinEquiv (j, r)) = homogeneousComponent r.1 (c.polynomial j)) ∧
      c'.size ≤ (m + 1) ^ 2 * c.size + 1 := by
  suffices hprog : ∀ {s : ℕ} (prog : Program (arithSignature K) n s),
      ∃ (s' : ℕ) (prog' : Program (arithSignature K) n s')
        (zeroW : Wire n s') (wmap : Wire n s → Fin (m + 1) → Wire n s'),
        s' ≤ (m + 1) ^ 2 * s + 1 ∧
        prog'.trace (arithInterpretationWith K C) X zeroW = 0 ∧
        ∀ (w : Wire n s) (r : Fin (m + 1)),
          prog'.trace (arithInterpretationWith K C) X (wmap w r) =
            homogeneousComponent r.1 (prog.trace (arithInterpretationWith K C) X w) by
    obtain ⟨s', prog', _, wmap, hsize, _, htrace⟩ := hprog c.program
    refine ⟨⟨prog', fun idx ↦
      let jr := finProdFinEquiv.symm idx
      wmap (c.outputs jr.1) jr.2⟩, fun j r ↦ ?_, hsize⟩
    change prog'.trace (arithInterpretationWith K C) X
      (wmap (c.outputs (finProdFinEquiv.symm (finProdFinEquiv (j, r))).1)
            (finProdFinEquiv.symm (finProdFinEquiv (j, r))).2) = _
    rw [Equiv.symm_apply_apply]
    exact htrace (c.outputs j) r
  intro s prog
  induction prog with
  | empty =>
    let p₀ : Program (arithSignature K) n 1 := Program.empty.gate ⟨.const 0, Fin.elim0⟩
    refine ⟨1, p₀, .gate 0,
      fun w r ↦ match w with
        | .input i => if r.1 = 1 then .input i else .gate 0
        | .gate j => j.elim0,
      by simp, ?_, ?_⟩
    · change p₀.eval (arithInterpretationWith K C) X (Fin.last 0) = 0
      rw [Program.eval_gate_last]
      simp [Line.eval]
    · intro w r
      cases w with
      | input i =>
        simp only [Program.trace_input, homogeneousComponent_X]
        split_ifs with hr
        · rfl
        · change p₀.eval (arithInterpretationWith K C) X (Fin.last 0) = 0
          rw [Program.eval_gate_last]
          simp [Line.eval]
      | gate j => exact j.elim0
  | @gate s q line ih =>
    obtain ⟨s', p', zeroW, wmap, hs', hzero, htrace⟩ := ih
    rcases line with ⟨op, wires⟩
    cases op with
    | const a =>
      let l' : Line (arithSignature K) n s' := ⟨.const a, Fin.elim0⟩
      let p'' := p'.gate l'
      have hm1 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m)
      refine ⟨s' + 1, p'', zeroW.castSucc,
        fun w r ↦ match w with
          | .input i => (wmap (.input i) r).castSucc
          | .gate j => Fin.lastCases (if r.1 = 0 then .gate (Fin.last s') else zeroW.castSucc)
              (fun j' ↦ (wmap (.gate j') r).castSucc) j,
        by nlinarith,
        by rw [Program.trace_gate_castSucc, hzero], fun w r ↦ ?_⟩
      cases w with
      | input i =>
        rw [Program.trace_gate_castSucc, htrace (.input i) r, Program.trace_input,
          Program.trace_input]
      | gate j =>
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp only [Fin.lastCases_last]
          have hval : (q.gate ⟨.const a, wires⟩).trace (arithInterpretationWith K C) X
              (.gate (Fin.last s)) = C a := by
            change (q.gate ⟨.const a, wires⟩).eval (arithInterpretationWith K C) X (Fin.last s) = _
            rw [Program.eval_gate_last]
            rfl
          rw [hval, homogeneousComponent_C]
          split_ifs with hr
          · change p''.eval (arithInterpretationWith K C) X (Fin.last s') = C a
            rw [Program.eval_gate_last]
            rfl
          · rw [Program.trace_gate_castSucc, hzero]
        · simp only [Fin.lastCases_castSucc]
          rw [Program.trace_gate_castSucc, htrace (.gate j') r]
          exact congrArg (homogeneousComponent r.1)
            (Program.trace_gate_castSucc q ⟨.const a, wires⟩
              (arithInterpretationWith K C) X (.gate j')).symm
    | add =>
      suffices hadd : ∀ t : ℕ, t ≤ m + 1 →
          ∃ (p₂ : Program (arithSignature K) n (s' + t)) (out : Fin t → Wire n (s' + t)),
            (∀ w : Wire n s',
              p₂.trace (arithInterpretationWith K C) X (w.castAdd t) =
                p'.trace (arithInterpretationWith K C) X w) ∧
            ∀ r : Fin t,
              p₂.trace (arithInterpretationWith K C) X (out r) =
                homogeneousComponent r.1
                  ((q.gate ⟨.add, wires⟩).trace (arithInterpretationWith K C) X
                    (.gate (Fin.last s))) by
        obtain ⟨p₂, out, hkeep, hout⟩ := hadd (m + 1) le_rfl
        refine ⟨s' + (m + 1), p₂, zeroW.castAdd (m + 1),
          fun w r ↦ match w with
            | .input i => (wmap (.input i) r).castAdd (m + 1)
            | .gate j => Fin.lastCases (out r)
                (fun j' ↦ (wmap (.gate j') r).castAdd (m + 1)) j,
          by nlinarith, hkeep zeroW |>.trans hzero, fun w r ↦ ?_⟩
        cases w with
        | input i => rw [hkeep, htrace (.input i) r]; simp
        | gate j =>
          refine Fin.lastCases ?_ (fun j' ↦ ?_) j
          · simp only [Fin.lastCases_last]
            exact hout r
          · simp only [Fin.lastCases_castSucc]
            rw [hkeep, htrace (.gate j') r]
            exact congrArg (homogeneousComponent r.1)
              (Program.trace_gate_castSucc q ⟨.add, wires⟩
                (arithInterpretationWith K C) X (.gate j')).symm
      intro t ht
      induction t with
      | zero =>
        exact ⟨p', Fin.elim0, fun w ↦ by cases w <;> rfl, fun r ↦ r.elim0⟩
      | succ t iht =>
        obtain ⟨p₁, out₁, hkeep₁, hout₁⟩ := iht (by omega)
        let rt : Fin (m + 1) := ⟨t, ht⟩
        let l' : Line (arithSignature K) n (s' + t) :=
          ⟨.add, ![(wmap (wires 0) rt).castAdd t, (wmap (wires 1) rt).castAdd t]⟩
        let p₂ := p₁.gate l'
        refine ⟨p₂, Fin.lastCases (.gate (Fin.last (s' + t))) (fun r ↦ (out₁ r).castSucc),
          fun w ↦ by
            have hcs : w.castAdd (t + 1) = (w.castAdd t).castSucc := by cases w <;> rfl
            rw [hcs, Program.trace_gate_castSucc, hkeep₁],
          fun r ↦ ?_⟩
        refine Fin.lastCases ?_ (fun r' ↦ ?_) r
        · simp only [Fin.lastCases_last]
          have hval : (q.gate ⟨.add, wires⟩).trace (arithInterpretationWith K C) X
              (.gate (Fin.last s)) =
              q.trace (arithInterpretationWith K C) X (wires 0) +
                q.trace (arithInterpretationWith K C) X (wires 1) := by
            change (q.gate ⟨.add, wires⟩).eval (arithInterpretationWith K C) X (Fin.last s) = _
            rw [Program.eval_gate_last]
            rfl
          rw [hval, map_add]
          change p₂.eval (arithInterpretationWith K C) X (Fin.last (s' + t)) = _
          rw [Program.eval_gate_last]
          change p₁.trace (arithInterpretationWith K C) X ((wmap (wires 0) rt).castAdd t) +
            p₁.trace (arithInterpretationWith K C) X ((wmap (wires 1) rt).castAdd t) = _
          rw [hkeep₁, hkeep₁, htrace, htrace]
          rfl
        · simp only [Fin.lastCases_castSucc]
          rw [Program.trace_gate_castSucc, hout₁ r']
          rfl
    | mul =>
      suffices hmul : ∀ t : ℕ, t ≤ m + 1 →
          ∃ (p₂ : Program (arithSignature K) n (s' + t ^ 2)) (out : Fin t → Wire n (s' + t ^ 2)),
            (∀ w : Wire n s',
              p₂.trace (arithInterpretationWith K C) X (w.castAdd (t ^ 2)) =
                p'.trace (arithInterpretationWith K C) X w) ∧
            ∀ r : Fin t,
              p₂.trace (arithInterpretationWith K C) X (out r) =
                homogeneousComponent r.1
                  ((q.gate ⟨.mul, wires⟩).trace (arithInterpretationWith K C) X
                    (.gate (Fin.last s))) by
        obtain ⟨p₂, out, hkeep, hout⟩ := hmul (m + 1) le_rfl
        refine ⟨s' + (m + 1) ^ 2, p₂, zeroW.castAdd ((m + 1) ^ 2),
          fun w r ↦ match w with
            | .input i => (wmap (.input i) r).castAdd ((m + 1) ^ 2)
            | .gate j => Fin.lastCases (out r)
                (fun j' ↦ (wmap (.gate j') r).castAdd ((m + 1) ^ 2)) j,
          by nlinarith, hkeep zeroW |>.trans hzero, fun w r ↦ ?_⟩
        cases w with
        | input i => rw [hkeep, htrace (.input i) r]; simp
        | gate j =>
          refine Fin.lastCases ?_ (fun j' ↦ ?_) j
          · simp only [Fin.lastCases_last]
            exact hout r
          · simp only [Fin.lastCases_castSucc]
            rw [hkeep, htrace (.gate j') r]
            exact congrArg (homogeneousComponent r.1)
              (Program.trace_gate_castSucc q ⟨.mul, wires⟩
                (arithInterpretationWith K C) X (.gate j')).symm
      intro t ht
      induction t with
      | zero =>
        exact ⟨p', Fin.elim0, fun w ↦ by cases w <;> rfl, fun r ↦ r.elim0⟩
      | succ t iht =>
        obtain ⟨p₁, out₁, hkeep₁, hout₁⟩ := iht (by omega)
        obtain ⟨p₂, outLast, hkeep₂, houtLast⟩ := program_append_conv p₁ t
          (fun j ↦ (wmap (wires 0) ⟨j.1, by omega⟩).castAdd (t ^ 2))
          (fun j ↦ (wmap (wires 1) ⟨j.1, by omega⟩).castAdd (t ^ 2))
        have heq : s' + (t + 1) ^ 2 = s' + t ^ 2 + (2 * t + 1) := by ring
        have hcast_keep : ∀ (k₁ k₂ k₃ : ℕ) (h : s' + k₁ = s' + k₂ + k₃)
            (pg : Program (arithSignature K) n (s' + k₂ + k₃)) (w : Wire n s'),
            (h ▸ pg : Program (arithSignature K) n (s' + k₁)).trace
              (arithInterpretationWith K C) X (w.castAdd k₁) =
              pg.trace (arithInterpretationWith K C) X ((w.castAdd k₂).castAdd k₃) := by
          intro k₁ k₂ k₃ h pg w
          cases w with
          | input i => simp
          | gate j =>
            have h1 : ∀ (N M : ℕ) (hNM : N = M) (pg' : Program (arithSignature K) n M)
                (u : Fin N),
                (hNM ▸ pg' : Program (arithSignature K) n N).eval
                  (arithInterpretationWith K C) X u =
                  pg'.eval (arithInterpretationWith K C) X (hNM ▸ u) := by
              rintro _ _ rfl _ _; rfl
            change (h ▸ pg : Program (arithSignature K) n (s' + k₁)).eval
                (arithInterpretationWith K C) X (j.castAdd k₁) =
              pg.eval (arithInterpretationWith K C) X ((j.castAdd k₂).castAdd k₃)
            rw [h1 _ _ h pg]
            congr 1
            ext
            have hval : ∀ (N M : ℕ) (hNM : N = M) (u : Fin N), (hNM ▸ u : Fin M).1 = u.1 := by
              rintro _ _ rfl _; rfl
            rw [hval _ _ h]
            rfl
        have hcast_wire : ∀ (k₁ k₂ : ℕ) (h : k₁ = k₂)
            (pg : Program (arithSignature K) n k₂) (w : Wire n k₂),
            (h ▸ pg : Program (arithSignature K) n k₁).trace
              (arithInterpretationWith K C) X (h ▸ w) =
              pg.trace (arithInterpretationWith K C) X w := by
          rintro k₁ _ rfl pg w
          rfl
        refine ⟨heq ▸ p₂,
          Fin.lastCases (heq ▸ outLast) (fun r ↦ heq ▸ (out₁ r).castAdd (2 * t + 1)),
          fun w ↦ by rw [hcast_keep ((t + 1) ^ 2) (t ^ 2) (2 * t + 1) heq p₂ w, hkeep₂, hkeep₁],
          fun r ↦ ?_⟩
        refine Fin.lastCases ?_ (fun r' ↦ ?_) r
        · simp only [Fin.lastCases_last]
          rw [hcast_wire _ _ heq p₂ outLast, houtLast]
          have hval : (q.gate ⟨.mul, wires⟩).trace (arithInterpretationWith K C) X
              (.gate (Fin.last s)) =
              q.trace (arithInterpretationWith K C) X (wires 0) *
                q.trace (arithInterpretationWith K C) X (wires 1) := by
            change (q.gate ⟨.mul, wires⟩).eval (arithInterpretationWith K C) X (Fin.last s) = _
            rw [Program.eval_gate_last]
            rfl
          rw [hval, homogeneousComponent_mul_range, ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hkeep₁, hkeep₁, htrace, htrace]
          rfl
        · simp only [Fin.lastCases_castSucc]
          rw [hcast_wire _ _ heq p₂ ((out₁ r').castAdd (2 * t + 1)), hkeep₂, hout₁ r']
          rfl

/-- Single-polynomial Strassen homogenization: for any polynomial
`f ∈ K[x_1, …, x_n]` over a commutative semiring `K` and any `m : ℕ`,
`L({f^{[0]}, …, f^{[m]}}) ≤ (m + 1)^2 · L(f) + 1 = O(m^2 · L(f))`. -/
theorem arithMultiComplexity_homogeneousComponents_le {n : ℕ}
    (f : MvPolynomial (Fin n) K) (m : ℕ) :
    arithMultiComplexity (fun r : Fin (m + 1) ↦ homogeneousComponent r.1 f) ≤
      (m + 1) ^ 2 * arithCircuitComplexity f + 1 := by
  obtain ⟨c, hc, hsize⟩ := exists_min_arithCircuit f
  obtain ⟨c', hc', hle⟩ := exists_homogenized_circuit c m
  rw [← hsize]
  refine (arithMultiComplexity_le (c'.comapOutputs fun r ↦ finProdFinEquiv (0, r)) fun r ↦ ?_).trans
    (by simpa using hle)
  have h1 := hc' 0 r
  rw [hc] at h1
  exact h1

/-- Summing the first `m + 1` homogeneous components of `f` has circuit complexity at most
`(m + 1)^2 · L(f) + m + 3`. -/
theorem arithCircuitComplexity_sum_homogeneousComponents_le {n : ℕ}
    (f : MvPolynomial (Fin n) K) (m : ℕ) :
    arithCircuitComplexity (∑ r ∈ range (m + 1), homogeneousComponent r f) ≤
      (m + 1) ^ 2 * arithCircuitComplexity f + m + 3 := by
  obtain ⟨c, hc, hsize⟩ := exists_min_arithMultiCircuit
    (fun r : Fin (m + 1) ↦ homogeneousComponent r.1 f)
  let s₀ : Set ((Fin (m + 1) → MvPolynomial (Fin (m + 1)) K) → MvPolynomial (Fin (m + 1)) K) :=
    inputs (m + 1) ∪ {fun _ ↦ (0 : MvPolynomial (Fin (m + 1)) K)}
  have hsum_syn : Synthesis (arithInterpretationWith K C) (inputs (m + 1))
      {fun y : Fin (m + 1) → MvPolynomial (Fin (m + 1)) K ↦ ∑ r : Fin (m + 1), y r}
      (m + 2) := by
    have h0 : Synthesis (arithInterpretationWith K C) (inputs (m + 1))
        {fun _ : Fin (m + 1) → MvPolynomial (Fin (m + 1)) K ↦ (0 : _)} 1 := by
      simpa only [map_zero] using Synthesis.arith_const (constant := C) (0 : K)
    have hs : Synthesis (arithInterpretationWith K C) s₀
        {fun y : Fin (m + 1) → MvPolynomial (Fin (m + 1)) K ↦ ∑ r : Fin (m + 1), y r}
        (m + 1) := by
      have := Synthesis.arith_sum (K := K) (n := m + 1) (constant := C) (s := s₀)
        (Finset.univ : Finset (Fin (m + 1))) (fun r y ↦ y r) (fun _ ↦ 0)
        (Set.mem_union_right _ rfl)
        (fun r _ ↦ Synthesis.of_mem (Set.mem_union_left _ ⟨r, rfl⟩))
      simpa using this
    exact (h0.trans hs).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  obtain ⟨cSum, hcSum, hSumSize⟩ := hsum_syn.exists_circuit_polynomial
  let cTot := cSum.comp c
  have hpoly : cTot.polynomial 0 = ∑ r ∈ range (m + 1), homogeneousComponent r f := by
    change (cSum.comp c).polynomial 0 = _
    rw [Circuit.polynomial, Circuit.eval_comp, ← Circuit.aeval_polynomial_mvPolynomial, hcSum]
    simp only [map_sum, aeval_X]
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun r _ ↦ hc r
  have hbound := arithMultiComplexity_homogeneousComponents_le f m
  have hcsize : c.size ≤ (m + 1) ^ 2 * arithCircuitComplexity f + 1 := hsize ▸ hbound
  calc
    arithCircuitComplexity (∑ r ∈ range (m + 1), homogeneousComponent r f)
        ≤ cTot.size := arithCircuitComplexity_le cTot hpoly
    _ = c.size + cSum.size := Circuit.size_comp cSum c
    _ ≤ (m + 1) ^ 2 * arithCircuitComplexity f + m + 3 := by omega

end StrassenHomogenization

/-! ### Elementary symmetric polynomial circuit -/

section EsymmCircuit

variable {K : Type u} [CommSemiring K]

/-- Prefix elementary symmetric polynomial `e_k(x_0, …, x_{r-1})` in `MvPolynomial (Fin n) K`. -/
private noncomputable def esymmPrefix {n : ℕ} (r k : ℕ) (x : Fin n → MvPolynomial (Fin n) K) :
    MvPolynomial (Fin n) K :=
  ((Finset.univ.filter fun i : Fin n ↦ i.1 < r).val.map x).esymm k

private theorem esymmPrefix_zero_k {n : ℕ} (r : ℕ) (x : Fin n → MvPolynomial (Fin n) K) :
    esymmPrefix r 0 x = 1 :=
  Multiset.esymm_zero _

private theorem esymmPrefix_zero_r {n : ℕ} (k : ℕ) (x : Fin n → MvPolynomial (Fin n) K) :
    esymmPrefix 0 (k + 1) x = 0 := by
  rw [esymmPrefix]
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ i.1 < 0) = ∅ := by
    ext i
    simp
  rw [hfilt]
  exact Multiset.esymm_of_card_lt (by simp)

private theorem esymmPrefix_succ {n : ℕ} {r : ℕ} (hr : r < n) (k : ℕ)
    (x : Fin n → MvPolynomial (Fin n) K) :
    esymmPrefix (r + 1) (k + 1) x =
      esymmPrefix r (k + 1) x + x ⟨r, hr⟩ * esymmPrefix r k x := by
  rw [esymmPrefix, esymmPrefix, esymmPrefix]
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ i.1 < r + 1) =
      insert ⟨r, hr⟩ (Finset.univ.filter fun i : Fin n ↦ i.1 < r) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨r, hr⟩ : Fin n) ∉ (Finset.univ.filter fun i : Fin n ↦ i.1 < r) := by
    simp
  rw [hfilt, Finset.insert_val_of_notMem hnotmem, Multiset.map_cons]
  rw [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map]
  congr 1
  simp only [Function.comp_def, Multiset.prod_cons, Multiset.esymm]
  rw [← Multiset.sum_map_mul_left]

private theorem esymmPrefix_full {n : ℕ} (k : ℕ) :
    esymmPrefix n k (X : Fin n → MvPolynomial (Fin n) K) = esymm (Fin n) K k := by
  rw [esymmPrefix, esymm_eq_multiset_esymm]
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ i.1 < n) = Finset.univ := by
    ext i
    simp
  rw [hfilt]

/-- All `n` elementary symmetric polynomials `e_1^n, …, e_n^n` are computed simultaneously by an
arithmetic circuit of size at most `2 * n^2 + 2`. -/
theorem exists_circuit_esymm_all (n : ℕ) :
    ∃ c : Circuit (arithSignature K) n n,
      (∀ i : Fin n, c.polynomial i = esymm (Fin n) K (i.1 + 1)) ∧
      c.size ≤ 2 * n ^ 2 + 2 := by
  have h01 : Synthesis (arithInterpretationWith K C) (inputs n)
      ({fun _ : Fin n → MvPolynomial (Fin n) K ↦ (0 : MvPolynomial (Fin n) K)} ∪
       {fun _ : Fin n → MvPolynomial (Fin n) K ↦ (1 : MvPolynomial (Fin n) K)}) 2 := by
    have h0 : Synthesis (arithInterpretationWith K C) (inputs n)
        {fun _ : Fin n → MvPolynomial (Fin n) K ↦ (0 : MvPolynomial (Fin n) K)} 1 := by
      simpa only [map_zero] using Synthesis.arith_const (constant := C) (0 : K)
    have h1 : Synthesis (arithInterpretationWith K C) (inputs n)
        {fun _ : Fin n → MvPolynomial (Fin n) K ↦ (1 : MvPolynomial (Fin n) K)} 1 := by
      simpa only [map_one] using Synthesis.arith_const (constant := C) (1 : K)
    exact h0.union h1
  let s₀ := inputs n ∪
    ({fun _ : Fin n → MvPolynomial (Fin n) K ↦ (0 : MvPolynomial (Fin n) K)} ∪
     {fun _ : Fin n → MvPolynomial (Fin n) K ↦ (1 : MvPolynomial (Fin n) K)})
  have hrow : ∀ r : ℕ, r ≤ n →
      Synthesis (arithInterpretationWith K C) s₀
        (Set.range fun k : Fin (n + 1) ↦ esymmPrefix r k.1) (2 * r * n) := by
    intro r hr
    induction r with
    | zero =>
      refine (Synthesis.of_subset ?_).mono Set.Subset.rfl Set.Subset.rfl (by simp)
      rintro _ ⟨k, rfl⟩
      rcases k with ⟨_ | k', hk'⟩
      · have : esymmPrefix 0 0 = (fun _ : Fin n → MvPolynomial (Fin n) K ↦ 1) :=
          funext fun x ↦ esymmPrefix_zero_k 0 x
        dsimp only
        rw [this]
        exact Set.mem_union_right _ (Set.mem_union_right _ rfl)
      · have : esymmPrefix 0 (k' + 1) = (fun _ : Fin n → MvPolynomial (Fin n) K ↦ 0) :=
          funext fun x ↦ esymmPrefix_zero_r k' x
        dsimp only
        rw [this]
        exact Set.mem_union_right _ (Set.mem_union_left _ rfl)
    | succ r ih =>
      have hprev := ih (by omega)
      have hstep : Synthesis (arithInterpretationWith K C)
          (s₀ ∪ Set.range fun k : Fin (n + 1) ↦ esymmPrefix r k.1)
          (Set.range fun k : Fin (n + 1) ↦ esymmPrefix (r + 1) k.1) (2 * n) := by
        have hcost : ∀ k : Fin (n + 1),
            Synthesis (arithInterpretationWith K C)
              (s₀ ∪ Set.range fun j : Fin (n + 1) ↦ esymmPrefix r j.1)
              {esymmPrefix (r + 1) k.1} (if k.1 = 0 then 0 else 2) := by
          rintro ⟨_ | k', hk'⟩
          · simp only [↓reduceIte]
            have : esymmPrefix (r + 1) 0 = (fun _ : Fin n → MvPolynomial (Fin n) K ↦ 1) :=
              funext fun x ↦ esymmPrefix_zero_k (r + 1) x
            rw [this]
            exact Synthesis.of_mem
              (Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_union_right _ rfl)))
          · simp only [Nat.succ_ne_zero, ↓reduceIte]
            have hmul : Synthesis (arithInterpretationWith K C)
                (s₀ ∪ Set.range fun j : Fin (n + 1) ↦ esymmPrefix r j.1)
                {fun x ↦ x ⟨r, hr⟩ * esymmPrefix r k' x} 1 :=
              Synthesis.arith_mul
                (Set.mem_union_left _ (Set.mem_union_left _ ⟨⟨r, hr⟩, rfl⟩))
                (Set.mem_union_right _ ⟨⟨k', by omega⟩, rfl⟩)
            have hadd : Synthesis (arithInterpretationWith K C)
                ((s₀ ∪ Set.range fun j : Fin (n + 1) ↦ esymmPrefix r j.1) ∪
                  {fun x ↦ x ⟨r, hr⟩ * esymmPrefix r k' x})
                {fun x ↦ esymmPrefix r (k' + 1) x + x ⟨r, hr⟩ * esymmPrefix r k' x} 1 :=
              Synthesis.arith_add
                (Set.mem_union_left _ (Set.mem_union_right _ ⟨⟨k' + 1, hk'⟩, rfl⟩))
                (Set.mem_union_right _ rfl)
            have heq : (fun x : Fin n → MvPolynomial (Fin n) K ↦
                esymmPrefix r (k' + 1) x + x ⟨r, hr⟩ * esymmPrefix r k' x) =
                esymmPrefix (r + 1) (k' + 1) :=
              funext fun x ↦ (esymmPrefix_succ hr k' x).symm
            rw [heq] at hadd
            exact hmul.trans hadd
        have hfam := Synthesis.family (fun k : Fin (n + 1) ↦ esymmPrefix (r + 1) k.1)
          (fun k ↦ if k.1 = 0 then 0 else 2) hcost
        refine hfam.mono Set.Subset.rfl Set.Subset.rfl ?_
        rw [Fin.sum_univ_succ]
        simp [mul_comm]
      exact (hprev.trans hstep).mono Set.Subset.rfl Set.Subset.rfl (by ring_nf; omega)
  have hall : Synthesis (arithInterpretationWith K C) (inputs n)
      (Set.range fun i : Fin n ↦ esymmPrefix n (i.1 + 1)) (2 * n ^ 2 + 2) := by
    refine (h01.trans (hrow n le_rfl)).mono Set.Subset.rfl ?_ ?_
    · rintro _ ⟨i, rfl⟩
      exact ⟨⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, rfl⟩
    · ring_nf; omega
  obtain ⟨c, hc, hsize⟩ := hall.exists_circuit_outputs
  refine ⟨c, fun i ↦ ?_, hsize⟩
  exact (congrFun (hc X) i).trans (esymmPrefix_full (i.1 + 1))

/-- Circuit complexity upper bound for symmetrization: `L(f_Sym) ≤ L(f) + 2 n^2 + 2`. -/
theorem arithCircuitComplexity_symPoly_le {R : Type u} [CommRing R] {n : ℕ}
    (f : MvPolynomial (Fin n) R) :
    arithCircuitComplexity (symPoly f) ≤ arithCircuitComplexity f + 2 * n ^ 2 + 2 := by
  obtain ⟨cf, hcf, hcf_size⟩ := exists_min_arithCircuit f
  obtain ⟨ce, hce, hce_size⟩ := exists_circuit_esymm_all (K := R) n
  let c := cf.comp ce
  have hc : c.polynomial 0 = symPoly f := by
    rw [Circuit.polynomial, Circuit.eval_comp, ← Circuit.aeval_polynomial_mvPolynomial, hcf,
      symPoly_eq_aeval]
    exact congrArg (fun φ ↦ aeval φ f) (funext hce)
  calc
    arithCircuitComplexity (symPoly f) ≤ c.size := arithCircuitComplexity_le c hc
    _ = ce.size + cf.size := Circuit.size_comp cf ce
    _ ≤ arithCircuitComplexity f + 2 * n ^ 2 + 2 := by omega

end EsymmCircuit

end CslibFrontier.Computability.Circuit.Arithmetic
