module

public import CslibFrontier.Computability.Circuit.Arithmetic.Homogenization
public import CslibFrontier.Computability.Circuit.Arithmetic.Symmetric.NewtonCircuits
import Mathlib.Data.Nat.Log

/-!
# Complexity Equivalence Between a Polynomial and Its Symmetrization

Relates the arithmetic and oracle circuit complexities of a complex multivariate polynomial
`f ∈ ℂ[x_1, …, x_n]` and its symmetrization `f_Sym = f(e_1^n, …, e_n^n)`:

* `oracleCircuitComplexity_symPoly_le`: explicit polynomial oracle complexity upper bound on
  `L^{f_Sym}(f)` in terms of `n`, `deg(f)`, and `deg(f_Sym)`.
* `arithCircuitComplexity_le_of_symPoly`: explicit upper bound on `L(f)` in terms of `L(f_Sym)`,
  `n`, and `deg(f)`.
* `oracleCircuitComplexity_symPoly_poly_bound`: polynomial oracle complexity bound purely in
  `(n, deg(f))`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open Cslib.Circuits Cslib.Circuits.Arithmetic Finset MvPolynomial

/-! ### Auxiliary lemmas: zero-variable case and unshifting the last variable -/

section Helpers

private theorem symPoly_zero_vars {R : Type*} [CommRing R] (f : MvPolynomial (Fin 0) R) :
    symPoly f = f := by
  rw [symPoly_eq_aeval]
  have hid : MvPolynomial.aeval (fun i : Fin 0 ↦ esymm (Fin 0) R (i.1 + 1)) =
      AlgHom.id R (MvPolynomial (Fin 0) R) :=
    MvPolynomial.algHom_ext fun i ↦ i.elim0
  rw [hid, AlgHom.id_apply]

/-- An `n`-output arithmetic circuit of size at most `2` implementing the unshift map
`(e_1, …, e_{n-1}, e_n) ↦ (e_1, …, e_{n-1}, e_n - (-1)^{n-1})`. -/
private theorem exists_circuit_unshiftLast (n : ℕ) :
    ∃ c : Circuit (arithSignature ℂ) n n,
      (∀ k : Fin n, c.polynomial k =
        if k.1 + 1 = n then X k - C ((-1 : ℂ) ^ (n - 1)) else X k) ∧
      c.size ≤ 2 := by
  cases n with
  | zero =>
    exact ⟨Circuit.id (arithSignature ℂ) 0, fun k ↦ k.elim0, by simp⟩
  | succ m =>
    let shiftVal : ℂ := -((-1 : ℂ) ^ m)
    have hc : Synthesis (arithInterpretationWith ℂ C) (inputs (m + 1))
        {fun _ : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℂ ↦ C shiftVal} 1 :=
      Synthesis.arith_const shiftVal
    have hadd : Synthesis (arithInterpretationWith ℂ C)
        (inputs (m + 1) ∪ {fun _ ↦ C shiftVal})
        {fun x : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℂ ↦ x (Fin.last m) + C shiftVal} 1 :=
      Synthesis.arith_add (Set.mem_union_left _ ⟨Fin.last m, rfl⟩) (Set.mem_union_right _ rfl)
    let fn : Fin (m + 1) → (Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℂ) →
        MvPolynomial (Fin (m + 1)) ℂ :=
      fun k x ↦ if k.1 + 1 = m + 1 then x k + C shiftVal else x k
    have hsub : Set.range fn ⊆
        inputs (m + 1) ∪ ({fun _ ↦ C shiftVal} ∪ {fun x ↦ x (Fin.last m) + C shiftVal}) := by
      rintro _ ⟨k, rfl⟩
      by_cases hk : k.1 + 1 = m + 1
      · refine Set.mem_union_right _ (Set.mem_union_right _ ?_)
        have hklast : k = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
        funext x
        simp [fn, hklast]
      · refine Set.mem_union_left _ ⟨k, ?_⟩
        funext x
        simp only [fn, ite_eq_right hk]
    have hsyn : Synthesis (arithInterpretationWith ℂ C) (inputs (m + 1)) (Set.range fn) 2 :=
      ((hc.comp hadd).trans (Synthesis.of_subset hsub)).mono Set.Subset.rfl Set.Subset.rfl le_rfl
    obtain ⟨c, hc_eval, hsize⟩ := hsyn.exists_circuit_outputs
    refine ⟨c, fun k ↦ ?_, hsize⟩
    have h1 := congrFun (hc_eval X) k
    change c.polynomial k = fn k X at h1
    rw [h1]
    simp only [fn, Nat.add_sub_cancel, shiftVal, map_neg, sub_eq_add_neg]

/-- Unshifting the last variable increases arithmetic circuit complexity by at most `2`. -/
theorem arithCircuitComplexity_unshiftLast_le {n : ℕ} (h : MvPolynomial (Fin n) ℂ) :
    arithCircuitComplexity (unshiftLast h) ≤ arithCircuitComplexity h + 2 := by
  obtain ⟨ch, hch, hch_size⟩ := exists_min_arithCircuit h
  obtain ⟨cu, hcu, hcu_size⟩ := exists_circuit_unshiftLast n
  let c := ch.comp cu
  have hc : c.polynomial 0 = unshiftLast h := by
    rw [Circuit.polynomial, Circuit.eval_comp, ← Circuit.aeval_polynomial_mvPolynomial, hch,
      unshiftLast_eq_aeval]
    exact congrArg (fun φ ↦ aeval φ h) (funext hcu)
  calc
    arithCircuitComplexity (unshiftLast h) ≤ c.size := arithCircuitComplexity_le c hc
    _ = cu.size + ch.size := Circuit.size_comp ch cu
    _ ≤ arithCircuitComplexity h + 2 := by omega

/-- Unshifting the last variable increases oracle circuit complexity by at most `2`. -/
theorem oracleCircuitComplexity_unshiftLast_le {n k : ℕ}
    (g : MvPolynomial (Fin k) ℂ) (h : MvPolynomial (Fin n) ℂ) :
    oracleCircuitComplexity g (unshiftLast h) ≤ oracleCircuitComplexity g h + 2 := by
  obtain ⟨ch, hch, hch_size⟩ := exists_min_oracleCircuit g h
  obtain ⟨cu, hcu, hcu_size⟩ := exists_circuit_unshiftLast n
  have := arithToOracleHom_preserves (n := n) g
  let cuO := cu.mapOp (arithToOracleHom ℂ k)
  let c := ch.comp cuO
  have hc : oraclePolynomial g c 0 = unshiftLast h := by
    rw [oraclePolynomial_comp]
    have hcu_eval : cuO.eval (arithOracleInterpretation g) X = cu.polynomial := by
      funext j
      change (cu.mapOp (arithToOracleHom ℂ k)).eval (arithOracleInterpretation g) X j = _
      rw [Circuit.eval_mapOp (I := arithInterpretationWith ℂ C)]
      rfl
    rw [hcu_eval, ← aeval_oraclePolynomial g ch, hch, unshiftLast_eq_aeval]
    exact congrArg (fun φ ↦ aeval φ h) (funext hcu)
  calc
    oracleCircuitComplexity g (unshiftLast h) ≤ c.size := oracleCircuitComplexity_le c hc
    _ = cuO.size + ch.size := Circuit.size_comp ch cuO
    _ = cu.size + ch.size := by simp [cuO]
    _ ≤ oracleCircuitComplexity g h + 2 := by omega

/-- Coercing `aeval D g` to `MvPowerSeries` equals evaluating `g` at the coerced power series. -/
private theorem coe_aeval_eq_aeval_coe {n k : ℕ} (D : Fin k → MvPolynomial (Fin n) ℂ)
    (g : MvPolynomial (Fin k) ℂ) :
    ((aeval D g : MvPolynomial (Fin n) ℂ) : MvPowerSeries (Fin n) ℂ) =
      aeval (fun i ↦ (D i : MvPowerSeries (Fin n) ℂ)) g := by
  have hhom : (MvPolynomial.coeToMvPowerSeries.algHom ℂ).comp (aeval D) =
      aeval (fun i ↦ (D i : MvPowerSeries (Fin n) ℂ)) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    simp [MvPolynomial.coeToMvPowerSeries.algHom_apply]
  have happ := congrArg (fun φ ↦ φ g) hhom
  simpa [MvPolynomial.coeToMvPowerSeries.algHom_apply] using happ

/-- Key congruence bridge: if `D_i ≡ vietaRoot n i mod I^{d + 1}` for all `i : Fin n` and
`f.totalDegree ≤ d`, then the degree-`≤ d` homogeneous truncation of `aeval D (symPoly f)` equals
`shiftLast f`. -/
private theorem sum_homogeneousComponent_aeval_symPoly {n d : ℕ} (hn : 1 ≤ n)
    (f : MvPolynomial (Fin n) ℂ) (hd : f.totalDegree ≤ d)
    (D : Fin n → MvPolynomial (Fin n) ℂ)
    (hD : ∀ i : Fin n, ModIdealPow (d + 1) (D i : MvPowerSeries (Fin n) ℂ) (vietaRoot n i)) :
    ∑ r ∈ range (d + 1), homogeneousComponent r (aeval D (symPoly f)) = shiftLast f := by
  have hmod : ModIdealPow (d + 1)
      ((aeval D (symPoly f) : MvPolynomial (Fin n) ℂ) : MvPowerSeries (Fin n) ℂ)
      (shiftLast f : MvPowerSeries (Fin n) ℂ) := by
    rw [coe_aeval_eq_aeval_coe, ← aeval_symPoly_vietaRoot hn f]
    exact ModIdealPow.aeval (symPoly f) hD
  exact sum_homogeneousComponent_eq_of_modIdealPow hmod ((totalDegree_shiftLast_le f).trans hd)

/-- Truncating a polynomial `p` to degree `≤ d` preserves all homogeneous components of degree
`≤ d`, satisfies `ModIdealPow (d + 1)`, and has total degree `≤ d`. -/
private theorem truncate_props {n d : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    let q := ∑ r : Fin (d + 1), homogeneousComponent r.1 p
    (∀ r : Fin (d + 1), homogeneousComponent r.1 q = homogeneousComponent r.1 p) ∧
    ModIdealPow (d + 1) (q : MvPowerSeries (Fin n) ℂ) (p : MvPowerSeries (Fin n) ℂ) ∧
    q.totalDegree ≤ d := by
  intro q
  refine ⟨fun r ↦ ?_, fun e he ↦ ?_, ?_⟩
  · ext e
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    split_ifs with h
    · rw [coeff_sum, Finset.sum_eq_single r]
      · simp [coeff_homogeneousComponent, h]
      · intro s _ hs
        rw [coeff_homogeneousComponent, ite_eq_right]
        intro hse
        exact absurd (Fin.ext (hse.symm.trans h)) hs
      · intro hnot
        exact absurd (Finset.mem_univ r) hnot
    · rfl
  · change q.coeff e = p.coeff e
    rw [coeff_sum, Finset.sum_eq_single (⟨e.degree, he⟩ : Fin (d + 1))]
    · simp [coeff_homogeneousComponent]
    · intro s _ hs
      rw [coeff_homogeneousComponent, ite_eq_right]
      intro hse
      exact absurd (Fin.ext hse.symm) hs
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun r _ ↦ ?_)
    have hle : (homogeneousComponent r.1 p).totalDegree ≤ r.1 := by
      refine Finset.sup_le fun e he ↦ ?_
      have hne : (homogeneousComponent r.1 p).coeff e ≠ 0 := mem_support_iff.mp he
      rw [coeff_homogeneousComponent] at hne
      by_cases hdeg : e.degree = r.1
      · simpa [Finsupp.degree_apply, Finsupp.sum] using hdeg.le
      · simp [hdeg] at hne
    exact hle.trans (Nat.lt_succ_iff.mp r.2)

end Helpers

/-! ### Complexity Reduction Bounds for Symmetrization -/

section MainTheorem

/-- Circuit complexity upper bound from symmetrization: for every `n : ℕ` and every polynomial
`f ∈ ℂ[x_1, …, x_n]` of total degree `d = f.totalDegree`, with `ℓ = Nat.clog 2 (d + 1)`:
`L(f) ≤ (d + 1)^2 · (L(f_Sym) + n · (1 + (9 n + 19) ℓ + 2 ℓ^2)) + d + 5`,
which is `Õ(d^2 L(f_Sym) + d^2 n^2)`. -/
theorem arithCircuitComplexity_le_of_symPoly {n : ℕ} (f : MvPolynomial (Fin n) ℂ) :
    let d := f.totalDegree
    let ℓ := Nat.clog 2 (d + 1)
    arithCircuitComplexity f ≤
      (d + 1) ^ 2 * (arithCircuitComplexity (symPoly f) + n * (1 + (9 * n + 19) * ℓ + 2 * ℓ ^ 2)) +
        d + 5 := by
  intro d ℓ
  cases n with
  | zero =>
    rw [symPoly_zero_vars]
    have h1 : 1 ≤ (d + 1) ^ 2 := Nat.one_le_pow 2 (d + 1) (Nat.succ_pos d)
    nlinarith
  | succ m =>
    have hn : 1 ≤ m + 1 := Nat.succ_pos m
    have hpow : d + 1 ≤ 2 ^ ℓ := Nat.le_pow_clog (by omega) (d + 1)
    obtain ⟨cD, hcD, hcD_size⟩ := exists_circuit_approx_vietaRoots hn ℓ
    obtain ⟨cf, hcf, hcf_size⟩ := exists_min_arithCircuit (symPoly f)
    let cComp := cf.comp cD
    set h := aeval (fun i ↦ cD.polynomial i) (symPoly f)
    have hcComp : cComp.polynomial 0 = h := by
      rw [Circuit.polynomial, Circuit.eval_comp, ← Circuit.aeval_polynomial_mvPolynomial, hcf]
      rfl
    have hL_h : arithCircuitComplexity h ≤
        arithCircuitComplexity (symPoly f) +
          (m + 1) * (1 + (9 * (m + 1) + 19) * ℓ + 2 * ℓ ^ 2) := by
      calc
        arithCircuitComplexity h ≤ cComp.size := arithCircuitComplexity_le cComp hcComp
        _ = cD.size + cf.size := Circuit.size_comp cf cD
        _ ≤ arithCircuitComplexity (symPoly f) +
              (m + 1) * (1 + (9 * (m + 1) + 19) * ℓ + 2 * ℓ ^ 2) := by omega
    have htrunc : ∑ r ∈ range (d + 1), homogeneousComponent r h = shiftLast f :=
      sum_homogeneousComponent_aeval_symPoly hn f le_rfl (fun i ↦ cD.polynomial i)
        (fun i ↦ (hcD i).mono hpow)
    have hL_shift : arithCircuitComplexity (shiftLast f) ≤
        (d + 1) ^ 2 * arithCircuitComplexity h + d + 3 := by
      rw [← htrunc]
      exact arithCircuitComplexity_sum_homogeneousComponents_le h d
    have hL_f : arithCircuitComplexity f ≤ arithCircuitComplexity (shiftLast f) + 2 := by
      simpa only [unshiftLast_shiftLast] using arithCircuitComplexity_unshiftLast_le (shiftLast f)
    have hmul : (d + 1) ^ 2 * arithCircuitComplexity h ≤
        (d + 1) ^ 2 * (arithCircuitComplexity (symPoly f) +
          (m + 1) * (1 + (9 * (m + 1) + 19) * ℓ + 2 * ℓ ^ 2)) :=
      Nat.mul_le_mul_left ((d + 1) ^ 2) hL_h
    omega

/-- Oracle circuit complexity upper bound from symmetrization: for every `n : ℕ` and every
polynomial `f ∈ ℂ[x_1, …, x_n]` of total degree `d = f.totalDegree`, with
`d_Sym = (symPoly f).totalDegree` and `ℓ = Nat.clog 2 (d + 1)`:
`L^{f_Sym}(f) ≤ (d + 1)^2 · n · (1 + (9 n + 19) ℓ + 2 ℓ^2)
                + (d · d_Sym + 1) · (n · (3 · (d + 1)) + 4) + 4`,
which is `Õ(n^3 d^2 + n d^2 d_Sym) ⊆ Õ(n^3 d^2 d_Sym)`. -/
theorem oracleCircuitComplexity_symPoly_le {n : ℕ} (f : MvPolynomial (Fin n) ℂ) :
    let d := f.totalDegree
    let dSym := (symPoly f).totalDegree
    let ℓ := Nat.clog 2 (d + 1)
    oracleCircuitComplexity (symPoly f) f ≤
      (d + 1) ^ 2 * (n * (1 + (9 * n + 19) * ℓ + 2 * ℓ ^ 2)) +
        (d * dSym + 1) * (n * (3 * (d + 1)) + 4) + 4 := by
  intro d dSym ℓ
  cases n with
  | zero =>
    have hsym : symPoly f = f := symPoly_zero_vars f
    rw [hsym]
    have h1 : oracleCircuitComplexity f f ≤ 1 := by
      let fns : Fin 0 → (Fin 0 → MvPolynomial (Fin 0) ℂ) → MvPolynomial (Fin 0) ℂ := Fin.elim0
      have hsyn := synthesis_oracle_call (K := ℂ) (n := 0) (k := 0) (g := f) (s := inputs 0)
        fns (fun i ↦ i.elim0)
      refine (oracleCircuitComplexity_le_of_synthesis ?_ hsyn).trans le_rfl
      have : aeval (fun i : Fin 0 ↦ fns i X) f = f := by
        have hid : aeval (fun i : Fin 0 ↦ fns i X) = AlgHom.id ℂ (MvPolynomial (Fin 0) ℂ) :=
          MvPolynomial.algHom_ext fun i ↦ i.elim0
        rw [hid, AlgHom.id_apply]
      exact this
    omega
  | succ m =>
    have hn : 1 ≤ m + 1 := Nat.succ_pos m
    have hpow : d + 1 ≤ 2 ^ ℓ := Nat.le_pow_clog (by omega) (d + 1)
    obtain ⟨cD, hcD, hcD_size⟩ := exists_circuit_approx_vietaRoots hn ℓ
    obtain ⟨cD', hcD', hcD'_size⟩ := exists_homogenized_circuit cD d
    let D' : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℂ :=
      fun p ↦ ∑ r : Fin (d + 1), homogeneousComponent r.1 (cD.polynomial p)
    have hD'_comp : ∀ (p : Fin (m + 1)) (r : Fin (d + 1)),
        homogeneousComponent r.1 (D' p) = homogeneousComponent r.1 (cD.polynomial p) :=
      fun p r ↦ (truncate_props (cD.polynomial p)).1 r
    have hD'_mod : ∀ p : Fin (m + 1),
        ModIdealPow (d + 1) (D' p : MvPowerSeries (Fin (m + 1)) ℂ) (vietaRoot (m + 1) p) :=
      fun p ↦ ((truncate_props (cD.polynomial p)).2.1).trans ((hcD p).mono hpow)
    have hD'_deg : ∀ p : Fin (m + 1), (D' p).totalDegree ≤ d :=
      fun p ↦ (truncate_props (cD.polynomial p)).2.2
    have hcD'_D' : ∀ (p : Fin (m + 1)) (r : Fin (d + 1)),
        cD'.polynomial (finProdFinEquiv (p, r)) = homogeneousComponent r.1 (D' p) :=
      fun p r ↦ (hcD' p r).trans (hD'_comp p r).symm
    have hD'_eq : ∀ p : Fin (m + 1),
        D' p = ∑ r : Fin (d + 1), homogeneousComponent r.1 (D' p) :=
      fun p ↦ Finset.sum_congr rfl fun r _ ↦ (hD'_comp p r).symm
    have hdeg_comp : (aeval D' (symPoly f)).totalDegree ≤ d * dSym :=
      totalDegree_aeval_le_mul hD'_deg (symPoly f)
    have htrunc : ∑ r ∈ range (d + 1), homogeneousComponent r (aeval D' (symPoly f)) =
        shiftLast f :=
      sum_homogeneousComponent_aeval_symPoly hn f le_rfl D' hD'_mod
    have hL_shift : oracleCircuitComplexity (symPoly f) (shiftLast f) ≤
        cD'.size + (d * dSym + 1) * ((m + 1) * (3 * (d + 1)) + 4) + 1 := by
      rw [← htrunc]
      exact oracleCircuitComplexity_lowDegree_comp_le (symPoly f) D' cD' hcD'_D' hD'_eq hdeg_comp
    have hL_f : oracleCircuitComplexity (symPoly f) f ≤
        oracleCircuitComplexity (symPoly f) (shiftLast f) + 2 := by
      simpa only [unshiftLast_shiftLast] using
        oracleCircuitComplexity_unshiftLast_le (symPoly f) (shiftLast f)
    have hmul : (d + 1) ^ 2 * cD.size ≤
        (d + 1) ^ 2 * ((m + 1) * (1 + (9 * (m + 1) + 19) * ℓ + 2 * ℓ ^ 2)) :=
      Nat.mul_le_mul_left ((d + 1) ^ 2) hcD_size
    omega

/-- Polynomial oracle complexity bound in `(n, d)`: using
`deg(f_Sym) ≤ n · deg(f)` (`totalDegree_symPoly_le`) and `Nat.clog 2 (d + 1) ≤ d + 1`, the oracle
circuit complexity `L^{f_Sym}(f)` is bounded by an explicit polynomial in `(n, d)` of degree
`≤ 4` in `d` and `≤ 2` in `n` (and in particular `O(n^2 d^4)` / `Õ(n^2 d^3)`). -/
theorem oracleCircuitComplexity_symPoly_poly_bound {n : ℕ} (f : MvPolynomial (Fin n) ℂ) :
    let d := f.totalDegree
    oracleCircuitComplexity (symPoly f) f ≤
      32 * (n + 1) ^ 2 * (d + 1) ^ 4 + 4 := by
  intro d
  have h1 := oracleCircuitComplexity_symPoly_le f
  have hdSym : (symPoly f).totalDegree ≤ n * d := totalDegree_symPoly_le f
  have hlog : Nat.clog 2 (d + 1) ≤ d + 1 := by
    refine Nat.clog_le_of_le_pow ?_
    exact (Nat.lt_two_pow_self (n := d + 1)).le
  set ℓ := Nat.clog 2 (d + 1)
  set dSym := (symPoly f).totalDegree
  have hpart1 : n * (1 + (9 * n + 19) * ℓ + 2 * ℓ ^ 2) ≤
      22 * (n + 1) ^ 2 * (d + 1) ^ 2 := by
    have h1' : 1 ≤ (d + 1) ^ 2 := Nat.one_le_pow 2 (d + 1) (Nat.succ_pos d)
    have h2' : ℓ ≤ (d + 1) ^ 2 := hlog.trans (by nlinarith)
    have h3' : ℓ ^ 2 ≤ (d + 1) ^ 2 := Nat.pow_le_pow_left hlog 2
    nlinarith
  have hpart2 : (d * dSym + 1) * (n * (3 * (d + 1)) + 4) ≤
      10 * (n + 1) ^ 2 * (d + 1) ^ 4 := by
    have ha : d * dSym + 1 ≤ (n + 1) * (d + 1) ^ 2 := by nlinarith
    have hb : n * (3 * (d + 1)) + 4 ≤ 7 * (n + 1) * (d + 1) := by nlinarith
    have hmul := Nat.mul_le_mul ha hb
    have hpow : (d + 1) ^ 3 ≤ (d + 1) ^ 4 := by
      have hd1 : 1 ≤ d + 1 := Nat.succ_pos d
      calc
        (d + 1) ^ 3 = (d + 1) ^ 3 * 1 := (mul_one _).symm
        _ ≤ (d + 1) ^ 3 * (d + 1) := Nat.mul_le_mul_left _ hd1
        _ = (d + 1) ^ 4 := by ring
    have hle : (n + 1) * (d + 1) ^ 2 * (7 * (n + 1) * (d + 1)) =
        7 * (n + 1) ^ 2 * (d + 1) ^ 3 := by ring
    rw [hle] at hmul
    have hle2 : 7 * (n + 1) ^ 2 * (d + 1) ^ 3 ≤ 7 * (n + 1) ^ 2 * (d + 1) ^ 4 :=
      Nat.mul_le_mul_left (7 * (n + 1) ^ 2) hpow
    nlinarith
  have hpart1' := Nat.mul_le_mul_left ((d + 1) ^ 2) hpart1
  nlinarith

end MainTheorem

end CslibFrontier.Computability.Circuit.Arithmetic
