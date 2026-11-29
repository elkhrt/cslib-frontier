module

public import CslibFrontier.Computability.Circuit.Arithmetic.VNP
public import CslibFrontier.Computability.Circuit.MapOp
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Data.Fin.VecNotation

/-!
# Oracle Arithmetic Circuits, c-Reductions, and Symmetric Polynomial Families

Defines core concepts in algebraic circuit complexity and symmetric polynomials:

* The symmetrization map `symPoly f = f(e_1^n, …, e_n^n)`, the Fundamental Theorem of Symmetric
  Polynomials (`fundamental_theorem_symmetric_polynomials`), and degree bounds
  `deg(f) ≤ deg(f_Sym) ≤ n · deg(f)`.
* Arithmetic circuit complexity `arithCircuitComplexity` (`L(f)`) and multi-output complexity
  `arithMultiComplexity` (`L(S)`).
* Oracle arithmetic circuits `arithOracleSignature K k`, oracle evaluation `oraclePolynomial`,
  and oracle complexity `oracleCircuitComplexity` (`L^g(f)`), with simulation and composition
  bounds.
* Oracle-circuit `c`-reductions `IsCReduction` (`≤_c`), `VNP`-hardness/completeness under
  `c`-reductions (`IsVNPCHard`, `IsVNPCComplete`), and symmetrized polynomial families
  (`symFamily`).
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

universe u

/-! ### Symmetric polynomials and elementary symmetric polynomials -/

section SymmetricPolynomials

variable {R : Type*} [CommRing R]

/-- The symmetric polynomial `f_Sym = f(e_1^n, …, e_n^n)` corresponding to
`f ∈ R[x_1, …, x_n]`. -/
noncomputable def symPoly {n : ℕ} (f : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  (MvPolynomial.esymmAlgHom (Fin n) R n f).val

/-- `symPoly f` equals evaluating `f` at the elementary symmetric polynomials
`e_1^n, …, e_n^n`. -/
theorem symPoly_eq_aeval {n : ℕ} (f : MvPolynomial (Fin n) R) :
    symPoly f = aeval (fun i : Fin n ↦ esymm (Fin n) R (i.1 + 1)) f :=
  esymmAlgHom_apply f

/-- `symPoly f` is always a symmetric polynomial. -/
theorem isSymmetric_symPoly {n : ℕ} (f : MvPolynomial (Fin n) R) : (symPoly f).IsSymmetric :=
  (esymmAlgHom (Fin n) R n f).property

/-- `symPoly` preserves zero. -/
@[simp] theorem symPoly_zero {n : ℕ} : symPoly (0 : MvPolynomial (Fin n) R) = 0 := by
  simp [symPoly]

/-- `symPoly` preserves one. -/
@[simp] theorem symPoly_one {n : ℕ} : symPoly (1 : MvPolynomial (Fin n) R) = 1 := by
  simp [symPoly]

/-- `symPoly` preserves constants. -/
@[simp] theorem symPoly_C {n : ℕ} (c : R) :
    symPoly (C c : MvPolynomial (Fin n) R) = C c := by
  simp [symPoly_eq_aeval]

/-- `symPoly` maps `X i` to the `(i + 1)`-th elementary symmetric polynomial. -/
@[simp] theorem symPoly_X {n : ℕ} (i : Fin n) :
    symPoly (X i : MvPolynomial (Fin n) R) = esymm (Fin n) R (i.1 + 1) := by
  simp [symPoly_eq_aeval]

/-- `symPoly` is additive. -/
@[simp] theorem symPoly_add {n : ℕ} (f g : MvPolynomial (Fin n) R) :
    symPoly (f + g) = symPoly f + symPoly g := by
  simp [symPoly]

/-- `symPoly` is multiplicative. -/
@[simp] theorem symPoly_mul {n : ℕ} (f g : MvPolynomial (Fin n) R) :
    symPoly (f * g) = symPoly f * symPoly g := by
  simp [symPoly]

/-- `symPoly` is injective. -/
theorem symPoly_injective (n : ℕ) :
    Function.Injective (symPoly (R := R) (n := n)) := fun _ _ h ↦
  esymmAlgHom_fin_injective R (le_refl n) (Subtype.ext h)

/-- **Fundamental Theorem of Symmetric Polynomials.** For every symmetric
polynomial `g ∈ R[x_1, …, x_n]`, there exists a unique polynomial `f ∈ R[y_1, …, y_n]` such
that `g = f(e_1^n, …, e_n^n)`. -/
theorem fundamental_theorem_symmetric_polynomials {n : ℕ} {g : MvPolynomial (Fin n) R}
    (hg : g.IsSymmetric) : ∃! f : MvPolynomial (Fin n) R, symPoly f = g := by
  obtain ⟨f, hf⟩ := (esymmAlgHom_fin_bijective R n).2 ⟨g, hg⟩
  refine ⟨f, congrArg Subtype.val hf, fun f' hf' ↦ ?_⟩
  exact symPoly_injective n (hf'.trans (congrArg Subtype.val hf).symm)

/-- The `k`-th elementary symmetric polynomial `e_k^n` is homogeneous of degree `k`. -/
theorem isHomogeneous_esymm (n k : ℕ) : MvPolynomial.IsHomogeneous (esymm (Fin n) R k) k := by
  rw [esymm_eq_sum_monomial]
  refine IsHomogeneous.sum _ _ _ fun t ht ↦ ?_
  intro d hd
  rw [coeff_monomial] at hd
  split_ifs at hd with hdt
  · subst hdt
    rw [Finset.mem_powersetCard] at ht
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, ht.2]
  · exact absurd rfl hd

/-- Total degree of an elementary symmetric polynomial `e_k^n` is at most `k`. -/
theorem totalDegree_esymm_le (n k : ℕ) :
    (esymm (Fin n) R k).totalDegree ≤ k :=
  (isHomogeneous_esymm (R := R) n k).totalDegree_le

/-- Upper degree bound for symmetrization: `deg(f_Sym) ≤ n · deg(f)`. -/
theorem totalDegree_symPoly_le {n : ℕ} (f : MvPolynomial (Fin n) R) :
    (symPoly f).totalDegree ≤ n * f.totalDegree := by
  rw [symPoly_eq_aeval, aeval_def, eval₂_eq']
  refine totalDegree_finsetSum_le fun d hd ↦ ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    ∑ i : Fin n, (esymm (Fin n) R (i.1 + 1) ^ d i).totalDegree
        ≤ ∑ i : Fin n, d i * (esymm (Fin n) R (i.1 + 1)).totalDegree :=
          Finset.sum_le_sum fun i _ ↦ totalDegree_pow _ _
    _ ≤ ∑ i : Fin n, d i * n := Finset.sum_le_sum fun i _ ↦
          Nat.mul_le_mul_left _ ((totalDegree_esymm_le (R := R) n (i.1 + 1)).trans i.2)
    _ = n * ∑ i : Fin n, d i := by rw [← Finset.sum_mul, mul_comm]
    _ = n * d.sum (fun _ k ↦ k) := by rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    _ ≤ n * f.totalDegree := Nat.mul_le_mul_left _ (le_totalDegree hd)

/-- Weighted degree of a monomial `e : Fin n →₀ ℕ` assigning weight `i + 1` to variable `i`. -/
private def symWeight {n : ℕ} (e : Fin n →₀ ℕ) : ℕ :=
  e.sum fun i k ↦ k * (i.1 + 1)

private theorem degree_le_symWeight {n : ℕ} (e : Fin n →₀ ℕ) : e.degree ≤ symWeight e := by
  rw [Finsupp.degree, symWeight]
  exact Finset.sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

private theorem isHomogeneous_esymm_monomial {n : ℕ} (e : Fin n →₀ ℕ) (c : R) :
    MvPolynomial.IsHomogeneous (symPoly (monomial e c)) (symWeight e) := by
  rw [symPoly_eq_aeval, aeval_monomial, algebraMap_eq]
  have hprod : MvPolynomial.IsHomogeneous
      (e.prod fun i k ↦ esymm (Fin n) R (i.1 + 1) ^ k) (symWeight e) := by
    rw [Finsupp.prod, symWeight, Finsupp.sum]
    simpa [mul_comm] using
      IsHomogeneous.prod e.support (fun i ↦ esymm (Fin n) R (i.1 + 1) ^ e i)
        (fun i ↦ e i * (i.1 + 1))
        (fun i _ ↦ by
          simpa [mul_comm] using (isHomogeneous_esymm (R := R) n (i.1 + 1)).pow (e i))
  simpa using (isHomogeneous_C (Fin n) c).mul hprod

/-- Lower degree bound for symmetrization: `deg(f) ≤ deg(f_Sym)`. -/
theorem le_totalDegree_symPoly {n : ℕ} (f : MvPolynomial (Fin n) R) :
    f.totalDegree ≤ (symPoly f).totalDegree := by
  by_cases hf : f = 0
  · simp [hf]
  have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  obtain ⟨e₀, he₀, hmax⟩ := Finset.exists_max_image f.support symWeight hne
  set W := symWeight e₀
  let topPart : MvPolynomial (Fin n) R :=
    ∑ e ∈ f.support.filter (fun e ↦ symWeight e = W), monomial e (f.coeff e)
  have htop_ne : topPart ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : MvPolynomial (Fin n) R ↦ p.coeff e₀) h0
    simp only [topPart, coeff_sum, coeff_monomial] at hcoeff
    have hmem : e₀ ∈ f.support.filter (fun e ↦ symWeight e = W) :=
      Finset.mem_filter.mpr ⟨he₀, rfl⟩
    rw [Finset.sum_eq_single e₀] at hcoeff
    · simp only [↓reduceIte] at hcoeff
      exact (mem_support_iff.mp he₀) hcoeff
    · intro e _ hne'
      simp [hne']
    · intro hnot
      exact absurd hmem hnot
  have hsym_top_ne : symPoly topPart ≠ 0 := fun h0 ↦
    htop_ne (symPoly_injective n (h0.trans symPoly_zero.symm))
  have hcomp : homogeneousComponent W (symPoly f) = symPoly topPart := by
    have hf_eq : f = ∑ e ∈ f.support, monomial e (f.coeff e) := f.as_sum
    have h1 : symPoly f = ∑ e ∈ f.support, symPoly (monomial e (f.coeff e)) := by
      conv_lhs => rw [hf_eq]
      rw [symPoly_eq_aeval, map_sum]
      exact Finset.sum_congr rfl fun e _ ↦ (symPoly_eq_aeval _).symm
    have h2 : symPoly topPart =
        ∑ e ∈ f.support.filter (fun e ↦ symWeight e = W),
          symPoly (monomial e (f.coeff e)) := by
      rw [symPoly_eq_aeval, map_sum]
      exact Finset.sum_congr rfl fun e _ ↦ (symPoly_eq_aeval _).symm
    rw [h1, h2, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hhom := isHomogeneous_esymm_monomial e (f.coeff e)
    ext d
    rw [coeff_homogeneousComponent]
    by_cases hW : symWeight e = W
    · simp only [hW, ↓reduceIte]
      by_cases hd : d.degree = W
      · simp [hd]
      · simp only [hd, ↓reduceIte]
        by_contra hne0
        have hdeg := hhom (Ne.symm hne0)
        have hdeg' : d.degree = symWeight e := by
          simpa [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum] using hdeg
        exact hd (hdeg'.trans hW)
    · simp only [hW, ↓reduceIte]
      by_cases hd : d.degree = W
      · simp only [hd, ↓reduceIte]
        by_contra hne0
        have hdeg := hhom hne0
        have hdeg' : d.degree = symWeight e := by
          simpa [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum] using hdeg
        exact hW (hdeg'.symm.trans hd)
      · simp [hd]
  have hW_le : W ≤ (symPoly f).totalDegree := by
    have hne' : (homogeneousComponent W (symPoly f)).support.Nonempty :=
      MvPolynomial.support_nonempty.mpr (hcomp ▸ hsym_top_ne)
    obtain ⟨d, hd⟩ := hne'
    have hcoeff : (homogeneousComponent W (symPoly f)).coeff d ≠ 0 :=
      mem_support_iff.mp hd
    rw [coeff_homogeneousComponent] at hcoeff
    split_ifs at hcoeff with hdW
    · exact hdW ▸ le_totalDegree (mem_support_iff.mpr hcoeff)
    · exact absurd rfl hcoeff
  refine le_trans ?_ hW_le
  rw [totalDegree, Finset.sup_le_iff]
  intro e he
  exact (degree_le_symWeight e).trans (hmax e he)

end SymmetricPolynomials

/-! ### Arithmetic circuit complexity `L(f)` and `L(S)` -/

section ArithmeticComplexity

variable {K : Type u} [CommSemiring K]

/-- Every multivariate polynomial in `Fin n` variables is computed by some arithmetic circuit. -/
theorem exists_arithCircuit {n : ℕ} (f : MvPolynomial (Fin n) K) :
    ∃ c : Circuit (arithSignature K) n 1, c.polynomial 0 = f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have hsyn : Synthesis (arithInterpretationWith K C) (inputs n)
        {fun _ : Fin n → MvPolynomial (Fin n) K ↦ C a} 1 :=
      Synthesis.arith_const a
    obtain ⟨c, hc, _⟩ := hsyn.exists_circuit_polynomial
    exact ⟨c, hc⟩
  | add p q hp hq =>
    obtain ⟨cp, hcp⟩ := hp
    obtain ⟨cq, hcq⟩ := hq
    let addGate : Circuit (arithSignature K) 2 1 :=
      Circuit.oneGate (σ := arithSignature K) .add (fun i ↦ i)
    refine ⟨addGate.comp (cp.append cq), ?_⟩
    rw [Circuit.polynomial, Circuit.eval_comp, Circuit.eval_append]
    change (cp.eval (arithInterpretationWith K C) X 0) +
      (cq.eval (arithInterpretationWith K C) X 0) = p + q
    rw [← Circuit.polynomial, ← Circuit.polynomial, hcp, hcq]
  | mul_X p i hp =>
    obtain ⟨cp, hcp⟩ := hp
    let mulGate : Circuit (arithSignature K) 2 1 :=
      Circuit.oneGate (σ := arithSignature K) .mul (fun j ↦ j)
    let xiCirc : Circuit (arithSignature K) n 1 := Circuit.wiring (arithSignature K) (fun _ ↦ i)
    refine ⟨mulGate.comp (cp.append xiCirc), ?_⟩
    rw [Circuit.polynomial, Circuit.eval_comp, Circuit.eval_append]
    change (cp.eval (arithInterpretationWith K C) X 0) * (X i) = p * X i
    rw [← Circuit.polynomial, hcp]

/-- Every finite family of multivariate polynomials is computed by some multi-output arithmetic
circuit. -/
theorem exists_arithMultiCircuit {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) K) :
    ∃ c : Circuit (arithSignature K) n m, ∀ j : Fin m, c.polynomial j = F j := by
  choose cs hcs using fun j ↦ exists_arithCircuit (F j)
  refine ⟨Circuit.pi cs, fun j ↦ ?_⟩
  rw [Circuit.polynomial, Circuit.eval_pi]
  exact hcs j

/-- Arithmetic circuit complexity `L(f)`: the minimum size of an arithmetic
circuit computing `f ∈ K[x_1, …, x_n]`. -/
noncomputable def arithCircuitComplexity {n : ℕ} (f : MvPolynomial (Fin n) K) : ℕ :=
  sInf {s : ℕ | ∃ c : Circuit (arithSignature K) n 1, c.polynomial 0 = f ∧ c.size ≤ s}

/-- Multi-output arithmetic circuit complexity `L(F)` for a finite tuple `F` of polynomials. -/
noncomputable def arithMultiComplexity {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) K) : ℕ :=
  sInf {s : ℕ | ∃ c : Circuit (arithSignature K) n m,
    (∀ j : Fin m, c.polynomial j = F j) ∧ c.size ≤ s}

/-- Upper bound on `arithCircuitComplexity` from an explicit circuit. -/
theorem arithCircuitComplexity_le {n : ℕ} {f : MvPolynomial (Fin n) K}
    (c : Circuit (arithSignature K) n 1) (hc : c.polynomial 0 = f) :
    arithCircuitComplexity f ≤ c.size :=
  Nat.sInf_le ⟨c, hc, le_rfl⟩

/-- Upper bound on `arithCircuitComplexity` from a `Synthesis` certificate. -/
theorem arithCircuitComplexity_le_of_synthesis {n cost : ℕ} {f : MvPolynomial (Fin n) K}
    {F : (Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K}
    (hF : F X = f)
    (hsyn : Synthesis (arithInterpretationWith K C) (inputs n) {F} cost) :
    arithCircuitComplexity f ≤ cost := by
  obtain ⟨c, hc, hsize⟩ := hsyn.exists_circuit_polynomial
  exact (arithCircuitComplexity_le c (hc.trans hF)).trans hsize

/-- Every polynomial has a circuit attaining `arithCircuitComplexity f`. -/
theorem exists_min_arithCircuit {n : ℕ} (f : MvPolynomial (Fin n) K) :
    ∃ c : Circuit (arithSignature K) n 1,
      c.polynomial 0 = f ∧ c.size = arithCircuitComplexity f := by
  have hne : {s : ℕ | ∃ c : Circuit (arithSignature K) n 1,
      c.polynomial 0 = f ∧ c.size ≤ s}.Nonempty := by
    obtain ⟨c, hc⟩ := exists_arithCircuit f
    exact ⟨c.size, c, hc, le_rfl⟩
  obtain ⟨c, hc, hle⟩ := Nat.sInf_mem hne
  exact ⟨c, hc, le_antisymm hle (arithCircuitComplexity_le c hc)⟩

/-- Upper bound on `arithMultiComplexity` from an explicit multi-output circuit. -/
theorem arithMultiComplexity_le {n m : ℕ} {F : Fin m → MvPolynomial (Fin n) K}
    (c : Circuit (arithSignature K) n m) (hc : ∀ j, c.polynomial j = F j) :
    arithMultiComplexity F ≤ c.size :=
  Nat.sInf_le ⟨c, hc, le_rfl⟩

/-- Every tuple of polynomials has a multi-output circuit attaining `arithMultiComplexity F`. -/
theorem exists_min_arithMultiCircuit {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) K) :
    ∃ c : Circuit (arithSignature K) n m,
      (∀ j, c.polynomial j = F j) ∧ c.size = arithMultiComplexity F := by
  have hne : {s : ℕ | ∃ c : Circuit (arithSignature K) n m,
      (∀ j, c.polynomial j = F j) ∧ c.size ≤ s}.Nonempty := by
    obtain ⟨c, hc⟩ := exists_arithMultiCircuit F
    exact ⟨c.size, c, hc, le_rfl⟩
  obtain ⟨c, hc, hle⟩ := Nat.sInf_mem hne
  exact ⟨c, hc, le_antisymm hle (arithMultiComplexity_le c hc)⟩

/-- Upper bound on `arithMultiComplexity` from a `Synthesis` certificate. -/
theorem arithMultiComplexity_le_of_synthesis {n m cost : ℕ}
    {F : Fin m → MvPolynomial (Fin n) K}
    {G : Fin m → (Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K}
    (hG : ∀ j, G j X = F j)
    (hsyn : Synthesis (arithInterpretationWith K C) (inputs n) (Set.range G) cost) :
    arithMultiComplexity F ≤ cost := by
  obtain ⟨c, hc, hsize⟩ := hsyn.exists_circuit_outputs
  exact (arithMultiComplexity_le c (fun j ↦ (congrFun (hc X) j).trans (hG j))).trans hsize

/-- A constant polynomial has arithmetic circuit complexity at most `1`. -/
theorem arithCircuitComplexity_C_le {n : ℕ} (a : K) :
    arithCircuitComplexity (C a : MvPolynomial (Fin n) K) ≤ 1 :=
  arithCircuitComplexity_le_of_synthesis rfl (Synthesis.arith_const a)

/-- Subtracting two available functions in an arithmetic circuit over a commutative ring costs at
most `3` gates (`-1` constant, multiplication, addition). -/
theorem synthesis_arith_sub {R : Type u} [CommRing R] {n : ℕ}
    {s : Set ((Fin n → MvPolynomial (Fin n) R) → MvPolynomial (Fin n) R)}
    {f g : (Fin n → MvPolynomial (Fin n) R) → MvPolynomial (Fin n) R}
    (hf : f ∈ s) (hg : g ∈ s) :
    Synthesis (arithInterpretationWith R C) s {fun x ↦ f x - g x} 3 := by
  have h1 : Synthesis (arithInterpretationWith R C) s {fun _ ↦ C (-1 : R)} 1 :=
    Synthesis.arith_const (-1 : R)
  have h2 : Synthesis (arithInterpretationWith R C) (s ∪ {fun _ ↦ C (-1 : R)})
      {fun x ↦ C (-1 : R) * g x} 1 :=
    Synthesis.arith_mul (Set.mem_union_right _ rfl) (Set.mem_union_left _ hg)
  have h3 : Synthesis (arithInterpretationWith R C)
      ((s ∪ {fun _ ↦ C (-1 : R)}) ∪ {fun x ↦ C (-1 : R) * g x})
      {fun x ↦ f x + C (-1 : R) * g x} 1 :=
    Synthesis.arith_add (Set.mem_union_left _ (Set.mem_union_left _ hf))
      (Set.mem_union_right _ rfl)
  have hsub : (fun x ↦ f x + C (-1 : R) * g x) = (fun x ↦ f x - g x) := by
    funext x
    simp [sub_eq_add_neg]
  rw [hsub] at h3
  have h12 := h1.comp h2
  have h123 := h12.trans (h3.mono (by
    intro u hu
    rcases hu with (hu | hu) | hu
    · exact Or.inl hu
    · exact Or.inr (Or.inl hu)
    · exact Or.inr (Or.inr hu)) Set.Subset.rfl le_rfl)
  exact h123.mono Set.Subset.rfl Set.Subset.rfl (by omega)

end ArithmeticComplexity

/-! ### Oracle arithmetic circuits and oracle complexity `L^g(f)` -/

section OracleCircuits

/-- Operations of an arithmetic circuit equipped with an oracle gate of arity `k`. -/
inductive ArithOracleOp (K : Type u) (k : ℕ) : Type u
  /-- Addition gate of arity `2`. -/
  | add
  /-- Multiplication gate of arity `2`. -/
  | mul
  /-- Constant gate of arity `0`. -/
  | const (c : K)
  /-- Oracle evaluation gate of arity `k`. -/
  | oracle

/-- Arity of each oracle arithmetic operation. -/
abbrev ArithOracleOp.arity (K : Type u) (k : ℕ) : ArithOracleOp K k → ℕ
  | .add => 2
  | .mul => 2
  | .const _ => 0
  | .oracle => k

/-- The oracle arithmetic signature over `K` with a `k`-ary oracle gate. -/
abbrev arithOracleSignature (K : Type u) (k : ℕ) : Signature.{u} where
  Op := ArithOracleOp K k
  Arity := ArithOracleOp.arity K k

/-- Signature homomorphism embedding ordinary arithmetic gates into the oracle arithmetic
signature. -/
def arithToOracleHom (K : Type u) (k : ℕ) :
    (arithSignature K).Hom (arithOracleSignature K k) where
  toFun
    | .add => .add
    | .mul => .mul
    | .const c => .const c
  arity_eq op := by cases op <;> rfl

/-- Interpretation of the oracle arithmetic signature in `MvPolynomial (Fin n) K`, where the
oracle gate evaluates a fixed polynomial `g ∈ K[y_1, …, y_k]`. -/
@[expose] noncomputable def arithOracleInterpretation {K : Type u} [CommSemiring K] {k n : ℕ}
    (g : MvPolynomial (Fin k) K) :
    Interpretation (arithOracleSignature K k) (MvPolynomial (Fin n) K)
  | .add, x => x 0 + x 1
  | .mul, x => x 0 * x 1
  | .const c, _ => C c
  | .oracle, x => aeval x g

/-- Evaluating `.add` under `arithOracleInterpretation` adds its two arguments. -/
@[simp] theorem arithOracleInterpretation_add {K : Type u} [CommSemiring K] {k n : ℕ}
    (g : MvPolynomial (Fin k) K) (x : Fin 2 → MvPolynomial (Fin n) K) :
    arithOracleInterpretation g .add x = x 0 + x 1 := rfl

/-- Evaluating `.mul` under `arithOracleInterpretation` multiplies its two arguments. -/
@[simp] theorem arithOracleInterpretation_mul {K : Type u} [CommSemiring K] {k n : ℕ}
    (g : MvPolynomial (Fin k) K) (x : Fin 2 → MvPolynomial (Fin n) K) :
    arithOracleInterpretation g .mul x = x 0 * x 1 := rfl

/-- Evaluating `.const c` under `arithOracleInterpretation` gives `C c`. -/
@[simp] theorem arithOracleInterpretation_const {K : Type u} [CommSemiring K] {k n : ℕ}
    (g : MvPolynomial (Fin k) K) (c : K) (x : Fin 0 → MvPolynomial (Fin n) K) :
    arithOracleInterpretation g (.const c) x = C c := rfl

/-- Evaluating `.oracle` under `arithOracleInterpretation` substitutes the inputs into `g`. -/
@[simp] theorem arithOracleInterpretation_oracle {K : Type u} [CommSemiring K] {k n : ℕ}
    (g : MvPolynomial (Fin k) K) (x : Fin k → MvPolynomial (Fin n) K) :
    arithOracleInterpretation g .oracle x = aeval x g := rfl

/-- The formal polynomial computed at output `j` of an oracle arithmetic circuit with oracle
`g`. -/
@[expose] noncomputable def oraclePolynomial {K : Type u} [CommSemiring K] {k n m : ℕ}
    (g : MvPolynomial (Fin k) K) (c : Circuit (arithOracleSignature K k) n m) (j : Fin m) :
    MvPolynomial (Fin n) K :=
  c.eval (arithOracleInterpretation g) X j

/-- Evaluating a composed oracle circuit `c₁.comp c₂` evaluates `c₁` on `c₂`'s outputs. -/
theorem oraclePolynomial_comp {K : Type u} [CommSemiring K] {k n m p : ℕ}
    (g : MvPolynomial (Fin k) K) (c₁ : Circuit (arithOracleSignature K k) m p)
    (c₂ : Circuit (arithOracleSignature K k) n m) (j : Fin p) :
    oraclePolynomial g (c₁.comp c₂) j =
      c₁.eval (arithOracleInterpretation g) (c₂.eval (arithOracleInterpretation g) X) j :=
  congrFun (Circuit.eval_comp (I := arithOracleInterpretation g) c₁ c₂ X) j

/-- `arithToOracleHom` preserves the polynomial arithmetic interpretation. -/
theorem arithToOracleHom_preserves {K : Type u} [CommSemiring K] {k n : ℕ}
    (g : MvPolynomial (Fin k) K) :
    (arithToOracleHom K k).Preserves (arithInterpretationWith K C)
      (arithOracleInterpretation (n := n) g) :=
  ⟨fun op _ ↦ by cases op <;> rfl⟩

/-- Lifting a plain arithmetic circuit via `arithToOracleHom` preserves the computed polynomial. -/
theorem oraclePolynomial_mapOp_arithToOracleHom {K : Type u} [CommSemiring K] {k n m : ℕ}
    (g : MvPolynomial (Fin k) K) (c : Circuit (arithSignature K) n m) (j : Fin m) :
    oraclePolynomial g (c.mapOp (arithToOracleHom K k)) j = c.polynomial j := by
  have := arithToOracleHom_preserves (n := n) g
  rw [oraclePolynomial, Circuit.eval_mapOp (I := arithInterpretationWith K C), Circuit.polynomial]

/-- Oracle circuit complexity `L^g(f)`: the minimum size of an oracle arithmetic
circuit with oracle `g ∈ K[y_1, …, y_k]` computing `f ∈ K[x_1, …, x_n]`. -/
noncomputable def oracleCircuitComplexity {K : Type u} [CommSemiring K] {k n : ℕ}
    (g : MvPolynomial (Fin k) K) (f : MvPolynomial (Fin n) K) : ℕ :=
  sInf {s : ℕ | ∃ c : Circuit (arithOracleSignature K k) n 1,
    oraclePolynomial g c 0 = f ∧ c.size ≤ s}

/-- Upper bound on `oracleCircuitComplexity` from an explicit oracle circuit. -/
theorem oracleCircuitComplexity_le {K : Type u} [CommSemiring K] {k n : ℕ}
    {g : MvPolynomial (Fin k) K} {f : MvPolynomial (Fin n) K}
    (c : Circuit (arithOracleSignature K k) n 1) (hc : oraclePolynomial g c 0 = f) :
    oracleCircuitComplexity g f ≤ c.size :=
  Nat.sInf_le ⟨c, hc, le_rfl⟩

/-- Every polynomial has an oracle circuit attaining `oracleCircuitComplexity g f`. -/
theorem exists_min_oracleCircuit {K : Type u} [CommSemiring K] {k n : ℕ}
    (g : MvPolynomial (Fin k) K) (f : MvPolynomial (Fin n) K) :
    ∃ c : Circuit (arithOracleSignature K k) n 1,
      oraclePolynomial g c 0 = f ∧ c.size = oracleCircuitComplexity g f := by
  have hne : {s : ℕ | ∃ c : Circuit (arithOracleSignature K k) n 1,
      oraclePolynomial g c 0 = f ∧ c.size ≤ s}.Nonempty := by
    obtain ⟨c, hc⟩ := exists_arithCircuit f
    refine ⟨c.size, c.mapOp (arithToOracleHom K k), ?_, le_rfl⟩
    rw [oraclePolynomial_mapOp_arithToOracleHom, hc]
  obtain ⟨c, hc, hle⟩ := Nat.sInf_mem hne
  exact ⟨c, hc, le_antisymm hle (oracleCircuitComplexity_le c hc)⟩

/-- Oracle complexity is at most ordinary arithmetic circuit complexity: `L^g(f) ≤ L(f)`. -/
theorem oracleCircuitComplexity_le_arithCircuitComplexity {K : Type u} [CommSemiring K] {k n : ℕ}
    (g : MvPolynomial (Fin k) K) (f : MvPolynomial (Fin n) K) :
    oracleCircuitComplexity g f ≤ arithCircuitComplexity f := by
  obtain ⟨c, hc, hsize⟩ := exists_min_arithCircuit f
  rw [← hsize]
  refine (oracleCircuitComplexity_le (c.mapOp (arithToOracleHom K k)) ?_).trans (by simp)
  rw [oraclePolynomial_mapOp_arithToOracleHom, hc]

/-- Upper bound on `oracleCircuitComplexity` from an oracle `Synthesis` certificate. -/
theorem oracleCircuitComplexity_le_of_synthesis {K : Type u} [CommSemiring K] {k n cost : ℕ}
    {g : MvPolynomial (Fin k) K} {f : MvPolynomial (Fin n) K}
    {F : (Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K}
    (hF : F X = f)
    (hsyn : Synthesis (arithOracleInterpretation g) (inputs n) {F} cost) :
    oracleCircuitComplexity g f ≤ cost := by
  obtain ⟨c, hc, hsize⟩ := hsyn.exists_circuit
  exact (oracleCircuitComplexity_le c ((congrFun (hc X) 0).trans hF)).trans hsize

/-- Synthesizing a constant in an oracle circuit costs `1` gate. -/
theorem synthesis_oracle_const {K : Type u} [CommSemiring K] {k n : ℕ}
    {g : MvPolynomial (Fin k) K}
    {s : Set ((Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K)} (a : K) :
    Synthesis (arithOracleInterpretation g) s {fun _ ↦ C a} 1 :=
  Synthesis.gate (σ := arithOracleSignature K k) (.const a)
    (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)

/-- Synthesizing the sum of two available functions in an oracle circuit costs `1` gate. -/
theorem synthesis_oracle_add {K : Type u} [CommSemiring K] {k n : ℕ}
    {g : MvPolynomial (Fin k) K}
    {s : Set ((Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K)}
    {f₁ f₂ : (Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K}
    (h₁ : f₁ ∈ s) (h₂ : f₂ ∈ s) :
    Synthesis (arithOracleInterpretation g) s {fun x ↦ f₁ x + f₂ x} 1 :=
  Synthesis.gate (σ := arithOracleSignature K k) .add ![f₁, f₂]
    (fun i ↦ by fin_cases i <;> assumption)

/-- Synthesizing the product of two available functions in an oracle circuit costs `1` gate. -/
theorem synthesis_oracle_mul {K : Type u} [CommSemiring K] {k n : ℕ}
    {g : MvPolynomial (Fin k) K}
    {s : Set ((Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K)}
    {f₁ f₂ : (Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K}
    (h₁ : f₁ ∈ s) (h₂ : f₂ ∈ s) :
    Synthesis (arithOracleInterpretation g) s {fun x ↦ f₁ x * f₂ x} 1 :=
  Synthesis.gate (σ := arithOracleSignature K k) .mul ![f₁, f₂]
    (fun i ↦ by fin_cases i <;> assumption)

/-- Synthesizing an oracle evaluation of `g` on available argument functions costs `1` gate. -/
theorem synthesis_oracle_call {K : Type u} [CommSemiring K] {k n : ℕ}
    {g : MvPolynomial (Fin k) K}
    {s : Set ((Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K)}
    (args : Fin k → (Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K)
    (hargs : ∀ i, args i ∈ s) :
    Synthesis (arithOracleInterpretation g) s {fun x ↦ aeval (fun i ↦ args i x) g} 1 :=
  Synthesis.gate (σ := arithOracleSignature K k) .oracle args hargs

/-- Synthesizing a finite sum in an oracle circuit when `0` is available. -/
theorem synthesis_oracle_sum {K : Type u} [CommSemiring K] {k n : ℕ} {ι : Type*}
    {g : MvPolynomial (Fin k) K}
    {s : Set ((Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K)}
    (indices : Finset ι)
    (summand : ι → (Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K)
    (cost : ι → ℕ)
    (hzero : (fun _ ↦ (0 : MvPolynomial (Fin n) K)) ∈ s)
    (h : ∀ i ∈ indices, Synthesis (arithOracleInterpretation g) s {summand i} (cost i)) :
    Synthesis (arithOracleInterpretation g) s {fun x ↦ ∑ i ∈ indices, summand i x}
      (∑ i ∈ indices, (cost i + 1)) := by
  have := Synthesis.finset_fold (· + ·) 1
    (fun f₁ f₂ ↦ synthesis_oracle_add (Set.mem_insert f₁ {f₂})
      (Set.mem_insert_of_mem f₁ rfl))
    indices (Synthesis.of_mem hzero) h
  simpa only [Finset.sum_eq_fold, Nat.add_zero] using this

/-- Every oracle evaluation commutes with `MvPolynomial.aeval` substitution into the inputs. -/
theorem aeval_oraclePolynomial {K : Type u} [CommSemiring K] {k n m r : ℕ}
    (g : MvPolynomial (Fin k) K) (c : Circuit (arithOracleSignature K k) n m)
    (x : Fin n → MvPolynomial (Fin r) K) (j : Fin m) :
    aeval x (oraclePolynomial g c j) = c.eval (arithOracleInterpretation g) x j := by
  let h : Homomorphism (arithOracleInterpretation (n := n) g)
      (arithOracleInterpretation (n := r) g) :=
    ⟨aeval x, fun op args ↦ by
      cases op with
      | add => simp
      | mul => simp
      | const a => simp
      | oracle =>
        simp only [arithOracleInterpretation_oracle]
        change ((aeval x).comp (aeval args)) g = aeval (fun i ↦ aeval x (args i)) g
        congr 1
        exact MvPolynomial.algHom_ext fun i ↦ by simp⟩
  refine (congrFun (c.map_eval h X) j).trans ?_
  congr 1 with i : 1
  exact aeval_X x i

/-- Generic oracle substitution for straight-line programs: given a target signature `σ'` with
arithmetic operations and a circuit `cg` computing `g` under `I'`, any `g`-oracle circuit `c` can
be simulated in `σ'` with size at most `c.size * (cg.size + 1)`. -/
private theorem exists_circuit_simulate_oracle {K : Type u} [CommSemiring K]
    {σ' : Signature.{u}} {k n m : ℕ}
    {I' : Interpretation σ' (MvPolynomial (Fin n) K)}
    (hom : (arithSignature K).Hom σ')
    (hpres : hom.Preserves (arithInterpretationWith K C) I')
    {g : MvPolynomial (Fin k) K}
    (c : Circuit (arithOracleSignature K k) n m)
    (cg : Circuit σ' k 1)
    (hcg : ∀ y : Fin k → MvPolynomial (Fin n) K, cg.eval I' y 0 = aeval y g) :
    ∃ c' : Circuit σ' n m,
      (∀ j, c'.eval I' X j = oraclePolynomial g c j) ∧
      c'.size ≤ c.size * (cg.size + 1) := by
  rcases hpres with ⟨hpres⟩
  suffices hprog : ∀ {s : ℕ} (p : Program (arithOracleSignature K k) n s),
      ∃ (s' : ℕ) (p' : Program σ' n s') (wmap : Wire n s → Wire n s'),
        s' ≤ s * (cg.size + 1) ∧
        ∀ w, p'.trace I' X (wmap w) = p.trace (arithOracleInterpretation g) X w by
    obtain ⟨s', p', wmap, hsize, htrace⟩ := hprog c.program
    exact ⟨⟨p', wmap ∘ c.outputs⟩, fun j ↦ htrace (c.outputs j), hsize⟩
  intro s p
  induction p with
  | empty =>
    exact ⟨0, .empty, id, by simp, fun w ↦ by
      cases w with
      | input i => rfl
      | gate j => exact j.elim0⟩
  | @gate s q line ih =>
    obtain ⟨s', p', wmap, hs', htrace⟩ := ih
    rcases line with ⟨op, wires⟩
    cases op with
    | add =>
      let l' : Line σ' n s' :=
        ⟨hom .add, fun i ↦ wmap (wires (Fin.cast (hom.arity_eq .add) i))⟩
      refine ⟨s' + 1, p'.gate l',
        fun w ↦ match w with
          | .input i => .input i
          | .gate j => Fin.lastCases (.gate (Fin.last s'))
              (fun j' ↦ (wmap (.gate j')).castSucc) j,
        by nlinarith, fun w ↦ ?_⟩
      cases w with
      | input i => simp
      | gate j =>
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp only [Fin.lastCases_last]
          change (p'.gate l').eval I' X (Fin.last s') =
            (q.gate ⟨.add, wires⟩).eval (arithOracleInterpretation g) X (Fin.last s)
          rw [Program.eval_gate_last, Program.eval_gate_last]
          have h1 := hpres .add (fun i ↦ p'.trace I' X (wmap (wires i)))
          change I' (hom .add)
            (fun i ↦ p'.trace I' X (wmap (wires (Fin.cast (hom.arity_eq .add) i)))) = _
          rw [h1]
          simp [arithInterpretationWith, htrace, Line.eval]
          rfl
        · simp only [Fin.lastCases_castSucc]
          rw [Program.trace_gate_castSucc, htrace (.gate j')]
          exact (Program.trace_gate_castSucc q ⟨.add, wires⟩
            (arithOracleInterpretation g) X (.gate j')).symm
    | mul =>
      let l' : Line σ' n s' :=
        ⟨hom .mul, fun i ↦ wmap (wires (Fin.cast (hom.arity_eq .mul) i))⟩
      refine ⟨s' + 1, p'.gate l',
        fun w ↦ match w with
          | .input i => .input i
          | .gate j => Fin.lastCases (.gate (Fin.last s'))
              (fun j' ↦ (wmap (.gate j')).castSucc) j,
        by nlinarith, fun w ↦ ?_⟩
      cases w with
      | input i => simp
      | gate j =>
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp only [Fin.lastCases_last]
          change (p'.gate l').eval I' X (Fin.last s') =
            (q.gate ⟨.mul, wires⟩).eval (arithOracleInterpretation g) X (Fin.last s)
          rw [Program.eval_gate_last, Program.eval_gate_last]
          have h1 := hpres .mul (fun i ↦ p'.trace I' X (wmap (wires i)))
          change I' (hom .mul)
            (fun i ↦ p'.trace I' X (wmap (wires (Fin.cast (hom.arity_eq .mul) i)))) = _
          rw [h1]
          simp [arithInterpretationWith, htrace, Line.eval]
          rfl
        · simp only [Fin.lastCases_castSucc]
          rw [Program.trace_gate_castSucc, htrace (.gate j')]
          exact (Program.trace_gate_castSucc q ⟨.mul, wires⟩
            (arithOracleInterpretation g) X (.gate j')).symm
    | const a =>
      let l' : Line σ' n s' :=
        ⟨hom (.const a), fun i ↦ wmap (wires (Fin.cast (hom.arity_eq (.const a)) i))⟩
      refine ⟨s' + 1, p'.gate l',
        fun w ↦ match w with
          | .input i => .input i
          | .gate j => Fin.lastCases (.gate (Fin.last s'))
              (fun j' ↦ (wmap (.gate j')).castSucc) j,
        by nlinarith, fun w ↦ ?_⟩
      cases w with
      | input i => simp
      | gate j =>
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp only [Fin.lastCases_last]
          change (p'.gate l').eval I' X (Fin.last s') =
            (q.gate ⟨.const a, wires⟩).eval (arithOracleInterpretation g) X (Fin.last s)
          rw [Program.eval_gate_last, Program.eval_gate_last]
          have h1 := hpres (.const a) (fun i ↦ p'.trace I' X (wmap (wires i)))
          change I' (hom (.const a))
            (fun i ↦ p'.trace I' X (wmap (wires (Fin.cast (hom.arity_eq (.const a)) i)))) = _
          rw [h1]
          rfl
        · simp only [Fin.lastCases_castSucc]
          rw [Program.trace_gate_castSucc, htrace (.gate j')]
          exact (Program.trace_gate_castSucc q ⟨.const a, wires⟩
            (arithOracleInterpretation g) X (.gate j')).symm
    | oracle =>
      let feed : Fin k → Wire n s' := fun i ↦ wmap (wires i)
      let p'' : Program σ' n (s' + cg.size) := p'.append feed cg.program
      refine ⟨s' + cg.size, p'',
        fun w ↦ match w with
          | .input i => .input i
          | .gate j => Fin.lastCases (Program.appendedWire feed (cg.outputs 0))
              (fun j' ↦ (wmap (.gate j')).castAdd cg.size) j,
        by nlinarith, fun w ↦ ?_⟩
      cases w with
      | input i => simp
      | gate j =>
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp only [Fin.lastCases_last, p'']
          rw [Program.trace_append_appendedWire]
          change cg.eval I' (fun i ↦ p'.trace I' X (feed i)) 0 =
            (q.gate ⟨.oracle, wires⟩).eval (arithOracleInterpretation g) X (Fin.last s)
          rw [hcg, Program.eval_gate_last]
          simp only [feed, htrace, Line.eval, arithOracleInterpretation_oracle]
          rfl
        · simp only [Fin.lastCases_castSucc, p'']
          rw [Program.trace_append_castAdd, htrace (.gate j')]
          exact (Program.trace_gate_castSucc q ⟨.oracle, wires⟩
            (arithOracleInterpretation g) X (.gate j')).symm

/-- Replacing every `.oracle` gate of an oracle circuit `c` by a plain arithmetic circuit `cg`
computing `g` yields a plain arithmetic circuit of size at most `c.size * (cg.size + 1)`. -/
theorem exists_arithCircuit_of_oracleCircuit {K : Type u} [CommSemiring K] {k n m : ℕ}
    {g : MvPolynomial (Fin k) K}
    (c : Circuit (arithOracleSignature K k) n m)
    (cg : Circuit (arithSignature K) k 1) (hcg : cg.polynomial 0 = g) :
    ∃ c' : Circuit (arithSignature K) n m,
      (∀ j, c'.polynomial j = oraclePolynomial g c j) ∧
      c'.size ≤ c.size * (cg.size + 1) :=
  exists_circuit_simulate_oracle (Signature.Hom.id (arithSignature K))
    ⟨fun _ _ ↦ rfl⟩ c cg fun y ↦ by
      rw [← Circuit.aeval_polynomial_mvPolynomial, hcg]

/-- Expanding an oracle circuit using a circuit for `g` bounds ordinary complexity:
`L(f) ≤ L^g(f) · (L(g) + 1)`. -/
theorem arithCircuitComplexity_le_mul_oracle {K : Type u} [CommSemiring K] {k n : ℕ}
    (g : MvPolynomial (Fin k) K) (f : MvPolynomial (Fin n) K) :
    arithCircuitComplexity f ≤ oracleCircuitComplexity g f * (arithCircuitComplexity g + 1) := by
  obtain ⟨c, hc, hcs⟩ := exists_min_oracleCircuit g f
  obtain ⟨cg, hcg, hcgs⟩ := exists_min_arithCircuit g
  obtain ⟨c', hc', hle⟩ := exists_arithCircuit_of_oracleCircuit c cg hcg
  rw [← hcs, ← hcgs]
  exact (arithCircuitComplexity_le c' ((hc' 0).trans hc)).trans hle

/-- Composing an oracle circuit `c` (using oracle `g`) with an oracle circuit `cg` (computing `g`
using oracle `h`) yields an oracle circuit with oracle `h` of size at most
`c.size * (cg.size + 1)`. -/
theorem exists_oracleCircuit_comp {K : Type u} [CommSemiring K] {k r n m : ℕ}
    {g : MvPolynomial (Fin k) K} {h : MvPolynomial (Fin r) K}
    (c : Circuit (arithOracleSignature K k) n m)
    (cg : Circuit (arithOracleSignature K r) k 1) (hcg : oraclePolynomial h cg 0 = g) :
    ∃ c' : Circuit (arithOracleSignature K r) n m,
      (∀ j, oraclePolynomial h c' j = oraclePolynomial g c j) ∧
      c'.size ≤ c.size * (cg.size + 1) :=
  exists_circuit_simulate_oracle (arithToOracleHom K r)
    ⟨fun op _ ↦ by cases op <;> rfl⟩ c cg fun y ↦ by
      rw [← aeval_oraclePolynomial h cg, hcg]

/-- Transitivity bound for oracle complexity: `L^h(f) ≤ L^g(f) · (L^h(g) + 1)`. -/
theorem oracleCircuitComplexity_trans {K : Type u} [CommSemiring K] {k r n : ℕ}
    (h : MvPolynomial (Fin r) K) (g : MvPolynomial (Fin k) K) (f : MvPolynomial (Fin n) K) :
    oracleCircuitComplexity h f ≤
      oracleCircuitComplexity g f * (oracleCircuitComplexity h g + 1) := by
  obtain ⟨c, hc, hcs⟩ := exists_min_oracleCircuit g f
  obtain ⟨cg, hcg, hcgs⟩ := exists_min_oracleCircuit h g
  obtain ⟨c', hc', hle⟩ := exists_oracleCircuit_comp c cg hcg
  rw [← hcs, ← hcgs]
  exact (oracleCircuitComplexity_le c' ((hc' 0).trans hc)).trans hle

/-- If `f` is a projection of `g`, then `L^g(f) ≤ k + 1` where `k` is the number of variables
of `g`. -/
theorem oracleCircuitComplexity_le_of_isProjection {K : Type u} [CommSemiring K] {k n : ℕ}
    {f : MvPolynomial (Fin n) K} {g : MvPolynomial (Fin k) K}
    (hproj : IsProjection f g) :
    oracleCircuitComplexity g f ≤ k + 1 := by
  obtain ⟨ρ, rfl⟩ := hproj
  let argFn : Fin k → (Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K :=
    fun i x ↦ Sum.elim x (fun a ↦ C a) (ρ i)
  have harg : ∀ i, Synthesis (arithOracleInterpretation g) (inputs n) {argFn i} 1 := by
    intro i
    cases h : ρ i with
    | inl j =>
      have : argFn i = fun x ↦ x j := by funext x; simp [argFn, h]
      rw [this]
      exact (Synthesis.of_mem (I := arithOracleInterpretation g)
        (⟨j, rfl⟩ : (fun x : Fin n → MvPolynomial (Fin n) K ↦ x j) ∈ inputs n)).mono
        Set.Subset.rfl Set.Subset.rfl (Nat.zero_le 1)
    | inr a =>
      have : argFn i = fun _ ↦ C a := by funext x; simp [argFn, h]
      rw [this]
      exact synthesis_oracle_const a
  have hcall := (Synthesis.family argFn (fun _ ↦ 1) harg).trans
    (synthesis_oracle_call argFn (fun i ↦ Set.mem_union_right _ ⟨i, rfl⟩))
  refine (oracleCircuitComplexity_le_of_synthesis ?_ hcall).trans ?_
  · simp [projection, argFn]
  · simp

end OracleCircuits

/-! ### Algebraic complexity classes and `c`-reductions -/

section ComplexityClasses

variable {K : Type u} [CommSemiring K]

/-- Oracle-circuit `c`-reduction `f ≤_c g`: there is a
polynomially bounded function `t : ℕ → ℕ` such that `n ↦ L^{g_{t(n)}}(f_n)` is polynomially
bounded. -/
@[expose] def IsCReduction (f g : PolynomialFamily K) : Prop :=
  ∃ t : ℕ → ℕ, PolynomiallyBounded t ∧
    PolynomiallyBounded fun n ↦ oracleCircuitComplexity (g.poly (t n)) (f.poly n)

/-- Every polynomial family `c`-reduces to itself. -/
theorem IsCReduction.refl (f : PolynomialFamily K) : IsCReduction f f := by
  refine ⟨id, PolynomiallyBounded.id, (PolynomiallyBounded.const 1).mono_of_le fun n ↦ ?_⟩
  let c : Circuit (arithOracleSignature K (f.vars n)) (f.vars n) 1 :=
    Circuit.oneGate (σ := arithOracleSignature K (f.vars n)) .oracle (fun i ↦ i)
  refine (oracleCircuitComplexity_le c ?_).trans (by simp [c])
  change aeval (X : Fin (f.vars n) → MvPolynomial (Fin (f.vars n)) K) (f.poly n) = f.poly n
  exact aeval_X_left_apply (f.poly n)

/-- `c`-reductions are transitive. -/
theorem IsCReduction.trans {f g h : PolynomialFamily K}
    (hfg : IsCReduction f g) (hgh : IsCReduction g h) : IsCReduction f h := by
  obtain ⟨t₁, ht₁, hb₁⟩ := hfg
  obtain ⟨t₂, ht₂, hb₂⟩ := hgh
  refine ⟨fun n ↦ t₂ (t₁ n), ht₂.comp ht₁,
    (hb₁.mul ((hb₂.comp ht₁).add (PolynomiallyBounded.const 1))).mono_of_le fun n ↦ ?_⟩
  exact oracleCircuitComplexity_trans (h.poly (t₂ (t₁ n))) (g.poly (t₁ n)) (f.poly n)

/-- Every `p`-projection of a `p`-family is a `c`-reduction. -/
theorem isCReduction_of_isPProjection {f g : PolynomialFamily K}
    (hg : g.IsPFamily) (hfg : f.IsPProjection g) : IsCReduction f g := by
  obtain ⟨t, ht, hproj⟩ := hfg
  refine ⟨t, ht, ((hg.1.comp ht).add (PolynomiallyBounded.const 1)).mono_of_le fun n ↦ ?_⟩
  exact oracleCircuitComplexity_le_of_isProjection (hproj n)

/-- `VP` is closed downwards under `c`-reductions (for `p`-families). -/
theorem IsCReduction.mem_VP {f g : PolynomialFamily K}
    (hf : f.IsPFamily) (hfg : IsCReduction f g) (hg : g ∈ VP K) : f ∈ VP K := by
  obtain ⟨t, ht, hbor⟩ := hfg
  obtain ⟨_, cg, hcg_size, hcg_eq⟩ := hg
  have hcomp : ∀ n, ∃ c : Circuit (arithSignature K) (f.vars n) 1,
      c.polynomial 0 = f.poly n ∧
      c.size ≤ oracleCircuitComplexity (g.poly (t n)) (f.poly n) * ((cg (t n)).size + 1) := by
    intro n
    obtain ⟨c, hc, hcs⟩ := exists_min_oracleCircuit (g.poly (t n)) (f.poly n)
    obtain ⟨c', hc', hle⟩ := exists_arithCircuit_of_oracleCircuit c (cg (t n)) (hcg_eq (t n))
    exact ⟨c', (hc' 0).trans hc, hcs ▸ hle⟩
  choose c hc hsize using hcomp
  exact ⟨hf, c, (hbor.mul ((hcg_size.comp ht).add (PolynomiallyBounded.const 1))).mono_of_le hsize,
    hc⟩

/-- `VNP`-hardness under `c`-reductions: every family in `VNP K` is a
`c`-reduction of `f`. -/
@[expose] def IsVNPCHard (f : PolynomialFamily K) : Prop :=
  ∀ g ∈ VNP K, IsCReduction g f

/-- `VNP`-completeness under `c`-reductions: `f ∈ VNP K` and `f` is
`VNP`-hard under `c`-reductions. -/
@[expose] def IsVNPCComplete (f : PolynomialFamily K) : Prop :=
  f ∈ VNP K ∧ IsVNPCHard f

/-- If a `VNP`-complete family under `c`-reductions lies in `VP`, then `VNP ⊆ VP`. -/
theorem IsVNPCComplete.VNP_subset_VP {f : PolynomialFamily K}
    (hf : IsVNPCComplete f) (hVP : f ∈ VP K) : VNP K ⊆ VP K :=
  fun _ hg ↦ (hf.2 _ hg).mem_VP (VNP.isPFamily hg) hVP

/-- A `VNP`-complete family under `c`-reductions belongs to `VP` iff `VNP ⊆ VP`. -/
theorem IsVNPCComplete.mem_VP_iff {f : PolynomialFamily K} (hf : IsVNPCComplete f) :
    f ∈ VP K ↔ VNP K ⊆ VP K :=
  ⟨hf.VNP_subset_VP, fun h ↦ h hf.1⟩

/-- If `VP K ≠ VNP K`, then no `VNP`-complete family under `c`-reductions belongs to `VP K`. -/
theorem IsVNPCComplete.not_mem_VP_of_VP_ne_VNP {f : PolynomialFamily K}
    (hf : IsVNPCComplete f) (hne : VP K ≠ VNP K) : f ∉ VP K := by
  intro hVP
  exact hne (Set.Subset.antisymm VP_subset_VNP (hf.VNP_subset_VP hVP))

/-- The symmetric polynomial family `((f_n)_Sym)_{n ∈ ℕ}` associated to a family `f`. -/
@[expose] noncomputable def symFamily {R : Type u} [CommRing R] (f : PolynomialFamily R) :
    PolynomialFamily R where
  vars := f.vars
  poly n := symPoly (f.poly n)

/-- If `f` is a `p`-family, then `symFamily f` is also a `p`-family. -/
theorem symFamily_isPFamily {R : Type u} [CommRing R] {f : PolynomialFamily R}
    (hf : f.IsPFamily) : (symFamily f).IsPFamily :=
  ⟨hf.1, (hf.1.mul hf.2).mono_of_le fun n ↦ totalDegree_symPoly_le (f.poly n)⟩

end ComplexityClasses

end CslibFrontier.Computability.Circuit.Arithmetic
