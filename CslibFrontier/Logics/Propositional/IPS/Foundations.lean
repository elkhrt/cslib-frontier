/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.VNP
public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import CslibFrontier.Foundations.BooleanAnalysis.BooleanQuotient
public import CslibFrontier.Logics.Propositional.Algebraic.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Counting
public import CslibFrontier.Logics.Propositional.Frege
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Ideal Proof System (IPS): Foundations, Frege Simulation, and Circuit Lower Bounds

The **Ideal Proof System** (`IPS`) is an algebraic propositional proof system over a commutative
ring `R` certifying that a system of polynomial equations `F_0 = 0, ..., F_{m-1} = 0` in `n`
variables has no Boolean solution in `{0, 1}^n` modulo the Boolean axioms `X_i^2 - X_i = 0`.

An `IPS` derivation of a target polynomial `target` from `F` is an arithmetic circuit
`C(x_0, ..., x_{n-1}, y_0, ..., y_{m-1}, z_0, ..., z_{n-1})` over `R` satisfying two formal
polynomial identities:

1. `C(x, 0, 0) = 0`,
2. `C(x, F_0(x), ..., F_{m-1}(x), X_0^2 - X_0, ..., X_{n-1}^2 - X_{n-1}) = target(x)`.

An `IPS` **refutation** (`Cslib.Logic.PL.IPS.Refutation`) is a derivation of `1`. Under the dual
vanishing convention (`Cslib.Logic.PL.IPS.VanishingRefutation`), a circuit `D(x, y, z)` satisfies
`D(x, 0, 0) = 1` and `D(x, F(x), X^2 - X) = 0`; the two conventions are linearly inter-translatable
via `D = 1 - C` with four additional arithmetic gates.

This module develops four parts of the theory of `IPS` over commutative rings and fields:

1. **Core definitions, soundness, and completeness via Nullstellensatz.** Over any nontrivial
   commutative ring, every `IPS` refutation (in either convention, as well as linear `IPS` and
   Boolean-ideal-modular linear `IPS`) certifies that `F` has no Boolean solution. Over any
   commutative ring, a polynomial `target` has an `IPS` derivation from `F` if and only if
   `target ∈ Ideal.span (Set.range F) ⊔ boolIdeal (Fin n) R`, with explicit conversions in both
   directions to Nullstellensatz proofs (`Cslib.Logic.PL.NS.IsProof`). Over any field, `IPS` is
   both sound and complete for Boolean unsatisfiability.
2. **Arithmetization and simulation of Frege and Extended Frege.** Propositional formulas
   (`Cslib.Logic.PL.Proposition`) are arithmetized with linear-size arithmetic circuits together
   with linear-size Boolean-defect certificates for `t(φ)^2 - t(φ)`. Every Frege derivation and
   every Extended Frege derivation is simulated by an `IPS` derivation of linear circuit size in
   total formula size over any commutative ring.
3. **Bidirectional reductions to algebraic circuit lower bounds.** Every polynomially bounded
   family of unsatisfiable CNF formulas admits an explicit formal `IPS` certificate family in
   `Cslib.Circuits.Arithmetic.VNP`; consequently, superpolynomial `IPS` lower bounds for any such
   CNF family imply `¬ (VNP R ⊆ VP R)`. In addition, general `IPS` refutation complexity is
   characterized by formal circuit complexity of ideal certificates, and single-equation
   Boolean-modular linear `IPS` complexity is exact-equivalent to functional circuit complexity of
   `(f(x))⁻¹` on `{0, 1}^n`, extending to `y`-linear / multilinear `IPS` certificates.
4. **Obstructions, symmetry lower bounds, and the Boolean-instance barrier.** Formal homogeneous
   projections fail to descend modulo `boolIdeal` over every nontrivial ring (including `ZMod 2`),
   symmetric unsatisfiable polynomial equations require multiplier degree at least `n - d + 1`
   (tight degree `n` for subset sum), and telescoping multipliers establish a barrier against
   reducing single-equation functional lower bounds to unsatisfiable Boolean instances.

## Main definitions

* `Cslib.Logic.PL.IPS.zeroSubst`, `Cslib.Logic.PL.IPS.fullSubst`: placeholder substitutions.
* `Cslib.Logic.PL.IPS.Proof`, `Cslib.Logic.PL.IPS.Refutation`,
  `Cslib.Logic.PL.IPS.VanishingRefutation`: `IPS` derivations and refutations in both conventions.
* `Cslib.Logic.PL.IPS.LinearRefutation`, `Cslib.Logic.PL.IPS.BoolModLinearRefutation`: linear
  and Boolean-ideal-modular linear `IPS` refutations.
* `Cslib.Logic.PL.IPS.propTruthPoly`, `Cslib.Logic.PL.IPS.propUnsatPoly`,
  `Cslib.Logic.PL.IPS.ExtendedFrege.Definitions`, `Cslib.Logic.PL.IPS.ExtendedFrege.IsProof`:
  formula arithmetization and Extended Frege derivations.
* `Cslib.Logic.PL.IPS.CNFFamily`, `Cslib.Logic.PL.IPS.cnfCertificateFamily`: polynomially bounded
  CNF families and their canonical formal `IPS` certificate families in `VNP`.
* `Cslib.Logic.PL.IPS.ComputesFunctionalInverse`, `Cslib.Logic.PL.IPS.multilinearize`,
  `Cslib.Logic.PL.IPS.obstructionPoly`, `Cslib.Logic.PL.IPS.IsSymmetricPoly`,
  `Cslib.Logic.PL.IPS.IsBooleanInstance`, `Cslib.Logic.PL.IPS.booleanTelescopingMultiplier`:
  functional inverses, constructive multilinearization, homogeneous-slice obstructions, symmetric
  polynomials, and Boolean instances.

## Main results

* `Cslib.Logic.PL.IPS.Proof.eval_eq_zero`, `Cslib.Logic.PL.IPS.Refutation.not_isBoolSolution`,
  `Cslib.Logic.PL.IPS.VanishingRefutation.not_isBoolSolution`: soundness over nontrivial rings.
* `Cslib.Logic.PL.IPS.Refutation.toVanishing`,
  `Cslib.Logic.PL.IPS.VanishingRefutation.toRefutation`:
  linear-size equivalence between the `0 → 1` and `1 → 0` refutation conventions.
* `Cslib.Logic.PL.IPS.exists_proof_iff_mem_ideal`: exact ideal-membership characterization over any
  commutative ring.
* `Cslib.Logic.PL.IPS.exists_refutation_iff_not_isBoolSolution`,
  `Cslib.Logic.PL.IPS.exists_vanishingRefutation_iff_not_isBoolSolution`,
  `Cslib.Logic.PL.IPS.exists_cnf_refutation_iff_not_satisfiable`: soundness and completeness over
  fields.
* `Cslib.Logic.PL.IPS.exists_ipsProof_of_frege`,
  `Cslib.Logic.PL.IPS.exists_ipsRefutation_of_frege`,
  `Cslib.Logic.PL.IPS.ExtendedFrege.exists_ipsProof`,
  `Cslib.Logic.PL.IPS.ExtendedFrege.exists_ipsRefutation`: linear-size `IPS` simulation of Frege
  and Extended Frege proofs.
* `Cslib.Logic.PL.IPS.cnfCertificateFamily_mem_VNP`,
  `Cslib.Logic.PL.IPS.VNP_subset_VP_implies_polyBounded_ips_cnf`,
  `Cslib.Logic.PL.IPS.not_VNP_subset_VP_of_superpoly_ips_cnf`,
  `Cslib.Logic.PL.IPS.VP_ne_VNP_of_superpoly_ips_cnf`: unconditional `VNP` certificate family for
  unsatisfiable CNFs and superpolynomial `IPS` lower bounds implying `VP ≠ VNP`.
* `Cslib.Logic.PL.IPS.exists_polyBounded_ips_iff_exists_polyCircuit_cert`,
  `Cslib.Logic.PL.IPS.exists_boolModLinearRefutation_iff_exists_functionalInverse_circuit`,
  `Cslib.Logic.PL.IPS.exists_polyBounded_boolModLinearIPS_iff_exists_polyCircuit_functionalInverse`,
  `Cslib.Logic.PL.IPS.yLinear_ips_functional_lower_bound`: bidirectional formal and functional
  circuit lower bound equivalences.
* `Cslib.Logic.PL.IPS.homogeneousComponent_not_wellDefined_mod_boolIdeal`,
  `Cslib.Logic.PL.IPS.homogeneousComponent_obstructionPoly_zmod2`: failure of homogeneous
  projections to descend modulo `boolIdeal` over every nontrivial ring including `ZMod 2`.
* `Cslib.Logic.PL.IPS.symmetric_nullstellensatz_degree_lower_bound`,
  `Cslib.Logic.PL.IPS.subsetSum_functional_degree_eq_n`: symmetry-based `n - d + 1` Nullstellensatz
  and `IPS` degree lower bounds and tight degree `n` for subset sum.
* `Cslib.Logic.PL.IPS.functional_lower_bound_barrier_boolean_instances`,
  `Cslib.Logic.PL.IPS.no_functional_lower_bound_reduction_to_boolean_instance`: barrier against
  reducing single-equation functional lower bounds to unsatisfiable Boolean instances.
-/

public section

namespace Cslib.Logic.PL.IPS

open MvPolynomial Cslib.BitString Cslib.Circuits Cslib.Circuits.Arithmetic
open Cslib.Logic.PL Cslib.Logic.PL.Algebraic

/-! ## : Arithmetic Synthesis Helpers and Core IPS Definitions -/

section SynthesisHelpers

variable {R : Type*} [CommRing R] {N : ℕ}

private abbrev PolyFn (N : ℕ) (R : Type*) [CommRing R] :=
  (Fin N → MvPolynomial (Fin N) R) → MvPolynomial (Fin N) R

private theorem aeval_comp_aeval {σ τ υ : Type*} (s : τ → MvPolynomial υ R)
    (t : σ → MvPolynomial τ R) (p : MvPolynomial σ R) :
    aeval s (aeval t p) = aeval (fun i => aeval s (t i)) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, hp]

private theorem synthesis_arith_base :
    Synthesis (arithInterpretationWith R C) (inputs N)
      {(fun _ : Fin N → MvPolynomial (Fin N) R => (0 : MvPolynomial (Fin N) R)),
       (fun _ : Fin N → MvPolynomial (Fin N) R => (1 : MvPolynomial (Fin N) R)),
       (fun _ : Fin N → MvPolynomial (Fin N) R => (C (-1 : R) : MvPolynomial (Fin N) R))} 3 := by
  have h0 : Synthesis (arithInterpretationWith R C) (inputs N)
      {fun _ : Fin N → MvPolynomial (Fin N) R => (0 : MvPolynomial (Fin N) R)} 1 := by
    simpa only [map_zero] using
      Synthesis.arith_const (R := MvPolynomial (Fin N) R) (constant := C) (0 : R)
  have h1 : Synthesis (arithInterpretationWith R C) (inputs N)
      {fun _ : Fin N → MvPolynomial (Fin N) R => (1 : MvPolynomial (Fin N) R)} 1 := by
    simpa only [map_one] using
      Synthesis.arith_const (R := MvPolynomial (Fin N) R) (constant := C) (1 : R)
  have hm1 : Synthesis (arithInterpretationWith R C) (inputs N)
      {fun _ : Fin N → MvPolynomial (Fin N) R => (C (-1 : R) : MvPolynomial (Fin N) R)} 1 :=
    Synthesis.arith_const (R := MvPolynomial (Fin N) R) (constant := C) (-1 : R)
  have h01 := h0.union h1
  have h01m := h01.union hm1
  refine h01m.mono Set.Subset.rfl ?_ (by omega)
  intro f hf
  rcases hf with rfl | rfl | rfl
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr rfl

private theorem synthesis_arith_neg
    {s : Set (PolyFn N R)} {f : PolyFn N R}
    (hf : f ∈ s) (hneg1 : (fun _ => (C (-1 : R) : MvPolynomial (Fin N) R)) ∈ s) :
    Synthesis (arithInterpretationWith R C) s {fun x => -f x} 1 := by
  have hfun : (fun x => -f x) = fun x => C (-1 : R) * f x := by
    funext x
    simp
  rw [hfun]
  exact Synthesis.arith_mul hneg1 hf

private theorem synthesis_arith_sub
    {s : Set (PolyFn N R)} {f g : PolyFn N R}
    (hf : f ∈ s) (hg : g ∈ s)
    (hneg1 : (fun _ => (C (-1 : R) : MvPolynomial (Fin N) R)) ∈ s) :
    Synthesis (arithInterpretationWith R C) s {fun x => f x - g x} 2 := by
  have hfun : (fun x => f x - g x) = fun x => f x + (-g x) := by
    funext x
    rw [sub_eq_add_neg]
  rw [hfun]
  exact (synthesis_arith_neg hg hneg1).trans
    (Synthesis.arith_add (Set.mem_union_left _ hf) (Set.mem_union_right _ rfl))

private theorem synthesis_arith_one_sub
    {s : Set (PolyFn N R)} {f : PolyFn N R}
    (hf : f ∈ s)
    (h1 : (fun _ => (1 : MvPolynomial (Fin N) R)) ∈ s)
    (hneg1 : (fun _ => (C (-1 : R) : MvPolynomial (Fin N) R)) ∈ s) :
    Synthesis (arithInterpretationWith R C) s {fun x => 1 - f x} 2 :=
  synthesis_arith_sub h1 hf hneg1

private theorem synthesis_arith_prod {ι : Type*}
    {s : Set (PolyFn N R)} (indices : Finset ι)
    (factor : ι → PolyFn N R) (cost : ι → ℕ)
    (hone : (fun _ => (1 : MvPolynomial (Fin N) R)) ∈ s)
    (h : ∀ i ∈ indices, Synthesis (arithInterpretationWith R C) s {factor i} (cost i)) :
    Synthesis (arithInterpretationWith R C) s {fun x => ∏ i ∈ indices, factor i x}
      (∑ i ∈ indices, (cost i + 1)) := by
  have hfold := Synthesis.finset_fold (· * ·) 1 (fun f g =>
    Synthesis.arith_mul (Set.mem_insert f {g}) (Set.mem_insert_of_mem f rfl))
    indices (Synthesis.of_mem hone) h
  simpa only [Finset.prod_eq_fold, Nat.add_zero] using hfold

private theorem synthesis_arith_pow
    {s : Set (PolyFn N R)} {f : PolyFn N R}
    (hf : f ∈ s) (hone : (fun _ => (1 : MvPolynomial (Fin N) R)) ∈ s) (k : ℕ) :
    Synthesis (arithInterpretationWith R C) s {fun x => f x ^ k} k := by
  induction k with
  | zero =>
    simpa only [pow_zero] using Synthesis.of_mem (I := arithInterpretationWith R C) hone
  | succ k ih =>
    have hpow : (fun x => f x ^ (k + 1)) = fun x => f x ^ k * f x := by
      funext x
      rw [pow_succ]
    rw [hpow]
    exact ih.trans (Synthesis.arith_mul (Set.mem_union_right _ rfl) (Set.mem_union_left _ hf))

private theorem synthesis_mvPolynomial_from_base
    {s : Set (PolyFn N R)} (hvars : inputs N ⊆ s)
    (hzero : (fun _ => (0 : MvPolynomial (Fin N) R)) ∈ s)
    (hone : (fun _ => (1 : MvPolynomial (Fin N) R)) ∈ s)
    (p : MvPolynomial (Fin N) R) :
    Synthesis (arithInterpretationWith R C) s {fun x => aeval x p}
      (p.support.card * (2 * p.totalDegree + 3)) := by
  classical
  have hterm : ∀ m ∈ p.support,
      Synthesis (arithInterpretationWith R C) s
        {fun x => aeval x (MvPolynomial.monomial m (p.coeff m))}
        (2 * p.totalDegree + 2) := by
    intro m hm
    have hmon : (fun x : Fin N → MvPolynomial (Fin N) R =>
          aeval x (MvPolynomial.monomial m (p.coeff m))) =
        fun x : Fin N → MvPolynomial (Fin N) R => C (p.coeff m) * ∏ i ∈ m.support, x i ^ m i := by
      funext x
      rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
    rw [hmon]
    have hprod : Synthesis (arithInterpretationWith R C) s
        {fun x => ∏ i ∈ m.support, x i ^ m i} (∑ i ∈ m.support, (m i + 1)) := by
      refine synthesis_arith_prod m.support (fun i x => x i ^ m i) (fun i => m i) hone ?_
      intro i _
      exact synthesis_arith_pow (hvars ⟨i, rfl⟩) hone (m i)
    have hcost_prod : ∑ i ∈ m.support, (m i + 1) ≤ 2 * p.totalDegree := by
      have hcard : m.support.card ≤ ∑ i ∈ m.support, m i := by
        calc
          m.support.card = ∑ _i ∈ m.support, 1 := by simp
          _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i hi => by
            have hne : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
            omega
      have hdeg : (∑ i ∈ m.support, m i) ≤ p.totalDegree := MvPolynomial.le_totalDegree hm
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      omega
    have hprod' := hprod.mono Set.Subset.rfl Set.Subset.rfl hcost_prod
    have hmul := (Synthesis.arith_const (R := MvPolynomial (Fin N) R) (constant := C)
      (p.coeff m)).combine hprod'
      (Synthesis.arith_mul (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    exact hmul.mono Set.Subset.rfl Set.Subset.rfl (by omega)
  have hsum_eq : (fun x : Fin N → MvPolynomial (Fin N) R => aeval x p) =
      fun x : Fin N → MvPolynomial (Fin N) R =>
        ∑ m ∈ p.support, aeval x (MvPolynomial.monomial m (p.coeff m)) := by
    funext x
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
  rw [hsum_eq]
  have hsum := Synthesis.arith_sum (K := R) (constant := C) p.support
    (fun m x => aeval x (MvPolynomial.monomial m (p.coeff m)))
    (fun _ => 2 * p.totalDegree + 2) hzero hterm
  simpa only [Finset.sum_const, smul_eq_mul, Nat.add_assoc] using hsum

/-- Every multivariate polynomial `p : MvPolynomial (Fin N) R` is computed by an arithmetic circuit
of size at most `p.support.card * (2 * p.totalDegree + 3) + 2`. -/
theorem exists_circuit_of_mvPolynomial (p : MvPolynomial (Fin N) R) :
    ∃ c : Circuit (arithSignature R) N 1,
      c.polynomial 0 = p ∧ c.size ≤ p.support.card * (2 * p.totalDegree + 3) + 2 := by
  have hbase : Synthesis (arithInterpretationWith R C) (inputs N)
      {(fun _ : Fin N → MvPolynomial (Fin N) R => (0 : MvPolynomial (Fin N) R)),
       (fun _ : Fin N → MvPolynomial (Fin N) R => (1 : MvPolynomial (Fin N) R))} 2 := by
    have h0 : Synthesis (arithInterpretationWith R C) (inputs N)
        {fun _ : Fin N → MvPolynomial (Fin N) R => (0 : MvPolynomial (Fin N) R)} 1 := by
      simpa only [map_zero] using
        Synthesis.arith_const (R := MvPolynomial (Fin N) R) (constant := C) (0 : R)
    have h1 : Synthesis (arithInterpretationWith R C) (inputs N)
        {fun _ : Fin N → MvPolynomial (Fin N) R => (1 : MvPolynomial (Fin N) R)} 1 := by
      simpa only [map_one] using
        Synthesis.arith_const (R := MvPolynomial (Fin N) R) (constant := C) (1 : R)
    simpa only [Set.union_singleton, Set.pair_comm] using h0.union h1
  have hsyn := hbase.trans (synthesis_mvPolynomial_from_base Set.subset_union_left
    (Set.mem_union_right _ (Set.mem_insert _ _))
    (Set.mem_union_right _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))) p)
  obtain ⟨c, hc, hsz⟩ := hsyn.exists_circuit_polynomial
  refine ⟨c, ?_, by omega⟩
  rw [hc, aeval_X_left_apply]

/-- Add two single-output arithmetic circuits on the same inputs with 1 extra gate. -/
private def addCircuit {N : ℕ} (c₁ c₂ : Circuit (arithSignature R) N 1) :
    Circuit (arithSignature R) N 1 :=
  (Circuit.oneGate (σ := arithSignature R) .add id).comp (c₁.append c₂)

omit [CommRing R] in
private theorem size_addCircuit {N : ℕ} (c₁ c₂ : Circuit (arithSignature R) N 1) :
    (addCircuit c₁ c₂).size = c₁.size + c₂.size + 1 := by
  simp [addCircuit]

private theorem polynomial_addCircuit {N : ℕ} (c₁ c₂ : Circuit (arithSignature R) N 1) :
    (addCircuit c₁ c₂).polynomial 0 = c₁.polynomial 0 + c₂.polynomial 0 := by
  have h0 : (0 : Fin (1 + 1)) = Fin.castAdd 1 0 := rfl
  have h1 : (1 : Fin (1 + 1)) = Fin.natAdd 1 0 := rfl
  simp only [addCircuit, Circuit.polynomial, Circuit.eval_comp, Circuit.eval_oneGate,
    Circuit.eval_append, arithInterpretationWith, id_eq]
  rw [h0, h1, Fin.append_left, Fin.append_right]

/-- Multiply two single-output arithmetic circuits on the same inputs with 1 extra gate. -/
private def mulCircuit {N : ℕ} (c₁ c₂ : Circuit (arithSignature R) N 1) :
    Circuit (arithSignature R) N 1 :=
  (Circuit.oneGate (σ := arithSignature R) .mul id).comp (c₁.append c₂)

omit [CommRing R] in
private theorem size_mulCircuit {N : ℕ} (c₁ c₂ : Circuit (arithSignature R) N 1) :
    (mulCircuit c₁ c₂).size = c₁.size + c₂.size + 1 := by
  simp [mulCircuit]

private theorem polynomial_mulCircuit {N : ℕ} (c₁ c₂ : Circuit (arithSignature R) N 1) :
    (mulCircuit c₁ c₂).polynomial 0 = c₁.polynomial 0 * c₂.polynomial 0 := by
  have h0 : (0 : Fin (1 + 1)) = Fin.castAdd 1 0 := rfl
  have h1 : (1 : Fin (1 + 1)) = Fin.natAdd 1 0 := rfl
  simp only [mulCircuit, Circuit.polynomial, Circuit.eval_comp, Circuit.eval_oneGate,
    Circuit.eval_append, arithInterpretationWith, id_eq]
  rw [h0, h1, Fin.append_left, Fin.append_right]

/-- Sum a finite tuple of single-output arithmetic circuits on the same inputs. -/
private def sumCircuit {N : ℕ} :
    {k : ℕ} → (Fin k → Circuit (arithSignature R) N 1) → Circuit (arithSignature R) N 1
  | 0, _ => Circuit.oneGate (σ := arithSignature R) (.const (0 : R)) Fin.elim0
  | k + 1, cs => addCircuit (sumCircuit fun i => cs i.castSucc) (cs (Fin.last k))

private theorem polynomial_sumCircuit {N : ℕ} {k : ℕ}
    (cs : Fin k → Circuit (arithSignature R) N 1) :
    (sumCircuit cs).polynomial 0 = ∑ i : Fin k, (cs i).polynomial 0 := by
  induction k with
  | zero => simp [sumCircuit, Circuit.polynomial, arithInterpretationWith]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, ← ih, sumCircuit, polynomial_addCircuit]

private theorem size_sumCircuit_le {N : ℕ} {k : ℕ}
    (cs : Fin k → Circuit (arithSignature R) N 1) :
    (sumCircuit cs).size ≤ (∑ i : Fin k, (cs i).size) + k + 1 := by
  induction k with
  | zero => simp [sumCircuit]
  | succ k ih =>
    have hih := ih (fun i => cs i.castSucc)
    rw [sumCircuit, size_addCircuit, Fin.sum_univ_castSucc]
    omega

/-- Composing any single-output arithmetic circuit `c` with `1 - ·` (`1 + (-1) * ·`) adds 4
gates. -/
def complementCircuit {N : ℕ} (c : Circuit (arithSignature R) N 1) :
    Circuit (arithSignature R) N 1 :=
  let negOne : Circuit (arithSignature R) 1 1 :=
    Circuit.oneGate (σ := arithSignature R) (.const (-1 : R)) Fin.elim0
  let one : Circuit (arithSignature R) 1 1 :=
    Circuit.oneGate (σ := arithSignature R) (.const (1 : R)) Fin.elim0
  let oneSub : Circuit (arithSignature R) 1 1 :=
    addCircuit one (mulCircuit negOne (Circuit.wiring (arithSignature R) id))
  oneSub.comp c

@[simp] theorem size_complementCircuit {N : ℕ} (c : Circuit (arithSignature R) N 1) :
    (complementCircuit c).size = c.size + 4 := by
  simp [complementCircuit, size_addCircuit, size_mulCircuit]

@[simp] theorem polynomial_complementCircuit {N : ℕ} (c : Circuit (arithSignature R) N 1) :
    (complementCircuit c).polynomial 0 = 1 - c.polynomial 0 := by
  have h1 : ((addCircuit
      (Circuit.oneGate (σ := arithSignature R) (.const (1 : R)) Fin.elim0)
      (mulCircuit (Circuit.oneGate (σ := arithSignature R) (.const (-1 : R)) Fin.elim0)
        (Circuit.wiring (arithSignature R) id))).polynomial 0 : MvPolynomial (Fin 1) R) =
      1 - X 0 := by
    rw [polynomial_addCircuit, polynomial_mulCircuit]
    simp only [Circuit.polynomial, Circuit.eval_oneGate, Circuit.eval_wiring,
      arithInterpretationWith, Function.comp_apply, id_eq, map_one, map_neg]
    ring
  rw [complementCircuit, Circuit.polynomial, Circuit.eval_comp,
    ← Circuit.aeval_polynomial_mvPolynomial, h1, map_sub, map_one, aeval_X]
  rfl

end SynthesisHelpers

section CoreDefs

variable {n m : ℕ}

/-- Input index for the `i`-th main variable `x_i` in an `IPS` circuit over `n + m + n` inputs. -/
@[expose] def varIdx (i : Fin n) : Fin (n + m + n) :=
  Fin.castAdd n (Fin.castAdd m i)

/-- Input index for the `j`-th equation placeholder `y_j` in an `IPS` circuit. -/
@[expose] def eqIdx (j : Fin m) : Fin (n + m + n) :=
  Fin.castAdd n (Fin.natAdd n j)

/-- Input index for the `i`-th Boolean-axiom placeholder `z_i` in an `IPS` circuit. -/
@[expose] def boolIdx (i : Fin n) : Fin (n + m + n) :=
  Fin.natAdd (n + m) i

/-- Zero-placeholder substitution `(x, y, z) ↦ (X, 0, 0)`. -/
@[expose] noncomputable def zeroSubst (n m : ℕ) (R : Type*) [CommSemiring R] :
    Fin (n + m + n) → MvPolynomial (Fin n) R :=
  Fin.append (Fin.append (X : Fin n → MvPolynomial (Fin n) R) (fun _ : Fin m => 0))
    (fun _ : Fin n => 0)

/-- Full substitution `(x, y, z) ↦ (X, F, X^2 - X)` substituting the system equations `F` and the
Boolean axioms `X_i^2 - X_i`. -/
@[expose] noncomputable def fullSubst {R : Type*} [CommRing R]
    (F : Fin m → MvPolynomial (Fin n) R) : Fin (n + m + n) → MvPolynomial (Fin n) R :=
  Fin.append (Fin.append (X : Fin n → MvPolynomial (Fin n) R) F) (boolAxiom (R := R))

@[simp] theorem zeroSubst_varIdx {R : Type*} [CommSemiring R] (i : Fin n) :
    zeroSubst n m R (varIdx i) = X i := by
  simp [zeroSubst, varIdx]

@[simp] theorem zeroSubst_eqIdx {R : Type*} [CommSemiring R] (j : Fin m) :
    zeroSubst n m R (eqIdx j) = 0 := by
  simp [zeroSubst, eqIdx]

@[simp] theorem zeroSubst_boolIdx {R : Type*} [CommSemiring R] (i : Fin n) :
    zeroSubst n m R (boolIdx i) = 0 := by
  simp [zeroSubst, boolIdx]

@[simp] theorem fullSubst_varIdx {R : Type*} [CommRing R]
    (F : Fin m → MvPolynomial (Fin n) R) (i : Fin n) :
    fullSubst F (varIdx i) = X i := by
  simp [fullSubst, varIdx]

@[simp] theorem fullSubst_eqIdx {R : Type*} [CommRing R]
    (F : Fin m → MvPolynomial (Fin n) R) (j : Fin m) :
    fullSubst F (eqIdx j) = F j := by
  simp [fullSubst, eqIdx]

@[simp] theorem fullSubst_boolIdx {R : Type*} [CommRing R]
    (F : Fin m → MvPolynomial (Fin n) R) (i : Fin n) :
    fullSubst F (boolIdx i) = boolAxiom i := by
  simp [fullSubst, boolIdx]

/-- An **Ideal Proof System (`IPS`) derivation** of `target` from the system
`F : Fin m → MvPolynomial (Fin n) R` modulo the Boolean axioms `X_i^2 - X_i`: an arithmetic circuit
`C(x, y, z)` satisfying `C(x, 0, 0) = 0` and `C(x, F(x), X^2 - X) = target(x)`. -/
structure Proof {R : Type*} [CommRing R] (F : Fin m → MvPolynomial (Fin n) R)
    (target : MvPolynomial (Fin n) R) where
  /-- The arithmetic circuit witnessing the derivation. -/
  circuit : Circuit (arithSignature R) (n + m + n) 1
  /-- Substituting `0` for all equation and Boolean-axiom placeholders gives `0`. -/
  zero_subst : aeval (zeroSubst n m R) (circuit.polynomial 0) = 0
  /-- Substituting `F` and `X_i^2 - X_i` for the placeholders gives `target`. -/
  full_subst : aeval (fullSubst F) (circuit.polynomial 0) = target

/-- The gate size of an `IPS` derivation. -/
@[expose] def Proof.size {R : Type*} [CommRing R] {F : Fin m → MvPolynomial (Fin n) R}
    {target : MvPolynomial (Fin n) R} (prf : Proof F target) : ℕ :=
  prf.circuit.size

/-- An **`IPS` refutation** of `F`: a derivation of `1` (`C(x, 0, 0) = 0` and
`C(x, F(x), X^2 - X) = 1`). -/
abbrev Refutation {R : Type*} [CommRing R] (F : Fin m → MvPolynomial (Fin n) R) : Type _ :=
  Proof F 1

/-- An **`IPS` vanishing refutation** of `F` in the complementary convention: an arithmetic circuit
`D(x, y, z)` satisfying `D(x, 0, 0) = 1` and `D(x, F(x), X^2 - X) = 0`. -/
structure VanishingRefutation {R : Type*} [CommRing R]
    (F : Fin m → MvPolynomial (Fin n) R) where
  /-- The arithmetic circuit witnessing the vanishing refutation. -/
  circuit : Circuit (arithSignature R) (n + m + n) 1
  /-- Substituting `0` for all placeholders yields `1`. -/
  zero_subst : aeval (zeroSubst n m R) (circuit.polynomial 0) = 1
  /-- Substituting `F` and `X_i^2 - X_i` yields `0`. -/
  full_subst : aeval (fullSubst F) (circuit.polynomial 0) = 0

/-- The gate size of an `IPS` vanishing refutation. -/
@[expose] def VanishingRefutation.size {R : Type*} [CommRing R]
    {F : Fin m → MvPolynomial (Fin n) R} (prf : VanishingRefutation F) : ℕ :=
  prf.circuit.size

/-- Convert an `IPS.Refutation` (`C(x,0,0) = 0`, `C(x,F,X^2-X) = 1`) into a
`VanishingRefutation` (`D(x,0,0) = 1`, `D(x,F,X^2-X) = 0`) via `D = 1 - C`, adding 4 gates. -/
def Refutation.toVanishing {R : Type*} [CommRing R] {F : Fin m → MvPolynomial (Fin n) R}
    (prf : Refutation F) : VanishingRefutation F where
  circuit := complementCircuit prf.circuit
  zero_subst := by
    rw [polynomial_complementCircuit, map_sub, map_one, prf.zero_subst, sub_zero]
  full_subst := by
    rw [polynomial_complementCircuit, map_sub, map_one, prf.full_subst, sub_self]

@[simp] theorem Refutation.size_toVanishing {R : Type*} [CommRing R]
    {F : Fin m → MvPolynomial (Fin n) R} (prf : Refutation F) :
    prf.toVanishing.size = prf.size + 4 :=
  size_complementCircuit prf.circuit

/-- Convert a `VanishingRefutation` (`D(x,0,0) = 1`, `D(x,F,X^2-X) = 0`) into an
`IPS.Refutation` (`C(x,0,0) = 0`, `C(x,F,X^2-X) = 1`) via `C = 1 - D`, adding 4 gates. -/
def VanishingRefutation.toRefutation {R : Type*} [CommRing R]
    {F : Fin m → MvPolynomial (Fin n) R} (prf : VanishingRefutation F) : Refutation F where
  circuit := complementCircuit prf.circuit
  zero_subst := by
    rw [polynomial_complementCircuit, map_sub, map_one, prf.zero_subst, sub_self]
  full_subst := by
    rw [polynomial_complementCircuit, map_sub, map_one, prf.full_subst, sub_zero]

@[simp] theorem VanishingRefutation.size_toRefutation {R : Type*} [CommRing R]
    {F : Fin m → MvPolynomial (Fin n) R} (prf : VanishingRefutation F) :
    prf.toRefutation.size = prf.size + 4 :=
  size_complementCircuit prf.circuit

/-- A **linear `IPS` refutation** (`IPS_LIN`): arithmetic circuit multipliers `g_j` and `h_i`
satisfying the formal identity `∑ j, F j * g_j + ∑ i, boolAxiom i * h_i = 1`. -/
structure LinearRefutation {R : Type*} [CommRing R] (F : Fin m → MvPolynomial (Fin n) R) where
  /-- Circuit multipliers for the system equations. -/
  g : Fin m → Circuit (arithSignature R) n 1
  /-- Circuit multipliers for the Boolean axioms. -/
  h : Fin n → Circuit (arithSignature R) n 1
  /-- The Nullstellensatz identity realized by the circuit polynomials. -/
  identity :
    (∑ j : Fin m, F j * (g j).polynomial 0) +
      (∑ i : Fin n, boolAxiom i * (h i).polynomial 0) = 1

/-- Total gate size of a linear `IPS` refutation. -/
@[expose] def LinearRefutation.size {R : Type*} [CommRing R] {F : Fin m → MvPolynomial (Fin n) R}
    (prf : LinearRefutation F) : ℕ :=
  (∑ j : Fin m, (prf.g j).size) + ∑ i : Fin n, (prf.h i).size

/-- A **Boolean-ideal-modular linear `IPS` refutation** (`IPS_LIN'`): arithmetic circuit multipliers
`g_j` for the input equations satisfying `(∑ j, (g j).polynomial 0 * F j) - 1 ∈ boolIdeal`. -/
structure BoolModLinearRefutation {R : Type*} [CommRing R]
    (F : Fin m → MvPolynomial (Fin n) R) where
  /-- Circuit multipliers for the system equations. -/
  g : Fin m → Circuit (arithSignature R) n 1
  /-- Congruence of `∑ j, g_j * F_j` to `1` modulo the Boolean ideal. -/
  mod_boolIdeal : (∑ j : Fin m, (g j).polynomial 0 * F j) - 1 ∈ boolIdeal (Fin n) R

/-- Total gate size of a Boolean-ideal-modular linear `IPS` refutation. -/
@[expose] def BoolModLinearRefutation.size {R : Type*} [CommRing R]
    {F : Fin m → MvPolynomial (Fin n) R} (prf : BoolModLinearRefutation F) : ℕ :=
  ∑ j : Fin m, (prf.g j).size

/-- Every `LinearRefutation` induces a `BoolModLinearRefutation`. -/
def LinearRefutation.toBoolMod {R : Type*} [CommRing R] {F : Fin m → MvPolynomial (Fin n) R}
    (prf : LinearRefutation F) : BoolModLinearRefutation F where
  g := prf.g
  mod_boolIdeal := by
    have hcomm : (∑ j : Fin m, (prf.g j).polynomial 0 * F j) =
        ∑ j : Fin m, F j * (prf.g j).polynomial 0 :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hsub : (∑ j : Fin m, (prf.g j).polynomial 0 * F j) - 1 =
        -∑ i : Fin n, boolAxiom i * (prf.h i).polynomial 0 := by
      rw [hcomm, ← prf.identity]
      ring
    rw [hsub]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ => ?_)
    exact Ideal.mul_mem_right _ _ (X_sq_sub_X_mem_boolIdeal (Fin n) R i)

/-- Combine families of multiplier circuits `cg` and `ch` into a single `IPS.Proof` circuit
computing `∑ j, y_j * cg_j(x) + ∑ i, z_i * ch_i(x)`. -/
private def linearCombinationCircuit {R : Type*} [CommRing R]
    (cg : Fin m → Circuit (arithSignature R) n 1)
    (ch : Fin n → Circuit (arithSignature R) n 1) :
    Circuit (arithSignature R) (n + m + n) 1 :=
  let termY : Fin m → Circuit (arithSignature R) (n + m + n) 1 := fun j =>
    mulCircuit (Circuit.wiring (arithSignature R) (fun _ => eqIdx j)) ((cg j).mapInputs varIdx)
  let termZ : Fin n → Circuit (arithSignature R) (n + m + n) 1 := fun i =>
    mulCircuit (Circuit.wiring (arithSignature R) (fun _ => boolIdx i)) ((ch i).mapInputs varIdx)
  addCircuit (sumCircuit termY) (sumCircuit termZ)

private theorem polynomial_linearCombinationCircuit {R : Type*} [CommRing R]
    (cg : Fin m → Circuit (arithSignature R) n 1)
    (ch : Fin n → Circuit (arithSignature R) n 1) :
    (linearCombinationCircuit cg ch).polynomial 0 =
      (∑ j : Fin m, X (eqIdx j) * MvPolynomial.rename varIdx ((cg j).polynomial 0)) +
        ∑ i : Fin n, X (boolIdx i) * MvPolynomial.rename varIdx ((ch i).polynomial 0) := by
  simp only [linearCombinationCircuit, polynomial_addCircuit, polynomial_sumCircuit,
    polynomial_mulCircuit]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Circuit.rename_polynomial]
    simp only [Circuit.polynomial, Circuit.eval_wiring, Circuit.eval_mapInputs,
      Function.comp_apply]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Circuit.rename_polynomial]
    simp only [Circuit.polynomial, Circuit.eval_wiring, Circuit.eval_mapInputs,
      Function.comp_apply]

private theorem size_linearCombinationCircuit_le {R : Type*} [CommRing R]
    (cg : Fin m → Circuit (arithSignature R) n 1)
    (ch : Fin n → Circuit (arithSignature R) n 1) :
    (linearCombinationCircuit cg ch).size ≤
      (∑ j : Fin m, (cg j).size) + (∑ i : Fin n, (ch i).size) + 2 * (m + n) + 3 := by
  let termY : Fin m → Circuit (arithSignature R) (n + m + n) 1 := fun j =>
    mulCircuit (Circuit.wiring (arithSignature R) (fun _ => eqIdx j)) ((cg j).mapInputs varIdx)
  let termZ : Fin n → Circuit (arithSignature R) (n + m + n) 1 := fun i =>
    mulCircuit (Circuit.wiring (arithSignature R) (fun _ => boolIdx i)) ((ch i).mapInputs varIdx)
  have hY := size_sumCircuit_le termY
  have hZ := size_sumCircuit_le termZ
  have hYsum : ∑ j : Fin m, (termY j).size = (∑ j : Fin m, (cg j).size) + m := by
    simp only [termY, size_mulCircuit, Circuit.size_wiring, Circuit.mapInputs_size, zero_add,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  have hZsum : ∑ i : Fin n, (termZ i).size = (∑ i : Fin n, (ch i).size) + n := by
    simp only [termZ, size_mulCircuit, Circuit.size_wiring, Circuit.mapInputs_size, zero_add,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  change (addCircuit (sumCircuit termY) (sumCircuit termZ)).size ≤ _
  rw [size_addCircuit]
  omega

/-- Build an `IPS.Proof` directly from multiplier circuits `cg` and `ch`. -/
def Proof.of_circuits {R : Type*} [CommRing R] {F : Fin m → MvPolynomial (Fin n) R}
    {target : MvPolynomial (Fin n) R}
    (cg : Fin m → Circuit (arithSignature R) n 1)
    (ch : Fin n → Circuit (arithSignature R) n 1)
    (hid : (∑ j : Fin m, F j * (cg j).polynomial 0) +
      (∑ i : Fin n, boolAxiom i * (ch i).polynomial 0) = target) : Proof F target where
  circuit := linearCombinationCircuit cg ch
  zero_subst := by
    rw [polynomial_linearCombinationCircuit, map_add, map_sum, map_sum]
    simp only [map_mul, aeval_X, zeroSubst_eqIdx, zeroSubst_boolIdx, zero_mul,
      Finset.sum_const_zero, add_zero]
  full_subst := by
    have hrename : ∀ p : MvPolynomial (Fin n) R,
        aeval (fullSubst F) (MvPolynomial.rename varIdx p) = p := by
      intro p
      rw [aeval_rename]
      have hcomp : fullSubst F ∘ varIdx = (X : Fin n → MvPolynomial (Fin n) R) := by
        funext i
        exact fullSubst_varIdx F i
      rw [hcomp, aeval_X_left_apply]
    rw [polynomial_linearCombinationCircuit, map_add, map_sum, map_sum]
    simp only [map_mul, aeval_X, fullSubst_eqIdx, fullSubst_boolIdx, hrename]
    exact hid

/-- Every `LinearRefutation` converts directly to an `IPS.Refutation` of size at most
`prf.size + 2 * (m + n) + 3`. -/
theorem LinearRefutation.exists_refutation {R : Type*} [CommRing R]
    {F : Fin m → MvPolynomial (Fin n) R} (prf : LinearRefutation F) :
    ∃ ref : Refutation F, ref.size ≤ prf.size + 2 * (m + n) + 3 :=
  ⟨Proof.of_circuits prf.g prf.h prf.identity, size_linearCombinationCircuit_le prf.g prf.h⟩

/-! ### Soundness -/

private theorem eval_aeval_eq {σ τ R : Type*} [CommRing R] (s : σ → MvPolynomial τ R)
    (a : τ → R) (p : MvPolynomial σ R) :
    MvPolynomial.eval a (aeval s p) = MvPolynomial.eval (fun v => MvPolynomial.eval a (s v)) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp => simp only [map_mul, aeval_X, eval_X, hp]

/-- **Semantic soundness of `IPS` derivations**: if `prf : Proof F target`, then at every Boolean
assignment `x : Fin n → Bool` where all `F j` vanish, `target` also vanishes. -/
theorem Proof.eval_eq_zero {R : Type*} [CommRing R] {F : Fin m → MvPolynomial (Fin n) R}
    {target : MvPolynomial (Fin n) R} (prf : Proof F target) {x : Fin n → Bool}
    (hx : ∀ j : Fin m, MvPolynomial.eval (bitPoint x) (F j) = 0) :
    MvPolynomial.eval (bitPoint x) target = 0 := by
  have hfull := congrArg (MvPolynomial.eval (bitPoint x)) prf.full_subst
  have hzero := congrArg (MvPolynomial.eval (bitPoint x)) prf.zero_subst
  rw [eval_aeval_eq] at hfull hzero
  rw [map_zero] at hzero
  have hfun : (fun v : Fin (n + m + n) => MvPolynomial.eval (bitPoint x) (fullSubst F v)) =
      fun v => MvPolynomial.eval (bitPoint x) (zeroSubst n m R v) := by
    funext v
    induction v using Fin.addCases with
    | left v' =>
      induction v' using Fin.addCases with
      | left i => simp [fullSubst, zeroSubst]
      | right j => simp [fullSubst, zeroSubst, hx j]
    | right i => simp [fullSubst, zeroSubst]
  rw [← hfull, hfun, hzero]

/-- **Soundness of `IPS` refutations**: over any nontrivial commutative ring, a refutable system
has no Boolean solution. -/
theorem Refutation.not_isBoolSolution {R : Type*} [CommRing R] [Nontrivial R]
    {F : Fin m → MvPolynomial (Fin n) R} (prf : Refutation F) (x : Fin n → Bool) :
    ¬ IsBoolSolution (List.ofFn F) x := by
  intro hx
  have h1 := prf.eval_eq_zero fun j => hx (F j) (List.mem_ofFn.mpr ⟨j, rfl⟩)
  simp only [map_one, one_ne_zero] at h1

/-- **Soundness of `IPS` vanishing refutations** (`C(x, 0, 0) = 1`, `C(x, F, X^2 - X) = 0`): over
any nontrivial commutative ring, a system admitting a vanishing refutation has no Boolean
solution. -/
theorem VanishingRefutation.not_isBoolSolution {R : Type*} [CommRing R] [Nontrivial R]
    {F : Fin m → MvPolynomial (Fin n) R} (prf : VanishingRefutation F) (x : Fin n → Bool) :
    ¬ IsBoolSolution (List.ofFn F) x :=
  prf.toRefutation.not_isBoolSolution x

/-- **Soundness of Boolean-ideal-modular linear `IPS`**: over any nontrivial commutative ring, a
system with a `BoolModLinearRefutation` has no Boolean solution. -/
theorem BoolModLinearRefutation.not_isBoolSolution {R : Type*} [CommRing R] [Nontrivial R]
    {F : Fin m → MvPolynomial (Fin n) R} (prf : BoolModLinearRefutation F) (x : Fin n → Bool) :
    ¬ IsBoolSolution (List.ofFn F) x := by
  intro hx
  have hz := mem_boolIdeal_iff_forall_eval_bitPoint.1 prf.mod_boolIdeal x
  have hF : ∀ j : Fin m, MvPolynomial.eval (bitPoint x) (F j) = 0 :=
    fun j => hx (F j) (List.mem_ofFn.mpr ⟨j, rfl⟩)
  simp [map_sub, map_sum, map_mul, hF] at hz

/-- **Soundness of `IPS` for CNF formulas**: an `IPS` refutation of the clause polynomials of a CNF
certifies that the CNF is unsatisfiable. -/
theorem Refutation.not_satisfiable_cnf {R : Type*} [CommRing R] [Nontrivial R]
    {φ : CNF (Fin n)} (prf : Refutation (fun j : Fin φ.length => (φ.get j).toBoolPoly R)) :
    ¬ φ.Satisfiable := by
  rintro ⟨x, hx⟩
  refine prf.not_isBoolSolution x ?_
  have hlist : List.ofFn (fun j : Fin φ.length => (φ.get j).toBoolPoly R) = φ.toBoolPolys R := by
    apply List.ext_getElem
    · simp [CNF.toBoolPolys]
    · intro i hi₁ hi₂
      simp [CNF.toBoolPolys]
  rw [hlist]
  exact (φ.isBoolSolution_toBoolPolys_iff x).2 hx

/-! ### Non-Vacuity Witnesses -/

/-- The unsatisfiable 1-variable CNF `{{x_0}, {¬x_0}}`. -/
@[expose] def unitContradictionCNF : CNF (Fin 1) :=
  [[(0, true)], [(0, false)]]

/-- Positive non-vacuity witness: explicit 1-gate `IPS.Refutation` (`y_0 + y_1`) of the
unsatisfiable CNF `{{x_0}, {¬x_0}}` over any commutative ring `R`. -/
noncomputable def unitContradictionRefutation (R : Type*) [CommRing R] :
    Refutation (fun j : Fin unitContradictionCNF.length =>
      (unitContradictionCNF.get j).toBoolPoly R) where
  circuit :=
    Circuit.oneGate (σ := arithSignature R) .add
      ![eqIdx (n := 1) (m := unitContradictionCNF.length) ⟨0, by decide⟩,
        eqIdx (n := 1) (m := unitContradictionCNF.length) ⟨1, by decide⟩]
  zero_subst := by
    have hpoly :
        (Circuit.oneGate (σ := arithSignature R) .add
          ![eqIdx (n := 1) (m := unitContradictionCNF.length) ⟨0, by decide⟩,
            eqIdx (n := 1) (m := unitContradictionCNF.length) ⟨1, by decide⟩]).polynomial 0 =
        X (eqIdx (n := 1) (m := unitContradictionCNF.length) ⟨0, by decide⟩) +
          X (eqIdx (n := 1) (m := unitContradictionCNF.length) ⟨1, by decide⟩) := rfl
    rw [hpoly, map_add, aeval_X, aeval_X, zeroSubst_eqIdx, zeroSubst_eqIdx, add_zero]
  full_subst := by
    have hpoly :
        (Circuit.oneGate (σ := arithSignature R) .add
          ![eqIdx (n := 1) (m := unitContradictionCNF.length) ⟨0, by decide⟩,
            eqIdx (n := 1) (m := unitContradictionCNF.length) ⟨1, by decide⟩]).polynomial 0 =
        X (eqIdx (n := 1) (m := unitContradictionCNF.length) ⟨0, by decide⟩) +
          X (eqIdx (n := 1) (m := unitContradictionCNF.length) ⟨1, by decide⟩) := rfl
    rw [hpoly, map_add, aeval_X, aeval_X, fullSubst_eqIdx, fullSubst_eqIdx]
    simp [unitContradictionCNF, Literal.truthPoly]

/-- Positive non-vacuity witness in the vanishing (`C(x, 0, 0) = 1`) convention for
`{{x_0}, {¬x_0}}`, of size `5`. -/
noncomputable def unitContradictionVanishingRefutation (R : Type*) [CommRing R] :
    VanishingRefutation (fun j : Fin unitContradictionCNF.length =>
      (unitContradictionCNF.get j).toBoolPoly R) :=
  (unitContradictionRefutation R).toVanishing

/-- Negative non-vacuity witness: the satisfiable unit CNF `{{x_0}}` admits no `IPS` refutation
over any nontrivial commutative ring `R`. -/
theorem unitSatisfiableCNF_isEmpty_refutation (R : Type*) [CommRing R] [Nontrivial R] :
    IsEmpty (Refutation (fun j : Fin ([[(0, true)]] : CNF (Fin 1)).length =>
      (([[(0, true)]] : CNF (Fin 1)).get j).toBoolPoly R)) := by
  refine ⟨fun prf => prf.not_satisfiable_cnf ⟨fun _ => true, ?_⟩⟩
  decide

end CoreDefs

/-! ## : Nullstellensatz Equivalence and Completeness over Fields -/

section Completeness

variable {n m : ℕ}

/-- Every polynomial `P(x, y, z)` vanishing at `(x, 0, 0)` evaluates at `(x, F(x), X^2 - X)` into
the ideal `Ideal.span (Set.range F) ⊔ boolIdeal (Fin n) R`. -/
theorem aeval_fullSubst_mem_ideal_of_zeroSubst_eq_zero {R : Type*} [CommRing R]
    (F : Fin m → MvPolynomial (Fin n) R) (P : MvPolynomial (Fin (n + m + n)) R)
    (h0 : aeval (zeroSubst n m R) P = 0) :
    aeval (fullSubst F) P ∈ Ideal.span (Set.range F) ⊔ boolIdeal (Fin n) R := by
  classical
  let I : Ideal (MvPolynomial (Fin n) R) := Ideal.span (Set.range F) ⊔ boolIdeal (Fin n) R
  have hdiff : ∀ Q : MvPolynomial (Fin (n + m + n)) R,
      aeval (fullSubst F) Q - aeval (zeroSubst n m R) Q ∈ I := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C r =>
      simp only [aeval_C, sub_self]
      exact Ideal.zero_mem I
    | add p q hp hq =>
      have hsplit : aeval (fullSubst F) (p + q) - aeval (zeroSubst n m R) (p + q) =
          (aeval (fullSubst F) p - aeval (zeroSubst n m R) p) +
            (aeval (fullSubst F) q - aeval (zeroSubst n m R) q) := by
        simp only [map_add]
        ring
      rw [hsplit]
      exact Ideal.add_mem I hp hq
    | mul_X p v hp =>
      have hstep : aeval (fullSubst F) (p * X v) - aeval (zeroSubst n m R) (p * X v) =
          (aeval (fullSubst F) p - aeval (zeroSubst n m R) p) * fullSubst F v +
            aeval (zeroSubst n m R) p * (fullSubst F v - zeroSubst n m R v) := by
        simp only [map_mul, aeval_X]
        ring
      rw [hstep]
      refine Ideal.add_mem I (Ideal.mul_mem_right _ I hp) (Ideal.mul_mem_left I _ ?_)
      induction v using Fin.addCases with
      | left v' =>
        induction v' using Fin.addCases with
        | left i =>
          simp only [fullSubst, zeroSubst, Fin.append_left, sub_self]
          exact Ideal.zero_mem I
        | right j =>
          simp only [fullSubst, zeroSubst, Fin.append_left, Fin.append_right, sub_zero]
          exact Ideal.mem_sup_left (Ideal.subset_span ⟨j, rfl⟩)
      | right i =>
        simp only [fullSubst, zeroSubst, Fin.append_right, sub_zero]
        exact Ideal.mem_sup_right (X_sq_sub_X_mem_boolIdeal (Fin n) R i)
  simpa only [h0, sub_zero] using hdiff P

/-- Every `IPS` derivation of `target` from `F` over any commutative ring `R` witnesses ideal
membership `target ∈ Ideal.span (Set.range F) ⊔ boolIdeal (Fin n) R`. -/
theorem Proof.mem_ideal {R : Type*} [CommRing R] {F : Fin m → MvPolynomial (Fin n) R}
    {target : MvPolynomial (Fin n) R} (prf : Proof F target) :
    target ∈ Ideal.span (Set.range F) ⊔ boolIdeal (Fin n) R := by
  rw [← prf.full_subst]
  exact aeval_fullSubst_mem_ideal_of_zeroSubst_eq_zero F (prf.circuit.polynomial 0) prf.zero_subst

/-- Construct an `IPS.Proof` from explicit Nullstellensatz multipliers `g : Fin m → ...` and
`h : Fin n → ...`, with an explicit circuit size bound. -/
theorem Proof.of_linearCombination {R : Type*} [CommRing R]
    {F : Fin m → MvPolynomial (Fin n) R} {target : MvPolynomial (Fin n) R}
    (g : Fin m → MvPolynomial (Fin n) R) (h : Fin n → MvPolynomial (Fin n) R)
    (hid : (∑ j : Fin m, F j * g j) + (∑ i : Fin n, boolAxiom i * h i) = target) :
    ∃ prf : Proof F target,
      prf.size ≤ (∑ j : Fin m, ((g j).support.card * (2 * (g j).totalDegree + 3) + 2)) +
        (∑ i : Fin n, ((h i).support.card * (2 * (h i).totalDegree + 3) + 2)) +
        2 * (m + n) + 3 := by
  choose cg hcg hcg_sz using fun j => exists_circuit_of_mvPolynomial (g j)
  choose ch hch hch_sz using fun i => exists_circuit_of_mvPolynomial (h i)
  have hid' : (∑ j : Fin m, F j * (cg j).polynomial 0) +
      (∑ i : Fin n, boolAxiom i * (ch i).polynomial 0) = target := by
    simpa only [hcg, hch] using hid
  refine ⟨Proof.of_circuits cg ch hid', ?_⟩
  have hbase := size_linearCombinationCircuit_le cg ch
  have hcg_le : ∑ j : Fin m, (cg j).size ≤
      ∑ j : Fin m, ((g j).support.card * (2 * (g j).totalDegree + 3) + 2) :=
    Finset.sum_le_sum fun j _ => hcg_sz j
  have hch_le : ∑ i : Fin n, (ch i).size ≤
      ∑ i : Fin n, ((h i).support.card * (2 * (h i).totalDegree + 3) + 2) :=
    Finset.sum_le_sum fun i _ => hch_sz i
  change (linearCombinationCircuit cg ch).size ≤ _
  omega

/-- Any `Cslib.Logic.PL.NS.IsProof` of `target` from `List.ofFn F ++ boolAxioms (Fin n) R` yields
an `IPS.Proof F target`. -/
theorem Proof.of_ns {R : Type*} [CommRing R] {F : Fin m → MvPolynomial (Fin n) R}
    {target : MvPolynomial (Fin n) R}
    {P : Fin (List.ofFn F ++ boolAxioms (Fin n) R).length → MvPolynomial (Fin n) R}
    (hP : NS.IsProof (List.ofFn F ++ boolAxioms (Fin n) R) P target) :
    Nonempty (Proof F target) := by
  classical
  have hmem : target ∈ Ideal.span (Set.range F) ⊔ boolIdeal (Fin n) R := by
    have hspan : Ideal.span {p | p ∈ List.ofFn F ++ boolAxioms (Fin n) R} =
        Ideal.span (Set.range F) ⊔ boolIdeal (Fin n) R := by
      have hset : {p | p ∈ List.ofFn F ++ boolAxioms (Fin n) R} =
          Set.range F ∪ {p | p ∈ boolAxioms (Fin n) R} := by
        ext p
        simp [List.mem_ofFn]
      rw [hset, Ideal.span_union, span_boolAxioms_eq_boolIdeal]
    rw [← hspan, ← hP]
    exact Submodule.sum_mem _ fun i _ =>
      Ideal.mul_mem_right _ _ (Ideal.subset_span (List.get_mem _ i))
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hmem
  rw [Ideal.mem_span_range_iff_exists_fun] at ha
  obtain ⟨g, hg⟩ := ha
  have hbool_range :
      boolIdeal (Fin n) R = Ideal.span (Set.range (boolAxiom (σ := Fin n) (R := R))) := rfl
  rw [hbool_range, Ideal.mem_span_range_iff_exists_fun] at hb
  obtain ⟨h, hh⟩ := hb
  have hid : (∑ j : Fin m, F j * g j) + (∑ i : Fin n, boolAxiom i * h i) = target := by
    rw [← hab, ← hg, ← hh]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
  obtain ⟨prf, -⟩ := Proof.of_linearCombination g h hid
  exact ⟨prf⟩

/-- Every `IPS.Proof F target` yields a `Cslib.Logic.PL.NS.IsProof` of `target` from
`List.ofFn F ++ boolAxioms (Fin n) R` over any commutative ring `R`. -/
theorem Proof.exists_ns {R : Type*} [CommRing R] {F : Fin m → MvPolynomial (Fin n) R}
    {target : MvPolynomial (Fin n) R} (prf : Proof F target) :
    ∃ P, NS.IsProof (List.ofFn F ++ boolAxioms (Fin n) R) P target := by
  classical
  have hmem := prf.mem_ideal
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hmem
  rw [Ideal.mem_span_range_iff_exists_fun] at ha
  obtain ⟨g, hg⟩ := ha
  have hbool_range :
      boolIdeal (Fin n) R = Ideal.span (Set.range (boolAxiom (σ := Fin n) (R := R))) := rfl
  rw [hbool_range, Ideal.mem_span_range_iff_exists_fun] at hb
  obtain ⟨h, hh⟩ := hb
  have hsum : ∑ t : Fin m ⊕ Fin n, Sum.elim F boolAxiom t * Sum.elim g h t = target := by
    rw [Fintype.sum_sum_type, ← hab, ← hg, ← hh]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hmem_list : ∀ t ∈ (Finset.univ : Finset (Fin m ⊕ Fin n)),
      Sum.elim F boolAxiom t ∈ List.ofFn F ++ boolAxioms (Fin n) R := by
    rintro (j | i) _
    · exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
    · exact List.mem_append_right _ (boolAxiom_mem_boolAxioms i)
  let D : ℕ := Finset.univ.sup fun t : Fin m ⊕ Fin n =>
    (Sum.elim F boolAxiom t).totalDegree + (Sum.elim g h t).totalDegree
  obtain ⟨P, hP, -⟩ := NS.exists_isProof_of_sum Finset.univ (Sum.elim F boolAxiom) (Sum.elim g h)
    hmem_list (d := D) fun t _ _ => Finset.le_sup (f := fun t : Fin m ⊕ Fin n =>
      (Sum.elim F boolAxiom t).totalDegree + (Sum.elim g h t).totalDegree) (Finset.mem_univ t)
  exact ⟨P, hsum ▸ hP⟩

/-- **Ideal-membership characterization of `IPS`**: over any commutative ring `R`, `target` admits
an `IPS` derivation from `F` modulo the Boolean axioms if and only if
`target ∈ Ideal.span (Set.range F) ⊔ boolIdeal (Fin n) R`. -/
theorem exists_proof_iff_mem_ideal {R : Type*} [CommRing R]
    (F : Fin m → MvPolynomial (Fin n) R) (target : MvPolynomial (Fin n) R) :
    Nonempty (Proof F target) ↔ target ∈ Ideal.span (Set.range F) ⊔ boolIdeal (Fin n) R := by
  refine ⟨fun ⟨prf⟩ => prf.mem_ideal, fun hmem => ?_⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hmem
  rw [Ideal.mem_span_range_iff_exists_fun] at ha
  obtain ⟨g, hg⟩ := ha
  have hbool_range :
      boolIdeal (Fin n) R = Ideal.span (Set.range (boolAxiom (σ := Fin n) (R := R))) := rfl
  rw [hbool_range, Ideal.mem_span_range_iff_exists_fun] at hb
  obtain ⟨h, hh⟩ := hb
  have hid : (∑ j : Fin m, F j * g j) + (∑ i : Fin n, boolAxiom i * h i) = target := by
    rw [← hab, ← hg, ← hh]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
  obtain ⟨prf, -⟩ := Proof.of_linearCombination g h hid
  exact ⟨prf⟩

/-- **Soundness and completeness of `IPS` over any field `K`**: a polynomial system `F` admits an
`IPS` refutation if and only if it has no Boolean solution. -/
theorem exists_refutation_iff_not_isBoolSolution {K : Type*} [Field K]
    (F : Fin m → MvPolynomial (Fin n) K) :
    Nonempty (Refutation F) ↔ ∀ x : Fin n → Bool, ¬ IsBoolSolution (List.ofFn F) x := by
  rw [exists_proof_iff_mem_ideal]
  have hset : Set.range F = {p | p ∈ List.ofFn F} := by
    ext p
    simp [List.mem_ofFn]
  rw [hset]
  exact one_mem_sup_boolIdeal_iff

/-- **Soundness and completeness of `IPS` vanishing refutations (`C(x, 0, 0) = 1`) over any field
`K`**: `F` admits a vanishing refutation if and only if `F` has no Boolean solution. -/
theorem exists_vanishingRefutation_iff_not_isBoolSolution {K : Type*} [Field K]
    (F : Fin m → MvPolynomial (Fin n) K) :
    Nonempty (VanishingRefutation F) ↔ ∀ x : Fin n → Bool, ¬ IsBoolSolution (List.ofFn F) x := by
  rw [← exists_refutation_iff_not_isBoolSolution]
  exact ⟨fun ⟨prf⟩ => ⟨prf.toRefutation⟩, fun ⟨prf⟩ => ⟨prf.toVanishing⟩⟩

/-- **Soundness and completeness of `IPS` for CNF formulas over any field `K`**: a CNF formula `φ`
admits an `IPS` refutation if and only if `φ` is unsatisfiable. -/
theorem exists_cnf_refutation_iff_not_satisfiable {K : Type*} [Field K] (φ : CNF (Fin n)) :
    Nonempty (Refutation (fun j : Fin φ.length => (φ.get j).toBoolPoly K)) ↔ ¬ φ.Satisfiable := by
  rw [exists_refutation_iff_not_isBoolSolution]
  have hlist : List.ofFn (fun j : Fin φ.length => (φ.get j).toBoolPoly K) = φ.toBoolPolys K := by
    apply List.ext_getElem
    · simp [CNF.toBoolPolys]
    · intro i hi₁ hi₂
      simp [CNF.toBoolPolys]
  rw [hlist]
  simp only [CNF.isBoolSolution_toBoolPolys_iff, CNF.Satisfiable, not_exists]

end Completeness

/-! ## : Arithmetization and Linear Simulation of Frege and Extended Frege -/

section FregeSimulation

variable {n m : ℕ}

/-- Syntactic node count of a propositional formula `Cslib.Logic.PL.Proposition`. -/
@[expose] def propSize {V : Type*} : Proposition V → ℕ
  | .atom _ => 1
  | .falsum => 1
  | .and φ ψ => propSize φ + propSize ψ + 1
  | .or φ ψ => propSize φ + propSize ψ + 1
  | .imp φ ψ => propSize φ + propSize ψ + 1

theorem propSize_pos {V : Type*} (φ : Proposition V) : 0 < propSize φ := by
  cases φ <;> simp [propSize]

/-- Algebraic truth evaluation of a propositional formula in any commutative ring `A`, mapping
atoms via `T : V → A` (`true ↦ 1`, `false ↦ 0`). -/
@[expose] def evalTruth {V A : Type*} [CommRing A] (T : V → A) : Proposition V → A
  | .atom i => T i
  | .falsum => 0
  | .and φ ψ => evalTruth T φ * evalTruth T ψ
  | .or φ ψ => evalTruth T φ + evalTruth T ψ - evalTruth T φ * evalTruth T ψ
  | .imp φ ψ => 1 - evalTruth T φ + evalTruth T φ * evalTruth T ψ

/-- Algebraic Boolean-defect polynomial tracking `evalTruth T φ ^ 2 - evalTruth T φ` as an explicit
linear combination of atomic Boolean defects `Q : V → A`. -/
@[expose] def evalDefect {V A : Type*} [CommRing A] (T Q : V → A) : Proposition V → A
  | .atom i => Q i
  | .falsum => 0
  | .and φ ψ =>
      evalTruth T φ ^ 2 * evalDefect T Q ψ + evalDefect T Q φ * evalTruth T ψ
  | .or φ ψ =>
      (1 - evalTruth T φ) ^ 2 * evalDefect T Q ψ + evalDefect T Q φ * (1 - evalTruth T ψ)
  | .imp φ ψ =>
      evalTruth T φ ^ 2 * evalDefect T Q ψ + evalDefect T Q φ * (1 - evalTruth T ψ)

/-- Arithmetized truth polynomial of `φ : Proposition (Fin n)`: evaluates to `1` on satisfying
Boolean assignments and `0` on falsifying ones. -/
@[expose] noncomputable def propTruthPoly (R : Type*) [CommRing R] (φ : Proposition (Fin n)) :
    MvPolynomial (Fin n) R :=
  evalTruth (X : Fin n → MvPolynomial (Fin n) R) φ

/-- Arithmetized refutation (falsity) polynomial `1 - propTruthPoly R φ`: evaluates to `0` on
satisfying Boolean assignments and `1` on falsifying ones. -/
@[expose] noncomputable def propUnsatPoly (R : Type*) [CommRing R] (φ : Proposition (Fin n)) :
    MvPolynomial (Fin n) R :=
  1 - propTruthPoly R φ

@[simp] theorem propTruthPoly_falsum (R : Type*) [CommRing R] :
    propTruthPoly R (⊥ : Proposition (Fin n)) = 0 := rfl

@[simp] theorem propUnsatPoly_falsum (R : Type*) [CommRing R] :
    propUnsatPoly R (⊥ : Proposition (Fin n)) = 1 := by
  simp [propUnsatPoly, propTruthPoly_falsum]

theorem map_evalTruth {V A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (T : V → A) (φ : Proposition V) :
    f (evalTruth T φ) = evalTruth (f ∘ T) φ := by
  induction φ with
  | atom i => rfl
  | falsum => simp [evalTruth]
  | and φ ψ ih₁ ih₂ => simp only [evalTruth, map_mul, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp only [evalTruth, map_sub, map_add, map_mul, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ => simp only [evalTruth, map_add, map_sub, map_one, map_mul, ih₁, ih₂]

theorem map_evalDefect {V A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (T Q : V → A) (φ : Proposition V) :
    f (evalDefect T Q φ) = evalDefect (f ∘ T) (f ∘ Q) φ := by
  induction φ with
  | atom i => rfl
  | falsum => simp [evalDefect]
  | and φ ψ ih₁ ih₂ =>
    simp only [evalDefect, map_add, map_mul, map_pow, map_evalTruth, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ =>
    simp only [evalDefect, map_add, map_mul, map_pow, map_sub, map_one, map_evalTruth, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ =>
    simp only [evalDefect, map_add, map_mul, map_pow, map_sub, map_one, map_evalTruth, ih₁, ih₂]

theorem evalTruth_subst {V W A : Type*} [CommRing A] (f : V → Proposition W) (T : W → A)
    (φ : Proposition V) :
    evalTruth T (φ.subst f) = evalTruth (fun i => evalTruth T (f i)) φ := by
  induction φ with
  | atom i => rfl
  | falsum => rfl
  | and φ ψ ih₁ ih₂ =>
    change evalTruth T (.and (φ.subst f) (ψ.subst f)) = _
    simp only [evalTruth, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ =>
    change evalTruth T (.or (φ.subst f) (ψ.subst f)) = _
    simp only [evalTruth, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ =>
    change evalTruth T (.imp (φ.subst f) (ψ.subst f)) = _
    simp only [evalTruth, ih₁, ih₂]

theorem evalDefect_zero {V A : Type*} [CommRing A] (T Q : V → A) (hQ : ∀ i, Q i = 0)
    (φ : Proposition V) : evalDefect T Q φ = 0 := by
  induction φ with
  | atom i => exact hQ i
  | falsum => rfl
  | and φ ψ ih₁ ih₂ => simp only [evalDefect, ih₁, ih₂, mul_zero, zero_mul, add_zero]
  | or φ ψ ih₁ ih₂ => simp only [evalDefect, ih₁, ih₂, mul_zero, zero_mul, add_zero]
  | imp φ ψ ih₁ ih₂ => simp only [evalDefect, ih₁, ih₂, mul_zero, zero_mul, add_zero]

theorem evalDefect_sq_sub {V A : Type*} [CommRing A] (T Q : V → A)
    (hQ : ∀ i, Q i = T i ^ 2 - T i) (φ : Proposition V) :
    evalDefect T Q φ = evalTruth T φ ^ 2 - evalTruth T φ := by
  induction φ with
  | atom i => exact hQ i
  | falsum => simp [evalDefect, evalTruth]
  | and φ ψ ih₁ ih₂ =>
    simp only [evalDefect, evalTruth, ih₁, ih₂]
    ring
  | or φ ψ ih₁ ih₂ =>
    simp only [evalDefect, evalTruth, ih₁, ih₂]
    ring
  | imp φ ψ ih₁ ih₂ =>
    simp only [evalDefect, evalTruth, ih₁, ih₂]
    ring

/-- On the Boolean cube, `propTruthPoly R φ` evaluates to `bitVal R (φ.eval x)`. -/
theorem eval_propTruthPoly {R : Type*} [CommRing R] (φ : Proposition (Fin n)) (x : Fin n → Bool) :
    MvPolynomial.eval (bitPoint x) (propTruthPoly R φ) = bitVal R (φ.eval x) := by
  induction φ with
  | atom i => simp [propTruthPoly, evalTruth, bitPoint]
  | falsum => simp [propTruthPoly, evalTruth]
  | and φ ψ ih₁ ih₂ =>
    simp only [propTruthPoly, evalTruth, map_mul, Proposition.eval_and_bool] at ih₁ ih₂ ⊢
    rw [ih₁, ih₂]
    cases φ.eval x <;> cases ψ.eval x <;> simp
  | or φ ψ ih₁ ih₂ =>
    simp only [propTruthPoly, evalTruth, map_sub, map_add, map_mul,
      Proposition.eval_or_bool] at ih₁ ih₂ ⊢
    rw [ih₁, ih₂]
    cases φ.eval x <;> cases ψ.eval x <;> simp
  | imp φ ψ ih₁ ih₂ =>
    simp only [propTruthPoly, evalTruth, map_add, map_sub, map_one, map_mul,
      Proposition.eval_imp_bool] at ih₁ ih₂ ⊢
    rw [ih₁, ih₂]
    cases φ.eval x <;> cases ψ.eval x <;> simp

/-- On the Boolean cube, `propUnsatPoly R φ` evaluates to `0` when `φ` holds and `1` when `φ` is
falsified. -/
theorem eval_propUnsatPoly {R : Type*} [CommRing R] (φ : Proposition (Fin n)) (x : Fin n → Bool) :
    MvPolynomial.eval (bitPoint x) (propUnsatPoly R φ) = if φ.eval x then 0 else 1 := by
  rw [propUnsatPoly, map_sub, map_one, eval_propTruthPoly]
  cases φ.eval x <;> simp

/-- Simultaneous linear-size synthesis of `(evalTruth, evalDefect)` for any formula `φ`, using at
most `12 * propSize φ` gates given wires for `0`, `1`, `-1`, `T`, and `Q`. -/
private theorem synthesis_evalTruth_evalDefect {R : Type*} [CommRing R] {N k : ℕ}
    {s : Set (PolyFn N R)}
    (h0 : (fun _ => (0 : MvPolynomial (Fin N) R)) ∈ s)
    (h1 : (fun _ => (1 : MvPolynomial (Fin N) R)) ∈ s)
    (hm1 : (fun _ => (C (-1 : R) : MvPolynomial (Fin N) R)) ∈ s)
    (T Q : Fin k → PolyFn N R)
    (hT : ∀ i, T i ∈ s) (hQ : ∀ i, Q i ∈ s)
    (φ : Proposition (Fin k)) :
    Synthesis (arithInterpretationWith R C) s
      {(fun x => evalTruth (fun i => T i x) φ),
       (fun x => evalDefect (fun i => T i x) (fun i => Q i x) φ)}
      (12 * propSize φ) := by
  induction φ with
  | atom i =>
    refine (Synthesis.of_subset ?_).mono Set.Subset.rfl Set.Subset.rfl (Nat.zero_le _)
    rintro f (rfl | rfl)
    · exact hT i
    · exact hQ i
  | falsum =>
    refine (Synthesis.of_subset ?_).mono Set.Subset.rfl Set.Subset.rfl (Nat.zero_le _)
    rintro f (rfl | rfl) <;> exact h0
  | and A B ihA ihB =>
    let tA : PolyFn N R := fun x => evalTruth (fun i => T i x) A
    let qA : PolyFn N R := fun x => evalDefect (fun i => T i x) (fun i => Q i x) A
    let tB : PolyFn N R := fun x => evalTruth (fun i => T i x) B
    let qB : PolyFn N R := fun x => evalDefect (fun i => T i x) (fun i => Q i x) B
    have hAB := ihA.union ihB
    have hstep : Synthesis (arithInterpretationWith R C)
        (s ∪ ({tA, qA} ∪ {tB, qB}))
        {(fun x => tA x * tB x), (fun x => tA x ^ 2 * qB x + qA x * tB x)} 5 := by
      have htA : tA ∈ s ∪ ({tA, qA} ∪ {tB, qB}) := Or.inr (Or.inl (Or.inl rfl))
      have hqA : qA ∈ s ∪ ({tA, qA} ∪ {tB, qB}) := Or.inr (Or.inl (Or.inr rfl))
      have htB : tB ∈ s ∪ ({tA, qA} ∪ {tB, qB}) := Or.inr (Or.inr (Or.inl rfl))
      have hqB : qB ∈ s ∪ ({tA, qA} ∪ {tB, qB}) := Or.inr (Or.inr (Or.inr rfl))
      have s1 : Synthesis (arithInterpretationWith R C) (s ∪ ({tA, qA} ∪ {tB, qB}))
          {fun x => tA x * tB x} 1 := Synthesis.arith_mul htA htB
      have s2 : Synthesis (arithInterpretationWith R C) (s ∪ ({tA, qA} ∪ {tB, qB}))
          {fun x => tA x ^ 2} 1 := by
        have hsq : (fun x => tA x ^ 2) = fun x => tA x * tA x := funext fun x => sq (tA x)
        rw [hsq]
        exact Synthesis.arith_mul htA htA
      have s3 : Synthesis (arithInterpretationWith R C) (s ∪ ({tA, qA} ∪ {tB, qB}))
          {fun x => tA x ^ 2 * qB x} 2 :=
        s2.trans (Synthesis.arith_mul (Set.mem_union_right _ rfl) (Set.mem_union_left _ hqB))
      have s4 : Synthesis (arithInterpretationWith R C) (s ∪ ({tA, qA} ∪ {tB, qB}))
          {fun x => qA x * tB x} 1 := Synthesis.arith_mul hqA htB
      have s5 : Synthesis (arithInterpretationWith R C) (s ∪ ({tA, qA} ∪ {tB, qB}))
          {fun x => tA x ^ 2 * qB x + qA x * tB x} 4 :=
        s3.combine s4
          (Synthesis.arith_add (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      exact (s1.union s5).mono Set.Subset.rfl Set.Subset.rfl (by omega)
    exact (hAB.trans hstep).mono Set.Subset.rfl Set.Subset.rfl (by simp only [propSize]; omega)
  | or A B ihA ihB =>
    let tA : PolyFn N R := fun x => evalTruth (fun i => T i x) A
    let qA : PolyFn N R := fun x => evalDefect (fun i => T i x) (fun i => Q i x) A
    let tB : PolyFn N R := fun x => evalTruth (fun i => T i x) B
    let qB : PolyFn N R := fun x => evalDefect (fun i => T i x) (fun i => Q i x) B
    have hAB := ihA.union ihB
    have hstep : Synthesis (arithInterpretationWith R C)
        (s ∪ ({tA, qA} ∪ {tB, qB}))
        {(fun x => tA x + tB x - tA x * tB x),
         (fun x => (1 - tA x) ^ 2 * qB x + qA x * (1 - tB x))} 12 := by
      have htA : tA ∈ s ∪ ({tA, qA} ∪ {tB, qB}) := Or.inr (Or.inl (Or.inl rfl))
      have hqA : qA ∈ s ∪ ({tA, qA} ∪ {tB, qB}) := Or.inr (Or.inl (Or.inr rfl))
      have htB : tB ∈ s ∪ ({tA, qA} ∪ {tB, qB}) := Or.inr (Or.inr (Or.inl rfl))
      have hqB : qB ∈ s ∪ ({tA, qA} ∪ {tB, qB}) := Or.inr (Or.inr (Or.inr rfl))
      have h1' : (fun _ => (1 : MvPolynomial (Fin N) R)) ∈ s ∪ ({tA, qA} ∪ {tB, qB}) :=
        Set.mem_union_left _ h1
      have hm1' : (fun _ => (C (-1 : R) : MvPolynomial (Fin N) R)) ∈ s ∪ ({tA, qA} ∪ {tB, qB}) :=
        Set.mem_union_left _ hm1
      have st : Synthesis (arithInterpretationWith R C) (s ∪ ({tA, qA} ∪ {tB, qB}))
          {fun x => tA x + tB x - tA x * tB x} 4 := by
        have s_add : Synthesis (arithInterpretationWith R C) (s ∪ ({tA, qA} ∪ {tB, qB}))
            {fun x => tA x + tB x} 1 := Synthesis.arith_add htA htB
        have s_mul : Synthesis (arithInterpretationWith R C) (s ∪ ({tA, qA} ∪ {tB, qB}))
            {fun x => tA x * tB x} 1 := Synthesis.arith_mul htA htB
        exact (s_add.union s_mul).trans (synthesis_arith_sub
          (Set.mem_union_right _ (Or.inl rfl)) (Set.mem_union_right _ (Or.inr rfl))
          (Set.mem_union_left _ hm1'))
      have sna : Synthesis (arithInterpretationWith R C) (s ∪ ({tA, qA} ∪ {tB, qB}))
          {fun x => 1 - tA x} 2 := synthesis_arith_one_sub htA h1' hm1'
      have snb : Synthesis (arithInterpretationWith R C) (s ∪ ({tA, qA} ∪ {tB, qB}))
          {fun x => 1 - tB x} 2 := synthesis_arith_one_sub htB h1' hm1'
      have sna2 : Synthesis (arithInterpretationWith R C) (s ∪ ({tA, qA} ∪ {tB, qB}))
          {fun x => (1 - tA x) ^ 2} 3 := by
        have hsq : (fun x => (1 - tA x) ^ 2) = fun x => (1 - tA x) * (1 - tA x) :=
          funext fun x => sq (1 - tA x)
        rw [hsq]
        exact sna.trans (Synthesis.arith_mul (Set.mem_union_right _ rfl)
          (Set.mem_union_right _ rfl))
      have sp1 : Synthesis (arithInterpretationWith R C) (s ∪ ({tA, qA} ∪ {tB, qB}))
          {fun x => (1 - tA x) ^ 2 * qB x} 4 :=
        sna2.trans (Synthesis.arith_mul (Set.mem_union_right _ rfl) (Set.mem_union_left _ hqB))
      have sp2 : Synthesis (arithInterpretationWith R C) (s ∪ ({tA, qA} ∪ {tB, qB}))
          {fun x => qA x * (1 - tB x)} 3 :=
        snb.trans (Synthesis.arith_mul (Set.mem_union_left _ hqA) (Set.mem_union_right _ rfl))
      have sq_syn : Synthesis (arithInterpretationWith R C) (s ∪ ({tA, qA} ∪ {tB, qB}))
          {fun x => (1 - tA x) ^ 2 * qB x + qA x * (1 - tB x)} 8 :=
        sp1.combine sp2
          (Synthesis.arith_add (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      exact (st.union sq_syn).mono Set.Subset.rfl Set.Subset.rfl (by omega)
    exact (hAB.trans hstep).mono Set.Subset.rfl Set.Subset.rfl (by simp only [propSize]; omega)
  | imp A B ihA ihB =>
    let tA : PolyFn N R := fun x => evalTruth (fun i => T i x) A
    let qA : PolyFn N R := fun x => evalDefect (fun i => T i x) (fun i => Q i x) A
    let tB : PolyFn N R := fun x => evalTruth (fun i => T i x) B
    let qB : PolyFn N R := fun x => evalDefect (fun i => T i x) (fun i => Q i x) B
    have hAB := ihA.union ihB
    have hstep : Synthesis (arithInterpretationWith R C)
        (s ∪ ({tA, qA} ∪ {tB, qB}))
        {(fun x => 1 - tA x + tA x * tB x),
         (fun x => tA x ^ 2 * qB x + qA x * (1 - tB x))} 12 := by
      have htA : tA ∈ s ∪ ({tA, qA} ∪ {tB, qB}) := Or.inr (Or.inl (Or.inl rfl))
      have hqA : qA ∈ s ∪ ({tA, qA} ∪ {tB, qB}) := Or.inr (Or.inl (Or.inr rfl))
      have htB : tB ∈ s ∪ ({tA, qA} ∪ {tB, qB}) := Or.inr (Or.inr (Or.inl rfl))
      have hqB : qB ∈ s ∪ ({tA, qA} ∪ {tB, qB}) := Or.inr (Or.inr (Or.inr rfl))
      have h1' : (fun _ => (1 : MvPolynomial (Fin N) R)) ∈ s ∪ ({tA, qA} ∪ {tB, qB}) :=
        Set.mem_union_left _ h1
      have hm1' : (fun _ => (C (-1 : R) : MvPolynomial (Fin N) R)) ∈ s ∪ ({tA, qA} ∪ {tB, qB}) :=
        Set.mem_union_left _ hm1
      have st : Synthesis (arithInterpretationWith R C) (s ∪ ({tA, qA} ∪ {tB, qB}))
          {fun x => 1 - tA x + tA x * tB x} 4 := by
        have sna := synthesis_arith_one_sub htA h1' hm1'
        have sab : Synthesis (arithInterpretationWith R C) (s ∪ ({tA, qA} ∪ {tB, qB}))
            {fun x => tA x * tB x} 1 := Synthesis.arith_mul htA htB
        exact sna.combine sab
          (Synthesis.arith_add (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have stA2 : Synthesis (arithInterpretationWith R C) (s ∪ ({tA, qA} ∪ {tB, qB}))
          {fun x => tA x ^ 2} 1 := by
        have hsq : (fun x => tA x ^ 2) = fun x => tA x * tA x := funext fun x => sq (tA x)
        rw [hsq]
        exact Synthesis.arith_mul htA htA
      have sp1 : Synthesis (arithInterpretationWith R C) (s ∪ ({tA, qA} ∪ {tB, qB}))
          {fun x => tA x ^ 2 * qB x} 2 :=
        stA2.trans (Synthesis.arith_mul (Set.mem_union_right _ rfl) (Set.mem_union_left _ hqB))
      have snb : Synthesis (arithInterpretationWith R C) (s ∪ ({tA, qA} ∪ {tB, qB}))
          {fun x => 1 - tB x} 2 := synthesis_arith_one_sub htB h1' hm1'
      have sp2 : Synthesis (arithInterpretationWith R C) (s ∪ ({tA, qA} ∪ {tB, qB}))
          {fun x => qA x * (1 - tB x)} 3 :=
        snb.trans (Synthesis.arith_mul (Set.mem_union_left _ hqA) (Set.mem_union_right _ rfl))
      have sq_syn : Synthesis (arithInterpretationWith R C) (s ∪ ({tA, qA} ∪ {tB, qB}))
          {fun x => tA x ^ 2 * qB x + qA x * (1 - tB x)} 6 :=
        sp1.combine sp2
          (Synthesis.arith_add (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      exact (st.union sq_syn).mono Set.Subset.rfl Set.Subset.rfl (by omega)
    exact (hAB.trans hstep).mono Set.Subset.rfl Set.Subset.rfl (by simp only [propSize]; omega)

/-- Explicit polynomial certificate for the S-axiom in terms of `(a, b, c, qa, qb, qc)`. -/
private def sAxiomPoly {A : Type*} [CommRing A] (a b c qa qb qc : A) : A :=
  (1 - a * (b * (1 - c))) * (b - 1) * (1 - c) * qa -
    (a ^ 2 * b ^ 2 * qc + a ^ 2 * (1 - c) * qb + b * (1 - c) * qa)

/-- Explicit polynomial certificate for the `orElim` axiom in terms of `(a, b, c, qa, qb, qc)`. -/
private def orElimAxiomPoly {A : Type*} [CommRing A] (a b c qa qb qc : A) : A :=
  (1 - a * (1 - c)) * (1 - b * (1 - c)) * (a * b) * qc -
    ((1 - a * (1 - c)) ^ 2 * (b ^ 2 * qc + (1 - c) * qb) +
      (1 - b * (1 - c)) * (a ^ 2 * qc + (1 - c) * qa))

private theorem synthesis_sAxiomPoly {R : Type*} [CommRing R] {N : ℕ}
    {s : Set (PolyFn N R)}
    (h1 : (fun _ => (1 : MvPolynomial (Fin N) R)) ∈ s)
    (hm1 : (fun _ => (C (-1 : R) : MvPolynomial (Fin N) R)) ∈ s)
    {a b c qa qb qc : PolyFn N R}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hqa : qa ∈ s) (hqb : qb ∈ s) (hqc : qc ∈ s) :
    Synthesis (arithInterpretationWith R C) s
      {fun x => sAxiomPoly (a x) (b x) (c x) (qa x) (qb x) (qc x)} 26 := by
  have hnc : Synthesis (arithInterpretationWith R C) s {fun x => 1 - c x} 2 :=
    synthesis_arith_one_sub hc h1 hm1
  have hbm1 : Synthesis (arithInterpretationWith R C) s {fun x => b x - 1} 2 :=
    synthesis_arith_sub hb h1 hm1
  have ha2 : Synthesis (arithInterpretationWith R C) s {fun x => a x ^ 2} 1 := by
    have hsq : (fun x => a x ^ 2) = fun x => a x * a x := funext fun x => sq (a x)
    rw [hsq]; exact Synthesis.arith_mul ha ha
  have hb2 : Synthesis (arithInterpretationWith R C) s {fun x => b x ^ 2} 1 := by
    have hsq : (fun x => b x ^ 2) = fun x => b x * b x := funext fun x => sq (b x)
    rw [hsq]; exact Synthesis.arith_mul hb hb
  have hprep := (hnc.union hbm1).union (ha2.union hb2)
  let s1 := s ∪ (({fun x => 1 - c x} ∪ {fun x => b x - 1}) ∪
    ({fun x => a x ^ 2} ∪ {fun x => b x ^ 2}))
  have h1' : (fun _ => (1 : MvPolynomial (Fin N) R)) ∈ s1 := Set.mem_union_left _ h1
  have hm1' : (fun _ => (C (-1 : R) : MvPolynomial (Fin N) R)) ∈ s1 := Set.mem_union_left _ hm1
  have ha' : a ∈ s1 := Set.mem_union_left _ ha
  have hb' : b ∈ s1 := Set.mem_union_left _ hb
  have hqa' : qa ∈ s1 := Set.mem_union_left _ hqa
  have hqb' : qb ∈ s1 := Set.mem_union_left _ hqb
  have hqc' : qc ∈ s1 := Set.mem_union_left _ hqc
  have hnc' : (fun x => 1 - c x) ∈ s1 := Or.inr (Or.inl (Or.inl rfl))
  have hbm1' : (fun x => b x - 1) ∈ s1 := Or.inr (Or.inl (Or.inr rfl))
  have ha2' : (fun x => a x ^ 2) ∈ s1 := Or.inr (Or.inr (Or.inl rfl))
  have hb2' : (fun x => b x ^ 2) ∈ s1 := Or.inr (Or.inr (Or.inr rfl))
  have hbnc : Synthesis (arithInterpretationWith R C) s1 {fun x => b x * (1 - c x)} 1 :=
    Synthesis.arith_mul hb' hnc'
  have habnc : Synthesis (arithInterpretationWith R C) s1 {fun x => a x * (b x * (1 - c x))} 2 :=
    hbnc.trans (Synthesis.arith_mul (Set.mem_union_left _ ha') (Set.mem_union_right _ rfl))
  have hw1 : Synthesis (arithInterpretationWith R C) s1
      {fun x => 1 - a x * (b x * (1 - c x))} 4 :=
    habnc.trans (synthesis_arith_one_sub (Set.mem_union_right _ rfl) (Set.mem_union_left _ h1')
      (Set.mem_union_left _ hm1'))
  have hterm1 : Synthesis (arithInterpretationWith R C) s1
      {fun x => (1 - a x * (b x * (1 - c x))) * (b x - 1) * (1 - c x) * qa x} 7 := by
    have s_1 := hw1.trans (Synthesis.arith_mul (Set.mem_union_right _ rfl)
      (Set.mem_union_left _ hbm1'))
    have s_2 := s_1.trans (Synthesis.arith_mul (Set.mem_union_right _ rfl)
      (Set.mem_union_left _ hnc'))
    exact s_2.trans (Synthesis.arith_mul (Set.mem_union_right _ rfl) (Set.mem_union_left _ hqa'))
  have hr1 : Synthesis (arithInterpretationWith R C) s1
      {fun x => a x ^ 2 * b x ^ 2 * qc x} 2 :=
    (Synthesis.arith_mul ha2' hb2').trans
      (Synthesis.arith_mul (Set.mem_union_right _ rfl) (Set.mem_union_left _ hqc'))
  have hr2 : Synthesis (arithInterpretationWith R C) s1
      {fun x => a x ^ 2 * (1 - c x) * qb x} 2 :=
    (Synthesis.arith_mul ha2' hnc').trans
      (Synthesis.arith_mul (Set.mem_union_right _ rfl) (Set.mem_union_left _ hqb'))
  have hr3 : Synthesis (arithInterpretationWith R C) s1
      {fun x => b x * (1 - c x) * qa x} 2 :=
    hbnc.trans (Synthesis.arith_mul (Set.mem_union_right _ rfl) (Set.mem_union_left _ hqa'))
  have hr123 : Synthesis (arithInterpretationWith R C) s1
      {fun x => a x ^ 2 * b x ^ 2 * qc x + a x ^ 2 * (1 - c x) * qb x +
        b x * (1 - c x) * qa x} 8 := by
    have hr12 := hr1.combine hr2
      (Synthesis.arith_add (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    exact hr12.combine hr3
      (Synthesis.arith_add (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hbody := (hterm1.union hr123).trans (synthesis_arith_sub
    (Set.mem_union_right _ (Or.inl rfl)) (Set.mem_union_right _ (Or.inr rfl))
    (Set.mem_union_left _ hm1'))
  exact (hprep.trans hbody).mono Set.Subset.rfl Set.Subset.rfl (by omega)

private theorem synthesis_orElimAxiomPoly {R : Type*} [CommRing R] {N : ℕ}
    {s : Set (PolyFn N R)}
    (h1 : (fun _ => (1 : MvPolynomial (Fin N) R)) ∈ s)
    (hm1 : (fun _ => (C (-1 : R) : MvPolynomial (Fin N) R)) ∈ s)
    {a b c qa qb qc : PolyFn N R}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hqa : qa ∈ s) (hqb : qb ∈ s) (hqc : qc ∈ s) :
    Synthesis (arithInterpretationWith R C) s
      {fun x => orElimAxiomPoly (a x) (b x) (c x) (qa x) (qb x) (qc x)} 34 := by
  have hnc : Synthesis (arithInterpretationWith R C) s {fun x => 1 - c x} 2 :=
    synthesis_arith_one_sub hc h1 hm1
  have ha2 : Synthesis (arithInterpretationWith R C) s {fun x => a x ^ 2} 1 := by
    have hsq : (fun x => a x ^ 2) = fun x => a x * a x := funext fun x => sq (a x)
    rw [hsq]; exact Synthesis.arith_mul ha ha
  have hb2 : Synthesis (arithInterpretationWith R C) s {fun x => b x ^ 2} 1 := by
    have hsq : (fun x => b x ^ 2) = fun x => b x * b x := funext fun x => sq (b x)
    rw [hsq]; exact Synthesis.arith_mul hb hb
  have hab : Synthesis (arithInterpretationWith R C) s {fun x => a x * b x} 1 :=
    Synthesis.arith_mul ha hb
  have hprep := (hnc.union hab).union (ha2.union hb2)
  let s1 := s ∪ (({fun x => 1 - c x} ∪ {fun x => a x * b x}) ∪
    ({fun x => a x ^ 2} ∪ {fun x => b x ^ 2}))
  have h1' : (fun _ => (1 : MvPolynomial (Fin N) R)) ∈ s1 := Set.mem_union_left _ h1
  have hm1' : (fun _ => (C (-1 : R) : MvPolynomial (Fin N) R)) ∈ s1 := Set.mem_union_left _ hm1
  have ha' : a ∈ s1 := Set.mem_union_left _ ha
  have hb' : b ∈ s1 := Set.mem_union_left _ hb
  have hqa' : qa ∈ s1 := Set.mem_union_left _ hqa
  have hqb' : qb ∈ s1 := Set.mem_union_left _ hqb
  have hqc' : qc ∈ s1 := Set.mem_union_left _ hqc
  have hnc' : (fun x => 1 - c x) ∈ s1 := Or.inr (Or.inl (Or.inl rfl))
  have hab' : (fun x => a x * b x) ∈ s1 := Or.inr (Or.inl (Or.inr rfl))
  have ha2' : (fun x => a x ^ 2) ∈ s1 := Or.inr (Or.inr (Or.inl rfl))
  have hb2' : (fun x => b x ^ 2) ∈ s1 := Or.inr (Or.inr (Or.inr rfl))
  have hnα : Synthesis (arithInterpretationWith R C) s1 {fun x => 1 - a x * (1 - c x)} 3 :=
    (Synthesis.arith_mul ha' hnc').trans
      (synthesis_arith_one_sub (Set.mem_union_right _ rfl) (Set.mem_union_left _ h1')
        (Set.mem_union_left _ hm1'))
  have hnβ : Synthesis (arithInterpretationWith R C) s1 {fun x => 1 - b x * (1 - c x)} 3 :=
    (Synthesis.arith_mul hb' hnc').trans
      (synthesis_arith_one_sub (Set.mem_union_right _ rfl) (Set.mem_union_left _ h1')
        (Set.mem_union_left _ hm1'))
  let s2 := s1 ∪ ({fun x => 1 - a x * (1 - c x)} ∪ {fun x => 1 - b x * (1 - c x)})
  have hm1'' : (fun _ => (C (-1 : R) : MvPolynomial (Fin N) R)) ∈ s2 := Set.mem_union_left _ hm1'
  have hqa'' : qa ∈ s2 := Set.mem_union_left _ hqa'
  have hqb'' : qb ∈ s2 := Set.mem_union_left _ hqb'
  have hqc'' : qc ∈ s2 := Set.mem_union_left _ hqc'
  have hnc'' : (fun x => 1 - c x) ∈ s2 := Set.mem_union_left _ hnc'
  have hab'' : (fun x => a x * b x) ∈ s2 := Set.mem_union_left _ hab'
  have ha2'' : (fun x => a x ^ 2) ∈ s2 := Set.mem_union_left _ ha2'
  have hb2'' : (fun x => b x ^ 2) ∈ s2 := Set.mem_union_left _ hb2'
  have hnα'' : (fun x => 1 - a x * (1 - c x)) ∈ s2 := Or.inr (Or.inl rfl)
  have hnβ'' : (fun x => 1 - b x * (1 - c x)) ∈ s2 := Or.inr (Or.inr rfl)
  have hp1 : Synthesis (arithInterpretationWith R C) s2
      {fun x => (1 - a x * (1 - c x)) * (1 - b x * (1 - c x)) * (a x * b x) * qc x} 3 :=
    ((Synthesis.arith_mul hnα'' hnβ'').trans
      (Synthesis.arith_mul (Set.mem_union_right _ rfl) (Set.mem_union_left _ hab''))).trans
      (Synthesis.arith_mul (Set.mem_union_right _ rfl) (Set.mem_union_left _ hqc''))
  have hqβ : Synthesis (arithInterpretationWith R C) s2
      {fun x => b x ^ 2 * qc x + (1 - c x) * qb x} 3 :=
    (Synthesis.arith_mul hb2'' hqc'').combine (Synthesis.arith_mul hnc'' hqb'')
      (Synthesis.arith_add (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hp2 : Synthesis (arithInterpretationWith R C) s2
      {fun x => (1 - a x * (1 - c x)) ^ 2 * (b x ^ 2 * qc x + (1 - c x) * qb x)} 5 := by
    have hsq : Synthesis (arithInterpretationWith R C) s2
        {fun x => (1 - a x * (1 - c x)) ^ 2} 1 := by
      have heq : (fun x => (1 - a x * (1 - c x)) ^ 2) =
          fun x => (1 - a x * (1 - c x)) * (1 - a x * (1 - c x)) :=
        funext fun x => sq _
      rw [heq]; exact Synthesis.arith_mul hnα'' hnα''
    exact hsq.combine hqβ
      (Synthesis.arith_mul (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hqα : Synthesis (arithInterpretationWith R C) s2
      {fun x => a x ^ 2 * qc x + (1 - c x) * qa x} 3 :=
    (Synthesis.arith_mul ha2'' hqc'').combine (Synthesis.arith_mul hnc'' hqa'')
      (Synthesis.arith_add (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hp3 : Synthesis (arithInterpretationWith R C) s2
      {fun x => (1 - b x * (1 - c x)) * (a x ^ 2 * qc x + (1 - c x) * qa x)} 4 :=
    hqα.trans (Synthesis.arith_mul (Set.mem_union_left _ hnβ'') (Set.mem_union_right _ rfl))
  have hp23 : Synthesis (arithInterpretationWith R C) s2
      {fun x => (1 - a x * (1 - c x)) ^ 2 * (b x ^ 2 * qc x + (1 - c x) * qb x) +
        (1 - b x * (1 - c x)) * (a x ^ 2 * qc x + (1 - c x) * qa x)} 10 :=
    hp2.combine hp3
      (Synthesis.arith_add (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hbody := (hp1.union hp23).trans (synthesis_arith_sub
    (Set.mem_union_right _ (Or.inl rfl)) (Set.mem_union_right _ (Or.inr rfl))
    (Set.mem_union_left _ hm1''))
  exact (hprep.trans ((hnα.union hnβ).trans hbody)).mono Set.Subset.rfl Set.Subset.rfl (by omega)

/-- Every Frege axiom `hax : Frege.IsAxiom φ` admits a linear-size certificate function `f`
synthesized from `{0, 1, -1}` and `(T, Q)` in at most `34 * propSize φ` gates, vanishing at
`zeroSubst` and evaluating to `propUnsatPoly R φ` at `fullSubst`. -/
private theorem synthesis_fregeAxiom {R : Type*} [CommRing R]
    {s : Set (PolyFn (n + m + n) R)}
    (h0 : (fun _ => (0 : MvPolynomial (Fin (n + m + n)) R)) ∈ s)
    (h1 : (fun _ => (1 : MvPolynomial (Fin (n + m + n)) R)) ∈ s)
    (hm1 : (fun _ => (C (-1 : R) : MvPolynomial (Fin (n + m + n)) R)) ∈ s)
    (F : Fin m → MvPolynomial (Fin n) R)
    (T Q : Fin n → PolyFn (n + m + n) R) (hT : ∀ i, T i ∈ s) (hQ : ∀ i, Q i ∈ s)
    (hz : ∀ i, aeval (zeroSubst n m R) (Q i X) = 0)
    (hf : ∀ i, aeval (fullSubst F) (T i X) = X i ∧
      aeval (fullSubst F) (Q i X) = X i ^ 2 - X i)
    {φ : Proposition (Fin n)} (hax : Frege.IsAxiom φ) :
    ∃ f : PolyFn (n + m + n) R,
      Synthesis (arithInterpretationWith R C) s {f} (34 * propSize φ) ∧
      aeval (zeroSubst n m R) (f X) = 0 ∧
      aeval (fullSubst F) (f X) = propUnsatPoly R φ := by
  have hT_full : (aeval (fullSubst F)).toRingHom ∘ (fun i => T i X) = X :=
    funext fun i => (hf i).1
  have hQ_full : ∀ i, aeval (fullSubst F) (Q i X) = X i ^ 2 - X i := fun i => (hf i).2
  have hdef_z : ∀ ψ : Proposition (Fin n),
      aeval (zeroSubst n m R) (evalDefect (fun i => T i X) (fun i => Q i X) ψ) = 0 := by
    intro ψ
    rw [show aeval (zeroSubst n m R) (evalDefect (fun i => T i X) (fun i => Q i X) ψ) =
        (aeval (zeroSubst n m R)).toRingHom (evalDefect (fun i => T i X) (fun i => Q i X) ψ)
      from rfl, map_evalDefect]
    exact evalDefect_zero _ _ hz ψ
  have hdef_f : ∀ ψ : Proposition (Fin n),
      aeval (fullSubst F) (evalDefect (fun i => T i X) (fun i => Q i X) ψ) =
        evalTruth X ψ ^ 2 - evalTruth X ψ := by
    intro ψ
    rw [show aeval (fullSubst F) (evalDefect (fun i => T i X) (fun i => Q i X) ψ) =
        (aeval (fullSubst F)).toRingHom (evalDefect (fun i => T i X) (fun i => Q i X) ψ) from rfl,
      map_evalDefect, hT_full]
    exact evalDefect_sq_sub X _ hQ_full ψ
  have htr_f : ∀ ψ : Proposition (Fin n),
      aeval (fullSubst F) (evalTruth (fun i => T i X) ψ) = evalTruth X ψ := by
    intro ψ
    rw [show aeval (fullSubst F) (evalTruth (fun i => T i X) ψ) =
        (aeval (fullSubst F)).toRingHom (evalTruth (fun i => T i X) ψ) from rfl,
      map_evalTruth, hT_full]
  cases hax with
  | k A B =>
    let a : PolyFn (n + m + n) R := fun x => evalTruth (fun i => T i x) A
    let qa : PolyFn (n + m + n) R := fun x => evalDefect (fun i => T i x) (fun i => Q i x) A
    let b : PolyFn (n + m + n) R := fun x => evalTruth (fun i => T i x) B
    let qb : PolyFn (n + m + n) R := fun x => evalDefect (fun i => T i x) (fun i => Q i x) B
    have hAB := (synthesis_evalTruth_evalDefect h0 h1 hm1 T Q hT hQ A).union
      (synthesis_evalTruth_evalDefect h0 h1 hm1 T Q hT hQ B)
    refine ⟨fun x => (-b x) * qa x, ?_, ?_, ?_⟩
    · have hstep := (synthesis_arith_neg (s := s ∪ ({a, qa} ∪ {b, qb}))
        (Or.inr (Or.inr (Or.inl rfl))) (Or.inl hm1)).trans
        (Synthesis.arith_mul (Or.inr rfl) (Or.inl (Or.inr (Or.inl (Or.inr rfl)))))
      exact (hAB.trans hstep).mono Set.Subset.rfl Set.Subset.rfl (by simp only [propSize]; omega)
    · simp only [map_mul, map_neg, qa, hdef_z, mul_zero]
    · simp only [map_mul, map_neg, b, qa, htr_f, hdef_f, propUnsatPoly, propTruthPoly, evalTruth]
      ring
  | s A B C' =>
    let a : PolyFn (n + m + n) R := fun x => evalTruth (fun i => T i x) A
    let qa : PolyFn (n + m + n) R := fun x => evalDefect (fun i => T i x) (fun i => Q i x) A
    let b : PolyFn (n + m + n) R := fun x => evalTruth (fun i => T i x) B
    let qb : PolyFn (n + m + n) R := fun x => evalDefect (fun i => T i x) (fun i => Q i x) B
    let c : PolyFn (n + m + n) R := fun x => evalTruth (fun i => T i x) C'
    let qc : PolyFn (n + m + n) R := fun x => evalDefect (fun i => T i x) (fun i => Q i x) C'
    have hABC := ((synthesis_evalTruth_evalDefect h0 h1 hm1 T Q hT hQ A).union
      (synthesis_evalTruth_evalDefect h0 h1 hm1 T Q hT hQ B)).union
      (synthesis_evalTruth_evalDefect h0 h1 hm1 T Q hT hQ C')
    refine ⟨fun x => sAxiomPoly (a x) (b x) (c x) (qa x) (qb x) (qc x), ?_, ?_, ?_⟩
    · refine (hABC.trans (synthesis_sAxiomPoly (Or.inl h1) (Or.inl hm1)
        (Or.inr (Or.inl (Or.inl (Or.inl rfl)))) (Or.inr (Or.inl (Or.inr (Or.inl rfl))))
        (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl (Or.inl (Or.inr rfl))))
        (Or.inr (Or.inl (Or.inr (Or.inr rfl)))) (Or.inr (Or.inr (Or.inr rfl))))).mono
        Set.Subset.rfl Set.Subset.rfl ?_
      have hA := propSize_pos A
      have hB := propSize_pos B
      have hC := propSize_pos C'
      simp only [propSize]; omega
    · simp only [sAxiomPoly, map_sub, map_add, map_mul, map_pow, map_one, qa, qb, qc, hdef_z,
        mul_zero, add_zero, sub_self]
    · simp only [sAxiomPoly, map_sub, map_add, map_mul, map_pow, map_one, a, b, c, qa, qb, qc,
        htr_f, hdef_f, propUnsatPoly, propTruthPoly, evalTruth]
      ring
  | dne A =>
    let qa : PolyFn (n + m + n) R := fun x => evalDefect (fun i => T i x) (fun i => Q i x) A
    have hA := synthesis_evalTruth_evalDefect h0 h1 hm1 T Q hT hQ A
    refine ⟨fun x => -qa x, ?_, ?_, ?_⟩
    · refine (hA.trans (synthesis_arith_neg (Or.inr (Or.inr rfl)) (Or.inl hm1))).mono
        Set.Subset.rfl Set.Subset.rfl ?_
      simp only [propSize]; omega
    · simp only [map_neg, qa, hdef_z, neg_zero]
    · simp only [map_neg, qa, hdef_f, propUnsatPoly, propTruthPoly, evalTruth]
      ring
  | andElimL A B =>
    let a : PolyFn (n + m + n) R := fun x => evalTruth (fun i => T i x) A
    let qa : PolyFn (n + m + n) R := fun x => evalDefect (fun i => T i x) (fun i => Q i x) A
    let b : PolyFn (n + m + n) R := fun x => evalTruth (fun i => T i x) B
    let qb : PolyFn (n + m + n) R := fun x => evalDefect (fun i => T i x) (fun i => Q i x) B
    have hAB := (synthesis_evalTruth_evalDefect h0 h1 hm1 T Q hT hQ A).union
      (synthesis_evalTruth_evalDefect h0 h1 hm1 T Q hT hQ B)
    refine ⟨fun x => (-b x) * qa x, ?_, ?_, ?_⟩
    · have hstep := (synthesis_arith_neg (s := s ∪ ({a, qa} ∪ {b, qb}))
        (Or.inr (Or.inr (Or.inl rfl))) (Or.inl hm1)).trans
        (Synthesis.arith_mul (Or.inr rfl) (Or.inl (Or.inr (Or.inl (Or.inr rfl)))))
      exact (hAB.trans hstep).mono Set.Subset.rfl Set.Subset.rfl (by simp only [propSize]; omega)
    · simp only [map_mul, map_neg, qa, hdef_z, mul_zero]
    · simp only [map_mul, map_neg, b, qa, htr_f, hdef_f, propUnsatPoly, propTruthPoly, evalTruth]
      ring
  | andElimR A B =>
    let a : PolyFn (n + m + n) R := fun x => evalTruth (fun i => T i x) A
    let qa : PolyFn (n + m + n) R := fun x => evalDefect (fun i => T i x) (fun i => Q i x) A
    let b : PolyFn (n + m + n) R := fun x => evalTruth (fun i => T i x) B
    let qb : PolyFn (n + m + n) R := fun x => evalDefect (fun i => T i x) (fun i => Q i x) B
    have hAB := (synthesis_evalTruth_evalDefect h0 h1 hm1 T Q hT hQ A).union
      (synthesis_evalTruth_evalDefect h0 h1 hm1 T Q hT hQ B)
    refine ⟨fun x => (-a x) * qb x, ?_, ?_, ?_⟩
    · have hstep := (synthesis_arith_neg (s := s ∪ ({a, qa} ∪ {b, qb}))
        (Or.inr (Or.inl (Or.inl rfl))) (Or.inl hm1)).trans
        (Synthesis.arith_mul (Or.inr rfl) (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))
      exact (hAB.trans hstep).mono Set.Subset.rfl Set.Subset.rfl (by simp only [propSize]; omega)
    · simp only [map_mul, map_neg, qb, hdef_z, mul_zero]
    · simp only [map_mul, map_neg, a, qb, htr_f, hdef_f, propUnsatPoly, propTruthPoly, evalTruth]
      ring
  | andIntro A B =>
    let a : PolyFn (n + m + n) R := fun x => evalTruth (fun i => T i x) A
    let qa : PolyFn (n + m + n) R := fun x => evalDefect (fun i => T i x) (fun i => Q i x) A
    let b : PolyFn (n + m + n) R := fun x => evalTruth (fun i => T i x) B
    let qb : PolyFn (n + m + n) R := fun x => evalDefect (fun i => T i x) (fun i => Q i x) B
    have hAB := (synthesis_evalTruth_evalDefect h0 h1 hm1 T Q hT hQ A).union
      (synthesis_evalTruth_evalDefect h0 h1 hm1 T Q hT hQ B)
    refine ⟨fun x => -(a x ^ 2 * qb x + b x * qa x), ?_, ?_, ?_⟩
    · have ha2 : Synthesis (arithInterpretationWith R C)
          (s ∪ ({a, qa} ∪ {b, qb})) {fun x => a x ^ 2} 1 := by
        have hsq : (fun x => a x ^ 2) = fun x => a x * a x := funext fun x => sq (a x)
        rw [hsq]
        exact Synthesis.arith_mul (Or.inr (Or.inl (Or.inl rfl))) (Or.inr (Or.inl (Or.inl rfl)))
      have hp1 := ha2.trans (Synthesis.arith_mul (Or.inr rfl)
        (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))
      have hp2 : Synthesis (arithInterpretationWith R C) (s ∪ ({a, qa} ∪ {b, qb}))
          {fun x => b x * qa x} 1 :=
        Synthesis.arith_mul (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl (Or.inr rfl)))
      have hsum := hp1.combine hp2
        (Synthesis.arith_add (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have hstep := hsum.trans (synthesis_arith_neg (Or.inr rfl) (Or.inl (Or.inl hm1)))
      exact (hAB.trans hstep).mono Set.Subset.rfl Set.Subset.rfl (by simp only [propSize]; omega)
    · simp only [map_neg, map_add, map_mul, map_pow, qa, qb, hdef_z, mul_zero, add_zero, neg_zero]
    · simp only [map_neg, map_add, map_mul, map_pow, a, b, qa, qb, htr_f, hdef_f, propUnsatPoly,
        propTruthPoly, evalTruth]
      ring
  | orIntroL A B =>
    let a : PolyFn (n + m + n) R := fun x => evalTruth (fun i => T i x) A
    let qa : PolyFn (n + m + n) R := fun x => evalDefect (fun i => T i x) (fun i => Q i x) A
    let b : PolyFn (n + m + n) R := fun x => evalTruth (fun i => T i x) B
    let qb : PolyFn (n + m + n) R := fun x => evalDefect (fun i => T i x) (fun i => Q i x) B
    have hAB := (synthesis_evalTruth_evalDefect h0 h1 hm1 T Q hT hQ A).union
      (synthesis_evalTruth_evalDefect h0 h1 hm1 T Q hT hQ B)
    refine ⟨fun x => (-(1 - b x)) * qa x, ?_, ?_, ?_⟩
    · have hnb := synthesis_arith_one_sub (s := s ∪ ({a, qa} ∪ {b, qb}))
        (Or.inr (Or.inr (Or.inl rfl))) (Or.inl h1) (Or.inl hm1)
      have hneg := hnb.trans (synthesis_arith_neg (Or.inr rfl) (Or.inl (Or.inl hm1)))
      have hstep := hneg.trans (Synthesis.arith_mul (Or.inr rfl)
        (Or.inl (Or.inr (Or.inl (Or.inr rfl)))))
      exact (hAB.trans hstep).mono Set.Subset.rfl Set.Subset.rfl (by simp only [propSize]; omega)
    · simp only [map_mul, map_neg, map_sub, map_one, qa, hdef_z, mul_zero]
    · simp only [map_mul, map_neg, map_sub, map_one, b, qa, htr_f, hdef_f, propUnsatPoly,
        propTruthPoly, evalTruth]
      ring
  | orIntroR A B =>
    let a : PolyFn (n + m + n) R := fun x => evalTruth (fun i => T i x) A
    let qa : PolyFn (n + m + n) R := fun x => evalDefect (fun i => T i x) (fun i => Q i x) A
    let b : PolyFn (n + m + n) R := fun x => evalTruth (fun i => T i x) B
    let qb : PolyFn (n + m + n) R := fun x => evalDefect (fun i => T i x) (fun i => Q i x) B
    have hAB := (synthesis_evalTruth_evalDefect h0 h1 hm1 T Q hT hQ A).union
      (synthesis_evalTruth_evalDefect h0 h1 hm1 T Q hT hQ B)
    refine ⟨fun x => (-(1 - a x)) * qb x, ?_, ?_, ?_⟩
    · have hna := synthesis_arith_one_sub (s := s ∪ ({a, qa} ∪ {b, qb}))
        (Or.inr (Or.inl (Or.inl rfl))) (Or.inl h1) (Or.inl hm1)
      have hneg := hna.trans (synthesis_arith_neg (Or.inr rfl) (Or.inl (Or.inl hm1)))
      have hstep := hneg.trans (Synthesis.arith_mul (Or.inr rfl)
        (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))
      exact (hAB.trans hstep).mono Set.Subset.rfl Set.Subset.rfl (by simp only [propSize]; omega)
    · simp only [map_mul, map_neg, map_sub, map_one, qb, hdef_z, mul_zero]
    · simp only [map_mul, map_neg, map_sub, map_one, a, qb, htr_f, hdef_f, propUnsatPoly,
        propTruthPoly, evalTruth]
      ring
  | orElim A B C' =>
    let a : PolyFn (n + m + n) R := fun x => evalTruth (fun i => T i x) A
    let qa : PolyFn (n + m + n) R := fun x => evalDefect (fun i => T i x) (fun i => Q i x) A
    let b : PolyFn (n + m + n) R := fun x => evalTruth (fun i => T i x) B
    let qb : PolyFn (n + m + n) R := fun x => evalDefect (fun i => T i x) (fun i => Q i x) B
    let c : PolyFn (n + m + n) R := fun x => evalTruth (fun i => T i x) C'
    let qc : PolyFn (n + m + n) R := fun x => evalDefect (fun i => T i x) (fun i => Q i x) C'
    have hABC := ((synthesis_evalTruth_evalDefect h0 h1 hm1 T Q hT hQ A).union
      (synthesis_evalTruth_evalDefect h0 h1 hm1 T Q hT hQ B)).union
      (synthesis_evalTruth_evalDefect h0 h1 hm1 T Q hT hQ C')
    refine ⟨fun x => orElimAxiomPoly (a x) (b x) (c x) (qa x) (qb x) (qc x), ?_, ?_, ?_⟩
    · refine (hABC.trans (synthesis_orElimAxiomPoly (Or.inl h1) (Or.inl hm1)
        (Or.inr (Or.inl (Or.inl (Or.inl rfl)))) (Or.inr (Or.inl (Or.inr (Or.inl rfl))))
        (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl (Or.inl (Or.inr rfl))))
        (Or.inr (Or.inl (Or.inr (Or.inr rfl)))) (Or.inr (Or.inr (Or.inr rfl))))).mono
        Set.Subset.rfl Set.Subset.rfl ?_
      have hA := propSize_pos A
      have hB := propSize_pos B
      have hC := propSize_pos C'
      simp only [propSize]; omega
    · simp only [orElimAxiomPoly, map_sub, map_add, map_mul, map_pow, map_one, qa, qb, qc, hdef_z,
        mul_zero, add_zero, sub_self]
    · simp only [orElimAxiomPoly, map_sub, map_add, map_mul, map_pow, map_one, a, b, c, qa, qb, qc,
        htr_f, hdef_f, propUnsatPoly, propTruthPoly, evalTruth]
      ring

/-- **Linear-size `IPS` simulation of Frege proofs**: over any commutative ring `R`, every Frege
derivation `L` from indexed hypotheses `Γ : Fin m → Proposition (Fin n)` yields, for every line
`ψ ∈ L`, an `IPS` derivation of `propUnsatPoly R ψ` from `propUnsatPoly R ∘ Γ` of circuit size at
most `34 * (L.map propSize).sum + 3`. -/
theorem exists_ipsProof_of_frege {R : Type*} [CommRing R]
    (Γ : Fin m → Proposition (Fin n)) {L : List (Proposition (Fin n))}
    (hL : Frege.IsProof (List.ofFn Γ) L) {ψ : Proposition (Fin n)} (hψ : ψ ∈ L) :
    ∃ prf : Proof (fun j => propUnsatPoly R (Γ j)) (propUnsatPoly R ψ),
      prf.size ≤ 34 * (L.map propSize).sum + 3 := by
  let baseS : Set (PolyFn (n + m + n) R) :=
    inputs (n + m + n) ∪
      {(fun _ => (0 : MvPolynomial (Fin (n + m + n)) R)),
       (fun _ => (1 : MvPolynomial (Fin (n + m + n)) R)),
       (fun _ => (C (-1 : R) : MvPolynomial (Fin (n + m + n)) R))}
  let T : Fin n → PolyFn (n + m + n) R := fun i x => x (varIdx i)
  let Q : Fin n → PolyFn (n + m + n) R := fun i x => x (boolIdx i)
  have h0 : (fun _ => (0 : MvPolynomial (Fin (n + m + n)) R)) ∈ baseS := Or.inr (Or.inl rfl)
  have h1 : (fun _ => (1 : MvPolynomial (Fin (n + m + n)) R)) ∈ baseS :=
    Or.inr (Or.inr (Or.inl rfl))
  have hm1 : (fun _ => (C (-1 : R) : MvPolynomial (Fin (n + m + n)) R)) ∈ baseS :=
    Or.inr (Or.inr (Or.inr rfl))
  have hT : ∀ i : Fin n, T i ∈ baseS := fun i => Or.inl ⟨varIdx i, rfl⟩
  have hQ : ∀ i : Fin n, Q i ∈ baseS := fun i => Or.inl ⟨boolIdx i, rfl⟩
  have hind : ∃ S : Set (PolyFn (n + m + n) R),
      Synthesis (arithInterpretationWith R C) baseS S (34 * (L.map propSize).sum) ∧
      ∀ φ ∈ L, ∃ f ∈ S,
        aeval (zeroSubst n m R) (f X) = 0 ∧
        aeval (fullSubst (fun j => propUnsatPoly R (Γ j))) (f X) = propUnsatPoly R φ := by
    clear hψ ψ
    induction hL with
    | nil =>
      exact ⟨∅, Synthesis.of_subset (Set.empty_subset _), fun _ h => nomatch h⟩
    | @hyp L' φ _ hmem ih =>
      obtain ⟨S, hS, hlines⟩ := ih
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hmem
      let fj : PolyFn (n + m + n) R := fun x => x (eqIdx j)
      refine ⟨insert fj S, ?_, ?_⟩
      · have hstep : Synthesis (arithInterpretationWith R C) baseS {fj} 0 :=
          Synthesis.of_mem (Or.inl ⟨eqIdx j, rfl⟩)
        refine (hstep.union hS).mono Set.Subset.rfl ?_ ?_
        · simp [Set.singleton_union]
        · simp only [List.map_cons, List.sum_cons]; omega
      · intro χ hχ
        rcases List.mem_cons.1 hχ with rfl | hχ
        · exact ⟨fj, Set.mem_insert _ _, by simp [fj], by simp [fj]⟩
        · obtain ⟨f, hfS, hz, hf⟩ := hlines χ hχ
          exact ⟨f, Set.mem_insert_of_mem _ hfS, hz, hf⟩
    | @ax L' φ _ hax ih =>
      obtain ⟨S, hS, hlines⟩ := ih
      obtain ⟨f, hf_syn, hf_z, hf_f⟩ := synthesis_fregeAxiom h0 h1 hm1
        (fun j => propUnsatPoly R (Γ j)) T Q hT hQ
        (fun i => by simp [Q])
        (fun i => ⟨by simp [T], by simp [Q, boolAxiom]⟩) hax
      refine ⟨insert f S, ?_, ?_⟩
      · refine (hf_syn.union hS).mono Set.Subset.rfl ?_ ?_
        · simp [Set.singleton_union]
        · simp only [List.map_cons, List.sum_cons]; omega
      · intro χ hχ
        rcases List.mem_cons.1 hχ with rfl | hχ
        · exact ⟨f, Set.mem_insert _ _, hf_z, hf_f⟩
        · obtain ⟨g, hgS, hz, hf⟩ := hlines χ hχ
          exact ⟨g, Set.mem_insert_of_mem _ hgS, hz, hf⟩
    | @mp L' A B _ hA hAB ih =>
      obtain ⟨S, hS, hlines⟩ := ih
      obtain ⟨fA, hfA_S, hfA_z, hfA_f⟩ := hlines A hA
      obtain ⟨fAB, hfAB_S, hfAB_z, hfAB_f⟩ := hlines (Frege.Formula.imp A B) hAB
      let tB : PolyFn (n + m + n) R := fun x => evalTruth (fun i => T i x) B
      let fB : PolyFn (n + m + n) R := fun x => fA x * (1 - tB x) + fAB x
      have hsynB : Synthesis (arithInterpretationWith R C) (baseS ∪ S) {fB} (34 * propSize B) := by
        have htB := synthesis_evalTruth_evalDefect (s := baseS ∪ S)
          (Or.inl h0) (Or.inl h1) (Or.inl hm1)
          T Q (fun i => Or.inl (hT i)) (fun i => Or.inl (hQ i)) B
        have hstep : Synthesis (arithInterpretationWith R C)
            ((baseS ∪ S) ∪ ({tB, fun x => evalDefect (fun i => T i x) (fun i => Q i x) B}))
            {fB} 4 := by
          have hnb := synthesis_arith_one_sub
            (s := (baseS ∪ S) ∪ {tB, fun x => evalDefect (fun i => T i x) (fun i => Q i x) B})
            (Or.inr (Or.inl rfl)) (Or.inl (Or.inl h1)) (Or.inl (Or.inl hm1))
          have hmul := hnb.trans (Synthesis.arith_mul (Or.inl (Or.inl (Or.inr hfA_S))) (Or.inr rfl))
          exact hmul.trans (Synthesis.arith_add (Or.inr rfl)
            (Or.inl (Or.inl (Or.inr hfAB_S))))
        have hpos := propSize_pos B
        exact (htB.trans hstep).mono Set.Subset.rfl Set.Subset.rfl (by omega)
      refine ⟨insert fB S, ?_, ?_⟩
      · refine (hS.comp hsynB).mono Set.Subset.rfl ?_ ?_
        · intro g hg
          rcases hg with rfl | hg
          · exact Or.inr rfl
          · exact Or.inl hg
        · simp only [List.map_cons, List.sum_cons]; omega
      · intro χ hχ
        rcases List.mem_cons.1 hχ with rfl | hχ
        · refine ⟨fB, Set.mem_insert _ _, ?_, ?_⟩
          · simp only [fB, map_add, map_mul, hfA_z, hfAB_z, zero_mul, add_zero]
          · have htB_f : aeval (fullSubst (fun j => propUnsatPoly R (Γ j))) (tB X) =
                propTruthPoly R χ := by
              change (aeval (fullSubst (fun j => propUnsatPoly R (Γ j)))).toRingHom
                (evalTruth (fun i => T i X) χ) = propTruthPoly R χ
              rw [map_evalTruth]
              have hcomp : (aeval (fullSubst (fun j => propUnsatPoly R (Γ j)))).toRingHom ∘
                  (fun i => T i X) = X :=
                funext fun i => by simp [T]
              rw [hcomp]
              rfl
            have hstep : aeval (fullSubst (fun j => propUnsatPoly R (Γ j))) (fB X) =
                propUnsatPoly R A * (1 - propTruthPoly R χ) +
                  propUnsatPoly R (Frege.Formula.imp A χ) := by
              simp only [fB, map_add, map_mul, map_sub, map_one, hfA_f, hfAB_f, htB_f]
            rw [hstep]
            simp only [propUnsatPoly, propTruthPoly, evalTruth]
            ring
        · obtain ⟨g, hgS, hz, hf⟩ := hlines χ hχ
          exact ⟨g, Set.mem_insert_of_mem _ hgS, hz, hf⟩
  obtain ⟨S, hS, hlines⟩ := hind
  obtain ⟨f, hfS, hfz, hff⟩ := hlines ψ hψ
  have htotal : Synthesis (arithInterpretationWith R C) (inputs (n + m + n)) {f}
      (34 * (L.map propSize).sum + 3) := by
    have hcomp := synthesis_arith_base.trans (hS.mono Set.Subset.rfl
      (Set.singleton_subset_iff.mpr hfS) le_rfl)
    exact hcomp.mono Set.Subset.rfl Set.Subset.rfl (by omega)
  obtain ⟨c, hc, hsz⟩ := htotal.exists_circuit_polynomial
  refine ⟨⟨c, ?_, ?_⟩, hsz⟩
  · rw [hc]; exact hfz
  · rw [hc]; exact hff

/-- **Linear-size `IPS` simulation of Frege refutations**: any Frege refutation `L` (containing
`⊥`) from hypotheses `Γ` yields an `IPS.Refutation` of `propUnsatPoly R ∘ Γ` of size at most
`34 * (L.map propSize).sum + 3`. -/
theorem exists_ipsRefutation_of_frege {R : Type*} [CommRing R]
    (Γ : Fin m → Proposition (Fin n)) {L : List (Proposition (Fin n))}
    (hL : Frege.IsProof (List.ofFn Γ) L) (hbot : (⊥ : Proposition (Fin n)) ∈ L) :
    ∃ prf : Refutation (fun j => propUnsatPoly R (Γ j)),
      prf.size ≤ 34 * (L.map propSize).sum + 3 := by
  obtain ⟨prf, hsz⟩ := exists_ipsProof_of_frege (R := R) Γ hL hbot
  exact ⟨⟨prf.circuit, prf.zero_subst, prf.full_subst.trans (propUnsatPoly_falsum R)⟩, hsz⟩

/-! ### Extended Frege and Linear-Size Simulation by IPS -/

namespace ExtendedFrege

/-- Biconditional `(φ → ψ) ∧ (ψ → φ)` in `Cslib.Logic.PL.Proposition`. -/
@[expose] def iffForm {V : Type*} (φ ψ : Proposition V) : Proposition V :=
  .and (.imp φ ψ) (.imp ψ φ)

/-- Lift a formula over `Fin a` to `Fin b` along a variable injection `f : Fin a → Fin b`. -/
@[expose] def lift {a b : ℕ} (f : Fin a → Fin b) (φ : Proposition (Fin a)) : Proposition (Fin b) :=
  φ.subst (fun i => .atom (f i))

@[simp] theorem eval_lift {a b : ℕ} (f : Fin a → Fin b) (φ : Proposition (Fin a))
    (σ : Fin b → Bool) : (lift f φ).eval σ = φ.eval (σ ∘ f) := by
  induction φ with
  | atom i => rfl
  | falsum => rfl
  | and A B ihA ihB =>
    change (Proposition.and (lift f A) (lift f B)).eval σ = _
    simp only [Proposition.eval_and_bool, ihA, ihB]
  | or A B ihA ihB =>
    change (Proposition.or (lift f A) (lift f B)).eval σ = _
    simp only [Proposition.eval_or_bool, ihA, ihB]
  | imp A B ihA ihB =>
    change (Proposition.imp (lift f A) (lift f B)).eval σ = _
    simp only [Proposition.eval_imp_bool, ihA, ihB]

theorem evalTruth_lift {a b : ℕ} {A : Type*} [CommRing A] (f : Fin a → Fin b) (T : Fin b → A)
    (φ : Proposition (Fin a)) : evalTruth T (lift f φ) = evalTruth (T ∘ f) φ := by
  rw [lift, evalTruth_subst]
  rfl

/-- A stratified family of `k` Extended Frege extension definitions over `n` original variables:
the `r`-th extension variable `e_r` is defined by a formula `D r` over the `n` original variables
and the `r` strictly earlier extension variables `e_0, ..., e_{r-1}`. -/
abbrev Definitions (n k : ℕ) : Type :=
  (r : Fin k) → Proposition (Fin (n + r.1))

/-- The `r`-th extension axiom `e_r ↔ D_r` in `Fin (n + k)`. -/
@[expose] def extAxiom {n k : ℕ} (D : Definitions n k) (r : Fin k) :
    Proposition (Fin (n + k)) :=
  iffForm (.atom (Fin.natAdd n r)) (lift (fun i : Fin (n + r.1) => ⟨i.1, by omega⟩) (D r))

/-- The combined hypothesis family for an Extended Frege proof: lifted original hypotheses `Γ`
followed by the `k` extension axioms `e_r ↔ D_r`. -/
@[expose] def hyps {n m k : ℕ} (Γ : Fin m → Proposition (Fin n)) (D : Definitions n k) :
    Fin (m + k) → Proposition (Fin (n + k)) :=
  Fin.append (fun j => lift (Fin.castAdd k) (Γ j)) (extAxiom D)

/-- An **Extended Frege derivation** from `Γ` with extension definitions `D`: a Frege derivation
over `Fin (n + k)` from `hyps Γ D`. -/
@[expose] def IsProof {n m k : ℕ} (Γ : Fin m → Proposition (Fin n)) (D : Definitions n k)
    (L : List (Proposition (Fin (n + k)))) : Prop :=
  Frege.IsProof (List.ofFn (hyps Γ D)) L

/-- Recursively extend a Boolean assignment `σ : Fin n → Bool` to `Fin (n + k) → Bool` so that
every extension variable `e_r` takes the truth value of `D r`. -/
def extendAssign {n : ℕ} :
    {k : ℕ} → Definitions n k → (Fin n → Bool) → Fin (n + k) → Bool
  | 0, _, σ => σ
  | k + 1, D, σ =>
      let prev := extendAssign (fun r : Fin k => D r.castSucc) σ
      Fin.lastCases ((D (Fin.last k)).eval prev) prev

private theorem extendAssign_castAdd {n k : ℕ} (D : Definitions n k) (σ : Fin n → Bool)
    (i : Fin n) : extendAssign D σ (Fin.castAdd k i) = σ i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hcast : Fin.castAdd (k + 1) i = (Fin.castAdd k i).castSucc := by ext; simp
    rw [hcast]
    simp only [extendAssign, Fin.lastCases_castSucc]
    exact ih (fun r => D r.castSucc)

private theorem extendAssign_natAdd {n k : ℕ} (D : Definitions n k) (σ : Fin n → Bool)
    (r : Fin k) :
    extendAssign D σ (Fin.natAdd n r) =
      (D r).eval (fun i : Fin (n + r.1) => extendAssign D σ ⟨i.1, by omega⟩) := by
  induction k with
  | zero => exact r.elim0
  | succ k ih =>
    refine Fin.lastCases ?_ (fun r' => ?_) r
    · have hlast : Fin.natAdd n (Fin.last k) = Fin.last (n + k) := by ext; simp
      rw [hlast]
      simp only [extendAssign]
      refine (Fin.lastCases_last (motive := fun _ => Bool)).trans ?_
      congr 1
      funext i
      have hi : (⟨i.1, by omega⟩ : Fin (n + (k + 1))) = i.castSucc := rfl
      rw [hi, Fin.lastCases_castSucc]
    · have hih := ih (fun s => D s.castSucc) r'
      have hcast : Fin.natAdd n r'.castSucc = (Fin.natAdd n r').castSucc := by ext; simp
      rw [hcast]
      simp only [extendAssign, Fin.lastCases_castSucc]
      rw [hih]
      congr 1
      funext i
      have hi : (⟨i.1, by omega⟩ : Fin (n + (k + 1))) = (⟨i.1, by omega⟩ : Fin (n + k)).castSucc :=
        rfl
      rw [hi, Fin.lastCases_castSucc]

/-- **Soundness of Extended Frege**: if `L` is an Extended Frege derivation from `Γ`, and `σ`
satisfies every hypothesis in `Γ`, then the canonical extension `extendAssign D σ` satisfies every
line in `L`. -/
theorem IsProof.eval {n m k : ℕ} {Γ : Fin m → Proposition (Fin n)} {D : Definitions n k}
    {L : List (Proposition (Fin (n + k)))} (hL : IsProof Γ D L) {σ : Fin n → Bool}
    (hσ : ∀ j : Fin m, (Γ j).eval σ = true) :
    ∀ φ ∈ L, φ.eval (extendAssign D σ) = true := by
  refine Frege.IsProof.eval hL (fun γ hγ => ?_)
  obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hγ
  induction idx using Fin.addCases with
  | left j =>
    simp only [hyps, Fin.append_left, eval_lift]
    have hcomp : extendAssign D σ ∘ Fin.castAdd k = σ := funext (extendAssign_castAdd D σ)
    rw [hcomp]
    exact hσ j
  | right r =>
    simp only [hyps, Fin.append_right, extAxiom, iffForm, Proposition.eval_and_bool,
      Proposition.eval_imp_bool, Proposition.eval_atom_bool, eval_lift]
    have heq := extendAssign_natAdd D σ r
    change (!extendAssign D σ (Fin.natAdd n r) ||
        (D r).eval (fun i : Fin (n + r.1) => extendAssign D σ ⟨i.1, by omega⟩)) &&
      (!(D r).eval (fun i : Fin (n + r.1) => extendAssign D σ ⟨i.1, by omega⟩) ||
        extendAssign D σ (Fin.natAdd n r)) = true
    rw [heq]
    cases (D r).eval (fun i : Fin (n + r.1) => extendAssign D σ ⟨i.1, by omega⟩) <;> rfl

/-- Recursively evaluate the extension polynomials `T_ext : Fin (n + k) → A` and their Boolean
defects `Q_ext : Fin (n + k) → A` from base `(T₀, Q₀ : Fin n → A)` and definitions `D`. -/
private def evalExtPair {n : ℕ} {A : Type*} [CommRing A] (T₀ Q₀ : Fin n → A) :
    {k : ℕ} → Definitions n k → (Fin (n + k) → A) × (Fin (n + k) → A)
  | 0, _ => (T₀, Q₀)
  | k + 1, D =>
      let prev := evalExtPair T₀ Q₀ (fun r : Fin k => D r.castSucc)
      (Fin.lastCases (evalTruth prev.1 (D (Fin.last k))) prev.1,
       Fin.lastCases (evalDefect prev.1 prev.2 (D (Fin.last k))) prev.2)

private theorem map_evalExtPair {n : ℕ} {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (T₀ Q₀ : Fin n → A) {k : ℕ} (D : Definitions n k) :
    (f ∘ (evalExtPair T₀ Q₀ D).1 = (evalExtPair (f ∘ T₀) (f ∘ Q₀) D).1) ∧
    (f ∘ (evalExtPair T₀ Q₀ D).2 = (evalExtPair (f ∘ T₀) (f ∘ Q₀) D).2) := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun r => D r.castSucc)
    constructor
    · funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [evalExtPair, Function.comp_apply, Fin.lastCases_last, map_evalTruth, ih1]
      · simp only [evalExtPair, Function.comp_apply, Fin.lastCases_castSucc]
        exact congrFun ih1 j
    · funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [evalExtPair, Function.comp_apply, Fin.lastCases_last, map_evalDefect, ih1, ih2]
      · simp only [evalExtPair, Function.comp_apply, Fin.lastCases_castSucc]
        exact congrFun ih2 j

private theorem evalExtPair_castAdd {n k : ℕ} {A : Type*} [CommRing A]
    (T₀ Q₀ : Fin n → A) (D : Definitions n k) (i : Fin n) :
    (evalExtPair T₀ Q₀ D).1 (Fin.castAdd k i) = T₀ i ∧
    (evalExtPair T₀ Q₀ D).2 (Fin.castAdd k i) = Q₀ i := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (fun r => D r.castSucc)
    have hcast : Fin.castAdd (k + 1) i = (Fin.castAdd k i).castSucc := by ext; simp
    rw [hcast]
    exact ⟨by simpa only [evalExtPair, Fin.lastCases_castSucc] using h1,
           by simpa only [evalExtPair, Fin.lastCases_castSucc] using h2⟩

private theorem evalExtPair_natAdd {n k : ℕ} {A : Type*} [CommRing A]
    (T₀ Q₀ : Fin n → A) (D : Definitions n k) (r : Fin k) :
    (evalExtPair T₀ Q₀ D).1 (Fin.natAdd n r) =
      evalTruth (fun i : Fin (n + r.1) => (evalExtPair T₀ Q₀ D).1 ⟨i.1, by omega⟩) (D r) ∧
    (evalExtPair T₀ Q₀ D).2 (Fin.natAdd n r) =
      evalDefect (fun i : Fin (n + r.1) => (evalExtPair T₀ Q₀ D).1 ⟨i.1, by omega⟩)
        (fun i : Fin (n + r.1) => (evalExtPair T₀ Q₀ D).2 ⟨i.1, by omega⟩) (D r) := by
  induction k with
  | zero => exact r.elim0
  | succ k ih =>
    refine Fin.lastCases ?_ (fun r' => ?_) r
    · have hlast : Fin.natAdd n (Fin.last k) = Fin.last (n + k) := by ext; simp
      rw [hlast]
      constructor
      · simp only [evalExtPair]
        refine (Fin.lastCases_last (motive := fun _ => A)).trans ?_
        congr 1
        funext i
        have hi : (⟨i.1, by omega⟩ : Fin (n + (k + 1))) = i.castSucc := rfl
        rw [hi, Fin.lastCases_castSucc]
      · simp only [evalExtPair]
        refine (Fin.lastCases_last (motive := fun _ => A)).trans ?_
        congr 1 <;> funext i <;>
          exact (Fin.lastCases_castSucc (motive := fun _ => A) (i := i)).symm
    · obtain ⟨h1, h2⟩ := ih (fun s => D s.castSucc) r'
      have hcast : Fin.natAdd n r'.castSucc = (Fin.natAdd n r').castSucc := by ext; simp
      rw [hcast]
      constructor
      · simp only [evalExtPair, Fin.lastCases_castSucc]
        rw [h1]
        congr 1
        funext i
        have hi : (⟨i.1, by omega⟩ : Fin (n + (k + 1))) =
            (⟨i.1, by omega⟩ : Fin (n + k)).castSucc := rfl
        rw [hi, Fin.lastCases_castSucc]
      · simp only [evalExtPair, Fin.lastCases_castSucc]
        rw [h2]
        congr 1 <;> funext i
        · have hi : (⟨i.1, by omega⟩ : Fin (n + (k + 1))) =
              (⟨i.1, by omega⟩ : Fin (n + k)).castSucc := rfl
          rw [hi, Fin.lastCases_castSucc]
        · have hi : (⟨i.1, by omega⟩ : Fin (n + (k + 1))) =
              (⟨i.1, by omega⟩ : Fin (n + k)).castSucc := rfl
          rw [hi, Fin.lastCases_castSucc]

private theorem evalExtPair_second_zero {n k : ℕ} {A : Type*} [CommRing A]
    (T₀ : Fin n → A) (D : Definitions n k) : (evalExtPair T₀ 0 D).2 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [evalExtPair, Fin.lastCases_last, ih, Pi.zero_apply]
      exact evalDefect_zero _ _ (fun _ => rfl) _
    · simp only [evalExtPair, Fin.lastCases_castSucc, ih, Pi.zero_apply]

private theorem evalExtPair_second_sq_sub {n k : ℕ} {A : Type*} [CommRing A]
    (T₀ : Fin n → A) (D : Definitions n k) (i : Fin (n + k)) :
    (evalExtPair T₀ (fun j => T₀ j ^ 2 - T₀ j) D).2 i =
      (evalExtPair T₀ (fun j => T₀ j ^ 2 - T₀ j) D).1 i ^ 2 -
        (evalExtPair T₀ (fun j => T₀ j ^ 2 - T₀ j) D).1 i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [evalExtPair, Fin.lastCases_last]
      exact evalDefect_sq_sub _ _ (ih (fun r => D r.castSucc)) _
    · simp only [evalExtPair, Fin.lastCases_castSucc]
      exact ih (fun r => D r.castSucc) j

private theorem synthesis_evalExtPair {R : Type*} [CommRing R] {N n : ℕ}
    {s : Set (PolyFn N R)}
    (h0 : (fun _ => (0 : MvPolynomial (Fin N) R)) ∈ s)
    (h1 : (fun _ => (1 : MvPolynomial (Fin N) R)) ∈ s)
    (hm1 : (fun _ => (C (-1 : R) : MvPolynomial (Fin N) R)) ∈ s)
    (T₀ Q₀ : Fin n → PolyFn N R) (hT₀ : ∀ i, T₀ i ∈ s) (hQ₀ : ∀ i, Q₀ i ∈ s)
    {k : ℕ} (D : Definitions n k) :
    Synthesis (arithInterpretationWith R C) s
      ((Set.range fun i : Fin (n + k) => fun x =>
          (evalExtPair (fun j => T₀ j x) (fun j => Q₀ j x) D).1 i) ∪
       (Set.range fun i : Fin (n + k) => fun x =>
          (evalExtPair (fun j => T₀ j x) (fun j => Q₀ j x) D).2 i))
      (12 * ∑ r : Fin k, propSize (D r)) := by
  induction k with
  | zero =>
    refine (Synthesis.of_subset ?_).mono Set.Subset.rfl Set.Subset.rfl (by simp)
    rintro f (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact hT₀ i
    · exact hQ₀ i
  | succ k ih =>
    let D' : Definitions n k := fun r => D r.castSucc
    have hprev := ih D'
    let Tprev : Fin (n + k) → PolyFn N R :=
      fun i x => (evalExtPair (fun j => T₀ j x) (fun j => Q₀ j x) D').1 i
    let Qprev : Fin (n + k) → PolyFn N R :=
      fun i x => (evalExtPair (fun j => T₀ j x) (fun j => Q₀ j x) D').2 i
    have hstep := synthesis_evalTruth_evalDefect
      (s := s ∪ (Set.range Tprev ∪ Set.range Qprev))
      (Or.inl h0) (Or.inl h1) (Or.inl hm1) Tprev Qprev
      (fun i => Or.inr (Or.inl ⟨i, rfl⟩)) (fun i => Or.inr (Or.inr ⟨i, rfl⟩)) (D (Fin.last k))
    refine (hprev.comp hstep).mono Set.Subset.rfl ?_ ?_
    · rintro f (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · exact Or.inr (Or.inl (by funext x; simp [evalExtPair, Tprev, D']))
        · exact Or.inl (Or.inl ⟨j, by funext x; simp [evalExtPair, D']⟩)
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · exact Or.inr (Or.inr (by funext x; simp [evalExtPair, Tprev, Qprev, D']))
        · exact Or.inl (Or.inr ⟨j, by funext x; simp [evalExtPair, D']⟩)
    · rw [Fin.sum_univ_castSucc, Nat.mul_add]

/-- **Linear-size `IPS` simulation of Extended Frege proofs**: over any commutative ring `R`, an
Extended Frege proof `L` using `k` stratified extension definitions `D` deriving a lifted formula
`lift (Fin.castAdd k) ψ` from `Γ` translates into an `IPS` proof of `propUnsatPoly R ψ` over the
original `n` variables alone, of circuit size at most
`34 * (L.map propSize).sum + 12 * (∑ r, propSize (D r)) + 4 * k + 8`. -/
theorem exists_ipsProof {R : Type*} [CommRing R] {n m k : ℕ}
    (Γ : Fin m → Proposition (Fin n)) (D : Definitions n k)
    {L : List (Proposition (Fin (n + k)))} (hL : IsProof Γ D L)
    {ψ : Proposition (Fin n)} (hψ : lift (Fin.castAdd k) ψ ∈ L) :
    ∃ prf : Proof (fun j => propUnsatPoly R (Γ j)) (propUnsatPoly R ψ),
      prf.size ≤ 34 * (L.map propSize).sum + 12 * (∑ r : Fin k, propSize (D r)) + 4 * k + 8 := by
  obtain ⟨prfEF, hszEF⟩ := exists_ipsProof_of_frege (R := R) (hyps Γ D) hL hψ
  let T₀ : Fin n → PolyFn (n + m + n) R := fun i x => x (varIdx i)
  let Q₀ : Fin n → PolyFn (n + m + n) R := fun i x => x (boolIdx i)
  let T_all : Fin (n + k) → PolyFn (n + m + n) R :=
    fun i x => (evalExtPair (fun j => T₀ j x) (fun j => Q₀ j x) D).1 i
  let Q_all : Fin (n + k) → PolyFn (n + m + n) R :=
    fun i x => (evalExtPair (fun j => T₀ j x) (fun j => Q₀ j x) D).2 i
  let Y_all : Fin (m + k) → PolyFn (n + m + n) R :=
    Fin.append (fun j x => x (eqIdx j))
      (fun r x => (C (-2 : R) - Q_all (Fin.natAdd n r) x) * Q_all (Fin.natAdd n r) x)
  let outFn : Fin ((n + k) + (m + k) + (n + k)) → PolyFn (n + m + n) R :=
    Fin.append (Fin.append T_all Y_all) Q_all
  have hbase_syn : Synthesis (arithInterpretationWith R C) (inputs (n + m + n))
      {(fun _ => (0 : MvPolynomial (Fin (n + m + n)) R)),
       (fun _ => (1 : MvPolynomial (Fin (n + m + n)) R)),
       (fun _ => (C (-1 : R) : MvPolynomial (Fin (n + m + n)) R)),
       (fun _ => (C (-2 : R) : MvPolynomial (Fin (n + m + n)) R))} 4 := by
    have hm2 : Synthesis (arithInterpretationWith R C) (inputs (n + m + n))
        {fun _ : Fin (n + m + n) → MvPolynomial (Fin (n + m + n)) R =>
          (C (-2 : R) : MvPolynomial (Fin (n + m + n)) R)} 1 :=
      Synthesis.arith_const (R := MvPolynomial (Fin (n + m + n)) R) (constant := C) (-2 : R)
    refine (synthesis_arith_base.union hm2).mono Set.Subset.rfl ?_ (by omega)
    intro f hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr rfl))
    · exact Or.inr rfl
  let s1 : Set (PolyFn (n + m + n) R) :=
    inputs (n + m + n) ∪
      {(fun _ => (0 : MvPolynomial (Fin (n + m + n)) R)),
       (fun _ => (1 : MvPolynomial (Fin (n + m + n)) R)),
       (fun _ => (C (-1 : R) : MvPolynomial (Fin (n + m + n)) R)),
       (fun _ => (C (-2 : R) : MvPolynomial (Fin (n + m + n)) R))}
  have hext_syn : Synthesis (arithInterpretationWith R C) s1
      (Set.range T_all ∪ Set.range Q_all) (12 * ∑ r : Fin k, propSize (D r)) :=
    synthesis_evalExtPair (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) T₀ Q₀
      (fun i => Or.inl ⟨varIdx i, rfl⟩) (fun i => Or.inl ⟨boolIdx i, rfl⟩) D
  let s2 : Set (PolyFn (n + m + n) R) := s1 ∪ (Set.range T_all ∪ Set.range Q_all)
  have hextAx_syn : Synthesis (arithInterpretationWith R C) s2
      (Set.range fun r : Fin k => fun x =>
        (C (-2 : R) - Q_all (Fin.natAdd n r) x) * Q_all (Fin.natAdd n r) x) (4 * k) := by
    have hfam := Synthesis.family (I := arithInterpretationWith R C) (s := s2)
      (fun r : Fin k => fun x =>
        (C (-2 : R) - Q_all (Fin.natAdd n r) x) * Q_all (Fin.natAdd n r) x)
      (fun _ => 3) fun r => by
        have hq : Q_all (Fin.natAdd n r) ∈ s2 := Or.inr (Or.inr ⟨Fin.natAdd n r, rfl⟩)
        have hm2 : (fun _ => (C (-2 : R) : MvPolynomial (Fin (n + m + n)) R)) ∈ s2 :=
          Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        have hm1 : (fun _ => (C (-1 : R) : MvPolynomial (Fin (n + m + n)) R)) ∈ s2 :=
          Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        exact (synthesis_arith_sub hm2 hq hm1).trans
          (Synthesis.arith_mul (Or.inr rfl) (Or.inl hq))
    refine hfam.mono Set.Subset.rfl Set.Subset.rfl ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have hout_syn : Synthesis (arithInterpretationWith R C) (inputs (n + m + n))
      (Set.range outFn) (4 + (12 * ∑ r : Fin k, propSize (D r) + 4 * k)) := by
    have hstep0 : Synthesis (arithInterpretationWith R C) (inputs (n + m + n))
        (inputs (n + m + n) ∪ ((Set.range T_all ∪ Set.range Q_all) ∪
          Set.range fun r : Fin k => fun x =>
            (C (-2 : R) - Q_all (Fin.natAdd n r) x) * Q_all (Fin.natAdd n r) x))
        (4 + (12 * ∑ r : Fin k, propSize (D r) + 4 * k)) := by
      have hall := (Synthesis.of_subset (I := arithInterpretationWith R C)
        (Set.Subset.refl (inputs (n + m + n)))).union
        (hbase_syn.trans (hext_syn.comp hextAx_syn))
      simpa only [zero_add] using hall
    refine hstep0.mono Set.Subset.rfl ?_ le_rfl
    rintro f ⟨idx, rfl⟩
    induction idx using Fin.addCases with
    | left idx' =>
      induction idx' using Fin.addCases with
      | left i => exact Or.inr (Or.inl (Or.inl ⟨i, by funext x; simp [outFn]⟩))
      | right j =>
        induction j using Fin.addCases with
        | left j₀ => exact Or.inl ⟨eqIdx j₀, by funext x; simp [outFn, Y_all]⟩
        | right r => exact Or.inr (Or.inr ⟨r, by funext x; simp [outFn, Y_all]⟩)
    | right i => exact Or.inr (Or.inl (Or.inr ⟨i, by funext x; simp [outFn]⟩))
  obtain ⟨E, hE_comp, hE_sz⟩ := hout_syn.exists_circuit_outputs
  let c : Circuit (arithSignature R) (n + m + n) 1 := prfEF.circuit.comp E
  have hc_poly : c.polynomial 0 = aeval (fun idx => outFn idx X) (prfEF.circuit.polynomial 0) := by
    rw [Circuit.polynomial, Circuit.eval_comp, ← Circuit.aeval_polynomial_mvPolynomial, hE_comp X]
  have hcomp_eval : ∀ s : Fin (n + m + n) → MvPolynomial (Fin n) R,
      aeval s (c.polynomial 0) =
        aeval (fun idx => aeval s (outFn idx X)) (prfEF.circuit.polynomial 0) := by
    intro s
    rw [hc_poly, aeval_comp_aeval]
  let T_eval : Fin (n + k) → MvPolynomial (Fin n) R :=
    (evalExtPair (X : Fin n → MvPolynomial (Fin n) R) (boolAxiom (R := R)) D).1
  refine ⟨⟨c, ?_, ?_⟩, ?_⟩
  · let T_z : Fin (n + k) → MvPolynomial (Fin n) R :=
      (evalExtPair (X : Fin n → MvPolynomial (Fin n) R) 0 D).1
    have hmapZ := map_evalExtPair (aeval (zeroSubst n m R)).toRingHom
      (fun j => T₀ j X) (fun j => Q₀ j X) D
    have hT0z : (aeval (zeroSubst n m R)).toRingHom ∘ (fun j => T₀ j X) = X :=
      funext fun i => by simp [T₀]
    have hQ0z : (aeval (zeroSubst n m R)).toRingHom ∘ (fun j => Q₀ j X) = 0 :=
      funext fun i => by simp [Q₀]
    rw [hT0z, hQ0z] at hmapZ
    have hQz : ∀ i, aeval (zeroSubst n m R) (Q_all i X) = 0 := fun i => by
      have h := congrFun hmapZ.2 i
      simpa only [Q_all, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        evalExtPair_second_zero, Pi.zero_apply] using h
    have hTz : ∀ i, aeval (zeroSubst n m R) (T_all i X) = T_z i := fun i =>
      congrFun hmapZ.1 i
    have hfunZ : (fun idx => aeval (zeroSubst n m R) (outFn idx X)) =
        fun idx => aeval T_z (zeroSubst (n + k) (m + k) R idx) := by
      funext idx
      induction idx using Fin.addCases with
      | left idx' =>
        induction idx' using Fin.addCases with
        | left i =>
          simp only [outFn, Fin.append_left, hTz]
          have hzs : zeroSubst (n + k) (m + k) R (Fin.castAdd (n + k) (Fin.castAdd (m + k) i)) =
              X i := zeroSubst_varIdx i
          rw [hzs, aeval_X]
        | right j =>
          have hzs : zeroSubst (n + k) (m + k) R (Fin.castAdd (n + k) (Fin.natAdd (n + k) j)) =
              0 := zeroSubst_eqIdx j
          rw [hzs, map_zero]
          induction j using Fin.addCases with
          | left j₀ =>
            simp only [outFn, Y_all, Fin.append_left, Fin.append_right, aeval_X, zeroSubst_eqIdx]
          | right r =>
            simp only [outFn, Y_all, Fin.append_left, Fin.append_right, map_mul, hQz, mul_zero]
      | right i =>
        have hzs : zeroSubst (n + k) (m + k) R (Fin.natAdd (n + k + (m + k)) i) = 0 :=
          zeroSubst_boolIdx i
        rw [hzs, map_zero]
        simp only [outFn, Fin.append_right, hQz]
    rw [hcomp_eval, hfunZ, ← aeval_comp_aeval, prfEF.zero_subst, map_zero]
  · let F_orig : Fin m → MvPolynomial (Fin n) R := fun j => propUnsatPoly R (Γ j)
    let F_EF : Fin (m + k) → MvPolynomial (Fin (n + k)) R := fun j => propUnsatPoly R (hyps Γ D j)
    have hmapF := map_evalExtPair (aeval (fullSubst F_orig)).toRingHom
      (fun j => T₀ j X) (fun j => Q₀ j X) D
    have hT0f : (aeval (fullSubst F_orig)).toRingHom ∘ (fun j => T₀ j X) = X :=
      funext fun i => by simp [T₀]
    have hQ0f : (aeval (fullSubst F_orig)).toRingHom ∘ (fun j => Q₀ j X) = boolAxiom :=
      funext fun i => by simp [Q₀]
    rw [hT0f, hQ0f] at hmapF
    have hTf : ∀ i, aeval (fullSubst F_orig) (T_all i X) = T_eval i := fun i =>
      congrFun hmapF.1 i
    have hQf : ∀ i, aeval (fullSubst F_orig) (Q_all i X) = T_eval i ^ 2 - T_eval i := fun i => by
      have h : aeval (fullSubst F_orig) (Q_all i X) =
          (evalExtPair (X : Fin n → MvPolynomial (Fin n) R) (boolAxiom (R := R)) D).2 i :=
        congrFun hmapF.2 i
      have hsq := evalExtPair_second_sq_sub (X : Fin n → MvPolynomial (Fin n) R) D i
      have hax : (fun j : Fin n => (X j : MvPolynomial (Fin n) R) ^ 2 - X j) =
          boolAxiom (σ := Fin n) (R := R) := rfl
      rw [hax] at hsq
      exact h.trans hsq
    have hfunF : (fun idx => aeval (fullSubst F_orig) (outFn idx X)) =
        fun idx => aeval T_eval (fullSubst F_EF idx) := by
      funext idx
      induction idx using Fin.addCases with
      | left idx' =>
        induction idx' using Fin.addCases with
        | left i =>
          have hfs : fullSubst F_EF (Fin.castAdd (n + k) (Fin.castAdd (m + k) i)) = X i :=
            fullSubst_varIdx F_EF i
          rw [hfs, aeval_X]
          simp only [outFn, Fin.append_left, hTf]
        | right j =>
          have hfs : fullSubst F_EF (Fin.castAdd (n + k) (Fin.natAdd (n + k) j)) = F_EF j :=
            fullSubst_eqIdx F_EF j
          rw [hfs]
          induction j using Fin.addCases with
          | left j₀ =>
            simp only [outFn, Y_all, Fin.append_left, Fin.append_right, aeval_X, fullSubst_eqIdx,
              F_EF, hyps, propUnsatPoly, propTruthPoly, map_sub, map_one]
            rw [show (aeval T_eval) (evalTruth X (lift (Fin.castAdd k) (Γ j₀))) =
                (aeval T_eval).toRingHom (evalTruth X (lift (Fin.castAdd k) (Γ j₀))) from rfl,
              map_evalTruth, evalTruth_lift]
            have hcomp : ((aeval T_eval).toRingHom ∘
                (X : Fin (n + k) → MvPolynomial (Fin (n + k)) R)) ∘ Fin.castAdd k =
                (X : Fin n → MvPolynomial (Fin n) R) :=
              funext fun i => by
                simp only [Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
                exact (evalExtPair_castAdd X (boolAxiom (R := R)) D i).1
            rw [hcomp]
            rfl
          | right r =>
            simp only [outFn, Y_all, Fin.append_left, Fin.append_right, map_mul, map_sub, aeval_C,
              algebraMap_eq, hQf, F_EF, hyps, extAxiom, iffForm, propUnsatPoly,
              propTruthPoly, map_one]
            rw [show (aeval T_eval) (evalTruth X (.and (.imp (.atom (Fin.natAdd n r)) _)
                (.imp _ (.atom (Fin.natAdd n r))))) =
                (aeval T_eval).toRingHom (evalTruth X (.and (.imp (.atom (Fin.natAdd n r)) _)
                  (.imp _ (.atom (Fin.natAdd n r))))) from rfl, map_evalTruth]
            have hT_comp :
                (aeval T_eval).toRingHom ∘ (X : Fin (n + k) → MvPolynomial (Fin (n + k)) R) =
                T_eval := funext fun i => by simp
            rw [hT_comp]
            simp only [evalTruth, evalTruth_lift]
            have hDr : evalTruth (T_eval ∘ fun i : Fin (n + r.1) => (⟨i.1, by omega⟩ : Fin (n + k)))
                (D r) = T_eval (Fin.natAdd n r) :=
              (evalExtPair_natAdd X (boolAxiom (R := R)) D r).1.symm
            rw [hDr]
            have hm2 : C (-2 : R) = (-2 : MvPolynomial (Fin n) R) := by
              rw [map_neg, map_ofNat]
            rw [hm2]
            ring
      | right i =>
        have hfs : fullSubst F_EF (Fin.natAdd (n + k + (m + k)) i) = boolAxiom i :=
          fullSubst_boolIdx F_EF i
        rw [hfs]
        simp only [outFn, Fin.append_right, hQf, boolAxiom, map_sub, map_pow, aeval_X]
    rw [hcomp_eval, hfunF, ← aeval_comp_aeval, prfEF.full_subst]
    simp only [propUnsatPoly, propTruthPoly, map_sub, map_one]
    rw [show (aeval T_eval) (evalTruth X (lift (Fin.castAdd k) ψ)) =
        (aeval T_eval).toRingHom (evalTruth X (lift (Fin.castAdd k) ψ)) from rfl,
      map_evalTruth, evalTruth_lift]
    have hcomp : ((aeval T_eval).toRingHom ∘
        (X : Fin (n + k) → MvPolynomial (Fin (n + k)) R)) ∘ Fin.castAdd k =
        (X : Fin n → MvPolynomial (Fin n) R) :=
      funext fun i => by
        simp only [Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
        exact (evalExtPair_castAdd X (boolAxiom (R := R)) D i).1
    rw [hcomp]
  · change (prfEF.circuit.comp E).size ≤ _
    rw [Circuit.size_comp]
    change E.size + prfEF.size ≤ _
    omega

/-- **Linear-size `IPS` simulation of Extended Frege refutations**: any Extended Frege refutation
`L` (containing `⊥`) from `Γ` with extension definitions `D` yields an `IPS.Refutation` of
`propUnsatPoly R ∘ Γ` over the original `n` variables, of size at most
`34 * (L.map propSize).sum + 12 * (∑ r, propSize (D r)) + 4 * k + 8`. -/
theorem exists_ipsRefutation {R : Type*} [CommRing R] {n m k : ℕ}
    (Γ : Fin m → Proposition (Fin n)) (D : Definitions n k)
    {L : List (Proposition (Fin (n + k)))} (hL : IsProof Γ D L)
    (hbot : (⊥ : Proposition (Fin (n + k))) ∈ L) :
    ∃ prf : Refutation (fun j => propUnsatPoly R (Γ j)),
      prf.size ≤ 34 * (L.map propSize).sum + 12 * (∑ r : Fin k, propSize (D r)) + 4 * k + 8 := by
  have hbot_lift : lift (Fin.castAdd k) (⊥ : Proposition (Fin n)) = ⊥ := rfl
  obtain ⟨prf, hsz⟩ := exists_ipsProof (R := R) Γ D hL (hbot_lift.symm ▸ hbot)
  exact ⟨⟨prf.circuit, prf.zero_subst, prf.full_subst.trans (propUnsatPoly_falsum R)⟩, hsz⟩

/-- Non-vacuity witness for Extended Frege → `IPS` simulation: an explicit Extended Frege
refutation of `Γ = [atom 0, ¬atom 0]` introducing an extension variable `e_0 ↔ atom 0`, simulated
by an `IPS.Refutation` over `Fin 1`. -/
theorem unitContradiction_extendedFrege_ipsRefutation (R : Type*) [CommRing R] :
    ∃ prf : Refutation (fun j : Fin 2 =>
        propUnsatPoly R (![Proposition.atom (0 : Fin 1), Proposition.neg (.atom 0)] j)),
      prf.size ≤ 1000 := by
  let Γ : Fin 2 → Proposition (Fin 1) := ![.atom 0, Proposition.neg (.atom 0)]
  let D : Definitions 1 1 := fun _ => .atom 0
  let L : List (Proposition (Fin (1 + 1))) :=
    [⊥, Proposition.neg (.atom 0), .atom 0]
  have hL : IsProof Γ D L := by
    have h0 : (.atom (0 : Fin 2)) ∈ List.ofFn (hyps Γ D) := by
      refine List.mem_ofFn.mpr ⟨Fin.castAdd 1 (0 : Fin 2), ?_⟩
      rfl
    have h1 : Proposition.neg (.atom (0 : Fin 2)) ∈ List.ofFn (hyps Γ D) := by
      refine List.mem_ofFn.mpr ⟨Fin.castAdd 1 (1 : Fin 2), ?_⟩
      rfl
    exact ((Frege.IsProof.nil.hyp h0).hyp h1).mp (φ := .atom 0) (by simp) (by simp)
  obtain ⟨prf, hsz⟩ := exists_ipsRefutation (R := R) Γ D hL (by simp [L])
  refine ⟨prf, hsz.trans ?_⟩
  norm_num [L, D, propSize, Proposition.neg]

end ExtendedFrege

end FregeSimulation

/-! ## : Circuit Lower Bounds, Obstructions, Symmetry, and Barriers -/

section AlgebraicLowerBounds

open Finset

/-! ### Telescoping Identity and Unconditional VNP Certificates for Unsatisfiable CNFs -/

/-- General algebraic telescoping identity
`∑_{j < m} (∏_{r < j} (1 - a_r)) * a_j = 1 - ∏_{j < m} (1 - a_j)` in any commutative ring `A`. -/
theorem sum_telescoping_one_sub_prod {A : Type*} [CommRing A] :
    ∀ (m : ℕ) (a : Fin m → A),
      (∑ j : Fin m, (∏ r ∈ Finset.univ.filter (fun r : Fin m => r.1 < j.1), (1 - a r)) * a j) =
        1 - ∏ j : Fin m, (1 - a j) := by
  intro m
  induction m with
  | zero =>
    intro a
    simp
  | succ m ih =>
    intro a
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have hinit :
        (∑ i : Fin m,
          (∏ r ∈ Finset.univ.filter (fun r : Fin (m + 1) => r.1 < (Fin.castSucc i).1),
            (1 - a r)) * a (Fin.castSucc i)) =
        ∑ i : Fin m,
          (∏ r ∈ Finset.univ.filter (fun r : Fin m => r.1 < i.1),
            (1 - a (Fin.castSucc r))) * a (Fin.castSucc i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      have hmap :
          (Finset.univ.filter (fun r : Fin (m + 1) => r.1 < (Fin.castSucc i).1)) =
            (Finset.univ.filter (fun r : Fin m => r.1 < i.1)).map
              ⟨Fin.castSucc, Fin.castSucc_injective m⟩ := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Finset.mem_map]
        constructor
        · intro hr
          exact ⟨⟨r.1, Nat.lt_trans hr i.2⟩, hr, Fin.ext rfl⟩
        · rintro ⟨s, hs, rfl⟩
          exact hs
      rw [hmap, Finset.prod_map]
      rfl
    have hlast :
        (∏ r ∈ Finset.univ.filter (fun r : Fin (m + 1) => r.1 < (Fin.last m).1), (1 - a r)) =
          ∏ i : Fin m, (1 - a (Fin.castSucc i)) := by
      have hmap :
          (Finset.univ.filter (fun r : Fin (m + 1) => r.1 < (Fin.last m).1)) =
            (Finset.univ : Finset (Fin m)).map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last, Finset.mem_map]
        constructor
        · intro hr
          exact ⟨⟨r.1, hr⟩, Fin.ext rfl⟩
        · rintro ⟨s, rfl⟩
          exact s.2
      rw [hmap, Finset.prod_map]
      rfl
    rw [hinit, ih (fun i => a (Fin.castSucc i)), hlast]
    ring

/-- Indicator polynomials over `{0, 1}^n` sum to `1` in any commutative ring. -/
theorem sum_indicatorPoly_eq_one (n : ℕ) (R : Type*) [CommRing R] :
    (∑ e : Fin n → Bool, (indicatorPoly e : MvPolynomial (Fin n) R)) = 1 := by
  have h1 : (1 : MvPolynomial (Fin n) R) ∈ restrictDegree (Fin n) R 1 := by
    rw [← C_1]
    exact (mem_restrictDegree _ _ _).mpr fun s hs _ => by
      have hs0 : s = 0 := by
        by_contra hne
        exact mem_support_iff.mp hs (by rw [coeff_C, ite_eq_right fun h => hne h.symm])
      subst hs0
      simp
  have hml := eq_multilinearExtension_of_mem_restrictDegree h1
  simpa only [multilinearExtension, map_one, C_1, one_mul] using hml.symm

/-- Maximum clause length (width) of a CNF formula. -/
@[expose] def maxClauseWidth {V : Type*} (φ : CNF V) : ℕ :=
  φ.foldr (fun c acc => max c.length acc) 0

theorem length_le_maxClauseWidth {V : Type*} {φ : CNF V} {c : Clause V} (hc : c ∈ φ) :
    c.length ≤ maxClauseWidth φ := by
  induction φ with
  | nil => cases hc
  | cons hd tl ih =>
    simp only [maxClauseWidth, List.foldr_cons]
    rcases List.mem_cons.mp hc with rfl | htl
    · exact le_max_left _ _
    · exact (ih htl).trans (le_max_right _ _)

theorem get_length_le_maxClauseWidth {V : Type*} (φ : CNF V) (j : Fin φ.length) :
    (φ.get j).length ≤ maxClauseWidth φ :=
  length_le_maxClauseWidth (List.get_mem φ j)

/-- A family of CNF formulas indexed by a size parameter `k`. -/
structure CNFFamily where
  /-- Number of propositional variables at index `k`. -/
  numVars : ℕ → ℕ
  /-- The CNF formula at index `k`. -/
  formula (k : ℕ) : CNF (Fin (numVars k))

/-- A CNF family is polynomially bounded when its variable count, clause count, and maximum clause
width are all polynomially bounded in the index parameter. -/
@[expose] def CNFFamily.IsPBounded (F : CNFFamily) : Prop :=
  PolynomiallyBounded F.numVars ∧
    PolynomiallyBounded (fun k => (F.formula k).length) ∧
    PolynomiallyBounded (fun k => maxClauseWidth (F.formula k))

section CNFWitness

variable {A : Type*} [CommRing A] {n : ℕ}

private def indFactor (xi ai : A) : A :=
  ai * xi + (1 - ai) * (1 - xi)

private def indProd (x a : Fin n → A) : A :=
  ∏ i : Fin n, indFactor (x i) (a i)

private def indSkip (x a : Fin n → A) (i : Fin n) : A :=
  ∏ k ∈ Finset.univ.erase i, indFactor (x k) (a k)

private def litViol (v : Fin n → A) (l : Literal (Fin n)) : A :=
  if l.2 then 1 - v l.1 else v l.1

private def litDiffCoeff (ai : A) (pol : Bool) : A :=
  if pol then (ai + ai) - 1 else 1 - (ai + ai)

private def clauseViol (v : Fin n → A) : Clause (Fin n) → A
  | [] => 1
  | l :: c => litViol v l * clauseViol v c

private def clauseDiff (x z a : Fin n → A) : Clause (Fin n) → A
  | [] => 0
  | l :: c =>
    indSkip x a l.1 * litDiffCoeff (a l.1) l.2 * z l.1 * clauseViol a c +
      litViol x l * clauseDiff x z a c

private def cnfPrefixSel (a : Fin n → A) (φ : CNF (Fin n)) (j : Fin φ.length) : A :=
  ∏ r ∈ Finset.univ.filter (fun r : Fin φ.length => r.1 < j.1),
    (1 - clauseViol a (φ.get r))

private def cnfWitnessEval (φ : CNF (Fin n)) (x : Fin n → A) (y : Fin φ.length → A)
    (z a : Fin n → A) : A :=
  ∑ j : Fin φ.length,
    cnfPrefixSel a φ j * (indProd x a * y j + clauseDiff x z a (φ.get j))

private theorem indProd_eq_mul_indSkip (x a : Fin n → A) (i : Fin n) :
    indProd x a = indFactor (x i) (a i) * indSkip x a i := by
  unfold indProd indSkip
  exact (Finset.mul_prod_erase Finset.univ
    (fun k => indFactor (x k) (a k)) (Finset.mem_univ i)).symm

private theorem indFactor_mul_litViol_sub {x a : Fin n → A} (l : Literal (Fin n))
    (ha : a l.1 = 0 ∨ a l.1 = 1) :
    indFactor (x l.1) (a l.1) * (litViol a l - litViol x l) =
      litDiffCoeff (a l.1) l.2 * (x l.1 ^ 2 - x l.1) := by
  rcases l with ⟨i, pol⟩
  rcases ha with h | h <;> cases pol <;>
    simp only [indFactor, litViol, litDiffCoeff, h, Bool.false_eq_true, ↓reduceIte] <;> ring

private theorem indProd_mul_litViol_sub {x a : Fin n → A} (l : Literal (Fin n))
    (ha : a l.1 = 0 ∨ a l.1 = 1) :
    indProd x a * (litViol a l - litViol x l) =
      indSkip x a l.1 * litDiffCoeff (a l.1) l.2 * (x l.1 ^ 2 - x l.1) := by
  rw [indProd_eq_mul_indSkip x a l.1, mul_comm (indFactor (x l.1) (a l.1)), mul_assoc,
    indFactor_mul_litViol_sub l ha, mul_assoc]

private theorem clauseDiff_zero (x a : Fin n → A) (c : Clause (Fin n)) :
    clauseDiff x 0 a c = 0 := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    simp only [clauseDiff, Pi.zero_apply, mul_zero, zero_mul, ih, add_zero]

private theorem clauseDiff_sq_sub {x a : Fin n → A} (ha : ∀ i, a i = 0 ∨ a i = 1)
    (c : Clause (Fin n)) :
    clauseDiff x (fun i => x i ^ 2 - x i) a c =
      indProd x a * (clauseViol a c - clauseViol x c) := by
  induction c with
  | nil =>
    simp only [clauseDiff, clauseViol, sub_self, mul_zero]
  | cons l c ih =>
    simp only [clauseDiff, clauseViol, ih]
    rw [← indProd_mul_litViol_sub l (ha l.1)]
    ring

private theorem map_indFactor {B : Type*} [CommRing B] (f : A →+* B) (xi ai : A) :
    f (indFactor xi ai) = indFactor (f xi) (f ai) := by
  simp only [indFactor, map_add, map_mul, map_sub, map_one]

private theorem map_indProd {B : Type*} [CommRing B] (f : A →+* B) (x a : Fin n → A) :
    f (indProd x a) = indProd (f ∘ x) (f ∘ a) := by
  simp only [indProd, map_prod, map_indFactor, Function.comp_apply]

private theorem map_indSkip {B : Type*} [CommRing B] (f : A →+* B) (x a : Fin n → A) (i : Fin n) :
    f (indSkip x a i) = indSkip (f ∘ x) (f ∘ a) i := by
  simp only [indSkip, map_prod, map_indFactor, Function.comp_apply]

private theorem map_litViol {B : Type*} [CommRing B] (f : A →+* B) (v : Fin n → A)
    (l : Literal (Fin n)) : f (litViol v l) = litViol (f ∘ v) l := by
  cases h : l.2 <;> simp only [litViol, h, Bool.false_eq_true, ↓reduceIte, map_sub, map_one,
    Function.comp_apply]

private theorem map_litDiffCoeff {B : Type*} [CommRing B] (f : A →+* B) (ai : A) (pol : Bool) :
    f (litDiffCoeff ai pol) = litDiffCoeff (f ai) pol := by
  cases pol <;> simp only [litDiffCoeff, Bool.false_eq_true, ↓reduceIte, map_sub, map_add, map_one]

private theorem map_clauseViol {B : Type*} [CommRing B] (f : A →+* B) (v : Fin n → A)
    (c : Clause (Fin n)) : f (clauseViol v c) = clauseViol (f ∘ v) c := by
  induction c with
  | nil => simp only [clauseViol, map_one]
  | cons l c ih => simp only [clauseViol, map_mul, map_litViol, ih]

private theorem map_clauseDiff {B : Type*} [CommRing B] (f : A →+* B) (x z a : Fin n → A)
    (c : Clause (Fin n)) :
    f (clauseDiff x z a c) = clauseDiff (f ∘ x) (f ∘ z) (f ∘ a) c := by
  induction c with
  | nil => simp only [clauseDiff, map_zero]
  | cons l c ih =>
    simp only [clauseDiff, map_add, map_mul, map_indSkip, map_litDiffCoeff, map_clauseViol,
      map_litViol, ih, Function.comp_apply]

private theorem map_cnfPrefixSel {B : Type*} [CommRing B] (f : A →+* B) (a : Fin n → A)
    (φ : CNF (Fin n)) (j : Fin φ.length) :
    f (cnfPrefixSel a φ j) = cnfPrefixSel (f ∘ a) φ j := by
  simp only [cnfPrefixSel, map_prod, map_sub, map_one, map_clauseViol]

private theorem map_cnfWitnessEval {B : Type*} [CommRing B] (f : A →+* B)
    (φ : CNF (Fin n)) (x : Fin n → A) (y : Fin φ.length → A) (z a : Fin n → A) :
    f (cnfWitnessEval φ x y z a) = cnfWitnessEval φ (f ∘ x) (f ∘ y) (f ∘ z) (f ∘ a) := by
  simp only [cnfWitnessEval, map_sum, map_mul, map_add, map_cnfPrefixSel, map_indProd,
    map_clauseDiff, Function.comp_apply]

private theorem clauseViol_X (R : Type*) [CommRing R] (c : Clause (Fin n)) :
    clauseViol (X : Fin n → MvPolynomial (Fin n) R) c = c.toBoolPoly R := by
  induction c with
  | nil => simp only [clauseViol, Clause.toBoolPoly_nil]
  | cons l c ih =>
    rw [clauseViol, Clause.toBoolPoly_cons, ih]
    congr 1
    cases h : l.2 <;> simp [litViol, Literal.truthPoly, h]

private theorem indProd_bitPoint (R : Type*) [CommRing R] (e : Fin n → Bool) :
    indProd (X : Fin n → MvPolynomial (Fin n) R) (fun i => C (bitPoint e i)) =
      indicatorPoly e := by
  unfold indProd indicatorPoly
  refine Finset.prod_congr rfl fun i _ => ?_
  cases h : e i <;> simp [indFactor, bitPoint, bitVal, h]

private theorem clauseViol_C_bitPoint (R : Type*) [CommRing R] (e : Fin n → Bool)
    (c : Clause (Fin n)) :
    clauseViol (fun i => (C (bitPoint (R := R) e i) : MvPolynomial (Fin n) R)) c =
      C (if c.eval e then 0 else 1) := by
  have h1 : (fun i => (C (bitPoint (R := R) e i) : MvPolynomial (Fin n) R)) =
      (C : R →+* MvPolynomial (Fin n) R) ∘ bitPoint e := rfl
  have h2 : clauseViol (bitPoint (R := R) e) c = eval (bitPoint e) (c.toBoolPoly R) := by
    rw [← clauseViol_X R c]
    have hcomp : (eval (bitPoint (R := R) e)) ∘ (X : Fin n → MvPolynomial (Fin n) R) =
        bitPoint e := funext fun i => eval_X i
    rw [map_clauseViol (eval (bitPoint (R := R) e)), hcomp]
  rw [h1, ← map_clauseViol, h2, Clause.eval_toBoolPoly]

/-- The explicit polynomial `G(x, y, z, a)` in `(n + φ.length + n) + n` variables whose Boolean
sum over `a ∈ {0, 1}^n` is a formal `IPS` certificate for any unsatisfiable CNF `φ`. -/
noncomputable def cnfWitnessPoly (R : Type*) [CommRing R] {n : ℕ} (φ : CNF (Fin n)) :
    MvPolynomial (Fin (n + φ.length + n + n)) R :=
  cnfWitnessEval φ
    (fun i => X (Fin.castAdd n (varIdx (n := n) (m := φ.length) i)))
    (fun j => X (Fin.castAdd n (eqIdx (n := n) (m := φ.length) j)))
    (fun i => X (Fin.castAdd n (boolIdx (n := n) (m := φ.length) i)))
    (fun i => X (Fin.natAdd (n + φ.length + n) i))

/-- The canonical formal `IPS` certificate family
`booleanSum (F.numVars k) (cnfWitnessPoly R (F.formula k))` associated to a CNF family `F`. -/
@[expose] noncomputable def cnfCertificateFamily (R : Type*) [CommRing R] (F : CNFFamily) :
    PolynomialFamily R where
  vars k := F.numVars k + (F.formula k).length + F.numVars k
  poly k := booleanSum (F.numVars k) (cnfWitnessPoly R (F.formula k))

private theorem projection_booleanAssignment_cnfWitnessPoly (R : Type*) [CommRing R] {n : ℕ}
    (φ : CNF (Fin n)) (e : Fin n → Bool) :
    projection (booleanAssignment (n := n + φ.length + n) (K := R) e) (cnfWitnessPoly R φ) =
      cnfWitnessEval φ
        (fun i => X (varIdx (n := n) (m := φ.length) i))
        (fun j => X (eqIdx (n := n) (m := φ.length) j))
        (fun i => X (boolIdx (n := n) (m := φ.length) i))
        (fun i => C (bitPoint e i)) := by
  unfold cnfWitnessPoly
  change (projection (booleanAssignment (n := n + φ.length + n) (K := R) e)).toRingHom _ = _
  rw [map_cnfWitnessEval]
  have hx : ((projection (booleanAssignment (n := n + φ.length + n) (K := R) e)).toRingHom ∘
      fun i => X (Fin.castAdd n (varIdx (n := n) (m := φ.length) i))) =
      fun i => X (varIdx (n := n) (m := φ.length) i) := funext fun i => by
    simp [booleanAssignment]
  have hy : ((projection (booleanAssignment (n := n + φ.length + n) (K := R) e)).toRingHom ∘
      fun j => X (Fin.castAdd n (eqIdx (n := n) (m := φ.length) j))) =
      fun j => X (eqIdx (n := n) (m := φ.length) j) := funext fun j => by
    simp [booleanAssignment]
  have hz : ((projection (booleanAssignment (n := n + φ.length + n) (K := R) e)).toRingHom ∘
      fun i => X (Fin.castAdd n (boolIdx (n := n) (m := φ.length) i))) =
      fun i => X (boolIdx (n := n) (m := φ.length) i) := funext fun i => by
    simp [booleanAssignment]
  have ha : ((projection (booleanAssignment (n := n + φ.length + n) (K := R) e)).toRingHom ∘
      fun i => X (Fin.natAdd (n + φ.length + n) i)) =
      fun i => C (bitPoint e i) := funext fun i => by
    cases h : e i <;> simp [booleanAssignment, bitPoint, bitVal, h]
  rw [hx, hy, hz, ha]

/-- Under the zero-placeholder substitution `(x, y, z) ↦ (X, 0, 0)`, the canonical CNF certificate
polynomial vanishes identically over every commutative ring. -/
theorem cnfCertificateFamily_zero_subst (R : Type*) [CommRing R] (F : CNFFamily) (k : ℕ) :
    aeval (zeroSubst (F.numVars k) (F.formula k).length R) ((cnfCertificateFamily R F).poly k) =
      0 := by
  simp only [cnfCertificateFamily, booleanSum, map_sum]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [projection_booleanAssignment_cnfWitnessPoly]
  let φz : MvPolynomial (Fin (F.numVars k + (F.formula k).length + F.numVars k)) R →+*
      MvPolynomial (Fin (F.numVars k)) R :=
    (aeval (R := R) (zeroSubst (F.numVars k) (F.formula k).length R)).toRingHom
  change φz _ = 0
  rw [map_cnfWitnessEval]
  have hy : (φz ∘ fun j => X (eqIdx (n := F.numVars k) (m := (F.formula k).length) j)) = 0 :=
    funext fun j => by simp [φz]
  have hz : (φz ∘ fun i => X (boolIdx (n := F.numVars k) (m := (F.formula k).length) i)) = 0 :=
    funext fun i => by simp [φz]
  rw [hy, hz]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [Pi.zero_apply, mul_zero, clauseDiff_zero, add_zero]

/-- Under the full substitution `(x, y, z) ↦ (X, F(X), X^2 - X)` for an unsatisfiable CNF `φ`,
the canonical CNF certificate polynomial evaluates formally to `1` over any commutative ring. -/
theorem cnfCertificateFamily_full_subst (R : Type*) [CommRing R] (F : CNFFamily) (k : ℕ)
    (hunsat : ¬ (F.formula k).Satisfiable) :
    aeval (fullSubst (fun j => ((F.formula k).get j).toBoolPoly R))
      ((cnfCertificateFamily R F).poly k) = 1 := by
  let n := F.numVars k
  let φ := F.formula k
  let eqs : Fin φ.length → MvPolynomial (Fin n) R := fun j => (φ.get j).toBoolPoly R
  change aeval (fullSubst eqs) (booleanSum n (cnfWitnessPoly R φ)) = 1
  simp only [booleanSum, map_sum]
  have hterm : ∀ e : Fin n → Bool,
      aeval (fullSubst eqs)
        (projection (booleanAssignment (n := n + φ.length + n) (K := R) e) (cnfWitnessPoly R φ)) =
        indicatorPoly e := by
    intro e
    rw [projection_booleanAssignment_cnfWitnessPoly]
    let φf : MvPolynomial (Fin (n + φ.length + n)) R →+* MvPolynomial (Fin n) R :=
      (aeval (R := R) (fullSubst eqs)).toRingHom
    change φf _ = indicatorPoly e
    rw [map_cnfWitnessEval]
    have hx : (φf ∘ fun i => X (varIdx (n := n) (m := φ.length) i)) =
        (X : Fin n → MvPolynomial (Fin n) R) := funext fun i => by simp [φf]
    have hy : (φf ∘ fun j => X (eqIdx (n := n) (m := φ.length) j)) = eqs :=
      funext fun j => by simp [φf]
    have hz : (φf ∘ fun i => X (boolIdx (n := n) (m := φ.length) i)) =
        fun i => (X i : MvPolynomial (Fin n) R) ^ 2 - X i :=
      funext fun i => by simp [φf, boolAxiom]
    have ha : (φf ∘ fun i => C (bitPoint (R := R) e i)) =
        fun i => C (bitPoint (R := R) e i) := funext fun i => by simp [φf]
    rw [hx, hy, hz, ha]
    let a : Fin n → MvPolynomial (Fin n) R := fun i => C (bitPoint (R := R) e i)
    have ha01 : ∀ i, a i = 0 ∨ a i = 1 := fun i => by
      cases h : e i <;> simp [a, bitPoint, bitVal, h]
    have hsum : cnfWitnessEval φ X eqs (fun i => X i ^ 2 - X i) a =
        indProd X a * (1 - ∏ j : Fin φ.length, (1 - clauseViol a (φ.get j))) := by
      unfold cnfWitnessEval
      have hbody : ∀ j : Fin φ.length,
          cnfPrefixSel a φ j * (indProd X a * eqs j +
            clauseDiff X (fun i => X i ^ 2 - X i) a (φ.get j)) =
            indProd X a * (cnfPrefixSel a φ j * clauseViol a (φ.get j)) := by
        intro j
        rw [clauseDiff_sq_sub ha01 (φ.get j), show eqs j = clauseViol X (φ.get j) from
          (clauseViol_X R (φ.get j)).symm]
        ring
      rw [Finset.sum_congr rfl fun j _ => hbody j, ← Finset.mul_sum]
      congr 1
      exact sum_telescoping_one_sub_prod φ.length (fun j => clauseViol a (φ.get j))
    rw [hsum, indProd_bitPoint]
    have hnot : φ.eval e ≠ true := fun he => hunsat ⟨e, he⟩
    have hex : ∃ c ∈ φ, c.eval e = false := by
      by_contra hall
      push Not at hall
      apply hnot
      rw [CNF.eval_eq_true_iff]
      intro c hc
      cases hce : c.eval e
      · exact False.elim (hall c hc hce)
      · rfl
    obtain ⟨c, hc, hce⟩ := hex
    obtain ⟨j₀, rfl⟩ := List.mem_iff_get.mp hc
    have hprod0 : (∏ j : Fin φ.length, (1 - clauseViol a (φ.get j))) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      rw [clauseViol_C_bitPoint, hce]
      simp
    rw [hprod0, sub_zero, mul_one]
  simp_rw [hterm]
  exact sum_indicatorPoly_eq_one n R

/-! ### Degree Bounds and Arithmetic Circuit Synthesis for `cnfWitnessPoly` -/

private theorem totalDegree_X_le_one {σ R : Type*} [CommSemiring R] (v : σ) :
    (X v : MvPolynomial σ R).totalDegree ≤ 1 :=
  (totalDegree_monomial_le _ _).trans (by simp)

private theorem totalDegree_indFactor_le {σ R : Type*} [CommRing R] {p q : MvPolynomial σ R}
    (hp : p.totalDegree ≤ 1) (hq : q.totalDegree ≤ 1) :
    (indFactor p q).totalDegree ≤ 2 := by
  unfold indFactor
  have h1p : (1 - p).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_one]; omega) hp)
  have h1q : (1 - q).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_one]; omega) hq)
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_mul _ _).trans (by omega)
  · exact (totalDegree_mul _ _).trans (by omega)

private theorem totalDegree_indProd_le {σ R : Type*} [CommRing R] {x a : Fin n → MvPolynomial σ R}
    (hx : ∀ i, (x i).totalDegree ≤ 1) (ha : ∀ i, (a i).totalDegree ≤ 1) :
    (indProd x a).totalDegree ≤ 2 * n := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i : Fin n, (indFactor (x i) (a i)).totalDegree
      ≤ ∑ _i : Fin n, 2 := Finset.sum_le_sum fun i _ => totalDegree_indFactor_le (hx i) (ha i)
    _ = 2 * n := by simp [mul_comm]

private theorem totalDegree_indSkip_le {σ R : Type*} [CommRing R] {x a : Fin n → MvPolynomial σ R}
    (hx : ∀ i, (x i).totalDegree ≤ 1) (ha : ∀ i, (a i).totalDegree ≤ 1) (i : Fin n) :
    (indSkip x a i).totalDegree ≤ 2 * n := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ k ∈ Finset.univ.erase i, (indFactor (x k) (a k)).totalDegree
      ≤ ∑ _k ∈ Finset.univ.erase i, 2 :=
        Finset.sum_le_sum fun k _ => totalDegree_indFactor_le (hx k) (ha k)
    _ = (Finset.univ.erase i).card * 2 := by simp
    _ ≤ n * 2 := Nat.mul_le_mul_right 2
        ((Finset.card_le_univ (Finset.univ.erase i)).trans_eq (Fintype.card_fin n))
    _ = 2 * n := Nat.mul_comm n 2

private theorem totalDegree_litViol_le {σ R : Type*} [CommRing R] {v : Fin n → MvPolynomial σ R}
    (hv : ∀ i, (v i).totalDegree ≤ 1) (l : Literal (Fin n)) :
    (litViol v l).totalDegree ≤ 1 := by
  cases h : l.2
  · simpa [litViol, h] using hv l.1
  · simp only [litViol, h, ↓reduceIte]
    exact (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_one]; omega) (hv l.1))

private theorem totalDegree_litDiffCoeff_le {σ R : Type*} [CommRing R] {p : MvPolynomial σ R}
    (hp : p.totalDegree ≤ 1) (pol : Bool) :
    (litDiffCoeff p pol).totalDegree ≤ 1 := by
  have h2p : (p + p).totalDegree ≤ 1 := (totalDegree_add _ _).trans (max_le hp hp)
  cases pol <;> simp only [litDiffCoeff, Bool.false_eq_true, ↓reduceIte]
  · exact (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_one]; omega) h2p)
  · exact (totalDegree_sub _ _).trans (max_le h2p (by rw [totalDegree_one]; omega))

private theorem totalDegree_clauseViol_le {σ R : Type*} [CommRing R] {v : Fin n → MvPolynomial σ R}
    (hv : ∀ i, (v i).totalDegree ≤ 1) (c : Clause (Fin n)) :
    (clauseViol v c).totalDegree ≤ c.length := by
  induction c with
  | nil => simp [clauseViol]
  | cons l c ih =>
    simp only [clauseViol, List.length_cons]
    exact (totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_litViol_le hv l) ih |>.trans (by omega))

private theorem totalDegree_clauseDiff_le {σ R : Type*} [CommRing R]
    {x z a : Fin n → MvPolynomial σ R}
    (hx : ∀ i, (x i).totalDegree ≤ 1) (hz : ∀ i, (z i).totalDegree ≤ 1)
    (ha : ∀ i, (a i).totalDegree ≤ 1) (c : Clause (Fin n)) :
    (clauseDiff x z a c).totalDegree ≤ 2 * n + c.length + 2 := by
  induction c with
  | nil => simp [clauseDiff]
  | cons l c ih =>
    simp only [clauseDiff, List.length_cons]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · have h1 := totalDegree_indSkip_le hx ha l.1
      have h2 := totalDegree_litDiffCoeff_le (ha l.1) l.2
      have h3 := hz l.1
      have h4 := totalDegree_clauseViol_le ha c
      have hm1 := totalDegree_mul (indSkip x a l.1) (litDiffCoeff (a l.1) l.2)
      have hm2 := totalDegree_mul (indSkip x a l.1 * litDiffCoeff (a l.1) l.2) (z l.1)
      have hm3 := totalDegree_mul (indSkip x a l.1 * litDiffCoeff (a l.1) l.2 * z l.1)
        (clauseViol a c)
      omega
    · have h1 := totalDegree_litViol_le hx l
      have hm := totalDegree_mul (litViol x l) (clauseDiff x z a c)
      omega

private theorem totalDegree_cnfPrefixSel_le {σ R : Type*} [CommRing R]
    {a : Fin n → MvPolynomial σ R} (ha : ∀ i, (a i).totalDegree ≤ 1)
    (φ : CNF (Fin n)) (j : Fin φ.length) :
    (cnfPrefixSel a φ j).totalDegree ≤ φ.length * maxClauseWidth φ := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ r ∈ Finset.univ.filter (fun r : Fin φ.length => r.1 < j.1),
        (1 - clauseViol a (φ.get r)).totalDegree
      ≤ ∑ _r ∈ Finset.univ.filter (fun r : Fin φ.length => r.1 < j.1), maxClauseWidth φ := by
        refine Finset.sum_le_sum fun r _ => ?_
        exact (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_one]; omega)
          ((totalDegree_clauseViol_le ha (φ.get r)).trans (get_length_le_maxClauseWidth φ r)))
    _ = (Finset.univ.filter (fun r : Fin φ.length => r.1 < j.1)).card * maxClauseWidth φ := by
        simp
    _ ≤ φ.length * maxClauseWidth φ :=
        Nat.mul_le_mul_right _
          ((Finset.card_le_univ (Finset.univ.filter (fun r : Fin φ.length => r.1 < j.1))).trans_eq
            (Fintype.card_fin φ.length))

/-- Explicit total-degree bound on `cnfWitnessPoly R φ`. -/
theorem totalDegree_cnfWitnessPoly_le (R : Type*) [CommRing R] {n : ℕ} (φ : CNF (Fin n)) :
    (cnfWitnessPoly R φ).totalDegree ≤
      φ.length * maxClauseWidth φ + 2 * n + maxClauseWidth φ + 2 := by
  unfold cnfWitnessPoly cnfWitnessEval
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
  have hx : ∀ i : Fin n,
      (X (Fin.castAdd n (varIdx (n := n) (m := φ.length) i)) :
        MvPolynomial (Fin (n + φ.length + n + n)) R).totalDegree ≤ 1 :=
    fun i => totalDegree_X_le_one _
  have hy : ∀ r : Fin φ.length,
      (X (Fin.castAdd n (eqIdx (n := n) (m := φ.length) r)) :
        MvPolynomial (Fin (n + φ.length + n + n)) R).totalDegree ≤ 1 :=
    fun r => totalDegree_X_le_one _
  have hz : ∀ i : Fin n,
      (X (Fin.castAdd n (boolIdx (n := n) (m := φ.length) i)) :
        MvPolynomial (Fin (n + φ.length + n + n)) R).totalDegree ≤ 1 :=
    fun i => totalDegree_X_le_one _
  have ha : ∀ i : Fin n,
      (X (Fin.natAdd (n + φ.length + n) i) :
        MvPolynomial (Fin (n + φ.length + n + n)) R).totalDegree ≤ 1 :=
    fun i => totalDegree_X_le_one _
  have hsel := totalDegree_cnfPrefixSel_le ha φ j
  have hind := totalDegree_indProd_le hx ha
  have hmul_y : (indProd (fun i => X (Fin.castAdd n (varIdx (n := n) (m := φ.length) i)))
        (fun i => X (Fin.natAdd (n + φ.length + n) i)) *
        X (Fin.castAdd n (eqIdx (n := n) (m := φ.length) j)) :
      MvPolynomial (Fin (n + φ.length + n + n)) R).totalDegree ≤ 2 * n + 1 :=
    (totalDegree_mul _ _).trans (Nat.add_le_add hind (hy j))
  have hdiff : (clauseDiff (fun i => X (Fin.castAdd n (varIdx (n := n) (m := φ.length) i)))
        (fun i => X (Fin.castAdd n (boolIdx (n := n) (m := φ.length) i)))
        (fun i => X (Fin.natAdd (n + φ.length + n) i)) (φ.get j) :
      MvPolynomial (Fin (n + φ.length + n + n)) R).totalDegree ≤
      2 * n + maxClauseWidth φ + 2 :=
    (totalDegree_clauseDiff_le hx hz ha (φ.get j)).trans (by
      have := get_length_le_maxClauseWidth φ j; omega)
  have hsum := (totalDegree_add _ _).trans (max_le (hmul_y.trans (by omega)) hdiff)
  have htot := totalDegree_mul
    (cnfPrefixSel (fun i => (X (Fin.natAdd (n + φ.length + n) i) :
      MvPolynomial (Fin (n + φ.length + n + n)) R)) φ j)
    (indProd (fun i => X (Fin.castAdd n (varIdx (n := n) (m := φ.length) i)))
        (fun i => X (Fin.natAdd (n + φ.length + n) i)) *
        X (Fin.castAdd n (eqIdx (n := n) (m := φ.length) j)) +
      clauseDiff (fun i => X (Fin.castAdd n (varIdx (n := n) (m := φ.length) i)))
        (fun i => X (Fin.castAdd n (boolIdx (n := n) (m := φ.length) i)))
        (fun i => X (Fin.natAdd (n + φ.length + n) i)) (φ.get j))
  dsimp only
  exact htot.trans (by omega)

private theorem syn_add {N a b : ℕ} {R : Type*} [CommRing R] {s : Set (PolyFn N R)}
    {f g : PolyFn N R}
    (hf : Synthesis (arithInterpretationWith R C) s {f} a)
    (hg : Synthesis (arithInterpretationWith R C) s {g} b) :
    Synthesis (arithInterpretationWith R C) s {fun x => f x + g x} (a + b + 1) :=
  hf.combine hg (Synthesis.arith_add (Set.mem_insert f {g}) (Set.mem_insert_of_mem f rfl))

private theorem syn_mul {N a b : ℕ} {R : Type*} [CommRing R] {s : Set (PolyFn N R)}
    {f g : PolyFn N R}
    (hf : Synthesis (arithInterpretationWith R C) s {f} a)
    (hg : Synthesis (arithInterpretationWith R C) s {g} b) :
    Synthesis (arithInterpretationWith R C) s {fun x => f x * g x} (a + b + 1) :=
  hf.combine hg (Synthesis.arith_mul (Set.mem_insert f {g}) (Set.mem_insert_of_mem f rfl))

private theorem syn_one_sub {N a : ℕ} {R : Type*} [CommRing R] {s : Set (PolyFn N R)}
    {f : PolyFn N R} (h1 : (fun _ => 1) ∈ s) (hm1 : (fun _ => C (-1)) ∈ s)
    (hf : Synthesis (arithInterpretationWith R C) s {f} a) :
    Synthesis (arithInterpretationWith R C) s {fun x => 1 - f x} (a + 2) :=
  hf.trans (synthesis_arith_one_sub (Or.inr rfl) (Or.inl h1) (Or.inl hm1))

private theorem syn_sub {N a b : ℕ} {R : Type*} [CommRing R] {s : Set (PolyFn N R)}
    {f g : PolyFn N R} (hm1 : (fun _ => C (-1)) ∈ s)
    (hf : Synthesis (arithInterpretationWith R C) s {f} a)
    (hg : Synthesis (arithInterpretationWith R C) s {g} b) :
    Synthesis (arithInterpretationWith R C) s {fun x => f x - g x} (a + b + 2) := by
  have hneg : Synthesis (arithInterpretationWith R C) s {fun x => -g x} (b + 1) :=
    hg.trans (synthesis_arith_neg (Or.inr rfl) (Or.inl hm1))
  have hadd := syn_add hf hneg
  have heq : (fun x => f x + -g x) = fun x => f x - g x := funext fun x => (sub_eq_add_neg _ _).symm
  rw [heq] at hadd
  exact hadd.mono Set.Subset.rfl Set.Subset.rfl (by omega)

private theorem synthesis_indFactor {N : ℕ} {R : Type*} [CommRing R] {s : Set (PolyFn N R)}
    (h1 : (fun _ => 1) ∈ s) (hm1 : (fun _ => C (-1)) ∈ s)
    {fx fa : PolyFn N R} (hfx : fx ∈ s) (hfa : fa ∈ s) :
    Synthesis (arithInterpretationWith R C) s {fun x => indFactor (fx x) (fa x)} 7 :=
  (syn_add (syn_mul (Synthesis.of_mem hfa) (Synthesis.of_mem hfx))
    (syn_mul (syn_one_sub h1 hm1 (Synthesis.of_mem hfa))
      (syn_one_sub h1 hm1 (Synthesis.of_mem hfx)))).mono
    Set.Subset.rfl Set.Subset.rfl (by omega)

private theorem synthesis_indProd {N n : ℕ} {R : Type*} [CommRing R] {s : Set (PolyFn N R)}
    (h1 : (fun _ => 1) ∈ s) (hm1 : (fun _ => C (-1)) ∈ s)
    (fx fa : Fin n → PolyFn N R) (hfx : ∀ i, fx i ∈ s) (hfa : ∀ i, fa i ∈ s) :
    Synthesis (arithInterpretationWith R C) s
      {fun x => indProd (fun i => fx i x) (fun i => fa i x)} (8 * n) := by
  have h := synthesis_arith_prod Finset.univ (fun i x => indFactor (fx i x) (fa i x))
    (fun _ => 7) h1 (fun i _ => synthesis_indFactor h1 hm1 (hfx i) (hfa i))
  exact h.mono Set.Subset.rfl Set.Subset.rfl (by simp [mul_comm])

private theorem synthesis_indSkip {N n : ℕ} {R : Type*} [CommRing R] {s : Set (PolyFn N R)}
    (h1 : (fun _ => 1) ∈ s) (hm1 : (fun _ => C (-1)) ∈ s)
    (fx fa : Fin n → PolyFn N R) (hfx : ∀ i, fx i ∈ s) (hfa : ∀ i, fa i ∈ s) (i : Fin n) :
    Synthesis (arithInterpretationWith R C) s
      {fun x => indSkip (fun k => fx k x) (fun k => fa k x) i} (8 * n) := by
  have h := synthesis_arith_prod (Finset.univ.erase i) (fun k x => indFactor (fx k x) (fa k x))
    (fun _ => 7) h1 (fun k _ => synthesis_indFactor h1 hm1 (hfx k) (hfa k))
  refine h.mono Set.Subset.rfl Set.Subset.rfl ?_
  have hc : (Finset.univ.erase i).card ≤ n :=
    (Finset.card_le_univ (Finset.univ.erase i)).trans_eq (Fintype.card_fin n)
  simp only [Finset.sum_const, smul_eq_mul]
  omega

private theorem synthesis_litViol {N n : ℕ} {R : Type*} [CommRing R] {s : Set (PolyFn N R)}
    (h1 : (fun _ => 1) ∈ s) (hm1 : (fun _ => C (-1)) ∈ s)
    (fv : Fin n → PolyFn N R) (hfv : ∀ i, fv i ∈ s) (l : Literal (Fin n)) :
    Synthesis (arithInterpretationWith R C) s {fun x => litViol (fun i => fv i x) l} 2 := by
  cases h : l.2
  · exact (Synthesis.of_mem (hfv l.1)).mono Set.Subset.rfl
      (by simp [litViol, h]) (by omega)
  · exact (syn_one_sub h1 hm1 (Synthesis.of_mem (hfv l.1))).mono Set.Subset.rfl
      (by simp [litViol, h]) (by omega)

private theorem synthesis_litDiffCoeff {N : ℕ} {R : Type*} [CommRing R] {s : Set (PolyFn N R)}
    (h1 : (fun _ => 1) ∈ s) (hm1 : (fun _ => C (-1)) ∈ s)
    {fa : PolyFn N R} (hfa : fa ∈ s) (pol : Bool) :
    Synthesis (arithInterpretationWith R C) s {fun x => litDiffCoeff (fa x) pol} 3 := by
  have h2a := syn_add (Synthesis.of_mem hfa) (Synthesis.of_mem hfa)
  cases pol
  · exact (syn_sub hm1 (Synthesis.of_mem h1) h2a).mono Set.Subset.rfl
      (by simp [litDiffCoeff]) (by omega)
  · exact (syn_sub hm1 h2a (Synthesis.of_mem h1)).mono Set.Subset.rfl
      (by simp [litDiffCoeff]) (by omega)

private theorem synthesis_clauseViol {N n : ℕ} {R : Type*} [CommRing R] {s : Set (PolyFn N R)}
    (h1 : (fun _ => 1) ∈ s) (hm1 : (fun _ => C (-1)) ∈ s)
    (fv : Fin n → PolyFn N R) (hfv : ∀ i, fv i ∈ s) (c : Clause (Fin n)) :
    Synthesis (arithInterpretationWith R C) s
      {fun x => clauseViol (fun i => fv i x) c} (3 * c.length) := by
  induction c with
  | nil => exact (Synthesis.of_mem h1).mono Set.Subset.rfl (by simp [clauseViol]) (by omega)
  | cons l c ih =>
    exact (syn_mul (synthesis_litViol h1 hm1 fv hfv l) ih).mono Set.Subset.rfl
      (by simp [clauseViol]) (by simp only [List.length_cons]; omega)

private theorem synthesis_clauseDiff {N n : ℕ} {R : Type*} [CommRing R] {s : Set (PolyFn N R)}
    (h0 : (fun _ => 0) ∈ s) (h1 : (fun _ => 1) ∈ s) (hm1 : (fun _ => C (-1)) ∈ s)
    (fx fz fa : Fin n → PolyFn N R)
    (hfx : ∀ i, fx i ∈ s) (hfz : ∀ i, fz i ∈ s) (hfa : ∀ i, fa i ∈ s) (c : Clause (Fin n)) :
    Synthesis (arithInterpretationWith R C) s
      {fun x => clauseDiff (fun i => fx i x) (fun i => fz i x) (fun i => fa i x) c}
      ((8 * n + 3 * c.length + 10) * c.length) := by
  induction c with
  | nil => exact (Synthesis.of_mem h0).mono Set.Subset.rfl (by simp [clauseDiff]) (by omega)
  | cons l c ih =>
    have h1' := syn_mul (synthesis_indSkip h1 hm1 fx fa hfx hfa l.1)
      (synthesis_litDiffCoeff h1 hm1 (hfa l.1) l.2)
    have h2' := syn_mul h1' (Synthesis.of_mem (hfz l.1))
    have h3' := syn_mul h2' (synthesis_clauseViol h1 hm1 fa hfa c)
    have h4' := syn_mul (synthesis_litViol h1 hm1 fx hfx l) ih
    refine (syn_add h3' h4').mono Set.Subset.rfl (by simp [clauseDiff]) ?_
    simp only [List.length_cons]
    have hle : (8 * n + 3 * c.length + 10) * c.length ≤
        (8 * n + 3 * (c.length + 1) + 10) * c.length :=
      Nat.mul_le_mul_right _ (by omega)
    calc 8 * n + 3 + 1 + 0 + 1 + 3 * c.length + 1 +
          (2 + (8 * n + 3 * c.length + 10) * c.length + 1) + 1
        = (8 * n + 3 * c.length + 10) + (8 * n + 3 * c.length + 10) * c.length := by omega
      _ ≤ (8 * n + 3 * (c.length + 1) + 10) +
            (8 * n + 3 * (c.length + 1) + 10) * c.length := by omega
      _ = (8 * n + 3 * (c.length + 1) + 10) * (c.length + 1) := by ring

private def cnfWitnessCost (n m w : ℕ) : ℕ :=
  m * (m * (3 * w + 3) + 8 * n + (8 * n + 3 * w + 10) * w + 5) + 3

/-- Every `cnfWitnessPoly R φ` is synthesized from the input variables within the polynomial budget
`cnfWitnessCost n φ.length (maxClauseWidth φ)`. -/
private theorem synthesis_cnfWitnessPoly (R : Type*) [CommRing R] {n : ℕ} (φ : CNF (Fin n)) :
    Synthesis (arithInterpretationWith R C) (inputs (n + φ.length + n + n))
      {fun v : Fin (n + φ.length + n + n) → MvPolynomial (Fin (n + φ.length + n + n)) R =>
        cnfWitnessEval φ
          (fun i => v (Fin.castAdd n (varIdx (n := n) (m := φ.length) i)))
          (fun j => v (Fin.castAdd n (eqIdx (n := n) (m := φ.length) j)))
          (fun i => v (Fin.castAdd n (boolIdx (n := n) (m := φ.length) i)))
          (fun i => v (Fin.natAdd (n + φ.length + n) i))}
      (cnfWitnessCost n φ.length (maxClauseWidth φ)) := by
  let N := n + φ.length + n + n
  let w := maxClauseWidth φ
  let baseS : Set (PolyFn N R) :=
    inputs N ∪
      {(fun _ => (0 : MvPolynomial (Fin N) R)),
       (fun _ => (1 : MvPolynomial (Fin N) R)),
       (fun _ => (C (-1 : R) : MvPolynomial (Fin N) R))}
  have h0 : (fun _ => (0 : MvPolynomial (Fin N) R)) ∈ baseS := Or.inr (Or.inl rfl)
  have h1 : (fun _ => (1 : MvPolynomial (Fin N) R)) ∈ baseS := Or.inr (Or.inr (Or.inl rfl))
  have hm1 : (fun _ => (C (-1 : R) : MvPolynomial (Fin N) R)) ∈ baseS :=
    Or.inr (Or.inr (Or.inr rfl))
  let fx : Fin n → PolyFn N R :=
    fun i v => v (Fin.castAdd n (varIdx (n := n) (m := φ.length) i))
  let fy : Fin φ.length → PolyFn N R :=
    fun j v => v (Fin.castAdd n (eqIdx (n := n) (m := φ.length) j))
  let fz : Fin n → PolyFn N R :=
    fun i v => v (Fin.castAdd n (boolIdx (n := n) (m := φ.length) i))
  let fa : Fin n → PolyFn N R :=
    fun i v => v (Fin.natAdd (n + φ.length + n) i)
  have hfx : ∀ i, fx i ∈ baseS := fun i => Or.inl ⟨_, rfl⟩
  have hfy : ∀ j, fy j ∈ baseS := fun j => Or.inl ⟨_, rfl⟩
  have hfz : ∀ i, fz i ∈ baseS := fun i => Or.inl ⟨_, rfl⟩
  have hfa : ∀ i, fa i ∈ baseS := fun i => Or.inl ⟨_, rfl⟩
  have hbody : Synthesis (arithInterpretationWith R C) baseS
      {fun v => cnfWitnessEval φ (fun i => fx i v) (fun j => fy j v)
        (fun i => fz i v) (fun i => fa i v)}
      (φ.length * (φ.length * (3 * w + 3) + 8 * n + (8 * n + 3 * w + 10) * w + 5)) := by
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin φ.length)),
        Synthesis (arithInterpretationWith R C) baseS
          {fun v => cnfPrefixSel (fun i => fa i v) φ j *
            (indProd (fun i => fx i v) (fun i => fa i v) * fy j v +
              clauseDiff (fun i => fx i v) (fun i => fz i v) (fun i => fa i v) (φ.get j))}
          (φ.length * (3 * w + 3) + 8 * n + (8 * n + 3 * w + 10) * w + 4) := by
      intro j _
      have hsel : Synthesis (arithInterpretationWith R C) baseS
          {fun v => cnfPrefixSel (fun i => fa i v) φ j} (φ.length * (3 * w + 3)) := by
        have hp := synthesis_arith_prod
          (Finset.univ.filter (fun r : Fin φ.length => r.1 < j.1))
          (fun r v => 1 - clauseViol (fun i => fa i v) (φ.get r))
          (fun _ => 3 * w + 2) h1 fun r _ => by
            have hrw : (φ.get r).length ≤ w := get_length_le_maxClauseWidth φ r
            exact (syn_one_sub h1 hm1 (synthesis_clauseViol h1 hm1 fa hfa (φ.get r))).mono
              Set.Subset.rfl Set.Subset.rfl (by omega)
        refine hp.mono Set.Subset.rfl (by simp [cnfPrefixSel]) ?_
        have hc : (Finset.univ.filter (fun r : Fin φ.length => r.1 < j.1)).card ≤ φ.length :=
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin φ.length)
        simp only [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ hc
      have hind_y := syn_mul (synthesis_indProd h1 hm1 fx fa hfx hfa) (Synthesis.of_mem (hfy j))
      have hdiff : Synthesis (arithInterpretationWith R C) baseS
          {fun v => clauseDiff (fun i => fx i v) (fun i => fz i v) (fun i => fa i v) (φ.get j)}
          ((8 * n + 3 * w + 10) * w) := by
        have hjw : (φ.get j).length ≤ w := get_length_le_maxClauseWidth φ j
        refine (synthesis_clauseDiff h0 h1 hm1 fx fz fa hfx hfz hfa (φ.get j)).mono
          Set.Subset.rfl Set.Subset.rfl ?_
        exact Nat.mul_le_mul (by omega) hjw
      exact (syn_mul hsel (syn_add hind_y hdiff)).mono Set.Subset.rfl Set.Subset.rfl (by omega)
    have hsum := Synthesis.arith_sum Finset.univ _ _ h0 hterm
    exact hsum.mono Set.Subset.rfl (by simp [cnfWitnessEval]) (by simp)
  exact (synthesis_arith_base.trans hbody).mono Set.Subset.rfl Set.Subset.rfl
    (by simp only [cnfWitnessCost, w]; omega)

/-- **Unconditional `VNP` Membership of CNF `IPS` Certificates**: for every polynomially bounded
CNF family `F` over any commutative ring `R`, the canonical certificate family
`cnfCertificateFamily R F` belongs to Valiant's class `VNP R`. -/
theorem cnfCertificateFamily_mem_VNP (R : Type*) [CommRing R] {F : CNFFamily}
    (hF : F.IsPBounded) : cnfCertificateFamily R F ∈ VNP R := by
  obtain ⟨hn, hm, hw⟩ := hF
  refine ⟨F.numVars, fun k => cnfWitnessPoly R (F.formula k), ?_, fun _ => rfl⟩
  have hvars : PolynomiallyBounded (fun k =>
      F.numVars k + (F.formula k).length + F.numVars k + F.numVars k) := by
    fun_prop
  have hdeg : PolynomiallyBounded (fun k => (cnfWitnessPoly R (F.formula k)).totalDegree) :=
    PolynomiallyBounded.mono_of_le (by fun_prop : PolynomiallyBounded fun k =>
        (F.formula k).length * maxClauseWidth (F.formula k) + 2 * F.numVars k +
          maxClauseWidth (F.formula k) + 2)
      (fun k => totalDegree_cnfWitnessPoly_le R (F.formula k))
  have hcost : PolynomiallyBounded (fun k =>
      cnfWitnessCost (F.numVars k) (F.formula k).length (maxClauseWidth (F.formula k))) := by
    unfold cnfWitnessCost
    fun_prop
  exact VP.of_synthesis ⟨hvars, hdeg⟩ hcost _ (fun _ => rfl)
    (fun k => synthesis_cnfWitnessPoly R (F.formula k))

end CNFWitness

/-- **Upper-Bound Transfer (`VNP ⊆ VP → poly-size IPS`)**: if `VNP R ⊆ VP R`, then every
polynomially bounded unsatisfiable CNF family `F` admits a family of `IPS` refutations over `R`
of polynomially bounded circuit size. -/
theorem VNP_subset_VP_implies_polyBounded_ips_cnf (R : Type*) [CommRing R]
    (hcollapse : VNP R ⊆ VP R) {F : CNFFamily} (hF : F.IsPBounded)
    (hunsat : ∀ k, ¬ (F.formula k).Satisfiable) :
    ∃ prf : ∀ k, Refutation (fun j => ((F.formula k).get j).toBoolPoly R),
      PolynomiallyBounded (fun k => (prf k).size) := by
  have hVP : cnfCertificateFamily R F ∈ VP R := hcollapse (cnfCertificateFamily_mem_VNP R hF)
  obtain ⟨_, c, hc_size, hc_poly⟩ := hVP
  dsimp only [cnfCertificateFamily] at c hc_poly
  refine ⟨fun k => ⟨c k, ?_, ?_⟩, hc_size⟩
  · rw [hc_poly k]
    exact cnfCertificateFamily_zero_subst R F k
  · rw [hc_poly k]
    exact cnfCertificateFamily_full_subst R F k (hunsat k)

/-- **Algebraic Circuit Lower Bound from `IPS` Lower Bounds (`¬ (VNP ⊆ VP)`)**: if there exists a
polynomially bounded family `F` of unsatisfiable CNF formulas admitting no polynomially bounded
family of `IPS` refutations over `R`, then `¬ (VNP R ⊆ VP R)`. -/
theorem not_VNP_subset_VP_of_superpoly_ips_cnf (R : Type*) [CommRing R]
    {F : CNFFamily} (hF : F.IsPBounded) (hunsat : ∀ k, ¬ (F.formula k).Satisfiable)
    (hlb : ¬ ∃ prf : ∀ k, Refutation (fun j => ((F.formula k).get j).toBoolPoly R),
      PolynomiallyBounded (fun k => (prf k).size)) :
    ¬ (VNP R ⊆ VP R) :=
  fun hcollapse => hlb (VNP_subset_VP_implies_polyBounded_ips_cnf R hcollapse hF hunsat)

/-- **Valiant Separation from `IPS` Lower Bounds (`VP R ≠ VNP R`)**: superpolynomial `IPS`
refutation lower bounds for any polynomially bounded unsatisfiable CNF family separate `VP R` from
`VNP R`. -/
theorem VP_ne_VNP_of_superpoly_ips_cnf (R : Type*) [CommRing R]
    {F : CNFFamily} (hF : F.IsPBounded) (hunsat : ∀ k, ¬ (F.formula k).Satisfiable)
    (hlb : ¬ ∃ prf : ∀ k, Refutation (fun j => ((F.formula k).get j).toBoolPoly R),
      PolynomiallyBounded (fun k => (prf k).size)) :
    VP R ≠ VNP R :=
  fun heq => not_VNP_subset_VP_of_superpoly_ips_cnf R hF hunsat hlb (heq ▸ Set.Subset.rfl)

/-- Non-vacuity witness for `CNFFamily` and `cnfCertificateFamily_mem_VNP`: the constant family
repeating the 1-variable unsatisfiable CNF `[[(0, true)], [(0, false)]]` is polynomially bounded,
unsatisfiable at every index, and its canonical certificate family lies in `VNP R`. -/
@[expose] def unitContradictionCNFFamily : CNFFamily where
  numVars _ := 1
  formula _ := unitContradictionCNF

theorem unitContradictionCNFFamily_props (R : Type*) [CommRing R] :
    unitContradictionCNFFamily.IsPBounded ∧
      (∀ k, ¬ (unitContradictionCNFFamily.formula k).Satisfiable) ∧
      cnfCertificateFamily R unitContradictionCNFFamily ∈ VNP R := by
  have hpb : unitContradictionCNFFamily.IsPBounded :=
    ⟨PolynomiallyBounded.const 1, PolynomiallyBounded.const 2, PolynomiallyBounded.const 1⟩
  have hunsat : ∀ k, ¬ (unitContradictionCNFFamily.formula k).Satisfiable := by
    intro _ ⟨x, hx⟩
    dsimp only [unitContradictionCNFFamily, unitContradictionCNF] at x hx
    have h0 : Clause.eval x ([(0, true)] : Clause (Fin 1)) = true :=
      (CNF.eval_eq_true_iff _ _).mp hx _ (by simp)
    have h1 : Clause.eval x ([(0, false)] : Clause (Fin 1)) = true :=
      (CNF.eval_eq_true_iff _ _).mp hx _ (by simp)
    cases hx0 : x 0 <;> simp [Clause.eval, Literal.eval, hx0] at h0 h1
  exact ⟨hpb, hunsat, cnfCertificateFamily_mem_VNP R hpb⟩

/-! ### Superpolynomial Frege and Extended Frege Lower Bounds from IPS Lower Bounds -/

/-- Superpolynomial `IPS` refutation lower bounds imply superpolynomial Frege refutation lower
bounds (measured by total formula size `(L.map propSize).sum`). -/
theorem superpoly_frege_of_superpoly_ips (R : Type*) [CommRing R]
    {nv nc : ℕ → ℕ} (Γ : ∀ k, Fin (nc k) → Proposition (Fin (nv k)))
    (hlb : ¬ ∃ prf : ∀ k, Refutation (fun j => propUnsatPoly R (Γ k j)),
      PolynomiallyBounded (fun k => (prf k).size)) :
    ¬ ∃ (L : ∀ k, List (Proposition (Fin (nv k)))),
      (∀ k, Frege.IsProof (List.ofFn (Γ k)) (L k) ∧ (⊥ : Proposition (Fin (nv k))) ∈ L k) ∧
      PolynomiallyBounded (fun k => ((L k).map propSize).sum) := by
  rintro ⟨L, hL, hpoly⟩
  choose prf hsz using fun k => exists_ipsRefutation_of_frege (R := R) (Γ k) (hL k).1 (hL k).2
  refine hlb ⟨prf, PolynomiallyBounded.mono_of_le (by fun_prop :
      PolynomiallyBounded fun k => 34 * ((L k).map propSize).sum + 3) hsz⟩

/-- Superpolynomial `IPS` refutation lower bounds imply superpolynomial Extended Frege refutation
lower bounds (measured by total proof size plus extension-definition size). -/
theorem superpoly_extendedFrege_of_superpoly_ips (R : Type*) [CommRing R]
    {nv nc : ℕ → ℕ} (Γ : ∀ k, Fin (nc k) → Proposition (Fin (nv k)))
    (hlb : ¬ ∃ prf : ∀ k, Refutation (fun j => propUnsatPoly R (Γ k j)),
      PolynomiallyBounded (fun k => (prf k).size)) :
    ¬ ∃ (ext : ℕ → ℕ) (D : ∀ k, ExtendedFrege.Definitions (nv k) (ext k))
        (L : ∀ k, List (Proposition (Fin (nv k + ext k)))),
      (∀ k, ExtendedFrege.IsProof (Γ k) (D k) (L k) ∧
        (⊥ : Proposition (Fin (nv k + ext k))) ∈ L k) ∧
      PolynomiallyBounded (fun k =>
        ((L k).map propSize).sum + (∑ r : Fin (ext k), propSize (D k r)) + ext k) := by
  rintro ⟨ext, D, L, hL, hpoly⟩
  choose prf hsz using fun k =>
    ExtendedFrege.exists_ipsRefutation (R := R) (Γ k) (D k) (hL k).1 (hL k).2
  refine hlb ⟨prf, PolynomiallyBounded.mono_of_le (by fun_prop :
      PolynomiallyBounded fun k =>
        34 * (((L k).map propSize).sum + (∑ r : Fin (ext k), propSize (D k r)) + ext k) + 8)
      fun k => (hsz k).trans (by omega)⟩

/-! ### Bidirectional Formal and Functional Circuit Lower Bound Equivalences -/

/-- **Bidirectional Formal Certificate Equivalence**: a family of polynomial systems admits
polynomially bounded `IPS` refutations over `R` if and only if there exists a family of formal
`IPS` certificate polynomials (`P(x, 0, 0) = 0` and `P(x, F, X^2 - X) = 1`) computed by
polynomially bounded arithmetic circuits over `R`. -/
theorem exists_polyBounded_ips_iff_exists_polyCircuit_cert (R : Type*) [CommRing R]
    {nv nc : ℕ → ℕ} (F : ∀ k, Fin (nc k) → MvPolynomial (Fin (nv k)) R) :
    (∃ prf : ∀ k, Refutation (F k), PolynomiallyBounded (fun k => (prf k).size)) ↔
      ∃ (P : ∀ k, MvPolynomial (Fin (nv k + nc k + nv k)) R),
        (∀ k, aeval (zeroSubst (nv k) (nc k) R) (P k) = 0 ∧
          aeval (fullSubst (F k)) (P k) = 1) ∧
        ∃ c : ∀ k, Circuit (arithSignature R) (nv k + nc k + nv k) 1,
          PolynomiallyBounded (fun k => (c k).size) ∧ ∀ k, (c k).polynomial 0 = P k := by
  constructor
  · rintro ⟨prf, hpoly⟩
    exact ⟨fun k => (prf k).circuit.polynomial 0,
      fun k => ⟨(prf k).zero_subst, (prf k).full_subst⟩,
      fun k => (prf k).circuit, hpoly, fun _ => rfl⟩
  · rintro ⟨P, hP, c, hc_size, hc_poly⟩
    exact ⟨fun k => ⟨c k, (hc_poly k).symm ▸ (hP k).1, (hc_poly k).symm ▸ (hP k).2⟩, hc_size⟩

/-- **Bidirectional `VP` Equivalence for Degree-Bounded `IPS`**: for a family of polynomial systems
with polynomially bounded dimensions, there exist polynomially bounded `IPS` refutations of
polynomially bounded formal degree if and only if there exists a family of formal `IPS` certificate
polynomials in `VP R`. -/
theorem exists_polyBounded_deg_ips_iff_exists_cert_mem_VP (R : Type*) [CommRing R]
    {nv nc : ℕ → ℕ} (hnv : PolynomiallyBounded nv) (hnc : PolynomiallyBounded nc)
    (F : ∀ k, Fin (nc k) → MvPolynomial (Fin (nv k)) R) :
    (∃ prf : ∀ k, Refutation (F k),
        PolynomiallyBounded (fun k => (prf k).size) ∧
        PolynomiallyBounded (fun k => ((prf k).circuit.polynomial 0).totalDegree)) ↔
      ∃ (P : ∀ k, MvPolynomial (Fin (nv k + nc k + nv k)) R),
        (∀ k, aeval (zeroSubst (nv k) (nc k) R) (P k) = 0 ∧
          aeval (fullSubst (F k)) (P k) = 1) ∧
        (⟨fun k => nv k + nc k + nv k, P⟩ : PolynomialFamily R) ∈ VP R := by
  constructor
  · rintro ⟨prf, hsz, hdeg⟩
    refine ⟨fun k => (prf k).circuit.polynomial 0,
      fun k => ⟨(prf k).zero_subst, (prf k).full_subst⟩, ?_⟩
    exact ⟨⟨by fun_prop, hdeg⟩, fun k => (prf k).circuit, hsz, fun _ => rfl⟩
  · rintro ⟨P, hP, ⟨⟨_, hdeg⟩, c, hc_size, hc_poly⟩⟩
    refine ⟨fun k => ⟨c k, (hc_poly k).symm ▸ (hP k).1, (hc_poly k).symm ▸ (hP k).2⟩, hc_size, ?_⟩
    exact hdeg.mono_of_le fun k => by rw [hc_poly k]

/-- Predicate that `g` computes the functional reciprocal `x ↦ (f(x))⁻¹` at every point of the
Boolean hypercube `{0, 1}^n`, together with non-vanishing of `f` on `{0, 1}^n`. -/
@[expose] def ComputesFunctionalInverse {n : ℕ} {K : Type*} [Field K]
    (f g : MvPolynomial (Fin n) K) : Prop :=
  (∀ x : Fin n → Bool, eval (bitPoint x) f ≠ 0) ∧
    ∀ x : Fin n → Bool, eval (bitPoint x) g = (eval (bitPoint x) f)⁻¹

/-- Over a field `K`, `g * f - 1 ∈ boolIdeal (Fin n) K` if and only if `g` computes the functional
inverse of `f` on `{0, 1}^n`. -/
theorem mul_sub_one_mem_boolIdeal_iff_computesFunctionalInverse {n : ℕ} {K : Type*} [Field K]
    (f g : MvPolynomial (Fin n) K) :
    g * f - 1 ∈ boolIdeal (Fin n) K ↔ ComputesFunctionalInverse f g := by
  rw [mem_boolIdeal_iff_forall_eval_bitPoint]
  constructor
  · intro h
    refine ⟨fun x hfx => ?_, fun x => ?_⟩
    · have hx := h x
      simp [map_sub, map_mul, hfx] at hx
    · have hx := h x
      rw [map_sub, map_mul, map_one, sub_eq_zero] at hx
      exact eq_inv_of_mul_eq_one_left hx
  · rintro ⟨hnz, hinv⟩ x
    rw [map_sub, map_mul, map_one, hinv x, inv_mul_cancel₀ (hnz x), sub_self]

/-- **Exact Bidirectional Functional Circuit Equivalence for `BoolModLinearRefutation`**: over a
field `K`, a single equation `f = 0` has a Boolean-modular linear `IPS` refutation of gate size at
most `s` if and only if there is an arithmetic circuit of gate size at most `s` computing
`x ↦ (f(x))⁻¹` on `{0, 1}^n`. -/
theorem exists_boolModLinearRefutation_iff_exists_functionalInverse_circuit
    {n s : ℕ} {K : Type*} [Field K] (f : MvPolynomial (Fin n) K) :
    (∃ prf : BoolModLinearRefutation (fun _ : Fin 1 => f), (prf.g 0).size ≤ s) ↔
      ∃ c : Circuit (arithSignature K) n 1, c.size ≤ s ∧
        ComputesFunctionalInverse f (c.polynomial 0) := by
  constructor
  · rintro ⟨prf, hsz⟩
    refine ⟨prf.g 0, hsz, (mul_sub_one_mem_boolIdeal_iff_computesFunctionalInverse f _).mp ?_⟩
    simpa only [Fin.sum_univ_one] using prf.mod_boolIdeal
  · rintro ⟨c, hsz, hinv⟩
    refine ⟨⟨fun _ => c, ?_⟩, hsz⟩
    simpa only [Fin.sum_univ_one] using
      (mul_sub_one_mem_boolIdeal_iff_computesFunctionalInverse f (c.polynomial 0)).mpr hinv

/-- **Asymptotic Bidirectional Equivalence for Single-Equation Boolean-Modular Linear `IPS`**: a
family of single equations `f_k = 0` admits polynomially bounded `BoolModLinearRefutation`s if and
only if their functional reciprocals `x ↦ (f_k(x))⁻¹` on `{0, 1}^{n_k}` are computed by
polynomially bounded arithmetic circuits. -/
theorem exists_polyBounded_boolModLinearIPS_iff_exists_polyCircuit_functionalInverse
    {K : Type*} [Field K] {nv : ℕ → ℕ} (f : ∀ k, MvPolynomial (Fin (nv k)) K) :
    (∃ prf : ∀ k, BoolModLinearRefutation (fun _ : Fin 1 => f k),
        PolynomiallyBounded (fun k => ((prf k).g 0).size)) ↔
      ∃ c : ∀ k, Circuit (arithSignature K) (nv k) 1,
        PolynomiallyBounded (fun k => (c k).size) ∧
        ∀ k, ComputesFunctionalInverse (f k) ((c k).polynomial 0) := by
  constructor
  · rintro ⟨prf, hsz⟩
    refine ⟨fun k => (prf k).g 0, hsz, fun k => ?_⟩
    exact (mul_sub_one_mem_boolIdeal_iff_computesFunctionalInverse (f k) _).mp
      (by simpa only [Fin.sum_univ_one] using (prf k).mod_boolIdeal)
  · rintro ⟨c, hsz, hinv⟩
    refine ⟨fun k => ⟨fun _ => c k, ?_⟩, hsz⟩
    simpa only [Fin.sum_univ_one] using
      (mul_sub_one_mem_boolIdeal_iff_computesFunctionalInverse (f k) ((c k).polynomial 0)).mpr
        (hinv k)

/-- Substitution setting the Boolean-axiom placeholders `z_i` to `0` while keeping `x` and `y`. -/
noncomputable def dropBoolSubst (n m : ℕ) (R : Type*) [CommRing R] :
    Fin (n + m + n) → MvPolynomial (Fin (n + m)) R :=
  Fin.append X (fun _ => 0)

@[simp] theorem dropBoolSubst_varIdx {n m : ℕ} {R : Type*} [CommRing R] (i : Fin n) :
    dropBoolSubst n m R (varIdx (m := m) i) = X (Fin.castAdd m i) := by
  simp [dropBoolSubst, varIdx]

@[simp] theorem dropBoolSubst_eqIdx {n m : ℕ} {R : Type*} [CommRing R] (j : Fin m) :
    dropBoolSubst n m R (eqIdx (n := n) j) = X (Fin.natAdd n j) := by
  simp [dropBoolSubst, eqIdx]

@[simp] theorem dropBoolSubst_boolIdx {n m : ℕ} {R : Type*} [CommRing R] (i : Fin n) :
    dropBoolSubst n m R (boolIdx (m := m) i) = 0 := by
  simp [dropBoolSubst, boolIdx]

/-- Affine interpolation identity in the last variable `Fin.last n`: if every monomial in
`P.support` has individual degree at most `1` in `Fin.last n`, then
`P(X, f) = f * P(X, 1) + (1 - f) * P(X, 0)`. -/
theorem placeholder_degree_le_one_affine_decomp {n : ℕ} {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin (n + 1)) R) (hy1 : ∀ s ∈ P.support, s (Fin.last n) ≤ 1)
    (f : MvPolynomial (Fin n) R) :
    aeval (Fin.snoc X f) P =
      f * aeval (Fin.snoc X 1) P + (1 - f) * aeval (Fin.snoc X 0) P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg := hy1 s hs
  have hmon : ∀ (yval : MvPolynomial (Fin n) R),
      aeval (Fin.snoc X yval) (MvPolynomial.monomial s (P.coeff s)) =
        C (P.coeff s) * ((∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ s i.castSucc) *
          yval ^ s (Fin.last n)) := by
    intro yval
    rw [aeval_monomial, algebraMap_eq]
    congr 1
    have hprod_univ :
        (s.prod fun v e =>
          Fin.snoc (α := fun _ => MvPolynomial (Fin n) R) X yval v ^ e) =
          ∏ v : Fin (n + 1),
            Fin.snoc (α := fun _ => MvPolynomial (Fin n) R) X yval v ^ s v := by
      change (∏ v ∈ s.support,
        Fin.snoc (α := fun _ => MvPolynomial (Fin n) R) X yval v ^ s v) = _
      refine Finset.prod_subset (Finset.subset_univ _) fun v _ hv => ?_
      rw [Finsupp.notMem_support_iff.mp hv, pow_zero]
    rw [hprod_univ, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [hmon f, hmon 1, hmon 0]
  by_cases hy0 : s (Fin.last n) = 0
  · rw [hy0]
    simp only [pow_zero, mul_one]
    ring
  · have hy_eq1 : s (Fin.last n) = 1 := by omega
    rw [hy_eq1]
    simp only [pow_one, mul_one, mul_zero]
    ring

/-- **Functional Lower Bound Method for `y`-Linear / Multilinear `IPS`**: given any `IPS`
refutation `prf` of a single equation `f = 0` over a field `K` whose `z ↦ 0` specialization
`P(x, y) := C(x, y, 0)` has degree at most `1` in `y` (in particular whenever `P` is multilinear),
projecting `(x, y, z) ↦ (x, 1, 0)` yields an arithmetic circuit of size at most `prf.size + 2`
computing the functional reciprocal `x ↦ (f(x))⁻¹` on `{0, 1}^n`. -/
theorem yLinear_ips_functional_lower_bound {n : ℕ} {K : Type*} [Field K]
    (f : MvPolynomial (Fin n) K) (prf : Refutation (fun _ : Fin 1 => f))
    (hy1 : ∀ s ∈ (aeval (dropBoolSubst n 1 K) (prf.circuit.polynomial 0)).support,
      s (Fin.last n) ≤ 1) :
    ∃ c : Circuit (arithSignature K) n 1,
      c.size ≤ prf.size + 2 ∧ ComputesFunctionalInverse f (c.polynomial 0) := by
  let outFn : Fin (n + 1 + n) → PolyFn n K :=
    Fin.append (Fin.append (fun i x => x i) (fun _ _ => 1)) (fun _ _ => 0)
  have hsyn : Synthesis (arithInterpretationWith K C) (inputs n) (Set.range outFn) 2 := by
    have h10 : Synthesis (arithInterpretationWith K C) (inputs n)
        ({fun _ => (1 : MvPolynomial (Fin n) K)} ∪ {fun _ => (0 : MvPolynomial (Fin n) K)}) 2 := by
      have h1 : Synthesis (arithInterpretationWith K C) (inputs n)
          {fun _ => (1 : MvPolynomial (Fin n) K)} 1 := by
        simpa only [map_one] using (Synthesis.arith_const (K := K) (constant := C) (1 : K))
      have h0 : Synthesis (arithInterpretationWith K C) (inputs n)
          {fun _ => (0 : MvPolynomial (Fin n) K)} 1 := by
        simpa only [map_zero] using (Synthesis.arith_const (K := K) (constant := C) (0 : K))
      exact h1.union h0
    refine (h10.trans (Synthesis.of_subset (t := Set.range outFn) ?_)).mono
      Set.Subset.rfl Set.Subset.rfl (by omega)
    rintro _ ⟨idx, rfl⟩
    induction idx using Fin.addCases with
    | left idx' =>
      induction idx' using Fin.addCases with
      | left i =>
        exact Or.inl ⟨i, by simp [outFn]⟩
      | right j =>
        exact Or.inr (Or.inl (by simp [outFn]))
    | right i =>
      exact Or.inr (Or.inr (by simp [outFn]))
  obtain ⟨c_proj, hc_proj, hsz_proj⟩ := hsyn.exists_circuit_outputs
  let c : Circuit (arithSignature K) n 1 := prf.circuit.comp c_proj
  refine ⟨c, ?_, ?_⟩
  · change (prf.circuit.comp c_proj).size ≤ prf.circuit.size + 2
    rw [Circuit.size_comp]
    omega
  · let P : MvPolynomial (Fin (n + 1)) K := aeval (dropBoolSubst n 1 K) (prf.circuit.polynomial 0)
    have hcomp : ∀ yval : MvPolynomial (Fin n) K,
        aeval (Fin.snoc X yval) P =
          aeval (Fin.append (Fin.append X (fun _ : Fin 1 => yval)) (fun _ : Fin n => 0))
            (prf.circuit.polynomial 0) := by
      intro yval
      dsimp only [P]
      rw [aeval_comp_aeval]
      congr 2
      funext idx
      induction idx using Fin.addCases with
      | left idx' =>
        induction idx' using Fin.addCases with
        | left i =>
          have hcast : Fin.castAdd 1 i = i.castSucc := rfl
          simp only [dropBoolSubst, Fin.append_left, aeval_X]
          rw [hcast, Fin.snoc_castSucc]
        | right j =>
          have hj : j = 0 := Subsingleton.elim j 0
          subst hj
          have hlast : Fin.natAdd n (0 : Fin 1) = Fin.last n := by ext; simp
          simp only [dropBoolSubst, Fin.append_left, Fin.append_right, aeval_X]
          rw [hlast, Fin.snoc_last]
      | right i =>
        simp [dropBoolSubst]
    have hP0 : aeval (Fin.snoc (X : Fin n → MvPolynomial (Fin n) K) 0) P = 0 := by
      rw [hcomp 0]
      have hz : (Fin.append (Fin.append (X : Fin n → MvPolynomial (Fin n) K) (fun _ : Fin 1 => 0))
          (fun _ : Fin n => 0)) = zeroSubst n 1 K := by
        funext idx
        induction idx using Fin.addCases with
        | left idx' =>
          induction idx' using Fin.addCases with
          | left i => simp [zeroSubst]
          | right j => simp [zeroSubst]
        | right i => simp [zeroSubst]
      rw [hz]
      exact prf.zero_subst
    have hc_poly : c.polynomial 0 = aeval (Fin.snoc (X : Fin n → MvPolynomial (Fin n) K) 1) P := by
      rw [hcomp 1]
      change (prf.circuit.comp c_proj).polynomial 0 = _
      rw [Circuit.polynomial, Circuit.eval_comp, ← Circuit.aeval_polynomial_mvPolynomial]
      congr 2
      funext idx
      have hidx := congrFun (hc_proj X) idx
      rw [hidx]
      induction idx using Fin.addCases with
      | left idx' =>
        induction idx' using Fin.addCases with
        | left i => simp [outFn]
        | right j => simp [outFn]
      | right i => simp [outFn]
    have hPf : aeval (Fin.snoc (X : Fin n → MvPolynomial (Fin n) K) f) P =
        f * c.polynomial 0 := by
      rw [placeholder_degree_le_one_affine_decomp P hy1 f, ← hc_poly, hP0, mul_zero, add_zero]
    refine (mul_sub_one_mem_boolIdeal_iff_computesFunctionalInverse f (c.polynomial 0)).mp ?_
    rw [mem_boolIdeal_iff_forall_eval_bitPoint]
    intro x
    have hev_Pf := congrArg (eval (bitPoint x)) hPf
    rw [hcomp f, eval_aeval_eq, map_mul] at hev_Pf
    have hev_full := congrArg (eval (bitPoint x)) prf.full_subst
    rw [eval_aeval_eq, map_one] at hev_full
    have hpt :
        (fun idx : Fin (n + 1 + n) =>
          eval (bitPoint x) (Fin.append (Fin.append X (fun _ : Fin 1 => f))
            (fun _ : Fin n => 0) idx)) =
        (fun idx : Fin (n + 1 + n) =>
          eval (bitPoint x) (fullSubst (fun _ : Fin 1 => f) idx)) := by
      funext idx
      induction idx using Fin.addCases with
      | left idx' =>
        induction idx' using Fin.addCases with
        | left i => simp [fullSubst]
        | right j => simp [fullSubst]
      | right i =>
        simp [fullSubst, boolAxiom, bitPoint, bitVal_pow _ two_ne_zero]
    rw [hpt, hev_full] at hev_Pf
    rw [map_sub, map_mul, map_one, mul_comm, ← hev_Pf, sub_self]

/-! ### Constructive Multilinearization and the Boolean-Ideal Multilinear-Slice Obstruction -/

/-- Indicator exponent vector `∑_{i ∈ S} e_i : σ →₀ ℕ` of a subset `S : Finset σ`. -/
noncomputable def indMonomial {σ : Type*} (S : Finset σ) : σ →₀ ℕ :=
  ∑ i ∈ S, Finsupp.single i 1

@[simp] theorem indMonomial_empty {σ : Type*} : indMonomial (∅ : Finset σ) = 0 := by
  simp [indMonomial]

theorem indMonomial_insert {σ : Type*} [DecidableEq σ] {a : σ} {S : Finset σ} (ha : a ∉ S) :
    indMonomial (insert a S) = Finsupp.single a 1 + indMonomial S := by
  simp [indMonomial, Finset.sum_insert ha]

theorem indMonomial_apply {σ : Type*} [DecidableEq σ] (S : Finset σ) (i : σ) :
    indMonomial S i = if i ∈ S then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [indMonomial_insert ha, Finsupp.add_apply, ih]
    by_cases hai : a = i
    · subst hai; simp [ha]
    · simp [Finsupp.single_eq_of_ne (Ne.symm hai), Ne.symm hai]

@[simp] theorem indMonomial_le_one {σ : Type*} (S : Finset σ) (i : σ) :
    indMonomial S i ≤ 1 := by
  classical
  rw [indMonomial_apply]
  split_ifs <;> omega

@[simp] theorem support_indMonomial {σ : Type*} (S : Finset σ) :
    (indMonomial S).support = S := by
  classical
  ext i
  simp [Finsupp.mem_support_iff, indMonomial_apply]

theorem indMonomial_injective {σ : Type*} :
    Function.Injective (indMonomial : Finset σ → (σ →₀ ℕ)) := fun A B h => by
  rw [← support_indMonomial A, ← support_indMonomial B, h]

@[simp] theorem degree_indMonomial {σ : Type*} (S : Finset σ) :
    Finsupp.degree (indMonomial S) = S.card := by
  classical
  rw [Finsupp.degree_apply, support_indMonomial]
  calc (∑ i ∈ S, indMonomial S i) = ∑ _i ∈ S, 1 :=
        Finset.sum_congr rfl fun i hi => by simp [indMonomial_apply, hi]
    _ = S.card := by simp

private theorem indMonomial_support_of_le_one {σ : Type*} {s : σ →₀ ℕ}
    (hs : ∀ i, s i ≤ 1) : indMonomial s.support = s := by
  classical
  ext i
  rw [indMonomial_apply]
  by_cases hi : i ∈ s.support
  · simp only [hi, ↓reduceIte]
    have hne : s i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hle := hs i
    omega
  · simp only [hi, ↓reduceIte]
    exact (Finsupp.notMem_support_iff.mp hi).symm

/-- Squarefree multilinear monomial `∏_{i ∈ S} X_i`. -/
noncomputable def setMonomial {σ : Type*} (R : Type*) [CommSemiring R] (S : Finset σ) :
    MvPolynomial σ R :=
  ∏ i ∈ S, X i

@[simp] theorem setMonomial_empty {σ : Type*} (R : Type*) [CommSemiring R] :
    setMonomial R (∅ : Finset σ) = 1 := by
  simp [setMonomial]

theorem setMonomial_insert {σ : Type*} [DecidableEq σ] (R : Type*) [CommSemiring R]
    {a : σ} {S : Finset σ} (ha : a ∉ S) :
    setMonomial R (insert a S) = X a * setMonomial R S := by
  simp [setMonomial, Finset.prod_insert ha]

theorem setMonomial_eq_monomial {σ : Type*} (R : Type*) [CommSemiring R]
    (S : Finset σ) :
    setMonomial R S = MvPolynomial.monomial (indMonomial S) (1 : R) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [setMonomial, indMonomial]
  | @insert a T ha ih =>
    rw [setMonomial_insert R ha, indMonomial_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

theorem setMonomial_mem_restrictDegree {σ : Type*} (R : Type*) [CommSemiring R]
    (S : Finset σ) : setMonomial R S ∈ restrictDegree σ R 1 := by
  classical
  rw [setMonomial_eq_monomial, mem_restrictDegree]
  intro m hm i
  rw [mem_support_iff, coeff_monomial] at hm
  split_ifs at hm with h
  · subst h; exact indMonomial_le_one S i
  · exact False.elim (hm rfl)

theorem isHomogeneous_setMonomial {σ : Type*} (R : Type*) [CommSemiring R]
    (S : Finset σ) : (setMonomial R S).IsHomogeneous S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [setMonomial] using MvPolynomial.isHomogeneous_one σ R
  | @insert a T ha ih =>
    rw [setMonomial_insert R ha, Finset.card_insert_of_notMem ha, Nat.add_comm T.card 1]
    exact (MvPolynomial.isHomogeneous_X R a).mul ih

theorem setMonomial_ne_zero {σ : Type*} (R : Type*) [CommSemiring R]
    [Nontrivial R] (S : Finset σ) : setMonomial R S ≠ 0 := by
  classical
  intro hz
  have hc : (setMonomial R S).coeff (indMonomial S) = 1 := by
    rw [setMonomial_eq_monomial, coeff_monomial]
    simp only [↓reduceIte]
  rw [hz] at hc
  simp at hc

/-- Constructive multilinearization `R`-linear map: caps every nonzero exponent in each monomial to
`1`, mapping `monomial s c ↦ monomial (indMonomial s.support) c`. -/
noncomputable def multilinearize (n : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial (Fin n) R →ₗ[R] MvPolynomial (Fin n) R where
  toFun p := ∑ s ∈ p.support, MvPolynomial.monomial (indMonomial s.support) (p.coeff s)
  map_add' p q := by
    let W := p.support ∪ q.support ∪ (p + q).support
    have hsub_p : p.support ⊆ W := Finset.subset_union_left.trans Finset.subset_union_left
    have hsub_q : q.support ⊆ W := Finset.subset_union_right.trans Finset.subset_union_left
    have hsub_pq : (p + q).support ⊆ W := Finset.subset_union_right
    have hp : (∑ s ∈ p.support, MvPolynomial.monomial (indMonomial s.support) (p.coeff s)) =
        ∑ s ∈ W, MvPolynomial.monomial (indMonomial s.support) (p.coeff s) :=
      Finset.sum_subset hsub_p fun s _ hs => by rw [notMem_support_iff.mp hs, monomial_zero]
    have hq : (∑ s ∈ q.support, MvPolynomial.monomial (indMonomial s.support) (q.coeff s)) =
        ∑ s ∈ W, MvPolynomial.monomial (indMonomial s.support) (q.coeff s) :=
      Finset.sum_subset hsub_q fun s _ hs => by rw [notMem_support_iff.mp hs, monomial_zero]
    have hpq : (∑ s ∈ (p + q).support,
          MvPolynomial.monomial (indMonomial s.support) ((p + q).coeff s)) =
        ∑ s ∈ W, MvPolynomial.monomial (indMonomial s.support) ((p + q).coeff s) :=
      Finset.sum_subset hsub_pq fun s _ hs => by rw [notMem_support_iff.mp hs, monomial_zero]
    rw [hpq, hp, hq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by simp [map_add]
  map_smul' r p := by
    let W := p.support ∪ (r • p).support
    have hp : (∑ s ∈ p.support, MvPolynomial.monomial (indMonomial s.support) (p.coeff s)) =
        ∑ s ∈ W, MvPolynomial.monomial (indMonomial s.support) (p.coeff s) :=
      Finset.sum_subset Finset.subset_union_left fun s _ hs => by
        rw [notMem_support_iff.mp hs, monomial_zero]
    have hrp : (∑ s ∈ (r • p).support,
          MvPolynomial.monomial (indMonomial s.support) ((r • p).coeff s)) =
        ∑ s ∈ W, MvPolynomial.monomial (indMonomial s.support) ((r • p).coeff s) :=
      Finset.sum_subset Finset.subset_union_right fun s _ hs => by
        rw [notMem_support_iff.mp hs, monomial_zero]
    simp only [RingHom.id_apply]
    rw [hrp, hp, Finset.smul_sum]
    exact Finset.sum_congr rfl fun s _ => by simp [smul_monomial]

@[simp] theorem multilinearize_monomial {n : ℕ} {R : Type*} [CommRing R] (s : Fin n →₀ ℕ) (c : R) :
    multilinearize n R (MvPolynomial.monomial s c) =
      MvPolynomial.monomial (indMonomial s.support) c := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hsupp : (MvPolynomial.monomial s c).support = {s} :=
      support_monomial_subset.antisymm fun d hd => by
        rw [Finset.mem_singleton] at hd
        subst hd
        rw [mem_support_iff, coeff_monomial]
        simpa only [↓reduceIte] using hc
    simp [multilinearize, hsupp]

@[simp] theorem multilinearize_C {n : ℕ} {R : Type*} [CommRing R] (c : R) :
    multilinearize n R (C c) = C c := by
  rw [← monomial_zero', multilinearize_monomial]
  simp

@[simp] theorem multilinearize_one {n : ℕ} {R : Type*} [CommRing R] :
    multilinearize n R 1 = 1 :=
  multilinearize_C 1

@[simp] theorem multilinearize_X {n : ℕ} {R : Type*} [CommRing R] (i : Fin n) :
    multilinearize n R (X i) = X i := by
  rw [MvPolynomial.X, multilinearize_monomial]
  have hsupp : (Finsupp.single i (1 : ℕ)).support = {i} := by
    ext j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Ne.symm hij]
  rw [hsupp]
  simp [indMonomial]

theorem multilinearize_mem_restrictDegree {n : ℕ} {R : Type*} [CommRing R]
    (p : MvPolynomial (Fin n) R) : multilinearize n R p ∈ restrictDegree (Fin n) R 1 := by
  induction p using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [multilinearize_monomial, ← mul_one c, ← C_mul_monomial, ← setMonomial_eq_monomial, C_mul']
    exact Submodule.smul_mem _ _ (setMonomial_mem_restrictDegree R s.support)
  | add p q hp hq =>
    rw [map_add]
    exact Submodule.add_mem _ hp hq

theorem eval_multilinearize_bitPoint {n : ℕ} {R : Type*} [CommRing R]
    (p : MvPolynomial (Fin n) R) (x : Fin n → Bool) :
    eval (bitPoint x) (multilinearize n R p) = eval (bitPoint x) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [multilinearize_monomial, eval_monomial, eval_monomial]
    congr 1
    rw [Finsupp.prod, Finsupp.prod, support_indMonomial]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hsi : s i ≠ 0 := Finsupp.mem_support_iff.mp hi
    rw [indMonomial_apply]
    simp only [hi, ↓reduceIte, pow_one, bitPoint, bitVal_pow _ hsi]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq]

theorem sub_multilinearize_mem_boolIdeal {n : ℕ} {R : Type*} [CommRing R]
    (p : MvPolynomial (Fin n) R) : p - multilinearize n R p ∈ boolIdeal (Fin n) R := by
  rw [mem_boolIdeal_iff_forall_eval_bitPoint]
  intro x
  rw [map_sub, eval_multilinearize_bitPoint, sub_self]

/-- Constructive multilinearization coincides with the canonical multilinear extension of `p` on
the Boolean cube. -/
theorem multilinearize_eq_multilinearExtension {n : ℕ} {R : Type*} [CommRing R]
    (p : MvPolynomial (Fin n) R) :
    multilinearize n R p = multilinearExtension (fun x => eval (bitPoint x) p) :=
  eq_of_mem_restrictDegree_of_forall_eval_bitPoint
    (multilinearize_mem_restrictDegree p) (multilinearExtension_mem_restrictDegree _)
    fun x => by rw [eval_multilinearize_bitPoint, eval_multilinearExtension]

theorem multilinearize_eq_iff_sub_mem_boolIdeal {n : ℕ} {R : Type*} [CommRing R]
    (p q : MvPolynomial (Fin n) R) :
    multilinearize n R p = multilinearize n R q ↔ p - q ∈ boolIdeal (Fin n) R := by
  rw [mem_boolIdeal_iff_forall_eval_bitPoint]
  constructor
  · intro h x
    rw [map_sub, ← eval_multilinearize_bitPoint p x, ← eval_multilinearize_bitPoint q x, h,
      sub_self]
  · intro h
    refine eq_of_mem_restrictDegree_of_forall_eval_bitPoint
      (multilinearize_mem_restrictDegree p) (multilinearize_mem_restrictDegree q) fun x => ?_
    have hx := h x
    rw [map_sub, sub_eq_zero] at hx
    rw [eval_multilinearize_bitPoint, eval_multilinearize_bitPoint, hx]

/-- Multilinearization never increases `totalDegree`. -/
theorem totalDegree_multilinearize_le {n : ℕ} {R : Type*} [CommRing R]
    (p : MvPolynomial (Fin n) R) : (multilinearize n R p).totalDegree ≤ p.totalDegree := by
  change (∑ s ∈ p.support,
    MvPolynomial.monomial (indMonomial s.support) (p.coeff s)).totalDegree ≤ p.totalDegree
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  by_cases hc : p.coeff s = 0
  · simp [hc]
  · rw [totalDegree_monomial _ hc]
    have hdeg1 : ((indMonomial s.support).sum fun _ e => e) = s.support.card := by
      change ∑ i ∈ (indMonomial s.support).support, indMonomial s.support i = s.support.card
      rw [← Finsupp.degree_apply, degree_indMonomial]
    rw [hdeg1]
    have hcard : s.support.card ≤ (s.sum fun _ e => e) := by
      change s.support.card ≤ ∑ i ∈ s.support, s i
      calc s.support.card = ∑ _i ∈ s.support, 1 := by simp
        _ ≤ ∑ i ∈ s.support, s i := Finset.sum_le_sum fun i hi => by
            have hne : s i ≠ 0 := Finsupp.mem_support_iff.mp hi
            omega
    exact hcard.trans (le_totalDegree hs)

/-- Prefix variable subset `{0, 1, ..., k - 1} ⊆ Fin n`. -/
@[expose] def prefixSet (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i.1 < k

/-- Tail variable subset `{1, ..., k - 1} ⊆ Fin n`. -/
@[expose] def tailSet (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => 1 ≤ i.1 ∧ i.1 < k

private theorem zero_notMem_tailSet {n k : ℕ} (h0 : 0 < n) :
    (⟨0, h0⟩ : Fin n) ∉ tailSet n k := by
  simp [tailSet]

private theorem insert_zero_tailSet_eq_prefixSet {n k : ℕ} (h0 : 0 < n) (hk : 1 ≤ k) :
    insert (⟨0, h0⟩ : Fin n) (tailSet n k) = prefixSet n k := by
  ext i
  simp only [Finset.mem_insert, tailSet, prefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨_, hik⟩)
    · exact hk
    · exact hik
  · intro hik
    by_cases hi0 : i.1 = 0
    · exact Or.inl (Fin.ext hi0)
    · exact Or.inr ⟨by omega, hik⟩

private theorem card_prefixSet {n k : ℕ} (hk : k ≤ n) : (prefixSet n k).card = k := by
  have himg : prefixSet n k = Finset.univ.map ⟨Fin.castLE hk, Fin.castLE_injective hk⟩ := by
    ext i
    simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hik => ⟨⟨i.1, hik⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.2⟩
  rw [himg, Finset.card_map, Finset.card_fin]

private theorem card_tailSet {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (tailSet n k).card = k - 1 := by
  have h0 : 0 < n := by omega
  have hcard := congrArg Finset.card (insert_zero_tailSet_eq_prefixSet h0 hk1)
  rw [Finset.card_insert_of_notMem (zero_notMem_tailSet h0), card_prefixSet hkn] at hcard
  omega

/-- The Boolean-ideal multilinear-slice obstruction polynomial
`q_{n, k} = (X_0^2 - X_0) * ∏_{1 ≤ i < k} X_i`. -/
noncomputable def obstructionPoly (n k : ℕ) (R : Type*) [CommRing R] (h0 : 0 < n) :
    MvPolynomial (Fin n) R :=
  boolAxiom ⟨0, h0⟩ * setMonomial R (tailSet n k)

theorem obstructionPoly_mem_boolIdeal {n k : ℕ} (R : Type*) [CommRing R] (h0 : 0 < n) :
    obstructionPoly n k R h0 ∈ boolIdeal (Fin n) R :=
  Ideal.mul_mem_right _ _ (X_sq_sub_X_mem_boolIdeal (Fin n) R ⟨0, h0⟩)

theorem obstructionPoly_eval_bitPoint_eq_zero {n k : ℕ} (R : Type*) [CommRing R] (h0 : 0 < n)
    (x : Fin n → Bool) : eval (bitPoint x) (obstructionPoly n k R h0) = 0 :=
  mem_boolIdeal_iff_forall_eval_bitPoint.mp (obstructionPoly_mem_boolIdeal R h0) x

/-- For `2 ≤ k ≤ n`, the degree-`k` homogeneous component of `obstructionPoly n k R` is
`- ∏_{i < k} X_i`. -/
theorem homogeneousComponent_obstructionPoly_eq_neg_setMonomial {n k : ℕ} (R : Type*)
    [CommRing R] (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    MvPolynomial.homogeneousComponent k (obstructionPoly n k R (by omega)) =
      -setMonomial R (prefixSet n k) := by
  have h0 : 0 < n := by omega
  have hk1 : 1 ≤ k := by omega
  let x0 : Fin n := ⟨0, h0⟩
  have hexpand : obstructionPoly n k R h0 =
      X x0 ^ 2 * setMonomial R (tailSet n k) - setMonomial R (prefixSet n k) := by
    unfold obstructionPoly boolAxiom
    rw [sub_mul, ← insert_zero_tailSet_eq_prefixSet h0 hk1,
      setMonomial_insert R (zero_notMem_tailSet h0)]
  rw [hexpand, map_sub]
  have hhom_upper : (X x0 ^ 2 * setMonomial R (tailSet n k)).IsHomogeneous (k + 1) := by
    have hx2 : (X x0 ^ 2 : MvPolynomial (Fin n) R).IsHomogeneous 2 := by
      rw [sq]
      exact (MvPolynomial.isHomogeneous_X R x0).mul (MvPolynomial.isHomogeneous_X R x0)
    have htail : (setMonomial R (tailSet n k)).IsHomogeneous (k - 1) := by
      simpa [card_tailSet hk1 hkn] using isHomogeneous_setMonomial R (tailSet n k)
    have hmul := hx2.mul htail
    rwa [show 2 + (k - 1) = k + 1 by omega] at hmul
  have hhom_lower : (setMonomial R (prefixSet n k)).IsHomogeneous k := by
    simpa [card_prefixSet hkn] using isHomogeneous_setMonomial R (prefixSet n k)
  rw [MvPolynomial.homogeneousComponent_of_mem hhom_upper,
    MvPolynomial.homogeneousComponent_of_mem hhom_lower]
  simp only [show ¬ k = k + 1 by omega, ↓reduceIte, zero_sub]

/-- Over `ZMod 2`, `obstructionPoly n k (ZMod 2)` lies in `boolIdeal`, yet its degree-`k`
homogeneous component is the nonzero multilinear monomial `+ ∏_{i < k} X_i`. -/
theorem homogeneousComponent_obstructionPoly_zmod2 {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    MvPolynomial.homogeneousComponent k (obstructionPoly n k (ZMod 2) (by omega)) =
        setMonomial (ZMod 2) (prefixSet n k) ∧
      setMonomial (ZMod 2) (prefixSet n k) ≠ 0 := by
  rw [homogeneousComponent_obstructionPoly_eq_neg_setMonomial (ZMod 2) hk2 hkn]
  have hneg : -setMonomial (ZMod 2) (prefixSet n k) = setMonomial (ZMod 2) (prefixSet n k) := by
    rw [← neg_one_smul (ZMod 2), show (-1 : ZMod 2) = 1 from rfl, one_smul]
  exact ⟨hneg, setMonomial_ne_zero (ZMod 2) (prefixSet n k)⟩

/-- **Non-Well-Definedness of Homogeneous Components Modulo `boolIdeal`**: for every `2 ≤ k ≤ n`
and nontrivial commutative ring `R`, there exist polynomials congruent modulo `boolIdeal` (hence
agreeing identically on `{0, 1}^n`) whose degree-`k` homogeneous components are both multilinear
yet formally distinct. -/
theorem homogeneousComponent_not_wellDefined_mod_boolIdeal {n k : ℕ} (R : Type*)
    [CommRing R] [Nontrivial R] (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    ∃ p q : MvPolynomial (Fin n) R,
      p - q ∈ boolIdeal (Fin n) R ∧
      (∀ x : Fin n → Bool, eval (bitPoint x) p = eval (bitPoint x) q) ∧
      MvPolynomial.homogeneousComponent k p ∈ restrictDegree (Fin n) R 1 ∧
      MvPolynomial.homogeneousComponent k q ∈ restrictDegree (Fin n) R 1 ∧
      MvPolynomial.homogeneousComponent k p ≠ MvPolynomial.homogeneousComponent k q := by
  refine ⟨obstructionPoly n k R (by omega), 0, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [sub_zero] using obstructionPoly_mem_boolIdeal R (k := k) (by omega)
  · intro x
    simp [obstructionPoly_eval_bitPoint_eq_zero]
  · rw [homogeneousComponent_obstructionPoly_eq_neg_setMonomial R hk2 hkn]
    exact Submodule.neg_mem _ (setMonomial_mem_restrictDegree R (prefixSet n k))
  · simp
  · rw [homogeneousComponent_obstructionPoly_eq_neg_setMonomial R hk2 hkn, map_zero]
    exact neg_ne_zero.mpr (setMonomial_ne_zero R (prefixSet n k))

/-! ### Symmetry-Based Nullstellensatz and IPS Degree Lower Bounds -/

/-- Variable-permutation invariance of a polynomial in `MvPolynomial (Fin n) R`. -/
@[expose] def IsSymmetricPoly (n : ℕ) {R : Type*} [CommSemiring R]
    (p : MvPolynomial (Fin n) R) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), rename σ p = p

/-- Degree-`k` elementary symmetric polynomial `∑_{|S| = k} ∏_{i ∈ S} X_i`. -/
noncomputable def esymmPoly (n k : ℕ) (R : Type*) [CommSemiring R] : MvPolynomial (Fin n) R :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, setMonomial R S

private theorem multilinear_eq_sum_setMonomial {n : ℕ} {R : Type*} [CommSemiring R]
    {p : MvPolynomial (Fin n) R} (hp : p ∈ restrictDegree (Fin n) R 1) :
    p = ∑ S : Finset (Fin n), C (p.coeff (indMonomial S)) * setMonomial R S := by
  have hml : ∀ s ∈ p.support, ∀ i, s i ≤ 1 := (mem_restrictDegree _ _ _).mp hp
  have hsupp : p.support ⊆ Finset.univ.image indMonomial := fun s hs =>
    Finset.mem_image.mpr ⟨s.support, Finset.mem_univ _, indMonomial_support_of_le_one (hml s hs)⟩
  conv_lhs => rw [p.as_sum]
  have hsum1 : (∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s)) =
      ∑ s ∈ Finset.univ.image indMonomial, MvPolynomial.monomial s (p.coeff s) :=
    Finset.sum_subset hsupp fun s _ hs => by rw [notMem_support_iff.mp hs, monomial_zero]
  rw [hsum1, Finset.sum_image (fun _ _ _ _ h => indMonomial_injective h)]
  exact Finset.sum_congr rfl fun S _ => by rw [setMonomial_eq_monomial, C_mul_monomial, mul_one]

private theorem rename_perm_mem_restrictDegree {n : ℕ} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin n)) {p : MvPolynomial (Fin n) R} (hp : p ∈ restrictDegree (Fin n) R 1) :
    rename σ p ∈ restrictDegree (Fin n) R 1 := by
  rw [mem_restrictDegree] at hp ⊢
  intro s hs i
  have hs_pre : Finsupp.mapDomain σ.symm s ∈ p.support := by
    rw [mem_support_iff] at hs ⊢
    have hmap : Finsupp.mapDomain σ (Finsupp.mapDomain σ.symm s) = s := by
      rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
    rw [← coeff_rename_mapDomain σ σ.injective p (Finsupp.mapDomain σ.symm s), hmap]
    exact hs
  have hle := hp (Finsupp.mapDomain σ.symm s) hs_pre (σ.symm i)
  rwa [Finsupp.mapDomain_apply_of_injective σ.symm.injective s i] at hle

/-- Multilinearization preserves variable symmetry. -/
theorem isSymmetric_multilinearize {n : ℕ} {R : Type*} [CommRing R]
    {f : MvPolynomial (Fin n) R} (hf : IsSymmetricPoly n f) :
    IsSymmetricPoly n (multilinearize n R f) := by
  intro σ
  refine eq_of_mem_restrictDegree_of_forall_eval_bitPoint
    (rename_perm_mem_restrictDegree σ (multilinearize_mem_restrictDegree f))
    (multilinearize_mem_restrictDegree f) fun x => ?_
  have hcomp : bitPoint (R := R) x ∘ σ = bitPoint (x ∘ σ) := rfl
  rw [eval_rename, hcomp, eval_multilinearize_bitPoint, eval_multilinearize_bitPoint]
  have hfσ := congrArg (eval (bitPoint x)) (hf σ)
  rwa [eval_rename, hcomp] at hfσ

/-- Over any commutative ring `R`, the unique multilinear functional inverse of a symmetric
polynomial modulo `boolIdeal` is itself symmetric. -/
theorem symmetric_functional_inverse_isSymmetric {n : ℕ} {R : Type*} [CommRing R]
    {f g : MvPolynomial (Fin n) R} (hf : IsSymmetricPoly n f)
    (hg : g ∈ restrictDegree (Fin n) R 1) (hinv : g * f - 1 ∈ boolIdeal (Fin n) R) :
    IsSymmetricPoly n g := by
  intro σ
  refine eq_of_mem_restrictDegree_of_forall_eval_bitPoint
    (rename_perm_mem_restrictDegree σ hg) hg fun x => ?_
  have hcomp : bitPoint (R := R) x ∘ σ = bitPoint (x ∘ σ) := rfl
  rw [eval_rename, hcomp]
  have hx := mem_boolIdeal_iff_forall_eval_bitPoint.mp hinv x
  rw [map_sub, map_mul, map_one, sub_eq_zero] at hx
  have hxσ := mem_boolIdeal_iff_forall_eval_bitPoint.mp hinv (x ∘ σ)
  rw [map_sub, map_mul, map_one, sub_eq_zero] at hxσ
  have hfσ := congrArg (eval (bitPoint x)) (hf σ)
  rw [eval_rename, hcomp] at hfσ
  rw [hfσ] at hxσ
  calc eval (bitPoint (x ∘ σ)) g
      = eval (bitPoint (x ∘ σ)) g * (eval (bitPoint x) g * eval (bitPoint x) f) := by
          rw [hx, mul_one]
    _ = eval (bitPoint x) g * (eval (bitPoint (x ∘ σ)) g * eval (bitPoint x) f) := by ring
    _ = eval (bitPoint x) g := by rw [hxσ, mul_one]

private theorem exists_perm_mapping_finset {n : ℕ} (A B : Finset (Fin n))
    (hcard : A.card = B.card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, σ i ∈ B ↔ i ∈ A := by
  have hcomp_card : ((Finset.univ : Finset (Fin n)) \ A).card =
      ((Finset.univ : Finset (Fin n)) \ B).card := by
    have hA := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    have hB := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
    omega
  have e1 : ↥A ≃ ↥B := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard])
  have e2 : ↥((Finset.univ : Finset (Fin n)) \ A) ≃ ↥((Finset.univ : Finset (Fin n)) \ B) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcomp_card])
  let σ : Equiv.Perm (Fin n) := {
    toFun := fun i =>
      if hi : i ∈ A then (e1 ⟨i, hi⟩).1
      else (e2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).1
    invFun := fun j =>
      if hj : j ∈ B then (e1.symm ⟨j, hj⟩).1
      else (e2.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).1
    left_inv := fun i => by
      by_cases hi : i ∈ A
      · simp only [hi, ↓reduceDIte, (e1 ⟨i, hi⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
      · have hnotB : (e2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).1 ∉ B :=
          (Finset.mem_sdiff.mp (e2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).2).2
        simp only [hi, ↓reduceDIte, hnotB, Subtype.coe_eta, Equiv.symm_apply_apply]
    right_inv := fun j => by
      by_cases hj : j ∈ B
      · simp only [hj, ↓reduceDIte, (e1.symm ⟨j, hj⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
      · have hnotA : (e2.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).1 ∉ A :=
          (Finset.mem_sdiff.mp (e2.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).2).2
        simp only [hj, ↓reduceDIte, hnotA, Subtype.coe_eta, Equiv.apply_symm_apply]
  }
  refine ⟨σ, fun i => ?_⟩
  by_cases hi : i ∈ A
  · simp only [σ, Equiv.coe_fn_mk, hi, ↓reduceDIte, iff_true]
    exact (e1 ⟨i, hi⟩).2
  · simp only [σ, Equiv.coe_fn_mk, hi, ↓reduceDIte, iff_false]
    exact (Finset.mem_sdiff.mp (e2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).2).2

private theorem coeff_indMonomial_eq_of_isSymmetric {n : ℕ} {R : Type*} [CommSemiring R]
    {p : MvPolynomial (Fin n) R} (hp : IsSymmetricPoly n p)
    {A B : Finset (Fin n)} (hcard : A.card = B.card) :
    p.coeff (indMonomial A) = p.coeff (indMonomial B) := by
  obtain ⟨σ, hσ⟩ := exists_perm_mapping_finset A B hcard
  have hmap : Finsupp.mapDomain σ (indMonomial A) = indMonomial B := by
    ext j
    have hpre : j = σ (σ.symm j) := (σ.apply_symm_apply j).symm
    conv_lhs => rw [hpre]
    rw [Finsupp.mapDomain_apply_of_injective σ.injective (indMonomial A) (σ.symm j),
      indMonomial_apply, indMonomial_apply]
    have hiff : σ.symm j ∈ A ↔ j ∈ B := by rw [← hσ (σ.symm j), σ.apply_symm_apply]
    by_cases hj : j ∈ B <;> simp [hj, hiff]
  have hcoeff := coeff_rename_mapDomain σ σ.injective p (indMonomial A)
  rw [hmap, hp σ] at hcoeff
  exact hcoeff.symm

/-- Every symmetric multilinear polynomial decomposes as a linear combination of elementary
symmetric polynomials. -/
theorem multilinear_symmetric_eq_sum_esymm {n : ℕ} {R : Type*} [CommSemiring R]
    {p : MvPolynomial (Fin n) R} (hml : p ∈ restrictDegree (Fin n) R 1)
    (hsym : IsSymmetricPoly n p) :
    ∃ c : ℕ → R, p = ∑ k ∈ Finset.range (n + 1), C (c k) * esymmPoly n k R := by
  refine ⟨fun k => if k ≤ n then p.coeff (indMonomial (prefixSet n k)) else 0, ?_⟩
  conv_lhs => rw [multilinear_eq_sum_setMonomial hml]
  unfold esymmPoly
  simp_rw [Finset.mul_sum]
  have hpart :
      (∑ k ∈ Finset.range (n + 1),
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          C (if k ≤ n then p.coeff (indMonomial (prefixSet n k)) else 0) *
            setMonomial R S) =
      ∑ k ∈ Finset.range (n + 1),
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          C (p.coeff (indMonomial S)) * setMonomial R S := by
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun S hS => ?_
    have hkn : k ≤ n := by rw [Finset.mem_range] at hk; omega
    simp only [hkn, ↓reduceIte]
    have hScard : S.card = (prefixSet n k).card := by
      rw [(Finset.mem_powersetCard.mp hS).2, card_prefixSet hkn]
    rw [coeff_indMonomial_eq_of_isSymmetric hsym hScard]
  rw [hpart]
  symm
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext S
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨fun _ => trivial,
      fun _ => ⟨S.card, Nat.lt_succ_of_le
        ((Finset.card_le_univ S).trans_eq (Fintype.card_fin n)),
        Finset.subset_univ S, rfl⟩⟩
  · intro k₁ _ k₂ _ hne T hT1 hT2 x hx
    exact False.elim (hne ((Finset.mem_powersetCard.mp (hT1 hx)).2.symm.trans
      (Finset.mem_powersetCard.mp (hT2 hx)).2))

private theorem top_coeff_ne_zero_of_isSymmetric_mem_restrictDegree {n : ℕ} {R : Type*}
    [CommSemiring R] {p : MvPolynomial (Fin n) R} (hp_ne : p ≠ 0)
    (hml : p ∈ restrictDegree (Fin n) R 1) (hsym : IsSymmetricPoly n p) :
    ∃ γ : R, γ ≠ 0 ∧ ∀ A : Finset (Fin n), A.card = p.totalDegree →
      p.coeff (indMonomial A) = γ := by
  have hml' : ∀ s ∈ p.support, ∀ i, s i ≤ 1 := (mem_restrictDegree _ _ _).mp hml
  have hsupp_ne : p.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply hp_ne
    rw [p.as_sum, hemp, Finset.sum_empty]
  obtain ⟨m₀, hm₀_supp, hm₀_max⟩ :=
    Finset.exists_mem_eq_sup p.support hsupp_ne (fun s : Fin n →₀ ℕ => s.sum fun _ e => e)
  have hdeg_eq : p.totalDegree = m₀.support.card := by
    rw [MvPolynomial.totalDegree, hm₀_max]
    have hm₀_ind : m₀ = indMonomial m₀.support :=
      (indMonomial_support_of_le_one (hml' m₀ hm₀_supp)).symm
    conv_rhs => rw [← degree_indMonomial m₀.support, Finsupp.degree_apply]
    conv_lhs => rw [hm₀_ind]
    rfl
  have hγ_ne : p.coeff (indMonomial m₀.support) ≠ 0 := by
    rw [indMonomial_support_of_le_one (hml' m₀ hm₀_supp)]
    exact mem_support_iff.mp hm₀_supp
  exact ⟨p.coeff (indMonomial m₀.support), hγ_ne, fun A hA =>
    coeff_indMonomial_eq_of_isSymmetric hsym (hA.trans hdeg_eq)⟩

private theorem multilinearize_setMonomial_mul {n : ℕ} (R : Type*) [CommRing R]
    (A B : Finset (Fin n)) :
    multilinearize n R (setMonomial R A * setMonomial R B) = setMonomial R (A ∪ B) := by
  rw [setMonomial_eq_monomial, setMonomial_eq_monomial, setMonomial_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, multilinearize_monomial]
  congr 1
  have hsupp : (indMonomial A + indMonomial B).support = A ∪ B := by
    ext i
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, indMonomial_apply, Finset.mem_union]
    by_cases hiA : i ∈ A <;> by_cases hiB : i ∈ B <;> simp [hiA, hiB]
  rw [hsupp]

private theorem choose_cast_ne_zero_of_char_gt {n a b : ℕ} {K : Type*} [Field K]
    (hchar : ∀ m : ℕ, 1 ≤ m → m ≤ n → (m : K) ≠ 0) (hab : a + b ≤ n) :
    (Nat.choose (a + b) a : K) ≠ 0 := by
  have hfac : ∀ r : ℕ, r ≤ n → (Nat.factorial r : K) ≠ 0 := by
    intro r hr
    induction r with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ, Nat.cast_mul]
      exact mul_ne_zero (hchar (k + 1) (by omega) hr) (ih (by omega))
  have hid := congrArg (fun t : ℕ => (t : K)) (Nat.add_choose_mul_factorial_mul_factorial a b)
  simp only [Nat.cast_mul] at hid
  have hsymm : Nat.choose (a + b) a = Nat.choose (a + b) b := by
    simpa [Nat.add_comm] using Nat.choose_symm_add (a := a) (b := b)
  rw [hsymm]
  intro hz
  rw [hz, zero_mul, zero_mul] at hid
  exact hfac (a + b) hab hid.symm

/-- **Symmetry-Based Nullstellensatz and `IPS` Degree Lower Bound**: over any field `K` in which
`1, ..., n` are nonzero, if `f` is a symmetric polynomial with multilinear degree
`d = (multilinearize n K f).totalDegree ≥ 1` and `g * (f - C β) - 1 ∈ boolIdeal (Fin n) K`, then
both `(multilinearize n K g).totalDegree ≥ n - d + 1` and `g.totalDegree ≥ n - d + 1`. -/
theorem symmetric_nullstellensatz_degree_lower_bound {n : ℕ} {K : Type*} [Field K]
    (hchar : ∀ m : ℕ, 1 ≤ m → m ≤ n → (m : K) ≠ 0)
    (f : MvPolynomial (Fin n) K) (β : K) (hf_sym : IsSymmetricPoly n f)
    (hd_pos : 1 ≤ (multilinearize n K f).totalDegree)
    (g : MvPolynomial (Fin n) K) (href : g * (f - C β) - 1 ∈ boolIdeal (Fin n) K) :
    n - (multilinearize n K f).totalDegree + 1 ≤ (multilinearize n K g).totalDegree ∧
      n - (multilinearize n K f).totalDegree + 1 ≤ g.totalDegree := by
  let g_ml := multilinearize n K g
  let f0 := f - C β
  let f_ml := multilinearize n K f0
  let d := (multilinearize n K f).totalDegree
  have hd_le_n : d ≤ n := by
    simpa [d, multilinearize_eq_multilinearExtension] using
      totalDegree_multilinearExtension_le (R := K) (fun x => eval (bitPoint x) f)
  have hf0_sym : IsSymmetricPoly n f0 := fun σ => by simp [f0, map_sub, hf_sym σ]
  have hfml_sym : IsSymmetricPoly n f_ml := isSymmetric_multilinearize hf0_sym
  have hfml_ml : f_ml ∈ restrictDegree (Fin n) K 1 := multilinearize_mem_restrictDegree f0
  have hfml_eq : f_ml = multilinearize n K f - C β := by simp [f_ml, f0, map_sub]
  have hcoeff_pos : ∀ s : Fin n →₀ ℕ, s ≠ 0 →
      f_ml.coeff s = (multilinearize n K f).coeff s := by
    intro s hs
    rw [hfml_eq, coeff_sub, coeff_C, ite_eq_right fun h => hs h.symm, sub_zero]
  have hdeg_fml : f_ml.totalDegree = d := by
    apply Nat.le_antisymm
    · rw [hfml_eq, sub_eq_add_neg]
      refine (totalDegree_add _ _).trans (max_le le_rfl ?_)
      rw [totalDegree_neg, totalDegree_C]
      exact Nat.zero_le d
    · have hne_mlf : multilinearize n K f ≠ 0 := fun hz => by
        have : d = 0 := by simp [d, hz]
        omega
      have hsupp_ne : (multilinearize n K f).support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        apply hne_mlf
        rw [(multilinearize n K f).as_sum, hemp, Finset.sum_empty]
      obtain ⟨m₀, hm₀, hmax⟩ := Finset.exists_mem_eq_sup (multilinearize n K f).support hsupp_ne
        (fun s : Fin n →₀ ℕ => s.sum fun _ e => e)
      have hm₀_deg : (m₀.sum fun _ e => e) = d := by rw [← hmax]; rfl
      have hm₀_ne : m₀ ≠ 0 := by
        intro hz
        subst hz
        simp at hm₀_deg
        omega
      have hm₀_in_fml : m₀ ∈ f_ml.support := by
        rw [mem_support_iff, hcoeff_pos m₀ hm₀_ne]
        exact mem_support_iff.mp hm₀
      rw [← hm₀_deg]
      exact le_totalDegree hm₀_in_fml
  have hg_fml_mem : g_ml * f_ml - 1 ∈ boolIdeal (Fin n) K := by
    rw [mem_boolIdeal_iff_forall_eval_bitPoint]
    intro x
    have hx := mem_boolIdeal_iff_forall_eval_bitPoint.mp href x
    simpa [g_ml, f_ml, f0, map_sub, map_mul, eval_multilinearize_bitPoint] using hx
  have hg_f0_mem : g_ml * f0 - 1 ∈ boolIdeal (Fin n) K := by
    rw [mem_boolIdeal_iff_forall_eval_bitPoint]
    intro x
    have hx := mem_boolIdeal_iff_forall_eval_bitPoint.mp href x
    simpa [g_ml, f0, map_sub, map_mul, eval_multilinearize_bitPoint] using hx
  have hgml_ml : g_ml ∈ restrictDegree (Fin n) K 1 := multilinearize_mem_restrictDegree g
  have hgml_sym : IsSymmetricPoly n g_ml :=
    symmetric_functional_inverse_isSymmetric hf0_sym hgml_ml hg_f0_mem
  have hgml_ne : g_ml ≠ 0 := fun hz => by
    have hmem1 : (-1 : MvPolynomial (Fin n) K) ∈ boolIdeal (Fin n) K := by
      simpa [hz] using hg_fml_mem
    have hev := mem_boolIdeal_iff_forall_eval_bitPoint.mp hmem1 (fun _ => false)
    simp at hev
  have hfml_ne : f_ml ≠ 0 := fun hz => by
    rw [hz, totalDegree_zero] at hdeg_fml
    omega
  let ℓ := g_ml.totalDegree
  obtain ⟨γ, hγ_ne, hγ_top⟩ :=
    top_coeff_ne_zero_of_isSymmetric_mem_restrictDegree hgml_ne hgml_ml hgml_sym
  obtain ⟨lam, hlam_ne, hlam_top⟩ :=
    top_coeff_ne_zero_of_isSymmetric_mem_restrictDegree hfml_ne hfml_ml hfml_sym
  have hbound : n - d + 1 ≤ ℓ := by
    by_contra hlt
    have hsum_le : ℓ + d ≤ n := by omega
    let U : Finset (Fin n) := prefixSet n (ℓ + d)
    have hU_card : U.card = ℓ + d := card_prefixSet hsum_le
    have hml_prod_eq_one : multilinearize n K (g_ml * f_ml) = 1 := by
      rw [(multilinearize_eq_iff_sub_mem_boolIdeal (g_ml * f_ml) 1).mpr hg_fml_mem,
        multilinearize_one]
    have hU_ne_zero : indMonomial U ≠ 0 := fun hz => by
      have hc := congrArg Finsupp.degree hz
      rw [degree_indMonomial, hU_card] at hc
      simp at hc
      omega
    have hrhs_zero : (1 : MvPolynomial (Fin n) K).coeff (indMonomial U) = 0 := by
      change (C (1 : K) : MvPolynomial (Fin n) K).coeff (indMonomial U) = 0
      rw [coeff_C, ite_eq_right fun h => hU_ne_zero h.symm]
    have hexp_prod :
        multilinearize n K (g_ml * f_ml) =
          ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
            C (g_ml.coeff (indMonomial A) * f_ml.coeff (indMonomial B)) *
              setMonomial K (A ∪ B) := by
      conv_lhs =>
        rw [multilinear_eq_sum_setMonomial hgml_ml, multilinear_eq_sum_setMonomial hfml_ml]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      have hterm :
          (C (g_ml.coeff (indMonomial A)) * setMonomial K A) *
            (C (f_ml.coeff (indMonomial B)) * setMonomial K B) =
          (g_ml.coeff (indMonomial A) * f_ml.coeff (indMonomial B)) •
            (setMonomial K A * setMonomial K B) := by
        rw [smul_eq_C_mul, map_mul]
        ring
      rw [hterm, map_smul, multilinearize_setMonomial_mul, smul_eq_C_mul]
    have hlhs_val :
        (multilinearize n K (g_ml * f_ml)).coeff (indMonomial U) =
          (Nat.choose (ℓ + d) ℓ : K) * (γ * lam) := by
      rw [hexp_prod, coeff_sum]
      simp_rw [coeff_sum]
      have hterm_coeff : ∀ A B : Finset (Fin n),
          (C (g_ml.coeff (indMonomial A) * f_ml.coeff (indMonomial B)) *
              setMonomial K (A ∪ B)).coeff (indMonomial U) =
          if A ∪ B = U then g_ml.coeff (indMonomial A) * f_ml.coeff (indMonomial B) else 0 := by
        intro A B
        rw [setMonomial_eq_monomial, C_mul_monomial, mul_one, coeff_monomial]
        by_cases hEq : A ∪ B = U
        · rw [hEq]; simp
        · have hne_ind : indMonomial (A ∪ B) ≠ indMonomial U :=
            fun h => hEq (indMonomial_injective h)
          simp [hEq, hne_ind]
      simp_rw [hterm_coeff]
      have hinner_eval : ∀ A : Finset (Fin n),
          (∑ B : Finset (Fin n),
            if A ∪ B = U then g_ml.coeff (indMonomial A) * f_ml.coeff (indMonomial B) else 0) =
          if A ∈ U.powersetCard ℓ then γ * lam else 0 := by
        intro A
        by_cases hA_mem : A ∈ U.powersetCard ℓ
        · simp only [hA_mem, ↓reduceIte]
          rcases Finset.mem_powersetCard.mp hA_mem with ⟨hAU, hA_card⟩
          rw [Finset.sum_eq_single (U \ A)]
          · simp only [Finset.union_sdiff_of_subset hAU, ↓reduceIte]
            have hB_card : (U \ A).card = f_ml.totalDegree := by
              have hsdiff := Finset.card_sdiff_add_card_eq_card hAU
              omega
            rw [hγ_top A hA_card, hlam_top (U \ A) hB_card]
          · intro B _ hB_ne
            split_ifs with hABU
            · have hsdiff_sub : U \ A ⊆ B := fun x hx => by
                rcases Finset.mem_sdiff.mp hx with ⟨hxU, hxA⟩
                rw [← hABU, Finset.mem_union] at hxU
                exact hxU.resolve_left hxA
              have hssub : U \ A ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hsdiff_sub, hB_ne.symm⟩
              have hB_gt : d < B.card := by
                have hc := Finset.card_lt_card hssub
                have hsdiff := Finset.card_sdiff_add_card_eq_card hAU
                omega
              have hcoeffB_zero : f_ml.coeff (indMonomial B) = 0 := by
                by_contra hneB
                have hle_deg := le_totalDegree (mem_support_iff.mpr hneB)
                have hbdeg : ((indMonomial B).sum fun _ e => e) = B.card := by
                  change ∑ i ∈ (indMonomial B).support, indMonomial B i = B.card
                  rw [← Finsupp.degree_apply, degree_indMonomial]
                rw [hbdeg, hdeg_fml] at hle_deg
                omega
              rw [hcoeffB_zero, mul_zero]
            · rfl
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ _))
        · simp only [hA_mem, ↓reduceIte]
          refine Finset.sum_eq_zero fun B _ => ?_
          split_ifs with hABU
          · by_cases hcA : g_ml.coeff (indMonomial A) = 0
            · rw [hcA, zero_mul]
            · by_cases hcB : f_ml.coeff (indMonomial B) = 0
              · rw [hcB, mul_zero]
              · have hA_le : A.card ≤ ℓ := by
                  have hle := le_totalDegree (mem_support_iff.mpr hcA)
                  have hadeg : ((indMonomial A).sum fun _ e => e) = A.card := by
                    change ∑ i ∈ (indMonomial A).support, indMonomial A i = A.card
                    rw [← Finsupp.degree_apply, degree_indMonomial]
                  simpa [ℓ, hadeg] using hle
                have hB_le : B.card ≤ d := by
                  have hle := le_totalDegree (mem_support_iff.mpr hcB)
                  have hbdeg : ((indMonomial B).sum fun _ e => e) = B.card := by
                    change ∑ i ∈ (indMonomial B).support, indMonomial B i = B.card
                    rw [← Finsupp.degree_apply, degree_indMonomial]
                  simpa [hdeg_fml, hbdeg] using hle
                have hunion_le := Finset.card_union_le A B
                rw [hABU, hU_card] at hunion_le
                have hA_eq : A.card = ℓ := by omega
                have hAU : A ⊆ U := by rw [← hABU]; exact Finset.subset_union_left
                exact False.elim (hA_mem (Finset.mem_powersetCard.mpr ⟨hAU, hA_eq⟩))
          · rfl
      simp_rw [hinner_eval]
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ : Finset (Finset (Fin n))).filter
          (fun A => A ∈ U.powersetCard ℓ) = U.powersetCard ℓ := by ext A; simp
      rw [hfilt, Finset.sum_const, Finset.card_powersetCard, hU_card, nsmul_eq_mul]
    rw [hml_prod_eq_one, hrhs_zero] at hlhs_val
    exact mul_ne_zero (choose_cast_ne_zero_of_char_gt hchar hsum_le)
      (mul_ne_zero hγ_ne hlam_ne) hlhs_val.symm
  exact ⟨hbound, hbound.trans (totalDegree_multilinearize_le g)⟩

/-- Characteristic-zero specialization of `symmetric_nullstellensatz_degree_lower_bound`. -/
theorem symmetric_nullstellensatz_degree_lower_bound_charZero {n : ℕ} {K : Type*}
    [Field K] [CharZero K] (f : MvPolynomial (Fin n) K) (β : K)
    (hf_sym : IsSymmetricPoly n f) (hd_pos : 1 ≤ (multilinearize n K f).totalDegree)
    (g : MvPolynomial (Fin n) K) (href : g * (f - C β) - 1 ∈ boolIdeal (Fin n) K) :
    n - (multilinearize n K f).totalDegree + 1 ≤ (multilinearize n K g).totalDegree ∧
      n - (multilinearize n K f).totalDegree + 1 ≤ g.totalDegree :=
  symmetric_nullstellensatz_degree_lower_bound
    (fun m hm _ => Nat.cast_ne_zero.mpr (by omega)) f β hf_sym hd_pos g href

/-- Subset-sum equation `(∑_{i < n} X_i) - β`. -/
noncomputable def subsetSumPoly (n : ℕ) (R : Type*) [CommRing R] (β : R) :
    MvPolynomial (Fin n) R :=
  (∑ i : Fin n, X i) - C β

/-- **Tight Degree-`n` Functional and Nullstellensatz Lower Bound for Subset Sum**: for `1 ≤ n`
over any characteristic-zero field `K`, every polynomial `g` agreeing with
`(∑_{i < n} x_i - β)⁻¹` on `{0, 1}^n` has exact multilinear degree `n` and formal degree at least
`n`. -/
theorem subsetSum_functional_degree_eq_n {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (hn : 1 ≤ n) (β : K) (g : MvPolynomial (Fin n) K)
    (href : g * subsetSumPoly n K β - 1 ∈ boolIdeal (Fin n) K) :
    (multilinearize n K g).totalDegree = n ∧ n ≤ g.totalDegree := by
  let linSum : MvPolynomial (Fin n) K := ∑ i : Fin n, X i
  have hsym : IsSymmetricPoly n linSum := fun σ => by
    simp only [linSum, map_sum, rename_X]
    exact Equiv.sum_comp σ (fun i => (X i : MvPolynomial (Fin n) K))
  have hml_lin : multilinearize n K linSum = linSum := by simp [linSum, map_sum]
  have hdeg_lin : (multilinearize n K linSum).totalDegree = 1 := by
    rw [hml_lin]
    apply Nat.le_antisymm
    · exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => totalDegree_X_le_one i)
    · have h0 : 0 < n := by omega
      have hmem : Finsupp.single (⟨0, h0⟩ : Fin n) 1 ∈ linSum.support := by
        rw [mem_support_iff]
        simp only [linSum, coeff_sum]
        rw [Finset.sum_eq_single ⟨0, h0⟩]
        · rw [MvPolynomial.X, coeff_monomial]
          simpa only [↓reduceIte] using (one_ne_zero (α := K))
        · intro b _ hb
          have hne : Finsupp.single b 1 ≠ Finsupp.single (⟨0, h0⟩ : Fin n) 1 := fun heq => by
            have happ := congrArg (fun d => d b) heq
            simp only [Finsupp.single_eq_same] at happ
            rw [Finsupp.single_eq_of_ne hb] at happ
            exact Nat.one_ne_zero happ
          rw [MvPolynomial.X, coeff_monomial, ite_eq_right hne]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ _))
      simpa using le_totalDegree hmem
  have hmain := symmetric_nullstellensatz_degree_lower_bound_charZero linSum β hsym
    (by omega) g href
  rw [hdeg_lin, Nat.sub_add_cancel hn] at hmain
  have hle_n : (multilinearize n K g).totalDegree ≤ n := by
    simpa [multilinearize_eq_multilinearExtension] using
      totalDegree_multilinearExtension_le (R := K) (fun x => eval (bitPoint x) g)
  exact ⟨Nat.le_antisymm hle_n hmain.1, hmain.2⟩

/-- Non-vacuity witness for `subsetSum_functional_degree_eq_n`: for `n = 2` and `β = 3` over any
characteristic-zero field `K`, the subset-sum polynomial `X 0 + X 1 - 3` has an explicit
multilinear functional inverse of exact degree `2`. -/
theorem subsetSum_two_nonvacuous (K : Type*) [Field K] [CharZero K] :
    ∃ g : MvPolynomial (Fin 2) K,
      g * subsetSumPoly 2 K 3 - 1 ∈ boolIdeal (Fin 2) K ∧
      (multilinearize 2 K g).totalDegree = 2 := by
  let g : MvPolynomial (Fin 2) K :=
    multilinearExtension (fun x : Fin 2 → Bool => (eval (bitPoint x) (subsetSumPoly 2 K 3))⁻¹)
  have href : g * subsetSumPoly 2 K 3 - 1 ∈ boolIdeal (Fin 2) K := by
    rw [mem_boolIdeal_iff_forall_eval_bitPoint]
    intro x
    have hnz : eval (bitPoint x) (subsetSumPoly 2 K 3) ≠ 0 := by
      simp only [subsetSumPoly, map_sub, eval_C, Fin.sum_univ_two, map_add, eval_X, bitPoint]
      cases x 0 <;> cases x 1 <;> simp only [bitVal] <;> norm_num
    rw [map_sub, map_mul, map_one, eval_multilinearExtension, inv_mul_cancel₀ hnz, sub_self]
  exact ⟨g, href, (subsetSum_functional_degree_eq_n (by omega) 3 g href).1⟩

/-! ### Telescoping Multipliers and the Boolean-Instance Barrier -/

/-- A polynomial system `F : Fin m → MvPolynomial (Fin n) R` is a **Boolean instance** if every
equation `F j` evaluates to `0` or `1` at every point of `{0, 1}^n`. -/
@[expose] def IsBooleanInstance {n m : ℕ} {R : Type*} [CommRing R]
    (F : Fin m → MvPolynomial (Fin n) R) : Prop :=
  ∀ j : Fin m, ∀ x : Fin n → Bool, eval (bitPoint x) (F j) = 0 ∨ eval (bitPoint x) (F j) = 1

/-- Every propositional CNF arithmetization `fun j => (φ.get j).toBoolPoly R` is a Boolean
instance over any commutative ring `R`. -/
theorem cnf_isBooleanInstance (R : Type*) [CommRing R] {n : ℕ} (φ : CNF (Fin n)) :
    IsBooleanInstance (fun j : Fin φ.length => (φ.get j).toBoolPoly R) := fun j x => by
  rw [Clause.eval_toBoolPoly]
  split_ifs <;> simp

/-- Explicit telescoping multiplier `h_j(X) = ∏_{r < j} (1 - F_r(X))`. -/
noncomputable def booleanTelescopingMultiplier {n m : ℕ} {R : Type*} [CommRing R]
    (F : Fin m → MvPolynomial (Fin n) R) (j : Fin m) : MvPolynomial (Fin n) R :=
  ∏ r ∈ Finset.univ.filter (fun r : Fin m => r.1 < j.1), (1 - F r)

theorem sum_booleanTelescopingMultiplier_mul {n m : ℕ} {R : Type*} [CommRing R]
    (F : Fin m → MvPolynomial (Fin n) R) :
    (∑ j : Fin m, booleanTelescopingMultiplier F j * F j) = 1 - ∏ j : Fin m, (1 - F j) :=
  sum_telescoping_one_sub_prod m F

/-- For every unsatisfiable Boolean instance `F`, the telescoping multipliers satisfy
`(∑_j h_j * F_j) - 1 ∈ boolIdeal (Fin n) R`. -/
theorem booleanInstance_telescoping_mod_boolIdeal {n m : ℕ} {R : Type*} [CommRing R]
    {F : Fin m → MvPolynomial (Fin n) R} (hbool : IsBooleanInstance F)
    (hunsat : ¬ ∃ x : Fin n → Bool, ∀ j : Fin m, eval (bitPoint x) (F j) = 0) :
    (∑ j : Fin m, booleanTelescopingMultiplier F j * F j) - 1 ∈ boolIdeal (Fin n) R := by
  rw [sum_booleanTelescopingMultiplier_mul, mem_boolIdeal_iff_forall_eval_bitPoint]
  intro x
  have hex : ∃ j : Fin m, eval (bitPoint x) (F j) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hunsat ⟨x, hall⟩
  obtain ⟨j₀, hj₀_ne⟩ := hex
  have hj₀_one : eval (bitPoint x) (F j₀) = 1 := (hbool j₀ x).resolve_left hj₀_ne
  rw [map_sub, map_sub, map_one, map_prod]
  have hprod_zero : (∏ j : Fin m, eval (bitPoint x) (1 - F j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [map_sub, hj₀_one])
  rw [hprod_zero, sub_zero, sub_self]

/-- Closure of a polynomial class `C'` under `m`-term sums of products `∑_j h_j * g_j`. -/
@[expose] def ClosedUnderSumOfProducts {n : ℕ} {R : Type*} [CommRing R]
    (m : ℕ) (C' : Set (MvPolynomial (Fin n) R)) : Prop :=
  ∀ g h : Fin m → MvPolynomial (Fin n) R,
    (∀ j, g j ∈ C') → (∀ j, h j ∈ C') → (∑ j : Fin m, h j * g j) ∈ C'

/-- **Boolean-Instance Barrier for Functional Lower Bounds**: if a polynomial class `C'` is closed
under `m`-term sums of products, `F` is an unsatisfiable Boolean instance, each `F j` is derivable
from a single equation `f` via a multiplier `g_j ∈ C'` modulo `boolIdeal`, and
`1 - ∏_j (1 - F_j)` is derivable from `F` via multipliers `h_j ∈ C'` modulo `boolIdeal`, then
there exists `G ∈ C'` computing the functional inverse of `f` on `{0, 1}^n`. -/
theorem functional_lower_bound_barrier_boolean_instances {n m : ℕ} {K : Type*} [Field K]
    (C' : Set (MvPolynomial (Fin n) K)) (hclosed : ClosedUnderSumOfProducts m C')
    (f : MvPolynomial (Fin n) K) (F : Fin m → MvPolynomial (Fin n) K)
    (hbool : IsBooleanInstance F)
    (hunsat : ¬ ∃ x : Fin n → Bool, ∀ j : Fin m, eval (bitPoint x) (F j) = 0)
    (h_derive_F : ∀ j : Fin m, ∃ g_j ∈ C', g_j * f - F j ∈ boolIdeal (Fin n) K)
    (h_derive_and : ∃ h : Fin m → MvPolynomial (Fin n) K,
      (∀ j : Fin m, h j ∈ C') ∧
        (∑ j : Fin m, h j * F j) - (1 - ∏ j : Fin m, (1 - F j)) ∈ boolIdeal (Fin n) K) :
    ∃ G ∈ C', G * f - 1 ∈ boolIdeal (Fin n) K ∧ ComputesFunctionalInverse f G := by
  choose g hg_in hg_mod using h_derive_F
  obtain ⟨h, hh_in, hh_mod⟩ := h_derive_and
  let G : MvPolynomial (Fin n) K := ∑ j : Fin m, h j * g j
  have hG_in : G ∈ C' := hclosed g h hg_in hh_in
  have hG_mod : G * f - 1 ∈ boolIdeal (Fin n) K := by
    rw [mem_boolIdeal_iff_forall_eval_bitPoint]
    intro x
    have hgj : ∀ j : Fin m,
        eval (bitPoint x) (g j) * eval (bitPoint x) f = eval (bitPoint x) (F j) := fun j => by
      have hz := mem_boolIdeal_iff_forall_eval_bitPoint.mp (hg_mod j) x
      rwa [map_sub, map_mul, sub_eq_zero] at hz
    have hsum_hF :
        eval (bitPoint x) (∑ j : Fin m, h j * F j) =
          eval (bitPoint x) (1 - ∏ j : Fin m, (1 - F j)) := by
      have hz := mem_boolIdeal_iff_forall_eval_bitPoint.mp hh_mod x
      rwa [map_sub, sub_eq_zero] at hz
    have hand_eq_one : eval (bitPoint x) (1 - ∏ j : Fin m, (1 - F j)) = 1 := by
      have htel := mem_boolIdeal_iff_forall_eval_bitPoint.mp
        (booleanInstance_telescoping_mod_boolIdeal hbool hunsat) x
      rwa [sum_booleanTelescopingMultiplier_mul, map_sub, map_one, sub_eq_zero] at htel
    have hGf : eval (bitPoint x) G * eval (bitPoint x) f =
        eval (bitPoint x) (∑ j : Fin m, h j * F j) := by
      simp only [G, map_sum, map_mul]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc, hgj j]
    rw [map_sub, map_mul, map_one, hGf, hsum_hF, hand_eq_one, sub_self]
  exact ⟨G, hG_in, hG_mod,
    (mul_sub_one_mem_boolIdeal_iff_computesFunctionalInverse f G).mp hG_mod⟩

/-- Three-way incompatibility corollary: whenever `C'` is closed under `m`-term sums of products
and contains the telescoping multipliers of an unsatisfiable Boolean instance `F`, no functionally
hard single equation `f` (with no functional inverse in `C'`) can derive every `F j` via
multipliers in `C'` modulo `boolIdeal`. -/
theorem no_functional_lower_bound_reduction_to_boolean_instance {n m : ℕ} {K : Type*} [Field K]
    (C' : Set (MvPolynomial (Fin n) K)) (hclosed : ClosedUnderSumOfProducts m C')
    (f : MvPolynomial (Fin n) K) (F : Fin m → MvPolynomial (Fin n) K)
    (hbool : IsBooleanInstance F)
    (hunsat : ¬ ∃ x : Fin n → Bool, ∀ j : Fin m, eval (bitPoint x) (F j) = 0)
    (htel_in : ∀ j : Fin m, booleanTelescopingMultiplier F j ∈ C')
    (h_hard : ∀ G ∈ C', ¬ ComputesFunctionalInverse f G) :
    ¬ (∀ j : Fin m, ∃ g_j ∈ C', g_j * f - F j ∈ boolIdeal (Fin n) K) := by
  intro h_derive_F
  obtain ⟨G, hG_in, _, hG_inv⟩ :=
    functional_lower_bound_barrier_boolean_instances C' hclosed f F hbool hunsat h_derive_F
      ⟨booleanTelescopingMultiplier F, htel_in, by
        rw [sum_booleanTelescopingMultiplier_mul, sub_self]
        exact Ideal.zero_mem _⟩
  exact h_hard G hG_in hG_inv

end AlgebraicLowerBounds

end Cslib.Logic.PL.IPS
