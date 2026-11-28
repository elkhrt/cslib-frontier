module

public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit
public import CslibFrontier.Foundations.BooleanAnalysis.BooleanQuotient
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Proof
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ideal Proof System, Boolean Nullstellensatz, and Functional Lower-Bound Barriers

This module formalizes algebraic proof systems over the Boolean cube `{0, 1}^n` using unbounded
fan-in sum-product arithmetic circuits (`SPCircuit`):

* Boolean Nullstellensatz refutations (`BoolNSRefutation`) and their bridge to
  `Cslib.Logic.PL.NS.IsProof`;
* The Ideal Proof System (`IPSProof`, `IPSRefutation`), its linear (`IsLinear`, `IsLinPrime`) and
  bounded-individual-degree (`IsIndivDegBoundedLinPrime`) fragments, and soundness over `{0, 1}^n`;
* The functional lower-bound method for abstract circuit classes (`HasFunctionalLowerBound`,
  `general_functional_lower_bound_method`);
* The barrier for Boolean instances (`SufficientlyStrongSystem`,
  `main_barrier_for_boolean_instances`, `barrier_standard_telescoping`): any proof system simulated
  by a sufficiently closed linear-IPS fragment that efficiently derives the conjunction
  arithmetization of Boolean instances cannot support a functional lower bound on an unsatisfiable
  Boolean instance.

## Main definitions

* `indivDegree`: maximum individual variable exponent occurring in a multivariate polynomial.
* `BoolNSRefutation`: Nullstellensatz refutation over the Boolean cube with explicit degree.
* `IPSProof`, `IPSRefutation`: algebraic-circuit Ideal Proof System derivations and refutations.
* `IsBooleanInstance`, `ClosedUnderPartialAssign`, `ClosedUnderSumOfProducts`,
  `HasClassLinPrimeIPSDerivation`, `HasFunctionalLowerBound`.
* `standardAndArithmetization`, `booleanTelescopingMultiplier`, `AndArithmetization`,
  `standardAndScheme`, `SufficientlyStrongSystem`.

## Main results

* `IPSRefutation.sound`: every IPS refutation implies unsatisfiability over `{0, 1}^n`.
* `general_functional_lower_bound_method`: soundness of the functional lower-bound method.
* `sum_booleanTelescopingMultiplier_mul`: exact telescoping derivation of `1 - ∏ (1 - F_j)`.
* `main_barrier_for_boolean_instances`: no unsatisfiable Boolean instance supports a functional
  lower bound against a sufficiently strong proof system.
* `barrier_standard_telescoping`: specialization of the barrier to standard telescoping multipliers.
-/

public section

namespace CslibFrontier.Computability.ProofComplexity

open MvPolynomial Finset
open Cslib.BitString Cslib.Circuits.Arithmetic

private lemma eval_aeval_eq {σ τ R : Type*} [CommSemiring R]
    (g : σ → MvPolynomial τ R) (x : τ → R) (p : MvPolynomial σ R) :
    eval x (aeval g p) = eval (fun i => eval x (g i)) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-! ## Individual Degree -/

/-- The individual degree of a multivariate polynomial: the maximum exponent of any variable
across all monomials in its support. -/
@[expose] noncomputable def indivDegree {σ R : Type*} [CommSemiring R]
    (p : MvPolynomial σ R) : ℕ :=
  p.support.sup fun m => m.support.sup m

theorem indivDegree_le_iff {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} {d : ℕ} :
    indivDegree p ≤ d ↔ ∀ m ∈ p.support, ∀ i, m i ≤ d := by
  simp only [indivDegree, Finset.sup_le_iff]
  constructor
  · intro h m hm i
    by_cases hi : i ∈ m.support
    · exact h m hm i hi
    · rw [Finsupp.notMem_support_iff.mp hi]
      exact Nat.zero_le d
  · intro h m hm i _
    exact h m hm i

theorem indivDegree_le_one_iff_mem_restrictDegree {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} :
    indivDegree p ≤ 1 ↔ p ∈ restrictDegree σ R 1 := by
  rw [indivDegree_le_iff, mem_restrictDegree]

/-! ## Boolean Nullstellensatz and Ideal Proof System -/

/-- A Nullstellensatz refutation of axioms `{F_j = 0}` with Boolean axioms `{X_i^2 - X_i = 0}`. -/
@[ext] structure BoolNSRefutation {n m : ℕ} {K : Type*} [CommRing K]
    (F : Fin m → MvPolynomial (Fin n) K) where
  /-- Polynomial multipliers for the input axioms `F_j`. -/
  g : Fin m → MvPolynomial (Fin n) K
  /-- Polynomial multipliers for the Boolean axioms `X_i^2 - X_i`. -/
  h : Fin n → MvPolynomial (Fin n) K
  /-- Formal polynomial refutation identity `∑ g_j * F_j + ∑ h_i * (X_i^2 - X_i) = 1`. -/
  identity : (∑ j : Fin m, g j * F j) +
      (∑ i : Fin n, h i * (X i ^ 2 - X i : MvPolynomial (Fin n) K)) = 1

/-- The degree of a Nullstellensatz refutation: `max_j deg(g_j * F_j)`. -/
@[expose] noncomputable def BoolNSRefutation.degree {n m : ℕ} {K : Type*} [CommRing K]
    {F : Fin m → MvPolynomial (Fin n) K} (ref : BoolNSRefutation F) : ℕ :=
  Finset.univ.sup fun j : Fin m => (ref.g j * F j).totalDegree

theorem BoolNSRefutation.le_degree {n m : ℕ} {K : Type*} [CommRing K]
    {F : Fin m → MvPolynomial (Fin n) K} (ref : BoolNSRefutation F) (j : Fin m) :
    (ref.g j * F j).totalDegree ≤ ref.degree :=
  Finset.le_sup (f := fun j : Fin m => (ref.g j * F j).totalDegree) (Finset.mem_univ j)

theorem BoolNSRefutation.sum_mul_sub_one_mem_boolIdeal {n m : ℕ} {K : Type*} [CommRing K]
    {F : Fin m → MvPolynomial (Fin n) K} (ref : BoolNSRefutation F) :
    (∑ j : Fin m, ref.g j * F j) - 1 ∈ boolIdeal (Fin n) K := by
  have heq : (∑ j : Fin m, ref.g j * F j) - 1 =
      -(∑ i : Fin n, ref.h i * (X i ^ 2 - X i : MvPolynomial (Fin n) K)) := by
    rw [sub_eq_iff_eq_add, add_comm, ← sub_eq_add_neg, eq_sub_iff_add_eq]
    exact ref.identity
  rw [heq]
  exact neg_mem (Submodule.sum_mem _ fun i _ =>
    Ideal.mul_mem_left _ _ (X_sq_sub_X_mem_boolIdeal (Fin n) K i))

/-- Bridge from `BoolNSRefutation` to `Cslib.Logic.PL.NS.IsProof` on the combined list of axioms
and Boolean axioms. -/
theorem BoolNSRefutation.toCslibNSProof {n m : ℕ} {K : Type*} [CommRing K]
    {F : Fin m → MvPolynomial (Fin n) K} (ref : BoolNSRefutation F) :
    ∃ P, Cslib.Logic.PL.NS.IsProof
      (List.ofFn F ++ List.ofFn (fun i : Fin n => (X i ^ 2 - X i : MvPolynomial (Fin n) K)))
      P 1 := by
  let L := List.ofFn F ++ List.ofFn (fun i : Fin n => (X i ^ 2 - X i : MvPolynomial (Fin n) K))
  have hlen : L.length = m + n := by simp [L]
  let P : Fin L.length → MvPolynomial (Fin n) K := fun idx =>
    match finSumFinEquiv.symm (Fin.cast hlen idx) with
    | .inl j => ref.g j
    | .inr i => ref.h i
  refine ⟨P, ?_⟩
  rw [Cslib.Logic.PL.NS.IsProof]
  have hsum : (∑ idx : Fin L.length, L.get idx * P idx) =
      (∑ j : Fin m, ref.g j * F j) +
      (∑ i : Fin n, ref.h i * (X i ^ 2 - X i : MvPolynomial (Fin n) K)) := by
    let e : Fin m ⊕ Fin n ≃ Fin L.length := finSumFinEquiv.trans (finCongr hlen.symm)
    rw [← Fintype.sum_equiv e (fun s => L.get (e s) * P (e s)) (fun idx => L.get idx * P idx)
      (fun _ => rfl)]
    rw [Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hget : L.get (e (.inl j)) = F j := by
        simp [L, e, List.getElem_append_left]
      have hP : P (e (.inl j)) = ref.g j := by simp [P, e]
      rw [hget, hP, mul_comm]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hget : L.get (e (.inr i)) = (X i ^ 2 - X i : MvPolynomial (Fin n) K) := by
        simp [L, e, List.getElem_append_right]
      have hP : P (e (.inr i)) = ref.h i := by simp [P, e]
      rw [hget, hP, mul_comm]
  rw [hsum, ref.identity]

/-- Index equivalence splitting `Fin ((n + m) + n)` into problem variables `Fin n`, axiom
placeholders `Fin m`, and Boolean-axiom placeholders `Fin n`. -/
@[expose] def ipsVarEquiv (n m : ℕ) : (Fin n ⊕ Fin m) ⊕ Fin n ≃ Fin ((n + m) + n) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin n))).trans finSumFinEquiv

/-- Substitution setting all axiom and Boolean-axiom placeholders `(y, z)` to `0`. -/
@[expose] noncomputable def ipsZeroSubst (n m : ℕ) (K : Type*) [CommSemiring K] :
    Fin ((n + m) + n) → MvPolynomial (Fin n) K := fun v =>
  match (ipsVarEquiv n m).symm v with
  | .inl (.inl i) => X i
  | .inl (.inr _) => 0
  | .inr _ => 0

@[simp] theorem ipsZeroSubst_var (n m : ℕ) (K : Type*) [CommSemiring K] (i : Fin n) :
    ipsZeroSubst n m K (ipsVarEquiv n m (.inl (.inl i))) = X i := by
  simp [ipsZeroSubst]

@[simp] theorem ipsZeroSubst_axiom (n m : ℕ) (K : Type*) [CommSemiring K] (j : Fin m) :
    ipsZeroSubst n m K (ipsVarEquiv n m (.inl (.inr j))) = 0 := by
  simp [ipsZeroSubst]

@[simp] theorem ipsZeroSubst_bool (n m : ℕ) (K : Type*) [CommSemiring K] (i : Fin n) :
    ipsZeroSubst n m K (ipsVarEquiv n m (.inr i)) = 0 := by
  simp [ipsZeroSubst]

/-- Substitution replacing `y_j` by `F_j(x)` and `z_i` by `X_i^2 - X_i`. -/
@[expose] noncomputable def ipsAxiomSubst {n m : ℕ} {K : Type*} [CommRing K]
    (F : Fin m → MvPolynomial (Fin n) K) :
    Fin ((n + m) + n) → MvPolynomial (Fin n) K := fun v =>
  match (ipsVarEquiv n m).symm v with
  | .inl (.inl i) => X i
  | .inl (.inr j) => F j
  | .inr i => X i ^ 2 - X i

@[simp] theorem ipsAxiomSubst_var {n m : ℕ} {K : Type*} [CommRing K]
    (F : Fin m → MvPolynomial (Fin n) K) (i : Fin n) :
    ipsAxiomSubst F (ipsVarEquiv n m (.inl (.inl i))) = X i := by
  simp [ipsAxiomSubst]

@[simp] theorem ipsAxiomSubst_axiom {n m : ℕ} {K : Type*} [CommRing K]
    (F : Fin m → MvPolynomial (Fin n) K) (j : Fin m) :
    ipsAxiomSubst F (ipsVarEquiv n m (.inl (.inr j))) = F j := by
  simp [ipsAxiomSubst]

@[simp] theorem ipsAxiomSubst_bool {n m : ℕ} {K : Type*} [CommRing K]
    (F : Fin m → MvPolynomial (Fin n) K) (i : Fin n) :
    ipsAxiomSubst F (ipsVarEquiv n m (.inr i)) = X i ^ 2 - X i := by
  simp [ipsAxiomSubst]

/-- Substitution dropping Boolean-axiom placeholders `z ↦ 0` while keeping `(x, y)`. -/
@[expose] noncomputable def ipsDropBoolSubst (n m : ℕ) (K : Type*) [CommSemiring K] :
    Fin ((n + m) + n) → MvPolynomial (Fin (n + m)) K := fun v =>
  match (ipsVarEquiv n m).symm v with
  | .inl (.inl i) => X (finSumFinEquiv (.inl i))
  | .inl (.inr j) => X (finSumFinEquiv (.inr j))
  | .inr _ => 0

/-- An Ideal Proof System (IPS) derivation of `target = 0` from axioms `{F_j = 0}` and Boolean
axioms `{X_i^2 - X_i = 0}` witnessed by an unbounded fan-in arithmetic circuit `SPCircuit`. -/
structure IPSProof {n m : ℕ} {K : Type*} [CommRing K]
    (F : Fin m → MvPolynomial (Fin n) K) (target : MvPolynomial (Fin n) K) where
  /-- The algebraic circuit `C(x, y, z)` witnessing the ideal derivation. -/
  circuit : SPCircuit K ((n + m) + n)
  /-- `C(x, 0, 0) = 0` as a formal polynomial identity. -/
  vanishes_on_zero : aeval (ipsZeroSubst n m K) circuit.polynomial = 0
  /-- `C(x, F(x), x^2 - x) = target(x)` as a formal polynomial identity. -/
  derives : aeval (ipsAxiomSubst F) circuit.polynomial = target

/-- An IPS refutation of `{F_j = 0}` is an IPS proof of `1 = 0`. -/
abbrev IPSRefutation {n m : ℕ} {K : Type*} [CommRing K]
    (F : Fin m → MvPolynomial (Fin n) K) : Type _ :=
  IPSProof F 1

/-- Size of an IPS proof. -/
@[expose] def IPSProof.size {n m : ℕ} {K : Type*} [CommRing K]
    {F : Fin m → MvPolynomial (Fin n) K} {target : MvPolynomial (Fin n) K}
    (prf : IPSProof F target) : ℕ :=
  prf.circuit.size

/-- Product-depth of an IPS proof. -/
@[expose] def IPSProof.productDepth {n m : ℕ} {K : Type*} [CommRing K]
    {F : Fin m → MvPolynomial (Fin n) K} {target : MvPolynomial (Fin n) K}
    (prf : IPSProof F target) : ℕ :=
  prf.circuit.productDepth

/-- An IPS proof is linear (`IPS_LIN`) if its polynomial has individual degree `≤ 1` in
every axiom placeholder `y_j` and every Boolean placeholder `z_i`. -/
@[expose] def IPSProof.IsLinear {n m : ℕ} {K : Type*} [CommRing K]
    {F : Fin m → MvPolynomial (Fin n) K} {target : MvPolynomial (Fin n) K}
    (prf : IPSProof F target) : Prop :=
  (∀ j : Fin m, prf.circuit.polynomial.degreeOf (ipsVarEquiv n m (.inl (.inr j))) ≤ 1) ∧
  (∀ i : Fin n, prf.circuit.polynomial.degreeOf (ipsVarEquiv n m (.inr i)) ≤ 1)

/-- An IPS proof is `IPS_LIN'` if its polynomial has individual degree `≤ 1` in each axiom
placeholder `y_j`. -/
@[expose] def IPSProof.IsLinPrime {n m : ℕ} {K : Type*} [CommRing K]
    {F : Fin m → MvPolynomial (Fin n) K} {target : MvPolynomial (Fin n) K}
    (prf : IPSProof F target) : Prop :=
  ∀ j : Fin m, prf.circuit.polynomial.degreeOf (ipsVarEquiv n m (.inl (.inr j))) ≤ 1

/-- An IPS proof is an individual-degree-`k` `IPS_LIN'` proof if `C(x, y, 0)` has individual degree
at most `k` in every `x` and `y` variable, and `C` is `IPS_LIN'`. -/
@[expose] def IPSProof.IsIndivDegBoundedLinPrime {n m : ℕ} {K : Type*} [CommRing K]
    {F : Fin m → MvPolynomial (Fin n) K} {target : MvPolynomial (Fin n) K}
    (k : ℕ) (prf : IPSProof F target) : Prop :=
  prf.IsLinPrime ∧ indivDegree (aeval (ipsDropBoolSubst n m K) prf.circuit.polynomial) ≤ k

/-- Soundness of IPS refutations: no Boolean assignment satisfies all axioms `F_j = 0`. -/
theorem IPSRefutation.sound {n m : ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    {F : Fin m → MvPolynomial (Fin n) K} (prf : IPSRefutation F) :
    ¬ ∃ x : Fin n → Bool, ∀ j : Fin m, eval (bitPoint x) (F j) = 0 := by
  rintro ⟨x, hx⟩
  have h1 : eval (bitPoint x) (aeval (ipsAxiomSubst F) prf.circuit.polynomial) = 1 := by
    rw [prf.derives, map_one]
  have h0 : eval (bitPoint x) (aeval (ipsZeroSubst n m K) prf.circuit.polynomial) = 0 := by
    rw [prf.vanishes_on_zero, map_zero]
  have heq : eval (bitPoint x) (aeval (ipsAxiomSubst F) prf.circuit.polynomial) =
      eval (bitPoint x) (aeval (ipsZeroSubst n m K) prf.circuit.polynomial) := by
    rw [eval_aeval_eq, eval_aeval_eq]
    refine congrArg (fun g => eval g prf.circuit.polynomial) (funext fun v => ?_)
    simp only [ipsAxiomSubst, ipsZeroSubst]
    cases (ipsVarEquiv n m).symm v with
    | inl xy =>
      cases xy with
      | inl i => rfl
      | inr j => simp [hx j]
    | inr i =>
      cases hx' : x i <;> simp [bitPoint, bitVal, hx']
  rw [h1, h0] at heq
  exact one_ne_zero heq

/-! ## Functional Lower-Bound Method and Barrier for Boolean Instances -/

/-- A circuit class `C ⊆ K[x_1, ..., x_n]` is closed under partial field-element assignments. -/
@[expose] def ClosedUnderPartialAssign {n : ℕ} {K : Type*} [CommRing K]
    (C : Set (MvPolynomial (Fin n) K)) : Prop :=
  ∀ p ∈ C, ∀ ρ : Fin n → Option K,
    aeval (fun i => match ρ i with | some a => MvPolynomial.C a | none => X i) p ∈ C

/-- A circuit class `C ⊆ K[x_1, ..., x_n]` is closed under `m`-fold sums of products. -/
def ClosedUnderSumOfProducts {n : ℕ} {K : Type*} [CommRing K]
    (m : ℕ) (C : Set (MvPolynomial (Fin n) K)) : Prop :=
  ∀ h g : Fin m → MvPolynomial (Fin n) K,
    (∀ j, h j ∈ C) → (∀ j, g j ∈ C) → (∑ j : Fin m, h j * g j) ∈ C

/-- A system of polynomial equations `{F_j(x) = 0}` is a *Boolean instance* if each `F_j` takes
values in `{0, 1}` on the Boolean cube `{0, 1}^n`. -/
def IsBooleanInstance {n m : ℕ} {K : Type*} [CommRing K]
    (F : Fin m → MvPolynomial (Fin n) K) : Prop :=
  ∀ (j : Fin m) (x : Fin n → Bool), eval (bitPoint x) (F j) = 0 ∨ eval (bitPoint x) (F j) = 1

/-- `C-IPS_LIN'` derivability of `p = 0` from axioms `{F_j = 0}` modulo the Boolean ideal. -/
def HasClassLinPrimeIPSDerivation {n m : ℕ} {K : Type*} [CommRing K]
    (C : Set (MvPolynomial (Fin n) K))
    (F : Fin m → MvPolynomial (Fin n) K)
    (p : MvPolynomial (Fin n) K) : Prop :=
  ∃ g : Fin m → MvPolynomial (Fin n) K,
    (∀ j, g j ∈ C) ∧ (∑ j : Fin m, g j * F j) - p ∈ boolIdeal (Fin n) K

/-- An unsatisfiable system `F` in `C` *has a functional lower bound against `C-IPS_LIN'`*
witnessed by `f ∈ C` if every polynomial agreeing with `1 / f` on `{0, 1}^n` lies outside `C`, and
every `F_j` is derivable from `f = 0` modulo the Boolean ideal in `C-IPS_LIN'`. -/
def HasFunctionalLowerBound {n m : ℕ} {K : Type*} [Field K]
    (C : Set (MvPolynomial (Fin n) K))
    (F : Fin m → MvPolynomial (Fin n) K) : Prop :=
  (∀ j, F j ∈ C) ∧
  (¬ ∃ x : Fin n → Bool, ∀ j, eval (bitPoint x) (F j) = 0) ∧
  ∃ f ∈ C,
    (¬ ∃ x : Fin n → Bool, eval (bitPoint x) f = 0) ∧
    (∀ g : MvPolynomial (Fin n) K,
      (∀ x : Fin n → Bool, eval (bitPoint x) g = (eval (bitPoint x) f)⁻¹) → g ∉ C) ∧
    (∀ j : Fin m, HasClassLinPrimeIPSDerivation C (fun _ : Fin 1 => f) (F j))

private lemma eval_bitPoint_sum_mul_eq {n m : ℕ} {K : Type*} [CommRing K]
    (h : Fin m → MvPolynomial (Fin n) K) (g : Fin m → Fin 1 → MvPolynomial (Fin n) K)
    (F : Fin m → MvPolynomial (Fin n) K) (f : MvPolynomial (Fin n) K)
    (hg_id : ∀ j : Fin m, (∑ i : Fin 1, g j i * f) - F j ∈ boolIdeal (Fin n) K)
    (x : Fin n → Bool) :
    eval (bitPoint x) (∑ j : Fin m, h j * g j 0) * eval (bitPoint x) f =
      ∑ j : Fin m, eval (bitPoint x) (h j) * eval (bitPoint x) (F j) := by
  have hgf_x : ∀ j : Fin m, eval (bitPoint x) (g j 0) * eval (bitPoint x) f =
      eval (bitPoint x) (F j) := by
    intro j
    have h0 := (mem_boolIdeal_iff_forall_eval_bitPoint.mp (hg_id j)) x
    simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, map_sub, map_mul,
      sub_eq_zero] using h0
  simp only [map_sum, map_mul, Finset.sum_mul]
  calc ∑ j : Fin m, eval (bitPoint x) (h j) * eval (bitPoint x) (g j 0) * eval (bitPoint x) f
      = ∑ j : Fin m, eval (bitPoint x) (h j) *
          (eval (bitPoint x) (g j 0) * eval (bitPoint x) f) :=
        Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    _ = ∑ j : Fin m, eval (bitPoint x) (h j) * eval (bitPoint x) (F j) :=
        Finset.sum_congr rfl fun j _ => by rw [hgf_x j]

/-- Soundness of the functional lower-bound method: if `C` is closed under `m`-fold sums of
products and `F` has a functional lower bound against `C-IPS_LIN'`, then `F` has no
`C-IPS_LIN'` refutation. -/
theorem general_functional_lower_bound_method {n m : ℕ} {K : Type*} [Field K]
    {C : Set (MvPolynomial (Fin n) K)} (hclosed : ClosedUnderSumOfProducts m C)
    {F : Fin m → MvPolynomial (Fin n) K} (hflb : HasFunctionalLowerBound C F) :
    ¬ HasClassLinPrimeIPSDerivation C F 1 := by
  rintro ⟨h, hhC, hhref⟩
  obtain ⟨_, _, f, _, _, hhard, hderiv⟩ := hflb
  choose g hgC hg_id using hderiv
  let G : MvPolynomial (Fin n) K := ∑ j : Fin m, h j * g j 0
  have hGC : G ∈ C := hclosed h (fun j => g j 0) hhC (fun j => hgC j 0)
  have hG_inv : ∀ x : Fin n → Bool, eval (bitPoint x) G = (eval (bitPoint x) f)⁻¹ := by
    intro x
    have hhref_x := (mem_boolIdeal_iff_forall_eval_bitPoint.mp hhref) x
    simp only [map_sub, map_sum, map_mul, map_one, sub_eq_zero] at hhref_x
    have hmul : eval (bitPoint x) G * eval (bitPoint x) f = 1 :=
      (eval_bitPoint_sum_mul_eq h g F f hg_id x).trans hhref_x
    exact eq_inv_of_mul_eq_one_left hmul
  exact hhard G hG_inv hGC

/-- Standard arithmetization of the conjunction `⋀_j (F_j = 0)`: `1 - ∏_j (1 - F_j)`. -/
@[expose] noncomputable def standardAndArithmetization {n m : ℕ} {K : Type*} [CommRing K]
    (F : Fin m → MvPolynomial (Fin n) K) : MvPolynomial (Fin n) K :=
  1 - ∏ j : Fin m, (1 - F j)

/-- Explicit telescoping multiplier `∏_{k < j} (1 - F_k)` witnessing the derivation of
`1 - ∏_j (1 - F_j)` from `{F_j = 0}`. -/
@[expose] noncomputable def booleanTelescopingMultiplier {n m : ℕ} {K : Type*} [CommRing K]
    (F : Fin m → MvPolynomial (Fin n) K) (j : Fin m) : MvPolynomial (Fin n) K :=
  ∏ k ∈ Finset.univ.filter (· < j), (1 - F k)

/-- Exact polynomial telescoping identity:
`∑_j (∏_{k < j} (1 - F_k)) * F_j = 1 - ∏_j (1 - F_j)`. -/
theorem sum_booleanTelescopingMultiplier_mul {n m : ℕ} {K : Type*} [CommRing K]
    (F : Fin m → MvPolynomial (Fin n) K) :
    (∑ j : Fin m, booleanTelescopingMultiplier F j * F j) = standardAndArithmetization F := by
  have haux : ∀ k (hk : k ≤ m),
      (∑ j : Fin m with j.1 < k, booleanTelescopingMultiplier F j * F j) =
        1 - ∏ j : Fin m with j.1 < k, (1 - F j) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      let j₀ : Fin m := ⟨k, hk⟩
      have hfilt : (Finset.univ.filter fun j : Fin m => j.1 < k + 1) =
          insert j₀ (Finset.univ.filter fun j : Fin m => j.1 < k) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, j₀]
        omega
      have hnotmem : j₀ ∉ Finset.univ.filter (fun j : Fin m => j.1 < k) := by
        simp [j₀]
      have hlt_eq : (Finset.univ.filter (· < j₀)) =
          Finset.univ.filter (fun j : Fin m => j.1 < k) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, j₀]
      rw [hfilt, Finset.sum_insert hnotmem, Finset.prod_insert hnotmem, ih (Nat.le_of_succ_le hk)]
      unfold booleanTelescopingMultiplier
      rw [hlt_eq]
      ring
  have hfull : (Finset.univ.filter fun j : Fin m => j.1 < m) = Finset.univ := by
    ext j; simp
  simpa [hfull, standardAndArithmetization] using haux m le_rfl

/-- For an unsatisfiable Boolean instance `F`, `standardAndArithmetization F` evaluates to `1`
everywhere on `{0, 1}^n`, hence lies in `1 + boolIdeal`. -/
theorem standardAndArithmetization_sub_one_mem_boolIdeal {n m : ℕ} {K : Type*} [CommRing K]
    {F : Fin m → MvPolynomial (Fin n) K}
    (hbool : IsBooleanInstance F)
    (hunsat : ¬ ∃ x : Fin n → Bool, ∀ j : Fin m, eval (bitPoint x) (F j) = 0) :
    standardAndArithmetization F - 1 ∈ boolIdeal (Fin n) K := by
  rw [mem_boolIdeal_iff_forall_eval_bitPoint]
  intro x
  have hex : ∃ j : Fin m, eval (bitPoint x) (F j) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hunsat ⟨x, hall⟩
  obtain ⟨j, hj⟩ := hex
  have hj1 : eval (bitPoint x) (F j) = 1 := (hbool j x).resolve_left hj
  have hprod0 : (∏ k : Fin m, (1 - eval (bitPoint x) (F k))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj1, sub_self])
  simp only [standardAndArithmetization, map_sub, map_one, map_prod, hprod0, sub_zero, sub_self]

/-- An arithmetization of the conjunction `⋀_j (F_j = 0)`: a map producing a polynomial `andPoly F`
which takes a uniform nonzero value `falseVal ≠ 0` at every Boolean assignment falsifying at least
one `F_j`. -/
structure AndArithmetization (n m : ℕ) (K : Type*) [Field K] where
  /-- The polynomial encoding `⋀_j (F_j = 0)`. -/
  andPoly : (Fin m → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K
  /-- The nonzero field element representing `false` (e.g. `1` in the standard scheme). -/
  falseVal : K
  /-- `falseVal ≠ 0`. -/
  falseVal_ne_zero : falseVal ≠ 0
  /-- Soundness on Boolean instances: if `F` is Boolean and `x` falsifies some `F_j`, then
  `andPoly F` evaluates to `falseVal` at `x`. -/
  eval_eq_falseVal : ∀ (F : Fin m → MvPolynomial (Fin n) K), IsBooleanInstance F →
    ∀ x : Fin n → Bool, (∃ j : Fin m, eval (bitPoint x) (F j) ≠ 0) →
      eval (bitPoint x) (andPoly F) = falseVal

/-- The standard conjunction arithmetization `1 - ∏_j (1 - F_j)` with `falseVal = 1`. -/
noncomputable def standardAndScheme (n m : ℕ) (K : Type*) [Field K] :
    AndArithmetization n m K where
  andPoly := standardAndArithmetization
  falseVal := 1
  falseVal_ne_zero := one_ne_zero
  eval_eq_falseVal := fun F hbool x ⟨j, hj⟩ => by
    have hj1 : eval (bitPoint x) (F j) = 1 := (hbool j x).resolve_left hj
    have hprod0 : (∏ k : Fin m, (1 - eval (bitPoint x) (F k))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj1, sub_self])
    simp only [standardAndArithmetization, map_sub, map_one, map_prod, hprod0, sub_zero]

/-- A proof system for equations in `C` simulated by `C'-IPS_LIN'` (`C ⊆ C'`, `C'` closed under
partial assignments, scalar multiplication, and `m`-fold sums of products) that efficiently derives
the conjunction arithmetization of every Boolean instance `F` in `C`. -/
structure SufficientlyStrongSystem (n m : ℕ) (K : Type*) [Field K]
    (C C' : Set (MvPolynomial (Fin n) K)) where
  /-- Inclusion `C ⊆ C'`. -/
  subset : C ⊆ C'
  /-- Closure of `C'` under partial field-element assignments. -/
  closed_partial : ClosedUnderPartialAssign C'
  /-- Closure of `C'` under `m`-fold sums of products. -/
  closed_sum_prod : ClosedUnderSumOfProducts m C'
  /-- Closure of `C'` under scalar multiplication. -/
  closed_smul : ∀ (a : K) (p : MvPolynomial (Fin n) K), p ∈ C' → a • p ∈ C'
  /-- The underlying conjunction arithmetization scheme. -/
  scheme : AndArithmetization n m K
  /-- Efficient `C'-IPS_LIN'` derivability of `scheme.andPoly F` from any Boolean instance `F`
  in `C`. -/
  derives_and : ∀ (F : Fin m → MvPolynomial (Fin n) K),
    (∀ j, F j ∈ C) → IsBooleanInstance F →
    HasClassLinPrimeIPSDerivation C' F (scheme.andPoly F)

/-- Main barrier for Boolean instances: for any sufficiently strong proof system simulated by
`C'-IPS_LIN'`, no unsatisfiable Boolean instance `F` in `C` can support a functional lower bound
against `C'-IPS_LIN'`. -/
theorem main_barrier_for_boolean_instances {n m : ℕ} {K : Type*} [Field K]
    {C C' : Set (MvPolynomial (Fin n) K)}
    (sys : SufficientlyStrongSystem n m K C C')
    {F : Fin m → MvPolynomial (Fin n) K}
    (hFC : ∀ j, F j ∈ C)
    (hbool : IsBooleanInstance F)
    (hunsat : ¬ ∃ x : Fin n → Bool, ∀ j : Fin m, eval (bitPoint x) (F j) = 0)
    (f : MvPolynomial (Fin n) K)
    (hderiv : ∀ j : Fin m, HasClassLinPrimeIPSDerivation C' (fun _ : Fin 1 => f) (F j)) :
    ¬ (∀ G : MvPolynomial (Fin n) K,
      (∀ x : Fin n → Bool, eval (bitPoint x) G = (eval (bitPoint x) f)⁻¹) → G ∉ C') := by
  intro hhard
  obtain ⟨h, hhC', hhand⟩ := sys.derives_and F hFC hbool
  choose g hgC' hg_id using hderiv
  let G₀ : MvPolynomial (Fin n) K := ∑ j : Fin m, h j * g j 0
  let G : MvPolynomial (Fin n) K := sys.scheme.falseVal⁻¹ • G₀
  have hGC' : G ∈ C' :=
    sys.closed_smul sys.scheme.falseVal⁻¹ G₀
      (sys.closed_sum_prod h (fun j => g j 0) hhC' (fun j => hgC' j 0))
  refine hhard G (fun x => ?_) hGC'
  have hex : ∃ j : Fin m, eval (bitPoint x) (F j) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hunsat ⟨x, hall⟩
  have hand_x : eval (bitPoint x) (sys.scheme.andPoly F) = sys.scheme.falseVal :=
    sys.scheme.eval_eq_falseVal F hbool x hex
  have hhand_x := (mem_boolIdeal_iff_forall_eval_bitPoint.mp hhand) x
  simp only [map_sub, map_sum, map_mul, sub_eq_zero, hand_x] at hhand_x
  have hG₀_mul : eval (bitPoint x) G₀ * eval (bitPoint x) f = sys.scheme.falseVal :=
    (eval_bitPoint_sum_mul_eq h g F f hg_id x).trans hhand_x
  have hG_mul : eval (bitPoint x) G * eval (bitPoint x) f = 1 := by
    dsimp only [G]
    rw [← C_mul', map_mul, eval_C, mul_assoc, hG₀_mul,
      inv_mul_cancel₀ sys.scheme.falseVal_ne_zero]
  exact eq_inv_of_mul_eq_one_left hG_mul

/-- Direct specialization of the Boolean-instance barrier to the standard arithmetization
`1 - ∏_j (1 - F_j)` via `booleanTelescopingMultiplier`. -/
theorem barrier_standard_telescoping {n m : ℕ} {K : Type*} [Field K]
    (C' : Set (MvPolynomial (Fin n) K))
    (hclosed : ClosedUnderSumOfProducts m C')
    (f : MvPolynomial (Fin n) K)
    (F : Fin m → MvPolynomial (Fin n) K)
    (hbool : IsBooleanInstance F)
    (hunsat : ¬ ∃ x : Fin n → Bool, ∀ j : Fin m, eval (bitPoint x) (F j) = 0)
    (htel : ∀ j : Fin m, booleanTelescopingMultiplier F j ∈ C')
    (hhard : ∀ G ∈ C', ¬ ∀ x : Fin n → Bool, eval (bitPoint x) G = (eval (bitPoint x) f)⁻¹) :
    ¬ (∀ j : Fin m, HasClassLinPrimeIPSDerivation C' (fun _ : Fin 1 => f) (F j)) := by
  intro hderiv
  choose g hgC' hg_id using hderiv
  let G : MvPolynomial (Fin n) K := ∑ j : Fin m, booleanTelescopingMultiplier F j * g j 0
  have hGC' : G ∈ C' := hclosed (booleanTelescopingMultiplier F) (fun j => g j 0) htel
    (fun j => hgC' j 0)
  refine hhard G hGC' fun x => ?_
  have htel_x := congrArg (eval (bitPoint x)) (sum_booleanTelescopingMultiplier_mul F)
  have hand_x := (mem_boolIdeal_iff_forall_eval_bitPoint.mp
    (standardAndArithmetization_sub_one_mem_boolIdeal hbool hunsat)) x
  simp only [map_sub, map_one, sub_eq_zero] at hand_x
  rw [hand_x, map_sum] at htel_x
  have hmul : eval (bitPoint x) G * eval (bitPoint x) f = 1 :=
    (eval_bitPoint_sum_mul_eq (booleanTelescopingMultiplier F) g F f hg_id x).trans
      (by simpa [map_mul] using htel_x)
  exact eq_inv_of_mul_eq_one_left hmul

end CslibFrontier.Computability.ProofComplexity
