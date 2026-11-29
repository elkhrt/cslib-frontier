module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.CNF.PCR
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unary Sherali–Adams, Modular Nullstellensatz, and `q`-Sherali–Adams Refutations

This module formalizes three algebraic propositional refutation systems over the twin-variable
squarefree PCR encoding `Cslib.Logic.PL.CNF.toPCRPolys`, together with their soundness and exact
polynomial-size equivalence:

* `USARefutation` (`uSA`): unary Sherali–Adams refutations `∑ P_i h_i = c + J` over `ℤ` where
  `c ≥ 1`
  and `J` is a conical junta (nonnegative integer combination of literal monomials).
* `NSModQRefutation` (`NS_q^*`): generalized Nullstellensatz refutations `∑ P_i h_i = c` over
  `ZMod q` (`q ≥ 2`) with `c ≠ 0` in `ZMod q`.
* `SAQRefutation` (`SA_q`): `q`-Sherali–Adams refutations `∑ P_i h_i = c + q • J'` over `ℤ` with
  `1 ≤ c < q` and conical junta `J'`.

Every `SA_q` refutation of unary size `S` projects directly to both an `NS_q^*` refutation of size
at most `S` and a `uSA` refutation of exact size `S`. Conversely, combining an `NS_q^*` refutation
of size at most `S₁` and a `uSA` refutation of size at most `S₂` produces an `SA_q` refutation of
unary size at most `8 * q * (S₁ + 1) * (S₂ + 1)`.

## Main definitions

* `CslibFrontier.Logics.Propositional.Algebraic.SheraliAdams.unaryNorm`
* `CslibFrontier.Logics.Propositional.Algebraic.SheraliAdams.IsConicalJunta`
* `CslibFrontier.Logics.Propositional.Algebraic.SheraliAdams.USARefutation`
* `CslibFrontier.Logics.Propositional.Algebraic.SheraliAdams.NSModQRefutation`
* `CslibFrontier.Logics.Propositional.Algebraic.SheraliAdams.SAQRefutation`

## Main results

* `CslibFrontier.Logics.Propositional.Algebraic.SheraliAdams.USARefutation.not_satisfiable`
* `CslibFrontier.Logics.Propositional.Algebraic.SheraliAdams.NSModQRefutation.not_satisfiable`
* `CslibFrontier.Logics.Propositional.Algebraic.SheraliAdams.SAQRefutation.not_satisfiable`
* `CslibFrontier.Logics.Propositional.Algebraic.SheraliAdams.saq_iff_nsModQ_and_uSA`
-/

@[expose] public section

namespace CslibFrontier.Logics.Propositional.Algebraic.SheraliAdams

open Cslib.Logic.PL MvPolynomial

/-! ### Unary norm and conical juntas over `ℤ` -/

/-- Unary (`ℓ₁`) norm of an integer multivariate polynomial, measured as the sum of absolute values
of its coefficients. -/
noncomputable def unaryNorm {σ : Type*} (p : MvPolynomial σ ℤ) : ℕ :=
  ∑ m ∈ p.support, (p.coeff m).natAbs

/-- A polynomial in twin literal variables is a **conical junta** when every monomial coefficient
is a nonnegative integer. -/
def IsConicalJunta {V : Type*} (J : MvPolynomial (Literal V) ℤ) : Prop :=
  ∀ m : Literal V →₀ ℕ, 0 ≤ J.coeff m

theorem unaryNorm_eq {σ : Type*} (p : MvPolynomial σ ℤ) :
    unaryNorm p = ∑ m ∈ p.support, (p.coeff m).natAbs := rfl

theorem isConicalJunta_iff {V : Type*} (J : MvPolynomial (Literal V) ℤ) :
    IsConicalJunta J ↔ ∀ m : Literal V →₀ ℕ, 0 ≤ J.coeff m := Iff.rfl

@[simp] theorem unaryNorm_zero {σ : Type*} : unaryNorm (0 : MvPolynomial σ ℤ) = 0 := by
  simp [unaryNorm]

theorem unaryNorm_monomial {σ : Type*} (m : σ →₀ ℕ) (a : ℤ) :
    unaryNorm (monomial m a) = a.natAbs := by
  classical
  by_cases ha : a = 0
  · subst ha; simp [unaryNorm]
  · simp [unaryNorm, MvPolynomial.support_monomial, ha]

theorem unaryNorm_C {σ : Type*} (a : ℤ) : unaryNorm (C a : MvPolynomial σ ℤ) = a.natAbs := by
  rw [MvPolynomial.C_apply, unaryNorm_monomial]

theorem unaryNorm_X {σ : Type*} (x : σ) : unaryNorm (X x : MvPolynomial σ ℤ) = 1 := by
  rw [MvPolynomial.X, unaryNorm_monomial]; rfl

theorem unaryNorm_neg {σ : Type*} (p : MvPolynomial σ ℤ) : unaryNorm (-p) = unaryNorm p := by
  classical
  simp only [unaryNorm, MvPolynomial.support_neg, MvPolynomial.coeff_neg, Int.natAbs_neg]

private theorem unaryNorm_eq_sum_of_subset {σ : Type*} (p : MvPolynomial σ ℤ)
    {s : Finset (σ →₀ ℕ)} (hs : p.support ⊆ s) :
    unaryNorm p = ∑ m ∈ s, (p.coeff m).natAbs := by
  rw [unaryNorm]
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.mp hm]
  rfl

theorem unaryNorm_add_le {σ : Type*} (p q : MvPolynomial σ ℤ) :
    unaryNorm (p + q) ≤ unaryNorm p + unaryNorm q := by
  classical
  let s := p.support ∪ q.support
  have hp : unaryNorm p = ∑ m ∈ s, (p.coeff m).natAbs :=
    unaryNorm_eq_sum_of_subset p Finset.subset_union_left
  have hq : unaryNorm q = ∑ m ∈ s, (q.coeff m).natAbs :=
    unaryNorm_eq_sum_of_subset q Finset.subset_union_right
  have hpq : unaryNorm (p + q) = ∑ m ∈ s, ((p + q).coeff m).natAbs :=
    unaryNorm_eq_sum_of_subset (p + q) MvPolynomial.support_add
  rw [hp, hq, hpq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  have hc : (p + q).coeff m = p.coeff m + q.coeff m := by simp
  rw [hc]
  exact Int.natAbs_add_le _ _

theorem unaryNorm_sub_le {σ : Type*} (p q : MvPolynomial σ ℤ) :
    unaryNorm (p - q) ≤ unaryNorm p + unaryNorm q := by
  rw [sub_eq_add_neg]
  exact (unaryNorm_add_le p (-q)).trans (by rw [unaryNorm_neg])

theorem unaryNorm_sum_le {ι σ : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    unaryNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, unaryNorm (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (unaryNorm_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem unaryNorm_zsmul {σ : Type*} (a : ℤ) (p : MvPolynomial σ ℤ) :
    unaryNorm (a • p) = a.natAbs * unaryNorm p := by
  classical
  by_cases ha : a = 0
  · subst ha; simp
  · have hsup : (a • p).support = p.support := by
      ext m
      simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul,
        mul_ne_zero_iff]
      exact and_iff_right ha
    rw [unaryNorm, hsup, unaryNorm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, Int.natAbs_mul]

private theorem unaryNorm_monomial_mul_le {σ : Type*} (m : σ →₀ ℕ) (a : ℤ)
    (q : MvPolynomial σ ℤ) :
    unaryNorm (monomial m a * q) ≤ a.natAbs * unaryNorm q := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum q]
  rw [Finset.mul_sum]
  refine (unaryNorm_sum_le q.support _).trans ?_
  rw [unaryNorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [MvPolynomial.monomial_mul_monomial, unaryNorm_monomial, Int.natAbs_mul]

theorem unaryNorm_mul_le {σ : Type*} (p q : MvPolynomial σ ℤ) :
    unaryNorm (p * q) ≤ unaryNorm p * unaryNorm q := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [Finset.sum_mul]
  refine (unaryNorm_sum_le p.support _).trans ?_
  rw [unaryNorm, Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ => unaryNorm_monomial_mul_le m (p.coeff m) q

/-- Conical juntas are closed under addition. -/
theorem IsConicalJunta.add {V : Type*} {J₁ J₂ : MvPolynomial (Literal V) ℤ}
    (h₁ : IsConicalJunta J₁) (h₂ : IsConicalJunta J₂) : IsConicalJunta (J₁ + J₂) := fun m => by
  have hc : (J₁ + J₂).coeff m = J₁.coeff m + J₂.coeff m := by simp
  rw [hc]; exact add_nonneg (h₁ m) (h₂ m)

/-- Conical juntas are closed under nonnegative integer scalar multiplication. -/
theorem IsConicalJunta.natCast_smul {V : Type*} (k : ℕ) {J : MvPolynomial (Literal V) ℤ}
    (hJ : IsConicalJunta J) : IsConicalJunta ((k : ℤ) • J) := fun m => by
  rw [MvPolynomial.coeff_smul, smul_eq_mul]
  exact mul_nonneg (Nat.cast_nonneg k) (hJ m)

/-- Conical juntas are closed under multiplication. -/
theorem IsConicalJunta.mul {V : Type*} {J₁ J₂ : MvPolynomial (Literal V) ℤ}
    (h₁ : IsConicalJunta J₁) (h₂ : IsConicalJunta J₂) : IsConicalJunta (J₁ * J₂) := fun m => by
  classical
  rw [MvPolynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (h₁ x.1) (h₂ x.2)

/-- Every conical junta evaluates to a nonnegative integer on every Boolean twin-variable
assignment. -/
theorem IsConicalJunta.eval_nonneg {V : Type*} {J : MvPolynomial (Literal V) ℤ}
    (hJ : IsConicalJunta J) (σ : V → Bool) :
    0 ≤ eval (Literal.toPolyAssignment ℤ σ) J := by
  conv_rhs => rw [MvPolynomial.as_sum J]
  rw [map_sum]
  refine Finset.sum_nonneg fun m _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod]
  refine mul_nonneg (hJ m) ?_
  classical
  clear hJ
  induction m.support using Finset.induction with
  | empty => simp
  | @insert l s hl ih =>
    rw [Finset.prod_insert hl]
    refine mul_nonneg (pow_nonneg ?_ _) ih
    cases h : Literal.eval σ l <;> simp [Literal.toPolyAssignment, h]

/-! ### Connecting `φ.toPCRPolys ℤ` and `φ.toPCRPolys (ZMod q)` -/

private theorem map_toPCRPoly_int {V : Type*} [DecidableEq V] (R : Type*) [CommRing R]
    (c : Clause V) :
    MvPolynomial.map (Int.castRingHom R) (c.toPCRPoly ℤ) = c.toPCRPoly R := by
  rw [Clause.toPCRPoly_eq_prod, Clause.toPCRPoly_eq_prod, map_prod]
  refine Finset.prod_congr rfl fun l _ => MvPolynomial.map_X _ _

private theorem map_complementAxiom_int {V : Type*} (R : Type*) [CommRing R] (v : V) :
    MvPolynomial.map (Int.castRingHom R) (PCR.complementAxiom v : MvPolynomial (Literal V) ℤ) =
      (PCR.complementAxiom v : MvPolynomial (Literal V) R) := by
  simp [PCR.complementAxiom]

private theorem map_boolAxiom_int {V : Type*} (R : Type*) [CommRing R] (l : Literal V) :
    MvPolynomial.map (Int.castRingHom R) (Algebraic.boolAxiom l : MvPolynomial (Literal V) ℤ) =
      (Algebraic.boolAxiom l : MvPolynomial (Literal V) R) := by
  simp [Algebraic.boolAxiom]

section PCRBridge

variable {V : Type*} [DecidableEq V] [Fintype V]

private theorem map_toPCRPolys_int (R : Type*) [CommRing R] (φ : CNF V) :
    (φ.toPCRPolys ℤ).map (MvPolynomial.map (Int.castRingHom R)) = φ.toPCRPolys R := by
  simp only [CNF.toPCRPolys, PCR.axioms, Algebraic.boolAxioms, List.map_append, List.map_map]
  congr 1
  · exact List.map_congr_left fun c _ => map_toPCRPoly_int R c
  · congr 1
    · exact List.map_congr_left fun v _ => map_complementAxiom_int R v
    · exact List.map_congr_left fun l _ => map_boolAxiom_int R l

private theorem length_toPCRPolys_eq (R : Type*) [CommRing R] (φ : CNF V) :
    (φ.toPCRPolys R).length = (φ.toPCRPolys ℤ).length := by
  rw [← map_toPCRPolys_int R φ, List.length_map]

private theorem unaryNorm_mem_toPCRPolys_le (φ : CNF V) {h : MvPolynomial (Literal V) ℤ}
    (hh : h ∈ φ.toPCRPolys ℤ) : unaryNorm h ≤ 3 := by
  rcases List.mem_append.mp hh with hc | hax
  · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hc
    have hprod : unaryNorm (c.toPCRPoly ℤ) ≤ 1 := by
      rw [Clause.toPCRPoly_eq_prod]
      induction c.toFinset using Finset.induction with
      | empty =>
        rw [Finset.prod_empty, show (1 : MvPolynomial (Literal V) ℤ) = C 1 from rfl, unaryNorm_C]
        rfl
      | insert l s hl ih =>
        rw [Finset.prod_insert hl]
        exact (unaryNorm_mul_le _ _).trans (by rw [unaryNorm_X, one_mul]; exact ih)
    omega
  · rcases List.mem_append.mp hax with hcomp | hbool
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hcomp
      change unaryNorm (X (v, true) + X (v, false) - (1 : MvPolynomial (Literal V) ℤ)) ≤ 3
      have h1 : unaryNorm (X (v, true) + X (v, false) : MvPolynomial (Literal V) ℤ) ≤ 2 :=
        (unaryNorm_add_le _ _).trans (by rw [unaryNorm_X, unaryNorm_X])
      have h2 : unaryNorm (1 : MvPolynomial (Literal V) ℤ) = 1 := by
        rw [show (1 : MvPolynomial (Literal V) ℤ) = C 1 from rfl, unaryNorm_C]; rfl
      exact (unaryNorm_sub_le _ _).trans (by omega)
    · obtain ⟨l, rfl⟩ := Algebraic.mem_boolAxioms.mp hbool
      change unaryNorm ((X l : MvPolynomial (Literal V) ℤ) ^ 2 - X l) ≤ 3
      have hsq : unaryNorm ((X l : MvPolynomial (Literal V) ℤ) ^ 2) ≤ 1 := by
        rw [sq]
        exact (unaryNorm_mul_le _ _).trans (by rw [unaryNorm_X])
      exact (unaryNorm_sub_le _ _).trans (by rw [unaryNorm_X]; omega)

end PCRBridge

/-! ### Unary Sherali–Adams, `NS_q^*`, and `SA_q` -/

section Systems

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Unary Sherali–Adams refutation of `φ`: an integer polynomial identity `∑ P_i h_i = c + J`
over `φ.toPCRPolys ℤ` with `c ≥ 1` and a conical junta `J`. -/
structure USARefutation (φ : CNF V) where
  /-- Polynomial multipliers for the PCR equations of `φ`. -/
  multipliers : Fin (φ.toPCRPolys ℤ).length → MvPolynomial (Literal V) ℤ
  /-- Positive constant `c ≥ 1`. -/
  c : ℕ
  /-- Positivity of `c`. -/
  hc_pos : 1 ≤ c
  /-- Conical junta `J`. -/
  junta : MvPolynomial (Literal V) ℤ
  /-- Nonnegativity of every monomial coefficient of `J`. -/
  hjunta : IsConicalJunta junta
  /-- The Sherali–Adams polynomial identity `∑ P_i h_i = c + J`. -/
  identity :
    ∑ i : Fin (φ.toPCRPolys ℤ).length, multipliers i * (φ.toPCRPolys ℤ)[i] =
      C (c : ℤ) + junta

/-- Unary size of a `uSA` refutation. -/
noncomputable def USARefutation.size {φ : CNF V} (π : USARefutation φ) : ℕ :=
  (∑ i : Fin (φ.toPCRPolys ℤ).length, unaryNorm (π.multipliers i)) + π.c + unaryNorm π.junta

theorem USARefutation.size_eq {φ : CNF V} (π : USARefutation φ) :
    π.size =
      (∑ i : Fin (φ.toPCRPolys ℤ).length, unaryNorm (π.multipliers i)) + π.c + unaryNorm π.junta :=
  rfl

/-- Generalized Nullstellensatz refutation of `φ` over `ZMod q`: a polynomial identity
`∑ P_i h_i = c` over `(ZMod q)[Literal V]` with nonzero constant `c ∈ ZMod q`. -/
structure NSModQRefutation (q : ℕ) (φ : CNF V) where
  /-- Polynomial multipliers over `ZMod q`. -/
  multipliers : Fin (φ.toPCRPolys (ZMod q)).length → MvPolynomial (Literal V) (ZMod q)
  /-- Nonzero constant `c ∈ ZMod q`. -/
  c : ZMod q
  /-- Nonzeroness of `c` in `ZMod q`. -/
  hc_ne : c ≠ 0
  /-- The Nullstellensatz identity `∑ P_i h_i = c` over `ZMod q`. -/
  identity :
    ∑ i : Fin (φ.toPCRPolys (ZMod q)).length, multipliers i * (φ.toPCRPolys (ZMod q))[i] = C c

/-- Size of an `NS_q^*` refutation, measured by total monomial count across multipliers. -/
noncomputable def NSModQRefutation.size {q : ℕ} {φ : CNF V} (π : NSModQRefutation q φ) : ℕ :=
  ∑ i : Fin (φ.toPCRPolys (ZMod q)).length, (π.multipliers i).support.card

theorem NSModQRefutation.size_eq {q : ℕ} {φ : CNF V} (π : NSModQRefutation q φ) :
    π.size = ∑ i : Fin (φ.toPCRPolys (ZMod q)).length, (π.multipliers i).support.card := rfl

/-- `q`-Sherali–Adams refutation of `φ`: an integer polynomial identity `∑ P_i h_i = c + q • J'`
with `1 ≤ c < q` and a conical junta `J'`. -/
structure SAQRefutation (q : ℕ) (φ : CNF V) where
  /-- Polynomial multipliers over `ℤ`. -/
  multipliers : Fin (φ.toPCRPolys ℤ).length → MvPolynomial (Literal V) ℤ
  /-- Constant `c` with `1 ≤ c < q`. -/
  c : ℕ
  /-- Lower bound `1 ≤ c`. -/
  hc_pos : 1 ≤ c
  /-- Upper bound `c < q`. -/
  hc_lt : c < q
  /-- Conical junta factor `J'` (so the full junta is `q • J'`). -/
  juntaDiv : MvPolynomial (Literal V) ℤ
  /-- Nonnegativity of every monomial coefficient of `J'`. -/
  hjuntaDiv : IsConicalJunta juntaDiv
  /-- The `SA_q` polynomial identity `∑ P_i h_i = c + q • J'`. -/
  identity :
    ∑ i : Fin (φ.toPCRPolys ℤ).length, multipliers i * (φ.toPCRPolys ℤ)[i] =
      C (c : ℤ) + (q : ℤ) • juntaDiv

/-- Unary size of an `SA_q` refutation. -/
noncomputable def SAQRefutation.size {q : ℕ} {φ : CNF V} (π : SAQRefutation q φ) : ℕ :=
  (∑ i : Fin (φ.toPCRPolys ℤ).length, unaryNorm (π.multipliers i)) + π.c +
    q * unaryNorm π.juntaDiv

theorem SAQRefutation.size_eq {q : ℕ} {φ : CNF V} (π : SAQRefutation q φ) :
    π.size =
      (∑ i : Fin (φ.toPCRPolys ℤ).length, unaryNorm (π.multipliers i)) + π.c +
        q * unaryNorm π.juntaDiv := rfl

/-- Soundness of unary Sherali–Adams refutations. -/
theorem USARefutation.not_satisfiable {φ : CNF V} (π : USARefutation φ) : ¬ φ.Satisfiable := by
  rintro ⟨σ, hσ⟩
  have hzero := (CNF.eval_eq_true_iff_forall_eval_toPCRPolys_eq_zero (R := ℤ) φ σ).mp hσ
  have hev := congrArg (MvPolynomial.eval (Literal.toPolyAssignment ℤ σ)) π.identity
  rw [map_sum, map_add, eval_C] at hev
  have hlhs : (∑ i : Fin (φ.toPCRPolys ℤ).length,
      eval (Literal.toPolyAssignment ℤ σ) (π.multipliers i * (φ.toPCRPolys ℤ)[i])) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hmem : (φ.toPCRPolys ℤ)[i] ∈ φ.toPCRPolys ℤ := List.getElem_mem i.isLt
    rw [map_mul, hzero _ hmem, mul_zero]
  rw [hlhs] at hev
  have hJ := π.hjunta.eval_nonneg σ
  have hc : (1 : ℤ) ≤ (π.c : ℤ) := by exact_mod_cast π.hc_pos
  linarith

/-- Soundness of generalized Nullstellensatz refutations modulo `q ≥ 2`. -/
theorem NSModQRefutation.not_satisfiable {q : ℕ} (hq : 2 ≤ q) {φ : CNF V}
    (π : NSModQRefutation q φ) : ¬ φ.Satisfiable := by
  have : NeZero q := ⟨by omega⟩
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
  rintro ⟨σ, hσ⟩
  have hzero := (CNF.eval_eq_true_iff_forall_eval_toPCRPolys_eq_zero (R := ZMod q) φ σ).mp hσ
  have hev := congrArg (MvPolynomial.eval (Literal.toPolyAssignment (ZMod q) σ)) π.identity
  rw [map_sum, eval_C] at hev
  have hlhs : (∑ i : Fin (φ.toPCRPolys (ZMod q)).length,
      eval (Literal.toPolyAssignment (ZMod q) σ)
        (π.multipliers i * (φ.toPCRPolys (ZMod q))[i])) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hmem : (φ.toPCRPolys (ZMod q))[i] ∈ φ.toPCRPolys (ZMod q) := List.getElem_mem i.isLt
    rw [map_mul, hzero _ hmem, mul_zero]
  rw [hlhs] at hev
  exact π.hc_ne hev.symm

/-- View an `SA_q` refutation as a `uSA` refutation of identical unary size. -/
noncomputable def SAQRefutation.toUSARefutation {q : ℕ} {φ : CNF V} (π : SAQRefutation q φ) :
    USARefutation φ where
  multipliers := π.multipliers
  c := π.c
  hc_pos := π.hc_pos
  junta := (q : ℤ) • π.juntaDiv
  hjunta := π.hjuntaDiv.natCast_smul q
  identity := π.identity

theorem SAQRefutation.size_toUSARefutation {q : ℕ} {φ : CNF V} (π : SAQRefutation q φ) :
    π.toUSARefutation.size = π.size := by
  rw [USARefutation.size_eq, SAQRefutation.size_eq]
  simp only [toUSARefutation, unaryNorm_zsmul, Int.natAbs_natCast]

/-- Soundness of `q`-Sherali–Adams refutations. -/
theorem SAQRefutation.not_satisfiable {q : ℕ} {φ : CNF V} (π : SAQRefutation q φ) :
    ¬ φ.Satisfiable :=
  π.toUSARefutation.not_satisfiable

end Systems

/-! ### Lifting, division by `q`, and positive/negative split -/

private noncomputable def liftModQ {σ : Type*} (q : ℕ) (p : MvPolynomial σ (ZMod q)) :
    MvPolynomial σ ℤ :=
  ∑ m ∈ p.support, monomial m ((p.coeff m).val : ℤ)

private theorem map_liftModQ {σ : Type*} {q : ℕ} [NeZero q] (p : MvPolynomial σ (ZMod q)) :
    MvPolynomial.map (Int.castRingHom (ZMod q)) (liftModQ q p) = p := by
  classical
  rw [liftModQ, map_sum]
  conv_rhs => rw [MvPolynomial.as_sum p]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.map_monomial, eq_intCast, Int.cast_natCast, ZMod.natCast_zmod_val]

private theorem unaryNorm_liftModQ_le {σ : Type*} {q : ℕ} [NeZero q] (p : MvPolynomial σ (ZMod q)) :
    unaryNorm (liftModQ q p) ≤ q * p.support.card := by
  classical
  rw [liftModQ]
  refine (unaryNorm_sum_le p.support _).trans ?_
  have hle : ∀ m ∈ p.support, unaryNorm (monomial m ((p.coeff m).val : ℤ)) ≤ q := fun m _ => by
    rw [unaryNorm_monomial, Int.natAbs_natCast]
    exact le_of_lt (ZMod.val_lt _)
  exact (Finset.sum_le_sum hle).trans (by simp [mul_comm])

private noncomputable def divByQ {σ : Type*} (q : ℕ) (p : MvPolynomial σ ℤ) : MvPolynomial σ ℤ :=
  ∑ m ∈ p.support, monomial m (p.coeff m / (q : ℤ))

private theorem coeff_divByQ {σ : Type*} (q : ℕ) (p : MvPolynomial σ ℤ) (m : σ →₀ ℕ) :
    (divByQ q p).coeff m = p.coeff m / (q : ℤ) := by
  classical
  rw [divByQ, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ p.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd hm h
  · rw [Finset.sum_eq_zero fun b hb => by simp [show b ≠ m from fun h => hm (h ▸ hb)]]
    rw [MvPolynomial.notMem_support_iff.mp hm]
    simp

private theorem smul_divByQ_eq {σ : Type*} {q : ℕ} (p : MvPolynomial σ ℤ)
    (h0 : MvPolynomial.map (Int.castRingHom (ZMod q)) p = 0) :
    (q : ℤ) • divByQ q p = p := by
  ext m
  rw [MvPolynomial.coeff_smul, smul_eq_mul, coeff_divByQ]
  have hcm : ((p.coeff m : ℤ) : ZMod q) = 0 := by
    have h := congrArg (fun r => r.coeff m) h0
    simpa [MvPolynomial.coeff_map] using h
  have hdvd : (q : ℤ) ∣ p.coeff m := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcm
  exact Int.mul_ediv_cancel' hdvd

private theorem mul_unaryNorm_divByQ_eq {σ : Type*} {q : ℕ} (p : MvPolynomial σ ℤ)
    (h0 : MvPolynomial.map (Int.castRingHom (ZMod q)) p = 0) :
    q * unaryNorm (divByQ q p) = unaryNorm p := by
  have h := congrArg unaryNorm (smul_divByQ_eq p h0)
  rw [unaryNorm_zsmul, Int.natAbs_natCast] at h
  exact h

private noncomputable def posPart {V : Type*} (p : MvPolynomial (Literal V) ℤ) :
    MvPolynomial (Literal V) ℤ :=
  ∑ m ∈ p.support, if 0 ≤ p.coeff m then monomial m (p.coeff m) else 0

private noncomputable def negPart {V : Type*} (p : MvPolynomial (Literal V) ℤ) :
    MvPolynomial (Literal V) ℤ :=
  ∑ m ∈ p.support, if p.coeff m < 0 then monomial m (-p.coeff m) else 0

private theorem coeff_posPart {V : Type*} (p : MvPolynomial (Literal V) ℤ)
    (m : Literal V →₀ ℕ) :
    (posPart p).coeff m = if 0 ≤ p.coeff m then p.coeff m else 0 := by
  classical
  rw [posPart, MvPolynomial.coeff_sum]
  by_cases hm : m ∈ p.support
  · rw [Finset.sum_eq_single m]
    · split_ifs <;> simp
    · intro b _ hb; split_ifs <;> simp [MvPolynomial.coeff_monomial, hb]
    · intro h; exact absurd hm h
  · rw [Finset.sum_eq_zero fun b hb => by
      split_ifs <;> simp [MvPolynomial.coeff_monomial, show b ≠ m from fun h => hm (h ▸ hb)]]
    rw [MvPolynomial.notMem_support_iff.mp hm]
    simp

private theorem coeff_negPart {V : Type*} (p : MvPolynomial (Literal V) ℤ)
    (m : Literal V →₀ ℕ) :
    (negPart p).coeff m = if p.coeff m < 0 then -p.coeff m else 0 := by
  classical
  rw [negPart, MvPolynomial.coeff_sum]
  by_cases hm : m ∈ p.support
  · rw [Finset.sum_eq_single m]
    · split_ifs <;> simp
    · intro b _ hb; split_ifs <;> simp [MvPolynomial.coeff_monomial, hb]
    · intro h; exact absurd hm h
  · rw [Finset.sum_eq_zero fun b hb => by
      split_ifs <;> simp [MvPolynomial.coeff_monomial, show b ≠ m from fun h => hm (h ▸ hb)]]
    rw [MvPolynomial.notMem_support_iff.mp hm]
    simp

private theorem isConicalJunta_posPart {V : Type*} (p : MvPolynomial (Literal V) ℤ) :
    IsConicalJunta (posPart p) := fun m => by
  rw [coeff_posPart]; split_ifs with h <;> linarith

private theorem isConicalJunta_negPart {V : Type*} (p : MvPolynomial (Literal V) ℤ) :
    IsConicalJunta (negPart p) := fun m => by
  rw [coeff_negPart]; split_ifs with h <;> linarith

private theorem posPart_sub_negPart {V : Type*} (p : MvPolynomial (Literal V) ℤ) :
    posPart p - negPart p = p := by
  ext m
  rw [MvPolynomial.coeff_sub, coeff_posPart, coeff_negPart]
  by_cases h : 0 ≤ p.coeff m
  · have hlt : ¬ p.coeff m < 0 := not_lt.mpr h
    simp [h, hlt]
  · have hlt : p.coeff m < 0 := lt_of_not_ge h
    simp [h, hlt]

private theorem unaryNorm_posPart_le {V : Type*} (p : MvPolynomial (Literal V) ℤ) :
    unaryNorm (posPart p) ≤ unaryNorm p := by
  classical
  have hsub : (posPart p).support ⊆ p.support := fun m hm => by
    rw [MvPolynomial.mem_support_iff, coeff_posPart] at hm
    rw [MvPolynomial.mem_support_iff]
    intro h0; simp [h0] at hm
  rw [unaryNorm_eq_sum_of_subset _ hsub, unaryNorm]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [coeff_posPart]
  split_ifs <;> simp

private theorem unaryNorm_negPart_le {V : Type*} (p : MvPolynomial (Literal V) ℤ) :
    unaryNorm (negPart p) ≤ unaryNorm p := by
  classical
  have hsub : (negPart p).support ⊆ p.support := fun m hm => by
    rw [MvPolynomial.mem_support_iff, coeff_negPart] at hm
    rw [MvPolynomial.mem_support_iff]
    intro h0; simp [h0] at hm
  rw [unaryNorm_eq_sum_of_subset _ hsub, unaryNorm]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [coeff_negPart]
  split_ifs <;> simp

/-! ### Main intersection theorem for `SA_q`, `NS_q^*`, and `uSA` -/

section MainTheorem

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- For every `q ≥ 2`, a CNF formula `φ` admits a polynomial-size `SA_q` refutation if and only
if it admits both a polynomial-size `NS_q^*` refutation and a polynomial-size `uSA` refutation:

* From `π_ns : NS_q^*` of size at most `S₁` and `π_usa : uSA` of size at most `S₂`, we construct
  `π_sa : SA_q` of unary size at most `8 * q * (S₁ + 1) * (S₂ + 1)`.
* Conversely, every `π_sa : SA_q` of size `S` projects to `π_ns : NS_q^*` of size at most `S` and
  `π_usa : uSA` of exact size `S`. -/
theorem saq_iff_nsModQ_and_uSA {q : ℕ} (hq : 2 ≤ q) {φ : CNF V} {S₁ S₂ : ℕ} :
    (∀ (π_ns : NSModQRefutation q φ) (π_usa : USARefutation φ),
      π_ns.size ≤ S₁ → π_usa.size ≤ S₂ →
      ∃ π_sa : SAQRefutation q φ, π_sa.size ≤ 8 * q * (S₁ + 1) * (S₂ + 1)) ∧
    (∀ π_sa : SAQRefutation q φ,
      ∃ (π_ns : NSModQRefutation q φ) (π_usa : USARefutation φ),
        π_ns.size ≤ π_sa.size ∧ π_usa.size = π_sa.size) := by
  have : NeZero q := ⟨by omega⟩
  have hlen : (φ.toPCRPolys (ZMod q)).length = (φ.toPCRPolys ℤ).length :=
    length_toPCRPolys_eq (ZMod q) φ
  have hmap_idx : ∀ i : Fin (φ.toPCRPolys ℤ).length,
      MvPolynomial.map (Int.castRingHom (ZMod q)) (φ.toPCRPolys ℤ)[i] =
        (φ.toPCRPolys (ZMod q))[i.cast hlen.symm] := fun i => by
    have h := congrArg (fun l => l[i.val]?) (map_toPCRPolys_int (ZMod q) φ)
    simp only [List.getElem?_map, List.getElem?_eq_getElem i.isLt, Option.map_some] at h
    have hlt : i.val < (φ.toPCRPolys (ZMod q)).length := by omega
    rw [List.getElem?_eq_getElem hlt] at h
    exact Option.some.inj h
  constructor
  · intro π_ns π_usa hS₁ hS₂
    let P' : Fin (φ.toPCRPolys ℤ).length → MvPolynomial (Literal V) ℤ :=
      fun i => liftModQ q (π_ns.multipliers (i.cast hlen.symm))
    let c₀ : ℕ := π_ns.c.val
    have hc₀_pos : 1 ≤ c₀ := by
      by_contra h
      have h0 : π_ns.c.val = 0 := by omega
      exact π_ns.hc_ne ((ZMod.val_eq_zero π_ns.c).mp h0)
    have hc₀_lt : c₀ < q := ZMod.val_lt π_ns.c
    let D : MvPolynomial (Literal V) ℤ :=
      (∑ i : Fin (φ.toPCRPolys ℤ).length, P' i * (φ.toPCRPolys ℤ)[i]) - C (c₀ : ℤ)
    have hD_mod : MvPolynomial.map (Int.castRingHom (ZMod q)) D = 0 := by
      have hC : MvPolynomial.map (Int.castRingHom (ZMod q))
          (C (c₀ : ℤ) : MvPolynomial (Literal V) ℤ) = C π_ns.c := by
        rw [MvPolynomial.map_C]
        simp [c₀]
      simp only [D, map_sub, map_sum, map_mul, hC]
      have hsum :
          (∑ i : Fin (φ.toPCRPolys ℤ).length,
            MvPolynomial.map (Int.castRingHom (ZMod q)) (P' i) *
            MvPolynomial.map (Int.castRingHom (ZMod q)) (φ.toPCRPolys ℤ)[i]) =
          ∑ j : Fin (φ.toPCRPolys (ZMod q)).length,
            π_ns.multipliers j * (φ.toPCRPolys (ZMod q))[j] := by
        refine Fintype.sum_equiv (finCongr hlen.symm) _ _ fun i => ?_
        simp only [P', finCongr_apply, map_liftModQ, hmap_idx]
      rw [hsum, π_ns.identity, sub_self]
    let R : MvPolynomial (Literal V) ℤ := divByQ q D
    have hR_eq : ∑ i : Fin (φ.toPCRPolys ℤ).length, P' i * (φ.toPCRPolys ℤ)[i] =
        C (c₀ : ℤ) + (q : ℤ) • R := by
      have h1 := smul_divByQ_eq D hD_mod
      change (q : ℤ) • R = (∑ i, P' i * (φ.toPCRPolys ℤ)[i]) - C (c₀ : ℤ) at h1
      rw [h1, add_sub_cancel]
    let Rp := posPart R
    let Rn := negPart R
    let P'' : Fin (φ.toPCRPolys ℤ).length → MvPolynomial (Literal V) ℤ :=
      fun i => P' i + (q : ℤ) • (Rn * π_usa.multipliers i)
    let J' : MvPolynomial (Literal V) ℤ := Rp + Rn * (C ((π_usa.c - 1 : ℕ) : ℤ) + π_usa.junta)
    have hJ' : IsConicalJunta J' := by
      refine (isConicalJunta_posPart R).add ((isConicalJunta_negPart R).mul ?_)
      have hC : IsConicalJunta (C ((π_usa.c - 1 : ℕ) : ℤ) : MvPolynomial (Literal V) ℤ) :=
        fun m => by
          rw [MvPolynomial.coeff_C]
          split_ifs <;> exact Int.natCast_nonneg _
      exact hC.add π_usa.hjunta
    have hId : ∑ i : Fin (φ.toPCRPolys ℤ).length, P'' i * (φ.toPCRPolys ℤ)[i] =
        C (c₀ : ℤ) + (q : ℤ) • J' := by
      have h1 : (∑ i : Fin (φ.toPCRPolys ℤ).length, P'' i * (φ.toPCRPolys ℤ)[i]) =
          (∑ i, P' i * (φ.toPCRPolys ℤ)[i]) +
            (q : ℤ) • (Rn * ∑ i, π_usa.multipliers i * (φ.toPCRPolys ℤ)[i]) := by
        simp only [P'', add_mul, Finset.sum_add_distrib, smul_mul_assoc, Finset.smul_sum,
          mul_assoc, Finset.mul_sum]
      rw [h1, hR_eq, π_usa.identity]
      have hRnC : (C ((π_usa.c : ℕ) : ℤ) : MvPolynomial (Literal V) ℤ) =
          1 + C ((π_usa.c - 1 : ℕ) : ℤ) := by
        have hc : π_usa.c = 1 + (π_usa.c - 1) := by have := π_usa.hc_pos; omega
        conv_lhs => rw [hc, Nat.cast_add, Nat.cast_one, map_add, map_one]
      have hRsplit : R = Rp - Rn := (posPart_sub_negPart R).symm
      rw [hRnC, hRsplit]
      have hsmul_sub : (q : ℤ) • (Rp - Rn) + (q : ℤ) • (Rn * (1 + C ((π_usa.c - 1 : ℕ) : ℤ) +
          π_usa.junta)) =
          (q : ℤ) • (Rp + Rn * (C ((π_usa.c - 1 : ℕ) : ℤ) + π_usa.junta)) := by
        rw [← smul_add]
        congr 1
        ring
      rw [add_assoc, hsmul_sub]
    let π_sa : SAQRefutation q φ :=
      { multipliers := P''
        c := c₀
        hc_pos := hc₀_pos
        hc_lt := hc₀_lt
        juntaDiv := J'
        hjuntaDiv := hJ'
        identity := hId }
    refine ⟨π_sa, ?_⟩
    rw [SAQRefutation.size_eq]
    rw [NSModQRefutation.size_eq] at hS₁
    rw [USARefutation.size_eq] at hS₂
    have hP'_sum : ∑ i : Fin (φ.toPCRPolys ℤ).length, unaryNorm (P' i) ≤ q * S₁ := by
      have h1 : ∀ i : Fin (φ.toPCRPolys ℤ).length,
          unaryNorm (P' i) ≤ q * (π_ns.multipliers (i.cast hlen.symm)).support.card :=
        fun i => unaryNorm_liftModQ_le _
      have h2 : ∑ i : Fin (φ.toPCRPolys ℤ).length, unaryNorm (P' i) ≤
          ∑ i : Fin (φ.toPCRPolys ℤ).length,
            q * (π_ns.multipliers (i.cast hlen.symm)).support.card :=
        Finset.sum_le_sum fun i _ => h1 i
      rw [← Finset.mul_sum] at h2
      have heq : (∑ i : Fin (φ.toPCRPolys ℤ).length,
          (π_ns.multipliers (i.cast hlen.symm)).support.card) =
          ∑ j : Fin (φ.toPCRPolys (ZMod q)).length, (π_ns.multipliers j).support.card :=
        Fintype.sum_equiv (finCongr hlen.symm) _ _ fun _ => rfl
      rw [heq] at h2
      exact h2.trans (Nat.mul_le_mul_left q hS₁)
    have hD_norm : unaryNorm D ≤ 3 * q * S₁ + c₀ := by
      refine (unaryNorm_sub_le _ _).trans ?_
      rw [unaryNorm_C, Int.natAbs_natCast]
      have hsum_le : unaryNorm (∑ i : Fin (φ.toPCRPolys ℤ).length,
          P' i * (φ.toPCRPolys ℤ)[i]) ≤ 3 * q * S₁ := by
        refine (unaryNorm_sum_le _ _).trans ?_
        have hterm : ∀ i : Fin (φ.toPCRPolys ℤ).length,
            unaryNorm (P' i * (φ.toPCRPolys ℤ)[i]) ≤ 3 * unaryNorm (P' i) := fun i => by
          have h3 := unaryNorm_mem_toPCRPolys_le φ (List.getElem_mem i.isLt)
          exact (unaryNorm_mul_le _ _).trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ h3)
        exact (Finset.sum_le_sum fun i _ => hterm i).trans
          (by rw [← Finset.mul_sum]; exact (Nat.mul_le_mul_left 3 hP'_sum).trans_eq (by ring))
      omega
    have hR_norm : unaryNorm R ≤ 3 * S₁ + 1 := by
      have hqR := mul_unaryNorm_divByQ_eq D hD_mod
      change q * unaryNorm R = unaryNorm D at hqR
      have hle : q * unaryNorm R < q * (3 * S₁ + 2) := by
        have hmul : q * (3 * S₁ + 2) = 3 * q * S₁ + 2 * q := by ring
        omega
      exact Nat.le_of_lt_succ ((Nat.mul_lt_mul_left (by omega : 0 < q)).mp hle)
    have hRp_norm : unaryNorm Rp ≤ 3 * S₁ + 1 := (unaryNorm_posPart_le R).trans hR_norm
    have hRn_norm : unaryNorm Rn ≤ 3 * S₁ + 1 := (unaryNorm_negPart_le R).trans hR_norm
    have hP''_sum : ∑ i : Fin (φ.toPCRPolys ℤ).length, unaryNorm (P'' i) ≤
        q * S₁ + q * unaryNorm Rn * (∑ i : Fin (φ.toPCRPolys ℤ).length,
          unaryNorm (π_usa.multipliers i)) := by
      have h1 : ∀ i : Fin (φ.toPCRPolys ℤ).length,
          unaryNorm (P'' i) ≤ unaryNorm (P' i) +
            q * unaryNorm Rn * unaryNorm (π_usa.multipliers i) := fun i => by
        refine (unaryNorm_add_le _ _).trans (Nat.add_le_add_left ?_ _)
        rw [unaryNorm_zsmul, Int.natAbs_natCast, mul_assoc]
        exact Nat.mul_le_mul_left q (unaryNorm_mul_le Rn (π_usa.multipliers i))
      calc ∑ i : Fin (φ.toPCRPolys ℤ).length, unaryNorm (P'' i)
          ≤ ∑ i, (unaryNorm (P' i) + q * unaryNorm Rn * unaryNorm (π_usa.multipliers i)) :=
            Finset.sum_le_sum fun i _ => h1 i
        _ = (∑ i, unaryNorm (P' i)) +
              q * unaryNorm Rn * ∑ i, unaryNorm (π_usa.multipliers i) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ q * S₁ + q * unaryNorm Rn * ∑ i, unaryNorm (π_usa.multipliers i) :=
            Nat.add_le_add_right hP'_sum _
    have hJ'_norm : unaryNorm J' ≤
        unaryNorm Rp + unaryNorm Rn * (π_usa.c + unaryNorm π_usa.junta) := by
      refine (unaryNorm_add_le _ _).trans (Nat.add_le_add_left ?_ _)
      refine (unaryNorm_mul_le _ _).trans (Nat.mul_le_mul_left _ ?_)
      refine (unaryNorm_add_le _ _).trans ?_
      rw [unaryNorm_C, Int.natAbs_natCast]
      omega
    have hmain : (∑ i : Fin (φ.toPCRPolys ℤ).length, unaryNorm (P'' i)) + c₀ + q * unaryNorm J' ≤
        q * S₁ + c₀ + q * unaryNorm Rp + q * unaryNorm Rn * S₂ := by
      have hmul : q * unaryNorm J' ≤ q * unaryNorm Rp +
          q * unaryNorm Rn * (π_usa.c + unaryNorm π_usa.junta) := by
        calc q * unaryNorm J' ≤ q * (unaryNorm Rp +
              unaryNorm Rn * (π_usa.c + unaryNorm π_usa.junta)) := Nat.mul_le_mul_left q hJ'_norm
          _ = q * unaryNorm Rp + q * unaryNorm Rn * (π_usa.c + unaryNorm π_usa.junta) := by ring
      have hfactor : q * unaryNorm Rn * (∑ i, unaryNorm (π_usa.multipliers i)) +
            q * unaryNorm Rn * (π_usa.c + unaryNorm π_usa.junta) ≤
            q * unaryNorm Rn * S₂ := by
        have := Nat.mul_le_mul_left (q * unaryNorm Rn) hS₂
        linarith
      omega
    have hprod_bound : q * S₁ + c₀ + q * unaryNorm Rp + q * unaryNorm Rn * S₂ ≤
        8 * q * (S₁ + 1) * (S₂ + 1) := by
      have h1 : q * S₁ + c₀ ≤ q * (S₁ + 1) := by nlinarith
      have h2 : q * unaryNorm Rp ≤ 3 * q * (S₁ + 1) := by
        calc q * unaryNorm Rp ≤ q * (3 * S₁ + 1) := Nat.mul_le_mul_left q hRp_norm
          _ ≤ q * (3 * (S₁ + 1)) := Nat.mul_le_mul_left q (by omega)
          _ = 3 * q * (S₁ + 1) := by ring
      have h3 : q * unaryNorm Rn * S₂ ≤ 4 * q * (S₁ + 1) * (S₂ + 1) := by
        calc q * unaryNorm Rn * S₂ ≤ q * (3 * S₁ + 1) * S₂ :=
              Nat.mul_le_mul_right S₂ (Nat.mul_le_mul_left q hRn_norm)
          _ ≤ q * (4 * (S₁ + 1)) * (S₂ + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left q (by omega)) (by omega)
          _ = 4 * q * (S₁ + 1) * (S₂ + 1) := by ring
      have h4 : 4 * q * (S₁ + 1) ≤ 4 * q * (S₁ + 1) * (S₂ + 1) := by
        calc 4 * q * (S₁ + 1) = 4 * q * (S₁ + 1) * 1 := by ring
          _ ≤ 4 * q * (S₁ + 1) * (S₂ + 1) := Nat.mul_le_mul_left _ (by omega)
      linarith
    exact hmain.trans hprod_bound
  · intro π_sa
    let P_ns : Fin (φ.toPCRPolys (ZMod q)).length → MvPolynomial (Literal V) (ZMod q) :=
      fun j => MvPolynomial.map (Int.castRingHom (ZMod q)) (π_sa.multipliers (j.cast hlen))
    have hc_ne : ((π_sa.c : ℕ) : ZMod q) ≠ 0 := by
      intro hc0
      have hdvd : q ∣ π_sa.c := (ZMod.natCast_eq_zero_iff π_sa.c q).mp hc0
      have hle : q ≤ π_sa.c := Nat.le_of_dvd (by have := π_sa.hc_pos; omega) hdvd
      have := π_sa.hc_lt; omega
    have hns_id : ∑ j : Fin (φ.toPCRPolys (ZMod q)).length,
        P_ns j * (φ.toPCRPolys (ZMod q))[j] = C ((π_sa.c : ℕ) : ZMod q) := by
      have h0 : ∑ i : Fin (φ.toPCRPolys ℤ).length,
          π_sa.multipliers i * (φ.toPCRPolys ℤ)[i] =
          C (π_sa.c : ℤ) + C (q : ℤ) * π_sa.juntaDiv := by
        rw [π_sa.identity, MvPolynomial.C_mul']
      have h := congrArg (MvPolynomial.map (Int.castRingHom (ZMod q))) h0
      have hC1 : MvPolynomial.map (Int.castRingHom (ZMod q))
          (C (π_sa.c : ℤ) : MvPolynomial (Literal V) ℤ) = C ((π_sa.c : ℕ) : ZMod q) := by
        rw [MvPolynomial.map_C]; simp
      have hCq : MvPolynomial.map (Int.castRingHom (ZMod q))
          (C (q : ℤ) : MvPolynomial (Literal V) ℤ) = 0 := by
        rw [MvPolynomial.map_C]; simp
      simp only [map_sum, map_mul, map_add, hC1, hCq, zero_mul, add_zero] at h
      rw [← h]
      refine (Fintype.sum_equiv (finCongr hlen.symm) _ _ fun i => ?_).symm
      have hcast : (i.cast hlen.symm).cast hlen = i := Fin.ext rfl
      simp only [P_ns, finCongr_apply, hcast, hmap_idx]
    let π_ns : NSModQRefutation q φ :=
      { multipliers := P_ns
        c := (π_sa.c : ZMod q)
        hc_ne := hc_ne
        identity := hns_id }
    refine ⟨π_ns, π_sa.toUSARefutation, ?_, π_sa.size_toUSARefutation⟩
    rw [NSModQRefutation.size_eq, SAQRefutation.size_eq]
    have hcard_le : ∀ p : MvPolynomial (Literal V) ℤ,
        (MvPolynomial.map (Int.castRingHom (ZMod q)) p).support.card ≤ unaryNorm p := fun p => by
      classical
      have hsub : (MvPolynomial.map (Int.castRingHom (ZMod q)) p).support ⊆ p.support :=
        MvPolynomial.support_map_subset _ _
      have h1 : (MvPolynomial.map (Int.castRingHom (ZMod q)) p).support.card ≤ p.support.card :=
        Finset.card_le_card hsub
      have h2 : p.support.card ≤ unaryNorm p := by
        rw [unaryNorm, Finset.card_eq_sum_ones]
        refine Finset.sum_le_sum fun m hm => ?_
        have hne : p.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
        exact Int.natAbs_pos.mpr hne
      exact h1.trans h2
    have hsum : ∑ j : Fin (φ.toPCRPolys (ZMod q)).length, (P_ns j).support.card ≤
        ∑ i : Fin (φ.toPCRPolys ℤ).length, unaryNorm (π_sa.multipliers i) := by
      have heq : (∑ j : Fin (φ.toPCRPolys (ZMod q)).length, (P_ns j).support.card) =
          ∑ i : Fin (φ.toPCRPolys ℤ).length,
            (MvPolynomial.map (Int.castRingHom (ZMod q)) (π_sa.multipliers i)).support.card :=
        (Fintype.sum_equiv (finCongr hlen.symm) _ _ fun i => by
          simp [P_ns, finCongr_apply]).symm
      rw [heq]
      exact Finset.sum_le_sum fun i _ => hcard_le (π_sa.multipliers i)
    dsimp only [π_ns]
    omega

end MainTheorem

end CslibFrontier.Logics.Propositional.Algebraic.SheraliAdams
