module

public import CslibFrontier.Foundations.Geometry.Polyhedra.Polytope
public import CslibFrontier.Logics.Propositional.CuttingPlanes
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stabbing Planes, Facelike SP, Pathlike SP, and Real Semantics of Cutting Planes

This module defines real-valued polyhedral semantics for integer linear inequalities,
Chvátal–Gomory cuts, general polytope Cutting Planes derivations, and the Stabbing Planes (SP),
Pathlike SP, and Facelike SP proof systems, together with soundness, Euclidean diameter bounds,
and exact equivalence with propositional Cutting Planes over the unit cube.

## Main definitions

* `evalReal`, `HoldsReal`, `polytopeOf`, `boxIneqs`, `maxCoeff`, `intNeg`: real evaluation,
  polytope semantics, maximum coefficient magnitude, and integer negation of linear inequalities.
* `euclidDist`, `euclidDiam`: Euclidean distance and diameter on `V → ℝ`.
* `IsCGCut`, `DerivesCG`, `PolyCPProof`, `PolyCPDerivable`, `PolyCPRefutable`: Chvátal–Gomory
  cuts and polytope Cutting Planes derivations.
* `SPTree`, `SPTree.IsRefutation`, `SPTree.IsPathlike`, `SPTree.IsFacelike`: binary Stabbing
  Planes refutation trees and their pathlike and facelike fragments.

## Main results

* `isPolytope_cnf`: the linear relaxation of any CNF over a finite variable set is a compact
  polytope.
* `abs_evalReal_sub_le`: Cauchy–Schwarz bound on linear forms in terms of `maxCoeff` and
  Euclidean distance.
* `polyCPRefutable_union_box_iff`: exact equivalence between polytope Cutting Planes over the
  unit cube and propositional Cutting Planes refutability.
* `SPTree.IsRefutation.no_int_point`: soundness of Stabbing Planes refutations.
* `SPTree.IsPathlike.toIsFacelike`: every Pathlike SP refutation is Facelike.
-/

public section

namespace CslibFrontier.Logics.Propositional.StabbingPlanes

open Finset Cslib.Logic.PL Cslib.Polyhedra

/-! ### Real-valued Semantics of Integer Linear Inequalities -/

section RealSemantics

variable {V : Type*}

/-- Evaluate the linear form `∑ᵥ aᵥ xᵥ` of an integer linear inequality `I` at `x : V → ℝ`. -/
noncomputable def evalReal (I : Ineq V) (x : V → ℝ) : ℝ :=
  I.coeff.sum fun v a => (a : ℝ) * x v

/-- Real satisfaction of an integer linear inequality: `∑ᵥ aᵥ xᵥ ≥ b`. -/
@[expose] def HoldsReal (x : V → ℝ) (I : Ineq V) : Prop :=
  (I.bound : ℝ) ≤ evalReal I x

/-- The real solution set (polyhedron/polytope) of a set of integer linear inequalities `Γ`. -/
@[expose] def polytopeOf (Γ : Set (Ineq V)) : Set (V → ℝ) :=
  {x | ∀ I ∈ Γ, HoldsReal x I}

/-- The real vector `{0, 1}^V` corresponding to a Boolean assignment `σ : V → Bool`. -/
def boolToReal (σ : V → Bool) (v : V) : ℝ :=
  if σ v then 1 else 0

/-- The `[0, 1]` box inequalities `xᵥ ≥ 0` and `-xᵥ ≥ -1` over `V`. -/
@[expose] def boxIneqs (V : Type*) : Set (Ineq V) :=
  {I | (∃ v : V, I = Ineq.nonneg v) ∨ (∃ v : V, I = Ineq.leOne v)}

/-- Finite version of `boxIneqs` when `V` is finite. -/
noncomputable def boxIneqsFinset (V : Type*) [Fintype V] : Finset (Ineq V) :=
  by
    classical
    exact univ.image Ineq.nonneg ∪ univ.image Ineq.leOne

@[simp] theorem evalReal_zero (x : V → ℝ) : evalReal (0 : Ineq V) x = 0 := by
  simp [evalReal]

theorem evalReal_of_coeff_eq {I J : Ineq V} (h : I.coeff = J.coeff) (x : V → ℝ) :
    evalReal I x = evalReal J x := by
  simp only [evalReal, h]

@[simp] theorem evalReal_contra (x : V → ℝ) : evalReal (Ineq.contra : Ineq V) x = 0 := by
  simp [evalReal, Ineq.contra]

theorem evalReal_div_scale (I : Ineq V) {c : ℕ} (hdvd : ∀ v, (c : ℤ) ∣ I.coeff v) (x : V → ℝ) :
    evalReal I x = (c : ℝ) * evalReal (I.div c) x := by
  simp only [evalReal, Ineq.div, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_subset Finsupp.support_mapRange]
  · refine Finset.sum_congr rfl fun v _ => ?_
    have hdv : (c : ℤ) * (I.coeff v / (c : ℤ)) = I.coeff v := Int.mul_ediv_cancel' (hdvd v)
    have hdvR : (c : ℝ) * ((I.coeff v / (c : ℤ) : ℤ) : ℝ) = (I.coeff v : ℝ) := by
      exact_mod_cast hdv
    simp only [Finsupp.mapRange_apply]
    rw [← mul_assoc, hdvR]
  · intro v _ hv'
    simp only [Finsupp.mem_support_iff, Finsupp.mapRange_apply, ne_eq, not_not] at hv'
    have hdv : (c : ℤ) * (I.coeff v / (c : ℤ)) = I.coeff v := Int.mul_ediv_cancel' (hdvd v)
    rw [hv', mul_zero] at hdv
    simp [← hdv]

@[simp] theorem evalReal_add (I J : Ineq V) (x : V → ℝ) :
    evalReal (I + J) x = evalReal I x + evalReal J x := by
  classical
  simp only [evalReal, Ineq.coeff_add]
  rw [Finsupp.sum_add_index']
  · intro _; simp
  · intro _ _ _; push_cast; ring

@[simp] theorem evalReal_neg (I : Ineq V) (x : V → ℝ) :
    evalReal (-I) x = -evalReal I x := by
  classical
  have h := evalReal_add I (-I) x
  rw [add_neg_cancel, evalReal_zero] at h
  linarith

@[simp] theorem evalReal_sub (I J : Ineq V) (x : V → ℝ) :
    evalReal (I - J) x = evalReal I x - evalReal J x := by
  rw [sub_eq_add_neg, evalReal_add, evalReal_neg, sub_eq_add_neg]

@[simp] theorem evalReal_nsmul (c : ℕ) (I : Ineq V) (x : V → ℝ) :
    evalReal (c • I) x = (c : ℝ) * evalReal I x := by
  induction c with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, evalReal_add, ih]
    push_cast
    ring

@[simp] theorem evalReal_zsmul (c : ℤ) (I : Ineq V) (x : V → ℝ) :
    evalReal (c • I) x = (c : ℝ) * evalReal I x := by
  cases c with
  | ofNat n =>
    change evalReal (n • I) x = (n : ℝ) * evalReal I x
    exact evalReal_nsmul n I x
  | negSucc n =>
    have h : (Int.negSucc n) • I = -((n + 1) • I) := by
      rw [Int.negSucc_eq, neg_smul, ← Int.natCast_succ, natCast_zsmul]
    rw [h, evalReal_neg, evalReal_nsmul]
    push_cast
    ring

@[simp] theorem evalReal_sum {ι : Type*} (s : Finset ι) (f : ι → Ineq V) (x : V → ℝ) :
    evalReal (∑ i ∈ s, f i) x = ∑ i ∈ s, evalReal (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, evalReal_add, ih]

theorem evalReal_fintype [Fintype V] (I : Ineq V) (x : V → ℝ) :
    evalReal I x = ∑ v : V, (I.coeff v : ℝ) * x v := by
  unfold evalReal
  rw [Finsupp.sum_fintype]
  intro _; simp

theorem evalReal_linear_add (I : Ineq V) (x y : V → ℝ) :
    evalReal I (x + y) = evalReal I x + evalReal I y := by
  simp only [evalReal, Finsupp.sum, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem evalReal_linear_smul (I : Ineq V) (r : ℝ) (x : V → ℝ) :
    evalReal I (r • x) = r * evalReal I x := by
  simp only [evalReal, Finsupp.sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

theorem evalReal_linear_sub (I : Ineq V) (x y : V → ℝ) :
    evalReal I (x - y) = evalReal I x - evalReal I y := by
  have h1 : x - y = x + (-1 : ℝ) • y := by ext v; simp [sub_eq_add_neg]
  rw [h1, evalReal_linear_add, evalReal_linear_smul]
  ring

theorem evalReal_nonneg (v : V) (x : V → ℝ) :
    evalReal (Ineq.nonneg v) x = x v := by
  simp [evalReal, Ineq.nonneg]

theorem evalReal_leOne (v : V) (x : V → ℝ) :
    evalReal (Ineq.leOne v) x = -x v := by
  rw [evalReal, Ineq.coeff_leOne, Finsupp.sum_single_index (by simp)]
  simp

theorem holdsReal_nonneg_iff (v : V) (x : V → ℝ) :
    HoldsReal x (Ineq.nonneg v) ↔ 0 ≤ x v := by
  rw [HoldsReal, evalReal_nonneg, Ineq.bound_nonneg, Int.cast_zero]

theorem holdsReal_leOne_iff (v : V) (x : V → ℝ) :
    HoldsReal x (Ineq.leOne v) ↔ x v ≤ 1 := by
  rw [HoldsReal, evalReal_leOne, Ineq.bound_leOne, Int.cast_neg, Int.cast_one]
  constructor <;> intro h <;> linarith

theorem mem_polytopeOf_boxIneqs_iff (x : V → ℝ) :
    x ∈ polytopeOf (boxIneqs V) ↔ ∀ v : V, 0 ≤ x v ∧ x v ≤ 1 := by
  simp only [polytopeOf, Set.mem_ofPred_eq, boxIneqs]
  constructor
  · intro h v
    exact ⟨(holdsReal_nonneg_iff v x).1 (h _ (Or.inl ⟨v, rfl⟩)),
      (holdsReal_leOne_iff v x).1 (h _ (Or.inr ⟨v, rfl⟩))⟩
  · rintro h I (⟨v, rfl⟩ | ⟨v, rfl⟩)
    · exact (holdsReal_nonneg_iff v x).2 (h v).1
    · exact (holdsReal_leOne_iff v x).2 (h v).2

theorem mem_boxIneqsFinset_iff [Fintype V] (I : Ineq V) :
    I ∈ boxIneqsFinset V ↔ I ∈ boxIneqs V := by
  classical
  simp [boxIneqsFinset, boxIneqs, eq_comm]

theorem evalReal_boolToReal (I : Ineq V) (σ : V → Bool) :
    evalReal I (boolToReal σ) = (I.lhs σ : ℝ) := by
  rw [evalReal, Ineq.lhs_eq_finsuppSum, Finsupp.sum, Finsupp.sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Int.cast_mul, boolToReal]
  cases σ v <;> simp

/-- Real satisfaction at a `{0, 1}` vector coincides with `Cslib.Logic.PL.Ineq.Holds`. -/
theorem holdsReal_boolToReal_iff (I : Ineq V) (σ : V → Bool) :
    HoldsReal (boolToReal σ) I ↔ I.Holds σ := by
  simp only [HoldsReal, evalReal_boolToReal, Ineq.Holds, Int.cast_le]

theorem boolToReal_mem_boxIneqs (σ : V → Bool) :
    boolToReal σ ∈ polytopeOf (boxIneqs V) := by
  rw [mem_polytopeOf_boxIneqs_iff]
  intro v
  unfold boolToReal
  split_ifs <;> norm_num

theorem convex_polytopeOf (Γ : Set (Ineq V)) : Convex ℝ (polytopeOf Γ) := by
  intro x hx y hy a b ha hb hab I hI
  have hxI : (I.bound : ℝ) ≤ evalReal I x := hx I hI
  have hyI : (I.bound : ℝ) ≤ evalReal I y := hy I hI
  simp only [HoldsReal, evalReal_linear_add, evalReal_linear_smul]
  have h1 := mul_le_mul_of_nonneg_left hxI ha
  have h2 := mul_le_mul_of_nonneg_left hyI hb
  have h3 : (a + b) * (I.bound : ℝ) = (I.bound : ℝ) := by rw [hab, one_mul]
  linarith

theorem polytopeOf_mono {Γ Δ : Set (Ineq V)} (h : Γ ⊆ Δ) :
    polytopeOf Δ ⊆ polytopeOf Γ :=
  fun _ hx I hI => hx I (h hI)

theorem polytopeOf_insert (I : Ineq V) (Γ : Set (Ineq V)) :
    polytopeOf (insert I Γ) = polytopeOf Γ ∩ {x | HoldsReal x I} := by
  ext x
  simp [polytopeOf, and_comm]

theorem polytopeOf_union (Γ Δ : Set (Ineq V)) :
    polytopeOf (Γ ∪ Δ) = polytopeOf Γ ∩ polytopeOf Δ := by
  ext x
  simp [polytopeOf, or_imp, forall_and]

theorem continuous_evalReal [Finite V] (I : Ineq V) : Continuous (evalReal I) := by
  have : Fintype V := Fintype.ofFinite V
  have h : evalReal I = fun x => ∑ v : V, (I.coeff v : ℝ) * x v := funext (evalReal_fintype I)
  rw [h]
  fun_prop

theorem evalReal_as_affineMap (I : Ineq V) :
    ∃ ℓ : (V → ℝ) →ᵃ[ℝ] ℝ, ∀ x, ℓ x = (I.bound : ℝ) - evalReal I x := by
  let L : (V → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => -evalReal I x
      map_add' := fun x y => by rw [evalReal_linear_add]; ring
      map_smul' := fun r x => by simp [evalReal_linear_smul] }
  refine ⟨L.toAffineMap + AffineMap.const ℝ (V → ℝ) (I.bound : ℝ), fun x => ?_⟩
  simp [L, sub_eq_add_neg, add_comm]

/-- Any bounded finite system of integer linear inequalities defines a compact polytope. -/
theorem isPolytope_polytopeOf [Fintype V] {Γ : Set (Ineq V)} (hfin : Γ.Finite)
    (hbdd : Bornology.IsBounded (polytopeOf Γ)) :
    IsPolytope (polytopeOf Γ) := by
  rw [IsPolytope, ← isHPolytope_iff_isVPolytope]
  refine ⟨hbdd, ?_⟩
  choose f hf using fun I : Ineq V => evalReal_as_affineMap I
  refine ⟨f '' Γ, hfin.image f, ?_⟩
  ext x
  simp only [polytopeOf, HoldsReal, Set.mem_ofPred_eq, Set.mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro hx I hI
    rw [hf I x]
    linarith [hx I hI]
  · intro hx I hI
    have := hx I hI
    rw [hf I x] at this
    linarith

/-- For any CNF formula over a finite variable type, `polytopeOf (φ.toIneqs ∪ boxIneqs V)` is a
compact polytope contained in `[0, 1]^V`. -/
theorem isPolytope_cnf [Fintype V] [DecidableEq V] (φ : CNF V) :
    IsPolytope (polytopeOf (φ.toIneqs ∪ boxIneqs V)) := by
  have hfin : (φ.toIneqs ∪ boxIneqs V).Finite := by
    refine Set.Finite.union ?_ ?_
    · have hsub : φ.toIneqs ⊆ Clause.toIneq '' {c | c ∈ φ} := by
        rintro _ ⟨c, hc, rfl⟩
        exact ⟨c, hc, rfl⟩
      exact (List.finite_toSet φ).image Clause.toIneq |>.subset hsub
    · have heq : boxIneqs V = (boxIneqsFinset V : Set (Ineq V)) := by
        ext I; simp [mem_boxIneqsFinset_iff]
      rw [heq]
      exact Finset.finite_toSet _
  have hbdd : Bornology.IsBounded (polytopeOf (φ.toIneqs ∪ boxIneqs V)) := by
    refine (Metric.isBounded_closedBall (x := (0 : V → ℝ)) (r := 1)).subset fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro v
    have hv := (mem_polytopeOf_boxIneqs_iff x).1 (polytopeOf_mono Set.subset_union_right hx) v
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  exact isPolytope_polytopeOf hfin hbdd

/-- The maximum absolute value of a coefficient in `I`. -/
def maxCoeff (I : Ineq V) : ℕ :=
  I.coeff.support.sup fun v => (I.coeff v).natAbs

theorem natAbs_coeff_le_maxCoeff (I : Ineq V) (v : V) :
    (I.coeff v).natAbs ≤ maxCoeff I := by
  by_cases hv : v ∈ I.coeff.support
  · exact Finset.le_sup (f := fun u => (I.coeff u).natAbs) hv
  · simp [Finsupp.notMem_support_iff.1 hv]

theorem maxCoeff_le_iff (I : Ineq V) (c : ℕ) :
    maxCoeff I ≤ c ↔ ∀ v : V, (I.coeff v).natAbs ≤ c := by
  constructor
  · intro h v; exact (natAbs_coeff_le_maxCoeff I v).trans h
  · intro h; exact Finset.sup_le fun v _ => h v

theorem abs_coeff_le_maxCoeff (I : Ineq V) (v : V) :
    |(I.coeff v : ℝ)| ≤ (maxCoeff I : ℝ) := by
  have h : (I.coeff v).natAbs ≤ maxCoeff I := natAbs_coeff_le_maxCoeff I v
  have h1 : |(I.coeff v : ℝ)| = ((I.coeff v).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    simp
  rw [h1]
  exact_mod_cast h

/-- The integer negation `a·x ≤ b - 1` of `I = (a·x ≥ b)`, written as `-a·x ≥ 1 - b`. -/
@[expose] noncomputable def intNeg (I : Ineq V) : Ineq V :=
  ⟨-I.coeff, 1 - I.bound⟩

@[simp] theorem intNeg_intNeg (I : Ineq V) : intNeg (intNeg I) = I := by
  ext v <;> simp [intNeg]

@[simp] theorem evalReal_intNeg (I : Ineq V) (x : V → ℝ) :
    evalReal (intNeg I) x = -evalReal I x := by
  have h : evalReal (intNeg I) x = evalReal (-I) x := rfl
  rw [h, evalReal_neg]

theorem holdsReal_intNeg_iff (x : V → ℝ) (I : Ineq V) :
    HoldsReal x (intNeg I) ↔ evalReal I x ≤ (I.bound : ℝ) - 1 := by
  rw [HoldsReal, evalReal_intNeg]
  simp only [intNeg, Int.cast_sub, Int.cast_one]
  constructor <;> intro h <;> linarith

@[simp] theorem maxCoeff_intNeg (I : Ineq V) : maxCoeff (intNeg I) = maxCoeff I := by
  simp only [maxCoeff, intNeg, Finsupp.support_neg, Finsupp.neg_apply, Int.natAbs_neg]

theorem holdsReal_or_holdsReal_intNeg_of_int {x : V → ℝ}
    (hx : ∀ v, ∃ z : ℤ, x v = z) (I : Ineq V) :
    HoldsReal x I ∨ HoldsReal x (intNeg I) := by
  choose z hz using hx
  have heval : evalReal I x = ((I.coeff.sum fun v a => a * z v : ℤ) : ℝ) := by
    simp only [evalReal, Finsupp.sum, Int.cast_sum, Int.cast_mul, hz]
  rw [HoldsReal, holdsReal_intNeg_iff, heval]
  set m : ℤ := I.coeff.sum fun v a => a * z v
  rcases le_or_gt I.bound m with h | h
  · left; exact_mod_cast h
  · right
    have hm : m ≤ I.bound - 1 := by omega
    have hm' : (m : ℝ) ≤ ((I.bound - 1 : ℤ) : ℝ) := by exact_mod_cast hm
    simpa using hm'

/-! ### Euclidean Distance and Diameter -/

/-- Euclidean distance on `V → ℝ`. -/
@[expose] noncomputable def euclidDist [Fintype V] (x y : V → ℝ) : ℝ :=
  Real.sqrt (∑ v : V, (x v - y v) ^ 2)

/-- Euclidean diameter `d(P) = sup { ‖x - y‖₂ | x, y ∈ P }`. -/
noncomputable def euclidDiam [Fintype V] (P : Set (V → ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ P, ∃ y ∈ P, r = euclidDist x y}

theorem euclidDist_nonneg [Fintype V] (x y : V → ℝ) : 0 ≤ euclidDist x y :=
  Real.sqrt_nonneg _

theorem euclidDist_self [Fintype V] (x : V → ℝ) : euclidDist x x = 0 := by
  simp [euclidDist]

theorem euclidDist_symm [Fintype V] (x y : V → ℝ) : euclidDist x y = euclidDist y x := by
  unfold euclidDist
  congr 1
  refine Finset.sum_congr rfl fun v _ => by ring

theorem euclidDiam_nonneg [Fintype V] (P : Set (V → ℝ)) : 0 ≤ euclidDiam P := by
  unfold euclidDiam
  rcases P.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · by_cases hbdd : BddAbove {r : ℝ | ∃ x ∈ P, ∃ y ∈ P, r = euclidDist x y}
    · exact le_trans (euclidDist_nonneg x x) (le_csSup hbdd ⟨x, hx, x, hx, rfl⟩)
    · rw [Real.sSup_of_not_bddAbove hbdd]

theorem bddAbove_euclidDist_of_isBounded [Fintype V] {P : Set (V → ℝ)}
    (hP : Bornology.IsBounded P) :
    BddAbove {r : ℝ | ∃ x ∈ P, ∃ y ∈ P, r = euclidDist x y} := by
  obtain ⟨C, hC⟩ := hP.subset_closedBall (0 : V → ℝ)
  refine ⟨Real.sqrt ((Fintype.card V : ℝ) * (2 * max C 0) ^ 2), ?_⟩
  rintro r ⟨x, hx, y, hy, rfl⟩
  refine Real.sqrt_le_sqrt ?_
  have hM : 0 ≤ max C 0 := le_max_right _ _
  have hterm : ∀ v : V, (x v - y v) ^ 2 ≤ (2 * max C 0) ^ 2 := by
    intro v
    have hx' : |x v| ≤ max C 0 := by
      have := hC hx
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact (norm_le_pi_norm x v).trans (this.trans (le_max_left _ _))
    have hy' : |y v| ≤ max C 0 := by
      have := hC hy
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact (norm_le_pi_norm y v).trans (this.trans (le_max_left _ _))
    have hdiff : |x v - y v| ≤ 2 * max C 0 := by
      calc |x v - y v| ≤ |x v| + |y v| := abs_sub _ _
        _ ≤ max C 0 + max C 0 := add_le_add hx' hy'
        _ = 2 * max C 0 := by ring
    nlinarith [sq_abs (x v - y v), abs_nonneg (x v - y v)]
  calc ∑ v : V, (x v - y v) ^ 2
      ≤ ∑ _v : V, (2 * max C 0) ^ 2 := Finset.sum_le_sum fun v _ => hterm v
    _ = (Fintype.card V : ℝ) * (2 * max C 0) ^ 2 := by simp

theorem euclidDist_le_euclidDiam [Fintype V] {P : Set (V → ℝ)}
    (hP : Bornology.IsBounded P) {x y : V → ℝ} (hx : x ∈ P) (hy : y ∈ P) :
    euclidDist x y ≤ euclidDiam P :=
  le_csSup (bddAbove_euclidDist_of_isBounded hP) ⟨x, hx, y, hy, rfl⟩

theorem euclidDiam_le_of_forall [Fintype V] {P : Set (V → ℝ)} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ x ∈ P, ∀ y ∈ P, euclidDist x y ≤ d) : euclidDiam P ≤ d := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp only [euclidDiam, Set.mem_empty_iff_false, false_and, exists_false, Set.ofPred_false,
      Real.sSup_empty]
    exact hd
  · refine csSup_le ⟨euclidDist x₀ x₀, x₀, hx₀, x₀, hx₀, rfl⟩ ?_
    rintro r ⟨x, hx, y, hy, rfl⟩
    exact h x hx y hy

theorem euclidDiam_mono [Fintype V] {P Q : Set (V → ℝ)} (hPQ : P ⊆ Q)
    (hQ : Bornology.IsBounded Q) : euclidDiam P ≤ euclidDiam Q := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp only [euclidDiam, Set.mem_empty_iff_false, false_and, exists_false, Set.ofPred_false,
      Real.sSup_empty]
    exact euclidDiam_nonneg Q
  · refine csSup_le ⟨euclidDist x x, x, hx, x, hx, rfl⟩ ?_
    rintro r ⟨a, ha, b, hb, rfl⟩
    exact euclidDist_le_euclidDiam hQ (hPQ ha) (hPQ hb)

theorem euclidDiam_unitCube_le [Fintype V] {P : Set (V → ℝ)}
    (hP : P ⊆ polytopeOf (boxIneqs V)) :
    euclidDiam P ≤ Real.sqrt (Fintype.card V) := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp only [euclidDiam, Set.mem_empty_iff_false, false_and, exists_false, Set.ofPred_false,
      Real.sSup_empty]
    exact Real.sqrt_nonneg _
  · refine csSup_le ⟨euclidDist x₀ x₀, x₀, hx₀, x₀, hx₀, rfl⟩ ?_
    rintro r ⟨x, hx, y, hy, rfl⟩
    refine Real.sqrt_le_sqrt ?_
    calc ∑ v : V, (x v - y v) ^ 2
        ≤ ∑ _v : V, (1 : ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          have hxv := (mem_polytopeOf_boxIneqs_iff x).1 (hP hx) v
          have hyv := (mem_polytopeOf_boxIneqs_iff y).1 (hP hy) v
          nlinarith
      _ = (Fintype.card V : ℝ) := by simp

/-- Cauchy–Schwarz bound: `|a·x - a·y| ≤ maxCoeff I * √|V| * euclidDist x y`. -/
theorem abs_evalReal_sub_le [Fintype V] (I : Ineq V) (x y : V → ℝ) :
    |evalReal I x - evalReal I y| ≤
      (maxCoeff I : ℝ) * Real.sqrt (Fintype.card V) * euclidDist x y := by
  rw [← evalReal_linear_sub, evalReal_fintype]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (univ : Finset V))
    (f := fun v => (I.coeff v : ℝ)) (g := fun v => x v - y v)
  have ha : ∑ v : V, ((I.coeff v : ℝ)) ^ 2 ≤
      (Fintype.card V : ℝ) * ((maxCoeff I : ℝ)) ^ 2 := by
    calc ∑ v : V, ((I.coeff v : ℝ)) ^ 2
        ≤ ∑ _v : V, ((maxCoeff I : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun v _ => ?_
          have hv := abs_coeff_le_maxCoeff I v
          nlinarith [sq_abs (I.coeff v : ℝ), abs_nonneg (I.coeff v : ℝ)]
      _ = (Fintype.card V : ℝ) * ((maxCoeff I : ℝ)) ^ 2 := by simp
  have hsq : (∑ v : V, (I.coeff v : ℝ) * (x v - y v)) ^ 2 ≤
      ((maxCoeff I : ℝ) * Real.sqrt (Fintype.card V) * euclidDist x y) ^ 2 := by
    have hnonneg_g : 0 ≤ ∑ v : V, (x v - y v) ^ 2 :=
      Finset.sum_nonneg fun v _ => sq_nonneg _
    have hrhs : ((maxCoeff I : ℝ) * Real.sqrt (Fintype.card V) * euclidDist x y) ^ 2 =
        (Fintype.card V : ℝ) * ((maxCoeff I : ℝ)) ^ 2 * (∑ v : V, (x v - y v) ^ 2) := by
      unfold euclidDist
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hnonneg_g]
      ring
    rw [hrhs]
    calc (∑ v : V, (I.coeff v : ℝ) * (x v - y v)) ^ 2
        ≤ (∑ v : V, (I.coeff v : ℝ) ^ 2) * (∑ v : V, (x v - y v) ^ 2) := hcs
      _ ≤ ((Fintype.card V : ℝ) * (maxCoeff I : ℝ) ^ 2) * (∑ v : V, (x v - y v) ^ 2) :=
        mul_le_mul_of_nonneg_right ha hnonneg_g
  have hnonneg : 0 ≤ (maxCoeff I : ℝ) * Real.sqrt (Fintype.card V) * euclidDist x y :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) (euclidDist_nonneg x y)
  have hfinal := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hnonneg] at hfinal

/-! ### Chvátal–Gomory Cuts and General Polytope Cutting Planes -/

/-- (Chvátal–Gomory cut): `I = (a·x ≥ b)` is a CG cut for `P` if there exists a
real `β` such that `a·x ≥ β` is valid on `P` and `b = ⌈β⌉`. -/
@[expose] def IsCGCut (P : Set (V → ℝ)) (I : Ineq V) : Prop :=
  ∃ β : ℝ, (∀ x ∈ P, β ≤ evalReal I x) ∧ I.bound = ⌈β⌉

/-- Single-step CG cut derivation `P ⊢ P'` . -/
@[expose] def DerivesCG (P P' : Set (V → ℝ)) : Prop :=
  ∃ I : Ineq V, IsCGCut P I ∧ P' = P ∩ {x | HoldsReal x I}

/-- General Cutting Planes proof from an inequality set `Γ` , using
addition, positive integer scaling, and rounded division, without implicit `[0, 1]` box axioms. -/
inductive PolyCPProof (Γ : Set (Ineq V)) : List (Ineq V) → Prop
  | nil : PolyCPProof Γ []
  | hyp {ls : List (Ineq V)} {I : Ineq V} (h : PolyCPProof Γ ls) (hI : I ∈ Γ) :
      PolyCPProof Γ (I :: ls)
  | add {ls : List (Ineq V)} {I J : Ineq V} (h : PolyCPProof Γ ls) (hI : I ∈ ls) (hJ : J ∈ ls) :
      PolyCPProof Γ ((I + J) :: ls)
  | smul {ls : List (Ineq V)} {I : Ineq V} (h : PolyCPProof Γ ls) (c : ℕ) (hc : 0 < c)
      (hI : I ∈ ls) : PolyCPProof Γ ((c • I) :: ls)
  | div {ls : List (Ineq V)} {I : Ineq V} (h : PolyCPProof Γ ls) (c : ℕ) (hc : 0 < c)
      (hdvd : ∀ v, (c : ℤ) ∣ I.coeff v) (hI : I ∈ ls) : PolyCPProof Γ (I.div c :: ls)

/-- `I` is derivable in `PolyCPProof` from `Γ` in at most `s` lines. -/
@[expose] def PolyCPDerivable (Γ : Set (Ineq V)) (I : Ineq V) (s : ℕ) : Prop :=
  ∃ ls, PolyCPProof Γ ls ∧ I ∈ ls ∧ ls.length ≤ s

/-- `Γ` is refutable in `PolyCPProof` (deriving `0 ≥ 1`) in at most `s` lines. -/
@[expose] def PolyCPRefutable (Γ : Set (Ineq V)) (s : ℕ) : Prop :=
  PolyCPDerivable Γ Ineq.contra s

/-- Every `PolyCPProof` from `Γ ∪ boxIneqs V` is a `Cslib.Logic.PL.CuttingPlanes.IsProof` from
`Γ`. -/
theorem PolyCPProof.toCuttingPlanes {Γ : Set (Ineq V)} {ls : List (Ineq V)}
    (h : PolyCPProof (Γ ∪ boxIneqs V) ls) : CuttingPlanes.IsProof Γ ls := by
  induction h with
  | nil => exact .nil
  | hyp _ hI ih =>
    rcases hI with hI | (⟨v, rfl⟩ | ⟨v, rfl⟩)
    · exact ih.hyp hI
    · exact ih.nonneg v
    · exact ih.leOne v
  | add _ hI hJ ih => exact ih.add hI hJ
  | smul _ c hc hI ih => exact ih.smul c hc hI
  | div _ c hc hdvd hI ih => exact ih.div c hc hdvd hI

/-- Every `Cslib.Logic.PL.CuttingPlanes.IsProof` from `Γ` is a `PolyCPProof` from
`Γ ∪ boxIneqs V`. -/
theorem cuttingPlanes_to_polyCP {Γ : Set (Ineq V)} {ls : List (Ineq V)}
    (h : CuttingPlanes.IsProof Γ ls) : PolyCPProof (Γ ∪ boxIneqs V) ls := by
  induction h with
  | nil => exact .nil
  | hyp _ hI ih => exact ih.hyp (Or.inl hI)
  | nonneg _ v ih => exact ih.hyp (Or.inr (Or.inl ⟨v, rfl⟩))
  | leOne _ v ih => exact ih.hyp (Or.inr (Or.inr ⟨v, rfl⟩))
  | add _ hI hJ ih => exact ih.add hI hJ
  | smul _ c hc hI ih => exact ih.smul c hc hI
  | div _ c hc hdvd hI ih => exact ih.div c hc hdvd hI

/-- Exact equivalence between `PolyCPRefutable (Γ ∪ boxIneqs V)` and
`CuttingPlanes.RefutableInSize Γ`. -/
theorem polyCPRefutable_union_box_iff (Γ : Set (Ineq V)) (s : ℕ) :
    PolyCPRefutable (Γ ∪ boxIneqs V) s ↔ CuttingPlanes.RefutableInSize Γ s :=
  ⟨fun ⟨ls, h, hmem, hlen⟩ => ⟨ls, h.toCuttingPlanes, hmem, hlen⟩,
   fun ⟨ls, h, hmem, hlen⟩ => ⟨ls, cuttingPlanes_to_polyCP h, hmem, hlen⟩⟩

/-- Every line of a `PolyCPProof` from `Γ` holds at every integer point of `polytopeOf Γ`. -/
theorem PolyCPProof.holdsReal_int {Γ : Set (Ineq V)} {ls : List (Ineq V)}
    (h : PolyCPProof Γ ls) {x : V → ℝ} (hx : x ∈ polytopeOf Γ)
    (hint : ∀ v, ∃ z : ℤ, x v = z) : ∀ I ∈ ls, HoldsReal x I := by
  induction h with
  | nil => intro _ hmem; cases hmem
  | hyp _ hI ih =>
    intro J hJ
    rw [List.mem_cons] at hJ
    rcases hJ with rfl | hJ
    · exact hx J hI
    · exact ih J hJ
  | add _ hI hJ ih =>
    intro K hK
    rw [List.mem_cons] at hK
    rcases hK with rfl | hK
    · have h1 := ih _ hI
      have h2 := ih _ hJ
      unfold HoldsReal at h1 h2 ⊢
      simp only [Ineq.bound_add, Int.cast_add, evalReal_add]
      linarith
    · exact ih K hK
  | smul _ c hc hI ih =>
    intro K hK
    rw [List.mem_cons] at hK
    rcases hK with rfl | hK
    · have h1 := ih _ hI
      unfold HoldsReal at h1 ⊢
      simp only [Ineq.bound_nsmul, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
        evalReal_nsmul]
      exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg c)
    · exact ih K hK
  | @div _ I _ c hc hdvd hI ih =>
    intro K hK
    rw [List.mem_cons] at hK
    rcases hK with rfl | hK
    · have h1 := ih I hI
      choose z hz using hint
      have hval : evalReal (I.div c) x =
          ((I.coeff.sum fun v a => (a / (c : ℤ)) * z v : ℤ) : ℝ) := by
        simp only [evalReal, Ineq.div, Finsupp.sum, Int.cast_sum, Int.cast_mul, hz]
        refine Finset.sum_subset (Finsupp.support_mapRange) fun v hv hv' => ?_
        simp only [Finsupp.mem_support_iff, Finsupp.mapRange_apply, ne_eq, not_not] at hv'
        simp [hv']
      have hvalI : evalReal I x =
          ((c : ℤ) : ℝ) * evalReal (I.div c) x := by
        rw [hval]
        simp only [evalReal, Finsupp.sum, Int.cast_sum, Int.cast_mul, hz, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hdv : (c : ℤ) * (I.coeff v / (c : ℤ)) = I.coeff v := Int.mul_ediv_cancel' (hdvd v)
        have hdvR : ((c : ℤ) : ℝ) * ((I.coeff v / (c : ℤ) : ℤ) : ℝ) = (I.coeff v : ℝ) := by
          exact_mod_cast hdv
        rw [← mul_assoc, hdvR]
      have hm_le : I.bound ≤ (c : ℤ) * (I.coeff.sum fun v a => (a / (c : ℤ)) * z v) := by
        have hR : (I.bound : ℝ) ≤
            ((c : ℤ) : ℝ) * ((I.coeff.sum fun v a => (a / (c : ℤ)) * z v : ℤ) : ℝ) := by
          rwa [← hval, ← hvalI]
        exact_mod_cast hR
      have hceil : (I.div c).bound ≤ I.coeff.sum fun v a => (a / (c : ℤ)) * z v :=
        (Ineq.bound_div_le_iff hc).2 hm_le
      rw [HoldsReal, hval]
      exact_mod_cast hceil
    · exact ih K hK

/-! ### Stabbing Planes, Facelike SP, and Pathlike SP -/

/-- A binary **Stabbing Planes (SP)** proof tree . Each internal node queries
`(a·x ≤ b - 1, a·x ≥ b)`, represented by `I = (a·x ≥ b)` on the right child and `intNeg I` on
the left child. -/
inductive SPTree (V : Type*) where
  | leaf : SPTree V
  | branch (I : Ineq V) (left right : SPTree V) : SPTree V

namespace SPTree

/-- Number of leaves of an SP tree (`1` for a single leaf; additive across branches). -/
def leafCount : SPTree V → ℕ
  | .leaf => 1
  | .branch _ L R => L.leafCount + R.leafCount

/-- Number of internal query nodes of an SP tree. -/
def queryCount : SPTree V → ℕ
  | .leaf => 0
  | .branch _ L R => L.queryCount + R.queryCount + 1

/-- Depth (longest root-to-leaf path length) of an SP tree. -/
def depth : SPTree V → ℕ
  | .leaf => 0
  | .branch _ L R => max L.depth R.depth + 1

/-- Maximum absolute value of any coefficient appearing in the queries of `T`. -/
def maxCoeff : SPTree V → ℕ
  | .leaf => 0
  | .branch I L R =>
    max (CslibFrontier.Logics.Propositional.StabbingPlanes.maxCoeff I) (max L.maxCoeff R.maxCoeff)

@[simp] theorem leafCount_leaf : (leaf : SPTree V).leafCount = 1 := by rfl
@[simp] theorem leafCount_branch (I : Ineq V) (L R : SPTree V) :
    (branch I L R).leafCount = L.leafCount + R.leafCount := by rfl
@[simp] theorem queryCount_leaf : (leaf : SPTree V).queryCount = 0 := by rfl
@[simp] theorem queryCount_branch (I : Ineq V) (L R : SPTree V) :
    (branch I L R).queryCount = L.queryCount + R.queryCount + 1 := by rfl
@[simp] theorem maxCoeff_leaf : (leaf : SPTree V).maxCoeff = 0 := by rfl
@[simp] theorem maxCoeff_branch (I : Ineq V) (L R : SPTree V) :
    (branch I L R).maxCoeff = max (CslibFrontier.Logics.Propositional.StabbingPlanes.maxCoeff I)
      (max L.maxCoeff R.maxCoeff) := by rfl

theorem leafCount_eq_queryCount_add_one (T : SPTree V) :
    T.leafCount = T.queryCount + 1 := by
  induction T with
  | leaf => rfl
  | branch _ _ _ ihL ihR => simp only [leafCount, queryCount]; omega

theorem leafCount_pos (T : SPTree V) : 0 < T.leafCount := by
  rw [leafCount_eq_queryCount_add_one]
  exact Nat.succ_pos _

/-- `T` is a valid Stabbing Planes refutation of the real set `P`: every leaf corresponds to an
empty polytope. -/
inductive IsRefutation : Set (V → ℝ) → SPTree V → Prop
  | leaf {P : Set (V → ℝ)} (hempty : P = ∅) : IsRefutation P .leaf
  | branch {P : Set (V → ℝ)} {I : Ineq V} {L R : SPTree V}
      (hL : IsRefutation (P ∩ {x | HoldsReal x (intNeg I)}) L)
      (hR : IsRefutation (P ∩ {x | HoldsReal x I}) R) :
      IsRefutation P (.branch I L R)

/-- Soundness: a polytope with an SP refutation contains no integer points. -/
theorem IsRefutation.no_int_point {P : Set (V → ℝ)} {T : SPTree V}
    (h : IsRefutation P T) {x : V → ℝ} (hx : x ∈ P) (hint : ∀ v, ∃ z : ℤ, x v = z) :
    False := by
  induction h with
  | leaf hempty =>
    rw [hempty] at hx
    exact hx
  | @branch P I L R _ _ ihL ihR =>
    rcases holdsReal_or_holdsReal_intNeg_of_int hint I with hR' | hL'
    · exact ihR ⟨hx, hR'⟩
    · exact ihL ⟨hx, hL'⟩

/-- Monotonicity: an SP refutation of `Q` refutes every subset `P ⊆ Q`. -/
theorem IsRefutation.mono {P Q : Set (V → ℝ)} {T : SPTree V}
    (h : IsRefutation Q T) (hPQ : P ⊆ Q) : IsRefutation P T := by
  induction h generalizing P with
  | leaf hempty =>
    exact .leaf (Set.subset_empty_iff.1 (hempty ▸ hPQ))
  | branch _ _ ihL ihR =>
    exact .branch (ihL (Set.inter_subset_inter_left _ hPQ))
      (ihR (Set.inter_subset_inter_left _ hPQ))

/-- : a query `(a·x ≤ b - 1, a·x ≥ b)` at `P` is **pathlike** if at least one of
its two child polytopes is empty. -/
@[expose] def IsPathlikeQuery (P : Set (V → ℝ)) (I : Ineq V) : Prop :=
  P ∩ {x | HoldsReal x (intNeg I)} = ∅ ∨ P ∩ {x | HoldsReal x I} = ∅

/-- A Pathlike SP refutation of `P` (). -/
inductive IsPathlike : Set (V → ℝ) → SPTree V → Prop
  | leaf {P : Set (V → ℝ)} (hempty : P = ∅) : IsPathlike P .leaf
  | branch {P : Set (V → ℝ)} {I : Ineq V} {L R : SPTree V}
      (hq : IsPathlikeQuery P I)
      (hL : IsPathlike (P ∩ {x | HoldsReal x (intNeg I)}) L)
      (hR : IsPathlike (P ∩ {x | HoldsReal x I}) R) :
      IsPathlike P (.branch I L R)

/-- : a query `(a·x ≤ b - 1, a·x ≥ b)` at `P` is **facelike** if at least one of
its two child polytopes is empty or a face of `P`. -/
@[expose] def IsFacelikeQuery [Fintype V] (P : Set (V → ℝ)) (I : Ineq V) : Prop :=
  (P ∩ {x | HoldsReal x (intNeg I)} = ∅ ∨
    IsPolytopeFace P (P ∩ {x | HoldsReal x (intNeg I)})) ∨
  (P ∩ {x | HoldsReal x I} = ∅ ∨
    IsPolytopeFace P (P ∩ {x | HoldsReal x I}))

/-- A Facelike SP refutation of `P` (). -/
inductive IsFacelike [Fintype V] : Set (V → ℝ) → SPTree V → Prop
  | leaf {P : Set (V → ℝ)} (hempty : P = ∅) : IsFacelike P .leaf
  | branch {P : Set (V → ℝ)} {I : Ineq V} {L R : SPTree V}
      (hq : IsFacelikeQuery P I)
      (hL : IsFacelike (P ∩ {x | HoldsReal x (intNeg I)}) L)
      (hR : IsFacelike (P ∩ {x | HoldsReal x I}) R) :
      IsFacelike P (.branch I L R)

theorem IsPathlike.toIsRefutation {P : Set (V → ℝ)} {T : SPTree V}
    (h : IsPathlike P T) : IsRefutation P T := by
  induction h with
  | leaf hempty => exact .leaf hempty
  | branch _ _ _ ihL ihR => exact .branch ihL ihR

theorem IsFacelike.toIsRefutation [Fintype V] {P : Set (V → ℝ)} {T : SPTree V}
    (h : IsFacelike P T) : IsRefutation P T := by
  induction h with
  | leaf hempty => exact .leaf hempty
  | branch _ _ _ ihL ihR => exact .branch ihL ihR

/-- Every Pathlike SP refutation is automatically Facelike. -/
theorem IsPathlike.toIsFacelike [Fintype V] {P : Set (V → ℝ)} {T : SPTree V}
    (h : IsPathlike P T) : IsFacelike P T := by
  induction h with
  | leaf hempty => exact .leaf hempty
  | branch hq _ _ ihL ihR =>
    exact .branch (hq.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h))) ihL ihR

/-- Non-degenerate witness: the 1D polytope `[1/4, 3/4]` has a nontrivial 1-query pathlike
(hence facelike) SP refutation with `leafCount = 2` and `maxCoeff = 1`. -/
theorem exists_nondegenerate_pathlike_sp :
    ∃ (P : Set (Fin 1 → ℝ)) (T : SPTree (Fin 1)),
      P.Nonempty ∧ IsPolytope P ∧ IsPathlike P T ∧ T.leafCount = 2 ∧ T.maxCoeff = 1 := by
  let I : Ineq (Fin 1) := ⟨Finsupp.single 0 1, 1⟩
  let P : Set (Fin 1 → ℝ) := {x | (1 / 4 : ℝ) ≤ x 0 ∧ x 0 ≤ 3 / 4}
  have hPL : P ∩ {x | HoldsReal x (intNeg I)} = ∅ := by
    ext x
    simp only [P, Set.mem_inter_iff, Set.mem_ofPred_eq, holdsReal_intNeg_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hx
    have : evalReal I x = x 0 := by simp [evalReal, I]
    rw [this]; dsimp [I]; push_cast; linarith
  have hPR : P ∩ {x | HoldsReal x I} = ∅ := by
    ext x
    simp only [P, Set.mem_inter_iff, Set.mem_ofPred_eq, HoldsReal,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hx
    have : evalReal I x = x 0 := by simp [evalReal, I]
    rw [this]; dsimp [I]; push_cast; linarith
  have hP : IsPolytope P := by
    rw [IsPolytope, ← isHPolytope_iff_isVPolytope]
    refine ⟨(Metric.isBounded_closedBall (x := (0 : Fin 1 → ℝ)) (r := 1)).subset fun x hx => ?_,
      ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hx.1, hx.2]
    · let ℓ₁ : (Fin 1 → ℝ) →ᵃ[ℝ] ℝ :=
        (LinearMap.proj (0 : Fin 1)).toAffineMap + AffineMap.const ℝ (Fin 1 → ℝ) (-3 / 4 : ℝ)
      let ℓ₂ : (Fin 1 → ℝ) →ᵃ[ℝ] ℝ :=
        (-(LinearMap.proj (0 : Fin 1))).toAffineMap + AffineMap.const ℝ (Fin 1 → ℝ) (1 / 4 : ℝ)
      refine ⟨{ℓ₁, ℓ₂}, Set.toFinite _, ?_⟩
      ext x
      simp only [P, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
        forall_eq]
      have hℓ₁ : ℓ₁ x = x 0 + (-3 / 4 : ℝ) := rfl
      have hℓ₂ : ℓ₂ x = -x 0 + (1 / 4 : ℝ) := rfl
      rw [hℓ₁, hℓ₂]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  refine ⟨P, .branch I .leaf .leaf, ⟨fun _ => 1 / 2, by norm_num, by norm_num⟩, hP,
    .branch (Or.inl hPL) (.leaf hPL) (.leaf hPR), rfl, ?_⟩
  simp [maxCoeff, CslibFrontier.Logics.Propositional.StabbingPlanes.maxCoeff, I]

end SPTree

end RealSemantics

end CslibFrontier.Logics.Propositional.StabbingPlanes
