/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Derandomization.Condenser
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import CslibFrontier.Probability.HashFamily.Polynomial
public import CslibFrontier.Probability.PairwiseIndependentHash.Toeplitz
public import CslibFrontier.Probability.UniversalHash
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Probability.Extractor.LeftoverHash
import CslibFrontier.Probability.PairwiseIndependentHash.Universal
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parvaresh–Vardy Polynomial Condensers and GUV Strong Seeded Extractors

This module formalizes univariate polynomial evaluation condensers over finite fields
(Parvaresh–Vardy power-reduced maps and their Reed–Solomon `m = 1` specialization), algebraic
list-decoding size bounds, unbalanced lossless bipartite vertex expansion, two-stage iterated
condensing, and condenser–hash composition proving explicit strong seeded extractor parameter
trade-offs with seed length independent of the input dimension.

The general theory of seeded condensers, excess-mass min-entropy projection, and the exact
equivalence between lossless condensers and unbalanced lossless bipartite expanders is re-exported
from `CslibFrontier.Computability.Derandomization.Condenser`.

## Main definitions

* `Cslib.Computability.Derandomization.polyOfVec`: univariate polynomial of degree `< n` from its
  coefficient vector.
* `Cslib.Computability.Derandomization.pvPoly`, `Cslib.Computability.Derandomization.pvEval`,
  `Cslib.Computability.Derandomization.pvGraph`: Parvaresh–Vardy power-reduced polynomials
  `f_i = f ^ (h ^ i) mod E`, their simultaneous evaluation map `y ↦ (f₀(y), …, f_{m-1}(y))`, and
  the associated bipartite expander graph.
* `Cslib.Computability.Derandomization.pvError`: the lossless condensation error parameter
  `(n - 1) m (h - 1) / |F|`.
* `Cslib.Computability.Derandomization.pvCondenserTwoStage`: two-stage iterated Parvaresh–Vardy
  condenser.
* `Cslib.Computability.Derandomization.guvHashExtractor`,
  `Cslib.Computability.Derandomization.guvToeplitzExtractor`: strong seeded extractors formed by
  composing `pvEval` with a two-universal hash family and with `Cslib.Probability.toeplitzHash`.

## Main results

* `Cslib.Computability.Derandomization.card_pvAgree_lt`,
  `Cslib.Computability.Derandomization.card_pvCode_agree_lt`,
  `Cslib.Computability.Derandomization.card_reedSolomon_agree_lt`: algebraic list-decoding size
  bounds for Parvaresh–Vardy maps and their Reed–Solomon (`m = 1`) specialization.
* `Cslib.Computability.Derandomization.isVertexExpander_pvGraph`,
  `Cslib.Computability.Derandomization.le_card_uniqueNeighbors_pvGraph`: unbalanced lossless
  vertex expansion and unique-neighbor bounds for `pvGraph`.
* `Cslib.Computability.Derandomization.isStrongCondenser_pvEval`,
  `Cslib.Computability.Derandomization.isStrongCondenser_pvEval_nat`,
  `Cslib.Computability.Derandomization.isStrongCondenser_pvCondenserTwoStage`: single- and
  two-stage strong lossless condenser theorems.
* `Cslib.Computability.Derandomization.isStrongExtractor_guvHashExtractor`,
  `Cslib.Computability.Derandomization.isStrongExtractor_guvToeplitzExtractor`,
  `Cslib.Computability.Derandomization.isStrongExtractor_guvToeplitzExtractor_of_entropy_loss`,
  `Cslib.Computability.Derandomization.exists_guvStrongExtractor_tradeoff`: explicit strong seeded
  extractor parameter trade-offs with seed length `(m + 2 ℓ) log₂ |F|` independent of the input
  dimension `n`.
* `Cslib.Computability.Derandomization.irreducible_X_cube_sub_three_zmod31`,
  `Cslib.Computability.Derandomization.isStrongCondenser_pvEval_zmod31`,
  `Cslib.Computability.Derandomization.exists_concrete_guvToeplitzExtractor_zmod2017`:
  non-vacuous concrete finite-field instantiations achieving genuine compression and error `< 1/2`.
-/

public section

namespace Cslib.Computability.Derandomization

open Cslib.Bipartite Cslib.Probability Cslib.Probability.PMF Finset Polynomial
open scoped BigOperators ENNReal NNReal

/-! ### Parvaresh–Vardy polynomial maps, list decoding, and unbalanced expansion -/

section ParvareshVardy

variable {F : Type*} [Field F]

/-- The univariate polynomial of degree less than `n` whose coefficients are given by `v`. -/
@[expose] noncomputable def polyOfVec {n : ℕ} (v : Fin n → F) : F[X] :=
  ∑ i : Fin n, C (v i) * X ^ (i : ℕ)

/-- The `k`-th coefficient of `polyOfVec v` is `v k` for `k < n` and `0` otherwise. -/
theorem coeff_polyOfVec {n : ℕ} (v : Fin n → F) (k : ℕ) :
    (polyOfVec v).coeff k = if hk : k < n then v ⟨k, hk⟩ else 0 := by
  simp only [polyOfVec, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  split_ifs with hk
  · rw [sum_eq_single ⟨k, hk⟩]
    · simp
    · intro i _ hi
      have hne : k ≠ (i : ℕ) := fun h => hi (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (mem_univ _) h
  · refine sum_eq_zero fun i _ => ?_
    have hne : k ≠ (i : ℕ) := by omega
    simp [hne]

/-- Helper: a finite sum of polynomials each of degree strictly less than `n` has degree
strictly less than `n`. -/
private theorem degree_sum_lt_of_forall_lt {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → R[X]) {n : ℕ} (h : ∀ i ∈ s, (f i).degree < n) : (∑ i ∈ s, f i).degree < n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, degree_zero]
    exact WithBot.bot_lt_coe n
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (degree_add_le _ _).trans_lt
      (max_lt (h a (mem_insert_self a s)) (ih fun i hi => h i (mem_insert_of_mem hi)))

/-- `polyOfVec v` has degree strictly less than `n`. -/
theorem degree_polyOfVec_lt {n : ℕ} (v : Fin n → F) : (polyOfVec v).degree < n := by
  refine degree_sum_lt_of_forall_lt univ _ fun i _ => ?_
  refine (degree_C_mul_X_pow_le (i : ℕ) (v i)).trans_lt ?_
  exact_mod_cast i.isLt

/-- `polyOfVec` is injective. -/
theorem polyOfVec_injective {n : ℕ} : Function.Injective (polyOfVec (F := F) (n := n)) := by
  intro v w h
  funext i
  have hc := congrArg (fun p => p.coeff i) h
  simpa only [coeff_polyOfVec, i.isLt, dite_true] using hc

/-- Evaluating `polyOfVec v` at `y` equals `Cslib.Probability.polynomialHash v y`. -/
theorem eval_polyOfVec_eq_polynomialHash {n : ℕ} (v : Fin n → F) (y : F) :
    (polyOfVec v).eval y = polynomialHash v y := by
  simp [polyOfVec, polynomialHash, eval_finsetSum]

/-- The `i`-th Parvaresh–Vardy polynomial `f ^ (h ^ i) mod E`. -/
@[expose] noncomputable def pvPoly (E : F[X]) (h : ℕ) (f : F[X]) (i : ℕ) : F[X] :=
  (f ^ (h ^ i)) % E

/-- The Parvaresh–Vardy polynomial evaluation map: for modulus `E`, exponent base `h`, output
arity `m`, input vector `v : Fin E.natDegree → F`, and seed `y : F`, evaluate the `m`
power-reduced polynomials `f_i = f ^ (h ^ i) mod E` at `y`. -/
@[expose] noncomputable def pvEval (E : F[X]) (h m : ℕ) (v : Fin E.natDegree → F) (y : F) :
    Fin m → F :=
  fun i => (pvPoly E h (polyOfVec v) i).eval y

/-- The bipartite expander graph of the Parvaresh–Vardy map `pvEval E h m`. -/
abbrev pvGraph (E : F[X]) (h m : ℕ) :
    (Fin E.natDegree → F) → F × (Fin m → F) → Prop :=
  seededGraph (pvEval E h m)

/-- For `m = 1`, `pvEval E h 1` evaluates the input polynomial directly (Reed–Solomon
evaluation). -/
theorem pvEval_one_zero {E : F[X]} (hE : E ≠ 0) (h : ℕ) (v : Fin E.natDegree → F) (y : F) :
    pvEval E h 1 v y 0 = (polyOfVec v).eval y := by
  have hlt : (polyOfVec v).degree < E.degree := by
    rw [degree_eq_natDegree hE]
    exact degree_polyOfVec_lt v
  simp only [pvEval, pvPoly, Fin.val_zero, pow_zero, pow_one,
    (Polynomial.mod_eq_self_iff hE).mpr hlt]

/-- Base-`h` digit at position `i` of natural number `j`. -/
private def baseHDigit (h i j : ℕ) : ℕ :=
  (j / h ^ i) % h

private theorem baseHDigit_lt {h : ℕ} (hh : 0 < h) (i j : ℕ) : baseHDigit h i j < h :=
  Nat.mod_lt _ hh

private theorem sum_baseHDigit_mul_pow {h m j : ℕ} (hj : j < h ^ m) :
    ∑ i : Fin m, baseHDigit h i j * h ^ (i : ℕ) = j := by
  induction m generalizing j with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hj
    simp [hj]
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    have hh : 0 < h := by
      by_contra h0
      have : h = 0 := by omega
      subst this
      simp at hj
    have hlt : j / h < h ^ m :=
      Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hj)
    have hshift (i : Fin m) :
        baseHDigit h ((i : ℕ) + 1) j * h ^ ((i : ℕ) + 1) =
          (baseHDigit h (i : ℕ) (j / h) * h ^ (i : ℕ)) * h := by
      simp only [baseHDigit, pow_succ', ← Nat.div_div_eq_div_mul]
      ring
    simp_rw [hshift, ← sum_mul, ih hlt]
    simp only [baseHDigit, pow_zero, Nat.div_one]
    have hdm := Nat.mod_add_div j h
    linarith

/-- An irreducible polynomial of degree at least `2` over a field has no roots in the base field. -/
private theorem eval_ne_zero_of_irreducible {E : F[X]} (hE : Irreducible E)
    (hn : 2 ≤ E.natDegree) (y : F) : E.eval y ≠ 0 := by
  intro hy
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hy
  rcases hE.isUnit_or_isUnit hq with hX | hqu
  · have hdeg : (X - C y).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hX
    rw [Polynomial.natDegree_X_sub_C] at hdeg
    omega
  · have hq0 : q ≠ 0 := hqu.ne_zero
    have hqdeg : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hqu
    have hEdeg : E.natDegree = (X - C y).natDegree + q.natDegree := by
      rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero y) hq0]
    rw [Polynomial.natDegree_X_sub_C, hqdeg] at hEdeg
    omega

/-- The Parvaresh–Vardy polynomial remainder `pvPoly E h f i` has `natDegree ≤ E.natDegree - 1`. -/
private theorem natDegree_pvPoly_le {E : F[X]} (hE : E ≠ 0) (h : ℕ) (f : F[X]) (i : ℕ) :
    (pvPoly E h f i).natDegree ≤ E.natDegree - 1 := by
  have hlt : (pvPoly E h f i).degree < E.degree := Polynomial.degree_mod_lt _ hE
  rw [Polynomial.degree_eq_natDegree hE] at hlt
  rcases eq_or_ne (pvPoly E h f i) 0 with h0 | hne
  · simp [h0]
  · rw [Polynomial.degree_eq_natDegree hne] at hlt
    have : (pvPoly E h f i).natDegree < E.natDegree := by exact_mod_cast hlt
    omega

/-- In `AdjoinRoot E`, the image of `pvPoly E h f i` equals `(AdjoinRoot.mk E f) ^ (h ^ i)`. -/
private theorem adjoinRoot_mk_pvPoly (E : F[X]) (h : ℕ) (f : F[X]) (i : ℕ) :
    AdjoinRoot.mk E (pvPoly E h f i) = (AdjoinRoot.mk E f) ^ (h ^ i) := by
  have hdiv : E * (f ^ (h ^ i) / E) + (f ^ (h ^ i) % E) = f ^ (h ^ i) :=
    EuclideanDomain.div_add_mod (f ^ (h ^ i)) E
  have hmk := congrArg (AdjoinRoot.mk E) hdiv
  simp only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, zero_add, map_pow] at hmk
  exact hmk

/-- Evaluating an interpolation coefficient table `c : Fin K → F[X]` at `(y, z)`. -/
private noncomputable def evalPVTable {K m : ℕ} (h : ℕ) (c : Fin K → F[X]) (y : F)
    (z : Fin m → F) : F :=
  ∑ j : Fin K, (c j).eval y * ∏ i : Fin m, (z i) ^ baseHDigit h i j

/-- Univariate substitution of `pvPoly` polynomials into an interpolation table `c`. -/
private noncomputable def substPVTable {K : ℕ} (E : F[X]) (h m : ℕ) (c : Fin K → F[X])
    (f : F[X]) : F[X] :=
  ∑ j : Fin K, c j * ∏ i : Fin m, (pvPoly E h f i) ^ baseHDigit h i j

private theorem eval_substPVTable {K : ℕ} (E : F[X]) (h m : ℕ) (c : Fin K → F[X])
    (v : Fin E.natDegree → F) (y : F) :
    (substPVTable E h m c (polyOfVec v)).eval y = evalPVTable h c y (pvEval E h m v y) := by
  simp only [substPVTable, evalPVTable, pvEval, eval_finsetSum, eval_mul, eval_prod, eval_pow]

/-- Factoring out the highest power of an irreducible polynomial `E` of degree `≥ 2` from a
nonzero vanishing interpolation table preserves both degree bounds and vanishing on `T`. -/
private theorem exists_not_dvd_interpolant {K m A : ℕ} {E : F[X]} (hE : Irreducible E)
    (hn : 2 ≤ E.natDegree) (h : ℕ) (T : Finset (F × (Fin m → F)))
    (c : Fin K → F[X]) (hc_ne : c ≠ 0) (hc_deg : ∀ j, (c j).degree < (A + 1 : ℕ))
    (hc_vanish : ∀ t ∈ T, evalPVTable h c t.1 t.2 = 0) :
    ∃ c' : Fin K → F[X], (∀ j, (c' j).degree < (A + 1 : ℕ)) ∧ (∃ j, ¬ E ∣ c' j) ∧
      ∀ t ∈ T, evalPVTable h c' t.1 t.2 = 0 := by
  classical
  induction hsum : ∑ j : Fin K, (c j).natDegree using Nat.strong_induction_on generalizing c with
  | _ d ih =>
    by_cases hdvd : ∀ j : Fin K, E ∣ c j
    · choose q hq using hdvd
      have hq_ne : q ≠ 0 := by
        intro hq0
        apply hc_ne
        funext j
        rw [hq j, hq0, Pi.zero_apply, mul_zero]
      have hq_deg (j : Fin K) : (q j).degree < (A + 1 : ℕ) := by
        rcases eq_or_ne (q j) 0 with h0 | hne
        · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
        · have hle : (q j).degree ≤ (c j).degree := by
            rw [hq j, degree_mul, degree_eq_natDegree hE.ne_zero, degree_eq_natDegree hne]
            have : (q j).natDegree ≤ E.natDegree + (q j).natDegree := Nat.le_add_left _ _
            exact_mod_cast this
          exact hle.trans_lt (hc_deg j)
      have hq_nat_le (j : Fin K) : (q j).natDegree ≤ (c j).natDegree := by
        rcases eq_or_ne (q j) 0 with h0 | hne
        · simp [h0]
        · rw [hq j, natDegree_mul hE.ne_zero hne]; omega
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin K, q j₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hq_ne (funext hall)
      have hq_nat_lt : (q j₀).natDegree < (c j₀).natDegree := by
        rw [hq j₀, natDegree_mul hE.ne_zero hj₀]; omega
      have hsum_lt : ∑ j : Fin K, (q j).natDegree < d := by
        rw [← hsum]
        exact Finset.sum_lt_sum (fun j _ => hq_nat_le j) ⟨j₀, mem_univ j₀, hq_nat_lt⟩
      have hq_vanish : ∀ t ∈ T, evalPVTable h q t.1 t.2 = 0 := by
        intro t ht
        have h0 := hc_vanish t ht
        have hfactor : evalPVTable h c t.1 t.2 = E.eval t.1 * evalPVTable h q t.1 t.2 := by
          simp only [evalPVTable, mul_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [hq j, eval_mul, mul_assoc]
        rw [hfactor] at h0
        exact (mul_eq_zero.mp h0).resolve_left (eval_ne_zero_of_irreducible hE hn t.1)
      exact ih _ hsum_lt q hq_ne hq_deg hq_vanish rfl
    · push Not at hdvd
      exact ⟨c, hc_deg, hdvd, hc_vanish⟩

/-- Degree bound for the substituted univariate polynomial `substPVTable`. -/
private theorem natDegree_substPVTable_le {K A : ℕ} {E : F[X]} (hE : E ≠ 0) {h : ℕ} (hh : 0 < h)
    (m : ℕ) (c : Fin K → F[X]) (hc_deg : ∀ j, (c j).degree < (A + 1 : ℕ)) (f : F[X]) :
    (substPVTable E h m c f).natDegree ≤ A + (E.natDegree - 1) * m * (h - 1) := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  have hc_nat : (c j).natDegree ≤ A := by
    rcases eq_or_ne (c j) 0 with h0 | hne
    · simp [h0]
    · have hlt := hc_deg j
      rw [degree_eq_natDegree hne] at hlt
      have : (c j).natDegree < A + 1 := by exact_mod_cast hlt
      omega
  have hprod_nat : (∏ i : Fin m, (pvPoly E h f i) ^ baseHDigit h i j).natDegree ≤
      (E.natDegree - 1) * m * (h - 1) := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc
      ∑ i : Fin m, ((pvPoly E h f i) ^ baseHDigit h i j).natDegree
        ≤ ∑ i : Fin m, baseHDigit h i j * (pvPoly E h f i).natDegree :=
          sum_le_sum fun i _ => Polynomial.natDegree_pow_le
      _ ≤ ∑ _i : Fin m, (h - 1) * (E.natDegree - 1) := by
          refine sum_le_sum fun i _ => Nat.mul_le_mul ?_ (natDegree_pvPoly_le hE h f i)
          have := baseHDigit_lt hh i j
          omega
      _ = (E.natDegree - 1) * m * (h - 1) := by
          rw [sum_const, card_fin, smul_eq_mul]; ring
  exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hc_nat hprod_nat)

/-- **Parvaresh–Vardy list-decoding bound.** Let `E : F[X]` be irreducible of degree `n ≥ 2`,
let `1 ≤ K ≤ h ^ m`, and let `T ⊆ F × F^m` satisfy `#T < (A + 1) * K`. Then strictly fewer than
`K` inputs `v : Fin n → F` have strictly more than `A + (n - 1) * m * (h - 1)` seeds `y : F` with
`(y, pvEval E h m v y) ∈ T`. -/
theorem card_pvAgree_lt [Fintype F] [DecidableEq F] {E : F[X]} (hE : Irreducible E)
    (hn : 2 ≤ E.natDegree) {h m K A : ℕ} (hK₁ : 1 ≤ K) (hK₂ : K ≤ h ^ m)
    (T : Finset (F × (Fin m → F))) (hT : #T < (A + 1) * K) :
    #{v : Fin E.natDegree → F |
        A + (E.natDegree - 1) * m * (h - 1) < #{y : F | (y, pvEval E h m v y) ∈ T}} < K := by
  classical
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [pow_zero] at hK₂
    have hKeq : K = 1 := by omega
    subst hKeq
    have hempty : (univ.filter fun v : Fin E.natDegree → F =>
        A + (E.natDegree - 1) * 0 * (h - 1) < #{y : F | (y, pvEval E h 0 v y) ∈ T}) = ∅ := by
      rw [filter_eq_empty_iff]
      intro v _
      have hle : #{y : F | (y, pvEval E h 0 v y) ∈ T} ≤ #T := by
        have hinj : Function.Injective fun y : F => (y, pvEval E h 0 v y) :=
          fun _ _ hy => (Prod.mk.inj hy).1
        rw [← card_image_of_injective _ hinj]
        refine card_le_card fun p hp => ?_
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
        exact (mem_filter.mp hy).2
      omega
    rw [hempty, card_empty]
    omega
  have hh : 0 < h := by
    by_contra h0
    have heq : h = 0 := by omega
    subst heq
    rw [zero_pow hm0] at hK₂
    omega
  let V := Fin K → Polynomial.degreeLT F (A + 1)
  have : Module.Finite F (Polynomial.degreeLT F (A + 1)) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv F (A + 1)).symm
  let evalLin : V →ₗ[F] (T → F) :=
    { toFun := fun c t => evalPVTable h (fun j => (c j).1) t.1.1 t.1.2
      map_add' := fun c₁ c₂ => by
        funext t
        dsimp only [evalPVTable, Pi.add_apply]
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        change ((c₁ j).1 + (c₂ j).1).eval t.1.1 * _ = _
        rw [eval_add, add_mul]
      map_smul' := fun r c => by
        funext t
        dsimp only [evalPVTable, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        change (r • (c j).1).eval t.1.1 * _ = _
        rw [eval_smul, smul_eq_mul, mul_assoc] }
  have hfinV : Module.finrank F V = (A + 1) * K := by
    dsimp [V]
    rw [Module.finrank_pi_fintype, sum_const, card_fin, smul_eq_mul,
      (Polynomial.degreeLTEquiv F (A + 1)).finrank_eq, Module.finrank_fin_fun, mul_comm]
  have hfinT : Module.finrank F (T → F) = #T := by
    rw [Module.finrank_pi_fintype, sum_const, card_univ, Fintype.card_coe, smul_eq_mul,
      Module.finrank_self, mul_one]
  have hker_pos : 0 < Module.finrank F (LinearMap.ker evalLin) := by
    have hrn := evalLin.finrank_range_add_finrank_ker
    have hrange : Module.finrank F (LinearMap.range evalLin) ≤ Module.finrank F (T → F) :=
      Submodule.finrank_le _
    omega
  have hker_ne_bot : LinearMap.ker evalLin ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨c₀, hc₀_mem, hc₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  have hc₀_val_ne : (fun j : Fin K => (c₀ j).1) ≠ 0 := fun h =>
    hc₀_ne (funext fun j => Subtype.ext (congrFun h j))
  have hc₀_deg (j : Fin K) : (c₀ j).1.degree < (A + 1 : ℕ) :=
    Polynomial.mem_degreeLT.mp (c₀ j).2
  have hc₀_vanish : ∀ t ∈ T, evalPVTable h (fun j => (c₀ j).1) t.1 t.2 = 0 := fun t ht =>
    congrFun (LinearMap.mem_ker.mp hc₀_mem) ⟨t, ht⟩
  obtain ⟨c', hc'_deg, ⟨j₀, hj₀⟩, hc'_vanish⟩ :=
    exists_not_dvd_interpolant hE hn h T (fun j => (c₀ j).1) hc₀_val_ne hc₀_deg hc₀_vanish
  have : Fact (Irreducible E) := ⟨hE⟩
  let R : (AdjoinRoot E)[X] := ∑ j : Fin K, C (AdjoinRoot.mk E (c' j)) * X ^ (j : ℕ)
  have hR_coeff (j : Fin K) : R.coeff j = AdjoinRoot.mk E (c' j) := by
    simp only [R, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [sum_eq_single j]
    · simp
    · intro i _ hi
      have hne : (j : ℕ) ≠ (i : ℕ) := fun heq => hi (Fin.ext heq.symm)
      simp [hne]
    · intro hmem; exact absurd (mem_univ j) hmem
  have hR_ne : R ≠ 0 := by
    intro hR0
    have h0 : AdjoinRoot.mk E (c' j₀) = 0 := by rw [← hR_coeff j₀, hR0, coeff_zero]
    exact hj₀ (AdjoinRoot.mk_eq_zero.mp h0)
  have hR_deg : R.natDegree < K := by
    have hdeg : R.degree < (K : ℕ) :=
      degree_sum_lt_of_forall_lt univ _ fun j _ =>
        (degree_C_mul_X_pow_le (j : ℕ) _).trans_lt (by exact_mod_cast j.isLt)
    rw [degree_eq_natDegree hR_ne] at hdeg
    exact_mod_cast hdeg
  set L := univ.filter fun v : Fin E.natDegree → F =>
    A + (E.natDegree - 1) * m * (h - 1) < #{y : F | (y, pvEval E h m v y) ∈ T}
  have hinj : Function.Injective fun v : Fin E.natDegree → F => AdjoinRoot.mk E (polyOfVec v) := by
    intro v w hvw
    dsimp only at hvw
    apply polyOfVec_injective
    have hdvd : E ∣ polyOfVec v - polyOfVec w := by
      rw [← AdjoinRoot.mk_eq_zero, map_sub, hvw, sub_self]
    have hlt : (polyOfVec v - polyOfVec w).degree < E.degree := by
      rw [degree_eq_natDegree hE.ne_zero]
      exact (degree_sub_le _ _).trans_lt (max_lt (degree_polyOfVec_lt v) (degree_polyOfVec_lt w))
    exact sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hlt)
  have hroots : L.image (fun v => AdjoinRoot.mk E (polyOfVec v)) ⊆ R.roots.toFinset := by
    intro α hα
    obtain ⟨v, hvL, rfl⟩ := mem_image.mp hα
    have hv_agree : A + (E.natDegree - 1) * m * (h - 1) <
        #{y : F | (y, pvEval E h m v y) ∈ T} := (mem_filter.mp hvL).2
    let Pv : F[X] := substPVTable E h m c' (polyOfVec v)
    have hPv_zero : Pv = 0 := by
      by_contra hPv_ne
      have hdeg : Pv.natDegree ≤ A + (E.natDegree - 1) * m * (h - 1) :=
        natDegree_substPVTable_le hE.ne_zero hh m c' hc'_deg (polyOfVec v)
      have hvan : #{y : F | (y, pvEval E h m v y) ∈ T} ≤ #{y : F | Pv.eval y = 0} := by
        refine card_le_card fun y hy => ?_
        rw [mem_filter] at hy ⊢
        refine ⟨mem_univ y, ?_⟩
        rw [eval_substPVTable]
        exact hc'_vanish _ hy.2
      have hroot_le : #{y : F | Pv.eval y = 0} ≤ Pv.natDegree := by
        simpa only [id_eq] using
          Cslib.Code.card_filter_eval_eq_zero_le (α := id) Function.injective_id hPv_ne
      omega
    have heval : R.eval (AdjoinRoot.mk E (polyOfVec v)) = 0 := by
      have hmk0 : AdjoinRoot.mk E Pv = 0 := by rw [hPv_zero, map_zero]
      rw [← hmk0]
      simp only [R, Pv, substPVTable, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
        map_sum, map_mul, map_prod, map_pow]
      refine sum_congr rfl fun j _ => ?_
      congr 1
      have hj : (j : ℕ) < h ^ m := j.isLt.trans_le hK₂
      simp_rw [adjoinRoot_mk_pvPoly, ← pow_mul, mul_comm (h ^ _), Finset.prod_pow_eq_pow_sum,
        sum_baseHDigit_mul_pow hj]
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR_ne).mpr heval)
  calc
    #L = #(L.image fun v => AdjoinRoot.mk E (polyOfVec v)) := (card_image_of_injective L hinj).symm
    _ ≤ #R.roots.toFinset := card_le_card hroots
    _ ≤ R.roots.card := Multiset.toFinset_card_le _
    _ ≤ R.natDegree := Polynomial.card_roots' R
    _ < K := hR_deg

/-- **Parvaresh–Vardy code list-decoding bound.** For any received word `w : F → Fin m → F` and
any `1 ≤ K ≤ h ^ m`, strictly fewer than `K` polynomials `v : Fin E.natDegree → F` have
`pvEval E h m v` agreeing with `w` at more than `|F| / K + (E.natDegree - 1) * m * (h - 1)`
points of `F`. -/
theorem card_pvCode_agree_lt [Fintype F] [DecidableEq F] {E : F[X]} (hE : Irreducible E)
    (hn : 2 ≤ E.natDegree) {h m K : ℕ} (hK₁ : 1 ≤ K) (hK₂ : K ≤ h ^ m) (w : F → Fin m → F) :
    #{v : Fin E.natDegree → F |
        Fintype.card F / K + (E.natDegree - 1) * m * (h - 1) <
          #{y : F | pvEval E h m v y = w y}} < K := by
  classical
  let T : Finset (F × (Fin m → F)) := univ.image fun y => (y, w y)
  have hTcard : #T = Fintype.card F := by
    rw [card_image_of_injective _ fun y₁ y₂ h => (Prod.mk.inj h).1, card_univ]
  have hTlt : #T < (Fintype.card F / K + 1) * K := by
    rw [hTcard, add_mul, one_mul]
    have hdm := Nat.div_add_mod (Fintype.card F) K
    have hmod := Nat.mod_lt (Fintype.card F) (by omega : 0 < K)
    linarith
  have hfilt : (univ.filter fun v : Fin E.natDegree → F =>
      Fintype.card F / K + (E.natDegree - 1) * m * (h - 1) < #{y : F | pvEval E h m v y = w y}) =
      (univ.filter fun v : Fin E.natDegree → F =>
        Fintype.card F / K + (E.natDegree - 1) * m * (h - 1) <
          #{y : F | (y, pvEval E h m v y) ∈ T}) := by
    ext v
    simp only [mem_filter, mem_univ, true_and]
    have heq : (univ.filter fun y : F => pvEval E h m v y = w y) =
        univ.filter fun y : F => (y, pvEval E h m v y) ∈ T := by
      ext y
      simp only [mem_filter, mem_univ, true_and, T, mem_image, Prod.mk.injEq]
      exact ⟨fun h => ⟨y, rfl, h.symm⟩, fun ⟨_, hy, hw⟩ => hy ▸ hw.symm⟩
    rw [heq]
  rw [hfilt]
  exact card_pvAgree_lt hE hn hK₁ hK₂ T hTlt

/-- **Reed–Solomon list-decoding bound (`m = 1` specialization).** For any finite field `F`, any
degree `n ≥ 2`, any received word `w : F → F`, and any `1 ≤ K`, strictly fewer than `K`
polynomials of degree less than `n` agree with `w` at more than `|F| / K + (n - 1) * (K - 1)`
points of `F`. -/
theorem card_reedSolomon_agree_lt [Fintype F] [DecidableEq F] {E : F[X]} (hE : Irreducible E)
    (hn : 2 ≤ E.natDegree) {K : ℕ} (hK : 1 ≤ K) (w : F → F) :
    #{v : Fin E.natDegree → F |
        Fintype.card F / K + (E.natDegree - 1) * (K - 1) <
          #{y : F | (polyOfVec v).eval y = w y}} < K := by
  have h := card_pvCode_agree_lt hE hn hK (show K ≤ K ^ 1 by simp) (fun y (_ : Fin 1) => w y)
  have hfilt : (univ.filter fun v : Fin E.natDegree → F =>
      Fintype.card F / K + (E.natDegree - 1) * (K - 1) < #{y : F | (polyOfVec v).eval y = w y}) =
      (univ.filter fun v : Fin E.natDegree → F =>
        Fintype.card F / K + (E.natDegree - 1) * 1 * (K - 1) <
          #{y : F | pvEval E K 1 v y = fun _ => w y}) := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mul_one]
    have heq : (univ.filter fun y : F => (polyOfVec v).eval y = w y) =
        univ.filter fun y : F => pvEval E K 1 v y = fun _ => w y := by
      ext y
      simp only [mem_filter, mem_univ, true_and, funext_iff, Fin.forall_fin_one,
        pvEval_one_zero hE.ne_zero]
    rw [heq]
  rw [hfilt]
  exact h

/-- **Unbalanced lossless vertex expansion of the Parvaresh–Vardy graph.** For any irreducible
polynomial `E : F[X]` of degree `n ≥ 2`, `pvGraph E h m` is a bipartite vertex expander for all
left sets of size at most `h ^ m` with expansion factor `|F| - (n - 1) * m * (h - 1)`. -/
theorem isVertexExpander_pvGraph [Fintype F] [DecidableEq F] {E : F[X]} (hE : Irreducible E)
    (hn : 2 ≤ E.natDegree) (h m : ℕ) :
    IsVertexExpander (pvGraph E h m) (h ^ m)
      ((Fintype.card F : ℝ) - ((E.natDegree - 1) * m * (h - 1) : ℕ)) := by
  intro S hS
  rcases eq_or_ne #S 0 with h0 | hne
  · simp [h0]
  set t : ℕ := (E.natDegree - 1) * m * (h - 1)
  by_cases hqt : Fintype.card F ≤ t
  · have hle : (Fintype.card F : ℝ) - (t : ℝ) ≤ 0 := by
      have : (Fintype.card F : ℝ) ≤ t := by exact_mod_cast hqt
      linarith
    exact (mul_nonpos_of_nonpos_of_nonneg hle (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
  · push Not at hqt
    set A : ℕ := Fintype.card F - 1 - t
    have hA1 : A + 1 = Fintype.card F - t := by omega
    have hAt : A + t = Fintype.card F - 1 := by omega
    have hnat : (A + 1) * #S ≤ #(neighbors (pvGraph E h m) S) := by
      by_contra hlt
      push Not at hlt
      have hcard := card_pvAgree_lt hE hn (Nat.pos_of_ne_zero hne) hS
        (neighbors (pvGraph E h m) S) hlt
      have hsub : S ⊆ univ.filter fun v : Fin E.natDegree → F =>
          A + t < #{y : F | (y, pvEval E h m v y) ∈ neighbors (pvGraph E h m) S} := by
        intro v hv
        rw [mem_filter]
        refine ⟨mem_univ v, ?_⟩
        have hall : (univ.filter fun y : F =>
            (y, pvEval E h m v y) ∈ neighbors (pvGraph E h m) S) = univ := by
          ext y
          simp only [mem_filter, mem_univ, true_and, iff_true]
          exact mem_neighbors.mpr ⟨v, hv, rfl⟩
        rw [hall, card_univ]
        omega
      exact absurd ((card_le_card hsub).trans_lt hcard) (lt_irrefl _)
    have hreal : ((Fintype.card F - t : ℕ) : ℝ) * (#S : ℝ) ≤
        (#(neighbors (pvGraph E h m) S) : ℝ) := by
      exact_mod_cast (hA1 ▸ hnat)
    rwa [Nat.cast_sub hqt.le] at hreal

/-- **Unique-neighbor expansion of the Parvaresh–Vardy graph.** Every left set `S` of size at
most `h ^ m` has at least `(|F| - 2 * (n - 1) * m * (h - 1)) * |S|` unique neighbors. -/
theorem le_card_uniqueNeighbors_pvGraph [Fintype F] [DecidableEq F] {E : F[X]} (hE : Irreducible E)
    (hn : 2 ≤ E.natDegree) (h m : ℕ) {S : Finset (Fin E.natDegree → F)} (hS : #S ≤ h ^ m) :
    ((Fintype.card F : ℝ) - 2 * ((E.natDegree - 1) * m * (h - 1) : ℕ)) * #S ≤
      #(uniqueNeighbors (pvGraph E h m) S) := by
  have hu := (isVertexExpander_pvGraph hE hn h m).le_card_uniqueNeighbors
    (isLeftBounded_seededGraph (pvEval E h m)) hS
  linarith

/-- The condenser error parameter `(E.natDegree - 1) * m * (h - 1) / |F|` of `pvEval`. -/
@[expose] noncomputable def pvError (F : Type*) [Fintype F] (n h m : ℕ) : ℝ≥0 :=
  ⟨(((n - 1) * m * (h - 1) : ℕ) : ℝ) / Fintype.card F, by positivity⟩

/-- **The Parvaresh–Vardy map is a strong lossless condenser.** For any irreducible `E : F[X]` of
degree `n ≥ 2`, `h ≤ |F|`, and `1 ≤ K ≤ h ^ m`, `pvEval E h m` is a strong lossless
`(log₂ K, log₂ K, (n - 1) m (h - 1) / |F|)`-condenser. -/
theorem isStrongCondenser_pvEval [Fintype F] {E : F[X]} (hE : Irreducible E)
    (hn : 2 ≤ E.natDegree) {h m K : ℕ} (hK₁ : 1 ≤ K) (hK₂ : K ≤ h ^ m)
    (hhq : h ≤ Fintype.card F) :
    IsStrongCondenser (pvEval E h m) (Real.logb 2 K) (Real.logb 2 K)
      (pvError F E.natDegree h m) := by
  let := Classical.decEq F
  have hKout : K ≤ Fintype.card (Fin m → F) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact hK₂.trans (Nat.pow_le_pow_left hhq m)
  refine isStrongCondenser_of_vertexExpansion (by omega) hKout fun S hS => ?_
  have hexp := isVertexExpander_pvGraph hE hn h m S (hS ▸ hK₂)
  have hqpos : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
  have hcoef : (1 - (pvError F E.natDegree h m : ℝ)) * Fintype.card F =
      (Fintype.card F : ℝ) - ((E.natDegree - 1) * m * (h - 1) : ℕ) := by
    change (1 - (((E.natDegree - 1) * m * (h - 1) : ℕ) : ℝ) / Fintype.card F) *
        Fintype.card F = _
    field_simp
  rw [hcoef]
  simpa only [hS] using hexp

/-- Integer min-entropy form of `isStrongCondenser_pvEval`: for every natural number `k` with
`2 ^ k ≤ h ^ m`, `pvEval E h m` is a strong lossless `(k, k, (n - 1) m (h - 1) / |F|)`-condenser. -/
theorem isStrongCondenser_pvEval_nat [Fintype F] {E : F[X]} (hE : Irreducible E)
    (hn : 2 ≤ E.natDegree) {h m k : ℕ} (hk : 2 ^ k ≤ h ^ m) (hhq : h ≤ Fintype.card F) :
    IsStrongCondenser (pvEval E h m) (k : ℝ) (k : ℝ) (pvError F E.natDegree h m) := by
  have hlog : Real.logb 2 ((2 ^ k : ℕ) : ℝ) = (k : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_two_pow]
  have h := isStrongCondenser_pvEval hE hn Nat.one_le_two_pow hk hhq
  rwa [hlog] at h

/-- **Two-stage iterated Parvaresh–Vardy condenser.** Applying `pvEval E₁ h₁ m₁` (with
`E₁.natDegree = n`) followed by `pvEval E₂ h₂ m₂` (with `E₂.natDegree = m₁`) compresses length
`n → m₁ → m₂` losslessly with seed `F × F`. -/
@[expose] noncomputable def pvCondenserTwoStage (E₁ E₂ : F[X]) (h₁ h₂ m₂ : ℕ) :
    (Fin E₁.natDegree → F) → F × F → Fin m₂ → F :=
  composeSeeded (pvEval E₁ h₁ E₂.natDegree) (pvEval E₂ h₂ m₂)

/-- Two-stage Parvaresh–Vardy condensing is a strong lossless condenser whose error is the sum of
the two stage errors. -/
theorem isStrongCondenser_pvCondenserTwoStage [Fintype F]
    {E₁ E₂ : F[X]} (hE₁ : Irreducible E₁) (hE₂ : Irreducible E₂)
    (hn₁ : 2 ≤ E₁.natDegree) (hn₂ : 2 ≤ E₂.natDegree)
    {h₁ h₂ m₂ K : ℕ} (hK₁ : 1 ≤ K) (hK₂ : K ≤ h₁ ^ E₂.natDegree) (hK₃ : K ≤ h₂ ^ m₂)
    (hh₁ : h₁ ≤ Fintype.card F) (hh₂ : h₂ ≤ Fintype.card F) :
    IsStrongCondenser (pvCondenserTwoStage E₁ E₂ h₁ h₂ m₂) (Real.logb 2 K) (Real.logb 2 K)
      (pvError F E₁.natDegree h₁ E₂.natDegree + pvError F E₂.natDegree h₂ m₂) :=
  (isStrongCondenser_pvEval hE₁ hn₁ hK₁ hK₂ hh₁).comp_isStrongCondenser
    (isStrongCondenser_pvEval hE₂ hn₂ hK₁ hK₃ hh₂)

end ParvareshVardy

/-! ### Strong seeded extractors from condenser–hash composition -/

section GUVExtractor

variable {F Seed₂ Output : Type*}

/-- Composing the Parvaresh–Vardy condenser with an arbitrary seeded hash family
`hash : Seed₂ → (Fin m → F) → Output`. -/
@[expose] noncomputable def guvHashExtractor [Field F] (E : F[X]) (h m : ℕ)
    (hash : Seed₂ → (Fin m → F) → Output) :
    (Fin E.natDegree → F) → F × Seed₂ → Output :=
  composeSeeded (pvEval E h m) (fun y s₂ => hash s₂ y)

/-- **GUV strong seeded extractor from any two-universal hash family.** Composing `pvEval E h m`
with a two-universal hash family under the uniform seed yields a strong seeded extractor with
error `pvError + √(|Output| · 2⁻ᵏ) / 2`. -/
theorem isStrongExtractor_guvHashExtractor [Field F] [Fintype F] [Fintype Seed₂] [Nonempty Seed₂]
    [Fintype Output] [Nonempty Output] {E : F[X]} (hE : Irreducible E) (hn : 2 ≤ E.natDegree)
    {h m K : ℕ} (hK₁ : 1 ≤ K) (hK₂ : K ≤ h ^ m) (hhq : h ≤ Fintype.card F)
    {hash : Seed₂ → (Fin m → F) → Output}
    (hhash : IsTwoUniversal (PMF.uniformOfFintype Seed₂) hash) :
    IsStrongExtractor (guvHashExtractor E h m hash) (Real.logb 2 K)
      ((pvError F E.natDegree h m : ℝ) +
        Real.sqrt (Fintype.card Output * 2 ^ (-Real.logb 2 K)) / 2) :=
  (isStrongCondenser_pvEval hE hn hK₁ hK₂ hhq).comp_isStrongExtractor
    (hhash.isStrongExtractor (Real.logb 2 K))

/-- **Entropy-loss form of `guvHashExtractor`.** If `log₂ |Output| + 2 log₂ (1 / δ) ≤ log₂ K`,
the error is at most `pvError + δ / 2`. -/
theorem isStrongExtractor_guvHashExtractor_of_entropy_loss [Field F] [Fintype F] [Fintype Seed₂]
    [Nonempty Seed₂] [Fintype Output] [Nonempty Output] {E : F[X]} (hE : Irreducible E)
    (hn : 2 ≤ E.natDegree) {h m K : ℕ} (hK₁ : 1 ≤ K) (hK₂ : K ≤ h ^ m)
    (hhq : h ≤ Fintype.card F) {hash : Seed₂ → (Fin m → F) → Output}
    (hhash : IsTwoUniversal (PMF.uniformOfFintype Seed₂) hash)
    {δ : ℝ} (hδ : 0 < δ)
    (hentropy : Real.logb 2 (Fintype.card Output) + 2 * Real.logb 2 δ⁻¹ ≤ Real.logb 2 K) :
    IsStrongExtractor (guvHashExtractor E h m hash) (Real.logb 2 K)
      ((pvError F E.natDegree h m : ℝ) + δ / 2) :=
  (isStrongCondenser_pvEval hE hn hK₁ hK₂ hhq).comp_isStrongExtractor
    (hhash.isStrongExtractor_of_logb_le hδ hentropy)

/-- **Explicit GUV–Toeplitz strong seeded extractor.** Condenses `Fin E.natDegree → F` to
`Fin m → F` via `pvEval E h m` and extracts `Fin ℓ → F` via the Toeplitz hash family
`Cslib.Probability.toeplitzHash`. Its seed has `m + 2 ℓ` field elements (for `1 ≤ m + ℓ`),
independent of the input dimension `E.natDegree`. -/
@[expose] noncomputable def guvToeplitzExtractor [Field F] (E : F[X]) (h m ℓ : ℕ) :
    (Fin E.natDegree → F) → F × ((Fin (ℓ + m - 1) → F) × (Fin ℓ → F)) → Fin ℓ → F :=
  guvHashExtractor E h m (toeplitzHash (F := F) (m := ℓ) (n := m))

/-- The seed space of `guvToeplitzExtractor` has size `|F| ^ (m + 2 * ℓ)` whenever `1 ≤ m + ℓ`,
completely independent of the input dimension `E.natDegree`. -/
theorem card_guvToeplitzExtractor_seed [Fintype F] (m ℓ : ℕ) (hmℓ : 1 ≤ m + ℓ) :
    Fintype.card (F × ((Fin (ℓ + m - 1) → F) × (Fin ℓ → F))) =
      Fintype.card F ^ (m + 2 * ℓ) := by
  rw [Fintype.card_prod, card_toeplitzHash_seed, ← pow_succ']
  congr 1
  omega

/-- **Strong seeded extractor bound for `guvToeplitzExtractor` (integer min-entropy `k`).**
For any `k : ℕ` with `2 ^ k ≤ h ^ m`, `guvToeplitzExtractor E h m ℓ` is a strong seeded
`(k, (n - 1) m (h - 1) / |F| + √(|F|^ℓ · 2⁻ᵏ) / 2)`-extractor. -/
theorem isStrongExtractor_guvToeplitzExtractor [Field F] [Fintype F] {E : F[X]}
    (hE : Irreducible E) (hn : 2 ≤ E.natDegree) {h m ℓ k : ℕ} (hk : 2 ^ k ≤ h ^ m)
    (hhq : h ≤ Fintype.card F) :
    IsStrongExtractor (guvToeplitzExtractor E h m ℓ) (k : ℝ)
      ((pvError F E.natDegree h m : ℝ) +
        Real.sqrt ((Fintype.card F : ℝ) ^ ℓ * 2 ^ (-(k : ℝ))) / 2) := by
  have htwo : IsTwoUniversal
      (PMF.uniformOfFintype ((Fin (ℓ + m - 1) → F) × (Fin ℓ → F)))
      (toeplitzHash (F := F) (m := ℓ) (n := m)) := by
    let := Classical.decEq F
    exact (isPairwiseIndependentHash_toeplitzHash (F := F) (m := ℓ) (n := m)).isTwoUniversal
  have hcard : (Fintype.card (Fin ℓ → F) : ℝ) = (Fintype.card F : ℝ) ^ ℓ := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have h := (isStrongCondenser_pvEval_nat hE hn hk hhq).comp_isStrongExtractor
    (htwo.isStrongExtractor (k : ℝ))
  rw [hcard] at h
  exact h

/-- **Entropy-loss trade-off for `guvToeplitzExtractor`.** Whenever `2 ^ k ≤ h ^ m` and
`ℓ log₂ |F| + 2 log₂ (1 / δ) ≤ k`, `guvToeplitzExtractor E h m ℓ` is a strong
`(k, (n - 1) m (h - 1) / |F| + δ / 2)`-extractor with seed length `(m + 2 ℓ) log₂ |F|` bits. -/
theorem isStrongExtractor_guvToeplitzExtractor_of_entropy_loss [Field F] [Fintype F] {E : F[X]}
    (hE : Irreducible E) (hn : 2 ≤ E.natDegree) {h m ℓ k : ℕ} (hk : 2 ^ k ≤ h ^ m)
    (hhq : h ≤ Fintype.card F) {δ : ℝ} (hδ : 0 < δ)
    (hentropy : (ℓ : ℝ) * Real.logb 2 (Fintype.card F) + 2 * Real.logb 2 δ⁻¹ ≤ (k : ℝ)) :
    IsStrongExtractor (guvToeplitzExtractor E h m ℓ) (k : ℝ)
      ((pvError F E.natDegree h m : ℝ) + δ / 2) := by
  refine (isStrongExtractor_guvToeplitzExtractor hE hn hk hhq).mono le_rfl ?_
  have hqpos : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
  have hpow : (2 : ℝ) ^ ((ℓ : ℝ) * Real.logb 2 (Fintype.card F) + 2 * Real.logb 2 δ⁻¹) =
      (Fintype.card F : ℝ) ^ ℓ * δ⁻¹ * δ⁻¹ := by
    rw [Real.rpow_add two_pos, mul_comm (ℓ : ℝ), Real.rpow_mul zero_le_two, two_mul,
      Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) hqpos,
      Real.rpow_logb two_pos (by norm_num) (inv_pos.mpr hδ),
      Real.rpow_natCast, mul_assoc]
  have hmass : (Fintype.card F : ℝ) ^ ℓ * 2 ^ (-(k : ℝ)) ≤ δ ^ 2 := by
    calc
      (Fintype.card F : ℝ) ^ ℓ * 2 ^ (-(k : ℝ))
        ≤ (Fintype.card F : ℝ) ^ ℓ *
            2 ^ (-((ℓ : ℝ) * Real.logb 2 (Fintype.card F) + 2 * Real.logb 2 δ⁻¹)) := by
          gcongr
          norm_num
      _ = δ ^ 2 := by
          rw [Real.rpow_neg zero_le_two, hpow]
          have hqpow : (Fintype.card F : ℝ) ^ ℓ ≠ 0 := (pow_pos hqpos ℓ).ne'
          field_simp
  have hsqrt : Real.sqrt ((Fintype.card F : ℝ) ^ ℓ * 2 ^ (-(k : ℝ))) ≤ δ :=
    (Real.sqrt_le_sqrt hmass).trans_eq (Real.sqrt_sq hδ.le)
  linarith

/-- Every finite field admits an irreducible polynomial of every positive degree `n`. -/
theorem exists_irreducible_natDegree_eq [Field F] [Finite F] {n : ℕ} (hn : n ≠ 0) :
    ∃ E : F[X], Irreducible E ∧ E.natDegree = n := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨p, _⟩ := CharP.exists F
  have : Fact (Nat.Prime p) := ⟨CharP.char_is_prime F p⟩
  obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_top F (FiniteField.Extension F p n)
  have hint : IsIntegral F α := .of_finite _ α
  refine ⟨minpoly F α, minpoly.irreducible hint, ?_⟩
  rw [← IntermediateField.adjoin.finrank hint, hα, IntermediateField.finrank_top',
    FiniteField.finrank_extension]

/-- **General parameter trade-off for GUV strong seeded extractors over any finite field.**
For any finite field `F`, input dimension `n ≥ 2`, condensation parameters `h ≤ |F|` and `m`,
output dimension `ℓ` (`1 ≤ m + ℓ`), and target min-entropy `k` with `2 ^ k ≤ h ^ m`, there
exists a strong seeded extractor `ext : (Fin n → F) → Seed → (Fin ℓ → F)` with seed size
`|F| ^ (m + 2 * ℓ)` (independent of `n`) and statistical error at most
`(n - 1) * m * (h - 1) / |F| + √(|F|^ℓ · 2⁻ᵏ) / 2`. -/
theorem exists_guvStrongExtractor_tradeoff [Field F] [Fintype F] {n h m ℓ k : ℕ} (hn : 2 ≤ n)
    (hmℓ : 1 ≤ m + ℓ) (hk : 2 ^ k ≤ h ^ m) (hhq : h ≤ Fintype.card F) :
    ∃ ext : (Fin n → F) → F × ((Fin (ℓ + m - 1) → F) × (Fin ℓ → F)) → Fin ℓ → F,
      Fintype.card (F × ((Fin (ℓ + m - 1) → F) × (Fin ℓ → F))) = Fintype.card F ^ (m + 2 * ℓ) ∧
      IsStrongExtractor ext (k : ℝ)
        ((((n - 1) * m * (h - 1) : ℕ) : ℝ) / Fintype.card F +
          Real.sqrt ((Fintype.card F : ℝ) ^ ℓ * 2 ^ (-(k : ℝ))) / 2) := by
  obtain ⟨E, hE, hdeg⟩ := exists_irreducible_natDegree_eq (F := F) (by omega : n ≠ 0)
  subst hdeg
  exact ⟨guvToeplitzExtractor E h m ℓ, card_guvToeplitzExtractor_seed (F := F) m ℓ hmℓ,
    isStrongExtractor_guvToeplitzExtractor hE hn hk hhq⟩

end GUVExtractor

/-! ### Concrete non-vacuity instances over explicit finite fields -/

section ConcreteExamples

private theorem zmod31_three_pow_ten : (3 : ZMod 31) ^ 10 = 25 := by decide
private theorem zmod31_25_ne_one : (25 : ZMod 31) ≠ 1 := by decide
private theorem zmod31_three_ne_zero : (3 : ZMod 31) ≠ 0 := by decide

/-- The explicit cubic polynomial `X ^ 3 - 3` over `ZMod 31` is irreducible: `3` is not a cube
in `ZMod 31` because `3 ^ 10 = 25 ≠ 1`. -/
theorem irreducible_X_cube_sub_three_zmod31 :
    Irreducible ((X : (ZMod 31)[X]) ^ 3 - C 3) := by
  have : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  have hdeg : ((X : (ZMod 31)[X]) ^ 3 - C 3).natDegree = 3 := by
    compute_degree!
  have hnoroot : ∀ a : ZMod 31, ((X : (ZMod 31)[X]) ^ 3 - C 3).eval a ≠ 0 := by
    intro a ha
    simp only [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at ha
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num)] at ha
      exact zmod31_three_ne_zero ha.symm
    have hfermat : a ^ 30 = 1 := ZMod.pow_card_sub_one_eq_one ha0
    have hpow : (3 : ZMod 31) ^ 10 = 1 := by
      calc
        (3 : ZMod 31) ^ 10 = (a ^ 3) ^ 10 := by rw [ha]
        _ = a ^ 30 := by rw [← pow_mul]
        _ = 1 := hfermat
    rw [zmod31_three_pow_ten] at hpow
    exact zmod31_25_ne_one hpow
  have hmonic : ((X : (ZMod 31)[X]) ^ 3 - C 3).Monic := by
    apply Monic.sub_of_left (monic_X_pow 3)
    rw [degree_C zmod31_three_ne_zero, degree_X_pow]
    exact_mod_cast (by omega : 0 < 3)
  rw [irreducible_iff]
  refine ⟨fun hu => ?_, fun p q hpq => ?_⟩
  · have := natDegree_eq_zero_of_isUnit hu
    omega
  · have hp0 : p ≠ 0 := fun h => hmonic.ne_zero (by rw [hpq, h, zero_mul])
    have hq0 : q ≠ 0 := fun h => hmonic.ne_zero (by rw [hpq, h, mul_zero])
    have hsum : p.natDegree + q.natDegree = 3 := by
      rw [← natDegree_mul hp0 hq0, ← hpq, hdeg]
    by_cases hp1 : p.natDegree = 0
    · exact Or.inl (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hp0, hp1]; rfl))
    by_cases hq1 : q.natDegree = 0
    · exact Or.inr (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hq0, hq1]; rfl))
    have hlin : p.natDegree = 1 ∨ q.natDegree = 1 := by omega
    exfalso
    rcases hlin with h1 | h1
    · obtain ⟨a, ha⟩ :=
        Polynomial.exists_root_of_degree_eq_one (by rw [degree_eq_natDegree hp0, h1]; rfl)
      exact hnoroot a (by rw [hpq, eval_mul, ha, zero_mul])
    · obtain ⟨a, ha⟩ :=
        Polynomial.exists_root_of_degree_eq_one (by rw [degree_eq_natDegree hq0, h1]; rfl)
      exact hnoroot a (by rw [hpq, eval_mul, ha, mul_zero])

/-- **Concrete unbalanced expander and strong lossless condenser over `ZMod 31`.**
With `E = X ^ 3 - 3`, `h = 3`, `m = 2`, `pvEval E 3 2` compresses `(ZMod 31)^3` to `(ZMod 31)^2`,
expands every set of size `≤ 9` by factor `23` (with at least `15` unique neighbors per vertex),
and is a strong lossless `(3, 3, 8 / 31)`-condenser. -/
theorem isStrongCondenser_pvEval_zmod31 :
    letI : Fact (Nat.Prime 31) := ⟨by norm_num⟩
    let E : (ZMod 31)[X] := X ^ 3 - C 3
    IsVertexExpander (pvGraph E 3 2) 9 23 ∧
      IsStrongCondenser (pvEval E 3 2) 3 3 ⟨(8 : ℝ) / 31, by positivity⟩ := by
  have : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  let E : (ZMod 31)[X] := X ^ 3 - C 3
  have hE : Irreducible E := irreducible_X_cube_sub_three_zmod31
  have hdeg : E.natDegree = 3 := by
    dsimp [E]
    compute_degree!
  refine ⟨?_, ?_⟩
  · have hexp := isVertexExpander_pvGraph hE (by omega) 3 2
    have hα : (Fintype.card (ZMod 31) : ℝ) - ((E.natDegree - 1) * 2 * (3 - 1) : ℕ) = 23 := by
      rw [hdeg, ZMod.card]
      norm_num
    have hcap : (3 : ℕ) ^ 2 = 9 := by norm_num
    rw [hα, hcap] at hexp
    exact hexp
  · have hcond := isStrongCondenser_pvEval_nat hE (by omega)
      (h := 3) (m := 2) (k := 3) (by norm_num) (by rw [ZMod.card]; norm_num)
    have herr : pvError (ZMod 31) E.natDegree 3 2 = ⟨(8 : ℝ) / 31, by positivity⟩ := by
      ext
      simp only [pvError, hdeg, ZMod.card]
      norm_num
    simpa only [herr, Nat.cast_ofNat] using hcond

/-- **Concrete strong seeded extractor over `ZMod ` with seed shorter than input and error
strictly below `1 / 2`.** For input dimension `n = 6`, condensation `m = 3`, `h = 25`, output
dimension `ℓ = 1`, and min-entropy `k = 13`, there exists a strong seeded `(13, 9 / 20)`-extractor
mapping `^6` to `ZMod ` whose seed space has size `^5 < ^6`.
-/
theorem exists_concrete_guvToeplitzExtractor_zmod2017 :
    ∃ ext : (Fin 6 → ZMod 2017) →
        ZMod 2017 × ((Fin (1 + 3 - 1) → ZMod 2017) × (Fin 1 → ZMod 2017)) → Fin 1 → ZMod 2017,
      Fintype.card (ZMod 2017 × ((Fin (1 + 3 - 1) → ZMod 2017) × (Fin 1 → ZMod 2017))) =
          2017 ^ 5 ∧
      IsStrongExtractor ext 13 (9 / 20) := by
  have : Fact (Nat.Prime 2017) := ⟨by norm_num⟩
  obtain ⟨ext, hseed, hext⟩ := exists_guvStrongExtractor_tradeoff (F := ZMod 2017)
    (n := 6) (h := 25) (m := 3) (ℓ := 1) (k := 13)
    (by omega) (by omega) (by norm_num) (by rw [ZMod.card]; norm_num)
  refine ⟨ext, ?_, hext.mono le_rfl ?_⟩
  · simpa only [ZMod.card] using hseed
  · rw [ZMod.card]
    have hsqrt : Real.sqrt ((2017 : ℝ) ^ 1 * (2 : ℝ) ^ (-(13 : ℝ))) ≤ 1 / 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      rw [pow_one, Real.rpow_neg zero_le_two]
      norm_num
    have h1 : ((((6 - 1) * 3 * (25 - 1) : ℕ) : ℝ) / (2017 : ℝ)) ≤ 1 / 5 := by norm_num
    linarith

end ConcreteExamples

end Cslib.Computability.Derandomization
