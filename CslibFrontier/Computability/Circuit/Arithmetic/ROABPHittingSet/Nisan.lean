/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.ROABP
public import CslibFrontier.Foundations.Data.MvPolynomial.SplitRank
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Read-once oblivious algebraic branching programs, Nisan's theorem, and hitting sets

A layered *read-once oblivious algebraic branching program* (`ROABP`) in `n` variables over a
commutative semiring `F` reads the variables in a permutation order `π : Equiv.Perm (Fin n)` via
`n` matrix layers `M_k(X_{π k})` of univariate polynomials of dimensions
`width k × width (k + 1)`, with a single source (`width 0 = 1`) and a single sink
(`width n = 1`). Its computed polynomial is the unique entry of the layered matrix product
`∏ k, M_k(X_{π k})`.

For any cut `k : Fin (n + 1)` along `π`, the *prefix-suffix coefficient matrix* `cutMatrix π k δ f`
has rows indexed by monomials in `{π 0, …, π (k - 1)}` of individual degree at most `δ`, columns
indexed by monomials in `{π k, …, π (n - 1)}` of individual degree at most `δ`, and entry `(u, v)`
equal to `f.coeff (u + v)`. Over any field `F`, its rank stabilizes for every `δ` bounding the
individual degrees of `f` to `cutRank π k f`, the dimension of the prefix row space
`cutRowSpace π k f`.

## Main definitions

* `Cslib.Circuits.Arithmetic.ROABP`: layered read-once oblivious algebraic branching programs.
* `Cslib.Circuits.Arithmetic.ROABP.prefixProd`, `ROABP.suffixProd`, `ROABP.polynomial`,
  `ROABP.maxWidth`, `ROABP.size`.
* `Cslib.Circuits.Arithmetic.prefixVars`, `Cslib.Circuits.Arithmetic.suffixVars`,
  `Cslib.Circuits.Arithmetic.boundedMonomials`.
* `Cslib.Circuits.Arithmetic.cutMatrix`, `Cslib.Circuits.Arithmetic.cutRow`,
  `Cslib.Circuits.Arithmetic.cutRowSpace`, `Cslib.Circuits.Arithmetic.cutRank`.

## Main results

* `Cslib.Circuits.Arithmetic.rank_cutMatrix_eq_cutRank`: `rank (cutMatrix π k δ f) = cutRank π k f`
  whenever `δ` bounds all individual degrees of `f`.
* `Cslib.Circuits.Arithmetic.splitRankLE_iff_cutRank_le`: exact equivalence between
  `MvPolynomial.SplitRankLE` across `prefixVars π k` and `cutRank π k f ≤ w`.
* `Cslib.Circuits.Arithmetic.ROABP.cutRank_le_width`,
  `Cslib.Circuits.Arithmetic.ROABP.exists_width_eq_cutRank`,
  `Cslib.Circuits.Arithmetic.isLeast_roabp_width`,
  `Cslib.Circuits.Arithmetic.isLeast_roabp_width_eq_rank_cutMatrix`: Nisan's width-rank
  characterization equating the minimal `ROABP` width at cut `k` to the rank of the prefix-suffix
  coefficient matrix.
* `Cslib.Circuits.Arithmetic.isLeast_roabp_maxWidth`,
  `Cslib.Circuits.Arithmetic.isLeast_roabp_size`,
  `Cslib.Circuits.Arithmetic.isAnyOrderROABP_iff_forall_cutRank_le`: exact characterizations of
  minimal maximum width, minimal vertex size, and any-order `ROABP` width.
-/

public section

open scoped Polynomial

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial

/-! ### Layered read-once oblivious algebraic branching programs -/

section ROABPDef

/-- A layered read-once oblivious algebraic branching program (`ROABP`) in `n` variables over `F`:
it reads the variables in permutation order `order`, has `width k` vertices in layer `k`
(`0 ≤ k ≤ n`) with a single source (`width 0 = 1`) and single sink (`width n = 1`), and labels
edges from layer `k` to layer `k + 1` by univariate polynomials in `X (order k)`. -/
structure ROABP (F : Type*) [CommSemiring F] (n : ℕ) where
  /-- The variable reading order: layer `k` reads variable `X (order k)`. -/
  order : Equiv.Perm (Fin n)
  /-- The number of vertices in each layer `0, …, n`. -/
  width : Fin (n + 1) → ℕ
  /-- There is a single source vertex in layer `0`. -/
  width_zero : width 0 = 1
  /-- There is a single sink vertex in layer `n`. -/
  width_last : width (Fin.last n) = 1
  /-- The `width k × width (k + 1)` matrix of univariate polynomials at layer `k`. -/
  layer : (k : Fin n) → Matrix (Fin (width k.castSucc)) (Fin (width k.succ)) F[X]

namespace ROABP

variable {F : Type*} [CommSemiring F] {n : ℕ} (P : ROABP F n)

/-- The unique source vertex at layer `0`. -/
@[expose] def source : Fin (P.width 0) :=
  ⟨0, by rw [P.width_zero]; exact Nat.zero_lt_one⟩

/-- The unique sink vertex at layer `n`. -/
@[expose] def sink : Fin (P.width (Fin.last n)) :=
  ⟨0, by rw [P.width_last]; exact Nat.zero_lt_one⟩

theorem eq_source (i : Fin (P.width 0)) : i = P.source :=
  Fin.ext (Nat.lt_one_iff.mp (i.isLt.trans_eq P.width_zero))

theorem eq_sink (j : Fin (P.width (Fin.last n))) : j = P.sink :=
  Fin.ext (Nat.lt_one_iff.mp (j.isLt.trans_eq P.width_last))

/-- The maximum layer width across all cuts `0, …, n`. -/
@[expose] def maxWidth : ℕ :=
  Finset.univ.sup P.width

/-- The total number of vertices across all layers `0, …, n`. -/
@[expose] def size : ℕ :=
  ∑ k : Fin (n + 1), P.width k

theorem width_le_maxWidth (k : Fin (n + 1)) : P.width k ≤ P.maxWidth :=
  Finset.le_sup (f := P.width) (Finset.mem_univ k)

theorem one_le_maxWidth : 1 ≤ P.maxWidth :=
  P.width_zero ▸ P.width_le_maxWidth 0

theorem width_le_size (k : Fin (n + 1)) : P.width k ≤ P.size :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)

/-- Layer `k` evaluated as a matrix of multivariate polynomials in `X (P.order k)`. -/
@[expose] noncomputable def evalLayer (k : Fin n) :
    Matrix (Fin (P.width k.castSucc)) (Fin (P.width k.succ)) (MvPolynomial (Fin n) F) :=
  (P.layer k).map (Polynomial.aeval (X (P.order k) : MvPolynomial (Fin n) F))

/-- The prefix matrix product `M_0(X_{π 0}) * ⋯ * M_{k - 1}(X_{π (k - 1)})`. -/
noncomputable def prefixProd :
    (k : Fin (n + 1)) → Matrix (Fin (P.width 0)) (Fin (P.width k)) (MvPolynomial (Fin n) F) :=
  Fin.induction
    (1 : Matrix (Fin (P.width 0)) (Fin (P.width 0)) (MvPolynomial (Fin n) F))
    fun k ih => ih * P.evalLayer k

/-- The suffix matrix product `M_k(X_{π k}) * ⋯ * M_{n - 1}(X_{π (n - 1)})`. -/
noncomputable def suffixProd :
    (k : Fin (n + 1)) → Matrix (Fin (P.width k)) (Fin (P.width (Fin.last n)))
      (MvPolynomial (Fin n) F) :=
  Fin.reverseInduction
    (1 : Matrix (Fin (P.width (Fin.last n))) (Fin (P.width (Fin.last n)))
      (MvPolynomial (Fin n) F))
    fun k ih => P.evalLayer k * ih

@[simp] theorem prefixProd_zero : P.prefixProd 0 = 1 :=
  Fin.induction_zero _ _

@[simp] theorem prefixProd_succ (k : Fin n) :
    P.prefixProd k.succ = P.prefixProd k.castSucc * P.evalLayer k :=
  Fin.induction_succ _ _ k

@[simp] theorem suffixProd_last : P.suffixProd (Fin.last n) = 1 :=
  Fin.reverseInduction_last

@[simp] theorem suffixProd_castSucc (k : Fin n) :
    P.suffixProd k.castSucc = P.evalLayer k * P.suffixProd k.succ :=
  Fin.reverseInduction_castSucc k

/-- Splitting the layered product at any cut `k`: `prefixProd k * suffixProd k` equals the full
layered matrix product `prefixProd (Fin.last n)`. -/
theorem prefixProd_mul_suffixProd (k : Fin (n + 1)) :
    P.prefixProd k * P.suffixProd k = P.prefixProd (Fin.last n) := by
  induction k using Fin.reverseInduction with
  | last => rw [suffixProd_last, Matrix.mul_one]
  | cast k ih =>
    rw [suffixProd_castSucc, ← Matrix.mul_assoc, ← prefixProd_succ, ih]

/-- The polynomial computed by the `ROABP`: the unique `(source, sink)` entry of the layered
matrix product `∏ k, M_k(X_{order k})`. -/
@[expose] noncomputable def polynomial : MvPolynomial (Fin n) F :=
  P.prefixProd (Fin.last n) P.source P.sink

/-- Cut decomposition of `P.polynomial` at layer `k`. -/
theorem polynomial_eq_sum_cut (k : Fin (n + 1)) :
    P.polynomial = ∑ r : Fin (P.width k), P.prefixProd k P.source r * P.suffixProd k r P.sink := by
  rw [polynomial, ← P.prefixProd_mul_suffixProd k, Matrix.mul_apply]

/-- The prefix matrix product evaluated at a scalar point `a : Fin n → F`. -/
noncomputable def evalPrefixProd (a : Fin n → F) :
    (k : Fin (n + 1)) → Matrix (Fin (P.width 0)) (Fin (P.width k)) F :=
  Fin.induction (1 : Matrix (Fin (P.width 0)) (Fin (P.width 0)) F)
    fun k ih => ih * (P.layer k).map (Polynomial.eval (a (P.order k)))

@[simp] theorem evalPrefixProd_zero (a : Fin n → F) : P.evalPrefixProd a 0 = 1 :=
  Fin.induction_zero _ _

@[simp] theorem evalPrefixProd_succ (a : Fin n → F) (k : Fin n) :
    P.evalPrefixProd a k.succ =
      P.evalPrefixProd a k.castSucc * (P.layer k).map (Polynomial.eval (a (P.order k))) :=
  Fin.induction_succ _ _ k

theorem map_eval_prefixProd (a : Fin n → F) (k : Fin (n + 1)) :
    (P.prefixProd k).map (eval a) = P.evalPrefixProd a k := by
  induction k using Fin.induction with
  | zero =>
    ext i j
    simp [Matrix.one_apply]
  | succ k ih =>
    rw [prefixProd_succ, evalPrefixProd_succ, ← ih]
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, evalLayer]
    refine Finset.sum_congr rfl fun r _ => congrArg (_ * ·) ?_
    have hC : (eval a).comp C = RingHom.id F := RingHom.ext fun c => eval_C c
    simp [Polynomial.aeval_def, Polynomial.hom_eval₂, hC, Polynomial.eval₂_id]

/-- Evaluating the polynomial computed by an `ROABP` at `a` equals the `(source, sink)` entry of
the product of the scalar evaluated layer matrices. -/
theorem eval_polynomial (a : Fin n → F) :
    eval a P.polynomial = P.evalPrefixProd a (Fin.last n) P.source P.sink := by
  rw [polynomial, ← Matrix.map_apply (f := eval a), P.map_eval_prefixProd]

end ROABP

end ROABPDef

/-! ### Prefix-suffix variable partitions and bounded monomials -/

section PrefixSuffix

variable {F : Type*} {n : ℕ}

/-- The first `k` variables read under permutation order `π`. -/
@[expose] def prefixVars (π : Equiv.Perm (Fin n)) (k : Fin (n + 1)) : Finset (Fin n) :=
  Finset.univ.filter fun i => (π.symm i : ℕ) < (k : ℕ)

/-- The remaining `n - k` variables read from cut `k` onward under permutation order `π`. -/
@[expose] def suffixVars (π : Equiv.Perm (Fin n)) (k : Fin (n + 1)) : Finset (Fin n) :=
  Finset.univ.filter fun i => (k : ℕ) ≤ (π.symm i : ℕ)

theorem mem_prefixVars {π : Equiv.Perm (Fin n)} {k : Fin (n + 1)} {i : Fin n} :
    i ∈ prefixVars π k ↔ (π.symm i : ℕ) < (k : ℕ) := by
  simp [prefixVars]

theorem mem_suffixVars {π : Equiv.Perm (Fin n)} {k : Fin (n + 1)} {i : Fin n} :
    i ∈ suffixVars π k ↔ (k : ℕ) ≤ (π.symm i : ℕ) := by
  simp [suffixVars]

theorem suffixVars_eq_compl (π : Equiv.Perm (Fin n)) (k : Fin (n + 1)) :
    suffixVars π k = (prefixVars π k)ᶜ := by
  ext i
  simp [mem_prefixVars, mem_suffixVars]

theorem disjoint_prefixVars_suffixVars (π : Equiv.Perm (Fin n)) (k : Fin (n + 1)) :
    Disjoint (prefixVars π k) (suffixVars π k) := by
  rw [suffixVars_eq_compl]
  exact disjoint_compl_right

@[simp] theorem prefixVars_zero (π : Equiv.Perm (Fin n)) : prefixVars π 0 = ∅ := by
  ext i
  simp [mem_prefixVars]

@[simp] theorem suffixVars_zero (π : Equiv.Perm (Fin n)) : suffixVars π 0 = Finset.univ := by
  ext i
  simp [mem_suffixVars]

@[simp] theorem prefixVars_last (π : Equiv.Perm (Fin n)) :
    prefixVars π (Fin.last n) = Finset.univ := by
  ext i
  simp [mem_prefixVars, (π.symm i).isLt]

@[simp] theorem suffixVars_last (π : Equiv.Perm (Fin n)) :
    suffixVars π (Fin.last n) = ∅ := by
  ext i
  simp [mem_suffixVars, Nat.not_le.mpr (π.symm i).isLt]

theorem prefixVars_succ (π : Equiv.Perm (Fin n)) (k : Fin n) :
    prefixVars π k.succ = insert (π k) (prefixVars π k.castSucc) := by
  ext i
  simp only [mem_prefixVars, mem_insert, Fin.val_succ, Fin.val_castSucc]
  constructor
  · intro hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact Or.inr hlt
    · exact Or.inl (by simpa using congrArg π (Fin.ext heq))
  · rintro (rfl | hlt)
    · simp
    · exact Nat.lt_succ_of_lt hlt

theorem order_notMem_prefixVars (π : Equiv.Perm (Fin n)) (k : Fin n) :
    π k ∉ prefixVars π k.castSucc := by
  simp [mem_prefixVars]

theorem suffixVars_castSucc (π : Equiv.Perm (Fin n)) (k : Fin n) :
    suffixVars π k.castSucc = insert (π k) (suffixVars π k.succ) := by
  ext i
  simp only [mem_suffixVars, mem_insert, Fin.val_succ, Fin.val_castSucc]
  constructor
  · intro hi
    rcases lt_or_eq_of_le hi with hlt | heq
    · exact Or.inr hlt
    · exact Or.inl (by simpa using (congrArg π (Fin.ext heq)).symm)
  · rintro (rfl | hlt)
    · simp
    · exact Nat.le_of_succ_le hlt

theorem order_notMem_suffixVars_succ (π : Equiv.Perm (Fin n)) (k : Fin n) :
    π k ∉ suffixVars π k.succ := by
  simp [mem_suffixVars]

/-- Exponent vectors supported in `S` with every individual degree at most `δ`. -/
noncomputable def boundedMonomials (S : Finset (Fin n)) (δ : ℕ) : Finset (Fin n →₀ ℕ) := by
  classical
  exact (Fintype.piFinset fun i : Fin n => if i ∈ S then range (δ + 1) else {0}).map
    Finsupp.equivFunOnFinite.symm.toEmbedding

theorem mem_boundedMonomials {S : Finset (Fin n)} {δ : ℕ} {m : Fin n →₀ ℕ} :
    m ∈ boundedMonomials S δ ↔ (∀ i, m i ≤ δ) ∧ ∀ i ∉ S, m i = 0 := by
  classical
  simp only [boundedMonomials, mem_map_equiv, Fintype.mem_piFinset, Equiv.symm_symm,
    Finsupp.equivFunOnFinite_apply]
  refine ⟨fun h => ⟨fun i => ?_,
    fun i hi => by simpa only [hi, ↓reduceIte, mem_singleton] using h i⟩, fun h i => ?_⟩
  · have hi := h i
    split_ifs at hi
    · exact Nat.lt_succ_iff.mp (mem_range.mp hi)
    · rw [mem_singleton.mp hi]
      exact Nat.zero_le δ
  · split_ifs with hS
    · exact mem_range.mpr (Nat.lt_succ_of_le (h.1 i))
    · exact mem_singleton.mpr (h.2 i hS)

theorem zero_mem_boundedMonomials (S : Finset (Fin n)) (δ : ℕ) :
    (0 : Fin n →₀ ℕ) ∈ boundedMonomials S δ :=
  mem_boundedMonomials.mpr ⟨fun _ => Nat.zero_le _, fun _ _ => rfl⟩

/-- The coefficient of `u + v` in the product `p * q` of polynomials supported on disjoint
variable sets `S` and `Sᶜ` is `p.coeff u * q.coeff v`. -/
theorem coeff_mul_add_of_mem_supported [CommSemiring F] {S : Finset (Fin n)}
    {p q : MvPolynomial (Fin n) F} (hp : p ∈ supported F (S : Set (Fin n)))
    (hq : q ∈ supported F ((S : Set (Fin n))ᶜ)) {u v : Fin n →₀ ℕ}
    (hu : ∀ i ∉ S, u i = 0) (hv : ∀ i ∈ S, v i = 0) :
    (p * q).coeff (u + v) = p.coeff u * q.coeff v := by
  have hp0 : ∀ a : Fin n →₀ ℕ, (∃ i ∉ S, a i ≠ 0) → p.coeff a = 0 := by
    rintro a ⟨i, hi, hai⟩
    by_contra hne
    exact hi (mem_coe.mp (mem_supported.mp hp (mem_coe.mpr
      ((mem_vars_iff_mem_support i).mpr ⟨a, mem_support_iff.mpr hne,
        Finsupp.mem_support_iff.mpr hai⟩))))
  have hq0 : ∀ b : Fin n →₀ ℕ, (∃ i ∈ S, b i ≠ 0) → q.coeff b = 0 := by
    rintro b ⟨i, hi, hbi⟩
    by_contra hne
    exact mem_supported.mp hq (mem_coe.mpr ((mem_vars_iff_mem_support i).mpr
      ⟨b, mem_support_iff.mpr hne, Finsupp.mem_support_iff.mpr hbi⟩)) (mem_coe.mpr hi)
  rw [coeff_mul]
  refine Finset.sum_eq_single_of_mem (u, v) (Finset.mem_antidiagonal.mpr rfl) ?_
  rintro ⟨a, b⟩ hab hne
  have hab' : a + b = u + v := Finset.mem_antidiagonal.mp hab
  by_cases ha : ∀ i ∉ S, a i = 0
  · by_cases hb : ∀ i ∈ S, b i = 0
    · exfalso
      apply hne
      have ha_eq : a = u := Finsupp.ext fun i => by
        by_cases hi : i ∈ S
        · have := congrArg (fun m : Fin n →₀ ℕ => m i) hab'
          simp only [Finsupp.add_apply, hb i hi, hv i hi, add_zero] at this
          exact this
        · rw [ha i hi, hu i hi]
      have hb_eq : b = v := Finsupp.ext fun i => by
        by_cases hi : i ∈ S
        · rw [hb i hi, hv i hi]
        · have := congrArg (fun m : Fin n →₀ ℕ => m i) hab'
          simp only [Finsupp.add_apply, ha i hi, hu i hi, zero_add] at this
          exact this
      exact Prod.ext ha_eq hb_eq
    · push Not at hb
      rw [hq0 b hb, mul_zero]
  · push Not at ha
    rw [hp0 a ha, zero_mul]

/-- Variable support of `ROABP.prefixProd` at cut `k`. -/
theorem ROABP.prefixProd_mem_supported [CommSemiring F] (P : ROABP F n) :
    ∀ (k : Fin (n + 1)) (i : Fin (P.width 0)) (j : Fin (P.width k)),
      P.prefixProd k i j ∈ supported F (prefixVars P.order k : Set (Fin n)) := by
  intro k
  induction k using Fin.induction with
  | zero =>
    intro i j
    rw [prefixProd_zero, Matrix.one_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  | succ k ih =>
    intro i j
    rw [prefixProd_succ, Matrix.mul_apply]
    refine sum_mem fun r _ => mul_mem ?_ ?_
    · exact supported_mono (fun x hx => by
        rw [mem_coe, prefixVars_succ]
        exact mem_insert_of_mem (mem_coe.mp hx)) (ih i r)
    · have hX : (X (P.order k) : MvPolynomial (Fin n) F) ∈
          supported F (prefixVars P.order k.succ : Set (Fin n)) :=
        Algebra.subset_adjoin ⟨P.order k,
          by rw [mem_coe, prefixVars_succ]; exact mem_insert_self _ _, rfl⟩
      rw [evalLayer, Matrix.map_apply, ← Subtype.coe_mk (X (P.order k)) hX,
        ← Polynomial.aeval_subalgebra_coe]
      exact Subtype.coe_prop _

/-- Variable support of `ROABP.suffixProd` at cut `k`. -/
theorem ROABP.suffixProd_mem_supported [CommSemiring F] (P : ROABP F n) :
    ∀ (k : Fin (n + 1)) (i : Fin (P.width k)) (j : Fin (P.width (Fin.last n))),
      P.suffixProd k i j ∈ supported F (suffixVars P.order k : Set (Fin n)) := by
  intro k
  induction k using Fin.reverseInduction with
  | last =>
    intro i j
    rw [suffixProd_last, Matrix.one_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  | cast k ih =>
    intro i j
    rw [suffixProd_castSucc, Matrix.mul_apply]
    refine sum_mem fun r _ => mul_mem ?_ ?_
    · have hX : (X (P.order k) : MvPolynomial (Fin n) F) ∈
          supported F (suffixVars P.order k.castSucc : Set (Fin n)) :=
        Algebra.subset_adjoin ⟨P.order k,
          by rw [mem_coe, suffixVars_castSucc]; exact mem_insert_self _ _, rfl⟩
      rw [evalLayer, Matrix.map_apply, ← Subtype.coe_mk (X (P.order k)) hX,
        ← Polynomial.aeval_subalgebra_coe]
      exact Subtype.coe_prop _
    · exact supported_mono (fun x hx => by
        rw [mem_coe, suffixVars_castSucc]
        exact mem_insert_of_mem (mem_coe.mp hx)) (ih r j)

/-- Bridge to `ROABP.lean`: zero-padded square `w × w` layers for an `ROABP` of width at most
`w`. -/
noncomputable def ROABP.toSquareLayer [CommSemiring F] (P : ROABP F n) (w : ℕ) (i : Fin n) :
    Matrix (Fin w) (Fin w) F[X] :=
  Matrix.of fun r c =>
    if h : (r : ℕ) < P.width (P.order.symm i).castSucc ∧ (c : ℕ) < P.width (P.order.symm i).succ
    then P.layer (P.order.symm i) ⟨r, h.1⟩ ⟨c, h.2⟩ else 0

theorem ROABP.natDegree_toSquareLayer_le [CommSemiring F] (P : ROABP F n) {w δ : ℕ}
    (hδ : ∀ k r c, (P.layer k r c).natDegree ≤ δ) (i : Fin n) (r c : Fin w) :
    (P.toSquareLayer w i r c).natDegree ≤ δ := by
  rw [toSquareLayer, Matrix.of_apply]
  split_ifs with h
  · exact hδ _ _ _
  · simp

private theorem sum_dite_mul_fin {R : Type*} [Semiring R] {m w : ℕ} (hm : m ≤ w)
    (f : Fin m → R) (g : Fin w → R) :
    ∑ i : Fin w, (if h : (i : ℕ) < m then f ⟨i, h⟩ else 0) * g i =
      ∑ i : Fin m, f i * g (Fin.castLE hm i) :=
  (Fintype.sum_of_injective (Fin.castLE hm) (Fin.castLE_injective hm) _ _
    (fun i hi => by simp [show ¬(i : ℕ) < m from fun h => hi ⟨⟨i, h⟩, rfl⟩])
    (fun i => by simp)).symm

/-- Every `ROABP` of maximum width at most `w` computes the same polynomial as the uniform-width
square matrix product `roabpProd` of its zero-padded layers. -/
theorem ROABP.polynomial_eq_roabpProd [Field F] (P : ROABP F n) {w : ℕ} (hw : P.maxWidth ≤ w) :
    P.polynomial =
      roabpProd (P.toSquareLayer w) ((List.finRange n).map P.order)
        ⟨0, lt_of_lt_of_le Nat.zero_lt_one (P.one_le_maxWidth.trans hw)⟩
        ⟨0, lt_of_lt_of_le Nat.zero_lt_one (P.one_le_maxWidth.trans hw)⟩ := by
  have hw0 : 0 < w := lt_of_lt_of_le Nat.zero_lt_one (P.one_le_maxWidth.trans hw)
  have hkey : ∀ (k : Fin (n + 1)) (j : Fin w),
      roabpProd (P.toSquareLayer w) (((List.finRange n).take k.val).map P.order) ⟨0, hw0⟩ j =
        if h : (j : ℕ) < P.width k then P.prefixProd k P.source ⟨j, h⟩ else 0 := by
    intro k
    induction k using Fin.induction with
    | zero =>
      intro j
      simp only [Fin.val_zero, List.take_zero, List.map_nil, roabpProd, List.prod_nil,
        Matrix.one_apply, prefixProd_zero]
      by_cases hj : (j : ℕ) < P.width 0
      · have hj0 : (j : ℕ) = 0 := Nat.lt_one_iff.mp (hj.trans_eq P.width_zero)
        have hjeq : (⟨0, hw0⟩ : Fin w) = j := Fin.ext hj0.symm
        have hsrc : P.source = ⟨j, hj⟩ := Fin.ext hj0.symm
        simp [hj, hjeq, hsrc]
      · have hne : (⟨0, hw0⟩ : Fin w) ≠ j := fun h => by
          apply hj
          rw [← h]
          change 0 < P.width 0
          rw [P.width_zero]
          exact Nat.zero_lt_one
        simp [hj, hne]
    | succ k ih =>
      intro j
      have htake : (List.finRange n).take (k.succ : ℕ) = (List.finRange n).take k.val ++ [k] := by
        rw [Fin.val_succ, List.take_succ_eq_append_getElem (by simp), List.getElem_finRange]
        rfl
      have hsplit : roabpProd (P.toSquareLayer w)
            (((List.finRange n).take (k.succ : ℕ)).map P.order) =
          roabpProd (P.toSquareLayer w) (((List.finRange n).take k.val).map P.order) *
            (P.toSquareLayer w (P.order k)).map (Polynomial.aeval (X (P.order k))) := by
        rw [htake, List.map_append, List.map_singleton, roabpProd, List.map_append,
          List.prod_append, List.map_singleton, List.prod_singleton, roabpProd]
      rw [hsplit, Matrix.mul_apply]
      have hsum : ∑ r : Fin w,
          roabpProd (P.toSquareLayer w) (((List.finRange n).take k.val).map P.order) ⟨0, hw0⟩ r *
            (P.toSquareLayer w (P.order k)).map (Polynomial.aeval (X (P.order k))) r j =
          ∑ r : Fin w, (if h : (r : ℕ) < P.width k.castSucc then
            P.prefixProd k.castSucc P.source ⟨r, h⟩ else 0) *
            (P.toSquareLayer w (P.order k)).map (Polynomial.aeval (X (P.order k))) r j :=
        Finset.sum_congr rfl fun r _ => congrArg (· * _) (ih r)
      rw [hsum, sum_dite_mul_fin ((P.width_le_maxWidth k.castSucc).trans hw)]
      by_cases hj : (j : ℕ) < P.width k.succ
      · rw [dite_eq_left hj, prefixProd_succ, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hlayer : (P.toSquareLayer w (P.order k)).map (Polynomial.aeval (X (P.order k)))
            (Fin.castLE ((P.width_le_maxWidth k.castSucc).trans hw) r) j =
            P.evalLayer k r ⟨j, hj⟩ := by
          have h1 : P.toSquareLayer w (P.order k)
              (Fin.castLE ((P.width_le_maxWidth k.castSucc).trans hw) r) j =
              P.layer k r ⟨j, hj⟩ := by
            rw [toSquareLayer, Matrix.of_apply]
            have haux : ∀ (k' : Fin n), k' = k →
                (if h : (Fin.castLE ((P.width_le_maxWidth k.castSucc).trans hw) r : ℕ) <
                    P.width k'.castSucc ∧ (j : ℕ) < P.width k'.succ
                  then P.layer k' ⟨_, h.1⟩ ⟨_, h.2⟩ else 0) =
                (if h : (Fin.castLE ((P.width_le_maxWidth k.castSucc).trans hw) r : ℕ) <
                    P.width k.castSucc ∧ (j : ℕ) < P.width k.succ
                  then P.layer k ⟨_, h.1⟩ ⟨_, h.2⟩ else 0) := by
              rintro _ rfl; rfl
            rw [haux _ (P.order.symm_apply_apply k)]
            simp [r.isLt, hj]
          rw [Matrix.map_apply, h1, evalLayer, Matrix.map_apply]
        rw [hlayer]
      · rw [dite_eq_right hj]
        exact Finset.sum_eq_zero fun r _ => by simp [toSquareLayer, hj]
  have hlast := hkey (Fin.last n) ⟨0, hw0⟩
  have htake_all : (List.finRange n).take (Fin.last n : ℕ) = List.finRange n :=
    List.take_of_length_le (by simp)
  rw [htake_all] at hlast
  have hsink : (0 : ℕ) < P.width (Fin.last n) := by rw [P.width_last]; exact Nat.zero_lt_one
  rw [dite_eq_left hsink] at hlast
  exact hlast.symm

/-- Every `ROABP` of maximum width at most `w` and layer degree at most `δ` witnesses `IsROABP`. -/
theorem ROABP.isROABP [Field F] (P : ROABP F n) {w δ : ℕ} (hw : P.maxWidth ≤ w)
    (hδ : ∀ k r c, (P.layer k r c).natDegree ≤ δ) :
    IsROABP w δ P.polynomial :=
  ⟨(List.finRange n).map P.order, P.toSquareLayer w,
    ⟨0, lt_of_lt_of_le Nat.zero_lt_one (P.one_le_maxWidth.trans hw)⟩,
    ⟨0, lt_of_lt_of_le Nat.zero_lt_one (P.one_le_maxWidth.trans hw)⟩,
    (List.nodup_finRange n).map P.order.injective,
    P.natDegree_toSquareLayer_le hδ,
    P.polynomial_eq_roabpProd hw⟩

end PrefixSuffix

/-! ### Prefix-suffix coefficient matrix and Nisan's width-rank characterization -/

section NisanROABP

variable {F : Type*} [Field F] {n : ℕ}

/-- The prefix-suffix coefficient matrix of `f` at cut `k` along variable order `π`, restricted to
monomials of individual degree at most `δ`. Its `(u, v)` entry is `f.coeff (u + v)`. -/
noncomputable def cutMatrix (π : Equiv.Perm (Fin n)) (k : Fin (n + 1)) (δ : ℕ)
    (f : MvPolynomial (Fin n) F) :
    Matrix (boundedMonomials (prefixVars π k) δ) (boundedMonomials (suffixVars π k) δ) F :=
  Matrix.of fun u v => f.coeff (u.1 + v.1)

@[simp] theorem cutMatrix_apply (π : Equiv.Perm (Fin n)) (k : Fin (n + 1)) (δ : ℕ)
    (f : MvPolynomial (Fin n) F) (u : boundedMonomials (prefixVars π k) δ)
    (v : boundedMonomials (suffixVars π k) δ) :
    cutMatrix π k δ f u v = f.coeff (u.1 + v.1) := by
  simp [cutMatrix]

open scoped Classical in
/-- The row of a prefix monomial `u` in the prefix-suffix coefficient matrix at cut `k`: the
function sending a suffix monomial `v` to `f.coeff (u + v)` and non-suffix monomials to `0`. -/
noncomputable def cutRow (π : Equiv.Perm (Fin n)) (k : Fin (n + 1))
    (f : MvPolynomial (Fin n) F) (u : Fin n →₀ ℕ) : (Fin n →₀ ℕ) → F :=
  fun v => if ∀ i ∉ suffixVars π k, v i = 0 then f.coeff (u + v) else 0

theorem cutRow_apply_of_mem {π : Equiv.Perm (Fin n)} {k : Fin (n + 1)}
    {f : MvPolynomial (Fin n) F} {u v : Fin n →₀ ℕ} (hv : ∀ i ∉ suffixVars π k, v i = 0) :
    cutRow π k f u v = f.coeff (u + v) := by
  rw [cutRow]
  exact ite_eq_left hv

theorem cutRow_apply_of_not_mem {π : Equiv.Perm (Fin n)} {k : Fin (n + 1)}
    {f : MvPolynomial (Fin n) F} {u v : Fin n →₀ ℕ} (hv : ¬∀ i ∉ suffixVars π k, v i = 0) :
    cutRow π k f u v = 0 := by
  rw [cutRow]
  exact ite_eq_right hv

/-- The row space of the prefix-suffix coefficient matrix of `f` at cut `k` along `π`. -/
@[expose] noncomputable def cutRowSpace (π : Equiv.Perm (Fin n)) (k : Fin (n + 1))
    (f : MvPolynomial (Fin n) F) : Submodule F ((Fin n →₀ ℕ) → F) :=
  Submodule.span F (cutRow π k f '' { u : Fin n →₀ ℕ | ∀ i ∉ prefixVars π k, u i = 0 })

/-- The intrinsic prefix-suffix cut rank of `f` at cut `k` along `π`: the dimension of
`cutRowSpace π k f`. -/
@[expose] noncomputable def cutRank (π : Equiv.Perm (Fin n)) (k : Fin (n + 1))
    (f : MvPolynomial (Fin n) F) : ℕ :=
  Module.finrank F (cutRowSpace π k f)

private theorem coeff_eq_zero_of_lt_apply {f : MvPolynomial (Fin n) F} {m : Fin n →₀ ℕ}
    {i : Fin n} (h : f.degreeOf i < m i) : f.coeff m = 0 := by
  by_contra hne
  exact not_le_of_gt h (monomial_le_degreeOf i (mem_support_iff.mpr hne))

private theorem cutRowSpace_eq_span_bounded (π : Equiv.Perm (Fin n)) (k : Fin (n + 1))
    {δ : ℕ} {f : MvPolynomial (Fin n) F} (hδ : ∀ i, f.degreeOf i ≤ δ) :
    cutRowSpace π k f =
      Submodule.span F
        (cutRow π k f '' (boundedMonomials (prefixVars π k) δ : Set (Fin n →₀ ℕ))) := by
  refine le_antisymm ?_
    (Submodule.span_mono (Set.image_mono fun u hu => (mem_boundedMonomials.mp hu).2))
  rw [cutRowSpace, Submodule.span_le]
  rintro _ ⟨u, hu, rfl⟩
  by_cases hle : ∀ i, u i ≤ δ
  · exact Submodule.subset_span ⟨u, mem_coe.mpr (mem_boundedMonomials.mpr ⟨hle, hu⟩), rfl⟩
  · push Not at hle
    obtain ⟨i, hi⟩ := hle
    have hzero : cutRow π k f u = 0 := by
      funext v
      by_cases hv : ∀ j ∉ suffixVars π k, v j = 0
      · rw [cutRow_apply_of_mem hv]
        exact coeff_eq_zero_of_lt_apply
          ((hδ i).trans_lt (hi.trans_le (Nat.le_add_right _ (v i))))
      · exact cutRow_apply_of_not_mem hv
    rw [hzero]
    exact Submodule.zero_mem _

/-- Every prefix-suffix row space of a polynomial in `Fin n` variables is finite-dimensional. -/
instance finiteDimensional_cutRowSpace (π : Equiv.Perm (Fin n)) (k : Fin (n + 1))
    (f : MvPolynomial (Fin n) F) : FiniteDimensional F (cutRowSpace π k f) := by
  let δ := Finset.univ.sup fun i => f.degreeOf i
  rw [cutRowSpace_eq_span_bounded π k (δ := δ) fun i =>
    Finset.le_sup (f := fun j => f.degreeOf j) (Finset.mem_univ i)]
  exact FiniteDimensional.span_of_finite F ((Finset.finite_toSet _).image _)

private theorem apply_eq_zero_of_mem_cutRowSpace {π : Equiv.Perm (Fin n)} {k : Fin (n + 1)}
    {δ : ℕ} {f : MvPolynomial (Fin n) F} (hδ : ∀ i, f.degreeOf i ≤ δ)
    {g : (Fin n →₀ ℕ) → F} (hg : g ∈ cutRowSpace π k f) {v : Fin n →₀ ℕ}
    (hv : v ∉ boundedMonomials (suffixVars π k) δ) : g v = 0 := by
  induction hg using Submodule.span_induction with
  | mem _ hg =>
    obtain ⟨u, _, rfl⟩ := hg
    by_cases hsupp : ∀ i ∉ suffixVars π k, v i = 0
    · rw [cutRow_apply_of_mem hsupp]
      have hnotle : ¬∀ i, v i ≤ δ := fun hle => hv (mem_boundedMonomials.mpr ⟨hle, hsupp⟩)
      push Not at hnotle
      obtain ⟨i, hi⟩ := hnotle
      exact coeff_eq_zero_of_lt_apply
        ((hδ i).trans_lt (hi.trans_le (Nat.le_add_left (v i) (u i))))
    · exact cutRow_apply_of_not_mem hsupp
  | zero => rfl
  | add _ _ _ _ hx hy => simp [hx, hy]
  | smul _ _ _ hx => simp [hx]

/-- Whenever `δ` bounds all individual degrees of `f`, the rank of the prefix-suffix coefficient
matrix `cutMatrix π k δ f` equals `cutRank π k f` (and is thus independent of `δ`). -/
theorem rank_cutMatrix_eq_cutRank (π : Equiv.Perm (Fin n)) (k : Fin (n + 1)) {δ : ℕ}
    {f : MvPolynomial (Fin n) F} (hδ : ∀ i, f.degreeOf i ≤ δ) :
    (cutMatrix π k δ f).rank = cutRank π k f := by
  let restr : ((Fin n →₀ ℕ) → F) →ₗ[F] (boundedMonomials (suffixVars π k) δ → F) :=
    LinearMap.funLeft F F Subtype.val
  have hrow : Set.range (cutMatrix π k δ f).row =
      restr '' (cutRow π k f '' (boundedMonomials (prefixVars π k) δ : Set (Fin n →₀ ℕ))) := by
    ext r
    simp only [Set.mem_range, Set.mem_image, mem_coe]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨cutRow π k f u.1, ⟨u.1, u.2, rfl⟩, ?_⟩
      funext v
      simp [restr, LinearMap.funLeft, Matrix.row,
        cutRow_apply_of_mem (mem_boundedMonomials.mp v.2).2]
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨⟨u, hu⟩, ?_⟩
      funext v
      simp [restr, LinearMap.funLeft, Matrix.row,
        cutRow_apply_of_mem (mem_boundedMonomials.mp v.2).2]
  have hinj : Function.Injective (restr ∘ₗ (cutRowSpace π k f).subtype) :=
    (injective_iff_map_eq_zero _).mpr fun g hg => Subtype.ext <| funext fun v =>
      if hv : v ∈ boundedMonomials (suffixVars π k) δ then
        congrFun hg ⟨v, hv⟩
      else
        apply_eq_zero_of_mem_cutRowSpace hδ g.2 hv
  rw [Matrix.rank_eq_finrank_span_row, hrow, Submodule.span_image,
    ← cutRowSpace_eq_span_bounded π k hδ]
  have hmap : Submodule.map restr (cutRowSpace π k f) =
      LinearMap.range (restr ∘ₗ (cutRowSpace π k f).subtype) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [hmap, LinearMap.finrank_range_of_inj hinj]
  rfl

/-- At cut `0`, the row space of a nonzero polynomial is one-dimensional: `cutRank π 0 f = 1`. -/
theorem cutRank_zero (π : Equiv.Perm (Fin n)) {f : MvPolynomial (Fin n) F} (hf : f ≠ 0) :
    cutRank π 0 f = 1 := by
  have hset : { u : Fin n →₀ ℕ | ∀ i ∉ prefixVars π 0, u i = 0 } = {0} := by
    ext u
    simp [Finsupp.ext_iff]
  rw [cutRank, cutRowSpace, hset, Set.image_singleton]
  refine finrank_span_singleton fun h => ?_
  obtain ⟨m, hm⟩ := ne_zero_iff.mp hf
  have h0 := congrFun h m
  rw [cutRow_apply_of_mem (by simp), zero_add] at h0
  exact hm h0

/-- At the final cut `Fin.last n`, the row space of a nonzero polynomial is one-dimensional:
`cutRank π (Fin.last n) f = 1`. -/
theorem cutRank_last (π : Equiv.Perm (Fin n)) {f : MvPolynomial (Fin n) F} (hf : f ≠ 0) :
    cutRank π (Fin.last n) f = 1 := by
  let δ := Finset.univ.sup fun i => f.degreeOf i
  have hδ : ∀ i, f.degreeOf i ≤ δ := fun i =>
    Finset.le_sup (f := fun j => f.degreeOf j) (Finset.mem_univ i)
  have hcard : Fintype.card (boundedMonomials (suffixVars π (Fin.last n)) δ) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨0, zero_mem_boundedMonomials _ _⟩, fun v => Subtype.ext (Finsupp.ext fun i => ?_)⟩
    exact (mem_boundedMonomials.mp v.2).2 i (by simp)
  rw [← rank_cutMatrix_eq_cutRank π (Fin.last n) hδ]
  refine le_antisymm ((Matrix.rank_le_card_width _).trans hcard.le) ?_
  rw [rank_cutMatrix_eq_cutRank π (Fin.last n) hδ, cutRank]
  refine Nat.one_le_iff_ne_zero.mpr (Module.finrank_pos_iff_exists_ne_zero.mpr ?_).ne'
  obtain ⟨m, hm⟩ := ne_zero_iff.mp hf
  refine ⟨⟨cutRow π (Fin.last n) f m, Submodule.subset_span ⟨m, by simp, rfl⟩⟩, fun h => hm ?_⟩
  have h0 := congrFun (congrArg Subtype.val h) 0
  simpa [cutRow_apply_of_mem (v := 0) (by simp)] using h0

/-- Every nonzero polynomial has `cutRank ≥ 1` at every cut. -/
theorem one_le_cutRank (π : Equiv.Perm (Fin n)) (k : Fin (n + 1)) {f : MvPolynomial (Fin n) F}
    (hf : f ≠ 0) : 1 ≤ cutRank π k f := by
  classical
  rw [cutRank]
  refine Nat.one_le_iff_ne_zero.mpr (Module.finrank_pos_iff_exists_ne_zero.mpr ?_).ne'
  obtain ⟨m, hm⟩ := ne_zero_iff.mp hf
  set u : Fin n →₀ ℕ := m.filter (· ∈ prefixVars π k)
  set v : Fin n →₀ ℕ := m.filter (· ∉ prefixVars π k)
  have hu : ∀ i ∉ prefixVars π k, u i = 0 := fun i hi => Finsupp.filter_apply_neg _ m hi
  have hv : ∀ i ∉ suffixVars π k, v i = 0 := fun i hi => by
    rw [suffixVars_eq_compl, mem_compl, not_not] at hi
    exact Finsupp.filter_apply_neg _ m (not_not.mpr hi)
  refine ⟨⟨cutRow π k f u, Submodule.subset_span ⟨u, hu, rfl⟩⟩, fun h => hm ?_⟩
  have h0 : cutRow π k f u v = 0 := congrFun (congrArg Subtype.val h) v
  rw [cutRow_apply_of_mem hv, Finsupp.filter_add_filter_not] at h0
  exact h0

/-- **Exact equivalence between `MvPolynomial.SplitRankLE` and `cutRank`**: a polynomial `f` is a
sum of at most `w` prefix-suffix products across `prefixVars π k` if and only if
`cutRank π k f ≤ w`. -/
theorem splitRankLE_iff_cutRank_le (π : Equiv.Perm (Fin n)) (k : Fin (n + 1)) (w : ℕ)
    (f : MvPolynomial (Fin n) F) :
    SplitRankLE (prefixVars π k : Set (Fin n)) w f ↔ cutRank π k f ≤ w := by
  classical
  let δ := Finset.univ.sup fun i => f.degreeOf i
  have hδ : ∀ i, f.degreeOf i ≤ δ := fun i =>
    Finset.le_sup (f := fun j => f.degreeOf j) (Finset.mem_univ i)
  constructor
  · rintro ⟨p, q, hp, hq, rfl⟩
    rw [← rank_cutMatrix_eq_cutRank π k hδ]
    have hfac : cutMatrix π k δ (∑ r : Fin w, p r * q r) =
        Matrix.of (fun (u : boundedMonomials (prefixVars π k) δ) (r : Fin w) => (p r).coeff u.1) *
        Matrix.of (fun (r : Fin w) (v : boundedMonomials (suffixVars π k) δ) =>
          (q r).coeff v.1) := by
      ext u v
      rw [cutMatrix_apply, coeff_sum, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hv' : ∀ i ∈ prefixVars π k, v.1 i = 0 := fun i hi =>
        (mem_boundedMonomials.mp v.2).2 i
          (by rw [suffixVars_eq_compl, mem_compl]; exact not_not.mpr hi)
      exact coeff_mul_add_of_mem_supported (hp r) (hq r) (mem_boundedMonomials.mp u.2).2 hv'
    rw [hfac]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans (by simp))
  · intro hrank
    let r := cutRank π k f
    let b := Module.finBasis F (cutRowSpace π k f)
    let prefM := boundedMonomials (prefixVars π k) δ
    let suffM := boundedMonomials (suffixVars π k) δ
    let p0 : Fin r → MvPolynomial (Fin n) F := fun t =>
      ∑ u : prefM,
        monomial u.1 (b.repr ⟨cutRow π k f u.1,
          Submodule.subset_span ⟨u.1, (mem_boundedMonomials.mp u.2).2, rfl⟩⟩ t)
    let q0 : Fin r → MvPolynomial (Fin n) F := fun t =>
      ∑ v : suffM, monomial v.1 ((b t : (Fin n →₀ ℕ) → F) v.1)
    let p : Fin w → MvPolynomial (Fin n) F := fun t =>
      if h : (t : ℕ) < r then p0 ⟨t, h⟩ else 0
    let q : Fin w → MvPolynomial (Fin n) F := fun t =>
      if h : (t : ℕ) < r then q0 ⟨t, h⟩ else 0
    have hp0_supp : ∀ t : Fin r, p0 t ∈ supported F (prefixVars π k : Set (Fin n)) := fun t =>
      sum_mem fun u _ => by
        rw [monomial_eq]
        refine mul_mem (Subalgebra.algebraMap_mem _ _) (prod_mem fun i hi => pow_mem ?_ _)
        refine Algebra.subset_adjoin ⟨i, ?_, rfl⟩
        by_contra hnot
        exact Finsupp.mem_support_iff.mp hi
          ((mem_boundedMonomials.mp u.2).2 i (by simpa using hnot))
    have hq0_supp : ∀ t : Fin r, q0 t ∈ supported F ((prefixVars π k : Set (Fin n))ᶜ) := fun t =>
      sum_mem fun v _ => by
        rw [monomial_eq]
        refine mul_mem (Subalgebra.algebraMap_mem _ _) (prod_mem fun i hi => pow_mem ?_ _)
        refine Algebra.subset_adjoin ⟨i, ?_, rfl⟩
        by_contra hnot
        have hi' : i ∉ suffixVars π k := by
          rw [suffixVars_eq_compl, mem_compl, not_not]
          simpa using hnot
        exact Finsupp.mem_support_iff.mp hi ((mem_boundedMonomials.mp v.2).2 i hi')
    have hp_supp : ∀ t : Fin w, p t ∈ supported F (prefixVars π k : Set (Fin n)) := fun t => by
      dsimp only [p]
      split_ifs with h
      · exact hp0_supp ⟨t, h⟩
      · exact zero_mem _
    have hq_supp : ∀ t : Fin w, q t ∈ supported F ((prefixVars π k : Set (Fin n))ᶜ) := fun t => by
      dsimp only [q]
      split_ifs with h
      · exact hq0_supp ⟨t, h⟩
      · exact zero_mem _
    refine ⟨p, q, hp_supp, hq_supp, ?_⟩
    ext m
    set u : Fin n →₀ ℕ := m.filter (· ∈ prefixVars π k)
    set v : Fin n →₀ ℕ := m.filter (· ∉ prefixVars π k)
    have huv : u + v = m := Finsupp.filter_add_filter_not m _
    have hu_supp : ∀ i ∉ prefixVars π k, u i = 0 := fun i hi => Finsupp.filter_apply_neg _ m hi
    have hv_supp : ∀ i ∈ prefixVars π k, v i = 0 := fun i hi =>
      Finsupp.filter_apply_neg _ m (not_not.mpr hi)
    have hv_suff : ∀ i ∉ suffixVars π k, v i = 0 := fun i hi => by
      rw [suffixVars_eq_compl, mem_compl, not_not] at hi
      exact hv_supp i hi
    rw [← huv, coeff_sum]
    have hterm : ∀ t : Fin w, (p t * q t).coeff (u + v) =
        if h : (t : ℕ) < r then (p0 ⟨t, h⟩).coeff u * (q0 ⟨t, h⟩).coeff v else 0 := fun t => by
      rw [coeff_mul_add_of_mem_supported (hp_supp t) (hq_supp t) hu_supp hv_supp]
      dsimp only [p, q]
      split_ifs <;> simp
    simp_rw [hterm]
    have hsum_eq : ∑ t : Fin w, (if h : (t : ℕ) < r then (p0 ⟨t, h⟩).coeff u * (q0 ⟨t, h⟩).coeff v
        else 0) = ∑ t : Fin r, (p0 t).coeff u * (q0 t).coeff v := by
      simpa using (sum_dite_mul_fin hrank (fun t : Fin r => (p0 t).coeff u * (q0 t).coeff v)
        (fun _ : Fin w => (1 : F)))
    rw [hsum_eq]
    by_cases hm : ∀ i, m i ≤ δ
    · have hu_mem : u ∈ prefM := mem_boundedMonomials.mpr ⟨fun i => by
        by_cases hi : i ∈ prefixVars π k <;> simp [u, hi, hm i], hu_supp⟩
      have hv_mem : v ∈ suffM := mem_boundedMonomials.mpr ⟨fun i => by
        by_cases hi : i ∈ prefixVars π k <;> simp [v, hi, hm i], hv_suff⟩
      have hp0_coeff : ∀ t : Fin r, (p0 t).coeff u =
          b.repr ⟨cutRow π k f u, Submodule.subset_span ⟨u, hu_supp, rfl⟩⟩ t := fun t => by
        simp only [p0, coeff_sum, coeff_monomial]
        rw [Finset.sum_eq_single (⟨u, hu_mem⟩ : prefM)]
        · simp
        · intro x _ hx
          have hne : x.1 ≠ u := fun h => hx (Subtype.ext h)
          simp [hne]
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
      have hq0_coeff : ∀ t : Fin r, (q0 t).coeff v = (b t : (Fin n →₀ ℕ) → F) v := fun t => by
        simp only [q0, coeff_sum, coeff_monomial]
        rw [Finset.sum_eq_single (⟨v, hv_mem⟩ : suffM)]
        · simp
        · intro x _ hx
          have hne : x.1 ≠ v := fun h => hx (Subtype.ext h)
          simp [hne]
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
      simp_rw [hp0_coeff, hq0_coeff]
      have hrepr := congrFun (congrArg Subtype.val
        (b.sum_repr ⟨cutRow π k f u, Submodule.subset_span ⟨u, hu_supp, rfl⟩⟩)) v
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hrepr
      rw [← cutRow_apply_of_mem hv_suff]
      exact hrepr.symm
    · push Not at hm
      obtain ⟨i, hi⟩ := hm
      rw [huv, coeff_eq_zero_of_lt_apply ((hδ i).trans_lt hi)]
      symm
      refine Finset.sum_eq_zero fun t _ => ?_
      by_cases hiP : i ∈ prefixVars π k
      · have hui : δ < u i := by simpa [u, hiP] using hi
        have hpu : (p0 t).coeff u = 0 := by
          simp only [p0, coeff_sum, coeff_monomial]
          refine Finset.sum_eq_zero fun x _ => ?_
          have hne : x.1 ≠ u := fun h => not_le_of_gt hui (h ▸ (mem_boundedMonomials.mp x.2).1 i)
          simp [hne]
        rw [hpu, zero_mul]
      · have hvi : δ < v i := by simpa [v, hiP] using hi
        have hqv : (q0 t).coeff v = 0 := by
          simp only [q0, coeff_sum, coeff_monomial]
          refine Finset.sum_eq_zero fun x _ => ?_
          have hne : x.1 ≠ v := fun h => not_le_of_gt hvi (h ▸ (mem_boundedMonomials.mp x.2).1 i)
          simp [hne]
        rw [hqv, mul_zero]

/-! #### Nisan's lower bound for ROABPs -/

/-- Cutting an `ROABP` at layer `k` gives a `SplitRankLE` decomposition of width `P.width k`. -/
theorem ROABP.splitRankLE (P : ROABP F n) (k : Fin (n + 1)) :
    SplitRankLE (prefixVars P.order k : Set (Fin n)) (P.width k) P.polynomial := by
  refine ⟨fun r => P.prefixProd k P.source r, fun r => P.suffixProd k r P.sink,
    fun r => P.prefixProd_mem_supported k P.source r,
    fun r => ?_, P.polynomial_eq_sum_cut k⟩
  have hsuff : (suffixVars P.order k : Set (Fin n)) = (prefixVars P.order k : Set (Fin n))ᶜ := by
    rw [suffixVars_eq_compl, coe_compl]
  rw [← hsuff]
  exact P.suffixProd_mem_supported k r P.sink

/-- Explicit factorization of the prefix-suffix coefficient matrix through layer `k` of an
`ROABP`. -/
theorem ROABP.cutMatrix_eq_mul (P : ROABP F n) (k : Fin (n + 1)) (δ : ℕ) :
    cutMatrix P.order k δ P.polynomial =
      Matrix.of (fun (u : boundedMonomials (prefixVars P.order k) δ) (r : Fin (P.width k)) =>
          (P.prefixProd k P.source r).coeff u.1) *
      Matrix.of (fun (r : Fin (P.width k)) (v : boundedMonomials (suffixVars P.order k) δ) =>
          (P.suffixProd k r P.sink).coeff v.1) := by
  ext u v
  rw [cutMatrix_apply, P.polynomial_eq_sum_cut k, coeff_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hsuff : (suffixVars P.order k : Set (Fin n)) = (prefixVars P.order k : Set (Fin n))ᶜ := by
    rw [suffixVars_eq_compl, coe_compl]
  have hq : P.suffixProd k r P.sink ∈ supported F ((prefixVars P.order k : Set (Fin n))ᶜ) :=
    hsuff ▸ P.suffixProd_mem_supported k r P.sink
  have hv' : ∀ i ∈ prefixVars P.order k, v.1 i = 0 := fun i hi =>
    (mem_boundedMonomials.mp v.2).2 i (by rw [suffixVars_eq_compl, mem_compl]; exact not_not.mpr hi)
  exact coeff_mul_add_of_mem_supported (P.prefixProd_mem_supported k P.source r) hq
    (mem_boundedMonomials.mp u.2).2 hv'

/-- **Nisan's width lower bound for ROABPs**: layer `k` of an `ROABP` has width at least the
intrinsic cut rank `cutRank P.order k P.polynomial`. -/
theorem ROABP.cutRank_le_width (P : ROABP F n) (k : Fin (n + 1)) :
    cutRank P.order k P.polynomial ≤ P.width k :=
  (splitRankLE_iff_cutRank_le P.order k (P.width k) P.polynomial).mp (P.splitRankLE k)

/-- Layer `k` of an `ROABP` has width at least the rank of any bounded prefix-suffix coefficient
matrix `cutMatrix P.order k δ P.polynomial`. -/
theorem ROABP.rank_cutMatrix_le_width (P : ROABP F n) (k : Fin (n + 1)) (δ : ℕ) :
    (cutMatrix P.order k δ P.polynomial).rank ≤ P.width k := by
  rw [P.cutMatrix_eq_mul k δ]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans (by simp))

/-- The total vertex size of an `ROABP` is at least the sum of its cut ranks across all cuts. -/
theorem ROABP.sum_cutRank_le_size (P : ROABP F n) :
    ∑ k : Fin (n + 1), cutRank P.order k P.polynomial ≤ P.size :=
  Finset.sum_le_sum fun k _ => P.cutRank_le_width k

/-- The maximum width of an `ROABP` is at least the maximum cut rank across all cuts. -/
theorem ROABP.sup_cutRank_le_maxWidth (P : ROABP F n) :
    Finset.univ.sup (fun k => cutRank P.order k P.polynomial) ≤ P.maxWidth :=
  Finset.sup_le fun k _ => (P.cutRank_le_width k).trans (P.width_le_maxWidth k)

/-! #### Nisan's exact optimal ROABP construction -/

open scoped Classical in
/-- Left shift of a suffix-coefficient function by reading `X (π k) ^ e`. -/
private noncomputable def shiftExp (π : Equiv.Perm (Fin n)) (k : Fin n) (e : ℕ) :
    ((Fin n →₀ ℕ) → F) →ₗ[F] ((Fin n →₀ ℕ) → F) where
  toFun g v := if ∀ i ∉ suffixVars π k.succ, v i = 0 then g (Finsupp.single (π k) e + v) else 0
  map_add' g₁ g₂ := funext fun v => by
    by_cases hv : ∀ i ∉ suffixVars π k.succ, v i = 0
    · simp only [Pi.add_apply, ite_eq_left hv]
    · simp only [Pi.add_apply, ite_eq_right hv, add_zero]
  map_smul' c g := funext fun v => by
    by_cases hv : ∀ i ∉ suffixVars π k.succ, v i = 0
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ite_eq_left hv]
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ite_eq_right hv, mul_zero]

private theorem shiftExp_cutRow (π : Equiv.Perm (Fin n)) (k : Fin n) (e : ℕ)
    (f : MvPolynomial (Fin n) F) (u : Fin n →₀ ℕ) :
    shiftExp π k e (cutRow π k.castSucc f u) = cutRow π k.succ f (u + Finsupp.single (π k) e) := by
  funext v
  simp only [shiftExp, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hv : ∀ i ∉ suffixVars π k.succ, v i = 0
  · rw [ite_eq_left hv, cutRow_apply_of_mem hv]
    have hv' : ∀ i ∉ suffixVars π k.castSucc, (Finsupp.single (π k) e + v) i = 0 := fun i hi => by
      rw [suffixVars_castSucc, mem_insert, not_or] at hi
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hi.1, hv i hi.2, add_zero]
    rw [cutRow_apply_of_mem hv', add_assoc]
  · rw [ite_eq_right hv, cutRow_apply_of_not_mem hv]

private theorem shiftExp_mem_cutRowSpace (π : Equiv.Perm (Fin n)) (k : Fin n) (e : ℕ)
    (f : MvPolynomial (Fin n) F) :
    ∀ g ∈ cutRowSpace π k.castSucc f, shiftExp π k e g ∈ cutRowSpace π k.succ f := by
  intro g hg
  induction hg using Submodule.span_induction with
  | mem _ hg =>
    obtain ⟨u, hu, rfl⟩ := hg
    rw [shiftExp_cutRow]
    refine Submodule.subset_span ⟨u + Finsupp.single (π k) e, fun i hi => ?_, rfl⟩
    rw [prefixVars_succ, mem_insert, not_or] at hi
    rw [Finsupp.add_apply, hu i hi.2, Finsupp.single_eq_of_ne hi.1, add_zero]
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

private theorem shiftExp_eq_zero_of_degreeOf_lt (π : Equiv.Perm (Fin n)) (k : Fin n) {e : ℕ}
    {f : MvPolynomial (Fin n) F} (he : f.degreeOf (π k) < e) {g : (Fin n →₀ ℕ) → F}
    (hg : g ∈ cutRowSpace π k.castSucc f) : shiftExp π k e g = 0 := by
  induction hg using Submodule.span_induction with
  | mem _ hg =>
    obtain ⟨u, _, rfl⟩ := hg
    rw [shiftExp_cutRow]
    funext v
    by_cases hv : ∀ i ∉ suffixVars π k.succ, v i = 0
    · rw [cutRow_apply_of_mem hv]
      refine coeff_eq_zero_of_lt_apply (he.trans_le ?_)
      simp only [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · exact cutRow_apply_of_not_mem hv
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul _ _ _ hx => rw [map_smul, hx, smul_zero]

private theorem cutRowSpace_zero (π : Equiv.Perm (Fin n)) (f : MvPolynomial (Fin n) F) :
    cutRowSpace π 0 f = F ∙ cutRow π 0 f 0 := by
  have hset : { u : Fin n →₀ ℕ | ∀ i ∉ prefixVars π 0, u i = 0 } = {0} := by
    ext u
    simp [Finsupp.ext_iff]
  rw [cutRowSpace, hset, Set.image_singleton]

private noncomputable def roabpRowBasis (π : Equiv.Perm (Fin n)) (k : Fin (n + 1))
    (f : MvPolynomial (Fin n) F) :
    Module.Basis (Fin (cutRank π k f)) F (cutRowSpace π k f) :=
  Module.finBasis F (cutRowSpace π k f)

private noncomputable def coeffWitness (f : MvPolynomial (Fin n) F) : Fin n →₀ ℕ :=
  Classical.epsilon fun m => f.coeff m ≠ 0

private theorem coeff_coeffWitness {f : MvPolynomial (Fin n) F} (hf : f ≠ 0) :
    f.coeff (coeffWitness f) ≠ 0 :=
  Classical.epsilon_spec (ne_zero_iff.mp hf)

private noncomputable def roabpRowScale (π : Equiv.Perm (Fin n)) (f : MvPolynomial (Fin n) F)
    (k : Fin (n + 1)) (i : Fin (cutRank π k f)) : F :=
  if k = 0 then
    cutRow π 0 f 0 (coeffWitness f) / (roabpRowBasis π k f i : (Fin n →₀ ℕ) → F) (coeffWitness f)
  else if k = Fin.last n then
    ((roabpRowBasis π k f i : (Fin n →₀ ℕ) → F) 0)⁻¹
  else 1

private theorem smul_eq_cutRow_zero (π : Equiv.Perm (Fin n)) {f : MvPolynomial (Fin n) F}
    (hf : f ≠ 0) {g : (Fin n →₀ ℕ) → F} (hg : g ∈ cutRowSpace π 0 f) (hg0 : g ≠ 0) :
    g (coeffWitness f) ≠ 0 ∧
      (cutRow π 0 f 0 (coeffWitness f) / g (coeffWitness f)) • g = cutRow π 0 f 0 := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (cutRowSpace_zero π f ▸ hg)
  have hρ : cutRow π 0 f 0 (coeffWitness f) ≠ 0 := by
    rw [cutRow_apply_of_mem (by simp), zero_add]
    exact coeff_coeffWitness hf
  have ha : a ≠ 0 := fun h => hg0 (h ▸ zero_smul F _)
  refine ⟨by simpa using And.intro ha hρ, ?_⟩
  rw [smul_smul, Pi.smul_apply, smul_eq_mul, div_mul_eq_div_div_swap, div_self hρ,
    one_div_mul_cancel ha, one_smul]

private theorem roabpRowBasis_last_apply_zero_ne_zero (π : Equiv.Perm (Fin n))
    (f : MvPolynomial (Fin n) F) (i : Fin (cutRank π (Fin.last n) f)) :
    (roabpRowBasis π (Fin.last n) f i : (Fin n →₀ ℕ) → F) 0 ≠ 0 := fun h =>
  (roabpRowBasis π (Fin.last n) f).ne_zero i <| Subtype.ext <| funext fun v => by
    by_cases hv : v = 0
    · exact hv ▸ h
    · have hvnot : v ∉ boundedMonomials (suffixVars π (Fin.last n))
          (Finset.univ.sup fun j => f.degreeOf j) := fun hmem => hv <| Finsupp.ext fun j =>
        (mem_boundedMonomials.mp hmem).2 j (by simp)
      exact apply_eq_zero_of_mem_cutRowSpace
        (fun j => Finset.le_sup (f := fun l => f.degreeOf l) (Finset.mem_univ j))
        (roabpRowBasis π (Fin.last n) f i).2 hvnot

private theorem roabpRowScale_ne_zero (π : Equiv.Perm (Fin n)) {f : MvPolynomial (Fin n) F}
    (hf : f ≠ 0) (k : Fin (n + 1)) (i : Fin (cutRank π k f)) :
    roabpRowScale π f k i ≠ 0 := by
  unfold roabpRowScale
  split_ifs with hk hkl
  · subst hk
    refine div_ne_zero ?_ (smul_eq_cutRow_zero π hf (roabpRowBasis π 0 f i).2
      fun h => (roabpRowBasis π 0 f).ne_zero i (Subtype.ext h)).1
    rw [cutRow_apply_of_mem (by simp), zero_add]
    exact coeff_coeffWitness hf
  · subst hkl
    exact inv_ne_zero (roabpRowBasis_last_apply_zero_ne_zero π f i)
  · exact one_ne_zero

private noncomputable def scaledCutRow (π : Equiv.Perm (Fin n)) (f : MvPolynomial (Fin n) F)
    (k : Fin (n + 1)) (i : Fin (cutRank π k f)) : (Fin n →₀ ℕ) → F :=
  roabpRowScale π f k i • (roabpRowBasis π k f i : (Fin n →₀ ℕ) → F)

private noncomputable def optROABPWeight (π : Equiv.Perm (Fin n)) (f : MvPolynomial (Fin n) F)
    (k : Fin n) (e : ℕ) (i : Fin (cutRank π k.castSucc f)) (j : Fin (cutRank π k.succ f)) : F :=
  roabpRowScale π f k.castSucc i *
    (roabpRowBasis π k.succ f).repr
      ((shiftExp π k e).restrict (shiftExp_mem_cutRowSpace π k e f)
        (roabpRowBasis π k.castSucc f i)) j /
      roabpRowScale π f k.succ j

private noncomputable def optROABPLayer (π : Equiv.Perm (Fin n)) (f : MvPolynomial (Fin n) F)
    (k : Fin n) : Matrix (Fin (cutRank π k.castSucc f)) (Fin (cutRank π k.succ f)) F[X] :=
  Matrix.of fun i j =>
    ∑ e ∈ Finset.range (f.degreeOf (π k) + 1),
      Polynomial.C (optROABPWeight π f k e i j) * Polynomial.X ^ e

private theorem natDegree_optROABPLayer_le (π : Equiv.Perm (Fin n)) (f : MvPolynomial (Fin n) F)
    (k : Fin n) (i : Fin (cutRank π k.castSucc f)) (j : Fin (cutRank π k.succ f)) :
    (optROABPLayer π f k i j).natDegree ≤ f.degreeOf (π k) := by
  rw [optROABPLayer, Matrix.of_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he => ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (mem_range.mp he))

private theorem coeff_optROABPLayer (π : Equiv.Perm (Fin n)) (f : MvPolynomial (Fin n) F)
    (k : Fin n) (i : Fin (cutRank π k.castSucc f)) (j : Fin (cutRank π k.succ f)) (e : ℕ) :
    (optROABPLayer π f k i j).coeff e =
      if e ≤ f.degreeOf (π k) then optROABPWeight π f k e i j else 0 := by
  rw [optROABPLayer, Matrix.of_apply, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases he : e ≤ f.degreeOf (π k)
  · rw [ite_eq_left he, Finset.sum_eq_single e]
    · simp
    · intro b _ hbe
      simp [hbe.symm]
    · intro hnot
      exact absurd (mem_range.mpr (Nat.lt_succ_of_le he)) hnot
  · rw [ite_eq_right he]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hne : e ≠ b := fun h => he (h ▸ Nat.lt_succ_iff.mp (mem_range.mp hb))
    simp [hne]

private noncomputable abbrev optROABP (π : Equiv.Perm (Fin n)) {f : MvPolynomial (Fin n) F}
    (hf : f ≠ 0) : ROABP F n where
  order := π
  width k := cutRank π k f
  width_zero := cutRank_zero π hf
  width_last := cutRank_last π hf
  layer k := optROABPLayer π f k

private theorem shiftExp_scaledCutRow (π : Equiv.Perm (Fin n)) {f : MvPolynomial (Fin n) F}
    (hf : f ≠ 0) (k : Fin n) (e : ℕ) (i : Fin (cutRank π k.castSucc f)) :
    shiftExp π k e (scaledCutRow π f k.castSucc i) =
      ∑ j, (optROABPLayer π f k i j).coeff e • scaledCutRow π f k.succ j := by
  by_cases he : e ≤ f.degreeOf (π k)
  · have hval := congrArg Subtype.val <| (roabpRowBasis π k.succ f).sum_repr
      ((shiftExp π k e).restrict (shiftExp_mem_cutRowSpace π k e f)
        (roabpRowBasis π k.castSucc f i))
    rw [LinearMap.coe_restrict_apply, Submodule.coe_sum] at hval
    rw [scaledCutRow, map_smul, ← hval, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_optROABPLayer, ite_eq_left he]
    simp only [scaledCutRow, optROABPWeight, Submodule.coe_smul, smul_smul,
      div_mul_cancel₀ _ (roabpRowScale_ne_zero π hf k.succ j)]
  · have hmem : scaledCutRow π f k.castSucc i ∈ cutRowSpace π k.castSucc f :=
      Submodule.smul_mem _ _ (roabpRowBasis π k.castSucc f i).2
    rw [shiftExp_eq_zero_of_degreeOf_lt π k (Nat.lt_of_not_ge he) hmem]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [coeff_optROABPLayer, ite_eq_right he, zero_smul]

private theorem scaledCutRow_zero (π : Equiv.Perm (Fin n)) {f : MvPolynomial (Fin n) F}
    (hf : f ≠ 0) (i : Fin (cutRank π 0 f)) :
    scaledCutRow π f 0 i = cutRow π 0 f 0 := by
  rw [scaledCutRow, roabpRowScale, ite_eq_left rfl]
  exact (smul_eq_cutRow_zero π hf (roabpRowBasis π 0 f i).2 fun h =>
    (roabpRowBasis π 0 f).ne_zero i (Subtype.ext h)).2

private theorem scaledCutRow_last_apply_zero (hn : 0 < n) (π : Equiv.Perm (Fin n))
    (f : MvPolynomial (Fin n) F) (i : Fin (cutRank π (Fin.last n) f)) :
    scaledCutRow π f (Fin.last n) i 0 = 1 := by
  have hne : (Fin.last n : Fin (n + 1)) ≠ 0 := fun h => by
    have := congrArg Fin.val h
    simp only [Fin.val_last, Fin.val_zero] at this
    omega
  rw [scaledCutRow, roabpRowScale, ite_eq_right hne, ite_eq_left rfl, Pi.smul_apply, smul_eq_mul]
  exact inv_mul_cancel₀ (roabpRowBasis_last_apply_zero_ne_zero π f i)

private theorem cutRow_eq_sum_prefixProd (π : Equiv.Perm (Fin n)) {f : MvPolynomial (Fin n) F}
    (hf : f ≠ 0) (k : Fin (n + 1)) (u : Fin n →₀ ℕ) (hu : ∀ i ∉ prefixVars π k, u i = 0) :
    cutRow π k f u =
      ∑ i : Fin (cutRank π k f),
        ((optROABP π hf).prefixProd k (optROABP π hf).source i).coeff u •
          scaledCutRow π f k i := by
  induction k using Fin.induction generalizing u with
  | zero =>
    have hu0 : u = 0 := Finsupp.ext fun i => hu i (by simp)
    subst hu0
    rw [Fintype.sum_eq_single (optROABP π hf).source
      fun i hi => absurd ((optROABP π hf).eq_source i) hi]
    rw [ROABP.prefixProd_zero, Matrix.one_apply_eq, coeff_one, ite_eq_left rfl, one_smul,
      scaledCutRow_zero π hf]
  | succ k ih =>
    set u' : Fin n →₀ ℕ := u.erase (π k)
    set e : ℕ := u (π k)
    have hu' : ∀ i ∉ prefixVars π k.castSucc, u' i = 0 := fun i hi => by
      by_cases hik : i = π k
      · simp [u', hik]
      · rw [Finsupp.erase_ne hik]
        exact hu i (by rw [prefixVars_succ, mem_insert, not_or]; exact ⟨hik, hi⟩)
    have hue : u' + Finsupp.single (π k) e = u := by
      ext i
      by_cases hik : i = π k
      · subst hik
        simp [u', e]
      · simp [u', hik, Finsupp.erase_ne hik]
    rw [← hue, ← shiftExp_cutRow, ih u' hu', map_sum]
    simp only [map_smul, shiftExp_scaledCutRow π hf, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    have hcoeff : ((optROABP π hf).prefixProd k.succ (optROABP π hf).source j).coeff u =
        ∑ i : Fin (cutRank π k.castSucc f),
          ((optROABP π hf).prefixProd k.castSucc (optROABP π hf).source i).coeff u' *
            (optROABPLayer π f k i j).coeff e := by
      rw [ROABP.prefixProd_succ, Matrix.mul_apply, coeff_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ROABP.evalLayer, Matrix.map_apply, mul_comm,
        coeff_aeval_X_mul_of_mem_supported (S := (prefixVars π k.castSucc : Set (Fin n)))
          (by simpa using order_notMem_prefixVars π k) _
          ((optROABP π hf).prefixProd_mem_supported k.castSucc _ i) u,
        mul_comm]
    exact (hue ▸ hcoeff).symm

private theorem polynomial_optROABP (hn : 0 < n) (π : Equiv.Perm (Fin n))
    {f : MvPolynomial (Fin n) F} (hf : f ≠ 0) :
    (optROABP π hf).polynomial = f := by
  ext u
  have hrow := cutRow_eq_sum_prefixProd π hf (Fin.last n) u (by simp)
  have h0 : cutRow π (Fin.last n) f u 0 =
      ∑ i : Fin (cutRank π (Fin.last n) f),
        ((optROABP π hf).prefixProd (Fin.last n) (optROABP π hf).source i).coeff u *
          scaledCutRow π f (Fin.last n) i 0 := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hrow 0
  rw [cutRow_apply_of_mem (by simp), add_zero,
    Fintype.sum_eq_single (optROABP π hf).sink
      fun j hj => absurd ((optROABP π hf).eq_sink j) hj,
    scaledCutRow_last_apply_zero hn π f, mul_one] at h0
  exact h0.symm

/-- **Nisan's exactness theorem for ROABPs**: every nonzero polynomial `f` in `n ≥ 1` variables
is computed in any given variable order `π` by an `ROABP` whose width at every cut `k` is
simultaneously equal to `cutRank π k f`, and whose layer `k` entries have degree at most
`f.degreeOf (π k)`. -/
theorem ROABP.exists_width_eq_cutRank (hn : 0 < n) (π : Equiv.Perm (Fin n))
    {f : MvPolynomial (Fin n) F} (hf : f ≠ 0) :
    ∃ P : ROABP F n, P.order = π ∧ P.polynomial = f ∧
      (∀ k : Fin (n + 1), P.width k = cutRank π k f) ∧
      (∀ (k : Fin n) (i : Fin (P.width k.castSucc)) (j : Fin (P.width k.succ)),
        (P.layer k i j).natDegree ≤ f.degreeOf (π k)) :=
  ⟨optROABP π hf, rfl, polynomial_optROABP hn π hf, fun _ => rfl,
    fun k i j => natDegree_optROABPLayer_le π f k i j⟩

/-- **Nisan's Width Rank Theorem at cut `k`**: for any nonzero polynomial `f` in `n ≥ 1` variables
and any variable order `π`, the minimal width at cut `k` of an `ROABP` computing `f` in order `π`
equals `cutRank π k f`. -/
theorem isLeast_roabp_width (hn : 0 < n) (π : Equiv.Perm (Fin n)) (k : Fin (n + 1))
    {f : MvPolynomial (Fin n) F} (hf : f ≠ 0) :
    IsLeast { w : ℕ | ∃ P : ROABP F n, P.order = π ∧ P.polynomial = f ∧ P.width k = w }
      (cutRank π k f) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨P, hord, hpoly, hw, _⟩ := ROABP.exists_width_eq_cutRank hn π hf
    exact ⟨P, hord, hpoly, hw k⟩
  · rintro w ⟨P, rfl, rfl, rfl⟩
    exact P.cutRank_le_width k

/-- **Nisan's Width Rank Theorem via the prefix-suffix coefficient matrix**: whenever `δ` bounds
all individual degrees of a nonzero polynomial `f` in `n ≥ 1` variables, the minimal `ROABP`
width at cut `k` in order `π` equals `(cutMatrix π k δ f).rank`. -/
theorem isLeast_roabp_width_eq_rank_cutMatrix (hn : 0 < n) (π : Equiv.Perm (Fin n))
    (k : Fin (n + 1)) {δ : ℕ} {f : MvPolynomial (Fin n) F} (hf : f ≠ 0)
    (hδ : ∀ i, f.degreeOf i ≤ δ) :
    IsLeast { w : ℕ | ∃ P : ROABP F n, P.order = π ∧ P.polynomial = f ∧ P.width k = w }
      (cutMatrix π k δ f).rank := by
  rw [rank_cutMatrix_eq_cutRank π k hδ]
  exact isLeast_roabp_width hn π k hf

/-- **Nisan's Maximum-Width Theorem**: the minimal maximum width of an `ROABP` computing a nonzero
polynomial `f` in `n ≥ 1` variables in order `π` equals `sup_k cutRank π k f`. -/
theorem isLeast_roabp_maxWidth (hn : 0 < n) (π : Equiv.Perm (Fin n))
    {f : MvPolynomial (Fin n) F} (hf : f ≠ 0) :
    IsLeast { w : ℕ | ∃ P : ROABP F n, P.order = π ∧ P.polynomial = f ∧ P.maxWidth = w }
      (Finset.univ.sup fun k => cutRank π k f) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨P, hord, hpoly, hw, _⟩ := ROABP.exists_width_eq_cutRank hn π hf
    exact ⟨P, hord, hpoly, Finset.sup_congr rfl fun k _ => hw k⟩
  · rintro w ⟨P, rfl, rfl, rfl⟩
    exact P.sup_cutRank_le_maxWidth

/-- **Nisan's Size Theorem**: the minimal total vertex size of an `ROABP` computing a nonzero
polynomial `f` in `n ≥ 1` variables in order `π` equals `∑ k, cutRank π k f`. -/
theorem isLeast_roabp_size (hn : 0 < n) (π : Equiv.Perm (Fin n))
    {f : MvPolynomial (Fin n) F} (hf : f ≠ 0) :
    IsLeast { s : ℕ | ∃ P : ROABP F n, P.order = π ∧ P.polynomial = f ∧ P.size = s }
      (∑ k : Fin (n + 1), cutRank π k f) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨P, hord, hpoly, hw, _⟩ := ROABP.exists_width_eq_cutRank hn π hf
    exact ⟨P, hord, hpoly, Finset.sum_congr rfl fun k _ => hw k⟩
  · rintro s ⟨P, rfl, rfl, rfl⟩
    exact P.sum_cutRank_le_size

/-- **Exact characterization of `IsAnyOrderROABP` via cut ranks**: a nonzero polynomial `f` in
`n ≥ 1` variables is computed by width-`w` programs in every variable order if and only if
`cutRank π k f ≤ w` for every variable permutation `π` and every cut `k`. -/
theorem isAnyOrderROABP_iff_forall_cutRank_le (hn : 0 < n) {w : ℕ}
    {f : MvPolynomial (Fin n) F} (hf : f ≠ 0) :
    IsAnyOrderROABP w f ↔ ∀ (π : Equiv.Perm (Fin n)) (k : Fin (n + 1)), cutRank π k f ≤ w := by
  constructor
  · intro hany π k
    have hsplit : SplitRankLE (prefixVars π k : Set (Fin n)) w f := by
      classical
      let U := prefixVars π k
      obtain ⟨M, s, t, rfl⟩ := hany (U.toList ++ Uᶜ.toList)
        (List.Nodup.append U.nodup_toList Uᶜ.nodup_toList fun i hi hi' =>
          (mem_compl.mp (mem_toList.mp hi')) (mem_toList.mp hi))
        (fun i => List.mem_append.mpr ((em (i ∈ U)).imp mem_toList.mpr fun h =>
          mem_toList.mpr (mem_compl.mpr h)))
      refine ⟨fun r => roabpProd M U.toList s r, fun r => roabpProd M Uᶜ.toList r t,
        fun r => roabpProd_mem_supported M _ (fun i hi => mem_coe.mpr (mem_toList.mp hi)) _ _,
        fun r => roabpProd_mem_supported M _
          (fun i hi => fun h => mem_compl.mp (mem_toList.mp hi) (mem_coe.mp h)) _ _, ?_⟩
      rw [roabpProd, List.map_append, List.prod_append, Matrix.mul_apply]
      rfl
    exact (splitRankLE_iff_cutRank_le π k w f).mp hsplit
  · intro hcut l hl hall
    have hlen : l.length = n := by
      refine le_antisymm (by simpa using hl.length_le_card) ?_
      have hsub : (Finset.univ : Finset (Fin n)) ⊆ l.toFinset := fun i _ =>
        List.mem_toFinset.mpr (hall i)
      have hcard : n ≤ l.toFinset.card := by simpa using Finset.card_le_card hsub
      exact hcard.trans (List.toFinset_card_le l)
    let efun : Fin n → Fin n := fun i => l.get (i.cast hlen.symm)
    have heinj : Function.Injective efun := fun i j hij => by
      have hcast : i.cast hlen.symm = j.cast hlen.symm := (List.nodup_iff_injective_get.mp hl) hij
      have hval : (i.cast hlen.symm : ℕ) = (j.cast hlen.symm : ℕ) := congrArg Fin.val hcast
      exact Fin.ext hval
    let π : Equiv.Perm (Fin n) := Equiv.ofBijective efun
      ((Finite.injective_iff_bijective).mp heinj)
    have hmap : (List.finRange n).map π = l := by
      refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ => ?_
      simp [π, efun]
    obtain ⟨P, hord, hpoly, hw, _⟩ := ROABP.exists_width_eq_cutRank hn π hf
    have hmax : P.maxWidth ≤ w := Finset.sup_le fun k _ => (hw k).symm ▸ hcut π k
    refine ⟨P.toSquareLayer w,
      ⟨0, lt_of_lt_of_le Nat.zero_lt_one (P.one_le_maxWidth.trans hmax)⟩,
      ⟨0, lt_of_lt_of_le Nat.zero_lt_one (P.one_le_maxWidth.trans hmax)⟩, ?_⟩
    rw [← hpoly, ← hmap, ← hord]
    exact P.polynomial_eq_roabpProd hmax

end NisanROABP

end Cslib.Circuits.Arithmetic
