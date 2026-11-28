/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.Shift
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multilinearization on translated Boolean hypercubes and evaluation matrix rank

This module develops multilinearization of multivariate polynomials on translated Boolean
hypercubes `c + {0, 1}^σ` together with Hamming-ball averaging and full-rank bounds for
multilinear evaluation matrices.

## Main definitions

* `CslibFrontier.Computability.Circuit.Arithmetic.IsMultilinear`: predicate asserting that every
  variable appears with degree at most `1` in every monomial of a polynomial.
* `CslibFrontier.Computability.Circuit.Arithmetic.InCubeTranslate`: membership in a translated
  Boolean hypercube `c + {0, 1}^σ`.
* `CslibFrontier.Computability.Circuit.Arithmetic.multilinCube`: `K`-linear operator mapping any
  multivariate polynomial `P` to the unique multilinear polynomial of degree at most
  `P.totalDegree` agreeing with `P` on `c + {0, 1}^σ`.
* `CslibFrontier.Computability.Circuit.Arithmetic.hammingBall`,
  `CslibFrontier.Computability.Circuit.Arithmetic.evalMatrix`, and
  `CslibFrontier.Computability.Circuit.Arithmetic.evalMatrixShifted`: bounded-weight Boolean
  Hamming balls and multilinear evaluation matrices.

## Main results

* `CslibFrontier.Computability.Circuit.Arithmetic.exists_unique_multilinear_eval_eq_on_cube`:
  existence and uniqueness of a degree-nonincreasing multilinear representative on `c + {0, 1}^σ`
  over any commutative ring.
* `CslibFrontier.Computability.Circuit.Arithmetic.coeff_multilinCube_eq_of_totalDegree_le`:
  preservation of top-degree multilinear monomial coefficients under hypercube multilinearization.
* `CslibFrontier.Computability.Circuit.Arithmetic.exists_translate_inter_hammingBall_le`:
  averaging bound producing a translated Hamming ball intersecting a given set `E` in at most
  `δ * |H_{≤t}|` points.
* `CslibFrontier.Computability.Circuit.Arithmetic.rank_evalMatrix_shift_eq`,
  `CslibFrontier.Computability.Circuit.Arithmetic.rank_evalMatrixShifted_eq_card`, and
  `CslibFrontier.Computability.Circuit.Arithmetic.exists_subset_rank_evalMatrix_ge`: translation
  invariance and full column rank of evaluation matrices on subsets of a translated Hamming ball.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open MvPolynomial Finset

/-! ### Multilinear polynomials and characteristic exponent vectors -/

section Multilinear

variable {σ K : Type*} [CommSemiring K]

/-- A multivariate polynomial is multilinear if every variable has degree at most `1` in every
monomial in its support. -/
def IsMultilinear (P : MvPolynomial σ K) : Prop :=
  ∀ m ∈ P.support, ∀ v, m v ≤ 1

/-- Semantic characterization of `IsMultilinear`. -/
theorem isMultilinear_iff {P : MvPolynomial σ K} :
    IsMultilinear P ↔ ∀ m ∈ P.support, ∀ v, m v ≤ 1 := Iff.rfl

theorem IsMultilinear.le_one {P : MvPolynomial σ K} (hP : IsMultilinear P)
    {m : σ →₀ ℕ} (hm : m ∈ P.support) (v : σ) : m v ≤ 1 := hP m hm v

/-- Equivalently, a polynomial is multilinear iff its degree in every variable is at most `1`. -/
theorem isMultilinear_iff_degreeOf_le_one (P : MvPolynomial σ K) :
    IsMultilinear P ↔ ∀ v, P.degreeOf v ≤ 1 := by
  classical
  constructor
  · intro h v
    rw [MvPolynomial.degreeOf_le_iff]
    exact fun m hm => h m hm v
  · intro h m hm v
    exact (MvPolynomial.monomial_le_degreeOf v hm).trans (h v)

/-- The zero polynomial is multilinear. -/
theorem isMultilinear_zero : IsMultilinear (0 : MvPolynomial σ K) := by
  intro m hm
  simp at hm

/-- A constant polynomial is multilinear. -/
theorem isMultilinear_C (c : K) : IsMultilinear (C c : MvPolynomial σ K) := by
  intro m hm v
  rw [C_apply] at hm
  have hm0 : m = 0 := Finset.mem_singleton.mp (support_monomial_subset hm)
  simp [hm0]

/-- A single variable is multilinear. -/
theorem isMultilinear_X (v : σ) : IsMultilinear (X v : MvPolynomial σ K) := by
  classical
  intro m hm w
  have hm' : m = Finsupp.single v 1 :=
    Finset.mem_singleton.mp (support_monomial_subset (show m ∈ (monomial (Finsupp.single v 1)
      (1 : K)).support from hm))
  subst hm'
  by_cases h : v = w <;> simp [h]

/-- Sum of multilinear polynomials is multilinear. -/
theorem IsMultilinear.add {P Q : MvPolynomial σ K} (hP : IsMultilinear P) (hQ : IsMultilinear Q) :
    IsMultilinear (P + Q) := by
  classical
  intro m hm v
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hP m h v
  · exact hQ m h v

/-- Finite sum of multilinear polynomials is multilinear. -/
theorem isMultilinear_sum {ι : Type*} (s : Finset ι) {f : ι → MvPolynomial σ K}
    (hf : ∀ i ∈ s, IsMultilinear (f i)) : IsMultilinear (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMultilinear_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- Scalar multiple of a multilinear polynomial is multilinear. -/
theorem IsMultilinear.smul {P : MvPolynomial σ K} (c : K) (hP : IsMultilinear P) :
    IsMultilinear (c • P) := by
  intro m hm v
  have hm' : m ∈ P.support := MvPolynomial.mem_support_iff.mpr fun h0 => by
    have := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_smul, h0, smul_zero] at this
    exact this rfl
  exact hP m hm' v

/-- A monomial `monomial μ c` is multilinear iff every entry of `μ` is at most `1`. -/
theorem isMultilinear_monomial {μ : σ →₀ ℕ} {c : K} (hμ : ∀ v, μ v ≤ 1) :
    IsMultilinear (monomial μ c) := by
  intro m hm v
  have hm' : m = μ := Finset.mem_singleton.mp (support_monomial_subset hm)
  exact hm' ▸ hμ v

/-- Characteristic exponent vector of a `Finset σ`: `∑ v ∈ S, Finsupp.single v 1`. -/
noncomputable def finsetExp (S : Finset σ) : σ →₀ ℕ :=
  ∑ v ∈ S, Finsupp.single v 1

theorem finsetExp_apply [DecidableEq σ] (S : Finset σ) (v : σ) :
    finsetExp S v = if v ∈ S then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp [finsetExp]
  | insert a s ha ih =>
    rw [finsetExp, Finset.sum_insert ha, Finsupp.add_apply, ← finsetExp, ih, Finsupp.single_apply]
    by_cases hva : a = v
    · subst hva
      simp [ha]
    · have hvne : v ≠ a := fun h => hva h.symm
      simp [hva, hvne]

theorem finsetExp_le_one (S : Finset σ) (v : σ) : finsetExp S v ≤ 1 := by
  classical
  rw [finsetExp_apply]
  split_ifs <;> omega

theorem finsetExp_sum (S : Finset σ) : (finsetExp S).sum (fun _ e => e) = S.card := by
  classical
  have hsub : (finsetExp S).support ⊆ S := by
    intro v hv
    rw [Finsupp.mem_support_iff, finsetExp_apply] at hv
    by_contra h
    simp [h] at hv
  rw [Finsupp.sum, Finset.sum_subset hsub]
  · calc ∑ v ∈ S, finsetExp S v = ∑ _v ∈ S, 1 :=
          Finset.sum_congr rfl fun v hv => by simp [finsetExp_apply, hv]
      _ = S.card := by simp
  · intro v _ hv
    exact Finsupp.notMem_support_iff.mp hv

theorem prod_X_eq_monomial_finsetExp (S : Finset σ) :
    (∏ v ∈ S, (X v : MvPolynomial σ K)) = monomial (finsetExp S) 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, finsetExp, Finset.sum_empty, monomial_zero']
    rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, X, MvPolynomial.monomial_mul_monomial, one_mul]
    have hexp : Finsupp.single a 1 + finsetExp s = finsetExp (insert a s) := by
      rw [finsetExp, finsetExp, Finset.sum_insert ha]
    rw [hexp]

/-- Product of variables over a finite set `S` is multilinear. -/
theorem isMultilinear_prod_X (S : Finset σ) :
    IsMultilinear (∏ v ∈ S, (X v : MvPolynomial σ K)) := by
  rw [prod_X_eq_monomial_finsetExp]
  exact isMultilinear_monomial (finsetExp_le_one S)

theorem finsetExp_injective : Function.Injective (finsetExp (σ := σ)) := by
  classical
  intro S T h
  ext v
  have hv := DFunLike.congr_fun h v
  rw [finsetExp_apply, finsetExp_apply] at hv
  by_cases hS : v ∈ S <;> by_cases hT : v ∈ T <;> simp [hS, hT] at hv ⊢

theorem eq_finsetExp_of_le_one {μ : σ →₀ ℕ} (hμ : ∀ v, μ v ≤ 1) :
    μ = finsetExp μ.support := by
  classical
  ext v
  rw [finsetExp_apply]
  have hv := hμ v
  by_cases hmem : v ∈ μ.support
  · simp only [hmem, ↓reduceIte]
    have hpos : μ v ≠ 0 := Finsupp.mem_support_iff.mp hmem
    omega
  · simp only [hmem, ↓reduceIte]
    exact Finsupp.notMem_support_iff.mp hmem

end Multilinear

section Multilinearization

variable {σ K : Type*}

/-- The translated Boolean hypercube `c + {0, 1}^σ`: points `a` with `a v ∈ {c v, c v + 1}` for
every variable `v`. -/
def InCubeTranslate [Add K] [One K] (c a : σ → K) : Prop :=
  ∀ v : σ, a v = c v ∨ a v = c v + 1

/-- Single-variable linear reduction of `(X v)^e` on `{c v, c v + 1}`:
`c_v^e + ((c_v + 1)^e - c_v^e) * (X v - c_v)`. -/
noncomputable def reduceVarPow [CommRing K] (c : σ → K) (v : σ) (e : ℕ) : MvPolynomial σ K :=
  C (c v ^ e) + C ((c v + 1) ^ e - c v ^ e) * (X v - C (c v))

theorem reduceVarPow_one [CommRing K] (c : σ → K) (v : σ) :
    reduceVarPow c v 1 = X v := by
  simp only [reduceVarPow, pow_one, add_sub_cancel_left, map_one, one_mul, add_sub_cancel]

theorem eval_reduceVarPow [CommRing K] (c a : σ → K) (ha : InCubeTranslate c a)
    (v : σ) (e : ℕ) :
    MvPolynomial.eval a (reduceVarPow c v e) = a v ^ e := by
  simp only [reduceVarPow, map_add, map_mul, map_sub, eval_C, eval_X]
  rcases ha v with h | h <;> rw [h] <;> ring

theorem totalDegree_reduceVarPow_le [CommRing K] (c : σ → K) (v : σ) (e : ℕ) :
    (reduceVarPow c v e).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_sub _ _).trans
      (max_le (MvPolynomial.totalDegree_X_le v)
        (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1))

/-- Every monomial in `reduceVarPow c v e` is supported in `{v}` with degree at most `1`. -/
theorem support_reduceVarPow_subset [CommRing K] (c : σ → K) (v : σ) (e : ℕ)
    {m : σ →₀ ℕ} (hm : m ∈ (reduceVarPow c v e).support) :
    m = 0 ∨ m = Finsupp.single v 1 := by
  classical
  have heq : reduceVarPow c v e =
      C (c v ^ e - ((c v + 1) ^ e - c v ^ e) * c v) +
      monomial (Finsupp.single v 1) ((c v + 1) ^ e - c v ^ e) := by
    simp only [reduceVarPow, mul_sub, ← C_mul_X_eq_monomial, map_sub, map_mul]
    ring
  rw [heq] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · left
    rw [C_apply] at h
    exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h)
  · right
    exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h)

/-- Multilinearization of a single monomial `monomial μ 1` on `c + {0, 1}^σ`. -/
noncomputable def multilinMonomial [CommRing K] (c : σ → K) (μ : σ →₀ ℕ) : MvPolynomial σ K :=
  ∏ v ∈ μ.support, reduceVarPow c v (μ v)

theorem eval_multilinMonomial [CommRing K] (c a : σ → K) (ha : InCubeTranslate c a)
    (μ : σ →₀ ℕ) :
    MvPolynomial.eval a (multilinMonomial c μ) = MvPolynomial.eval a (monomial μ 1) := by
  simp only [multilinMonomial, map_prod, eval_monomial, one_mul]
  rw [Finsupp.prod]
  refine Finset.prod_congr rfl fun v _ => eval_reduceVarPow c a ha v (μ v)

theorem totalDegree_multilinMonomial_le_card [CommRing K] (c : σ → K) (μ : σ →₀ ℕ) :
    (multilinMonomial c μ).totalDegree ≤ μ.support.card := by
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ v ∈ μ.support, (reduceVarPow c v (μ v)).totalDegree
      ≤ ∑ _v ∈ μ.support, 1 := Finset.sum_le_sum fun v _ => totalDegree_reduceVarPow_le c v (μ v)
    _ = μ.support.card := by simp

theorem totalDegree_multilinMonomial_le_sum [CommRing K] (c : σ → K) (μ : σ →₀ ℕ) :
    (multilinMonomial c μ).totalDegree ≤ μ.sum (fun _ e => e) := by
  refine (totalDegree_multilinMonomial_le_card c μ).trans ?_
  rw [Finsupp.sum]
  calc μ.support.card = ∑ _v ∈ μ.support, 1 := by simp
    _ ≤ ∑ v ∈ μ.support, μ v := Finset.sum_le_sum fun v hv =>
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)

theorem totalDegree_multilinMonomial_lt_of_not_le_one [CommRing K] (c : σ → K) {μ : σ →₀ ℕ}
    (hnot : ¬ ∀ v, μ v ≤ 1) :
    (multilinMonomial c μ).totalDegree < μ.sum (fun _ e => e) := by
  push Not at hnot
  obtain ⟨v₀, hv₀⟩ := hnot
  have hv₀_mem : v₀ ∈ μ.support := Finsupp.mem_support_iff.mpr (by omega)
  refine (totalDegree_multilinMonomial_le_card c μ).trans_lt ?_
  rw [Finsupp.sum]
  calc μ.support.card = ∑ _v ∈ μ.support, 1 := by simp
    _ < ∑ v ∈ μ.support, μ v :=
        Finset.sum_lt_sum (fun v hv => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv))
          ⟨v₀, hv₀_mem, hv₀⟩

theorem multilinMonomial_eq_of_le_one [CommRing K] (c : σ → K) {μ : σ →₀ ℕ}
    (hμ : ∀ v, μ v ≤ 1) :
    multilinMonomial c μ = monomial μ 1 := by
  have h1 : ∀ v ∈ μ.support, reduceVarPow c v (μ v) = X v := by
    intro v hv
    have hpos : 0 < μ v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
    have heq : μ v = 1 := le_antisymm (hμ v) hpos
    rw [heq, reduceVarPow_one]
  rw [multilinMonomial, Finset.prod_congr rfl h1, prod_X_eq_monomial_finsetExp,
    ← eq_finsetExp_of_le_one hμ]

theorem isMultilinear_multilinMonomial [CommRing K] (c : σ → K) (μ : σ →₀ ℕ) :
    IsMultilinear (multilinMonomial c μ) := by
  classical
  -- Prove a stronger support invariant by induction on `S : Finset σ`:
  -- every monomial in `∏ v ∈ S, reduceVarPow c v (μ v)` has support `⊆ S` and values `≤ 1`.
  have hgen : ∀ (S : Finset σ), ∀ m ∈ (∏ v ∈ S, reduceVarPow c v (μ v)).support,
      (∀ w, w ∉ S → m w = 0) ∧ (∀ w, m w ≤ 1) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro m hm
      rw [Finset.prod_empty, ← C_1, C_apply] at hm
      have hm0 : m = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
      subst hm0
      exact ⟨fun _ _ => rfl, fun _ => Nat.zero_le 1⟩
    | insert a s ha ih =>
      intro m hm
      rw [Finset.prod_insert ha] at hm
      obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ :=
        Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
      obtain ⟨h2out, h2le⟩ := ih m₂ hm₂
      rcases support_reduceVarPow_subset c a (μ a) hm₁ with rfl | rfl
      · rw [zero_add]
        exact ⟨fun w hw => h2out w (fun hs => hw (Finset.mem_insert_of_mem hs)), h2le⟩
      · refine ⟨fun w hw => ?_, fun w => ?_⟩
        · have hwa : w ≠ a := fun h => hw (h ▸ Finset.mem_insert_self a s)
          have hws : w ∉ s := fun h => hw (Finset.mem_insert_of_mem h)
          simp [hwa.symm, h2out w hws]
        · by_cases hwa : a = w
          · subst hwa
            simp [h2out a ha]
          · simp [hwa, h2le w]
  exact isMultilinear_iff.mpr fun m hm => (hgen μ.support m hm).2

private noncomputable def multilinCubeFun [CommRing K] (c : σ → K) (P : MvPolynomial σ K) :
    MvPolynomial σ K :=
  ∑ μ ∈ P.support, P.coeff μ • multilinMonomial c μ

/-- Linear multilinearization operator `multilinCube c : MvPolynomial σ K →ₗ[K] MvPolynomial σ K`
sending any polynomial `P` to the unique multilinear polynomial of degree `≤ P.totalDegree`
agreeing with `P` on `c + {0, 1}^σ` over any commutative ring. -/
noncomputable def multilinCube [CommRing K] (c : σ → K) :
    MvPolynomial σ K →ₗ[K] MvPolynomial σ K where
  toFun := multilinCubeFun c
  map_add' P Q := by
    classical
    unfold multilinCubeFun
    have h1 : ∑ μ ∈ (P + Q).support, (P + Q).coeff μ • multilinMonomial c μ =
        ∑ μ ∈ P.support ∪ Q.support, (P + Q).coeff μ • multilinMonomial c μ :=
      Finset.sum_subset (MvPolynomial.support_add) fun μ _ hμ => by
        rw [MvPolynomial.notMem_support_iff.mp hμ, zero_smul]
    have h2 : ∑ μ ∈ P.support, P.coeff μ • multilinMonomial c μ =
        ∑ μ ∈ P.support ∪ Q.support, P.coeff μ • multilinMonomial c μ :=
      Finset.sum_subset Finset.subset_union_left fun μ _ hμ => by
        rw [MvPolynomial.notMem_support_iff.mp hμ, zero_smul]
    have h3 : ∑ μ ∈ Q.support, Q.coeff μ • multilinMonomial c μ =
        ∑ μ ∈ P.support ∪ Q.support, Q.coeff μ • multilinMonomial c μ :=
      Finset.sum_subset Finset.subset_union_right fun μ _ hμ => by
        rw [MvPolynomial.notMem_support_iff.mp hμ, zero_smul]
    rw [h1, h2, h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul]
  map_smul' r P := by
    classical
    unfold multilinCubeFun
    rw [RingHom.id_apply, Finset.smul_sum]
    have hsub : (r • P).support ⊆ P.support := fun μ hμ => by
      rw [MvPolynomial.mem_support_iff] at hμ ⊢
      intro h0
      rw [MvPolynomial.coeff_smul, h0, smul_zero] at hμ
      exact hμ rfl
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun μ _ => ?_
      rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]
    · intro μ _ hμ
      rw [MvPolynomial.notMem_support_iff.mp hμ, zero_smul]

theorem multilinCube_apply [CommRing K] (c : σ → K) (P : MvPolynomial σ K) :
    multilinCube c P = ∑ μ ∈ P.support, P.coeff μ • multilinMonomial c μ := by
  rfl

theorem multilinCube_monomial [CommRing K] (c : σ → K) (μ : σ →₀ ℕ) (r : K) :
    multilinCube c (monomial μ r) = r • multilinMonomial c μ := by
  classical
  rw [multilinCube_apply]
  by_cases hr : r = 0
  · subst hr; simp
  · simp [MvPolynomial.support_monomial, hr, MvPolynomial.coeff_monomial]

theorem isMultilinear_multilinCube [CommRing K] (c : σ → K) (P : MvPolynomial σ K) :
    IsMultilinear (multilinCube c P) := by
  rw [multilinCube_apply]
  exact isMultilinear_sum _ fun μ _ => (isMultilinear_multilinMonomial c μ).smul _

theorem totalDegree_multilinCube_le [CommRing K] (c : σ → K) (P : MvPolynomial σ K) :
    (multilinCube c P).totalDegree ≤ P.totalDegree := by
  rw [multilinCube_apply]
  refine MvPolynomial.totalDegree_finsetSum_le fun μ hμ => ?_
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  exact (totalDegree_multilinMonomial_le_sum c μ).trans (MvPolynomial.le_totalDegree hμ)

theorem eval_multilinCube_eq_on_cube [CommRing K] (c a : σ → K) (ha : InCubeTranslate c a)
    (P : MvPolynomial σ K) :
    MvPolynomial.eval a (multilinCube c P) = MvPolynomial.eval a P := by
  rw [multilinCube_apply, map_sum]
  conv_rhs => rw [MvPolynomial.as_sum P, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [smul_eval, eval_multilinMonomial c a ha μ, eval_monomial, eval_monomial, one_mul]

theorem multilinCube_eq_self [CommRing K] (c : σ → K) {P : MvPolynomial σ K}
    (hP : IsMultilinear P) : multilinCube c P = P := by
  rw [multilinCube_apply]
  conv_rhs => rw [MvPolynomial.as_sum P]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [multilinMonomial_eq_of_le_one c (hP.le_one hμ), smul_monomial, smul_eq_mul, mul_one]

/-- No nonzero multilinear polynomial vanishes on `c + {0, 1}^σ` (over any commutative ring). -/
theorem eq_zero_of_isMultilinear_eval_zero_on_cube [CommRing K] (c : σ → K)
    {P : MvPolynomial σ K} (hP : IsMultilinear P)
    (heval : ∀ a, InCubeTranslate c a → MvPolynomial.eval a P = 0) : P = 0 := by
  classical
  by_contra hne
  -- Shift `P` by `c` so it vanishes on `{0, 1}^σ`.
  set Q : MvPolynomial σ K := MvPolynomial.shift c P
  have hQ_ne : Q ≠ 0 := by
    intro h
    have hinv := MvPolynomial.shift_neg_shift c P
    rw [show MvPolynomial.shift c P = Q from rfl, h, map_zero] at hinv
    exact hne hinv.symm
  have hQ_mult : IsMultilinear Q := by
    rw [isMultilinear_iff_degreeOf_le_one] at hP ⊢
    intro v
    exact (MvPolynomial.degreeOf_shift_le c P v).trans (hP v)
  have hQ_eval : ∀ S : Finset σ,
      MvPolynomial.eval (fun v => if v ∈ S then (1 : K) else 0) Q = 0 := by
    intro S
    rw [MvPolynomial.eval_shift]
    refine heval _ fun v => ?_
    by_cases hv : v ∈ S
    · right; simp [hv, add_comm]
    · left; simp [hv]
  -- Pick a monomial `m ∈ Q.support` of minimal support cardinality.
  have hsupp_ne : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQ_ne
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image Q.support (fun μ => μ.support.card) hsupp_ne
  have h0 := hQ_eval m.support
  rw [MvPolynomial.eval_eq] at h0
  rw [Finset.sum_eq_single m] at h0
  · have hprod1 : (∏ v ∈ m.support, (if v ∈ m.support then (1 : K) else 0) ^ m v) = 1 :=
      Finset.prod_eq_one fun v hv => by simp [hv]
    rw [hprod1, mul_one] at h0
    exact MvPolynomial.mem_support_iff.mp hm h0
  · intro m' hm' hne'
    by_cases hsub : m'.support ⊆ m.support
    · have hsuppeq : m'.support = m.support :=
        Finset.eq_of_subset_of_card_le hsub (hmin m' hm')
      have heq : m' = m := by
        rw [eq_finsetExp_of_le_one (hQ_mult.le_one hm'),
          eq_finsetExp_of_le_one (hQ_mult.le_one hm), hsuppeq]
      exact absurd heq hne'
    · rw [Finset.not_subset] at hsub
      obtain ⟨v, hv', hv⟩ := hsub
      have hpos : m' v ≠ 0 := Finsupp.mem_support_iff.mp hv'
      rw [Finset.prod_eq_zero hv', mul_zero]
      simp [hv, zero_pow hpos]
  · intro h; exact absurd hm h

/-- For any `c : σ → K` and `P : MvPolynomial σ K` over any
commutative ring `K`, there exists a unique multilinear polynomial `Q` agreeing with `P` on
`c + {0, 1}^σ`, and it satisfies `Q.totalDegree ≤ P.totalDegree`. -/
theorem exists_unique_multilinear_eval_eq_on_cube [CommRing K] (c : σ → K)
    (P : MvPolynomial σ K) :
    ∃! Q : MvPolynomial σ K, IsMultilinear Q ∧
      (∀ a, InCubeTranslate c a → MvPolynomial.eval a Q = MvPolynomial.eval a P) ∧
      Q.totalDegree ≤ P.totalDegree := by
  refine ⟨multilinCube c P, ⟨isMultilinear_multilinCube c P,
    fun a ha => eval_multilinCube_eq_on_cube c a ha P, totalDegree_multilinCube_le c P⟩, ?_⟩
  rintro Q ⟨hQ, heval, -⟩
  have hdiff : IsMultilinear (Q - multilinCube c P) := by
    rw [sub_eq_add_neg, ← neg_one_smul K]
    exact hQ.add ((isMultilinear_multilinCube c P).smul (-1))
  have hzero := eq_zero_of_isMultilinear_eval_zero_on_cube c hdiff fun a ha => by
    rw [map_sub, heval a ha, eval_multilinCube_eq_on_cube c a ha P, sub_self]
  exact sub_eq_zero.mp hzero

/-- Top-degree preservation: if `P.totalDegree ≤ t` and `m` is a
multilinear monomial of exact degree `t`, then `(multilinCube c P).coeff m = P.coeff m`. -/
theorem coeff_multilinCube_eq_of_totalDegree_le [CommRing K] (c : σ → K) {P : MvPolynomial σ K}
    {t : ℕ} (hP : P.totalDegree ≤ t) {m : σ →₀ ℕ} (hm_mult : ∀ v, m v ≤ 1)
    (hm_deg : m.sum (fun _ e => e) = t) :
    (multilinCube c P).coeff m = P.coeff m := by
  classical
  rw [multilinCube_apply, coeff_sum]
  have hterm : ∀ μ ∈ P.support, (P.coeff μ • multilinMonomial c μ).coeff m =
      if μ = m then P.coeff μ else 0 := by
    intro μ hμ
    rw [coeff_smul, smul_eq_mul]
    by_cases hμ_mult : ∀ v, μ v ≤ 1
    · rw [multilinMonomial_eq_of_le_one c hμ_mult, coeff_monomial]
      split_ifs <;> simp
    · have hlt : (multilinMonomial c μ).totalDegree < t :=
        (totalDegree_multilinMonomial_lt_of_not_le_one c hμ_mult).trans_le
          ((MvPolynomial.le_totalDegree hμ).trans hP)
      have hne : μ ≠ m := fun heq => hμ_mult (heq ▸ hm_mult)
      rw [ite_eq_right (fun h => hne h)]
      have h0 : (multilinMonomial c μ).coeff m = 0 := by
        by_contra hc
        have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)
        omega
      rw [h0, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hms : m ∈ P.support
  · simp [Finset.sum_ite_eq', hms]
  · simp [Finset.sum_ite_eq', hms, MvPolynomial.notMem_support_iff.mp hms]

end Multilinearization

/-! ### Hamming ball averaging and evaluation matrix rank -/

section EvalMatrixRank

variable {σ K : Type*}

/-- Indicator vector in `σ → K` of a subset `A : Finset σ`. -/
def indicatorVec [Zero K] [One K] [DecidableEq σ] (A : Finset σ) : σ → K :=
  fun v => if v ∈ A then 1 else 0

theorem indicatorVec_injective [Zero K] [One K] [NeZero (1 : K)] [DecidableEq σ] :
    Function.Injective (indicatorVec (σ := σ) (K := K)) := by
  intro A B h
  ext v
  have hv := congrFun h v
  simp only [indicatorVec] at hv
  by_cases hA : v ∈ A <;> by_cases hB : v ∈ B <;> simp [hA, hB] at hv ⊢

/-- The set of subsets of `σ` of cardinality at most `t` (indexing multilinear monomials of degree
at most `t`). -/
def multilinSetsLe (σ : Type*) [Fintype σ] (t : ℕ) : Finset (Finset σ) :=
  Finset.univ.filter fun A : Finset σ => A.card ≤ t

theorem mem_multilinSetsLe {σ : Type*} [Fintype σ] {t : ℕ} {A : Finset σ} :
    A ∈ multilinSetsLe σ t ↔ A.card ≤ t := by
  simp [multilinSetsLe]

theorem card_multilinSetsLe (σ : Type*) [Fintype σ] (t : ℕ) :
    (multilinSetsLe σ t).card = ∑ j ∈ Finset.range (t + 1), (Fintype.card σ).choose j := by
  classical
  have hdisj : (multilinSetsLe σ t) =
      (Finset.range (t + 1)).biUnion fun j => (Finset.univ : Finset σ).powersetCard j := by
    ext A
    simp only [multilinSetsLe, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨A.card, h, rfl⟩, fun ⟨j, hj, hA⟩ => hA ▸ hj⟩
  rw [hdisj, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => by simp
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro A hi hj
    rw [Finset.mem_powersetCard] at hi hj
    exact hij (hi.2.symm.trans hj.2)

/-- The Hamming ball $\mathcal{H}_{\le t} \subseteq \{0, 1\}^\sigma \subseteq K^\sigma$ of
indicator vectors of weight at most `t`. -/
def hammingBall (K σ : Type*) [Zero K] [One K] [Fintype σ] [DecidableEq σ] [DecidableEq K]
    (t : ℕ) : Finset (σ → K) :=
  (multilinSetsLe σ t).image (indicatorVec (σ := σ) (K := K))

theorem card_hammingBall [Zero K] [One K] [NeZero (1 : K)] [Fintype σ] [DecidableEq σ]
    [DecidableEq K] (t : ℕ) :
    (hammingBall K σ t).card = (multilinSetsLe σ t).card :=
  Finset.card_image_of_injective _ indicatorVec_injective

theorem mem_cubeTranslate_of_mem_translate_hammingBall [AddZeroClass K] [One K] [Fintype σ]
    [DecidableEq σ] [DecidableEq K] {c a : σ → K} {t : ℕ}
    (ha : a ∈ (hammingBall K σ t).image fun y => c + y) :
    InCubeTranslate c a := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hy
  intro v
  by_cases hv : v ∈ A
  · right; simp [indicatorVec, hv]
  · left; simp [indicatorVec, hv]

/-- Hamming-ball translate averaging: if `E ⊆ K^σ` has cardinality `≤ δ * q^n`, then for
every `t` there is a translate `c : σ → K` whose Hamming ball `c + H_{≤t}` intersects `E` in at
most `δ * |H_{≤t}|` points. -/
theorem exists_translate_inter_hammingBall_le [AddCommGroup K] [One K] [Fintype K] [Fintype σ]
    [DecidableEq σ] [DecidableEq K] (E : Finset (σ → K)) {δ : ℝ}
    (hE : (E.card : ℝ) ≤ δ * ((Fintype.card (σ → K) : ℕ) : ℝ)) (t : ℕ) :
    ∃ c : σ → K,
      ((((hammingBall K σ t).image fun y => c + y) ∩ E).card : ℝ) ≤
        δ * ((hammingBall K σ t).card : ℝ) := by
  classical
  have hsum : ∑ c : σ → K, (((hammingBall K σ t).image fun y => c + y) ∩ E).card =
      (hammingBall K σ t).card * E.card := by
    have hstep : ∀ c : σ → K,
        (((hammingBall K σ t).image fun y => c + y) ∩ E).card =
          ∑ y ∈ hammingBall K σ t, if c + y ∈ E then 1 else 0 := by
      intro c
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      -- Use bijection `y ↦ c + y` from `{y ∈ H_{≤t} | c + y ∈ E}` to `(c + H_{≤t}) ∩ E`
      refine Finset.sum_bij (fun a _ => a - c) ?_ ?_ ?_ ?_
      · intro a ha
        rw [Finset.mem_inter, Finset.mem_image] at ha
        obtain ⟨⟨y, hy, rfl⟩, haE⟩ := ha
        rw [Finset.mem_filter]
        exact ⟨by simpa using hy, by simpa using haE⟩
      · intro a₁ _ a₂ _ h
        exact sub_left_injective h
      · intro y hy
        rw [Finset.mem_filter] at hy
        exact ⟨c + y, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hy.1, hy.2⟩, by simp⟩
      · intro _ _; rfl
    simp_rw [hstep]
    rw [Finset.sum_comm]
    have hinner : ∀ y ∈ hammingBall K σ t,
        (∑ c : σ → K, if c + y ∈ E then 1 else 0) = E.card := by
      intro y _
      rw [← Finset.card_filter]
      refine Finset.card_bij (fun c _ => c + y) ?_ ?_ ?_
      · intro c hc; exact (Finset.mem_filter.mp hc).2
      · intro c₁ _ c₂ _ h; exact add_left_injective y h
      · intro a ha; exact ⟨a - y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using ha⟩,
          by simp⟩
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  by_contra hall
  push Not at hall
  have hlt : (Fintype.card (σ → K) : ℝ) * (δ * ((hammingBall K σ t).card : ℝ)) <
      ∑ c : σ → K, ((((hammingBall K σ t).image fun y => c + y) ∩ E).card : ℝ) := by
    calc (Fintype.card (σ → K) : ℝ) * (δ * ((hammingBall K σ t).card : ℝ))
        = ∑ _c : σ → K, δ * ((hammingBall K σ t).card : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ < ∑ c : σ → K, ((((hammingBall K σ t).image fun y => c + y) ∩ E).card : ℝ) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ => hall c
  have hsumR : (∑ c : σ → K, ((((hammingBall K σ t).image fun y => c + y) ∩ E).card : ℝ)) =
      ((hammingBall K σ t).card : ℝ) * (E.card : ℝ) := by exact_mod_cast hsum
  rw [hsumR] at hlt
  have hle : ((hammingBall K σ t).card : ℝ) * (E.card : ℝ) ≤
      (Fintype.card (σ → K) : ℝ) * (δ * ((hammingBall K σ t).card : ℝ)) := by
    calc ((hammingBall K σ t).card : ℝ) * (E.card : ℝ)
        ≤ ((hammingBall K σ t).card : ℝ) * (δ * (Fintype.card (σ → K) : ℝ)) :=
          mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)
      _ = (Fintype.card (σ → K) : ℝ) * (δ * ((hammingBall K σ t).card : ℝ)) := by ring
  linarith

/-- Evaluation matrix of multilinear monomials of degree at most `t` on `S`: rows indexed by
subsets `m` of size at most `t`, columns indexed by `a ∈ S`, entry `(m, a) = eval a (∏ v ∈ m, X v)`.
-/
noncomputable def evalMatrix [CommSemiring K] [Fintype σ] (t : ℕ) (S : Finset (σ → K)) :
    Matrix (multilinSetsLe σ t) S K :=
  Matrix.of fun m a => MvPolynomial.eval a.1 (∏ v ∈ m.1, (X v : MvPolynomial σ K))

/-- Shifted evaluation matrix of multilinear monomials of degree at most `t` on `S - c`:
entry `(m, a) = eval (a - c) (∏ v ∈ m, X v)`. -/
noncomputable def evalMatrixShifted [CommRing K] [Fintype σ] (t : ℕ) (c : σ → K)
    (S : Finset (σ → K)) :
    Matrix (multilinSetsLe σ t) S K :=
  Matrix.of fun m a => MvPolynomial.eval (a.1 - c) (∏ v ∈ m.1, (X v : MvPolynomial σ K))

/-- Change-of-basis identity: `V_t(S - c) = T * V_t(S)` for a square matrix `T`. -/
private theorem exists_mul_evalMatrix_eq_shifted [CommRing K] [Fintype σ] (t : ℕ) (c : σ → K)
    (S : Finset (σ → K)) :
    ∃ T : Matrix (multilinSetsLe σ t) (multilinSetsLe σ t) K,
      evalMatrixShifted t c S = T * evalMatrix t S := by
  classical
  -- For any `m ∈ multilinSetsLe σ t`, `∏ v ∈ m, (X v - C (c v))` is a linear combination of
  -- `∏ v ∈ A, X v` over `A ⊆ m` (hence `A ∈ multilinSetsLe σ t`).
  let T : Matrix (multilinSetsLe σ t) (multilinSetsLe σ t) K :=
    Matrix.of fun m A => (MvPolynomial.shift (-c) (∏ v ∈ m.1, (X v : MvPolynomial σ K))).coeff
      (finsetExp A.1)
  refine ⟨T, ?_⟩
  ext m a
  simp only [evalMatrixShifted, evalMatrix, Matrix.of_apply, Matrix.mul_apply, T]
  have hshift : MvPolynomial.eval (a.1 - c) (∏ v ∈ m.1, (X v : MvPolynomial σ K)) =
      MvPolynomial.eval a.1 (MvPolynomial.shift (-c) (∏ v ∈ m.1, (X v : MvPolynomial σ K))) := by
    rw [MvPolynomial.eval_shift]
    have hpt : a.1 - c = fun i => a.1 i + (-c) i := funext fun v => by simp [sub_eq_add_neg]
    rw [hpt]
  rw [hshift]
  set P := MvPolynomial.shift (-c) (∏ v ∈ m.1, (X v : MvPolynomial σ K))
  have hP_mult : IsMultilinear P := by
    rw [isMultilinear_iff_degreeOf_le_one]
    intro v
    exact (MvPolynomial.degreeOf_shift_le (-c) _ v).trans
      ((isMultilinear_iff_degreeOf_le_one _).mp (isMultilinear_prod_X m.1) v)
  have hP_deg : P.totalDegree ≤ t := by
    have hP_prod : P = ∏ v ∈ m.1, (X v + C ((-c) v) : MvPolynomial σ K) := by
      rw [show P = MvPolynomial.shift (-c) (∏ v ∈ m.1, (X v : MvPolynomial σ K)) from rfl,
        map_prod]
      exact Finset.prod_congr rfl fun v _ => MvPolynomial.shift_X (-c) v
    have hdeg : P.totalDegree ≤ m.1.card := by
      rw [hP_prod]
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      calc ∑ v ∈ m.1, (X v + C ((-c) v) : MvPolynomial σ K).totalDegree
          ≤ ∑ _v ∈ m.1, 1 := Finset.sum_le_sum fun v _ =>
            (MvPolynomial.totalDegree_add _ _).trans (max_le (MvPolynomial.totalDegree_X_le v)
              (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1))
        _ = m.1.card := by simp
    exact hdeg.trans (Finset.mem_filter.mp m.2).2
  conv_lhs => rw [MvPolynomial.as_sum P, map_sum]
  symm
  -- Rewrite RHS sum over `A ∈ multilinSetsLe σ t` to match `P.support`.
  have hsum_eq : ∑ A : multilinSetsLe σ t,
      P.coeff (finsetExp A.1) * MvPolynomial.eval a.1 (∏ v ∈ A.1, (X v : MvPolynomial σ K)) =
      ∑ μ ∈ (multilinSetsLe σ t).image finsetExp,
        P.coeff μ * MvPolynomial.eval a.1 (monomial μ 1) := by
    rw [Finset.sum_image (fun x _ y _ h => finsetExp_injective h),
      Finset.sum_coe_sort (multilinSetsLe σ t)
        (fun A => P.coeff (finsetExp A) *
          MvPolynomial.eval a.1 (∏ v ∈ A, (X v : MvPolynomial σ K)))]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [prod_X_eq_monomial_finsetExp]
  rw [hsum_eq]
  have hsub : P.support ⊆ (multilinSetsLe σ t).image finsetExp := by
    intro μ hμ
    refine Finset.mem_image.mpr ⟨μ.support, ?_, (eq_finsetExp_of_le_one (hP_mult.le_one hμ)).symm⟩
    rw [multilinSetsLe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hle := (MvPolynomial.le_totalDegree hμ).trans hP_deg
    have hcard : μ.support.card = μ.sum (fun _ e => e) := by
      have := finsetExp_sum μ.support
      rw [← eq_finsetExp_of_le_one (hP_mult.le_one hμ)] at this
      exact this.symm
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun μ _ => ?_
    rw [eval_monomial, eval_monomial, one_mul]
  · intro μ _ hμ
    rw [MvPolynomial.notMem_support_iff.mp hμ, zero_mul]

/-- Translation invariance of evaluation matrix rank: `rank (V_t(S)) = rank (V_t(S - c))`. -/
theorem rank_evalMatrix_shift_eq [Field K] [Fintype σ] (t : ℕ) (c : σ → K)
    (S : Finset (σ → K)) :
    (evalMatrix t S).rank = (evalMatrixShifted t c S).rank := by
  classical
  obtain ⟨T₁, hT₁⟩ := exists_mul_evalMatrix_eq_shifted t c S
  have h1 : (evalMatrixShifted t c S).rank ≤ (evalMatrix t S).rank := by
    rw [hT₁]
    exact Matrix.rank_mul_le_right T₁ (evalMatrix t S)
  -- Reverse direction: apply `exists_mul_evalMatrix_eq_shifted` to `-c` and `S' = S.image (· - c)`.
  let e : S ≃ S.image (fun a => a - c) :=
    { toFun := fun a => ⟨a.1 - c, Finset.mem_image_of_mem _ a.2⟩
      invFun := fun b => ⟨b.1 + c, by
        obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp b.2
        have : b.1 + c = a := by rw [← hab, sub_add_cancel]
        rwa [this]⟩
      left_inv := fun a => Subtype.ext (by simp)
      right_inv := fun b => Subtype.ext (by simp) }
  have hre : evalMatrixShifted t c S =
      (evalMatrix t (S.image fun a => a - c)).submatrix id e := by
    ext m a; rfl
  have hre2 : evalMatrix t S =
      (evalMatrixShifted t (-c) (S.image fun a => a - c)).submatrix id e := by
    ext m a
    simp [evalMatrix, evalMatrixShifted, e]
  obtain ⟨T₂, hT₂⟩ := exists_mul_evalMatrix_eq_shifted t (-c) (S.image fun a => a - c)
  have hsubmul : (T₂ * evalMatrix t (S.image fun a => a - c)).submatrix id e =
      T₂ * (evalMatrix t (S.image fun a => a - c)).submatrix id e := by
    ext m a; simp [Matrix.mul_apply]
  have h2 : (evalMatrix t S).rank ≤ (evalMatrixShifted t c S).rank := by
    rw [hre2, hT₂, hsubmul, ← hre]
    exact Matrix.rank_mul_le_right _ _
  exact le_antisymm h2 h1

/-- Full column rank of the shifted evaluation matrix on a bounded-weight subset:
if `S ⊆ c + H_{≤t}`, then `rank (V_t(S - c)) = |S|`. -/
theorem rank_evalMatrixShifted_eq_card [Field K] [Fintype σ] [DecidableEq σ] [DecidableEq K]
    {t : ℕ} {c : σ → K} {S : Finset (σ → K)}
    (hS : S ⊆ (hammingBall K σ t).image fun y => c + y) :
    (evalMatrixShifted t c S).rank = S.card := by
  classical
  refine le_antisymm (by simpa using Matrix.rank_le_card_width (evalMatrixShifted t c S)) ?_
  -- Show the columns of `evalMatrixShifted t c S` are linearly independent over `K`.
  have hli : LinearIndependent K (evalMatrixShifted t c S).col := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    push Not at hne
    set T := Finset.univ.filter fun a : S => g a ≠ 0
    have hT : T.Nonempty := by
      obtain ⟨a, ha⟩ := hne
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
    -- For each `a ∈ S`, `a - c = indicatorVec (supp a)` for a unique `supp a ∈ multilinSetsLe σ t`.
    have hsupp : ∀ a : S, ∃ A ∈ multilinSetsLe σ t, a.1 - c = indicatorVec A := by
      intro a
      obtain ⟨y, hy, hyc⟩ := Finset.mem_image.mp (hS a.2)
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨A, hA, by rw [← hyc]; simp⟩
    choose supp hsupp_mem hsupp_eq using hsupp
    -- Pick `a₀ ∈ T` maximizing `(supp a₀).card`.
    obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_max_image T (fun a => (supp a).card) hT
    -- Evaluate the column linear combination at row `m₀ = ⟨supp a₀, hsupp_mem a₀⟩`.
    have hrow := congrFun hg ⟨supp a₀, hsupp_mem a₀⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, Pi.zero_apply, smul_eq_mul,
      evalMatrixShifted, Matrix.of_apply] at hrow
    have heval_ind : ∀ (A B : Finset σ),
        MvPolynomial.eval (indicatorVec (K := K) B) (∏ v ∈ A, (X v : MvPolynomial σ K)) =
          if A ⊆ B then 1 else 0 := by
      intro A B
      rw [map_prod]
      by_cases hAB : A ⊆ B
      · simp only [hAB, ↓reduceIte]
        refine Finset.prod_eq_one fun v hv => ?_
        simp [indicatorVec, hAB hv]
      · simp only [hAB, ↓reduceIte]
        rw [Finset.not_subset] at hAB
        obtain ⟨v, hvA, hvB⟩ := hAB
        exact Finset.prod_eq_zero hvA (by simp [indicatorVec, hvB])
    rw [Finset.sum_eq_single a₀] at hrow
    · rw [hsupp_eq a₀, heval_ind] at hrow
      simp only [Finset.Subset.refl, ↓reduceIte, mul_one] at hrow
      exact (Finset.mem_filter.mp ha₀).2 hrow
    · intro b _ hba
      by_cases hgb : g b = 0
      · rw [hgb, zero_mul]
      · rw [hsupp_eq b, heval_ind]
        have hnot : ¬ supp a₀ ⊆ supp b := by
          intro hsub
          have hcard : (supp b).card ≤ (supp a₀).card :=
            hmax b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hgb⟩)
          have heq : supp a₀ = supp b := Finset.eq_of_subset_of_card_le hsub hcard
          have hab : b.1 = a₀.1 := by
            have h1 := hsupp_eq b
            rw [← heq, ← hsupp_eq a₀] at h1
            exact sub_left_injective h1
          exact hba (Subtype.ext hab)
        rw [ite_eq_right (fun h => hnot h), mul_zero]
    · intro h; exact absurd (Finset.mem_univ a₀) h
  rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hli, Fintype.card_coe]

/-- Existence of a high-rank evaluation subset avoiding a small set: for any set `E ⊆ K^σ` with
`|E| ≤ δ * q^n`, there exist `c : σ → K` and `S ⊆ (c + H_{≤t}) \ E` such that
`rank (V_t(S)) ≥ (1 - δ) * |H_{≤t}|` (and every `a ∈ S` lies in `c + {0, 1}^σ`). -/
theorem exists_subset_rank_evalMatrix_ge [Field K] [Fintype K] [Fintype σ] [DecidableEq σ]
    [DecidableEq K] (E : Finset (σ → K)) {δ : ℝ}
    (hE : (E.card : ℝ) ≤ δ * ((Fintype.card (σ → K) : ℕ) : ℝ)) (t : ℕ) :
    ∃ (c : σ → K) (S : Finset (σ → K)),
      S ⊆ (hammingBall K σ t).image (fun y => c + y) ∧
      Disjoint S E ∧
      (1 - δ) * ((multilinSetsLe σ t).card : ℝ) ≤ ((evalMatrix t S).rank : ℝ) := by
  classical
  obtain ⟨c, hc⟩ := exists_translate_inter_hammingBall_le E hE t
  set H := (hammingBall K σ t).image (fun y => c + y)
  set S := H \ E
  have hSH : S ⊆ H := Finset.sdiff_subset
  have hdisj : Disjoint S E := Finset.sdiff_disjoint
  have hrank : (evalMatrix t S).rank = S.card := by
    rw [rank_evalMatrix_shift_eq t c S, rank_evalMatrixShifted_eq_card hSH]
  have hHcard : H.card = (hammingBall K σ t).card :=
    Finset.card_image_of_injective _ (add_right_injective c)
  have hScard : (S.card : ℝ) = (H.card : ℝ) - ((H ∩ E).card : ℝ) := by
    have hnat : S.card + (H ∩ E).card = H.card := Finset.card_sdiff_add_card_inter H E
    have hR : (S.card : ℝ) + ((H ∩ E).card : ℝ) = (H.card : ℝ) := by exact_mod_cast hnat
    linarith
  refine ⟨c, S, hSH, hdisj, ?_⟩
  rw [hrank, hScard, hHcard, ← card_hammingBall (K := K) (σ := σ) t]
  linarith

end EvalMatrixRank

end CslibFrontier.Computability.Circuit.Arithmetic
