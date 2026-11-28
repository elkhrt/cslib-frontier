module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Multilinear.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.StdBasis

/-!
# Multilinear Tensors and Tensor Rank Hierarchy

This module defines order-$d$ tensors as multilinear forms together with traditional tensor rank,
slice rank, partition rank, base change to the algebraic closure, and the canonical 3-tensor of a
matrix subspace.

## Main definitions

* `CslibFrontier.Foundations.LinearAlgebra.Tensor.DTensor`: an order-$d$ tensor on
  $\mathbb{F}^{n_1} \times \cdots \times \mathbb{F}^{n_d}$.
* `CslibFrontier.Foundations.LinearAlgebra.Tensor.tensorOfArray`,
  `CslibFrontier.Foundations.LinearAlgebra.Tensor.arrayOfTensor`: correspondence between
  multilinear tensors and multidimensional arrays.
* `CslibFrontier.Foundations.LinearAlgebra.Tensor.IsTraditionalRankOne`,
  `CslibFrontier.Foundations.LinearAlgebra.Tensor.traditionalRank`: traditional tensor rank.
* `CslibFrontier.Foundations.LinearAlgebra.Tensor.IsSliceRankOne`,
  `CslibFrontier.Foundations.LinearAlgebra.Tensor.sliceRank`: slice rank.
* `CslibFrontier.Foundations.LinearAlgebra.Tensor.IsPartitionRankOne`,
  `CslibFrontier.Foundations.LinearAlgebra.Tensor.partitionRank`: partition rank.
* `CslibFrontier.Foundations.LinearAlgebra.Tensor.baseChangeTensor`,
  `CslibFrontier.Foundations.LinearAlgebra.Tensor.algClosureSliceRank`,
  `CslibFrontier.Foundations.LinearAlgebra.Tensor.matrixSpaceTensor`,
  `CslibFrontier.Foundations.LinearAlgebra.Tensor.matrixSpaceSliceRank`: scalar extension to the
  algebraic closure and matrix-space slice rank.

## Main results

* `traditionalRank_eq_matrixRank`, `sliceRank_eq_matrixRank`, `partitionRank_eq_matrixRank`:
  agreement with matrix rank for 2-tensors.
* `partitionRank_le_sliceRank`, `sliceRank_le_traditionalRank`,
  `partitionRank_le_sliceRank_le_traditionalRank`: the fundamental rank hierarchy
  $\mathrm{PR}(T) \le \mathrm{SR}(T) \le \mathrm{TR}(T)$.
* `sliceRank_eq_matrixSpaceSliceRank`: equality between the slice rank of a 3-tensor and the slice
  rank of its associated matrix space.
-/

public section

namespace CslibFrontier.Foundations.LinearAlgebra.Tensor

/-! ### $d$-tensors and array correspondence -/

/-- A $d$-tensor on $\mathbb{F}^{n_1} \times \cdots \times \mathbb{F}^{n_d}$ is a multilinear
map $T : \mathbb{F}^{n_1} \times \cdots \times \mathbb{F}^{n_d} \to \mathbb{F}$. -/
abbrev DTensor (F : Type*) [CommSemiring F] {d : ℕ} (n : Fin d → ℕ) : Type _ :=
  MultilinearMap (RingHom.id F) (fun i : Fin d ↦ (Fin (n i) → F)) F

/-- The $d$-tensor associated to a $d$-dimensional array $M$ via
$T(x_1, \dots, x_d) = \sum_{a} M_a \prod_{i} x_i(a_i)$. -/
def tensorOfArray {F : Type*} [CommSemiring F] {d : ℕ} {n : Fin d → ℕ}
    (M : ((i : Fin d) → Fin (n i)) → F) : DTensor F n where
  toFun x := ∑ a : (i : Fin d) → Fin (n i), M a * ∏ i : Fin d, x i (a i)
  map_update_add' := fun {_} x i u v ↦ by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hsplit (w : Fin (n i) → F) :
        ∏ j : Fin d, Function.update x i w j (a j) =
          w (a i) * ∏ j ∈ Finset.univ.erase i, x j (a j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hsplit (u + v), hsplit u, hsplit v, Pi.add_apply]
    ring
  map_update_smul' := fun {_} x i c u ↦ by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hsplit (w : Fin (n i) → F) :
        ∏ j : Fin d, Function.update x i w j (a j) =
          w (a i) * ∏ j ∈ Finset.univ.erase i, x j (a j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hsplit (c • u), hsplit u, Pi.smul_apply, smul_eq_mul]
    ring

@[simp] theorem tensorOfArray_apply {F : Type*} [CommSemiring F] {d : ℕ} {n : Fin d → ℕ}
    (M : ((i : Fin d) → Fin (n i)) → F) (x : (i : Fin d) → Fin (n i) → F) :
    tensorOfArray M x = ∑ a : (i : Fin d) → Fin (n i), M a * ∏ i : Fin d, x i (a i) := by
  rfl

/-- The $d$-dimensional encoding array of a $d$-tensor $T$, obtained by evaluating $T$ on
standard basis vectors. -/
def arrayOfTensor {F : Type*} [CommSemiring F] {d : ℕ} {n : Fin d → ℕ}
    (T : DTensor F n) (a : (i : Fin d) → Fin (n i)) : F :=
  T (fun i ↦ Pi.single (a i) 1)

@[simp] theorem arrayOfTensor_apply {F : Type*} [CommSemiring F] {d : ℕ} {n : Fin d → ℕ}
    (T : DTensor F n) (a : (i : Fin d) → Fin (n i)) :
    arrayOfTensor T a = T (fun i ↦ Pi.single (a i) 1) := by
  rfl

/-- Evaluating `tensorOfArray M` on standard basis vectors recovers `M`. -/
@[simp] theorem arrayOfTensor_tensorOfArray {F : Type*} [CommSemiring F] {d : ℕ} {n : Fin d → ℕ}
    (M : ((i : Fin d) → Fin (n i)) → F) :
    arrayOfTensor (tensorOfArray M) = M := by
  classical
  funext a
  simp only [arrayOfTensor_apply, tensorOfArray_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    have hex : ∃ i : Fin d, b i ≠ a i := by
      by_contra hall
      push Not at hall
      exact hba (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hprod : ∏ j : Fin d, (Pi.single (a j) (1 : F) : Fin (n j) → F) (b j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [hprod, mul_zero]
  · intro ha
    exact (ha (Finset.mem_univ a)).elim

/-- Every $d$-tensor equals `tensorOfArray` of its encoding array. -/
@[simp] theorem tensorOfArray_arrayOfTensor {F : Type*} [CommSemiring F] {d : ℕ} {n : Fin d → ℕ}
    (T : DTensor F n) :
    tensorOfArray (arrayOfTensor T) = T := by
  classical
  ext x
  simp only [tensorOfArray_apply, arrayOfTensor_apply]
  have hx : x = fun i ↦ ∑ j : Fin (n i), x i j • Pi.single j (1 : F) := by
    funext i k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx]
  rw [T.map_sum_finset]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [T.map_smul_univ]
  simp [smul_eq_mul, mul_comm]

/-- Scalar extension (base change) of a $d$-tensor $T \in \mathbb{F}^{n_1 \times \cdots \times n_d}$
along a ring homomorphism `f : F →+* K` (in particular
$\mathbb{F} \hookrightarrow \overline{\mathbb{F}}$). -/
def baseChangeTensor {F K : Type*} [CommSemiring F] [CommSemiring K] (f : F →+* K)
    {d : ℕ} {n : Fin d → ℕ} (T : DTensor F n) : DTensor K n :=
  tensorOfArray (fun a ↦ f (arrayOfTensor T a))

theorem baseChangeTensor_apply {F K : Type*} [CommSemiring F] [CommSemiring K] (f : F →+* K)
    {d : ℕ} {n : Fin d → ℕ} (T : DTensor F n) (x : (i : Fin d) → Fin (n i) → K) :
    baseChangeTensor f T x =
      ∑ a : (i : Fin d) → Fin (n i), f (arrayOfTensor T a) * ∏ i : Fin d, x i (a i) := by
  rfl

theorem arrayOfTensor_baseChangeTensor {F K : Type*} [CommSemiring F] [CommSemiring K]
    (f : F →+* K) {d : ℕ} {n : Fin d → ℕ} (T : DTensor F n) (a : (i : Fin d) → Fin (n i)) :
    arrayOfTensor (baseChangeTensor f T) a = f (arrayOfTensor T a) :=
  congrFun (arrayOfTensor_tensorOfArray (fun a ↦ f (arrayOfTensor T a))) a

theorem baseChangeTensor_apply_comp {F K : Type*} [CommSemiring F] [CommSemiring K]
    (f : F →+* K) {d : ℕ} {n : Fin d → ℕ} (T : DTensor F n)
    (x : (i : Fin d) → Fin (n i) → F) :
    baseChangeTensor f T (fun i j ↦ f (x i j)) = f (T x) := by
  conv_rhs => rw [← tensorOfArray_arrayOfTensor T]
  simp only [baseChangeTensor, tensorOfArray_apply, map_sum, map_mul, map_prod]

theorem baseChangeTensor_add {F K : Type*} [CommSemiring F] [CommSemiring K] (f : F →+* K)
    {d : ℕ} {n : Fin d → ℕ} (T S : DTensor F n) :
    baseChangeTensor f (T + S) = baseChangeTensor f T + baseChangeTensor f S := by
  ext x
  simp [baseChangeTensor, arrayOfTensor_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem baseChangeTensor_zero {F K : Type*} [CommSemiring F] [CommSemiring K] (f : F →+* K)
    {d : ℕ} {n : Fin d → ℕ} :
    baseChangeTensor f (0 : DTensor F n) = 0 := by
  ext x
  simp [baseChangeTensor, arrayOfTensor_apply]

/-! ### Traditional rank, slice rank, and partition rank -/

section RankDefs

variable {F : Type*} [CommSemiring F] {d : ℕ} {V : Fin d → Type*}
  [∀ i, AddCommMonoid (V i)] [∀ i, Module F (V i)]

/-- A $d$-tensor $T$ has *traditional rank 1* (or $\le 1$) if $T(x_1, \dots, x_d) =
\prod_{j=1}^d T_j(x_j)$ for linear 1-forms $T_j$. -/
@[expose] def IsTraditionalRankOne (T : MultilinearMap (RingHom.id F) V F) : Prop :=
  ∃ f : (i : Fin d) → (V i →ₗ[F] F), ∀ x, T x = ∏ i : Fin d, f i (x i)

/-- The *traditional rank* $\mathrm{TR}(T)$ is the minimum $r \in \mathbb{N}$ such that $T$ is a
sum of $r$ traditional-rank-1 tensors. -/
noncomputable def traditionalRank (T : MultilinearMap (RingHom.id F) V F) : ℕ :=
  sInf {r : ℕ | ∃ Ts : Fin r → MultilinearMap (RingHom.id F) V F,
    (∀ k, IsTraditionalRankOne (Ts k)) ∧ T = ∑ k, Ts k}

/-- A $d$-tensor $T$ has *slice rank 1* (or $\le 1$) if there is $i \in [d]$, a 1-tensor $T_1$ on
mode $i$, and a $(d-1)$-tensor $T_2$ on the remaining modes such that
$T(x) = T_1(x_i) T_2(x_j : j \ne i)$. -/
@[expose] def IsSliceRankOne (T : MultilinearMap (RingHom.id F) V F) : Prop :=
  ∃ (i : Fin d) (T₁ : V i →ₗ[F] F)
    (T₂ : MultilinearMap (RingHom.id F) (fun j : {j : Fin d // j ≠ i} ↦ V j.1) F),
    ∀ x, T x = T₁ (x i) * T₂ (fun j ↦ x j.1)

/-- The *slice rank* $\mathrm{SR}(T)$ is the minimum $r \in \mathbb{N}$ such that $T$ is a sum of
$r$ slice-rank-1 tensors. -/
noncomputable def sliceRank (T : MultilinearMap (RingHom.id F) V F) : ℕ :=
  sInf {r : ℕ | ∃ Ts : Fin r → MultilinearMap (RingHom.id F) V F,
    (∀ k, IsSliceRankOne (Ts k)) ∧ T = ∑ k, Ts k}

/-- A $d$-tensor $T$ has *partition rank 1* (or $\le 1$) if there is a proper nonempty subset
$S \subset [d]$ ($1 \le |S| < d$), an $|S|$-tensor $T_1$, and a $(d - |S|)$-tensor $T_2$ with
$T(x) = T_1(x_S) T_2(x_{S^c})$. -/
@[expose] def IsPartitionRankOne (T : MultilinearMap (RingHom.id F) V F) : Prop :=
  ∃ (S : Finset (Fin d)), 1 ≤ S.card ∧ S.card < d ∧
    ∃ (T₁ : MultilinearMap (RingHom.id F) (fun i : {i : Fin d // i ∈ S} ↦ V i.1) F)
      (T₂ : MultilinearMap (RingHom.id F) (fun j : {j : Fin d // j ∉ S} ↦ V j.1) F),
      ∀ x, T x = T₁ (fun i ↦ x i.1) * T₂ (fun j ↦ x j.1)

/-- The *partition rank* $\mathrm{PR}(T)$ is the minimum $r \in \mathbb{N}$ such that $T$ is a sum
of $r$ partition-rank-1 tensors. -/
noncomputable def partitionRank (T : MultilinearMap (RingHom.id F) V F) : ℕ :=
  sInf {r : ℕ | ∃ Ts : Fin r → MultilinearMap (RingHom.id F) V F,
    (∀ k, IsPartitionRankOne (Ts k)) ∧ T = ∑ k, Ts k}

/-- The product of linear forms $x \mapsto \prod_i f_i(x_i)$ as a multilinear map. -/
def prodLinearForms (f : (i : Fin d) → (V i →ₗ[F] F)) : MultilinearMap (RingHom.id F) V F where
  toFun x := ∏ i : Fin d, f i (x i)
  map_update_add' := fun {_} x i u v ↦ by
    have hsplit (w : V i) :
        ∏ j : Fin d, f j (Function.update x i w j) =
          f i w * ∏ j ∈ Finset.univ.erase i, f j (x j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hsplit (u + v), hsplit u, hsplit v, map_add, add_mul]
  map_update_smul' := fun {_} x i c u ↦ by
    have hsplit (w : V i) :
        ∏ j : Fin d, f j (Function.update x i w j) =
          f i w * ∏ j ∈ Finset.univ.erase i, f j (x j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hsplit (c • u), hsplit u, map_smul, RingHom.id_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

@[simp] theorem prodLinearForms_apply (f : (i : Fin d) → (V i →ₗ[F] F)) (x : ∀ i, V i) :
    prodLinearForms f x = ∏ i : Fin d, f i (x i) := by
  rfl

theorem isTraditionalRankOne_prodLinearForms (f : (i : Fin d) → (V i →ₗ[F] F)) :
    IsTraditionalRankOne (prodLinearForms f) :=
  ⟨f, fun _ ↦ rfl⟩

/-- Every traditional-rank-1 $d$-tensor ($d \ge 1$) has slice rank 1. -/
theorem IsTraditionalRankOne.isSliceRankOne (hd : 1 ≤ d) {T : MultilinearMap (RingHom.id F) V F}
    (hT : IsTraditionalRankOne T) : IsSliceRankOne T := by
  classical
  obtain ⟨f, hf⟩ := hT
  let i₀ : Fin d := ⟨0, hd⟩
  let T₂ : MultilinearMap (RingHom.id F) (fun j : {j : Fin d // j ≠ i₀} ↦ V j.1) F :=
    { toFun := fun y ↦ ∏ j : {j : Fin d // j ≠ i₀}, f j.1 (y j)
      map_update_add' := fun {_} y k u v ↦ by
        have hsplit (w : V k.1) :
            ∏ j : {j : Fin d // j ≠ i₀}, f j.1 (Function.update y k w j) =
              f k.1 w * ∏ j ∈ Finset.univ.erase k, f j.1 (y j) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
          congr 1
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hsplit (u + v), hsplit u, hsplit v, map_add, add_mul]
      map_update_smul' := fun {_} y k c u ↦ by
        have hsplit (w : V k.1) :
            ∏ j : {j : Fin d // j ≠ i₀}, f j.1 (Function.update y k w j) =
              f k.1 w * ∏ j ∈ Finset.univ.erase k, f j.1 (y j) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
          congr 1
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hsplit (c • u), hsplit u, map_smul, RingHom.id_apply, smul_eq_mul, smul_eq_mul,
          mul_assoc] }
  refine ⟨i₀, f i₀, T₂, fun x ↦ ?_⟩
  rw [hf x, ← Finset.mul_prod_erase Finset.univ (fun j ↦ f j (x j)) (Finset.mem_univ i₀)]
  congr 1
  symm
  refine Finset.prod_nbij (fun j : {j : Fin d // j ≠ i₀} ↦ j.1)
    (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
    (fun a _ b _ hab ↦ Subtype.ext hab)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Every slice-rank-1 $d$-tensor ($d \ge 2$) has partition rank 1. -/
theorem IsSliceRankOne.isPartitionRankOne (hd : 2 ≤ d) {T : MultilinearMap (RingHom.id F) V F}
    (hT : IsSliceRankOne T) : IsPartitionRankOne T := by
  classical
  obtain ⟨i, T₁, T₂, h⟩ := hT
  refine ⟨{i}, by simp, by simp; omega, ?_⟩
  let T₁' : MultilinearMap (RingHom.id F)
      (fun k : {k : Fin d // k ∈ ({i} : Finset (Fin d))} ↦ V k.1) F :=
    { toFun := fun y ↦ T₁ (y ⟨i, Finset.mem_singleton_self i⟩)
      map_update_add' := fun {_} y k u v ↦ by
        have hk : k = ⟨i, Finset.mem_singleton_self i⟩ :=
          Subtype.ext (Finset.mem_singleton.mp k.2)
        subst hk
        simp
      map_update_smul' := fun {_} y k c u ↦ by
        have hk : k = ⟨i, Finset.mem_singleton_self i⟩ :=
          Subtype.ext (Finset.mem_singleton.mp k.2)
        subst hk
        simp }
  let T₂' : MultilinearMap (RingHom.id F)
      (fun j : {j : Fin d // j ∉ ({i} : Finset (Fin d))} ↦ V j.1) F :=
    { toFun := fun y ↦ T₂ (fun j ↦ y ⟨j.1, Finset.notMem_singleton.mpr j.2⟩)
      map_update_add' := fun {_} y k u v ↦ by
        let k' : {j : Fin d // j ≠ i} := ⟨k.1, Finset.notMem_singleton.mp k.2⟩
        have heq (w : V k.1) :
            (fun j : {j : Fin d // j ≠ i} ↦
              Function.update y k w ⟨j.1, Finset.notMem_singleton.mpr j.2⟩) =
            Function.update (fun j : {j : Fin d // j ≠ i} ↦
              y ⟨j.1, Finset.notMem_singleton.mpr j.2⟩) k' w := by
          funext j
          rcases k with ⟨kv, hkm⟩
          rcases j with ⟨jv, hjne⟩
          by_cases hjk : jv = kv
          · subst hjk
            simp [k']
          · have h1 : (⟨jv, Finset.notMem_singleton.mpr hjne⟩ :
                {j // j ∉ ({i} : Finset (Fin d))}) ≠ ⟨kv, hkm⟩ :=
              fun hEq ↦ hjk (congrArg Subtype.val hEq)
            have h2 : (⟨jv, hjne⟩ : {j : Fin d // j ≠ i}) ≠ k' :=
              fun hEq ↦ hjk (congrArg Subtype.val hEq)
            rw [Function.update_of_ne h1, Function.update_of_ne h2]
        rw [heq (u + v), heq u, heq v, T₂.map_update_add]
      map_update_smul' := fun {_} y k c u ↦ by
        let k' : {j : Fin d // j ≠ i} := ⟨k.1, Finset.notMem_singleton.mp k.2⟩
        have heq (w : V k.1) :
            (fun j : {j : Fin d // j ≠ i} ↦
              Function.update y k w ⟨j.1, Finset.notMem_singleton.mpr j.2⟩) =
            Function.update (fun j : {j : Fin d // j ≠ i} ↦
              y ⟨j.1, Finset.notMem_singleton.mpr j.2⟩) k' w := by
          funext j
          rcases k with ⟨kv, hkm⟩
          rcases j with ⟨jv, hjne⟩
          by_cases hjk : jv = kv
          · subst hjk
            simp [k']
          · have h1 : (⟨jv, Finset.notMem_singleton.mpr hjne⟩ :
                {j // j ∉ ({i} : Finset (Fin d))}) ≠ ⟨kv, hkm⟩ :=
              fun hEq ↦ hjk (congrArg Subtype.val hEq)
            have h2 : (⟨jv, hjne⟩ : {j : Fin d // j ≠ i}) ≠ k' :=
              fun hEq ↦ hjk (congrArg Subtype.val hEq)
            rw [Function.update_of_ne h1, Function.update_of_ne h2]
        rw [heq (c • u), heq u, T₂.map_update_smul] }
  exact ⟨T₁', T₂', fun x ↦ h x⟩

@[simp] theorem traditionalRank_zero :
    traditionalRank (0 : MultilinearMap (RingHom.id F) V F) = 0 :=
  Nat.eq_zero_of_le_zero <| Nat.sInf_le ⟨Fin.elim0, fun k ↦ Fin.elim0 k, by simp⟩

@[simp] theorem sliceRank_zero :
    sliceRank (0 : MultilinearMap (RingHom.id F) V F) = 0 :=
  Nat.eq_zero_of_le_zero <| Nat.sInf_le ⟨Fin.elim0, fun k ↦ Fin.elim0 k, by simp⟩

@[simp] theorem partitionRank_zero :
    partitionRank (0 : MultilinearMap (RingHom.id F) V F) = 0 :=
  Nat.eq_zero_of_le_zero <| Nat.sInf_le ⟨Fin.elim0, fun k ↦ Fin.elim0 k, by simp⟩

theorem traditionalRank_le_of_sum {r : ℕ} {T : MultilinearMap (RingHom.id F) V F}
    (Ts : Fin r → MultilinearMap (RingHom.id F) V F) (h1 : ∀ k, IsTraditionalRankOne (Ts k))
    (hsum : T = ∑ k, Ts k) : traditionalRank T ≤ r :=
  Nat.sInf_le ⟨Ts, h1, hsum⟩

theorem sliceRank_le_of_sum {r : ℕ} {T : MultilinearMap (RingHom.id F) V F}
    (Ts : Fin r → MultilinearMap (RingHom.id F) V F) (h1 : ∀ k, IsSliceRankOne (Ts k))
    (hsum : T = ∑ k, Ts k) : sliceRank T ≤ r :=
  Nat.sInf_le ⟨Ts, h1, hsum⟩

theorem partitionRank_le_of_sum {r : ℕ} {T : MultilinearMap (RingHom.id F) V F}
    (Ts : Fin r → MultilinearMap (RingHom.id F) V F) (h1 : ∀ k, IsPartitionRankOne (Ts k))
    (hsum : T = ∑ k, Ts k) : partitionRank T ≤ r :=
  Nat.sInf_le ⟨Ts, h1, hsum⟩

theorem IsTraditionalRankOne.traditionalRank_le_one {T : MultilinearMap (RingHom.id F) V F}
    (h : IsTraditionalRankOne T) : traditionalRank T ≤ 1 :=
  traditionalRank_le_of_sum (fun _ : Fin 1 ↦ T) (fun _ ↦ h) (by simp)

theorem IsSliceRankOne.sliceRank_le_one {T : MultilinearMap (RingHom.id F) V F}
    (h : IsSliceRankOne T) : sliceRank T ≤ 1 :=
  sliceRank_le_of_sum (fun _ : Fin 1 ↦ T) (fun _ ↦ h) (by simp)

theorem IsPartitionRankOne.partitionRank_le_one {T : MultilinearMap (RingHom.id F) V F}
    (h : IsPartitionRankOne T) : partitionRank T ≤ 1 :=
  partitionRank_le_of_sum (fun _ : Fin 1 ↦ T) (fun _ ↦ h) (by simp)

/-- Scaling a traditional-rank-1 $d$-tensor ($d \ge 1$) preserves traditional rank 1. -/
theorem IsTraditionalRankOne.smul (hd : 1 ≤ d) {T : MultilinearMap (RingHom.id F) V F} (c : F)
    (h : IsTraditionalRankOne T) : IsTraditionalRankOne (c • T) := by
  classical
  obtain ⟨f, hf⟩ := h
  let i₀ : Fin d := ⟨0, hd⟩
  refine ⟨Function.update f i₀ (c • f i₀), fun x ↦ ?_⟩
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hf x]
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ f j (x j)) (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ
      (fun j ↦ Function.update f i₀ (c • f i₀) j (x j)) (Finset.mem_univ i₀),
    Function.update_self, LinearMap.smul_apply, smul_eq_mul, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

end RankDefs

/-! ### Finiteness, existence of decompositions, invariance, and rank hierarchy -/

section FiniteDimRank

variable {F : Type*} [Field F] {d : ℕ} {V : Fin d → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]

private lemma multilinear_sum_apply {ι : Type*} (s : Finset ι)
    (Ts : ι → MultilinearMap (RingHom.id F) V F) (x : ∀ i, V i) :
    (∑ k ∈ s, Ts k) x = ∑ k ∈ s, Ts k x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Every $d$-tensor ($d \ge 1$) on finite-dimensional vector spaces is a finite sum of
traditional-rank-1 tensors. -/
theorem exists_traditionalRankOne_decomp [∀ i, Module.Finite F (V i)] (hd : 1 ≤ d)
    (T : MultilinearMap (RingHom.id F) V F) :
    ∃ (r : ℕ) (Ts : Fin r → MultilinearMap (RingHom.id F) V F),
      (∀ k, IsTraditionalRankOne (Ts k)) ∧ T = ∑ k, Ts k := by
  classical
  let b : ∀ i : Fin d, Module.Basis (Fin (Module.finrank F (V i))) F (V i) :=
    fun i ↦ Module.finBasis F (V i)
  let I := (i : Fin d) → Fin (Module.finrank F (V i))
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let term : I → MultilinearMap (RingHom.id F) V F := fun a ↦
    T (fun i ↦ b i (a i)) • prodLinearForms (fun i ↦ (b i).coord (a i))
  refine ⟨Fintype.card I, fun k ↦ term (e k), fun k ↦ ?_, ?_⟩
  · exact (isTraditionalRankOne_prodLinearForms _).smul hd _
  · ext x
    rw [multilinear_sum_apply, e.sum_comp (fun a ↦ term a x)]
    have hx : x = fun i ↦ ∑ j : Fin (Module.finrank F (V i)), (b i).repr (x i) j • b i j := by
      funext i
      exact ((b i).sum_repr (x i)).symm
    conv_lhs => rw [hx]
    rw [T.map_sum_finset]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [T.map_smul_univ]
    simp only [term, FunLike.coe_smul, Pi.smul_apply, prodLinearForms_apply,
      Module.Basis.coord_apply, RingHom.id_apply, smul_eq_mul, mul_comm]

theorem exists_traditionalRank_decomp [∀ i, Module.Finite F (V i)] (hd : 1 ≤ d)
    (T : MultilinearMap (RingHom.id F) V F) :
    ∃ Ts : Fin (traditionalRank T) → MultilinearMap (RingHom.id F) V F,
      (∀ k, IsTraditionalRankOne (Ts k)) ∧ T = ∑ k, Ts k := by
  have hne : {r : ℕ | ∃ Ts : Fin r → MultilinearMap (RingHom.id F) V F,
      (∀ k, IsTraditionalRankOne (Ts k)) ∧ T = ∑ k, Ts k}.Nonempty := by
    obtain ⟨r, Ts, h1, hsum⟩ := exists_traditionalRankOne_decomp hd T
    exact ⟨r, Ts, h1, hsum⟩
  exact Nat.sInf_mem hne

theorem exists_sliceRank_decomp [∀ i, Module.Finite F (V i)] (hd : 1 ≤ d)
    (T : MultilinearMap (RingHom.id F) V F) :
    ∃ Ts : Fin (sliceRank T) → MultilinearMap (RingHom.id F) V F,
      (∀ k, IsSliceRankOne (Ts k)) ∧ T = ∑ k, Ts k := by
  have hne : {r : ℕ | ∃ Ts : Fin r → MultilinearMap (RingHom.id F) V F,
      (∀ k, IsSliceRankOne (Ts k)) ∧ T = ∑ k, Ts k}.Nonempty := by
    obtain ⟨r, Ts, h1, hsum⟩ := exists_traditionalRankOne_decomp hd T
    exact ⟨r, Ts, fun k ↦ (h1 k).isSliceRankOne hd, hsum⟩
  exact Nat.sInf_mem hne

theorem exists_partitionRank_decomp [∀ i, Module.Finite F (V i)] (hd : 2 ≤ d)
    (T : MultilinearMap (RingHom.id F) V F) :
    ∃ Ts : Fin (partitionRank T) → MultilinearMap (RingHom.id F) V F,
      (∀ k, IsPartitionRankOne (Ts k)) ∧ T = ∑ k, Ts k := by
  have hne : {r : ℕ | ∃ Ts : Fin r → MultilinearMap (RingHom.id F) V F,
      (∀ k, IsPartitionRankOne (Ts k)) ∧ T = ∑ k, Ts k}.Nonempty := by
    obtain ⟨r, Ts, h1, hsum⟩ := exists_traditionalRankOne_decomp (by omega) T
    exact ⟨r, Ts, fun k ↦ ((h1 k).isSliceRankOne (by omega)).isPartitionRankOne hd, hsum⟩
  exact Nat.sInf_mem hne

/-- Partition rank is at most slice rank: $\mathrm{PR}(T) \le \mathrm{SR}(T)$
for any $d$-tensor ($d \ge 2$). -/
theorem partitionRank_le_sliceRank [∀ i, Module.Finite F (V i)] (hd : 2 ≤ d)
    (T : MultilinearMap (RingHom.id F) V F) :
    partitionRank T ≤ sliceRank T := by
  obtain ⟨Ts, h1, hsum⟩ := exists_sliceRank_decomp (by omega) T
  exact partitionRank_le_of_sum Ts (fun k ↦ (h1 k).isPartitionRankOne hd) hsum

/-- Slice rank is at most traditional rank: $\mathrm{SR}(T) \le \mathrm{TR}(T)$
for any $d$-tensor ($d \ge 1$). -/
theorem sliceRank_le_traditionalRank [∀ i, Module.Finite F (V i)] (hd : 1 ≤ d)
    (T : MultilinearMap (RingHom.id F) V F) :
    sliceRank T ≤ traditionalRank T := by
  obtain ⟨Ts, h1, hsum⟩ := exists_traditionalRank_decomp hd T
  exact sliceRank_le_of_sum Ts (fun k ↦ (h1 k).isSliceRankOne hd) hsum

/-- Rank hierarchy for any $d$-tensor $T$ ($d \ge 2$):
$\mathrm{PR}(T) \le \mathrm{SR}(T) \le \mathrm{TR}(T)$. -/
theorem partitionRank_le_sliceRank_le_traditionalRank [∀ i, Module.Finite F (V i)] (hd : 2 ≤ d)
    (T : MultilinearMap (RingHom.id F) V F) :
    partitionRank T ≤ sliceRank T ∧ sliceRank T ≤ traditionalRank T :=
  ⟨partitionRank_le_sliceRank hd T, sliceRank_le_traditionalRank (by omega) T⟩

/-- Subadditivity of traditional rank: $\mathrm{TR}(T + S) \le \mathrm{TR}(T) + \mathrm{TR}(S)$. -/
theorem traditionalRank_add_le [∀ i, Module.Finite F (V i)] (hd : 1 ≤ d)
    (T S : MultilinearMap (RingHom.id F) V F) :
    traditionalRank (T + S) ≤ traditionalRank T + traditionalRank S := by
  obtain ⟨Ts, hT1, hTsum⟩ := exists_traditionalRank_decomp hd T
  obtain ⟨Ss, hS1, hSsum⟩ := exists_traditionalRank_decomp hd S
  refine traditionalRank_le_of_sum (Fin.append Ts Ss)
    (fun k ↦ Fin.addCases (fun i ↦ by simpa using hT1 i) (fun j ↦ by simpa using hS1 j) k) ?_
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [← hTsum, ← hSsum]

/-- Subadditivity of slice rank: $\mathrm{SR}(T + S) \le \mathrm{SR}(T) + \mathrm{SR}(S)$. -/
theorem sliceRank_add_le [∀ i, Module.Finite F (V i)] (hd : 1 ≤ d)
    (T S : MultilinearMap (RingHom.id F) V F) :
    sliceRank (T + S) ≤ sliceRank T + sliceRank S := by
  obtain ⟨Ts, hT1, hTsum⟩ := exists_sliceRank_decomp hd T
  obtain ⟨Ss, hS1, hSsum⟩ := exists_sliceRank_decomp hd S
  refine sliceRank_le_of_sum (Fin.append Ts Ss)
    (fun k ↦ Fin.addCases (fun i ↦ by simpa using hT1 i) (fun j ↦ by simpa using hS1 j) k) ?_
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [← hTsum, ← hSsum]

/-- Subadditivity of partition rank: $\mathrm{PR}(T + S) \le \mathrm{PR}(T) + \mathrm{PR}(S)$. -/
theorem partitionRank_add_le [∀ i, Module.Finite F (V i)] (hd : 2 ≤ d)
    (T S : MultilinearMap (RingHom.id F) V F) :
    partitionRank (T + S) ≤ partitionRank T + partitionRank S := by
  obtain ⟨Ts, hT1, hTsum⟩ := exists_partitionRank_decomp hd T
  obtain ⟨Ss, hS1, hSsum⟩ := exists_partitionRank_decomp hd S
  refine partitionRank_le_of_sum (Fin.append Ts Ss)
    (fun k ↦ Fin.addCases (fun i ↦ by simpa using hT1 i) (fun j ↦ by simpa using hS1 j) k) ?_
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [← hTsum, ← hSsum]

/-- Pulling back a multilinear map along linear maps cannot increase traditional rank. -/
theorem traditionalRank_compLinearMap_le {W : Fin d → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)] [∀ i, Module.Finite F (V i)]
    (hd : 1 ≤ d) (T : MultilinearMap (RingHom.id F) V F) (g : ∀ i, W i →ₗ[F] V i) :
    traditionalRank (T.compLinearMap g) ≤ traditionalRank T := by
  obtain ⟨Ts, h1, hsum⟩ := exists_traditionalRank_decomp hd T
  refine traditionalRank_le_of_sum (fun k ↦ (Ts k).compLinearMap g) (fun k ↦ ?_) ?_
  · obtain ⟨f, hf⟩ := h1 k
    exact ⟨fun i ↦ (f i).comp (g i), fun x ↦ hf (fun i ↦ g i (x i))⟩
  · ext x
    simp [hsum]

/-- Pulling back a multilinear map along linear maps cannot increase slice rank. -/
theorem sliceRank_compLinearMap_le {W : Fin d → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)] [∀ i, Module.Finite F (V i)]
    (hd : 1 ≤ d) (T : MultilinearMap (RingHom.id F) V F) (g : ∀ i, W i →ₗ[F] V i) :
    sliceRank (T.compLinearMap g) ≤ sliceRank T := by
  obtain ⟨Ts, h1, hsum⟩ := exists_sliceRank_decomp hd T
  refine sliceRank_le_of_sum (fun k ↦ (Ts k).compLinearMap g) (fun k ↦ ?_) ?_
  · obtain ⟨i, T₁, T₂, h⟩ := h1 k
    exact ⟨i, T₁.comp (g i), T₂.compLinearMap (fun j ↦ g j.1), fun x ↦ h (fun j ↦ g j (x j))⟩
  · ext x
    simp [hsum]

/-- Slice rank is invariant under modewise linear equivalences. -/
theorem sliceRank_compLinearEquiv {W : Fin d → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]
    [∀ i, Module.Finite F (V i)] [∀ i, Module.Finite F (W i)]
    (hd : 1 ≤ d) (T : MultilinearMap (RingHom.id F) V F) (e : ∀ i, W i ≃ₗ[F] V i) :
    sliceRank (T.compLinearMap (fun i ↦ (e i).toLinearMap)) = sliceRank T := by
  apply le_antisymm (sliceRank_compLinearMap_le hd T (fun i ↦ (e i).toLinearMap))
  have hback : (T.compLinearMap (fun i ↦ (e i).toLinearMap)).compLinearMap
      (fun i ↦ (e i).symm.toLinearMap) = T := by
    ext x
    simp
  conv_lhs => rw [← hback]
  exact sliceRank_compLinearMap_le hd _ (fun i ↦ (e i).symm.toLinearMap)

/-- Traditional rank is invariant under modewise linear equivalences. -/
theorem traditionalRank_compLinearEquiv {W : Fin d → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]
    [∀ i, Module.Finite F (V i)] [∀ i, Module.Finite F (W i)]
    (hd : 1 ≤ d) (T : MultilinearMap (RingHom.id F) V F) (e : ∀ i, W i ≃ₗ[F] V i) :
    traditionalRank (T.compLinearMap (fun i ↦ (e i).toLinearMap)) = traditionalRank T := by
  apply le_antisymm (traditionalRank_compLinearMap_le hd T (fun i ↦ (e i).toLinearMap))
  have hback : (T.compLinearMap (fun i ↦ (e i).toLinearMap)).compLinearMap
      (fun i ↦ (e i).symm.toLinearMap) = T := by
    ext x
    simp
  conv_lhs => rw [← hback]
  exact traditionalRank_compLinearMap_le hd _ (fun i ↦ (e i).symm.toLinearMap)

private lemma baseChangeTensor_sum {K : Type*} [CommSemiring K] (f : F →+* K)
    {n : Fin d → ℕ} {r : ℕ} (Ts : Fin r → DTensor F n) :
    baseChangeTensor f (∑ k, Ts k) = ∑ k, baseChangeTensor f (Ts k) := by
  induction r with
  | zero => simp [baseChangeTensor_zero]
  | succ r ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, baseChangeTensor_add, ih]

/-- Scalar extension to a larger field cannot increase traditional rank. -/
theorem traditionalRank_baseChangeTensor_le {K : Type*} [Field K] (f : F →+* K)
    {n : Fin d → ℕ} (hd : 1 ≤ d) (T : DTensor F n) :
    traditionalRank (baseChangeTensor f T) ≤ traditionalRank T := by
  obtain ⟨Ts, h1, hsum⟩ := exists_traditionalRank_decomp hd T
  refine traditionalRank_le_of_sum (fun k ↦ baseChangeTensor f (Ts k)) (fun k ↦ ?_) ?_
  · obtain ⟨g, hg⟩ := h1 k
    let gK : ∀ i : Fin d, (Fin (n i) → K) →ₗ[K] K := fun i ↦
      { toFun := fun v ↦ ∑ j : Fin (n i), f (g i (Pi.single j 1)) * v j
        map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c u ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring }
    refine ⟨gK, fun x ↦ ?_⟩
    simp only [baseChangeTensor, tensorOfArray_apply, arrayOfTensor_apply, hg, map_prod, gK,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
  · rw [← baseChangeTensor_sum, ← hsum]

/-- Scalar extension to a larger field cannot increase slice rank. -/
theorem sliceRank_baseChangeTensor_le {K : Type*} [Field K] (f : F →+* K)
    {n : Fin d → ℕ} (hd : 1 ≤ d) (T : DTensor F n) :
    sliceRank (baseChangeTensor f T) ≤ sliceRank T := by
  classical
  obtain ⟨Ts, h1, hsum⟩ := exists_sliceRank_decomp hd T
  refine sliceRank_le_of_sum (fun k ↦ baseChangeTensor f (Ts k)) (fun k ↦ ?_) ?_
  · obtain ⟨i, T₁, T₂, h⟩ := h1 k
    let T₁K : (Fin (n i) → K) →ₗ[K] K :=
      { toFun := fun v ↦ ∑ j : Fin (n i), f (T₁ (Pi.single j 1)) * v j
        map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c u ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring }
    let arr₂ : ((j : {j : Fin d // j ≠ i}) → Fin (n j.1)) → K := fun b ↦
      f (T₂ (fun j ↦ Pi.single (b j) 1))
    let T₂K : MultilinearMap (RingHom.id K) (fun j : {j : Fin d // j ≠ i} ↦ Fin (n j.1) → K) K :=
      { toFun := fun y ↦ ∑ b : (j : {j : Fin d // j ≠ i}) → Fin (n j.1),
          arr₂ b * ∏ j, y j (b j)
        map_update_add' := fun {_} y m u v ↦ by
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hsp (w : Fin (n m.1) → K) :
              ∏ j, Function.update y m w j (b j) =
                w (b m) * ∏ j ∈ Finset.univ.erase m, y j (b j) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m), Function.update_self]
            congr 1
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [hsp (u + v), hsp u, hsp v, Pi.add_apply]; ring
        map_update_smul' := fun {_} y m c u ↦ by
          simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hsp (w : Fin (n m.1) → K) :
              ∏ j, Function.update y m w j (b j) =
                w (b m) * ∏ j ∈ Finset.univ.erase m, y j (b j) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m), Function.update_self]
            congr 1
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [hsp (c • u), hsp u, Pi.smul_apply, smul_eq_mul]; ring }
    refine ⟨i, T₁K, T₂K, fun x ↦ ?_⟩
    simp only [baseChangeTensor, tensorOfArray_apply, arrayOfTensor_apply, h, map_mul,
      T₁K, T₂K, arr₂, LinearMap.coe_mk, AddHom.coe_mk, MultilinearMap.coe_mk]
    rw [Finset.sum_mul_sum]
    let eqv : ((j : Fin d) → Fin (n j)) ≃
        Fin (n i) × ((j : {j : Fin d // j ≠ i}) → Fin (n j.1)) :=
      { toFun := fun a ↦ (a i, fun j ↦ a j.1)
        invFun := fun p j ↦ if hj : j = i then hj ▸ p.1 else p.2 ⟨j, hj⟩
        left_inv := fun a ↦ by
          funext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        right_inv := fun ⟨a₀, b⟩ ↦ by
          refine Prod.ext (by simp) ?_
          funext j
          simp [j.2] }
    rw [← Fintype.sum_prod_type', ← eqv.sum_comp]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [eqv, Equiv.coe_fn_mk]
    have hprod : ∏ j : Fin d, x j (a j) =
        x i (a i) * ∏ j : {j : Fin d // j ≠ i}, x j.1 (a j.1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      symm
      exact Finset.prod_nbij (fun j : {j : Fin d // j ≠ i} ↦ j.1)
        (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
        (fun u _ v _ huv ↦ Subtype.ext huv)
        (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hprod]
    ring
  · rw [← baseChangeTensor_sum, ← hsum]

/-- The slice rank $\overline{\mathrm{SR}}(T)$ of a $d$-tensor over the algebraic closure
$\overline{\mathbb{F}}$. -/
noncomputable def algClosureSliceRank {n : Fin d → ℕ} (T : DTensor F n) : ℕ :=
  sliceRank (baseChangeTensor (algebraMap F (AlgebraicClosure F)) T)

theorem algClosureSliceRank_eq {n : Fin d → ℕ} (T : DTensor F n) :
    algClosureSliceRank T = sliceRank (baseChangeTensor (algebraMap F (AlgebraicClosure F)) T) := by
  rfl

/-- Slice rank over the algebraic closure is at most slice rank over the base field. -/
theorem algClosureSliceRank_le_sliceRank {n : Fin d → ℕ} (hd : 1 ≤ d) (T : DTensor F n) :
    algClosureSliceRank T ≤ sliceRank T :=
  sliceRank_baseChangeTensor_le (algebraMap F (AlgebraicClosure F)) hd T

end FiniteDimRank

/-! ### 2-tensors (matrices) and agreement with matrix rank -/

section MatrixRankAgreement

variable {F : Type*} [Field F] {m n : ℕ}

private def pairVec {m n : ℕ} (u : Fin m → F) (v : Fin n → F) :
    (k : Fin 2) → Fin (![m, n] k) → F :=
  fun k ↦ match k with | 0 => u | 1 => v

private def pairForm {m n : ℕ} (f₀ : (Fin m → F) →ₗ[F] F) (f₁ : (Fin n → F) →ₗ[F] F) :
    (k : Fin 2) → (Fin (![m, n] k) → F) →ₗ[F] F :=
  fun k ↦ match k with | 0 => f₀ | 1 => f₁

/-- The $2$-tensor $T(x, y) = \sum_{i,j} M_{ij} x_i y_j$ associated to an $m \times n$ matrix $M$
as a $2$-tensor. -/
def tensorOfMatrix (M : Matrix (Fin m) (Fin n) F) : DTensor F ![m, n] :=
  tensorOfArray (fun a ↦ M (a 0) (a 1))

theorem arrayOfTensor_tensorOfMatrix (M : Matrix (Fin m) (Fin n) F)
    (a : (i : Fin 2) → Fin (![m, n] i)) :
    arrayOfTensor (tensorOfMatrix M) a = M (a 0) (a 1) := by
  exact congrFun (arrayOfTensor_tensorOfArray (fun a : (i : Fin 2) → Fin (![m, n] i) ↦
    M (a 0) (a 1))) a

theorem tensorOfMatrix_apply (M : Matrix (Fin m) (Fin n) F)
    (x : (i : Fin 2) → Fin (![m, n] i) → F) :
    tensorOfMatrix M x = ∑ i : Fin m, ∑ j : Fin n, M i j * x 0 i * x 1 j := by
  simp only [tensorOfMatrix, tensorOfArray_apply, Fin.prod_univ_two]
  let e : ((i : Fin 2) → Fin (![m, n] i)) ≃ Fin m × Fin n :=
    { toFun := fun a ↦ (a 0, a 1)
      invFun := fun p i ↦ match i with | 0 => p.1 | 1 => p.2
      left_inv := fun a ↦ by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← Fintype.sum_prod_type', ← e.sum_comp]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [e, Equiv.coe_fn_mk]
  ring

private lemma matrix_rank_add_le (A B : Matrix (Fin m) (Fin n) F) :
    (A + B).rank ≤ A.rank + B.rank := by
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_add, LinearMap.add_apply]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ x) (LinearMap.mem_range_self _ x)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  have hmono := Submodule.finrank_mono hle
  change Module.finrank F (LinearMap.range (A + B).mulVecLin) ≤
    Module.finrank F (LinearMap.range A.mulVecLin) + Module.finrank F (LinearMap.range B.mulVecLin)
  omega

private lemma matrix_of_traditionalRankOne {T : DTensor F ![m, n]}
    (h : IsTraditionalRankOne T) :
    (Matrix.of fun i j ↦ T (pairVec (Pi.single i 1) (Pi.single j 1))).rank ≤ 1 := by
  obtain ⟨f, hf⟩ := h
  let u : Fin m → F := fun i ↦ f 0 (Pi.single i 1)
  let v : Fin n → F := fun j ↦ f 1 (Pi.single j 1)
  have hM : (Matrix.of fun i j ↦ T (pairVec (Pi.single i 1) (Pi.single j 1))) =
      Matrix.vecMulVec u v := by
    ext i j
    simp only [Matrix.of_apply, hf, Fin.prod_univ_two, pairVec, u, v, Matrix.vecMulVec_apply]
    rfl
  rw [hM]
  exact Matrix.rank_vecMulVec_le u v

private lemma linearMap_of_subsingleton_multilinear {ι : Type*} [DecidableEq ι]
    {W : ι → Type*} [∀ i, AddCommMonoid (W i)] [∀ i, Module F (W i)]
    (T : MultilinearMap (RingHom.id F) W F) (i₀ : ι) (huniq : ∀ j : ι, j = i₀) :
    ∀ x : ∀ j, W j, T x = T.toLinearMap (fun _ ↦ 0) i₀ (x i₀) := by
  intro x
  change T x = T (Function.update (fun _ ↦ 0) i₀ (x i₀))
  congr 1
  funext j
  obtain rfl := huniq j
  simp

private lemma isTraditionalRankOne_of_isPartitionRankOne_two {T : DTensor F ![m, n]}
    (h : IsPartitionRankOne T) : IsTraditionalRankOne T := by
  classical
  obtain ⟨S, hS1, hS2, T₁, T₂, hT⟩ := h
  have hcard : S.card = 1 := by omega
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
  fin_cases i
  · have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := Finset.mem_singleton_self 0
    have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
    let f₀ : (Fin m → F) →ₗ[F] F := T₁.toLinearMap (fun _ ↦ 0) ⟨0, h0⟩
    let f₁ : (Fin n → F) →ₗ[F] F := T₂.toLinearMap (fun _ ↦ 0) ⟨1, h1⟩
    refine ⟨pairForm f₀ f₁, fun x ↦ ?_⟩
    rw [hT x, Fin.prod_univ_two]
    have hT1 := linearMap_of_subsingleton_multilinear T₁ ⟨0, h0⟩
      (fun k ↦ Subtype.ext (Finset.mem_singleton.mp k.2)) (fun k ↦ x k.1)
    have hT2 := linearMap_of_subsingleton_multilinear T₂ ⟨1, h1⟩
      (fun k ↦ Subtype.ext (by
        have hk := Finset.notMem_singleton.mp k.2; fin_cases k; simp_all))
      (fun k ↦ x k.1)
    rw [hT1, hT2]
    rfl
  · have h1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := Finset.mem_singleton_self 1
    have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
    let f₁ : (Fin n → F) →ₗ[F] F := T₁.toLinearMap (fun _ ↦ 0) ⟨1, h1⟩
    let f₀ : (Fin m → F) →ₗ[F] F := T₂.toLinearMap (fun _ ↦ 0) ⟨0, h0⟩
    refine ⟨pairForm f₀ f₁, fun x ↦ ?_⟩
    rw [hT x, Fin.prod_univ_two, mul_comm]
    have hT1 := linearMap_of_subsingleton_multilinear T₁ ⟨1, h1⟩
      (fun k ↦ Subtype.ext (Finset.mem_singleton.mp k.2)) (fun k ↦ x k.1)
    have hT2 := linearMap_of_subsingleton_multilinear T₂ ⟨0, h0⟩
      (fun k ↦ Subtype.ext (by
        have hk := Finset.notMem_singleton.mp k.2; fin_cases k; simp_all))
      (fun k ↦ x k.1)
    rw [hT1, hT2]
    rfl

/-- Traditional rank of a $2$-tensor agrees with usual matrix rank. -/
theorem traditionalRank_eq_matrixRank (M : Matrix (Fin m) (Fin n) F) :
    traditionalRank (tensorOfMatrix M) = M.rank := by
  classical
  apply le_antisymm
  · let r := M.rank
    let R := LinearMap.range M.mulVecLin
    have hr : Module.finrank F R = r := rfl
    let b : Module.Basis (Fin r) F R := (Module.finBasis F R).reindex (finCongr hr)
    let u : Fin r → Fin m → F := fun k ↦ (b k : Fin m → F)
    let v : Fin r → Fin n → F := fun k j ↦
      b.repr ⟨M.mulVecLin (Pi.single j 1), LinearMap.mem_range_self _ _⟩ k
    have hM : M = ∑ k : Fin r, Matrix.vecMulVec (u k) (v k) := by
      ext i j
      rw [Matrix.sum_apply]
      have hcol : M.mulVecLin (Pi.single j 1) = ∑ k : Fin r, v k j • u k := by
        have hrepr := b.sum_repr ⟨M.mulVecLin (Pi.single j 1), LinearMap.mem_range_self _ _⟩
        have hval : (↑(∑ k : Fin r, b.repr ⟨M.mulVecLin (Pi.single j 1),
            LinearMap.mem_range_self _ _⟩ k • b k) : Fin m → F) = M.mulVecLin (Pi.single j 1) :=
          congrArg Subtype.val hrepr
        rw [← hval, Submodule.coe_sum]
        rfl
      have hi := congrFun hcol i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] at hi
      rw [hi]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Matrix.vecMulVec_apply, mul_comm]
    refine traditionalRank_le_of_sum
      (fun k : Fin r ↦ tensorOfMatrix (Matrix.vecMulVec (u k) (v k))) (fun k ↦ ?_) ?_
    · refine ⟨pairForm (dotProductEquiv F (Fin m) (u k)) (dotProductEquiv F (Fin n) (v k)),
        fun x ↦ ?_⟩
      rw [tensorOfMatrix_apply, Fin.prod_univ_two]
      change ∑ i : Fin m, ∑ j : Fin n, (u k i * v k j) * x 0 i * x 1 j =
        (∑ i : Fin m, u k i * x 0 i) * (∑ j : Fin n, v k j * x 1 j)
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    · ext x
      rw [multilinear_sum_apply, tensorOfMatrix_apply]
      have hMx (i : Fin m) (j : Fin n) : M i j = ∑ k : Fin r, Matrix.vecMulVec (u k) (v k) i j := by
        simpa [Matrix.sum_apply] using congrFun (congrFun hM i) j
      simp_rw [tensorOfMatrix_apply]
      calc ∑ i : Fin m, ∑ j : Fin n, M i j * x 0 i * x 1 j
          = ∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin r,
              Matrix.vecMulVec (u k) (v k) i j * x 0 i * x 1 j := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hMx, Finset.sum_mul, Finset.sum_mul]
        _ = ∑ i : Fin m, ∑ k : Fin r, ∑ j : Fin n,
              Matrix.vecMulVec (u k) (v k) i j * x 0 i * x 1 j := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ k : Fin r, ∑ i : Fin m, ∑ j : Fin n,
              Matrix.vecMulVec (u k) (v k) i j * x 0 i * x 1 j := Finset.sum_comm
  · obtain ⟨Ts, h1, hsum⟩ := exists_traditionalRank_decomp (by omega) (tensorOfMatrix M)
    let As : Fin (traditionalRank (tensorOfMatrix M)) → Matrix (Fin m) (Fin n) F := fun k ↦
      Matrix.of fun i j ↦ Ts k (pairVec (Pi.single i 1) (Pi.single j 1))
    have hMsum : M = ∑ k, As k := by
      ext i j
      rw [Matrix.sum_apply]
      have hev := congrFun (congrArg DFunLike.coe hsum)
        (pairVec (Pi.single i 1) (Pi.single j 1))
      rw [tensorOfMatrix_apply, multilinear_sum_apply] at hev
      have hlhs : ∑ i' : Fin m, ∑ j' : Fin n,
          M i' j' * (Pi.single i (1 : F) : Fin m → F) i' *
            (Pi.single j (1 : F) : Fin n → F) j' = M i j := by
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro j' _ hj'; simp [hj']
          · intro hj; exact (hj (Finset.mem_univ j)).elim
        · intro i' _ hi'; simp [hi']
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      simpa [As, pairVec, hlhs] using hev
    have hsub : ∀ {s : ℕ} (Bs : Fin s → Matrix (Fin m) (Fin n) F),
        (∀ k, (Bs k).rank ≤ 1) → (∑ k, Bs k).rank ≤ s := by
      intro s Bs hBs
      induction s with
      | zero => simp
      | succ s ih =>
        rw [Fin.sum_univ_castSucc]
        exact (matrix_rank_add_le _ _).trans (Nat.add_le_add (ih _ fun k ↦ hBs _) (hBs _))
    calc M.rank = (∑ k, As k).rank := congrArg Matrix.rank hMsum
      _ ≤ traditionalRank (tensorOfMatrix M) := hsub As fun k ↦ matrix_of_traditionalRankOne (h1 k)

/-- For $2$-tensors (matrices), partition rank equals traditional rank and matrix rank. -/
theorem partitionRank_eq_matrixRank (M : Matrix (Fin m) (Fin n) F) :
    partitionRank (tensorOfMatrix M) = M.rank := by
  apply le_antisymm
  · exact (partitionRank_le_sliceRank (by omega) _).trans
      ((sliceRank_le_traditionalRank (by omega) _).trans (traditionalRank_eq_matrixRank M).le)
  · rw [← traditionalRank_eq_matrixRank M]
    obtain ⟨Ts, h1, hsum⟩ := exists_partitionRank_decomp (by omega) (tensorOfMatrix M)
    exact traditionalRank_le_of_sum Ts
      (fun k ↦ isTraditionalRankOne_of_isPartitionRankOne_two (h1 k)) hsum

/-- For $2$-tensors (matrices), slice rank agrees with matrix rank. -/
theorem sliceRank_eq_matrixRank (M : Matrix (Fin m) (Fin n) F) :
    sliceRank (tensorOfMatrix M) = M.rank := by
  apply le_antisymm
  · exact (sliceRank_le_traditionalRank (by omega) _).trans (traditionalRank_eq_matrixRank M).le
  · exact (partitionRank_eq_matrixRank M).ge.trans (partitionRank_le_sliceRank (by omega) _)

end MatrixRankAgreement

/-! ### Matrix spaces as 3-tensors -/

section MatrixSpace

variable {F : Type*} [Field F] {m n : ℕ}

/-- The three ambient vector spaces $(L, \mathbb{F}^m, \mathbb{F}^n)$ for the canonical 3-tensor
of a matrix subspace $L \subseteq \mathbb{F}^{m \times n}$. -/
abbrev MatrixSpaceModes (L : Submodule F (Matrix (Fin m) (Fin n) F)) : Fin 3 → Type _
  | 0 => L
  | 1 => Fin m → F
  | 2 => Fin n → F

instance instAddCommGroupMatrixSpaceModes (L : Submodule F (Matrix (Fin m) (Fin n) F)) :
    ∀ k : Fin 3, AddCommGroup (MatrixSpaceModes L k)
  | 0 => inferInstanceAs (AddCommGroup L)
  | 1 => inferInstanceAs (AddCommGroup (Fin m → F))
  | 2 => inferInstanceAs (AddCommGroup (Fin n → F))

instance instModuleMatrixSpaceModes (L : Submodule F (Matrix (Fin m) (Fin n) F)) :
    ∀ k : Fin 3, Module F (MatrixSpaceModes L k)
  | 0 => inferInstanceAs (Module F L)
  | 1 => inferInstanceAs (Module F (Fin m → F))
  | 2 => inferInstanceAs (Module F (Fin n → F))

instance instModuleFiniteMatrixSpaceModes (L : Submodule F (Matrix (Fin m) (Fin n) F)) :
    ∀ k : Fin 3, Module.Finite F (MatrixSpaceModes L k)
  | 0 => inferInstanceAs (Module.Finite F L)
  | 1 => inferInstanceAs (Module.Finite F (Fin m → F))
  | 2 => inferInstanceAs (Module.Finite F (Fin n → F))

/-- The canonical 3-tensor associated to a subspace $L \subseteq \mathbb{F}^{m \times n}$,
acting on $L \times \mathbb{F}^m \times \mathbb{F}^n \to \mathbb{F}$ by
$(M, y, z) \mapsto y^T M z$. -/
def matrixSpaceTensor (L : Submodule F (Matrix (Fin m) (Fin n) F)) :
    MultilinearMap (RingHom.id F) (MatrixSpaceModes L) F where
  toFun x := ∑ i : Fin m, ∑ j : Fin n, (x 0 : Matrix (Fin m) (Fin n) F) i j * x 1 i * x 2 j
  map_update_add' := fun {_} x k u v ↦ by
    fin_cases k
    · have h10 : (1 : Fin 3) ≠ 0 := by omega
      have h20 : (2 : Fin 3) ≠ 0 := by omega
      simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne h10,
        Function.update_of_ne h20]
      change ∑ i : Fin m, ∑ j : Fin n, ((u : Matrix _ _ F) i j + (v : Matrix _ _ F) i j) *
          x 1 i * x 2 j = _
      simp only [add_mul, Finset.sum_add_distrib]
    · have h01 : (0 : Fin 3) ≠ 1 := by omega
      have h21 : (2 : Fin 3) ≠ 1 := by omega
      simp only [Fin.mk_one, Function.update_self, Function.update_of_ne h01,
        Function.update_of_ne h21]
      change ∑ i : Fin m, ∑ j : Fin n, (x 0 : Matrix _ _ F) i j * (u i + v i) * x 2 j = _
      simp only [mul_add, add_mul, Finset.sum_add_distrib]
    · have h02 : (0 : Fin 3) ≠ 2 := by omega
      have h12 : (1 : Fin 3) ≠ 2 := by omega
      simp only [Fin.reduceFinMk, Function.update_self, Function.update_of_ne h02,
        Function.update_of_ne h12]
      change ∑ i : Fin m, ∑ j : Fin n, (x 0 : Matrix _ _ F) i j * x 1 i * (u j + v j) = _
      simp only [mul_add, Finset.sum_add_distrib]
  map_update_smul' := fun {_} x k c u ↦ by
    fin_cases k
    · have h10 : (1 : Fin 3) ≠ 0 := by omega
      have h20 : (2 : Fin 3) ≠ 0 := by omega
      simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne h10,
        Function.update_of_ne h20, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      change (c * (u : Matrix _ _ F) i j) * x 1 i * x 2 j =
        c * ((u : Matrix _ _ F) i j * x 1 i * x 2 j)
      ring
    · have h01 : (0 : Fin 3) ≠ 1 := by omega
      have h21 : (2 : Fin 3) ≠ 1 := by omega
      simp only [Fin.mk_one, Function.update_self, Function.update_of_ne h01,
        Function.update_of_ne h21, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      change (x 0 : Matrix _ _ F) i j * (c * u i) * x 2 j =
        c * ((x 0 : Matrix _ _ F) i j * u i * x 2 j)
      ring
    · have h02 : (0 : Fin 3) ≠ 2 := by omega
      have h12 : (1 : Fin 3) ≠ 2 := by omega
      simp only [Fin.reduceFinMk, Function.update_self, Function.update_of_ne h02,
        Function.update_of_ne h12, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      change (x 0 : Matrix _ _ F) i j * x 1 i * (c * u j) =
        c * ((x 0 : Matrix _ _ F) i j * x 1 i * u j)
      ring

theorem matrixSpaceTensor_apply (L : Submodule F (Matrix (Fin m) (Fin n) F))
    (x : (k : Fin 3) → MatrixSpaceModes L k) :
    matrixSpaceTensor L x =
      ∑ i : Fin m, ∑ j : Fin n, (x 0 : Matrix (Fin m) (Fin n) F) i j * x 1 i * x 2 j := by
  rfl

/-- The slice rank $\mathrm{SR}(L)$ of a matrix subspace $L \subseteq \mathbb{F}^{m \times n}$. -/
noncomputable def matrixSpaceSliceRank (L : Submodule F (Matrix (Fin m) (Fin n) F)) : ℕ :=
  sliceRank (matrixSpaceTensor L)

theorem matrixSpaceSliceRank_eq {m n : ℕ} (L : Submodule F (Matrix (Fin m) (Fin n) F)) :
    matrixSpaceSliceRank L = sliceRank (matrixSpaceTensor L) := by
  rfl

private def tripleVec {n₁ n₂ n₃ : ℕ} (x : Fin n₁ → F) (y : Fin n₂ → F) (z : Fin n₃ → F) :
    (idx : Fin 3) → Fin (![n₁, n₂, n₃] idx) → F :=
  fun idx ↦ match idx with | 0 => x | 1 => y | 2 => z

/-- The slice matrix $T(x, \cdot, \cdot) \in \mathbb{F}^{n_2 \times n_3}$ of a $3$-tensor $T$. -/
def sliceMatrix {n₁ n₂ n₃ : ℕ} (T : DTensor F ![n₁, n₂, n₃]) (x : Fin n₁ → F) :
    Matrix (Fin n₂) (Fin n₃) F :=
  Matrix.of fun j k ↦ T (tripleVec x (Pi.single j 1) (Pi.single k 1))

/-- The linear map $x \mapsto T(x, \cdot, \cdot)$ from $\mathbb{F}^{n_1}$ to
$\mathbb{F}^{n_2 \times n_3}$. -/
def sliceMatrixLinearMap {n₁ n₂ n₃ : ℕ} (T : DTensor F ![n₁, n₂, n₃]) :
    (Fin n₁ → F) →ₗ[F] Matrix (Fin n₂) (Fin n₃) F where
  toFun := sliceMatrix T
  map_add' x y := by
    ext j k
    simp only [sliceMatrix, Matrix.of_apply, Matrix.add_apply]
    let ℓ : (Fin (![n₁, n₂, n₃] 0) → F) →ₗ[F] F :=
      T.toLinearMap (tripleVec 0 (Pi.single j 1) (Pi.single k 1)) 0
    have hℓ (w : Fin n₁ → F) :
        T (tripleVec w (Pi.single j 1) (Pi.single k 1)) = ℓ w := by
      change T (tripleVec w (Pi.single j 1) (Pi.single k 1)) =
        T (Function.update (tripleVec 0 (Pi.single j 1) (Pi.single k 1)) 0 w)
      congr 1; funext idx; fin_cases idx <;> rfl
    rw [hℓ (x + y), hℓ x, hℓ y]
    exact ℓ.map_add x y
  map_smul' c x := by
    ext j k
    simp only [sliceMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    let ℓ : (Fin (![n₁, n₂, n₃] 0) → F) →ₗ[F] F :=
      T.toLinearMap (tripleVec 0 (Pi.single j 1) (Pi.single k 1)) 0
    have hℓ (w : Fin n₁ → F) :
        T (tripleVec w (Pi.single j 1) (Pi.single k 1)) = ℓ w := by
      change T (tripleVec w (Pi.single j 1) (Pi.single k 1)) =
        T (Function.update (tripleVec 0 (Pi.single j 1) (Pi.single k 1)) 0 w)
      congr 1; funext idx; fin_cases idx <;> rfl
    rw [hℓ (c • x), hℓ x]
    exact ℓ.map_smul c (x : Fin (![n₁, n₂, n₃] 0) → F)

theorem sliceMatrixLinearMap_apply {n₁ n₂ n₃ : ℕ} (T : DTensor F ![n₁, n₂, n₃])
    (x : Fin n₁ → F) :
    sliceMatrixLinearMap T x = sliceMatrix T x := by
  rfl

/-- The matrix space $L_T = \mathrm{range}(x \mapsto T(x, \cdot, \cdot))$ of a 3-tensor $T$. -/
def sliceSpace {n₁ n₂ n₃ : ℕ} (T : DTensor F ![n₁, n₂, n₃]) :
    Submodule F (Matrix (Fin n₂) (Fin n₃) F) :=
  LinearMap.range (sliceMatrixLinearMap T)

theorem sliceSpace_eq_range {n₁ n₂ n₃ : ℕ} (T : DTensor F ![n₁, n₂, n₃]) :
    sliceSpace T = LinearMap.range (sliceMatrixLinearMap T) := by
  rfl

theorem tensor_apply_eq_sliceMatrix {n₁ n₂ n₃ : ℕ} (T : DTensor F ![n₁, n₂, n₃])
    (x : (idx : Fin 3) → Fin (![n₁, n₂, n₃] idx) → F) :
    T x = ∑ j : Fin n₂, ∑ k : Fin n₃, sliceMatrix T (x 0) j k * x 1 j * x 2 k := by
  classical
  let x₀ : Fin n₁ → F := x 0
  let x₁ : Fin n₂ → F := x 1
  let x₂ : Fin n₃ → F := x 2
  conv_lhs => rw [← tensorOfArray_arrayOfTensor T]
  simp only [tensorOfArray_apply, arrayOfTensor_apply, Fin.prod_univ_three]
  let e : ((idx : Fin 3) → Fin (![n₁, n₂, n₃] idx)) ≃ Fin n₁ × Fin n₂ × Fin n₃ :=
    { toFun := fun a ↦ (a 0, a 1, a 2)
      invFun := fun p idx ↦ match idx with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
      left_inv := fun a ↦ by funext idx; fin_cases idx <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have h1 : ∑ a : (idx : Fin 3) → Fin (![n₁, n₂, n₃] idx),
      T (fun idx ↦ Pi.single (a idx) 1) * (x 0 (a 0) * x 1 (a 1) * x 2 (a 2)) =
      ∑ p : Fin n₁ × Fin n₂ × Fin n₃,
        T (fun idx ↦ Pi.single (e.symm p idx) 1) * (x₀ p.1 * x₁ p.2.1 * x₂ p.2.2) := by
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun p _ ↦ rfl
  rw [h1, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  change ∑ i : Fin n₁, ∑ j : Fin n₂, ∑ k : Fin n₃,
      T (fun idx ↦ Pi.single (e.symm (i, j, k) idx) 1) * (x₀ i * x₁ j * x₂ k) =
    ∑ j : Fin n₂, ∑ k : Fin n₃, sliceMatrix T x₀ j k * x₁ j * x₂ k
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hx0 : x₀ = ∑ i : Fin n₁, x₀ i • Pi.single i (1 : F) := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  have hslice : sliceMatrix T x₀ j k =
      ∑ i : Fin n₁, x₀ i * T (tripleVec (Pi.single i 1) (Pi.single j 1) (Pi.single k 1)) := by
    change sliceMatrixLinearMap T x₀ j k = _
    conv_lhs => rw [hx0]
    rw [map_sum]
    simp only [Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul]
    rfl
  rw [hslice, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfun : (fun idx : Fin 3 ↦ Pi.single (e.symm (i, j, k) idx) (1 : F)) =
      tripleVec (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) := by
    funext idx; fin_cases idx <;> rfl
  rw [hfun]
  ring

/-- The slice rank of a 3-tensor equals the slice rank of its matrix space $L_T$. -/
theorem sliceRank_eq_matrixSpaceSliceRank {n₁ n₂ n₃ : ℕ} (T : DTensor F ![n₁, n₂, n₃]) :
    sliceRank T = matrixSpaceSliceRank (sliceSpace T) := by
  classical
  let φ : (Fin n₁ → F) →ₗ[F] sliceSpace T := (sliceMatrixLinearMap T).rangeRestrict
  have hsurj : Function.Surjective φ := fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_rightInverse_of_surjective φ (LinearMap.range_eq_top.mpr hsurj)
  let f : ∀ idx : Fin 3, (Fin (![n₁, n₂, n₃] idx) → F) →ₗ[F] MatrixSpaceModes (sliceSpace T) idx :=
    fun idx ↦ match idx with | 0 => φ | 1 => LinearMap.id | 2 => LinearMap.id
  let g : ∀ idx : Fin 3, MatrixSpaceModes (sliceSpace T) idx →ₗ[F] (Fin (![n₁, n₂, n₃] idx) → F) :=
    fun idx ↦ match idx with | 0 => ψ | 1 => LinearMap.id | 2 => LinearMap.id
  apply le_antisymm
  · have hT : T = (matrixSpaceTensor (sliceSpace T)).compLinearMap f := by
      ext x
      rw [tensor_apply_eq_sliceMatrix]
      rfl
    conv_lhs => rw [hT]
    exact sliceRank_compLinearMap_le (by decide) _ f
  · have hL : matrixSpaceTensor (sliceSpace T) = T.compLinearMap g := by
      ext x
      rw [MultilinearMap.compLinearMap_apply, tensor_apply_eq_sliceMatrix, matrixSpaceTensor_apply]
      have h0 : sliceMatrix T (ψ (x 0)) = (x 0 : Matrix (Fin n₂) (Fin n₃) F) :=
        congrArg Subtype.val (LinearMap.congr_fun hψ (x 0))
      change ∑ i : Fin n₂, ∑ j : Fin n₃, (x 0 : Matrix _ _ F) i j * x 1 i * x 2 j =
        ∑ i : Fin n₂, ∑ j : Fin n₃, sliceMatrix T (ψ (x 0)) i j * x 1 i * x 2 j
      rw [h0]
    rw [matrixSpaceSliceRank, hL]
    exact sliceRank_compLinearMap_le (by decide) _ g

end MatrixSpace

end CslibFrontier.Foundations.LinearAlgebra.Tensor
