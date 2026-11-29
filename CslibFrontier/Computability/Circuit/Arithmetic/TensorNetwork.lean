/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Tensor Networks, Multilinear Maps, and Contraction Invariance

This module develops a foundational framework for finite-dimensional tensors, multilinear maps,
hypergraph tensor networks, and tensor network contraction over arbitrary commutative semirings:

- **Indexed modes, positions, and volumes**: finite sets of indexed modes with positive lengths
  (`Pos`, `FullPos`), mode-subset volumes (`vol`), restriction/extension/padding of positions,
  matrix flattenings across mode bipartitions (`flattening`), and Kronecker powers
  (`kroneckerPow`).
- **Socketed multilinear maps**: `SocketSpec` and `SocketMap`, the canonical correspondence
  between multilinear maps and fine-grained tensors (`hatTensor`, `ofHatTensor`,
  `apply_eq_sum_hatTensor`, `hatTensor_ofHatTensor`, `ofHatTensor_hatTensor`), and conversion
  from multilinear maps to multilinear forms (`mapToForm`).
- **Hypergraph networks and tensor networks**: nondegenerate hypergraph networks (`Network`),
  looplessness (`Network.IsLoopless`), induced subnetworks (`Network.induce`), vertex-subset
  contraction (`Network.contract`, `Network.IsLoopless.contract`), tensor networks
  (`TensorNetwork`), global contraction value (`TensorNetwork.value`), and contraction invariance
  (`TensorNetwork.value_contract`).

## Main definitions

* `Pos`, `FullPos`, `vol`: positions and volumes for finite sets of indexed modes.
* `flattening`, `kroneckerPow`: matrix flattenings and Kronecker powers of tensors.
* `SocketSpec`, `SocketMap`, `hatTensor`, `ofHatTensor`, `mapToForm`: socketed multilinear maps
  and their associated tensors and multilinear forms.
* `Network`, `Network.induce`, `Network.contract`: hypergraph networks, induced subnetworks, and
  vertex-subset contractions.
* `TensorNetwork`, `TensorNetwork.value`, `TensorNetwork.induce`, `TensorNetwork.contract`:
  tensor networks and contraction operations.

## Main results

* `apply_eq_sum_hatTensor`, `hatTensor_ofHatTensor`, `ofHatTensor_hatTensor`: canonical bijection
  between socketed multilinear maps and fine-grained tensors.
* `Network.IsLoopless.contract`: contracting a vertex subset preserves looplessness.
* `TensorNetwork.value_contract`: contracting any nonempty vertex subset preserves the global
  tensor represented by a tensor network.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open Finset

universe u v w

/-! ### 1. Indexed modes, positions, and volumes -/

section Positions

variable {E : Type u}

/-- Positions restricted to a subset `S` of indexed modes with lengths `dim`. -/
public abbrev Pos (dim : E → ℕ) (S : Finset E) : Type u :=
  (e : S) → Fin (dim e.1)

/-- Full positions across all modes in `E`. -/
public abbrev FullPos (dim : E → ℕ) : Type u :=
  (e : E) → Fin (dim e)

/-- The volume of a subset `S` of modes: the product of their lengths. -/
@[expose] def vol (dim : E → ℕ) (S : Finset E) : ℕ :=
  ∏ e ∈ S, dim e

theorem vol_empty (dim : E → ℕ) : vol dim (∅ : Finset E) = 1 := by
  simp [vol]

theorem vol_singleton (dim : E → ℕ) (e : E) : vol dim {e} = dim e := by
  simp [vol]

theorem vol_pos {dim : E → ℕ} (hdim : ∀ e, 0 < dim e) (S : Finset E) :
    0 < vol dim S :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun e _ => Nat.ne_of_gt (hdim e))

theorem vol_mono {dim : E → ℕ} (hdim : ∀ e, 0 < dim e) {S T : Finset E} (hST : S ⊆ T) :
    vol dim S ≤ vol dim T := by
  classical
  have hsplit : T = S ∪ (T \ S) := (Finset.union_sdiff_of_subset hST).symm
  rw [vol, vol, hsplit, Finset.prod_union Finset.disjoint_sdiff]
  exact Nat.le_mul_of_pos_right _ (vol_pos hdim _)

theorem vol_union_of_disjoint [DecidableEq E] (dim : E → ℕ) {S T : Finset E}
    (h : Disjoint S T) : vol dim (S ∪ T) = vol dim S * vol dim T :=
  Finset.prod_union h

theorem vol_union_le [DecidableEq E] {dim : E → ℕ} (hdim : ∀ e, 0 < dim e) (S T : Finset E) :
    vol dim (S ∪ T) ≤ vol dim S * vol dim T := by
  have h1 : S ∪ T = S ∪ (T \ S) := (Finset.union_sdiff_self_eq_union).symm
  rw [vol, vol, vol, h1, Finset.prod_union Finset.disjoint_sdiff]
  exact Nat.mul_le_mul_left _ (vol_mono hdim Finset.sdiff_subset)

theorem card_pos_eq_vol [DecidableEq E] (dim : E → ℕ) (S : Finset E) :
    Fintype.card (Pos dim S) = vol dim S := by
  simp [vol, Finset.prod_attach]

/-- Restrict a full position to a subset of modes. -/
@[expose] def restrictPos {dim : E → ℕ} {S : Finset E} (j : FullPos dim) : Pos dim S :=
  fun e => j e.1

/-- Combine positions on a subset `B` and its complement `Bᶜ` into a full position. -/
@[expose] def extendPos [Fintype E] [DecidableEq E] {dim : E → ℕ} {B : Finset E}
    (i : Pos dim B) (j : Pos dim Bᶜ) : FullPos dim :=
  fun e => if h : e ∈ B then i ⟨e, h⟩ else j ⟨e, Finset.mem_compl.mpr h⟩

@[simp] theorem extendPos_of_mem [Fintype E] [DecidableEq E] {dim : E → ℕ} {B : Finset E}
    (i : Pos dim B) (j : Pos dim Bᶜ) {e : E} (he : e ∈ B) :
    extendPos i j e = i ⟨e, he⟩ := by
  simp [extendPos, he]

@[simp] theorem extendPos_of_notMem [Fintype E] [DecidableEq E] {dim : E → ℕ} {B : Finset E}
    (i : Pos dim B) (j : Pos dim Bᶜ) {e : E} (he : e ∉ B) :
    extendPos i j e = j ⟨e, Finset.mem_compl.mpr he⟩ := by
  simp [extendPos, he]

@[simp] theorem restrictPos_extendPos [Fintype E] [DecidableEq E] {dim : E → ℕ} {B : Finset E}
    (i : Pos dim B) (j : Pos dim Bᶜ) :
    restrictPos (S := B) (extendPos i j) = i := by
  funext ⟨e, he⟩
  simp [restrictPos, extendPos, he]

@[simp] theorem restrictPos_compl_extendPos [Fintype E] [DecidableEq E] {dim : E → ℕ}
    {B : Finset E} (i : Pos dim B) (j : Pos dim Bᶜ) :
    restrictPos (S := Bᶜ) (extendPos i j) = j := by
  funext ⟨e, he⟩
  have hnot : e ∉ B := Finset.mem_compl.mp he
  simp [restrictPos, extendPos, hnot]

/-- Equivalence splitting `FullPos dim` into `Pos dim B × Pos dim Bᶜ`. -/
@[expose] def fullPosEquiv [Fintype E] [DecidableEq E] (dim : E → ℕ) (B : Finset E) :
    FullPos dim ≃ Pos dim B × Pos dim Bᶜ where
  toFun j := (restrictPos j, restrictPos j)
  invFun p := extendPos p.1 p.2
  left_inv j := by
    funext e
    by_cases h : e ∈ B <;> simp [extendPos, restrictPos, h]
  right_inv p := by
    ext ⟨e, he⟩
    · simp [restrictPos, extendPos, he]
    · have hnot : e ∉ B := Finset.mem_compl.mp he
      simp [restrictPos, extendPos, hnot]

/-- Combine positions on two disjoint subsets `S` and `T` into a position on `S ∪ T`. -/
@[expose] def unionPos [DecidableEq E] {dim : E → ℕ} {S T : Finset E}
    (i : Pos dim S) (j : Pos dim T) : Pos dim (S ∪ T) :=
  fun ⟨e, he⟩ =>
    if h : e ∈ S then i ⟨e, h⟩
    else j ⟨e, (Finset.mem_union.mp he).resolve_left h⟩

/-- Equivalence splitting `Pos dim (S ∪ T)` into `Pos dim S × Pos dim T` for disjoint `S, T`. -/
@[expose] def posUnionEquiv [DecidableEq E] (dim : E → ℕ) {S T : Finset E} (hST : Disjoint S T) :
    Pos dim (S ∪ T) ≃ Pos dim S × Pos dim T where
  toFun f :=
    (fun ⟨e, he⟩ => f ⟨e, Finset.mem_union_left T he⟩,
     fun ⟨e, he⟩ => f ⟨e, Finset.mem_union_right S he⟩)
  invFun p := unionPos p.1 p.2
  left_inv f := by
    funext ⟨e, he⟩
    by_cases h : e ∈ S <;> simp [unionPos, h]
  right_inv p := by
    ext ⟨e, he⟩
    · simp [unionPos, he]
    · have hnot : e ∉ S := Finset.disjoint_right.mp hST he
      simp [unionPos, hnot]

/-- Standard basis vector at position `a`. -/
@[expose] def basisVec {α : Type u} [DecidableEq α] {F : Type v} [Zero F] [One F] (a : α) :
    α → F :=
  fun b => if b = a then 1 else 0

@[simp] theorem basisVec_self {α : Type u} [DecidableEq α] {F : Type v} [Zero F] [One F]
    (a : α) : basisVec (F := F) a a = 1 := by
  simp [basisVec]

theorem basisVec_of_ne {α : Type u} [DecidableEq α] {F : Type v} [Zero F] [One F]
    {a b : α} (h : b ≠ a) : basisVec (F := F) a b = 0 := by
  simp [basisVec, h]

theorem fun_eq_sum_smul_basisVec {α : Type u} [Fintype α] [DecidableEq α]
    {F : Type v} [Semiring F] (x : α → F) :
    x = ∑ a : α, x a • basisVec (F := F) a := by
  funext b
  simp [basisVec]

end Positions

/-! ### 2. Flattenings and Kronecker powers -/

section Flattening

variable {E : Type u} [Fintype E] [DecidableEq E] {dim : E → ℕ} {F : Type v}

/-- Matrix flattening of a tensor `T : FullPos dim → F` across the bipartition `(S, Sᶜ)`. -/
@[expose] def flattening (S : Finset E) (T : FullPos dim → F) :
    Matrix (Pos dim S) (Pos dim Sᶜ) F :=
  fun i j => T (extendPos i j)

/-- The `k`-fold Kronecker (outer) power of a tensor `T : FullPos dim → F`. -/
@[expose] def kroneckerPow [CommSemiring F] (k : ℕ) (T : FullPos dim → F) :
    FullPos (fun p : E × Fin k => dim p.1) → F :=
  fun j => ∏ r : Fin k, T (fun e => j (e, r))

end Flattening

/-! ### 3. Sockets and multilinear maps -/

/-- A socketing of a finite set of indexed modes into nonempty input sockets and a (possibly
empty) output socket. -/
structure SocketSpec where
  /-- Index type for input sockets. -/
  ι : Type u
  [fintype_ι : Fintype ι]
  [decEq_ι : DecidableEq ι]
  [nonempty_ι : Nonempty ι]
  /-- Finite set of fine-grained modes. -/
  Mode : Type u
  [fintypeMode : Fintype Mode]
  [decEqMode : DecidableEq Mode]
  /-- Length of each mode. -/
  dim : Mode → ℕ
  dim_pos : ∀ e, 0 < dim e
  /-- Input sockets partitioning the input modes. -/
  inSocket : ι → Finset Mode
  /-- Output socket (empty for a multilinear form). -/
  outSocket : Finset Mode
  inSocket_nonempty : ∀ s, (inSocket s).Nonempty
  inSocket_disjoint : Pairwise fun s₁ s₂ => Disjoint (inSocket s₁) (inSocket s₂)
  disjoint_out : ∀ s, Disjoint (inSocket s) outSocket
  cover : (Finset.univ.biUnion inSocket) ∪ outSocket = Finset.univ

attribute [instance] SocketSpec.fintype_ι SocketSpec.decEq_ι SocketSpec.nonempty_ι
  SocketSpec.fintypeMode SocketSpec.decEqMode

namespace SocketSpec

variable (S : SocketSpec.{u})

/-- A socket specification represents a multilinear form iff its output socket is empty. -/
@[expose] def IsForm : Prop := S.outSocket = ∅

/-- The union of all input modes. -/
@[expose] def allInModes : Finset S.Mode :=
  Finset.univ.biUnion S.inSocket

theorem allInModes_eq_compl_outSocket : S.allInModes = S.outSocketᶜ := by
  ext e
  simp only [allInModes, Finset.mem_compl]
  constructor
  · intro he hout
    rcases Finset.mem_biUnion.mp he with ⟨s, _, hes⟩
    exact Finset.disjoint_left.mp (S.disjoint_out s) hes hout
  · intro hnot
    have hmem : e ∈ (Finset.univ.biUnion S.inSocket) ∪ S.outSocket := by
      rw [S.cover]; exact Finset.mem_univ e
    exact (Finset.mem_union.mp hmem).resolve_right hnot

theorem existsUnique_inSocket_of_notMem_out {e : S.Mode} (he : e ∉ S.outSocket) :
    ∃! s : S.ι, e ∈ S.inSocket s := by
  have hmem : e ∈ S.allInModes := by
    rw [S.allInModes_eq_compl_outSocket]
    exact Finset.mem_compl.mpr he
  rcases Finset.mem_biUnion.mp hmem with ⟨s, _, hs⟩
  refine ⟨s, hs, fun t ht => ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (S.inSocket_disjoint hne) ht hs

/-- Unique input socket containing a mode outside `outSocket`. -/
noncomputable def socketOfInMode {e : S.Mode} (he : e ∉ S.outSocket) : S.ι :=
  (S.existsUnique_inSocket_of_notMem_out he).choose

theorem mem_inSocket_socketOfInMode {e : S.Mode} (he : e ∉ S.outSocket) :
    e ∈ S.inSocket (S.socketOfInMode he) :=
  (S.existsUnique_inSocket_of_notMem_out he).choose_spec.1

theorem eq_socketOfInMode {e : S.Mode} (he : e ∉ S.outSocket) {s : S.ι}
    (hs : e ∈ S.inSocket s) : s = S.socketOfInMode he :=
  (S.existsUnique_inSocket_of_notMem_out he).choose_spec.2 s hs

/-- Equivalence between positions on all input modes `S.outSocketᶜ` and tuples of positions
on each input socket `S.inSocket s`. -/
@[expose] noncomputable def inPosEquiv :
    Pos S.dim S.outSocketᶜ ≃ ∀ s : S.ι, Pos S.dim (S.inSocket s) where
  toFun j s e :=
    j ⟨e.1, Finset.mem_compl.mpr (Finset.disjoint_left.mp (S.disjoint_out s) e.2)⟩
  invFun f e :=
    let he : e.1 ∉ S.outSocket := Finset.mem_compl.mp e.2
    f (S.socketOfInMode he) ⟨e.1, S.mem_inSocket_socketOfInMode he⟩
  left_inv j := by
    funext ⟨e, he⟩
    rfl
  right_inv f := by
    funext s ⟨e, he⟩
    have hnot : e ∉ S.outSocket := Finset.disjoint_left.mp (S.disjoint_out s) he
    have hs : s = S.socketOfInMode hnot := S.eq_socketOfInMode hnot he
    cases hs
    rfl

/-- All nonempty sockets of `S`: the input sockets, plus the output socket when it is nonempty. -/
public abbrev AllSocket : Type u :=
  { s : Option S.ι // s.isSome ∨ S.outSocket.Nonempty }

/-- The mode set of each socket in `S.AllSocket`. -/
@[expose] def socketOf (s : S.AllSocket) : Finset S.Mode :=
  match s.1 with
  | some i => S.inSocket i
  | none => S.outSocket

theorem socketOf_nonempty (s : S.AllSocket) : (S.socketOf s).Nonempty := by
  rcases s with ⟨i | i, h⟩
  · simpa [socketOf] using h
  · exact S.inSocket_nonempty i

/-- Turn a socket specification into the specification of its associated multilinear form `F(A)`.
When `outSocket = ∅`, this keeps the same sockets; when `outSocket` is nonempty, it becomes an
additional input socket. -/
@[expose] def toForm : SocketSpec.{u} where
  ι := S.AllSocket
  nonempty_ι := ⟨⟨some (Classical.arbitrary S.ι), Or.inl rfl⟩⟩
  Mode := S.Mode
  dim := S.dim
  dim_pos := S.dim_pos
  inSocket := S.socketOf
  outSocket := ∅
  inSocket_nonempty := S.socketOf_nonempty
  inSocket_disjoint := by
    intro a b hab
    rcases a with ⟨a | a, ha⟩ <;> rcases b with ⟨b | b, hb⟩
    · exact absurd rfl hab
    · exact (S.disjoint_out b).symm
    · exact S.disjoint_out a
    · exact S.inSocket_disjoint fun h => hab (Subtype.ext (congrArg some h))
  disjoint_out := fun _ => Finset.disjoint_empty_right _
  cover := by
    ext e
    simp only [Finset.union_empty, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    by_cases h : e ∈ S.outSocket
    · exact ⟨⟨none, Or.inr ⟨e, h⟩⟩, h⟩
    · exact ⟨⟨some (S.socketOfInMode h), Or.inl rfl⟩, S.mem_inSocket_socketOfInMode h⟩

theorem toForm_isForm : S.toForm.IsForm := by
  rfl

/-- The `k`-th Kronecker power of a socket specification (`k ≥ 1`). -/
@[expose] def pow (k : ℕ) (hk : 0 < k) : SocketSpec.{u} where
  ι := S.ι
  Mode := S.Mode × Fin k
  dim p := S.dim p.1
  dim_pos p := S.dim_pos p.1
  inSocket s := (S.inSocket s) ×ˢ (Finset.univ : Finset (Fin k))
  outSocket := S.outSocket ×ˢ (Finset.univ : Finset (Fin k))
  inSocket_nonempty s := by
    obtain ⟨e, he⟩ := S.inSocket_nonempty s
    exact ⟨(e, ⟨0, hk⟩), Finset.mem_product.mpr ⟨he, Finset.mem_univ _⟩⟩
  inSocket_disjoint := by
    intro s₁ s₂ hne
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact Finset.disjoint_left.mp (S.inSocket_disjoint hne)
      (Finset.mem_product.mp hp₁).1 (Finset.mem_product.mp hp₂).1
  disjoint_out := by
    intro s
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact Finset.disjoint_left.mp (S.disjoint_out s)
      (Finset.mem_product.mp hp₁).1 (Finset.mem_product.mp hp₂).1
  cover := by
    ext ⟨e, r⟩
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_product, and_true, iff_true]
    have hmem : e ∈ (Finset.univ.biUnion S.inSocket) ∪ S.outSocket := by
      rw [S.cover]; exact Finset.mem_univ e
    rcases Finset.mem_union.mp hmem with h | h
    · rcases Finset.mem_biUnion.mp h with ⟨s, _, hs⟩
      exact Or.inl ⟨s, hs⟩
    · exact Or.inr h

end SocketSpec

/-- A multilinear map over a field `F` with socket specification `S`. -/
public abbrev SocketMap (F : Type v) [Field F] (S : SocketSpec.{u}) :=
  MultilinearMap (RingHom.id F)
    (fun s : S.ι => Pos S.dim (S.inSocket s) → F) (Pos S.dim S.outSocket → F)

section SocketMapAPI

variable {F : Type v} [Field F] {S : SocketSpec.{u}}

/-- The fine-grained tensor `T̂(A)` of a socketed multilinear map `A`. -/
@[expose] def hatTensor (A : SocketMap F S) : FullPos S.dim → F :=
  fun j => A (fun _ => basisVec (restrictPos j)) (restrictPos j)

/-- Expansion of a socketed multilinear map in terms of its fine-grained tensor `T̂(A)`. -/
theorem apply_eq_sum_hatTensor (A : SocketMap F S)
    (X : ∀ s : S.ι, Pos S.dim (S.inSocket s) → F) (j' : Pos S.dim S.outSocket) :
    A X j' =
      ∑ j : Pos S.dim S.outSocketᶜ,
        hatTensor A (extendPos j' j) *
          ∏ s : S.ι, X s (restrictPos (extendPos j' j)) := by
  have hX : X = fun s => ∑ a : Pos S.dim (S.inSocket s), X s a • basisVec (F := F) a := by
    funext s
    exact fun_eq_sum_smul_basisVec (X s)
  conv_lhs => rw [hX]
  rw [MultilinearMap.map_sum_finset]
  simp only [MultilinearMap.map_smul_univ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    RingHom.id_apply]
  symm
  refine Fintype.sum_equiv S.inPosEquiv _ _ fun j => ?_
  rw [mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun s _ => ?_
    congr 1
    funext ⟨e, he⟩
    have hnot : e ∉ S.outSocket := Finset.disjoint_left.mp (S.disjoint_out s) he
    simp [restrictPos, extendPos, SocketSpec.inPosEquiv, hnot]
  · simp only [hatTensor, restrictPos_extendPos]
    refine congrArg (fun f => A f j') ?_
    funext s
    congr 1
    funext ⟨e, he⟩
    have hnot : e ∉ S.outSocket := Finset.disjoint_left.mp (S.disjoint_out s) he
    simp [restrictPos, extendPos, SocketSpec.inPosEquiv, hnot]

/-- Construct the socketed multilinear map `A_ℰ(T̂)` determined by a fine-grained tensor `T̂`. -/
@[expose] def ofHatTensor (S : SocketSpec.{u}) (T : FullPos S.dim → F) : SocketMap F S where
  toFun X j' :=
    ∑ j : Pos S.dim S.outSocketᶜ,
      T (extendPos j' j) * ∏ s : S.ι, X s (restrictPos (extendPos j' j))
  map_update_add' m s x y := by
    classical
    funext j'
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_add]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
    simp only [Function.update_self, Pi.add_apply, add_mul]
    congr 1 <;> congr 1 <;>
      exact Finset.prod_congr rfl fun t ht => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase ht),
          Function.update_of_ne (Finset.ne_of_mem_erase ht)]
  map_update_smul' m s c x := by
    classical
    funext j'
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
    simp only [Function.update_self, Pi.smul_apply, smul_eq_mul]
    have hrest :
        ∏ t ∈ Finset.univ.erase s, Function.update m s (c • x) t (restrictPos (extendPos j' j)) =
          ∏ t ∈ Finset.univ.erase s, Function.update m s x t (restrictPos (extendPos j' j)) :=
      Finset.prod_congr rfl fun t ht => by
        simp [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
    rw [hrest]
    ring

theorem hatTensor_ofHatTensor (S : SocketSpec.{u}) (T : FullPos S.dim → F) :
    hatTensor (ofHatTensor S T) = T := by
  funext j0
  simp only [hatTensor, ofHatTensor, MultilinearMap.coe_mk]
  have hsingle : ∀ j : Pos S.dim S.outSocketᶜ,
      j ≠ restrictPos j0 →
        T (extendPos (restrictPos j0) j) *
          ∏ s : S.ι, basisVec (F := F) (restrictPos (S := S.inSocket s) j0)
            (restrictPos (S := S.inSocket s) (extendPos (restrictPos j0) j)) = 0 := by
    intro j hj
    have hex : ∃ e : ↥(S.outSocketᶜ), j e ≠ j0 e.1 := by
      by_contra hall
      push Not at hall
      exact hj (funext hall)
    rcases hex with ⟨⟨e, he⟩, hne⟩
    have hnot : e ∉ S.outSocket := Finset.mem_compl.mp he
    let s := S.socketOfInMode hnot
    have hs : e ∈ S.inSocket s := S.mem_inSocket_socketOfInMode hnot
    have hposne : restrictPos (S := S.inSocket s) (extendPos (restrictPos j0) j) ≠
        restrictPos (S := S.inSocket s) j0 := by
      intro heq
      have hval := congrFun heq ⟨e, hs⟩
      simp only [restrictPos, extendPos, hnot, dite_false] at hval
      exact hne hval
    have hzero : ∏ t : S.ι, basisVec (F := F) (restrictPos (S := S.inSocket t) j0)
        (restrictPos (S := S.inSocket t) (extendPos (restrictPos j0) j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ s) (basisVec_of_ne hposne)
    rw [hzero, mul_zero]
  rw [Finset.sum_eq_single (restrictPos j0) (fun j _ hj => hsingle j hj)
    (fun h => absurd (Finset.mem_univ _) h)]
  have hext : extendPos (restrictPos (S := S.outSocket) j0) (restrictPos (S := S.outSocketᶜ) j0) =
      j0 := (fullPosEquiv S.dim S.outSocket).left_inv j0
  rw [hext]
  simp

theorem ofHatTensor_hatTensor (A : SocketMap F S) :
    ofHatTensor S (hatTensor A) = A := by
  ext X j'
  exact (apply_eq_sum_hatTensor A X j').symm

theorem socketMap_ext_hatTensor {A B : SocketMap F S} (h : hatTensor A = hatTensor B) :
    A = B := by
  rw [← ofHatTensor_hatTensor A, ← ofHatTensor_hatTensor B, h]

/-- The multilinear form `F(A)` associated to a multilinear map `A`. -/
@[expose] def mapToForm (A : SocketMap F S) : SocketMap F S.toForm :=
  ofHatTensor S.toForm (hatTensor (S := S) A)

theorem hatTensor_mapToForm (A : SocketMap F S) :
    hatTensor (S := S.toForm) (mapToForm A) = hatTensor (S := S) A :=
  hatTensor_ofHatTensor S.toForm (hatTensor (S := S) A)

/-- The `k`-th Kronecker power `A^{⊗ k}` of a multilinear map `A`. -/
@[expose] def mapPow (A : SocketMap F S) (k : ℕ) (hk : 0 < k) : SocketMap F (S.pow k hk) :=
  ofHatTensor (S.pow k hk) (kroneckerPow k (hatTensor A))

theorem hatTensor_mapPow (A : SocketMap F S) (k : ℕ) (hk : 0 < k) :
    hatTensor (mapPow A k hk) = kroneckerPow k (hatTensor A) :=
  hatTensor_ofHatTensor (S.pow k hk) (kroneckerPow k (hatTensor A))

end SocketMapAPI

/-! ### 4. Hypergraph networks, induced subnetworks, and contractions -/

/-- A nondegenerate hypergraph network (diagram) `D = (V, E, I, B)`. -/
structure Network (V E : Type u) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] where
  /-- Vertex–hyperedge incidence relation. -/
  inc : V → E → Prop
  [decInc : DecidableRel inc]
  /-- Boundary hyperedges. -/
  boundary : Finset E
  /-- Nondegeneracy: every hyperedge is incident to at least one vertex. -/
  nondeg : ∀ e : E, ∃ v : V, inc v e

attribute [instance] Network.decInc

namespace Network

variable {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Hyperedges incident to a vertex `v`. -/
@[expose] def incidentEdges (D : Network V E) (v : V) : Finset E :=
  Finset.univ.filter (D.inc v)

/-- Vertices incident to a hyperedge `e`. -/
@[expose] def incidentVerts (D : Network V E) (e : E) : Finset V :=
  Finset.univ.filter (fun v => D.inc v e)

@[simp] theorem mem_incidentEdges (D : Network V E) (v : V) (e : E) :
    e ∈ D.incidentEdges v ↔ D.inc v e := by
  simp [incidentEdges]

@[simp] theorem mem_incidentVerts (D : Network V E) (e : E) (v : V) :
    v ∈ D.incidentVerts e ↔ D.inc v e := by
  simp [incidentVerts]

/-- A hyperedge `e` is a loop if `e ∉ B(D)` and `e` is incident to exactly one vertex. -/
@[expose] def IsLoop (D : Network V E) (e : E) : Prop :=
  e ∉ D.boundary ∧ (D.incidentVerts e).card = 1

/-- A network is loopless if it has no loops. -/
@[expose] def IsLoopless (D : Network V E) : Prop :=
  ∀ e : E, ¬ D.IsLoop e

theorem isLoop_iff_exists_unique (D : Network V E) (e : E) :
    D.IsLoop e ↔ e ∉ D.boundary ∧ ∃ v : V, D.inc v e ∧ ∀ w : V, D.inc w e → w = v := by
  simp only [IsLoop, Finset.card_eq_one, Finset.eq_singleton_iff_unique_mem, mem_incidentVerts]

/-- Hyperedges of the induced network `D[W]`. -/
@[expose] def inducedEdges (D : Network V E) (W : Finset V) : Finset E :=
  Finset.univ.filter (fun e => ∃ w ∈ W, D.inc w e)

/-- Boundary of the induced network `D[W]`. -/
@[expose] def inducedBoundary (D : Network V E) (W : Finset V) : Finset E :=
  (D.inducedEdges W).filter (fun e => e ∈ D.boundary ∨ ∃ v ∉ W, D.inc v e)

/-- Internal hyperedges eliminated when contracting `W` in `D`. -/
@[expose] def eliminatedEdges (D : Network V E) (W : Finset V) : Finset E :=
  D.inducedEdges W \ D.inducedBoundary W

@[simp] theorem mem_inducedEdges (D : Network V E) (W : Finset V) (e : E) :
    e ∈ D.inducedEdges W ↔ ∃ w ∈ W, D.inc w e := by
  simp [inducedEdges]

@[simp] theorem mem_inducedBoundary (D : Network V E) (W : Finset V) (e : E) :
    e ∈ D.inducedBoundary W ↔
      (∃ w ∈ W, D.inc w e) ∧ (e ∈ D.boundary ∨ ∃ v ∉ W, D.inc v e) := by
  simp [inducedBoundary]

theorem inducedBoundary_subset_inducedEdges (D : Network V E) (W : Finset V) :
    D.inducedBoundary W ⊆ D.inducedEdges W :=
  Finset.filter_subset _ _

theorem mem_eliminatedEdges (D : Network V E) (W : Finset V) (e : E) :
    e ∈ D.eliminatedEdges W ↔
      (∃ w ∈ W, D.inc w e) ∧ e ∉ D.boundary ∧ ∀ v ∉ W, ¬ D.inc v e := by
  simp only [eliminatedEdges, Finset.mem_sdiff, mem_inducedEdges, mem_inducedBoundary]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun hb => h2 ⟨h1, Or.inl hb⟩, fun v hv hve => h2 ⟨h1, Or.inr ⟨v, hv, hve⟩⟩⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun ⟨_, hor⟩ => hor.elim h2 fun ⟨v, hv, hve⟩ => h3 v hv hve⟩

theorem notMem_eliminatedEdges_of_mem_boundary (D : Network V E) (W : Finset V) {e : E}
    (he : e ∈ D.boundary) : e ∉ D.eliminatedEdges W := by
  rw [mem_eliminatedEdges]
  intro h
  exact h.2.1 he

theorem notMem_eliminatedEdges_of_inc_notMem (D : Network V E) (W : Finset V) {e : E} {v : V}
    (hv : v ∉ W) (hinc : D.inc v e) : e ∉ D.eliminatedEdges W := by
  rw [mem_eliminatedEdges]
  intro h
  exact h.2.2 v hv hinc

theorem inducedEdges_singleton (D : Network V E) (v : V) :
    D.inducedEdges {v} = D.incidentEdges v := by
  ext e
  simp

theorem inducedBoundary_singleton_of_loopless (D : Network V E) (hloop : D.IsLoopless) (v : V) :
    D.inducedBoundary {v} = D.incidentEdges v := by
  ext e
  simp only [mem_inducedBoundary, Finset.mem_singleton, exists_eq_left, mem_incidentEdges,
    and_iff_left_iff_imp]
  intro hve
  by_contra h
  push Not at h
  apply hloop e
  rw [isLoop_iff_exists_unique]
  refine ⟨h.1, v, hve, fun w hw => ?_⟩
  by_contra hne
  exact h.2 w hne hw

theorem inducedBoundary_univ (D : Network V E) :
    D.inducedBoundary Finset.univ = D.boundary := by
  ext e
  simp only [mem_inducedBoundary, Finset.mem_univ, true_and, not_true_eq_false, false_and,
    exists_false, or_false, and_iff_right_iff_imp]
  intro _
  exact D.nondeg e

theorem inducedBoundary_union_subset (D : Network V E) (W₁ W₂ : Finset V) :
    D.inducedBoundary (W₁ ∪ W₂) ⊆ D.inducedBoundary W₁ ∪ D.inducedBoundary W₂ := by
  intro e he
  rw [mem_inducedBoundary] at he
  rcases he with ⟨⟨w, hw, hinc⟩, hbd⟩
  have hbd' : ∀ S : Finset V, S ⊆ W₁ ∪ W₂ → e ∈ D.boundary ∨ ∃ v ∉ S, D.inc v e := by
    intro S hS
    rcases hbd with h | ⟨v, hv, hvin⟩
    · exact Or.inl h
    · exact Or.inr ⟨v, fun hvS => hv (hS hvS), hvin⟩
  rcases Finset.mem_union.mp hw with hw₁ | hw₂
  · exact Finset.mem_union_left _
      ((mem_inducedBoundary D W₁ e).mpr ⟨⟨w, hw₁, hinc⟩, hbd' W₁ Finset.subset_union_left⟩)
  · exact Finset.mem_union_right _
      ((mem_inducedBoundary D W₂ e).mpr ⟨⟨w, hw₂, hinc⟩, hbd' W₂ Finset.subset_union_right⟩)

/-- The induced network `D[W]` on a subset `W` of vertices. -/
@[expose] def induce (D : Network V E) (W : Finset V) :
    Network ↥W ↥(D.inducedEdges W) where
  inc v e := D.inc v.1 e.1
  boundary := Finset.univ.filter fun e => e.1 ∈ D.inducedBoundary W
  nondeg e := by
    rcases (D.mem_inducedEdges W e.1).mp e.2 with ⟨w, hw, hinc⟩
    exact ⟨⟨w, hw⟩, hinc⟩

/-- The contracted network `D / W` obtained by replacing a nonempty subset `W` with a single
fresh vertex `none`. -/
@[expose] def contract (D : Network V E) (W : Finset V) (_hW : W.Nonempty) :
    Network (Option {v : V // v ∉ W}) {e : E // e ∉ D.eliminatedEdges W} where
  inc
    | none, e => e.1 ∈ D.inducedBoundary W
    | some v, e => D.inc v.1 e.1
  decInc v e := match v with
    | none => inferInstanceAs (Decidable (e.1 ∈ D.inducedBoundary W))
    | some v => D.decInc v.1 e.1
  boundary := Finset.univ.filter fun e => e.1 ∈ D.boundary
  nondeg e := by
    obtain ⟨v, hv⟩ := D.nondeg e.1
    by_cases hmem : v ∈ W
    · refine ⟨none, ?_⟩
      by_contra hnot
      exact e.2 (Finset.mem_sdiff.mpr ⟨(D.mem_inducedEdges W e.1).mpr ⟨v, hmem, hv⟩, hnot⟩)
    · exact ⟨some ⟨v, hmem⟩, hv⟩

/-- The newly created contracted vertex `none` in `D / W` is never incident to a loop. -/
theorem contract_none_not_loop (D : Network V E) (W : Finset V) (hW : W.Nonempty)
    (e : {e : E // e ∉ D.eliminatedEdges W}) (hinc : (D.contract W hW).inc none e) :
    ¬ (D.contract W hW).IsLoop e := by
  intro hloop
  rw [isLoop_iff_exists_unique] at hloop
  rcases hloop with ⟨hnotbd, v₀, hv₀, huniq⟩
  have hbd : e.1 ∈ D.inducedBoundary W := hinc
  rw [mem_inducedBoundary] at hbd
  rcases hbd.2 with hebd | ⟨u, hu, huinc⟩
  · exact hnotbd (by simp [contract, hebd])
  · have h1 : none = v₀ := huniq none hinc
    have h2 : some ⟨u, hu⟩ = v₀ := huniq (some ⟨u, hu⟩) huinc
    have h3 : (none : Option {v : V // v ∉ W}) = some ⟨u, hu⟩ := h1.trans h2.symm
    cases h3

/-- Any loop in `D / W` is already a loop in `D`, on the same surviving vertex. -/
theorem contract_loop_imp_loop (D : Network V E) (W : Finset V) (hW : W.Nonempty)
    (e : {e : E // e ∉ D.eliminatedEdges W}) (hloop : (D.contract W hW).IsLoop e) :
    D.IsLoop e.1 ∧ ∀ v : {v : V // v ∉ W}, D.inc v.1 e.1 → (D.contract W hW).inc (some v) e := by
  have hnotnone : ¬ (D.contract W hW).inc none e := fun h =>
    D.contract_none_not_loop W hW e h hloop
  rw [isLoop_iff_exists_unique] at hloop ⊢
  rcases hloop with ⟨hnotbd, v₀, hv₀, huniq⟩
  have henotbd : e.1 ∉ D.boundary := fun hb => hnotbd (by simp [contract, hb])
  cases v₀ with
  | none => exact absurd hv₀ hnotnone
  | some u =>
    refine ⟨⟨henotbd, u.1, hv₀, fun w hw => ?_⟩, fun v hv => hv⟩
    by_cases hwW : w ∈ W
    · exfalso
      apply hnotnone
      exact (D.mem_inducedBoundary W e.1).mpr
        ⟨⟨w, hwW, hw⟩, Or.inr ⟨u.1, u.2, hv₀⟩⟩
    · have := huniq (some ⟨w, hwW⟩) hw
      exact congrArg Subtype.val (Option.some.inj this)

/-- Contracting a nonempty subset of a loopless network preserves looplessness. -/
theorem IsLoopless.contract {D : Network V E} (h : D.IsLoopless) (W : Finset V) (hW : W.Nonempty) :
    (D.contract W hW).IsLoopless :=
  fun e he => h e.1 (D.contract_loop_imp_loop W hW e he).1

/-- Contracting cost of `W` in `D` with mode lengths `dim`. -/
@[expose] def contractCost (D : Network V E) (dim : E → ℕ) (W : Finset V) : ℕ :=
  vol dim (D.inducedEdges W)

theorem contractCost_pos (D : Network V E) {dim : E → ℕ} (hdim : ∀ e, 0 < dim e) (W : Finset V) :
    0 < contractCost D dim W :=
  vol_pos hdim _

end Network

/-! ### 5. Tensor networks, values, and contraction invariance -/

/-- A tensor network over a field `F`: a hypergraph network with mode lengths and local vertex
tensors. -/
structure TensorNetwork (F : Type v) (V E : Type u)
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] extends Network V E where
  /-- Length of each hyperedge mode. -/
  dim : E → ℕ
  dim_pos : ∀ e, 0 < dim e
  /-- Tensor associated with each vertex (as a local function of full positions). -/
  tensor : V → FullPos dim → F
  /-- Locality: `tensor v` depends only on the modes incident to `v`. -/
  tensor_congr : ∀ v j₁ j₂, (∀ e, inc v e → j₁ e = j₂ e) → tensor v j₁ = tensor v j₂

namespace TensorNetwork

section PadPos

variable {E : Type u} [DecidableEq E]

/-- A helper extending a partial position on `S` to a full position using default zeros outside
`S`. Used only where locality ensures outside coordinates are irrelevant. -/
@[expose] def padPos {dim : E → ℕ} (hdim : ∀ e, 0 < dim e) {S : Finset E} (i : Pos dim S) :
    FullPos dim :=
  fun e => if h : e ∈ S then i ⟨e, h⟩ else ⟨0, hdim e⟩

@[simp] theorem padPos_of_mem {dim : E → ℕ} (hdim : ∀ e, 0 < dim e) {S : Finset E}
    (i : Pos dim S) {e : E} (he : e ∈ S) : padPos hdim i e = i ⟨e, he⟩ := by
  simp [padPos, he]

end PadPos

variable {F : Type v} {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The value `T(D) ∈ F^{J(B(D))}` represented by a tensor network `D`. -/
@[expose] def value [CommSemiring F] (D : TensorNetwork F V E) : Pos D.dim D.boundary → F :=
  fun i => ∑ j : Pos D.dim D.boundaryᶜ, ∏ v : V, D.tensor v (extendPos i j)

/-- The induced tensor network `D[W]` on a vertex subset `W`. -/
@[expose] def induce (D : TensorNetwork F V E) (W : Finset V) :
    TensorNetwork F ↥W ↥(D.toNetwork.inducedEdges W) where
  toNetwork := D.toNetwork.induce W
  dim e := D.dim e.1
  dim_pos e := D.dim_pos e.1
  tensor v j := D.tensor v.1 (padPos D.dim_pos j)
  tensor_congr v j₁ j₂ h := by
    apply D.tensor_congr v.1
    intro e hve
    have he : e ∈ D.toNetwork.inducedEdges W :=
      (D.toNetwork.mem_inducedEdges W e).mpr ⟨v.1, v.2, hve⟩
    simp only [padPos, he, dite_true]
    exact h ⟨e, he⟩ hve

/-- The contracted tensor network `D / W` obtained by replacing `D[W]` with a single vertex
carrying the tensor `T(D[W])`. -/
@[expose] def contract [CommSemiring F] (D : TensorNetwork F V E) (W : Finset V)
    (hW : W.Nonempty) :
    TensorNetwork F (Option {v : V // v ∉ W}) {e : E // e ∉ D.toNetwork.eliminatedEdges W} where
  toNetwork := D.toNetwork.contract W hW
  dim e := D.dim e.1
  dim_pos e := D.dim_pos e.1
  tensor
    | none, j =>
        (D.induce W).value fun ⟨e, he⟩ =>
          have hnot : e.1 ∉ D.toNetwork.eliminatedEdges W := by
            intro helim
            have hbd : e.1 ∈ D.toNetwork.inducedBoundary W := by
              simpa [induce, Network.induce] using he
            exact (Finset.mem_sdiff.mp helim).2 hbd
          j ⟨e.1, hnot⟩
    | some v, j =>
        D.tensor v.1 fun e =>
          if h : e ∉ D.toNetwork.eliminatedEdges W then j ⟨e, h⟩ else ⟨0, D.dim_pos e⟩
  tensor_congr := by
    intro v j₁ j₂ h
    cases v with
    | none =>
      dsimp only
      congr 1
      funext ⟨e, he⟩
      have hbd : e.1 ∈ D.toNetwork.inducedBoundary W := by
        simpa [induce, Network.induce] using he
      have hnot : e.1 ∉ D.toNetwork.eliminatedEdges W := fun helim =>
        (Finset.mem_sdiff.mp helim).2 hbd
      exact h ⟨e.1, hnot⟩ hbd
    | some v =>
      dsimp only
      apply D.tensor_congr v.1
      intro e hve
      have hnot : e ∉ D.toNetwork.eliminatedEdges W :=
        D.toNetwork.notMem_eliminatedEdges_of_inc_notMem W v.2 hve
      simp only [hnot]
      exact h ⟨e, hnot⟩ hve

/-- Canonical equivalence between boundary positions of `D` and boundary positions of `D / W`. -/
@[expose] def contractBoundaryEquiv [CommSemiring F] (D : TensorNetwork F V E) (W : Finset V)
    (hW : W.Nonempty) :
    Pos D.dim D.boundary ≃ Pos (D.contract W hW).dim (D.contract W hW).boundary where
  toFun i e :=
    i ⟨e.1.1, by simpa [contract, Network.contract] using e.2⟩
  invFun i e :=
    i ⟨⟨e.1, D.toNetwork.notMem_eliminatedEdges_of_mem_boundary W e.2⟩,
      by simp [contract, Network.contract, e.2]⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Contraction invariance**: contracting any nonempty subset of
vertices preserves the value of the tensor network. -/
theorem value_contract [CommSemiring F] (D : TensorNetwork F V E) (W : Finset V) (hW : W.Nonempty)
    (i : Pos D.dim D.boundary) :
    (D.contract W hW).value (D.contractBoundaryEquiv W hW i) = D.value i := by
  classical
  set elim := D.toNetwork.eliminatedEdges W
  have helim_sub : elim ⊆ D.boundaryᶜ := by
    intro e he
    exact Finset.mem_compl.mpr ((D.toNetwork.mem_eliminatedEdges W e).mp he).2.1
  let eOut : Pos (D.contract W hW).dim (D.contract W hW).boundaryᶜ ≃
      Pos D.dim (D.boundaryᶜ \ elim) :=
    { toFun := fun j ⟨e, he⟩ =>
        let h1 := Finset.mem_sdiff.mp he
        j ⟨⟨e, h1.2⟩, by simp [contract, Network.contract, Finset.mem_compl.mp h1.1]⟩
      invFun := fun j ⟨⟨e, he⟩, hnb⟩ =>
        j ⟨e, Finset.mem_sdiff.mpr
          ⟨Finset.mem_compl.mpr (by simpa [contract, Network.contract] using hnb), he⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eIn : Pos (D.induce W).dim (D.induce W).boundaryᶜ ≃ Pos D.dim elim :=
    { toFun := fun j ⟨e, he⟩ =>
        let h1 := Finset.mem_sdiff.mp he
        j ⟨⟨e, h1.1⟩, by
          simp only [Finset.mem_compl, induce, Network.induce, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact h1.2⟩
      invFun := fun j ⟨⟨e, he⟩, hnb⟩ =>
        j ⟨e, Finset.mem_sdiff.mpr ⟨he, by simpa [induce, Network.induce] using hnb⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eTotal : Pos D.dim D.boundaryᶜ ≃
      Pos D.dim (D.boundaryᶜ \ elim) × Pos D.dim elim :=
    { toFun := fun f =>
        (fun ⟨e, he⟩ => f ⟨e, (Finset.mem_sdiff.mp he).1⟩,
         fun ⟨e, he⟩ => f ⟨e, helim_sub he⟩)
      invFun := fun p ⟨e, he⟩ =>
        if h : e ∈ elim then p.2 ⟨e, h⟩ else p.1 ⟨e, Finset.mem_sdiff.mpr ⟨he, h⟩⟩
      left_inv := fun f => by
        funext ⟨e, he⟩
        by_cases h : e ∈ elim <;> simp [h]
      right_inv := fun p => by
        ext ⟨e, he⟩
        · have hnot : e ∉ elim := (Finset.mem_sdiff.mp he).2
          simp [hnot]
        · simp [he] }
  have hext_out : ∀ (j : Pos (D.contract W hW).dim (D.contract W hW).boundaryᶜ)
      (j_in : Pos D.dim elim) (e : E) (hnotelim : e ∉ elim),
      extendPos (D.contractBoundaryEquiv W hW i) j ⟨e, hnotelim⟩ =
        extendPos i (eTotal.symm (eOut j, j_in)) e := by
    intro j j_in e hnotelim
    by_cases hbdD : e ∈ D.boundary
    · have hmem_cbd : (⟨e, hnotelim⟩ : {e : E // e ∉ elim}) ∈ (D.contract W hW).boundary := by
        simp [contract, Network.contract, hbdD]
      rw [extendPos_of_mem _ _ hmem_cbd, extendPos_of_mem _ _ hbdD]
      rfl
    · have hnot_cbd : (⟨e, hnotelim⟩ : {e : E // e ∉ elim}) ∉ (D.contract W hW).boundary := by
        simp [contract, Network.contract, hbdD]
      rw [extendPos_of_notMem _ _ hnot_cbd, extendPos_of_notMem _ _ hbdD]
      dsimp only [eTotal, Equiv.coe_fn_symm_mk]
      simp only [hnotelim, dite_false]
      rfl
  simp only [value]
  rw [Fintype.sum_equiv eOut _ (fun j_out =>
      (∑ j_in : Pos D.dim elim,
        ∏ v : ↥W, D.tensor v.1 (extendPos i (eTotal.symm (j_out, j_in)))) *
      (∏ v : {v : V // v ∉ W}, D.tensor v.1 (extendPos i (eTotal.symm (j_out,
        fun e => ⟨0, D.dim_pos e.1⟩)))))]
  · have hcomb :
        (∑ j_out : Pos D.dim (D.boundaryᶜ \ elim),
          (∑ j_in : Pos D.dim elim,
            ∏ v : ↥W, D.tensor v.1 (extendPos i (eTotal.symm (j_out, j_in)))) *
          (∏ v : {v : V // v ∉ W}, D.tensor v.1 (extendPos i (eTotal.symm (j_out,
            fun e => ⟨0, D.dim_pos e.1⟩))))) =
        ∑ p : Pos D.dim (D.boundaryᶜ \ elim) × Pos D.dim elim,
          ∏ v : V, D.tensor v (extendPos i (eTotal.symm p)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j_out _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j_in _ => ?_
      have houtside :
          (∏ v : {v : V // v ∉ W}, D.tensor v.1
            (extendPos i (eTotal.symm (j_out, fun e => ⟨0, D.dim_pos e.1⟩)))) =
          ∏ v : {v : V // v ∉ W}, D.tensor v.1 (extendPos i (eTotal.symm (j_out, j_in))) := by
        refine Finset.prod_congr rfl fun v _ => D.tensor_congr v.1 _ _ fun e hve => ?_
        by_cases hbd : e ∈ D.boundary
        · simp [extendPos, hbd]
        · have hne : e ∉ elim := D.toNetwork.notMem_eliminatedEdges_of_inc_notMem W v.2 hve
          rw [extendPos_of_notMem _ _ hbd, extendPos_of_notMem _ _ hbd]
          dsimp only [eTotal, Equiv.coe_fn_symm_mk]
          simp only [hne, dite_false]
      rw [houtside]
      convert Fintype.prod_subtype_mul_prod_subtype (fun v => v ∈ W)
        (fun v => D.tensor v (extendPos i (eTotal.symm (j_out, j_in))))
    rw [hcomb]
    exact Fintype.sum_equiv eTotal.symm _ _ fun _ => rfl
  · intro j
    rw [Fintype.prod_option]
    congr 1
    · change (D.induce W).value _ = _
      rw [value]
      refine Fintype.sum_equiv eIn _ _ fun j_in => ?_
      refine Finset.prod_congr rfl fun v _ => ?_
      change D.tensor v.1 (padPos D.dim_pos _) = _
      apply D.tensor_congr v.1
      intro e hve
      have heInd : e ∈ D.toNetwork.inducedEdges W :=
        (D.toNetwork.mem_inducedEdges W e).mpr ⟨v.1, v.2, hve⟩
      refine Eq.trans (dite_eq_left heInd) ?_
      by_cases hbdW : e ∈ D.toNetwork.inducedBoundary W
      · have hnotelim : e ∉ elim := fun h => (Finset.mem_sdiff.mp h).2 hbdW
        have hmem_ind_bd : (⟨e, heInd⟩ : ↥(D.toNetwork.inducedEdges W)) ∈
            (D.induce W).boundary := by
          simpa [induce, Network.induce] using hbdW
        refine Eq.trans (dite_eq_left hmem_ind_bd) ?_
        exact hext_out j (eIn j_in) e hnotelim
      · have helim : e ∈ elim := Finset.mem_sdiff.mpr ⟨heInd, hbdW⟩
        have hbdD : e ∉ D.boundary := ((D.toNetwork.mem_eliminatedEdges W e).mp helim).2.1
        have hnot_ind_bd : (⟨e, heInd⟩ : ↥(D.toNetwork.inducedEdges W)) ∉
            (D.induce W).boundary := by
          simpa [induce, Network.induce] using hbdW
        refine Eq.trans (dite_eq_right hnot_ind_bd) ?_
        rw [extendPos_of_notMem _ _ hbdD]
        dsimp only [eTotal, Equiv.coe_fn_symm_mk]
        simp only [helim, dite_true]
        rfl
    · refine Finset.prod_congr rfl fun v _ => ?_
      change D.tensor v.1 _ = _
      apply D.tensor_congr v.1
      intro e hve
      have hnotelim : e ∉ elim := D.toNetwork.notMem_eliminatedEdges_of_inc_notMem W v.2 hve
      refine Eq.trans (dite_eq_left hnotelim) ?_
      exact hext_out j (fun e => ⟨0, D.dim_pos e.1⟩) e hnotelim

end TensorNetwork

end CslibFrontier.Computability.Circuit.Arithmetic
