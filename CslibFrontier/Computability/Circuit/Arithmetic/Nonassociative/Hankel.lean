module

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic

/-!
# Hankel Matrix Characterization of Non-Associative Arithmetic Circuits

This module defines non-associative non-commutative polynomials (formal linear combinations of
labelled ordered binary trees), acyclic arithmetic circuits over a variable alphabet `X`, and the
infinite Hankel matrix `H_f(c, t) = f(c[t])` indexed by binary tree contexts `c` and binary trees
`t`.

## Main definitions

* `OrdTree`: full binary trees with leaves labelled by variables in `X`.
* `OrdContext`: single-hole binary tree contexts with substitution `OrdContext.subst`.
* `NonCommNAPoly`: non-associative non-commutative polynomials (`OrdTree X →₀ K`).
* `ArithCircuit`: finite acyclic bipartite arithmetic circuits with size equal to the number of
  addition gates.
* `ArithCircuit.evalNC`: non-associative polynomial computed by an arithmetic circuit.
* `hankelColSpace` / `hankelRank`: column space and finite-dimensional rank of the Hankel matrix.

## Main results

* `rank_submatrix_hankel_le`: every finite submatrix of `H_f` has rank at most `hankelRank f`.
* `hankelRank_le_size`: for every arithmetic circuit `C`, `hankelRank C.evalNC ≤ C.size`.
* `exists_circuit_of_homogeneous`: for every homogeneous non-associative polynomial `f` over a
  finite variable set `X`, there exists an arithmetic circuit `C` computing `f` of size exactly
  `hankelRank f`.
-/

public section

namespace CslibFrontier.Circuits.Arithmetic.Nonassociative

/-- Full binary trees with leaves labelled by elements of `X`, representing non-associative
non-commutative monomials. -/
inductive OrdTree (X : Type*) : Type _
  | leaf (x : X)
  | node (l r : OrdTree X)
  deriving DecidableEq

/-- Number of leaves (degree) of an ordered binary tree. -/
@[expose] def OrdTree.deg {X : Type*} : OrdTree X → ℕ
  | .leaf _ => 1
  | .node l r => l.deg + r.deg

theorem OrdTree.deg_pos {X : Type*} (t : OrdTree X) : 0 < t.deg := by
  induction t with
  | leaf _ => exact Nat.one_pos
  | node _ _ ihl _ => simp only [OrdTree.deg]; omega

/-- Single-hole ordered binary tree contexts over `X`. -/
inductive OrdContext (X : Type*) : Type _
  | hole
  | left (c : OrdContext X) (r : OrdTree X)
  | right (l : OrdTree X) (c : OrdContext X)
  deriving DecidableEq

/-- Substitute a tree `t` into the unique hole of context `c`. -/
@[expose] def OrdContext.subst {X : Type*} : OrdContext X → OrdTree X → OrdTree X
  | .hole, t => t
  | .left c r, t => .node (c.subst t) r
  | .right l c, t => .node l (c.subst t)

/-- Number of non-hole leaves in an ordered context. -/
@[expose] def OrdContext.nonHoleDeg {X : Type*} : OrdContext X → ℕ
  | .hole => 0
  | .left c r => c.nonHoleDeg + r.deg
  | .right l c => l.deg + c.nonHoleDeg

theorem OrdContext.deg_subst {X : Type*} (c : OrdContext X) (t : OrdTree X) :
    (c.subst t).deg = c.nonHoleDeg + t.deg := by
  induction c with
  | hole => simp [OrdContext.subst, OrdContext.nonHoleDeg]
  | left c r ih => simp [OrdContext.subst, OrdContext.nonHoleDeg, OrdTree.deg, ih]; omega
  | right l c ih => simp [OrdContext.subst, OrdContext.nonHoleDeg, OrdTree.deg, ih]; omega

/-- Non-associative non-commutative polynomials over a semiring `K` in variables `X`. -/
abbrev NonCommNAPoly (K X : Type*) [Zero K] := OrdTree X →₀ K

/-- A non-associative polynomial is homogeneous of degree `d` if every tree in its support has
degree `d`. -/
@[expose] def NonCommNAPoly.IsHomogeneous {K X : Type*} [Zero K]
    (f : NonCommNAPoly K X) (d : ℕ) : Prop :=
  ∀ t : OrdTree X, f t ≠ 0 → t.deg = d

/-- Non-associative non-commutative product of two polynomials. -/
noncomputable def ncMul {K X : Type*} [Semiring K]
    (f g : NonCommNAPoly K X) : NonCommNAPoly K X :=
  f.sum fun t1 a => g.sum fun t2 b => Finsupp.single (.node t1 t2) (a * b)

theorem ncMul_apply_leaf {K X : Type*} [Semiring K]
    (f g : NonCommNAPoly K X) (x : X) : ncMul f g (.leaf x) = 0 := by
  simp [ncMul, Finsupp.sum_apply]

theorem ncMul_apply_node {K X : Type*} [Semiring K]
    (f g : NonCommNAPoly K X) (l r : OrdTree X) :
    ncMul f g (.node l r) = f l * g r := by
  classical
  simp only [ncMul, Finsupp.sum_apply, Finsupp.single_apply, OrdTree.node.injEq]
  by_cases hl : l ∈ f.support
  · rw [Finsupp.sum, Finset.sum_eq_single l]
    · by_cases hr : r ∈ g.support
      · rw [Finsupp.sum, Finset.sum_eq_single r]
        · simp
        · intro t2 _ ht2; simp [ht2]
        · intro h; exact absurd hr h
      · rw [Finsupp.notMem_support_iff.1 hr, mul_zero]
        rw [Finsupp.sum]
        apply Finset.sum_eq_zero
        intro t2 ht2
        have hne : t2 ≠ r := fun h => hr (h ▸ ht2)
        simp [hne]
    · intro t1 _ ht1
      rw [Finsupp.sum]
      apply Finset.sum_eq_zero
      intro t2 _
      simp [ht1]
    · intro h; exact absurd hl h
  · rw [Finsupp.notMem_support_iff.1 hl, zero_mul]
    rw [Finsupp.sum]
    apply Finset.sum_eq_zero
    intro t1 ht1
    have hne : t1 ≠ l := fun h => hl (h ▸ ht1)
    rw [Finsupp.sum]
    apply Finset.sum_eq_zero
    intro t2 _
    simp [hne]

/-- Finite acyclic bipartite arithmetic circuit over `K` with variables `X`. Every wire connects an
input or multiplication gate to an addition gate (or an addition gate to a multiplication gate); the
circuit size is the number of addition gates. -/
structure ArithCircuit (K X : Type*) [Zero K] where
  /-- Finite type of addition gates. -/
  AddGate : Type
  /-- Finite type of multiplication gates. -/
  MulGate : Type
  /-- Finite type of input gates. -/
  InGate : Type
  /-- `Fintype` instance for addition gates. -/
  [instFinAdd : Fintype AddGate]
  /-- Decidable equality for addition gates. -/
  [instDecAdd : DecidableEq AddGate]
  /-- `Fintype` instance for multiplication gates. -/
  [instFinMul : Fintype MulGate]
  /-- Decidable equality for multiplication gates. -/
  [instDecMul : DecidableEq MulGate]
  /-- `Fintype` instance for input gates. -/
  [instFinIn : Fintype InGate]
  /-- Decidable equality for input gates. -/
  [instDecIn : DecidableEq InGate]
  /-- Variable label attached to each input gate. -/
  inLabel : InGate → X
  /-- Left addition-gate input of each multiplication gate. -/
  mulLeft : MulGate → AddGate
  /-- Right addition-gate input of each multiplication gate. -/
  mulRight : MulGate → AddGate
  /-- Arc weight from an input gate into an addition gate. -/
  inWeight : InGate → AddGate → K
  /-- Arc weight from a multiplication gate into an addition gate. -/
  mulWeight : MulGate → AddGate → K
  /-- Output weight of each addition gate. -/
  outWeight : AddGate → K
  /-- Topological level witnessing acyclicity of the circuit. -/
  level : AddGate → ℕ
  acyclic_left : ∀ m v, mulWeight m v ≠ 0 → level (mulLeft m) < level v
  acyclic_right : ∀ m v, mulWeight m v ≠ 0 → level (mulRight m) < level v

instance {K X : Type*} [Zero K] (C : ArithCircuit K X) : Fintype C.AddGate := C.instFinAdd
instance {K X : Type*} [Zero K] (C : ArithCircuit K X) : DecidableEq C.AddGate := C.instDecAdd
instance {K X : Type*} [Zero K] (C : ArithCircuit K X) : Fintype C.MulGate := C.instFinMul
instance {K X : Type*} [Zero K] (C : ArithCircuit K X) : DecidableEq C.MulGate := C.instDecMul
instance {K X : Type*} [Zero K] (C : ArithCircuit K X) : Fintype C.InGate := C.instFinIn
instance {K X : Type*} [Zero K] (C : ArithCircuit K X) : DecidableEq C.InGate := C.instDecIn

/-- Size of an arithmetic circuit: its number of addition gates. -/
@[expose] def ArithCircuit.size {K X : Type*} [Zero K] (C : ArithCircuit K X) : ℕ :=
  Fintype.card C.AddGate

/-- Non-associative polynomial computed at an addition gate `v`. -/
noncomputable def ArithCircuit.evalGateNC {K X : Type*} [Semiring K]
    (C : ArithCircuit K X) (v : C.AddGate) : NonCommNAPoly K X :=
  (∑ g : C.InGate, C.inWeight g v • Finsupp.single (OrdTree.leaf (C.inLabel g)) 1) +
  ∑ m : C.MulGate,
    @dite _ (C.mulWeight m v ≠ 0) (Classical.propDecidable _)
      (fun _h =>
        C.mulWeight m v • ncMul (C.evalGateNC (C.mulLeft m)) (C.evalGateNC (C.mulRight m)))
      (fun _ => 0)
termination_by C.level v
decreasing_by
  · exact C.acyclic_left m v _h
  · exact C.acyclic_right m v _h

/-- Non-associative polynomial computed by the circuit `C`. -/
noncomputable def ArithCircuit.evalNC {K X : Type*} [Semiring K] (C : ArithCircuit K X) :
    NonCommNAPoly K X :=
  ∑ v : C.AddGate, C.outWeight v • C.evalGateNC v

theorem ArithCircuit.evalGateNC_apply_leaf {K X : Type*} [Semiring K] [DecidableEq X]
    (C : ArithCircuit K X) (v : C.AddGate) (x : X) :
    C.evalGateNC v (.leaf x) =
      ∑ g : C.InGate, if C.inLabel g = x then C.inWeight g v else 0 := by
  classical
  rw [ArithCircuit.evalGateNC]
  simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.single_apply, OrdTree.leaf.injEq]
  have hzero : (∑ m : C.MulGate,
      (@dite _ (C.mulWeight m v ≠ 0) (Classical.propDecidable _)
        (fun _ =>
          C.mulWeight m v • ncMul (C.evalGateNC (C.mulLeft m)) (C.evalGateNC (C.mulRight m)))
        (fun _ => 0)) (.leaf x)) = 0 := by
    apply Finset.sum_eq_zero
    intro m _
    split_ifs
    · simp [ncMul_apply_leaf]
    · rfl
  rw [hzero, add_zero]
  apply Finset.sum_congr rfl
  intro g _
  split_ifs <;> simp

theorem ArithCircuit.evalGateNC_apply_node {K X : Type*} [Semiring K]
    (C : ArithCircuit K X) (v : C.AddGate) (l r : OrdTree X) :
    C.evalGateNC v (.node l r) =
      ∑ m : C.MulGate, C.mulWeight m v *
        C.evalGateNC (C.mulLeft m) l * C.evalGateNC (C.mulRight m) r := by
  classical
  rw [ArithCircuit.evalGateNC]
  simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.single_apply]
  have hin : (∑ g : C.InGate, C.inWeight g v *
      if OrdTree.leaf (C.inLabel g) = OrdTree.node l r then (1 : K) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro g _; simp
  rw [hin, zero_add]
  apply Finset.sum_congr rfl
  intro m _
  split_ifs with h
  · simp [ncMul_apply_node, mul_assoc]
  · simp [not_ne_iff.1 h]

theorem ArithCircuit.evalNC_apply {K X : Type*} [Semiring K]
    (C : ArithCircuit K X) (t : OrdTree X) :
    C.evalNC t = ∑ v : C.AddGate, C.outWeight v * C.evalGateNC v t := by
  simp [ArithCircuit.evalNC, Finsupp.finsetSum_apply]

/-- Column `t` of the infinite Hankel matrix `H_f(c, t) = f(c[t])`. -/
@[expose] def hankelCol {K X : Type*} [Zero K] (f : NonCommNAPoly K X) (t : OrdTree X) :
    OrdContext X → K :=
  fun c => f (c.subst t)

/-- Column space of the infinite Hankel matrix `H_f`. -/
noncomputable def hankelColSpace {K X : Type*} [Field K] (f : NonCommNAPoly K X) :
    Submodule K (OrdContext X → K) :=
  Submodule.span K (Set.range (hankelCol f))

/-- Rank of the infinite Hankel matrix `H_f`. -/
noncomputable def hankelRank {K X : Type*} [Field K] (f : NonCommNAPoly K X) : ℕ :=
  Module.finrank K (hankelColSpace f)

/-- All subtrees of an ordered binary tree. -/
private noncomputable def OrdTree.subtrees {X : Type*} : OrdTree X → Finset (OrdTree X)
  | .leaf x => {.leaf x}
  | .node l r => by
      classical
      exact insert (.node l r) (l.subtrees ∪ r.subtrees)

private theorem OrdTree.mem_subtrees_subst {X : Type*} (c : OrdContext X) (t : OrdTree X) :
    t ∈ (c.subst t).subtrees := by
  classical
  induction c with
  | hole =>
    cases t <;> simp [OrdContext.subst, OrdTree.subtrees]
  | left c r ih =>
    simp only [OrdContext.subst, OrdTree.subtrees, Finset.mem_insert, Finset.mem_union]
    exact Or.inr (Or.inl ih)
  | right l c ih =>
    simp only [OrdContext.subst, OrdTree.subtrees, Finset.mem_insert, Finset.mem_union]
    exact Or.inr (Or.inr ih)

theorem finiteDimensional_hankelColSpace {K X : Type*} [Field K] (f : NonCommNAPoly K X) :
    FiniteDimensional K (hankelColSpace f) := by
  classical
  let T : Finset (OrdTree X) := f.support.biUnion OrdTree.subtrees
  have hsub : hankelColSpace f ≤ Submodule.span K (hankelCol f '' (T : Set (OrdTree X))) := by
    rw [hankelColSpace, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    by_cases ht : t ∈ T
    · exact Submodule.subset_span ⟨t, ht, rfl⟩
    · have hzero : hankelCol f t = 0 := by
        funext c
        by_contra hne
        have hmem : c.subst t ∈ f.support := Finsupp.mem_support_iff.2 hne
        exact ht (Finset.mem_biUnion.2 ⟨c.subst t, hmem, OrdTree.mem_subtrees_subst c t⟩)
      rw [hzero]; exact Submodule.zero_mem _
  have : FiniteDimensional K (Submodule.span K (hankelCol f '' (T : Set (OrdTree X)))) :=
    FiniteDimensional.span_of_finite K (T.finite_toSet.image _)
  exact Submodule.finiteDimensional_of_le hsub

/-- Every finite submatrix of `H_f` has rank at most `hankelRank f`. -/
theorem rank_submatrix_hankel_le {K X I J : Type*} [Field K] [Fintype J]
    (f : NonCommNAPoly K X) (rowIdx : I → OrdContext X) (colIdx : J → OrdTree X) :
    (Matrix.of fun i j => f ((rowIdx i).subst (colIdx j))).rank ≤ hankelRank f := by
  classical
  have := finiteDimensional_hankelColSpace f
  let M : Matrix I J K := Matrix.of fun i j => f ((rowIdx i).subst (colIdx j))
  let φ : (OrdContext X → K) →ₗ[K] (I → K) := LinearMap.funLeft K K rowIdx
  have hrange : LinearMap.range M.mulVecLin ≤ (hankelColSpace f).map φ := by
    rintro _ ⟨w, rfl⟩
    refine ⟨∑ j : J, w j • hankelCol f (colIdx j),
      Submodule.sum_mem _ (fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨colIdx j, rfl⟩)), ?_⟩
    funext i
    simp [φ, M, Matrix.mulVec, dotProduct, hankelCol, mul_comm]
  calc M.rank = Module.finrank K (LinearMap.range M.mulVecLin) := rfl
    _ ≤ Module.finrank K ((hankelColSpace f).map φ) := Submodule.finrank_mono hrange
    _ ≤ Module.finrank K (hankelColSpace f) := Submodule.finrank_map_le φ _

/-- Context evaluation `g_u^v(c)` at gate `u` when injecting the hole at gate `v`. -/
private noncomputable def ctxGateNC {K X : Type*} [Semiring K] (C : ArithCircuit K X)
    (v u : C.AddGate) : OrdContext X → K
  | .hole => if u = v then 1 else 0
  | .left c r =>
    ∑ m : C.MulGate, C.mulWeight m u * ctxGateNC C v (C.mulLeft m) c *
      C.evalGateNC (C.mulRight m) r
  | .right l c =>
    ∑ m : C.MulGate, C.mulWeight m u * C.evalGateNC (C.mulLeft m) l *
      ctxGateNC C v (C.mulRight m) c

private noncomputable def ctxEvalNC {K X : Type*} [Semiring K] (C : ArithCircuit K X)
    (v : C.AddGate) (c : OrdContext X) : K :=
  ∑ u : C.AddGate, C.outWeight u * ctxGateNC C v u c

private theorem evalGateNC_subst {K X : Type*} [CommSemiring K] (C : ArithCircuit K X)
    (c : OrdContext X) (t : OrdTree X) (u : C.AddGate) :
    C.evalGateNC u (c.subst t) = ∑ v : C.AddGate, C.evalGateNC v t * ctxGateNC C v u c := by
  induction c generalizing u with
  | hole => simp [OrdContext.subst, ctxGateNC]
  | left c' r ih =>
    simp only [OrdContext.subst, ArithCircuit.evalGateNC_apply_node, ctxGateNC]
    simp_rw [ih, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro m _; ring
  | right l c' ih =>
    simp only [OrdContext.subst, ArithCircuit.evalGateNC_apply_node, ctxGateNC]
    simp_rw [ih, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro m _; ring

private theorem evalNC_subst {K X : Type*} [CommSemiring K] (C : ArithCircuit K X)
    (c : OrdContext X) (t : OrdTree X) :
    C.evalNC (c.subst t) = ∑ v : C.AddGate, C.evalGateNC v t * ctxEvalNC C v c := by
  simp only [ArithCircuit.evalNC_apply, evalGateNC_subst, ctxEvalNC, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _
  apply Finset.sum_congr rfl; intro u _; ring

/-- Every non-associative arithmetic circuit `C` has size at least the rank of its Hankel matrix. -/
theorem hankelRank_le_size {K X : Type*} [Field K] (C : ArithCircuit K X) :
    hankelRank C.evalNC ≤ C.size := by
  classical
  have hle : hankelColSpace C.evalNC ≤
      Submodule.span K (Set.range (fun v : C.AddGate => ctxEvalNC C v)) := by
    rw [hankelColSpace, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    have hcol : hankelCol C.evalNC t =
        ∑ v : C.AddGate, C.evalGateNC v t • ctxEvalNC C v := by
      funext c; simp [hankelCol, evalNC_subst]
    rw [hcol]
    exact Submodule.sum_mem _ fun v _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
  have : FiniteDimensional K
      (Submodule.span K (Set.range (fun v : C.AddGate => ctxEvalNC C v))) :=
    FiniteDimensional.span_of_finite K (Set.finite_range _)
  let s : Finset (OrdContext X → K) := Finset.univ.image (fun v : C.AddGate => ctxEvalNC C v)
  have hs : (s : Set (OrdContext X → K)) = Set.range (fun v : C.AddGate => ctxEvalNC C v) := by
    simp [s]
  calc hankelRank C.evalNC
      ≤ Module.finrank K (Submodule.span K (s : Set (OrdContext X → K))) := by
        rw [hs]; exact Submodule.finrank_mono hle
    _ ≤ s.card := by simpa using finrank_span_le_card (s : Set (OrdContext X → K))
    _ ≤ Fintype.card C.AddGate := Finset.card_image_le

/-- Standalone finrank additivity for a finite independent family of finite-dimensional
submodules. -/
private theorem finrank_iSup_eq_sum_of_iSupIndep {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Fintype ι] {W : ι → Submodule K V}
    (hind : iSupIndep W) [∀ i, FiniteDimensional K (W i)] :
    Module.finrank K (⨆ i, W i : Submodule K V) = ∑ i : ι, Module.finrank K (W i) := by
  classical
  suffices h : ∀ s : Finset ι,
      Module.finrank K (⨆ i ∈ s, W i : Submodule K V) = ∑ i ∈ s, Module.finrank K (W i) by
    have huniv : (⨆ i ∈ (Finset.univ : Finset ι), W i : Submodule K V) = ⨆ i, W i := by simp
    rw [← huniv]
    exact h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hsup : (⨆ i ∈ insert a s, W i : Submodule K V) = W a ⊔ ⨆ i ∈ s, W i := by
      simp [iSup_or, iSup_sup_eq]
    have hfin : FiniteDimensional K (⨆ i ∈ s, W i : Submodule K V) := by
      clear ih
      induction s using Finset.induction_on with
      | empty =>
        have hbot : (⨆ i ∈ (∅ : Finset ι), W i : Submodule K V) = ⊥ := by simp
        rw [hbot]
        infer_instance
      | @insert b t _ iht =>
        have : (⨆ i ∈ insert b t, W i : Submodule K V) = W b ⊔ ⨆ i ∈ t, W i := by
          simp [iSup_or, iSup_sup_eq]
        rw [this]
        exact Submodule.finiteDimensional_sup (W b) _
    have hdisj : Disjoint (W a) (⨆ i ∈ s, W i) := hind.disjoint_biSup ha
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (W a) (⨆ i ∈ s, W i)
    rw [disjoint_iff.1 hdisj, finrank_bot, add_zero] at hadd
    rw [hsup, hadd, ih]

private noncomputable def hankelColSpaceDeg {K X : Type*} [Field K]
    (f : NonCommNAPoly K X) (k : ℕ) : Submodule K (OrdContext X → K) :=
  Submodule.span K { g | ∃ t : OrdTree X, t.deg = k ∧ g = hankelCol f t }

private theorem hankelColSpaceDeg_le {K X : Type*} [Field K] (f : NonCommNAPoly K X) (k : ℕ) :
    hankelColSpaceDeg f k ≤ hankelColSpace f := by
  rw [hankelColSpaceDeg, Submodule.span_le]
  rintro _ ⟨t, _, rfl⟩
  exact Submodule.subset_span ⟨t, rfl⟩

private theorem mem_hankelColSpaceDeg_apply_eq_zero {K X : Type*} [Field K]
    {f : NonCommNAPoly K X} {d k : ℕ} (hf : f.IsHomogeneous d)
    {g : OrdContext X → K} (hg : g ∈ hankelColSpaceDeg f k)
    {c : OrdContext X} (hc : c.nonHoleDeg + k ≠ d) : g c = 0 := by
  induction hg using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨t, ht, rfl⟩
    by_contra hne
    have hd := hf (c.subst t) hne
    rw [OrdContext.deg_subst, ht] at hd
    exact hc hd
  | zero => rfl
  | add _ _ _ _ h1 h2 => simp [h1, h2]
  | smul _ _ _ h => simp [h]

private def plugRight {X : Type*} : OrdContext X → OrdTree X → OrdContext X
  | .hole, t1 => .right t1 .hole
  | .left c r, t1 => .left (plugRight c t1) r
  | .right l c, t1 => .right l (plugRight c t1)

private theorem subst_plugRight {X : Type*} (c : OrdContext X) (t1 t2 : OrdTree X) :
    (plugRight c t1).subst t2 = c.subst (.node t1 t2) := by
  induction c with
  | hole => rfl
  | left c r ih => simp [plugRight, OrdContext.subst, ih]
  | right l c ih => simp [plugRight, OrdContext.subst, ih]

private def plugLeft {X : Type*} : OrdContext X → OrdTree X → OrdContext X
  | .hole, t2 => .left .hole t2
  | .left c r, t2 => .left (plugLeft c t2) r
  | .right l c, t2 => .right l (plugLeft c t2)

private theorem subst_plugLeft {X : Type*} (c : OrdContext X) (t1 t2 : OrdTree X) :
    (plugLeft c t2).subst t1 = c.subst (.node t1 t2) := by
  induction c with
  | hole => rfl
  | left c r ih => simp [plugLeft, OrdContext.subst, ih]
  | right l c ih => simp [plugLeft, OrdContext.subst, ih]

/-- For every homogeneous non-associative polynomial `f` of degree `d` over a finite variable set
`X`, there exists an arithmetic circuit `C` computing `f` of size exactly `hankelRank f`. -/
theorem exists_circuit_of_homogeneous {K X : Type*} [Field K] [Finite X]
    {f : NonCommNAPoly K X} {d : ℕ} (hf : f.IsHomogeneous d) :
    ∃ C : ArithCircuit K X, C.evalNC = f ∧ C.size = hankelRank f := by
  classical
  let : Fintype X := Fintype.ofFinite X
  let eX : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  have := finiteDimensional_hankelColSpace f
  have hfin : ∀ k : Fin (d + 1), FiniteDimensional K (hankelColSpaceDeg f k.val) :=
    fun k => Submodule.finiteDimensional_of_le (hankelColSpaceDeg_le f k.val)
  have hiSup_eq : (⨆ k : Fin (d + 1), hankelColSpaceDeg f k.val) = hankelColSpace f := by
    apply le_antisymm
    · exact iSup_le fun k => hankelColSpaceDeg_le f k.val
    · rw [hankelColSpace, Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      by_cases hle : t.deg ≤ d
      · exact le_iSup (fun k : Fin (d + 1) => hankelColSpaceDeg f k.val) ⟨t.deg, by omega⟩
          (Submodule.subset_span ⟨t, rfl, rfl⟩)
      · have hzero : hankelCol f t = 0 := by
          funext c; by_contra hne
          have hd := hf (c.subst t) hne
          rw [OrdContext.deg_subst] at hd; omega
        rw [hzero]; exact Submodule.zero_mem _
  have hind : iSupIndep (fun k : Fin (d + 1) => hankelColSpaceDeg f k.val) := by
    rw [iSupIndep_def]
    intro k
    rw [Submodule.disjoint_def]
    intro g hg1 hg2
    funext c
    by_cases hc : c.nonHoleDeg + k.val = d
    · have hsub : (⨆ (j : Fin (d + 1)) (_ : j ≠ k), hankelColSpaceDeg f j.val) ≤
          LinearMap.ker (LinearMap.proj c : (OrdContext X → K) →ₗ[K] K) := by
        refine iSup₂_le fun j hjk => fun h hh =>
          mem_hankelColSpaceDeg_apply_eq_zero hf hh (fun heq => hjk (Fin.ext (by omega)))
      exact hsub hg2
    · exact mem_hankelColSpaceDeg_apply_eq_zero hf hg1 hc
  have hrank_sum :
      hankelRank f = ∑ k : Fin (d + 1), Module.finrank K (hankelColSpaceDeg f k.val) := by
    rw [hankelRank, ← hiSup_eq]
    exact finrank_iSup_eq_sum_of_iSupIndep hind
  let rk : Fin (d + 1) → ℕ := fun k => Module.finrank K (hankelColSpaceDeg f k.val)
  let b : (k : Fin (d + 1)) → Module.Basis (Fin (rk k)) K (hankelColSpaceDeg f k.val) :=
    fun k => Module.finBasis K (hankelColSpaceDeg f k.val)
  have hrep_exists : ∀ (k : Fin (d + 1)) (i : Fin (rk k)),
      ∃ α : OrdTree X →₀ K,
        (∀ t ∈ α.support, t.deg = k.val) ∧
        (b k i : OrdContext X → K) = α.sum fun t c => c • hankelCol f t := by
    intro k i
    have hmem : (b k i : OrdContext X → K) ∈
        Submodule.span K (hankelCol f '' { t : OrdTree X | t.deg = k.val }) := by
      have heq : { g | ∃ t : OrdTree X, t.deg = k.val ∧ g = hankelCol f t } =
          hankelCol f '' { t : OrdTree X | t.deg = k.val } := by ext g; simp [eq_comm]
      rw [← heq]; exact (b k i).2
    rw [Finsupp.mem_span_image_iff_linearCombination] at hmem
    obtain ⟨α, hsupp, hα⟩ := hmem
    exact ⟨α, fun t ht => hsupp ht, by rw [← hα, Finsupp.linearCombination_apply]⟩
  choose α hα_deg hα_eq using hrep_exists
  have hright_mem : ∀ {k1 k2 : ℕ} {t1 : OrdTree X} (ht1 : t1.deg = k1)
      {g : OrdContext X → K} (hg : g ∈ hankelColSpaceDeg f k2),
      (fun c => g (plugRight c t1)) ∈ hankelColSpaceDeg f (k1 + k2) := by
    intro k1 k2 t1 ht1 g hg
    induction hg using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨t2, ht2, rfl⟩
      refine Submodule.subset_span ⟨.node t1 t2, by simp [OrdTree.deg, ht1, ht2], ?_⟩
      funext c; simp [hankelCol, subst_plugRight]
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
    | smul c _ _ h => exact Submodule.smul_mem _ c h
  let prodVec : (k1 : Fin (d + 1)) → Fin (rk k1) → (k2 : Fin (d + 1)) → Fin (rk k2) →
      (OrdContext X → K) :=
    fun k1 i1 k2 i2 c =>
      (α k1 i1).sum fun t1 coeff => coeff * (b k2 i2 : OrdContext X → K) (plugRight c t1)
  have hprod_mem : ∀ (k1 : Fin (d + 1)) (i1 : Fin (rk k1))
      (k2 : Fin (d + 1)) (i2 : Fin (rk k2)) (k : Fin (d + 1)),
      k1.val + k2.val = k.val → prodVec k1 i1 k2 i2 ∈ hankelColSpaceDeg f k.val := by
    intro k1 i1 k2 i2 k hk
    have heq : prodVec k1 i1 k2 i2 =
        ∑ t1 ∈ (α k1 i1).support,
          (α k1 i1 t1) • (fun c => (b k2 i2 : OrdContext X → K) (plugRight c t1)) := by
      funext c; simp [prodVec, Finsupp.sum]
    rw [heq, ← hk]
    exact Submodule.sum_mem _ fun t1 ht1 =>
      Submodule.smul_mem _ _ (hright_mem (hα_deg k1 i1 t1 ht1) (b k2 i2).2)
  let AddG := Σ k : Fin (d + 1), Fin (rk k)
  let C : ArithCircuit K X :=
    { AddGate := AddG
      MulGate := AddG × AddG
      InGate := Fin (Fintype.card X)
      inLabel := eX.symm
      mulLeft := Prod.fst
      mulRight := Prod.snd
      inWeight := fun g v =>
        if h : v.1.val = 1 then
          (b v.1).repr ⟨hankelCol f (.leaf (eX.symm g)),
            Submodule.subset_span ⟨.leaf (eX.symm g), by simp [OrdTree.deg, h], rfl⟩⟩ v.2
        else 0
      mulWeight := fun m v =>
        if h : m.1.1.val + m.2.1.val = v.1.val ∧ 0 < m.1.1.val ∧ 0 < m.2.1.val then
          (b v.1).repr ⟨prodVec m.1.1 m.1.2 m.2.1 m.2.2,
            hprod_mem m.1.1 m.1.2 m.2.1 m.2.2 v.1 h.1⟩ v.2
        else 0
      outWeight := fun v =>
        if v.1.val = d then (b v.1 v.2 : OrdContext X → K) .hole else 0
      level := fun v => v.1.val
      acyclic_left := fun m v hw => by
        by_contra hlt; apply hw; split_ifs with h <;> first | omega | rfl
      acyclic_right := fun m v hw => by
        by_contra hlt; apply hw; split_ifs with h <;> first | omega | rfl }
  have hdeg_gate : ∀ (t : OrdTree X) (v : C.AddGate), t.deg ≠ v.1.val → C.evalGateNC v t = 0 := by
    intro t
    induction t with
    | leaf x =>
      intro v hne
      rw [ArithCircuit.evalGateNC_apply_leaf]
      apply Finset.sum_eq_zero; intro g _
      split_ifs with h1
      · have hne1 : v.1.val ≠ 1 := by simp only [OrdTree.deg] at hne; omega
        change (if h : v.1.val = 1 then _ else (0 : K)) = 0
        rw [dite_eq_right hne1]
      · rfl
    | node l r ihl ihr =>
      intro v hne
      rw [ArithCircuit.evalGateNC_apply_node]
      apply Finset.sum_eq_zero; intro m _
      by_cases hm : m.1.1.val + m.2.1.val = v.1.val ∧ 0 < m.1.1.val ∧ 0 < m.2.1.val
      · by_cases hl : l.deg = m.1.1.val
        · have hr : r.deg ≠ m.2.1.val := by simp only [OrdTree.deg] at hne; omega
          rw [ihr m.2 hr, mul_zero]
        · rw [ihl m.1 hl, mul_zero, zero_mul]
      · have hw0 : C.mulWeight m v = 0 := by
          change (if h : _ then _ else (0 : K)) = 0
          rw [dite_eq_right hm]
        rw [hw0, zero_mul, zero_mul]
  have hinv : ∀ (t : OrdTree X) (hk : t.deg ≤ d),
      (∑ i : Fin (rk ⟨t.deg, by omega⟩),
        C.evalGateNC ⟨⟨t.deg, by omega⟩, i⟩ t •
          (b ⟨t.deg, by omega⟩ i : OrdContext X → K)) = hankelCol f t := by
    intro t
    induction t with
    | leaf x =>
      intro hk
      have h1d : 1 ≤ d := by simpa [OrdTree.deg] using hk
      let k1 : Fin (d + 1) := ⟨1, by omega⟩
      have hgate : ∀ i : Fin (rk k1),
          C.evalGateNC ⟨k1, i⟩ (.leaf x) =
            (b k1).repr ⟨hankelCol f (.leaf x),
              Submodule.subset_span ⟨.leaf x, rfl, rfl⟩⟩ i := by
        intro i
        rw [ArithCircuit.evalGateNC_apply_leaf]
        rw [Finset.sum_eq_single (eX x)
          (fun g _ hg => by
            have hne : eX.symm g ≠ x := fun h => hg (by rw [← h, eX.apply_symm_apply])
            simp [C, hne])
          (fun h => absurd (Finset.mem_univ (eX x)) h)]
        change (if eX.symm (eX x) = x then C.inWeight (eX x) ⟨k1, i⟩ else 0) = _
        simp [C, k1]
      change (∑ i : Fin (rk k1),
          C.evalGateNC ⟨k1, i⟩ (.leaf x) • (b k1 i : OrdContext X → K)) = _
      simp_rw [hgate]
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val
        ((b k1).sum_repr ⟨hankelCol f (.leaf x), Submodule.subset_span ⟨.leaf x, rfl, rfl⟩⟩)
    | node l r ihl ihr =>
      intro hk
      have hlr_le : l.deg + r.deg ≤ d := by simpa [OrdTree.deg] using hk
      have hl_pos : 0 < l.deg := l.deg_pos
      have hr_pos : 0 < r.deg := r.deg_pos
      let kl : Fin (d + 1) := ⟨l.deg, by omega⟩
      let kr : Fin (d + 1) := ⟨r.deg, by omega⟩
      let kn : Fin (d + 1) := ⟨l.deg + r.deg, by omega⟩
      have hgate : ∀ i : Fin (rk kn),
          C.evalGateNC ⟨kn, i⟩ (.node l r) =
            ∑ i1 : Fin (rk kl), ∑ i2 : Fin (rk kr),
              (b kn).repr ⟨prodVec kl i1 kr i2, hprod_mem kl i1 kr i2 kn rfl⟩ i *
              C.evalGateNC ⟨kl, i1⟩ l * C.evalGateNC ⟨kr, i2⟩ r := by
        intro i
        rw [ArithCircuit.evalGateNC_apply_node]
        change (∑ m : (Σ k : Fin (d + 1), Fin (rk k)) × (Σ k : Fin (d + 1), Fin (rk k)), _) = _
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_sigma]
        rw [Finset.sum_eq_single kl]
        · apply Finset.sum_congr rfl; intro i1 _
          rw [Finset.sum_eq_single kr]
          · apply Finset.sum_congr rfl; intro i2 _
            simp [C, kl, kr, kn, hl_pos, hr_pos]
          · intro k2 _ hk2
            apply Finset.sum_eq_zero; intro i2 _
            have hne : r.deg ≠ k2.val := fun heq => hk2 (Fin.ext heq.symm)
            rw [hdeg_gate r ⟨k2, i2⟩ hne, mul_zero]
          · intro h; exact absurd (Finset.mem_univ kr) h
        · intro k1 _ hk1
          apply Finset.sum_eq_zero; intro i1 _
          apply Finset.sum_eq_zero; intro k2 _
          apply Finset.sum_eq_zero; intro i2 _
          have hne : l.deg ≠ k1.val := fun heq => hk1 (Fin.ext heq.symm)
          rw [hdeg_gate l ⟨k1, i1⟩ hne, mul_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ kl) h
      funext c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      change (∑ i : Fin (rk kn),
          C.evalGateNC ⟨kn, i⟩ (.node l r) * (b kn i : OrdContext X → K) c) =
        hankelCol f (.node l r) c
      simp_rw [hgate, Finset.sum_mul]
      rw [Finset.sum_comm]
      trans (∑ i1 : Fin (rk kl), ∑ i2 : Fin (rk kr),
          C.evalGateNC ⟨kl, i1⟩ l * C.evalGateNC ⟨kr, i2⟩ r * prodVec kl i1 kr i2 c)
      · apply Finset.sum_congr rfl; intro i1 _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i2 _
        have hbrep := congrFun (congrArg Subtype.val ((b kn).sum_repr
          ⟨prodVec kl i1 kr i2, hprod_mem kl i1 kr i2 kn rfl⟩)) c
        simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul] at hbrep
        calc ∑ i : Fin (rk kn),
              ((b kn).repr ⟨prodVec kl i1 kr i2, hprod_mem kl i1 kr i2 kn rfl⟩ i *
                C.evalGateNC ⟨kl, i1⟩ l * C.evalGateNC ⟨kr, i2⟩ r) *
                (b kn i : OrdContext X → K) c
            = C.evalGateNC ⟨kl, i1⟩ l * C.evalGateNC ⟨kr, i2⟩ r *
              ∑ i : Fin (rk kn),
                (b kn).repr ⟨prodVec kl i1 kr i2, hprod_mem kl i1 kr i2 kn rfl⟩ i *
                  (b kn i : OrdContext X → K) c := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
          _ = C.evalGateNC ⟨kl, i1⟩ l * C.evalGateNC ⟨kr, i2⟩ r * prodVec kl i1 kr i2 c := by
                rw [hbrep]
      · have hihr := ihr (by omega)
        have hihl := ihl (by omega)
        simp only [prodVec, Finsupp.sum, Finset.mul_sum]
        have hstep1 : ∀ i1 : Fin (rk kl),
            (∑ i2 : Fin (rk kr), ∑ t1 ∈ (α kl i1).support,
              C.evalGateNC ⟨kl, i1⟩ l * C.evalGateNC ⟨kr, i2⟩ r *
                (α kl i1 t1 * (b kr i2 : OrdContext X → K) (plugRight c t1))) =
            C.evalGateNC ⟨kl, i1⟩ l * (b kl i1 : OrdContext X → K) (plugLeft c r) := by
          intro i1
          rw [Finset.sum_comm]
          have h1 : ∀ t1 ∈ (α kl i1).support,
              (∑ i2 : Fin (rk kr),
                C.evalGateNC ⟨kl, i1⟩ l * C.evalGateNC ⟨kr, i2⟩ r *
                  (α kl i1 t1 * (b kr i2 : OrdContext X → K) (plugRight c t1))) =
              C.evalGateNC ⟨kl, i1⟩ l * (α kl i1 t1 * hankelCol f t1 (plugLeft c r)) := by
            intro t1 _
            have hr_eval := congrFun hihr (plugRight c t1)
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hr_eval
            calc ∑ i2 : Fin (rk kr),
                  C.evalGateNC ⟨kl, i1⟩ l * C.evalGateNC ⟨kr, i2⟩ r *
                    (α kl i1 t1 * (b kr i2 : OrdContext X → K) (plugRight c t1))
                = C.evalGateNC ⟨kl, i1⟩ l * α kl i1 t1 *
                  ∑ i2 : Fin (rk kr),
                    C.evalGateNC ⟨kr, i2⟩ r * (b kr i2 : OrdContext X → K) (plugRight c t1) := by
                    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i2 _; ring
              _ = C.evalGateNC ⟨kl, i1⟩ l * α kl i1 t1 * hankelCol f r (plugRight c t1) := by
                    rw [hr_eval]
              _ = C.evalGateNC ⟨kl, i1⟩ l * (α kl i1 t1 * hankelCol f t1 (plugLeft c r)) := by
                    simp only [hankelCol, subst_plugRight, subst_plugLeft]; ring
          rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
          congr 1
          have hαc := congrFun (hα_eq kl i1) (plugLeft c r)
          simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hαc
          exact hαc.symm
        rw [Finset.sum_congr rfl (fun i1 _ => hstep1 i1)]
        have hl_eval := congrFun hihl (plugLeft c r)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hl_eval
        simpa [hankelCol, subst_plugLeft] using hl_eval
  refine ⟨C, ?_, ?_⟩
  · ext t
    rw [ArithCircuit.evalNC_apply]
    change (∑ v : AddG, C.outWeight v * C.evalGateNC v t) = f t
    rw [Fintype.sum_sigma]
    let kd : Fin (d + 1) := ⟨d, by omega⟩
    rw [Finset.sum_eq_single kd]
    · by_cases hdeg : t.deg = d
      · have hinv_t := congrFun (hinv t (le_of_eq hdeg)) .hole
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hankelCol, OrdContext.subst]
          at hinv_t
        have hkd : (⟨t.deg, by omega⟩ : Fin (d + 1)) = kd := Fin.ext hdeg
        rw [← hkd]
        calc ∑ i : Fin (rk ⟨t.deg, by omega⟩),
              C.outWeight ⟨⟨t.deg, by omega⟩, i⟩ * C.evalGateNC ⟨⟨t.deg, by omega⟩, i⟩ t
            = ∑ i : Fin (rk ⟨t.deg, by omega⟩),
              C.evalGateNC ⟨⟨t.deg, by omega⟩, i⟩ t *
                (b ⟨t.deg, by omega⟩ i : OrdContext X → K) .hole := by
                apply Finset.sum_congr rfl; intro i _; simp [C, hdeg, mul_comm]
          _ = f t := hinv_t
      · have hf0 : f t = 0 := by by_contra hne; exact hdeg (hf t hne)
        rw [hf0]
        apply Finset.sum_eq_zero; intro i _
        rw [hdeg_gate t ⟨kd, i⟩ hdeg, mul_zero]
    · intro k _ hk
      apply Finset.sum_eq_zero; intro i _
      have hne : k.val ≠ d := fun heq => hk (Fin.ext heq)
      simp [C, hne]
    · intro h; exact absurd (Finset.mem_univ kd) h
  · change Fintype.card AddG = hankelRank f
    rw [Fintype.card_sigma, hrank_sum]
    apply Finset.sum_congr rfl; intro k _; simp [rk]

end CslibFrontier.Circuits.Arithmetic.Nonassociative
