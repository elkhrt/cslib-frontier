module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Polynomial.Vieta

import Mathlib.Tactic.Ring

/-!
# Algebraic Communication Complexity and Mixed-Hessian Rank Bounds

This module develops reusable algebraic communication complexity foundations over commutative
rings and fields:

* **Bipartite polynomial evaluation protocols (`PolyEvalRepr`, `polyCommComplexity`)**:
  minimum total number $r_1 + r_2$ of univariate-party polynomials $a_1(X), \dots, a_{r_1}(X) \in
  R[X]$ and $b_1(Y), \dots, b_{r_2}(Y) \in R[Y]$ needed to express $g(X, Y) \in R[X, Y]$ as
  $P(a(X), b(Y))$ for a combining polynomial $P$.
* **Mixed Hessian matrix and Abelson's rank bound (`mixedHessian`,
  `rank_mixedHessian_le_min_of_repr`, `two_mul_rank_mixedHessian_le_polyCommComplexity`)**:
  for every representation $(r_1, r_2)$ over a field $F$, the mixed Hessian
  $\mathsf{H}_{X|Y}(g)_{i,j} = \frac{\partial^2 g}{\partial X_i \partial Y_j}$ factors as a product
  of an $n \times r_1$ Jacobian, an $r_1 \times r_2$ combining Hessian, and an $r_2 \times n$
  transposed Jacobian over the rational function field $F(X, Y)$, yielding
  $\mathrm{rank}_{F(X,Y)} \mathsf{H}_{X|Y}(g) \le \min(r_1, r_2)$ and
  $c(g) \ge 2 \cdot \mathrm{rank}_{F(X,Y)} \mathsf{H}_{X|Y}(g)$.
* **Tight $2n$ evaluation complexity of the inner product (`polyCommComplexity_innerProduct`)**:
  for $\mathsf{IP}_n(X, Y) = \sum_{i=1}^n X_i Y_i$ over any field $F$,
  $\mathsf{H}_{X|Y}(\mathsf{IP}_n) = I_n$ has rank $n$, proving $c(\mathsf{IP}_n) = 2n$.
* **Deterministic zero-test algebraic communication trees (`ZeroTestTree`, `ZeroTestTree.cost`,
  `ZeroTestTree.eval`) and Vieta's multiset-equality reduction (`unorderedEquality_iff_esymm_eq`)**:
  two $n$-tuples over an integral domain are permutations of one another if and only if all $n$
  elementary symmetric polynomials agree on them.
-/

public section

namespace CslibFrontier.Complexity.Communication

open scoped BigOperators Matrix
open MvPolynomial

/-! ### Bipartite Polynomial Evaluation Complexity -/

/-- Representation of a bipartite polynomial $g \in R[X_1, \dots, X_n, Y_1, \dots, Y_n]$ as
$P(a_1(X), \dots, a_{r_1}(X), b_1(Y), \dots, b_{r_2}(Y))$ with message counts $(r_1, r_2)$. -/
structure PolyEvalRepr {R : Type*} [CommSemiring R] {n : ℕ}
    (g : MvPolynomial (Fin n ⊕ Fin n) R) (r₁ r₂ : ℕ) where
  /-- First party's message polynomials in $R[X_1, \dots, X_n]$. -/
  aliceMsgs : Fin r₁ → MvPolynomial (Fin n) R
  /-- Second party's message polynomials in $R[Y_1, \dots, Y_n]$. -/
  bobMsgs : Fin r₂ → MvPolynomial (Fin n) R
  /-- Combining polynomial in $R[A_1, \dots, A_{r_1}, B_1, \dots, B_{r_2}]$. -/
  combiner : MvPolynomial (Fin r₁ ⊕ Fin r₂) R
  /-- Exact polynomial composition identity. -/
  eq_comp :
    g = MvPolynomial.aeval
      (Sum.elim (fun i ↦ MvPolynomial.rename Sum.inl (aliceMsgs i))
        (fun j ↦ MvPolynomial.rename Sum.inr (bobMsgs j))) combiner

/-- Canonical coordinate-forwarding representation of $g \in R[X, Y]$ with message counts
$(n, n)$. -/
noncomputable def coordPolyEvalRepr {R : Type*} [CommSemiring R] {n : ℕ}
    (g : MvPolynomial (Fin n ⊕ Fin n) R) : PolyEvalRepr g n n where
  aliceMsgs i := MvPolynomial.X i
  bobMsgs j := MvPolynomial.X j
  combiner := g
  eq_comp := by
    have hid :
        Sum.elim
          (fun i : Fin n ↦ MvPolynomial.rename (Sum.inl : Fin n → Fin n ⊕ Fin n) (MvPolynomial.X i))
          (fun j : Fin n ↦ MvPolynomial.rename (Sum.inr : Fin n → Fin n ⊕ Fin n) (MvPolynomial.X j))
          = (MvPolynomial.X : Fin n ⊕ Fin n → MvPolynomial (Fin n ⊕ Fin n) R) := by
      ext w; rcases w with i | j <;> simp
    rw [hid, MvPolynomial.aeval_X_left_apply]

/-- Minimum total message complexity $r_1 + r_2$ required to evaluate $g \in R[X, Y]$. -/
noncomputable def polyCommComplexity {R : Type*} [CommSemiring R] {n : ℕ}
    (g : MvPolynomial (Fin n ⊕ Fin n) R) : ℕ :=
  sInf {k : ℕ | ∃ r₁ r₂ : ℕ, r₁ + r₂ = k ∧ Nonempty (PolyEvalRepr g r₁ r₂)}

/-- Trivial coordinate-broadcast upper bound $c(g) \le 2n$. -/
theorem polyCommComplexity_le_two_mul {R : Type*} [CommSemiring R] {n : ℕ}
    (g : MvPolynomial (Fin n ⊕ Fin n) R) :
    polyCommComplexity g ≤ 2 * n :=
  Nat.sInf_le ⟨n, n, (two_mul n).symm, ⟨coordPolyEvalRepr g⟩⟩

/-! ### Mixed Hessian Matrix and Rank Lower Bound -/

/-- Mixed Hessian matrix $\mathsf{H}_{X|Y}(g) \in R[X, Y]^{n \times n}$ with $(i, j)$ entry
$\frac{\partial^2 g}{\partial X_i \partial Y_j}$. -/
noncomputable def mixedHessian {R : Type*} [CommSemiring R] {n : ℕ}
    (g : MvPolynomial (Fin n ⊕ Fin n) R) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n ⊕ Fin n) R) :=
  Matrix.of fun i j ↦ MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.pderiv (Sum.inr j) g)

/-- Mixed Hessian matrix viewed over the rational function field $F(X, Y)$. -/
noncomputable def mixedHessianOverRat {F : Type*} [Field F] {n : ℕ}
    (g : MvPolynomial (Fin n ⊕ Fin n) F) :
    Matrix (Fin n) (Fin n) (FractionRing (MvPolynomial (Fin n ⊕ Fin n) F)) :=
  (algebraMap (MvPolynomial (Fin n ⊕ Fin n) F)
    (FractionRing (MvPolynomial (Fin n ⊕ Fin n) F))).mapMatrix (mixedHessian g)

private theorem pderiv_rename_inl_inr {R : Type*} [CommSemiring R] {n : ℕ}
    (j : Fin n) (p : MvPolynomial (Fin n) R) :
    MvPolynomial.pderiv (Sum.inr j)
      (MvPolynomial.rename (Sum.inl : Fin n → Fin n ⊕ Fin n) p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | mul_X a i ha => simp [map_mul, Derivation.leibniz, ha]

private theorem pderiv_rename_inr_inl {R : Type*} [CommSemiring R] {n : ℕ}
    (i : Fin n) (p : MvPolynomial (Fin n) R) :
    MvPolynomial.pderiv (Sum.inl i)
      (MvPolynomial.rename (Sum.inr : Fin n → Fin n ⊕ Fin n) p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | mul_X a j ha => simp [map_mul, Derivation.leibniz, ha]

private theorem pderiv_rename_inr_inr {R : Type*} [CommSemiring R] {n : ℕ}
    (j : Fin n) (p : MvPolynomial (Fin n) R) :
    MvPolynomial.pderiv (Sum.inr j)
      (MvPolynomial.rename (Sum.inr : Fin n → Fin n ⊕ Fin n) p) =
      MvPolynomial.rename Sum.inr (MvPolynomial.pderiv j p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | mul_X a k ha =>
    simp only [map_mul, MvPolynomial.rename_X, Derivation.leibniz, smul_eq_mul, ha,
      MvPolynomial.pderiv_X, Pi.single_apply, map_add]
    by_cases hkj : k = j
    · subst hkj; simp
    · have hne : (Sum.inr k : Fin n ⊕ Fin n) ≠ Sum.inr j := fun h ↦ hkj (Sum.inr.inj h)
      simp [hkj, hne]

private theorem pderiv_aeval_chain {R : Type*} [CommSemiring R] {σ τ : Type*} [Fintype σ]
    (k : τ) (f : σ → MvPolynomial τ R) (P : MvPolynomial σ R) :
    MvPolynomial.pderiv k (MvPolynomial.aeval f P) =
      ∑ u : σ, MvPolynomial.aeval f (MvPolynomial.pderiv u P) * MvPolynomial.pderiv k (f u) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p w hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul, hp,
      MvPolynomial.pderiv_X, Pi.single_apply]
    simp_rw [map_add, add_mul, Finset.sum_add_distrib]
    have h1 :
        (∑ x : σ,
          MvPolynomial.aeval f (p * if w = x then (1 : MvPolynomial σ R) else 0) *
            MvPolynomial.pderiv k (f x)) =
        MvPolynomial.aeval f p * MvPolynomial.pderiv k (f w) := by
      rw [Finset.sum_eq_single w]
      · simp
      · intro x _ hxw; simp [Ne.symm hxw]
      · intro hw; exact absurd (Finset.mem_univ w) hw
    rw [h1]
    congr 1
    simp_rw [map_mul, MvPolynomial.aeval_X, mul_assoc, ← Finset.mul_sum]

/-- Jacobian factorization of $\mathsf{H}_{X|Y}(g)$ induced by a representation `PolyEvalRepr`. -/
theorem mixedHessian_eq_jacobian_mul {R : Type*} [CommSemiring R] {n r₁ r₂ : ℕ}
    {g : MvPolynomial (Fin n ⊕ Fin n) R} (rep : PolyEvalRepr g r₁ r₂) :
    let f := Sum.elim (fun p ↦ MvPolynomial.rename Sum.inl (rep.aliceMsgs p))
      (fun q ↦ MvPolynomial.rename Sum.inr (rep.bobMsgs q))
    let JX : Matrix (Fin n) (Fin r₁) (MvPolynomial (Fin n ⊕ Fin n) R) :=
      Matrix.of fun i p ↦ MvPolynomial.pderiv (Sum.inl i)
        (MvPolynomial.rename Sum.inl (rep.aliceMsgs p))
    let JY : Matrix (Fin n) (Fin r₂) (MvPolynomial (Fin n ⊕ Fin n) R) :=
      Matrix.of fun j q ↦ MvPolynomial.pderiv (Sum.inr j)
        (MvPolynomial.rename Sum.inr (rep.bobMsgs q))
    let HP : Matrix (Fin r₁) (Fin r₂) (MvPolynomial (Fin n ⊕ Fin n) R) :=
      Matrix.of fun p q ↦ MvPolynomial.aeval f
        (MvPolynomial.pderiv (Sum.inl p) (MvPolynomial.pderiv (Sum.inr q) rep.combiner))
    mixedHessian g = JX * HP * JYᵀ := by
  intro f JX JY HP
  refine Matrix.ext fun i j ↦ ?_
  simp only [mixedHessian, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, JX, JY, HP]
  have hY : MvPolynomial.pderiv (Sum.inr j) g =
      ∑ q : Fin r₂, MvPolynomial.aeval f (MvPolynomial.pderiv (Sum.inr q) rep.combiner) *
        MvPolynomial.pderiv (Sum.inr j) (MvPolynomial.rename Sum.inr (rep.bobMsgs q)) := by
    conv_lhs => rw [rep.eq_comp]
    rw [pderiv_aeval_chain, Fintype.sum_sum_type]
    simp [f, pderiv_rename_inl_inr]
  rw [hY, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Derivation.leibniz, pderiv_rename_inr_inr, pderiv_rename_inr_inl, smul_zero, zero_add,
    smul_eq_mul, pderiv_aeval_chain, Fintype.sum_sum_type]
  simp only [f, Sum.elim_inl, Sum.elim_inr, pderiv_rename_inr_inl, mul_zero, Finset.sum_const_zero,
    add_zero, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- Every $(r_1, r_2)$ evaluation representation of $g \in F[X, Y]$ over a field $F$ satisfies
$\mathrm{rank}_{F(X,Y)} \mathsf{H}_{X|Y}(g) \le \min(r_1, r_2)$. -/
theorem rank_mixedHessian_le_min_of_repr {F : Type*} [Field F] {n r₁ r₂ : ℕ}
    {g : MvPolynomial (Fin n ⊕ Fin n) F} (rep : PolyEvalRepr g r₁ r₂) :
    (mixedHessianOverRat g).rank ≤ min r₁ r₂ := by
  let ι := algebraMap (MvPolynomial (Fin n ⊕ Fin n) F)
    (FractionRing (MvPolynomial (Fin n ⊕ Fin n) F))
  have hfact := congrArg (fun M ↦ M.map ι) (mixedHessian_eq_jacobian_mul rep)
  rw [Matrix.map_mul, Matrix.map_mul] at hfact
  change ((mixedHessian g).map ι).rank ≤ min r₁ r₂
  rw [hfact, le_min_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_assoc]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  · exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_height _)

/-- **Mixed-Hessian lower bound for algebraic communication complexity**: for every field $F$ and
every $g \in F[X, Y]$, $2 \cdot \mathrm{rank}_{F(X,Y)} \mathsf{H}_{X|Y}(g) \le c(g)$. -/
theorem two_mul_rank_mixedHessian_le_polyCommComplexity {F : Type*} [Field F] {n : ℕ}
    (g : MvPolynomial (Fin n ⊕ Fin n) F) :
    2 * (mixedHessianOverRat g).rank ≤ polyCommComplexity g := by
  have hne : {k : ℕ | ∃ r₁ r₂ : ℕ, r₁ + r₂ = k ∧ Nonempty (PolyEvalRepr g r₁ r₂)}.Nonempty :=
    ⟨2 * n, n, n, (two_mul n).symm, ⟨coordPolyEvalRepr g⟩⟩
  obtain ⟨r₁, r₂, hr, ⟨rep⟩⟩ := Nat.sInf_mem hne
  change r₁ + r₂ = polyCommComplexity g at hr
  have hmin := rank_mixedHessian_le_min_of_repr rep
  omega

/-- Bipartite inner-product polynomial $\mathsf{IP}_n(X, Y) = \sum_{i=1}^n X_i Y_i$. -/
noncomputable def innerProductPoly (R : Type*) [CommSemiring R] (n : ℕ) :
    MvPolynomial (Fin n ⊕ Fin n) R :=
  ∑ i : Fin n, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i)

/-- The mixed Hessian of $\mathsf{IP}_n$ is the $n \times n$ identity matrix. -/
theorem mixedHessian_innerProductPoly (R : Type*) [CommSemiring R] (n : ℕ) :
    mixedHessian (innerProductPoly R n) = (1 : Matrix (Fin n) (Fin n) _) := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [mixedHessian, innerProductPoly, Matrix.of_apply, Matrix.one_apply, map_sum]
  rw [Finset.sum_eq_single j]
  · simp [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, eq_comm]
  · intro k _ hkj
    simp [Derivation.leibniz, MvPolynomial.pderiv_X, Ne.symm hkj]
  · intro hm; exact absurd (Finset.mem_univ j) hm

/-- **Tight algebraic evaluation communication complexity of inner product**: over every field $F$,
$c(\mathsf{IP}_n) = 2n$. -/
theorem polyCommComplexity_innerProduct {F : Type*} [Field F] (n : ℕ) :
    polyCommComplexity (innerProductPoly F n) = 2 * n := by
  refine le_antisymm (polyCommComplexity_le_two_mul _) ?_
  have hrank : (mixedHessianOverRat (innerProductPoly F n)).rank = n := by
    simp [mixedHessianOverRat, mixedHessian_innerProductPoly]
  have hlb := two_mul_rank_mixedHessian_le_polyCommComplexity (innerProductPoly F n)
  rwa [hrank] at hlb

/-! ### Deterministic Zero-Test Communication Protocols and Vieta's Multiset Reduction -/

/-- Party speaking at an internal node of a bipartite algebraic protocol. -/
inductive Speaker : Type
  | alice
  | bob
  deriving DecidableEq, Repr

/-- Deterministic zero-test algebraic communication protocol subtree at transcript length `m`. -/
inductive ZeroTestTree.{u} (R : Type u) [CommSemiring R] (n : ℕ) : ℕ → Type u
  | leaf {m : ℕ} (accept : Bool) : ZeroTestTree R n m
  | node {m : ℕ} (speaker : Speaker) (msg : MvPolynomial (Fin n) R)
      (test : MvPolynomial (Fin (m + 1)) R)
      (zeroChild nonzeroChild : ZeroTestTree R n (m + 1)) :
      ZeroTestTree R n m

/-- Worst-case communication depth of a `ZeroTestTree`. -/
def ZeroTestTree.cost {R : Type*} [CommSemiring R] {n : ℕ} :
    ∀ {m : ℕ}, ZeroTestTree R n m → ℕ
  | _, .leaf _ => 0
  | _, .node _ _ _ zC nzC => 1 + max zC.cost nzC.cost

/-- Evaluation of a `ZeroTestTree` from transcript prefix `tr : Fin m → R`. -/
noncomputable def ZeroTestTree.evalFrom {R : Type*} [CommSemiring R] {n : ℕ} :
    ∀ {m : ℕ}, ZeroTestTree R n m → (Fin m → R) → (Fin n → R) × (Fin n → R) → Bool
  | _, .leaf acc, _, _ => acc
  | _, .node sp msg test zC nzC, tr, u =>
    let h := match sp with
      | .alice => MvPolynomial.eval u.1 msg
      | .bob => MvPolynomial.eval u.2 msg
    let tr' := Fin.snoc tr h
    @ite _ (MvPolynomial.eval tr' test = 0) (Classical.propDecidable _)
      (zC.evalFrom tr' u) (nzC.evalFrom tr' u)

/-- Output of a root zero-test protocol `C : ZeroTestTree R n 0` on `(x, y) ∈ R^n × R^n`. -/
noncomputable def ZeroTestTree.eval {R : Type*} [CommSemiring R] {n : ℕ}
    (C : ZeroTestTree R n 0) (u : (Fin n → R) × (Fin n → R)) : Bool :=
  C.evalFrom Fin.elim0 u

private theorem multiset_map_univ_eq_iff_perm {α : Type*} :
    ∀ {n : ℕ} (x y : Fin n → α),
      Multiset.map x Finset.univ.val = Multiset.map y Finset.univ.val ↔
        ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, x i = y (σ i)
  | 0, _, _ =>
    ⟨fun _ ↦ ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩, fun _ ↦ rfl⟩
  | n + 1, x, y => by
    have huniv : (Finset.univ : Finset (Fin (n + 1))).val =
        (0 : Fin (n + 1)) ::ₘ (Finset.univ : Finset (Fin n)).val.map Fin.succ := by
      simpa using congrArg Finset.val (Fin.univ_succ (n := n))
    refine ⟨fun hmap ↦ ?_, fun ⟨σ, hσ⟩ ↦ ?_⟩
    · have hx0 : x 0 ∈ Multiset.map y (Finset.univ : Finset (Fin (n + 1))).val := by
        rw [← hmap]
        exact Multiset.mem_map_of_mem x (Finset.mem_def.mp (Finset.mem_univ (0 : Fin (n + 1))))
      obtain ⟨j₀, _, hyj0⟩ := Multiset.mem_map.mp hx0
      let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j₀
      let y' : Fin (n + 1) → α := y ∘ τ
      have hy'0 : y' 0 = x 0 := by simp [y', τ, hyj0]
      have htau_univ :
          Multiset.map τ (Finset.univ : Finset (Fin (n + 1))).val =
            (Finset.univ : Finset (Fin (n + 1))).val := by
        have hfin : Finset.map τ.toEmbedding Finset.univ = Finset.univ := by ext k; simp
        exact congrArg Finset.val hfin
      have hmap' : Multiset.map x (Finset.univ : Finset (Fin (n + 1))).val =
          Multiset.map y' (Finset.univ : Finset (Fin (n + 1))).val := by
        dsimp [y']; rw [← Multiset.map_map, htau_univ, hmap]
      rw [huniv, Multiset.map_cons, Multiset.map_cons, hy'0, Multiset.cons_inj_right,
        Multiset.map_map, Multiset.map_map] at hmap'
      obtain ⟨σ₀, hσ₀⟩ :=
        (multiset_map_univ_eq_iff_perm (x ∘ Fin.succ) (y' ∘ Fin.succ)).mp hmap'
      let σ_lift : Equiv.Perm (Fin (n + 1)) :=
        { toFun := Fin.cases 0 (fun i ↦ (σ₀ i).succ)
          invFun := Fin.cases 0 (fun i ↦ (σ₀.symm i).succ)
          left_inv := fun k ↦ by rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩ <;> simp
          right_inv := fun k ↦ by rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩ <;> simp }
      refine ⟨σ_lift.trans τ, fun k ↦ ?_⟩
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
      · simpa [σ_lift, y'] using hy'0.symm
      · simpa [σ_lift, y', Function.comp_apply] using hσ₀ i
    · have hσ_univ :
          Multiset.map σ (Finset.univ : Finset (Fin (n + 1))).val =
            (Finset.univ : Finset (Fin (n + 1))).val := by
        have hfin : Finset.map σ.toEmbedding Finset.univ = Finset.univ := by ext k; simp
        exact congrArg Finset.val hfin
      have hx_eq : x = y ∘ σ := funext hσ
      rw [hx_eq, ← Multiset.map_map, hσ_univ]

/-- Unordered (multiset) equality of two $n$-tuples over an integral domain $R$ is equivalent to
equality of all $n$ elementary symmetric polynomials $e_1, \dots, e_n$. -/
theorem unorderedEquality_iff_esymm_eq {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (x y : Fin n → R) :
    (∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, x i = y (σ i)) ↔
      ∀ k : Fin n,
        MvPolynomial.eval x (MvPolynomial.esymm (Fin n) R (k.1 + 1)) =
          MvPolynomial.eval y (MvPolynomial.esymm (Fin n) R (k.1 + 1)) := by
  refine ⟨fun ⟨σ, hσ⟩ k ↦ ?_, fun hesymm ↦ ?_⟩
  · have hx_eq : x = y ∘ σ := funext hσ
    rw [hx_eq, ← MvPolynomial.eval_rename, MvPolynomial.rename_esymm]
  · let mx : Multiset R := Finset.univ.val.map x
    let my : Multiset R := Finset.univ.val.map y
    have hcard_x : mx.card = n := by simp [mx]
    have hcard_y : my.card = n := by simp [my]
    have hpoly_eq :
        (mx.map fun a ↦ Polynomial.X - Polynomial.C a).prod =
          (my.map fun b ↦ Polynomial.X - Polynomial.C b).prod := by
      rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, hcard_x, hcard_y]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · simp
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 1 := ⟨j - 1, by omega⟩
        have hk_lt : k < n := by omega
        have hex (w : Fin n → R) :
            (Finset.univ.val.map w).esymm (k + 1) =
              MvPolynomial.eval w (MvPolynomial.esymm (Fin n) R (k + 1)) := by
          rw [← MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin n) R (k + 1) w,
            MvPolynomial.aeval_eq_eval]
        rw [hex x, hex y, hesymm ⟨k, hk_lt⟩]
    have hm_eq : mx = my := by
      rw [← Polynomial.roots_multiset_prod_X_sub_C mx, hpoly_eq,
        Polynomial.roots_multiset_prod_X_sub_C my]
    exact (multiset_map_univ_eq_iff_perm x y).mp hm_eq

end CslibFrontier.Complexity.Communication
