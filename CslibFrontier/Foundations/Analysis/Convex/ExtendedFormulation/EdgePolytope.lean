module

public import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation
public import CslibFrontier.Foundations.Geometry.Polyhedra.Polytope
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.Reduction
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extended Formulations of Edge Polytopes and 0/1-Polytopes

This module develops extended formulation upper bounds for edge polytopes of balanced bipartite
graphs and reduces arbitrary `0/1`-polytopes in `ℝ^n` to balanced bipartite edge polytopes.

Using a block-biclique decomposition of the adjacency relation on `Fin m ⊕ Fin m`, every balanced
bipartite edge polytope admits an extended formulation of size `O(m^2 / log m)`. Projecting the
edge polytope of a balanced bipartite graph on `2 * 2^⌈n/2⌉` vertices yields an unconditional
`O(2^n / n)` extended formulation upper bound for every `0/1`-polytope `conv(A)` with
`A ⊆ {0, 1}^n`, as well as a conditional reduction from `O(m^c)` bipartite edge-polytope bounds
to `O(2^{c n / 2})` bounds for `0/1`-polytopes.

## Main definitions

* `CslibFrontier.ExtendedFormulation.booleanCube`: the Boolean cube `{0, 1}^n ⊆ ℝ^n`.
* `CslibFrontier.ExtendedFormulation.boolToVec`: embedding of `Fin n → Bool` into `{0, 1}^n`.
* `CslibFrontier.ExtendedFormulation.edgeCharVec`: characteristic vector `e_u + e_v` of a vertex
  pair `(u, v)`.
* `CslibFrontier.ExtendedFormulation.edgePolytope`: the edge polytope `conv{e_u + e_v : u ~ v}`
  of a simple graph.
* `CslibFrontier.ExtendedFormulation.IsBalancedBipartite`: predicate that every edge of a simple
  graph on `Fin m ⊕ Fin m` joins `Sum.inl` to `Sum.inr`.

## Main results

* `CslibFrontier.ExtendedFormulation.edgePolytope_extensionComplexity_le_block`: explicit
  block-biclique extended formulation bound for balanced bipartite edge polytopes.
* `CslibFrontier.ExtendedFormulation.edgePolytope_extensionComplexity_le_sq_div_log`: every
  balanced bipartite edge polytope on `2m` vertices (`m ≥ 2`) has extension complexity
  `O(m^2 / log m)`.
* `CslibFrontier.ExtendedFormulation.extensionComplexity_convexHull_zeroOne_le`: every
  `0/1`-polytope `conv(A)` (`A ⊆ {0, 1}^n`, `n ≥ 1`) has extension complexity `O(2^n / n)`.
* `CslibFrontier.ExtendedFormulation.extensionComplexity_convexHull_zeroOne_of_edgePolytope`:
  conditional `O(2^{c n / 2})` upper bound on `0/1`-polytopes from `O(m^c)` bounds on balanced
  bipartite edge polytopes.
-/

public section

namespace CslibFrontier.ExtendedFormulation

open Set Matrix Cslib.Polyhedra

/-- The Boolean cube `{0, 1}^n ⊆ Fin n → ℝ`. -/
@[expose] def booleanCube (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i, x i = 0 ∨ x i = 1}

/-- Embed a Boolean vector `σ : Fin n → Bool` into `{0, 1}^n ⊆ Fin n → ℝ`. -/
@[expose] def boolToVec {n : ℕ} (σ : Fin n → Bool) : Fin n → ℝ :=
  fun i => if σ i then 1 else 0

/-- Characteristic vector `e_u + e_v` of a pair of vertices `(u, v)` in `V → ℝ`. -/
@[expose] def edgeCharVec {V : Type*} [DecidableEq V] (u v : V) : V → ℝ :=
  Pi.single u (1 : ℝ) + Pi.single v (1 : ℝ)

/-- The edge polytope `conv{e_u + e_v : u ~ v}` of a simple graph `G`. -/
@[expose] def edgePolytope {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Set (V → ℝ) :=
  convexHull ℝ {x : V → ℝ | ∃ u v : V, G.Adj u v ∧ x = edgeCharVec u v}

/-- A simple graph on `Fin m ⊕ Fin m` is balanced bipartite if every edge connects `Sum.inl` to
`Sum.inr`. -/
@[expose] def IsBalancedBipartite {m : ℕ} (G : SimpleGraph (Fin m ⊕ Fin m)) : Prop :=
  ∀ u v : Fin m ⊕ Fin m, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)

private theorem boolToVec_mem_booleanCube {n : ℕ} (σ : Fin n → Bool) :
    boolToVec σ ∈ booleanCube n := by
  intro i
  cases h : σ i <;> simp [boolToVec, h]

private theorem range_boolToVec (n : ℕ) : Set.range (boolToVec (n := n)) = booleanCube n := by
  ext x
  simp only [Set.mem_range, booleanCube, mem_ofPred_eq]
  constructor
  · rintro ⟨σ, rfl⟩
    exact boolToVec_mem_booleanCube σ
  · intro hx
    refine ⟨fun i => decide (x i = 1), funext fun i => ?_⟩
    rcases hx i with h0 | h1
    · simp [boolToVec, h0]
    · simp [boolToVec, h1]

private noncomputable def halfSplitLinearMap (k : ℕ) :
    ((Fin k → Bool) ⊕ (Fin k → Bool) → ℝ) →ₗ[ℝ] (Fin (2 * k) → ℝ) where
  toFun x i :=
    if h : i.1 < k then
      ∑ b₁ : Fin k → Bool, x (.inl b₁) * (if b₁ ⟨i.1, h⟩ then 1 else 0)
    else
      ∑ b₂ : Fin k → Bool, x (.inr b₂) * (if b₂ ⟨i.1 - k, by omega⟩ then 1 else 0)
  map_add' x y := by
    ext i
    simp only [Pi.add_apply]
    by_cases h : i.1 < k
    · simp only [h, ↓reduceDIte, add_mul, Finset.sum_add_distrib]
    · simp only [h, ↓reduceDIte, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    by_cases h : i.1 < k
    · simp only [h, ↓reduceDIte, Finset.mul_sum, mul_assoc]
    · simp only [h, ↓reduceDIte, Finset.mul_sum, mul_assoc]

private def splitBoolPair {k : ℕ} (σ : Fin (2 * k) → Bool) :
    (Fin k → Bool) × (Fin k → Bool) :=
  (fun i => σ ⟨i.1, by omega⟩, fun j => σ ⟨k + j.1, by omega⟩)

private def joinBoolPair {k : ℕ} (b₁ b₂ : Fin k → Bool) : Fin (2 * k) → Bool :=
  fun i => if h : i.1 < k then b₁ ⟨i.1, h⟩ else b₂ ⟨i.1 - k, by omega⟩

private theorem halfSplitLinearMap_edgeCharVec {k : ℕ} (b₁ b₂ : Fin k → Bool) :
    halfSplitLinearMap k (edgeCharVec (Sum.inl b₁) (Sum.inr b₂)) =
      boolToVec (joinBoolPair b₁ b₂) := by
  ext i
  simp only [halfSplitLinearMap, LinearMap.coe_mk, AddHom.coe_mk, boolToVec, joinBoolPair]
  by_cases h : i.1 < k
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single_of_mem b₁ (Finset.mem_univ _)]
    · simp [edgeCharVec]
    · intro b _ hb
      have hne : (Sum.inl b : (Fin k → Bool) ⊕ (Fin k → Bool)) ≠ Sum.inl b₁ :=
        Sum.inl_injective.ne hb
      simp [edgeCharVec, Pi.single_eq_of_ne hne]
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single_of_mem b₂ (Finset.mem_univ _)]
    · simp [edgeCharVec]
    · intro b _ hb
      have hne : (Sum.inr b : (Fin k → Bool) ⊕ (Fin k → Bool)) ≠ Sum.inr b₂ :=
        Sum.inr_injective.ne hb
      simp [edgeCharVec, Pi.single_eq_of_ne hne]

private def truncLinearMap (n m : ℕ) (h : n ≤ m) : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x i := x (Fin.castLE h i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Explicit block-biclique extended formulation upper bound for balanced bipartite edge polytopes:
for any block width `k ≥ 1`,
`extensionComplexity (edgePolytope G) ≤ max 1 (((m + k - 1) / k) * (k * 2^k + m))`. -/
theorem edgePolytope_extensionComplexity_le_block {m : ℕ} (G : SimpleGraph (Fin m ⊕ Fin m))
    (hG : IsBalancedBipartite G) (k : ℕ) (hk : 1 ≤ k) :
    extensionComplexity (edgePolytope G) ≤
      (max 1 (((m + k - 1) / k) * k * 2 ^ k + ((m + k - 1) / k) * m) : ℕ) := by
  classical
  by_cases hemp : ¬ ∃ u v, G.Adj u v
  · have hP : edgePolytope G = ∅ := by
      have hS : {x : Fin m ⊕ Fin m → ℝ | ∃ u v, G.Adj u v ∧ x = edgeCharVec u v} = ∅ := by
        ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨u, v, huv, _⟩; exact hemp ⟨u, v, huv⟩
      rw [edgePolytope, hS, convexHull_empty]
    have hEF : IsExtendedFormulation (∅ : Set (Fin m ⊕ Fin m → ℝ))
        (0 : Matrix (Fin 1) (Fin m ⊕ Fin m) ℝ) (0 : Matrix (Fin 1) (Fin 0) ℝ) (fun _ => (-1 : ℝ))
        (0 : Matrix (Fin 0) (Fin m ⊕ Fin m) ℝ) (0 : Matrix (Fin 0) (Fin 0) ℝ) 0 := by
      intro x
      simp only [mem_empty_iff_false, false_iff, not_exists, not_and]
      intro _ hle
      have := hle 0
      simp at this
      linarith
    rw [hP]
    refine hEF.extensionComplexity_le.trans ?_
    simp only [Fintype.card_fin]
    exact_mod_cast le_max_left 1 _
  let t : ℕ := (m + k - 1) / k
  let Q := Fin t × (Fin k → Bool)
  let S : Q → Finset (Fin m) := fun q =>
    Finset.univ.filter fun a => a.1 / k = q.1.1 ∧ q.2 ⟨a.1 % k, Nat.mod_lt _ hk⟩ = true
  let R : Q → Finset (Fin m) := fun q =>
    Finset.univ.filter fun b =>
      ∀ r : Fin k, q.2 r = decide (∃ h : q.1.1 * k + r.1 < m,
        G.Adj (.inl ⟨q.1.1 * k + r.1, h⟩) (.inr b))
  have hSR_adj : ∀ q a b, a ∈ S q → b ∈ R q → G.Adj (.inl a) (.inr b) := by
    intro q a b ha hb
    obtain ⟨hdiv, hmask⟩ := (Finset.mem_filter.1 ha).2
    have hbr := (Finset.mem_filter.1 hb).2 ⟨a.1 % k, Nat.mod_lt _ hk⟩
    rw [hmask] at hbr
    have hdec : ∃ h : q.1.1 * k + a.1 % k < m,
        G.Adj (.inl ⟨q.1.1 * k + a.1 % k, h⟩) (.inr b) := of_decide_eq_true hbr.symm
    obtain ⟨h, hadj⟩ := hdec
    have heq : (⟨q.1.1 * k + a.1 % k, h⟩ : Fin m) = a := Fin.ext (by
      dsimp; rw [← hdiv, mul_comm, Nat.div_add_mod])
    rwa [heq] at hadj
  have hSR_cover : ∀ a b : Fin m, G.Adj (.inl a) (.inr b) →
      ∃ q : Q, a ∈ S q ∧ b ∈ R q := by
    intro a b hadj
    have hjlt : a.1 / k < t := by
      dsimp only [t]
      have h1 : (a.1 / k + 1) * k ≤ m + k - 1 := by
        have hdm := Nat.div_mul_le_self a.1 k
        have ha := a.2
        rw [Nat.add_mul, one_mul]
        omega
      exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hk).2 h1)
    let j : Fin t := ⟨a.1 / k, hjlt⟩
    let mask : Fin k → Bool := fun r =>
      decide (∃ h : j.1 * k + r.1 < m, G.Adj (.inl ⟨j.1 * k + r.1, h⟩) (.inr b))
    refine ⟨(j, mask), ?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ a, rfl, ?_⟩
      simp only [mask, decide_eq_true_eq]
      have hidx : j.1 * k + a.1 % k = a.1 := by
        dsimp only [j]; rw [mul_comm, Nat.div_add_mod]
      have hlt : j.1 * k + a.1 % k < m := hidx.symm ▸ a.2
      refine ⟨hlt, ?_⟩
      have heq : (⟨j.1 * k + a.1 % k, hlt⟩ : Fin m) = a := Fin.ext hidx
      rwa [heq]
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ b, fun _ => rfl⟩
  let IL := Σ q : Q, {a : Fin m // a ∈ S q}
  let IR := Σ q : Q, {b : Fin m // b ∈ R q}
  let κ := Q ⊕ IL ⊕ IR
  let σ := IL ⊕ IR
  let τ := Unit ⊕ Q ⊕ Q ⊕ (Fin m ⊕ Fin m)
  let E : Matrix σ (Fin m ⊕ Fin m) ℝ := 0
  let F : Matrix σ κ ℝ := Matrix.of fun s y =>
    match s, y with
    | .inl i, .inr (.inl i') => if i' = i then -1 else 0
    | .inr j, .inr (.inr j') => if j' = j then -1 else 0
    | _, _ => 0
  let g : σ → ℝ := 0
  let E' : Matrix τ (Fin m ⊕ Fin m) ℝ := Matrix.of fun r v =>
    match r with
    | .inr (.inr (.inr v')) => if v = v' then -1 else 0
    | _ => 0
  let F' : Matrix τ κ ℝ := Matrix.of fun r y =>
    match r, y with
    | .inl (), .inl _ => 1
    | .inr (.inl q), .inl q' => if q' = q then -1 else 0
    | .inr (.inl q), .inr (.inl i) => if i.1 = q then 1 else 0
    | .inr (.inr (.inl q)), .inl q' => if q' = q then -1 else 0
    | .inr (.inr (.inl q)), .inr (.inr j) => if j.1 = q then 1 else 0
    | .inr (.inr (.inr (.inl a))), .inr (.inl i) => if i.2.1 = a then 1 else 0
    | .inr (.inr (.inr (.inr b))), .inr (.inr j) => if j.2.1 = b then 1 else 0
    | _, _ => 0
  let g' : τ → ℝ := fun r => match r with
    | .inl () => 1
    | _ => 0
  have hEF : IsExtendedFormulation (edgePolytope G) E F g E' F' g' := by
    have hsys : ∀ (z : Fin m ⊕ Fin m → ℝ) (y : κ → ℝ),
        (E *ᵥ z + F *ᵥ y ≤ g ∧ E' *ᵥ z + F' *ᵥ y = g') ↔
        (∀ i : IL, 0 ≤ y (.inr (.inl i))) ∧
        (∀ j : IR, 0 ≤ y (.inr (.inr j))) ∧
        (∑ q : Q, y (.inl q) = 1) ∧
        (∀ q : Q, ∑ a : {a // a ∈ S q}, y (.inr (.inl ⟨q, a⟩)) = y (.inl q)) ∧
        (∀ q : Q, ∑ b : {b // b ∈ R q}, y (.inr (.inr ⟨q, b⟩)) = y (.inl q)) ∧
        (∀ a : Fin m, z (.inl a) = ∑ i : IL, if i.2.1 = a then y (.inr (.inl i)) else 0) ∧
        (∀ b : Fin m, z (.inr b) = ∑ j : IR, if j.2.1 = b then y (.inr (.inr j)) else 0) := by
      intro z y
      have hineq : E *ᵥ z + F *ᵥ y ≤ g ↔
          (∀ i : IL, 0 ≤ y (.inr (.inl i))) ∧ (∀ j : IR, 0 ≤ y (.inr (.inr j))) := by
        dsimp only [σ, κ]
        simp only [E, Matrix.zero_mulVec, zero_add, Pi.le_def, Sum.forall, g, Pi.zero_apply,
          F, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type, zero_mul,
          Finset.sum_const_zero, add_zero, ite_mul, neg_mul, one_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, neg_nonpos]
      have heq : E' *ᵥ z + F' *ᵥ y = g' ↔
          (∑ q : Q, y (.inl q) = 1) ∧
          (∀ q : Q, ∑ a : {a // a ∈ S q}, y (.inr (.inl ⟨q, a⟩)) = y (.inl q)) ∧
          (∀ q : Q, ∑ b : {b // b ∈ R q}, y (.inr (.inr ⟨q, b⟩)) = y (.inl q)) ∧
          (∀ a : Fin m, z (.inl a) = ∑ i : IL, if i.2.1 = a then y (.inr (.inl i)) else 0) ∧
          (∀ b : Fin m, z (.inr b) = ∑ j : IR, if j.2.1 = b then y (.inr (.inr j)) else 0) := by
        dsimp only [τ, κ]
        rw [funext_iff, Sum.forall, Unique.forall_iff, Sum.forall, Sum.forall, Sum.forall]
        refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
        · simp [E', F', g', κ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        · refine forall_congr' fun q => ?_
          simp only [Pi.add_apply, E', F', g', κ, Matrix.mulVec, dotProduct, Matrix.of_apply,
            zero_mul, Finset.sum_const_zero, zero_add, Fintype.sum_sum_type, add_zero,
            ite_mul, neg_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [Fintype.sum_sigma]
          have hsum_q : ∑ q' : Q, ∑ a : {a // a ∈ S q'},
              (if q' = q then y (.inr (.inl ⟨q', a⟩)) else 0) =
              ∑ a : {a // a ∈ S q}, y (.inr (.inl ⟨q, a⟩)) := by
            rw [Finset.sum_eq_single q]
            · simp
            · intro q' _ hne; simp [hne]
            · simp
          rw [hsum_q, neg_add_eq_zero]
          exact eq_comm
        · refine forall_congr' fun q => ?_
          simp only [Pi.add_apply, E', F', g', κ, Matrix.mulVec, dotProduct, Matrix.of_apply,
            zero_mul, Finset.sum_const_zero, zero_add, Fintype.sum_sum_type,
            ite_mul, neg_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [Fintype.sum_sigma]
          have hsum_q : ∑ q' : Q, ∑ b : {b // b ∈ R q'},
              (if q' = q then y (.inr (.inr ⟨q', b⟩)) else 0) =
              ∑ b : {b // b ∈ R q}, y (.inr (.inr ⟨q, b⟩)) := by
            rw [Finset.sum_eq_single q]
            · simp
            · intro q' _ hne; simp [hne]
            · simp
          rw [hsum_q, neg_add_eq_zero]
          exact eq_comm
        · refine forall_congr' fun a => ?_
          simp only [Pi.add_apply, E', F', g', κ, Matrix.mulVec, dotProduct, Matrix.of_apply,
            ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            Fintype.sum_sum_type, Finset.sum_const_zero, zero_add, add_zero]
          rw [neg_add_eq_zero]
        · refine forall_congr' fun b => ?_
          simp only [Pi.add_apply, E', F', g', κ, Matrix.mulVec, dotProduct, Matrix.of_apply,
            ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            Fintype.sum_sum_type, Finset.sum_const_zero, zero_add]
          rw [neg_add_eq_zero]
      rw [hineq, heq]
      tauto
    intro x
    constructor
    · intro hx
      let Feas : Set (Fin m ⊕ Fin m → ℝ) :=
        {z | ∃ y : κ → ℝ, E *ᵥ z + F *ᵥ y ≤ g ∧ E' *ᵥ z + F' *ᵥ y = g'}
      have hconv : Convex ℝ Feas := by
        rintro z₁ ⟨y₁, h1, h1'⟩ z₂ ⟨y₂, h2, h2'⟩ c₁ c₂ hc₁ hc₂ hc12
        refine ⟨c₁ • y₁ + c₂ • y₂, ?_, ?_⟩
        · intro s
          have hmul : (E *ᵥ (c₁ • z₁ + c₂ • z₂) + F *ᵥ (c₁ • y₁ + c₂ • y₂)) s =
              c₁ * (E *ᵥ z₁ + F *ᵥ y₁) s + c₂ * (E *ᵥ z₂ + F *ᵥ y₂) s := by
            simp [Matrix.mulVec_add, Matrix.mulVec_smul]; ring
          rw [hmul]
          calc c₁ * (E *ᵥ z₁ + F *ᵥ y₁) s + c₂ * (E *ᵥ z₂ + F *ᵥ y₂) s
              ≤ c₁ * g s + c₂ * g s :=
                add_le_add (mul_le_mul_of_nonneg_left (h1 s) hc₁)
                  (mul_le_mul_of_nonneg_left (h2 s) hc₂)
            _ = (c₁ + c₂) * g s := by ring
            _ = g s := by rw [hc12, one_mul]
        · ext r
          have hmul : (E' *ᵥ (c₁ • z₁ + c₂ • z₂) + F' *ᵥ (c₁ • y₁ + c₂ • y₂)) r =
              c₁ * (E' *ᵥ z₁ + F' *ᵥ y₁) r + c₂ * (E' *ᵥ z₂ + F' *ᵥ y₂) r := by
            simp [Matrix.mulVec_add, Matrix.mulVec_smul]; ring
          rw [hmul, h1', h2']
          calc c₁ * g' r + c₂ * g' r = (c₁ + c₂) * g' r := by ring
            _ = g' r := by rw [hc12, one_mul]
      refine convexHull_min ?_ hconv hx
      rintro _ ⟨u, v, huv, rfl⟩
      have hpair : ∃ a b : Fin m, G.Adj (.inl a) (.inr b) ∧
          edgeCharVec u v = edgeCharVec (.inl a) (.inr b) := by
        rcases u with a | b <;> rcases v with a' | b'
        · exfalso; rcases hG _ _ huv with ⟨_, h⟩ | ⟨h, _⟩ <;> simp at h
        · exact ⟨a, b', huv, rfl⟩
        · exact ⟨a', b, huv.symm, by simp [edgeCharVec, add_comm]⟩
        · exfalso; rcases hG _ _ huv with ⟨h, _⟩ | ⟨_, h⟩ <;> simp at h
      obtain ⟨a, b, hab, hvec⟩ := hpair
      rw [hvec]
      obtain ⟨q₀, haS, hbR⟩ := hSR_cover a b hab
      let y : κ → ℝ := fun u => match u with
        | .inl q => if q = q₀ then 1 else 0
        | .inr (.inl i) => if i = ⟨q₀, ⟨a, haS⟩⟩ then 1 else 0
        | .inr (.inr j) => if j = ⟨q₀, ⟨b, hbR⟩⟩ then 1 else 0
      refine ⟨y, (hsys _ y).2 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro i; dsimp [y]; split_ifs <;> norm_num
      · intro j; dsimp [y]; split_ifs <;> norm_num
      · simp [y]
      · intro q
        by_cases hq : q = q₀
        · subst hq
          simp only [y, ↓reduceIte]
          rw [Finset.sum_eq_single ⟨a, haS⟩]
          · simp
          · intro a' _ hne
            have : (⟨q, a'⟩ : IL) ≠ ⟨q, ⟨a, haS⟩⟩ := fun h => hne (eq_of_heq (Sigma.mk.inj h).2)
            simp [this]
          · simp
        · simp only [y, hq, ↓reduceIte]
          refine Finset.sum_eq_zero fun a' _ => ?_
          have : (⟨q, a'⟩ : IL) ≠ ⟨q₀, ⟨a, haS⟩⟩ := fun h => hq (Sigma.mk.inj h).1
          simp [this]
      · intro q
        by_cases hq : q = q₀
        · subst hq
          simp only [y, ↓reduceIte]
          rw [Finset.sum_eq_single ⟨b, hbR⟩]
          · simp
          · intro b' _ hne
            have : (⟨q, b'⟩ : IR) ≠ ⟨q, ⟨b, hbR⟩⟩ := fun h => hne (eq_of_heq (Sigma.mk.inj h).2)
            simp [this]
          · simp
        · simp only [y, hq, ↓reduceIte]
          refine Finset.sum_eq_zero fun b' _ => ?_
          have : (⟨q, b'⟩ : IR) ≠ ⟨q₀, ⟨b, hbR⟩⟩ := fun h => hq (Sigma.mk.inj h).1
          simp [this]
      · intro a'
        simp only [edgeCharVec, Pi.add_apply, Pi.single_apply, Sum.inl.injEq, reduceCtorEq,
          ↓reduceIte, add_zero, y]
        rw [Finset.sum_eq_single (⟨q₀, ⟨a, haS⟩⟩ : IL)]
        · by_cases h : a = a' <;> simp [h, eq_comm]
        · intro i _ hne; simp [hne]
        · simp
      · intro b'
        simp only [edgeCharVec, Pi.add_apply, Pi.single_apply, reduceCtorEq, Sum.inr.injEq,
          ↓reduceIte, zero_add, y]
        rw [Finset.sum_eq_single (⟨q₀, ⟨b, hbR⟩⟩ : IR)]
        · by_cases h : b = b' <;> simp [h, eq_comm]
        · intro j _ hne; simp [hne]
        · simp
    · rintro ⟨y, hy⟩
      obtain ⟨hu0, hw0, hlam1, hlam_u, hlam_w, hx_inl, hx_inr⟩ := (hsys x y).1 hy
      have hlam0 : ∀ q : Q, 0 ≤ y (.inl q) := fun q =>
        hlam_u q ▸ Finset.sum_nonneg fun a _ => hu0 ⟨q, a⟩
      let γ := Σ q : Q, {a : Fin m // a ∈ S q} × {b : Fin m // b ∈ R q}
      let wt : γ → ℝ := fun idx =>
        if y (.inl idx.1) = 0 then 0
        else y (.inr (.inl ⟨idx.1, idx.2.1⟩)) * y (.inr (.inr ⟨idx.1, idx.2.2⟩)) / y (.inl idx.1)
      let pt : γ → (Fin m ⊕ Fin m → ℝ) := fun idx =>
        edgeCharVec (.inl idx.2.1.1) (.inr idx.2.2.1)
      have hwt0 : ∀ idx : γ, 0 ≤ wt idx := fun idx => by
        dsimp only [wt]
        split_ifs with h
        · exact le_rfl
        · exact div_nonneg (mul_nonneg (hu0 _) (hw0 _)) (hlam0 idx.1)
      have hwt_sum : ∑ idx : γ, wt idx = 1 := by
        rw [Fintype.sum_sigma]
        calc ∑ q : Q, ∑ p : {a // a ∈ S q} × {b // b ∈ R q}, wt ⟨q, p⟩
            = ∑ q : Q, y (.inl q) := by
              refine Finset.sum_congr rfl fun q _ => ?_
              by_cases hq : y (.inl q) = 0
              · simp [wt, hq]
              · simp only [wt, hq, ↓reduceIte]
                rw [Fintype.sum_prod_type]
                calc ∑ a : {a // a ∈ S q}, ∑ b : {b // b ∈ R q},
                      y (.inr (.inl ⟨q, a⟩)) * y (.inr (.inr ⟨q, b⟩)) / y (.inl q)
                    = (∑ a : {a // a ∈ S q}, y (.inr (.inl ⟨q, a⟩))) *
                      (∑ b : {b // b ∈ R q}, y (.inr (.inr ⟨q, b⟩))) / y (.inl q) := by
                        simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum,
                          ← Finset.sum_mul]
                  _ = y (.inl q) * y (.inl q) / y (.inl q) := by rw [hlam_u q, hlam_w q]
                  _ = y (.inl q) := mul_div_cancel_right₀ _ hq
          _ = 1 := hlam1
      have hcomb : ∑ idx : γ, wt idx • pt idx = x := by
        ext (a | b)
        · rw [Finset.sum_apply, hx_inl a]
          simp only [Pi.smul_apply, smul_eq_mul, pt, edgeCharVec, Pi.add_apply, Pi.single_apply,
            Sum.inl.injEq, reduceCtorEq, ↓reduceIte, add_zero]
          rw [Fintype.sum_sigma, Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a' _ => ?_
          by_cases ha' : a'.1 = a
          · subst ha'
            simp only [↓reduceIte, mul_one]
            by_cases hq : y (.inl q) = 0
            · simp only [wt, hq, ↓reduceIte, Finset.sum_const_zero]
              have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun a'' _ => hu0 ⟨q, a''⟩).1
                ((hlam_u q).trans hq) a' (Finset.mem_univ a')
              exact hzero.symm
            · simp only [wt, hq, ↓reduceIte]
              simp_rw [div_eq_mul_inv]
              rw [← Finset.sum_mul, ← Finset.mul_sum, hlam_w q, mul_assoc,
                mul_inv_cancel₀ hq, mul_one]
          · simp [ha', Ne.symm ha']
        · rw [Finset.sum_apply, hx_inr b]
          simp only [Pi.smul_apply, smul_eq_mul, pt, edgeCharVec, Pi.add_apply, Pi.single_apply,
            reduceCtorEq, Sum.inr.injEq, ↓reduceIte, zero_add]
          rw [Fintype.sum_sigma, Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun b' _ => ?_
          by_cases hb' : b'.1 = b
          · subst hb'
            simp only [↓reduceIte, mul_one]
            by_cases hq : y (.inl q) = 0
            · simp only [wt, hq, ↓reduceIte, Finset.sum_const_zero]
              have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun b'' _ => hw0 ⟨q, b''⟩).1
                ((hlam_w q).trans hq) b' (Finset.mem_univ b')
              exact hzero.symm
            · simp only [wt, hq, ↓reduceIte]
              simp_rw [div_eq_mul_inv]
              rw [← Finset.sum_mul, ← Finset.sum_mul, hlam_u q, mul_comm (y (.inl q)), mul_assoc,
                mul_inv_cancel₀ hq, mul_one]
          · simp [hb', Ne.symm hb']
      rw [← hcomb, edgePolytope]
      exact mem_convexHull_iff_exists_fintype.2 ⟨γ, inferInstance, wt, pt, hwt0, hwt_sum,
        fun idx => ⟨.inl idx.2.1.1, .inr idx.2.2.1,
          hSR_adj idx.1 idx.2.1.1 idx.2.2.1 idx.2.1.2 idx.2.2.2, rfl⟩, rfl⟩
  have hcard_IL : Fintype.card IL ≤ t * k * 2 ^ k := by
    rw [Fintype.card_sigma]
    have hSq : ∀ q : Q, Fintype.card {a : Fin m // a ∈ S q} ≤ k := by
      intro q
      let f : {a : Fin m // a ∈ S q} → Fin k := fun a => ⟨a.1.1 % k, Nat.mod_lt _ hk⟩
      have hf : Function.Injective f := by
        intro a₁ a₂ heq
        apply Subtype.ext; apply Fin.ext
        have h1 := (Finset.mem_filter.1 a₁.2).2.1
        have h2 := (Finset.mem_filter.1 a₂.2).2.1
        have hdiv : a₁.1.1 / k = a₂.1.1 / k := h1.trans h2.symm
        have hmod : a₁.1.1 % k = a₂.1.1 % k := congrArg Fin.val heq
        rw [← Nat.div_add_mod a₁.1.1 k, ← Nat.div_add_mod a₂.1.1 k, hdiv, hmod]
      simpa using Fintype.card_le_of_injective f hf
    calc ∑ q : Q, Fintype.card {a : Fin m // a ∈ S q}
        ≤ ∑ _q : Q, k := Finset.sum_le_sum fun q _ => hSq q
      _ = Fintype.card Q * k := by simp
      _ = t * k * 2 ^ k := by simp [Q]; ring
  have hcard_IR : Fintype.card IR = t * m := by
    rw [Fintype.card_sigma]
    have hsum : ∑ q : Q, Fintype.card {b : Fin m // b ∈ R q} =
        ∑ j : Fin t, ∑ mask : Fin k → Bool, (R (j, mask)).card := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun mask _ => ?_
      exact Fintype.card_coe _
    rw [hsum]
    have hper_j : ∀ j : Fin t, ∑ mask : Fin k → Bool, (R (j, mask)).card = m := by
      intro j
      let maskOf : Fin m → (Fin k → Bool) := fun b r =>
        decide (∃ h : j.1 * k + r.1 < m, G.Adj (.inl ⟨j.1 * k + r.1, h⟩) (.inr b))
      have hR_eq : ∀ mask : Fin k →
        Bool, R (j, mask) = Finset.univ.filter fun b => maskOf b = mask := by
        intro mask
        ext b
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, maskOf, eq_comm]
      simp_rw [hR_eq]
      have hpart := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin m)))
        (t := (Finset.univ : Finset (Fin k → Bool))) (g := maskOf)
      simpa using hpart
    simp [hper_j]
  have hcard_σ : Fintype.card σ ≤ t * k * 2 ^ k + t * m := by
    rw [Fintype.card_sum]
    omega
  refine hEF.extensionComplexity_le.trans ?_
  exact_mod_cast hcard_σ.trans (le_max_right 1 _)

/-- Every balanced bipartite edge polytope on `2m` vertices (`m ≥ 2`) has extension complexity
`O(m^2 / log m)`. -/
theorem edgePolytope_extensionComplexity_le_sq_div_log :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 2 ≤ m → ∀ (G : SimpleGraph (Fin m ⊕ Fin m)),
      IsBalancedBipartite G →
      ∃ r : ℕ, extensionComplexity (edgePolytope G) ≤ r ∧
        (r : ℝ) ≤ C * (m : ℝ) ^ 2 / Real.log m := by
  refine ⟨64, by norm_num, fun m hm G hG => ?_⟩
  let k : ℕ := max 1 (Nat.log 2 m / 2)
  have hk1 : 1 ≤ k := le_max_left 1 _
  let r : ℕ := max 1 (((m + k - 1) / k) * k * 2 ^ k + ((m + k - 1) / k) * m)
  refine ⟨r, edgePolytope_extensionComplexity_le_block G hG k hk1, ?_⟩
  have hm_pos : (0 : ℝ) < m := by positivity
  have hlog_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  rw [le_div_iff₀ hlog_pos]
  have hmlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hlog_le : Real.log m ≤ 4 * (k : ℝ) := by
    have h1 : Real.log (m : ℝ) ≤ Real.log ((2 ^ (Nat.log 2 m + 1) : ℕ) : ℝ) :=
      Real.log_le_log hm_pos (by exact_mod_cast hmlt.le)
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have h2 : ((Nat.log 2 m + 1 : ℕ) : ℝ) * Real.log 2 ≤ (Nat.log 2 m + 1 : ℕ) := by
      nlinarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
    have hk_ge : Nat.log 2 m + 1 ≤ 4 * k := by
      have hlog1 : 1 ≤ Nat.log 2 m := Nat.log_pos (by norm_num) hm
      have : Nat.log 2 m / 2 ≤ k := le_max_right 1 _
      omega
    have hk_geR : ((Nat.log 2 m + 1 : ℕ) : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast hk_ge
    linarith
  have hk_le_m : k ≤ m := by
    have hlog_le_m : Nat.log 2 m ≤ m := Nat.log_le_self 2 m
    dsimp only [k]
    omega
  have h2k_le : (2 ^ k : ℝ) * (k : ℝ) ≤ 4 * (m : ℝ) := by
    by_cases hm4 : m < 4
    · have hlog1 : Nat.log 2 m ≤ 1 := by
        by_contra h
        have h2 : 2 ≤ Nat.log 2 m := by omega
        have := Nat.pow_log_le_self 2 (by omega : m ≠ 0)
        have : 2 ^ 2 ≤ 2 ^ Nat.log 2 m := Nat.pow_le_pow_right (by norm_num) h2
        omega
      have hk_eq : k = 1 := by dsimp only [k]; omega
      rw [hk_eq]
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      norm_num; linarith
    · have hlog2 : 2 ≤ Nat.log 2 m :=
        Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega : 2 ^ 2 ≤ m)
      have hk_eq : k = Nat.log 2 m / 2 := by dsimp only [k]; omega
      have hpow2k : (2 ^ k) * (2 ^ k) ≤ m := by
        rw [← pow_add, ← two_mul]
        have h2kle : 2 * k ≤ Nat.log 2 m := by omega
        exact (Nat.pow_le_pow_right (by norm_num) h2kle).trans
          (Nat.pow_log_le_self 2 (by omega))
      have hk_le_2k : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
      have hprod : 2 ^ k * k ≤ m := (Nat.mul_le_mul_left _ hk_le_2k).trans hpow2k
      have hprodR : (2 ^ k : ℝ) * (k : ℝ) ≤ m := by exact_mod_cast hprod
      linarith
  have htk_le : ((m + k - 1) / k : ℕ) * (k : ℝ) ≤ 2 * m := by
    have h1 : (m + k - 1) / k * k ≤ m + k - 1 := Nat.div_mul_le_self _ k
    have h2 : m + k - 1 ≤ 2 * m := by omega
    exact_mod_cast h1.trans h2
  have htm_le : ((m + k - 1) / k : ℕ) * (m : ℝ) * (k : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by
    have h1 : ((m + k - 1) / k : ℕ) * (k : ℝ) * m ≤ 2 * m * m :=
      mul_le_mul_of_nonneg_right htk_le hm_pos.le
    nlinarith
  have hr_bound : (r : ℝ) * k ≤ 16 * (m : ℝ) ^ 2 := by
    have hterm1 : (((m + k - 1) / k * k * 2 ^ k : ℕ) : ℝ) * k ≤ 8 * (m : ℝ) ^ 2 := by
      push_cast
      calc (((m + k - 1) / k : ℕ) * (k : ℝ) * (2 : ℝ) ^ k) * (k : ℝ)
          = (((m + k - 1) / k : ℕ) * (k : ℝ)) * ((2 : ℝ) ^ k * (k : ℝ)) := by ring
        _ ≤ (2 * m) * (4 * m) := by
            have h2k_nn : (0 : ℝ) ≤ (2 : ℝ) ^ k * (k : ℝ) := by positivity
            exact mul_le_mul htk_le h2k_le h2k_nn (by positivity)
        _ = 8 * (m : ℝ) ^ 2 := by ring
    have hterm2 : (((m + k - 1) / k * m : ℕ) : ℝ) * k ≤ 2 * (m : ℝ) ^ 2 := by
      push_cast; exact htm_le
    have h1_le : (1 : ℝ) * k ≤ 16 * (m : ℝ) ^ 2 := by
      have : (k : ℝ) ≤ m := by exact_mod_cast hk_le_m
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    have hsum_le : (((m + k - 1) / k * k * 2 ^ k + (m + k - 1) / k * m : ℕ) : ℝ) * k ≤
        16 * (m : ℝ) ^ 2 := by
      push_cast at hterm1 hterm2 ⊢
      nlinarith
    dsimp only [r]
    rw [Nat.cast_max, Nat.cast_one]
    rcases max_cases (1 : ℝ) (((m + k - 1) / k * k * 2 ^ k + (m + k - 1) / k * m : ℕ) : ℝ)
      with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; exact h1_le
    · rw [h]; exact hsum_le
  calc (r : ℝ) * Real.log m
      ≤ (r : ℝ) * (4 * (k : ℝ)) := mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg r)
    _ = 4 * ((r : ℝ) * (k : ℝ)) := by ring
    _ ≤ 4 * (16 * (m : ℝ) ^ 2) := by linarith
    _ = 64 * (m : ℝ) ^ 2 := by ring

private theorem exists_balancedBipartite_edgePolytope_ge_convexHull {n : ℕ}
    (A : Set (Fin n → ℝ)) (hA : A ⊆ booleanCube n) :
    let m := 2 ^ ((n + 1) / 2)
    ∃ G : SimpleGraph (Fin m ⊕ Fin m),
      IsBalancedBipartite G ∧ extensionComplexity (convexHull ℝ A) ≤
        extensionComplexity (edgePolytope G) := by
  classical
  intro m
  let k := (n + 1) / 2
  have hle : n ≤ 2 * k := by omega
  let A' : Set (Fin (2 * k) → ℝ) :=
    {x ∈ booleanCube (2 * k) |
      truncLinearMap n (2 * k) hle x ∈ A ∧ ∀ j : Fin (2 * k), n ≤ j.1 → x j = 0}
  have himA : truncLinearMap n (2 * k) hle '' A' = A := by
    ext y
    constructor
    · rintro ⟨x, ⟨_, hxA, _⟩, rfl⟩; exact hxA
    · intro hyA
      let x : Fin (2 * k) → ℝ := fun j => if hj : j.1 < n then y ⟨j.1, hj⟩ else 0
      refine ⟨x, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro j
        by_cases hj : j.1 < n
        · simpa [x, hj] using hA hyA ⟨j.1, hj⟩
        · simp [x, hj]
      · have hπx : truncLinearMap n (2 * k) hle x = y :=
          funext fun i => by simp [truncLinearMap, x, i.2]
        rwa [hπx]
      · intro j hj
        have : ¬ j.1 < n := by omega
        simp [x, this]
      · ext i; simp [truncLinearMap, x, i.2]
  let eB : (Fin k → Bool) ≃ Fin m := Fintype.equivFinOfCardEq (by simp [m, k])
  let G : SimpleGraph (Fin m ⊕ Fin m) :=
    { Adj := fun u v => match u, v with
        | .inl a, .inr b => boolToVec (joinBoolPair (eB.symm a) (eB.symm b)) ∈ A'
        | .inr b, .inl a => boolToVec (joinBoolPair (eB.symm a) (eB.symm b)) ∈ A'
        | _, _ => False
      symm := ⟨@fun u v h => by rcases u with a | b <;> rcases v with a' | b' <;> exact h⟩
      loopless := ⟨@fun u h => by rcases u with a | b <;> exact h⟩ }
  have hGbip : IsBalancedBipartite G := by
    rintro (a | b) (a' | b') h
    · exact False.elim h
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact False.elim h
  refine ⟨G, hGbip, ?_⟩
  let eSum : (Fin m ⊕ Fin m) ≃ ((Fin k → Bool) ⊕ (Fin k → Bool)) :=
    Equiv.sumCongr eB.symm eB.symm
  let reidx : (Fin m ⊕ Fin m → ℝ) →ₗ[ℝ] ((Fin k → Bool) ⊕ (Fin k → Bool) → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ eSum.symm).toLinearMap
  let f : (Fin m ⊕ Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    (truncLinearMap n (2 * k) hle).comp ((halfSplitLinearMap k).comp reidx)
  have hf_img : f '' edgePolytope G = convexHull ℝ A := by
    change f.toAffineMap '' edgePolytope G = convexHull ℝ A
    rw [edgePolytope, AffineMap.image_convexHull f.toAffineMap]
    congr 1
    ext y
    simp only [Set.mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨u, v, huv, rfl⟩, rfl⟩
      rcases u with a | b <;> rcases v with a' | b'
      · exact False.elim huv
      · have hre : reidx (edgeCharVec (.inl a) (.inr b')) =
            edgeCharVec (.inl (eB.symm a)) (.inr (eB.symm b')) := by
          ext (c₁ | c₂) <;>
            simp [reidx, eSum, edgeCharVec, Pi.single_apply, Equiv.eq_symm_apply]
        have hfval : f.toAffineMap (edgeCharVec (.inl a) (.inr b')) =
            truncLinearMap n (2 * k) hle
              (boolToVec (joinBoolPair (eB.symm a) (eB.symm b'))) := by
          simp only [LinearMap.coe_toAffineMap, f, LinearMap.comp_apply, hre,
            halfSplitLinearMap_edgeCharVec]
        rw [hfval]
        exact huv.2.1
      · have hre : reidx (edgeCharVec (.inr b) (.inl a')) =
            edgeCharVec (.inl (eB.symm a')) (.inr (eB.symm b)) := by
          ext (c₁ | c₂) <;>
            simp [reidx, eSum, edgeCharVec, Pi.single_apply, Equiv.eq_symm_apply, add_comm]
        have hfval : f.toAffineMap (edgeCharVec (.inr b) (.inl a')) =
            truncLinearMap n (2 * k) hle
              (boolToVec (joinBoolPair (eB.symm a') (eB.symm b))) := by
          simp only [LinearMap.coe_toAffineMap, f, LinearMap.comp_apply, hre,
            halfSplitLinearMap_edgeCharVec]
        rw [hfval]
        exact huv.2.1
      · exact False.elim huv
    · intro hyA
      rw [← himA] at hyA
      obtain ⟨x, hxA', rfl⟩ := hyA
      have hxB : x ∈ booleanCube (2 * k) := hxA'.1
      rw [← range_boolToVec] at hxB
      obtain ⟨σ, rfl⟩ := hxB
      let a := eB (splitBoolPair σ).1
      let b := eB (splitBoolPair σ).2
      have hjoin : joinBoolPair (eB.symm a) (eB.symm b) = σ := by
        simp only [a, b, Equiv.symm_apply_apply]
        ext i
        simp only [joinBoolPair, splitBoolPair]
        split_ifs with h
        · rfl
        · congr 1; apply Fin.ext; dsimp; omega
      have hadj : G.Adj (.inl a) (.inr b) := by
        change boolToVec (joinBoolPair (eB.symm a) (eB.symm b)) ∈ A'
        rwa [hjoin]
      refine ⟨edgeCharVec (.inl a) (.inr b), ⟨.inl a, .inr b, hadj, rfl⟩, ?_⟩
      have hre : reidx (edgeCharVec (.inl a) (.inr b)) =
          edgeCharVec (.inl (eB.symm a)) (.inr (eB.symm b)) := by
        ext (c₁ | c₂) <;>
          simp [reidx, eSum, edgeCharVec, Pi.single_apply, Equiv.eq_symm_apply]
      simp only [LinearMap.coe_toAffineMap, f, LinearMap.comp_apply, hre,
        halfSplitLinearMap_edgeCharVec, hjoin]
  rw [← hf_img]
  exact extensionComplexity_image_linearMap_le (edgePolytope G) f

/-- Every `0/1`-polytope `conv(A)` (`A ⊆ {0, 1}^n`, `n ≥ 1`) has extension complexity
`O(2^n / n)`. -/
theorem extensionComplexity_convexHull_zeroOne_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (A : Set (Fin n → ℝ)), A ⊆ booleanCube n →
      ∃ r : ℕ, extensionComplexity (convexHull ℝ A) ≤ r ∧
        (r : ℝ) ≤ C * (2 : ℝ) ^ n / n := by
  obtain ⟨C₀, hC₀pos, hEdge⟩ := edgePolytope_extensionComplexity_le_sq_div_log
  refine ⟨8 * C₀ / Real.log 2, div_pos (by positivity) (Real.log_pos (by norm_num)),
    fun n hn A hA => ?_⟩
  let k := (n + 1) / 2
  have hk1 : 1 ≤ k := by omega
  let m := 2 ^ k
  have hm2 : 2 ≤ m := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
    simpa [m] using this
  obtain ⟨G, hGbip, hle⟩ := exists_balancedBipartite_edgePolytope_ge_convexHull A hA
  obtain ⟨r, hr_xc, hr_bd⟩ := hEdge m hm2 G hGbip
  refine ⟨r, hle.trans hr_xc, ?_⟩
  have hlogm : Real.log (m : ℝ) = (k : ℝ) * Real.log 2 := by
    simp only [m, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have h2k_le : (m : ℝ) ^ 2 ≤ 2 * (2 : ℝ) ^ n := by
    have hnat : 2 * k ≤ n + 1 := by omega
    have : m ^ 2 ≤ 2 ^ (n + 1) := by
      dsimp only [m]
      rw [← pow_mul, mul_comm]
      exact Nat.pow_le_pow_right (by norm_num) hnat
    have hR : ((m ^ 2 : ℕ) : ℝ) ≤ ((2 ^ (n + 1) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hR
    rw [pow_succ (2 : ℝ) n, mul_comm ((2 : ℝ) ^ n) 2] at hR
    exact hR
  have hk_ge : (n : ℝ) / 2 ≤ k := by
    have hnat : n ≤ 2 * k := by omega
    have hR : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hnat
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkpos : (0 : ℝ) < k := by positivity
  have hnpos : (0 : ℝ) < n := by positivity
  calc (r : ℝ)
      ≤ C₀ * (m : ℝ) ^ 2 / Real.log m := hr_bd
    _ = C₀ * (m : ℝ) ^ 2 / ((k : ℝ) * Real.log 2) := by rw [hlogm]
    _ ≤ C₀ * (2 * (2 : ℝ) ^ n) / (((n : ℝ) / 2) * Real.log 2) := by
        apply div_le_div₀ (by positivity)
        · exact mul_le_mul_of_nonneg_left h2k_le hC₀pos.le
        · positivity
        · exact mul_le_mul_of_nonneg_right hk_ge hlog2.le
    _ = 4 * C₀ / Real.log 2 * (2 : ℝ) ^ n / n := by field_simp; ring
    _ ≤ 8 * C₀ / Real.log 2 * (2 : ℝ) ^ n / n := by
        have hpos : 0 ≤ C₀ / Real.log 2 * (2 : ℝ) ^ n / n := by positivity
        have h1 : 4 * C₀ / Real.log 2 * (2 : ℝ) ^ n / n =
            4 * (C₀ / Real.log 2 * (2 : ℝ) ^ n / n) := by ring
        have h2 : 8 * C₀ / Real.log 2 * (2 : ℝ) ^ n / n =
            8 * (C₀ / Real.log 2 * (2 : ℝ) ^ n / n) := by ring
        linarith

/-- Conditional reduction from balanced bipartite edge-polytope upper bounds `O(m^c)` (`0 ≤ c ≤ 2`)
to `O(2^{c n / 2})` upper bounds for all `0/1`-polytopes in `ℝ^n`. -/
theorem extensionComplexity_convexHull_zeroOne_of_edgePolytope {c C₀ : ℝ}
    (hc0 : 0 ≤ c) (hc2 : c ≤ 2) (hC₀ : 0 < C₀)
    (hHyp : ∀ (m : ℕ), 1 ≤ m → ∀ (G : SimpleGraph (Fin m ⊕ Fin m)), IsBalancedBipartite G →
      ∃ r : ℕ, extensionComplexity (edgePolytope G) ≤ r ∧ (r : ℝ) ≤ C₀ * (m : ℝ) ^ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (A : Set (Fin n → ℝ)), A ⊆ booleanCube n →
      ∃ r : ℕ, extensionComplexity (convexHull ℝ A) ≤ r ∧
        (r : ℝ) ≤ C * (2 : ℝ) ^ (c * (n : ℝ) / 2) := by
  refine ⟨C₀ * 4, by positivity, fun n A hA => ?_⟩
  let k := (n + 1) / 2
  let m := 2 ^ k
  have hm1 : 1 ≤ m := Nat.one_le_two_pow
  obtain ⟨G, hGbip, hle⟩ := exists_balancedBipartite_edgePolytope_ge_convexHull A hA
  obtain ⟨r, hr_xc, hr_bd⟩ := hHyp m hm1 G hGbip
  refine ⟨r, hle.trans hr_xc, ?_⟩
  have hk_le : (k : ℝ) ≤ (n : ℝ) / 2 + 1 := by
    have : k * 2 ≤ n + 1 := Nat.div_mul_le_self (n + 1) 2
    have hR : (k : ℝ) * 2 ≤ (n : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hm_pow : (m : ℝ) ^ c ≤ 4 * (2 : ℝ) ^ (c * (n : ℝ) / 2) := by
    have hmc : (m : ℝ) ^ c = (2 : ℝ) ^ ((k : ℝ) * c) := by
      simp only [m, Nat.cast_pow, Nat.cast_ofNat]
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    rw [hmc]
    calc (2 : ℝ) ^ ((k : ℝ) * c)
        ≤ (2 : ℝ) ^ (c * (n : ℝ) / 2 + 2) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          nlinarith
      _ = (2 : ℝ) ^ (c * (n : ℝ) / 2) * (2 : ℝ) ^ (2 : ℝ) := Real.rpow_add zero_lt_two _ _
      _ = 4 * (2 : ℝ) ^ (c * (n : ℝ) / 2) := by norm_num; ring
  calc (r : ℝ)
      ≤ C₀ * (m : ℝ) ^ c := hr_bd
    _ ≤ C₀ * (4 * (2 : ℝ) ^ (c * (n : ℝ) / 2)) := mul_le_mul_of_nonneg_left hm_pow hC₀.le
    _ = C₀ * 4 * (2 : ℝ) ^ (c * (n : ℝ) / 2) := by ring

end CslibFrontier.ExtendedFormulation
