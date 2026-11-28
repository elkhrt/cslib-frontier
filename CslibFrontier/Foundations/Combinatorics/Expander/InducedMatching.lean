module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bipartite expanders with linear induced matchings across cuts

Probabilistic construction of bounded-degree bipartite vertex expanders and greedy extraction of
linear-size induced matchings crossing every balanced cut.

## Main definitions

* `CslibFrontier.Foundations.Combinatorics.Expander.BipartiteGraph`: finite bipartite graphs on
  `Fin n` and `Fin n` given by their Boolean left-to-right adjacency matrix.
* `CslibFrontier.Foundations.Combinatorics.Expander.BipartiteGraph.IsInducedMatching`: edge subsets
  forming an induced matching (no shared endpoints and no cross-edges between distinct edges).
* `CslibFrontier.Foundations.Combinatorics.Expander.BipartiteGraph.IsVertexExpander`: two-sided
  vertex expansion on `Fin n ⊕ Fin n`.

## Main results

* `CslibFrontier.Foundations.Combinatorics.Expander.exists_bipartite_probabilistic_expander`:
  probabilistic existence of bounded-degree bipartite expanders via random permutations.
* `CslibFrontier.Foundations.Combinatorics.Expander.exists_bipartite_vertex_expander`: existence of
  two-sided bounded-degree bipartite vertex expanders for all sizes.
* `CslibFrontier.Foundations.Combinatorics.Expander.exists_induced_matching_expander_family`:
  existence of a bounded-degree bipartite graph family containing a linear-size induced matching
  crossing every sufficiently small vertex cut.
-/

public section

namespace CslibFrontier.Foundations.Combinatorics.Expander

open Finset

/-! ### Bipartite graphs and induced matchings -/

/-- A bipartite graph with `n` left vertices and `n` right vertices, represented by its Boolean
left-to-right adjacency function `adj : Fin n → Fin n → Bool`. -/
structure BipartiteGraph (n : ℕ) where
  /-- Boolean adjacency from left part `Fin n` to right part `Fin n`. -/
  adj : Fin n → Fin n → Bool

namespace BipartiteGraph

variable {n : ℕ} (G : BipartiteGraph n)

/-- Right neighbors of a left subset `S ⊆ Fin n`. -/
def leftNeighbors (S : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun j => ∃ i ∈ S, G.adj i j = true

/-- Left neighbors of a right subset `T ⊆ Fin n`. -/
def rightNeighbors (T : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => ∃ j ∈ T, G.adj i j = true

/-- Degree of a left vertex `i`. -/
@[expose] def leftDeg (i : Fin n) : ℕ :=
  (univ.filter fun j => G.adj i j = true).card

/-- Degree of a right vertex `j`. -/
@[expose] def rightDeg (j : Fin n) : ℕ :=
  (univ.filter fun i => G.adj i j = true).card

/-- Maximum degree at most `r` on both sides of the bipartition. -/
@[expose] def MaxDegLe (r : ℕ) : Prop :=
  (∀ i, G.leftDeg i ≤ r) ∧ (∀ j, G.rightDeg j ≤ r)

/-- The set of edges of `G` as pairs `(u, v) : Fin n × Fin n`. -/
@[expose] def edges : Finset (Fin n × Fin n) :=
  univ.filter fun e => G.adj e.1 e.2 = true

/-- Membership in `G.edges`. -/
@[simp] theorem mem_edges {e : Fin n × Fin n} : e ∈ G.edges ↔ G.adj e.1 e.2 = true := by
  simp [edges]

/-- A bipartite graph on `n + n` vertices of maximum degree at most `r` has at most `r * n`
edges. -/
theorem card_edges_le_of_maxDeg {r : ℕ} (hdeg : G.MaxDegLe r) : G.edges.card ≤ r * n := by
  have hbij : G.edges = (univ : Finset (Fin n)).biUnion fun u =>
      (univ.filter fun v => G.adj u v = true).image fun v => (u, v) := by
    ext ⟨u, v⟩
    simp [edges]
  calc G.edges.card
      = ∑ u : Fin n, (univ.filter fun v => G.adj u v = true).card := by
        rw [hbij, card_biUnion]
        · refine sum_congr rfl fun u _ =>
            card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
        · intro u₁ _ u₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          obtain ⟨_, _, rfl⟩ := mem_image.mp hp₁
          obtain ⟨_, _, heq⟩ := mem_image.mp hp₂
          exact hne (Prod.mk.inj heq).1.symm
    _ ≤ ∑ _ : Fin n, r := sum_le_sum fun u _ => hdeg.1 u
    _ = n * r := by simp
    _ = r * n := Nat.mul_comm _ _

/-- Boolean adjacency on the two-sided vertex set `Fin n ⊕ Fin n`. -/
def sumAdj (u v : Fin n ⊕ Fin n) : Bool :=
  match u, v with
  | .inl i, .inr j => G.adj i j
  | .inr j, .inl i => G.adj i j
  | _, _ => false

/-- The underlying `SimpleGraph` on `Fin n ⊕ Fin n`. -/
def toSimpleGraph : SimpleGraph (Fin n ⊕ Fin n) where
  Adj u v := G.sumAdj u v = true
  symm := ⟨fun u v h => by cases u <;> cases v <;> simp only [sumAdj] at h ⊢ <;> exact h⟩
  loopless := ⟨fun u h => by cases u <;> simp [sumAdj] at h⟩

/-- External neighborhood `N(X) \ X` of a vertex subset `X ⊆ Fin n ⊕ Fin n`. -/
def extNeighbors (X : Finset (Fin n ⊕ Fin n)) : Finset (Fin n ⊕ Fin n) :=
  univ.filter fun v => v ∉ X ∧ ∃ u ∈ X, G.sumAdj u v = true

/-- A bipartite `(2n, r, c', α)` vertex expander: maximum degree at most `r`, and every vertex
subset `X ⊆ Fin n ⊕ Fin n` of size at most `α * n` has external neighborhood at least `c' * |X|`. -/
@[expose] def IsVertexExpander (r : ℕ) (c' α : ℝ) : Prop :=
  G.MaxDegLe r ∧
    ∀ X : Finset (Fin n ⊕ Fin n), (X.card : ℝ) ≤ α * n →
      c' * (X.card : ℝ) ≤ ((G.extNeighbors X).card : ℝ)

/-- A set `M` of pairs `(u, v) : Fin n × Fin n` is an *induced matching* in `G` if every pair is
an edge of `G`, the endpoints are pairwise distinct, and no edges of `G` connect endpoints of
different pairs in `M`. -/
@[expose] def IsInducedMatching (M : Finset (Fin n × Fin n)) : Prop :=
  (∀ e ∈ M, G.adj e.1 e.2 = true) ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 ∧ G.adj e₁.1 e₂.2 = false)

/-- An edge `(u, v)` crosses a cut `X ⊆ Fin n ⊕ Fin n` if exactly one of `.inl u` and `.inr v`
lies in `X`. -/
@[expose] def CrossesCut (X : Finset (Fin n ⊕ Fin n)) (e : Fin n × Fin n) : Prop :=
  (Sum.inl e.1 ∈ X ∧ Sum.inr e.2 ∉ X) ∨ (Sum.inl e.1 ∉ X ∧ Sum.inr e.2 ∈ X)

end BipartiteGraph

/-! ### Elementary combinatorial inequalities -/

private theorem pow_le_three_pow_mul_factorial (k : ℕ) :
    (k : ℝ) ^ k ≤ (3 : ℝ) ^ k * (Nat.factorial k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ m =>
      have hkpos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hratio : (((m + 1 : ℕ) + 1 : ℝ) / (m + 1 : ℕ)) ^ (m + 1) ≤ 3 := by
        have h1 : ((m + 1 : ℕ) + 1 : ℝ) / (m + 1 : ℕ) = 1 + 1 / ((m + 1 : ℕ) : ℝ) := by
          field_simp
        rw [h1]
        have h2 : (1 + 1 / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) ≤
            Real.exp (((m + 1 : ℕ) : ℝ) * (1 / ((m + 1 : ℕ) : ℝ))) := by
          have hexp : 1 + 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.exp (1 / ((m + 1 : ℕ) : ℝ)) := by
            linarith [Real.add_one_le_exp (1 / ((m + 1 : ℕ) : ℝ))]
          have hnn : (0 : ℝ) ≤ 1 + 1 / ((m + 1 : ℕ) : ℝ) := by positivity
          calc (1 + 1 / ((m + 1 : ℕ) : ℝ)) ^ (m + 1)
              ≤ (Real.exp (1 / ((m + 1 : ℕ) : ℝ))) ^ (m + 1) :=
                pow_le_pow_left₀ hnn hexp (m + 1)
            _ = Real.exp (((m + 1 : ℕ) : ℝ) * (1 / ((m + 1 : ℕ) : ℝ))) :=
                (Real.exp_nat_mul _ (m + 1)).symm
        have h3 : ((m + 1 : ℕ) : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) = 1 := by field_simp
        rw [h3] at h2
        linarith [Real.exp_one_lt_d9]
      have hpow : (((m + 1 : ℕ) + 1 : ℝ)) ^ (m + 1) ≤ 3 * ((m + 1 : ℕ) : ℝ) ^ (m + 1) := by
        have hdiv : (((m + 1 : ℕ) + 1 : ℝ)) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) ^ (m + 1) ≤ 3 := by
          rwa [← div_pow]
        have hkp : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ (m + 1) := by positivity
        exact (div_le_iff₀ hkp).mp hdiv
      have hfac : ((Nat.factorial (m + 1 + 1) : ℕ) : ℝ) =
          ((m + 1 : ℕ) + 1 : ℝ) * (Nat.factorial (m + 1) : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      calc ((m + 1 + 1 : ℕ) : ℝ) ^ (m + 1 + 1)
          = ((m + 1 : ℕ) + 1 : ℝ) * ((m + 1 : ℕ) + 1 : ℝ) ^ (m + 1) := by
              push_cast; rw [pow_succ']
        _ ≤ ((m + 1 : ℕ) + 1 : ℝ) * (3 * ((m + 1 : ℕ) : ℝ) ^ (m + 1)) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
        _ ≤ ((m + 1 : ℕ) + 1 : ℝ) * (3 * ((3 : ℝ) ^ (m + 1) * (Nat.factorial (m + 1) : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left ih (by norm_num)) (by positivity)
        _ = (3 : ℝ) ^ (m + 1 + 1) * (Nat.factorial (m + 1 + 1) : ℝ) := by
              rw [hfac, pow_succ]
              ring

private theorem choose_le_three_mul_div_pow (n k : ℕ) (hk : 0 < k) :
    (Nat.choose n k : ℝ) ≤ ((3 * n : ℝ) / k) ^ k := by
  have h1 : (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) ≤ (n : ℝ) ^ k := by
    have hnat : Nat.choose n k * Nat.factorial k ≤ n ^ k := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n k
    exact_mod_cast hnat
  have h2 := pow_le_three_pow_mul_factorial k
  have hkpos : (0 : ℝ) < (k : ℝ) ^ k := by positivity
  rw [div_pow, le_div_iff₀ hkpos, mul_pow]
  have h3 : (Nat.choose n k : ℝ) * (k : ℝ) ^ k ≤
      (Nat.choose n k : ℝ) * ((3 : ℝ) ^ k * (Nat.factorial k : ℝ)) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  calc (Nat.choose n k : ℝ) * (k : ℝ) ^ k
      ≤ (3 : ℝ) ^ k * ((Nat.choose n k : ℝ) * (Nat.factorial k : ℝ)) := by linarith
    _ ≤ (3 : ℝ) ^ k * (n : ℝ) ^ k := mul_le_mul_of_nonneg_left h1 (by positivity)

private theorem descFactorial_mul_pow_le {m n k : ℕ} (hmn : m ≤ n) :
    m.descFactorial k * n ^ k ≤ m ^ k * n.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have hstep : (m - k) * n ≤ m * (n - k) := by
      by_cases hkm : k ≤ m
      · have hkn : k ≤ n := hkm.trans hmn
        zify [hkm, hkn]
        nlinarith
      · have : m - k = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hkm)
        simp [this]
    calc (m - k) * m.descFactorial k * (n ^ k * n)
        = (m.descFactorial k * n ^ k) * ((m - k) * n) := by ring
      _ ≤ (m ^ k * n.descFactorial k) * (m * (n - k)) :=
          Nat.mul_le_mul ih hstep
      _ = m ^ k * m * ((n - k) * n.descFactorial k) := by ring

private theorem descFactorial_mul_factorial_sub {n s : ℕ} (hsn : s ≤ n) :
    n.descFactorial s * (n - s).factorial = n.factorial := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hs : s ≤ n := Nat.le_of_succ_le hsn
    have hsub : n - s = (n - (s + 1)) + 1 := by omega
    rw [Nat.descFactorial_succ]
    calc (n - s) * n.descFactorial s * (n - (s + 1)).factorial
        = n.descFactorial s * ((n - s) * (n - (s + 1)).factorial) := by ring
      _ = n.descFactorial s * (n - s).factorial := by
          rw [hsub, Nat.factorial_succ]
      _ = n.factorial := ih hs

/-! ### Counting permutations mapping a subset into a target set -/

private theorem card_perm_maps_into : ∀ {n : ℕ} (S T : Finset (Fin n)), S.card ≤ T.card →
    (univ.filter fun σ : Equiv.Perm (Fin n) => ∀ x ∈ S, σ x ∈ T).card =
      T.card.descFactorial S.card * (n - S.card).factorial := by
  classical
  intro n S T hST
  set s := S.card with hs_def
  clear_value s
  induction s generalizing n S T with
  | zero =>
    have hS : S = ∅ := card_eq_zero.mp hs_def.symm
    subst hS
    simp [Fintype.card_perm]
  | succ s ih =>
    obtain ⟨x, hxS⟩ := card_pos.mp (by omega : 0 < S.card)
    let S' := S.erase x
    have hS'card : S'.card = s := by
      rw [card_erase_of_mem hxS, ← hs_def]
      omega
    have hpart : (univ.filter fun σ : Equiv.Perm (Fin n) => ∀ u ∈ S, σ u ∈ T).card =
        ∑ y ∈ T, (univ.filter fun σ : Equiv.Perm (Fin n) =>
          σ x = y ∧ ∀ u ∈ S', σ u ∈ T.erase y).card := by
      have hbi : univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ u ∈ S, σ u ∈ T) =
          T.biUnion (fun y => univ.filter fun σ : Equiv.Perm (Fin n) =>
            σ x = y ∧ ∀ u ∈ S', σ u ∈ T.erase y) := by
        ext σ
        simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_erase]
        constructor
        · intro h
          refine ⟨σ x, h x hxS, rfl, fun u hu => ?_⟩
          have hu' := mem_erase.mp hu
          exact ⟨fun heq => hu'.1 (σ.injective heq), h u hu'.2⟩
        · rintro ⟨y, hyT, hxy, hrest⟩ u hu
          by_cases hux : u = x
          · subst hux; rwa [hxy]
          · exact (hrest u (mem_erase.mpr ⟨hux, hu⟩)).2
      rw [hbi, card_biUnion]
      intro y₁ _ y₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro σ h₁ h₂
      simp only [mem_filter] at h₁ h₂
      exact hne (h₁.2.1.symm.trans h₂.2.1)
    rw [hpart]
    have hterm : ∀ y ∈ T,
        (univ.filter fun σ : Equiv.Perm (Fin n) =>
          σ x = y ∧ ∀ u ∈ S', σ u ∈ T.erase y).card =
          (T.card - 1).descFactorial s * (n - (s + 1)).factorial := by
      intro y hyT
      have hcardX : Fintype.card {u : Fin n // u ≠ x} = n - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin]
        have : Fintype.card {u : Fin n // u = x} = 1 := Fintype.card_unique
        omega
      have hcardY : Fintype.card {v : Fin n // v ≠ y} = n - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin]
        have : Fintype.card {v : Fin n // v = y} = 1 := Fintype.card_unique
        omega
      let eX : {u : Fin n // u ≠ x} ≃ Fin (n - 1) := Fintype.equivFinOfCardEq hcardX
      let eY : {v : Fin n // v ≠ y} ≃ Fin (n - 1) := Fintype.equivFinOfCardEq hcardY
      let S1 : Finset (Fin (n - 1)) :=
        S'.attach.image fun u => eX ⟨u.1, (mem_erase.mp u.2).1⟩
      let T1 : Finset (Fin (n - 1)) :=
        (T.erase y).attach.image fun v => eY ⟨v.1, (mem_erase.mp v.2).1⟩
      have hS1card : S1.card = s := by
        rw [card_image_of_injective]
        · rw [card_attach, hS'card]
        · intro a b hab
          have hsub := eX.injective hab
          exact Subtype.ext (congrArg (fun p : {u : Fin n // u ≠ x} => p.1) hsub)
      have hT1card : T1.card = T.card - 1 := by
        rw [card_image_of_injective]
        · rw [card_attach, card_erase_of_mem hyT]
        · intro a b hab
          have hsub := eY.injective hab
          exact Subtype.ext (congrArg (fun p : {v : Fin n // v ≠ y} => p.1) hsub)
      have hbij :
          (univ.filter fun σ : Equiv.Perm (Fin n) =>
            σ x = y ∧ ∀ u ∈ S', σ u ∈ T.erase y).card =
          (univ.filter fun τ : Equiv.Perm (Fin (n - 1)) => ∀ u ∈ S1, τ u ∈ T1).card := by
        refine Finset.card_bij
          (fun σ hσ =>
            let hxy : σ x = y := (mem_filter.mp hσ).2.1
            let g : {u : Fin n // u ≠ x} ≃ {v : Fin n // v ≠ y} :=
              { toFun := fun u => ⟨σ u.1, fun heq => u.2 (σ.injective (heq.trans hxy.symm))⟩
                invFun := fun v => ⟨σ.symm v.1, fun heq => v.2 (by
                  calc v.1 = σ (σ.symm v.1) := (σ.apply_symm_apply v.1).symm
                    _ = σ x := congrArg σ heq
                    _ = y := hxy)⟩
                left_inv := fun u => Subtype.ext (σ.symm_apply_apply u.1)
                right_inv := fun v => Subtype.ext (σ.apply_symm_apply v.1) }
            (eX.symm.trans g).trans eY)
          ?_ ?_ ?_
        · intro σ hσ
          simp only [mem_filter, mem_univ, true_and] at hσ ⊢
          intro u hu
          obtain ⟨⟨u₀, hu₀⟩, -, rfl⟩ := mem_image.mp hu
          have hmem : σ u₀ ∈ T.erase y := hσ.2 u₀ hu₀
          simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.coe_fn_mk]
          exact mem_image.mpr ⟨⟨σ u₀, hmem⟩, mem_attach _ _, rfl⟩
        · intro σ₁ hσ₁ σ₂ hσ₂ heq
          have h1 := (mem_filter.mp hσ₁).2.1
          have h2 := (mem_filter.mp hσ₂).2.1
          refine Equiv.ext fun u => ?_
          by_cases hux : u = x
          · subst hux; exact h1.trans h2.symm
          · have hval := congrArg (fun f => eY.symm (f (eX ⟨u, hux⟩))) heq
            simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.coe_fn_mk] at hval
            exact congrArg (fun p : {v : Fin n // v ≠ y} => p.1) hval
        · intro τ hτ
          simp only [mem_filter, mem_univ, true_and] at hτ
          let g : {u : Fin n // u ≠ x} ≃ {v : Fin n // v ≠ y} := (eX.trans τ).trans eY.symm
          let σ : Equiv.Perm (Fin n) :=
            { toFun := fun u => if h : u = x then y else (g ⟨u, h⟩).1
              invFun := fun v => if h : v = y then x else (g.symm ⟨v, h⟩).1
              left_inv := fun u => by
                by_cases h : u = x
                · simp [h]
                · simp only [dite_eq_right h, dite_eq_right (g ⟨u, h⟩).2]
                  have heta : (⟨(g ⟨u, h⟩).1, (g ⟨u, h⟩).2⟩ : {v : Fin n // v ≠ y}) = g ⟨u, h⟩ :=
                    Subtype.eta _ _
                  rw [heta, Equiv.symm_apply_apply]
              right_inv := fun v => by
                by_cases h : v = y
                · simp [h]
                · simp only [dite_eq_right h, dite_eq_right (g.symm ⟨v, h⟩).2]
                  have heta : (⟨(g.symm ⟨v, h⟩).1, (g.symm ⟨v, h⟩).2⟩ : {u : Fin n // u ≠ x}) =
                      g.symm ⟨v, h⟩ := Subtype.eta _ _
                  rw [heta, Equiv.apply_symm_apply] }
          refine ⟨σ, ?_, ?_⟩
          · simp only [mem_filter, mem_univ, true_and]
            refine ⟨by simp [σ], fun u hu => ?_⟩
            have hux : u ≠ x := (mem_erase.mp hu).1
            have hu1 : eX ⟨u, hux⟩ ∈ S1 := mem_image.mpr ⟨⟨u, hu⟩, mem_attach _ _, rfl⟩
            have hτu : τ (eX ⟨u, hux⟩) ∈ T1 := hτ _ hu1
            obtain ⟨⟨v, hv⟩, -, hveq⟩ := mem_image.mp hτu
            have hσu : σ u = v := by
              simp only [σ, dite_eq_right hux, g, Equiv.trans_apply, Equiv.coe_fn_mk]
              rw [← hveq, Equiv.symm_apply_apply]
            rwa [hσu]
          · refine Equiv.ext fun i => ?_
            simp only [Equiv.trans_apply, Equiv.coe_fn_mk, σ, dite_eq_right (eX.symm i).2, g,
              Subtype.coe_eta, Equiv.apply_symm_apply]
      rw [hbij, ih S1 T1 (by omega) hS1card.symm, hT1card]
      have hsub : n - 1 - s = n - (s + 1) := by omega
      rw [hsub]
    rw [sum_congr rfl hterm, sum_const, smul_eq_mul, ← mul_assoc]
    have hdesc : T.card * (T.card - 1).descFactorial s = T.card.descFactorial (s + 1) := by
      cases hTc : T.card with
      | zero => omega
      | succ t =>
        simp only [Nat.add_sub_cancel]
        rw [Nat.succ_descFactorial_succ]
    rw [hdesc]

/-- The permutation-tuple bipartite graph induced by `π : Fin r → Equiv.Perm (Fin n)`. -/
private def permGraph {r n : ℕ} (π : Fin r → Equiv.Perm (Fin n)) : BipartiteGraph n where
  adj i j := decide (∃ k : Fin r, π k i = j)

private theorem permGraph_maxDegLe {r n : ℕ} (π : Fin r → Equiv.Perm (Fin n)) :
    (permGraph π).MaxDegLe r := by
  constructor
  · intro i
    have hsub : (univ.filter fun j => (permGraph π).adj i j = true) ⊆
        univ.image (fun k : Fin r => π k i) := by
      intro j hj
      obtain ⟨k, hk⟩ := decide_eq_true_eq.mp (mem_filter.mp hj).2
      exact mem_image.mpr ⟨k, mem_univ _, hk⟩
    exact (card_le_card hsub).trans (card_image_le.trans (by simp))
  · intro j
    have hsub : (univ.filter fun i => (permGraph π).adj i j = true) ⊆
        univ.image (fun k : Fin r => (π k).symm j) := by
      intro i hi
      obtain ⟨k, hk⟩ := decide_eq_true_eq.mp (mem_filter.mp hi).2
      exact mem_image.mpr ⟨k, mem_univ _, by rw [← hk, Equiv.symm_apply_apply]⟩
    exact (card_le_card hsub).trans (card_image_le.trans (by simp))

/-- Probabilistic existence of bounded-degree bipartite expanders: there exist `r ∈ ℕ`, `α > 0`,
and `c > 1` (specifically `r = 10`, `α = 1 / 10`, `c = 3 / 2`) such that for every `n : ℕ` there
is a bipartite graph `G` on `Fin n` and `Fin n` of maximum degree at most `r` where every nonempty
left subset `S` or right subset `T` of size at most `α * n` has strictly more than `c * |S|`
neighbors. -/
theorem exists_bipartite_probabilistic_expander :
    ∃ (r : ℕ) (α c : ℝ), 0 < α ∧ 1 < c ∧
      ∀ n : ℕ, ∃ G : BipartiteGraph n,
        G.MaxDegLe r ∧
        (∀ S : Finset (Fin n), S.Nonempty → (S.card : ℝ) ≤ α * n →
          c * (S.card : ℝ) < ((G.leftNeighbors S).card : ℝ)) ∧
        (∀ T : Finset (Fin n), T.Nonempty → (T.card : ℝ) ≤ α * n →
          c * (T.card : ℝ) < ((G.rightNeighbors T).card : ℝ)) := by
  classical
  refine ⟨10, 1 / 10, 3 / 2, by norm_num, by norm_num, fun n => ?_⟩
  by_cases hn : n < 10
  · refine ⟨permGraph (fun _ : Fin 10 => Equiv.refl (Fin n)), permGraph_maxDegLe _, ?_, ?_⟩
    · intro S hS hle
      have h1 : 1 ≤ S.card := card_pos.mpr hS
      have h1r : (1 : ℝ) ≤ S.card := by exact_mod_cast h1
      have hnr : (n : ℝ) < 10 := by exact_mod_cast hn
      linarith
    · intro T hT hle
      have h1 : 1 ≤ T.card := card_pos.mpr hT
      have h1r : (1 : ℝ) ≤ T.card := by exact_mod_cast h1
      have hnr : (n : ℝ) < 10 := by exact_mod_cast hn
      linarith
  push Not at hn
  let Ω := Fin 10 → Equiv.Perm (Fin n)
  let badLeft (s : ℕ) : Finset Ω :=
    univ.filter fun π => ∃ S : Finset (Fin n),
      S.card = s ∧ ((permGraph π).leftNeighbors S).card < 2 * s
  let badLeftAll : Finset Ω :=
    (Finset.Icc 1 (n / 10)).biUnion badLeft
  let badRightAll : Finset Ω :=
    (Finset.Icc 1 (n / 10)).biUnion fun s =>
      univ.filter fun π => ∃ T : Finset (Fin n),
        T.card = s ∧ ((permGraph π).rightNeighbors T).card < 2 * s
  have hbad_s : ∀ s ∈ Finset.Icc 1 (n / 10),
      ((badLeft s).card : ℝ) ≤ ((1 / 10 : ℝ) ^ s) * (Fintype.card Ω : ℝ) := by
    intro s hs
    obtain ⟨hs1, hsn⟩ := Finset.mem_Icc.mp hs
    have h2sn : 2 * s ≤ n := by omega
    have h10sn : 10 * s ≤ n := by omega
    have hcov : badLeft s ⊆
        (powersetCard s (univ : Finset (Fin n))).biUnion fun S =>
          (powersetCard (2 * s) (univ : Finset (Fin n))).biUnion fun T =>
            univ.filter fun π : Ω => ∀ k : Fin 10, ∀ x ∈ S, π k x ∈ T := by
      intro π hπ
      obtain ⟨S, hSc, hNlt⟩ := (mem_filter.mp hπ).2
      have hNle : ((permGraph π).leftNeighbors S).card ≤ 2 * s := Nat.le_of_lt hNlt
      obtain ⟨T, hNT, hTc⟩ := exists_superset_card_eq hNle (by simpa using h2sn)
      refine mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hSc⟩, ?_⟩
      refine mem_biUnion.mpr ⟨T, mem_powersetCard.mpr ⟨subset_univ _, hTc⟩, ?_⟩
      refine mem_filter.mpr ⟨mem_univ _, fun k x hxS => hNT ?_⟩
      exact mem_filter.mpr ⟨mem_univ _, ⟨x, hxS, decide_eq_true_eq.mpr ⟨k, rfl⟩⟩⟩
    have hfixed : ∀ S ∈ powersetCard s (univ : Finset (Fin n)),
        ∀ T ∈ powersetCard (2 * s) (univ : Finset (Fin n)),
        ((univ.filter fun π : Ω => ∀ k : Fin 10, ∀ x ∈ S, π k x ∈ T).card : ℝ) ≤
          ((2 * s : ℝ) / n) ^ (10 * s) * (Fintype.card Ω : ℝ) := by
      intro S hS T hT
      have hSc : S.card = s := (mem_powersetCard.mp hS).2
      have hTc : T.card = 2 * s := (mem_powersetCard.mp hT).2
      let good1 : Finset (Equiv.Perm (Fin n)) :=
        univ.filter fun σ : Equiv.Perm (Fin n) => ∀ x ∈ S, σ x ∈ T
      have hcard_pi : (univ.filter fun π : Ω => ∀ k : Fin 10, ∀ x ∈ S, π k x ∈ T).card =
          good1.card ^ 10 := by
        have heq : (univ.filter fun π : Ω => ∀ k : Fin 10, ∀ x ∈ S, π k x ∈ T) =
            Fintype.piFinset (fun _ : Fin 10 => good1) := by
          ext π
          rw [mem_filter, Fintype.mem_piFinset]
          simp only [mem_univ, true_and, mem_filter, good1]
        rw [heq, Fintype.card_piFinset_const]
      have h1nat : good1.card * n ^ s ≤ (2 * s) ^ s * n.factorial := by
        rw [card_perm_maps_into S T (by omega), hSc, hTc]
        have hdm := descFactorial_mul_pow_le (m := 2 * s) (n := n) (k := s) h2sn
        have hfac := descFactorial_mul_factorial_sub (n := n) (s := s) (by omega)
        calc (2 * s).descFactorial s * (n - s).factorial * n ^ s
            = ((2 * s).descFactorial s * n ^ s) * (n - s).factorial := by ring
          _ ≤ ((2 * s) ^ s * n.descFactorial s) * (n - s).factorial :=
              Nat.mul_le_mul_right _ hdm
          _ = (2 * s) ^ s * (n.descFactorial s * (n - s).factorial) := by ring
          _ = (2 * s) ^ s * n.factorial := by rw [hfac]
      have h10nat : good1.card ^ 10 * (n ^ s) ^ 10 ≤ ((2 * s) ^ s * n.factorial) ^ 10 := by
        rw [← mul_pow]
        exact Nat.pow_le_pow_left h1nat 10
      have hΩcard : Fintype.card Ω = n.factorial ^ 10 := by
        simp [Ω, Fintype.card_perm]
      rw [hcard_pi, hΩcard]
      have hnpos : (0 : ℝ) < (n : ℝ) ^ (10 * s) := by positivity
      rw [div_pow, mul_comm (((2 * s : ℝ) ^ (10 * s)) / (n : ℝ) ^ (10 * s)),
        ← mul_div_assoc, le_div_iff₀ hnpos]
      have h10real : (good1.card : ℝ) ^ 10 * (n : ℝ) ^ (10 * s) ≤
          (2 * s : ℝ) ^ (10 * s) * (n.factorial : ℝ) ^ 10 := by
        have htmp : ((good1.card ^ 10 * (n ^ s) ^ 10 : ℕ) : ℝ) ≤
            (((2 * s) ^ s * n.factorial) ^ 10 : ℕ) := by exact_mod_cast h10nat
        push_cast at htmp
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm s 10] at htmp
        exact htmp
      push_cast
      linarith
    have hcard_le : ((badLeft s).card : ℝ) ≤
        (Nat.choose n s : ℝ) * (Nat.choose n (2 * s) : ℝ) *
          (((2 * s : ℝ) / n) ^ (10 * s) * (Fintype.card Ω : ℝ)) := by
      have hnat_le : (badLeft s).card ≤
          ∑ S ∈ powersetCard s (univ : Finset (Fin n)),
            ∑ T ∈ powersetCard (2 * s) (univ : Finset (Fin n)),
              (univ.filter fun π : Ω => ∀ k : Fin 10, ∀ x ∈ S, π k x ∈ T).card := by
        refine (card_le_card hcov).trans (card_biUnion_le.trans ?_)
        exact sum_le_sum fun S _ => card_biUnion_le
      have hreal_le : ((badLeft s).card : ℝ) ≤
          ∑ S ∈ powersetCard s (univ : Finset (Fin n)),
            ∑ T ∈ powersetCard (2 * s) (univ : Finset (Fin n)),
              ((2 * s : ℝ) / n) ^ (10 * s) * (Fintype.card Ω : ℝ) := by
        refine (Nat.cast_le.mpr hnat_le).trans ?_
        push_cast
        exact sum_le_sum fun S hS => sum_le_sum fun T hT => hfixed S hS T hT
      simpa [sum_const, nsmul_eq_mul, card_powersetCard, mul_assoc] using hreal_le
    have hc1 := choose_le_three_mul_div_pow n s (by omega)
    have hc2 := choose_le_three_mul_div_pow n (2 * s) (by omega)
    push_cast at hc2
    have hratio : (s : ℝ) / n ≤ 1 / 10 := by
      have hnr : (0 : ℝ) < n := by positivity
      rw [div_le_div_iff₀ hnr (by norm_num)]
      have : (10 * s : ℝ) ≤ n := by exact_mod_cast h10sn
      linarith
    have hcoeff : ((3 * n : ℝ) / s) ^ s * ((3 * n : ℝ) / (2 * s)) ^ (2 * s) *
        ((2 * s : ℝ) / n) ^ (10 * s) ≤ (1 / 10 : ℝ) ^ s := by
      have hspos : (0 : ℝ) < s := by positivity
      have hnpos : (0 : ℝ) < n := by positivity
      have heq : ((3 * n : ℝ) / s) ^ s * ((3 * n : ℝ) / (2 * s)) ^ (2 * s) *
          ((2 * s : ℝ) / n) ^ (10 * s) =
          (27 * 256 * ((s : ℝ) / n) ^ 7) ^ s := by
        have h2s : ((3 * n : ℝ) / (2 * s)) ^ (2 * s) = (((3 * n : ℝ) / (2 * s)) ^ 2) ^ s := by
          rw [← pow_mul, mul_comm 2 s]
        have h10s : ((2 * s : ℝ) / n) ^ (10 * s) = (((2 * s : ℝ) / n) ^ 10) ^ s := by
          rw [← pow_mul, mul_comm 10 s]
        rw [h2s, h10s, ← mul_pow, ← mul_pow]
        congr 1
        field_simp
        ring
      rw [heq]
      refine pow_le_pow_left₀ (by positivity) ?_ s
      have h7 : ((s : ℝ) / n) ^ 7 ≤ (1 / 10 : ℝ) ^ 7 :=
        pow_le_pow_left₀ (by positivity) hratio 7
      linarith
    have hprod_nn : (0 : ℝ) ≤ ((2 * s : ℝ) / n) ^ (10 * s) * (Fintype.card Ω : ℝ) := by positivity
    calc ((badLeft s).card : ℝ)
        ≤ (Nat.choose n s : ℝ) * (Nat.choose n (2 * s) : ℝ) *
            (((2 * s : ℝ) / n) ^ (10 * s) * (Fintype.card Ω : ℝ)) := hcard_le
      _ ≤ (((3 * n : ℝ) / s) ^ s * ((3 * n : ℝ) / (2 * s)) ^ (2 * s)) *
            (((2 * s : ℝ) / n) ^ (10 * s) * (Fintype.card Ω : ℝ)) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hc1 hc2 (by positivity) (by positivity)) hprod_nn
      _ = (((3 * n : ℝ) / s) ^ s * ((3 * n : ℝ) / (2 * s)) ^ (2 * s) *
            ((2 * s : ℝ) / n) ^ (10 * s)) * (Fintype.card Ω : ℝ) := by ring
      _ ≤ (1 / 10 : ℝ) ^ s * (Fintype.card Ω : ℝ) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have hgeom : ∀ m : ℕ, ∑ s ∈ Finset.Icc 1 m, (1 / 10 : ℝ) ^ s ≤ 1 / 9 := by
    suffices hclosed : ∀ k : ℕ, ∑ s ∈ Finset.Icc 1 k, (1 / 10 : ℝ) ^ s =
        (1 - (1 / 10 : ℝ) ^ k) / 9 by
      intro m
      rw [hclosed m]
      have hnn : (0 : ℝ) ≤ (1 / 10 : ℝ) ^ m := by positivity
      linarith
    intro k
    induction k with
    | zero => norm_num
    | succ k ihk =>
      have hsp : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [mem_Icc, mem_insert]; omega
      rw [hsp, sum_insert (by simp), ihk, pow_succ]
      ring
  have hbadLeft_le : (badLeftAll.card : ℝ) ≤ (1 / 9 : ℝ) * (Fintype.card Ω : ℝ) := by
    have hnat : badLeftAll.card ≤ ∑ s ∈ Finset.Icc 1 (n / 10), (badLeft s).card :=
      card_biUnion_le
    calc (badLeftAll.card : ℝ)
        ≤ ∑ s ∈ Finset.Icc 1 (n / 10), ((badLeft s).card : ℝ) := by exact_mod_cast hnat
      _ ≤ ∑ s ∈ Finset.Icc 1 (n / 10), ((1 / 10 : ℝ) ^ s * (Fintype.card Ω : ℝ)) :=
          sum_le_sum hbad_s
      _ = (∑ s ∈ Finset.Icc 1 (n / 10), (1 / 10 : ℝ) ^ s) * (Fintype.card Ω : ℝ) := by
          rw [sum_mul]
      _ ≤ (1 / 9 : ℝ) * (Fintype.card Ω : ℝ) :=
          mul_le_mul_of_nonneg_right (hgeom (n / 10)) (by positivity)
  have hsym : badRightAll.card = badLeftAll.card := by
    refine Finset.card_bij (fun π _ => fun k => (π k).symm) ?_ ?_ ?_
    · intro π hπ
      obtain ⟨s, hs, hmem⟩ := mem_biUnion.mp hπ
      obtain ⟨T, hTc, hNlt⟩ := (mem_filter.mp hmem).2
      refine mem_biUnion.mpr ⟨s, hs, mem_filter.mpr ⟨mem_univ _, T, hTc, ?_⟩⟩
      have heq : (permGraph fun k => (π k).symm).leftNeighbors T =
          (permGraph π).rightNeighbors T := by
        refine Finset.ext fun i => ?_
        simp only [BipartiteGraph.leftNeighbors, BipartiteGraph.rightNeighbors, permGraph,
          mem_filter, mem_univ, true_and, decide_eq_true_eq]
        constructor
        · rintro ⟨j, hj, k, hk⟩
          exact ⟨j, hj, k, by rw [← hk, Equiv.apply_symm_apply]⟩
        · rintro ⟨j, hj, k, hk⟩
          exact ⟨j, hj, k, by rw [← hk, Equiv.symm_apply_apply]⟩
      rwa [heq]
    · intro π₁ _ π₂ _ heq
      funext k
      exact Equiv.symm_bijective.injective (congrFun heq k)
    · intro π hπ
      refine ⟨fun k => (π k).symm, ?_, by funext k; simp⟩
      obtain ⟨s, hs, hmem⟩ := mem_biUnion.mp hπ
      obtain ⟨S, hSc, hNlt⟩ := (mem_filter.mp hmem).2
      refine mem_biUnion.mpr ⟨s, hs, mem_filter.mpr ⟨mem_univ _, S, hSc, ?_⟩⟩
      have heq : (permGraph fun k => (π k).symm).rightNeighbors S =
          (permGraph π).leftNeighbors S := by
        refine Finset.ext fun j => ?_
        simp only [BipartiteGraph.leftNeighbors, BipartiteGraph.rightNeighbors, permGraph,
          mem_filter, mem_univ, true_and, decide_eq_true_eq]
        constructor
        · rintro ⟨i, hi, k, hk⟩
          exact ⟨i, hi, k, by rw [← hk, Equiv.apply_symm_apply]⟩
        · rintro ⟨i, hi, k, hk⟩
          exact ⟨i, hi, k, by rw [← hk, Equiv.symm_apply_apply]⟩
      rwa [heq]
  have hlt : (badLeftAll ∪ badRightAll).card < Fintype.card Ω := by
    have hΩpos : (0 : ℝ) < Fintype.card Ω := by
      have : Nonempty Ω := ⟨fun _ => Equiv.refl _⟩
      exact_mod_cast Fintype.card_pos
    have hreal : ((badLeftAll ∪ badRightAll).card : ℝ) < (Fintype.card Ω : ℝ) := by
      have hunion : ((badLeftAll ∪ badRightAll).card : ℝ) ≤
          (badLeftAll.card : ℝ) + (badRightAll.card : ℝ) := by
        exact_mod_cast card_union_le badLeftAll badRightAll
      rw [hsym] at hunion
      linarith
    exact_mod_cast hreal
  have hne : (univ \ (badLeftAll ∪ badRightAll)).Nonempty := by
    rw [← card_pos, card_sdiff, inter_univ]
    have hcard_u : (univ : Finset Ω).card = Fintype.card Ω := card_univ
    rw [hcard_u]
    omega
  obtain ⟨π, hπ⟩ := hne
  have hnotL : π ∉ badLeftAll := fun h => (mem_sdiff.mp hπ).2 (mem_union_left _ h)
  have hnotR : π ∉ badRightAll := fun h => (mem_sdiff.mp hπ).2 (mem_union_right _ h)
  refine ⟨permGraph π, permGraph_maxDegLe π, ?_, ?_⟩
  · intro S hS hle
    have hs1 : 1 ≤ S.card := card_pos.mpr hS
    have hsn : S.card ≤ n / 10 := by
      have h10 : 10 * S.card ≤ n := by
        have : (10 * S.card : ℝ) ≤ n := by linarith
        exact_mod_cast this
      omega
    have hge : 2 * S.card ≤ ((permGraph π).leftNeighbors S).card := by
      by_contra hlt'
      push Not at hlt'
      exact hnotL (mem_biUnion.mpr ⟨S.card, mem_Icc.mpr ⟨hs1, hsn⟩,
        mem_filter.mpr ⟨mem_univ _, S, rfl, hlt'⟩⟩)
    have hger : (2 : ℝ) * (S.card : ℝ) ≤ ((permGraph π).leftNeighbors S).card := by
      exact_mod_cast hge
    have hspos : (0 : ℝ) < S.card := by exact_mod_cast hs1
    linarith
  · intro T hT hle
    have ht1 : 1 ≤ T.card := card_pos.mpr hT
    have htn : T.card ≤ n / 10 := by
      have h10 : 10 * T.card ≤ n := by
        have : (10 * T.card : ℝ) ≤ n := by linarith
        exact_mod_cast this
      omega
    have hge : 2 * T.card ≤ ((permGraph π).rightNeighbors T).card := by
      by_contra hlt'
      push Not at hlt'
      exact hnotR (mem_biUnion.mpr ⟨T.card, mem_Icc.mpr ⟨ht1, htn⟩,
        mem_filter.mpr ⟨mem_univ _, T, rfl, hlt'⟩⟩)
    have hger : (2 : ℝ) * (T.card : ℝ) ≤ ((permGraph π).rightNeighbors T).card := by
      exact_mod_cast hge
    have htpos : (0 : ℝ) < T.card := by exact_mod_cast ht1
    linarith

/-- Existence of two-sided bounded-degree bipartite vertex expanders: there exist `r ∈ ℕ`,
`α > 0`, and
`c' > 0` such that for every `n : ℕ` there is a bipartite `(2n, r, c', α)` vertex expander on
`Fin n ⊕ Fin n`. -/
theorem exists_bipartite_vertex_expander :
    ∃ (r : ℕ) (α c' : ℝ), 0 < α ∧ 0 < c' ∧
      ∀ n : ℕ, ∃ G : BipartiteGraph n, G.IsVertexExpander r c' α := by
  classical
  obtain ⟨r, α, c, hα, hc, hG⟩ := exists_bipartite_probabilistic_expander
  refine ⟨r, α, (c - 1) / 2, hα, by linarith, fun n => ?_⟩
  obtain ⟨G, hdeg, hL, hR⟩ := hG n
  refine ⟨G, hdeg, fun X hX => ?_⟩
  by_cases hXempty : X = ∅
  · subst hXempty; simp
  let XA : Finset (Fin n) := univ.filter fun i => Sum.inl i ∈ X
  let XB : Finset (Fin n) := univ.filter fun j => Sum.inr j ∈ X
  have hXcard : X.card = XA.card + XB.card := by
    have hdisj : Disjoint (XA.image Sum.inl) (XB.image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      obtain ⟨_, -, rfl⟩ := mem_image.mp hv₁
      obtain ⟨_, -, heq⟩ := mem_image.mp hv₂
      cases heq
    have hunion : X = XA.image Sum.inl ∪ XB.image Sum.inr := by
      ext v
      cases v with
      | inl i => simp [XA]
      | inr j => simp [XB]
    rw [hunion, card_union_of_disjoint hdisj,
      card_image_of_injective _ Sum.inl_injective,
      card_image_of_injective _ Sum.inr_injective]
  have hXpos : 0 < X.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hXempty)
  by_cases hAB : XB.card ≤ XA.card
  · have hXAne : XA.Nonempty := card_pos.mp (by omega)
    have hXAle : (XA.card : ℝ) ≤ α * n := by
      have : (XA.card : ℝ) ≤ X.card := by exact_mod_cast (by omega : XA.card ≤ X.card)
      linarith
    have hexp := hL XA hXAne hXAle
    have hsub : ((G.leftNeighbors XA) \ XB).image Sum.inr ⊆ G.extNeighbors X := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
      obtain ⟨hjN, hjB⟩ := mem_sdiff.mp hj
      obtain ⟨i, hiA, hij⟩ := (mem_filter.mp hjN).2
      refine mem_filter.mpr ⟨mem_univ _, ?_, Sum.inl i, (mem_filter.mp hiA).2, hij⟩
      intro hmem
      exact hjB (mem_filter.mpr ⟨mem_univ _, hmem⟩)
    have hcard_ge : ((G.leftNeighbors XA).card : ℝ) - (XB.card : ℝ) ≤
        ((G.extNeighbors X).card : ℝ) := by
      have h1 : (G.leftNeighbors XA).card - XB.card ≤ ((G.leftNeighbors XA) \ XB).card :=
        le_card_sdiff XB (G.leftNeighbors XA)
      have h2 : ((G.leftNeighbors XA) \ XB).card ≤ (G.extNeighbors X).card := by
        simpa [card_image_of_injective _ Sum.inr_injective] using card_le_card hsub
      have hnat : (G.leftNeighbors XA).card ≤ (G.extNeighbors X).card + XB.card := by omega
      have hreal : ((G.leftNeighbors XA).card : ℝ) ≤
          ((G.extNeighbors X).card : ℝ) + (XB.card : ℝ) := by exact_mod_cast hnat
      linarith
    have hhalf1 : (X.card : ℝ) / 2 ≤ (XA.card : ℝ) := by
      have : X.card ≤ 2 * XA.card := by omega
      have : (X.card : ℝ) ≤ 2 * XA.card := by exact_mod_cast this
      linarith
    have hhalf2 : (XB.card : ℝ) ≤ (X.card : ℝ) / 2 := by
      have : 2 * XB.card ≤ X.card := by omega
      have : (2 : ℝ) * XB.card ≤ X.card := by exact_mod_cast this
      linarith
    nlinarith
  · push Not at hAB
    have hXBne : XB.Nonempty := card_pos.mp (by omega)
    have hXBle : (XB.card : ℝ) ≤ α * n := by
      have : (XB.card : ℝ) ≤ X.card := by exact_mod_cast (by omega : XB.card ≤ X.card)
      linarith
    have hexp := hR XB hXBne hXBle
    have hsub : ((G.rightNeighbors XB) \ XA).image Sum.inl ⊆ G.extNeighbors X := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
      obtain ⟨hiN, hiA⟩ := mem_sdiff.mp hi
      obtain ⟨j, hjB, hij⟩ := (mem_filter.mp hiN).2
      refine mem_filter.mpr ⟨mem_univ _, ?_, Sum.inr j, (mem_filter.mp hjB).2, hij⟩
      intro hmem
      exact hiA (mem_filter.mpr ⟨mem_univ _, hmem⟩)
    have hcard_ge : ((G.rightNeighbors XB).card : ℝ) - (XA.card : ℝ) ≤
        ((G.extNeighbors X).card : ℝ) := by
      have h1 : (G.rightNeighbors XB).card - XA.card ≤ ((G.rightNeighbors XB) \ XA).card :=
        le_card_sdiff XA (G.rightNeighbors XB)
      have h2 : ((G.rightNeighbors XB) \ XA).card ≤ (G.extNeighbors X).card := by
        simpa [card_image_of_injective _ Sum.inl_injective] using card_le_card hsub
      have hnat : (G.rightNeighbors XB).card ≤ (G.extNeighbors X).card + XA.card := by omega
      have hreal : ((G.rightNeighbors XB).card : ℝ) ≤
          ((G.extNeighbors X).card : ℝ) + (XA.card : ℝ) := by exact_mod_cast hnat
      linarith
    have hhalf1 : (X.card : ℝ) / 2 ≤ (XB.card : ℝ) := by
      have : X.card ≤ 2 * XB.card := by omega
      have : (X.card : ℝ) ≤ 2 * XB.card := by exact_mod_cast this
      linarith
    have hhalf2 : (XA.card : ℝ) ≤ (X.card : ℝ) / 2 := by
      have : 2 * XA.card ≤ X.card := by omega
      have : (2 : ℝ) * XA.card ≤ X.card := by exact_mod_cast this
      linarith
    nlinarith

/-! ### Greedy extraction of induced matchings across cuts -/

private theorem greedy_matching_of_edges {n r : ℕ} (G : BipartiteGraph n) (hdeg : G.MaxDegLe r)
    (E : Finset (Fin n × Fin n)) (hE : ∀ e ∈ E, G.adj e.1 e.2 = true) :
    ∃ M : Finset (Fin n × Fin n),
      M ⊆ E ∧
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
      E.card ≤ (2 * r + 1) * M.card := by
  classical
  induction hcard : E.card using Nat.strong_induction_on generalizing E with
  | _ k ih =>
    by_cases hEmpty : E = ∅
    · subst hEmpty; subst hcard
      exact ⟨∅, subset_rfl, by simp, by simp⟩
    obtain ⟨e, heE⟩ := nonempty_iff_ne_empty.mpr hEmpty
    let E' := E.filter fun f => f.1 ≠ e.1 ∧ f.2 ≠ e.2
    have hE'sub : E' ⊆ E := filter_subset _ _
    have hE'lt : E'.card < k := by
      rw [← hcard]
      exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hE'sub, fun heq => by
        have : e ∈ E' := heq ▸ heE
        exact (mem_filter.mp this).2.1 rfl⟩)
    obtain ⟨M', hM'sub, hM'match, hM'card⟩ := ih E'.card hE'lt E'
      (fun f hf => hE f (hE'sub hf)) rfl
    have henotM' : e ∉ M' := fun h => (mem_filter.mp (hM'sub h)).2.1 rfl
    have hdiff_le : (E \ E').card ≤ 2 * r := by
      let S1 := E.filter fun f => f.1 = e.1
      let S2 := E.filter fun f => f.2 = e.2
      have hsub : E \ E' ⊆ S1 ∪ S2 := by
        intro f hf
        obtain ⟨hfE, hfnot⟩ := mem_sdiff.mp hf
        simp only [E', mem_filter, hfE, true_and, not_and_or, not_ne_iff] at hfnot
        rcases hfnot with h1 | h2
        · exact mem_union_left _ (mem_filter.mpr ⟨hfE, h1⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hfE, h2⟩)
      have hS1 : S1.card ≤ r := by
        have h1 : S1.image Prod.snd ⊆ univ.filter fun j => G.adj e.1 j = true := by
          intro j hj
          obtain ⟨f, hf, rfl⟩ := mem_image.mp hj
          obtain ⟨hfE, hf1⟩ := mem_filter.mp hf
          exact mem_filter.mpr ⟨mem_univ _, hf1 ▸ hE f hfE⟩
        have hinj : Set.InjOn Prod.snd (S1 : Set (Fin n × Fin n)) := by
          intro f₁ hf₁ f₂ hf₂ heq
          exact Prod.ext ((mem_filter.mp hf₁).2.trans (mem_filter.mp hf₂).2.symm) heq
        rw [← card_image_of_injOn hinj]
        exact (card_le_card h1).trans (hdeg.1 e.1)
      have hS2 : S2.card ≤ r := by
        have h2 : S2.image Prod.fst ⊆ univ.filter fun i => G.adj i e.2 = true := by
          intro i hi
          obtain ⟨f, hf, rfl⟩ := mem_image.mp hi
          obtain ⟨hfE, hf2⟩ := mem_filter.mp hf
          exact mem_filter.mpr ⟨mem_univ _, hf2 ▸ hE f hfE⟩
        have hinj : Set.InjOn Prod.fst (S2 : Set (Fin n × Fin n)) := by
          intro f₁ hf₁ f₂ hf₂ heq
          exact Prod.ext heq ((mem_filter.mp hf₁).2.trans (mem_filter.mp hf₂).2.symm)
        rw [← card_image_of_injOn hinj]
        exact (card_le_card h2).trans (hdeg.2 e.2)
      exact (card_le_card hsub).trans ((card_union_le S1 S2).trans (by omega))
    refine ⟨insert e M', insert_subset heE (hM'sub.trans hE'sub), ?_, ?_⟩
    · intro e₁ he₁ e₂ he₂ hne
      rcases mem_insert.mp he₁ with h1 | h1 <;> rcases mem_insert.mp he₂ with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · subst h1
        exact (mem_filter.mp (hM'sub h2)).2.imp Ne.symm Ne.symm
      · subst h2
        exact (mem_filter.mp (hM'sub h1)).2
      · exact hM'match e₁ h1 e₂ h2 hne
    · rw [card_insert_of_notMem henotM', Nat.mul_succ]
      have hsplit : E.card = (E \ E').card + E'.card := by
        rw [card_sdiff_add_card_eq_card hE'sub]
      omega

private theorem greedy_induced_of_matching {n r : ℕ} (G : BipartiteGraph n) (hdeg : G.MaxDegLe r)
    (M₁ : Finset (Fin n × Fin n)) (hM₁adj : ∀ e ∈ M₁, G.adj e.1 e.2 = true)
    (hM₁match : ∀ e₁ ∈ M₁, ∀ e₂ ∈ M₁, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) :
    ∃ M : Finset (Fin n × Fin n),
      M ⊆ M₁ ∧ G.IsInducedMatching M ∧ M₁.card ≤ (2 * r + 1) * M.card := by
  classical
  induction hcard : M₁.card using Nat.strong_induction_on generalizing M₁ with
  | _ k ih =>
    by_cases hEmpty : M₁ = ∅
    · subst hEmpty; subst hcard
      exact ⟨∅, subset_rfl, ⟨by simp, by simp⟩, by simp⟩
    obtain ⟨e, heM₁⟩ := nonempty_iff_ne_empty.mpr hEmpty
    let M₂ := M₁.filter fun f => f ≠ e ∧ G.adj e.1 f.2 = false ∧ G.adj f.1 e.2 = false
    have hM₂sub : M₂ ⊆ M₁ := filter_subset _ _
    have hM₂lt : M₂.card < k := by
      rw [← hcard]
      exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hM₂sub, fun heq => by
        have : e ∈ M₂ := heq ▸ heM₁
        exact (mem_filter.mp this).2.1 rfl⟩)
    obtain ⟨M', hM'sub, hM'ind, hM'card⟩ := ih M₂.card hM₂lt M₂
      (fun f hf => hM₁adj f (hM₂sub hf))
      (fun e₁ h₁ e₂ h₂ => hM₁match e₁ (hM₂sub h₁) e₂ (hM₂sub h₂)) rfl
    have henotM' : e ∉ M' := fun h => (mem_filter.mp (hM'sub h)).2.1 rfl
    have hdiff_le : (M₁ \ M₂).card ≤ 2 * r + 1 := by
      let S1 := M₁.filter fun f => G.adj e.1 f.2 = true
      let S2 := M₁.filter fun f => G.adj f.1 e.2 = true
      have hsub : M₁ \ M₂ ⊆ insert e (S1 ∪ S2) := by
        intro f hf
        obtain ⟨hfM, hfnot⟩ := mem_sdiff.mp hf
        by_cases hfe : f = e
        · subst hfe; exact mem_insert_self _ _
        · apply mem_insert_of_mem
          simp only [M₂, mem_filter, hfM, true_and, not_and] at hfnot
          by_cases h1 : G.adj e.1 f.2 = true
          · exact mem_union_left _ (mem_filter.mpr ⟨hfM, h1⟩)
          · have h1f : G.adj e.1 f.2 = false := Bool.eq_false_iff.mpr h1
            have h2f : ¬(G.adj f.1 e.2 = false) := hfnot hfe h1f
            have h2t : G.adj f.1 e.2 = true := Bool.eq_true_of_not_eq_false h2f
            exact mem_union_right _ (mem_filter.mpr ⟨hfM, h2t⟩)
      have hS1 : S1.card ≤ r := by
        have h1 : S1.image Prod.snd ⊆ univ.filter fun j => G.adj e.1 j = true := by
          intro j hj
          obtain ⟨f, hf, rfl⟩ := mem_image.mp hj
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2⟩
        have hinj : Set.InjOn Prod.snd (S1 : Set (Fin n × Fin n)) := by
          intro f₁ hf₁ f₂ hf₂ heq
          by_contra hne
          exact (hM₁match f₁ (mem_filter.mp hf₁).1 f₂ (mem_filter.mp hf₂).1 hne).2 heq
        rw [← card_image_of_injOn hinj]
        exact (card_le_card h1).trans (hdeg.1 e.1)
      have hS2 : S2.card ≤ r := by
        have h2 : S2.image Prod.fst ⊆ univ.filter fun i => G.adj i e.2 = true := by
          intro i hi
          obtain ⟨f, hf, rfl⟩ := mem_image.mp hi
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2⟩
        have hinj : Set.InjOn Prod.fst (S2 : Set (Fin n × Fin n)) := by
          intro f₁ hf₁ f₂ hf₂ heq
          by_contra hne
          exact (hM₁match f₁ (mem_filter.mp hf₁).1 f₂ (mem_filter.mp hf₂).1 hne).1 heq
        rw [← card_image_of_injOn hinj]
        exact (card_le_card h2).trans (hdeg.2 e.2)
      exact (card_le_card hsub).trans
        ((card_insert_le _ _).trans
          (Nat.add_le_add_right ((card_union_le S1 S2).trans (by omega)) 1))
    refine ⟨insert e M', insert_subset heM₁ (hM'sub.trans hM₂sub), ⟨?_, ?_⟩, ?_⟩
    · intro f hf
      rcases mem_insert.mp hf with rfl | hf'
      · exact hM₁adj f heM₁
      · exact hM'ind.1 f hf'
    · intro e₁ he₁ e₂ he₂ hne
      rcases mem_insert.mp he₁ with h1 | h1 <;> rcases mem_insert.mp he₂ with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · subst h1
        have hm := hM₁match e₁ heM₁ e₂ (hM₂sub (hM'sub h2)) hne
        exact ⟨hm.1, hm.2, (mem_filter.mp (hM'sub h2)).2.2.1⟩
      · subst h2
        have hm := hM₁match e₁ (hM₂sub (hM'sub h1)) e₂ heM₁ hne
        exact ⟨hm.1, hm.2, (mem_filter.mp (hM'sub h1)).2.2.2⟩
      · exact hM'ind.2 e₁ h1 e₂ h2 hne
    · rw [card_insert_of_notMem henotM', Nat.mul_succ]
      have hsplit : M₁.card = (M₁ \ M₂).card + M₂.card := by
        rw [card_sdiff_add_card_eq_card hM₂sub]
      omega

/-- Existence of a bounded-degree bipartite expander family with linear induced matchings across
every cut: there exist constants `r : ℕ`, `α > 0`, and `ε > 0`
and a family of bipartite graphs `G n` on `Fin n` and `Fin n` of maximum degree at most `r` such
that for every cut `X ⊆ Fin n ⊕ Fin n` of size at most `α * n`, there is an induced matching `M`
of `G n` of size at least `ε * |X|` whose edges each have exactly one endpoint in `X`. -/
theorem exists_induced_matching_expander_family :
    ∃ (r : ℕ) (α ε : ℝ), 0 < α ∧ 0 < ε ∧
      ∃ G : (n : ℕ) → BipartiteGraph n,
        ∀ n : ℕ, (G n).MaxDegLe r ∧
          ∀ X : Finset (Fin n ⊕ Fin n), (X.card : ℝ) ≤ α * n →
            ∃ M : Finset (Fin n × Fin n),
              (G n).IsInducedMatching M ∧
              (∀ e ∈ M, BipartiteGraph.CrossesCut X e) ∧
              ε * (X.card : ℝ) ≤ (M.card : ℝ) := by
  classical
  obtain ⟨r, α, c', hα, hc', hExp⟩ := exists_bipartite_vertex_expander
  choose G hG using hExp
  let ε : ℝ := c' / ((2 * r + 1 : ℝ) * (2 * r + 1 : ℝ))
  have hε : 0 < ε := by positivity
  refine ⟨r, α, ε, hα, hε, G, fun n => ?_⟩
  obtain ⟨hdeg, hexp⟩ := hG n
  refine ⟨hdeg, fun X hX => ?_⟩
  let E : Finset (Fin n × Fin n) :=
    (G n).edges.filter fun e => BipartiteGraph.CrossesCut X e
  have hEadj : ∀ e ∈ E, (G n).adj e.1 e.2 = true :=
    fun e he => (mem_filter.mp (mem_filter.mp he).1).2
  have hEge : ((G n).extNeighbors X).card ≤ E.card := by
    have hmap : ∀ v ∈ (G n).extNeighbors X, ∃ e ∈ E,
        v = Sum.inl e.1 ∨ v = Sum.inr e.2 := by
      intro v hv
      obtain ⟨hvnot, u, huX, hadj⟩ := (mem_filter.mp hv).2
      cases u with
      | inl i =>
        cases v with
        | inl i' => simp [BipartiteGraph.sumAdj] at hadj
        | inr j =>
          refine ⟨(i, j), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hadj⟩,
            Or.inl ⟨huX, hvnot⟩⟩, Or.inr rfl⟩
      | inr j =>
        cases v with
        | inl i =>
          refine ⟨(i, j), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hadj⟩,
            Or.inr ⟨hvnot, huX⟩⟩, Or.inl rfl⟩
        | inr j' => simp [BipartiteGraph.sumAdj] at hadj
    choose f hf using hmap
    let mkDummy (v : Fin n ⊕ Fin n) : Fin n × Fin n :=
      match v with
      | .inl i => (i, i)
      | .inr j => (j, j)
    refine Finset.card_le_card_of_injOn
      (fun v => if h : v ∈ (G n).extNeighbors X then f v h else mkDummy v) ?_ ?_
    · intro v hv
      have hv' : v ∈ (G n).extNeighbors X := mem_coe.mp hv
      simp only [mem_coe, dite_eq_left hv']
      exact (hf v hv').1
    · intro v₁ hv₁ v₂ hv₂ heq
      simp only [mem_coe] at hv₁ hv₂
      simp only [dite_eq_left hv₁, dite_eq_left hv₂] at heq
      have h1 := hf v₁ hv₁
      have h2 := hf v₂ hv₂
      have hv₁not : v₁ ∉ X := (mem_filter.mp hv₁).2.1
      have hv₂not : v₂ ∉ X := (mem_filter.mp hv₂).2.1
      have hcross := (mem_filter.mp h1.1).2
      rw [heq] at h1 hcross
      rcases hcross with ⟨hinl, _⟩ | ⟨_, hinr⟩
      · have hv₁eq : v₁ = Sum.inr (f v₂ hv₂).2 := by
          rcases h1.2 with h | h
          · exact absurd (h ▸ hinl) hv₁not
          · exact h
        have hv₂eq : v₂ = Sum.inr (f v₂ hv₂).2 := by
          rcases h2.2 with h | h
          · exact absurd (h ▸ hinl) hv₂not
          · exact h
        exact hv₁eq.trans hv₂eq.symm
      · have hv₁eq : v₁ = Sum.inl (f v₂ hv₂).1 := by
          rcases h1.2 with h | h
          · exact h
          · exact absurd (h ▸ hinr) hv₁not
        have hv₂eq : v₂ = Sum.inl (f v₂ hv₂).1 := by
          rcases h2.2 with h | h
          · exact h
          · exact absurd (h ▸ hinr) hv₂not
        exact hv₁eq.trans hv₂eq.symm
  obtain ⟨M₁, hM₁sub, hM₁match, hM₁card⟩ := greedy_matching_of_edges (G n) hdeg E hEadj
  obtain ⟨M, hMsub, hMind, hMcard⟩ :=
    greedy_induced_of_matching (G n) hdeg M₁ (fun e he => hEadj e (hM₁sub he)) hM₁match
  refine ⟨M, hMind, fun e he => (mem_filter.mp (hM₁sub (hMsub he))).2, ?_⟩
  have h1 : c' * (X.card : ℝ) ≤ (E.card : ℝ) :=
    (hexp X hX).trans (by exact_mod_cast hEge)
  have h2 : (E.card : ℝ) ≤ (2 * r + 1 : ℝ) * (2 * r + 1 : ℝ) * (M.card : ℝ) := by
    have hnat : E.card ≤ (2 * r + 1) * (2 * r + 1) * M.card :=
      hM₁card.trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hMcard)
    exact_mod_cast hnat
  have hdenom : (0 : ℝ) < (2 * r + 1 : ℝ) * (2 * r + 1 : ℝ) := by positivity
  rw [show ε * (X.card : ℝ) = (c' * (X.card : ℝ)) / ((2 * r + 1 : ℝ) * (2 * r + 1 : ℝ)) by
    dsimp [ε]; ring]
  exact (div_le_iff₀ hdenom).mpr (by linarith)

end CslibFrontier.Foundations.Combinatorics.Expander
