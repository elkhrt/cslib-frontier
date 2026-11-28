module

public import CslibFrontier.Computability.Circuit.Arithmetic.VNP
import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Clique Polynomial, `VNP` Membership, and `P`-Partite Projections

This module defines the clique polynomial
`C_ℓ(x, z) = ∑_{V ⊆ [n], |V| = ℓ} (∏_{e ∈ K_V} z_e) (∏_{i ∈ V} x_i)`
(`cliquePoly`) and the clique family `cliqueFamily K` (`C_{n/2}(x, z)`), proves membership
`cliqueFamily K ∈ VNP K` over every commutative ring `K` via an explicit `O(n²)`
dynamic-programming cardinality indicator circuit, and proves the generic padded `P`-partite
clique projection lemma (`isProjection_cliquePoly_of_partite`) used in the `VNP`-hardness proof.

## Main definitions

* `cliqueNumVars`, `cliqueXVar`, `cliqueZVar`: canonical variable indexing for `n` vertex
  variables `x_i` and `n.choose 2` edge variables `z_{i,j}` (`i < j`).
* `cliqueEdges`: ordered edges `{(i, j) | i, j ∈ V, i < j}` of a vertex subset `V ⊆ Fin n`.
* `cliquePoly`: the `ℓ`-clique polynomial `C_ℓ(x, z)` on `cliqueNumVars n` variables.
* `cliqueFamily`: the `PolynomialFamily` `n ↦ C_{n/2}(x, z)`.

## Main results

* `cliqueFamily_mem_VNP`: `cliqueFamily K ∈ VNP K` over every commutative ring `K`.
* `isProjection_cliquePoly_of_partite`: any `P`-partite clique sum with part sizes `sz p ≥ 2` is a
  projection of `cliquePoly K N (N / 2)` for `N = 2 * ((∑ p, sz p) - P)`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open MvPolynomial Finset Cslib Cslib.Circuits Cslib.Circuits.Arithmetic

/-! ### Variable indexing and definition of the clique polynomial -/

section CliqueDefs

/-- Triangular index `j * (j - 1) / 2 + i` encoding ordered pairs `(i, j)` with `i < j`. -/
@[expose] def edgeIdx (i j : ℕ) : ℕ :=
  j * (j - 1) / 2 + i

theorem edgeIdx_lt_choose {i j n : ℕ} (hij : i < j) (hjn : j < n) :
    edgeIdx i j < n.choose 2 := by
  unfold edgeIdx
  have h1 : j * (j - 1) / 2 + j = (j + 1).choose 2 := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    have hmul : 2 ∣ j * (j - 1) := by
      rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · exact ⟨(2 * k + 1) * k, by rw [Nat.add_sub_cancel]; ring⟩
    have heq : j * (j - 1) + 2 * j = (j + 1) * j := by
      cases j with
      | zero => omega
      | succ j' => simp; ring
    omega
  have h2 : (j + 1).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 (by omega)
  omega

theorem edgeIdx_inj {i₁ j₁ i₂ j₂ : ℕ} (h1 : i₁ < j₁) (h2 : i₂ < j₂)
    (heq : edgeIdx i₁ j₁ = edgeIdx i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hj : j₁ = j₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ha : edgeIdx i₁ j₁ < j₂.choose 2 := edgeIdx_lt_choose h1 hlt
      have hb : j₂.choose 2 ≤ edgeIdx i₂ j₂ := by
        rw [Nat.choose_two_right]; unfold edgeIdx; omega
      omega
    · have ha : edgeIdx i₂ j₂ < j₁.choose 2 := edgeIdx_lt_choose h2 hgt
      have hb : j₁.choose 2 ≤ edgeIdx i₁ j₁ := by
        rw [Nat.choose_two_right]; unfold edgeIdx; omega
      omega
  subst hj
  unfold edgeIdx at heq
  exact ⟨by omega, rfl⟩

/-- Total variable count `n + n.choose 2` for `cliquePoly K n ℓ`: `n` vertex variables `x_i`
followed by `n.choose 2` edge variables `z_{i,j}` (`i < j`). -/
@[expose] def cliqueNumVars (n : ℕ) : ℕ :=
  n + n.choose 2

/-- Vertex variable `x_i` (`i : Fin n`) inside `Fin (cliqueNumVars n)`. -/
@[expose] def cliqueXVar (n : ℕ) (i : Fin n) : Fin (cliqueNumVars n) :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩

@[simp]
theorem cliqueXVar_val (n : ℕ) (i : Fin n) : (cliqueXVar n i).val = i.val := rfl

/-- Edge variable `z_{i,j}` (`i < j : Fin n`) inside `Fin (cliqueNumVars n)`. -/
@[expose] def cliqueZVar (n : ℕ) (i j : Fin n) (h : i < j) : Fin (cliqueNumVars n) :=
  ⟨n + edgeIdx i.val j.val, Nat.add_lt_add_left (edgeIdx_lt_choose h j.isLt) n⟩

@[simp]
theorem cliqueZVar_val (n : ℕ) (i j : Fin n) (h : i < j) :
    (cliqueZVar n i j h).val = n + edgeIdx i.val j.val := rfl

theorem cliqueXVar_inj {n : ℕ} : Function.Injective (cliqueXVar n) := fun _ _ h =>
  Fin.ext (by have hv := congrArg Fin.val h; simpa [cliqueXVar] using hv)

theorem cliqueZVar_ne_cliqueXVar {n : ℕ} (i j k : Fin n) (h : i < j) :
    cliqueZVar n i j h ≠ cliqueXVar n k := by
  intro heq
  have := congrArg Fin.val heq
  simp only [cliqueZVar, cliqueXVar] at this
  omega

theorem cliqueZVar_inj {n : ℕ} {i₁ j₁ i₂ j₂ : Fin n} (h1 : i₁ < j₁) (h2 : i₂ < j₂)
    (heq : cliqueZVar n i₁ j₁ h1 = cliqueZVar n i₂ j₂ h2) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hv := congrArg Fin.val heq
  simp only [cliqueZVar] at hv
  have hidx : edgeIdx i₁.val j₁.val = edgeIdx i₂.val j₂.val := by omega
  obtain ⟨hi, hj⟩ := edgeIdx_inj h1 h2 hidx
  exact ⟨Fin.ext hi, Fin.ext hj⟩

/-- Set of ordered edges `K_V = {(i, j) | i, j ∈ V, i < j}` of a vertex subset `V ⊆ Fin n`. -/
@[expose] def cliqueEdges {n : ℕ} (V : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (V ×ˢ V).filter fun e => e.1 < e.2

theorem mem_cliqueEdges {n : ℕ} {V : Finset (Fin n)} {e : Fin n × Fin n} :
    e ∈ cliqueEdges V ↔ e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 < e.2 := by
  simp [cliqueEdges, and_assoc]

/-- **Clique polynomial `C_ℓ(x, z)`** on `n` vertices:
`∑_{V ⊆ Fin n, |V| = ℓ} (∏_{(i,j) ∈ K_V} z_{i,j}) * (∏_{i ∈ V} x_i)`. -/
@[expose] noncomputable def cliquePoly (K : Type*) [CommSemiring K] (n ℓ : ℕ) :
    MvPolynomial (Fin (cliqueNumVars n)) K :=
  ∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ,
    (∏ e ∈ cliqueEdges V, if h : e.1 < e.2 then X (cliqueZVar n e.1 e.2 h) else 1) *
    (∏ i ∈ V, X (cliqueXVar n i))

theorem cliquePoly_eq_sum (K : Type*) [CommSemiring K] (n ℓ : ℕ) :
    cliquePoly K n ℓ =
      ∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ,
        (∏ e ∈ cliqueEdges V, if h : e.1 < e.2 then X (cliqueZVar n e.1 e.2 h) else 1) *
        (∏ i ∈ V, X (cliqueXVar n i)) :=
  rfl

/-- The clique polynomial family `n ↦ C_{n/2}(x, z)` over `K`. -/
@[expose] noncomputable def cliqueFamily (K : Type*) [CommSemiring K] : PolynomialFamily K where
  vars := cliqueNumVars
  poly n := cliquePoly K n (n / 2)

end CliqueDefs

/-! ### Part 1: `cliqueFamily K ∈ VNP K` over every commutative ring `K` -/

section CliqueMemVNP

/-- Dynamic-programming cardinality indicator polynomial `dpCount K n r k`: on a Boolean assignment
`e ∈ {0, 1}^n` to the last `n` variables, evaluates to `1` iff exactly `k` of the first `r`
Boolean variables equal `1`, and `0` otherwise. -/
private noncomputable def dpCount (K : Type*) [CommRing K] (n : ℕ) :
    ℕ → ℕ → MvPolynomial (Fin (cliqueNumVars n + n)) K
  | 0, k => if k = 0 then 1 else 0
  | r + 1, k =>
    if h : r < n then
      (1 + C (-1 : K) * X ⟨cliqueNumVars n + r, by omega⟩) * dpCount K n r k +
        if k = 0 then 0 else X ⟨cliqueNumVars n + r, by omega⟩ * dpCount K n r (k - 1)
    else 0

section CliqueDP

variable {K : Type*} [CommRing K]

private theorem totalDegree_dpCount_le (n : ℕ) :
    ∀ r k, (dpCount K n r k).totalDegree ≤ r := by
  intro r
  induction r with
  | zero =>
    intro k
    simp only [dpCount]
    split_ifs <;> simp
  | succ r ih =>
    intro k
    simp only [dpCount]
    by_cases h : r < n
    · simp only [h, ↓reduceDIte]
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        have h1 : (1 + C (-1 : K) * X (⟨cliqueNumVars n + r, by omega⟩ :
            Fin (cliqueNumVars n + n))).totalDegree ≤ 1 := by
          refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
          refine (totalDegree_mul _ _).trans ?_
          have hC : (C (-1 : K) : MvPolynomial (Fin (cliqueNumVars n + n)) K).totalDegree = 0 :=
            totalDegree_C _
          have hX := totalDegree_X_le (R := K) (⟨cliqueNumVars n + r, by omega⟩ :
            Fin (cliqueNumVars n + n))
          omega
        have h2 := ih k
        omega
      · by_cases hk : k = 0
        · simp [hk]
        · simp only [hk, ↓reduceIte]
          refine (totalDegree_mul _ _).trans ?_
          have h1 := totalDegree_X_le (R := K) (⟨cliqueNumVars n + r, by omega⟩ :
            Fin (cliqueNumVars n + n))
          have h2 := ih (k - 1)
          omega
    · simp [h]

private theorem projection_dpCount_boolean (n : ℕ) (e : Fin n → Bool) :
    ∀ r, r ≤ n → ∀ k,
      projection (booleanAssignment (K := K) e) (dpCount K n r k) =
        if (Finset.univ.filter fun i : Fin n => i.val < r ∧ e i = true).card = k then 1 else 0 := by
  intro r
  induction r with
  | zero =>
    intro _ k
    have hemp : (Finset.univ.filter fun i : Fin n => i.val < 0 ∧ e i = true) = ∅ := by
      ext i; simp
    rw [hemp, Finset.card_empty]
    by_cases hk : k = 0
    · simp [dpCount, hk]
    · simp [dpCount, hk, Ne.symm hk]
  | succ r ih =>
    intro hrn k
    have hlt : r < n := by omega
    have hX_proj : projection (booleanAssignment (K := K) e)
        (X (⟨cliqueNumVars n + r, by omega⟩ : Fin (cliqueNumVars n + n))) =
        C (bif e ⟨r, hlt⟩ then (1 : K) else 0) := by
      have hvar : (⟨cliqueNumVars n + r, by omega⟩ : Fin (cliqueNumVars n + n)) =
          Fin.natAdd (cliqueNumVars n) ⟨r, hlt⟩ := Fin.ext rfl
      rw [projection_X, hvar, booleanAssignment, Fin.append_right, Sum.elim_inr]
    have hcard_step :
        (Finset.univ.filter fun i : Fin n => i.val < r + 1 ∧ e i = true).card =
          (Finset.univ.filter fun i : Fin n => i.val < r ∧ e i = true).card +
            if e ⟨r, hlt⟩ = true then 1 else 0 := by
      let S := Finset.univ.filter fun i : Fin n => i.val < r ∧ e i = true
      by_cases hx : e ⟨r, hlt⟩ = true
      · rw [ite_eq_left hx]
        have hset : (Finset.univ.filter fun i : Fin n => i.val < r + 1 ∧ e i = true) =
            insert ⟨r, hlt⟩ S := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S]
          constructor
          · rintro ⟨hlt', hei⟩
            by_cases heq : i.val = r
            · exact Or.inl (Fin.ext heq)
            · exact Or.inr ⟨by omega, hei⟩
          · rintro (rfl | ⟨hlt', hei⟩)
            · exact ⟨by dsimp only; omega, hx⟩
            · exact ⟨by omega, hei⟩
        have hnot : (⟨r, hlt⟩ : Fin n) ∉ S := by simp [S]
        rw [hset, Finset.card_insert_of_notMem hnot]
      · rw [ite_eq_right hx, add_zero]
        congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hlt', hei⟩
          refine ⟨?_, hei⟩
          by_contra hge
          have heq : i = ⟨r, hlt⟩ := Fin.ext (by change i.val = r; omega)
          exact hx (heq ▸ hei)
        · rintro ⟨hlt', hei⟩; exact ⟨by omega, hei⟩
    rw [hcard_step]
    simp only [dpCount, hlt, ↓reduceDIte, map_add, map_mul, map_one, projection_C, hX_proj]
    cases he : e ⟨r, hlt⟩
    · simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte, add_zero, map_zero, mul_zero,
        one_mul, ih (by omega) k]
      by_cases hk : k = 0
      · simp [hk]
      · simp [hk, map_mul, hX_proj, he]
    · simp only [Bool.cond_true, ↓reduceIte, map_one, map_neg, mul_one, add_neg_cancel, zero_mul,
        zero_add]
      cases k with
      | zero => simp
      | succ k' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, map_mul, hX_proj, he,
          Bool.cond_true, map_one, one_mul, ih (by omega) k', Nat.add_right_cancel_iff]

end CliqueDP

/-- Inner witness polynomial in `cliqueNumVars n + n` variables whose Boolean sum over the last `n`
variables equals `cliquePoly K n (n / 2)`. -/
private noncomputable def cliqueWitness (K : Type*) [CommRing K] (n : ℕ) :
    MvPolynomial (Fin (cliqueNumVars n + n)) K :=
  dpCount K n n (n / 2) *
    (∏ i : Fin n,
      (1 + X ⟨cliqueNumVars n + i.val, by omega⟩ *
        (X (Fin.castAdd n (cliqueXVar n i)) + C (-1 : K)))) *
    (∏ p ∈ cliqueEdges (Finset.univ : Finset (Fin n)),
      if h : p.1 < p.2 then
        1 + (X ⟨cliqueNumVars n + p.1.val, by omega⟩ * X ⟨cliqueNumVars n + p.2.val, by omega⟩) *
          (X (Fin.castAdd n (cliqueZVar n p.1 p.2 h)) + C (-1 : K))
      else 1)

section CliqueWitnessProps

variable {K : Type*} [CommRing K]

private theorem booleanSum_cliqueWitness (n : ℕ) :
    booleanSum n (cliqueWitness K n) = cliquePoly K n (n / 2) := by
  classical
  rw [booleanSum, cliquePoly]
  let toSet : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := fun e => Finset.univ.filter fun i => e i = true
      invFun := fun V i => decide (i ∈ V)
      left_inv := fun e => by
        funext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases e i <;> rfl
      right_inv := fun V => by
        ext i; simp }
  rw [← Equiv.sum_comp toSet.symm]
  have hterm : ∀ V : Finset (Fin n),
      projection (booleanAssignment (K := K) (toSet.symm V)) (cliqueWitness K n) =
        if V.card = n / 2 then
          (∏ e ∈ cliqueEdges V, if h : e.1 < e.2 then X (cliqueZVar n e.1 e.2 h) else 1) *
          (∏ i ∈ V, X (cliqueXVar n i))
        else 0 := by
    intro V
    let e := toSet.symm V
    have hVe : (Finset.univ.filter fun i : Fin n => i.val < n ∧ e i = true) = V := by
      ext i; simp [e, toSet]
    simp only [cliqueWitness, map_mul, map_prod]
    rw [projection_dpCount_boolean n e n le_rfl (n / 2), hVe]
    have hVprod : (∏ i : Fin n,
        projection (booleanAssignment (K := K) e)
          (1 + X ⟨cliqueNumVars n + i.val, by omega⟩ *
            (X (Fin.castAdd n (cliqueXVar n i)) + C (-1 : K)))) =
        ∏ i ∈ V, X (cliqueXVar n i) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i ∈ V)]
      have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin n => i ∈ V),
          projection (booleanAssignment (K := K) e)
            (1 + X ⟨cliqueNumVars n + i.val, by omega⟩ *
              (X (Fin.castAdd n (cliqueXVar n i)) + C (-1 : K)))) =
          ∏ i ∈ V, X (cliqueXVar n i) := by
        refine Finset.prod_congr (by ext i; simp) fun i hiV => ?_
        have hvar : (⟨cliqueNumVars n + i.val, by omega⟩ : Fin (cliqueNumVars n + n)) =
            Fin.natAdd (cliqueNumVars n) i := Fin.ext rfl
        simp only [map_add, map_one, map_mul, projection_C, projection_X, hvar, booleanAssignment,
          Fin.append_left, Fin.append_right, Sum.elim_inl, Sum.elim_inr]
        have hei : e i = true := by simp [e, toSet, hiV]
        simp only [hei, Bool.cond_true, map_one, one_mul, map_neg]
        ring
      have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i ∈ V),
          projection (booleanAssignment (K := K) e)
            (1 + X ⟨cliqueNumVars n + i.val, by omega⟩ *
              (X (Fin.castAdd n (cliqueXVar n i)) + C (-1 : K)))) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have hiV : i ∉ V := (Finset.mem_filter.mp hi).2
        have hvar : (⟨cliqueNumVars n + i.val, by omega⟩ : Fin (cliqueNumVars n + n)) =
            Fin.natAdd (cliqueNumVars n) i := Fin.ext rfl
        simp only [map_add, map_one, map_mul, projection_C, projection_X, hvar, booleanAssignment,
          Fin.append_left, Fin.append_right, Sum.elim_inl, Sum.elim_inr]
        have hei : e i = false := by simp [e, toSet, hiV]
        simp only [hei, Bool.cond_false, map_zero, zero_mul, add_zero]
      rw [h1, h2, mul_one]
    have hEprod : (∏ p ∈ cliqueEdges (Finset.univ : Finset (Fin n)),
        projection (booleanAssignment (K := K) e)
          (if h : p.1 < p.2 then
            1 + (X ⟨cliqueNumVars n + p.1.val, by omega⟩ *
              X ⟨cliqueNumVars n + p.2.val, by omega⟩) *
              (X (Fin.castAdd n (cliqueZVar n p.1 p.2 h)) + C (-1 : K))
          else 1)) =
        ∏ p ∈ cliqueEdges V, if h : p.1 < p.2 then X (cliqueZVar n p.1 p.2 h) else 1 := by
      have hsub : cliqueEdges V ⊆ cliqueEdges (Finset.univ : Finset (Fin n)) := by
        intro p hp
        simp only [cliqueEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at hp ⊢
        exact hp.2
      rw [← Finset.prod_subset hsub]
      · refine Finset.prod_congr rfl fun p hp => ?_
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        have hp1 : p.1 ∈ V := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        have hp2 : p.2 ∈ V := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
        have hv1 : (⟨cliqueNumVars n + p.1.val, by omega⟩ : Fin (cliqueNumVars n + n)) =
            Fin.natAdd (cliqueNumVars n) p.1 := Fin.ext rfl
        have hv2 : (⟨cliqueNumVars n + p.2.val, by omega⟩ : Fin (cliqueNumVars n + n)) =
            Fin.natAdd (cliqueNumVars n) p.2 := Fin.ext rfl
        simp only [hlt, ↓reduceDIte, map_add, map_one, map_mul, projection_C, projection_X,
          hv1, hv2, booleanAssignment, Fin.append_left, Fin.append_right, Sum.elim_inl,
          Sum.elim_inr]
        have he1 : e p.1 = true := by simp [e, toSet, hp1]
        have he2 : e p.2 = true := by simp [e, toSet, hp2]
        simp only [he1, he2, Bool.cond_true, map_one, mul_one, one_mul, map_neg]
        ring
      · intro p hp hnot
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        have hnotboth : ¬ (p.1 ∈ V ∧ p.2 ∈ V) := by
          intro hboth
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hboth, hlt⟩)
        have hv1 : (⟨cliqueNumVars n + p.1.val, by omega⟩ : Fin (cliqueNumVars n + n)) =
            Fin.natAdd (cliqueNumVars n) p.1 := Fin.ext rfl
        have hv2 : (⟨cliqueNumVars n + p.2.val, by omega⟩ : Fin (cliqueNumVars n + n)) =
            Fin.natAdd (cliqueNumVars n) p.2 := Fin.ext rfl
        simp only [hlt, ↓reduceDIte, map_add, map_one, map_mul, projection_C, projection_X,
          hv1, hv2, booleanAssignment, Fin.append_left, Fin.append_right, Sum.elim_inl,
          Sum.elim_inr]
        by_cases h1 : p.1 ∈ V
        · have h2 : p.2 ∉ V := fun h2 => hnotboth ⟨h1, h2⟩
          have he2 : e p.2 = false := by simp [e, toSet, h2]
          simp only [he2, Bool.cond_false, map_zero, mul_zero, zero_mul, add_zero]
        · have he1 : e p.1 = false := by simp [e, toSet, h1]
          simp only [he1, Bool.cond_false, map_zero, zero_mul, add_zero]
    rw [hVprod, hEprod]
    split_ifs with hcard
    · rw [one_mul, mul_comm]
    · rw [zero_mul, zero_mul]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext V
  simp [Finset.mem_powersetCard]

private theorem totalDegree_cliqueWitness_le (n : ℕ) :
    (cliqueWitness K n).totalDegree ≤ 3 * n ^ 2 + 3 * n := by
  rw [cliqueWitness]
  refine (totalDegree_mul _ _).trans ?_
  have h1 : (dpCount K n n (n / 2) *
      ∏ i : Fin n,
        (1 + X (⟨cliqueNumVars n + i.val, by omega⟩ : Fin (cliqueNumVars n + n)) *
          (X (Fin.castAdd n (cliqueXVar n i)) + C (-1 : K)))).totalDegree ≤ 3 * n := by
    refine (totalDegree_mul _ _).trans ?_
    have hdp := totalDegree_dpCount_le (K := K) n n (n / 2)
    have hV : (∏ i : Fin n,
        (1 + X (⟨cliqueNumVars n + i.val, by omega⟩ : Fin (cliqueNumVars n + n)) *
          (X (Fin.castAdd n (cliqueXVar n i)) + C (-1 : K)))).totalDegree ≤ 2 * n := by
      refine (totalDegree_finsetProd _ _).trans ?_
      calc _ ≤ ∑ _i : Fin n, 2 := Finset.sum_le_sum fun i _ => ?_
        _ = 2 * n := by simp [mul_comm]
      refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have hx1 := totalDegree_X_le (R := K) (⟨cliqueNumVars n + i.val, by omega⟩ :
        Fin (cliqueNumVars n + n))
      have hx2 : (X (Fin.castAdd n (cliqueXVar n i)) + C (-1 : K) :
          MvPolynomial (Fin (cliqueNumVars n + n)) K).totalDegree ≤ 1 :=
        (totalDegree_add _ _).trans (max_le (totalDegree_X_le _) (by rw [totalDegree_C]; omega))
      omega
    omega
  have h2 : (∏ p ∈ cliqueEdges (Finset.univ : Finset (Fin n)),
      (if h : p.1 < p.2 then
        1 + (X (⟨cliqueNumVars n + p.1.val, by omega⟩ : Fin (cliqueNumVars n + n)) *
            X (⟨cliqueNumVars n + p.2.val, by omega⟩ : Fin (cliqueNumVars n + n))) *
          (X (Fin.castAdd n (cliqueZVar n p.1 p.2 h)) + C (-1 : K))
      else (1 : MvPolynomial (Fin (cliqueNumVars n + n)) K))).totalDegree ≤ 3 * n ^ 2 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    have hcard : (cliqueEdges (Finset.univ : Finset (Fin n))).card ≤ n ^ 2 := by
      calc (cliqueEdges (Finset.univ : Finset (Fin n))).card
          ≤ (Finset.univ ×ˢ (Finset.univ : Finset (Fin n))).card := Finset.card_filter_le _ _
        _ = n ^ 2 := by simp [sq]
    calc _ ≤ ∑ _p ∈ cliqueEdges (Finset.univ : Finset (Fin n)), 3 :=
          Finset.sum_le_sum fun p _ => ?_
      _ = (cliqueEdges (Finset.univ : Finset (Fin n))).card * 3 := by simp
      _ ≤ n ^ 2 * 3 := Nat.mul_le_mul_right 3 hcard
      _ = 3 * n ^ 2 := by ring
    split_ifs with h
    · refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have hx12 : (X (⟨cliqueNumVars n + p.1.val, by omega⟩ : Fin (cliqueNumVars n + n)) *
          X (⟨cliqueNumVars n + p.2.val, by omega⟩ : Fin (cliqueNumVars n + n)) :
          MvPolynomial (Fin (cliqueNumVars n + n)) K).totalDegree ≤ 2 :=
        (totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_X_le _) (totalDegree_X_le _))
      have hx3 : (X (Fin.castAdd n (cliqueZVar n p.1 p.2 h)) + C (-1 : K) :
          MvPolynomial (Fin (cliqueNumVars n + n)) K).totalDegree ≤ 1 :=
        (totalDegree_add _ _).trans (max_le (totalDegree_X_le _) (by rw [totalDegree_C]; omega))
      omega
    · simp
  omega

end CliqueWitnessProps

private noncomputable abbrev cwInterp (K : Type*) [CommRing K] (N : ℕ) :=
  arithInterpretationWith K (C : K → MvPolynomial (Fin N) K)

private theorem cw_synthesis_prod {K : Type*} [CommRing K] {N : ℕ}
    {s : Set ((Fin N → MvPolynomial (Fin N) K) → MvPolynomial (Fin N) K)}
    {ι : Type*} (indices : Finset ι)
    (factor : ι → (Fin N → MvPolynomial (Fin N) K) → MvPolynomial (Fin N) K)
    (cost : ι → ℕ) (hone : (fun _ => 1) ∈ s)
    (h : ∀ i ∈ indices, Synthesis (cwInterp K N) s {factor i} (cost i)) :
    Synthesis (cwInterp K N) s {fun x => ∏ i ∈ indices, factor i x}
      (∑ i ∈ indices, (cost i + 1)) := by
  have := Synthesis.finset_fold (· * ·) 1
    (fun f g => Synthesis.arith_mul (Set.mem_insert f {g}) (Set.mem_insert_of_mem f rfl))
    indices (Synthesis.of_mem hone) h
  simpa only [Finset.prod_eq_fold, Nat.add_zero] using this

private noncomputable def dpFn (K : Type*) [CommRing K] (n : ℕ) :
    ℕ → ℕ → (Fin (cliqueNumVars n + n) → MvPolynomial (Fin (cliqueNumVars n + n)) K) →
      MvPolynomial (Fin (cliqueNumVars n + n)) K
  | 0, k, _ => if k = 0 then 1 else 0
  | r + 1, k, x =>
    if h : r < n then
      (1 + C (-1 : K) * x ⟨cliqueNumVars n + r, by omega⟩) * dpFn K n r k x +
        if k = 0 then 0 else x ⟨cliqueNumVars n + r, by omega⟩ * dpFn K n r (k - 1) x
    else 0

section CliqueSynth

variable {K : Type*} [CommRing K]

private theorem dpFn_X (n : ℕ) : ∀ r k, dpFn K n r k X = dpCount K n r k := by
  intro r
  induction r with
  | zero => intro k; rfl
  | succ r ih =>
    intro k
    simp only [dpFn, dpCount]
    split_ifs <;> simp [ih]

private theorem synthesis_dpFn (n : ℕ) :
    let N := cliqueNumVars n + n
    let s₀ : Set ((Fin N → MvPolynomial (Fin N) K) → MvPolynomial (Fin N) K) :=
      inputs N ∪ (({fun _ => (0 : MvPolynomial (Fin N) K)} ∪ {fun _ => 1}) ∪ {fun _ => C (-1 : K)})
    ∀ r ≤ n, Synthesis (cwInterp K N) s₀
      (Set.range fun k : Fin (n + 1) => dpFn K n r k.val) (5 * (n + 1) * r) := by
  intro N s₀ r
  induction r with
  | zero =>
    intro _
    rw [Nat.mul_zero]
    refine Synthesis.of_subset ?_
    rintro _ ⟨k, rfl⟩
    dsimp only
    by_cases hk : k.val = 0
    · have : dpFn K n 0 k.val = fun _ => 1 := funext fun _ => by simp [dpFn, hk]
      rw [this]
      exact Or.inr (Or.inl (Or.inr rfl))
    · have : dpFn K n 0 k.val = fun _ => 0 := funext fun _ => by simp [dpFn, hk]
      rw [this]
      exact Or.inr (Or.inl (Or.inl rfl))
  | succ r ih =>
    intro hrn
    have hr : r < n := by omega
    have hstep : Synthesis (cwInterp K N)
        (s₀ ∪ Set.range fun k : Fin (n + 1) => dpFn K n r k.val)
        (Set.range fun k : Fin (n + 1) => dpFn K n (r + 1) k.val) (5 * (n + 1)) := by
      have hcard : ∑ _k : Fin (n + 1), 5 = 5 * (n + 1) := by simp [mul_comm]
      rw [← hcard]
      refine Synthesis.family _ (fun _ => 5) fun k => ?_
      let s1 := s₀ ∪ Set.range fun j : Fin (n + 1) => dpFn K n r j.val
      have h0 : (fun _ => (0 : MvPolynomial (Fin N) K)) ∈ s1 :=
        Or.inl (Or.inr (Or.inl (Or.inl rfl)))
      have h1 : (fun _ => (1 : MvPolynomial (Fin N) K)) ∈ s1 :=
        Or.inl (Or.inr (Or.inl (Or.inr rfl)))
      have hm1 : (fun _ => C (-1 : K)) ∈ s1 := Or.inl (Or.inr (Or.inr rfl))
      have hxe : (fun x : Fin N → MvPolynomial (Fin N) K =>
          x ⟨cliqueNumVars n + r, by omega⟩) ∈ s1 :=
        Or.inl (Or.inl ⟨⟨cliqueNumVars n + r, by omega⟩, rfl⟩)
      have hdpk : dpFn K n r k.val ∈ s1 := Or.inr ⟨k, rfl⟩
      have hneg : Synthesis (cwInterp K N) s1
          {fun x => C (-1 : K) * x ⟨cliqueNumVars n + r, by omega⟩} 1 :=
        Synthesis.arith_mul hm1 hxe
      have h1me : Synthesis (cwInterp K N) s1
          {fun x => 1 + C (-1 : K) * x ⟨cliqueNumVars n + r, by omega⟩} 2 :=
        hneg.trans (Synthesis.arith_add (Or.inl h1) (Or.inr rfl))
      have ht1 : Synthesis (cwInterp K N) s1
          {fun x => (1 + C (-1 : K) * x ⟨cliqueNumVars n + r, by omega⟩) * dpFn K n r k.val x} 3 :=
        h1me.trans (Synthesis.arith_mul (Or.inr rfl) (Or.inl hdpk))
      have ht2 : Synthesis (cwInterp K N) s1
          {fun x => if k.val = 0 then 0 else
            x ⟨cliqueNumVars n + r, by omega⟩ * dpFn K n r (k.val - 1) x} 1 := by
        by_cases hk0 : k.val = 0
        · have heq : (fun x : Fin N → MvPolynomial (Fin N) K =>
              if k.val = 0 then (0 : MvPolynomial (Fin N) K)
              else x ⟨cliqueNumVars n + r, by omega⟩ * dpFn K n r (k.val - 1) x) =
              fun _ => 0 := funext fun _ => by simp [hk0]
          rw [heq]
          exact (Synthesis.of_mem h0).mono Set.Subset.rfl Set.Subset.rfl (by omega)
        · have hdpkm : dpFn K n r (k.val - 1) ∈ s1 :=
            Or.inr ⟨⟨k.val - 1, by omega⟩, rfl⟩
          have heq : (fun x : Fin N → MvPolynomial (Fin N) K =>
              if k.val = 0 then (0 : MvPolynomial (Fin N) K)
              else x ⟨cliqueNumVars n + r, by omega⟩ * dpFn K n r (k.val - 1) x) =
              fun x => x ⟨cliqueNumVars n + r, by omega⟩ * dpFn K n r (k.val - 1) x :=
            funext fun _ => by simp [hk0]
          rw [heq]
          exact Synthesis.arith_mul hxe hdpkm
      have hcomb := ht1.combine ht2
        (Synthesis.arith_add (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))
      have heq_goal : (fun x =>
          (1 + C (-1 : K) * x ⟨cliqueNumVars n + r, by omega⟩) * dpFn K n r k.val x +
            if k.val = 0 then 0
            else x ⟨cliqueNumVars n + r, by omega⟩ * dpFn K n r (k.val - 1) x) =
          dpFn K n (r + 1) k.val := by
        funext x; simp [dpFn, hr]
      rw [heq_goal] at hcomb
      exact hcomb
    have htot := (ih (by omega)).trans hstep
    exact htot.mono Set.Subset.rfl Set.Subset.rfl (le_of_eq (by ring))

end CliqueSynth

/-- The clique polynomial family `cliqueFamily K` lies in `VNP K` over every commutative
ring `K`. -/
theorem cliqueFamily_mem_VNP (K : Type*) [CommRing K] : cliqueFamily K ∈ VNP K := by
  classical
  refine ⟨fun n => n, fun n => cliqueWitness K n, ?_, fun n => (booleanSum_cliqueWitness n).symm⟩
  let gFam : PolynomialFamily K :=
    { vars := fun n => cliqueNumVars n + n
      poly := fun n => cliqueWitness K n }
  have hvars_pb : PolynomiallyBounded gFam.vars := by
    refine ((PolynomiallyBounded.id.mul PolynomiallyBounded.id).add
      ((PolynomiallyBounded.const 2).mul PolynomiallyBounded.id)).mono_of_le fun n => ?_
    dsimp only [gFam, cliqueNumVars]
    have hch : n.choose 2 ≤ n * n := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
    omega
  have hdeg_pb : PolynomiallyBounded (fun n => (gFam.poly n).totalDegree) :=
    (((PolynomiallyBounded.const 3).mul (PolynomiallyBounded.id.pow 2)).add
      ((PolynomiallyBounded.const 3).mul PolynomiallyBounded.id)).mono_of_le
        (totalDegree_cliqueWitness_le (K := K))
  let F : ∀ n, (Fin (cliqueNumVars n + n) → MvPolynomial (Fin (cliqueNumVars n + n)) K) →
      MvPolynomial (Fin (cliqueNumVars n + n)) K := fun n x =>
    dpFn K n n (n / 2) x *
      (∏ i : Fin n,
        (1 + x ⟨cliqueNumVars n + i.val, by omega⟩ *
          (x (Fin.castAdd n (cliqueXVar n i)) + C (-1 : K)))) *
      (∏ p ∈ cliqueEdges (Finset.univ : Finset (Fin n)),
        if h : p.1 < p.2 then
          1 + (x ⟨cliqueNumVars n + p.1.val, by omega⟩ * x ⟨cliqueNumVars n + p.2.val, by omega⟩) *
            (x (Fin.castAdd n (cliqueZVar n p.1 p.2 h)) + C (-1 : K))
        else 1)
  have hF_X : ∀ n, F n X = gFam.poly n := fun n => by
    simp only [F, gFam, cliqueWitness, dpFn_X]
  let cost : ℕ → ℕ := fun n => 3 + 5 * (n + 1) * n + 4 * n + 5 * n ^ 2 + 2
  have hcost_pb : PolynomiallyBounded cost := by
    dsimp only [cost]; fun_prop
  change gFam ∈ VP K
  refine VP.of_synthesis ⟨hvars_pb, hdeg_pb⟩ hcost_pb F hF_X fun n => ?_
  let N := cliqueNumVars n + n
  let constants : Set ((Fin N → MvPolynomial (Fin N) K) → MvPolynomial (Fin N) K) :=
    (({fun _ => (0 : MvPolynomial (Fin N) K)} ∪ {fun _ => 1}) ∪ {fun _ => C (-1 : K)})
  let s₀ := inputs N ∪ constants
  have hconst_syn : Synthesis (cwInterp K N) (inputs N) constants 3 := by
    have hc0 : Synthesis (cwInterp K N) (inputs N) {fun _ => (0 : MvPolynomial (Fin N) K)} 1 := by
      simpa only [map_zero] using Synthesis.arith_const (constant := C) (0 : K)
    have hc1 : Synthesis (cwInterp K N) (inputs N) {fun _ => (1 : MvPolynomial (Fin N) K)} 1 := by
      simpa only [map_one] using Synthesis.arith_const (constant := C) (1 : K)
    have hcm1 : Synthesis (cwInterp K N) (inputs N) {fun _ => C (-1 : K)} 1 :=
      Synthesis.arith_const (constant := C) (-1 : K)
    exact (hc0.union hc1).union hcm1
  have h1 : (fun _ => (1 : MvPolynomial (Fin N) K)) ∈ s₀ := Or.inr (Or.inl (Or.inr rfl))
  have hm1 : (fun _ => C (-1 : K)) ∈ s₀ := Or.inr (Or.inr rfl)
  have hx (i : Fin N) : (fun x : Fin N → MvPolynomial (Fin N) K => x i) ∈ s₀ := Or.inl ⟨i, rfl⟩
  have hdp_syn : Synthesis (cwInterp K N) s₀ {dpFn K n n (n / 2)} (5 * (n + 1) * n) :=
    (synthesis_dpFn n n le_rfl).mono Set.Subset.rfl
      (Set.singleton_subset_iff.mpr ⟨⟨n / 2, by omega⟩, rfl⟩) le_rfl
  have hV_syn : Synthesis (cwInterp K N) s₀
      {fun x => ∏ i : Fin n,
        (1 + x ⟨cliqueNumVars n + i.val, by omega⟩ *
          (x (Fin.castAdd n (cliqueXVar n i)) + C (-1 : K)))} (4 * n) := by
    have h := cw_synthesis_prod (K := K) (N := N) (s := s₀) Finset.univ
      (fun i x => 1 + x ⟨cliqueNumVars n + i.val, by omega⟩ *
        (x (Fin.castAdd n (cliqueXVar n i)) + C (-1 : K)))
      (fun _ => 3) h1 fun i _ =>
        ((Synthesis.arith_add (hx (Fin.castAdd n (cliqueXVar n i))) hm1).trans
          (Synthesis.arith_mul (Or.inl (hx ⟨cliqueNumVars n + i.val, by omega⟩))
            (Or.inr rfl))).trans
          (Synthesis.arith_add (Or.inl h1) (Or.inr rfl))
    exact h.mono Set.Subset.rfl Set.Subset.rfl (by simp [mul_comm])
  have hE_syn : Synthesis (cwInterp K N) s₀
      {fun x => ∏ p ∈ cliqueEdges (Finset.univ : Finset (Fin n)),
        if h : p.1 < p.2 then
          1 + (x ⟨cliqueNumVars n + p.1.val, by omega⟩ * x ⟨cliqueNumVars n + p.2.val, by omega⟩) *
            (x (Fin.castAdd n (cliqueZVar n p.1 p.2 h)) + C (-1 : K))
        else 1} (5 * n ^ 2) := by
    have hcard : (cliqueEdges (Finset.univ : Finset (Fin n))).card ≤ n ^ 2 := by
      calc (cliqueEdges (Finset.univ : Finset (Fin n))).card
          ≤ (Finset.univ ×ˢ (Finset.univ : Finset (Fin n))).card := Finset.card_filter_le _ _
        _ = n ^ 2 := by simp [sq]
    have h := cw_synthesis_prod (K := K) (N := N) (s := s₀)
      (cliqueEdges (Finset.univ : Finset (Fin n)))
      (fun p x => if h : p.1 < p.2 then
          1 + (x ⟨cliqueNumVars n + p.1.val, by omega⟩ * x ⟨cliqueNumVars n + p.2.val, by omega⟩) *
            (x (Fin.castAdd n (cliqueZVar n p.1 p.2 h)) + C (-1 : K))
        else 1)
      (fun _ => 4) h1 fun p hp => by
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        have heq : (fun x : Fin N → MvPolynomial (Fin N) K =>
            if h : p.1 < p.2 then
              1 + (x ⟨cliqueNumVars n + p.1.val, by omega⟩ *
                x ⟨cliqueNumVars n + p.2.val, by omega⟩) *
                (x (Fin.castAdd n (cliqueZVar n p.1 p.2 h)) + C (-1 : K))
            else 1) =
            fun x => 1 + (x ⟨cliqueNumVars n + p.1.val, by omega⟩ *
              x ⟨cliqueNumVars n + p.2.val, by omega⟩) *
              (x (Fin.castAdd n (cliqueZVar n p.1 p.2 hlt)) + C (-1 : K)) := by
          funext x; simp [hlt]
        rw [heq]
        have hee : Synthesis (cwInterp K N) s₀
            {fun x => x ⟨cliqueNumVars n + p.1.val, by omega⟩ *
              x ⟨cliqueNumVars n + p.2.val, by omega⟩} 1 :=
          Synthesis.arith_mul (hx ⟨cliqueNumVars n + p.1.val, by omega⟩)
            (hx ⟨cliqueNumVars n + p.2.val, by omega⟩)
        have hzm1 : Synthesis (cwInterp K N) s₀
            {fun x => x (Fin.castAdd n (cliqueZVar n p.1 p.2 hlt)) + C (-1 : K)} 1 :=
          Synthesis.arith_add (hx (Fin.castAdd n (cliqueZVar n p.1 p.2 hlt))) hm1
        have hmul : Synthesis (cwInterp K N) s₀
            {fun x => (x ⟨cliqueNumVars n + p.1.val, by omega⟩ *
              x ⟨cliqueNumVars n + p.2.val, by omega⟩) *
              (x (Fin.castAdd n (cliqueZVar n p.1 p.2 hlt)) + C (-1 : K))} 3 :=
          hee.combine hzm1
            (Synthesis.arith_mul (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))
        exact hmul.trans (Synthesis.arith_add (Or.inl h1) (Or.inr rfl))
    exact h.mono Set.Subset.rfl Set.Subset.rfl (by
      simp only [Finset.sum_const, smul_eq_mul]
      calc (cliqueEdges (Finset.univ : Finset (Fin n))).card * (4 + 1)
          ≤ n ^ 2 * 5 := Nat.mul_le_mul_right 5 hcard
        _ = 5 * n ^ 2 := by ring)
  have h12 := hdp_syn.combine hV_syn
    (Synthesis.arith_mul (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))
  have h123 := h12.combine hE_syn
    (Synthesis.arith_mul (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))
  exact (hconst_syn.trans h123).mono Set.Subset.rfl Set.Subset.rfl (by dsimp only [cost]; omega)

end CliqueMemVNP

/-! ### Part 2: Generic padded `P`-partite clique projection lemma -/

section PartitePadding

variable {K : Type*} [CommRing K]

/-- Cumulative offset `∑ q < p, sz q` for packing `P` disjoint blocks of sizes `sz p` into
`Fin (∑ p, sz p)`. -/
private def partOffset {P : ℕ} (sz : Fin P → ℕ) (p : Fin P) : ℕ :=
  ∑ q ∈ Finset.univ.filter (fun q : Fin P => q < p), sz q

private theorem partOffset_add_lt {P : ℕ} (sz : Fin P → ℕ) (p : Fin P) (u : Fin (sz p)) :
    partOffset sz p + u.val < ∑ q : Fin P, sz q := by
  have hle : partOffset sz p + sz p ≤ ∑ q : Fin P, sz q := by
    have hnot : p ∉ Finset.univ.filter (fun q : Fin P => q < p) := by simp
    have hsub : insert p (Finset.univ.filter (fun q : Fin P => q < p)) ⊆ Finset.univ :=
      Finset.subset_univ _
    have := Finset.sum_le_sum_of_subset (f := sz) hsub
    rw [Finset.sum_insert hnot] at this
    dsimp only [partOffset]
    omega
  omega

private theorem partOffset_mono_strict {P : ℕ} (sz : Fin P → ℕ) {p₁ p₂ : Fin P} (hlt : p₁ < p₂)
    (u₁ : Fin (sz p₁)) (u₂ : Fin (sz p₂)) :
    partOffset sz p₁ + u₁.val < partOffset sz p₂ + u₂.val := by
  have hsub : insert p₁ (Finset.univ.filter fun q : Fin P => q < p₁) ⊆
      Finset.univ.filter fun q : Fin P => q < p₂ := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    rcases hq with rfl | hq
    · exact hlt
    · exact lt_trans hq hlt
  have hnot : p₁ ∉ Finset.univ.filter (fun q : Fin P => q < p₁) := by simp
  have hsum := Finset.sum_le_sum_of_subset (f := sz) hsub
  rw [Finset.sum_insert hnot] at hsum
  dsimp only [partOffset] at hsum ⊢
  omega

private theorem sum_ge_two_mul_of_ge_two {P : ℕ} {sz : Fin P → ℕ} (hsz : ∀ p, 2 ≤ sz p) :
    2 * P ≤ ∑ p : Fin P, sz p := by
  calc 2 * P = ∑ _p : Fin P, 2 := by simp [mul_comm]
    _ ≤ ∑ p : Fin P, sz p := Finset.sum_le_sum fun p _ => hsz p

/-- **Generic `P`-partite clique projection**: given `P` parts where part `p` has `sz p ≥ 2`
vertices, vertex projections `xProj p u : Fin v ⊕ K`, and cross-part edge constants
`eWt p₁ u₁ p₂ u₂ : K` (for `p₁ < p₂`), the `P`-partite clique sum is a projection of
`cliquePoly K N (N / 2)` where `N = 2 * ((∑ p, sz p) - P)`. -/
theorem isProjection_cliquePoly_of_partite {v P : ℕ} (sz : Fin P → ℕ) (hsz : ∀ p, 2 ≤ sz p)
    (xProj : ∀ p : Fin P, Fin (sz p) → Fin v ⊕ K)
    (eWt : ∀ (p₁ : Fin P), Fin (sz p₁) → ∀ (p₂ : Fin P), Fin (sz p₂) → K) :
    let V := ∑ p : Fin P, sz p
    let N := 2 * (V - P)
    IsProjection
      (∑ ch : (p : Fin P) → Fin (sz p),
        (∏ p : Fin P, Sum.elim X (fun a => C a) (xProj p (ch p))) *
        (∏ e ∈ (Finset.univ ×ˢ Finset.univ).filter (fun e : Fin P × Fin P => e.1 < e.2),
          C (eWt e.1 (ch e.1) e.2 (ch e.2))))
      (cliquePoly K N (N / 2)) := by
  classical
  intro V N
  have hV_ge : 2 * P ≤ V := sum_ge_two_mul_of_ge_two hsz
  have hE_eq : V + (V - 2 * P) = N := by dsimp only [N]; omega
  have hN_half : N / 2 = P + (V - 2 * P) := by dsimp only [N]; omega
  let emb : (p : Fin P) × Fin (sz p) → Fin N := fun a =>
    ⟨partOffset sz a.1 + a.2.val, lt_of_lt_of_le (partOffset_add_lt sz a.1 a.2) (by omega)⟩
  have hemb_val (p : Fin P) (u : Fin (sz p)) : (emb ⟨p, u⟩).val = partOffset sz p + u.val := rfl
  have hemb_lt : ∀ (a b : (p : Fin P) × Fin (sz p)),
      a.1 < b.1 → emb a < emb b := fun ⟨p₁, u₁⟩ ⟨p₂, u₂⟩ hlt =>
    partOffset_mono_strict sz hlt u₁ u₂
  have hemb_inj : Function.Injective emb := by
    rintro ⟨p₁, u₁⟩ ⟨p₂, u₂⟩ h
    have hv := congrArg Fin.val h
    rw [hemb_val, hemb_val] at hv
    have hp : p₁ = p₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := partOffset_mono_strict sz hlt u₁ u₂; omega
      · have := partOffset_mono_strict sz hgt u₂ u₁; omega
    subst hp
    have hu : u₁.val = u₂.val := by omega
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hu))
  have hsurj_V : ∀ w : Fin N, w.val < V → ∃ a : (p : Fin P) × Fin (sz p), emb a = w := by
    intro w hw
    let cand := Finset.univ.filter fun p : Fin P => partOffset sz p ≤ w.val
    have hcand_ne : cand.Nonempty := by
      by_cases hP : P = 0
      · subst hP; simp [V] at hw
      · refine ⟨⟨0, Nat.pos_of_ne_zero hP⟩, ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [partOffset]
        have hemp : (Finset.univ.filter fun q : Fin P => q < ⟨0, Nat.pos_of_ne_zero hP⟩) = ∅ := by
          ext q; simp [Fin.lt_def]
        rw [hemp]; simp
    let p := cand.max' hcand_ne
    have hp_le : partOffset sz p ≤ w.val := (Finset.mem_filter.mp (Finset.max'_mem cand hcand_ne)).2
    have hw_lt_end : w.val < partOffset sz p + sz p := by
      by_contra hge
      push Not at hge
      by_cases hlast : p.val + 1 < P
      · let p' : Fin P := ⟨p.val + 1, hlast⟩
        have hpo_eq : partOffset sz p' = partOffset sz p + sz p := by
          dsimp only [partOffset]
          have hset : (Finset.univ.filter fun q : Fin P => q < p') =
              insert p (Finset.univ.filter fun q : Fin P => q < p) := by
            ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.lt_def, Fin.ext_iff, p']
            omega
          have hnot : p ∉ Finset.univ.filter (fun q : Fin P => q < p) := by simp
          rw [hset, Finset.sum_insert hnot]; ring
        have hp'_mem : p' ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hle' := Finset.le_max' cand p' hp'_mem
        have : p'.val ≤ p.val := hle'
        dsimp only [p'] at this; omega
      · have hfilt : insert p (Finset.univ.filter fun q : Fin P => q < p) = Finset.univ := by
          ext q; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true, Fin.lt_def, Fin.ext_iff]
          have := q.isLt; omega
        have hnot : p ∉ Finset.univ.filter (fun q : Fin P => q < p) := by simp
        have hVeq : V = sz p + partOffset sz p := by
          dsimp only [V, partOffset]
          conv_lhs => rw [← hfilt]
          rw [Finset.sum_insert hnot]
        omega
    exact ⟨⟨p, ⟨w.val - partOffset sz p, by omega⟩⟩,
      Fin.ext (by rw [hemb_val]; dsimp only; omega)⟩
  let locate (w : Fin N) : Option ((p : Fin P) × Fin (sz p)) :=
    if h : w.val < V then some (hsurj_V w h).choose else none
  have hlocate_emb : ∀ a : (p : Fin P) × Fin (sz p), locate (emb a) = some a := by
    intro a
    have hlt : (emb a).val < V := partOffset_add_lt sz a.1 a.2
    simp only [locate, hlt, ↓reduceDIte]
    exact congrArg some (hemb_inj (hsurj_V (emb a) hlt).choose_spec)
  have hlocate_pad : ∀ w : Fin N, V ≤ w.val → locate w = none := fun w hw => by
    have hnot : ¬ w.val < V := by omega
    simp [locate, hnot]
  let ρ : Fin (cliqueNumVars N) → Fin v ⊕ K := fun idx =>
    if hlt : idx.val < N then
      match locate ⟨idx.val, hlt⟩ with
      | some ⟨p, u⟩ => xProj p u
      | none => Sum.inr 1
    else
      if hex : ∃ (w₁ w₂ : Fin N) (h : w₁ < w₂), cliqueZVar N w₁ w₂ h = idx then
        let w₁ := hex.choose
        let w₂ := hex.choose_spec.choose
        match locate w₁, locate w₂ with
        | some ⟨p₁, u₁⟩, some ⟨p₂, u₂⟩ =>
          if p₁ = p₂ then Sum.inr 0 else Sum.inr (eWt p₁ u₁ p₂ u₂)
        | _, _ => Sum.inr 1
      else Sum.inr 1
  have hρ_x : ∀ w : Fin N, ρ (cliqueXVar N w) =
      match locate w with | some ⟨p, u⟩ => xProj p u | none => Sum.inr 1 := fun w => by
    simp only [ρ, cliqueXVar, w.isLt, ↓reduceDIte]
  have hρ_z : ∀ (w₁ w₂ : Fin N) (h : w₁ < w₂), ρ (cliqueZVar N w₁ w₂ h) =
      match locate w₁, locate w₂ with
      | some ⟨p₁, u₁⟩, some ⟨p₂, u₂⟩ =>
        if p₁ = p₂ then Sum.inr 0 else Sum.inr (eWt p₁ u₁ p₂ u₂)
      | _, _ => Sum.inr 1 := by
    intro w₁ w₂ h
    have hnotlt : ¬ (cliqueZVar N w₁ w₂ h).val < N := by simp [cliqueZVar]
    have hex : ∃ (a b : Fin N) (hab : a < b), cliqueZVar N a b hab = cliqueZVar N w₁ w₂ h :=
      ⟨w₁, w₂, h, rfl⟩
    simp only [ρ, hnotlt, ↓reduceDIte, hex]
    generalize_proofs h1
    have heq := cliqueZVar_inj h1.choose_spec.choose h h1.choose_spec.choose_spec
    exact congrArg₂ (fun o₁ o₂ => (match o₁, o₂ with
      | some ⟨p₁, u₁⟩, some ⟨p₂, u₂⟩ =>
        if p₁ = p₂ then (Sum.inr 0 : Fin v ⊕ K) else Sum.inr (eWt p₁ u₁ p₂ u₂)
      | _, _ => Sum.inr 1 : Fin v ⊕ K))
      (congrArg locate heq.1) (congrArg locate heq.2)
  refine ⟨ρ, ?_⟩
  rw [cliquePoly, map_sum]
  let padSet : Finset (Fin N) := Finset.univ.filter fun w : Fin N => V ≤ w.val
  let S_of (ch : (p : Fin P) → Fin (sz p)) : Finset (Fin N) :=
    (Finset.univ.image fun p : Fin P => emb ⟨p, ch p⟩) ∪ padSet
  have hpad_card : padSet.card = V - 2 * P := by
    have hbij : padSet.card = (Finset.range (V - 2 * P)).card := by
      refine Finset.card_bij (fun w _ => w.val - V) (fun w hw => by
        simp only [padSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact Finset.mem_range.mpr (by have := w.isLt; omega))
        (fun w₁ hw₁ w₂ hw₂ heq => by
          simp only [padSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
          exact Fin.ext (by omega))
        (fun k hk => by
          rw [Finset.mem_range] at hk
          refine ⟨⟨V + k, by omega⟩, ?_, by dsimp only; omega⟩
          simp only [padSet, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
    rw [hbij, Finset.card_range]
  have hS_disj (ch : (p : Fin P) → Fin (sz p)) :
      Disjoint (Finset.univ.image fun p : Fin P => emb ⟨p, ch p⟩) padSet := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hw1
    have hge := (Finset.mem_filter.mp hw2).2
    have hlt := partOffset_add_lt sz p (ch p)
    rw [hemb_val] at hge
    omega
  have hS_card (ch : (p : Fin P) → Fin (sz p)) : (S_of ch).card = N / 2 := by
    dsimp only [S_of]
    rw [Finset.card_union_of_disjoint (hS_disj ch), hpad_card, Finset.card_image_of_injective]
    · simp [hN_half]
    · intro p₁ p₂ h
      dsimp only at h
      exact congrArg Sigma.fst (hemb_inj h)
  have hS_inj : Function.Injective S_of := by
    intro ch₁ ch₂ heq
    funext p
    have hmem : emb ⟨p, ch₁ p⟩ ∈ S_of ch₂ := by
      rw [← heq]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩)
    rcases Finset.mem_union.mp hmem with himg | hpad
    · obtain ⟨p', _, hp'⟩ := Finset.mem_image.mp himg
      have hsig := hemb_inj hp'
      have hp_eq : p' = p := congrArg Sigma.fst hsig
      subst hp_eq
      exact eq_of_heq (Sigma.mk.inj_iff.mp hsig).2.symm
    · exfalso
      have hge := (Finset.mem_filter.mp hpad).2
      have hlt := partOffset_add_lt sz p (ch₁ p)
      rw [hemb_val] at hge
      omega
  have hzero_outside : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard (N / 2),
      S ∉ Finset.univ.image S_of →
      projection ρ
        ((∏ e ∈ cliqueEdges S, if h : e.1 < e.2 then X (cliqueZVar N e.1 e.2 h) else 1) *
          ∏ i ∈ S, X (cliqueXVar N i)) = 0 := by
    intro S hS hnot
    have hScard : S.card = P + (V - 2 * P) := by
      rw [(Finset.mem_powersetCard.mp hS).2, hN_half]
    let partSet (p : Fin P) : Finset (Fin N) :=
      Finset.univ.image fun u : Fin (sz p) => emb ⟨p, u⟩
    have hcover : ∀ w : Fin N, w ∈ padSet ∨ ∃ p : Fin P, w ∈ partSet p := by
      intro w
      by_cases hlt : w.val < V
      · right
        obtain ⟨⟨p, u⟩, hpu⟩ := hsurj_V w hlt
        exact ⟨p, Finset.mem_image.mpr ⟨u, Finset.mem_univ _, hpu⟩⟩
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hsum_parts : (S ∩ padSet).card + ∑ p : Fin P, (S ∩ partSet p).card = S.card := by
      have hdisj_pp : ∀ p₁ p₂ : Fin P, p₁ ≠ p₂ → Disjoint (S ∩ partSet p₁) (S ∩ partSet p₂) := by
        intro p₁ p₂ hne
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw1).2
        obtain ⟨u₂, _, heq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw2).2
        exact hne (congrArg Sigma.fst (hemb_inj heq)).symm
      have hdisj_pad : Disjoint (S ∩ padSet) (Finset.univ.biUnion fun p : Fin P => S ∩ partSet p)
        := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hw1).2).2
        obtain ⟨p, _, hwp⟩ := Finset.mem_biUnion.mp hw2
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hwp).2
        have hlt := partOffset_add_lt sz p u
        rw [hemb_val] at h1
        omega
      have hunion : (S ∩ padSet) ∪ (Finset.univ.biUnion fun p : Fin P => S ∩ partSet p) = S := by
        ext w
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ,
          true_and]
        constructor
        · rintro (⟨hw, _⟩ | ⟨_, hw, _⟩) <;> exact hw
        · intro hw
          rcases hcover w with hp | ⟨p, hp⟩
          · exact Or.inl ⟨hw, hp⟩
          · exact Or.inr ⟨p, hw, hp⟩
      have hbi : ∑ p : Fin P, (S ∩ partSet p).card =
          (Finset.univ.biUnion fun p : Fin P => S ∩ partSet p).card :=
        (Finset.card_biUnion fun a _ b _ h => hdisj_pp a b h).symm
      rw [hbi, ← Finset.card_union_of_disjoint hdisj_pad, hunion]
    have hbad : ∃ p : Fin P, 2 ≤ (S ∩ partSet p).card := by
      by_contra hall
      push Not at hall
      have hle1 : ∀ p : Fin P, (S ∩ partSet p).card ≤ 1 := fun p => by have := hall p; omega
      have hpad_le : (S ∩ padSet).card ≤ V - 2 * P := by
        rw [← hpad_card]; exact Finset.card_le_card Finset.inter_subset_right
      have hsum_le : ∑ p : Fin P, (S ∩ partSet p).card ≤ P := by
        calc ∑ p : Fin P, (S ∩ partSet p).card ≤ ∑ _p : Fin P, 1 :=
          Finset.sum_le_sum fun p _ => hle1 p
          _ = P := by simp
      have hpad_eq : (S ∩ padSet).card = V - 2 * P := by omega
      have hpart_eq : ∀ p : Fin P, (S ∩ partSet p).card = 1 := by
        intro p
        by_contra hne1
        have h0 : (S ∩ partSet p).card = 0 := by have := hle1 p; omega
        have hlt : ∑ q : Fin P, (S ∩ partSet q).card < P := by
          have := Finset.sum_lt_sum (fun q _ => hle1 q) ⟨p, Finset.mem_univ p, by omega⟩
          simpa using this
        omega
      have hex_u : ∀ p : Fin P, ∃ u : Fin (sz p), emb ⟨p, u⟩ ∈ S := by
        intro p
        have hne : (S ∩ partSet p).Nonempty := Finset.card_pos.mp (by rw [hpart_eq p]; omega)
        obtain ⟨w, hw⟩ := hne
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
        exact ⟨u, (Finset.mem_inter.mp hw).1⟩
      choose ch hch using hex_u
      have hpad_sub : padSet ⊆ S := by
        have hEq : S ∩ padSet = padSet :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        intro w hw; exact (Finset.mem_inter.mp (hEq ▸ hw)).1
      have hS_eq : S_of ch = S := by
        refine Finset.eq_of_subset_of_card_le ?_ (by rw [hS_card, hScard, hN_half])
        refine Finset.union_subset ?_ hpad_sub
        intro w hw
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hw
        exact hch p
      exact hnot (Finset.mem_image.mpr ⟨ch, Finset.mem_univ _, hS_eq⟩)
    obtain ⟨p, hp2⟩ := hbad
    obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (S ∩ partSet p).card)
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw₁).2
    obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw₂).2
    have hw₁S : emb ⟨p, u₁⟩ ∈ S := (Finset.mem_inter.mp hw₁).1
    have hw₂S : emb ⟨p, u₂⟩ ∈ S := (Finset.mem_inter.mp hw₂).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [map_mul, map_prod]
      have hmemE : (emb ⟨p, u₁⟩, emb ⟨p, u₂⟩) ∈ cliqueEdges S :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw₁S, hw₂S⟩, hlt⟩
      have hzero : ∏ e ∈ cliqueEdges S,
          projection ρ (if h : e.1 < e.2 then X (cliqueZVar N e.1 e.2 h) else 1) = 0 := by
        refine Finset.prod_eq_zero hmemE ?_
        simp only [hlt, ↓reduceDIte, projection_X, hρ_z, hlocate_emb, ↓reduceIte, Sum.elim_inr,
          map_zero]
      rw [hzero, zero_mul]
    · rw [map_mul, map_prod]
      have hmemE : (emb ⟨p, u₂⟩, emb ⟨p, u₁⟩) ∈ cliqueEdges S :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw₂S, hw₁S⟩, hgt⟩
      have hzero : ∏ e ∈ cliqueEdges S,
          projection ρ (if h : e.1 < e.2 then X (cliqueZVar N e.1 e.2 h) else 1) = 0 := by
        refine Finset.prod_eq_zero hmemE ?_
        simp only [hgt, ↓reduceDIte, projection_X, hρ_z, hlocate_emb, ↓reduceIte, Sum.elim_inr,
          map_zero]
      rw [hzero, zero_mul]
  have himg_sub : Finset.univ.image S_of ⊆ (Finset.univ : Finset (Fin N)).powersetCard (N / 2) := by
    intro S hS
    obtain ⟨ch, _, rfl⟩ := Finset.mem_image.mp hS
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_card ch⟩
  rw [← Finset.sum_subset himg_sub hzero_outside,
    Finset.sum_image (fun _ _ _ _ h => hS_inj h)]
  refine Finset.sum_congr rfl fun ch _ => ?_
  rw [map_mul, map_prod, map_prod, mul_comm]
  congr 1
  · dsimp only [S_of]
    rw [Finset.prod_union (hS_disj ch)]
    have hpad1 : ∏ w ∈ padSet, projection ρ (X (cliqueXVar N w)) = 1 :=
      Finset.prod_eq_one fun w hw => by
        rw [projection_X, hρ_x, hlocate_pad w (Finset.mem_filter.mp hw).2]
        simp
    have hinj_ch : Set.InjOn (fun p : Fin P => emb ⟨p, ch p⟩) ↑(Finset.univ : Finset (Fin P)) :=
      fun p₁ _ p₂ _ h => by dsimp only at h; exact congrArg Sigma.fst (hemb_inj h)
    rw [hpad1, mul_one, Finset.prod_image hinj_ch]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [projection_X, hρ_x, hlocate_emb]
  · let fE : Fin P × Fin P → Fin N × Fin N := fun e => (emb ⟨e.1, ch e.1⟩, emb ⟨e.2, ch e.2⟩)
    let pairsP := (Finset.univ ×ˢ Finset.univ).filter fun e : Fin P × Fin P => e.1 < e.2
    have hfE_sub : pairsP.image fE ⊆ cliqueEdges (S_of ch) := by
      intro q hq
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
      have hlt : e.1 < e.2 := (Finset.mem_filter.mp he).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hemb_lt _ _ hlt⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e.1, Finset.mem_univ _, rfl⟩)
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e.2, Finset.mem_univ _, rfl⟩)
    have hfE_one : ∀ q ∈ cliqueEdges (S_of ch), q ∉ pairsP.image fE →
        projection ρ (if h : q.1 < q.2 then X (cliqueZVar N q.1 q.2 h) else 1) = 1 := by
      intro q hq hnot
      have hlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
      have hq1 : q.1 ∈ S_of ch := (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
      have hq2 : q.2 ∈ S_of ch := (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2
      simp only [hlt, ↓reduceDIte, projection_X, hρ_z]
      rcases Finset.mem_union.mp hq1 with h1img | h1pad
      · obtain ⟨p₁, _, hp₁⟩ := Finset.mem_image.mp h1img
        rcases Finset.mem_union.mp hq2 with h2img | h2pad
        · obtain ⟨p₂, _, hp₂⟩ := Finset.mem_image.mp h2img
          exfalso
          have hp_lt : p₁ < p₂ := by
            by_contra hge
            push Not at hge
            rcases eq_or_lt_of_le hge with rfl | hgt
            · rw [← hp₁, ← hp₂] at hlt; exact lt_irrefl _ hlt
            · have := hemb_lt ⟨p₂, ch p₂⟩ ⟨p₁, ch p₁⟩ hgt
              rw [hp₁, hp₂] at this; exact lt_asymm hlt this
          apply hnot
          refine Finset.mem_image.mpr ⟨(p₁, p₂), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hp_lt⟩, ?_⟩
          exact Prod.ext hp₁ hp₂
        · rw [hlocate_pad q.2 (Finset.mem_filter.mp h2pad).2]
          cases locate q.1 <;> simp
      · rw [hlocate_pad q.1 (Finset.mem_filter.mp h1pad).2]; simp
    have hfE_inj : Set.InjOn fE pairsP := by
      intro e₁ _ e₂ _ heq
      have hp1 : e₁.1 = e₂.1 := congrArg Sigma.fst (hemb_inj (congrArg Prod.fst heq))
      have hp2 : e₁.2 = e₂.2 := congrArg Sigma.fst (hemb_inj (congrArg Prod.snd heq))
      exact Prod.ext hp1 hp2
    rw [← Finset.prod_subset hfE_sub hfE_one, Finset.prod_image hfE_inj]
    refine Finset.prod_congr rfl fun e he => ?_
    have hlt : e.1 < e.2 := (Finset.mem_filter.mp he).2
    have hne : e.1 ≠ e.2 := ne_of_lt hlt
    have hemblt : emb ⟨e.1, ch e.1⟩ < emb ⟨e.2, ch e.2⟩ := hemb_lt _ _ hlt
    simp only [fE, hemblt, ↓reduceDIte, projection_X, hρ_z, hlocate_emb, hne, ↓reduceIte,
      Sum.elim_inr]

end PartitePadding

end CslibFrontier.Computability.Circuit.Arithmetic
