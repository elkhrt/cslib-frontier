module

public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Communication.Lifting.Density
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Communication.Lifting.Partition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subcube-Like Partition Trees and Communication Protocol Cleanup

This module develops `γ`-spread sets, `γ`-subcube-like rectangles, greedy density-restoration
partitions, and subcube-like partition protocol trees on Boolean hypercubes `(Fin m → Fin 2)²`.

## Main definitions

* `CslibFrontier.Communication.Lifting.IsSpread`: `γ`-spreadness of a subset of `Fin m → Fin 2`
  on a coordinate set `F`, defined via `(2 ^ γ)`-density (`Cslib.Communication.Lifting.IsDense`).
* `CslibFrontier.Communication.Lifting.IsSubcubeLikeRect`: a rectangle `X × Y` fixed on
  coordinates `(I, J)` and `γ`-spread on the unfixed coordinates.
* `CslibFrontier.Communication.Lifting.spreadPotential`: logarithmic entropy-deficiency potential
  `Φ_γ(X, I) = m * ln 2 - ln |X| - γ * ln 2 * |I|`.
* `CslibFrontier.Communication.Lifting.SubcubeTree` and
  `CslibFrontier.Communication.Lifting.SubcubeTree.Valid`: multi-way partition protocol trees in
  which every node is a `γ`-subcube-like rectangle, Alice nodes partition `X` while keeping `(Y, J)`
  unchanged, and Bob nodes partition `Y` while keeping `(X, I)` unchanged.

## Main results

* `CslibFrontier.Communication.Lifting.exists_greedy_dense_partition`: greedy density restoration
  partitioning any subset `W` fixed on `I` into pairwise-disjoint `γ`-spread pieces while increasing
  expected logarithmic potential by at most `1`.
* `CslibFrontier.Communication.Lifting.exists_subcubeTree_expected_cost`: every deterministic
  protocol `P` of depth `D` compiles into a valid `γ`-subcube-like partition tree whose expected
  number of fixed coordinates `|I_ℓ| + |J_ℓ|` is at most `3 * D / (1 - γ)`.
* `CslibFrontier.Communication.Lifting.exists_subcubeTree_tail_bound`: Markov tail bound showing
  that at most an `ε`-fraction of inputs reach a leaf with more than `3 * D / ((1 - γ) * ε)` fixed
  coordinates.
-/

public section

noncomputable section

namespace CslibFrontier.Communication.Lifting

open scoped BigOperators
open Cslib.Communication Cslib.Communication.Lifting

/-! ### Spread Sets and Subcube-Like Rectangles -/

section SpreadDefs

/-- A nonempty subset `X ⊆ (Fin m → Fin 2)` is `γ`-spread on coordinates `F` iff it is
`(2 ^ γ)`-dense on `F`: for every nonempty `S ⊆ F` and every assignment `α`, at most a
`2 ^ (-γ * |S|)` fraction of `X` agrees with `α` on `S`. -/
@[expose] def IsSpread {m : ℕ} (γ : ℝ) (F : Finset (Fin m))
    (X : Finset (Fin m → Fin 2)) : Prop :=
  IsDense ((2 : ℝ) ^ γ) F X

/-- A rectangle `X × Y ⊆ (Fin m → Fin 2) × (Fin m → Fin 2)` is `γ`-subcube-like with respect to
fixed coordinate sets `I, J ⊆ Fin m` if `X` and `Y` are nonempty, `X` is constant on `I`, `Y` is
constant on `J`, `X` is `γ`-spread on `univ \ I`, and `Y` is `γ`-spread on `univ \ J`. -/
@[expose] def IsSubcubeLikeRect {m : ℕ} (γ : ℝ) (X Y : Finset (Fin m → Fin 2))
    (I J : Finset (Fin m)) : Prop :=
  X.Nonempty ∧ Y.Nonempty ∧
    (∃ α : Fin m → Fin 2, ∀ x ∈ X, ∀ i ∈ I, x i = α i) ∧
    (∃ β : Fin m → Fin 2, ∀ y ∈ Y, ∀ j ∈ J, y j = β j) ∧
    IsSpread γ (Finset.univ \ I) X ∧
    IsSpread γ (Finset.univ \ J) Y

/-- Cardinality of a subset of `Fin m → Fin 2` fixed on `I`: `|X| * 2 ^ |I| ≤ 2 ^ m`. -/
theorem card_mul_two_pow_le_of_fixed {m : ℕ} {X : Finset (Fin m → Fin 2)} {I : Finset (Fin m)}
    {α : Fin m → Fin 2} (hfix : ∀ x ∈ X, ∀ i ∈ I, x i = α i) :
    X.card * 2 ^ I.card ≤ 2 ^ m := by
  classical
  have hinj : Set.InjOn (fun x : Fin m → Fin 2 ↦ fun i : {j : Fin m // j ∉ I} ↦ x i.1)
      (X : Set _) := by
    intro x hx y hy hxy
    funext i
    by_cases hi : i ∈ I
    · exact (hfix x hx i hi).trans (hfix y hy i hi).symm
    · exact congrFun hxy ⟨i, hi⟩
  have hle : X.card ≤ Fintype.card ({j : Fin m // j ∉ I} → Fin 2) := by
    calc X.card = (X.image fun x ↦ fun i : {j : Fin m // j ∉ I} ↦ x i.1).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card ({j : Fin m // j ∉ I} → Fin 2) := Finset.card_le_univ _
  have hcard_free : Fintype.card {j : Fin m // j ∉ I} = m - I.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have hcard_pi : Fintype.card ({j : Fin m // j ∉ I} → Fin 2) = 2 ^ (m - I.card) := by
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcard_free]
  rw [hcard_pi] at hle
  have hI_le : I.card ≤ m := by
    simpa using Finset.card_le_univ I
  calc X.card * 2 ^ I.card ≤ 2 ^ (m - I.card) * 2 ^ I.card := Nat.mul_le_mul_right _ hle
    _ = 2 ^ (m - I.card + I.card) := (pow_add 2 _ _).symm
    _ = 2 ^ m := by rw [Nat.sub_add_cancel hI_le]

end SpreadDefs

/-! ### Entropy Potential and Greedy Density-Restoration Partition -/

section GreedyPartition

/-- Logarithmic potential `Φ_γ(X, I) = m * ln 2 - ln |X| - γ * ln 2 * |I|` of a nonempty
set `X ⊆ Fin m → Fin 2` with fixed coordinates `I`. -/
def spreadPotential {m : ℕ} (γ : ℝ) (X : Finset (Fin m → Fin 2)) (I : Finset (Fin m)) : ℝ :=
  (m : ℝ) * Real.log 2 - Real.log (X.card : ℝ) - γ * Real.log 2 * (I.card : ℝ)

theorem spreadPotential_univ_empty {m : ℕ} (γ : ℝ) :
    spreadPotential γ (Finset.univ : Finset (Fin m → Fin 2)) ∅ = 0 := by
  have hcard : (Finset.univ : Finset (Fin m → Fin 2)).card = 2 ^ m := by
    simp [Fintype.card_pi]
  simp only [spreadPotential, hcard, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Finset.card_empty,
    Nat.cast_zero, mul_zero, sub_self]

theorem spreadPotential_ge_fixed {m : ℕ} {γ : ℝ} {X : Finset (Fin m → Fin 2)}
    {I : Finset (Fin m)} (hX : X.Nonempty)
    (hfix : ∃ α : Fin m → Fin 2, ∀ x ∈ X, ∀ i ∈ I, x i = α i) :
    (1 - γ) * Real.log 2 * (I.card : ℝ) ≤ spreadPotential γ X I := by
  obtain ⟨α, hα⟩ := hfix
  have hle : (X.card : ℝ) * (2 : ℝ) ^ I.card ≤ (2 : ℝ) ^ m := by
    exact_mod_cast card_mul_two_pow_le_of_fixed hα
  have hXpos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.2 (Finset.Nonempty.card_pos hX)
  have h2I_pos : (0 : ℝ) < (2 : ℝ) ^ I.card := by positivity
  have hlog := Real.log_le_log (mul_pos hXpos h2I_pos) hle
  rw [Real.log_mul hXpos.ne' h2I_pos.ne', Real.log_pow, Real.log_pow] at hlog
  dsimp only [spreadPotential]
  linarith

/-- Elementary convexity inequality: for `0 ≤ b ≤ a` with `0 < a`,
`a * (ln a - 1) - (if b = 0 then 0 else b * (ln b - 1)) ≤ (a - b) * ln a`. -/
private theorem greedy_step_log_ineq {a b : ℝ} (ha : 0 < a) (hb0 : 0 ≤ b) (hba : b ≤ a) :
    a * (Real.log a - 1) - (if b = 0 then 0 else b * (Real.log b - 1)) ≤ (a - b) * Real.log a := by
  by_cases hbz : b = 0
  · subst hbz; simp; linarith
  · simp only [hbz, ↓reduceIte]
    have hb : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hbz)
    have hlog := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hb.le
    have hdiv : b * (a / b - 1) = a - b := by field_simp [hb.ne']
    rw [hdiv] at hmul
    linarith

/-- Binary entropy bound: for `a, b > 0`,
`a * ln((a + b) / a) + b * ln((a + b) / b) ≤ (a + b) * ln 2`. -/
private theorem binary_split_log_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * (Real.log (a + b) - Real.log a) + b * (Real.log (a + b) - Real.log b) ≤
      (a + b) * Real.log 2 := by
  have hab : 0 < a + b := add_pos ha hb
  have h1 := Real.log_le_sub_one_of_pos (show 0 < (a + b) / (2 * a) by positivity)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < (a + b) / (2 * b) by positivity)
  rw [Real.log_div hab.ne' (by positivity), Real.log_mul (by norm_num) ha.ne'] at h1
  rw [Real.log_div hab.ne' (by positivity), Real.log_mul (by norm_num) hb.ne'] at h2
  have hm1 := mul_le_mul_of_nonneg_left h1 ha.le
  have hm2 := mul_le_mul_of_nonneg_left h2 hb.le
  have hs1 : a * ((a + b) / (2 * a) - 1) = (b - a) / 2 := by field_simp [ha.ne']; ring
  have hs2 : b * ((a + b) / (2 * b) - 1) = (a - b) / 2 := by field_simp [hb.ne']; ring
  rw [hs1] at hm1
  rw [hs2] at hm2
  linarith

/-- A piece `(Inew, P)` of a greedy density-restoring partition of `W`. -/
structure GreedyPiece (m : ℕ) where
  /-- Newly fixed coordinates (disjoint from the parent's fixed set). -/
  Inew : Finset (Fin m)
  /-- Nonempty subset of `W`. -/
  P : Finset (Fin m → Fin 2)

/-- Complete greedy density-restoration partition of a nonempty set `W` (already fixed on `I`)
into pairwise disjoint nonempty `(2^γ)`-spread pieces whose average `spreadPotential` increases
by at most `1`. -/
theorem exists_greedy_dense_partition {m : ℕ} {γ : ℝ}
    (I : Finset (Fin m)) (W : Finset (Fin m → Fin 2)) (hWne : W.Nonempty)
    (hWfix : ∃ α : Fin m → Fin 2, ∀ x ∈ W, ∀ i ∈ I, x i = α i) :
    ∃ L : List (GreedyPiece m),
      (∀ q ∈ L, q.P.Nonempty ∧ q.P ⊆ W ∧ Disjoint I q.Inew ∧
        (∃ α : Fin m → Fin 2, ∀ x ∈ q.P, ∀ i ∈ I ∪ q.Inew, x i = α i) ∧
        IsSpread γ (Finset.univ \ (I ∪ q.Inew)) q.P) ∧
      L.Pairwise (fun q₁ q₂ ↦ Disjoint q₁.P q₂.P) ∧
      (∀ x ∈ W, ∃ q ∈ L, x ∈ q.P) ∧
      (L.map fun q ↦ (q.P.card : ℝ)).sum = (W.card : ℝ) ∧
      (L.map fun q ↦ (q.P.card : ℝ) * spreadPotential γ q.P (I ∪ q.Inew)).sum ≤
        (W.card : ℝ) * (spreadPotential γ W I + 1) := by
  classical
  have hτ : (0 : ℝ) < (2 : ℝ) ^ γ := by positivity
  -- Prove a stronger statement tracking the greedy log-sum lower bound
  -- `∑ |P| * ln |W_t| ≥ |W| (ln |W| - 1)`.
  suffices hmain : ∀ k : ℕ, ∀ W' : Finset (Fin m → Fin 2), W'.card = k →
      (∃ α : Fin m → Fin 2, ∀ x ∈ W', ∀ i ∈ I, x i = α i) →
      ∃ L : List (GreedyPiece m),
        (∀ q ∈ L, q.P.Nonempty ∧ q.P ⊆ W' ∧ Disjoint I q.Inew ∧
          (∃ α : Fin m → Fin 2, ∀ x ∈ q.P, ∀ i ∈ I ∪ q.Inew, x i = α i) ∧
          IsSpread γ (Finset.univ \ (I ∪ q.Inew)) q.P) ∧
        L.Pairwise (fun q₁ q₂ ↦ Disjoint q₁.P q₂.P) ∧
        (∀ x ∈ W', ∃ q ∈ L, x ∈ q.P) ∧
        (L.map fun q ↦ (q.P.card : ℝ)).sum = (W'.card : ℝ) ∧
        (if W'.card = 0 then (0 : ℝ) else (W'.card : ℝ) * (Real.log (W'.card : ℝ) - 1)) ≤
          (L.map fun q ↦ (q.P.card : ℝ) *
            (Real.log (q.P.card : ℝ) + (q.Inew.card : ℝ) * Real.log ((2 : ℝ) ^ γ))).sum by
    obtain ⟨L, hprop, hpw, hcov, hsum, hlog⟩ := hmain W.card W rfl hWfix
    refine ⟨L, hprop, hpw, hcov, hsum, ?_⟩
    have hWpos : W.card ≠ 0 := (Finset.Nonempty.card_pos hWne).ne'
    simp only [hWpos, ↓reduceIte] at hlog
    have hlog2 : Real.log ((2 : ℝ) ^ γ) = γ * Real.log 2 := Real.log_rpow (by norm_num) γ
    have hpot_sum : (L.map fun q ↦ (q.P.card : ℝ) * spreadPotential γ q.P (I ∪ q.Inew)).sum =
        ((m : ℝ) * Real.log 2 - γ * Real.log 2 * (I.card : ℝ)) *
          (L.map fun q ↦ (q.P.card : ℝ)).sum -
        (L.map fun q ↦ (q.P.card : ℝ) *
          (Real.log (q.P.card : ℝ) + (q.Inew.card : ℝ) * Real.log ((2 : ℝ) ^ γ))).sum := by
      clear hpw hcov hsum hlog
      induction L with
      | nil => simp
      | cons q L' ih =>
        have hdisj := (hprop q (List.mem_cons_self ..)).2.2.1
        have hih := ih (fun q' hq' ↦ hprop q' (List.mem_cons_of_mem _ hq'))
        simp only [List.map_cons, List.sum_cons]
        rw [hih]
        simp only [spreadPotential, Finset.card_union_of_disjoint hdisj, Nat.cast_add, hlog2]
        ring
    rw [hpot_sum, hsum]
    dsimp only [spreadPotential]
    linarith
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro W' hW'k hW'fix
    by_cases hW'e : W' = ∅
    · subst hW'e
      exact ⟨[], by simp, by simp, by simp, by simp, by simp⟩
    have hW'ne : W'.Nonempty := Finset.nonempty_iff_ne_empty.2 hW'e
    obtain ⟨Inew, αnew, hIsub, hPne, hPsub, hPfix, hPdense, hPcard⟩ :=
      exists_dense_agreeOn hτ (Finset.univ \ I) hW'ne
    set P := agreeOn W' Inew αnew
    have hdisj : Disjoint I Inew := by
      rw [Finset.disjoint_right]
      intro i hi
      exact (Finset.mem_sdiff.1 (hIsub hi)).2
    have hrem_lt : (W' \ P).card < k := by
      rw [← hW'k]
      exact Finset.card_lt_card (Finset.sdiff_ssubset hPsub hPne)
    obtain ⟨α₀, hα₀⟩ := hW'fix
    have hrem_fix : ∃ α : Fin m → Fin 2, ∀ x ∈ W' \ P, ∀ i ∈ I, x i = α i :=
      ⟨α₀, fun x hx i hi ↦ hα₀ x (Finset.mem_sdiff.1 hx).1 i hi⟩
    obtain ⟨L, hLprop, hLpw, hLcov, hLsum, hLlog⟩ := ih _ hrem_lt (W' \ P) rfl hrem_fix
    have hPfix_union : ∃ α : Fin m → Fin 2, ∀ x ∈ P, ∀ i ∈ I ∪ Inew, x i = α i := by
      refine ⟨fun i ↦ if i ∈ I then α₀ i else αnew i, fun x hx i hi ↦ ?_⟩
      by_cases hiI : i ∈ I
      · simp only [hiI, ↓reduceIte]; exact hα₀ x (hPsub hx) i hiI
      · simp only [hiI, ↓reduceIte]
        exact hPfix x hx i ((Finset.mem_union.1 hi).resolve_left hiI)
    have hPsdiff : Finset.univ \ (I ∪ Inew) = (Finset.univ \ I) \ Inew := by
      ext i; simp
    have hPspread : IsSpread γ (Finset.univ \ (I ∪ Inew)) P := by
      rw [hPsdiff]; exact hPdense
    refine ⟨⟨Inew, P⟩ :: L, ?_, ?_, ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hqL
      · exact ⟨hPne, hPsub, hdisj, hPfix_union, hPspread⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hLprop q hqL
        exact ⟨h1, h2.trans Finset.sdiff_subset, h3, h4, h5⟩
    · refine List.Pairwise.cons (fun q hq ↦ ?_) hLpw
      exact Disjoint.mono_right (hLprop q hq).2.1 disjoint_sdiff_self_right
    · intro x hx
      by_cases hxP : x ∈ P
      · exact ⟨⟨Inew, P⟩, List.mem_cons_self .., hxP⟩
      · obtain ⟨q, hqL, hxq⟩ := hLcov x (Finset.mem_sdiff.2 ⟨hx, hxP⟩)
        exact ⟨q, List.mem_cons_of_mem _ hqL, hxq⟩
    · simp only [List.map_cons, List.sum_cons, hLsum]
      have hcard_eq : P.card + (W' \ P).card = W'.card := by
        rw [add_comm, Finset.card_sdiff_add_card_eq_card hPsub]
      exact_mod_cast hcard_eq
    · simp only [List.map_cons, List.sum_cons]
      have hW'pos_nat : W'.card ≠ 0 := (Finset.Nonempty.card_pos hW'ne).ne'
      have hW'pos : (0 : ℝ) < (W'.card : ℝ) := Nat.cast_pos.2 (Finset.Nonempty.card_pos hW'ne)
      have hPpos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.2 (Finset.Nonempty.card_pos hPne)
      have hrem_le : ((W' \ P).card : ℝ) ≤ (W'.card : ℝ) := by
        exact_mod_cast Finset.card_le_card Finset.sdiff_subset
      have hstep_ineq := greedy_step_log_ineq hW'pos (Nat.cast_nonneg _) hrem_le
      have hPcard_sub : (W'.card : ℝ) - ((W' \ P).card : ℝ) = (P.card : ℝ) := by
        have h1 : (W' \ P).card + P.card = W'.card := Finset.card_sdiff_add_card_eq_card hPsub
        have h1r : ((W' \ P).card : ℝ) + (P.card : ℝ) = (W'.card : ℝ) := by exact_mod_cast h1
        linarith
      rw [hPcard_sub] at hstep_ineq
      have hlog_step : Real.log (W'.card : ℝ) ≤
          Real.log (P.card : ℝ) + (Inew.card : ℝ) * Real.log ((2 : ℝ) ^ γ) := by
        have hτpow : (0 : ℝ) < ((2 : ℝ) ^ γ) ^ Inew.card := by positivity
        have hlog := Real.log_le_log hW'pos hPcard
        rw [Real.log_mul hPpos.ne' hτpow.ne', Real.log_pow] at hlog
        exact hlog
      have hmul_step : (P.card : ℝ) * Real.log (W'.card : ℝ) ≤
          (P.card : ℝ) * (Real.log (P.card : ℝ) + (Inew.card : ℝ) * Real.log ((2 : ℝ) ^ γ)) :=
        mul_le_mul_of_nonneg_left hlog_step hPpos.le
      simp only [hW'pos_nat, ↓reduceIte]
      by_cases hrem0 : (W' \ P).card = 0
      · simp only [hrem0, Nat.cast_zero, ↓reduceIte] at hstep_ineq hLlog
        linarith
      · have hrem0r : ((W' \ P).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hrem0
        simp only [hrem0, hrem0r, ↓reduceIte] at hstep_ineq hLlog
        linarith

end GreedyPartition

/-! ### Subcube-Like Partition Trees and Protocol Cleanup -/

section SubcubeTreeDefs

/-- A rooted multi-way partition protocol tree over `(Fin m → Fin 2) × (Fin m → Fin 2)` whose
nodes carry rectangles `X × Y` and fixed coordinate sets `I, J ⊆ Fin m`. -/
inductive SubcubeTree (m : ℕ) (O : Type*) where
  | leaf (X Y : Finset (Fin m → Fin 2)) (I J : Finset (Fin m)) (out : O)
  | alice (X Y : Finset (Fin m → Fin 2)) (I J : Finset (Fin m))
      (children : List (SubcubeTree m O))
  | bob (X Y : Finset (Fin m → Fin 2)) (I J : Finset (Fin m))
      (children : List (SubcubeTree m O))

/-- Alice's rectangle at the root of a `SubcubeTree`. -/
@[expose] def SubcubeTree.X {m : ℕ} {O : Type*} : SubcubeTree m O → Finset (Fin m → Fin 2)
  | .leaf X _ _ _ _ => X
  | .alice X _ _ _ _ => X
  | .bob X _ _ _ _ => X

/-- Bob's rectangle at the root of a `SubcubeTree`. -/
@[expose] def SubcubeTree.Y {m : ℕ} {O : Type*} : SubcubeTree m O → Finset (Fin m → Fin 2)
  | .leaf _ Y _ _ _ => Y
  | .alice _ Y _ _ _ => Y
  | .bob _ Y _ _ _ => Y

/-- Alice's fixed coordinate set at the root of a `SubcubeTree`. -/
@[expose] def SubcubeTree.I {m : ℕ} {O : Type*} : SubcubeTree m O → Finset (Fin m)
  | .leaf _ _ I _ _ => I
  | .alice _ _ I _ _ => I
  | .bob _ _ I _ _ => I

/-- `SubcubeTree.I` on a leaf node. -/
@[simp] theorem SubcubeTree.I_leaf {m : ℕ} {O : Type*}
    (X Y : Finset (Fin m → Fin 2)) (I J : Finset (Fin m)) (out : O) :
    (SubcubeTree.leaf X Y I J out).I = I := rfl

/-- `SubcubeTree.I` on an Alice node. -/
@[simp] theorem SubcubeTree.I_alice {m : ℕ} {O : Type*}
    (X Y : Finset (Fin m → Fin 2)) (I J : Finset (Fin m)) (cs : List (SubcubeTree m O)) :
    (SubcubeTree.alice X Y I J cs).I = I := rfl

/-- `SubcubeTree.I` on a Bob node. -/
@[simp] theorem SubcubeTree.I_bob {m : ℕ} {O : Type*}
    (X Y : Finset (Fin m → Fin 2)) (I J : Finset (Fin m)) (cs : List (SubcubeTree m O)) :
    (SubcubeTree.bob X Y I J cs).I = I := rfl

/-- Bob's fixed coordinate set at the root of a `SubcubeTree`. -/
@[expose] def SubcubeTree.J {m : ℕ} {O : Type*} : SubcubeTree m O → Finset (Fin m)
  | .leaf _ _ _ J _ => J
  | .alice _ _ _ J _ => J
  | .bob _ _ _ J _ => J

/-- `SubcubeTree.J` on a leaf node. -/
@[simp] theorem SubcubeTree.J_leaf {m : ℕ} {O : Type*}
    (X Y : Finset (Fin m → Fin 2)) (I J : Finset (Fin m)) (out : O) :
    (SubcubeTree.leaf X Y I J out).J = J := rfl

/-- `SubcubeTree.J` on an Alice node. -/
@[simp] theorem SubcubeTree.J_alice {m : ℕ} {O : Type*}
    (X Y : Finset (Fin m → Fin 2)) (I J : Finset (Fin m)) (cs : List (SubcubeTree m O)) :
    (SubcubeTree.alice X Y I J cs).J = J := rfl

/-- `SubcubeTree.J` on a Bob node. -/
@[simp] theorem SubcubeTree.J_bob {m : ℕ} {O : Type*}
    (X Y : Finset (Fin m → Fin 2)) (I J : Finset (Fin m)) (cs : List (SubcubeTree m O)) :
    (SubcubeTree.bob X Y I J cs).J = J := rfl

/-- A leaf record `(X, Y, I, J, out)` extracted from a `SubcubeTree`. -/
structure SubcubeLeaf (m : ℕ) (O : Type*) where
  /-- Alice's input set at this leaf. -/
  X : Finset (Fin m → Fin 2)
  /-- Bob's input set at this leaf. -/
  Y : Finset (Fin m → Fin 2)
  /-- Alice's fixed coordinate set at this leaf. -/
  I : Finset (Fin m)
  /-- Bob's fixed coordinate set at this leaf. -/
  J : Finset (Fin m)
  /-- Constant protocol output on `X × Y`. -/
  out : O

/-- List of all leaves of a `SubcubeTree`. -/
@[expose] def SubcubeTree.leaves {m : ℕ} {O : Type*} : SubcubeTree m O → List (SubcubeLeaf m O)
  | .leaf X Y I J out => [⟨X, Y, I, J, out⟩]
  | .alice _ _ _ _ cs => cs.flatMap SubcubeTree.leaves
  | .bob _ _ _ _ cs => cs.flatMap SubcubeTree.leaves

theorem SubcubeTree.leaves_leaf {m : ℕ} {O : Type*}
    (X Y : Finset (Fin m → Fin 2)) (I J : Finset (Fin m)) (out : O) :
    (SubcubeTree.leaf X Y I J out).leaves = [⟨X, Y, I, J, out⟩] := by
  simp [SubcubeTree.leaves]

theorem SubcubeTree.leaves_alice {m : ℕ} {O : Type*}
    (X Y : Finset (Fin m → Fin 2)) (I J : Finset (Fin m)) (cs : List (SubcubeTree m O)) :
    (SubcubeTree.alice X Y I J cs).leaves = cs.flatMap SubcubeTree.leaves := by
  simp [SubcubeTree.leaves]

theorem SubcubeTree.leaves_bob {m : ℕ} {O : Type*}
    (X Y : Finset (Fin m → Fin 2)) (I J : Finset (Fin m)) (cs : List (SubcubeTree m O)) :
    (SubcubeTree.bob X Y I J cs).leaves = cs.flatMap SubcubeTree.leaves := by
  simp [SubcubeTree.leaves]

/-- Validity of a `γ`-subcube-like partition tree `T` computing `f` on `T.X × T.Y`:
every node is `γ`-subcube-like, Alice's nodes partition `X` while keeping `(Y, J)` fixed and
growing `I`, Bob's nodes partition `Y` while keeping `(X, I)` fixed and growing `J`, and every
leaf agrees with `f` everywhere on its rectangle. -/
inductive SubcubeTree.Valid {m : ℕ} {O : Type*} (γ : ℝ)
    (f : (Fin m → Fin 2) → (Fin m → Fin 2) → O) : SubcubeTree m O → Prop where
  | leaf {X Y : Finset (Fin m → Fin 2)} {I J : Finset (Fin m)} {out : O} :
      IsSubcubeLikeRect γ X Y I J → (∀ x ∈ X, ∀ y ∈ Y, f x y = out) →
      Valid γ f (.leaf X Y I J out)
  | alice {X Y : Finset (Fin m → Fin 2)} {I J : Finset (Fin m)} {cs : List (SubcubeTree m O)} :
      IsSubcubeLikeRect γ X Y I J →
      (∀ c ∈ cs, Valid γ f c) →
      (∀ c ∈ cs, c.X ⊆ X ∧ c.Y = Y ∧ I ⊆ c.I ∧ c.J = J) →
      cs.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.X c₂.X) →
      (∀ x ∈ X, ∃ c ∈ cs, x ∈ c.X) →
      Valid γ f (.alice X Y I J cs)
  | bob {X Y : Finset (Fin m → Fin 2)} {I J : Finset (Fin m)} {cs : List (SubcubeTree m O)} :
      IsSubcubeLikeRect γ X Y I J →
      (∀ c ∈ cs, Valid γ f c) →
      (∀ c ∈ cs, c.X = X ∧ c.Y ⊆ Y ∧ c.I = I ∧ J ⊆ c.J) →
      cs.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.Y c₂.Y) →
      (∀ y ∈ Y, ∃ c ∈ cs, y ∈ c.Y) →
      Valid γ f (.bob X Y I J cs)

theorem SubcubeTree.valid_isSubcubeLikeRect {m : ℕ} {O : Type*} {γ : ℝ}
    {f : (Fin m → Fin 2) → (Fin m → Fin 2) → O} {T : SubcubeTree m O} (hT : T.Valid γ f) :
    IsSubcubeLikeRect γ T.X T.Y T.I T.J := by
  cases hT with
  | leaf h => exact h
  | alice h _ _ _ _ => exact h
  | bob h _ _ _ _ => exact h

/-- Every leaf of a valid `SubcubeTree` is `γ`-subcube-like, lies inside the root rectangle with
fixed sets containing the root fixed sets, and agrees with `f` on its rectangle. -/
theorem SubcubeTree.valid_leaf_props {m : ℕ} {O : Type*} {γ : ℝ}
    {f : (Fin m → Fin 2) → (Fin m → Fin 2) → O} :
    ∀ {T : SubcubeTree m O}, T.Valid γ f → ∀ ℓ ∈ T.leaves,
      IsSubcubeLikeRect γ ℓ.X ℓ.Y ℓ.I ℓ.J ∧
      ℓ.X ⊆ T.X ∧ ℓ.Y ⊆ T.Y ∧ T.I ⊆ ℓ.I ∧ T.J ⊆ ℓ.J ∧
      (∀ x ∈ ℓ.X, ∀ y ∈ ℓ.Y, f x y = ℓ.out)
  | .leaf X Y I J out, .leaf hrect hout, ℓ, hℓ => by
    rw [leaves_leaf, List.mem_singleton] at hℓ
    subst hℓ
    exact ⟨hrect, Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl, hout⟩
  | .alice X Y I J cs, .alice _ hcV hcs _ _, ℓ, hℓ => by
    rw [leaves_alice, List.mem_flatMap] at hℓ
    obtain ⟨c, hc, hℓc⟩ := hℓ
    obtain ⟨hcX, hcY, hcI, hcJ⟩ := hcs c hc
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := valid_leaf_props (hcV c hc) ℓ hℓc
    exact ⟨h1, h2.trans hcX, hcY ▸ h3, hcI.trans h4, hcJ ▸ h5, h6⟩
  | .bob X Y I J cs, .bob _ hcV hcs _ _, ℓ, hℓ => by
    rw [leaves_bob, List.mem_flatMap] at hℓ
    obtain ⟨c, hc, hℓc⟩ := hℓ
    obtain ⟨hcX, hcY, hcI, hcJ⟩ := hcs c hc
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := valid_leaf_props (hcV c hc) ℓ hℓc
    exact ⟨h1, hcX ▸ h2, h3.trans hcY, hcI ▸ h4, hcJ.trans h5, h6⟩

/-- Every `(x, y) ∈ T.X × T.Y` falls into some leaf of a valid `SubcubeTree`. -/
theorem SubcubeTree.exists_leaf_mem {m : ℕ} {O : Type*} {γ : ℝ}
    {f : (Fin m → Fin 2) → (Fin m → Fin 2) → O} :
    ∀ {T : SubcubeTree m O}, T.Valid γ f → ∀ x ∈ T.X, ∀ y ∈ T.Y,
      ∃ ℓ ∈ T.leaves, x ∈ ℓ.X ∧ y ∈ ℓ.Y
  | .leaf X Y I J out, .leaf _ _, x, hx, y, hy =>
    ⟨⟨X, Y, I, J, out⟩, by rw [leaves_leaf]; exact List.mem_singleton.2 rfl, hx, hy⟩
  | .alice X Y I J cs, .alice _ hcV hcs _ hcov, x, hx, y, hy => by
    obtain ⟨c, hc, hxc⟩ := hcov x hx
    obtain ⟨_, hcY, _, _⟩ := hcs c hc
    obtain ⟨ℓ, hℓ, hxℓ, hyℓ⟩ := exists_leaf_mem (hcV c hc) x hxc y (hcY.symm ▸ hy)
    exact ⟨ℓ, by rw [leaves_alice]; exact List.mem_flatMap.2 ⟨c, hc, hℓ⟩, hxℓ, hyℓ⟩
  | .bob X Y I J cs, .bob _ hcV hcs _ hcov, x, hx, y, hy => by
    obtain ⟨c, hc, hyc⟩ := hcov y hy
    obtain ⟨hcX, _, _, _⟩ := hcs c hc
    obtain ⟨ℓ, hℓ, hxℓ, hyℓ⟩ := exists_leaf_mem (hcV c hc) x (hcX.symm ▸ hx) y hyc
    exact ⟨ℓ, by rw [leaves_bob]; exact List.mem_flatMap.2 ⟨c, hc, hℓ⟩, hxℓ, hyℓ⟩

/-- Helper: pairwise disjointness of flatMapped leaf rectangles. -/
private theorem pairwise_flatMap_disjoint {α β : Type*} {r : β → β → Prop}
    {f : α → List β} {l : List α}
    (hl : ∀ a ∈ l, (f a).Pairwise r)
    (hcross : l.Pairwise fun a₁ a₂ ↦ ∀ b₁ ∈ f a₁, ∀ b₂ ∈ f a₂, r b₁ b₂) :
    (l.flatMap f).Pairwise r := by
  induction l with
  | nil => simp
  | cons a l' ih =>
    rw [List.flatMap_cons, List.pairwise_append]
    rw [List.pairwise_cons] at hcross
    refine ⟨hl a (List.mem_cons_self ..),
      ih (fun a' ha' ↦ hl a' (List.mem_cons_of_mem _ ha')) hcross.2, ?_⟩
    intro b₁ hb₁ b₂ hb₂
    rw [List.mem_flatMap] at hb₂
    obtain ⟨a₂, ha₂, hb₂'⟩ := hb₂
    exact hcross.1 a₂ ha₂ b₁ hb₁ b₂ hb₂'

/-- The leaf rectangles `ℓ.X ×ˢ ℓ.Y` of a valid `SubcubeTree` are pairwise disjoint. -/
theorem SubcubeTree.leaves_pairwise_disjoint {m : ℕ} {O : Type*} {γ : ℝ}
    {f : (Fin m → Fin 2) → (Fin m → Fin 2) → O} :
    ∀ {T : SubcubeTree m O}, T.Valid γ f →
      T.leaves.Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (ℓ₁.X ×ˢ ℓ₁.Y) (ℓ₂.X ×ˢ ℓ₂.Y))
  | .leaf _ _ _ _ _, .leaf _ _ => by rw [leaves_leaf]; simp
  | .alice _ _ _ _ cs, .alice _ hcV _ hpw _ => by
    rw [leaves_alice]
    refine pairwise_flatMap_disjoint
      (fun c hc ↦ leaves_pairwise_disjoint (hcV c hc)) ?_
    refine hpw.imp_of_mem fun {c₁ c₂} hc₁ hc₂ hdisj ℓ₁ hℓ₁ ℓ₂ hℓ₂ ↦ ?_
    have h1 := (valid_leaf_props (hcV c₁ hc₁) ℓ₁ hℓ₁).2.1
    have h2 := (valid_leaf_props (hcV c₂ hc₂) ℓ₂ hℓ₂).2.1
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact Finset.disjoint_left.1 hdisj (h1 (Finset.mem_product.1 hp1).1)
      (h2 (Finset.mem_product.1 hp2).1)
  | .bob _ _ _ _ cs, .bob _ hcV _ hpw _ => by
    rw [leaves_bob]
    refine pairwise_flatMap_disjoint
      (fun c hc ↦ leaves_pairwise_disjoint (hcV c hc)) ?_
    refine hpw.imp_of_mem fun {c₁ c₂} hc₁ hc₂ hdisj ℓ₁ hℓ₁ ℓ₂ hℓ₂ ↦ ?_
    have h1 := (valid_leaf_props (hcV c₁ hc₁) ℓ₁ hℓ₁).2.2.1
    have h2 := (valid_leaf_props (hcV c₂ hc₂) ℓ₂ hℓ₂).2.2.1
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact Finset.disjoint_left.1 hdisj (h1 (Finset.mem_product.1 hp1).2)
      (h2 (Finset.mem_product.1 hp2).2)

/-- Sum of `g` over `T.X ×ˢ T.Y` equals the sum over all leaves `ℓ ∈ T.leaves` of the sum over
`ℓ.X ×ˢ ℓ.Y`. -/
theorem SubcubeTree.sum_rect_eq_sum_leaves {m : ℕ} {O : Type*} {γ : ℝ}
    {f : (Fin m → Fin 2) → (Fin m → Fin 2) → O} {T : SubcubeTree m O} (hT : T.Valid γ f)
    (g : (Fin m → Fin 2) × (Fin m → Fin 2) → ℝ) :
    ∑ p ∈ T.X ×ˢ T.Y, g p =
      (T.leaves.map fun ℓ ↦ ∑ p ∈ ℓ.X ×ˢ ℓ.Y, g p).sum := by
  have haux : ∀ (L : List (SubcubeLeaf m O)),
      L.Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (ℓ₁.X ×ˢ ℓ₁.Y) (ℓ₂.X ×ˢ ℓ₂.Y)) →
      ∀ (S : Finset ((Fin m → Fin 2) × (Fin m → Fin 2))),
        (∀ ℓ ∈ L, ℓ.X ×ˢ ℓ.Y ⊆ S) →
        (∀ p ∈ S, ∃ ℓ ∈ L, p ∈ ℓ.X ×ˢ ℓ.Y) →
        ∑ p ∈ S, g p = (L.map fun ℓ ↦ ∑ p ∈ ℓ.X ×ˢ ℓ.Y, g p).sum := by
    intro L
    induction L with
    | nil =>
      intro _ S _ hcov
      have hSe : S = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun p hp ↦ by
        obtain ⟨_, h, _⟩ := hcov p hp; cases h
      simp [hSe]
    | cons ℓ L' ih =>
      intro hpw S hsub hcov
      rw [List.pairwise_cons] at hpw
      have hℓsub : ℓ.X ×ˢ ℓ.Y ⊆ S := hsub ℓ (List.mem_cons_self ..)
      have hsplit : ∑ p ∈ S, g p =
          (∑ p ∈ ℓ.X ×ˢ ℓ.Y, g p) + ∑ p ∈ S \ (ℓ.X ×ˢ ℓ.Y), g p := by
        rw [add_comm, Finset.sum_sdiff hℓsub]
      rw [hsplit, List.map_cons, List.sum_cons]
      congr 1
      refine ih hpw.2 (S \ (ℓ.X ×ˢ ℓ.Y)) ?_ ?_
      · intro ℓ' hℓ' p hp
        exact Finset.mem_sdiff.2 ⟨hsub ℓ' (List.mem_cons_of_mem _ hℓ') hp,
          fun h ↦ Finset.disjoint_left.1 (hpw.1 ℓ' hℓ') h hp⟩
      · intro p hp
        rcases Finset.mem_sdiff.1 hp with ⟨hpS, hpnot⟩
        obtain ⟨ℓ', hℓ', hp'⟩ := hcov p hpS
        rcases List.mem_cons.1 hℓ' with rfl | hℓ''
        · exact absurd hp' hpnot
        · exact ⟨ℓ', hℓ'', hp'⟩
  refine haux T.leaves (leaves_pairwise_disjoint hT) (T.X ×ˢ T.Y) ?_ ?_
  · intro ℓ hℓ p hp
    have hprops := valid_leaf_props hT ℓ hℓ
    exact Finset.mem_product.2 ⟨hprops.2.1 (Finset.mem_product.1 hp).1,
      hprops.2.2.1 (Finset.mem_product.1 hp).2⟩
  · intro p hp
    obtain ⟨ℓ, hℓ, hx, hy⟩ := exists_leaf_mem hT p.1 (Finset.mem_product.1 hp).1
      p.2 (Finset.mem_product.1 hp).2
    exact ⟨ℓ, hℓ, Finset.mem_product.2 ⟨hx, hy⟩⟩

/-- Helper: replacing the function `f` by `g` when they agree on `T.X × T.Y` preserves
`SubcubeTree.Valid`. -/
private theorem SubcubeTree.valid_congr_fun {m : ℕ} {O : Type*} {γ : ℝ}
    {f g : (Fin m → Fin 2) → (Fin m → Fin 2) → O} :
    ∀ {T : SubcubeTree m O}, T.Valid γ f → (∀ x ∈ T.X, ∀ y ∈ T.Y, f x y = g x y) → T.Valid γ g
  | .leaf X Y I J out, .leaf hrect hout, hfg =>
    .leaf hrect (fun x hx y hy ↦ (hfg x hx y hy).symm.trans (hout x hx y hy))
  | .alice X Y I J cs, .alice hrect hcV hcs hpw hcov, hfg => by
    refine .alice hrect (fun c hc ↦ ?_) hcs hpw hcov
    obtain ⟨hcX, hcY, _, _⟩ := hcs c hc
    exact valid_congr_fun (hcV c hc) (fun x hx y hy ↦ hfg x (hcX hx) y (hcY ▸ hy))
  | .bob X Y I J cs, .bob hrect hcV hcs hpw hcov, hfg => by
    refine .bob hrect (fun c hc ↦ ?_) hcs hpw hcov
    obtain ⟨hcX, hcY, _, _⟩ := hcs c hc
    exact valid_congr_fun (hcV c hc) (fun x hx y hy ↦ hfg x (hcX ▸ hx) y (hcY hy))

/-- Helper: recursive construction of a `γ`-subcube-like partition tree from a deterministic
`Protocol` starting at any `γ`-subcube-like rectangle `X × Y`, with joint potential increase at
most `(1 + ln 2) * Π.depth`. -/
private theorem exists_subcubeTree_of_protocol_rect {m : ℕ} {O : Type*} {γ : ℝ}
    (P : Protocol (Fin m → Fin 2) (Fin m → Fin 2) O) :
    ∀ (X Y : Finset (Fin m → Fin 2)) (I J : Finset (Fin m)),
      IsSubcubeLikeRect γ X Y I J →
      ∃ T : SubcubeTree m O,
        T.X = X ∧ T.Y = Y ∧ T.I = I ∧ T.J = J ∧ T.Valid γ P.run ∧
        (T.leaves.map fun ℓ ↦
          (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ) *
            (spreadPotential γ ℓ.X ℓ.I + spreadPotential γ ℓ.Y ℓ.J)).sum ≤
        (X.card : ℝ) * (Y.card : ℝ) *
          (spreadPotential γ X I + spreadPotential γ Y J +
            (1 + Real.log 2) * (P.depth : ℝ)) := by
  induction P with
  | output o =>
    intro X Y I J hrect
    refine ⟨.leaf X Y I J o, rfl, rfl, rfl, rfl,
      .leaf hrect (fun _ _ _ _ ↦ rfl), ?_⟩
    simp [SubcubeTree.leaves_leaf, Protocol.depth]
  | alice send p₀ p₁ ih₀ ih₁ =>
    intro X Y I J hrect
    obtain ⟨hXne, hYne, hXfix, hYfix, hXsp, hYsp⟩ := hrect
    let X₀ := X.filter fun x ↦ send x = false
    let X₁ := X.filter fun x ↦ send x = true
    have hXdisj : Disjoint X₀ X₁ := by
      rw [Finset.disjoint_filter]; intro x _ h0 h1; rw [h0] at h1; cases h1
    have hXunion : X₀ ∪ X₁ = X := by
      ext x
      simp only [X₀, X₁, Finset.mem_union, Finset.mem_filter]
      cases send x <;> simp
    have hXcard_add : (X₀.card : ℝ) + (X₁.card : ℝ) = (X.card : ℝ) := by
      have h1 : X₀.card + X₁.card = X.card := by
        rw [← Finset.card_union_of_disjoint hXdisj, hXunion]
      exact_mod_cast h1
    have buildHalf : ∀ (W : Finset (Fin m → Fin 2))
        (hWsub : W ⊆ X)
        (p : Protocol (Fin m → Fin 2) (Fin m → Fin 2) O)
        (hp_ih : ∀ X' Y' I' J', IsSubcubeLikeRect γ X' Y' I' J' →
          ∃ T : SubcubeTree m O,
            T.X = X' ∧ T.Y = Y' ∧ T.I = I' ∧ T.J = J' ∧ T.Valid γ p.run ∧
            (T.leaves.map fun ℓ ↦
              (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ) *
                (spreadPotential γ ℓ.X ℓ.I + spreadPotential γ ℓ.Y ℓ.J)).sum ≤
            (X'.card : ℝ) * (Y'.card : ℝ) *
              (spreadPotential γ X' I' + spreadPotential γ Y' J' +
                (1 + Real.log 2) * (p.depth : ℝ)))
        (hrun_eq : ∀ x ∈ W, ∀ y, (Protocol.alice send p₀ p₁).run x y = p.run x y),
        ∃ cs : List (SubcubeTree m O),
          (∀ c ∈ cs, c.Valid γ (Protocol.alice send p₀ p₁).run ∧
            c.X ⊆ W ∧ c.Y = Y ∧ I ⊆ c.I ∧ c.J = J) ∧
          cs.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.X c₂.X) ∧
          (∀ x ∈ W, ∃ c ∈ cs, x ∈ c.X) ∧
          ((cs.flatMap SubcubeTree.leaves).map fun ℓ ↦
            (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ) *
              (spreadPotential γ ℓ.X ℓ.I + spreadPotential γ ℓ.Y ℓ.J)).sum ≤
          if W.Nonempty then
            (W.card : ℝ) * (Y.card : ℝ) *
              (spreadPotential γ W I + 1 + spreadPotential γ Y J +
                (1 + Real.log 2) * (p.depth : ℝ))
          else 0 := by
      intro W hWsub p hp_ih hrun_eq
      by_cases hWne : W.Nonempty
      · simp only [hWne, ↓reduceIte]
        obtain ⟨α₀, hα₀⟩ := hXfix
        have hWfix : ∃ α : Fin m → Fin 2, ∀ x ∈ W, ∀ i ∈ I, x i = α i :=
          ⟨α₀, fun x hx i hi ↦ hα₀ x (hWsub hx) i hi⟩
        obtain ⟨L, hLprop, hLpw, hLcov, hLsum, hLpot⟩ :=
          exists_greedy_dense_partition (γ := γ) I W hWne hWfix
        have hbuild : ∀ (L' : List (GreedyPiece m)),
            (∀ q ∈ L', q.P.Nonempty ∧ q.P ⊆ W ∧ Disjoint I q.Inew ∧
              (∃ α : Fin m → Fin 2, ∀ x ∈ q.P, ∀ i ∈ I ∪ q.Inew, x i = α i) ∧
              IsSpread γ (Finset.univ \ (I ∪ q.Inew)) q.P) →
            L'.Pairwise (fun q₁ q₂ ↦ Disjoint q₁.P q₂.P) →
            ∃ cs : List (SubcubeTree m O),
              (∀ c ∈ cs, c.Valid γ (Protocol.alice send p₀ p₁).run ∧
                c.X ⊆ W ∧ c.Y = Y ∧ I ⊆ c.I ∧ c.J = J ∧ ∃ q ∈ L', c.X = q.P) ∧
              cs.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.X c₂.X) ∧
              (∀ x, (∃ q ∈ L', x ∈ q.P) → ∃ c ∈ cs, x ∈ c.X) ∧
              ((cs.flatMap SubcubeTree.leaves).map fun ℓ ↦
                (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ) *
                  (spreadPotential γ ℓ.X ℓ.I + spreadPotential γ ℓ.Y ℓ.J)).sum ≤
              (L'.map fun q ↦
                (q.P.card : ℝ) * (Y.card : ℝ) *
                  (spreadPotential γ q.P (I ∪ q.Inew) + spreadPotential γ Y J +
                    (1 + Real.log 2) * (p.depth : ℝ))).sum := by
          intro L'
          induction L' with
          | nil =>
            intro _ _
            exact ⟨[], by simp, by simp, by simp, by simp⟩
          | cons q L'' ihL =>
            intro hqprop hqpw
            rw [List.pairwise_cons] at hqpw
            obtain ⟨hPne, hPsub, _, hPfix, hPsp⟩ := hqprop q (List.mem_cons_self ..)
            obtain ⟨T₀, hT₀X, hT₀Y, hT₀I, hT₀J, hT₀V, hT₀pot⟩ :=
              hp_ih q.P Y (I ∪ q.Inew) J ⟨hPne, hYne, hPfix, hYfix, hPsp, hYsp⟩
            have hT₀V' : T₀.Valid γ (Protocol.alice send p₀ p₁).run :=
              SubcubeTree.valid_congr_fun hT₀V
                (fun x hx y _ ↦ (hrun_eq x (hPsub (hT₀X ▸ hx)) y).symm)
            obtain ⟨cs'', hcs''prop, hcs''pw, hcs''cov, hcs''pot⟩ :=
              ihL (fun q' hq' ↦ hqprop q' (List.mem_cons_of_mem _ hq')) hqpw.2
            refine ⟨T₀ :: cs'', ?_, ?_, ?_, ?_⟩
            · intro c hc
              rcases List.mem_cons.1 hc with rfl | hc''
              · exact ⟨hT₀V', hT₀X.symm ▸ hPsub, hT₀Y,
                  hT₀I.symm ▸ Finset.subset_union_left, hT₀J, q, List.mem_cons_self .., hT₀X⟩
              · obtain ⟨h1, h2, h3, h4, h5, q', hq', hcX⟩ := hcs''prop c hc''
                exact ⟨h1, h2, h3, h4, h5, q', List.mem_cons_of_mem _ hq', hcX⟩
            · refine List.Pairwise.cons (fun c hc ↦ ?_) hcs''pw
              obtain ⟨q', hq', hcX⟩ := (hcs''prop c hc).2.2.2.2.2
              rw [hT₀X, hcX]
              exact hqpw.1 q' hq'
            · rintro x ⟨q', hq', hxq'⟩
              rcases List.mem_cons.1 hq' with rfl | hq''
              · exact ⟨T₀, List.mem_cons_self .., hT₀X.symm ▸ hxq'⟩
              · obtain ⟨c, hc, hxc⟩ := hcs''cov x ⟨q', hq'', hxq'⟩
                exact ⟨c, List.mem_cons_of_mem _ hc, hxc⟩
            · simp only [List.flatMap_cons, List.map_append, List.sum_append,
                List.map_cons, List.sum_cons]
              linarith
        obtain ⟨cs, hcsprop, hcspw, hcscov, hcspot⟩ := hbuild L hLprop hLpw
        refine ⟨cs, fun c hc ↦ ?_, hcspw, fun x hx ↦ hcscov x (hLcov x hx), ?_⟩
        · obtain ⟨h1, h2, h3, h4, h5, _⟩ := hcsprop c hc
          exact ⟨h1, h2, h3, h4, h5⟩
        · have hrhs_eq : (L.map fun q ↦
              (q.P.card : ℝ) * (Y.card : ℝ) *
                (spreadPotential γ q.P (I ∪ q.Inew) + spreadPotential γ Y J +
                  (1 + Real.log 2) * (p.depth : ℝ))).sum =
              (Y.card : ℝ) *
                (L.map fun q ↦ (q.P.card : ℝ) * spreadPotential γ q.P (I ∪ q.Inew)).sum +
              (Y.card : ℝ) * (spreadPotential γ Y J + (1 + Real.log 2) * (p.depth : ℝ)) *
                (L.map fun q ↦ (q.P.card : ℝ)).sum := by
            clear hLprop hLpw hLcov hLsum hLpot hcsprop hcspw hcscov hcspot
            induction L with
            | nil => simp
            | cons q L' ih =>
              simp only [List.map_cons, List.sum_cons, ih]
              ring
          rw [hrhs_eq, hLsum] at hcspot
          have hYnn : (0 : ℝ) ≤ (Y.card : ℝ) := Nat.cast_nonneg _
          have hmul := mul_le_mul_of_nonneg_left hLpot hYnn
          linarith
      · simp only [hWne, ↓reduceIte]
        exact ⟨[], by simp, by simp, fun x hx ↦ absurd ⟨x, hx⟩ hWne, by simp⟩
    obtain ⟨cs₀, hcs₀prop, hcs₀pw, hcs₀cov, hcs₀pot⟩ :=
      buildHalf X₀ (Finset.filter_subset _ _) p₀ ih₀
        (fun x hx y ↦ by simp [Protocol.run, (Finset.mem_filter.1 hx).2])
    obtain ⟨cs₁, hcs₁prop, hcs₁pw, hcs₁cov, hcs₁pot⟩ :=
      buildHalf X₁ (Finset.filter_subset _ _) p₁ ih₁
        (fun x hx y ↦ by simp [Protocol.run, (Finset.mem_filter.1 hx).2])
    refine ⟨.alice X Y I J (cs₀ ++ cs₁), rfl, rfl, rfl, rfl, ?_, ?_⟩
    · refine .alice ⟨hXne, hYne, hXfix, hYfix, hXsp, hYsp⟩ ?_ ?_ ?_ ?_
      · intro c hc
        rcases List.mem_append.1 hc with hc0 | hc1
        · exact (hcs₀prop c hc0).1
        · exact (hcs₁prop c hc1).1
      · intro c hc
        rcases List.mem_append.1 hc with hc0 | hc1
        · obtain ⟨_, h2, h3, h4, h5⟩ := hcs₀prop c hc0
          exact ⟨h2.trans (Finset.filter_subset _ _), h3, h4, h5⟩
        · obtain ⟨_, h2, h3, h4, h5⟩ := hcs₁prop c hc1
          exact ⟨h2.trans (Finset.filter_subset _ _), h3, h4, h5⟩
      · rw [List.pairwise_append]
        refine ⟨hcs₀pw, hcs₁pw, fun c₀ hc₀ c₁ hc₁ ↦ ?_⟩
        exact Disjoint.mono (hcs₀prop c₀ hc₀).2.1 (hcs₁prop c₁ hc₁).2.1 hXdisj
      · intro x hx
        rw [← hXunion, Finset.mem_union] at hx
        rcases hx with hx0 | hx1
        · obtain ⟨c, hc, hxc⟩ := hcs₀cov x hx0
          exact ⟨c, List.mem_append_left _ hc, hxc⟩
        · obtain ⟨c, hc, hxc⟩ := hcs₁cov x hx1
          exact ⟨c, List.mem_append_right _ hc, hxc⟩
    · rw [SubcubeTree.leaves_alice, List.flatMap_append, List.map_append, List.sum_append]
      have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have h1log_nn : (0 : ℝ) ≤ 1 + Real.log 2 := by linarith
      have hd₀ : (p₀.depth : ℝ) + 1 ≤ ((Protocol.alice send p₀ p₁).depth : ℝ) := by
        simp only [Protocol.depth]; exact_mod_cast Nat.succ_le_succ (le_max_left _ _)
      have hd₁ : (p₁.depth : ℝ) + 1 ≤ ((Protocol.alice send p₀ p₁).depth : ℝ) := by
        simp only [Protocol.depth]; exact_mod_cast Nat.succ_le_succ (le_max_right _ _)
      have hYnn : (0 : ℝ) ≤ (Y.card : ℝ) := Nat.cast_nonneg _
      by_cases h0 : X₀.Nonempty <;> by_cases h1 : X₁.Nonempty
      · simp only [h0, h1, ↓reduceIte] at hcs₀pot hcs₁pot
        have ha : (0 : ℝ) < (X₀.card : ℝ) := Nat.cast_pos.2 (Finset.Nonempty.card_pos h0)
        have hb : (0 : ℝ) < (X₁.card : ℝ) := Nat.cast_pos.2 (Finset.Nonempty.card_pos h1)
        have hbin := binary_split_log_le ha hb
        rw [hXcard_add] at hbin
        have hpot_diff : (X₀.card : ℝ) * spreadPotential γ X₀ I +
            (X₁.card : ℝ) * spreadPotential γ X₁ I -
            (X.card : ℝ) * spreadPotential γ X I =
            (X₀.card : ℝ) * (Real.log (X.card : ℝ) - Real.log (X₀.card : ℝ)) +
            (X₁.card : ℝ) * (Real.log (X.card : ℝ) - Real.log (X₁.card : ℝ)) := by
          simp only [spreadPotential]
          linear_combination
            ((m : ℝ) * Real.log 2 - γ * Real.log 2 * (I.card : ℝ) - Real.log (X.card : ℝ)) *
              hXcard_add
        have hpot_le : (X₀.card : ℝ) * spreadPotential γ X₀ I +
            (X₁.card : ℝ) * spreadPotential γ X₁ I ≤
            (X.card : ℝ) * (spreadPotential γ X I + Real.log 2) := by linarith
        have hbound0 : (X₀.card : ℝ) * (Y.card : ℝ) *
            ((1 + Real.log 2) * (p₀.depth : ℝ)) ≤
            (X₀.card : ℝ) * (Y.card : ℝ) *
              ((1 + Real.log 2) * (((Protocol.alice send p₀ p₁).depth : ℝ) - 1)) := by
          have h1' : (1 + Real.log 2) * (p₀.depth : ℝ) ≤
              (1 + Real.log 2) * (((Protocol.alice send p₀ p₁).depth : ℝ) - 1) := by nlinarith
          exact mul_le_mul_of_nonneg_left h1' (mul_nonneg ha.le hYnn)
        have hbound1 : (X₁.card : ℝ) * (Y.card : ℝ) *
            ((1 + Real.log 2) * (p₁.depth : ℝ)) ≤
            (X₁.card : ℝ) * (Y.card : ℝ) *
              ((1 + Real.log 2) * (((Protocol.alice send p₀ p₁).depth : ℝ) - 1)) := by
          have h1' : (1 + Real.log 2) * (p₁.depth : ℝ) ≤
              (1 + Real.log 2) * (((Protocol.alice send p₀ p₁).depth : ℝ) - 1) := by nlinarith
          exact mul_le_mul_of_nonneg_left h1' (mul_nonneg hb.le hYnn)
        have hYpot : (Y.card : ℝ) *
            ((X₀.card : ℝ) * spreadPotential γ X₀ I + (X₁.card : ℝ) * spreadPotential γ X₁ I) ≤
            (Y.card : ℝ) * ((X.card : ℝ) * (spreadPotential γ X I + Real.log 2)) :=
          mul_le_mul_of_nonneg_left hpot_le hYnn
        have hrest :
            (X₀.card : ℝ) * (Y.card : ℝ) *
              (1 + spreadPotential γ Y J +
                (1 + Real.log 2) * (((Protocol.alice send p₀ p₁).depth : ℝ) - 1)) +
            (X₁.card : ℝ) * (Y.card : ℝ) *
              (1 + spreadPotential γ Y J +
                (1 + Real.log 2) * (((Protocol.alice send p₀ p₁).depth : ℝ) - 1)) =
            (X.card : ℝ) * (Y.card : ℝ) *
              (1 + spreadPotential γ Y J +
                (1 + Real.log 2) * (((Protocol.alice send p₀ p₁).depth : ℝ) - 1)) := by
          linear_combination
            (Y.card : ℝ) * (1 + spreadPotential γ Y J +
              (1 + Real.log 2) * (((Protocol.alice send p₀ p₁).depth : ℝ) - 1)) * hXcard_add
        linarith
      · simp only [h0, h1, ↓reduceIte] at hcs₀pot hcs₁pot
        have hX₁e : X₁ = ∅ := Finset.not_nonempty_iff_eq_empty.1 h1
        have hX₀eq : X₀ = X := by rw [← hXunion, hX₁e, Finset.union_empty]
        rw [hX₀eq] at hcs₀pot
        have hXnn : (0 : ℝ) ≤ (X.card : ℝ) := Nat.cast_nonneg _
        have hbound0 : (X.card : ℝ) * (Y.card : ℝ) *
            (1 + (1 + Real.log 2) * (p₀.depth : ℝ)) ≤
            (X.card : ℝ) * (Y.card : ℝ) *
              ((1 + Real.log 2) * ((Protocol.alice send p₀ p₁).depth : ℝ)) := by
          have h1' : 1 + (1 + Real.log 2) * (p₀.depth : ℝ) ≤
              (1 + Real.log 2) * ((Protocol.alice send p₀ p₁).depth : ℝ) := by nlinarith
          exact mul_le_mul_of_nonneg_left h1' (mul_nonneg hXnn hYnn)
        linarith
      · simp only [h0, h1, ↓reduceIte] at hcs₀pot hcs₁pot
        have hX₀e : X₀ = ∅ := Finset.not_nonempty_iff_eq_empty.1 h0
        have hX₁eq : X₁ = X := by rw [← hXunion, hX₀e, Finset.empty_union]
        rw [hX₁eq] at hcs₁pot
        have hXnn : (0 : ℝ) ≤ (X.card : ℝ) := Nat.cast_nonneg _
        have hbound1 : (X.card : ℝ) * (Y.card : ℝ) *
            (1 + (1 + Real.log 2) * (p₁.depth : ℝ)) ≤
            (X.card : ℝ) * (Y.card : ℝ) *
              ((1 + Real.log 2) * ((Protocol.alice send p₀ p₁).depth : ℝ)) := by
          have h1' : 1 + (1 + Real.log 2) * (p₁.depth : ℝ) ≤
              (1 + Real.log 2) * ((Protocol.alice send p₀ p₁).depth : ℝ) := by nlinarith
          exact mul_le_mul_of_nonneg_left h1' (mul_nonneg hXnn hYnn)
        linarith
      · exfalso
        have hX₀e : X₀ = ∅ := Finset.not_nonempty_iff_eq_empty.1 h0
        have hX₁e : X₁ = ∅ := Finset.not_nonempty_iff_eq_empty.1 h1
        rw [← hXunion, hX₀e, hX₁e, Finset.union_empty] at hXne
        exact hXne.ne_empty rfl
  | bob send p₀ p₁ ih₀ ih₁ =>
    intro X Y I J hrect
    obtain ⟨hXne, hYne, hXfix, hYfix, hXsp, hYsp⟩ := hrect
    let Y₀ := Y.filter fun y ↦ send y = false
    let Y₁ := Y.filter fun y ↦ send y = true
    have hYdisj : Disjoint Y₀ Y₁ := by
      rw [Finset.disjoint_filter]; intro y _ h0 h1; rw [h0] at h1; cases h1
    have hYunion : Y₀ ∪ Y₁ = Y := by
      ext y
      simp only [Y₀, Y₁, Finset.mem_union, Finset.mem_filter]
      cases send y <;> simp
    have hYcard_add : (Y₀.card : ℝ) + (Y₁.card : ℝ) = (Y.card : ℝ) := by
      have h1 : Y₀.card + Y₁.card = Y.card := by
        rw [← Finset.card_union_of_disjoint hYdisj, hYunion]
      exact_mod_cast h1
    have buildHalf : ∀ (W : Finset (Fin m → Fin 2))
        (hWsub : W ⊆ Y)
        (p : Protocol (Fin m → Fin 2) (Fin m → Fin 2) O)
        (hp_ih : ∀ X' Y' I' J', IsSubcubeLikeRect γ X' Y' I' J' →
          ∃ T : SubcubeTree m O,
            T.X = X' ∧ T.Y = Y' ∧ T.I = I' ∧ T.J = J' ∧ T.Valid γ p.run ∧
            (T.leaves.map fun ℓ ↦
              (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ) *
                (spreadPotential γ ℓ.X ℓ.I + spreadPotential γ ℓ.Y ℓ.J)).sum ≤
            (X'.card : ℝ) * (Y'.card : ℝ) *
              (spreadPotential γ X' I' + spreadPotential γ Y' J' +
                (1 + Real.log 2) * (p.depth : ℝ)))
        (hrun_eq : ∀ x, ∀ y ∈ W, (Protocol.bob send p₀ p₁).run x y = p.run x y),
        ∃ cs : List (SubcubeTree m O),
          (∀ c ∈ cs, c.Valid γ (Protocol.bob send p₀ p₁).run ∧
            c.X = X ∧ c.Y ⊆ W ∧ c.I = I ∧ J ⊆ c.J) ∧
          cs.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.Y c₂.Y) ∧
          (∀ y ∈ W, ∃ c ∈ cs, y ∈ c.Y) ∧
          ((cs.flatMap SubcubeTree.leaves).map fun ℓ ↦
            (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ) *
              (spreadPotential γ ℓ.X ℓ.I + spreadPotential γ ℓ.Y ℓ.J)).sum ≤
          if W.Nonempty then
            (X.card : ℝ) * (W.card : ℝ) *
              (spreadPotential γ X I + spreadPotential γ W J + 1 +
                (1 + Real.log 2) * (p.depth : ℝ))
          else 0 := by
      intro W hWsub p hp_ih hrun_eq
      by_cases hWne : W.Nonempty
      · simp only [hWne, ↓reduceIte]
        obtain ⟨β₀, hβ₀⟩ := hYfix
        have hWfix : ∃ β : Fin m → Fin 2, ∀ y ∈ W, ∀ j ∈ J, y j = β j :=
          ⟨β₀, fun y hy j hj ↦ hβ₀ y (hWsub hy) j hj⟩
        obtain ⟨L, hLprop, hLpw, hLcov, hLsum, hLpot⟩ :=
          exists_greedy_dense_partition (γ := γ) J W hWne hWfix
        have hbuild : ∀ (L' : List (GreedyPiece m)),
            (∀ q ∈ L', q.P.Nonempty ∧ q.P ⊆ W ∧ Disjoint J q.Inew ∧
              (∃ β : Fin m → Fin 2, ∀ y ∈ q.P, ∀ j ∈ J ∪ q.Inew, y j = β j) ∧
              IsSpread γ (Finset.univ \ (J ∪ q.Inew)) q.P) →
            L'.Pairwise (fun q₁ q₂ ↦ Disjoint q₁.P q₂.P) →
            ∃ cs : List (SubcubeTree m O),
              (∀ c ∈ cs, c.Valid γ (Protocol.bob send p₀ p₁).run ∧
                c.X = X ∧ c.Y ⊆ W ∧ c.I = I ∧ J ⊆ c.J ∧ ∃ q ∈ L', c.Y = q.P) ∧
              cs.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.Y c₂.Y) ∧
              (∀ y, (∃ q ∈ L', y ∈ q.P) → ∃ c ∈ cs, y ∈ c.Y) ∧
              ((cs.flatMap SubcubeTree.leaves).map fun ℓ ↦
                (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ) *
                  (spreadPotential γ ℓ.X ℓ.I + spreadPotential γ ℓ.Y ℓ.J)).sum ≤
              (L'.map fun q ↦
                (X.card : ℝ) * (q.P.card : ℝ) *
                  (spreadPotential γ X I + spreadPotential γ q.P (J ∪ q.Inew) +
                    (1 + Real.log 2) * (p.depth : ℝ))).sum := by
          intro L'
          induction L' with
          | nil =>
            intro _ _
            exact ⟨[], by simp, by simp, by simp, by simp⟩
          | cons q L'' ihL =>
            intro hqprop hqpw
            rw [List.pairwise_cons] at hqpw
            obtain ⟨hPne, hPsub, _, hPfix, hPsp⟩ := hqprop q (List.mem_cons_self ..)
            obtain ⟨T₀, hT₀X, hT₀Y, hT₀I, hT₀J, hT₀V, hT₀pot⟩ :=
              hp_ih X q.P I (J ∪ q.Inew) ⟨hXne, hPne, hXfix, hPfix, hXsp, hPsp⟩
            have hT₀V' : T₀.Valid γ (Protocol.bob send p₀ p₁).run :=
              SubcubeTree.valid_congr_fun hT₀V
                (fun x _ y hy ↦ (hrun_eq x y (hPsub (hT₀Y ▸ hy))).symm)
            obtain ⟨cs'', hcs''prop, hcs''pw, hcs''cov, hcs''pot⟩ :=
              ihL (fun q' hq' ↦ hqprop q' (List.mem_cons_of_mem _ hq')) hqpw.2
            refine ⟨T₀ :: cs'', ?_, ?_, ?_, ?_⟩
            · intro c hc
              rcases List.mem_cons.1 hc with rfl | hc''
              · exact ⟨hT₀V', hT₀X, hT₀Y.symm ▸ hPsub, hT₀I,
                  hT₀J.symm ▸ Finset.subset_union_left, q, List.mem_cons_self .., hT₀Y⟩
              · obtain ⟨h1, h2, h3, h4, h5, q', hq', hcY⟩ := hcs''prop c hc''
                exact ⟨h1, h2, h3, h4, h5, q', List.mem_cons_of_mem _ hq', hcY⟩
            · refine List.Pairwise.cons (fun c hc ↦ ?_) hcs''pw
              obtain ⟨q', hq', hcY⟩ := (hcs''prop c hc).2.2.2.2.2
              rw [hT₀Y, hcY]
              exact hqpw.1 q' hq'
            · rintro y ⟨q', hq', hyq'⟩
              rcases List.mem_cons.1 hq' with rfl | hq''
              · exact ⟨T₀, List.mem_cons_self .., hT₀Y.symm ▸ hyq'⟩
              · obtain ⟨c, hc, hyc⟩ := hcs''cov y ⟨q', hq'', hyq'⟩
                exact ⟨c, List.mem_cons_of_mem _ hc, hyc⟩
            · simp only [List.flatMap_cons, List.map_append, List.sum_append,
                List.map_cons, List.sum_cons]
              linarith
        obtain ⟨cs, hcsprop, hcspw, hcscov, hcspot⟩ := hbuild L hLprop hLpw
        refine ⟨cs, fun c hc ↦ ?_, hcspw, fun y hy ↦ hcscov y (hLcov y hy), ?_⟩
        · obtain ⟨h1, h2, h3, h4, h5, _⟩ := hcsprop c hc
          exact ⟨h1, h2, h3, h4, h5⟩
        · have hrhs_eq : (L.map fun q ↦
              (X.card : ℝ) * (q.P.card : ℝ) *
                (spreadPotential γ X I + spreadPotential γ q.P (J ∪ q.Inew) +
                  (1 + Real.log 2) * (p.depth : ℝ))).sum =
              (X.card : ℝ) *
                (L.map fun q ↦ (q.P.card : ℝ) * spreadPotential γ q.P (J ∪ q.Inew)).sum +
              (X.card : ℝ) * (spreadPotential γ X I + (1 + Real.log 2) * (p.depth : ℝ)) *
                (L.map fun q ↦ (q.P.card : ℝ)).sum := by
            clear hLprop hLpw hLcov hLsum hLpot hcsprop hcspw hcscov hcspot
            induction L with
            | nil => simp
            | cons q L' ih =>
              simp only [List.map_cons, List.sum_cons, ih]
              ring
          rw [hrhs_eq, hLsum] at hcspot
          have hXnn : (0 : ℝ) ≤ (X.card : ℝ) := Nat.cast_nonneg _
          have hmul := mul_le_mul_of_nonneg_left hLpot hXnn
          linarith
      · simp only [hWne, ↓reduceIte]
        exact ⟨[], by simp, by simp, fun y hy ↦ absurd ⟨y, hy⟩ hWne, by simp⟩
    obtain ⟨cs₀, hcs₀prop, hcs₀pw, hcs₀cov, hcs₀pot⟩ :=
      buildHalf Y₀ (Finset.filter_subset _ _) p₀ ih₀
        (fun x y hy ↦ by simp [Protocol.run, (Finset.mem_filter.1 hy).2])
    obtain ⟨cs₁, hcs₁prop, hcs₁pw, hcs₁cov, hcs₁pot⟩ :=
      buildHalf Y₁ (Finset.filter_subset _ _) p₁ ih₁
        (fun x y hy ↦ by simp [Protocol.run, (Finset.mem_filter.1 hy).2])
    refine ⟨.bob X Y I J (cs₀ ++ cs₁), rfl, rfl, rfl, rfl, ?_, ?_⟩
    · refine .bob ⟨hXne, hYne, hXfix, hYfix, hXsp, hYsp⟩ ?_ ?_ ?_ ?_
      · intro c hc
        rcases List.mem_append.1 hc with hc0 | hc1
        · exact (hcs₀prop c hc0).1
        · exact (hcs₁prop c hc1).1
      · intro c hc
        rcases List.mem_append.1 hc with hc0 | hc1
        · obtain ⟨_, h2, h3, h4, h5⟩ := hcs₀prop c hc0
          exact ⟨h2, h3.trans (Finset.filter_subset _ _), h4, h5⟩
        · obtain ⟨_, h2, h3, h4, h5⟩ := hcs₁prop c hc1
          exact ⟨h2, h3.trans (Finset.filter_subset _ _), h4, h5⟩
      · rw [List.pairwise_append]
        refine ⟨hcs₀pw, hcs₁pw, fun c₀ hc₀ c₁ hc₁ ↦ ?_⟩
        exact Disjoint.mono (hcs₀prop c₀ hc₀).2.2.1 (hcs₁prop c₁ hc₁).2.2.1 hYdisj
      · intro y hy
        rw [← hYunion, Finset.mem_union] at hy
        rcases hy with hy0 | hy1
        · obtain ⟨c, hc, hyc⟩ := hcs₀cov y hy0
          exact ⟨c, List.mem_append_left _ hc, hyc⟩
        · obtain ⟨c, hc, hyc⟩ := hcs₁cov y hy1
          exact ⟨c, List.mem_append_right _ hc, hyc⟩
    · rw [SubcubeTree.leaves_bob, List.flatMap_append, List.map_append, List.sum_append]
      have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have h1log_nn : (0 : ℝ) ≤ 1 + Real.log 2 := by linarith
      have hd₀ : (p₀.depth : ℝ) + 1 ≤ ((Protocol.bob send p₀ p₁).depth : ℝ) := by
        simp only [Protocol.depth]; exact_mod_cast Nat.succ_le_succ (le_max_left _ _)
      have hd₁ : (p₁.depth : ℝ) + 1 ≤ ((Protocol.bob send p₀ p₁).depth : ℝ) := by
        simp only [Protocol.depth]; exact_mod_cast Nat.succ_le_succ (le_max_right _ _)
      have hXnn : (0 : ℝ) ≤ (X.card : ℝ) := Nat.cast_nonneg _
      by_cases h0 : Y₀.Nonempty <;> by_cases h1 : Y₁.Nonempty
      · simp only [h0, h1, ↓reduceIte] at hcs₀pot hcs₁pot
        have ha : (0 : ℝ) < (Y₀.card : ℝ) := Nat.cast_pos.2 (Finset.Nonempty.card_pos h0)
        have hb : (0 : ℝ) < (Y₁.card : ℝ) := Nat.cast_pos.2 (Finset.Nonempty.card_pos h1)
        have hbin := binary_split_log_le ha hb
        rw [hYcard_add] at hbin
        have hpot_diff : (Y₀.card : ℝ) * spreadPotential γ Y₀ J +
            (Y₁.card : ℝ) * spreadPotential γ Y₁ J -
            (Y.card : ℝ) * spreadPotential γ Y J =
            (Y₀.card : ℝ) * (Real.log (Y.card : ℝ) - Real.log (Y₀.card : ℝ)) +
            (Y₁.card : ℝ) * (Real.log (Y.card : ℝ) - Real.log (Y₁.card : ℝ)) := by
          simp only [spreadPotential]
          linear_combination
            ((m : ℝ) * Real.log 2 - γ * Real.log 2 * (J.card : ℝ) - Real.log (Y.card : ℝ)) *
              hYcard_add
        have hpot_le : (Y₀.card : ℝ) * spreadPotential γ Y₀ J +
            (Y₁.card : ℝ) * spreadPotential γ Y₁ J ≤
            (Y.card : ℝ) * (spreadPotential γ Y J + Real.log 2) := by linarith
        have hbound0 : (X.card : ℝ) * (Y₀.card : ℝ) *
            ((1 + Real.log 2) * (p₀.depth : ℝ)) ≤
            (X.card : ℝ) * (Y₀.card : ℝ) *
              ((1 + Real.log 2) * (((Protocol.bob send p₀ p₁).depth : ℝ) - 1)) := by
          have h1' : (1 + Real.log 2) * (p₀.depth : ℝ) ≤
              (1 + Real.log 2) * (((Protocol.bob send p₀ p₁).depth : ℝ) - 1) := by nlinarith
          exact mul_le_mul_of_nonneg_left h1' (mul_nonneg hXnn ha.le)
        have hbound1 : (X.card : ℝ) * (Y₁.card : ℝ) *
            ((1 + Real.log 2) * (p₁.depth : ℝ)) ≤
            (X.card : ℝ) * (Y₁.card : ℝ) *
              ((1 + Real.log 2) * (((Protocol.bob send p₀ p₁).depth : ℝ) - 1)) := by
          have h1' : (1 + Real.log 2) * (p₁.depth : ℝ) ≤
              (1 + Real.log 2) * (((Protocol.bob send p₀ p₁).depth : ℝ) - 1) := by nlinarith
          exact mul_le_mul_of_nonneg_left h1' (mul_nonneg hXnn hb.le)
        have hXpot : (X.card : ℝ) *
            ((Y₀.card : ℝ) * spreadPotential γ Y₀ J + (Y₁.card : ℝ) * spreadPotential γ Y₁ J) ≤
            (X.card : ℝ) * ((Y.card : ℝ) * (spreadPotential γ Y J + Real.log 2)) :=
          mul_le_mul_of_nonneg_left hpot_le hXnn
        have hrest :
            (X.card : ℝ) * (Y₀.card : ℝ) *
              (spreadPotential γ X I + 1 +
                (1 + Real.log 2) * (((Protocol.bob send p₀ p₁).depth : ℝ) - 1)) +
            (X.card : ℝ) * (Y₁.card : ℝ) *
              (spreadPotential γ X I + 1 +
                (1 + Real.log 2) * (((Protocol.bob send p₀ p₁).depth : ℝ) - 1)) =
            (X.card : ℝ) * (Y.card : ℝ) *
              (spreadPotential γ X I + 1 +
                (1 + Real.log 2) * (((Protocol.bob send p₀ p₁).depth : ℝ) - 1)) := by
          linear_combination
            (X.card : ℝ) * (spreadPotential γ X I + 1 +
              (1 + Real.log 2) * (((Protocol.bob send p₀ p₁).depth : ℝ) - 1)) * hYcard_add
        linarith
      · simp only [h0, h1, ↓reduceIte] at hcs₀pot hcs₁pot
        have hY₁e : Y₁ = ∅ := Finset.not_nonempty_iff_eq_empty.1 h1
        have hY₀eq : Y₀ = Y := by rw [← hYunion, hY₁e, Finset.union_empty]
        rw [hY₀eq] at hcs₀pot
        have hYnn : (0 : ℝ) ≤ (Y.card : ℝ) := Nat.cast_nonneg _
        have hbound0 : (X.card : ℝ) * (Y.card : ℝ) *
            (1 + (1 + Real.log 2) * (p₀.depth : ℝ)) ≤
            (X.card : ℝ) * (Y.card : ℝ) *
              ((1 + Real.log 2) * ((Protocol.bob send p₀ p₁).depth : ℝ)) := by
          have h1' : 1 + (1 + Real.log 2) * (p₀.depth : ℝ) ≤
              (1 + Real.log 2) * ((Protocol.bob send p₀ p₁).depth : ℝ) := by nlinarith
          exact mul_le_mul_of_nonneg_left h1' (mul_nonneg hXnn hYnn)
        linarith
      · simp only [h0, h1, ↓reduceIte] at hcs₀pot hcs₁pot
        have hY₀e : Y₀ = ∅ := Finset.not_nonempty_iff_eq_empty.1 h0
        have hY₁eq : Y₁ = Y := by rw [← hYunion, hY₀e, Finset.empty_union]
        rw [hY₁eq] at hcs₁pot
        have hYnn : (0 : ℝ) ≤ (Y.card : ℝ) := Nat.cast_nonneg _
        have hbound1 : (X.card : ℝ) * (Y.card : ℝ) *
            (1 + (1 + Real.log 2) * (p₁.depth : ℝ)) ≤
            (X.card : ℝ) * (Y.card : ℝ) *
              ((1 + Real.log 2) * ((Protocol.bob send p₀ p₁).depth : ℝ)) := by
          have h1' : 1 + (1 + Real.log 2) * (p₁.depth : ℝ) ≤
              (1 + Real.log 2) * ((Protocol.bob send p₀ p₁).depth : ℝ) := by nlinarith
          exact mul_le_mul_of_nonneg_left h1' (mul_nonneg hXnn hYnn)
        linarith
      · exfalso
        have hY₀e : Y₀ = ∅ := Finset.not_nonempty_iff_eq_empty.1 h0
        have hY₁e : Y₁ = ∅ := Finset.not_nonempty_iff_eq_empty.1 h1
        rw [← hYunion, hY₀e, hY₁e, Finset.union_empty] at hYne
        exact hYne.ne_empty rfl

/-- Elementary bound: `1 / 2 < Real.log 2`, hence `1 + Real.log 2 ≤ 3 * Real.log 2`. -/
private theorem one_add_log_two_le_three_log_two : 1 + Real.log 2 ≤ 3 * Real.log 2 := by
  have h1 : (1 : ℝ) < 2 * Real.log 2 := by
    rw [← Real.log_exp 1, show (2 : ℝ) * Real.log 2 = Real.log (2 ^ 2) by
      rw [Real.log_pow]; norm_num]
    apply Real.log_lt_log (Real.exp_pos 1)
    have he := Real.exp_one_lt_d9
    norm_num at he ⊢
    linarith
  linarith

/-- **Expected fixed-coordinate cost of exact `γ`-subcube-like cleanup**:
for any deterministic communication protocol `Π` on `(Fin m → Fin 2) × (Fin m → Fin 2)` and any
`γ < 1`, there exists a valid `γ`-subcube-like partition tree `T` computing `Π.run` everywhere on
`univ × univ` whose expected total number of fixed coordinates `|I_ℓ| + |J_ℓ|` under the uniform
distribution is at most `3 * Π.depth / (1 - γ)`. -/
theorem exists_subcubeTree_expected_cost {m : ℕ} {O : Type*} {γ : ℝ} (hγ : γ < 1)
    (P : Protocol (Fin m → Fin 2) (Fin m → Fin 2) O) :
    ∃ T : SubcubeTree m O,
      T.X = Finset.univ ∧ T.Y = Finset.univ ∧ T.I = ∅ ∧ T.J = ∅ ∧ T.Valid γ P.run ∧
      (T.leaves.map fun ℓ ↦
        (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ) * ((ℓ.I.card : ℝ) + (ℓ.J.card : ℝ))).sum ≤
      ((2 : ℝ) ^ m) ^ 2 * (3 * (P.depth : ℝ) / (1 - γ)) := by
  have hτ_le : (2 : ℝ) ^ γ ≤ (2 : ℝ) := by
    calc (2 : ℝ) ^ γ ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ.le
      _ = 2 := Real.rpow_one 2
  have hrect : IsSubcubeLikeRect γ (Finset.univ : Finset (Fin m → Fin 2)) Finset.univ ∅ ∅ := by
    refine ⟨Finset.univ_nonempty, Finset.univ_nonempty,
      ⟨fun _ ↦ 0, fun _ _ _ hi ↦ absurd hi (Finset.notMem_empty _)⟩,
      ⟨fun _ ↦ 0, fun _ _ _ hj ↦ absurd hj (Finset.notMem_empty _)⟩,
      isDense_univ (by positivity) hτ_le _,
      isDense_univ (by positivity) hτ_le _⟩
  obtain ⟨T, hTX, hTY, hTI, hTJ, hTV, hTpot⟩ :=
    exists_subcubeTree_of_protocol_rect P Finset.univ Finset.univ ∅ ∅ hrect
  refine ⟨T, hTX, hTY, hTI, hTJ, hTV, ?_⟩
  have hcard_u : ((Finset.univ : Finset (Fin m → Fin 2)).card : ℝ) = (2 : ℝ) ^ m := by
    have h1 : (Finset.univ : Finset (Fin m → Fin 2)).card = 2 ^ m := by simp [Fintype.card_pi]
    exact_mod_cast h1
  rw [spreadPotential_univ_empty, zero_add, zero_add, hcard_u] at hTpot
  have hlow : (1 - γ) * Real.log 2 *
      (T.leaves.map fun ℓ ↦
        (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ) * ((ℓ.I.card : ℝ) + (ℓ.J.card : ℝ))).sum ≤
      (T.leaves.map fun ℓ ↦
        (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ) *
          (spreadPotential γ ℓ.X ℓ.I + spreadPotential γ ℓ.Y ℓ.J)).sum := by
    have hfor : ∀ ℓ ∈ T.leaves,
        (1 - γ) * Real.log 2 *
          ((ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ) * ((ℓ.I.card : ℝ) + (ℓ.J.card : ℝ))) ≤
        (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ) *
          (spreadPotential γ ℓ.X ℓ.I + spreadPotential γ ℓ.Y ℓ.J) := by
      intro ℓ hℓ
      obtain ⟨hXne, hYne, hXfix, hYfix, _, _⟩ := (SubcubeTree.valid_leaf_props hTV ℓ hℓ).1
      have h1 := spreadPotential_ge_fixed (γ := γ) hXne hXfix
      have h2 := spreadPotential_ge_fixed (γ := γ) hYne hYfix
      have hXY : (0 : ℝ) ≤ (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ) := by positivity
      nlinarith
    have hsum_mul : ∀ (L : List (SubcubeLeaf m O)),
        (∀ ℓ ∈ L, (1 - γ) * Real.log 2 *
          ((ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ) * ((ℓ.I.card : ℝ) + (ℓ.J.card : ℝ))) ≤
          (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ) *
            (spreadPotential γ ℓ.X ℓ.I + spreadPotential γ ℓ.Y ℓ.J)) →
        (1 - γ) * Real.log 2 *
          (L.map fun ℓ ↦
            (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ) * ((ℓ.I.card : ℝ) + (ℓ.J.card : ℝ))).sum ≤
        (L.map fun ℓ ↦
          (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ) *
            (spreadPotential γ ℓ.X ℓ.I + spreadPotential γ ℓ.Y ℓ.J)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons ℓ L' ih =>
        intro h
        simp only [List.map_cons, List.sum_cons]
        rw [mul_add]
        exact add_le_add (h ℓ (List.mem_cons_self ..))
          (ih (fun ℓ' hℓ' ↦ h ℓ' (List.mem_cons_of_mem _ hℓ')))
    exact hsum_mul T.leaves hfor
  have hpos : (0 : ℝ) < (1 - γ) * Real.log 2 :=
    mul_pos (by linarith) (Real.log_pos (by norm_num))
  have h1γ_pos : (0 : ℝ) < 1 - γ := by linarith
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h3 := one_add_log_two_le_three_log_two
  have hcomb : (1 - γ) * Real.log 2 *
      (T.leaves.map fun ℓ ↦
        (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ) * ((ℓ.I.card : ℝ) + (ℓ.J.card : ℝ))).sum ≤
      ((2 : ℝ) ^ m) ^ 2 * (3 * Real.log 2 * (P.depth : ℝ)) := by
    have h2 : (2 : ℝ) ^ m * (2 : ℝ) ^ m * ((1 + Real.log 2) * (P.depth : ℝ)) ≤
        ((2 : ℝ) ^ m) ^ 2 * (3 * Real.log 2 * (P.depth : ℝ)) := by
      rw [sq]
      have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ m * (P.depth : ℝ) := by positivity
      nlinarith
    exact (hlow.trans hTpot).trans h2
  have hgoal : (1 - γ) * Real.log 2 *
      (((2 : ℝ) ^ m) ^ 2 * (3 * (P.depth : ℝ) / (1 - γ))) =
      ((2 : ℝ) ^ m) ^ 2 * (3 * Real.log 2 * (P.depth : ℝ)) := by
    field_simp [h1γ_pos.ne']
  rw [← hgoal] at hcomb
  exact le_of_mul_le_mul_left hcomb hpos

/-- **Subcube-like cleanup theorem**:
For any deterministic communication protocol `P` on `(Fin m → Fin 2) × (Fin m → Fin 2)`, any
`γ < 1`, any error budget `ε > 0`, and any cost threshold `d : ℕ` with
`3 * P.depth ≤ (1 - γ) * ε * d`, there exists a valid `γ`-subcube-like partition tree `T`
computing `P.run` everywhere such that the fraction of inputs `(x, y)` reaching a leaf with
`|I_ℓ| + |J_ℓ| > d` is at most `ε`. -/
theorem exists_subcubeTree_tail_bound {m : ℕ} {O : Type*} {γ ε : ℝ} (hγ : γ < 1) (hε : 0 < ε)
    (P : Protocol (Fin m → Fin 2) (Fin m → Fin 2) O) {d : ℕ}
    (hd : 3 * (P.depth : ℝ) ≤ (1 - γ) * ε * (d : ℝ)) :
    ∃ T : SubcubeTree m O,
      T.X = Finset.univ ∧ T.Y = Finset.univ ∧ T.I = ∅ ∧ T.J = ∅ ∧ T.Valid γ P.run ∧
      ((T.leaves.filter fun ℓ ↦ d < ℓ.I.card + ℓ.J.card).map fun ℓ ↦
        (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ)).sum ≤ ε * ((2 : ℝ) ^ m) ^ 2 := by
  obtain ⟨T, hTX, hTY, hTI, hTJ, hTV, hexp⟩ := exists_subcubeTree_expected_cost hγ P
  refine ⟨T, hTX, hTY, hTI, hTJ, hTV, ?_⟩
  by_cases hd0 : d = 0
  · subst hd0
    have hP0 : P.depth = 0 := by
      simp only [Nat.cast_zero, mul_zero] at hd
      have : (P.depth : ℝ) ≤ 0 := by linarith
      exact Nat.eq_zero_of_le_zero (by exact_mod_cast this)
    have hsum0 : (T.leaves.map fun ℓ ↦
        (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ) * ((ℓ.I.card : ℝ) + (ℓ.J.card : ℝ))).sum ≤ 0 := by
      simpa [hP0] using hexp
    have hfilt0 : ((T.leaves.filter fun ℓ ↦ 0 < ℓ.I.card + ℓ.J.card).map fun ℓ ↦
        (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ)).sum ≤ 0 := by
      have hle : ∀ (L : List (SubcubeLeaf m O)),
          ((L.filter fun ℓ ↦ 0 < ℓ.I.card + ℓ.J.card).map fun ℓ ↦
            (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ)).sum ≤
          (L.map fun ℓ ↦
            (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ) * ((ℓ.I.card : ℝ) + (ℓ.J.card : ℝ))).sum := by
        intro L
        induction L with
        | nil => simp
        | cons ℓ L' ih =>
          simp only [List.filter_cons, List.map_cons, List.sum_cons]
          by_cases hgt : 0 < ℓ.I.card + ℓ.J.card
          · simp only [decide_eq_true hgt, ↓reduceIte, List.map_cons, List.sum_cons]
            have h1 : (1 : ℝ) ≤ (ℓ.I.card : ℝ) + (ℓ.J.card : ℝ) := by exact_mod_cast hgt
            have hXY : (0 : ℝ) ≤ (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ) := by positivity
            nlinarith
          · simp only [decide_eq_false hgt, Bool.false_eq_true, ↓reduceIte]
            have hnn : (0 : ℝ) ≤ (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ) *
                ((ℓ.I.card : ℝ) + (ℓ.J.card : ℝ)) := by positivity
            linarith
      exact (hle T.leaves).trans hsum0
    have hrhs_nn : (0 : ℝ) ≤ ε * ((2 : ℝ) ^ m) ^ 2 := by positivity
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd0)
  have hmarkov : (d : ℝ) * ((T.leaves.filter fun ℓ ↦ d < ℓ.I.card + ℓ.J.card).map fun ℓ ↦
        (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ)).sum ≤
      (T.leaves.map fun ℓ ↦
        (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ) * ((ℓ.I.card : ℝ) + (ℓ.J.card : ℝ))).sum := by
    induction T.leaves with
    | nil => simp
    | cons ℓ L' ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      by_cases hgt : d < ℓ.I.card + ℓ.J.card
      · simp only [decide_eq_true hgt, ↓reduceIte, List.map_cons, List.sum_cons]
        rw [mul_add]
        have hlt : (d : ℝ) ≤ (ℓ.I.card : ℝ) + (ℓ.J.card : ℝ) := by exact_mod_cast hgt.le
        have hXY : (0 : ℝ) ≤ (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ) := by positivity
        nlinarith
      · simp only [decide_eq_false hgt, Bool.false_eq_true, ↓reduceIte]
        have hnn : (0 : ℝ) ≤ (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ) *
            ((ℓ.I.card : ℝ) + (ℓ.J.card : ℝ)) := by positivity
        linarith
  have h1γ_pos : (0 : ℝ) < 1 - γ := by linarith
  have hdiv : 3 * (P.depth : ℝ) / (1 - γ) ≤ ε * (d : ℝ) := by
    rw [div_le_iff₀ h1γ_pos]
    linarith
  have hmul : (d : ℝ) * ((T.leaves.filter fun ℓ ↦ d < ℓ.I.card + ℓ.J.card).map fun ℓ ↦
        (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ)).sum ≤
      (d : ℝ) * (ε * ((2 : ℝ) ^ m) ^ 2) := by
    have h2 : ((2 : ℝ) ^ m) ^ 2 * (3 * (P.depth : ℝ) / (1 - γ)) ≤
        (d : ℝ) * (ε * ((2 : ℝ) ^ m) ^ 2) := by
      have hsq : (0 : ℝ) ≤ ((2 : ℝ) ^ m) ^ 2 := by positivity
      nlinarith
    exact (hmarkov.trans hexp).trans h2
  exact le_of_mul_le_mul_left hmul hd_pos

end SubcubeTreeDefs

end CslibFrontier.Communication.Lifting

