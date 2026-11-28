module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
import CslibFrontier.Foundations.Combinatorics.BinomialTail
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moment, Anti-Concentration, and Exponential Potential Bounds for Simple Random Walks

This module proves finite-sample probabilistic bounds for one-dimensional simple `±1` random
walks on `Fin n → Bool`, together with monotone alignment primitives for the discrete Fréchet
distance between sequences.

## Main definitions

* `CslibFrontier.Probability.RandomWalkMoments.signVal`: maps `Bool` to `{-1, 1} ⊆ ℤ`.
* `CslibFrontier.Probability.RandomWalkMoments.partSum`: signed displacement of a Boolean sequence
  on a finite subset.
* `CslibFrontier.Probability.RandomWalkMoments.walk`: cumulative prefix sum of a `±1` walk.
* `CslibFrontier.Probability.RandomWalkMoments.walkProb`: uniform probability measure on
  `Fin n → Bool`.
* `CslibFrontier.Probability.RandomWalkMoments.FrechetAlignment`,
  `CslibFrontier.Probability.RandomWalkMoments.frechetDist`: monotone alignments and discrete
  Fréchet distance between real sequences.
* `CslibFrontier.Probability.RandomWalkMoments.ReachesTargets`: ordered hitting of target
  intervals by a random walk.

## Main results

* `CslibFrontier.Probability.RandomWalkMoments.walkProb_block_large_ge`: Paley–Zygmund
  anti-concentration `ℙ_w[|partSum w| ≥ 4 Δ] ≥ 1/12` for a length-`32 Δ²` simple random walk.
* `CslibFrontier.Probability.RandomWalkMoments.walkProb_reachesTargets_le`: exponential-potential
  upper bound on the probability that a simple random walk visits `2k` alternatingly separated
  targets in order.
* `CslibFrontier.Probability.RandomWalkMoments.reachesTargets_of_frechetDist_lt`: reduction from
  discrete Fréchet distance `< Δ` to ordered target hitting.
* `CslibFrontier.Probability.RandomWalkMoments.walkProb_few_good_blocks_le`: Hoeffding lower-tail
  bound on the number of large-displacement blocks.
-/

public section

namespace CslibFrontier.Probability.RandomWalkMoments

open Finset

/-! ### 1. Simple Random Walks and Discrete Fréchet Distance -/

/-- Map a Boolean step to `{-1, 1} ⊆ ℤ`. -/
@[expose] def signVal (b : Bool) : ℤ := if b then 1 else -1

@[simp] theorem signVal_true : signVal true = 1 := rfl
@[simp] theorem signVal_false : signVal false = -1 := rfl

/-- Signed displacement `∑ x ∈ S, signVal (f x)` of a Boolean walk on `S`. -/
@[expose] def partSum {X : Type*} (f : X → Bool) (S : Finset X) : ℤ :=
  ∑ x ∈ S, signVal (f x)

private theorem partSum_eq_sum {X : Type*} (f : X → Bool) (S : Finset X) :
    partSum f S = ∑ x ∈ S, signVal (f x) := rfl

/-- Cumulative prefix walk `W_f(i) = ∑_{j < i} signVal (f j)`. -/
@[expose] def walk {n : ℕ} (f : Fin n → Bool) (i : Fin (n + 1)) : ℤ :=
  ∑ j : Fin n, if j.val < i.val then signVal (f j) else 0

@[simp] theorem walk_zero {n : ℕ} (f : Fin n → Bool) : walk f 0 = 0 := by simp [walk]

theorem walk_succ {n : ℕ} (f : Fin n → Bool) (i : Fin n) :
    walk f i.succ = walk f i.castSucc + signVal (f i) := by
  unfold walk
  have h : ∀ j : Fin n,
      (if j.val < i.val + 1 then signVal (f j) else 0) =
      (if j.val < i.val then signVal (f j) else 0) +
      (if j = i then signVal (f j) else 0) := by
    intro j
    by_cases hji : j = i
    · subst hji; simp
    · have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
      have hiff : j.val < i.val + 1 ↔ j.val < i.val := by omega
      simp [hji, hiff]
  simp only [Fin.val_succ, Fin.val_castSucc]
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib]
  simp

/-- Uniform probability of an event on `Fin n → Bool`. -/
noncomputable def walkProb (n : ℕ) (P : (Fin n → Bool) → Prop) : ℝ :=
  ((@Finset.filter _ P (Classical.decPred P) Finset.univ).card : ℝ) / (2 : ℝ) ^ n

theorem walkProb_eq_div (n : ℕ) (P : (Fin n → Bool) → Prop) [DecidablePred P] :
    walkProb n P = ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ n := by
  unfold walkProb; congr 3; ext f; simp

/-- A valid monotone alignment `(α, β)` of lengths `l` and `r` for the discrete Fréchet
distance. -/
@[ext]
structure FrechetAlignment (l r : ℕ) where
  /-- Time reparametrization of the first sequence. -/
  α : Fin (l + r + 1) → Fin (l + 1)
  /-- Time reparametrization of the second sequence. -/
  β : Fin (l + r + 1) → Fin (r + 1)
  /-- Start condition for `α`. -/
  α_zero : α 0 = 0
  /-- Start condition for `β`. -/
  β_zero : β 0 = 0
  /-- End condition for `α`. -/
  α_last : α (Fin.last (l + r)) = Fin.last l
  /-- End condition for `β`. -/
  β_last : β (Fin.last (l + r)) = Fin.last r
  /-- At each step, exactly one coordinate advances by `1`. -/
  step : ∀ t : Fin (l + r),
    (α t.castSucc).val ≤ (α t.succ).val ∧
    (β t.castSucc).val ≤ (β t.succ).val ∧
    (α t.succ).val ≤ (α t.castSucc).val + 1 ∧
    (β t.succ).val ≤ (β t.castSucc).val + 1 ∧
    ((α t.succ).val - (α t.castSucc).val) + ((β t.succ).val - (β t.castSucc).val) = 1

/-- Canonical alignment advancing `α` first, then `β`. -/
def FrechetAlignment.defaultAlign (l r : ℕ) : FrechetAlignment l r where
  α t := ⟨min t.val l, by omega⟩
  β t := ⟨t.val - min t.val l, by omega⟩
  α_zero := by ext; simp
  β_zero := by ext; simp
  α_last := by ext; simp
  β_last := by ext; simp
  step t := by have ht := t.isLt; simp only [Fin.val_castSucc, Fin.val_succ]; omega

instance instNonemptyFrechetAlignment (l r : ℕ) : Nonempty (FrechetAlignment l r) :=
  ⟨FrechetAlignment.defaultAlign l r⟩

noncomputable instance instFintypeFrechetAlignment (l r : ℕ) : Fintype (FrechetAlignment l r) :=
  Fintype.ofInjective (fun π : FrechetAlignment l r => (π.α, π.β)) fun π₁ π₂ h => by
    ext x
    · exact congrArg (fun p => (p.1 x).val) h
    · exact congrArg (fun p => (p.2 x).val) h

theorem FrechetAlignment.α_mono {l r : ℕ} (π : FrechetAlignment l r) : Monotone π.α := by
  have haux : ∀ k : ℕ, ∀ i j : Fin (l + r + 1), j.val = k → i ≤ j → π.α i ≤ π.α j := by
    intro k
    induction k with
    | zero => intro i j hj hij; rw [show i = j from Fin.ext (by omega)]
    | succ k ih =>
      intro i j hj hij
      by_cases hle : i.val ≤ k
      · let j' : Fin (l + r) := ⟨k, by omega⟩
        have hj_eq : j = j'.succ := Fin.ext (by simp [j', hj])
        exact le_trans (ih i j'.castSucc rfl hle) (by simpa [hj_eq] using (π.step j').1)
      · rw [show i = j from Fin.ext (by omega)]
  exact fun i j hij => haux j.val i j rfl hij

theorem FrechetAlignment.β_mono {l r : ℕ} (π : FrechetAlignment l r) : Monotone π.β := by
  have haux : ∀ k : ℕ, ∀ i j : Fin (l + r + 1), j.val = k → i ≤ j → π.β i ≤ π.β j := by
    intro k
    induction k with
    | zero => intro i j hj hij; rw [show i = j from Fin.ext (by omega)]
    | succ k ih =>
      intro i j hj hij
      by_cases hle : i.val ≤ k
      · let j' : Fin (l + r) := ⟨k, by omega⟩
        have hj_eq : j = j'.succ := Fin.ext (by simp [j', hj])
        exact le_trans (ih i j'.castSucc rfl hle) (by simpa [hj_eq] using (π.step j').2.1)
      · rw [show i = j from Fin.ext (by omega)]
  exact fun i j hij => haux j.val i j rfl hij

/-- Cost `max_t |X(α(t)) - Y(β(t))|` of a Fréchet alignment. -/
noncomputable def alignmentCost {l r : ℕ} (X : Fin (l + 1) → ℝ) (Y : Fin (r + 1) → ℝ)
    (π : FrechetAlignment l r) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun t => |X (π.α t) - Y (π.β t)|

/-- Discrete Fréchet distance `d_F(X, Y)` between two real sequences. -/
noncomputable def frechetDist {l r : ℕ} (X : Fin (l + 1) → ℝ) (Y : Fin (r + 1) → ℝ) : ℝ :=
  (Finset.univ : Finset (FrechetAlignment l r)).inf' Finset.univ_nonempty (alignmentCost X Y)

theorem frechetDist_lt_iff {l r : ℕ} {X : Fin (l + 1) → ℝ} {Y : Fin (r + 1) → ℝ} {k : ℝ} :
    frechetDist X Y < k ↔
      ∃ π : FrechetAlignment l r, ∀ t : Fin (l + r + 1), |X (π.α t) - Y (π.β t)| < k := by
  simp [frechetDist, alignmentCost]

/-! ### 2. Moment, Anti-Concentration, and Exponential Potential Bounds -/

section RandomWalkBounds

/-- Second moment of a length-`L` random walk: `∑ w, (partSum w univ)^2 = L * 2^L`. -/
private theorem sum_partSum_sq (L : ℕ) :
    ∑ w : Fin L → Bool, ((partSum w Finset.univ : ℤ) : ℝ) ^ 2 = (L : ℝ) * (2 : ℝ) ^ L := by
  have hprod_zero : ∀ i j : Fin L, i ≠ j →
      ∑ w : Fin L → Bool, (signVal (w i) : ℝ) * (signVal (w j) : ℝ) = 0 := by
    intro i j hij
    let flip : Equiv.Perm (Fin L → Bool) :=
      { toFun := fun w k => if k = i then !w k else w k
        invFun := fun w k => if k = i then !w k else w k
        left_inv := fun w => by funext k; by_cases h : k = i <;> simp [h]
        right_inv := fun w => by funext k; by_cases h : k = i <;> simp [h] }
    have hneg : ∑ w : Fin L → Bool, (signVal (w i) : ℝ) * (signVal (w j) : ℝ) =
        -(∑ w : Fin L → Bool, (signVal (w i) : ℝ) * (signVal (w j) : ℝ)) := by
      have hfl : ∑ w : Fin L → Bool, (signVal (w i) : ℝ) * (signVal (w j) : ℝ) =
          ∑ w : Fin L → Bool, (signVal (flip w i) : ℝ) * (signVal (flip w j) : ℝ) :=
        (Fintype.sum_equiv flip _ _ fun _ => rfl).symm
      conv_lhs => rw [hfl]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [flip, Equiv.coe_fn_mk, ↓reduceIte, hij.symm]
      cases w i <;> cases w j <;> simp
    linarith
  have hexpand : ∀ w : Fin L → Bool,
      ((partSum w Finset.univ : ℤ) : ℝ) ^ 2 =
        ∑ i : Fin L, ∑ j : Fin L, (signVal (w i) : ℝ) * (signVal (w j) : ℝ) := by
    intro w
    rw [partSum_eq_sum]
    push_cast
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  rw [Finset.sum_congr rfl fun w _ => hexpand w, Finset.sum_comm]
  calc ∑ i : Fin L, ∑ w : Fin L → Bool, ∑ j : Fin L, (signVal (w i) : ℝ) * (signVal (w j) : ℝ)
      = ∑ i : Fin L, ∑ j : Fin L, ∑ w : Fin L → Bool, (signVal (w i) : ℝ) * (signVal (w j) : ℝ) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i : Fin L, (2 : ℝ) ^ L := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · have hsq : ∀ w : Fin L → Bool, (signVal (w i) : ℝ) * (signVal (w i) : ℝ) = 1 :=
            fun w => by cases w i <;> simp
          rw [Finset.sum_congr rfl fun w _ => hsq w, Finset.sum_const, Finset.card_univ,
            Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one,
            Nat.cast_pow]; norm_num
        · intro j _ hji; exact hprod_zero i j hji.symm
        · intro h; exact absurd (Finset.mem_univ i) h
    _ = (L : ℝ) * (2 : ℝ) ^ L := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Fourth moment bound of a length-`L` random walk: `∑ w, (partSum w univ)^4 ≤ 3 L^2 * 2^L`. -/
private theorem sum_partSum_pow_four_le (L : ℕ) :
    ∑ w : Fin L → Bool, ((partSum w Finset.univ : ℤ) : ℝ) ^ 4 ≤
      3 * (L : ℝ) ^ 2 * (2 : ℝ) ^ L := by
  classical
  have hodd_zero : ∀ (i₁ i₂ i₃ i₄ : Fin L),
      ¬ ((i₁ = i₂ ∧ i₃ = i₄) ∨ (i₁ = i₃ ∧ i₂ = i₄) ∨ (i₁ = i₄ ∧ i₂ = i₃)) →
      ∑ w : Fin L → Bool,
        (signVal (w i₁) : ℝ) * (signVal (w i₂) : ℝ) * (signVal (w i₃) : ℝ) * (signVal (w i₄) : ℝ) =
          0 := by
    intro i₁ i₂ i₃ i₄ hnot
    -- Find an index appearing an odd number of times (in fact `1` or `3` times!).
    have hex_odd : ∃ a : Fin L,
        Odd ((if i₁ = a then 1 else 0) + (if i₂ = a then 1 else 0) +
             (if i₃ = a then 1 else 0) + (if i₄ = a then 1 else 0)) := by
      by_cases h12 : i₁ = i₂
      · by_cases h34 : i₃ = i₄
        · exact absurd (Or.inl ⟨h12, h34⟩) hnot
        · by_cases h13 : i₁ = i₃
          · refine ⟨i₄, ?_⟩
            have h14 : i₁ ≠ i₄ := by intro h; exact h34 (h13.symm.trans h)
            have h24 : i₂ ≠ i₄ := by rw [← h12]; exact h14
            simp [h14, h24, h34]
          · refine ⟨i₃, ?_⟩
            have h23 : i₂ ≠ i₃ := by rw [← h12]; exact h13
            simp [h13, h23, Ne.symm h34]
      · by_cases h13 : i₁ = i₃
        · by_cases h24 : i₂ = i₄
          · exact absurd (Or.inr (Or.inl ⟨h13, h24⟩)) hnot
          · by_cases h14 : i₁ = i₄
            · refine ⟨i₂, ?_⟩
              have h32 : i₃ ≠ i₂ := by rw [← h13]; exact h12
              have h42 : i₄ ≠ i₂ := by rw [← h14]; exact h12
              simp [h12, h32, h42]
            · refine ⟨i₄, ?_⟩
              have h34 : i₃ ≠ i₄ := by rw [← h13]; exact h14
              simp [h14, h24, h34]
        · by_cases h14 : i₁ = i₄
          · by_cases h23 : i₂ = i₃
            · exact absurd (Or.inr (Or.inr ⟨h14, h23⟩)) hnot
            · refine ⟨i₂, ?_⟩
              have h42 : i₄ ≠ i₂ := by rw [← h14]; exact h12
              simp [h12, Ne.symm h23, h42]
          · refine ⟨i₁, ?_⟩
            simp [Ne.symm h12, Ne.symm h13, Ne.symm h14]
    obtain ⟨a, ha_odd⟩ := hex_odd
    let flip : Equiv.Perm (Fin L → Bool) :=
      { toFun := fun w k => if k = a then !w k else w k
        invFun := fun w k => if k = a then !w k else w k
        left_inv := fun w => by funext k; by_cases h : k = a <;> simp [h]
        right_inv := fun w => by funext k; by_cases h : k = a <;> simp [h] }
    have hflip_one : ∀ (w : Fin L → Bool) (i : Fin L),
        (signVal (flip w i) : ℝ) = (-1 : ℝ) ^ (if i = a then 1 else 0) * (signVal (w i) : ℝ) := by
      intro w i
      by_cases hi : i = a
      · subst hi
        simp only [flip, Equiv.coe_fn_mk, ↓reduceIte, pow_one]
        cases w i <;> simp
      · simp [flip, hi]
    have hneg : ∑ w : Fin L → Bool,
          (signVal (w i₁) : ℝ) * (signVal (w i₂) : ℝ) *
            (signVal (w i₃) : ℝ) * (signVal (w i₄) : ℝ) =
        -(∑ w : Fin L → Bool,
          (signVal (w i₁) : ℝ) * (signVal (w i₂) : ℝ) *
            (signVal (w i₃) : ℝ) * (signVal (w i₄) : ℝ)) := by
      have hfl : ∑ w : Fin L → Bool,
            (signVal (w i₁) : ℝ) * (signVal (w i₂) : ℝ) *
              (signVal (w i₃) : ℝ) * (signVal (w i₄) : ℝ) =
          ∑ w : Fin L → Bool,
            (signVal (flip w i₁) : ℝ) * (signVal (flip w i₂) : ℝ) *
              (signVal (flip w i₃) : ℝ) * (signVal (flip w i₄) : ℝ) :=
        (Fintype.sum_equiv flip _ _ fun _ => rfl).symm
      conv_lhs => rw [hfl]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hflip_one w i₁, hflip_one w i₂, hflip_one w i₃, hflip_one w i₄]
      have hpow : (-1 : ℝ) ^ ((if i₁ = a then 1 else 0) + (if i₂ = a then 1 else 0) +
          (if i₃ = a then 1 else 0) + (if i₄ = a then 1 else 0)) = -1 := ha_odd.neg_one_pow
      calc (-1 : ℝ) ^ (if i₁ = a then 1 else 0) * (signVal (w i₁) : ℝ) *
              ((-1 : ℝ) ^ (if i₂ = a then 1 else 0) * (signVal (w i₂) : ℝ)) *
              ((-1 : ℝ) ^ (if i₃ = a then 1 else 0) * (signVal (w i₃) : ℝ)) *
              ((-1 : ℝ) ^ (if i₄ = a then 1 else 0) * (signVal (w i₄) : ℝ))
          = (-1 : ℝ) ^ ((if i₁ = a then 1 else 0) + (if i₂ = a then 1 else 0) +
              (if i₃ = a then 1 else 0) + (if i₄ = a then 1 else 0)) *
              ((signVal (w i₁) : ℝ) * (signVal (w i₂) : ℝ) *
                (signVal (w i₃) : ℝ) * (signVal (w i₄) : ℝ)) := by
            rw [pow_add, pow_add, pow_add]; ring
        _ = -((signVal (w i₁) : ℝ) * (signVal (w i₂) : ℝ) *
              (signVal (w i₃) : ℝ) * (signVal (w i₄) : ℝ)) := by
            rw [hpow]; ring
    linarith
  -- Expand `(∑ i, signVal (w i)) ^ 4` as a sum over `Fin L × Fin L × Fin L × Fin L`.
  let T := Fin L × Fin L × Fin L × Fin L
  have hexpand : ∀ w : Fin L → Bool,
      ((partSum w Finset.univ : ℤ) : ℝ) ^ 4 =
        ∑ q : T, (signVal (w q.1) : ℝ) * (signVal (w q.2.1) : ℝ) *
          (signVal (w q.2.2.1) : ℝ) * (signVal (w q.2.2.2) : ℝ) := by
    intro w
    rw [partSum_eq_sum]
    push_cast
    dsimp only [T]
    conv_rhs => simp only [Fintype.sum_prod_type]
    rw [show (∑ i : Fin L, (signVal (w i) : ℝ)) ^ 4 =
      (∑ i : Fin L, (signVal (w i) : ℝ)) * ((∑ i : Fin L, (signVal (w i) : ℝ)) *
      ((∑ i : Fin L, (signVal (w i) : ℝ)) * (∑ i : Fin L, (signVal (w i) : ℝ)))) by ring]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₂ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₃ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₄ _ => by ring
  rw [Finset.sum_congr rfl fun w _ => hexpand w, Finset.sum_comm]
  let paired : Finset T := Finset.univ.filter fun q : T =>
    (q.1 = q.2.1 ∧ q.2.2.1 = q.2.2.2) ∨ (q.1 = q.2.2.1 ∧ q.2.1 = q.2.2.2) ∨
    (q.1 = q.2.2.2 ∧ q.2.1 = q.2.2.1)
  have hsum_eq : ∑ q : T, ∑ w : Fin L → Bool,
        (signVal (w q.1) : ℝ) * (signVal (w q.2.1) : ℝ) *
          (signVal (w q.2.2.1) : ℝ) * (signVal (w q.2.2.2) : ℝ) =
      ∑ q ∈ paired, ∑ w : Fin L → Bool,
        (signVal (w q.1) : ℝ) * (signVal (w q.2.1) : ℝ) *
          (signVal (w q.2.2.1) : ℝ) * (signVal (w q.2.2.2) : ℝ) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_
    simp only [paired, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact hodd_zero q.1 q.2.1 q.2.2.1 q.2.2.2 hq
  rw [hsum_eq]
  have heach : ∀ q : T,
      ∑ w : Fin L → Bool,
        (signVal (w q.1) : ℝ) * (signVal (w q.2.1) : ℝ) *
          (signVal (w q.2.2.1) : ℝ) * (signVal (w q.2.2.2) : ℝ) ≤ (2 : ℝ) ^ L := by
    intro q
    calc _ ≤ ∑ _w : Fin L → Bool, (1 : ℝ) := by
          refine Finset.sum_le_sum fun w _ => ?_
          cases w q.1 <;> cases w q.2.1 <;> cases w q.2.2.1 <;> cases w q.2.2.2 <;>
            simp only [signVal_true, signVal_false, Int.cast_one, Int.cast_neg] <;> norm_num
      _ = (2 : ℝ) ^ L := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow]; norm_num
  have hpaired_card : paired.card ≤ 3 * L ^ 2 := by
    let s1 : Finset T := (Finset.univ : Finset (Fin L × Fin L)).image fun p => (p.1, p.1, p.2, p.2)
    let s2 : Finset T := (Finset.univ : Finset (Fin L × Fin L)).image fun p => (p.1, p.2, p.1, p.2)
    let s3 : Finset T := (Finset.univ : Finset (Fin L × Fin L)).image fun p => (p.1, p.2, p.2, p.1)
    have hsub : paired ⊆ s1 ∪ s2 ∪ s3 := by
      intro q hq
      simp only [paired, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      simp only [Finset.mem_union, s1, s2, s3, Finset.mem_image, Finset.mem_univ, true_and]
      rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; left; exact ⟨(q.1, q.2.2.1), by ext <;> simp [h1, h2]⟩
      · left; right; exact ⟨(q.1, q.2.1), by ext <;> simp [h1, h2]⟩
      · right; exact ⟨(q.1, q.2.1), by ext <;> simp [h1, h2]⟩
    have hc : ∀ s : Finset T, (∃ f : Fin L × Fin L → T, s = Finset.univ.image f) →
      s.card ≤ L ^ 2 := by
      rintro s ⟨f, rfl⟩
      exact Finset.card_image_le.trans (by simp [sq])
    calc paired.card ≤ (s1 ∪ s2 ∪ s3).card := Finset.card_le_card hsub
      _ ≤ (s1 ∪ s2).card + s3.card := Finset.card_union_le _ _
      _ ≤ s1.card + s2.card + s3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ L ^ 2 + L ^ 2 + L ^ 2 := by
          have h1 := hc s1 ⟨_, rfl⟩; have h2 := hc s2 ⟨_, rfl⟩; have h3 := hc s3 ⟨_, rfl⟩; omega
      _ = 3 * L ^ 2 := by ring
  calc _ ≤ ∑ _q ∈ paired, (2 : ℝ) ^ L := Finset.sum_le_sum fun q _ => heach q
    _ = (paired.card : ℝ) * (2 : ℝ) ^ L := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * (L : ℝ) ^ 2) * (2 : ℝ) ^ L :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hpaired_card) (by positivity)

/-- Paley–Zygmund anti-concentration for a length-`32 Δ²` random walk:
`ℙ_w[|partSum w| ≥ 4 Δ] ≥ 1 / 12` for all `Δ ≥ 1`. -/
theorem walkProb_block_large_ge (Δ : ℕ) (hΔ : 1 ≤ Δ) :
    (1 / 12 : ℝ) ≤ walkProb (32 * Δ ^ 2) (fun w => 4 * Δ ≤ (partSum w Finset.univ).natAbs) := by
  classical
  set L := 32 * Δ ^ 2
  have hL_pos : (0 : ℝ) < L := by positivity
  let A : Finset (Fin L → Bool) :=
    Finset.univ.filter fun w => 4 * Δ ≤ (partSum w Finset.univ).natAbs
  have hsplit : ∑ w : Fin L → Bool, ((partSum w Finset.univ : ℤ) : ℝ) ^ 2 =
      ∑ w ∈ A, ((partSum w Finset.univ : ℤ) : ℝ) ^ 2 +
      ∑ w ∈ Aᶜ, ((partSum w Finset.univ : ℤ) : ℝ) ^ 2 :=
    (Finset.sum_add_sum_compl A _).symm
  have hAc_le : ∑ w ∈ Aᶜ, ((partSum w Finset.univ : ℤ) : ℝ) ^ 2 ≤ ((L : ℝ) / 2) * (2 : ℝ) ^ L := by
    calc ∑ w ∈ Aᶜ, ((partSum w Finset.univ : ℤ) : ℝ) ^ 2
        ≤ ∑ _w ∈ Aᶜ, ((L : ℝ) / 2) := by
          refine Finset.sum_le_sum fun w hw => ?_
          have hlt : (partSum w Finset.univ).natAbs < 4 * Δ := by
            simp only [A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
              not_le] at hw
            exact hw
          have h1 : ((partSum w Finset.univ).natAbs : ℝ) ^ 2 ≤ (4 * (Δ : ℝ)) ^ 2 := by
            have : (partSum w Finset.univ).natAbs ≤ 4 * Δ := le_of_lt hlt
            exact_mod_cast Nat.pow_le_pow_left this 2
          have h2 : ((partSum w Finset.univ : ℤ) : ℝ) ^ 2 =
              ((partSum w Finset.univ).natAbs : ℝ) ^ 2 := by
            symm; rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
          rw [h2]; simp only [L]; push_cast; linarith
      _ = ((Aᶜ).card : ℝ) * ((L : ℝ) / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ L * ((L : ℝ) / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : (Aᶜ).card ≤ Fintype.card (Fin L → Bool) := Finset.card_le_univ _
          have h2 : Fintype.card (Fin L → Bool) = 2 ^ L := by simp
          exact_mod_cast h1.trans_eq h2
      _ = ((L : ℝ) / 2) * (2 : ℝ) ^ L := by ring
  have hA_ge : ((L : ℝ) / 2) * (2 : ℝ) ^ L ≤ ∑ w ∈ A, ((partSum w Finset.univ : ℤ) : ℝ) ^ 2 := by
    have h2 := sum_partSum_sq L
    linarith
  have hcs : (∑ w ∈ A, ((partSum w Finset.univ : ℤ) : ℝ) ^ 2) ^ 2 ≤
      (A.card : ℝ) * ∑ w ∈ A, ((partSum w Finset.univ : ℤ) : ℝ) ^ 4 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ))
      (fun w => ((partSum w Finset.univ : ℤ) : ℝ) ^ 2)
    simpa [mul_pow, ← pow_mul] using h
  have h4_le : ∑ w ∈ A, ((partSum w Finset.univ : ℤ) : ℝ) ^ 4 ≤ 3 * (L : ℝ) ^ 2 * (2 : ℝ) ^ L := by
    calc _ ≤ ∑ w : Fin L → Bool, ((partSum w Finset.univ : ℤ) : ℝ) ^ 4 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun _ _ _ => by positivity)
      _ ≤ 3 * (L : ℝ) ^ 2 * (2 : ℝ) ^ L := sum_partSum_pow_four_le L
  have hsq_chain : (((L : ℝ) / 2) * (2 : ℝ) ^ L) ^ 2 ≤
      (A.card : ℝ) * (3 * (L : ℝ) ^ 2 * (2 : ℝ) ^ L) := by
    calc (((L : ℝ) / 2) * (2 : ℝ) ^ L) ^ 2
        ≤ (∑ w ∈ A, ((partSum w Finset.univ : ℤ) : ℝ) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hA_ge 2
      _ ≤ (A.card : ℝ) * ∑ w ∈ A, ((partSum w Finset.univ : ℤ) : ℝ) ^ 4 := hcs
      _ ≤ (A.card : ℝ) * (3 * (L : ℝ) ^ 2 * (2 : ℝ) ^ L) :=
          mul_le_mul_of_nonneg_left h4_le (Nat.cast_nonneg _)
  rw [walkProb_eq_div]
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  have hfac_pos : (0 : ℝ) < (L : ℝ) ^ 2 * (2 : ℝ) ^ L := by positivity
  have h1 : (1 : ℝ) * (2 : ℝ) ^ L * ((L : ℝ) ^ 2 * (2 : ℝ) ^ L) ≤
      (A.card : ℝ) * 12 * ((L : ℝ) ^ 2 * (2 : ℝ) ^ L) := by
    nlinarith [hsq_chain]
  exact le_of_mul_le_mul_right h1 hfac_pos

/-- Recursive hitting-sequence reachability for a walk of length `R` starting at height `x`:
there exist nondecreasing times `0 ≤ s_q ≤ ... ≤ s_{2k-1} ≤ R` such that
`|x + walk h s_m - c m| < Δ` for all `q ≤ m < 2k`. -/
def ReachesTargets {k : ℕ} (c : Fin (2 * k) → ℤ) (Δ : ℕ) :
    (R : ℕ) → (Fin R → Bool) → ℤ → ℕ → Prop
  | R, h, x, q =>
    ∃ s : Fin (2 * k) → Fin (R + 1),
      (∀ m₁ m₂ : Fin (2 * k), q ≤ m₁.val → m₁ ≤ m₂ → s m₁ ≤ s m₂) ∧
      ∀ m : Fin (2 * k), q ≤ m.val → |((x + walk h (s m) : ℤ) : ℝ) - (c m : ℝ)| < (Δ : ℝ)

/-- Exponential potential function `Ψ(x, q)` bounding the hitting probability of alternating
targets `c(0), c(1), ..., c(2k-1)` with `|c(2j+1) - c(2j)| ≥ 4 Δ`. -/
noncomputable def potentialPsi {k : ℕ} (c : Fin (2 * k) → ℤ) (Δ : ℕ) (θ : ℝ)
    (x : ℤ) (q : ℕ) : ℝ :=
  if hq : q < 2 * k then
    if Even q then
      Real.exp (-2 * (Δ : ℝ) * θ * ((k - q / 2 : ℕ) : ℝ))
    else
      let j := q / 2
      let σ : ℝ := if c ⟨2 * j, by omega⟩ ≤ c ⟨2 * j + 1, by omega⟩ then 1 else -1
      Real.exp (-2 * (Δ : ℝ) * θ * ((k - 1 - j : ℕ) : ℝ)) *
        Real.exp (θ * (σ * ((x : ℝ) - (c ⟨2 * j + 1, by omega⟩ : ℝ)) + (Δ : ℝ)))
  else 1

private theorem potentialPsi_nonneg {k : ℕ} (c : Fin (2 * k) → ℤ) (Δ : ℕ) (θ : ℝ) (x : ℤ) (q : ℕ) :
    0 ≤ potentialPsi c Δ θ x q := by
  unfold potentialPsi
  split_ifs <;> positivity

/-- Evaluation of the exponential potential `potentialPsi` at the starting state `(0, 0)`. -/
theorem potentialPsi_zero_zero {k : ℕ} (c : Fin (2 * k) → ℤ) (Δ : ℕ) (θ : ℝ) :
    potentialPsi c Δ θ 0 0 = Real.exp (-2 * (Δ : ℝ) * θ * (k : ℝ)) := by
  by_cases hk0 : k = 0
  · simp [potentialPsi, hk0]
  · have h0lt : 0 < 2 * k := by omega
    have h0ev : Even (0 : ℕ) := ⟨0, rfl⟩
    simp [potentialPsi, h0lt, h0ev]

/-- Advancing target index `q → q + 1` upon hitting `c q` within `< Δ` never increases
`potentialPsi`. -/
private theorem potentialPsi_step_le {k : ℕ} (c : Fin (2 * k) → ℤ) (Δ : ℕ)
    (hsep : ∀ j : Fin k, 4 * (Δ : ℝ) ≤ |((c ⟨2 * j.val + 1, by omega⟩ : ℝ) -
      (c ⟨2 * j.val, by omega⟩ : ℝ))|)
    {θ : ℝ} (hθ : 0 ≤ θ) {x : ℤ} {q : ℕ} (hq : q < 2 * k)
    (hhit : |((x : ℝ) - (c ⟨q, hq⟩ : ℝ))| < (Δ : ℝ)) :
    potentialPsi c Δ θ x (q + 1) ≤ potentialPsi c Δ θ x q := by
  by_cases hev : Even q
  · obtain ⟨j, hj⟩ := hev
    have hev' : Even q := ⟨j, hj⟩
    have hq1_lt : q + 1 < 2 * k := by omega
    have hq1_odd : ¬ Even (q + 1) := by rintro ⟨r, hr⟩; omega
    have hq2 : q / 2 = j := by omega
    have hq12 : (q + 1) / 2 = j := by omega
    simp only [potentialPsi, hq, hev', hq1_lt, hq1_odd, ↓reduceDIte, ↓reduceIte, hq2, hq12]
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hkj : ((k - j : ℕ) : ℝ) = ((k - 1 - j : ℕ) : ℝ) + 1 := by
      have : k - j = (k - 1 - j) + 1 := by omega
      exact_mod_cast this
    set σ : ℝ := if c ⟨2 * j, by omega⟩ ≤ c ⟨2 * j + 1, by omega⟩ then 1 else -1
    have hsepj := hsep ⟨j, by omega⟩
    have hq_eq : (⟨2 * j, by omega⟩ : Fin (2 * k)) = ⟨q, hq⟩ := Fin.ext (by dsimp only; omega)
    have hsign_diff : 4 * (Δ : ℝ) ≤
        σ * ((c ⟨2 * j + 1, by omega⟩ : ℝ) - (c ⟨2 * j, by omega⟩ : ℝ)) := by
      simp only [σ]; split_ifs with hle
      · rw [one_mul]
        have hnonneg : (0 : ℝ) ≤ (c ⟨2 * j + 1, by omega⟩ : ℝ) - (c ⟨2 * j, by omega⟩ : ℝ) := by
          have : (c ⟨2 * j, by omega⟩ : ℝ) ≤ (c ⟨2 * j + 1, by omega⟩ : ℝ) := by exact_mod_cast hle
          linarith
        rwa [abs_of_nonneg hnonneg] at hsepj
      · push Not at hle
        have hneg : (c ⟨2 * j + 1, by omega⟩ : ℝ) - (c ⟨2 * j, by omega⟩ : ℝ) < 0 := by
          have : (c ⟨2 * j + 1, by omega⟩ : ℝ) < (c ⟨2 * j, by omega⟩ : ℝ) := by exact_mod_cast hle
          linarith
        rw [abs_of_neg hneg] at hsepj
        linarith
    have hhit' : |((x : ℝ) - (c ⟨2 * j, by omega⟩ : ℝ))| < (Δ : ℝ) := by
      simpa [hq_eq] using hhit
    have hσx : σ * ((x : ℝ) - (c ⟨2 * j, by omega⟩ : ℝ)) ≤ (Δ : ℝ) := by
      have habs := abs_le.mp hhit'.le
      simp only [σ]; split_ifs <;> linarith
    have hcomb : σ * ((x : ℝ) - (c ⟨2 * j + 1, by omega⟩ : ℝ)) + (Δ : ℝ) ≤ -2 * (Δ : ℝ) := by
      have : σ * ((x : ℝ) - (c ⟨2 * j + 1, by omega⟩ : ℝ)) =
          σ * ((x : ℝ) - (c ⟨2 * j, by omega⟩ : ℝ)) -
          σ * ((c ⟨2 * j + 1, by omega⟩ : ℝ) - (c ⟨2 * j, by omega⟩ : ℝ)) := by ring
      linarith
    rw [hkj]
    nlinarith
  · obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp hev
    have hq2 : q / 2 = j := by omega
    have hq_eq : (⟨2 * j + 1, by omega⟩ : Fin (2 * k)) = ⟨q, hq⟩ := Fin.ext (by dsimp only; omega)
    have hhit' : |((x : ℝ) - (c ⟨2 * j + 1, by omega⟩ : ℝ))| < (Δ : ℝ) := by
      simpa [hq_eq] using hhit
    set σ : ℝ := if c ⟨2 * j, by omega⟩ ≤ c ⟨2 * j + 1, by omega⟩ then 1 else -1
    have hσ_nonneg : 0 ≤ σ * ((x : ℝ) - (c ⟨2 * j + 1, by omega⟩ : ℝ)) + (Δ : ℝ) := by
      have habs := abs_le.mp hhit'.le
      simp only [σ]; split_ifs <;> linarith
    have hexp1 : 1 ≤ Real.exp (θ * (σ * ((x : ℝ) - (c ⟨2 * j + 1, by omega⟩ : ℝ)) + (Δ : ℝ))) :=
      Real.one_le_exp (mul_nonneg hθ hσ_nonneg)
    have hq1_ev : Even (q + 1) := ⟨j + 1, by omega⟩
    by_cases hq1_lt : q + 1 < 2 * k
    · simp only [potentialPsi, hq, hev, hq1_lt, hq1_ev, ↓reduceDIte, ↓reduceIte, hq2]
      have hdiv : (q + 1) / 2 = j + 1 := by omega
      have hsub : k - (j + 1) = k - 1 - j := by omega
      rw [hdiv, hsub]
      calc Real.exp (-2 * (Δ : ℝ) * θ * ((k - 1 - j : ℕ) : ℝ))
          = Real.exp (-2 * (Δ : ℝ) * θ * ((k - 1 - j : ℕ) : ℝ)) * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hexp1 (Real.exp_pos _).le
    · simp only [potentialPsi, hq, hev, hq1_lt, ↓reduceDIte, ↓reduceIte, hq2]
      have hkj0 : k - 1 - j = 0 := by omega
      rw [hkj0]
      simpa [σ] using hexp1

/-- Potential-function induction: for any `θ ≥ 0`, `R : ℕ`, `x : ℤ`, `q : ℕ`,
`ℙ_{h ~ W_R}[ReachesTargets c Δ R h x q] ≤ exp(R θ² / 2) * Ψ(x, q)`. -/
theorem walkProb_reachesTargets_le {k : ℕ} (c : Fin (2 * k) → ℤ) (Δ : ℕ)
    (hsep : ∀ j : Fin k, 4 * (Δ : ℝ) ≤ |((c ⟨2 * j.val + 1, by omega⟩ : ℝ) -
      (c ⟨2 * j.val, by omega⟩ : ℝ))|)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    ∀ (R : ℕ) (x : ℤ) (q : ℕ),
      walkProb R (fun h => ReachesTargets c Δ R h x q) ≤
        Real.exp ((R : ℝ) * θ ^ 2 / 2) * potentialPsi c Δ θ x q := by
  classical
  -- Induct on `R`, with inner induction on `2 * k - q`.
  intro R
  induction R with
  | zero =>
    intro x q
    have haux : ∀ d : ℕ, ∀ q : ℕ, 2 * k - q = d →
        walkProb 0 (fun h => ReachesTargets c Δ 0 h x q) ≤
          Real.exp ((0 : ℝ) * θ ^ 2 / 2) * potentialPsi c Δ θ x q := by
      intro d
      induction d with
      | zero =>
        intro q hd
        have hge : 2 * k ≤ q := by omega
        have hnot : ¬ q < 2 * k := by omega
        simp only [potentialPsi, hnot, ↓reduceDIte, mul_one, zero_mul, zero_div, Real.exp_zero]
        rw [walkProb_eq_div]
        have h1 : (Finset.univ.filter fun h : Fin 0 →
          Bool => ReachesTargets c Δ 0 h x q).card ≤ 1 := by
          exact (Finset.card_le_univ _).trans_eq (by simp)
        simpa using (show ((Finset.univ.filter fun h : Fin 0 → Bool =>
            ReachesTargets c Δ 0 h x q).card : ℝ) ≤ 1 by exact_mod_cast h1)
      | succ d ih_d =>
        intro q hd
        have hq : q < 2 * k := by omega
        by_cases hhit : |((x : ℝ) - (c ⟨q, hq⟩ : ℝ))| < (Δ : ℝ)
        · -- Advance `q → q + 1`.
          have hmono : walkProb 0 (fun h => ReachesTargets c Δ 0 h x q) ≤
              walkProb 0 (fun h => ReachesTargets c Δ 0 h x (q + 1)) := by
            rw [walkProb_eq_div, walkProb_eq_div]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact_mod_cast Finset.card_le_card fun h hh => by
              rw [Finset.mem_filter] at hh ⊢
              obtain ⟨s, hs1, hs2⟩ := hh.2
              exact ⟨Finset.mem_univ _, s, fun m₁ m₂ hm₁ hle => hs1 m₁ m₂ (by omega) hle,
                fun m hm => hs2 m (by omega)⟩
          have hstep_psi := potentialPsi_step_le c Δ hsep hθ hq hhit
          exact hmono.trans ((ih_d (q + 1) (by omega)).trans
            (mul_le_mul_of_nonneg_left hstep_psi (Real.exp_pos _).le))
        · -- `R = 0` and not currently within `Δ` of `c q`: impossible!
          have hemp : (Finset.univ.filter fun h : Fin 0 →
            Bool => ReachesTargets c Δ 0 h x q) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            rintro h _ ⟨s, _, hs2⟩
            have h0 := hs2 ⟨q, hq⟩ le_rfl
            have hs0 : s ⟨q, hq⟩ = 0 := Fin.eq_zero _
            rw [hs0, walk_zero, add_zero] at h0
            exact hhit h0
          rw [walkProb_eq_div, hemp, Finset.card_empty, Nat.cast_zero, zero_div]
          exact mul_nonneg (Real.exp_pos _).le (potentialPsi_nonneg c Δ θ x q)
    simpa using haux (2 * k - q) q rfl
  | succ R ih_R =>
    intro x q
    have haux : ∀ d : ℕ, ∀ q : ℕ, 2 * k - q = d →
        walkProb (R + 1) (fun h => ReachesTargets c Δ (R + 1) h x q) ≤
          Real.exp (((R + 1 : ℕ) : ℝ) * θ ^ 2 / 2) * potentialPsi c Δ θ x q := by
      intro d
      induction d with
      | zero =>
        intro q hd
        have hnot : ¬ q < 2 * k := by omega
        simp only [potentialPsi, hnot, ↓reduceDIte, mul_one]
        have h1 : walkProb (R + 1) (fun h => ReachesTargets c Δ (R + 1) h x q) ≤ 1 := by
          rw [walkProb_eq_div]
          rw [div_le_one (by positivity)]
          have : (Finset.univ.filter fun h : Fin (R + 1) → Bool =>
              ReachesTargets c Δ (R + 1) h x q).card ≤ 2 ^ (R + 1) :=
            (Finset.card_le_univ _).trans_eq (by simp)
          exact_mod_cast this
        exact h1.trans (Real.one_le_exp (by positivity))
      | succ d ih_d =>
        intro q hd
        have hq : q < 2 * k := by omega
        by_cases hhit : |((x : ℝ) - (c ⟨q, hq⟩ : ℝ))| < (Δ : ℝ)
        · -- Advance `q → q + 1`.
          have hmono : walkProb (R + 1) (fun h => ReachesTargets c Δ (R + 1) h x q) ≤
              walkProb (R + 1) (fun h => ReachesTargets c Δ (R + 1) h x (q + 1)) := by
            rw [walkProb_eq_div, walkProb_eq_div]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact_mod_cast Finset.card_le_card fun h hh => by
              rw [Finset.mem_filter] at hh ⊢
              obtain ⟨s, hs1, hs2⟩ := hh.2
              exact ⟨Finset.mem_univ _, s, fun m₁ m₂ hm₁ hle => hs1 m₁ m₂ (by omega) hle,
                fun m hm => hs2 m (by omega)⟩
          have hstep_psi := potentialPsi_step_le c Δ hsep hθ hq hhit
          exact hmono.trans ((ih_d (q + 1) (by omega)).trans
            (mul_le_mul_of_nonneg_left hstep_psi (Real.exp_pos _).le))
        · -- Take one step `h 0 ∈ {true, false}`!
          have hstep_walk : ∀ (h : Fin (R + 1) → Bool) (i : Fin (R + 1)),
              walk h i.succ = signVal (h 0) + walk (Fin.tail h) i := by
            intro h i
            have aux : ∀ m : ℕ, ∀ hm : m < R + 1,
                walk h ⟨m + 1, Nat.succ_lt_succ hm⟩ =
                  signVal (h 0) + walk (Fin.tail h) ⟨m, hm⟩ := by
              intro m; induction m with
              | zero =>
                intro hm
                have h1 := walk_succ h 0
                simpa [walk_zero] using h1
              | succ m ihm =>
                intro hm
                have h1 := walk_succ h ⟨m + 1, Nat.succ_lt_succ (by omega)⟩
                have h2 := walk_succ (Fin.tail h) ⟨m, by omega⟩
                have hprev := ihm (by omega)
                have htail : Fin.tail h ⟨m, by omega⟩ = h ⟨m + 1, Nat.succ_lt_succ (by omega)⟩ :=
                  rfl
                change walk h ⟨m + 2, _⟩ = walk h ⟨m + 1, _⟩ + signVal (h ⟨m + 1, _⟩) at h1
                change walk (Fin.tail h) ⟨m + 1, _⟩ = walk (Fin.tail h) ⟨m, _⟩ +
                  signVal (Fin.tail h ⟨m, _⟩) at h2
                rw [h1, hprev, h2, htail]; ring
            exact aux i.val i.isLt
          have hstep_reach : ∀ h : Fin (R + 1) → Bool,
              ReachesTargets c Δ (R + 1) h x q →
              ReachesTargets c Δ R (Fin.tail h) (x + signVal (h 0)) q := by
            rintro h ⟨s, hs1, hs2⟩
            have hs_pos : ∀ m : Fin (2 * k), q ≤ m.val → 1 ≤ (s m).val := by
              intro m hm
              have hle : s ⟨q, hq⟩ ≤ s m := hs1 ⟨q, hq⟩ m le_rfl hm
              have hq_pos : 1 ≤ (s ⟨q, hq⟩).val := by
                by_contra h0
                have hsq0 : s ⟨q, hq⟩ = 0 := Fin.ext (by change (s ⟨q, hq⟩).val = 0; omega)
                have hbad := hs2 ⟨q, hq⟩ le_rfl
                rw [hsq0, walk_zero, add_zero] at hbad
                exact hhit hbad
              exact hq_pos.trans hle
            refine ⟨fun m => if hm : q ≤ m.val then
                ⟨(s m).val - 1, by have := (s m).isLt; omega⟩ else 0,
              fun m₁ m₂ hm₁ hle => ?_, fun m hm => ?_⟩
            · have hm₂ : q ≤ m₂.val := le_trans hm₁ hle
              simp only [hm₁, hm₂, ↓reduceDIte]
              have := hs1 m₁ m₂ hm₁ hle
              change (s m₁).val - 1 ≤ (s m₂).val - 1
              omega
            · simp only [hm, ↓reduceDIte]
              have hpos := hs_pos m hm
              have hsucc_eq : (⟨(s m).val - 1, by
                  have := (s m).isLt; omega⟩ : Fin (R + 1)).succ = s m :=
                Fin.ext (by simp; omega)
              have hw := hstep_walk h ⟨(s m).val - 1, by have := (s m).isLt; omega⟩
              rw [hsucc_eq] at hw
              have h2 := hs2 m hm
              have hsum : x + signVal (h 0) + walk (Fin.tail h) ⟨(s m).val - 1, by
                  have := (s m).isLt; omega⟩ =
                  x + walk h (s m) := by linarith
              rwa [hsum]
          have hprob_split : walkProb (R + 1) (fun h => ReachesTargets c Δ (R + 1) h x q) ≤
              (1 / 2 : ℝ) * walkProb R (fun h' => ReachesTargets c Δ R h' (x + 1) q) +
              (1 / 2 : ℝ) * walkProb R (fun h' => ReachesTargets c Δ R h' (x - 1) q) := by
            rw [walkProb_eq_div, walkProb_eq_div, walkProb_eq_div]
            let S := Finset.univ.filter fun h : Fin (R + 1) →
              Bool => ReachesTargets c Δ (R + 1) h x q
            let ST := S.filter fun h => h 0 = true
            let SF := S.filter fun h => h 0 = false
            have hS_card : S.card = ST.card + SF.card := by
              have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun h => h 0 = true)
              have hne : (S.filter fun h => ¬ h 0 = true) = SF := by ext h; simp [SF]
              rw [hne] at h; exact h.symm
            have hST_le : ST.card ≤ (Finset.univ.filter fun h' : Fin R → Bool =>
                ReachesTargets c Δ R h' (x + 1) q).card := by
              refine Finset.card_le_card_of_injOn Fin.tail (fun h hh => ?_)
                (fun h₁ h₁m h₂ h₂m heq => ?_)
              · rw [Finset.mem_coe, Finset.mem_filter] at hh ⊢
                refine ⟨Finset.mem_univ _, ?_⟩
                have hreach := hstep_reach h (Finset.mem_filter.mp hh.1).2
                simpa [hh.2] using hreach
              · rw [Finset.mem_coe, Finset.mem_filter] at h₁m h₂m
                funext i
                refine Fin.cases ?_ (fun i' => congrFun heq i') i
                rw [h₁m.2, h₂m.2]
            have hSF_le : SF.card ≤ (Finset.univ.filter fun h' : Fin R → Bool =>
                ReachesTargets c Δ R h' (x - 1) q).card := by
              refine Finset.card_le_card_of_injOn Fin.tail (fun h hh => ?_)
                (fun h₁ h₁m h₂ h₂m heq => ?_)
              · rw [Finset.mem_coe, Finset.mem_filter] at hh ⊢
                refine ⟨Finset.mem_univ _, ?_⟩
                have hreach := hstep_reach h (Finset.mem_filter.mp hh.1).2
                simpa [hh.2, sub_eq_add_neg] using hreach
              · rw [Finset.mem_coe, Finset.mem_filter] at h₁m h₂m
                funext i
                refine Fin.cases ?_ (fun i' => congrFun heq i') i
                rw [h₁m.2, h₂m.2]
            have hpow : (2 : ℝ) ^ (R + 1) = 2 * (2 : ℝ) ^ R := by rw [pow_succ]; ring
            rw [hpow]
            have hcardR : (S.card : ℝ) ≤
                ((Finset.univ.filter fun h' : Fin R →
                  Bool => ReachesTargets c Δ R h' (x + 1) q).card : ℝ) +
                ((Finset.univ.filter fun h' : Fin R →
                  Bool => ReachesTargets c Δ R h' (x - 1) q).card : ℝ) := by
              exact_mod_cast (hS_card ▸ Nat.add_le_add hST_le hSF_le)
            have h2R : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
            calc (S.card : ℝ) / (2 * (2 : ℝ) ^ R)
                ≤ (((Finset.univ.filter fun h' : Fin R → Bool =>
                    ReachesTargets c Δ R h' (x + 1) q).card : ℝ) +
                  ((Finset.univ.filter fun h' : Fin R → Bool =>
                    ReachesTargets c Δ R h' (x - 1) q).card : ℝ)) / (2 * (2 : ℝ) ^ R) :=
                  div_le_div_of_nonneg_right hcardR (by positivity)
              _ = _ := by ring
          -- Check `(1/2) * Ψ(x+1, q) + (1/2) * Ψ(x-1, q) ≤ exp(θ² / 2) * Ψ(x, q)` using `Cslib`!
          have hmgf : (1 / 2 : ℝ) * Real.exp (-θ) + (1 / 2 : ℝ) * Real.exp θ ≤
            Real.exp (θ ^ 2 / 2) := by
            have h := Cslib.one_sub_mul_exp_add_mul_exp_le (p :=
              1 / 2) (by norm_num) (by norm_num) (2 * θ)
            have h1 : (1 - (1 / 2 : ℝ)) * Real.exp (-(2 * θ) * (1 / 2)) +
                (1 / 2 : ℝ) * Real.exp ((2 * θ) * (1 - 1 / 2)) =
                (1 / 2 : ℝ) * Real.exp (-θ) + (1 / 2 : ℝ) * Real.exp θ := by
              congr 1
              · congr 1
                · ring
                · congr 1; ring
              · congr 1; congr 1; ring
            have h2 : Real.exp ((2 * θ) ^ 2 / 8) = Real.exp (θ ^ 2 / 2) := by congr 1; ring
            linarith
          have hpsi_step : (1 / 2 : ℝ) * potentialPsi c Δ θ (x + 1) q +
              (1 / 2 : ℝ) * potentialPsi c Δ θ (x - 1) q ≤
              Real.exp (θ ^ 2 / 2) * potentialPsi c Δ θ x q := by
            by_cases hev : Even q
            · simp only [potentialPsi, hq, hev, ↓reduceDIte, ↓reduceIte]
              have h1 : 1 ≤ Real.exp (θ ^ 2 / 2) := Real.one_le_exp (by positivity)
              nlinarith [Real.exp_pos (-2 * (Δ : ℝ) * θ * ((k - q / 2 : ℕ) : ℝ))]
            · simp only [potentialPsi, hq, hev, ↓reduceDIte, ↓reduceIte]
              set j := q / 2
              set σ : ℝ := if c ⟨2 * j, by omega⟩ ≤ c ⟨2 * j + 1, by omega⟩ then 1 else -1
              have hσ1 : σ = 1 ∨ σ = -1 := by simp only [σ]; split_ifs <;> simp
              have hplus : Real.exp (θ * (σ * (((x + 1 : ℤ) : ℝ) - (c ⟨2 * j + 1, by omega⟩ : ℝ)) +
                (Δ : ℝ))) =
                  Real.exp (σ * θ) *
                    Real.exp (θ * (σ * ((x : ℝ) - (c ⟨2 * j + 1, by omega⟩ : ℝ)) + (Δ : ℝ))) := by
                rw [← Real.exp_add]; congr 1; push_cast; ring
              have hminus : Real.exp (θ * (σ * (((x - 1 : ℤ) : ℝ) - (c ⟨2 * j + 1, by omega⟩ : ℝ)) +
                (Δ : ℝ))) =
                  Real.exp (-(σ * θ)) *
                    Real.exp (θ * (σ * ((x : ℝ) - (c ⟨2 * j + 1, by omega⟩ : ℝ)) + (Δ : ℝ))) := by
                rw [← Real.exp_add]; congr 1; push_cast; ring
              rw [hplus, hminus]
              have hsym : (1 / 2 : ℝ) * Real.exp (σ * θ) + (1 / 2 : ℝ) * Real.exp (-(σ * θ)) ≤
                  Real.exp (θ ^ 2 / 2) := by
                rcases hσ1 with h1 | h1 <;> rw [h1] <;> simpa [add_comm] using hmgf
              have hfac : (1 / 2 : ℝ) * (Real.exp (-2 * (Δ : ℝ) * θ * ((k - 1 - j : ℕ) : ℝ)) *
                    (Real.exp (σ * θ) * Real.exp (θ * (σ * ((x : ℝ) - (c ⟨2 * j +
                      1, by omega⟩ : ℝ)) + (Δ : ℝ))))) +
                  (1 / 2 : ℝ) * (Real.exp (-2 * (Δ : ℝ) * θ * ((k - 1 - j : ℕ) : ℝ)) *
                    (Real.exp (-(σ * θ)) * Real.exp (θ * (σ * ((x : ℝ) - (c ⟨2 * j +
                      1, by omega⟩ : ℝ)) + (Δ : ℝ))))) =
                  ((1 / 2 : ℝ) * Real.exp (σ * θ) + (1 / 2 : ℝ) * Real.exp (-(σ * θ))) *
                    (Real.exp (-2 * (Δ : ℝ) * θ * ((k - 1 - j : ℕ) : ℝ)) *
                      Real.exp (θ * (σ * ((x : ℝ) - (c ⟨2 * j + 1, by omega⟩ : ℝ)) +
                        (Δ : ℝ)))) := by
                ring
              rw [hfac]
              exact mul_le_mul_of_nonneg_right hsym (by positivity)
          have h1 := ih_R (x + 1) q
          have h2 := ih_R (x - 1) q
          have hexp_succ : Real.exp ((R : ℝ) * θ ^ 2 / 2) * Real.exp (θ ^ 2 / 2) =
              Real.exp (((R + 1 : ℕ) : ℝ) * θ ^ 2 / 2) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
          calc walkProb (R + 1) (fun h => ReachesTargets c Δ (R + 1) h x q)
              ≤ (1 / 2 : ℝ) * walkProb R (fun h' => ReachesTargets c Δ R h' (x + 1) q) +
                (1 / 2 : ℝ) * walkProb R (fun h' => ReachesTargets c Δ R h' (x - 1) q) :=
                  hprob_split
            _ ≤ (1 / 2 : ℝ) * (Real.exp ((R : ℝ) * θ ^ 2 / 2) * potentialPsi c Δ θ (x + 1) q) +
                (1 / 2 : ℝ) * (Real.exp ((R : ℝ) * θ ^ 2 / 2) * potentialPsi c Δ θ (x - 1) q) :=
                  add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
                    (mul_le_mul_of_nonneg_left h2 (by norm_num))
            _ = Real.exp ((R : ℝ) * θ ^ 2 / 2) *
                  ((1 / 2 : ℝ) * potentialPsi c Δ θ (x + 1) q +
                   (1 / 2 : ℝ) * potentialPsi c Δ θ (x - 1) q) := by ring
            _ ≤ Real.exp ((R : ℝ) * θ ^ 2 / 2) * (Real.exp (θ ^ 2 / 2) * potentialPsi c Δ θ x q) :=
                mul_le_mul_of_nonneg_left hpsi_step (Real.exp_pos _).le
            _ = Real.exp (((R + 1 : ℕ) : ℝ) * θ ^ 2 / 2) * potentialPsi c Δ θ x q := by
                rw [← mul_assoc, hexp_succ]
    simpa using haux (2 * k - q) q rfl

/-- If `frechetDist (walk g) (walk h) < Δ` and `g` has `k` monotone target times `a_0 < b_0 ≤ ...`,
then `ReachesTargets` holds for `h` starting from `0` at state `0`. -/
theorem reachesTargets_of_frechetDist_lt {l r k Δ : ℕ}
    {g : Fin l → Bool} {h : Fin r → Bool}
    (τ : Fin (2 * k) → Fin (l + 1)) (hτ : Monotone τ)
    (hdist : frechetDist (fun i => (walk g i : ℝ)) (fun j => (walk h j : ℝ)) < (Δ : ℝ)) :
    ReachesTargets (fun m => walk g (τ m)) Δ r h 0 0 := by
  obtain ⟨π, hπ⟩ := frechetDist_lt_iff.mp hdist
  -- Every value `v : Fin (l + 1)` is hit by `π.α` (since `π.α 0 = 0`, `π.α last = l`, step ≤ 1).
  have hsurj : ∀ v : Fin (l + 1), ∃ t : Fin (l + r + 1), π.α t = v := by
    intro v
    have hex : ∃ t : ℕ, ∃ ht : t < l + r + 1, v.val ≤ (π.α ⟨t, ht⟩).val :=
      ⟨l + r, Nat.lt_succ_self _, by
        have : (⟨l + r, Nat.lt_succ_self _⟩ : Fin (l + r + 1)) = Fin.last (l + r) := rfl
        rw [this, π.α_last]
        simp only [Fin.val_last]
        exact Nat.le_of_lt_succ v.isLt⟩
    let t := Nat.find hex
    have ht_spec := Nat.find_spec hex
    have ht_lt : t < l + r + 1 := ht_spec.1
    refine ⟨⟨t, ht_spec.1⟩, Fin.ext (le_antisymm ?_ ht_spec.2)⟩
    by_cases ht0 : t = 0
    · have h0 : (⟨t, ht_spec.1⟩ : Fin (l + r + 1)) = 0 := Fin.ext ht0
      rw [h0, π.α_zero]; simp
    · let prev : Fin (l + r) := ⟨t - 1, by omega⟩
      have hlt : (π.α prev.castSucc).val < v.val := by
        by_contra hge
        push Not at hge
        exact Nat.find_min hex (show t - 1 < t by omega) ⟨by omega, hge⟩
      have hstep := (π.step prev).2.2.1
      have hsucc : prev.succ = ⟨t, ht_spec.1⟩ := Fin.ext (by simp [prev]; omega)
      rw [hsucc] at hstep
      omega
  -- Choose the earliest hitting time `hit v` of each `v : Fin (l + 1)`; it is monotone in `v`!
  let hit (v : Fin (l + 1)) : Fin (l + r + 1) :=
    ⟨Nat.find (show ∃ t, ∃ ht : t < l + r + 1, v.val ≤ (π.α ⟨t, ht⟩).val from
      let ⟨t, ht⟩ := hsurj v; ⟨t.val, t.isLt, by simp [ht]⟩),
     (Nat.find_spec (show ∃ t, ∃ ht : t < l + r + 1, v.val ≤ (π.α ⟨t, ht⟩).val from
      let ⟨t, ht⟩ := hsurj v; ⟨t.val, t.isLt, by simp [ht]⟩)).1⟩
  have hhit_eq : ∀ v : Fin (l + 1), π.α (hit v) = v := by
    intro v
    have hge := (Nat.find_spec (show ∃ t, ∃ ht : t < l + r + 1, v.val ≤ (π.α ⟨t, ht⟩).val from
      let ⟨t, ht⟩ := hsurj v; ⟨t.val, t.isLt, by simp [ht]⟩)).2
    refine Fin.ext (le_antisymm ?_ hge)
    by_cases h0 : (hit v).val = 0
    · have : hit v = 0 := Fin.ext h0
      rw [this, π.α_zero]; simp
    · let prev : Fin (l + r) := ⟨(hit v).val - 1, by have := (hit v).isLt; omega⟩
      have hlt : (π.α prev.castSucc).val < v.val := by
        by_contra hge'
        push Not at hge'
        have hlt_hit : prev.val < (hit v).val := by dsimp only [prev]; omega
        have hprev_lt : prev.val < l + r + 1 := by have := prev.isLt; omega
        exact Nat.find_min (show ∃ t, ∃ ht : t < l + r + 1, v.val ≤ (π.α ⟨t, ht⟩).val from
          let ⟨t, ht⟩ := hsurj v; ⟨t.val, t.isLt, by simp [ht]⟩)
          hlt_hit ⟨hprev_lt, hge'⟩
      have hstep := (π.step prev).2.2.1
      have hsucc : prev.succ = hit v := Fin.ext (by dsimp only [prev, Fin.succ]; omega)
      rw [hsucc] at hstep
      omega
  have hhit_mono : Monotone hit := fun v₁ v₂ hv =>
    Nat.find_min' _ ⟨(hit v₂).isLt, hv.trans (by rw [hhit_eq v₂])⟩
  refine ⟨fun m => π.β (hit (τ m)), fun m₁ m₂ _ hle => π.β_mono (hhit_mono (hτ hle)), fun m _ => ?_⟩
  have h1 := hπ (hit (τ m))
  rw [hhit_eq (τ m)] at h1
  rw [zero_add, abs_sub_comm]
  exact h1

/-- Hoeffding tail for `M` independent length-`L` blocks of a walk `g : Fin l → Bool`
(`M * L ≤ l`): if each block hits predicate `P` with probability `p ≥ 1 / 12`, then fewer than
`M / 24` blocks hit `P` with probability at most `exp(-M / 288)`. -/
theorem walkProb_few_good_blocks_le {l M L : ℕ} (hML : M * L ≤ l)
    (P : (Fin L → Bool) → Prop) [DecidablePred P]
    (hp : (1 / 12 : ℝ) ≤ walkProb L P) :
    walkProb l (fun g =>
      (Finset.univ.filter fun j : Fin M =>
        P (fun u : Fin L => g ⟨j.val * L + u.val, by
          have := j.isLt; have := u.isLt
          have : (j.val + 1) * L ≤ M * L := Nat.mul_le_mul_right L (by omega)
          nlinarith⟩)).card < M / 24) ≤
      Real.exp (-(M : ℝ) / 288) := by
  classical
  set p := walkProb L P
  have hp0 : 0 ≤ p := by dsimp only [p]; rw [walkProb_eq_div]; positivity
  have hp1 : p ≤ 1 := by
    dsimp only [p]
    rw [walkProb_eq_div, div_le_one (by positivity)]
    exact_mod_cast (Finset.card_le_univ _).trans_eq (by simp)
  -- Express the count of `g : Fin l → Bool` with exact block-hit set `I : Finset (Fin M)`.
  let block (g : Fin l → Bool) (j : Fin M) (u : Fin L) : Bool :=
    g ⟨j.val * L + u.val, by
      have := j.isLt; have := u.isLt
      have : (j.val + 1) * L ≤ M * L := Nat.mul_le_mul_right L (by omega)
      nlinarith⟩
  let rem (g : Fin l → Bool) (u : Fin (l - M * L)) : Bool :=
    g ⟨M * L + u.val, by have := u.isLt; omega⟩
  have hL0_or : L = 0 ∨ 1 ≤ L := by omega
  -- Equivalence `(Fin l → Bool) ≃ (Fin (l - M * L) → Bool) × (Fin M → Fin L → Bool)`.
  let e : (Fin l → Bool) ≃ (Fin (l - M * L) → Bool) × (Fin M → Fin L → Bool) :=
    { toFun := fun g => (rem g, block g)
      invFun := fun q x =>
        if h : x.val < M * L then
          q.2 ⟨x.val / L, by
            have hLpos : 0 < L := by
              by_contra h0; simp only [Nat.eq_zero_of_not_pos h0, mul_zero] at h; omega
            exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
            ⟨x.val % L, Nat.mod_lt _ (by
              by_contra h0; simp only [Nat.eq_zero_of_not_pos h0, mul_zero] at h; omega)⟩
        else q.1 ⟨x.val - M * L, by omega⟩
      left_inv := fun g => by
        funext x
        by_cases h : x.val < M * L
        · have hLpos : 0 < L := by
            by_contra h0; simp only [Nat.eq_zero_of_not_pos h0, mul_zero] at h; omega
          simp only [h, ↓reduceDIte, block]
          congr 1; ext; simp [Nat.div_add_mod']
        · simp only [h, ↓reduceDIte, rem]
          congr 1; ext; simp; omega
      right_inv := fun q => by
        refine Prod.ext (funext fun u => ?_) (funext fun j => funext fun u => ?_)
        · have h : ¬ M * L + u.val < M * L := by omega
          dsimp only [rem]
          simp only [h, ↓reduceDIte]
          exact congrArg q.1 (Fin.ext (by simp))
        · have hLpos : 0 < L := lt_of_le_of_lt (Nat.zero_le _) u.isLt
          have hlt : j.val * L + u.val < M * L := by
            have : (j.val + 1) * L ≤ M * L := Nat.mul_le_mul_right L (by omega)
            nlinarith [u.isLt]
          dsimp only [block]
          simp only [hlt, ↓reduceDIte]
          have hdiv : (j.val * L + u.val) / L = j.val := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hLpos, Nat.div_eq_of_lt u.isLt, zero_add]
          have hmod : (j.val * L + u.val) % L = u.val := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.isLt]
          have hj : (⟨(j.val * L + u.val) / L,
              Nat.div_lt_of_lt_mul (by rw [mul_comm L M]; exact hlt)⟩ : Fin M) = j := Fin.ext hdiv
          have hu : (⟨(j.val * L + u.val) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = u := Fin.ext hmod
          rw [hj, hu] }
  set goodB := (Finset.univ.filter P).card
  set badB := (Finset.univ.filter fun w : Fin L → Bool => ¬ P w).card
  have hsum_gb : goodB + badB = 2 ^ L := by
    have h := Finset.card_filter_add_card_filter_not (s :=
      (Finset.univ : Finset (Fin L → Bool))) (p := P)
    simpa [goodB, badB] using h
  have hp_eq : p = (goodB : ℝ) / (2 : ℝ) ^ L := by dsimp only [p]; rw [walkProb_eq_div]
  have h1mp_eq : 1 - p = (badB : ℝ) / (2 : ℝ) ^ L := by
    rw [hp_eq]
    have h2 : (goodB : ℝ) + (badB : ℝ) = (2 : ℝ) ^ L := by exact_mod_cast hsum_gb
    field_simp; linarith
  -- Partition `goodCount < M / 24` by the exact subset `I : Finset (Fin M)` of good blocks.
  have hfiber_I : ∀ I : Finset (Fin M),
      ((Finset.univ.filter fun g : Fin l → Bool =>
          (Finset.univ.filter fun j : Fin M => P (block g j)) = I).card : ℝ) / (2 : ℝ) ^ l =
        p ^ I.card * (1 - p) ^ (M - I.card) := by
    intro I
    let S_j (j : Fin M) : Finset (Fin L → Bool) :=
      if j ∈ I then Finset.univ.filter P else Finset.univ.filter fun w => ¬ P w
    have hcard_eq : (Finset.univ.filter fun g : Fin l → Bool =>
          (Finset.univ.filter fun j : Fin M => P (block g j)) = I).card =
        2 ^ (l - M * L) * ∏ j : Fin M, (S_j j).card := by
      have hprod_card : ((Finset.univ : Finset (Fin (l - M * L) → Bool)) ×ˢ
            Fintype.piFinset S_j).card = 2 ^ (l - M * L) * ∏ j : Fin M, (S_j j).card := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, Fintype.card_piFinset]
      rw [← hprod_card]
      refine Finset.card_bij (fun g _ => e g) (fun g hg => ?_) (fun g₁ _ g₂ _ h => e.injective h)
        (fun q hq => ⟨e.symm q, ?_, e.apply_symm_apply q⟩)
      · rw [Finset.mem_product]
        refine ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr fun j => ?_⟩
        have hI := (Finset.mem_filter.mp hg).2
        by_cases hj : j ∈ I
        · simp only [S_j, hj, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, e,
          Equiv.coe_fn_mk]
          have : j ∈ Finset.univ.filter (fun j' : Fin M => P (block g j')) := hI.symm ▸ hj
          exact (Finset.mem_filter.mp this).2
        · simp only [S_j, hj, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, e,
          Equiv.coe_fn_mk]
          have : j ∉ Finset.univ.filter (fun j' : Fin M => P (block g j')) := hI.symm ▸ hj
          simpa using this
      · rw [Finset.mem_product] at hq
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hb : block (e.symm q) = q.2 := congrArg Prod.snd (e.apply_symm_apply q)
        rw [hb]
        ext j
        have hqj := Fintype.mem_piFinset.mp hq.2 j
        by_cases hj : j ∈ I
        · simp only [S_j, hj, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true] at hqj ⊢
          exact hqj
        · simp only [S_j, hj, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_false] at hqj ⊢
          exact hqj
    rw [hcard_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]
    have hprod_split : (∏ j : Fin M, ((S_j j).card : ℝ)) =
        (goodB : ℝ) ^ I.card * (badB : ℝ) ^ (M - I.card) := by
      rw [← Finset.prod_mul_prod_compl I]
      have h1 : ∏ j ∈ I, ((S_j j).card : ℝ) = (goodB : ℝ) ^ I.card := by
        calc ∏ j ∈ I, ((S_j j).card : ℝ)
            = ∏ _j ∈ I, (goodB : ℝ) := Finset.prod_congr rfl fun j hj => by simp [S_j, hj, goodB]
          _ = (goodB : ℝ) ^ I.card := Finset.prod_const _
      have h2 : ∏ j ∈ Iᶜ, ((S_j j).card : ℝ) = (badB : ℝ) ^ (M - I.card) := by
        calc ∏ j ∈ Iᶜ, ((S_j j).card : ℝ)
            = ∏ _j ∈ Iᶜ, (badB : ℝ) := Finset.prod_congr rfl fun j hj => by
                have hni : j ∉ I := Finset.mem_compl.mp hj
                simp [S_j, hni, badB]
          _ = (badB : ℝ) ^ (M - I.card) := by
                rw [Finset.prod_const, Finset.card_compl, Fintype.card_fin]
      rw [h1, h2]
    rw [hprod_split, h1mp_eq, hp_eq, div_pow, div_pow, Nat.cast_ofNat]
    have hpow_l : (2 : ℝ) ^ l = (2 : ℝ) ^ (l - M * L) * ((2 : ℝ) ^ L) ^ M := by
      rw [← pow_mul, ← pow_add, mul_comm L M, Nat.sub_add_cancel hML]
    have hpow_M : ((2 : ℝ) ^ L) ^ M = ((2 : ℝ) ^ L) ^ I.card * ((2 : ℝ) ^ L) ^ (M - I.card) := by
      rw [← pow_add, Nat.add_sub_of_le (Finset.card_le_univ I |>.trans_eq (Fintype.card_fin M))]
    rw [hpow_l, hpow_M]
    field_simp
  -- Sum over `k < M / 24` and `I` of cardinality `k`, then apply `Cslib` Hoeffding!
  rw [walkProb_eq_div]
  have hpart_k : (Finset.univ.filter fun g : Fin l → Bool =>
        (Finset.univ.filter fun j : Fin M => P (block g j)).card < M / 24) =
      ((Finset.range (M + 1)).filter fun k => k < M / 24).biUnion fun k =>
        ((Finset.univ : Finset (Fin M)).powersetCard k).biUnion fun I =>
          Finset.univ.filter fun g : Fin l → Bool =>
            (Finset.univ.filter fun j : Fin M => P (block g j)) = I := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hlt
      let I := Finset.univ.filter fun j : Fin M => P (block g j)
      have hIle : I.card ≤ M := (Finset.card_le_univ I).trans_eq (Fintype.card_fin M)
      exact ⟨I.card, ⟨by omega, hlt⟩, I, rfl, rfl⟩
    · rintro ⟨k, ⟨_, hlt⟩, I, hIk, hEq⟩
      rw [hEq, hIk]; exact hlt
  have hprob_sum : (((Finset.univ.filter fun g : Fin l → Bool =>
        (Finset.univ.filter fun j : Fin M => P (block g j)).card < M / 24).card : ℝ) /
        (2 : ℝ) ^ l) =
      ∑ k ∈ (Finset.range (M + 1)).filter (fun k => k < M / 24),
        (M.choose k : ℝ) * p ^ k * (1 - p) ^ (M - k) := by
    rw [hpart_k, Finset.card_biUnion]
    · rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.card_biUnion]
      · rw [Nat.cast_sum, Finset.sum_div]
        calc ∑ I ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
              ((Finset.univ.filter fun g : Fin l → Bool =>
                (Finset.univ.filter fun j : Fin M => P (block g j)) = I).card : ℝ) / (2 : ℝ) ^ l
            = ∑ I ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
                p ^ k * (1 - p) ^ (M - k) :=
              Finset.sum_congr rfl fun I hI => by
                rw [hfiber_I I, (Finset.mem_powersetCard.mp hI).2]
          _ = (M.choose k : ℝ) * p ^ k * (1 - p) ^ (M - k) := by
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]; ring
      · intro I₁ _ I₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro g h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro g h1 h2
      obtain ⟨I₁, hI₁, hEq₁⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨I₂, hI₂, hEq₂⟩ := Finset.mem_biUnion.mp h2
      have hIeq : I₁ = I₂ :=
        (Finset.mem_filter.mp hEq₁).2.symm.trans (Finset.mem_filter.mp hEq₂).2
      exact hne ((Finset.mem_powersetCard.mp hI₁).2.symm.trans
        (hIeq ▸ (Finset.mem_powersetCard.mp hI₂).2))
  rw [hprob_sum]
  have hsub_hoeff : ((Finset.range (M + 1)).filter fun k => k < M / 24) ⊆
      (Finset.range (M + 1)).filter fun k : ℕ => (M : ℝ) / 24 ≤ (M : ℝ) * p - (k : ℝ) := by
    intro k hk
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨hk.1, ?_⟩
    have hk_le : (k : ℝ) ≤ (M : ℝ) / 24 := by
      have h1 : 24 * k ≤ M := by omega
      have h2 : 24 * (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast h1
      linarith
    nlinarith [hp]
  have hhoeff := Cslib.sum_filter_le_mul_sub_choose_mul_pow_le M (p := p) (t := (M : ℝ) / 24)
    hp0 hp1 (by positivity)
  calc ∑ k ∈ (Finset.range (M + 1)).filter (fun k => k < M / 24),
          (M.choose k : ℝ) * p ^ k * (1 - p) ^ (M - k)
      ≤ ∑ k ∈ (Finset.range (M + 1)).filter (fun k : ℕ => (M : ℝ) / 24 ≤ (M : ℝ) * p - (k : ℝ)),
          (M.choose k : ℝ) * p ^ k * (1 - p) ^ (M - k) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_hoeff fun _ _ _ => by
          have : 0 ≤ 1 - p := sub_nonneg.mpr hp1; positivity
    _ ≤ Real.exp (-2 * ((M : ℝ) / 24) ^ 2 / (M : ℝ)) := hhoeff
    _ ≤ Real.exp (-(M : ℝ) / 288) := by
        refine Real.exp_le_exp.mpr ?_
        by_cases hM0 : M = 0
        · simp [hM0]
        · have hMpos : (0 : ℝ) < M := by positivity
          have : -2 * ((M : ℝ) / 24) ^ 2 / (M : ℝ) = -(M : ℝ) / 288 := by field_simp; ring
          linarith


end RandomWalkBounds

end CslibFrontier.Probability.RandomWalkMoments
