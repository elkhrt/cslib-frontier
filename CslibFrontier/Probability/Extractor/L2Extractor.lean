module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `(ε, δ)`-Biased Sets and `L₂`-Extractors

This module defines `(ε, δ)`-biased subsets of the Boolean hypercube `{0, 1}^n` and
`(k, ℓ)`-`L₂`-extractors with error `2^{-r}`, and proves that the parity matrix
`M(a, x) = (-1)^{a · x}` of any `(ε, δ)`-biased set yields an `L₂`-extractor in both its forward
and transpose orientations.

## Main definitions

* `CslibFrontier.Probability.boolInnerProd`: mod-2 inner product on `Fin n → Bool`.
* `CslibFrontier.Probability.paritySign`: `±1` character `(-1)^b`.
* `CslibFrontier.Probability.IsEpsDeltaBiased`: `(ε, δ)`-biased subsets of `{0, 1}^n`.
* `CslibFrontier.Probability.avgL1Norm`, `avgL2Norm`, `avgInner`: uniform-average `L₁`/`L₂` norms
  and inner product on a finite domain.
* `CslibFrontier.Probability.IsL2Extractor`: `(k, ℓ)`-`L₂`-extractors with error `2^{-r}`.

## Main results

* `CslibFrontier.Probability.l2Extractor_of_epsDeltaBiased`: forward parity matrix of an
  `(ε, δ)`-biased set is an `L₂`-extractor.
* `CslibFrontier.Probability.l2Extractor_transpose_of_epsDeltaBiased`: transpose parity matrix of
  an `(ε, δ)`-biased set is an `L₂`-extractor.
-/

public section

namespace CslibFrontier.Probability

open scoped BigOperators

/-- Mod-2 inner product `a · x` of two binary vectors `a, x : Fin n → Bool`. -/
@[expose]
def boolInnerProd {n : ℕ} (a x : Fin n → Bool) : Bool :=
  decide (Odd (Finset.univ.filter fun i : Fin n => a i = true ∧ x i = true).card)

/-- Sign character `(-1)^b ∈ {-1, 1}` of a boolean `b`. -/
@[expose]
def paritySign (b : Bool) : ℝ :=
  if b then -1 else 1

/-- `paritySign` turns `xor` into multiplication. -/
theorem paritySign_xor (a b : Bool) : paritySign (xor a b) = paritySign a * paritySign b := by
  cases a <;> cases b <;> norm_num [paritySign]

/-- `boolInnerProd` is symmetric. -/
theorem boolInnerProd_comm {n : ℕ} (a x : Fin n → Bool) :
    boolInnerProd a x = boolInnerProd x a := by
  simp only [boolInnerProd]
  congr 3
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_comm

/-- `boolInnerProd` is linear in its second argument with respect to bitwise `xor`. -/
theorem boolInnerProd_xor_right {n : ℕ} (a x y : Fin n → Bool) :
    boolInnerProd a (fun i => xor (x i) (y i)) = xor (boolInnerProd a x) (boolInnerProd a y) := by
  have hodd_succ : ∀ k : ℕ, decide (Odd (k + 1)) = !(decide (Odd k)) := fun k => by
    by_cases h : Odd k <;> simp [Nat.odd_add, h]
  have hxor_not : ∀ b1 b2 : Bool,
      ((!(xor b1 b2)) = xor b1 (!b2)) ∧ ((!(xor b1 b2)) = xor (!b1) b2) ∧
        (xor b1 b2 = xor (!b1) (!b2)) := by
    decide
  have hsub : ∀ S : Finset (Fin n),
      decide (Odd (S.filter fun i => xor (x i) (y i) = true).card) =
        xor (decide (Odd (S.filter fun i => x i = true).card))
          (decide (Odd (S.filter fun i => y i = true).card)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      simp only [Finset.filter_insert] at ih ⊢
      have hnot : ∀ z : Fin n → Bool, i ∉ S.filter fun j => z j = true := fun z h =>
        hi (Finset.mem_filter.mp h).1
      cases hx : x i <;> cases hy : y i <;>
        simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, Finset.card_insert_of_notMem (hnot _), hodd_succ, ih]
      · exact (hxor_not _ _).1
      · exact (hxor_not _ _).2.1
      · exact (hxor_not _ _).2.2
  have hfilt : ∀ z : Fin n → Bool,
      (Finset.univ.filter fun i : Fin n => a i = true ∧ z i = true) =
        (Finset.univ.filter fun i : Fin n => a i = true).filter fun i => z i = true := by
    intro z; ext i; simp
  simp only [boolInnerProd, hfilt]
  exact hsub (Finset.univ.filter fun i : Fin n => a i = true)

/-- `boolInnerProd` is linear in its first argument with respect to bitwise `xor`. -/
theorem boolInnerProd_xor_left {n : ℕ} (a b x : Fin n → Bool) :
    boolInnerProd (fun i => xor (a i) (b i)) x = xor (boolInnerProd a x) (boolInnerProd b x) := by
  rw [boolInnerProd_comm, boolInnerProd_xor_right, boolInnerProd_comm x a, boolInnerProd_comm x b]

/-- A nonempty subset `T ⊆ {0, 1}^n` is `(ε, δ)`-biased if
at most `δ * 2^n` vectors `a ∈ {0, 1}^n` satisfy `|E_{x ∈ T}[(-1)^{a · x}]| > ε`. -/
@[expose]
def IsEpsDeltaBiased {n : ℕ} (T : Finset (Fin n → Bool)) (ε δ : ℝ) : Prop :=
  T.Nonempty ∧
  ((Finset.univ.filter fun a : Fin n → Bool =>
    ε < |(∑ x ∈ T, paritySign (boolInnerProd a x)) / (T.card : ℝ)|).card : ℝ) ≤
    δ * (2 : ℝ) ^ n

/-- Uniform-average `L₁` norm `‖f‖₁ = E_{x ← X}[|f(x)|]`. -/
@[expose]
noncomputable def avgL1Norm {X : Type*} [Fintype X] (f : X → ℝ) : ℝ :=
  (∑ x : X, |f x|) / (Fintype.card X : ℝ)

/-- Uniform-average `L₂` norm `‖f‖₂ = (E_{x ← X}[|f(x)|²])^{1/2}`. -/
@[expose]
noncomputable def avgL2Norm {X : Type*} [Fintype X] (f : X → ℝ) : ℝ :=
  Real.sqrt ((∑ x : X, (f x) ^ 2) / (Fintype.card X : ℝ))

/-- Uniform-average inner product `⟨g, f⟩ = E_{x ← X}[g(x) f(x)]`. -/
@[expose]
noncomputable def avgInner {X : Type*} [Fintype X] (g f : X → ℝ) : ℝ :=
  (∑ x : X, g x * f x) / (Fintype.card X : ℝ)

/-- A `±1`-valued matrix `M : A × X → {-1, 1}` is a
`(k, ℓ)`-`L₂`-extractor with error `2^{-r}` if for every nonnegative `f : X → ℝ` with
`‖f‖₁ > 0` and `‖f‖₂ / ‖f‖₁ ≤ 2^ℓ`, at most `2^{-k} * |A|` rows `a ∈ A` satisfy
`|⟨M_a, f⟩| / ‖f‖₁ ≥ 2^{-r}`. -/
@[expose]
def IsL2Extractor {A X : Type*} [Fintype A] [Fintype X] (M : A → X → ℝ) (k ℓ r : ℝ) : Prop :=
  (∀ a x, M a x = 1 ∨ M a x = -1) ∧
  ∀ f : X → ℝ, (∀ x, 0 ≤ f x) → 0 < avgL1Norm f → avgL2Norm f / avgL1Norm f ≤ (2 : ℝ) ^ ℓ →
    ((Finset.univ.filter fun a : A =>
      (2 : ℝ) ^ (-r) ≤ |avgInner (M a) f| / avgL1Norm f).card : ℝ) ≤
      (2 : ℝ) ^ (-k) * (Fintype.card A : ℝ)


/-- Forward `L₂`-extractor construction from an `(ε, δ)`-biased set:
if `T ⊆ {0, 1}^n` is `(ε, δ)`-biased and `2^{2 r} * (ε + δ * 2^{2 ℓ}) ≤ 2^{-k}`, then the parity
matrix `M : T × {0, 1}^n → {-1, 1}`, `M(a, x) = (-1)^{a · x}`, is a `(k, ℓ)`-`L₂`-extractor with
error `2^{-r}`. -/
theorem l2Extractor_of_epsDeltaBiased {n : ℕ} {T : Finset (Fin n → Bool)} {ε δ k ℓ r : ℝ}
    (hbias : IsEpsDeltaBiased T ε δ) (hε0 : 0 ≤ ε)
    (hparam : (2 : ℝ) ^ (2 * r) * (ε + δ * (2 : ℝ) ^ (2 * ℓ)) ≤ (2 : ℝ) ^ (-k)) :
    IsL2Extractor (fun (a : ↥T) (x : Fin n → Bool) => paritySign (boolInnerProd a.1 x)) k ℓ r := by
  classical
  refine ⟨fun a x => by cases h : boolInnerProd a.1 x <;> simp [paritySign, h], ?_⟩
  intro f hf0 hL1_pos hL2_le
  set N : ℝ := (2 : ℝ) ^ n
  have hN_eq : (Fintype.card (Fin n → Bool) : ℝ) = N := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; simp only [N]; push_cast; rfl
  have hN_pos : 0 < N := by positivity
  have hT_pos : (0 : ℝ) < T.card := by exact_mod_cast hbias.1.card_pos
  have hT_eq : (Fintype.card ↥T : ℝ) = (T.card : ℝ) := by simp
  let g : (Fin n → Bool) → ℝ := fun x => f x / avgL1Norm f
  have hg0 : ∀ x, 0 ≤ g x := fun x => div_nonneg (hf0 x) hL1_pos.le
  have hg_sum : ∑ x : Fin n → Bool, g x = N := by
    dsimp only [g, avgL1Norm]
    rw [← Finset.sum_div, hN_eq]
    have hsum_pos : 0 < ∑ x : Fin n → Bool, f x := by
      have h1 : ∑ x : Fin n → Bool, |f x| = ∑ x : Fin n → Bool, f x :=
        Finset.sum_congr rfl fun x _ => abs_of_nonneg (hf0 x)
      rw [avgL1Norm, hN_eq, h1] at hL1_pos
      exact (div_pos_iff_of_pos_right hN_pos).mp hL1_pos
    have h1 : ∑ x : Fin n → Bool, |f x| = ∑ x : Fin n → Bool, f x :=
      Finset.sum_congr rfl fun x _ => abs_of_nonneg (hf0 x)
    rw [h1]
    field_simp
  have hg_sq : (∑ x : Fin n → Bool, (g x) ^ 2) / N ≤ (2 : ℝ) ^ (2 * ℓ) := by
    have h1 : (avgL2Norm f / avgL1Norm f) ^ 2 ≤ ((2 : ℝ) ^ ℓ) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) hL1_pos.le) hL2_le 2
    have hL2_sq : (avgL2Norm f) ^ 2 = (∑ x : Fin n → Bool, (f x) ^ 2) / N := by
      rw [avgL2Norm, hN_eq, Real.sq_sqrt (by positivity)]
    have hpow2 : ((2 : ℝ) ^ ℓ) ^ 2 = (2 : ℝ) ^ (2 * ℓ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ℓ) 2, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    rw [div_pow, hL2_sq, hpow2] at h1
    refine le_trans (le_of_eq ?_) h1
    dsimp only [g]
    simp_rw [div_pow, ← Finset.sum_div]
    ring
  -- Second moment over `a ∈ T`: `E_{a ∈ T}[⟨M_a, g⟩²] ≤ ε + δ * 2^{2 ℓ}`.
  let Bad : Finset (Fin n → Bool) := Finset.univ.filter fun z =>
    ε < |(∑ a ∈ T, paritySign (boolInnerProd z a)) / (T.card : ℝ)|
  have h2nd : (∑ a : ↥T, (avgInner (fun x => paritySign (boolInnerProd a.1 x)) g) ^ 2) /
      (T.card : ℝ) ≤ ε + δ * (2 : ℝ) ^ (2 * ℓ) := by
    have hexpand : (∑ a : ↥T, (avgInner (fun x => paritySign (boolInnerProd a.1 x)) g) ^ 2) /
          (T.card : ℝ) =
        (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, g x * g y *
          ((∑ a ∈ T, paritySign (boolInnerProd (fun i => xor (x i) (y i)) a)) / (T.card : ℝ))) /
          (N ^ 2) := by
      have hterm : ∀ a : ↥T, (avgInner (fun x => paritySign (boolInnerProd a.1 x)) g) ^ 2 =
          (∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
            g x * g y * paritySign (boolInnerProd (fun i => xor (x i) (y i)) a.1)) / (N ^ 2) := by
        intro a
        rw [avgInner, hN_eq, div_pow, sq, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [boolInnerProd_comm _ a.1, boolInnerProd_xor_right, paritySign_xor]
        ring
      simp_rw [hterm]
      rw [← Finset.sum_div]
      have hcoe := Finset.sum_coe_sort T (fun a =>
        ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          g x * g y * paritySign (boolInnerProd (fun i => xor (x i) (y i)) a))
      rw [hcoe]
      rw [div_div, mul_comm (N ^ 2), ← div_div]
      congr 1
      calc (∑ a ∈ T, ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
              g x * g y * paritySign (boolInnerProd (fun i => xor (x i) (y i)) a)) / (T.card : ℝ)
          = (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ a ∈ T,
              g x * g y * paritySign (boolInnerProd (fun i => xor (x i) (y i)) a)) /
              (T.card : ℝ) := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ x : Fin n → Bool, (∑ y : Fin n → Bool, ∑ a ∈ T,
              g x * g y * paritySign (boolInnerProd (fun i => xor (x i) (y i)) a)) /
              (T.card : ℝ) := by
            rw [Finset.sum_div]
        _ = _ := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [← Finset.mul_sum, mul_div_assoc]
    rw [hexpand]
    -- Change variables `y = x ⊕ z` (involution for each fixed `x`).
    have hcv : ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, g x * g y *
          ((∑ a ∈ T, paritySign (boolInnerProd (fun i => xor (x i) (y i)) a)) / (T.card : ℝ)) =
        ∑ z : Fin n → Bool,
          ((∑ a ∈ T, paritySign (boolInnerProd z a)) / (T.card : ℝ)) *
            (∑ x : Fin n → Bool, g x * g (fun i => xor (x i) (z i))) := by
      have hinner : ∀ x : Fin n → Bool,
          ∑ y : Fin n → Bool, g x * g y *
            ((∑ a ∈ T, paritySign (boolInnerProd (fun i => xor (x i) (y i)) a)) / (T.card : ℝ)) =
          ∑ z : Fin n → Bool,
            ((∑ a ∈ T, paritySign (boolInnerProd z a)) / (T.card : ℝ)) *
              (g x * g (fun i => xor (x i) (z i))) := fun x => by
        let φ : (Fin n → Bool) ≃ (Fin n → Bool) :=
          { toFun := fun y i => xor (x i) (y i)
            invFun := fun z i => xor (x i) (z i)
            left_inv := fun y => by funext i; dsimp only; cases x i <;> cases y i <;> rfl
            right_inv := fun z => by funext i; dsimp only; cases x i <;> cases z i <;> rfl }
        refine Fintype.sum_equiv φ _ _ fun y => ?_
        have hy : (fun i => xor (x i) (φ y i)) = y := φ.left_inv y
        dsimp only [φ, Equiv.coe_fn_mk] at hy ⊢
        rw [hy]
        ring
      simp_rw [hinner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
    rw [hcv]
    have hsplit : ∑ z : Fin n → Bool,
          ((∑ a ∈ T, paritySign (boolInnerProd z a)) / (T.card : ℝ)) *
            (∑ x : Fin n → Bool, g x * g (fun i => xor (x i) (z i))) ≤
        ε * (N ^ 2) + (Bad.card : ℝ) * (N * (2 : ℝ) ^ (2 * ℓ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z => z ∈ Bad)]
      have h1 : ∑ z ∈ Finset.univ.filter (fun z => z ∈ Bad),
            ((∑ a ∈ T, paritySign (boolInnerProd z a)) / (T.card : ℝ)) *
              (∑ x : Fin n → Bool, g x * g (fun i => xor (x i) (z i))) ≤
          (Bad.card : ℝ) * (N * (2 : ℝ) ^ (2 * ℓ)) := by
        have hfilt : Finset.univ.filter (fun z : Fin n → Bool => z ∈ Bad) = Bad := by ext z; simp
        rw [hfilt]
        have hterm : ∀ z ∈ Bad,
            ((∑ a ∈ T, paritySign (boolInnerProd z a)) / (T.card : ℝ)) *
              (∑ x : Fin n → Bool, g x * g (fun i => xor (x i) (z i))) ≤
            N * (2 : ℝ) ^ (2 * ℓ) := by
          intro z _
          have havg_le1 : |(∑ a ∈ T, paritySign (boolInnerProd z a)) / (T.card : ℝ)| ≤ 1 := by
            rw [abs_div, abs_of_pos hT_pos, div_le_one hT_pos]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            calc ∑ a ∈ T, |paritySign (boolInnerProd z a)|
                = ∑ _a ∈ T, (1 : ℝ) := Finset.sum_congr rfl fun a _ => by
                    cases boolInnerProd z a <;> simp [paritySign]
              _ = (T.card : ℝ) := by simp
          have hcs : ∑ x : Fin n → Bool, g x * g (fun i => xor (x i) (z i)) ≤
              ∑ x : Fin n → Bool, (g x) ^ 2 := by
            have hshift : ∑ x : Fin n → Bool, (g (fun i => xor (x i) (z i))) ^ 2 =
                ∑ x : Fin n → Bool, (g x) ^ 2 := by
              let ψ : (Fin n → Bool) ≃ (Fin n → Bool) :=
                { toFun := fun x i => xor (x i) (z i)
                  invFun := fun x i => xor (x i) (z i)
                  left_inv := fun x => by funext i; dsimp only; cases x i <;> cases z i <;> rfl
                  right_inv := fun x => by funext i; dsimp only; cases x i <;> cases z i <;> rfl }
              exact Fintype.sum_equiv ψ _ _ (fun _ => rfl)
            have hsq : ∑ x : Fin n → Bool, (g x - g (fun i => xor (x i) (z i))) ^ 2 ≥ 0 :=
              Finset.sum_nonneg fun x _ => sq_nonneg _
            have hexp : ∑ x : Fin n → Bool, (g x - g (fun i => xor (x i) (z i))) ^ 2 =
                (∑ x : Fin n → Bool, (g x) ^ 2) +
                (∑ x : Fin n → Bool, (g (fun i => xor (x i) (z i))) ^ 2) -
                2 * ∑ x : Fin n → Bool, g x * g (fun i => xor (x i) (z i)) := by
              have : ∀ x : Fin n → Bool, (g x - g (fun i => xor (x i) (z i))) ^ 2 =
                  (g x) ^ 2 + (g (fun i => xor (x i) (z i))) ^ 2 -
                    2 * (g x * g (fun i => xor (x i) (z i))) := fun x => by ring
              simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [hexp, hshift] at hsq
            linarith
          have hsum_nn : 0 ≤ ∑ x : Fin n → Bool, g x * g (fun i => xor (x i) (z i)) :=
            Finset.sum_nonneg fun x _ => mul_nonneg (hg0 x) (hg0 _)
          have hsq_le : ∑ x : Fin n → Bool, (g x) ^ 2 ≤ N * (2 : ℝ) ^ (2 * ℓ) := by
            have := (div_le_iff₀ hN_pos).mp hg_sq; linarith
          calc ((∑ a ∈ T, paritySign (boolInnerProd z a)) / (T.card : ℝ)) *
                (∑ x : Fin n → Bool, g x * g (fun i => xor (x i) (z i)))
              ≤ 1 * (∑ x : Fin n → Bool, g x * g (fun i => xor (x i) (z i))) :=
                mul_le_mul_of_nonneg_right ((le_abs_self _).trans havg_le1) hsum_nn
            _ ≤ ∑ x : Fin n → Bool, (g x) ^ 2 := by linarith
            _ ≤ N * (2 : ℝ) ^ (2 * ℓ) := hsq_le
        calc ∑ z ∈ Bad, _ ≤ ∑ _z ∈ Bad, (N * (2 : ℝ) ^ (2 * ℓ)) := Finset.sum_le_sum hterm
          _ = (Bad.card : ℝ) * (N * (2 : ℝ) ^ (2 * ℓ)) := by simp
      have h2 : ∑ z ∈ Finset.univ.filter (fun z => z ∉ Bad),
            ((∑ a ∈ T, paritySign (boolInnerProd z a)) / (T.card : ℝ)) *
              (∑ x : Fin n → Bool, g x * g (fun i => xor (x i) (z i))) ≤ ε * (N ^ 2) := by
        have hle_good : ∑ z ∈ Finset.univ.filter (fun z => z ∉ Bad),
              ((∑ a ∈ T, paritySign (boolInnerProd z a)) / (T.card : ℝ)) *
                (∑ x : Fin n → Bool, g x * g (fun i => xor (x i) (z i))) ≤
            ∑ z ∈ Finset.univ.filter (fun z => z ∉ Bad),
              ε * (∑ x : Fin n → Bool, g x * g (fun i => xor (x i) (z i))) := by
          refine Finset.sum_le_sum fun z hz => ?_
          have hnot : z ∉ Bad := (Finset.mem_filter.mp hz).2
          have hle_ε : |(∑ a ∈ T, paritySign (boolInnerProd z a)) / (T.card : ℝ)| ≤ ε := by
            simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
            exact hnot
          have hsum_nn : 0 ≤ ∑ x : Fin n → Bool, g x * g (fun i => xor (x i) (z i)) :=
            Finset.sum_nonneg fun x _ => mul_nonneg (hg0 x) (hg0 _)
          exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hle_ε) hsum_nn
        refine hle_good.trans ?_
        have hsub_all : ∑ z ∈ Finset.univ.filter (fun z => z ∉ Bad),
              ε * (∑ x : Fin n → Bool, g x * g (fun i => xor (x i) (z i))) ≤
            ∑ z : Fin n → Bool, ε * (∑ x : Fin n → Bool, g x * g (fun i => xor (x i) (z i))) :=
          Finset.sum_le_univ_sum_of_nonneg fun z =>
            mul_nonneg hε0 (Finset.sum_nonneg fun x _ => mul_nonneg (hg0 x) (hg0 _))
        refine hsub_all.trans (le_of_eq ?_)
        rw [← Finset.mul_sum, Finset.sum_comm]
        have htot : ∑ x : Fin n → Bool, ∑ z : Fin n → Bool, g x * g (fun i => xor (x i) (z i)) =
            N ^ 2 := by
          have h1 : ∀ x : Fin n → Bool,
              ∑ z : Fin n → Bool, g x * g (fun i => xor (x i) (z i)) = g x * N := fun x => by
            rw [← Finset.mul_sum]
            congr 1
            let ψ : (Fin n → Bool) ≃ (Fin n → Bool) :=
              { toFun := fun z i => xor (x i) (z i)
                invFun := fun y i => xor (x i) (y i)
                left_inv := fun z => by funext i; dsimp only; cases x i <;> cases z i <;> rfl
                right_inv := fun y => by funext i; dsimp only; cases x i <;> cases y i <;> rfl }
            exact (Fintype.sum_equiv ψ _ g (fun _ => rfl)).trans hg_sum
          simp_rw [h1, ← Finset.sum_mul, hg_sum, sq]
        rw [htot]
      linarith
    have hBad_card : (Bad.card : ℝ) ≤ δ * N := hbias.2
    calc (∑ z : Fin n → Bool,
            ((∑ a ∈ T, paritySign (boolInnerProd z a)) / (T.card : ℝ)) *
              (∑ x : Fin n → Bool, g x * g (fun i => xor (x i) (z i)))) / (N ^ 2)
        ≤ (ε * (N ^ 2) + (Bad.card : ℝ) * (N * (2 : ℝ) ^ (2 * ℓ))) / (N ^ 2) :=
          div_le_div_of_nonneg_right hsplit (by positivity)
      _ ≤ (ε * (N ^ 2) + (δ * N) * (N * (2 : ℝ) ^ (2 * ℓ))) / (N ^ 2) := by
          refine div_le_div_of_nonneg_right (add_le_add le_rfl ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right hBad_card (by positivity)
      _ = ε + δ * (2 : ℝ) ^ (2 * ℓ) := by field_simp
  -- Markov's inequality on `a ∈ T` with `|⟨M_a, g⟩| ≥ 2^{-r}`.
  let Heavy : Finset ↥T := Finset.univ.filter fun a : ↥T =>
    (2 : ℝ) ^ (-r) ≤ |avgInner (fun x => paritySign (boolInnerProd a.1 x)) f| / avgL1Norm f
  have hmarkov : (Heavy.card : ℝ) * ((2 : ℝ) ^ (-r)) ^ 2 ≤
      ∑ a : ↥T, (avgInner (fun x => paritySign (boolInnerProd a.1 x)) g) ^ 2 := by
    have hsub : ∑ a ∈ Heavy, ((2 : ℝ) ^ (-r)) ^ 2 ≤
        ∑ a ∈ Heavy, (avgInner (fun x => paritySign (boolInnerProd a.1 x)) g) ^ 2 := by
      refine Finset.sum_le_sum fun a ha => ?_
      have hge := (Finset.mem_filter.mp ha).2
      have hinner_eq : avgInner (fun x => paritySign (boolInnerProd a.1 x)) g =
          avgInner (fun x => paritySign (boolInnerProd a.1 x)) f / avgL1Norm f := by
        simp only [avgInner, g]
        simp_rw [← mul_div_assoc]; rw [← Finset.sum_div, div_right_comm]
      rw [hinner_eq, ← sq_abs (avgInner _ f / avgL1Norm f), abs_div, abs_of_pos hL1_pos]
      exact pow_le_pow_left₀ (by positivity) hge 2
    calc (Heavy.card : ℝ) * ((2 : ℝ) ^ (-r)) ^ 2
        = ∑ _a ∈ Heavy, ((2 : ℝ) ^ (-r)) ^ 2 := by simp
      _ ≤ ∑ a ∈ Heavy, (avgInner (fun x => paritySign (boolInnerProd a.1 x)) g) ^ 2 := hsub
      _ ≤ ∑ a : ↥T, (avgInner (fun x => paritySign (boolInnerProd a.1 x)) g) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hpow_inv : ((2 : ℝ) ^ (-r)) ^ 2 * (2 : ℝ) ^ (2 * r) = 1 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-r)) 2, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num), show -r * (2 : ℕ) + 2 * r = 0 by push_cast; ring,
      Real.rpow_zero]
  have hmul := mul_le_mul_of_nonneg_left h2nd
    (show 0 ≤ (2 : ℝ) ^ (2 * r) * (T.card : ℝ) by positivity)
  have hleft : (Heavy.card : ℝ) ≤ (2 : ℝ) ^ (2 * r) * (T.card : ℝ) *
      ((∑ a : ↥T, (avgInner (fun x => paritySign (boolInnerProd a.1 x)) g) ^ 2) /
        (T.card : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hmarkov (show 0 ≤ (2 : ℝ) ^ (2 * r) by positivity)
    have hL : (2 : ℝ) ^ (2 * r) * ((Heavy.card : ℝ) * ((2 : ℝ) ^ (-r)) ^ 2) =
        (Heavy.card : ℝ) := by
      calc (2 : ℝ) ^ (2 * r) * ((Heavy.card : ℝ) * ((2 : ℝ) ^ (-r)) ^ 2)
          = (Heavy.card : ℝ) * (((2 : ℝ) ^ (-r)) ^ 2 * (2 : ℝ) ^ (2 * r)) := by ring
        _ = (Heavy.card : ℝ) := by rw [hpow_inv, mul_one]
    have hR : (2 : ℝ) ^ (2 * r) * (T.card : ℝ) *
          ((∑ a : ↥T, (avgInner (fun x => paritySign (boolInnerProd a.1 x)) g) ^ 2) /
            (T.card : ℝ)) =
        (2 : ℝ) ^ (2 * r) *
          ∑ a : ↥T, (avgInner (fun x => paritySign (boolInnerProd a.1 x)) g) ^ 2 := by
      field_simp
    linarith
  rw [hT_eq]
  calc (Heavy.card : ℝ)
      ≤ (2 : ℝ) ^ (2 * r) * (T.card : ℝ) * (ε + δ * (2 : ℝ) ^ (2 * ℓ)) := hleft.trans hmul
    _ = ((2 : ℝ) ^ (2 * r) * (ε + δ * (2 : ℝ) ^ (2 * ℓ))) * (T.card : ℝ) := by ring
    _ ≤ (2 : ℝ) ^ (-k) * (T.card : ℝ) := mul_le_mul_of_nonneg_right hparam hT_pos.le

/-- Transpose `L₂`-extractor construction from an `(ε, δ)`-biased set:
if `T ⊆ {0, 1}^n` is `(ε, δ)`-biased, `2^{2 ℓ + 2 r} * ε ≤ 1 / 2`, and
`2 * 2^{2 ℓ + 2 r} * δ ≤ 2^{-k}`, then the transpose parity matrix
`Mᵀ : {0, 1}^n × T → {-1, 1}`, `Mᵀ(a, s) = (-1)^{a · s}`, is a `(k, ℓ)`-`L₂`-extractor with error
`2^{-r}`. -/
theorem l2Extractor_transpose_of_epsDeltaBiased {n : ℕ} {T : Finset (Fin n → Bool)}
    {ε δ k ℓ r : ℝ} (hbias : IsEpsDeltaBiased T ε δ) (hε0 : 0 ≤ ε)
    (hε_small : (2 : ℝ) ^ (2 * ℓ + 2 * r) * ε ≤ 1 / 2)
    (hδ_small : 2 * (2 : ℝ) ^ (2 * ℓ + 2 * r) * δ ≤ (2 : ℝ) ^ (-k)) :
    IsL2Extractor (fun (a : Fin n → Bool) (s : ↥T) => paritySign (boolInnerProd a s.1)) k ℓ r := by
  classical
  refine ⟨fun a s => by cases h : boolInnerProd a s.1 <;> simp [paritySign, h], ?_⟩
  intro f hf0 hL1_pos hL2_le
  set N : ℝ := (2 : ℝ) ^ n
  have hN_eq : (Fintype.card (Fin n → Bool) : ℝ) = N := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; simp only [N]; push_cast; rfl
  have hN_pos : 0 < N := by positivity
  have hT_pos : (0 : ℝ) < T.card := by exact_mod_cast hbias.1.card_pos
  have hT_eq : (Fintype.card ↥T : ℝ) = (T.card : ℝ) := by simp
  let g : ↥T → ℝ := fun s => f s / avgL1Norm f
  have hg_sq : (∑ s : ↥T, (g s) ^ 2) / (T.card : ℝ) ≤ (2 : ℝ) ^ (2 * ℓ) := by
    have h1 : (avgL2Norm f / avgL1Norm f) ^ 2 ≤ ((2 : ℝ) ^ ℓ) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) hL1_pos.le) hL2_le 2
    have hL2_sq : (avgL2Norm f) ^ 2 = (∑ s : ↥T, (f s) ^ 2) / (T.card : ℝ) := by
      rw [avgL2Norm, hT_eq, Real.sq_sqrt (by positivity)]
    have hpow2 : ((2 : ℝ) ^ ℓ) ^ 2 = (2 : ℝ) ^ (2 * ℓ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ℓ) 2, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    rw [div_pow, hL2_sq, hpow2] at h1
    refine le_trans (le_of_eq ?_) h1
    dsimp only [g]
    simp_rw [div_pow, ← Finset.sum_div]
    ring
  let B : Finset (Fin n → Bool) := Finset.univ.filter fun a =>
    (2 : ℝ) ^ (-r) ≤ |avgInner (fun s : ↥T => paritySign (boolInnerProd a s.1)) f| / avgL1Norm f
  set β : ℝ := (B.card : ℝ) / N
  have hβ0 : 0 ≤ β := by positivity
  rcases eq_or_lt_of_le hβ0 with hβ_zero | hβ_pos
  · rw [hN_eq]
    have hB0 : (B.card : ℝ) = 0 := by
      have : (B.card : ℝ) / N = 0 := hβ_zero.symm
      exact (div_eq_zero_iff.mp this).resolve_right hN_pos.ne'
    rw [hB0]; positivity
  -- Signed indicator `h(a) = ±1_{a ∈ B}` aligned with `avgInner (M_a) g`.
  let h : (Fin n → Bool) → ℝ := fun a =>
    if a ∈ B then
      if 0 ≤ avgInner (fun s : ↥T => paritySign (boolInnerProd a s.1)) g then 1 else -1
    else 0
  have hh_abs : ∀ a, |h a| = if a ∈ B then 1 else 0 := fun a => by
    dsimp only [h]; split_ifs <;> norm_num
  have hh_sum_abs : ∑ a : Fin n → Bool, |h a| = (B.card : ℝ) := by
    simp_rw [hh_abs, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Lower bound on `E_a[h(a) * ⟨M_a, g⟩]`.
  have hlow : β * (2 : ℝ) ^ (-r) ≤
      (∑ a : Fin n → Bool, h a * avgInner (fun s : ↥T => paritySign (boolInnerProd a s.1)) g) /
        N := by
    have hterm : ∀ a : Fin n → Bool,
        h a * avgInner (fun s : ↥T => paritySign (boolInnerProd a s.1)) g =
          if a ∈ B then |avgInner (fun s : ↥T => paritySign (boolInnerProd a s.1)) g| else 0 := by
      intro a
      dsimp only [h]
      by_cases ha : a ∈ B
      · simp only [ha, ↓reduceIte]
        by_cases hpos : 0 ≤ avgInner (fun s : ↥T => paritySign (boolInnerProd a s.1)) g
        · simp [hpos, abs_of_nonneg hpos]
        · push Not at hpos; simp [not_le.mpr hpos, abs_of_neg hpos]
      · simp [ha]
    simp_rw [hterm, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun a : Fin n → Bool => a ∈ B) = B := by ext a; simp
    rw [hfilt]
    have hge : (B.card : ℝ) * (2 : ℝ) ^ (-r) ≤
        ∑ a ∈ B, |avgInner (fun s : ↥T => paritySign (boolInnerProd a s.1)) g| := by
      calc (B.card : ℝ) * (2 : ℝ) ^ (-r) = ∑ _a ∈ B, (2 : ℝ) ^ (-r) := by simp
        _ ≤ ∑ a ∈ B, |avgInner (fun s : ↥T => paritySign (boolInnerProd a s.1)) g| := by
            refine Finset.sum_le_sum fun a ha => ?_
            have hmem := (Finset.mem_filter.mp ha).2
            have heq : avgInner (fun s : ↥T => paritySign (boolInnerProd a s.1)) g =
                avgInner (fun s : ↥T => paritySign (boolInnerProd a s.1)) f / avgL1Norm f := by
              simp only [avgInner, g]
              simp_rw [← mul_div_assoc]; rw [← Finset.sum_div, div_right_comm]
            rw [heq, abs_div, abs_of_pos hL1_pos]
            exact hmem
    rw [show β * (2 : ℝ) ^ (-r) = (B.card : ℝ) * (2 : ℝ) ^ (-r) / N by dsimp only [β]; ring]
    exact div_le_div_of_nonneg_right hge hN_pos.le
  -- Upper bound via Cauchy–Schwarz over `s ∈ T` and the `(ε, δ)`-biased property of `T`.
  let Bad : Finset (Fin n → Bool) := Finset.univ.filter fun z =>
    ε < |(∑ s ∈ T, paritySign (boolInnerProd z s)) / (T.card : ℝ)|
  have h2nd_h : (∑ s : ↥T, ((∑ a : Fin n → Bool, h a * paritySign (boolInnerProd a s.1)) / N) ^ 2) /
      (T.card : ℝ) ≤ ε * β ^ 2 + δ * β := by
    have hexpand : (∑ s : ↥T,
          ((∑ a : Fin n → Bool, h a * paritySign (boolInnerProd a s.1)) / N) ^ 2) /
          (T.card : ℝ) =
        (∑ z : Fin n → Bool,
          ((∑ s ∈ T, paritySign (boolInnerProd z s)) / (T.card : ℝ)) *
            (∑ a : Fin n → Bool, h a * h (fun i => xor (a i) (z i)))) / (N ^ 2) := by
      have hterm : ∀ s : ↥T,
          ((∑ a : Fin n → Bool, h a * paritySign (boolInnerProd a s.1)) / N) ^ 2 =
          (∑ a : Fin n → Bool, ∑ a' : Fin n → Bool,
            h a * h a' * paritySign (boolInnerProd (fun i => xor (a i) (a' i)) s.1)) / (N ^ 2) := by
        intro s
        rw [div_pow, sq, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [boolInnerProd_xor_left, paritySign_xor]; ring
      simp_rw [hterm]
      rw [← Finset.sum_div]
      have hcoe := Finset.sum_coe_sort T (fun s =>
        ∑ a : Fin n → Bool, ∑ a' : Fin n → Bool,
          h a * h a' * paritySign (boolInnerProd (fun i => xor (a i) (a' i)) s))
      rw [hcoe]
      rw [div_div, mul_comm (N ^ 2), ← div_div]
      congr 1
      have hswap : (∑ s ∈ T, ∑ a : Fin n → Bool, ∑ a' : Fin n → Bool,
            h a * h a' * paritySign (boolInnerProd (fun i => xor (a i) (a' i)) s)) / (T.card : ℝ) =
          ∑ a : Fin n → Bool, ∑ a' : Fin n → Bool,
            h a * h a' * ((∑ s ∈ T, paritySign (boolInnerProd (fun i => xor (a i) (a' i)) s)) /
              (T.card : ℝ)) := by
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun a' _ => by rw [← Finset.mul_sum, mul_div_assoc]
      rw [hswap]
      have hcv : ∀ a : Fin n → Bool,
          ∑ a' : Fin n → Bool, h a * h a' *
            ((∑ s ∈ T, paritySign (boolInnerProd (fun i => xor (a i) (a' i)) s)) / (T.card : ℝ)) =
          ∑ z : Fin n → Bool, ((∑ s ∈ T, paritySign (boolInnerProd z s)) / (T.card : ℝ)) *
            (h a * h (fun i => xor (a i) (z i))) := fun a => by
        let φ : (Fin n → Bool) ≃ (Fin n → Bool) :=
          { toFun := fun a' i => xor (a i) (a' i)
            invFun := fun z i => xor (a i) (z i)
            left_inv := fun a' => by funext i; dsimp only; cases a i <;> cases a' i <;> rfl
            right_inv := fun z => by funext i; dsimp only; cases a i <;> cases z i <;> rfl }
        refine Fintype.sum_equiv φ _ _ fun a' => ?_
        have ha' : (fun i => xor (a i) (φ a' i)) = a' := φ.left_inv a'
        dsimp only [φ, Equiv.coe_fn_mk] at ha' ⊢
        rw [ha']; ring
      simp_rw [hcv]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
    rw [hexpand]
    have hsplit : ∑ z : Fin n → Bool,
          ((∑ s ∈ T, paritySign (boolInnerProd z s)) / (T.card : ℝ)) *
            (∑ a : Fin n → Bool, h a * h (fun i => xor (a i) (z i))) ≤
        ε * (B.card : ℝ) ^ 2 + (Bad.card : ℝ) * (B.card : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z => z ∈ Bad)]
      have h1 : ∑ z ∈ Finset.univ.filter (fun z => z ∈ Bad),
            ((∑ s ∈ T, paritySign (boolInnerProd z s)) / (T.card : ℝ)) *
              (∑ a : Fin n → Bool, h a * h (fun i => xor (a i) (z i))) ≤
          (Bad.card : ℝ) * (B.card : ℝ) := by
        have hfilt : Finset.univ.filter (fun z : Fin n → Bool => z ∈ Bad) = Bad := by ext z; simp
        rw [hfilt]
        have hterm : ∀ z ∈ Bad,
            ((∑ s ∈ T, paritySign (boolInnerProd z s)) / (T.card : ℝ)) *
              (∑ a : Fin n → Bool, h a * h (fun i => xor (a i) (z i))) ≤ (B.card : ℝ) := by
          intro z _
          have havg_le1 : |(∑ s ∈ T, paritySign (boolInnerProd z s)) / (T.card : ℝ)| ≤ 1 := by
            rw [abs_div, abs_of_pos hT_pos, div_le_one hT_pos]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            calc ∑ s ∈ T, |paritySign (boolInnerProd z s)|
                = ∑ _s ∈ T, (1 : ℝ) := Finset.sum_congr rfl fun s _ => by
                    cases boolInnerProd z s <;> simp [paritySign]
              _ = (T.card : ℝ) := by simp
          have hsum_le : |∑ a : Fin n → Bool, h a * h (fun i => xor (a i) (z i))| ≤
              (B.card : ℝ) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ a : Fin n → Bool, |h a * h (fun i => xor (a i) (z i))|
                = ∑ a : Fin n → Bool, |h a| * |h (fun i => xor (a i) (z i))| := by
                  simp_rw [abs_mul]
              _ ≤ ∑ a : Fin n → Bool, |h a| * 1 := by
                  refine Finset.sum_le_sum fun a _ =>
                    mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                  rw [hh_abs]; split_ifs <;> norm_num
              _ = (B.card : ℝ) := by simp [hh_sum_abs]
          calc ((∑ s ∈ T, paritySign (boolInnerProd z s)) / (T.card : ℝ)) *
                (∑ a : Fin n → Bool, h a * h (fun i => xor (a i) (z i)))
              ≤ |((∑ s ∈ T, paritySign (boolInnerProd z s)) / (T.card : ℝ)) *
                  (∑ a : Fin n → Bool, h a * h (fun i => xor (a i) (z i)))| := le_abs_self _
            _ = |(∑ s ∈ T, paritySign (boolInnerProd z s)) / (T.card : ℝ)| *
                  |∑ a : Fin n → Bool, h a * h (fun i => xor (a i) (z i))| := abs_mul _ _
            _ ≤ 1 * (B.card : ℝ) := mul_le_mul havg_le1 hsum_le (abs_nonneg _) (by norm_num)
            _ = (B.card : ℝ) := one_mul _
        calc ∑ z ∈ Bad, _ ≤ ∑ _z ∈ Bad, (B.card : ℝ) := Finset.sum_le_sum hterm
          _ = (Bad.card : ℝ) * (B.card : ℝ) := by simp
      have h2 : ∑ z ∈ Finset.univ.filter (fun z => z ∉ Bad),
            ((∑ s ∈ T, paritySign (boolInnerProd z s)) / (T.card : ℝ)) *
              (∑ a : Fin n → Bool, h a * h (fun i => xor (a i) (z i))) ≤ ε * (B.card : ℝ) ^ 2 := by
        have hle_good : ∑ z ∈ Finset.univ.filter (fun z => z ∉ Bad),
              ((∑ s ∈ T, paritySign (boolInnerProd z s)) / (T.card : ℝ)) *
                (∑ a : Fin n → Bool, h a * h (fun i => xor (a i) (z i))) ≤
            ∑ z ∈ Finset.univ.filter (fun z => z ∉ Bad),
              ε * ∑ a : Fin n → Bool, |h a| * |h (fun i => xor (a i) (z i))| := by
          refine Finset.sum_le_sum fun z hz => ?_
          have hnot : z ∉ Bad := (Finset.mem_filter.mp hz).2
          have hle_ε : |(∑ s ∈ T, paritySign (boolInnerProd z s)) / (T.card : ℝ)| ≤ ε := by
            simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
            exact hnot
          have habs_s : |∑ a : Fin n → Bool, h a * h (fun i => xor (a i) (z i))| ≤
              ∑ a : Fin n → Bool, |h a| * |h (fun i => xor (a i) (z i))| := by
            simpa [abs_mul] using Finset.abs_sum_le_sum_abs
              (fun a : Fin n → Bool => h a * h (fun i => xor (a i) (z i))) Finset.univ
          calc ((∑ s ∈ T, paritySign (boolInnerProd z s)) / (T.card : ℝ)) *
                (∑ a : Fin n → Bool, h a * h (fun i => xor (a i) (z i)))
              ≤ |((∑ s ∈ T, paritySign (boolInnerProd z s)) / (T.card : ℝ)) *
                  (∑ a : Fin n → Bool, h a * h (fun i => xor (a i) (z i)))| := le_abs_self _
            _ = |(∑ s ∈ T, paritySign (boolInnerProd z s)) / (T.card : ℝ)| *
                  |∑ a : Fin n → Bool, h a * h (fun i => xor (a i) (z i))| := abs_mul _ _
            _ ≤ ε * ∑ a : Fin n → Bool, |h a| * |h (fun i => xor (a i) (z i))| :=
                mul_le_mul hle_ε habs_s (abs_nonneg _) hε0
        refine hle_good.trans ?_
        have hsub : ∑ z ∈ Finset.univ.filter (fun z => z ∉ Bad),
              ε * ∑ a : Fin n → Bool, |h a| * |h (fun i => xor (a i) (z i))| ≤
            ∑ z : Fin n → Bool, ε * ∑ a : Fin n → Bool, |h a| * |h (fun i => xor (a i) (z i))| :=
          Finset.sum_le_univ_sum_of_nonneg fun z =>
            mul_nonneg hε0 (Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
        refine hsub.trans (le_of_eq ?_)
        rw [← Finset.mul_sum, Finset.sum_comm]
        have htot : ∑ a : Fin n → Bool, ∑ z : Fin n → Bool, |h a| * |h (fun i => xor (a i) (z i))| =
            (B.card : ℝ) ^ 2 := by
          have h1 : ∀ a : Fin n → Bool,
              ∑ z : Fin n → Bool, |h a| * |h (fun i => xor (a i) (z i))| =
                |h a| * (B.card : ℝ) := by
            intro a; rw [← Finset.mul_sum]; congr 1
            let ψ : (Fin n → Bool) ≃ (Fin n → Bool) :=
              { toFun := fun z i => xor (a i) (z i)
                invFun := fun y i => xor (a i) (y i)
                left_inv := fun z => by funext i; dsimp only; cases a i <;> cases z i <;> rfl
                right_inv := fun y => by funext i; dsimp only; cases a i <;> cases y i <;> rfl }
            exact (Fintype.sum_equiv ψ _ (fun y => |h y|) (fun _ => rfl)).trans hh_sum_abs
          simp_rw [h1, ← Finset.sum_mul, hh_sum_abs, sq]
        rw [htot]
      linarith
    have hBad_card : (Bad.card : ℝ) ≤ δ * N := hbias.2
    calc (∑ z : Fin n → Bool,
            ((∑ s ∈ T, paritySign (boolInnerProd z s)) / (T.card : ℝ)) *
              (∑ a : Fin n → Bool, h a * h (fun i => xor (a i) (z i)))) / (N ^ 2)
        ≤ (ε * (B.card : ℝ) ^ 2 + (Bad.card : ℝ) * (B.card : ℝ)) / (N ^ 2) :=
          div_le_div_of_nonneg_right hsplit (by positivity)
      _ ≤ (ε * (B.card : ℝ) ^ 2 + (δ * N) * (B.card : ℝ)) / (N ^ 2) := by
          refine div_le_div_of_nonneg_right (add_le_add le_rfl ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right hBad_card (Nat.cast_nonneg _)
      _ = ε * β ^ 2 + δ * β := by dsimp only [β]; field_simp
  -- Cauchy–Schwarz on `E_s[g(s) * E_a[h(a) (-1)^{a · s}]]`.
  have hswap_inner :
      (∑ a : Fin n → Bool, h a * avgInner (fun s : ↥T => paritySign (boolInnerProd a s.1)) g) / N =
      (∑ s : ↥T, g s * ((∑ a : Fin n → Bool, h a * paritySign (boolInnerProd a s.1)) / N)) /
        (T.card : ℝ) := by
    simp only [avgInner, hT_eq]
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, div_right_comm _ (T.card : ℝ) N]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun a _ => by ring
  have hcs_sq : (β * (2 : ℝ) ^ (-r)) ^ 2 ≤
      ((∑ s : ↥T, (g s) ^ 2) / (T.card : ℝ)) *
      ((∑ s : ↥T, ((∑ a : Fin n → Bool, h a * paritySign (boolInnerProd a s.1)) / N) ^ 2) /
        (T.card : ℝ)) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ↥T) g
      (fun s => (∑ a : Fin n → Bool, h a * paritySign (boolInnerProd a s.1)) / N)
    have hdiv := div_le_div_of_nonneg_right hcs (show 0 ≤ (T.card : ℝ) ^ 2 by positivity)
    rw [← div_pow, ← hswap_inner] at hdiv
    rw [sq (T.card : ℝ), ← div_mul_div_comm] at hdiv
    exact (pow_le_pow_left₀ (by positivity) hlow 2).trans hdiv
  have hquad : β ^ 2 * ((2 : ℝ) ^ (-r)) ^ 2 ≤ (2 : ℝ) ^ (2 * ℓ) * (ε * β ^ 2 + δ * β) := by
    rw [← mul_pow]
    exact hcs_sq.trans (mul_le_mul hg_sq h2nd_h (by positivity) (by positivity))
  have hpow_mul : (2 : ℝ) ^ (2 * r) * ((2 : ℝ) ^ (-r)) ^ 2 = 1 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-r)) 2, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num), show 2 * r + -r * (2 : ℕ) = 0 by push_cast; ring,
      Real.rpow_zero]
  have hpow_add : (2 : ℝ) ^ (2 * r) * (2 : ℝ) ^ (2 * ℓ) = (2 : ℝ) ^ (2 * ℓ + 2 * r) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have hmul2r := mul_le_mul_of_nonneg_left hquad (show 0 ≤ (2 : ℝ) ^ (2 * r) by positivity)
  have hL : (2 : ℝ) ^ (2 * r) * (β ^ 2 * ((2 : ℝ) ^ (-r)) ^ 2) = β ^ 2 := by
    calc _ = β ^ 2 * ((2 : ℝ) ^ (2 * r) * ((2 : ℝ) ^ (-r)) ^ 2) := by ring
      _ = β ^ 2 := by rw [hpow_mul, mul_one]
  have hR : (2 : ℝ) ^ (2 * r) * ((2 : ℝ) ^ (2 * ℓ) * (ε * β ^ 2 + δ * β)) =
      ((2 : ℝ) ^ (2 * ℓ + 2 * r) * ε) * β ^ 2 + ((2 : ℝ) ^ (2 * ℓ + 2 * r) * δ) * β := by
    rw [← mul_assoc, hpow_add]; ring
  rw [hL, hR] at hmul2r
  have hhalf_β2 : (1 / 2 : ℝ) * β ^ 2 ≤ ((2 : ℝ) ^ (2 * ℓ + 2 * r) * δ) * β := by
    have h1 : ((2 : ℝ) ^ (2 * ℓ + 2 * r) * ε) * β ^ 2 ≤ (1 / 2 : ℝ) * β ^ 2 :=
      mul_le_mul_of_nonneg_right hε_small (sq_nonneg β)
    linarith
  have hβ_le : β ≤ (2 : ℝ) ^ (-k) := by
    have h1 : β * β ≤ (2 * (2 : ℝ) ^ (2 * ℓ + 2 * r) * δ) * β := by nlinarith [sq β]
    have h2 : β ≤ 2 * (2 : ℝ) ^ (2 * ℓ + 2 * r) * δ := le_of_mul_le_mul_right h1 hβ_pos
    exact h2.trans hδ_small
  rw [hN_eq]
  have hfinal := mul_le_mul_of_nonneg_right hβ_le hN_pos.le
  rwa [show β * N = (B.card : ℝ) by dsimp only [β]; field_simp] at hfinal


end CslibFrontier.Probability
