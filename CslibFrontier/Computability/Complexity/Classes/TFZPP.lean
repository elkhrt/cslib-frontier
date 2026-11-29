module

public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.Completeness
public import CslibFrontier.Computability.Complexity.Classes.ZPP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Foundations.Data.BitString.WordCount
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-Error Total NP Search Problems (`TFZPP`) and `PWPP`

Uniform Turing-machine formalization of zero-error randomized total NP search problems (`TFZPP`)
and the polynomial weak pigeonhole class (`PWPP`):

* `SolvesSearchWithZeroError`, `TFZPP`: total NP search problems solved by a polynomial-time
  zero-error randomized algorithm failing with probability at most `1 / 3`.
* `TFZPP_subset_TFNP`, `mem_TFZPP_of_mem_FPSearch`: basic inclusions `FPSearch ⊆ TFZPP ⊆ TFNP`.
* `repeatSearch`, `mem_TFZPP_of_const_success`: independent-trial success amplification for
  zero-error search algorithms.
* `WeakPigeon`, `PWPP`, `PWPP_subset_TFNP`, `weakPigeonRel_searchReducible_WeakPigeon`: the
  circuit-based weak pigeonhole problem, its complexity class `PWPP`, and polynomial-time
  compilation of uniform compressing relations into `WeakPigeon`.
-/

public section

namespace CslibFrontier.Computability.Complexity

open Cslib.Complexity Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Turing.MultiTapeTM ComputableInPolyTime Finset

attribute [local irreducible] ComputableInPolyTime

/-! ### Zero-error total search problems (`TFZPP`) and amplification -/

section TFZPPDef

variable {α : Type}

/-- `A` solves the search problem `R` with zero error using `p (enc a).length` random bits and
failure probability at most `1 / 3` (success probability at least `2 / 3`). -/
@[expose] def SolvesSearchWithZeroError (enc : α ↪ List Bool) (p : Polynomial ℕ)
    (A : α × List Bool → Option (List Bool)) (R : α → List Bool → Prop) : Prop :=
  ∀ a, (∀ r : Fin (p.eval (enc a).length) → Bool, ∀ w, A (a, List.ofFn r) = some w → R a w) ∧
    2 * 2 ^ p.eval (enc a).length ≤
      3 * acceptCount (fun x => (A x).isSome) a (p.eval (enc a).length)

/-- The class `TFZPP` of total NP search problems admitting a zero-error randomized
polynomial-time algorithm failing with probability at most `1 / 3`. -/
@[expose] def TFZPP (enc : α ↪ List Bool) : Set (α → List Bool → Prop) :=
  {R | R ∈ TFNP enc ∧ ∃ (p : Polynomial ℕ) (A : α × List Bool → Option (List Bool)),
    ComputableInPolyTime A (encPair enc encBits) (encOption encBits) ∧
      SolvesSearchWithZeroError enc p A R}

theorem mem_TFZPP {enc : α ↪ List Bool} {R : α → List Bool → Prop} :
    R ∈ TFZPP enc ↔ R ∈ TFNP enc ∧ ∃ (p : Polynomial ℕ) (A : α × List Bool → Option (List Bool)),
      ComputableInPolyTime A (encPair enc encBits) (encOption encBits) ∧
        SolvesSearchWithZeroError enc p A R := Iff.rfl

theorem TFZPP_subset_TFNP (enc : α ↪ List Bool) : TFZPP enc ⊆ TFNP enc :=
  fun _ h => h.1

/-- Every total search problem in `FPSearch` belongs to `TFZPP`. -/
theorem mem_TFZPP_of_mem_FPSearch {enc : α ↪ List Bool} {R : α → List Bool → Prop}
    (hFP : R ∈ FPSearch enc) (htot : IsTotalSearch R) : R ∈ TFZPP enc := by
  obtain ⟨g, hg, hsol⟩ := exists_total_of_mem_FPSearch hFP htot
  refine ⟨⟨FPSearch_subset_FNP hFP, htot⟩, 0, fun p => some (g p.1), ?_, fun a => ⟨?_, ?_⟩⟩
  · exact (ComputableInPolyTime.optionSome encBits).comp (hg.comp (fst enc encBits))
  · intro r w hw
    cases hw
    exact hsol a
  · simp [acceptCount]

/-- Run `A` independently on `k` consecutive `m`-bit slices of `r`, returning the first `some`
answer. -/
@[expose] def repeatSearch (A : α × List Bool → Option (List Bool)) (m : α → ℕ) :
    ℕ → α × List Bool → Option (List Bool)
  | 0, _ => none
  | k + 1, p =>
    match A (p.1, p.2.take (m p.1)) with
    | some w => some w
    | none => repeatSearch A m k (p.1, p.2.drop (m p.1))

private theorem computableInPolyTime_repeatSearch {enc : α ↪ List Bool}
    {A : α × List Bool → Option (List Bool)} {m : α → ℕ}
    (hA : ComputableInPolyTime A (encPair enc encBits) (encOption encBits))
    (hm : ComputableInPolyTime m enc encUnary) (k : ℕ) :
    ComputableInPolyTime (repeatSearch A m k) (encPair enc encBits) (encOption encBits) := by
  induction k with
  | zero =>
    exact ComputableInPolyTime.const none
  | succ k ih =>
    have htake : ComputableInPolyTime (fun p : α × List Bool => (p.1, p.2.take (m p.1)))
        (encPair enc encBits) (encPair enc encBits) :=
      (fst enc encBits).prod (bitsTakeWithInput (snd enc encBits) (hm.comp (fst enc encBits)))
    have hdrop : ComputableInPolyTime (fun p : α × List Bool => (p.1, p.2.drop (m p.1)))
        (encPair enc encBits) (encPair enc encBits) :=
      (fst enc encBits).prod (bitsDropWithInput (snd enc encBits) (hm.comp (fst enc encBits)))
    have h1 : ComputableInPolyTime (fun p : α × List Bool => A (p.1, p.2.take (m p.1)))
        (encPair enc encBits) (encOption encBits) := hA.comp htake
    have h2 : ComputableInPolyTime
        (fun p : α × List Bool => repeatSearch A m k (p.1, p.2.drop (m p.1)))
        (encPair enc encBits) (encOption encBits) := ih.comp hdrop
    have hisSome : ComputableInPolyTime
        (fun p : α × List Bool => (A (p.1, p.2.take (m p.1))).isSome)
        (encPair enc encBits) encBool :=
      ComputableInPolyTime.optionIsSome h1
    have hite := hisSome.ite h1 h2
    convert hite using 1
    funext p
    simp only [repeatSearch]
    cases A (p.1, p.2.take (m p.1)) <;> rfl

private theorem repeatSearch_sound {R : α → List Bool → Prop}
    {A : α × List Bool → Option (List Bool)} {m : α → ℕ} {a : α}
    (hsound : ∀ r : Fin (m a) → Bool, ∀ w, A (a, List.ofFn r) = some w → R a w)
    (k : ℕ) (r : Fin (k * m a) → Bool) {w : List Bool}
    (hw : repeatSearch A m k (a, List.ofFn r) = some w) : R a w := by
  induction k with
  | zero => simp [repeatSearch] at hw
  | succ k ih =>
    have hlen : m a ≤ (k + 1) * m a := by
      rw [Nat.succ_mul]; omega
    let r₁ : Fin (m a) → Bool := fun i => r ⟨i.val, lt_of_lt_of_le i.isLt hlen⟩
    let r₂ : Fin (k * m a) → Bool := fun i =>
      r ⟨m a + i.val, by rw [Nat.succ_mul]; omega⟩
    have htake : (List.ofFn r).take (m a) = List.ofFn r₁ := by
      refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_
      simp [r₁]
    have hdrop : (List.ofFn r).drop (m a) = List.ofFn r₂ := by
      refine List.ext_getElem (by
        simp only [List.length_drop, List.length_ofFn]; rw [Nat.succ_mul]; omega) fun i h₁ h₂ => ?_
      simp [r₂]
    simp only [repeatSearch, htake, hdrop] at hw
    cases hA : A (a, List.ofFn r₁) with
    | some w' =>
      rw [hA] at hw
      cases hw
      exact hsound r₁ w hA
    | none =>
      rw [hA] at hw
      exact ih r₂ hw

private theorem card_fail_repeatSearch {A : α × List Bool → Option (List Bool)} {m : α → ℕ}
    (a : α) (k : ℕ) :
    (Finset.univ.filter fun r : Fin (k * m a) → Bool =>
        (repeatSearch A m k (a, List.ofFn r)).isSome = false).card =
      ((Finset.univ.filter fun r : Fin (m a) → Bool =>
        (A (a, List.ofFn r)).isSome = false).card) ^ k := by
  induction k with
  | zero =>
    simp [repeatSearch]
  | succ k ih =>
    have hlen : m a ≤ (k + 1) * m a := by rw [Nat.succ_mul]; omega
    let splitEquiv : (Fin ((k + 1) * m a) → Bool) ≃
        (Fin (m a) → Bool) × (Fin (k * m a) → Bool) :=
      { toFun := fun r =>
          (fun i => r ⟨i.val, lt_of_lt_of_le i.isLt hlen⟩,
           fun i => r ⟨m a + i.val, by rw [Nat.succ_mul]; omega⟩)
        invFun := fun p i =>
          if h : i.val < m a then p.1 ⟨i.val, h⟩
          else p.2 ⟨i.val - m a, by
            have hlt : i.val < (k + 1) * m a := i.isLt
            have hmul : (k + 1) * m a = k * m a + m a := Nat.succ_mul k (m a)
            omega⟩
        left_inv := fun r => by
          funext i
          by_cases h : i.val < m a
          · simp [h]
          · simp only [h, ↓reduceDIte]
            congr 1; apply Fin.ext; simp; omega
        right_inv := fun ⟨r₁, r₂⟩ => by
          apply Prod.ext
          · funext i; simp [i.isLt]
          · funext i
            have hnot : ¬ (m a + i.val < m a) := by omega
            simp [hnot] }
    have htake : ∀ r : Fin ((k + 1) * m a) → Bool,
        (List.ofFn r).take (m a) = List.ofFn (splitEquiv r).1 := fun r => by
      refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_
      simp [splitEquiv]
    have hdrop : ∀ r : Fin ((k + 1) * m a) → Bool,
        (List.ofFn r).drop (m a) = List.ofFn (splitEquiv r).2 := fun r => by
      refine List.ext_getElem (by
        simp only [List.length_drop, List.length_ofFn]; rw [Nat.succ_mul]; omega) fun i h₁ h₂ => ?_
      simp [splitEquiv]
    have hpred : ∀ r : Fin ((k + 1) * m a) → Bool,
        (repeatSearch A m (k + 1) (a, List.ofFn r)).isSome = false ↔
          (A (a, List.ofFn (splitEquiv r).1)).isSome = false ∧
          (repeatSearch A m k (a, List.ofFn (splitEquiv r).2)).isSome = false := fun r => by
      simp only [repeatSearch, htake r, hdrop r]
      cases A (a, List.ofFn (splitEquiv r).1) <;> simp
    let S1 : Finset (Fin (m a) → Bool) :=
      Finset.univ.filter fun r₁ => (A (a, List.ofFn r₁)).isSome = false
    let S2 : Finset (Fin (k * m a) → Bool) :=
      Finset.univ.filter fun r₂ => (repeatSearch A m k (a, List.ofFn r₂)).isSome = false
    have hbij : (Finset.univ.filter fun r : Fin ((k + 1) * m a) → Bool =>
          (repeatSearch A m (k + 1) (a, List.ofFn r)).isSome = false).card =
        (S1 ×ˢ S2).card := by
      refine Finset.card_bij (fun r _ => splitEquiv r) ?_ ?_ ?_
      · intro r hr
        simp only [mem_filter, mem_univ, true_and, mem_product, S1, S2] at hr ⊢
        exact (hpred r).mp hr
      · intro r₁ _ r₂ _ h
        exact splitEquiv.injective h
      · intro p hp
        refine ⟨splitEquiv.symm p, ?_, splitEquiv.apply_symm_apply p⟩
        simp only [mem_filter, mem_univ, true_and, mem_product, S1, S2] at hp ⊢
        rw [hpred, splitEquiv.apply_symm_apply]
        exact hp
    rw [hbij, Finset.card_product]
    change S1.card * (Finset.univ.filter fun r₂ : Fin (k * m a) → Bool =>
      (repeatSearch A m k (a, List.ofFn r₂)).isSome = false).card = _
    rw [ih, pow_succ']

/-- **Amplification for `TFZPP`**: If a total NP search problem has a zero-error polynomial-time
randomized algorithm that succeeds with constant probability at least `c / d` (`0 < c ≤ d`),
then it belongs to `TFZPP`. -/
theorem mem_TFZPP_of_const_success {enc : α ↪ List Bool} {R : α → List Bool → Prop}
    (hTFNP : R ∈ TFNP enc) {p : Polynomial ℕ} {A : α × List Bool → Option (List Bool)}
    (hA : ComputableInPolyTime A (encPair enc encBits) (encOption encBits))
    (hsound : ∀ a, ∀ r : Fin (p.eval (enc a).length) → Bool, ∀ w,
      A (a, List.ofFn r) = some w → R a w)
    {c d : ℕ} (hc : 0 < c) (hcd : c ≤ d)
    (hprob : ∀ a, c * 2 ^ p.eval (enc a).length ≤
      d * acceptCount (fun x => (A x).isSome) a (p.eval (enc a).length)) :
    R ∈ TFZPP enc := by
  have hexk : ∃ k : ℕ, 3 * (d - c) ^ k ≤ d ^ k := by
    by_cases heq : d = c
    · exact ⟨1, by simp [heq]⟩
    · have hlt : ((d - c : ℕ) : ℝ) / (d : ℝ) < 1 := by
        rw [div_lt_one (by exact_mod_cast (lt_of_lt_of_le hc hcd))]
        exact_mod_cast (show d - c < d by omega)
      have hnn : (0 : ℝ) ≤ ((d - c : ℕ) : ℝ) / (d : ℝ) := by positivity
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 3 by norm_num) hlt
      refine ⟨k, ?_⟩
      have hdk : (0 : ℝ) < (d : ℝ) ^ k := by
        have hd : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le hc hcd)
        positivity
      rw [div_pow, div_lt_iff₀ hdk] at hk
      have hreal : (3 : ℝ) * ((d - c : ℕ) : ℝ) ^ k ≤ (d : ℝ) ^ k := by linarith
      exact_mod_cast hreal
  obtain ⟨k, hk⟩ := hexk
  let m : α → ℕ := fun a => p.eval (enc a).length
  have hm : ComputableInPolyTime m enc encUnary := by
    dsimp only [m]
    exact (ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.encoding_length enc)
  refine ⟨hTFNP, Polynomial.C k * p, repeatSearch A m k,
    computableInPolyTime_repeatSearch hA hm k, fun a => ?_⟩
  have hpeval : (Polynomial.C k * p).eval (enc a).length = k * m a := by
    simp [m]
  rw [hpeval]
  refine ⟨fun r w hw => repeatSearch_sound (hsound a) k r hw, ?_⟩
  have hfail_single : d * (Finset.univ.filter fun r : Fin (m a) → Bool =>
        (A (a, List.ofFn r)).isSome = false).card ≤ (d - c) * 2 ^ m a := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (m a) → Bool)))
      (p := fun r => (A (a, List.ofFn r)).isSome = true)
    have hcard_univ : (Finset.univ : Finset (Fin (m a) → Bool)).card = 2 ^ m a := by
      simp [Fintype.card_bool, Fintype.card_fin]
    have hnot : (Finset.univ.filter fun r : Fin (m a) → Bool =>
          ¬ (A (a, List.ofFn r)).isSome = true) =
        (Finset.univ.filter fun r : Fin (m a) → Bool =>
          (A (a, List.ofFn r)).isSome = false) := by
      ext r; simp
    have hacc : (Finset.univ.filter fun r : Fin (m a) → Bool =>
          (A (a, List.ofFn r)).isSome = true).card =
        acceptCount (fun x => (A x).isSome) a (m a) := rfl
    rw [hcard_univ, hnot, hacc] at hsum
    have hp_a := hprob a
    change c * 2 ^ m a ≤ d * acceptCount (fun x => (A x).isSome) a (m a) at hp_a
    have hmul : d * acceptCount (fun x => (A x).isSome) a (m a) +
        d * (Finset.univ.filter fun r : Fin (m a) → Bool =>
          (A (a, List.ofFn r)).isSome = false).card = d * 2 ^ m a := by
      rw [← Nat.mul_add, hsum]
    have hsub : (d - c) * 2 ^ m a + c * 2 ^ m a = d * 2 ^ m a := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hcd]
    omega
  have hfail_pow : d ^ k * (Finset.univ.filter fun r : Fin (k * m a) → Bool =>
        (repeatSearch A m k (a, List.ofFn r)).isSome = false).card ≤
      (d - c) ^ k * 2 ^ (k * m a) := by
    rw [card_fail_repeatSearch, ← mul_pow, mul_comm k (m a), pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left hfail_single k
  have hfail3 : 3 * (Finset.univ.filter fun r : Fin (k * m a) → Bool =>
        (repeatSearch A m k (a, List.ofFn r)).isSome = false).card ≤ 2 ^ (k * m a) := by
    have hdk_pos : 0 < d ^ k := Nat.pow_pos (lt_of_lt_of_le hc hcd)
    have h1 : d ^ k * (3 * (Finset.univ.filter fun r : Fin (k * m a) → Bool =>
          (repeatSearch A m k (a, List.ofFn r)).isSome = false).card) ≤
        d ^ k * 2 ^ (k * m a) := by
      calc d ^ k * (3 * (Finset.univ.filter fun r : Fin (k * m a) → Bool =>
              (repeatSearch A m k (a, List.ofFn r)).isSome = false).card)
          = 3 * (d ^ k * (Finset.univ.filter fun r : Fin (k * m a) → Bool =>
              (repeatSearch A m k (a, List.ofFn r)).isSome = false).card) := by ring
        _ ≤ 3 * ((d - c) ^ k * 2 ^ (k * m a)) := Nat.mul_le_mul_left 3 hfail_pow
        _ = (3 * (d - c) ^ k) * 2 ^ (k * m a) := by ring
        _ ≤ d ^ k * 2 ^ (k * m a) := Nat.mul_le_mul_right _ hk
    exact Nat.le_of_mul_le_mul_left h1 hdk_pos
  have hsumk := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (k * m a) → Bool)))
    (p := fun r => (repeatSearch A m k (a, List.ofFn r)).isSome = true)
  have hcard_univk : (Finset.univ : Finset (Fin (k * m a) → Bool)).card = 2 ^ (k * m a) := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hnotk : (Finset.univ.filter fun r : Fin (k * m a) → Bool =>
        ¬ (repeatSearch A m k (a, List.ofFn r)).isSome = true) =
      (Finset.univ.filter fun r : Fin (k * m a) → Bool =>
        (repeatSearch A m k (a, List.ofFn r)).isSome = false) := by
    ext r; simp
  have hacck : (Finset.univ.filter fun r : Fin (k * m a) → Bool =>
        (repeatSearch A m k (a, List.ofFn r)).isSome = true).card =
      acceptCount (fun x => (repeatSearch A m k x).isSome) a (k * m a) := rfl
  rw [hcard_univk, hnotk, hacck] at hsumk
  omega

end TFZPPDef

/-! ### `WeakPigeon` and `PWPP` -/

section PWPPDef

variable {α : Type}

/-- The search relation of a weak pigeonhole family (`PWPP`): given `n a` and a map
`H (a, ·) : {0, 1} ^ (n a + 1) → {0, 1} ^ (n a)`, a solution is a `2 * (n a + 1)`-bit string
encoding two distinct `(n a + 1)`-bit strings `x ≠ y` with `H (a, x) = H (a, y)`. -/
@[expose] def weakPigeonRel (n : α → ℕ) (H : α × List Bool → List Bool) (a : α)
    (w : List Bool) : Prop :=
  w.length = 2 * (n a + 1) ∧
    w.take (n a + 1) ≠ w.drop (n a + 1) ∧
    H (a, w.take (n a + 1)) = H (a, w.drop (n a + 1))

/-- Every map from `{0, 1} ^ (n + 1)` to `{0, 1} ^ n` has a collision. -/
theorem isTotalSearch_weakPigeonRel {n : α → ℕ} {H : α × List Bool → List Bool}
    (hlen : ∀ a u, u.length = n a + 1 → (H (a, u)).length = n a) :
    IsTotalSearch (weakPigeonRel n H) := by
  intro a
  let f : (Fin (n a + 1) → Bool) → (Fin (n a) → Bool) := fun x i =>
    (H (a, List.ofFn x)).getD i.val false
  have hcard : Fintype.card (Fin (n a) → Bool) < Fintype.card (Fin (n a + 1) → Bool) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)
  obtain ⟨x, y, hne, hxy⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  refine ⟨List.ofFn x ++ List.ofFn y, ?_, ?_, ?_⟩
  · simp; omega
  · rw [List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn]
    exact fun h => hne (List.ofFn_injective h)
  · rw [List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn]
    have hx := hlen a (List.ofFn x) List.length_ofFn
    have hy := hlen a (List.ofFn y) List.length_ofFn
    refine List.ext_getElem (by omega) fun i h₁ h₂ => ?_
    have hi : f x ⟨i, by omega⟩ = f y ⟨i, by omega⟩ := congrFun hxy ⟨i, by omega⟩
    dsimp only [f] at hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂, Option.getD_some] at hi
    exact hi

/-- Encoding of `WeakPigeon` instances `(n, cH)`: output bit-length `n` in unary and circuit code
`cH` mapping `n + 1` input bits to `n` output bits. -/
abbrev encWeakPigeon : (ℕ × CircuitCode) ↪ List Bool :=
  encPair encUnary encCode

/-- **Circuit `WeakPigeon` (`PWPP`)**: given `(n, cH)` representing
`H : {0, 1} ^ (n + 1) → {0, 1} ^ n`, find distinct `(n + 1)`-bit strings `x ≠ y` with
`H(x) = H(y)`. -/
@[expose] def WeakPigeon : (ℕ × CircuitCode) → List Bool → Prop :=
  weakPigeonRel Prod.fst (fun p => evalCircuitCode p.1.1 p.1.2 p.2)

theorem isTotalSearch_WeakPigeon : IsTotalSearch WeakPigeon :=
  isTotalSearch_weakPigeonRel fun _ _ _ => length_evalCircuitCode _ _ _

theorem WeakPigeon_mem_FNP : WeakPigeon ∈ FNP encWeakPigeon := by
  refine mem_FNP.mpr ⟨⟨2 * (Polynomial.X + 1), fun a w h => ?_⟩,
    fun p => decide (p.2.length = 2 * (p.1.1 + 1)) &&
      decide (p.2.take (p.1.1 + 1) ≠ p.2.drop (p.1.1 + 1)) &&
      decide (evalCircuitCode p.1.1 p.1.2 (p.2.take (p.1.1 + 1)) =
        evalCircuitCode p.1.1 p.1.2 (p.2.drop (p.1.1 + 1))), ?_, fun a w => ?_⟩
  · have hlen : a.1 ≤ (encWeakPigeon a).length := by
      simp [encWeakPigeon, length_frame]
      omega
    have := h.1
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_ofNat]
    omega
  · have hn1 : ComputableInPolyTime (fun p : (ℕ × CircuitCode) × List Bool => p.1.1 + 1)
        (encPair encWeakPigeon encBits) encUnary := by
      have hn : ComputableInPolyTime (fun p : (ℕ × CircuitCode) × List Bool => p.1.1)
          (encPair encWeakPigeon encBits) encUnary :=
        (fst encUnary encCode).comp (fst encWeakPigeon encBits)
      exact unary_add' hn (const 1)
    have h2n : ComputableInPolyTime (fun p : (ℕ × CircuitCode) × List Bool => 2 * (p.1.1 + 1))
        (encPair encWeakPigeon encBits) encUnary :=
      unary_mul' (const 2) hn1
    have htake : ComputableInPolyTime (fun p : (ℕ × CircuitCode) × List Bool =>
          p.2.take (p.1.1 + 1)) (encPair encWeakPigeon encBits) encBits :=
      bitsTakeWithInput (snd encWeakPigeon encBits) hn1
    have hdrop : ComputableInPolyTime (fun p : (ℕ × CircuitCode) × List Bool =>
          p.2.drop (p.1.1 + 1)) (encPair encWeakPigeon encBits) encBits :=
      bitsDropWithInput (snd encWeakPigeon encBits) hn1
    have hn : ComputableInPolyTime (fun p : (ℕ × CircuitCode) × List Bool => p.1.1)
        (encPair encWeakPigeon encBits) encUnary :=
      (fst encUnary encCode).comp (fst encWeakPigeon encBits)
    have hc : ComputableInPolyTime (fun p : (ℕ × CircuitCode) × List Bool => p.1.2)
        (encPair encWeakPigeon encBits) encCode :=
      (snd encUnary encCode).comp (fst encWeakPigeon encBits)
    have he1 := computableInPolyTime_evalCircuitCode hn hc htake
    have he2 := computableInPolyTime_evalCircuitCode hn hc hdrop
    exact bool_and'
      (bool_and' (decide_eq' (length_bits.comp (snd encWeakPigeon encBits)) h2n)
        (bool_not.comp (decide_eq' htake hdrop)))
      (decide_eq' he1 he2)
  · simp [WeakPigeon, weakPigeonRel, and_assoc]

theorem WeakPigeon_mem_TFNP : WeakPigeon ∈ TFNP encWeakPigeon :=
  ⟨WeakPigeon_mem_FNP, isTotalSearch_WeakPigeon⟩

/-- The class `PWPP`: `FNP` search problems polynomial-time search-reducible to `WeakPigeon`. -/
@[expose] def PWPP (enc : α ↪ List Bool) : Set (α → List Bool → Prop) :=
  {R | R ∈ FNP enc ∧ SearchReducible enc encWeakPigeon R WeakPigeon}

theorem PWPP_subset_TFNP (enc : α ↪ List Bool) : PWPP enc ⊆ TFNP enc :=
  fun _ ⟨hFNP, hred⟩ => ⟨hFNP, hred.isTotalSearch isTotalSearch_WeakPigeon⟩

theorem WeakPigeon_mem_PWPP : WeakPigeon ∈ PWPP encWeakPigeon :=
  ⟨WeakPigeon_mem_FNP, SearchReducible.refl encWeakPigeon WeakPigeon⟩

/-- Any uniform polynomial-time weak-pigeonhole family reduces to circuit `WeakPigeon`. -/
theorem weakPigeonRel_searchReducible_WeakPigeon {enc : α ↪ List Bool} {n : α → ℕ}
    {H : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hH : ComputableInPolyTime H (encPair enc encBits) encBits)
    (hlen : ∀ a u, u.length = n a + 1 → (H (a, u)).length = n a) :
    SearchReducible enc encWeakPigeon (weakPigeonRel n H) WeakPigeon := by
  have hn1 : ComputableInPolyTime (fun a => n a + 1) enc encUnary := unary_add' hn (const 1)
  obtain ⟨code, hcode, hsem⟩ := exists_uniformCircuitCodes hn1 hn hH hlen
  refine SearchReducible.of_isTotalSearch isTotalSearch_WeakPigeon (hn.prod hcode)
    (snd enc encBits) fun a w hw => ?_
  obtain ⟨hwlen, hne, heq⟩ := hw
  have htl : (w.take (n a + 1)).length = n a + 1 := by simp [List.length_take]; omega
  have hdl : (w.drop (n a + 1)).length = n a + 1 := by simp [List.length_drop]; omega
  have he1 : evalCircuitCode (n a) (code a) (w.take (n a + 1)) = H (a, w.take (n a + 1)) := by
    rw [evalCircuitCode, hsem a _ htl, padBits_of_length_eq (hlen a _ htl)]
  have he2 : evalCircuitCode (n a) (code a) (w.drop (n a + 1)) = H (a, w.drop (n a + 1)) := by
    rw [evalCircuitCode, hsem a _ hdl, padBits_of_length_eq (hlen a _ hdl)]
  exact ⟨hwlen, hne, by simpa [he1, he2] using heq⟩

end PWPPDef

end CslibFrontier.Computability.Complexity
