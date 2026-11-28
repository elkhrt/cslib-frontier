module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Lifting.Density
public import CslibFrontier.Computability.Communication.Lifting.Gadget
import CslibFrontier.Foundations.Combinatorics.Subsets.Geometric
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.SmallBias.Pointwise
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moment-Method Concentration for Index-Gadget Lifting

This module defines `IndexBalanced` for Alice inputs relative to a Bob subset `Y` on free
coordinates `F`, and proves by the `2r`-th moment method that at most a `δ`-fraction of any
`τ`-dense set `X` fails to be `η`-balanced for `Y`.

## Main definitions

* `IndexBalanced`: pointwise `(1 ± η)`-uniformity of all sub-cube output fibers of the index
  gadget over `Y`.

## Main results

* `card_bad_index_le`: moment-method upper bound on the number of unbalanced Alice inputs in a
  dense set.
-/

public section
namespace CslibFrontier.Computability.Communication.Lifting

open Cslib Cslib.BitString Cslib.Communication Cslib.Communication.Lifting
open Convexity Finset Probability
open scoped BigOperators NNReal

/-! ### Part 1: Pointwise-Good-Alice Lemma via `2p`-th Moment Method -/

section IndexMoment

variable {n m : ℕ}

/-- An Alice pointer vector `x` is `η`-index-balanced with respect to Bob's set `Y` on free
coordinates `F` if every subset `I ⊆ F` and target bit pattern `β` matches between
`(1 - η) 2^{-|I|}` and `(1 + η) 2^{-|I|}` of `Y`. -/
@[expose] def IndexBalanced (η : ℝ) (F : Finset (Fin n)) (Y : Finset (Fin n → Fin m → Bool))
    (x : Fin n → Fin m) : Prop :=
  ∀ I ⊆ F, ∀ β : Fin n → Bool,
    |2 ^ #I * ((#(Y.filter fun y => ∀ i ∈ I, y i (x i) = β i) : ℝ) / #Y) - 1| ≤ η

/-- Signed parity sum over Bob's set `Y` for subset `S` and Alice input `x`. -/
private def indexSumY (Y : Finset (Fin n → Fin m → Bool)) (S : Finset (Fin n))
    (x : Fin n → Fin m) : ℝ :=
  ∑ y ∈ Y, ∏ i ∈ S, signVal (y i (x i))

/-- A `k`-tuple of Alice pointer vectors is even on `S` if every pointer value at every coordinate
`i ∈ S` occurs an even number of times. -/
private def IsEvenTuple (S : Finset (Fin n)) {k : ℕ} (xv : Fin k → Fin n → Fin m) : Prop :=
  ∀ i ∈ S, ∀ a : Fin m, Even (Finset.univ.filter fun r : Fin k => xv r i = a).card

/-- Orthogonality over all Bob inputs `y`: summing the product of `k` parity characters yields
`2^(n*m)` iff the tuple is even on `S`, and `0` otherwise. -/
private theorem sum_prod_signVal_ind {k : ℕ} (S : Finset (Fin n))
    (xv : Fin k → Fin n → Fin m) :
    (∑ y : Fin n → Fin m → Bool, ∏ r : Fin k, ∏ i ∈ S, signVal (y i (xv r i))) =
      @ite _ (IsEvenTuple S xv) (Classical.propDecidable _) ((2 : ℝ) ^ (n * m)) 0 := by
  classical
  let mult : Fin n × Fin m → ℕ := fun p =>
    if p.1 ∈ S then (Finset.univ.filter fun r : Fin k => xv r p.1 = p.2).card else 0
  have hterm : ∀ y : Fin n → Fin m → Bool,
      (∏ r : Fin k, ∏ i ∈ S, signVal (y i (xv r i))) =
        ∏ p : Fin n × Fin m, signVal (y p.1 p.2) ^ mult p := by
    intro y
    rw [Finset.prod_comm]
    have hsplit : (∏ i : Fin n, ∏ a : Fin m, signVal (y i a) ^ mult (i, a)) =
        ∏ i ∈ S, ∏ r : Fin k, signVal (y i (xv r i)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
      have hout : (∏ i ∈ Finset.univ.filter (· ∉ S),
          ∏ a : Fin m, signVal (y i a) ^ mult (i, a)) = 1 :=
        Finset.prod_eq_one fun i hi => Finset.prod_eq_one fun a _ => by
          simp [mult, (Finset.mem_filter.mp hi).2]
      rw [hout, mul_one, show Finset.univ.filter (· ∈ S) = S by ext i; simp]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hfib := Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin k)))
        (t := (Finset.univ : Finset (Fin m))) (g := fun r => xv r i) (fun _ _ => Finset.mem_univ _)
        (fun r => signVal (y i (xv r i)))
      rw [← hfib]
      refine Finset.prod_congr rfl fun a _ => ?_
      have hcon : (∏ r ∈ Finset.univ.filter (fun r => xv r i = a), signVal (y i (xv r i))) =
          ∏ _r ∈ Finset.univ.filter (fun r => xv r i = a), signVal (y i a) :=
        Finset.prod_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
      rw [hcon, Finset.prod_const]
      simp [mult, hi]
    rw [← hsplit, Fintype.prod_prod_type]
  simp_rw [hterm]
  let e : (Fin n × Fin m → Bool) ≃ (Fin n → Fin m → Bool) := Equiv.curry (Fin n) (Fin m) Bool
  rw [← e.sum_comp]
  have hprod := (Fintype.prod_sum fun (p : Fin n × Fin m) (b : Bool) =>
    signVal b ^ mult p).symm
  have hsum_eq : (∑ y : Fin n × Fin m → Bool, ∏ p : Fin n × Fin m, signVal (y p) ^ mult p) =
      ∏ p : Fin n × Fin m, ∑ b : Bool, signVal b ^ mult p := hprod
  change (∑ y : Fin n × Fin m → Bool, ∏ p : Fin n × Fin m, signVal (y p) ^ mult p) = _
  rw [hsum_eq]
  have hbool : ∀ t : ℕ, (∑ b : Bool, signVal b ^ t) = if Even t then (2 : ℝ) else 0 := by
    intro t
    rw [Fintype.sum_bool]
    simp only [signVal, Bool.false_eq_true, ↓reduceIte, one_pow]
    rcases Nat.even_or_odd t with he | ho
    · simp only [he.neg_one_pow, he, ↓reduceIte]; norm_num
    · have hne : ¬Even t := Nat.not_even_iff_odd.mpr ho
      simp only [ho.neg_one_pow, hne, ↓reduceIte]; norm_num
  simp_rw [hbool]
  by_cases hev : IsEvenTuple S xv
  · simp only [hev, ↓reduceIte]
    have hall : ∀ p : Fin n × Fin m, Even (mult p) := fun p => by
      dsimp [mult]
      split_ifs with hp
      · exact hev p.1 hp p.2
      · exact Even.zero
    simp [hall, Fintype.card_prod, Fintype.card_fin]
  · simp only [hev, ↓reduceIte]
    have hex : ∃ p : Fin n × Fin m, ¬Even (mult p) := by
      unfold IsEvenTuple at hev
      push Not at hev
      obtain ⟨i, hi, a, hodd⟩ := hev
      exact ⟨(i, a), by simpa [mult, hi] using hodd⟩
    obtain ⟨p₀, hp₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ p₀) (by simp [hp₀])

/-- A backward-partner tag `T` assigns to each `(r, i)` either `none` (free) or `some r'` with
`r' < r` (constrained to match coordinate `i` of `xv r'`). -/
private def IsValidTag {k : ℕ} {S : Finset (Fin n)} (T : Fin k → S → Option (Fin k)) : Prop :=
  ∀ r i r', T r i = some r' → r' < r

/-- Number of constrained `(r, i)` pairs in a tag `T`. -/
private def tagWeight {k : ℕ} {S : Finset (Fin n)} (T : Fin k → S → Option (Fin k)) : ℕ :=
  ∑ r : Fin k, (Finset.univ.filter fun i : S => (T r i).isSome).card

/-- A tuple `xv` matches a tag `T` when every `T r i = some r'` satisfies `xv r i = xv r' i`. -/
private def MatchesTag {k : ℕ} {S : Finset (Fin n)} (T : Fin k → S → Option (Fin k))
    (xv : Fin k → Fin n → Fin m) : Prop :=
  ∀ r i r', T r i = some r' → xv r i.1 = xv r' i.1

/-- Every even tuple of length `2 * p` on `S` matches some valid backward-partner tag of weight
at least `p * #S`. -/
private theorem exists_validTag_of_isEvenTuple {p : ℕ} {S : Finset (Fin n)}
    {xv : Fin (2 * p) → Fin n → Fin m} (hev : IsEvenTuple S xv) :
    ∃ T : Fin (2 * p) → S → Option (Fin (2 * p)),
      IsValidTag T ∧ p * #S ≤ tagWeight T ∧ MatchesTag T xv := by
  classical
  let T : Fin (2 * p) → S → Option (Fin (2 * p)) := fun r i =>
    if h : ∃ r' : Fin (2 * p), r' < r ∧ xv r' i.1 = xv r i.1 then some h.choose else none
  refine ⟨T, ?_, ?_, ?_⟩
  · intro r i r' hr'
    dsimp [T] at hr'
    split_ifs at hr' with h
    · cases hr'
      exact h.choose_spec.1
  · have hswap : tagWeight T =
        ∑ i : S, (Finset.univ.filter fun r : Fin (2 * p) => (T r i).isSome).card := by
      simp only [tagWeight, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    have hcoord : ∀ i : S,
        p ≤ (Finset.univ.filter fun r : Fin (2 * p) => (T r i).isSome).card := by
      intro i
      let V : Finset (Fin m) := Finset.univ.image fun r : Fin (2 * p) => xv r i.1
      have h2V : 2 * #V ≤ 2 * p := by
        have hfib : ∑ a ∈ V, (Finset.univ.filter fun r : Fin (2 * p) => xv r i.1 = a).card =
            2 * p := by
          have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin (2 * p))))
            (t := V) (f := fun r => xv r i.1)
            (fun r _ => Finset.mem_image_of_mem _ (Finset.mem_univ _))
          simpa using this.symm
        have hge2 : ∀ a ∈ V, 2 ≤ (Finset.univ.filter fun r : Fin (2 * p) => xv r i.1 = a).card := by
          intro a ha
          obtain ⟨r₀, _, hr₀⟩ := Finset.mem_image.mp ha
          have hpos : 0 < (Finset.univ.filter fun r : Fin (2 * p) => xv r i.1 = a).card :=
            Finset.card_pos.mpr ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀⟩⟩
          obtain ⟨t, ht⟩ := hev i.1 i.2 a
          omega
        calc 2 * #V = ∑ _a ∈ V, 2 := by simp [mul_comm]
          _ ≤ ∑ a ∈ V, (Finset.univ.filter fun r : Fin (2 * p) => xv r i.1 = a).card :=
              Finset.sum_le_sum hge2
          _ = 2 * p := hfib
      let first : Finset (Fin (2 * p)) := Finset.univ.filter fun r => ¬(T r i).isSome
      have hinj : Set.InjOn (fun r => xv r i.1) (first : Set (Fin (2 * p))) := by
        intro r₁ hr₁ r₂ hr₂ heq
        by_contra hne
        have h1 : ¬∃ r' : Fin (2 * p), r' < r₁ ∧ xv r' i.1 = xv r₁ i.1 := by
          have h := (Finset.mem_filter.mp hr₁).2
          simpa [T] using h
        have h2 : ¬∃ r' : Fin (2 * p), r' < r₂ ∧ xv r' i.1 = xv r₂ i.1 := by
          have h := (Finset.mem_filter.mp hr₂).2
          simpa [T] using h
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact h2 ⟨r₁, hlt, heq⟩
        · exact h1 ⟨r₂, hgt, heq.symm⟩
      have hfirst_le : #first ≤ #V := by
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card fun a ha => by
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ha
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 * p)))) (fun r => (T r i).isSome)
      rw [Finset.card_univ, Fintype.card_fin] at hpart
      change _ + #first = 2 * p at hpart
      omega
    calc p * #S = ∑ _i : S, p := by simp [mul_comm]
      _ ≤ ∑ i : S, (Finset.univ.filter fun r : Fin (2 * p) => (T r i).isSome).card :=
          Finset.sum_le_sum fun i _ => hcoord i
  · intro r i r' hr'
    dsimp [T] at hr'
    split_ifs at hr' with h
    · cases hr'
      exact h.choose_spec.2.symm

/-- Sequential density counting bound: the number of `k`-tuples in `X^k` matching a valid tag `T`
is at most `#X^k / τ^(tagWeight T)`. -/
private theorem card_matchesTag_mul_pow_le {F S : Finset (Fin n)} {X : Finset (Fin n → Fin m)}
    {τ : ℝ} (hτ : 0 < τ) (hSF : S ⊆ F) (hX : IsDense τ F X) :
    ∀ {k : ℕ} (T : Fin k → S → Option (Fin k)), IsValidTag T →
      (#(@Finset.filter _ (fun xv : Fin k → Fin n → Fin m =>
          (∀ r, xv r ∈ X) ∧ MatchesTag T xv) (Classical.decPred _) Finset.univ) : ℝ) *
        τ ^ (tagWeight T) ≤ (#X : ℝ) ^ k
  | 0, T, _ => by
    classical
    rw [show @Finset.filter _ (fun xv : Fin 0 → Fin n → Fin m =>
          (∀ r, xv r ∈ X) ∧ MatchesTag T xv) (Classical.decPred _) Finset.univ =
        Finset.univ.filter (fun xv : Fin 0 → Fin n → Fin m =>
          (∀ r, xv r ∈ X) ∧ MatchesTag T xv) from by ext; simp]
    simp only [tagWeight, Fin.sum_univ_zero, pow_zero, mul_one]
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
  | k + 1, T, hvalid => by
    classical
    rw [show @Finset.filter _ (fun xv : Fin (k + 1) → Fin n → Fin m =>
          (∀ r, xv r ∈ X) ∧ MatchesTag T xv) (Classical.decPred _) Finset.univ =
        Finset.univ.filter (fun xv : Fin (k + 1) → Fin n → Fin m =>
          (∀ r, xv r ∈ X) ∧ MatchesTag T xv) from by ext; simp]
    rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
    · have hempty : (Finset.univ.filter fun xv : Fin (k + 1) → Fin n → Fin m =>
          (∀ r, xv r ∈ (∅ : Finset (Fin n → Fin m))) ∧ MatchesTag T xv) = ∅ := by
        ext xv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro h; exact (h (Fin.last k)).elim
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]
      exact pow_nonneg (Nat.cast_nonneg _) _
    let snocX (xv : Fin k → Fin n → Fin m) (x : Fin n → Fin m) : Fin (k + 1) → Fin n → Fin m :=
      Fin.snoc (α := fun _ => Fin n → Fin m) xv x
    let T_init : Fin k → S → Option (Fin k) := fun r i =>
      match T r.castSucc i with
      | none => none
      | some r' =>
        if h : r'.val < k then some ⟨r'.val, h⟩ else none
    have hvalid_init : IsValidTag T_init := by
      intro r i r' hr'
      dsimp [T_init] at hr'
      cases hT : T r.castSucc i with
      | none => simp [hT] at hr'
      | some r0 =>
        simp only [hT] at hr'
        split_ifs at hr' with hlt
        · cases hr'
          have h0 := hvalid r.castSucc i r0 hT
          exact Fin.mk_lt_mk.mpr (by simpa [Fin.lt_def] using h0)
    have hT_init_some : ∀ (r : Fin k) (i : S), (T_init r i).isSome ↔ (T r.castSucc i).isSome := by
      intro r i
      dsimp [T_init]
      cases hT : T r.castSucc i with
      | none => simp
      | some r0 =>
        have hlt0 : r0.val < k := by
          have := hvalid r.castSucc i r0 hT
          have hrk : r.val < k := r.isLt
          simp only [Fin.lt_def, Fin.val_castSucc] at this
          omega
        simp [hlt0]
    let I_last : Finset (Fin n) := S.attach.filter (fun i : S => (T (Fin.last k) i).isSome)
      |>.image Subtype.val
    have hI_card : #I_last = (Finset.univ.filter fun i : S => (T (Fin.last k) i).isSome).card := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective]
      rfl
    have hI_sub : I_last ⊆ F := fun i hi => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact hSF j.2
    have hweight : tagWeight T = tagWeight T_init + #I_last := by
      rw [tagWeight, Fin.sum_univ_castSucc, tagWeight, hI_card]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1; ext i; simp [hT_init_some]
    let goodInit := Finset.univ.filter fun xv : Fin k → Fin n → Fin m =>
      (∀ r, xv r ∈ X) ∧ MatchesTag T_init xv
    have hfiber : ∀ xv ∈ goodInit,
        (#(X.filter fun x => ∀ i : S, ∀ r', T (Fin.last k) i = some r' →
            x i.1 = snocX xv x r' i.1) : ℝ) * τ ^ #I_last ≤ #X := by
      intro xv _
      let α : Fin n → Fin m := fun i =>
        if hi : i ∈ S then
          match T (Fin.last k) ⟨i, hi⟩ with
          | none => x₀ i
          | some r' =>
            if hlt : r'.val < k then xv ⟨r'.val, hlt⟩ i else x₀ i
        else x₀ i
      have hsub : (X.filter fun x => ∀ i : S, ∀ r', T (Fin.last k) i = some r' →
          x i.1 = snocX xv x r' i.1) ⊆
          (X.filter fun x => ∀ i ∈ I_last, x i = α i) := by
        intro x hx
        obtain ⟨hxX, hxm⟩ := Finset.mem_filter.mp hx
        refine Finset.mem_filter.mpr ⟨hxX, fun i hi => ?_⟩
        obtain ⟨⟨i', hi'⟩, hj, rfl⟩ := Finset.mem_image.mp hi
        have his : (T (Fin.last k) ⟨i', hi'⟩).isSome := (Finset.mem_filter.mp hj).2
        cases hT : T (Fin.last k) ⟨i', hi'⟩ with
        | none => simp [hT] at his
        | some r' =>
          have hlt : r'.val < k := by
            have := hvalid (Fin.last k) ⟨i', hi'⟩ r' hT
            simpa [Fin.lt_def] using this
          have hsnoc : snocX xv x r' = xv ⟨r'.val, hlt⟩ := by
            have hr' : r' = (⟨r'.val, hlt⟩ : Fin k).castSucc := Fin.ext rfl
            dsimp [snocX]
            conv_lhs => rw [hr']
            exact Fin.snoc_castSucc _ _ _
          have hval := hxm ⟨i', hi'⟩ r' hT
          rw [hsnoc] at hval
          simpa [α, hi', hT, hlt] using hval
      have hcard_le : (#(X.filter fun x => ∀ i : S, ∀ r', T (Fin.last k) i = some r' →
          x i.1 = snocX xv x r' i.1) : ℝ) ≤ #(X.filter fun x => ∀ i ∈ I_last, x i = α i) := by
        exact_mod_cast Finset.card_le_card hsub
      rcases I_last.eq_empty_or_nonempty with hIe | hIne
      · have hle : (#(X.filter fun x => ∀ i ∈ I_last, x i = α i) : ℝ) ≤ #X := by
          exact_mod_cast Finset.card_filter_le _ _
        simpa [hIe] using hcard_le.trans hle
      · exact (mul_le_mul_of_nonneg_right hcard_le (pow_nonneg hτ.le _)).trans
          (hX I_last hI_sub hIne α)
    have hcount_all : (#(Finset.univ.filter fun xv : Fin (k + 1) → Fin n → Fin m =>
        (∀ r, xv r ∈ X) ∧ MatchesTag T xv) : ℝ) ≤
        ∑ xv ∈ goodInit, (#(X.filter fun x => ∀ i : S, ∀ r', T (Fin.last k) i = some r' →
          x i.1 = snocX xv x r' i.1) : ℝ) := by
      have hcard_eq : (Finset.univ.filter fun xv : Fin (k + 1) → Fin n → Fin m =>
          (∀ r, xv r ∈ X) ∧ MatchesTag T xv).card ≤
          (goodInit.sigma fun xv => X.filter fun x => ∀ i : S, ∀ r', T (Fin.last k) i = some r' →
            x i.1 = snocX xv x r' i.1).card := by
        refine Finset.card_le_card_of_injOn (fun xv => ⟨Fin.init xv, xv (Fin.last k)⟩) ?_ ?_
        · intro xv hxv
          obtain ⟨_, hxX, hxm⟩ := Finset.mem_filter.mp hxv
          rw [Finset.mem_coe, Finset.mem_sigma]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => hxX r.castSucc, ?_⟩,
            Finset.mem_filter.mpr ⟨hxX (Fin.last k), fun i r' hr' => ?_⟩⟩
          · intro r i r' hr'
            dsimp [T_init] at hr'
            cases hT : T r.castSucc i with
            | none => simp [hT] at hr'
            | some r0 =>
              simp only [hT] at hr'
              split_ifs at hr' with hlt
              · cases hr'
                simpa [Fin.init] using hxm r.castSucc i r0 hT
          · simpa [snocX, Fin.snoc_init_self] using hxm (Fin.last k) i r' hr'
        · intro xv₁ _ xv₂ _ heq
          have h1 : Fin.init xv₁ = Fin.init xv₂ := congrArg Sigma.fst heq
          have h2 : xv₁ (Fin.last k) = xv₂ (Fin.last k) := by
            have := congrArg Sigma.snd heq
            simpa using this
          rw [← Fin.snoc_init_self xv₁, ← Fin.snoc_init_self xv₂, h1, h2]
      rw [Finset.card_sigma] at hcard_eq
      exact_mod_cast hcard_eq
    have ih := card_matchesTag_mul_pow_le hτ hSF hX T_init hvalid_init
    rw [show @Finset.filter _ (fun xv : Fin k → Fin n → Fin m =>
          (∀ r, xv r ∈ X) ∧ MatchesTag T_init xv) (Classical.decPred _) Finset.univ =
        goodInit from by ext; simp [goodInit]] at ih
    rw [hweight, pow_add]
    calc (#(Finset.univ.filter fun xv : Fin (k + 1) → Fin n → Fin m =>
            (∀ r, xv r ∈ X) ∧ MatchesTag T xv) : ℝ) * (τ ^ tagWeight T_init * τ ^ #I_last)
        ≤ (∑ xv ∈ goodInit, (#(X.filter fun x => ∀ i : S, ∀ r', T (Fin.last k) i = some r' →
            x i.1 = snocX xv x r' i.1) : ℝ)) * (τ ^ #I_last * τ ^ tagWeight T_init) := by
          rw [mul_comm (τ ^ tagWeight T_init)]
          exact mul_le_mul_of_nonneg_right hcount_all (by positivity)
      _ = (∑ xv ∈ goodInit, (#(X.filter fun x => ∀ i : S, ∀ r', T (Fin.last k) i = some r' →
            x i.1 = snocX xv x r' i.1) : ℝ) * τ ^ #I_last) * τ ^ tagWeight T_init := by
          rw [← mul_assoc, Finset.sum_mul]
      _ ≤ (∑ _xv ∈ goodInit, (#X : ℝ)) * τ ^ tagWeight T_init :=
          mul_le_mul_of_nonneg_right (Finset.sum_le_sum hfiber) (by positivity)
      _ = ((#goodInit : ℝ) * τ ^ tagWeight T_init) * #X := by simp; ring
      _ ≤ (#X : ℝ) ^ k * #X := mul_le_mul_of_nonneg_right ih (Nat.cast_nonneg _)
      _ = (#X : ℝ) ^ (k + 1) := by rw [pow_succ]

/-- Sum of `(1 / (2 * p)) ^ (tagWeight T)` over all tags `T` equals `4 ^ (p * #S)`. -/
private theorem sum_tagWeight_pow {p : ℕ} (hp : 1 ≤ p) (S : Finset (Fin n)) :
    (∑ T : Fin (2 * p) → S → Option (Fin (2 * p)),
      ((1 : ℝ) / (2 * p)) ^ tagWeight T) = (4 : ℝ) ^ (p * #S) := by
  classical
  have hpR : (0 : ℝ) < 2 * p := by positivity
  let e : (Fin (2 * p) × S → Option (Fin (2 * p))) ≃ (Fin (2 * p) → S → Option (Fin (2 * p))) :=
    Equiv.curry _ _ _
  rw [← e.sum_comp]
  have hterm : ∀ f : Fin (2 * p) × S → Option (Fin (2 * p)),
      ((1 : ℝ) / (2 * p)) ^ tagWeight (e f) =
        ∏ q : Fin (2 * p) × S, if (f q).isSome then (1 : ℝ) / (2 * p) else 1 := by
    intro f
    rw [Fintype.prod_prod_type, tagWeight, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rfl
  simp_rw [hterm]
  rw [← Fintype.prod_sum
    (fun (_q : Fin (2 * p) × S) (o : Option (Fin (2 * p))) =>
      if o.isSome then (1 : ℝ) / (2 * p) else 1)]
  have hsingle : ∀ _q : Fin (2 * p) × S,
      (∑ o : Option (Fin (2 * p)), if o.isSome then (1 : ℝ) / (2 * p) else 1) = 2 := by
    intro _
    rw [Fintype.sum_option]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.isSome_some,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    push_cast
    ring
  rw [Finset.prod_congr rfl fun q _ => hsingle q, Finset.prod_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  rw [show 2 * p * #S = 2 * (p * #S) by ring, pow_mul]
  norm_num

/-- Total count of even `(2 * p)`-tuples in `X` on `S`: at most `#X^(2p) * (8p / τ)^(p * #S)`. -/
private theorem card_evenTuples_le {F S : Finset (Fin n)} {X : Finset (Fin n → Fin m)}
    {τ : ℝ} {p : ℕ} (hp : 1 ≤ p) (hτ : 2 * (p : ℝ) ≤ τ) (hSF : S ⊆ F) (hX : IsDense τ F X) :
    (#(@Finset.filter _ (fun xv : Fin (2 * p) → Fin n → Fin m =>
        (∀ r, xv r ∈ X) ∧ IsEvenTuple S xv) (Classical.decPred _) Finset.univ) : ℝ) ≤
      (#X : ℝ) ^ (2 * p) * (8 * (p : ℝ) / τ) ^ (p * #S) := by
  classical
  rw [show @Finset.filter _ (fun xv : Fin (2 * p) → Fin n → Fin m =>
        (∀ r, xv r ∈ X) ∧ IsEvenTuple S xv) (Classical.decPred _) Finset.univ =
      Finset.univ.filter (fun xv : Fin (2 * p) → Fin n → Fin m =>
        (∀ r, xv r ∈ X) ∧ IsEvenTuple S xv) from by ext; simp]
  have hτpos : 0 < τ := lt_of_lt_of_le (by positivity) hτ
  have hppos : (0 : ℝ) < 2 * p := by positivity
  let goodTags := Finset.univ.filter fun T : Fin (2 * p) → S → Option (Fin (2 * p)) =>
    IsValidTag T ∧ p * #S ≤ tagWeight T
  have hcover : (Finset.univ.filter fun xv : Fin (2 * p) → Fin n → Fin m =>
      (∀ r, xv r ∈ X) ∧ IsEvenTuple S xv) ⊆
      goodTags.biUnion fun T => Finset.univ.filter fun xv : Fin (2 * p) → Fin n → Fin m =>
        (∀ r, xv r ∈ X) ∧ MatchesTag T xv := by
    intro xv hxv
    obtain ⟨_, hxX, hev⟩ := Finset.mem_filter.mp hxv
    obtain ⟨T, hval, hw, hm⟩ := exists_validTag_of_isEvenTuple hev
    exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval, hw⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxX, hm⟩⟩
  have h1 : (#(Finset.univ.filter fun xv : Fin (2 * p) → Fin n → Fin m =>
      (∀ r, xv r ∈ X) ∧ IsEvenTuple S xv) : ℝ) ≤
      ∑ T ∈ goodTags, (#(Finset.univ.filter fun xv : Fin (2 * p) → Fin n → Fin m =>
        (∀ r, xv r ∈ X) ∧ MatchesTag T xv) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have h2 : ∀ T ∈ goodTags,
      (#(Finset.univ.filter fun xv : Fin (2 * p) → Fin n → Fin m =>
        (∀ r, xv r ∈ X) ∧ MatchesTag T xv) : ℝ) ≤
        (#X : ℝ) ^ (2 * p) * (2 * (p : ℝ) / τ) ^ (p * #S) *
          ((1 : ℝ) / (2 * p)) ^ tagWeight T := by
    intro T hT
    obtain ⟨_, hval, hw⟩ := Finset.mem_filter.mp hT
    have hcnt := card_matchesTag_mul_pow_le hτpos hSF hX T hval
    rw [show @Finset.filter _ (fun xv : Fin (2 * p) → Fin n → Fin m =>
          (∀ r, xv r ∈ X) ∧ MatchesTag T xv) (Classical.decPred _) Finset.univ =
        Finset.univ.filter (fun xv : Fin (2 * p) → Fin n → Fin m =>
          (∀ r, xv r ∈ X) ∧ MatchesTag T xv) from by ext; simp] at hcnt
    have hdiv : (#(Finset.univ.filter fun xv : Fin (2 * p) → Fin n → Fin m =>
        (∀ r, xv r ∈ X) ∧ MatchesTag T xv) : ℝ) ≤
        (#X : ℝ) ^ (2 * p) * (1 / τ) ^ tagWeight T := by
      have := (le_div_iff₀ (pow_pos hτpos (tagWeight T))).mpr hcnt
      simpa [div_eq_mul_inv, inv_pow] using this
    have hratio_le : 2 * (p : ℝ) / τ ≤ 1 := (div_le_one hτpos).mpr hτ
    have hpow_le : (1 / τ) ^ tagWeight T ≤
        (2 * (p : ℝ) / τ) ^ (p * #S) * ((1 : ℝ) / (2 * p)) ^ tagWeight T := by
      have heq : (1 / τ) ^ tagWeight T =
          (2 * (p : ℝ) / τ) ^ tagWeight T * ((1 : ℝ) / (2 * p)) ^ tagWeight T := by
        rw [← mul_pow]; congr 1; field_simp
      rw [heq]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by positivity) hratio_le hw) (by positivity)
    calc _ ≤ (#X : ℝ) ^ (2 * p) * (1 / τ) ^ tagWeight T := hdiv
      _ ≤ (#X : ℝ) ^ (2 * p) * ((2 * (p : ℝ) / τ) ^ (p * #S) *
            ((1 : ℝ) / (2 * p)) ^ tagWeight T) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = _ := by ring
  calc (#(Finset.univ.filter fun xv : Fin (2 * p) → Fin n → Fin m =>
          (∀ r, xv r ∈ X) ∧ IsEvenTuple S xv) : ℝ)
      ≤ ∑ T ∈ goodTags, (#X : ℝ) ^ (2 * p) * (2 * (p : ℝ) / τ) ^ (p * #S) *
          ((1 : ℝ) / (2 * p)) ^ tagWeight T := h1.trans (Finset.sum_le_sum h2)
    _ = (#X : ℝ) ^ (2 * p) * (2 * (p : ℝ) / τ) ^ (p * #S) *
          ∑ T ∈ goodTags, ((1 : ℝ) / (2 * p)) ^ tagWeight T := by rw [← Finset.mul_sum]
    _ ≤ (#X : ℝ) ^ (2 * p) * (2 * (p : ℝ) / τ) ^ (p * #S) *
          ∑ T : Fin (2 * p) → S → Option (Fin (2 * p)), ((1 : ℝ) / (2 * p)) ^ tagWeight T :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity)
          (by positivity)
    _ = (#X : ℝ) ^ (2 * p) * (2 * (p : ℝ) / τ) ^ (p * #S) * (4 : ℝ) ^ (p * #S) := by
        rw [sum_tagWeight_pow hp S]
    _ = (#X : ℝ) ^ (2 * p) * (8 * (p : ℝ) / τ) ^ (p * #S) := by
        rw [mul_assoc, ← mul_pow]; congr 2; ring

/-- Single-parity tail bound: the number of `x ∈ X` with `|indexSumY Y S x| > t * #Y` satisfies
`((#A / #X) * t) ^ 2 ≤ 4 * (16 * p / τ) ^ #S`. -/
private theorem card_biased_parity_sq_le {F S : Finset (Fin n)}
    {X : Finset (Fin n → Fin m)} {Y : Finset (Fin n → Fin m → Bool)}
    {τ t : ℝ} {D : ℕ} (hSF : S ⊆ F) (hSne : S.Nonempty) (hX : IsDense τ F X)
    (hXne : X.Nonempty) (hY : (2 : ℝ) ^ (n * m) ≤ 2 ^ D * #Y)
    (hτ : 2 * ((D + 1 : ℕ) : ℝ) ≤ τ) (ht : 0 < t) :
    ((#(X.filter fun x => t * #Y < |indexSumY Y S x|) : ℝ) / #X * t) ^ 2 ≤
      4 * (16 * ((D + 1 : ℕ) : ℝ) / τ) ^ #S := by
  classical
  let p : ℕ := D + 1
  have hp : 1 ≤ p := Nat.succ_le_succ (Nat.zero_le D)
  have hτpos : 0 < τ := lt_of_lt_of_le (by positivity) hτ
  have hYpos : (0 : ℝ) < #Y := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n * m) := by positivity
    nlinarith [show (0 : ℝ) < 2 ^ D by positivity]
  have hXpos : (0 : ℝ) < #X := by exact_mod_cast hXne.card_pos
  have hside : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      ∀ (A : Finset (Fin n → Fin m)), A ⊆ X →
        (∀ x ∈ A, t * #Y < sgn * indexSumY Y S x) →
        ((#A : ℝ) / #X * t) ^ 2 ≤ (16 * (p : ℝ) / τ) ^ #S := by
    intro sgn hsgn A hAX hA
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · simp only [Finset.card_empty, Nat.cast_zero, zero_div, zero_mul, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    have hsum_gt : (#A : ℝ) * (t * #Y) ≤ ∑ y ∈ Y, |∑ x ∈ A, ∏ i ∈ S, signVal (y i (x i))| := by
      have h1 : (#A : ℝ) * (t * #Y) ≤ ∑ x ∈ A, sgn * indexSumY Y S x := by
        calc (#A : ℝ) * (t * #Y) = ∑ _x ∈ A, (t * #Y) := by simp
          _ ≤ ∑ x ∈ A, sgn * indexSumY Y S x := Finset.sum_le_sum fun x hx => (hA x hx).le
      have h2 : (∑ x ∈ A, sgn * indexSumY Y S x) =
          ∑ y ∈ Y, sgn * (∑ x ∈ A, ∏ i ∈ S, signVal (y i (x i))) := by
        simp only [indexSumY, Finset.mul_sum]
        rw [Finset.sum_comm]
      have h3 : (∑ y ∈ Y, sgn * (∑ x ∈ A, ∏ i ∈ S, signVal (y i (x i)))) ≤
          ∑ y ∈ Y, |∑ x ∈ A, ∏ i ∈ S, signVal (y i (x i))| :=
        Finset.sum_le_sum fun y _ => by
          rcases hsgn with rfl | rfl
          · simpa using le_abs_self _
          · simpa using neg_le_abs _
      exact h1.trans (h2 ▸ h3)
    have hpow_le : ((#A : ℝ) * (t * #Y)) ^ (2 * p) ≤
        (#Y : ℝ) ^ (2 * p - 1) *
          ∑ y ∈ Y, |∑ x ∈ A, ∏ i ∈ S, signVal (y i (x i))| ^ (2 * p) := by
      have h2p : 2 * p = (2 * p - 1) + 1 := by omega
      calc ((#A : ℝ) * (t * #Y)) ^ (2 * p)
          ≤ (∑ y ∈ Y, |∑ x ∈ A, ∏ i ∈ S, signVal (y i (x i))|) ^ (2 * p) :=
            pow_le_pow_left₀ (by positivity) hsum_gt (2 * p)
        _ ≤ (#Y : ℝ) ^ (2 * p - 1) *
              ∑ y ∈ Y, |∑ x ∈ A, ∏ i ∈ S, signVal (y i (x i))| ^ (2 * p) := by
            rw [h2p]
            exact pow_sum_le_card_mul_sum_pow (fun _ _ => abs_nonneg _) (2 * p - 1)
    have habs_even : ∀ r : ℝ, |r| ^ (2 * p) = r ^ (2 * p) := fun r => by
      rw [pow_mul, sq_abs, ← pow_mul]
    simp_rw [habs_even] at hpow_le
    have hsum_all : (∑ y ∈ Y, (∑ x ∈ A, ∏ i ∈ S, signVal (y i (x i))) ^ (2 * p)) ≤
        ∑ y : Fin n → Fin m → Bool, (∑ x ∈ A, ∏ i ∈ S, signVal (y i (x i))) ^ (2 * p) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => by
        rw [pow_mul]; positivity
    have hexpand : (∑ y : Fin n → Fin m → Bool,
          (∑ x ∈ A, ∏ i ∈ S, signVal (y i (x i))) ^ (2 * p)) =
        (2 : ℝ) ^ (n * m) *
          (#(Finset.univ.filter fun xv : Fin (2 * p) → Fin n → Fin m =>
            (∀ r, xv r ∈ A) ∧ IsEvenTuple S xv) : ℝ) := by
      have hpow_sum : ∀ y : Fin n → Fin m → Bool,
          (∑ x ∈ A, ∏ i ∈ S, signVal (y i (x i))) ^ (2 * p) =
          ∑ xv ∈ Finset.univ.filter (fun xv : Fin (2 * p) → Fin n → Fin m => ∀ r, xv r ∈ A),
            ∏ r : Fin (2 * p), ∏ i ∈ S, signVal (y i (xv r i)) := by
        intro y
        rw [Finset.sum_pow']
        have hpi : (Fintype.piFinset fun _ : Fin (2 * p) => A) =
            Finset.univ.filter (fun xv : Fin (2 * p) → Fin n → Fin m => ∀ r, xv r ∈ A) := by
          ext xv; simp [Fintype.mem_piFinset]
        rw [hpi]
      simp_rw [hpow_sum]
      rw [Finset.sum_comm]
      simp_rw [sum_prod_signVal_ind S]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_comm]
      congr 1
      exact_mod_cast congrArg Finset.card (by ext xv; simp [and_comm])
    have hA_le_X : (#(Finset.univ.filter fun xv : Fin (2 * p) → Fin n → Fin m =>
        (∀ r, xv r ∈ A) ∧ IsEvenTuple S xv) : ℝ) ≤
        (#(Finset.univ.filter fun xv : Fin (2 * p) → Fin n → Fin m =>
          (∀ r, xv r ∈ X) ∧ IsEvenTuple S xv) : ℝ) := by
      exact_mod_cast Finset.card_le_card fun xv hxv => by
        obtain ⟨_, hxA, hev⟩ := Finset.mem_filter.mp hxv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => hAX (hxA r), hev⟩
    have hcomb : ((#A : ℝ) * t) ^ (2 * p) * (#Y : ℝ) ≤
        (2 : ℝ) ^ (n * m) * ((#X : ℝ) ^ (2 * p) * (8 * (p : ℝ) / τ) ^ (p * #S)) := by
      have hYpow : (#Y : ℝ) ^ (2 * p) = (#Y : ℝ) ^ (2 * p - 1) * #Y := by
        cases h : 2 * p with
        | zero => omega
        | succ q => simp [pow_succ]
      have hlhs : ((#A : ℝ) * (t * #Y)) ^ (2 * p) =
          (#Y : ℝ) ^ (2 * p - 1) * (((#A : ℝ) * t) ^ (2 * p) * #Y) := by
        rw [← mul_assoc, mul_pow, hYpow]
        ring
      have hev_le := card_evenTuples_le hp hτ hSF hX
      rw [show @Finset.filter _ (fun xv : Fin (2 * p) → Fin n → Fin m =>
            (∀ r, xv r ∈ X) ∧ IsEvenTuple S xv) (Classical.decPred _) Finset.univ =
          Finset.univ.filter (fun xv : Fin (2 * p) → Fin n → Fin m =>
            (∀ r, xv r ∈ X) ∧ IsEvenTuple S xv) from by ext; simp] at hev_le
      have htot := hpow_le.trans (mul_le_mul_of_nonneg_left (hsum_all.trans (hexpand ▸
        mul_le_mul_of_nonneg_left (hA_le_X.trans hev_le)
          (by positivity))) (by positivity))
      rw [hlhs] at htot
      exact le_of_mul_le_mul_left htot (pow_pos hYpos _)
    have h2Dp : (2 : ℝ) ^ (n * m) ≤ (2 : ℝ) ^ p * #Y := by
      have h2le : (2 : ℝ) ^ D ≤ (2 : ℝ) ^ p := pow_le_pow_right₀ one_le_two (by omega)
      exact hY.trans (mul_le_mul_of_nonneg_right h2le hYpos.le)
    have hdivY : ((#A : ℝ) * t) ^ (2 * p) ≤
        (2 : ℝ) ^ p * (#X : ℝ) ^ (2 * p) * (8 * (p : ℝ) / τ) ^ (p * #S) := by
      have hmul' : ((#A : ℝ) * t) ^ (2 * p) * #Y ≤
          ((2 : ℝ) ^ p * (#X : ℝ) ^ (2 * p) * (8 * (p : ℝ) / τ) ^ (p * #S)) * #Y :=
        calc ((#A : ℝ) * t) ^ (2 * p) * #Y
            ≤ (2 : ℝ) ^ (n * m) * ((#X : ℝ) ^ (2 * p) * (8 * (p : ℝ) / τ) ^ (p * #S)) := hcomb
          _ ≤ ((2 : ℝ) ^ p * #Y) * ((#X : ℝ) ^ (2 * p) * (8 * (p : ℝ) / τ) ^ (p * #S)) :=
              mul_le_mul_of_nonneg_right h2Dp (by positivity)
          _ = ((2 : ℝ) ^ p * (#X : ℝ) ^ (2 * p) * (8 * (p : ℝ) / τ) ^ (p * #S)) * #Y := by ring
      exact le_of_mul_le_mul_right hmul' hYpos
    have h2S : (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (p * #S) :=
      pow_le_pow_right₀ one_le_two (Nat.le_mul_of_pos_right p hSne.card_pos)
    have hpow_p : (((#A : ℝ) / #X * t) ^ 2) ^ p ≤ ((16 * (p : ℝ) / τ) ^ #S) ^ p := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm #S p]
      have hrew : ((#A : ℝ) / #X * t) ^ (2 * p) =
          ((#A : ℝ) * t) ^ (2 * p) / (#X : ℝ) ^ (2 * p) := by
        rw [div_mul_eq_mul_div, div_pow]
      rw [hrew, div_le_iff₀ (pow_pos hXpos _)]
      calc ((#A : ℝ) * t) ^ (2 * p)
          ≤ (2 : ℝ) ^ p * (#X : ℝ) ^ (2 * p) * (8 * (p : ℝ) / τ) ^ (p * #S) := hdivY
        _ ≤ (2 : ℝ) ^ (p * #S) * (#X : ℝ) ^ (2 * p) * (8 * (p : ℝ) / τ) ^ (p * #S) := by
            gcongr
        _ = (16 * (p : ℝ) / τ) ^ (p * #S) * (#X : ℝ) ^ (2 * p) := by
            rw [mul_right_comm, ← mul_pow]; congr 2; ring
    exact le_of_pow_le_pow_left₀ (by omega : p ≠ 0) (by positivity) hpow_p
  let Apos := X.filter fun x => t * #Y < indexSumY Y S x
  let Aneg := X.filter fun x => t * #Y < (-1) * indexSumY Y S x
  have hsub : (X.filter fun x => t * #Y < |indexSumY Y S x|) ⊆ Apos ∪ Aneg := by
    intro x hx
    obtain ⟨hxX, hgt⟩ := Finset.mem_filter.mp hx
    rw [Finset.mem_union]
    rcases lt_or_gt_of_ne (a := indexSumY Y S x) (b := 0)
        (by intro h0; rw [h0, abs_zero] at hgt; linarith [mul_pos ht hYpos]) with
      hneg | hpos
    · rw [abs_of_neg hneg] at hgt
      exact Or.inr (Finset.mem_filter.mpr ⟨hxX, by linarith⟩)
    · rw [abs_of_pos hpos] at hgt
      exact Or.inl (Finset.mem_filter.mpr ⟨hxX, by linarith⟩)
  have hcard : (#(X.filter fun x => t * #Y < |indexSumY Y S x|) : ℝ) ≤ #Apos + #Aneg := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hp1 := hside 1 (Or.inl rfl) Apos (Finset.filter_subset _ _) fun x hx => by
    simpa using (Finset.mem_filter.mp hx).2
  have hp2 := hside (-1) (Or.inr rfl) Aneg (Finset.filter_subset _ _) fun x hx =>
    (Finset.mem_filter.mp hx).2
  have hle : (#(X.filter fun x => t * #Y < |indexSumY Y S x|) : ℝ) / #X * t ≤
      (#Apos : ℝ) / #X * t + (#Aneg : ℝ) / #X * t := by
    rw [← add_mul, ← add_div]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcard hXpos.le) ht.le
  have hsq : ((#Apos : ℝ) / #X * t + (#Aneg : ℝ) / #X * t) ^ 2 ≤
      2 * (((#Apos : ℝ) / #X * t) ^ 2 + ((#Aneg : ℝ) / #X * t) ^ 2) := by
    nlinarith [sq_nonneg ((#Apos : ℝ) / #X * t - (#Aneg : ℝ) / #X * t)]
  calc ((#(X.filter fun x => t * #Y < |indexSumY Y S x|) : ℝ) / #X * t) ^ 2
      ≤ ((#Apos : ℝ) / #X * t + (#Aneg : ℝ) / #X * t) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hle 2
    _ ≤ 2 * (((#Apos : ℝ) / #X * t) ^ 2 + ((#Aneg : ℝ) / #X * t) ^ 2) := hsq
    _ ≤ 2 * ((16 * (p : ℝ) / τ) ^ #S + (16 * (p : ℝ) / τ) ^ #S) := by linarith
    _ = 4 * (16 * (p : ℝ) / τ) ^ #S := by ring

/-- **Pointwise-Good-Alice Lemma** for `Ind_m`: if `X` is `τ`-dense on `F` and `#Y ≥ 2^(n*m - D)`,
with `1024 * n^4 * (D + 1) ≤ δ^2 * η^2 * τ`, then at most a `δ`-fraction of `X` fails
`IndexBalanced η F Y`. -/
theorem card_bad_index_le {F : Finset (Fin n)} {X : Finset (Fin n → Fin m)}
    {Y : Finset (Fin n → Fin m → Bool)} {τ η δ : ℝ} {D : ℕ}
    (hn : 1 ≤ n) (hX : IsDense τ F X) (hXne : X.Nonempty)
    (hY : (2 : ℝ) ^ (n * m) ≤ 2 ^ D * #Y)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hparam : 1024 * (n : ℝ) ^ 4 * ((D + 1 : ℕ) : ℝ) ≤ δ ^ 2 * η ^ 2 * τ) :
    (#(@Finset.filter _ (fun x => ¬IndexBalanced η F Y x) (Classical.decPred _) X) : ℝ) ≤
      δ * #X := by
  classical
  rw [show @Finset.filter _ (fun x => ¬IndexBalanced η F Y x) (Classical.decPred _) X =
      X.filter (fun x => ¬IndexBalanced η F Y x) from by ext; simp]
  have hYne : Y.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Nat.cast_zero, mul_zero] at hY
    exact not_le.mpr (by positivity : (0 : ℝ) < 2 ^ (n * m)) hY
  have hYpos : (0 : ℝ) < #Y := by exact_mod_cast hYne.card_pos
  have hXpos : (0 : ℝ) < #X := by exact_mod_cast hXne.card_pos
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hτpos : 0 < τ := by
    have hpos : 0 < 1024 * (n : ℝ) ^ 4 * ((D + 1 : ℕ) : ℝ) := by positivity
    nlinarith [mul_pos (pow_pos hδ0 2) (pow_pos hη0 2)]
  have hτ_ge : 2 * ((D + 1 : ℕ) : ℝ) ≤ τ := by
    have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
    have hη2 : η ^ 2 ≤ 1 := by nlinarith
    have h1 : δ ^ 2 * η ^ 2 ≤ 1 := by nlinarith [sq_nonneg δ, sq_nonneg η]
    have h2 : 1 ≤ (n : ℝ) ^ 4 := one_le_pow₀ hnR
    nlinarith
  have hbad_cover : (X.filter fun x => ¬IndexBalanced η F Y x) ⊆
      (F.powerset.filter Finset.Nonempty).biUnion fun S =>
        X.filter fun x => η * (1 / (2 * (n : ℝ))) ^ #S * #Y < |indexSumY Y S x| := by
    intro x hx
    obtain ⟨hxX, hnbal⟩ := Finset.mem_filter.mp hx
    by_contra hnone
    apply hnbal
    intro I hIF β
    let law : PMF (I → Bool) :=
      (PMF.uniformOfFinset Y hYne).map fun y (i : I) => y i.1 (x i.1)
    have hbias : ∀ S' : Finset I, S'.Nonempty →
        |bias law S'| ≤ η * (1 / (2 * (Fintype.card I : ℝ))) ^ #S' := by
      intro S' hS'
      let S : Finset (Fin n) := S'.map (Function.Embedding.subtype (· ∈ I))
      have hSF : S ⊆ F := fun i hi => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
        exact hIF j.2
      have hSne : S.Nonempty := by simpa [S] using hS'
      have hcardS : #S = #S' := Finset.card_map _
      have hnot : ¬(η * (1 / (2 * (n : ℝ))) ^ #S * #Y < |indexSumY Y S x|) := by
        intro hgt
        apply hnone
        exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr hSF, hSne⟩, Finset.mem_filter.mpr ⟨hxX, hgt⟩⟩
      push Not at hnot
      have hlaw_bias : bias law S' = indexSumY Y S x / #Y := by
        unfold law
        rw [bias_map]
        have hsum_unif : (∑ y : Fin n → Fin m → Bool,
            ((PMF.uniformOfFinset Y hYne) y).toReal *
              chi ℝ S' (fun i : I => y i.1 (x i.1))) =
            ∑ y ∈ Y, (#Y : ℝ)⁻¹ * chi ℝ S' (fun i : I => y i.1 (x i.1)) := by
          rw [← Finset.sum_subset (Finset.subset_univ Y)]
          · refine Finset.sum_congr rfl fun y hy => by
              simp [PMF.uniformOfFinset_apply, hy]
          · intro y _ hy
            simp [PMF.uniformOfFinset_apply, hy]
        rw [hsum_unif, ← Finset.mul_sum, inv_mul_eq_div]
        congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [chi_eq_prod_signVal]
        exact (Finset.prod_map S' (Function.Embedding.subtype (· ∈ I))
          (fun i => signVal (y i (x i)))).symm
      rw [hlaw_bias, abs_div, abs_of_pos hYpos, div_le_iff₀ hYpos]
      refine hnot.trans (mul_le_mul_of_nonneg_right ?_ hYpos.le)
      rw [hcardS]
      have hI_pos : (0 : ℝ) < Fintype.card I := by
        have hIne : I.Nonempty := hSne.mono (fun i hi => by
          obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi; exact j.2)
        simpa [Fintype.card_coe] using (Nat.cast_pos (α := ℝ)).mpr hIne.card_pos
      have hI_le : (Fintype.card I : ℝ) ≤ n := by
        simpa [Fintype.card_coe, Fintype.card_fin] using
          (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ I)
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ #S') hη0.le
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hpv := abs_mul_mass_sub_one_le_of_bias_le law hη0.le hbias (I.restrict β)
    have hlaw_apply : (law (I.restrict β)).toReal =
        (#(Y.filter fun y => ∀ i ∈ I, y i (x i) = β i) : ℝ) / #Y := by
      unfold law
      rw [← _root_.PMF.toOuterMeasure_apply_singleton, _root_.PMF.toOuterMeasure_map_apply,
        PMF.toOuterMeasure_uniformOfFinset_toReal]
      congr 3
      ext y
      simp only [Finset.mem_filter, Set.mem_preimage, Set.mem_singleton_iff]
      exact and_congr_right fun _ =>
        ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i.1 i.2⟩
    simpa [hlaw_apply, Fintype.card_coe] using hpv
  have hsingle : ∀ S ∈ F.powerset.filter Finset.Nonempty,
      (#(X.filter fun x => η * (1 / (2 * (n : ℝ))) ^ #S * #Y < |indexSumY Y S x|) : ℝ) ≤
        δ * (1 / (2 * (n : ℝ))) ^ #S * #X := by
    intro S hS
    obtain ⟨hSF, hSne⟩ := Finset.mem_filter.mp hS
    have hSF' : S ⊆ F := Finset.mem_powerset.mp hSF
    set t := η * (1 / (2 * (n : ℝ))) ^ #S
    have ht : 0 < t := by positivity
    have hsq := card_biased_parity_sq_le hSF' hSne hX hXne hY hτ_ge ht
    have hratio : 16 * ((D + 1 : ℕ) : ℝ) / τ ≤
        (1 / 4 : ℝ) * (δ * η / (4 * (n : ℝ) ^ 2)) ^ 2 := by
      rw [div_pow, mul_div_assoc', div_le_div_iff₀ hτpos (by positivity)]
      have : (4 * (n : ℝ) ^ 2) ^ 2 = 16 * (n : ℝ) ^ 4 := by ring
      have : (δ * η) ^ 2 = δ ^ 2 * η ^ 2 := by ring
      nlinarith
    have hpow_le : 4 * (16 * ((D + 1 : ℕ) : ℝ) / τ) ^ #S ≤
        (δ * (1 / (2 * (n : ℝ))) ^ #S * t) ^ 2 := by
      have hS1 : 1 ≤ #S := hSne.card_pos
      have h4_le : (1 / 4 : ℝ) ^ #S ≤ 1 / 4 := by
        calc (1 / 4 : ℝ) ^ #S ≤ (1 / 4 : ℝ) ^ 1 :=
              pow_le_pow_of_le_one (by positivity) (by norm_num) hS1
          _ = 1 / 4 := pow_one _
      have hbase_le : (δ * η / (4 * (n : ℝ) ^ 2)) ^ 2 ≤ (1 / (4 * (n : ℝ) ^ 2)) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        have : δ * η ≤ 1 := by nlinarith
        exact div_le_div_of_nonneg_right this (by positivity)
      have hsplit : ((δ * η / (4 * (n : ℝ) ^ 2)) ^ 2) ^ #S =
          (δ * η / (4 * (n : ℝ) ^ 2)) ^ 2 * ((δ * η / (4 * (n : ℝ) ^ 2)) ^ 2) ^ (#S - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hS1, pow_succ, mul_comm]
      calc 4 * (16 * ((D + 1 : ℕ) : ℝ) / τ) ^ #S
          ≤ 4 * ((1 / 4 : ℝ) * (δ * η / (4 * (n : ℝ) ^ 2)) ^ 2) ^ #S := by
            gcongr
        _ = (4 * (1 / 4 : ℝ) ^ #S) * ((δ * η / (4 * (n : ℝ) ^ 2)) ^ 2) ^ #S := by
            rw [mul_pow]; ring
        _ ≤ (4 * (1 / 4 : ℝ)) * ((δ * η / (4 * (n : ℝ) ^ 2)) ^ 2) ^ #S := by gcongr
        _ = (δ * η / (4 * (n : ℝ) ^ 2)) ^ 2 *
              ((δ * η / (4 * (n : ℝ) ^ 2)) ^ 2) ^ (#S - 1) := by rw [hsplit]; ring
        _ ≤ (δ * η / (4 * (n : ℝ) ^ 2)) ^ 2 *
              ((1 / (4 * (n : ℝ) ^ 2)) ^ 2) ^ (#S - 1) := by gcongr
        _ = (δ * η) ^ 2 * ((1 / (4 * (n : ℝ) ^ 2)) ^ 2) ^ #S := by
            have h1 : (δ * η / (4 * (n : ℝ) ^ 2)) ^ 2 =
                (δ * η) ^ 2 * (1 / (4 * (n : ℝ) ^ 2)) ^ 2 := by ring
            have h2 : ((1 / (4 * (n : ℝ) ^ 2)) ^ 2) ^ #S =
                (1 / (4 * (n : ℝ) ^ 2)) ^ 2 * ((1 / (4 * (n : ℝ) ^ 2)) ^ 2) ^ (#S - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hS1, pow_succ, mul_comm]
            rw [h1, h2]; ring
        _ = (δ * (1 / (2 * (n : ℝ))) ^ #S * t) ^ 2 := by
            have h4n : (1 / (4 * (n : ℝ) ^ 2)) = (1 / (2 * (n : ℝ))) ^ 2 := by ring
            dsimp [t]
            rw [h4n, ← pow_mul, ← pow_mul]
            ring
    have hle_root : (#(X.filter fun x => t * #Y < |indexSumY Y S x|) : ℝ) / #X * t ≤
        δ * (1 / (2 * (n : ℝ))) ^ #S * t :=
      le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity) (hsq.trans hpow_le)
    have hdiv := le_of_mul_le_mul_right hle_root ht
    exact (div_le_iff₀ hXpos).mp hdiv
  have hsum_geom : (∑ S ∈ F.powerset.filter Finset.Nonempty, (1 / (2 * (n : ℝ))) ^ #S) ≤ 1 := by
    have hFn : (#F : ℝ) * (1 / (2 * (n : ℝ))) ≤ 1 / 2 := by
      have hFle : (#F : ℝ) ≤ n := by
        simpa [Fintype.card_fin] using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ F)
      have hpos : (0 : ℝ) < 2 * n := by positivity
      calc (#F : ℝ) * (1 / (2 * (n : ℝ))) ≤ n * (1 / (2 * (n : ℝ))) := by gcongr
        _ = 1 / 2 := by field_simp
    have hq1 : (1 / (2 * (n : ℝ))) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    exact Finset.sum_nonempty_powerset_pow_card_le_one F (by positivity) hq1 hFn
  calc (#(X.filter fun x => ¬IndexBalanced η F Y x) : ℝ)
      ≤ ∑ S ∈ F.powerset.filter Finset.Nonempty,
          (#(X.filter fun x => η * (1 / (2 * (n : ℝ))) ^ #S * #Y < |indexSumY Y S x|) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hbad_cover).trans Finset.card_biUnion_le
    _ ≤ ∑ S ∈ F.powerset.filter Finset.Nonempty, δ * (1 / (2 * (n : ℝ))) ^ #S * #X :=
        Finset.sum_le_sum hsingle
    _ = (δ * #X) * ∑ S ∈ F.powerset.filter Finset.Nonempty, (1 / (2 * (n : ℝ))) ^ #S := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => by ring
    _ ≤ (δ * #X) * 1 := mul_le_mul_of_nonneg_left hsum_geom (by positivity)
    _ = δ * #X := mul_one _

end IndexMoment


end CslibFrontier.Computability.Communication.Lifting
