module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.LMN
public import CslibFrontier.Computability.Circuit.Boolean.MultiSwitchingBlock
import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Computability.DecisionTree.Fourier
import CslibFrontier.Foundations.Combinatorics.Hypergeometric
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Foundations.Data.Nat.Div
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Multi-switching lemma and tight Fourier tails for constant-depth Boolean circuit families

This module formalizes a multi-switching lemma via tree-walk encoding and applies it inductively
across all depth layers of a family of `m₀` unbounded fan-in Boolean circuits
`W : Fin m₀ → Circuit Unbounded.signature n 1` of depth at most `D` and total gate count `G`,
yielding tight level-`k` Fourier tail bounds for arbitrary Boolean combinations of the family.

## Main results

* `Cslib.Circuits.Boolean.two_pow_mul_card_filter_not_commonShallow_le`: multi-stage
  multi-switching counting bound for a family of constant-depth unbounded fan-in circuits.
* `Cslib.Circuits.Boolean.sum_fourierCoeff_sq_comp_le_of_circuitFamily`: tight Fourier tail
  bound for any Boolean combination of a family of constant-depth unbounded fan-in circuits.
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib Cslib.BitString Cslib.DecisionTree Cslib.Logic.PL Cslib.Circuits
open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Unbounded Finset
open scoped BigOperators

/-! ### Tree-walk encoding and single-stage multi-switching counting -/

section TreeWalk

variable {n G : ℕ}

/-- Tree-walk decoder: follows `pCode` down `T` (reading `θ v` on `none`, unassigning `v` on
`some b`) and decodes `dCode` at the leaf via `decodeMultiDNF`. -/
private def walkDecode (leafDNF : PartialAssignment (Fin n) → Fin G → DNF (Fin n)) :
    DecisionTree (Fin n) Unit → PartialAssignment (Fin n) → PartialAssignment (Fin n) →
    List (Option Bool) → MultiCode G → PartialAssignment (Fin n)
  | .leaf (), ρL, θ, _, dCode => decodeMultiDNF (leafDNF ρL) θ dCode
  | .node _ _ _, _, θ, [], _ => θ
  | .node v T₀ T₁, ρ, θ, none :: pCode, dCode =>
    let b := (θ v).getD false
    walkDecode leafDNF (cond b T₁ T₀) (Function.update ρ v (some b)) θ pCode dCode
  | .node v T₀ T₁, ρ, θ, some b :: pCode, dCode =>
    Function.update
      (walkDecode leafDNF (cond b T₁ T₀) (Function.update ρ v (some b)) θ pCode dCode) v none

/-- Walk down a fixed `CommonTree` `T` under `ρ` for an extension `ρ'` that fails
`CommonShallow budget t` on `f_next` (with `T.depth ≤ budget`), returning an invertible
`(θ, pCode, dCode)` encoding fixing exactly `budget` more free variables. -/
private theorem exists_walk_encoding {ιPrev ιNext : Type*} {t : ℕ} (ht : 1 ≤ t) {w : ℕ}
    {f_prev : ιPrev → BitString n → Bool} {f_next_all : ιNext → BitString n → Bool}
    {f_next : Fin G → BitString n → Bool}
    (leafDNF : PartialAssignment (Fin n) → Fin G → DNF (Fin n))
    (hleaf_w : ∀ ρL, (∀ g, Shallow t ρL (f_prev g)) →
      ∀ g, ∀ u ∈ leafDNF ρL g, u.length ≤ w ∧ (u.map Prod.fst).Nodup)
    (hleaf_imp : ∀ ρL, (∀ g, Shallow t ρL (f_prev g)) →
      ∀ g (ρ' : PartialAssignment (Fin n)), ρ'.Extends ρL →
        ¬ Shallow t ρ' (f_next g) → ∃ x, t ≤ (leafDNF ρL g).pathLength ρ' x)
    (hbridge : ∀ ρL, (∀ g, Shallow t ρL (f_prev g)) →
      ∀ b (ρ'' : PartialAssignment (Fin n)), ρ''.Extends ρL →
        CommonShallow b t ρ'' f_next → CommonShallow b t ρ'' f_next_all) :
    ∀ (T : DecisionTree (Fin n) Unit) (ρ ρ' : PartialAssignment (Fin n)) (budget : ℕ),
      CommonTree t ρ f_prev T → T.depth ≤ budget → ρ'.Extends ρ →
      ¬ CommonShallow budget t ρ' f_next_all →
      ∃ (θ : PartialAssignment (Fin n)) (pCode : List (Option Bool)) (dCode : MultiCode G),
        θ.Extends ρ' ∧ #θ.free = #ρ'.free - budget ∧
        pCode.length ≤ T.depth ∧
        (pCode.filter Option.isSome).length ≤ budget ∧
        multiCodeLen dCode = budget - (pCode.filter Option.isSome).length ∧
        (∀ blk ∈ dCode, blk.2 ≠ [] ∧ ∀ e ∈ blk.2, e.1 < w) ∧
        (budget - (pCode.filter Option.isSome).length = 0 → dCode = []) ∧
        (1 ≤ budget - (pCode.filter Option.isSome).length →
          dCode.length ≤ (budget - (pCode.filter Option.isSome).length) / t + 1) ∧
        (∀ pad : List (Option Bool),
          walkDecode leafDNF T ρ θ (pCode ++ pad) dCode = ρ') := by
  intro T
  induction T with
  | leaf u =>
    cases u
    intro ρ ρ' budget hT _ hext hbad
    have hbad' : ¬ CommonShallow budget t ρ' f_next := fun h => hbad (hbridge ρ hT budget ρ' hext h)
    obtain ⟨θ, dCode, hθ_ext, hθ_free, hdec, hlen, hok, h0, hcnt⟩ :=
      exists_multiDNF_encoding (hleaf_w ρ hT) (hleaf_imp ρ hT) ht budget ρ' hext hbad'
    refine ⟨θ, [], dCode, hθ_ext, hθ_free, by simp, by simp, by simpa using hlen, hok,
      by simpa using h0, by simpa using hcnt, fun pad => ?_⟩
    simpa [walkDecode] using hdec
  | node v T₀ T₁ ih₀ ih₁ =>
    intro ρ ρ' budget ⟨hv_ρ, hT₀, hT₁⟩ hdepth hext hbad
    have hdepth' : max T₀.depth T₁.depth + 1 ≤ budget := by simpa using hdepth
    cases hρ'v : ρ' v with
    | some b =>
      have hext_b : ρ'.Extends (Function.update ρ v (some b)) := fun i c hi => by
        rcases eq_or_ne i v with rfl | hne
        · simp only [Function.update_self, Option.some.injEq] at hi; subst hi; exact hρ'v
        · simp only [Function.update_of_ne hne] at hi; exact hext i c hi
      cases b with
      | false =>
        obtain ⟨θ, pCode, dCode, hθ_ext, hθ_free, hplen, hale, hdlen, hdok, hd0, hdcnt, hdec⟩ :=
          ih₀ (Function.update ρ v (some false)) ρ' budget hT₀ (by omega) hext_b hbad
        refine ⟨θ, none :: pCode, dCode, hθ_ext, hθ_free, ?_, ?_, ?_, hdok, ?_, ?_, fun pad => ?_⟩
        · simp only [List.length_cons, DecisionTree.depth_node]; omega
        · simpa using hale
        · simpa using hdlen
        · simpa using hd0
        · simpa using hdcnt
        · have hθv : θ v = some false := hθ_ext v false hρ'v
          simpa [walkDecode, hθv] using hdec pad
      | true =>
        obtain ⟨θ, pCode, dCode, hθ_ext, hθ_free, hplen, hale, hdlen, hdok, hd0, hdcnt, hdec⟩ :=
          ih₁ (Function.update ρ v (some true)) ρ' budget hT₁ (by omega) hext_b hbad
        refine ⟨θ, none :: pCode, dCode, hθ_ext, hθ_free, ?_, ?_, ?_, hdok, ?_, ?_, fun pad => ?_⟩
        · simp only [List.length_cons, DecisionTree.depth_node]; omega
        · simpa using hale
        · simpa using hdlen
        · simpa using hd0
        · simpa using hdcnt
        · have hθv : θ v = some true := hθ_ext v true hρ'v
          simpa [walkDecode, hθv] using hdec pad
    | none =>
      obtain ⟨budget', rfl⟩ : ∃ budget', budget = budget' + 1 := ⟨budget - 1, by omega⟩
      have hex_b : ∃ b : Bool,
        ¬ CommonShallow budget' t (Function.update ρ' v (some b)) f_next_all := by
        by_contra hall
        push Not at hall
        exact hbad (commonShallow_of_update hρ'v (hall false) (hall true))
      obtain ⟨b, hb⟩ := hex_b
      have hext_b :
          PartialAssignment.Extends (Function.update ρ' v (some b)) (Function.update ρ v (some b))
            :=
        fun i c hi => by
          rcases eq_or_ne i v with rfl | hne
          · simp only [Function.update_self, Option.some.injEq] at hi; subst hi; simp
          · simp only [Function.update_of_ne hne] at hi ⊢; exact hext i c hi
      have hfree_b : #(PartialAssignment.free (Function.update ρ' v (some b))) = #ρ'.free - 1 := by
        rw [PartialAssignment.free_update, card_erase_of_mem (PartialAssignment.mem_free.2 hρ'v)]
      have hext_step : PartialAssignment.Extends (Function.update ρ' v (some b)) ρ' :=
        fun i c hi => by
          have hine : i ≠ v := fun heq => by rw [heq, hρ'v] at hi; simp at hi
          simp [hine, hi]
      have hun : Function.update (Function.update ρ' v (some b)) v none = ρ' := by
        funext i
        rcases eq_or_ne i v with rfl | hne
        · simp [hρ'v]
        · simp [hne]
      cases b with
      | false =>
        obtain ⟨θ, pCode, dCode, hθ_ext, hθ_free, hplen, hale, hdlen, hdok, hd0, hdcnt, hdec⟩ :=
          ih₀ (Function.update ρ v (some false)) (Function.update ρ' v (some false)) budget'
            hT₀ (by omega) hext_b hb
        refine ⟨θ, some false :: pCode, dCode, hθ_ext.trans hext_step, by omega, ?_, ?_, ?_, hdok,
          ?_, ?_, fun pad => ?_⟩
        · simp only [List.length_cons, DecisionTree.depth_node]; omega
        · simp only [List.filter_cons, Option.isSome_some, ↓reduceIte, List.length_cons]; omega
        · simp only [List.filter_cons, Option.isSome_some, ↓reduceIte, List.length_cons,
            Nat.succ_sub_succ_eq_sub]; exact hdlen
        · simp only [List.filter_cons, Option.isSome_some, ↓reduceIte, List.length_cons,
            Nat.succ_sub_succ_eq_sub]; exact hd0
        · simp only [List.filter_cons, Option.isSome_some, ↓reduceIte, List.length_cons,
            Nat.succ_sub_succ_eq_sub]; exact hdcnt
        · simpa [walkDecode, hun] using congrArg (Function.update · v none) (hdec pad)
      | true =>
        obtain ⟨θ, pCode, dCode, hθ_ext, hθ_free, hplen, hale, hdlen, hdok, hd0, hdcnt, hdec⟩ :=
          ih₁ (Function.update ρ v (some true)) (Function.update ρ' v (some true)) budget'
            hT₁ (by omega) hext_b hb
        refine ⟨θ, some true :: pCode, dCode, hθ_ext.trans hext_step, by omega, ?_, ?_, ?_, hdok,
          ?_, ?_, fun pad => ?_⟩
        · simp only [List.length_cons, DecisionTree.depth_node]; omega
        · simp only [List.filter_cons, Option.isSome_some, ↓reduceIte, List.length_cons]; omega
        · simp only [List.filter_cons, Option.isSome_some, ↓reduceIte, List.length_cons,
            Nat.succ_sub_succ_eq_sub]; exact hdlen
        · simp only [List.filter_cons, Option.isSome_some, ↓reduceIte, List.length_cons,
            Nat.succ_sub_succ_eq_sub]; exact hd0
        · simp only [List.filter_cons, Option.isSome_some, ↓reduceIte, List.length_cons,
            Nat.succ_sub_succ_eq_sub]; exact hdcnt
        · simpa [walkDecode, hun] using congrArg (Function.update · v none) (hdec pad)

/-- Counting `List (Option Bool)` of exact length `R` with exactly `a` `some _` entries. -/
private theorem card_pathCodes_eq (R a : ℕ) :
    ∃ P : Finset (List (Option Bool)),
      #P ≤ R.choose a * 2 ^ a ∧
      ∀ l : List (Option Bool), l.length = R → (l.filter Option.isSome).length = a → l ∈ P := by
  classical
  let mkList (S : Finset (Fin R)) (bits : Fin R → Bool) : List (Option Bool) :=
    List.ofFn fun i : Fin R => if i ∈ S then some (bits i) else none
  let P : Finset (List (Option Bool)) :=
    ((univ : Finset (Fin R)).powersetCard a).biUnion fun S =>
      (Fintype.piFinset fun i : Fin R =>
        if i ∈ S then (univ : Finset Bool) else ({false} : Finset Bool)).image (mkList S)
  refine ⟨P, ?_, ?_⟩
  · calc
      #P ≤ ∑ S ∈ (univ : Finset (Fin R)).powersetCard a,
            #((Fintype.piFinset fun i : Fin R =>
              if i ∈ S then (univ : Finset Bool) else ({false} : Finset Bool)).image (mkList S)) :=
        card_biUnion_le
      _ ≤ ∑ S ∈ (univ : Finset (Fin R)).powersetCard a, 2 ^ a := by
        refine sum_le_sum fun S hS => card_image_le.trans (le_of_eq ?_)
        rw [Fintype.card_piFinset]
        simp only [apply_ite card, card_univ, Fintype.card_bool, card_singleton]
        rw [prod_ite, prod_const, prod_const_one, mul_one]
        have hflt : ({x : Fin R | x ∈ S} : Finset (Fin R)) = S := by ext i; simp
        rw [hflt, (mem_powersetCard.1 hS).2]
      _ = R.choose a * 2 ^ a := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
  · intro l hlen ha
    let S : Finset (Fin R) := univ.filter fun i : Fin R => (l[i.val]'(by omega)).isSome
    let bits : Fin R → Bool := fun i =>
      if h : i ∈ S then (l[i.val]'(by omega)).getD false else false
    have hScard : #S = a := by
      have h1 : ∀ (xs : List (Option Bool)),
          #(univ.filter fun i : Fin xs.length => (xs[i.val]).isSome) =
            (xs.filter Option.isSome).length := by
        intro xs
        induction xs with
        | nil => simp
        | cons o xs ih =>
          rw [List.filter_cons]
          have hsplit : #(univ.filter fun i : Fin (o :: xs).length =>
                ((o :: xs)[i.val]).isSome) =
              (if o.isSome then 1 else 0) +
                #(univ.filter fun i : Fin xs.length => (xs[i.val]).isSome) := by
            rw [card_filter, card_filter]
            exact Fin.sum_univ_succ (fun i : Fin (xs.length + 1) =>
              if ((o :: xs)[i.val]).isSome then 1 else 0)
          rw [hsplit, ih]
          cases o <;> simp [Nat.add_comm]
      have h2 := h1 l
      subst hlen
      exact h2.trans ha
    refine mem_biUnion.2 ⟨S, mem_powersetCard.2 ⟨subset_univ _, hScard⟩, mem_image.2 ⟨bits, ?_, ?_⟩⟩
    · refine Fintype.mem_piFinset.2 fun i => ?_
      by_cases hi : i ∈ S <;> simp [bits, hi]
    · apply List.ext_getElem (by simp [mkList, hlen])
      intro i hi1 hi2
      simp only [mkList, List.getElem_ofFn, bits]
      have hiR : i < R := by omega
      by_cases hiS : (⟨i, hiR⟩ : Fin R) ∈ S
      · have hsome : (l[i]'(by omega)).isSome = true := (mem_filter.1 hiS).2
        simp only [hiS, ↓reduceIte]
        cases ho : l[i]'(by omega) with
        | none => simp [ho] at hsome
        | some b => rfl
      · have hnone : (l[i]'(by omega)).isSome = false := by
          by_contra h
          have ht : (l[i]'(by omega)).isSome = true := by
            cases h' : (l[i]'(by omega)).isSome <;> tauto
          exact hiS (mem_filter.2 ⟨mem_univ _, ht⟩)
        simp only [hiS, ↓reduceIte]
        cases ho : l[i]'(by omega) with
        | none => rfl
        | some b => simp [ho] at hnone

/-- **Single-stage Multi-Switching Lemma (counting form)**:
if `CommonShallow R t ρ f_prev` holds (`2 ≤ t`, `G ≤ 2 ^ t`, `R ≤ ℓ'`,
`(128 * t + 1) * ℓ' ≤ #ρ.free`), and at every `t`-shallow leaf `ρL` of `f_prev` every `f_next g`
is computed up to negation by a `(t - 1)`-DNF, then at most a `G / 2 ^ R` fraction of
`ρ.extensions ℓ'` fail `CommonShallow R t ρ' f_next`. -/
private theorem forall_shallow_of_commonShallow_zero {ιG : Type*} {t : ℕ}
    {ρ : PartialAssignment (Fin n)} {f : ιG → BitString n → Bool}
    (h : CommonShallow 0 t ρ f) : ∀ g, Shallow t ρ (f g) := by
  obtain ⟨T, hd, hT⟩ := h
  cases T with
  | leaf u => cases u; exact hT
  | node v T₀ T₁ => simp at hd

private theorem commonTree_of_leaf_shallow {ι₁ ι₂ : Type*} {t : ℕ}
    {f₁ : ι₁ → BitString n → Bool} {f₂ : ι₂ → BitString n → Bool}
    (h : ∀ ρL, (∀ g, Shallow t ρL (f₁ g)) → ∀ g, Shallow t ρL (f₂ g)) :
    ∀ {T : DecisionTree (Fin n) Unit} {ρ : PartialAssignment (Fin n)},
      CommonTree t ρ f₁ T → CommonTree t ρ f₂ T
  | .leaf (), _, hT => h _ hT
  | .node _ _ _, _, ⟨hv, h0, h1⟩ =>
    ⟨hv, commonTree_of_leaf_shallow h h0, commonTree_of_leaf_shallow h h1⟩

private theorem two_pow_mul_card_filter_not_commonShallow_extensions_le {ιPrev ιNext : Type*}
    {R t ℓ' : ℕ} (ht : 2 ≤ t) (hG2 : G ≤ 2 ^ t) (hRℓ : R ≤ ℓ')
    {ρ : PartialAssignment (Fin n)} (hℓ : (128 * t + 1) * ℓ' ≤ #ρ.free)
    {f_prev : ιPrev → BitString n → Bool} {f_next_all : ιNext → BitString n → Bool}
    {f_next : Fin G → BitString n → Bool}
    (hprev : CommonShallow R t ρ f_prev)
    (leafDNF : PartialAssignment (Fin n) → Fin G → DNF (Fin n))
    (hleaf_w : ∀ ρL, (∀ g, Shallow t ρL (f_prev g)) →
      ∀ g, ∀ u ∈ leafDNF ρL g, u.length < t ∧ (u.map Prod.fst).Nodup)
    (hleaf_imp : ∀ ρL, (∀ g, Shallow t ρL (f_prev g)) →
      ∀ g (ρ' : PartialAssignment (Fin n)), ρ'.Extends ρL →
        ¬ Shallow t ρ' (f_next g) → ∃ x, t ≤ (leafDNF ρL g).pathLength ρ' x)
    (hbridge : ∀ ρL, (∀ g, Shallow t ρL (f_prev g)) →
      ∀ b (ρ'' : PartialAssignment (Fin n)), ρ''.Extends ρL →
        CommonShallow b t ρ'' f_next → CommonShallow b t ρ'' f_next_all) :
    2 ^ R * #(@Finset.filter _ (fun ρ' => ¬ CommonShallow R t ρ' f_next_all)
        (Classical.decPred _) (ρ.extensions ℓ')) ≤
      G * #(ρ.extensions ℓ') := by
  classical
  have hdec : @Finset.filter _ (fun ρ' => ¬ CommonShallow R t ρ' f_next_all)
      (Classical.decPred _) (ρ.extensions ℓ') =
      {ρ' ∈ ρ.extensions ℓ' | ¬ CommonShallow R t ρ' f_next_all} := by
    ext ρ'; simp
  rw [hdec]
  rcases eq_or_ne G 0 with rfl | hG0
  · obtain ⟨T, hTd, hT⟩ := hprev
    have hleaf : ∀ ρL, (∀ g, Shallow t ρL (f_prev g)) → ∀ g, Shallow t ρL (f_next_all g) :=
      fun ρL hL => forall_shallow_of_commonShallow_zero
        (hbridge ρL hL 0 ρL (PartialAssignment.Extends.refl ρL)
          (commonShallow_of_forall_shallow fun g => g.elim0))
    have hall : CommonShallow R t ρ f_next_all := ⟨T, hTd, commonTree_of_leaf_shallow hleaf hT⟩
    rw [filter_false_of_mem fun ρ' hρ' => not_not.2
      (commonShallow_mono hall (PartialAssignment.mem_extensions.1 hρ').1)]
    simp
  have hG1 : 1 ≤ G := Nat.pos_of_ne_zero hG0
  obtain ⟨T, hTd, hT⟩ := hprev
  let w := t - 1
  have hleaf_w' : ∀ ρL, (∀ g, Shallow t ρL (f_prev g)) →
      ∀ g, ∀ u ∈ leafDNF ρL g, u.length ≤ w ∧ (u.map Prod.fst).Nodup := fun ρL hL g u hu =>
    ⟨Nat.le_sub_one_of_lt (hleaf_w ρL hL g u hu).1, (hleaf_w ρL hL g u hu).2⟩
  -- For each `a ∈ range (R + 1)`, collect finite sets `P_a` (path codes) and `D_a` (multi-DNF
  -- codes).
  choose P hP_card hP_mem using fun a : ℕ => card_pathCodes_eq R a
  have hD_exists : ∀ a : ℕ, a ≤ R → ∃ S : Finset (MultiCode G),
      #S ≤ G * (32 * w) ^ (R - a) ∧
      ∀ c : MultiCode G, multiCodeLen c = R - a →
        (∀ blk ∈ c, blk.2 ≠ [] ∧ ∀ e ∈ blk.2, e.1 < w) →
        (R - a = 0 → c = []) →
        (1 ≤ R - a → c.length ≤ (R - a) / t + 1) → c ∈ S := fun a ha => by
    by_cases hb0 : R - a = 0
    · refine ⟨{[]}, ?_, fun c _ _ h0 _ => mem_singleton.2 (h0 hb0)⟩
      rw [card_singleton, hb0, pow_zero, mul_one]; exact hG1
    · have hb1 : 1 ≤ R - a := Nat.pos_of_ne_zero hb0
      obtain ⟨S, hSc, hSm⟩ := card_multiCode_le G w (R - a) ((R - a) / t + 1) hG1 hb1
      refine ⟨S, hSc.trans ?_, fun c hlen hok _ hcnt => hSm c hlen (hcnt hb1) hok⟩
      have hGpow : G ^ ((R - a) / t + 1) ≤ G * 2 ^ (R - a) := by
        rw [pow_succ', Nat.mul_le_mul_left_iff (by omega : 0 < G)]
        calc
          G ^ ((R - a) / t) ≤ (2 ^ t) ^ ((R - a) / t) := Nat.pow_le_pow_left hG2 _
          _ = 2 ^ (t * ((R - a) / t)) := (pow_mul 2 t _).symm
          _ ≤ 2 ^ (R - a) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le (R - a) t)
      calc
        G ^ ((R - a) / t + 1) * (16 * w) ^ (R - a)
            ≤ (G * 2 ^ (R - a)) * (16 * w) ^ (R - a) := Nat.mul_le_mul_right _ hGpow
        _ = G * (32 * w) ^ (R - a) := by
          rw [mul_assoc, ← mul_pow]; congr 2; ring
  choose Dset hD_card hD_mem using fun a : Fin (R + 1) => hD_exists a.val (Nat.lt_succ_iff.1 a.isLt)
  let AllCodes : Finset (List (Option Bool) × MultiCode G) :=
    Finset.univ.biUnion fun a : Fin (R + 1) => P a.val ×ˢ Dset a
  have hAllCodes_card : #AllCodes ≤ G * (32 * t) ^ R := by
    calc
      #AllCodes ≤ ∑ a : Fin (R + 1), #(P a.val ×ˢ Dset a) := card_biUnion_le
      _ ≤ ∑ a : Fin (R + 1), (R.choose a.val * 2 ^ a.val) * (G * (32 * w) ^ (R - a.val)) := by
        refine sum_le_sum fun a _ => ?_
        rw [card_product]
        exact Nat.mul_le_mul (hP_card a.val) (hD_card a)
      _ = G * ∑ a ∈ range (R + 1), 2 ^ a * (32 * w) ^ (R - a) * R.choose a := by
        rw [Fin.sum_univ_eq_sum_range (fun a => (R.choose a * 2 ^ a) * (G * (32 * w) ^ (R - a))),
          mul_sum]
        refine sum_congr rfl fun a _ => by ring
      _ = G * (2 + 32 * w) ^ R := by
        congr 1; simpa using (add_pow 2 (32 * w) R).symm
      _ ≤ G * (32 * t) ^ R := by
        refine Nat.mul_le_mul_left G (Nat.pow_le_pow_left ?_ R)
        dsimp only [w]; omega
  -- Every bad `ρ' ∈ ρ.extensions ℓ'` is the image under `walkDecode` of some `(θ, (pCode, dCode))`!
  have hbad_sub : {ρ' ∈ ρ.extensions ℓ' | ¬ CommonShallow R t ρ' f_next_all} ⊆
      (ρ.extensions (ℓ' - R) ×ˢ AllCodes).image fun p =>
        walkDecode leafDNF T ρ p.1 p.2.1 p.2.2 := by
    intro ρ' hρ'
    obtain ⟨hρ'ext, hbad⟩ := mem_filter.1 hρ'
    obtain ⟨hext, hfree⟩ := PartialAssignment.mem_extensions.1 hρ'ext
    obtain ⟨θ, pCode, dCode, hθ_ext, hθ_free, hplen, hale, hdlen, hdok, hd0, hdcnt, hdec⟩ :=
      exists_walk_encoding (by omega : 1 ≤
        t) leafDNF hleaf_w' hleaf_imp hbridge T ρ ρ' R hT hTd hext hbad
    set a := (pCode.filter Option.isSome).length
    let pad := List.replicate (R - pCode.length) (none : Option Bool)
    have hpad_len : (pCode ++ pad).length = R := by
      simp [pad]; omega
    have hpad_isSome : ((pCode ++ pad).filter Option.isSome).length = a := by
      have hnil : pad.filter Option.isSome = [] := by
        dsimp only [pad]
        induction (R - pCode.length) with
        | zero => rfl
        | succ k ih => simp [List.replicate_succ, ih]
      simp [List.filter_append, hnil, a]
    refine mem_image.2 ⟨(θ, (pCode ++ pad, dCode)), mem_product.2 ⟨?_, ?_⟩, hdec pad⟩
    · exact PartialAssignment.mem_extensions.2 ⟨hθ_ext.trans hext, hθ_free.trans (by rw [hfree])⟩
    · refine mem_biUnion.2 ⟨⟨a, Nat.lt_succ_of_le hale⟩, mem_univ _, mem_product.2 ⟨?_, ?_⟩⟩
      · exact hP_mem a (pCode ++ pad) hpad_len hpad_isSome
      · exact hD_mem ⟨a, Nat.lt_succ_of_le hale⟩ dCode hdlen hdok hd0 hdcnt
  have hbad_le : #{ρ' ∈ ρ.extensions ℓ' | ¬ CommonShallow R t ρ' f_next_all} ≤
      #(ρ.extensions (ℓ' - R)) * (G * (32 * t) ^ R) := by
    calc
      #{ρ' ∈ ρ.extensions ℓ' | ¬ CommonShallow R t ρ' f_next_all}
          ≤ #((ρ.extensions (ℓ' - R) ×ˢ AllCodes).image fun p =>
              walkDecode leafDNF T ρ p.1 p.2.1 p.2.2) := card_le_card hbad_sub
      _ ≤ #(ρ.extensions (ℓ' - R) ×ˢ AllCodes) := card_image_le
      _ = #(ρ.extensions (ℓ' - R)) * #AllCodes := card_product _ _
      _ ≤ #(ρ.extensions (ℓ' - R)) * (G * (32 * t) ^ R) := Nat.mul_le_mul_left _ hAllCodes_card
  -- Convert `#(ρ.extensions (ℓ' - R)) * (128 * t) ^ R ≤ #(ρ.extensions ℓ')` via
  -- `Nat.pow_mul_choose_sub_le_choose_of_mul_le`.
  have hℓm : ℓ' ≤ #ρ.free := le_trans (Nat.le_mul_of_pos_left ℓ' (by omega)) hℓ
  have h2pow : 2 ^ (#ρ.free - (ℓ' - R)) = 2 ^ (#ρ.free - ℓ') * 2 ^ R :=
    (congrArg (2 ^ ·) (by omega)).trans (pow_add 2 (#ρ.free - ℓ') R)
  have h128 : (128 * t) ^ R = 2 ^ R * 2 ^ R * (32 * t) ^ R := by
    rw [← mul_pow, ← mul_pow]; ring_nf
  calc
    2 ^ R * #{ρ' ∈ ρ.extensions ℓ' | ¬ CommonShallow R t ρ' f_next_all}
        ≤ 2 ^ R * (#(ρ.extensions (ℓ' - R)) * (G * (32 * t) ^ R)) :=
      Nat.mul_le_mul_left _ hbad_le
    _ = G * ((128 * t) ^ R * (#ρ.free).choose (ℓ' - R) * 2 ^ (#ρ.free - ℓ')) := by
      rw [PartialAssignment.card_extensions, h2pow, h128]; ring
    _ ≤ G * ((#ρ.free).choose ℓ' * 2 ^ (#ρ.free - ℓ')) :=
      Nat.mul_le_mul_left G (Nat.mul_le_mul_right _
        (Nat.pow_mul_choose_sub_le_choose_of_mul_le hRℓ hℓ))
    _ = G * #(ρ.extensions ℓ') := by rw [PartialAssignment.card_extensions]

end TreeWalk

/-! ### Multi-stage switching for a family of constant-depth circuits and tight Fourier tail -/

section CircuitFamily

variable {n m₀ : ℕ}

/-- **Multi-stage Multi-Switching Lemma for a family of AC⁰ circuits**:
for `m₀` unbounded fan-in circuits `W : Fin m₀ → Circuit Unbounded.signature n 1`, with total gate
count `G = ∑ c, (W c).size`, `2 ≤ t`, `G ≤ 2 ^ t`, and `R * (128 * t + 1) ^ D ≤ n`, after `j ≤ D`
stages at most a `G_j / 2 ^ R` fraction of restrictions leaving `n / (128 * t + 1) ^ j` bits free
fail `CommonShallow R t` on all gates of depth at most `j` across all `m₀` circuits. -/
theorem two_pow_mul_card_filter_not_commonShallow_le
    (W : Fin m₀ → Circuit Unbounded.signature n 1) {R t D : ℕ}
    (ht : 2 ≤ t) (hG2 : (∑ c : Fin m₀, (W c).size) ≤ 2 ^ t)
    (hn : R * (128 * t + 1) ^ D ≤ n) (j : ℕ) (hj : j ≤ D) :
    let ιG := Σ c : Fin m₀, Fin (W c).size
    let gateDepth (g : ιG) : ℕ := (W g.1).program.depths g.2
    let gateFnAt (k : ℕ) (g : ιG) (x : BitString n) : Bool :=
      if gateDepth g ≤ k then (W g.1).program.eval Unbounded.interpretation x g.2 else false
    2 ^ R * #(@Finset.filter _ (fun ρ => ¬ CommonShallow R t ρ (gateFnAt j))
        (Classical.decPred _) (PartialAssignment.withFree (Fin n) (n / (128 * t + 1) ^ j))) ≤
      #{g : ιG | gateDepth g ≤ j} *
        #(PartialAssignment.withFree (Fin n) (n / (128 * t + 1) ^ j)) := by
  classical
  intro ιG gateDepth gateFnAt
  have hdec : @Finset.filter _ (fun ρ => ¬ CommonShallow R t ρ (gateFnAt j))
      (Classical.decPred _) (PartialAssignment.withFree (Fin n) (n / (128 * t + 1) ^ j)) =
      {ρ ∈ PartialAssignment.withFree (Fin n) (n / (128 * t + 1) ^ j) |
        ¬ CommonShallow R t ρ (gateFnAt j)} := by
    ext ρ; simp
  rw [hdec]; clear hdec
  let G := Fintype.card ιG
  have hG_eq : G = ∑ c : Fin m₀, (W c).size := by simp [G, ιG]
  let eG : Fin G ≃ ιG := (Fintype.equivFin ιG).symm
  induction j with
  | zero =>
    have hall : ∀ ρ : PartialAssignment (Fin n), CommonShallow R t ρ (gateFnAt 0) := fun ρ => by
      refine commonShallow_of_forall_shallow fun g => ?_
      have hpos := (W g.1).program.depths_pos g.2
      have hnot : ¬ gateDepth g ≤ 0 := by dsimp only [gateDepth]; omega
      have hf : gateFnAt 0 g = fun _ => false := by funext x; simp [gateFnAt, hnot]
      rw [hf]
      have h0 : DecisionTree.complexity (fun _ : BitString n => false) ≤ 0 :=
        DecisionTree.complexity_le_depth (t := .leaf false) fun _ => rfl
      exact lt_of_le_of_lt h0 (by omega)
    rw [filter_false_of_mem fun ρ _ => not_not.2 (hall ρ)]
    simp
  | succ j ih =>
    set ℓ := n / (128 * t + 1) ^ j
    set ℓ' := n / (128 * t + 1) ^ (j + 1)
    have hRℓ' : R ≤ ℓ' := Nat.le_div_pow_of_mul_pow_le (by omega) hj hn
    have hℓ : (128 * t + 1) * ℓ' ≤ ℓ := Nat.mul_div_pow_succ_le n _ j
    have hG_step : #{g : ιG | gateDepth g ≤ j} + #{g : ιG | gateDepth g = j + 1} ≤
        #{g : ιG | gateDepth g ≤ j + 1} := by
      rw [← card_union_of_disjoint (disjoint_filter.2 fun g _ h₁ h₂ => by omega)]
      exact card_le_card fun g hg => by
        simp only [mem_filter, mem_univ, true_and, mem_union] at hg ⊢; omega
    -- Restrict single-stage multi-switching strictly to the `G' := #{g | gateDepth g = j + 1}` new
    -- gates of depth `j + 1`!
    set T_new : Finset ιG := univ.filter fun g => gateDepth g = j + 1
    let G' := #T_new
    let eNew : Fin G' ≃ {g : ιG // g ∈ T_new} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe T_new)).symm
    have hG'2 : G' ≤ 2 ^ t := by
      have hle : G' ≤ G := by
        dsimp only [G', G]
        exact (card_le_univ T_new).trans (by simp)
      exact hle.trans (hG_eq.symm ▸ hG2)
    refine PartialAssignment.mul_card_filter_withFree_le
      ((Nat.le_mul_of_pos_left _ (by omega)).trans hℓ) (Nat.div_le_self _ _) (ih (by omega))
      (fun ρ hρ hgood => ?_) hG_step
    have hgood' : CommonShallow R t ρ (gateFnAt j) := by_contra hgood
    have hρfree : #ρ.free = ℓ := PartialAssignment.mem_withFree.1 hρ
    -- At any leaf `ρL` where `gateFnAt j` is `t`-shallow, every gate `g ∈ T_new` with `op ≠ .not`
    -- is represented (up to negation) by a `(t - 1)`-DNF `leafDNF ρL g`!
    have hex_dnf : ∀ (ρL : PartialAssignment (Fin n))
        (_ : ∀ g : ιG, Shallow t ρL (gateFnAt j g)) (g : Fin G'),
        ∃ (D : DNF (Fin n)), (∀ u ∈ D, u.length < t ∧ (u.map Prod.fst).Nodup) ∧
          ∀ (ρ' : PartialAssignment (Fin n)), ρ'.Extends ρL →
            ¬ Shallow t ρ' (gateFnAt (j + 1) (eNew g).1) → ∃ x, t ≤ D.pathLength ρ' x := by
      intro ρL hL g
      let g0 := (eNew g).1
      have hdep : gateDepth g0 = j + 1 := (mem_filter.1 (eNew g).2).2
      have hargs : ∀ a : Fin ((W g0.1).program.lines g0.2).op.arity,
          Shallow t ρL fun x => (W g0.1).program.trace Unbounded.interpretation x
            (((W g0.1).program.lines g0.2).wires a) := fun a => by
        have hlt := (W g0.1).program.wireDepths_lines_lt g0.2 a
        cases hw : ((W g0.1).program.lines g0.2).wires a with
        | input i => exact shallow_proj ht ρL i
        | gate k' =>
          rw [hw, Program.wireDepths_gateWire] at hlt
          have hle : gateDepth ⟨g0.1, k'⟩ ≤ j := by dsimp only [gateDepth] at hdep ⊢; omega
          have hsh := hL ⟨g0.1, k'⟩
          simpa [gateFnAt, hle] using hsh
      have hfn_eq : gateFnAt (j + 1) g0 = fun x => Unbounded.interpretation
          ((W g0.1).program.lines g0.2).op fun a =>
            (W g0.1).program.trace Unbounded.interpretation x
              (((W g0.1).program.lines g0.2).wires a) := by
        funext x
        simp only [gateFnAt, hdep, le_refl, ↓reduceIte]
        exact ((W g0.1).program.lines_eval Unbounded.interpretation x g0.2).symm
      rcases eq_or_ne ((W g0.1).program.lines g0.2).op .not with hop | hop
      · refine ⟨[], by simp, fun ρ' hext hdeep => ?_⟩
        have hsh_not : Shallow t ρL (gateFnAt (j + 1) g0) := by
          rw [hfn_eq]
          have h0 := hargs ⟨0, by simp [hop]⟩
          have heq_not : (fun x => Unbounded.interpretation ((W g0.1).program.lines g0.2).op
                fun a => (W g0.1).program.trace Unbounded.interpretation x
                  (((W g0.1).program.lines g0.2).wires a)) =
              fun x => !((W g0.1).program.trace Unbounded.interpretation x
                (((W g0.1).program.lines g0.2).wires ⟨0, by simp [hop]⟩)) := by
            funext x; exact Unbounded.interpretation_of_op_eq_not hop _
          rw [heq_not]
          exact h0.not
        exact absurd (hsh_not.mono hext) hdeep
      · obtain ⟨D, b, hD, heval⟩ := exists_dnf_of_shallow hop hargs
        refine ⟨D, hD, fun ρ' hext hdeep => ?_⟩
        rw [hfn_eq] at hdeep
        have hDNF : (fun x => DNF.eval (ρ'.fill x) D) =
            (· != b) ∘ fun x => Unbounded.interpretation ((W g0.1).program.lines g0.2).op
              fun a => (W g0.1).program.trace Unbounded.interpretation (ρ'.fill x)
                (((W g0.1).program.lines g0.2).wires a) := by
          funext x
          simpa only [Function.comp_apply, PartialAssignment.fill_fill_of_extends hext] using
            heval (ρ'.fill x)
        have hge : t ≤ DecisionTree.complexity (fun x => DNF.eval (ρ'.fill x) D) := by
          rw [hDNF, complexity_comp_of_injective (by cases b <;> decide)]
          exact not_lt.1 hdeep
        by_contra hlt_all
        push Not at hlt_all
        exact absurd (DNF.complexity_lt_of_forall_pathLength_lt hlt_all) (not_lt.2 hge)
    let leafDNF : PartialAssignment (Fin n) → Fin G' → DNF (Fin n) := fun ρL g =>
      if hL : ∀ g₀ : ιG, Shallow t ρL (gateFnAt j g₀) then
        Classical.choose (hex_dnf ρL hL g)
      else []
    have hleaf_w : ∀ ρL, (∀ g₀ : ιG, Shallow t ρL (gateFnAt j g₀)) →
        ∀ g : Fin G', ∀ u ∈ leafDNF ρL g, u.length < t ∧ (u.map Prod.fst).Nodup := by
      intro ρL hL g u hu
      simp only [leafDNF, dite_eq_left hL] at hu
      exact (Classical.choose_spec (hex_dnf ρL hL g)).1 u hu
    have hleaf_imp : ∀ ρL, (∀ g₀ : ιG, Shallow t ρL (gateFnAt j g₀)) →
        ∀ g : Fin G', ∀ ρ' : PartialAssignment (Fin n), ρ'.Extends ρL →
          ¬ Shallow t ρ' (gateFnAt (j + 1) (eNew g).1) →
          ∃ x, t ≤ (leafDNF ρL g).pathLength ρ' x := by
      intro ρL hL g ρ' hext hdeep
      simp only [leafDNF, dite_eq_left hL]
      exact (Classical.choose_spec (hex_dnf ρL hL g)).2 ρ' hext hdeep
    -- Bridge: at any leaf `ρL` where `gateFnAt j` is `t`-shallow, for ANY `ρ''` extending `ρL`,
    -- `¬ CommonShallow b t ρ'' (gateFnAt (j + 1))` implies `¬ CommonShallow b t ρ'' (fun g : Fin G'
    -- => gateFnAt (j + 1) (eNew g).1)`!
    have hbridge : ∀ (ρL : PartialAssignment (Fin n)), (∀ g₀ : ιG, Shallow t ρL (gateFnAt j g₀)) →
        ∀ (b : ℕ) (ρ'' : PartialAssignment (Fin n)), ρ''.Extends ρL →
          CommonShallow b t ρ'' (fun g : Fin G' => gateFnAt (j + 1) (eNew g).1) →
          CommonShallow b t ρ'' (gateFnAt (j + 1)) := by
      intro ρL hL b ρ'' hext ⟨T', hT'd, hT'⟩
      refine ⟨T', hT'd, ?_⟩
      clear hT'd
      induction T' generalizing ρ'' with
      | leaf u =>
        cases u
        intro g₀
        by_cases hgt : gateDepth g₀ ≤ j
        · have heq : gateFnAt (j + 1) g₀ = gateFnAt j g₀ := by
            funext x; simp [gateFnAt, hgt, Nat.le_succ_of_le hgt]
          rw [heq]; exact (hL g₀).mono hext
        · by_cases heq1 : gateDepth g₀ = j + 1
          · have hmem : g₀ ∈ T_new := mem_filter.2 ⟨mem_univ _, heq1⟩
            simpa using hT' (eNew.symm ⟨g₀, hmem⟩)
          · have hnot : ¬ gateDepth g₀ ≤ j + 1 := by omega
            have hf : gateFnAt (j + 1) g₀ = fun _ => false := by funext x; simp [gateFnAt, hnot]
            rw [hf]
            have h0 : DecisionTree.complexity (fun _ : BitString n => false) ≤ 0 :=
              DecisionTree.complexity_le_depth (t := .leaf false) fun _ => rfl
            exact lt_of_le_of_lt h0 (by omega)
      | node v T₀ T₁ ih₀ ih₁ =>
        obtain ⟨hv, h0, h1⟩ := hT'
        have hext_u : ∀ c : Bool,
            PartialAssignment.Extends (Function.update ρ'' v (some c)) ρL := fun c =>
          PartialAssignment.Extends.trans (fun i d hi => by
            have hine : i ≠ v := fun heq => by rw [heq, hv] at hi; simp at hi
            simp [hine, hi]) hext
        exact ⟨hv, ih₀ _ (hext_u false) h0, ih₁ _ (hext_u true) h1⟩
    have hstep := two_pow_mul_card_filter_not_commonShallow_extensions_le (G := G')
      ht hG'2 hRℓ' (hρfree.symm ▸ hℓ) hgood' leafDNF hleaf_w hleaf_imp hbridge
    have hdec2 : @Finset.filter _ (fun ρ' => ¬ CommonShallow R t ρ' (gateFnAt (j + 1)))
        (Classical.decPred _) (ρ.extensions ℓ') =
        {ρ' ∈ ρ.extensions ℓ' | ¬ CommonShallow R t ρ' (gateFnAt (j + 1))} := by
      ext ρ'; simp
    rwa [hdec2] at hstep

/-- **Tight Fourier tail for any Boolean combination of a family of AC⁰ circuits**:
let `W : Fin m₀ → Circuit Unbounded.signature n 1` have `(W c).depth ≤ D` for all `c`, total gate
count `G = ∑ c, (W c).size`, `2 ≤ t` with `G ≤ 2 ^ t`, `1 ≤ R`, and let
`comb : (Fin m₀ → Bool) → Bool` be ANY combining function (e.g. `MAJ_{m₀}`). Then for every `k`
satisfying `2 * max 8 (2 * (R + m₀ * t + 1)) * (128 * t + 1) ^ D ≤ k + 1`, the Fourier weight of
`signVal ∘ comb ∘ W` above degree `k` is at most `2 * G / 2 ^ R`. -/
theorem sum_fourierCoeff_sq_comp_le_of_circuitFamily
    (W : Fin m₀ → Circuit Unbounded.signature n 1) (comb : (Fin m₀ → Bool) → Bool)
    {R t D k : ℕ} (hR : 1 ≤ R) (ht : 2 ≤ t)
    (hG2 : (∑ c : Fin m₀, (W c).size) ≤ 2 ^ t) (hD : ∀ c, (W c).depth ≤ D)
    (hk : 2 * max 8 (2 * (R + m₀ * t + 1)) * (128 * t + 1) ^ D ≤ k + 1) :
    ∑ U with k < #U,
        fourierCoeff (fun x => signVal (comb fun c => (W c).eval Unbounded.interpretation x 0))
          U ^ 2 ≤
      2 * (∑ c : Fin m₀, (W c).size : ℝ) / 2 ^ R := by
  classical
  set f : BooleanFunction n := fun x => comb fun c => (W c).eval Unbounded.interpretation x 0
  set q := (128 * t + 1) ^ D
  set s := R + m₀ * t + 1
  set M := max 8 (2 * s)
  have hq : 0 < q := by positivity
  have hM : 8 ≤ M := le_max_left _ _
  -- Small-`n` case: if `n < s * q`, then `n ≤ k` so the sum is empty!
  rcases Nat.lt_or_ge n (s * q) with hnsq | hnsq
  · have hnk : n ≤ k := by
      have hsM : 2 * s ≤ M := le_max_right _ _
      have h1 : 4 * s * q ≤ k + 1 := by
        calc
          4 * s * q = 2 * (2 * s) * q := by ring
          _ ≤ 2 * M * q := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 2 hsM)
          _ ≤ k + 1 := hk
      have hsq_le : s * q ≤ 4 * s * q := by nlinarith
      omega
    rw [sum_eq_zero fun U hU => absurd ((mem_filter.1 hU).2.trans_le
      ((card_le_univ U).trans (by simpa using hnk))) (lt_irrefl k)]
    positivity
  have hn0 : 0 < n := lt_of_lt_of_le (Nat.mul_pos (by omega) hq) hnsq
  set ℓ := n / q
  have hsℓ : s ≤ ℓ := (Nat.le_div_iff_mul_le hq).2 hnsq
  have hR_le : R * q ≤ n := (Nat.mul_le_mul_right q (by omega : R ≤ s)).trans hnsq
  have hℓn : ℓ ≤ n := Nat.div_le_self _ _
  have h1ℓ : 1 ≤ ℓ := by omega
  have hk_mul : M * n ≤ (k + 1) * ℓ := by
    calc
      M * n ≤ M * (q * (ℓ + 1)) := Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ n hq).le
      _ ≤ M * (q * (2 * ℓ)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = 2 * M * q * ℓ := by ring
      _ ≤ (k + 1) * ℓ := Nat.mul_le_mul_right _ hk
  -- Apply multi-stage switching to get at most a `G / 2 ^ R` fraction of bad `ℓ`-restrictions.
  let ιG := Σ c : Fin m₀, Fin (W c).size
  let gateDepth (g : ιG) : ℕ := (W g.1).program.depths g.2
  let gateFnAt (d : ℕ) (g : ιG) (x : BitString n) : Bool :=
    if gateDepth g ≤ d then (W g.1).program.eval Unbounded.interpretation x g.2 else false
  set bad := (PartialAssignment.withFree (Fin n) ℓ).filter fun ρ => ¬ Shallow s ρ f
  have hbad_sub : bad ⊆ (PartialAssignment.withFree (Fin n) ℓ).filter fun ρ =>
      ¬ CommonShallow R t ρ (gateFnAt D) := by
    intro ρ hρ
    obtain ⟨hρW, hdeep⟩ := mem_filter.1 hρ
    refine mem_filter.2 ⟨hρW, fun hcs => hdeep ?_⟩
    -- Extract a `CommonShallow R t` tree for the `m₀` output functions of `W`!
    obtain ⟨T, hTd, hT⟩ := hcs
    have hcs_out : CommonShallow R t ρ fun c x => (W c).eval Unbounded.interpretation x 0 := by
      refine ⟨T, hTd, ?_⟩
      clear hTd hρW hdeep hρ
      induction T generalizing ρ with
      | leaf u =>
        cases u
        intro c
        exact shallow_output ht fun k hk => by
          have hle : gateDepth ⟨c, k⟩ ≤ D := hk.trans (hD c)
          simpa [gateFnAt, hle] using hT ⟨c, k⟩
      | node v T₀ T₁ ih₀ ih₁ =>
        obtain ⟨hv, h0, h1⟩ := hT
        exact ⟨hv, ih₀ h0, ih₁ h1⟩
    exact shallow_comp_of_commonShallow hcs_out comb
  have hbad_card : 2 ^ R * bad.card ≤
      (∑ c : Fin m₀, (W c).size) * (PartialAssignment.withFree (Fin n) ℓ).card := by
    have hsw := two_pow_mul_card_filter_not_commonShallow_le W ht hG2 hR_le D le_rfl
    dsimp only at hsw
    have hdec : @Finset.filter _ (fun ρ => ¬ CommonShallow R t ρ (gateFnAt D))
        (Classical.decPred _) (PartialAssignment.withFree (Fin n) (n / (128 * t + 1) ^ D)) =
        {ρ ∈ PartialAssignment.withFree (Fin n) (n / (128 * t + 1) ^ D) |
          ¬ CommonShallow R t ρ (gateFnAt D)} := by
      ext ρ; simp
    rw [hdec] at hsw
    have hG_le : #{g : ιG | gateDepth g ≤ D} ≤ ∑ c : Fin m₀, (W c).size := by
      calc
        #{g : ιG | gateDepth g ≤ D} ≤ Fintype.card ιG := card_le_univ _
        _ = ∑ c : Fin m₀, (W c).size := by simp [ιG]
    exact (Nat.mul_le_mul_left _ (card_le_card hbad_sub)).trans
      (hsw.trans (Nat.mul_le_mul_right _ hG_le))
  -- Standard LMN hypergeometric transfer (identical to `LMN.lean` L124–198).
  set P := (univ : Finset (Fin n)).powersetCard ℓ
  set N := n.choose ℓ
  set a : Finset (Fin n) → ℝ := fun U => fourierCoeff (fun x => signVal (f x)) U ^ 2
  have ha : ∀ U, 0 ≤ a U := fun U => by simp only [a]; positivity
  have hN : 0 < N := Nat.choose_pos hℓn
  have hstep_J : ∀ J : Finset (Fin n),
      ∑ U with s ≤ #(U ∩ J), a U ≤
        ((univ.filter fun z : BitString n =>
          ¬ Shallow s (PartialAssignment.outside J z) f).card : ℝ) / 2 ^ n := fun J => by
    rw [← expect_sum_fourierCoeff_piecewise_sq (fun x => signVal (f x)) J s]
    calc
      𝔼 z, ∑ S with s ≤ #S, fourierCoeff (fun x => signVal (f (J.piecewise x z))) S ^ 2
          ≤ 𝔼 z : BitString n,
            (if Shallow s (PartialAssignment.outside J z) f then 0 else 1 : ℝ) := by
        refine expect_le_expect fun z _ => ?_
        split_ifs with h
        · obtain ⟨tr, htr, htrd⟩ := h.exists_tree
          have hfun : (fun x => signVal (f (J.piecewise x z))) = fun x => signVal (tr.eval x) :=
            funext fun x => by rw [htr, PartialAssignment.fill_outside]
          refine (sum_eq_zero fun S hS => ?_).le
          simp [hfun, DecisionTree.fourierCoeff_eq_zero_of_depth_lt signVal tr
            (htrd.trans_le (mem_filter.1 hS).2)]
        · rw [← sum_fourierCoeff_sq_signVal fun x => f (J.piecewise x z)]
          exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
      _ = _ := by
        rw [expect_eq_sum_div_card, sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul,
          mul_one]
        simp
  have hupper : ∑ J ∈ P, ∑ U with s ≤ #(U ∩ J), a U ≤ (2 ^ ℓ * bad.card : ℝ) / 2 ^ n := by
    calc
      ∑ J ∈ P, ∑ U with s ≤ #(U ∩ J), a U
          ≤ ∑ J ∈ P, ((univ.filter fun z : BitString n =>
              ¬ Shallow s (PartialAssignment.outside J z) f).card : ℝ) / 2 ^ n :=
        sum_le_sum fun J _ => hstep_J J
      _ = (2 ^ ℓ * bad.card : ℝ) / 2 ^ n := by
        rw [← sum_div]; congr 1
        exact_mod_cast PartialAssignment.sum_card_filter_outside (fun ρ => ¬ Shallow s ρ f) ℓ
  have hlower : (N : ℝ) / 2 * ∑ U with k + 1 ≤ #U, a U ≤ ∑ J ∈ P, ∑ U with s ≤ #(U ∩ J), a U := by
    have hswap : ∑ J ∈ P, ∑ U with s ≤ #(U ∩ J), a U =
        ∑ U, a U * (P.filter fun J => s ≤ #(U ∩ J)).card := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun U _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rw [hswap, mul_sum, sum_filter]
    refine sum_le_sum fun U _ => ?_
    split_ifs with hU
    · have hcount : 2 * (P.filter fun J => #(U ∩ J) < s).card ≤ N := by
        simpa [P, N] using two_mul_card_filter_card_inter_lt_le (s := univ) (U := U) (ℓ := ℓ)
          (m := s) (subset_univ U) (by simpa using hn0)
          (by simpa using ((Nat.mul_le_mul_right n (le_max_left 8 (2 * s))).trans hk_mul).trans
                (Nat.mul_le_mul_right ℓ hU))
          (by simpa using ((Nat.mul_le_mul_right n (le_max_right 8 (2 * s))).trans hk_mul).trans
                (Nat.mul_le_mul_right ℓ hU))
      have hsplit := card_filter_add_card_filter_not (s := P) (fun J => s ≤ #(U ∩ J))
      rw [filter_congr fun _ _ => not_le, show P.card = N by simp [P, N]] at hsplit
      have h2 : (N : ℝ) ≤ 2 * (P.filter fun J => s ≤ #(U ∩ J)).card := by
        exact_mod_cast (by omega : N ≤ 2 * (P.filter fun J => s ≤ #(U ∩ J)).card)
      nlinarith [ha U]
    · exact mul_nonneg (ha U) (Nat.cast_nonneg _)
  have hW := hlower.trans hupper
  have hbadR : (2 ^ R : ℝ) * bad.card ≤ (∑ c : Fin m₀, (W c).size : ℝ) * (N * 2 ^ (n - ℓ)) := by
    rw [PartialAssignment.card_withFree, Fintype.card_fin] at hbad_card
    exact_mod_cast hbad_card
  have h2n : (2 : ℝ) ^ ℓ * 2 ^ (n - ℓ) = 2 ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' hℓn]
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hpow : (0 : ℝ) < 2 ^ R := by positivity
  have hpown : (0 : ℝ) < 2 ^ n := by positivity
  have hpowℓ : (0 : ℝ) < 2 ^ ℓ := by positivity
  have hflt_eq : (∑ U with k < #U, a U) = ∑ U with k + 1 ≤ #U, a U := by
    refine sum_congr (by ext U; simp) fun _ _ => rfl
  rw [hflt_eq, le_div_iff₀ hpow]
  have key : (N : ℝ) / 2 * (∑ U with k + 1 ≤ #U, a U) * 2 ^ R ≤
      (∑ c : Fin m₀, (W c).size : ℝ) * N := by
    rw [le_div_iff₀ hpown] at hW
    have h4 : (N : ℝ) / 2 * (∑ U with k + 1 ≤ #U, a U) * 2 ^ R * 2 ^ n ≤
        (∑ c : Fin m₀, (W c).size : ℝ) * N * 2 ^ n := by
      calc
        (N : ℝ) / 2 * (∑ U with k + 1 ≤ #U, a U) * 2 ^ R * 2 ^ n
            = (N / 2 * (∑ U with k + 1 ≤ #U, a U) * 2 ^ n) * 2 ^ R := by ring
        _ ≤ 2 ^ ℓ * bad.card * 2 ^ R := by gcongr
        _ ≤ 2 ^ ℓ * ((∑ c : Fin m₀, (W c).size : ℝ) * (N * 2 ^ (n - ℓ))) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) hpowℓ.le
        _ = (∑ c : Fin m₀, (W c).size : ℝ) * N * 2 ^ n := by rw [← h2n]; ring
    exact le_of_mul_le_mul_right h4 hpown
  nlinarith

end CircuitFamily

end Cslib.Circuits.Boolean
