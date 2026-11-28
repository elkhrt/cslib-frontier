module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Degree
public import CslibFrontier.Computability.QueryComplexity.OneSided
public import CslibFrontier.Logics.Propositional.DNF

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unambiguous DNF Formulas and Certificate Complexity

A DNF formula `φ : DNF (Fin n)` is *unambiguous* if on every input `x : BitString n`, at most
one term in `φ` evaluates to `true`. The *unambiguous `1`-certificate complexity* `UC₁(f)` of a
Boolean function `f : BooleanFunction n` is the minimum term-width of an unambiguous DNF computing
`f`.

## Main definitions

* `Cslib.QueryComplexity.IsUnambiguousDNF`: predicate asserting that at most one term of a DNF
  evaluates to `true` on every Boolean input.
* `Cslib.QueryComplexity.dnfWidth`: the maximum number of literals in any term of a DNF.
* `Cslib.QueryComplexity.unambiguousOneCertComplexity`: the minimum term-width of an unambiguous
  DNF computing a Boolean function `f`.

## Main results

* `Cslib.QueryComplexity.degree_le_unambiguousOneCertComplexity`: the exact real polynomial degree
  of any Boolean function satisfies `deg(f) ≤ UC₁(f)`.
* `Cslib.QueryComplexity.card_satisfiable_terms_le_two_pow_width`: an unambiguous DNF of term-width
  at most `w` contains at most `2^w` satisfiable terms.
* `Cslib.QueryComplexity.certificateComplexityFor_false_le_unambiguousOneCertComplexity_sq`: the
  `0`-certificate complexity of any Boolean function satisfies `C₀(f) ≤ UC₁(f)²`.
-/

public section

namespace Cslib.QueryComplexity

open Finset Cslib Cslib.BitString Cslib.Logic.PL

variable {n : ℕ}

/-- A DNF formula `φ : DNF (Fin n)` is *unambiguous* if on every input `x : BitString n`, at most
one term in the list `φ` evaluates to `true` (indexed by position, so duplicate satisfiable terms
are also disallowed). -/
@[expose] def IsUnambiguousDNF (φ : DNF (Fin n)) : Prop :=
  ∀ x : BitString n, ∀ i j : Fin φ.length,
    (φ[i]).eval x = true → (φ[j]).eval x = true → i = j

/-- The term-width of a DNF formula: the maximum number of literals in any of its terms. -/
@[expose] def dnfWidth (φ : DNF (Fin n)) : ℕ :=
  (φ.map List.length).foldr max 0

/-- Every term of a DNF has length at most its `dnfWidth`. -/
theorem length_le_dnfWidth {φ : DNF (Fin n)} {t : Term (Fin n)} (ht : t ∈ φ) :
    t.length ≤ dnfWidth φ := by
  induction φ with
  | nil => cases ht
  | cons a l ih =>
    simp only [dnfWidth, List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp ht with rfl | htl
    · exact le_max_left _ _
    · exact (ih htl).trans (le_max_right _ _)

/-- A DNF has term-width at most `w` if and only if every term has at most `w` literals. -/
theorem dnfWidth_le_iff {φ : DNF (Fin n)} {w : ℕ} :
    dnfWidth φ ≤ w ↔ ∀ t ∈ φ, t.length ≤ w := by
  induction φ with
  | nil => simp [dnfWidth]
  | cons a l ih =>
    simp only [dnfWidth, List.map_cons, List.foldr_cons, max_le_iff, List.mem_cons,
      forall_eq_or_imp]
    exact and_congr_right fun _ => ih

/-- Every Boolean function is computed by an unambiguous DNF of term-width at most `n` (using full
minterms for its `1`-inputs). -/
theorem exists_unambiguousDNF (f : BooleanFunction n) :
    ∃ φ : DNF (Fin n), IsUnambiguousDNF φ ∧ (∀ x, φ.eval x = f x) ∧ dnfWidth φ ≤ n := by
  classical
  let termOf (a : BitString n) : Term (Fin n) :=
    (List.finRange n).map fun i => (i, a i)
  have hterm_eval (a x : BitString n) : (termOf a).eval x = true ↔ x = a := by
    rw [Term.eval_eq_true_iff]
    constructor
    · intro h
      funext i
      exact h (i, a i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    · rintro rfl l hl
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
      rfl
  let ones : List (BitString n) := (Finset.univ.filter fun a : BitString n => f a = true).toList
  have hnodup : ones.Nodup := Finset.nodup_toList _
  let φ : DNF (Fin n) := ones.map termOf
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro x i j hi hj
    have hlen : φ.length = ones.length := List.length_map _
    have hi' : (termOf ones[i.val]).eval x = true := by simpa [φ] using hi
    have hj' : (termOf ones[j.val]).eval x = true := by simpa [φ] using hj
    have heq : ones[i.val] = ones[j.val] :=
      ((hterm_eval _ x).mp hi').symm.trans ((hterm_eval _ x).mp hj')
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq)
  · intro x
    apply Bool.eq_iff_iff.mpr
    rw [DNF.eval_eq_true_iff]
    constructor
    · rintro ⟨t, ht, htx⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
      have hxa : x = a := (hterm_eval a x).mp htx
      subst hxa
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).2
    · intro hfx
      refine ⟨termOf x, List.mem_map.mpr ⟨x, ?_, rfl⟩, (hterm_eval x x).mpr rfl⟩
      exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfx⟩)
  · rw [dnfWidth_le_iff]
    intro t ht
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
    simp [termOf]

/-- The unambiguous `1`-certificate complexity `UC₁(f)` of a Boolean function `f`: the minimum
term-width of an unambiguous DNF computing `f`. -/
noncomputable def unambiguousOneCertComplexity (f : BooleanFunction n) : ℕ :=
  sInf {w : ℕ | ∃ φ : DNF (Fin n), IsUnambiguousDNF φ ∧ (∀ x, φ.eval x = f x) ∧ dnfWidth φ ≤ w}

/-- Exhibiting an unambiguous DNF of width at most `w` computing `f` yields `UC₁(f) ≤ w`. -/
theorem unambiguousOneCertComplexity_le {f : BooleanFunction n} {φ : DNF (Fin n)}
    (hunamb : IsUnambiguousDNF φ) (heval : ∀ x, φ.eval x = f x) {w : ℕ} (hw : dnfWidth φ ≤ w) :
    unambiguousOneCertComplexity f ≤ w :=
  Nat.sInf_le ⟨φ, hunamb, heval, hw⟩

/-- Some unambiguous DNF computing `f` achieves term-width at most `UC₁(f)`. -/
theorem exists_unambiguousDNF_width_le (f : BooleanFunction n) :
    ∃ φ : DNF (Fin n), IsUnambiguousDNF φ ∧ (∀ x, φ.eval x = f x) ∧
      dnfWidth φ ≤ unambiguousOneCertComplexity f :=
  Nat.sInf_mem (s := {w | ∃ φ : DNF (Fin n), IsUnambiguousDNF φ ∧ (∀ x, φ.eval x = f x) ∧
    dnfWidth φ ≤ w}) ⟨n, exists_unambiguousDNF f⟩

/-- The unambiguous `1`-certificate complexity of any `n`-variable Boolean function is at most
`n`. -/
theorem unambiguousOneCertComplexity_le_n (f : BooleanFunction n) :
    unambiguousOneCertComplexity f ≤ n :=
  Nat.sInf_le (exists_unambiguousDNF f)

/-- Every Boolean function `f` has exact real polynomial degree at most its unambiguous
`1`-certificate complexity: `deg(f) ≤ UC₁(f)`. -/
theorem degree_le_unambiguousOneCertComplexity (f : BooleanFunction n) :
    degree f ≤ unambiguousOneCertComplexity f := by
  classical
  obtain ⟨φ, hunamb, heval, hw⟩ := exists_unambiguousDNF_width_le f
  rw [degree_le_iff_mem_lowDegree]
  have hterm_mem : ∀ t ∈ φ, (fun x : BitString n => bitVal ℝ (t.eval x)) ∈
      lowDegree ℝ (Fin n) (unambiguousOneCertComplexity f) := by
    intro t ht
    have hlen : t.length ≤ unambiguousOneCertComplexity f := (length_le_dnfWidth ht).trans hw
    have hprod : (fun x : BitString n => bitVal ℝ (t.eval x)) =
        ∏ i : Fin t.length, fun x : BitString n => bitVal ℝ (Literal.eval x t[i]) := by
      funext x
      rw [Finset.prod_apply]
      by_cases htx : t.eval x = true
      · rw [htx, bitVal_true]
        symm
        refine Finset.prod_eq_one fun i _ => ?_
        have hli : Literal.eval x t[i] = true := by
          rw [Literal.eval_eq_true_iff]
          exact (Term.eval_eq_true_iff x t).mp htx _ (List.getElem_mem _)
        rw [hli, bitVal_true]
      · have hfx : t.eval x = false := Bool.eq_false_iff.mpr htx
        rw [hfx, bitVal_false]
        have hne : ¬ ∀ l ∈ t, x l.1 = l.2 := fun h => htx ((Term.eval_eq_true_iff x t).mpr h)
        push Not at hne
        obtain ⟨l, hl, hxl⟩ := hne
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨i, hi⟩ : Fin t.length)) ?_
        have hlf : Literal.eval x t[i] = false := by
          rw [← Bool.not_eq_true, Literal.eval_eq_true_iff]
          exact hxl
        change bitVal ℝ (Literal.eval x t[i]) = 0
        rw [hlf, bitVal_false]
    rw [hprod]
    have hmem_lit : ∀ i : Fin t.length,
        (fun x : BitString n => bitVal ℝ (Literal.eval x t[i])) ∈ lowDegree ℝ (Fin n) 1 := by
      intro i
      rcases t[i] with ⟨v, b⟩
      cases b
      · have hfn : (fun x : BitString n => bitVal ℝ (Literal.eval x (v, false))) =
            1 - fun x : BitString n => bitVal ℝ (x v) := by
          funext x
          cases hx : x v <;> simp [Literal.eval, hx, bitVal]
        rw [hfn]
        exact one_sub_mem_lowDegree (bitVal_mem_lowDegree v)
      · have hfn : (fun x : BitString n => bitVal ℝ (Literal.eval x (v, true))) =
            fun x : BitString n => bitVal ℝ (x v) := by
          funext x
          cases hx : x v <;> simp [Literal.eval, hx, bitVal]
        rw [hfn]
        exact bitVal_mem_lowDegree v
    have hpm := prod_mem_lowDegree (Finset.univ : Finset (Fin t.length)) fun i _ => hmem_lit i
    simp only [Finset.card_univ, Fintype.card_fin, mul_one] at hpm
    exact lowDegree_mono hlen hpm
  have hsum : (fun x : BitString n => bitVal ℝ (f x)) =
      ∑ i : Fin φ.length, fun x : BitString n => bitVal ℝ ((φ[i]).eval x) := by
    funext x
    rw [← heval x, Finset.sum_apply]
    by_cases hx : φ.eval x = true
    · rw [hx, bitVal_true]
      obtain ⟨t, ht, htx⟩ := (DNF.eval_eq_true_iff x φ).mp hx
      obtain ⟨i₀, hi₀, rfl⟩ := List.getElem_of_mem ht
      symm
      rw [Finset.sum_eq_single (⟨i₀, hi₀⟩ : Fin φ.length)]
      · change bitVal ℝ ((φ[i₀]).eval x) = 1
        rw [htx, bitVal_true]
      · intro j _ hji
        have hjf : (φ[j]).eval x = false := by
          rw [← Bool.not_eq_true]
          intro hjt
          exact hji (hunamb x j ⟨i₀, hi₀⟩ hjt htx)
        rw [hjf, bitVal_false]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hxf : φ.eval x = false := Bool.eq_false_iff.mpr hx
      rw [hxf, bitVal_false]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      have hif : (φ[i]).eval x = false := by
        rw [← Bool.not_eq_true]
        intro hit
        exact hx ((DNF.eval_eq_true_iff x φ).mpr ⟨φ[i], List.getElem_mem _, hit⟩)
      rw [hif, bitVal_false]
  rw [hsum]
  exact sum_mem_lowDegree Finset.univ fun i _ => hterm_mem φ[i] (List.getElem_mem _)

/-- Each satisfiable term `t` of length at most `w` accepts at least `2^(n - w)` inputs in
`BitString n`. -/
theorem card_term_sat_ge {w : ℕ} {t : Term (Fin n)} (hlen : t.length ≤ w)
    (hsat : ∃ x : BitString n, t.eval x = true) :
    2 ^ (n - w) ≤ #(Finset.univ.filter fun x : BitString n => t.eval x = true) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hsat
  let vars : Finset (Fin n) := (t.map Prod.fst).toFinset
  have hvars_le : vars.card ≤ w :=
    (List.toFinset_card_le _).trans ((List.length_map _).le.trans hlen)
  let free : Finset (Fin n) := Finset.univ \ vars
  have hfree : n - w ≤ free.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  let embed : (free → Bool) → BitString n := fun g i =>
    if h : i ∈ free then g ⟨i, h⟩ else x₀ i
  have hinj : Function.Injective embed := by
    intro g₁ g₂ h
    funext ⟨i, hi⟩
    have := congrFun h i
    simpa [embed, hi] using this
  have hmem : ∀ g : free → Bool, embed g ∈ Finset.univ.filter fun x : BitString n =>
      t.eval x = true := by
    intro g
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (Term.eval_eq_true_iff _ t).mpr fun l hl => ?_⟩
    have hlv : l.1 ∈ vars := List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
    have hnot : l.1 ∉ free := fun hf => (Finset.mem_sdiff.mp hf).2 hlv
    simp only [embed, hnot, ↓reduceDIte]
    exact (Term.eval_eq_true_iff x₀ t).mp hx₀ l hl
  calc 2 ^ (n - w)
      ≤ 2 ^ free.card := Nat.pow_le_pow_right (by norm_num) hfree
    _ = Fintype.card (free → Bool) := by simp
    _ = (Finset.univ.image embed).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ #(Finset.univ.filter fun x : BitString n => t.eval x = true) :=
        Finset.card_le_card fun x hx => by
          obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hx
          exact hmem g

/-- An unambiguous DNF of term-width at most `w` has at most `2^w` satisfiable terms. -/
theorem card_satisfiable_terms_le_two_pow_width {w : ℕ} {φ : DNF (Fin n)}
    (hunamb : IsUnambiguousDNF φ) (hw : dnfWidth φ ≤ w) :
    #(Finset.univ.filter fun i : Fin φ.length => ∃ x : BitString n, (φ[i]).eval x = true) ≤
      2 ^ w := by
  classical
  let satIdx := Finset.univ.filter fun i : Fin φ.length => ∃ x : BitString n, (φ[i]).eval x = true
  let fiber (i : Fin φ.length) : Finset (BitString n) :=
    Finset.univ.filter fun x : BitString n => (φ[i]).eval x = true
  have hdisj : (satIdx : Set (Fin φ.length)).PairwiseDisjoint fiber := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    exact hij (hunamb x i j (Finset.mem_filter.mp hxi).2 (Finset.mem_filter.mp hxj).2)
  rcases le_or_gt w n with hwn | hwn
  · have hpos : 0 < 2 ^ (n - w) := by positivity
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc satIdx.card * 2 ^ (n - w)
        = ∑ _i ∈ satIdx, 2 ^ (n - w) := by simp
      _ ≤ ∑ i ∈ satIdx, (fiber i).card := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact card_term_sat_ge ((length_le_dnfWidth (List.getElem_mem _)).trans hw)
            (Finset.mem_filter.mp hi).2
      _ = (satIdx.biUnion fiber).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ : Finset (BitString n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 2 ^ n := by simp
      _ = 2 ^ w * 2 ^ (n - w) := by rw [← pow_add, Nat.add_sub_cancel' hwn]
  · calc satIdx.card
        = ∑ _i ∈ satIdx, 1 := by simp
      _ ≤ ∑ i ∈ satIdx, (fiber i).card := by
          refine Finset.sum_le_sum fun i hi => Finset.card_pos.mpr ?_
          obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hi).2
          exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
      _ = (satIdx.biUnion fiber).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ : Finset (BitString n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 2 ^ n := by simp
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hwn.le

/-- Every Boolean function `f` satisfies `C₀(f) ≤ UC₁(f)²`: the `0`-certificate complexity is at
most the square of the unambiguous `1`-certificate complexity. -/
theorem certificateComplexityFor_false_le_unambiguousOneCertComplexity_sq
    (f : BooleanFunction n) :
    certificateComplexityFor f false ≤ unambiguousOneCertComplexity f ^ 2 := by
  classical
  obtain ⟨φ, hunamb, heval, hw⟩ := exists_unambiguousDNF_width_le f
  set u := unambiguousOneCertComplexity f
  rw [certificateComplexityFor, Finset.sup_le_iff]
  intro x hx
  have hfx : f x = false := (Finset.mem_filter.mp hx).2
  have hstep : ∀ d : ℕ, ∀ S : Finset (Fin n),
      (∀ i : Fin φ.length, (∃ y : BitString n, (∀ v ∈ S, y v = x v) ∧ (φ[i]).eval y = true) →
        (((φ[i]).map Prod.fst).toFinset \ S).card ≤ d) →
      ∃ T : Finset (Fin n), S ⊆ T ∧ T.card ≤ S.card + d * u ∧ IsCertificate f x T := by
    intro d
    induction d with
    | zero =>
      intro S hS
      refine ⟨S, subset_rfl, by simp, fun y hy => ?_⟩
      rw [hfx, ← Bool.not_eq_true, ← heval y, DNF.eval_eq_true_iff]
      rintro ⟨t, ht, hty⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      have h0 : (((φ[i]).map Prod.fst).toFinset \ S).card = 0 :=
        Nat.le_zero.mp (hS ⟨i, hi⟩ ⟨y, hy, hty⟩)
      have hsub : ((φ[i]).map Prod.fst).toFinset ⊆ S :=
        Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
      have htx : (φ[i]).eval x = true := by
        rw [Term.eval_eq_true_iff]
        intro l hl
        have hv : l.1 ∈ S := hsub (List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩))
        exact (hy l.1 hv).symm.trans ((Term.eval_eq_true_iff y _).mp hty l hl)
      have hfx1 : f x = true := (heval x).symm.trans
        ((DNF.eval_eq_true_iff x φ).mpr ⟨φ[i], List.getElem_mem _, htx⟩)
      rw [hfx] at hfx1
      cases hfx1
    | succ d ih =>
      intro S hS
      by_cases hcert : IsCertificate f x S
      · exact ⟨S, subset_rfl, Nat.le_add_right _ _, hcert⟩
      · have hex : ∃ y₀ : BitString n, (∀ v ∈ S, y₀ v = x v) ∧ f y₀ ≠ f x := by
          by_contra hno
          push Not at hno
          exact hcert hno
        obtain ⟨y₀, hy₀S, hfy₀⟩ := hex
        have hfy₀t : f y₀ = true := by cases h : f y₀ <;> simp_all
        obtain ⟨t₀, ht₀, ht₀y₀⟩ := (DNF.eval_eq_true_iff y₀ φ).mp ((heval y₀).trans hfy₀t)
        obtain ⟨i₀, hi₀, rfl⟩ := List.getElem_of_mem ht₀
        let V₀ : Finset (Fin n) := ((φ[i₀]).map Prod.fst).toFinset
        let S' : Finset (Fin n) := S ∪ V₀
        have hV₀ : V₀.card ≤ u :=
          (List.toFinset_card_le _).trans ((List.length_map _).le.trans
            ((length_le_dnfWidth (List.getElem_mem _)).trans hw))
        have hS' : ∀ i : Fin φ.length,
            (∃ y : BitString n, (∀ v ∈ S', y v = x v) ∧ (φ[i]).eval y = true) →
            (((φ[i]).map Prod.fst).toFinset \ S').card ≤ d := by
          intro i ⟨y, hyS', hiy⟩
          have hyS : ∀ v ∈ S, y v = x v := fun v hv => hyS' v (Finset.mem_union_left _ hv)
          have hle : (((φ[i]).map Prod.fst).toFinset \ S).card ≤ d + 1 := hS i ⟨y, hyS, hiy⟩
          by_cases heqi : i = ⟨i₀, hi₀⟩
          · subst heqi
            have hsub : ((φ[(⟨i₀, hi₀⟩ : Fin φ.length)]).map Prod.fst).toFinset ⊆ S' :=
              Finset.subset_union_right
            rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.card_empty]
            exact Nat.zero_le d
          · have hconflict : ∃ v ∈ ((φ[i]).map Prod.fst).toFinset, v ∈ V₀ ∧ v ∉ S := by
              by_contra hno
              push Not at hno
              let z : BitString n := fun v => if v ∈ V₀ then y₀ v else y v
              have hz0 : (φ[i₀]).eval z = true := by
                rw [Term.eval_eq_true_iff]
                intro l hl
                have hlv : l.1 ∈ V₀ := List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
                simp only [z, hlv, ↓reduceIte]
                exact (Term.eval_eq_true_iff y₀ _).mp ht₀y₀ l hl
              have hzi : (φ[i]).eval z = true := by
                rw [Term.eval_eq_true_iff]
                intro l hl
                have hlv : l.1 ∈ ((φ[i]).map Prod.fst).toFinset :=
                  List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
                by_cases h0 : l.1 ∈ V₀
                · have hvS : l.1 ∈ S := hno l.1 hlv h0
                  simp only [z, h0, ↓reduceIte]
                  rw [hy₀S l.1 hvS, ← hyS l.1 hvS]
                  exact (Term.eval_eq_true_iff y _).mp hiy l hl
                · simp only [z, h0, ↓reduceIte]
                  exact (Term.eval_eq_true_iff y _).mp hiy l hl
              exact heqi (hunamb z i ⟨i₀, hi₀⟩ hzi hz0)
            obtain ⟨v, hvi, hv0, hvS⟩ := hconflict
            have hssub : ((φ[i]).map Prod.fst).toFinset \ S' ⊂
                ((φ[i]).map Prod.fst).toFinset \ S := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨Finset.sdiff_subset_sdiff subset_rfl Finset.subset_union_left,
                fun h => ?_⟩
              have hmem : v ∈ ((φ[i]).map Prod.fst).toFinset \ S :=
                Finset.mem_sdiff.mpr ⟨hvi, hvS⟩
              rw [← h] at hmem
              exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_union_right _ hv0)
            have hlt := Finset.card_lt_card hssub
            omega
        obtain ⟨T, hST, hTcard, hTcert⟩ := ih S' hS'
        refine ⟨T, Finset.subset_union_left.trans hST, ?_, hTcert⟩
        have hS'card : S'.card ≤ S.card + u := (Finset.card_union_le S V₀).trans (by omega)
        calc T.card ≤ S'.card + d * u := hTcard
          _ ≤ (S.card + u) + d * u := by omega
          _ = S.card + (d + 1) * u := by ring
  obtain ⟨T, _, hTcard, hTcert⟩ := hstep u ∅ fun i _ => by
    simp only [Finset.sdiff_empty]
    exact (List.toFinset_card_le _).trans ((List.length_map _).le.trans
      ((length_le_dnfWidth (List.getElem_mem _)).trans hw))
  calc certificateComplexityAt f x
      ≤ T.card := certificateComplexityAt_le hTcert
    _ ≤ (∅ : Finset (Fin n)).card + u * u := hTcard
    _ = u ^ 2 := by simp [sq]

end Cslib.QueryComplexity
