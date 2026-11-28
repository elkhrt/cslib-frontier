module

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Flip
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Logics.Propositional.CNF.Coding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Width-Reduced Satisfiability Coding Lemma

Extends the bounded-width Satisfiability Coding Lemma to unrestricted CNF formulas by width
reduction. Any CNF formula on `n` variables with at most `2^s` clauses has at most
`2^{n - n / (s + 2) + 1}` isolated satisfying assignments.

The proof cleans tautological clauses and duplicate literals, truncates every clause to width
`k = s + 2`, bounds solutions satisfying the truncated `k`-CNF directly via the bounded-width
Satisfiability Coding Lemma, and bounds the remaining isolated solutions by branching on the first
`k` falsified literals of a clause and applying strong induction on the number of variables.

## Main results

* `CslibFrontier.Logics.Propositional.CNF.card_isolatedInputs_le_of_length_le_two_pow`:
  any CNF formula on `n` variables with at most `2^s` clauses has at most
  `2^{n - n / (s + 2) + 1}` isolated solutions.
-/

public section

namespace CslibFrontier.Logics.Propositional.CNF

open Finset Cslib Cslib.Logic.PL

private def isTaut {n : ℕ} (c : Clause (Fin n)) : Bool :=
  (List.finRange n).any fun v ↦ c.contains (v, true) && c.contains (v, false)

private theorem eval_of_isTaut_eq_true {n : ℕ} {c : Clause (Fin n)} (ht : isTaut c = true)
    (x : BitString n) : c.eval x = true := by
  simp only [isTaut, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    List.contains_iff_mem] at ht
  obtain ⟨v, ht1, hf1⟩ := ht
  rw [Clause.eval_eq_true_iff]
  cases hxv : x v
  · exact ⟨(v, false), hf1, hxv⟩
  · exact ⟨(v, true), ht1, hxv⟩

private def cleanClause {n : ℕ} (c : Clause (Fin n)) : Clause (Fin n) :=
  (List.finRange n).filterMap fun v ↦
    if (v, true) ∈ c then some (v, true)
    else if (v, false) ∈ c then some (v, false)
    else none

private theorem nodup_vars_cleanClause {n : ℕ} (c : Clause (Fin n)) :
    ((cleanClause c).map Prod.fst).Nodup := by
  have hsub : ((cleanClause c).map Prod.fst).Sublist (List.finRange n) := by
    dsimp only [cleanClause]
    have haux : ∀ L : List (Fin n),
        ((L.filterMap fun v ↦
          if (v, true) ∈ c then some (v, true)
          else if (v, false) ∈ c then some (v, false)
          else none).map Prod.fst).Sublist L := by
      intro L
      induction L with
      | nil => exact List.Sublist.slnil
      | cons v tl ih =>
        dsimp only [List.filterMap_cons]
        split_ifs
        · simpa using List.Sublist.cons_cons v ih
        · simpa using List.Sublist.cons_cons v ih
        · exact List.Sublist.cons v ih
    exact haux (List.finRange n)
  exact (List.nodup_finRange n).sublist hsub

private theorem eval_cleanClause {n : ℕ} {c : Clause (Fin n)} (hnt : isTaut c = false)
    (x : BitString n) : (cleanClause c).eval x = c.eval x := by
  have hnotBoth : ∀ v : Fin n, ¬((v, true) ∈ c ∧ (v, false) ∈ c) := by
    intro v ⟨h1, h2⟩
    have ht : isTaut c = true := by
      simp only [isTaut, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
        List.contains_iff_mem]
      exact ⟨v, h1, h2⟩
    exact Bool.noConfusion (ht.symm.trans hnt)
  rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l, hl, hlx⟩
    obtain ⟨v, _, hv⟩ := List.mem_filterMap.mp hl
    by_cases h1 : (v, true) ∈ c
    · simp only [h1, ↓reduceIte, Option.some.injEq] at hv
      subst hv; exact ⟨(v, true), h1, hlx⟩
    · by_cases h2 : (v, false) ∈ c
      · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hv
        subst hv; exact ⟨(v, false), h2, hlx⟩
      · simp [h1, h2] at hv
  · rintro ⟨⟨v, b⟩, hl, hxv⟩
    refine ⟨(v, b), List.mem_filterMap.mpr ⟨v, List.mem_finRange v, ?_⟩, hxv⟩
    cases b
    · have hnotT : (v, true) ∉ c := fun ht ↦ hnotBoth v ⟨ht, hl⟩
      simp [hnotT, hl]
    · simp [hl]

private def cleanCNF {n : ℕ} (φ : CNF (Fin n)) : CNF (Fin n) :=
  (φ.filter fun c ↦ !isTaut c).map cleanClause

private theorem length_cleanCNF_le {n : ℕ} (φ : CNF (Fin n)) :
    (cleanCNF φ).length ≤ φ.length := by
  simp only [cleanCNF, List.length_map]
  exact List.length_filter_le _ _

private theorem nodup_vars_cleanCNF {n : ℕ} {φ : CNF (Fin n)} {c : Clause (Fin n)}
    (hc : c ∈ cleanCNF φ) : (c.map Prod.fst).Nodup := by
  obtain ⟨c₀, _, rfl⟩ := List.mem_map.mp hc
  exact nodup_vars_cleanClause c₀

private theorem eval_cleanCNF {n : ℕ} (φ : CNF (Fin n)) (x : BitString n) :
    (cleanCNF φ).eval x = φ.eval x := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  simp only [cleanCNF, List.mem_map, List.mem_filter, Bool.not_eq_true']
  constructor
  · intro h c hc
    cases ht : isTaut c
    · have h1 := h (cleanClause c) ⟨c, ⟨hc, ht⟩, rfl⟩
      rwa [eval_cleanClause ht] at h1
    · exact eval_of_isTaut_eq_true ht x
  · rintro h _ ⟨c, ⟨hc, hnt⟩, rfl⟩
    rw [eval_cleanClause hnt]
    exact h c hc

private theorem card_isolatedInputs_le_of_width {n k : ℕ} (hk : 1 ≤ k) {φ : CNF (Fin n)}
    (hwidth : ∀ c ∈ φ, c.length ≤ k) :
    (#(BitString.isolatedInputs φ.eval true) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) / (k : ℝ)) := by
  have h := CNF.card_isolatedInputs_mul_two_rpow_le hk hwidth
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast,
    le_div_iff₀ (by positivity)]
  exact h

/-- Any CNF formula `φ` on `n` variables with at most `2^s` clauses has at most
`2^{n - n / (s + 2) + 1}` isolated satisfying assignments. -/
theorem card_isolatedInputs_le_of_length_le_two_pow {n s : ℕ} {φ : CNF (Fin n)}
    (hsz : φ.length ≤ 2 ^ s) :
    (#(BitString.isolatedInputs φ.eval true) : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) / ((s : ℝ) + 2) + 1) := by
  classical
  set k : ℕ := s + 2
  have hk1 : 1 ≤ k := by omega
  have hkPosR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hkCast : (k : ℝ) = (s : ℝ) + 2 := by push_cast [k]; ring
  rw [← hkCast]
  revert φ
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro φ hsz
    let ψ : CNF (Fin n) := cleanCNF φ
    have hψev : ∀ x, ψ.eval x = φ.eval x := eval_cleanCNF φ
    have hψlen : ψ.length ≤ 2 ^ s := (length_cleanCNF_le φ).trans hsz
    have hψnodup : ∀ c ∈ ψ, (c.map Prod.fst).Nodup := fun c hc ↦ nodup_vars_cleanCNF hc
    have hisoEq : BitString.isolatedInputs φ.eval true = BitString.isolatedInputs ψ.eval true := by
      ext x; simp [BitString.mem_isolatedInputs, hψev]
    rw [hisoEq]
    let ψT : CNF (Fin n) := ψ.map (List.take k)
    have hψTwidth : ∀ c ∈ ψT, c.length ≤ k := by
      intro c hc
      obtain ⟨c₀, _, rfl⟩ := List.mem_map.mp hc
      exact List.length_take_le k c₀
    set T := BitString.isolatedInputs ψ.eval true
    let T₀ := T.filter fun x ↦ ψT.eval x = true
    let T₁ := T.filter fun x ↦ ψT.eval x = false
    have hTsplit : (#T : ℝ) = (#T₀ : ℝ) + (#T₁ : ℝ) := by
      have h1 := card_filter_add_card_filter_not (s := T) (fun x ↦ ψT.eval x = true)
      have hEq : T₁ = T.filter fun x ↦ ¬ψT.eval x = true := by ext x; simp [T₁]
      rw [← hEq] at h1
      exact_mod_cast h1.symm
    have hT₀sub : T₀ ⊆ BitString.isolatedInputs ψT.eval true := by
      intro x hx
      obtain ⟨hxT, hxψT⟩ := mem_filter.mp hx
      obtain ⟨_, hiso⟩ := BitString.mem_isolatedInputs.mp hxT
      refine BitString.mem_isolatedInputs.mpr ⟨hxψT, fun i ↦ ?_⟩
      by_contra htrue
      have hTtrue : ψT.eval (Function.update x i (!x i)) = true :=
        Bool.eq_true_of_not_eq_false htrue
      have hψtrue : ψ.eval (Function.update x i (!x i)) = true := by
        rw [CNF.eval_eq_true_iff]
        intro c hc
        have hct : Clause.eval (Function.update x i (!x i)) (c.take k) = true :=
          (CNF.eval_eq_true_iff _ ψT).mp hTtrue (c.take k) (List.mem_map.mpr ⟨c, hc, rfl⟩)
        obtain ⟨l, hl, hlx⟩ := (Clause.eval_eq_true_iff _ _).mp hct
        exact (Clause.eval_eq_true_iff _ c).mpr ⟨l, List.mem_of_mem_take hl, hlx⟩
      exact Bool.noConfusion (hψtrue.symm.trans (hiso i))
    have hT₀bound : (#T₀ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) / (k : ℝ)) :=
      (Nat.cast_le.mpr (card_le_card hT₀sub)).trans
        (card_isolatedInputs_le_of_width hk1 hψTwidth)
    let F (idx : Fin ψ.length) : Finset (BitString n) :=
      T₁.filter fun x ↦ Clause.eval x (ψ[idx.val].take k) = false
    have hT₁cover : T₁ ⊆ (univ : Finset (Fin ψ.length)).biUnion F := by
      intro x hx
      have hψTfalse : ψT.eval x = false := (mem_filter.mp hx).2
      have hex : ∃ c ∈ ψ, Clause.eval x (c.take k) = false := by
        by_contra hall
        push Not at hall
        have htrue : ψT.eval x = true := by
          rw [CNF.eval_eq_true_iff]
          intro ct hct
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hct
          exact Bool.eq_true_of_not_eq_false (hall c hc)
        exact Bool.noConfusion (htrue.symm.trans hψTfalse)
      obtain ⟨c, hc, hcf⟩ := hex
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      exact mem_biUnion.mpr ⟨⟨i, hi⟩, mem_univ _, mem_filter.mpr ⟨hx, hcf⟩⟩
    have hFbound : ∀ idx : Fin ψ.length,
        (#(F idx) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - (s : ℝ) - (n : ℝ) / (k : ℝ)) := by
      intro idx
      rcases (F idx).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
      · rw [hemp, card_empty, Nat.cast_zero]; positivity
      set c := ψ[idx.val]
      set ct : Clause (Fin n) := c.take k
      have hcMem : c ∈ ψ := List.getElem_mem idx.isLt
      have hctFalse : Clause.eval x₀ ct = false := (mem_filter.mp hx₀).2
      have hcTrue : Clause.eval x₀ c = true :=
        (CNF.eval_eq_true_iff x₀ ψ).mp
          (BitString.mem_isolatedInputs.mp (mem_filter.mp (mem_filter.mp hx₀).1).1).1 c hcMem
      have hclenGt : k < c.length := by
        by_contra hle
        push Not at hle
        dsimp only [ct] at hctFalse
        rw [List.take_of_length_le hle] at hctFalse
        exact Bool.noConfusion (hcTrue.symm.trans hctFalse)
      have hctLen : ct.length = k := List.length_take_of_le (by omega)
      have hctNodup : (ct.map Prod.fst).Nodup :=
        (hψnodup c hcMem).sublist ((List.take_sublist k c).map Prod.fst)
      set V : Finset (Fin n) := (ct.map Prod.fst).toFinset
      have hVcard : #V = k := by
        rw [List.toFinset_card_of_nodup hctNodup, List.length_map, hctLen]
      have hkLeN : k ≤ n := by
        rw [← hVcard]
        exact (card_le_univ V).trans_eq (Fintype.card_fin n)
      have hagreeV : ∀ x ∈ F idx, ∀ v ∈ V, x v = x₀ v := by
        intro x hx v hv
        have hxf : Clause.eval x ct = false := (mem_filter.mp hx).2
        obtain ⟨⟨v', b⟩, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
        have hne1 : x v' ≠ b := fun heq ↦
          Bool.false_ne_true (hxf.symm.trans ((Clause.eval_eq_true_iff x ct).mpr ⟨(v', b), hl,
            heq⟩))
        have hne2 : x₀ v' ≠ b := fun heq ↦
          Bool.false_ne_true (hctFalse.symm.trans
            ((Clause.eval_eq_true_iff x₀ ct).mpr ⟨(v', b), hl, heq⟩))
        cases hx1 : x v' <;> cases hx2 : x₀ v' <;> cases b <;> simp_all
      set Vc : Finset (Fin n) := univ \ V
      have hVcCard : #Vc = n - k := by
        rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hVcard]
      let e : Fin (n - k) ≃ Vc := (Fintype.equivFinOfCardEq (by simp [hVcCard])).symm
      let extend (y : BitString (n - k)) : BitString n := fun v ↦
        if hv : v ∈ Vc then y (e.symm ⟨v, hv⟩) else x₀ v
      let restrict (x : BitString n) : BitString (n - k) := fun j ↦ x (e j).1
      have hextendRestrict : ∀ x ∈ F idx, extend (restrict x) = x := by
        intro x hx
        funext v
        dsimp only [extend, restrict]
        split_ifs with hv
        · simp
        · have hvV : v ∈ V := by
            by_contra hnotV
            exact hv (mem_sdiff.mpr ⟨mem_univ _, hnotV⟩)
          exact (hagreeV x hx v hvV).symm
      have hextendUpdate : ∀ (y : BitString (n - k)) (j : Fin (n - k)),
          extend (Function.update y j (!y j)) =
            Function.update (extend y) (e j).1 (!(extend y) (e j).1) := by
        intro y j
        funext v
        dsimp only [extend]
        by_cases hve : v = (e j).1
        · subst hve
          have hvVc : (e j).1 ∈ Vc := (e j).2
          simp [hvVc]
        · rw [Function.update_of_ne hve]
          split_ifs with hv
          · have hne : e.symm ⟨v, hv⟩ ≠ j := fun heq ↦ by
              have := congrArg e heq
              rw [Equiv.apply_symm_apply] at this
              exact hve (congrArg Subtype.val this)
            rw [Function.update_of_ne hne]
          · rfl
      let clauseSatisfiedByV (d : Clause (Fin n)) : Bool :=
        d.any fun l ↦ decide (l.1 ∈ V) && decide (x₀ l.1 = l.2)
      let restrictClause (d : Clause (Fin n)) : Clause (Fin (n - k)) :=
        d.filterMap fun l ↦
          if hv : l.1 ∈ Vc then some (e.symm ⟨l.1, hv⟩, l.2) else none
      let ψ' : CNF (Fin (n - k)) :=
        (ψ.filter fun d ↦ !clauseSatisfiedByV d).map restrictClause
      have hψ'len : ψ'.length ≤ 2 ^ s := by
        simp only [ψ', List.length_map]
        exact (List.length_filter_le _ _).trans hψlen
      have hψ'ev : ∀ y : BitString (n - k), ψ'.eval y = ψ.eval (extend y) := by
        intro y
        rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
        simp only [ψ', List.mem_map, List.mem_filter, Bool.not_eq_true']
        constructor
        · intro h d hd
          cases hsat : clauseSatisfiedByV d
          · have h1 := h (restrictClause d) ⟨d, ⟨hd, hsat⟩, rfl⟩
            obtain ⟨⟨j, b⟩, hl, hjy⟩ := (Clause.eval_eq_true_iff y _).mp h1
            obtain ⟨⟨v, b'⟩, hld, hv⟩ := List.mem_filterMap.mp hl
            by_cases hvVc : v ∈ Vc
            · simp only [hvVc, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hv
              obtain ⟨rfl, rfl⟩ := hv
              refine (Clause.eval_eq_true_iff (extend y) d).mpr ⟨(v, b'), hld, ?_⟩
              simp [extend, hvVc, hjy]
            · simp [hvVc] at hv
          · simp only [clauseSatisfiedByV, List.any_eq_true, Bool.and_eq_true,
              decide_eq_true_eq] at hsat
            obtain ⟨⟨v, b⟩, hld, hvV, hx₀v⟩ := hsat
            have hvNotVc : v ∉ Vc := fun hm ↦ (mem_sdiff.mp hm).2 hvV
            refine (Clause.eval_eq_true_iff (extend y) d).mpr ⟨(v, b), hld, ?_⟩
            simp [extend, hvNotVc, hx₀v]
        · rintro h _ ⟨d, ⟨hd, hnsat⟩, rfl⟩
          obtain ⟨⟨v, b⟩, hld, hvy⟩ := (Clause.eval_eq_true_iff (extend y) d).mp (h d hd)
          by_cases hvVc : v ∈ Vc
          · refine (Clause.eval_eq_true_iff y _).mpr ⟨(e.symm ⟨v, hvVc⟩, b), ?_, ?_⟩
            · exact List.mem_filterMap.mpr ⟨(v, b), hld, by simp [hvVc]⟩
            · simpa [extend, hvVc] using hvy
          · exfalso
            have hvV : v ∈ V := by
              by_contra hnotV
              exact hvVc (mem_sdiff.mpr ⟨mem_univ _, hnotV⟩)
            have hx₀v : x₀ v = b := by simpa [extend, hvVc] using hvy
            have hsat : clauseSatisfiedByV d = true := by
              simp only [clauseSatisfiedByV, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨(v, b), hld, hvV, hx₀v⟩
            exact Bool.noConfusion (hsat.symm.trans hnsat)
      have hcardLe : #(F idx) ≤ #(BitString.isolatedInputs ψ'.eval true) := by
        refine card_le_card_of_injOn restrict ?_ ?_
        · intro x hx
          have hxT : x ∈ T := (mem_filter.mp (mem_filter.mp hx).1).1
          obtain ⟨hxψ, hxiso⟩ := BitString.mem_isolatedInputs.mp hxT
          refine BitString.mem_isolatedInputs.mpr ⟨?_, fun j ↦ ?_⟩
          · rw [hψ'ev, hextendRestrict x hx, hxψ]
          · rw [hψ'ev, hextendUpdate, hextendRestrict x hx]
            exact hxiso (e j).1
        · intro x₁ hx₁ x₂ hx₂ heq
          rw [← hextendRestrict x₁ hx₁, ← hextendRestrict x₂ hx₂, heq]
      have hlt : n - k < n := by omega
      have hih := ih (n - k) hlt hψ'len
      have hexpEq : ((n - k : ℕ) : ℝ) - ((n - k : ℕ) : ℝ) / (k : ℝ) + 1 =
          (n : ℝ) - (s : ℝ) - (n : ℝ) / (k : ℝ) := by
        rw [Nat.cast_sub hkLeN]
        have hkCast' : (k : ℝ) = (s : ℝ) + 2 := by push_cast [k]; ring
        field_simp
        rw [hkCast']
        ring
      rw [hexpEq] at hih
      exact (Nat.cast_le.mpr hcardLe).trans hih
    have hT₁bound : (#T₁ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) / (k : ℝ)) := by
      have h1 : #T₁ ≤ ∑ idx : Fin ψ.length, #(F idx) :=
        (card_le_card hT₁cover).trans card_biUnion_le
      have h1R : (#T₁ : ℝ) ≤ ∑ idx : Fin ψ.length, (#(F idx) : ℝ) := by exact_mod_cast h1
      have hψlenR : (ψ.length : ℝ) ≤ (2 : ℝ) ^ (s : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast hψlen
      calc (#T₁ : ℝ)
          ≤ ∑ _idx : Fin ψ.length, (2 : ℝ) ^ ((n : ℝ) - (s : ℝ) - (n : ℝ) / (k : ℝ)) :=
            h1R.trans (sum_le_sum fun idx _ ↦ hFbound idx)
        _ = (ψ.length : ℝ) * (2 : ℝ) ^ ((n : ℝ) - (s : ℝ) - (n : ℝ) / (k : ℝ)) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ (s : ℝ) * (2 : ℝ) ^ ((n : ℝ) - (s : ℝ) - (n : ℝ) / (k : ℝ)) := by gcongr
        _ = (2 : ℝ) ^ ((s : ℝ) + ((n : ℝ) - (s : ℝ) - (n : ℝ) / (k : ℝ))) :=
            (Real.rpow_add (by norm_num) _ _).symm
        _ = (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) / (k : ℝ)) := by congr 1; ring
    have hadd2 : (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) / (k : ℝ)) +
        (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) / (k : ℝ)) =
        (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) / (k : ℝ) + 1) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
    linarith

end CslibFrontier.Logics.Propositional.CNF
