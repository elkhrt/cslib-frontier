module

public import CslibFrontier.Logics.Polymorphism
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Near-Unanimity Polymorphisms, Boolean Clone Generators, and Greenwell–Lovász Projectivity

This module defines weak near-unanimity (WNU), quasi near-unanimity (QNU), and near-unanimity (NU)
operations on arbitrary domains and establishes core combinatorial and universal-algebraic
properties used in constraint satisfaction theory:

* Every `k`-ary (`k ≥ 3`) Boolean near-unanimity operation generates binary conjunction
  (`boolAndOp`),
  binary disjunction (`boolOrOp`), or ternary majority (`boolMaj3Op`) by variable identification.
* Any `k`-ary Boolean near-unanimity operation admits a single-coordinate flip toggling its output
  (`boolean_nu_step_one_bit`) and a pair of inputs agreeing on one coordinate and complementary
  elsewhere on which its output agrees (`boolean_nu_weight_flip`).
* **Greenwell–Lovász projectivity**: every idempotent polymorphism of the disequality relation on a
  finite domain `Fin n` with `n ≥ 3` is a projection (`greenwell_lovasz_idempotent`), whence no
  near-unanimity operation of arity `k ≥ 3` on `Fin n` (`n ≥ 3`) preserves disequality
  (`no_nu_on_fin_ge_three`).

## Main definitions

* `IsWeakNearUnanimity`, `IsQuasiNearUnanimity`, `IsNearUnanimity`
* `boolAndOp`, `boolOrOp`, `boolMaj3Op`

## Main results

* `IsNearUnanimity.isQuasiNearUnanimity`, `IsQuasiNearUnanimity.isWeakNearUnanimity`
* `boolean_nu_step_one_bit`, `boolean_nu_weight_flip`, `boolean_nu_generates_and_or_maj`
* `greenwell_lovasz_idempotent`, `no_nu_on_fin_ge_three`
-/

public section

namespace CslibFrontier.Logics.Polymorphism

universe u

/-! ### Near-Unanimity Operations -/

/-- A `k`-ary operation `f` is a weak near-unanimity (WNU) operation if all single-exception
evaluations `f(x, ..., x, y, x, ..., x)` coincide. -/
def IsWeakNearUnanimity {A : Type u} {k : ℕ} (f : (Fin k → A) → A) : Prop :=
  ∀ (x y : A) (i j : Fin k),
    f (Function.update (fun _ => x) i y) = f (Function.update (fun _ => x) j y)

/-- A `k`-ary operation `f` is a quasi near-unanimity (QNU) operation if every single-exception
evaluation equals the diagonal value `f(x, ..., x)`. -/
def IsQuasiNearUnanimity {A : Type u} {k : ℕ} (f : (Fin k → A) → A) : Prop :=
  ∀ (x y : A) (i : Fin k), f (Function.update (fun _ => x) i y) = f (fun _ => x)

/-- A `k`-ary operation `f` is a near-unanimity (NU) operation if every single-exception evaluation
equals the majority argument `x`. -/
def IsNearUnanimity {A : Type u} {k : ℕ} (f : (Fin k → A) → A) : Prop :=
  ∀ (x y : A) (i : Fin k), f (Function.update (fun _ => x) i y) = x

/-- Characterization of `IsWeakNearUnanimity`. -/
theorem isWeakNearUnanimity_iff {A : Type u} {k : ℕ} {f : (Fin k → A) → A} :
    IsWeakNearUnanimity f ↔
      ∀ (x y : A) (i j : Fin k),
        f (Function.update (fun _ => x) i y) = f (Function.update (fun _ => x) j y) :=
  Iff.rfl

/-- Characterization of `IsQuasiNearUnanimity`. -/
theorem isQuasiNearUnanimity_iff {A : Type u} {k : ℕ} {f : (Fin k → A) → A} :
    IsQuasiNearUnanimity f ↔
      ∀ (x y : A) (i : Fin k), f (Function.update (fun _ => x) i y) = f (fun _ => x) :=
  Iff.rfl

/-- Characterization of `IsNearUnanimity`. -/
theorem isNearUnanimity_iff {A : Type u} {k : ℕ} {f : (Fin k → A) → A} :
    IsNearUnanimity f ↔
      ∀ (x y : A) (i : Fin k), f (Function.update (fun _ => x) i y) = x :=
  Iff.rfl

/-- Every near-unanimity operation of positive arity is a quasi near-unanimity operation. -/
theorem IsNearUnanimity.isQuasiNearUnanimity {A : Type u} {k : ℕ} (hk : 0 < k)
    {f : (Fin k → A) → A} (hf : IsNearUnanimity f) : IsQuasiNearUnanimity f := by
  intro x y i
  have hdiag : f (fun _ => x) = x := by
    have h0 := hf x x ⟨0, hk⟩
    simpa [Function.update_eq_self] using h0
  rw [hf x y i, hdiag]

/-- Every quasi near-unanimity operation is a weak near-unanimity operation. -/
theorem IsQuasiNearUnanimity.isWeakNearUnanimity {A : Type u} {k : ℕ}
    {f : (Fin k → A) → A} (hf : IsQuasiNearUnanimity f) : IsWeakNearUnanimity f :=
  fun x y i j => (hf x y i).trans (hf x y j).symm

/-! ### Boolean Near-Unanimity Combinatorics and Classification -/

/-- Binary conjunction on `Bool` as a `2`-ary operation. -/
@[expose] def boolAndOp : (Fin 2 → Bool) → Bool := fun t => t 0 && t 1

/-- Binary disjunction on `Bool` as a `2`-ary operation. -/
@[expose] def boolOrOp : (Fin 2 → Bool) → Bool := fun t => t 0 || t 1

/-- Ternary majority on `Bool` as a `3`-ary operation. -/
@[expose] def boolMaj3Op : (Fin 3 → Bool) → Bool := fun t =>
  if t 0 = t 1 then t 0 else t 2

/-- Any `k`-ary (`k ≥ 1`) Boolean near-unanimity operation admits two inputs differing in exactly
one coordinate on which it takes distinct values. -/
theorem boolean_nu_step_one_bit {k : ℕ} (hk : 1 ≤ k) {g : (Fin k → Bool) → Bool}
    (hg : IsNearUnanimity g) :
    ∃ (j₀ : Fin k) (a b : Fin k → Bool),
      (∀ j : Fin k, j ≠ j₀ → a j = b j) ∧ a j₀ ≠ b j₀ ∧ g a ≠ g b := by
  classical
  have hgu := isNearUnanimity_iff.mp hg
  let x : ℕ → Fin k → Bool := fun t j => decide (j.1 < t)
  have hx0 : g (x 0) = false := by
    have h0 : x 0 = Function.update (fun _ : Fin k => false) ⟨0, hk⟩ false := by
      funext j; simp [x, Function.update]
    rw [h0]; exact hgu false false ⟨0, hk⟩
  have hxk : g (x k) = true := by
    have hk' : x k = Function.update (fun _ : Fin k => true) ⟨0, hk⟩ true := by
      funext j; simp [x, j.2, Function.update]
    rw [hk']; exact hgu true true ⟨0, hk⟩
  have hex : ∃ t : ℕ, t < k ∧ g (x t) = false ∧ g (x (t + 1)) = true := by
    have hrec : ∀ n : ℕ, n ≤ k → g (x n) = true →
        ∃ t : ℕ, t < n ∧ g (x t) = false ∧ g (x (t + 1)) = true := by
      intro n
      induction n with
      | zero => intro _ ht; rw [hx0] at ht; exact absurd ht (by decide)
      | succ m ih =>
        intro hm hms
        by_cases hgm : g (x m) = false
        · exact ⟨m, Nat.lt_succ_self m, hgm, hms⟩
        · have hmt : g (x m) = true := by
            cases h : g (x m)
            · exact (hgm h).elim
            · rfl
          obtain ⟨t, ht, htf, htt⟩ := ih (Nat.le_of_succ_le hm) hmt
          exact ⟨t, Nat.lt_succ_of_lt ht, htf, htt⟩
    exact hrec k (le_refl k) hxk
  obtain ⟨t, ht, htf, htt⟩ := hex
  refine ⟨⟨t, ht⟩, x t, x (t + 1), fun j hj => ?_, ?_, ?_⟩
  · have hne : j.1 ≠ t := fun h => hj (Fin.ext h)
    simp only [x, decide_eq_decide]
    omega
  · simp [x]
  · rw [htf, htt]; decide

/-- Any `k`-ary (`k ≥ 3`) Boolean near-unanimity operation agrees on some pair of inputs that
coincide at one coordinate `j₀` and are bitwise complementary at every other coordinate. -/
theorem boolean_nu_weight_flip {k : ℕ} (hk : 3 ≤ k) {g : (Fin k → Bool) → Bool}
    (hg : IsNearUnanimity g) :
    ∃ (j₀ : Fin k) (a : Fin k → Bool),
      g a = g (Function.update (fun j => !(a j)) j₀ (a j₀)) := by
  classical
  by_contra hall
  push Not at hall
  let wt : (Fin k → Bool) → ℕ := fun a => (Finset.univ.filter (fun j => a j = true)).card
  have hwt1 : ∀ a : Fin k → Bool, wt a = 1 → g a = false := by
    intro a ha
    obtain ⟨j₁, hj₁⟩ := Finset.card_eq_one.mp ha
    have ha_eq : a = Function.update (fun _ : Fin k => false) j₁ true := by
      funext j
      by_cases hj : j = j₁
      · subst hj
        have hmem : j ∈ Finset.univ.filter (fun i => a i = true) := by
          rw [hj₁]; exact Finset.mem_singleton_self j
        simp [(Finset.mem_filter.mp hmem).2]
      · have hnot : j ∉ Finset.univ.filter (fun i => a i = true) := by
          rw [hj₁]; exact Finset.notMem_singleton.mpr hj
        have hne : a j ≠ true := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        cases h : a j
        · simp [Function.update, hj]
        · exact (hne h).elim
    rw [ha_eq]; exact isNearUnanimity_iff.mp hg false true j₁
  have hwtk1 : ∀ a : Fin k → Bool, wt a = k - 1 → g a = true := by
    intro a ha
    let S := Finset.univ.filter (fun j : Fin k => a j = false)
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin k => a j = true)) S := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      rw [h1'] at h2'; exact Bool.noConfusion h2'
    have hunion : (Finset.univ.filter (fun j : Fin k => a j = true)) ∪ S = Finset.univ := by
      ext j; simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases a j <;> simp
    have hcardS : S.card = 1 := by
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum
      dsimp only [wt] at ha
      omega
    obtain ⟨j₁, hj₁⟩ := Finset.card_eq_one.mp hcardS
    have ha_eq : a = Function.update (fun _ : Fin k => true) j₁ false := by
      funext j
      by_cases hj : j = j₁
      · subst hj
        have hmem : j ∈ S := by rw [hj₁]; exact Finset.mem_singleton_self j
        simp [(Finset.mem_filter.mp hmem).2]
      · have hnot : j ∉ S := by rw [hj₁]; exact Finset.notMem_singleton.mpr hj
        have hne : a j ≠ false := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        cases h : a j
        · exact (hne h).elim
        · simp [Function.update, hj]
    rw [ha_eq]; exact isNearUnanimity_iff.mp hg true false j₁
  have hstepA : ∀ w : ℕ, w < k → (∀ a, wt a = w → g a = false) →
      ∀ b, wt b = k - 1 - w → g b = true := by
    intro w hwk hwf b hb
    have hlt : wt b < Fintype.card (Fin k) := by rw [Fintype.card_fin]; omega
    have hne : (Finset.univ.filter (fun j : Fin k => b j = true)) ≠ Finset.univ := fun h => by
      have hc : wt b = Fintype.card (Fin k) := by
        dsimp only [wt]; rw [h, Finset.card_univ]
      omega
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin k, b j₀ = false := by
      by_contra hnone
      push Not at hnone
      apply hne
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases h : b j
      · exact (hnone j h).elim
      · rfl
    let a : Fin k → Bool := Function.update (fun j => !(b j)) j₀ false
    have hba : Function.update (fun j => !(a j)) j₀ (a j₀) = b := by
      funext j
      by_cases hj : j = j₀
      · subst hj; simp [a, hj₀]
      · simp [a, hj]
    have hwa : wt a = w := by
      let T := Finset.univ.filter (fun j : Fin k => a j = true)
      let B := Finset.univ.filter (fun j : Fin k => b j = true)
      have hdisj : Disjoint T (insert j₀ B) := by
        rw [Finset.disjoint_left]
        intro j hjT hjB
        have haj : a j = true := (Finset.mem_filter.mp hjT).2
        rcases Finset.mem_insert.mp hjB with rfl | hjB'
        · simp [a] at haj
        · have hne : j ≠ j₀ := fun h => by
            subst h; simp [B, hj₀] at hjB'
          have hbj : b j = true := (Finset.mem_filter.mp hjB').2
          simp [a, hne, hbj] at haj
      have hunion : T ∪ insert j₀ B = Finset.univ := by
        ext j
        simp only [T, B, Finset.mem_union, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        by_cases hj : j = j₀
        · exact Or.inr (Or.inl hj)
        · cases h : b j
          · exact Or.inl (by simp [a, hj, h])
          · exact Or.inr (Or.inr rfl)
      have hj₀B : j₀ ∉ B := fun h => by
        have := (Finset.mem_filter.mp h).2; rw [hj₀] at this; cases this
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem hj₀B] at hsum
      dsimp only [T, B] at hsum
      dsimp only [wt] at hb ⊢
      omega
    have hga : g a = false := hwf a hwa
    have hdiff := hall j₀ a
    rw [hba, hga] at hdiff
    cases h : g b
    · exact (hdiff h.symm).elim
    · rfl
  have hstepB : ∀ w : ℕ, 1 ≤ w → w ≤ k → (∀ a, wt a = w → g a = true) →
      ∀ b, wt b = k + 1 - w → g b = false := by
    intro w hw1 hwk hwt b hb
    have hpos : 0 < wt b := by omega
    obtain ⟨j₀, hj₀mem⟩ := Finset.card_pos.mp hpos
    have hj₀ : b j₀ = true := (Finset.mem_filter.mp hj₀mem).2
    let a : Fin k → Bool := Function.update (fun j => !(b j)) j₀ true
    have hba : Function.update (fun j => !(a j)) j₀ (a j₀) = b := by
      funext j
      by_cases hj : j = j₀
      · subst hj; simp [a, hj₀]
      · simp [a, hj]
    have hwa : wt a = w := by
      let T := Finset.univ.filter (fun j : Fin k => a j = true)
      let B := Finset.univ.filter (fun j : Fin k => b j = true)
      have hj₀T : j₀ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [a]⟩
      have hdisj : Disjoint (T.erase j₀) B := by
        rw [Finset.disjoint_left]
        intro j hjT hjB
        have hne : j ≠ j₀ := (Finset.mem_erase.mp hjT).1
        have haj : a j = true := (Finset.mem_filter.mp (Finset.mem_erase.mp hjT).2).2
        have hbj : b j = true := (Finset.mem_filter.mp hjB).2
        simp [a, hne, hbj] at haj
      have hunion : T.erase j₀ ∪ B = Finset.univ := by
        ext j
        simp only [T, B, Finset.mem_union, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        by_cases hj : j = j₀
        · subst hj; exact Or.inr hj₀
        · cases h : b j
          · exact Or.inl ⟨hj, by simp [a, hj, h]⟩
          · exact Or.inr rfl
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin, Finset.card_erase_of_mem hj₀T] at hsum
      have hTpos : 1 ≤ T.card := Finset.one_le_card.mpr ⟨j₀, hj₀T⟩
      dsimp only [T, B] at hsum hTpos
      dsimp only [wt] at hb ⊢
      omega
    have hga : g a = true := hwt a hwa
    have hdiff := hall j₀ a
    rw [hba, hga] at hdiff
    cases h : g b
    · rfl
    · exact (hdiff h.symm).elim
  have hodd : ∀ n : ℕ, 2 * n + 1 < k → ∀ a, wt a = 2 * n + 1 → g a = false := by
    intro n
    induction n with
    | zero => intro _ a ha; exact hwt1 a ha
    | succ m ih =>
      intro hlt a ha
      have hPrev : ∀ x, wt x = 2 * m + 1 → g x = false := ih (by omega)
      have hMid := hstepA (2 * m + 1) (by omega) hPrev
      have hNext := hstepB (k - 1 - (2 * m + 1)) (by omega) (by omega) hMid
      exact hNext a (by omega)
  have hex_wt : ∀ w : ℕ, w ≤ k → ∃ a : Fin k → Bool, wt a = w := by
    intro w hw
    refine ⟨fun j => decide (j.1 < w), ?_⟩
    dsimp only [wt]
    have hcard : (Finset.univ.filter (fun j : Fin k => decide (j.1 < w) = true)).card =
        ((Finset.range w).attach.map
          ⟨fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hw⟩,
            fun x y h => Subtype.ext (congrArg Fin.val h)⟩).card := by
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_map, Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hj; exact ⟨j.1, hj, rfl⟩
      · rintro ⟨m, hm, rfl⟩; exact hm
    rw [hcard, Finset.card_map, Finset.card_attach, Finset.card_range]
  by_cases hpar : k % 2 = 0
  · obtain ⟨a, ha⟩ := hex_wt (k - 1) (by omega)
    have h1 := hwtk1 a ha
    have h2 := hodd ((k - 2) / 2) (by omega) a (by omega)
    rw [h1] at h2; exact Bool.noConfusion h2
  · obtain ⟨a, ha⟩ := hex_wt (k - 2) (by omega)
    have h1 := hodd ((k - 3) / 2) (by omega) a (by omega)
    have h2 := hstepA 1 (by omega) hwt1 a (by omega)
    rw [h1] at h2; exact Bool.noConfusion h2

/-- Every `k`-ary (`k ≥ 3`) near-unanimity operation on `Bool` yields `boolAndOp`, `boolOrOp`, or
`boolMaj3Op` by variable identification. -/
theorem boolean_nu_generates_and_or_maj {k : ℕ} (hk : 3 ≤ k)
    (f : (Fin k → Bool) → Bool) (hf : IsNearUnanimity f) :
    (∃ σ : Fin k → Fin 2, ∀ a : Fin 2 → Bool, f (a ∘ σ) = boolAndOp a) ∨
    (∃ σ : Fin k → Fin 2, ∀ a : Fin 2 → Bool, f (a ∘ σ) = boolOrOp a) ∨
    (∃ σ : Fin k → Fin 3, ∀ a : Fin 3 → Bool, f (a ∘ σ) = boolMaj3Op a) := by
  classical
  have hf' := isNearUnanimity_iff.mp hf
  have hidem : ∀ x : Bool, f (fun _ => x) = x := fun x => by
    have h0 := hf' x x ⟨0, by omega⟩
    simpa [Function.update_eq_self] using h0
  by_cases hsd : ∀ t : Fin k → Bool, f (fun i => !(t i)) = !(f t)
  · right; right
    let P (S : Finset (Fin k)) : Prop := f (fun i => decide (i ∈ S)) = true
    have hP_univ : P Finset.univ := by
      dsimp only [P]; simpa using hidem true
    let valid : Finset (Finset (Fin k)) := Finset.univ.filter (fun S => P S)
    have hvalid_ne : valid.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hP_univ⟩⟩
    obtain ⟨S, hSmem, hSmin⟩ := valid.exists_min_image Finset.card hvalid_ne
    have hSP : f (fun i => decide (i ∈ S)) = true := (Finset.mem_filter.mp hSmem).2
    have hSge2 : 2 ≤ S.card := by
      by_contra hlt
      push Not at hlt
      have hcard : S.card = 0 ∨ S.card = 1 := by omega
      rcases hcard with h0 | h1
      · have hSe : S = ∅ := Finset.card_eq_zero.mp h0
        subst hSe
        have hfalse : f (fun _ => false) = true := by simpa using hSP
        rw [hidem false] at hfalse
        cases hfalse
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        have hupd : (fun i : Fin k => decide (i ∈ ({a} : Finset (Fin k)))) =
            Function.update (fun _ => false) a true := by
          funext i
          by_cases hia : i = a
          · subst hia; simp
          · simp [hia]
        rw [hupd, hf' false true a] at hSP
        cases hSP
    obtain ⟨a, haS⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    let B : Finset (Fin k) := S.erase a
    have hB_lt : B.card < S.card := Finset.card_erase_lt_of_mem haS
    have hBP : f (fun i => decide (i ∈ B)) = false := by
      by_contra hne
      have htrue : P B := Bool.eq_true_of_not_eq_false hne
      have hle := hSmin B (Finset.mem_filter.mpr ⟨Finset.mem_univ B, htrue⟩)
      omega
    let σ : Fin k → Fin 3 := fun i => if i = a then 0 else if i ∈ B then 1 else 2
    refine ⟨σ, fun v => ?_⟩
    have hcases : ∀ b0 b1 b2 : Bool,
        f (fun i => ![b0, b1, b2] (σ i)) = boolMaj3Op ![b0, b1, b2] := by
      intro b0 b1 b2
      cases b0 <;> cases b1 <;> cases b2
      · have hfun : (fun i => ![false, false, false] (σ i)) = fun _ => false := by
          funext i; dsimp only [σ]; split_ifs <;> rfl
        rw [hfun, hidem false]; rfl
      · have hfun : (fun i => ![false, false, true] (σ i)) = fun i => !(decide (i ∈ S)) := by
          funext i; dsimp only [σ]
          by_cases hia : i = a
          · subst hia; simp [haS]
          · by_cases hiB : i ∈ B
            · have hiS : i ∈ S := Finset.mem_of_mem_erase hiB; simp [hia, hiB, hiS]
            · have hiS : i ∉ S := fun h => hiB (Finset.mem_erase.mpr ⟨hia, h⟩); simp [hia, hiB, hiS]
        rw [hfun, hsd, hSP]; rfl
      · have hfun : (fun i => ![false, true, false] (σ i)) = fun i => decide (i ∈ B) := by
          funext i; dsimp only [σ]
          by_cases hia : i = a
          · subst hia; simp [B]
          · by_cases hiB : i ∈ B <;> simp [hia, hiB]
        rw [hfun, hBP]; rfl
      · have hfun : (fun i => ![false, true, true] (σ i)) =
            fun i => !(Function.update (fun _ => false) a true i) := by
          funext i; dsimp only [σ]
          by_cases hia : i = a
          · subst hia; simp
          · by_cases hiB : i ∈ B <;> simp [hia, hiB]
        rw [hfun, hsd, hf' false true a]; rfl
      · have hfun : (fun i => ![true, false, false] (σ i)) =
            Function.update (fun _ => false) a true := by
          funext i; dsimp only [σ]
          by_cases hia : i = a
          · subst hia; simp
          · by_cases hiB : i ∈ B <;> simp [hia, hiB]
        rw [hfun, hf' false true a]; rfl
      · have hfun : (fun i => ![true, false, true] (σ i)) = fun i => !(decide (i ∈ B)) := by
          funext i; dsimp only [σ]
          by_cases hia : i = a
          · subst hia; simp [B]
          · by_cases hiB : i ∈ B <;> simp [hia, hiB]
        rw [hfun, hsd, hBP]; rfl
      · have hfun : (fun i => ![true, true, false] (σ i)) = fun i => decide (i ∈ S) := by
          funext i; dsimp only [σ]
          by_cases hia : i = a
          · subst hia; simp [haS]
          · by_cases hiB : i ∈ B
            · have hiS : i ∈ S := Finset.mem_of_mem_erase hiB; simp [hia, hiB, hiS]
            · have hiS : i ∉ S := fun h => hiB (Finset.mem_erase.mpr ⟨hia, h⟩); simp [hia, hiB, hiS]
        rw [hfun, hSP]; rfl
      · have hfun : (fun i => ![true, true, true] (σ i)) = fun _ => true := by
          funext i; dsimp only [σ]; split_ifs <;> rfl
        rw [hfun, hidem true]; rfl
    have hv : v = ![v 0, v 1, v 2] := by funext j; fin_cases j <;> rfl
    rw [hv]
    exact hcases (v 0) (v 1) (v 2)
  · push Not at hsd
    obtain ⟨t, ht⟩ := hsd
    have hEq : f (fun i => !(t i)) = f t := by
      cases h1 : f (fun i => !(t i)) <;> cases h2 : f t <;> simp_all
    let σ : Fin k → Fin 2 := fun i => if t i then 0 else 1
    have hval : ∀ a0 a1 : Bool,
        f (fun i => ![a0, a1] (σ i)) = if a0 = a1 then a0 else f t := by
      intro a0 a1
      cases a0 <;> cases a1
      · have hfun : (fun i => ![false, false] (σ i)) = fun _ => false := by
          funext i; dsimp only [σ]; split_ifs <;> rfl
        rw [hfun, hidem false]; rfl
      · have hfun : (fun i => ![false, true] (σ i)) = fun i => !(t i) := by
          funext i; dsimp only [σ]; cases t i <;> rfl
        rw [hfun, hEq]; rfl
      · have hfun : (fun i => ![true, false] (σ i)) = t := by
          funext i; dsimp only [σ]; cases t i <;> rfl
        rw [hfun]; rfl
      · have hfun : (fun i => ![true, true] (σ i)) = fun _ => true := by
          funext i; dsimp only [σ]; split_ifs <;> rfl
        rw [hfun, hidem true]; rfl
    cases hft : f t
    · left
      refine ⟨σ, fun a => ?_⟩
      have ha : a = ![a 0, a 1] := by funext j; fin_cases j <;> rfl
      rw [ha]
      have h1 := hval (a 0) (a 1); rw [hft] at h1
      change f (fun i => ![a 0, a 1] (σ i)) = boolAndOp ![a 0, a 1]
      rw [h1]
      cases a 0 <;> cases a 1 <;> rfl
    · right; left
      refine ⟨σ, fun a => ?_⟩
      have ha : a = ![a 0, a 1] := by funext j; fin_cases j <;> rfl
      rw [ha]
      have h1 := hval (a 0) (a 1); rw [hft] at h1
      change f (fun i => ![a 0, a 1] (σ i)) = boolOrOp ![a 0, a 1]
      rw [h1]
      cases a 0 <;> cases a 1 <;> rfl

/-! ### Greenwell–Lovász Projectivity on `Fin n` (`n ≥ 3`) -/

private theorem ne_pres_binary_proj {n : ℕ} (hn : 3 ≤ n) (φ : Fin n → Fin n → Fin n)
    (hpres : ∀ x₁ x₂ y₁ y₂ : Fin n, x₁ ≠ x₂ → y₁ ≠ y₂ → φ x₁ y₁ ≠ φ x₂ y₂)
    (hidem : ∀ x : Fin n, φ x x = x) :
    (∀ x y : Fin n, φ x y = x) ∨ (∀ x y : Fin n, φ x y = y) := by
  classical
  let S (c : Fin n) : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => φ p.1 p.2 = c)
  have hrc : ∀ c : Fin n,
      (∃ x : Fin n, ∀ p ∈ S c, p.1 = x) ∨ (∃ y : Fin n, ∀ p ∈ S c, p.2 = y) := by
    intro c
    by_cases hrow : ∀ p ∈ S c, ∀ q ∈ S c, p.1 = q.1
    · left
      have hcc : (c, c) ∈ S c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidem c⟩
      exact ⟨c, fun p hp => hrow p hp (c, c) hcc⟩
    · right
      push Not at hrow
      obtain ⟨p₀, hp₀, q₀, hq₀, hpq1⟩ := hrow
      have hcc : (c, c) ∈ S c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidem c⟩
      have hcol : ∀ r ∈ S c, r.2 = c := by
        intro r hr
        have hp₀c : φ p₀.1 p₀.2 = c := (Finset.mem_filter.mp hp₀).2
        have hq₀c : φ q₀.1 q₀.2 = c := (Finset.mem_filter.mp hq₀).2
        have hpq2 : p₀.2 = q₀.2 := by
          by_contra hne; exact hpres p₀.1 q₀.1 p₀.2 q₀.2 hpq1 hne (hp₀c.trans hq₀c.symm)
        have hsame : ∀ a b : Fin n × Fin n, a ∈ S c → b ∈ S c → a.1 ≠ b.1 → a.2 = b.2 :=
          fun a b ha hb h1 => by
            by_contra h2
            exact hpres a.1 b.1 a.2 b.2 h1 h2
              ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
        have hc_eq : p₀.2 = c := by
          by_cases h1 : p₀.1 = c
          · have h2 : q₀.1 ≠ c := fun h => hpq1 (h1.trans h.symm)
            exact hpq2.trans (hsame q₀ (c, c) hq₀ hcc h2)
          · exact hsame p₀ (c, c) hp₀ hcc h1
        by_cases hr1 : r.1 = c
        · by_cases hp1 : p₀.1 = c
          · have hq1 : q₀.1 ≠ c := fun h => hpq1 (hp1.trans h.symm)
            exact (hsame r q₀ hr hq₀ (hr1.symm ▸ hq1.symm)).trans (hpq2.symm.trans hc_eq)
          · exact (hsame r p₀ hr hp₀ (hr1.symm ▸ Ne.symm hp1)).trans hc_eq
        · exact hsame r (c, c) hr hcc hr1
      exact ⟨c, hcol⟩
  have hcard_le : ∀ c : Fin n, (S c).card ≤ n := fun c => by
    rcases hrc c with ⟨x, hx⟩ | ⟨y, hy⟩
    · calc (S c).card ≤ (Finset.univ.image (fun y : Fin n => (x, y))).card :=
            Finset.card_le_card fun p hp => Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _,
              Prod.ext (hx p hp).symm rfl⟩
        _ ≤ Finset.univ.card := Finset.card_image_le
        _ = n := Fintype.card_fin n
    · calc (S c).card ≤ (Finset.univ.image (fun x : Fin n => (x, y))).card :=
            Finset.card_le_card fun p hp => Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _,
              Prod.ext rfl (hy p hp).symm⟩
        _ ≤ Finset.univ.card := Finset.card_image_le
        _ = n := Fintype.card_fin n
  have hsum : ∑ c : Fin n, (S c).card = n * n := by
    have hpart : (Finset.univ : Finset (Fin n × Fin n)) = Finset.univ.biUnion S := by
      ext p; simp [S]
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n)) S := fun c₁ _ c₂ _ hne =>
      Finset.disjoint_left.mpr fun p hp1 hp2 =>
        hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    rw [← Finset.card_biUnion hdisj, ← hpart, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
  have hcard_eq : ∀ c : Fin n, (S c).card = n := fun c => by
    by_contra hne
    have hlt : (S c).card < n := lt_of_le_of_ne (hcard_le c) hne
    have hsum_lt : ∑ d : Fin n, (S d).card < ∑ _d : Fin n, n :=
      Finset.sum_lt_sum (fun d _ => hcard_le d) ⟨c, Finset.mem_univ c, hlt⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_lt
    omega
  have hfull : ∀ c : Fin n, (∀ y : Fin n, φ c y = c) ∨ (∀ x : Fin n, φ x c = c) := fun c => by
    have hcc : (c, c) ∈ S c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidem c⟩
    rcases hrc c with ⟨x, hx⟩ | ⟨y, hy⟩
    · have hxc : x = c := (hx (c, c) hcc).symm
      subst hxc
      left
      let R : Finset (Fin n × Fin n) := Finset.univ.image (fun y : Fin n => (x, y))
      have hsub : S x ⊆ R := fun p hp =>
        Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, Prod.ext (hx p hp).symm rfl⟩
      have hRcard : R.card = n := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
          Finset.card_univ, Fintype.card_fin]
      have heq : S x = R := Finset.eq_of_subset_of_card_le hsub (by rw [hcard_eq, hRcard])
      intro y
      have hmem : (x, y) ∈ S x := heq ▸ Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩
      exact (Finset.mem_filter.mp hmem).2
    · have hyc : y = c := (hy (c, c) hcc).symm
      subst hyc
      right
      let C : Finset (Fin n × Fin n) := Finset.univ.image (fun x : Fin n => (x, y))
      have hsub : S y ⊆ C := fun p hp =>
        Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, Prod.ext rfl (hy p hp).symm⟩
      have hCcard : C.card = n := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
          Finset.card_univ, Fintype.card_fin]
      have heq : S y = C := Finset.eq_of_subset_of_card_le hsub (by rw [hcard_eq, hCcard])
      intro x
      have hmem : (x, y) ∈ S y := heq ▸ Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
      exact (Finset.mem_filter.mp hmem).2
  have h0 : Fin n := ⟨0, by omega⟩
  rcases hfull h0 with hrow0 | hcol0
  · left
    intro x y
    rcases hfull x with hrowx | hcolx
    · exact hrowx y
    · by_cases hx0 : x = h0
      · subst hx0; exact hrow0 y
      · exact (hx0 ((hcolx h0).symm.trans (hrow0 x))).elim
  · right
    intro x y
    rcases hfull y with hrowy | hcoly
    · by_cases hy0 : y = h0
      · subst hy0; exact hcol0 x
      · exact (hy0 ((hrowy h0).symm.trans (hcol0 y))).elim
    · exact hcoly x

/-- Every idempotent `k`-ary (`k ≥ 1`) polymorphism of disequality `(Fin n; ≠)` for `n ≥ 3` is a
projection (Greenwell–Lovász theorem). -/
theorem greenwell_lovasz_idempotent {n : ℕ} (hn : 3 ≤ n) :
    ∀ {k : ℕ}, 1 ≤ k → ∀ (g : (Fin k → Fin n) → Fin n),
      (∀ a b : Fin k → Fin n, (∀ i : Fin k, a i ≠ b i) → g a ≠ g b) →
      (∀ x : Fin n, g (fun _ => x) = x) →
      ∃ i : Fin k, ∀ a : Fin k → Fin n, g a = a i := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ g hpres hidem
    match k with
    | 0 =>
      refine ⟨0, fun a => ?_⟩
      have ha : a = fun _ => a 0 := funext fun i => by fin_cases i; rfl
      rw [ha, hidem]
    | 1 =>
      let φ : Fin n → Fin n → Fin n := fun x y => g ![x, y]
      have hφ_pres : ∀ x₁ x₂ y₁ y₂, x₁ ≠ x₂ → y₁ ≠ y₂ → φ x₁ y₁ ≠ φ x₂ y₂ :=
        fun x₁ x₂ y₁ y₂ hx hy => hpres ![x₁, y₁] ![x₂, y₂] (fun i => by fin_cases i <;> assumption)
      have hφ_id : ∀ x, φ x x = x := fun x => by
        have h : (![x, x] : Fin 2 → Fin n) = fun _ => x := funext fun i => by fin_cases i <;> rfl
        change g ![x, x] = x; rw [h, hidem]
      rcases ne_pres_binary_proj hn φ hφ_pres hφ_id with h0 | h1
      · refine ⟨0, fun a => ?_⟩
        have ha : a = ![a 0, a 1] := funext fun i => by fin_cases i <;> rfl
        rw [ha]; exact h0 (a 0) (a 1)
      · refine ⟨1, fun a => ?_⟩
        have ha : a = ![a 0, a 1] := funext fun i => by fin_cases i <;> rfl
        rw [ha]; exact h1 (a 0) (a 1)
    | m + 2 =>
      let K := m + 3
      have exists_ne2 : ∀ u v : Fin n, ∃ z : Fin n, z ≠ u ∧ z ≠ v := fun u v => by
        have hlt : ({u, v} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          calc ({u, v} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
            _ < n := by omega
        obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨z, fun h => hz (by simp [h]), fun h => hz (by simp [h])⟩
      have hlift : ∀ (p q j : Fin K), p ≠ q → j ≠ p → j ≠ q →
          (∀ a : Fin K → Fin n, a p = a q → g a = a j) →
          ∀ a : Fin K → Fin n, g a = a j := by
        intro p q j hpq hjp hjq hagree a
        by_contra hne
        let c : Fin n := g a
        have hcne : c ≠ a j := hne
        obtain ⟨z, hzp, hzq⟩ := exists_ne2 (a p) (a q)
        have hother : ∀ i : Fin K, ∃ y : Fin n, y ≠ a i := fun i => by
          obtain ⟨y, hy, _⟩ := exists_ne2 (a i) (a i); exact ⟨y, hy⟩
        choose oth hoth using hother
        let b : Fin K → Fin n := fun i =>
          if i = p then z else if i = q then z else if i = j then c else oth i
        have hbpq : b p = b q := by simp [b, hpq.symm]
        have hbj : b j = c := by simp [b, hjp, hjq]
        have hne_all : ∀ i : Fin K, b i ≠ a i := fun i => by
          dsimp only [b]
          split_ifs with h1 h2 h3
          · subst h1; exact hzp
          · subst h2; exact hzq
          · subst h3; exact hcne
          · exact hoth i
        have hgb : g b = c := (hagree b hbpq).trans hbj
        exact hpres b a hne_all hgb
      let e01 : Fin K → Fin (m + 2) := fun i =>
        if h : i.1 = 0 then ⟨0, by omega⟩ else ⟨i.1 - 1, by have := i.2; omega⟩
      let e02 : Fin K → Fin (m + 2) := fun i =>
        if h : i.1 < 2 then ⟨i.1, by omega⟩
        else if h2 : i.1 = 2 then ⟨0, by omega⟩
        else ⟨i.1 - 1, by have := i.2; omega⟩
      let e12 : Fin K → Fin (m + 2) := fun i =>
        if h : i.1 < 2 then ⟨i.1, by omega⟩
        else if h2 : i.1 = 2 then ⟨1, by omega⟩
        else ⟨i.1 - 1, by have := i.2; omega⟩
      have hident : ∀ (e : Fin K → Fin (m + 2)),
          ∃ idx : Fin (m + 2), ∀ t : Fin (m + 2) → Fin n, g (t ∘ e) = t idx := fun e =>
        ih (by omega) (fun t => g (t ∘ e))
          (fun a b hab => hpres (a ∘ e) (b ∘ e) (fun i => hab (e i)))
          (fun x => hidem x)
      obtain ⟨i01, hi01⟩ := hident e01
      have h01_eq : ∀ a : Fin K → Fin n, a ⟨0, by omega⟩ = a ⟨1, by omega⟩ →
          g a = a (if i01.1 = 0 then ⟨0, by omega⟩ else ⟨i01.1 + 1, by omega⟩) := by
        intro a ha01
        let t : Fin (m + 2) → Fin n := fun r =>
          if r.1 = 0 then a ⟨0, by omega⟩ else a ⟨r.1 + 1, by omega⟩
        have hat : t ∘ e01 = a := funext fun i => by
          dsimp only [Function.comp_apply, t, e01]
          by_cases h0 : i.1 = 0
          · simp only [h0, ↓reduceDIte, ↓reduceIte]; congr 1; exact Fin.ext h0.symm
          · simp only [h0, ↓reduceDIte]
            by_cases h1 : i.1 = 1
            · have hsub : i.1 - 1 = 0 := by omega
              simp only [hsub, ↓reduceIte]
              exact ha01.trans (congrArg a (Fin.ext h1.symm))
            · have hsub : ¬ i.1 - 1 = 0 := by omega
              simp only [hsub, ↓reduceIte]
              congr 1; apply Fin.ext; dsimp only; omega
        have hres := hi01 t
        rw [hat] at hres
        rw [hres]
        dsimp only [t]
        split_ifs <;> rfl
      by_cases hi01_0 : i01.1 = 0
      swap
      · let j : Fin K := ⟨i01.1 + 1, by omega⟩
        have h01_ne : (⟨0, by omega⟩ : Fin K) ≠ ⟨1, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        have hj0 : j ≠ ⟨0, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp only [j] at this; omega
        have hj1 : j ≠ ⟨1, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp only [j] at this; omega
        refine ⟨j, hlift ⟨0, by omega⟩ ⟨1, by omega⟩ j h01_ne hj0 hj1 (fun a ha => ?_)⟩
        have h := h01_eq a ha
        simpa only [hi01_0, ↓reduceIte] using h
      have h01_0 : ∀ a : Fin K → Fin n, a ⟨0, by omega⟩ = a ⟨1, by omega⟩ →
          g a = a ⟨0, by omega⟩ := fun a ha => by
        have h := h01_eq a ha; simpa only [hi01_0, ↓reduceIte] using h
      obtain ⟨i02, hi02⟩ := hident e02
      have h02_eq : ∀ a : Fin K → Fin n, a ⟨0, by omega⟩ = a ⟨2, by omega⟩ →
          g a = a (if i02.1 < 2 then ⟨i02.1, by omega⟩ else ⟨i02.1 + 1, by omega⟩) := by
        intro a ha02
        let t : Fin (m + 2) → Fin n := fun r =>
          if r.1 < 2 then a ⟨r.1, by omega⟩ else a ⟨r.1 + 1, by omega⟩
        have hat : t ∘ e02 = a := funext fun i => by
          dsimp only [Function.comp_apply, t, e02]
          by_cases hlt : i.1 < 2
          · simp only [hlt, ↓reduceDIte, ↓reduceIte]
          · simp only [hlt, ↓reduceDIte]
            by_cases h2 : i.1 = 2
            · simp only [h2, ↓reduceDIte, show (0 : ℕ) < 2 by omega, ↓reduceIte]
              exact ha02.trans (congrArg a (Fin.ext h2.symm))
            · have hge : ¬ i.1 - 1 < 2 := by omega
              simp only [h2, ↓reduceDIte, hge, ↓reduceIte]
              congr 1; apply Fin.ext; dsimp only; omega
        have hres := hi02 t
        rw [hat] at hres
        rw [hres]
        dsimp only [t]
        split_ifs <;> rfl
      by_cases hi02_0 : i02.1 = 0
      swap
      · let j : Fin K := if i02.1 < 2 then ⟨i02.1, by omega⟩ else ⟨i02.1 + 1, by omega⟩
        have h02_ne : (⟨0, by omega⟩ : Fin K) ≠ ⟨2, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        have hj0 : j ≠ ⟨0, by omega⟩ := fun h => by
          have := congrArg Fin.val h
          by_cases hlt : i02.1 < 2
          · simp only [j, hlt, ↓reduceIte] at this; omega
          · simp only [j, hlt, ↓reduceIte] at this; omega
        have hj2 : j ≠ ⟨2, by omega⟩ := fun h => by
          have := congrArg Fin.val h
          by_cases hlt : i02.1 < 2
          · simp only [j, hlt, ↓reduceIte] at this; omega
          · simp only [j, hlt, ↓reduceIte] at this; omega
        exact ⟨j, hlift ⟨0, by omega⟩ ⟨2, by omega⟩ j h02_ne hj0 hj2 h02_eq⟩
      have h02_0 : ∀ a : Fin K → Fin n, a ⟨0, by omega⟩ = a ⟨2, by omega⟩ →
          g a = a ⟨0, by omega⟩ := fun a ha => by
        have h := h02_eq a ha
        simp only [hi02_0, show (0 : ℕ) < 2 by omega, ↓reduceIte] at h; exact h
      obtain ⟨i12, hi12⟩ := hident e12
      have h12_eq : ∀ a : Fin K → Fin n, a ⟨1, by omega⟩ = a ⟨2, by omega⟩ →
          g a = a (if i12.1 < 2 then ⟨i12.1, by omega⟩ else ⟨i12.1 + 1, by omega⟩) := by
        intro a ha12
        let t : Fin (m + 2) → Fin n := fun r =>
          if r.1 < 2 then a ⟨r.1, by omega⟩ else a ⟨r.1 + 1, by omega⟩
        have hat : t ∘ e12 = a := funext fun i => by
          dsimp only [Function.comp_apply, t, e12]
          by_cases hlt : i.1 < 2
          · simp only [hlt, ↓reduceDIte, ↓reduceIte]
          · simp only [hlt, ↓reduceDIte]
            by_cases h2 : i.1 = 2
            · simp only [h2, ↓reduceDIte, show (1 : ℕ) < 2 by omega, ↓reduceIte]
              exact ha12.trans (congrArg a (Fin.ext h2.symm))
            · have hge : ¬ i.1 - 1 < 2 := by omega
              simp only [h2, ↓reduceDIte, hge, ↓reduceIte]
              congr 1; apply Fin.ext; dsimp only; omega
        have hres := hi12 t
        rw [hat] at hres
        rw [hres]
        dsimp only [t]
        split_ifs <;> rfl
      by_cases hi12_1 : i12.1 = 1
      swap
      · let j : Fin K := if i12.1 < 2 then ⟨i12.1, by omega⟩ else ⟨i12.1 + 1, by omega⟩
        have h12_ne : (⟨1, by omega⟩ : Fin K) ≠ ⟨2, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        have hj1 : j ≠ ⟨1, by omega⟩ := fun h => by
          have := congrArg Fin.val h
          dsimp only [j] at this; split_ifs at this <;> dsimp only at this <;> omega
        have hj2 : j ≠ ⟨2, by omega⟩ := fun h => by
          have := congrArg Fin.val h
          dsimp only [j] at this; split_ifs at this <;> dsimp only at this <;> omega
        exact ⟨j, hlift ⟨1, by omega⟩ ⟨2, by omega⟩ j h12_ne hj1 hj2 h12_eq⟩
      exfalso
      have h12_1 : ∀ a : Fin K → Fin n, a ⟨1, by omega⟩ = a ⟨2, by omega⟩ →
          g a = a ⟨1, by omega⟩ := fun a ha => by
        have h := h12_eq a ha
        simp only [hi12_1, show (1 : ℕ) < 2 by omega, ↓reduceIte] at h; exact h
      let v0 : Fin n := ⟨0, by omega⟩
      let v1 : Fin n := ⟨1, by omega⟩
      let v2 : Fin n := ⟨2, by omega⟩
      have h01ne : v0 ≠ v1 := fun h => by
        have := congrArg Fin.val h; dsimp only [v0, v1] at this; omega
      have h02ne : v0 ≠ v2 := fun h => by
        have := congrArg Fin.val h; dsimp only [v0, v2] at this; omega
      have h12ne : v1 ≠ v2 := fun h => by
        have := congrArg Fin.val h; dsimp only [v1, v2] at this; omega
      let a : Fin K → Fin n := fun i =>
        if i.1 = 0 then v0 else if i.1 = 1 then v1 else if i.1 = 2 then v2 else v0
      let c := g a
      by_cases hc0 : c = v0
      · let b : Fin K → Fin n := fun i =>
          if i.1 = 0 then v1 else if i.1 = 1 then v0 else if i.1 = 2 then v0 else v1
        have hgb : g b = v0 := h12_1 b (by dsimp only [b]; rfl)
        exact hpres b a (fun i => by
          dsimp only [a, b]; split_ifs <;> simp [h01ne, h01ne.symm, h02ne])
          (hgb.trans hc0.symm)
      · by_cases hc1 : c = v1
        · let b : Fin K → Fin n := fun i =>
            if i.1 = 0 then v1 else if i.1 = 1 then v2 else if i.1 = 2 then v1 else v1
          have hgb : g b = v1 := h02_0 b (by dsimp only [b]; rfl)
          exact hpres b a (fun i => by
            dsimp only [a, b]; split_ifs <;> simp [h01ne.symm, h12ne, h12ne.symm])
            (hgb.trans hc1.symm)
        · by_cases hc2 : c = v2
          · let b : Fin K → Fin n := fun i =>
              if i.1 = 0 then v2 else if i.1 = 1 then v2 else if i.1 = 2 then v0 else v1
            have hgb : g b = v2 := h01_0 b (by dsimp only [b]; rfl)
            exact hpres b a (fun i => by
              dsimp only [a, b]
              split_ifs <;> simp [h01ne.symm, h02ne, h02ne.symm, h12ne.symm])
              (hgb.trans hc2.symm)
          · let b : Fin K → Fin n := fun i => if i.1 < 3 then c else v1
            have hgb : g b = c := h01_0 b (by dsimp only [b]; rfl)
            exact hpres b a (fun i => by
              dsimp only [a, b]
              by_cases hlt : i.1 < 3
              · simp only [hlt, ↓reduceIte]
                split_ifs with h0 h1 h2
                · exact hc0
                · exact hc1
                · exact hc2
                · omega
              · have h0 : i.1 ≠ 0 := by omega
                have h1 : i.1 ≠ 1 := by omega
                have h2 : i.1 ≠ 2 := by omega
                simp only [hlt, h0, h1, h2, ↓reduceIte]; exact h01ne.symm) hgb

/-- No `k`-ary (`k ≥ 3`) near-unanimity operation on `Fin n` (`n ≥ 3`) preserves disequality. -/
theorem no_nu_on_fin_ge_three {n k : ℕ} (hn : 3 ≤ n) (hk : 3 ≤ k)
    (g : (Fin k → Fin n) → Fin n) (hgNU : IsNearUnanimity g)
    (hpres : ∀ a b : Fin k → Fin n, (∀ i : Fin k, a i ≠ b i) → g a ≠ g b) : False := by
  have hidem : ∀ x : Fin n, g (fun _ => x) = x := fun x => by
    have h := isNearUnanimity_iff.mp hgNU x x ⟨0, by omega⟩
    simpa [Function.update_eq_self] using h
  obtain ⟨i, hi⟩ := greenwell_lovasz_idempotent hn (by omega) g hpres hidem
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  have h1 := isNearUnanimity_iff.mp hgNU v0 v1 i
  have h2 := hi (Function.update (fun _ => v0) i v1)
  simp only [Function.update_self] at h2
  have heq : v1 = v0 := h2.symm.trans h1
  exact (by simp [v0, v1, Fin.ext_iff] : v1 ≠ v0) heq

end CslibFrontier.Logics.Polymorphism
