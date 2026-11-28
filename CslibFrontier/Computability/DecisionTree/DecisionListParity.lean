module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Exponential Decision-List Lower Bound for Parity

This module proves an exponential size lower bound (`2 ^ (n / 16) ≤ dl.length`) for Boolean
decision lists computing the `n`-variable parity function, via a direct finite-counting random
restriction argument over `Fin n → Fin 4`, under standard Lean axioms.

## Main definitions

* `CslibFrontier.DecisionList.DecisionListRule`: a single decision-list rule `(clause, output)`,
  triggered when a Boolean assignment falsifies every literal in `clause`.
* `CslibFrontier.DecisionList.evalDecisionList`: sequential evaluation of a decision list.
* `CslibFrontier.DecisionList.parityFn`: the `n`-variable XOR parity function on `Fin n → Bool`.

## Main results

* `CslibFrontier.DecisionList.two_pow_le_decisionList_parity`: any decision list computing
  `parityFn` for `n ≥ 1` has at least `2 ^ (n / 16)` rules.
-/

public section

namespace CslibFrontier.DecisionList

/-- A decision-list rule `(clause, output)`: an assignment `α` matches the rule if `α` falsifies
every literal `(i, b) ∈ clause` (equivalently, matches the cube of negated literals). -/
abbrev DecisionListRule (n : ℕ) : Type :=
  List (Fin n × Bool) × Bool

/-- Whether assignment `α` falsifies every literal in `c`. -/
@[expose]
def falsifiesClause {n : ℕ} (α : Fin n → Bool) (c : List (Fin n × Bool)) : Bool :=
  c.all fun l ↦ α l.1 != l.2

/-- Evaluate a decision list sequentially, returning the output bit of the first matching rule
(or `default` if no rule matches). -/
@[expose]
def evalDecisionList {n : ℕ} (dl : List (DecisionListRule n)) (α : Fin n → Bool)
    (default : Bool := false) : Bool :=
  match dl.find? fun r ↦ falsifiesClause α r.1 with
  | some r => r.2
  | none => default

/-- The `n`-variable parity function `α 0 ⊕ α 1 ⊕ ⋯ ⊕ α (n - 1)`. -/
@[expose]
def parityFn (n : ℕ) (α : Fin n → Bool) : Bool :=
  (List.finRange n).foldl (fun acc i ↦ xor acc (α i)) false

/-- Empty clauses are vacuously falsified. -/
@[simp]
theorem falsifiesClause_nil {n : ℕ} (α : Fin n → Bool) :
    falsifiesClause α [] = true := rfl

/-- Step equation for `falsifiesClause` on a cons cell. -/
@[simp]
theorem falsifiesClause_cons {n : ℕ} (α : Fin n → Bool) (l : Fin n × Bool)
    (c : List (Fin n × Bool)) :
    falsifiesClause α (l :: c) = ((α l.1 != l.2) && falsifiesClause α c) := rfl

/-- Boolean-to-Prop characterization of `falsifiesClause`. -/
theorem falsifiesClause_eq_true_iff {n : ℕ} {α : Fin n → Bool} {c : List (Fin n × Bool)} :
    falsifiesClause α c = true ↔ ∀ l ∈ c, α l.1 ≠ l.2 := by
  simp [falsifiesClause, List.all_eq_true]

/-- Empty decision lists return the default bit. -/
@[simp]
theorem evalDecisionList_nil {n : ℕ} (α : Fin n → Bool) (d : Bool) :
    evalDecisionList ([] : List (DecisionListRule n)) α d = d := rfl

/-- Step equation for `evalDecisionList` on a cons cell. -/
@[simp]
theorem evalDecisionList_cons {n : ℕ} (r : DecisionListRule n) (dl : List (DecisionListRule n))
    (α : Fin n → Bool) (d : Bool) :
    evalDecisionList (r :: dl) α d =
      if falsifiesClause α r.1 then r.2 else evalDecisionList dl α d := by
  unfold evalDecisionList
  rw [List.find?_cons]
  cases falsifiesClause α r.1 <;> rfl

/-- Evaluating a decision list when `List.find?` selects a matching rule `r`. -/
theorem evalDecisionList_eq_of_find?_eq_some {n : ℕ} {dl : List (DecisionListRule n)}
    {α : Fin n → Bool} {d : Bool} {r : DecisionListRule n}
    (h : dl.find? (fun x ↦ falsifiesClause α x.1) = some r) :
    evalDecisionList dl α d = r.2 := by
  unfold evalDecisionList
  rw [h]

/-- Evaluating a decision list when no rule matches `α`. -/
theorem evalDecisionList_eq_of_find?_eq_none {n : ℕ} {dl : List (DecisionListRule n)}
    {α : Fin n → Bool} {d : Bool}
    (h : dl.find? (fun x ↦ falsifiesClause α x.1) = none) :
    evalDecisionList dl α d = d := by
  unfold evalDecisionList
  rw [h]

/-- Zero-variable parity is `false`. -/
@[simp]
theorem parityFn_zero (α : Fin 0 → Bool) : parityFn 0 α = false := rfl

/-- Range-indexed fold characterization of `parityFn`. -/
theorem parityFn_eq_range_foldl {n : ℕ} (α : Fin n → Bool) :
    parityFn n α =
      (List.range n).foldl (fun acc i ↦ if h : i < n then xor acc (α ⟨i, h⟩) else acc) false := by
  unfold parityFn
  have hmap : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i h₁ h₂ ↦ by simp
  rw [← hmap, List.foldl_map]
  refine congrArg (fun f ↦ (List.finRange n).foldl f false) ?_
  funext acc i
  simp [i.isLt]

/-- Flipping coordinate `j` flips `parityFn n α`. -/
theorem parityFn_update_not {n : ℕ} (α : Fin n → Bool) (j : Fin n) :
    parityFn n (Function.update α j (!α j)) = !parityFn n α := by
  have hfold : ∀ (l : List (Fin n)) (init : Bool), l.Nodup →
      l.foldl (fun acc i ↦ xor acc (Function.update α j (!α j) i)) init =
        if j ∈ l then !l.foldl (fun acc i ↦ xor acc (α i)) init
        else l.foldl (fun acc i ↦ xor acc (α i)) init := by
    intro l
    induction l with
    | nil => intro init _; simp
    | cons a t ih =>
      intro init hnd
      rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons, List.mem_cons]
      have hcomm : ∀ (l' : List (Fin n)) (x y : Bool),
          l'.foldl (fun acc i ↦ xor acc (α i)) (xor x y) =
            xor y (l'.foldl (fun acc i ↦ xor acc (α i)) x) := by
        intro l'
        induction l' with
        | nil => intro x y; cases x <;> cases y <;> rfl
        | cons b s ihs =>
          intro x y
          simp only [List.foldl_cons]
          have h1 : xor (xor x y) (α b) = xor (xor x (α b)) y := by
            cases x <;> cases y <;> cases α b <;> rfl
          rw [h1, ihs]
      by_cases hja : j = a
      · subst hja
        simp only [true_or, ↓reduceIte, Function.update_self, ih _ hnd.2, hnd.1]
        have h2 : xor init (!α j) = !xor init (α j) := by cases init <;> cases α j <;> rfl
        have h3 : ∀ (l' : List (Fin n)) (x : Bool),
            l'.foldl (fun acc i ↦ xor acc (α i)) (!x) =
              !l'.foldl (fun acc i ↦ xor acc (α i)) x := by
          intro l'
          induction l' with
          | nil => intro x; rfl
          | cons b s ihs =>
            intro x
            simp only [List.foldl_cons]
            rw [show xor (!x) (α b) = !(xor x (α b)) by cases x <;> cases α b <;> rfl, ihs]
        rw [h2, h3]
      · simp only [hja, false_or, Function.update_of_ne (Ne.symm hja), ih _ hnd.2]
  simpa [parityFn, List.mem_finRange] using hfold (List.finRange n) false (List.nodup_finRange n)

/-- Partial assignment encoded by `ρ : Fin n → Fin 4`: `0 ↦ false`, `1 ↦ true`, `2, 3 ↦ free`. -/
private def isFree {n : ℕ} (ρ : Fin n → Fin 4) (i : Fin n) : Prop :=
  2 ≤ (ρ i).val

private instance instDecidableIsFree {n : ℕ} (ρ : Fin n → Fin 4) (i : Fin n) :
    Decidable (isFree ρ i) :=
  inferInstanceAs (Decidable (2 ≤ (ρ i).val))

/-- A partial assignment `ρ` satisfies (kills) clause `c` if some literal `(i, b) ∈ c` is fixed to
`b` under `ρ` (`ρ i = 0` for `false`, `ρ i = 1` for `true`). -/
private def killsClause {n : ℕ} (ρ : Fin n → Fin 4) (c : List (Fin n × Bool)) : Prop :=
  ∃ l ∈ c, (l.2 = false ∧ (ρ l.1).val = 0) ∨ (l.2 = true ∧ (ρ l.1).val = 1)

private instance instDecidableKillsClause {n : ℕ} (ρ : Fin n → Fin 4) (c : List (Fin n × Bool)) :
    Decidable (killsClause ρ c) := by
  unfold killsClause
  infer_instance

/-- Completion of `ρ` that sets all free variables to `false`. -/
private def completeFalse {n : ℕ} (ρ : Fin n → Fin 4) : Fin n → Bool :=
  fun i ↦ decide ((ρ i).val = 1)

private theorem falsifiesClause_false_of_kills {n : ℕ} {ρ : Fin n → Fin 4}
    {c : List (Fin n × Bool)} (hk : killsClause ρ c) {α : Fin n → Bool}
    (hagree : ∀ i, ¬ isFree ρ i → α i = decide ((ρ i).val = 1)) :
    falsifiesClause α c = false := by
  obtain ⟨l, hl, ⟨hfalse, h0⟩ | ⟨htrue, h1⟩⟩ := hk
  · have hnf : ¬ isFree ρ l.1 := by unfold isFree; omega
    have hα : α l.1 = false := by rw [hagree l.1 hnf]; simp [h0]
    simp only [falsifiesClause, List.all_eq_false]
    exact ⟨l, hl, by simp [hα, hfalse]⟩
  · have hnf : ¬ isFree ρ l.1 := by unfold isFree; omega
    have hα : α l.1 = true := by rw [hagree l.1 hnf]; simp [h1]
    simp only [falsifiesClause, List.all_eq_false]
    exact ⟨l, hl, by simp [hα, htrue]⟩

/-- For any non-tautological clause `c` with at least `k` distinct variables, the number of
`ρ : Fin n → Fin 4` that do NOT kill `c` is at most `3 ^ k * 4 ^ (n - k)`. -/
private theorem card_not_kills_le {n k : ℕ} {c : List (Fin n × Bool)}
    (hvars : k ≤ (c.map Prod.fst).toFinset.card) :
    (Finset.univ.filter fun ρ : Fin n → Fin 4 ↦ ¬ killsClause ρ c).card ≤
      3 ^ k * 4 ^ (n - k) := by
  set S : Finset (Fin n) := (c.map Prod.fst).toFinset
  have hkS : k ≤ S.card := hvars
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hkS
  -- Every `i ∈ T` appears in `c` with a unique polarity `pol i`.
  have hex : ∀ i ∈ T, ∃ b : Bool, (i, b) ∈ c := fun i hi ↦ by
    have := hTS hi
    simp only [S, List.mem_toFinset, List.mem_map, Prod.exists] at this
    obtain ⟨j, b, hmem, rfl⟩ := this
    exact ⟨b, hmem⟩
  choose pol hpol using hex
  let badVal (i : Fin n) : Fin 4 :=
    if h : i ∈ T then if pol i h then 1 else 0 else 0
  let allowed (i : Fin n) : Finset (Fin 4) :=
    if i ∈ T then Finset.univ.erase (badVal i) else Finset.univ
  have hsub : (Finset.univ.filter fun ρ : Fin n → Fin 4 ↦ ¬ killsClause ρ c) ⊆
      Fintype.piFinset allowed := by
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    rw [Fintype.mem_piFinset]
    intro i
    dsimp only [allowed]
    by_cases hi : i ∈ T
    · simp only [hi, ↓reduceIte, Finset.mem_erase]
      refine ⟨fun heq ↦ hρ.2 ⟨(i, pol i hi), hpol i hi, ?_⟩, Finset.mem_univ _⟩
      dsimp only [badVal] at heq
      simp only [hi, ↓reduceDIte] at heq
      cases hb : pol i hi
      · rw [hb] at heq; left; exact ⟨rfl, by simp [heq]⟩
      · rw [hb] at heq; right; exact ⟨rfl, by simp [heq]⟩
    · simp only [hi, ↓reduceIte]; exact Finset.mem_univ _
  calc (Finset.univ.filter fun ρ : Fin n → Fin 4 ↦ ¬ killsClause ρ c).card
      ≤ (Fintype.piFinset allowed).card := Finset.card_le_card hsub
    _ = ∏ i : Fin n, (allowed i).card := Fintype.card_piFinset allowed
    _ = (∏ i ∈ T, (allowed i).card) * (∏ i ∈ Tᶜ, (allowed i).card) := by
          rw [← Finset.prod_compl_mul_prod T (f := fun i ↦ (allowed i).card), mul_comm]
    _ = (∏ i ∈ T, 3) * (∏ i ∈ Tᶜ, 4) := by
          congr 1
          · refine Finset.prod_congr rfl fun i hi ↦ ?_
            simp [allowed, hi]
          · refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hni : i ∉ T := Finset.mem_compl.1 hi
            simp [allowed, hni]
    _ = 3 ^ k * 4 ^ (n - k) := by
          simp [hTcard, Finset.card_compl]

/-- At least `2 * 4 ^ (n - 1)` assignments `ρ : Fin n → Fin 4` leave strictly more than `n / 4`
variables free (for `n ≥ 1`). -/
private theorem card_many_free_ge {n : ℕ} (hn : 1 ≤ n) :
    2 * 4 ^ (n - 1) ≤
      (Finset.univ.filter fun ρ : Fin n → Fin 4 ↦ n / 4 + 1 ≤
        (Finset.univ.filter fun i : Fin n ↦ isFree ρ i).card).card := by
  let flip : (Fin n → Fin 4) → (Fin n → Fin 4) := fun ρ i ↦
    ⟨((ρ i).val + 2) % 4, Nat.mod_lt _ (by decide)⟩
  have hflip_inv : Function.Involutive flip := by
    intro ρ; funext i; apply Fin.ext; dsimp [flip]; omega
  have hsum : ∀ ρ : Fin n → Fin 4,
      (Finset.univ.filter fun i : Fin n ↦ isFree ρ i).card +
        (Finset.univ.filter fun i : Fin n ↦ isFree (flip ρ) i).card = n := by
    intro ρ
    have hcompl : (Finset.univ.filter fun i : Fin n ↦ isFree (flip ρ) i) =
        (Finset.univ.filter fun i : Fin n ↦ isFree ρ i)ᶜ := by
      ext i
      rw [Finset.mem_compl, Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, isFree, flip]
      have hlt := (ρ i).isLt
      omega
    rw [hcompl, Finset.card_add_card_compl, Fintype.card_fin]
  let Good : Finset (Fin n → Fin 4) :=
    Finset.univ.filter fun ρ : Fin n → Fin 4 ↦
      n / 4 + 1 ≤ (Finset.univ.filter fun i : Fin n ↦ isFree ρ i).card
  have hcov : Good ∪ Good.image flip = Finset.univ := by
    ext ρ
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
    by_cases hG : ρ ∈ Good
    · exact Or.inl hG
    · right
      refine ⟨flip ρ, ?_, hflip_inv ρ⟩
      simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hG ⊢
      have := hsum ρ
      omega
  have hcard : (Finset.univ : Finset (Fin n → Fin 4)).card ≤ 2 * Good.card := by
    have h1 := Finset.card_union_le Good (Good.image flip)
    rw [hcov] at h1
    have h2 : (Good.image flip).card ≤ Good.card := Finset.card_image_le
    omega
  have huniv : (Finset.univ : Finset (Fin n → Fin 4)).card = 4 ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hpow : 4 ^ n = 4 * 4 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_comm]
  dsimp only [Good] at hcard
  omega

/-- Every decision list computing the `n`-variable parity function (`n ≥ 1`) has at least
`2 ^ (n / 16)` rules. -/
theorem two_pow_le_decisionList_parity {n : ℕ} (hn : 1 ≤ n) (dl : List (DecisionListRule n))
    (hcomp : ∀ α : Fin n → Bool, evalDecisionList dl α false = parityFn n α) :
    2 ^ (n / 16) ≤ dl.length := by
  let clean := dl.filter fun r ↦ !(r.1.any fun l ↦ decide ((l.1, !l.2) ∈ r.1))
  have hcleanLen : clean.length ≤ dl.length := List.length_filter_le _ _
  have hcleanEval : ∀ α : Fin n → Bool, evalDecisionList clean α false = parityFn n α := by
    intro α
    rw [← hcomp α]
    unfold evalDecisionList
    have hfind : clean.find? (fun r ↦ falsifiesClause α r.1) =
        dl.find? (fun r ↦ falsifiesClause α r.1) := by
      have hsub : ∀ l : List (DecisionListRule n),
          (l.filter fun r ↦ !(r.1.any fun x ↦ decide ((x.1, !x.2) ∈ r.1))).find?
            (fun r ↦ falsifiesClause α r.1) = l.find? (fun r ↦ falsifiesClause α r.1) := by
        intro l
        induction l with
        | nil => rfl
        | cons r t ih =>
          by_cases htaut : (r.1.any fun x ↦ decide ((x.1, !x.2) ∈ r.1)) = true
          · rw [List.filter_cons_of_neg (by simp [htaut]), ih]
            have hnf : falsifiesClause α r.1 = false := by
              obtain ⟨x, hx, hneg⟩ := List.any_eq_true.1 htaut
              rw [decide_eq_true_eq] at hneg
              simp only [falsifiesClause, List.all_eq_false]
              by_cases hα : α x.1 = x.2
              · exact ⟨x, hx, by simp [hα]⟩
              · exact ⟨(x.1, !x.2), hneg, by cases h1 : α x.1 <;> cases h2 : x.2 <;> simp_all⟩
            simp [hnf]
          · rw [List.filter_cons_of_pos (by simp [htaut]), List.find?_cons, List.find?_cons]
            cases falsifiesClause α r.1 <;> simp [ih]
      exact hsub dl
    rw [hfind]
  set k := n / 4
  set Good : Finset (Fin n → Fin 4) :=
    Finset.univ.filter fun ρ : Fin n → Fin 4 ↦
      k + 1 ≤ (Finset.univ.filter fun i : Fin n ↦ isFree ρ i).card
  set Wide : List (DecisionListRule n) :=
    clean.filter fun r ↦ decide (k ≤ (r.1.map Prod.fst).toFinset.card)
  by_cases hsmall : n < 16
  · have hdiv : n / 16 = 0 := Nat.div_eq_of_lt hsmall
    rw [hdiv, pow_zero]
    cases hdl : dl with
    | nil =>
      have h0 := hcomp (fun _ ↦ false)
      have h1 := hcomp (Function.update (fun _ ↦ false) ⟨0, hn⟩ true)
      have hflip := parityFn_update_not (fun _ ↦ false) ⟨0, hn⟩
      simp only [evalDecisionList, hdl, List.find?_nil] at h0 h1
      simp only [Bool.not_false] at hflip
      rw [← h1, ← h0] at hflip
      simp at hflip
    | cons _ _ => simp
  · push Not at hsmall
    have hmain : 4 ^ k ≤ 2 * clean.length * 3 ^ k := by
      by_contra hlt
      push Not at hlt
      have hWideLen : Wide.length ≤ clean.length := List.length_filter_le _ _
      have hbad : (Good.filter fun ρ ↦ ∃ r ∈ Wide, ¬ killsClause ρ r.1).card < Good.card := by
        have hsub : (Good.filter fun ρ ↦ ∃ r ∈ Wide, ¬ killsClause ρ r.1) ⊆
            Wide.toFinset.biUnion fun r ↦
              Finset.univ.filter fun ρ : Fin n → Fin 4 ↦ ¬ killsClause ρ r.1 := by
          intro ρ hρ
          rw [Finset.mem_filter] at hρ
          obtain ⟨r, hrW, hnk⟩ := hρ.2
          exact Finset.mem_biUnion.2 ⟨r, List.mem_toFinset.2 hrW,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hnk⟩⟩
        have hsum : (Good.filter fun ρ ↦ ∃ r ∈ Wide, ¬ killsClause ρ r.1).card ≤
            Wide.length * (3 ^ k * 4 ^ (n - k)) := by
          calc (Good.filter fun ρ ↦ ∃ r ∈ Wide, ¬ killsClause ρ r.1).card
              ≤ (Wide.toFinset.biUnion fun r ↦
                  Finset.univ.filter fun ρ : Fin n → Fin 4 ↦ ¬ killsClause ρ r.1).card :=
                Finset.card_le_card hsub
            _ ≤ ∑ r ∈ Wide.toFinset,
                  (Finset.univ.filter fun ρ : Fin n → Fin 4 ↦ ¬ killsClause ρ r.1).card :=
                Finset.card_biUnion_le
            _ ≤ Wide.toFinset.card * (3 ^ k * 4 ^ (n - k)) := by
                have hbd : ∀ s : Finset (DecisionListRule n),
                    (∀ r ∈ s, (Finset.univ.filter fun ρ : Fin n → Fin 4 ↦
                      ¬ killsClause ρ r.1).card ≤ 3 ^ k * 4 ^ (n - k)) →
                    ∑ r ∈ s, (Finset.univ.filter fun ρ : Fin n → Fin 4 ↦
                      ¬ killsClause ρ r.1).card ≤ s.card * (3 ^ k * 4 ^ (n - k)) := by
                  intro s
                  induction s using Finset.induction_on with
                  | empty => simp
                  | @insert a s ha ih =>
                    intro h
                    rw [Finset.sum_insert ha, Nat.add_comm, Finset.card_insert_of_notMem ha,
                      Nat.succ_mul]
                    exact Nat.add_le_add
                      (ih fun r hr ↦ h r (Finset.mem_insert_of_mem hr))
                      (h a (Finset.mem_insert_self _ _))
                refine hbd Wide.toFinset fun r hr ↦ ?_
                have hrW := List.mem_toFinset.1 hr
                rw [List.mem_filter] at hrW
                exact card_not_kills_le (of_decide_eq_true hrW.2)
            _ ≤ Wide.length * (3 ^ k * 4 ^ (n - k)) :=
                Nat.mul_le_mul_right _ (List.toFinset_card_le _)
        have hGood : 2 * 4 ^ (n - 1) ≤ Good.card := card_many_free_ge hn
        have hprod : Wide.length * (3 ^ k * 4 ^ (n - k)) < 2 * 4 ^ (n - 1) := by
          have hkLe : k ≤ n := Nat.div_le_self n 4
          have h1 : Wide.length * (3 ^ k * 4 ^ (n - k)) ≤ clean.length * (3 ^ k * 4 ^ (n - k)) :=
            Nat.mul_le_mul_right _ hWideLen
          have h2 : 2 * (clean.length * (3 ^ k * 4 ^ (n - k))) =
              (2 * clean.length * 3 ^ k) * 4 ^ (n - k) := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
          have h3 : (2 * clean.length * 3 ^ k) * 4 ^ (n - k) < 4 ^ k * 4 ^ (n - k) :=
            Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by decide))
          have h4 : 4 ^ k * 4 ^ (n - k) = 4 * 4 ^ (n - 1) := by
            rw [← pow_add, Nat.add_sub_cancel' hkLe]
            cases n with
            | zero => omega
            | succ m => simp [pow_succ, mul_comm]
          omega
        exact hsum.trans_lt (hprod.trans_le hGood)
      have hneSurv : (Good.filter fun ρ ↦ ¬ ∃ r ∈ Wide, ¬ killsClause ρ r.1).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have := Finset.card_filter_add_card_filter_not (s := Good)
          (p := fun ρ ↦ ∃ r ∈ Wide, ¬ killsClause ρ r.1)
        rw [hemp, Finset.card_empty, add_zero] at this
        omega
      obtain ⟨ρ, hρmem⟩ := hneSurv
      rw [Finset.mem_filter] at hρmem
      have hρG : ρ ∈ Good := hρmem.1
      have hρKillWide : ∀ r ∈ Wide, killsClause ρ r.1 := fun r hr ↦ by
        by_contra hnk; exact hρmem.2 ⟨r, hr, hnk⟩
      have hfreeCard : k + 1 ≤ (Finset.univ.filter fun i : Fin n ↦ isFree ρ i).card :=
        (Finset.mem_filter.1 hρG).2
      let Agrees (α : Fin n → Bool) : Prop :=
        ∀ i, ¬ isFree ρ i → α i = decide ((ρ i).val = 1)
      let P : ℕ → Prop := fun idx ↦ ∃ (hidx : idx < clean.length) (α : Fin n → Bool),
        Agrees α ∧ falsifiesClause α (clean[idx]).1 = true
      classical
      by_cases hS : ∃ idx, P idx
      · -- Let `idx*` be the minimum index of a rule in `clean` matching any completion of `ρ`.
        let idxStar := Nat.find hS
        have hmemStar : P idxStar := Nat.find_spec hS
        obtain ⟨hidxStar, αStar, hαStar, hmatchStar⟩ := hmemStar
        have hminStar : ∀ (j : ℕ) (hj : j < idxStar) (α : Fin n → Bool),
            Agrees α → falsifiesClause α (clean[j]'(hj.trans hidxStar)).1 = false := by
          intro j hj α hα
          by_contra htf
          have ht : falsifiesClause α (clean[j]'(hj.trans hidxStar)).1 = true := by
            cases h : falsifiesClause α (clean[j]'(hj.trans hidxStar)).1 <;> simp_all
          exact Nat.find_min hS hj ⟨hj.trans hidxStar, α, hα, ht⟩
        set rStar := clean[idxStar]
        have hrStarNarrow : (rStar.1.map Prod.fst).toFinset.card < k := by
          by_contra hge
          push Not at hge
          have hrW : rStar ∈ Wide :=
            List.mem_filter.2 ⟨List.getElem_mem hidxStar, decide_eq_true hge⟩
          have hfalse := falsifiesClause_false_of_kills (hρKillWide rStar hrW) hαStar
          rw [hfalse] at hmatchStar
          cases hmatchStar
        have hexFree : ∃ j' : Fin n, isFree ρ j' ∧ j' ∉ (rStar.1.map Prod.fst).toFinset := by
          by_contra hall
          push Not at hall
          have hsubF : (Finset.univ.filter fun i : Fin n ↦ isFree ρ i) ⊆
              (rStar.1.map Prod.fst).toFinset := fun i hi ↦ hall i (Finset.mem_filter.1 hi).2
          have := Finset.card_le_card hsubF
          omega
        obtain ⟨j', hj'Free, hj'Not⟩ := hexFree
        let α' := Function.update αStar j' (!αStar j')
        have hα'Agree : Agrees α' := fun i hnf ↦ by
          have hne : i ≠ j' := fun heq ↦ hnf (heq ▸ hj'Free)
          simp [α', Function.update_of_ne hne, hαStar i hnf]
        have hmatch' : falsifiesClause α' rStar.1 = true := by
          rw [falsifiesClause, List.all_eq_true]
          intro l hl
          have hne : l.1 ≠ j' := fun heq ↦
            hj'Not (List.mem_toFinset.2 (List.mem_map.2 ⟨l, hl, heq⟩))
          have h1 := List.all_eq_true.1 hmatchStar l hl
          simpa [α', Function.update_of_ne hne] using h1
        have hfindEq : ∀ (α : Fin n → Bool), Agrees α → falsifiesClause α rStar.1 = true →
            clean.find? (fun r ↦ falsifiesClause α r.1) = some rStar := by
          intro α hα hm
          rw [List.find?_eq_some_iff_getElem]
          exact ⟨hm, idxStar, hidxStar, rfl, fun j hj ↦ by
            simp [hminStar j hj α hα]⟩
        have he1 := hcleanEval αStar
        have he2 := hcleanEval α'
        simp only [evalDecisionList, hfindEq αStar hαStar hmatchStar,
          hfindEq α' hα'Agree hmatch'] at he1 he2
        rw [parityFn_update_not] at he2
        rw [← he1] at he2
        cases h : rStar.2 <;> simp [h] at he2
      · -- No rule in `clean` matches any completion of `ρ`; pick any free variable and flip it.
        have hneF : (Finset.univ.filter fun i : Fin n ↦ isFree ρ i).Nonempty :=
          Finset.card_pos.1 (by omega)
        obtain ⟨j, hj⟩ := hneF
        have hjFree : isFree ρ j := (Finset.mem_filter.1 hj).2
        let α₀ := completeFalse ρ
        let α₁ := Function.update α₀ j (!α₀ j)
        have hα₀Agree : Agrees α₀ := fun _ _ ↦ rfl
        have hα₁Agree : Agrees α₁ := fun i hnf ↦ by
          have hne : i ≠ j := fun heq ↦ hnf (heq ▸ hjFree)
          simp [α₁, Function.update_of_ne hne, α₀, completeFalse]
        have hnone : ∀ (α : Fin n → Bool), Agrees α →
            clean.find? (fun r ↦ falsifiesClause α r.1) = none := by
          intro α hα
          rw [List.find?_eq_none]
          intro r hr
          simp only [Bool.not_eq_true]
          by_contra hne
          have ht : falsifiesClause α r.1 = true := by
            cases h : falsifiesClause α r.1 <;> simp_all
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hr
          exact hS ⟨idx, hidx, α, hα, ht⟩
        have h0 := hcleanEval α₀
        have h1 := hcleanEval α₁
        simp only [evalDecisionList, hnone α₀ hα₀Agree, hnone α₁ hα₁Agree] at h0 h1
        rw [parityFn_update_not] at h1
        rw [← h0] at h1
        cases h1
    -- Convert `4 ^ k ≤ 2 * clean.length * 3 ^ k` into `2 ^ (n / 16) ≤ dl.length`.
    set t := n / 16
    have htPos : 1 ≤ t := Nat.div_pos hsmall (by decide)
    have h4t : 4 * t ≤ k := by omega
    have hstepPow : 2 * 2 ^ t ≤ 3 ^ t ∨ t = 1 := by
      rcases Nat.eq_or_lt_of_le htPos with ht1 | hge2
      · exact Or.inr ht1.symm
      · left
        have hrec : ∀ m ≥ 2, 2 * 2 ^ m ≤ 3 ^ m := by
          intro m hm
          induction m with
          | zero => omega
          | succ m ihm =>
            rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hm) with rfl | hm2
            · decide
            · have := ihm hm2
              rw [pow_succ, pow_succ]
              omega
        exact hrec t hge2
    have h4pow : 3 ^ t * 3 ^ (4 * t) ≤ 4 ^ (4 * t) := by
      have h1 : 3 * 3 ^ 4 ≤ 4 ^ 4 := by decide
      have h2 : (3 * 3 ^ 4) ^ t ≤ (4 ^ 4) ^ t := Nat.pow_le_pow_left h1 t
      simpa only [mul_pow, ← pow_mul] using h2
    have hpowRest : 3 ^ (k - 4 * t) ≤ 4 ^ (k - 4 * t) :=
      Nat.pow_le_pow_left (by decide) _
    have h4k : 3 ^ t * 3 ^ k ≤ 4 ^ k := by
      have hkSplit : 3 ^ k = 3 ^ (4 * t) * 3 ^ (k - 4 * t) := by
        rw [← pow_add, Nat.add_sub_cancel' h4t]
      have h4Split : 4 ^ k = 4 ^ (4 * t) * 4 ^ (k - 4 * t) := by
        rw [← pow_add, Nat.add_sub_cancel' h4t]
      rw [hkSplit, h4Split, ← mul_assoc]
      exact Nat.mul_le_mul h4pow hpowRest
    rcases hstepPow with h2t | ht1
    · have hlt2 : 2 ^ t ≤ clean.length := by
        by_contra hlt
        push Not at hlt
        have h1 : 2 * clean.length * 3 ^ k < 2 * 2 ^ t * 3 ^ k :=
          Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))
        have h2 : 2 * 2 ^ t * 3 ^ k ≤ 3 ^ t * 3 ^ k := Nat.mul_le_mul_right _ h2t
        omega
      exact hlt2.trans hcleanLen
    · rw [ht1, pow_one]
      have hlt2 : 2 ≤ clean.length := by
        by_contra hlt
        have hc1 : clean.length ≤ 1 := by omega
        have h1 : 2 * clean.length * 3 ^ k ≤ 2 * 3 ^ k := by
          have := Nat.mul_le_mul_right (3 ^ k) (Nat.mul_le_mul_left 2 hc1)
          simpa using this
        have h3 : 2 * 3 ^ k < 3 * 3 ^ k :=
          Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
        have h4 : 3 * 3 ^ k ≤ 4 ^ k := by simpa [ht1] using h4k
        omega
      exact hlt2.trans hcleanLen

end CslibFrontier.DecisionList
