module

public import CslibFrontier.Computability.Communication.FoolingSet
public import CslibFrontier.Computability.Communication.Nondeterministic.CoverNumber
public import Mathlib.Order.Defs.LinearOrder
public import CslibFrontier.Computability.BranchingProgram.OBDD

/-!
# Rectangle-Cover and Fooling-Set Lower Bounds for OBDDs

This module establishes the communication-theoretic rectangle-cover lower bound for ordered binary
decision diagrams (OBDDs) and applies the fooling-set method to the pairwise-disjunction function
`⋀ i : Fin n, (x i ∨ y i)`.

* Every OBDD `D` over `X ⊕ Y` respecting a strict order in which all `X`-variables precede all
  `Y`-variables yields a monochromatic `true`-rectangle cover of `D.eval` of size at most `D.size`
  (`CslibFrontier.BranchingPrograms.OBDD.exists_rectangleCover_of_obdd`,
  `CslibFrontier.BranchingPrograms.OBDD.coverNumberFun_le_size`).
* The `2 ^ n` complementary assignments `(x, fun i ↦ !x i)` form a fooling set for
  `andOr n x y = ⋀ i, (x i ∨ y i)` (`CslibFrontier.BranchingPrograms.OBDD.isFoolingSet_andOr`),
  forcing every OBDD computing `andOr n` with all `x`-variables before all `y`-variables to have
  at least `2 ^ n` nodes (`CslibFrontier.BranchingPrograms.OBDD.two_pow_le_size_andOr`).
* Combining restriction, polarity flipping, and order-preserving renaming yields a reusable lower
  bound (`CslibFrontier.BranchingPrograms.OBDD.two_pow_le_size_of_restrict_andOr`) for any OBDD
  containing an embedded restricted/negated copy of `andOr n`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `CslibFrontier.BranchingPrograms.OBDD.andOr`: the pairwise-disjunction Boolean function
  `⋀ i : Fin n, (x i ∨ y i)`.
* `CslibFrontier.BranchingPrograms.OBDD.andOrFoolingSet`: the Hamming-weight-`n` fooling set for
  `andOr n`.

## Main results

* `CslibFrontier.BranchingPrograms.OBDD.exists_rectangleCover_of_obdd`,
  `CslibFrontier.BranchingPrograms.OBDD.coverNumberFun_le_size`: OBDD-to-rectangle-cover bound.
* `CslibFrontier.BranchingPrograms.OBDD.isFoolingSet_andOr`,
  `CslibFrontier.BranchingPrograms.OBDD.eq_of_mem_same_rectangle_andOr`: fooling-set separation
  for `andOr n`.
* `CslibFrontier.BranchingPrograms.OBDD.two_pow_le_size_andOr`,
  `CslibFrontier.BranchingPrograms.OBDD.two_pow_le_size_of_restrict_andOr`: exponential OBDD size
  lower bounds.
-/

public section

namespace CslibFrontier.BranchingPrograms

namespace OBDD

open Cslib.BranchingPrograms Cslib.Communication

/-! ### OBDD-to-rectangle-cover bound -/

section RectangleCover

variable {X Y : Type*} {lt : X ⊕ Y → X ⊕ Y → Prop}

/-- Follow `D` on an `X`-assignment `a` until reaching the first node that does not query an `X`
variable. -/
private def firstNonLeft (D : OBDD lt) (a : X → Bool) (v : Fin D.size) : Fin D.size :=
  match hstep : stepAt D.program.nodes v with
  | .sink _ => v
  | .branch (.inl x) next =>
    have : (next (a x)).val < v.val := stepAt_branch_lt D.program.nodes v hstep (a x)
    firstNonLeft D a (next (a x))
  | .branch (.inr _) _ => v
termination_by v.val

private theorem firstNonLeft_sink (D : OBDD lt) (a : X → Bool) {v : Fin D.size} {b : Bool}
    (hs : stepAt D.program.nodes v = .sink b) : firstNonLeft D a v = v := by
  conv_lhs => unfold firstNonLeft
  split <;> rename_i hstep
  · rfl
  · rw [hs] at hstep; cases hstep
  · rfl

private theorem firstNonLeft_branch_inl (D : OBDD lt) (a : X → Bool) {v : Fin D.size} {x : X}
    {next : Bool → Fin D.size} (hs : stepAt D.program.nodes v = .branch (.inl x) next) :
    firstNonLeft D a v = firstNonLeft D a (next (a x)) := by
  conv_lhs => unfold firstNonLeft
  split <;> rename_i hstep
  · rw [hs] at hstep; cases hstep
  · rw [hs] at hstep
    obtain ⟨hx, rfl⟩ := BranchingProgram.Step.branch.inj hstep
    cases hx
    rfl
  · rw [hs] at hstep
    cases (BranchingProgram.Step.branch.inj hstep).1

private theorem firstNonLeft_branch_inr (D : OBDD lt) (a : X → Bool) {v : Fin D.size} {y : Y}
    {next : Bool → Fin D.size} (hs : stepAt D.program.nodes v = .branch (.inr y) next) :
    firstNonLeft D a v = v := by
  conv_lhs => unfold firstNonLeft
  split <;> rename_i hstep
  · rfl
  · rw [hs] at hstep
    cases (BranchingProgram.Step.branch.inj hstep).1
  · rfl

private theorem firstNonLeft_spec (D : OBDD lt) (a : X → Bool) (v : Fin D.size) :
    let u := firstNonLeft D a v
    (∀ x next, stepAt D.program.nodes u ≠ .branch (.inl x) next) ∧
    (∀ b : Y → Bool, D.evalNode (Sum.elim a b) v = D.evalNode (Sum.elim a b) u) := by
  induction hval : v.val using Nat.strong_induction_on generalizing v with
  | ind m ih =>
    cases hs : stepAt D.program.nodes v with
    | sink c =>
      rw [firstNonLeft_sink D a hs]
      exact ⟨fun _ _ hc => (by rw [hs] at hc; cases hc), fun _ => rfl⟩
    | branch z next =>
      cases z with
      | inl x =>
        rw [firstNonLeft_branch_inl D a hs]
        have hlt : (next (a x)).val < m := hval ▸ stepAt_branch_lt D.program.nodes v hs (a x)
        obtain ⟨hn, hev⟩ := ih (next (a x)).val hlt (next (a x)) rfl
        refine ⟨hn, fun b => ?_⟩
        rw [D.evalNode_branch _ hs]
        exact hev b
      | inr y =>
        rw [firstNonLeft_branch_inr D a hs]
        exact ⟨fun _ _ hc => (by rw [hs] at hc; cases hc), fun _ => rfl⟩

private theorem evalNode_eq_of_not_left [Std.Irrefl lt] [IsTrans (X ⊕ Y) lt]
    (hXY : ∀ x y, lt (.inl x) (.inr y)) (D : OBDD lt) {v : Fin D.size}
    (hv : ∀ x next, stepAt D.program.nodes v ≠ .branch (.inl x) next)
    (a₁ a₂ : X → Bool) (b : Y → Bool) :
    D.evalNode (Sum.elim a₁ b) v = D.evalNode (Sum.elim a₂ b) v := by
  induction hval : v.val using Nat.strong_induction_on generalizing v with
  | ind m ih =>
    cases hs : stepAt D.program.nodes v with
    | sink c =>
      rw [D.evalNode_sink _ hs, D.evalNode_sink _ hs]
    | branch z next =>
      cases z with
      | inl x => exact absurd hs (hv x next)
      | inr y =>
        rw [D.evalNode_branch _ hs, D.evalNode_branch _ hs]
        simp only [Sum.elim_inr]
        have hlt : (next (b y)).val < m := hval ▸ stepAt_branch_lt D.program.nodes v hs (b y)
        refine ih (next (b y)).val hlt (v := next (b y)) ?_ rfl
        intro x next' hx
        have hyx : lt (.inr y) (.inl x) := D.ordered_edge hs (b y) hx
        exact Std.Irrefl.irrefl (r := lt) (Sum.inl x) (Trans.trans (hXY x y) hyx)

/-- **OBDD-to-rectangle-cover bound**: if `D` is an OBDD over `X ⊕ Y` in a strict order placing
all `X`-variables before all `Y`-variables, then the Boolean function computed by `D` admits a
`true`-rectangle cover of size `D.size`. -/
theorem exists_rectangleCover_of_obdd [Std.Irrefl lt] [IsTrans (X ⊕ Y) lt]
    (hXY : ∀ x y, lt (.inl x) (.inr y)) (D : OBDD lt) :
    ∃ C : Fin D.size → Set (X → Bool) × Set (Y → Bool),
      Nondeterministic.IsCover true
        (fun a b r => D.eval (Sum.elim a b) = r) Set.univ Set.univ C := by
  classical
  let cut (a : X → Bool) : Fin D.size := firstNonLeft D a D.program.start
  let C : Fin D.size → Set (X → Bool) × Set (Y → Bool) := fun v =>
    if ∀ x next, stepAt D.program.nodes v ≠ .branch (.inl x) next then
      ({a : X → Bool | cut a = v},
       {b : Y → Bool | D.evalNode (Sum.elim (fun _ => false) b) v = true})
    else (∅, ∅)
  refine ⟨C, Nondeterministic.isCover_fun_iff.mpr ⟨?_, ?_⟩⟩
  · intro v a _ ha b _ hb
    dsimp only [C] at ha hb
    split_ifs at ha hb with hv
    · rw [Set.mem_ofPred_eq] at ha hb
      rw [eval_eq_evalNode_start, (firstNonLeft_spec D a D.program.start).2 b,
        show firstNonLeft D a D.program.start = v from ha,
        evalNode_eq_of_not_left hXY D hv a (fun _ => false) b]
      exact hb
    · exact absurd ha (Set.notMem_empty a)
  · intro a _ b _ htrue
    refine ⟨cut a, ?_⟩
    have hv := (firstNonLeft_spec D a D.program.start).1
    have hev := (firstNonLeft_spec D a D.program.start).2 b
    dsimp only [C, cut]
    split_ifs
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    refine ⟨rfl, ?_⟩
    rw [evalNode_eq_of_not_left hXY D hv (fun _ => false) a b, ← hev, ← eval_eq_evalNode_start]
    exact htrue

/-- The `true`-rectangle cover number of an OBDD respecting the `(X, Y)` partition is at most its
node count. -/
theorem coverNumberFun_le_size [Std.Irrefl lt] [IsTrans (X ⊕ Y) lt]
    (hXY : ∀ x y, lt (.inl x) (.inr y)) (D : OBDD lt) :
    Nondeterministic.coverNumberFun true (fun a b => D.eval (Sum.elim a b)) Set.univ Set.univ ≤
      D.size := by
  obtain ⟨C, hC⟩ := exists_rectangleCover_of_obdd hXY D
  simpa using hC.coverNumberFun_le

end RectangleCover

/-! ### Pairwise-disjunction fooling-set lower bound -/

/-- The pairwise-disjunction function `⋀ i : Fin n, (x i ∨ y i)`. -/
def andOr (n : ℕ) (x y : Fin n → Bool) : Bool :=
  decide (∀ i : Fin n, (x i || y i) = true)

/-- `andOr n x y = true` iff at every coordinate `i`, at least one of `x i` or `y i` is `true`. -/
theorem andOr_eq_true_iff (n : ℕ) (x y : Fin n → Bool) :
    andOr n x y = true ↔ ∀ i : Fin n, x i = true ∨ y i = true := by
  simp [andOr, Bool.or_eq_true]

/-- The fooling set `M` of models of `andOr n` of Hamming weight `n`, consisting of all
complementary pairs `(x, fun i ↦ !x i)`. -/
def andOrFoolingSet (n : ℕ) : Finset ((Fin n → Bool) × (Fin n → Bool)) :=
  Finset.univ.image fun x : Fin n → Bool => (x, fun i => !x i)

/-- The fooling set `andOrFoolingSet n` has cardinality `2 ^ n`. -/
theorem card_andOrFoolingSet (n : ℕ) : (andOrFoolingSet n).card = 2 ^ n := by
  rw [andOrFoolingSet, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Membership in `andOrFoolingSet n`: `y` is the bitwise negation of `x`. -/
theorem mem_andOrFoolingSet_iff (n : ℕ) (p : (Fin n → Bool) × (Fin n → Bool)) :
    p ∈ andOrFoolingSet n ↔ ∀ i : Fin n, p.2 i = !(p.1 i) := by
  simp only [andOrFoolingSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩ i
    rfl
  · intro h
    exact ⟨p.1, Prod.ext rfl (funext fun i => (h i).symm)⟩

/-- Complementary assignments form a fooling set for `andOr n` with value `true`. -/
theorem isFoolingSet_andOr (n : ℕ) : IsFoolingSet (andOr n) true (andOrFoolingSet n) := by
  refine ⟨?_, ?_⟩
  · intro q hq
    rw [mem_andOrFoolingSet_iff] at hq
    rw [andOr_eq_true_iff]
    intro i
    rw [hq i]
    cases q.1 i <;> simp
  · intro p hp q hq hpq hqp
    rw [mem_andOrFoolingSet_iff] at hp hq
    rw [andOr_eq_true_iff] at hpq hqp
    have h1 : p.1 = q.1 := by
      funext i
      have hi1 := hpq i
      have hi2 := hqp i
      rw [hq i] at hi1
      rw [hp i] at hi2
      cases hp1 : p.1 i <;> cases hq1 : q.1 i <;> simp_all
    exact Prod.ext h1 (funext fun i => by rw [hp i, hq i, h1])

/-- In any `true`-rectangle cover of `andOr n`, no two distinct complementary assignments in
`andOrFoolingSet n` lie in the same rectangle. -/
theorem eq_of_mem_same_rectangle_andOr {n : ℕ} {κ : Type*}
    {C : κ → Set (Fin n → Bool) × Set (Fin n → Bool)}
    (hC : Nondeterministic.IsCover true (fun x y b => andOr n x y = b) Set.univ Set.univ C)
    {p q : (Fin n → Bool) × (Fin n → Bool)}
    (hp : p ∈ andOrFoolingSet n) (hq : q ∈ andOrFoolingSet n)
    {w : κ} (hpw : p.1 ∈ (C w).1 ∧ p.2 ∈ (C w).2) (hqw : q.1 ∈ (C w).1 ∧ q.2 ∈ (C w).2) :
    p = q := by
  have hmono := (Nondeterministic.isCover_fun_iff.mp hC).1
  exact (isFoolingSet_andOr n).2 p hp q hq
    (hmono w p.1 trivial hpw.1 q.2 trivial hqw.2)
    (hmono w q.1 trivial hqw.1 p.2 trivial hpw.2)

/-- **Fooling-set OBDD lower bound**: every OBDD computing `⋀ i : Fin n, (x i ∨ y i)` under a
strict order placing all `x`-variables before all `y`-variables has at least `2 ^ n` nodes. -/
theorem two_pow_le_size_andOr {n : ℕ} {lt : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Prop}
    [Std.Irrefl lt] [IsTrans (Fin n ⊕ Fin n) lt]
    (hXY : ∀ i j : Fin n, lt (.inl i) (.inr j))
    (D : OBDD lt)
    (hD : ∀ (x y : Fin n → Bool), D.eval (Sum.elim x y) = andOr n x y) :
    2 ^ n ≤ D.size := by
  have hcov : Nondeterministic.coverNumberFun true (andOr n) Set.univ Set.univ ≤ D.size := by
    have hfun : (fun x y => D.eval (Sum.elim x y)) = andOr n := funext₂ hD
    rw [← hfun]
    exact coverNumberFun_le_size hXY D
  have hfool : ((andOrFoolingSet n).card : ℕ∞) ≤
      Nondeterministic.coverNumberFun true (andOr n) Set.univ Set.univ :=
    Nondeterministic.card_le_coverNumberFun_of_isFoolingSet (isFoolingSet_andOr n)
      (fun _ _ => ⟨trivial, trivial⟩)
  rw [card_andOrFoolingSet] at hfool
  exact_mod_cast hfool.trans hcov

/-- **Restricted & polarity-flipped OBDD lower bound**: if an OBDD `D` over `V` (with strict order
`lt`) computes `⋀ i : Fin n, (a i ∨ b i)` after fixing variables outside `range x ∪ range y` via
`ρ` and optionally flipping polarities via `flip`, where `x` and `y` are injective and every `x i`
precedes every `y j` in `lt`, then `D` has at least `2 ^ n` nodes. -/
theorem two_pow_le_size_of_restrict_andOr {V : Type*} [DecidableEq V] {lt : V → V → Prop}
    [Std.Irrefl lt] [IsTrans V lt] {n : ℕ}
    (x y : Fin n → V)
    (hXY : ∀ i j : Fin n, lt (x i) (y j))
    (ρ : V → Option Bool) (flip : V → Bool)
    (hρx : ∀ i, ρ (x i) = none) (hρy : ∀ j, ρ (y j) = none)
    (hρother : ∀ v, (∀ i, v ≠ x i) → (∀ j, v ≠ y j) → (ρ v).isSome = true)
    (D : OBDD lt)
    (hD : ∀ (a b : Fin n → Bool),
      D.eval (fun v =>
        let raw :=
          if h : ∃ i, v = x i then a (Classical.choose h)
          else if h' : ∃ j, v = y j then b (Classical.choose h')
          else (ρ v).getD false
        if flip v then !raw else raw) = andOr n a b) :
    2 ^ n ≤ D.size := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using D.one_le_size
  let D₁ : OBDD lt := (D.flipVars flip).restrict ρ
  let embed : Fin n ⊕ Fin n → V := Sum.elim x y
  let lt' : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Prop := fun u w => lt (embed u) (embed w)
  have : Std.Irrefl lt' := ⟨fun u => Std.Irrefl.irrefl (embed u)⟩
  have : IsTrans (Fin n ⊕ Fin n) lt' := ⟨fun _ _ _ h1 h2 => Trans.trans h1 h2⟩
  let inv' : V → Fin n ⊕ Fin n := fun v =>
    if h : ∃ i, v = x i then .inl (Classical.choose h)
    else if h' : ∃ j, v = y j then .inr (Classical.choose h')
    else .inl ⟨0, hn⟩
  have hinv_embed : ∀ v, D₁.queriesVar v → embed (inv' v) = v := by
    intro v hv
    obtain ⟨_, hρv⟩ := (D.flipVars flip).queriesVar_restrict_imp ρ hv
    by_cases hx' : ∃ i, v = x i
    · simp only [inv', hx', dite_true, embed, Sum.elim_inl]
      exact (Classical.choose_spec hx').symm
    · by_cases hy' : ∃ j, v = y j
      · simp only [inv', hx', hy', dite_false, dite_true, embed, Sum.elim_inr]
        exact (Classical.choose_spec hy').symm
      · push Not at hx' hy'
        have hsome := hρother v hx' hy'
        rw [hρv] at hsome
        cases hsome
  let D₂ : OBDD lt' := D₁.renameOnQueries inv' fun u w hu hw huw => by
    change lt (embed (inv' u)) (embed (inv' w))
    rw [hinv_embed u hu, hinv_embed w hw]
    exact huw
  have hD₂ : ∀ a b : Fin n → Bool, D₂.eval (Sum.elim a b) = andOr n a b := by
    intro a b
    rw [eval_renameOnQueries]
    simp only [D₁, eval_restrict, eval_flipVars]
    rw [← hD a b]
    congr 1
    funext v
    by_cases hx' : ∃ i, v = x i
    · have hvx := Classical.choose_spec hx'
      have hρv : ρ v = none := hvx ▸ hρx (Classical.choose hx')
      simp [hx', hρv, inv']
    · by_cases hy' : ∃ j, v = y j
      · have hvy := Classical.choose_spec hy'
        have hρv : ρ v = none := hvy ▸ hρy (Classical.choose hy')
        simp [hx', hy', hρv, inv']
      · push Not at hx' hy'
        have hsome := hρother v hx' hy'
        cases hρv : ρ v with
        | none => rw [hρv] at hsome; cases hsome
        | some c =>
          have hnx : ¬ ∃ i, v = x i := fun ⟨i, hi⟩ => hx' i hi
          have hny : ¬ ∃ j, v = y j := fun ⟨j, hj⟩ => hy' j hj
          simp [hnx, hny]
  have hsz := two_pow_le_size_andOr (lt := lt') (fun i j => hXY i j) D₂ hD₂
  simpa [D₂, D₁] using hsz

end OBDD

end CslibFrontier.BranchingPrograms
