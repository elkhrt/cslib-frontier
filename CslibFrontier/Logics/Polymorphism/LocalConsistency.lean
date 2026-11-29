module

public import CslibFrontier.Logics.Polymorphism
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Local Consistency, `(k, l)`-Minimality, and Inverse-Limit Solvability for CSPs

This module formalizes finite constraint satisfaction instances over arbitrary (possibly infinite)
domains, constraint projections onto finite variable subsets, `(k, l)`-minimality, global
consistency, Kőnig's lemma for finite-level inverse systems, and the solvability of non-trivial
`(2, 3)`-minimal Boolean CSP instances preserved by conjunction, disjunction, or ternary majority.

## Main definitions

* `Constraint`, `CSPInstance`, `Constraint.Satisfies`, `CSPInstance.IsSolution`,
  `CSPInstance.HasSolution`
* `Constraint.ContainsScope`, `Constraint.projTo`, `CSPInstance.IsNontrivial`,
  `CSPInstance.IsKLMinimal`, `CSPInstance.IsKPartialSolution`, `CSPInstance.IsGloballyConsistent`

## Main results

* `koenig_inverse_limit`: every inverse system of finite nonempty types admits a coherent sequence.
* `boolAnd_csp_has_solution`: every non-trivial `(2, 3)`-minimal Boolean CSP preserved by binary
  conjunction has a solution.
* `boolOr_csp_has_solution`: every non-trivial `(2, 3)`-minimal Boolean CSP preserved by binary
  disjunction has a solution.
* `boolMaj3_csp_has_solution`: every non-trivial `(2, 3)`-minimal Boolean CSP preserved by ternary
  majority has a solution.
-/

public section

namespace CslibFrontier.Logics.Polymorphism

universe u v

/-! ### Constraint Satisfaction Instances and `(k, l)`-Minimality -/

/-- A single constraint with an `arity`-tuple variable scope and allowed relation over `A`. -/
structure Constraint (V : Type u) (A : Type v) where
  /-- Arity of the constraint. -/
  arity : ℕ
  /-- Variable scope tuple. -/
  scope : Fin arity → V
  /-- Allowed tuples over `A`. -/
  rel : Set (Fin arity → A)

/-- A finite CSP instance over variables `V` and domain `A`. -/
@[ext]
structure CSPInstance (V : Type u) (A : Type v) where
  /-- Finite list of constraints. -/
  constraints : List (Constraint V A)

/-- Whether an assignment `s : V → A` satisfies a constraint `c`. -/
@[expose] def Constraint.Satisfies {V : Type u} {A : Type v}
    (c : Constraint V A) (s : V → A) : Prop :=
  s ∘ c.scope ∈ c.rel

/-- Whether an assignment `s : V → A` satisfies all constraints of `I`. -/
@[expose] def CSPInstance.IsSolution {V : Type u} {A : Type v}
    (I : CSPInstance V A) (s : V → A) : Prop :=
  ∀ c ∈ I.constraints, c.Satisfies s

/-- Whether a CSP instance `I` has a global solution. -/
@[expose] def CSPInstance.HasSolution {V : Type u} {A : Type v}
    (I : CSPInstance V A) : Prop :=
  ∃ s : V → A, I.IsSolution s

/-- Whether a constraint's scope covers every variable in `W`. -/
def Constraint.ContainsScope {V : Type u} {A : Type v}
    (c : Constraint V A) (W : Finset V) : Prop :=
  ∀ w ∈ W, ∃ i : Fin c.arity, c.scope i = w

/-- Characterization of `Constraint.ContainsScope`. -/
theorem Constraint.containsScope_iff {V : Type u} {A : Type v}
    {c : Constraint V A} {W : Finset V} :
    c.ContainsScope W ↔ ∀ w ∈ W, ∃ i : Fin c.arity, c.scope i = w :=
  Iff.rfl

/-- Projection of a constraint `c` onto a finite variable subset `W`. -/
def Constraint.projTo {V : Type u} {A : Type v}
    (c : Constraint V A) (W : Finset V) : Set (W → A) :=
  { a | ∃ s : V → A, c.Satisfies s ∧ ∀ w : W, s w.1 = a w }

/-- Characterization of membership in `Constraint.projTo`. -/
theorem Constraint.mem_projTo_iff {V : Type u} {A : Type v}
    {c : Constraint V A} {W : Finset V} {a : W → A} :
    a ∈ c.projTo W ↔ ∃ s : V → A, c.Satisfies s ∧ ∀ w : W, s w.1 = a w :=
  Iff.rfl

/-- A CSP instance is non-trivial if every constraint is individually satisfiable. -/
def CSPInstance.IsNontrivial {V : Type u} {A : Type v} (I : CSPInstance V A) : Prop :=
  ∀ c ∈ I.constraints, ∃ s : V → A, c.Satisfies s

/-- Characterization of `CSPInstance.IsNontrivial`. -/
theorem CSPInstance.isNontrivial_iff {V : Type u} {A : Type v} {I : CSPInstance V A} :
    I.IsNontrivial ↔ ∀ c ∈ I.constraints, ∃ s : V → A, c.Satisfies s :=
  Iff.rfl

/-- A CSP instance is `(k, l)`-minimal if every subset of size `≤ l` is covered by some constraint
and all constraints covering a subset of size `≤ k` agree in projection onto it. -/
def CSPInstance.IsKLMinimal {V : Type u} {A : Type v}
    (k l : ℕ) (I : CSPInstance V A) : Prop :=
  0 < k ∧ k ≤ l ∧
  (∀ W : Finset V, W.card ≤ l → ∃ c ∈ I.constraints, c.ContainsScope W) ∧
  (∀ W : Finset V, W.card ≤ k → ∀ c₁ ∈ I.constraints, ∀ c₂ ∈ I.constraints,
    c₁.ContainsScope W → c₂.ContainsScope W → c₁.projTo W = c₂.projTo W)

/-- Characterization of `CSPInstance.IsKLMinimal`. -/
theorem CSPInstance.isKLMinimal_iff {V : Type u} {A : Type v}
    {k l : ℕ} {I : CSPInstance V A} :
    I.IsKLMinimal k l ↔
      0 < k ∧ k ≤ l ∧
      (∀ W : Finset V, W.card ≤ l → ∃ c ∈ I.constraints, c.ContainsScope W) ∧
      (∀ W : Finset V, W.card ≤ k → ∀ c₁ ∈ I.constraints, ∀ c₂ ∈ I.constraints,
        c₁.ContainsScope W → c₂.ContainsScope W → c₁.projTo W = c₂.projTo W) :=
  Iff.rfl

/-- A partial assignment `a : W → A` is a `k`-partial solution to `I` if every restriction to a
subset `U ⊆ W` of size `≤ k` lies in every constraint's projection onto `U`. -/
def CSPInstance.IsKPartialSolution {V : Type u} {A : Type v}
    (k : ℕ) (I : CSPInstance V A) (W : Finset V) (a : W → A) : Prop :=
  ∀ (U : Finset V) (hU : U ⊆ W), U.card ≤ k →
    ∀ c ∈ I.constraints, (fun u : U => a ⟨u.1, hU u.2⟩) ∈ c.projTo U

/-- A CSP instance `I` is globally `k`-consistent if every `k`-partial solution extends to a global
solution. -/
def CSPInstance.IsGloballyConsistent {V : Type u} {A : Type v}
    (k : ℕ) (I : CSPInstance V A) : Prop :=
  ∀ (W : Finset V) (a : W → A), I.IsKPartialSolution k W a →
    ∃ s : V → A, I.IsSolution s ∧ ∀ w : W, s w.1 = a w

/-! ### Kőnig's Lemma for Finite-Level Inverse Systems -/

private def iterProj {T : ℕ → Type u} (π : ∀ n, T (n + 1) → T n) :
    ∀ {n m : ℕ}, n ≤ m → T m → T n
  | n, m, h, y =>
    if heq : n = m then heq ▸ y
    else
      have hlt : n < m := lt_of_le_of_ne h heq
      match m, hlt, y with
      | m' + 1, hlt, y => iterProj π (Nat.le_of_lt_succ hlt) (π m' y)

private theorem iterProj_self {T : ℕ → Type u} (π : ∀ n, T (n + 1) → T n)
    (n : ℕ) (x : T n) : iterProj π (le_refl n) x = x := by
  simp [iterProj]

private theorem iterProj_succ {T : ℕ → Type u} (π : ∀ n, T (n + 1) → T n)
    {n m : ℕ} (h : n ≤ m) (y : T (m + 1)) :
    iterProj π (Nat.le_succ_of_le h) y = iterProj π h (π m y) := by
  have hne : n ≠ m + 1 := by omega
  conv_lhs => unfold iterProj
  simp [hne]

private theorem iterProj_step {T : ℕ → Type u} (π : ∀ n, T (n + 1) → T n)
    {n m : ℕ} (h : n + 1 ≤ m) (y : T m) :
    π n (iterProj π h y) = iterProj π (Nat.le_of_succ_le h) y := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hEq : n + 1 = m + 1
    · have hnm : n = m := by omega
      subst hnm
      rw [iterProj_self, iterProj_succ π (le_refl n), iterProj_self]
    · have hle : n + 1 ≤ m := by omega
      rw [iterProj_succ π hle, ih hle, iterProj_succ π (Nat.le_of_succ_le hle)]

private theorem iterProj_comp {T : ℕ → Type u} (π : ∀ n, T (n + 1) → T n)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (w : T c) :
    iterProj π hab (iterProj π hbc w) = iterProj π (le_trans hab hbc) w := by
  induction c with
  | zero =>
    have hb0 : b = 0 := Nat.le_zero.mp hbc
    have ha0 : a = 0 := Nat.le_zero.mp (le_trans hab hbc)
    subst ha0 hb0
    simp [iterProj_self]
  | succ c ihc =>
    by_cases hEq : b = c + 1
    · subst hEq
      simp [iterProj_self]
    · have hbc' : b ≤ c := by omega
      rw [iterProj_succ π hbc', ihc hbc' (π c w), iterProj_succ π (le_trans hab hbc')]

/-- Kőnig's lemma for inverse systems of finite nonempty types. -/
theorem koenig_inverse_limit {T : ℕ → Type u}
    (hfin : ∀ n, Finite (T n)) (hne : ∀ n, Nonempty (T n))
    (π : ∀ n, T (n + 1) → T n) :
    ∃ seq : ∀ n, T n, ∀ n, π n (seq (n + 1)) = seq n := by
  classical
  let HasAllExt : ∀ n, T n → Prop := fun n x =>
    ∀ m, (h : n ≤ m) → ∃ y : T m, iterProj π h y = x
  have h0 : ∃ x : T 0, HasAllExt 0 x := by
    by_contra hall
    have hall' : ∀ x : T 0, ∃ m, ∀ y : T m, iterProj π (Nat.zero_le m) y ≠ x := by
      intro x
      have hx : ¬ HasAllExt 0 x := fun h => hall ⟨x, h⟩
      dsimp only [HasAllExt] at hx
      push Not at hx
      obtain ⟨m, _, hm⟩ := hx
      exact ⟨m, hm⟩
    have : Fintype (T 0) := Fintype.ofFinite (T 0)
    choose M hM using hall'
    let B : ℕ := Finset.univ.sup M
    obtain ⟨y⟩ := hne B
    let x₀ : T 0 := iterProj π (Nat.zero_le B) y
    have hle : M x₀ ≤ B := Finset.le_sup (Finset.mem_univ x₀)
    exact hM x₀ (iterProj π hle y) (iterProj_comp π (Nat.zero_le (M x₀)) hle y)
  have hstep : ∀ n (x : T n), HasAllExt n x →
      ∃ z : T (n + 1), π n z = x ∧ HasAllExt (n + 1) z := by
    intro n x hx
    by_contra hno
    have hno' : ∀ z : T (n + 1), π n z = x →
        ∃ m, ∃ h : n + 1 ≤ m, ∀ y : T m, iterProj π h y ≠ z := by
      intro z hz
      have hnot : ¬ HasAllExt (n + 1) z := fun h => hno ⟨z, hz, h⟩
      dsimp only [HasAllExt] at hnot
      push Not at hnot
      exact hnot
    have : Fintype (T (n + 1)) := Fintype.ofFinite (T (n + 1))
    let S : Finset (T (n + 1)) := Finset.univ.filter (fun z => π n z = x)
    let M : T (n + 1) → ℕ := fun z =>
      if hz : π n z = x then (hno' z hz).choose else n + 1
    let B : ℕ := max (n + 1) (S.sup M)
    obtain ⟨y, hy⟩ := hx B (by omega)
    let z : T (n + 1) := iterProj π (le_max_left (n + 1) (S.sup M)) y
    have hz : π n z = x := by
      have h1 := iterProj_step π (le_max_left (n + 1) (S.sup M)) y
      simpa [z, hy] using h1
    have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩
    have hMz : M z ≤ B := le_trans (Finset.le_sup hzS) (le_max_right _ _)
    have hMz_eq : M z = (hno' z hz).choose := by simp [M, hz]
    have hMz_ge : n + 1 ≤ (hno' z hz).choose := (hno' z hz).choose_spec.choose
    have hMz_fail : ∀ y' : T (hno' z hz).choose, iterProj π hMz_ge y' ≠ z :=
      (hno' z hz).choose_spec.choose_spec
    have hMz_le : (hno' z hz).choose ≤ B := hMz_eq ▸ hMz
    exact hMz_fail (iterProj π hMz_le y) (iterProj_comp π hMz_ge hMz_le y)
  let build : ∀ n, { x : T n // HasAllExt n x } :=
    Nat.rec ⟨h0.choose, h0.choose_spec⟩ fun n cur =>
      ⟨(hstep n cur.1 cur.2).choose, (hstep n cur.1 cur.2).choose_spec.2⟩
  refine ⟨fun n => (build n).1, fun n => ?_⟩
  exact (hstep n (build n).1 (build n).2).choose_spec.1

/-! ### Solvability of `(2, 3)`-Minimal Boolean CSPs Under Conjunction, Disjunction, and Majority -/

/-- Every non-trivial `(2, 3)`-minimal Boolean CSP whose constraints are all preserved by binary
conjunction has a solution. -/
theorem boolAnd_csp_has_solution {V : Type u} [Finite V] (I : CSPInstance V Bool)
    (hmin : I.IsKLMinimal 2 3) (hnt : I.IsNontrivial)
    (hand : ∀ c ∈ I.constraints,
      Cslib.Logic.IsPolymorphism (fun t : Fin 2 → Bool => t 0 && t 1) c.rel) :
    I.HasSolution := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hm := CSPInstance.isKLMinimal_iff.mp hmin
  let AllowsFalse (v : V) : Prop :=
    ∃ c ∈ I.constraints, c.ContainsScope {v} ∧ ∃ t : V → Bool, c.Satisfies t ∧ t v = false
  let s : V → Bool := fun v => !decide (AllowsFalse v)
  refine ⟨s, fun c hc => ?_⟩
  obtain ⟨t₀, ht₀⟩ := CSPInstance.isNontrivial_iff.mp hnt c hc
  have hex : ∀ i : Fin c.arity, s (c.scope i) = false →
      ∃ t : V → Bool, c.Satisfies t ∧ t (c.scope i) = false := by
    intro i hi
    have haf : AllowsFalse (c.scope i) := by
      by_contra h
      have : s (c.scope i) = true := by simp [s, h]
      rw [this] at hi; cases hi
    obtain ⟨c₁, hc₁, hcov₁, t₁, ht₁, ht₁i⟩ := haf
    have hcov_c : c.ContainsScope {c.scope i} :=
      Constraint.containsScope_iff.mpr fun w hw => ⟨i, (Finset.mem_singleton.mp hw).symm⟩
    have hproj := hm.2.2.2 {c.scope i} (by simp) c hc c₁ hc₁ hcov_c hcov₁
    have hmem : (fun _ : ({c.scope i} : Finset V) => false) ∈ c₁.projTo {c.scope i} :=
      Constraint.mem_projTo_iff.mpr ⟨t₁, ht₁, fun w => by
        rw [Finset.mem_singleton.mp w.2]; exact ht₁i⟩
    rw [← hproj] at hmem
    obtain ⟨t, ht, hti⟩ := Constraint.mem_projTo_iff.mp hmem
    exact ⟨t, ht, hti ⟨c.scope i, Finset.mem_singleton_self _⟩⟩
  have hbuild : ∀ S : Finset (Fin c.arity),
      ∃ t : V → Bool, c.Satisfies t ∧ ∀ i ∈ S, t (c.scope i) = s (c.scope i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨t₀, ht₀, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert i S' _ ih =>
      obtain ⟨t, ht, hts⟩ := ih
      by_cases hsi : s (c.scope i) = false
      · obtain ⟨t₁, ht₁, ht₁i⟩ := hex i hsi
        let t' : V → Bool := fun v => t v && t₁ v
        have ht' : c.Satisfies t' := by
          have hp := hand c hc ![t ∘ c.scope, t₁ ∘ c.scope] (fun j => by
            fin_cases j <;> assumption)
          have hEq : (fun p : Fin c.arity =>
              (![t ∘ c.scope, t₁ ∘ c.scope] 0 p) && (![t ∘ c.scope, t₁ ∘ c.scope] 1 p)) =
              t' ∘ c.scope := by
            funext p; rfl
          rwa [hEq] at hp
        refine ⟨t', ht', fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · simp [t', ht₁i, hsi]
        · have htj := hts j hj'
          by_cases hsj : s (c.scope j) = false
          · simp [t', htj, hsj]
          · have hsj' : s (c.scope j) = true := Bool.eq_true_of_not_eq_false hsj
            have hnot : ¬ AllowsFalse (c.scope j) := by
              intro h; have : s (c.scope j) = false := by simp [s, h]
              rw [this] at hsj'; cases hsj'
            have ht₁j : t₁ (c.scope j) = true := by
              by_contra hf
              have hcov_j : c.ContainsScope {c.scope j} :=
                Constraint.containsScope_iff.mpr fun w hw => ⟨j, (Finset.mem_singleton.mp hw).symm⟩
              exact hnot ⟨c, hc, hcov_j, t₁, ht₁, Bool.eq_false_of_not_eq_true hf⟩
            simp [t', htj, hsj', ht₁j]
      · have hsi' : s (c.scope i) = true := Bool.eq_true_of_not_eq_false hsi
        have hnot : ¬ AllowsFalse (c.scope i) := by
          intro h; have : s (c.scope i) = false := by simp [s, h]
          rw [this] at hsi'; cases hsi'
        have hti : t (c.scope i) = true := by
          by_contra hf
          have hcov_i : c.ContainsScope {c.scope i} :=
            Constraint.containsScope_iff.mpr fun w hw => ⟨i, (Finset.mem_singleton.mp hw).symm⟩
          exact hnot ⟨c, hc, hcov_i, t, ht, Bool.eq_false_of_not_eq_true hf⟩
        refine ⟨t, ht, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · rw [hti, hsi']
        · exact hts j hj'
  obtain ⟨t, ht, hts⟩ := hbuild Finset.univ
  have hEq : s ∘ c.scope = t ∘ c.scope := funext fun i => (hts i (Finset.mem_univ i)).symm
  change s ∘ c.scope ∈ c.rel
  rwa [hEq]

/-- Every non-trivial `(2, 3)`-minimal Boolean CSP whose constraints are all preserved by binary
disjunction has a solution. -/
theorem boolOr_csp_has_solution {V : Type u} [Finite V] (I : CSPInstance V Bool)
    (hmin : I.IsKLMinimal 2 3) (hnt : I.IsNontrivial)
    (hor : ∀ c ∈ I.constraints,
      Cslib.Logic.IsPolymorphism (fun t : Fin 2 → Bool => t 0 || t 1) c.rel) :
    I.HasSolution := by
  classical
  let negC (c : Constraint V Bool) : Constraint V Bool :=
    ⟨c.arity, c.scope, { t | (fun i => !(t i)) ∈ c.rel }⟩
  let Ineg : CSPInstance V Bool := ⟨I.constraints.map negC⟩
  have hmin_neg : Ineg.IsKLMinimal 2 3 := by
    have hm := CSPInstance.isKLMinimal_iff.mp hmin
    refine CSPInstance.isKLMinimal_iff.mpr ⟨hm.1, hm.2.1, fun W hW => ?_,
      fun W hW c₁' hc₁' c₂' hc₂' h1 h2 => ?_⟩
    · obtain ⟨c, hc, hcov⟩ := hm.2.2.1 W hW
      exact ⟨negC c, List.mem_map_of_mem hc,
        Constraint.containsScope_iff.mpr fun w hw => Constraint.containsScope_iff.mp hcov w hw⟩
    · obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.mp hc₁'
      obtain ⟨c₂, hc₂, rfl⟩ := List.mem_map.mp hc₂'
      have hproj := hm.2.2.2 W hW c₁ hc₁ c₂ hc₂
        (Constraint.containsScope_iff.mpr fun w hw => Constraint.containsScope_iff.mp h1 w hw)
        (Constraint.containsScope_iff.mpr fun w hw => Constraint.containsScope_iff.mp h2 w hw)
      ext a
      simp only [Constraint.mem_projTo_iff]
      constructor
      · rintro ⟨s, hs, hsa⟩
        have hm1 : (fun w : W => !(a w)) ∈ c₁.projTo W :=
          Constraint.mem_projTo_iff.mpr ⟨fun v => !(s v), hs, fun w => congrArg (!·) (hsa w)⟩
        rw [hproj] at hm1
        obtain ⟨s₂, hs₂, hs₂a⟩ := Constraint.mem_projTo_iff.mp hm1
        refine ⟨fun v => !(s₂ v), ?_, fun w => by simp [hs₂a w]⟩
        have hEq : (fun i => !(!(s₂ (c₂.scope i)))) = s₂ ∘ c₂.scope := by funext i; simp
        change (fun i => !(!(s₂ (c₂.scope i)))) ∈ c₂.rel
        rw [hEq]; exact hs₂
      · rintro ⟨s, hs, hsa⟩
        have hm2 : (fun w : W => !(a w)) ∈ c₂.projTo W :=
          Constraint.mem_projTo_iff.mpr ⟨fun v => !(s v), hs, fun w => congrArg (!·) (hsa w)⟩
        rw [← hproj] at hm2
        obtain ⟨s₁, hs₁, hs₁a⟩ := Constraint.mem_projTo_iff.mp hm2
        refine ⟨fun v => !(s₁ v), ?_, fun w => by simp [hs₁a w]⟩
        have hEq : (fun i => !(!(s₁ (c₁.scope i)))) = s₁ ∘ c₁.scope := by funext i; simp
        change (fun i => !(!(s₁ (c₁.scope i)))) ∈ c₁.rel
        rw [hEq]; exact hs₁
  have hnt_neg : Ineg.IsNontrivial := by
    refine CSPInstance.isNontrivial_iff.mpr fun c' hc' => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨s, hs⟩ := CSPInstance.isNontrivial_iff.mp hnt c hc
    refine ⟨fun v => !(s v), ?_⟩
    have hEq : (fun i => !(!(s (c.scope i)))) = s ∘ c.scope := by funext i; simp
    change (fun i => !(!(s (c.scope i)))) ∈ c.rel
    rw [hEq]; exact hs
  have hand_neg : ∀ c' ∈ Ineg.constraints,
      Cslib.Logic.IsPolymorphism (fun t : Fin 2 → Bool => t 0 && t 1) c'.rel := by
    intro c' hc'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    intro M hM
    have h1 := hor c hc (fun j i => !(M j i)) hM
    have hEq : (fun i => !(M 0 i && M 1 i)) = (fun i => (!(M 0 i)) || (!(M 1 i))) := by
      funext i; simp
    change (fun i => !(M 0 i && M 1 i)) ∈ c.rel
    rwa [hEq]
  obtain ⟨s, hs⟩ := boolAnd_csp_has_solution Ineg hmin_neg hnt_neg hand_neg
  exact ⟨fun v => !(s v), fun c hc => hs (negC c) (List.mem_map_of_mem hc)⟩

/-- Every non-trivial `(2, 3)`-minimal Boolean CSP whose constraints are all preserved by ternary
majority has a solution. -/
theorem boolMaj3_csp_has_solution {V : Type u} [Finite V] (I : CSPInstance V Bool)
    (hmin : I.IsKLMinimal 2 3) (hnt : I.IsNontrivial)
    (hmaj : ∀ c ∈ I.constraints,
      Cslib.Logic.IsPolymorphism (fun t : Fin 3 → Bool => if t 0 = t 1 then t 0 else t 2) c.rel) :
    I.HasSolution := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hm := CSPInstance.isKLMinimal_iff.mp hmin
  let maj : (Fin 3 → Bool) → Bool := fun t => if t 0 = t 1 then t 0 else t 2
  let Is2Cons (W : Finset V) (a : W → Bool) : Prop :=
    ∀ (u v : W) (c : Constraint V Bool), c ∈ I.constraints →
      c.ContainsScope {u.1, v.1} →
      ∃ s : V → Bool, c.Satisfies s ∧ s u.1 = a u ∧ s v.1 = a v
  have hlift : ∀ (W : Finset V) (a : W → Bool), Is2Cons W a →
      ∀ (U : Finset V) (hU : U ⊆ W) (c : Constraint V Bool), c ∈ I.constraints →
      ∃ s : V → Bool, c.Satisfies s ∧ ∀ u : U, s u.1 = a ⟨u.1, hU u.2⟩ := by
    intro W a h2 U
    induction U using Finset.strongInduction with
    | H U ih =>
      intro hU c hc
      by_cases hle2 : U.card ≤ 2
      · by_cases h0 : U.card = 0
        · obtain ⟨s, hs⟩ := CSPInstance.isNontrivial_iff.mp hnt c hc
          have hUe : U = ∅ := Finset.card_eq_zero.mp h0
          exact ⟨s, hs, fun u => (Finset.notMem_empty u.1 (hUe ▸ u.2)).elim⟩
        · let U' : Finset V := U.filter (fun w => ∃ i : Fin c.arity, c.scope i = w)
          have hU'sub : U' ⊆ U := Finset.filter_subset _ U
          have hU'card : U'.card ≤ 2 := le_trans (Finset.card_le_card hU'sub) hle2
          have hcov_ex : ∃ s : V → Bool, c.Satisfies s ∧
              ∀ (w : V) (hw : w ∈ U'), s w = a ⟨w, hU (hU'sub hw)⟩ := by
            by_cases hU'0 : U'.card = 0
            · obtain ⟨s, hs⟩ := CSPInstance.isNontrivial_iff.mp hnt c hc
              have hU'e : U' = ∅ := Finset.card_eq_zero.mp hU'0
              exact ⟨s, hs, fun w hw => (Finset.notMem_empty w (hU'e ▸ hw)).elim⟩
            · obtain ⟨u', hu'⟩ := Finset.card_pos.mp (by omega : 0 < U'.card)
              have hex_v' : ∃ v' ∈ U', U' = {u', v'} := by
                by_cases h1 : U'.card = 1
                · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
                  have hux : u' = x := by rw [hx] at hu'; exact Finset.mem_singleton.mp hu'
                  subst hux; exact ⟨u', hu', by simp [hx]⟩
                · obtain ⟨x, y, _, hEq⟩ := Finset.card_eq_two.mp (by omega : U'.card = 2)
                  rw [hEq] at hu'
                  rcases Finset.mem_insert.mp hu' with rfl | hy
                  · exact ⟨y, by simp [hEq], hEq⟩
                  · rw [Finset.mem_singleton.mp hy]
                    exact ⟨x, by simp [hEq], by rw [hEq]; ext z; simp [or_comm]⟩
              obtain ⟨v', hv', hU'eq⟩ := hex_v'
              have hcov2 : c.ContainsScope {u', v'} :=
                Constraint.containsScope_iff.mpr fun w hw => by
                  rw [← hU'eq] at hw; exact (Finset.mem_filter.mp hw).2
              obtain ⟨s, hs, hsu, hsv⟩ := h2 ⟨u', hU (hU'sub hu')⟩ ⟨v', hU (hU'sub hv')⟩ c hc hcov2
              refine ⟨s, hs, fun w hw => ?_⟩
              rw [hU'eq] at hw
              rcases Finset.mem_insert.mp hw with rfl | hw'
              · exact hsu
              · have hweq := Finset.mem_singleton.mp hw'; subst hweq; exact hsv
          obtain ⟨s, hs, hsU'⟩ := hcov_ex
          let s' : V → Bool := fun w =>
            if hw : w ∈ U' then s w
            else if hwU : w ∈ U then a ⟨w, hU hwU⟩ else s w
          refine ⟨s', ?_, fun w => ?_⟩
          · have hEq : s' ∘ c.scope = s ∘ c.scope := by
              funext i
              change s' (c.scope i) = s (c.scope i)
              dsimp only [s']
              by_cases h1 : c.scope i ∈ U'
              · simp [h1]
              · have h2 : c.scope i ∉ U := fun hUmem =>
                  h1 (Finset.mem_filter.mpr ⟨hUmem, ⟨i, rfl⟩⟩)
                simp [h1, h2]
            change s' ∘ c.scope ∈ c.rel
            rwa [hEq]
          · dsimp only [s']
            by_cases h1 : w.1 ∈ U'
            · simp [h1, hsU' w.1 h1]
            · simp [h1, w.2]
      · push Not at hle2
        obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
        obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp
          (by have := Finset.card_erase_of_mem hu₁; omega : 0 < (U.erase u₁).card)
        obtain ⟨u₃, hu₃⟩ := Finset.card_pos.mp
          (by have h1 := Finset.card_erase_of_mem hu₁
              have h2 := Finset.card_erase_of_mem hu₂; omega : 0 < ((U.erase u₁).erase u₂).card)
        have h12 : u₂ ≠ u₁ := (Finset.mem_erase.mp hu₂).1
        have hu₂U : u₂ ∈ U := (Finset.mem_erase.mp hu₂).2
        have h32 : u₃ ≠ u₂ := (Finset.mem_erase.mp hu₃).1
        have h31 : u₃ ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hu₃).2).1
        have hu₃U : u₃ ∈ U := (Finset.mem_erase.mp (Finset.mem_erase.mp hu₃).2).2
        obtain ⟨s₁, hs₁, ha₁⟩ := ih (U.erase u₁) (Finset.erase_ssubset hu₁)
          ((Finset.erase_subset u₁ U).trans hU) c hc
        obtain ⟨s₂, hs₂, ha₂⟩ := ih (U.erase u₂) (Finset.erase_ssubset hu₂U)
          ((Finset.erase_subset u₂ U).trans hU) c hc
        obtain ⟨s₃, hs₃, ha₃⟩ := ih (U.erase u₃) (Finset.erase_ssubset hu₃U)
          ((Finset.erase_subset u₃ U).trans hU) c hc
        let s : V → Bool := fun v => maj ![s₁ v, s₂ v, s₃ v]
        have hs : c.Satisfies s := by
          have hp := hmaj c hc ![s₁ ∘ c.scope, s₂ ∘ c.scope, s₃ ∘ c.scope]
            (fun j => by fin_cases j <;> assumption)
          have hEq : (fun i =>
              maj (fun j => ![s₁ ∘ c.scope, s₂ ∘ c.scope, s₃ ∘ c.scope] j i)) = s ∘ c.scope := rfl
          rwa [hEq] at hp
        refine ⟨s, hs, fun u => ?_⟩
        by_cases h1 : u.1 = u₁
        · have h2 := ha₂ ⟨u.1, Finset.mem_erase.mpr ⟨h1 ▸ h12.symm, u.2⟩⟩
          have h3 := ha₃ ⟨u.1, Finset.mem_erase.mpr ⟨h1 ▸ h31.symm, u.2⟩⟩
          dsimp only [s, maj]
          rw [h2, h3]; split_ifs with h <;> simp_all
        · by_cases h2 : u.1 = u₂
          · have h1' := ha₁ ⟨u.1, Finset.mem_erase.mpr ⟨h1, u.2⟩⟩
            have h3 := ha₃ ⟨u.1, Finset.mem_erase.mpr ⟨h2 ▸ h32.symm, u.2⟩⟩
            dsimp only [s, maj]
            rw [h1', h3]; split_ifs with h <;> simp_all
          · have h1' := ha₁ ⟨u.1, Finset.mem_erase.mpr ⟨h1, u.2⟩⟩
            have h2' := ha₂ ⟨u.1, Finset.mem_erase.mpr ⟨h2, u.2⟩⟩
            dsimp only [s, maj]
            rw [h1', h2']; simp
  have hext : ∀ W : Finset V, ∃ a : W → Bool, Is2Cons W a := by
    intro W
    induction W using Finset.induction_on with
    | empty => exact ⟨fun u => (Finset.notMem_empty u.1 u.2).elim,
        fun u => (Finset.notMem_empty u.1 u.2).elim⟩
    | @insert x W' hx ih =>
      obtain ⟨a, ha⟩ := ih
      let extA (b : Bool) : { u : V // u ∈ insert x W' } → Bool := fun u =>
        if h : u.1 = x then b else a ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left h⟩
      by_cases hW'e : W' = ∅
      · subst hW'e
        obtain ⟨c₀, hc₀, hcov₀⟩ := hm.2.2.1 {x} (by simp)
        obtain ⟨s₀, hs₀⟩ := CSPInstance.isNontrivial_iff.mp hnt c₀ hc₀
        refine ⟨extA (s₀ x), fun u v c hc hcov => ?_⟩
        have hux : u.1 = x := Finset.mem_singleton.mp u.2
        have hvx : v.1 = x := Finset.mem_singleton.mp v.2
        have hcov1 : c.ContainsScope {x} := by rw [hux, hvx] at hcov; simpa using hcov
        have hproj := hm.2.2.2 {x} (by simp) c hc c₀ hc₀ hcov1 hcov₀
        have hmem : (fun _ : ({x} : Finset V) => s₀ x) ∈ c₀.projTo {x} :=
          Constraint.mem_projTo_iff.mpr ⟨s₀, hs₀, fun w => by rw [Finset.mem_singleton.mp w.2]⟩
        rw [← hproj] at hmem
        obtain ⟨s, hs, hsx⟩ := Constraint.mem_projTo_iff.mp hmem
        have hsx' : s x = s₀ x := hsx ⟨x, Finset.mem_singleton_self x⟩
        exact ⟨s, hs, by simp [extA, hux, hsx'], by simp [extA, hvx, hsx']⟩
      · obtain ⟨w₀, hw₀⟩ := Finset.nonempty_iff_ne_empty.mpr hW'e
        have hbad_pair' : ∀ b : Bool, ¬ Is2Cons (insert x W') (extA b) →
            ∃ u : W', ∀ c ∈ I.constraints, c.ContainsScope {u.1, x} →
              ∀ s : V → Bool, c.Satisfies s → s u.1 = a u → s x ≠ b := by
          intro b hnot
          dsimp only [Is2Cons] at hnot
          push Not at hnot
          obtain ⟨u, v, c, hc, hcov, hfail⟩ := hnot
          by_cases hux : u.1 = x
          · by_cases hvx : v.1 = x
            · refine ⟨⟨w₀, hw₀⟩, fun c' hc' hcov' s hs _ hsb => ?_⟩
              have hcov1 : c.ContainsScope {x} := by rw [hux, hvx] at hcov; simpa using hcov
              have hcov1' : c'.ContainsScope {x} := Constraint.containsScope_iff.mpr fun w hw =>
                Constraint.containsScope_iff.mp hcov' w (by rw [Finset.mem_singleton.mp hw]; simp)
              have hproj := hm.2.2.2 {x} (by simp) c hc c' hc' hcov1 hcov1'
              have hmem : (fun _ : ({x} : Finset V) => b) ∈ c'.projTo {x} :=
                Constraint.mem_projTo_iff.mpr ⟨s, hs, fun w => by
                  rw [Finset.mem_singleton.mp w.2]; exact hsb⟩
              rw [← hproj] at hmem
              obtain ⟨s₀, hs₀, hs₀x⟩ := Constraint.mem_projTo_iff.mp hmem
              have h1 : s₀ x = b := hs₀x ⟨x, Finset.mem_singleton_self x⟩
              exact hfail s₀ hs₀ (by simp [extA, hux, h1]) (by simp [extA, hvx, h1])
            · have hvW : v.1 ∈ W' := (Finset.mem_insert.mp v.2).resolve_left hvx
              refine ⟨⟨v.1, hvW⟩, fun c' hc' hcov' s hs hsw hsb => ?_⟩
              have hcov_swap : c.ContainsScope {v.1, x} := by
                rw [hux] at hcov; convert hcov using 1; ext z; simp [or_comm]
              have hproj := hm.2.2.2 {v.1, x} Finset.card_le_two c hc c' hc' hcov_swap hcov'
              have hmem : (fun w : ({v.1, x} : Finset V) =>
                  if w.1 = v.1 then a ⟨v.1, hvW⟩ else b) ∈ c'.projTo {v.1, x} :=
                Constraint.mem_projTo_iff.mpr ⟨s, hs, fun w => by
                  rcases Finset.mem_insert.mp w.2 with hw | hw
                  · simp [hw, hsw]
                  · rw [Finset.mem_singleton.mp hw]; simp [Ne.symm hvx, hsb]⟩
              rw [← hproj] at hmem
              obtain ⟨s₀, hs₀, hs₀w⟩ := Constraint.mem_projTo_iff.mp hmem
              have hs₀x : s₀ x = b := by
                have h1 := hs₀w ⟨x, by simp⟩; simpa [Ne.symm hvx] using h1
              have hs₀v : s₀ v.1 = a ⟨v.1, hvW⟩ := by
                have h1 := hs₀w ⟨v.1, by simp⟩; simpa using h1
              exact hfail s₀ hs₀ (by simp [extA, hux, hs₀x]) (by simp [extA, hvx, hs₀v])
          · by_cases hvx : v.1 = x
            · have huW : u.1 ∈ W' := (Finset.mem_insert.mp u.2).resolve_left hux
              refine ⟨⟨u.1, huW⟩, fun c' hc' hcov' s hs hsw hsb => ?_⟩
              have hcov_eq : c.ContainsScope {u.1, x} := by rwa [hvx] at hcov
              have hproj := hm.2.2.2 {u.1, x} Finset.card_le_two c hc c' hc' hcov_eq hcov'
              have hmem : (fun w : ({u.1, x} : Finset V) =>
                  if w.1 = u.1 then a ⟨u.1, huW⟩ else b) ∈ c'.projTo {u.1, x} :=
                Constraint.mem_projTo_iff.mpr ⟨s, hs, fun w => by
                  rcases Finset.mem_insert.mp w.2 with hw | hw
                  · simp [hw, hsw]
                  · rw [Finset.mem_singleton.mp hw]; simp [Ne.symm hux, hsb]⟩
              rw [← hproj] at hmem
              obtain ⟨s₀, hs₀, hs₀w⟩ := Constraint.mem_projTo_iff.mp hmem
              have hs₀x : s₀ x = b := by
                have h1 := hs₀w ⟨x, by simp⟩; simpa [Ne.symm hux] using h1
              have hs₀u : s₀ u.1 = a ⟨u.1, huW⟩ := by
                have h1 := hs₀w ⟨u.1, by simp⟩; simpa using h1
              exact hfail s₀ hs₀ (by simp [extA, hux, hs₀u]) (by simp [extA, hvx, hs₀x])
            · exfalso
              have huW : u.1 ∈ W' := (Finset.mem_insert.mp u.2).resolve_left hux
              have hvW : v.1 ∈ W' := (Finset.mem_insert.mp v.2).resolve_left hvx
              obtain ⟨s, hs, hsu, hsv⟩ := ha ⟨u.1, huW⟩ ⟨v.1, hvW⟩ c hc hcov
              exact hfail s hs (by simp [extA, hux, hsu]) (by simp [extA, hvx, hsv])
        by_cases ht : Is2Cons (insert x W') (extA true)
        · exact ⟨extA true, ht⟩
        · by_cases hf : Is2Cons (insert x W') (extA false)
          · exact ⟨extA false, hf⟩
          · exfalso
            obtain ⟨u₁, hu₁⟩ := hbad_pair' true ht
            obtain ⟨u₂, hu₂⟩ := hbad_pair' false hf
            let T : Finset V := {u₁.1, u₂.1, x}
            have hTcard : T.card ≤ 3 :=
              le_trans (Finset.card_insert_le u₁.1 {u₂.1, x})
                (Nat.add_le_add_right Finset.card_le_two 1)
            obtain ⟨c, hc, hcov⟩ := hm.2.2.1 T hTcard
            have hcov12 : c.ContainsScope {u₁.1, u₂.1} :=
              Constraint.containsScope_iff.mpr fun w hw =>
                Constraint.containsScope_iff.mp hcov w (by
                  rcases Finset.mem_insert.mp hw with rfl | hw'
                  · simp [T]
                  · rw [Finset.mem_singleton.mp hw']; simp [T])
            have hcov1x : c.ContainsScope {u₁.1, x} := Constraint.containsScope_iff.mpr fun w hw =>
              Constraint.containsScope_iff.mp hcov w (by
                rcases Finset.mem_insert.mp hw with rfl | hw'
                · simp [T]
                · rw [Finset.mem_singleton.mp hw']; simp [T])
            have hcov2x : c.ContainsScope {u₂.1, x} := Constraint.containsScope_iff.mpr fun w hw =>
              Constraint.containsScope_iff.mp hcov w (by
                rcases Finset.mem_insert.mp hw with rfl | hw'
                · simp [T]
                · rw [Finset.mem_singleton.mp hw']; simp [T])
            obtain ⟨s, hs, hs1, hs2⟩ := ha u₁ u₂ c hc hcov12
            cases hsx : s x
            · exact hu₂ c hc hcov2x s hs hs2 hsx
            · exact hu₁ c hc hcov1x s hs hs1 hsx
  obtain ⟨a, ha⟩ := hext Finset.univ
  refine ⟨fun v => a ⟨v, Finset.mem_univ v⟩, fun c hc => ?_⟩
  obtain ⟨s, hs, hsa⟩ := hlift Finset.univ a ha Finset.univ (Finset.Subset.refl _) c hc
  have hEq : (fun v => a ⟨v, Finset.mem_univ v⟩) ∘ c.scope = s ∘ c.scope :=
    funext fun i => (hsa ⟨c.scope i, Finset.mem_univ _⟩).symm
  change (fun v => a ⟨v, Finset.mem_univ v⟩) ∘ c.scope ∈ c.rel
  rwa [hEq]

end CslibFrontier.Logics.Polymorphism
