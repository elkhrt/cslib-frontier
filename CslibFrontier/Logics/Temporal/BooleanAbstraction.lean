module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Temporal.ReactiveGames
public import Mathlib.Data.Fintype.Card

import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi

/-!
# Boolean Abstraction and Dynamic Reactive Synthesis Modulo Theories

Boolean abstraction of finite-literal temporal logic specifications over arbitrary semantic domains
and first-order structures, equi-realizability between theory-level and Booleanized LTL
specifications, dynamic controller synthesis via static input partitioning and runtime model
generation, and first-order `∃*∀*` reaction-table construction.

## Main definitions

* `CslibFrontier.Logics.Temporal.oneHot`: one-hot Boolean encoding of an environment partition
  index.
* `CslibFrontier.Logics.Temporal.ChoiceSatisfied`,
  `CslibFrontier.Logics.Temporal.IsSatisfiableChoice`: satisfaction and satisfiability of a Boolean
  literal choice in a background theory.
* `CslibFrontier.Logics.Temporal.phiLegal`, `CslibFrontier.Logics.Temporal.choiceLTL`,
  `CslibFrontier.Logics.Temporal.phiExtra`, `CslibFrontier.Logics.Temporal.booleanize`: Boolean
  abstraction formulas `φ[l_i ← s_i] ∧ □(φ^legal → φ^extra)`.
* `CslibFrontier.Logics.Temporal.IsSoundAbstraction`,
  `CslibFrontier.Logics.Temporal.IsExactAbstraction`: soundness and exactness of a static
  environment partitioner and reaction table.
* `CslibFrontier.Logics.Temporal.ModelProvider`,
  `CslibFrontier.Logics.Temporal.dynamicController`,
  `CslibFrontier.Logics.Temporal.dynamicStrategy`: composition of a static partitioner, Boolean
  Mealy controller, and dynamic model provider.
* `CslibFrontier.Logics.Temporal.choiceFormula`,
  `CslibFrontier.Logics.Temporal.providerQuery`,
  `CslibFrontier.Logics.Temporal.reactionCheckSentence`,
  `CslibFrontier.Logics.Temporal.existsForallCounterexampleSentence`,
  `CslibFrontier.Logics.Temporal.buildAllowedFromDecider`: first-order existential runtime queries
  and `∃*∀*` static reaction-table construction.

## Main results

* `CslibFrontier.Logics.Temporal.dynamicController_query_satisfiable`: every runtime query emitted
  by a winning Boolean controller is guaranteed satisfiable in the theory.
* `CslibFrontier.Logics.Temporal.dynamicController_realizes`: soundness of dynamic controller
  synthesis from a winning Boolean controller.
* `CslibFrontier.Logics.Temporal.realizable_iff_booleanize_realizable`: full equi-realizability of
  an exact finite Boolean abstraction.
* `CslibFrontier.Logics.Temporal.exists_exact_booleanAbstraction`: every finite-literal
  specification has an exact finite Boolean abstraction with at most `2 ^ (2 ^ m)` partition
  cells.
* `CslibFrontier.Logics.Temporal.isSoundAbstraction_iff_forall_reactionCheck`,
  `CslibFrontier.Logics.Temporal.isSoundAbstraction_buildAllowedFromDecider`: first-order `∃*∀*`
  soundness characterization and finite computable construction of the static reaction table.
-/

public section

namespace CslibFrontier.Logics.Temporal

open Cslib FirstOrder

universe u v w u₁ u₂ u₃

section ChoicesAndFormulas

/-- One-hot Boolean encoding of a partition index `k : Fin K`. -/
def oneHot {K : ℕ} (k : Fin K) : Fin K → Bool :=
  fun j ↦ decide (j = k)

/-- Coordinate evaluation of `oneHot`. -/
theorem oneHot_apply {K : ℕ} (k j : Fin K) : oneHot k j = decide (j = k) := by rfl

@[simp]
theorem oneHot_self {K : ℕ} (k : Fin K) : oneHot k k = true := by
  simp [oneHot]

theorem oneHot_ne {K : ℕ} {k j : Fin K} (h : j ≠ k) : oneHot k j = false := by
  simp [oneHot, h]

theorem oneHot_injective {K : ℕ} : Function.Injective (oneHot (K := K)) := by
  intro k₁ k₂ h
  have h1 : oneHot k₁ k₁ = oneHot k₂ k₁ := congrFun h k₁
  simpa [oneHot] using h1.symm

/-- Computable enumeration of all `2 ^ m` Boolean assignments `Fin m → Bool`. -/
def allChoices : (m : ℕ) → List (Fin m → Bool)
  | 0 => [Fin.elim0]
  | m + 1 =>
    (allChoices m).map (Fin.cons false) ++ (allChoices m).map (Fin.cons true)

/-- Every Boolean assignment `Fin m → Bool` appears in `allChoices m`. -/
theorem mem_allChoices {m : ℕ} (c : Fin m → Bool) : c ∈ allChoices m := by
  induction m with
  | zero =>
    have hc : c = Fin.elim0 := funext fun i ↦ i.elim0
    simp [allChoices, hc]
  | succ m ih =>
    have hc : c = Fin.cons (c 0) (Fin.tail c) := (Fin.cons_self_tail c).symm
    rw [allChoices, List.mem_append]
    cases h0 : c 0 with
    | false =>
      left
      refine List.mem_map.mpr ⟨Fin.tail c, ih (Fin.tail c), ?_⟩
      rw [← h0, ← hc]
    | true =>
      right
      refine List.mem_map.mpr ⟨Fin.tail c, ih (Fin.tail c), ?_⟩
      rw [← h0, ← hc]

/-- `allChoices m` has length `2 ^ m`. -/
theorem length_allChoices (m : ℕ) : (allChoices m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [allChoices, ih, pow_succ, Nat.mul_two]

/-- A system valuation `w : S` satisfies the Boolean choice `c : Fin m → Bool` relative to
environment valuation `v : E` and literals `lit` when each literal `lit i v w` holds if and only if
`c i = true`. -/
def ChoiceSatisfied {E : Type u} {S : Type v} {m : ℕ} (lit : Fin m → E → S → Prop)
    (v : E) (w : S) (c : Fin m → Bool) : Prop :=
  ∀ i : Fin m, lit i v w ↔ c i = true

/-- A Boolean choice `c : Fin m → Bool` is satisfiable at environment valuation `v : E` if there
exists a system valuation `w : S` realizing all literals according to `c`. -/
def IsSatisfiableChoice {E : Type u} {S : Type v} {m : ℕ} (lit : Fin m → E → S → Prop)
    (v : E) (c : Fin m → Bool) : Prop :=
  ∃ w : S, ChoiceSatisfied lit v w c

/-- The Boolean literal truth-assignment induced by concrete valuations `(v, w)`. -/
noncomputable def literalChoice {E : Type u} {S : Type v} {m : ℕ}
    (lit : Fin m → E → S → Prop) (v : E) (w : S) : Fin m → Bool := by
  classical
  exact fun i ↦ decide (lit i v w)

/-- The concrete valuation `(v, w)` always satisfies its own induced `literalChoice`. -/
theorem choiceSatisfied_literalChoice {E : Type u} {S : Type v} {m : ℕ}
    (lit : Fin m → E → S → Prop) (v : E) (w : S) :
    ChoiceSatisfied lit v w (literalChoice lit v w) := by
  classical
  intro i
  simp [literalChoice]

/-- Every induced `literalChoice` is satisfiable at `v`. -/
theorem isSatisfiableChoice_literalChoice {E : Type u} {S : Type v} {m : ℕ}
    (lit : Fin m → E → S → Prop) (v : E) (w : S) :
    IsSatisfiableChoice lit v (literalChoice lit v w) :=
  ⟨w, choiceSatisfied_literalChoice lit v w⟩

/-- Legal-environment-partition formula: at least one environment decision `e_k` holds, and
whenever `e_k` holds no other `e_j` (`j ≠ k`) holds. -/
def phiLegal (K m : ℕ) : LTLFormula (Fin K ⊕ Fin m) :=
  .and
    (LTLFormula.disjList ((List.finRange K).map fun k ↦ .atom (.inl k)))
    (LTLFormula.conjList ((List.finRange K).map fun k ↦
      LTLFormula.imp (.atom (.inl k))
        (LTLFormula.conjList
          (((List.finRange K).filter fun j ↦ decide (j ≠ k)).map fun j ↦ .not (.atom (.inl j))))))

/-- Satisfaction of `phiLegal K m` at the head of a Boolean trace is equivalent to the environment
input being one-hot (`∃ k, (σ 0).1 = oneHot k`). -/
theorem satisfies_phiLegal_iff {K m : ℕ}
    (σ : ωSequence ((Fin K → Bool) × (Fin m → Bool))) :
    LTLFormula.Satisfies boolAtomEval σ (phiLegal K m) ↔
      ∃ k : Fin K, (σ 0).1 = oneHot k := by
  rw [phiLegal, LTLFormula.satisfies_and, LTLFormula.satisfies_disjList,
    LTLFormula.satisfies_conjList]
  constructor
  · rintro ⟨⟨φ, hφmem, hφsat⟩, hall⟩
    rw [List.mem_map] at hφmem
    obtain ⟨k, _, rfl⟩ := hφmem
    have hk : (σ 0).1 k = true := by simpa [LTLFormula.satisfies_atom] using hφsat
    refine ⟨k, funext fun j ↦ ?_⟩
    by_cases hjk : j = k
    · subst hjk
      simp [hk]
    · have hkj := hall _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
      rw [LTLFormula.satisfies_imp, LTLFormula.satisfies_atom, boolAtomEval_inl,
        LTLFormula.satisfies_conjList] at hkj
      have hjmem : (LTLFormula.not (.atom (Sum.inl j)) : LTLFormula (Fin K ⊕ Fin m)) ∈
          (((List.finRange K).filter fun i ↦ decide (i ≠ k)).map
            fun i ↦ LTLFormula.not (.atom (Sum.inl i))) :=
        List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hjk]⟩, rfl⟩
      have hnotj := hkj hk _ hjmem
      rw [LTLFormula.satisfies_not, LTLFormula.satisfies_atom, boolAtomEval_inl] at hnotj
      cases hjval : (σ 0).1 j
      · simp [oneHot, hjk]
      · exact (hnotj hjval).elim
  · rintro ⟨k, hk⟩
    constructor
    · refine ⟨.atom (.inl k), List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩, ?_⟩
      simp [LTLFormula.satisfies_atom, hk]
    · intro ψ hψ
      rw [List.mem_map] at hψ
      obtain ⟨k', _, rfl⟩ := hψ
      rw [LTLFormula.satisfies_imp, LTLFormula.satisfies_atom, boolAtomEval_inl,
        LTLFormula.satisfies_conjList]
      intro hk' ψ' hψ'
      have heq : k' = k := by
        have h' : oneHot k k' = true := by simpa [hk] using hk'
        simpa [oneHot] using h'
      subst heq
      rw [List.mem_map] at hψ'
      obtain ⟨j, hjf, rfl⟩ := hψ'
      have hjne : j ≠ k' := by simpa using (List.mem_filter.mp hjf).2
      rw [LTLFormula.satisfies_not, LTLFormula.satisfies_atom, boolAtomEval_inl, hk,
        oneHot_ne hjne]
      decide

/-- Propositional LTL formula characterizing a specific Boolean literal assignment
`c : Fin m → Bool` on the system variables `s_0, ..., s_{m-1}`. -/
def choiceLTL {K m : ℕ} (c : Fin m → Bool) : LTLFormula (Fin K ⊕ Fin m) :=
  LTLFormula.conjList ((List.finRange m).map fun i ↦
    if c i then .atom (.inr i) else .not (.atom (.inr i)))

/-- Satisfaction of `choiceLTL c` at the head of a Boolean trace holds if and only if the system
Boolean valuation equals `c`. -/
theorem satisfies_choiceLTL_iff {K m : ℕ} (c : Fin m → Bool)
    (σ : ωSequence ((Fin K → Bool) × (Fin m → Bool))) :
    LTLFormula.Satisfies boolAtomEval σ (choiceLTL c) ↔ (σ 0).2 = c := by
  rw [choiceLTL, LTLFormula.satisfies_conjList]
  constructor
  · intro h
    funext i
    have hi := h _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    cases hci : c i with
    | true =>
      simpa [hci, LTLFormula.satisfies_atom] using hi
    | false =>
      have hni : ¬(σ 0).2 i = true := by
        simpa [hci, LTLFormula.satisfies_not, LTLFormula.satisfies_atom] using hi
      cases hsv : (σ 0).2 i
      · rfl
      · exact (hni hsv).elim
  · intro h ψ hψ
    rw [List.mem_map] at hψ
    obtain ⟨i, _, rfl⟩ := hψ
    cases hci : c i with
    | true =>
      simp [hci, h]
    | false =>
      simp [hci, LTLFormula.satisfies_not, h]

/-- Extra reaction constraint encoding for each environment decision `e_k` the disjunction of
permitted system choices in `allowed k`. -/
def phiExtra {K m : ℕ} (allowed : Fin K → List (Fin m → Bool)) : LTLFormula (Fin K ⊕ Fin m) :=
  LTLFormula.conjList ((List.finRange K).map fun k ↦
    LTLFormula.imp (.atom (.inl k)) (LTLFormula.disjList ((allowed k).map choiceLTL)))

/-- Satisfaction of `phiExtra allowed` at the head of a Boolean trace holds if and only if every
asserted environment decision `e_k` is answered by a choice in `allowed k`. -/
theorem satisfies_phiExtra_iff {K m : ℕ} (allowed : Fin K → List (Fin m → Bool))
    (σ : ωSequence ((Fin K → Bool) × (Fin m → Bool))) :
    LTLFormula.Satisfies boolAtomEval σ (phiExtra allowed) ↔
      ∀ k : Fin K, (σ 0).1 k = true → (σ 0).2 ∈ allowed k := by
  rw [phiExtra, LTLFormula.satisfies_conjList]
  constructor
  · intro h k hk
    have hk' := h _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
    rw [LTLFormula.satisfies_imp, LTLFormula.satisfies_atom, boolAtomEval_inl,
      LTLFormula.satisfies_disjList] at hk'
    obtain ⟨ψ, hψmem, hψsat⟩ := hk' hk
    rw [List.mem_map] at hψmem
    obtain ⟨c, hcmem, rfl⟩ := hψmem
    rw [satisfies_choiceLTL_iff] at hψsat
    simpa [hψsat] using hcmem
  · intro h ψ hψ
    rw [List.mem_map] at hψ
    obtain ⟨k, _, rfl⟩ := hψ
    rw [LTLFormula.satisfies_imp, LTLFormula.satisfies_atom, boolAtomEval_inl,
      LTLFormula.satisfies_disjList]
    intro hk
    refine ⟨choiceLTL (σ 0).2, List.mem_map.mpr ⟨(σ 0).2, h k hk, rfl⟩, ?_⟩
    exact (satisfies_choiceLTL_iff (σ 0).2 σ).mpr rfl

/-- Abstracted temporal specification replacing literal indices `Fin m` with system Boolean atoms
`Sum.inr i`. -/
def abstractLTL {K m : ℕ} (φ : LTLFormula (Fin m)) : LTLFormula (Fin K ⊕ Fin m) :=
  φ.map Sum.inr

/-- Full Boolean abstraction `φ[l_i ← s_i] ∧ □(φ^legal → φ^extra)` of an indexed LTL template `φ`
with respect to a reaction table `allowed`. -/
def booleanize {K m : ℕ} (φ : LTLFormula (Fin m))
    (allowed : Fin K → List (Fin m → Bool)) : LTLFormula (Fin K ⊕ Fin m) :=
  .and (abstractLTL φ) (LTLFormula.always (LTLFormula.imp (phiLegal K m) (phiExtra allowed)))

/-- Semantic characterization of `abstractLTL`. -/
theorem satisfies_abstractLTL_iff {K m : ℕ} (φ : LTLFormula (Fin m))
    (σ : ωSequence ((Fin K → Bool) × (Fin m → Bool))) :
    LTLFormula.Satisfies boolAtomEval σ (abstractLTL φ) ↔
      LTLFormula.Satisfies boolAtomEval σ (φ.map Sum.inr) := by rfl

/-- Semantic characterization of `booleanize`. -/
theorem satisfies_booleanize_iff {K m : ℕ} (φ : LTLFormula (Fin m))
    (allowed : Fin K → List (Fin m → Bool))
    (σ : ωSequence ((Fin K → Bool) × (Fin m → Bool))) :
    LTLFormula.Satisfies boolAtomEval σ (booleanize φ allowed) ↔
      LTLFormula.Satisfies boolAtomEval σ (φ.map Sum.inr) ∧
        ∀ t : ℕ, (∃ k : Fin K, ((σ.drop t) 0).1 = oneHot k) →
          ∀ k : Fin K, ((σ.drop t) 0).1 k = true → ((σ.drop t) 0).2 ∈ allowed k := by
  rw [booleanize, LTLFormula.satisfies_and, LTLFormula.satisfies_always]
  refine and_congr Iff.rfl (forall_congr' fun t ↦ ?_)
  rw [LTLFormula.satisfies_imp, satisfies_phiLegal_iff, satisfies_phiExtra_iff]

/-- Characterization of `ChoiceSatisfied`. -/
theorem choiceSatisfied_iff {E : Type u} {S : Type v} {m : ℕ} (lit : Fin m → E → S → Prop)
    (v : E) (w : S) (c : Fin m → Bool) :
    ChoiceSatisfied lit v w c ↔ ∀ i : Fin m, lit i v w ↔ c i = true := by rfl

/-- Characterization of `IsSatisfiableChoice`. -/
theorem isSatisfiableChoice_iff {E : Type u} {S : Type v} {m : ℕ} (lit : Fin m → E → S → Prop)
    (v : E) (c : Fin m → Bool) :
    IsSatisfiableChoice lit v c ↔ ∃ w : S, ChoiceSatisfied lit v w c := by rfl

end ChoicesAndFormulas

section AbstractionAndDynamicSynthesis

variable {E : Type u} {S : Type v} {Q : Type w}

/-- A static partitioner `part : E → Fin K` and reaction table `allowed` form a *sound* Boolean
abstraction of literals `lit` when every choice permitted in `allowed (part v)` is satisfiable at
environment valuation `v`. -/
def IsSoundAbstraction {K m : ℕ} (lit : Fin m → E → S → Prop) (part : E → Fin K)
    (allowed : Fin K → List (Fin m → Bool)) : Prop :=
  ∀ (v : E) (c : Fin m → Bool), c ∈ allowed (part v) → IsSatisfiableChoice lit v c

/-- Characterization of `IsSoundAbstraction`. -/
theorem isSoundAbstraction_iff {K m : ℕ} (lit : Fin m → E → S → Prop) (part : E → Fin K)
    (allowed : Fin K → List (Fin m → Bool)) :
    IsSoundAbstraction lit part allowed ↔
      ∀ (v : E) (c : Fin m → Bool), c ∈ allowed (part v) → IsSatisfiableChoice lit v c := by rfl

/-- A static partitioner `part : E → Fin K` and reaction table `allowed` form an *exact* Boolean
abstraction of literals `lit` when `allowed (part v)` coincides with the exact set of satisfiable
choices at every environment valuation `v`. -/
def IsExactAbstraction {K m : ℕ} (lit : Fin m → E → S → Prop) (part : E → Fin K)
    (allowed : Fin K → List (Fin m → Bool)) : Prop :=
  ∀ (v : E) (c : Fin m → Bool), c ∈ allowed (part v) ↔ IsSatisfiableChoice lit v c

/-- Characterization of `IsExactAbstraction`. -/
theorem isExactAbstraction_iff {K m : ℕ} (lit : Fin m → E → S → Prop) (part : E → Fin K)
    (allowed : Fin K → List (Fin m → Bool)) :
    IsExactAbstraction lit part allowed ↔
      ∀ (v : E) (c : Fin m → Bool), c ∈ allowed (part v) ↔ IsSatisfiableChoice lit v c := by rfl

/-- Every exact Boolean abstraction is sound. -/
theorem IsExactAbstraction.toSound {K m : ℕ} {lit : Fin m → E → S → Prop}
    {part : E → Fin K} {allowed : Fin K → List (Fin m → Bool)}
    (h : IsExactAbstraction lit part allowed) : IsSoundAbstraction lit part allowed :=
  fun v c hc ↦ (h v c).mp hc

/-- Canonical finite exact Boolean abstraction theorem: for any domain `(E, S)` and any finite
family of `m` literals, there exists an exact Boolean abstraction with surjective partitioner into
`K ≤ 2 ^ (2 ^ m)` cells. -/
theorem exists_exact_booleanAbstraction {m : ℕ} (lit : Fin m → E → S → Prop) :
    ∃ (K : ℕ) (part : E → Fin K) (allowed : Fin K → List (Fin m → Bool)),
      K ≤ 2 ^ (2 ^ m) ∧ Function.Surjective part ∧ IsExactAbstraction lit part allowed := by
  classical
  let validSet : E → Finset (Fin m → Bool) :=
    fun v ↦ Finset.univ.filter fun c ↦ IsSatisfiableChoice lit v c
  let R : Finset (Finset (Fin m → Bool)) :=
    Finset.univ.filter fun r ↦ ∃ v : E, validSet v = r
  let K : ℕ := R.card
  let e : R ≃ Fin K := R.equivFin
  have hmemR : ∀ v : E, validSet v ∈ R := fun v ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, rfl⟩
  let part : E → Fin K := fun v ↦ e ⟨validSet v, hmemR v⟩
  let allowed : Fin K → List (Fin m → Bool) := fun k ↦ (e.symm k).1.toList
  refine ⟨K, part, allowed, ?_, ?_, ?_⟩
  · calc
      K = R.card := rfl
      _ ≤ Fintype.card (Finset (Fin m → Bool)) := Finset.card_le_univ R
      _ = 2 ^ Fintype.card (Fin m → Bool) := Fintype.card_finset
      _ = 2 ^ (2 ^ m) := by simp
  · intro k
    have hkR : (e.symm k).1 ∈ R := (e.symm k).2
    obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hkR).2
    refine ⟨v, ?_⟩
    have hsub : (⟨validSet v, hmemR v⟩ : R) = e.symm k := Subtype.ext hv
    simp [part, hsub]
  · intro v c
    simp only [allowed, part, Equiv.symm_apply_apply, Finset.mem_toList, validSet,
      Finset.mem_filter, Finset.mem_univ, true_and]

/-- A dynamic model provider produces a system valuation `solve v c : S` realizing the Boolean
choice `c` whenever `c` is satisfiable at environment valuation `v`. -/
@[ext]
structure ModelProvider {E : Type u} {S : Type v} {m : ℕ}
    (lit : Fin m → E → S → Prop) : Type (max u v) where
  /-- Model-generation procedure taking an environment valuation `v` and Boolean choice `c`. -/
  solve : E → (Fin m → Bool) → S
  /-- Soundness guarantee: whenever `c` is satisfiable at `v`, `solve v c` realizes `c`. -/
  sound : ∀ (v : E) (c : Fin m → Bool),
    IsSatisfiableChoice lit v c → ChoiceSatisfied lit v (solve v c) c

/-- Classical existence of a sound `ModelProvider` whenever the system domain `S` is nonempty. -/
noncomputable def classicalProvider [Nonempty S] {m : ℕ}
    (lit : Fin m → E → S → Prop) : ModelProvider lit where
  solve v c := by
    classical
    exact if h : IsSatisfiableChoice lit v c then Classical.choose h else Classical.arbitrary S
  sound v c h := by
    classical
    simpa [h] using Classical.choose_spec h

/-- Dynamic Mealy controller obtained by composing a static environment partitioner, a Boolean
Mealy controller `M_B`, and a dynamic `ModelProvider`. -/
def dynamicController {K m : ℕ} {lit : Fin m → E → S → Prop}
    (M_B : MealyMachine Q (Fin K → Bool) (Fin m → Bool))
    (part : E → Fin K) (prov : ModelProvider lit) : MealyMachine Q E S where
  start := M_B.start
  tr q v := M_B.tr q (oneHot (part v))
  out q v := prov.solve v (M_B.out q (oneHot (part v)))

/-- The state sequence of `dynamicController` tracks `M_B` on the partitioned Boolean trace. -/
theorem dynamicController_run_eq {K m : ℕ} {lit : Fin m → E → S → Prop}
    (M_B : MealyMachine Q (Fin K → Bool) (Fin m → Bool))
    (part : E → Fin K) (prov : ModelProvider lit) (env : ωSequence E) (t : ℕ) :
    (dynamicController M_B part prov).run env t =
      M_B.run (env.map (oneHot ∘ part)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Automata.DA.run_succ, Automata.DA.run_succ, ih]
    rfl

/-- Output of `dynamicController` at timestep `t` equals `prov.solve (env t)` applied to the
Boolean choice emitted by `M_B` on the partitioned input trace. -/
theorem dynamicController_outSeq_apply {K m : ℕ} {lit : Fin m → E → S → Prop}
    (M_B : MealyMachine Q (Fin K → Bool) (Fin m → Bool))
    (part : E → Fin K) (prov : ModelProvider lit) (env : ωSequence E) (t : ℕ) :
    (dynamicController M_B part prov).outSeq env t =
      prov.solve (env t) (M_B.outSeq (env.map (oneHot ∘ part)) t) := by
  rw [MealyMachine.outSeq_apply, MealyMachine.outSeq_apply, dynamicController_run_eq]
  rfl

/-- Every choice emitted by a Boolean controller winning `booleanize φ allowed` on a partitioned
input trace belongs to `allowed (part (env t))`. -/
theorem dynamicController_query_allowed {K m : ℕ}
    {φ : LTLFormula (Fin m)} {allowed : Fin K → List (Fin m → Bool)}
    {M_B : MealyMachine Q (Fin K → Bool) (Fin m → Bool)}
    (hMB : M_B.Realizes boolAtomEval (booleanize φ allowed))
    (part : E → Fin K) (env : ωSequence E) (t : ℕ) :
    M_B.outSeq (env.map (oneHot ∘ part)) t ∈ allowed (part (env t)) := by
  let envB : ωSequence (Fin K → Bool) := env.map (oneHot ∘ part)
  have hsat := (MealyMachine.realizes_iff _ _ _).mp hMB envB
  rw [booleanize, LTLFormula.satisfies_and, LTLFormula.satisfies_always] at hsat
  have ht := hsat.2 t
  rw [LTLFormula.satisfies_imp, satisfies_phiLegal_iff, satisfies_phiExtra_iff] at ht
  have hlegal : ∃ k : Fin K, ((M_B.play envB).drop t 0).1 = oneHot k := by
    refine ⟨part (env t), ?_⟩
    simp [envB]
  have hextra := ht hlegal (part (env t)) (by simp [envB])
  simpa [envB] using hextra

/-- Runtime satisfiability guarantee: under a sound Boolean abstraction and a winning Boolean
controller `M_B`, every existential choice query posed to the dynamic provider at every timestep
`t` is guaranteed to be satisfiable in the theory. -/
theorem dynamicController_query_satisfiable {K m : ℕ}
    {lit : Fin m → E → S → Prop} {φ : LTLFormula (Fin m)}
    {part : E → Fin K} {allowed : Fin K → List (Fin m → Bool)}
    (habs : IsSoundAbstraction lit part allowed)
    {M_B : MealyMachine Q (Fin K → Bool) (Fin m → Bool)}
    (hMB : M_B.Realizes boolAtomEval (booleanize φ allowed))
    (env : ωSequence E) (t : ℕ) :
    IsSatisfiableChoice lit (env t) (M_B.outSeq (env.map (oneHot ∘ part)) t) :=
  habs (env t) _ (dynamicController_query_allowed hMB part env t)

/-- At every timestep `t`, the dynamic controller produces a theory valuation realizing the exact
Boolean literal verdict emitted by the Boolean controller `M_B`. -/
theorem dynamicController_choice_satisfied {K m : ℕ}
    {lit : Fin m → E → S → Prop} {φ : LTLFormula (Fin m)}
    {part : E → Fin K} {allowed : Fin K → List (Fin m → Bool)}
    (habs : IsSoundAbstraction lit part allowed)
    {M_B : MealyMachine Q (Fin K → Bool) (Fin m → Bool)}
    (hMB : M_B.Realizes boolAtomEval (booleanize φ allowed))
    (prov : ModelProvider lit) (env : ωSequence E) (t : ℕ) :
    ChoiceSatisfied lit (env t) ((dynamicController M_B part prov).outSeq env t)
      (M_B.outSeq (env.map (oneHot ∘ part)) t) := by
  rw [dynamicController_outSeq_apply]
  exact prov.sound (env t) _ (dynamicController_query_satisfiable habs hMB env t)

/-- Soundness of dynamic reactive synthesis modulo theories: composing a sound static partitioner,
a Boolean Mealy controller `M_B` winning `booleanize φ allowed`, and a sound dynamic provider
yields a Mealy controller realizing `φ` in the theory. -/
theorem dynamicController_realizes {K m : ℕ}
    {lit : Fin m → E → S → Prop} {φ : LTLFormula (Fin m)}
    {part : E → Fin K} {allowed : Fin K → List (Fin m → Bool)}
    (habs : IsSoundAbstraction lit part allowed)
    {M_B : MealyMachine Q (Fin K → Bool) (Fin m → Bool)}
    (hMB : M_B.Realizes boolAtomEval (booleanize φ allowed))
    (prov : ModelProvider lit) :
    (dynamicController M_B part prov).Realizes (fun p i ↦ lit i p.1 p.2) φ := by
  rw [MealyMachine.realizes_iff]
  intro env
  let envB : ωSequence (Fin K → Bool) := env.map (oneHot ∘ part)
  have hsatB : LTLFormula.Satisfies boolAtomEval (M_B.play envB) (abstractLTL φ) :=
    ((LTLFormula.satisfies_and _ _ _ _).mp ((MealyMachine.realizes_iff _ _ _).mp hMB envB)).1
  have hagree : ∀ (t : ℕ) (i : Fin m), φ.Occurs i →
      (lit i ((dynamicController M_B part prov).play env t).1
        ((dynamicController M_B part prov).play env t).2 ↔
      boolAtomEval (M_B.play envB t) (.inr i)) := by
    intro t i _
    have hch := dynamicController_choice_satisfied habs hMB prov env t i
    simpa [MealyMachine.play_fst, MealyMachine.play_snd, MealyMachine.outSeq_apply,
      boolAtomEval_inr, envB] using hch
  exact (LTLFormula.satisfies_map_iff Sum.inr (fun (p : E × S) i ↦ lit i p.1 p.2) boolAtomEval φ
    hagree).mp hsatB

/-- Dynamic reactive strategy induced by composing a Boolean reactive strategy `ρ_B` with a static
partitioner and dynamic `ModelProvider`. -/
def dynamicStrategy {K m : ℕ} {lit : Fin m → E → S → Prop}
    (ρ_B : ReactiveStrategy (Fin K → Bool) (Fin m → Bool))
    (part : E → Fin K) (prov : ModelProvider lit) : ReactiveStrategy E S where
  react hist v := prov.solve v (ρ_B.react (hist.map (oneHot ∘ part)) (oneHot (part v)))

/-- Soundness of dynamic strategy synthesis from any causal Boolean strategy winning
`booleanize φ allowed`. -/
theorem dynamicStrategy_realizes {K m : ℕ}
    {lit : Fin m → E → S → Prop} {φ : LTLFormula (Fin m)}
    {part : E → Fin K} {allowed : Fin K → List (Fin m → Bool)}
    (habs : IsSoundAbstraction lit part allowed)
    {ρ_B : ReactiveStrategy (Fin K → Bool) (Fin m → Bool)}
    (hρB : ρ_B.Realizes boolAtomEval (booleanize φ allowed))
    (prov : ModelProvider lit) :
    (dynamicStrategy ρ_B part prov).Realizes (fun p i ↦ lit i p.1 p.2) φ := by
  have hM : ρ_B.toMealy.Realizes boolAtomEval (booleanize φ allowed) := by
    rw [MealyMachine.realizes_iff]
    intro envB
    rw [ρ_B.toMealy_play_eq]
    exact (ReactiveStrategy.realizes_iff _ _ _).mp hρB envB
  have hdyn := dynamicController_realizes habs hM prov
  rw [ReactiveStrategy.realizes_iff]
  intro env
  have hplay : (dynamicStrategy ρ_B part prov).play env =
      (dynamicController ρ_B.toMealy part prov).play env := by
    ext t
    · simp
    · rw [ReactiveStrategy.play_snd, MealyMachine.play_snd, dynamicController_run_eq,
        ReactiveStrategy.toMealy_run_eq_take]
      simp only [dynamicStrategy, dynamicController, ReactiveStrategy.toMealy_out,
        ωSequence.map_take]
  rw [hplay]
  exact (MealyMachine.realizes_iff _ _ _).mp hdyn env

/-- Forward direction of equi-realizability: realizability of a sound Boolean abstraction implies
realizability of the original theory specification whenever `S` is nonempty. -/
theorem realizable_of_booleanize_realizable [Nonempty S] {K m : ℕ}
    {lit : Fin m → E → S → Prop} {φ : LTLFormula (Fin m)}
    {part : E → Fin K} {allowed : Fin K → List (Fin m → Bool)}
    (habs : IsSoundAbstraction lit part allowed)
    (hB : IsBoolRealizable (booleanize φ allowed)) :
    IsRealizable (fun p i ↦ lit i p.1 p.2) φ := by
  obtain ⟨ρ_B, hρB⟩ := (isRealizable_iff _ _).mp ((isBoolRealizable_iff _).mp hB)
  exact (isRealizable_iff _ _).mpr ⟨dynamicStrategy ρ_B part (classicalProvider lit),
    dynamicStrategy_realizes habs hρB (classicalProvider lit)⟩

private noncomputable def decodeOneHot {K : ℕ} (k₀ : Fin K) (e : Fin K → Bool) : Fin K := by
  classical
  exact if h : ∃ k : Fin K, e = oneHot k then Classical.choose h else k₀

private theorem decodeOneHot_oneHot {K : ℕ} (k₀ k : Fin K) :
    decodeOneHot k₀ (oneHot k) = k := by
  classical
  have hex : ∃ j : Fin K, oneHot k = oneHot j := ⟨k, rfl⟩
  have hspec : oneHot k = oneHot (Classical.choose hex) := Classical.choose_spec hex
  have heq : k = Classical.choose hex := oneHot_injective hspec
  simp [decodeOneHot, hex, heq.symm]

/-- Mealy controller lifting in the completeness direction: given a theory Mealy controller `M_T`
realizing `φ` and an exact surjective Boolean abstraction, there exists a Boolean Mealy controller
over the same state space `Q` realizing `booleanize φ allowed`. -/
theorem exists_mealy_booleanize_of_mealy [Nonempty E] {K m : ℕ}
    {lit : Fin m → E → S → Prop} {φ : LTLFormula (Fin m)}
    {part : E → Fin K} {allowed : Fin K → List (Fin m → Bool)}
    (habs : IsExactAbstraction lit part allowed) (hsurj : Function.Surjective part)
    {M_T : MealyMachine Q E S}
    (hMT : M_T.Realizes (fun p i ↦ lit i p.1 p.2) φ) :
    ∃ M_B : MealyMachine Q (Fin K → Bool) (Fin m → Bool),
      M_B.Realizes boolAtomEval (booleanize φ allowed) := by
  classical
  let v₀ : E := Classical.arbitrary E
  let k₀ : Fin K := part v₀
  let rep : Fin K → E := fun k ↦ Classical.choose (hsurj k)
  have hrep : ∀ k : Fin K, part (rep k) = k := fun k ↦ Classical.choose_spec (hsurj k)
  let liftIn : (Fin K → Bool) → E := fun e ↦ rep (decodeOneHot k₀ e)
  let M_B : MealyMachine Q (Fin K → Bool) (Fin m → Bool) :=
    { start := M_T.start
      tr := fun q e ↦ M_T.tr q (liftIn e)
      out := fun q e ↦ literalChoice lit (liftIn e) (M_T.out q (liftIn e)) }
  have hrun : ∀ (envB : ωSequence (Fin K → Bool)) (t : ℕ),
      M_B.run envB t = M_T.run (envB.map liftIn) t := by
    intro envB t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Automata.DA.run_succ, Automata.DA.run_succ, ih]
      rfl
  refine ⟨M_B, (MealyMachine.realizes_iff _ _ _).mpr fun envB ↦ ?_⟩
  let envE : ωSequence E := envB.map liftIn
  rw [booleanize, LTLFormula.satisfies_and]
  constructor
  · have hsatT := (MealyMachine.realizes_iff _ _ _).mp hMT envE
    have hagree : ∀ (t : ℕ) (i : Fin m), φ.Occurs i →
        (lit i (M_T.play envE t).1 (M_T.play envE t).2 ↔
          boolAtomEval (M_B.play envB t) (.inr i)) := by
      intro t i _
      have hch := choiceSatisfied_literalChoice lit (liftIn (envB t))
        (M_T.out (M_T.run envE t) (liftIn (envB t))) i
      simpa [MealyMachine.play_fst, MealyMachine.play_snd, boolAtomEval_inr, M_B, hrun, envE]
        using hch
    exact (LTLFormula.satisfies_map_iff Sum.inr (fun (p : E × S) i ↦ lit i p.1 p.2) boolAtomEval φ
      hagree).mpr hsatT
  · rw [LTLFormula.satisfies_always]
    intro t
    rw [LTLFormula.satisfies_imp, satisfies_phiLegal_iff, satisfies_phiExtra_iff]
    rintro ⟨k, hk⟩ j hj
    have hk' : envB t = oneHot k := by simpa using hk
    have hjk : j = k := by
      have h' : oneHot k j = true := by simpa [hk'] using hj
      simpa [oneHot] using h'
    subst hjk
    have hlift : part (liftIn (envB t)) = j := by
      simp only [liftIn, hk', decodeOneHot_oneHot, hrep]
    have hsatChoice : IsSatisfiableChoice lit (liftIn (envB t))
        ((M_B.play envB).drop t 0).2 := by
      refine ⟨M_T.out (M_T.run envE t) (liftIn (envB t)), ?_⟩
      simpa [MealyMachine.play_snd, M_B, hrun, envE] using
        choiceSatisfied_literalChoice lit (liftIn (envB t))
          (M_T.out (M_T.run envE t) (liftIn (envB t)))
    rw [← hlift]
    exact (habs (liftIn (envB t)) _).mpr hsatChoice

/-- Backward direction of equi-realizability: under an exact surjective Boolean abstraction on a
nonempty environment domain, realizability in the theory implies realizability of
`booleanize φ allowed`. -/
theorem booleanize_realizable_of_realizable [Nonempty E] {K m : ℕ}
    {lit : Fin m → E → S → Prop} {φ : LTLFormula (Fin m)}
    {part : E → Fin K} {allowed : Fin K → List (Fin m → Bool)}
    (habs : IsExactAbstraction lit part allowed) (hsurj : Function.Surjective part)
    (hT : IsRealizable (fun p i ↦ lit i p.1 p.2) φ) :
    IsBoolRealizable (booleanize φ allowed) := by
  obtain ⟨Q, M_T, hMT⟩ := (isRealizable_iff_exists_mealy _ φ).mp hT
  obtain ⟨M_B, hMB⟩ := exists_mealy_booleanize_of_mealy habs hsurj hMT
  exact (isBoolRealizable_iff _).mpr (isRealizable_of_mealy hMB)

/-- Equi-realizability theorem for exact finite Boolean abstractions: on nonempty environment and
system domains, a theory specification `φ` is realizable if and only if its exact Boolean
abstraction `booleanize φ allowed` is realizable in propositional LTL. -/
theorem realizable_iff_booleanize_realizable [Nonempty E] [Nonempty S] {K m : ℕ}
    {lit : Fin m → E → S → Prop} {φ : LTLFormula (Fin m)}
    {part : E → Fin K} {allowed : Fin K → List (Fin m → Bool)}
    (habs : IsExactAbstraction lit part allowed) (hsurj : Function.Surjective part) :
    IsRealizable (fun p i ↦ lit i p.1 p.2) φ ↔ IsBoolRealizable (booleanize φ allowed) :=
  ⟨booleanize_realizable_of_realizable habs hsurj,
    realizable_of_booleanize_realizable habs.toSound⟩

end AbstractionAndDynamicSynthesis

section FirstOrderDynamicSynthesis

variable {L : FirstOrder.Language.{u₁, u₂}} {X : Type u} {Y : Type v}

/-- First-order conjunction over a list of `L.Formula α`. -/
def foConjList {α : Type w} : List (L.Formula α) → L.Formula α
  | [] => ⊤
  | ψ :: ψs => ψ ⊓ foConjList ψs

/-- Realization of a finite first-order conjunction `foConjList`. -/
theorem realize_foConjList_iff {α : Type w} {M : Type u₃} [L.Structure M]
    (v : α → M) (ψs : List (L.Formula α)) :
    (foConjList ψs).Realize v ↔ ∀ ψ ∈ ψs, ψ.Realize v := by
  induction ψs with
  | nil => simp [foConjList]
  | cons ψ ψs ih =>
    simp [foConjList, ih]

/-- First-order conjunction of literals signed according to a Boolean choice `c : Fin m → Bool`. -/
def choiceFormula {m : ℕ} (lits : Fin m → L.Formula (X ⊕ Y))
    (c : Fin m → Bool) : L.Formula (X ⊕ Y) :=
  foConjList ((List.finRange m).map fun i ↦ if c i then lits i else (lits i).not)

/-- Realization of `choiceFormula lits c` at `(v, w)` is equivalent to `ChoiceSatisfied`. -/
theorem realize_choiceFormula_iff {m : ℕ} {M : Type u₃} [L.Structure M]
    (lits : Fin m → L.Formula (X ⊕ Y)) (c : Fin m → Bool) (v : X → M) (w : Y → M) :
    (choiceFormula lits c).Realize (Sum.elim v w) ↔
      ChoiceSatisfied (fun i v w ↦ (lits i).Realize (Sum.elim v w)) v w c := by
  rw [choiceFormula, realize_foConjList_iff]
  constructor
  · intro h i
    have hi := h _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    cases hci : c i with
    | true =>
      simpa [hci] using hi
    | false =>
      have hni : ¬(lits i).Realize (Sum.elim v w) := by simpa [hci] using hi
      simp [hni]
  · intro h ψ hψ
    rw [List.mem_map] at hψ
    obtain ⟨i, _, rfl⟩ := hψ
    cases hci : c i with
    | true =>
      simpa [hci] using (h i).mpr hci
    | false =>
      have hni : ¬(lits i).Realize (Sum.elim v w) := by
        intro hr
        have hfalse := (h i).mp hr
        simp [hci] at hfalse
      simpa [hci] using hni

/-- Existential runtime query `∃ y. c^T(x, y)` over free environment variables `X`. -/
noncomputable def providerQuery [Finite Y] {m : ℕ} (lits : Fin m → L.Formula (X ⊕ Y))
    (c : Fin m → Bool) : L.Formula X :=
  (choiceFormula lits c).iExs Y

/-- The existential query `providerQuery lits c` holds at environment valuation `v` if and only if
choice `c` is satisfiable at `v`. -/
theorem realize_providerQuery_iff [Finite Y] {m : ℕ} {M : Type u₃} [L.Structure M]
    (lits : Fin m → L.Formula (X ⊕ Y)) (c : Fin m → Bool) (v : X → M) :
    (providerQuery lits c).Realize v ↔
      IsSatisfiableChoice (fun i v w ↦ (lits i).Realize (Sum.elim v w)) v c := by
  rw [providerQuery, FirstOrder.Language.Formula.realize_iExs]
  refine exists_congr fun w ↦ realize_choiceFormula_iff lits c v w

/-- Universal-existential validity sentence `∀ x. (e_k(x) → ∃ y. c^T(x, y))` certifying that choice
`c` is always satisfiable across environment partition cell `e_k`. -/
noncomputable def reactionCheckSentence [Finite X] [Finite Y] {m : ℕ}
    (envCell : L.Formula X) (lits : Fin m → L.Formula (X ⊕ Y))
    (c : Fin m → Bool) : L.Sentence :=
  ((envCell.imp (providerQuery lits c)).relabel (Sum.inr : X → Empty ⊕ X)).iAlls X

/-- `M ⊨ reactionCheckSentence envCell lits c` holds if and only if every `v` satisfying `envCell`
has a system response realizing `c`. -/
theorem realize_reactionCheckSentence_iff [Finite X] [Finite Y] {m : ℕ}
    {M : Type u₃} [L.Structure M] (envCell : L.Formula X)
    (lits : Fin m → L.Formula (X ⊕ Y)) (c : Fin m → Bool) :
    M ⊨ reactionCheckSentence envCell lits c ↔
      ∀ v : X → M, envCell.Realize v →
        IsSatisfiableChoice (fun i v w ↦ (lits i).Realize (Sum.elim v w)) v c := by
  rw [FirstOrder.Language.Sentence.Realize, reactionCheckSentence,
    FirstOrder.Language.Formula.realize_iAlls]
  refine forall_congr' fun v ↦ ?_
  simp only [FirstOrder.Language.Formula.realize_relabel, Function.comp_def, Sum.elim_inr,
    FirstOrder.Language.Formula.realize_imp, realize_providerQuery_iff]

/-- Existential-universal (`∃*∀*`) counterexample sentence `∃ x. (e_k(x) ∧ ∀ y. ¬c^T(x, y))`
representing the negated reaction check. -/
noncomputable def existsForallCounterexampleSentence [Finite X] [Finite Y] {m : ℕ}
    (envCell : L.Formula X) (lits : Fin m → L.Formula (X ⊕ Y))
    (c : Fin m → Bool) : L.Sentence :=
  ((envCell ⊓ (choiceFormula lits c).not.iAlls Y).relabel
    (Sum.inr : X → Empty ⊕ X)).iExs X

/-- `M ⊨ existsForallCounterexampleSentence envCell lits c` holds if and only if some `v` in
`envCell` has no system response realizing `c`. -/
theorem realize_existsForallCounterexampleSentence_iff [Finite X] [Finite Y] {m : ℕ}
    {M : Type u₃} [L.Structure M] (envCell : L.Formula X)
    (lits : Fin m → L.Formula (X ⊕ Y)) (c : Fin m → Bool) :
    M ⊨ existsForallCounterexampleSentence envCell lits c ↔
      ∃ v : X → M, envCell.Realize v ∧
        ¬IsSatisfiableChoice (fun i v w ↦ (lits i).Realize (Sum.elim v w)) v c := by
  rw [FirstOrder.Language.Sentence.Realize, existsForallCounterexampleSentence,
    FirstOrder.Language.Formula.realize_iExs]
  refine exists_congr fun v ↦ ?_
  simp only [FirstOrder.Language.Formula.realize_relabel, Function.comp_def, Sum.elim_inr,
    FirstOrder.Language.Formula.realize_inf, FirstOrder.Language.Formula.realize_iAlls,
    FirstOrder.Language.Formula.realize_not, realize_choiceFormula_iff,
    IsSatisfiableChoice, not_exists]

/-- Duality between the `∀*∃*` reaction validity sentence and the `∃*∀*` counterexample sentence. -/
theorem realize_reactionCheck_iff_not_existsForall [Finite X] [Finite Y] {m : ℕ}
    {M : Type u₃} [L.Structure M] (envCell : L.Formula X)
    (lits : Fin m → L.Formula (X ⊕ Y)) (c : Fin m → Bool) :
    M ⊨ reactionCheckSentence envCell lits c ↔
      ¬(M ⊨ existsForallCounterexampleSentence envCell lits c) := by
  rw [realize_reactionCheckSentence_iff, realize_existsForallCounterexampleSentence_iff]
  push Not
  rfl

/-- Characterization of `IsSoundAbstraction` for first-order LTL modulo theories in terms of
`∀*∃*` validity sentences. -/
theorem isSoundAbstraction_iff_forall_reactionCheck [Finite X] [Finite Y] {K m : ℕ}
    {M : Type u₃} [L.Structure M] (envFormulas : Fin K → L.Formula X)
    (lits : Fin m → L.Formula (X ⊕ Y)) (part : (X → M) → Fin K)
    (hpart : ∀ (v : X → M) (k : Fin K), (envFormulas k).Realize v ↔ part v = k)
    (allowed : Fin K → List (Fin m → Bool)) :
    IsSoundAbstraction (fun i v w ↦ (lits i).Realize (Sum.elim v w)) part allowed ↔
      ∀ (k : Fin K) (c : Fin m → Bool),
        c ∈ allowed k → M ⊨ reactionCheckSentence (envFormulas k) lits c := by
  constructor
  · intro hsound k c hc
    rw [realize_reactionCheckSentence_iff]
    intro v hv
    have hpk : part v = k := (hpart v k).mp hv
    exact hsound v c (hpk ▸ hc)
  · intro hcheck v c hc
    have hsent := hcheck (part v) c hc
    rw [realize_reactionCheckSentence_iff] at hsent
    exact hsent v ((hpart v (part v)).mpr rfl)

/-- Finite construction of the reaction table `allowed : Fin K → List (Fin m → Bool)` from a
decision procedure `decideEA : L.Sentence → Bool` for the `∃*∀*` fragment: for each cell `k`, keep
every choice `c` for which the `∃*∀*` counterexample sentence is false. -/
noncomputable def buildAllowedFromDecider [Finite X] [Finite Y] {K m : ℕ}
    (decideEA : L.Sentence → Bool) (envFormulas : Fin K → L.Formula X)
    (lits : Fin m → L.Formula (X ⊕ Y)) (k : Fin K) : List (Fin m → Bool) :=
  (allChoices m).filter fun c ↦
    !decideEA (existsForallCounterexampleSentence (envFormulas k) lits c)

/-- Soundness of the reaction table constructed from an `∃*∀*` decision procedure: if `decideEA`
correctly decides `existsForallCounterexampleSentence` in `M`, then `buildAllowedFromDecider`
produces a sound Boolean abstraction in finitely many queries. -/
theorem isSoundAbstraction_buildAllowedFromDecider [Finite X] [Finite Y] {K m : ℕ}
    {M : Type u₃} [L.Structure M] (decideEA : L.Sentence → Bool)
    (envFormulas : Fin K → L.Formula X) (lits : Fin m → L.Formula (X ⊕ Y))
    (part : (X → M) → Fin K)
    (hpart : ∀ (v : X → M) (k : Fin K), (envFormulas k).Realize v ↔ part v = k)
    (hdec : ∀ (k : Fin K) (c : Fin m → Bool),
      decideEA (existsForallCounterexampleSentence (envFormulas k) lits c) = true ↔
        M ⊨ existsForallCounterexampleSentence (envFormulas k) lits c) :
    IsSoundAbstraction (fun i v w ↦ (lits i).Realize (Sum.elim v w)) part
      (buildAllowedFromDecider decideEA envFormulas lits) := by
  rw [isSoundAbstraction_iff_forall_reactionCheck envFormulas lits part hpart]
  intro k c hc
  rw [buildAllowedFromDecider, List.mem_filter] at hc
  rw [realize_reactionCheck_iff_not_existsForall, ← hdec k c]
  have hfalse : decideEA (existsForallCounterexampleSentence (envFormulas k) lits c) = false := by
    simpa using hc.2
  simp [hfalse]

/-- First-order dynamic synthesis soundness theorem: for any `LTLTFormula` `φ.map lits` over an
`L.Structure M`, composing a sound static partitioner, a Boolean Mealy controller `M_B` winning
`booleanize φ allowed`, and a sound `ModelProvider` yields a Mealy controller realizing `φ.map lits`
in `M`. -/
theorem LTLTFormula.dynamicController_realizes {Q : Type w} {K m : ℕ} {M : Type u₃}
    [L.Structure M] (lits : Fin m → L.Formula (X ⊕ Y)) (φ : LTLFormula (Fin m))
    (part : (X → M) → Fin K) (allowed : Fin K → List (Fin m → Bool))
    (habs : IsSoundAbstraction (fun i v w ↦ (lits i).Realize (Sum.elim v w)) part allowed)
    (M_B : MealyMachine Q (Fin K → Bool) (Fin m → Bool))
    (hMB : M_B.Realizes boolAtomEval (booleanize φ allowed))
    (prov : ModelProvider (fun i (v : X → M) (w : Y → M) ↦ (lits i).Realize (Sum.elim v w))) :
    LTLTFormula.MealyRealizes M (dynamicController M_B part prov) (φ.map lits) := by
  rw [LTLTFormula.mealyRealizes_iff]
  intro env
  have hreal := (MealyMachine.realizes_iff _ _ _).mp
    (CslibFrontier.Logics.Temporal.dynamicController_realizes habs hMB prov) env
  exact (LTLTFormula.satisfies_map_lits_iff lits _ φ).mpr hreal

/-- First-order runtime query satisfiability theorem: at every timestep `t`, the existential formula
`providerQuery lits c_t` constructed from the Boolean controller's output `c_t` is guaranteed to be
realized in `M` at `env t`. -/
theorem LTLTFormula.dynamicController_providerQuery_realize [Finite Y] {Q : Type w} {K m : ℕ}
    {M : Type u₃} [L.Structure M] (lits : Fin m → L.Formula (X ⊕ Y)) (φ : LTLFormula (Fin m))
    (part : (X → M) → Fin K) (allowed : Fin K → List (Fin m → Bool))
    (habs : IsSoundAbstraction (fun i v w ↦ (lits i).Realize (Sum.elim v w)) part allowed)
    (M_B : MealyMachine Q (Fin K → Bool) (Fin m → Bool))
    (hMB : M_B.Realizes boolAtomEval (booleanize φ allowed))
    (env : ωSequence (X → M)) (t : ℕ) :
    (providerQuery lits (M_B.outSeq (env.map (oneHot ∘ part)) t)).Realize (env t) := by
  rw [realize_providerQuery_iff]
  exact dynamicController_query_satisfiable habs hMB env t

end FirstOrderDynamicSynthesis

end CslibFrontier.Logics.Temporal
