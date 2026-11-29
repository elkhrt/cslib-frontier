module

public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.DecisionTree.Leaves
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Logics.Propositional.DNF
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.QueryComplexity.SensitivityBounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Monochromatic subcube cover number, DNF/CNF size, and deterministic decision tree size

This file defines monochromatic subcubes, monochromatic subcube covers, the cover number
`coverNumber`, minimum DNF and CNF sizes (`dnfSize`, `cnfSize`), and deterministic decision tree
leaf-count size (`detTreeSize`) for Boolean functions. It establishes the equivalence between
one-sided cover numbers and DNF/CNF size, the Ehrenfeucht–Haussler rank upper bound relating
decision tree size to cover number, and sensitivity-based upper bounds on decision tree and DNF
size.

## Main definitions

- `IsMonoSubcube`, `IsMonoCover`, `coverNumberFor`, `coverNumber`: monochromatic subcube covers
  and minimum cover size.
- `dnfSize`, `cnfSize`: minimum term/clause counts of DNF and CNF representations.
- `detTreeSize`: minimum leaf count of a deterministic decision tree computing a Boolean function.

## Main results

- `coverNumber_eq_sInf_total`: the sum of the 0- and 1-cover numbers equals the minimum total size
  of a monochromatic subcube cover of the Boolean cube.
- `dnfSize_eq_coverNumberFor_true`, `cnfSize_eq_coverNumberFor_false`: minimum DNF and CNF sizes
  coincide with the 1-cover and 0-cover numbers.
- `coverNumber_le_detTreeSize`: the cover number is at most the deterministic decision tree size.
- `detTreeSize_le_of_coverNumber`, `log_detTreeSize_le_of_coverNumber`: Ehrenfeucht–Haussler rank
  bound expressing deterministic decision tree size in terms of cover number and input dimension.
- `detTreeSize_le_two_pow_sensitivity_pow_six`, `dnfSize_le_sensitivity_pow_five`: upper bounds on
  deterministic decision tree size and DNF size in terms of sensitivity.
-/

public section

namespace CslibFrontier.Computability.DecisionTree

open Finset Cslib Cslib.BitString Cslib.DecisionTree Cslib.Logic.PL

variable {n : ℕ}

/-! ## Subcubes, cover number, DNF/CNF size, and deterministic tree size (Defs 20, 26; Obs 21) -/

/-- A partial assignment `ρ : PartialAssignment (Fin n)` represents a `b`-monochromatic subcube
for `f` when `f x = b` for every input `x` agreeing with `ρ`. -/
def IsMonoSubcube (f : BooleanFunction n) (b : Bool) (ρ : BitString.PartialAssignment (Fin n)) :
    Prop :=
  ∀ x : BitString n, ρ.Agrees x → f x = b

/-- A finite family `C` of partial assignments is a `b`-monochromatic cover of `f` if every
subcube in `C` is `b`-monochromatic and every `x` with `f x = b` lies in some `ρ ∈ C`. -/
def IsMonoCover (f : BooleanFunction n) (b : Bool)
    (C : Finset (BitString.PartialAssignment (Fin n))) : Prop :=
  (∀ ρ ∈ C, IsMonoSubcube f b ρ) ∧ ∀ x : BitString n, f x = b → ∃ ρ ∈ C, ρ.Agrees x

/-- Unfolding characterization of `IsMonoSubcube`. -/
theorem isMonoSubcube_iff {f : BooleanFunction n} {b : Bool}
    {ρ : BitString.PartialAssignment (Fin n)} :
    IsMonoSubcube f b ρ ↔ ∀ x : BitString n, ρ.Agrees x → f x = b := by rfl

/-- Unfolding characterization of `IsMonoCover`. -/
theorem isMonoCover_iff {f : BooleanFunction n} {b : Bool}
    {C : Finset (BitString.PartialAssignment (Fin n))} :
    IsMonoCover f b C ↔
      (∀ ρ ∈ C, IsMonoSubcube f b ρ) ∧ ∀ x : BitString n, f x = b → ∃ ρ ∈ C, ρ.Agrees x := by rfl

/-- The point subcube `{x}` as a partial assignment. -/
private def pointPA (x : BitString n) : BitString.PartialAssignment (Fin n) :=
  fun i => some (x i)

private theorem agrees_pointPA_iff (x y : BitString n) : (pointPA x).Agrees y ↔ y = x := by
  constructor
  · intro h; funext i; exact h i (x i) rfl
  · rintro rfl i b h; simp only [pointPA, Option.some.injEq] at h; exact h

/-- Every Boolean function admits a finite `b`-monochromatic cover (of point subcubes). -/
theorem exists_isMonoCover (f : BooleanFunction n) (b : Bool) :
    ∃ C : Finset (BitString.PartialAssignment (Fin n)), IsMonoCover f b C := by
  classical
  refine ⟨(Finset.univ.filter fun x : BitString n => f x = b).image pointPA, ?_, ?_⟩
  · intro ρ hρ x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hρ
    rw [(agrees_pointPA_iff y x).mp hx]
    exact (Finset.mem_filter.mp hy).2
  · intro x hfx
    exact ⟨pointPA x, Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfx⟩, rfl⟩,
      (agrees_pointPA_iff x x).mpr rfl⟩

/-- The minimum number of `b`-monochromatic subcubes needed to cover `f⁻¹(b)`. -/
noncomputable def coverNumberFor (f : BooleanFunction n) (b : Bool) : ℕ :=
  sInf {k : ℕ | ∃ C : Finset (BitString.PartialAssignment (Fin n)),
    IsMonoCover f b C ∧ C.card = k}

/-- Attainment of `coverNumberFor f b`. -/
theorem exists_isMonoCover_card_eq (f : BooleanFunction n) (b : Bool) :
    ∃ C : Finset (BitString.PartialAssignment (Fin n)),
      IsMonoCover f b C ∧ C.card = coverNumberFor f b := by
  obtain ⟨C₀, hC₀⟩ := exists_isMonoCover f b
  exact Nat.sInf_mem (s := {k | ∃ C, IsMonoCover f b C ∧ C.card = k}) ⟨C₀.card, C₀, hC₀, rfl⟩

/-- Upper-bound rule for `coverNumberFor f b`. -/
theorem coverNumberFor_le {f : BooleanFunction n} {b : Bool}
    {C : Finset (BitString.PartialAssignment (Fin n))} (hC : IsMonoCover f b C) :
    coverNumberFor f b ≤ C.card :=
  Nat.sInf_le ⟨C, hC, rfl⟩

/-- The cover number `Cov(f)` of a Boolean function `f`, equal to the minimum
number of monochromatic subcubes needed to cover `{0, 1}^n` (`Cov₀(f) + Cov₁(f)`). -/
noncomputable def coverNumber (f : BooleanFunction n) : ℕ :=
  coverNumberFor f false + coverNumberFor f true

/-- `coverNumber f` equals `coverNumberFor f false + coverNumberFor f true`. -/
theorem coverNumber_eq_add (f : BooleanFunction n) :
    coverNumber f = coverNumberFor f false + coverNumberFor f true := by rfl

/-- Every partial assignment is inhabited by at least one bit string. -/
theorem exists_agrees (ρ : BitString.PartialAssignment (Fin n)) : ∃ x : BitString n, ρ.Agrees x :=
  ⟨ρ.fill (fun _ => false), BitString.PartialAssignment.agrees_fill ρ _⟩

/-- `Cov(f) ≥ 1` since `{0, 1}^n` is nonempty. -/
theorem one_le_coverNumber (f : BooleanFunction n) : 1 ≤ coverNumber f := by
  obtain ⟨C₀, hC₀, hc₀⟩ := exists_isMonoCover_card_eq f false
  obtain ⟨C₁, hC₁, hc₁⟩ := exists_isMonoCover_card_eq f true
  rw [coverNumber_eq_add, ← hc₀, ← hc₁]
  let x₀ : BitString n := fun _ => false
  cases hx : f x₀
  · obtain ⟨ρ, hρ, _⟩ := hC₀.2 x₀ hx
    have : 0 < C₀.card := Finset.card_pos.mpr ⟨ρ, hρ⟩
    omega
  · obtain ⟨ρ, hρ, _⟩ := hC₁.2 x₀ hx
    have : 0 < C₁.card := Finset.card_pos.mpr ⟨ρ, hρ⟩
    omega

/-- `Cov(f)` equals the minimum cardinality of a finite family of
monochromatic subcubes covering all of `{0, 1}^n`. -/
theorem coverNumber_eq_sInf_total (f : BooleanFunction n) :
    coverNumber f =
      sInf {k : ℕ | ∃ C : Finset (BitString.PartialAssignment (Fin n)),
        (∀ ρ ∈ C, IsMonoSubcube f false ρ ∨ IsMonoSubcube f true ρ) ∧
        (∀ x : BitString n, ∃ ρ ∈ C, ρ.Agrees x) ∧ C.card = k} := by
  classical
  apply le_antisymm
  · refine le_csInf ?_ ?_
    · obtain ⟨C₀, hC₀⟩ := exists_isMonoCover f false
      obtain ⟨C₁, hC₁⟩ := exists_isMonoCover f true
      refine ⟨(C₀ ∪ C₁).card, C₀ ∪ C₁, ?_, ?_, rfl⟩
      · intro ρ hρ
        rcases Finset.mem_union.mp hρ with h | h
        · exact Or.inl (hC₀.1 ρ h)
        · exact Or.inr (hC₁.1 ρ h)
      · intro x
        cases hx : f x
        · obtain ⟨ρ, hρ, ha⟩ := hC₀.2 x hx
          exact ⟨ρ, Finset.mem_union_left _ hρ, ha⟩
        · obtain ⟨ρ, hρ, ha⟩ := hC₁.2 x hx
          exact ⟨ρ, Finset.mem_union_right _ hρ, ha⟩
    · rintro k ⟨C, hmono, hcov, rfl⟩
      set C₀ := C.filter (IsMonoSubcube f false)
      set C₁ := C.filter (IsMonoSubcube f true)
      have hdisj : Disjoint C₀ C₁ := by
        refine Finset.disjoint_filter.mpr fun ρ _ h0 h1 => ?_
        obtain ⟨x, hx⟩ := exists_agrees ρ
        have hfx0 := h0 x hx
        have hfx1 := h1 x hx
        simp_all
      have hcov0 : IsMonoCover f false C₀ := by
        refine ⟨fun ρ hρ => (Finset.mem_filter.mp hρ).2, fun x hfx => ?_⟩
        obtain ⟨ρ, hρ, ha⟩ := hcov x
        refine ⟨ρ, Finset.mem_filter.mpr ⟨hρ, ?_⟩, ha⟩
        rcases hmono ρ hρ with h0 | h1
        · exact h0
        · exfalso; have := h1 x ha; simp_all
      have hcov1 : IsMonoCover f true C₁ := by
        refine ⟨fun ρ hρ => (Finset.mem_filter.mp hρ).2, fun x hfx => ?_⟩
        obtain ⟨ρ, hρ, ha⟩ := hcov x
        refine ⟨ρ, Finset.mem_filter.mpr ⟨hρ, ?_⟩, ha⟩
        rcases hmono ρ hρ with h0 | h1
        · exfalso; have := h0 x ha; simp_all
        · exact h1
      calc coverNumber f
          = coverNumberFor f false + coverNumberFor f true := rfl
        _ ≤ C₀.card + C₁.card := Nat.add_le_add (coverNumberFor_le hcov0) (coverNumberFor_le hcov1)
        _ = (C₀ ∪ C₁).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ C.card := Finset.card_le_card (Finset.union_subset
            (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  · obtain ⟨C₀, hC₀, hc₀⟩ := exists_isMonoCover_card_eq f false
    obtain ⟨C₁, hC₁, hc₁⟩ := exists_isMonoCover_card_eq f true
    have hle : (C₀ ∪ C₁).card ≤ C₀.card + C₁.card := Finset.card_union_le C₀ C₁
    refine (Nat.sInf_le (s := {k : ℕ | ∃ C : Finset (BitString.PartialAssignment (Fin n)),
        (∀ ρ ∈ C, IsMonoSubcube f false ρ ∨ IsMonoSubcube f true ρ) ∧
        (∀ x : BitString n, ∃ ρ ∈ C, ρ.Agrees x) ∧ C.card = k})
        ⟨C₀ ∪ C₁, ?_, ?_, rfl⟩).trans (by rw [coverNumber_eq_add, ← hc₀, ← hc₁]; exact hle)
    · intro ρ hρ
      rcases Finset.mem_union.mp hρ with h | h
      · exact Or.inl (hC₀.1 ρ h)
      · exact Or.inr (hC₁.1 ρ h)
    · intro x
      cases hx : f x
      · obtain ⟨ρ, hρ, ha⟩ := hC₀.2 x hx
        exact ⟨ρ, Finset.mem_union_left _ hρ, ha⟩
      · obtain ⟨ρ, hρ, ha⟩ := hC₁.2 x hx
        exact ⟨ρ, Finset.mem_union_right _ hρ, ha⟩

/-- Minimum number of terms in a DNF formula computing `f`. -/
noncomputable def dnfSize (f : BooleanFunction n) : ℕ :=
  sInf {k : ℕ | ∃ φ : DNF (Fin n), (∀ x : BitString n, φ.eval x = f x) ∧ φ.length = k}

/-- Minimum number of clauses in a CNF formula computing `f`. -/
noncomputable def cnfSize (f : BooleanFunction n) : ℕ :=
  sInf {k : ℕ | ∃ ψ : CNF (Fin n), (∀ x : BitString n, ψ.eval x = f x) ∧ ψ.length = k}

/-- Convert a partial assignment `ρ` to a conjunction (term) of literals. -/
private noncomputable def paToTerm (ρ : BitString.PartialAssignment (Fin n)) : Term (Fin n) :=
  (Finset.univ : Finset (Fin n)).toList.filterMap fun i => (ρ i).map fun b => (i, b)

private theorem eval_paToTerm_iff (ρ : BitString.PartialAssignment (Fin n)) (x : BitString n) :
    (paToTerm ρ).eval x = true ↔ ρ.Agrees x := by
  rw [Term.eval_eq_true_iff]
  constructor
  · intro h i b hρ
    have hmem : (i, b) ∈ paToTerm ρ := by
      unfold paToTerm
      rw [List.mem_filterMap]
      exact ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), by simp [hρ]⟩
    exact h (i, b) hmem
  · intro h l hl
    unfold paToTerm at hl
    rw [List.mem_filterMap] at hl
    obtain ⟨i, _, hi⟩ := hl
    cases hρ : ρ i with
    | none => simp only [hρ, Option.map_none, reduceCtorEq] at hi
    | some b =>
      simp only [hρ, Option.map_some, Option.some.injEq] at hi
      subst hi
      exact h i b hρ

/-- Extract a partial assignment from a satisfiable term `t`. -/
private def termToPA (t : Term (Fin n)) : BitString.PartialAssignment (Fin n) :=
  fun i => t.lookup i

private theorem mem_of_lookup_eq_some {α β : Type*} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {a : α} {b : β}, l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by simp at h
  | (k, v) :: tl, a, b, h => by
    simp only [List.lookup_cons] at h
    cases hka : (a == k) with
    | true =>
      simp only [hka, Option.some.injEq] at h
      have heq : a = k := beq_iff_eq.mp hka
      subst heq h
      exact List.mem_cons_self
    | false =>
      simp only [hka] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some h)

private theorem eval_term_iff_agrees_termToPA {t : Term (Fin n)} {x₀ : BitString n}
    (hsat : t.eval x₀ = true) (x : BitString n) :
    t.eval x = true ↔ (termToPA t).Agrees x := by
  rw [Term.eval_eq_true_iff] at hsat ⊢
  constructor
  · intro h i b hlook
    have hmem : (i, b) ∈ t := mem_of_lookup_eq_some hlook
    exact h (i, b) hmem
  · intro h l hl
    obtain ⟨i, b⟩ := l
    have hxi : x₀ i = b := hsat (i, b) hl
    cases hlook : t.lookup i with
    | none =>
      exfalso
      have hne := List.lookup_eq_none_iff.mp hlook (i, b) hl
      simp at hne
    | some c =>
      have hmem : (i, c) ∈ t := mem_of_lookup_eq_some hlook
      have hxc : x₀ i = c := hsat (i, c) hmem
      have hbc : b = c := hxi.symm.trans hxc
      rw [hbc]
      exact h i c hlook

/-- **DNF/CNF equivalence (DNF)**: `DNFSize(f) = Cov₁(f)`. -/
theorem dnfSize_eq_coverNumberFor_true (f : BooleanFunction n) :
    dnfSize f = coverNumberFor f true := by
  classical
  apply le_antisymm
  · obtain ⟨C, hC, hcard⟩ := exists_isMonoCover_card_eq f true
    let φ : DNF (Fin n) := C.toList.map paToTerm
    have heval : ∀ x : BitString n, φ.eval x = f x := fun x => by
      rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff]
      constructor
      · rintro ⟨t, ht, htx⟩
        obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp ht
        exact hC.1 ρ (Finset.mem_toList.mp hρ) x ((eval_paToTerm_iff ρ x).mp htx)
      · intro hfx
        obtain ⟨ρ, hρ, ha⟩ := hC.2 x hfx
        exact ⟨paToTerm ρ, List.mem_map.mpr ⟨ρ, Finset.mem_toList.mpr hρ, rfl⟩,
          (eval_paToTerm_iff ρ x).mpr ha⟩
    have hlen : φ.length = coverNumberFor f true := by
      simp [φ, hcard]
    exact Nat.sInf_le ⟨φ, heval, hlen⟩
  · refine le_csInf ?_ ?_
    · obtain ⟨C, hC⟩ := exists_isMonoCover f true
      let φ : DNF (Fin n) := C.toList.map paToTerm
      refine ⟨φ.length, φ, fun x => ?_, rfl⟩
      rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff]
      constructor
      · rintro ⟨t, ht, htx⟩
        obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp ht
        exact hC.1 ρ (Finset.mem_toList.mp hρ) x ((eval_paToTerm_iff ρ x).mp htx)
      · intro hfx
        obtain ⟨ρ, hρ, ha⟩ := hC.2 x hfx
        exact ⟨paToTerm ρ, List.mem_map.mpr ⟨ρ, Finset.mem_toList.mpr hρ, rfl⟩,
          (eval_paToTerm_iff ρ x).mpr ha⟩
    · rintro k ⟨φ, heval, rfl⟩
      let φ_sat : List (Term (Fin n)) :=
        φ.filter fun t => decide (∃ x : BitString n, t.eval x = true)
      let C : Finset (BitString.PartialAssignment (Fin n)) := (φ_sat.map termToPA).toFinset
      have hcov : IsMonoCover f true C := by
        refine ⟨?_, ?_⟩
        · intro ρ hρ x hx
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hρ)
          obtain ⟨htφ, hsat⟩ := List.mem_filter.mp ht
          obtain ⟨x₀, hx₀⟩ := of_decide_eq_true hsat
          have htx : t.eval x = true := (eval_term_iff_agrees_termToPA hx₀ x).mpr hx
          rw [← heval x, DNF.eval_eq_true_iff]
          exact ⟨t, htφ, htx⟩
        · intro x hfx
          rw [← heval x, DNF.eval_eq_true_iff] at hfx
          obtain ⟨t, htφ, htx⟩ := hfx
          have htsat : t ∈ φ_sat := List.mem_filter.mpr ⟨htφ, decide_eq_true ⟨x, htx⟩⟩
          exact ⟨termToPA t, List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, htsat, rfl⟩),
            (eval_term_iff_agrees_termToPA htx x).mp htx⟩
      calc coverNumberFor f true
          ≤ C.card := coverNumberFor_le hcov
        _ ≤ (φ_sat.map termToPA).length := List.toFinset_card_le _
        _ = φ_sat.length := List.length_map _
        _ ≤ φ.length := List.length_filter_le _ _

/-- **DNF/CNF equivalence (CNF)**: `CNFSize(f) = Cov₀(f)`. -/
theorem cnfSize_eq_coverNumberFor_false (f : BooleanFunction n) :
    cnfSize f = coverNumberFor f false := by
  have hdnf_not : dnfSize (fun x => !f x) = coverNumberFor f false := by
    rw [dnfSize_eq_coverNumberFor_true]
    unfold coverNumberFor
    congr 1; ext k; simp only [Set.mem_ofPred_eq]
    refine exists_congr fun C => and_congr_left fun _ => ?_
    simp only [isMonoCover_iff, isMonoSubcube_iff, Bool.not_eq_true']
  rw [← hdnf_not]
  unfold cnfSize dnfSize
  congr 1; ext k; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ψ, hψ, hlen⟩
    refine ⟨ψ.negate, fun x => ?_, by simp [CNF.negate, hlen]⟩
    rw [CNF.eval_negate, hψ]
  · rintro ⟨φ, hφ, hlen⟩
    refine ⟨φ.negate, fun x => ?_, by simp [DNF.negate, hlen]⟩
    rw [DNF.eval_negate, hφ, Bool.not_not]

/-- `DNFSize(f) ≤ Cov(f)`. -/
theorem dnfSize_le_coverNumber (f : BooleanFunction n) : dnfSize f ≤ coverNumber f := by
  rw [dnfSize_eq_coverNumberFor_true, coverNumber_eq_add]
  omega

/-- `CNFSize(f) ≤ Cov(f)`. -/
theorem cnfSize_le_coverNumber (f : BooleanFunction n) : cnfSize f ≤ coverNumber f := by
  rw [cnfSize_eq_coverNumberFor_false, coverNumber_eq_add]
  omega

/-- The deterministic decision tree size `DSize(f)` is the minimum number of
leaves of a deterministic decision tree computing `f`. -/
noncomputable def detTreeSize (f : BooleanFunction n) : ℕ :=
  sInf {k : ℕ | ∃ t : DecisionTree (Fin n) Bool, t.Computes f ∧ t.leafCount = k}

/-- Every Boolean function on `Fin n` is computed by a deterministic tree of depth `≤ n`. -/
private def fullTree :
    ℕ → BooleanFunction n → BitString.PartialAssignment (Fin n) → DecisionTree (Fin n) Bool
  | 0, f, ρ => .leaf (f (ρ.fill (fun _ => false)))
  | m + 1, f, ρ =>
    if h : m < n then
      .node ⟨m, h⟩
        (fullTree m f (Function.update ρ ⟨m, h⟩ (some false)))
        (fullTree m f (Function.update ρ ⟨m, h⟩ (some true)))
    else fullTree m f ρ

private theorem eval_fullTree (m : ℕ) (f : BooleanFunction n)
    (ρ : BitString.PartialAssignment (Fin n)) (x : BitString n)
    (hag : ρ.Agrees x) (hrest : ∀ i : Fin n, m ≤ i.1 → ρ i = some (x i)) :
    (fullTree m f ρ).eval x = f x := by
  induction m generalizing ρ with
  | zero =>
    simp only [fullTree, eval_leaf]
    congr 1; funext i
    exact BitString.PartialAssignment.fill_of_eq_some (hrest i (Nat.zero_le _)) _
  | succ m ih =>
    simp only [fullTree]
    split_ifs with h
    · simp only [eval_node]
      cases hxm : x ⟨m, h⟩
      · simp only [Bool.cond_false]
        refine ih _ ?_ ?_
        · intro i b hi
          by_cases him : i = ⟨m, h⟩
          · subst him; simp only [Function.update_self, Option.some.injEq] at hi; rw [← hi, hxm]
          · rw [Function.update_of_ne him] at hi; exact hag i b hi
        · intro i hi
          by_cases him : i = ⟨m, h⟩
          · subst him; simp [hxm]
          · rw [Function.update_of_ne him]
            exact hrest i (by have : i.1 ≠ m := fun he => him (Fin.ext he); omega)
      · simp only [Bool.cond_true]
        refine ih _ ?_ ?_
        · intro i b hi
          by_cases him : i = ⟨m, h⟩
          · subst him; simp only [Function.update_self, Option.some.injEq] at hi; rw [← hi, hxm]
          · rw [Function.update_of_ne him] at hi; exact hag i b hi
        · intro i hi
          by_cases him : i = ⟨m, h⟩
          · subst him; simp [hxm]
          · rw [Function.update_of_ne him]
            exact hrest i (by have : i.1 ≠ m := fun he => him (Fin.ext he); omega)
    · exact ih ρ hag fun i hi => hrest i (by omega)

/-- Existence of a deterministic decision tree computing `f`. -/
theorem exists_decisionTree_computes (f : BooleanFunction n) :
    ∃ t : DecisionTree (Fin n) Bool, t.Computes f :=
  ⟨fullTree n f BitString.PartialAssignment.empty, fun x =>
    eval_fullTree n f _ x (BitString.PartialAssignment.agrees_empty x) fun i hi =>
      absurd hi (not_le_of_gt i.2)⟩

/-- Attainment of `detTreeSize f`. -/
theorem exists_decisionTree_leafCount_eq (f : BooleanFunction n) :
    ∃ t : DecisionTree (Fin n) Bool, t.Computes f ∧ t.leafCount = detTreeSize f := by
  obtain ⟨t₀, ht₀⟩ := exists_decisionTree_computes f
  exact Nat.sInf_mem (s := {k | ∃ t : DecisionTree (Fin n) Bool, t.Computes f ∧ t.leafCount = k})
    ⟨t₀.leafCount, t₀, ht₀, rfl⟩

/-- Upper-bound rule for `detTreeSize f`. -/
theorem detTreeSize_le {f : BooleanFunction n} {t : DecisionTree (Fin n) Bool}
    (ht : t.Computes f) : detTreeSize f ≤ t.leafCount :=
  Nat.sInf_le ⟨t, ht, rfl⟩

/-- `1 ≤ DSize(f)`. -/
theorem one_le_detTreeSize (f : BooleanFunction n) : 1 ≤ detTreeSize f := by
  obtain ⟨t, _, hc⟩ := exists_decisionTree_leafCount_eq f
  rw [← hc]
  exact t.leafCount_pos

/-- Collect the partial assignments along all consistent root-to-leaf paths of a decision tree,
labelled by the leaf output. -/
def treeLeafSubcubesAux : DecisionTree (Fin n) Bool →
    BitString.PartialAssignment (Fin n) → List (BitString.PartialAssignment (Fin n) × Bool)
  | .leaf b, ρ => [(ρ, b)]
  | .node i l r, ρ =>
    match ρ i with
    | some false => treeLeafSubcubesAux l ρ
    | some true => treeLeafSubcubesAux r ρ
    | none =>
      treeLeafSubcubesAux l (Function.update ρ i (some false)) ++
        treeLeafSubcubesAux r (Function.update ρ i (some true))

/-- All consistent root-to-leaf subcubes of a decision tree `t`, paired with their leaf outputs. -/
def treeLeafSubcubes (t : DecisionTree (Fin n) Bool) :
    List (BitString.PartialAssignment (Fin n) × Bool) :=
  treeLeafSubcubesAux t BitString.PartialAssignment.empty

theorem treeLeafSubcubes_eq (t : DecisionTree (Fin n) Bool) :
    treeLeafSubcubes t = treeLeafSubcubesAux t BitString.PartialAssignment.empty := by rfl

theorem treeLeafSubcubesAux_length_le (t : DecisionTree (Fin n) Bool)
    (ρ : BitString.PartialAssignment (Fin n)) :
    (treeLeafSubcubesAux t ρ).length ≤ t.leafCount := by
  induction t generalizing ρ with
  | leaf b => simp [treeLeafSubcubesAux, leafCount]
  | node i l r ihl ihr =>
    simp only [treeLeafSubcubesAux, leafCount]
    cases h : ρ i with
    | none =>
      simp only [List.length_append]
      exact Nat.add_le_add (ihl _) (ihr _)
    | some b =>
      cases b
      · exact (ihl ρ).trans (Nat.le_add_right _ _)
      · exact (ihr ρ).trans (Nat.le_add_left _ _)

theorem treeLeafSubcubes_length_le (t : DecisionTree (Fin n) Bool) :
    (treeLeafSubcubes t).length ≤ t.leafCount :=
  treeLeafSubcubesAux_length_le t BitString.PartialAssignment.empty

theorem treeLeafSubcubesAux_spec (t : DecisionTree (Fin n) Bool)
    (ρ : BitString.PartialAssignment (Fin n)) :
    (∀ p ∈ treeLeafSubcubesAux t ρ,
      p.1.Extends ρ ∧ ∀ x : BitString n, p.1.Agrees x → t.eval x = p.2) ∧
    (∀ x : BitString n, ρ.Agrees x →
      ∃ p ∈ treeLeafSubcubesAux t ρ,
        p.1.Agrees x ∧ t.eval x = p.2 ∧
          ∀ y : BitString n, p.1.Agrees y → ∀ i ∈ t.queries x, y i = x i) := by
  induction t generalizing ρ with
  | leaf b =>
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [treeLeafSubcubesAux, List.mem_singleton] at hp
      subst hp
      exact ⟨BitString.PartialAssignment.Extends.refl ρ, fun _ _ => rfl⟩
    · intro x hx
      refine ⟨(ρ, b), by simp [treeLeafSubcubesAux], hx, rfl, fun y _ i hi => ?_⟩
      simp [queries] at hi
  | node i l r ihl ihr =>
    simp only [treeLeafSubcubesAux]
    cases h : ρ i with
    | none =>
      have hupd_ext : ∀ b : Bool,
          BitString.PartialAssignment.Extends (Function.update ρ i (some b)) ρ := fun b j c hj => by
        by_cases hji : j = i
        · subst hji; rw [h] at hj; exact absurd hj (by simp)
        · rw [Function.update_of_ne hji]; exact hj
      obtain ⟨hsl, hcl⟩ := ihl (Function.update ρ i (some false))
      obtain ⟨hsr, hcr⟩ := ihr (Function.update ρ i (some true))
      refine ⟨?_, ?_⟩
      · intro p hp
        rcases List.mem_append.mp hp with hpl | hpr
        · obtain ⟨hext, hev⟩ := hsl p hpl
          refine ⟨hext.trans (hupd_ext false), fun x hx => ?_⟩
          have hxi : x i = false := hx i false (hext i false (by simp))
          simp [eval_node, hxi, hev x hx]
        · obtain ⟨hext, hev⟩ := hsr p hpr
          refine ⟨hext.trans (hupd_ext true), fun x hx => ?_⟩
          have hxi : x i = true := hx i true (hext i true (by simp))
          simp [eval_node, hxi, hev x hx]
      · intro x hx
        cases hxi : x i
        · have hx' : BitString.PartialAssignment.Agrees (Function.update ρ i (some false)) x :=
              fun j c hj => by
            by_cases hji : j = i
            · subst hji; simp only [Function.update_self, Option.some.injEq] at hj; rw [← hj, hxi]
            · rw [Function.update_of_ne hji] at hj; exact hx j c hj
          obtain ⟨p, hp, hpa, hpe, hpq⟩ := hcl x hx'
          refine ⟨p, List.mem_append_left _ hp, hpa, by simp [eval_node, hxi, hpe],
            fun y hy j hj => ?_⟩
          simp only [queries, hxi, Bool.cond_false, Finset.mem_insert] at hj
          rcases hj with rfl | hj'
          · have hext := (hsl p hp).1
            rw [hy j false (hext j false (by simp)), hxi]
          · exact hpq y hy j hj'
        · have hx' : BitString.PartialAssignment.Agrees (Function.update ρ i (some true)) x :=
              fun j c hj => by
            by_cases hji : j = i
            · subst hji; simp only [Function.update_self, Option.some.injEq] at hj; rw [← hj, hxi]
            · rw [Function.update_of_ne hji] at hj; exact hx j c hj
          obtain ⟨p, hp, hpa, hpe, hpq⟩ := hcr x hx'
          refine ⟨p, List.mem_append_right _ hp, hpa, by simp [eval_node, hxi, hpe],
            fun y hy j hj => ?_⟩
          simp only [queries, hxi, Bool.cond_true, Finset.mem_insert] at hj
          rcases hj with rfl | hj'
          · have hext := (hsr p hp).1
            rw [hy j true (hext j true (by simp)), hxi]
          · exact hpq y hy j hj'
    | some b =>
      cases b
      · obtain ⟨hsl, hcl⟩ := ihl ρ
        refine ⟨?_, ?_⟩
        · intro p hp
          obtain ⟨hext, hev⟩ := hsl p hp
          refine ⟨hext, fun x hx => ?_⟩
          have hxi : x i = false := hx i false (hext i false h)
          simp [eval_node, hxi, hev x hx]
        · intro x hx
          have hxi : x i = false := hx i false h
          obtain ⟨p, hp, hpa, hpe, hpq⟩ := hcl x hx
          refine ⟨p, hp, hpa, by simp [eval_node, hxi, hpe], fun y hy j hj => ?_⟩
          simp only [queries, hxi, Bool.cond_false, Finset.mem_insert] at hj
          rcases hj with rfl | hj'
          · rw [hy j false ((hsl p hp).1 j false h), hxi]
          · exact hpq y hy j hj'
      · obtain ⟨hsr, hcr⟩ := ihr ρ
        refine ⟨?_, ?_⟩
        · intro p hp
          obtain ⟨hext, hev⟩ := hsr p hp
          refine ⟨hext, fun x hx => ?_⟩
          have hxi : x i = true := hx i true (hext i true h)
          simp [eval_node, hxi, hev x hx]
        · intro x hx
          have hxi : x i = true := hx i true h
          obtain ⟨p, hp, hpa, hpe, hpq⟩ := hcr x hx
          refine ⟨p, hp, hpa, by simp [eval_node, hxi, hpe], fun y hy j hj => ?_⟩
          simp only [queries, hxi, Bool.cond_true, Finset.mem_insert] at hj
          rcases hj with rfl | hj'
          · rw [hy j true ((hsr p hp).1 j true h), hxi]
          · exact hpq y hy j hj'

/-- Every leaf of a deterministic decision tree computing `f` defines a monochromatic subcube,
so `Cov(f) ≤ DSize(f)`. -/
theorem coverNumber_le_detTreeSize (f : BooleanFunction n) :
    coverNumber f ≤ detTreeSize f := by
  classical
  obtain ⟨t, ht, hcard⟩ := exists_decisionTree_leafCount_eq f
  obtain ⟨hsound, hcomp⟩ := treeLeafSubcubesAux_spec t BitString.PartialAssignment.empty
  let C : Finset (BitString.PartialAssignment (Fin n)) :=
    ((treeLeafSubcubes t).map Prod.fst).toFinset
  have hmono : ∀ ρ ∈ C, IsMonoSubcube f false ρ ∨ IsMonoSubcube f true ρ := by
    intro ρ hρ
    obtain ⟨⟨σ, b⟩, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hρ)
    have hev := (hsound (σ, b) hp).2
    cases b
    · left; intro x hx; rw [← ht x]; exact hev x hx
    · right; intro x hx; rw [← ht x]; exact hev x hx
  have hcov : ∀ x : BitString n, ∃ ρ ∈ C, ρ.Agrees x := by
    intro x
    obtain ⟨p, hp, hpa, _, _⟩ := hcomp x (BitString.PartialAssignment.agrees_empty x)
    exact ⟨p.1, List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩), hpa⟩
  rw [coverNumber_eq_sInf_total, ← hcard]
  calc sInf _ ≤ C.card := Nat.sInf_le
        (s := {k : ℕ | ∃ C : Finset (BitString.PartialAssignment (Fin n)),
          (∀ ρ ∈ C, IsMonoSubcube f false ρ ∨ IsMonoSubcube f true ρ) ∧
          (∀ x : BitString n, ∃ ρ ∈ C, ρ.Agrees x) ∧ C.card = k})
        ⟨C, hmono, hcov, rfl⟩
    _ ≤ ((treeLeafSubcubes t).map Prod.fst).length := List.toFinset_card_le _
    _ = (treeLeafSubcubes t).length := List.length_map _
    _ ≤ t.leafCount := treeLeafSubcubes_length_le t

/-- `DNFSize(f) ≤ DSize(f)`. -/
theorem dnfSize_le_detTreeSize (f : BooleanFunction n) : dnfSize f ≤ detTreeSize f :=
  (dnfSize_le_coverNumber f).trans (coverNumber_le_detTreeSize f)

/-- `DSize(f) ≤ 2 ^ D(f)`. -/
theorem detTreeSize_le_two_pow_complexity (f : BooleanFunction n) :
    detTreeSize f ≤ 2 ^ DecisionTree.complexity f := by
  obtain ⟨t, ht, hd⟩ := DecisionTree.exists_computes_depth_eq_complexity f
  exact (detTreeSize_le ht).trans (hd ▸ t.leafCount_le_two_pow_depth)

/-! ## Ehrenfeucht–Haussler rank bound: Ehrenfeucht–Haussler bound (`DSize` from `Cov`) -/

/-- One shrinking step `m ↦ m - ⌈m / L⌉` for the Ehrenfeucht–Haussler rank potential. -/
private def shrinkStep (L m : ℕ) : ℕ :=
  m - (m + L - 1) / L

private theorem shrinkStep_lt {L m : ℕ} (hL : 1 ≤ L) (hm : 1 ≤ m) :
    shrinkStep L m < m := by
  unfold shrinkStep
  have hq : 1 ≤ (m + L - 1) / L := Nat.div_pos (by omega) hL
  omega

private theorem shrinkStep_mono {L m₁ m₂ : ℕ} (hL : 1 ≤ L) (h : m₁ ≤ m₂) :
    shrinkStep L m₁ ≤ shrinkStep L m₂ := by
  unfold shrinkStep
  have hdiv : ∀ a b : ℕ, a ≤ b → a - (a + L - 1) / L ≤ b - (b + L - 1) / L := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step k _ ih =>
      refine ih.trans ?_
      rw [Nat.succ_eq_add_one]
      have hinc : (k + 1 + L - 1) / L ≤ (k + L - 1) / L + 1 := by
        have : k + 1 + L - 1 ≤ (k + L - 1) + L := by omega
        calc (k + 1 + L - 1) / L ≤ ((k + L - 1) + L) / L := Nat.div_le_div_right this
          _ = (k + L - 1) / L + 1 := Nat.add_div_right _ hL
      omega
  exact hdiv m₁ m₂ h

private theorem mul_shrinkStep_le {L m : ℕ} (hL : 1 ≤ L) :
    L * shrinkStep L m ≤ (L - 1) * m := by
  unfold shrinkStep
  have hceil : m ≤ L * ((m + L - 1) / L) := by
    have hmod := Nat.div_add_mod (m + L - 1) L
    have hlt := Nat.mod_lt (m + L - 1) hL
    omega
  rw [Nat.mul_sub, Nat.sub_mul, one_mul]
  omega

/-- Number of shrinking steps `m ↦ m - ⌈m / L⌉` needed to reach `0`. -/
private def shrinkSteps (L : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    if hL : 1 ≤ L then
      1 + shrinkSteps L (shrinkStep L (m + 1))
    else 0
termination_by m => m
decreasing_by
  exact shrinkStep_lt hL (Nat.succ_pos m)

private theorem shrinkSteps_zero (L : ℕ) : shrinkSteps L 0 = 0 := by
  simp [shrinkSteps]

private theorem shrinkSteps_succ {L m : ℕ} (hL : 1 ≤ L) :
    shrinkSteps L (m + 1) = 1 + shrinkSteps L (shrinkStep L (m + 1)) := by
  simp [shrinkSteps, hL]

private theorem shrinkSteps_mono {L : ℕ} (hL : 1 ≤ L) : Monotone (shrinkSteps L) := by
  intro a b hab
  induction b using Nat.strong_induction_on generalizing a with
  | _ b ih =>
    rcases a with _ | a
    · rw [shrinkSteps_zero]; exact Nat.zero_le _
    · rcases b with _ | b
      · omega
      · rw [shrinkSteps_succ hL, shrinkSteps_succ hL]
        refine Nat.add_le_add_left ?_ 1
        exact ih (shrinkStep L (b + 1)) (shrinkStep_lt hL (Nat.succ_pos b))
          (shrinkStep_mono hL hab)

private theorem two_mul_pred_pow_le_pow {L : ℕ} (hL : 1 ≤ L) :
    2 * (L - 1) ^ L ≤ L ^ L := by
  have haux : ∀ k : ℕ, 1 ≤ k → (L - 1) ^ k + k * (L - 1) ^ (k - 1) ≤ L ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · simp; omega
      · have hstep : (L - 1) ^ (k + 1) + (k + 1) * (L - 1) ^ k ≤ L ^ (k + 1) := by
          simpa only [Nat.add_sub_cancel] using ih (Nat.succ_pos k)
        have hL' : L = (L - 1) + 1 := by omega
        calc (L - 1) ^ (k + 2) + (k + 2) * (L - 1) ^ (k + 1)
            = ((L - 1) ^ (k + 1) + (k + 1) * (L - 1) ^ k) * (L - 1) +
                (L - 1) ^ (k + 1) := by ring
          _ ≤ L ^ (k + 1) * (L - 1) + ((L - 1) ^ (k + 1) + (k + 1) * (L - 1) ^ k) := by
              have h1 := Nat.mul_le_mul_right (L - 1) hstep
              omega
          _ ≤ L ^ (k + 1) * (L - 1) + L ^ (k + 1) := Nat.add_le_add_left hstep _
          _ = L ^ (k + 1) * ((L - 1) + 1) := by ring
          _ = L ^ (k + 2) := by rw [← hL']; ring
  have h1 := haux L hL
  calc 2 * (L - 1) ^ L
      = (L - 1) ^ L + (L - 1) * (L - 1) ^ (L - 1) := by
        cases L with
        | zero => omega
        | succ L' => simp [pow_succ']; ring
    _ ≤ (L - 1) ^ L + L * (L - 1) ^ (L - 1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le L 1)) _
    _ ≤ L ^ L := h1

private theorem iter_shrinkStep_le_half {L m : ℕ} (hL : 1 ≤ L) :
    (shrinkStep L)^[L] m ≤ m / 2 := by
  have hpow : ∀ k : ℕ, L ^ k * (shrinkStep L)^[k] m ≤ (L - 1) ^ k * m := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ', pow_succ']
      calc L * L ^ k * shrinkStep L ((shrinkStep L)^[k] m)
          = L ^ k * (L * shrinkStep L ((shrinkStep L)^[k] m)) := by ring
        _ ≤ L ^ k * ((L - 1) * (shrinkStep L)^[k] m) :=
            Nat.mul_le_mul_left _ (mul_shrinkStep_le hL)
        _ = (L - 1) * (L ^ k * (shrinkStep L)^[k] m) := by ring
        _ ≤ (L - 1) * ((L - 1) ^ k * m) := Nat.mul_le_mul_left _ ih
        _ = (L - 1) * (L - 1) ^ k * m := by ring
  have h2 : L ^ L * (2 * (shrinkStep L)^[L] m) ≤ L ^ L * m := by
    calc L ^ L * (2 * (shrinkStep L)^[L] m)
        = 2 * (L ^ L * (shrinkStep L)^[L] m) := by ring
      _ ≤ 2 * ((L - 1) ^ L * m) := Nat.mul_le_mul_left 2 (hpow L)
      _ = (2 * (L - 1) ^ L) * m := by ring
      _ ≤ L ^ L * m := Nat.mul_le_mul_right m (two_mul_pred_pow_le_pow hL)
  have hmul : 2 * (shrinkStep L)^[L] m ≤ m :=
    Nat.le_of_mul_le_mul_left h2 (Nat.pow_pos hL)
  omega

private theorem shrinkSteps_le_add_iter {L : ℕ} (hL : 1 ≤ L) (k m : ℕ) :
    shrinkSteps L m ≤ k + shrinkSteps L ((shrinkStep L)^[k] m) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    rcases m with _ | m
    · rw [shrinkSteps_zero]; exact Nat.zero_le _
    · rw [shrinkSteps_succ hL]
      have h1 := ih (shrinkStep L (m + 1))
      omega

private theorem shrinkSteps_le_mul_clog {L m : ℕ} (hL : 1 ≤ L) :
    shrinkSteps L m ≤ L * (Nat.clog 2 m + 1) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · rw [shrinkSteps_zero]; exact Nat.zero_le _
    · by_cases hm1 : m = 0
      · subst hm1
        have hstep1 : shrinkStep L 1 = 0 := by
          unfold shrinkStep
          have : (1 + L - 1) / L = 1 := by
            rw [show 1 + L - 1 = L by omega, Nat.div_self hL]
          omega
        rw [shrinkSteps_succ hL, hstep1, shrinkSteps_zero]
        have : 1 ≤ L * (Nat.clog 2 1 + 1) := by nlinarith
        omega
      · have hm2 : 2 ≤ m + 1 := by omega
        have hhalf_lt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) (by omega)
        have hclog : Nat.clog 2 ((m + 1) / 2) + 1 ≤ Nat.clog 2 (m + 1) := by
          have h1 : (m + 1) / 2 ≤ (m + 1 + 1) / 2 := Nat.div_le_div_right (by omega)
          have h2 : Nat.clog 2 (m + 1) = Nat.clog 2 ((m + 1 + 1) / 2) + 1 :=
            Nat.clog_of_one_lt (by omega) hm2
          have h3 : Nat.clog 2 ((m + 1) / 2) ≤ Nat.clog 2 ((m + 1 + 1) / 2) :=
            Nat.clog_mono_right 2 h1
          omega
        calc shrinkSteps L (m + 1)
            ≤ L + shrinkSteps L ((shrinkStep L)^[L] (m + 1)) := shrinkSteps_le_add_iter hL L (m + 1)
          _ ≤ L + shrinkSteps L ((m + 1) / 2) :=
              Nat.add_le_add_left (shrinkSteps_mono hL (iter_shrinkStep_le_half hL)) L
          _ ≤ L + L * (Nat.clog 2 ((m + 1) / 2) + 1) :=
              Nat.add_le_add_left (ih _ hhalf_lt) L
          _ = L * (Nat.clog 2 ((m + 1) / 2) + 1 + 1) := by ring
          _ ≤ L * (Nat.clog 2 (m + 1) + 1) := Nat.mul_le_mul_left L (by omega)

/-- Number of inputs in `{0, 1}^n` agreeing with a partial assignment `ρ` is `2 ^ ρ.free.card`. -/
private theorem card_agrees_eq_two_pow_free (ρ : BitString.PartialAssignment (Fin n)) :
    (Finset.univ.filter fun x : BitString n => ρ.Agrees x).card = 2 ^ ρ.free.card := by
  classical
  let e : (ρ.free → Bool) → BitString n := fun g i =>
    if h : i ∈ ρ.free then g ⟨i, h⟩ else (ρ i).getD false
  have hcard : (Finset.univ.filter fun x : BitString n => ρ.Agrees x).card =
      Fintype.card (ρ.free → Bool) := by
    symm
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun g _ => e g) ?_ ?_ ?_
    · intro g _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i b hi => ?_⟩
      have hnot : i ∉ ρ.free := by rw [BitString.PartialAssignment.mem_free, hi]; simp
      dsimp only [e]
      rw [dite_eq_right hnot, hi]
      rfl
    · intro g₁ _ g₂ _ heq
      funext ⟨i, hi⟩
      have h := congrFun heq i
      dsimp only [e] at h
      rw [dite_eq_left hi, dite_eq_left hi] at h
      exact h
    · intro x hx
      have hag := (Finset.mem_filter.mp hx).2
      refine ⟨fun i => x i.1, Finset.mem_univ _, ?_⟩
      funext i
      by_cases hi : i ∈ ρ.free
      · dsimp only [e]; rw [dite_eq_left hi]
      · dsimp only [e]; rw [dite_eq_right hi]
        rw [BitString.PartialAssignment.mem_free] at hi
        cases hρ : ρ i with
        | none => exact absurd hρ hi
        | some b => exact (hag i b hρ).symm
  rw [hcard, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

/-- Two partial assignments are consistent iff they agree on every coordinate they both fix. -/
private def ConsistentPA (ρ σ : BitString.PartialAssignment (Fin n)) : Prop :=
  ∃ x : BitString n, ρ.Agrees x ∧ σ.Agrees x

private instance (ρ σ : BitString.PartialAssignment (Fin n)) : Decidable (ConsistentPA ρ σ) :=
  inferInstanceAs (Decidable (∃ x : BitString n, ρ.Agrees x ∧ σ.Agrees x))

/-- The merge of two consistent partial assignments. -/
private def mergePA (ρ σ : BitString.PartialAssignment (Fin n)) :
    BitString.PartialAssignment (Fin n) :=
  fun i => match ρ i with | some b => some b | none => σ i

private theorem agrees_mergePA_iff {ρ σ : BitString.PartialAssignment (Fin n)}
    (hcon : ConsistentPA ρ σ) (x : BitString n) :
    (mergePA ρ σ).Agrees x ↔ ρ.Agrees x ∧ σ.Agrees x := by
  obtain ⟨x₀, hx₀ρ, hx₀σ⟩ := hcon
  constructor
  · intro h
    refine ⟨fun i b hi => h i b (by simp [mergePA, hi]), fun i b hi => ?_⟩
    cases hρ : ρ i with
    | none => exact h i b (by simp [mergePA, hρ, hi])
    | some c =>
      have hcb : c = b := (hx₀ρ i c hρ).symm.trans (hx₀σ i b hi)
      rw [← hcb]
      exact h i c (by simp [mergePA, hρ])
  · rintro ⟨hρ, hσ⟩ i b hi
    cases hρi : ρ i with
    | none =>
      simp only [mergePA, hρi] at hi
      exact hσ i b hi
    | some c =>
      simp only [mergePA, hρi, Option.some.injEq] at hi
      rw [← hi]
      exact hρ i c hρi

/-- Core Ehrenfeucht–Haussler rank construction: given a 0-cover `C₀` and 1-cover `C₁` of `f`
with `C₀.card + C₁.card ≤ 2 ^ L` (`1 ≤ L`), for any restriction `ρ` there is a decision tree
computing `f` on `subcube ρ` of depth `≤ ρ.free.card` and rank at most
`shrinkSteps L |active₀| + shrinkSteps L |active₁|`. -/
private theorem ehrenfeucht_haussler_tree {f : BooleanFunction n}
    {C₀ C₁ : Finset (BitString.PartialAssignment (Fin n))}
    (hC₀ : IsMonoCover f false C₀) (hC₁ : IsMonoCover f true C₁)
    {L : ℕ} (hL : 1 ≤ L) (hsize : C₀.card + C₁.card ≤ 2 ^ L) :
    ∀ (m : ℕ) (ρ : BitString.PartialAssignment (Fin n)), ρ.free.card = m →
      ∃ t : DecisionTree (Fin n) Bool,
        (∀ x : BitString n, ρ.Agrees x → t.eval x = f x) ∧
        t.depth ≤ m ∧
        t.rank ≤ shrinkSteps L (C₀.filter (ConsistentPA ρ)).card +
                 shrinkSteps L (C₁.filter (ConsistentPA ρ)).card := by
  classical
  intro m
  induction m with
  | zero =>
    intro ρ hfree
    refine ⟨.leaf (f (ρ.fill (fun _ => false))), ?_, by simp, Nat.zero_le _⟩
    intro x hx
    simp only [eval_leaf]
    congr 1; funext i
    have hnot : i ∉ ρ.free := by
      have : ρ.free = ∅ := Finset.card_eq_zero.mp hfree
      rw [this]; exact Finset.notMem_empty i
    rw [BitString.PartialAssignment.mem_free] at hnot
    cases hρ : ρ i with
    | none => exact absurd hρ hnot
    | some b => rw [BitString.PartialAssignment.fill_of_eq_some hρ, hx i b hρ]
  | succ m ih =>
    intro ρ hfree
    set A₀ := C₀.filter (ConsistentPA ρ)
    set A₁ := C₁.filter (ConsistentPA ρ)
    by_cases hA₀ : A₀ = ∅
    · refine ⟨.leaf true, ?_, by simp, Nat.zero_le _⟩
      intro x hx
      cases hfx : f x
      · exfalso
        obtain ⟨σ, hσ, hσx⟩ := hC₀.2 x hfx
        have hmem : σ ∈ A₀ := Finset.mem_filter.mpr ⟨hσ, ⟨x, hx, hσx⟩⟩
        rw [hA₀] at hmem
        exact Finset.notMem_empty _ hmem
      · rfl
    · by_cases hA₁ : A₁ = ∅
      · refine ⟨.leaf false, ?_, by simp, Nat.zero_le _⟩
        intro x hx
        cases hfx : f x
        · rfl
        · exfalso
          obtain ⟨σ, hσ, hσx⟩ := hC₁.2 x hfx
          have hmem : σ ∈ A₁ := Finset.mem_filter.mpr ⟨hσ, ⟨x, hx, hσx⟩⟩
          rw [hA₁] at hmem
          exact Finset.notMem_empty _ hmem
      · -- Both `A₀` and `A₁` are nonempty; find `σ ∈ A₀ ∪ A₁` with `|(σ.support ∩ ρ.free)| ≤ L`.
        have hsmall : ∃ σ ∈ A₀ ∪ A₁, (σ.support ∩ ρ.free).card ≤ L := by
          by_contra hall
          push Not at hall
          have hcov_sub : (Finset.univ.filter fun x : BitString n => ρ.Agrees x) ⊆
              (A₀ ∪ A₁).biUnion fun σ =>
                Finset.univ.filter fun x : BitString n => ρ.Agrees x ∧ σ.Agrees x := by
            intro x hx
            have hρx := (Finset.mem_filter.mp hx).2
            rw [Finset.mem_biUnion]
            cases hfx : f x
            · obtain ⟨σ, hσ, hσx⟩ := hC₀.2 x hfx
              exact ⟨σ, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hσ, ⟨x, hρx, hσx⟩⟩),
                Finset.mem_filter.mpr ⟨Finset.mem_univ x, hρx, hσx⟩⟩
            · obtain ⟨σ, hσ, hσx⟩ := hC₁.2 x hfx
              exact ⟨σ, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hσ, ⟨x, hρx, hσx⟩⟩),
                Finset.mem_filter.mpr ⟨Finset.mem_univ x, hρx, hσx⟩⟩
          have hterm : ∀ σ ∈ A₀ ∪ A₁,
              (Finset.univ.filter fun x : BitString n => ρ.Agrees x ∧ σ.Agrees x).card ≤
                2 ^ (m + 1 - (L + 1)) := by
            intro σ hσ
            have hcon : ConsistentPA ρ σ := by
              rcases Finset.mem_union.mp hσ with h | h
              · exact (Finset.mem_filter.mp h).2
              · exact (Finset.mem_filter.mp h).2
            have heq_f : (Finset.univ.filter fun x : BitString n => ρ.Agrees x ∧ σ.Agrees x) =
                (Finset.univ.filter fun x : BitString n => (mergePA ρ σ).Agrees x) := by
              ext x; simp [agrees_mergePA_iff hcon]
            rw [heq_f, card_agrees_eq_two_pow_free]
            have hfree_eq : (mergePA ρ σ).free = ρ.free \ (σ.support ∩ ρ.free) := by
              ext i
              simp only [BitString.PartialAssignment.mem_free, Finset.mem_sdiff, Finset.mem_inter,
                BitString.PartialAssignment.mem_support, mergePA]
              cases hρi : ρ i <;> cases hσi : σ i <;> simp
            have hsub_free : σ.support ∩ ρ.free ⊆ ρ.free := Finset.inter_subset_right
            have hcard_free : (mergePA ρ σ).free.card = (m + 1) - (σ.support ∩ ρ.free).card := by
              rw [hfree_eq, Finset.card_sdiff_of_subset hsub_free, hfree]
            rw [hcard_free]
            have hgt : L + 1 ≤ (σ.support ∩ ρ.free).card := hall σ hσ
            exact Nat.pow_le_pow_right (by omega) (by omega)
          have hL_le_m : L + 1 ≤ m + 1 := by
            obtain ⟨σ, hσ⟩ := Finset.nonempty_iff_ne_empty.mpr hA₀
            have h1 := hall σ (Finset.mem_union_left _ hσ)
            have h2 : (σ.support ∩ ρ.free).card ≤ ρ.free.card :=
              Finset.card_le_card Finset.inter_subset_right
            omega
          have hcard_union : (A₀ ∪ A₁).card ≤ 2 ^ L := by
            calc (A₀ ∪ A₁).card ≤ A₀.card + A₁.card := Finset.card_union_le _ _
              _ ≤ C₀.card + C₁.card := Nat.add_le_add (Finset.card_filter_le _ _)
                    (Finset.card_filter_le _ _)
              _ ≤ 2 ^ L := hsize
          have hbig : 2 ^ (m + 1) ≤ 2 ^ L * 2 ^ (m + 1 - (L + 1)) := by
            calc 2 ^ (m + 1)
                = (Finset.univ.filter fun x : BitString n => ρ.Agrees x).card := by
                    rw [card_agrees_eq_two_pow_free, hfree]
              _ ≤ ((A₀ ∪ A₁).biUnion fun σ =>
                    Finset.univ.filter fun x : BitString n => ρ.Agrees x ∧ σ.Agrees x).card :=
                    Finset.card_le_card hcov_sub
              _ ≤ ∑ σ ∈ A₀ ∪ A₁,
                    (Finset.univ.filter fun x : BitString n => ρ.Agrees x ∧ σ.Agrees x).card :=
                    Finset.card_biUnion_le
              _ ≤ ∑ _σ ∈ A₀ ∪ A₁, 2 ^ (m + 1 - (L + 1)) := Finset.sum_le_sum hterm
              _ = (A₀ ∪ A₁).card * 2 ^ (m + 1 - (L + 1)) := by
                    rw [Finset.sum_const, Nat.nsmul_eq_mul]
              _ ≤ 2 ^ L * 2 ^ (m + 1 - (L + 1)) := Nat.mul_le_mul_right _ hcard_union
          rw [← pow_add] at hbig
          have hexp : m + 1 ≤ L + (m + 1 - (L + 1)) :=
            (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hbig
          omega
        -- Helper: given a cube `σ` in one side with `|(σ.support ∩ ρ.free)| ≤ L`, build the tree.
        have hbuild : ∀ (side : Bool) (σ : BitString.PartialAssignment (Fin n)),
            (if side then σ ∈ A₁ else σ ∈ A₀) → (σ.support ∩ ρ.free).card ≤ L →
            ∃ t : DecisionTree (Fin n) Bool,
              (∀ x : BitString n, ρ.Agrees x → t.eval x = f x) ∧
              t.depth ≤ m + 1 ∧
              t.rank ≤ shrinkSteps L A₀.card + shrinkSteps L A₁.card := by
          intro side σ hσ hσL
          set S := σ.support ∩ ρ.free
          -- Every cube `τ` of the opposite color disagrees with `σ` on some `i ∈ S`.
          set Opp := if side then A₀ else A₁
          have hOpp_ne : Opp.Nonempty := by
            cases side
            · exact Finset.nonempty_iff_ne_empty.mpr hA₁
            · exact Finset.nonempty_iff_ne_empty.mpr hA₀
          have hdisagree : ∀ τ ∈ Opp, ∃ i ∈ S, ∃ b : Bool, σ i = some b ∧ τ i = some (!b) := by
            intro τ hτ
            by_contra hno
            push Not at hno
            -- Construct `x` agreeing with `ρ`, `σ`, and `τ` simultaneously!
            let x : BitString n := fun i =>
              match ρ i with
              | some b => b
              | none =>
                match σ i with
                | some b => b
                | none => (τ i).getD false
            have hxρ : ρ.Agrees x := fun i b hi => by simp [x, hi]
            have hxσ : σ.Agrees x := by
              have hcon : ConsistentPA ρ σ := by
                cases side
                · exact (Finset.mem_filter.mp (show σ ∈ A₀ by simpa using hσ)).2
                · exact (Finset.mem_filter.mp (show σ ∈ A₁ by simpa using hσ)).2
              obtain ⟨x₀, hx₀ρ, hx₀σ⟩ := hcon
              intro i b hi
              cases hρi : ρ i with
              | none => simp [x, hρi, hi]
              | some c =>
                simp only [x, hρi]
                exact (hx₀ρ i c hρi).symm.trans (hx₀σ i b hi)
            have hxτ : τ.Agrees x := by
              have hcon : ConsistentPA ρ τ := by
                cases side
                · exact (Finset.mem_filter.mp (show τ ∈ A₁ by simpa [Opp] using hτ)).2
                · exact (Finset.mem_filter.mp (show τ ∈ A₀ by simpa [Opp] using hτ)).2
              obtain ⟨x₀, hx₀ρ, hx₀τ⟩ := hcon
              intro i b hi
              cases hρi : ρ i with
              | none =>
                cases hσi : σ i with
                | none => simp [x, hρi, hσi, hi]
                | some c =>
                  simp only [x, hρi, hσi]
                  have hiS : i ∈ S := Finset.mem_inter.mpr
                    ⟨BitString.PartialAssignment.mem_support.mpr (by simp [hσi]),
                     BitString.PartialAssignment.mem_free.mpr hρi⟩
                  have hne := hno i hiS c hσi
                  cases c <;> cases b <;> simp_all
              | some c =>
                simp only [x, hρi]
                exact (hx₀ρ i c hρi).symm.trans (hx₀τ i b hi)
            cases side
            · simp only [Bool.false_eq_true, ↓reduceIte] at hσ
              simp only [Opp, Bool.false_eq_true, ↓reduceIte] at hτ
              have hf0 := hC₀.1 σ (Finset.mem_filter.mp hσ).1 x hxσ
              have hf1 := hC₁.1 τ (Finset.mem_filter.mp hτ).1 x hxτ
              simp_all
            · simp only [↓reduceIte] at hσ
              simp only [Opp, ↓reduceIte] at hτ
              have hf1 := hC₁.1 σ (Finset.mem_filter.mp hσ).1 x hxσ
              have hf0 := hC₀.1 τ (Finset.mem_filter.mp hτ).1 x hxτ
              simp_all
          -- By averaging some `i ∈ S` kills at least `⌈|Opp| / L⌉` cubes.
          have hSne : S.Nonempty := by
            obtain ⟨τ, hτ⟩ := hOpp_ne; obtain ⟨i, hiS, _⟩ := hdisagree τ hτ; exact ⟨i, hiS⟩
          have hsum_kill : Opp.card ≤
              ∑ i ∈ S, (Opp.filter fun τ => ∃ b, σ i = some b ∧ τ i = some (!b)).card := by
            have hbi : Opp ⊆ S.biUnion fun i =>
                Opp.filter fun τ => ∃ b, σ i = some b ∧ τ i = some (!b) := by
              intro τ hτ; obtain ⟨i, hiS, b, hb1, hb2⟩ := hdisagree τ hτ
              exact Finset.mem_biUnion.mpr ⟨i, hiS, Finset.mem_filter.mpr ⟨hτ, b, hb1, hb2⟩⟩
            exact (Finset.card_le_card hbi).trans Finset.card_biUnion_le
          have hex_i : ∃ i ∈ S, (Opp.card + L - 1) / L ≤
              (Opp.filter fun τ => ∃ b, σ i = some b ∧ τ i = some (!b)).card := by
            by_contra hlt_all
            push Not at hlt_all
            have hsum_lt : ∑ i ∈ S,
                (Opp.filter fun τ => ∃ b, σ i = some b ∧ τ i = some (!b)).card ≤
                S.card * ((Opp.card + L - 1) / L - 1) := by
              calc _ ≤ ∑ _i ∈ S, ((Opp.card + L - 1) / L - 1) :=
                    Finset.sum_le_sum fun i hi => by have := hlt_all i hi; omega
                _ = S.card * ((Opp.card + L - 1) / L - 1) := by
                    rw [Finset.sum_const, Nat.nsmul_eq_mul]
            have hOpp_pos : 1 ≤ Opp.card := hOpp_ne.card_pos
            have hpos_q : 1 ≤ (Opp.card + L - 1) / L := Nat.div_pos (by omega) hL
            have hmul_lt : L * ((Opp.card + L - 1) / L - 1) < Opp.card := by
              have hdiv_le : L * ((Opp.card + L - 1) / L) ≤ Opp.card + L - 1 :=
                Nat.mul_div_le _ _
              rw [Nat.mul_sub, mul_one]; omega
            have hS_mul : S.card * ((Opp.card + L - 1) / L - 1) ≤
                L * ((Opp.card + L - 1) / L - 1) := Nat.mul_le_mul_right _ hσL
            omega
          obtain ⟨i, hiS, hkill⟩ := hex_i
          have hi_supp : (σ i).isSome :=
            BitString.PartialAssignment.mem_support.mp (Finset.mem_inter.mp hiS).1
          have hi_free : i ∈ ρ.free := (Finset.mem_inter.mp hiS).2
          obtain ⟨b₀, hb₀⟩ := Option.isSome_iff_exists.mp hi_supp
          set ρ₀ : BitString.PartialAssignment (Fin n) := Function.update ρ i (some false)
          set ρ₁ : BitString.PartialAssignment (Fin n) := Function.update ρ i (some true)
          have hfree0 : ρ₀.free.card = m := by
            rw [BitString.PartialAssignment.free_update, Finset.card_erase_of_mem hi_free, hfree]
            omega
          have hfree1 : ρ₁.free.card = m := by
            rw [BitString.PartialAssignment.free_update, Finset.card_erase_of_mem hi_free, hfree]
            omega
          obtain ⟨t₀, ht₀_ev, ht₀_d, ht₀_r⟩ := ih ρ₀ hfree0
          obtain ⟨t₁, ht₁_ev, ht₁_d, ht₁_r⟩ := ih ρ₁ hfree1
          have hsub_act : ∀ (C : Finset (BitString.PartialAssignment (Fin n))) (c : Bool),
              C.filter (ConsistentPA (Function.update ρ i (some c))) ⊆
                C.filter (ConsistentPA ρ) := by
            intro C c τ hτ
            obtain ⟨hτC, x, hx1, hx2⟩ := Finset.mem_filter.mp hτ
            refine Finset.mem_filter.mpr ⟨hτC, x, fun j d hj => ?_, hx2⟩
            by_cases hji : j = i
            · subst hji; rw [BitString.PartialAssignment.mem_free.mp hi_free] at hj
              exact absurd hj (by simp)
            · exact hx1 j d (by rw [Function.update_of_ne hji]; exact hj)
          have hkill_drop : (Opp.filter (ConsistentPA (Function.update ρ i (some b₀)))).card ≤
              shrinkStep L Opp.card := by
            set K := Opp.filter fun τ => ∃ b, σ i = some b ∧ τ i = some (!b)
            have hdisjK :
                Disjoint (Opp.filter (ConsistentPA (Function.update ρ i (some b₀)))) K := by
              refine Finset.disjoint_filter.mpr fun τ _ ⟨x, hx1, hx2⟩ ⟨b, hb1, hb2⟩ => ?_
              have hbb : b = b₀ := Option.some.inj (hb1.symm.trans hb₀)
              subst hbb
              have h1 : x i = b := hx1 i b (by simp)
              have h2 : x i = !b := hx2 i (!b) hb2
              cases b <;> simp_all
            have hunionK : (Opp.filter (ConsistentPA (Function.update ρ i (some b₀)))) ∪ K ⊆ Opp :=
              Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            have hsumK : (Opp.filter (ConsistentPA (Function.update ρ i (some b₀)))).card + K.card ≤
                Opp.card := by
              rw [← Finset.card_union_of_disjoint hdisjK]; exact Finset.card_le_card hunionK
            unfold shrinkStep; omega
          -- Therefore on branch `b₀`, the rank bound drops by at least `1`!
          have hdrop_rank :
              shrinkSteps L (C₀.filter (ConsistentPA (Function.update ρ i (some b₀)))).card +
                shrinkSteps L (C₁.filter (ConsistentPA (Function.update ρ i (some b₀)))).card + 1 ≤
              shrinkSteps L A₀.card + shrinkSteps L A₁.card := by
            have h0le : (C₀.filter (ConsistentPA (Function.update ρ i (some b₀)))).card ≤ A₀.card :=
              Finset.card_le_card (hsub_act C₀ b₀)
            have h1le : (C₁.filter (ConsistentPA (Function.update ρ i (some b₀)))).card ≤ A₁.card :=
              Finset.card_le_card (hsub_act C₁ b₀)
            cases side
            · have hA1_pos : 1 ≤ A₁.card := hOpp_ne.card_pos
              have hA1_eq : A₁.filter (ConsistentPA (Function.update ρ i (some b₀))) =
                  C₁.filter (ConsistentPA (Function.update ρ i (some b₀))) := by
                ext τ; simp only [A₁, Finset.mem_filter]
                exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ =>
                  ⟨Finset.mem_filter.mp (hsub_act C₁ b₀ (Finset.mem_filter.mpr ⟨h1, h2⟩)), h2⟩⟩
              have hle_step : (C₁.filter (ConsistentPA (Function.update ρ i (some b₀)))).card ≤
                  shrinkStep L A₁.card := by rw [← hA1_eq]; simpa [Opp] using hkill_drop
              have hs1 : shrinkSteps L
                  (C₁.filter (ConsistentPA (Function.update ρ i (some b₀)))).card + 1 ≤
                  shrinkSteps L A₁.card := by
                obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : A₁.card ≠ 0)
                rw [Nat.succ_eq_add_one] at hk
                rw [hk, shrinkSteps_succ hL]
                have hmono := shrinkSteps_mono hL (hk ▸ hle_step)
                omega
              have hs0 := shrinkSteps_mono hL h0le; omega
            · have hA0_pos : 1 ≤ A₀.card := hOpp_ne.card_pos
              have hA0_eq : A₀.filter (ConsistentPA (Function.update ρ i (some b₀))) =
                  C₀.filter (ConsistentPA (Function.update ρ i (some b₀))) := by
                ext τ; simp only [A₀, Finset.mem_filter]
                exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ =>
                  ⟨Finset.mem_filter.mp (hsub_act C₀ b₀ (Finset.mem_filter.mpr ⟨h1, h2⟩)), h2⟩⟩
              have hle_step : (C₀.filter (ConsistentPA (Function.update ρ i (some b₀)))).card ≤
                  shrinkStep L A₀.card := by rw [← hA0_eq]; simpa [Opp] using hkill_drop
              have hs0 : shrinkSteps L
                  (C₀.filter (ConsistentPA (Function.update ρ i (some b₀)))).card + 1 ≤
                  shrinkSteps L A₀.card := by
                obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : A₀.card ≠ 0)
                rw [Nat.succ_eq_add_one] at hk
                rw [hk, shrinkSteps_succ hL]
                have hmono := shrinkSteps_mono hL (hk ▸ hle_step)
                omega
              have hs1 := shrinkSteps_mono hL h1le; omega
          have hle_other : ∀ c : Bool,
              shrinkSteps L (C₀.filter (ConsistentPA (Function.update ρ i (some c)))).card +
                shrinkSteps L (C₁.filter (ConsistentPA (Function.update ρ i (some c)))).card ≤
              shrinkSteps L A₀.card + shrinkSteps L A₁.card := fun c =>
            Nat.add_le_add
              (shrinkSteps_mono hL (Finset.card_le_card (hsub_act C₀ c)))
              (shrinkSteps_mono hL (Finset.card_le_card (hsub_act C₁ c)))
          refine ⟨.node i t₀ t₁, ?_, ?_, ?_⟩
          · intro x hx
            simp only [eval_node]
            cases hxi : x i
            · simp only [Bool.cond_false]
              refine ht₀_ev x fun j c hj => ?_
              by_cases hji : j = i
              · subst hji; simp only [ρ₀, Function.update_self, Option.some.injEq] at hj
                rw [← hj, hxi]
              · simp only [ρ₀, Function.update_of_ne hji] at hj; exact hx j c hj
            · simp only [Bool.cond_true]
              refine ht₁_ev x fun j c hj => ?_
              by_cases hji : j = i
              · subst hji; simp only [ρ₁, Function.update_self, Option.some.injEq] at hj
                rw [← hj, hxi]
              · simp only [ρ₁, Function.update_of_ne hji] at hj; exact hx j c hj
          · simp only [depth_node]; omega
          · rw [rank_node]
            have hr0_le := ht₀_r.trans (hle_other false)
            have hr1_le := ht₁_r.trans (hle_other true)
            cases b₀
            · have hr0_lt : t₀.rank + 1 ≤ shrinkSteps L A₀.card + shrinkSteps L A₁.card := by
                dsimp only [ρ₀] at ht₀_r; omega
              split_ifs <;> omega
            · have hr1_lt : t₁.rank + 1 ≤ shrinkSteps L A₀.card + shrinkSteps L A₁.card := by
                dsimp only [ρ₁] at ht₁_r; omega
              split_ifs <;> omega
        obtain ⟨σ, hσ, hσL⟩ := hsmall
        rcases Finset.mem_union.mp hσ with h0 | h1
        · exact hbuild false σ h0 hσL
        · exact hbuild true σ h1 hσL

/-- Elementary natural-number bound `n.choose k ≤ n ^ k`. -/
private theorem choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow n k)

/-- Elementary binomial sum bound: `∑ j ∈ range (r + 1), n.choose j ≤ (n + 1) ^ r`. -/
theorem sum_choose_le_succ_pow (n r : ℕ) :
    ∑ j ∈ Finset.range (r + 1), n.choose j ≤ (n + 1) ^ r := by
  calc ∑ j ∈ Finset.range (r + 1), n.choose j
      ≤ ∑ j ∈ Finset.range (r + 1), n ^ j * r.choose j := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        calc n.choose j ≤ n ^ j := choose_le_pow n j
          _ = n ^ j * 1 := (mul_one _).symm
          _ ≤ n ^ j * r.choose j := Nat.mul_le_mul_left _ (Nat.choose_pos hjr)
    _ = ∑ j ∈ Finset.range (r + 1), n ^ j * 1 ^ (r - j) * r.choose j := by simp
    _ = (n + 1) ^ r := (add_pow n 1 r).symm

/-- **Ehrenfeucht–Haussler rank bound (natural-number form)**:
`DSize(f) ≤ (n + 1) ^ (2 * L * (L + 1))` where `L = Nat.clog 2 (Cov(f))`. -/
theorem detTreeSize_le_of_coverNumber (f : BooleanFunction n) :
    detTreeSize f ≤
      (n + 1) ^ (2 * Nat.clog 2 (coverNumber f) * (Nat.clog 2 (coverNumber f) + 1)) := by
  obtain ⟨C₀, hC₀, hc₀⟩ := exists_isMonoCover_card_eq f false
  obtain ⟨C₁, hC₁, hc₁⟩ := exists_isMonoCover_card_eq f true
  have hsum : C₀.card + C₁.card = coverNumber f := by rw [hc₀, hc₁, coverNumber_eq_add]
  by_cases h1 : coverNumber f ≤ 1
  · have hcov1 : coverNumber f = 1 := le_antisymm h1 (one_le_coverNumber f)
    have heither : C₀.card = 0 ∨ C₁.card = 0 := by omega
    have hconst : detTreeSize f ≤ 1 := by
      rcases heither with h0 | h1'
      · have hC0e : C₀ = ∅ := Finset.card_eq_zero.mp h0
        refine (detTreeSize_le (t := .leaf true) fun x => ?_).trans (by simp [leafCount])
        cases hfx : f x
        · exfalso; obtain ⟨ρ, hρ, _⟩ := hC₀.2 x hfx
          rw [hC0e] at hρ; exact Finset.notMem_empty _ hρ
        · rfl
      · have hC1e : C₁ = ∅ := Finset.card_eq_zero.mp h1'
        refine (detTreeSize_le (t := .leaf false) fun x => ?_).trans (by simp [leafCount])
        cases hfx : f x
        · rfl
        · exfalso; obtain ⟨ρ, hρ, _⟩ := hC₁.2 x hfx
          rw [hC1e] at hρ; exact Finset.notMem_empty _ hρ
    exact hconst.trans (Nat.one_le_pow _ _ (Nat.succ_pos n))
  · set L := Nat.clog 2 (coverNumber f)
    have hL : 1 ≤ L := Nat.clog_pos (by omega) (by omega)
    have hsize : C₀.card + C₁.card ≤ 2 ^ L := by rw [hsum]; exact Nat.le_pow_clog (by omega) _
    have hfree_empty : (BitString.PartialAssignment.empty :
        BitString.PartialAssignment (Fin n)).free.card = n := by
      rw [BitString.PartialAssignment.free_empty, Finset.card_univ, Fintype.card_fin]
    obtain ⟨t, ht_ev, ht_d, ht_r⟩ := ehrenfeucht_haussler_tree hC₀ hC₁ hL hsize n
      BitString.PartialAssignment.empty hfree_empty
    have hcomp : t.Computes f := fun x => ht_ev x (BitString.PartialAssignment.agrees_empty x)
    have hr_bound : t.rank ≤ 2 * L * (L + 1) := by
      have hc0_le :
          (C₀.filter (ConsistentPA BitString.PartialAssignment.empty)).card ≤ coverNumber f :=
        (Finset.card_filter_le _ _).trans (by omega)
      have hc1_le :
          (C₁.filter (ConsistentPA BitString.PartialAssignment.empty)).card ≤ coverNumber f :=
        (Finset.card_filter_le _ _).trans (by omega)
      have hs0 := (shrinkSteps_le_mul_clog hL).trans
        (Nat.mul_le_mul_left L (Nat.add_le_add_right (Nat.clog_mono_right 2 hc0_le) 1))
      have hs1 := (shrinkSteps_le_mul_clog hL).trans
        (Nat.mul_le_mul_left L (Nat.add_le_add_right (Nat.clog_mono_right 2 hc1_le) 1))
      calc t.rank
          ≤ L * (L + 1) + L * (L + 1) := ht_r.trans (Nat.add_le_add hs0 hs1)
        _ = 2 * L * (L + 1) := by ring
    calc detTreeSize f
        ≤ t.leafCount := detTreeSize_le hcomp
      _ ≤ ∑ j ∈ Finset.range (2 * L * (L + 1) + 1), n.choose j :=
          t.leafCount_le_sum_choose_of_rank_le hr_bound ht_d
      _ ≤ (n + 1) ^ (2 * L * (L + 1)) := sum_choose_le_succ_pow n _

/-- **Ehrenfeucht–Haussler rank bound (logarithmic form)**:
`log₂(DSize(f)) ≤ 2 * L * (L + 1) * log₂(n + 1)` where `L = Nat.clog 2 (Cov(f))`, and in
particular `log₂(DSize(f)) ≤ 8 * (log₂(Cov(f)) + 1)^2 * log₂(n + 1)`. -/
theorem log_detTreeSize_le_of_coverNumber (f : BooleanFunction n) :
    Real.logb 2 (detTreeSize f) ≤
      2 * (Nat.clog 2 (coverNumber f) : ℝ) * ((Nat.clog 2 (coverNumber f) : ℝ) + 1) *
        Real.logb 2 ((n : ℝ) + 1) := by
  have hnat := detTreeSize_le_of_coverNumber f
  have hpos : (0 : ℝ) < (detTreeSize f : ℝ) := by exact_mod_cast one_le_detTreeSize f
  have hreal : (detTreeSize f : ℝ) ≤ ((n : ℝ) + 1) ^
      (2 * Nat.clog 2 (coverNumber f) * (Nat.clog 2 (coverNumber f) + 1)) := by
    exact_mod_cast hnat
  calc Real.logb 2 (detTreeSize f)
      ≤ Real.logb 2 (((n : ℝ) + 1) ^
          (2 * Nat.clog 2 (coverNumber f) * (Nat.clog 2 (coverNumber f) + 1))) :=
        Real.logb_le_logb_of_le (by norm_num) hpos hreal
    _ = ((2 * Nat.clog 2 (coverNumber f) * (Nat.clog 2 (coverNumber f) + 1) : ℕ) : ℝ) *
          Real.logb 2 ((n : ℝ) + 1) := Real.logb_pow _ _ _
    _ = 2 * (Nat.clog 2 (coverNumber f) : ℝ) * ((Nat.clog 2 (coverNumber f) : ℝ) + 1) *
          Real.logb 2 ((n : ℝ) + 1) := by push_cast; ring

/-! ## Pure-sensitivity size baselines -/

/-- Pure-sensitivity tree-size baseline: `DSize(f) ≤ 2 ^ (2 * s(f) ^ 6)`, from
`DSize(f) ≤ 2 ^ D(f)` and Huang + Midrijanis `D(f) ≤ 2 * s(f) ^ 6`. -/
theorem detTreeSize_le_two_pow_sensitivity_pow_six (f : BooleanFunction n) :
    detTreeSize f ≤ 2 ^ (2 * sensitivity f ^ 6) :=
  (detTreeSize_le_two_pow_complexity f).trans
    (Nat.pow_le_pow_right (by omega) (DecisionTree.complexity_le_two_mul_sensitivity_pow_six f))

/-- **Pure-sensitivity tree-size baseline (logarithmic form)**: `log₂(DSize(f)) ≤ 2 * s(f) ^ 6`. -/
theorem log_detTreeSize_le_sensitivity_pow_six (f : BooleanFunction n) :
    Real.logb 2 (detTreeSize f) ≤ 2 * (sensitivity f : ℝ) ^ 6 := by
  have hpos : (0 : ℝ) < (detTreeSize f : ℝ) := by exact_mod_cast one_le_detTreeSize f
  have hreal : (detTreeSize f : ℝ) ≤ (2 : ℝ) ^ (2 * sensitivity f ^ 6) := by
    exact_mod_cast detTreeSize_le_two_pow_sensitivity_pow_six f
  calc Real.logb 2 (detTreeSize f)
      ≤ Real.logb 2 ((2 : ℝ) ^ (2 * sensitivity f ^ 6)) :=
        Real.logb_le_logb_of_le (by norm_num) hpos hreal
    _ = ((2 * sensitivity f ^ 6 : ℕ) : ℝ) * Real.logb 2 2 := Real.logb_pow _ _ _
    _ = 2 * (sensitivity f : ℝ) ^ 6 := by
        rw [Real.logb_self_eq_one (by norm_num), mul_one]; push_cast; ring

/-- Number of partial assignments on `Fin n` with support size at most `c` is at most
`(2 * n + 1) ^ c`. -/
private theorem card_partialAssignment_support_le (n c : ℕ) :
    (Finset.univ.filter fun ρ : BitString.PartialAssignment (Fin n) =>
      ρ.support.card ≤ c).card ≤ (2 * n + 1) ^ c := by
  classical
  have hbi : (Finset.univ.filter fun ρ : BitString.PartialAssignment (Fin n) =>
      ρ.support.card ≤ c) ⊆
      (Finset.range (c + 1)).biUnion fun k =>
        ((Finset.univ : Finset (Fin n)).powersetCard k).biUnion fun S =>
          Finset.univ.filter fun ρ : BitString.PartialAssignment (Fin n) => ρ.support = S := by
    intro ρ hρ
    have hle : ρ.support.card ≤ c := (Finset.mem_filter.mp hρ).2
    refine Finset.mem_biUnion.mpr ⟨ρ.support.card, Finset.mem_range.mpr (by omega), ?_⟩
    refine Finset.mem_biUnion.mpr ⟨ρ.support,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hfix : ∀ S : Finset (Fin n),
      (Finset.univ.filter fun ρ : BitString.PartialAssignment (Fin n) => ρ.support = S).card =
        2 ^ S.card := by
    intro S
    have hbij : (Finset.univ.filter fun ρ : BitString.PartialAssignment (Fin n) =>
        ρ.support = S).card = Fintype.card (S → Bool) := by
      symm; rw [← Finset.card_univ]
      refine Finset.card_bij
        (fun (g : S → Bool) _ (i : Fin n) => if h : i ∈ S then some (g ⟨i, h⟩) else none)
        ?_ ?_ ?_
      · intro g _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        ext i
        rw [BitString.PartialAssignment.mem_support]
        by_cases hi : i ∈ S <;> simp [hi]
      · intro g₁ _ g₂ _ heq
        funext ⟨i, hi⟩
        have h := congrFun heq i
        simp only [hi, ↓reduceDIte, Option.some.injEq] at h
        exact h
      · intro ρ hρ
        have hS : ρ.support = S := (Finset.mem_filter.mp hρ).2
        refine ⟨fun i => (ρ i.1).getD false, Finset.mem_univ _, ?_⟩
        funext i
        by_cases hi : i ∈ S
        · have his : (ρ i).isSome := by
            rw [← BitString.PartialAssignment.mem_support, hS]; exact hi
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp his
          simp [hi, hb]
        · have hnone : ρ i = none := by
            by_contra hne
            exact hi (hS ▸ BitString.PartialAssignment.mem_support.mpr
              (Option.isSome_iff_ne_none.mpr hne))
          simp [hi, hnone]
    rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  calc (Finset.univ.filter fun ρ : BitString.PartialAssignment (Fin n) => ρ.support.card ≤ c).card
      ≤ ∑ k ∈ Finset.range (c + 1),
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            (Finset.univ.filter fun ρ : BitString.PartialAssignment (Fin n) =>
              ρ.support = S).card :=
        (Finset.card_le_card hbi).trans
          (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
    _ = ∑ k ∈ Finset.range (c + 1), n.choose k * 2 ^ k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hinner : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            (Finset.univ.filter fun ρ : BitString.PartialAssignment (Fin n) => ρ.support = S).card =
              2 ^ k := fun S hS => by rw [hfix S, (Finset.mem_powersetCard.mp hS).2]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.nsmul_eq_mul,
          Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∑ k ∈ Finset.range (c + 1), (2 * n) ^ k * 1 ^ (c - k) * c.choose k := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkc : k ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        calc n.choose k * 2 ^ k
            ≤ n ^ k * 2 ^ k := Nat.mul_le_mul_right _ (choose_le_pow n k)
          _ = (2 * n) ^ k := by rw [mul_pow, mul_comm]
          _ = (2 * n) ^ k * 1 ^ (c - k) * 1 := by simp
          _ ≤ (2 * n) ^ k * 1 ^ (c - k) * c.choose k := Nat.mul_le_mul_left _ (Nat.choose_pos hkc)
    _ = (2 * n + 1) ^ c := (add_pow (2 * n) 1 c).symm

/-- `DNFSize(f) ≤ (2 * n + 1) ^ C(f)` since every 1-input has a certificate of size `≤ C(f)`. -/
theorem dnfSize_le_of_certificateComplexity (f : BooleanFunction n) :
    dnfSize f ≤ (2 * n + 1) ^ QueryComplexity.certificateComplexity f := by
  classical
  rw [dnfSize_eq_coverNumberFor_true]
  set c := QueryComplexity.certificateComplexity f
  set C := Finset.univ.filter fun ρ : BitString.PartialAssignment (Fin n) =>
    ρ.support.card ≤ c ∧ IsMonoSubcube f true ρ
  have hcov : IsMonoCover f true C := by
    refine ⟨fun ρ hρ => (Finset.mem_filter.mp hρ).2.2, fun x hfx => ?_⟩
    obtain ⟨S, hS_cert, hS_card⟩ := QueryComplexity.exists_isCertificate_card_eq f x
    let ρ : BitString.PartialAssignment (Fin n) := fun i => if i ∈ S then some (x i) else none
    have hsupp : ρ.support = S := by
      ext i; rw [BitString.PartialAssignment.mem_support]; by_cases hi : i ∈ S <;> simp [ρ, hi]
    have hmono : IsMonoSubcube f true ρ := fun y hy => by
      rw [← hfx]; exact hS_cert y fun i hi => hy i (x i) (by simp [ρ, hi])
    have hag : ρ.Agrees x := fun i b hi => by
      by_cases h : i ∈ S
      · simp only [ρ, h, ↓reduceIte, Option.some.injEq] at hi; exact hi
      · simp only [ρ, h, ↓reduceIte, reduceCtorEq] at hi
    have hle : ρ.support.card ≤ c := by
      rw [hsupp, hS_card]
      exact QueryComplexity.certificateComplexityAt_le_certificateComplexity f x
    exact ⟨ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle, hmono⟩, hag⟩
  calc coverNumberFor f true
      ≤ C.card := coverNumberFor_le hcov
    _ ≤ (Finset.univ.filter fun ρ : BitString.PartialAssignment (Fin n) =>
          ρ.support.card ≤ c).card :=
        Finset.card_le_card fun ρ hρ =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hρ).2.1⟩
    _ ≤ (2 * n + 1) ^ c := card_partialAssignment_support_le n c

/-- Pure-sensitivity DNF-size baseline: `DNFSize(f) ≤ (2 * n + 1) ^ (2 * s(f) ^ 5)`. -/
theorem dnfSize_le_sensitivity_pow_five (f : BooleanFunction n) :
    dnfSize f ≤ (2 * n + 1) ^ (2 * sensitivity f ^ 5) :=
  (dnfSize_le_of_certificateComplexity f).trans
    (Nat.pow_le_pow_right (by omega)
      (QueryComplexity.certificateComplexity_le_two_mul_sensitivity_pow_five f))

/-- Logarithmic sensitivity DNF-size baseline:
`log₂(DNFSize(f)) ≤ 2 * s(f) ^ 5 * log₂(2 * n + 1)`. -/
theorem log_dnfSize_le_sensitivity_pow_five (f : BooleanFunction n) :
    Real.logb 2 (dnfSize f) ≤ 2 * (sensitivity f : ℝ) ^ 5 * Real.logb 2 (2 * (n : ℝ) + 1) := by
  by_cases h0 : dnfSize f = 0
  · rw [h0, Nat.cast_zero, Real.logb_zero]
    have hlog : 0 ≤ Real.logb 2 (2 * (n : ℝ) + 1) :=
      Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    positivity
  · have hpos : (0 : ℝ) < (dnfSize f : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hreal : (dnfSize f : ℝ) ≤ (2 * (n : ℝ) + 1) ^ (2 * sensitivity f ^ 5) := by
      exact_mod_cast dnfSize_le_sensitivity_pow_five f
    calc Real.logb 2 (dnfSize f)
        ≤ Real.logb 2 ((2 * (n : ℝ) + 1) ^ (2 * sensitivity f ^ 5)) :=
          Real.logb_le_logb_of_le (by norm_num) hpos hreal
      _ = ((2 * sensitivity f ^ 5 : ℕ) : ℝ) * Real.logb 2 (2 * (n : ℝ) + 1) :=
          Real.logb_pow _ _ _
      _ = 2 * (sensitivity f : ℝ) ^ 5 * Real.logb 2 (2 * (n : ℝ) + 1) := by
          push_cast; ring


end CslibFrontier.Computability.DecisionTree
