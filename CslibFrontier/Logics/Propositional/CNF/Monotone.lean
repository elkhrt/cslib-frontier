module

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Monotone.Defs
import CslibFrontier.Computability.Circuit.Boolean.AltFormula

/-!
# Monotone Conjunctive Normal Forms and Quine's Theorem

Defines monotone clauses and monotone conjunctive normal form (CNF) formulas, proves monotonicity
of their evaluations, and establishes Quine's theorem: any CNF formula computing a monotone Boolean
function can be transformed into a monotone CNF formula of no larger clause count computing the
same function, so minimum monotone CNF size equals minimum unrestricted CNF size for every monotone
Boolean function.

## Main definitions

* `CslibFrontier.Logics.Propositional.CNF.IsMonotoneClause`: a clause containing only positive
  literals.
* `CslibFrontier.Logics.Propositional.CNF.IsMonotoneCNF`: a CNF formula whose clauses are all
  monotone.
* `CslibFrontier.Logics.Propositional.CNF.minCNFSize`: minimum clause count of a CNF computing a
  Boolean function.
* `CslibFrontier.Logics.Propositional.CNF.minMonotoneCNFSize`: minimum clause count of a monotone
  CNF computing a Boolean function.

## Main results

* `CslibFrontier.Logics.Propositional.CNF.exists_monotoneCNF_eval_eq_of_monotone`: any CNF
  computing a monotone Boolean function can be turned into a monotone CNF of no larger size
  computing the same function.
* `CslibFrontier.Logics.Propositional.CNF.minMonotoneCNFSize_eq_minCNFSize`: for every monotone
  Boolean function, minimum monotone CNF size equals minimum CNF size.
-/

public section

namespace CslibFrontier.Logics.Propositional.CNF

open Cslib Cslib.Logic.PL

variable {V : Type*}

/-- A propositional clause is *monotone* if every literal occurring in it is positive. -/
def IsMonotoneClause (c : Clause V) : Prop :=
  ∀ l ∈ c, l.2 = true

/-- A CNF formula is *monotone* if every clause occurring in it is monotone. -/
def IsMonotoneCNF (φ : CNF V) : Prop :=
  ∀ c ∈ φ, IsMonotoneClause c

/-- Characterization of monotone clauses by positivity of all literals. -/
theorem isMonotoneClause_iff {c : Clause V} :
    IsMonotoneClause c ↔ ∀ l ∈ c, l.2 = true :=
  Iff.rfl

/-- Characterization of monotone CNF formulas by monotonicity of all clauses. -/
theorem isMonotoneCNF_iff {φ : CNF V} :
    IsMonotoneCNF φ ↔ ∀ c ∈ φ, IsMonotoneClause c :=
  Iff.rfl

/-- The empty clause is monotone. -/
@[simp] theorem isMonotoneClause_nil : IsMonotoneClause ([] : Clause V) :=
  fun _ h => nomatch h

/-- Consing a literal preserves clause monotonicity iff the literal is positive and the tail is
monotone. -/
theorem isMonotoneClause_cons {l : Literal V} {c : Clause V} :
    IsMonotoneClause (l :: c) ↔ l.2 = true ∧ IsMonotoneClause c := by
  simp only [isMonotoneClause_iff, List.mem_cons, forall_eq_or_imp]

/-- The empty CNF formula is monotone. -/
@[simp] theorem isMonotoneCNF_nil : IsMonotoneCNF ([] : CNF V) :=
  fun _ h => nomatch h

/-- Consing a clause preserves CNF monotonicity iff both parts are monotone. -/
theorem isMonotoneCNF_cons {c : Clause V} {φ : CNF V} :
    IsMonotoneCNF (c :: φ) ↔ IsMonotoneClause c ∧ IsMonotoneCNF φ := by
  simp only [isMonotoneCNF_iff, List.mem_cons, forall_eq_or_imp]

/-- Appending two monotone CNFs produces a monotone CNF. -/
theorem isMonotoneCNF_append {φ ψ : CNF V} :
    IsMonotoneCNF (φ ++ ψ) ↔ IsMonotoneCNF φ ∧ IsMonotoneCNF ψ := by
  simp only [isMonotoneCNF_iff, List.mem_append]
  exact ⟨fun h => ⟨fun c hc => h c (Or.inl hc), fun c hc => h c (Or.inr hc)⟩,
    fun ⟨h₁, h₂⟩ c hc => hc.elim (h₁ c) (h₂ c)⟩

/-- Relabeling variables preserves clause monotonicity. -/
theorem IsMonotoneClause.relabel {W : Type*} {c : Clause V} (hc : IsMonotoneClause c)
    (f : V → W) : IsMonotoneClause (c.relabel f) := by
  intro l hl
  obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
  exact hc l₀ hl₀

/-- Relabeling variables preserves CNF monotonicity. -/
theorem IsMonotoneCNF.relabel {W : Type*} {φ : CNF V} (hφ : IsMonotoneCNF φ) (f : V → W) :
    IsMonotoneCNF (φ.relabel f) := by
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  exact (hφ c₀ hc₀).relabel f

/-- Every monotone clause defines a monotone Boolean function. -/
theorem IsMonotoneClause.monotone_eval {c : Clause V} (hc : IsMonotoneClause c) :
    Monotone (fun x : V → Bool ↦ c.eval x) := by
  intro x y hxy
  dsimp only
  cases h : c.eval x
  · exact Bool.false_le _
  · obtain ⟨l, hl, hlx⟩ := (Clause.eval_eq_true_iff x c).mp h
    have hpos : l.2 = true := hc l hl
    have hly : y l.1 = true := le_antisymm (Bool.le_true _) ((hpos ▸ hlx) ▸ hxy l.1)
    rw [(Clause.eval_eq_true_iff y c).mpr ⟨l, hl, hly.trans hpos.symm⟩]

/-- Every monotone CNF formula defines a monotone Boolean function. -/
theorem IsMonotoneCNF.monotone_eval {φ : CNF V} (hφ : IsMonotoneCNF φ) :
    Monotone (fun x : V → Bool ↦ φ.eval x) := by
  intro x y hxy
  dsimp only
  cases h : φ.eval x
  · exact Bool.false_le _
  · rw [CNF.eval_eq_true_iff] at h
    have hy : φ.eval y = true := by
      rw [CNF.eval_eq_true_iff]
      intro c hc
      have hmono := (hφ c hc).monotone_eval hxy
      dsimp only at hmono
      rw [h c hc] at hmono
      exact le_antisymm (Bool.le_true _) hmono
    rw [hy]

section Quine

variable {n : ℕ}

private def isTautClause (c : Clause (Fin n)) : Bool :=
  c.any fun l ↦ c.any fun l' ↦ decide (l.1 = l'.1 ∧ l.2 ≠ l'.2)

private theorem isTautClause_eq_true_iff (c : Clause (Fin n)) :
    isTautClause c = true ↔ ∃ v : Fin n, (v, true) ∈ c ∧ (v, false) ∈ c := by
  simp only [isTautClause, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨v, b⟩, hl, ⟨v', b'⟩, hl', rfl, hne⟩
    cases b <;> cases b'
    · exact (hne rfl).elim
    · exact ⟨v, hl', hl⟩
    · exact ⟨v, hl, hl'⟩
    · exact (hne rfl).elim
  · rintro ⟨v, ht, hf⟩
    exact ⟨(v, true), ht, (v, false), hf, rfl, Bool.noConfusion⟩

private theorem eval_eq_true_of_isTautClause {c : Clause (Fin n)} (ht : isTautClause c = true)
    (x : BitString n) : c.eval x = true := by
  obtain ⟨v, hpos, hneg⟩ := (isTautClause_eq_true_iff c).mp ht
  rw [Clause.eval_eq_true_iff]
  cases hx : x v
  · exact ⟨(v, false), hneg, hx⟩
  · exact ⟨(v, true), hpos, hx⟩

private def quineMonotonize (φ : CNF (Fin n)) : CNF (Fin n) :=
  (φ.filter fun c ↦ !isTautClause c).map fun c ↦ c.filter fun l ↦ l.2

private theorem isMonotoneCNF_quineMonotonize (φ : CNF (Fin n)) :
    IsMonotoneCNF (quineMonotonize φ) := by
  intro c hc
  obtain ⟨c₀, -, rfl⟩ := List.mem_map.mp hc
  intro l hl
  exact (List.mem_filter.mp hl).2

private theorem length_quineMonotonize_le (φ : CNF (Fin n)) :
    (quineMonotonize φ).length ≤ φ.length := by
  rw [quineMonotonize, List.length_map]
  exact List.length_filter_le _ _

/-- **Quine's theorem**: any CNF formula computing a monotone Boolean function `f` yields a
monotone CNF formula of no larger size computing `f` exactly. -/
theorem exists_monotoneCNF_eval_eq_of_monotone {f : BooleanFunction n} (hf : Monotone f)
    {φ : CNF (Fin n)} (hφ : ∀ x, φ.eval x = f x) :
    ∃ ψ : CNF (Fin n), IsMonotoneCNF ψ ∧ ψ.length ≤ φ.length ∧ ∀ x, ψ.eval x = f x := by
  refine ⟨quineMonotonize φ, isMonotoneCNF_quineMonotonize φ, length_quineMonotonize_le φ,
    fun x ↦ Bool.eq_iff_iff.mpr ⟨?_, ?_⟩⟩
  · intro hψ
    rw [← hφ x, CNF.eval_eq_true_iff]
    intro c hc
    by_cases ht : isTautClause c = true
    · exact eval_eq_true_of_isTautClause ht x
    · have hc' : (c.filter fun l ↦ l.2) ∈ quineMonotonize φ :=
        List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, by simp [ht]⟩, rfl⟩
      have hev := (CNF.eval_eq_true_iff x _).mp hψ _ hc'
      obtain ⟨l, hl, hlx⟩ := (Clause.eval_eq_true_iff x _).mp hev
      exact (Clause.eval_eq_true_iff x c).mpr ⟨l, (List.mem_filter.mp hl).1, hlx⟩
  · intro hfx
    rw [CNF.eval_eq_true_iff]
    intro c' hc'
    obtain ⟨c, hcfilt, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨hc, hnotaut⟩ := List.mem_filter.mp hcfilt
    have hnotaut' : ¬∃ v : Fin n, (v, true) ∈ c ∧ (v, false) ∈ c := by
      rw [← isTautClause_eq_true_iff]
      simpa using hnotaut
    by_contra hfalse
    have hnoPos : ∀ v : Fin n, (v, true) ∈ c → x v = false := by
      intro v hv
      by_contra hxv
      have hxv' : x v = true := Bool.eq_true_of_not_eq_false hxv
      have hsat : Clause.eval x (c.filter fun l : Literal (Fin n) ↦ l.2) = true :=
        (Clause.eval_eq_true_iff x _).mpr
          ⟨(v, true), List.mem_filter.mpr ⟨hv, rfl⟩, hxv'⟩
      exact hfalse hsat
    let y : BitString n := fun v ↦ x v || decide ((v, false) ∈ c)
    have hxy : x ≤ y := fun v ↦ by
      cases hx : x v <;> simp [y, hx]
    have hfy : f y = true := le_antisymm (Bool.le_true _) (hfx ▸ hf hxy)
    have hcy : c.eval y = true := (CNF.eval_eq_true_iff y φ).mp (hφ y ▸ hfy) c hc
    obtain ⟨⟨v, b⟩, hvb, hyv⟩ := (Clause.eval_eq_true_iff y c).mp hcy
    cases b with
    | false =>
      have : y v = true := by simp [y, hvb]
      rw [this] at hyv
      exact Bool.noConfusion hyv
    | true =>
      have hxv : x v = false := hnoPos v hvb
      have hnf : (v, false) ∉ c := fun hneg ↦ hnotaut' ⟨v, hvb, hneg⟩
      have : y v = false := by simp [y, hxv, hnf]
      rw [this] at hyv
      exact Bool.noConfusion hyv

/-- Every Boolean function is computed by some CNF formula. -/
theorem exists_cnf_eval_eq (f : BooleanFunction n) :
    ∃ φ : CNF (Fin n), ∀ x, φ.eval x = f x :=
  ⟨Cslib.Circuits.Boolean.AltFormula.cnf f, fun x ↦
    (Cslib.Circuits.Boolean.AltFormula.eval_and_eq_cnf_eval _ x).symm.trans
      (Cslib.Circuits.Boolean.AltFormula.eval_cnf f x)⟩

/-- Every monotone Boolean function is computed by some monotone CNF formula. -/
theorem exists_monotoneCNF_eval_eq {f : BooleanFunction n} (hf : Monotone f) :
    ∃ φ : CNF (Fin n), IsMonotoneCNF φ ∧ ∀ x, φ.eval x = f x := by
  obtain ⟨φ, hφ⟩ := exists_cnf_eval_eq f
  obtain ⟨ψ, hmono, -, hψ⟩ := exists_monotoneCNF_eval_eq_of_monotone hf hφ
  exact ⟨ψ, hmono, hψ⟩

/-- Minimum clause count of a CNF formula computing `f`. -/
noncomputable def minCNFSize (f : BooleanFunction n) : ℕ :=
  sInf {s : ℕ | ∃ φ : CNF (Fin n), (∀ x, φ.eval x = f x) ∧ φ.length = s}

/-- Minimum clause count of a monotone CNF formula computing `f`. -/
noncomputable def minMonotoneCNFSize (f : BooleanFunction n) : ℕ :=
  sInf {s : ℕ | ∃ φ : CNF (Fin n), IsMonotoneCNF φ ∧ (∀ x, φ.eval x = f x) ∧ φ.length = s}

/-- `minCNFSize f` is bounded above by the size of any CNF computing `f`. -/
theorem minCNFSize_le {f : BooleanFunction n} {φ : CNF (Fin n)} (hφ : ∀ x, φ.eval x = f x) :
    minCNFSize f ≤ φ.length :=
  Nat.sInf_le ⟨φ, hφ, rfl⟩

/-- There exists a CNF formula computing `f` of size `minCNFSize f`. -/
theorem exists_cnf_of_minCNFSize (f : BooleanFunction n) :
    ∃ φ : CNF (Fin n), (∀ x, φ.eval x = f x) ∧ φ.length = minCNFSize f := by
  obtain ⟨φ₀, hφ₀⟩ := exists_cnf_eval_eq f
  exact Nat.sInf_mem (s := {s | ∃ φ : CNF (Fin n), (∀ x, φ.eval x = f x) ∧ φ.length = s})
    ⟨φ₀.length, φ₀, hφ₀, rfl⟩

/-- `minMonotoneCNFSize f` is bounded above by the size of any monotone CNF computing `f`. -/
theorem minMonotoneCNFSize_le {f : BooleanFunction n} {φ : CNF (Fin n)} (hmono : IsMonotoneCNF φ)
    (hφ : ∀ x, φ.eval x = f x) : minMonotoneCNFSize f ≤ φ.length :=
  Nat.sInf_le ⟨φ, hmono, hφ, rfl⟩

/-- There exists a monotone CNF formula computing a monotone `f` of size `minMonotoneCNFSize f`. -/
theorem exists_monotoneCNF_of_minMonotoneCNFSize {f : BooleanFunction n} (hf : Monotone f) :
    ∃ φ : CNF (Fin n), IsMonotoneCNF φ ∧ (∀ x, φ.eval x = f x) ∧
      φ.length = minMonotoneCNFSize f := by
  obtain ⟨φ₀, hm₀, hφ₀⟩ := exists_monotoneCNF_eval_eq hf
  exact Nat.sInf_mem
    (s := {s | ∃ φ : CNF (Fin n), IsMonotoneCNF φ ∧ (∀ x, φ.eval x = f x) ∧ φ.length = s})
    ⟨φ₀.length, φ₀, hm₀, hφ₀, rfl⟩

/-- **Quine's theorem** (size equality): for every monotone Boolean function `f`, the minimum
clause count of a monotone CNF computing `f` equals the minimum clause count of an unrestricted
CNF computing `f`. -/
theorem minMonotoneCNFSize_eq_minCNFSize {f : BooleanFunction n} (hf : Monotone f) :
    minMonotoneCNFSize f = minCNFSize f := by
  apply le_antisymm
  · obtain ⟨φ, hφ, hlen⟩ := exists_cnf_of_minCNFSize f
    obtain ⟨ψ, hmono, hle, hψ⟩ := exists_monotoneCNF_eval_eq_of_monotone hf hφ
    exact (minMonotoneCNFSize_le hmono hψ).trans (hle.trans_eq hlen)
  · obtain ⟨φ, -, hφ, hlen⟩ := exists_monotoneCNF_of_minMonotoneCNFSize hf
    exact hlen ▸ minCNFSize_le hφ

end Quine

end CslibFrontier.Logics.Propositional.CNF
