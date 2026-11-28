module

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Circuit.Boolean.FormalComplexityMeasure
public import CslibFrontier.Computability.Circuit.Boolean.Formula
public import CslibFrontier.Computability.Circuit.Boolean.NegationNormalForm
public import CslibFrontier.Computability.Communication.KarchmerWigderson
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Card
import CslibFrontier.Computability.Circuit.Boolean.Formula.ConstantFree
import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
import CslibFrontier.Computability.Circuit.Boolean.KarchmerWigderson
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rectangle Formula Size, Approximate Formula Size, Formal Measures, and Formula Counting

Provides general lower-bound and counting primitives for De Morgan Boolean formulas:

## Main definitions

* `CslibFrontier.Computability.Circuit.Boolean.rectFormulaSize`: minimum leaf size of a
  De Morgan formula separating a combinatorial rectangle `A × B`.
* `CslibFrontier.Computability.Circuit.Boolean.approxFormulaSize`: minimum leaf size of a
  De Morgan formula `q`-approximating a Boolean function `f`.
* `CslibFrontier.Computability.Circuit.Boolean.deMorganFormulaSize`: minimum leaf size of a
  constant-free NNF De Morgan formula computing `f`.
* `CslibFrontier.Computability.Circuit.Boolean.RealFormalComplexityMeasure`: real-valued
  formal complexity measure on `n`-bit Boolean functions.
* `CslibFrontier.Computability.Circuit.Boolean.binEntropy`: binary entropy function
  `h(x) = -x log₂ x - (1 - x) log₂ (1 - x)`.

## Main results

* `CslibFrontier.Computability.Circuit.Boolean.formal_complexity_measure_le_formulaSize`:
  every real-valued formal complexity measure lower-bounds constant-free De Morgan formula
  size.
* `CslibFrontier.Computability.Circuit.Boolean.rectFormulaSize_eq_min_kwProtocol_leafCount`:
  equivalence between rectangle formula size and minimum Karchmer–Wigderson protocol leaf
  count on nonempty disjoint rectangles.
* `CslibFrontier.Computability.Circuit.Boolean.approxFormulaSize_le_rectFormulaSize` and
  `approxFormulaSize_le_two_pow_mul`: rectangle lower bound and DNF upper bound for
  approximate De Morgan formula size.
* `CslibFrontier.Computability.Circuit.Boolean.choose_le_two_rpow_binEntropy`: binary
  entropy upper bound on binomial coefficients.
* `CslibFrontier.Computability.Circuit.Boolean.card_deMorganFormulas_le`: there are at most
  `(17 * n) ^ l` constant-free NNF De Morgan formulas over `n` variables of leaf size `≤ l`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Boolean

open Cslib Cslib.Circuits Cslib.Communication Finset

/-- A De Morgan formula `F` separates the combinatorial rectangle `A × B` if `F(a) = true`
for all `a ∈ A` and `F(b) = false` for all `b ∈ B`. -/
@[expose] def FormulaSeparates {r : ℕ} (F : Formula Boolean.signature r)
    (A B : Set (BitString r)) : Prop :=
  (∀ a ∈ A, F.eval Boolean.interpretation a = true) ∧
    (∀ b ∈ B, F.eval Boolean.interpretation b = false)

/-- Minimum leaf size of a De Morgan formula separating `A × B` (equals `0` if `A = ∅` or
`B = ∅`, and equals the minimum leaf count of a KW protocol separating `A × B` when both
are nonempty). -/
noncomputable def rectFormulaSize {r : ℕ} (A B : Set (BitString r)) : ℕ :=
  sInf {L | ∃ F : Formula Boolean.signature r, FormulaSeparates F A B ∧ F.leafSize = L}

theorem rectFormulaSize_eq_sInf {r : ℕ} (A B : Set (BitString r)) :
    rectFormulaSize A B =
      sInf {L | ∃ F : Formula Boolean.signature r, FormulaSeparates F A B ∧ F.leafSize = L} := by
  simp only [rectFormulaSize]

/-- A De Morgan formula `F` `q`-approximates `f` if it agrees with `f` on at least a
`q` fraction of inputs. -/
@[expose] def Approximates {r : ℕ} (q : ℝ) (F : Formula Boolean.signature r)
    (f : BooleanFunction r) : Prop :=
  q * (2 ^ r : ℝ) ≤ ((univ.filter fun x => F.eval Boolean.interpretation x = f x).card : ℝ)

theorem approximates_iff {r : ℕ} {q : ℝ} {F : Formula Boolean.signature r}
    {f : BooleanFunction r} :
    Approximates q F f ↔
      q * (2 ^ r : ℝ) ≤ ((univ.filter fun x => F.eval Boolean.interpretation x = f x).card : ℝ) :=
  Iff.rfl

/-- Smallest leaf size of a De Morgan formula `q`-approximating `f`. -/
noncomputable def approxFormulaSize {r : ℕ} (q : ℝ) (f : BooleanFunction r) : ℕ :=
  sInf {L | ∃ F : Formula Boolean.signature r, Approximates q F f ∧ F.leafSize = L}

theorem approxFormulaSize_eq_sInf {r : ℕ} (q : ℝ) (f : BooleanFunction r) :
    approxFormulaSize q f =
      sInf {L | ∃ F : Formula Boolean.signature r, Approximates q F f ∧ F.leafSize = L} := by
  simp only [approxFormulaSize]

/-- Smallest leaf size of a constant-free NNF De Morgan formula computing `f`. -/
noncomputable def deMorganFormulaSize {r : ℕ} (f : BooleanFunction r) : ℕ :=
  sInf {L | ∃ F : Formula Boolean.signature r,
    F.IsConstantFree ∧ F.IsNNF ∧ F.Computes Boolean.interpretation f ∧ F.leafSize = L}

theorem deMorganFormulaSize_eq_sInf {r : ℕ} (f : BooleanFunction r) :
    deMorganFormulaSize f =
      sInf {L | ∃ F : Formula Boolean.signature r,
        F.IsConstantFree ∧ F.IsNNF ∧ F.Computes Boolean.interpretation f ∧ F.leafSize = L} := by
  simp only [deMorganFormulaSize]

/-- Real-valued formal complexity measure on `n`-variable Boolean functions. -/
@[ext]
structure RealFormalComplexityMeasure (n : ℕ) where
  /-- Measure value on each `n`-bit Boolean function. -/
  measure : BooleanFunction n → ℝ
  /-- Positive literals have measure at most `1`. -/
  input_le (i : Fin n) : measure (fun x => x i) ≤ 1
  /-- Negative literals have measure at most `1`. -/
  not_input_le (i : Fin n) : measure (fun x => !(x i)) ≤ 1
  /-- Subadditivity under conjunction. -/
  and_le (f g : BooleanFunction n) :
    measure (fun x => f x && g x) ≤ measure f + measure g
  /-- Subadditivity under disjunction. -/
  or_le (f g : BooleanFunction n) :
    measure (fun x => f x || g x) ≤ measure f + measure g


/-- Both polarities of a constant-free De Morgan formula are bounded by its leaf size under
any real-valued formal complexity measure. -/
theorem RealFormalComplexityMeasure.eval_le_leafSize {n : ℕ}
    (μ : RealFormalComplexityMeasure n) (F : Formula Boolean.signature n)
    (hF : F.IsConstantFree) :
    μ.measure (F.eval Boolean.interpretation) ≤ (F.leafSize : ℝ) ∧
      μ.measure (fun x => !(F.eval Boolean.interpretation x)) ≤ (F.leafSize : ℝ) := by
  induction F with
  | input i =>
    have hev : (Formula.input i).eval Boolean.interpretation = fun x => x i :=
      funext fun x => Formula.eval_input _ _ _
    simpa only [hev, Formula.leafSize_input, Nat.cast_one] using
      And.intro (μ.input_le i) (μ.not_input_le i)
  | gate op args ih =>
    cases op with
    | const c => exact hF.elim
    | not =>
      obtain ⟨hp, hn⟩ := ih 0 hF
      simpa [Formula.eval, Boolean.interpretation, Formula.leafSize, Fin.sum_univ_one] using
        And.intro hn hp
    | and | or =>
      have hp := add_le_add (ih 0 hF.1).1 (ih 1 hF.2).1
      have hn := add_le_add (ih 0 hF.1).2 (ih 1 hF.2).2
      simp only [Formula.eval, Boolean.interpretation, Formula.leafSize, Fin.sum_univ_two,
        Nat.cast_add, Bool.not_and, Bool.not_or]
      first
      | exact ⟨(μ.and_le _ _).trans hp, (μ.or_le _ _).trans hn⟩
      | exact ⟨(μ.or_le _ _).trans hp, (μ.and_le _ _).trans hn⟩

/-- For any real-valued formal complexity measure `μ` and any constant-free formula `F`
computing `f`, `μ(f) ≤ L(F)`. -/
theorem formal_complexity_measure_le_leafSize {n : ℕ}
    (μ : RealFormalComplexityMeasure n) {f : BooleanFunction n}
    {F : Formula Boolean.signature n} (hF : F.IsConstantFree)
    (hf : F.Computes Boolean.interpretation f) :
    μ.measure f ≤ (F.leafSize : ℝ) :=
  (funext hf : F.eval Boolean.interpretation = f) ▸ (μ.eval_le_leafSize F hF).1

/-- Every Boolean function on `n ≥ 1` variables has a constant-free NNF De Morgan formula. -/
theorem exists_constantFree_isNNF_computes {n : ℕ} (hn : 0 < n) (f : BooleanFunction n) :
    ∃ F : Formula Boolean.signature n,
      F.IsConstantFree ∧ F.IsNNF ∧ F.Computes Boolean.interpretation f := by
  obtain ⟨F₀, hF₀⟩ := Formula.exists_computes f
  obtain ⟨G, hcf, hnnf, heval, -⟩ := Formula.exists_constantFree_isNNF_leafSize_le hn F₀
  exact ⟨G, hcf, hnnf, fun x => (heval x).trans (hF₀ x)⟩

/-- For any real-valued formal complexity measure `μ` and any `f ∈ B_n` (`n ≥ 1`),
`μ(f) ≤ L(f)`. -/
theorem formal_complexity_measure_le_formulaSize {n : ℕ} (hn : 0 < n)
    (μ : RealFormalComplexityMeasure n) (f : BooleanFunction n) :
    μ.measure f ≤ (deMorganFormulaSize f : ℝ) := by
  obtain ⟨F₀, hcf₀, hnnf₀, hf₀⟩ := exists_constantFree_isNNF_computes hn f
  have hmem := Nat.sInf_mem (s := {L | ∃ F : Formula Boolean.signature n,
    F.IsConstantFree ∧ F.IsNNF ∧ F.Computes Boolean.interpretation f ∧ F.leafSize = L})
    ⟨F₀.leafSize, F₀, hcf₀, hnnf₀, hf₀, rfl⟩
  rcases hmem with ⟨F, hcf, -, hf, hL⟩
  rw [deMorganFormulaSize_eq_sInf, ← hL]
  exact formal_complexity_measure_le_leafSize μ hcf hf

/-! ### Rectangle formula size and approximate formula size API -/

theorem rectFormulaSize_le {r : ℕ} {A B : Set (BitString r)}
    {F : Formula Boolean.signature r} (hF : FormulaSeparates F A B) :
    rectFormulaSize A B ≤ F.leafSize := by
  rw [rectFormulaSize_eq_sInf]
  exact Nat.sInf_le ⟨F, hF, rfl⟩

/-- Every disjoint rectangle `A × B` is separated by some De Morgan formula (e.g., the
indicator of `A`). -/
theorem exists_formulaSeparates_of_disjoint {r : ℕ} {A B : Set (BitString r)}
    (hdisj : Disjoint A B) :
    ∃ F : Formula Boolean.signature r, FormulaSeparates F A B := by
  classical
  let g : BooleanFunction r := fun x => decide (x ∈ A)
  obtain ⟨F, hF⟩ := Formula.exists_computes g
  refine ⟨F, fun a ha => ?_, fun b hb => ?_⟩
  · simpa [g, ha] using hF a
  · have hbA : b ∉ A := Set.disjoint_right.1 hdisj hb
    simpa [g, hbA] using hF b

/-- Attainment of `rectFormulaSize` on disjoint rectangles. -/
theorem exists_formulaSeparates_leafSize_eq {r : ℕ} {A B : Set (BitString r)}
    (hdisj : Disjoint A B) :
    ∃ F : Formula Boolean.signature r, FormulaSeparates F A B ∧
      F.leafSize = rectFormulaSize A B := by
  obtain ⟨F₀, hF₀⟩ := exists_formulaSeparates_of_disjoint hdisj
  rw [rectFormulaSize_eq_sInf]
  exact Nat.sInf_mem
    (s := {L | ∃ F : Formula Boolean.signature r, FormulaSeparates F A B ∧ F.leafSize = L})
    ⟨F₀.leafSize, F₀, hF₀, rfl⟩

theorem rectFormulaSize_eq_zero_of_empty_left {r : ℕ} (B : Set (BitString r)) :
    rectFormulaSize (∅ : Set (BitString r)) B = 0 :=
  Nat.le_zero.1 (rectFormulaSize_le (F := Formula.const false) ⟨by simp, fun _ _ => rfl⟩)

theorem rectFormulaSize_eq_zero_of_empty_right {r : ℕ} (A : Set (BitString r)) :
    rectFormulaSize A (∅ : Set (BitString r)) = 0 :=
  Nat.le_zero.1 (rectFormulaSize_le (F := Formula.const true) ⟨fun _ _ => rfl, by simp⟩)

/-- Subadditivity of `rectFormulaSize` under union on Alice's side. -/
theorem rectFormulaSize_union_left {r : ℕ} {A₁ A₂ B : Set (BitString r)}
    (h₁ : Disjoint A₁ B) (h₂ : Disjoint A₂ B) :
    rectFormulaSize (A₁ ∪ A₂) B ≤ rectFormulaSize A₁ B + rectFormulaSize A₂ B := by
  obtain ⟨F₁, hF₁, hL₁⟩ := exists_formulaSeparates_leafSize_eq h₁
  obtain ⟨F₂, hF₂, hL₂⟩ := exists_formulaSeparates_leafSize_eq h₂
  have hsep : FormulaSeparates (F₁.or F₂) (A₁ ∪ A₂) B := by
    refine ⟨?_, fun b hb => by simp [hF₁.2 b hb, hF₂.2 b hb]⟩
    rintro a (ha | ha)
    · simp [hF₁.1 a ha]
    · simp [hF₂.1 a ha]
  calc rectFormulaSize (A₁ ∪ A₂) B ≤ (F₁.or F₂).leafSize := rectFormulaSize_le hsep
    _ = F₁.leafSize + F₂.leafSize := Formula.leafSize_or F₁ F₂
    _ = rectFormulaSize A₁ B + rectFormulaSize A₂ B := by rw [hL₁, hL₂]

/-- Subadditivity of `rectFormulaSize` under union on Bob's side. -/
theorem rectFormulaSize_union_right {r : ℕ} {A B₁ B₂ : Set (BitString r)}
    (h₁ : Disjoint A B₁) (h₂ : Disjoint A B₂) :
    rectFormulaSize A (B₁ ∪ B₂) ≤ rectFormulaSize A B₁ + rectFormulaSize A B₂ := by
  obtain ⟨F₁, hF₁, hL₁⟩ := exists_formulaSeparates_leafSize_eq h₁
  obtain ⟨F₂, hF₂, hL₂⟩ := exists_formulaSeparates_leafSize_eq h₂
  have hsep : FormulaSeparates (F₁.and F₂) A (B₁ ∪ B₂) := by
    refine ⟨fun a ha => by simp [hF₁.1 a ha, hF₂.1 a ha], ?_⟩
    rintro b (hb | hb)
    · simp [hF₁.2 b hb]
    · simp [hF₂.2 b hb]
  calc rectFormulaSize A (B₁ ∪ B₂) ≤ (F₁.and F₂).leafSize := rectFormulaSize_le hsep
    _ = F₁.leafSize + F₂.leafSize := Formula.leafSize_and F₁ F₂
    _ = rectFormulaSize A B₁ + rectFormulaSize A B₂ := by rw [hL₁, hL₂]

/-- If every `a ∈ A` and `b ∈ B` differ at a fixed coordinate `j`, then
`rectFormulaSize A B ≤ 1`. -/
theorem rectFormulaSize_le_one_of_differsAt {r : ℕ} {A B : Set (BitString r)} {j : Fin r}
    (hdiff : ∀ a ∈ A, ∀ b ∈ B, a j ≠ b j) :
    rectFormulaSize A B ≤ 1 := by
  by_cases hA : A = ∅
  · simp [hA, rectFormulaSize_eq_zero_of_empty_left]
  by_cases hB : B = ∅
  · simp [hB, rectFormulaSize_eq_zero_of_empty_right]
  obtain ⟨a₀, ha₀⟩ := Set.nonempty_iff_ne_empty.2 hA
  obtain ⟨b₀, hb₀⟩ := Set.nonempty_iff_ne_empty.2 hB
  cases ha₀j : a₀ j with
  | true =>
    have hb₀j : b₀ j = false := by
      have h := hdiff a₀ ha₀ b₀ hb₀; rw [ha₀j] at h; cases hb : b₀ j <;> simp_all
    refine (rectFormulaSize_le (F := Formula.input j) ⟨fun a ha => ?_, fun b hb => ?_⟩).trans_eq
      (Formula.leafSize_input j)
    · have h := hdiff a ha b₀ hb₀; rw [hb₀j] at h; cases ha' : a j <;> simp_all
    · have h := hdiff a₀ ha₀ b hb; rw [ha₀j] at h; cases hb' : b j <;> simp_all
  | false =>
    have hb₀j : b₀ j = true := by
      have h := hdiff a₀ ha₀ b₀ hb₀; rw [ha₀j] at h; cases hb : b₀ j <;> simp_all
    refine (rectFormulaSize_le (F := (Formula.input j).not) ⟨fun a ha => ?_, fun b hb => ?_⟩).trans
      (by simp)
    · have h := hdiff a ha b₀ hb₀
      rw [hb₀j] at h
      simp only [Formula.eval_not, Formula.eval_input, Bool.not_eq_true']
      cases ha' : a j <;> simp_all
    · have h := hdiff a₀ ha₀ b hb
      rw [ha₀j] at h
      simp only [Formula.eval_not, Formula.eval_input, Bool.not_eq_false']
      cases hb' : b j <;> simp_all

/-- The KW formula of a protocol has leaf size at most the protocol's leaf count. -/
private theorem leafSize_kwFormula_le {r : ℕ} (p : KWProtocol (Fin r))
    (A B : Set (BitString r)) :
    (p.kwFormula A B).leafSize ≤ p.leafCount := by
  induction p generalizing A B with
  | output i =>
    simp only [Protocol.kwFormula, Protocol.leafCount_output]
    split_ifs <;> simp
  | alice send p₀ p₁ ih₀ ih₁ =>
    rw [Protocol.kwFormula, Formula.leafSize_or, Protocol.leafCount_alice]
    exact Nat.add_le_add (ih₀ _ _) (ih₁ _ _)
  | bob send p₀ p₁ ih₀ ih₁ =>
    rw [Protocol.kwFormula, Formula.leafSize_and, Protocol.leafCount_bob]
    exact Nat.add_le_add (ih₀ _ _) (ih₁ _ _)

/-- A simplified formula's KW protocol has leaf count equal to the formula's leaf size. -/
private theorem leafCount_kwProtocol_of_isSimplified {r : ℕ} [NeZero r]
    {F : Formula Boolean.signature r} (hF : F.IsSimplified) (onAlice : Bool) :
    (F.kwProtocol onAlice).leafCount = F.leafSize := by
  induction hF generalizing onAlice with
  | input i => rfl
  | not_input i => simp [Formula.kwProtocol, Formula.not]
  | and h₁ h₂ ih₁ ih₂ =>
    cases onAlice <;> simp [Formula.kwProtocol, Formula.and, ih₁, ih₂]
  | or h₁ h₂ ih₁ ih₂ =>
    cases onAlice <;> simp [Formula.kwProtocol, Formula.or, ih₁, ih₂, Nat.add_comm]
  | not_and h₁ h₂ ih₁ ih₂ =>
    cases onAlice <;> simp [Formula.kwProtocol, Formula.not, Formula.and, ih₁, ih₂]
  | not_or h₁ h₂ ih₁ ih₂ =>
    cases onAlice <;> simp [Formula.kwProtocol, Formula.not, Formula.or, ih₁, ih₂, Nat.add_comm]

/-- For nonempty disjoint `A, B ⊆ {0,1}^r`, `rectFormulaSize A B` equals the minimum number of
leaves in a KW protocol separating `A × B`. -/
theorem rectFormulaSize_eq_min_kwProtocol_leafCount {r : ℕ} [NeZero r]
    {A B : Set (BitString r)} (hA : A.Nonempty) (hB : B.Nonempty) (hdisj : Disjoint A B) :
    rectFormulaSize A B =
      sInf {L | ∃ p : KWProtocol (Fin r), p.Solves DiffersAt A B ∧ p.leafCount = L} := by
  obtain ⟨F, hF, hFL⟩ := exists_formulaSeparates_leafSize_eq hdisj
  let F' := F.restrict BitString.PartialAssignment.empty
  have hF'_eval : ∀ x, F'.eval Boolean.interpretation x = F.eval Boolean.interpretation x := by
    intro x; simp [F']
  have hF'_sep : FormulaSeparates F' A B :=
    ⟨fun a ha => (hF'_eval a).trans (hF.1 a ha), fun b hb => (hF'_eval b).trans (hF.2 b hb)⟩
  have hF'_leaf : F'.leafSize ≤ F.leafSize := by
    simpa only [F', BitString.PartialAssignment.free_empty, Formula.leafSizeIn_univ] using
      Formula.leafSize_restrict_le BitString.PartialAssignment.empty F
  have hF'_simp : F'.IsSimplified := by
    rcases Formula.restrict_eq_const_or_isSimplified BitString.PartialAssignment.empty F with
      ⟨c, hc⟩ | hs
    · obtain ⟨a, ha⟩ := hA
      obtain ⟨b, hb⟩ := hB
      have ha' := hF'_sep.1 a ha
      have hb' := hF'_sep.2 b hb
      rw [show F' = Formula.const c from hc, Formula.eval_const] at ha' hb'
      exact Bool.noConfusion (ha'.symm.trans hb')
    · exact hs
  have hp_solves : (F'.kwProtocol true).Solves DiffersAt A B := fun a ha b hb =>
    F'.differsAt_run_kwProtocol true (hF'_sep.1 a ha) (hF'_sep.2 b hb)
  have hnonempty :
      ({L | ∃ p : KWProtocol (Fin r), p.Solves DiffersAt A B ∧ p.leafCount = L}).Nonempty :=
    ⟨(F'.kwProtocol true).leafCount, F'.kwProtocol true, hp_solves, rfl⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp, hpL⟩ := Nat.sInf_mem hnonempty
    rw [← hpL]
    have hsep : FormulaSeparates (p.kwFormula A B) A B :=
      ⟨fun a ha => Protocol.eval_kwFormula_of_mem_left hp ha,
        fun b hb => Protocol.eval_kwFormula_of_mem_right hp hb⟩
    exact (rectFormulaSize_le hsep).trans (leafSize_kwFormula_le p A B)
  · calc sInf {L | ∃ p : KWProtocol (Fin r), p.Solves DiffersAt A B ∧ p.leafCount = L}
        ≤ (F'.kwProtocol true).leafCount := Nat.sInf_le ⟨F'.kwProtocol true, hp_solves, rfl⟩
      _ = F'.leafSize := leafCount_kwProtocol_of_isSimplified hF'_simp true
      _ ≤ F.leafSize := hF'_leaf
      _ = rectFormulaSize A B := hFL

/-! ### Approximate formula size `L_{3/4}(f)` properties -/

theorem approxFormulaSize_le {r : ℕ} {q : ℝ} {f : BooleanFunction r}
    {F : Formula Boolean.signature r} (hF : Approximates q F f) :
    approxFormulaSize q f ≤ F.leafSize := by
  rw [approxFormulaSize_eq_sInf]
  exact Nat.sInf_le ⟨F, hF, rfl⟩

/-- Every Boolean function `f` is `q`-approximated by itself for all `q ≤ 1`, hence
`approxFormulaSize q f` is attained. -/
theorem exists_approximates_leafSize_eq {r : ℕ} {q : ℝ} (hq : q ≤ 1)
    (f : BooleanFunction r) :
    ∃ F : Formula Boolean.signature r, Approximates q F f ∧
      F.leafSize = approxFormulaSize q f := by
  obtain ⟨F₀, hF₀⟩ := Formula.exists_computes f
  have happrox : Approximates q F₀ f := by
    rw [approximates_iff]
    have hfilt : (univ.filter fun x => F₀.eval Boolean.interpretation x = f x) = univ := by
      ext x; simp [hF₀ x]
    rw [hfilt, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    push_cast
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ r by positivity]
  rw [approxFormulaSize_eq_sInf]
  exact Nat.sInf_mem
    (s := {L | ∃ F : Formula Boolean.signature r, Approximates q F f ∧ F.leafSize = L})
    ⟨F₀.leafSize, F₀, happrox, rfl⟩

/-- If `A ⊆ f⁻¹(b)`, `B ⊆ f⁻¹(!b)` and `|A| + |B| ≥ q * 2^r`, then any formula separating
`A × B` (or its negation) `q`-approximates `f`, so `approxFormulaSize q f ≤ rectFormulaSize A B`. -/
theorem approxFormulaSize_le_rectFormulaSize {r : ℕ} {q : ℝ} {f : BooleanFunction r}
    {A B : Finset (BitString r)} {b : Bool}
    (hA : ∀ a ∈ A, f a = b) (hB : ∀ c ∈ B, f c = !b)
    (hcard : q * (2 ^ r : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ)) :
    approxFormulaSize q f ≤ rectFormulaSize (A : Set (BitString r)) (B : Set (BitString r)) := by
  classical
  have hdisj_fin : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    have h1 := hA x hxA
    have h2 := hB x hxB
    rw [h1] at h2
    cases b <;> simp at h2
  have hdisj : Disjoint (A : Set (BitString r)) (B : Set (BitString r)) :=
    Finset.disjoint_coe.2 hdisj_fin
  obtain ⟨F, hF, hFL⟩ := exists_formulaSeparates_leafSize_eq hdisj
  let G : Formula Boolean.signature r := if b then F else F.not
  have hG_leaf : G.leafSize = F.leafSize := by
    cases b <;> simp [G]
  have hG_approx : Approximates q G f := by
    rw [approximates_iff]
    have hsub : A ∪ B ⊆ univ.filter fun x => G.eval Boolean.interpretation x = f x := by
      intro x hx
      rw [mem_filter]
      refine ⟨mem_univ x, ?_⟩
      rcases mem_union.1 hx with hxA | hxB
      · have := hF.1 x hxA
        have := hA x hxA
        cases b <;> simp_all [G]
      · have := hF.2 x hxB
        have := hB x hxB
        cases b <;> simp_all [G]
    have hle : (A.card : ℝ) + (B.card : ℝ) ≤
        ((univ.filter fun x => G.eval Boolean.interpretation x = f x).card : ℝ) := by
      have := (card_union_of_disjoint hdisj_fin).symm.trans_le (card_le_card hsub)
      exact_mod_cast this
    exact hcard.trans hle
  calc approxFormulaSize q f ≤ G.leafSize := approxFormulaSize_le hG_approx
    _ = F.leafSize := hG_leaf
    _ = rectFormulaSize (A : Set (BitString r)) (B : Set (BitString r)) := hFL

/-- Trivial DNF upper bound: `approxFormulaSize q f ≤ 2^r * r` for any `q ≤ 1`. -/
theorem approxFormulaSize_le_two_pow_mul {r : ℕ} {q : ℝ} (hq : q ≤ 1) (f : BooleanFunction r) :
    approxFormulaSize q f ≤ 2 ^ r * r := by
  classical
  let F : Formula Boolean.signature r :=
    Formula.orList ((univ.filter fun z => f z = true).toList.map fun z =>
      Formula.andList ((List.finRange r).map (Formula.literal z)))
  have hF_comp : F.Computes Boolean.interpretation f := by
    intro x
    rw [Bool.eq_iff_iff]
    simp only [F, Formula.eval_orList, List.any_eq_true, List.mem_map,
      mem_toList, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
      rw [Formula.eval_andList, List.all_eq_true] at h
      have hxz : x = z := funext fun i => by
        have := h (Formula.literal z i) (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
        simpa [Formula.eval_literal] using this
      rwa [hxz]
    · intro hx
      refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
      rw [Formula.eval_andList, List.all_eq_true]
      intro G hG
      rcases List.mem_map.1 hG with ⟨i, -, rfl⟩
      simp
  have hF_approx : Approximates q F f := by
    rw [approximates_iff]
    have hfilt : (univ.filter fun x => F.eval Boolean.interpretation x = f x) = univ := by
      ext x; simp [hF_comp x]
    rw [hfilt, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    push_cast
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ r by positivity]
  have hF_leaf : F.leafSize ≤ 2 ^ r * r := by
    simp only [F, Formula.leafSize_orList, List.map_map, Function.comp_def,
      Formula.leafSize_andList, Formula.leafSize_literal, List.map_const', List.sum_replicate,
      List.length_finRange, smul_eq_mul, mul_one, Finset.length_toList]
    have hcard : (univ.filter fun z : BitString r => f z = true).card ≤ 2 ^ r := by
      calc (univ.filter fun z : BitString r => f z = true).card
          ≤ (univ : Finset (BitString r)).card := card_filter_le _ _
        _ = 2 ^ r := by simp
    exact Nat.mul_le_mul_right r hcard
  exact (approxFormulaSize_le hF_approx).trans hF_leaf

/-! ### Binary entropy and binomial coefficient upper bound -/

/-- The binary entropy function `h(x) = -x log₂ x - (1 - x) log₂ (1 - x)`. -/
noncomputable def binEntropy (x : ℝ) : ℝ :=
  -x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x)

/-- `C(N, k) ≤ 2 ^ (h(k / N) * N)` for all `0 ≤ k ≤ N`. -/
theorem choose_le_two_rpow_binEntropy {N k : ℕ} (hk : k ≤ N) :
    (N.choose k : ℝ) ≤ (2 : ℝ) ^ (binEntropy ((k : ℝ) / N) * N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp [Nat.le_zero.1 hk]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp [binEntropy]
  rcases eq_or_lt_of_le hk with rfl | hk_lt
  · have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk_pos.ne'
    simp [binEntropy, div_self hk_ne]
  set p : ℝ := (k : ℝ) / N
  have hN_R : (0 : ℝ) < N := Nat.cast_pos.2 hN_pos
  have hk_R : (0 : ℝ) < k := Nat.cast_pos.2 hk_pos
  have hNmk_R : (0 : ℝ) < ((N - k : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.sub_pos_of_lt hk_lt)
  have hp0 : 0 < p := div_pos hk_R hN_R
  have hp1 : p < 1 := (div_lt_one hN_R).2 (Nat.cast_lt.2 hk_lt)
  have h1mp0 : 0 < 1 - p := sub_pos.2 hp1
  have h1 : (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) ≤ 1 := by
    calc (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)
        ≤ ∑ j ∈ range (N + 1), (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j) :=
          single_le_sum (f := fun j => (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j))
            (fun j _ => by positivity) (mem_range.2 (Nat.lt_succ_of_le hk))
      _ = ∑ j ∈ range (N + 1), p ^ j * (1 - p) ^ (N - j) * (N.choose j : ℝ) :=
          sum_congr rfl fun _ _ => by ring
      _ = (p + (1 - p)) ^ N := (add_pow p (1 - p) N).symm
      _ = 1 := by simp only [add_sub_cancel, one_pow]
  have hexp : p ^ k * (1 - p) ^ (N - k) = (2 : ℝ) ^ (-(binEntropy p * N)) := by
    have hkp : (k : ℝ) = p * N := by simp only [p]; field_simp [hN_R.ne']
    have hNmk : ((N - k : ℕ) : ℝ) = (1 - p) * N := by
      rw [Nat.cast_sub hk, hkp]; ring
    have hpow1 : p ^ k = (2 : ℝ) ^ ((k : ℝ) * Real.logb 2 p) := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hp0, Real.rpow_natCast]
    have hpow2 : (1 - p) ^ (N - k) = (2 : ℝ) ^ (((N - k : ℕ) : ℝ) * Real.logb 2 (1 - p)) := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) h1mp0, Real.rpow_natCast]
    rw [hpow1, hpow2, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    rw [binEntropy, hkp, hNmk]
    ring
  rw [mul_assoc, hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv] at h1
  exact (div_le_one (Real.rpow_pos_of_pos (by norm_num) _)).1 h1

/-! ### Counting constant-free NNF De Morgan formulas -/

/-- Explicit inductive type of constant-free NNF De Morgan formulas over `n` variables:
leaves are literals `x_i` or `¬x_i`, internal nodes are binary `∧`/`∨`. -/
private inductive DMFormula (n : ℕ) : Type where
  | lit (i : Fin n) (neg : Bool) : DMFormula n
  | and (a b : DMFormula n) : DMFormula n
  | or (a b : DMFormula n) : DMFormula n
  deriving DecidableEq

namespace DMFormula

private def leafSize {n : ℕ} : DMFormula n → ℕ
  | .lit _ _ => 1
  | .and a b => a.leafSize + b.leafSize
  | .or a b => a.leafSize + b.leafSize

private theorem leafSize_pos {n : ℕ} (F : DMFormula n) : 1 ≤ F.leafSize := by
  induction F with
  | lit _ _ => exact le_rfl
  | and _ _ ih₁ _ | or _ _ ih₁ _ => simp only [leafSize]; omega

private def toFormula {n : ℕ} : DMFormula n → Formula Boolean.signature n
  | .lit i false => Formula.input i
  | .lit i true => (Formula.input i).not
  | .and a b => a.toFormula.and b.toFormula
  | .or a b => a.toFormula.or b.toFormula

private theorem toFormula_leafSize {n : ℕ} (F : DMFormula n) :
    F.toFormula.leafSize = F.leafSize := by
  induction F with
  | lit i b => cases b <;> simp [toFormula, leafSize]
  | and a b iha ihb => simp [toFormula, leafSize, iha, ihb]
  | or a b iha ihb => simp [toFormula, leafSize, iha, ihb]

private theorem toFormula_isConstantFree {n : ℕ} (F : DMFormula n) :
    F.toFormula.IsConstantFree := by
  induction F with
  | lit i b => cases b <;> trivial
  | and a b iha ihb => exact ⟨iha, ihb⟩
  | or a b iha ihb => exact ⟨iha, ihb⟩

private theorem toFormula_isNNF {n : ℕ} (F : DMFormula n) :
    F.toFormula.IsNNF := by
  induction F with
  | lit i b =>
    cases b
    · exact .input i
    · exact .not_input i
  | and a b iha ihb => exact .and iha ihb
  | or a b iha ihb => exact .or iha ihb

private theorem exists_toFormula_eq {n : ℕ} {F : Formula Boolean.signature n}
    (hcf : F.IsConstantFree) (hnnf : F.IsNNF) :
    ∃ D : DMFormula n, D.toFormula = F := by
  induction hnnf with
  | input i => exact ⟨.lit i false, rfl⟩
  | not_input i => exact ⟨.lit i true, rfl⟩
  | const _ => exact hcf.elim
  | and _ _ ih₁ ih₂ =>
    obtain ⟨D₁, rfl⟩ := ih₁ hcf.1
    obtain ⟨D₂, rfl⟩ := ih₂ hcf.2
    exact ⟨.and D₁ D₂, rfl⟩
  | or _ _ ih₁ ih₂ =>
    obtain ⟨D₁, rfl⟩ := ih₁ hcf.1
    obtain ⟨D₂, rfl⟩ := ih₂ hcf.2
    exact ⟨.or D₁ D₂, rfl⟩

/-- Preorder serialization of a `DMFormula n` into `(shape bits, leaf literals, gate ops)`. -/
private def encode {n : ℕ} : DMFormula n → List Bool × List (Fin n × Bool) × List Bool
  | .lit i b => ([true], [(i, b)], [])
  | .and a b =>
    let (sa, la, ga) := a.encode
    let (sb, lb, gb) := b.encode
    (false :: sa ++ sb, la ++ lb, false :: ga ++ gb)
  | .or a b =>
    let (sa, la, ga) := a.encode
    let (sb, lb, gb) := b.encode
    (false :: sa ++ sb, la ++ lb, true :: ga ++ gb)

private theorem encode_lengths {n : ℕ} (F : DMFormula n) :
    (F.encode).1.length = 2 * F.leafSize - 1 ∧
      (F.encode).2.1.length = F.leafSize ∧
      (F.encode).2.2.length = F.leafSize - 1 := by
  induction F with
  | lit i b => simp [encode, leafSize]
  | and a b iha ihb | or a b iha ihb =>
    have ha := a.leafSize_pos
    have hb := b.leafSize_pos
    rcases hpa : a.encode with ⟨sa, la, ga⟩
    rcases hpb : b.encode with ⟨sb, lb, gb⟩
    simp only [hpa, hpb] at iha ihb
    rcases iha with ⟨ha1, ha2, ha3⟩
    rcases ihb with ⟨hb1, hb2, hb3⟩
    simp only [encode, hpa, hpb, leafSize, List.length_cons, List.length_append]
    omega

/-- Prefix-code property of `encode`: if two formulas have encoded triples that agree on a
prefix, the formulas (and hence their tails) coincide. -/
private theorem encode_prefix_inj {n : ℕ} (F₁ F₂ : DMFormula n)
    {s₁ s₂ : List Bool} {l₁ l₂ : List (Fin n × Bool)} {g₁ g₂ : List Bool}
    (hs : F₁.encode.1 ++ s₁ = F₂.encode.1 ++ s₂)
    (hl : F₁.encode.2.1 ++ l₁ = F₂.encode.2.1 ++ l₂)
    (hg : F₁.encode.2.2 ++ g₁ = F₂.encode.2.2 ++ g₂) :
    F₁ = F₂ ∧ s₁ = s₂ ∧ l₁ = l₂ ∧ g₁ = g₂ := by
  induction F₁ generalizing F₂ s₁ s₂ l₁ l₂ g₁ g₂ with
  | lit i₁ b₁ =>
    cases F₂ with
    | lit i₂ b₂ =>
      simp only [encode, List.cons_append, List.nil_append, List.cons.injEq,
        Prod.mk.injEq] at hs hl hg
      exact ⟨by rw [hl.1.1, hl.1.2], hs.2, hl.2, hg⟩
    | and _ _ | or _ _ =>
      simp [encode] at hs
  | and a₁ b₁ iha ihb =>
    cases F₂ with
    | lit _ _ => simp [encode] at hs
    | or _ _ => simp [encode] at hg
    | and a₂ b₂ =>
      simp only [encode, List.cons_append, List.append_assoc, List.cons.injEq] at hs hl hg
      obtain ⟨rfl, hs', hl', hg'⟩ := iha a₂ hs.2 hl hg.2
      obtain ⟨rfl, hs'', hl'', hg''⟩ := ihb b₂ hs' hl' hg'
      exact ⟨rfl, hs'', hl'', hg''⟩
  | or a₁ b₁ iha ihb =>
    cases F₂ with
    | lit _ _ => simp [encode] at hs
    | and _ _ => simp [encode] at hg
    | or a₂ b₂ =>
      simp only [encode, List.cons_append, List.append_assoc, List.cons.injEq] at hs hl hg
      obtain ⟨rfl, hs', hl', hg'⟩ := iha a₂ hs.2 hl hg.2
      obtain ⟨rfl, hs'', hl'', hg''⟩ := ihb b₂ hs' hl' hg'
      exact ⟨rfl, hs'', hl'', hg''⟩

private theorem encode_injective {n : ℕ} : Function.Injective (@encode n) := by
  intro F₁ F₂ h
  have hs : F₁.encode.1 ++ [] = F₂.encode.1 ++ [] := by simp [h]
  have hl : F₁.encode.2.1 ++ [] = F₂.encode.2.1 ++ [] := by simp [h]
  have hg : F₁.encode.2.2 ++ [] = F₂.encode.2.2 ++ [] := by simp [h]
  exact (encode_prefix_inj F₁ F₂ hs hl hg).1

/-- Number of `DMFormula n` with exact leaf size `k` (`k ≥ 1`) is at most
`2^(2k - 1) * (2n)^k * 2^(k - 1)` (via the preorder encoding). -/
private theorem ncard_exact_leafSize {n k : ℕ} (hk : 1 ≤ k) :
    Nat.card {F : DMFormula n // F.leafSize = k} ≤
      2 ^ (2 * k - 1) * (2 * n) ^ k * 2 ^ (k - 1) := by
  let enc : {F : DMFormula n // F.leafSize = k} →
      (Fin (2 * k - 1) → Bool) × (Fin k → Fin n × Bool) × (Fin (k - 1) → Bool) := fun ⟨F, hF⟩ =>
    let len := F.encode_lengths
    (fun j => F.encode.1[j.val]'(by omega),
     fun j => F.encode.2.1[j.val]'(by omega),
     fun j => F.encode.2.2[j.val]'(by omega))
  have hinj : Function.Injective enc := by
    rintro ⟨F₁, hF₁⟩ ⟨F₂, hF₂⟩ heq
    have hlen₁ := F₁.encode_lengths
    have hlen₂ := F₂.encode_lengths
    have h1 : F₁.encode.1 = F₂.encode.1 := by
      refine List.ext_getElem (by omega) fun j hj₁ hj₂ => ?_
      have := congrFun (congrArg Prod.fst heq) ⟨j, by omega⟩
      exact this
    have h2 : F₁.encode.2.1 = F₂.encode.2.1 := by
      refine List.ext_getElem (by omega) fun j hj₁ hj₂ => ?_
      have := congrFun (congrArg (fun p => p.2.1) heq) ⟨j, by omega⟩
      exact this
    have h3 : F₁.encode.2.2 = F₂.encode.2.2 := by
      refine List.ext_getElem (by omega) fun j hj₁ hj₂ => ?_
      have := congrFun (congrArg (fun p => p.2.2) heq) ⟨j, by omega⟩
      exact this
    have hpair : F₁.encode = F₂.encode := Prod.ext h1 (Prod.ext h2 h3)
    exact Subtype.ext (encode_injective hpair)
  have : Finite {F : DMFormula n // F.leafSize = k} := Finite.of_injective enc hinj
  calc Nat.card {F : DMFormula n // F.leafSize = k}
      ≤ Nat.card ((Fin (2 * k - 1) → Bool) × (Fin k → Fin n × Bool) × (Fin (k - 1) → Bool)) :=
        Nat.card_le_card_of_injective enc hinj
    _ = 2 ^ (2 * k - 1) * (2 * n) ^ k * 2 ^ (k - 1) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod]
        simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_prod]
        ring

private theorem finite_exact_leafSize (n k : ℕ) :
    Finite {F : DMFormula n // F.leafSize = k} := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact @Finite.of_fintype _ ⟨∅, fun ⟨F, hF⟩ => False.elim (by have := F.leafSize_pos; omega)⟩
  · let enc : {F : DMFormula n // F.leafSize = k} →
        (Fin (2 * k - 1) → Bool) × (Fin k → Fin n × Bool) × (Fin (k - 1) → Bool) := fun ⟨F, hF⟩ =>
      let len := F.encode_lengths
      (fun j => F.encode.1[j.val]'(by omega),
       fun j => F.encode.2.1[j.val]'(by omega),
       fun j => F.encode.2.2[j.val]'(by omega))
    refine Finite.of_injective enc ?_
    rintro ⟨F₁, hF₁⟩ ⟨F₂, hF₂⟩ heq
    have hlen₁ := F₁.encode_lengths
    have hlen₂ := F₂.encode_lengths
    have h1 : F₁.encode.1 = F₂.encode.1 := List.ext_getElem (by omega) fun j _ _ =>
      congrFun (congrArg Prod.fst heq) ⟨j, by omega⟩
    have h2 : F₁.encode.2.1 = F₂.encode.2.1 := List.ext_getElem (by omega) fun j _ _ =>
      congrFun (congrArg (fun p => p.2.1) heq) ⟨j, by omega⟩
    have h3 : F₁.encode.2.2 = F₂.encode.2.2 := List.ext_getElem (by omega) fun j _ _ =>
      congrFun (congrArg (fun p => p.2.2) heq) ⟨j, by omega⟩
    exact Subtype.ext (encode_injective (Prod.ext h1 (Prod.ext h2 h3)))

end DMFormula

/-- For all `l ≥ 1`, the number of constant-free NNF De Morgan
formulas over `n` variables with at most `l` leaves is at most `(17 * n) ^ l`. -/
theorem card_deMorganFormulas_le (n : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    Nat.card {F : Formula Boolean.signature n //
      F.IsConstantFree ∧ F.IsNNF ∧ F.leafSize ≤ l} ≤ (17 * n) ^ l := by
  let S := {F : Formula Boolean.signature n // F.IsConstantFree ∧ F.IsNNF ∧ F.leafSize ≤ l}
  let T := (k : Fin l) × {F : DMFormula n // F.leafSize = k.val + 1}
  let φ : S → T := fun ⟨F, hcf, hnnf, hle⟩ =>
    let D := (DMFormula.exists_toFormula_eq hcf hnnf).choose
    have hD_eq : D.toFormula = F := (DMFormula.exists_toFormula_eq hcf hnnf).choose_spec
    have hD_leaf : D.leafSize = F.leafSize := by
      rw [← DMFormula.toFormula_leafSize, hD_eq]
    have hD_pos : 1 ≤ D.leafSize := D.leafSize_pos
    let idx : Fin l := ⟨D.leafSize - 1, by omega⟩
    ⟨idx, ⟨D, by change D.leafSize = (D.leafSize - 1) + 1; omega⟩⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨F₁, hcf₁, hnnf₁, hle₁⟩ ⟨F₂, hcf₂, hnnf₂, hle₂⟩ heq
    have hD : (DMFormula.exists_toFormula_eq hcf₁ hnnf₁).choose =
        (DMFormula.exists_toFormula_eq hcf₂ hnnf₂).choose :=
      congrArg (fun x : T => x.2.1) heq
    have hF := congrArg DMFormula.toFormula hD
    rw [(DMFormula.exists_toFormula_eq hcf₁ hnnf₁).choose_spec,
      (DMFormula.exists_toFormula_eq hcf₂ hnnf₂).choose_spec] at hF
    exact Subtype.ext hF
  have _ : ∀ k : Fin l, Finite {F : DMFormula n // F.leafSize = k.val + 1} := fun k =>
    DMFormula.finite_exact_leafSize n (k.val + 1)
  have _ : Finite T := Finite.instSigma
  have _ : Finite S := Finite.of_injective φ hφ_inj
  have hsum_card : Nat.card T = ∑ k : Fin l, Nat.card {F : DMFormula n // F.leafSize =
    k.val + 1} := by
    let _ (k : Fin l) := Fintype.ofFinite {F : DMFormula n // F.leafSize = k.val + 1}
    simp only [T, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hterm (k : Fin l) :
      4 * Nat.card {F : DMFormula n // F.leafSize = k.val + 1} ≤ (16 * n) ^ (k.val + 1) := by
    have h1 := DMFormula.ncard_exact_leafSize (n := n) (k := k.val + 1) (by omega)
    have h2k : 2 * (k.val + 1) - 1 = 2 * k.val + 1 := by omega
    have hk1 : k.val + 1 - 1 = k.val := by omega
    rw [h2k, hk1] at h1
    have hpow : 4 * (2 ^ (2 * k.val + 1) * (2 * n) ^ (k.val + 1) * 2 ^ k.val) =
        (16 * n) ^ (k.val + 1) := by
      rw [mul_pow, mul_pow, pow_succ (16 : ℕ) k.val, pow_succ n k.val]
      have h16 : (16 : ℕ) ^ k.val = 2 ^ (4 * k.val) := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
      rw [h16]
      ring_nf
    calc 4 * Nat.card {F : DMFormula n // F.leafSize = k.val + 1}
        ≤ 4 * (2 ^ (2 * k.val + 1) * (2 * n) ^ (k.val + 1) * 2 ^ k.val) :=
          Nat.mul_le_mul_left 4 h1
      _ = (16 * n) ^ (k.val + 1) := hpow
  have hgeom : ∑ k : Fin l, (16 * n) ^ (k.val + 1) ≤ 4 * (17 * n) ^ l := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp [zero_pow (by omega : l ≠ 0)]
    have hgeo_direct : ∀ m : ℕ, 15 * ∑ k ∈ range m, (16 * n) ^ (k + 1) ≤
        16 * (16 * n) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [sum_range_succ, mul_add, pow_succ (16 * n) m]
        have hge : 16 ≤ 16 * n := by omega
        have hmul := Nat.mul_le_mul_left ((16 * n) ^ m) hge
        linarith
    rw [Fin.sum_univ_eq_sum_range (fun k => (16 * n) ^ (k + 1)) l]
    have hmul15 : 15 * ∑ k ∈ range l, (16 * n) ^ (k + 1) ≤ 15 * (4 * (17 * n) ^ l) := by
      calc 15 * ∑ k ∈ range l, (16 * n) ^ (k + 1)
          ≤ 16 * (16 * n) ^ l := hgeo_direct l
        _ ≤ 60 * (17 * n) ^ l := Nat.mul_le_mul (by norm_num)
            (Nat.pow_le_pow_left (by omega) l)
        _ = 15 * (4 * (17 * n) ^ l) := by ring
    exact Nat.le_of_mul_le_mul_left hmul15 (by norm_num)
  have hmul4 : 4 * Nat.card S ≤ 4 * (17 * n) ^ l := by
    calc 4 * Nat.card S ≤ 4 * Nat.card T :=
      Nat.mul_le_mul_left 4 (Nat.card_le_card_of_injective φ hφ_inj)
      _ = ∑ k : Fin l, 4 * Nat.card {F : DMFormula n // F.leafSize = k.val + 1} := by
          rw [hsum_card, mul_sum]
      _ ≤ ∑ k : Fin l, (16 * n) ^ (k.val + 1) := sum_le_sum fun k _ => hterm k
      _ ≤ 4 * (17 * n) ^ l := hgeom
  exact Nat.le_of_mul_le_mul_left hmul4 (by norm_num)

end CslibFrontier.Computability.Circuit.Boolean
