module

public import CslibFrontier.Probability.Minimax
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Basic
public import CslibFrontier.Computability.Complexity.BlackBoxTFNP.QueryTree
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Black-Box TFNP, Reducibility, Yao's Principle, Honesty, Perceptiveness, and Restrictions

This module develops the core theory of black-box total NP search problems (`TFNP`):

* `IsPolyLog`: polylogarithmic growth bounds `poly(log N)` with closure and asymptotic properties.
* `SearchProblemInstance`, `SearchProblem`, `SearchProblem.InTFNP`: black-box total search
  problems with polylogarithmic-depth decision-tree verifiers.
* `PseudoReduction`, `ReducibleOn`, `Reducible`: deterministic pseudo-reductions and black-box
  reductions, with reflexivity, transitivity, and brute-force eventual-to-all extension.
* `RandPseudoReduction`, `RandReducibleOn`, `RandReducible`: randomized pseudo-reductions and
  randomized black-box reductions, together with Yao's minimax equivalence via
  `CslibFrontier.Probability.Minimax`.
* `PseudoReduction.IsHonest`, `PseudoReduction.IsPerceptive`, `PseudoReduction.toHonest`,
  `PseudoReduction.toPerceptive`: honest and perceptive pseudo-reductions, polynomial-blowup
  transformations preserving success, and bad-input partial-assignment witness structure.
* `SearchProblemInstance.restrict`, `restrictDomain`, `PseudoReduction.restrict`, and
  bad-input lifting under restriction.
-/

public section

namespace CslibFrontier.Computability.Complexity.BlackBoxTFNP

open Filter

/-! ### Polylogarithmic Bounds -/

/-- A function `f : ℕ → ℕ` is polylogarithmic (`poly(log N)`): there exist constants `C, k : ℕ`
such that `f N ≤ C * (Nat.log 2 N + 1) ^ k` for all `N`. -/
@[expose] def IsPolyLog (f : ℕ → ℕ) : Prop :=
  ∃ C k : ℕ, ∀ N, f N ≤ C * (Nat.log 2 N + 1) ^ k

theorem isPolyLog_const (c : ℕ) : IsPolyLog (fun _ ↦ c) :=
  ⟨c, 0, fun _ ↦ by simp⟩

theorem isPolyLog_log : IsPolyLog (fun N ↦ Nat.log 2 N) :=
  ⟨1, 1, fun _ ↦ by simp⟩

theorem IsPolyLog.mono {f g : ℕ → ℕ} (hg : IsPolyLog g) (h : ∀ N, f N ≤ g N) : IsPolyLog f :=
  let ⟨C, k, hC⟩ := hg
  ⟨C, k, fun N ↦ (h N).trans (hC N)⟩

theorem IsPolyLog.add {f g : ℕ → ℕ} (hf : IsPolyLog f) (hg : IsPolyLog g) :
    IsPolyLog (fun N ↦ f N + g N) := by
  obtain ⟨C₁, k₁, h₁⟩ := hf
  obtain ⟨C₂, k₂, h₂⟩ := hg
  refine ⟨C₁ + C₂, max k₁ k₂, fun N ↦ ?_⟩
  have hb : 1 ≤ Nat.log 2 N + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hk₁ : (Nat.log 2 N + 1) ^ k₁ ≤ (Nat.log 2 N + 1) ^ max k₁ k₂ :=
    Nat.pow_le_pow_right hb (le_max_left k₁ k₂)
  have hk₂ : (Nat.log 2 N + 1) ^ k₂ ≤ (Nat.log 2 N + 1) ^ max k₁ k₂ :=
    Nat.pow_le_pow_right hb (le_max_right k₁ k₂)
  calc
    f N + g N ≤ C₁ * (Nat.log 2 N + 1) ^ k₁ + C₂ * (Nat.log 2 N + 1) ^ k₂ :=
      Nat.add_le_add (h₁ N) (h₂ N)
    _ ≤ C₁ * (Nat.log 2 N + 1) ^ max k₁ k₂ + C₂ * (Nat.log 2 N + 1) ^ max k₁ k₂ :=
      Nat.add_le_add (Nat.mul_le_mul_left C₁ hk₁) (Nat.mul_le_mul_left C₂ hk₂)
    _ = (C₁ + C₂) * (Nat.log 2 N + 1) ^ max k₁ k₂ := (Nat.add_mul C₁ C₂ _).symm

theorem IsPolyLog.mul {f g : ℕ → ℕ} (hf : IsPolyLog f) (hg : IsPolyLog g) :
    IsPolyLog (fun N ↦ f N * g N) := by
  obtain ⟨C₁, k₁, h₁⟩ := hf
  obtain ⟨C₂, k₂, h₂⟩ := hg
  refine ⟨C₁ * C₂, k₁ + k₂, fun N ↦ ?_⟩
  calc
    f N * g N ≤ (C₁ * (Nat.log 2 N + 1) ^ k₁) * (C₂ * (Nat.log 2 N + 1) ^ k₂) :=
      Nat.mul_le_mul (h₁ N) (h₂ N)
    _ = (C₁ * C₂) * (Nat.log 2 N + 1) ^ (k₁ + k₂) := by
      rw [pow_add]
      ring

theorem IsPolyLog.max {f g : ℕ → ℕ} (hf : IsPolyLog f) (hg : IsPolyLog g) :
    IsPolyLog (fun N ↦ max (f N) (g N)) :=
  (hf.add hg).mono fun _ ↦ max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

theorem IsPolyLog.comp_of_log_le {f M p : ℕ → ℕ} (hf : IsPolyLog f) (hp : IsPolyLog p)
    (hM : ∀ N, Nat.log 2 (M N) ≤ p N) : IsPolyLog (fun N ↦ f (M N)) := by
  obtain ⟨C₁, k₁, h₁⟩ := hf
  obtain ⟨C₂, k₂, h₂⟩ := hp
  refine ⟨C₁ * (C₂ + 1) ^ k₁, k₂ * k₁, fun N ↦ ?_⟩
  have hL : Nat.log 2 (M N) + 1 ≤ (C₂ + 1) * (Nat.log 2 N + 1) ^ k₂ := by
    have h1 : 1 ≤ (Nat.log 2 N + 1) ^ k₂ := Nat.one_le_pow _ _ (Nat.succ_pos _)
    calc
      Nat.log 2 (M N) + 1 ≤ p N + 1 := Nat.add_le_add_right (hM N) 1
      _ ≤ C₂ * (Nat.log 2 N + 1) ^ k₂ + (Nat.log 2 N + 1) ^ k₂ := Nat.add_le_add (h₂ N) h1
      _ = (C₂ + 1) * (Nat.log 2 N + 1) ^ k₂ := by ring
  calc
    f (M N) ≤ C₁ * (Nat.log 2 (M N) + 1) ^ k₁ := h₁ (M N)
    _ ≤ C₁ * ((C₂ + 1) * (Nat.log 2 N + 1) ^ k₂) ^ k₁ :=
      Nat.mul_le_mul_left C₁ (Nat.pow_le_pow_left hL k₁)
    _ = C₁ * (C₂ + 1) ^ k₁ * (Nat.log 2 N + 1) ^ (k₂ * k₁) := by
      rw [mul_pow, ← pow_mul, mul_assoc]

theorem IsPolyLog.of_eventually_le {f g : ℕ → ℕ} (hg : IsPolyLog g) (N₀ : ℕ)
    (h : ∀ N ≥ N₀, f N ≤ g N) : IsPolyLog f := by
  obtain ⟨C, k, hC⟩ := hg
  let B : ℕ := (Finset.range N₀).sup f
  refine ⟨C + B, k, fun N ↦ ?_⟩
  have h1 : 1 ≤ (Nat.log 2 N + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
  by_cases hN : N < N₀
  · have hB : f N ≤ B := Finset.le_sup (Finset.mem_range.mpr hN)
    calc
      f N ≤ B := hB
      _ ≤ C + B := Nat.le_add_left B C
      _ = (C + B) * 1 := (Nat.mul_one _).symm
      _ ≤ (C + B) * (Nat.log 2 N + 1) ^ k := Nat.mul_le_mul_left _ h1
  · have hNge : N₀ ≤ N := Nat.not_lt.mp hN
    calc
      f N ≤ g N := h N hNge
      _ ≤ C * (Nat.log 2 N + 1) ^ k := hC N
      _ ≤ (C + B) * (Nat.log 2 N + 1) ^ k := Nat.mul_le_mul_right _ (Nat.le_add_right C B)

theorem nat_log_two_le_real_log_div (N : ℕ) (hN : 1 ≤ N) :
    (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
  have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hN)
  have hlog : Real.log ((2 : ℝ) ^ (Nat.log 2 N)) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact (le_div_iff₀ hlog2).mpr hlog

/-- Any polylogarithmic function divided by `N ^ δ` (`δ > 0`) tends to `0` as `N → ∞`. -/
theorem IsPolyLog.div_rpow_tendsto_zero {p : ℕ → ℕ} (hp : IsPolyLog p) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ (p N : ℝ) / (N : ℝ) ^ δ) atTop (nhds 0) := by
  obtain ⟨C, k, hC⟩ := hp
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hlim : Tendsto (fun N : ℕ ↦ (C : ℝ) * ((N : ℝ) ^ δ)⁻¹) atTop (nhds 0) := by
      have h0 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-δ)) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop
      have h1 : Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ δ)⁻¹) atTop (nhds 0) :=
        h0.congr fun N ↦ Real.rpow_neg (Nat.cast_nonneg N) δ
      simpa [mul_zero] using h1.const_mul (C : ℝ)
    refine squeeze_zero_norm' (a := fun N : ℕ ↦ (C : ℝ) * ((N : ℝ) ^ δ)⁻¹) ?_ hlim
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hpos : 0 < (N : ℝ) ^ δ := Real.rpow_pos_of_pos (by exact_mod_cast hN) δ
    rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hpos.le), div_eq_mul_inv]
    have hpC : (p N : ℝ) ≤ (C : ℝ) := by
      have hCN := hC N
      simp only [pow_zero, mul_one] at hCN
      exact_mod_cast hCN
    exact mul_le_mul_of_nonneg_right hpC (inv_nonneg.mpr hpos.le)
  · have hs : 0 < δ / ((k : ℝ) + 1) := div_pos hδ (by positivity)
    have hlog_o : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (δ / ((k : ℝ) + 1))) atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop hs).tendsto_div_nhds_zero
    have hlog_nat : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ) ^ (δ / ((k : ℝ) + 1)))
        atTop (nhds 0) :=
      hlog_o.comp tendsto_natCast_atTop_atTop
    have hinv_nat : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) ^ (δ / ((k : ℝ) + 1)))
        atTop (nhds 0) := by
      have h0 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(δ / ((k : ℝ) + 1)))) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop
      exact h0.congr fun N ↦ by rw [Real.rpow_neg (Nat.cast_nonneg N), one_div]
    have hbase : Tendsto
        (fun N : ℕ ↦ (Real.log (N : ℝ) / Real.log 2 + 1) / (N : ℝ) ^ (δ / ((k : ℝ) + 1)))
        atTop (nhds 0) := by
      have h1 := (hlog_nat.div_const (Real.log 2)).add hinv_nat
      simp only [zero_div, add_zero] at h1
      refine h1.congr fun N ↦ ?_
      ring
    have hpow : Tendsto
        (fun N : ℕ ↦ (C : ℝ) *
          ((Real.log (N : ℝ) / Real.log 2 + 1) / (N : ℝ) ^ (δ / ((k : ℝ) + 1))) ^ k)
        atTop (nhds 0) := by
      have h0 : Tendsto
          (fun N : ℕ ↦
            ((Real.log (N : ℝ) / Real.log 2 + 1) / (N : ℝ) ^ (δ / ((k : ℝ) + 1))) ^ k)
          atTop (nhds (0 ^ k)) :=
        hbase.pow k
      simpa [zero_pow (Nat.ne_of_gt hk)] using h0.const_mul (C : ℝ)
    refine squeeze_zero_norm' ?_ hpow
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN1 : 1 ≤ N := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hpos : 0 < (N : ℝ) ^ δ := Real.rpow_pos_of_pos hNpos δ
    rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hpos.le)]
    have hlog : (Nat.log 2 N : ℝ) + 1 ≤ Real.log (N : ℝ) / Real.log 2 + 1 := by
      linarith [nat_log_two_le_real_log_div N hN1]
    have hp_le : (p N : ℝ) ≤ (C : ℝ) * (Real.log (N : ℝ) / Real.log 2 + 1) ^ k := by
      have h1 : (p N : ℝ) ≤ (C : ℝ) * ((Nat.log 2 N : ℝ) + 1) ^ k := by exact_mod_cast hC N
      exact h1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hlog k) (Nat.cast_nonneg C))
    have hexp : (k : ℝ) * (δ / ((k : ℝ) + 1)) ≤ δ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      nlinarith
    have hrpow_le : ((N : ℝ) ^ (δ / ((k : ℝ) + 1))) ^ k ≤ (N : ℝ) ^ δ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, mul_comm]
      exact Real.rpow_le_rpow_of_exponent_le hNge1 hexp
    have hden_pos : 0 < ((N : ℝ) ^ (δ / ((k : ℝ) + 1))) ^ k := by positivity
    rw [div_pow, ← mul_div_assoc]
    exact (div_le_div_of_nonneg_right hp_le hpos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hden_pos hrpow_le)

/-- If `η N * N^δ → 0` (`δ > 0`) and `p` is polylogarithmic, then `η N * p N → 0`. -/
theorem IsPolyLog.mul_tendsto_zero {p : ℕ → ℕ} (hp : IsPolyLog p) {η : ℕ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hη : Tendsto (fun N : ℕ ↦ η N * (N : ℝ) ^ δ) atTop (nhds 0)) :
    Tendsto (fun N : ℕ ↦ η N * (p N : ℝ)) atTop (nhds 0) := by
  have hprod : Tendsto
      (fun N : ℕ ↦ (η N * (N : ℝ) ^ δ) * ((p N : ℝ) / (N : ℝ) ^ δ)) atTop (nhds (0 * 0)) :=
    hη.mul (hp.div_rpow_tendsto_zero hδ)
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hpos : (N : ℝ) ^ δ ≠ 0 :=
    (Real.rpow_pos_of_pos (by exact_mod_cast hN : (0 : ℝ) < N) δ).ne'
  field_simp [hpos]

/-! ### Black-Box Search Problems and TFNP -/

/-- A single size-`N` instance of a black-box search problem `R_N ⊆ Σ_N^{l_N} × O_N`. -/
structure SearchProblemInstance where
  /-- Finite input alphabet `Σ_N`. -/
  Alphabet : Type
  /-- Finiteness of `Σ_N`. -/
  [alphabetFintype : Fintype Alphabet]
  /-- Nonemptiness of `Σ_N`. -/
  [alphabetNonempty : Nonempty Alphabet]
  /-- Input length `l_N`. -/
  inputLen : ℕ
  /-- Finite set of candidate solutions `O_N`. -/
  Sol : Type
  /-- Finiteness of `O_N`. -/
  [solFintype : Fintype Sol]
  /-- Correctness relation `(x, o) ∈ R_N`. -/
  rel : (Fin inputLen → Alphabet) → Sol → Prop

instance instFintypeAlphabet (R : SearchProblemInstance) : Fintype R.Alphabet :=
  R.alphabetFintype

instance instNonemptyAlphabet (R : SearchProblemInstance) : Nonempty R.Alphabet :=
  R.alphabetNonempty

instance instFintypeSol (R : SearchProblemInstance) : Fintype R.Sol :=
  R.solFintype

namespace SearchProblemInstance

/-- The input space `Σ_N^{l_N}` of a search problem instance. -/
abbrev Input (R : SearchProblemInstance) : Type :=
  Fin R.inputLen → R.Alphabet

/-- The type of partial assignments over `R`. -/
abbrev PA (R : SearchProblemInstance) : Type :=
  PartialAssignment (Fin R.inputLen) R.Alphabet

/-- A search problem instance is total if every input has at least one correct solution. -/
@[expose] def IsTotal (R : SearchProblemInstance) : Prop :=
  ∀ x : R.Input, ∃ o : R.Sol, R.rel x o

/-- A solution `bot` is always incorrect for `R`. -/
@[expose] def IsAlwaysIncorrect (R : SearchProblemInstance) (bot : R.Sol) : Prop :=
  ∀ x : R.Input, ¬ R.rel x bot

/-- A partial assignment `ρ` witnesses a solution `o` if `(x, o) ∈ R` for all `x ⊐ ρ`. -/
@[expose] def Witnesses (R : SearchProblemInstance) (ρ : R.PA) (o : R.Sol) : Prop :=
  ∀ x : R.Input, PartialAssignment.Extends x ρ → R.rel x o

/-- A partial assignment `ρ` is witnessing if it witnesses some solution. -/
@[expose] def IsWitnessing (R : SearchProblemInstance) (ρ : R.PA) : Prop :=
  ∃ o : R.Sol, R.Witnesses ρ o

theorem witnesses_of_extendsPA {R : SearchProblemInstance} {ρ₁ ρ₂ : R.PA} {o : R.Sol}
    (h : R.Witnesses ρ₂ o) (h₁₂ : PartialAssignment.ExtendsPA ρ₁ ρ₂) : R.Witnesses ρ₁ o :=
  fun x hx ↦ h x (PartialAssignment.extends_of_extendsPA hx h₁₂)

theorem isWitnessing_of_extendsPA {R : SearchProblemInstance} {ρ₁ ρ₂ : R.PA}
    (h : R.IsWitnessing ρ₂) (h₁₂ : PartialAssignment.ExtendsPA ρ₁ ρ₂) : R.IsWitnessing ρ₁ :=
  let ⟨o, ho⟩ := h
  ⟨o, witnesses_of_extendsPA ho h₁₂⟩

/-- Adjoin a dedicated always-incorrect solution `none` (`⊥`) to a search problem instance. -/
abbrev withBot (R : SearchProblemInstance) : SearchProblemInstance where
  Alphabet := R.Alphabet
  inputLen := R.inputLen
  Sol := Option R.Sol
  rel x o := ∃ o', o = some o' ∧ R.rel x o'

theorem withBot_isAlwaysIncorrect_none (R : SearchProblemInstance) :
    R.withBot.IsAlwaysIncorrect none := by
  intro x ⟨o', h, _⟩
  cases h

theorem withBot_rel_some_iff (R : SearchProblemInstance) (x : R.Input) (o : R.Sol) :
    R.withBot.rel x (some o) ↔ R.rel x o := by
  simp

theorem withBot_witnesses_some_iff (R : SearchProblemInstance) (ρ : R.PA) (o : R.Sol) :
    R.withBot.Witnesses ρ (some o) ↔ R.Witnesses ρ o := by
  constructor
  · intro h x hx
    exact (withBot_rel_some_iff R x o).mp (h x hx)
  · intro h x hx
    exact (withBot_rel_some_iff R x o).mpr (h x hx)

theorem withBot_isWitnessing_iff (R : SearchProblemInstance) (ρ : R.PA) :
    R.withBot.IsWitnessing ρ ↔ R.IsWitnessing ρ := by
  constructor
  · rintro ⟨o, ho⟩
    cases o with
    | none =>
      exfalso
      let x₀ : R.Input := fun i ↦ (ρ i).getD (Classical.arbitrary R.Alphabet)
      have hx₀ : PartialAssignment.Extends x₀ ρ :=
        PartialAssignment.extends_iff.mpr fun i a h ↦ by simp [x₀, h]
      exact R.withBot_isAlwaysIncorrect_none x₀ (ho x₀ hx₀)
    | some o' => exact ⟨o', (withBot_witnesses_some_iff R ρ o').mp ho⟩
  · rintro ⟨o', ho'⟩
    exact ⟨some o', (withBot_witnesses_some_iff R ρ o').mpr ho'⟩

/-- Restriction `R ↾ ρ` of a search problem instance by a partial assignment `ρ`
by fixing assigned coordinates. -/
noncomputable abbrev restrict (R : SearchProblemInstance) (ρ : R.PA) :
    SearchProblemInstance where
  Alphabet := R.Alphabet
  inputLen := R.inputLen - ρ.size
  Sol := R.Sol
  rel x' o := R.rel (PartialAssignment.subst ρ x') o

theorem restrict_isTotal {R : SearchProblemInstance} (hR : R.IsTotal) (ρ : R.PA) :
    (R.restrict ρ).IsTotal :=
  fun x' ↦ hR (PartialAssignment.subst ρ x')

/-- Restriction `X ↾ ρ` of an input subset `X ⊆ Σ_N^{l_N}` by a partial assignment `ρ`. -/
@[expose] def restrictDomain {R : SearchProblemInstance} (X : Set R.Input) (ρ : R.PA) :
    Set (R.restrict ρ).Input :=
  { x' | PartialAssignment.subst ρ x' ∈ X }

end SearchProblemInstance

/-- A black-box search problem is a family `R = {R_N}_{N ∈ ℕ}` of search problem instances. -/
structure SearchProblem where
  /-- The `N`-th search problem instance `R_N`. -/
  inst : ℕ → SearchProblemInstance

namespace SearchProblem

/-- A search problem `R` belongs to black-box `TFNP` if every `R_N` is total and solution
correctness is decidable by decision trees of depth `poly(log N)`. -/
@[expose] def InTFNP (R : SearchProblem) : Prop :=
  (∀ N, (R.inst N).IsTotal) ∧
  ∃ d : ℕ → ℕ, IsPolyLog d ∧
    ∀ N, ∃ T : (R.inst N).Sol →
        QueryTree (Fin (R.inst N).inputLen) (R.inst N).Alphabet Bool,
      ∀ o, (T o).depth ≤ d N ∧ ∀ x, (R.inst N).rel x o ↔ (T o).eval x = true

/-- Adjoin a dedicated always-incorrect solution `none` (`⊥`) at every size `N`. -/
abbrev withBot (R : SearchProblem) : SearchProblem where
  inst N := (R.inst N).withBot

/-- Restrict a search problem at every size `N` by a sequence of partial assignments `κ`. -/
noncomputable abbrev restrict (R : SearchProblem)
    (κ : ∀ N, (R.inst N).PA) : SearchProblem where
  inst N := (R.inst N).restrict (κ N)

end SearchProblem

/-! ### Pseudo-Reductions and Deterministic Reductions -/

/-- A pseudo-reduction `(f, g)` from search problem instance `R` to `S`. -/
structure PseudoReduction (R S : SearchProblemInstance) where
  /-- Query trees computing each coordinate of the `S`-input from an `R`-input. -/
  f : Fin S.inputLen → QueryTree (Fin R.inputLen) R.Alphabet S.Alphabet
  /-- Query trees mapping each `S`-solution `o` to an `R`-solution given the `R`-input. -/
  g : S.Sol → QueryTree (Fin R.inputLen) R.Alphabet R.Sol

namespace PseudoReduction

variable {R S T : SearchProblemInstance}

/-- Evaluate the input-mapping component `f(x)` of a pseudo-reduction. -/
@[expose] def evalF (pr : PseudoReduction R S) (x : R.Input) : S.Input :=
  fun i ↦ (pr.f i).eval x

theorem evalF_apply (pr : PseudoReduction R S) (x : R.Input) (i : Fin S.inputLen) :
    pr.evalF x i = (pr.f i).eval x :=
  rfl

/-- Evaluate the solution-mapping component `g_o(x)` of a pseudo-reduction. -/
@[expose] def evalG (pr : PseudoReduction R S) (o : S.Sol) (x : R.Input) : R.Sol :=
  (pr.g o).eval x

theorem evalG_apply (pr : PseudoReduction R S) (o : S.Sol) (x : R.Input) :
    pr.evalG o x = (pr.g o).eval x :=
  rfl

/-- A pseudo-reduction maps input subset `X` into `Y` if `x ∈ X → f(x) ∈ Y`. -/
@[expose] def MapsDomain (pr : PseudoReduction R S) (X : Set R.Input) (Y : Set S.Input) : Prop :=
  ∀ x ∈ X, pr.evalF x ∈ Y

/-- A pseudo-reduction succeeds on input `x` if every valid `S`-solution for `f(x)` is mapped
to a valid `R`-solution for `x`. -/
@[expose] def SucceedsOn (pr : PseudoReduction R S) (x : R.Input) : Prop :=
  ∀ o : S.Sol, S.rel (pr.evalF x) o → R.rel x (pr.evalG o x)

/-- An input `x` is bad for `pr` if `pr` does not succeed on `x`. -/
@[expose] def IsBadInput (pr : PseudoReduction R S) (x : R.Input) : Prop :=
  ¬ pr.SucceedsOn x

theorem isBadInput_iff (pr : PseudoReduction R S) (x : R.Input) :
    pr.IsBadInput x ↔ ¬ pr.SucceedsOn x :=
  Iff.rfl

/-- The depth of a pseudo-reduction: the maximum depth of all trees in `f` and `g`. -/
def depth (pr : PseudoReduction R S) : ℕ :=
  max (Finset.univ.sup fun i ↦ (pr.f i).depth) (Finset.univ.sup fun o ↦ (pr.g o).depth)

/-- The complexity of a pseudo-reduction targeting instance index `M`: `max(depth, log₂ M)`. -/
def complexity (M : ℕ) (pr : PseudoReduction R S) : ℕ :=
  max pr.depth (Nat.log 2 M)

theorem depth_f_le (pr : PseudoReduction R S) (i : Fin S.inputLen) :
    (pr.f i).depth ≤ pr.depth :=
  (Finset.le_sup (f := fun j ↦ (pr.f j).depth) (Finset.mem_univ i)).trans (le_max_left _ _)

theorem depth_g_le (pr : PseudoReduction R S) (o : S.Sol) :
    (pr.g o).depth ≤ pr.depth :=
  (Finset.le_sup (f := fun o' ↦ (pr.g o').depth) (Finset.mem_univ o)).trans (le_max_right _ _)

theorem depth_le_iff {pr : PseudoReduction R S} {d : ℕ} :
    pr.depth ≤ d ↔ (∀ i, (pr.f i).depth ≤ d) ∧ (∀ o, (pr.g o).depth ≤ d) := by
  simp only [depth, max_le_iff, Finset.sup_le_iff, Finset.mem_univ, true_implies]

theorem depth_le_complexity (M : ℕ) (pr : PseudoReduction R S) :
    pr.depth ≤ pr.complexity M :=
  le_max_left _ _

theorem log_le_complexity (M : ℕ) (pr : PseudoReduction R S) :
    Nat.log 2 M ≤ pr.complexity M :=
  le_max_right _ _

theorem complexity_le_iff {pr : PseudoReduction R S} {M c : ℕ} :
    pr.complexity M ≤ c ↔ pr.depth ≤ c ∧ Nat.log 2 M ≤ c := by
  simp only [complexity, max_le_iff]

/-- Identity pseudo-reduction on a search problem instance. -/
def id (R : SearchProblemInstance) : PseudoReduction R R where
  f i := QueryTree.queryCoord i _root_.id
  g o := QueryTree.leaf o

theorem id_evalF (R : SearchProblemInstance) (x : R.Input) :
    (id R).evalF x = x := by
  funext i
  simp [id, evalF]

theorem id_succeedsOn (R : SearchProblemInstance) (x : R.Input) :
    (id R).SucceedsOn x := by
  intro o ho
  rw [id_evalF] at ho
  simpa [id, evalG] using ho

theorem id_depth_le (R : SearchProblemInstance) : (id R).depth ≤ 1 := by
  rw [depth_le_iff]
  exact ⟨fun i ↦ QueryTree.depth_queryCoord_le i _root_.id,
    fun _ ↦ by simp [id]⟩

/-- Composition of two pseudo-reductions `R → S → T`. -/
def comp (pr₂ : PseudoReduction S T) (pr₁ : PseudoReduction R S) : PseudoReduction R T where
  f i := (pr₂.f i).substitute pr₁.f
  g o := ((pr₂.g o).substitute pr₁.f).bind pr₁.g

theorem comp_evalF (pr₂ : PseudoReduction S T) (pr₁ : PseudoReduction R S) (x : R.Input) :
    (pr₂.comp pr₁).evalF x = pr₂.evalF (pr₁.evalF x) := by
  funext i
  exact QueryTree.eval_substitute pr₁.f (pr₂.f i) x

theorem comp_evalG (pr₂ : PseudoReduction S T) (pr₁ : PseudoReduction R S)
    (o : T.Sol) (x : R.Input) :
    (pr₂.comp pr₁).evalG o x = pr₁.evalG (pr₂.evalG o (pr₁.evalF x)) x := by
  simp only [comp, evalG, QueryTree.eval_bind, QueryTree.eval_substitute]
  rfl

theorem comp_mapsDomain {X : Set R.Input} {Y : Set S.Input} {Z : Set T.Input}
    {pr₂ : PseudoReduction S T} {pr₁ : PseudoReduction R S}
    (h₁ : pr₁.MapsDomain X Y) (h₂ : pr₂.MapsDomain Y Z) :
    (pr₂.comp pr₁).MapsDomain X Z := by
  intro x hx
  rw [comp_evalF]
  exact h₂ _ (h₁ x hx)

theorem comp_succeedsOn {pr₂ : PseudoReduction S T} {pr₁ : PseudoReduction R S} {x : R.Input}
    (h₁ : pr₁.SucceedsOn x) (h₂ : pr₂.SucceedsOn (pr₁.evalF x)) :
    (pr₂.comp pr₁).SucceedsOn x := by
  intro o ho
  rw [comp_evalF] at ho
  rw [comp_evalG]
  exact h₁ _ (h₂ o ho)

theorem comp_depth_le (pr₂ : PseudoReduction S T) (pr₁ : PseudoReduction R S) :
    (pr₂.comp pr₁).depth ≤ pr₂.depth * pr₁.depth + pr₁.depth := by
  rw [depth_le_iff]
  constructor
  · intro i
    calc
      ((pr₂.f i).substitute pr₁.f).depth
          ≤ (pr₂.f i).depth * pr₁.depth :=
            QueryTree.depth_substitute_le pr₁.f (pr₂.f i) pr₁.depth_f_le
      _ ≤ pr₂.depth * pr₁.depth := Nat.mul_le_mul_right _ (pr₂.depth_f_le i)
      _ ≤ pr₂.depth * pr₁.depth + pr₁.depth := Nat.le_add_right _ _
  · intro o
    calc
      (((pr₂.g o).substitute pr₁.f).bind pr₁.g).depth
          ≤ ((pr₂.g o).substitute pr₁.f).depth + pr₁.depth :=
            QueryTree.depth_bind_le _ pr₁.g pr₁.depth_g_le
      _ ≤ (pr₂.g o).depth * pr₁.depth + pr₁.depth :=
            Nat.add_le_add_right
              (QueryTree.depth_substitute_le pr₁.f (pr₂.g o) pr₁.depth_f_le) _
      _ ≤ pr₂.depth * pr₁.depth + pr₁.depth :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ (pr₂.depth_g_le o)) _

/-- A brute-force always-successful pseudo-reduction from a total instance `R` to any instance `S`
with a witness `y₀ ∈ Y`, of depth at most `R.inputLen`. -/
noncomputable def bruteForce (hR : R.IsTotal) (y₀ : S.Input) : PseudoReduction R S where
  f i := QueryTree.leaf (y₀ i)
  g _ := QueryTree.ofFunction fun x ↦ (hR x).choose

theorem bruteForce_mapsDomain (hR : R.IsTotal) {X : Set R.Input} {Y : Set S.Input}
    {y₀ : S.Input} (hy₀ : y₀ ∈ Y) :
    (bruteForce hR y₀).MapsDomain X Y := by
  intro x _
  have h : (bruteForce hR y₀).evalF x = y₀ := by
    funext i
    simp [bruteForce, evalF]
  rw [h]
  exact hy₀

theorem bruteForce_succeedsOn (hR : R.IsTotal) (y₀ : S.Input) (x : R.Input) :
    (bruteForce hR y₀).SucceedsOn x := by
  intro o _
  simp only [bruteForce, evalG, QueryTree.eval_ofFunction]
  exact (hR x).choose_spec

theorem bruteForce_depth_le (hR : R.IsTotal) (y₀ : S.Input) :
    (bruteForce hR y₀).depth ≤ R.inputLen := by
  rw [depth_le_iff]
  exact ⟨fun _ ↦ by simp [bruteForce], fun _ ↦ QueryTree.depth_ofFunction_le _⟩

/-- Lift a pseudo-reduction from `R` to `S` to `R.withBot` via `Option.some`. -/
def liftWithBot (pr : PseudoReduction R S) : PseudoReduction R.withBot S where
  f := pr.f
  g o := (pr.g o).map some

theorem liftWithBot_depth (pr : PseudoReduction R S) :
    pr.liftWithBot.depth = pr.depth := by
  simp only [liftWithBot, depth]
  congr 1
  exact Finset.sup_congr rfl fun o _ ↦ QueryTree.depth_map some (pr.g o)

theorem liftWithBot_succeedsOn_iff (pr : PseudoReduction R S) (x : R.Input) :
    pr.liftWithBot.SucceedsOn x ↔ pr.SucceedsOn x := by
  constructor
  · intro h o ho
    have h' := h o ho
    simp only [liftWithBot, evalG, QueryTree.eval_map] at h'
    obtain ⟨o', heq, hro'⟩ := h'
    rw [evalG, Option.some.inj heq]
    exact hro'
  · intro h o ho
    simp only [liftWithBot, evalG, QueryTree.eval_map]
    exact ⟨(pr.g o).eval x, rfl, h o ho⟩

/-- Drop `Option` from a pseudo-reduction from `R.withBot` to `S` using a fallback solution `o₀`.
Preserves success on every input where the original pseudo-reduction succeeded. -/
def dropWithBot (pr : PseudoReduction R.withBot S) (o₀ : R.Sol) : PseudoReduction R S where
  f := pr.f
  g o := (pr.g o).map fun s ↦ s.getD o₀

theorem dropWithBot_depth (pr : PseudoReduction R.withBot S) (o₀ : R.Sol) :
    (pr.dropWithBot o₀).depth = pr.depth := by
  simp only [dropWithBot, depth]
  congr 1
  exact Finset.sup_congr rfl fun o _ ↦ QueryTree.depth_map (fun s ↦ s.getD o₀) (pr.g o)

theorem dropWithBot_evalF (pr : PseudoReduction R.withBot S) (o₀ : R.Sol) (x : R.Input) :
    (pr.dropWithBot o₀).evalF x = pr.evalF x := by
  rfl

theorem dropWithBot_succeedsOn {pr : PseudoReduction R.withBot S} {o₀ : R.Sol} {x : R.Input}
    (h : pr.SucceedsOn x) : (pr.dropWithBot o₀).SucceedsOn x := by
  intro o ho
  obtain ⟨o', heq, hro'⟩ := h o ho
  simp only [dropWithBot, evalG]
  rw [QueryTree.eval_map]
  change R.rel x ((pr.evalG o x).getD o₀)
  rw [heq]
  exact hro'

/-- Restrict a pseudo-reduction `(f, g)` by a partial assignment `ρ`. -/
noncomputable def restrict (pr : PseudoReduction R S) (ρ : R.PA) :
    PseudoReduction (R.restrict ρ) S where
  f i := (pr.f i).restrict ρ
  g o := (pr.g o).restrict ρ

theorem restrict_evalF (pr : PseudoReduction R S) (ρ : R.PA) (x' : (R.restrict ρ).Input) :
    (pr.restrict ρ).evalF x' = pr.evalF (PartialAssignment.subst ρ x') := by
  funext i
  exact QueryTree.eval_restrict ρ (pr.f i) x'

theorem restrict_evalG (pr : PseudoReduction R S) (ρ : R.PA) (o : S.Sol)
    (x' : (R.restrict ρ).Input) :
    (pr.restrict ρ).evalG o x' = pr.evalG o (PartialAssignment.subst ρ x') :=
  QueryTree.eval_restrict ρ (pr.g o) x'

theorem restrict_depth_le (pr : PseudoReduction R S) (ρ : R.PA) :
    (pr.restrict ρ).depth ≤ pr.depth := by
  rw [depth_le_iff]
  exact ⟨fun i ↦ (QueryTree.depth_restrict_le ρ (pr.f i)).trans (pr.depth_f_le i),
    fun o ↦ (QueryTree.depth_restrict_le ρ (pr.g o)).trans (pr.depth_g_le o)⟩

theorem restrict_mapsDomain {X : Set R.Input} {Y : Set S.Input} {pr : PseudoReduction R S}
    (h : pr.MapsDomain X Y) (ρ : R.PA) :
    (pr.restrict ρ).MapsDomain (SearchProblemInstance.restrictDomain X ρ) Y := by
  intro x' hx'
  rw [restrict_evalF]
  exact h _ hx'

/-- Restriction property: if `x' ∈ X ↾ ρ` is bad for
`(f, g) ↾ ρ`, then substituting `x'` into `ρ` gives a bad input `x ∈ X` for `(f, g)`. -/
theorem isBadInput_of_restrict {pr : PseudoReduction R S} {ρ : R.PA}
    {x' : (R.restrict ρ).Input} (hx' : (pr.restrict ρ).IsBadInput x') :
    pr.IsBadInput (PartialAssignment.subst ρ x') := by
  intro hgood
  apply hx'
  intro o ho
  rw [restrict_evalF] at ho
  rw [restrict_evalG]
  exact hgood o ho

/-! ### Honesty and Perceptiveness -/

/-- A pseudo-reduction `(f, g)` is honest with respect to an always-incorrect solution `bot`
if for all `o` and `x`, either `g_o(x) = bot` or the execution path of `g_o` on `x` witnesses
`g_o(x)`. -/
def IsHonest (pr : PseudoReduction R S) (bot : R.Sol) : Prop :=
  R.IsAlwaysIncorrect bot ∧
  ∀ (o : S.Sol) (x : R.Input),
    pr.evalG o x = bot ∨ R.Witnesses ((pr.g o).path x) (pr.evalG o x)

/-- A pseudo-reduction `(f, g)` is perceptive with respect to an `S`-verifier family `T_S` if:
1. whenever the execution path of `g_o` on `x` is witnessing, `g_o(x)` is a witnessed solution;
2. every execution path of `g_o` extends the corresponding execution path of `T_{S,o}` with `f`
   substituted. -/
def IsPerceptive (pr : PseudoReduction R S)
    (T_S : S.Sol → QueryTree (Fin S.inputLen) S.Alphabet Bool) : Prop :=
  (∀ (o : S.Sol) (x : R.Input),
    R.IsWitnessing ((pr.g o).path x) → R.Witnesses ((pr.g o).path x) (pr.evalG o x)) ∧
  (∀ (o : S.Sol) (x : R.Input),
    PartialAssignment.ExtendsPA ((pr.g o).path x) (((T_S o).substitute pr.f).path x))

/-- Transform any pseudo-reduction from `R` to `S` into an honest pseudo-reduction from
`R.withBot` to `S` by verifying each leaf solution with `T_R`. -/
def toHonest (pr : PseudoReduction R S)
    (T_R : R.Sol → QueryTree (Fin R.inputLen) R.Alphabet Bool) :
    PseudoReduction R.withBot S where
  f := pr.f
  g o := (pr.g o).bind fun sol ↦ (T_R sol).map fun b ↦ if b then some sol else none

theorem toHonest_evalF (pr : PseudoReduction R S)
    (T_R : R.Sol → QueryTree (Fin R.inputLen) R.Alphabet Bool) (x : R.Input) :
    (pr.toHonest T_R).evalF x = pr.evalF x := by
  rfl

theorem toHonest_depth_le (pr : PseudoReduction R S)
    (T_R : R.Sol → QueryTree (Fin R.inputLen) R.Alphabet Bool) {d_R : ℕ}
    (hT : ∀ sol, (T_R sol).depth ≤ d_R) :
    (pr.toHonest T_R).depth ≤ pr.depth + d_R := by
  rw [depth_le_iff]
  refine ⟨fun i ↦ (pr.depth_f_le i).trans (Nat.le_add_right _ _), fun o ↦ ?_⟩
  refine (QueryTree.depth_bind_le (pr.g o) _ fun sol ↦ ?_).trans
    (Nat.add_le_add_right (pr.depth_g_le o) d_R)
  simpa using hT sol

theorem toHonest_isHonest (pr : PseudoReduction R S)
    {T_R : R.Sol → QueryTree (Fin R.inputLen) R.Alphabet Bool}
    (hT : ∀ sol x, R.rel x sol ↔ (T_R sol).eval x = true) :
    (pr.toHonest T_R).IsHonest none := by
  refine ⟨R.withBot_isAlwaysIncorrect_none, fun o x ↦ ?_⟩
  have heval : (pr.toHonest T_R).evalG o x =
      if (T_R ((pr.g o).eval x)).eval x = true then some ((pr.g o).eval x) else none := by
    simp only [toHonest, evalG]
    rw [QueryTree.eval_bind, QueryTree.eval_map]
  set sol := (pr.g o).eval x
  cases hb : (T_R sol).eval x with
  | false =>
    left
    rw [heval]
    simp [sol, hb]
  | true =>
    right
    rw [heval]
    simp only [sol, hb, ↓reduceIte]
    intro x' hx'
    rw [SearchProblemInstance.withBot_rel_some_iff, hT sol x']
    have hsub : PartialAssignment.ExtendsPA
        (((pr.g o).bind fun s ↦ (T_R s).map fun b ↦ if b then some s else none).path x)
        ((T_R sol).path x) := by
      simpa [sol] using QueryTree.extendsPA_path_bind_right (pr.g o)
        (fun s ↦ (T_R s).map fun b ↦ if b then some s else none) x
    have hx'T : PartialAssignment.Extends x' ((T_R sol).path x) :=
      PartialAssignment.extends_of_extendsPA hx' hsub
    rw [QueryTree.eval_eq_of_extends_path (T_R sol) hx'T, hb]

theorem toHonest_succeedsOn {pr : PseudoReduction R S}
    {T_R : R.Sol → QueryTree (Fin R.inputLen) R.Alphabet Bool}
    (hT : ∀ sol x, R.rel x sol ↔ (T_R sol).eval x = true)
    {x : R.Input} (hx : pr.SucceedsOn x) :
    (pr.toHonest T_R).SucceedsOn x := by
  intro o ho
  have hrel : R.rel x (pr.evalG o x) := hx o ho
  have heval : (pr.toHonest T_R).evalG o x =
      if (T_R ((pr.g o).eval x)).eval x = true then some ((pr.g o).eval x) else none := by
    simp only [toHonest, evalG]
    rw [QueryTree.eval_bind, QueryTree.eval_map]
  have hb : (T_R ((pr.g o).eval x)).eval x = true := (hT _ x).mp hrel
  rw [heval, hb]
  exact ⟨(pr.g o).eval x, rfl, hrel⟩

/-- Transform a pseudo-reduction into a perceptive one (preserving honesty and success) by first
appending `T_{S,o}` with `f` substituted and then relabeling every witnessing path with a witnessed
solution. -/
noncomputable def toPerceptive (pr : PseudoReduction R S)
    (T_S : S.Sol → QueryTree (Fin S.inputLen) S.Alphabet Bool) :
    PseudoReduction R S where
  f := pr.f
  g o :=
    let g₁ := (pr.g o).bind fun sol ↦ ((T_S o).substitute pr.f).map fun _ ↦ sol
    g₁.relabelByPath (fun ρ sol ↦ by
      classical
      exact if h : R.IsWitnessing ρ then h.choose else sol) PartialAssignment.empty

theorem toPerceptive_evalF (pr : PseudoReduction R S)
    (T_S : S.Sol → QueryTree (Fin S.inputLen) S.Alphabet Bool) (x : R.Input) :
    (pr.toPerceptive T_S).evalF x = pr.evalF x := by
  rfl

theorem toPerceptive_depth_le (pr : PseudoReduction R S)
    (T_S : S.Sol → QueryTree (Fin S.inputLen) S.Alphabet Bool) {d_S : ℕ}
    (hT : ∀ o, (T_S o).depth ≤ d_S) :
    (pr.toPerceptive T_S).depth ≤ pr.depth + d_S * pr.depth := by
  rw [depth_le_iff]
  refine ⟨fun i ↦ (pr.depth_f_le i).trans (Nat.le_add_right _ _), fun o ↦ ?_⟩
  refine (QueryTree.depth_relabelByPath_le _ _ _).trans ?_
  refine (QueryTree.depth_bind_le (pr.g o) _ fun _ ↦ ?_).trans
    (Nat.add_le_add_right (pr.depth_g_le o) _)
  rw [QueryTree.depth_map]
  exact (QueryTree.depth_substitute_le pr.f (T_S o) pr.depth_f_le).trans
    (Nat.mul_le_mul_right _ (hT o))

theorem toPerceptive_isPerceptive (pr : PseudoReduction R S)
    (T_S : S.Sol → QueryTree (Fin S.inputLen) S.Alphabet Bool) :
    (pr.toPerceptive T_S).IsPerceptive T_S := by
  classical
  constructor
  · intro o x hw
    simp only [toPerceptive, evalG, QueryTree.eval_relabelByPath,
      QueryTree.path_relabelByPath] at hw ⊢
    simp only [hw, ↓reduceDIte]
    exact hw.choose_spec
  · intro o x
    simp only [toPerceptive, QueryTree.path_relabelByPath]
    simpa using QueryTree.extendsPA_path_bind_right (pr.g o)
      (fun _ ↦ ((T_S o).substitute pr.f).map fun _ ↦ _) x

theorem toPerceptive_isHonest {pr : PseudoReduction R S} {bot : R.Sol}
    (T_S : S.Sol → QueryTree (Fin S.inputLen) S.Alphabet Bool) (hH : pr.IsHonest bot) :
    (pr.toPerceptive T_S).IsHonest bot := by
  classical
  refine ⟨hH.1, fun o x ↦ ?_⟩
  simp only [toPerceptive, evalG, QueryTree.eval_relabelByPath, QueryTree.path_relabelByPath]
  set g₁ := (pr.g o).bind fun sol ↦ ((T_S o).substitute pr.f).map fun _ ↦ sol
  by_cases hw : R.IsWitnessing (g₁.path x)
  · right
    simp only [hw, ↓reduceDIte]
    exact hw.choose_spec
  · left
    simp only [hw, ↓reduceDIte]
    have heval : g₁.eval x = pr.evalG o x := by
      simp [g₁, evalG]
    rw [heval]
    rcases hH.2 o x with hbot | hw0
    · exact hbot
    · exfalso
      apply hw
      exact ⟨pr.evalG o x, SearchProblemInstance.witnesses_of_extendsPA hw0
        (QueryTree.extendsPA_path_bind_left (pr.g o) _ x)⟩

theorem toPerceptive_succeedsOn {pr : PseudoReduction R S}
    (T_S : S.Sol → QueryTree (Fin S.inputLen) S.Alphabet Bool)
    {x : R.Input} (hx : pr.SucceedsOn x) :
    (pr.toPerceptive T_S).SucceedsOn x := by
  classical
  intro o ho
  simp only [toPerceptive, evalG, QueryTree.eval_relabelByPath]
  set g₁ := (pr.g o).bind fun sol ↦ ((T_S o).substitute pr.f).map fun _ ↦ sol
  by_cases hw : R.IsWitnessing (g₁.path x)
  · simp only [hw, ↓reduceDIte]
    exact hw.choose_spec x (QueryTree.extends_path g₁ x)
  · simp only [hw, ↓reduceDIte]
    have heval : g₁.eval x = pr.evalG o x := by simp [g₁, evalG]
    rw [heval]
    exact hx o ho

/-- Bad-input witness structure: for an honest and perceptive
pseudo-reduction of depth `d`, every bad input `x` extends a non-witnessing partial assignment `ρ`
of size at most `d` all of whose extensions are bad. -/
theorem exists_bad_pa_of_isBadInput {pr : PseudoReduction R S} {bot : R.Sol}
    {T_S : S.Sol → QueryTree (Fin S.inputLen) S.Alphabet Bool}
    (hT_S : ∀ o y, S.rel y o ↔ (T_S o).eval y = true)
    (hH : pr.IsHonest bot) (hP : pr.IsPerceptive T_S)
    {x : R.Input} (hx : pr.IsBadInput x) :
    ∃ ρ : R.PA,
      ¬ R.IsWitnessing ρ ∧
      ρ.size ≤ pr.depth ∧
      PartialAssignment.Extends x ρ ∧
      ∀ x' : R.Input, PartialAssignment.Extends x' ρ → pr.IsBadInput x' := by
  have hbad : ∃ o : S.Sol, S.rel (pr.evalF x) o ∧ ¬ R.rel x (pr.evalG o x) := by
    by_contra h
    push Not at h
    exact hx h
  obtain ⟨o, hSo, hRno⟩ := hbad
  let ρ : R.PA := (pr.g o).path x
  refine ⟨ρ, ?_, ?_, QueryTree.extends_path (pr.g o) x, ?_⟩
  · intro hw
    have hwo := hP.1 o x hw
    exact hRno (hwo x (QueryTree.extends_path (pr.g o) x))
  · exact (QueryTree.size_path_le_depth (pr.g o) x).trans (pr.depth_g_le o)
  · intro x' hx' hgood
    have hbot : pr.evalG o x = bot := by
      rcases hH.2 o x with hb | hw
      · exact hb
      · exact False.elim (hRno (hw x (QueryTree.extends_path (pr.g o) x)))
    have hg_eq : pr.evalG o x' = bot := by
      rw [evalG, QueryTree.eval_eq_of_extends_path (pr.g o) hx']
      exact hbot
    have hT_ext : PartialAssignment.Extends x' (((T_S o).substitute pr.f).path x) :=
      PartialAssignment.extends_of_extendsPA hx' (hP.2 o x)
    have hSo' : S.rel (pr.evalF x') o := by
      rw [hT_S o (pr.evalF x')]
      have h1 : (T_S o).eval (pr.evalF x') = ((T_S o).substitute pr.f).eval x' :=
        (QueryTree.eval_substitute pr.f (T_S o) x').symm
      have h2 : ((T_S o).substitute pr.f).eval x' = ((T_S o).substitute pr.f).eval x :=
        QueryTree.eval_eq_of_extends_path ((T_S o).substitute pr.f) hT_ext
      have h3 : ((T_S o).substitute pr.f).eval x = (T_S o).eval (pr.evalF x) :=
        QueryTree.eval_substitute pr.f (T_S o) x
      rw [h1, h2, h3]
      exact (hT_S o (pr.evalF x)).mp hSo
    have hRx' := hgood o hSo'
    rw [hg_eq] at hRx'
    exact hH.1 x' hRx'

/-- Bad-input finset characterization: for an honest and
perceptive pseudo-reduction of depth `d`, there is a finite set `B` of non-witnessing partial
assignments of size at most `d` such that an input `x` is bad iff `x` extends some `ρ ∈ B`. -/
theorem exists_bad_pa_finset {pr : PseudoReduction R S} {bot : R.Sol}
    {T_S : S.Sol → QueryTree (Fin S.inputLen) S.Alphabet Bool}
    (hT_S : ∀ o y, S.rel y o ↔ (T_S o).eval y = true)
    (hH : pr.IsHonest bot) (hP : pr.IsPerceptive T_S) :
    ∃ B : Finset R.PA,
      (∀ ρ ∈ B, ¬ R.IsWitnessing ρ ∧ ρ.size ≤ pr.depth) ∧
      ∀ x : R.Input, pr.IsBadInput x ↔ ∃ ρ ∈ B, PartialAssignment.Extends x ρ := by
  classical
  let B : Finset R.PA := Finset.univ.filter fun ρ ↦
    ¬ R.IsWitnessing ρ ∧ ρ.size ≤ pr.depth ∧
      ∀ x' : R.Input, PartialAssignment.Extends x' ρ → pr.IsBadInput x'
  refine ⟨B, fun ρ hρ ↦ ?_, fun x ↦ ?_⟩
  · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    exact ⟨hρ.1, hρ.2.1⟩
  · constructor
    · intro hx
      obtain ⟨ρ, hnw, hsz, hext, hall⟩ := exists_bad_pa_of_isBadInput hT_S hH hP hx
      refine ⟨ρ, ?_, hext⟩
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hnw, hsz, hall⟩
    · rintro ⟨ρ, hρ, hext⟩
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
      exact hρ.2.2 x hext

end PseudoReduction

/-! ### Deterministic and Randomized Reducibility -/

/-- Deterministic black-box reducibility from `(R, X)` to `(S, Y)`
line 191). -/
@[expose] def ReducibleOn (R : SearchProblem) (X : ∀ N, Set (R.inst N).Input)
    (S : SearchProblem) (Y : ∀ M, Set (S.inst M).Input) : Prop :=
  ∃ (M : ℕ → ℕ) (p : ℕ → ℕ), IsPolyLog p ∧
    ∀ N, ∃ pr : PseudoReduction (R.inst N) (S.inst (M N)),
      pr.MapsDomain (X N) (Y (M N)) ∧
      (∀ x ∈ X N, pr.SucceedsOn x) ∧
      pr.complexity (M N) ≤ p N

/-- Unrestricted deterministic black-box reducibility from `R` to `S`. -/
abbrev Reducible (R S : SearchProblem) : Prop :=
  ReducibleOn R (fun _ ↦ Set.univ) S (fun _ ↦ Set.univ)

/-- Deterministic black-box reducibility from restricted `(R, X)` to unrestricted `S`. -/
abbrev ReducibleFrom (R : SearchProblem) (X : ∀ N, Set (R.inst N).Input)
    (S : SearchProblem) : Prop :=
  ReducibleOn R X S (fun _ ↦ Set.univ)

theorem reducibleOn_refl (R : SearchProblem) (X : ∀ N, Set (R.inst N).Input) :
    ReducibleOn R X R X := by
  refine ⟨_root_.id, fun N ↦ max 1 (Nat.log 2 N), (isPolyLog_const 1).max isPolyLog_log, fun N ↦ ?_⟩
  refine ⟨PseudoReduction.id (R.inst N), fun x hx ↦ by simpa [PseudoReduction.id_evalF] using hx,
    fun x _ ↦ PseudoReduction.id_succeedsOn (R.inst N) x, ?_⟩
  exact max_le_max (PseudoReduction.id_depth_le (R.inst N)) le_rfl

theorem reducibleOn_trans {R S T : SearchProblem}
    {X : ∀ N, Set (R.inst N).Input} {Y : ∀ M, Set (S.inst M).Input}
    {Z : ∀ K, Set (T.inst K).Input}
    (hRS : ReducibleOn R X S Y) (hST : ReducibleOn S Y T Z) :
    ReducibleOn R X T Z := by
  obtain ⟨M₁, p₁, hp₁, h₁⟩ := hRS
  obtain ⟨M₂, p₂, hp₂, h₂⟩ := hST
  have hlog₁ : ∀ N, Nat.log 2 (M₁ N) ≤ p₁ N := fun N ↦
    let ⟨pr, _, _, hc⟩ := h₁ N
    (pr.log_le_complexity (M₁ N)).trans hc
  have hp₂_comp : IsPolyLog (fun N ↦ p₂ (M₁ N)) := hp₂.comp_of_log_le hp₁ hlog₁
  refine ⟨fun N ↦ M₂ (M₁ N), fun N ↦ max (p₂ (M₁ N) * p₁ N + p₁ N) (p₂ (M₁ N)),
    ((hp₂_comp.mul hp₁).add hp₁).max hp₂_comp, fun N ↦ ?_⟩
  obtain ⟨pr₁, hmap₁, hsuc₁, hc₁⟩ := h₁ N
  obtain ⟨pr₂, hmap₂, hsuc₂, hc₂⟩ := h₂ (M₁ N)
  refine ⟨pr₂.comp pr₁, pr₂.comp_mapsDomain hmap₁ hmap₂,
    fun x hx ↦ pr₂.comp_succeedsOn (hsuc₁ x hx) (hsuc₂ _ (hmap₁ x hx)), ?_⟩
  refine max_le ?_ ?_
  · refine (pr₂.comp_depth_le pr₁).trans ?_
    have hd₁ : pr₁.depth ≤ p₁ N := (pr₁.depth_le_complexity (M₁ N)).trans hc₁
    have hd₂ : pr₂.depth ≤ p₂ (M₁ N) := (pr₂.depth_le_complexity (M₂ (M₁ N))).trans hc₂
    exact (Nat.add_le_add (Nat.mul_le_mul hd₂ hd₁) hd₁).trans (le_max_left _ _)
  · exact ((pr₂.log_le_complexity (M₂ (M₁ N))).trans hc₂).trans (le_max_right _ _)

theorem reducibleOn_of_subset {R S : SearchProblem}
    {X X' : ∀ N, Set (R.inst N).Input} {Y : ∀ M, Set (S.inst M).Input}
    (hXX' : ∀ N, X N ⊆ X' N) (h : ReducibleOn R X' S Y) :
    ReducibleOn R X S Y := by
  obtain ⟨M, p, hp, hred⟩ := h
  refine ⟨M, p, hp, fun N ↦ ?_⟩
  obtain ⟨pr, hmap, hsuc, hc⟩ := hred N
  exact ⟨pr, fun x hx ↦ hmap x (hXX' N hx), fun x hx ↦ hsuc x (hXX' N hx), hc⟩

/-- Patching a finite prefix `N < N₀` via brute-force trees whenever `R` is total and `Y (M N₀)`
is nonempty. -/
theorem reducibleOn_of_eventually {R S : SearchProblem}
    {X : ∀ N, Set (R.inst N).Input} {Y : ∀ M, Set (S.inst M).Input}
    (hRtot : ∀ N, (R.inst N).IsTotal) {N₀ : ℕ}
    {M : ℕ → ℕ} {p : ℕ → ℕ} (hp : IsPolyLog p)
    (hY : (Y (M N₀)).Nonempty)
    (h : ∀ N ≥ N₀, ∃ pr : PseudoReduction (R.inst N) (S.inst (M N)),
      pr.MapsDomain (X N) (Y (M N)) ∧
      (∀ x ∈ X N, pr.SucceedsOn x) ∧
      pr.complexity (M N) ≤ p N) :
    ReducibleOn R X S Y := by
  obtain ⟨y₀, hy₀⟩ := hY
  let M' : ℕ → ℕ := fun N ↦ if N < N₀ then M N₀ else M N
  let q : ℕ → ℕ := fun N ↦ if N < N₀ then max (R.inst N).inputLen (Nat.log 2 (M N₀)) else p N
  have hq : IsPolyLog q := hp.of_eventually_le N₀ fun N hN ↦ by
    simp [q, Nat.not_lt.mpr hN]
  refine ⟨M', q, hq, fun N ↦ ?_⟩
  by_cases hN : N < N₀
  · have hM' : M' N = M N₀ := by simp [M', hN]
    have hq' : q N = max (R.inst N).inputLen (Nat.log 2 (M N₀)) := by simp [q, hN]
    rw [hM', hq']
    refine ⟨PseudoReduction.bruteForce (hRtot N) y₀,
      PseudoReduction.bruteForce_mapsDomain (hRtot N) hy₀,
      fun x _ ↦ PseudoReduction.bruteForce_succeedsOn (hRtot N) y₀ x, ?_⟩
    exact max_le_max (PseudoReduction.bruteForce_depth_le (hRtot N) y₀) le_rfl
  · have hge : N₀ ≤ N := Nat.not_lt.mp hN
    have hM' : M' N = M N := by simp [M', hN]
    have hq' : q N = p N := by simp [q, hN]
    rw [hM', hq']
    exact h N hge

/-! ### Randomized Pseudo-Reductions and Yao's Minimax Equivalence -/

/-- A randomized pseudo-reduction from `R` to `S`: a finitely supported probability distribution
over pseudo-reductions. -/
abbrev RandPseudoReduction (R S : SearchProblemInstance) : Type :=
  Convexity.StdSimplex ℝ (PseudoReduction R S)

namespace RandPseudoReduction

variable {R S : SearchProblemInstance}

/-- Every pseudo-reduction in the support maps `X` into `Y`. -/
def MapsDomain (D : RandPseudoReduction R S) (X : Set R.Input) (Y : Set S.Input) : Prop :=
  ∀ pr ∈ D.weights.support, pr.MapsDomain X Y

/-- The depth of a randomized pseudo-reduction: maximum depth over its support. -/
def depth (D : RandPseudoReduction R S) : ℕ :=
  D.maxCost PseudoReduction.depth

/-- The complexity of a randomized pseudo-reduction targeting instance index `M`. -/
def complexity (M : ℕ) (D : RandPseudoReduction R S) : ℕ :=
  max D.depth (Nat.log 2 M)

/-- The success rate of a randomized pseudo-reduction `D` on input `x`. -/
noncomputable def successRate (D : RandPseudoReduction R S) (x : R.Input) : ℝ :=
  1 - D.errorProb (fun pr ↦ pr.SucceedsOn x)

theorem successRate_eq_one_sub_errorProb (D : RandPseudoReduction R S) (x : R.Input) :
    D.successRate x = 1 - D.errorProb (fun pr ↦ pr.SucceedsOn x) := by
  rfl

theorem successRate_eq_sum (D : RandPseudoReduction R S) (x : R.Input) :
    D.successRate x =
      D.weights.sum fun pr w ↦ w * by
        classical
        exact if pr.SucceedsOn x then 1 else 0 := by
  classical
  rw [successRate, Convexity.StdSimplex.errorProb_eq_sum]
  have hsum :
      (D.weights.sum fun pr w ↦ w * if pr.SucceedsOn x then (1 : ℝ) else 0) +
      (D.weights.sum fun pr w ↦ w * if pr.SucceedsOn x then (0 : ℝ) else 1) = 1 := by
    simp only [Finsupp.sum]
    rw [← Finset.sum_add_distrib]
    calc
      ∑ pr ∈ D.weights.support,
          (D.weights pr * (if pr.SucceedsOn x then (1 : ℝ) else 0) +
           D.weights pr * (if pr.SucceedsOn x then (0 : ℝ) else 1))
          = ∑ pr ∈ D.weights.support, D.weights pr := by
            refine Finset.sum_congr rfl fun pr _ ↦ ?_
            by_cases h : pr.SucceedsOn x <;> simp [h]
      _ = 1 := D.total
  linarith

theorem complexity_le_iff {D : RandPseudoReduction R S} {M c : ℕ} :
    D.complexity M ≤ c ↔ ∀ pr ∈ D.weights.support, pr.complexity M ≤ c := by
  constructor
  · intro h pr hpr
    rw [complexity, max_le_iff, depth, Convexity.StdSimplex.maxCost_le_iff] at h
    exact max_le (h.1 pr hpr) h.2
  · intro h
    obtain ⟨pr₀, hpr₀⟩ := D.support_weights_nonempty
    rw [complexity, max_le_iff, depth, Convexity.StdSimplex.maxCost_le_iff]
    exact ⟨fun pr hpr ↦ (pr.depth_le_complexity M).trans (h pr hpr),
      (pr₀.log_le_complexity M).trans (h pr₀ hpr₀)⟩

end RandPseudoReduction

/-- The success rate of a deterministic pseudo-reduction `pr` on an input distribution `ν`. -/
noncomputable def PseudoReduction.distSuccessRate {R S : SearchProblemInstance}
    (pr : PseudoReduction R S) (ν : Convexity.StdSimplex ℝ R.Input) : ℝ :=
  1 - ν.errorProb (fun x ↦ pr.SucceedsOn x)

theorem PseudoReduction.distSuccessRate_eq_one_sub_errorProb {R S : SearchProblemInstance}
    (pr : PseudoReduction R S) (ν : Convexity.StdSimplex ℝ R.Input) :
    pr.distSuccessRate ν = 1 - ν.errorProb (fun x ↦ pr.SucceedsOn x) := by
  rfl

/-- Randomized black-box reducibility from `(R, X)` to `(S, Y)`. -/
@[expose] def RandReducibleOn (R : SearchProblem) (X : ∀ N, Set (R.inst N).Input)
    (S : SearchProblem) (Y : ∀ M, Set (S.inst M).Input) : Prop :=
  ∃ (M : ℕ → ℕ) (p : ℕ → ℕ), IsPolyLog p ∧ (∀ N, 0 < p N) ∧
    ∀ N, ∃ D : RandPseudoReduction (R.inst N) (S.inst (M N)),
      D.MapsDomain (X N) (Y (M N)) ∧
      D.complexity (M N) ≤ p N ∧
      ∀ x ∈ X N, (1 : ℝ) / (p N : ℝ) ≤ D.successRate x

/-- Unrestricted randomized black-box reducibility from `R` to `S`. -/
abbrev RandReducible (R S : SearchProblem) : Prop :=
  RandReducibleOn R (fun _ ↦ Set.univ) S (fun _ ↦ Set.univ)

/-- Randomized black-box reducibility from restricted `(R, X)` to unrestricted `S`. -/
abbrev RandReducibleFrom (R : SearchProblem) (X : ∀ N, Set (R.inst N).Input)
    (S : SearchProblem) : Prop :=
  RandReducibleOn R X S (fun _ ↦ Set.univ)

theorem randReducibleOn_of_reducibleOn {R S : SearchProblem}
    {X : ∀ N, Set (R.inst N).Input} {Y : ∀ M, Set (S.inst M).Input}
    (h : ReducibleOn R X S Y) : RandReducibleOn R X S Y := by
  obtain ⟨M, p, hp, hred⟩ := h
  refine ⟨M, fun N ↦ p N + 1, hp.add (isPolyLog_const 1), fun N ↦ Nat.succ_pos _, fun N ↦ ?_⟩
  obtain ⟨pr, hmap, hsuc, hc⟩ := hred N
  refine ⟨Convexity.StdSimplex.single pr, ?_, ?_, ?_⟩
  · intro pr' hpr'
    have heq : pr' = pr := by
      simpa using hpr'
    exact heq ▸ hmap
  · rw [RandPseudoReduction.complexity_le_iff]
    intro pr' hpr'
    have heq : pr' = pr := by simpa using hpr'
    rw [heq]
    exact hc.trans (Nat.le_succ _)
  · intro x hx
    rw [RandPseudoReduction.successRate,
      Convexity.StdSimplex.errorProb_single_of_pos
        (Acc := fun pr' : PseudoReduction (R.inst N) (S.inst (M N)) ↦ pr'.SucceedsOn x) (hsuc x hx),
      sub_zero]
    have hpos : (1 : ℝ) ≤ ((p N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (p N)
    exact div_le_one_of_le₀ hpos (by positivity)

/-- Composing a deterministic reduction on the left with a randomized reduction yields a randomized
reduction. -/
theorem randReducibleOn_of_reducibleOn_comp {R S T : SearchProblem}
    {X : ∀ N, Set (R.inst N).Input} {Y : ∀ M, Set (S.inst M).Input}
    {Z : ∀ K, Set (T.inst K).Input}
    (hRS : ReducibleOn R X S Y) (hST : RandReducibleOn S Y T Z) :
    RandReducibleOn R X T Z := by
  obtain ⟨M₁, p₁, hp₁, h₁⟩ := hRS
  obtain ⟨M₂, p₂, hp₂, hp₂pos, h₂⟩ := hST
  have hlog₁ : ∀ N, Nat.log 2 (M₁ N) ≤ p₁ N := fun N ↦
    let ⟨pr, _, _, hc⟩ := h₁ N
    (pr.log_le_complexity (M₁ N)).trans hc
  have hp₂_comp : IsPolyLog (fun N ↦ p₂ (M₁ N)) := hp₂.comp_of_log_le hp₁ hlog₁
  let p : ℕ → ℕ := fun N ↦ max (p₂ (M₁ N) * p₁ N + p₁ N) (p₂ (M₁ N))
  have hp : IsPolyLog p := ((hp₂_comp.mul hp₁).add hp₁).max hp₂_comp
  have hppos : ∀ N, 0 < p N := fun N ↦ lt_of_lt_of_le (hp₂pos (M₁ N)) (le_max_right _ _)
  refine ⟨fun N ↦ M₂ (M₁ N), p, hp, hppos, fun N ↦ ?_⟩
  obtain ⟨pr₁, hmap₁, hsuc₁, hc₁⟩ := h₁ N
  obtain ⟨D₂, hmap₂, hc₂, hrate₂⟩ := h₂ (M₁ N)
  let D : RandPseudoReduction (R.inst N) (T.inst (M₂ (M₁ N))) :=
    Convexity.StdSimplex.map (fun pr₂ ↦ pr₂.comp pr₁) D₂
  refine ⟨D, ?_, ?_, ?_⟩
  · intro pr hpr
    obtain ⟨pr₂, hpr₂, rfl⟩ := Convexity.StdSimplex.exists_of_mem_support_map hpr
    exact pr₂.comp_mapsDomain hmap₁ (hmap₂ pr₂ hpr₂)
  · rw [RandPseudoReduction.complexity_le_iff]
    intro pr hpr
    obtain ⟨pr₂, hpr₂, rfl⟩ := Convexity.StdSimplex.exists_of_mem_support_map hpr
    have hc₂' : pr₂.complexity (M₂ (M₁ N)) ≤ p₂ (M₁ N) :=
      (RandPseudoReduction.complexity_le_iff.mp hc₂) pr₂ hpr₂
    refine max_le ?_ ?_
    · refine (pr₂.comp_depth_le pr₁).trans ?_
      have hd₁ : pr₁.depth ≤ p₁ N := (pr₁.depth_le_complexity (M₁ N)).trans hc₁
      have hd₂ : pr₂.depth ≤ p₂ (M₁ N) := (pr₂.depth_le_complexity (M₂ (M₁ N))).trans hc₂'
      exact (Nat.add_le_add (Nat.mul_le_mul hd₂ hd₁) hd₁).trans (le_max_left _ _)
    · exact ((pr₂.log_le_complexity (M₂ (M₁ N))).trans hc₂').trans (le_max_right _ _)
  · intro x hx
    have herr :
        (Convexity.StdSimplex.map (fun pr₂ ↦ pr₂.comp pr₁) D₂).errorProb
            (fun pr ↦ pr.SucceedsOn x) ≤
          D₂.errorProb (fun pr₂ ↦ pr₂.SucceedsOn (pr₁.evalF x)) :=
      Convexity.StdSimplex.errorProb_map_le
        (α := PseudoReduction (S.inst (M₁ N)) (T.inst (M₂ (M₁ N))))
        (β := PseudoReduction (R.inst N) (T.inst (M₂ (M₁ N))))
        (fun pr₂ ↦ pr₂.SucceedsOn (pr₁.evalF x))
        (fun pr ↦ pr.SucceedsOn x)
        (fun pr₂ ↦ pr₂.comp pr₁) D₂
        (fun pr₂ h₂s ↦ pr₂.comp_succeedsOn (hsuc₁ x hx) h₂s)
    have hrate : (1 : ℝ) / (p₂ (M₁ N) : ℝ) ≤ D₂.successRate (pr₁.evalF x) :=
      hrate₂ _ (hmap₁ x hx)
    have hinv : (1 : ℝ) / (p N : ℝ) ≤ (1 : ℝ) / (p₂ (M₁ N) : ℝ) := by
      refine one_div_le_one_div_of_le (by exact_mod_cast hp₂pos (M₁ N)) ?_
      exact_mod_cast le_max_right (p₂ (M₁ N) * p₁ N + p₁ N) (p₂ (M₁ N))
    rw [RandPseudoReduction.successRate] at hrate ⊢
    exact hinv.trans (hrate.trans (sub_le_sub_left herr 1))

theorem randReducibleOn_of_subset {R S : SearchProblem}
    {X X' : ∀ N, Set (R.inst N).Input} {Y : ∀ M, Set (S.inst M).Input}
    (hXX' : ∀ N, X N ⊆ X' N) (h : RandReducibleOn R X' S Y) :
    RandReducibleOn R X S Y :=
  randReducibleOn_of_reducibleOn_comp
    (reducibleOn_of_subset hXX' (reducibleOn_refl R X')) h

/-- Lift a `StdSimplex` supported on a subtype `{x // x ∈ X}` to `StdSimplex` on the ambient type
via `Subtype.val`, preserving `errorProb`. -/
private theorem errorProb_map_subtype {α : Type*} (X : Set α) (Acc : α → Prop)
    (ν : Convexity.StdSimplex ℝ {x // x ∈ X}) :
    (Convexity.StdSimplex.map Subtype.val ν).errorProb Acc =
      ν.errorProb (fun x ↦ Acc x.val) := by
  classical
  rw [Convexity.StdSimplex.errorProb_eq_sum, Convexity.StdSimplex.errorProb_eq_sum,
    Convexity.StdSimplex.weights_map,
    Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _]

/-- Restrict a `StdSimplex` supported inside `X` to `{x // x ∈ X}`, preserving `errorProb`. -/
private noncomputable def restrictSimplex {α : Type*} {X : Set α}
    (ν : Convexity.StdSimplex ℝ α) (hsupp : ∀ x ∈ ν.weights.support, x ∈ X) :
    Convexity.StdSimplex ℝ {x // x ∈ X} := by
  classical
  let f : {x // x ∈ X} → α := Subtype.val
  have hf : Function.Injective f := Subtype.val_injective
  refine
    { weights := ν.weights.comapDomain f hf.injOn
      nonneg := fun x ↦ ν.weights_nonneg x.val
      total := ?_ }
  have hmap : Finsupp.mapDomain f (ν.weights.comapDomain f hf.injOn) = ν.weights :=
    Finsupp.mapDomain_comapDomain f hf ν.weights fun x hx ↦ ⟨⟨x, hsupp x hx⟩, rfl⟩
  have htot := ν.total
  rw [← hmap, Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)] at htot
  exact htot

private theorem map_restrictSimplex {α : Type*} {X : Set α}
    (ν : Convexity.StdSimplex ℝ α) (hsupp : ∀ x ∈ ν.weights.support, x ∈ X) :
    Convexity.StdSimplex.map Subtype.val (restrictSimplex ν hsupp) = ν := by
  classical
  apply Convexity.StdSimplex.ext
  exact Finsupp.mapDomain_comapDomain (Subtype.val : {y // y ∈ X} → α) Subtype.val_injective
    ν.weights fun x hx ↦ ⟨⟨x, hsupp x hx⟩, rfl⟩

/-- Yao's minimax
characterization of randomized black-box reducibility from `(R, X)` to `(S, Y)`. -/
theorem randReducibleOn_iff_distributional
    {R S : SearchProblem} {X : ∀ N, Set (R.inst N).Input} {Y : ∀ M, Set (S.inst M).Input}
    (hX : ∀ N, (X N).Nonempty) :
    RandReducibleOn R X S Y ↔
      ∃ (M : ℕ → ℕ) (p : ℕ → ℕ), IsPolyLog p ∧ (∀ N, 0 < p N) ∧
        ∀ N (ν : Convexity.StdSimplex ℝ (R.inst N).Input),
          (∀ x ∈ ν.weights.support, x ∈ X N) →
          ∃ pr : PseudoReduction (R.inst N) (S.inst (M N)),
            pr.MapsDomain (X N) (Y (M N)) ∧
            pr.complexity (M N) ≤ p N ∧
            (1 : ℝ) / (p N : ℝ) ≤ pr.distSuccessRate ν := by
  constructor
  · rintro ⟨M, p, hp, hppos, hD⟩
    refine ⟨M, p, hp, hppos, fun N ν hsupp ↦ ?_⟩
    obtain ⟨D, hmap, hc, hrate⟩ := hD N
    let ν' := restrictSimplex ν hsupp
    have hbound : ∀ x : {x // x ∈ X N},
        D.errorProb (fun pr ↦ pr.SucceedsOn x.val) ≤ 1 - (1 : ℝ) / (p N : ℝ) := by
      intro x
      have hx := hrate x.val x.property
      rw [RandPseudoReduction.successRate] at hx
      linarith
    obtain ⟨pr, hpr, herr⟩ := Convexity.StdSimplex.exists_errorProb_le
      (fun (pr : PseudoReduction (R.inst N) (S.inst (M N))) (x : {x // x ∈ X N}) ↦
        pr.SucceedsOn x.val) D ν' hbound
    refine ⟨pr, hmap pr hpr, (RandPseudoReduction.complexity_le_iff.mp hc) pr hpr, ?_⟩
    rw [PseudoReduction.distSuccessRate]
    have heq : ν.errorProb (fun x ↦ pr.SucceedsOn x) =
        ν'.errorProb (fun x ↦ pr.SucceedsOn x.val) := by
      rw [← map_restrictSimplex ν hsupp, errorProb_map_subtype]
    rw [heq]
    linarith
  · rintro ⟨M, p, hp, hppos, hdist⟩
    refine ⟨M, p, hp, hppos, fun N ↦ ?_⟩
    have : Nonempty {x // x ∈ X N} := ⟨⟨(hX N).choose, (hX N).choose_spec⟩⟩
    let α := {pr : PseudoReduction (R.inst N) (S.inst (M N)) // pr.MapsDomain (X N) (Y (M N))}
    obtain ⟨μ, hμerr, hμcost⟩ :=
      Convexity.StdSimplex.exists_maxCost_le_and_forall_errorProb_le
        (α := α) (β := {x // x ∈ X N})
        (cost := fun pr ↦ pr.val.complexity (M N))
        (Acc := fun pr x ↦ pr.val.SucceedsOn x.val)
        (d := p N) (ε := 1 - (1 : ℝ) / (p N : ℝ))
        (fun ν' ↦ by
          let ν := Convexity.StdSimplex.map Subtype.val ν'
          have hsupp : ∀ x ∈ ν.weights.support, x ∈ X N := fun x hx ↦ by
            obtain ⟨y, _, rfl⟩ := Convexity.StdSimplex.exists_of_mem_support_map hx
            exact y.property
          obtain ⟨pr, hmap, hc, hrate⟩ := hdist N ν hsupp
          refine ⟨⟨pr, hmap⟩, hc, ?_⟩
          rw [PseudoReduction.distSuccessRate] at hrate
          have heq : ν.errorProb (fun x ↦ pr.SucceedsOn x) =
              ν'.errorProb (fun x ↦ pr.SucceedsOn x.val) :=
            errorProb_map_subtype (X N) (fun x ↦ pr.SucceedsOn x) ν'
          linarith)
    let D : RandPseudoReduction (R.inst N) (S.inst (M N)) :=
      Convexity.StdSimplex.map Subtype.val μ
    refine ⟨D, ?_, ?_, ?_⟩
    · intro pr hpr
      obtain ⟨pr', _, rfl⟩ := Convexity.StdSimplex.exists_of_mem_support_map hpr
      exact pr'.property
    · rw [RandPseudoReduction.complexity_le_iff]
      intro pr hpr
      obtain ⟨pr', hpr', rfl⟩ := Convexity.StdSimplex.exists_of_mem_support_map hpr
      exact (Convexity.StdSimplex.maxCost_le_iff.mp hμcost) pr' hpr'
    · intro x hx
      rw [RandPseudoReduction.successRate]
      have herr : D.errorProb (fun pr ↦ pr.SucceedsOn x) ≤
          μ.errorProb (fun pr : α ↦ pr.val.SucceedsOn x) :=
        Convexity.StdSimplex.errorProb_map_le
          (fun pr : α ↦ pr.val.SucceedsOn x)
          (fun pr ↦ pr.SucceedsOn x) Subtype.val μ (fun _ h ↦ h)
      have hle := herr.trans (hμerr ⟨x, hx⟩)
      linarith

/-- Unrestricted form of Yao's minimax equivalence for randomized black-box reductions. -/
theorem randReducible_iff_distributional {R S : SearchProblem} :
    RandReducible R S ↔
      ∃ (M : ℕ → ℕ) (p : ℕ → ℕ), IsPolyLog p ∧ (∀ N, 0 < p N) ∧
        ∀ N (ν : Convexity.StdSimplex ℝ (R.inst N).Input),
          ∃ pr : PseudoReduction (R.inst N) (S.inst (M N)),
            pr.complexity (M N) ≤ p N ∧
            (1 : ℝ) / (p N : ℝ) ≤ pr.distSuccessRate ν := by
  have hX : ∀ N, (Set.univ : Set (R.inst N).Input).Nonempty := fun N ↦
    ⟨fun _ ↦ Classical.arbitrary _, Set.mem_univ _⟩
  rw [RandReducible, randReducibleOn_iff_distributional hX]
  constructor
  · rintro ⟨M, p, hp, hppos, h⟩
    refine ⟨M, p, hp, hppos, fun N ν ↦ ?_⟩
    obtain ⟨pr, _, hc, hr⟩ := h N ν (fun _ _ ↦ Set.mem_univ _)
    exact ⟨pr, hc, hr⟩
  · rintro ⟨M, p, hp, hppos, h⟩
    refine ⟨M, p, hp, hppos, fun N ν _ ↦ ?_⟩
    obtain ⟨pr, hc, hr⟩ := h N ν
    exact ⟨pr, fun _ _ ↦ Set.mem_univ _, hc, hr⟩

end CslibFrontier.Computability.Complexity.BlackBoxTFNP
