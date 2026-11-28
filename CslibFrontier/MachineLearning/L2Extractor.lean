module

public import CslibFrontier.Computability.BranchingProgram.ReadOnce
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# L2-Extractors, Finite Uniform Conditioning, and Multi-Pass Learning Branching Programs

This module defines finite-space uniform expectations, probabilities, and conditional distributions
(`unifExpect`, `unifProb`, `condProb`, `condDistX`), `L₁`/`L₂`/`L_p`/`L_∞` norms and inner products
on finite concept spaces, `(k, ℓ, r)`-`L₂`-extractors (`IsL2Extractor`), the `n`-bit parity
learning matrix (`parityMatrix`) with its Parseval `L₂`-extractor proof
(`parityMatrix_isL2Extractor`), and `q`-pass ordered branching programs for learning
(`LearningBP`), including the bridge to `Cslib.BranchingPrograms.ReadOnceProgram` at `q = 1`.

## Main definitions

- `unifExpect`, `unifProb`, `condProb`, `condDistX`, `massOf`: finite uniform probability calculus.
- `innerX`, `l1Norm`, `l2Norm`, `lpNorm`, `linfNorm`: norms and inner products on `X → ℝ`.
- `IsL2Extractor`: `(k, ℓ, r)`-`L₂`-extractor property for a `±1`-valued learning matrix.
- `parityMatrix`: `n`-bit parity learning matrix `M(a, x) = (-1)^(⟨a, x⟩)`.
- `LearningBP`: `q`-pass learning branching program and its `successProb`.

## Main results

- `truncation_trick`: `2k`-moment bound for `L₂`-extractors via heavy/light truncation.
- `parityMatrix_isL2Extractor`: `n`-bit parity is a `(k, ℓ, r)`-`L₂`-extractor whenever
  `2 * ℓ + 2 * r + k ≤ n`.
- `LearningBP.eval_toReadOnceProgram`: equivalence of 1-pass `LearningBP` and `ReadOnceProgram`.
- `LearningBP.successProb_le_of_goodEvent`: general upper bound on learning success probability
  from an `L_∞`-flat good event.
-/

public section

namespace CslibFrontier.MachineLearning

/-! ### Sign representation and finite uniform probability -/

/-- Real value (`1` or `-1`) of a sign in `ℤˣ`. -/
@[expose] def signReal (b : ℤˣ) : ℝ := ((b : ℤ) : ℝ)

@[simp] theorem signReal_one : signReal 1 = 1 := by simp [signReal]

@[simp] theorem signReal_neg_one : signReal (-1) = -1 := by simp [signReal]

theorem signReal_eq_one_or (b : ℤˣ) : signReal b = 1 ∨ signReal b = -1 := by
  rcases Int.units_eq_one_or b with rfl | rfl <;> simp

theorem abs_signReal (b : ℤˣ) : |signReal b| = 1 := by
  rcases signReal_eq_one_or b with h | h <;> simp [h]

theorem signReal_sq (b : ℤˣ) : signReal b ^ 2 = 1 := by
  rcases signReal_eq_one_or b with h | h <;> norm_num [h]

/-- Uniform expectation of a real-valued function on a finite type `Ω`. -/
noncomputable def unifExpect {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ ω : Ω, f ω) / (Fintype.card Ω : ℝ)

/-- Uniform probability of an event `E` on a finite type `Ω`. -/
noncomputable def unifProb {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact unifExpect (fun ω => if E ω then (1 : ℝ) else 0)

/-- Conditional probability `Pr[A | E]` under the uniform distribution on `Ω`. -/
noncomputable def condProb {Ω : Type*} [Fintype Ω] (A E : Ω → Prop) : ℝ :=
  unifProb (fun ω => A ω ∧ E ω) / unifProb E

/-- Posterior distribution `ℙ_{x | E}` of the first coordinate `x : X` conditioned on `E`. -/
noncomputable def condDistX {X Ω : Type*} [Fintype X] [Fintype Ω]
    (E : X × Ω → Prop) (x : X) : ℝ :=
  condProb (fun p : X × Ω => p.1 = x) E

theorem unifExpect_eq_div {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) :
    unifExpect f = (∑ ω : Ω, f ω) / (Fintype.card Ω : ℝ) := by
  rfl

theorem unifExpect_nonneg {Ω : Type*} [Fintype Ω] {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) :
    0 ≤ unifExpect f :=
  div_nonneg (Finset.sum_nonneg fun ω _ => hf ω) (Nat.cast_nonneg _)

theorem unifExpect_mono {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    unifExpect f ≤ unifExpect g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (Nat.cast_nonneg _)

theorem unifExpect_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (c : ℝ) :
    unifExpect (fun _ : Ω => c) = c := by
  rw [unifExpect, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_div_cancel_left₀ c hpos

theorem unifExpect_add {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    unifExpect (fun ω => f ω + g ω) = unifExpect f + unifExpect g := by
  simp only [unifExpect, Finset.sum_add_distrib, add_div]

theorem unifExpect_const_mul {Ω : Type*} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    unifExpect (fun ω => c * f ω) = c * unifExpect f := by
  simp only [unifExpect, ← Finset.mul_sum, mul_div_assoc]

theorem unifExpect_mul_const {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (c : ℝ) :
    unifExpect (fun ω => f ω * c) = unifExpect f * c := by
  simp only [unifExpect, ← Finset.sum_mul, div_mul_eq_mul_div]

theorem unifExpect_sum {ι Ω : Type*} [Fintype Ω] (s : Finset ι) (f : ι → Ω → ℝ) :
    unifExpect (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, unifExpect (f i) := by
  simp only [unifExpect, Finset.sum_div]
  rw [Finset.sum_comm]

theorem unifExpect_prod {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] (f : Ω₁ × Ω₂ → ℝ) :
    unifExpect f = unifExpect (fun ω₁ => unifExpect (fun ω₂ => f (ω₁, ω₂))) := by
  simp only [unifExpect, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    ← Finset.sum_div]
  rw [div_div, mul_comm (Fintype.card Ω₁ : ℝ)]

theorem unifExpect_prod_mul {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (f : Ω₁ → ℝ) (g : Ω₂ → ℝ) :
    unifExpect (fun p : Ω₁ × Ω₂ => f p.1 * g p.2) = unifExpect f * unifExpect g := by
  rw [unifExpect_prod]
  simp only [unifExpect_const_mul, unifExpect_mul_const]

theorem unifExpect_equiv {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (e : Ω₁ ≃ Ω₂) (f : Ω₂ → ℝ) :
    unifExpect (fun ω₁ => f (e ω₁)) = unifExpect f := by
  simp only [unifExpect, Fintype.sum_equiv e _ f (fun _ => rfl), Fintype.card_congr e]

theorem unifProb_eq_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    unifProb E = (∑ ω : Ω, if E ω then (1 : ℝ) else 0) / (Fintype.card Ω : ℝ) := by
  classical
  simp only [unifProb, unifExpect]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : E ω <;> simp [h]

theorem unifProb_eq_card_div {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    unifProb E = ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  rw [unifProb_eq_sum]
  congr 1
  simp only [Finset.sum_boole]

theorem unifProb_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ unifProb E := by
  classical
  exact unifExpect_nonneg fun ω => by split_ifs <;> norm_num

theorem unifProb_le_one {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) :
    unifProb E ≤ 1 := by
  classical
  calc unifProb E ≤ unifExpect (fun _ : Ω => (1 : ℝ)) :=
        unifExpect_mono fun ω => by split_ifs <;> norm_num
    _ = 1 := unifExpect_const 1

theorem unifProb_true {Ω : Type*} [Fintype Ω] [Nonempty Ω] :
    unifProb (fun _ : Ω => True) = 1 := by
  classical
  simp only [unifProb_eq_sum, ite_true]
  exact unifExpect_const 1

theorem unifProb_false {Ω : Type*} [Fintype Ω] :
    unifProb (fun _ : Ω => False) = 0 := by
  classical
  simp [unifProb_eq_sum]

theorem unifProb_congr {Ω : Type*} [Fintype Ω] {E₁ E₂ : Ω → Prop}
    (h : ∀ ω, E₁ ω ↔ E₂ ω) : unifProb E₁ = unifProb E₂ := by
  classical
  simp only [unifProb_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp [h ω]

theorem unifProb_mono {Ω : Type*} [Fintype Ω] {E₁ E₂ : Ω → Prop}
    (h : ∀ ω, E₁ ω → E₂ ω) : unifProb E₁ ≤ unifProb E₂ := by
  classical
  rw [unifProb_eq_sum, unifProb_eq_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => ?_) (Nat.cast_nonneg _)
  by_cases h1 : E₁ ω
  · simp [h1, h ω h1]
  · simp only [h1, ite_false]
    split_ifs <;> norm_num

theorem unifProb_or_le {Ω : Type*} [Fintype Ω] (E₁ E₂ : Ω → Prop) :
    unifProb (fun ω => E₁ ω ∨ E₂ ω) ≤ unifProb E₁ + unifProb E₂ := by
  classical
  rw [unifProb_eq_sum, unifProb_eq_sum, unifProb_eq_sum, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h1 : E₁ ω <;> by_cases h2 : E₂ ω <;> simp [h1, h2]

theorem unifProb_exists_le {ι Ω : Type*} [Fintype Ω] (s : Finset ι) (E : ι → Ω → Prop) :
    unifProb (fun ω => ∃ i ∈ s, E i ω) ≤ ∑ i ∈ s, unifProb (E i) := by
  classical
  rw [unifProb_eq_sum]
  simp_rw [unifProb_eq_sum]
  rw [← Finset.sum_div, Finset.sum_comm]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => ?_) (Nat.cast_nonneg _)
  by_cases h : ∃ i ∈ s, E i ω
  · rcases h with ⟨i₀, hi₀, hE⟩
    simp only [show ∃ i ∈ s, E i ω from ⟨i₀, hi₀, hE⟩, ↓reduceIte]
    have hle : (if E i₀ ω then (1 : ℝ) else 0) ≤
        ∑ i ∈ s, (if E i ω then (1 : ℝ) else 0) :=
      Finset.single_le_sum (f := fun i => if E i ω then (1 : ℝ) else 0)
        (fun i _ => by split_ifs <;> norm_num) hi₀
    simpa [hE] using hle
  · simp only [h, ↓reduceIte]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num

theorem unifProb_sum_disjoint {ι Ω : Type*} [Fintype Ω] (s : Finset ι) (E : ι → Ω → Prop)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ ω, ¬ (E i ω ∧ E j ω)) :
    unifProb (fun ω => ∃ i ∈ s, E i ω) = ∑ i ∈ s, unifProb (E i) := by
  classical
  rw [unifProb_eq_sum]
  simp_rw [unifProb_eq_sum]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : ∃ i ∈ s, E i ω
  · rcases h with ⟨i₀, hi₀, hE⟩
    simp only [show ∃ i ∈ s, E i ω from ⟨i₀, hi₀, hE⟩, ↓reduceIte]
    rw [Finset.sum_eq_single i₀]
    · simp [hE]
    · intro j hj hne
      have hnot : ¬ E j ω := fun hEj => hdisj j hj i₀ hi₀ hne ω ⟨hEj, hE⟩
      simp [hnot]
    · intro hni; exact absurd hi₀ hni
  · simp only [h, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    have hnot : ¬ E i ω := fun hEi => h ⟨i, hi, hEi⟩
    simp [hnot]

theorem unifProb_not {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) :
    unifProb (fun ω => ¬ E ω) = 1 - unifProb E := by
  classical
  have hsum : unifProb E + unifProb (fun ω => ¬ E ω) = 1 := by
    rw [unifProb_eq_sum, unifProb_eq_sum, ← add_div, ← Finset.sum_add_distrib]
    have hcard : (∑ ω : Ω, ((if E ω then (1 : ℝ) else 0) + (if ¬ E ω then (1 : ℝ) else 0))) =
        (Fintype.card Ω : ℝ) := by
      calc (∑ ω : Ω, ((if E ω then (1 : ℝ) else 0) + (if ¬ E ω then (1 : ℝ) else 0)))
          = ∑ _ω : Ω, (1 : ℝ) :=
            Finset.sum_congr rfl fun ω _ => by by_cases h : E ω <;> simp [h]
        _ = (Fintype.card Ω : ℝ) := by simp
    rw [hcard, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  linarith

theorem unifProb_pos_iff {Ω : Type*} [Fintype Ω] (E : Ω → Prop) :
    0 < unifProb E ↔ ∃ ω : Ω, E ω := by
  classical
  rw [unifProb_eq_card_div]
  constructor
  · intro hpos
    have hcard : 0 < (Finset.univ.filter E).card := by
      by_contra h0
      have hc0 : (Finset.univ.filter E).card = 0 := by omega
      simp [hc0] at hpos
    rcases Finset.card_pos.mp hcard with ⟨ω, hω⟩
    exact ⟨ω, (Finset.mem_filter.mp hω).2⟩
  · rintro ⟨ω, hω⟩
    have hne : Nonempty Ω := ⟨ω⟩
    have hmem : ω ∈ Finset.univ.filter E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω⟩
    have hcard : (0 : ℝ) < ((Finset.univ.filter E).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨ω, hmem⟩)
    exact div_pos hcard (Nat.cast_pos.mpr Fintype.card_pos)

theorem unifProb_eq_zero_iff {Ω : Type*} [Fintype Ω] (E : Ω → Prop) :
    unifProb E = 0 ↔ ∀ ω : Ω, ¬ E ω := by
  constructor
  · intro h0 ω hω
    have hpos : 0 < unifProb E := (unifProb_pos_iff E).mpr ⟨ω, hω⟩
    linarith
  · intro hnot
    have : unifProb E = unifProb (fun _ : Ω => False) :=
      unifProb_congr fun ω => by simp [hnot ω]
    rw [this, unifProb_false]

theorem unifProb_prod {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] (E : Ω₁ × Ω₂ → Prop) :
    unifProb E = unifExpect (fun ω₁ => unifProb (fun ω₂ => E (ω₁, ω₂))) := by
  classical
  simp only [unifProb]
  exact unifExpect_prod _

theorem unifProb_prod_and {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (E₁ : Ω₁ → Prop) (E₂ : Ω₂ → Prop) :
    unifProb (fun p : Ω₁ × Ω₂ => E₁ p.1 ∧ E₂ p.2) = unifProb E₁ * unifProb E₂ := by
  classical
  simp only [unifProb]
  rw [← unifExpect_prod_mul]
  congr 1
  ext ⟨ω₁, ω₂⟩
  by_cases h1 : E₁ ω₁ <;> by_cases h2 : E₂ ω₂ <;> simp [h1, h2]

theorem unifProb_fst {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₂]
    (E₁ : Ω₁ → Prop) :
    unifProb (fun p : Ω₁ × Ω₂ => E₁ p.1) = unifProb E₁ := by
  have := unifProb_prod_and (Ω₁ := Ω₁) (Ω₂ := Ω₂) E₁ (fun _ => True)
  simpa [unifProb_true] using this

theorem unifProb_snd {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₁]
    (E₂ : Ω₂ → Prop) :
    unifProb (fun p : Ω₁ × Ω₂ => E₂ p.2) = unifProb E₂ := by
  have := unifProb_prod_and (Ω₁ := Ω₁) (Ω₂ := Ω₂) (fun _ => True) E₂
  simpa [unifProb_true] using this

theorem unifProb_equiv {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (e : Ω₁ ≃ Ω₂) (E : Ω₂ → Prop) :
    unifProb (fun ω₁ => E (e ω₁)) = unifProb E := by
  classical
  simp only [unifProb]
  exact unifExpect_equiv e (fun ω => if E ω then (1 : ℝ) else 0)

theorem unifProb_and_eq_condProb_mul {Ω : Type*} [Fintype Ω] (A E : Ω → Prop) :
    unifProb (fun ω => A ω ∧ E ω) = condProb A E * unifProb E := by
  by_cases h0 : unifProb E = 0
  · have hA0 : unifProb (fun ω => A ω ∧ E ω) = 0 := by
      apply le_antisymm _ (unifProb_nonneg _)
      exact (unifProb_mono (fun _ h => h.2)).trans (le_of_eq h0)
    simp [condProb, h0, hA0]
  · exact (div_mul_cancel₀ _ h0).symm

theorem condProb_eq_div {Ω : Type*} [Fintype Ω] (A E : Ω → Prop) :
    condProb A E = unifProb (fun ω => A ω ∧ E ω) / unifProb E := by
  rfl

theorem condProb_nonneg {Ω : Type*} [Fintype Ω] (A E : Ω → Prop) : 0 ≤ condProb A E :=
  div_nonneg (unifProb_nonneg _) (unifProb_nonneg _)

theorem condProb_le_one {Ω : Type*} [Fintype Ω] (A E : Ω → Prop) : condProb A E ≤ 1 := by
  by_cases h0 : unifProb E = 0
  · simp [condProb, h0]
  · rw [condProb, div_le_one (lt_of_le_of_ne (unifProb_nonneg _) (Ne.symm h0))]
    exact unifProb_mono fun _ h => h.2

theorem condDistX_nonneg {X Ω : Type*} [Fintype X] [Fintype Ω]
    (E : X × Ω → Prop) (x : X) : 0 ≤ condDistX E x :=
  condProb_nonneg _ _

theorem condDistX_eq_div {X Ω : Type*} [Fintype X] [Fintype Ω]
    (E : X × Ω → Prop) (x : X) :
    condDistX E x = unifProb (fun ω : Ω => E (x, ω)) / ((Fintype.card X : ℝ) * unifProb E) := by
  classical
  unfold condDistX condProb
  have hnum : unifProb (fun p : X × Ω => p.1 = x ∧ E p) =
      unifProb (fun ω : Ω => E (x, ω)) / (Fintype.card X : ℝ) := by
    rw [unifProb_prod, unifExpect]
    congr 1
    rw [Finset.sum_eq_single x]
    · exact unifProb_congr fun ω => by simp
    · intro y _ hy
      exact (unifProb_eq_zero_iff _).mpr fun ω h => hy h.1
    · intro hx; exact absurd (Finset.mem_univ x) hx
  rw [hnum, div_div]

theorem sum_condDistX {X Ω : Type*} [Fintype X] [Fintype Ω]
    {E : X × Ω → Prop} (hE : 0 < unifProb E) :
    ∑ x : X, condDistX E x = 1 := by
  rcases (unifProb_pos_iff E).mp hE with ⟨⟨x₀, _⟩, _⟩
  have _ : Nonempty X := ⟨x₀⟩
  have hX : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [condDistX_eq_div, ← Finset.sum_div]
  have hsum : (∑ x : X, unifProb (fun ω : Ω => E (x, ω))) =
      (Fintype.card X : ℝ) * unifProb E := by
    rw [unifProb_prod, unifExpect]
    field_simp [hX]
  rw [hsum, div_self (mul_ne_zero hX (ne_of_gt hE))]

theorem condDistX_mul_prob {X Ω : Type*} [Fintype X] [Fintype Ω]
    (E : X × Ω → Prop) (x : X) :
    condDistX E x * unifProb E = unifProb (fun p : X × Ω => p.1 = x ∧ E p) :=
  (unifProb_and_eq_condProb_mul _ _).symm

theorem condDistX_true {X Ω : Type*} [Fintype X] [Fintype Ω] [Nonempty X] [Nonempty Ω] (x : X) :
    condDistX (fun _ : X × Ω => True) x = (Fintype.card X : ℝ)⁻¹ := by
  rw [condDistX_eq_div, unifProb_true, unifProb_true, mul_one, one_div]

theorem condDistX_eq_div_unifProb {X Ω : Type*} [Fintype X] [Fintype Ω]
    (E : X × Ω → Prop) (x : X) :
    condDistX E x = unifProb (fun p : X × Ω => p.1 = x ∧ E p) / unifProb E := by
  rfl

theorem condDistX_congr {X Ω : Type*} [Fintype X] [Fintype Ω]
    {E₁ E₂ : X × Ω → Prop} (h : ∀ p, E₁ p ↔ E₂ p) :
    condDistX E₁ = condDistX E₂ := by
  funext x
  rw [condDistX_eq_div_unifProb, condDistX_eq_div_unifProb, unifProb_congr h]
  congr 1
  exact unifProb_congr fun p => by rw [h p]

/-- Weighted mass `∑_{x : P x} p x` without requiring a `DecidablePred` instance. -/
noncomputable def massOf {X : Type*} [Fintype X] (P : X → Prop) (p : X → ℝ) : ℝ := by
  classical
  exact ∑ x : X, if P x then p x else 0

theorem massOf_eq_sum {X : Type*} [Fintype X] (P : X → Prop) [DecidablePred P] (p : X → ℝ) :
    massOf P p = ∑ x : X, if P x then p x else 0 := by
  classical
  unfold massOf
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : P x <;> simp [h]

theorem massOf_nonneg {X : Type*} [Fintype X] (P : X → Prop) {p : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) : 0 ≤ massOf P p := by
  classical
  rw [massOf_eq_sum]
  exact Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hp x; exact le_rfl]

theorem massOf_congr {X : Type*} [Fintype X] {P Q : X → Prop} (h : ∀ x, P x ↔ Q x) (p : X → ℝ) :
    massOf P p = massOf Q p := by
  classical
  rw [massOf_eq_sum, massOf_eq_sum]
  exact Finset.sum_congr rfl fun x _ => by simp [h x]

theorem massOf_mono {X : Type*} [Fintype X] {P Q : X → Prop} (h : ∀ x, P x → Q x)
    {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) : massOf P p ≤ massOf Q p := by
  classical
  rw [massOf_eq_sum, massOf_eq_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hPx : P x
  · simp [hPx, h x hPx]
  · simp only [hPx, ite_false]
    split_ifs <;> [exact hp x; exact le_rfl]

theorem massOf_le_sum {X : Type*} [Fintype X] (P : X → Prop) {p : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) : massOf P p ≤ ∑ x : X, p x := by
  classical
  rw [massOf_eq_sum]
  exact Finset.sum_le_sum fun x _ => by split_ifs <;> [exact le_rfl; exact hp x]

theorem massOf_add_compl {X : Type*} [Fintype X] (P : X → Prop) (p : X → ℝ) :
    massOf P p + massOf (fun x => ¬ P x) p = ∑ x : X, p x := by
  classical
  rw [massOf_eq_sum, massOf_eq_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by by_cases h : P x <;> simp [h]

theorem unifProb_and_of_X_pred {X Ω : Type*} [Fintype X] [Fintype Ω]
    (E : X × Ω → Prop) (P : X → Prop) [DecidablePred P] :
    unifProb (fun p : X × Ω => E p ∧ P p.1) =
      unifProb E * ∑ x : X, if P x then condDistX E x else 0 := by
  classical
  by_cases hE : unifProb E = 0
  · have h0 : unifProb (fun p : X × Ω => E p ∧ P p.1) = 0 :=
      le_antisymm ((unifProb_mono fun _ h => h.1).trans (le_of_eq hE)) (unifProb_nonneg _)
    simp [hE, h0]
  · have hpos : 0 < unifProb E := lt_of_le_of_ne (unifProb_nonneg _) (Ne.symm hE)
    rcases (unifProb_pos_iff E).mp hpos with ⟨⟨x₀, _⟩, _⟩
    have _ : Nonempty X := ⟨x₀⟩
    have hX : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [unifProb_prod, unifExpect, Finset.mul_sum, div_eq_iff hX, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hPx : P x
    · simp only [hPx, ite_true]
      rw [condDistX_eq_div]
      have hcongr : unifProb (fun ω => E (x, ω) ∧ True) = unifProb (fun ω => E (x, ω)) :=
        unifProb_congr fun _ => by simp
      rw [hcongr]
      field_simp [hE, hX]
    · simp only [hPx, ite_false, mul_zero, zero_mul]
      exact (unifProb_eq_zero_iff _).mpr fun ω h => h.2

theorem unifProb_and_of_X_pred_massOf {X Ω : Type*} [Fintype X] [Fintype Ω]
    (E : X × Ω → Prop) (P : X → Prop) :
    unifProb (fun p : X × Ω => E p ∧ P p.1) = unifProb E * massOf P (condDistX E) := by
  classical
  rw [massOf_eq_sum]
  exact unifProb_and_of_X_pred E P

/-- Bayes' rule for flat distributions.
If `ℙ_{x | E}(x') ≤ 2^p / |X|` for all `x'`, then for all `x'`,
`Pr_{ω}[E(x', ω)] ≤ 2^p · Pr_{x, ω}[E(x, ω)]`. -/
theorem lemma_flat_dist {X Ω : Type*} [Fintype X] [Fintype Ω] [Nonempty X]
    {E : X × Ω → Prop} {p : ℝ}
    (hflat : ∀ x : X, condDistX E x ≤ (2 : ℝ) ^ p * (Fintype.card X : ℝ)⁻¹) (x : X) :
    unifProb (fun ω : Ω => E (x, ω)) ≤ (2 : ℝ) ^ p * unifProb E := by
  by_cases hE : unifProb E = 0
  · have hnot := (unifProb_eq_zero_iff E).mp hE
    have h0 : unifProb (fun ω : Ω => E (x, ω)) = 0 :=
      (unifProb_eq_zero_iff _).mpr fun ω => hnot (x, ω)
    rw [h0, hE, mul_zero]
  · have hEpos : 0 < unifProb E := lt_of_le_of_ne (unifProb_nonneg _) (Ne.symm hE)
    have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hx := hflat x
    rw [condDistX_eq_div, div_le_iff₀ (mul_pos hXpos hEpos)] at hx
    have hsimp : (2 : ℝ) ^ p * (Fintype.card X : ℝ)⁻¹ * ((Fintype.card X : ℝ) * unifProb E) =
        (2 : ℝ) ^ p * unifProb E := by
      field_simp [ne_of_gt hXpos]
    rwa [hsimp] at hx

/-- Conditional independence factorization given `x : X`: if `E₁` depends on `(x, ω₁)` and `E₂`
depends on `(x, ω₂)`, then `Pr[E₁ ∧ E₂] ≤ Pr[E₁] · max_x Pr_{ω₂}[E₂(x, ω₂)]`. -/
theorem unifProb_and_indep_given_x_le {X Ω₁ Ω₂ : Type*} [Fintype X] [Fintype Ω₁] [Fintype Ω₂]
    (E₁ : X × Ω₁ → Prop) (E₂ : X × Ω₂ → Prop) {M : ℝ}
    (hM : ∀ x : X, unifProb (fun ω₂ : Ω₂ => E₂ (x, ω₂)) ≤ M) :
    unifProb (fun p : X × Ω₁ × Ω₂ => E₁ (p.1, p.2.1) ∧ E₂ (p.1, p.2.2)) ≤
      unifProb E₁ * M := by
  rw [unifProb_prod, unifProb_prod, ← unifExpect_mul_const]
  refine unifExpect_mono fun x => ?_
  rw [unifProb_prod_and (fun ω₁ => E₁ (x, ω₁)) (fun ω₂ => E₂ (x, ω₂))]
  exact mul_le_mul_of_nonneg_left (hM x) (unifProb_nonneg _)

/-- Symmetric version of conditional independence given `x : X`. -/
theorem unifProb_and_indep_given_x_le' {X Ω₁ Ω₂ : Type*} [Fintype X] [Fintype Ω₁] [Fintype Ω₂]
    (E₁ : X × Ω₁ → Prop) (E₂ : X × Ω₂ → Prop) {M : ℝ}
    (hM : ∀ x : X, unifProb (fun ω₁ : Ω₁ => E₁ (x, ω₁)) ≤ M) :
    unifProb (fun p : X × Ω₁ × Ω₂ => E₁ (p.1, p.2.1) ∧ E₂ (p.1, p.2.2)) ≤
      M * unifProb E₂ := by
  rw [unifProb_prod, unifProb_prod, ← unifExpect_const_mul]
  refine unifExpect_mono fun x => ?_
  rw [unifProb_prod_and (fun ω₁ => E₁ (x, ω₁)) (fun ω₂ => E₂ (x, ω₂))]
  exact mul_le_mul_of_nonneg_right (hM x) (unifProb_nonneg _)

/-- Prefix-suffix splitting equivalence for length-`T` streams at position `i ≤ T`. -/
@[expose] def streamSplitEquiv {T i : ℕ} (hi : i ≤ T) (A : Type*) :
    (Fin T → A) ≃ (Fin i → A) × (Fin (T - i) → A) where
  toFun a :=
    (fun k => a ⟨k.val, lt_of_lt_of_le k.isLt hi⟩,
     fun k => a ⟨i + k.val, by omega⟩)
  invFun p k :=
    if hk : k.val < i then p.1 ⟨k.val, hk⟩
    else p.2 ⟨k.val - i, by omega⟩
  left_inv a := by
    funext k
    by_cases hk : k.val < i
    · simp [hk]
    · simp only [hk, ↓reduceDIte]
      congr 1
      apply Fin.ext
      dsimp only
      omega
  right_inv p := by
    rcases p with ⟨p₁, p₂⟩
    ext k
    · simp [k.isLt]
    · have hnot : ¬ (i + k.val < i) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1
      apply Fin.ext
      dsimp only
      omega

/-- Splitting out the `i`-th coordinate of a length-`T` stream `Fin T → A`. -/
private def splitCoordEquiv {T : ℕ} {A : Type*} (i : Fin T) :
    (Fin T → A) ≃ A × ({t : Fin T // t ≠ i} → A) where
  toFun as := (as i, fun t => as t.1)
  invFun p t := if h : t = i then p.1 else p.2 ⟨t, h⟩
  left_inv as := by
    funext t
    by_cases h : t = i
    · subst h; simp
    · simp [h]
  right_inv p := by
    rcases p with ⟨a, rest⟩
    ext
    · simp
    · rename_i t
      simp [t.2]

/-- If `E : X × (Fin T → A) → Prop` depends only on `x` and `a_{< i}`, then `a_i` is uniform
and independent of `(x, E)`! -/
theorem unifProb_prefix_and_coord {T : ℕ} {A X : Type*} [Fintype A] [Fintype X] [Nonempty A]
    (i : Fin T) (E : X × (Fin T → A) → Prop)
    (hpref : ∀ x a₁ a₂, (∀ t : Fin T, t.val < i.val → a₁ t = a₂ t) →
      (E (x, a₁) ↔ E (x, a₂)))
    (P : X → Prop) (a : A) :
    unifProb (fun p : X × (Fin T → A) => E p ∧ P p.1 ∧ p.2 i = a) =
      (Fintype.card A : ℝ)⁻¹ * unifProb (fun p : X × (Fin T → A) => E p ∧ P p.1) := by
  classical
  let e : (X × (Fin T → A)) ≃ X × (A × ({t : Fin T // t ≠ i} → A)) :=
    Equiv.prodCongr (Equiv.refl X) (splitCoordEquiv i)
  have hL : unifProb (fun p : X × (Fin T → A) => E p ∧ P p.1 ∧ p.2 i = a) =
      unifProb (fun q : X × (A × ({t : Fin T // t ≠ i} → A)) =>
        E (q.1, (splitCoordEquiv i).symm (a, q.2.2)) ∧ P q.1 ∧ q.2.1 = a) := by
    rw [← unifProb_equiv e.symm]
    refine unifProb_congr fun q => ?_
    rcases q with ⟨x, a', rest⟩
    have h1 : e.symm (x, (a', rest)) = (x, (splitCoordEquiv i).symm (a', rest)) := rfl
    have h2 : ((splitCoordEquiv i).symm (a', rest)) i = a' := by simp [splitCoordEquiv]
    rw [h1]
    dsimp only
    rw [h2]
    have hiff : E (x, (splitCoordEquiv i).symm (a', rest)) ↔
        E (x, (splitCoordEquiv i).symm (a, rest)) :=
      hpref x _ _ fun t ht => by
        have hne : t ≠ i := fun h => by omega
        simp [splitCoordEquiv, hne]
    tauto
  have hR : unifProb (fun p : X × (Fin T → A) => E p ∧ P p.1) =
      unifProb (fun q : X × (A × ({t : Fin T // t ≠ i} → A)) =>
        E (q.1, (splitCoordEquiv i).symm (a, q.2.2)) ∧ P q.1) := by
    rw [← unifProb_equiv e.symm]
    refine unifProb_congr fun q => ?_
    rcases q with ⟨x, a', rest⟩
    have h1 : e.symm (x, (a', rest)) = (x, (splitCoordEquiv i).symm (a', rest)) := rfl
    rw [h1]
    have hiff : E (x, (splitCoordEquiv i).symm (a', rest)) ↔
        E (x, (splitCoordEquiv i).symm (a, rest)) :=
      hpref x _ _ fun t ht => by
        have hne : t ≠ i := fun h => by omega
        simp [splitCoordEquiv, hne]
    tauto
  rw [hL, hR, unifProb_prod, unifProb_prod, ← unifExpect_const_mul]
  refine congrArg unifExpect (funext fun x => ?_)
  have h1 : unifProb (fun r : A × ({t : Fin T // t ≠ i} → A) =>
      E (x, (splitCoordEquiv i).symm (a, r.2)) ∧ P x ∧ r.1 = a) =
      unifProb (fun r : A × ({t : Fin T // t ≠ i} → A) =>
        (r.1 = a) ∧ (E (x, (splitCoordEquiv i).symm (a, r.2)) ∧ P x)) :=
    unifProb_congr fun _ => by tauto
  rw [h1, unifProb_prod_and (fun a' : A => a' = a)
    (fun rest : {t : Fin T // t ≠ i} → A => E (x, (splitCoordEquiv i).symm (a, rest)) ∧ P x),
    unifProb_snd (fun rest : {t : Fin T // t ≠ i} → A =>
      E (x, (splitCoordEquiv i).symm (a, rest)) ∧ P x)]
  congr 1
  rw [unifProb_eq_sum]
  have hsum : (∑ a' : A, if a' = a then (1 : ℝ) else 0) = 1 := by simp
  rw [hsum, one_div]

/-! ### Norms and inner products -/

/-- Normalized inner product `⟨f, g⟩ = E_{x ~ X}[f(x) · g(x)]` . -/
noncomputable def innerX {X : Type*} [Fintype X] (f g : X → ℝ) : ℝ :=
  unifExpect (fun x => f x * g x)

/-- Normalized `ℓ_1` norm `‖f‖₁ = E_{x ~ X}[|f(x)|]` . -/
noncomputable def l1Norm {X : Type*} [Fintype X] (f : X → ℝ) : ℝ :=
  unifExpect (fun x => |f x|)

/-- Normalized `ℓ_2` norm `‖f‖₂ = (E_{x ~ X}[f(x)^2])^(1/2)` . -/
noncomputable def l2Norm {X : Type*} [Fintype X] (f : X → ℝ) : ℝ :=
  Real.sqrt (unifExpect (fun x => f x ^ 2))

/-- Normalized `ℓ_p` norm `‖f‖_p = (E_{x ~ X}[|f(x)|^p])^(1/p)` . -/
noncomputable def lpNorm {X : Type*} [Fintype X] (p : ℝ) (f : X → ℝ) : ℝ :=
  (unifExpect (fun x => |f x| ^ p)) ^ (1 / p)

/-- Supremum norm `‖f‖_∞ = max_{x ∈ X} |f(x)|`. -/
noncomputable def linfNorm {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x => |f x|)

theorem innerX_comm {X : Type*} [Fintype X] (f g : X → ℝ) : innerX f g = innerX g f := by
  simp only [innerX, mul_comm]

theorem innerX_eq_unifExpect {X : Type*} [Fintype X] (f g : X → ℝ) :
    innerX f g = unifExpect (fun x => f x * g x) := by
  rfl

theorem innerX_self {X : Type*} [Fintype X] (f : X → ℝ) :
    innerX f f = l2Norm f ^ 2 := by
  rw [l2Norm, Real.sq_sqrt (unifExpect_nonneg fun x => sq_nonneg _)]
  simp only [innerX, sq]

theorem innerX_nonneg {X : Type*} [Fintype X] {f g : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) : 0 ≤ innerX f g :=
  unifExpect_nonneg fun x => mul_nonneg (hf x) (hg x)

theorem innerX_mono_left {X : Type*} [Fintype X] {f₁ f₂ g : X → ℝ}
    (hf : ∀ x, f₁ x ≤ f₂ x) (hg : ∀ x, 0 ≤ g x) : innerX f₁ g ≤ innerX f₂ g :=
  unifExpect_mono fun x => mul_le_mul_of_nonneg_right (hf x) (hg x)

theorem innerX_const_mul_left {X : Type*} [Fintype X] (c : ℝ) (f g : X → ℝ) :
    innerX (fun x => c * f x) g = c * innerX f g := by
  simp only [innerX, mul_assoc, unifExpect_const_mul]

theorem innerX_sum_left {ι X : Type*} [Fintype X] (s : Finset ι)
    (f : ι → X → ℝ) (g : X → ℝ) :
    innerX (fun x => ∑ i ∈ s, f i x) g = ∑ i ∈ s, innerX (f i) g := by
  simp only [innerX, Finset.sum_mul, unifExpect_sum]

theorem l1Norm_nonneg {X : Type*} [Fintype X] (f : X → ℝ) : 0 ≤ l1Norm f :=
  unifExpect_nonneg fun _ => abs_nonneg _

theorem l1Norm_of_nonneg {X : Type*} [Fintype X] {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    l1Norm f = unifExpect f := by
  simp only [l1Norm, unifExpect]
  congr 1
  exact Finset.sum_congr rfl fun x _ => abs_of_nonneg (hf x)

theorem l1Norm_condDistX {X Ω : Type*} [Fintype X] [Fintype Ω]
    {E : X × Ω → Prop} (hE : 0 < unifProb E) :
    l1Norm (condDistX E) = (Fintype.card X : ℝ)⁻¹ := by
  rw [l1Norm_of_nonneg (condDistX_nonneg E), unifExpect, sum_condDistX hE, one_div]

theorem innerX_unif_left {X : Type*} [Fintype X] {p : X → ℝ}
    (hp : ∑ x : X, p x = 1) :
    innerX (fun _ : X => (Fintype.card X : ℝ)⁻¹) p = (Fintype.card X : ℝ)⁻¹ ^ 2 := by
  simp only [innerX, unifExpect, ← Finset.mul_sum, hp, mul_one, inv_eq_one_div]
  ring

theorem l2Norm_nonneg {X : Type*} [Fintype X] (f : X → ℝ) : 0 ≤ l2Norm f :=
  Real.sqrt_nonneg _

theorem l2Norm_sq {X : Type*} [Fintype X] (f : X → ℝ) :
    l2Norm f ^ 2 = unifExpect (fun x => f x ^ 2) :=
  Real.sq_sqrt (unifExpect_nonneg fun _ => sq_nonneg _)

theorem l2Norm_const_mul {X : Type*} [Fintype X] {c : ℝ} (hc : 0 ≤ c) (f : X → ℝ) :
    l2Norm (fun x => c * f x) = c * l2Norm f := by
  rw [l2Norm, l2Norm]
  have : unifExpect (fun x => (c * f x) ^ 2) = c ^ 2 * unifExpect (fun x => f x ^ 2) := by
    simp_rw [mul_pow, unifExpect_const_mul]
  rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem l2Norm_mono {X : Type*} [Fintype X] {f g : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ g x) : l2Norm f ≤ l2Norm g := by
  apply Real.sqrt_le_sqrt
  exact unifExpect_mono fun x => sq_le_sq' (by linarith [hf x, hfg x]) (hfg x)

theorem l2Norm_unif {X : Type*} [Fintype X] [Nonempty X] :
    l2Norm (fun _ : X => (Fintype.card X : ℝ)⁻¹) = (Fintype.card X : ℝ)⁻¹ := by
  rw [l2Norm, unifExpect_const, Real.sqrt_sq (inv_nonneg.mpr (Nat.cast_nonneg _))]

theorem linfNorm_nonneg {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ) : 0 ≤ linfNorm f := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact (abs_nonneg (f x)).trans (Finset.le_sup' (fun y => |f y|) (Finset.mem_univ x))

theorem abs_le_linfNorm {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ) (x : X) :
    |f x| ≤ linfNorm f :=
  Finset.le_sup' (fun y => |f y|) (Finset.mem_univ x)

theorem le_linfNorm {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ) (x : X) :
    f x ≤ linfNorm f :=
  (le_abs_self _).trans (abs_le_linfNorm f x)

theorem linfNorm_le_iff {X : Type*} [Fintype X] [Nonempty X] {f : X → ℝ} {B : ℝ} :
    linfNorm f ≤ B ↔ ∀ x : X, |f x| ≤ B := by
  simp [linfNorm]

theorem linfNorm_unif {X : Type*} [Fintype X] [Nonempty X] :
    linfNorm (fun _ : X => (Fintype.card X : ℝ)⁻¹) = (Fintype.card X : ℝ)⁻¹ := by
  apply le_antisymm
  · rw [linfNorm_le_iff]
    intro _
    rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  · obtain ⟨x⟩ := ‹Nonempty X›
    exact le_linfNorm (fun _ : X => (Fintype.card X : ℝ)⁻¹) x

/-- **Norm monotonicity (`ℓ₁ ≤ ℓ₂`)** . -/
theorem l1Norm_le_l2Norm {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ) :
    l1Norm f ≤ l2Norm f := by
  rw [l2Norm, Real.le_sqrt (l1Norm_nonneg f) (unifExpect_nonneg fun _ => sq_nonneg _)]
  rw [l1Norm, unifExpect, unifExpect, div_pow]
  have hX : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcs : (∑ x : X, |f x|) ^ 2 ≤ (Fintype.card X : ℝ) * ∑ x : X, |f x| ^ 2 := by
    simpa [Finset.card_univ] using
      (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset X)) (f := fun x => |f x|))
  simp_rw [sq_abs] at hcs
  rw [div_le_div_iff₀ (pow_pos hX 2) hX]
  nlinarith

/-- **Norm monotonicity (`ℓ₂ ≤ ℓ_∞`)** . -/
theorem l2Norm_le_linfNorm {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ) :
    l2Norm f ≤ linfNorm f := by
  rw [l2Norm, Real.sqrt_le_iff]
  refine ⟨linfNorm_nonneg f, ?_⟩
  calc unifExpect (fun x => f x ^ 2)
      ≤ unifExpect (fun _ : X => linfNorm f ^ 2) := by
        refine unifExpect_mono fun x => ?_
        rw [← sq_abs (f x)]
        exact sq_le_sq' (by linarith [abs_nonneg (f x), linfNorm_nonneg f]) (abs_le_linfNorm f x)
    _ = linfNorm f ^ 2 := unifExpect_const _

/-- **General `ℓ_p` norm monotonicity**: `‖f‖_p ≤ ‖f‖_q` for `1 ≤ p ≤ q` . -/
theorem lpNorm_mono {X : Type*} [Fintype X] [Nonempty X] {p q : ℝ}
    (hp : 1 ≤ p) (hpq : p ≤ q) (f : X → ℝ) :
    lpNorm p f ≤ lpNorm q f := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hqp : 1 ≤ q / p := (one_le_div hp0).mpr hpq
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw_nonneg : ∀ x ∈ (Finset.univ : Finset X), (0 : ℝ) ≤ (Fintype.card X : ℝ)⁻¹ :=
    fun _ _ => inv_nonneg.mpr (le_of_lt hXpos)
  have hw_sum : ∑ _x ∈ (Finset.univ : Finset X), (Fintype.card X : ℝ)⁻¹ = 1 := by
    simp [ne_of_gt hXpos]
  have hg_nonneg : ∀ x ∈ (Finset.univ : Finset X), (0 : ℝ) ≤ |f x| ^ p :=
    fun x _ => Real.rpow_nonneg (abs_nonneg _) _
  have hjensen := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
    (fun _ : X => (Fintype.card X : ℝ)⁻¹) (fun x => |f x| ^ p) hw_nonneg hw_sum hg_nonneg hqp
  have hlhs : (∑ x : X, (Fintype.card X : ℝ)⁻¹ * |f x| ^ p) =
      unifExpect (fun x => |f x| ^ p) := by
    rw [unifExpect, ← Finset.mul_sum, div_eq_inv_mul]
  have hrhs : (∑ x : X, (Fintype.card X : ℝ)⁻¹ * (|f x| ^ p) ^ (q / p)) =
      unifExpect (fun x => |f x| ^ q) := by
    rw [unifExpect, ← Finset.mul_sum, eq_div_iff (ne_of_gt hXpos), mul_comm, ← mul_assoc,
      mul_inv_cancel₀ (ne_of_gt hXpos), one_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ (ne_of_gt hp0)]
  rw [hlhs, hrhs] at hjensen
  have hpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (unifExpect_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _) _)
    hjensen (one_div_nonneg.mpr (le_of_lt hq0))
  rw [← Real.rpow_mul (unifExpect_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _)] at hpow
  have hexp : q / p * (1 / q) = 1 / p := by field_simp [ne_of_gt hp0, ne_of_gt hq0]
  rw [hexp] at hpow
  exact hpow

/-- **Cauchy–Schwarz inequality**: `⟨f, g⟩ ≤ ‖f‖₂ · ‖g‖₂` . -/
theorem innerX_le_l2Norm_mul {X : Type*} [Fintype X] (f g : X → ℝ) :
    innerX f g ≤ l2Norm f * l2Norm g := by
  by_cases hX : Fintype.card X = 0
  · have : IsEmpty X := Fintype.card_eq_zero_iff.mp hX
    simp [innerX, l2Norm, unifExpect]
  · have hcs : (∑ x : X, f x * g x) ^ 2 ≤ (∑ x : X, f x ^ 2) * (∑ x : X, g x ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
    have hsq : innerX f g ^ 2 ≤ (l2Norm f * l2Norm g) ^ 2 := by
      rw [mul_pow, l2Norm_sq, l2Norm_sq, innerX, unifExpect, unifExpect, unifExpect, div_pow,
        div_mul_div_comm, ← sq]
      exact div_le_div_of_nonneg_right hcs (sq_nonneg _)
    exact le_of_sq_le_sq hsq (mul_nonneg (l2Norm_nonneg f) (l2Norm_nonneg g))

/-- **Triangle inequality for `‖·‖₂`**. -/
theorem l2Norm_add_le {X : Type*} [Fintype X] (f g : X → ℝ) :
    l2Norm (fun x => f x + g x) ≤ l2Norm f + l2Norm g := by
  have hsq : l2Norm (fun x => f x + g x) ^ 2 ≤ (l2Norm f + l2Norm g) ^ 2 := by
    rw [l2Norm_sq]
    have hexp : unifExpect (fun x => (f x + g x) ^ 2) =
        l2Norm f ^ 2 + 2 * innerX f g + l2Norm g ^ 2 := by
      rw [l2Norm_sq, l2Norm_sq, innerX]
      simp only [add_sq, unifExpect_add]
      have : unifExpect (fun x => 2 * f x * g x) = 2 * unifExpect (fun x => f x * g x) := by
        simp_rw [mul_assoc, unifExpect_const_mul]
      linarith
    rw [hexp]
    have hcs := innerX_le_l2Norm_mul f g
    nlinarith
  exact le_of_sq_le_sq hsq (add_nonneg (l2Norm_nonneg f) (l2Norm_nonneg g))

/-- **Triangle inequality for a finite sum in `‖·‖₂`**. -/
theorem l2Norm_sum_le {ι X : Type*} [Fintype X] (s : Finset ι) (f : ι → X → ℝ) :
    l2Norm (fun x => ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, l2Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [l2Norm, unifExpect]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (l2Norm_add_le (f a) (fun x => ∑ i ∈ s, f i x)).trans (add_le_add le_rfl ih)

/-- **Convex combination bound for `‖·‖₂`**. -/
theorem l2Norm_convex_combo_le {ι X : Type*} [Fintype X] (s : Finset ι)
    (w : ι → ℝ) (f : ι → X → ℝ) {B : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hB : ∀ i ∈ s, l2Norm (f i) ≤ B) :
    l2Norm (fun x => ∑ i ∈ s, w i * f i x) ≤ B := by
  calc l2Norm (fun x => ∑ i ∈ s, w i * f i x)
      ≤ ∑ i ∈ s, l2Norm (fun x => w i * f i x) := l2Norm_sum_le s _
    _ = ∑ i ∈ s, w i * l2Norm (f i) :=
        Finset.sum_congr rfl fun i hi => l2Norm_const_mul (hw i hi) (f i)
    _ ≤ ∑ i ∈ s, w i * B :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hB i hi) (hw i hi)
    _ = B := by rw [← Finset.sum_mul, hsum, one_mul]

/-- **Convex combination bound for `‖·‖_∞`**. -/
theorem linfNorm_convex_combo_le {ι X : Type*} [Fintype X] [Nonempty X] (s : Finset ι)
    (w : ι → ℝ) (f : ι → X → ℝ) {B : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hB : ∀ i ∈ s, linfNorm (f i) ≤ B) :
    linfNorm (fun x => ∑ i ∈ s, w i * f i x) ≤ B := by
  rw [linfNorm_le_iff]
  intro x
  calc |∑ i ∈ s, w i * f i x|
      ≤ ∑ i ∈ s, |w i * f i x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ s, w i * |f i x| :=
        Finset.sum_congr rfl fun i hi => by rw [abs_mul, abs_of_nonneg (hw i hi)]
    _ ≤ ∑ i ∈ s, w i * B :=
        Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left ((abs_le_linfNorm (f i) x).trans (hB i hi)) (hw i hi)
    _ = B := by rw [← Finset.sum_mul, hsum, one_mul]

/-- **Hölder's inequality (`ℓ₂` with `ℓ_∞`)**: `‖f · g‖₂ ≤ ‖f‖₂ · ‖g‖_∞` . -/
theorem l2Norm_mul_le_l2Norm_mul_linfNorm {X : Type*} [Fintype X] [Nonempty X] (f g : X → ℝ) :
    l2Norm (fun x => f x * g x) ≤ l2Norm f * linfNorm g := by
  have h1 : l2Norm (fun x => f x * g x) ≤ l2Norm (fun x => linfNorm g * |f x|) := by
    apply Real.sqrt_le_sqrt
    refine unifExpect_mono fun x => ?_
    rw [mul_pow, mul_pow, sq_abs, mul_comm (linfNorm g ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← sq_abs (g x)]
    exact sq_le_sq' (by linarith [abs_nonneg (g x), linfNorm_nonneg g]) (abs_le_linfNorm g x)
  have h2 : l2Norm (fun x => |f x|) = l2Norm f := by
    simp only [l2Norm, sq_abs]
  calc l2Norm (fun x => f x * g x)
      ≤ l2Norm (fun x => linfNorm g * |f x|) := h1
    _ = linfNorm g * l2Norm (fun x => |f x|) := l2Norm_const_mul (linfNorm_nonneg g) _
    _ = l2Norm f * linfNorm g := by rw [h2, mul_comm]

/-- **Hölder's inequality (`ℓ_p` with `ℓ_∞`)**: `‖f · g‖_p ≤ ‖f‖_p · ‖g‖_∞` . -/
theorem lpNorm_mul_le_lpNorm_mul_linfNorm {X : Type*} [Fintype X] [Nonempty X]
    {p : ℝ} (hp : 0 < p) (f g : X → ℝ) :
    lpNorm p (fun x => f x * g x) ≤ lpNorm p f * linfNorm g := by
  have hgn : 0 ≤ linfNorm g := linfNorm_nonneg g
  have hle : unifExpect (fun x => |f x * g x| ^ p) ≤
      linfNorm g ^ p * unifExpect (fun x => |f x| ^ p) := by
    rw [← unifExpect_const_mul]
    refine unifExpect_mono fun x => ?_
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_comm (linfNorm g ^ p)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) (abs_le_linfNorm g x) (le_of_lt hp))
      (Real.rpow_nonneg (abs_nonneg _) _)
  calc lpNorm p (fun x => f x * g x)
      ≤ (linfNorm g ^ p * unifExpect (fun x => |f x| ^ p)) ^ (1 / p) :=
        Real.rpow_le_rpow (unifExpect_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
          hle (one_div_nonneg.mpr (le_of_lt hp))
    _ = (linfNorm g ^ p) ^ (1 / p) * lpNorm p f :=
        Real.mul_rpow (Real.rpow_nonneg hgn _)
          (unifExpect_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    _ = lpNorm p f * linfNorm g := by
        rw [← Real.rpow_mul hgn, mul_one_div_cancel (ne_of_gt hp), Real.rpow_one, mul_comm]

/-- **Truncation trick** : if `‖f‖₂ ≤ A` and `B > 0`, then
`E_x[f(x) · 1_{f(x) > B}] ≤ A^2 / B`. -/
theorem truncation_trick {X : Type*} [Fintype X] {f : X → ℝ} {A B : ℝ}
    (hA : l2Norm f ≤ A) (hB : 0 < B) :
    unifExpect (fun x => if B < f x then f x else 0) ≤ A ^ 2 / B := by
  calc unifExpect (fun x => if B < f x then f x else 0)
      ≤ unifExpect (fun x => f x ^ 2 / B) := by
        refine unifExpect_mono fun x => ?_
        by_cases h : B < f x
        · simp only [h, ↓reduceIte]
          rw [le_div_iff₀ hB]
          nlinarith
        · simp only [h, ↓reduceIte]
          exact div_nonneg (sq_nonneg _) (le_of_lt hB)
    _ = unifExpect (fun x => f x ^ 2) / B := by
        simp only [div_eq_mul_inv, unifExpect_mul_const]
    _ = l2Norm f ^ 2 / B := by rw [l2Norm_sq]
    _ ≤ A ^ 2 / B :=
        div_le_div_of_nonneg_right
          (sq_le_sq' (by linarith [l2Norm_nonneg f]) hA) (le_of_lt hB)

/-- Tail probability bound via `‖p‖₂` (also for `≥ B`, used in `claim:flat-no-sigv`,
and significant-value tail bounds). -/
theorem sum_tail_le_card_mul_l2Norm_sq {X : Type*} [Fintype X] {p : X → ℝ} {B : ℝ}
    (hB : 0 < B) :
    (∑ x : X, if B ≤ p x then p x else 0) ≤ (Fintype.card X : ℝ) * l2Norm p ^ 2 / B := by
  rw [l2Norm_sq, unifExpect]
  by_cases hX : Fintype.card X = 0
  · have : IsEmpty X := Fintype.card_eq_zero_iff.mp hX
    simp
  · have hXne : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hX
    rw [mul_div_cancel₀ _ hXne, Finset.sum_div]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases h : B ≤ p x
    · simp only [h, ↓reduceIte]
      rw [le_div_iff₀ hB]
      nlinarith
    · simp only [h, ↓reduceIte]
      exact div_nonneg (sq_nonneg _) (le_of_lt hB)

/-- Cross-distribution tail bound via Cauchy–Schwarz (`claim:v1-sig-value-stop`,
under `L₂`-bounded distributions). -/
theorem sum_tail_cross_le {X : Type*} [Fintype X] {p q : X → ℝ} {B : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hB : 0 < B) :
    (∑ x : X, if B ≤ q x then p x else 0) ≤
      (Fintype.card X : ℝ) * (l2Norm p * l2Norm q) / B := by
  by_cases hX : Fintype.card X = 0
  · have : IsEmpty X := Fintype.card_eq_zero_iff.mp hX
    simp
  · have hXne : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hX
    calc (∑ x : X, if B ≤ q x then p x else 0)
        ≤ ∑ x : X, p x * q x / B := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases h : B ≤ q x
          · simp only [h, ↓reduceIte]
            rw [le_div_iff₀ hB]
            nlinarith [hp x]
          · simp only [h, ↓reduceIte]
            exact div_nonneg (mul_nonneg (hp x) (hq x)) (le_of_lt hB)
      _ = (Fintype.card X : ℝ) * innerX p q / B := by
          rw [← Finset.sum_div, innerX, unifExpect, mul_div_cancel₀ _ hXne]
      _ ≤ (Fintype.card X : ℝ) * (l2Norm p * l2Norm q) / B :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (innerX_le_l2Norm_mul p q) (Nat.cast_nonneg _))
            (le_of_lt hB)

/-- Tail probability bound for significant values:
If `p` and `j - 1` auxiliary nonnegative functions `aux t` all satisfy `‖·‖₂ ≤ 2^(ℓ_s) · |X|⁻¹`,
then the total `p`-mass of points where `p(x)` or some `aux t x` is at least `2^(ℓ_sigv) · |X|⁻¹`
is at most `j · 2^(2 ℓ_s - ℓ_sigv)`. -/
theorem claim_v1_sig_value_stop {X : Type*} [Fintype X] [Nonempty X]
    {j : ℕ} (hj : 1 ≤ j) {p : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    (aux : Fin (j - 1) → X → ℝ) (haux_nonneg : ∀ t x, 0 ≤ aux t x)
    {ell_s ell_sigv : ℝ}
    (hp_l2 : l2Norm p ≤ (2 : ℝ) ^ ell_s * (Fintype.card X : ℝ)⁻¹)
    (haux_l2 : ∀ t, l2Norm (aux t) ≤ (2 : ℝ) ^ ell_s * (Fintype.card X : ℝ)⁻¹) :
    massOf (fun x : X =>
      (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤ p x ∨
        ∃ t : Fin (j - 1), (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤ aux t x) p ≤
      (j : ℝ) * (2 : ℝ) ^ (2 * ell_s - ell_sigv) := by
  classical
  set B : ℝ := (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hBpos : 0 < B := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (inv_pos.mpr hXpos)
  have hbound : ∀ q : X → ℝ, (∀ x, 0 ≤ q x) →
      l2Norm q ≤ (2 : ℝ) ^ ell_s * (Fintype.card X : ℝ)⁻¹ →
      (∑ x : X, if B ≤ q x then p x else 0) ≤ (2 : ℝ) ^ (2 * ell_s - ell_sigv) := by
    intro q hq hq_l2
    calc (∑ x : X, if B ≤ q x then p x else 0)
        ≤ (Fintype.card X : ℝ) * (l2Norm p * l2Norm q) / B := sum_tail_cross_le hp hq hBpos
      _ ≤ (Fintype.card X : ℝ) *
          (((2 : ℝ) ^ ell_s * (Fintype.card X : ℝ)⁻¹) *
            ((2 : ℝ) ^ ell_s * (Fintype.card X : ℝ)⁻¹)) / B := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hBpos)
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hXpos)
          exact mul_le_mul hp_l2 hq_l2 (l2Norm_nonneg q) (by positivity)
      _ = (2 : ℝ) ^ (2 * ell_s - ell_sigv) := by
          simp only [B]
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ ell_sigv := Real.rpow_pos_of_pos (by norm_num) _
          rw [Real.rpow_sub (by norm_num), two_mul, Real.rpow_add (by norm_num)]
          field_simp [ne_of_gt hXpos, ne_of_gt h2pos]
  rw [massOf_eq_sum]
  have hunion :
      (∑ x : X, if B ≤ p x ∨ ∃ t : Fin (j - 1), B ≤ aux t x then p x else 0) ≤
        (∑ x : X, if B ≤ p x then p x else 0) +
          ∑ t : Fin (j - 1), ∑ x : X, if B ≤ aux t x then p x else 0 := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have hnn_t : ∀ t : Fin (j - 1), 0 ≤ (if B ≤ aux t x then p x else 0) :=
      fun t => by by_cases h : B ≤ aux t x <;> simp [h, hp x]
    have hnn_p : 0 ≤ (if B ≤ p x then p x else 0) := by
      by_cases h : B ≤ p x <;> simp [h, hp x]
    by_cases hx : B ≤ p x ∨ ∃ t : Fin (j - 1), B ≤ aux t x
    · simp only [hx, ↓reduceIte]
      rcases hx with hpx | ⟨t₀, ht₀⟩
      · simp only [hpx, ↓reduceIte]
        linarith [Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) => hnn_t t]
      · have hle : p x ≤ ∑ t : Fin (j - 1), if B ≤ aux t x then p x else 0 := by
          have := Finset.single_le_sum (f := fun t : Fin (j - 1) => if B ≤ aux t x then p x else 0)
            (fun t _ => hnn_t t) (Finset.mem_univ t₀)
          simpa [ht₀] using this
        linarith
    · simp only [hx, ↓reduceIte]
      linarith [Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) => hnn_t t]
  have hmain := hbound p hp hp_l2
  have haux_sum :
      (∑ t : Fin (j - 1), ∑ x : X, if B ≤ aux t x then p x else 0) ≤
        ((j - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * ell_s - ell_sigv) := by
    calc (∑ t : Fin (j - 1), ∑ x : X, if B ≤ aux t x then p x else 0)
        ≤ ∑ _t : Fin (j - 1), (2 : ℝ) ^ (2 * ell_s - ell_sigv) :=
          Finset.sum_le_sum fun t _ => hbound (aux t) (haux_nonneg t) (haux_l2 t)
      _ = ((j - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * ell_s - ell_sigv) := by simp
  have hjcast : (1 : ℝ) + ((j - 1 : ℕ) : ℝ) = (j : ℝ) := by
    have : 1 + (j - 1) = j := by omega
    exact_mod_cast this
  calc (∑ x : X, if B ≤ p x ∨ ∃ t : Fin (j - 1), B ≤ aux t x then p x else 0)
      ≤ (2 : ℝ) ^ (2 * ell_s - ell_sigv) +
          ((j - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * ell_s - ell_sigv) := by linarith
    _ = ((1 : ℝ) + ((j - 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (2 * ell_s - ell_sigv) := by ring
    _ = (j : ℝ) * (2 : ℝ) ^ (2 * ell_s - ell_sigv) := by rw [hjcast]

/-! ### `L₂`-Extractors and Parity Learning -/

/-- A learning matrix `M : A × X → {-1, 1}`
is a `(k_ext, ℓ_ext, r_ext)`-`L₂`-extractor if for every nonnegative `f : X → ℝ` with `‖f‖₁ > 0`
and `‖f‖₂ / ‖f‖₁ ≤ 2^(ℓ_ext)`, at most `2^(-k_ext) · |A|` rows `a ∈ A` satisfy
`|⟨M_a, f⟩| ≥ 2^(-r_ext) · ‖f‖₁`. -/
def IsL2Extractor {A X : Type*} [Fintype A] [Fintype X]
    (M : A → X → ℤˣ) (k_ext ell_ext r_ext : ℝ) : Prop :=
  ∀ f : X → ℝ, (∀ x, 0 ≤ f x) → 0 < l1Norm f →
    l2Norm f ≤ (2 : ℝ) ^ ell_ext * l1Norm f →
    unifProb (fun a : A =>
      (2 : ℝ) ^ (-r_ext) * l1Norm f ≤ |innerX (fun x => signReal (M a x)) f|) ≤
      (2 : ℝ) ^ (-k_ext)

theorem IsL2Extractor.apply {A X : Type*} [Fintype A] [Fintype X]
    {M : A → X → ℤˣ} {k_ext ell_ext r_ext : ℝ}
    (hM : IsL2Extractor M k_ext ell_ext r_ext)
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (hpos : 0 < l1Norm f)
    (hl2 : l2Norm f ≤ (2 : ℝ) ^ ell_ext * l1Norm f) :
    unifProb (fun a : A =>
      (2 : ℝ) ^ (-r_ext) * l1Norm f ≤ |innerX (fun x => signReal (M a x)) f|) ≤
      (2 : ℝ) ^ (-k_ext) :=
  hM f hf hpos hl2

/-- The `n`-bit parity learning matrix `M(a, x) = (-1)^(⟨a, x⟩)` on `{0, 1}^n × {0, 1}^n`
. -/
def parityMatrix (n : ℕ) (a x : Fin n → Bool) : ℤˣ :=
  if Cslib.parityOn (Finset.univ.filter fun i : Fin n => a i = true) x then -1 else 1

theorem parityMatrix_eq_prod (n : ℕ) (a x : Fin n → Bool) :
    parityMatrix n a x = ∏ i : Fin n, if a i && x i then (-1 : ℤˣ) else 1 := by
  have hpar : ∀ S : Finset (Fin n),
      (if Cslib.parityOn S x then (-1 : ℤˣ) else 1) =
        ∏ i ∈ S, if x i then (-1 : ℤˣ) else 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [Cslib.parityOn_empty]
    | insert i S hi ih =>
      rw [Cslib.parityOn_insert hi, Finset.prod_insert hi, ← ih]
      cases x i <;> cases Cslib.parityOn S x <;> decide
  rw [parityMatrix, hpar, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases a i <;> simp

private theorem signReal_parityMatrix (n : ℕ) (a x : Fin n → Bool) :
    signReal (parityMatrix n a x) =
      Cslib.BitString.chi ℝ (Finset.univ.filter fun i : Fin n => a i = true) x := by
  rw [Cslib.BitString.chi_eq_signVal_parityOn, parityMatrix]
  cases Cslib.parityOn (Finset.univ.filter fun i : Fin n => a i = true) x <;>
    simp [Cslib.BitString.signVal]

/-- The `n`-bit parity matrix is a `(k_ext, ℓ_ext, r_ext)`-`L₂`-extractor whenever
`k_ext + 2 · ℓ_ext + 2 · r_ext ≤ n` (in particular for `k_ext = ℓ_ext = r_ext = n / 5`;
over `𝔽₂ⁿ`). -/
theorem parityMatrix_isL2Extractor (n : ℕ) {k_ext ell_ext r_ext : ℝ}
    (hparam : k_ext + 2 * ell_ext + 2 * r_ext ≤ (n : ℝ)) :
    IsL2Extractor (parityMatrix n) k_ext ell_ext r_ext := by
  intro f _hf hpos hl2
  classical
  let e : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := fun a => Finset.univ.filter fun i => a i = true
      invFun := fun S i => decide (i ∈ S)
      left_inv := fun a => by funext i; simp
      right_inv := fun S => by ext i; simp }
  have hinner : ∀ a : Fin n → Bool,
      innerX (fun x => signReal (parityMatrix n a x)) f =
        Cslib.BitString.fourierCoeff f (e a) := by
    intro a
    rw [innerX, unifExpect, Cslib.BitString.fourierCoeff_eq_sum]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [signReal_parityMatrix, mul_comm]
    rfl
  have hparseval : ∑ a : Fin n → Bool, innerX (fun x => signReal (parityMatrix n a x)) f ^ 2 =
      l2Norm f ^ 2 := by
    simp_rw [hinner]
    rw [Fintype.sum_equiv e _ (fun S => Cslib.BitString.fourierCoeff f S ^ 2) (fun _ => rfl)]
    rw [← Cslib.BitString.expect_sq_eq_sum_fourierCoeff_sq, l2Norm_sq, unifExpect,
      Finset.expect_eq_sum_div_card]
    simp only [Finset.card_univ]
  set bad := Finset.univ.filter fun a : Fin n → Bool =>
    (2 : ℝ) ^ (-r_ext) * l1Norm f ≤ |innerX (fun x => signReal (parityMatrix n a x)) f|
  have hthresh_pos : 0 < (2 : ℝ) ^ (-r_ext) * l1Norm f :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hpos
  have hmarkov : (bad.card : ℝ) * ((2 : ℝ) ^ (-r_ext) * l1Norm f) ^ 2 ≤ l2Norm f ^ 2 := by
    calc (bad.card : ℝ) * ((2 : ℝ) ^ (-r_ext) * l1Norm f) ^ 2
        = ∑ _a ∈ bad, ((2 : ℝ) ^ (-r_ext) * l1Norm f) ^ 2 := by simp
      _ ≤ ∑ a ∈ bad, innerX (fun x => signReal (parityMatrix n a x)) f ^ 2 := by
          refine Finset.sum_le_sum fun a ha => ?_
          rw [← sq_abs (innerX _ f)]
          have habs : 0 ≤ |innerX (fun x => signReal (parityMatrix n a x)) f| := abs_nonneg _
          exact sq_le_sq' (by linarith) (Finset.mem_filter.mp ha).2
      _ ≤ ∑ a : Fin n → Bool, innerX (fun x => signReal (parityMatrix n a x)) f ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ = l2Norm f ^ 2 := hparseval
  have hl2sq : l2Norm f ^ 2 ≤ ((2 : ℝ) ^ ell_ext * l1Norm f) ^ 2 :=
    sq_le_sq' (by linarith [l2Norm_nonneg f]) hl2
  have hcard_le : (bad.card : ℝ) ≤ (2 : ℝ) ^ (2 * ell_ext + 2 * r_ext) := by
    have h1 : (bad.card : ℝ) * ((2 : ℝ) ^ (-r_ext) * l1Norm f) ^ 2 ≤
        ((2 : ℝ) ^ ell_ext * l1Norm f) ^ 2 := hmarkov.trans hl2sq
    have hl1sq : 0 < l1Norm f ^ 2 := sq_pos_of_pos hpos
    have h2 : (bad.card : ℝ) * ((2 : ℝ) ^ (-r_ext)) ^ 2 ≤ ((2 : ℝ) ^ ell_ext) ^ 2 := by
      have h1' : ((bad.card : ℝ) * ((2 : ℝ) ^ (-r_ext)) ^ 2) * l1Norm f ^ 2 ≤
          (((2 : ℝ) ^ ell_ext) ^ 2) * l1Norm f ^ 2 := by
        simpa [mul_pow, mul_assoc] using h1
      exact le_of_mul_le_mul_right h1' hl1sq
    have hrpos : 0 < ((2 : ℝ) ^ (-r_ext)) ^ 2 :=
      sq_pos_of_pos (Real.rpow_pos_of_pos (by norm_num) _)
    rw [← le_div_iff₀ hrpos] at h2
    refine h2.trans (le_of_eq ?_)
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ell_ext) 2, ← Real.rpow_natCast ((2 : ℝ) ^ (-r_ext)) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    congr 1
    push_cast
    ring
  rw [unifProb_eq_card_div]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  calc (bad.card : ℝ) / (2 : ℝ) ^ n
      ≤ (2 : ℝ) ^ (2 * ell_ext + 2 * r_ext) / (2 : ℝ) ^ (n : ℝ) := by
        rw [Real.rpow_natCast]
        exact div_le_div_of_nonneg_right hcard_le (le_of_lt h2n)
    _ = (2 : ℝ) ^ (2 * ell_ext + 2 * r_ext - (n : ℝ)) :=
        (Real.rpow_sub (by norm_num : (0 : ℝ) < 2) _ _).symm
    _ ≤ (2 : ℝ) ^ (-k_ext) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-! ### `q`-Pass Ordered Branching Program for Learning -/

/-- A `q`-pass ordered branching program for learning
over input alphabet `A`, concept space `X`, pass length `T`, and per-layer vertex set `V`
(so its width is `Fintype.card V`). Transitions are specified layer by layer for each pass `p`
and layer `i`, with `V_0^{(p+1)} = V_T^{(p)}`, and final vertices carry an output in `X`. -/
@[ext]
structure LearningBP (q T : ℕ) (V A X : Type*) where
  /-- Initial vertex `v₀` at layer `0` of pass `0`. -/
  start : V
  /-- Deterministic edge transition from layer `i` to `i + 1` of pass `p` on `(a, b)`. -/
  step : Fin q → Fin T → V → A → ℤˣ → V
  /-- Output guess `x̃(v) ∈ X` assigned to each final-layer vertex `v ∈ V_T^{(q)}`. -/
  output : V → X

namespace LearningBP

variable {q T : ℕ} {V A X : Type*}

/-- Run pass `p` of `B` starting from vertex `v` at layer `0` for `k` steps (`k ≤ T`). -/
def runPassPrefix (B : LearningBP q T V A X) (M : A → X → ℤˣ)
    (x : X) (a : Fin T → A) (p : Fin q) (v : V) : (k : ℕ) → k ≤ T → V
  | 0, _ => v
  | k + 1, hk =>
    let u := B.runPassPrefix M x a p v k (Nat.le_of_succ_le hk)
    let idx : Fin T := ⟨k, hk⟩
    B.step p idx u (a idx) (M (a idx) x)

@[simp]
theorem runPassPrefix_zero (B : LearningBP q T V A X) (M : A → X → ℤˣ)
    (x : X) (a : Fin T → A) (p : Fin q) (v : V) (h0 : 0 ≤ T) :
    B.runPassPrefix M x a p v 0 h0 = v := by
  rfl

@[simp]
theorem runPassPrefix_succ (B : LearningBP q T V A X) (M : A → X → ℤˣ)
    (x : X) (a : Fin T → A) (p : Fin q) (v : V) (k : ℕ) (hk : k + 1 ≤ T) :
    B.runPassPrefix M x a p v (k + 1) hk =
      B.step p ⟨k, hk⟩ (B.runPassPrefix M x a p v k (Nat.le_of_succ_le hk))
        (a ⟨k, hk⟩) (M (a ⟨k, hk⟩) x) := by
  rfl

/-- Run pass `p` of `B` starting from layer `i` at vertex `v` for `d` steps (`i + d ≤ T`). -/
def runPassSlice (B : LearningBP q T V A X) (M : A → X → ℤˣ)
    (x : X) (a : Fin T → A) (p : Fin q) (v : V) (i : ℕ) : (d : ℕ) → i + d ≤ T → V
  | 0, _ => v
  | d + 1, hd =>
    let u := B.runPassSlice M x a p v i d (by omega)
    let idx : Fin T := ⟨i + d, by omega⟩
    B.step p idx u (a idx) (M (a idx) x)

theorem runPassSlice_zero (B : LearningBP q T V A X) (M : A → X → ℤˣ)
    (x : X) (a : Fin T → A) (p : Fin q) (v : V) (i : ℕ) (hi : i + 0 ≤ T) :
    B.runPassSlice M x a p v i 0 hi = v := by
  rfl

theorem runPassSlice_succ (B : LearningBP q T V A X) (M : A → X → ℤˣ)
    (x : X) (a : Fin T → A) (p : Fin q) (v : V) (i d : ℕ) (hd : i + (d + 1) ≤ T) :
    B.runPassSlice M x a p v i (d + 1) hd =
      B.step p ⟨i + d, by omega⟩ (B.runPassSlice M x a p v i d (by omega))
        (a ⟨i + d, by omega⟩) (M (a ⟨i + d, by omega⟩) x) := by
  rfl

theorem runPassSlice_zero_start (B : LearningBP q T V A X) (M : A → X → ℤˣ)
    (x : X) (a : Fin T → A) (p : Fin q) (v : V) (k : ℕ) (hk : k ≤ T) :
    B.runPassSlice M x a p v 0 k (by simpa using hk) = B.runPassPrefix M x a p v k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [runPassSlice, runPassPrefix, zero_add]
    rw [ih (Nat.le_of_succ_le hk)]

theorem runPassPrefix_add (B : LearningBP q T V A X) (M : A → X → ℤˣ)
    (x : X) (a : Fin T → A) (p : Fin q) (v : V) (i d : ℕ) (hid : i + d ≤ T) :
    B.runPassPrefix M x a p v (i + d) hid =
      B.runPassSlice M x a p (B.runPassPrefix M x a p v i (by omega)) i d hid := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [runPassSlice]
    rw [← ih (by omega)]
    rfl

/-- Vertex reached at the end of pass `p` starting from vertex `v`. -/
def runPass (B : LearningBP q T V A X) (M : A → X → ℤˣ)
    (x : X) (a : Fin T → A) (p : Fin q) (v : V) : V :=
  B.runPassPrefix M x a p v T le_rfl

theorem runPass_eq_runPassPrefix (B : LearningBP q T V A X) (M : A → X → ℤˣ)
    (x : X) (a : Fin T → A) (p : Fin q) (v : V) :
    B.runPass M x a p v = B.runPassPrefix M x a p v T le_rfl := by
  rfl

/-- Vertex reached after completing the first `k` passes (`k ≤ q`) starting from `B.start`. -/
def runPasses (B : LearningBP q T V A X) (M : A → X → ℤˣ)
    (x : X) (a : Fin T → A) : (k : ℕ) → k ≤ q → V
  | 0, _ => B.start
  | k + 1, hk => B.runPass M x a ⟨k, hk⟩ (B.runPasses M x a k (Nat.le_of_succ_le hk))

@[simp]
theorem runPasses_zero (B : LearningBP q T V A X) (M : A → X → ℤˣ)
    (x : X) (a : Fin T → A) (h0 : 0 ≤ q) :
    B.runPasses M x a 0 h0 = B.start := by
  rfl

@[simp]
theorem runPasses_succ (B : LearningBP q T V A X) (M : A → X → ℤˣ)
    (x : X) (a : Fin T → A) (k : ℕ) (hk : k + 1 ≤ q) :
    B.runPasses M x a (k + 1) hk =
      B.runPass M x a ⟨k, hk⟩ (B.runPasses M x a k (Nat.le_of_succ_le hk)) := by
  rfl

/-- Final vertex `v ∈ V_T^{(q)}` reached by `B` on `(x, a)` . -/
def finalVertex (B : LearningBP q T V A X) (M : A → X → ℤˣ) (x : X) (a : Fin T → A) : V :=
  B.runPasses M x a q le_rfl

theorem finalVertex_eq (B : LearningBP q T V A X) (M : A → X → ℤˣ) (x : X) (a : Fin T → A) :
    B.finalVertex M x a = B.runPasses M x a q le_rfl := by
  rfl

/-- Output `x̃(v) ∈ X` of `B` on `(x, a)` . -/
def eval (B : LearningBP q T V A X) (M : A → X → ℤˣ) (x : X) (a : Fin T → A) : X :=
  B.output (B.finalVertex M x a)

theorem eval_eq (B : LearningBP q T V A X) (M : A → X → ℤˣ) (x : X) (a : Fin T → A) :
    B.eval M x a = B.output (B.finalVertex M x a) := by
  rfl

/-- Success probability of `B` on learning matrix `M`. -/
noncomputable def successProb [Fintype A] [Fintype X]
    (B : LearningBP q T V A X) (M : A → X → ℤˣ) : ℝ :=
  unifProb (fun p : X × (Fin T → A) => B.eval M p.1 p.2 = p.1)

theorem successProb_eq [Fintype A] [Fintype X] (B : LearningBP q T V A X) (M : A → X → ℤˣ) :
    B.successProb M = unifProb (fun p : X × (Fin T → A) => B.eval M p.1 p.2 = p.1) := by
  rfl

/-- View a 1-pass `LearningBP` with a boolean readout as a `Cslib.BranchingPrograms.ReadOnceProgram`
over the sample alphabet `A × ℤˣ`. -/
@[expose] def toReadOnceProgram (B : LearningBP 1 T V A X) (readout : X → Bool) :
    Cslib.BranchingPrograms.ReadOnceProgram T V (A × ℤˣ) where
  start := B.start
  step i v ab := B.step ⟨0, Nat.zero_lt_one⟩ i v ab.1 ab.2
  accept v := readout (B.output v)

theorem finalState_toReadOnceProgram (B : LearningBP 1 T V A X) (M : A → X → ℤˣ)
    (readout : X → Bool) (x : X) (a : Fin T → A) :
    (B.toReadOnceProgram readout).finalState (fun i => (a i, M (a i) x)) =
      B.finalVertex M x a := by
  have hfold : ∀ (k : ℕ) (hk : k ≤ T),
      Fin.foldl k (fun s i => B.step ⟨0, Nat.zero_lt_one⟩ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ s
        (a ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) (M (a ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) x))
        B.start = B.runPassPrefix M x a ⟨0, Nat.zero_lt_one⟩ B.start k hk := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Fin.foldl_succ_last, runPassPrefix_succ]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hk)]
  simpa [toReadOnceProgram, Cslib.BranchingPrograms.ReadOnceProgram.finalState,
    finalVertex, runPasses, runPass] using hfold T le_rfl

theorem eval_toReadOnceProgram (B : LearningBP 1 T V A X) (M : A → X → ℤˣ)
    (readout : X → Bool) (x : X) (a : Fin T → A) :
    (B.toReadOnceProgram readout).eval (fun i => (a i, M (a i) x)) =
      readout (B.eval M x a) := by
  rw [Cslib.BranchingPrograms.ReadOnceProgram.eval, finalState_toReadOnceProgram]
  rfl

/-- Success probability bound from an `L_∞`-flat good event: if `G` fails with probability at most
`δ` and every reachable
final vertex conditioned on `G` has posterior `‖ℙ_{x | (v₀ ⇝ v) ∧ G}‖_∞ ≤ M_inf` (`0 ≤ M_inf`),
then `B.successProb M ≤ δ + M_inf`. -/
theorem successProb_le_of_goodEvent [Finite V] [Fintype A] [Fintype X]
    [Nonempty A] [Nonempty X]
    (B : LearningBP q T V A X) (M : A → X → ℤˣ)
    {G : X × (Fin T → A) → Prop} {δ M_inf : ℝ}
    (hM_nonneg : 0 ≤ M_inf)
    (hG : unifProb (fun p => ¬ G p) ≤ δ)
    (hflat : ∀ v : V,
      0 < unifProb (fun p : X × (Fin T → A) => B.finalVertex M p.1 p.2 = v ∧ G p) →
      linfNorm (condDistX (fun p : X × (Fin T → A) => B.finalVertex M p.1 p.2 = v ∧ G p)) ≤
        M_inf) :
    B.successProb M ≤ δ + M_inf := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hsplit : B.successProb M ≤
      unifProb (fun p : X × (Fin T → A) => ¬ G p) +
      unifProb (fun p : X × (Fin T → A) => B.eval M p.1 p.2 = p.1 ∧ G p) := by
    refine (unifProb_mono fun p hp => ?_).trans (unifProb_or_le _ _)
    by_cases hGp : G p
    · exact Or.inr ⟨hp, hGp⟩
    · exact Or.inl hGp
  have hgood : unifProb (fun p : X × (Fin T → A) => B.eval M p.1 p.2 = p.1 ∧ G p) ≤ M_inf := by
    have hpart : unifProb (fun p : X × (Fin T → A) => B.eval M p.1 p.2 = p.1 ∧ G p) =
        ∑ v : V, unifProb (fun p : X × (Fin T → A) =>
          p.1 = B.output v ∧ (B.finalVertex M p.1 p.2 = v ∧ G p)) := by
      rw [← unifProb_sum_disjoint Finset.univ]
      · refine unifProb_congr fun p => ?_
        constructor
        · rintro ⟨heval, hGp⟩
          exact ⟨B.finalVertex M p.1 p.2, Finset.mem_univ _, heval.symm, rfl, hGp⟩
        · rintro ⟨v, _, h1, hv, hGp⟩
          exact ⟨by rw [eval, hv, h1], hGp⟩
      · intro v₁ _ v₂ _ hne p ⟨⟨_, hv₁, _⟩, ⟨_, hv₂, _⟩⟩
        exact hne (hv₁.symm.trans hv₂)
    rw [hpart]
    calc (∑ v : V, unifProb (fun p : X × (Fin T → A) =>
            p.1 = B.output v ∧ (B.finalVertex M p.1 p.2 = v ∧ G p)))
        = ∑ v : V, condDistX (fun p : X × (Fin T → A) => B.finalVertex M p.1 p.2 = v ∧ G p)
            (B.output v) *
          unifProb (fun p : X × (Fin T → A) => B.finalVertex M p.1 p.2 = v ∧ G p) := by
          refine Finset.sum_congr rfl fun v _ => (condDistX_mul_prob _ _).symm
      _ ≤ ∑ v : V, M_inf *
          unifProb (fun p : X × (Fin T → A) => B.finalVertex M p.1 p.2 = v ∧ G p) := by
          refine Finset.sum_le_sum fun v _ => ?_
          by_cases hv : 0 < unifProb (fun p : X × (Fin T → A) =>
              B.finalVertex M p.1 p.2 = v ∧ G p)
          · exact mul_le_mul_of_nonneg_right ((le_linfNorm _ _).trans (hflat v hv)) (le_of_lt hv)
          · have hv0 : unifProb (fun p : X × (Fin T → A) =>
                B.finalVertex M p.1 p.2 = v ∧ G p) = 0 :=
              le_antisymm (not_lt.mp hv) (unifProb_nonneg _)
            simp [hv0]
      _ = M_inf * ∑ v : V,
          unifProb (fun p : X × (Fin T → A) => B.finalVertex M p.1 p.2 = v ∧ G p) :=
          (Finset.mul_sum _ _ _).symm
      _ = M_inf * unifProb G := by
          congr 1
          rw [← unifProb_sum_disjoint Finset.univ]
          · exact unifProb_congr fun p =>
              ⟨fun ⟨_, _, _, hGp⟩ => hGp,
               fun hGp => ⟨B.finalVertex M p.1 p.2, Finset.mem_univ _, rfl, hGp⟩⟩
          · intro v₁ _ v₂ _ hne p ⟨⟨hv₁, _⟩, ⟨hv₂, _⟩⟩
            exact hne (hv₁.symm.trans hv₂)
      _ ≤ M_inf * 1 := mul_le_mul_of_nonneg_left (unifProb_le_one G) hM_nonneg
      _ = M_inf := mul_one M_inf
  linarith

end LearningBP

end CslibFrontier.MachineLearning
