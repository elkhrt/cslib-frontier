/-
Copyright (c) 2026 Cslib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib Contributors
-/

module

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-!
# Abstract Fine-Grained Reductions and Conditional Lower Bounds

This module develops a model-independent framework for fine-grained complexity theory,
parameterized by an abstract time-bounded computation model `CompModel`.

## Main definitions

* `CslibFrontier.Complexity.CompModel`: an abstract model of time-bounded decision and
  function computation supporting monotonicity, identity, and composition.
* `CslibFrontier.Complexity.DecidableInBigO`, `CslibFrontier.Complexity.ComputableInBigO`:
  asymptotic `O(·)` decision and computation time bounds in a computation model.
* `CslibFrontier.Complexity.FineGrainedReduction`: a fine-grained `(tP, tQ)`-reduction
  transferring polynomial/exponential speedups `O(tQ^(1-ε))` to `O(tP^(1-δ))`.
* Canonical fine-grained problems and conjectures: `KSAT` / `SETH`, `OV` / `OVConjecture`,
  `ThreeSUM` / `ThreeSUMConjecture`, and `apspDistances` / `APSPConjecture`.
* `CslibFrontier.Complexity.satToOV`: the split-and-list reduction from `k`-SAT to
  Orthogonal Vectors.

## Main results

* `CslibFrontier.Complexity.FineGrainedReduction.id` and
  `CslibFrontier.Complexity.FineGrainedReduction.comp`: fine-grained reductions are reflexive
  and transitive.
* `CslibFrontier.Complexity.FineGrainedReduction.transfer` and
  `CslibFrontier.Complexity.FineGrainedReduction.conditional_lower_bound`: algorithmic speedup
  and conditional lower bound transfer along fine-grained reductions.
* `CslibFrontier.Complexity.isKCNF_clauses_length_le`: a `k`-CNF formula on `n` variables
  with distinct clauses has at most `(2n + 1)^k` clauses.
* `CslibFrontier.Complexity.satToOV_correct` and
  `CslibFrontier.Complexity.ovConjecture_of_seth`: correctness of the split-and-list
  reduction and conditional hardness of Orthogonal Vectors under SETH.
-/

@[expose] public section

namespace CslibFrontier.Complexity

/-! ### Abstract Computation Model and Big-O Time Bounds -/

/-- An abstract model of computation supporting time-bounded decision and function
computation, monotonicity of time bounds, constant-time identity, and composition. -/
structure CompModel where
  /-- `DecidableIn P t` means there is an algorithm deciding `P` in time at most `t x`. -/
  DecidableIn : {I : Type} → (I → Prop) → (I → ℕ) → Prop
  /-- `ComputableIn f t` means there is an algorithm computing `f` in time at most `t x`. -/
  ComputableIn : {I J : Type} → (I → J) → (I → ℕ) → Prop
  /-- Time-bound monotonicity for decision algorithms. -/
  decidableIn_mono : ∀ {I : Type} {P : I → Prop} {t₁ t₂ : I → ℕ},
    DecidableIn P t₁ → (∀ x, t₁ x ≤ t₂ x) → DecidableIn P t₂
  /-- Time-bound monotonicity for function computation. -/
  computableIn_mono : ∀ {I J : Type} {f : I → J} {t₁ t₂ : I → ℕ},
    ComputableIn f t₁ → (∀ x, t₁ x ≤ t₂ x) → ComputableIn f t₂
  /-- The identity function is computable in constant time. -/
  id_computable : ∀ {I : Type}, ∃ C : ℕ, 0 < C ∧ ComputableIn (id : I → I) (fun _ => C)
  /-- Composition of a reduction `f` with a decision algorithm for `Q`. -/
  comp_decidable : ∀ {I J : Type} {P : I → Prop} {Q : J → Prop} {f : I → J}
    {t_f : I → ℕ} {t_Q : J → ℕ},
    (∀ x, P x ↔ Q (f x)) →
    ComputableIn f t_f →
    DecidableIn Q t_Q →
    ∃ C : ℕ, 0 < C ∧ DecidableIn P (fun x => C * (t_f x + t_Q (f x) + 1))
  /-- Composition of two computable functions `f` and `g`. -/
  comp_computable : ∀ {I J K : Type} {f : I → J} {g : J → K}
    {t_f : I → ℕ} {t_g : J → ℕ},
    ComputableIn f t_f →
    ComputableIn g t_g →
    ∃ C : ℕ, 0 < C ∧ ComputableIn (g ∘ f) (fun x => C * (t_f x + t_g (f x) + 1))

/-- A problem `P` is decidable in time `O(bound)` in model `M`. -/
def DecidableInBigO (M : CompModel) {I : Type} (P : I → Prop) (bound : I → ℝ) : Prop :=
  ∃ (C : ℕ) (t : I → ℕ), 0 < C ∧ M.DecidableIn P t ∧
    ∀ x, (t x : ℝ) ≤ C * bound x + C

/-- A function `f` is computable in time `O(bound)` in model `M`. -/
def ComputableInBigO (M : CompModel) {I J : Type} (f : I → J) (bound : I → ℝ) : Prop :=
  ∃ (C : ℕ) (t : I → ℕ), 0 < C ∧ M.ComputableIn f t ∧
    ∀ x, (t x : ℝ) ≤ C * bound x + C

/-- Monotonicity for `DecidableInBigO`: if `P` is decidable in `O(f)` and `0 ≤ g`
with `f ≤ C₀ * g + C₀`, then `P` is decidable in `O(g)`. -/
theorem DecidableInBigO.mono {M : CompModel} {I : Type} {P : I → Prop} {f g : I → ℝ}
    (hf : DecidableInBigO M P f) (C₀ : ℕ) (hC₀ : 0 < C₀)
    (hg : ∀ x, 0 ≤ g x) (hfg : ∀ x, f x ≤ C₀ * g x + C₀) :
    DecidableInBigO M P g := by
  obtain ⟨C, t, hC, ht, hbound⟩ := hf
  refine ⟨C * C₀ + C, t, by positivity, ht, fun x => ?_⟩
  have h1 := hbound x
  have h2 := hfg x
  have h3 := hg x
  have hC_nonneg : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  push_cast
  nlinarith

/-- Monotonicity for `ComputableInBigO`: if `f` is computable in `O(b₁)` and `0 ≤ b₂`
with `b₁ ≤ C₀ * b₂ + C₀`, then `f` is computable in `O(b₂)`. -/
theorem ComputableInBigO.mono {M : CompModel} {I J : Type} {f : I → J} {b₁ b₂ : I → ℝ}
    (hf : ComputableInBigO M f b₁) (C₀ : ℕ) (hC₀ : 0 < C₀)
    (hb₂ : ∀ x, 0 ≤ b₂ x) (hb : ∀ x, b₁ x ≤ C₀ * b₂ x + C₀) :
    ComputableInBigO M f b₂ := by
  obtain ⟨C, t, hC, ht, hbound⟩ := hf
  refine ⟨C * C₀ + C, t, by positivity, ht, fun x => ?_⟩
  have h1 := hbound x
  have h2 := hb x
  have h3 := hb₂ x
  have hC_nonneg : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  push_cast
  nlinarith

/-- Composing a `ComputableInBigO` reduction with a `DecidableInBigO` decider yields a
`DecidableInBigO` decider bounded by the sum of their time bounds. -/
theorem DecidableInBigO.of_comp {M : CompModel} {I J : Type} {P : I → Prop} {Q : J → Prop}
    {f : I → J} {b_f : I → ℝ} {b_Q : J → ℝ}
    (hcorr : ∀ x, P x ↔ Q (f x))
    (hf : ComputableInBigO M f b_f) (hQ : DecidableInBigO M Q b_Q)
    (hbf : ∀ x, 0 ≤ b_f x) (hbQ : ∀ y, 0 ≤ b_Q y) :
    DecidableInBigO M P (fun x => b_f x + b_Q (f x)) := by
  obtain ⟨C₁, t_f, hC₁, ht_f, hbound_f⟩ := hf
  obtain ⟨C₂, t_Q, hC₂, ht_Q, hbound_Q⟩ := hQ
  obtain ⟨C₃, hC₃, hdec⟩ := M.comp_decidable hcorr ht_f ht_Q
  refine ⟨C₃ * (C₁ + C₂ + 1), fun x => C₃ * (t_f x + t_Q (f x) + 1), by positivity, hdec, ?_⟩
  intro x
  have h1 := hbound_f x
  have h2 := hbound_Q (f x)
  have h3 := hbf x
  have h4 := hbQ (f x)
  have hC1 : (0 : ℝ) ≤ C₁ := Nat.cast_nonneg C₁
  have hC2 : (0 : ℝ) ≤ C₂ := Nat.cast_nonneg C₂
  have hC3 : (0 : ℝ) ≤ C₃ := Nat.cast_nonneg C₃
  have hsum : (t_f x : ℝ) + (t_Q (f x) : ℝ) + 1 ≤
      ((C₁ : ℝ) + C₂ + 1) * (b_f x + b_Q (f x)) + ((C₁ : ℝ) + C₂ + 1) := by
    nlinarith
  push_cast
  have hmul := mul_le_mul_of_nonneg_left hsum hC3
  linarith

/-- Composing two `ComputableInBigO` functions yields a `ComputableInBigO` function bounded
by the sum of their time bounds. -/
theorem ComputableInBigO.comp {M : CompModel} {I J K : Type} {f : I → J} {g : J → K}
    {b_f : I → ℝ} {b_g : J → ℝ}
    (hg : ComputableInBigO M g b_g) (hf : ComputableInBigO M f b_f)
    (hbf : ∀ x, 0 ≤ b_f x) (hbg : ∀ y, 0 ≤ b_g y) :
    ComputableInBigO M (g ∘ f) (fun x => b_f x + b_g (f x)) := by
  obtain ⟨C₁, t_f, hC₁, ht_f, hbound_f⟩ := hf
  obtain ⟨C₂, t_g, hC₂, ht_g, hbound_g⟩ := hg
  obtain ⟨C₃, hC₃, hcomp⟩ := M.comp_computable ht_f ht_g
  refine ⟨C₃ * (C₁ + C₂ + 1), fun x => C₃ * (t_f x + t_g (f x) + 1), by positivity, hcomp, ?_⟩
  intro x
  have h1 := hbound_f x
  have h2 := hbound_g (f x)
  have h3 := hbf x
  have h4 := hbg (f x)
  have hC1 : (0 : ℝ) ≤ C₁ := Nat.cast_nonneg C₁
  have hC2 : (0 : ℝ) ≤ C₂ := Nat.cast_nonneg C₂
  have hC3 : (0 : ℝ) ≤ C₃ := Nat.cast_nonneg C₃
  have hsum : (t_f x : ℝ) + (t_g (f x) : ℝ) + 1 ≤
      ((C₁ : ℝ) + C₂ + 1) * (b_f x + b_g (f x)) + ((C₁ : ℝ) + C₂ + 1) := by
    nlinarith
  push_cast
  have hmul := mul_le_mul_of_nonneg_left hsum hC3
  linarith

/-! ### Real-Power and Exponential Domination Lemmas -/

/-- Real-power monotonicity when `1 ≤ u` and `δ' ≤ γ`: `u ^ (1 - γ) ≤ u ^ (1 - δ')`. -/
theorem rpow_one_sub_le_of_one_le {u γ δ' : ℝ} (hu : 1 ≤ u) (hγδ : δ' ≤ γ) :
    u ^ (1 - γ) ≤ u ^ (1 - δ') := by
  apply Real.rpow_le_rpow_of_exponent_le hu
  linarith

/-- Any polynomial `(n : ℝ) ^ d` is dominated by `C * 2 ^ (a * n)` for every `a > 0`. -/
theorem nat_pow_le_const_mul_two_rpow (d : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n : ℝ) ^ d ≤ C * (2 : ℝ) ^ (a * (n : ℝ)) := by
  induction d generalizing a with
  | zero =>
    refine ⟨1, one_pos, fun n => ?_⟩
    simp only [pow_zero, one_mul]
    exact Real.one_le_rpow (by norm_num) (by positivity)
  | succ d ih =>
    obtain ⟨C₁, hC₁, h₁⟩ := ih (half_pos ha)
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set C₂ := ((a / 2) * Real.log 2)⁻¹
    have hC₂ : 0 < C₂ := by positivity
    refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun n => ?_⟩
    have h₂ : (n : ℝ) ≤ C₂ * (2 : ℝ) ^ ((a / 2) * (n : ℝ)) := by
      have hexp : Real.log 2 * ((a / 2) * (n : ℝ)) + 1 ≤ (2 : ℝ) ^ ((a / 2) * (n : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
        exact Real.add_one_le_exp _
      have hmul : (a / 2) * Real.log 2 * (n : ℝ) ≤ (2 : ℝ) ^ ((a / 2) * (n : ℝ)) := by linarith
      calc (n : ℝ) = C₂ * ((a / 2) * Real.log 2 * (n : ℝ)) := by
            rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
        _ ≤ C₂ * (2 : ℝ) ^ ((a / 2) * (n : ℝ)) := mul_le_mul_of_nonneg_left hmul hC₂.le
    calc (n : ℝ) ^ (d + 1) = (n : ℝ) ^ d * (n : ℝ) := pow_succ _ _
      _ ≤ (C₁ * (2 : ℝ) ^ ((a / 2) * (n : ℝ))) * (C₂ * (2 : ℝ) ^ ((a / 2) * (n : ℝ))) :=
          mul_le_mul (h₁ n) h₂ (by positivity) (by positivity)
      _ = (C₁ * C₂) * ((2 : ℝ) ^ ((a / 2) * (n : ℝ)) * (2 : ℝ) ^ ((a / 2) * (n : ℝ))) := by ring
      _ = (C₁ * C₂) * (2 : ℝ) ^ (a * (n : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]; ring_nf

/-! ### Fine-Grained Reductions -/

/-- A fine-grained reduction from `(P, tP)` to `(Q, tQ)` in computation model `M`:
1. `reduce` maps instances of `P` to instances of `Q` preserving membership;
2. for every `ε > 0` there is `δ > 0` with `tQ(sizeQ (reduce x))^(1 - ε) = O(tP(sizeP x)^(1 - δ))`;
3. `reduce` runs in time `O(tP(sizeP x)^(1 - γ))` for some `γ > 0`. -/
structure FineGrainedReduction (M : CompModel)
    {I J : Type} (P : I → Prop) (Q : J → Prop)
    (sizeP : I → ℕ) (sizeQ : J → ℕ)
    (tP tQ : ℕ → ℝ) where
  /-- The reduction map transforming instances of `P` into instances of `Q`. -/
  reduce : I → J
  /-- Correctness of the reduction. -/
  correct : ∀ x : I, P x ↔ Q (reduce x)
  /-- Sub-exponent size transfer bound. -/
  size_bound : ∀ ε : ℝ, 0 < ε → ∃ (δ : ℝ) (C : ℕ), 0 < δ ∧ 0 < C ∧
    ∀ x : I, (tQ (sizeQ (reduce x))) ^ (1 - ε) ≤
      C * (tP (sizeP x)) ^ (1 - δ) + C
  /-- Sub-exponent running-time bound for computing `reduce`. -/
  time_bound : ∃ (γ : ℝ) (C : ℕ) (t_red : I → ℕ), 0 < γ ∧ 0 < C ∧
    M.ComputableIn reduce t_red ∧
    ∀ x : I, (t_red x : ℝ) ≤ C * (tP (sizeP x)) ^ (1 - γ) + C

/-- Reflexivity of fine-grained reductions: every problem `(P, tP)` with `1 ≤ tP` reduces
to itself. -/
def FineGrainedReduction.id (M : CompModel) {I : Type} (P : I → Prop)
    (sizeP : I → ℕ) (tP : ℕ → ℝ) (htP : ∀ n, 1 ≤ tP n) :
    FineGrainedReduction M P P sizeP sizeP tP tP where
  reduce := _root_.id
  correct := fun _ => Iff.rfl
  size_bound := fun ε hε => ⟨ε, 1, hε, Nat.one_pos, fun x => by
    simp only [_root_.id_eq, Nat.cast_one, one_mul]
    linarith⟩
  time_bound := by
    obtain ⟨C, hC, hid⟩ := M.id_computable (I := I)
    refine ⟨1, C, fun _ => C, one_pos, hC, hid, fun x => ?_⟩
    have h1 : (0 : ℝ) ≤ (tP (sizeP x)) ^ (1 - (1 : ℝ)) :=
      Real.rpow_nonneg (by linarith [htP (sizeP x)]) _
    nlinarith [Nat.cast_nonneg (α := ℝ) C]

/-- Transitivity of fine-grained reductions: if `(P, tP)` fine-grained reduces to `(Q, tQ)`
and `(Q, tQ)` fine-grained reduces to `(R, tR)` with `1 ≤ tP`, then `(P, tP)` fine-grained
reduces to `(R, tR)`. -/
def FineGrainedReduction.comp {M : CompModel}
    {I J K : Type} {P : I → Prop} {Q : J → Prop} {R : K → Prop}
    {sizeP : I → ℕ} {sizeQ : J → ℕ} {sizeR : K → ℕ}
    {tP tQ tR : ℕ → ℝ}
    (htP : ∀ n, 1 ≤ tP n)
    (r₁ : FineGrainedReduction M P Q sizeP sizeQ tP tQ)
    (r₂ : FineGrainedReduction M Q R sizeQ sizeR tQ tR) :
    FineGrainedReduction M P R sizeP sizeR tP tR where
  reduce := r₂.reduce ∘ r₁.reduce
  correct := fun x => (r₁.correct x).trans (r₂.correct (r₁.reduce x))
  size_bound := fun ε hε => by
    obtain ⟨δ₂, C₂, hδ₂, hC₂, h₂⟩ := r₂.size_bound ε hε
    obtain ⟨δ₁, C₁, hδ₁, hC₁, h₁⟩ := r₁.size_bound δ₂ hδ₂
    refine ⟨δ₁, C₂ * C₁ + C₂, hδ₁, by positivity, fun x => ?_⟩
    have hb₂ := h₂ (r₁.reduce x)
    have hb₁ := h₁ x
    have hnn : 0 ≤ (tP (sizeP x)) ^ (1 - δ₁) :=
      Real.rpow_nonneg (by linarith [htP (sizeP x)]) _
    have hC₂_nn : (0 : ℝ) ≤ C₂ := Nat.cast_nonneg C₂
    simp only [Function.comp_apply]
    push_cast
    nlinarith
  time_bound := by
    obtain ⟨γ₁, C₁, t₁, hγ₁, hC₁, hcomp₁, hb₁⟩ := r₁.time_bound
    obtain ⟨γ₂, C₂, t₂, hγ₂, hC₂, hcomp₂, hb₂⟩ := r₂.time_bound
    obtain ⟨δ₃, C₃, hδ₃, hC₃, hsz⟩ := r₁.size_bound γ₂ hγ₂
    obtain ⟨C_c, hC_c, hcomp⟩ := M.comp_computable hcomp₁ hcomp₂
    set γ := min γ₁ δ₃
    refine ⟨γ, C_c * (C₁ + C₂ * C₃ + C₂ + 1), fun x => C_c * (t₁ x + t₂ (r₁.reduce x) + 1),
      lt_min hγ₁ hδ₃, by positivity, hcomp, fun x => ?_⟩
    have hnn : 0 ≤ (tP (sizeP x)) ^ (1 - γ) :=
      Real.rpow_nonneg (by linarith [htP (sizeP x)]) _
    have hp₁ : (tP (sizeP x)) ^ (1 - γ₁) ≤ (tP (sizeP x)) ^ (1 - γ) :=
      rpow_one_sub_le_of_one_le (htP (sizeP x)) (min_le_left γ₁ δ₃)
    have hp₃ : (tP (sizeP x)) ^ (1 - δ₃) ≤ (tP (sizeP x)) ^ (1 - γ) :=
      rpow_one_sub_le_of_one_le (htP (sizeP x)) (min_le_right γ₁ δ₃)
    have ht₁' : (t₁ x : ℝ) ≤ C₁ * (tP (sizeP x)) ^ (1 - γ) + C₁ := by
      calc (t₁ x : ℝ) ≤ C₁ * (tP (sizeP x)) ^ (1 - γ₁) + C₁ := hb₁ x
        _ ≤ C₁ * (tP (sizeP x)) ^ (1 - γ) + C₁ := by gcongr
    have ht₂' : (t₂ (r₁.reduce x) : ℝ) ≤
        (C₂ : ℝ) * C₃ * (tP (sizeP x)) ^ (1 - γ) + (C₂ * C₃ + C₂) := by
      calc (t₂ (r₁.reduce x) : ℝ)
          ≤ C₂ * (tQ (sizeQ (r₁.reduce x))) ^ (1 - γ₂) + C₂ := hb₂ (r₁.reduce x)
        _ ≤ C₂ * (C₃ * (tP (sizeP x)) ^ (1 - δ₃) + C₃) + C₂ := by
            gcongr; exact hsz x
        _ ≤ C₂ * (C₃ * (tP (sizeP x)) ^ (1 - γ) + C₃) + C₂ := by gcongr
        _ = (C₂ : ℝ) * C₃ * (tP (sizeP x)) ^ (1 - γ) + (C₂ * C₃ + C₂) := by ring
    have hle : (C₁ + C₂ * C₃ : ℝ) ≤ C₁ + C₂ * C₃ + C₂ + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) C₂]
    have hmul : (C₁ + C₂ * C₃ : ℝ) * (tP (sizeP x)) ^ (1 - γ) ≤
        (C₁ + C₂ * C₃ + C₂ + 1) * (tP (sizeP x)) ^ (1 - γ) :=
      mul_le_mul_of_nonneg_right hle hnn
    push_cast
    calc (C_c : ℝ) * ((t₁ x : ℝ) + (t₂ (r₁.reduce x) : ℝ) + 1)
        ≤ C_c * ((C₁ * (tP (sizeP x)) ^ (1 - γ) + C₁) +
            ((C₂ : ℝ) * C₃ * (tP (sizeP x)) ^ (1 - γ) + (C₂ * C₃ + C₂)) + 1) := by gcongr
      _ = C_c * ((C₁ + C₂ * C₃) * (tP (sizeP x)) ^ (1 - γ) +
            (C₁ + C₂ * C₃ + C₂ + 1)) := by ring
      _ ≤ C_c * ((C₁ + C₂ * C₃ + C₂ + 1) * (tP (sizeP x)) ^ (1 - γ) +
            (C₁ + C₂ * C₃ + C₂ + 1)) := by gcongr
      _ = (C_c : ℝ) * (C₁ + C₂ * C₃ + C₂ + 1) * (tP (sizeP x)) ^ (1 - γ) +
            C_c * (C₁ + C₂ * C₃ + C₂ + 1) := by ring

/-- **Algorithmic speedup transfer**: if there is a fine-grained reduction from `(P, tP)` to
`(Q, tQ)` with `1 ≤ tP`, and `Q` has an `O(tQ^(1 - ε))`-time algorithm for some `ε > 0`,
then `P` has an `O(tP^(1 - δ'))`-time algorithm for some `δ' > 0`. -/
theorem FineGrainedReduction.transfer {M : CompModel}
    {I J : Type} {P : I → Prop} {Q : J → Prop}
    {sizeP : I → ℕ} {sizeQ : J → ℕ}
    {tP tQ : ℕ → ℝ}
    (htP : ∀ n, 1 ≤ tP n)
    (red : FineGrainedReduction M P Q sizeP sizeQ tP tQ)
    (hQ : ∃ ε : ℝ, 0 < ε ∧
      DecidableInBigO M Q (fun y => (tQ (sizeQ y)) ^ (1 - ε))) :
    ∃ δ' : ℝ, 0 < δ' ∧
      DecidableInBigO M P (fun x => (tP (sizeP x)) ^ (1 - δ')) := by
  rcases hQ with ⟨ε, hε, CQ, t_Q, hCQ_pos, hDecQ, htQ_bound⟩
  rcases red.time_bound with ⟨γ, C_red, t_red, hγ_pos, hC_red_pos, hComp_red, ht_red_bound⟩
  rcases red.size_bound ε hε with ⟨δ, C_size, hδ_pos, hC_size_pos, h_size_bound⟩
  rcases M.comp_decidable red.correct hComp_red hDecQ with ⟨C_comp, hC_comp_pos, hDecP⟩
  refine ⟨min γ δ, lt_min hγ_pos hδ_pos, C_comp * (C_red + CQ * C_size + CQ + 1), _, ?_,
    hDecP, ?_⟩
  · positivity
  · intro x
    have h_nonneg : 0 ≤ (tP (sizeP x)) ^ (1 - min γ δ) :=
      Real.rpow_nonneg (by linarith [htP (sizeP x)]) _
    have h1 : (tP (sizeP x)) ^ (1 - γ) ≤ (tP (sizeP x)) ^ (1 - min γ δ) :=
      rpow_one_sub_le_of_one_le (htP (sizeP x)) (min_le_left γ δ)
    have h2 : (tP (sizeP x)) ^ (1 - δ) ≤ (tP (sizeP x)) ^ (1 - min γ δ) :=
      rpow_one_sub_le_of_one_le (htP (sizeP x)) (min_le_right γ δ)
    have h3 : (t_red x : ℝ) ≤ C_red * (tP (sizeP x)) ^ (1 - min γ δ) + C_red := by
      calc (t_red x : ℝ)
          ≤ C_red * (tP (sizeP x)) ^ (1 - γ) + C_red := ht_red_bound x
        _ ≤ C_red * (tP (sizeP x)) ^ (1 - min γ δ) + C_red := by gcongr
    have h4 : (t_Q (red.reduce x) : ℝ) ≤
        (CQ : ℝ) * C_size * (tP (sizeP x)) ^ (1 - min γ δ) + (CQ * C_size + CQ) := by
      calc (t_Q (red.reduce x) : ℝ)
          ≤ CQ * (tQ (sizeQ (red.reduce x))) ^ (1 - ε) + CQ := htQ_bound (red.reduce x)
        _ ≤ CQ * (C_size * (tP (sizeP x)) ^ (1 - δ) + C_size) + CQ := by
            gcongr; exact h_size_bound x
        _ ≤ CQ * (C_size * (tP (sizeP x)) ^ (1 - min γ δ) + C_size) + CQ := by gcongr
        _ = (CQ : ℝ) * C_size * (tP (sizeP x)) ^ (1 - min γ δ) + (CQ * C_size + CQ) := by ring
    have h_le : (C_red + CQ * C_size : ℝ) ≤ C_red + CQ * C_size + CQ + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) CQ]
    have h_mul : (C_red + CQ * C_size : ℝ) * (tP (sizeP x)) ^ (1 - min γ δ) ≤
        (C_red + CQ * C_size + CQ + 1) * (tP (sizeP x)) ^ (1 - min γ δ) :=
      mul_le_mul_of_nonneg_right h_le h_nonneg
    push_cast
    calc (C_comp : ℝ) * ((t_red x : ℝ) + (t_Q (red.reduce x) : ℝ) + 1)
        ≤ C_comp * ((C_red * (tP (sizeP x)) ^ (1 - min γ δ) + C_red) +
            ((CQ : ℝ) * C_size * (tP (sizeP x)) ^ (1 - min γ δ) + (CQ * C_size + CQ)) + 1) := by
          gcongr
      _ = C_comp * ((C_red + CQ * C_size) * (tP (sizeP x)) ^ (1 - min γ δ) +
            (C_red + CQ * C_size + CQ + 1)) := by ring
      _ ≤ C_comp * ((C_red + CQ * C_size + CQ + 1) * (tP (sizeP x)) ^ (1 - min γ δ) +
            (C_red + CQ * C_size + CQ + 1)) := by gcongr
      _ = (C_comp : ℝ) * (C_red + CQ * C_size + CQ + 1) * (tP (sizeP x)) ^ (1 - min γ δ) +
            C_comp * (C_red + CQ * C_size + CQ + 1) := by ring

/-- **Conditional lower bound transfer**: contrapositive of `FineGrainedReduction.transfer`.
A lower bound for `(P, tP)` transfers to a conditional lower bound for `(Q, tQ)`. -/
theorem FineGrainedReduction.conditional_lower_bound {M : CompModel}
    {I J : Type} {P : I → Prop} {Q : J → Prop}
    {sizeP : I → ℕ} {sizeQ : J → ℕ}
    {tP tQ : ℕ → ℝ}
    (htP : ∀ n, 1 ≤ tP n)
    (red : FineGrainedReduction M P Q sizeP sizeQ tP tQ)
    (hP : ∀ δ' : ℝ, 0 < δ' →
      ¬ DecidableInBigO M P (fun x => (tP (sizeP x)) ^ (1 - δ'))) :
    ∀ ε : ℝ, 0 < ε →
      ¬ DecidableInBigO M Q (fun y => (tQ (sizeQ y)) ^ (1 - ε)) := by
  intro ε hε hQ
  obtain ⟨δ', hδ', hP'⟩ := red.transfer htP ⟨ε, hε, hQ⟩
  exact hP δ' hδ' hP'

/-! ### Canonical Fine-Grained Problems and Conjectures -/

/-- A Boolean literal: variable index and polarity (`true` = positive, `false` = negated). -/
structure Literal where
  /-- Variable index of the literal. -/
  var : ℕ
  /-- Polarity of the literal (`true` = unnegated, `false` = negated). -/
  pos : Bool
  deriving DecidableEq, Repr

/-- A clause is a disjunction of literals. -/
abbrev Clause := List Literal

/-- A CNF formula on `numVars` Boolean variables. -/
structure CNFFormula where
  /-- Number of Boolean variables. -/
  numVars : ℕ
  /-- List of clauses in the conjunction. -/
  clauses : List Clause
  deriving Repr

/-- Evaluate a literal under assignment `α : ℕ → Bool`. -/
def evalLiteral (α : ℕ → Bool) (l : Literal) : Bool :=
  if l.pos then α l.var else !(α l.var)

/-- Evaluate a clause under assignment `α`. -/
def evalClause (α : ℕ → Bool) (c : Clause) : Bool :=
  c.any (evalLiteral α)

/-- Evaluate a CNF formula under assignment `α`. -/
def evalCNF (α : ℕ → Bool) (φ : CNFFormula) : Bool :=
  φ.clauses.all (evalClause α)

/-- A CNF formula is a valid `k`-CNF formula if every clause has at most `k` literals,
all variable indices are `< φ.numVars`, and clauses are distinct. -/
def IsKCNF (k : ℕ) (φ : CNFFormula) : Prop :=
  (∀ c ∈ φ.clauses, c.length ≤ k) ∧
  (∀ c ∈ φ.clauses, ∀ l ∈ c, l.var < φ.numVars) ∧
  φ.clauses.Nodup

/-- Satisfiability of a `k`-CNF formula. -/
def KSAT (k : ℕ) (φ : {φ : CNFFormula // IsKCNF k φ}) : Prop :=
  ∃ α : ℕ → Bool, evalCNF α φ.1 = true

/-- **Strong Exponential Time Hypothesis (SETH)**: for every `δ > 0` there is `k ≥ 3` such
that `k`-SAT has no `O(2 ^ ((1 - δ) * n))`-time algorithm in model `M`. -/
def SETH (M : CompModel) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, 3 ≤ k ∧
    ¬ DecidableInBigO M (KSAT k) (fun φ => (2 : ℝ) ^ ((1 - δ) * (φ.1.numVars : ℝ)))

/-- An instance of Orthogonal Vectors: two lists of Boolean vectors of uniform dimension `dim`. -/
structure OVInstance where
  /-- Dimension `d` of each Boolean vector. -/
  dim : ℕ
  /-- First list `A` of Boolean vectors. -/
  left : List (List Bool)
  /-- Second list `B` of Boolean vectors. -/
  right : List (List Bool)
  /-- Every vector in `left` has length `dim`. -/
  left_len : ∀ v ∈ left, v.length = dim
  /-- Every vector in `right` has length `dim`. -/
  right_len : ∀ v ∈ right, v.length = dim

/-- Size parameter `n = max |A| |B|` of an Orthogonal Vectors instance. -/
def OVInstance.size (inst : OVInstance) : ℕ :=
  max inst.left.length inst.right.length

/-- Two Boolean vectors `a, b` are orthogonal if `a[i] ∧ b[i] = false` for all paired
coordinates `i`. -/
def AreOrthogonal (a b : List Bool) : Prop :=
  ∀ p ∈ a.zip b, !(p.1 && p.2) = true

/-- The Orthogonal Vectors problem: decide whether there exist `a ∈ A` and `b ∈ B` that
are orthogonal. -/
def OV (inst : OVInstance) : Prop :=
  ∃ a ∈ inst.left, ∃ b ∈ inst.right, AreOrthogonal a b

/-- **Orthogonal Vectors Conjecture**: Orthogonal Vectors has no `O(n ^ (2 - δ) * d ^ c)`-time
algorithm for any `δ, c > 0` in model `M`. -/
def OVConjecture (M : CompModel) : Prop :=
  ∀ δ c : ℝ, 0 < δ → 0 < c →
    ¬ DecidableInBigO M OV (fun inst =>
      (inst.size : ℝ) ^ (2 - δ) * (inst.dim : ℝ) ^ c)

/-- A directed graph with positive integer edge weights. -/
structure PosWeightedGraph where
  /-- Number of vertices in the graph. -/
  numNodes : ℕ
  /-- Directed edge weight function (`none` if no edge exists). -/
  weight : Fin numNodes → Fin numNodes → Option ℕ
  /-- All present edges have strictly positive weight. -/
  pos_weight : ∀ u v w, weight u v = some w → 0 < w

/-- Total weight of a vertex path in `G` (`none` if any consecutive pair has no edge). -/
def pathWeight (G : PosWeightedGraph) : List (Fin G.numNodes) → Option ℕ
  | [] => some 0
  | [_] => some 0
  | u :: v :: rest =>
    match G.weight u v, pathWeight G (v :: rest) with
    | some w, some r => some (w + r)
    | _, _ => none

/-- Shortest-path distance between `u` and `v` in `G` (as `WithTop ℕ`). -/
noncomputable def shortestDist (G : PosWeightedGraph) (u v : Fin G.numNodes) : WithTop ℕ :=
  ⨅ (p : {p : List (Fin G.numNodes) // p.head? = some u ∧ p.getLast? = some v}),
    match pathWeight G p.1 with
    | some d => (d : WithTop ℕ)
    | none => ⊤

/-- All-pairs shortest-path distance matrix of `G`. -/
noncomputable def apspDistances (G : PosWeightedGraph) : List (List (WithTop ℕ)) :=
  (List.finRange G.numNodes).map fun u =>
    (List.finRange G.numNodes).map fun v => shortestDist G u v

/-- **All-Pairs Shortest Paths (APSP) Conjecture**: computing `apspDistances` has no
`O(n ^ (3 - δ))`-time algorithm for any `δ > 0` in model `M`. -/
def APSPConjecture (M : CompModel) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ¬ ComputableInBigO M apspDistances (fun G => (G.numNodes : ℝ) ^ (3 - δ))

/-- The 3SUM problem: given a list `X` of integers, decide whether there exist `a, b, c ∈ X`
with `a + b + c = 0`. -/
def ThreeSUM (X : List ℤ) : Prop :=
  ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, a + b + c = 0

/-- **3SUM Conjecture**: 3SUM has no `O(n ^ (2 - δ))`-time algorithm for any `δ > 0`
in model `M`. -/
def ThreeSUMConjecture (M : CompModel) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ¬ DecidableInBigO M ThreeSUM (fun X => (X.length : ℝ) ^ (2 - δ))

/-! ### Split-and-List Reduction from `k`-SAT to Orthogonal Vectors -/

/-- All Boolean lists of length `k`, in canonical order (`2 ^ k` lists). -/
def allBoolLists : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allBoolLists k).map (false :: ·) ++ (allBoolLists k).map (true :: ·)

/-- `allBoolLists k` has length `2 ^ k`. -/
theorem allBoolLists_length (k : ℕ) : (allBoolLists k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [allBoolLists, List.length_append, List.length_map, ih]
    ring

/-- Every list in `allBoolLists k` has length `k`. -/
theorem mem_allBoolLists_length {k : ℕ} {v : List Bool} (hv : v ∈ allBoolLists k) :
    v.length = k := by
  induction k generalizing v with
  | zero =>
    simp only [allBoolLists, List.mem_singleton] at hv
    subst hv
    rfl
  | succ k ih =>
    simp only [allBoolLists, List.mem_append, List.mem_map] at hv
    rcases hv with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ <;> simp [ih hw]

/-- Every Boolean list of length `k` belongs to `allBoolLists k`. -/
theorem length_eq_imp_mem_allBoolLists {k : ℕ} {v : List Bool} (hv : v.length = k) :
    v ∈ allBoolLists k := by
  induction k generalizing v with
  | zero =>
    cases v with
    | nil => simp [allBoolLists]
    | cons _ _ => simp at hv
  | succ k ih =>
    cases v with
    | nil => simp at hv
    | cons b vs =>
      have hvs : vs ∈ allBoolLists k := ih (by simpa using hv)
      cases b
      · simp only [allBoolLists, List.mem_append, List.mem_map]
        exact Or.inl ⟨vs, hvs, rfl⟩
      · simp only [allBoolLists, List.mem_append, List.mem_map]
        exact Or.inr ⟨vs, hvs, rfl⟩

/-- Whether a half-assignment `α` on variables `< h` satisfies clause `c`. -/
def leftHalfSatisfies (h : ℕ) (α : List Bool) (c : Clause) : Bool :=
  c.any (fun l => decide (l.var < h) &&
    (if l.pos then α.getD l.var false else !(α.getD l.var false)))

/-- Whether a half-assignment `β` on variables `≥ h` satisfies clause `c`. -/
def rightHalfSatisfies (h : ℕ) (β : List Bool) (c : Clause) : Bool :=
  c.any (fun l => decide (h ≤ l.var) &&
    (if l.pos then β.getD (l.var - h) false else !(β.getD (l.var - h) false)))

/-- Combine two half-assignments `α` (for `< h`) and `β` (for `≥ h`) into `ℕ → Bool`. -/
def combineAssignments (h : ℕ) (α β : List Bool) (v : ℕ) : Bool :=
  if v < h then α.getD v false else β.getD (v - h) false

/-- The Orthogonal Vectors encoding of a left half-assignment `α`:
coordinate `i` is `false` iff `α` satisfies clause `i`. -/
def satLeftVector (h : ℕ) (clauses : List Clause) (α : List Bool) : List Bool :=
  clauses.map (fun c => !(leftHalfSatisfies h α c))

/-- The Orthogonal Vectors encoding of a right half-assignment `β`:
coordinate `i` is `false` iff `β` satisfies clause `i`. -/
def satRightVector (h : ℕ) (clauses : List Clause) (β : List Bool) : List Bool :=
  clauses.map (fun c => !(rightHalfSatisfies h β c))

/-- The split-and-list reduction from CNF satisfiability to Orthogonal Vectors. -/
def satToOV (φ : CNFFormula) : OVInstance where
  dim := φ.clauses.length
  left := (allBoolLists (φ.numVars / 2)).map (satLeftVector (φ.numVars / 2) φ.clauses)
  right := (allBoolLists (φ.numVars - φ.numVars / 2)).map
    (satRightVector (φ.numVars / 2) φ.clauses)
  left_len := by
    intro v hv
    simp only [List.mem_map] at hv
    obtain ⟨α, _, rfl⟩ := hv
    simp [satLeftVector]
  right_len := by
    intro v hv
    simp only [List.mem_map] at hv
    obtain ⟨β, _, rfl⟩ := hv
    simp [satRightVector]

/-- The size of `satToOV φ` is at most `2 * 2 ^ (n / 2)`. -/
theorem satToOV_size_le (φ : CNFFormula) :
    ((satToOV φ).size : ℝ) ≤ 2 * (2 : ℝ) ^ ((φ.numVars : ℝ) / 2) := by
  simp only [OVInstance.size, satToOV, List.length_map, allBoolLists_length, Nat.cast_max]
  apply max_le
  · rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    have h1 : ((φ.numVars / 2 : ℕ) : ℝ) ≤ (φ.numVars : ℝ) / 2 := by
      have : φ.numVars / 2 * 2 ≤ φ.numVars := Nat.div_mul_le_self φ.numVars 2
      have : ((φ.numVars / 2 : ℕ) : ℝ) * 2 ≤ (φ.numVars : ℝ) := by exact_mod_cast this
      linarith
    have h2 : (2 : ℝ) ^ ((φ.numVars / 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((φ.numVars : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    have h3 : (0 : ℝ) < (2 : ℝ) ^ ((φ.numVars : ℝ) / 2) :=
      Real.rpow_pos_of_pos (by norm_num) _
    linarith
  · rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    have h1 : ((φ.numVars - φ.numVars / 2 : ℕ) : ℝ) ≤ (φ.numVars : ℝ) / 2 + 1 := by
      have h_nat : φ.numVars - φ.numVars / 2 ≤ φ.numVars / 2 + 1 := by omega
      have : ((φ.numVars - φ.numVars / 2 : ℕ) : ℝ) ≤ ((φ.numVars / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast h_nat
      have h_div : φ.numVars / 2 * 2 ≤ φ.numVars := Nat.div_mul_le_self φ.numVars 2
      have : ((φ.numVars / 2 : ℕ) : ℝ) * 2 ≤ (φ.numVars : ℝ) := by exact_mod_cast h_div
      linarith
    calc
      (2 : ℝ) ^ ((φ.numVars - φ.numVars / 2 : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ ((φ.numVars : ℝ) / 2 + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      _ = (2 : ℝ) ^ ((φ.numVars : ℝ) / 2) * (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_add (by norm_num) _ _
      _ = 2 * (2 : ℝ) ^ ((φ.numVars : ℝ) / 2) := by
          rw [Real.rpow_one]
          ring

/-- Two half-assignment vectors are orthogonal iff the combined assignment satisfies `φ`. -/
theorem areOrthogonal_satVectors_iff (φ : CNFFormula) (α β : List Bool) :
    AreOrthogonal (satLeftVector (φ.numVars / 2) φ.clauses α)
      (satRightVector (φ.numVars / 2) φ.clauses β) ↔
      evalCNF (combineAssignments (φ.numVars / 2) α β) φ = true := by
  unfold AreOrthogonal satLeftVector satRightVector evalCNF
  rw [List.all_eq_true]
  induction φ.clauses with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp]
    have h_head : ((!decide ((!leftHalfSatisfies (φ.numVars / 2) α c &&
        !rightHalfSatisfies (φ.numVars / 2) β c) = true)) = true) ↔
        evalClause (combineAssignments (φ.numVars / 2) α β) c = true := by
      have h_bool : ∀ a b : Bool, ((!decide ((!a && !b) = true)) = true) ↔
          (a = true ∨ b = true) := by decide
      rw [h_bool]
      simp only [leftHalfSatisfies, rightHalfSatisfies, evalClause, List.any_eq_true,
        Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨l, hl, hlt, hval⟩ | ⟨l, hl, hle, hval⟩)
        · refine ⟨l, hl, ?_⟩
          simpa [evalLiteral, combineAssignments, hlt] using hval
        · refine ⟨l, hl, ?_⟩
          have hnot : ¬ l.var < φ.numVars / 2 := Nat.not_lt.mpr hle
          simpa [evalLiteral, combineAssignments, hnot] using hval
      · rintro ⟨l, hl, hval⟩
        by_cases hlt : l.var < φ.numVars / 2
        · left
          refine ⟨l, hl, hlt, ?_⟩
          simpa [evalLiteral, combineAssignments, hlt] using hval
        · right
          refine ⟨l, hl, Nat.le_of_not_lt hlt, ?_⟩
          simpa [evalLiteral, combineAssignments, hlt] using hval
    rw [h_head, ih]

/-- Correctness of the split-and-list reduction from `k`-SAT to Orthogonal Vectors. -/
theorem satToOV_correct {k : ℕ} (φ : {φ : CNFFormula // IsKCNF k φ}) :
    KSAT k φ ↔ OV (satToOV φ.1) := by
  constructor
  · rintro ⟨γ, hγ⟩
    set h := φ.1.numVars / 2
    let α := (List.range h).map γ
    let β := (List.range (φ.1.numVars - h)).map (fun i => γ (h + i))
    have hα_mem : α ∈ allBoolLists h :=
      length_eq_imp_mem_allBoolLists (by simp [α])
    have hβ_mem : β ∈ allBoolLists (φ.1.numVars - h) :=
      length_eq_imp_mem_allBoolLists (by simp [β])
    refine ⟨satLeftVector h φ.1.clauses α, ?_, satRightVector h φ.1.clauses β, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨α, hα_mem, rfl⟩
    · exact List.mem_map.mpr ⟨β, hβ_mem, rfl⟩
    · rw [areOrthogonal_satVectors_iff φ.1 α β]
      have h_agree : ∀ v < φ.1.numVars, combineAssignments h α β v = γ v := by
        intro v hv
        simp only [combineAssignments, α, β]
        split_ifs with hvh
        · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hvh]
        · have hvh' : v - h < φ.1.numVars - h := by omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hvh',
            Option.map_some, Option.getD_some]
          congr 1
          omega
      simp only [evalCNF, List.all_eq_true] at hγ ⊢
      intro c hc
      have hcγ := hγ c hc
      simp only [evalClause, List.any_eq_true] at hcγ ⊢
      obtain ⟨l, hl, hlγ⟩ := hcγ
      refine ⟨l, hl, ?_⟩
      simpa [evalLiteral, show combineAssignments (φ.1.numVars / 2) α β l.var = γ l.var from
        h_agree l.var (φ.2.2.1 c hc l hl)] using hlγ
  · rintro ⟨a, ha, b, hb, hab⟩
    simp only [satToOV, List.mem_map] at ha hb
    obtain ⟨α, _, rfl⟩ := ha
    obtain ⟨β, _, rfl⟩ := hb
    rw [areOrthogonal_satVectors_iff φ.1 α β] at hab
    exact ⟨combineAssignments (φ.1.numVars / 2) α β, hab⟩

/-! ### Counting Distinct `k`-Clauses -/

/-- Base-`(2 * n + 1)` digit encoding of a literal with positive digits in `1 .. 2 * n`. -/
def encodeLitNat (l : Literal) : ℕ :=
  2 * l.var + if l.pos then 1 else 2

/-- Base-`B` natural-number encoding of a clause using positive digits. -/
def encodeClauseNat (B : ℕ) : Clause → ℕ
  | [] => 0
  | l :: ls => encodeLitNat l + B * encodeClauseNat B ls

/-- `encodeClauseNat (2 * n + 1)` is injective on clauses with variables `< n`. -/
theorem encodeClauseNat_inj {n : ℕ} {c₁ c₂ : Clause}
    (hc₁ : ∀ l ∈ c₁, l.var < n) (hc₂ : ∀ l ∈ c₂, l.var < n)
    (heq : encodeClauseNat (2 * n + 1) c₁ = encodeClauseNat (2 * n + 1) c₂) :
    c₁ = c₂ := by
  induction c₁ generalizing c₂ with
  | nil =>
    cases c₂ with
    | nil => rfl
    | cons l₂ ls₂ =>
      simp only [encodeClauseNat, encodeLitNat] at heq
      split_ifs at heq <;> omega
  | cons l₁ ls₁ ih =>
    cases c₂ with
    | nil =>
      simp only [encodeClauseNat, encodeLitNat] at heq
      split_ifs at heq <;> omega
    | cons l₂ ls₂ =>
      simp only [encodeClauseNat] at heq
      have h₁ : encodeLitNat l₁ < 2 * n + 1 := by
        have := hc₁ l₁ (by simp)
        simp only [encodeLitNat]
        split_ifs <;> omega
      have h₂ : encodeLitNat l₂ < 2 * n + 1 := by
        have := hc₂ l₂ (by simp)
        simp only [encodeLitNat]
        split_ifs <;> omega
      have hmod := congr_arg (· % (2 * n + 1)) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at hmod
      have hdiv := congr_arg (· / (2 * n + 1)) heq
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt h₁, Nat.div_eq_of_lt h₂, zero_add, zero_add] at hdiv
      have hl : l₁ = l₂ := by
        cases l₁; cases l₂
        simp only [encodeLitNat] at hmod
        split_ifs at hmod with hp₁ hp₂ <;> simp_all <;> omega
      have hls : ls₁ = ls₂ :=
        ih (fun l hl => hc₁ l (by simp [hl])) (fun l hl => hc₂ l (by simp [hl])) hdiv
      rw [hl, hls]

/-- A clause of length `≤ k` on `< n` variables encodes to a natural number `< (2 * n + 1) ^ k`. -/
theorem encodeClauseNat_lt {n k : ℕ} {c : Clause}
    (hc : ∀ l ∈ c, l.var < n) (hlen : c.length ≤ k) :
    encodeClauseNat (2 * n + 1) c < (2 * n + 1) ^ k := by
  induction c generalizing k with
  | nil =>
    simp only [encodeClauseNat]
    exact Nat.pow_pos (by omega)
  | cons l ls ih =>
    cases k with
    | zero => simp at hlen
    | succ k' =>
      have hl : l.var < n := hc l (by simp)
      have hlit : encodeLitNat l < 2 * n + 1 := by
        simp only [encodeLitNat]
        split <;> omega
      have hls : encodeClauseNat (2 * n + 1) ls < (2 * n + 1) ^ k' := by
        apply ih
        · intro l' hl'
          exact hc l' (List.mem_cons_of_mem l hl')
        · simp only [List.length_cons] at hlen
          omega
      simp only [encodeClauseNat]
      calc encodeLitNat l + (2 * n + 1) * encodeClauseNat (2 * n + 1) ls
        _ < (2 * n + 1) + (2 * n + 1) * encodeClauseNat (2 * n + 1) ls := by omega
        _ = (2 * n + 1) * (encodeClauseNat (2 * n + 1) ls + 1) := by ring
        _ ≤ (2 * n + 1) * (2 * n + 1) ^ k' := Nat.mul_le_mul_left _ hls
        _ = (2 * n + 1) ^ (k' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- A `k`-CNF formula with distinct clauses over `n` variables has at most `(2 * n + 1) ^ k`
clauses. -/
theorem isKCNF_clauses_length_le {k : ℕ} {φ : CNFFormula} (hφ : IsKCNF k φ) :
    φ.clauses.length ≤ (2 * φ.numVars + 1) ^ k := by
  let f := encodeClauseNat (2 * φ.numVars + 1)
  have hnodup : (φ.clauses.map f).Nodup := by
    refine hφ.2.2.map_on ?_
    intro c₁ hc₁ c₂ hc₂ heq
    exact encodeClauseNat_inj (hφ.2.1 c₁ hc₁) (hφ.2.1 c₂ hc₂) heq
  have hsub : (φ.clauses.map f).toFinset ⊆ Finset.range ((2 * φ.numVars + 1) ^ k) := by
    intro x hx
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_range] at hx ⊢
    obtain ⟨c, hc, rfl⟩ := hx
    exact encodeClauseNat_lt (hφ.2.1 c hc) (hφ.1 c hc)
  calc
    φ.clauses.length = (φ.clauses.map f).length := (List.length_map _).symm
    _ = (φ.clauses.map f).toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ (Finset.range ((2 * φ.numVars + 1) ^ k)).card := Finset.card_le_card hsub
    _ = (2 * φ.numVars + 1) ^ k := Finset.card_range _

/-- Combined asymptotic running-time bound for `k`-SAT via the split-and-list reduction to OV. -/
theorem satToOV_time_bound_le {k c : ℕ} {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hc : 1 ≤ c) :
    ∃ C : ℕ, 0 < C ∧ ∀ φ : {φ : CNFFormula // IsKCNF k φ},
      ((satToOV φ.1).size : ℝ) ^ (2 - ε) * ((satToOV φ.1).dim : ℝ) ^ c +
      (2 : ℝ) ^ (((φ.1.numVars + 1) / 2 : ℕ) : ℝ) *
        ((φ.1.clauses.length + 1 : ℕ) : ℝ) ≤
      C * (2 : ℝ) ^ ((1 - ε / 4) * (φ.1.numVars : ℝ)) + C := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := nat_pow_le_const_mul_two_rpow (k * c) (by linarith : 0 < ε / 4)
  set K : ℝ := 8 * (3 : ℝ) ^ (k * c) * C₁ * (2 : ℝ) ^ (ε / 4)
  refine ⟨⌈K⌉₊ + 1, Nat.succ_pos _, fun φ => ?_⟩
  set n : ℕ := φ.1.numVars
  set m : ℕ := φ.1.clauses.length
  have hm_le : m ≤ (2 * n + 1) ^ k := isKCNF_clauses_length_le φ.2
  have h2n1_pos : 1 ≤ 2 * n + 1 := by omega
  have hpow_le : ((2 * n + 1 : ℕ) : ℝ) ^ (k * c) ≤
      (3 : ℝ) ^ (k * c) * C₁ * (2 : ℝ) ^ (ε / 4) * (2 : ℝ) ^ ((ε / 4) * (n : ℝ)) := by
    have h1 : ((2 * n + 1 : ℕ) : ℝ) ≤ 3 * ((n + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have h2 : ((2 * n + 1 : ℕ) : ℝ) ^ (k * c) ≤ (3 * ((n + 1 : ℕ) : ℝ)) ^ (k * c) :=
      pow_le_pow_left₀ (by positivity) h1 (k * c)
    rw [mul_pow] at h2
    have h3 := hC₁ (n + 1)
    have h4 : (2 : ℝ) ^ ((ε / 4) * ((n + 1 : ℕ) : ℝ)) =
        (2 : ℝ) ^ (ε / 4) * (2 : ℝ) ^ ((ε / 4) * (n : ℝ)) := by
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm,
        Real.rpow_add (by norm_num)]
    calc ((2 * n + 1 : ℕ) : ℝ) ^ (k * c)
        ≤ (3 : ℝ) ^ (k * c) * ((n + 1 : ℕ) : ℝ) ^ (k * c) := h2
      _ ≤ (3 : ℝ) ^ (k * c) * (C₁ * (2 : ℝ) ^ ((ε / 4) * ((n + 1 : ℕ) : ℝ))) := by gcongr
      _ = (3 : ℝ) ^ (k * c) * C₁ * (2 : ℝ) ^ (ε / 4) * (2 : ℝ) ^ ((ε / 4) * (n : ℝ)) := by
          rw [h4]; ring
  have hdim_le : ((satToOV φ.1).dim : ℝ) ^ c ≤
      (3 : ℝ) ^ (k * c) * C₁ * (2 : ℝ) ^ (ε / 4) * (2 : ℝ) ^ ((ε / 4) * (n : ℝ)) := by
    change (m : ℝ) ^ c ≤ _
    have hm1 : (m : ℝ) ^ c ≤ ((2 * n + 1 : ℕ) : ℝ) ^ (k * c) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm_le) c
    exact hm1.trans hpow_le
  have hsize_le : ((satToOV φ.1).size : ℝ) ^ (2 - ε) ≤
      4 * (2 : ℝ) ^ ((1 - ε / 2) * (n : ℝ)) := by
    have hs := satToOV_size_le φ.1
    have hs1 : ((satToOV φ.1).size : ℝ) ^ (2 - ε) ≤
        (2 * (2 : ℝ) ^ ((n : ℝ) / 2)) ^ (2 - ε) :=
      Real.rpow_le_rpow (by positivity) hs (by linarith)
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity)] at hs1
    have h2e : (2 : ℝ) ^ (2 - ε) ≤ 4 := by
      calc (2 : ℝ) ^ (2 - ε) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 4 := by norm_num
    have hexp : (n : ℝ) / 2 * (2 - ε) = (1 - ε / 2) * (n : ℝ) := by ring
    rw [hexp] at hs1
    calc ((satToOV φ.1).size : ℝ) ^ (2 - ε)
        ≤ (2 : ℝ) ^ (2 - ε) * (2 : ℝ) ^ ((1 - ε / 2) * (n : ℝ)) := hs1
      _ ≤ 4 * (2 : ℝ) ^ ((1 - ε / 2) * (n : ℝ)) := by gcongr
  have hterm1 : ((satToOV φ.1).size : ℝ) ^ (2 - ε) * ((satToOV φ.1).dim : ℝ) ^ c ≤
      (K / 2) * (2 : ℝ) ^ ((1 - ε / 4) * (n : ℝ)) := by
    calc ((satToOV φ.1).size : ℝ) ^ (2 - ε) * ((satToOV φ.1).dim : ℝ) ^ c
        ≤ (4 * (2 : ℝ) ^ ((1 - ε / 2) * (n : ℝ))) *
          ((3 : ℝ) ^ (k * c) * C₁ * (2 : ℝ) ^ (ε / 4) * (2 : ℝ) ^ ((ε / 4) * (n : ℝ))) := by
          gcongr
      _ = (K / 2) * ((2 : ℝ) ^ ((1 - ε / 2) * (n : ℝ)) * (2 : ℝ) ^ ((ε / 4) * (n : ℝ))) := by
          simp only [K]; ring
      _ = (K / 2) * (2 : ℝ) ^ ((1 - ε / 4) * (n : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]
          ring_nf
  have hm_plus_one : ((m + 1 : ℕ) : ℝ) ≤ 2 * ((2 * n + 1 : ℕ) : ℝ) ^ (k * c) := by
    have h1 : m + 1 ≤ 2 * (2 * n + 1) ^ k := by
      have : 1 ≤ (2 * n + 1) ^ k := Nat.one_le_pow k (2 * n + 1) h2n1_pos
      omega
    have h2 : (2 * n + 1) ^ k ≤ (2 * n + 1) ^ (k * c) :=
      Nat.pow_le_pow_right h2n1_pos (Nat.le_mul_of_pos_right k hc)
    have h3 : m + 1 ≤ 2 * (2 * n + 1) ^ (k * c) := h1.trans (by omega)
    exact_mod_cast h3
  have h2half : (2 : ℝ) ^ (((n + 1) / 2 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ ((1 - ε / 2) * (n : ℝ)) := by
    have hdiv : (((n + 1) / 2 : ℕ) : ℝ) ≤ 1 + (1 - ε / 2) * (n : ℝ) := by
      have hnat : (((n + 1) / 2 : ℕ) : ℝ) ≤ ((n : ℝ) + 1) / 2 := by
        rw [le_div_iff₀ (by norm_num)]
        have h : ((n + 1) / 2) * 2 ≤ n + 1 := Nat.div_mul_le_self (n + 1) 2
        have h' : (((n + 1) / 2 : ℕ) : ℝ) * 2 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast h
        push_cast at h'
        exact h'
      have hn_le : (n : ℝ) / 2 ≤ (1 - ε / 2) * (n : ℝ) := by
        have : 1 / 2 ≤ 1 - ε / 2 := by linarith
        nlinarith
      linarith
    calc (2 : ℝ) ^ (((n + 1) / 2 : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ (1 + (1 - ε / 2) * (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv
      _ = 2 * (2 : ℝ) ^ ((1 - ε / 2) * (n : ℝ)) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one]
  have hterm2 : (2 : ℝ) ^ (((n + 1) / 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ≤
      (K / 2) * (2 : ℝ) ^ ((1 - ε / 4) * (n : ℝ)) := by
    calc (2 : ℝ) ^ (((n + 1) / 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)
        ≤ (2 * (2 : ℝ) ^ ((1 - ε / 2) * (n : ℝ))) *
          (2 * ((3 : ℝ) ^ (k * c) * C₁ * (2 : ℝ) ^ (ε / 4) *
            (2 : ℝ) ^ ((ε / 4) * (n : ℝ)))) := by
          gcongr
          exact hm_plus_one.trans (by gcongr)
      _ = (K / 2) * ((2 : ℝ) ^ ((1 - ε / 2) * (n : ℝ)) * (2 : ℝ) ^ ((ε / 4) * (n : ℝ))) := by
          simp only [K]; ring
      _ = (K / 2) * (2 : ℝ) ^ ((1 - ε / 4) * (n : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]
          ring_nf
  have hK_le : K ≤ ((⌈K⌉₊ + 1 : ℕ) : ℝ) := by
    have := Nat.le_ceil K
    push_cast
    linarith
  calc ((satToOV φ.1).size : ℝ) ^ (2 - ε) * ((satToOV φ.1).dim : ℝ) ^ c +
      (2 : ℝ) ^ (((n + 1) / 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)
      ≤ (K / 2) * (2 : ℝ) ^ ((1 - ε / 4) * (n : ℝ)) +
        (K / 2) * (2 : ℝ) ^ ((1 - ε / 4) * (n : ℝ)) := add_le_add hterm1 hterm2
    _ = K * (2 : ℝ) ^ ((1 - ε / 4) * (n : ℝ)) := by ring
    _ ≤ ((⌈K⌉₊ + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((1 - ε / 4) * (n : ℝ)) := by gcongr
    _ ≤ ((⌈K⌉₊ + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((1 - ε / 4) * (n : ℝ)) +
        ((⌈K⌉₊ + 1 : ℕ) : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) (⌈K⌉₊ + 1)]

/-- **SETH implies the Orthogonal Vectors Conjecture**: in any computation model `M` that
computes `satToOV` on `k`-CNF formulas in time `O(2 ^ ⌈n / 2⌉ * (m + 1))`, `SETH M` implies
`OVConjecture M`. -/
theorem ovConjecture_of_seth (M : CompModel)
    (h_red : ∀ k : ℕ, 3 ≤ k →
      ComputableInBigO M (fun φ : {φ : CNFFormula // IsKCNF k φ} => satToOV φ.1)
        (fun φ => (2 : ℝ) ^ (((φ.1.numVars + 1) / 2 : ℕ) : ℝ) *
          ((φ.1.clauses.length + 1 : ℕ) : ℝ)))
    (h_seth : SETH M) : OVConjecture M := by
  intro δ c hδ hc hOV
  set ε : ℝ := min δ 1
  have hε₀ : 0 < ε := lt_min hδ one_pos
  have hε₁ : ε ≤ 1 := min_le_right δ 1
  have hεδ : ε ≤ δ := min_le_left δ 1
  set c' : ℕ := Nat.ceil c + 1
  have hc' : 1 ≤ c' := Nat.le_add_left 1 _
  have hcc' : c ≤ (c' : ℝ) := by
    have := Nat.le_ceil c
    linarith [show (Nat.ceil c : ℝ) ≤ (c' : ℝ) by exact_mod_cast Nat.le_succ _]
  obtain ⟨k, hk, h_not⟩ := h_seth (ε / 4) (by linarith)
  apply h_not
  obtain ⟨C_red, t_red, hC_red, ht_red_comp, ht_red_bound⟩ := h_red k hk
  obtain ⟨C_OV, t_OV, hC_OV, ht_OV_dec, ht_OV_bound⟩ := hOV
  obtain ⟨C_comp, hC_comp, h_comp_dec⟩ :=
    M.comp_decidable (fun φ : {φ : CNFFormula // IsKCNF k φ} => satToOV_correct φ)
      ht_red_comp ht_OV_dec
  obtain ⟨C_tb, hC_tb, h_tb⟩ := satToOV_time_bound_le (k := k) hε₀ hε₁ hc'
  refine ⟨C_comp * (max C_red C_OV * C_tb + C_red + C_OV + 1),
    fun φ => C_comp * (t_red φ + t_OV (satToOV φ.1) + 1), ?_, h_comp_dec, ?_⟩
  · positivity
  · intro φ
    have h_size_ge_one : (1 : ℝ) ≤ ((satToOV φ.1).size : ℝ) := by
      have h1 : 1 ≤ (satToOV φ.1).left.length := by
        simp only [satToOV, List.length_map, allBoolLists_length]
        exact Nat.one_le_two_pow
      have h2 : (satToOV φ.1).left.length ≤ (satToOV φ.1).size := le_max_left _ _
      exact_mod_cast h1.trans h2
    have h_size_pow :
        ((satToOV φ.1).size : ℝ) ^ (2 - δ) ≤ ((satToOV φ.1).size : ℝ) ^ (2 - ε) := by
      apply Real.rpow_le_rpow_of_exponent_le h_size_ge_one
      linarith
    have h_dim_pow :
        ((satToOV φ.1).dim : ℝ) ^ c ≤ ((satToOV φ.1).dim : ℝ) ^ c' := by
      rw [← Real.rpow_natCast ((satToOV φ.1).dim : ℝ) c']
      rcases Nat.eq_zero_or_pos (satToOV φ.1).dim with h0 | hpos
      · simp [h0, hc.ne']
      · apply Real.rpow_le_rpow_of_exponent_le _ hcc'
        exact_mod_cast hpos
    have h_ov_le :
        (t_OV (satToOV φ.1) : ℝ) ≤
          C_OV * (((satToOV φ.1).size : ℝ) ^ (2 - ε) * ((satToOV φ.1).dim : ℝ) ^ c') + C_OV := by
      have h1 := ht_OV_bound (satToOV φ.1)
      have h2 : ((satToOV φ.1).size : ℝ) ^ (2 - δ) * ((satToOV φ.1).dim : ℝ) ^ c ≤
          ((satToOV φ.1).size : ℝ) ^ (2 - ε) * ((satToOV φ.1).dim : ℝ) ^ c' := by
        gcongr
      nlinarith [show (0 : ℝ) ≤ C_OV by positivity]
    have h_red_le := ht_red_bound φ
    have h_tb_le := h_tb φ
    have h_max1 : (C_red : ℝ) ≤ (max C_red C_OV : ℕ) := by exact_mod_cast le_max_left C_red C_OV
    have h_max2 : (C_OV : ℝ) ≤ (max C_red C_OV : ℕ) := by exact_mod_cast le_max_right C_red C_OV
    have h_nonneg_red : 0 ≤ (2 : ℝ) ^ (((φ.1.numVars + 1) / 2 : ℕ) : ℝ) *
        ((φ.1.clauses.length + 1 : ℕ) : ℝ) := by positivity
    have h_nonneg_ov : 0 ≤ ((satToOV φ.1).size : ℝ) ^ (2 - ε) * ((satToOV φ.1).dim : ℝ) ^ c' := by
      positivity
    have h_sum :
        (t_red φ : ℝ) + (t_OV (satToOV φ.1) : ℝ) + 1 ≤
          ((max C_red C_OV : ℕ) : ℝ) * (C_tb * (2 : ℝ) ^ ((1 - ε / 4) * (φ.1.numVars : ℝ)) +
            C_tb) + C_red + C_OV + 1 := by
      nlinarith
    set M_const : ℕ := max C_red C_OV * C_tb + C_red + C_OV + 1
    set X : ℝ := (2 : ℝ) ^ ((1 - ε / 4) * (φ.1.numVars : ℝ))
    have hX : 0 ≤ X := by positivity
    have h_step : (t_red φ : ℝ) + (t_OV (satToOV φ.1) : ℝ) + 1 ≤ (M_const : ℝ) * X
        + (M_const : ℝ) := by
      have hM1 : ((max C_red C_OV : ℕ) : ℝ) * (C_tb : ℝ) ≤ (M_const : ℝ) := by
        have : max C_red C_OV * C_tb ≤ M_const := by omega
        exact_mod_cast this
      have hM2 : ((max C_red C_OV : ℕ) : ℝ) * (C_tb : ℝ) + (C_red : ℝ) + (C_OV : ℝ) + 1
          = (M_const : ℝ) := by
        simp only [M_const]
        push_cast
        ring
      calc (t_red φ : ℝ) + (t_OV (satToOV φ.1) : ℝ) + 1
          ≤ ((max C_red C_OV : ℕ) : ℝ) * (C_tb * X + C_tb) + C_red + C_OV + 1 := h_sum
        _ = ((max C_red C_OV : ℕ) : ℝ) * (C_tb : ℝ) * X +
              (((max C_red C_OV : ℕ) : ℝ) * (C_tb : ℝ) + C_red + C_OV + 1) := by ring
        _ ≤ (M_const : ℝ) * X + (M_const : ℝ) := by
            rw [hM2]
            gcongr
    calc ((C_comp * (t_red φ + t_OV (satToOV φ.1) + 1) : ℕ) : ℝ)
        = (C_comp : ℝ) * ((t_red φ : ℝ) + (t_OV (satToOV φ.1) : ℝ) + 1) := by push_cast; ring
      _ ≤ (C_comp : ℝ) * ((M_const : ℝ) * X + (M_const : ℝ)) := by gcongr
      _ = ((C_comp * M_const : ℕ) : ℝ) * X + ((C_comp * M_const : ℕ) : ℝ) := by
          push_cast; ring

end CslibFrontier.Complexity
