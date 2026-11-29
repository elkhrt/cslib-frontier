/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Computability.Streaming.Basic
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Sketching Algorithms, Linear Sketches, and Multi-Step Streaming Hybrids

This module extends `Cslib.Streaming` with composable sketching algorithms (`IsSketching`),
linear sketching over semimodules (`LinearSketch`), parallel streaming composition
(`prodStreaming`, `piStreaming`) with additive space bounds, and a multi-step hybrid inequality
(`hybrid_closeTo`) bounding the total variation distance (`Cslib.Probability.CloseTo`) accumulated
over `T` random stream chunks.

## Main definitions

* `CslibFrontier.Streaming.IsSketching`: deterministic streaming algorithms whose state on
  `s ++ t` is determined solely by their states on `s` and `t`.
* `CslibFrontier.Streaming.LinearSketch`: algorithms embedding each stream item into a module `V`,
  applying a linear projection `V →ₗ[R] W`, summing states, and post-processing.
* `CslibFrontier.Streaming.prodStreaming`, `CslibFrontier.Streaming.piStreaming`: parallel product
  composition of deterministic streaming algorithms.
* `CslibFrontier.Streaming.multiStepState`: state distribution after `T` random stream chunks.

## Main results

* `CslibFrontier.Streaming.LinearSketch.isSketching`: every linear sketch is a sketching
  algorithm.
* `CslibFrontier.Streaming.spaceLE_prodStreaming`,
  `CslibFrontier.Streaming.spaceLE_piStreaming`: parallel space additivity.
* `CslibFrontier.Streaming.hybrid_closeTo`: `T`-step hybrid statistical-distance bound.
-/

public section

namespace CslibFrontier.Streaming

open scoped BigOperators ENNReal
open Cslib.Streaming Cslib.Probability

/-- A deterministic streaming algorithm `A` is a **sketching algorithm** if the state on any
concatenated stream `s ++ t` is determined solely from `A.state s` and `A.state t` by a
composer function `compose : σ → σ → σ`. -/
@[expose] def IsSketching {σ α β : Type*} (A : Algorithm σ α β) : Prop :=
  ∃ compose : σ → σ → σ, ∀ s t : List α, A.state (s ++ t) = compose (A.state s) (A.state t)

/-- A **linear sketching algorithm** over a semiring `R`: each stream item `a : α` is embedded as
a vector `embed a : V`, projected linearly by `proj : V →ₗ[R] W` and summed across the stream, and
finally mapped to an output by `out : W → β`. -/
@[ext]
structure LinearSketch (R : Type*) [Semiring R] (V W : Type*) [AddCommMonoid V] [AddCommMonoid W]
    [Module R V] [Module R W] (α β : Type*) where
  /-- Representation of each stream item as a vector in `V`. -/
  embed : α → V
  /-- Linear projection compressing stream frequency vectors to sketch states. -/
  proj : V →ₗ[R] W
  /-- Output post-processing map from sketch states to answers. -/
  out : W → β

namespace LinearSketch

variable {R V W α β : Type*} [Semiring R] [AddCommMonoid V] [AddCommMonoid W]
  [Module R V] [Module R W]

/-- Realize a `LinearSketch` as a deterministic one-pass `Cslib.Streaming.Algorithm`. -/
@[expose] def toStreaming (L : LinearSketch R V W α β) : Algorithm W α β where
  init := 0
  update w a := w + L.proj (L.embed a)
  output := L.out

/-- State of a linear sketch after reading stream `s` from initial vector `w`. -/
theorem stateFrom_toStreaming (L : LinearSketch R V W α β) (w : W) (s : List α) :
    L.toStreaming.stateFrom w s = w + L.proj (s.map L.embed).sum := by
  induction s generalizing w with
  | nil => simp [toStreaming]
  | cons a t ih =>
    rw [Algorithm.stateFrom_cons]
    change L.toStreaming.stateFrom (w + L.proj (L.embed a)) t = _
    rw [ih, List.map_cons, List.sum_cons, map_add, add_assoc]

/-- State of a linear sketch on stream `s`. -/
theorem state_toStreaming (L : LinearSketch R V W α β) (s : List α) :
    L.toStreaming.state s = L.proj (s.map L.embed).sum := by
  simpa [Algorithm.state, toStreaming] using L.stateFrom_toStreaming 0 s

/-- Every linear sketching algorithm is a sketching algorithm under vector addition. -/
theorem isSketching (L : LinearSketch R V W α β) : IsSketching L.toStreaming := by
  refine ⟨(· + ·), fun s t ↦ ?_⟩
  simp only [state_toStreaming, List.map_append, List.sum_append, map_add]

end LinearSketch

/-- Parallel product of two deterministic streaming algorithms on a shared input stream. -/
@[expose] def prodStreaming {σ₁ σ₂ α β₁ β₂ : Type*}
    (A₁ : Algorithm σ₁ α β₁) (A₂ : Algorithm σ₂ α β₂) :
    Algorithm (σ₁ × σ₂) α (β₁ × β₂) where
  init := (A₁.init, A₂.init)
  update q a := (A₁.update q.1 a, A₂.update q.2 a)
  output q := (A₁.output q.1, A₂.output q.2)

theorem stateFrom_prodStreaming {σ₁ σ₂ α β₁ β₂ : Type*}
    (A₁ : Algorithm σ₁ α β₁) (A₂ : Algorithm σ₂ α β₂) (q₁ : σ₁) (q₂ : σ₂) (s : List α) :
    (prodStreaming A₁ A₂).stateFrom (q₁, q₂) s = (A₁.stateFrom q₁ s, A₂.stateFrom q₂ s) := by
  induction s generalizing q₁ q₂ with
  | nil => rfl
  | cons a t ih => exact ih (A₁.update q₁ a) (A₂.update q₂ a)

theorem state_prodStreaming {σ₁ σ₂ α β₁ β₂ : Type*}
    (A₁ : Algorithm σ₁ α β₁) (A₂ : Algorithm σ₂ α β₂) (s : List α) :
    (prodStreaming A₁ A₂).state s = (A₁.state s, A₂.state s) :=
  stateFrom_prodStreaming A₁ A₂ A₁.init A₂.init s

/-- Parallel product of two sketching algorithms is a sketching algorithm. -/
theorem IsSketching.prodStreaming {σ₁ σ₂ α β₁ β₂ : Type*}
    {A₁ : Algorithm σ₁ α β₁} {A₂ : Algorithm σ₂ α β₂}
    (h₁ : IsSketching A₁) (h₂ : IsSketching A₂) : IsSketching (prodStreaming A₁ A₂) := by
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  refine ⟨fun p q ↦ (c₁ p.1 q.1, c₂ p.2 q.2), fun s t ↦ ?_⟩
  simp only [state_prodStreaming, hc₁, hc₂]

/-- Space complexity adds under parallel product composition. -/
theorem spaceLE_prodStreaming {σ₁ σ₂ α β₁ β₂ : Type*}
    {A₁ : Algorithm σ₁ α β₁} {A₂ : Algorithm σ₂ α β₂} {m b₁ b₂ : ℕ}
    (h₁ : A₁.SpaceLE m b₁) (h₂ : A₂.SpaceLE m b₂) :
    (prodStreaming A₁ A₂).SpaceLE m (b₁ + b₂) := by
  obtain ⟨enc₁, henc₁⟩ := h₁
  obtain ⟨enc₂, henc₂⟩ := h₂
  refine ⟨fun q i ↦ if hi : i.val < b₁ then enc₁ q.1 ⟨i.val, hi⟩
      else enc₂ q.2 ⟨i.val - b₁, by omega⟩, ?_⟩
  rintro ⟨q₁, q₂⟩ ⟨s, hs, hsq⟩ ⟨r₁, r₂⟩ ⟨t, ht, htr⟩ heq
  rw [state_prodStreaming] at hsq htr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj htr
  have heq₁ : enc₁ (A₁.state s) = enc₁ (A₁.state t) := by
    funext i
    have hi := congrFun heq ⟨i.val, Nat.lt_add_right b₂ i.isLt⟩
    simpa only [i.isLt, ↓reduceDIte] using hi
  have heq₂ : enc₂ (A₂.state s) = enc₂ (A₂.state t) := by
    funext j
    have hj := congrFun heq ⟨b₁ + j.val, Nat.add_lt_add_left j.isLt b₁⟩
    have hnot : ¬ b₁ + j.val < b₁ := by omega
    simpa only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left] using hj
  exact Prod.ext (henc₁ (A₁.state_mem_reachable hs) (A₁.state_mem_reachable ht) heq₁)
    (henc₂ (A₂.state_mem_reachable hs) (A₂.state_mem_reachable ht) heq₂)

/-- Parallel execution of `N` deterministic streaming algorithms on a shared stream. -/
@[expose] def piStreaming {N : ℕ} {σ α β : Type*} (A : Fin N → Algorithm σ α β) :
    Algorithm (Fin N → σ) α (Fin N → β) where
  init j := (A j).init
  update q a j := (A j).update (q j) a
  output q j := (A j).output (q j)

theorem stateFrom_piStreaming {N : ℕ} {σ α β : Type*} (A : Fin N → Algorithm σ α β)
    (q : Fin N → σ) (s : List α) :
    (piStreaming A).stateFrom q s = fun j ↦ (A j).stateFrom (q j) s := by
  induction s generalizing q with
  | nil => rfl
  | cons a t ih => exact ih (fun j ↦ (A j).update (q j) a)

theorem state_piStreaming {N : ℕ} {σ α β : Type*} (A : Fin N → Algorithm σ α β) (s : List α) :
    (piStreaming A).state s = fun j ↦ (A j).state s :=
  stateFrom_piStreaming A (fun j ↦ (A j).init) s

theorem isSketching_piStreaming {N : ℕ} {σ α β : Type*} {A : Fin N → Algorithm σ α β}
    (hA : ∀ j, IsSketching (A j)) : IsSketching (piStreaming A) := by
  choose c hc using hA
  refine ⟨fun q₁ q₂ j ↦ c j (q₁ j) (q₂ j), fun s t ↦ ?_⟩
  funext j
  simp only [state_piStreaming, hc j]

theorem spaceLE_piStreaming {N m b : ℕ} {σ α β : Type*} {A : Fin N → Algorithm σ α β}
    (hA : ∀ j, (A j).SpaceLE m b) :
    (piStreaming A).SpaceLE m (N * b) := by
  choose enc henc using hA
  rcases Nat.eq_zero_or_pos b with rfl | hbpos
  · refine ⟨fun _ i ↦ Fin.elim0 (Nat.mul_zero N ▸ i), ?_⟩
    rintro q₁ ⟨s, hs, rfl⟩ q₂ ⟨t, ht, rfl⟩ _
    funext j
    have heq : enc j ((A j).state s) = enc j ((A j).state t) := funext fun i ↦ Fin.elim0 i
    simp only [state_piStreaming]
    exact henc j ((A j).state_mem_reachable hs) ((A j).state_mem_reachable ht) heq
  · refine ⟨fun q idx ↦
        let j : Fin N := ⟨idx.val / b, Nat.div_lt_of_lt_mul
          (lt_of_lt_of_eq idx.isLt (Nat.mul_comm N b))⟩
        let r : Fin b := ⟨idx.val % b, Nat.mod_lt idx.val hbpos⟩
        enc j (q j) r, ?_⟩
    rintro q₁ ⟨s, hs, rfl⟩ q₂ ⟨t, ht, rfl⟩ hbit
    funext j
    simp only [state_piStreaming]
    have hencj : enc j ((A j).state s) = enc j ((A j).state t) := by
      funext r
      have hidx : (j.val * b + r.val) < N * b := by
        calc j.val * b + r.val
            < j.val * b + b := Nat.add_lt_add_left r.isLt _
          _ = (j.val + 1) * b := by ring
          _ ≤ N * b := Nat.mul_le_mul_right b j.isLt
      have hcon := congrFun hbit ⟨j.val * b + r.val, hidx⟩
      have hdiv : (j.val * b + r.val) / b = j.val := by
        rw [Nat.mul_comm j.val b, Nat.mul_add_div hbpos, Nat.div_eq_of_lt r.isLt, add_zero]
      have hmod : (j.val * b + r.val) % b = r.val := by
        rw [Nat.mul_comm j.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      simpa only [Fin.eta, state_piStreaming, hdiv, hmod] using hcon
    exact henc j ((A j).state_mem_reachable hs) ((A j).state_mem_reachable ht) hencj

/-- Reduction without prefix preserves the sketching property. -/
theorem IsSketching.reduce_nil {σ α α' β β' : Type*} {A : Algorithm σ α β}
    (hA : IsSketching A) (g : α' → α) (d : β → β') :
    IsSketching (A.reduce [] g d) := by
  obtain ⟨c, hc⟩ := hA
  refine ⟨c, fun s t ↦ ?_⟩
  simp only [Algorithm.state_reduce, List.nil_append, List.map_append, hc]

/-- State distribution after processing `T` independent random stream chunks. -/
@[expose] noncomputable def multiStepState {σ α β : Type*} (A : Algorithm σ α β)
    (μ : PMF σ) (chunks : ℕ → PMF (List α)) : ℕ → PMF σ
  | 0 => μ
  | t + 1 => (multiStepState A μ chunks t).bind fun q ↦ (chunks t).map (A.stateFrom q)

/-- **`T`-step streaming hybrid inequality:** if initial state laws are `ε₀`-close and each
step `t < T` maps every state `q` to `δ`-close next-state distributions, then after `T` steps the
final state laws are `(ε₀ + T * δ)`-close. -/
theorem hybrid_closeTo {σ α β : Type*} (A : Algorithm σ α β) {μY μN : PMF σ}
    {Ychunks Nchunks : ℕ → PMF (List α)} {ε₀ δ : ℝ≥0∞} (h0 : CloseTo μY μN ε₀) (T : ℕ)
    (hstep : ∀ t < T, ∀ q : σ,
      CloseTo ((Ychunks t).map (A.stateFrom q)) ((Nchunks t).map (A.stateFrom q)) δ) :
    CloseTo (multiStepState A μY Ychunks T) (multiStepState A μN Nchunks T) (ε₀ + T * δ) := by
  induction T with
  | zero => simpa only [multiStepState, Nat.cast_zero, zero_mul, add_zero] using h0
  | succ t ih =>
    have iht := ih fun j hj q ↦ hstep j (Nat.lt_succ_of_lt hj) q
    have hnow := CloseTo.bind iht fun q _ ↦ hstep t (Nat.lt_succ_self t) q
    have heq : ε₀ + (t : ℝ≥0∞) * δ + δ = ε₀ + ((t + 1 : ℕ) : ℝ≥0∞) * δ := by
      push_cast
      ring
    simpa only [multiStepState, heq] using hnow

end CslibFrontier.Streaming
