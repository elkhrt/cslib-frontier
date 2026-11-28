/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Computability.Circuit.PippengerFischer
public import CslibFrontier.Computability.Complexity.LinearWordOps
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Time
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.WordTransducers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearPrimitives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric, Oblivious Symmetric, and Linear-Ordering Complexity Classes

This module defines the symmetric alternation classes `S2TIME`, `S2P`, and `S2E`, their oblivious
counterparts `O2TIME`, `O2P`, and `O2E`, oblivious nondeterministic polynomial time `ONP` and
`coONP`, and the linear-ordering class `L2P`, and develops their basic structural properties under
standard Lean axioms.

## Main definitions

* `CslibFrontier.Complexity.encTripleBits`: standard prefix-free encoding of triples of bitstrings.
* `CslibFrontier.Complexity.IsS2Verifier`, `CslibFrontier.Complexity.S2TIME`,
  `CslibFrontier.Complexity.S2P`, `CslibFrontier.Complexity.S2E`: symmetric alternation time
  classes.
* `CslibFrontier.Complexity.IsO2Verifier`, `CslibFrontier.Complexity.O2TIME`,
  `CslibFrontier.Complexity.O2P`, `CslibFrontier.Complexity.O2E`: oblivious symmetric alternation
  time classes.
* `CslibFrontier.Complexity.IsONPVerifier`, `CslibFrontier.Complexity.ONP`,
  `CslibFrontier.Complexity.coONP`: oblivious nondeterministic polynomial time and its complement.
* `CslibFrontier.Complexity.IsL2POrder`, `CslibFrontier.Complexity.L2P`: languages decidable via the
  minimum of a polynomial-time total order.

## Main results

* `CslibFrontier.Complexity.O2TIME_subset_S2TIME`, `CslibFrontier.Complexity.DTIME_subset_O2TIME`,
  `CslibFrontier.Complexity.ONP_subset_NP`, `CslibFrontier.Complexity.ONP_subset_O2P`,
  `CslibFrontier.Complexity.L2P_subset_S2P`: fundamental inclusions among symmetric, oblivious, and
  linear-ordering classes.
* `CslibFrontier.Complexity.O2TIME_subset_SIZEO_add_mul_log`,
`CslibFrontier.Complexity.O2TIME_subset_SIZEO_mul_log`, `CslibFrontier.Complexity.O2P_subset_PPoly`:
non-uniform circuit upper bounds for oblivious symmetric time via Pippenger–Fischer simulation and
hardwiring of oblivious certificates.
* `CslibFrontier.Complexity.O2TIME_comp_subset_of_subset`: translational padding lemma for `O2TIME`.
-/

namespace CslibFrontier.Complexity

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.MachineSimulation
open Cslib.Complexity Filter CslibFrontier.Circuits.Boolean Turing Turing.MultiTapeTM

public section

/-! ### Complexity class definitions -/

/-- Standard prefix-free encoding of triples of bitstrings `(x, y, z)` as
`frame x ++ frame y ++ z`. -/
abbrev encTripleBits : List Bool × List Bool × List Bool ↪ List Bool :=
  encPair encBits (encPair encBits encBits)

/-- A predicate `P(x, y, z)` is an `S₂`-verifier for `L` with witness length `ℓ`:
for `x ∈ L` there is an irrefutable YES-certificate `y` of length `ℓ |x|`, and for `x ∉ L`
there is an irrefutable NO-certificate `z` of length `ℓ |x|`. -/
@[expose] def IsS2Verifier (ℓ : ℕ → ℕ) (P : List Bool × List Bool × List Bool → Bool)
    (L : Language Bool) : Prop :=
  (∀ x : List Bool, x ∈ L → ∃ y : List Bool, y.length = ℓ x.length ∧
    ∀ z : List Bool, z.length = ℓ x.length → P (x, y, z) = true) ∧
  (∀ x : List Bool, x ∉ L → ∃ z : List Bool, z.length = ℓ x.length ∧
    ∀ y : List Bool, y.length = ℓ x.length → P (x, y, z) = false)

/-- **Symmetric alternating time `S₂TIME[t]`**: languages admitting an `O(t(n))`-time symmetric
verifier with `O(t(n))`-length certificates. -/
def S2TIME (t : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∃ (ℓ : ℕ → ℕ) (c : ℕ) (P : List Bool × List Bool × List Bool → Bool),
    (∀ n, ℓ n ≤ c * t n + c) ∧
    ComputableInO P encTripleBits encBool
      (fun p => p.1.length + t p.1.length + p.2.1.length + p.2.2.length)
      (fun p => p.1.length + t p.1.length + p.2.1.length + p.2.2.length) ∧
    IsS2Verifier ℓ P L}

/-- Unfolding membership in `S2TIME t`. -/
theorem mem_S2TIME_iff {t : ℕ → ℕ} {L : Language Bool} :
    L ∈ S2TIME t ↔ ∃ (ℓ : ℕ → ℕ) (c : ℕ) (P : List Bool × List Bool × List Bool → Bool),
      (∀ n, ℓ n ≤ c * t n + c) ∧
      ComputableInO P encTripleBits encBool
        (fun p => p.1.length + t p.1.length + p.2.1.length + p.2.2.length)
        (fun p => p.1.length + t p.1.length + p.2.1.length + p.2.2.length) ∧
      IsS2Verifier ℓ P L :=
  Iff.rfl

/-- **Symmetric polynomial time `S₂P`** = `⋃ k, S₂TIME[n^k]`. -/
def S2P : Set (Language Bool) := ⋃ k, S2TIME fun n => n ^ k

/-- Unfolding membership in `S2P`. -/
theorem mem_S2P_iff {L : Language Bool} : L ∈ S2P ↔ ∃ k, L ∈ S2TIME fun n => n ^ k :=
  Set.mem_iUnion

/-- **Symmetric linear-exponential time `S₂E`** = `⋃ k, S₂TIME[2^(k * n)]`. -/
def S2E : Set (Language Bool) := ⋃ k, S2TIME fun n => 2 ^ (k * n)

/-- Unfolding membership in `S2E`. -/
theorem mem_S2E_iff {L : Language Bool} : L ∈ S2E ↔ ∃ k, L ∈ S2TIME fun n => 2 ^ (k * n) :=
  Set.mem_iUnion

/-- A predicate `P(x, y, z)` is an oblivious `O₂`-verifier for `L` with witness length `ℓ`:
for every input length `n`, there exist common oblivious YES- and NO-certificates `y*, z*` of
length `ℓ n` deciding all `x ∈ {0, 1}^n`. -/
@[expose] def IsO2Verifier (ℓ : ℕ → ℕ) (P : List Bool × List Bool × List Bool → Bool)
    (L : Language Bool) : Prop :=
  ∀ n : ℕ, ∃ yStar zStar : List Bool, yStar.length = ℓ n ∧ zStar.length = ℓ n ∧
    (∀ x : List Bool, x.length = n → x ∈ L →
      ∀ z : List Bool, z.length = ℓ n → P (x, yStar, z) = true) ∧
    (∀ x : List Bool, x.length = n → x ∉ L →
      ∀ y : List Bool, y.length = ℓ n → P (x, y, zStar) = false)

/-- **Oblivious symmetric alternating time `O₂TIME[t]`**: languages admitting an `O(t(n))`-time
oblivious symmetric verifier with `O(t(n))`-length certificates. -/
def O2TIME (t : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∃ (ℓ : ℕ → ℕ) (c : ℕ) (P : List Bool × List Bool × List Bool → Bool),
    (∀ n, ℓ n ≤ c * t n + c) ∧
    ComputableInO P encTripleBits encBool
      (fun p => p.1.length + t p.1.length + p.2.1.length + p.2.2.length)
      (fun p => p.1.length + t p.1.length + p.2.1.length + p.2.2.length) ∧
    IsO2Verifier ℓ P L}

/-- Unfolding membership in `O2TIME t`. -/
theorem mem_O2TIME_iff {t : ℕ → ℕ} {L : Language Bool} :
    L ∈ O2TIME t ↔ ∃ (ℓ : ℕ → ℕ) (c : ℕ) (P : List Bool × List Bool × List Bool → Bool),
      (∀ n, ℓ n ≤ c * t n + c) ∧
      ComputableInO P encTripleBits encBool
        (fun p => p.1.length + t p.1.length + p.2.1.length + p.2.2.length)
        (fun p => p.1.length + t p.1.length + p.2.1.length + p.2.2.length) ∧
      IsO2Verifier ℓ P L :=
  Iff.rfl

/-- **Oblivious symmetric polynomial time `O₂P`** = `⋃ k, O₂TIME[n^k]`. -/
def O2P : Set (Language Bool) := ⋃ k, O2TIME fun n => n ^ k

/-- Unfolding membership in `O2P`. -/
theorem mem_O2P_iff {L : Language Bool} : L ∈ O2P ↔ ∃ k, L ∈ O2TIME fun n => n ^ k :=
  Set.mem_iUnion

/-- **Oblivious symmetric linear-exponential time `O₂E`** = `⋃ k, O₂TIME[2^(k * n)]`. -/
def O2E : Set (Language Bool) := ⋃ k, O2TIME fun n => 2 ^ (k * n)

/-- Unfolding membership in `O2E`. -/
theorem mem_O2E_iff {L : Language Bool} : L ∈ O2E ↔ ∃ k, L ∈ O2TIME fun n => 2 ^ (k * n) :=
  Set.mem_iUnion

/-- An oblivious `NP` verifier for `L` with polynomial certificate length `p`. -/
@[expose] def IsONPVerifier (p : Polynomial ℕ) (V : List Bool × List Bool → Bool)
    (L : Language Bool) : Prop :=
  (∀ n : ℕ, ∃ wStar : List Bool, wStar.length = p.eval n ∧
    ∀ x : List Bool, x.length = n → x ∈ L → V (x, wStar) = true) ∧
  (∀ x : List Bool, x ∉ L → ∀ w : List Bool, w.length = p.eval x.length → V (x, w) = false)

/-- **Oblivious nondeterministic polynomial time `ONP`**. -/
def ONP : Set (Language Bool) :=
  {L | ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    ComputableInPolyTime V (encPair encBits encBits) encBool ∧ IsONPVerifier p V L}

/-- Unfolding membership in `ONP`. -/
theorem mem_ONP_iff {L : Language Bool} :
    L ∈ ONP ↔ ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
      ComputableInPolyTime V (encPair encBits encBits) encBool ∧ IsONPVerifier p V L :=
  Iff.rfl

/-- **Complement of oblivious nondeterministic polynomial time `coONP`**. -/
def coONP : Set (Language Bool) := {L | Lᶜ ∈ ONP}

/-- Unfolding membership in `coONP`. -/
theorem mem_coONP_iff {L : Language Bool} : L ∈ coONP ↔ Lᶜ ∈ ONP :=
  Iff.rfl

/-- Complementing a language sends `ONP` to `coONP` and conversely. -/
@[simp] theorem compl_mem_coONP_iff {L : Language Bool} : Lᶜ ∈ coONP ↔ L ∈ ONP := by
  simp [mem_coONP_iff]

/-- A predicate `R(x, u, v)` defines a linear-ordering principle witness for `L` with polynomial
length `p`. -/
@[expose] def IsL2POrder (p : Polynomial ℕ) (R : List Bool × List Bool × List Bool → Bool)
    (L : Language Bool) : Prop :=
  ∀ x : List Bool,
    1 ≤ p.eval x.length ∧
    (∀ u, u.length = p.eval x.length → R (x, u, u) = true) ∧
    (∀ u v, u.length = p.eval x.length → v.length = p.eval x.length →
      R (x, u, v) = true → R (x, v, u) = true → u = v) ∧
    (∀ u v w, u.length = p.eval x.length → v.length = p.eval x.length →
      w.length = p.eval x.length → R (x, u, v) = true → R (x, v, w) = true →
      R (x, u, w) = true) ∧
    (∀ u v, u.length = p.eval x.length → v.length = p.eval x.length →
      R (x, u, v) = true ∨ R (x, v, u) = true) ∧
    (∃ m : List Bool, m.length = p.eval x.length ∧
      (∀ u, u.length = p.eval x.length → R (x, m, u) = true) ∧
      (x ∈ L ↔ m.headD false = true))

/-- **The linear-ordering complexity class `L₂P`**. -/
def L2P : Set (Language Bool) :=
  {L | ∃ (p : Polynomial ℕ) (R : List Bool × List Bool × List Bool → Bool),
    ComputableInPolyTime R encTripleBits encBool ∧ IsL2POrder p R L}

/-- Unfolding membership in `L2P`. -/
theorem mem_L2P_iff {L : Language Bool} :
    L ∈ L2P ↔ ∃ (p : Polynomial ℕ) (R : List Bool × List Bool × List Bool → Bool),
      ComputableInPolyTime R encTripleBits encBool ∧ IsL2POrder p R L :=
  Iff.rfl

/-! ### Monotonicity, basic inclusions, and complement closure -/

private theorem exists_le_mul_add_of_eventually_le {t₁ t₂ : ℕ → ℕ}
    (h : ∀ᶠ n in atTop, t₁ n ≤ t₂ n) : ∃ C, ∀ n, t₁ n ≤ C * t₂ n + C := by
  rw [Filter.eventually_atTop] at h
  obtain ⟨N, hN⟩ := h
  refine ⟨(Finset.range N).sup t₁ + 1, fun n => ?_⟩
  by_cases hn : N ≤ n
  · have := hN n hn
    have : t₂ n ≤ ((Finset.range N).sup t₁ + 1) * t₂ n :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    omega
  · have hle : t₁ n ≤ (Finset.range N).sup t₁ :=
      Finset.le_sup (f := t₁) (Finset.mem_range.mpr (by omega))
    omega

/-- `S2TIME` absorbs constant factors and additive constants. -/
theorem S2TIME_mono_of_le_mul_add {t₁ t₂ : ℕ → ℕ} {C : ℕ}
    (h : ∀ n, t₁ n ≤ C * t₂ n + C) : S2TIME t₁ ⊆ S2TIME t₂ := by
  rintro L ⟨ℓ, c, P, hℓ, hP, hV⟩
  refine ⟨ℓ, c * C + c, P, fun n => ?_, ?_, hV⟩
  · have := h n; have := hℓ n; nlinarith
  · refine hP.mono (C + 1) (fun p => ?_) (fun p => ?_) <;>
      · have := h p.1.length; nlinarith

/-- Pointwise monotonicity of `S2TIME`. -/
@[gcongr] theorem S2TIME_mono_le {t₁ t₂ : ℕ → ℕ} (h : t₁ ≤ t₂) : S2TIME t₁ ⊆ S2TIME t₂ :=
  S2TIME_mono_of_le_mul_add (C := 1) fun n => by have hn : t₁ n ≤ t₂ n := h n; omega

/-- Pointwise monotonicity of `O2TIME`. -/
@[gcongr] theorem O2TIME_mono_le {t₁ t₂ : ℕ → ℕ} (h : t₁ ≤ t₂) : O2TIME t₁ ⊆ O2TIME t₂ := by
  rintro L ⟨ℓ, c, P, hℓ, hP, hV⟩
  refine ⟨ℓ, c, P, fun n => (hℓ n).trans (Nat.add_le_add_right (Nat.mul_le_mul_left c (h n)) c),
    ?_, hV⟩
  exact hP.mono 1 (fun p => by have hp : t₁ p.1.length ≤ t₂ p.1.length := h p.1.length; omega)
    (fun p => by have hp : t₁ p.1.length ≤ t₂ p.1.length := h p.1.length; omega)

/-- `S2TIME` is monotone in the time bound. -/
theorem S2TIME_mono {t₁ t₂ : ℕ → ℕ} (h : ∀ n, t₁ n ≤ t₂ n) : S2TIME t₁ ⊆ S2TIME t₂ :=
  S2TIME_mono_of_le_mul_add (C := 1) fun n => by have := h n; omega

/-- `S2TIME` depends only on the eventual growth of the time bound. -/
theorem S2TIME_mono_of_eventually_le {t₁ t₂ : ℕ → ℕ}
    (h : ∀ᶠ n in atTop, t₁ n ≤ t₂ n) : S2TIME t₁ ⊆ S2TIME t₂ :=
  let ⟨_, hC⟩ := exists_le_mul_add_of_eventually_le h
  S2TIME_mono_of_le_mul_add hC

/-- `O2TIME` absorbs constant factors and additive constants. -/
theorem O2TIME_mono_of_le_mul_add {t₁ t₂ : ℕ → ℕ} {C : ℕ}
    (h : ∀ n, t₁ n ≤ C * t₂ n + C) : O2TIME t₁ ⊆ O2TIME t₂ := by
  rintro L ⟨ℓ, c, P, hℓ, hP, hV⟩
  refine ⟨ℓ, c * C + c, P, fun n => ?_, ?_, hV⟩
  · have := h n; have := hℓ n; nlinarith
  · refine hP.mono (C + 1) (fun p => ?_) (fun p => ?_) <;>
      · have := h p.1.length; nlinarith

/-- `O2TIME` is monotone in the time bound. -/
theorem O2TIME_mono {t₁ t₂ : ℕ → ℕ} (h : ∀ n, t₁ n ≤ t₂ n) : O2TIME t₁ ⊆ O2TIME t₂ :=
  O2TIME_mono_of_le_mul_add (C := 1) fun n => by have := h n; omega

/-- `O2TIME` depends only on the eventual growth of the time bound. -/
theorem O2TIME_mono_of_eventually_le {t₁ t₂ : ℕ → ℕ}
    (h : ∀ᶠ n in atTop, t₁ n ≤ t₂ n) : O2TIME t₁ ⊆ O2TIME t₂ :=
  let ⟨_, hC⟩ := exists_le_mul_add_of_eventually_le h
  O2TIME_mono_of_le_mul_add hC

/-- Every oblivious symmetric verifier is in particular a symmetric verifier. -/
theorem IsO2Verifier.isS2Verifier {ℓ : ℕ → ℕ} {P : List Bool × List Bool × List Bool → Bool}
    {L : Language Bool} (h : IsO2Verifier ℓ P L) : IsS2Verifier ℓ P L :=
  ⟨fun x hx => let ⟨yStar, _, hy, _, hY, _⟩ := h x.length; ⟨yStar, hy, hY x rfl hx⟩,
   fun x hx => let ⟨_, zStar, _, hz, _, hZ⟩ := h x.length; ⟨zStar, hz, hZ x rfl hx⟩⟩

/-- `O₂TIME[t] ⊆ S₂TIME[t]`. -/
theorem O2TIME_subset_S2TIME (t : ℕ → ℕ) : O2TIME t ⊆ S2TIME t :=
  fun _ ⟨ℓ, c, P, hℓ, hP, hV⟩ => ⟨ℓ, c, P, hℓ, hP, hV.isS2Verifier⟩

/-- `O₂P ⊆ S₂P`. -/
theorem O2P_subset_S2P : O2P ⊆ S2P := by
  rintro L hL
  obtain ⟨k, hk⟩ := mem_O2P_iff.mp hL
  exact mem_S2P_iff.mpr ⟨k, O2TIME_subset_S2TIME _ hk⟩

/-- `O₂E ⊆ S₂E`. -/
theorem O2E_subset_S2E : O2E ⊆ S2E := by
  rintro L hL
  obtain ⟨k, hk⟩ := mem_O2E_iff.mp hL
  exact mem_S2E_iff.mpr ⟨k, O2TIME_subset_S2TIME _ hk⟩

private theorem computableInO_swap_not {P : List Bool × List Bool × List Bool → Bool} {t : ℕ → ℕ}
    (hP : ComputableInO P encTripleBits encBool
      (fun p => p.1.length + t p.1.length + p.2.1.length + p.2.2.length)
      (fun p => p.1.length + t p.1.length + p.2.1.length + p.2.2.length)) :
    ComputableInO (fun p : List Bool × List Bool × List Bool => !P (p.1, p.2.2, p.2.1))
      encTripleBits encBool
      (fun p => p.1.length + t p.1.length + p.2.1.length + p.2.2.length)
      (fun p => p.1.length + t p.1.length + p.2.1.length + p.2.2.length) := by
  have hx := ComputableInO.fst encBits (encPair encBits encBits)
  have hyz := ComputableInO.snd encBits (encPair encBits encBits)
  have hy := (ComputableInO.fst encBits encBits).comp_linear hyz
  have hz := (ComputableInO.snd encBits encBits).comp_linear hyz
  have hswap := hx.prod (hz.prod hy)
  have hnot : ComputableInO (fun b : Bool => !b) encBool encBool
      (fun b => (encBool b).length) (fun b => (encBool b).length) :=
    ComputableInO.of_linear (ComputableInDegree.of_finite (fun b : Bool => !b))
  have hcomp := hnot.comp_linear (hP.comp hswap)
  refine hcomp.mono 8 (fun p => ?_) (fun p => ?_) <;>
    · simp only [Function.comp_apply, length_encPair, encBits_apply]; omega

/-- `S₂TIME[t]` is closed under complement. -/
theorem S2TIME_compl {t : ℕ → ℕ} {L : Language Bool} (hL : L ∈ S2TIME t) : Lᶜ ∈ S2TIME t := by
  obtain ⟨ℓ, c, P, hℓ, hP, hY, hZ⟩ := hL
  refine ⟨ℓ, c, fun p => !P (p.1, p.2.2, p.2.1), hℓ, computableInO_swap_not hP, ?_, ?_⟩
  · intro x hx
    obtain ⟨z, hz, h⟩ := hZ x hx
    exact ⟨z, hz, fun y hy => by simp [h y hy]⟩
  · intro x hx
    have hx' : x ∈ L := by by_contra hnot; exact hx hnot
    obtain ⟨y, hy, h⟩ := hY x hx'
    exact ⟨y, hy, fun z hz => by simp [h z hz]⟩

/-- `O₂TIME[t]` is closed under complement. -/
theorem O2TIME_compl {t : ℕ → ℕ} {L : Language Bool} (hL : L ∈ O2TIME t) : Lᶜ ∈ O2TIME t := by
  obtain ⟨ℓ, c, P, hℓ, hP, hV⟩ := hL
  refine ⟨ℓ, c, fun p => !P (p.1, p.2.2, p.2.1), hℓ, computableInO_swap_not hP, fun n => ?_⟩
  obtain ⟨yStar, zStar, hy, hz, hY, hZ⟩ := hV n
  refine ⟨zStar, yStar, hz, hy, ?_, ?_⟩
  · intro x hx hmem z hzl
    simp [hZ x hx hmem z hzl]
  · intro x hx hmem y hyl
    have hmem' : x ∈ L := by by_contra hnot; exact hmem hnot
    simp [hY x hx hmem' y hyl]

/-- `O₂P` is closed under complement. -/
theorem O2P_compl {L : Language Bool} (hL : L ∈ O2P) : Lᶜ ∈ O2P :=
  let ⟨k, hk⟩ := mem_O2P_iff.mp hL
  mem_O2P_iff.mpr ⟨k, O2TIME_compl hk⟩

/-- `DTIME[t] ⊆ O₂TIME[t]` (with empty witnesses). -/
theorem DTIME_subset_O2TIME (t : ℕ → ℕ) :
    (Cslib.Complexity.DTIME encBits t : Set (Language Bool)) ⊆ O2TIME t := by
  intro L hL
  have hdec := computableInO_indicator_of_mem_DTIME (A := (L : Set (List Bool))) hL
  have hx := ComputableInO.fst encBits (encPair encBits encBits)
  have hP : ComputableInO
      (fun p : List Bool × List Bool × List Bool => indicator (L : Set (List Bool)) p.1)
      encTripleBits encBool
      (fun p => p.1.length + t p.1.length + p.2.1.length + p.2.2.length)
      (fun p => p.1.length + t p.1.length + p.2.1.length + p.2.2.length) := by
    refine (hdec.comp hx).mono 4 (fun p => ?_) (fun p => ?_) <;>
      · simp only [length_encPair, encBits_apply]; omega
  refine ⟨fun _ => 0, 0, fun p => indicator (L : Set (List Bool)) p.1, fun _ => Nat.zero_le _, hP,
    fun n => ?_⟩
  refine ⟨[], [], rfl, rfl, fun x _ hx _ _ => ?_, fun x _ hx _ _ => ?_⟩
  · change indicator (L : Set (List Bool)) x = true
    unfold indicator
    split_ifs with h
    · rfl
    · exact absurd hx h
  · change indicator (L : Set (List Bool)) x = false
    unfold indicator
    split_ifs with h
    · exact absurd h hx
    · rfl

/-- `P ⊆ O₂P`. -/
theorem P_subset_O2P : (Cslib.Complexity.P encBits : Set (Language Bool)) ⊆ O2P := by
  intro L hL
  obtain ⟨k, hk⟩ := mem_P_iff_exists_mem_DTIME.mp hL
  exact mem_O2P_iff.mpr ⟨k, DTIME_subset_O2TIME _ hk⟩

/-- `E ⊆ O₂E`. -/
theorem E_subset_O2E : (Cslib.Complexity.E encBits : Set (Language Bool)) ⊆ O2E := by
  intro L hL
  obtain ⟨k, hk⟩ := mem_E_iff.mp hL
  exact mem_O2E_iff.mpr ⟨k, DTIME_subset_O2TIME _ hk⟩

/-- `ONP ⊆ NP`. -/
theorem ONP_subset_NP : (ONP : Set (Set (List Bool))) ⊆ Cslib.Complexity.NP encBits := by
  rintro L ⟨p, V, hV, hY, hN⟩
  refine ⟨p, V, hV, fun x => ⟨fun hx => ?_, fun ⟨w, hw, hVw⟩ => ?_⟩⟩
  · obtain ⟨wStar, hw, h⟩ := hY x.length
    exact ⟨wStar, hw, h x rfl hx⟩
  · by_contra hx
    have := hN x hx w hw
    rw [hVw] at this
    exact Bool.noConfusion this

/-- `coONP ⊆ coNP`. -/
theorem coONP_subset_coNP : (coONP : Set (Set (List Bool))) ⊆ Cslib.Complexity.coNP encBits :=
  fun _ hL => ONP_subset_NP hL

private theorem exists_poly_le_mul_pow_add (p : Polynomial ℕ) :
    ∃ C d : ℕ, ∀ n, p.eval n ≤ C * n ^ d + C := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨C₁, d₁, h₁⟩ := ih₁
    obtain ⟨C₂, d₂, h₂⟩ := ih₂
    refine ⟨2 * (C₁ + C₂), max d₁ d₂, fun n => ?_⟩
    rw [Polynomial.eval_add]
    have ha := h₁ n
    have hb := h₂ n
    rcases n with _ | m
    · rcases d₁ with _ | d₁ <;> rcases d₂ with _ | d₂ <;> simp at ha hb ⊢ <;> omega
    · have hp1 : (m + 1) ^ d₁ ≤ (m + 1) ^ max d₁ d₂ :=
        Nat.pow_le_pow_right (Nat.succ_pos m) (le_max_left d₁ d₂)
      have hp2 : (m + 1) ^ d₂ ≤ (m + 1) ^ max d₁ d₂ :=
        Nat.pow_le_pow_right (Nat.succ_pos m) (le_max_right d₁ d₂)
      nlinarith
  | monomial k a =>
    refine ⟨a, k, fun n => ?_⟩
    rw [Polynomial.eval_monomial]
    exact Nat.le_add_right _ _

private theorem computableInPolyTime_polyEval (p : Polynomial ℕ) :
    ComputableInPolyTime (fun n : ℕ => p.eval n) encNat encNat := by
  induction p using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ =>
    convert computableInDegree_add.computableInPolyTime.comp (ih₁.prod ih₂) using 1
    funext n; simp [Polynomial.eval_add]
  | monomial e a =>
    have hpow : ∀ m : ℕ, ComputableInPolyTime (fun n : ℕ => n ^ m) encNat encNat := by
      intro m
      induction m with
      | zero => simpa using ComputableInPolyTime.const (encIn := encNat) (encOut := encNat) 1
      | succ m ihm =>
        have hid : ComputableInPolyTime (fun n : ℕ => n) encNat encNat :=
          (ComputableInDegree.of_eq (f := fun n : ℕ => n) (encIn := encNat) (encMid := encNat)
            fun _ => rfl).computableInPolyTime
        convert computableInDegree_mul.computableInPolyTime.comp (ihm.prod hid) using 1
        funext n; simp [pow_succ]
    convert computableInDegree_mul.computableInPolyTime.comp
      ((ComputableInPolyTime.const a).prod (hpow e)) using 1
    funext n; simp [Polynomial.eval_monomial]

private theorem computableInO_polyEval_length (p : Polynomial ℕ) :
    ComputableInO (fun x : List Bool => p.eval x.length) encBits encNat
      (fun x => x.length + 1) (fun x => x.length + 1) :=
  ((computableInO_of_computableInPolyTime_encNat (computableInPolyTime_polyEval p)).comp
    ComputableInO.lengthNat).mono 2 (fun x => by omega) (fun x => by omega)

private theorem computableInO_check_snd_fst_len (p : Polynomial ℕ) :
    ComputableInO
      (fun q : List Bool × List Bool × List Bool => decide (q.2.1.length = p.eval q.1.length))
      encTripleBits encBool
      (fun q => q.1.length + q.2.1.length + q.2.2.length)
      (fun q => q.1.length + q.2.1.length + q.2.2.length) := by
  have hx := ComputableInO.fst encBits (encPair encBits encBits)
  have hy := (ComputableInO.fst encBits encBits).comp_linear
    (ComputableInO.snd encBits (encPair encBits encBits))
  have hly := ComputableInO.lengthNat.comp hy
  have hpeval := computableInO_polyEval_length p
  obtain ⟨C2, hC2⟩ := hpeval.length_le
  have hpx := hpeval.comp hx
  have heq := (computableInO_eq_linear encNat).comp (hly.prod hpx)
  refine heq.mono (C2 * 4 + 12) (fun q => ?_) (fun q => ?_) <;>
    · simp only [Function.comp_apply, length_encPair, encBits_apply]
      have h1 := Universal.length_encNat_le q.2.1.length
      have h2 := hC2 q.1
      nlinarith

private theorem computableInO_check_snd_snd_len (p : Polynomial ℕ) :
    ComputableInO
      (fun q : List Bool × List Bool × List Bool => decide (q.2.2.length = p.eval q.1.length))
      encTripleBits encBool
      (fun q => q.1.length + q.2.1.length + q.2.2.length)
      (fun q => q.1.length + q.2.1.length + q.2.2.length) := by
  have hx := ComputableInO.fst encBits (encPair encBits encBits)
  have hz := (ComputableInO.snd encBits encBits).comp_linear
    (ComputableInO.snd encBits (encPair encBits encBits))
  have hlz := ComputableInO.lengthNat.comp hz
  have hpeval := computableInO_polyEval_length p
  obtain ⟨C2, hC2⟩ := hpeval.length_le
  have hpx := hpeval.comp hx
  have heq := (computableInO_eq_linear encNat).comp (hlz.prod hpx)
  refine heq.mono (C2 * 4 + 12) (fun q => ?_) (fun q => ?_) <;>
    · simp only [Function.comp_apply, length_encPair, encBits_apply]
      have h1 := Universal.length_encNat_le q.2.2.length
      have h2 := hC2 q.1
      nlinarith

private lemma poly_power_bound {B dp d x y : ℕ} (harg : y ≤ B * x ^ dp + B) :
    (y + 1) ^ d ≤ (3 * (B + 2)) ^ max d 1 * x ^ (max dp 1 * max d 1) +
      (3 * (B + 2)) ^ max d 1 := by
  have hdp : x ^ dp ≤ x ^ max dp 1 + 1 := by
    rcases x with _ | m
    · rcases dp with _ | dp <;> simp
    · exact (Nat.pow_le_pow_right (Nat.succ_pos m) (le_max_left dp 1)).trans (Nat.le_add_right _ _)
  have hmul_dp : B * x ^ dp ≤ B * x ^ max dp 1 + B := by
    calc B * x ^ dp ≤ B * (x ^ max dp 1 + 1) := Nat.mul_le_mul_left B hdp
      _ = B * x ^ max dp 1 + B := by ring
  have hbase : y + 1 ≤ (B + 1) * x ^ max dp 1 + (2 * B + 1) := by
    have : B * x ^ max dp 1 ≤ (B + 1) * x ^ max dp 1 := Nat.mul_le_mul_right _ (Nat.le_succ B)
    omega
  have hstep : (y + 1) ^ d ≤ ((B + 1) * x ^ max dp 1 + (2 * B + 1)) ^ max d 1 :=
    (Nat.pow_le_pow_left hbase d).trans (Nat.pow_le_pow_right (by omega) (le_max_left d 1))
  refine hstep.trans ?_
  rcases x with _ | m
  · have hm : 0 ^ max dp 1 = 0 := Nat.zero_pow (by omega)
    rw [hm]
    have h1 : (B + 1) * 0 + (2 * B + 1) ≤ 3 * (B + 2) := by omega
    exact (Nat.pow_le_pow_left h1 _).trans (Nat.le_add_left _ _)
  · have hpos : 1 ≤ (m + 1) ^ max dp 1 := Nat.one_le_pow _ _ (Nat.succ_pos m)
    have h1 : (B + 1) * (m + 1) ^ max dp 1 + (2 * B + 1) ≤
        3 * (B + 2) * (m + 1) ^ max dp 1 := by nlinarith
    calc ((B + 1) * (m + 1) ^ max dp 1 + (2 * B + 1)) ^ max d 1
        ≤ (3 * (B + 2) * (m + 1) ^ max dp 1) ^ max d 1 := Nat.pow_le_pow_left h1 _
      _ = (3 * (B + 2)) ^ max d 1 * ((m + 1) ^ max dp 1) ^ max d 1 := mul_pow _ _ _
      _ = (3 * (B + 2)) ^ max d 1 * (m + 1) ^ (max dp 1 * max d 1) := by rw [← pow_mul]
      _ ≤ _ := Nat.le_add_right _ _

private lemma triple_poly_ite_bound {A K x xD y z : ℕ} (hAK : A ≤ K) (h16 : 16 ≤ K) :
    x + y + z + (2 * x + 1 + (2 * y + 1 + z)) + (A * xD + A) ≤
      (2 * K) * (x + xD + y + z + 1) := by
  have hmul : A * xD ≤ K * xD := Nat.mul_le_mul_right xD hAK
  have he : (2 * K) * (x + xD + y + z + 1) =
      2 * K * x + 2 * (K * xD) + 2 * K * y + 2 * K * z + 2 * K := by ring
  rw [he]
  have hx : 3 * x ≤ 2 * K * x := Nat.mul_le_mul_right x (by omega)
  have hy : 3 * y ≤ 2 * K * y := Nat.mul_le_mul_right y (by omega)
  have hz : 2 * z ≤ 2 * K * z := Nat.mul_le_mul_right z (by omega)
  omega

/-- `ONP ⊆ O₂P`. -/
theorem ONP_subset_O2P : ONP ⊆ O2P := by
  rintro L ⟨p, V, hV, hY, hN⟩
  obtain ⟨Cp, dp, hCp⟩ := exists_poly_le_mul_pow_add p
  obtain ⟨c, d, k, State, hfin, tm, htm⟩ := Internal.NormalForm.polyTime hV
  have hproj : ComputableInO (fun q : List Bool × List Bool × List Bool => (q.1, q.2.1))
      encTripleBits (encPair encBits encBits)
      (fun q => (encTripleBits q).length) (fun q => (encTripleBits q).length) :=
    ((ComputableInO.fst encBits (encPair encBits encBits)).prod
      ((ComputableInO.fst encBits encBits).comp_linear
        (ComputableInO.snd encBits (encPair encBits encBits)))).mono 2
      (fun q => by simp only [length_encPair]; omega)
      (fun q => by simp only [length_encPair]; omega)
  have hV_O : ComputableInO V (encPair encBits encBits) encBool
      (fun q => ((encPair encBits encBits q).length + 1) ^ d)
      (fun q => ((encPair encBits encBits q).length + 1) ^ d) :=
    ComputableInO.of_bounds ⟨k, State, hfin, tm, fun q => (htm q).computesInTimeAndSpace⟩ (c + 1)
      (fun q => by
        have : 1 ≤ ((encPair encBits encBits q).length + 1) ^ d :=
          Nat.one_le_pow _ _ (Nat.succ_pos _)
        nlinarith)
      (fun q => by
        have : 1 ≤ ((encPair encBits encBits q).length + 1) ^ d :=
          Nat.one_le_pow _ _ (Nat.succ_pos _)
        nlinarith)
      (fun q => by
        simp only [encBool_apply, List.length_singleton]
        exact (Nat.le_mul_of_pos_left 1 (Nat.succ_pos c)).trans
          (Nat.mul_le_mul_left _ (Nat.succ_pos _)))
  let D := max dp 1 * max d 1
  let P : List Bool × List Bool × List Bool → Bool :=
    fun q => if decide (q.2.1.length = p.eval q.1.length) then V (q.1, q.2.1) else false
  have hP_ite := (computableInO_check_snd_fst_len p).ite (hV_O.comp hproj)
    (ComputableInO.constZero false)
  have hP : ComputableInO P encTripleBits encBool
      (fun q => q.1.length + q.1.length ^ D + q.2.1.length + q.2.2.length)
      (fun q => q.1.length + q.1.length ^ D + q.2.1.length + q.2.2.length) := by
    let B := 2 * Cp + 3
    let K := (3 * (B + 2)) ^ max d 1 + 16
    refine hP_ite.mono (2 * K) (fun q => ?_) (fun q => ?_)
    · simp only [length_encPair, encBits_apply]
      split_ifs with hlen
      · have hlen' : q.2.1.length = p.eval q.1.length := of_decide_eq_true hlen
        have hpx : q.2.1.length ≤ Cp * q.1.length ^ dp + Cp := hlen' ▸ hCp q.1.length
        have hdp : q.1.length ^ dp ≤ q.1.length ^ max dp 1 + 1 := by
          rcases q.1.length with _ | m
          · rcases dp with _ | dp <;> simp
          · exact (Nat.pow_le_pow_right (Nat.succ_pos m) (le_max_left dp 1)).trans
              (Nat.le_add_right _ _)
        have h1 : q.1.length ≤ q.1.length ^ max dp 1 := Nat.le_self_pow (by omega) _
        have harg : 2 * q.1.length + 1 + q.2.1.length ≤
            B * q.1.length ^ max dp 1 + B := by dsimp [B]; nlinarith
        have hpb := poly_power_bound (B := B) (dp := max dp 1) (d := d)
          (x := q.1.length) (y := 2 * q.1.length + 1 + q.2.1.length) harg
        have hmax : max (max dp 1) 1 = max dp 1 := by omega
        rw [hmax] at hpb
        have htri := triple_poly_ite_bound (A := (3 * (B + 2)) ^ max d 1) (K := K)
          (x := q.1.length) (xD := q.1.length ^ D) (y := q.2.1.length) (z := q.2.2.length)
          (by dsimp [K]; omega) (by dsimp [K]; omega)
        dsimp only [D] at htri ⊢
        omega
      · have htri := triple_poly_ite_bound (A := 0) (K := K)
          (x := q.1.length) (xD := q.1.length ^ D) (y := q.2.1.length) (z := q.2.2.length)
          (Nat.zero_le _) (by dsimp [K]; omega)
        omega
    · simp only [length_encPair, encBits_apply]
      split_ifs with hlen
      · have hlen' : q.2.1.length = p.eval q.1.length := of_decide_eq_true hlen
        have hpx : q.2.1.length ≤ Cp * q.1.length ^ dp + Cp := hlen' ▸ hCp q.1.length
        have hdp : q.1.length ^ dp ≤ q.1.length ^ max dp 1 + 1 := by
          rcases q.1.length with _ | m
          · rcases dp with _ | dp <;> simp
          · exact (Nat.pow_le_pow_right (Nat.succ_pos m) (le_max_left dp 1)).trans
              (Nat.le_add_right _ _)
        have h1 : q.1.length ≤ q.1.length ^ max dp 1 := Nat.le_self_pow (by omega) _
        have harg : 2 * q.1.length + 1 + q.2.1.length ≤
            B * q.1.length ^ max dp 1 + B := by dsimp [B]; nlinarith
        have hpb := poly_power_bound (B := B) (dp := max dp 1) (d := d)
          (x := q.1.length) (y := 2 * q.1.length + 1 + q.2.1.length) harg
        have hmax : max (max dp 1) 1 = max dp 1 := by omega
        rw [hmax] at hpb
        have htri := triple_poly_ite_bound (A := (3 * (B + 2)) ^ max d 1) (K := K)
          (x := q.1.length) (xD := q.1.length ^ D) (y := q.2.1.length) (z := q.2.2.length)
          (by dsimp [K]; omega) (by dsimp [K]; omega)
        dsimp only [D] at htri ⊢
        omega
      · have htri := triple_poly_ite_bound (A := 0) (K := K)
          (x := q.1.length) (xD := q.1.length ^ D) (y := q.2.1.length) (z := q.2.2.length)
          (Nat.zero_le _) (by dsimp [K]; omega)
        omega
  refine mem_O2P_iff.mpr ⟨D, ⟨fun n => p.eval n, 2 * Cp + 1, P, fun n => ?_, hP, fun n => ?_⟩⟩
  · have h1 := hCp n
    rcases n with _ | m
    · rcases dp with _ | dp <;> simp at h1 ⊢ <;> omega
    · have hD : dp ≤ D := by
        dsimp only [D]
        exact (le_max_left dp 1).trans (Nat.le_mul_of_pos_right _ (by omega))
      have hpow : (m + 1) ^ dp ≤ (m + 1) ^ D := Nat.pow_le_pow_right (Nat.succ_pos m) hD
      have hmul1 : Cp * (m + 1) ^ dp ≤ Cp * (m + 1) ^ D := Nat.mul_le_mul_left Cp hpow
      have hmul2 : Cp * (m + 1) ^ D ≤ (2 * Cp + 1) * (m + 1) ^ D :=
        Nat.mul_le_mul_right _ (by omega)
      dsimp only
      omega
  · obtain ⟨wStar, hw, hW⟩ := hY n
    refine ⟨wStar, List.replicate (p.eval n) false, hw, List.length_replicate, ?_, ?_⟩
    · intro x hx hmem z _
      simp [P, hx, hw, hW x hx hmem]
    · intro x hx hmem y hy
      simp [P, hx, hy, hN x hmem y (by rw [hy, hx])]

/-- `coONP ⊆ O₂P`. -/
theorem coONP_subset_O2P : coONP ⊆ O2P := fun _ hL => by
  simpa using O2P_compl (ONP_subset_O2P hL)

/-- **`L₂P ⊆ S₂P`**: given a polynomial-time total order `R(x, ·, ·)` on `{0, 1}^{p(|x|)}`, the
symmetric verifier `P(x, y, z) := (|y| = p(|x|) ∧ |z| = p(|x|)) ∧ y.headD false ∧ R(x, y, z)`
witnesses `L ∈ S₂P`. -/
theorem L2P_subset_S2P : L2P ⊆ S2P := by
  rintro L ⟨p, R, hR, hord⟩
  obtain ⟨Cp, dp, hCp⟩ := exists_poly_le_mul_pow_add p
  have hP0 : ComputableInPolyTime (fun q : List Bool × List Bool × List Bool =>
      q.2.1.headD false && R q) encTripleBits encBool := by
    have hhead : ComputableInPolyTime (fun q : List Bool × List Bool × List Bool =>
        q.2.1.headD false) encTripleBits encBool := by
      have hy : ComputableInDegree (fun q : List Bool × List Bool × List Bool => q.2.1)
          encTripleBits encBits 1 1 :=
        (ComputableInDegree.fst encBits encBits).comp
          (ComputableInDegree.snd encBits (encPair encBits encBits))
      have hhd : ComputableInDegree (fun w : List Bool => w.headD false) encBits encBool 1 1 :=
        (ComputableInDegree.headD (enc₁ := encBool) false).mono
      exact (hhd.comp hy).computableInPolyTime
    exact ComputableInPolyTime.bool_and.comp (hhead.prod hR)
  obtain ⟨c, d, k, State, hfin, tm, htm⟩ := Internal.NormalForm.polyTime hP0
  have hP0_O : ComputableInO (fun q : List Bool × List Bool × List Bool =>
      q.2.1.headD false && R q) encTripleBits encBool
      (fun q => ((encTripleBits q).length + 1) ^ d)
      (fun q => ((encTripleBits q).length + 1) ^ d) :=
    ComputableInO.of_bounds ⟨k, State, hfin, tm, fun q => (htm q).computesInTimeAndSpace⟩ (c + 1)
      (fun q => by
        have : 1 ≤ ((encTripleBits q).length + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
        nlinarith)
      (fun q => by
        have : 1 ≤ ((encTripleBits q).length + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
        nlinarith)
      (fun q => by
        simp only [encBool_apply, List.length_singleton]
        exact (Nat.le_mul_of_pos_left 1 (Nat.succ_pos c)).trans
          (Nat.mul_le_mul_left _ (Nat.succ_pos _)))
  have hboth : ComputableInO
      (fun q : List Bool × List Bool × List Bool =>
        decide (q.2.1.length = p.eval q.1.length) && decide (q.2.2.length = p.eval q.1.length))
      encTripleBits encBool
      (fun q => q.1.length + q.2.1.length + q.2.2.length)
      (fun q => q.1.length + q.2.1.length + q.2.2.length) := by
    have hand : ComputableInO (fun b : Bool × Bool => b.1 && b.2) (encPair encBool encBool) encBool
        (fun b => (encPair encBool encBool b).length)
        (fun b => (encPair encBool encBool b).length) :=
      ComputableInO.of_linear (ComputableInDegree.of_finite (fun b : Bool × Bool => b.1 && b.2))
    exact (hand.comp_linear
      ((computableInO_check_snd_fst_len p).prod (computableInO_check_snd_snd_len p))).mono 2
      (fun _ => by omega) (fun _ => by omega)
  let D := max dp 1 * max d 1
  let P : List Bool × List Bool × List Bool → Bool :=
    fun q =>
      if decide (q.2.1.length = p.eval q.1.length) && decide (q.2.2.length = p.eval q.1.length) then
        q.2.1.headD false && R q
      else false
  have hP_ite := hboth.ite hP0_O (ComputableInO.constZero false)
  have hP : ComputableInO P encTripleBits encBool
      (fun q => q.1.length + q.1.length ^ D + q.2.1.length + q.2.2.length)
      (fun q => q.1.length + q.1.length ^ D + q.2.1.length + q.2.2.length) := by
    let B := 6 * Cp + 6
    let K := (3 * (B + 2)) ^ max d 1 + 16
    refine hP_ite.mono (2 * K) (fun q => ?_) (fun q => ?_)
    · simp only [length_encPair, encBits_apply]
      split_ifs with hlen
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hlen
        have hyx : q.2.1.length ≤ Cp * q.1.length ^ dp + Cp := hlen.1 ▸ hCp q.1.length
        have hzx : q.2.2.length ≤ Cp * q.1.length ^ dp + Cp := hlen.2 ▸ hCp q.1.length
        have hdp : q.1.length ^ dp ≤ q.1.length ^ max dp 1 + 1 := by
          rcases q.1.length with _ | m
          · rcases dp with _ | dp <;> simp
          · exact (Nat.pow_le_pow_right (Nat.succ_pos m) (le_max_left dp 1)).trans
              (Nat.le_add_right _ _)
        have h1 : q.1.length ≤ q.1.length ^ max dp 1 := Nat.le_self_pow (by omega) _
        have harg : 2 * q.1.length + 1 + (2 * q.2.1.length + 1 + q.2.2.length) ≤
            B * q.1.length ^ max dp 1 + B := by dsimp [B]; nlinarith
        have hpb := poly_power_bound (B := B) (dp := max dp 1) (d := d)
          (x := q.1.length) (y := 2 * q.1.length + 1 + (2 * q.2.1.length + 1 + q.2.2.length)) harg
        have hmax : max (max dp 1) 1 = max dp 1 := by omega
        rw [hmax] at hpb
        have htri := triple_poly_ite_bound (A := (3 * (B + 2)) ^ max d 1) (K := K)
          (x := q.1.length) (xD := q.1.length ^ D) (y := q.2.1.length) (z := q.2.2.length)
          (by dsimp [K]; omega) (by dsimp [K]; omega)
        dsimp only [D] at htri ⊢
        omega
      · have htri := triple_poly_ite_bound (A := 0) (K := K)
          (x := q.1.length) (xD := q.1.length ^ D) (y := q.2.1.length) (z := q.2.2.length)
          (Nat.zero_le _) (by dsimp [K]; omega)
        omega
    · simp only [length_encPair, encBits_apply]
      split_ifs with hlen
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hlen
        have hyx : q.2.1.length ≤ Cp * q.1.length ^ dp + Cp := hlen.1 ▸ hCp q.1.length
        have hzx : q.2.2.length ≤ Cp * q.1.length ^ dp + Cp := hlen.2 ▸ hCp q.1.length
        have hdp : q.1.length ^ dp ≤ q.1.length ^ max dp 1 + 1 := by
          rcases q.1.length with _ | m
          · rcases dp with _ | dp <;> simp
          · exact (Nat.pow_le_pow_right (Nat.succ_pos m) (le_max_left dp 1)).trans
              (Nat.le_add_right _ _)
        have h1 : q.1.length ≤ q.1.length ^ max dp 1 := Nat.le_self_pow (by omega) _
        have harg : 2 * q.1.length + 1 + (2 * q.2.1.length + 1 + q.2.2.length) ≤
            B * q.1.length ^ max dp 1 + B := by dsimp [B]; nlinarith
        have hpb := poly_power_bound (B := B) (dp := max dp 1) (d := d)
          (x := q.1.length) (y := 2 * q.1.length + 1 + (2 * q.2.1.length + 1 + q.2.2.length)) harg
        have hmax : max (max dp 1) 1 = max dp 1 := by omega
        rw [hmax] at hpb
        have htri := triple_poly_ite_bound (A := (3 * (B + 2)) ^ max d 1) (K := K)
          (x := q.1.length) (xD := q.1.length ^ D) (y := q.2.1.length) (z := q.2.2.length)
          (by dsimp [K]; omega) (by dsimp [K]; omega)
        dsimp only [D] at htri ⊢
        omega
      · have htri := triple_poly_ite_bound (A := 0) (K := K)
          (x := q.1.length) (xD := q.1.length ^ D) (y := q.2.1.length) (z := q.2.2.length)
          (Nat.zero_le _) (by dsimp [K]; omega)
        omega
  refine mem_S2P_iff.mpr ⟨D, ⟨fun n => p.eval n, 2 * Cp + 1, P, fun n => ?_, hP, ?_, ?_⟩⟩
  · have h1 := hCp n
    rcases n with _ | m
    · rcases dp with _ | dp <;> simp at h1 ⊢ <;> omega
    · have hD : dp ≤ D := by
        dsimp only [D]
        exact (le_max_left dp 1).trans (Nat.le_mul_of_pos_right _ (by omega))
      have hpow : (m + 1) ^ dp ≤ (m + 1) ^ D := Nat.pow_le_pow_right (Nat.succ_pos m) hD
      have hmul1 : Cp * (m + 1) ^ dp ≤ Cp * (m + 1) ^ D := Nat.mul_le_mul_left Cp hpow
      have hmul2 : Cp * (m + 1) ^ D ≤ (2 * Cp + 1) * (m + 1) ^ D :=
        Nat.mul_le_mul_right _ (by omega)
      dsimp only
      omega
  · intro x hx
    obtain ⟨_, _, _, _, _, m, hm, hmin, hiff⟩ := hord x
    refine ⟨m, hm, fun z hz => ?_⟩
    simp only [P, hm, hz, decide_true, Bool.and_self, ↓reduceIte, hiff.mp hx, hmin z hz]
  · intro x hx
    obtain ⟨_, _, hantisym, _, _, m, hm, hmin, hiff⟩ := hord x
    refine ⟨m, hm, fun y hy => ?_⟩
    simp only [P, hy, hm, decide_true, Bool.and_self, ↓reduceIte]
    by_cases hym : y = m
    · subst hym
      have hmf : y.headD false = false := Bool.eq_false_iff.mpr fun h => hx (hiff.mpr h)
      simp only [hmf, Bool.false_and]
    · have hRm : R (x, m, y) = true := hmin y hy
      have hRy : R (x, y, m) = false :=
        Bool.eq_false_iff.mpr fun h => hym (hantisym y m hy hm h hRm)
      simp [hRy]

/-! ### Circuit upper bounds for `O₂TIME` (`O₂TIME[t] ⊆ SIZEO[t log t]`) -/

private def hardwireTripleSubst (n : ℕ) (y z : List Bool) :
    Fin (2 * n + 1 + (2 * y.length + 1 + z.length)) → Fin n ⊕ Bool := fun j =>
  if h1 : j.val < 2 * n then
    if j.val % 2 = 0 then .inr true else .inl ⟨j.val / 2, by omega⟩
  else if h2 : j.val = 2 * n then .inr false
  else .inr ((frame y ++ z)[j.val - (2 * n + 1)]'(by
    have hj := j.isLt
    simp only [List.length_append, length_frame]; omega))

private lemma getElem_frame_ofFn {m : ℕ} (f : Fin m → Bool) (i : ℕ) (hi : i < 2 * m + 1) :
    (frame (List.ofFn f))[i]'(by simp [length_frame]; omega) =
      if h : i < 2 * m then if i % 2 = 0 then true else f ⟨i / 2, by omega⟩
      else false := by
  induction m generalizing i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; rfl
  | succ m ih =>
    rcases i with _ | _ | i
    · simp [List.ofFn_succ, frame_cons]
    · have hlt : 1 < 2 * (m + 1) := by omega
      simp [List.ofFn_succ, frame_cons, hlt]
    · have hget : (frame (List.ofFn f))[i + 2]'(by simp [length_frame]; omega) =
          (frame (List.ofFn fun k : Fin m => f k.succ))[i]'(by simp [length_frame]; omega) := by
        simp [List.ofFn_succ, frame_cons]
      rw [hget, ih (fun k => f k.succ) i (by omega)]
      have hmod : (i + 2) % 2 = i % 2 := by omega
      have hdiv : (i + 2) / 2 = i / 2 + 1 := by omega
      by_cases hlt : i < 2 * m
      · have hlt' : i + 2 < 2 * (m + 1) := by omega
        simp only [hlt, hlt', ↓reduceDIte, hmod]
        split_ifs with hev
        · rfl
        · congr 1; apply Fin.ext; simp [hdiv]
      · have hlt' : ¬ i + 2 < 2 * (m + 1) := by omega
        simp only [hlt, hlt', ↓reduceDIte]

private lemma ofFn_substitute_hardwireTripleSubst {n : ℕ} (y z : List Bool) (x : BitString n) :
    List.ofFn (substitute (hardwireTripleSubst n y z) x) = encTripleBits (List.ofFn x, y, z) := by
  refine List.ext_getElem ?_ fun i h1 h2 => ?_
  · simp [List.length_ofFn]
  · simp only [List.getElem_ofFn, substitute, hardwireTripleSubst, encTripleBits, encPair_apply,
      encBits_apply]
    by_cases ha : i < 2 * n
    · have hlt : i < (frame (List.ofFn x)).length := by simp [length_frame]; omega
      rw [List.getElem_append_left hlt, getElem_frame_ofFn x i (by omega)]
      simp only [ha, ↓reduceDIte]
      split_ifs <;> rfl
    · by_cases hb : i = 2 * n
      · have hlt : i < (frame (List.ofFn x)).length := by simp [length_frame]; omega
        rw [List.getElem_append_left hlt, getElem_frame_ofFn x i (by omega)]
        simp [hb]
      · have hge : (frame (List.ofFn x)).length ≤ i := by simp [length_frame]; omega
        rw [List.getElem_append_right hge]
        simp only [ha, hb, ↓reduceDIte, length_frame, List.length_ofFn, Sum.elim_inr, id_eq]

/-- **Circuit upper bound for `O₂TIME[t]`** (for arbitrary `t : ℕ → ℕ`):
every language in `O₂TIME[t]` has Boolean circuits of size
`O((n + t n + 1) * (Nat.log 2 (n + t n + 2) + 1))`. -/
theorem O2TIME_subset_SIZEO_add_mul_log (t : ℕ → ℕ) :
    O2TIME t ⊆ SIZEO (fun n => (n + t n + 1) * (Nat.log 2 (n + t n + 2) + 1)) := by
  rintro L ⟨ℓ, cℓ, P, hℓ, ⟨cP, ⟨k, State, hfin, tm, htm⟩, -⟩, hO2⟩
  classical
  obtain ⟨Cpf, hpf⟩ := pippengerFischer_complexity_slice_acceptedWithin_le tm
  let M : ℕ := (cP + 1) * (2 * cℓ + 2) + 3 * cℓ + 4
  let K : ℕ := Cpf * (M + M * (Nat.log 2 M + 2)) + Cpf + 2
  refine mem_SIZEO_iff.mpr ⟨K, Eventually.of_forall fun n => ?_⟩
  obtain ⟨yStar, zStar, hy, hz, hY, hZ⟩ := hO2 n
  let N := 2 * n + 1 + (2 * yStar.length + 1 + zStar.length)
  let T₀ : ℕ → ℕ := fun _ => cP * (n + t n + yStar.length + zStar.length + 1)
  have hslice : L.slice n = fun x : BitString n =>
      (acceptedWithin tm T₀).slice N (substitute (hardwireTripleSubst n yStar zStar) x) := by
    funext x
    have hmem := mem_acceptedWithin_iff tm T₀
      (List.ofFn (substitute (hardwireTripleSubst n yStar zStar) x))
    rw [ofFn_substitute_hardwireTripleSubst] at hmem
    have hrun := ((htm (List.ofFn x, yStar, zStar)).runFrom_of_le (J := T₀ N) (by
      simp only [T₀, List.length_ofFn]; exact le_rfl)).2
    have hT0 : T₀ (encTripleBits (List.ofFn x, yStar, zStar)).length = T₀ N := rfl
    rw [hT0] at hmem
    simp only [Language.slice] at hmem ⊢
    rw [ofFn_substitute_hardwireTripleSubst]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, hmem, hrun, encBool_apply]
    simp only [OutView.ofList, OutView.one.injEq]
    constructor
    · intro hx
      exact hY (List.ofFn x) List.length_ofFn hx zStar hz
    · intro hPt
      by_contra hx
      have hPf := hZ (List.ofFn x) List.length_ofFn hx yStar hy
      rw [hPt] at hPf
      exact Bool.noConfusion hPf
  have hsub := complexity_substitute_le (hardwireTripleSubst n yStar zStar)
    ((acceptedWithin tm T₀).slice N)
  rw [← hslice] at hsub
  refine (hsub.trans (Nat.add_le_add_right (hpf T₀ N) 2)).trans ?_
  set A := n + t n + 1
  have hA1 : 1 ≤ A := by omega
  have hℓn : ℓ n ≤ cℓ * t n + cℓ := hℓ n
  have hsumA : n + t n + ℓ n + ℓ n + 1 ≤ (2 * cℓ + 2) * A := by
    have h1 : ℓ n + ℓ n ≤ 2 * cℓ * A := by dsimp [A]; nlinarith
    have h2 : n + t n + 1 ≤ 2 * A := by dsimp [A]; omega
    calc n + t n + ℓ n + ℓ n + 1 = (n + t n + 1) + (ℓ n + ℓ n) := by omega
      _ ≤ 2 * A + 2 * cℓ * A := Nat.add_le_add h2 h1
      _ = (2 * cℓ + 2) * A := by ring
  have hN : N ≤ M * A := by
    have h1 : 3 * ℓ n ≤ 3 * cℓ * A := by dsimp [A]; nlinarith
    have h2 : 2 * n + 2 ≤ 2 * A := by dsimp [A]; omega
    have h3 : (3 * cℓ + 2) * A ≤ M * A := Nat.mul_le_mul_right A (by dsimp [M]; omega)
    dsimp only [N]; rw [hy, hz]
    calc 2 * n + 1 + (2 * ℓ n + 1 + ℓ n) = (2 * n + 2) + 3 * ℓ n := by omega
      _ ≤ 2 * A + 3 * cℓ * A := Nat.add_le_add h2 h1
      _ = (3 * cℓ + 2) * A := by ring
      _ ≤ M * A := h3
  have hT1 : T₀ N + 1 ≤ M * A := by
    have hcP : cP * (n + t n + ℓ n + ℓ n + 1) ≤ cP * ((2 * cℓ + 2) * A) :=
      Nat.mul_le_mul_left cP hsumA
    have hmul : (cP * (2 * cℓ + 2) + 1) * A ≤ M * A :=
      Nat.mul_le_mul_right A (by dsimp [M]; nlinarith)
    dsimp only [T₀]; rw [hy, hz]
    calc cP * (n + t n + ℓ n + ℓ n + 1) + 1
        ≤ cP * ((2 * cℓ + 2) * A) + A := Nat.add_le_add hcP hA1
      _ = (cP * (2 * cℓ + 2) + 1) * A := by ring
      _ ≤ M * A := hmul
  have hT2 : T₀ N + 2 ≤ M * (A + 1) := by
    have hM1 : 1 ≤ M := by dsimp [M]; omega
    calc T₀ N + 2 = (T₀ N + 1) + 1 := by omega
      _ ≤ M * A + M := Nat.add_le_add hT1 hM1
      _ = M * (A + 1) := by ring
  have hlog : Nat.log 2 (T₀ N + 2) + 1 ≤ (Nat.log 2 M + 2) * (Nat.log 2 (A + 1) + 1) := by
    have h1 : Nat.log 2 (T₀ N + 2) ≤ Nat.log 2 (M * (A + 1)) := Nat.log_mono_right hT2
    have h2 : Nat.log 2 (M * (A + 1)) ≤ Nat.log 2 M + Nat.log 2 (A + 1) + 1 := by
      have ha : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by decide) M
      have hb : A + 1 < 2 ^ (Nat.log 2 (A + 1) + 1) :=
        Nat.lt_pow_succ_log_self (by decide) (A + 1)
      have hprod : M * (A + 1) < 2 ^ (Nat.log 2 M + Nat.log 2 (A + 1) + 2) := by
        calc M * (A + 1)
            < 2 ^ (Nat.log 2 M + 1) * 2 ^ (Nat.log 2 (A + 1) + 1) := Nat.mul_lt_mul'' ha hb
          _ = 2 ^ (Nat.log 2 M + Nat.log 2 (A + 1) + 2) := by rw [← pow_add]; congr 1; omega
      have := Nat.log_lt_of_lt_pow (by positivity) hprod
      omega
    have : 1 ≤ Nat.log 2 (A + 1) + 1 := Nat.succ_pos _
    nlinarith
  have hmul : (T₀ N + 1) * (Nat.log 2 (T₀ N + 2) + 1) ≤
      (M * (Nat.log 2 M + 2)) * (A * (Nat.log 2 (A + 1) + 1)) := by
    calc (T₀ N + 1) * (Nat.log 2 (T₀ N + 2) + 1)
        ≤ (M * A) * ((Nat.log 2 M + 2) * (Nat.log 2 (A + 1) + 1)) := Nat.mul_le_mul hT1 hlog
      _ = (M * (Nat.log 2 M + 2)) * (A * (Nat.log 2 (A + 1) + 1)) := by ring
  have hNA : N ≤ M * (A * (Nat.log 2 (A + 1) + 1)) :=
    hN.trans (Nat.mul_le_mul_left M (Nat.le_mul_of_pos_right A (Nat.succ_pos _)))
  have hsum : N + (T₀ N + 1) * (Nat.log 2 (T₀ N + 2) + 1) ≤
      (M + M * (Nat.log 2 M + 2)) * (A * (Nat.log 2 (A + 1) + 1)) :=
    (Nat.add_le_add hNA hmul).trans_eq (Nat.add_mul _ _ _).symm
  have hAeq : A + 1 = n + t n + 2 := by omega
  rw [hAeq] at hsum
  calc Cpf * (N + (T₀ N + 1) * (Nat.log 2 (T₀ N + 2) + 1)) + Cpf + 2
      ≤ Cpf * ((M + M * (Nat.log 2 M + 2)) * (A * (Nat.log 2 (n + t n + 2) + 1))) + Cpf + 2 :=
        by gcongr
    _ = Cpf * (M + M * (Nat.log 2 M + 2)) * (A * (Nat.log 2 (n + t n + 2) + 1)) + (Cpf + 2) :=
        by ring
    _ ≤ K * (A * (Nat.log 2 (n + t n + 2) + 1)) + K := by
        dsimp only [K]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)

/-- **Circuit upper bound for `O₂TIME[t]` when `n ≤ t n`**:
`O₂TIME[t] ⊆ SIZEO ((t n + 1) * (Nat.log 2 (t n + 2) + 1))`. -/
theorem O2TIME_subset_SIZEO_mul_log {t : ℕ → ℕ} (ht : ∀ n, n ≤ t n) :
    O2TIME t ⊆ SIZEO (fun n => (t n + 1) * (Nat.log 2 (t n + 2) + 1)) := by
  refine (O2TIME_subset_SIZEO_add_mul_log t).trans
    (SIZEO_mono_of_le_mul_add (C := 6) (Eventually.of_forall fun n => ?_))
  have htn := ht n
  have h1 : n + t n + 1 ≤ 2 * (t n + 1) := by omega
  have h2 : n + t n + 2 ≤ 2 * (t n + 2) := by omega
  have hlog : Nat.log 2 (n + t n + 2) + 1 ≤ 3 * (Nat.log 2 (t n + 2) + 1) := by
    have ha : Nat.log 2 (n + t n + 2) ≤ Nat.log 2 ((t n + 2) * 2) :=
      Nat.log_mono_right (by omega)
    have hb : Nat.log 2 ((t n + 2) * 2) = Nat.log 2 (t n + 2) + 1 :=
      Nat.log_mul_base (by decide) (by omega)
    omega
  calc (n + t n + 1) * (Nat.log 2 (n + t n + 2) + 1)
      ≤ (2 * (t n + 1)) * (3 * (Nat.log 2 (t n + 2) + 1)) := Nat.mul_le_mul h1 hlog
    _ = 6 * ((t n + 1) * (Nat.log 2 (t n + 2) + 1)) := by ring
    _ ≤ _ := Nat.le_add_right _ _

/-- **`O₂P ⊆ P/poly`**: every language in `O₂P` has polynomial-size Boolean circuits. -/
theorem O2P_subset_PPoly : O2P ⊆ PPoly := by
  rintro L hL
  obtain ⟨k, hk⟩ := mem_O2P_iff.mp hL
  obtain ⟨C, hC⟩ := mem_SIZEO_iff.mp (O2TIME_subset_SIZEO_add_mul_log (· ^ k) hk)
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N₀, hN₀⟩ := hC
  let M := (Finset.range (N₀ + 1)).sup fun n => complexity interpretation (single (L.slice n))
  refine PolynomiallyBounded.of_forall_le (M + 10 * C + 2) (2 * k + 2) fun n => ?_
  by_cases hn : N₀ ≤ n
  · refine (hN₀ n hn).trans ?_
    have hpow : n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ n) k
    have hlog : Nat.log 2 (n + n ^ k + 2) + 1 ≤ n + n ^ k + 2 :=
      Nat.succ_le_of_lt (Nat.log_lt_self 2 (by omega))
    have hbase : n + n ^ k + 2 ≤ 3 * (n + 1) ^ (k + 1) := by
      have h1 : n + 1 ≤ (n + 1) ^ (k + 1) := Nat.le_self_pow (Nat.succ_ne_zero k) _
      have h2 : (n + 1) ^ k ≤ (n + 1) ^ (k + 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ k)
      have h3 : 1 ≤ (n + 1) ^ (k + 1) := Nat.one_le_pow _ _ (Nat.succ_pos n)
      omega
    have hsq : (n + n ^ k + 1) * (Nat.log 2 (n + n ^ k + 2) + 1) ≤
        9 * (n + 1) ^ (2 * k + 2) := by
      calc (n + n ^ k + 1) * (Nat.log 2 (n + n ^ k + 2) + 1)
          ≤ (3 * (n + 1) ^ (k + 1)) * (3 * (n + 1) ^ (k + 1)) :=
            Nat.mul_le_mul (by omega) (hlog.trans hbase)
        _ = 9 * ((n + 1) ^ (k + 1) * (n + 1) ^ (k + 1)) := by ring
        _ = 9 * (n + 1) ^ (2 * k + 2) := by rw [← pow_add]; congr 2; omega
    have h1 : 1 ≤ (n + 1) ^ (2 * k + 2) := Nat.one_le_pow _ _ (Nat.succ_pos n)
    nlinarith
  · have hlt : n < N₀ + 1 := by omega
    have hle : complexity interpretation (single (L.slice n)) ≤ M :=
      Finset.le_sup (f := fun m => complexity interpretation (single (L.slice m)))
        (Finset.mem_range.mpr hlt)
    have h1 : 1 ≤ (n + 1) ^ (2 * k + 2) := Nat.one_le_pow _ _ (Nat.succ_pos n)
    nlinarith

/-! ### Translational padding for `O₂TIME` -/

private def padWord (G : ℕ → ℕ) (x : List Bool) : List Bool :=
  x ++ true :: List.replicate (G x.length - (x.length + 1)) false

private def unpadWord (w : List Bool) : List Bool :=
  (w.reverse.dropWhile (!·)).tail.reverse

private def hasTrueT : Transducer Bool Bool where
  q₀ := false
  step q b := (q || b, [])
  final q := [q]
  length_step_le _ _ := by simp
  length_final_le _ := by simp

private lemma hasTrueT_run (q : Bool) (w : List Bool) :
    hasTrueT.run q w = [q || w.any id] := by
  induction w generalizing q with
  | nil => simp [hasTrueT]
  | cons b w ih =>
    rw [Transducer.run_cons]
    have hst : hasTrueT.step q b = (q || b, []) := rfl
    rw [hst, List.nil_append, ih]
    simp [List.any_cons, Bool.or_assoc]

private lemma length_padWord {G : ℕ → ℕ} (hG : ∀ n, n + 1 ≤ G n) (x : List Bool) :
    (padWord G x).length = G x.length := by
  simp only [padWord, List.length_append, List.length_cons, List.length_replicate]
  have := hG x.length; omega

private lemma unpadWord_padWord (G : ℕ → ℕ) (x : List Bool) :
    unpadWord (padWord G x) = x := by
  have hrev : (padWord G x).reverse =
      List.replicate (G x.length - (x.length + 1)) false ++ true :: x.reverse := by
    simp [padWord, List.reverse_append, List.reverse_cons]
  have hdrop : ∀ (k : ℕ) (u : List Bool),
      (List.replicate k false ++ true :: u).dropWhile (!·) = true :: u := by
    intro k u
    induction k with
    | zero => simp
    | succ k ih => simp [List.replicate_succ, ih]
  simp [unpadWord, hrev, hdrop]

private lemma any_id_padWord (G : ℕ → ℕ) (x : List Bool) : (padWord G x).any id = true := by
  simp [padWord]

private lemma length_unpadWord_le (w : List Bool) : (unpadWord w).length ≤ w.length := by
  have h1 := List.Sublist.length_le (List.dropWhile_suffix (p := (!·)) (l := w.reverse)).sublist
  have h2 : (w.reverse.dropWhile (!·)).tail.length ≤ (w.reverse.dropWhile (!·)).length := by
    cases w.reverse.dropWhile (!·) <;> simp
  simp only [unpadWord, List.length_reverse] at h1 ⊢
  omega

private lemma exists_padWord_iff {G : ℕ → ℕ} (hG : ∀ n, n + 1 ≤ G n) (w : List Bool) :
    (w.any id = true ∧ G (unpadWord w).length = w.length) ↔ ∃ x, w = padWord G x := by
  constructor
  · rintro ⟨hany, hlen⟩
    have hsplit_aux : ∀ l : List Bool, (∃ b ∈ l, b = true) →
        ∃ k u, l.dropWhile (!·) = true :: u ∧ l = List.replicate k false ++ true :: u := by
      intro l
      induction l with
      | nil => rintro ⟨_, h, _⟩; exact nomatch h
      | cons c l ih =>
        rintro ⟨b, hb, rfl⟩
        cases c
        · rcases List.mem_cons.mp hb with h | h
          · exact Bool.noConfusion h
          · obtain ⟨k, u, hdw, hEq⟩ := ih ⟨true, h, rfl⟩
            refine ⟨k + 1, u, by simpa using hdw, ?_⟩
            rw [List.replicate_succ, List.cons_append, hEq]
        · exact ⟨0, l, by simp, rfl⟩
    have hex : ∃ b ∈ w.reverse, b = true := by
      rw [List.any_eq_true] at hany
      obtain ⟨b, hb, hbt⟩ := hany
      exact ⟨b, List.mem_reverse.mpr hb, by simpa using hbt⟩
    obtain ⟨k, u, hdw, hEq⟩ := hsplit_aux w.reverse hex
    have hw : w = u.reverse ++ true :: List.replicate k false := by
      have := congrArg List.reverse hEq
      simpa [List.reverse_append, List.reverse_cons] using this
    have hunpad : unpadWord w = u.reverse := by simp [unpadWord, hdw]
    have hk : k = G u.reverse.length - (u.reverse.length + 1) := by
      have hwlen := congrArg List.length hw
      simp only [List.length_append, List.length_cons, List.length_replicate] at hwlen
      rw [hunpad] at hlen
      have := hG u.reverse.length
      omega
    exact ⟨u.reverse, by rw [hw, hk]; rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨any_id_padWord G x, by rw [unpadWord_padWord, length_padWord hG]⟩

private theorem computableInO_unpadWord :
    ComputableInO unpadWord encBits encBits List.length List.length := by
  have hrev : ComputableInO List.reverse encBits encBits List.length List.length :=
    ComputableInO.of_bounds ComputableInTimeAndSpace.reverse_bits 4
      (fun l => by omega) (fun _ => Nat.zero_le _) (fun l => by simp; omega)
  have hdrop : ComputableInO (fun w : List Bool => w.dropWhile (!·)) encBits encBits
      List.length List.length := by
    have hcomp := (hrev.comp computableInO_stripTrailingFalse).comp hrev
    have heq := hcomp.of_enc_eq (g := fun w : List Bool => w.dropWhile (!·)) (encC := encBits)
      fun w => by simp [reverse_stripTrailingFalse_reverse, encBits_apply]
    refine heq.mono 4 (fun w => ?_) (fun w => ?_) <;>
      · simp only [List.length_reverse]
        have := (length_stripTrailingFalse_le w.reverse).trans_eq (List.length_reverse)
        omega
  have htail : ComputableInO (List.tail (α := Bool)) encBits encBits List.length List.length :=
    ComputableInO.of_linear (ComputableInDegree.of_tail fun _ => rfl)
  refine (hrev.comp (htail.comp (hdrop.comp hrev))).mono 6 (fun w => ?_) (fun w => ?_) <;>
    · simp only [Function.comp_apply, List.length_reverse]
      have h1 := List.Sublist.length_le (List.dropWhile_suffix (p := (!·)) (l := w.reverse)).sublist
      have h2 : (w.reverse.dropWhile (!·)).tail.length ≤ (w.reverse.dropWhile (!·)).length := by
        cases w.reverse.dropWhile (!·) <;> simp
      simp only [List.length_reverse] at h1
      omega

private theorem computableInO_hasTrue :
    ComputableInO (fun w : List Bool => w.any id) encBits encBool List.length List.length :=
  ComputableInO.of_bounds
    (hasTrueT.computableInTimeAndSpace fun w => by
      change [w.any id] = hasTrueT.run false w
      rw [hasTrueT_run, Bool.false_or]) 8
    (fun _ => by simp; omega) (fun _ => Nat.zero_le _)
    (fun _ => by simp only [encBool_apply, List.length_singleton]; omega)

/-- **Translational padding for `O₂TIME`**: if `O₂TIME[t₁] ⊆ O₂TIME[t₂]` and `G` is a strictly
increasing padding function computable in binary in `O(k + 1)` time and space with `k + 1 ≤ G k`,
then `O₂TIME[t₁ ∘ G] ⊆ O₂TIME[t₂ ∘ G]`. -/
theorem O2TIME_comp_subset_of_subset {t₁ t₂ G : ℕ → ℕ}
    (hsub : O2TIME t₁ ⊆ O2TIME t₂)
    (ht₂ : ∀ n, n ≤ t₂ n)
    (hGmono : StrictMono G) (hGgt : ∀ n, n + 1 ≤ G n)
    (hGcomp : ComputableInO G encNat encNat (fun k => k + 1) (fun k => k + 1)) :
    O2TIME (t₁ ∘ G) ⊆ O2TIME (t₂ ∘ G) := by
  intro L hL
  obtain ⟨ℓ, cℓ, P, hℓ, hP, hO2⟩ := hL
  let Lpad : Language Bool := {w | ∃ x ∈ L, w = padWord G x}
  let validPad : List Bool → Bool :=
    fun w => w.any id && decide (G (unpadWord w).length = w.length)
  have hvalid_iff : ∀ w, validPad w = true ↔ ∃ x, w = padWord G x := fun w => by
    simp only [validPad, Bool.and_eq_true, decide_eq_true_eq, exists_padWord_iff hGgt]
  have hvalidO : ComputableInO validPad encBits encBool List.length List.length := by
    have hGu : ComputableInO (fun w : List Bool => G (unpadWord w).length) encBits encNat
        (fun w => w.length + 1) (fun w => w.length + 1) :=
      ((hGcomp.comp ComputableInO.lengthNat).comp computableInO_unpadWord).mono 4
        (fun w => by have := length_unpadWord_le w; omega)
        (fun w => by have := length_unpadWord_le w; omega)
    obtain ⟨Cg, hCg⟩ := hGu.length_le
    have heq := (computableInO_eq_linear encNat).comp (hGu.prod ComputableInO.lengthNat)
    have hand : ComputableInO (fun b : Bool × Bool => b.1 && b.2) (encPair encBool encBool) encBool
        (fun b => (encPair encBool encBool b).length)
        (fun b => (encPair encBool encBool b).length) :=
      ComputableInO.of_linear (ComputableInDegree.of_finite (fun b : Bool × Bool => b.1 && b.2))
    refine (hand.comp_linear (computableInO_hasTrue.prod heq)).mono (4 * Cg + 12)
      (fun w => ?_) (fun w => ?_) <;>
      · have h1 := hCg w
        have h2 := Universal.length_encNat_le w.length
        nlinarith
  let Ppad : List Bool × List Bool × List Bool → Bool :=
    fun q => if validPad q.1 then P (unpadWord q.1, q.2.1, q.2.2) else false
  have hPpad_O : ComputableInO Ppad encTripleBits encBool
      (fun q => q.1.length + t₁ q.1.length + q.2.1.length + q.2.2.length)
      (fun q => q.1.length + t₁ q.1.length + q.2.1.length + q.2.2.length) := by
    have hx := ComputableInO.fst encBits (encPair encBits encBits)
    have hyz := ComputableInO.snd encBits (encPair encBits encBits)
    have hunp : ComputableInO (fun q : List Bool × List Bool × List Bool =>
        (unpadWord q.1, q.2.1, q.2.2)) encTripleBits encTripleBits
        (fun q => (encTripleBits q).length) (fun q => (encTripleBits q).length) :=
      ((computableInO_unpadWord.comp hx).prod hyz).mono 4
        (fun q => by simp; omega) (fun q => by simp; omega)
    have hite := (hvalidO.comp hx).ite (hP.comp hunp) (ComputableInO.constZero false)
    refine hite.mono 8 (fun q => ?_) (fun q => ?_) <;>
      · simp only [Function.comp_apply, length_encPair, encBits_apply]
        split_ifs with hv
        · obtain ⟨x, hxEq⟩ := (hvalid_iff q.1).mp hv
          have hunpEq : unpadWord q.1 = x := by rw [hxEq, unpadWord_padWord]
          have hqlen : q.1.length = G x.length := by rw [hxEq, length_padWord hGgt]
          have hxle : x.length ≤ q.1.length := by rw [hqlen]; have := hGgt x.length; omega
          rw [hunpEq, hqlen]
          omega
        · omega
  classical
  let ℓpad : ℕ → ℕ := fun m => if h : ∃ n, G n = m then ℓ h.choose else 0
  have hLpad_mem : Lpad ∈ O2TIME t₁ := by
    refine ⟨ℓpad, cℓ, Ppad, fun m => ?_, hPpad_O, fun m => ?_⟩
    · dsimp only [ℓpad]
      split_ifs with h
      · have heq := h.choose_spec
        simpa [heq] using hℓ h.choose
      · exact Nat.zero_le _
    · dsimp only [ℓpad]
      split_ifs with h
      · set n := h.choose
        have hn : G n = m := h.choose_spec
        obtain ⟨yStar, zStar, hy, hz, hY, hZ⟩ := hO2 n
        refine ⟨yStar, zStar, hy, hz, ?_, ?_⟩
        · rintro w hw ⟨x, hxL, rfl⟩ z hzl
          have hxlen : G x.length = G n := by rw [← length_padWord hGgt x, hw, hn]
          have hxn : x.length = n := hGmono.injective hxlen
          have hv : validPad (padWord G x) = true := (hvalid_iff _).mpr ⟨x, rfl⟩
          simp only [Ppad, hv, ↓reduceIte, unpadWord_padWord]
          exact hY x hxn hxL z (by simpa [hxn] using hzl)
        · intro w hw hnot y hyl
          by_cases hv : validPad w = true
          · obtain ⟨x, rfl⟩ := (hvalid_iff w).mp hv
            have hxlen : G x.length = G n := by rw [← length_padWord hGgt x, hw, hn]
            have hxn : x.length = n := hGmono.injective hxlen
            have hxnot : x ∉ L := fun hxL => hnot ⟨x, hxL, rfl⟩
            simp only [Ppad, hv, ↓reduceIte, unpadWord_padWord]
            exact hZ x hxn hxnot y (by simpa [hxn] using hyl)
          · simp [Ppad, hv]
      · refine ⟨[], [], rfl, rfl, ?_, ?_⟩
        · rintro w hw ⟨x, _, rfl⟩ _ _
          exact absurd ⟨x.length, by rw [← length_padWord hGgt x, hw]⟩ h
        · intro w hw _ _ _
          have hv : validPad w = false := Bool.eq_false_iff.mpr fun hvt => by
            obtain ⟨x, rfl⟩ := (hvalid_iff w).mp hvt
            exact h ⟨x.length, by rw [← length_padWord hGgt x, hw]⟩
          simp [Ppad, hv]
  obtain ⟨ℓ₂, c₂, P₂, hℓ₂, hP₂, hO2₂⟩ := hsub hLpad_mem
  have hpadO : ComputableInO (padWord G) encBits encBits
      (fun x => G x.length) (fun x => G x.length) := by
    have hGx := hGcomp.comp ComputableInO.lengthNat
    have hx1 := (ComputableInDegree.natSucc.inO_one).comp ComputableInO.lengthNat
    obtain ⟨Cg, hCg⟩ := hGx.length_le
    have hdiff : ComputableInO (fun x : List Bool => G x.length - (x.length + 1)) encBits encNat
        (fun x => x.length + 1) (fun x => x.length + 1) := by
      refine (computableInO_natSub_linear.comp (hGx.prod hx1)).mono (4 * Cg + 12)
        (fun x => ?_) (fun x => ?_) <;>
        · simp only [Function.comp_apply]
          have h1 := hCg x
          simp only [Function.comp_apply] at h1
          have h2 := Universal.length_encNat_le (x.length + 1)
          have h3 := Universal.length_encNat_le x.length
          nlinarith
    have hunary := ComputableInO.natToUnary.comp hdiff
    have hzeros : ComputableInO
        (fun x : List Bool => List.replicate (G x.length - (x.length + 1)) false)
        encBits encBits (fun x => G x.length) (fun x => G x.length) := by
      have hmap : ComputableInO (List.map fun _ : Bool => false) encBits encBits
          List.length List.length :=
        ComputableInO.of_bounds (ComputableInTimeAndSpace.map_bits fun _ => false) 8
          (fun l => by omega) (fun _ => Nat.zero_le _) (fun l => by simp; omega)
      have hmap_u : ComputableInO (fun k : ℕ => List.replicate k false) encUnary encBits
          (fun k => k) (fun k => k) := by
        have h1 := hmap.of_encIn_eq (encD := encUnary) (fun k => List.replicate k true)
          (fun _ => rfl)
        refine (h1.of_enc_eq (g := fun k => List.replicate k false) (encC := encBits) fun k => by
          simp [Function.comp_apply, encBits_apply]).mono 1
          (fun k => by simp) (fun k => by simp)
      refine (hmap_u.comp hunary).mono 4 (fun x => ?_) (fun x => ?_) <;>
        · simp only [Function.comp_apply]
          have := hGgt x.length; omega
    have hx_id : ComputableInO (fun x : List Bool => x) encBits encBits
        List.length List.length := ComputableInO.of_eq fun _ => rfl
    have htrue : ComputableInO (fun _ : List Bool => [true]) encBits encBits
        List.length (fun _ => 0) := ComputableInO.constZero [true]
    have hx_true := hx_id.append htrue (g := fun x => x ++ [true]) (encOut := encBits) fun _ => rfl
    have hall := hx_true.append hzeros (g := padWord G) (encOut := encBits) fun x => by
      simp [padWord, encBits_apply]
    refine hall.mono 4 (fun x => ?_) (fun x => ?_) <;>
      · have := hGgt x.length; omega
  have hPfinal : ComputableInO
      (fun q : List Bool × List Bool × List Bool => P₂ (padWord G q.1, q.2.1, q.2.2))
      encTripleBits encBool
      (fun q => q.1.length + t₂ (G q.1.length) + q.2.1.length + q.2.2.length)
      (fun q => q.1.length + t₂ (G q.1.length) + q.2.1.length + q.2.2.length) := by
    have hx := ComputableInO.fst encBits (encPair encBits encBits)
    have hyz := ComputableInO.snd encBits (encPair encBits encBits)
    have hlift := (hpadO.comp hx).prod hyz
    refine (hP₂.comp hlift).mono 8 (fun q => ?_) (fun q => ?_) <;>
      · simp only [Function.comp_apply, length_encPair, encBits_apply, length_padWord hGgt]
        have h1 := ht₂ (G q.1.length)
        omega
  refine ⟨fun n => ℓ₂ (G n), c₂, fun q => P₂ (padWord G q.1, q.2.1, q.2.2),
    fun n => hℓ₂ (G n), hPfinal, fun n => ?_⟩
  obtain ⟨yStar, zStar, hy, hz, hY, hZ⟩ := hO2₂ (G n)
  refine ⟨yStar, zStar, hy, hz, ?_, ?_⟩
  · intro x hx hxL z hzl
    exact hY (padWord G x) (by rw [length_padWord hGgt, hx]) ⟨x, hxL, rfl⟩ z hzl
  · intro x hx hxnot y hyl
    have hnot : padWord G x ∉ Lpad := by
      rintro ⟨x', hx', heq⟩
      have hxx : x = x' := by
        have := congrArg unpadWord heq
        simpa [unpadWord_padWord] using this
      exact hxnot (hxx ▸ hx')
    exact hZ (padWord G x) (by rw [length_padWord hGgt, hx]) hnot y hyl

end

end CslibFrontier.Complexity
