module

public import CslibFrontier.Computability.Circuit.Boolean.ModGates
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Size
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Length Differential Equations for Small Boolean Circuit Classes

Discrete ordinary differential equations along binary length (`ℓ`-ODEs) give implicit algebraic
characterizations of small Boolean circuit classes (`FAC⁰`, `FAC⁰[n]`, and `FTC⁰`). A function
`f : (Fin (p + 1) → ℕ) → ℤ` satisfies an `ℓ`-ODE with right-hand side `h` when
`f(x + 1, y) - f(x, y) = (len (x + 1) - len x) * h(x, y, f(x, y))`, so `f` evolves only at
powers-of-two boundaries `x = 2^k - 1` where binary length increments.

This module provides a self-contained foundational API for discrete length ODEs and their three
canonical circuit-complexity schemas:

* `IsLengthODE`: general discrete length ODE over `ℤ`, with existence (`lengthODESol`), uniqueness
  (`isLengthODE_unique`), prefix invariance (`lengthODE_eq_alpha_len`), sum form
  (`lengthODE_eq_sum`), and linear product-sum closed form (`linearLengthODE_closed_form`).
* `IsLengthODE1`: bit-concatenation length-ODE (`AC⁰` / `FAC⁰` recursion), with exact binary
  accumulation closed form (`isLengthODE1_closed_form`).
* `IsLengthNODE`: strict modulo-`n` length-ODE (`ACC⁰[n]` / `FAC⁰[n]` recursion), with exact
  modular-sum closed form (`isLengthNODE_closed_form`), range bound (`isLengthNODE_lt`), and
  direct bridge to `Cslib.Circuits.Boolean.modGate` (`modGate_eq_decide_lengthNODE`).
* `IsLength0ODE` and `IsLength0ODEGen`: additive threshold length-ODE (`TC⁰` / `FTC⁰` recursion),
  with exact prefix-sum closed form (`isLength0ODE_closed_form`, `isLength0ODEGen_closed_form`)
  and direct bridge to Hamming weight (`weight_eq_length0ODE`).

## Main definitions

* `CslibFrontier.Computability.Circuit.Boolean.DiscreteODE.bitLen`: binary length `Nat.size`.
* `CslibFrontier.Computability.Circuit.Boolean.DiscreteODE.allOnes`: `2^k - 1`.
* `CslibFrontier.Computability.Circuit.Boolean.DiscreteODE.IsLengthODE`: general `ℓ`-ODE predicate.
* `CslibFrontier.Computability.Circuit.Boolean.DiscreteODE.lengthODESol`: canonical solution.
* `CslibFrontier.Computability.Circuit.Boolean.DiscreteODE.IsLengthODE1`: `ℓ-ODE₁` schema.
* `CslibFrontier.Computability.Circuit.Boolean.DiscreteODE.IsLengthNODE`: `ℓ-nODE` schema.
* `CslibFrontier.Computability.Circuit.Boolean.DiscreteODE.IsLength0ODE`: `ℓ-0ODE` schema.
* `CslibFrontier.Computability.Circuit.Boolean.DiscreteODE.IsLength0ODEGen`: generalized `ℓ-0ODE`.

## Main results

* `isLengthODE_unique`, `lengthODE_eq_alpha_len`, `lengthODE_eq_sum`,
  `linearLengthODE_closed_form`.
* `isLengthODE1_closed_form`.
* `isLengthNODE_closed_form`, `isLengthNODE_lt`, `modGate_eq_decide_lengthNODE`.
* `isLength0ODEGen_closed_form`, `isLength0ODE_closed_form`, `weight_eq_length0ODE`.
-/

namespace CslibFrontier.Computability.Circuit.Boolean.DiscreteODE

open Finset Cslib.Circuits.Boolean

public section

/-! ### Binary Length and Prefix Primitives -/

/-- Binary length `|x| = ⌈log₂(x + 1)⌉`, with `bitLen 0 = 0`. -/
abbrev bitLen (x : ℕ) : ℕ := Nat.size x

/-- The `k`-bit all-ones integer `2^k - 1`. -/
@[expose] def allOnes (k : ℕ) : ℕ := 2 ^ k - 1

/-- Prepend a head natural number argument to a `p`-tuple. -/
abbrev consHead {p : ℕ} (x : ℕ) (y : Fin p → ℕ) : Fin (p + 1) → ℕ :=
  Fin.cons x y

/-- `bitLen (2 ^ k) = k + 1`. -/
@[simp] theorem bitLen_two_pow (k : ℕ) : bitLen (2 ^ k) = k + 1 := by
  apply le_antisymm
  · rw [bitLen, Nat.size_le, Nat.pow_succ]
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    omega
  · have h : k < Nat.size (2 ^ k) := Nat.lt_size.mpr le_rfl
    simp only [bitLen]; omega

/-- `bitLen (allOnes k) = k`. -/
@[simp] theorem bitLen_allOnes (k : ℕ) : bitLen (allOnes k) = k := by
  cases k with
  | zero => simp [allOnes, bitLen]
  | succ k =>
    apply le_antisymm
    · rw [bitLen, Nat.size_le]
      have hpos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
      simp only [allOnes]; omega
    · have h : k < Nat.size (allOnes (k + 1)) := by
        rw [Nat.lt_size, allOnes, Nat.pow_succ]
        have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
        omega
      simp only [bitLen]; omega

/-- `allOnes 0 = 0`. -/
@[simp] theorem allOnes_zero : allOnes 0 = 0 := by simp [allOnes]

/-- `allOnes k + 1 = 2 ^ k`. -/
theorem allOnes_add_one (k : ℕ) : allOnes k + 1 = 2 ^ k := by
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  simp only [allOnes]; omega

/-- Binary length increments by `1` at `x = allOnes (bitLen x)` and by `0` otherwise. -/
theorem bitLen_succ_eq_ite (x : ℕ) :
    bitLen (x + 1) = if x = allOnes (bitLen x) then bitLen x + 1 else bitLen x := by
  split_ifs with h
  · rw [h, allOnes_add_one, bitLen_two_pow, bitLen_allOnes]
  · apply le_antisymm
    · rw [bitLen, Nat.size_le]
      have hlt : x < 2 ^ bitLen x := Nat.lt_size_self x
      have hne : x ≠ 2 ^ bitLen x - 1 := h
      omega
    · exact Nat.size_le_size (Nat.le_succ x)

/-- Integer forward length difference `bitLen (x + 1) - bitLen x ∈ {0, 1}`. -/
theorem bitLen_succ_sub_int (x : ℕ) :
    (bitLen (x + 1) : ℤ) - (bitLen x : ℤ) = if x = allOnes (bitLen x) then 1 else 0 := by
  rw [bitLen_succ_eq_ite]
  split_ifs <;> push_cast <;> ring

/-! ### General Discrete Length ODEs -/

/-- A function `f : (Fin (p + 1) → ℕ) → ℤ` satisfies the discrete length ODE `∂f/∂ℓ = h` when
`f(x + 1, y) = f(x, y) + (bitLen (x + 1) - bitLen x) * h(x, y, f(x, y))` for all `x, y`. -/
@[expose] def IsLengthODE {p : ℕ} (f : (Fin (p + 1) → ℕ) → ℤ)
    (h : (Fin (p + 1) → ℕ) → ℤ → ℤ) : Prop :=
  ∀ (x : ℕ) (y : Fin p → ℕ),
    f (consHead (x + 1) y) =
      f (consHead x y) +
        ((bitLen (x + 1) : ℤ) - (bitLen x : ℤ)) * h (consHead x y) (f (consHead x y))

/-- Uniqueness of solutions to any `ℓ`-ODE initial value problem on `ℤ`. -/
theorem isLengthODE_unique {p : ℕ} {f₁ f₂ : (Fin (p + 1) → ℕ) → ℤ}
    {h : (Fin (p + 1) → ℕ) → ℤ → ℤ}
    (hf₁ : IsLengthODE f₁ h) (hf₂ : IsLengthODE f₂ h)
    (h0 : ∀ y, f₁ (consHead 0 y) = f₂ (consHead 0 y)) : f₁ = f₂ := by
  funext args
  have hargs : args = consHead (args 0) (fun i => args i.succ) := by
    funext j; refine Fin.cases rfl (fun _ => rfl) j
  rw [hargs]
  generalize args 0 = x
  generalize (fun i : Fin p => args i.succ) = y
  induction x with
  | zero => exact h0 y
  | succ x ih => rw [hf₁ x y, hf₂ x y, ih]

/-- Canonical solution to the `ℓ`-ODE initial value problem with initial values `g` and slope `h`.
-/
@[expose] def lengthODESol {p : ℕ} (g : (Fin p → ℕ) → ℤ) (h : (Fin (p + 1) → ℕ) → ℤ → ℤ) :
    (Fin (p + 1) → ℕ) → ℤ :=
  fun args =>
    let y : Fin p → ℕ := fun i => args i.succ
    Nat.rec (g y)
      (fun x prev => prev + ((bitLen (x + 1) : ℤ) - (bitLen x : ℤ)) * h (consHead x y) prev)
      (args 0)

/-- `lengthODESol g h` satisfies the initial condition `f(0, y) = g(y)`. -/
@[simp] theorem lengthODESol_zero {p : ℕ} (g : (Fin p → ℕ) → ℤ)
    (h : (Fin (p + 1) → ℕ) → ℤ → ℤ) (y : Fin p → ℕ) :
    lengthODESol g h (consHead 0 y) = g y := by
  simp [lengthODESol, consHead]

/-- `lengthODESol g h` satisfies the discrete length ODE `IsLengthODE`. -/
theorem isLengthODE_lengthODESol {p : ℕ} (g : (Fin p → ℕ) → ℤ)
    (h : (Fin (p + 1) → ℕ) → ℤ → ℤ) :
    IsLengthODE (lengthODESol g h) h := by
  intro x y; simp [lengthODESol, consHead]

/-- Any `ℓ`-ODE solution depends on its first argument only through its binary length:
`f(x, y) = f(allOnes (bitLen x), y)`. -/
theorem lengthODE_eq_alpha_len {p : ℕ} {f : (Fin (p + 1) → ℕ) → ℤ}
    {h : (Fin (p + 1) → ℕ) → ℤ → ℤ} (hf : IsLengthODE f h) (x : ℕ) (y : Fin p → ℕ) :
    f (consHead x y) = f (consHead (allOnes (bitLen x)) y) := by
  have hstep : ∀ d, x + d ≤ allOnes (bitLen x) → f (consHead (x + d) y) = f (consHead x y) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hd' : x + d ≤ allOnes (bitLen x) := by omega
      have hlen_eq : bitLen (x + d) = bitLen x := by
        apply le_antisymm
        · exact (Nat.size_le_size hd').trans_eq (bitLen_allOnes (bitLen x))
        · exact Nat.size_le_size (by omega)
      have hne : x + d ≠ allOnes (bitLen (x + d)) := by rw [hlen_eq]; omega
      rw [show x + (d + 1) = (x + d) + 1 by omega, hf (x + d) y]
      change f (consHead (x + d) y) +
          ((bitLen ((x + d) + 1) : ℤ) - (bitLen (x + d) : ℤ)) * _ = _
      rw [bitLen_succ_sub_int]
      simp only [hne, ↓reduceIte, zero_mul, add_zero, ih hd']
  have hle : x ≤ allOnes (bitLen x) := by
    have hlt := Nat.lt_size_self x
    simp only [allOnes, bitLen]; omega
  have := hstep (allOnes (bitLen x) - x) (by omega)
  rw [Nat.add_sub_cancel' hle] at this
  exact this.symm

/-- Step recurrence of an `ℓ`-ODE along powers-of-two boundaries `allOnes k`:
`f(allOnes (k + 1), y) = f(allOnes k, y) + h(allOnes k, y, f(allOnes k, y))`. -/
theorem lengthODE_alpha_succ {p : ℕ} {f : (Fin (p + 1) → ℕ) → ℤ}
    {h : (Fin (p + 1) → ℕ) → ℤ → ℤ} (hf : IsLengthODE f h) (k : ℕ) (y : Fin p → ℕ) :
    f (consHead (allOnes (k + 1)) y) =
      f (consHead (allOnes k) y) + h (consHead (allOnes k) y) (f (consHead (allOnes k) y)) := by
  have h2pow : f (consHead (2 ^ k) y) = f (consHead (allOnes (k + 1)) y) := by
    have := lengthODE_eq_alpha_len hf (2 ^ k) y
    simp only [bitLen_two_pow] at this
    exact this
  rw [← h2pow, ← allOnes_add_one k, hf (allOnes k) y]
  change f (consHead (allOnes k) y) +
      ((bitLen (allOnes k + 1) : ℤ) - (bitLen (allOnes k) : ℤ)) * _ = _
  rw [bitLen_succ_sub_int, bitLen_allOnes]
  simp only [↓reduceIte, one_mul]

/-- Exact prefix-sum representation of any `ℓ`-ODE solution:
`f(x, y) = f(0, y) + ∑_{u < bitLen x} h(allOnes u, y, f(allOnes u, y))`. -/
theorem lengthODE_eq_sum {p : ℕ} {f : (Fin (p + 1) → ℕ) → ℤ}
    {h : (Fin (p + 1) → ℕ) → ℤ → ℤ} (hf : IsLengthODE f h) (x : ℕ) (y : Fin p → ℕ) :
    f (consHead x y) =
      f (consHead 0 y) +
        ∑ u ∈ Finset.range (bitLen x),
          h (consHead (allOnes u) y) (f (consHead (allOnes u) y)) := by
  rw [lengthODE_eq_alpha_len hf x y]
  generalize bitLen x = k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [lengthODE_alpha_succ hf k y, Finset.sum_range_succ, ← add_assoc, ← ih]

/-- Closed-form product-sum representation of any linear `ℓ`-ODE
`∂f/∂ℓ = A(x, y, f) * f + B(x, y, f)`. -/
theorem linearLengthODE_closed_form {p : ℕ} {f : (Fin (p + 1) → ℕ) → ℤ}
    {A B : (Fin (p + 1) → ℕ) → ℤ → ℤ}
    (hf : IsLengthODE f (fun args v => A args v * v + B args v)) (x : ℕ) (y : Fin p → ℕ) :
    let a : ℕ → ℤ := fun t => A (consHead (allOnes t) y) (f (consHead (allOnes t) y))
    let b : ℕ → ℤ := fun u => B (consHead (allOnes u) y) (f (consHead (allOnes u) y))
    f (consHead x y) =
      (∏ t ∈ Finset.range (bitLen x), (1 + a t)) * f (consHead 0 y) +
        ∑ u ∈ Finset.range (bitLen x),
          (∏ t ∈ Finset.Ico (u + 1) (bitLen x), (1 + a t)) * b u := by
  intro a b
  rw [lengthODE_eq_alpha_len hf x y]
  generalize bitLen x = k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [lengthODE_alpha_succ hf k y]
    have hstep : f (consHead (allOnes k) y) + (a k * f (consHead (allOnes k) y) + b k) =
        (1 + a k) * f (consHead (allOnes k) y) + b k := by ring
    change f (consHead (allOnes k) y) + (a k * f (consHead (allOnes k) y) + b k) = _
    rw [hstep, ih, mul_add, Finset.mul_sum, Finset.prod_range_succ, Finset.sum_range_succ]
    have hlast : (∏ t ∈ Finset.Ico (k + 1) (k + 1), (1 + a t)) * b k = b k := by simp
    rw [hlast, ← mul_assoc, mul_comm (1 + a k), mul_assoc, add_assoc]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun u hu => ?_
    have huk : u + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hu)
    rw [Finset.prod_Ico_succ_top huk]
    ring

/-! ### Circuit-Class Length-ODE Schemas (`ℓ-ODE₁`, `ℓ-nODE`, `ℓ-0ODE`) -/

/-- The `ℓ-ODE₁` schema (bit-concatenation recursion for `FAC⁰`):
`f(0, y) = g(y)` and `∂f/∂ℓ = f + k` with `{0, 1}`-valued `k`. -/
@[expose] def IsLengthODE1 {p : ℕ} (f : (Fin (p + 1) → ℕ) → ℕ)
    (g : (Fin p → ℕ) → ℕ) (k : (Fin (p + 1) → ℕ) → ℕ) : Prop :=
  (∀ args, k args ≤ 1) ∧
  (∀ y, f (consHead 0 y) = g y) ∧
  IsLengthODE (fun args => (f args : ℤ)) (fun args v => v + (k args : ℤ))

/-- Exact closed form of `ℓ-ODE₁`:
`f(x, y) = 2^(bitLen x) * g(y) + ∑_{u < bitLen x} 2^(bitLen x - 1 - u) * k(allOnes u, y)`. -/
theorem isLengthODE1_closed_form {p : ℕ} {f : (Fin (p + 1) → ℕ) → ℕ}
    {g : (Fin p → ℕ) → ℕ} {k : (Fin (p + 1) → ℕ) → ℕ}
    (hf : IsLengthODE1 f g k) (x : ℕ) (y : Fin p → ℕ) :
    f (consHead x y) =
      2 ^ bitLen x * g y +
        ∑ u ∈ Finset.range (bitLen x), 2 ^ (bitLen x - 1 - u) * k (consHead (allOnes u) y) := by
  have h1 := lengthODE_eq_alpha_len hf.2.2 x y
  have hf_eq : f (consHead x y) = f (consHead (allOnes (bitLen x)) y) := Int.ofNat.inj h1
  rw [hf_eq]
  generalize bitLen x = m
  induction m with
  | zero => simp [hf.2.1]
  | succ m ih =>
    have hstep := lengthODE_alpha_succ hf.2.2 m y
    have hstep_nat : f (consHead (allOnes (m + 1)) y) =
        2 * f (consHead (allOnes m) y) + k (consHead (allOnes m) y) := by omega
    rw [hstep_nat, ih, Finset.sum_range_succ, Nat.pow_succ]
    have hsum : 2 * ∑ u ∈ Finset.range m, 2 ^ (m - 1 - u) * k (consHead (allOnes u) y) =
        ∑ u ∈ Finset.range m, 2 ^ (m - u) * k (consHead (allOnes u) y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hum : u < m := Finset.mem_range.mp hu
      have he : m - u = (m - 1 - u) + 1 := by omega
      rw [he, Nat.pow_succ]; ring
    have hsub : m + 1 - 1 - m = 0 := by omega
    have hcongr : ∑ u ∈ Finset.range m, 2 ^ (m + 1 - 1 - u) * k (consHead (allOnes u) y) =
        ∑ u ∈ Finset.range m, 2 ^ (m - u) * k (consHead (allOnes u) y) :=
      Finset.sum_congr rfl fun u _ => by simp
    rw [hcongr, hsub, Nat.pow_zero, one_mul, Nat.mul_add, hsum]; ring

/-- The strict `ℓ-nODE` schema (modulo-`n` counting recursion for `FAC⁰[n]`, `n > 1`):
`f(0, y) = g(y) < n` and `∂f/∂ℓ = -n * k * ⌊f / (n - 1)⌋ + k` with `{0, 1}`-valued `k`. -/
@[expose] def IsLengthNODE (n : ℕ) {p : ℕ} (f : (Fin (p + 1) → ℕ) → ℕ)
    (g : (Fin p → ℕ) → ℕ) (k : (Fin (p + 1) → ℕ) → ℕ) : Prop :=
  1 < n ∧
  (∀ y, g y < n) ∧
  (∀ args, k args ≤ 1) ∧
  (∀ y, f (consHead 0 y) = g y) ∧
  IsLengthODE (fun args => (f args : ℤ))
    (fun args v => -(n : ℤ) * (k args : ℤ) * (v / ((n - 1 : ℕ) : ℤ)) + (k args : ℤ))

/-- Exact modular step identity for `ℓ-nODE`: for `n > 1`, `v < n`, `b ≤ 1`,
`v - n * b * (v / (n - 1)) + b = (v + b) % n`. -/
theorem nODE_step_eq_mod {n v b : ℕ} (hn : 1 < n) (hv : v < n) (hb : b ≤ 1) :
    (v : ℤ) + (-(n : ℤ) * (b : ℤ) * ((v : ℤ) / ((n - 1 : ℕ) : ℤ)) + (b : ℤ)) =
      (((v + b) % n : ℕ) : ℤ) := by
  have hdiv : ((v : ℤ) / ((n - 1 : ℕ) : ℤ)) = if v = n - 1 then 1 else 0 := by
    have hnat : ((v : ℤ) / ((n - 1 : ℕ) : ℤ)) = ((v / (n - 1) : ℕ) : ℤ) := rfl
    rw [hnat]
    split_ifs with h
    · subst h; rw [Nat.div_self (by omega)]; rfl
    · rw [Nat.div_eq_of_lt (by omega)]; rfl
  rw [hdiv]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
  · split_ifs <;> simp [Nat.mod_eq_of_lt hv]
  · split_ifs with h
    · subst h
      have hsum : n - 1 + 1 = n := by omega
      rw [hsum, Nat.mod_self]; push_cast; omega
    · have hlt : v + 1 < n := by omega
      rw [Nat.mod_eq_of_lt hlt]; push_cast; ring

/-- Exact closed form of `ℓ-nODE`:
`f(x, y) = (g(y) + ∑_{u < bitLen x} k(allOnes u, y)) % n`. -/
theorem isLengthNODE_closed_form {n p : ℕ} {f : (Fin (p + 1) → ℕ) → ℕ}
    {g : (Fin p → ℕ) → ℕ} {k : (Fin (p + 1) → ℕ) → ℕ}
    (hf : IsLengthNODE n f g k) (x : ℕ) (y : Fin p → ℕ) :
    f (consHead x y) = (g y + ∑ u ∈ Finset.range (bitLen x), k (consHead (allOnes u) y)) % n := by
  rcases hf with ⟨hn, hg, hk, h0, hode⟩
  have h1 := lengthODE_eq_alpha_len hode x y
  have hf_eq : f (consHead x y) = f (consHead (allOnes (bitLen x)) y) := Int.ofNat.inj h1
  rw [hf_eq]
  generalize bitLen x = m
  induction m with
  | zero =>
    simp only [allOnes_zero, h0, Finset.range_zero, Finset.sum_empty, add_zero]
    exact (Nat.mod_eq_of_lt (hg y)).symm
  | succ m ih =>
    have hstep := lengthODE_alpha_succ hode m y
    have hlt : f (consHead (allOnes m) y) < n := by rw [ih]; exact Nat.mod_lt _ (by omega)
    have hmod := nODE_step_eq_mod hn hlt (hk (consHead (allOnes m) y))
    have hstep_nat : f (consHead (allOnes (m + 1)) y) =
        (f (consHead (allOnes m) y) + k (consHead (allOnes m) y)) % n :=
      Int.ofNat.inj (hstep.trans hmod)
    rw [hstep_nat, ih, Finset.sum_range_succ, ← add_assoc, Nat.mod_add_mod]

/-- Range bound of `ℓ-nODE`: every value satisfies `f args < n`. -/
theorem isLengthNODE_lt {n p : ℕ} {f : (Fin (p + 1) → ℕ) → ℕ}
    {g : (Fin p → ℕ) → ℕ} {k : (Fin (p + 1) → ℕ) → ℕ}
    (hf : IsLengthNODE n f g k) (args : Fin (p + 1) → ℕ) : f args < n := by
  have hargs : args = consHead (args 0) (fun i => args i.succ) := by
    funext j; refine Fin.cases rfl (fun _ => rfl) j
  rw [hargs, isLengthNODE_closed_form hf]
  exact Nat.mod_lt _ (by have := hf.1; omega)

/-- Generalized `ℓ-0ODE` schema (arbitrary `ℕ`-valued increment `k` for `FTC⁰`):
`f(0, y) = g(y)` and `∂f/∂ℓ = k`. -/
@[expose] def IsLength0ODEGen {p : ℕ} (f : (Fin (p + 1) → ℕ) → ℕ)
    (g : (Fin p → ℕ) → ℕ) (k : (Fin (p + 1) → ℕ) → ℕ) : Prop :=
  (∀ y, f (consHead 0 y) = g y) ∧
  IsLengthODE (fun args => (f args : ℤ)) (fun args _ => (k args : ℤ))

/-- Strict `ℓ-0ODE` schema (`{0, 1}`-valued initial value `g` and increment `k` for `FTC⁰`). -/
@[expose] def IsLength0ODE {p : ℕ} (f : (Fin (p + 1) → ℕ) → ℕ)
    (g : (Fin p → ℕ) → ℕ) (k : (Fin (p + 1) → ℕ) → ℕ) : Prop :=
  (∀ y, g y ≤ 1) ∧
  (∀ args, k args ≤ 1) ∧
  IsLength0ODEGen f g k

/-- Exact closed form of generalized `ℓ-0ODE`:
`f(x, y) = g(y) + ∑_{u < bitLen x} k(allOnes u, y)`. -/
theorem isLength0ODEGen_closed_form {p : ℕ} {f : (Fin (p + 1) → ℕ) → ℕ}
    {g : (Fin p → ℕ) → ℕ} {k : (Fin (p + 1) → ℕ) → ℕ}
    (hf : IsLength0ODEGen f g k) (x : ℕ) (y : Fin p → ℕ) :
    f (consHead x y) = g y + ∑ u ∈ Finset.range (bitLen x), k (consHead (allOnes u) y) := by
  have hsum := lengthODE_eq_sum hf.2 x y
  change (f (consHead x y) : ℤ) = (f (consHead 0 y) : ℤ) +
    ∑ u ∈ Finset.range (bitLen x), (k (consHead (allOnes u) y) : ℤ) at hsum
  rw [hf.1] at hsum
  exact_mod_cast hsum

/-- Exact closed form of strict `ℓ-0ODE`:
`f(x, y) = g(y) + ∑_{u < bitLen x} k(allOnes u, y)`. -/
theorem isLength0ODE_closed_form {p : ℕ} {f : (Fin (p + 1) → ℕ) → ℕ}
    {g : (Fin p → ℕ) → ℕ} {k : (Fin (p + 1) → ℕ) → ℕ}
    (hf : IsLength0ODE f g k) (x : ℕ) (y : Fin p → ℕ) :
    f (consHead x y) = g y + ∑ u ∈ Finset.range (bitLen x), k (consHead (allOnes u) y) :=
  isLength0ODEGen_closed_form hf.2.2 x y

/-! ### Bridges to Boolean `MOD_q` Gates and Hamming Weight -/

/-- Any `ℓ-0ODE` solution with `g = 0` and indicator `k(allOnes u) = (bits u).toNat` computes the
exact Hamming weight of a Boolean string `bits : Fin m → Bool` at `x = allOnes m`. -/
theorem weight_eq_length0ODE {m : ℕ} (bits : Fin m → Bool)
    {f : (Fin 1 → ℕ) → ℕ} {k : (Fin 1 → ℕ) → ℕ}
    (hf : IsLength0ODE f (fun _ => 0) k)
    (hk : ∀ i : Fin m, k (consHead (allOnes i.val) Fin.elim0) = (bits i).toNat) :
    (Finset.univ.filter fun i : Fin m => bits i = true).card =
      f (consHead (allOnes m) Fin.elim0) := by
  rw [isLength0ODE_closed_form hf, bitLen_allOnes, zero_add]
  rw [Finset.card_filter, ← Fin.sum_univ_eq_sum_range (fun u => k (consHead (allOnes u) Fin.elim0))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hk i]; cases bits i <;> rfl

/-- Any `ℓ-nODE` solution (`n > 1`) with `g = 0` and indicator `k(allOnes u) = (bits u).toNat`
simulates `Cslib.Circuits.Boolean.modGate n m bits` at `x = allOnes m`. -/
theorem modGate_eq_decide_lengthNODE {n m : ℕ} (bits : Fin m → Bool)
    {f : (Fin 1 → ℕ) → ℕ} {k : (Fin 1 → ℕ) → ℕ}
    (hf : IsLengthNODE n f (fun _ => 0) k)
    (hk : ∀ i : Fin m, k (consHead (allOnes i.val) Fin.elim0) = (bits i).toNat) :
    modGate n m bits = decide (f (consHead (allOnes m) Fin.elim0) ≠ 0) := by
  have hsum : (Finset.univ.filter fun i : Fin m => bits i = true).card =
      ∑ u ∈ Finset.range m, k (consHead (allOnes u) Fin.elim0) := by
    rw [Finset.card_filter,
      ← Fin.sum_univ_eq_sum_range (fun u => k (consHead (allOnes u) Fin.elim0))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hk i]; cases bits i <;> rfl
  rw [modGate, isLengthNODE_closed_form hf, bitLen_allOnes, zero_add, hsum]

end

end CslibFrontier.Computability.Circuit.Boolean.DiscreteODE
