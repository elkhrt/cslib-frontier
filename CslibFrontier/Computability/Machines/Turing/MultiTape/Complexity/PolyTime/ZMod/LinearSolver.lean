/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.FiniteAbelian.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Polynomial-Time Linear Solver over `ZMod q`

This module provides a deterministic polynomial-time solver (`ComputableInPolyTime`) for dense
linear systems over `ZMod q` (`1 ≤ q`). Each elimination step performs unimodular `2 × 2`
Euclidean row reduction via `Nat.gcdA`/`Nat.gcdB`, preserves row count while strictly decreasing
column width, and extracts satisfying assignments by decision-to-search self-reduction.

## Main definitions

* `ZModRow`, `ZModInput`: dense linear system representation over `Fin q`.
* `zmodDecide`, `zmodSolve`: decision and witness-extraction algorithms for `ZModInput q`.

## Main results

* `zmodElimination_correct`, `zmodDecide_eq_true_iff`, `zmodSolve_spec`: correctness of decision
  and witness extraction.
* `isPolyTime_zmodDecide`, `isPolyTime_zmodSolve`: polynomial-time computability guarantees.
-/

public section

namespace CslibFrontier.Computability.PolyTime.ZMod

open Turing.MultiTapeTM

section ZModSolver

/-- Fixed-width encoding of `Fin q` of constant length `q`. -/
@[expose] def encFinFixed (q : ℕ) : Fin q ↪ List Bool where
  toFun i := List.replicate i.val true ++ List.replicate (q - i.val) false
  inj' i j h := by
    have hc := congrArg (List.count true) h
    simp only [List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte] at hc
    exact Fin.ext hc

theorem encFinFixed_apply (q : ℕ) (i : Fin q) :
    encFinFixed q i = List.replicate i.val true ++ List.replicate (q - i.val) false :=
  rfl

theorem length_encFinFixed (q : ℕ) (i : Fin q) : (encFinFixed q i).length = q := by
  rw [encFinFixed_apply, List.length_append, List.length_replicate, List.length_replicate]
  omega

/-- A dense linear equation row over `Fin q`. -/
@[ext] structure ZModRow (q : ℕ) where
  /-- Coefficient vector. -/
  coeffs : List (Fin q)
  /-- Right-hand side. -/
  rhs : Fin q
  deriving DecidableEq

/-- A dense linear system over `Fin q` with declared variable count `width`. -/
@[ext] structure ZModInput (q : ℕ) where
  /-- Number of variables (unary-encoded). -/
  width : ℕ
  /-- Equation rows. -/
  rows : List (ZModRow q)
  deriving DecidableEq

/-- Framed encoding of a `ZModRow q`. -/
@[expose] def encZModRow (q : ℕ) : ZModRow q ↪ List Bool :=
  ⟨fun r => encPair (encList (encFinFixed q)) (encFinFixed q) (r.coeffs, r.rhs),
    fun r s h => by
      have h' := (encPair (encList (encFinFixed q)) (encFinFixed q)).injective h
      exact ZModRow.ext (congrArg Prod.fst h') (congrArg Prod.snd h')⟩

theorem encZModRow_apply (q : ℕ) (r : ZModRow q) :
    encZModRow q r = encPair (encList (encFinFixed q)) (encFinFixed q) (r.coeffs, r.rhs) :=
  rfl

/-- Framed encoding of a `ZModInput q`. -/
@[expose] def encZModInput (q : ℕ) : ZModInput q ↪ List Bool :=
  ⟨fun inp => encPair encUnary (encList (encZModRow q)) (inp.width, inp.rows),
    fun a b h => by
      have h' := (encPair encUnary (encList (encZModRow q))).injective h
      exact ZModInput.ext (congrArg Prod.fst h') (congrArg Prod.snd h')⟩

theorem encZModInput_apply (q : ℕ) (inp : ZModInput q) :
    encZModInput q inp = encPair encUnary (encList (encZModRow q)) (inp.width, inp.rows) :=
  rfl

@[fun_prop]
theorem isPolyTime_encZModRow_mk {q : ℕ} {Input : Type} {encIn : Input ↪ List Bool}
    {c : Input → List (Fin q)} {r : Input → Fin q}
    (hc : ComputableInPolyTime c encIn (encList (encFinFixed q)))
    (hr : ComputableInPolyTime r encIn (encFinFixed q)) :
    ComputableInPolyTime (fun x => ZModRow.mk (c x) (r x)) encIn (encZModRow q) :=
  (hc.prod hr).of_enc_eq fun _ => rfl

@[fun_prop]
theorem isPolyTime_zmodRow_coeffs {q : ℕ} :
    ComputableInPolyTime (fun r : ZModRow q => r.coeffs) (encZModRow q)
      (encList (encFinFixed q)) :=
  (ComputableInPolyTime.of_eq (encIn := encZModRow q)
    (encOut := encPair (encList (encFinFixed q)) (encFinFixed q))
    (f := fun r => (r.coeffs, r.rhs)) fun _ => rfl).fst'

@[fun_prop]
theorem isPolyTime_zmodRow_rhs {q : ℕ} :
    ComputableInPolyTime (fun r : ZModRow q => r.rhs) (encZModRow q) (encFinFixed q) :=
  (ComputableInPolyTime.of_eq (encIn := encZModRow q)
    (encOut := encPair (encList (encFinFixed q)) (encFinFixed q))
    (f := fun r => (r.coeffs, r.rhs)) fun _ => rfl).snd'

@[fun_prop]
theorem isPolyTime_zmodInput_width {q : ℕ} :
    ComputableInPolyTime (fun inp : ZModInput q => inp.width) (encZModInput q) encUnary :=
  (ComputableInPolyTime.of_eq (encIn := encZModInput q)
    (encOut := encPair encUnary (encList (encZModRow q)))
    (f := fun inp => (inp.width, inp.rows)) fun _ => rfl).fst'

@[fun_prop]
theorem isPolyTime_zmodInput_rows {q : ℕ} :
    ComputableInPolyTime (fun inp : ZModInput q => inp.rows) (encZModInput q)
      (encList (encZModRow q)) :=
  (ComputableInPolyTime.of_eq (encIn := encZModInput q)
    (encOut := encPair encUnary (encList (encZModRow q)))
    (f := fun inp => (inp.width, inp.rows)) fun _ => rfl).snd'

@[fun_prop]
theorem isPolyTime_zmodInput_mk {q : ℕ} {Input : Type} {encIn : Input ↪ List Bool}
    {w : Input → ℕ} {rs : Input → List (ZModRow q)}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hrs : ComputableInPolyTime rs encIn (encList (encZModRow q))) :
    ComputableInPolyTime (fun x => ZModInput.mk (w x) (rs x)) encIn (encZModInput q) :=
  (hw.prod hrs).of_enc_eq fun _ => rfl

/-- Dot product modulo `q`. -/
@[expose] def zmodDot {q : ℕ} [NeZero q] : List (Fin q) → List (Fin q) → ZMod q
  | a :: as, x :: xs => (a.val : ZMod q) * (x.val : ZMod q) + zmodDot as xs
  | _, _ => 0

/-- Width predicate for a `ZModRow q` system. -/
@[expose] def ZModWidth {q : ℕ} (n : ℕ) (rows : List (ZModRow q)) : Prop :=
  ∀ r ∈ rows, r.coeffs.length = n

/-- Satisfaction of a system of `ZModRow q` equations by `a : List (Fin q)`. -/
@[expose] def ZModHolds {q : ℕ} [NeZero q] (rows : List (ZModRow q)) (a : List (Fin q)) : Prop :=
  ∀ r ∈ rows, zmodDot r.coeffs a = (r.rhs.val : ZMod q)

/-- Existence of a solution of declared length `n`. -/
@[expose] def ZModSatisfiable {q : ℕ} [NeZero q] (n : ℕ) (rows : List (ZModRow q)) : Prop :=
  ∃ a : List (Fin q), a.length = n ∧ ZModHolds rows a

/-- Linear combination `c * r₁ + d * r₂` modulo `q` for `c, d : Fin q`. -/
@[expose] def zmodComb {q : ℕ} [NeZero q] (c d : Fin q) (r₁ r₂ : ZModRow q) : ZModRow q :=
  let op : Fin q × Fin q → Fin q := fun p =>
    ⟨(c.val * p.1.val + d.val * p.2.val) % q, Nat.mod_lt _ (NeZero.pos q)⟩
  ⟨(r₁.coeffs.zip r₂.coeffs).map op, op (r₁.rhs, r₂.rhs)⟩

/-- Scaling a single row by `c : Fin q`. -/
@[expose] def zmodScale {q : ℕ} [NeZero q] (c : Fin q) (r : ZModRow q) : ZModRow q :=
  let op : Fin q → Fin q := fun x => ⟨(c.val * x.val) % q, Nat.mod_lt _ (NeZero.pos q)⟩
  ⟨r.coeffs.map op, op r.rhs⟩

/-- Dropping the leading column of a row. -/
@[expose] def zmodDropHead {q : ℕ} (r : ZModRow q) : ZModRow q :=
  ⟨r.coeffs.tail, r.rhs⟩

/-- Bézout multipliers `(u, v, b', a') : Fin q × Fin q × Fin q × Fin q` for two leading
coefficients `a, b : Fin q`. -/
@[expose] def bezoutQuad {q : ℕ} [NeZero q] (a b : Fin q) : Fin q × Fin q × Fin q × Fin q :=
  if a.val = 0 ∧ b.val = 0 then (⟨1 % q, Nat.mod_lt _ (NeZero.pos q)⟩,
    ⟨0, NeZero.pos q⟩, ⟨0, NeZero.pos q⟩, ⟨1 % q, Nat.mod_lt _ (NeZero.pos q)⟩)
  else
    let g := Nat.gcd a.val b.val
    let u : Fin q := ⟨((Nat.gcdA a.val b.val % (q : ℤ) + q) % q).toNat, by
      have hq : (0 : ℤ) < q := Int.natCast_pos.2 (NeZero.pos q)
      have hmod := Int.emod_lt_of_pos ((Nat.gcdA a.val b.val % (q : ℤ) + q)) hq
      have hnn := Int.emod_nonneg (Nat.gcdA a.val b.val % (q : ℤ) + q) hq.ne'
      omega⟩
    let v : Fin q := ⟨((Nat.gcdB a.val b.val % (q : ℤ) + q) % q).toNat, by
      have hq : (0 : ℤ) < q := Int.natCast_pos.2 (NeZero.pos q)
      have hmod := Int.emod_lt_of_pos ((Nat.gcdB a.val b.val % (q : ℤ) + q)) hq
      have hnn := Int.emod_nonneg (Nat.gcdB a.val b.val % (q : ℤ) + q) hq.ne'
      omega⟩
    let b' : Fin q := ⟨b.val / g, lt_of_le_of_lt (Nat.div_le_self _ _) b.isLt⟩
    let a' : Fin q := ⟨a.val / g, lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt⟩
    (u, v, b', a')

/-- Modular negation in `Fin q`. -/
@[expose] def negFin {q : ℕ} [NeZero q] (x : Fin q) : Fin q :=
  ⟨(q - x.val) % q, Nat.mod_lt _ (NeZero.pos q)⟩

/-- One step of the left fold eliminating column 0 across a list of rows. -/
@[expose] def zmodFoldStep {q : ℕ} [NeZero q]
    (st : Option (ZModRow q) × List (ZModRow q)) (r : ZModRow q) :
    Option (ZModRow q) × List (ZModRow q) :=
  let h0 : Fin q := ⟨0, NeZero.pos q⟩
  if r.coeffs.headD h0 = h0 then
    (st.1, zmodDropHead r :: st.2)
  else
    match st.1 with
    | none => (some r, st.2)
    | some p =>
      let quad := bezoutQuad (p.coeffs.headD h0) (r.coeffs.headD h0)
      let p' := zmodComb quad.1 quad.2.1 p r
      let r' := zmodComb quad.2.2.1 (negFin quad.2.2.2) p r
      (some p', zmodDropHead r' :: st.2)

/-- Eliminate column 0 by unimodular `2 × 2` reduction and finish with `q / gcd(p.head, q)`. -/
@[expose] def zmodStep {q : ℕ} [NeZero q] (rows : List (ZModRow q)) : List (ZModRow q) :=
  let h0 : Fin q := ⟨0, NeZero.pos q⟩
  let st := rows.foldl zmodFoldStep (none, [])
  match st.1 with
  | none => st.2
  | some p =>
    let d : Fin q := ⟨(q / Nat.gcd (p.coeffs.headD h0).val q) % q, Nat.mod_lt _ (NeZero.pos q)⟩
    zmodDropHead (zmodScale d p) :: st.2

/-- Decide width and satisfiability of a dense `ZModInput q`. -/
@[expose] def zmodDecide {q : ℕ} [NeZero q] (inp : ZModInput q) : Bool :=
  let h0 : Fin q := ⟨0, NeZero.pos q⟩
  inp.rows.all (fun r => decide (r.coeffs.length = inp.width)) &&
    (zmodStep^[inp.width] inp.rows).all (fun r => decide (r.rhs = h0))

/-! ### Correctness of `zmodStep` and `zmodDecide` -/

private theorem zmod_cast_mod {q : ℕ} (n : ℕ) :
    ((n % q : ℕ) : ZMod q) = (n : ZMod q) := by
  simp

private theorem zmodDot_comb {q : ℕ} [NeZero q] (c d : Fin q) {r₁ r₂ : ZModRow q}
    (hlen : r₁.coeffs.length = r₂.coeffs.length) (a : List (Fin q)) :
    zmodDot (zmodComb c d r₁ r₂).coeffs a =
      (c.val : ZMod q) * zmodDot r₁.coeffs a + (d.val : ZMod q) * zmodDot r₂.coeffs a := by
  rcases r₁ with ⟨cs₁, rhs₁⟩
  rcases r₂ with ⟨cs₂, rhs₂⟩
  dsimp only [zmodComb]
  induction cs₁ generalizing cs₂ a with
  | nil =>
    cases cs₂ with
    | nil => simp [zmodDot]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases cs₂ with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases a with
      | nil => simp [zmodDot]
      | cons z zs =>
        simp only [List.zip_cons_cons, List.map_cons, zmodDot, zmod_cast_mod, ih zs ys hlen]
        push_cast
        ring

private theorem zmodComb_rhs {q : ℕ} [NeZero q] (c d : Fin q) (r₁ r₂ : ZModRow q) :
    ((zmodComb c d r₁ r₂).rhs.val : ZMod q) =
      (c.val : ZMod q) * (r₁.rhs.val : ZMod q) + (d.val : ZMod q) * (r₂.rhs.val : ZMod q) := by
  simp only [zmodComb, zmod_cast_mod]
  push_cast
  ring

private theorem zmodDot_scale {q : ℕ} [NeZero q] (c : Fin q) (r : ZModRow q) (a : List (Fin q)) :
    zmodDot (zmodScale c r).coeffs a = (c.val : ZMod q) * zmodDot r.coeffs a := by
  rcases r with ⟨cs, rhs⟩
  dsimp only [zmodScale]
  induction cs generalizing a with
  | nil => simp [zmodDot]
  | cons x xs ih =>
    cases a with
    | nil => simp [zmodDot]
    | cons z zs =>
      simp only [List.map_cons, zmodDot, zmod_cast_mod, ih zs]
      push_cast
      ring

private theorem zmodScale_rhs {q : ℕ} [NeZero q] (c : Fin q) (r : ZModRow q) :
    ((zmodScale c r).rhs.val : ZMod q) = (c.val : ZMod q) * (r.rhs.val : ZMod q) := by
  simp only [zmodScale, zmod_cast_mod]
  push_cast
  ring

private theorem zmodDot_cons {q : ℕ} [NeZero q] (r : ZModRow q) (x : Fin q) (xs : List (Fin q)) :
    zmodDot r.coeffs (x :: xs) =
      ((r.coeffs.headD ⟨0, NeZero.pos q⟩).val : ZMod q) * (x.val : ZMod q) +
        zmodDot (zmodDropHead r).coeffs xs := by
  cases hc : r.coeffs with
  | nil => simp [hc, zmodDot, zmodDropHead]
  | cons c cs => simp [hc, zmodDot, zmodDropHead]

private theorem negFin_cast {q : ℕ} [NeZero q] (x : Fin q) :
    ((negFin x).val : ZMod q) = -(x.val : ZMod q) := by
  dsimp only [negFin]
  rw [zmod_cast_mod, Nat.cast_sub x.isLt.le, ZMod.natCast_self, zero_sub]

private theorem int_emod_cast_zmod {q : ℕ} [NeZero q] (z : ℤ) :
    ((((z % (q : ℤ) + q) % q).toNat : ℕ) : ZMod q) = (z : ZMod q) := by
  have hq : (0 : ℤ) < q := Int.natCast_pos.2 (NeZero.pos q)
  have hnn : 0 ≤ (z % (q : ℤ) + q) % q := Int.emod_nonneg _ hq.ne'
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
  calc
    (((z % (q : ℤ) + q) % q : ℤ) : ZMod q)
      = ((z % (q : ℤ) + q : ℤ) : ZMod q) := ZMod.intCast_mod _ q
    _ = ((z % (q : ℤ) : ℤ) : ZMod q) + ((q : ℕ) : ZMod q) := by push_cast; rfl
    _ = (z : ZMod q) + 0 := by rw [ZMod.intCast_mod, ZMod.natCast_self]
    _ = (z : ZMod q) := add_zero _

private theorem bezoutQuad_spec {q : ℕ} [NeZero q] {a b : Fin q}
    (ha : a ≠ ⟨0, NeZero.pos q⟩) :
    let quad := bezoutQuad a b
    let g := Nat.gcd a.val b.val
    ((quad.1.val : ZMod q) * (a.val : ZMod q) + (quad.2.1.val : ZMod q) * (b.val : ZMod q) =
        (g : ZMod q)) ∧
      ((quad.2.2.1.val : ZMod q) * (a.val : ZMod q) +
          ((negFin quad.2.2.2).val : ZMod q) * (b.val : ZMod q) = 0) ∧
      ((quad.1.val : ZMod q) * (quad.2.2.2.val : ZMod q) +
          (quad.2.1.val : ZMod q) * (quad.2.2.1.val : ZMod q) = 1) := by
  have ha0 : a.val ≠ 0 := fun h => ha (Fin.ext h)
  have hnot : ¬ (a.val = 0 ∧ b.val = 0) := fun h => ha0 h.1
  dsimp only [bezoutQuad]
  simp only [hnot, ↓reduceIte]
  set g := Nat.gcd a.val b.val
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b.val (Nat.pos_of_ne_zero ha0)
  have hbez0 : (g : ℤ) = (a.val : ℤ) * Nat.gcdA a.val b.val +
      (b.val : ℤ) * Nat.gcdB a.val b.val := Nat.gcd_eq_gcd_ab a.val b.val
  have hbez : (g : ℤ) = Nat.gcdA a.val b.val * (a.val : ℤ) +
      Nat.gcdB a.val b.val * (b.val : ℤ) := by linarith
  have hga : g ∣ a.val := Nat.gcd_dvd_left a.val b.val
  have hgb : g ∣ b.val := Nat.gcd_dvd_right a.val b.val
  have hu : (((((Nat.gcdA a.val b.val % (q : ℤ) + q) % q).toNat : ℕ) : ZMod q)) =
      (Nat.gcdA a.val b.val : ZMod q) := int_emod_cast_zmod _
  have hv : (((((Nat.gcdB a.val b.val % (q : ℤ) + q) % q).toNat : ℕ) : ZMod q)) =
      (Nat.gcdB a.val b.val : ZMod q) := int_emod_cast_zmod _
  refine ⟨?_, ?_, ?_⟩
  · rw [hu, hv]
    have h1 := congrArg (Int.cast (R := ZMod q)) hbez.symm
    simpa using h1
  · rw [negFin_cast]
    have hmul : (b.val / g) * a.val = (a.val / g) * b.val := by
      have h1 : (b.val / g) * g = b.val := Nat.div_mul_cancel hgb
      have h2 : (a.val / g) * g = a.val := Nat.div_mul_cancel hga
      nlinarith
    have hmulZ : ((b.val / g : ℕ) : ZMod q) * (a.val : ZMod q) =
        ((a.val / g : ℕ) : ZMod q) * (b.val : ZMod q) := by
      have h1 := congrArg (Nat.cast (R := ZMod q)) hmul
      simpa using h1
    rw [hmulZ]
    ring
  · rw [hu, hv]
    have hdet : Nat.gcdA a.val b.val * ((a.val / g : ℕ) : ℤ) +
        Nat.gcdB a.val b.val * ((b.val / g : ℕ) : ℤ) = 1 := by
      have h1 : ((a.val / g : ℕ) : ℤ) * (g : ℤ) = (a.val : ℤ) := by
        exact_mod_cast Nat.div_mul_cancel hga
      have h2 : ((b.val / g : ℕ) : ℤ) * (g : ℤ) = (b.val : ℤ) := by
        exact_mod_cast Nat.div_mul_cancel hgb
      have hmul : (g : ℤ) * (Nat.gcdA a.val b.val * ((a.val / g : ℕ) : ℤ) +
          Nat.gcdB a.val b.val * ((b.val / g : ℕ) : ℤ)) = (g : ℤ) * 1 := by
        calc
          (g : ℤ) * (Nat.gcdA a.val b.val * ((a.val / g : ℕ) : ℤ) +
              Nat.gcdB a.val b.val * ((b.val / g : ℕ) : ℤ))
            = Nat.gcdA a.val b.val * (((a.val / g : ℕ) : ℤ) * (g : ℤ)) +
                Nat.gcdB a.val b.val * (((b.val / g : ℕ) : ℤ) * (g : ℤ)) := by ring
          _ = Nat.gcdA a.val b.val * (a.val : ℤ) + Nat.gcdB a.val b.val * (b.val : ℤ) := by
              rw [h1, h2]
          _ = (g : ℤ) * 1 := by rw [← hbez, mul_one]
      exact mul_left_cancel₀ (by exact_mod_cast hg_pos.ne') hmul
    have hdetZ := congrArg (Int.cast (R := ZMod q)) hdet
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] at hdetZ
    simpa only [g] using hdetZ

private theorem zmodComb_pair_iff {q : ℕ} [NeZero q] (p r : ZModRow q)
    (hlen : p.coeffs.length = r.coeffs.length) (x : List (Fin q))
    {u v b' a' : Fin q}
    (hdet : (u.val : ZMod q) * (a'.val : ZMod q) + (v.val : ZMod q) * (b'.val : ZMod q) = 1) :
    (zmodDot (zmodComb u v p r).coeffs x = ((zmodComb u v p r).rhs.val : ZMod q) ∧
      zmodDot (zmodComb b' (negFin a') p r).coeffs x =
        ((zmodComb b' (negFin a') p r).rhs.val : ZMod q)) ↔
      (zmodDot p.coeffs x = (p.rhs.val : ZMod q) ∧
        zmodDot r.coeffs x = (r.rhs.val : ZMod q)) := by
  rw [zmodDot_comb u v hlen, zmodComb_rhs, zmodDot_comb b' (negFin a') hlen, zmodComb_rhs,
    negFin_cast]
  constructor
  · rintro ⟨h1, h2⟩
    have hp : zmodDot p.coeffs x = (p.rhs.val : ZMod q) := by
      have hcomb := congrArg₂ (· + ·) (congrArg (· * (a'.val : ZMod q)) h1)
        (congrArg (· * (v.val : ZMod q)) h2)
      linear_combination hcomb -
        (zmodDot p.coeffs x - (p.rhs.val : ZMod q)) * hdet
    have hr : zmodDot r.coeffs x = (r.rhs.val : ZMod q) := by
      have hcomb := congrArg₂ (· - ·) (congrArg (· * (b'.val : ZMod q)) h1)
        (congrArg (· * (u.val : ZMod q)) h2)
      linear_combination hcomb -
        (zmodDot r.coeffs x - (r.rhs.val : ZMod q)) * hdet
    exact ⟨hp, hr⟩
  · rintro ⟨hp, hr⟩
    exact ⟨by rw [hp, hr], by rw [hp, hr]⟩

private theorem zmodRow_head_comb {q : ℕ} [NeZero q] (c d : Fin q) {r₁ r₂ : ZModRow q}
    (h1 : 0 < r₁.coeffs.length) (h2 : 0 < r₂.coeffs.length) :
    ((zmodComb c d r₁ r₂).coeffs.headD ⟨0, NeZero.pos q⟩).val =
      (c.val * (r₁.coeffs.headD ⟨0, NeZero.pos q⟩).val +
        d.val * (r₂.coeffs.headD ⟨0, NeZero.pos q⟩).val) % q := by
  cases hc1 : r₁.coeffs with
  | nil => simp [hc1] at h1
  | cons x xs =>
    cases hc2 : r₂.coeffs with
    | nil => simp [hc2] at h2
    | cons y ys =>
      simp [zmodComb, hc1, hc2]

private theorem exists_zmod_mul_eq_iff {q : ℕ} [NeZero q] (a c : ZMod q) :
    (∃ x : Fin q, a * (x.val : ZMod q) = c) ↔
      ((q / Nat.gcd a.val q : ℕ) : ZMod q) * c = 0 := by
  set g := Nat.gcd a.val q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a.val (NeZero.pos q)
  have hga : g ∣ a.val := Nat.gcd_dvd_left a.val q
  have hgq : g ∣ q := Nat.gcd_dvd_right a.val q
  have hqg_mul : (q / g) * g = q := Nat.div_mul_cancel hgq
  constructor
  · rintro ⟨x, rfl⟩
    have ha_eq : (a.val : ZMod q) = (g : ZMod q) * ((a.val / g : ℕ) : ZMod q) := by
      have h := congrArg (Nat.cast (R := ZMod q)) (Nat.mul_div_cancel' hga).symm
      simpa using h
    have hq0 : ((q / g : ℕ) : ZMod q) * (g : ZMod q) = 0 := by
      have h1 := congrArg (Nat.cast (R := ZMod q)) hqg_mul
      simpa using h1
    calc
      ((q / g : ℕ) : ZMod q) * (a * (x.val : ZMod q))
        = ((q / g : ℕ) : ZMod q) * ((a.val : ZMod q) * (x.val : ZMod q)) := by
          rw [ZMod.natCast_zmod_val]
      _ = (((q / g : ℕ) : ZMod q) * (g : ZMod q)) * ((a.val / g : ℕ) : ZMod q) *
            (x.val : ZMod q) := by
          rw [ha_eq]; ring
      _ = 0 := by rw [hq0, zero_mul, zero_mul]
  · intro hc
    have hdiv : (g : ℤ) ∣ (c.val : ℤ) := by
      have hc' : (((q / g : ℕ) * c.val : ℕ) : ZMod q) = 0 := by
        simpa [ZMod.natCast_zmod_val] using hc
      rw [ZMod.natCast_eq_zero_iff] at hc'
      obtain ⟨k, hk⟩ := hc'
      have h1 : ((q / g : ℕ) : ℤ) * (c.val : ℤ) = ((q / g : ℕ) : ℤ) * (g : ℤ) * (k : ℤ) := by
        have hq' : (q : ℤ) = ((q / g : ℕ) : ℤ) * (g : ℤ) := by exact_mod_cast hqg_mul.symm
        calc
          ((q / g : ℕ) : ℤ) * (c.val : ℤ) = (q : ℤ) * (k : ℤ) := by exact_mod_cast hk
          _ = ((q / g : ℕ) : ℤ) * (g : ℤ) * (k : ℤ) := by rw [hq']
      have hqg_pos : (0 : ℤ) < (q / g : ℕ) := by
        exact_mod_cast Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hgq) hg_pos
      have h2 : (c.val : ℤ) = (g : ℤ) * (k : ℤ) :=
        mul_left_cancel₀ hqg_pos.ne' (by linarith)
      exact ⟨k, h2⟩
    obtain ⟨k, hk⟩ := hdiv
    have hbez0 : (g : ℤ) = (a.val : ℤ) * Nat.gcdA a.val q + (q : ℤ) * Nat.gcdB a.val q :=
      Nat.gcd_eq_gcd_ab a.val q
    have hbez : (g : ℤ) = Nat.gcdA a.val q * (a.val : ℤ) + Nat.gcdB a.val q * (q : ℤ) := by
      linarith
    set x0 : ZMod q := (Nat.gcdA a.val q : ZMod q) * (k : ZMod q)
    refine ⟨⟨x0.val, x0.val_lt⟩, ?_⟩
    rw [ZMod.natCast_zmod_val]
    have h1 : (a.val : ZMod q) * (Nat.gcdA a.val q : ZMod q) = (g : ZMod q) := by
      have hbezZ := congrArg (Int.cast (R := ZMod q)) hbez
      simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_self,
        mul_zero, add_zero] at hbezZ
      rw [mul_comm, ← hbezZ]
    calc
      a * x0 = (a.val : ZMod q) * ((Nat.gcdA a.val q : ZMod q) * (k : ZMod q)) := by
        rw [ZMod.natCast_zmod_val]
      _ = ((a.val : ZMod q) * (Nat.gcdA a.val q : ZMod q)) * (k : ZMod q) := by ring
      _ = (g : ZMod q) * (k : ZMod q) := by rw [h1]
      _ = (c.val : ZMod q) := by
        have hkZ := congrArg (Int.cast (R := ZMod q)) hk.symm
        simpa using hkZ
      _ = c := ZMod.natCast_zmod_val c

private structure FoldInv {q : ℕ} [NeZero q] (n : ℕ)
    (st : Option (ZModRow q) × List (ZModRow q)) : Prop where
  width_acc : ZModWidth n st.2
  pivot_spec : ∀ p, st.1 = some p →
    p.coeffs.length = n + 1 ∧ p.coeffs.headD ⟨0, NeZero.pos q⟩ ≠ ⟨0, NeZero.pos q⟩

private def FoldHolds {q : ℕ} [NeZero q] (st : Option (ZModRow q) × List (ZModRow q))
    (x : Fin q) (xs : List (Fin q)) : Prop :=
  (∀ p, st.1 = some p → zmodDot p.coeffs (x :: xs) = (p.rhs.val : ZMod q)) ∧
    ZModHolds st.2 xs

private theorem zmodFoldStep_inv {q : ℕ} [NeZero q] {n : ℕ}
    {st : Option (ZModRow q) × List (ZModRow q)} {r : ZModRow q}
    (hst : FoldInv n st) (hr : r.coeffs.length = n + 1) :
    FoldInv n (zmodFoldStep st r) := by
  set h0 : Fin q := ⟨0, NeZero.pos q⟩
  dsimp only [zmodFoldStep]
  split_ifs with hhead
  · refine ⟨fun e he => ?_, hst.pivot_spec⟩
    rcases List.mem_cons.mp he with rfl | he
    · simp [zmodDropHead, hr]
    · exact hst.width_acc e he
  · cases hp : st.1 with
    | none =>
      refine ⟨hst.width_acc, fun p hp' => ?_⟩
      cases hp'
      exact ⟨hr, hhead⟩
    | some p =>
      obtain ⟨hp_len, hp_head⟩ := hst.pivot_spec p hp
      set quad := bezoutQuad (p.coeffs.headD h0) (r.coeffs.headD h0)
      refine ⟨fun e he => ?_, fun p'' hp'' => ?_⟩
      · rcases List.mem_cons.mp he with rfl | he
        · simp [zmodDropHead, zmodComb, hp_len, hr]
        · exact hst.width_acc e he
      · cases hp''
        have hlen : (zmodComb quad.1 quad.2.1 p r).coeffs.length = n + 1 := by
          simp [zmodComb, hp_len, hr]
        refine ⟨hlen, fun hzero => ?_⟩
        have hcast : ((zmodComb quad.1 quad.2.1 p r).coeffs.headD h0).val = 0 :=
          congrArg Fin.val hzero
        have hmod := zmodRow_head_comb quad.1 quad.2.1
          (by omega : 0 < p.coeffs.length) (by omega : 0 < r.coeffs.length)
        have hbez := (bezoutQuad_spec (b := r.coeffs.headD h0) hp_head).1
        have hmodZ : (((zmodComb quad.1 quad.2.1 p r).coeffs.headD h0).val : ZMod q) = 0 := by
          rw [hcast]; simp
        rw [hmod, zmod_cast_mod] at hmodZ
        push_cast at hmodZ
        rw [hmodZ] at hbez
        set g := Nat.gcd (p.coeffs.headD h0).val (r.coeffs.headD h0).val
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero fun h =>
          hp_head (Fin.ext h))
        have hg_lt : g < q := lt_of_le_of_lt (Nat.gcd_le_left _ (Nat.pos_of_ne_zero fun h =>
          hp_head (Fin.ext h))) (p.coeffs.headD h0).isLt
        have hq_dvd : q ∣ g := (ZMod.natCast_eq_zero_iff g q).1 hbez.symm
        have hle := Nat.le_of_dvd hg_pos hq_dvd
        omega

private theorem zmodFoldStep_equiv {q : ℕ} [NeZero q] {n : ℕ}
    {st : Option (ZModRow q) × List (ZModRow q)} {r : ZModRow q}
    (hst : FoldInv n st) (hr : r.coeffs.length = n + 1) (x : Fin q) (xs : List (Fin q)) :
    FoldHolds (zmodFoldStep st r) x xs ↔
      FoldHolds st x xs ∧ zmodDot r.coeffs (x :: xs) = (r.rhs.val : ZMod q) := by
  set h0 : Fin q := ⟨0, NeZero.pos q⟩
  dsimp only [zmodFoldStep]
  split_ifs with hhead
  · have hr_eq : zmodDot (zmodDropHead r).coeffs xs = zmodDot r.coeffs (x :: xs) := by
      rw [zmodDot_cons, hhead]
      simp
    simp only [FoldHolds, ZModHolds, List.mem_cons, forall_eq_or_imp, hr_eq]
    tauto
  · cases hp : st.1 with
    | none =>
      dsimp only [FoldHolds, ZModHolds]
      simp only [hp, Option.some.injEq]
      constructor
      · intro h
        exact ⟨⟨fun _ hh => (by cases hh), h.2⟩, h.1 r rfl⟩
      · intro h
        exact ⟨fun _ hp' => hp' ▸ h.2, h.1.2⟩
    | some p =>
      obtain ⟨hp_len, hp_head⟩ := hst.pivot_spec p hp
      set quad := bezoutQuad (p.coeffs.headD h0) (r.coeffs.headD h0)
      obtain ⟨_, hzero, hdet⟩ := bezoutQuad_spec (b := r.coeffs.headD h0) hp_head
      set r' := zmodComb quad.2.2.1 (negFin quad.2.2.2) p r
      have hr'_head : ((r'.coeffs.headD h0).val : ZMod q) = 0 := by
        rw [zmodRow_head_comb quad.2.2.1 (negFin quad.2.2.2)
          (by omega : 0 < p.coeffs.length) (by omega : 0 < r.coeffs.length), zmod_cast_mod]
        push_cast
        exact hzero
      have hr'_eq : zmodDot (zmodDropHead r').coeffs xs = zmodDot r'.coeffs (x :: xs) := by
        rw [zmodDot_cons, hr'_head, zero_mul, zero_add]
      have hpair := zmodComb_pair_iff p r (hp_len.trans hr.symm) (x :: xs) hdet
      dsimp only [FoldHolds, ZModHolds]
      simp only [hp, Option.some.injEq, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨hp', hr', hrest⟩
        have h1 := hp' _ rfl
        have h2 : zmodDot r'.coeffs (x :: xs) = (r'.rhs.val : ZMod q) := by
          rw [← hr'_eq]; exact hr'
        have hpr := hpair.mp ⟨h1, h2⟩
        exact ⟨⟨fun _ h => h ▸ hpr.1, hrest⟩, hpr.2⟩
      · rintro ⟨⟨hp', hrest⟩, hr'⟩
        have hpr := hpair.mpr ⟨hp' p rfl, hr'⟩
        refine ⟨fun _ h => h ▸ hpr.1, ?_, hrest⟩
        rw [hr'_eq]; exact hpr.2

private theorem zmodFoldl_spec {q : ℕ} [NeZero q] (n : ℕ) (rows : List (ZModRow q))
    (hrows : ZModWidth (n + 1) rows) :
    FoldInv n (rows.foldl zmodFoldStep (none, [])) ∧
      ∀ x xs, FoldHolds (rows.foldl zmodFoldStep (none, [])) x xs ↔
        ZModHolds rows (x :: xs) := by
  have hgen : ∀ (l : List (ZModRow q)), ZModWidth (n + 1) l →
      ∀ (st : Option (ZModRow q) × List (ZModRow q)), FoldInv n st →
        FoldInv n (l.foldl zmodFoldStep st) ∧
          ∀ x xs, FoldHolds (l.foldl zmodFoldStep st) x xs ↔
            FoldHolds st x xs ∧ ZModHolds l (x :: xs) := by
    intro l hl
    induction l with
    | nil =>
      intro st hst
      refine ⟨hst, fun x xs => ?_⟩
      simp [ZModHolds]
    | cons r rs ih =>
      intro st hst
      have hr : r.coeffs.length = n + 1 := hl r List.mem_cons_self
      have hrs : ZModWidth (n + 1) rs := fun e he => hl e (List.mem_cons_of_mem _ he)
      obtain ⟨hinv, heq⟩ := ih hrs (zmodFoldStep st r) (zmodFoldStep_inv hst hr)
      refine ⟨hinv, fun x xs => ?_⟩
      rw [List.foldl_cons, heq x xs, zmodFoldStep_equiv hst hr x xs]
      simp only [ZModHolds, List.mem_cons, forall_eq_or_imp]
      tauto
  have hinit : FoldInv n (none, ([] : List (ZModRow q))) :=
    ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  obtain ⟨hinv, heq⟩ := hgen rows hrows (none, []) hinit
  refine ⟨hinv, fun x xs => ?_⟩
  rw [heq x xs]
  have hfold0 : FoldHolds (none, ([] : List (ZModRow q))) x xs :=
    ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  tauto

/-- `zmodStep` reduces width by 1. -/
theorem width_zmodStep {q : ℕ} [NeZero q] {n : ℕ} {rows : List (ZModRow q)}
    (h : ZModWidth (n + 1) rows) : ZModWidth n (zmodStep rows) := by
  obtain ⟨hinv, _⟩ := zmodFoldl_spec n rows h
  dsimp only [zmodStep]
  cases hp : (rows.foldl zmodFoldStep (none, [])).1 with
  | none => exact hinv.width_acc
  | some p =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · obtain ⟨hlen, _⟩ := hinv.pivot_spec p hp
      simp [zmodDropHead, zmodScale, hlen]
    · exact hinv.width_acc r hr

/-- `zmodStep` preserves satisfiability exactly. -/
theorem zmodSatisfiable_step_iff {q : ℕ} [NeZero q] {n : ℕ} {rows : List (ZModRow q)}
    (h : ZModWidth (n + 1) rows) :
    ZModSatisfiable n (zmodStep rows) ↔ ZModSatisfiable (n + 1) rows := by
  obtain ⟨hinv, hfold⟩ := zmodFoldl_spec n rows h
  set st := rows.foldl zmodFoldStep (none, [])
  dsimp only [zmodStep]
  cases hp : st.1 with
  | none =>
    constructor
    · rintro ⟨xs, hxs, hholds⟩
      refine ⟨⟨0, NeZero.pos q⟩ :: xs, by simp [hxs], ?_⟩
      rw [← hfold ⟨0, NeZero.pos q⟩ xs]
      exact ⟨fun _ hp' => (by rw [hp] at hp'; cases hp'), hholds⟩
    · rintro ⟨a, ha, hholds⟩
      cases a with
      | nil => simp at ha
      | cons x xs =>
        refine ⟨xs, by simpa using ha, ?_⟩
        exact ((hfold x xs).mpr hholds).2
  | some p =>
    obtain ⟨hp_len, _⟩ := hinv.pivot_spec p hp
    set h0 : Fin q := ⟨0, NeZero.pos q⟩
    set d : Fin q := ⟨(q / Nat.gcd (p.coeffs.headD h0).val q) % q, Nat.mod_lt _ (NeZero.pos q)⟩
    have hdrop_scale : zmodDropHead (zmodScale d p) = zmodScale d (zmodDropHead p) := by
      ext
      · cases p.coeffs <;> simp [zmodDropHead, zmodScale]
      · simp [zmodDropHead, zmodScale]
    have hdp : zmodDot (zmodDropHead (zmodScale d p)).coeffs = fun xs =>
        (d.val : ZMod q) * zmodDot (zmodDropHead p).coeffs xs := by
      ext xs
      rw [hdrop_scale, zmodDot_scale]
    have hdp_rhs : ((zmodDropHead (zmodScale d p)).rhs.val : ZMod q) =
        (d.val : ZMod q) * (p.rhs.val : ZMod q) := by
      rw [hdrop_scale, zmodScale_rhs]; rfl
    have hd_cast : (d.val : ZMod q) = ((q / Nat.gcd (p.coeffs.headD h0).val q : ℕ) : ZMod q) := by
      dsimp only [d]; rw [zmod_cast_mod]
    constructor
    · rintro ⟨xs, hxs, hholds⟩
      change ZModHolds (zmodDropHead (zmodScale d p) :: st.2) xs at hholds
      have hfirst : zmodDot (zmodDropHead (zmodScale d p)).coeffs xs =
          ((zmodDropHead (zmodScale d p)).rhs.val : ZMod q) :=
        hholds _ List.mem_cons_self
      have hrest : ZModHolds st.2 xs := fun r hr =>
        hholds r (List.mem_cons_of_mem _ hr)
      rw [hdp, hdp_rhs, hd_cast] at hfirst
      have heq_mul : ((q / Nat.gcd (p.coeffs.headD h0).val q : ℕ) : ZMod q) *
          ((p.rhs.val : ZMod q) - zmodDot (zmodDropHead p).coeffs xs) = 0 := by
        linear_combination -hfirst
      have ha_val : ((p.coeffs.headD h0).val : ZMod q).val = (p.coeffs.headD h0).val :=
        ZMod.val_natCast_of_lt (p.coeffs.headD h0).isLt
      have heq' : ((q / Nat.gcd ((p.coeffs.headD h0).val : ZMod q).val q : ℕ) : ZMod q) *
          ((p.rhs.val : ZMod q) - zmodDot (zmodDropHead p).coeffs xs) = 0 := by
        rw [ha_val]; exact heq_mul
      obtain ⟨x, hx⟩ := (exists_zmod_mul_eq_iff ((p.coeffs.headD h0).val : ZMod q)
        ((p.rhs.val : ZMod q) - zmodDot (zmodDropHead p).coeffs xs)).mpr heq'
      refine ⟨x :: xs, by simp [hxs], ?_⟩
      rw [← hfold x xs]
      refine ⟨fun p' hp' => ?_, hrest⟩
      rw [hp] at hp'; cases hp'
      rw [zmodDot_cons]
      linear_combination hx
    · rintro ⟨a, ha, hholds⟩
      cases a with
      | nil => simp at ha
      | cons x xs =>
        obtain ⟨hp_holds, hrest⟩ := (hfold x xs).mpr hholds
        have hpx : zmodDot p.coeffs (x :: xs) = (p.rhs.val : ZMod q) := hp_holds p hp
        rw [zmodDot_cons] at hpx
        have ha_val : ((p.coeffs.headD h0).val : ZMod q).val = (p.coeffs.headD h0).val :=
          ZMod.val_natCast_of_lt (p.coeffs.headD h0).isLt
        have hex : ∃ x0 : Fin q, ((p.coeffs.headD h0).val : ZMod q) * (x0.val : ZMod q) =
            (p.rhs.val : ZMod q) - zmodDot (zmodDropHead p).coeffs xs :=
          ⟨x, by linear_combination hpx⟩
        have hdiv := (exists_zmod_mul_eq_iff ((p.coeffs.headD h0).val : ZMod q)
          ((p.rhs.val : ZMod q) - zmodDot (zmodDropHead p).coeffs xs)).mp hex
        rw [ha_val] at hdiv
        refine ⟨xs, by simpa using ha, ?_⟩
        change ZModHolds (zmodDropHead (zmodScale d p) :: st.2) xs
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · rw [hdp, hdp_rhs, hd_cast]
          linear_combination -hdiv
        · exact hrest r hr

/-- Elimination decides satisfiability when width matches. -/
theorem zmodElimination_correct {q : ℕ} [NeZero q] {n : ℕ} {rows : List (ZModRow q)}
    (h : ZModWidth n rows) :
    (zmodStep^[n] rows).all (fun r => decide (r.rhs = ⟨0, NeZero.pos q⟩)) = true ↔
      ZModSatisfiable n rows := by
  induction n generalizing rows with
  | zero =>
    simp only [Function.iterate_zero_apply, List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro hr
      refine ⟨[], rfl, fun r hmem => ?_⟩
      have hlen : r.coeffs = [] := List.eq_nil_of_length_eq_zero (h r hmem)
      simp [hlen, zmodDot, hr r hmem]
    · rintro ⟨a, ha, hholds⟩ r hmem
      have hlen : r.coeffs = [] := List.eq_nil_of_length_eq_zero (h r hmem)
      have h0 : (r.rhs.val : ZMod q) = 0 := by
        simpa [hlen, zmodDot] using (hholds r hmem).symm
      have hdvd : q ∣ r.rhs.val := (ZMod.natCast_eq_zero_iff r.rhs.val q).1 h0
      exact Fin.ext (Nat.eq_zero_of_dvd_of_lt hdvd r.rhs.isLt)
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (width_zmodStep h), zmodSatisfiable_step_iff h]

/-- `zmodDecide` decides width and satisfiability. -/
theorem zmodDecide_eq_true_iff {q : ℕ} [NeZero q] (inp : ZModInput q) :
    zmodDecide inp = true ↔ ZModWidth inp.width inp.rows ∧ ZModSatisfiable inp.width inp.rows := by
  simp only [zmodDecide, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact and_congr_right fun h => by
    simpa only [List.all_eq_true, decide_eq_true_eq] using zmodElimination_correct h

/-! ### Size Bounds and Polynomial-Time Certificate for `zmodDecide` -/

private theorem length_encZModRow_eq {q : ℕ} (r : ZModRow q) :
    (encZModRow q r).length = 2 * (encList (encFinFixed q) r.coeffs).length + 1 + q := by
  rw [encZModRow_apply, length_encPair, length_encFinFixed]

private theorem length_encFinFixed_list {q : ℕ} (cs : List (Fin q)) :
    (encList (encFinFixed q) cs).length = cs.length * (2 * q + 1) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [encList_cons, List.length_append, length_frame, length_encFinFixed, ih,
      List.length_cons]
    ring

private theorem length_encZModRow_of_length {q : ℕ} {r₁ r₂ : ZModRow q}
    (h : r₁.coeffs.length ≤ r₂.coeffs.length) :
    (encZModRow q r₁).length ≤ (encZModRow q r₂).length := by
  rw [length_encZModRow_eq, length_encZModRow_eq, length_encFinFixed_list,
    length_encFinFixed_list]
  have := Nat.mul_le_mul_right (2 * q + 1) h
  omega

private theorem length_encList_zmodRow {q : ℕ} (l : List (ZModRow q)) :
    (encList (encZModRow q) l).length =
      (l.map fun r => 2 * (encZModRow q r).length + 1).sum := by
  induction l with
  | nil => simp
  | cons r rs ih =>
    simp only [encList_cons, List.length_append, length_frame, ih, List.map_cons, List.sum_cons]

private def rowCost (q : ℕ) (r : ZModRow q) : ℕ :=
  2 * (encZModRow q r).length + 1

private def stCost {q : ℕ} (st : Option (ZModRow q) × List (ZModRow q)) : ℕ :=
  (st.2.map (rowCost q)).sum + match st.1 with | none => 0 | some p => rowCost q p

private theorem rowCost_dropHead {q : ℕ} (r : ZModRow q) :
    rowCost q (zmodDropHead r) ≤ rowCost q r := by
  have h := length_encZModRow_of_length (q := q) (r₁ := zmodDropHead r) (r₂ := r)
    (by simp [zmodDropHead])
  dsimp only [rowCost]; omega

private theorem rowCost_scale {q : ℕ} [NeZero q] (c : Fin q) (r : ZModRow q) :
    rowCost q (zmodScale c r) = rowCost q r := by
  have h : (zmodScale c r).coeffs.length = r.coeffs.length := by simp [zmodScale]
  dsimp only [rowCost]
  rw [length_encZModRow_eq, length_encZModRow_eq, length_encFinFixed_list,
    length_encFinFixed_list, h]

private theorem rowCost_comb_le_left {q : ℕ} [NeZero q] (c d : Fin q) (r₁ r₂ : ZModRow q) :
    rowCost q (zmodComb c d r₁ r₂) ≤ rowCost q r₁ := by
  have h := length_encZModRow_of_length (q := q) (r₁ := zmodComb c d r₁ r₂) (r₂ := r₁)
    (by simp [zmodComb])
  dsimp only [rowCost]; omega

private theorem rowCost_comb_le_right {q : ℕ} [NeZero q] (c d : Fin q) (r₁ r₂ : ZModRow q) :
    rowCost q (zmodComb c d r₁ r₂) ≤ rowCost q r₂ := by
  have h := length_encZModRow_of_length (q := q) (r₁ := zmodComb c d r₁ r₂) (r₂ := r₂)
    (by simp [zmodComb])
  dsimp only [rowCost]; omega

private theorem stCost_zmodFoldStep {q : ℕ} [NeZero q]
    (st : Option (ZModRow q) × List (ZModRow q)) (r : ZModRow q) :
    stCost (zmodFoldStep st r) ≤ stCost st + rowCost q r := by
  dsimp only [zmodFoldStep, stCost]
  split_ifs
  · simp only [List.map_cons, List.sum_cons]
    have := rowCost_dropHead r
    omega
  · cases hp : st.1 with
    | none => simp only; omega
    | some p =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := rowCost_comb_le_left (bezoutQuad (p.coeffs.headD ⟨0, NeZero.pos q⟩)
        (r.coeffs.headD ⟨0, NeZero.pos q⟩)).1
        (bezoutQuad (p.coeffs.headD ⟨0, NeZero.pos q⟩)
          (r.coeffs.headD ⟨0, NeZero.pos q⟩)).2.1 p r
      have h2 := (rowCost_dropHead _).trans (rowCost_comb_le_right
        (bezoutQuad (p.coeffs.headD ⟨0, NeZero.pos q⟩)
          (r.coeffs.headD ⟨0, NeZero.pos q⟩)).2.2.1
        (negFin (bezoutQuad (p.coeffs.headD ⟨0, NeZero.pos q⟩)
          (r.coeffs.headD ⟨0, NeZero.pos q⟩)).2.2.2) p r)
      omega

/-- `zmodStep` does not increase encoded list length. -/
theorem length_encList_zmodStep_le {q : ℕ} [NeZero q] (rows : List (ZModRow q)) :
    (encList (encZModRow q) (zmodStep rows)).length ≤ (encList (encZModRow q) rows).length := by
  have hfold : ∀ (l : List (ZModRow q)) (st : Option (ZModRow q) × List (ZModRow q)),
      stCost (l.foldl zmodFoldStep st) ≤ stCost st + (l.map (rowCost q)).sum := by
    intro l
    induction l with
    | nil => intro st; simp
    | cons r rs ih =>
      intro st
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      exact (ih (zmodFoldStep st r)).trans (by have := stCost_zmodFoldStep st r; omega)
  have h0 : stCost (none, ([] : List (ZModRow q))) = 0 := rfl
  have hsum := hfold rows (none, [])
  rw [h0, zero_add] at hsum
  rw [length_encList_zmodRow, length_encList_zmodRow]
  change ((zmodStep rows).map (rowCost q)).sum ≤ (rows.map (rowCost q)).sum
  dsimp only [zmodStep]
  cases hp : (rows.foldl zmodFoldStep (none, [])).1 with
  | none =>
    simp only [stCost, hp, add_zero] at hsum
    exact hsum
  | some p =>
    simp only [List.map_cons, List.sum_cons]
    simp only [stCost, hp] at hsum
    set d : Fin q := ⟨(q / Nat.gcd (p.coeffs.headD ⟨0, NeZero.pos q⟩).val q) % q,
      Nat.mod_lt _ (NeZero.pos q)⟩
    have hdrop := (rowCost_dropHead (zmodScale d p)).trans (le_of_eq (rowCost_scale d p))
    omega

private theorem poly_congr {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ a, f a = g a) :
    ComputableInPolyTime g encIn encOut := by
  rwa [show g = f from funext fun a => (h a).symm]

private theorem isPolyTime_bezoutQuad {q : ℕ} [NeZero q] :
    ComputableInPolyTime (fun p : Fin q × Fin q => bezoutQuad p.1 p.2)
      (encPair (encFinFixed q) (encFinFixed q))
      (encPair (encFinFixed q) (encPair (encFinFixed q)
        (encPair (encFinFixed q) (encFinFixed q)))) :=
  .of_finite _

private theorem isPolyTime_zmodComb {q : ℕ} [NeZero q] :
    ComputableInPolyTime
      (fun x : (Fin q × Fin q) × ZModRow q × ZModRow q => zmodComb x.1.1 x.1.2 x.2.1 x.2.2)
      (encPair (encPair (encFinFixed q) (encFinFixed q)) (encPair (encZModRow q) (encZModRow q)))
      (encZModRow q) := by
  have hop : ComputableInPolyTime
      (fun x : (Fin q × Fin q) × (Fin q × Fin q) =>
        (⟨(x.1.1.val * x.2.1.val + x.1.2.val * x.2.2.val) % q,
          Nat.mod_lt _ (NeZero.pos q)⟩ : Fin q))
      (encPair (encPair (encFinFixed q) (encFinFixed q))
        (encPair (encFinFixed q) (encFinFixed q)))
      (encFinFixed q) := .of_finite _
  have hc1 : ComputableInPolyTime
      (fun x : (Fin q × Fin q) × ZModRow q × ZModRow q => x.2.1.coeffs)
      (encPair (encPair (encFinFixed q) (encFinFixed q)) (encPair (encZModRow q) (encZModRow q)))
      (encList (encFinFixed q)) :=
    isPolyTime_zmodRow_coeffs.comp ((ComputableInPolyTime.fst _ _).comp (.snd _ _))
  have hc2 : ComputableInPolyTime
      (fun x : (Fin q × Fin q) × ZModRow q × ZModRow q => x.2.2.coeffs)
      (encPair (encPair (encFinFixed q) (encFinFixed q)) (encPair (encZModRow q) (encZModRow q)))
      (encList (encFinFixed q)) :=
    isPolyTime_zmodRow_coeffs.comp ((ComputableInPolyTime.snd _ _).comp (.snd _ _))
  have hzip : ComputableInPolyTime
      (fun x : (Fin q × Fin q) × ZModRow q × ZModRow q => x.2.1.coeffs.zip x.2.2.coeffs)
      (encPair (encPair (encFinFixed q) (encFinFixed q)) (encPair (encZModRow q) (encZModRow q)))
      (encList (encPair (encFinFixed q) (encFinFixed q))) :=
    (ComputableInPolyTime.zip (encFinFixed q) (encFinFixed q)).comp (hc1.prod hc2)
  have hmap : ComputableInPolyTime
      (fun x : (Fin q × Fin q) × ZModRow q × ZModRow q =>
        (x.2.1.coeffs.zip x.2.2.coeffs).map (fun p : Fin q × Fin q =>
          (⟨(x.1.1.val * p.1.val + x.1.2.val * p.2.val) % q,
            Nat.mod_lt _ (NeZero.pos q)⟩ : Fin q)))
      (encPair (encPair (encFinFixed q) (encFinFixed q)) (encPair (encZModRow q) (encZModRow q)))
      (encList (encFinFixed q)) :=
    ComputableInPolyTime.mapWith hop (.fst _ _) hzip
  have hr1 : ComputableInPolyTime
      (fun x : (Fin q × Fin q) × ZModRow q × ZModRow q => x.2.1.rhs)
      (encPair (encPair (encFinFixed q) (encFinFixed q)) (encPair (encZModRow q) (encZModRow q)))
      (encFinFixed q) :=
    isPolyTime_zmodRow_rhs.comp ((ComputableInPolyTime.fst _ _).comp (.snd _ _))
  have hr2 : ComputableInPolyTime
      (fun x : (Fin q × Fin q) × ZModRow q × ZModRow q => x.2.2.rhs)
      (encPair (encPair (encFinFixed q) (encFinFixed q)) (encPair (encZModRow q) (encZModRow q)))
      (encFinFixed q) :=
    isPolyTime_zmodRow_rhs.comp ((ComputableInPolyTime.snd _ _).comp (.snd _ _))
  have hrhs : ComputableInPolyTime
      (fun x : (Fin q × Fin q) × ZModRow q × ZModRow q =>
        (⟨(x.1.1.val * x.2.1.rhs.val + x.1.2.val * x.2.2.rhs.val) % q,
          Nat.mod_lt _ (NeZero.pos q)⟩ : Fin q))
      (encPair (encPair (encFinFixed q) (encFinFixed q)) (encPair (encZModRow q) (encZModRow q)))
      (encFinFixed q) :=
    hop.comp ((ComputableInPolyTime.fst _ _).prod (hr1.prod hr2))
  exact isPolyTime_encZModRow_mk hmap hrhs

private theorem isPolyTime_zmodScale {q : ℕ} [NeZero q] :
    ComputableInPolyTime (fun x : Fin q × ZModRow q => zmodScale x.1 x.2)
      (encPair (encFinFixed q) (encZModRow q)) (encZModRow q) := by
  have hop : ComputableInPolyTime
      (fun x : Fin q × Fin q =>
        (⟨(x.1.val * x.2.val) % q, Nat.mod_lt _ (NeZero.pos q)⟩ : Fin q))
      (encPair (encFinFixed q) (encFinFixed q)) (encFinFixed q) := .of_finite _
  have hc : ComputableInPolyTime
      (fun x : Fin q × ZModRow q => x.2.coeffs)
      (encPair (encFinFixed q) (encZModRow q)) (encList (encFinFixed q)) :=
    isPolyTime_zmodRow_coeffs.comp (.snd _ _)
  have hr : ComputableInPolyTime
      (fun x : Fin q × ZModRow q => x.2.rhs)
      (encPair (encFinFixed q) (encZModRow q)) (encFinFixed q) :=
    isPolyTime_zmodRow_rhs.comp (.snd _ _)
  have hmap : ComputableInPolyTime
      (fun x : Fin q × ZModRow q =>
        x.2.coeffs.map (fun y : Fin q =>
          (⟨(x.1.val * y.val) % q, Nat.mod_lt _ (NeZero.pos q)⟩ : Fin q)))
      (encPair (encFinFixed q) (encZModRow q)) (encList (encFinFixed q)) :=
    ComputableInPolyTime.mapWith hop (.fst _ _) hc
  have hrhs : ComputableInPolyTime
      (fun x : Fin q × ZModRow q =>
        (⟨(x.1.val * x.2.rhs.val) % q, Nat.mod_lt _ (NeZero.pos q)⟩ : Fin q))
      (encPair (encFinFixed q) (encZModRow q)) (encFinFixed q) :=
    hop.comp ((ComputableInPolyTime.fst _ _).prod hr)
  exact isPolyTime_encZModRow_mk hmap hrhs

private theorem isPolyTime_zmodDropHead {q : ℕ} :
    ComputableInPolyTime (fun r : ZModRow q => zmodDropHead r) (encZModRow q) (encZModRow q) :=
  isPolyTime_encZModRow_mk
    ((ComputableInPolyTime.listTail (encFinFixed q)).comp isPolyTime_zmodRow_coeffs)
    isPolyTime_zmodRow_rhs

private theorem isPolyTime_zmodRow_headD {q : ℕ} [NeZero q] :
    ComputableInPolyTime (fun r : ZModRow q => r.coeffs.headD ⟨0, NeZero.pos q⟩)
      (encZModRow q) (encFinFixed q) :=
  (ComputableInPolyTime.headD (encL := encList (encFinFixed q)) ⟨0, NeZero.pos q⟩).comp
    isPolyTime_zmodRow_coeffs

private def zmodFoldSomeBody {q : ℕ} [NeZero q]
    (p : (Option (ZModRow q) × List (ZModRow q)) × ZModRow q) (qrow : ZModRow q) :
    Option (ZModRow q) × List (ZModRow q) :=
  let h0 : Fin q := ⟨0, NeZero.pos q⟩
  let quad := bezoutQuad (qrow.coeffs.headD h0) (p.2.coeffs.headD h0)
  (some (zmodComb quad.1 quad.2.1 qrow p.2),
    zmodDropHead (zmodComb quad.2.2.1 (negFin quad.2.2.2) qrow p.2) :: p.1.2)

private theorem isPolyTime_zmodFoldSome_quad {q : ℕ} [NeZero q] :
    ComputableInPolyTime
      (fun x : ((Option (ZModRow q) × List (ZModRow q)) × ZModRow q) × ZModRow q =>
        bezoutQuad (x.2.coeffs.headD ⟨0, NeZero.pos q⟩)
          (x.1.2.coeffs.headD ⟨0, NeZero.pos q⟩))
      (encPair (encPair (encPair (encOption (encZModRow q)) (encList (encZModRow q)))
        (encZModRow q)) (encZModRow q))
      (encPair (encFinFixed q) (encPair (encFinFixed q)
        (encPair (encFinFixed q) (encFinFixed q)))) := by
  let encS := encPair (encOption (encZModRow q)) (encList (encZModRow q))
  let encP := encPair encS (encZModRow q)
  let encX := encPair encP (encZModRow q)
  have hqrow : ComputableInPolyTime (fun x => x.2) encX (encZModRow q) :=
    ComputableInPolyTime.snd encP (encZModRow q)
  have hr : ComputableInPolyTime (fun x => x.1.2) encX (encZModRow q) :=
    (ComputableInPolyTime.snd encS (encZModRow q)).comp
      (ComputableInPolyTime.fst encP (encZModRow q))
  have hhead := isPolyTime_zmodRow_headD (q := q)
  exact poly_congr (isPolyTime_bezoutQuad.comp ((hhead.comp hqrow).prod (hhead.comp hr)))
    fun _ => rfl

private theorem isPolyTime_zmodFoldSomeBody {q : ℕ} [NeZero q] :
    ComputableInPolyTime
      (fun x : ((Option (ZModRow q) × List (ZModRow q)) × ZModRow q) × ZModRow q =>
        zmodFoldSomeBody x.1 x.2)
      (encPair (encPair (encPair (encOption (encZModRow q)) (encList (encZModRow q)))
        (encZModRow q)) (encZModRow q))
      (encPair (encOption (encZModRow q)) (encList (encZModRow q))) := by
  let encO := encOption (encZModRow q)
  let encL := encList (encZModRow q)
  let encS := encPair encO encL
  let encP := encPair encS (encZModRow q)
  let encX := encPair encP (encZModRow q)
  let encF := encFinFixed q
  let encFF := encPair encF encF
  let encQ3 := encPair encF encFF
  have hqrow : ComputableInPolyTime (fun x => x.2) encX (encZModRow q) :=
    ComputableInPolyTime.snd encP (encZModRow q)
  have hr : ComputableInPolyTime (fun x => x.1.2) encX (encZModRow q) :=
    (ComputableInPolyTime.snd encS (encZModRow q)).comp
      (ComputableInPolyTime.fst encP (encZModRow q))
  have hacc : ComputableInPolyTime (fun x => x.1.1.2) encX encL :=
    (ComputableInPolyTime.snd encO encL).comp
      ((ComputableInPolyTime.fst encS (encZModRow q)).comp
        (ComputableInPolyTime.fst encP (encZModRow q)))
  have hqd := isPolyTime_zmodFoldSome_quad (q := q)
  have hq1 := (ComputableInPolyTime.fst encF encQ3).comp hqd
  have hqd2 := (ComputableInPolyTime.snd encF encQ3).comp hqd
  have hq21 := (ComputableInPolyTime.fst encF encFF).comp hqd2
  have hqd3 := (ComputableInPolyTime.snd encF encFF).comp hqd2
  have hq221 := (ComputableInPolyTime.fst encF encF).comp hqd3
  have hq222 := (ComputableInPolyTime.snd encF encF).comp hqd3
  have hneg : ComputableInPolyTime (fun x : Fin q => negFin x) encF encF := .of_finite _
  have hp' := isPolyTime_zmodComb.comp ((hq1.prod hq21).prod (hqrow.prod hr))
  have hr' := isPolyTime_zmodComb.comp ((hq221.prod (hneg.comp hq222)).prod (hqrow.prod hr))
  have hres := ((ComputableInPolyTime.optionSome (encZModRow q)).comp hp').prod
    ((ComputableInPolyTime.cons (encZModRow q)).comp
      ((isPolyTime_zmodDropHead.comp hr').prod hacc))
  exact poly_congr hres fun x => by simp [zmodFoldSomeBody]

private theorem isPolyTime_zmodFoldStep {q : ℕ} [NeZero q] :
    ComputableInPolyTime
      (fun p : (Option (ZModRow q) × List (ZModRow q)) × ZModRow q => zmodFoldStep p.1 p.2)
      (encPair (encPair (encOption (encZModRow q)) (encList (encZModRow q))) (encZModRow q))
      (encPair (encOption (encZModRow q)) (encList (encZModRow q))) := by
  let h0 : Fin q := ⟨0, NeZero.pos q⟩
  let encO := encOption (encZModRow q)
  let encL := encList (encZModRow q)
  let encS := encPair encO encL
  let encP := encPair encS (encZModRow q)
  have heq : ComputableInPolyTime
      (fun x : Fin q × Fin q => decide (x.1 = x.2))
      (encPair (encFinFixed q) (encFinFixed q)) encBool := .of_finite _
  have hp11 : ComputableInPolyTime (fun p => p.1.1) encP encO :=
    (ComputableInPolyTime.fst encO encL).comp (ComputableInPolyTime.fst encS (encZModRow q))
  have hp12 : ComputableInPolyTime (fun p => p.1.2) encP encL :=
    (ComputableInPolyTime.snd encO encL).comp (ComputableInPolyTime.fst encS (encZModRow q))
  have hp2 : ComputableInPolyTime (fun p => p.2) encP (encZModRow q) :=
    ComputableInPolyTime.snd encS (encZModRow q)
  have hcond : ComputableInPolyTime
      (fun p => decide (p.2.coeffs.headD h0 = h0)) encP encBool :=
    poly_congr (heq.comp ((isPolyTime_zmodRow_headD.comp hp2).prod (.const h0))) fun _ => rfl
  have hthen : ComputableInPolyTime
      (fun p => (p.1.1, zmodDropHead p.2 :: p.1.2)) encP encS :=
    poly_congr (hp11.prod ((ComputableInPolyTime.cons (encZModRow q)).comp
      ((isPolyTime_zmodDropHead.comp hp2).prod hp12))) fun _ => rfl
  have hnone : ComputableInPolyTime
      (fun p => (some p.2, p.1.2)) encP encS :=
    poly_congr (((ComputableInPolyTime.optionSome (encZModRow q)).comp hp2).prod hp12)
      fun _ => rfl
  have helse := ComputableInPolyTime.optionElimWithInput hp11 hnone isPolyTime_zmodFoldSomeBody
  refine poly_congr (ComputableInPolyTime.ite' hcond hthen helse) fun p => ?_
  cases hp : p.1.1 <;> simp [h0, zmodFoldStep, zmodFoldSomeBody, hp]

private theorem list_take_map_sum_le {α : Type} (f : α → ℕ) (l : List α) (i : ℕ) :
    ((l.take i).map f).sum ≤ (l.map f).sum := by
  induction l generalizing i with
  | nil => simp
  | cons a as ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      have := ih i
      omega

private def zmodStepSomeBody {q : ℕ} [NeZero q]
    (x : Option (ZModRow q) × List (ZModRow q)) (p : ZModRow q) : List (ZModRow q) :=
  let h0 : Fin q := ⟨0, NeZero.pos q⟩
  zmodDropHead (zmodScale ⟨(q / Nat.gcd (p.coeffs.headD h0).val q) % q,
    Nat.mod_lt _ (NeZero.pos q)⟩ p) :: x.2

private theorem isPolyTime_zmodStepSomeBody {q : ℕ} [NeZero q] :
    ComputableInPolyTime
      (fun x : (Option (ZModRow q) × List (ZModRow q)) × ZModRow q =>
        zmodStepSomeBody x.1 x.2)
      (encPair (encPair (encOption (encZModRow q)) (encList (encZModRow q))) (encZModRow q))
      (encList (encZModRow q)) := by
  let encS := encPair (encOption (encZModRow q)) (encList (encZModRow q))
  let encX := encPair encS (encZModRow q)
  have hd : ComputableInPolyTime
      (fun a : Fin q => (⟨(q / Nat.gcd a.val q) % q, Nat.mod_lt _ (NeZero.pos q)⟩ : Fin q))
      (encFinFixed q) (encFinFixed q) := .of_finite _
  have h12 : ComputableInPolyTime (fun x => x.1.2) encX (encList (encZModRow q)) :=
    (ComputableInPolyTime.snd (encOption (encZModRow q)) (encList (encZModRow q))).comp
      (ComputableInPolyTime.fst encS (encZModRow q))
  have h2 : ComputableInPolyTime (fun x => x.2) encX (encZModRow q) :=
    ComputableInPolyTime.snd encS (encZModRow q)
  have hcoeff := hd.comp (isPolyTime_zmodRow_headD.comp h2)
  have hsc := isPolyTime_zmodScale.comp (hcoeff.prod h2)
  have hres := (ComputableInPolyTime.cons (encZModRow q)).comp
    ((isPolyTime_zmodDropHead.comp hsc).prod h12)
  exact poly_congr hres fun x => by dsimp only [zmodStepSomeBody]; rfl

/-- `zmodStep` is polynomial-time. -/
theorem isPolyTime_zmodStep {q : ℕ} [NeZero q] :
    ComputableInPolyTime (zmodStep (q := q))
      (encList (encZModRow q)) (encList (encZModRow q)) := by
  let encS := encPair (encOption (encZModRow q)) (encList (encZModRow q))
  have hfold : ComputableInPolyTime
      (fun rows : List (ZModRow q) => rows.foldl zmodFoldStep (none, []))
      (encList (encZModRow q)) encS := by
    refine ComputableInPolyTime.foldl' (encL := encList (encZModRow q))
      (B := fun rows => (encList (encZModRow q) rows).length + 2)
      .id' (.const (none, [])) isPolyTime_zmodFoldStep
      (PolyBounded.add ComputableInPolyTime.id'.polyBounded_length (.const 2)) ?_
    intro rows i _
    have hpref : ∀ (l : List (ZModRow q)) (st : Option (ZModRow q) × List (ZModRow q)),
        stCost (l.foldl zmodFoldStep st) ≤ stCost st + (l.map (rowCost q)).sum := by
      intro l
      induction l with
      | nil => intro st; simp
      | cons r rs ih =>
        intro st
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        exact (ih (zmodFoldStep st r)).trans (by have := stCost_zmodFoldStep st r; omega)
    have h0' : stCost (none, ([] : List (ZModRow q))) = 0 := rfl
    have htake := hpref (rows.take i) (none, [])
    rw [h0', zero_add] at htake
    have hsum_take := list_take_map_sum_le (rowCost q) rows i
    set st := (rows.take i).foldl zmodFoldStep (none, [])
    have hst_len : (encPair (encOption (encZModRow q)) (encList (encZModRow q)) st).length =
        2 * (encOption (encZModRow q) st.1).length + 1 +
          (encList (encZModRow q) st.2).length := length_encPair st
    rw [hst_len, length_encList_zmodRow]
    have hst2_eq : (st.2.map fun r => 2 * (encZModRow q r).length + 1).sum =
        (st.2.map (rowCost q)).sum := rfl
    rw [hst2_eq]
    have hopt : 2 * (encOption (encZModRow q) st.1).length ≤
        (match st.1 with | none => 0 | some p => rowCost q p) + 1 := by
      cases hp : st.1 with
      | none => simp [encOption_none]
      | some p => simp [encOption_some, rowCost]; omega
    have hrows_len : (encList (encZModRow q) rows).length =
        (rows.map (rowCost q)).sum := length_encList_zmodRow rows
    change _ ≤ _ + 2
    rw [hrows_len]
    have : stCost st ≤ (rows.map (rowCost q)).sum := htake.trans hsum_take
    dsimp only [stCost] at this
    omega
  have helim := ComputableInPolyTime.optionElimWithInput
    (ComputableInPolyTime.fst (encOption (encZModRow q)) (encList (encZModRow q)))
    (ComputableInPolyTime.snd (encOption (encZModRow q)) (encList (encZModRow q)))
    isPolyTime_zmodStepSomeBody
  refine poly_congr (helim.comp hfold) fun rows => ?_
  dsimp only [Function.comp_def]
  rw [zmodStep]
  cases (rows.foldl zmodFoldStep (none, [])).1 with
  | none => simp
  | some p => simp [zmodStepSomeBody]

/-- `zmodDecide` is polynomial-time. -/
@[fun_prop]
theorem isPolyTime_zmodDecide {q : ℕ} [NeZero q] :
    ComputableInPolyTime (zmodDecide (q := q)) (encZModInput q) encBool := by
  have hloop : ComputableInPolyTime
      (fun inp : ZModInput q => zmodStep^[inp.width] inp.rows)
      (encZModInput q) (encList (encZModRow q)) :=
    .iterate_of_bounded_growth isPolyTime_zmodInput_width isPolyTime_zmodInput_rows
      isPolyTime_zmodStep (growth := 0) fun rows => by
        simpa using length_encList_zmodStep_le rows
  have hlen : ComputableInPolyTime (fun r : ZModRow q => r.coeffs.length)
      (encZModRow q) encUnary :=
    (ComputableInPolyTime.length (enc := encFinFixed q)).comp isPolyTime_zmodRow_coeffs
  have hw : ComputableInPolyTime
      (fun inp : ZModInput q => inp.rows.all (fun r => decide (r.coeffs.length = inp.width)))
      (encZModInput q) encBool := by
    have hbeq : ComputableInPolyTime
        (fun p : ZModInput q × ZModRow q => p.2.coeffs.length == p.1.width)
        (encPair (encZModInput q) (encZModRow q)) encBool :=
      ComputableInPolyTime.unary_beq (hlen.comp (ComputableInPolyTime.snd _ _))
        (isPolyTime_zmodInput_width.comp (ComputableInPolyTime.fst _ _))
    have htest : ComputableInPolyTime
        (fun p : ZModInput q × ZModRow q => decide (p.2.coeffs.length = p.1.width))
        (encPair (encZModInput q) (encZModRow q)) encBool :=
      poly_congr hbeq fun p => by simp [BEq.beq]
    exact ComputableInPolyTime.allWithInput isPolyTime_zmodInput_rows htest
  have heqFin : ComputableInPolyTime (fun p : Fin q × Fin q => decide (p.1 = p.2))
      (encPair (encFinFixed q) (encFinFixed q)) encBool := .of_finite _
  have hrhs0 : ComputableInPolyTime
      (fun rows : List (ZModRow q) => rows.all (fun r => decide (r.rhs = ⟨0, NeZero.pos q⟩)))
      (encList (encZModRow q)) encBool := by
    have htest : ComputableInPolyTime
        (fun p : List (ZModRow q) × ZModRow q => decide (p.2.rhs = ⟨0, NeZero.pos q⟩))
        (encPair (encList (encZModRow q)) (encZModRow q)) encBool :=
      heqFin.comp ((isPolyTime_zmodRow_rhs.comp (ComputableInPolyTime.snd _ _)).prod
        (.const ⟨0, NeZero.pos q⟩))
    exact ComputableInPolyTime.allWithInput .id' htest
  unfold zmodDecide
  exact hw.bool_and' (hrhs0.comp hloop)

/-! ### Witness Extraction via Decision-to-Search -/

/-- Substitute `x₀ = v` into every row of `rows` and drop the first column. -/
@[expose] def zmodSubst0 {q : ℕ} [NeZero q] (v : Fin q) (rows : List (ZModRow q)) :
    List (ZModRow q) :=
  let h0 : Fin q := ⟨0, NeZero.pos q⟩
  rows.map fun r =>
    ⟨r.coeffs.tail, ⟨(r.rhs.val + q - (r.coeffs.headD h0).val * v.val % q) % q,
      Nat.mod_lt _ (NeZero.pos q)⟩⟩

private theorem zmodHolds_subst0_iff {q : ℕ} [NeZero q] (v : Fin q) (rows : List (ZModRow q))
    (xs : List (Fin q)) :
    ZModHolds (zmodSubst0 v rows) xs ↔ ZModHolds rows (v :: xs) := by
  set h0 : Fin q := ⟨0, NeZero.pos q⟩
  simp only [ZModHolds, zmodSubst0, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine ⟨fun h r hr => ?_, fun h r hr => ?_⟩
  · have hr' := h r hr
    rw [zmodDot_cons]
    have hmod : (((r.rhs.val + q - (r.coeffs.headD h0).val * v.val % q) % q : ℕ) : ZMod q) =
        (r.rhs.val : ZMod q) - ((r.coeffs.headD h0).val : ZMod q) * (v.val : ZMod q) := by
      rw [zmod_cast_mod]
      have hlt : (r.coeffs.headD h0).val * v.val % q < q := Nat.mod_lt _ (NeZero.pos q)
      have hle : (r.coeffs.headD h0).val * v.val % q ≤ r.rhs.val + q := by omega
      rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero, zmod_cast_mod]
      push_cast; rfl
    rw [hmod] at hr'
    change zmodDot (zmodDropHead r).coeffs xs = _ at hr'
    linear_combination hr'
  · have hr' := h r hr
    rw [zmodDot_cons] at hr'
    have hmod : (((r.rhs.val + q - (r.coeffs.headD h0).val * v.val % q) % q : ℕ) : ZMod q) =
        (r.rhs.val : ZMod q) - ((r.coeffs.headD h0).val : ZMod q) * (v.val : ZMod q) := by
      rw [zmod_cast_mod]
      have hlt : (r.coeffs.headD h0).val * v.val % q < q := Nat.mod_lt _ (NeZero.pos q)
      have hle : (r.coeffs.headD h0).val * v.val % q ≤ r.rhs.val + q := by omega
      rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero, zmod_cast_mod]
      push_cast; rfl
    change zmodDot (zmodDropHead r).coeffs xs = _
    rw [hmod]
    linear_combination hr'

private theorem width_zmodSubst0 {q : ℕ} [NeZero q] (v : Fin q) {n : ℕ}
    {rows : List (ZModRow q)} (h : ZModWidth (n + 1) rows) :
    ZModWidth n (zmodSubst0 v rows) := by
  intro r hr
  obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
  simp [h r' hr']

private theorem length_encList_zmodSubst0_le {q : ℕ} [NeZero q] (v : Fin q)
    (rows : List (ZModRow q)) :
    (encList (encZModRow q) (zmodSubst0 v rows)).length ≤
      (encList (encZModRow q) rows).length := by
  rw [length_encList_zmodRow, length_encList_zmodRow]
  have hmap : ((zmodSubst0 v rows).map (rowCost q)).sum ≤ (rows.map (rowCost q)).sum := by
    induction rows with
    | nil => simp [zmodSubst0]
    | cons r rs ih =>
      simp only [zmodSubst0, List.map_cons, List.sum_cons] at ih ⊢
      have hc := length_encZModRow_of_length (q := q)
        (r₁ := ⟨r.coeffs.tail, ⟨(r.rhs.val + q -
          (r.coeffs.headD ⟨0, NeZero.pos q⟩).val * v.val % q) % q,
          Nat.mod_lt _ (NeZero.pos q)⟩⟩)
        (r₂ := r) (by simp)
      dsimp only [rowCost] at *
      omega
  change ((zmodSubst0 v rows).map (rowCost q)).sum ≤ (rows.map (rowCost q)).sum
  exact hmap

/-- One step of decision-to-search self-reduction: find `v : Fin q` keeping the residual system
satisfiable, prepend `v` to the reversed accumulator, and substitute `v` into column 0. -/
@[expose] def zmodSolveStep {q : ℕ} [NeZero q] (st : List (Fin q) × ZModInput q) :
    List (Fin q) × ZModInput q :=
  let h0 : Fin q := ⟨0, NeZero.pos q⟩
  let v := ((List.finRange q).find? fun c =>
    zmodDecide ⟨st.2.width - 1, zmodSubst0 c st.2.rows⟩).getD h0
  (v :: st.1, ⟨st.2.width - 1, zmodSubst0 v st.2.rows⟩)

/-- Solve a dense `ZModInput q` system, returning a satisfying assignment of length `inp.width`
whenever the system is well-formed and satisfiable. -/
@[expose] def zmodSolve {q : ℕ} [NeZero q] (inp : ZModInput q) : List (Fin q) :=
  (zmodSolveStep^[inp.width] ([], inp)).1.reverse

/-- Correctness of `zmodSolve`. -/
theorem zmodSolve_spec {q : ℕ} [NeZero q] (inp : ZModInput q)
    (hw : ZModWidth inp.width inp.rows) (hsat : ZModSatisfiable inp.width inp.rows) :
    (zmodSolve inp).length = inp.width ∧ ZModHolds inp.rows (zmodSolve inp) := by
  have hgen : ∀ (k : ℕ) (cur : ZModInput q) (acc : List (Fin q)),
      cur.width = k → ZModWidth k cur.rows → ZModSatisfiable k cur.rows →
      let res := zmodSolveStep^[k] (acc, cur)
      res.1.length = acc.length + k ∧
        ∃ sol : List (Fin q), res.1 = sol.reverse ++ acc ∧ sol.length = k ∧
          ZModHolds cur.rows sol := by
    intro k
    induction k with
    | zero =>
      intro cur acc _ hw0 ⟨a, _, ha⟩
      simp only [Function.iterate_zero_apply, add_zero]
      refine ⟨trivial, [], by simp, rfl, fun r hr => ?_⟩
      have hc : r.coeffs = [] := List.eq_nil_of_length_eq_zero (hw0 r hr)
      have har := ha r hr
      simpa [hc, zmodDot] using har
    | succ k ih =>
      intro cur acc hwk hwk_rows ⟨a, ha_len, ha_holds⟩
      cases a with
      | nil => simp at ha_len
      | cons x xs =>
        have hxs_len : xs.length = k := by simpa using ha_len
        have hxs_holds : ZModHolds (zmodSubst0 x cur.rows) xs :=
          (zmodHolds_subst0_iff x cur.rows xs).mpr ha_holds
        have hw_next : ZModWidth k (zmodSubst0 x cur.rows) :=
          width_zmodSubst0 x hwk_rows
        have hdec_x : zmodDecide ⟨cur.width - 1, zmodSubst0 x cur.rows⟩ = true := by
          rw [zmodDecide_eq_true_iff, hwk]
          exact ⟨hw_next, ⟨xs, hxs_len, hxs_holds⟩⟩
        set h0 : Fin q := ⟨0, NeZero.pos q⟩
        set p : Fin q → Bool := fun c => zmodDecide ⟨cur.width - 1, zmodSubst0 c cur.rows⟩
        have hfind_ne : (List.finRange q).find? p ≠ none := by
          intro hnone
          have hfalse := List.find?_eq_none.mp hnone x (List.mem_finRange x)
          simp [p, hdec_x] at hfalse
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hfind_ne
        have hv_dec : p v = true := List.find?_some hv
        rw [show p v = zmodDecide ⟨cur.width - 1, zmodSubst0 v cur.rows⟩ from rfl,
          zmodDecide_eq_true_iff, hwk] at hv_dec
        obtain ⟨hv_w, hv_sat⟩ := hv_dec
        have hstep : zmodSolveStep (acc, cur) =
            (v :: acc, ⟨cur.width - 1, zmodSubst0 v cur.rows⟩) := by
          simp [zmodSolveStep, p, hv]
        rw [Function.iterate_succ_apply, hstep]
        have hwidth_eq : (⟨cur.width - 1, zmodSubst0 v cur.rows⟩ : ZModInput q).width = k := by
          change cur.width - 1 = k; omega
        obtain ⟨hlen, sol, hsol_eq, hsol_len, hsol_holds⟩ :=
          ih ⟨cur.width - 1, zmodSubst0 v cur.rows⟩ (v :: acc)
            hwidth_eq (by simpa [hwk] using hv_w) (by simpa [hwk] using hv_sat)
        refine ⟨by simp [hlen]; omega, v :: sol, ?_, by simp [hsol_len], ?_⟩
        · simp [hsol_eq, List.append_assoc]
        · exact (zmodHolds_subst0_iff v cur.rows sol).mp hsol_holds
  obtain ⟨_, sol, hsol_eq, hsol_len, hsol_holds⟩ := hgen inp.width inp [] rfl hw hsat
  have hrev : zmodSolve inp = sol := by
    dsimp only [zmodSolve]
    rw [hsol_eq, List.append_nil, List.reverse_reverse]
  rw [hrev]
  exact ⟨hsol_len, hsol_holds⟩

private theorem isPolyTime_zmodSubst0 {q : ℕ} [NeZero q] :
    ComputableInPolyTime (fun p : Fin q × List (ZModRow q) => zmodSubst0 p.1 p.2)
      (encPair (encFinFixed q) (encList (encZModRow q))) (encList (encZModRow q)) := by
  set h0 : Fin q := ⟨0, NeZero.pos q⟩
  have hsub : ComputableInPolyTime
      (fun p : Fin q × Fin q × Fin q =>
        (⟨(p.2.2.val + q - p.2.1.val * p.1.val % q) % q,
          Nat.mod_lt _ (NeZero.pos q)⟩ : Fin q))
      (encPair (encFinFixed q) (encPair (encFinFixed q) (encFinFixed q)))
      (encFinFixed q) := .of_finite _
  have hrow : ComputableInPolyTime
      (fun p : Fin q × ZModRow q =>
        ZModRow.mk p.2.coeffs.tail
          ⟨(p.2.rhs.val + q - (p.2.coeffs.headD h0).val * p.1.val % q) % q,
            Nat.mod_lt _ (NeZero.pos q)⟩)
      (encPair (encFinFixed q) (encZModRow q)) (encZModRow q) := by
    have hhead := isPolyTime_zmodRow_headD (q := q)
    have htail : ComputableInPolyTime
        (fun p : Fin q × ZModRow q => p.2.coeffs.tail)
        (encPair (encFinFixed q) (encZModRow q)) (encList (encFinFixed q)) :=
      (ComputableInPolyTime.listTail (encFinFixed q)).comp
        (isPolyTime_zmodRow_coeffs.comp (ComputableInPolyTime.snd _ _))
    exact isPolyTime_encZModRow_mk htail
      (hsub.comp ((ComputableInPolyTime.fst _ _).prod
        ((hhead.comp (ComputableInPolyTime.snd _ _)).prod
          (isPolyTime_zmodRow_rhs.comp (ComputableInPolyTime.snd _ _)))))
  exact poly_congr (ComputableInPolyTime.mapWith hrow (.fst _ _) (.snd _ _))
    fun _ => rfl

private theorem isPolyTime_zmodSolveStep {q : ℕ} [NeZero q] :
    ComputableInPolyTime (zmodSolveStep (q := q))
      (encPair (encList (encFinFixed q)) (encZModInput q))
      (encPair (encList (encFinFixed q)) (encZModInput q)) := by
  let h0 : Fin q := ⟨0, NeZero.pos q⟩
  let encSt := encPair (encList (encFinFixed q)) (encZModInput q)
  have hst1 : ComputableInPolyTime (fun st => st.1) encSt (encList (encFinFixed q)) :=
    ComputableInPolyTime.fst _ _
  have hst2 : ComputableInPolyTime (fun st => st.2) encSt (encZModInput q) :=
    ComputableInPolyTime.snd _ _
  have hpred : ComputableInPolyTime
      (fun p : (List (Fin q) × ZModInput q) × Fin q =>
        zmodDecide ⟨p.1.2.width - 1, zmodSubst0 p.2 p.1.2.rows⟩)
      (encPair encSt (encFinFixed q)) encBool := by
    have hp12 : ComputableInPolyTime (fun p => p.1.2)
        (encPair encSt (encFinFixed q)) (encZModInput q) :=
      hst2.comp (ComputableInPolyTime.fst encSt (encFinFixed q))
    have hp2 : ComputableInPolyTime (fun p => p.2)
        (encPair encSt (encFinFixed q)) (encFinFixed q) :=
      ComputableInPolyTime.snd encSt (encFinFixed q)
    have hw := ComputableInPolyTime.unary_sub.comp
      ((isPolyTime_zmodInput_width.comp hp12).prod (.const 1))
    have hrs := isPolyTime_zmodSubst0.comp (hp2.prod (isPolyTime_zmodInput_rows.comp hp12))
    exact isPolyTime_zmodDecide.comp (isPolyTime_zmodInput_mk hw hrs)
  have hfind : ComputableInPolyTime
      (fun st : List (Fin q) × ZModInput q =>
        ((List.finRange q).find? fun c =>
          zmodDecide ⟨st.2.width - 1, zmodSubst0 c st.2.rows⟩).getD h0)
      encSt (encFinFixed q) := by
    have hopt := ComputableInPolyTime.findWithInput
      (test := fun (st : List (Fin q) × ZModInput q) (c : Fin q) =>
        zmodDecide ⟨st.2.width - 1, zmodSubst0 c st.2.rows⟩)
      (.const (List.finRange q)) hpred
    exact ComputableInPolyTime.optionGetDWithInput hopt (.const h0)
  have hw' := ComputableInPolyTime.unary_sub.comp
    ((isPolyTime_zmodInput_width.comp hst2).prod (.const 1))
  have hrs' := isPolyTime_zmodSubst0.comp (hfind.prod (isPolyTime_zmodInput_rows.comp hst2))
  exact poly_congr (ComputableInPolyTime.pair
    ((ComputableInPolyTime.cons (encFinFixed q)).comp (hfind.prod hst1))
    (isPolyTime_zmodInput_mk hw' hrs')) fun _ => by simp [zmodSolveStep, h0]

/-- `zmodSolve` is polynomial-time. -/
@[fun_prop]
theorem isPolyTime_zmodSolve {q : ℕ} [NeZero q] :
    ComputableInPolyTime (zmodSolve (q := q)) (encZModInput q) (encList (encFinFixed q)) := by
  have hloop : ComputableInPolyTime
      (fun inp : ZModInput q => zmodSolveStep^[inp.width] ([], inp))
      (encZModInput q) (encPair (encList (encFinFixed q)) (encZModInput q)) := by
    refine ComputableInPolyTime.iterate_of_bounded_growth isPolyTime_zmodInput_width
      ((ComputableInPolyTime.const ([] : List (Fin q))).prod .id')
      isPolyTime_zmodSolveStep (growth := 2 * (2 * q + 1)) ?_
    intro st
    simp only [length_encPair, zmodSolveStep]
    set v := ((List.finRange q).find? fun c =>
      zmodDecide ⟨st.2.width - 1, zmodSubst0 c st.2.rows⟩).getD ⟨0, NeZero.pos q⟩
    have hv_len : (encList (encFinFixed q) (v :: st.1)).length =
        (encList (encFinFixed q) st.1).length + (2 * q + 1) := by
      simp only [encList_cons, List.length_append, length_frame, length_encFinFixed]
      ring
    have hinp_len : (encZModInput q ⟨st.2.width - 1, zmodSubst0 v st.2.rows⟩).length ≤
        (encZModInput q st.2).length := by
      rw [encZModInput_apply, encZModInput_apply, length_encPair, length_encPair]
      simp only [encUnary_apply, List.length_replicate]
      have h1 := length_encList_zmodSubst0_le v st.2.rows
      omega
    rw [hv_len]
    omega
  unfold zmodSolve
  exact (ComputableInPolyTime.listReverse (encFinFixed q)).comp
    ((ComputableInPolyTime.fst _ _).comp hloop)

end ZModSolver

end CslibFrontier.Computability.PolyTime.ZMod
