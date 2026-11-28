/-
Copyright (c) 2026 Lean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.BoundedArithmetic.FeasiblePV.Cobham
public import CslibFrontier.Logics.BoundedArithmetic.FeasiblePV.TuringSimulation
public import CslibFrontier.Logics.BoundedArithmetic.FeasiblePV.PV
public import CslibFrontier.Logics.BoundedArithmetic.FeasiblePV.Hierarchy
import Mathlib.Tactic.Linarith

/-!
# Cobham Recursion, Feasible Function Algebra PV, and Bounded-Arithmetic Witnessing

This module serves as the entry point for the bounded-arithmetic feasible-function library,
re-exporting:

* `CslibFrontier.Logics.BoundedArithmetic.FeasiblePV.Cobham`: Cobham's limited recursion on
  notation and polynomial-time soundness.
* `CslibFrontier.Logics.BoundedArithmetic.FeasiblePV.TuringSimulation`: deterministic multi-tape
  Turing machine simulation in Cobham's algebra (`cobham_iff_computableInPolyTime`).
* `CslibFrontier.Logics.BoundedArithmetic.FeasiblePV.PV`: syntactic function algebra `PVFunc`,
  monotone upper bounds, first-order terms `PVTerm`, and the equational calculus `PVProves`.
* `CslibFrontier.Logics.BoundedArithmetic.FeasiblePV.Hierarchy`: bounded-arithmetic formulas,
  the bounded quantifier hierarchy (`Σ^b_k`, `Π^b_k`), and polynomial-time decidability of `Σ^b_0`.

Building on those layers, this module formalizes Buss's witnessing relation, proves uniform
monotone witness normalization for all `Σ^b_1` formulas, defines the bounded-arithmetic sequent
calculus `S12Proves` (`S^1_2(PV)` with `PV` equational reasoning, `BASIC` axioms, `Σ^b_1`-Cut,
and `Σ^b_1`-PIND), proves soundness and the Buss witnessing theorem extracting polynomial-time
witness functions from `S^1_2(PV)` derivations, and gives a concrete `Σ^b_1`-PIND derivation
extracting a polynomial-time highest-power-of-two witness function.

## Main definitions

* `Cslib.Logic.BoundedArithmetic.Witness` and `Cslib.Logic.BoundedArithmetic.Refute`: dual
  witnessing and refutation relations on bounded-arithmetic formulas.
* `Cslib.Logic.BoundedArithmetic.WitnessAll` and `Cslib.Logic.BoundedArithmetic.WitnessAny`:
  conjunctive and disjunctive sequent witnessing relations.
* `Cslib.Logic.BoundedArithmetic.S12Proves`: sequent calculus for `S^1_2(PV)` including
  `PVProves` equations, basic arithmetic axioms, bounded quantifier rules, cut, and `Σ^b_1`-PIND.

## Main results

* `Cslib.Logic.BoundedArithmetic.exists_witness_norm_bound`: every `Σ^b_1` formula admits a
  `PVFunc` witness decider, a `PVFunc` witness normalizer, and a monotone `PVFunc` upper bound.
* `Cslib.Logic.BoundedArithmetic.S12Proves.sound`: every `S^1_2(PV)` derivation is sound in `ℕ`.
* `Cslib.Logic.BoundedArithmetic.S12Proves.buss_witnessing`: every `S^1_2(PV)` derivation admits
  a `PVFunc` witness transformer.
* `Cslib.Logic.BoundedArithmetic.S12Proves.exists_pv_witness` and `.exists_polyTime_witness`:
  from `S12Proves [] [.bExists b φ]`, extract a `PVFunc` (and deterministic polynomial-time
  Turing machine) computing a witness `w(x) ≤ b(x)` satisfying `φ(w(x), x)`.
* `Cslib.Logic.BoundedArithmetic.s12_exists_halving_bound` and
  `Cslib.Logic.BoundedArithmetic.polyTime_halving_bound_witness`: concrete non-vacuous
  `Σ^b_1`-PIND derivation and extracted polynomial-time witness function.
-/

@[expose] public section

namespace Cslib.Logic.BoundedArithmetic

open Turing.MultiTapeTM

/-! ### Buss's witnessing and refutation relations -/

mutual
  /-- Buss's witnessing relation `Witness φ w env`: `w` witnesses the truth of `φ` at `env`. -/
  def Witness : {n : ℕ} → Formula n → ℕ → (Fin n → ℕ) → Prop
    | _, .eq s t, _, env => s.eval env = t.eval env
    | _, .le s t, _, env => s.eval env ≤ t.eval env
    | _, .bot, _, _ => False
    | _, .and φ ψ, w, env =>
        Witness φ (unpairLeft w) env ∧ Witness ψ (unpairRight w) env
    | _, .or φ ψ, w, env =>
        (w % 2 = 0 ∧ Witness φ (w / 2) env) ∨ (w % 2 = 1 ∧ Witness ψ (w / 2) env)
    | _, .imp φ ψ, w, env =>
        (w % 2 = 0 ∧ Refute φ (w / 2) env) ∨ (w % 2 = 1 ∧ Witness ψ (w / 2) env)
    | _, .bExists b φ, w, env =>
        unpairLeft w ≤ b.eval env ∧ Witness φ (unpairRight w) (Fin.cons (unpairLeft w) env)
    | _, .bForall b φ, _, env =>
        ∀ y ≤ b.eval env, φ.Holds (Fin.cons y env)
    | _, .sbExists b φ, w, env =>
        unpairLeft w ≤ (b.eval env).size ∧ Witness φ (unpairRight w) (Fin.cons (unpairLeft w) env)
    | _, .sbForall b φ, w, env =>
        ∀ y ≤ (b.eval env).size, Witness φ (seqGet w y) (Fin.cons y env)

  /-- Dual refutation witnessing relation `Refute φ w env`: `w` witnesses the falsity of `φ`
  at `env`. -/
  def Refute : {n : ℕ} → Formula n → ℕ → (Fin n → ℕ) → Prop
    | _, .eq s t, _, env => s.eval env ≠ t.eval env
    | _, .le s t, _, env => ¬ (s.eval env ≤ t.eval env)
    | _, .bot, _, _ => True
    | _, .and φ ψ, w, env =>
        (w % 2 = 0 ∧ Refute φ (w / 2) env) ∨ (w % 2 = 1 ∧ Refute ψ (w / 2) env)
    | _, .or φ ψ, w, env =>
        Refute φ (unpairLeft w) env ∧ Refute ψ (unpairRight w) env
    | _, .imp φ ψ, w, env =>
        Witness φ (unpairLeft w) env ∧ Refute ψ (unpairRight w) env
    | _, .bExists b φ, _, env =>
        ¬ (∃ y ≤ b.eval env, φ.Holds (Fin.cons y env))
    | _, .bForall b φ, w, env =>
        unpairLeft w ≤ b.eval env ∧ Refute φ (unpairRight w) (Fin.cons (unpairLeft w) env)
    | _, .sbExists b φ, w, env =>
        ∀ y ≤ (b.eval env).size, Refute φ (seqGet w y) (Fin.cons y env)
    | _, .sbForall b φ, w, env =>
        unpairLeft w ≤ (b.eval env).size ∧ Refute φ (unpairRight w) (Fin.cons (unpairLeft w) env)
end

private theorem witness_refute_sound :
    ∀ {n : ℕ} (φ : Formula n) (w : ℕ) (env : Fin n → ℕ),
      (Witness φ w env → φ.Holds env) ∧ (Refute φ w env → ¬ φ.Holds env) := by
  intro n φ
  induction φ with
  | eq s t => intro _ _; exact ⟨id, id⟩
  | le s t => intro _ _; exact ⟨id, id⟩
  | bot => intro _ _; exact ⟨id, fun _ h => h⟩
  | and φ ψ ih1 ih2 =>
    intro w env
    refine ⟨fun h => ⟨(ih1 _ env).1 h.1, (ih2 _ env).1 h.2⟩, fun h hhold => ?_⟩
    rcases h with ⟨_, h1⟩ | ⟨_, h2⟩
    · exact (ih1 _ env).2 h1 hhold.1
    · exact (ih2 _ env).2 h2 hhold.2
  | or φ ψ ih1 ih2 =>
    intro w env
    refine ⟨fun h => ?_, fun h hhold => ?_⟩
    · rcases h with ⟨_, h1⟩ | ⟨_, h2⟩
      · exact Or.inl ((ih1 _ env).1 h1)
      · exact Or.inr ((ih2 _ env).1 h2)
    · rcases hhold with h1 | h2
      · exact (ih1 _ env).2 h.1 h1
      · exact (ih2 _ env).2 h.2 h2
  | imp φ ψ ih1 ih2 =>
    intro w env
    refine ⟨fun h hφ => ?_, fun h himp => ?_⟩
    · rcases h with ⟨_, h1⟩ | ⟨_, h2⟩
      · exact absurd hφ ((ih1 _ env).2 h1)
      · exact (ih2 _ env).1 h2
    · exact (ih2 _ env).2 h.2 (himp ((ih1 _ env).1 h.1))
  | bExists b φ ih =>
    intro w env
    refine ⟨fun h => ⟨unpairLeft w, h.1, (ih _ _).1 h.2⟩, id⟩
  | bForall b φ ih =>
    intro w env
    refine ⟨id, fun h hall => (ih _ _).2 h.2 (hall (unpairLeft w) h.1)⟩
  | sbExists b φ ih =>
    intro w env
    refine ⟨fun h => ⟨unpairLeft w, h.1, (ih _ _).1 h.2⟩, fun h hex => ?_⟩
    rcases hex with ⟨y, hy, hφ⟩
    exact (ih _ _).2 (h y hy) hφ
  | sbForall b φ ih =>
    intro w env
    refine ⟨fun h y hy => (ih _ _).1 (h y hy), fun h hall => ?_⟩
    exact (ih _ _).2 h.2 (hall (unpairLeft w) h.1)

/-- Any witness for `φ` at `env` guarantees that `φ` holds at `env`. -/
theorem Witness.holds {n : ℕ} {φ : Formula n} {w : ℕ} {env : Fin n → ℕ}
    (h : Witness φ w env) : φ.Holds env :=
  (witness_refute_sound φ w env).1 h

/-- Any refutation witness for `φ` at `env` guarantees that `φ` fails at `env`. -/
theorem Refute.not_holds {n : ℕ} {φ : Formula n} {w : ℕ} {env : Fin n → ℕ}
    (h : Refute φ w env) : ¬ φ.Holds env :=
  (witness_refute_sound φ w env).2 h

private theorem witness_refute_rename :
    ∀ {n m : ℕ} (ρ : Fin n → Fin m) (φ : Formula n) (w : ℕ) (env : Fin m → ℕ),
      (Witness (φ.rename ρ) w env ↔ Witness φ w (fun i => env (ρ i))) ∧
      (Refute (φ.rename ρ) w env ↔ Refute φ w (fun i => env (ρ i))) := by
  intro n m ρ φ
  induction φ generalizing m with
  | eq s t => intro _ _; simp [Formula.rename, Witness, Refute]
  | le s t => intro _ _; simp [Formula.rename, Witness, Refute]
  | bot => intro _ _; simp [Formula.rename, Witness, Refute]
  | and φ ψ ih1 ih2 =>
    intro w env
    exact ⟨and_congr (ih1 ρ _ env).1 (ih2 ρ _ env).1,
      or_congr (and_congr Iff.rfl (ih1 ρ _ env).2) (and_congr Iff.rfl (ih2 ρ _ env).2)⟩
  | or φ ψ ih1 ih2 =>
    intro w env
    exact ⟨or_congr (and_congr Iff.rfl (ih1 ρ _ env).1) (and_congr Iff.rfl (ih2 ρ _ env).1),
      and_congr (ih1 ρ _ env).2 (ih2 ρ _ env).2⟩
  | imp φ ψ ih1 ih2 =>
    intro w env
    exact ⟨or_congr (and_congr Iff.rfl (ih1 ρ _ env).2) (and_congr Iff.rfl (ih2 ρ _ env).1),
      and_congr (ih1 ρ _ env).1 (ih2 ρ _ env).2⟩
  | bExists b φ ih =>
    intro w env
    have hcons : ∀ y, (fun i => (Fin.cons y env : Fin (_ + 1) → ℕ) (Formula.liftRename ρ i)) =
        Fin.cons y (fun i => env (ρ i)) := fun y => by
      funext i; cases i using Fin.cases with | zero => rfl | succ _ => rfl
    refine ⟨?_, ?_⟩
    · simp only [Formula.rename, Witness, PVTerm.eval_rename]
      exact and_congr Iff.rfl (by rw [(ih (Formula.liftRename ρ) _ _).1, hcons])
    · simp only [Formula.rename, Refute, PVTerm.eval_rename]
      refine not_congr (exists_congr fun y => and_congr Iff.rfl ?_)
      rw [Formula.holds_rename, hcons]
  | bForall b φ ih =>
    intro w env
    have hcons : ∀ y, (fun i => (Fin.cons y env : Fin (_ + 1) → ℕ) (Formula.liftRename ρ i)) =
        Fin.cons y (fun i => env (ρ i)) := fun y => by
      funext i; cases i using Fin.cases with | zero => rfl | succ _ => rfl
    refine ⟨?_, ?_⟩
    · simp only [Formula.rename, Witness, PVTerm.eval_rename]
      refine forall_congr' fun y => imp_congr Iff.rfl ?_
      rw [Formula.holds_rename, hcons]
    · simp only [Formula.rename, Refute, PVTerm.eval_rename]
      exact and_congr Iff.rfl (by rw [(ih (Formula.liftRename ρ) _ _).2, hcons])
  | sbExists b φ ih =>
    intro w env
    have hcons : ∀ y, (fun i => (Fin.cons y env : Fin (_ + 1) → ℕ) (Formula.liftRename ρ i)) =
        Fin.cons y (fun i => env (ρ i)) := fun y => by
      funext i; cases i using Fin.cases with | zero => rfl | succ _ => rfl
    refine ⟨?_, ?_⟩
    · simp only [Formula.rename, Witness, PVTerm.eval_rename]
      exact and_congr Iff.rfl (by rw [(ih (Formula.liftRename ρ) _ _).1, hcons])
    · simp only [Formula.rename, Refute, PVTerm.eval_rename]
      refine forall_congr' fun y => imp_congr Iff.rfl ?_
      rw [(ih (Formula.liftRename ρ) _ _).2, hcons]
  | sbForall b φ ih =>
    intro w env
    have hcons : ∀ y, (fun i => (Fin.cons y env : Fin (_ + 1) → ℕ) (Formula.liftRename ρ i)) =
        Fin.cons y (fun i => env (ρ i)) := fun y => by
      funext i; cases i using Fin.cases with | zero => rfl | succ _ => rfl
    refine ⟨?_, ?_⟩
    · simp only [Formula.rename, Witness, PVTerm.eval_rename]
      refine forall_congr' fun y => imp_congr Iff.rfl ?_
      rw [(ih (Formula.liftRename ρ) _ _).1, hcons]
    · simp only [Formula.rename, Refute, PVTerm.eval_rename]
      exact and_congr Iff.rfl (by rw [(ih (Formula.liftRename ρ) _ _).2, hcons])

private theorem witness_refute_subst :
    ∀ {n m : ℕ} (σ : Fin n → PVTerm m) (φ : Formula n) (w : ℕ) (env : Fin m → ℕ),
      (Witness (φ.subst σ) w env ↔ Witness φ w (fun i => (σ i).eval env)) ∧
      (Refute (φ.subst σ) w env ↔ Refute φ w (fun i => (σ i).eval env)) := by
  intro n m σ φ
  induction φ generalizing m with
  | eq s t => intro _ _; simp [Formula.subst, Witness, Refute]
  | le s t => intro _ _; simp [Formula.subst, Witness, Refute]
  | bot => intro _ _; simp [Formula.subst, Witness, Refute]
  | and φ ψ ih1 ih2 =>
    intro w env
    exact ⟨and_congr (ih1 σ _ env).1 (ih2 σ _ env).1,
      or_congr (and_congr Iff.rfl (ih1 σ _ env).2) (and_congr Iff.rfl (ih2 σ _ env).2)⟩
  | or φ ψ ih1 ih2 =>
    intro w env
    exact ⟨or_congr (and_congr Iff.rfl (ih1 σ _ env).1) (and_congr Iff.rfl (ih2 σ _ env).1),
      and_congr (ih1 σ _ env).2 (ih2 σ _ env).2⟩
  | imp φ ψ ih1 ih2 =>
    intro w env
    exact ⟨or_congr (and_congr Iff.rfl (ih1 σ _ env).2) (and_congr Iff.rfl (ih2 σ _ env).1),
      and_congr (ih1 σ _ env).1 (ih2 σ _ env).2⟩
  | bExists b φ ih =>
    intro w env
    have hcons : ∀ y, (fun i => (PVTerm.liftSubst σ i).eval (Fin.cons y env)) =
        Fin.cons y (fun i => (σ i).eval env) := fun y => by
      funext i; refine Fin.cases rfl (fun j => by simp [PVTerm.liftSubst]) i
    refine ⟨?_, ?_⟩
    · simp only [Formula.subst, Witness, PVTerm.eval_subst]
      exact and_congr Iff.rfl (by rw [(ih (PVTerm.liftSubst σ) _ _).1, hcons])
    · simp only [Formula.subst, Refute, PVTerm.eval_subst]
      refine not_congr (exists_congr fun y => and_congr Iff.rfl ?_)
      rw [Formula.holds_subst, hcons]
  | bForall b φ ih =>
    intro w env
    have hcons : ∀ y, (fun i => (PVTerm.liftSubst σ i).eval (Fin.cons y env)) =
        Fin.cons y (fun i => (σ i).eval env) := fun y => by
      funext i; refine Fin.cases rfl (fun j => by simp [PVTerm.liftSubst]) i
    refine ⟨?_, ?_⟩
    · simp only [Formula.subst, Witness, PVTerm.eval_subst]
      refine forall_congr' fun y => imp_congr Iff.rfl ?_
      rw [Formula.holds_subst, hcons]
    · simp only [Formula.subst, Refute, PVTerm.eval_subst]
      exact and_congr Iff.rfl (by rw [(ih (PVTerm.liftSubst σ) _ _).2, hcons])
  | sbExists b φ ih =>
    intro w env
    have hcons : ∀ y, (fun i => (PVTerm.liftSubst σ i).eval (Fin.cons y env)) =
        Fin.cons y (fun i => (σ i).eval env) := fun y => by
      funext i; refine Fin.cases rfl (fun j => by simp [PVTerm.liftSubst]) i
    refine ⟨?_, ?_⟩
    · simp only [Formula.subst, Witness, PVTerm.eval_subst]
      exact and_congr Iff.rfl (by rw [(ih (PVTerm.liftSubst σ) _ _).1, hcons])
    · simp only [Formula.subst, Refute, PVTerm.eval_subst]
      refine forall_congr' fun y => imp_congr Iff.rfl ?_
      rw [(ih (PVTerm.liftSubst σ) _ _).2, hcons]
  | sbForall b φ ih =>
    intro w env
    have hcons : ∀ y, (fun i => (PVTerm.liftSubst σ i).eval (Fin.cons y env)) =
        Fin.cons y (fun i => (σ i).eval env) := fun y => by
      funext i; refine Fin.cases rfl (fun j => by simp [PVTerm.liftSubst]) i
    refine ⟨?_, ?_⟩
    · simp only [Formula.subst, Witness, PVTerm.eval_subst]
      refine forall_congr' fun y => imp_congr Iff.rfl ?_
      rw [(ih (PVTerm.liftSubst σ) _ _).1, hcons]
    · simp only [Formula.subst, Refute, PVTerm.eval_subst]
      exact and_congr Iff.rfl (by rw [(ih (PVTerm.liftSubst σ) _ _).2, hcons])

theorem witness_weaken {n : ℕ} (φ : Formula n) (w y : ℕ) (env : Fin n → ℕ) :
    Witness φ.weaken w (Fin.cons y env) ↔ Witness φ w env :=
  (witness_refute_rename Fin.succ φ w (Fin.cons y env)).1

theorem witness_subst {n m : ℕ} (σ : Fin n → PVTerm m) (φ : Formula n) (w : ℕ)
    (env : Fin m → ℕ) :
    Witness (φ.subst σ) w env ↔ Witness φ w (fun i => (σ i).eval env) :=
  (witness_refute_subst σ φ w env).1

theorem witness_subst0 {n : ℕ} (φ : Formula (n + 1)) (t : PVTerm n) (w : ℕ) (env : Fin n → ℕ) :
    Witness (φ.subst0 t) w env ↔ Witness φ w (Fin.cons (t.eval env) env) := by
  rw [Formula.subst0, witness_subst]
  have harg : (fun i : Fin (n + 1) =>
      PVTerm.eval env ((Fin.cons t PVTerm.var : Fin (n + 1) → PVTerm n) i)) =
      Fin.cons (t.eval env) env := by
    funext i; refine Fin.cases rfl (fun _ => rfl) i
  rw [harg]

/-! ### PV witness/refutation finders for `Σ^b_0` and normalization for `Σ^b_1` -/

private lemma lt_two_pow_size_s1 {v M : ℕ} (hv : v ≤ M) : v < 2 ^ (2 * M + 1).size := by
  rw [size_two_mul_add_one]
  exact (hv.trans_lt (Nat.lt_size_self M)).trans
    (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))

/-- Every sharply bounded (`Σ^b_0`) formula has a `PVFunc` decider together with `PVFunc`
witness and refutation finders. -/
theorem IsSharplyBounded.exists_pv_witness_refute {n : ℕ} {φ : Formula n}
    (h : IsSharplyBounded φ) :
    ∃ (χ wF rF : PVFunc n),
      (∀ env, φ.Holds env ↔ χ.eval env ≠ 0) ∧
      (∀ env, φ.Holds env → Witness φ (wF.eval env) env) ∧
      (∀ env, ¬ φ.Holds env → Refute φ (rF.eval env) env) := by
  induction h with
  | eq s t =>
    obtain ⟨χ, hχ⟩ := (IsSharplyBounded.eq s t).exists_pv_decider
    exact ⟨χ, .zero, .zero, hχ, fun _ h => h, fun _ h => h⟩
  | le s t =>
    obtain ⟨χ, hχ⟩ := (IsSharplyBounded.le s t).exists_pv_decider
    exact ⟨χ, .zero, .zero, hχ, fun _ h => h, fun _ h => h⟩
  | bot =>
    exact ⟨.zero, .zero, .zero, fun _ => by simp [Formula.Holds], fun _ h => h, fun _ _ => trivial⟩
  | and _ _ ih1 ih2 =>
    rcases ih1 with ⟨χ1, w1, r1, hχ1, hw1, hr1⟩
    rcases ih2 with ⟨χ2, w2, r2, hχ2, hw2, hr2⟩
    have hχc : Cobham (fun env => if χ1.eval env = 0 then 0 else χ2.eval env) :=
      Cobham.cond' χ1.cobham Cobham.zero χ2.cobham
    have hwc : Cobham (fun env => interleave (w1.eval env) (w2.eval env)) :=
      Cobham.interleave' w1.cobham w2.cobham
    have hrc : Cobham (fun env => if χ1.eval env = 0 then 2 * r1.eval env
        else 2 * r2.eval env + 1) :=
      Cobham.cond' χ1.cobham (Cobham.s0' r1.cobham) (Cobham.s1' r2.cobham)
    refine ⟨PVFunc.ofCobham hχc, PVFunc.ofCobham hwc, PVFunc.ofCobham hrc,
      fun env => ?_, fun env hhold => ?_, fun env hnot => ?_⟩
    · simp only [PVFunc.eval_ofCobham, Formula.Holds, hχ1, hχ2]; split_ifs <;> simp_all
    · simp only [PVFunc.eval_ofCobham, Witness, unpairLeft_interleave, unpairRight_interleave]
      exact ⟨hw1 env hhold.1, hw2 env hhold.2⟩
    · simp only [PVFunc.eval_ofCobham, Refute]
      by_cases h1 : χ1.eval env = 0
      · simp only [h1, ↓reduceIte]
        refine Or.inl ⟨by omega, ?_⟩
        rw [Nat.mul_div_right _ (by omega)]
        exact hr1 env (fun hp => (hχ1 env).mp hp h1)
      · simp only [h1, ↓reduceIte]
        refine Or.inr ⟨by omega, ?_⟩
        rw [show (2 * r2.eval env + 1) / 2 = r2.eval env by omega]
        exact hr2 env (fun hq => hnot ⟨(hχ1 env).mpr h1, hq⟩)
  | or _ _ ih1 ih2 =>
    rcases ih1 with ⟨χ1, w1, r1, hχ1, hw1, hr1⟩
    rcases ih2 with ⟨χ2, w2, r2, hχ2, hw2, hr2⟩
    have hχc : Cobham (fun env => if χ1.eval env = 0 then χ2.eval env else 1) :=
      Cobham.cond' χ1.cobham χ2.cobham (Cobham.const 1)
    have hwc : Cobham (fun env => if χ1.eval env = 0 then 2 * w2.eval env + 1
        else 2 * w1.eval env) :=
      Cobham.cond' χ1.cobham (Cobham.s1' w2.cobham) (Cobham.s0' w1.cobham)
    have hrc : Cobham (fun env => interleave (r1.eval env) (r2.eval env)) :=
      Cobham.interleave' r1.cobham r2.cobham
    refine ⟨PVFunc.ofCobham hχc, PVFunc.ofCobham hwc, PVFunc.ofCobham hrc,
      fun env => ?_, fun env hhold => ?_, fun env hnot => ?_⟩
    · simp only [PVFunc.eval_ofCobham, Formula.Holds, hχ1, hχ2]; split_ifs <;> simp_all
    · simp only [PVFunc.eval_ofCobham, Witness]
      by_cases h1 : χ1.eval env = 0
      · simp only [h1, ↓reduceIte]
        refine Or.inr ⟨by omega, ?_⟩
        rw [show (2 * w2.eval env + 1) / 2 = w2.eval env by omega]
        have h2 : _ := hhold.resolve_left (fun hp => (hχ1 env).mp hp h1)
        exact hw2 env h2
      · simp only [h1, ↓reduceIte]
        refine Or.inl ⟨by omega, ?_⟩
        rw [Nat.mul_div_right _ (by omega)]
        exact hw1 env ((hχ1 env).mpr h1)
    · simp only [PVFunc.eval_ofCobham, Refute, unpairLeft_interleave, unpairRight_interleave]
      exact ⟨hr1 env (fun hp => hnot (Or.inl hp)), hr2 env (fun hq => hnot (Or.inr hq))⟩
  | imp _ _ ih1 ih2 =>
    rcases ih1 with ⟨χ1, w1, r1, hχ1, hw1, hr1⟩
    rcases ih2 with ⟨χ2, w2, r2, hχ2, hw2, hr2⟩
    have hχc : Cobham (fun env => if χ1.eval env = 0 then 1 else χ2.eval env) :=
      Cobham.cond' χ1.cobham (Cobham.const 1) χ2.cobham
    have hwc : Cobham (fun env => if χ1.eval env = 0 then 2 * r1.eval env
        else 2 * w2.eval env + 1) :=
      Cobham.cond' χ1.cobham (Cobham.s0' r1.cobham) (Cobham.s1' w2.cobham)
    have hrc : Cobham (fun env => interleave (w1.eval env) (r2.eval env)) :=
      Cobham.interleave' w1.cobham r2.cobham
    refine ⟨PVFunc.ofCobham hχc, PVFunc.ofCobham hwc, PVFunc.ofCobham hrc,
      fun env => ?_, fun env hhold => ?_, fun env hnot => ?_⟩
    · simp only [PVFunc.eval_ofCobham, Formula.Holds, hχ1, hχ2]; split_ifs <;> simp_all
    · simp only [PVFunc.eval_ofCobham, Witness]
      by_cases h1 : χ1.eval env = 0
      · simp only [h1, ↓reduceIte]
        refine Or.inl ⟨by omega, ?_⟩
        rw [Nat.mul_div_right _ (by omega)]
        exact hr1 env (fun hp => (hχ1 env).mp hp h1)
      · simp only [h1, ↓reduceIte]
        refine Or.inr ⟨by omega, ?_⟩
        rw [show (2 * w2.eval env + 1) / 2 = w2.eval env by omega]
        exact hw2 env (hhold ((hχ1 env).mpr h1))
    · simp only [PVFunc.eval_ofCobham, Refute, unpairLeft_interleave, unpairRight_interleave]
      have hp : _ := Classical.byContradiction fun hnp => hnot (fun hp => absurd hp hnp)
      exact ⟨hw1 env hp, hr2 env (fun hq => hnot (fun _ => hq))⟩
  | @sbExists n b φ _ ih =>
    rcases ih with ⟨χ, wF, rF, hχ, hwF, hrF⟩
    have hb : Cobham (fun env : Fin n → ℕ => b.eval env) :=
      b.toFunc.cobham.of_eq fun env => PVTerm.eval_toFunc b env
    have hsrch : Cobham (sbSearch χ.eval (fun env => b.eval env)) :=
      Cobham.sbSearch_mem χ.cobham hb
    let yFn : (Fin n → ℕ) → ℕ := fun env => sbSearch χ.eval (fun env => b.eval env) env - 1
    have hyFn : Cobham yFn := Cobham.pred' hsrch
    have hwApp : Cobham (fun env : Fin n → ℕ => wF.eval (Fin.cons (yFn env) env)) := by
      let args : Fin (n + 1) → (Fin n → ℕ) → ℕ := Fin.cases yFn (fun j env => env j)
      have hargs : ∀ j, Cobham (args j) := fun j =>
        Fin.cases hyFn (fun j' => Cobham.proj j') j
      refine (Cobham.comp wF.cobham hargs).of_eq fun env => ?_
      congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
    have hwc : Cobham (fun env : Fin n → ℕ =>
        interleave (yFn env) (wF.eval (Fin.cons (yFn env) env))) :=
      Cobham.interleave' hyFn hwApp
    let rMask : (Fin n → ℕ) → ℕ := fun env =>
      2 * rF.monoBound.eval (Fin.cons (b.eval env) env) + 1
    have hrMask : Cobham rMask := by
      let args : Fin (n + 1) → (Fin n → ℕ) → ℕ :=
        Fin.cases (fun env => b.eval env) (fun j env => env j)
      have hargs : ∀ j, Cobham (args j) := fun j =>
        Fin.cases hb (fun j' => Cobham.proj j') j
      have hm : Cobham (fun env => rF.monoBound.eval (Fin.cons (b.eval env) env)) := by
        refine (Cobham.comp rF.monoBound.cobham hargs).of_eq fun env => ?_
        congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
      exact Cobham.s1' hm
    have hrc : Cobham (fun env : Fin n → ℕ =>
        seqEncode (rMask env) (fun y => rF.eval (Fin.cons y env)) (b.eval env).size) :=
      Cobham.seqEncode_mem rF.cobham hrMask hb
    refine ⟨PVFunc.ofCobham hsrch, PVFunc.ofCobham hwc, PVFunc.ofCobham hrc,
      fun env => ?_, fun env hhold => ?_, fun env hnot => ?_⟩
    · rw [PVFunc.eval_ofCobham, sbSearch_ne_zero_iff]
      exact exists_congr fun y => and_congr Iff.rfl (hχ (Fin.cons y env))
    · rw [PVFunc.eval_ofCobham]
      simp only [Witness, unpairLeft_interleave, unpairRight_interleave]
      rcases hhold with ⟨y, hy, hφ⟩
      have hne : sbSearch χ.eval (fun env => b.eval env) env ≠ 0 :=
        (sbSearch_ne_zero_iff _ _ env).mpr ⟨y, hy, (hχ _).mp hφ⟩
      obtain ⟨hyl, hyχ⟩ := sbSearch_spec hne
      exact ⟨hyl, hwF (Fin.cons (yFn env) env) ((hχ _).mpr hyχ)⟩
    · rw [PVFunc.eval_ofCobham]
      intro y hy
      have hle : rF.eval (Fin.cons y env) ≤ rF.monoBound.eval (Fin.cons (b.eval env) env) :=
        (PVFunc.eval_le_monoBound rF _).trans
          (PVFunc.monoBound_mono rF fun i =>
            Fin.cases (hy.trans (Nat.size_le_self _)) (fun _ => le_rfl) i)
      rw [seqGet_seqEncode (by omega) hy (lt_two_pow_size_s1 hle)]
      exact hrF (Fin.cons y env) fun hφ => hnot ⟨y, hy, hφ⟩
  | @sbForall n b φ _ ih =>
    rcases ih with ⟨χ, wF, rF, hχ, hwF, hrF⟩
    have hb : Cobham (fun env : Fin n → ℕ => b.eval env) :=
      b.toFunc.cobham.of_eq fun env => PVTerm.eval_toFunc b env
    let negχ : (Fin (n + 1) → ℕ) → ℕ := fun w => if χ.eval w = 0 then 1 else 0
    have hnegχ : Cobham negχ := Cobham.cond' χ.cobham (Cobham.const 1) Cobham.zero
    have hsrch : Cobham (sbSearch negχ (fun env => b.eval env)) :=
      Cobham.sbSearch_mem hnegχ hb
    have hχc : Cobham (fun env =>
        if sbSearch negχ (fun env => b.eval env) env = 0 then 1 else 0) :=
      Cobham.cond' hsrch (Cobham.const 1) Cobham.zero
    let wMask : (Fin n → ℕ) → ℕ := fun env =>
      2 * wF.monoBound.eval (Fin.cons (b.eval env) env) + 1
    have hwMask : Cobham wMask := by
      let args : Fin (n + 1) → (Fin n → ℕ) → ℕ :=
        Fin.cases (fun env => b.eval env) (fun j env => env j)
      have hargs : ∀ j, Cobham (args j) := fun j =>
        Fin.cases hb (fun j' => Cobham.proj j') j
      have hm : Cobham (fun env => wF.monoBound.eval (Fin.cons (b.eval env) env)) := by
        refine (Cobham.comp wF.monoBound.cobham hargs).of_eq fun env => ?_
        congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
      exact Cobham.s1' hm
    have hwc : Cobham (fun env : Fin n → ℕ =>
        seqEncode (wMask env) (fun y => wF.eval (Fin.cons y env)) (b.eval env).size) :=
      Cobham.seqEncode_mem wF.cobham hwMask hb
    let yFn : (Fin n → ℕ) → ℕ := fun env => sbSearch negχ (fun env => b.eval env) env - 1
    have hyFn : Cobham yFn := Cobham.pred' hsrch
    have hrApp : Cobham (fun env : Fin n → ℕ => rF.eval (Fin.cons (yFn env) env)) := by
      let args : Fin (n + 1) → (Fin n → ℕ) → ℕ := Fin.cases yFn (fun j env => env j)
      have hargs : ∀ j, Cobham (args j) := fun j =>
        Fin.cases hyFn (fun j' => Cobham.proj j') j
      refine (Cobham.comp rF.cobham hargs).of_eq fun env => ?_
      congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
    have hrc : Cobham (fun env : Fin n → ℕ =>
        interleave (yFn env) (rF.eval (Fin.cons (yFn env) env))) :=
      Cobham.interleave' hyFn hrApp
    refine ⟨PVFunc.ofCobham hχc, PVFunc.ofCobham hwc, PVFunc.ofCobham hrc,
      fun env => ?_, fun env hhold => ?_, fun env hnot => ?_⟩
    · rw [PVFunc.eval_ofCobham]
      simp only [Formula.Holds]
      by_cases h0 : sbSearch negχ (fun env => b.eval env) env = 0
      · simp only [h0, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, iff_true]
        intro y hy
        rw [hχ]
        intro hz
        exact ((sbSearch_ne_zero_iff negχ _ env).mpr ⟨y, hy, by simp [negχ, hz]⟩) h0
      · simp only [h0, ↓reduceIte, ne_eq, not_true_eq_false, iff_false, not_forall]
        obtain ⟨y, hy, hneg⟩ := (sbSearch_ne_zero_iff negχ _ env).mp h0
        refine ⟨y, hy, fun hφ => ?_⟩
        have ht := (hχ _).mp hφ
        simp [negχ, ht] at hneg
    · rw [PVFunc.eval_ofCobham]
      intro y hy
      have hle : wF.eval (Fin.cons y env) ≤ wF.monoBound.eval (Fin.cons (b.eval env) env) :=
        (PVFunc.eval_le_monoBound wF _).trans
          (PVFunc.monoBound_mono wF fun i =>
            Fin.cases (hy.trans (Nat.size_le_self _)) (fun _ => le_rfl) i)
      rw [seqGet_seqEncode (by omega) hy (lt_two_pow_size_s1 hle)]
      exact hwF (Fin.cons y env) (hhold y hy)
    · rw [PVFunc.eval_ofCobham]
      simp only [Refute, unpairLeft_interleave, unpairRight_interleave]
      have hne : sbSearch negχ (fun env => b.eval env) env ≠ 0 := by
        intro h0
        apply hnot
        intro y hy
        rw [hχ]
        intro hz
        exact ((sbSearch_ne_zero_iff negχ _ env).mpr ⟨y, hy, by simp [negχ, hz]⟩) h0
      obtain ⟨hyl, hyneg⟩ := sbSearch_spec hne
      refine ⟨hyl, hrF (Fin.cons (yFn env) env) fun hφ => ?_⟩
      have ht := (hχ _).mp hφ
      dsimp only [yFn] at ht
      simp [negχ, ht] at hyneg

/-! ### Uniform witness decidability, normalization, and monotone bounds for `Σ^b_1` -/

private theorem isSigmaB1_and_inv {n : ℕ} {φ ψ : Formula n} (h : IsSigmaB 1 (.and φ ψ)) :
    IsSigmaB 1 φ ∧ IsSigmaB 1 ψ := by
  cases h with
  | ofSharplyBounded hsb =>
    cases hsb with | and h1 h2 => exact ⟨.ofSharplyBounded h1, .ofSharplyBounded h2⟩
  | ofPiB hpi =>
    have hsb := isPiB_zero_iff.mp hpi
    cases hsb with | and h1 h2 => exact ⟨.ofSharplyBounded h1, .ofSharplyBounded h2⟩
  | and h1 h2 => exact ⟨h1, h2⟩

private theorem isPiB1_and_inv {n : ℕ} {φ ψ : Formula n} (h : IsPiB 1 (.and φ ψ)) :
    IsPiB 1 φ ∧ IsPiB 1 ψ := by
  cases h with
  | ofSharplyBounded hsb =>
    cases hsb with | and h1 h2 => exact ⟨.ofSharplyBounded h1, .ofSharplyBounded h2⟩
  | ofSigmaB hsg =>
    have hsb := isSigmaB_zero_iff.mp hsg
    cases hsb with | and h1 h2 => exact ⟨.ofSharplyBounded h1, .ofSharplyBounded h2⟩
  | and h1 h2 => exact ⟨h1, h2⟩

private theorem isSigmaB1_or_inv {n : ℕ} {φ ψ : Formula n} (h : IsSigmaB 1 (.or φ ψ)) :
    IsSigmaB 1 φ ∧ IsSigmaB 1 ψ := by
  cases h with
  | ofSharplyBounded hsb =>
    cases hsb with | or h1 h2 => exact ⟨.ofSharplyBounded h1, .ofSharplyBounded h2⟩
  | ofPiB hpi =>
    have hsb := isPiB_zero_iff.mp hpi
    cases hsb with | or h1 h2 => exact ⟨.ofSharplyBounded h1, .ofSharplyBounded h2⟩
  | or h1 h2 => exact ⟨h1, h2⟩

private theorem isPiB1_or_inv {n : ℕ} {φ ψ : Formula n} (h : IsPiB 1 (.or φ ψ)) :
    IsPiB 1 φ ∧ IsPiB 1 ψ := by
  cases h with
  | ofSharplyBounded hsb =>
    cases hsb with | or h1 h2 => exact ⟨.ofSharplyBounded h1, .ofSharplyBounded h2⟩
  | ofSigmaB hsg =>
    have hsb := isSigmaB_zero_iff.mp hsg
    cases hsb with | or h1 h2 => exact ⟨.ofSharplyBounded h1, .ofSharplyBounded h2⟩
  | or h1 h2 => exact ⟨h1, h2⟩

private theorem isSigmaB1_imp_inv {n : ℕ} {φ ψ : Formula n} (h : IsSigmaB 1 (.imp φ ψ)) :
    IsPiB 1 φ ∧ IsSigmaB 1 ψ := by
  cases h with
  | ofSharplyBounded hsb =>
    cases hsb with | imp h1 h2 => exact ⟨.ofSharplyBounded h1, .ofSharplyBounded h2⟩
  | ofPiB hpi =>
    have hsb := isPiB_zero_iff.mp hpi
    cases hsb with | imp h1 h2 => exact ⟨.ofSharplyBounded h1, .ofSharplyBounded h2⟩
  | imp h1 h2 => exact ⟨h1, h2⟩

private theorem isPiB1_imp_inv {n : ℕ} {φ ψ : Formula n} (h : IsPiB 1 (.imp φ ψ)) :
    IsSigmaB 1 φ ∧ IsPiB 1 ψ := by
  cases h with
  | ofSharplyBounded hsb =>
    cases hsb with | imp h1 h2 => exact ⟨.ofSharplyBounded h1, .ofSharplyBounded h2⟩
  | ofSigmaB hsg =>
    have hsb := isSigmaB_zero_iff.mp hsg
    cases hsb with | imp h1 h2 => exact ⟨.ofSharplyBounded h1, .ofSharplyBounded h2⟩
  | imp h1 h2 => exact ⟨h1, h2⟩

private theorem isSigmaB1_bExists_inv {n : ℕ} {b : PVTerm n} {φ : Formula (n + 1)}
    (h : IsSigmaB 1 (.bExists b φ)) : IsSigmaB 1 φ := by
  cases h with
  | ofSharplyBounded hsb => cases hsb
  | ofPiB hpi => cases isPiB_zero_iff.mp hpi
  | bExists h1 => exact h1

private theorem isPiB1_bExists_false {n : ℕ} {b : PVTerm n} {φ : Formula (n + 1)}
    (h : IsPiB 1 (.bExists b φ)) : False := by
  cases h with
  | ofSharplyBounded hsb => cases hsb
  | ofSigmaB hsg => cases isSigmaB_zero_iff.mp hsg

private theorem isSigmaB1_bForall_false {n : ℕ} {b : PVTerm n} {φ : Formula (n + 1)}
    (h : IsSigmaB 1 (.bForall b φ)) : False := by
  cases h with
  | ofSharplyBounded hsb => cases hsb
  | ofPiB hpi => cases isPiB_zero_iff.mp hpi

private theorem isPiB1_bForall_inv {n : ℕ} {b : PVTerm n} {φ : Formula (n + 1)}
    (h : IsPiB 1 (.bForall b φ)) : IsPiB 1 φ := by
  cases h with
  | ofSharplyBounded hsb => cases hsb
  | ofSigmaB hsg => cases isSigmaB_zero_iff.mp hsg
  | bForall h1 => exact h1

private theorem isSigmaB1_sbExists_inv {n : ℕ} {b : PVTerm n} {φ : Formula (n + 1)}
    (h : IsSigmaB 1 (.sbExists b φ)) : IsSigmaB 1 φ := by
  cases h with
  | ofSharplyBounded hsb => cases hsb with | sbExists h1 => exact .ofSharplyBounded h1
  | ofPiB hpi =>
    have hsb := isPiB_zero_iff.mp hpi
    cases hsb with | sbExists h1 => exact .ofSharplyBounded h1
  | sbExists h1 => exact h1

private theorem isPiB1_sbExists_inv {n : ℕ} {b : PVTerm n} {φ : Formula (n + 1)}
    (h : IsPiB 1 (.sbExists b φ)) : IsPiB 1 φ := by
  cases h with
  | ofSharplyBounded hsb => cases hsb with | sbExists h1 => exact .ofSharplyBounded h1
  | ofSigmaB hsg =>
    have hsb := isSigmaB_zero_iff.mp hsg
    cases hsb with | sbExists h1 => exact .ofSharplyBounded h1
  | sbExists h1 => exact h1

private theorem isSigmaB1_sbForall_inv {n : ℕ} {b : PVTerm n} {φ : Formula (n + 1)}
    (h : IsSigmaB 1 (.sbForall b φ)) : IsSigmaB 1 φ := by
  cases h with
  | ofSharplyBounded hsb => cases hsb with | sbForall h1 => exact .ofSharplyBounded h1
  | ofPiB hpi =>
    have hsb := isPiB_zero_iff.mp hpi
    cases hsb with | sbForall h1 => exact .ofSharplyBounded h1
  | sbForall h1 => exact h1

private theorem isPiB1_sbForall_inv {n : ℕ} {b : PVTerm n} {φ : Formula (n + 1)}
    (h : IsPiB 1 (.sbForall b φ)) : IsPiB 1 φ := by
  cases h with
  | ofSharplyBounded hsb => cases hsb with | sbForall h1 => exact .ofSharplyBounded h1
  | ofSigmaB hsg =>
    have hsb := isSigmaB_zero_iff.mp hsg
    cases hsb with | sbForall h1 => exact .ofSharplyBounded h1
  | sbForall h1 => exact h1

/-- Witness normalization bundle for a relation `R : ℕ → (Fin n → ℕ) → Prop`:
a `PVFunc` decider, a `PVFunc` normalizer, and a monotone `PVFunc` upper bound. -/
private def HasPVNorm {n : ℕ} (R : ℕ → (Fin n → ℕ) → Prop) : Prop :=
  ∃ (dec norm : PVFunc (n + 1)) (bnd : PVFunc n),
    (∀ w env, R w env ↔ dec.eval (Fin.cons w env) ≠ 0) ∧
    MonoVec bnd.eval ∧
    (∀ w env, norm.eval (Fin.cons w env) ≤ bnd.eval env) ∧
    (∀ w env, R w env → R (norm.eval (Fin.cons w env)) env)

private theorem hasPVNorm_pair {n : ℕ} {R₁ R₂ : ℕ → (Fin n → ℕ) → Prop}
    (h1 : HasPVNorm R₁) (h2 : HasPVNorm R₂) :
    HasPVNorm (fun w env => R₁ (unpairLeft w) env ∧ R₂ (unpairRight w) env) := by
  rcases h1 with ⟨d1, n1, b1, hd1, hmb1, hnb1, hnp1⟩
  rcases h2 with ⟨d2, n2, b2, hd2, hmb2, hnb2, hnp2⟩
  let argL : Fin (n + 1) → (Fin (n + 1) → ℕ) → ℕ :=
    Fin.cases (fun v => unpairLeft (v 0)) (fun j v => v j.succ)
  let argR : Fin (n + 1) → (Fin (n + 1) → ℕ) → ℕ :=
    Fin.cases (fun v => unpairRight (v 0)) (fun j v => v j.succ)
  have hargL : ∀ j, Cobham (argL j) := fun j =>
    Fin.cases (Cobham.unpairLeft' (Cobham.proj 0)) (fun j' => Cobham.proj j'.succ) j
  have hargR : ∀ j, Cobham (argR j) := fun j =>
    Fin.cases (Cobham.unpairRight' (Cobham.proj 0)) (fun j' => Cobham.proj j'.succ) j
  have hd1' : Cobham (fun v : Fin (n + 1) → ℕ =>
      d1.eval (Fin.cons (unpairLeft (v 0)) (Fin.tail v))) := by
    refine (Cobham.comp d1.cobham hargL).of_eq fun v => ?_
    congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
  have hd2' : Cobham (fun v : Fin (n + 1) → ℕ =>
      d2.eval (Fin.cons (unpairRight (v 0)) (Fin.tail v))) := by
    refine (Cobham.comp d2.cobham hargR).of_eq fun v => ?_
    congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
  have hn1' : Cobham (fun v : Fin (n + 1) → ℕ =>
      n1.eval (Fin.cons (unpairLeft (v 0)) (Fin.tail v))) := by
    refine (Cobham.comp n1.cobham hargL).of_eq fun v => ?_
    congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
  have hn2' : Cobham (fun v : Fin (n + 1) → ℕ =>
      n2.eval (Fin.cons (unpairRight (v 0)) (Fin.tail v))) := by
    refine (Cobham.comp n2.cobham hargR).of_eq fun v => ?_
    congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
  have hdec : Cobham (fun v : Fin (n + 1) → ℕ =>
      if d1.eval (Fin.cons (unpairLeft (v 0)) (Fin.tail v)) = 0 then 0
      else d2.eval (Fin.cons (unpairRight (v 0)) (Fin.tail v))) :=
    Cobham.cond' hd1' Cobham.zero hd2'
  have hnorm : Cobham (fun v : Fin (n + 1) → ℕ =>
      interleave (n1.eval (Fin.cons (unpairLeft (v 0)) (Fin.tail v)))
        (n2.eval (Fin.cons (unpairRight (v 0)) (Fin.tail v)))) :=
    Cobham.interleave' hn1' hn2'
  have hbnd : Cobham (fun env : Fin n → ℕ => interleaveBound (b1.eval env) (b2.eval env)) :=
    Cobham.mul'
      (Cobham.smash' (Cobham.s1' b1.cobham) (Cobham.s1' b2.cobham))
      (Cobham.smash' (Cobham.s1' b1.cobham) (Cobham.s1' b2.cobham))
  refine ⟨PVFunc.ofCobham hdec, PVFunc.ofCobham hnorm, PVFunc.ofCobham hbnd,
    fun w env => ?_, fun e1 e2 hle => ?_, fun w env => ?_, fun w env hw => ?_⟩
  · simp only [PVFunc.eval_ofCobham, Fin.cons_zero, Fin.tail_cons, hd1, hd2]
    split_ifs <;> simp_all
  · simp only [PVFunc.eval_ofCobham]
    exact interleaveBound_mono (hmb1 hle) (hmb2 hle)
  · simp only [PVFunc.eval_ofCobham, Fin.cons_zero, Fin.tail_cons]
    exact (interleave_le_bound _ _).trans (interleaveBound_mono (hnb1 _ env) (hnb2 _ env))
  · simp only [PVFunc.eval_ofCobham, Fin.cons_zero, Fin.tail_cons, unpairLeft_interleave,
      unpairRight_interleave]
    exact ⟨hnp1 _ env hw.1, hnp2 _ env hw.2⟩

private theorem hasPVNorm_sum {n : ℕ} {R₁ R₂ : ℕ → (Fin n → ℕ) → Prop}
    (h1 : HasPVNorm R₁) (h2 : HasPVNorm R₂) :
    HasPVNorm (fun w env => (w % 2 = 0 ∧ R₁ (w / 2) env) ∨ (w % 2 = 1 ∧ R₂ (w / 2) env)) := by
  rcases h1 with ⟨d1, n1, b1, hd1, hmb1, hnb1, hnp1⟩
  rcases h2 with ⟨d2, n2, b2, hd2, hmb2, hnb2, hnp2⟩
  let argD : Fin (n + 1) → (Fin (n + 1) → ℕ) → ℕ :=
    Fin.cases (fun v => v 0 / 2) (fun j v => v j.succ)
  have hargD : ∀ j, Cobham (argD j) := fun j =>
    Fin.cases (Cobham.div2' (Cobham.proj 0)) (fun j' => Cobham.proj j'.succ) j
  have hd1' : Cobham (fun v : Fin (n + 1) → ℕ => d1.eval (Fin.cons (v 0 / 2) (Fin.tail v))) := by
    refine (Cobham.comp d1.cobham hargD).of_eq fun v => ?_
    congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
  have hd2' : Cobham (fun v : Fin (n + 1) → ℕ => d2.eval (Fin.cons (v 0 / 2) (Fin.tail v))) := by
    refine (Cobham.comp d2.cobham hargD).of_eq fun v => ?_
    congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
  have hn1' : Cobham (fun v : Fin (n + 1) → ℕ => n1.eval (Fin.cons (v 0 / 2) (Fin.tail v))) := by
    refine (Cobham.comp n1.cobham hargD).of_eq fun v => ?_
    congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
  have hn2' : Cobham (fun v : Fin (n + 1) → ℕ => n2.eval (Fin.cons (v 0 / 2) (Fin.tail v))) := by
    refine (Cobham.comp n2.cobham hargD).of_eq fun v => ?_
    congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
  have hdec : Cobham (fun v : Fin (n + 1) → ℕ =>
      if v 0 % 2 = 0 then d1.eval (Fin.cons (v 0 / 2) (Fin.tail v))
      else d2.eval (Fin.cons (v 0 / 2) (Fin.tail v))) :=
    Cobham.cond' (Cobham.mod2' (Cobham.proj 0)) hd1' hd2'
  have hnorm : Cobham (fun v : Fin (n + 1) → ℕ =>
      if v 0 % 2 = 0 then 2 * n1.eval (Fin.cons (v 0 / 2) (Fin.tail v))
      else 2 * n2.eval (Fin.cons (v 0 / 2) (Fin.tail v)) + 1) :=
    Cobham.cond' (Cobham.mod2' (Cobham.proj 0)) (Cobham.s0' hn1') (Cobham.s1' hn2')
  have hbnd : Cobham (fun env : Fin n → ℕ => 2 * max (b1.eval env) (b2.eval env) + 1) :=
    Cobham.s1' (Cobham.max' b1.cobham b2.cobham)
  refine ⟨PVFunc.ofCobham hdec, PVFunc.ofCobham hnorm, PVFunc.ofCobham hbnd,
    fun w env => ?_, fun e1 e2 hle => ?_, fun w env => ?_, fun w env hw => ?_⟩
  · simp only [PVFunc.eval_ofCobham, Fin.cons_zero, Fin.tail_cons, hd1, hd2]
    have hmod : w % 2 = 0 ∨ w % 2 = 1 := Nat.mod_two_eq_zero_or_one w
    rcases hmod with hm | hm <;> simp [hm]
  · simp only [PVFunc.eval_ofCobham]
    have h1 := hmb1 hle; have h2 := hmb2 hle; omega
  · simp only [PVFunc.eval_ofCobham, Fin.cons_zero, Fin.tail_cons]
    have h1 := hnb1 (w / 2) env; have h2 := hnb2 (w / 2) env
    split_ifs <;> omega
  · simp only [PVFunc.eval_ofCobham, Fin.cons_zero, Fin.tail_cons]
    rcases hw with ⟨hm, h1⟩ | ⟨hm, h2⟩
    · simp only [hm, ↓reduceIte]
      refine Or.inl ⟨by omega, ?_⟩
      rw [Nat.mul_div_right _ (by omega)]
      exact hnp1 _ env h1
    · have hne : w % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      refine Or.inr ⟨by omega, ?_⟩
      rw [show (2 * n2.eval (Fin.cons (w / 2) env) + 1) / 2 =
        n2.eval (Fin.cons (w / 2) env) by omega]
      exact hnp2 _ env h2

private theorem hasPVNorm_exists {n : ℕ} {lim : (Fin n → ℕ) → ℕ}
    (hlim : Cobham lim) {limMono : PVFunc n} (hlimM : MonoVec limMono.eval)
    (hlimLe : ∀ env, lim env ≤ limMono.eval env)
    {R : ℕ → (Fin (n + 1) → ℕ) → Prop} (hR : HasPVNorm R) :
    HasPVNorm (fun w env => unpairLeft w ≤ lim env ∧
      R (unpairRight w) (Fin.cons (unpairLeft w) env)) := by
  rcases hR with ⟨d, nr, b, hd, hmb, hnb, hnp⟩
  let argD : Fin (n + 2) → (Fin (n + 1) → ℕ) → ℕ :=
    Fin.cases (fun v => unpairRight (v 0))
      (Fin.cases (fun v => unpairLeft (v 0)) (fun j v => v j.succ))
  have hargD : ∀ j, Cobham (argD j) := fun j =>
    Fin.cases (Cobham.unpairRight' (Cobham.proj 0))
      (fun j' => Fin.cases (Cobham.unpairLeft' (Cobham.proj 0))
        (fun j'' => Cobham.proj j''.succ) j') j
  have hd' : Cobham (fun v : Fin (n + 1) → ℕ =>
      d.eval (Fin.cons (unpairRight (v 0)) (Fin.cons (unpairLeft (v 0)) (Fin.tail v)))) := by
    refine (Cobham.comp d.cobham hargD).of_eq fun v => ?_
    congr 1; funext j; refine Fin.cases rfl (fun j' => Fin.cases rfl (fun _ => rfl) j') j
  have hdec : Cobham (fun v : Fin (n + 1) → ℕ =>
      if unpairLeft (v 0) ≤ lim (Fin.tail v) then
        d.eval (Fin.cons (unpairRight (v 0)) (Fin.cons (unpairLeft (v 0)) (Fin.tail v)))
      else 0) :=
    Cobham.iteLe (Cobham.unpairLeft' (Cobham.proj 0)) (Cobham.reindex hlim Fin.succ) hd' Cobham.zero
  let yClamp : (Fin (n + 1) → ℕ) → ℕ := fun v => min (unpairLeft (v 0)) (lim (Fin.tail v))
  have hyClamp : Cobham yClamp :=
    Cobham.min' (Cobham.unpairLeft' (Cobham.proj 0)) (Cobham.reindex hlim Fin.succ)
  let argN : Fin (n + 2) → (Fin (n + 1) → ℕ) → ℕ :=
    Fin.cases (fun v => unpairRight (v 0))
      (Fin.cases yClamp (fun j v => v j.succ))
  have hargN : ∀ j, Cobham (argN j) := fun j =>
    Fin.cases (Cobham.unpairRight' (Cobham.proj 0))
      (fun j' => Fin.cases hyClamp (fun j'' => Cobham.proj j''.succ) j') j
  have hnr' : Cobham (fun v : Fin (n + 1) → ℕ =>
      nr.eval (Fin.cons (unpairRight (v 0)) (Fin.cons (yClamp v) (Fin.tail v)))) := by
    refine (Cobham.comp nr.cobham hargN).of_eq fun v => ?_
    congr 1; funext j; refine Fin.cases rfl (fun j' => Fin.cases rfl (fun _ => rfl) j') j
  have hnorm : Cobham (fun v : Fin (n + 1) → ℕ =>
      interleave (yClamp v)
        (nr.eval (Fin.cons (unpairRight (v 0)) (Fin.cons (yClamp v) (Fin.tail v))))) :=
    Cobham.interleave' hyClamp hnr'
  have hbTop : Cobham (fun env : Fin n → ℕ => b.eval (Fin.cons (limMono.eval env) env)) := by
    let args : Fin (n + 1) → (Fin n → ℕ) → ℕ :=
      Fin.cases (fun env => limMono.eval env) (fun j env => env j)
    have hargs : ∀ j, Cobham (args j) := fun j =>
      Fin.cases limMono.cobham (fun j' => Cobham.proj j') j
    refine (Cobham.comp b.cobham hargs).of_eq fun env => ?_
    congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
  have hbnd : Cobham (fun env : Fin n → ℕ =>
      interleaveBound (limMono.eval env) (b.eval (Fin.cons (limMono.eval env) env))) :=
    Cobham.mul'
      (Cobham.smash' (Cobham.s1' limMono.cobham) (Cobham.s1' hbTop))
      (Cobham.smash' (Cobham.s1' limMono.cobham) (Cobham.s1' hbTop))
  refine ⟨PVFunc.ofCobham hdec, PVFunc.ofCobham hnorm, PVFunc.ofCobham hbnd,
    fun w env => ?_, fun e1 e2 hle => ?_, fun w env => ?_, fun w env hw => ?_⟩
  · simp only [PVFunc.eval_ofCobham, Fin.cons_zero, Fin.tail_cons]
    by_cases hly : unpairLeft w ≤ lim env
    · simp only [hly, ↓reduceIte, true_and]
      exact hd (unpairRight w) (Fin.cons (unpairLeft w) env)
    · simp [hly]
  · simp only [PVFunc.eval_ofCobham]
    refine interleaveBound_mono (hlimM hle) (hmb fun i => Fin.cases (hlimM hle) (fun j => hle j) i)
  · simp only [PVFunc.eval_ofCobham, Fin.cons_zero, Fin.tail_cons, yClamp]
    have hy1 : min (unpairLeft w) (lim env) ≤ limMono.eval env :=
      (Nat.min_le_right _ _).trans (hlimLe env)
    have hy2 : nr.eval (Fin.cons (unpairRight w)
        (Fin.cons (min (unpairLeft w) (lim env)) env)) ≤
        b.eval (Fin.cons (limMono.eval env) env) :=
      (hnb _ _).trans (hmb fun i => Fin.cases hy1 (fun _ => le_rfl) i)
    exact (interleave_le_bound _ _).trans (interleaveBound_mono hy1 hy2)
  · simp only [PVFunc.eval_ofCobham, Fin.cons_zero, Fin.tail_cons, yClamp,
      unpairLeft_interleave, unpairRight_interleave]
    have hmin : min (unpairLeft w) (lim env) = unpairLeft w := Nat.min_eq_left hw.1
    rw [hmin]
    exact ⟨hw.1, hnp _ _ hw.2⟩

private theorem hasPVNorm_sbForall {n : ℕ} (bTerm : PVTerm n)
    {R : ℕ → (Fin (n + 1) → ℕ) → Prop} (hR : HasPVNorm R) :
    HasPVNorm (fun w env => ∀ y ≤ (bTerm.eval env).size, R (seqGet w y) (Fin.cons y env)) := by
  rcases hR with ⟨d, nr, b, hd, hmb, hnb, hnp⟩
  have hbT : Cobham (fun env : Fin n → ℕ => bTerm.eval env) :=
    bTerm.toFunc.cobham.of_eq fun env => PVTerm.eval_toFunc bTerm env
  let bMono := bTerm.toFunc.monoBound
  let negD : (Fin (n + 2) → ℕ) → ℕ := fun u =>
    if d.eval (Fin.cons (seqGet (u 1) (u 0)) (Fin.cons (u 0) (Fin.tail (Fin.tail u)))) = 0
    then 1 else 0
  have hnegD : Cobham negD := by
    let args : Fin (n + 2) → (Fin (n + 2) → ℕ) → ℕ :=
      Fin.cases (fun u => seqGet (u 1) (u 0))
        (Fin.cases (fun u => u 0) (fun j u => u j.succ.succ))
    have hargs : ∀ j, Cobham (args j) := fun j =>
      Fin.cases (Cobham.seqGet' (Cobham.proj 1) (Cobham.proj 0))
        (fun j' => Fin.cases (Cobham.proj 0) (fun j'' => Cobham.proj j''.succ.succ) j') j
    have hd' : Cobham (fun u : Fin (n + 2) → ℕ =>
        d.eval (Fin.cons (seqGet (u 1) (u 0)) (Fin.cons (u 0) (Fin.tail (Fin.tail u))))) := by
      refine (Cobham.comp d.cobham hargs).of_eq fun u => ?_
      congr 1; funext j; refine Fin.cases rfl (fun j' => Fin.cases rfl (fun _ => rfl) j') j
    exact Cobham.cond' hd' (Cobham.const 1) Cobham.zero
  have hsrch : Cobham (sbSearch negD (fun v : Fin (n + 1) → ℕ => bTerm.eval (Fin.tail v))) :=
    Cobham.sbSearch_mem hnegD (Cobham.reindex hbT Fin.succ)
  have hdec : Cobham (fun v : Fin (n + 1) → ℕ =>
      if sbSearch negD (fun v => bTerm.eval (Fin.tail v)) v = 0 then 1 else 0) :=
    Cobham.cond' hsrch (Cobham.const 1) Cobham.zero
  have hbTop : Cobham (fun env : Fin n → ℕ => b.eval (Fin.cons (bMono.eval env) env)) := by
    let args : Fin (n + 1) → (Fin n → ℕ) → ℕ :=
      Fin.cases (fun env => bMono.eval env) (fun j env => env j)
    have hargs : ∀ j, Cobham (args j) := fun j =>
      Fin.cases bMono.cobham (fun j' => Cobham.proj j') j
    refine (Cobham.comp b.cobham hargs).of_eq fun env => ?_
    congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
  let maskFn : (Fin (n + 1) → ℕ) → ℕ :=
    fun v => 2 * b.eval (Fin.cons (bMono.eval (Fin.tail v)) (Fin.tail v)) + 1
  have hmaskFn : Cobham maskFn := Cobham.s1' (Cobham.reindex hbTop Fin.succ)
  let entryFn : (Fin (n + 2) → ℕ) → ℕ := fun u =>
    nr.eval (Fin.cons (seqGet (u 1) (u 0)) (Fin.cons (u 0) (Fin.tail (Fin.tail u))))
  have hentryFn : Cobham entryFn := by
    let args : Fin (n + 2) → (Fin (n + 2) → ℕ) → ℕ :=
      Fin.cases (fun u => seqGet (u 1) (u 0))
        (Fin.cases (fun u => u 0) (fun j u => u j.succ.succ))
    have hargs : ∀ j, Cobham (args j) := fun j =>
      Fin.cases (Cobham.seqGet' (Cobham.proj 1) (Cobham.proj 0))
        (fun j' => Fin.cases (Cobham.proj 0) (fun j'' => Cobham.proj j''.succ.succ) j') j
    refine (Cobham.comp nr.cobham hargs).of_eq fun u => ?_
    congr 1; funext j; refine Fin.cases rfl (fun j' => Fin.cases rfl (fun _ => rfl) j') j
  have hnorm : Cobham (fun v : Fin (n + 1) → ℕ =>
      seqEncode (maskFn v) (fun y => entryFn (Fin.cons y v)) (bTerm.eval (Fin.tail v)).size) :=
    Cobham.seqEncode_mem hentryFn hmaskFn (Cobham.reindex hbT Fin.succ)
  let maskEnv : (Fin n → ℕ) → ℕ := fun env => 2 * b.eval (Fin.cons (bMono.eval env) env) + 1
  have hmaskEnv : Cobham maskEnv := Cobham.s1' hbTop
  have hbnd : Cobham (fun env : Fin n → ℕ =>
      interleaveBound (maskEnv env) (smash (2 * maskEnv env + 1) (2 * bMono.eval env + 1))) := by
    have hsm := Cobham.smash' (Cobham.s1' hmaskEnv) (Cobham.s1' bMono.cobham)
    exact Cobham.mul'
      (Cobham.smash' (Cobham.s1' hmaskEnv) (Cobham.s1' hsm))
      (Cobham.smash' (Cobham.s1' hmaskEnv) (Cobham.s1' hsm))
  have hbMonoLe : ∀ env, bTerm.eval env ≤ bMono.eval env := fun env => by
    rw [← PVTerm.eval_toFunc]; exact PVFunc.eval_le_monoBound bTerm.toFunc env
  have hbMonoMono : MonoVec bMono.eval := PVFunc.monoBound_mono bTerm.toFunc
  refine ⟨PVFunc.ofCobham hdec, PVFunc.ofCobham hnorm, PVFunc.ofCobham hbnd,
    fun w env => ?_, fun e1 e2 hle => ?_, fun w env => ?_, fun w env hw => ?_⟩
  · rw [PVFunc.eval_ofCobham]
    by_cases h0 : sbSearch negD (fun v => bTerm.eval (Fin.tail v)) (Fin.cons w env) = 0
    · simp only [h0, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, iff_true]
      intro y hy
      rw [hd]
      intro hz
      have hne : sbSearch negD (fun v => bTerm.eval (Fin.tail v)) (Fin.cons w env) ≠ 0 :=
        (sbSearch_ne_zero_iff negD _ (Fin.cons w env)).mpr
          ⟨y, hy, by simp [negD, hz]⟩
      exact hne h0
    · simp only [h0, ↓reduceIte, ne_eq, not_true_eq_false, iff_false, not_forall]
      obtain ⟨y, hy, hneg⟩ := (sbSearch_ne_zero_iff negD _ (Fin.cons w env)).mp h0
      refine ⟨y, hy, fun hφ => ?_⟩
      have ht := (hd _ _).mp hφ
      simp [negD, ht] at hneg
  · simp only [PVFunc.eval_ofCobham]
    have hm1 : maskEnv e1 ≤ maskEnv e2 := by
      dsimp [maskEnv]
      have hle' : ∀ i : Fin (n + 1),
          (Fin.cons (bMono.eval e1) e1 : Fin (n + 1) → ℕ) i ≤
          (Fin.cons (bMono.eval e2) e2 : Fin (n + 1) → ℕ) i := fun i => by
        cases i using Fin.cases with
        | zero => exact hbMonoMono hle
        | succ j => exact hle j
      have := hmb hle'
      omega
    exact interleaveBound_mono hm1 (smash_mono (by omega) (by have := hbMonoMono hle; omega))
  · simp only [PVFunc.eval_ofCobham, Fin.tail_cons, maskFn]
    refine (seqEncode_le_bound (b := bTerm.eval env) le_rfl).trans ?_
    exact interleaveBound_mono le_rfl (smash_mono le_rfl (by have := hbMonoLe env; omega))
  · simp only [PVFunc.eval_ofCobham, Fin.tail_cons, maskFn, entryFn]
    intro y hy
    have hyle : y ≤ bMono.eval env := hy.trans ((Nat.size_le_self _).trans (hbMonoLe env))
    have hle : nr.eval (Fin.cons (seqGet w y) (Fin.cons y env)) ≤
        b.eval (Fin.cons (bMono.eval env) env) :=
      (hnb _ _).trans (hmb fun i => Fin.cases hyle (fun _ => le_rfl) i)
    rw [seqGet_seqEncode (by omega) hy (lt_two_pow_size_s1 hle)]
    exact hnp _ _ (hw y hy)

private theorem hasPVNorm_sigmaB1_piB1 :
    ∀ {n : ℕ} (φ : Formula n),
      (IsSigmaB 1 φ → HasPVNorm (Witness φ)) ∧ (IsPiB 1 φ → HasPVNorm (Refute φ)) := by
  intro n φ
  induction φ with
  | @eq n s t =>
    have heq : Cobham (fun v : Fin (n + 1) → ℕ =>
        if s.eval (Fin.tail v) = t.eval (Fin.tail v) then 1 else 0) :=
      Cobham.iteEq
        (Cobham.reindex (s.toFunc.cobham.of_eq fun e => PVTerm.eval_toFunc s e) Fin.succ)
        (Cobham.reindex (t.toFunc.cobham.of_eq fun e => PVTerm.eval_toFunc t e) Fin.succ)
        (Cobham.const 1) Cobham.zero
    have hneq : Cobham (fun v : Fin (n + 1) → ℕ =>
        if s.eval (Fin.tail v) = t.eval (Fin.tail v) then 0 else 1) :=
      Cobham.iteEq
        (Cobham.reindex (s.toFunc.cobham.of_eq fun e => PVTerm.eval_toFunc s e) Fin.succ)
        (Cobham.reindex (t.toFunc.cobham.of_eq fun e => PVTerm.eval_toFunc t e) Fin.succ)
        Cobham.zero (Cobham.const 1)
    refine ⟨fun _ => ⟨PVFunc.ofCobham heq, .zero, .zero, fun _ _ => ?_,
      fun _ _ _ => le_rfl, fun _ _ => le_rfl, fun _ _ h => h⟩,
      fun _ => ⟨PVFunc.ofCobham hneq, .zero, .zero, fun _ _ => ?_,
      fun _ _ _ => le_rfl, fun _ _ => le_rfl, fun _ _ h => h⟩⟩
    · simp only [PVFunc.eval_ofCobham, Fin.tail_cons, Witness]; split_ifs <;> simp_all
    · simp only [PVFunc.eval_ofCobham, Fin.tail_cons, Refute]; split_ifs <;> simp_all
  | @le n s t =>
    have hle : Cobham (fun v : Fin (n + 1) → ℕ =>
        if s.eval (Fin.tail v) ≤ t.eval (Fin.tail v) then 1 else 0) :=
      Cobham.leInd'
        (Cobham.reindex (s.toFunc.cobham.of_eq fun e => PVTerm.eval_toFunc s e) Fin.succ)
        (Cobham.reindex (t.toFunc.cobham.of_eq fun e => PVTerm.eval_toFunc t e) Fin.succ)
    have hnle : Cobham (fun v : Fin (n + 1) → ℕ =>
        if s.eval (Fin.tail v) ≤ t.eval (Fin.tail v) then 0 else 1) :=
      Cobham.iteLe
        (Cobham.reindex (s.toFunc.cobham.of_eq fun e => PVTerm.eval_toFunc s e) Fin.succ)
        (Cobham.reindex (t.toFunc.cobham.of_eq fun e => PVTerm.eval_toFunc t e) Fin.succ)
        Cobham.zero (Cobham.const 1)
    refine ⟨fun _ => ⟨PVFunc.ofCobham hle, .zero, .zero, fun _ _ => ?_,
      fun _ _ _ => le_rfl, fun _ _ => le_rfl, fun _ _ h => h⟩,
      fun _ => ⟨PVFunc.ofCobham hnle, .zero, .zero, fun _ _ => ?_,
      fun _ _ _ => le_rfl, fun _ _ => le_rfl, fun _ _ h => h⟩⟩
    · simp only [PVFunc.eval_ofCobham, Fin.tail_cons, Witness]; split_ifs <;> simp_all
    · simp only [PVFunc.eval_ofCobham, Fin.tail_cons, Refute]; split_ifs <;> simp_all
  | bot =>
    exact ⟨fun _ => ⟨.zero, .zero, .zero, fun _ _ => by simp [Witness],
        fun _ _ _ => le_rfl, fun _ _ => le_rfl, fun _ _ h => h⟩,
      fun _ => ⟨PVFunc.const 1, .zero, .zero, fun _ _ => by simp [Refute],
        fun _ _ _ => le_rfl, fun _ _ => le_rfl, fun _ _ _ => trivial⟩⟩
  | and φ ψ ih1 ih2 =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨h1, h2⟩ := isSigmaB1_and_inv h
      exact hasPVNorm_pair (ih1.1 h1) (ih2.1 h2)
    · obtain ⟨h1, h2⟩ := isPiB1_and_inv h
      exact hasPVNorm_sum (ih1.2 h1) (ih2.2 h2)
  | or φ ψ ih1 ih2 =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨h1, h2⟩ := isSigmaB1_or_inv h
      exact hasPVNorm_sum (ih1.1 h1) (ih2.1 h2)
    · obtain ⟨h1, h2⟩ := isPiB1_or_inv h
      exact hasPVNorm_pair (ih1.2 h1) (ih2.2 h2)
  | imp φ ψ ih1 ih2 =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨h1, h2⟩ := isSigmaB1_imp_inv h
      exact hasPVNorm_sum (ih1.2 h1) (ih2.1 h2)
    · obtain ⟨h1, h2⟩ := isPiB1_imp_inv h
      exact hasPVNorm_pair (ih1.1 h1) (ih2.2 h2)
  | bExists b φ ih =>
    refine ⟨fun h => ?_, fun h => (isPiB1_bExists_false h).elim⟩
    have hb : Cobham (fun env => b.eval env) :=
      b.toFunc.cobham.of_eq fun e => PVTerm.eval_toFunc b e
    exact hasPVNorm_exists hb (PVFunc.monoBound_mono b.toFunc)
      (fun e => by rw [← PVTerm.eval_toFunc]; exact PVFunc.eval_le_monoBound b.toFunc e)
      (ih.1 (isSigmaB1_bExists_inv h))
  | bForall b φ ih =>
    refine ⟨fun h => (isSigmaB1_bForall_false h).elim, fun h => ?_⟩
    have hb : Cobham (fun env => b.eval env) :=
      b.toFunc.cobham.of_eq fun e => PVTerm.eval_toFunc b e
    exact hasPVNorm_exists hb (PVFunc.monoBound_mono b.toFunc)
      (fun e => by rw [← PVTerm.eval_toFunc]; exact PVFunc.eval_le_monoBound b.toFunc e)
      (ih.2 (isPiB1_bForall_inv h))
  | sbExists b φ ih =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hb : Cobham (fun env => (b.eval env).size) :=
        Cobham.bitlen' (b.toFunc.cobham.of_eq fun e => PVTerm.eval_toFunc b e)
      exact hasPVNorm_exists hb (PVFunc.monoBound_mono b.toFunc)
        (fun e => (Nat.size_le_self _).trans
          (by rw [← PVTerm.eval_toFunc]; exact PVFunc.eval_le_monoBound b.toFunc e))
        (ih.1 (isSigmaB1_sbExists_inv h))
    · exact hasPVNorm_sbForall b (ih.2 (isPiB1_sbExists_inv h))
  | sbForall b φ ih =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact hasPVNorm_sbForall b (ih.1 (isSigmaB1_sbForall_inv h))
    · have hb : Cobham (fun env => (b.eval env).size) :=
        Cobham.bitlen' (b.toFunc.cobham.of_eq fun e => PVTerm.eval_toFunc b e)
      exact hasPVNorm_exists hb (PVFunc.monoBound_mono b.toFunc)
        (fun e => (Nat.size_le_self _).trans
          (by rw [← PVTerm.eval_toFunc]; exact PVFunc.eval_le_monoBound b.toFunc e))
        (ih.2 (isPiB1_sbForall_inv h))

/-- Every `Σ^b_1` formula admits a `PVFunc` witness decider, a `PVFunc` witness normalizer, and
a monotone `PVFunc` upper bound on normalized witnesses. -/
theorem exists_witness_norm_bound {n : ℕ} {φ : Formula n} (h : IsSigmaB 1 φ) :
    ∃ (dec norm : PVFunc (n + 1)) (bnd : PVFunc n),
      (∀ w env, Witness φ w env ↔ dec.eval (Fin.cons w env) ≠ 0) ∧
      MonoVec bnd.eval ∧
      (∀ w env, norm.eval (Fin.cons w env) ≤ bnd.eval env) ∧
      (∀ w env, Witness φ w env → Witness φ (norm.eval (Fin.cons w env)) env) :=
  (hasPVNorm_sigmaB1_piB1 φ).1 h

/-! ### Sequent witnessing relations (`WitnessAll`, `WitnessAny`) -/

/-- Conjunctive witnessing for an antecedent list `Γ`: `w` encodes a tuple of witnesses, one per
formula in `Γ`. -/
def WitnessAll {n : ℕ} : List (Formula n) → ℕ → (Fin n → ℕ) → Prop
  | [], _, _ => True
  | φ :: Γ, w, env => Witness φ (unpairLeft w) env ∧ WitnessAll Γ (unpairRight w) env

/-- Disjunctive witnessing for a succedent list `Δ`: `w` selects and witnesses some formula in
`Δ`. -/
def WitnessAny {n : ℕ} : List (Formula n) → ℕ → (Fin n → ℕ) → Prop
  | [], _, _ => False
  | φ :: Δ, w, env =>
      (w % 2 = 0 ∧ Witness φ (w / 2) env) ∨ (w % 2 = 1 ∧ WitnessAny Δ (w / 2) env)

theorem WitnessAll.holds {n : ℕ} {Γ : List (Formula n)} {w : ℕ} {env : Fin n → ℕ}
    (h : WitnessAll Γ w env) : ∀ φ ∈ Γ, φ.Holds env := by
  induction Γ generalizing w with
  | nil => intro _ hm; exact (List.not_mem_nil hm).elim
  | cons φ Γ ih =>
    intro ψ hmem
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact h.1.holds
    · exact ih h.2 ψ hm

theorem WitnessAny.holds {n : ℕ} {Δ : List (Formula n)} {w : ℕ} {env : Fin n → ℕ}
    (h : WitnessAny Δ w env) : ∃ ψ ∈ Δ, ψ.Holds env := by
  induction Δ generalizing w with
  | nil => exact h.elim
  | cons ψ Δ ih =>
    rcases h with ⟨_, hψ⟩ | ⟨_, hΔ⟩
    · exact ⟨ψ, List.mem_cons_self .., hψ.holds⟩
    · obtain ⟨χ, hmem, hχ⟩ := ih hΔ
      exact ⟨χ, List.mem_cons_of_mem _ hmem, hχ⟩

theorem witnessAll_weaken {n : ℕ} (Γ : List (Formula n)) (w y : ℕ) (env : Fin n → ℕ) :
    WitnessAll (Γ.map Formula.weaken) w (Fin.cons y env) ↔ WitnessAll Γ w env := by
  induction Γ generalizing w with
  | nil => rfl
  | cons φ Γ ih =>
    simp only [List.map_cons, WitnessAll, witness_weaken, ih]

theorem witnessAny_weaken {n : ℕ} (Δ : List (Formula n)) (w y : ℕ) (env : Fin n → ℕ) :
    WitnessAny (Δ.map Formula.weaken) w (Fin.cons y env) ↔ WitnessAny Δ w env := by
  induction Δ generalizing w with
  | nil => rfl
  | cons ψ Δ ih =>
    simp only [List.map_cons, WitnessAny, witness_weaken, ih]

private theorem hasPVNorm_witnessAny {n : ℕ} (Δ : List (Formula n))
    (hΔ : ∀ ψ ∈ Δ, IsSigmaB 1 ψ) : HasPVNorm (WitnessAny Δ) := by
  induction Δ with
  | nil =>
    exact ⟨.zero, .zero, .zero, fun _ _ => by simp [WitnessAny],
      fun _ _ _ => le_rfl, fun _ _ => le_rfl, fun _ _ h => h⟩
  | cons ψ Δ ih =>
    have hψ : HasPVNorm (Witness ψ) :=
      (hasPVNorm_sigmaB1_piB1 ψ).1 (hΔ ψ (List.mem_cons_self ..))
    have hrest : HasPVNorm (WitnessAny Δ) :=
      ih fun χ hm => hΔ χ (List.mem_cons_of_mem _ hm)
    exact hasPVNorm_sum hψ hrest

/-! ### Bounded-arithmetic sequent calculus `S12Proves` (`S^1_2(PV)`) -/

/-- Sequent calculus `S^1_2(PV)` over the language of `PV`.
A derivation `S12Proves Γ Δ` proves that `⋀ Γ → ⋁ Δ` using `PVProves` equations, basic
order and binary-notation axioms, structural and propositional rules, bounded quantifier rules,
cut, and `Σ^b_1`-PIND (polynomial induction on binary notation). -/
inductive S12Proves : {n : ℕ} → List (Formula n) → List (Formula n) → Prop where
  /-- Identity axiom `φ ⊢ φ`. -/
  | ax {n : ℕ} (φ : Formula n) : S12Proves [φ] [φ]
  /-- Lift any closed equational theorem of `PV` into `S^1_2(PV)`. -/
  | pvEq {n : ℕ} {s t : PVTerm n} : PVProves [] (s, t) → S12Proves [] [.eq s t]
  /-- Reflexivity of equality `⊢ t = t`. -/
  | eqRefl {n : ℕ} (t : PVTerm n) : S12Proves [] [.eq t t]
  /-- Equality substitution `s = t, φ[s/0] ⊢ φ[t/0]`. -/
  | eqSubst {n : ℕ} (φ : Formula (n + 1)) (s t : PVTerm n) :
      S12Proves [.eq s t, φ.subst0 s] [φ.subst0 t]
  /-- Reflexivity of `≤`. -/
  | leRefl {n : ℕ} (t : PVTerm n) : S12Proves [] [.le t t]
  /-- Transitivity of `≤`. -/
  | leTrans {n : ℕ} (r s t : PVTerm n) : S12Proves [.le r s, .le s t] [.le r t]
  /-- Antisymmetry of `≤`. -/
  | leAntisymm {n : ℕ} (s t : PVTerm n) : S12Proves [.le s t, .le t s] [.eq s t]
  /-- Zero is least: `⊢ 0 ≤ t`. -/
  | zeroLe {n : ℕ} (t : PVTerm n) : S12Proves [] [.le .zero t]
  /-- Linearity of `≤`: `⊢ s ≤ t ∨ t ≤ s`. -/
  | leTotal {n : ℕ} (s t : PVTerm n) : S12Proves [] [.le s t, .le t s]
  /-- Zero bound: `t ≤ 0 ⊢ t = 0`. -/
  | leZeroEq {n : ℕ} (t : PVTerm n) : S12Proves [.le t .zero] [.eq t .zero]
  /-- Halving decreases: `⊢ t / 2 ≤ t`. -/
  | div2Le {n : ℕ} (t : PVTerm n) : S12Proves [] [.le t.div2 t]
  /-- `t / 2 = 0 ⊢ t = 0, t = 1`. -/
  | div2ZeroCases {n : ℕ} (t : PVTerm n) :
      S12Proves [.eq t.div2 .zero] [.eq t .zero, .eq t (.const 1)]
  /-- `p ≤ t / 2 ⊢ 2 * p ≤ t`. -/
  | s0LeOfLeDiv2 {n : ℕ} (p t : PVTerm n) :
      S12Proves [.le p t.div2] [.le p.s0 t]
  /-- `1 ≤ p ⊢ 1 ≤ 2 * p`. -/
  | oneLeS0 {n : ℕ} (p : PVTerm n) :
      S12Proves [.le (.const 1) p] [.le (.const 1) p.s0]
  /-- `1 ≤ p, t / 2 ≤ (2 * p) - 1 ⊢ t ≤ (2 * (2 * p)) - 1`. -/
  | lePredS0Step {n : ℕ} (p t : PVTerm n) :
      S12Proves [.le (.const 1) p, .le t.div2 p.s0.pred] [.le t p.s0.s0.pred]
  /-- `⊢ 1 ≤ (2 * 1) - 1`. -/
  | oneLePredS0One {n : ℕ} :
      S12Proves (n := n) [] [.le (.const 1) (PVTerm.const 1).s0.pred]
  /-- Left weakening. -/
  | weakL {n : ℕ} (φ : Formula n) {Γ Δ : List (Formula n)} :
      S12Proves Γ Δ → S12Proves (φ :: Γ) Δ
  /-- Right weakening. -/
  | weakR {n : ℕ} (φ : Formula n) {Γ Δ : List (Formula n)} :
      S12Proves Γ Δ → S12Proves Γ (φ :: Δ)
  /-- Left contraction. -/
  | contrL {n : ℕ} {φ : Formula n} {Γ Δ : List (Formula n)} :
      S12Proves (φ :: φ :: Γ) Δ → S12Proves (φ :: Γ) Δ
  /-- Right contraction. -/
  | contrR {n : ℕ} {φ : Formula n} {Γ Δ : List (Formula n)} :
      S12Proves Γ (φ :: φ :: Δ) → S12Proves Γ (φ :: Δ)
  /-- Left exchange. -/
  | exchL {n : ℕ} {φ ψ : Formula n} {Γ Δ : List (Formula n)} :
      S12Proves (φ :: ψ :: Γ) Δ → S12Proves (ψ :: φ :: Γ) Δ
  /-- Right exchange. -/
  | exchR {n : ℕ} {φ ψ : Formula n} {Γ Δ : List (Formula n)} :
      S12Proves Γ (φ :: ψ :: Δ) → S12Proves Γ (ψ :: φ :: Δ)
  /-- Falsity left `⊥, Γ ⊢ Δ`. -/
  | botL {n : ℕ} {Γ Δ : List (Formula n)} : S12Proves (.bot :: Γ) Δ
  /-- Conjunction left. -/
  | andL {n : ℕ} {φ ψ : Formula n} {Γ Δ : List (Formula n)} :
      S12Proves (φ :: ψ :: Γ) Δ → S12Proves (.and φ ψ :: Γ) Δ
  /-- Conjunction right. -/
  | andR {n : ℕ} {φ ψ : Formula n} {Γ Δ : List (Formula n)} :
      S12Proves Γ (φ :: Δ) → S12Proves Γ (ψ :: Δ) → S12Proves Γ (.and φ ψ :: Δ)
  /-- Disjunction left. -/
  | orL {n : ℕ} {φ ψ : Formula n} {Γ Δ : List (Formula n)} :
      S12Proves (φ :: Γ) Δ → S12Proves (ψ :: Γ) Δ → S12Proves (.or φ ψ :: Γ) Δ
  /-- Disjunction right (left branch). -/
  | orR1 {n : ℕ} {φ ψ : Formula n} {Γ Δ : List (Formula n)} :
      S12Proves Γ (φ :: Δ) → S12Proves Γ (.or φ ψ :: Δ)
  /-- Disjunction right (right branch). -/
  | orR2 {n : ℕ} {φ ψ : Formula n} {Γ Δ : List (Formula n)} :
      S12Proves Γ (ψ :: Δ) → S12Proves Γ (.or φ ψ :: Δ)
  /-- Implication left. -/
  | impL {n : ℕ} {φ ψ : Formula n} {Γ Δ : List (Formula n)} :
      S12Proves Γ (φ :: Δ) → S12Proves (ψ :: Γ) Δ → S12Proves (.imp φ ψ :: Γ) Δ
  /-- Implication right for sharply bounded antecedent `φ ∈ Σ^b_0`. -/
  | impR {n : ℕ} {φ ψ : Formula n} {Γ Δ : List (Formula n)} :
      IsSharplyBounded φ →
      S12Proves (φ :: Γ) (ψ :: Δ) → S12Proves Γ (.imp φ ψ :: Δ)
  /-- Bounded existential left. -/
  | bExistsL {n : ℕ} {b : PVTerm n} {φ : Formula (n + 1)} {Γ Δ : List (Formula n)} :
      S12Proves (.le (.var 0) b.weaken :: φ :: Γ.map Formula.weaken) (Δ.map Formula.weaken) →
      S12Proves (.bExists b φ :: Γ) Δ
  /-- Bounded existential right. -/
  | bExistsR {n : ℕ} {b t : PVTerm n} {φ : Formula (n + 1)} {Γ Δ : List (Formula n)} :
      S12Proves Γ (.le t b :: Δ) → S12Proves Γ (φ.subst0 t :: Δ) →
      S12Proves Γ (.bExists b φ :: Δ)
  /-- Sharply bounded existential left. -/
  | sbExistsL {n : ℕ} {b : PVTerm n} {φ : Formula (n + 1)} {Γ Δ : List (Formula n)} :
      S12Proves (.le (.var 0) b.weaken.bitlen :: φ :: Γ.map Formula.weaken)
        (Δ.map Formula.weaken) →
      S12Proves (.sbExists b φ :: Γ) Δ
  /-- Sharply bounded existential right. -/
  | sbExistsR {n : ℕ} {b t : PVTerm n} {φ : Formula (n + 1)} {Γ Δ : List (Formula n)} :
      S12Proves Γ (.le t b.bitlen :: Δ) → S12Proves Γ (φ.subst0 t :: Δ) →
      S12Proves Γ (.sbExists b φ :: Δ)
  /-- Sharply bounded universal left. -/
  | sbForallL {n : ℕ} {b t : PVTerm n} {φ : Formula (n + 1)} {Γ Δ : List (Formula n)} :
      S12Proves Γ (.le t b.bitlen :: Δ) → S12Proves (φ.subst0 t :: Γ) Δ →
      S12Proves (.sbForall b φ :: Γ) Δ
  /-- Sharply bounded universal right for `φ ∈ Σ^b_1`. -/
  | sbForallR {n : ℕ} {b : PVTerm n} {φ : Formula (n + 1)} {Γ Δ : List (Formula n)} :
      IsSigmaB 1 φ →
      S12Proves (.le (.var 0) b.weaken.bitlen :: Γ.map Formula.weaken)
        (φ :: Δ.map Formula.weaken) →
      S12Proves Γ (.sbForall b φ :: Δ)
  /-- Cut rule. -/
  | cut {n : ℕ} {φ : Formula n} {Γ Δ : List (Formula n)} :
      S12Proves Γ (φ :: Δ) → S12Proves (φ :: Γ) Δ → S12Proves Γ Δ
  /-- Polynomial induction on binary notation (`Σ^b_1`-PIND):
  from `Γ ⊢ A[0/0], Δ` and `A[⌊v₀/2⌋/0], Γ↑ ⊢ A, Δ↑`, derive `Γ ⊢ A[t/0], Δ`. -/
  | pind {n : ℕ} {Γ Δ : List (Formula n)} (A : Formula (n + 1)) (t : PVTerm n) :
      IsSigmaB 1 A → (∀ ψ ∈ Δ, IsSigmaB 1 ψ) →
      S12Proves Γ (A.subst0 .zero :: Δ) →
      S12Proves (A.subst (Fin.cons (.div2 (.var 0)) (fun i => .var i.succ)) ::
        Γ.map Formula.weaken) (A :: Δ.map Formula.weaken) →
      S12Proves Γ (A.subst0 t :: Δ)

namespace S12Proves

/-! ### Soundness of `S^1_2(PV)` -/

/-- Every derivation in `S^1_2(PV)` is sound in the standard model `ℕ`. -/
theorem sound {n : ℕ} {Γ Δ : List (Formula n)} (h : S12Proves Γ Δ) :
    ∀ env : Fin n → ℕ, (∀ φ ∈ Γ, φ.Holds env) → ∃ ψ ∈ Δ, ψ.Holds env := by
  induction h with
  | ax φ =>
    intro env hΓ
    exact ⟨φ, List.mem_cons_self .., hΓ φ (List.mem_cons_self ..)⟩
  | pvEq hpv =>
    intro env _
    exact ⟨_, List.mem_cons_self .., hpv.sound env fun _ hm => (List.not_mem_nil hm).elim⟩
  | eqRefl t => intro env _; exact ⟨_, List.mem_cons_self .., rfl⟩
  | eqSubst φ s t =>
    intro env hΓ
    have heq : s.eval env = t.eval env := hΓ _ (List.mem_cons_self ..)
    have hφ : (φ.subst0 s).Holds env :=
      hΓ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rw [Formula.holds_subst0, heq] at hφ
    exact ⟨_, List.mem_cons_self .., (Formula.holds_subst0 t φ env).mpr hφ⟩
  | leRefl _ => intro _ _; exact ⟨_, List.mem_cons_self .., le_rfl⟩
  | leTrans r s t =>
    intro env hΓ
    have h1 : r.eval env ≤ s.eval env := hΓ _ (List.mem_cons_self ..)
    have h2 : s.eval env ≤ t.eval env := hΓ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact ⟨_, List.mem_cons_self .., h1.trans h2⟩
  | leAntisymm s t =>
    intro env hΓ
    have h1 : s.eval env ≤ t.eval env := hΓ _ (List.mem_cons_self ..)
    have h2 : t.eval env ≤ s.eval env := hΓ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact ⟨_, List.mem_cons_self .., le_antisymm h1 h2⟩
  | zeroLe _ => intro _ _; exact ⟨_, List.mem_cons_self .., Nat.zero_le _⟩
  | leTotal s t =>
    intro env _
    rcases le_total (s.eval env) (t.eval env) with h1 | h2
    · exact ⟨_, List.mem_cons_self .., h1⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), h2⟩
  | leZeroEq t =>
    intro env hΓ
    have h1 : t.eval env ≤ 0 := hΓ _ (List.mem_cons_self ..)
    exact ⟨_, List.mem_cons_self .., Nat.eq_zero_of_le_zero h1⟩
  | div2Le t =>
    intro env _
    exact ⟨_, List.mem_cons_self .., by simp [Formula.Holds]; omega⟩
  | div2ZeroCases t =>
    intro env hΓ
    have h1 : t.eval env / 2 = 0 := by simpa [Formula.Holds] using hΓ _ (List.mem_cons_self ..)
    by_cases ht : t.eval env = 0
    · exact ⟨_, List.mem_cons_self .., by simpa [Formula.Holds] using ht⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by simp [Formula.Holds]; omega⟩
  | s0LeOfLeDiv2 p t =>
    intro env hΓ
    have h1 : p.eval env ≤ t.eval env / 2 := by
      simpa [Formula.Holds] using hΓ _ (List.mem_cons_self ..)
    exact ⟨_, List.mem_cons_self .., by simp [Formula.Holds]; omega⟩
  | oneLeS0 p =>
    intro env hΓ
    have h1 : 1 ≤ p.eval env := by simpa [Formula.Holds] using hΓ _ (List.mem_cons_self ..)
    exact ⟨_, List.mem_cons_self .., by simp [Formula.Holds]; omega⟩
  | lePredS0Step p t =>
    intro env hΓ
    have h1 : 1 ≤ p.eval env := by simpa [Formula.Holds] using hΓ _ (List.mem_cons_self ..)
    have h2 : t.eval env / 2 ≤ 2 * p.eval env - 1 := by
      simpa [Formula.Holds] using hΓ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact ⟨_, List.mem_cons_self .., by simp [Formula.Holds]; omega⟩
  | oneLePredS0One =>
    intro _ _
    exact ⟨_, List.mem_cons_self .., by simp [Formula.Holds]⟩
  | weakL _ _ ih =>
    intro env hΓ
    exact ih env fun ψ hm => hΓ ψ (List.mem_cons_of_mem _ hm)
  | weakR _ _ ih =>
    intro env hΓ
    obtain ⟨ψ, hm, hψ⟩ := ih env hΓ
    exact ⟨ψ, List.mem_cons_of_mem _ hm, hψ⟩
  | contrL _ ih =>
    intro env hΓ
    refine ih env fun ψ hm => ?_
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact hΓ _ (List.mem_cons_self ..)
    · exact hΓ _ hm'
  | contrR _ ih =>
    intro env hΓ
    obtain ⟨ψ, hm, hψ⟩ := ih env hΓ
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact ⟨_, List.mem_cons_self .., hψ⟩
    · exact ⟨ψ, hm', hψ⟩
  | exchL _ ih =>
    intro env hΓ
    refine ih env fun ψ hm => ?_
    rcases List.mem_cons.mp hm with rfl | hm1
    · exact hΓ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · rcases List.mem_cons.mp hm1 with rfl | hm2
      · exact hΓ _ (List.mem_cons_self ..)
      · exact hΓ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm2))
  | exchR _ ih =>
    intro env hΓ
    obtain ⟨ψ, hm, hψ⟩ := ih env hΓ
    rcases List.mem_cons.mp hm with rfl | hm1
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hψ⟩
    · rcases List.mem_cons.mp hm1 with rfl | hm2
      · exact ⟨_, List.mem_cons_self .., hψ⟩
      · exact ⟨ψ, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm2), hψ⟩
  | botL =>
    intro env hΓ
    exact (hΓ .bot (List.mem_cons_self ..)).elim
  | andL _ ih =>
    intro env hΓ
    have hand := hΓ _ (List.mem_cons_self ..)
    refine ih env fun χ hm => ?_
    rcases List.mem_cons.mp hm with rfl | hm1
    · exact hand.1
    · rcases List.mem_cons.mp hm1 with rfl | hm2
      · exact hand.2
      · exact hΓ _ (List.mem_cons_of_mem _ hm2)
  | andR _ _ ih1 ih2 =>
    intro env hΓ
    obtain ⟨χ1, hm1, hχ1⟩ := ih1 env hΓ
    rcases List.mem_cons.mp hm1 with rfl | hm1'
    · obtain ⟨χ2, hm2, hχ2⟩ := ih2 env hΓ
      rcases List.mem_cons.mp hm2 with rfl | hm2'
      · exact ⟨_, List.mem_cons_self .., ⟨hχ1, hχ2⟩⟩
      · exact ⟨χ2, List.mem_cons_of_mem _ hm2', hχ2⟩
    · exact ⟨χ1, List.mem_cons_of_mem _ hm1', hχ1⟩
  | orL _ _ ih1 ih2 =>
    intro env hΓ
    have hor := hΓ _ (List.mem_cons_self ..)
    rcases hor with h1 | h2
    · refine ih1 env fun χ hm => ?_
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact h1
      · exact hΓ _ (List.mem_cons_of_mem _ hm')
    · refine ih2 env fun χ hm => ?_
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact h2
      · exact hΓ _ (List.mem_cons_of_mem _ hm')
  | orR1 _ ih =>
    intro env hΓ
    obtain ⟨χ, hm, hχ⟩ := ih env hΓ
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact ⟨_, List.mem_cons_self .., Or.inl hχ⟩
    · exact ⟨χ, List.mem_cons_of_mem _ hm', hχ⟩
  | orR2 _ ih =>
    intro env hΓ
    obtain ⟨χ, hm, hχ⟩ := ih env hΓ
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact ⟨_, List.mem_cons_self .., Or.inr hχ⟩
    · exact ⟨χ, List.mem_cons_of_mem _ hm', hχ⟩
  | impL _ _ ih1 ih2 =>
    intro env hΓ
    have himp := hΓ _ (List.mem_cons_self ..)
    obtain ⟨χ, hm, hχ⟩ := ih1 env fun ξ hξ => hΓ ξ (List.mem_cons_of_mem _ hξ)
    rcases List.mem_cons.mp hm with rfl | hm'
    · refine ih2 env fun ξ hξ => ?_
      rcases List.mem_cons.mp hξ with rfl | hξ'
      · exact himp hχ
      · exact hΓ ξ (List.mem_cons_of_mem _ hξ')
    · exact ⟨χ, hm', hχ⟩
  | @impR n φ ψ Γ Δ _ _ ih =>
    intro env hΓ
    by_cases hφ : φ.Holds env
    · obtain ⟨χ, hm, hχ⟩ := ih env fun ξ hξ => by
        rcases List.mem_cons.mp hξ with rfl | hξ'
        · exact hφ
        · exact hΓ ξ hξ'
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact ⟨_, List.mem_cons_self .., fun _ => hχ⟩
      · exact ⟨χ, List.mem_cons_of_mem _ hm', hχ⟩
    · exact ⟨_, List.mem_cons_self .., fun hp => absurd hp hφ⟩
  | bExistsL _ ih =>
    intro env hΓ
    obtain ⟨y, hy, hφ⟩ := hΓ _ (List.mem_cons_self ..)
    obtain ⟨χ, hm, hχ⟩ := ih (Fin.cons y env) fun ξ hξ => by
      rcases List.mem_cons.mp hξ with rfl | h1
      · simpa [Formula.Holds] using hy
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hφ
        · rcases List.mem_map.mp h2 with ⟨ξ₀, hξ₀, rfl⟩
          exact (Formula.holds_weaken y env ξ₀).mpr (hΓ ξ₀ (List.mem_cons_of_mem _ hξ₀))
    rcases List.mem_map.mp hm with ⟨χ₀, hχ₀, rfl⟩
    exact ⟨χ₀, hχ₀, (Formula.holds_weaken y env χ₀).mp hχ⟩
  | bExistsR _ _ ih1 ih2 =>
    intro env hΓ
    obtain ⟨χ1, hm1, hχ1⟩ := ih1 env hΓ
    rcases List.mem_cons.mp hm1 with rfl | hm1'
    · obtain ⟨χ2, hm2, hχ2⟩ := ih2 env hΓ
      rcases List.mem_cons.mp hm2 with rfl | hm2'
      · exact ⟨_, List.mem_cons_self .., ⟨_, hχ1, (Formula.holds_subst0 _ _ env).mp hχ2⟩⟩
      · exact ⟨χ2, List.mem_cons_of_mem _ hm2', hχ2⟩
    · exact ⟨χ1, List.mem_cons_of_mem _ hm1', hχ1⟩
  | sbExistsL _ ih =>
    intro env hΓ
    obtain ⟨y, hy, hφ⟩ := hΓ _ (List.mem_cons_self ..)
    obtain ⟨χ, hm, hχ⟩ := ih (Fin.cons y env) fun ξ hξ => by
      rcases List.mem_cons.mp hξ with rfl | h1
      · simpa [Formula.Holds] using hy
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hφ
        · rcases List.mem_map.mp h2 with ⟨ξ₀, hξ₀, rfl⟩
          exact (Formula.holds_weaken y env ξ₀).mpr (hΓ ξ₀ (List.mem_cons_of_mem _ hξ₀))
    rcases List.mem_map.mp hm with ⟨χ₀, hχ₀, rfl⟩
    exact ⟨χ₀, hχ₀, (Formula.holds_weaken y env χ₀).mp hχ⟩
  | sbExistsR _ _ ih1 ih2 =>
    intro env hΓ
    obtain ⟨χ1, hm1, hχ1⟩ := ih1 env hΓ
    rcases List.mem_cons.mp hm1 with rfl | hm1'
    · obtain ⟨χ2, hm2, hχ2⟩ := ih2 env hΓ
      rcases List.mem_cons.mp hm2 with rfl | hm2'
      · exact ⟨_, List.mem_cons_self ..,
          ⟨_, by simpa [Formula.Holds] using hχ1, (Formula.holds_subst0 _ _ env).mp hχ2⟩⟩
      · exact ⟨χ2, List.mem_cons_of_mem _ hm2', hχ2⟩
    · exact ⟨χ1, List.mem_cons_of_mem _ hm1', hχ1⟩
  | sbForallL _ _ ih1 ih2 =>
    intro env hΓ
    have hall := hΓ _ (List.mem_cons_self ..)
    obtain ⟨χ, hm, hχ⟩ := ih1 env fun ξ hξ => hΓ ξ (List.mem_cons_of_mem _ hξ)
    rcases List.mem_cons.mp hm with rfl | hm'
    · refine ih2 env fun ξ hξ => ?_
      rcases List.mem_cons.mp hξ with rfl | hξ'
      · exact (Formula.holds_subst0 _ _ env).mpr (hall _ (by simpa [Formula.Holds] using hχ))
      · exact hΓ ξ (List.mem_cons_of_mem _ hξ')
    · exact ⟨χ, hm', hχ⟩
  | @sbForallR n b φ Γ Δ _ _ ih =>
    intro env hΓ
    by_cases hall : ∀ y ≤ (b.eval env).size, φ.Holds (Fin.cons y env)
    · exact ⟨_, List.mem_cons_self .., hall⟩
    · push Not at hall
      rcases hall with ⟨y, hy, hnot⟩
      obtain ⟨χ, hm, hχ⟩ := ih (Fin.cons y env) fun ξ hξ => by
        rcases List.mem_cons.mp hξ with rfl | h1
        · simpa [Formula.Holds] using hy
        · rcases List.mem_map.mp h1 with ⟨ξ₀, hξ₀, rfl⟩
          exact (Formula.holds_weaken y env ξ₀).mpr (hΓ ξ₀ hξ₀)
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact absurd hχ hnot
      · rcases List.mem_map.mp hm' with ⟨χ₀, hχ₀, rfl⟩
        exact ⟨χ₀, List.mem_cons_of_mem _ hχ₀, (Formula.holds_weaken y env χ₀).mp hχ⟩
  | cut _ _ ih1 ih2 =>
    intro env hΓ
    obtain ⟨χ, hm, hχ⟩ := ih1 env hΓ
    rcases List.mem_cons.mp hm with rfl | hm'
    · refine ih2 env fun ξ hξ => ?_
      rcases List.mem_cons.mp hξ with rfl | hξ'
      · exact hχ
      · exact hΓ ξ hξ'
    · exact ⟨χ, hm', hχ⟩
  | @pind n Γ Δ A t _ _ _ _ ih0 ihStep =>
    intro env hΓ
    have haux : ∀ y : ℕ, A.Holds (Fin.cons y env) ∨ ∃ ψ ∈ Δ, ψ.Holds env := by
      intro y
      induction y using Nat.strong_induction_on with
      | _ y ih =>
        by_cases hy : y = 0
        · subst hy
          obtain ⟨χ, hm, hχ⟩ := ih0 env hΓ
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact Or.inl ((Formula.holds_subst0 .zero A env).mp hχ)
          · exact Or.inr ⟨χ, hm', hχ⟩
        · rcases ih (y / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hy) (by omega)) with hA | hΔ
          · obtain ⟨χ, hm, hχ⟩ := ihStep (Fin.cons y env) fun ξ hξ => by
              rcases List.mem_cons.mp hξ with rfl | h1
              · rw [Formula.holds_subst]
                have harg : (fun i : Fin (n + 1) => PVTerm.eval (Fin.cons y env)
                    ((Fin.cons (PVTerm.div2 (.var 0)) (fun j => PVTerm.var j.succ) :
                      Fin (n + 1) → PVTerm (n + 1)) i)) = Fin.cons (y / 2) env := by
                  funext i; refine Fin.cases (by simp) (fun _ => rfl) i
                rwa [harg]
              · rcases List.mem_map.mp h1 with ⟨ξ₀, hξ₀, rfl⟩
                exact (Formula.holds_weaken y env ξ₀).mpr (hΓ ξ₀ hξ₀)
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact Or.inl hχ
            · rcases List.mem_map.mp hm' with ⟨χ₀, hχ₀, rfl⟩
              exact Or.inr ⟨χ₀, hχ₀, (Formula.holds_weaken y env χ₀).mp hχ⟩
          · exact Or.inr hΔ
    rcases haux (t.eval env) with hA | ⟨ψ, hm, hψ⟩
    · exact ⟨_, List.mem_cons_self .., (Formula.holds_subst0 t A env).mpr hA⟩
    · exact ⟨ψ, List.mem_cons_of_mem _ hm, hψ⟩

/-! ### Buss's Witnessing Theorem for `S^1_2(PV)` -/

private lemma fin_cons_one'' {α : Type*} {n : ℕ} (a : α) (v : Fin (n + 1) → α) :
    (Fin.cons a v : Fin (n + 2) → α) 1 = v 0 := rfl

private lemma fin_cons_two'' {α : Type*} {n : ℕ} (a : α) (v : Fin (n + 2) → α) :
    (Fin.cons a v : Fin (n + 3) → α) 2 = v 1 := rfl

/-- **Buss's Witnessing Theorem for `S^1_2(PV)`**:
from any derivation `S12Proves Γ Δ`, there exists a syntactic `PVFunc (n + 1)` witness
transformer `f` mapping any witness `w` for `Γ` and parameters `env` to a witness `f(w, env)`
for `Δ`. -/
theorem buss_witnessing {n : ℕ} {Γ Δ : List (Formula n)} (h : S12Proves Γ Δ) :
    ∃ f : PVFunc (n + 1), ∀ (w : ℕ) (env : Fin n → ℕ),
      WitnessAll Γ w env → WitnessAny Δ (f.eval (Fin.cons w env)) env := by
  induction h with
  | @ax n φ =>
    have hc : Cobham (fun v : Fin (n + 1) → ℕ => 2 * unpairLeft (v 0)) :=
      Cobham.s0' (Cobham.unpairLeft' (Cobham.proj 0))
    refine ⟨PVFunc.ofCobham hc, fun w env hΓ => ?_⟩
    simp only [PVFunc.eval_ofCobham, Fin.cons_zero, WitnessAny]
    refine Or.inl ⟨by omega, ?_⟩
    rw [Nat.mul_div_right _ (by omega)]
    exact hΓ.1
  | pvEq hpv =>
    refine ⟨.zero, fun _ env _ => ?_⟩
    refine Or.inl ⟨rfl, ?_⟩
    exact hpv.sound env fun _ hm => (List.not_mem_nil hm).elim
  | eqRefl t =>
    exact ⟨.zero, fun _ _ _ => Or.inl ⟨rfl, rfl⟩⟩
  | @eqSubst n φ s t =>
    have hc : Cobham (fun v : Fin (n + 1) → ℕ => 2 * unpairLeft (unpairRight (v 0))) :=
      Cobham.s0' (Cobham.unpairLeft' (Cobham.unpairRight' (Cobham.proj 0)))
    refine ⟨PVFunc.ofCobham hc, fun w env hΓ => ?_⟩
    simp only [PVFunc.eval_ofCobham, Fin.cons_zero, WitnessAny]
    refine Or.inl ⟨by omega, ?_⟩
    rw [Nat.mul_div_right _ (by omega)]
    have heq : s.eval env = t.eval env := hΓ.1
    have hφ : Witness (φ.subst0 s) (unpairLeft (unpairRight w)) env := hΓ.2.1
    rw [witness_subst0, heq] at hφ
    exact (witness_subst0 φ t _ env).mpr hφ
  | leRefl _ => exact ⟨.zero, fun _ _ _ => Or.inl ⟨rfl, le_rfl⟩⟩
  | leTrans _ _ _ => exact ⟨.zero, fun _ _ hΓ => Or.inl ⟨rfl, hΓ.1.trans hΓ.2.1⟩⟩
  | leAntisymm _ _ => exact ⟨.zero, fun _ _ hΓ => Or.inl ⟨rfl, le_antisymm hΓ.1 hΓ.2.1⟩⟩
  | zeroLe _ => exact ⟨.zero, fun _ _ _ => Or.inl ⟨rfl, Nat.zero_le _⟩⟩
  | @leTotal n s t =>
    have hc : Cobham (fun v : Fin (n + 1) → ℕ =>
        if s.eval (Fin.tail v) ≤ t.eval (Fin.tail v) then 0 else 1) :=
      Cobham.iteLe
        (Cobham.reindex (s.toFunc.cobham.of_eq fun e => PVTerm.eval_toFunc s e) Fin.succ)
        (Cobham.reindex (t.toFunc.cobham.of_eq fun e => PVTerm.eval_toFunc t e) Fin.succ)
        Cobham.zero (Cobham.const 1)
    refine ⟨PVFunc.ofCobham hc, fun _ env _ => ?_⟩
    simp only [PVFunc.eval_ofCobham, Fin.tail_cons, WitnessAny]
    by_cases hle : s.eval env ≤ t.eval env
    · simp [hle, Witness]
    · simp only [hle, ↓reduceIte]
      refine Or.inr ⟨trivial, Or.inl ⟨trivial, ?_⟩⟩
      dsimp [Witness]; omega
  | leZeroEq _ =>
    exact ⟨.zero, fun _ _ hΓ => Or.inl ⟨rfl, Nat.eq_zero_of_le_zero hΓ.1⟩⟩
  | div2Le _ =>
    exact ⟨.zero, fun _ _ _ => Or.inl ⟨rfl, by simp [Witness]; omega⟩⟩
  | @div2ZeroCases n t =>
    have hc : Cobham (fun v : Fin (n + 1) → ℕ => if t.eval (Fin.tail v) = 0 then 0 else 1) :=
      Cobham.cond'
        (Cobham.reindex (t.toFunc.cobham.of_eq fun e => PVTerm.eval_toFunc t e) Fin.succ)
        Cobham.zero (Cobham.const 1)
    refine ⟨PVFunc.ofCobham hc, fun _ env hΓ => ?_⟩
    have hdiv : t.eval env / 2 = 0 := by simpa [Witness] using hΓ.1
    simp only [PVFunc.eval_ofCobham, Fin.tail_cons, WitnessAny]
    by_cases ht : t.eval env = 0
    · simp [ht, Witness]
    · simp only [ht, ↓reduceIte]
      refine Or.inr ⟨trivial, Or.inl ⟨trivial, ?_⟩⟩
      simp [Witness]; omega
  | s0LeOfLeDiv2 p t =>
    refine ⟨.zero, fun _ env hΓ => Or.inl ⟨rfl, ?_⟩⟩
    have h1 : p.eval env ≤ t.eval env / 2 := by simpa [Witness] using hΓ.1
    simp [Witness]; omega
  | oneLeS0 p =>
    refine ⟨.zero, fun _ env hΓ => Or.inl ⟨rfl, ?_⟩⟩
    have h1 : 1 ≤ p.eval env := by simpa [Witness] using hΓ.1
    simp [Witness]; omega
  | lePredS0Step p t =>
    refine ⟨.zero, fun _ env hΓ => Or.inl ⟨rfl, ?_⟩⟩
    have h1 : 1 ≤ p.eval env := by simpa [Witness] using hΓ.1
    have h2 : t.eval env / 2 ≤ 2 * p.eval env - 1 := by simpa [Witness] using hΓ.2.1
    simp [Witness]; omega
  | oneLePredS0One =>
    exact ⟨.zero, fun _ _ _ => Or.inl ⟨rfl, by simp [Witness]⟩⟩
  | @weakL n _ _ _ _ ih =>
    rcases ih with ⟨f, hf⟩
    let args : Fin (n + 1) → (Fin (n + 1) → ℕ) → ℕ :=
      Fin.cases (fun v => unpairRight (v 0)) (fun j v => v j.succ)
    have hargs : ∀ j, Cobham (args j) := fun j =>
      Fin.cases (Cobham.unpairRight' (Cobham.proj 0)) (fun j' => Cobham.proj j'.succ) j
    have hc : Cobham (fun v : Fin (n + 1) → ℕ =>
        f.eval (Fin.cons (unpairRight (v 0)) (Fin.tail v))) := by
      refine (Cobham.comp f.cobham hargs).of_eq fun v => ?_
      congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
    refine ⟨PVFunc.ofCobham hc, fun w env hΓ => ?_⟩
    simpa [PVFunc.eval_ofCobham] using hf (unpairRight w) env hΓ.2
  | weakR _ _ ih =>
    rcases ih with ⟨f, hf⟩
    have hc : Cobham (fun v => 2 * f.eval v + 1) := Cobham.s1' f.cobham
    refine ⟨PVFunc.ofCobham hc, fun w env hΓ => ?_⟩
    simp only [PVFunc.eval_ofCobham, WitnessAny]
    refine Or.inr ⟨by omega, ?_⟩
    rw [show (2 * f.eval (Fin.cons w env) + 1) / 2 = f.eval (Fin.cons w env) by omega]
    exact hf w env hΓ
  | @contrL n _ _ _ _ ih =>
    rcases ih with ⟨f, hf⟩
    let args : Fin (n + 1) → (Fin (n + 1) → ℕ) → ℕ :=
      Fin.cases (fun v => interleave (unpairLeft (v 0)) (v 0)) (fun j v => v j.succ)
    have hargs : ∀ j, Cobham (args j) := fun j =>
      Fin.cases (Cobham.interleave' (Cobham.unpairLeft' (Cobham.proj 0)) (Cobham.proj 0))
        (fun j' => Cobham.proj j'.succ) j
    have hc : Cobham (fun v : Fin (n + 1) → ℕ =>
        f.eval (Fin.cons (interleave (unpairLeft (v 0)) (v 0)) (Fin.tail v))) := by
      refine (Cobham.comp f.cobham hargs).of_eq fun v => ?_
      congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
    refine ⟨PVFunc.ofCobham hc, fun w env hΓ => ?_⟩
    simp only [PVFunc.eval_ofCobham, Fin.cons_zero, Fin.tail_cons]
    exact hf (interleave (unpairLeft w) w) env ⟨by simpa using hΓ.1, by simpa using hΓ⟩
  | contrR _ ih =>
    rcases ih with ⟨f, hf⟩
    have hc : Cobham (fun v =>
        let r := f.eval v
        if r % 2 = 0 then r else r / 2) :=
      Cobham.cond' (Cobham.mod2' f.cobham) f.cobham (Cobham.div2' f.cobham)
    refine ⟨PVFunc.ofCobham hc, fun w env hΓ => ?_⟩
    simp only [PVFunc.eval_ofCobham]
    have hr := hf w env hΓ
    rcases hr with ⟨hm, hφ⟩ | ⟨hm, hr'⟩
    · simp only [hm, ↓reduceIte]
      exact Or.inl ⟨hm, hφ⟩
    · have hne : f.eval (Fin.cons w env) % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      exact hr'
  | @exchL n _ _ _ _ _ ih =>
    rcases ih with ⟨f, hf⟩
    let swap : (Fin (n + 1) → ℕ) → ℕ := fun v =>
      let w0 := unpairLeft (v 0)
      let w1 := unpairLeft (unpairRight (v 0))
      let rest := unpairRight (unpairRight (v 0))
      interleave w1 (interleave w0 rest)
    have hswap : Cobham swap :=
      Cobham.interleave' (Cobham.unpairLeft' (Cobham.unpairRight' (Cobham.proj 0)))
        (Cobham.interleave' (Cobham.unpairLeft' (Cobham.proj 0))
          (Cobham.unpairRight' (Cobham.unpairRight' (Cobham.proj 0))))
    let args : Fin (n + 1) → (Fin (n + 1) → ℕ) → ℕ :=
      Fin.cases swap (fun j v => v j.succ)
    have hargs : ∀ j, Cobham (args j) := fun j =>
      Fin.cases hswap (fun j' => Cobham.proj j'.succ) j
    have hc : Cobham (fun v : Fin (n + 1) → ℕ => f.eval (Fin.cons (swap v) (Fin.tail v))) := by
      refine (Cobham.comp f.cobham hargs).of_eq fun v => ?_
      congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
    refine ⟨PVFunc.ofCobham hc, fun w env hΓ => ?_⟩
    simp only [PVFunc.eval_ofCobham, Fin.tail_cons, swap, Fin.cons_zero]
    exact hf _ env ⟨by simpa using hΓ.2.1, ⟨by simpa using hΓ.1, by simpa using hΓ.2.2⟩⟩
  | exchR _ ih =>
    rcases ih with ⟨f, hf⟩
    have hc : Cobham (fun v =>
        let r := f.eval v
        if r % 2 = 0 then 2 * r + 1
        else if (r / 2) % 2 = 0 then r / 2
        else r) :=
      Cobham.cond' (Cobham.mod2' f.cobham) (Cobham.s1' f.cobham)
        (Cobham.cond' (Cobham.mod2' (Cobham.div2' f.cobham)) (Cobham.div2' f.cobham) f.cobham)
    refine ⟨PVFunc.ofCobham hc, fun w env hΓ => ?_⟩
    simp only [PVFunc.eval_ofCobham]
    rcases hf w env hΓ with ⟨hm, hφ⟩ | ⟨hm, hrest⟩
    · simp only [hm, ↓reduceIte]
      refine Or.inr ⟨by omega, Or.inl ⟨?_, ?_⟩⟩
      · rw [show (2 * f.eval (Fin.cons w env) + 1) / 2 = f.eval (Fin.cons w env) by omega]
        exact hm
      · rw [show (2 * f.eval (Fin.cons w env) + 1) / 2 = f.eval (Fin.cons w env) by omega]
        exact hφ
    · have hne : f.eval (Fin.cons w env) % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      rcases hrest with ⟨hm2, hψ⟩ | ⟨hm2, hΔ⟩
      · simp only [hm2, ↓reduceIte]
        exact Or.inl ⟨hm2, hψ⟩
      · have hne2 : (f.eval (Fin.cons w env) / 2) % 2 ≠ 0 := by omega
        simp only [hne2, ↓reduceIte]
        exact Or.inr ⟨hm, Or.inr ⟨hm2, hΔ⟩⟩
  | botL =>
    exact ⟨.zero, fun _ _ hΓ => hΓ.1.elim⟩
  | @andL n _ _ _ _ _ ih =>
    rcases ih with ⟨f, hf⟩
    let split : (Fin (n + 1) → ℕ) → ℕ := fun v =>
      let w0 := unpairLeft (v 0)
      interleave (unpairLeft w0) (interleave (unpairRight w0) (unpairRight (v 0)))
    have hsplit : Cobham split :=
      Cobham.interleave' (Cobham.unpairLeft' (Cobham.unpairLeft' (Cobham.proj 0)))
        (Cobham.interleave' (Cobham.unpairRight' (Cobham.unpairLeft' (Cobham.proj 0)))
          (Cobham.unpairRight' (Cobham.proj 0)))
    let args : Fin (n + 1) → (Fin (n + 1) → ℕ) → ℕ := Fin.cases split (fun j v => v j.succ)
    have hargs : ∀ j, Cobham (args j) := fun j =>
      Fin.cases hsplit (fun j' => Cobham.proj j'.succ) j
    have hc : Cobham (fun v : Fin (n + 1) → ℕ => f.eval (Fin.cons (split v) (Fin.tail v))) := by
      refine (Cobham.comp f.cobham hargs).of_eq fun v => ?_
      congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
    refine ⟨PVFunc.ofCobham hc, fun w env hΓ => ?_⟩
    simp only [PVFunc.eval_ofCobham, Fin.tail_cons, split, Fin.cons_zero]
    exact hf _ env ⟨by simpa using hΓ.1.1, ⟨by simpa using hΓ.1.2, by simpa using hΓ.2⟩⟩
  | andR _ _ ih1 ih2 =>
    rcases ih1 with ⟨f1, hf1⟩
    rcases ih2 with ⟨f2, hf2⟩
    have hc : Cobham (fun v =>
        let r1 := f1.eval v
        let r2 := f2.eval v
        if r1 % 2 = 0 then
          if r2 % 2 = 0 then 2 * interleave (r1 / 2) (r2 / 2) else r2
        else r1) :=
      Cobham.cond' (Cobham.mod2' f1.cobham)
        (Cobham.cond' (Cobham.mod2' f2.cobham)
          (Cobham.s0' (Cobham.interleave' (Cobham.div2' f1.cobham) (Cobham.div2' f2.cobham)))
          f2.cobham)
        f1.cobham
    refine ⟨PVFunc.ofCobham hc, fun w env hΓ => ?_⟩
    simp only [PVFunc.eval_ofCobham]
    rcases hf1 w env hΓ with ⟨hm1, hφ⟩ | ⟨hm1, hΔ⟩
    · simp only [hm1, ↓reduceIte]
      rcases hf2 w env hΓ with ⟨hm2, hψ⟩ | ⟨hm2, hΔ⟩
      · simp only [hm2, ↓reduceIte]
        refine Or.inl ⟨by omega, ?_⟩
        rw [Nat.mul_div_right _ (by omega)]
        simpa [Witness] using ⟨hφ, hψ⟩
      · have hne2 : f2.eval (Fin.cons w env) % 2 ≠ 0 := by omega
        simp only [hne2, ↓reduceIte]
        exact Or.inr ⟨hm2, hΔ⟩
    · have hne1 : f1.eval (Fin.cons w env) % 2 ≠ 0 := by omega
      simp only [hne1, ↓reduceIte]
      exact Or.inr ⟨hm1, hΔ⟩
  | @orL n _ _ _ _ _ _ ih1 ih2 =>
    rcases ih1 with ⟨f1, hf1⟩
    rcases ih2 with ⟨f2, hf2⟩
    let arg : Fin (n + 1) → (Fin (n + 1) → ℕ) → ℕ :=
      Fin.cases (fun v => interleave (unpairLeft (v 0) / 2) (unpairRight (v 0)))
        (fun j v => v j.succ)
    have harg : ∀ j, Cobham (arg j) := fun j =>
      Fin.cases (Cobham.interleave' (Cobham.div2' (Cobham.unpairLeft' (Cobham.proj 0)))
        (Cobham.unpairRight' (Cobham.proj 0))) (fun j' => Cobham.proj j'.succ) j
    have hf1' : Cobham (fun v : Fin (n + 1) → ℕ =>
        f1.eval (Fin.cons (interleave (unpairLeft (v 0) / 2) (unpairRight (v 0)))
          (Fin.tail v))) := by
      refine (Cobham.comp f1.cobham harg).of_eq fun v => ?_
      congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
    have hf2' : Cobham (fun v : Fin (n + 1) → ℕ =>
        f2.eval (Fin.cons (interleave (unpairLeft (v 0) / 2) (unpairRight (v 0)))
          (Fin.tail v))) := by
      refine (Cobham.comp f2.cobham harg).of_eq fun v => ?_
      congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
    have hc : Cobham (fun v : Fin (n + 1) → ℕ =>
        if unpairLeft (v 0) % 2 = 0 then
          f1.eval (Fin.cons (interleave (unpairLeft (v 0) / 2) (unpairRight (v 0))) (Fin.tail v))
        else
          f2.eval (Fin.cons (interleave (unpairLeft (v 0) / 2) (unpairRight (v 0)))
            (Fin.tail v))) :=
      Cobham.cond' (Cobham.mod2' (Cobham.unpairLeft' (Cobham.proj 0))) hf1' hf2'
    refine ⟨PVFunc.ofCobham hc, fun w env hΓ => ?_⟩
    simp only [PVFunc.eval_ofCobham, Fin.cons_zero, Fin.tail_cons]
    rcases hΓ.1 with ⟨hm, hφ⟩ | ⟨hm, hψ⟩
    · simp only [hm, ↓reduceIte]
      exact hf1 _ env ⟨by simpa using hφ, by simpa using hΓ.2⟩
    · have hne : unpairLeft w % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      exact hf2 _ env ⟨by simpa using hψ, by simpa using hΓ.2⟩
  | orR1 _ ih =>
    rcases ih with ⟨f, hf⟩
    have hc : Cobham (fun v =>
        let r := f.eval v
        if r % 2 = 0 then 2 * r else r) :=
      Cobham.cond' (Cobham.mod2' f.cobham) (Cobham.s0' f.cobham) f.cobham
    refine ⟨PVFunc.ofCobham hc, fun w env hΓ => ?_⟩
    simp only [PVFunc.eval_ofCobham]
    rcases hf w env hΓ with ⟨hm, hφ⟩ | ⟨hm, hΔ⟩
    · simp only [hm, ↓reduceIte]
      refine Or.inl ⟨by omega, Or.inl ⟨?_, ?_⟩⟩
      · rw [Nat.mul_div_right _ (by omega)]; exact hm
      · rw [Nat.mul_div_right _ (by omega)]; exact hφ
    · have hne : f.eval (Fin.cons w env) % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      exact Or.inr ⟨hm, hΔ⟩
  | orR2 _ ih =>
    rcases ih with ⟨f, hf⟩
    have hc : Cobham (fun v =>
        let r := f.eval v
        if r % 2 = 0 then 2 * (2 * (r / 2) + 1) else r) :=
      Cobham.cond' (Cobham.mod2' f.cobham)
        (Cobham.s0' (Cobham.s1' (Cobham.div2' f.cobham))) f.cobham
    refine ⟨PVFunc.ofCobham hc, fun w env hΓ => ?_⟩
    simp only [PVFunc.eval_ofCobham]
    rcases hf w env hΓ with ⟨hm, hψ⟩ | ⟨hm, hΔ⟩
    · simp only [hm, ↓reduceIte]
      refine Or.inl ⟨by omega, Or.inr ⟨?_, ?_⟩⟩
      · rw [Nat.mul_div_right _ (by omega)]; omega
      · rw [Nat.mul_div_right _ (by omega),
          show (2 * (f.eval (Fin.cons w env) / 2) + 1) / 2 = f.eval (Fin.cons w env) / 2 by omega]
        exact hψ
    · have hne : f.eval (Fin.cons w env) % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      exact Or.inr ⟨hm, hΔ⟩
  | @impL n _ _ _ _ _ _ ih1 ih2 =>
    rcases ih1 with ⟨f1, hf1⟩
    rcases ih2 with ⟨f2, hf2⟩
    let arg1 : Fin (n + 1) → (Fin (n + 1) → ℕ) → ℕ :=
      Fin.cases (fun v => unpairRight (v 0)) (fun j v => v j.succ)
    have harg1 : ∀ j, Cobham (arg1 j) := fun j =>
      Fin.cases (Cobham.unpairRight' (Cobham.proj 0)) (fun j' => Cobham.proj j'.succ) j
    have hf1' : Cobham (fun v : Fin (n + 1) → ℕ =>
        f1.eval (Fin.cons (unpairRight (v 0)) (Fin.tail v))) := by
      refine (Cobham.comp f1.cobham harg1).of_eq fun v => ?_
      congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
    let arg2 : Fin (n + 1) → (Fin (n + 1) → ℕ) → ℕ :=
      Fin.cases (fun v => interleave (unpairLeft (v 0) / 2) (unpairRight (v 0)))
        (fun j v => v j.succ)
    have harg2 : ∀ j, Cobham (arg2 j) := fun j =>
      Fin.cases (Cobham.interleave' (Cobham.div2' (Cobham.unpairLeft' (Cobham.proj 0)))
        (Cobham.unpairRight' (Cobham.proj 0))) (fun j' => Cobham.proj j'.succ) j
    have hf2' : Cobham (fun v : Fin (n + 1) → ℕ =>
        f2.eval (Fin.cons (interleave (unpairLeft (v 0) / 2) (unpairRight (v 0)))
          (Fin.tail v))) := by
      refine (Cobham.comp f2.cobham harg2).of_eq fun v => ?_
      congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
    have hc : Cobham (fun v : Fin (n + 1) → ℕ =>
        if unpairLeft (v 0) % 2 = 0 then
          f1.eval (Fin.cons (unpairRight (v 0)) (Fin.tail v)) / 2
        else
          f2.eval (Fin.cons (interleave (unpairLeft (v 0) / 2) (unpairRight (v 0)))
            (Fin.tail v))) :=
      Cobham.cond' (Cobham.mod2' (Cobham.unpairLeft' (Cobham.proj 0)))
        (Cobham.div2' hf1') hf2'
    refine ⟨PVFunc.ofCobham hc, fun w env hΓ => ?_⟩
    simp only [PVFunc.eval_ofCobham, Fin.cons_zero, Fin.tail_cons]
    rcases hΓ.1 with ⟨hm, href⟩ | ⟨hm, hψ⟩
    · simp only [hm, ↓reduceIte]
      rcases hf1 (unpairRight w) env hΓ.2 with ⟨_, hφ⟩ | ⟨_, hΔ⟩
      · exact absurd hφ.holds href.not_holds
      · exact hΔ
    · have hne : unpairLeft w % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      exact hf2 _ env ⟨by simpa using hψ, by simpa using hΓ.2⟩
  | @impR n _ _ _ _ hφsb _ ih =>
    rcases hφsb.exists_pv_witness_refute with ⟨χ, wF, rF, hχ, hwF, hrF⟩
    rcases ih with ⟨f, hf⟩
    let argF : Fin (n + 1) → (Fin (n + 1) → ℕ) → ℕ :=
      Fin.cases (fun v => interleave (wF.eval (Fin.tail v)) (v 0)) (fun j v => v j.succ)
    have hargF : ∀ j, Cobham (argF j) := fun j =>
      Fin.cases (Cobham.interleave' (Cobham.reindex wF.cobham Fin.succ) (Cobham.proj 0))
        (fun j' => Cobham.proj j'.succ) j
    have hf' : Cobham (fun v : Fin (n + 1) → ℕ =>
        f.eval (Fin.cons (interleave (wF.eval (Fin.tail v)) (v 0)) (Fin.tail v))) := by
      refine (Cobham.comp f.cobham hargF).of_eq fun v => ?_
      congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
    have hc : Cobham (fun v : Fin (n + 1) → ℕ =>
        if χ.eval (Fin.tail v) = 0 then 2 * (2 * rF.eval (Fin.tail v))
        else
          let r := f.eval (Fin.cons (interleave (wF.eval (Fin.tail v)) (v 0)) (Fin.tail v))
          if r % 2 = 0 then 2 * (2 * (r / 2) + 1) else r) :=
      Cobham.cond' (Cobham.reindex χ.cobham Fin.succ)
        (Cobham.s0' (Cobham.s0' (Cobham.reindex rF.cobham Fin.succ)))
        (Cobham.cond' (Cobham.mod2' hf') (Cobham.s0' (Cobham.s1' (Cobham.div2' hf'))) hf')
    refine ⟨PVFunc.ofCobham hc, fun w env hΓ => ?_⟩
    simp only [PVFunc.eval_ofCobham, Fin.cons_zero, Fin.tail_cons]
    by_cases h0 : χ.eval env = 0
    · simp only [h0, ↓reduceIte]
      refine Or.inl ⟨by omega, Or.inl ⟨?_, ?_⟩⟩
      · rw [Nat.mul_div_right _ (by omega)]; omega
      · rw [Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]
        exact hrF env (fun hp => (hχ env).mp hp h0)
    · simp only [h0, ↓reduceIte]
      have hwφ : Witness _ (wF.eval env) env := hwF env ((hχ env).mpr h0)
      rcases hf (interleave (wF.eval env) w) env ⟨by simpa using hwφ, by simpa using hΓ⟩ with
        ⟨hm, hψ⟩ | ⟨hm, hΔ⟩
      · simp only [hm, ↓reduceIte]
        refine Or.inl ⟨by omega, Or.inr ⟨?_, ?_⟩⟩
        · rw [Nat.mul_div_right _ (by omega)]; omega
        · rw [Nat.mul_div_right _ (by omega),
            show (2 * (f.eval (Fin.cons (interleave (wF.eval env) w) env) / 2) + 1) / 2 =
              f.eval (Fin.cons (interleave (wF.eval env) w) env) / 2 by omega]
          exact hψ
      · have hne : f.eval (Fin.cons (interleave (wF.eval env) w) env) % 2 ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
        exact Or.inr ⟨hm, hΔ⟩
  | @bExistsL n _ _ _ _ _ ih =>
    rcases ih with ⟨f, hf⟩
    let arg : Fin (n + 2) → (Fin (n + 1) → ℕ) → ℕ :=
      Fin.cases (fun v => interleave 0
          (interleave (unpairRight (unpairLeft (v 0))) (unpairRight (v 0))))
        (Fin.cases (fun v => unpairLeft (unpairLeft (v 0))) (fun j v => v j.succ))
    have harg : ∀ j, Cobham (arg j) := fun j =>
      Fin.cases (Cobham.interleave' Cobham.zero
          (Cobham.interleave' (Cobham.unpairRight' (Cobham.unpairLeft' (Cobham.proj 0)))
            (Cobham.unpairRight' (Cobham.proj 0))))
        (fun j' => Fin.cases (Cobham.unpairLeft' (Cobham.unpairLeft' (Cobham.proj 0)))
          (fun j'' => Cobham.proj j''.succ) j') j
    have hc : Cobham (fun v : Fin (n + 1) → ℕ =>
        f.eval (Fin.cons (interleave 0
            (interleave (unpairRight (unpairLeft (v 0))) (unpairRight (v 0))))
          (Fin.cons (unpairLeft (unpairLeft (v 0))) (Fin.tail v)))) := by
      refine (Cobham.comp f.cobham harg).of_eq fun v => ?_
      congr 1; funext j; refine Fin.cases rfl (fun j' => Fin.cases rfl (fun _ => rfl) j') j
    refine ⟨PVFunc.ofCobham hc, fun w env hΓ => ?_⟩
    simp only [PVFunc.eval_ofCobham, Fin.cons_zero, Fin.tail_cons]
    have hprem := hf (interleave 0 (interleave (unpairRight (unpairLeft w)) (unpairRight w)))
      (Fin.cons (unpairLeft (unpairLeft w)) env)
      ⟨by simpa [Witness] using hΓ.1.1,
        ⟨by simpa using hΓ.1.2, (witnessAll_weaken _ _ _ env).mpr (by simpa using hΓ.2)⟩⟩
    exact (witnessAny_weaken _ _ _ env).mp hprem
  | @bExistsR n b t φ Γ Δ _ _ ih1 ih2 =>
    rcases ih1 with ⟨f1, hf1⟩
    rcases ih2 with ⟨f2, hf2⟩
    have ht : Cobham (fun v : Fin (n + 1) → ℕ => t.eval (Fin.tail v)) :=
      Cobham.reindex (t.toFunc.cobham.of_eq fun e => PVTerm.eval_toFunc t e) Fin.succ
    have hc : Cobham (fun v =>
        let r1 := f1.eval v
        let r2 := f2.eval v
        if r1 % 2 = 0 then
          if r2 % 2 = 0 then 2 * interleave (t.eval (Fin.tail v)) (r2 / 2) else r2
        else r1) :=
      Cobham.cond' (Cobham.mod2' f1.cobham)
        (Cobham.cond' (Cobham.mod2' f2.cobham)
          (Cobham.s0' (Cobham.interleave' ht (Cobham.div2' f2.cobham)))
          f2.cobham)
        f1.cobham
    refine ⟨PVFunc.ofCobham hc, fun w env hΓ => ?_⟩
    simp only [PVFunc.eval_ofCobham, Fin.tail_cons]
    rcases hf1 w env hΓ with ⟨hm1, hle⟩ | ⟨hm1, hΔ⟩
    · simp only [hm1, ↓reduceIte]
      rcases hf2 w env hΓ with ⟨hm2, hφ⟩ | ⟨hm2, hΔ⟩
      · simp only [hm2, ↓reduceIte]
        refine Or.inl ⟨by omega, ?_⟩
        rw [Nat.mul_div_right _ (by omega)]
        simpa [Witness] using ⟨hle, (witness_subst0 φ t _ env).mp hφ⟩
      · have hne2 : f2.eval (Fin.cons w env) % 2 ≠ 0 := by omega
        simp only [hne2, ↓reduceIte]
        exact Or.inr ⟨hm2, hΔ⟩
    · have hne1 : f1.eval (Fin.cons w env) % 2 ≠ 0 := by omega
      simp only [hne1, ↓reduceIte]
      exact Or.inr ⟨hm1, hΔ⟩
  | @sbExistsL n _ _ _ _ _ ih =>
    rcases ih with ⟨f, hf⟩
    let arg : Fin (n + 2) → (Fin (n + 1) → ℕ) → ℕ :=
      Fin.cases (fun v => interleave 0
          (interleave (unpairRight (unpairLeft (v 0))) (unpairRight (v 0))))
        (Fin.cases (fun v => unpairLeft (unpairLeft (v 0))) (fun j v => v j.succ))
    have harg : ∀ j, Cobham (arg j) := fun j =>
      Fin.cases (Cobham.interleave' Cobham.zero
          (Cobham.interleave' (Cobham.unpairRight' (Cobham.unpairLeft' (Cobham.proj 0)))
            (Cobham.unpairRight' (Cobham.proj 0))))
        (fun j' => Fin.cases (Cobham.unpairLeft' (Cobham.unpairLeft' (Cobham.proj 0)))
          (fun j'' => Cobham.proj j''.succ) j') j
    have hc : Cobham (fun v : Fin (n + 1) → ℕ =>
        f.eval (Fin.cons (interleave 0
            (interleave (unpairRight (unpairLeft (v 0))) (unpairRight (v 0))))
          (Fin.cons (unpairLeft (unpairLeft (v 0))) (Fin.tail v)))) := by
      refine (Cobham.comp f.cobham harg).of_eq fun v => ?_
      congr 1; funext j; refine Fin.cases rfl (fun j' => Fin.cases rfl (fun _ => rfl) j') j
    refine ⟨PVFunc.ofCobham hc, fun w env hΓ => ?_⟩
    simp only [PVFunc.eval_ofCobham, Fin.cons_zero, Fin.tail_cons]
    have hprem := hf (interleave 0 (interleave (unpairRight (unpairLeft w)) (unpairRight w)))
      (Fin.cons (unpairLeft (unpairLeft w)) env)
      ⟨by simpa [Witness] using hΓ.1.1,
        ⟨by simpa using hΓ.1.2, (witnessAll_weaken _ _ _ env).mpr (by simpa using hΓ.2)⟩⟩
    exact (witnessAny_weaken _ _ _ env).mp hprem
  | @sbExistsR n b t φ Γ Δ _ _ ih1 ih2 =>
    rcases ih1 with ⟨f1, hf1⟩
    rcases ih2 with ⟨f2, hf2⟩
    have ht : Cobham (fun v : Fin (n + 1) → ℕ => t.eval (Fin.tail v)) :=
      Cobham.reindex (t.toFunc.cobham.of_eq fun e => PVTerm.eval_toFunc t e) Fin.succ
    have hc : Cobham (fun v =>
        let r1 := f1.eval v
        let r2 := f2.eval v
        if r1 % 2 = 0 then
          if r2 % 2 = 0 then 2 * interleave (t.eval (Fin.tail v)) (r2 / 2) else r2
        else r1) :=
      Cobham.cond' (Cobham.mod2' f1.cobham)
        (Cobham.cond' (Cobham.mod2' f2.cobham)
          (Cobham.s0' (Cobham.interleave' ht (Cobham.div2' f2.cobham)))
          f2.cobham)
        f1.cobham
    refine ⟨PVFunc.ofCobham hc, fun w env hΓ => ?_⟩
    simp only [PVFunc.eval_ofCobham, Fin.tail_cons]
    rcases hf1 w env hΓ with ⟨hm1, hle⟩ | ⟨hm1, hΔ⟩
    · simp only [hm1, ↓reduceIte]
      rcases hf2 w env hΓ with ⟨hm2, hφ⟩ | ⟨hm2, hΔ⟩
      · simp only [hm2, ↓reduceIte]
        refine Or.inl ⟨by omega, ?_⟩
        rw [Nat.mul_div_right _ (by omega)]
        simpa [Witness] using ⟨by simpa [Witness] using hle, (witness_subst0 φ t _ env).mp hφ⟩
      · have hne2 : f2.eval (Fin.cons w env) % 2 ≠ 0 := by omega
        simp only [hne2, ↓reduceIte]
        exact Or.inr ⟨hm2, hΔ⟩
    · have hne1 : f1.eval (Fin.cons w env) % 2 ≠ 0 := by omega
      simp only [hne1, ↓reduceIte]
      exact Or.inr ⟨hm1, hΔ⟩
  | @sbForallL n b t φ Γ Δ _ _ ih1 ih2 =>
    rcases ih1 with ⟨f1, hf1⟩
    rcases ih2 with ⟨f2, hf2⟩
    let arg1 : Fin (n + 1) → (Fin (n + 1) → ℕ) → ℕ :=
      Fin.cases (fun v => unpairRight (v 0)) (fun j v => v j.succ)
    have harg1 : ∀ j, Cobham (arg1 j) := fun j =>
      Fin.cases (Cobham.unpairRight' (Cobham.proj 0)) (fun j' => Cobham.proj j'.succ) j
    have hf1' : Cobham (fun v : Fin (n + 1) → ℕ =>
        f1.eval (Fin.cons (unpairRight (v 0)) (Fin.tail v))) := by
      refine (Cobham.comp f1.cobham harg1).of_eq fun v => ?_
      congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
    have ht : Cobham (fun v : Fin (n + 1) → ℕ => t.eval (Fin.tail v)) :=
      Cobham.reindex (t.toFunc.cobham.of_eq fun e => PVTerm.eval_toFunc t e) Fin.succ
    let arg2 : Fin (n + 1) → (Fin (n + 1) → ℕ) → ℕ :=
      Fin.cases (fun v => interleave (seqGet (unpairLeft (v 0)) (t.eval (Fin.tail v)))
          (unpairRight (v 0)))
        (fun j v => v j.succ)
    have harg2 : ∀ j, Cobham (arg2 j) := fun j =>
      Fin.cases (Cobham.interleave'
          (Cobham.seqGet' (Cobham.unpairLeft' (Cobham.proj 0)) ht)
          (Cobham.unpairRight' (Cobham.proj 0)))
        (fun j' => Cobham.proj j'.succ) j
    have hf2' : Cobham (fun v : Fin (n + 1) → ℕ =>
        f2.eval (Fin.cons (interleave (seqGet (unpairLeft (v 0)) (t.eval (Fin.tail v)))
          (unpairRight (v 0))) (Fin.tail v))) := by
      refine (Cobham.comp f2.cobham harg2).of_eq fun v => ?_
      congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
    have hc : Cobham (fun v : Fin (n + 1) → ℕ =>
        let r1 := f1.eval (Fin.cons (unpairRight (v 0)) (Fin.tail v))
        if r1 % 2 = 0 then
          f2.eval (Fin.cons (interleave (seqGet (unpairLeft (v 0)) (t.eval (Fin.tail v)))
            (unpairRight (v 0))) (Fin.tail v))
        else r1 / 2) :=
      Cobham.cond' (Cobham.mod2' hf1') hf2' (Cobham.div2' hf1')
    refine ⟨PVFunc.ofCobham hc, fun w env hΓ => ?_⟩
    simp only [PVFunc.eval_ofCobham, Fin.cons_zero, Fin.tail_cons]
    rcases hf1 (unpairRight w) env hΓ.2 with ⟨hm1, hle⟩ | ⟨hm1, hΔ⟩
    · simp only [hm1, ↓reduceIte]
      have hφ : Witness (φ.subst0 t) (seqGet (unpairLeft w) (t.eval env)) env :=
        (witness_subst0 φ t _ env).mpr (hΓ.1 (t.eval env) (by simpa [Witness] using hle))
      exact hf2 _ env ⟨by simpa using hφ, by simpa using hΓ.2⟩
    · have hne1 : f1.eval (Fin.cons (unpairRight w) env) % 2 ≠ 0 := by omega
      simp only [hne1, ↓reduceIte]
      exact hΔ
  | @sbForallR n b φ Γ Δ hφsg _ ih =>
    rcases ih with ⟨f, hf⟩
    rcases exists_witness_norm_bound hφsg with ⟨_, normφ, bndφ, _, hmbφ, hnbφ, hnpφ⟩
    have hbT : Cobham (fun env : Fin n → ℕ => b.eval env) :=
      b.toFunc.cobham.of_eq fun e => PVTerm.eval_toFunc b e
    let res : (Fin (n + 2) → ℕ) → ℕ := fun u =>
      f.eval (Fin.cons (interleave 0 (u 1)) (Fin.cons (u 0) (Fin.tail (Fin.tail u))))
    have hres : Cobham res := by
      let args : Fin (n + 2) → (Fin (n + 2) → ℕ) → ℕ :=
        Fin.cases (fun u => interleave 0 (u 1))
          (Fin.cases (fun u => u 0) (fun j u => u j.succ.succ))
      have hargs : ∀ j, Cobham (args j) := fun j =>
        Fin.cases (Cobham.interleave' Cobham.zero (Cobham.proj 1))
          (fun j' => Fin.cases (Cobham.proj 0) (fun j'' => Cobham.proj j''.succ.succ) j') j
      refine (Cobham.comp f.cobham hargs).of_eq fun u => ?_
      congr 1; funext j; refine Fin.cases rfl (fun j' => Fin.cases rfl (fun _ => rfl) j') j
    let failInd : (Fin (n + 2) → ℕ) → ℕ := fun u => res u % 2
    have hfailInd : Cobham failInd := Cobham.mod2' hres
    have hsrch : Cobham (sbSearch failInd (fun v : Fin (n + 1) → ℕ => b.eval (Fin.tail v))) :=
      Cobham.sbSearch_mem hfailInd (Cobham.reindex hbT Fin.succ)
    let badY : (Fin (n + 1) → ℕ) → ℕ :=
      fun v => sbSearch failInd (fun v => b.eval (Fin.tail v)) v - 1
    have hbadY : Cobham badY := Cobham.pred' hsrch
    have hbadRes : Cobham (fun v : Fin (n + 1) → ℕ => res (Fin.cons (badY v) v)) := by
      let args : Fin (n + 2) → (Fin (n + 1) → ℕ) → ℕ :=
        Fin.cases badY (fun j v => v j)
      have hargs : ∀ j, Cobham (args j) := fun j =>
        Fin.cases hbadY (fun j' => Cobham.proj j') j
      refine (Cobham.comp hres hargs).of_eq fun v => ?_
      congr 1
    let entry : (Fin (n + 2) → ℕ) → ℕ := fun u =>
      normφ.eval (Fin.cons (res u / 2) (Fin.cons (u 0) (Fin.tail (Fin.tail u))))
    have hentry : Cobham entry := by
      let args : Fin (n + 2) → (Fin (n + 2) → ℕ) → ℕ :=
        Fin.cases (fun u => res u / 2) (Fin.cases (fun u => u 0) (fun j u => u j.succ.succ))
      have hargs : ∀ j, Cobham (args j) := fun j =>
        Fin.cases (Cobham.div2' hres)
          (fun j' => Fin.cases (Cobham.proj 0) (fun j'' => Cobham.proj j''.succ.succ) j') j
      refine (Cobham.comp normφ.cobham hargs).of_eq fun u => ?_
      congr 1; funext j; refine Fin.cases rfl (fun j' => Fin.cases rfl (fun _ => rfl) j') j
    let mask : (Fin (n + 1) → ℕ) → ℕ := fun v =>
      2 * bndφ.eval (Fin.cons (b.eval (Fin.tail v)) (Fin.tail v)) + 1
    have hmask : Cobham mask := by
      let args : Fin (n + 1) → (Fin (n + 1) → ℕ) → ℕ :=
        Fin.cases (fun v => b.eval (Fin.tail v)) (fun j v => v j.succ)
      have hargs : ∀ j, Cobham (args j) := fun j =>
        Fin.cases (Cobham.reindex hbT Fin.succ) (fun j' => Cobham.proj j'.succ) j
      have hm : Cobham (fun v => bndφ.eval (Fin.cons (b.eval (Fin.tail v)) (Fin.tail v))) := by
        refine (Cobham.comp bndφ.cobham hargs).of_eq fun v => ?_
        congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
      exact Cobham.s1' hm
    have hseq : Cobham (fun v : Fin (n + 1) → ℕ =>
        seqEncode (mask v) (fun y => entry (Fin.cons y v)) (b.eval (Fin.tail v)).size) :=
      Cobham.seqEncode_mem hentry hmask (Cobham.reindex hbT Fin.succ)
    have hc : Cobham (fun v : Fin (n + 1) → ℕ =>
        if sbSearch failInd (fun v => b.eval (Fin.tail v)) v = 0 then
          2 * seqEncode (mask v) (fun y => entry (Fin.cons y v)) (b.eval (Fin.tail v)).size
        else res (Fin.cons (badY v) v)) :=
      Cobham.cond' hsrch (Cobham.s0' hseq) hbadRes
    refine ⟨PVFunc.ofCobham hc, fun w env hΓ => ?_⟩
    simp only [PVFunc.eval_ofCobham, Fin.tail_cons]
    have hstep : ∀ y ≤ (b.eval env).size,
        WitnessAny (φ :: Δ.map Formula.weaken)
          (res (Fin.cons y (Fin.cons w env))) (Fin.cons y env) := fun y hy => by
      dsimp [res]
      exact hf (interleave 0 w) (Fin.cons y env)
        ⟨by simpa [Witness] using hy, by
          rw [unpairRight_interleave]
          exact (witnessAll_weaken Γ w y env).mpr hΓ⟩
    by_cases h0 : sbSearch failInd (fun v => b.eval (Fin.tail v)) (Fin.cons w env) = 0
    · simp only [h0, ↓reduceIte]
      refine Or.inl ⟨by omega, ?_⟩
      rw [Nat.mul_div_right _ (by omega)]
      intro y hy
      have hyle : y ≤ b.eval env := hy.trans (Nat.size_le_self _)
      have hle : entry (Fin.cons y (Fin.cons w env)) ≤ bndφ.eval (Fin.cons (b.eval env) env) :=
        (hnbφ _ _).trans (hmbφ fun i => Fin.cases hyle (fun _ => le_rfl) i)
      rw [seqGet_seqEncode (by omega) hy (lt_two_pow_size_s1 hle)]
      rcases hstep y hy with ⟨_, hφ⟩ | ⟨hm1, _⟩
      · exact hnpφ _ _ hφ
      · exfalso
        have hne : sbSearch failInd (fun v => b.eval (Fin.tail v)) (Fin.cons w env) ≠ 0 :=
          (sbSearch_ne_zero_iff failInd _ (Fin.cons w env)).mpr
            ⟨y, hy, by dsimp [failInd]; omega⟩
        exact hne h0
    · simp only [h0, ↓reduceIte]
      obtain ⟨hyl, hfail⟩ := sbSearch_spec h0
      rcases hstep (badY (Fin.cons w env)) hyl with ⟨hm0, _⟩ | ⟨hm1, hΔ⟩
      · dsimp [failInd] at hfail
        exact absurd hm0 hfail
      · exact Or.inr ⟨hm1, (witnessAny_weaken Δ _ _ env).mp hΔ⟩
  | @cut n _ _ _ _ _ ih1 ih2 =>
    rcases ih1 with ⟨f1, hf1⟩
    rcases ih2 with ⟨f2, hf2⟩
    let arg2 : Fin (n + 1) → (Fin (n + 1) → ℕ) → ℕ :=
      Fin.cases (fun v => interleave (f1.eval v / 2) (v 0)) (fun j v => v j.succ)
    have harg2 : ∀ j, Cobham (arg2 j) := fun j =>
      Fin.cases (Cobham.interleave' (Cobham.div2' f1.cobham) (Cobham.proj 0))
        (fun j' => Cobham.proj j'.succ) j
    have hf2' : Cobham (fun v : Fin (n + 1) → ℕ =>
        f2.eval (Fin.cons (interleave (f1.eval v / 2) (v 0)) (Fin.tail v))) := by
      refine (Cobham.comp f2.cobham harg2).of_eq fun v => ?_
      congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
    have hc : Cobham (fun v : Fin (n + 1) → ℕ =>
        let r1 := f1.eval v
        if r1 % 2 = 0 then
          f2.eval (Fin.cons (interleave (r1 / 2) (v 0)) (Fin.tail v))
        else r1 / 2) :=
      Cobham.cond' (Cobham.mod2' f1.cobham) hf2' (Cobham.div2' f1.cobham)
    refine ⟨PVFunc.ofCobham hc, fun w env hΓ => ?_⟩
    simp only [PVFunc.eval_ofCobham, Fin.cons_zero, Fin.tail_cons]
    rcases hf1 w env hΓ with ⟨hm, hφ⟩ | ⟨hm, hΔ⟩
    · simp only [hm, ↓reduceIte]
      exact hf2 _ env ⟨by simpa using hφ, by simpa using hΓ⟩
    · have hne : f1.eval (Fin.cons w env) % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      exact hΔ
  | @pind n Γ Δ A t hAsg hΔsg _ _ ih0 ihStep =>
    rcases ih0 with ⟨f0, hf0⟩
    rcases ihStep with ⟨fStep, hfStep⟩
    rcases exists_witness_norm_bound hAsg with ⟨_, normA, bndA, _, hmbA, hnbA, hnpA⟩
    rcases hasPVNorm_witnessAny Δ hΔsg with ⟨_, normΔ, bndΔ, _, _, hnbΔ, hnpΔ⟩
    -- Normalized witness state for `A(y) :: Δ` at `(y, r, env)`:
    let normHead : (Fin (n + 2) → ℕ) → ℕ := fun u =>
      let r := u 0
      let y := u 1
      let env := Fin.tail (Fin.tail u)
      if r % 2 = 0 then 2 * normA.eval (Fin.cons (r / 2) (Fin.cons y env))
      else 2 * normΔ.eval (Fin.cons (r / 2) env) + 1
    have hnormHead : Cobham normHead := by
      let argA : Fin (n + 2) → (Fin (n + 2) → ℕ) → ℕ :=
        Fin.cases (fun u => u 0 / 2) (Fin.cases (fun u => u 1) (fun j u => u j.succ.succ))
      have hargA : ∀ j, Cobham (argA j) := fun j =>
        Fin.cases (Cobham.div2' (Cobham.proj 0))
          (fun j' => Fin.cases (Cobham.proj 1) (fun j'' => Cobham.proj j''.succ.succ) j') j
      have hnA : Cobham (fun u : Fin (n + 2) → ℕ =>
          normA.eval (Fin.cons (u 0 / 2) (Fin.cons (u 1) (Fin.tail (Fin.tail u))))) := by
        refine (Cobham.comp normA.cobham hargA).of_eq fun u => ?_
        congr 1; funext j; refine Fin.cases rfl (fun j' => Fin.cases rfl (fun _ => rfl) j') j
      let argΔ : Fin (n + 1) → (Fin (n + 2) → ℕ) → ℕ :=
        Fin.cases (fun u => u 0 / 2) (fun j u => u j.succ.succ)
      have hargΔ : ∀ j, Cobham (argΔ j) := fun j =>
        Fin.cases (Cobham.div2' (Cobham.proj 0)) (fun j' => Cobham.proj j'.succ.succ) j
      have hnΔ : Cobham (fun u : Fin (n + 2) → ℕ =>
          normΔ.eval (Fin.cons (u 0 / 2) (Fin.tail (Fin.tail u)))) := by
        refine (Cobham.comp normΔ.cobham hargΔ).of_eq fun u => ?_
        congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
      exact Cobham.cond' (Cobham.mod2' (Cobham.proj 0)) (Cobham.s0' hnA) (Cobham.s1' hnΔ)
    have hnormHead_le : ∀ r y env,
        normHead (Fin.cons r (Fin.cons y env)) ≤
          2 * max (bndA.eval (Fin.cons y env)) (bndΔ.eval env) + 1 := by
      intro r y env
      dsimp only [normHead]
      simp only [Fin.cons_zero, fin_cons_one'', Fin.tail_cons]
      have h1 := hnbA (r / 2) (Fin.cons y env)
      have h2 := hnbΔ (r / 2) env
      split_ifs <;> omega
    have hnormHead_pres : ∀ r y env,
        WitnessAny (A :: Δ.map Formula.weaken) r (Fin.cons y env) →
        WitnessAny (A :: Δ.map Formula.weaken)
          (normHead (Fin.cons r (Fin.cons y env))) (Fin.cons y env) := by
      intro r y env hr
      dsimp only [normHead]
      simp only [Fin.cons_zero, fin_cons_one'', Fin.tail_cons]
      rcases hr with ⟨hm, hA⟩ | ⟨hm, hΔ⟩
      · simp only [hm, ↓reduceIte]
        refine Or.inl ⟨by omega, ?_⟩
        rw [Nat.mul_div_right _ (by omega)]
        exact hnpA _ _ hA
      · have hne : r % 2 ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
        refine Or.inr ⟨by omega, ?_⟩
        rw [show (2 * normΔ.eval (Fin.cons (r / 2) env) + 1) / 2 =
          normΔ.eval (Fin.cons (r / 2) env) by omega]
        exact (witnessAny_weaken Δ _ y env).mpr
          (hnpΔ _ env ((witnessAny_weaken Δ _ y env).mp hΔ))
    -- LRN components on `(y, wΓ, env)` of arity `n + 2`:
    let gBase : (Fin (n + 1) → ℕ) → ℕ := fun v =>
      normHead (Fin.cons (f0.eval v) (Fin.cons 0 (Fin.tail v)))
    have hgBase : Cobham gBase := by
      let args : Fin (n + 2) → (Fin (n + 1) → ℕ) → ℕ :=
        Fin.cases f0.eval (Fin.cases (fun _ => 0) (fun j v => v j.succ))
      have hargs : ∀ j, Cobham (args j) := fun j =>
        Fin.cases f0.cobham (fun j' => Fin.cases Cobham.zero (fun j'' => Cobham.proj j''.succ) j') j
      refine (Cobham.comp hnormHead hargs).of_eq fun v => ?_
      congr 1
    let mkStep (yNext : (Fin (n + 3) → ℕ) → ℕ) : (Fin (n + 3) → ℕ) → ℕ := fun u =>
      let prev := u 1
      let wΓ := u 2
      let env := Fin.tail (Fin.tail (Fin.tail u))
      let y' := yNext u
      if prev % 2 = 0 then
        normHead (Fin.cons (fStep.eval (Fin.cons (interleave (prev / 2) wΓ) (Fin.cons y' env)))
          (Fin.cons y' env))
      else
        2 * normΔ.eval (Fin.cons (prev / 2) env) + 1
    have hmkStep : ∀ {yNext : (Fin (n + 3) → ℕ) → ℕ}, Cobham yNext → Cobham (mkStep yNext) := by
      intro yNext hyNext
      let argS : Fin (n + 2) → (Fin (n + 3) → ℕ) → ℕ :=
        Fin.cases (fun u => interleave (u 1 / 2) (u 2))
          (Fin.cases yNext (fun j u => u j.succ.succ.succ))
      have hargS : ∀ j, Cobham (argS j) := fun j =>
        Fin.cases (Cobham.interleave' (Cobham.div2' (Cobham.proj 1)) (Cobham.proj 2))
          (fun j' => Fin.cases hyNext (fun j'' => Cobham.proj j''.succ.succ.succ) j') j
      have hfS : Cobham (fun u : Fin (n + 3) → ℕ =>
          fStep.eval (Fin.cons (interleave (u 1 / 2) (u 2))
            (Fin.cons (yNext u) (Fin.tail (Fin.tail (Fin.tail u)))))) := by
        refine (Cobham.comp fStep.cobham hargS).of_eq fun u => ?_
        congr 1; funext j; refine Fin.cases rfl (fun j' => Fin.cases rfl (fun _ => rfl) j') j
      let argNH : Fin (n + 2) → (Fin (n + 3) → ℕ) → ℕ :=
        Fin.cases (fun u => fStep.eval (Fin.cons (interleave (u 1 / 2) (u 2))
            (Fin.cons (yNext u) (Fin.tail (Fin.tail (Fin.tail u))))))
          (Fin.cases yNext (fun j u => u j.succ.succ.succ))
      have hargNH : ∀ j, Cobham (argNH j) := fun j =>
        Fin.cases hfS (fun j' => Fin.cases hyNext (fun j'' => Cobham.proj j''.succ.succ.succ) j') j
      have hbranch0 : Cobham (fun u : Fin (n + 3) → ℕ =>
          normHead (Fin.cons (fStep.eval (Fin.cons (interleave (u 1 / 2) (u 2))
            (Fin.cons (yNext u) (Fin.tail (Fin.tail (Fin.tail u))))))
            (Fin.cons (yNext u) (Fin.tail (Fin.tail (Fin.tail u)))))) := by
        refine (Cobham.comp hnormHead hargNH).of_eq fun u => ?_
        congr 1
      let argΔ : Fin (n + 1) → (Fin (n + 3) → ℕ) → ℕ :=
        Fin.cases (fun u => u 1 / 2) (fun j u => u j.succ.succ.succ)
      have hargΔ : ∀ j, Cobham (argΔ j) := fun j =>
        Fin.cases (Cobham.div2' (Cobham.proj 1)) (fun j' => Cobham.proj j'.succ.succ.succ) j
      have hbranch1 : Cobham (fun u : Fin (n + 3) → ℕ =>
          2 * normΔ.eval (Fin.cons (u 1 / 2) (Fin.tail (Fin.tail (Fin.tail u)))) + 1) := by
        refine Cobham.s1' ((Cobham.comp normΔ.cobham hargΔ).of_eq fun u => ?_)
        congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
      exact Cobham.cond' (Cobham.mod2' (Cobham.proj 1)) hbranch0 hbranch1
    let h0 := mkStep (fun u => 2 * u 0)
    let h1 := mkStep (fun u => 2 * u 0 + 1)
    have hh0 : Cobham h0 := hmkStep (Cobham.s0' (Cobham.proj 0))
    have hh1 : Cobham h1 := hmkStep (Cobham.s1' (Cobham.proj 0))
    let B : (Fin (n + 2) → ℕ) → ℕ := fun v =>
      2 * max (bndA.eval (Fin.cons (v 0) (Fin.tail (Fin.tail v))))
        (bndΔ.eval (Fin.tail (Fin.tail v))) + 1
    have hB : Cobham B := by
      let argA : Fin (n + 1) → (Fin (n + 2) → ℕ) → ℕ :=
        Fin.cases (fun v => v 0) (fun j v => v j.succ.succ)
      have hargA : ∀ j, Cobham (argA j) := fun j =>
        Fin.cases (Cobham.proj 0) (fun j' => Cobham.proj j'.succ.succ) j
      have hbA : Cobham (fun v : Fin (n + 2) → ℕ =>
          bndA.eval (Fin.cons (v 0) (Fin.tail (Fin.tail v)))) := by
        refine (Cobham.comp bndA.cobham hargA).of_eq fun v => ?_
        congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
      have hbΔ : Cobham (fun v : Fin (n + 2) → ℕ => bndΔ.eval (Fin.tail (Fin.tail v))) :=
        Cobham.reindex bndΔ.cobham (fun j => j.succ.succ)
      exact Cobham.s1' (Cobham.max' hbA hbΔ)
    have hrec_le : ∀ y (x : Fin (n + 1) → ℕ),
        lrnRec gBase h0 h1 y x ≤ B (Fin.cons y x) := by
      intro y x
      rcases Nat.even_or_odd' y with ⟨q, rfl | rfl⟩
      · cases q with
        | zero =>
          rw [lrnRec_zero]
          exact hnormHead_le (f0.eval x) 0 (Fin.tail x)
        | succ q =>
          rw [lrnRec_two_mul gBase h0 h1 (by omega)]
          set r := lrnRec gBase h0 h1 (q + 1) x
          dsimp only [h0, mkStep, B]
          simp only [Fin.cons_zero, fin_cons_one'', fin_cons_two'', Fin.tail_cons]
          split_ifs
          · exact hnormHead_le _ (2 * (q + 1)) (Fin.tail x)
          · have := hnbΔ (r / 2) (Fin.tail x); omega
      · rw [lrnRec_two_mul_add_one]
        set r := lrnRec gBase h0 h1 q x
        dsimp only [h1, mkStep, B]
        simp only [Fin.cons_zero, fin_cons_one'', fin_cons_two'', Fin.tail_cons]
        split_ifs
        · exact hnormHead_le _ (2 * q + 1) (Fin.tail x)
        · have := hnbΔ (r / 2) (Fin.tail x); omega
    have hrec := Cobham.lrnRec_mem hgBase hh0 hh1 hB hrec_le
    let compArgs : Fin (n + 2) → (Fin (n + 1) → ℕ) → ℕ :=
      Fin.cases (fun v => t.eval (Fin.tail v)) (fun j v => v j)
    have hcompArgs : ∀ j, Cobham (compArgs j) := fun j =>
      Fin.cases (Cobham.reindex (t.toFunc.cobham.of_eq fun e => PVTerm.eval_toFunc t e) Fin.succ)
        (fun j' => Cobham.proj j') j
    have hc : Cobham (fun v : Fin (n + 1) → ℕ => lrnRec gBase h0 h1 (t.eval (Fin.tail v)) v) := by
      refine (Cobham.comp hrec hcompArgs).of_eq fun v => ?_
      dsimp only
      have h0eq : compArgs 0 v = t.eval (Fin.tail v) := rfl
      have hteq : Fin.tail (fun j => compArgs j v) = v := by funext j; rfl
      rw [h0eq, hteq]
    refine ⟨PVFunc.ofCobham hc, fun w env hΓ => ?_⟩
    simp only [PVFunc.eval_ofCobham, Fin.tail_cons]
    have hinv : ∀ y : ℕ,
        WitnessAny (A :: Δ.map Formula.weaken)
          (lrnRec gBase h0 h1 y (Fin.cons w env)) (Fin.cons y env) := by
      intro y
      induction y using Nat.strong_induction_on with
      | _ y ih =>
        rcases Nat.even_or_odd' y with ⟨q, rfl | rfl⟩
        · cases q with
          | zero =>
            rw [lrnRec_zero]
            refine hnormHead_pres (f0.eval (Fin.cons w env)) 0 env ?_
            rcases hf0 w env hΓ with ⟨hm, hA0⟩ | ⟨hm, hΔ⟩
            · exact Or.inl ⟨hm, (witness_subst0 A .zero _ env).mp hA0⟩
            · exact Or.inr ⟨hm, (witnessAny_weaken Δ _ 0 env).mpr hΔ⟩
          | succ q =>
            rw [lrnRec_two_mul gBase h0 h1 (by omega)]
            have hq := ih (q + 1) (by omega)
            set r := lrnRec gBase h0 h1 (q + 1) (Fin.cons w env)
            dsimp only [h0, mkStep]
            simp only [Fin.cons_zero, fin_cons_one'', fin_cons_two'', Fin.tail_cons]
            rcases hq with ⟨hm, hAq⟩ | ⟨hm, hΔ⟩
            · simp only [hm, ↓reduceIte]
              refine hnormHead_pres _ (2 * (q + 1)) env ?_
              refine hfStep _ (Fin.cons (2 * (q + 1)) env) ⟨?_, ?_⟩
              · rw [unpairLeft_interleave, witness_subst]
                have harg : (fun i : Fin (n + 1) => PVTerm.eval (Fin.cons (2 * (q + 1)) env)
                    ((Fin.cons (PVTerm.div2 (.var 0)) (fun j => PVTerm.var j.succ) :
                      Fin (n + 1) → PVTerm (n + 1)) i)) = Fin.cons (q + 1) env := by
                  funext i; refine Fin.cases (by simp) (fun _ => rfl) i
                rwa [harg]
              · exact (witnessAll_weaken Γ _ _ env).mpr (by simpa using hΓ)
            · have hne : r % 2 ≠ 0 := by omega
              simp only [hne, ↓reduceIte]
              refine Or.inr ⟨by omega, ?_⟩
              rw [show (2 * normΔ.eval (Fin.cons (r / 2) env) + 1) / 2 =
                  normΔ.eval (Fin.cons (r / 2) env) by omega]
              exact (witnessAny_weaken Δ _ _ env).mpr
                (hnpΔ _ env ((witnessAny_weaken Δ _ _ env).mp hΔ))
        · rw [lrnRec_two_mul_add_one]
          have hq := ih q (by omega)
          set r := lrnRec gBase h0 h1 q (Fin.cons w env)
          dsimp only [h1, mkStep]
          simp only [Fin.cons_zero, fin_cons_one'', fin_cons_two'', Fin.tail_cons]
          rcases hq with ⟨hm, hAq⟩ | ⟨hm, hΔ⟩
          · simp only [hm, ↓reduceIte]
            refine hnormHead_pres _ (2 * q + 1) env ?_
            refine hfStep _ (Fin.cons (2 * q + 1) env) ⟨?_, ?_⟩
            · rw [unpairLeft_interleave, witness_subst]
              have harg : (fun i : Fin (n + 1) => PVTerm.eval (Fin.cons (2 * q + 1) env)
                  ((Fin.cons (PVTerm.div2 (.var 0)) (fun j => PVTerm.var j.succ) :
                    Fin (n + 1) → PVTerm (n + 1)) i)) = Fin.cons q env := by
                funext i; refine Fin.cases (by simp; omega) (fun _ => rfl) i
              rwa [harg]
            · exact (witnessAll_weaken Γ _ _ env).mpr (by simpa using hΓ)
          · have hne : r % 2 ≠ 0 := by omega
            simp only [hne, ↓reduceIte]
            refine Or.inr ⟨by omega, ?_⟩
            rw [show (2 * normΔ.eval (Fin.cons (r / 2) env) + 1) / 2 =
                normΔ.eval (Fin.cons (r / 2) env) by omega]
            exact (witnessAny_weaken Δ _ _ env).mpr
              (hnpΔ _ env ((witnessAny_weaken Δ _ _ env).mp hΔ))
    rcases hinv (t.eval env) with ⟨hm, hAt⟩ | ⟨hm, hΔ⟩
    · exact Or.inl ⟨hm, (witness_subst0 A t _ env).mpr hAt⟩
    · exact Or.inr ⟨hm, (witnessAny_weaken Δ _ _ env).mp hΔ⟩

/-- **PV Witness Extraction**: from any `S^1_2(PV)` proof of `⊢ ∃ y ≤ b, φ(y)`, extract a
syntactic `PVFunc n` witnessing `y ≤ b(env) ∧ φ(y, env)` on all inputs `env`. -/
theorem exists_pv_witness {n : ℕ} {b : PVTerm n} {φ : Formula (n + 1)}
    (h : S12Proves [] [.bExists b φ]) :
    ∃ w : PVFunc n, ∀ env : Fin n → ℕ,
      w.eval env ≤ b.eval env ∧ φ.Holds (Fin.cons (w.eval env) env) := by
  obtain ⟨f, hf⟩ := h.buss_witnessing
  let zeroAndProjs : Fin (n + 1) → PVFunc n := Fin.cases (PVFunc.zero (k := n)) PVFunc.proj
  let wFn : PVFunc n :=
    PVFunc.comp1 PVFunc.unpairLeftOp
      (PVFunc.comp1 PVFunc.div2 (PVFunc.comp f zeroAndProjs))
  refine ⟨wFn, fun env => ?_⟩
  have harg : (fun j : Fin (n + 1) => (zeroAndProjs j).eval env) = Fin.cons 0 env := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ _ => rfl
  have hw := hf 0 env trivial
  rcases hw with ⟨_, hbw⟩ | ⟨_, hfalse⟩
  · have hweq : wFn.eval env = unpairLeft (f.eval (Fin.cons 0 env) / 2) := by
      simp only [wFn, PVFunc.eval_comp1, PVFunc.eval_comp, PVFunc.eval_unpairLeftOp,
        PVFunc.eval_div2, Matrix.cons_val_zero, harg]
    rw [hweq]
    exact ⟨hbw.1, hbw.2.holds⟩
  · exact hfalse.elim

/-- **Polynomial-Time Witness Extraction**: from any `S^1_2(PV)` proof of `⊢ ∃ y ≤ b, φ(y)`,
extract a function `w : (Fin n → ℕ) → ℕ` that belongs to Cobham's algebra, is computable in
polynomial time on a deterministic multi-tape Turing machine, and satisfies
`w env ≤ b.eval env ∧ φ.Holds (Fin.cons (w env) env)`. -/
theorem exists_polyTime_witness {n : ℕ} {b : PVTerm n} {φ : Formula (n + 1)}
    (h : S12Proves [] [.bExists b φ]) :
    ∃ w : (Fin n → ℕ) → ℕ,
      Cobham w ∧
      ComputableInPolyTime w (encPi encNat) encNat ∧
      ∀ env : Fin n → ℕ, w env ≤ b.eval env ∧ φ.Holds (Fin.cons (w env) env) := by
  obtain ⟨p, hp⟩ := h.exists_pv_witness
  exact ⟨p.eval, p.cobham, p.computableInPolyTime, hp⟩

end S12Proves

/-! ### Concrete `Σ^b_1`-PIND derivation and extracted polynomial-time witness -/

/-- Bounded `Σ^b_1` specification of the highest-power-of-two halving bound:
for `x` (variable `0`), `∃ p ≤ x, x = 0 ∨ (1 ≤ p ∧ p ≤ x ∧ x ≤ 2 * p - 1)`. -/
noncomputable def halvingBoundFormula : Formula 1 :=
  .bExists (.var 0)
    (.or (.eq (.var 1) .zero)
      (.and (.le (.const 1) (.var 0))
        (.and (.le (.var 0) (.var 1)) (.le (.var 1) (PVTerm.var 0).s0.pred))))

/-- `halvingBoundFormula` is a `Σ^b_1` formula. -/
theorem isSigmaB1_halvingBoundFormula : IsSigmaB 1 halvingBoundFormula :=
  .bExists (.ofSharplyBounded (.or (.eq _ _) (.and (.le _ _) (.and (.le _ _) (.le _ _)))))

private lemma pvTerm_subst_const {n m : ℕ} (σ : Fin n → PVTerm m) (c : ℕ) :
    (PVTerm.const c).subst σ = PVTerm.const c := by
  simp only [PVTerm.const, PVTerm.subst]
  congr 1; funext j; exact Fin.elim0 j

private lemma pvTerm_subst_pred {n m : ℕ} (σ : Fin n → PVTerm m) (t : PVTerm n) :
    t.pred.subst σ = (t.subst σ).pred := by
  simp only [PVTerm.pred, PVTerm.subst]
  congr 1; funext j; fin_cases j; rfl

/-- Concrete non-vacuous `S^1_2(PV)` derivation using `Σ^b_1`-PIND:
`S^1_2(PV) ⊢ ∃ p ≤ x, x = 0 ∨ (1 ≤ p ∧ p ≤ x ∧ x ≤ 2 * p - 1)`. -/
theorem s12_exists_halving_bound : S12Proves (n := 1) [] [halvingBoundFormula] := by
  let A : Formula 2 := halvingBoundFormula.rename (fun _ => (0 : Fin 2))
  have hA_eq : A = .bExists (.var 0)
      (.or (.eq (.var 1) .zero)
        (.and (.le (.const 1) (.var 0))
          (.and (.le (.var 0) (.var 1)) (.le (.var 1) (PVTerm.var 0).s0.pred)))) := by
    dsimp [A, halvingBoundFormula, Formula.rename, Formula.liftRename, PVTerm.rename,
      PVTerm.zero, PVTerm.const, PVTerm.s0, PVTerm.pred]
    congr 1
    · congr 1
      · congr 1
        · congr 1; funext j; exact Fin.elim0 j
      · congr 1
        · congr 1
          · congr 1; funext j; exact Fin.elim0 j
        · congr 1
          · congr 1; congr 1; funext j; fin_cases j
            change PVTerm.rename (Formula.liftRename fun _ => (0 : Fin 2))
                (PVTerm.app PVFunc.s0 ![PVTerm.var 0]) =
              PVTerm.app PVFunc.s0 ![PVTerm.var 0]
            simp only [PVTerm.rename]; congr 1; funext k; fin_cases k; rfl
  have hAsg : IsSigmaB 1 A := isSigmaB1_halvingBoundFormula.rename _
  have hsubst_var : A.subst0 (.var (0 : Fin 1)) = halvingBoundFormula := by
    rw [hA_eq, halvingBoundFormula]
    simp only [Formula.subst0, Formula.subst, PVTerm.subst_var_apply, PVTerm.liftSubst,
      PVTerm.subst_zero, pvTerm_subst_const, pvTerm_subst_pred, PVTerm.subst_s0, Fin.cons_zero]
    rfl
  rw [← hsubst_var]
  refine S12Proves.pind A (.var 0) hAsg (fun _ hm => (List.not_mem_nil hm).elim) ?_ ?_
  · -- Base case: `⊢ A[0/0]`
    have hwk0 : (PVTerm.zero (n := 1)).weaken = PVTerm.zero := by
      simp only [PVTerm.weaken, PVTerm.zero, PVTerm.rename]
      congr 1; funext j; exact Fin.elim0 j
    have h1eq : (Fin.cons (PVTerm.var (0 : Fin 2))
        (fun i : Fin 2 =>
          ((Fin.cons (PVTerm.zero (n := 1)) PVTerm.var : Fin 2 → PVTerm 1) i).weaken) :
        Fin 3 → PVTerm 2) 1 = PVTerm.zero := hwk0
    have hbase_eq : A.subst0 .zero = .bExists .zero
        (.or (.eq .zero .zero)
          (.and (.le (.const 1) (.var 0))
            (.and (.le (.var 0) .zero) (.le .zero (PVTerm.var 0).s0.pred)))) := by
      rw [hA_eq]
      simp only [Formula.subst0, Formula.subst, PVTerm.subst_var_apply, PVTerm.liftSubst,
        PVTerm.subst_zero, pvTerm_subst_const, pvTerm_subst_pred, PVTerm.subst_s0, Fin.cons_zero,
        h1eq]
    rw [hbase_eq]
    refine S12Proves.bExistsR (t := .zero) (S12Proves.leRefl .zero) ?_
    have hbody : (Formula.or (.eq (.zero (n := 2)) .zero)
        (.and (.le (.const 1) (.var 0))
          (.and (.le (.var 0) .zero) (.le .zero (PVTerm.var 0).s0.pred)))).subst0 .zero =
        .or (.eq .zero .zero)
          (.and (.le (.const 1) .zero)
            (.and (.le .zero .zero) (.le .zero (PVTerm.zero).s0.pred))) := by
      simp only [Formula.subst0, Formula.subst, PVTerm.subst_var_apply, PVTerm.subst_zero,
        pvTerm_subst_const, pvTerm_subst_pred, PVTerm.subst_s0, Fin.cons_zero]
    rw [hbody]
    exact S12Proves.orR1 (S12Proves.eqRefl .zero)
  · -- Inductive step: `A[v₀/2 / 0] ⊢ A` (in context `n = 2`, variable `0` is `x`)
    let x : PVTerm 2 := .var 0
    have hstep_ant : A.subst (Fin.cons (.div2 (.var 0)) (fun i : Fin 1 => .var i.succ)) =
        .bExists x.div2
          (.or (.eq (x.div2.weaken) .zero)
            (.and (.le (.const 1) (.var 0))
              (.and (.le (.var 0) x.div2.weaken)
                (.le x.div2.weaken (PVTerm.var 0).s0.pred)))) := by
      rw [hA_eq]
      simp only [Formula.subst, PVTerm.subst_var_apply, PVTerm.liftSubst, PVTerm.subst_zero,
        pvTerm_subst_const, pvTerm_subst_pred, PVTerm.subst_s0, Fin.cons_zero, x]
      rfl
    rw [hstep_ant, hA_eq]
    simp only [List.map_nil]
    refine S12Proves.bExistsL ?_
    let p3 : PVTerm 3 := .var 0
    let x3 : PVTerm 3 := .var 1
    have hx_wk : (x.div2).weaken = x3.div2 := by
      simp only [PVTerm.weaken, PVTerm.div2, PVTerm.rename, x, x3]
      congr 1; funext j; fin_cases j; rfl
    have hgoal_wk : (Formula.bExists (.var (0 : Fin 2))
        (.or (.eq (.var 1) .zero)
          (.and (.le (.const 1) (.var 0))
            (.and (.le (.var 0) (.var 1)) (.le (.var 1) (PVTerm.var 0).s0.pred))))).weaken =
        .bExists x3
          (.or (.eq (.var 2) .zero)
            (.and (.le (.const 1) (.var 0))
              (.and (.le (.var 0) (.var 2)) (.le (.var 2) (PVTerm.var 0).s0.pred)))) := by
      dsimp [Formula.weaken, Formula.rename, Formula.liftRename, PVTerm.rename,
        PVTerm.zero, PVTerm.const, PVTerm.s0, PVTerm.pred, x3]
      congr 1
      · congr 1
        · congr 1
          · congr 1; funext j; exact Fin.elim0 j
        · congr 1
          · congr 1
            · congr 1; funext j; exact Fin.elim0 j
          · congr 1
            · congr 1; congr 1; funext j; fin_cases j
              change PVTerm.rename (Formula.liftRename (Fin.succ (n := 2)))
                  (PVTerm.app PVFunc.s0 ![PVTerm.var 0]) =
                PVTerm.app PVFunc.s0 ![PVTerm.var 0]
              simp only [PVTerm.rename]; congr 1; funext k; fin_cases k; rfl
    simp only [List.map_cons, List.map_nil, hx_wk, hgoal_wk]
    refine S12Proves.exchL ?_
    refine S12Proves.orL ?_ ?_
    · -- Branch 1: `x3.div2 = 0, p3 ≤ x3.div2 ⊢ ∃ q ≤ x3, ...`
      refine S12Proves.exchL (S12Proves.weakL _ ?_)
      have hcases : S12Proves [.eq x3.div2 .zero] [.eq x3 .zero, .eq x3 (.const 1)] :=
        S12Proves.div2ZeroCases x3
      let goal3 : Formula 3 := .bExists x3
        (.or (.eq (.var 2) .zero)
          (.and (.le (.const 1) (.var 0))
            (.and (.le (.var 0) (.var 2)) (.le (.var 2) (PVTerm.var 0).s0.pred))))
      have hsub0 : S12Proves [.eq x3 .zero] [goal3] := by
        refine S12Proves.bExistsR (t := .zero) (S12Proves.weakL _ (S12Proves.zeroLe x3)) ?_
        have hbod : (Formula.or (.eq (.var (2 : Fin 4)) .zero)
            (.and (.le (.const 1) (.var 0))
              (.and (.le (.var 0) (.var 2))
                (.le (.var 2) (PVTerm.var 0).s0.pred)))).subst0 .zero =
            .or (.eq x3 .zero)
              (.and (.le (.const 1) .zero)
                (.and (.le .zero x3) (.le x3 (PVTerm.zero).s0.pred))) := by
          simp only [Formula.subst0, Formula.subst, PVTerm.subst_var_apply, PVTerm.subst_zero,
            pvTerm_subst_const, pvTerm_subst_pred, PVTerm.subst_s0, Fin.cons_zero, x3]
          rfl
        rw [hbod]
        exact S12Proves.orR1 (S12Proves.ax (.eq x3 .zero))
      have hsym1 : S12Proves [.eq x3 (.const 1)] [.eq (.const 1) x3] := by
        have hflip := S12Proves.eqSubst (.eq (.var 0) x3.weaken) x3 (.const 1)
        have hs : (Formula.eq (.var 0) x3.weaken).subst0 x3 = .eq x3 x3 := rfl
        have ht : (Formula.eq (.var 0) x3.weaken).subst0 (.const 1) = .eq (.const 1) x3 := rfl
        rw [hs, ht] at hflip
        exact S12Proves.cut
          (S12Proves.weakL _ (S12Proves.exchR (S12Proves.weakR _ (S12Proves.eqRefl x3))))
          (S12Proves.exchL hflip)
      have hsub1 : S12Proves [.eq x3 (.const 1)] [goal3] := by
        have h1lex : S12Proves [.eq x3 (.const 1)] [.le (.const 1) x3] := by
          have hsub := S12Proves.eqSubst (.le (.const 1) (.var 0)) (.const 1) x3
          have hs : (Formula.le (.const 1) (.var (0 : Fin 4))).subst0 (.const 1) =
              .le (.const 1) (.const 1) := by
            simp [Formula.subst0, Formula.subst, pvTerm_subst_const]
          have ht : (Formula.le (.const 1) (.var 0)).subst0 x3 = .le (.const 1) x3 := by
            simp [Formula.subst0, Formula.subst, pvTerm_subst_const]
          rw [hs, ht] at hsub
          have hstep1 : S12Proves [.eq (.const 1) x3] [.le (.const 1) x3] :=
            S12Proves.cut
              (S12Proves.weakL _
                (S12Proves.exchR (S12Proves.weakR _ (S12Proves.leRefl (.const 1)))))
              (S12Proves.exchL hsub)
          exact S12Proves.cut (S12Proves.exchR (S12Proves.weakR _ hsym1))
            (S12Proves.exchL (S12Proves.weakL _ hstep1))
        have hxle_pred : S12Proves [.eq x3 (.const 1)] [.le x3 (PVTerm.const 1).s0.pred] := by
          have hsub := S12Proves.eqSubst (.le (.var 0) (PVTerm.const 1).s0.pred) (.const 1) x3
          have hs : (Formula.le (.var (0 : Fin 4)) (PVTerm.const 1).s0.pred).subst0 (.const 1) =
              .le (.const 1) (PVTerm.const 1).s0.pred := by
            simp [Formula.subst0, Formula.subst, pvTerm_subst_const, pvTerm_subst_pred,
              PVTerm.subst_s0]
          have ht : (Formula.le (.var 0) (PVTerm.const 1).s0.pred).subst0 x3 =
              .le x3 (PVTerm.const 1).s0.pred := by
            simp [Formula.subst0, Formula.subst, pvTerm_subst_const, pvTerm_subst_pred,
              PVTerm.subst_s0]
          rw [hs, ht] at hsub
          have hstep1 : S12Proves [.eq (.const 1) x3] [.le x3 (PVTerm.const 1).s0.pred] :=
            S12Proves.cut
              (S12Proves.weakL _ (S12Proves.exchR (S12Proves.weakR _ S12Proves.oneLePredS0One)))
              (S12Proves.exchL hsub)
          exact S12Proves.cut (S12Proves.exchR (S12Proves.weakR _ hsym1))
            (S12Proves.exchL (S12Proves.weakL _ hstep1))
        refine S12Proves.bExistsR (t := .const 1) h1lex ?_
        have hbod : (Formula.or (.eq (.var (2 : Fin 4)) .zero)
            (.and (.le (.const 1) (.var 0))
              (.and (.le (.var 0) (.var 2))
                (.le (.var 2) (PVTerm.var 0).s0.pred)))).subst0 (.const 1) =
            .or (.eq x3 .zero)
              (.and (.le (.const 1) (.const 1))
                (.and (.le (.const 1) x3) (.le x3 (PVTerm.const 1).s0.pred))) := by
          simp only [Formula.subst0, Formula.subst, PVTerm.subst_var_apply, PVTerm.subst_zero,
            pvTerm_subst_const, pvTerm_subst_pred, PVTerm.subst_s0, Fin.cons_zero, x3]
          rfl
        rw [hbod]
        refine S12Proves.orR2 ?_
        exact S12Proves.andR (S12Proves.weakL _ (S12Proves.leRefl (.const 1)))
          (S12Proves.andR h1lex hxle_pred)
      have hcut1 : S12Proves [.eq x3.div2 .zero] [goal3, .eq x3 (.const 1)] :=
        S12Proves.cut (S12Proves.exchR (S12Proves.weakR goal3 hcases))
          (S12Proves.exchL (S12Proves.weakL _ (S12Proves.exchR (S12Proves.weakR _ hsub0))))
      exact S12Proves.cut (S12Proves.exchR hcut1)
        (S12Proves.exchL (S12Proves.weakL _ hsub1))
    · -- Branch 2: `(1 ≤ p3 ∧ (p3 ≤ x3/2 ∧ x3/2 ≤ 2*p3 - 1)), p3 ≤ x3/2 ⊢ ∃ q ≤ x3, ...`
      -- Drop redundant `p3 ≤ x3/2`, then unpack the conjunction into
      -- `ctx3 = [p3 ≤ x3/2, x3/2 ≤ 2*p3 - 1, 1 ≤ p3]`.
      refine S12Proves.exchL (S12Proves.weakL _ ?_)
      refine S12Proves.andL (S12Proves.exchL (S12Proves.andL ?_))
      let ctx3 := [Formula.le p3 x3.div2, .le x3.div2 p3.s0.pred, .le (.const 1) p3]
      have h2ple : S12Proves ctx3 [.le p3.s0 x3] :=
        S12Proves.exchL (S12Proves.weakL _
          (S12Proves.exchL (S12Proves.weakL _ (S12Proves.s0LeOfLeDiv2 p3 x3))))
      have h1le2p : S12Proves ctx3 [.le (.const 1) p3.s0] :=
        S12Proves.weakL _ (S12Proves.weakL _ (S12Proves.oneLeS0 p3))
      have hxle4p : S12Proves ctx3 [.le x3 p3.s0.s0.pred] :=
        S12Proves.weakL _ (S12Proves.exchL (S12Proves.lePredS0Step p3 x3))
      refine S12Proves.bExistsR (t := p3.s0) h2ple ?_
      have hbod : (Formula.or (.eq (.var (2 : Fin 4)) .zero)
          (.and (.le (.const 1) (.var 0))
            (.and (.le (.var 0) (.var 2))
              (.le (.var 2) (PVTerm.var 0).s0.pred)))).subst0 p3.s0 =
          .or (.eq x3 .zero)
            (.and (.le (.const 1) p3.s0)
              (.and (.le p3.s0 x3) (.le x3 p3.s0.s0.pred))) := by
        simp only [Formula.subst0, Formula.subst, PVTerm.subst_var_apply, PVTerm.subst_zero,
          pvTerm_subst_const, pvTerm_subst_pred, PVTerm.subst_s0, Fin.cons_zero, x3]
        rfl
      rw [hbod]
      exact S12Proves.orR2 (S12Proves.andR h1le2p (S12Proves.andR h2ple hxle4p))

/-- Concrete polynomial-time witness extracted automatically from `s12_exists_halving_bound` by
Buss's witnessing theorem: there exists a Cobham / polynomial-time function `w : (Fin 1 → ℕ) → ℕ`
such that for every `x > 0`, `w ![x] ≤ x < 2 * w ![x]`. -/
theorem polyTime_halving_bound_witness :
    ∃ w : (Fin 1 → ℕ) → ℕ,
      Cobham w ∧
      ComputableInPolyTime w (encPi encNat) encNat ∧
      ∀ x : ℕ, 0 < x → 1 ≤ w ![x] ∧ w ![x] ≤ x ∧ x < 2 * w ![x] := by
  obtain ⟨w, hcob, hpoly, hspec⟩ := s12_exists_halving_bound.exists_polyTime_witness
  refine ⟨w, hcob, hpoly, fun x hx => ?_⟩
  obtain ⟨_, hhold⟩ := hspec ![x]
  simp only [Formula.Holds, PVTerm.eval_var, PVTerm.eval_zero, PVTerm.eval_const,
    PVTerm.eval_s0, PVTerm.eval_pred, Fin.cons_zero] at hhold
  rcases hhold with hx0 | ⟨h1, h2, h3⟩
  · exfalso
    change x = 0 at hx0
    omega
  · change 1 ≤ w ![x] at h1
    change w ![x] ≤ x at h2
    change x ≤ 2 * w ![x] - 1 at h3
    exact ⟨h1, h2, by omega⟩

end Cslib.Logic.BoundedArithmetic
