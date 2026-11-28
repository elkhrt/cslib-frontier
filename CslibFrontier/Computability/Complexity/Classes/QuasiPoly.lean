module

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Classes.Time

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quasipolynomial Time (`QP`), Quasipolynomial Reductions, and Quasi-NP-Hardness

This module defines the deterministic quasipolynomial time complexity class
`QP = ⋃ c, DTIME(2 ^ (log₂ n + 1) ^ c)` over multi-tape Turing machines, together with
deterministic quasipolynomial-time many-one reductions between promise problems
(`QuasiPolyReducible`) and `QuasiNPHard` promise problems.

## Main definitions

* `CslibFrontier.Complexity.QP`: deterministic quasipolynomial time
  `⋃ c, DTIME(2 ^ (log₂ n + 1) ^ c)`.
* `CslibFrontier.Complexity.QuasiPolyReducible`: deterministic quasipolynomial-time many-one
  reducibility between promise problems.
* `CslibFrontier.Complexity.QuasiNPHard`: promise problems to which every language in `NP` reduces
  in deterministic quasipolynomial time.

## Main results

* `CslibFrontier.Complexity.QP_eq_iUnion_DTIME_log`: equivalence with
  `⋃ c, DTIME(2 ^ (log₂ n) ^ c)`.
* `CslibFrontier.Complexity.P_subset_QP`: deterministic polynomial time is contained in `QP`.
* `CslibFrontier.Complexity.QuasiPolyReducible.comp_polyLeft`,
  `CslibFrontier.Complexity.QuasiPolyReducible.comp_polyRight`: composition of quasipolynomial-time
  reductions with polynomial-time reductions on either side.
* `CslibFrontier.Complexity.QuasiNPHard.NP_subset_QP_of_mem_PromiseP`: if a `QuasiNPHard` promise
  problem lies in `PromiseP`, then `NP ⊆ QP`.
* `CslibFrontier.Complexity.QuasiNPHard.notMem_PromiseP`: assuming `NP ⊈ QP`, no `QuasiNPHard`
  promise problem belongs to `PromiseP`.
-/

public section

namespace CslibFrontier.Complexity

open Cslib.Complexity Turing.MultiTapeTM Filter

/-- Quasipolynomial deterministic time `QP = ⋃ c, DTIME(2 ^ (log₂ n + 1) ^ c)`. -/
def QP {α : Type*} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ c : ℕ, DTIME enc fun n => 2 ^ (Nat.log 2 n + 1) ^ c

/-- Membership characterization for `QP`. -/
theorem mem_QP_iff {α : Type*} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ QP enc ↔ ∃ c : ℕ, A ∈ DTIME enc (fun n => 2 ^ (Nat.log 2 n + 1) ^ c) := by
  simp [QP]

/-- `QP` coincides with `⋃ c, DTIME(2 ^ (log₂ n) ^ c)`. -/
theorem QP_eq_iUnion_DTIME_log {α : Type*} (enc : α ↪ List Bool) :
    QP enc = ⋃ c : ℕ, DTIME enc fun n => 2 ^ (Nat.log 2 n) ^ c := by
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun c => Set.subset_iUnion_of_subset (c + 1) ?_
    refine DTIME_mono_of_eventually_le ?_
    rw [Filter.eventually_atTop]
    refine ⟨2 ^ (2 ^ c), fun n hn => Nat.pow_le_pow_right (by omega) ?_⟩
    have hn0 : n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (pow_pos (by omega) _) hn)
    have hlog : 2 ^ c ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by omega) hn0).2 hn
    have hlog1 : 1 ≤ Nat.log 2 n := le_trans Nat.one_le_two_pow hlog
    calc (Nat.log 2 n + 1) ^ c
        ≤ (2 * Nat.log 2 n) ^ c := Nat.pow_le_pow_left (by omega) c
      _ = 2 ^ c * (Nat.log 2 n) ^ c := Nat.mul_pow 2 _ c
      _ ≤ Nat.log 2 n * (Nat.log 2 n) ^ c := Nat.mul_le_mul_right _ hlog
      _ = (Nat.log 2 n) ^ (c + 1) := by rw [pow_succ']
  · refine Set.iUnion_subset fun c => Set.subset_iUnion_of_subset c ?_
    exact DTIME_mono fun n => Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left (by omega) c)

/-- Every language in deterministic polynomial time `P` belongs to `QP`. -/
theorem P_subset_QP {α : Type} (enc : α ↪ List Bool) : P enc ⊆ QP enc := by
  intro A hA
  obtain ⟨f, hf, hiff⟩ := mem_P.1 hA
  obtain ⟨T, S, hT, hS, hfO⟩ := hf.exists_computableInO
  obtain ⟨cT, dT, hTle⟩ := hT.exists_le
  obtain ⟨cS, dS, hSle⟩ := hS.exists_le
  set c := max cT cS + 1
  set d := max dT dS
  have hAeq : A = {a | f a = true} := Set.ext hiff
  have hmem : A ∈ DTIME enc (fun n => c * (n + 1) ^ d) := by
    rw [hAeq]
    refine setOf_mem_DTIME_of_computableInO
      (hfO.mono_le (T' := fun a => c * ((enc a).length + 1) ^ d)
        (S' := fun a => c * ((enc a).length + 1) ^ d) ?_ ?_)
      (fun _ => le_rfl)
    · intro a
      exact (hTle a).trans (Nat.mul_le_mul (le_trans (le_max_left _ _) (Nat.le_succ _))
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
    · intro a
      exact (hSle a).trans (Nat.mul_le_mul (le_trans (le_max_right _ _) (Nat.le_succ _))
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
  rw [mem_QP_iff]
  refine ⟨d + 1, DTIME_mono_of_eventually_le ?_ hmem⟩
  rw [Filter.eventually_atTop]
  refine ⟨2 ^ (c + d + 2), fun n hn => ?_⟩
  have hn0 : n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (pow_pos (by omega) _) hn)
  have hlog : c + d + 2 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by omega) hn0).2 hn
  have hL : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
  have hc : c ≤ 2 ^ (Nat.log 2 n + 1) := le_trans (by omega) Nat.lt_two_pow_self.le
  calc c * (n + 1) ^ d
      ≤ 2 ^ (Nat.log 2 n + 1) * (2 ^ (Nat.log 2 n + 1)) ^ d :=
        Nat.mul_le_mul hc (Nat.pow_le_pow_left hL d)
    _ = 2 ^ ((d + 1) * (Nat.log 2 n + 1)) := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ 2 ^ ((Nat.log 2 n + 1) ^ (d + 1)) := by
        refine Nat.pow_le_pow_right (by omega) ?_
        have h1 : d + 1 ≤ (Nat.log 2 n + 1) ^ d := by
          rcases Nat.eq_zero_or_pos d with hd0 | hd
          · rw [hd0]; simp
          · exact le_trans (by omega) (Nat.le_self_pow (by omega) _)
        rw [pow_succ]
        exact Nat.mul_le_mul_right _ h1

/-- A deterministic quasipolynomial-time many-one reduction between promise problems: `f` is
computable in time and charged space `O(2 ^ (D * (log₂ |encA a| + 1) ^ E))` and preserves YES and
NO instances. -/
def QuasiPolyReducible {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (X : PromiseProblem α) (Y : PromiseProblem β) : Prop :=
  ∃ (f : α → β) (C D E : ℕ),
    ComputableInO f encA encB
      (fun a => C * 2 ^ (D * (Nat.log 2 (encA a).length + 1) ^ E))
      (fun a => C * 2 ^ (D * (Nat.log 2 (encA a).length + 1) ^ E)) ∧
    Set.MapsTo f X.yes Y.yes ∧ Set.MapsTo f X.no Y.no

/-- Unfolding characterization of `QuasiPolyReducible`. -/
theorem quasiPolyReducible_iff {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {X : PromiseProblem α} {Y : PromiseProblem β} :
    QuasiPolyReducible encA encB X Y ↔
      ∃ (f : α → β) (C D E : ℕ),
        ComputableInO f encA encB
          (fun a => C * 2 ^ (D * (Nat.log 2 (encA a).length + 1) ^ E))
          (fun a => C * 2 ^ (D * (Nat.log 2 (encA a).length + 1) ^ E)) ∧
        Set.MapsTo f X.yes Y.yes ∧ Set.MapsTo f X.no Y.no := by
  rfl

/-- A promise problem `Y` is Quasi-NP-hard if every problem in `NP` reduces to `Y` via a
deterministic quasipolynomial-time many-one reduction. -/
def QuasiNPHard {β : Type} (encB : β ↪ List Bool) (Y : PromiseProblem β) : Prop :=
  ∀ {α : Type} (encA : α ↪ List Bool) (A : Set α), A ∈ NP encA →
    QuasiPolyReducible encA encB (PromiseProblem.ofSet A) Y

/-- Unfolding characterization of `QuasiNPHard`. -/
theorem quasiNPHard_iff {β : Type} {encB : β ↪ List Bool} {Y : PromiseProblem β} :
    QuasiNPHard encB Y ↔
      ∀ {α : Type} (encA : α ↪ List Bool) (A : Set α), A ∈ NP encA →
        QuasiPolyReducible encA encB (PromiseProblem.ofSet A) Y := by
  rfl

private lemma log_poly_le (c d L : ℕ) :
    Nat.log 2 (c * (L + 1) ^ d) + 1 ≤
      (Nat.log 2 c + d + 2) * (Nat.log 2 L + 1) := by
  have h1 : c * (L + 1) ^ d < 2 ^ (Nat.log 2 c + 1 + d * (Nat.log 2 L + 1)) := by
    have hc : c < 2 ^ (Nat.log 2 c + 1) := Nat.lt_pow_succ_log_self (by omega) c
    have hL : L + 1 ≤ 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by omega) L
    have hLd : (L + 1) ^ d ≤ 2 ^ (d * (Nat.log 2 L + 1)) := by
      rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left hL d
    rw [pow_add]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hc (pow_pos (by omega) _))
      (Nat.mul_le_mul_left _ hLd)
  have hlog : Nat.log 2 (c * (L + 1) ^ d) < Nat.log 2 c + 1 + d * (Nat.log 2 L + 1) := by
    rcases Nat.eq_zero_or_pos (c * (L + 1) ^ d) with h0 | hpos
    · rw [h0, Nat.log_zero_right]; omega
    · exact (Nat.log_lt_iff_lt_pow (by omega) (Nat.ne_of_gt hpos)).2 h1
  have hle : Nat.log 2 c + 1 + d * (Nat.log 2 L + 1) ≤
      (Nat.log 2 c + d + 2) * (Nat.log 2 L + 1) := by
    have : 1 ≤ Nat.log 2 L + 1 := Nat.succ_pos _
    nlinarith
  omega

private lemma poly_le_two_pow_log (c d L : ℕ) :
    c * (L + 1) ^ d ≤ c * 2 ^ (d * (Nat.log 2 L + 1)) := by
  have hL : L + 1 ≤ 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by omega) L
  have hLd : (L + 1) ^ d ≤ 2 ^ (d * (Nat.log 2 L + 1)) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hL d
  exact Nat.mul_le_mul_left c hLd

/-- Pre-composing a quasipolynomial-time reduction with a polynomial-time reduction yields a
quasipolynomial-time reduction. -/
theorem QuasiPolyReducible.comp_polyLeft {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {X : PromiseProblem α} {Y : PromiseProblem β} {Z : PromiseProblem γ}
    (hXY : PromiseProblem.PolyTimeReducible encA encB X Y)
    (hYZ : QuasiPolyReducible encB encC Y Z) :
    QuasiPolyReducible encA encC X Z := by
  obtain ⟨g, hg, hgyes, hgno⟩ := hXY
  obtain ⟨f, C, D, E, hf, hfyes, hfno⟩ := hYZ
  obtain ⟨Tg, Sg, hTg, hSg, hgO⟩ := hg.exists_computableInO
  obtain ⟨cT, dT, hTle⟩ := hTg.exists_le
  obtain ⟨cS, dS, hSle⟩ := hSg.exists_le
  obtain ⟨cL, hLle⟩ := hgO.length_le
  have hlen (a : α) : (encB (g a)).length ≤ (cL * (cS + 1)) * ((encA a).length + 1) ^ dS := by
    have h1 := hLle a
    have h2 := hSle a
    have h3 : 1 ≤ ((encA a).length + 1) ^ dS := Nat.one_le_pow _ _ (Nat.succ_pos _)
    nlinarith
  set K := Nat.log 2 (cL * (cS + 1)) + dS + 2
  set E' := max E 1
  set D' := max (D * K ^ E) (max dT dS)
  set C' := cT + cS + C + 1
  have hcomp := hf.comp hgO
  refine ⟨f ∘ g, C', D', E', hcomp.mono_le (fun a => ?_) (fun a => ?_),
    hfyes.comp hgyes, hfno.comp hgno⟩
  · set L := (encA a).length
    have hlogg : Nat.log 2 (encB (g a)).length + 1 ≤ K * (Nat.log 2 L + 1) :=
      (Nat.add_le_add_right (Nat.log_mono_right (hlen a)) 1).trans (log_poly_le _ dS L)
    have hpowE : (Nat.log 2 (encB (g a)).length + 1) ^ E ≤ K ^ E * (Nat.log 2 L + 1) ^ E' := by
      calc (Nat.log 2 (encB (g a)).length + 1) ^ E
          ≤ (K * (Nat.log 2 L + 1)) ^ E := Nat.pow_le_pow_left hlogg E
        _ = K ^ E * (Nat.log 2 L + 1) ^ E := Nat.mul_pow _ _ _
        _ ≤ K ^ E * (Nat.log 2 L + 1) ^ E' :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left E 1))
    have h1 : Tg a ≤ cT * 2 ^ (D' * (Nat.log 2 L + 1) ^ E') := by
      calc Tg a ≤ cT * (L + 1) ^ dT := hTle a
        _ ≤ cT * 2 ^ (dT * (Nat.log 2 L + 1)) := poly_le_two_pow_log cT dT L
        _ ≤ cT * 2 ^ (D' * (Nat.log 2 L + 1) ^ E') := by
            refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ?_)
            have hle1 : Nat.log 2 L + 1 ≤ (Nat.log 2 L + 1) ^ E' :=
              Nat.le_self_pow (by omega) _
            exact Nat.mul_le_mul (le_trans (le_max_left dT dS) (le_max_right _ _)) hle1
    have h2 : C * 2 ^ (D * (Nat.log 2 (encB (g a)).length + 1) ^ E) ≤
        C * 2 ^ (D' * (Nat.log 2 L + 1) ^ E') := by
      refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ?_)
      calc D * (Nat.log 2 (encB (g a)).length + 1) ^ E
          ≤ D * (K ^ E * (Nat.log 2 L + 1) ^ E') := Nat.mul_le_mul_left D hpowE
        _ = (D * K ^ E) * (Nat.log 2 L + 1) ^ E' := (mul_assoc _ _ _).symm
        _ ≤ D' * (Nat.log 2 L + 1) ^ E' := Nat.mul_le_mul_right _ (le_max_left _ _)
    have hadd : cT + C ≤ C' := by omega
    calc Tg a + C * 2 ^ (D * (Nat.log 2 (encB (g a)).length + 1) ^ E)
        ≤ cT * 2 ^ (D' * (Nat.log 2 L + 1) ^ E') + C * 2 ^ (D' * (Nat.log 2 L + 1) ^ E') :=
          Nat.add_le_add h1 h2
      _ = (cT + C) * 2 ^ (D' * (Nat.log 2 L + 1) ^ E') := (Nat.add_mul _ _ _).symm
      _ ≤ C' * 2 ^ (D' * (Nat.log 2 L + 1) ^ E') := Nat.mul_le_mul_right _ hadd
  · set L := (encA a).length
    have hlogg : Nat.log 2 (encB (g a)).length + 1 ≤ K * (Nat.log 2 L + 1) :=
      (Nat.add_le_add_right (Nat.log_mono_right (hlen a)) 1).trans (log_poly_le _ dS L)
    have hpowE : (Nat.log 2 (encB (g a)).length + 1) ^ E ≤ K ^ E * (Nat.log 2 L + 1) ^ E' := by
      calc (Nat.log 2 (encB (g a)).length + 1) ^ E
          ≤ (K * (Nat.log 2 L + 1)) ^ E := Nat.pow_le_pow_left hlogg E
        _ = K ^ E * (Nat.log 2 L + 1) ^ E := Nat.mul_pow _ _ _
        _ ≤ K ^ E * (Nat.log 2 L + 1) ^ E' :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left E 1))
    have h1 : Sg a ≤ cS * 2 ^ (D' * (Nat.log 2 L + 1) ^ E') := by
      calc Sg a ≤ cS * (L + 1) ^ dS := hSle a
        _ ≤ cS * 2 ^ (dS * (Nat.log 2 L + 1)) := poly_le_two_pow_log cS dS L
        _ ≤ cS * 2 ^ (D' * (Nat.log 2 L + 1) ^ E') := by
            refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ?_)
            have hle1 : Nat.log 2 L + 1 ≤ (Nat.log 2 L + 1) ^ E' :=
              Nat.le_self_pow (by omega) _
            exact Nat.mul_le_mul (le_trans (le_max_right dT dS) (le_max_right _ _)) hle1
    have h2 : C * 2 ^ (D * (Nat.log 2 (encB (g a)).length + 1) ^ E) ≤
        C * 2 ^ (D' * (Nat.log 2 L + 1) ^ E') := by
      refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ?_)
      calc D * (Nat.log 2 (encB (g a)).length + 1) ^ E
          ≤ D * (K ^ E * (Nat.log 2 L + 1) ^ E') := Nat.mul_le_mul_left D hpowE
        _ = (D * K ^ E) * (Nat.log 2 L + 1) ^ E' := (mul_assoc _ _ _).symm
        _ ≤ D' * (Nat.log 2 L + 1) ^ E' := Nat.mul_le_mul_right _ (le_max_left _ _)
    have hadd : cS + C ≤ C' := by omega
    calc Sg a + C * 2 ^ (D * (Nat.log 2 (encB (g a)).length + 1) ^ E)
        ≤ cS * 2 ^ (D' * (Nat.log 2 L + 1) ^ E') + C * 2 ^ (D' * (Nat.log 2 L + 1) ^ E') :=
          Nat.add_le_add h1 h2
      _ = (cS + C) * 2 ^ (D' * (Nat.log 2 L + 1) ^ E') := (Nat.add_mul _ _ _).symm
      _ ≤ C' * 2 ^ (D' * (Nat.log 2 L + 1) ^ E') := Nat.mul_le_mul_right _ hadd

/-- Post-composing a quasipolynomial-time reduction with a polynomial-time reduction yields a
quasipolynomial-time reduction. -/
theorem QuasiPolyReducible.comp_polyRight {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {X : PromiseProblem α} {Y : PromiseProblem β} {Z : PromiseProblem γ}
    (hXY : QuasiPolyReducible encA encB X Y)
    (hYZ : PromiseProblem.PolyTimeReducible encB encC Y Z) :
    QuasiPolyReducible encA encC X Z := by
  obtain ⟨f, C, D, E, hf, hfyes, hfno⟩ := hXY
  obtain ⟨g, hg, hgyes, hgno⟩ := hYZ
  obtain ⟨Tg, Sg, hTg, hSg, hgO⟩ := hg.exists_computableInO
  obtain ⟨cT, dT, hTle⟩ := hTg.exists_le
  obtain ⟨cS, dS, hSle⟩ := hSg.exists_le
  obtain ⟨cL, hLle⟩ := hf.length_le
  set d := max dT dS + 1
  set M := cL * (C + 1) + 1
  set C' := C + (cT + cS) * M ^ d
  set D' := D * d
  have hcomp := hgO.comp hf
  have hbound (c0 d0 : ℕ) (hc0 : c0 ≤ cT + cS) (hd0 : d0 ≤ d) (a : α) :
      C * 2 ^ (D * (Nat.log 2 (encA a).length + 1) ^ E) +
        c0 * ((encB (f a)).length + 1) ^ d0 ≤
      C' * 2 ^ (D' * (Nat.log 2 (encA a).length + 1) ^ E) := by
    set P := 2 ^ (D * (Nat.log 2 (encA a).length + 1) ^ E)
    have hP1 : 1 ≤ P := Nat.one_le_two_pow
    have hPpow : P ^ d = 2 ^ (D' * (Nat.log 2 (encA a).length + 1) ^ E) := by
      dsimp only [P, D']
      rw [← pow_mul, mul_right_comm]
    have hlen : (encB (f a)).length + 1 ≤ M * P := by
      have h := hLle a
      have : C * P + 1 ≤ (C + 1) * P := by nlinarith
      calc (encB (f a)).length + 1 ≤ cL * (C * P + 1) + 1 := Nat.add_le_add_right h 1
        _ ≤ cL * ((C + 1) * P) + P := Nat.add_le_add (Nat.mul_le_mul_left _ this) hP1
        _ = M * P := by dsimp only [M]; ring
    have hpow : ((encB (f a)).length + 1) ^ d0 ≤ M ^ d * P ^ d := by
      have h1 : ((encB (f a)).length + 1) ^ d0 ≤ (M * P) ^ d0 := Nat.pow_le_pow_left hlen d0
      have h2 : (M * P) ^ d0 ≤ (M * P) ^ d :=
        Nat.pow_le_pow_right (Nat.mul_pos (by omega) hP1) hd0
      exact (h1.trans h2).trans_eq (Nat.mul_pow M P d)
    have hPd : P ≤ P ^ d := Nat.le_self_pow (by omega) P
    rw [← hPpow]
    calc C * P + c0 * ((encB (f a)).length + 1) ^ d0
        ≤ C * P ^ d + (cT + cS) * (M ^ d * P ^ d) :=
          Nat.add_le_add (Nat.mul_le_mul_left C hPd) (Nat.mul_le_mul hc0 hpow)
      _ = C' * P ^ d := by dsimp only [C']; ring
  refine ⟨g ∘ f, C', D', E, hcomp.mono_le (fun a => ?_) (fun a => ?_),
    hgyes.comp hfyes, hgno.comp hfno⟩
  · exact (Nat.add_le_add_left (hTle (f a)) _).trans
      (hbound cT dT (Nat.le_add_right _ _) (le_trans (le_max_left _ _) (Nat.le_succ _)) a)
  · exact (Nat.add_le_add_left (hSle (f a)) _).trans
      (hbound cS dS (Nat.le_add_left _ _) (le_trans (le_max_right _ _) (Nat.le_succ _)) a)

/-- Quasi-NP-hardness transfers along polynomial-time promise reductions. -/
theorem QuasiNPHard.trans_poly {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {X : PromiseProblem α} {Y : PromiseProblem β}
    (hX : QuasiNPHard encA X) (hXY : PromiseProblem.PolyTimeReducible encA encB X Y) :
    QuasiNPHard encB Y :=
  fun encC A hA => (hX encC A hA).comp_polyRight hXY

/-- A quasipolynomial-time reduction from an `NP`-hard decision problem establishes
`QuasiNPHard`. -/
theorem quasiNPHard_of_npHard {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {Y : PromiseProblem β}
    (hA : NPHard encA A) (hAY : QuasiPolyReducible encA encB (PromiseProblem.ofSet A) Y) :
    QuasiNPHard encB Y :=
  fun encC C hC => hAY.comp_polyLeft (PromiseProblem.polyTimeReducible_ofSet_iff.2 (hA encC C hC))

/-- If a `QuasiNPHard` promise problem is decided in polynomial time (`Y ∈ PromiseP`), then
`NP ⊆ QP` for every encoding of instances. -/
theorem QuasiNPHard.NP_subset_QP_of_mem_PromiseP {β : Type} {encB : β ↪ List Bool}
    {Y : PromiseProblem β} (hY : QuasiNPHard encB Y) (hP : Y ∈ PromiseP encB)
    {α : Type} (encA : α ↪ List Bool) : NP encA ⊆ QP encA := by
  intro A hA
  obtain ⟨dec, hdec, hdecYes, hdecNo⟩ := mem_PromiseP_iff.1 hP
  have hred : QuasiPolyReducible encA encBool (PromiseProblem.ofSet A)
      (PromiseProblem.ofSet {true}) :=
    (hY encA A hA).comp_polyRight ⟨dec, hdec,
      fun b hb => hdecYes b hb,
      fun b hb htrue => by simp [hdecNo b hb] at htrue⟩
  obtain ⟨g, C, D, E, hg, hgyes, hgno⟩ := hred
  have hAeq : A = {a | g a = true} := by
    ext a
    constructor
    · intro ha; exact hgyes ha
    · intro hga
      by_contra ha
      exact hgno ha hga
  have hmem : A ∈ DTIME encA (fun n => C * 2 ^ (D * (Nat.log 2 n + 1) ^ E)) := by
    rw [hAeq]
    exact setOf_mem_DTIME_of_computableInO hg (fun _ => le_rfl)
  refine Set.mem_iUnion.2 ⟨E + 2, DTIME_mono_of_eventually_le ?_ hmem⟩
  rw [Filter.eventually_atTop]
  refine ⟨2 ^ (C + D + 2), fun n hn => ?_⟩
  have hn0 : n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (pow_pos (by omega) _) hn)
  have hlog : C + D + 2 ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by omega) hn0).2 hn
  have hpowC : C ≤ 2 ^ (Nat.log 2 n + 1) :=
    le_trans (by omega) (Nat.lt_two_pow_self.le)
  calc C * 2 ^ (D * (Nat.log 2 n + 1) ^ E)
      ≤ 2 ^ (Nat.log 2 n + 1) * 2 ^ (D * (Nat.log 2 n + 1) ^ E) :=
        Nat.mul_le_mul_right _ hpowC
    _ = 2 ^ ((Nat.log 2 n + 1) + D * (Nat.log 2 n + 1) ^ E) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ ((Nat.log 2 n + 1) ^ (E + 2)) := by
        refine Nat.pow_le_pow_right (by omega) ?_
        have h1 : 1 ≤ (Nat.log 2 n + 1) ^ E := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have h2 : Nat.log 2 n + 1 ≤ (Nat.log 2 n + 1) ^ (E + 1) := by
          rw [pow_succ']
          exact Nat.le_mul_of_pos_right _ h1
        have h3 : (Nat.log 2 n + 1) ^ E ≤ (Nat.log 2 n + 1) ^ (E + 1) := by
          rw [pow_succ']
          exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        have h4 : (D + 1) * (Nat.log 2 n + 1) ^ (E + 1) ≤ (Nat.log 2 n + 1) ^ (E + 2) := by
          conv_rhs => rw [show E + 2 = (E + 1) + 1 from rfl, pow_succ']
          exact Nat.mul_le_mul_right _ (by omega)
        calc Nat.log 2 n + 1 + D * (Nat.log 2 n + 1) ^ E
            ≤ (Nat.log 2 n + 1) ^ (E + 1) + D * (Nat.log 2 n + 1) ^ (E + 1) :=
              Nat.add_le_add h2 (Nat.mul_le_mul_left D h3)
          _ = (D + 1) * (Nat.log 2 n + 1) ^ (E + 1) := by ring
          _ ≤ (Nat.log 2 n + 1) ^ (E + 2) := h4

/-- Assuming `NP ⊈ QP`, no `QuasiNPHard` promise problem belongs to `PromiseP`. -/
theorem QuasiNPHard.notMem_PromiseP {β : Type} {encB : β ↪ List Bool}
    {Y : PromiseProblem β} (hY : QuasiNPHard encB Y)
    {α : Type} {encA : α ↪ List Bool} (hNP : ¬ NP encA ⊆ QP encA) :
    Y ∉ PromiseP encB :=
  fun hP => hNP (hY.NP_subset_QP_of_mem_PromiseP hP encA)

end CslibFrontier.Complexity
