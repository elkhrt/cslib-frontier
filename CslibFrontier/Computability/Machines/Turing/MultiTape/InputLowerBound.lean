module

public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Mathlib.Data.Set.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.InputPrefix

/-!
# Input-Prefix Time Lower Bounds for Deterministic Multi-Tape Turing Machines

Because a deterministic multi-tape Turing machine starts with its read-only input head at the
first symbol and moves at most one cell per transition, any computation halting within `|x|`
steps on an input `x` produces the same halting output on every extension `x ++ y`.

Consequently, whenever an input `x` admits an extension `x ++ y` on which the machine produces a
different output (or changes acceptance with respect to any accepting output set), the machine
must take strictly more than `|x|` steps on `x`.

## Main results

* `CslibFrontier.Turing.MultiTapeTM.computes_unique`: determinism of `Turing.MultiTapeTM.Computes`.
* `CslibFrontier.Turing.MultiTapeTM.computes_append_of_runsInTime_le`: halting within `|x|` steps
  preserves computed outputs under arbitrary right extensions `x ++ y`.
* `CslibFrontier.Turing.MultiTapeTM.length_lt_of_runsInTime_of_computes_ne`: distinguishing an
  input `x` from an extension `x ++ y` requires strictly more than `|x|` steps on `x`.
* `CslibFrontier.Turing.MultiTapeTM.length_lt_of_runsInTime_of_distinguishes`: language-level
  input-reading lower bound for any acceptance set `accept : Set (List Symbol)`.
-/

public section

namespace CslibFrontier.Turing.MultiTapeTM

open _root_.Turing

variable {k : ℕ} {Symbol State : Type*}

/-- A deterministic multi-tape Turing machine produces at most one halting output on any input. -/
theorem computes_unique {tm : MultiTapeTM k Symbol State} {w out₁ out₂ : List Symbol}
    (h₁ : tm.Computes w out₁) (h₂ : tm.Computes w out₂) : out₁ = out₂ := by
  obtain ⟨u₁, hhalt₁, hout₁⟩ := h₁
  obtain ⟨u₂, hhalt₂, hout₂⟩ := h₂
  rcases le_total u₁ u₂ with hle | hle
  · have heq := tm.runFrom_eq_of_halt (tm.initCfg w) hle hhalt₁
    rw [← hout₁, ← hout₂, heq]
  · have heq := tm.runFrom_eq_of_halt (tm.initCfg w) hle hhalt₂
    rw [← hout₁, ← hout₂, heq]

/-- If a deterministic multi-tape Turing machine halts on `x` within `t ≤ x.length` steps and
computes `out`, then it computes the same output `out` on every extension `x ++ y`. -/
theorem computes_append_of_runsInTime_le {tm : MultiTapeTM k Symbol State}
    {x y out : List Symbol} {t : ℕ}
    (ht : t ≤ x.length) (hrun : tm.RunsInTime x t) (hcomp : tm.Computes x out) :
    tm.Computes (x ++ y) out := by
  have hhalt : (tm.runFrom (tm.initCfg x) t).Halted :=
    _root_.Turing.MultiTapeTM.runsInTime_iff_halted.mp hrun
  have hout : (tm.runFrom (tm.initCfg x) t).output = out :=
    computes_unique ⟨t, hhalt, rfl⟩ hcomp
  have hm := _root_.Turing.MultiTapeTM.matches_runFrom_append tm x y ht
  exact ⟨t, hm.state.symm.trans hhalt, hm.output.symm.trans hout⟩

/-- If a deterministic multi-tape Turing machine computes different outputs on `x` and `x ++ y`,
then any time bound `t` on `x` satisfies `x.length < t`. -/
theorem length_lt_of_runsInTime_of_computes_ne {tm : MultiTapeTM k Symbol State}
    {x y out₁ out₂ : List Symbol} {t : ℕ}
    (h₁ : tm.Computes x out₁) (h₂ : tm.Computes (x ++ y) out₂)
    (hne : out₁ ≠ out₂) (hrun : tm.RunsInTime x t) : x.length < t := by
  by_contra hle
  push Not at hle
  exact hne (computes_unique (computes_append_of_runsInTime_le hle hrun h₁) h₂)

/-- If a deterministic multi-tape Turing machine halts on `x` within `t ≤ x.length` steps, then
membership of `x` and `x ++ y` in the language accepted via any output set `accept` coincide. -/
theorem mem_accept_iff_append_of_runsInTime_le {tm : MultiTapeTM k Symbol State}
    {accept : Set (List Symbol)} {x y : List Symbol} {t : ℕ}
    (ht : t ≤ x.length) (hrun : tm.RunsInTime x t) :
    (∃ out ∈ accept, tm.Computes x out) ↔ (∃ out ∈ accept, tm.Computes (x ++ y) out) := by
  have hhalt : (tm.runFrom (tm.initCfg x) t).Halted :=
    _root_.Turing.MultiTapeTM.runsInTime_iff_halted.mp hrun
  let out := (tm.runFrom (tm.initCfg x) t).output
  have hx : tm.Computes x out := ⟨t, hhalt, rfl⟩
  have hxy : tm.Computes (x ++ y) out := computes_append_of_runsInTime_le ht hrun hx
  constructor
  · rintro ⟨out', hout', hcomp'⟩
    rw [computes_unique hcomp' hx] at hout'
    exact ⟨out, hout', hxy⟩
  · rintro ⟨out', hout', hcomp'⟩
    rw [computes_unique hcomp' hxy] at hout'
    exact ⟨out, hout', hx⟩

/-- If a deterministic multi-tape Turing machine distinguishes `x` from an extension `x ++ y`
with respect to an accepting output set `accept`, then every time bound `t` on `x` satisfies
`x.length < t`. -/
theorem length_lt_of_runsInTime_of_distinguishes {tm : MultiTapeTM k Symbol State}
    {accept : Set (List Symbol)} {x y : List Symbol} {t : ℕ}
    (hdist : ¬ ((∃ out ∈ accept, tm.Computes x out) ↔ (∃ out ∈ accept, tm.Computes (x ++ y) out)))
    (hrun : tm.RunsInTime x t) : x.length < t := by
  by_contra hle
  push Not at hle
  exact hdist (mem_accept_iff_append_of_runsInTime_le hle hrun)

end CslibFrontier.Turing.MultiTapeTM
