/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Languages.Probabilistic.QueriesWith

/-!
# Prefix Locality for Deterministic Oracle Runs

This module establishes prefix-locality lemmas for `Cslib.OracleComp.queriesWith`. If two answer
functions agree on the first `t` queries issued by an oracle computation `program` under the
first oracle, then both computations issue the exact same prefix of `t + 1` queries (when at least
`t + 1` queries are issued), and hence agree on all prefixes of length at most `t + 1`.

## Main results

* `CslibFrontier.OracleComp.queriesWith_take_succ_congr`: agreeing on the first `t` queries
  implies identical `(t + 1)`-prefixes of query transcripts.
* `CslibFrontier.OracleComp.queriesWith_take_congr`: agreeing on the first `t` queries implies
  identical `k`-prefixes for all `k ≤ t + 1`.
-/

public section

namespace CslibFrontier

namespace OracleComp

open Cslib

/-- If two answer functions agree on the first `t` queries made by `program` under `answer`,
then the first `t + 1` queries made by `program` under both answer functions are identical. -/
theorem queriesWith_take_succ_congr {ι α : Type} {spec : OracleSpec.{0, 0} ι}
    (answer answer' : (q : ι) → spec q) (program : Cslib.OracleComp spec α) :
    ∀ t : ℕ, (∀ i (hi : i < min t (Cslib.OracleComp.queriesWith answer program).length),
        answer' ((Cslib.OracleComp.queriesWith answer program)[i]'(lt_of_lt_of_le hi
          (Nat.min_le_right _ _))) =
        answer ((Cslib.OracleComp.queriesWith answer program)[i]'(lt_of_lt_of_le hi
          (Nat.min_le_right _ _)))) →
      (Cslib.OracleComp.queriesWith answer' program).take (t + 1) =
        (Cslib.OracleComp.queriesWith answer program).take (t + 1) := by
  induction program using PFunctor.FreeM.induction with
  | pure a =>
    intro t _
    simp
  | lift_bind q cont ih =>
    intro t h
    cases t with
    | zero =>
      change (q :: _).take 1 = (q :: _).take 1
      simp
    | succ t =>
      have h0 : answer' q = answer q := by
        have hpos : 0 < min (t + 1)
            (Cslib.OracleComp.queriesWith answer
              ((PFunctor.FreeM.lift q).bind cont)).length := by
          change 0 < min (t + 1)
            (Cslib.OracleComp.queriesWith answer (cont (answer q))).length.succ
          omega
        exact h 0 hpos
      change (q :: Cslib.OracleComp.queriesWith answer' (cont (answer' q))).take (t + 2) =
        (q :: Cslib.OracleComp.queriesWith answer (cont (answer q))).take (t + 2)
      rw [h0, List.take_succ_cons, List.take_succ_cons]
      congr 1
      refine ih (answer q) t fun i hi => ?_
      have hi' : i + 1 < min (t + 1)
          (Cslib.OracleComp.queriesWith answer ((PFunctor.FreeM.lift q).bind cont)).length := by
        change i + 1 < min (t + 1)
          (Cslib.OracleComp.queriesWith answer (cont (answer q))).length.succ
        omega
      exact h (i + 1) hi'

/-- If two answer functions agree on the first `t` queries made by `program` under `answer`,
then they agree on the first `k` queries for any `k ≤ t + 1`. -/
theorem queriesWith_take_congr {ι α : Type} {spec : OracleSpec.{0, 0} ι}
    (answer answer' : (q : ι) → spec q) (program : Cslib.OracleComp spec α)
    {t k : ℕ} (hk : k ≤ t + 1)
    (h : ∀ i (hi : i < min t (Cslib.OracleComp.queriesWith answer program).length),
      answer' ((Cslib.OracleComp.queriesWith answer program)[i]'(lt_of_lt_of_le hi
        (Nat.min_le_right _ _))) =
      answer ((Cslib.OracleComp.queriesWith answer program)[i]'(lt_of_lt_of_le hi
        (Nat.min_le_right _ _)))) :
    (Cslib.OracleComp.queriesWith answer' program).take k =
      (Cslib.OracleComp.queriesWith answer program).take k := by
  have hsucc := queriesWith_take_succ_congr answer answer' program t h
  have htake := congrArg (List.take k) hsucc
  simpa [List.take_take, Nat.min_eq_left hk] using htake

end OracleComp

end CslibFrontier
