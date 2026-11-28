module

public import CslibFrontier.Languages.Probabilistic.Basic
public import CslibFrontier.Languages.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Probability.Product
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Static Randomized Cell-Probe Data Structures and Trial-and-Verify Amplification

Formalizes static randomized cell-probe data structures on top of `Cslib.ProbComp` and
`Cslib.ProbOracleComp`, including worst-case, strong average-case, and weak average-case success
probabilities, memory-slice lifting (`StaticDS.liftQuery`), multi-cell reads, and repeated
trial-and-verify amplification (`repeatVerify`) with exact query-budget and success-probability
guarantees.

## Main definitions

* `CslibFrontier.DataStructure.MemSpec`: oracle interface reading `s` cells of type `Cell`.
* `CslibFrontier.DataStructure.StaticDS`: static randomized cell-probe data structure with
  explicit memory size `space`, probe bound `queryTime`, randomized preprocessing, and bounded
  query program.
* `CslibFrontier.DataStructure.StaticDS.evalMem`, `StaticDS.eval`, `StaticDS.pointSuccessProb`,
  `StaticDS.allQueriesSuccessProb`, `StaticDS.strongSuccessProb`, `StaticDS.weakSuccessProb`:
  evaluation semantics and worst-case / average-case accuracy measures.
* `CslibFrontier.DataStructure.StaticDS.liftQuery`, `StaticDS.readCell`, `StaticDS.readCells`:
  memory-layout combinators preserving probe bounds.
* `CslibFrontier.DataStructure.repeatVerify`: `r`-round candidate-and-verify oracle combinator.

## Main results

* `CslibFrontier.DataStructure.StaticDS.isQueryBounded_liftQuery`,
  `CslibFrontier.DataStructure.StaticDS.evalWith_liftQuery`: probe-count and semantic
  soundness of memory-slice reindexing.
* `CslibFrontier.DataStructure.isQueryBounded_repeatVerify`,
  `CslibFrontier.DataStructure.repeatVerify_success_ge`: probe budget and success-probability
  lower bound `1 - (1 - p_good)^r - r * p_false` for repeated trial-and-verify amplification.
* `CslibFrontier.DataStructure.reverse_markov_finset`: reverse Markov inequality on finite types.
-/

public section

namespace CslibFrontier.DataStructure

open Cslib Finset
open scoped ENNReal

section StaticDataStructures

/-- Memory-read oracle interface for a static data structure with `s` cells of type `Cell`. -/
abbrev MemSpec (s : ℕ) (Cell : Type) : OracleSpec (Fin s) := fun _ ↦ Cell

/-- A static randomized cell-probe data structure over cell alphabet `Cell`.
Preprocessing produces `space` memory cells via a `ProbComp` program, and each query runs a
`ProbOracleComp` program against read-only memory making at most `queryTime` cell probes on every
execution path. -/
structure StaticDS (Input Query Output Cell : Type) where
  /-- Number of memory cells stored by preprocessing. -/
  space : ℕ
  /-- Worst-case number of cell probes performed during a query. -/
  queryTime : ℕ
  /-- Randomized preprocessing producing `space` memory cells. -/
  preprocess : Input → ProbComp (Fin space → Cell)
  /-- Randomized cell-probe query algorithm reading from `Fin space → Cell`. -/
  queryProg : Query → ProbOracleComp (MemSpec space Cell) Output
  /-- Proof that every query path probes at most `queryTime` memory cells. -/
  queryBounded : ∀ q : Query, ProbOracleComp.IsQueryBounded (queryProg q) queryTime

namespace StaticDS

variable {Input Query Output Cell : Type}

/-- Evaluate the query algorithm against a fixed memory table `mem`. -/
noncomputable def evalMem (ds : StaticDS Input Query Output Cell)
    (mem : Fin ds.space → Cell) (q : Query) : PMF Output :=
  OracleComp.evalWith
    (OracleComp.sumHandler ProbComp.unifOracle (fun i ↦ PMF.pure (mem i)))
    (ds.queryProg q)

/-- Unfolding identity for `StaticDS.evalMem`. -/
theorem evalMem_eq (ds : StaticDS Input Query Output Cell)
    (mem : Fin ds.space → Cell) (q : Query) :
    ds.evalMem mem q =
      OracleComp.evalWith
        (OracleComp.sumHandler ProbComp.unifOracle (fun i ↦ PMF.pure (mem i)))
        (ds.queryProg q) := by
  rw [evalMem]

/-- End-to-end query output distribution on input `x` and query `q`. -/
noncomputable def eval (ds : StaticDS Input Query Output Cell)
    (x : Input) (q : Query) : PMF Output :=
  (ProbComp.eval (ds.preprocess x)).bind fun mem ↦ ds.evalMem mem q

/-- Unfolding identity for `StaticDS.eval`. -/
theorem eval_eq (ds : StaticDS Input Query Output Cell) (x : Input) (q : Query) :
    ds.eval x q = (ProbComp.eval (ds.preprocess x)).bind fun mem ↦ ds.evalMem mem q := by
  rw [eval]

/-- Worst-case probability that `ds` answers a fixed input `x` and query `q` with `f x q`. -/
noncomputable def pointSuccessProb (ds : StaticDS Input Query Output Cell)
    (f : Input → Query → Output) (x : Input) (q : Query) : ℝ≥0∞ :=
  ds.eval x q (f x q)

/-- Unfolding identity for `StaticDS.pointSuccessProb`. -/
theorem pointSuccessProb_eq (ds : StaticDS Input Query Output Cell)
    (f : Input → Query → Output) (x : Input) (q : Query) :
    ds.pointSuccessProb f x q = ds.eval x q (f x q) := by
  rw [pointSuccessProb]

/-- Probability (over preprocessing and independent query executions) that `ds` simultaneously
answers all queries `q : Query` correctly on a fixed input `x`. -/
noncomputable def allQueriesSuccessProb [Fintype Query] [Finite Output] [DecidableEq Output]
    (ds : StaticDS Input Query Output Cell) (f : Input → Query → Output) (x : Input) : ℝ≥0∞ :=
  ((ProbComp.eval (ds.preprocess x)).bind fun mem ↦
    (Probability.PMF.pi (fun q : Query ↦ ds.evalMem mem q)).map
      fun ans ↦ decide (∀ q : Query, ans q = f x q)) true

/-- Strong average-case success rate: probability over uniformly random `x : Input` and algorithm
randomness that all queries are answered correctly. -/
noncomputable def strongSuccessProb [Fintype Input] [Nonempty Input]
    [Fintype Query] [Finite Output] [DecidableEq Output]
    (ds : StaticDS Input Query Output Cell) (f : Input → Query → Output) : ℝ≥0∞ :=
  ((ProbComp.eval (ProbComp.uniform Input)).bind fun x ↦
    (ProbComp.eval (ds.preprocess x)).bind fun mem ↦
      (Probability.PMF.pi (fun q : Query ↦ ds.evalMem mem q)).map
        fun ans ↦ decide (∀ q : Query, ans q = f x q)) true

/-- Weak average-case success rate: probability over uniformly random `(x, q) ∈ Input × Query`
and algorithm randomness that `ds` outputs `f x q`. -/
noncomputable def weakSuccessProb [Fintype Input] [Nonempty Input]
    [Fintype Query] [Nonempty Query] [DecidableEq Output]
    (ds : StaticDS Input Query Output Cell) (f : Input → Query → Output) : ℝ≥0∞ :=
  ((ProbComp.eval (ProbComp.uniform (Input × Query))).bind fun p ↦
    (ds.eval p.1 p.2).map fun y ↦ decide (y = f p.1 p.2)) true

/-- Unfolding identity for `StaticDS.weakSuccessProb`. -/
theorem weakSuccessProb_eq [Fintype Input] [Nonempty Input]
    [Fintype Query] [Nonempty Query] [DecidableEq Output]
    (ds : StaticDS Input Query Output Cell) (f : Input → Query → Output) :
    ds.weakSuccessProb f =
      ((ProbComp.eval (ProbComp.uniform (Input × Query))).bind fun p ↦
        (ds.eval p.1 p.2).map fun y ↦ decide (y = f p.1 p.2)) true := by
  rw [weakSuccessProb]

/-- Reindex a memory-probing program from a slice of `Fin s'` back to `Fin s` via an embedding
`emb : Fin s → Fin s'`. -/
def liftQuery {s s' : ℕ} (emb : Fin s → Fin s')
    (prog : ProbOracleComp (MemSpec s Cell) Output) :
    ProbOracleComp (MemSpec s' Cell) Output :=
  OracleComp.interpret
    (OracleComp.sumHandler
      (fun n ↦ OracleComp.query (spec := probOracleSpec (MemSpec s' Cell)) (Sum.inl n))
      (fun i ↦ ProbOracleComp.query (spec := MemSpec s' Cell) (emb i)))
    prog

/-- Lifting a memory-probing program preserves its cell-probe budget. -/
theorem isQueryBounded_liftQuery {s s' : ℕ} (emb : Fin s → Fin s')
    {prog : ProbOracleComp (MemSpec s Cell) Output} {t : ℕ}
    (h : ProbOracleComp.IsQueryBounded prog t) :
    ProbOracleComp.IsQueryBounded (liftQuery emb prog) t := by
  refine h.interpret fun q ↦ ?_
  cases q with
  | inl n =>
    exact OracleComp.IsCostBounded.query
      (spec := probOracleSpec (MemSpec s' Cell))
      (cost := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) (Sum.inl n)
  | inr i =>
    exact ProbOracleComp.IsQueryBounded.query (spec := MemSpec s' Cell) (emb i)

/-- Evaluating `liftQuery emb prog` against `mem'` equals evaluating `prog` against `mem' ∘ emb`. -/
theorem evalWith_liftQuery {s s' : ℕ} (emb : Fin s → Fin s')
    (mem' : Fin s' → Cell) (prog : ProbOracleComp (MemSpec s Cell) Output) :
    OracleComp.evalWith
        (OracleComp.sumHandler ProbComp.unifOracle (fun i ↦ PMF.pure (mem' i)))
        (liftQuery emb prog) =
      OracleComp.evalWith
        (OracleComp.sumHandler ProbComp.unifOracle (fun i ↦ PMF.pure (mem' (emb i))))
        prog := by
  induction prog using OracleComp.induction with
  | pure a => rfl
  | query_bind q cont ih =>
    rw [liftQuery, PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
      OracleComp.interpret_query, OracleComp.evalWith_bind, OracleComp.evalWith_bind,
      OracleComp.evalWith_query]
    cases q with
    | inl n =>
      simp only [OracleComp.sumHandler, OracleComp.evalWith_query]
      congr 1; funext a; exact ih a
    | inr i =>
      simp only [OracleComp.sumHandler, ProbOracleComp.query, OracleComp.evalWith_query]
      congr 1; funext a; exact ih a

/-- Read a single cell `i : Fin s` from memory in one probe. -/
def readCell {s : ℕ} (i : Fin s) : ProbOracleComp (MemSpec s Cell) Cell :=
  ProbOracleComp.query (spec := MemSpec s Cell) i

/-- Reading a single cell uses at most `1` probe. -/
theorem isQueryBounded_readCell {s : ℕ} (i : Fin s) :
    ProbOracleComp.IsQueryBounded (readCell (Cell := Cell) i) 1 :=
  ProbOracleComp.IsQueryBounded.query i

/-- Evaluating `readCell i` against `mem` deterministically returns `mem i`. -/
@[simp]
theorem evalWith_readCell {s : ℕ} (mem : Fin s → Cell) (i : Fin s) :
    OracleComp.evalWith
      (OracleComp.sumHandler ProbComp.unifOracle (fun j ↦ PMF.pure (mem j)))
      (readCell i) = PMF.pure (mem i) := by
  simp [readCell, ProbOracleComp.query, OracleComp.sumHandler]

/-- Read a fixed list of cells `idxs : List (Fin s)` in `idxs.length` probes. -/
def readCells {s : ℕ} : List (Fin s) → ProbOracleComp (MemSpec s Cell) (List Cell)
  | [] => pure []
  | i :: is => do
    let c ← readCell i
    let cs ← readCells is
    pure (c :: cs)

/-- Reading `idxs` uses at most `idxs.length` cell probes. -/
theorem isQueryBounded_readCells {s : ℕ} (idxs : List (Fin s)) :
    ProbOracleComp.IsQueryBounded (readCells (Cell := Cell) idxs) idxs.length := by
  induction idxs with
  | nil => exact .pure [] 0
  | cons i is ih =>
    simp only [readCells, List.length_cons]
    have h1 := (isQueryBounded_readCell (Cell := Cell) i).bind fun c ↦
      ih.bind fun cs ↦ .pure (c :: cs) 0
    exact h1.mono (by omega)

/-- Evaluating `readCells idxs` against `mem` deterministically returns `idxs.map mem`. -/
theorem evalWith_readCells {s : ℕ} (mem : Fin s → Cell) (idxs : List (Fin s)) :
    OracleComp.evalWith
      (OracleComp.sumHandler ProbComp.unifOracle (fun j ↦ PMF.pure (mem j)))
      (readCells idxs) = PMF.pure (idxs.map mem) := by
  induction idxs with
  | nil => rfl
  | cons i is ih =>
    simp [readCells, evalWith_readCell, ih, PMF.pure_bind]

end StaticDS

end StaticDataStructures

section ProbabilisticHelpers

/-- Reverse Markov inequality on a finite nonempty type: if a function `f ≤ 1` has
average at least `p`, then at least a `p / 2` fraction of inputs satisfy `f x ≥ p / 2`. -/
theorem reverse_markov_finset {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) (hf1 : ∀ x, f x ≤ 1) {p : ℝ}
    (havg : p * (Fintype.card α : ℝ) ≤ ∑ x : α, f x) :
    let S : Finset α := by classical exact Finset.univ.filter fun x : α ↦ p / 2 ≤ f x
    (p / 2) * (Fintype.card α : ℝ) ≤ (S.card : ℝ) := by
  classical
  intro S
  have hN_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsplit : ∑ x : α, f x = ∑ x ∈ S, f x + ∑ x ∈ Sᶜ, f x :=
    (Finset.sum_add_sum_compl S f).symm
  have h1 : ∑ x ∈ S, f x ≤ (S.card : ℝ) := by
    calc
      ∑ x ∈ S, f x ≤ ∑ _x ∈ S, (1 : ℝ) := Finset.sum_le_sum fun x _ ↦ hf1 x
      _ = (S.card : ℝ) := by simp
  have h2 : ∑ x ∈ Sᶜ, f x ≤ (Sᶜ.card : ℝ) * (p / 2) := by
    calc
      ∑ x ∈ Sᶜ, f x ≤ ∑ _x ∈ Sᶜ, (p / 2) := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        have hnot : ¬ p / 2 ≤ f x := by simpa [S] using hx
        exact le_of_lt (lt_of_not_ge hnot)
      _ = (Sᶜ.card : ℝ) * (p / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcompl : (S.card : ℝ) + (Sᶜ.card : ℝ) = (Fintype.card α : ℝ) := by
    exact_mod_cast Finset.card_add_card_compl S
  have hp_le1 : p ≤ 1 := by
    have hsum_le : ∑ x : α, f x ≤ (Fintype.card α : ℝ) := by
      calc
        ∑ x : α, f x ≤ ∑ _x : α, (1 : ℝ) := Finset.sum_le_sum fun x _ ↦ hf1 x
        _ = (Fintype.card α : ℝ) := by simp
    nlinarith
  by_cases hp_nn : 0 ≤ p
  · nlinarith
  · have hneg : (p / 2) * (Fintype.card α : ℝ) ≤ 0 := by nlinarith
    linarith [Nat.cast_nonneg (α := ℝ) S.card]

/-- Repeated trial-and-verify combinator: runs up to `r` independent trials of `trial`, verifying
each candidate with `verify`; returns the first accepted candidate, or `fallback` if none pass. -/
def repeatVerify {Query : Type} {spec : Query → Type} {α : Type}
    (trial : ProbOracleComp spec α) (verify : α → ProbOracleComp spec Bool)
    (fallback : α) : ℕ → ProbOracleComp spec α
  | 0 => pure fallback
  | r + 1 => do
    let cand ← trial
    let ok ← verify cand
    if ok then pure cand else repeatVerify trial verify fallback r

/-- Query budget of `repeatVerify`: at most `r * (qTrial + qVer)` queries. -/
theorem isQueryBounded_repeatVerify {Query : Type} {spec : Query → Type} {α : Type}
    {trial : ProbOracleComp spec α} {verify : α → ProbOracleComp spec Bool}
    {qTrial qVer : ℕ} (ht : ProbOracleComp.IsQueryBounded trial qTrial)
    (hv : ∀ a, ProbOracleComp.IsQueryBounded (verify a) qVer)
    (fallback : α) (r : ℕ) :
    ProbOracleComp.IsQueryBounded (repeatVerify trial verify fallback r) (r * (qTrial + qVer)) := by
  induction r with
  | zero =>
    simp only [repeatVerify, zero_mul]
    exact .pure fallback 0
  | succ r ih =>
    simp only [repeatVerify]
    have hbr : ∀ (cand : α) (ok : Bool),
        ProbOracleComp.IsQueryBounded
          (if ok then pure cand else repeatVerify trial verify fallback r)
          (r * (qTrial + qVer)) := by
      intro cand ok
      split_ifs
      · exact .pure cand (r * (qTrial + qVer))
      · exact ih
    exact (ht.bind fun cand ↦ (hv cand).bind fun ok ↦ hbr cand ok).mono
      (by rw [Nat.succ_mul]; omega)

/-- Lower bound on the probability that `repeatVerify` outputs `target`: if each trial outputs
`target` with probability at least `p_good`, `verify target` always accepts, and for `a ≠ target`
`verify a` accepts with probability at most `p_false`, then after `r` rounds `repeatVerify` outputs
`target` with probability at least `1 - (1 - p_good)^r - r * p_false`. -/
theorem repeatVerify_success_ge {Query : Type} {spec : Query → Type} {α : Type}
    (oracle : (q : Query) → PMF (spec q))
    (trial : ProbOracleComp spec α) (verify : α → ProbOracleComp spec Bool)
    (fallback target : α) {p_good p_false : ℝ}
    (hpg0 : 0 ≤ p_good) (hpg1 : p_good ≤ 1) (hpf0 : 0 ≤ p_false)
    (htrial : ENNReal.ofReal p_good ≤
      OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle oracle) trial target)
    (hver_good : OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle oracle)
      (verify target) true = 1)
    (hver_bad : ∀ a ≠ target,
      OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle oracle) (verify a) true ≤
        ENNReal.ofReal p_false)
    (r : ℕ) :
    ENNReal.ofReal (1 - (1 - p_good) ^ r - (r : ℝ) * p_false) ≤
      OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle oracle)
        (repeatVerify trial verify fallback r) target := by
  classical
  let H := OracleComp.sumHandler ProbComp.unifOracle oracle
  induction r with
  | zero =>
    simp
  | succ r ih =>
    have hstep_eq :
        OracleComp.evalWith H (repeatVerify trial verify fallback (r + 1)) target =
          (OracleComp.evalWith H trial).bind (fun cand ↦
            (OracleComp.evalWith H (verify cand)).bind fun ok ↦
              if ok then PMF.pure cand
              else OracleComp.evalWith H (repeatVerify trial verify fallback r)) target := by
      simp only [repeatVerify, OracleComp.evalWith_bind]
      congr 1; congr 1; funext cand; congr 1; funext ok
      split_ifs <;> rfl
    rw [hstep_eq, PMF.bind_apply]
    set μT := OracleComp.evalWith H trial
    set P_r := OracleComp.evalWith H (repeatVerify trial verify fallback r) target
    have hterm_target :
        μT target *
          ((OracleComp.evalWith H (verify target)).bind (fun ok ↦
            if ok then PMF.pure target
            else OracleComp.evalWith H (repeatVerify trial verify fallback r)) target) =
          μT target := by
      rw [PMF.bind_apply, tsum_bool]
      have htrue : OracleComp.evalWith H (verify target) true = 1 := hver_good
      have hfalse : OracleComp.evalWith H (verify target) false = 0 := by
        have hsum := (OracleComp.evalWith H (verify target)).tsum_coe
        rw [tsum_bool, htrue] at hsum
        have h1 : OracleComp.evalWith H (verify target) false + 1 = 0 + 1 := by
          simpa [add_comm] using hsum
        exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp h1
      simp [htrue, hfalse]
    have hterm_other : ∀ cand ≠ target,
        μT cand * ((1 - ENNReal.ofReal p_false) * P_r) ≤
          μT cand *
            ((OracleComp.evalWith H (verify cand)).bind (fun ok ↦
              if ok then PMF.pure cand
              else OracleComp.evalWith H (repeatVerify trial verify fallback r)) target) := by
      intro cand hcand
      gcongr
      rw [PMF.bind_apply, tsum_bool]
      have htrue_zero : PMF.pure cand target = 0 := by
        simp [PMF.pure_apply, hcand.symm]
      simp only [↓reduceIte, Bool.false_eq_true, htrue_zero, mul_zero, add_zero]
      gcongr
      have hsum := (OracleComp.evalWith H (verify cand)).tsum_coe
      rw [tsum_bool] at hsum
      have hbd := hver_bad cand hcand
      have h1 : 1 - OracleComp.evalWith H (verify cand) true =
          OracleComp.evalWith H (verify cand) false := by
        rw [← hsum]
        exact ENNReal.add_sub_cancel_right (ne_top_of_le_ne_top ENNReal.one_ne_top
          (PMF.coe_le_one _ _))
      rw [← h1]
      exact tsub_le_tsub_left hbd 1
    have hsplit :
        μT target + (1 - μT target) * ((1 - ENNReal.ofReal p_false) * P_r) ≤
          ∑' cand : α, μT cand *
            ((OracleComp.evalWith H (verify cand)).bind (fun ok ↦
              if ok then PMF.pure cand
              else OracleComp.evalWith H (repeatVerify trial verify fallback r)) target) := by
      have hsum_ne : ∑' cand : α, (if cand = target then 0 else μT cand) = 1 - μT target := by
        have htot := μT.tsum_coe
        have hadd : μT target + ∑' cand : α, (if cand = target then 0 else μT cand) = 1 := by
          rw [← htot, ← tsum_eq_add_tsum_ite target]
        rw [← hadd]
        exact (ENNReal.add_sub_cancel_left (ne_top_of_le_ne_top ENNReal.one_ne_top
          (PMF.coe_le_one _ _))).symm
      rw [← hsum_ne, ← ENNReal.tsum_mul_right]
      let f : α → ℝ≥0∞ := fun cand ↦
        μT cand *
          ((OracleComp.evalWith H (verify cand)).bind (fun ok ↦
            if ok then PMF.pure cand
            else OracleComp.evalWith H (repeatVerify trial verify fallback r)) target)
      change μT target + ∑' cand : α, (if cand = target then 0 else μT cand) *
          ((1 - ENNReal.ofReal p_false) * P_r) ≤ ∑' cand : α, f cand
      rw [tsum_eq_add_tsum_ite target (f := f)]
      have hft : f target = μT target := hterm_target
      rw [hft]
      gcongr with cand
      by_cases hcand : cand = target
      · simp [hcand]
      · simp only [hcand, ↓reduceIte]
        exact hterm_other cand hcand
    refine le_trans ?_ hsplit
    set q : ℝ := max 0 (1 - (1 - p_good) ^ r - (r : ℝ) * p_false)
    have hq0 : 0 ≤ q := le_max_left _ _
    have hq1 : q ≤ 1 := by
      apply max_le (by norm_num)
      have hpow_nn : 0 ≤ (1 - p_good) ^ r := pow_nonneg (by linarith) r
      have hrp_nn : 0 ≤ (r : ℝ) * p_false := by positivity
      linarith
    have hPr_ge : ENNReal.ofReal q ≤ P_r := by
      rcases le_total 0 (1 - (1 - p_good) ^ r - (r : ℝ) * p_false) with h | h
      · simpa [q, max_eq_right h] using ih
      · simp [q, max_eq_left h]
    have hμT_le1 : μT target ≤ 1 := PMF.coe_le_one _ _
    set m : ℝ := (μT target).toReal
    have hm_eq : ENNReal.ofReal m = μT target :=
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hμT_le1)
    have hm_ge : p_good ≤ m := by
      have := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top hμT_le1) htrial
      rwa [ENNReal.toReal_ofReal hpg0] at this
    have hm_le1 : m ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top hμT_le1
      simpa using this
    have h1sub_m : 1 - μT target = ENNReal.ofReal (1 - m) := by
      rw [← hm_eq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by linarith)]
    have h1sub_pf : ENNReal.ofReal (max 0 (1 - p_false)) ≤ 1 - ENNReal.ofReal p_false := by
      rcases le_total p_false 1 with hpf1 | hpf1
      · rw [max_eq_right (by linarith), ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hpf0]
      · rw [max_eq_left (by linarith), ENNReal.ofReal_zero]; exact bot_le
    calc
      ENNReal.ofReal (1 - (1 - p_good) ^ (r + 1) - ((r + 1 : ℕ) : ℝ) * p_false)
          ≤ ENNReal.ofReal (m + (1 - m) * (max 0 (1 - p_false) * q)) := by
            apply ENNReal.ofReal_le_ofReal
            have hq_ge : 1 - (1 - p_good) ^ r - (r : ℝ) * p_false ≤ q := le_max_right _ _
            have hpf_ge : 1 - p_false ≤ max 0 (1 - p_false) := le_max_right _ _
            have h1 : (1 - p_false) * q ≥ q - p_false := by nlinarith
            have h2 : max 0 (1 - p_false) * q ≥ q - p_false := by nlinarith
            have h3 : m + (1 - m) * (q - p_false) ≥ m + (1 - m) * q - p_false := by nlinarith
            have h4 : m + (1 - m) * q ≥ p_good + (1 - p_good) * q := by nlinarith
            have h5 : p_good + (1 - p_good) * (1 - (1 - p_good) ^ r - (r : ℝ) * p_false) - p_false
                ≥ 1 - (1 - p_good) ^ (r + 1) - ((r + 1 : ℕ) : ℝ) * p_false := by
              rw [pow_succ', Nat.cast_add, Nat.cast_one]
              nlinarith [mul_nonneg hpg0 (mul_nonneg (Nat.cast_nonneg r) hpf0)]
            nlinarith
      _ = μT target + (1 - μT target) *
            (ENNReal.ofReal (max 0 (1 - p_false)) * ENNReal.ofReal q) := by
            rw [ENNReal.ofReal_add (by linarith) (by positivity), hm_eq,
              ENNReal.ofReal_mul (by linarith), h1sub_m,
              ENNReal.ofReal_mul (le_max_left _ _)]
      _ ≤ μT target + (1 - μT target) * ((1 - ENNReal.ofReal p_false) * P_r) := by
            gcongr

/-- Elementary exponential inequality `(1 - p) ^ r ≤ Real.exp (-p * r)` for `p ≤ 1`. -/
theorem one_sub_pow_le_exp_neg {p : ℝ} (hp1 : p ≤ 1) (r : ℕ) :
    (1 - p) ^ r ≤ Real.exp (-(p * (r : ℝ))) := by
  have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  calc
    (1 - p) ^ r ≤ (Real.exp (-p)) ^ r := pow_le_pow_left₀ (by linarith) h1 r
    _ = Real.exp (-(p * (r : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring

end ProbabilisticHelpers

end CslibFrontier.DataStructure
