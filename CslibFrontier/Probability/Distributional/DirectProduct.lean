/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.QueryCount
public import CslibFrontier.Probability.Distributional.Search
public import CslibFrontier.Probability.IID

import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Direct-Product Hardness Amplification for Distributional Function Problems

This module formalizes hardness amplification via the $k$-wise direct product reduction for
distributional function problems `(f, μ)` modeled as `DistributionalSearchProblem`, with explicit
`Cslib.OracleComp` query budgets for solver calls, verifier calls, and base samples.

## Main definitions

* `Cslib.Probability.funcProblem`: a distributional function problem `(f, μ)` as a
  `DistributionalSearchProblem`.
* `Cslib.Probability.directProductFun`, `Cslib.Probability.directProductProblem`: the $k$-wise
  direct product function $f^{\times k}$ and distributional problem
  $(f^{\times k}, \mu^{\times k})$.
* `Cslib.Probability.successProb`: real-valued success probability of a randomized solver on a
  `DistributionalSearchProblem`.
* `Cslib.Probability.directProductReductionProg`, `Cslib.Probability.directProductReduction`:
  single-run direct-product reduction as an explicit `Cslib.OracleComp` program and its `PMF`
  semantics.
* `Cslib.Probability.iteratedDirectProductProg`, `Cslib.Probability.iteratedDirectProduct`:
  verified iterated amplification algorithm as an explicit `Cslib.OracleComp` program and its `PMF`
  semantics.

## Main results

* `Cslib.Probability.directProduct_planting_joint`: planting an input $x \sim \mu$ into a uniformly
  random slot of $k$ i.i.d. samples yields $(y, i, y_i)$ with $y \sim \mu^{\times k}$.
* `Cslib.Probability.directProduct_hardSet_concentration`: concentration of the empirical hard-set
  fraction across $k$ i.i.d. samples.
* `Cslib.Probability.one_run_amplification`: single-run direct-product amplification bound.
* `Cslib.Probability.direct_product_amplification`: verified iterated direct-product hardness
  amplification with explicit solver, verifier, and base-sample query bounds.
-/

public section

namespace Cslib.Probability

open Cslib Cslib.Probability.PMF
open scoped ENNReal BigOperators

/-! ### Distributional Function Problems and $k$-Wise Direct Products -/

/-- A distributional function problem `(f, μ)` viewed as a
`Cslib.Probability.DistributionalSearchProblem`. -/
@[expose] def funcProblem {X Z : Type*} (f : X → Z) (μ : PMF X) :
    DistributionalSearchProblem X X Z :=
  DistributionalSearchProblem.ofRelation μ (fun x z ↦ z = f x)

/-- The $k$-wise direct product function
$f^{\times k}(x_1, \dots, x_k) = (f(x_1), \dots, f(x_k))$. -/
@[expose] def directProductFun {X Z : Type*} (f : X → Z) (k : ℕ) : (Fin k → X) → (Fin k → Z) :=
  fun y i ↦ f (y i)

/-- The $k$-wise direct product problem $(f^{\times k}, \mu^{\times k})$. -/
@[expose] noncomputable def directProductProblem {X Z : Type*} (f : X → Z) (μ : PMF X) (k : ℕ) :
    DistributionalSearchProblem (Fin k → X) (Fin k → X) (Fin k → Z) :=
  funcProblem (directProductFun f k) (PMF.iid μ k)

/-- Success probability of a randomized solver `A` on a `DistributionalSearchProblem` as a real
number in `[0, 1]`. -/
@[expose] noncomputable def successProb {State Input Output : Type*}
    (P : DistributionalSearchProblem State Input Output) (A : Input → PMF Output) : ℝ :=
  (P.experiment A true).toReal

/-- Exact formula for `successProb` of `funcProblem f μ`. -/
theorem successProb_funcProblem {X Z : Type*} [Fintype X] (f : X → Z) (μ : PMF X)
    (A : X → PMF Z) :
    successProb (funcProblem f μ) A = ∑ x : X, (μ x).toReal * (A x (f x)).toReal := by
  classical
  rw [successProb, DistributionalSearchProblem.experiment, funcProblem,
    DistributionalSearchProblem.ofRelation]
  simp only [id_eq, PMF.bind_apply, tsum_fintype]
  rw [ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ENNReal.toReal_mul]
    congr 1
    rw [PMF.map_apply]
    congr 1
    rw [tsum_eq_single (f x)]
    · simp
    · intro z hz
      simp [hz]
  · intro x _
    exact ENNReal.mul_ne_top (PMF.apply_ne_top μ x) (PMF.apply_ne_top _ true)

/-! ### Explicit `OracleComp` Direct Product Reduction and Query Budgets -/

/-- Oracle query interface for the direct product reduction and verified amplification algorithm:
drawing fresh base samples from $\mu$, drawing a uniform slot index in `Fin k`, querying the
product-problem solver $\mathcal{O}$, and querying the verifier $\mathcal{B}$. -/
inductive DirectProductQuery (X Z : Type) (k : ℕ) : Type
  /-- Draw an independent sample from $\mu$. -/
  | sample : DirectProductQuery X Z k
  /-- Draw a uniformly random coordinate index in `Fin k`. -/
  | index : DirectProductQuery X Z k
  /-- Query the $k$-wise product solver $\mathcal{O}$ on a tuple $y \in X^k$. -/
  | solver (y : Fin k → X) : DirectProductQuery X Z k
  /-- Query the verifier $\mathcal{B}$ on an instance-candidate pair $(x, z)$. -/
  | verify (x : X) (z : Z) : DirectProductQuery X Z k

/-- Response type specification for `DirectProductQuery`. -/
abbrev directProductSpec (X Z : Type) (k : ℕ) :
    OracleSpec (DirectProductQuery X Z k)
  | .sample => X
  | .index => Fin k
  | .solver _ => Fin k → Z
  | .verify _ _ => Bool

/-- Cost function counting only queries to the product solver $\mathcal{O}$. -/
@[expose] def solverQueryCost {X Z : Type} {k : ℕ} : DirectProductQuery X Z k → ℕ
  | .solver _ => 1
  | _ => 0

/-- Cost function counting only calls to the verifier $\mathcal{B}$. -/
@[expose] def verifyQueryCost {X Z : Type} {k : ℕ} : DirectProductQuery X Z k → ℕ
  | .verify _ _ => 1
  | _ => 0

/-- Cost function counting only fresh base samples drawn from $\mu$. -/
@[expose] def sampleQueryCost {X Z : Type} {k : ℕ} : DirectProductQuery X Z k → ℕ
  | .sample => 1
  | _ => 0

/-- Draw `m` independent samples via `DirectProductQuery.sample`. -/
def sampleVecProg (X Z : Type) (k : ℕ) :
    (m : ℕ) → OracleComp (directProductSpec X Z k) (Fin m → X)
  | 0 => pure Fin.elim0
  | m + 1 =>
    sampleVecProg X Z k m >>= fun v ↦
      OracleComp.query (spec := directProductSpec X Z k) .sample >>= fun a ↦
        pure (Fin.snoc v a)

/-- Explicit `OracleComp` program for the single-run direct-product reduction
$\mathcal{R}^{\mathcal{O}}$. -/
def directProductReductionProg {X Z : Type} (k : ℕ) (x : X) :
    OracleComp (directProductSpec X Z k) Z :=
  sampleVecProg X Z k k >>= fun xs ↦
    OracleComp.query (spec := directProductSpec X Z k) .index >>= fun i ↦
      OracleComp.query (spec := directProductSpec X Z k)
        (.solver (Function.update xs i x)) >>= fun zs ↦
        pure (zs i)

/-- Explicit `OracleComp` program for the verified iterated amplification algorithm $\mathcal{A}'$,
running at most `ℓ` iterations of `directProductReductionProg`. -/
def iteratedDirectProductProg {X Z : Type} (k : ℕ) (z₀ : Z) (x : X) :
    ℕ → OracleComp (directProductSpec X Z k) Z
  | 0 => pure z₀
  | ℓ + 1 =>
    directProductReductionProg k x >>= fun z ↦
      OracleComp.query (spec := directProductSpec X Z k) (.verify x z) >>= fun ok ↦
        match ok with
        | true => pure z
        | false => iteratedDirectProductProg k z₀ x ℓ

private theorem sampleVecProg_cost {X Z : Type} (k : ℕ)
    (cost : DirectProductQuery X Z k → ℕ) (m : ℕ) :
    OracleComp.IsCostBounded cost (sampleVecProg X Z k m) (m * cost .sample) := by
  induction m with
  | zero =>
    unfold sampleVecProg
    simpa using OracleComp.IsCostBounded.pure (spec := directProductSpec X Z k) (cost := cost)
      Fin.elim0 0
  | succ m ih =>
    unfold sampleVecProg
    have hstep : OracleComp.IsCostBounded cost
        (sampleVecProg X Z k m >>= fun v ↦
          OracleComp.query (spec := directProductSpec X Z k) .sample >>= fun (a : X) ↦
            pure (Fin.snoc (α := fun _ ↦ X) v a))
        (m * cost .sample + (cost .sample + 0)) := by
      refine ih.bind fun v ↦ ?_
      refine (OracleComp.IsCostBounded.query (spec := directProductSpec X Z k)
        (cost := cost) .sample).bind fun (a : X) ↦ ?_
      exact OracleComp.IsCostBounded.pure (Fin.snoc (α := fun _ ↦ X) v a) 0
    exact hstep.mono (by rw [Nat.succ_mul]; omega)

/-- `directProductReductionProg` makes at most `1` query to the product solver. -/
theorem directProductReductionProg_solver_queries {X Z : Type} (k : ℕ) (x : X) :
    OracleComp.IsCostBounded (solverQueryCost (X := X) (Z := Z) (k := k))
      (directProductReductionProg k x) 1 := by
  unfold directProductReductionProg
  have h1 := sampleVecProg_cost (X := X) (Z := Z) k solverQueryCost k
  simp only [solverQueryCost, mul_zero] at h1
  refine (h1.bind fun xs ↦
    (OracleComp.IsCostBounded.query (spec := directProductSpec X Z k)
      (cost := solverQueryCost) .index).bind fun i ↦
      (OracleComp.IsCostBounded.query (spec := directProductSpec X Z k)
        (cost := solverQueryCost) (.solver (Function.update xs i x))).bind fun zs ↦
        OracleComp.IsCostBounded.pure (spec := directProductSpec X Z k)
          (cost := solverQueryCost) (zs i) 0).mono ?_
  simp [solverQueryCost]

/-- `directProductReductionProg` makes `0` calls to the verifier. -/
theorem directProductReductionProg_verify_queries {X Z : Type} (k : ℕ) (x : X) :
    OracleComp.IsCostBounded (verifyQueryCost (X := X) (Z := Z) (k := k))
      (directProductReductionProg k x) 0 := by
  unfold directProductReductionProg
  have h1 := sampleVecProg_cost (X := X) (Z := Z) k verifyQueryCost k
  simp only [verifyQueryCost, mul_zero] at h1
  refine (h1.bind fun xs ↦
    (OracleComp.IsCostBounded.query (spec := directProductSpec X Z k)
      (cost := verifyQueryCost) .index).bind fun i ↦
      (OracleComp.IsCostBounded.query (spec := directProductSpec X Z k)
        (cost := verifyQueryCost) (.solver (Function.update xs i x))).bind fun zs ↦
        OracleComp.IsCostBounded.pure (spec := directProductSpec X Z k)
          (cost := verifyQueryCost) (zs i) 0).mono ?_
  simp [verifyQueryCost]

/-- `directProductReductionProg` draws at most `k` base samples from $\mu$. -/
theorem directProductReductionProg_sample_queries {X Z : Type} (k : ℕ) (x : X) :
    OracleComp.IsCostBounded (sampleQueryCost (X := X) (Z := Z) (k := k))
      (directProductReductionProg k x) k := by
  unfold directProductReductionProg
  have h1 := sampleVecProg_cost (X := X) (Z := Z) k sampleQueryCost k
  simp only [sampleQueryCost, mul_one] at h1
  refine (h1.bind fun xs ↦
    (OracleComp.IsCostBounded.query (spec := directProductSpec X Z k)
      (cost := sampleQueryCost) .index).bind fun i ↦
      (OracleComp.IsCostBounded.query (spec := directProductSpec X Z k)
        (cost := sampleQueryCost) (.solver (Function.update xs i x))).bind fun zs ↦
        OracleComp.IsCostBounded.pure (spec := directProductSpec X Z k)
          (cost := sampleQueryCost) (zs i) 0).mono ?_
  simp [sampleQueryCost]

/-- `iteratedDirectProductProg` makes at most `ℓ` queries to the product solver. -/
theorem iteratedDirectProductProg_solver_queries {X Z : Type} (k : ℕ) (z₀ : Z) (x : X) (ℓ : ℕ) :
    OracleComp.IsCostBounded (solverQueryCost (X := X) (Z := Z) (k := k))
      (iteratedDirectProductProg k z₀ x ℓ) ℓ := by
  induction ℓ with
  | zero =>
    unfold iteratedDirectProductProg
    exact .pure z₀ 0
  | succ ℓ ih =>
    unfold iteratedDirectProductProg
    have hstep : OracleComp.IsCostBounded (solverQueryCost (X := X) (Z := Z) (k := k))
        (directProductReductionProg k x >>= fun z ↦
          OracleComp.query (spec := directProductSpec X Z k) (.verify x z) >>= fun ok ↦
            match ok with
            | true => pure z
            | false => iteratedDirectProductProg k z₀ x ℓ)
        (1 + (solverQueryCost (X := X) (Z := Z) (k := k) (.verify x z₀) + ℓ)) := by
      refine (directProductReductionProg_solver_queries k x).bind fun z ↦ ?_
      refine (OracleComp.IsCostBounded.query (spec := directProductSpec X Z k)
        (cost := solverQueryCost) (.verify x z)).bind fun ok ↦ ?_
      cases ok
      · exact ih
      · exact .pure z ℓ
    exact hstep.mono (by simp [solverQueryCost]; omega)

/-- `iteratedDirectProductProg` makes at most `ℓ` calls to the verifier. -/
theorem iteratedDirectProductProg_verify_queries {X Z : Type} (k : ℕ) (z₀ : Z) (x : X) (ℓ : ℕ) :
    OracleComp.IsCostBounded (verifyQueryCost (X := X) (Z := Z) (k := k))
      (iteratedDirectProductProg k z₀ x ℓ) ℓ := by
  induction ℓ with
  | zero =>
    unfold iteratedDirectProductProg
    exact .pure z₀ 0
  | succ ℓ ih =>
    unfold iteratedDirectProductProg
    have hstep : OracleComp.IsCostBounded (verifyQueryCost (X := X) (Z := Z) (k := k))
        (directProductReductionProg k x >>= fun z ↦
          OracleComp.query (spec := directProductSpec X Z k) (.verify x z) >>= fun ok ↦
            match ok with
            | true => pure z
            | false => iteratedDirectProductProg k z₀ x ℓ)
        (0 + (verifyQueryCost (X := X) (Z := Z) (k := k) (.verify x z₀) + ℓ)) := by
      refine (directProductReductionProg_verify_queries k x).bind fun z ↦ ?_
      refine (OracleComp.IsCostBounded.query (spec := directProductSpec X Z k)
        (cost := verifyQueryCost) (.verify x z)).bind fun ok ↦ ?_
      cases ok
      · exact ih
      · exact .pure z ℓ
    exact hstep.mono (by simp [verifyQueryCost]; omega)

/-- `iteratedDirectProductProg` draws at most `ℓ * k` base samples from $\mu$. -/
theorem iteratedDirectProductProg_sample_queries {X Z : Type} (k : ℕ) (z₀ : Z) (x : X) (ℓ : ℕ) :
    OracleComp.IsCostBounded (sampleQueryCost (X := X) (Z := Z) (k := k))
      (iteratedDirectProductProg k z₀ x ℓ) (ℓ * k) := by
  induction ℓ with
  | zero =>
    unfold iteratedDirectProductProg
    simpa using OracleComp.IsCostBounded.pure (spec := directProductSpec X Z k)
      (cost := sampleQueryCost) z₀ 0
  | succ ℓ ih =>
    unfold iteratedDirectProductProg
    have hstep : OracleComp.IsCostBounded (sampleQueryCost (X := X) (Z := Z) (k := k))
        (directProductReductionProg k x >>= fun z ↦
          OracleComp.query (spec := directProductSpec X Z k) (.verify x z) >>= fun ok ↦
            match ok with
            | true => pure z
            | false => iteratedDirectProductProg k z₀ x ℓ)
        (k + (sampleQueryCost (X := X) (Z := Z) (k := k) (.verify x z₀) + ℓ * k)) := by
      refine (directProductReductionProg_sample_queries k x).bind fun z ↦ ?_
      refine (OracleComp.IsCostBounded.query (spec := directProductSpec X Z k)
        (cost := sampleQueryCost) (.verify x z)).bind fun ok ↦ ?_
      cases ok
      · exact ih
      · exact .pure z (ℓ * k)
    exact hstep.mono (by simp [sampleQueryCost, Nat.succ_mul]; omega)

/-! ### `PMF` Semantics of the Direct Product Reduction -/

/-- `PMF` handler interpreting `directProductSpec` via base distribution `μ`, uniform index on
`Fin k` (`hk : 0 < k`), product solver `O`, and deterministic verifier `B`. -/
noncomputable def directProductHandler {X Z : Type} {k : ℕ} (μ : PMF X) (hk : 0 < k)
    (O : (Fin k → X) → PMF (Fin k → Z)) (B : X → Z → Bool) :
    (q : DirectProductQuery X Z k) → PMF (directProductSpec X Z k q)
  | .sample => μ
  | .index =>
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    PMF.uniformOfFintype (Fin k)
  | .solver y => O y
  | .verify x z => PMF.pure (B x z)

/-- Single-run direct product reduction $\mathcal{R}^{\mathcal{O}}$ as a
direct `PMF` kernel. -/
noncomputable def directProductReduction {X Z : Type*} {k : ℕ} (μ : PMF X) (hk : 0 < k)
    (O : (Fin k → X) → PMF (Fin k → Z)) (x : X) : PMF Z :=
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  (PMF.iid μ k).bind fun xs ↦
    (PMF.uniformOfFintype (Fin k)).bind fun i ↦
      (O (Function.update xs i x)).map fun zs ↦ zs i

/-- Verified iterated direct product solver $\mathcal{A}'$ as a direct
`PMF` kernel running up to `ℓ` iterations. -/
noncomputable def iteratedDirectProduct {X Z : Type*} {k : ℕ} (μ : PMF X) (hk : 0 < k)
    (O : (Fin k → X) → PMF (Fin k → Z)) (B : X → Z → Bool) (z₀ : Z) : ℕ → X → PMF Z
  | 0, _ => PMF.pure z₀
  | ℓ + 1, x =>
    (directProductReduction μ hk O x).bind fun z ↦
      if B x z then PMF.pure z else iteratedDirectProduct μ hk O B z₀ ℓ x

private theorem interpret_sampleVecProg {X Z : Type} {k : ℕ} (μ : PMF X) (hk : 0 < k)
    (O : (Fin k → X) → PMF (Fin k → Z)) (B : X → Z → Bool) (m : ℕ) :
    OracleComp.interpret (directProductHandler μ hk O B) (sampleVecProg X Z k m) =
      PMF.iid μ m := by
  induction m with
  | zero =>
    ext v
    have hv : v = Fin.elim0 := Subsingleton.elim _ _
    subst hv
    simp [sampleVecProg, PMF.iid, PMF.monad_pure_eq_pure]
  | succ m ih =>
    simp only [sampleVecProg, OracleComp.interpret_bind, OracleComp.interpret_query,
      OracleComp.interpret_pure, ih, directProductHandler, PMF.monad_bind_eq_bind]
    ext v
    rw [PMF.bind_apply, PMF.iid_apply]
    have hsplit : (∑' a : Fin m → X, PMF.iid μ m a *
        (μ.bind fun b ↦ PMF.pure (Fin.snoc a b)) v) =
        PMF.iid μ m (Fin.init v) * (μ.bind fun b ↦ PMF.pure (Fin.snoc (Fin.init v) b)) v := by
      rw [tsum_eq_single (Fin.init v)]
      intro a ha
      have hz : (μ.bind fun b ↦ PMF.pure (Fin.snoc a b)) v = 0 := by
        rw [PMF.bind_apply, tsum_eq_zero_iff]
        intro b
        have hne : v ≠ Fin.snoc a b := by
          intro hEq
          apply ha
          funext i
          have hi := congrArg (fun f ↦ f i.castSucc) hEq
          simpa [Fin.init] using hi.symm
        simp [PMF.pure_apply, hne]
      simp [hz]
    simp only [PMF.monad_pure_eq_pure]
    rw [hsplit, PMF.bind_apply, tsum_eq_single (v (Fin.last m))]
    · simp [PMF.iid_apply, Fin.snoc_init_self, Fin.prod_univ_castSucc, Fin.init]
    · intro b hb
      have hne : v ≠ Fin.snoc (Fin.init v) b := by
        intro hEq
        have hlast := congrArg (fun f ↦ f (Fin.last m)) hEq
        simp only [Fin.snoc_last] at hlast
        exact hb hlast.symm
      simp [PMF.pure_apply, hne]

/-- Interpreting `directProductReductionProg` against `directProductHandler` equals
`directProductReduction`. -/
theorem interpret_directProductReductionProg {X Z : Type} {k : ℕ} (μ : PMF X) (hk : 0 < k)
    (O : (Fin k → X) → PMF (Fin k → Z)) (B : X → Z → Bool) (x : X) :
    OracleComp.interpret (directProductHandler μ hk O B) (directProductReductionProg k x) =
      directProductReduction μ hk O x := by
  simp only [directProductReductionProg, OracleComp.interpret_bind, OracleComp.interpret_query,
    OracleComp.interpret_pure, interpret_sampleVecProg, directProductHandler,
    directProductReduction, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  rfl

/-- Interpreting `iteratedDirectProductProg` against `directProductHandler` equals
`iteratedDirectProduct`. -/
theorem interpret_iteratedDirectProductProg {X Z : Type} {k : ℕ} (μ : PMF X) (hk : 0 < k)
    (O : (Fin k → X) → PMF (Fin k → Z)) (B : X → Z → Bool) (z₀ : Z) (x : X) (ℓ : ℕ) :
    OracleComp.interpret (directProductHandler μ hk O B) (iteratedDirectProductProg k z₀ x ℓ) =
      iteratedDirectProduct μ hk O B z₀ ℓ x := by
  induction ℓ with
  | zero =>
    simp [iteratedDirectProductProg, iteratedDirectProduct, PMF.monad_pure_eq_pure]
  | succ ℓ ih =>
    simp only [iteratedDirectProductProg, iteratedDirectProduct, OracleComp.interpret_bind,
      OracleComp.interpret_query, interpret_directProductReductionProg, directProductHandler,
      PMF.monad_bind_eq_bind]
    congr 1; funext z
    rw [PMF.pure_bind]
    cases B x z
    · exact ih
    · simp [PMF.monad_pure_eq_pure]

/-! ### Planting Law and Concentration Claim -/

/-- Exact planting joint law: sampling $x \sim \mu$, $xs \sim \mu^{\times k}$, and a uniform slot
$i \in \mathrm{Fin}\ k$, then replacing slot $i$ of $xs$ by $x$, induces the exact same joint law
on $(y, i, x)$ as sampling $y \sim \mu^{\times k}$, $i \sim \mathrm{Unif}(\mathrm{Fin}\ k)$, and
setting $x = y_i$. -/
theorem directProduct_planting_joint {X : Type*} {k : ℕ} (μ : PMF X) (hk : 0 < k) :
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    (μ.bind fun x ↦ (PMF.iid μ k).bind fun xs ↦
      (PMF.uniformOfFintype (Fin k)).map fun i ↦ (Function.update xs i x, i, x)) =
    (PMF.iid μ k).bind fun y ↦
      (PMF.uniformOfFintype (Fin k)).map fun i ↦ (y, i, y i) := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  ext ⟨y, i, x⟩
  rw [PMF.bind_apply, PMF.bind_apply]
  have hrhs :
      (∑' y' : Fin k → X, PMF.iid μ k y' *
        ((PMF.uniformOfFintype (Fin k)).map fun j ↦ (y', j, y' j)) (y, i, x)) =
      if x = y i then PMF.iid μ k y * (k : ℝ≥0∞)⁻¹ else 0 := by
    rw [tsum_eq_single y]
    · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single i]
      · simp only [Prod.mk.injEq, true_and, Cslib.Probability.PMF.uniformOfFintype_apply,
          Fintype.card_fin]
        split_ifs <;> simp
      · intro j _ hj
        have hne : ¬((y, i, x) = (y, j, y j)) := fun hEq ↦
          hj (congrArg (fun t ↦ t.2.1) hEq).symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro y' hy'
      have hz : ((PMF.uniformOfFintype (Fin k)).map fun j ↦ (y', j, y' j)) (y, i, x) = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : ¬((y, i, x) = (y', j, y' j)) := fun hEq ↦
          hy' (congrArg Prod.fst hEq).symm
        simp [hne]
      simp [hz]
  have hlhs :
      (∑' x' : X, μ x' *
        ((PMF.iid μ k).bind fun xs ↦
          (PMF.uniformOfFintype (Fin k)).map fun j ↦
            (Function.update xs j x', j, x')) (y, i, x)) =
      if x = y i then PMF.iid μ k y * (k : ℝ≥0∞)⁻¹ else 0 := by
    rw [tsum_eq_single x]
    · by_cases hxy : x = y i
      · simp only [hxy, ↓reduceIte]
        rw [PMF.bind_apply]
        have hinner : ∀ xs : Fin k → X,
            ((PMF.uniformOfFintype (Fin k)).map fun j ↦
                (Function.update xs j (y i), j, y i)) (y, i, y i) =
            if Function.update xs i (y i) = y then (k : ℝ≥0∞)⁻¹ else 0 := fun xs ↦ by
          rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single i]
          · simp only [Prod.mk.injEq, and_true, Cslib.Probability.PMF.uniformOfFintype_apply,
              Fintype.card_fin]
            by_cases hEq : Function.update xs i (y i) = y
            · simp [hEq]
            · simp [hEq, Ne.symm hEq]
          · intro j _ hj
            have hne : ¬((y, i, y i) = (Function.update xs j (y i), j, y i)) := fun hEq ↦
              hj (congrArg (fun t ↦ t.2.1) hEq).symm
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hinner]
        have hsum_xs :
            (∑' xs : Fin k → X, PMF.iid μ k xs *
              if Function.update xs i (y i) = y then (k : ℝ≥0∞)⁻¹ else 0) =
            (∑' a : X, PMF.iid μ k (Function.update y i a) * (k : ℝ≥0∞)⁻¹) := by
          let f1 : (Fin k → X) → ℝ≥0∞ := fun xs ↦
            PMF.iid μ k xs * if Function.update xs i (y i) = y then (k : ℝ≥0∞)⁻¹ else 0
          let f2 : X → ℝ≥0∞ := fun a ↦ PMF.iid μ k (Function.update y i a) * (k : ℝ≥0∞)⁻¹
          refine tsum_eq_tsum_of_ne_zero_bij (f := f1) (g := f2)
            (fun a ↦ Function.update y i a.1)
            (fun a₁ a₂ h ↦ Subtype.ext (by
              have := congrArg (fun g ↦ g i) h
              simpa using this)) ?_ ?_
          · intro xs hxs
            have hupd : Function.update xs i (y i) = y := by
              by_contra hne
              simp [f1, Function.mem_support, hne] at hxs
            have hxs_eq : Function.update y i (xs i) = xs := by
              rw [← hupd, Function.update_idem, Function.update_eq_self]
            have ha_mem : xs i ∈ Function.support f2 := by
              rw [Function.mem_support]
              dsimp [f2]
              rw [hxs_eq]
              simpa [f1, Function.mem_support, hupd] using hxs
            exact ⟨⟨xs i, ha_mem⟩, hxs_eq⟩
          · intro a
            have hupd : Function.update (Function.update y i a.1) i (y i) = y := by
              rw [Function.update_idem, Function.update_eq_self]
            dsimp [f1, f2]
            rw [hupd]
            simp only [↓reduceIte]
        rw [hsum_xs]
        have hfactor : ∀ a : X,
            PMF.iid μ k (Function.update y i a) =
              μ a * ∏ j ∈ Finset.univ.erase i, μ (y j) := fun a ↦ by
          rw [PMF.iid_apply, ← Finset.mul_prod_erase Finset.univ
            (fun j ↦ μ (Function.update y i a j)) (Finset.mem_univ i), Function.update_self]
          congr 1
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        simp_rw [hfactor]
        calc μ (y i) * ∑' a : X, μ a * (∏ j ∈ Finset.univ.erase i, μ (y j)) * (k : ℝ≥0∞)⁻¹
            = μ (y i) * ((∑' a : X, μ a) * ((∏ j ∈ Finset.univ.erase i, μ (y j)) *
                (k : ℝ≥0∞)⁻¹)) := by
              congr 1
              simp_rw [mul_assoc]
              rw [ENNReal.tsum_mul_right]
          _ = μ (y i) * (∏ j ∈ Finset.univ.erase i, μ (y j)) * (k : ℝ≥0∞)⁻¹ := by
              rw [μ.tsum_coe, one_mul, mul_assoc]
          _ = PMF.iid μ k y * (k : ℝ≥0∞)⁻¹ := by
              rw [PMF.iid_apply, Finset.mul_prod_erase Finset.univ (fun j ↦ μ (y j))
                (Finset.mem_univ i)]
      · simp only [hxy, ↓reduceIte]
        have hz : ((PMF.iid μ k).bind fun xs ↦
            (PMF.uniformOfFintype (Fin k)).map fun j ↦ (Function.update xs j x, j, x))
            (y, i, x) = 0 := by
          rw [PMF.bind_apply, tsum_eq_zero_iff]
          intro xs
          have hz2 : ((PMF.uniformOfFintype (Fin k)).map fun j ↦
              (Function.update xs j x, j, x)) (y, i, x) = 0 := by
            rw [PMF.map_apply, tsum_fintype]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hne : ¬((y, i, x) = (Function.update xs j x, j, x)) := by
              intro hEq
              have hj : i = j := congrArg (fun t ↦ t.2.1) hEq
              have hy : y = Function.update xs j x := congrArg Prod.fst hEq
              have hyi := congrArg (fun f ↦ f i) hy
              rw [hj, Function.update_self] at hyi
              rw [← hj] at hyi
              exact hxy hyi.symm
            simp [hne]
          simp [hz2]
        simp [hz]
    · intro x' hx'
      have hz : ((PMF.iid μ k).bind fun xs ↦
          (PMF.uniformOfFintype (Fin k)).map fun j ↦ (Function.update xs j x', j, x'))
          (y, i, x) = 0 := by
        rw [PMF.bind_apply, tsum_eq_zero_iff]
        intro xs
        have hz2 : ((PMF.uniformOfFintype (Fin k)).map fun j ↦
            (Function.update xs j x', j, x')) (y, i, x) = 0 := by
          rw [PMF.map_apply, tsum_fintype]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hne : ¬((y, i, x) = (Function.update xs j x', j, x')) := fun hEq ↦
            hx' (congrArg (fun t ↦ t.2.2) hEq).symm
          simp [hne]
        simp [hz2]
      simp [hz]
  rw [hlhs, hrhs]

/-- Claim: for any set `H : Set X` of measure `δ₁ = μ(H)`, the empirical
fraction $\frac{1}{k}\sum_{j=1}^k \mathbf{1}_{y_j \in H}$ of coordinates in `H` under
$y \sim \mu^{\times k}$ falls below $(1 - c')\delta_1$ with probability at most
$\exp(-(c')^2 k \delta_1 / 2)$. -/
theorem directProduct_hardSet_concentration {X : Type*} [Finite X] (μ : PMF X) (H : Set X)
    [DecidablePred (· ∈ H)] {k : ℕ} (hk : 0 < k) {c' : ℝ} (hc' : 0 ≤ c') :
    ((PMF.iid μ k).toOuterMeasure
        {y | ((Finset.univ.filter fun j : Fin k ↦ y j ∈ H).card : ℝ) / k ≤
          (1 - c') * (μ.toOuterMeasure H).toReal}).toReal ≤
      Real.exp (-(c' ^ 2 * (k : ℝ) * (μ.toOuterMeasure H).toReal / 2)) := by
  have : Fintype X := Fintype.ofFinite X
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let score : Fin k → X → ℝ := fun _ x ↦ if x ∈ H then 1 else 0
  have hscore : ∀ j x, x ∈ μ.support → score j x ∈ Set.Icc (0 : ℝ) 1 := by
    intro j x _
    dsimp [score]
    split_ifs <;> constructor <;> norm_num
  have hmean : ∑ j : Fin k, ∑ x : X, (μ x).toReal * score j x =
      (k : ℝ) * (μ.toOuterMeasure H).toReal := by
    have hinner : ∑ x : X, (μ x).toReal * (if x ∈ H then (1 : ℝ) else 0) =
        (μ.toOuterMeasure H).toReal := by
      rw [PMF.toOuterMeasure_toReal_eq_sum_ite]
    simp only [score, hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpi_eq : PMF.pi (fun _ : Fin k ↦ μ) = PMF.iid μ k := by
    ext y
    rw [PMF.pi_apply, PMF.iid_apply]
  have hevent :
      {y : Fin k → X | ((Finset.univ.filter fun j : Fin k ↦ y j ∈ H).card : ℝ) / k ≤
          (1 - c') * (μ.toOuterMeasure H).toReal} =
        {y : Fin k → X | ∑ j : Fin k, score j (y j) ≤
          (1 - c') * ((k : ℝ) * (μ.toOuterMeasure H).toReal)} := by
    ext y
    simp only [Set.mem_ofPred_eq, score, Finset.sum_boole]
    rw [div_le_iff₀ hk_pos]
    constructor <;> intro h <;> linarith
  have hch := PMF.pi_sum_le_one_sub_mul (fun _ : Fin k ↦ μ) score hscore
    (μ := (k : ℝ) * (μ.toOuterMeasure H).toReal) (δ := c') (le_of_eq hmean.symm) hc'
  rw [hpi_eq] at hch
  rw [hevent]
  simpa only [mul_assoc] using hch

/-! ### Single-run direct-product amplification -/

/-- Single-run direct-product amplification: if `O` solves the $k$-wise direct product
$(f^{\times k}, \mu^{\times k})$ with probability at least $\varepsilon$ and
$2\exp(-k c^2 \delta / 8) \le c \varepsilon$, then a $(1 - \delta)$-fraction of $x \sim \mu$
satisfies $\Pr[\mathcal{R}^{\mathcal{O}}(x) = f(x)] \ge (1 - c)\varepsilon$. -/
theorem one_run_amplification {X Z : Type*} [Finite X]
    (f : X → Z) (μ : PMF X) {k : ℕ} (hk : 0 < k)
    (O : (Fin k → X) → PMF (Fin k → Z))
    {ε δ c : ℝ} (hε0 : 0 ≤ ε) (_hε1 : ε ≤ 1) (hδ0 : 0 ≤ δ) (_hδ1 : δ ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hparam : 2 * Real.exp (-(k * c ^ 2 * δ / 8)) ≤ c * ε)
    (hO : ε ≤ successProb (directProductProblem f μ k) O) :
    1 - δ ≤ (μ.toOuterMeasure
      {x | (1 - c) * ε ≤ ((directProductReduction μ hk O x) (f x)).toReal}).toReal := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hc_pos : 0 < c := by
    by_contra hle
    have hc_eq : c = 0 := le_antisymm (not_lt.mp hle) hc0
    rw [hc_eq] at hparam
    have : (2 : ℝ) * Real.exp 0 ≤ 0 := by simpa using hparam
    linarith [Real.exp_zero]
  have hε_pos : 0 < ε := by
    by_contra hle
    have hε_eq : ε = 0 := le_antisymm (not_lt.mp hle) hε0
    rw [hε_eq] at hparam
    have hpos : 0 < 2 * Real.exp (-(k * c ^ 2 * δ / 8)) := by positivity
    linarith
  let H : Set X := {x | ((directProductReduction μ hk O x) (f x)).toReal < (1 - c) * ε}
  set δ₁ : ℝ := (μ.toOuterMeasure H).toReal
  have hcompl :
      {x : X | (1 - c) * ε ≤ ((directProductReduction μ hk O x) (f x)).toReal} = Hᶜ := by
    ext x; simp [H]
  rw [hcompl]
  have hadd := PMF.toOuterMeasure_toReal_add_compl μ H
  suffices hδ₁_le : δ₁ ≤ δ by linarith
  by_contra hδ₁_gt
  push Not at hδ₁_gt
  have hδ₁_pos : 0 < δ₁ := lt_of_le_of_lt hδ0 hδ₁_gt
  set c' : ℝ := c / 2
  set ε' : ℝ := c * ε / 2
  have hc'_nonneg : 0 ≤ c' := by positivity
  let fracH : (Fin k → X) → ℝ := fun y ↦
    ((Finset.univ.filter fun j : Fin k ↦ y j ∈ H).card : ℝ) / k
  let SY : Set (Fin k → X) := {y | fracH y ≤ (1 - c') * δ₁}
  -- Step 1: Bound μ^{×k}(S_Y) ≤ ε' via concentration claim
  have hSY_le : ((PMF.iid μ k).toOuterMeasure SY).toReal ≤ ε' := by
    have hconc := directProduct_hardSet_concentration μ H hk hc'_nonneg
    refine hconc.trans ?_
    have hexp_eq : -(c' ^ 2 * (k : ℝ) * δ₁ / 2) = -(k * c ^ 2 * δ₁ / 8) := by
      dsimp [c']; ring
    rw [hexp_eq]
    have hexp_mono : Real.exp (-(k * c ^ 2 * δ₁ / 8)) ≤ Real.exp (-(k * c ^ 2 * δ / 8)) := by
      apply Real.exp_le_exp.mpr
      have : (k : ℝ) * c ^ 2 ≥ 0 := by positivity
      nlinarith
    have hε'_eq : 2 * ε' = c * ε := by dsimp [ε']; ring
    linarith
  -- Step 2: Evaluate J := Pr_{x~μ, r}[x ∈ H ∧ R^O(x) = f(x)] in two ways
  let J : ℝ := ∑ x : X, (μ x).toReal *
    (if x ∈ H then ((directProductReduction μ hk O x) (f x)).toReal else 0)
  have hJ_upper : J ≤ (1 - c) * ε * δ₁ := by
    calc J
        ≤ ∑ x : X, (μ x).toReal * (if x ∈ H then (1 - c) * ε else 0) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
          by_cases hx : x ∈ H
          · simp only [hx, ↓reduceIte]; exact le_of_lt hx
          · simp [hx]
      _ = (1 - c) * ε * ∑ x : X, (μ x).toReal * (if x ∈ H then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hx : x ∈ H
          · simp [hx]; ring
          · simp [hx]
      _ = (1 - c) * ε * δ₁ := by
          rw [← PMF.toOuterMeasure_toReal_eq_sum_ite]
  let w : (Fin k → X) → ℝ := fun y ↦ (O y (directProductFun f k y)).toReal
  have hw_le_one : ∀ y, w y ≤ 1 := fun y ↦
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one (O y) _)
  have hw_nonneg : ∀ y, 0 ≤ w y := fun _ ↦ ENNReal.toReal_nonneg
  have hO_sum : ε ≤ ∑ y : Fin k → X, (PMF.iid μ k y).toReal * w y := by
    simpa [directProductProblem, w] using (successProb_funcProblem (directProductFun f k)
      (PMF.iid μ k) O).symm.trans_ge hO
  have hJ_lower_plant :
      ∑ y : Fin k → X, (PMF.iid μ k y).toReal * fracH y * w y ≤ J := by
    let jointL : PMF ((Fin k → X) × Fin k × X) :=
      μ.bind fun x ↦ (PMF.iid μ k).bind fun xs ↦
        (PMF.uniformOfFintype (Fin k)).map fun i ↦ (Function.update xs i x, i, x)
    let jointR : PMF ((Fin k → X) × Fin k × X) :=
      (PMF.iid μ k).bind fun y ↦
        (PMF.uniformOfFintype (Fin k)).map fun i ↦ (y, i, y i)
    have hjoint : jointL = jointR := directProduct_planting_joint μ hk
    have hLHS_eq :
        ∑ y : Fin k → X, (PMF.iid μ k y).toReal * fracH y * w y =
          ∑ t : (Fin k → X) × Fin k × X,
            (jointR t).toReal * (if t.2.2 ∈ H then w t.1 else 0) := by
      have hR_sum : ∀ y : Fin k → X,
          (∑ p : Fin k × X, (jointR (y, p)).toReal * (if p.2 ∈ H then w y else 0)) =
            (PMF.iid μ k y).toReal * fracH y * w y := fun y ↦ by
        rw [Fintype.sum_prod_type]
        have hinner : ∀ i : Fin k,
            (∑ x : X, (jointR (y, i, x)).toReal * (if x ∈ H then w y else 0)) =
              (PMF.iid μ k y).toReal * (k : ℝ)⁻¹ * (if y i ∈ H then w y else 0) := fun i ↦ by
          rw [Finset.sum_eq_single (y i)]
          · have hj : jointR (y, i, y i) = PMF.iid μ k y * (k : ℝ≥0∞)⁻¹ := by
              rw [show jointR (y, i, y i) = ∑' y' : Fin k → X, PMF.iid μ k y' *
                  ((PMF.uniformOfFintype (Fin k)).map fun j ↦ (y', j, y' j)) (y, i, y i) from rfl,
                tsum_eq_single y]
              · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single i]
                · simp [Cslib.Probability.PMF.uniformOfFintype_apply]
                · intro j _ hj
                  have hne : ¬((y, i, y i) = (y, j, y j)) := fun hEq ↦
                    hj (congrArg (fun t ↦ t.2.1) hEq).symm
                  simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro y' hy'
                have hz : ((PMF.uniformOfFintype (Fin k)).map fun j ↦ (y', j, y' j))
                    (y, i, y i) = 0 := by
                  rw [PMF.map_apply, tsum_fintype]
                  refine Finset.sum_eq_zero fun j _ ↦ ?_
                  have hne : ¬((y, i, y i) = (y', j, y' j)) := fun hEq ↦
                    hy' (congrArg Prod.fst hEq).symm
                  simp [hne]
                simp [hz]
            rw [hj, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
          · intro x _ hx
            have hj : jointR (y, i, x) = 0 := by
              rw [show jointR (y, i, x) = ∑' y' : Fin k → X, PMF.iid μ k y' *
                  ((PMF.uniformOfFintype (Fin k)).map fun j ↦ (y', j, y' j)) (y, i, x) from rfl,
                tsum_eq_zero_iff]
              intro y'
              have hz : ((PMF.uniformOfFintype (Fin k)).map fun j ↦ (y', j, y' j))
                  (y, i, x) = 0 := by
                rw [PMF.map_apply, tsum_fintype]
                refine Finset.sum_eq_zero fun j _ ↦ ?_
                have hne : ¬((y, i, x) = (y', j, y' j)) := fun hEq ↦ by
                  have hy' : y = y' := congrArg Prod.fst hEq
                  have hj : i = j := congrArg (fun t ↦ t.2.1) hEq
                  have hx' : x = y' j := congrArg (fun t ↦ t.2.2) hEq
                  exact hx (by rw [hx', ← hy', ← hj])
                simp [hne]
              simp [hz]
            simp [hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hinner]
        have hsum_ind :
            (∑ i : Fin k, (PMF.iid μ k y).toReal * (k : ℝ)⁻¹ * (if y i ∈ H then w y else 0)) =
            (PMF.iid μ k y).toReal * ((∑ i : Fin k, if y i ∈ H then (1 : ℝ) else 0) / k) * w y := by
          rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : y i ∈ H <;> simp [hi]
        rw [hsum_ind]
        simp [fracH, Finset.sum_boole]
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun y _ ↦ (hR_sum y).symm
    have hRHS_ge :
        ∑ t : (Fin k → X) × Fin k × X,
          (jointL t).toReal * (if t.2.2 ∈ H then w t.1 else 0) ≤ J := by
      have hexp :
          ∑ t : (Fin k → X) × Fin k × X,
            (jointL t).toReal * (if t.2.2 ∈ H then w t.1 else 0) =
          ∑ x : X, (μ x).toReal *
            (if x ∈ H then
              ∑ xs : Fin k → X, (PMF.iid μ k xs).toReal *
                ∑ i : Fin k, (k : ℝ)⁻¹ * w (Function.update xs i x)
            else 0) := by
        have hL_val : ∀ t : (Fin k → X) × Fin k × X,
            (jointL t).toReal =
              ∑ x : X, (μ x).toReal * ∑ xs : Fin k → X, (PMF.iid μ k xs).toReal *
                ∑ i : Fin k, (k : ℝ)⁻¹ *
                  if (Function.update xs i x, i, x) = t then (1 : ℝ) else 0 := fun t ↦ by
          rw [show jointL t = ∑' x : X, μ x * ((PMF.iid μ k).bind fun xs ↦
              (PMF.uniformOfFintype (Fin k)).map fun i ↦ (Function.update xs i x, i, x)) t from rfl,
            tsum_fintype, ENNReal.toReal_sum (fun x _ ↦
            ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [ENNReal.toReal_mul, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun xs _ ↦
            ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
          congr 1
          refine Finset.sum_congr rfl fun xs _ ↦ ?_
          rw [ENNReal.toReal_mul, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun i _ ↦ by
            by_cases hEq : t = (Function.update xs i x, i, x)
            · simp [hEq, Cslib.Probability.PMF.uniformOfFintype_apply, hk.ne']
            · simp [hEq])]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hEq : (Function.update xs i x, i, x) = t
          · simp [hEq, Cslib.Probability.PMF.uniformOfFintype_apply]
          · simp [hEq, Ne.symm hEq]
        simp_rw [hL_val, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp_rw [mul_assoc, ← Finset.mul_sum]
        congr 1
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        by_cases hx : x ∈ H
        · simp only [hx, ↓reduceIte]
          refine Finset.sum_congr rfl fun xs _ ↦ ?_
          simp_rw [mul_assoc, ← Finset.mul_sum]
          congr 1
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single (Function.update xs i x, i, x)]
          · simp [hx]
          · intro t _ ht
            simp [Ne.symm ht]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hx, ↓reduceIte]
          refine Finset.sum_eq_zero fun xs _ ↦ ?_
          refine Finset.sum_eq_zero fun t _ ↦ ?_
          rw [mul_assoc, mul_eq_zero]
          right
          rw [mul_assoc, mul_eq_zero]
          right
          rw [Finset.sum_mul]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          by_cases hEq : (Function.update xs i x, i, x) = t
          · subst hEq; simp [hx]
          · simp [hEq]
      rw [hexp]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      by_cases hx : x ∈ H
      · simp only [hx, ↓reduceIte]
        have hred :
            ((directProductReduction μ hk O x) (f x)).toReal =
              ∑ xs : Fin k → X, (PMF.iid μ k xs).toReal *
                ∑ i : Fin k, (k : ℝ)⁻¹ *
                  ((O (Function.update xs i x)).map (fun zs ↦ zs i) (f x)).toReal := by
          rw [show (directProductReduction μ hk O x) (f x) =
              ∑' xs : Fin k → X, PMF.iid μ k xs *
                ((PMF.uniformOfFintype (Fin k)).bind fun i ↦
                  (O (Function.update xs i x)).map fun zs ↦ zs i) (f x) from rfl,
            tsum_fintype, ENNReal.toReal_sum (fun xs _ ↦
            ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
          refine Finset.sum_congr rfl fun xs _ ↦ ?_
          rw [ENNReal.toReal_mul, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun i _ ↦
            ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [ENNReal.toReal_mul, Cslib.Probability.PMF.uniformOfFintype_apply,
            Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]
        rw [hred]
        refine Finset.sum_le_sum fun xs _ ↦ ?_
        apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
        refine Finset.sum_le_sum fun i _ ↦ ?_
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hle_enn :
            O (Function.update xs i x) (directProductFun f k (Function.update xs i x)) ≤
              ((O (Function.update xs i x)).map (fun zs ↦ zs i)) (f x) := by
          rw [PMF.map_apply]
          have hmem : f x = (directProductFun f k (Function.update xs i x)) i := by
            simp [directProductFun]
          let g : (Fin k → Z) → ℝ≥0∞ := fun zs ↦
            if f x = zs i then O (Function.update xs i x) zs else 0
          calc O (Function.update xs i x) (directProductFun f k (Function.update xs i x))
              = g (directProductFun f k (Function.update xs i x)) := by simp [g, hmem]
            _ ≤ ∑' zs : Fin k → Z, g zs :=
                le_tsum (f := g) (directProductFun f k (Function.update xs i x))
        exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle_enn
      · simp [hx]
    rw [hLHS_eq, ← hjoint]
    exact hRHS_ge
  -- Step 3: Lower bound ∑ y, μ^{×k}(y) * fracH(y) * w(y) ≥ (1 - c') * δ₁ * (ε - ε')
  have hsum_lower : (1 - c') * δ₁ * (ε - ε') ≤
      ∑ y : Fin k → X, (PMF.iid μ k y).toReal * fracH y * w y := by
    have hsplit :
        ∑ y : Fin k → X, (if y ∉ SY then (PMF.iid μ k y).toReal * fracH y * w y else 0) ≤
          ∑ y : Fin k → X, (PMF.iid μ k y).toReal * fracH y * w y := by
      refine Finset.sum_le_sum fun y _ ↦ ?_
      by_cases hy : y ∈ SY
      · simp only [hy, not_true_eq_false, ↓reduceIte]
        have hfrac0 : 0 ≤ fracH y := by dsimp [fracH]; positivity
        exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg hfrac0) (hw_nonneg y)
      · simp [hy]
    have hcompl_ge :
        (1 - c') * δ₁ *
          ∑ y : Fin k → X, (if y ∉ SY then (PMF.iid μ k y).toReal * w y else 0) ≤
        ∑ y : Fin k → X, (if y ∉ SY then (PMF.iid μ k y).toReal * fracH y * w y else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      by_cases hy : y ∈ SY
      · simp [hy]
      · simp only [hy, not_false_eq_true, ↓reduceIte]
        have hgt : (1 - c') * δ₁ < fracH y := not_le.mp hy
        have hnn : 0 ≤ (PMF.iid μ k y).toReal * w y :=
          mul_nonneg ENNReal.toReal_nonneg (hw_nonneg y)
        nlinarith
    have hSY_w :
        ∑ y : Fin k → X, (if y ∈ SY then (PMF.iid μ k y).toReal * w y else 0) ≤ ε' := by
      calc ∑ y : Fin k → X, (if y ∈ SY then (PMF.iid μ k y).toReal * w y else 0)
          ≤ ∑ y : Fin k → X, (if y ∈ SY then (PMF.iid μ k y).toReal else 0) := by
            refine Finset.sum_le_sum fun y _ ↦ ?_
            by_cases hy : y ∈ SY
            · simp only [hy, ↓reduceIte]
              exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hw_le_one y)
            · simp [hy]
        _ = ((PMF.iid μ k).toOuterMeasure SY).toReal := (PMF.toOuterMeasure_apply_toReal _ _).symm
        _ ≤ ε' := hSY_le
    have hdiff :
        ε - ε' ≤ ∑ y : Fin k → X, (if y ∉ SY then (PMF.iid μ k y).toReal * w y else 0) := by
      have htot :
          (∑ y : Fin k → X, (if y ∉ SY then (PMF.iid μ k y).toReal * w y else 0)) +
          (∑ y : Fin k → X, (if y ∈ SY then (PMF.iid μ k y).toReal * w y else 0)) =
            ∑ y : Fin k → X, (PMF.iid μ k y).toReal * w y := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hy : y ∈ SY <;> simp [hy]
      linarith
    have hc'1 : 0 ≤ 1 - c' := by dsimp [c']; linarith
    have hmul : (1 - c') * δ₁ * (ε - ε') ≤
        (1 - c') * δ₁ *
          ∑ y : Fin k → X, (if y ∉ SY then (PMF.iid μ k y).toReal * w y else 0) :=
      mul_le_mul_of_nonneg_left hdiff (mul_nonneg hc'1 hδ₁_pos.le)
    linarith
  -- Step 4: Contradiction
  have hcontra : (1 - c') * δ₁ * (ε - ε') ≤ (1 - c) * ε * δ₁ :=
    hsum_lower.trans (hJ_lower_plant.trans hJ_upper)
  have hdiff_pos : 0 < (1 - c') * δ₁ * (ε - ε') - (1 - c) * ε * δ₁ := by
    have heq : (1 - c') * δ₁ * (ε - ε') - (1 - c) * ε * δ₁ = (c ^ 2 / 4) * ε * δ₁ := by
      dsimp [c', ε']; ring
    rw [heq]
    positivity
  linarith

/-! ### Verified Iterated Direct-Product Amplification -/

/-- For a fixed input `x` on which verifier `B` is exact (`∀ z, B x z = true ↔ z = f x`),
running `iteratedDirectProduct` for `ℓ` iterations fails with probability `(1 - p)^ℓ`, where
`p = Pr[directProductReduction μ hk O x = f x]`. -/
theorem iteratedDirectProduct_fail_of_verifiable {X Z : Type*} {k : ℕ}
    (f : X → Z) (μ : PMF X) (hk : 0 < k)
    (O : (Fin k → X) → PMF (Fin k → Z)) (B : X → Z → Bool) (z₀ : Z)
    {x : X} (hx : ∀ z, B x z = true ↔ z = f x) (ℓ : ℕ) :
    1 - ((iteratedDirectProduct μ hk O B z₀ ℓ x) (f x)).toReal ≤
      (1 - ((directProductReduction μ hk O x) (f x)).toReal) ^ ℓ := by
  induction ℓ with
  | zero =>
    simp only [pow_zero]
    linarith [ENNReal.toReal_nonneg (a := (iteratedDirectProduct μ hk O B z₀ 0 x) (f x))]
  | succ ℓ ih =>
    set R := directProductReduction μ hk O x
    set p : ℝ := (R (f x)).toReal
    set q : ℝ := ((iteratedDirectProduct μ hk O B z₀ ℓ x) (f x)).toReal
    have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
    have hp1 : p ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one R _)
    have hstep :
        (iteratedDirectProduct μ hk O B z₀ (ℓ + 1) x) (f x) =
          R (f x) + (R.toOuterMeasure ({f x}ᶜ)) *
            (iteratedDirectProduct μ hk O B z₀ ℓ x) (f x) := by
      classical
      rw [iteratedDirectProduct, PMF.bind_apply]
      have hterm : ∀ z : Z,
          R z * (if B x z = true then PMF.pure z
            else iteratedDirectProduct μ hk O B z₀ ℓ x) (f x) =
          (if z = f x then R (f x) else 0) +
          (if z ∈ ({f x}ᶜ : Set Z) then
            R z * (iteratedDirectProduct μ hk O B z₀ ℓ x) (f x) else 0) := by
        intro z
        by_cases hz : z = f x
        · subst hz
          have hB : B x (f x) = true := (hx (f x)).mpr rfl
          simp [hB]
        · have hB : B x z = false := Bool.eq_false_iff.mpr fun h ↦ hz ((hx z).mp h)
          have hmem : z ∈ ({f x}ᶜ : Set Z) := hz
          rw [hB]
          simp only [hz, Bool.false_eq_true, ↓reduceIte, zero_add, hmem]
      change ∑' z : Z, R z * (if B x z = true then PMF.pure z
        else iteratedDirectProduct μ hk O B z₀ ℓ x) (f x) = _
      simp_rw [hterm]
      rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
        tsum_eq_single (f x) (fun z hz ↦ by simp [hz])]
      simp only [↓reduceIte]
      congr 1
      rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun z ↦ ?_
      by_cases hz : z ∈ ({f x}ᶜ : Set Z) <;> simp [hz]
    have hcomp := PMF.toOuterMeasure_toReal_add_compl R {f x}
    rw [PMF.toOuterMeasure_apply_singleton] at hcomp
    have hRcompl : (R.toOuterMeasure ({f x}ᶜ)).toReal = 1 - p := by linarith
    have hstep_real :
        ((iteratedDirectProduct μ hk O B z₀ (ℓ + 1) x) (f x)).toReal = p + (1 - p) * q := by
      rw [hstep, ENNReal.toReal_add (PMF.apply_ne_top _ _)
        (ENNReal.mul_ne_top (PMF.toOuterMeasure_ne_top _ _) (PMF.apply_ne_top _ _)),
        ENNReal.toReal_mul, hRcompl]
    rw [hstep_real]
    have hfac : 1 - (p + (1 - p) * q) = (1 - p) * (1 - q) := by ring
    rw [hfac, pow_succ']
    exact mul_le_mul_of_nonneg_left ih (by linarith)

/-- Verified Iterated Direct-Product Amplification: given a solver `O` for the $k$-wise direct
product $(f^{\times k}, \mu^{\times k})$ succeeding with probability at least $\varepsilon > 0$,
a verifier `B` accurate on all but a $\vartheta$-fraction of inputs $x \sim \mu$, and
$k \ge \frac{32}{\delta} \log(\frac{4}{\varepsilon})$, running the explicit `OracleComp` program
`iteratedDirectProductProg` for $\ell = \lceil 2 \log(1/\gamma) / \varepsilon \rceil$ iterations
makes at most $\ell$ queries to `O`, at most $\ell$ calls to `B`, and at most $\ell \cdot k$ base
samples from $\mu$, while solving $(f, \mu)$ with probability at least
$1 - \delta - \gamma - \vartheta$. -/
theorem direct_product_amplification {X Z : Type} [Finite X]
    (f : X → Z) (μ : PMF X) (z₀ : Z)
    {k : ℕ} (hk : 0 < k)
    (O : (Fin k → X) → PMF (Fin k → Z)) (B : X → Z → Bool)
    {δ ε γ ϑ : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hγ : 0 < γ)
    (hk_ge : 32 / δ * Real.log (4 / ε) ≤ k)
    (hO : ε ≤ successProb (directProductProblem f μ k) O)
    (hB : (μ.toOuterMeasure {x | ¬ ∀ z, B x z = true ↔ z = f x}).toReal ≤ ϑ) :
    let ℓ : ℕ := ⌈2 * Real.log (1 / γ) / ε⌉₊
    (∀ x, OracleComp.IsCostBounded (solverQueryCost (X := X) (Z := Z) (k := k))
        (iteratedDirectProductProg k z₀ x ℓ) ℓ) ∧
    (∀ x, OracleComp.IsCostBounded (verifyQueryCost (X := X) (Z := Z) (k := k))
        (iteratedDirectProductProg k z₀ x ℓ) ℓ) ∧
    (∀ x, OracleComp.IsCostBounded (sampleQueryCost (X := X) (Z := Z) (k := k))
        (iteratedDirectProductProg k z₀ x ℓ) (ℓ * k)) ∧
    1 - δ - γ - ϑ ≤
      successProb (funcProblem f μ)
        (fun x ↦ OracleComp.interpret (directProductHandler μ hk O B)
          (iteratedDirectProductProg k z₀ x ℓ)) := by
  classical
  have : Fintype X := Fintype.ofFinite X
  intro ℓ
  refine ⟨fun x ↦ iteratedDirectProductProg_solver_queries k z₀ x ℓ,
    fun x ↦ iteratedDirectProductProg_verify_queries k z₀ x ℓ,
    fun x ↦ iteratedDirectProductProg_sample_queries k z₀ x ℓ, ?_⟩
  have hϑ0 : 0 ≤ ϑ := le_trans ENNReal.toReal_nonneg hB
  let solver : X → PMF Z := fun x ↦
    OracleComp.interpret (directProductHandler μ hk O B)
      (iteratedDirectProductProg k z₀ x ℓ)
  by_cases hδ1 : 1 ≤ δ
  · have hnn : 0 ≤ successProb (funcProblem f μ) solver := ENNReal.toReal_nonneg
    linarith
  by_cases hγ1 : 1 ≤ γ
  · have hnn : 0 ≤ successProb (funcProblem f μ) solver := ENNReal.toReal_nonneg
    linarith
  push Not at hδ1 hγ1
  have hε1 : ε ≤ 1 := by
    have hle : successProb (directProductProblem f μ k) O ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
    exact hO.trans hle
  have hparam : 2 * Real.exp (-((k : ℝ) * (1 / 2 : ℝ) ^ 2 * δ / 8)) ≤ (1 / 2 : ℝ) * ε := by
    have hexp_le : -((k : ℝ) * (1 / 2 : ℝ) ^ 2 * δ / 8) ≤ -Real.log (4 / ε) := by
      have hmul : 32 * Real.log (4 / ε) ≤ (k : ℝ) * δ := by
        have h := mul_le_mul_of_nonneg_right hk_ge hδ.le
        have hsimp : 32 / δ * Real.log (4 / ε) * δ = 32 * Real.log (4 / ε) := by
          field_simp [hδ.ne']
        linarith
      linarith
    calc 2 * Real.exp (-((k : ℝ) * (1 / 2 : ℝ) ^ 2 * δ / 8))
        ≤ 2 * Real.exp (-Real.log (4 / ε)) := by gcongr
      _ = 2 * (4 / ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = (1 / 2 : ℝ) * ε := by field_simp [hε.ne']; ring
  have hone := one_run_amplification f μ hk O hε.le hε1 hδ.le hδ1.le
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hparam hO
  have hinterp :
      (fun x ↦ OracleComp.interpret (directProductHandler μ hk O B)
          (iteratedDirectProductProg k z₀ x ℓ)) =
        iteratedDirectProduct μ hk O B z₀ ℓ := by
    funext x
    exact interpret_iteratedDirectProductProg μ hk O B z₀ x ℓ
  rw [hinterp, successProb_funcProblem]
  let G : Set X := {x | (1 - 1 / 2 : ℝ) * ε ≤ ((directProductReduction μ hk O x) (f x)).toReal}
  let V : Set X := {x | ∀ z, B x z = true ↔ z = f x}
  have hGc : (μ.toOuterMeasure Gᶜ).toReal ≤ δ := by
    have hadd := PMF.toOuterMeasure_toReal_add_compl μ G
    have hG_ge : 1 - δ ≤ (μ.toOuterMeasure G).toReal := hone
    linarith
  have hVc : (μ.toOuterMeasure Vᶜ).toReal ≤ ϑ := by
    have hVeq : Vᶜ = {x | ¬ ∀ z, B x z = true ↔ z = f x} := rfl
    rw [hVeq]
    exact hB
  have hpow_le : (1 - ε / 2) ^ ℓ ≤ γ := by
    have h1m_nonneg : 0 ≤ 1 - ε / 2 := by linarith
    have hstep1 : 1 - ε / 2 ≤ Real.exp (-(ε / 2)) := by
      linarith [Real.add_one_le_exp (-(ε / 2))]
    have hℓ_ge : 2 * Real.log (1 / γ) / ε ≤ (ℓ : ℝ) := Nat.le_ceil _
    have hexp_le : -(ε / 2) * (ℓ : ℝ) ≤ -Real.log (1 / γ) := by
      have hmul := mul_le_mul_of_nonneg_left hℓ_ge (show (0 : ℝ) ≤ ε / 2 by positivity)
      have hsimp : ε / 2 * (2 * Real.log (1 / γ) / ε) = Real.log (1 / γ) := by
        field_simp [hε.ne']
      linarith
    calc (1 - ε / 2) ^ ℓ
        ≤ (Real.exp (-(ε / 2))) ^ ℓ := pow_le_pow_left₀ h1m_nonneg hstep1 ℓ
      _ = Real.exp ((ℓ : ℝ) * (-(ε / 2))) := (Real.exp_nat_mul _ ℓ).symm
      _ ≤ Real.exp (-Real.log (1 / γ)) := by apply Real.exp_le_exp.mpr; linarith
      _ = (1 / γ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = γ := by field_simp [hγ.ne']
  have hfail :
      ∑ x : X, (μ x).toReal * (1 - ((iteratedDirectProduct μ hk O B z₀ ℓ x) (f x)).toReal) ≤
        δ + ϑ + γ := by
    have hpt : ∀ x : X,
        (μ x).toReal * (1 - ((iteratedDirectProduct μ hk O B z₀ ℓ x) (f x)).toReal) ≤
          (if x ∈ Gᶜ then (μ x).toReal else 0) +
          (if x ∈ Vᶜ then (μ x).toReal else 0) +
          (μ x).toReal * γ := fun x ↦ by
      have hμ0 : 0 ≤ (μ x).toReal := ENNReal.toReal_nonneg
      have hfail_le_one : 1 - ((iteratedDirectProduct μ hk O B z₀ ℓ x) (f x)).toReal ≤ 1 := by
        linarith [ENNReal.toReal_nonneg (a := (iteratedDirectProduct μ hk O B z₀ ℓ x) (f x))]
      by_cases hxG : x ∈ G
      · by_cases hxV : x ∈ V
        · have hf1 := iteratedDirectProduct_fail_of_verifiable f μ hk O B z₀ hxV ℓ
          have hxG' : (1 - 1 / 2 : ℝ) * ε ≤ ((directProductReduction μ hk O x) (f x)).toReal := hxG
          have hp_ge : ε / 2 ≤ ((directProductReduction μ hk O x) (f x)).toReal := by linarith
          have hp_le1 : ((directProductReduction μ hk O x) (f x)).toReal ≤ 1 :=
            ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
          have hf2 : (1 - ((directProductReduction μ hk O x) (f x)).toReal) ^ ℓ ≤
              (1 - ε / 2) ^ ℓ :=
            pow_le_pow_left₀ (by linarith) (by linarith) ℓ
          have hf3 : 1 - ((iteratedDirectProduct μ hk O B z₀ ℓ x) (f x)).toReal ≤ γ :=
            hf1.trans (hf2.trans hpow_le)
          simp only [Set.mem_compl_iff, hxG, not_true_eq_false, ↓reduceIte, hxV, zero_add]
          exact mul_le_mul_of_nonneg_left hf3 hμ0
        · have hmem : x ∈ Vᶜ := hxV
          simp only [hmem, ↓reduceIte]
          have h1 : (μ x).toReal * (1 - ((iteratedDirectProduct μ hk O B z₀ ℓ x) (f x)).toReal) ≤
              (μ x).toReal := mul_le_of_le_one_right hμ0 hfail_le_one
          have h2 : 0 ≤ (if x ∈ Gᶜ then (μ x).toReal else 0) := by
            by_cases h : x ∈ Gᶜ <;> simp [h, hμ0]
          have h3 : 0 ≤ (μ x).toReal * γ := mul_nonneg hμ0 hγ.le
          linarith
      · have hmem : x ∈ Gᶜ := hxG
        simp only [hmem, ↓reduceIte]
        have h1 : (μ x).toReal * (1 - ((iteratedDirectProduct μ hk O B z₀ ℓ x) (f x)).toReal) ≤
            (μ x).toReal := mul_le_of_le_one_right hμ0 hfail_le_one
        have h2 : 0 ≤ (if x ∈ Vᶜ then (μ x).toReal else 0) := by
          by_cases h : x ∈ Vᶜ <;> simp [h, hμ0]
        have h3 : 0 ≤ (μ x).toReal * γ := mul_nonneg hμ0 hγ.le
        linarith
    calc ∑ x : X, (μ x).toReal * (1 - ((iteratedDirectProduct μ hk O B z₀ ℓ x) (f x)).toReal)
        ≤ ∑ x : X, ((if x ∈ Gᶜ then (μ x).toReal else 0) +
            (if x ∈ Vᶜ then (μ x).toReal else 0) + (μ x).toReal * γ) :=
          Finset.sum_le_sum fun x _ ↦ hpt x
      _ = (μ.toOuterMeasure Gᶜ).toReal + (μ.toOuterMeasure Vᶜ).toReal +
            (∑ x : X, (μ x).toReal) * γ := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_mul, PMF.toOuterMeasure_apply_toReal]
          congr 1
          congr 1
          · refine Finset.sum_congr rfl fun x _ ↦ ?_
            by_cases hx : x ∈ Gᶜ <;> simp [hx]
          · refine Finset.sum_congr rfl fun x _ ↦ ?_
            by_cases hx : x ∈ Vᶜ <;> simp [hx]
      _ ≤ δ + ϑ + γ := by
          rw [PMF.sum_toReal μ, one_mul]
          linarith
  have hsum_split :
      (∑ x : X, (μ x).toReal * (1 - ((iteratedDirectProduct μ hk O B z₀ ℓ x) (f x)).toReal)) =
        1 - ∑ x : X, (μ x).toReal * ((iteratedDirectProduct μ hk O B z₀ ℓ x) (f x)).toReal := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, PMF.sum_toReal μ]
  linarith

end Cslib.Probability
