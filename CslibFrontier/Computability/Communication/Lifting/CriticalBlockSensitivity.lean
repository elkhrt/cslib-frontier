/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.DecisionTree.Sensitivity
public import CslibFrontier.Computability.Communication.Corruption
public import CslibFrontier.Computability.Communication.Disjointness
public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Computability.Communication.Operations
public import CslibFrontier.Computability.Communication.Lifting.Gadget
public import CslibFrontier.Computability.Communication.Nondeterministic.UniqueDisjointness
public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import CslibFrontier.Computability.Communication.Amplification
import CslibFrontier.Foundations.Combinatorics.PowersetTail
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Critical block sensitivity, gadget composition, and query-to-communication lifting

This module develops critical block sensitivity for Boolean functions and general search problems,
two-party gadget composition over constant-size and indexing gadgets, rectangle corruption for
unique disjointness, and deterministic, nondeterministic, distributional, and randomized
query-to-communication lifting lower bounds.

## Overview

1. **Query complexity measures (`Cslib.QueryComplexity`):**
   Block sensitivity `funBlockSensitivity` and certificate complexity `funCertificateComplexity`
   extend `Cslib.QueryComplexity.blockSensitivity` and `certificateComplexity` to arbitrary output
   types, agreeing identically on `BooleanFunction n`. For a search problem
   `R : BitString n → O → Prop`, an input `x` is *critical* (`IsCritical`) when `R x` has a unique
   feasible solution. The *critical block sensitivity* `criticalBlockSensitivity R` is the minimum
   over all total refinements `h` of `R` of the maximum block sensitivity of `h` over critical
   inputs. It agrees with `blockSensitivity f` on total Boolean functions, restricts cleanly to
   partial Boolean functions (`partialSearch`), and is bounded above by certificate complexity and
   decision tree depth.

2. **Gadget composition and random-self-reducible gadgets (`Cslib.Communication.Lifting`):**
   Composing an outer function `f` or search problem `R` with `n` copies of a two-party Boolean
   gadget `g : X → Y → Bool` yields `composeGadget f g` and `liftGadget R g`, matching
   `Cslib.Communication.Lifting.lift` on the indexing gadget `indGadget`. Two constructive gadget
   interfaces are provided:
   * `AndNandEmbedding g`: deterministic simulation of both conjunction and negated conjunction,
     instantiated for `indGadget m` (`2 ≤ m`) and 2-bit inner product `ip2`.
   * `RandomSelfReducibleGadget g`: public-coin randomized simulation of `z₀ ⊕ (u ∧ v)` whose
     output distribution depends only on the output bit, instantiated for 3-bit inner product `ip3`
     (via the linear group action of `GL(3, 𝔽₂)`) and transported to `indGadget m` for all `8 ≤ m`.

3. **Unique-disjointness rectangle corruption and lifting lower bounds:**
   A hard distribution `uniqueDisjDist` supported exclusively on pairs with intersection size at
   most `1` satisfies the rectangle corruption inequality `corrupted_uniqueDisjDist`. Combining it
   with block embeddings yields:
   * Direct rectangle corruption of `composeGadget f g` for every `AndNandEmbedding g`.
   * Sharp deterministic and nondeterministic lifting `bs(f) ≤ 2 · D(f ∘ g^n)` via rectangle
     covering of unique disjointness.
   * Bounded-error public-coin and private-coin randomized lifting `Ω(bs(f))` for Boolean functions
     over any `AndNandEmbedding g`, and `Ω(cbs(R))` for general total search problems over any
     `RandomSelfReducibleGadget g` (including constant-size `ip3` and indexing gadgets `indGadget`
     for `8 ≤ m`).

4. **Concrete families:**
   Explicit calculations and matching communication lower bounds for `orFn`, `parity`, the partial
   unique-one promise `orPromise`, and the relational search problem `findOneOrZero`.

## Main definitions

* `Cslib.QueryComplexity.funBlockSensitivityAt`, `Cslib.QueryComplexity.funBlockSensitivity`:
  block sensitivity for functions with arbitrary codomain.
* `Cslib.QueryComplexity.funCertificateComplexityAt`,
  `Cslib.QueryComplexity.funCertificateComplexity`: certificate complexity for arbitrary codomain.
* `Cslib.QueryComplexity.IsCritical`, `Cslib.QueryComplexity.Refines`,
  `Cslib.QueryComplexity.maxCriticalBlockSensitivity`,
  `Cslib.QueryComplexity.criticalBlockSensitivity`: critical inputs and critical block sensitivity.
* `Cslib.QueryComplexity.funSearch`, `Cslib.QueryComplexity.partialSearch`: search-problem
  encodings of total and partial functions.
* `Cslib.Communication.Lifting.evalGadget`, `Cslib.Communication.Lifting.composeGadget`,
  `Cslib.Communication.Lifting.liftGadget`: general `n`-fold gadget composition.
* `Cslib.Communication.Lifting.AndNandEmbedding`,
  `Cslib.Communication.Lifting.RandomSelfReducibleGadget`: constructive gadget interfaces.
* `Cslib.Communication.Lifting.indGadget`, `Cslib.Communication.Lifting.ip2`,
  `Cslib.Communication.Lifting.ip3`: indexing and constant-size inner-product gadgets.
* `Cslib.Communication.Lifting.uniqueDisjDist`: hard distribution on unique-disjointness inputs.

## Main results

* `Cslib.QueryComplexity.criticalBlockSensitivity_booleanFunction`: `cbs(funSearch f) = bs(f)`.
* `Cslib.QueryComplexity.criticalBlockSensitivity_le_depth`: `cbs(R) ≤ t.depth` for any solving
  decision tree `t`.
* `Cslib.Communication.Lifting.ip3RandomSelfReducible`,
  `Cslib.Communication.Lifting.indRandomSelfReducible`: random-self-reducibility of `ip3` and
  `indGadget m` (`8 ≤ m`).
* `Cslib.Communication.Lifting.corrupted_uniqueDisjDist`: rectangle corruption on unique
  disjointness.
* `Cslib.Communication.Lifting.corrupted_composeGadget`: direct rectangle corruption of
  `f ∘ g^n`.
* `Cslib.Communication.Lifting.blockSensitivity_le_two_mul_ecomplexityFun_composeGadget`: sharp
  deterministic lifting `bs(f) ≤ 2 · D(f ∘ g^n)`.
* `Cslib.Communication.Lifting.blockSensitivity_le_publicCoin_composeGadget`: randomized lifting
  `bs(f) ≤ 2 ^ 16 · R_{1/3}(f ∘ g^n) + 2 ^ 12`.
* `Cslib.Communication.Lifting.criticalBlockSensitivity_le_publicCoin_liftGadget`: randomized
  lifting `cbs(R) ≤ 2 ^ 18 · R_{1/3}(R ∘ g^n) + 2 ^ 12` for total search problems.
* `Cslib.Communication.Lifting.criticalBlockSensitivity_le_protocol_liftGadget`: deterministic
  lifting `cbs(R) ≤ 2 ^ 16 · D(R ∘ g^n) + 2 ^ 12`.
-/

public section

namespace Cslib

open Finset BitString

/-! ## : Generalized block sensitivity, certificates, and critical block sensitivity -/

namespace QueryComplexity

section ArbitraryOutput

variable {n : ℕ} {O : Type*}

/-- Block `B` is sensitive for `h : BitString n → O` at `x` when flipping all bits of `B`
changes the value of `h`. -/
@[expose] def IsSensitiveBlockFun (h : BitString n → O) (x : BitString n) (B : Block n) : Prop :=
  h (flipBlock B x) ≠ h x

/-- A finite family of pairwise disjoint blocks, each sensitive for `h` at `x`. -/
@[expose] def IsSensitiveFamilyFun (h : BitString n → O) (x : BitString n)
    (F : Finset (Block n)) : Prop :=
  (∀ B ∈ F, IsSensitiveBlockFun h x B) ∧ (F : Set (Block n)).PairwiseDisjoint id

/-- The block sensitivity of `h : BitString n → O` at `x`: the largest number of pairwise
disjoint blocks whose individual flips change `h x`. -/
noncomputable def funBlockSensitivityAt (h : BitString n → O) (x : BitString n) : ℕ :=
  open Classical in (Finset.univ.filter (IsSensitiveFamilyFun h x)).sup Finset.card

/-- The maximum block sensitivity of `h : BitString n → O` over all inputs. -/
noncomputable def funBlockSensitivity (h : BitString n → O) : ℕ :=
  Finset.univ.sup (funBlockSensitivityAt h)

/-- `S` is a certificate for `h : BitString n → O` at `x` when agreeing with `x` on `S` fixes
the output to `h x`. -/
@[expose] def IsCertificateFun (h : BitString n → O) (x : BitString n)
    (S : Finset (Fin n)) : Prop :=
  ∀ y, (∀ i ∈ S, y i = x i) → h y = h x

private lemma isCertificateFun_univ (h : BitString n → O) (x : BitString n) :
    IsCertificateFun h x Finset.univ :=
  fun _ hy => congrArg h (funext fun i => hy i (Finset.mem_univ i))

private lemma filter_isCertificateFun_nonempty (h : BitString n → O) (x : BitString n) :
    open Classical in (Finset.univ.filter (IsCertificateFun h x)).Nonempty := by
  classical
  exact ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isCertificateFun_univ h x⟩⟩

/-- The certificate complexity of `h : BitString n → O` at `x`: the smallest cardinality of a
certificate for `h` at `x`. -/
noncomputable def funCertificateComplexityAt (h : BitString n → O) (x : BitString n) : ℕ :=
  open Classical in
  (Finset.univ.filter (IsCertificateFun h x)).inf'
    (filter_isCertificateFun_nonempty h x) Finset.card

/-- The maximum certificate complexity of `h : BitString n → O` over all inputs. -/
noncomputable def funCertificateComplexity (h : BitString n → O) : ℕ :=
  Finset.univ.sup (funCertificateComplexityAt h)

/-- Lower-bound rule for `funBlockSensitivityAt`: exhibit a sensitive family. -/
theorem card_le_funBlockSensitivityAt {h : BitString n → O} {x : BitString n}
    {F : Finset (Block n)} (hF : IsSensitiveFamilyFun h x F) :
    F.card ≤ funBlockSensitivityAt h x := by
  classical
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF⟩)

/-- Pointwise block sensitivity is at most global block sensitivity. -/
theorem funBlockSensitivityAt_le_funBlockSensitivity (h : BitString n → O) (x : BitString n) :
    funBlockSensitivityAt h x ≤ funBlockSensitivity h :=
  Finset.le_sup (Finset.mem_univ x)

/-- Some sensitive family at `x` achieves `funBlockSensitivityAt h x`. -/
theorem exists_isSensitiveFamilyFun_card_eq (h : BitString n → O) (x : BitString n) :
    ∃ F : Finset (Block n), IsSensitiveFamilyFun h x F ∧ F.card = funBlockSensitivityAt h x := by
  classical
  have hne : (Finset.univ.filter (IsSensitiveFamilyFun h x)).Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · intro B hB; exact absurd hB (Finset.notMem_empty B)
    · simp
  obtain ⟨F, hF, hmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨F, (Finset.mem_filter.mp hF).2, hmax.symm⟩

/-- Upper-bound rule for `funCertificateComplexityAt`: exhibit a certificate. -/
theorem funCertificateComplexityAt_le {h : BitString n → O} {x : BitString n}
    {S : Finset (Fin n)} (hS : IsCertificateFun h x S) :
    funCertificateComplexityAt h x ≤ S.card := by
  classical
  exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)

/-- Lower-bound rule for `funCertificateComplexityAt`: a bound valid for every certificate. -/
theorem le_funCertificateComplexityAt {h : BitString n → O} {x : BitString n} {k : ℕ}
    (hk : ∀ S, IsCertificateFun h x S → k ≤ S.card) :
    k ≤ funCertificateComplexityAt h x := by
  classical
  exact Finset.le_inf' _ _ fun _ hS => hk _ (Finset.mem_filter.mp hS).2

/-- Every certificate must intersect every sensitive block. -/
theorem sensitiveBlockFun_inter_nonempty {h : BitString n → O} {x : BitString n} {B : Block n}
    (hB : IsSensitiveBlockFun h x B) {S : Finset (Fin n)} (hS : IsCertificateFun h x S) :
    (B ∩ S).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem] at hempty
  refine hB (hS _ fun i hi => ?_)
  exact flipBlock_apply_of_notMem fun hiB => hempty i (Finset.mem_inter.mpr ⟨hiB, hi⟩)

/-- A certificate has at least as many coordinates as any sensitive family has blocks. -/
theorem card_le_card_of_isSensitiveFamilyFun {h : BitString n → O} {x : BitString n}
    {F : Finset (Block n)} {S : Finset (Fin n)}
    (hF : IsSensitiveFamilyFun h x F) (hS : IsCertificateFun h x S) : F.card ≤ S.card :=
  (Finset.card_le_card_biUnion
      (fun _ hP _ hQ hPQ => Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
        (hF.2 hP hQ hPQ))
      (fun B hB => sensitiveBlockFun_inter_nonempty (hF.1 B hB) hS)).trans
    (Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right))

/-- Pointwise `bs(h, x) ≤ C(h, x)` for any codomain. -/
theorem funBlockSensitivityAt_le_funCertificateComplexityAt (h : BitString n → O)
    (x : BitString n) : funBlockSensitivityAt h x ≤ funCertificateComplexityAt h x := by
  classical
  exact Finset.sup_le fun _ hF => le_funCertificateComplexityAt fun _ hS =>
    card_le_card_of_isSensitiveFamilyFun (Finset.mem_filter.mp hF).2 hS

/-- Global `bs(h) ≤ C(h)` for any codomain. -/
theorem funBlockSensitivity_le_funCertificateComplexity (h : BitString n → O) :
    funBlockSensitivity h ≤ funCertificateComplexity h :=
  Finset.sup_mono_fun fun x _ => funBlockSensitivityAt_le_funCertificateComplexityAt h x

/-- `C(h, x) ≤ n`. -/
theorem funCertificateComplexityAt_le_card (h : BitString n → O) (x : BitString n) :
    funCertificateComplexityAt h x ≤ n :=
  (funCertificateComplexityAt_le (isCertificateFun_univ h x)).trans_eq (by simp)

/-- `bs(h, x) ≤ n`. -/
theorem funBlockSensitivityAt_le_card (h : BitString n → O) (x : BitString n) :
    funBlockSensitivityAt h x ≤ n :=
  (funBlockSensitivityAt_le_funCertificateComplexityAt h x).trans
    (funCertificateComplexityAt_le_card h x)

/-- `bs(h) ≤ n`. -/
theorem funBlockSensitivity_le_card (h : BitString n → O) : funBlockSensitivity h ≤ n :=
  Finset.sup_le fun x _ => funBlockSensitivityAt_le_card h x

/-- Generalized pointwise block sensitivity agrees with `Cslib.QueryComplexity.blockSensitivityAt`
on Boolean functions. -/
@[simp] theorem funBlockSensitivityAt_eq_blockSensitivityAt (f : BooleanFunction n)
    (x : BitString n) : funBlockSensitivityAt f x = blockSensitivityAt f x := by
  classical
  unfold funBlockSensitivityAt blockSensitivityAt sensitiveFamilies
  congr 1
  ext F
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsSensitiveFamilyFun, IsSensitiveFamily,
    IsSensitiveBlockFun, IsSensitiveBlock]

/-- Generalized block sensitivity agrees with `Cslib.QueryComplexity.blockSensitivity` on Boolean
functions. -/
@[simp] theorem funBlockSensitivity_eq_blockSensitivity (f : BooleanFunction n) :
    funBlockSensitivity f = blockSensitivity f := by
  unfold funBlockSensitivity blockSensitivity
  exact Finset.sup_congr rfl fun x _ => funBlockSensitivityAt_eq_blockSensitivityAt f x

/-- Generalized pointwise certificate complexity agrees with
`Cslib.QueryComplexity.certificateComplexityAt` on Boolean functions. -/
@[simp] theorem funCertificateComplexityAt_eq_certificateComplexityAt (f : BooleanFunction n)
    (x : BitString n) : funCertificateComplexityAt f x = certificateComplexityAt f x := by
  classical
  refine le_antisymm ?_ ?_
  · refine le_certificateComplexityAt fun S hS => ?_
    exact funCertificateComplexityAt_le hS
  · refine le_funCertificateComplexityAt fun S hS => ?_
    exact certificateComplexityAt_le hS

/-- Generalized certificate complexity agrees with `Cslib.QueryComplexity.certificateComplexity`
on Boolean functions. -/
@[simp] theorem funCertificateComplexity_eq_certificateComplexity (f : BooleanFunction n) :
    funCertificateComplexity f = certificateComplexity f := by
  unfold funCertificateComplexity certificateComplexity
  exact Finset.sup_congr rfl fun x _ => funCertificateComplexityAt_eq_certificateComplexityAt f x

end ArbitraryOutput

/-! ### Critical inputs and critical block sensitivity -/

section CriticalBlockSensitivity

variable {n : ℕ} {O : Type*}

/-- An input `x` is *critical* for a search problem `R : BitString n → O → Prop` when it has a
unique valid solution. -/
@[expose] def IsCritical (R : BitString n → O → Prop) (x : BitString n) : Prop :=
  ∃! o : O, R x o

/-- A total function `h : BitString n → O` *refines* (solves) a search problem `R` when `h x` is a
valid solution for every input `x`. -/
@[expose] def Refines (h : BitString n → O) (R : BitString n → O → Prop) : Prop :=
  ∀ x, R x (h x)

/-- The search problem associated with a total function `f : BitString n → O`. -/
@[expose] def funSearch (f : BitString n → O) : BitString n → O → Prop :=
  fun x o => f x = o

/-- The search problem associated with a partial Boolean function `(D, f)`: inputs in `D` require
answer `f x`, while inputs outside `D` accept either Boolean value. -/
@[expose] def partialSearch (D : Set (BitString n)) (f : BooleanFunction n) :
    BitString n → Bool → Prop :=
  fun x b => x ∈ D → f x = b

/-- The largest block sensitivity of a function `h` achieved at any critical input of `R`. -/
noncomputable def maxCriticalBlockSensitivity (R : BitString n → O → Prop)
    (h : BitString n → O) : ℕ :=
  open Classical in (Finset.univ.filter (IsCritical R)).sup (funBlockSensitivityAt h)

/-- The *critical block sensitivity* `cbs(R)` of a search problem `R`: the minimum over all total
refinements `h` of `R` of the maximum block sensitivity of `h` at critical inputs of `R`. -/
noncomputable def criticalBlockSensitivity (R : BitString n → O → Prop) : ℕ :=
  sInf {k : ℕ | ∃ h : BitString n → O, Refines h R ∧ maxCriticalBlockSensitivity R h = k}

/-- Every refinement `h` of `R` bounds `criticalBlockSensitivity R` from above. -/
theorem criticalBlockSensitivity_le_maxCriticalBlockSensitivity {R : BitString n → O → Prop}
    {h : BitString n → O} (hh : Refines h R) :
    criticalBlockSensitivity R ≤ maxCriticalBlockSensitivity R h :=
  Nat.sInf_le ⟨h, hh, rfl⟩

/-- For a total search problem, some refining function achieves `criticalBlockSensitivity R`. -/
theorem exists_refines_maxCriticalBlockSensitivity_eq {R : BitString n → O → Prop}
    (htot : ∀ x, ∃ o, R x o) :
    ∃ h : BitString n → O, Refines h R ∧
      maxCriticalBlockSensitivity R h = criticalBlockSensitivity R := by
  choose h₀ hh₀ using htot
  have hne : {k : ℕ | ∃ h : BitString n → O, Refines h R ∧
      maxCriticalBlockSensitivity R h = k}.Nonempty :=
    ⟨maxCriticalBlockSensitivity R h₀, h₀, hh₀, rfl⟩
  exact Nat.sInf_mem hne

/-- If `0 < criticalBlockSensitivity R`, every total refinement `h` has a critical input `x`
whose block sensitivity under `h` is at least `criticalBlockSensitivity R`. -/
theorem exists_critical_le_funBlockSensitivityAt {R : BitString n → O → Prop}
    (hpos : 0 < criticalBlockSensitivity R) {h : BitString n → O} (hh : Refines h R) :
    ∃ x : BitString n, IsCritical R x ∧
      criticalBlockSensitivity R ≤ funBlockSensitivityAt h x := by
  classical
  have hle : criticalBlockSensitivity R ≤ maxCriticalBlockSensitivity R h :=
    criticalBlockSensitivity_le_maxCriticalBlockSensitivity hh
  have hne : (Finset.univ.filter (IsCritical R)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hzero : maxCriticalBlockSensitivity R h = 0 := by
      simp [maxCriticalBlockSensitivity, hempty]
    omega
  obtain ⟨x, hx, hxmax⟩ := Finset.exists_mem_eq_sup _ hne (funBlockSensitivityAt h)
  exact ⟨x, (Finset.mem_filter.mp hx).2, hle.trans_eq hxmax⟩

/-- `maxCriticalBlockSensitivity R h ≤ n`. -/
theorem maxCriticalBlockSensitivity_le_card (R : BitString n → O → Prop) (h : BitString n → O) :
    maxCriticalBlockSensitivity R h ≤ n := by
  classical
  exact Finset.sup_le fun x _ => funBlockSensitivityAt_le_card h x

/-- `cbs(R) ≤ n` for every search problem `R`. -/
theorem criticalBlockSensitivity_le_card (R : BitString n → O → Prop) :
    criticalBlockSensitivity R ≤ n := by
  by_cases hne : {k : ℕ | ∃ h : BitString n → O, Refines h R ∧
      maxCriticalBlockSensitivity R h = k}.Nonempty
  · obtain ⟨k, h, hh, rfl⟩ := hne
    exact (criticalBlockSensitivity_le_maxCriticalBlockSensitivity hh).trans
      (maxCriticalBlockSensitivity_le_card R h)
  · simp [criticalBlockSensitivity, Set.not_nonempty_iff_eq_empty.mp hne]

/-- Every input is critical for the search problem of a total function. -/
@[simp] theorem isCritical_funSearch (f : BitString n → O) (x : BitString n) :
    IsCritical (funSearch f) x :=
  ⟨f x, rfl, fun _ ho => ho.symm⟩

/-- A function refines `funSearch f` if and only if it equals `f`. -/
@[simp] theorem refines_funSearch_iff {f h : BitString n → O} :
    Refines h (funSearch f) ↔ h = f :=
  ⟨fun hh => funext fun x => (hh x).symm, fun hh _ => hh ▸ rfl⟩

/-- For any total function `f : BitString n → O`, `cbs(funSearch f) = bs(f)`. -/
theorem criticalBlockSensitivity_funSearch (f : BitString n → O) :
    criticalBlockSensitivity (funSearch f) = funBlockSensitivity f := by
  classical
  have hmax : maxCriticalBlockSensitivity (funSearch f) f = funBlockSensitivity f := by
    unfold maxCriticalBlockSensitivity funBlockSensitivity
    congr 1
    ext x
    simp
  have hset : {k : ℕ | ∃ h : BitString n → O, Refines h (funSearch f) ∧
      maxCriticalBlockSensitivity (funSearch f) h = k} = {funBlockSensitivity f} := by
    ext k
    simp only [Set.mem_ofPred_eq, refines_funSearch_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, rfl, rfl⟩; exact hmax
    · rintro rfl; exact ⟨f, rfl, hmax⟩
  rw [criticalBlockSensitivity, hset, csInf_singleton]

/-- For a Boolean function `f : BooleanFunction n`, `cbs(funSearch f) = bs(f)`. -/
theorem criticalBlockSensitivity_booleanFunction (f : BooleanFunction n) :
    criticalBlockSensitivity (funSearch f) = blockSensitivity f := by
  rw [criticalBlockSensitivity_funSearch, funBlockSensitivity_eq_blockSensitivity]

/-- For a partial Boolean function `(D, f)`, an input is critical iff it lies in the domain `D`. -/
theorem isCritical_partialSearch_iff (D : Set (BitString n)) (f : BooleanFunction n)
    (x : BitString n) : IsCritical (partialSearch D f) x ↔ x ∈ D := by
  constructor
  · rintro ⟨b, _, huniq⟩
    by_contra hxD
    have hfalse : false = b := huniq false fun h => absurd h hxD
    have htrue : true = b := huniq true fun h => absurd h hxD
    exact Bool.false_ne_true (hfalse.trans htrue.symm)
  · intro hxD
    exact ⟨f x, fun _ => rfl, fun b hb => (hb hxD).symm⟩

/-- `cbs(partialSearch D f) ≤ bs(f)`: the ambient total function `f` is one valid extension. -/
theorem criticalBlockSensitivity_partialSearch_le_blockSensitivity (D : Set (BitString n))
    (f : BooleanFunction n) :
    criticalBlockSensitivity (partialSearch D f) ≤ blockSensitivity f := by
  classical
  refine (criticalBlockSensitivity_le_maxCriticalBlockSensitivity
    (R := partialSearch D f) (h := f) fun _ _ => rfl).trans ?_
  rw [← funBlockSensitivity_eq_blockSensitivity]
  exact Finset.sup_mono (Finset.filter_subset _ _)

/-- On `Set.univ`, `partialSearch` recovers `blockSensitivity`. -/
theorem criticalBlockSensitivity_partialSearch_univ (f : BooleanFunction n) :
    criticalBlockSensitivity (partialSearch Set.univ f) = blockSensitivity f := by
  have heq : partialSearch Set.univ f = funSearch f := by
    funext x b
    simp [partialSearch, funSearch]
  rw [heq, criticalBlockSensitivity_booleanFunction]

/-- Any decision tree solving a search problem `R` has depth at least `cbs(R)`. -/
theorem criticalBlockSensitivity_le_depth {R : BitString n → O → Prop}
    {t : DecisionTree (Fin n) O} (ht : ∀ x, R x (t.eval x)) :
    criticalBlockSensitivity R ≤ t.depth := by
  classical
  refine (criticalBlockSensitivity_le_maxCriticalBlockSensitivity (h := t.eval) ht).trans ?_
  refine Finset.sup_le fun x _ => ?_
  have hcert : IsCertificateFun t.eval x (t.queries x) :=
    fun y hy => t.eval_eq_of_forall_mem_queries hy
  exact (funBlockSensitivityAt_le_funCertificateComplexityAt t.eval x).trans
    ((funCertificateComplexityAt_le hcert).trans (t.card_queries_le_depth x))

/-- For a Boolean function `f`, `cbs(funSearch f) ≤ C(f)`. -/
theorem criticalBlockSensitivity_funSearch_le_certificateComplexity (f : BooleanFunction n) :
    criticalBlockSensitivity (funSearch f) ≤ certificateComplexity f := by
  rw [criticalBlockSensitivity_booleanFunction]
  exact blockSensitivity_le_certificateComplexity f

/-- For a Boolean function `f`, `cbs(funSearch f) ≤ D(f)`. -/
theorem criticalBlockSensitivity_funSearch_le_decisionTree_complexity (f : BooleanFunction n) :
    criticalBlockSensitivity (funSearch f) ≤ DecisionTree.complexity f :=
  (criticalBlockSensitivity_funSearch_le_certificateComplexity f).trans
    (DecisionTree.certificateComplexity_le_complexity f)

end CriticalBlockSensitivity

end QueryComplexity

/-! ## : Gadget composition and random-self-reducible gadgets -/

namespace Communication.Lifting

open Probability

section GadgetComposition

variable {n : ℕ} {X Y O : Type*}

/-- Evaluate `n` independent copies of a two-party Boolean gadget `g : X → Y → Bool`. -/
@[expose] def evalGadget (g : X → Y → Bool) (x : Fin n → X) (y : Fin n → Y) : BitString n :=
  fun i => g (x i) (y i)

@[simp] theorem evalGadget_apply (g : X → Y → Bool) (x : Fin n → X) (y : Fin n → Y) (i : Fin n) :
    evalGadget g x y i = g (x i) (y i) :=
  rfl

/-- Composing a function `f : BitString n → O` with `n` copies of a gadget `g`. -/
@[expose] def composeGadget (f : BitString n → O) (g : X → Y → Bool) :
    (Fin n → X) → (Fin n → Y) → O :=
  fun x y => f (evalGadget g x y)

/-- Lifting a search problem `R : BitString n → O → Prop` with `n` copies of a gadget `g`. -/
@[expose] def liftGadget (R : BitString n → O → Prop) (g : X → Y → Bool) :
    (Fin n → X) → (Fin n → Y) → O → Prop :=
  fun x y o => R (evalGadget g x y) o

/-- The indexing gadget `Ind_m : Fin m × (Fin m → Bool) → Bool`, returning Bob's bit at Alice's
pointer. -/
@[expose] def indGadget (m : ℕ) (a : Fin m) (w : Fin m → Bool) : Bool :=
  w a

/-- `evalGadget (indGadget m)` coincides with `Cslib.Communication.Lifting.ind`. -/
@[simp] theorem evalGadget_indGadget {m : ℕ} (x : Fin n → Fin m) (y : Fin n → Fin m → Bool) :
    evalGadget (indGadget m) x y = ind x y :=
  rfl

/-- `liftGadget R (indGadget m)` coincides with `Cslib.Communication.Lifting.lift R`. -/
@[simp] theorem liftGadget_indGadget {m : ℕ} (R : BitString n → O → Prop) :
    liftGadget R (indGadget m) = lift (m := m) R :=
  rfl

/-- Simulate a decision tree over any gadget `g` using a protocol `pg` that computes `g`. -/
def ofDecisionTreeGadget (pg : Protocol X Y Bool) :
    DecisionTree (Fin n) O → Protocol (Fin n → X) (Fin n → Y) O
  | .leaf o => .output o
  | .node i t₀ t₁ =>
      (pg.comap (fun x => x i) (fun y => y i)).bind fun b =>
        cond b (ofDecisionTreeGadget pg t₁) (ofDecisionTreeGadget pg t₀)

@[simp] theorem run_ofDecisionTreeGadget {g : X → Y → Bool} {pg : Protocol X Y Bool}
    (hpg : pg.run = g) (t : DecisionTree (Fin n) O) (x : Fin n → X) (y : Fin n → Y) :
    (ofDecisionTreeGadget pg t).run x y = t.eval (evalGadget g x y) := by
  induction t with
  | leaf o => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [ofDecisionTreeGadget, Protocol.run_bind, Protocol.run_comap, hpg,
      DecisionTree.eval_node, evalGadget_apply]
    cases g (x i) (y i) <;> simp [ih₀, ih₁]

theorem depth_ofDecisionTreeGadget_le (pg : Protocol X Y Bool) (t : DecisionTree (Fin n) O) :
    (ofDecisionTreeGadget pg t).depth ≤ t.depth * pg.depth := by
  induction t with
  | leaf o => simp [ofDecisionTreeGadget]
  | node i t₀ t₁ ih₀ ih₁ =>
    refine (Protocol.depth_bind_le (d := max t₀.depth t₁.depth * pg.depth) fun b => ?_).trans ?_
    · cases b
      · exact ih₀.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
      · exact ih₁.trans (Nat.mul_le_mul_right _ (le_max_right _ _))
    · rw [Protocol.depth_comap, DecisionTree.depth_node, Nat.succ_mul]
      omega

/-- **Query-to-communication upper bound for general gadgets.** If a decision tree `t` solves `R`
and a protocol `pg` computes `g`, then `R ∘ g^n` has communication complexity at most
`t.depth · pg.depth`. -/
theorem ecomplexity_liftGadget_le {R : BitString n → O → Prop} {g : X → Y → Bool}
    {t : DecisionTree (Fin n) O} {pg : Protocol X Y Bool}
    (ht : ∀ z, R z (t.eval z)) (hpg : pg.run = g) :
    Protocol.ecomplexity (liftGadget R g) Set.univ Set.univ ≤ (t.depth * pg.depth : ℕ) := by
  refine (Protocol.ecomplexity_le_depth (p := ofDecisionTreeGadget pg t) fun x _ y _ => ?_).trans
    (by exact_mod_cast depth_ofDecisionTreeGadget_le pg t)
  simp only [liftGadget, run_ofDecisionTreeGadget hpg]
  exact ht _

/-- **Function composition upper bound:** `D(f ∘ g^n) ≤ D(f) · D(g)`. -/
theorem ecomplexityFun_composeGadget_le (f : BitString n → O) (g : X → Y → Bool) :
    Protocol.ecomplexityFun (composeGadget f g) ≤
      (DecisionTree.complexity f : ℕ∞) * Protocol.ecomplexityFun g := by
  cases hg : Protocol.ecomplexityFun g using ENat.recTopCoe with
  | top =>
    by_cases h0 : DecisionTree.complexity f = 0
    · obtain ⟨t, ht, hd⟩ := DecisionTree.exists_computes_depth_eq_complexity f
      have ht0 : t.depth = 0 := hd.trans h0
      cases t with
      | leaf o =>
        refine (Protocol.ecomplexityFun_le_depth (p := Protocol.output o) ?_).trans (by simp)
        funext x y
        exact ht (evalGadget g x y)
      | node _ _ _ => simp [DecisionTree.depth_node] at ht0
    · rw [ENat.mul_top (by exact_mod_cast h0)]
      exact le_top
  | coe dg =>
    obtain ⟨pg, hpg, hdg⟩ := Protocol.ecomplexityFun_le_iff.mp hg.le
    obtain ⟨t, ht, hdt⟩ := DecisionTree.exists_computes_depth_eq_complexity f
    have hle := ecomplexity_liftGadget_le (R := QueryComplexity.funSearch f) (g := g)
      (fun z => (ht z).symm) hpg
    have hEq : Protocol.ecomplexity (liftGadget (QueryComplexity.funSearch f) g)
        Set.univ Set.univ = Protocol.ecomplexityFun (composeGadget f g) := rfl
    rw [hEq] at hle
    refine hle.trans ?_
    rw [← hdt]
    exact_mod_cast Nat.mul_le_mul_left t.depth hdg

end GadgetComposition

/-! ### Constructive gadget interfaces -/

section GadgetInterfaces

/-- A deterministic embedding of both conjunction (`z₀ = false`) and negated conjunction
(`z₀ = true`) into a two-party Boolean gadget `g : X → Y → Bool`. -/
structure AndNandEmbedding {X Y : Type*} (g : X → Y → Bool) where
  /-- Alice's encoder given base bit `z₀` and input bit `u`. -/
  alice : Bool → Bool → X
  /-- Bob's encoder given base bit `z₀` and input bit `v`. -/
  bob : Bool → Bool → Y
  /-- Correctness: `g` evaluates to `z₀ ⊕ (u ∧ v)`. -/
  eval_eq : ∀ z₀ u v, g (alice z₀ u) (bob z₀ v) = xor z₀ (u && v)

/-- Transport an `AndNandEmbedding` across a deterministic gadget simulation. -/
def AndNandEmbedding.comap {X Y X' Y' : Type*} {g : X → Y → Bool} {g' : X' → Y' → Bool}
    (E : AndNandEmbedding g) (a : X → X') (b : Y → Y')
    (h : ∀ x y, g' (a x) (b y) = g x y) : AndNandEmbedding g' where
  alice z₀ u := a (E.alice z₀ u)
  bob z₀ v := b (E.bob z₀ v)
  eval_eq z₀ u v := (h _ _).trans (E.eval_eq z₀ u v)

/-- A random-self-reducible two-party Boolean gadget `g : X → Y → Bool`: using public coins from a
finite nonempty type `Coin`, Alice and Bob encode `(u, v)` with base bit `z₀` so that `g` always
evaluates to `z₀ ⊕ (u ∧ v)` and the joint input distribution depends solely on `z₀ ⊕ (u ∧ v)`. -/
structure RandomSelfReducibleGadget {X Y : Type*} (g : X → Y → Bool) where
  /-- Finite public-coin alphabet for one gadget coordinate. -/
  Coin : Type
  [fintypeCoin : Fintype Coin]
  [nonemptyCoin : Nonempty Coin]
  /-- Alice's randomized encoder. -/
  alice : Bool → Coin → Bool → X
  /-- Bob's randomized encoder. -/
  bob : Bool → Coin → Bool → Y
  /-- Pointwise correctness on every coin outcome. -/
  eval_eq : ∀ z₀ r u v, g (alice z₀ r u) (bob z₀ r v) = xor z₀ (u && v)
  /-- Canonical output distribution on `g⁻¹(b)` for each target bit `b`. -/
  dist : Bool → PMF (X × Y)
  /-- Random-self-reducibility: pushing uniform coins through the encoders produces `dist` of the
  output bit alone. -/
  map_uniform_eq : ∀ z₀ u v,
    (PMF.uniformOfFintype Coin).map (fun r => (alice z₀ r u, bob z₀ r v)) =
      dist (xor z₀ (u && v))

attribute [instance] RandomSelfReducibleGadget.fintypeCoin
  RandomSelfReducibleGadget.nonemptyCoin

/-- Every random-self-reducible gadget restricts to an `AndNandEmbedding` by fixing any coin. -/
noncomputable def RandomSelfReducibleGadget.toAndNandEmbedding {X Y : Type*} {g : X → Y → Bool}
    (G : RandomSelfReducibleGadget g) : AndNandEmbedding g :=
  let r₀ : G.Coin := Classical.arbitrary G.Coin
  { alice := fun z₀ u => G.alice z₀ r₀ u
    bob := fun z₀ v => G.bob z₀ r₀ v
    eval_eq := fun z₀ u v => G.eval_eq z₀ r₀ u v }

/-- Transport a `RandomSelfReducibleGadget` along a deterministic simulation of `g` by `g'`. -/
noncomputable def RandomSelfReducibleGadget.comap {X Y X' Y' : Type*}
    {g : X → Y → Bool} {g' : X' → Y' → Bool}
    (G : RandomSelfReducibleGadget g) (a : X → X') (b : Y → Y')
    (h : ∀ x y, g' (a x) (b y) = g x y) : RandomSelfReducibleGadget g' where
  Coin := G.Coin
  alice z₀ r u := a (G.alice z₀ r u)
  bob z₀ r v := b (G.bob z₀ r v)
  eval_eq z₀ r u v := (h _ _).trans (G.eval_eq z₀ r u v)
  dist bit := (G.dist bit).map (Prod.map a b)
  map_uniform_eq z₀ u v := by
    rw [← G.map_uniform_eq z₀ u v, PMF.map_comp]
    rfl

/-- Every pair in the support of `G.dist b` evaluates `g` to `b`. -/
theorem RandomSelfReducibleGadget.eval_eq_of_mem_support {X Y : Type*} {g : X → Y → Bool}
    (G : RandomSelfReducibleGadget g) {b : Bool} {q : X × Y} (hq : q ∈ (G.dist b).support) :
    g q.1 q.2 = b := by
  have hlaw := G.map_uniform_eq b false false
  simp only [Bool.false_and, Bool.xor_false] at hlaw
  rw [← hlaw, PMF.mem_support_map_iff] at hq
  obtain ⟨r, -, hr⟩ := hq
  rw [← hr]
  simpa using G.eval_eq b r false false

/-- The `n`-fold product distribution `μ_z` on `(Fin n → X) × (Fin n → Y)` induced by a
random-self-reducible gadget `G` on bit string `z : BitString n`. -/
noncomputable def RandomSelfReducibleGadget.productDist {n : ℕ} {X Y : Type*} {g : X → Y → Bool}
    (G : RandomSelfReducibleGadget g) (z : BitString n) :
    PMF ((Fin n → X) × (Fin n → Y)) :=
  (PMF.piFin fun j : Fin n => G.dist (z j)).map fun w => (fun j => (w j).1, fun j => (w j).2)

/-- Every pair in the support of `G.productDist z` evaluates `evalGadget g` to `z`. -/
theorem RandomSelfReducibleGadget.evalGadget_eq_of_mem_support_productDist {n : ℕ}
    {X Y : Type*} {g : X → Y → Bool} (G : RandomSelfReducibleGadget g) (z : BitString n)
    {q : (Fin n → X) × (Fin n → Y)} (hq : q ∈ (G.productDist z).support) :
    evalGadget g q.1 q.2 = z := by
  rw [RandomSelfReducibleGadget.productDist, PMF.mem_support_map_iff] at hq
  obtain ⟨w, hw, rfl⟩ := hq
  funext j
  exact G.eval_eq_of_mem_support ((PMF.mem_support_piFin_iff _ _).mp hw j)

/-! ### Concrete constant-size and indexing gadgets -/

/-- Every indexing gadget `indGadget m` with `2 ≤ m` has an `AndNandEmbedding`. -/
def indAndNandEmbedding {m : ℕ} (hm : 2 ≤ m) : AndNandEmbedding (indGadget m) where
  alice _ u := if u then ⟨1, by omega⟩ else ⟨0, by omega⟩
  bob z₀ v := fun i => if i.val = 1 then xor z₀ v else z₀
  eval_eq z₀ u v := by cases z₀ <;> cases u <;> cases v <;> rfl

/-- Constant-size 2-bit inner product gadget over `𝔽₂`. -/
@[expose] def ip2 (x y : BitString 2) : Bool :=
  xor (x 0 && y 0) (x 1 && y 1)

/-- The 2-bit inner product gadget has an `AndNandEmbedding`. -/
def ip2AndNandEmbedding : AndNandEmbedding ip2 where
  alice z₀ u := ![u, z₀]
  bob z₀ v := ![v, z₀]
  eval_eq z₀ u v := by cases z₀ <;> cases u <;> cases v <;> decide

/-- Constant-size 3-bit inner product gadget over `𝔽₂`. -/
@[expose] def ip3 (x y : BitString 3) : Bool :=
  xor (x 0 && y 0) (xor (x 1 && y 1) (x 2 && y 2))

private def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

private def zMod2ToBool (a : ZMod 2) : Bool := decide (a = 1)

private abbrev GL3F2 : Type := Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)

private def gl3Act (M : GL3F2) (p : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) :
    (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) :=
  (M.val.mulVec p.1, M.inv.transpose.mulVec p.2)

private theorem gl3Act_mul (M N : GL3F2) (p : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) :
    gl3Act (M * N) p = gl3Act M (gl3Act N p) := by
  unfold gl3Act
  ext i
  · exact congrFun (Matrix.mulVec_mulVec p.1 M.val N.val).symm i
  · have hinv : (M * N).inv.transpose = M.inv.transpose * N.inv.transpose :=
      Matrix.transpose_mul N.inv M.inv
    rw [hinv]
    exact congrFun (Matrix.mulVec_mulVec p.2 M.inv.transpose N.inv.transpose).symm i

private theorem dotProduct_gl3Act (M : GL3F2) (p : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) :
    dotProduct (gl3Act M p).1 (gl3Act M p).2 = dotProduct p.1 p.2 := by
  unfold gl3Act
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.transpose_mul,
    M.inv_val, Matrix.transpose_one, Matrix.vecMul_one]

private theorem ip3_eq_zMod2ToBool_dotProduct (u v : Fin 3 → ZMod 2) :
    ip3 (fun i => zMod2ToBool (u i)) (fun i => zMod2ToBool (v i)) =
      zMod2ToBool (dotProduct u v) := by
  unfold ip3 dotProduct
  dsimp only
  rw [Fin.sum_univ_three]
  generalize u 0 = a0, u 1 = a1, u 2 = a2, v 0 = b0, v 1 = b1, v 2 = b2
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;>
    fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;> decide

private def ip3BaseX (z₀ u : Bool) : Fin 3 → ZMod 2 :=
  ![boolToZMod2 u, 1, boolToZMod2 z₀]

private def ip3BaseY (z₀ v : Bool) : Fin 3 → ZMod 2 :=
  ![boolToZMod2 v, boolToZMod2 z₀, boolToZMod2 (!z₀)]

private def ip3CanonPair : Bool → (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)
  | false => (![0, 1, 0], ![0, 0, 1])
  | true => (![0, 1, 1], ![0, 1, 0])

private def mkGL3 (A Ainv : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (h1 : A * Ainv = 1) (h2 : Ainv * A = 1) : GL3F2 :=
  ⟨A, Ainv, h1, h2⟩

private theorem exists_gl3Act_eq_base (z₀ u v : Bool) :
    ∃ A : GL3F2, gl3Act A (ip3CanonPair (xor z₀ (u && v))) = (ip3BaseX z₀ u, ip3BaseY z₀ v) := by
  cases z₀ <;> cases u <;> cases v
  · exact ⟨1, by ext i <;> fin_cases i <;> decide⟩
  · refine ⟨mkGL3 ![![1, 0, 0], ![0, 1, 0], ![1, 0, 1]] ![![1, 0, 0], ![0, 1, 0], ![1, 0, 1]]
      (by decide) (by decide), ?_⟩
    ext i <;> fin_cases i <;> decide
  · refine ⟨mkGL3 ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]] ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]]
      (by decide) (by decide), ?_⟩
    ext i <;> fin_cases i <;> decide
  · refine ⟨mkGL3 ![![1, 0, 1], ![0, 0, 1], ![1, 1, 1]] ![![1, 1, 0], ![1, 0, 1], ![0, 1, 0]]
      (by decide) (by decide), ?_⟩
    ext i <;> fin_cases i <;> decide
  · exact ⟨1, by ext i <;> fin_cases i <;> decide⟩
  · refine ⟨mkGL3 ![![1, 0, 0], ![1, 1, 0], ![1, 0, 1]] ![![1, 0, 0], ![1, 1, 0], ![1, 0, 1]]
      (by decide) (by decide), ?_⟩
    ext i <;> fin_cases i <;> decide
  · refine ⟨mkGL3 ![![1, 0, 1], ![0, 1, 0], ![0, 0, 1]] ![![1, 0, 1], ![0, 1, 0], ![0, 0, 1]]
      (by decide) (by decide), ?_⟩
    ext i <;> fin_cases i <;> decide
  · refine ⟨mkGL3 ![![1, 1, 0], ![1, 1, 1], ![0, 1, 0]] ![![1, 0, 1], ![0, 0, 1], ![1, 1, 0]]
      (by decide) (by decide), ?_⟩
    ext i <;> fin_cases i <;> decide

private theorem uniformOfFintype_map_gl3Act_right (A : GL3F2)
    (p : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) :
    (PMF.uniformOfFintype GL3F2).map (fun M => gl3Act M (gl3Act A p)) =
      (PMF.uniformOfFintype GL3F2).map (fun M => gl3Act M p) := by
  have hcomp : (fun M : GL3F2 => gl3Act M (gl3Act A p)) =
      (fun M : GL3F2 => gl3Act M p) ∘ (Equiv.mulRight A) := by
    funext M
    exact (gl3Act_mul M A p).symm
  rw [hcomp, ← PMF.map_comp]
  refine congrArg (PMF.map _) ?_
  ext M
  rw [PMF.map_equiv_apply, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply]

/-- **Random-self-reducibility of the constant-size 3-bit inner product gadget `ip3`.**
Sampling `M ∈ GL(3, 𝔽₂)` uniformly and mapping `(x_base, y_base) ↦ (M x_base, (M⁻¹)ᵀ y_base)`
preserves the inner product `z₀ ⊕ (u ∧ v)` and produces a distribution depending solely on that
output bit. -/
noncomputable def ip3RandomSelfReducible : RandomSelfReducibleGadget ip3 where
  Coin := GL3F2
  alice z₀ M u := fun i => zMod2ToBool ((gl3Act M (ip3BaseX z₀ u, ip3BaseY z₀ false)).1 i)
  bob z₀ M v := fun i => zMod2ToBool ((gl3Act M (ip3BaseX z₀ false, ip3BaseY z₀ v)).2 i)
  eval_eq z₀ M u v := by
    have h1 : (gl3Act M (ip3BaseX z₀ u, ip3BaseY z₀ false)).1 =
        (gl3Act M (ip3BaseX z₀ u, ip3BaseY z₀ v)).1 := rfl
    have h2 : (gl3Act M (ip3BaseX z₀ false, ip3BaseY z₀ v)).2 =
        (gl3Act M (ip3BaseX z₀ u, ip3BaseY z₀ v)).2 := rfl
    rw [h1, h2, ip3_eq_zMod2ToBool_dotProduct, dotProduct_gl3Act]
    cases z₀ <;> cases u <;> cases v <;> decide
  dist b := (PMF.uniformOfFintype GL3F2).map fun M =>
    (fun i => zMod2ToBool ((gl3Act M (ip3CanonPair b)).1 i),
     fun i => zMod2ToBool ((gl3Act M (ip3CanonPair b)).2 i))
  map_uniform_eq z₀ u v := by
    obtain ⟨A, hA⟩ := exists_gl3Act_eq_base z₀ u v
    set toBS : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) → BitString 3 × BitString 3 :=
      fun q => (fun i => zMod2ToBool (q.1 i), fun i => zMod2ToBool (q.2 i))
    have hlhs : (fun M : GL3F2 =>
        (fun i => zMod2ToBool ((gl3Act M (ip3BaseX z₀ u, ip3BaseY z₀ false)).1 i),
         fun i => zMod2ToBool ((gl3Act M (ip3BaseX z₀ false, ip3BaseY z₀ v)).2 i))) =
        toBS ∘ (fun M : GL3F2 => gl3Act M (gl3Act A (ip3CanonPair (xor z₀ (u && v))))) := by
      funext M
      rw [hA]
      rfl
    have hrhs : (fun M : GL3F2 =>
        (fun i => zMod2ToBool ((gl3Act M (ip3CanonPair (xor z₀ (u && v)))).1 i),
         fun i => zMod2ToBool ((gl3Act M (ip3CanonPair (xor z₀ (u && v)))).2 i))) =
        toBS ∘ (fun M : GL3F2 => gl3Act M (ip3CanonPair (xor z₀ (u && v)))) := rfl
    rw [hlhs, hrhs, ← PMF.map_comp, ← PMF.map_comp, uniformOfFintype_map_gl3Act_right]

/-- **Random-self-reducibility of the indexing gadget `indGadget m` for every `8 ≤ m`.**
Obtained by embedding `ip3` into `indGadget m` via `BitString.equivFin 3`. -/
noncomputable def indRandomSelfReducible {m : ℕ} (hm : 8 ≤ m) :
    RandomSelfReducibleGadget (indGadget m) :=
  ip3RandomSelfReducible.comap
    (fun x => Fin.castLE hm (BitString.equivFin 3 x))
    (fun y i =>
      if hi : i.val < 8 then ip3 ((BitString.equivFin 3).symm ⟨i.val, hi⟩) y else false)
    (fun x y => by
      simp only [indGadget, Fin.val_castLE]
      have hlt : (BitString.equivFin 3 x).val < 8 := (BitString.equivFin 3 x).isLt
      simp [hlt])

end GadgetInterfaces

/-! ## : Unique-disjointness hard distribution and rectangle corruption -/

section UniqueDisjointnessCorruption

/-- Transport a `Corrupted` bound along a product map `(a, b)` that preserves the target predicate
on the support of `ν`. No finiteness on the target types `X', Y'` is required. -/
theorem corrupted_map_prod {X Y X' Y' Z Z' : Type*} [Finite X] [Finite Y]
    [DecidableEq Z] [DecidableEq Z']
    {ν : PMF (X × Y)} {f : X → Y → Z} {z : Z} {α δ : ℝ}
    (hcorr : Corrupted ν f z α δ)
    (a : X → X') (b : Y → Y') {f' : X' → Y' → Z'} {z' : Z'}
    (hiff : ∀ q ∈ ν.support, f' (a q.1) (b q.2) = z' ↔ f q.1 q.2 = z) :
    Corrupted (ν.map (Prod.map a b)) f' z' α δ := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  intro A' B'
  set A : Finset X := Finset.univ.filter fun x => a x ∈ A'
  set B : Finset Y := Finset.univ.filter fun y => b y ∈ B'
  have hsum_eq : ∀ (P : X' → Y' → Prop) (Q : X → Y → Prop) [∀ x y, Decidable (P x y)]
      [∀ x y, Decidable (Q x y)],
      (∀ q ∈ ν.support, P (a q.1) (b q.2) ↔ Q q.1 q.2) →
      ∑ x' ∈ A', ∑ y' ∈ B',
          (if P x' y' then ((ν.map (Prod.map a b)) (x', y')).toReal else 0) =
        ∑ x ∈ A, ∑ y ∈ B, (if Q x y then (ν (x, y)).toReal else 0) := by
    intro P Q _ _ hPQ
    have h1 :
        ∑ x' ∈ A', ∑ y' ∈ B',
          (if P x' y' then ((ν.map (Prod.map a b)) (x', y')).toReal else 0) =
        ∑ q' ∈ A' ×ˢ B',
          ∑ q : X × Y,
            if q' = Prod.map a b q then (if P q'.1 q'.2 then (ν q).toReal else 0) else 0 := by
      rw [← Finset.sum_product']
      refine Finset.sum_congr rfl fun q' _ => ?_
      rw [Probability.PMF.map_apply_toReal]
      by_cases hP : P q'.1 q'.2
      · simp only [hP, ↓reduceIte]
      · simp [hP]
    rw [h1, Finset.sum_comm]
    have h2 :
        ∑ q : X × Y, ∑ q' ∈ A' ×ˢ B',
          (if q' = Prod.map a b q then (if P q'.1 q'.2 then (ν q).toReal else 0) else 0) =
        ∑ q : X × Y,
          if Prod.map a b q ∈ A' ×ˢ B' then
            (if Q q.1 q.2 then (ν q).toReal else 0)
          else 0 := by
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_ite_eq']
      by_cases hmem : Prod.map a b q ∈ A' ×ˢ B'
      · simp only [hmem, ↓reduceIte]
        by_cases hsupp : q ∈ ν.support
        · simp only [Prod.map_fst, Prod.map_snd, hPQ q hsupp]
        · have hz : ν q = 0 := by simpa [_root_.PMF.mem_support_iff] using hsupp
          simp [hz]
      · simp [hmem]
    rw [h2, Fintype.sum_prod_type]
    have h3 :
        ∑ x : X, ∑ y : Y,
          (if Prod.map a b (x, y) ∈ A' ×ˢ B' then
            (if Q x y then (ν (x, y)).toReal else 0)
          else 0) =
        ∑ x ∈ A, ∑ y ∈ B, (if Q x y then (ν (x, y)).toReal else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_filter]
      by_cases hx : a x ∈ A'
      · simp only [hx, ↓reduceIte, Prod.map_apply, Finset.mem_product, true_and]
      · simp [hx]
    exact h3
  have hpos := hsum_eq (fun x' y' => f' x' y' = z') (fun x y => f x y = z) hiff
  have hneg := hsum_eq (fun x' y' => f' x' y' ≠ z') (fun x y => f x y ≠ z)
    (fun q hq => not_congr (hiff q hq))
  have hneg' :
      ∑ x' ∈ A', ∑ y' ∈ B',
        (if f' x' y' = z' then 0 else ((ν.map (Prod.map a b)) (x', y')).toReal) =
      ∑ x ∈ A, ∑ y ∈ B, (if f x y = z then 0 else (ν (x, y)).toReal) := by
    simpa only [ite_not] using hneg
  rw [hpos, hneg']
  exact hcorr A B

/-- Under a product pushforward preserving the target event on the support of `ν`, the event
probability is preserved. -/
theorem toOuterMeasure_map_prod_eq {X Y X' Y' Z Z' : Type*}
    {ν : PMF (X × Y)} {f : X → Y → Z} {z : Z}
    (a : X → X') (b : Y → Y') {f' : X' → Y' → Z'} {z' : Z'}
    (hiff : ∀ q ∈ ν.support, f' (a q.1) (b q.2) = z' ↔ f q.1 q.2 = z) :
    ((ν.map (Prod.map a b)).toOuterMeasure {q' | f' q'.1 q'.2 = z'}).toReal =
      (ν.toOuterMeasure {q | f q.1 q.2 = z}).toReal := by
  classical
  rw [PMF.toOuterMeasure_map_apply]
  congr 1
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun q => ?_
  by_cases hsupp : q ∈ ν.support
  · rw [Set.indicator_apply, Set.indicator_apply]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Prod.map_fst, Prod.map_snd, hiff q hsupp]
  · have hz : ν q = 0 := by simpa [_root_.PMF.mem_support_iff] using hsupp
    rw [Set.indicator_apply, Set.indicator_apply]
    split_ifs <;> simp [hz]

section HardUniqueDisjDist

variable {U : Type*} [DecidableEq U] [Fintype U]

/-- Ordered triples `⟨point, left, right⟩` partitioning a `(2 m + 1)`-element universe into a
distinguished coordinate and two disjoint `m`-element blocks. -/
private def udisjParts (U : Type*) [DecidableEq U] [Fintype U] (m : ℕ) :
    Finset (Disjointness.Partition U) :=
  Finset.univ.filter fun T =>
    T.point ∉ T.left ∧ T.point ∉ T.right ∧ Disjoint T.left T.right ∧
      #T.left = m ∧ #T.right = m

private theorem mem_udisjParts {m : ℕ} {T : Disjointness.Partition U} :
    T ∈ udisjParts U m ↔
      T.point ∉ T.left ∧ T.point ∉ T.right ∧ Disjoint T.left T.right ∧
        #T.left = m ∧ #T.right = m := by
  simp only [udisjParts, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem udisj_compl_insert {m : ℕ} (hU : Fintype.card U = 2 * m + 1)
    {T : Disjointness.Partition U} (hT : T ∈ udisjParts U m) :
    (insert T.point T.right)ᶜ = T.left := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := mem_udisjParts.mp hT
  symm
  refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) ?_
  · rw [Finset.mem_compl, Finset.mem_insert, not_or]
    exact ⟨fun h => h1 (h ▸ ha), fun h => Finset.disjoint_left.mp h3 ha h⟩
  · rw [Finset.card_compl, Finset.card_insert_of_notMem h2, hU, h4, h5]
    omega

private theorem udisj_mem_parts_of_compl {m : ℕ} (hU : Fintype.card U = 2 * m + 1)
    {Ty : Finset U} (hTy : #Ty = m) {i : U} (hi : i ∈ Tyᶜ) :
    (⟨i, (insert i Ty)ᶜ, Ty⟩ : Disjointness.Partition U) ∈ udisjParts U m := by
  rw [Finset.mem_compl] at hi
  refine mem_udisjParts.mpr ⟨by simp, hi,
    Finset.disjoint_left.mpr fun _ ha haTy =>
      Finset.mem_compl.mp ha (Finset.mem_insert_of_mem haTy), ?_, hTy⟩
  rw [Finset.card_compl, Finset.card_insert_of_notMem hi, hU, hTy]; omega

private theorem udisj_sum_parts {m : ℕ} (hU : Fintype.card U = 2 * m + 1)
    {M : Type*} [AddCommMonoid M] (F : Disjointness.Partition U → M) :
    ∑ T ∈ udisjParts U m, F T =
      ∑ Ty ∈ Finset.powersetCard m Finset.univ, ∑ i ∈ Tyᶜ, F ⟨i, (insert i Ty)ᶜ, Ty⟩ := by
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun T => ⟨T.right, T.point⟩)
    (fun x => ⟨x.2, (insert x.2 x.1)ᶜ, x.1⟩) ?_ ?_ ?_ (fun _ _ => rfl) ?_
  · intro T hT
    obtain ⟨_, h2, _, _, h5⟩ := mem_udisjParts.mp hT
    exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h5⟩,
      Finset.mem_compl.mpr h2⟩
  · intro ⟨Ty, i⟩ hx
    exact udisj_mem_parts_of_compl hU
      (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hx).1).2 (Finset.mem_sigma.mp hx).2
  · intro T hT
    ext <;> simp only [udisj_compl_insert hU hT]
  · intro T hT
    simp only [udisj_compl_insert hU hT]

private theorem udisj_sum_parts_swap {m : ℕ} {M : Type*} [AddCommMonoid M]
    (F : Disjointness.Partition U → M) :
    ∑ T ∈ udisjParts U m, F T =
      ∑ T ∈ udisjParts U m, F ⟨T.point, T.right, T.left⟩ := by
  refine Finset.sum_nbij' (fun T => ⟨T.point, T.right, T.left⟩)
    (fun T => ⟨T.point, T.right, T.left⟩) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) <;>
  · intro T hT
    obtain ⟨h1, h2, h3, h4, h5⟩ := mem_udisjParts.mp hT
    exact mem_udisjParts.mpr ⟨h2, h1, h3.symm, h5, h4⟩

private theorem udisj_card_parts_pos {m : ℕ} (hU : Fintype.card U = 2 * m + 1) :
    0 < #(udisjParts U m) := by
  have hcard : #(udisjParts U m) = #(Finset.powersetCard m (Finset.univ : Finset U)) * (m + 1) := by
    rw [Finset.card_eq_sum_ones, udisj_sum_parts hU]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl fun Ty hTy => by
      rw [Finset.card_compl, hU, (Finset.mem_powersetCard.mp hTy).2],
      Finset.sum_const, smul_eq_mul]
    exact congrArg (_ * ·) (by omega)
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, hU]
  exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.succ_pos m)

private def udisjLow (A : Finset (Finset U)) (s : Finset U) : ℕ :=
  #{x ∈ A | x ⊆ s}

private def udisjHigh (A : Finset (Finset U)) (i : U) (s : Finset U) : ℕ :=
  #{x ∈ A | i ∈ x ∧ x ⊆ sᶜ}

private theorem udisjLow_compl_insert (A : Finset (Finset U)) (i : U) (s : Finset U) :
    udisjLow A (insert i s)ᶜ = #{x ∈ A | x ⊆ sᶜ ∧ i ∉ x} := by
  unfold udisjLow
  congr 1
  refine Finset.filter_congr fun x _ => ?_
  simp only [Finset.subset_iff, Finset.mem_compl, Finset.mem_insert, not_or]
  exact ⟨fun h => ⟨fun a ha => (h ha).2, fun hi => (h hi).1 rfl⟩,
    fun h a ha => ⟨fun hai => h.2 (hai ▸ ha), h.1 ha⟩⟩

omit [Fintype U] in
private theorem udisjLow_le_two_pow (A : Finset (Finset U)) (s : Finset U) :
    udisjLow A s ≤ 2 ^ #s := by
  rw [← Finset.card_powerset]
  exact Finset.card_le_card fun x hx => Finset.mem_powerset.mpr (Finset.mem_filter.mp hx).2

private theorem udisj_four_mul_bad_le {m r : ℕ} (hU : Fintype.card U = 2 * m + 1)
    (A B : Finset (Finset U)) (hr : 48 * r ≤ m + 1) :
    4 * ∑ T ∈ udisjParts U m with 3 * udisjHigh A T.point T.right < udisjLow A T.left,
          ((udisjLow A T.left : ℝ) * udisjLow B T.right) ≤
      ∑ T ∈ udisjParts U m, ((udisjLow A T.left : ℝ) * udisjLow B T.right) +
        18 * #(udisjParts U m) * 4 ^ m * (27 / 32) ^ r := by
  have h1 : ∀ (Ty : Finset U), #Ty = m →
      4 * ∑ i ∈ Tyᶜ with
          3 * udisjHigh A i Ty < udisjLow A (insert i Ty)ᶜ,
            ((udisjLow A (insert i Ty)ᶜ : ℝ) * udisjLow B Ty) ≤
        ∑ i ∈ Tyᶜ, ((udisjLow A (insert i Ty)ᶜ : ℝ) * udisjLow B Ty) +
          18 * (m + 1) * 4 ^ m * (27 / 32) ^ r := by
    intro Ty hTy
    have hc : #Tyᶜ = m + 1 := by rw [Finset.card_compl, hU, hTy]; omega
    have htail := Cslib.four_mul_sum_card_filter_notMem_le A Tyᶜ (r := r) (j := 12 * r) (by omega)
    have hrew : ∀ i : U, #{x ∈ A | x ⊆ Tyᶜ ∧ i ∉ x} = udisjLow A (insert i Ty)ᶜ := fun i =>
      (udisjLow_compl_insert A i Ty).symm
    simp only [hrew, hc] at htail
    have hslack : 8 * ((m + 1 : ℕ) : ℝ) * (27 / 32 : ℝ) ^ r +
        (((12 * r : ℕ) : ℝ) + 1) * 2 ^ (12 * r) * (3 / 4) ^ (m + 1) ≤
        9 * ((m + 1 : ℕ) : ℝ) * (27 / 32) ^ r := by
      have hm1 : ((12 * r : ℕ) : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 12 * r + 1 ≤ m + 1 by omega)
      have hpow1 : (3 / 4 : ℝ) ^ (m + 1) ≤ (3 / 4) ^ (48 * r) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hr
      have hpow2 : (2 : ℝ) ^ (12 * r) * (3 / 4) ^ (48 * r) ≤ (27 / 32) ^ r := by
        rw [pow_mul, pow_mul, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by norm_num) r
      have hprod : (((12 * r : ℕ) : ℝ) + 1) * 2 ^ (12 * r) * (3 / 4) ^ (m + 1) ≤
          ((m + 1 : ℕ) : ℝ) * (27 / 32) ^ r := by
        calc (((12 * r : ℕ) : ℝ) + 1) * 2 ^ (12 * r) * (3 / 4) ^ (m + 1)
            ≤ ((m + 1 : ℕ) : ℝ) * (2 ^ (12 * r) * (3 / 4) ^ (48 * r)) := by
              rw [mul_assoc]; gcongr
          _ ≤ ((m + 1 : ℕ) : ℝ) * (27 / 32) ^ r :=
              mul_le_mul_of_nonneg_left hpow2 (by positivity)
      linarith
    have hb_le : (udisjLow B Ty : ℝ) ≤ 2 ^ m := by
      rw [← hTy]; exact_mod_cast udisjLow_le_two_pow B Ty
    have hmul := mul_le_mul_of_nonneg_right htail (Nat.cast_nonneg (udisjLow B Ty))
    have h2 : (2 : ℝ) ^ (m + 1) * (9 * ((m + 1 : ℕ) : ℝ) * (27 / 32) ^ r) *
        (udisjLow B Ty : ℝ) ≤ 18 * (m + 1) * 4 ^ m * (27 / 32) ^ r := by
      have h4m : (2 : ℝ) ^ (m + 1) * 2 ^ m = 2 * 4 ^ m := by
        rw [pow_succ, show (4 : ℝ) ^ m = 2 ^ m * 2 ^ m by rw [← mul_pow]; norm_num]; ring
      calc (2 : ℝ) ^ (m + 1) * (9 * ((m + 1 : ℕ) : ℝ) * (27 / 32) ^ r) * (udisjLow B Ty : ℝ)
          ≤ (2 : ℝ) ^ (m + 1) * (9 * ((m + 1 : ℕ) : ℝ) * (27 / 32) ^ r) * 2 ^ m := by gcongr
        _ = 9 * ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (m + 1) * 2 ^ m) * (27 / 32) ^ r := by ring
        _ = 18 * (m + 1) * 4 ^ m * (27 / 32) ^ r := by rw [h4m]; push_cast; ring
    have hmain : (2 : ℝ) ^ (m + 1) *
        (8 * ((m + 1 : ℕ) : ℝ) * (27 / 32) ^ r +
          (((12 * r : ℕ) : ℝ) + 1) * 2 ^ (12 * r) * (3 / 4) ^ (m + 1)) *
        (udisjLow B Ty : ℝ) ≤ 18 * (m + 1) * 4 ^ m * (27 / 32) ^ r :=
      le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hslack (by positivity)) (Nat.cast_nonneg _)) h2
    rw [mul_assoc, add_mul, Finset.sum_mul, Finset.sum_mul] at hmul
    change 4 * ∑ i ∈ Tyᶜ with 3 * #{x ∈ A | i ∈ x ∧ x ⊆ Tyᶜ} < udisjLow A (insert i Ty)ᶜ,
        (udisjLow A (insert i Ty)ᶜ : ℝ) * udisjLow B Ty ≤ _
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.powersetCard m (Finset.univ : Finset U))
    fun Ty hTy => h1 Ty (Finset.mem_powersetCard.mp hTy).2
  have hcard : #(udisjParts U m) = #(Finset.powersetCard m (Finset.univ : Finset U)) * (m + 1) := by
    rw [Finset.card_eq_sum_ones, udisj_sum_parts hU]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl fun Ty hTy => by
      rw [Finset.card_compl, hU, (Finset.mem_powersetCard.mp hTy).2],
      Finset.sum_const, smul_eq_mul]
    exact congrArg (_ * ·) (by omega)
  have hlhs :
      ∑ T ∈ udisjParts U m with 3 * udisjHigh A T.point T.right < udisjLow A T.left,
        ((udisjLow A T.left : ℝ) * udisjLow B T.right) =
      ∑ Ty ∈ Finset.powersetCard m Finset.univ,
        ∑ i ∈ Tyᶜ with 3 * udisjHigh A i Ty < udisjLow A (insert i Ty)ᶜ,
          ((udisjLow A (insert i Ty)ᶜ : ℝ) * udisjLow B Ty) := by
    rw [Finset.sum_filter, udisj_sum_parts hU]
    exact Finset.sum_congr rfl fun Ty _ => (Finset.sum_filter _ _).symm
  rw [hlhs, Finset.mul_sum, udisj_sum_parts hU]
  calc ∑ Ty ∈ Finset.powersetCard m Finset.univ,
        4 * ∑ i ∈ Tyᶜ with 3 * udisjHigh A i Ty < udisjLow A (insert i Ty)ᶜ,
          (udisjLow A (insert i Ty)ᶜ : ℝ) * udisjLow B Ty
      ≤ ∑ Ty ∈ Finset.powersetCard m Finset.univ,
          (∑ i ∈ Tyᶜ, (udisjLow A (insert i Ty)ᶜ : ℝ) * udisjLow B Ty +
            18 * (m + 1) * 4 ^ m * (27 / 32) ^ r) := hsum
    _ = (∑ Ty ∈ Finset.powersetCard m Finset.univ,
          ∑ i ∈ Tyᶜ, (udisjLow A (insert i Ty)ᶜ : ℝ) * udisjLow B Ty) +
        18 * #(udisjParts U m) * 4 ^ m * (27 / 32) ^ r := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
        push_cast
        ring

private theorem udisj_sum_low_mul_low_le {m r : ℕ} (hU : Fintype.card U = 2 * m + 1)
    (A B : Finset (Finset U)) (hr : 48 * r ≤ m + 1) :
    ∑ T ∈ udisjParts U m, ((udisjLow A T.left : ℝ) * udisjLow B T.right) ≤
      18 * ∑ T ∈ udisjParts U m, ((udisjHigh A T.point T.right : ℝ) * udisjHigh B T.point T.left) +
        18 * #(udisjParts U m) * 4 ^ m * (27 / 32) ^ r := by
  have hX := udisj_four_mul_bad_le hU A B hr
  have hY := udisj_four_mul_bad_le hU B A hr
  rw [udisj_sum_parts_swap (m := m) (fun T => (udisjLow B T.left : ℝ) * udisjLow A T.right)] at hY
  have hY' : 4 * ∑ T ∈ udisjParts U m with 3 * udisjHigh B T.point T.left < udisjLow B T.right,
        ((udisjLow A T.left : ℝ) * udisjLow B T.right) ≤
      ∑ T ∈ udisjParts U m, ((udisjLow A T.left : ℝ) * udisjLow B T.right) +
        18 * #(udisjParts U m) * 4 ^ m * (27 / 32) ^ r := by
    have hsw : ∑ T ∈ udisjParts U m with 3 * udisjHigh B T.point T.right < udisjLow B T.left,
          ((udisjLow B T.left : ℝ) * udisjLow A T.right) =
        ∑ T ∈ udisjParts U m with 3 * udisjHigh B T.point T.left < udisjLow B T.right,
          ((udisjLow A T.left : ℝ) * udisjLow B T.right) := by
      rw [Finset.sum_filter, udisj_sum_parts_swap, Finset.sum_filter]
      exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [← hsw]
    simpa only [mul_comm] using hY
  have hpt : ∀ T ∈ udisjParts U m,
      (udisjLow A T.left : ℝ) * udisjLow B T.right ≤
        (if 3 * udisjHigh A T.point T.right < udisjLow A T.left then
            (udisjLow A T.left : ℝ) * udisjLow B T.right else 0) +
          (if 3 * udisjHigh B T.point T.left < udisjLow B T.right then
            (udisjLow A T.left : ℝ) * udisjLow B T.right else 0) +
          9 * ((udisjHigh A T.point T.right : ℝ) * udisjHigh B T.point T.left) := by
    intro T _
    have hnn1 : 0 ≤ (udisjLow A T.left : ℝ) * udisjLow B T.right := by positivity
    have hnn2 : 0 ≤ (udisjHigh A T.point T.right : ℝ) * udisjHigh B T.point T.left := by positivity
    by_cases hx : 3 * udisjHigh A T.point T.right < udisjLow A T.left <;>
      by_cases hy : 3 * udisjHigh B T.point T.left < udisjLow B T.right
    · simp only [hx, hy, ↓reduceIte]; linarith
    · simp only [hx, hy, ↓reduceIte]; linarith
    · simp only [hx, hy, ↓reduceIte]; linarith
    · simp only [hx, hy, ↓reduceIte]
      push Not at hx hy
      have hx' : (udisjLow A T.left : ℝ) ≤ 3 * udisjHigh A T.point T.right := by exact_mod_cast hx
      have hy' : (udisjLow B T.right : ℝ) ≤ 3 * udisjHigh B T.point T.left := by exact_mod_cast hy
      have := mul_le_mul hx' hy' (Nat.cast_nonneg _) (by positivity)
      linarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_filter, ← Finset.sum_filter] at hsum
  linarith

/-- Weight function for the unique-disjointness hard distribution on pairs of subsets of a
`(2 m + 1)`-element universe: draw a uniformly random partition `⟨i, Tx, Ty⟩` into `{i}`, `Tx`,
`Ty` of sizes `1, m, m` and uniformly random `x ⊆ Tx, y ⊆ Ty`; with probability `1 / 2` output the
disjoint pair `(x, y)` and otherwise `(x ∪ {i}, y ∪ {i})`, which meets in exactly `{i}`. -/
private noncomputable def udisjWeight (m : ℕ) (q : Finset U × Finset U) : ℝ :=
  (∑ T ∈ udisjParts U m,
    ((if q.1 ⊆ T.left then (1 : ℝ) else 0) * (if q.2 ⊆ T.right then 1 else 0) +
      (if T.point ∈ q.1 ∧ q.1 ⊆ T.rightᶜ then 1 else 0) *
        (if T.point ∈ q.2 ∧ q.2 ⊆ T.leftᶜ then 1 else 0))) /
    (2 * #(udisjParts U m) * 4 ^ m)

private theorem udisjWeight_nonneg (m : ℕ) (q : Finset U × Finset U) :
    0 ≤ udisjWeight m q := by
  unfold udisjWeight
  refine div_nonneg (Finset.sum_nonneg fun _ _ => ?_) (by positivity)
  split_ifs <;> norm_num

private theorem udisj_inter_eq_singleton_of_part {m : ℕ} (hU : Fintype.card U = 2 * m + 1)
    {T : Disjointness.Partition U} (hT : T ∈ udisjParts U m) {x y : Finset U}
    (hx1 : T.point ∈ x) (hx2 : x ⊆ T.rightᶜ) (hy1 : T.point ∈ y) (hy2 : y ⊆ T.leftᶜ) :
    x ∩ y = {T.point} := by
  have hcompl := udisj_compl_insert hU hT
  ext a
  simp only [Finset.mem_inter, Finset.mem_singleton]
  constructor
  · rintro ⟨hax, hay⟩
    by_contra hne
    have hnotR : a ∉ T.right := Finset.mem_compl.mp (hx2 hax)
    have hnotL : a ∉ T.left := Finset.mem_compl.mp (hy2 hay)
    have haL : a ∈ T.left := by
      rw [← hcompl, Finset.mem_compl, Finset.mem_insert, not_or]
      exact ⟨hne, hnotR⟩
    exact hnotL haL
  · rintro rfl
    exact ⟨hx1, hy1⟩

private theorem udisj_ite_weight {m : ℕ} (x y : Finset U) :
    (if decide (Disjoint x y) = true then udisjWeight m (x, y) else 0) =
      (∑ T ∈ udisjParts U m,
        (if x ⊆ T.left then (1 : ℝ) else 0) * (if y ⊆ T.right then 1 else 0)) /
        (2 * #(udisjParts U m) * 4 ^ m) ∧
    (if decide (Disjoint x y) = true then 0 else udisjWeight m (x, y)) =
      (∑ T ∈ udisjParts U m,
        (if T.point ∈ x ∧ x ⊆ T.rightᶜ then (1 : ℝ) else 0) *
          (if T.point ∈ y ∧ y ⊆ T.leftᶜ then 1 else 0)) /
        (2 * #(udisjParts U m) * 4 ^ m) := by
  unfold udisjWeight
  by_cases h : Disjoint x y
  · have hz (T : Disjointness.Partition U) :
        (if T.point ∈ x ∧ x ⊆ T.rightᶜ then (1 : ℝ) else 0) *
          (if T.point ∈ y ∧ y ⊆ T.leftᶜ then 1 else 0) = 0 := by
      split_ifs with h1 h2
      · exact absurd h2.1 (Finset.disjoint_left.mp h h1.1)
      all_goals norm_num
    simp only [h, decide_true, ↓reduceIte, hz, add_zero, Finset.sum_const_zero, zero_div, and_self]
  · have hz {T : Disjointness.Partition U} (hT : T ∈ udisjParts U m) :
        (if x ⊆ T.left then (1 : ℝ) else 0) * (if y ⊆ T.right then 1 else 0) = 0 := by
      split_ifs with h1 h2
      · exact absurd ((mem_udisjParts.mp hT).2.2.1.mono h1 h2) h
      all_goals norm_num
    simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨(div_eq_zero_iff.mpr (.inl (Finset.sum_eq_zero fun T hT => hz hT))).symm,
      congrArg (· / _) (Finset.sum_congr rfl fun T hT => by rw [hz hT, zero_add])⟩

private theorem udisj_sum_rect {m : ℕ} (A B : Finset (Finset U)) :
    (∑ x ∈ A, ∑ y ∈ B, (if decide (Disjoint x y) = true then udisjWeight m (x, y) else 0)) =
      (∑ T ∈ udisjParts U m, ((udisjLow A T.left : ℝ) * udisjLow B T.right)) /
        (2 * #(udisjParts U m) * 4 ^ m) ∧
    (∑ x ∈ A, ∑ y ∈ B, (if decide (Disjoint x y) = true then 0 else udisjWeight m (x, y))) =
      (∑ T ∈ udisjParts U m,
        ((udisjHigh A T.point T.right : ℝ) * udisjHigh B T.point T.left)) /
        (2 * #(udisjParts U m) * 4 ^ m) := by
  have hswap : ∀ (p q : Disjointness.Partition U → Finset U → Prop)
      [∀ T x, Decidable (p T x)] [∀ T y, Decidable (q T y)],
      ∑ x ∈ A, ∑ y ∈ B,
        (∑ T ∈ udisjParts U m, (if p T x then (1 : ℝ) else 0) * (if q T y then 1 else 0)) /
          (2 * #(udisjParts U m) * 4 ^ m) =
      (∑ T ∈ udisjParts U m, (#{x ∈ A | p T x} : ℝ) * #{y ∈ B | q T y}) /
        (2 * #(udisjParts U m) * 4 ^ m) := by
    intro p q _ _
    simp only [← Finset.sum_div]
    congr 1
    calc ∑ x ∈ A, ∑ y ∈ B, ∑ T ∈ udisjParts U m,
            (if p T x then (1 : ℝ) else 0) * (if q T y then 1 else 0)
        = ∑ x ∈ A, ∑ T ∈ udisjParts U m, ∑ y ∈ B,
            (if p T x then (1 : ℝ) else 0) * (if q T y then 1 else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ T ∈ udisjParts U m, ∑ x ∈ A, ∑ y ∈ B,
            (if p T x then (1 : ℝ) else 0) * (if q T y then 1 else 0) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun T _ => by
          rw [← Finset.sum_mul_sum, Finset.sum_boole, Finset.sum_boole]
  exact ⟨by
      simp only [fun x y => (udisj_ite_weight (m := m) x y).1]
      exact hswap (fun T x => x ⊆ T.left) (fun T y => y ⊆ T.right),
    by
      simp only [fun x y => (udisj_ite_weight (m := m) x y).2]
      exact hswap (fun T x => T.point ∈ x ∧ x ⊆ T.rightᶜ)
        (fun T y => T.point ∈ y ∧ y ⊆ T.leftᶜ)⟩

private theorem udisj_sum_univ {m : ℕ} (hU : Fintype.card U = 2 * m + 1) :
    (∑ x : Finset U, ∑ y : Finset U,
      (if decide (Disjoint x y) = true then udisjWeight m (x, y) else 0)) = 1 / 2 ∧
    (∑ x : Finset U, ∑ y : Finset U,
      (if decide (Disjoint x y) = true then 0 else udisjWeight m (x, y))) = 1 / 2 := by
  have hP : (0 : ℝ) < #(udisjParts U m) := by exact_mod_cast udisj_card_parts_pos hU
  have h4m : (2 ^ m : ℝ) * 2 ^ m = 4 ^ m := by rw [← mul_pow]; norm_num
  have hlow (s : Finset U) : udisjLow Finset.univ s = 2 ^ #s := by
    rw [udisjLow, ← Finset.card_powerset]
    exact congrArg Finset.card (Finset.ext fun _ => by simp)
  have hhigh {i : U} {s : Finset U} (hi : i ∉ s) : udisjHigh Finset.univ i s = 2 ^ (#sᶜ - 1) := by
    have hi' : i ∈ sᶜ := Finset.mem_compl.mpr hi
    have h1 : udisjHigh Finset.univ i s = #{x ∈ sᶜ.powerset | i ∈ x} :=
      congrArg Finset.card (Finset.ext fun _ => by simp [and_comm])
    have h2 : {x ∈ sᶜ.powerset | i ∉ x} = (sᶜ.erase i).powerset :=
      Finset.ext fun _ => by simp [Finset.subset_erase]
    have h3 := (Finset.card_filter_add_card_filter_not (s := sᶜ.powerset) fun x => i ∈ x).trans
      (Finset.card_powerset sᶜ)
    have h5 : 2 ^ #sᶜ = 2 ^ (#sᶜ - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i, hi'⟩)]
    rw [h2, Finset.card_powerset, Finset.card_erase_of_mem hi', h5] at h3
    rw [h1]
    omega
  have hcompl {s : Finset U} (h : #s = m) : #sᶜ - 1 = m := by
    simp only [Finset.card_compl, hU, h]; omega
  obtain ⟨hrect1, hrect2⟩ := udisj_sum_rect (U := U) (m := m) Finset.univ Finset.univ
  refine ⟨?_, ?_⟩
  · rw [hrect1, Finset.sum_congr rfl fun T hT => by
      rw [hlow, hlow, (mem_udisjParts.mp hT).2.2.2.1, (mem_udisjParts.mp hT).2.2.2.2,
        Nat.cast_pow, Nat.cast_ofNat, h4m], Finset.sum_const, nsmul_eq_mul]
    field_simp
  · rw [hrect2, Finset.sum_congr rfl fun T hT => by
      obtain ⟨h1, h2, -, h4, h5⟩ := mem_udisjParts.mp hT
      rw [hhigh h2, hhigh h1, hcompl h4, hcompl h5, Nat.cast_pow, Nat.cast_ofNat, h4m],
      Finset.sum_const, nsmul_eq_mul]
    field_simp

/-- The hard distribution on pairs of subsets of a `(2 m + 1)`-element universe supported
exclusively on disjoint pairs (`|x ∩ y| = 0`, total mass `1 / 2`) and unique-intersection pairs
(`|x ∩ y| = 1`, total mass `1 / 2`). -/
noncomputable def uniqueDisjDist (m : ℕ) (hU : Fintype.card U = 2 * m + 1) :
    PMF (Finset U × Finset U) :=
  PMF.ofFintype (fun q => ENNReal.ofReal (udisjWeight m q)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun q _ => udisjWeight_nonneg m q]
    have hsum : ∑ q : Finset U × Finset U, udisjWeight m q = 1 := by
      obtain ⟨h1, h2⟩ := udisj_sum_univ hU
      rw [Fintype.sum_prod_type]
      calc ∑ x : Finset U, ∑ y : Finset U, udisjWeight m (x, y)
          = ∑ x : Finset U, ∑ y : Finset U,
              ((if decide (Disjoint x y) = true then udisjWeight m (x, y) else 0) +
                (if decide (Disjoint x y) = true then 0 else udisjWeight m (x, y))) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
        _ = 1 := by simp only [Finset.sum_add_distrib, h1, h2]; norm_num
    rw [hsum, ENNReal.ofReal_one])

private theorem uniqueDisjDist_apply_toReal {m : ℕ} (hU : Fintype.card U = 2 * m + 1)
    (q : Finset U × Finset U) : (uniqueDisjDist m hU q).toReal = udisjWeight m q := by
  rw [uniqueDisjDist, PMF.ofFintype_apply, ENNReal.toReal_ofReal (udisjWeight_nonneg m q)]

/-- **Unique-intersection support property:** every pair in the support of `uniqueDisjDist` is
either disjoint or intersects in a single element. -/
theorem mem_support_uniqueDisjDist {m : ℕ} (hU : Fintype.card U = 2 * m + 1)
    {q : Finset U × Finset U} (hq : q ∈ (uniqueDisjDist m hU).support) :
    Disjoint q.1 q.2 ∨ (q.1 ∩ q.2).card = 1 := by
  have hpos : 0 < udisjWeight m q := by
    rw [← uniqueDisjDist_apply_toReal hU q]
    exact ENNReal.toReal_pos (by simpa [_root_.PMF.mem_support_iff] using hq) (PMF.apply_ne_top _ _)
  unfold udisjWeight at hpos
  have hsum_pos : 0 < ∑ T ∈ udisjParts U m,
      ((if q.1 ⊆ T.left then (1 : ℝ) else 0) * (if q.2 ⊆ T.right then 1 else 0) +
        (if T.point ∈ q.1 ∧ q.1 ⊆ T.rightᶜ then 1 else 0) *
          (if T.point ∈ q.2 ∧ q.2 ⊆ T.leftᶜ then 1 else 0)) :=
    (div_pos_iff_of_pos_right (by
      have : (0 : ℝ) < #(udisjParts U m) := by exact_mod_cast udisj_card_parts_pos hU
      positivity)).mp hpos
  have hex : ∃ T ∈ udisjParts U m,
      0 < (if q.1 ⊆ T.left then (1 : ℝ) else 0) * (if q.2 ⊆ T.right then 1 else 0) +
        (if T.point ∈ q.1 ∧ q.1 ⊆ T.rightᶜ then 1 else 0) *
          (if T.point ∈ q.2 ∧ q.2 ⊆ T.leftᶜ then 1 else 0) := by
    by_contra! hle
    linarith [Finset.sum_nonpos fun T hT => hle T hT]
  obtain ⟨T, hT, hTpos⟩ := hex
  by_cases h1 : q.1 ⊆ T.left ∧ q.2 ⊆ T.right
  · exact Or.inl ((mem_udisjParts.mp hT).2.2.1.mono h1.1 h1.2)
  · right
    have hfirst : (if q.1 ⊆ T.left then (1 : ℝ) else 0) *
        (if q.2 ⊆ T.right then 1 else 0) = 0 := by
      split_ifs with ha hb
      · exact absurd ⟨ha, hb⟩ h1
      all_goals norm_num
    rw [hfirst, zero_add] at hTpos
    have h2 : (T.point ∈ q.1 ∧ q.1 ⊆ T.rightᶜ) ∧ (T.point ∈ q.2 ∧ q.2 ⊆ T.leftᶜ) := by
      by_contra hnot
      have hzero : (if T.point ∈ q.1 ∧ q.1 ⊆ T.rightᶜ then (1 : ℝ) else 0) *
          (if T.point ∈ q.2 ∧ q.2 ⊆ T.leftᶜ then 1 else 0) = 0 := by
        split_ifs with ha hb
        · exact absurd ⟨ha, hb⟩ hnot
        all_goals norm_num
      linarith
    rw [udisj_inter_eq_singleton_of_part hU hT h2.1.1 h2.1.2 h2.2.1 h2.2.2,
      Finset.card_singleton]

/-- Under `uniqueDisjDist`, disjoint pairs carry exact probability `1 / 2`. -/
theorem uniqueDisjDist_toOuterMeasure_disjoint {m : ℕ} (hU : Fintype.card U = 2 * m + 1) :
    ((uniqueDisjDist m hU).toOuterMeasure
      {q | decide (Disjoint q.1 q.2) = true}).toReal = 1 / 2 := by
  rw [Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
  simp only [Set.mem_ofPred_eq, uniqueDisjDist_apply_toReal]
  exact (udisj_sum_univ hU).1

/-- **Rectangle corruption for unique disjointness:** on every rectangle `A × B`, the
unique-intersection mass is at least `1 / 18` of the disjoint mass, up to `(27 / 32) ^ r / 2`
whenever `48 r ≤ m + 1`. -/
theorem corrupted_uniqueDisjDist {m r : ℕ} (hU : Fintype.card U = 2 * m + 1)
    (hr : 48 * r ≤ m + 1) :
    Corrupted (uniqueDisjDist m hU) (fun x y => decide (Disjoint x y)) true (1 / 18)
      ((27 / 32) ^ r / 2) := by
  intro A B
  simp only [uniqueDisjDist_apply_toReal]
  obtain ⟨h1, h2⟩ := udisj_sum_rect (U := U) (m := m) A B
  rw [h1, h2]
  have hP : (0 : ℝ) < #(udisjParts U m) := by exact_mod_cast udisj_card_parts_pos hU
  have h := div_le_div_of_nonneg_right (udisj_sum_low_mul_low_le hU A B hr)
    (by positivity : (0 : ℝ) ≤ 2 * #(udisjParts U m) * 4 ^ m)
  have hcancel : (18 * #(udisjParts U m) * 4 ^ m * (27 / 32) ^ r : ℝ) /
      (2 * #(udisjParts U m) * 4 ^ m) = 9 * (27 / 32) ^ r := by
    field_simp; ring
  rw [add_div, mul_div_assoc, hcancel] at h
  linarith

private theorem udisj_le_of_mul_pow_le {r c : ℕ} (h : 13 * 32 ^ r ≤ 576 * 2 ^ c * 27 ^ r) :
    r ≤ 5 * c + 29 := by
  set q := r / 5
  set t := r % 5
  have hr : r = 5 * q + t := (Nat.div_add_mod r 5).symm
  have h1 : 2 ^ q * 27 ^ (5 * q) ≤ 32 ^ (5 * q) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) q
  have h2 : 27 ^ t ≤ 32 ^ t := Nat.pow_le_pow_left (by norm_num) t
  have h3 : 13 * 2 ^ q * 27 ^ r ≤ 576 * 2 ^ c * 27 ^ r :=
    calc 13 * 2 ^ q * 27 ^ r = 13 * (2 ^ q * 27 ^ (5 * q)) * 27 ^ t := by
          rw [hr, pow_add]; ring
      _ ≤ 13 * 32 ^ (5 * q) * 32 ^ t := by gcongr
      _ = 13 * 32 ^ r := by rw [hr, pow_add]; ring
      _ ≤ 576 * 2 ^ c * 27 ^ r := h
  have h4 : 13 * 2 ^ q ≤ 576 * 2 ^ c := Nat.le_of_mul_le_mul_right h3 (by positivity)
  have h5 : q < c + 6 := by
    by_contra hq
    have h6 : 2 ^ c * 2 ^ 6 ≤ 2 ^ q := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right two_pos (by omega)
    have : 0 < 2 ^ c := by positivity
    omega
  omega

/-- **Distributional lower bound for unique disjointness:** any deterministic protocol erring with
probability at most `1 / 64` under `uniqueDisjDist` sends at least `((m + 1) / 48 - 29) / 5`
bits. -/
theorem div_le_mul_distributionalComplexity_uniqueDisj_add {m : ℕ}
    (hU : Fintype.card U = 2 * m + 1) {ε : ℝ} (hε : ε ≤ 1 / 64) :
    (((m + 1) / 48 : ℕ) : ℕ∞) ≤
      5 * Protocol.distributionalComplexity ε (fun x y b => decide (Disjoint x y) = b)
        (uniqueDisjDist m hU) + 29 := by
  have hanti : Protocol.distributionalComplexity (1 / 64)
      (fun x y b => decide (Disjoint x y) = b) (uniqueDisjDist m hU) ≤
      Protocol.distributionalComplexity ε
        (fun x y b => decide (Disjoint x y) = b) (uniqueDisjDist m hU) :=
    Protocol.distributionalComplexity_anti hε
  refine le_trans ?_ (add_le_add_left (mul_le_mul_right hanti _) _)
  cases h : Protocol.distributionalComplexity (1 / 64)
      (fun x y b => decide (Disjoint x y) = b) (uniqueDisjDist m hU)
    using ENat.recTopCoe with
  | top => simp
  | coe c =>
    set r := (m + 1) / 48
    have hr : 48 * r ≤ m + 1 := Nat.mul_div_le (m + 1) 48
    have hbound := (corrupted_uniqueDisjDist hU hr).mul_sub_le_of_distributionalComplexity_le
      (by norm_num) h.le
    rw [uniqueDisjDist_toOuterMeasure_disjoint] at hbound
    have hreal : (13 : ℝ) * 32 ^ r ≤ 576 * 2 ^ c * 27 ^ r := by
      have h13 : (13 : ℝ) / 1152 ≤ 2 ^ c * ((27 / 32) ^ r / 2) := by linarith
      rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, div_div, le_div_iff₀ (by positivity)] at h13
      linarith
    exact_mod_cast udisj_le_of_mul_pow_le (by exact_mod_cast hreal)

/-- The promise domain for unique disjointness: pairs of subsets that are either disjoint or
intersect in a single coordinate. -/
@[expose] def UniqueDisjDomain (U : Type*) [DecidableEq U] : Set (Finset U × Finset U) :=
  {q | Disjoint q.1 q.2 ∨ (q.1 ∩ q.2).card = 1}

/-- **Public-coin lower bound for unique disjointness with small error (`ε ≤ 1 / 64`):** any
public-coin protocol correct with error at most `ε` on `UniqueDisjDomain (Fin k)` has depth at
least `(k - 2 ^ 12) / 2 ^ 9`. -/
theorem le_mul_of_publicCoin_uniqueDisj_small {k c : ℕ} {ε : ℝ} (hε : ε ≤ 1 / 64)
    {μ : PublicCoin (Finset (Fin k)) (Finset (Fin k)) Bool}
    (hsol : ∀ a b, (a, b) ∈ UniqueDisjDomain (Fin k) →
      μ.errorProb (fun x y z => decide (Disjoint x y) = z) a b ≤ ε)
    (hc : μ.depth ≤ c) :
    k ≤ 2 ^ 9 * c + 2 ^ 12 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · omega
  set m := (k - 1) / 2
  have hmk : 2 * m + 1 ≤ k := by omega
  set e : Fin (2 * m + 1) ↪ Fin k := Fin.castLEEmb hmk
  set mapSet : Finset (Fin (2 * m + 1)) → Finset (Fin k) := fun s => s.map e
  set μ' : PublicCoin (Finset (Fin (2 * m + 1))) (Finset (Fin (2 * m + 1))) Bool :=
    μ.map (Protocol.comap mapSet mapSet)
  have hsol' : (Protocol.randomizedCost (Finset (Fin (2 * m + 1)))
      (Finset (Fin (2 * m + 1))) Bool).Solves μ' ε
      (fun q z => decide (Disjoint q.1 q.2) = z) (UniqueDisjDomain (Fin (2 * m + 1))) := by
    intro ⟨a, b⟩ hab
    have hab' : (mapSet a, mapSet b) ∈ UniqueDisjDomain (Fin k) := by
      rcases hab with hdisj | hcard
      · exact Or.inl ((Finset.disjoint_map e).mpr hdisj)
      · right
        rw [← Finset.map_inter, Finset.card_map]
        exact hcard
    have hdisj_eq : decide (Disjoint (mapSet a) (mapSet b)) = decide (Disjoint a b) := by
      simp [mapSet, Finset.disjoint_map]
    have herr_eq :
        (Protocol.randomizedCost (Finset (Fin (2 * m + 1)))
          (Finset (Fin (2 * m + 1))) Bool).errorProb μ'
          (fun q z => decide (Disjoint q.1 q.2) = z) (a, b) =
        μ.errorProb (fun x y z => decide (Disjoint x y) = z) (mapSet a) (mapSet b) := by
      simp only [RandomizedCost.errorProb, PublicCoin.errorProb, PMF.errorProb, μ',
        PMF.toOuterMeasure_map_apply, Protocol.randomizedCost, hdisj_eq]
      congr 2
      ext p
      simp [Protocol.run_comap]
    rw [herr_eq]
    exact hsol (mapSet a) (mapSet b) hab'
  have hdepth' : PMF.maxCost Protocol.depth μ' ≤ c := by
    refine PMF.maxCost_le_iff.mpr fun p hp => ?_
    obtain ⟨p₀, hp₀, rfl⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp hp
    rw [Protocol.depth_comap]
    exact (PMF.le_maxCost hp₀).trans hc
  set ν := uniqueDisjDist m (Fintype.card_fin (2 * m + 1))
  have hdist :
      Protocol.distributionalComplexity ε (fun x y z => decide (Disjoint x y) = z) ν ≤ c := by
    obtain ⟨p, hp, herr⟩ := hsol'.exists_distributionalError_le ν
      (fun q hq => mem_support_uniqueDisjDist (Fintype.card_fin (2 * m + 1)) hq)
    exact (RandomizedCost.distributionalComplexity_le_cost herr).trans
      ((PMF.le_maxCost hp).trans hdepth')
  have hlow := div_le_mul_distributionalComplexity_uniqueDisj_add
    (Fintype.card_fin (2 * m + 1)) hε
  have hstep : (((m + 1) / 48 : ℕ) : ℕ∞) ≤ ((5 * c + 29 : ℕ) : ℕ∞) := by
    refine hlow.trans ?_
    calc 5 * Protocol.distributionalComplexity ε (fun x y z => decide (Disjoint x y) = z) ν + 29
        ≤ 5 * (c : ℕ∞) + 29 := by gcongr
      _ = ((5 * c + 29 : ℕ) : ℕ∞) := by push_cast; ring
  have h3 : (m + 1) / 48 ≤ 5 * c + 29 := Nat.cast_le.mp hstep
  omega

/-- **Public-coin lower bound for unique disjointness with arbitrary error `ε ≤ 1 / 2`:**
majority amplification over `2 r` independent runs with `(4 ε (1 - ε)) ^ r ≤ 1 / 64` gives
`k ≤ 2 ^ 10 · r · c + 2 ^ 12`. -/
theorem le_mul_of_publicCoin_uniqueDisj {k c r : ℕ} {ε : ℝ} (hε : ε ≤ 1 / 2)
    (hr : (4 * ε * (1 - ε)) ^ r ≤ 1 / 64)
    {μ : PublicCoin (Finset (Fin k)) (Finset (Fin k)) Bool}
    (hsol : ∀ a b, (a, b) ∈ UniqueDisjDomain (Fin k) →
      μ.errorProb (fun x y z => decide (Disjoint x y) = z) a b ≤ ε)
    (hc : μ.depth ≤ c) :
    k ≤ 2 ^ 10 * r * c + 2 ^ 12 := by
  let C := Protocol.randomizedCost (Finset (Fin k)) (Finset (Fin k)) Bool
  let μamp : PublicCoin (Finset (Fin k)) (Finset (Fin k)) Bool :=
    C.amplify (@Protocol.runAll _ _ Bool Bool) μ r
  have hsolC : C.Solves μ ε (fun q z => decide (Disjoint q.1 q.2) = z)
      (UniqueDisjDomain (Fin k)) :=
    fun ⟨a, b⟩ hab => hsol a b hab
  have hamp : C.Solves μamp ((4 * ε * (1 - ε)) ^ r)
      (fun q z => decide (Disjoint q.1 q.2) = z) (UniqueDisjDomain (Fin k)) :=
    hsolC.amplify (runAll := @Protocol.runAll _ _ Bool Bool)
      (fun ps g q => Protocol.run_runAll ps g q.1 q.2) hε r
  have hdepth : μamp.depth ≤ (2 * r * c : ℕ) := by
    have h := C.maxCost_amplify_le (runAll := @Protocol.runAll _ _ Bool Bool)
      Protocol.depth_runAll_le hc r
    simpa only [PublicCoin.depth, μamp, C, Protocol.randomizedCost, Nat.cast_mul,
      Nat.cast_ofNat] using h
  have hbound := le_mul_of_publicCoin_uniqueDisj_small (ε := (4 * ε * (1 - ε)) ^ r) hr
    (μ := μamp) (fun a b hab => hamp (a, b) hab) hdepth
  calc k ≤ 2 ^ 9 * (2 * r * c) + 2 ^ 12 := hbound
    _ = 2 ^ 10 * r * c + 2 ^ 12 := by ring

end HardUniqueDisjDist

end UniqueDisjointnessCorruption

/-! ## : Query-to-communication lifting lower bounds -/

section BlockEmbeddings

variable {n k : ℕ} {X Y : Type*}

/-- Locate the unique index `i : Fin k` whose block contains coordinate `j : Fin n`, if any. -/
private def blockOwner (blocks : Fin k → QueryComplexity.Block n) (j : Fin n) : Option (Fin k) :=
  if h : ∃ i, j ∈ blocks i then some (Fin.find (fun i => j ∈ blocks i) h) else none

private theorem blockOwner_eq_some_of_mem {blocks : Fin k → QueryComplexity.Block n}
    (hdisj : Pairwise fun i₁ i₂ => Disjoint (blocks i₁) (blocks i₂))
    {i : Fin k} {j : Fin n} (hj : j ∈ blocks i) :
    blockOwner blocks j = some i := by
  have hex : ∃ idx, j ∈ blocks idx := ⟨i, hj⟩
  unfold blockOwner
  simp only [hex, ↓reduceDIte]
  congr 1
  have hi' : j ∈ blocks (Fin.find (fun idx => j ∈ blocks idx) hex) := Fin.find_spec hex
  by_contra hne
  exact Finset.disjoint_left.mp (hdisj hne) hi' hj

private theorem mem_of_blockOwner_eq_some {blocks : Fin k → QueryComplexity.Block n}
    {j : Fin n} {i : Fin k} (h : blockOwner blocks j = some i) :
    j ∈ blocks i := by
  unfold blockOwner at h
  split_ifs at h with hex
  have heq := Option.some.inj h
  rw [← heq]
  exact Fin.find_spec hex

/-- Target Boolean string obtained by flipping every block `blocks i` where `i ∈ a ∩ b`. -/
private def blockTarget (α : BitString n) (blocks : Fin k → QueryComplexity.Block n)
    (a b : Finset (Fin k)) : BitString n :=
  fun j =>
    match blockOwner blocks j with
    | some i => xor (α j) (decide (i ∈ a) && decide (i ∈ b))
    | none => α j

private theorem blockTarget_of_disjoint (α : BitString n)
    (blocks : Fin k → QueryComplexity.Block n) {a b : Finset (Fin k)} (hab : Disjoint a b) :
    blockTarget α blocks a b = α := by
  funext j
  unfold blockTarget
  cases h : blockOwner blocks j with
  | none => rfl
  | some i =>
    have hnot : ¬ (i ∈ a ∧ i ∈ b) := fun ⟨ha, hb⟩ => Finset.disjoint_left.mp hab ha hb
    by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;> simp_all

private theorem blockTarget_of_inter_singleton (α : BitString n)
    {blocks : Fin k → QueryComplexity.Block n}
    (hdisj : Pairwise fun i₁ i₂ => Disjoint (blocks i₁) (blocks i₂))
    {a b : Finset (Fin k)} {i : Fin k} (hab : a ∩ b = {i}) :
    blockTarget α blocks a b = flipBlock (blocks i) α := by
  funext j
  unfold blockTarget
  by_cases hj : j ∈ blocks i
  · rw [blockOwner_eq_some_of_mem hdisj hj, flipBlock_apply_of_mem hj]
    have hmem : i ∈ a ∩ b := by rw [hab]; exact Finset.mem_singleton_self i
    obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hmem
    simp [ha, hb]
  · rw [flipBlock_apply_of_notMem hj]
    cases h : blockOwner blocks j with
    | none => rfl
    | some i' =>
      have hi' : j ∈ blocks i' := mem_of_blockOwner_eq_some h
      have hne : i' ≠ i := fun heq => hj (heq ▸ hi')
      have hnot : i' ∉ a ∩ b := by rw [hab, Finset.mem_singleton]; exact hne
      rw [Finset.mem_inter] at hnot
      by_cases ha : i' ∈ a <;> by_cases hb : i' ∈ b <;> simp_all

/-- Extract an indexed family of `m` pairwise disjoint sensitive blocks from a finite sensitive
family of cardinality at least `m`. -/
private theorem exists_indexed_sensitiveBlocks {O : Type*} {h : BitString n → O}
    {α : BitString n} {m : ℕ} (hm : m ≤ QueryComplexity.funBlockSensitivityAt h α) :
    ∃ blocks : Fin m → QueryComplexity.Block n,
      (∀ i, QueryComplexity.IsSensitiveBlockFun h α (blocks i)) ∧
      (Pairwise fun i₁ i₂ => Disjoint (blocks i₁) (blocks i₂)) := by
  obtain ⟨F, hF, hFcard⟩ := QueryComplexity.exists_isSensitiveFamilyFun_card_eq h α
  have hle : Fintype.card (Fin m) ≤ Fintype.card F := by
    simp only [Fintype.card_fin, Fintype.card_coe, hFcard]
    exact hm
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  refine ⟨fun i => (e i).val, fun i => hF.1 _ (e i).property, fun i₁ i₂ hne => ?_⟩
  refine hF.2 (e i₁).property (e i₂).property ?_
  intro heq
  exact hne (e.injective (Subtype.ext heq))

/-- Deterministic block embedding for any `AndNandEmbedding g`. -/
private def detBlockEmbedA {g : X → Y → Bool} (E : AndNandEmbedding g) (α : BitString n)
    (blocks : Fin k → QueryComplexity.Block n) (a : Finset (Fin k)) : Fin n → X :=
  fun j =>
    match blockOwner blocks j with
    | some i => E.alice (α j) (decide (i ∈ a))
    | none => E.alice (α j) false

private def detBlockEmbedB {g : X → Y → Bool} (E : AndNandEmbedding g) (α : BitString n)
    (blocks : Fin k → QueryComplexity.Block n) (b : Finset (Fin k)) : Fin n → Y :=
  fun j =>
    match blockOwner blocks j with
    | some i => E.bob (α j) (decide (i ∈ b))
    | none => E.bob (α j) false

private theorem evalGadget_detBlockEmbed {g : X → Y → Bool} (E : AndNandEmbedding g)
    (α : BitString n) (blocks : Fin k → QueryComplexity.Block n) (a b : Finset (Fin k)) :
    evalGadget g (detBlockEmbedA E α blocks a) (detBlockEmbedB E α blocks b) =
      blockTarget α blocks a b := by
  funext j
  simp only [evalGadget_apply, detBlockEmbedA, detBlockEmbedB, blockTarget]
  cases blockOwner blocks j with
  | none =>
    rw [E.eval_eq]
    simp
  | some i =>
    exact E.eval_eq (α j) (decide (i ∈ a)) (decide (i ∈ b))

end BlockEmbeddings

/-! ### Boolean-function rectangle-corruption, deterministic, and randomized lifting -/

section BooleanFunctionLifting

variable {n : ℕ} {X Y : Type*} {g : X → Y → Bool}

private theorem exists_sensitive_witness_of_blockSensitivity (f : BooleanFunction n) :
    ∃ (α : BitString n) (blocks : Fin (QueryComplexity.blockSensitivity f) →
        QueryComplexity.Block n),
      (∀ i, QueryComplexity.IsSensitiveBlock f α (blocks i)) ∧
      (Pairwise fun i₁ i₂ => Disjoint (blocks i₁) (blocks i₂)) := by
  have hne : (Finset.univ : Finset (BitString n)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨α, -, hα⟩ := Finset.exists_mem_eq_sup _ hne (QueryComplexity.blockSensitivityAt f)
  have hle : QueryComplexity.blockSensitivity f ≤ QueryComplexity.funBlockSensitivityAt f α := by
    rw [QueryComplexity.funBlockSensitivityAt_eq_blockSensitivityAt,
      QueryComplexity.blockSensitivity, hα]
  obtain ⟨blocks, hsens, hdisj⟩ := exists_indexed_sensitiveBlocks hle
  exact ⟨α, blocks, hsens, hdisj⟩

/-- **Direct rectangle corruption for gadget-composed Boolean functions `f ∘ g^n`.**
Whenever `2 m + 1 ≤ bs(f)` and `48 r ≤ m + 1`, there exist a distribution `ν` on
`(Fin n → X) × (Fin n → Y)` and a target Boolean value `z` such that `f ∘ g^n = z` has exact
probability `1 / 2` under `ν` and `composeGadget f g` is `(1 / 18, (27 / 32) ^ r / 2)`-corrupted
on `z` under `ν`. -/
theorem corrupted_composeGadget (f : BooleanFunction n) (E : AndNandEmbedding g)
    {m r : ℕ} (hm : 2 * m + 1 ≤ QueryComplexity.blockSensitivity f) (hr : 48 * r ≤ m + 1) :
    ∃ (ν : PMF ((Fin n → X) × (Fin n → Y))) (z : Bool),
      (ν.toOuterMeasure {q | composeGadget f g q.1 q.2 = z}).toReal = 1 / 2 ∧
      Corrupted ν (composeGadget f g) z (1 / 18) ((27 / 32) ^ r / 2) := by
  obtain ⟨α, blocks₀, hsens₀, hdisj₀⟩ := exists_sensitive_witness_of_blockSensitivity f
  let blocks : Fin (2 * m + 1) → QueryComplexity.Block n := fun i => blocks₀ (Fin.castLE hm i)
  have hsens : ∀ i, QueryComplexity.IsSensitiveBlock f α (blocks i) :=
    fun i => hsens₀ (Fin.castLE hm i)
  have hdisj : Pairwise fun i₁ i₂ => Disjoint (blocks i₁) (blocks i₂) :=
    fun i₁ i₂ hne => hdisj₀ fun heq => hne (Fin.castLE_injective hm heq)
  set ν₀ := uniqueDisjDist m (Fintype.card_fin (2 * m + 1))
  set eA := detBlockEmbedA E α blocks
  set eB := detBlockEmbedB E α blocks
  have hiff : ∀ q ∈ ν₀.support,
      composeGadget f g (eA q.1) (eB q.2) = f α ↔ decide (Disjoint q.1 q.2) = true := by
    intro q hq
    simp only [composeGadget, eA, eB, evalGadget_detBlockEmbed, decide_eq_true_eq]
    rcases mem_support_uniqueDisjDist (Fintype.card_fin (2 * m + 1)) hq with hdisj_q | hcard_q
    · rw [blockTarget_of_disjoint α blocks hdisj_q]
      exact ⟨fun _ => hdisj_q, fun _ => rfl⟩
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard_q
      rw [blockTarget_of_inter_singleton α (blocks := blocks) hdisj hi]
      have hnotdisj : ¬ Disjoint q.1 q.2 := by
        intro hd
        rw [Finset.disjoint_iff_inter_eq_empty.mp hd] at hi
        exact Finset.singleton_ne_empty i hi.symm
      exact ⟨fun heq => absurd heq (hsens i), fun hd => absurd hd hnotdisj⟩
  refine ⟨ν₀.map (Prod.map eA eB), f α, ?_, ?_⟩
  · rw [toOuterMeasure_map_prod_eq (f := fun x y => decide (Disjoint x y)) (z := true) eA eB hiff]
    exact uniqueDisjDist_toOuterMeasure_disjoint (Fintype.card_fin (2 * m + 1))
  · exact corrupted_map_prod (corrupted_uniqueDisjDist (Fintype.card_fin (2 * m + 1)) hr)
      eA eB hiff

/-- Arithmetic helper: `3 ^ k ≤ 2 ^ k · 2 ^ d` implies `k ≤ 2 · d`. -/
private theorem le_two_mul_of_three_pow_le {k d : ℕ} (h : 3 ^ k ≤ 2 ^ k * 2 ^ d) :
    k ≤ 2 * d := by
  have hsq : (3 ^ k) ^ 2 ≤ (2 ^ k * 2 ^ d) ^ 2 := Nat.pow_le_pow_left h 2
  have h9 : 9 ^ k ≤ 4 ^ k * 2 ^ (2 * d) := by
    calc 9 ^ k = (3 ^ 2) ^ k := by norm_num
      _ = (3 ^ k) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (2 ^ k * 2 ^ d) ^ 2 := hsq
      _ = (2 ^ 2) ^ k * 2 ^ (2 * d) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2, mul_comm d 2, pow_mul]
      _ = 4 ^ k * 2 ^ (2 * d) := by norm_num
  have h8 : 4 ^ k * 2 ^ k ≤ 9 ^ k := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) k
  have hle : 2 ^ k ≤ 2 ^ (2 * d) :=
    Nat.le_of_mul_le_mul_left (h8.trans h9) (by positivity : 0 < 4 ^ k)
  exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp hle

private theorem detUdisjProtocol_solves (f : BooleanFunction n) (E : AndNandEmbedding g)
    {k : ℕ} {α : BitString n} {blocks : Fin k → QueryComplexity.Block n}
    (hsens : ∀ i, QueryComplexity.IsSensitiveBlock f α (blocks i))
    (hdisj : Pairwise fun i₁ i₂ => Disjoint (blocks i₁) (blocks i₂))
    {p : Protocol (Fin n → X) (Fin n → Y) Bool} (hp : p.run = composeGadget f g) :
    ((p.comap (detBlockEmbedA E α blocks) (detBlockEmbedB E α blocks)).map
        fun b => decide (b = f α)).Solves
      (Nondeterministic.uniqueDisjointnessRel (Fin k)) Set.univ Set.univ := by
  intro a _ b _
  simp only [Protocol.run_map, Protocol.run_comap, hp, composeGadget,
    evalGadget_detBlockEmbed, Nondeterministic.uniqueDisjointnessRel]
  by_cases h1 : (a ∩ b).card = 1
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    rw [blockTarget_of_inter_singleton α (blocks := blocks) hdisj hi]
    have hne : f (flipBlock (blocks i) α) ≠ f α := hsens i
    simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
    intro hd
    rw [Finset.disjoint_iff_inter_eq_empty.mp hd] at hi
    exact Finset.singleton_ne_empty i hi.symm
  · by_cases hd : Disjoint a b
    · rw [blockTarget_of_disjoint α blocks hd]
      simpa using h1
    · cases decide (f (blockTarget α blocks a b) = f α) <;> simp [h1, hd]

/-- **Unique-disjointness rectangle-covering bound for `f ∘ g^n`:** for every Boolean function `f`
and every `AndNandEmbedding g`, any deterministic protocol computing `f ∘ g^n` solves unique
disjointness on `bs(f)` coordinates with the same depth. -/
theorem clog_ceil_div_blockSensitivity_le_ecomplexityFun_composeGadget (f : BooleanFunction n)
    (E : AndNandEmbedding g) :
    (Nat.clog 2 ((3 ^ QueryComplexity.blockSensitivity f +
        2 ^ QueryComplexity.blockSensitivity f - 1) /
      2 ^ QueryComplexity.blockSensitivity f) : ℕ∞) ≤
      Protocol.ecomplexityFun (composeGadget f g) := by
  obtain ⟨α, blocks, hsens, hdisj⟩ := exists_sensitive_witness_of_blockSensitivity f
  have hcl := Nondeterministic.clog_ceil_div_le_ecomplexity_uniqueDisjointnessRel
    (α := Fin (QueryComplexity.blockSensitivity f))
  rw [Fintype.card_fin] at hcl
  refine hcl.trans ((Nondeterministic.ecomplexity_le_protocol true).trans ?_)
  refine Protocol.le_ecomplexityFun_iff.mpr fun p hp => ?_
  exact (Protocol.ecomplexity_le_depth (detUdisjProtocol_solves f E hsens hdisj hp)).trans_eq
    (by simp)

/-- **Sharp deterministic lifting for Boolean functions:** `bs(f) ≤ 2 · D(f ∘ g^n)` for every
Boolean function `f` and every gadget `g` with an `AndNandEmbedding`. -/
theorem blockSensitivity_le_two_mul_ecomplexityFun_composeGadget (f : BooleanFunction n)
    (E : AndNandEmbedding g) :
    (QueryComplexity.blockSensitivity f : ℕ∞) ≤
      2 * Protocol.ecomplexityFun (composeGadget f g) := by
  obtain ⟨α, blocks, hsens, hdisj⟩ := exists_sensitive_witness_of_blockSensitivity f
  cases hc : Protocol.ecomplexityFun (composeGadget f g) using ENat.recTopCoe with
  | top => simp
  | coe d =>
    obtain ⟨p, hp, hd⟩ := Protocol.ecomplexityFun_le_iff.mp hc.le
    have hq := detUdisjProtocol_solves f E hsens hdisj hp
    have hcov : Nondeterministic.HasCover true
        (Nondeterministic.uniqueDisjointnessRel (Fin (QueryComplexity.blockSensitivity f)))
        Set.univ Set.univ d :=
      (hq.hasCover true).mono_bits (by simpa using hd)
    have hbound := Nondeterministic.three_pow_le_two_pow_mul_coverNumber_uniqueDisjointnessRel
      (α := Fin (QueryComplexity.blockSensitivity f))
    rw [Fintype.card_fin] at hbound
    have hcov_le : Nondeterministic.coverNumber true
        (Nondeterministic.uniqueDisjointnessRel (Fin (QueryComplexity.blockSensitivity f)))
        Set.univ Set.univ ≤ 2 ^ d :=
      Nondeterministic.hasCover_iff_coverNumber_le.mp hcov
    have h3 : (3 ^ QueryComplexity.blockSensitivity f : ℕ∞) ≤
        (2 ^ QueryComplexity.blockSensitivity f * 2 ^ d : ℕ∞) := hbound.trans (by gcongr)
    exact_mod_cast le_two_mul_of_three_pow_le (by exact_mod_cast h3)

/-- **Randomized public-coin lifting for Boolean functions with small error (`ε ≤ 1 / 64`):**
`bs(f) ≤ 2 ^ 9 · R_ε(f ∘ g^n) + 2 ^ 12`. -/
theorem blockSensitivity_le_publicCoin_composeGadget_of_le (f : BooleanFunction n)
    (E : AndNandEmbedding g) {ε : ℝ} (hε : ε ≤ 1 / 64) :
    (QueryComplexity.blockSensitivity f : ℕ∞) ≤
      2 ^ 9 * PublicCoin.ecomplexityFun ε (composeGadget f g) + 2 ^ 12 := by
  obtain ⟨α, blocks, hsens, hdisj⟩ := exists_sensitive_witness_of_blockSensitivity f
  cases hc : PublicCoin.ecomplexityFun ε (composeGadget f g) using ENat.recTopCoe with
  | top => simp
  | coe c =>
    obtain ⟨μ, hμ, hdepth⟩ := PublicCoin.ecomplexity_le_iff.mp hc.le
    set eA := detBlockEmbedA E α blocks
    set eB := detBlockEmbedB E α blocks
    let μ' : PublicCoin (Finset (Fin (QueryComplexity.blockSensitivity f)))
        (Finset (Fin (QueryComplexity.blockSensitivity f))) Bool :=
      μ.map fun p => (p.comap eA eB).map fun b => decide (b = f α)
    have hsol' : ∀ a b, (a, b) ∈ UniqueDisjDomain (Fin (QueryComplexity.blockSensitivity f)) →
        μ'.errorProb (fun x y z => decide (Disjoint x y) = z) a b ≤ ε := by
      intro a b hab
      have hpre : (fun p : Protocol (Fin n → X) (Fin n → Y) Bool =>
            (p.comap eA eB).map fun o => decide (o = f α)) ⁻¹'
          {q | ¬ decide (Disjoint a b) = q.run a b} =
          {p | ¬ composeGadget f g (eA a) (eB b) = p.run (eA a) (eB b)} := by
        ext p
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Protocol.run_map, Protocol.run_comap,
          composeGadget, eA, eB, evalGadget_detBlockEmbed]
        rcases hab with hdj | hcard
        · rw [blockTarget_of_disjoint α blocks hdj, decide_eq_true hdj]
          cases p.run (detBlockEmbedA E α blocks a) (detBlockEmbedB E α blocks b) <;>
            cases f α <;> decide
        · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
          rw [blockTarget_of_inter_singleton α (blocks := blocks) hdisj hi]
          have hnotdj : ¬ Disjoint a b := by
            intro hd
            rw [Finset.disjoint_iff_inter_eq_empty.mp hd] at hi
            exact Finset.singleton_ne_empty i hi.symm
          rw [decide_eq_false hnotdj]
          have hne : f (flipBlock (blocks i) α) ≠ f α := hsens i
          cases hf1 : f (flipBlock (blocks i) α) <;> cases hf0 : f α <;>
            cases hpv : p.run (detBlockEmbedA E α blocks a) (detBlockEmbedB E α blocks b) <;>
            simp_all
      have herr : μ'.errorProb (fun x y z => decide (Disjoint x y) = z) a b =
          μ.errorProb (fun x y z => composeGadget f g x y = z) (eA a) (eB b) := by
        simp only [PublicCoin.errorProb, PMF.errorProb, μ', PMF.toOuterMeasure_map_apply, hpre]
      rw [herr]
      exact hμ (eA a) trivial (eB b) trivial
    have hdepth' : μ'.depth ≤ c := by
      refine PublicCoin.depth_le_iff.mpr fun q hq => ?_
      obtain ⟨p, hp, rfl⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp hq
      simp only [Protocol.depth_map, Protocol.depth_comap]
      exact (PublicCoin.depth_le_depth hp).trans hdepth
    exact_mod_cast le_mul_of_publicCoin_uniqueDisj_small hε hsol' hdepth'

/-- **Randomized public-coin lifting for Boolean functions with error `1 / 3`:**
`bs(f) ≤ 2 ^ 16 · R_{1/3}(f ∘ g^n) + 2 ^ 12`. -/
theorem blockSensitivity_le_publicCoin_composeGadget (f : BooleanFunction n)
    (E : AndNandEmbedding g) :
    (QueryComplexity.blockSensitivity f : ℕ∞) ≤
      2 ^ 16 * PublicCoin.ecomplexityFun (1 / 3) (composeGadget f g) + 2 ^ 12 := by
  have hpow : ((8 / 9 : ℝ) ^ 36) ≤ 1 / 64 := by
    have h6 : (8 / 9 : ℝ) ^ 6 ≤ 1 / 2 := by norm_num
    calc (8 / 9 : ℝ) ^ 36 = ((8 / 9 : ℝ) ^ 6) ^ 6 := by rw [← pow_mul]
      _ ≤ (1 / 2 : ℝ) ^ 6 := pow_le_pow_left₀ (by positivity) h6 6
      _ = 1 / 64 := by norm_num
  have h1 := blockSensitivity_le_publicCoin_composeGadget_of_le f E hpow
  have h2 := PublicCoin.ecomplexityFun_le_two_mul_mul_one_third
    (f := composeGadget f g) 36
  refine h1.trans ?_
  calc 2 ^ 9 * PublicCoin.ecomplexityFun ((8 / 9) ^ 36) (composeGadget f g) + 2 ^ 12
      ≤ 2 ^ 9 * (2 * (36 : ℕ) * PublicCoin.ecomplexityFun (1 / 3) (composeGadget f g)) +
          2 ^ 12 := by gcongr
    _ ≤ 2 ^ 16 * PublicCoin.ecomplexityFun (1 / 3) (composeGadget f g) + 2 ^ 12 := by
        rw [← mul_assoc]
        gcongr
        norm_num

/-- **Randomized private-coin lifting for Boolean functions with error `1 / 3`:**
`bs(f) ≤ 2 ^ 16 · R^{priv}_{1/3}(f ∘ g^n) + 2 ^ 12`. -/
theorem blockSensitivity_le_privateCoin_composeGadget (f : BooleanFunction n)
    (E : AndNandEmbedding g) :
    (QueryComplexity.blockSensitivity f : ℕ∞) ≤
      2 ^ 16 * PrivateCoin.ecomplexityFun (1 / 3) (composeGadget f g) + 2 ^ 12 :=
  (blockSensitivity_le_publicCoin_composeGadget f E).trans
    (by gcongr; exact PublicCoin.ecomplexityFun_le_privateCoin)

/-- Sharp deterministic lifting specialized to indexing gadgets `indGadget m` (`2 ≤ m`). -/
theorem blockSensitivity_le_two_mul_ecomplexityFun_ind (f : BooleanFunction n) {m : ℕ}
    (hm : 2 ≤ m) :
    (QueryComplexity.blockSensitivity f : ℕ∞) ≤
      2 * Protocol.ecomplexityFun (composeGadget f (indGadget m)) :=
  blockSensitivity_le_two_mul_ecomplexityFun_composeGadget f (indAndNandEmbedding hm)

/-- Randomized public-coin lifting specialized to indexing gadgets `indGadget m` (`2 ≤ m`). -/
theorem blockSensitivity_le_publicCoin_ind (f : BooleanFunction n) {m : ℕ} (hm : 2 ≤ m) :
    (QueryComplexity.blockSensitivity f : ℕ∞) ≤
      2 ^ 16 * PublicCoin.ecomplexityFun (1 / 3) (composeGadget f (indGadget m)) + 2 ^ 12 :=
  blockSensitivity_le_publicCoin_composeGadget f (indAndNandEmbedding hm)

end BooleanFunctionLifting

/-! ### Full critical-block-sensitivity lifting for general search problems -/

section SearchProblemLifting

open scoped ENNReal unitInterval

variable {n : ℕ} {X Y O : Type*} {g : X → Y → Bool}

/-- Probability that `μ` outputs `o` when fed a random gadget preimage drawn from
`G.productDist z`. -/
private noncomputable def gadgetOutputProb (G : RandomSelfReducibleGadget g)
    (μ : PublicCoin (Fin n → X) (Fin n → Y) O) (z : BitString n) (o : O) : ℝ :=
  (((G.productDist z).bind fun q => μ.map fun p => p.run q.1 q.2) o).toReal

private theorem gadgetOutputProb_add_le_one (G : RandomSelfReducibleGadget g)
    (μ : PublicCoin (Fin n → X) (Fin n → Y) O) (z : BitString n) {o₁ o₂ : O} (hne : o₁ ≠ o₂) :
    gadgetOutputProb G μ z o₁ + gadgetOutputProb G μ z o₂ ≤ 1 := by
  classical
  set ν : PMF O := (G.productDist z).bind fun q => μ.map fun p => p.run q.1 q.2
  have hsum : ν o₁ + ν o₂ ≤ 1 := by
    have hfin : ∑ o ∈ ({o₁, o₂} : Finset O), ν o ≤ ∑' o, ν o :=
      sum_le_tsum ({o₁, o₂} : Finset O)
    rw [Finset.sum_pair hne, ν.tsum_coe] at hfin
    exact hfin
  have hreal := ENNReal.toReal_mono ENNReal.one_ne_top hsum
  rwa [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ENNReal.toReal_one]
    at hreal

private theorem gadgetOutputProb_le_of_not_rel (G : RandomSelfReducibleGadget g)
    {R : BitString n → O → Prop} {μ : PublicCoin (Fin n → X) (Fin n → Y) O} {ε : ℝ}
    (hε : 0 ≤ ε) (hμ : μ.Solves ε (liftGadget R g) Set.univ Set.univ)
    {z : BitString n} {o : O} (hnot : ¬ R z o) :
    gadgetOutputProb G μ z o ≤ ε := by
  unfold gadgetOutputProb
  have hle : ((G.productDist z).bind fun q => μ.map fun p => p.run q.1 q.2) o ≤
      ENNReal.ofReal ε := by
    refine Probability.PMF.bind_apply_le_on_support _ fun q hq => ?_
    have heval : evalGadget g q.1 q.2 = z :=
      G.evalGadget_eq_of_mem_support_productDist z hq
    have hsub : (fun p : Protocol (Fin n → X) (Fin n → Y) O => p.run q.1 q.2) ⁻¹' {o} ⊆
        {p | ¬ liftGadget R g q.1 q.2 (p.run q.1 q.2)} := by
      intro p hp
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hp
      simp only [Set.mem_ofPred_eq, liftGadget, heval, hp]
      exact hnot
    have h1 : (μ.map fun p => p.run q.1 q.2) o =
        μ.toOuterMeasure ((fun p => p.run q.1 q.2) ⁻¹' {o}) := by
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    have h2 : (μ.toOuterMeasure {p | ¬ liftGadget R g q.1 q.2 (p.run q.1 q.2)}).toReal ≤ ε :=
      hμ q.1 trivial q.2 trivial
    have h3 : μ.toOuterMeasure {p | ¬ liftGadget R g q.1 q.2 (p.run q.1 q.2)} ≤
        ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_toReal (Probability.PMF.toOuterMeasure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal h2
    rw [h1]
    exact (μ.toOuterMeasure.mono hsub).trans h3
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hε)

private theorem one_sub_le_gadgetOutputProb_of_critical (G : RandomSelfReducibleGadget g)
    {R : BitString n → O → Prop} {μ : PublicCoin (Fin n → X) (Fin n → Y) O} {ε : ℝ}
    (hε1 : ε ≤ 1) (hμ : μ.Solves ε (liftGadget R g) Set.univ Set.univ)
    {z : BitString n} {o₀ : O} (huniq : ∀ o, R z o → o = o₀) :
    1 - ε ≤ gadgetOutputProb G μ z o₀ := by
  unfold gadgetOutputProb
  have hge : ENNReal.ofReal (1 - ε) ≤
      ((G.productDist z).bind fun q => μ.map fun p => p.run q.1 q.2) o₀ := by
    refine Probability.PMF.le_bind_apply_on_support _ fun q hq => ?_
    have heval : evalGadget g q.1 q.2 = z :=
      G.evalGadget_eq_of_mem_support_productDist z hq
    have h1 : (μ.map fun p => p.run q.1 q.2) o₀ =
        μ.toOuterMeasure {p | p.run q.1 q.2 = o₀} := by
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      rfl
    have hsub : {p : Protocol (Fin n → X) (Fin n → Y) O | p.run q.1 q.2 = o₀}ᶜ ⊆
        {p | ¬ liftGadget R g q.1 q.2 (p.run q.1 q.2)} := by
      intro p hp hrel
      exact hp (huniq _ (by simpa [liftGadget, heval] using hrel))
    have hfail : (μ.toOuterMeasure {p | p.run q.1 q.2 = o₀}ᶜ).toReal ≤ ε :=
      (Probability.PMF.toOuterMeasure_toReal_mono μ hsub).trans (hμ q.1 trivial q.2 trivial)
    have hcompl := Probability.PMF.toOuterMeasure_toReal_add_compl μ {p | p.run q.1 q.2 = o₀}
    have hsucc : 1 - ε ≤ (μ.toOuterMeasure {p | p.run q.1 q.2 = o₀}).toReal := by linarith
    rw [h1, ← ENNReal.ofReal_toReal (Probability.PMF.toOuterMeasure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hsucc
  exact (ENNReal.toReal_ofReal (sub_nonneg.mpr hε1)).symm.trans_le
    (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hge)

/-- Randomized block encoders driven by independent gadget coins `r : Fin n → G.Coin`. -/
private def rBlockEmbedA {k : ℕ} (G : RandomSelfReducibleGadget g) (α : BitString n)
    (blocks : Fin k → QueryComplexity.Block n) (r : Fin n → G.Coin) (a : Finset (Fin k)) :
    Fin n → X :=
  fun j =>
    match blockOwner blocks j with
    | some i => G.alice (α j) (r j) (decide (i ∈ a))
    | none => G.alice (α j) (r j) false

private def rBlockEmbedB {k : ℕ} (G : RandomSelfReducibleGadget g) (α : BitString n)
    (blocks : Fin k → QueryComplexity.Block n) (r : Fin n → G.Coin) (b : Finset (Fin k)) :
    Fin n → Y :=
  fun j =>
    match blockOwner blocks j with
    | some i => G.bob (α j) (r j) (decide (i ∈ b))
    | none => G.bob (α j) (r j) false

/-- **Random-self-reducibility on blocks:** under uniform independent gadget coins
`r : Fin n → G.Coin`, the pair `(rBlockEmbedA r a, rBlockEmbedB r b)` is distributed identically
to `G.productDist (blockTarget α blocks a b)`. -/
private theorem map_uniform_rBlockEmbed {k : ℕ} (G : RandomSelfReducibleGadget g)
    (α : BitString n) (blocks : Fin k → QueryComplexity.Block n) (a b : Finset (Fin k)) :
    (PMF.uniformOfFintype (Fin n → G.Coin)).map
        (fun r => (rBlockEmbedA G α blocks r a, rBlockEmbedB G α blocks r b)) =
      G.productDist (blockTarget α blocks a b) := by
  let encCoord : (j : Fin n) → G.Coin → X × Y := fun j rj =>
    match blockOwner blocks j with
    | some i => (G.alice (α j) rj (decide (i ∈ a)), G.bob (α j) rj (decide (i ∈ b)))
    | none => (G.alice (α j) rj false, G.bob (α j) rj false)
  let unzip : (Fin n → X × Y) → (Fin n → X) × (Fin n → Y) :=
    fun w => (fun j => (w j).1, fun j => (w j).2)
  have hcomp :
      (fun r : Fin n → G.Coin => (rBlockEmbedA G α blocks r a, rBlockEmbedB G α blocks r b)) =
        unzip ∘ (fun r j => encCoord j (r j)) := by
    funext r
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · simp only [Function.comp_apply, unzip, encCoord, rBlockEmbedA]
      cases blockOwner blocks j <;> rfl
    · simp only [Function.comp_apply, unzip, encCoord, rBlockEmbedB]
      cases blockOwner blocks j <;> rfl
  rw [hcomp, ← PMF.map_comp, ← Probability.PMF.iid_uniformOfFintype, ← Probability.PMF.piFin_const,
    ← Probability.PMF.piFin_map]
  unfold RandomSelfReducibleGadget.productDist
  refine congrArg (PMF.map unzip) (congrArg Probability.PMF.piFin ?_)
  funext j
  simp only [encCoord, blockTarget]
  cases blockOwner blocks j with
  | none =>
    simpa using G.map_uniform_eq (α j) false false
  | some i =>
    exact G.map_uniform_eq (α j) (decide (i ∈ a)) (decide (i ∈ b))

/-- Biased-coin symmetrized reduction from unique disjointness on `k` coordinates to a public-coin
protocol `μ` for `liftGadget R g`. -/
private noncomputable def symmUdisjProtocol {k : ℕ} (G : RandomSelfReducibleGadget g)
    (α : BitString n) (blocks : Fin k → QueryComplexity.Block n)
    (μ : PublicCoin (Fin n → X) (Fin n → Y) O) (q₀ : O) (bias : I) :
    PublicCoin (Finset (Fin k)) (Finset (Fin k)) Bool :=
  open Classical in
  (PMF.uniformOfFintype (Fin n → G.Coin)).bind fun r =>
    μ.bind fun p =>
      (Probability.PMF.coin bias).map fun keep =>
        (p.comap (rBlockEmbedA G α blocks r) (rBlockEmbedB G α blocks r)).map fun o =>
          decide (o = q₀) && keep

private theorem depth_symmUdisjProtocol_le {k c : ℕ} (G : RandomSelfReducibleGadget g)
    (α : BitString n) (blocks : Fin k → QueryComplexity.Block n)
    {μ : PublicCoin (Fin n → X) (Fin n → Y) O} (q₀ : O) (bias : I) (hμ : μ.depth ≤ c) :
    (symmUdisjProtocol G α blocks μ q₀ bias).depth ≤ c := by
  classical
  refine PublicCoin.depth_le_iff.mpr fun q hq => ?_
  unfold symmUdisjProtocol at hq
  rw [PMF.mem_support_bind_iff] at hq
  obtain ⟨r, -, hq⟩ := hq
  rw [PMF.mem_support_bind_iff] at hq
  obtain ⟨p, hp, hq⟩ := hq
  rw [_root_.PMF.mem_support_map_iff] at hq
  obtain ⟨keep, -, rfl⟩ := hq
  simp only [Protocol.depth_map, Protocol.depth_comap]
  exact (PublicCoin.depth_le_depth hp).trans hμ

private theorem symmUdisjProtocol_prob_true {k : ℕ} (G : RandomSelfReducibleGadget g)
    (α : BitString n) (blocks : Fin k → QueryComplexity.Block n)
    (μ : PublicCoin (Fin n → X) (Fin n → Y) O) (q₀ : O) (bias : I)
    (a b : Finset (Fin k)) :
    ((symmUdisjProtocol G α blocks μ q₀ bias).toOuterMeasure
        {q | q.run a b = true}).toReal =
      (bias : ℝ) * gadgetOutputProb G μ (blockTarget α blocks a b) q₀ := by
  classical
  have heq :
      (symmUdisjProtocol G α blocks μ q₀ bias).toOuterMeasure {q | q.run a b = true} =
        ENNReal.ofReal (bias : ℝ) *
          ((G.productDist (blockTarget α blocks a b)).bind
            fun xy => μ.map fun p => p.run xy.1 xy.2) q₀ := by
    unfold symmUdisjProtocol
    rw [PMF.toOuterMeasure_bind_apply]
    have hinner (r : Fin n → G.Coin) :
        (μ.bind fun p => (Probability.PMF.coin bias).map fun keep =>
            (p.comap (rBlockEmbedA G α blocks r) (rBlockEmbedB G α blocks r)).map fun o =>
              decide (o = q₀) && keep).toOuterMeasure {q | q.run a b = true} =
          ENNReal.ofReal (bias : ℝ) *
            (μ.map fun p => p.run (rBlockEmbedA G α blocks r a)
              (rBlockEmbedB G α blocks r b)) q₀ := by
      rw [PMF.toOuterMeasure_bind_apply]
      have hcoin (p : Protocol (Fin n → X) (Fin n → Y) O) :
          ((Probability.PMF.coin bias).map fun keep =>
              (p.comap (rBlockEmbedA G α blocks r) (rBlockEmbedB G α blocks r)).map fun o =>
                decide (o = q₀) && keep).toOuterMeasure {q | q.run a b = true} =
            if q₀ = p.run (rBlockEmbedA G α blocks r a) (rBlockEmbedB G α blocks r b) then
              ENNReal.ofReal (bias : ℝ)
            else 0 := by
        rw [PMF.toOuterMeasure_map_apply]
        by_cases hrun : q₀ = p.run (rBlockEmbedA G α blocks r a) (rBlockEmbedB G α blocks r b)
        · have hset : (fun keep : Bool =>
              (p.comap (rBlockEmbedA G α blocks r) (rBlockEmbedB G α blocks r)).map fun o =>
                decide (o = q₀) && keep) ⁻¹' {q | q.run a b = true} = {true} := by
            ext keep
            simp [Protocol.run_map, Protocol.run_comap, ← hrun]
          rw [hset, PMF.toOuterMeasure_apply_singleton, Probability.PMF.coin_apply]
          simp [hrun]
        · have hset : (fun keep : Bool =>
              (p.comap (rBlockEmbedA G α blocks r) (rBlockEmbedB G α blocks r)).map fun o =>
                decide (o = q₀) && keep) ⁻¹' {q | q.run a b = true} = ∅ := by
            ext keep
            simp [Protocol.run_map, Protocol.run_comap, Ne.symm hrun]
          rw [hset, MeasureTheory.measure_empty]
          simp [hrun]
      simp_rw [hcoin]
      rw [PMF.map_apply, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun p => ?_
      split_ifs <;> ring
    simp_rw [hinner]
    simp_rw [mul_left_comm ((PMF.uniformOfFintype (Fin n → G.Coin)) _)]
    rw [ENNReal.tsum_mul_left]
    congr 1
    rw [← map_uniform_rBlockEmbed G α blocks a b, PMF.bind_map, PMF.bind_apply]
    rfl
  rw [heq, ENNReal.toReal_mul, ENNReal.toReal_ofReal bias.2.1]
  rfl

/-- **Critical-block-sensitivity lifting theorem for general search problems (arbitrary error
`0 ≤ ε < 1 / 2`):** for any total search problem `R : BitString n → O → Prop`, any
random-self-reducible gadget `G : RandomSelfReducibleGadget g`, any error `0 ≤ ε < 1 / 2`, and
any repetition count `r` with `(4 * ε' * (1 - ε')) ^ r ≤ 1 / 64` where `ε' = 1 / (3 - 2 * ε)`,
`cbs(R) ≤ 2 ^ 10 · r · R_ε(R ∘ g^n) + 2 ^ 12`. -/
theorem criticalBlockSensitivity_le_publicCoin_liftGadget_of_error
    {R : BitString n → O → Prop} (htot : ∀ z, ∃ o, R z o)
    (G : RandomSelfReducibleGadget g) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) {r : ℕ}
    (hr : (4 * (1 / (3 - 2 * ε)) * (1 - 1 / (3 - 2 * ε))) ^ r ≤ 1 / 64) :
    (QueryComplexity.criticalBlockSensitivity R : ℕ∞) ≤
      (2 ^ 10 * r : ℕ∞) * PublicCoin.ecomplexity ε (liftGadget R g) Set.univ Set.univ + 2 ^ 12 := by
  classical
  cases hc : PublicCoin.ecomplexity ε (liftGadget R g) Set.univ Set.univ using ENat.recTopCoe with
  | top =>
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · exfalso
      rw [pow_zero] at hr
      norm_num at hr
    · rw [ENat.mul_top (by exact_mod_cast (Nat.mul_pos (by positivity) hrpos).ne'), top_add]
      exact le_top
  | coe c =>
    rcases Nat.eq_zero_or_pos (QueryComplexity.criticalBlockSensitivity R) with hk0 | hkpos
    · simp [hk0]
    obtain ⟨μ, hμ, hdepth⟩ := PublicCoin.ecomplexity_le_iff.mp hc.le
    let h : BitString n → O := fun z =>
      if hex : ∃ o, R z o ∧ (1 / 2 : ℝ) < gadgetOutputProb G μ z o then
        hex.choose
      else
        (htot z).choose
    have hh : QueryComplexity.Refines h R := by
      intro z
      dsimp only [h]
      split_ifs with hex
      · exact hex.choose_spec.1
      · exact (htot z).choose_spec
    have hprob_le : ∀ z o, h z ≠ o → gadgetOutputProb G μ z o ≤ 1 / 2 := by
      intro z o hne
      by_cases hR : R z o
      · by_contra hgt
        push Not at hgt
        have hex : ∃ o', R z o' ∧ (1 / 2 : ℝ) < gadgetOutputProb G μ z o' := ⟨o, hR, hgt⟩
        have hhz : h z = hex.choose := by simp only [h, hex, ↓reduceDIte]
        have hgt1 : (1 / 2 : ℝ) < gadgetOutputProb G μ z (h z) := by
          rw [hhz]; exact hex.choose_spec.2
        have hsum := gadgetOutputProb_add_le_one G μ z hne
        linarith
      · exact (gadgetOutputProb_le_of_not_rel G hε0 hμ hR).trans hε.le
    obtain ⟨α, hcrit, hle⟩ := QueryComplexity.exists_critical_le_funBlockSensitivityAt hkpos hh
    obtain ⟨q₀, hRq₀, huniq⟩ := hcrit
    have hhα : h α = q₀ := huniq (h α) (hh α)
    obtain ⟨blocks, hsens, hdisj⟩ := exists_indexed_sensitiveBlocks hle
    have hden_pos : (0 : ℝ) < 3 - 2 * ε := by linarith
    have hbias0 : 0 ≤ 2 / (3 - 2 * ε) := by positivity
    have hbias1 : 2 / (3 - 2 * ε) ≤ 1 := by
      rw [div_le_one hden_pos]; linarith
    let bias : I := ⟨2 / (3 - 2 * ε), hbias0, hbias1⟩
    let μ' := symmUdisjProtocol G α blocks μ q₀ bias
    have hε'_le : 1 / (3 - 2 * ε) ≤ 1 / 2 := by
      rw [one_div_le_one_div hden_pos two_pos]; linarith
    have hsol' :
        ∀ a b, (a, b) ∈ UniqueDisjDomain (Fin (QueryComplexity.criticalBlockSensitivity R)) →
          μ'.errorProb (fun x y z => decide (Disjoint x y) = z) a b ≤ 1 / (3 - 2 * ε) := by
      intro a b hab
      have hptrue := symmUdisjProtocol_prob_true G α blocks μ q₀ bias a b
      rcases hab with hdj | hcard
      · have hfail : μ'.errorProb (fun x y z => decide (Disjoint x y) = z) a b =
            1 - (μ'.toOuterMeasure {q | q.run a b = true}).toReal := by
          have hset : {q : Protocol _ _ Bool | ¬ decide (Disjoint a b) = q.run a b} =
              {q | q.run a b = true}ᶜ := by
            ext q
            simp [hdj]
          have hadd := Probability.PMF.toOuterMeasure_toReal_add_compl μ' {q | q.run a b = true}
          rw [PublicCoin.errorProb, PMF.errorProb, hset]
          linarith
        rw [hfail, hptrue, blockTarget_of_disjoint α blocks hdj]
        have hge := one_sub_le_gadgetOutputProb_of_critical G (by linarith) hμ huniq
        have hprod : (2 / (3 - 2 * ε)) * (1 - ε) ≤
            (bias : ℝ) * gadgetOutputProb G μ α q₀ :=
          mul_le_mul_of_nonneg_left hge hbias0
        have halg : 1 - (2 / (3 - 2 * ε)) * (1 - ε) = 1 / (3 - 2 * ε) := by
          field_simp; ring
        linarith
      · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
        have hnotdj : ¬ Disjoint a b := by
          intro hd
          rw [Finset.disjoint_iff_inter_eq_empty.mp hd] at hi
          exact Finset.singleton_ne_empty i hi.symm
        have hfail : μ'.errorProb (fun x y z => decide (Disjoint x y) = z) a b =
            (μ'.toOuterMeasure {q | q.run a b = true}).toReal := by
          have hset : {q : Protocol _ _ Bool | ¬ decide (Disjoint a b) = q.run a b} =
              {q | q.run a b = true} := by
            ext q
            simp [hnotdj]
          rw [PublicCoin.errorProb, PMF.errorProb, hset]
        rw [hfail, hptrue, blockTarget_of_inter_singleton α (blocks := blocks) hdisj hi]
        have hne : h (flipBlock (blocks i) α) ≠ q₀ := by
          rw [← hhα]; exact hsens i
        have hle_half := hprob_le (flipBlock (blocks i) α) q₀ hne
        have hprod : (bias : ℝ) * gadgetOutputProb G μ (flipBlock (blocks i) α) q₀ ≤
            (2 / (3 - 2 * ε)) * (1 / 2) :=
          mul_le_mul_of_nonneg_left hle_half hbias0
        have halg : (2 / (3 - 2 * ε)) * (1 / 2) = 1 / (3 - 2 * ε) := by field_simp
        linarith
    have hdepth' : μ'.depth ≤ c := depth_symmUdisjProtocol_le G α blocks q₀ bias hdepth
    have hk_le := le_mul_of_publicCoin_uniqueDisj hε'_le hr hsol' hdepth'
    exact_mod_cast hk_le

/-- **Randomized public-coin lifting for total search problems with standard error `1 / 3`:**
`cbs(R) ≤ 2 ^ 18 · R_{1/3}(R ∘ g^n) + 2 ^ 12` for any random-self-reducible gadget `g`. -/
theorem criticalBlockSensitivity_le_publicCoin_liftGadget
    {R : BitString n → O → Prop} (htot : ∀ z, ∃ o, R z o) (G : RandomSelfReducibleGadget g) :
    (QueryComplexity.criticalBlockSensitivity R : ℕ∞) ≤
      2 ^ 18 * PublicCoin.ecomplexity (1 / 3) (liftGadget R g) Set.univ Set.univ + 2 ^ 12 := by
  have hval : (4 * (1 / (3 - 2 * (1 / 3 : ℝ))) * (1 - 1 / (3 - 2 * (1 / 3 : ℝ)))) = 48 / 49 := by
    norm_num
  have hr : (4 * (1 / (3 - 2 * (1 / 3 : ℝ))) *
      (1 - 1 / (3 - 2 * (1 / 3 : ℝ)))) ^ 240 ≤ 1 / 64 := by
    rw [hval]
    have h8 : (48 / 49 : ℝ) ^ 8 ≤ 6 / 7 := by norm_num
    have h40 : (48 / 49 : ℝ) ^ 40 ≤ 1 / 2 :=
      calc (48 / 49 : ℝ) ^ 40 = ((48 / 49 : ℝ) ^ 8) ^ 5 := by rw [← pow_mul]
        _ ≤ (6 / 7 : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) h8 5
        _ ≤ 1 / 2 := by norm_num
    calc (48 / 49 : ℝ) ^ 240 = ((48 / 49 : ℝ) ^ 40) ^ 6 := by rw [← pow_mul]
      _ ≤ (1 / 2 : ℝ) ^ 6 := pow_le_pow_left₀ (by positivity) h40 6
      _ = 1 / 64 := by norm_num
  have hbound := criticalBlockSensitivity_le_publicCoin_liftGadget_of_error htot G
    (ε := 1 / 3) (by norm_num) (by norm_num) hr
  refine hbound.trans ?_
  gcongr
  norm_num

/-- **Randomized private-coin lifting for total search problems with standard error `1 / 3`:**
`cbs(R) ≤ 2 ^ 18 · R^{priv}_{1/3}(R ∘ g^n) + 2 ^ 12`. -/
theorem criticalBlockSensitivity_le_privateCoin_liftGadget
    {R : BitString n → O → Prop} (htot : ∀ z, ∃ o, R z o) (G : RandomSelfReducibleGadget g) :
    (QueryComplexity.criticalBlockSensitivity R : ℕ∞) ≤
      2 ^ 18 * PrivateCoin.ecomplexity (1 / 3) (liftGadget R g) Set.univ Set.univ + 2 ^ 12 :=
  (criticalBlockSensitivity_le_publicCoin_liftGadget htot G).trans
    (by gcongr; exact PublicCoin.ecomplexity_le_privateCoin)

/-- **Deterministic lifting for total search problems:**
`cbs(R) ≤ 2 ^ 16 · D(R ∘ g^n) + 2 ^ 12` for any random-self-reducible gadget `g`. -/
theorem criticalBlockSensitivity_le_protocol_liftGadget
    {R : BitString n → O → Prop} (htot : ∀ z, ∃ o, R z o) (G : RandomSelfReducibleGadget g) :
    (QueryComplexity.criticalBlockSensitivity R : ℕ∞) ≤
      2 ^ 16 * Protocol.ecomplexity (liftGadget R g) Set.univ Set.univ + 2 ^ 12 := by
  have hval : (4 * (1 / (3 - 2 * (0 : ℝ))) * (1 - 1 / (3 - 2 * (0 : ℝ)))) = 8 / 9 := by
    norm_num
  have hr : (4 * (1 / (3 - 2 * (0 : ℝ))) * (1 - 1 / (3 - 2 * (0 : ℝ)))) ^ 36 ≤ 1 / 64 := by
    rw [hval]
    have h6 : (8 / 9 : ℝ) ^ 6 ≤ 1 / 2 := by norm_num
    calc (8 / 9 : ℝ) ^ 36 = ((8 / 9 : ℝ) ^ 6) ^ 6 := by rw [← pow_mul]
      _ ≤ (1 / 2 : ℝ) ^ 6 := pow_le_pow_left₀ (by positivity) h6 6
      _ = 1 / 64 := by norm_num
  have hbound := criticalBlockSensitivity_le_publicCoin_liftGadget_of_error htot G
    (ε := 0) le_rfl (by norm_num) hr
  refine hbound.trans ?_
  calc (2 ^ 10 * 36 : ℕ∞) * PublicCoin.ecomplexity 0 (liftGadget R g) Set.univ Set.univ + 2 ^ 12
      ≤ (2 ^ 16 : ℕ∞) * PublicCoin.ecomplexity 0 (liftGadget R g) Set.univ Set.univ + 2 ^ 12 := by
        gcongr; norm_num
    _ ≤ 2 ^ 16 * Protocol.ecomplexity (liftGadget R g) Set.univ Set.univ + 2 ^ 12 := by
        gcongr; exact PublicCoin.ecomplexity_le_protocol le_rfl

/-- **Constant-size 3-bit inner product lifting for total search problems:**
`cbs(R) ≤ 2 ^ 18 · R_{1/3}(R ∘ IP_3^n) + 2 ^ 12`. -/
theorem criticalBlockSensitivity_le_publicCoin_liftGadget_ip3
    {R : BitString n → O → Prop} (htot : ∀ z, ∃ o, R z o) :
    (QueryComplexity.criticalBlockSensitivity R : ℕ∞) ≤
      2 ^ 18 * PublicCoin.ecomplexity (1 / 3) (liftGadget R ip3) Set.univ Set.univ + 2 ^ 12 :=
  criticalBlockSensitivity_le_publicCoin_liftGadget htot ip3RandomSelfReducible

/-- **Indexing-gadget randomized lifting for `Cslib.Communication.Lifting.lift` (`8 ≤ m`):**
`cbs(R) ≤ 2 ^ 18 · R_{1/3}(lift R) + 2 ^ 12`. -/
theorem criticalBlockSensitivity_le_publicCoin_lift_ind
    {R : BitString n → O → Prop} (htot : ∀ z, ∃ o, R z o) {m : ℕ} (hm : 8 ≤ m) :
    (QueryComplexity.criticalBlockSensitivity R : ℕ∞) ≤
      2 ^ 18 * PublicCoin.ecomplexity (1 / 3) (lift (m := m) R) Set.univ Set.univ + 2 ^ 12 := by
  rw [← liftGadget_indGadget]
  exact criticalBlockSensitivity_le_publicCoin_liftGadget htot (indRandomSelfReducible hm)

/-- **Indexing-gadget deterministic lifting for `Cslib.Communication.Lifting.lift` (`8 ≤ m`):**
`cbs(R) ≤ 2 ^ 16 · D(lift R) + 2 ^ 12`. -/
theorem criticalBlockSensitivity_le_protocol_lift_ind
    {R : BitString n → O → Prop} (htot : ∀ z, ∃ o, R z o) {m : ℕ} (hm : 8 ≤ m) :
    (QueryComplexity.criticalBlockSensitivity R : ℕ∞) ≤
      2 ^ 16 * Protocol.ecomplexity (lift (m := m) R) Set.univ Set.univ + 2 ^ 12 := by
  rw [← liftGadget_indGadget]
  exact criticalBlockSensitivity_le_protocol_liftGadget htot (indRandomSelfReducible hm)

end SearchProblemLifting

/-! ## : Concrete families and non-vacuity theorems -/

section ConcreteFamilies

/-- The `n`-bit disjunction `OR_n`. -/
@[expose] def orFn (n : ℕ) : BooleanFunction n :=
  fun x => decide (∃ i : Fin n, x i = true)

/-- Every coordinate is sensitive for `OR_n` at `0^n`, so `bs(OR_n) = n`. -/
theorem blockSensitivity_orFn (n : ℕ) : QueryComplexity.blockSensitivity (orFn n) = n := by
  refine le_antisymm (QueryComplexity.blockSensitivity_le_card (orFn n)) ?_
  have hsens : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      BitString.IsSensitiveCoord (orFn n) (fun _ => false) i := by
    intro i _
    have h1 : orFn n (Function.update (fun _ => false) i true) = true := by
      simp only [orFn, decide_eq_true_eq]
      exact ⟨i, by simp⟩
    have h0 : orFn n (fun _ => false) = false := by simp [orFn]
    simp [BitString.IsSensitiveCoord, h1, h0]
  have hs := BitString.card_le_sensitivity_of_forall_isSensitiveCoord hsens
  rw [Finset.card_univ, Fintype.card_fin] at hs
  exact hs.trans (QueryComplexity.sensitivity_le_blockSensitivity (orFn n))

/-- `C(OR_n) = n`. -/
theorem certificateComplexity_orFn (n : ℕ) :
    QueryComplexity.certificateComplexity (orFn n) = n :=
  le_antisymm (QueryComplexity.certificateComplexity_le_card (orFn n))
    ((blockSensitivity_orFn n).symm.trans_le
      (QueryComplexity.blockSensitivity_le_certificateComplexity (orFn n)))

/-- `cbs(OR_n) = n`. -/
theorem criticalBlockSensitivity_orFn (n : ℕ) :
    QueryComplexity.criticalBlockSensitivity (QueryComplexity.funSearch (orFn n)) = n := by
  rw [QueryComplexity.criticalBlockSensitivity_booleanFunction, blockSensitivity_orFn]

/-- Deterministic lifting on `OR_n ∘ Ind_m^n` (`2 ≤ m`): `n ≤ 2 · D(OR_n ∘ Ind_m^n)`. -/
theorem le_two_mul_ecomplexityFun_orFn_ind (n : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    (n : ℕ∞) ≤ 2 * Protocol.ecomplexityFun (composeGadget (orFn n) (indGadget m)) := by
  simpa only [blockSensitivity_orFn] using
    blockSensitivity_le_two_mul_ecomplexityFun_ind (orFn n) hm

/-- Randomized lifting on `OR_n ∘ Ind_m^n` (`2 ≤ m`):
`n ≤ 2 ^ 16 · R_{1/3}(OR_n ∘ Ind_m^n) + 2 ^ 12`. -/
theorem le_publicCoin_orFn_ind (n : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    (n : ℕ∞) ≤ 2 ^ 16 * PublicCoin.ecomplexityFun (1 / 3)
      (composeGadget (orFn n) (indGadget m)) + 2 ^ 12 := by
  simpa only [blockSensitivity_orFn] using blockSensitivity_le_publicCoin_ind (orFn n) hm

/-- Every coordinate is sensitive for `parity n`, so `bs(parity n) = n`. -/
theorem blockSensitivity_parity (n : ℕ) : QueryComplexity.blockSensitivity (parity n) = n := by
  refine le_antisymm (QueryComplexity.blockSensitivity_le_card (parity n)) ?_
  have hsens : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      BitString.IsSensitiveCoord (parity n) (fun _ => false) i := by
    intro i _
    simp only [BitString.IsSensitiveCoord, Bool.not_false]
    have h := parity_update_not (fun _ : Fin n => false) i
    simp only [Bool.not_false] at h
    rw [h]
    cases parity n (fun _ => false) <;> decide
  have hs := BitString.card_le_sensitivity_of_forall_isSensitiveCoord hsens
  rw [Finset.card_univ, Fintype.card_fin] at hs
  exact hs.trans (QueryComplexity.sensitivity_le_blockSensitivity (parity n))

/-- `cbs(parity n) = n`. -/
theorem criticalBlockSensitivity_parity (n : ℕ) :
    QueryComplexity.criticalBlockSensitivity (QueryComplexity.funSearch (parity n)) = n := by
  rw [QueryComplexity.criticalBlockSensitivity_booleanFunction, blockSensitivity_parity]

/-- Deterministic lifting on `parity n ∘ Ind_m^n` (`2 ≤ m`). -/
theorem le_two_mul_ecomplexityFun_parity_ind (n : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    (n : ℕ∞) ≤ 2 * Protocol.ecomplexityFun (composeGadget (parity n) (indGadget m)) := by
  simpa only [blockSensitivity_parity] using
    blockSensitivity_le_two_mul_ecomplexityFun_ind (parity n) hm

/-- Randomized lifting on `parity n ∘ Ind_m^n` (`2 ≤ m`). -/
theorem le_publicCoin_parity_ind (n : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    (n : ℕ∞) ≤ 2 ^ 16 * PublicCoin.ecomplexityFun (1 / 3)
      (composeGadget (parity n) (indGadget m)) + 2 ^ 12 := by
  simpa only [blockSensitivity_parity] using blockSensitivity_le_publicCoin_ind (parity n) hm

/-- The unique-one promise version of `OR_n`: inputs of Hamming weight at most `1` form the
promise domain, while inputs of weight at least `2` are non-critical. -/
@[expose] def orPromise (n : ℕ) : BitString n → Bool → Prop :=
  QueryComplexity.partialSearch {x : BitString n | #{i | x i = true} ≤ 1} (orFn n)

/-- `orPromise n` is a total search problem. -/
theorem isTotal_orPromise (n : ℕ) : ∀ x, ∃ b, orPromise n x b :=
  fun x => ⟨orFn n x, fun _ => rfl⟩

/-- Every total refinement of `orPromise n` has `n` sensitive singleton blocks at `0^n`, so
`cbs(orPromise n) = n`. -/
theorem criticalBlockSensitivity_orPromise (n : ℕ) :
    QueryComplexity.criticalBlockSensitivity (orPromise n) = n := by
  classical
  refine le_antisymm (QueryComplexity.criticalBlockSensitivity_le_card (orPromise n)) ?_
  have hne : {k : ℕ | ∃ h : BitString n → Bool, QueryComplexity.Refines h (orPromise n) ∧
      QueryComplexity.maxCriticalBlockSensitivity (orPromise n) h = k}.Nonempty :=
    ⟨QueryComplexity.maxCriticalBlockSensitivity (orPromise n) (orFn n), orFn n,
      fun _ _ => rfl, rfl⟩
  refine le_csInf hne ?_
  rintro k ⟨h, hh, rfl⟩
  have h0dom : (fun _ : Fin n => false) ∈ {x : BitString n | #{i | x i = true} ≤ 1} := by
    simp
  have h0crit : QueryComplexity.IsCritical (orPromise n) (fun _ => false) :=
    (QueryComplexity.isCritical_partialSearch_iff _ _ _).mpr h0dom
  have h0val : h (fun _ => false) = false := by
    have := hh (fun _ => false) h0dom
    simpa [orFn] using this.symm
  let F : Finset (QueryComplexity.Block n) :=
    (Finset.univ : Finset (Fin n)).image fun i => ({i} : QueryComplexity.Block n)
  have hF : QueryComplexity.IsSensitiveFamilyFun h (fun _ => false) F := by
    refine ⟨?_, ?_⟩
    · intro B hB
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hB
      have hidom : flipBlock {i} (fun _ => false) ∈ {x : BitString n | #{j | x j = true} ≤ 1} := by
        have hfilt : (Finset.univ.filter fun j : Fin n => flipBlock {i} (fun _ => false) j = true) =
            {i} := by
          ext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        change #{j | flipBlock {i} (fun _ => false) j = true} ≤ 1
        rw [hfilt]
        simp
      have hival : h (flipBlock {i} (fun _ => false)) = true := by
        have := hh (flipBlock {i} (fun _ => false)) hidom
        have hor : orFn n (flipBlock {i} (fun _ => false)) = true := by
          simp only [orFn, decide_eq_true_eq]
          exact ⟨i, by simp⟩
        exact this.symm.trans hor
      rw [QueryComplexity.IsSensitiveBlockFun, h0val, hival]
      decide
    · intro P hP Q hQ hPQ
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hQ
      exact Finset.disjoint_singleton.mpr fun hij => hPQ (hij ▸ rfl)
  have hcard : F.card = n := by
    rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ,
      Fintype.card_fin]
  calc n = F.card := hcard.symm
    _ ≤ QueryComplexity.funBlockSensitivityAt h (fun _ => false) :=
        QueryComplexity.card_le_funBlockSensitivityAt hF
    _ ≤ QueryComplexity.maxCriticalBlockSensitivity (orPromise n) h :=
        Finset.le_sup (f := QueryComplexity.funBlockSensitivityAt h)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0crit⟩)

/-- Randomized lifting lower bound on the lifted partial promise `lift (orPromise n)` (`8 ≤ m`). -/
theorem le_publicCoin_lift_orPromise_ind (n : ℕ) {m : ℕ} (hm : 8 ≤ m) :
    (n : ℕ∞) ≤ 2 ^ 18 * PublicCoin.ecomplexity (1 / 3) (lift (m := m) (orPromise n))
      Set.univ Set.univ + 2 ^ 12 := by
  simpa only [criticalBlockSensitivity_orPromise] using
    criticalBlockSensitivity_le_publicCoin_lift_ind (isTotal_orPromise n) hm

/-- Non-Boolean relational search problem `findOneOrZero n`: on input `x : BitString n`, return
`none` if `x = 0^n`, or `some i` for any coordinate `i` with `x i = true`. Inputs of Hamming
weight at least `2` have multiple valid solutions and are therefore non-critical. -/
@[expose] def findOneOrZero (n : ℕ) (x : BitString n) : Option (Fin n) → Prop
  | none => ∀ i, x i = false
  | some i => x i = true

/-- `findOneOrZero n` is a total search problem. -/
theorem isTotal_findOneOrZero (n : ℕ) : ∀ x, ∃ o, findOneOrZero n x o := by
  intro x
  by_cases h : ∃ i, x i = true
  · obtain ⟨i, hi⟩ := h
    exact ⟨some i, hi⟩
  · push Not at h
    exact ⟨none, fun i => Bool.eq_false_iff.mpr (h i)⟩

/-- The all-zeros input is critical for `findOneOrZero n` with unique solution `none`. -/
theorem isCritical_findOneOrZero_zero (n : ℕ) :
    QueryComplexity.IsCritical (findOneOrZero n) (fun _ => false) := by
  refine ⟨none, fun _ => rfl, fun o ho => ?_⟩
  cases o with
  | none => rfl
  | some i => exact absurd ho Bool.false_ne_true

/-- For `2 ≤ n`, the all-ones input is non-critical for `findOneOrZero n`. -/
theorem not_isCritical_findOneOrZero_allTrue {n : ℕ} (hn : 2 ≤ n) :
    ¬ QueryComplexity.IsCritical (findOneOrZero n) (fun _ => true) := by
  rintro ⟨o, -, huniq⟩
  have h0 : some (⟨0, by omega⟩ : Fin n) = o := huniq (some ⟨0, by omega⟩) rfl
  have h1 : some (⟨1, by omega⟩ : Fin n) = o := huniq (some ⟨1, by omega⟩) rfl
  have heq : (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ := Option.some.inj (h0.trans h1.symm)
  exact Nat.zero_ne_one (congrArg Fin.val heq)

/-- `cbs(findOneOrZero n) = n`. -/
theorem criticalBlockSensitivity_findOneOrZero (n : ℕ) :
    QueryComplexity.criticalBlockSensitivity (findOneOrZero n) = n := by
  classical
  refine le_antisymm (QueryComplexity.criticalBlockSensitivity_le_card (findOneOrZero n)) ?_
  choose h₀ hh₀ using isTotal_findOneOrZero n
  have hne : {k : ℕ | ∃ h : BitString n → Option (Fin n),
      QueryComplexity.Refines h (findOneOrZero n) ∧
      QueryComplexity.maxCriticalBlockSensitivity (findOneOrZero n) h = k}.Nonempty :=
    ⟨QueryComplexity.maxCriticalBlockSensitivity (findOneOrZero n) h₀, h₀, hh₀, rfl⟩
  refine le_csInf hne ?_
  rintro k ⟨h, hh, rfl⟩
  have h0crit := isCritical_findOneOrZero_zero n
  have h0val : h (fun _ => false) = none := by
    cases ho : h (fun _ => false) with
    | none => rfl
    | some i =>
      have hrel := hh (fun _ => false)
      rw [ho] at hrel
      exact absurd hrel Bool.false_ne_true
  let F : Finset (QueryComplexity.Block n) :=
    (Finset.univ : Finset (Fin n)).image fun i => ({i} : QueryComplexity.Block n)
  have hF : QueryComplexity.IsSensitiveFamilyFun h (fun _ => false) F := by
    refine ⟨?_, ?_⟩
    · intro B hB
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hB
      intro heq
      rw [h0val] at heq
      have hrel := hh (flipBlock {i} (fun _ => false))
      rw [heq] at hrel
      have hi := hrel i
      simp at hi
    · intro P hP Q hQ hPQ
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hQ
      exact Finset.disjoint_singleton.mpr fun hij => hPQ (hij ▸ rfl)
  have hcard : F.card = n := by
    rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ,
      Fintype.card_fin]
  calc n = F.card := hcard.symm
    _ ≤ QueryComplexity.funBlockSensitivityAt h (fun _ => false) :=
        QueryComplexity.card_le_funBlockSensitivityAt hF
    _ ≤ QueryComplexity.maxCriticalBlockSensitivity (findOneOrZero n) h :=
        Finset.le_sup (f := QueryComplexity.funBlockSensitivityAt h)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0crit⟩)

/-- Randomized lifting on `findOneOrZero n ∘ IP_3^n`: constant-size gadget lifting for a
non-Boolean relational search problem with non-critical inputs. -/
theorem le_publicCoin_liftGadget_findOneOrZero_ip3 (n : ℕ) :
    (n : ℕ∞) ≤ 2 ^ 18 * PublicCoin.ecomplexity (1 / 3) (liftGadget (findOneOrZero n) ip3)
      Set.univ Set.univ + 2 ^ 12 := by
  simpa only [criticalBlockSensitivity_findOneOrZero] using
    criticalBlockSensitivity_le_publicCoin_liftGadget_ip3 (isTotal_findOneOrZero n)

/-- Randomized lifting on `lift (findOneOrZero n)` for indexing gadgets (`8 ≤ m`). -/
theorem le_publicCoin_lift_findOneOrZero_ind (n : ℕ) {m : ℕ} (hm : 8 ≤ m) :
    (n : ℕ∞) ≤ 2 ^ 18 * PublicCoin.ecomplexity (1 / 3) (lift (m := m) (findOneOrZero n))
      Set.univ Set.univ + 2 ^ 12 := by
  simpa only [criticalBlockSensitivity_findOneOrZero] using
    criticalBlockSensitivity_le_publicCoin_lift_ind (isTotal_findOneOrZero n) hm

end ConcreteFamilies

end Communication.Lifting

end Cslib
