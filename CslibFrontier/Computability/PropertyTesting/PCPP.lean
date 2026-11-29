module

public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Repeat
public import Mathlib.InformationTheory.Hamming
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistically Checkable Proofs of Proximity and Adaptive Query Indistinguishability

This module defines standard property-testing and probabilistically checkable proof of proximity
(PCPP) interfaces over finite Boolean strings using `ProbOracleComp`, together with two general
query-complexity theorems:

- **Soundness amplification (`FixedPCPP.amplify`)**: Repeating an `(ε, δ)`-PCPP verifier `r ≥ 1`
  times boosts rejection probability on `ε`-far inputs to `1 - (1 - δ) ^ r` while preserving
  completeness and proof length and multiplying query complexity by `r`.
- **PCPP-to-tester reduction and proof-length lower bound (`pcpp_to_tester`,
  `pcpp_proofLen_lower_bound`)**: Simulating any (possibly adaptive) `q`-query, length-`t`
  `(ε, δ)`-PCPP verifier across all `2 ^ t` candidate proofs via `⌈(t + 2) / δ⌉₊` independent
  input-query bundles yields a standard `ε`-tester making at most `⌈(t + 2) / δ⌉₊ * 2 ^ q`
  queries. Consequently, any standard `ε`-testing lower bound `L` implies
  `L < ⌈(t + 2) / δ⌉₊ * 2 ^ q`.
- **Adaptive `q`-query indistinguishability (`adaptive_query_indistinguishable`,
  `adaptive_acceptProb_eq`)**: If two probability distributions `μ₁, μ₂ : PMF (D → α)` agree on
  every restriction to subsets of size at most `q`, then every (possibly adaptive) `q`-query
  probabilistic oracle algorithm produces the exact same output distribution under `μ₁` and `μ₂`.
-/

public section

namespace CslibFrontier.PropertyTesting

open Finset Cslib
open scoped BigOperators ENNReal

/-! ### Relative Hamming Distance and Oracle Acceptance Probabilities -/

/-- Relative Hamming distance `hammingDist x y / |ι|` between two functions on a finite domain. -/
noncomputable def relHammingDist {ι α : Type*} [Fintype ι] [DecidableEq α]
    (x y : ι → α) : ℝ :=
  (hammingDist x y : ℝ) / (Fintype.card ι : ℝ)

theorem relHammingDist_eq {ι α : Type*} [Fintype ι] [DecidableEq α] (x y : ι → α) :
    relHammingDist x y = (hammingDist x y : ℝ) / (Fintype.card ι : ℝ) := by rfl

theorem relHammingDist_nonneg {ι α : Type*} [Fintype ι] [DecidableEq α] (x y : ι → α) :
    0 ≤ relHammingDist x y := by
  rw [relHammingDist_eq]; positivity

theorem relHammingDist_self {ι α : Type*} [Fintype ι] [DecidableEq α] (x : ι → α) :
    relHammingDist x x = 0 := by
  rw [relHammingDist_eq, hammingDist_self, Nat.cast_zero, zero_div]

/-- Relative Hamming distance from `x` to a set `P : Set (ι → α)`. -/
noncomputable def relDistToSet {ι α : Type*} [Fintype ι] [DecidableEq α]
    (x : ι → α) (P : Set (ι → α)) : ℝ :=
  sInf ((fun y => relHammingDist x y) '' P)

theorem relDistToSet_nonneg {ι α : Type*} [Fintype ι] [DecidableEq α]
    (x : ι → α) (P : Set (ι → α)) : 0 ≤ relDistToSet x P := by
  apply Real.sInf_nonneg
  rintro _ ⟨y, _, rfl⟩
  exact relHammingDist_nonneg x y

theorem relDistToSet_eq_zero_iff {ι α : Type*} [Fintype ι] [Nonempty ι] [DecidableEq α]
    {x : ι → α} {P : Set (ι → α)} (hP : P.Nonempty) :
    relDistToSet x P = 0 ↔ x ∈ P := by
  classical
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := by positivity
  constructor
  · intro h0
    by_contra hx
    have hge : (1 : ℝ) / (Fintype.card ι : ℝ) ≤ relDistToSet x P := by
      apply le_csInf
      · obtain ⟨y, hy⟩ := hP
        exact ⟨relHammingDist x y, y, hy, rfl⟩
      · rintro _ ⟨y, hy, rfl⟩
        dsimp only
        rw [relHammingDist_eq]
        have hne : x ≠ y := fun h => hx (h ▸ hy)
        have h1 : (1 : ℝ) ≤ (hammingDist x y : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (hammingDist_pos.2 hne)
        exact div_le_div_of_nonneg_right h1 hpos.le
    rw [h0] at hge
    linarith [div_pos one_pos hpos]
  · intro hx
    refine le_antisymm ?_ (relDistToSet_nonneg x P)
    have hbdd : BddBelow ((fun y => relHammingDist x y) '' P) :=
      ⟨0, by rintro _ ⟨y, _, rfl⟩; exact relHammingDist_nonneg x y⟩
    exact (csInf_le hbdd ⟨x, hx, rfl⟩).trans_eq (relHammingDist_self x)

/-- Oracle specification for querying bits of an `n`-bit Boolean string. -/
abbrev bitOracleSpec (n : ℕ) : Fin n → Type := fun _ => Bool

/-- Oracle specification for querying an `n`-bit input string and a `t`-bit proof string. -/
abbrev pcppOracleSpec (n t : ℕ) : Fin n ⊕ Fin t → Type := fun _ => Bool

/-- A probabilistic oracle tester querying an `n`-bit string. -/
abbrev StringTester (n : ℕ) : Type := ProbOracleComp (bitOracleSpec n) Bool

/-- A probabilistic oracle verifier for an `n`-bit input and `t`-bit proof. -/
abbrev PCPPVerifier (n t : ℕ) : Type := ProbOracleComp (pcppOracleSpec n t) Bool

/-- Deterministic oracle answering each query `q` with `f q`. -/
noncomputable def detOracle {Q : Type} {spec : Q → Type} (f : ∀ q, spec q) :
    (q : Q) → PMF (spec q) :=
  fun q => PMF.pure (f q)

@[simp]
theorem detOracle_apply {Q : Type} {spec : Q → Type} (f : ∀ q, spec q) (q : Q) :
    detOracle f q = PMF.pure (f q) := by rfl

/-- Acceptance probability of a Boolean `ProbOracleComp` against deterministic oracle `f`. -/
noncomputable def oracleAcceptProb {Q : Type} {spec : Q → Type}
    (prog : ProbOracleComp spec Bool) (f : ∀ q, spec q) : ℝ :=
  (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (detOracle f)) prog true).toReal

theorem oracleAcceptProb_eq {Q : Type} {spec : Q → Type}
    (prog : ProbOracleComp spec Bool) (f : ∀ q, spec q) :
    oracleAcceptProb prog f =
      (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (detOracle f))
        prog true).toReal := by rfl

/-- Rejection probability of a Boolean `ProbOracleComp` against deterministic oracle `f`. -/
noncomputable def oracleRejectProb {Q : Type} {spec : Q → Type}
    (prog : ProbOracleComp spec Bool) (f : ∀ q, spec q) : ℝ :=
  (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (detOracle f)) prog false).toReal

theorem oracleRejectProb_eq {Q : Type} {spec : Q → Type}
    (prog : ProbOracleComp spec Bool) (f : ∀ q, spec q) :
    oracleRejectProb prog f =
      (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (detOracle f))
        prog false).toReal := by rfl

theorem oracleAcceptProb_nonneg {Q : Type} {spec : Q → Type}
    (prog : ProbOracleComp spec Bool) (f : ∀ q, spec q) :
    0 ≤ oracleAcceptProb prog f :=
  ENNReal.toReal_nonneg

theorem oracleAcceptProb_add_rejectProb {Q : Type} {spec : Q → Type}
    (prog : ProbOracleComp spec Bool) (f : ∀ q, spec q) :
    oracleAcceptProb prog f + oracleRejectProb prog f = 1 := by
  let p := OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (detOracle f)) prog
  have hsum : p true + p false = 1 := by
    have h := p.tsum_coe
    rw [tsum_fintype, Fintype.sum_bool] at h
    exact h
  unfold oracleAcceptProb oracleRejectProb
  change (p true).toReal + (p false).toReal = 1
  rw [← ENNReal.toReal_add (PMF.apply_ne_top p true) (PMF.apply_ne_top p false), hsum,
    ENNReal.toReal_one]

theorem oracleRejectProb_eq_one_sub {Q : Type} {spec : Q → Type}
    (prog : ProbOracleComp spec Bool) (f : ∀ q, spec q) :
    oracleRejectProb prog f = 1 - oracleAcceptProb prog f := by
  linarith [oracleAcceptProb_add_rejectProb prog f]

theorem oracleAcceptProb_repeatAll {Q : Type} {spec : Q → Type}
    (prog : ProbOracleComp spec Bool) (f : ∀ q, spec q) (r : ℕ) :
    oracleAcceptProb (OracleComp.repeatAll prog r) f = (oracleAcceptProb prog f) ^ r := by
  unfold oracleAcceptProb
  rw [OracleComp.evalWith_repeatAll_true, ENNReal.toReal_pow]

/-- Acceptance probability of a PCPP verifier on input `w` and proof `π`. -/
noncomputable def pcppAcceptProb {n t : ℕ} (V : PCPPVerifier n t)
    (w : Fin n → Bool) (π : Fin t → Bool) : ℝ :=
  oracleAcceptProb V (Sum.elim w π)

theorem pcppAcceptProb_eq {n t : ℕ} (V : PCPPVerifier n t)
    (w : Fin n → Bool) (π : Fin t → Bool) :
    pcppAcceptProb V w π = oracleAcceptProb V (Sum.elim w π) := by rfl

/-- Rejection probability of a PCPP verifier on input `w` and proof `π`. -/
noncomputable def pcppRejectProb {n t : ℕ} (V : PCPPVerifier n t)
    (w : Fin n → Bool) (π : Fin t → Bool) : ℝ :=
  oracleRejectProb V (Sum.elim w π)

theorem pcppRejectProb_eq {n t : ℕ} (V : PCPPVerifier n t)
    (w : Fin n → Bool) (π : Fin t → Bool) :
    pcppRejectProb V w π = oracleRejectProb V (Sum.elim w π) := by rfl

/-! ### PCPP Verifiers, Tolerant/Standard Testers, and Distribution Restriction -/

/-- A single-parameter `(ε, δ)`-PCPP verifier for a property `P ⊆ {0,1}^n` with worst-case query
bound `q` and proof length `t`. -/
structure FixedPCPP {n : ℕ} (P : Set (Fin n → Bool)) (ε δ : ℝ) (q t : ℕ) where
  /-- The probabilistic oracle verification algorithm. -/
  verifier : PCPPVerifier n t
  /-- Worst-case query bound on every execution path. -/
  queryBounded : ProbOracleComp.IsQueryBounded verifier q
  /-- Completeness: every `w ∈ P` has a proof `π` accepted with probability `1`. -/
  complete : ∀ w ∈ P, ∃ π : Fin t → Bool, pcppAcceptProb verifier w π = 1
  /-- Soundness: every `w` with `relDistToSet w P > ε` is rejected with probability `> δ`. -/
  sound : ∀ w : Fin n → Bool, ε < relDistToSet w P → ∀ π : Fin t → Bool,
    δ < pcppRejectProb verifier w π

/-- A `q`-query `(ε₀, ε₁)`-tolerant property tester for `P ⊆ {0,1}^n`. -/
structure IsTolerantTester {n : ℕ} (T : StringTester n) (P : Set (Fin n → Bool))
    (ε₀ ε₁ : ℝ) (q : ℕ) : Prop where
  /-- Worst-case query bound `q`. -/
  queryBounded : ProbOracleComp.IsQueryBounded T q
  /-- Accepts inputs `ε₀`-close to `P` with probability at least `2 / 3`. -/
  accept : ∀ x : Fin n → Bool, relDistToSet x P ≤ ε₀ → (2 : ℝ) / 3 ≤ oracleAcceptProb T x
  /-- Rejects inputs `ε₁`-far from `P` with probability at least `2 / 3`. -/
  reject : ∀ x : Fin n → Bool, ε₁ < relDistToSet x P → (2 : ℝ) / 3 ≤ oracleRejectProb T x

/-- A `q`-query standard `ε`-tester for `P ⊆ {0,1}^n` (`ε₀ = 0`). -/
abbrev IsTester {n : ℕ} (T : StringTester n) (P : Set (Fin n → Bool)) (ε : ℝ) (q : ℕ) : Prop :=
  IsTolerantTester T P 0 ε q

/-- The restriction `μ|_Q` of a distribution `μ : PMF (D → α)` to a finite coordinate subset
`Q : Finset D`. -/
noncomputable def restrictPMF {D α : Type*} (μ : PMF (D → α)) (Q : Finset D) : PMF (Q → α) :=
  μ.map fun f (q : Q) => f q.1

theorem restrictPMF_eq {D α : Type*} (μ : PMF (D → α)) (Q : Finset D) :
    restrictPMF μ Q = μ.map fun f (q : Q) => f q.1 := by rfl

/-! ### Soundness Amplification by Independent Repetition -/

theorem isQueryBounded_repeatAll {Q : Type} {spec : Q → Type}
    {prog : ProbOracleComp spec Bool} {q : ℕ}
    (h : ProbOracleComp.IsQueryBounded prog q) (r : ℕ) :
    ProbOracleComp.IsQueryBounded (OracleComp.repeatAll prog r) (r * q) := by
  induction r with
  | zero =>
    simpa [OracleComp.repeatAll] using
      (OracleComp.IsCostBounded.pure (cost := Sum.elim (fun _ => 0) (fun _ => 1)) true 0)
  | succ r ih =>
    rw [OracleComp.repeatAll_succ, Nat.succ_mul, add_comm]
    refine h.bind fun b => ?_
    cases b
    · simpa using (OracleComp.IsCostBounded.pure
        (cost := Sum.elim (fun _ => 0) (fun _ => 1)) false (r * q))
    · exact ih

/-- Repeating a `q`-query `(ε, δ)`-PCPP verifier `r ≥ 1` times yields an `(r * q)`-query
`(ε, 1 - (1 - δ) ^ r)`-PCPP verifier with the same proof length. -/
def FixedPCPP.amplify {n q t : ℕ} {P : Set (Fin n → Bool)} {ε δ : ℝ}
    (F : FixedPCPP P ε δ q t) {r : ℕ} (hr : 1 ≤ r) :
    FixedPCPP P ε (1 - (1 - δ) ^ r) (r * q) t where
  verifier := OracleComp.repeatAll F.verifier r
  queryBounded := isQueryBounded_repeatAll F.queryBounded r
  complete w hw := by
    obtain ⟨π, hπ⟩ := F.complete w hw
    refine ⟨π, ?_⟩
    rw [pcppAcceptProb_eq, oracleAcceptProb_repeatAll, ← pcppAcceptProb_eq, hπ, one_pow]
  sound w hw π := by
    rw [pcppRejectProb_eq, oracleRejectProb_eq_one_sub, oracleAcceptProb_repeatAll]
    have hrej := F.sound w hw π
    rw [pcppRejectProb_eq, oracleRejectProb_eq_one_sub] at hrej
    have hacc_lt : oracleAcceptProb F.verifier (Sum.elim w π) < 1 - δ := by linarith
    have hacc_nn : 0 ≤ oracleAcceptProb F.verifier (Sum.elim w π) := oracleAcceptProb_nonneg _ _
    have hpow : (oracleAcceptProb F.verifier (Sum.elim w π)) ^ r < (1 - δ) ^ r :=
      pow_lt_pow_left₀ hacc_lt hacc_nn (by omega)
    linarith

/-! ### PCPP-to-Tester Simulation and Proof-Length Lower Bound -/

private theorem one_sub_pow_lt_inv_three_mul_half_pow {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    {t r : ℕ} (hr : ((t : ℝ) + 2) / δ ≤ (r : ℝ)) :
    (1 - δ) ^ r < (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ t := by
  have h1 : 1 - δ ≤ Real.exp (-δ) := by
    have := Real.add_one_le_exp (-δ)
    linarith
  have h2 : (1 - δ) ^ r ≤ Real.exp (-(r * δ)) := by
    calc (1 - δ) ^ r ≤ (Real.exp (-δ)) ^ r := pow_le_pow_left₀ (by linarith) h1 r
      _ = Real.exp ((r : ℝ) * (-δ)) := (Real.exp_nat_mul (-δ) r).symm
      _ = Real.exp (-(r * δ)) := by ring_nf
  have hrδ : (t : ℝ) + 2 ≤ (r : ℝ) * δ := (div_le_iff₀ hδ).1 hr
  have h3 : Real.exp (-(r * δ)) ≤ Real.exp (-((t : ℝ) + 2)) :=
    Real.exp_le_exp.2 (by linarith)
  have he : (2 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have he2 : (3 : ℝ) < Real.exp 2 := by
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have := Real.exp_one_gt_d9
    nlinarith
  have hinv1 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) he
  have hinv2 : Real.exp (-2) < 1 / 3 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) he2
  have h4 : Real.exp (-((t : ℝ) + 2)) < (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ t := by
    have hsplit : Real.exp (-((t : ℝ) + 2)) = Real.exp (-2) * (Real.exp (-1)) ^ t := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; ring
    rw [hsplit]
    have hpow_le : (Real.exp (-1)) ^ t ≤ (1 / 2 : ℝ) ^ t :=
      pow_le_pow_left₀ (Real.exp_pos _).le hinv1.le t
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ t := by positivity
    calc Real.exp (-2) * (Real.exp (-1)) ^ t
        ≤ Real.exp (-2) * (1 / 2 : ℝ) ^ t :=
          mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le
      _ < (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ t := mul_lt_mul_of_pos_right hinv2 hpow_pos
  exact (h2.trans h3).trans_lt h4

private theorem isQueryBounded_map {Q : Type} {spec : Q → Type} {α β : Type}
    {prog : ProbOracleComp spec α} {q : ℕ}
    (h : ProbOracleComp.IsQueryBounded prog q) (f : α → β) :
    ProbOracleComp.IsQueryBounded (f <$> prog) q := by
  have hmap : (f <$> prog) = prog >>= fun a => pure (f a) := by
    rw [map_eq_bind_pure_comp]; rfl
  rw [hmap]
  simpa using h.bind fun a =>
    OracleComp.IsCostBounded.pure (cost := Sum.elim (fun _ => 0) (fun _ => 1)) (f a) 0

/-- Convert any (possibly adaptive) PCPP verifier `V : PCPPVerifier n t` into a program querying
only the input `w : Fin n → Bool` and returning the verdict truth table `(Fin t → Bool) → Bool`
as a function of the proof `π`. -/
def collectInputQueries {n t : ℕ} :
    PCPPVerifier n t → ProbOracleComp (bitOracleSpec n) ((Fin t → Bool) → Bool)
  | .pure b => pure (fun _ => b)
  | .liftBind (.inl m) cont =>
      ProbOracleComp.sample (ProbComp.unifFin m) >>= fun x => collectInputQueries (cont x)
  | .liftBind (.inr (.inl i)) cont =>
      ProbOracleComp.query i >>= fun b => collectInputQueries (cont b)
  | .liftBind (.inr (.inr j)) cont =>
      collectInputQueries (cont false) >>= fun f0 =>
      collectInputQueries (cont true) >>= fun f1 =>
      pure (fun π => if π j then f1 π else f0 π)

private theorem isQueryBounded_collectInputQueries {n t q : ℕ}
    {V : PCPPVerifier n t} (hV : ProbOracleComp.IsQueryBounded V q) :
    ProbOracleComp.IsQueryBounded (collectInputQueries V) (2 ^ q) := by
  induction hV with
  | pure b k => exact OracleComp.IsCostBounded.pure _ (2 ^ k)
  | liftBind qry cont k _ ih =>
    rcases qry with m | (i | j)
    · change ProbOracleComp.IsQueryBounded
        (ProbOracleComp.sample (ProbComp.unifFin m) >>= fun x => collectInputQueries (cont x))
        (2 ^ (k + 0))
      simpa only [add_zero, zero_add] using
        (ProbOracleComp.IsQueryBounded.sample (ProbComp.unifFin m)).bind fun x => ih x
    · change ProbOracleComp.IsQueryBounded
        (ProbOracleComp.query i >>= fun b => collectInputQueries (cont b)) (2 ^ (k + 1))
      have hpow : 1 + 2 ^ k ≤ 2 ^ (k + 1) := by
        rw [pow_succ]; have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
      exact ((ProbOracleComp.IsQueryBounded.query i).bind fun b => ih b).mono hpow
    · change ProbOracleComp.IsQueryBounded
        (collectInputQueries (cont false) >>= fun f0 =>
          collectInputQueries (cont true) >>= fun f1 =>
          pure (fun π => if π j then f1 π else f0 π)) (2 ^ (k + 1))
      have hpow : 2 ^ k + (2 ^ k + 0) ≤ 2 ^ (k + 1) := by rw [pow_succ]; omega
      refine ((ih false).bind fun f0 => (ih true).bind fun f1 =>
        OracleComp.IsCostBounded.pure _ 0).mono hpow

private theorem evalWith_collectInputQueries_map {n t : ℕ}
    (V : PCPPVerifier n t) (w : Fin n → Bool) (π : Fin t → Bool) :
    (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (detOracle w))
      (collectInputQueries V)).map (fun f => f π) =
    OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (detOracle (Sum.elim w π)))
      V := by
  induction V with
  | pure b =>
    change (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (detOracle w))
        (pure (fun _ => b))).map (fun f => f π) =
      OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (detOracle (Sum.elim w π)))
        (pure b)
    rw [OracleComp.evalWith_pure, OracleComp.evalWith_pure]
    simp [PMF.map]
  | liftBind qry cont ih =>
    have hrhs : OracleComp.evalWith
        (OracleComp.sumHandler ProbComp.unifOracle (detOracle (Sum.elim w π)))
        (.liftBind qry cont) =
      (OracleComp.sumHandler ProbComp.unifOracle (detOracle (Sum.elim w π)) qry).bind
        fun x => OracleComp.evalWith
          (OracleComp.sumHandler ProbComp.unifOracle (detOracle (Sum.elim w π))) (cont x) := by
      have hlb : (PFunctor.FreeM.liftBind qry cont : PCPPVerifier n t) =
          OracleComp.query qry >>= cont := rfl
      rw [hlb, OracleComp.evalWith_bind, OracleComp.evalWith_query]
    rw [hrhs]
    rcases qry with m | (i | j)
    · change ((OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (detOracle w))
          (ProbOracleComp.sample (ProbComp.unifFin m) >>= fun x =>
            collectInputQueries (cont x))).map (fun f => f π)) = _
      rw [OracleComp.evalWith_bind, PMF.map_bind]
      have hsample : OracleComp.evalWith
          (OracleComp.sumHandler ProbComp.unifOracle (detOracle w))
          (ProbOracleComp.sample (ProbComp.unifFin m)) = ProbComp.unifOracle m := by
        simp [ProbOracleComp.sample, ProbComp.unifFin, OracleComp.evalWith_eq_interpret,
          OracleComp.sumHandler]
      rw [hsample]
      simp only [OracleComp.sumHandler]
      congr 1; funext x; exact ih x
    · change ((OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (detOracle w))
          (ProbOracleComp.query i >>= fun b => collectInputQueries (cont b))).map
          (fun f => f π)) = _
      rw [OracleComp.evalWith_bind]
      have hq : OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (detOracle w))
          (ProbOracleComp.query i) = PMF.pure (w i) := by
        simp [ProbOracleComp.query, OracleComp.evalWith_query, OracleComp.sumHandler,
          detOracle_apply]
      rw [hq, PMF.pure_bind]
      simp only [OracleComp.sumHandler, detOracle_apply, Sum.elim_inl, PMF.pure_bind]
      exact ih (w i)
    · change ((OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (detOracle w))
          (collectInputQueries (cont false) >>= fun f0 =>
            collectInputQueries (cont true) >>= fun f1 =>
            pure (fun π' => if π' j then f1 π' else f0 π'))).map (fun f => f π)) = _
      simp only [OracleComp.sumHandler, detOracle_apply, Sum.elim_inr, PMF.pure_bind,
        OracleComp.evalWith_bind, OracleComp.evalWith_pure, PMF.map_bind]
      cases hπ : π j
      · have hconst : ∀ f0 : (Fin t → Bool) → Bool,
            ((OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (detOracle w))
              (collectInputQueries (cont true))).bind fun f1 =>
                (PMF.pure (fun π' => if π' j then f1 π' else f0 π')).map (fun f => f π)) =
            PMF.pure (f0 π) := fun f0 => by simp [PMF.map, hπ]
        simp_rw [hconst]; exact ih false
      · have hconst : ∀ f0 : (Fin t → Bool) → Bool,
            ((OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (detOracle w))
              (collectInputQueries (cont true))).bind fun f1 =>
                (PMF.pure (fun π' => if π' j then f1 π' else f0 π')).map (fun f => f π)) =
            (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (detOracle w))
              (collectInputQueries (cont true))).map (fun f => f π) := fun f0 => by
          simp [PMF.map, hπ]; rfl
        simp_rw [hconst, PMF.bind_const]; exact ih true

/-- Standard property tester obtained from a PCPP verifier `V` by repeating `collectInputQueries V`
`r` times and accepting iff some proof `π : Fin t → Bool` passes all `r` runs. -/
noncomputable def pcppToTester {n t : ℕ} (V : PCPPVerifier n t) (r : ℕ) : StringTester n := by
  classical
  exact (fun fs => decide (∃ π : Fin t → Bool, ∀ f ∈ fs, f π = true)) <$>
    OracleComp.replicate r (collectInputQueries V)

private theorem isQueryBounded_replicate {Q : Type} {spec : Q → Type} {α : Type}
    {prog : ProbOracleComp spec α} {q : ℕ}
    (h : ProbOracleComp.IsQueryBounded prog q) (r : ℕ) :
    ProbOracleComp.IsQueryBounded (OracleComp.replicate r prog) (r * q) := by
  induction r with
  | zero =>
    simpa [OracleComp.replicate_zero] using
      (OracleComp.IsCostBounded.pure (cost := Sum.elim (fun _ => 0) (fun _ => 1)) [] 0)
  | succ r ih =>
    rw [OracleComp.replicate_succ, Nat.succ_mul, add_comm]
    refine h.bind fun a => isQueryBounded_map ih (List.cons a)

private theorem evalWith_replicate_all_eq {Q : Type} {spec : Q → Type} {α : Type}
    (h : (q : Q) → PMF (spec q)) (prog : OracleComp spec α) (p : α → Bool) (r : ℕ) :
    (OracleComp.evalWith h (OracleComp.replicate r prog)).toOuterMeasure
      { fs | ∀ f ∈ fs, p f = true } =
    ((OracleComp.evalWith h prog).toOuterMeasure { f | p f = true }) ^ r := by
  induction r with
  | zero => simp [OracleComp.replicate_zero]
  | succ r ih =>
    rw [OracleComp.replicate_succ, OracleComp.evalWith_bind, pow_succ',
      PMF.toOuterMeasure_bind_apply]
    simp only [OracleComp.evalWith_map, PMF.toOuterMeasure_map_apply]
    have hsplit : ∀ a : α,
        (OracleComp.evalWith h (OracleComp.replicate r prog)).toOuterMeasure
          ((List.cons a) ⁻¹' { fs | ∀ f ∈ fs, p f = true }) =
        if p a = true then
          (OracleComp.evalWith h (OracleComp.replicate r prog)).toOuterMeasure
            { fs | ∀ f ∈ fs, p f = true }
        else 0 := by
      intro a
      split_ifs with ha
      · congr 1; ext fs; simp [ha]
      · have hemp : ((List.cons a) ⁻¹' { fs | ∀ f ∈ fs, p f = true }) = ∅ := by ext fs; simp [ha]
        simp [hemp]
    simp_rw [hsplit, ih]
    rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
    congr 1; funext a; split_ifs with ha <;> simp [Set.indicator, ha]

private theorem toOuterMeasure_collectInputQueries_eval {n t : ℕ}
    (V : PCPPVerifier n t) (w : Fin n → Bool) (π : Fin t → Bool) :
    (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (detOracle w))
      (collectInputQueries V)).toOuterMeasure { f | f π = true } =
    OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (detOracle (Sum.elim w π)))
      V true := by
  have hmap := evalWith_collectInputQueries_map V w π
  have h1 : (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (detOracle w))
      (collectInputQueries V)).toOuterMeasure { f | f π = true } =
    ((OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (detOracle w))
      (collectInputQueries V)).map (fun f => f π)).toOuterMeasure {true} := by
    rw [PMF.toOuterMeasure_map_apply]; rfl
  rw [h1, hmap, PMF.toOuterMeasure_apply_singleton]

private theorem evalWith_pcppToTester_true {n t : ℕ} (V : PCPPVerifier n t) (r : ℕ)
    (w : Fin n → Bool) :
    OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (detOracle w))
      (pcppToTester V r) true =
    (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (detOracle w))
      (OracleComp.replicate r (collectInputQueries V))).toOuterMeasure
      { fs | ∃ π : Fin t → Bool, ∀ f ∈ fs, f π = true } := by
  classical
  unfold pcppToTester
  rw [OracleComp.evalWith_map, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply]
  congr 1; ext fs; simp

private theorem pmf_toOuterMeasure_le_one {α : Type*} (μ : PMF α) (s : Set α) :
    μ.toOuterMeasure s ≤ 1 := by
  have huniv : μ.toOuterMeasure Set.univ = 1 := by rw [PMF.toOuterMeasure_apply]; simp
  exact huniv ▸ MeasureTheory.OuterMeasure.mono _ (Set.subset_univ s)

/-- Any `q`-query, length-`t` `(ε, δ)`-PCPP for a nonempty property `P ⊆ {0,1}^n` (`n > 0`)
induces a standard `ε`-tester making at most `⌈(t + 2) / δ⌉₊ * 2 ^ q` queries. -/
theorem pcpp_to_tester {n q t : ℕ} [NeZero n] {P : Set (Fin n → Bool)} (hP : P.Nonempty)
    {ε δ : ℝ} (F : FixedPCPP P ε δ q t) (hδ : 0 < δ) (hδ1 : δ < 1) :
    IsTester (pcppToTester F.verifier (Nat.ceil (((t : ℝ) + 2) / δ))) P ε
      (Nat.ceil (((t : ℝ) + 2) / δ) * 2 ^ q) := by
  classical
  let r := Nat.ceil (((t : ℝ) + 2) / δ)
  have hr_ge : ((t : ℝ) + 2) / δ ≤ (r : ℝ) := Nat.le_ceil _
  refine ⟨?_, ?_, ?_⟩
  · unfold pcppToTester
    exact isQueryBounded_map
      (isQueryBounded_replicate (isQueryBounded_collectInputQueries F.queryBounded) r) _
  · intro w hw0
    have hwP : w ∈ P := (relDistToSet_eq_zero_iff hP).1 (le_antisymm hw0 (relDistToSet_nonneg w P))
    obtain ⟨π, hπ⟩ := F.complete w hwP
    rw [pcppAcceptProb_eq, oracleAcceptProb_eq] at hπ
    have hsingle : OracleComp.evalWith
        (OracleComp.sumHandler ProbComp.unifOracle (detOracle (Sum.elim w π)))
        F.verifier true = 1 :=
      (ENNReal.toReal_eq_one_iff _).1 hπ
    have hall : (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (detOracle w))
        (OracleComp.replicate r (collectInputQueries F.verifier))).toOuterMeasure
        { fs | ∀ f ∈ fs, f π = true } = 1 := by
      rw [evalWith_replicate_all_eq, toOuterMeasure_collectInputQueries_eval, hsingle, one_pow]
    have hsub : { fs : List ((Fin t → Bool) → Bool) | ∀ f ∈ fs, f π = true } ⊆
        { fs | ∃ π' : Fin t → Bool, ∀ f ∈ fs, f π' = true } := fun fs hfs => ⟨π, hfs⟩
    have hge1 : (1 : ℝ≥0∞) ≤ OracleComp.evalWith
        (OracleComp.sumHandler ProbComp.unifOracle (detOracle w))
        (pcppToTester F.verifier r) true := by
      rw [evalWith_pcppToTester_true]
      exact hall ▸ MeasureTheory.OuterMeasure.mono _ hsub
    have heq1 : OracleComp.evalWith
        (OracleComp.sumHandler ProbComp.unifOracle (detOracle w))
        (pcppToTester F.verifier r) true = 1 :=
      le_antisymm (PMF.coe_le_one _ _) hge1
    rw [oracleAcceptProb_eq, heq1, ENNReal.toReal_one]
    norm_num
  · intro w hw
    rw [oracleRejectProb_eq_one_sub]
    suffices hacc : oracleAcceptProb (pcppToTester F.verifier r) w ≤ 1 / 3 by linarith
    rw [oracleAcceptProb_eq, evalWith_pcppToTester_true]
    let μ := OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (detOracle w))
      (OracleComp.replicate r (collectInputQueries F.verifier))
    have hunion : { fs : List ((Fin t → Bool) → Bool) |
        ∃ π : Fin t → Bool, ∀ f ∈ fs, f π = true } =
        ⋃ π : Fin t → Bool, { fs : List ((Fin t → Bool) → Bool) | ∀ f ∈ fs, f π = true } := by
      ext fs; simp
    have hle_sum : μ.toOuterMeasure { fs | ∃ π : Fin t → Bool, ∀ f ∈ fs, f π = true } ≤
        ∑ π : Fin t → Bool, μ.toOuterMeasure { fs | ∀ f ∈ fs, f π = true } := by
      rw [hunion]
      have hbi : (⋃ π : Fin t → Bool,
            { fs : List ((Fin t → Bool) → Bool) | ∀ f ∈ fs, f π = true }) =
          ⋃ π ∈ (Finset.univ : Finset (Fin t → Bool)),
            { fs : List ((Fin t → Bool) → Bool) | ∀ f ∈ fs, f π = true } := by simp
      rw [hbi]
      exact MeasureTheory.measure_biUnion_finset_le _ _
    have hterm : ∀ π : Fin t → Bool,
        (μ.toOuterMeasure { fs | ∀ f ∈ fs, f π = true }).toReal ≤ (1 - δ) ^ r := by
      intro π
      change ((OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (detOracle w))
        (OracleComp.replicate r (collectInputQueries F.verifier))).toOuterMeasure
        { fs | ∀ f ∈ fs, f π = true }).toReal ≤ (1 - δ) ^ r
      rw [evalWith_replicate_all_eq, toOuterMeasure_collectInputQueries_eval, ENNReal.toReal_pow]
      have hrej := F.sound w hw π
      rw [pcppRejectProb_eq, oracleRejectProb_eq_one_sub] at hrej
      have hacc_le : oracleAcceptProb F.verifier (Sum.elim w π) ≤ 1 - δ := by linarith
      rw [oracleAcceptProb_eq] at hacc_le
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg hacc_le r
    have hterm_ne_top : ∀ π : Fin t → Bool,
        μ.toOuterMeasure { fs | ∀ f ∈ fs, f π = true } ≠ ⊤ := fun π =>
      ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one μ _)
    have hsum_ne_top : (∑ π : Fin t → Bool, μ.toOuterMeasure { fs | ∀ f ∈ fs, f π = true }) ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun π _ => hterm_ne_top π
    have hreal_le : (μ.toOuterMeasure { fs | ∃ π : Fin t → Bool, ∀ f ∈ fs, f π = true }).toReal ≤
        ∑ π : Fin t → Bool, (μ.toOuterMeasure { fs | ∀ f ∈ fs, f π = true }).toReal := by
      calc (μ.toOuterMeasure { fs | ∃ π : Fin t → Bool, ∀ f ∈ fs, f π = true }).toReal
          ≤ (∑ π : Fin t → Bool, μ.toOuterMeasure { fs | ∀ f ∈ fs, f π = true }).toReal :=
            ENNReal.toReal_mono hsum_ne_top hle_sum
        _ = ∑ π : Fin t → Bool, (μ.toOuterMeasure { fs | ∀ f ∈ fs, f π = true }).toReal :=
            ENNReal.toReal_sum fun π _ => hterm_ne_top π
    have hbound : ∑ π : Fin t → Bool,
        (μ.toOuterMeasure { fs | ∀ f ∈ fs, f π = true }).toReal ≤ (2 : ℝ) ^ t * (1 - δ) ^ r := by
      calc ∑ π : Fin t → Bool, (μ.toOuterMeasure { fs | ∀ f ∈ fs, f π = true }).toReal
          ≤ ∑ _π : Fin t → Bool, (1 - δ) ^ r := Finset.sum_le_sum fun π _ => hterm π
        _ = (Fintype.card (Fin t → Bool) : ℝ) * (1 - δ) ^ r := by simp
        _ = (2 : ℝ) ^ t * (1 - δ) ^ r := by simp
    have hdecay := one_sub_pow_lt_inv_three_mul_half_pow hδ hδ1 hr_ge
    have hmul : (2 : ℝ) ^ t * (1 - δ) ^ r ≤ 1 / 3 := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
      have hlt : (2 : ℝ) ^ t * (1 - δ) ^ r < (2 : ℝ) ^ t * ((1 / 3 : ℝ) * (1 / 2 : ℝ) ^ t) :=
        mul_lt_mul_of_pos_left hdecay hpos
      have hsimp : (2 : ℝ) ^ t * ((1 / 3 : ℝ) * (1 / 2 : ℝ) ^ t) = 1 / 3 := by
        rw [div_pow, one_pow]
        have h2 : (2 : ℝ) ^ t ≠ 0 := by positivity
        field_simp
      linarith
    exact (hreal_le.trans hbound).trans hmul

/-- Proof-length lower bound for PCPPs: if every standard `ε`-tester for a nonempty property
`P ⊆ {0,1}^n` requires strictly more than `L` queries, then any `q`-query `(ε, δ)`-PCPP
(`0 < δ < 1`) must have proof length `t` satisfying `L < ⌈(t + 2) / δ⌉₊ * 2 ^ q`. -/
theorem pcpp_proofLen_lower_bound {n q t L : ℕ} [NeZero n] {P : Set (Fin n → Bool)}
    (hP : P.Nonempty) {ε δ : ℝ} (F : FixedPCPP P ε δ q t) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hhard : ∀ (T : StringTester n) (q' : ℕ), IsTester T P ε q' → L < q') :
    L < Nat.ceil (((t : ℝ) + 2) / δ) * 2 ^ q :=
  hhard _ _ (pcpp_to_tester hP F hδ hδ1)

/-! ### Adaptive `q`-Query Indistinguishability from `≤ q`-Restrictions -/

private theorem restrictPMF_apply_eq_tsum {D α : Type*} [Fintype D] [Fintype α] [DecidableEq D]
    [DecidableEq α] (μ : PMF (D → α)) (Q : Finset D) (g : Q → α) :
    restrictPMF μ Q g = ∑ f : D → α, if (∀ q : Q, f q.1 = g q) then μ f else 0 := by
  rw [restrictPMF_eq, PMF.map_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hiff : (g = fun q : Q => f q.1) ↔ (∀ q : Q, f q.1 = g q) := by
    rw [funext_iff]
    exact ⟨fun h q => (h q).symm, fun h q => (h q).symm⟩
  by_cases h : ∀ q : Q, f q.1 = g q
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.2 h)), ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h (hiff.1 h'))),
      ite_eq_right_of_eq_false _ _ (eq_false h)]

private theorem sum_filter_evalWith_eq {D α β : Type} [Fintype D] [Fintype α]
    [DecidableEq D] [DecidableEq α]
    {μ₁ μ₂ : PMF (D → α)} {q r : ℕ}
    (hrest : ∀ Q : Finset D, #Q ≤ q → restrictPMF μ₁ Q = restrictPMF μ₂ Q)
    {A : ProbOracleComp (fun _ : D => α) β} (hA : ProbOracleComp.IsQueryBounded A r) :
    ∀ (S : Finset D), #S + r ≤ q → ∀ (g : S → α) (a : β),
      ∑ f : D → α,
        (if ∀ x : S, f x.1 = g x then
          μ₁ f * OracleComp.evalWith
            (OracleComp.sumHandler ProbComp.unifOracle (detOracle f)) A a
        else 0) =
      ∑ f : D → α,
        (if ∀ x : S, f x.1 = g x then
          μ₂ f * OracleComp.evalWith
            (OracleComp.sumHandler ProbComp.unifOracle (detOracle f)) A a
        else 0) := by
  classical
  induction hA with
  | pure b k =>
    intro S hSk g a
    have hSq : #S ≤ q := by omega
    have heq := congrFun (congrArg DFunLike.coe (hrest S hSq)) g
    rw [restrictPMF_apply_eq_tsum, restrictPMF_apply_eq_tsum] at heq
    by_cases hab : a = b
    · subst hab; simpa [OracleComp.evalWith_pure, PMF.pure_apply] using heq
    · simp [OracleComp.evalWith_pure, PMF.pure_apply, hab]
  | liftBind qry cont k _ ih =>
    intro S hSk g a
    rcases qry with m | d
    · simp only [OracleComp.evalWith_bind, OracleComp.evalWith_query, OracleComp.sumHandler,
        PMF.bind_apply, tsum_fintype]
      have hcomm : ∀ μ : PMF (D → α),
          ∑ f : D → α,
            (if ∀ x : S, f x.1 = g x then
              μ f * ∑ x : Fin (m + 1), ProbComp.unifOracle m x *
                OracleComp.evalWith
                  (OracleComp.sumHandler ProbComp.unifOracle (detOracle f)) (cont x) a
            else 0) =
          ∑ x : Fin (m + 1), ProbComp.unifOracle m x *
            ∑ f : D → α,
              (if ∀ y : S, f y.1 = g y then
                μ f * OracleComp.evalWith
                  (OracleComp.sumHandler ProbComp.unifOracle (detOracle f)) (cont x) a
              else 0) := by
        intro μ
        have hpush : ∀ f : D → α,
            (if ∀ x : S, f x.1 = g x then
              μ f * ∑ x : Fin (m + 1), ProbComp.unifOracle m x *
                OracleComp.evalWith
                  (OracleComp.sumHandler ProbComp.unifOracle (detOracle f)) (cont x) a
            else 0) =
            ∑ x : Fin (m + 1),
              (if ∀ y : S, f y.1 = g y then
                ProbComp.unifOracle m x * (μ f * OracleComp.evalWith
                  (OracleComp.sumHandler ProbComp.unifOracle (detOracle f)) (cont x) a)
              else 0) := by
          intro f
          by_cases hfg : ∀ x : S, f x.1 = g x
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hfg), Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [ite_eq_left_of_eq_true _ _ (eq_true hfg)]; ring
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hfg)]
            symm
            exact Finset.sum_eq_zero fun x _ => ite_eq_right_of_eq_false _ _ (eq_false hfg)
        simp_rw [hpush]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        by_cases hfg : ∀ y : S, f y.1 = g y
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hfg), ite_eq_left_of_eq_true _ _ (eq_true hfg)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hfg),
            ite_eq_right_of_eq_false _ _ (eq_false hfg), mul_zero]
      rw [hcomm μ₁, hcomm μ₂]
      refine Finset.sum_congr rfl fun x _ => congrArg _ (ih x S (by simpa using hSk) g a)
    · simp only [OracleComp.evalWith_bind, OracleComp.evalWith_query, OracleComp.sumHandler,
        detOracle_apply, PMF.pure_bind]
      by_cases hd : d ∈ S
      · have hrepl : ∀ μ : PMF (D → α),
            ∑ f : D → α,
              (if ∀ x : S, f x.1 = g x then
                μ f * OracleComp.evalWith
                  (OracleComp.sumHandler ProbComp.unifOracle (detOracle f)) (cont (f d)) a
              else 0) =
            ∑ f : D → α,
              (if ∀ x : S, f x.1 = g x then
                μ f * OracleComp.evalWith
                  (OracleComp.sumHandler ProbComp.unifOracle (detOracle f))
                  (cont (g ⟨d, hd⟩)) a
              else 0) := by
          intro μ
          refine Finset.sum_congr rfl fun f _ => ?_
          split_ifs with hfg
          · rw [hfg ⟨d, hd⟩]
          · rfl
        rw [hrepl μ₁, hrepl μ₂]
        exact ih (g ⟨d, hd⟩) S (by simp only [Sum.elim_inr] at hSk; omega) g a
      · let S' : Finset D := insert d S
        have hS'card : #S' + k ≤ q := by
          rw [Finset.card_insert_of_notMem hd]
          simp only [Sum.elim_inr] at hSk
          omega
        let extG (v : α) : S' → α := fun x =>
          if h : x.1 = d then v else g ⟨x.1, (Finset.mem_insert.1 x.2).resolve_left h⟩
        have hsplit : ∀ μ : PMF (D → α),
            ∑ f : D → α,
              (if ∀ x : S, f x.1 = g x then
                μ f * OracleComp.evalWith
                  (OracleComp.sumHandler ProbComp.unifOracle (detOracle f)) (cont (f d)) a
              else 0) =
            ∑ v : α, ∑ f : D → α,
              (if ∀ x : S', f x.1 = extG v x then
                μ f * OracleComp.evalWith
                  (OracleComp.sumHandler ProbComp.unifOracle (detOracle f)) (cont v) a
              else 0) := by
          intro μ
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun f _ => ?_
          by_cases hfg : ∀ x : S, f x.1 = g x
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hfg)]
            symm
            rw [Finset.sum_eq_single (f d)]
            · have hext : ∀ x : S', f x.1 = extG (f d) x := by
                intro x
                dsimp only [extG]
                split_ifs with hx
                · rw [hx]
                · exact hfg ⟨x.1, (Finset.mem_insert.1 x.2).resolve_left hx⟩
              rw [ite_eq_left_of_eq_true _ _ (eq_true hext)]
            · intro v _ hne
              have hnot : ¬ (∀ x : S', f x.1 = extG v x) := by
                intro h
                have h0 := h ⟨d, Finset.mem_insert_self d S⟩
                dsimp only [extG] at h0
                simp only [↓reduceDIte] at h0
                exact hne h0.symm
              rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hfg)]
            symm
            refine Finset.sum_eq_zero fun v _ => ?_
            have hnot : ¬ (∀ x : S', f x.1 = extG v x) := by
              intro h
              apply hfg
              intro x
              have hxne : x.1 ≠ d := fun hxd => hd (hxd ▸ x.2)
              have h0 := h ⟨x.1, Finset.mem_insert_of_mem x.2⟩
              dsimp only [extG] at h0
              simp only [hxne, ↓reduceDIte] at h0
              exact h0
            rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
        rw [hsplit μ₁, hsplit μ₂]
        exact Finset.sum_congr rfl fun v _ => ih v S' hS'card (extG v) a

/-- Adaptive `q`-query indistinguishability: if two distributions `μ₁, μ₂ : PMF (D → α)` agree on
every restriction to at most `q` coordinates, then any (possibly adaptive) `q`-query probabilistic
oracle algorithm produces the exact same output distribution under `μ₁` and `μ₂`. -/
theorem adaptive_query_indistinguishable {D α β : Type} [Finite D] [Finite α]
    {μ₁ μ₂ : PMF (D → α)} {q : ℕ}
    (hrest : ∀ Q : Finset D, #Q ≤ q → restrictPMF μ₁ Q = restrictPMF μ₂ Q)
    {A : ProbOracleComp (fun _ : D => α) β} (hA : ProbOracleComp.IsQueryBounded A q) :
    μ₁.bind (fun f => OracleComp.evalWith
      (OracleComp.sumHandler ProbComp.unifOracle (detOracle f)) A) =
    μ₂.bind (fun f => OracleComp.evalWith
      (OracleComp.sumHandler ProbComp.unifOracle (detOracle f)) A) := by
  classical
  have : Fintype D := Fintype.ofFinite D
  have : Fintype α := Fintype.ofFinite α
  ext a
  simp only [PMF.bind_apply, tsum_fintype]
  have h0 := sum_filter_evalWith_eq hrest hA ∅ (by simp)
    (fun x => absurd x.2 (Finset.notMem_empty _)) a
  simpa using h0

/-- Expected acceptance probability form of adaptive `q`-query indistinguishability. -/
theorem adaptive_acceptProb_eq {D α : Type} [Fintype D] [Fintype α] [DecidableEq D]
    {μ₁ μ₂ : PMF (D → α)} {q : ℕ}
    (hrest : ∀ Q : Finset D, #Q ≤ q → restrictPMF μ₁ Q = restrictPMF μ₂ Q)
    {A : ProbOracleComp (fun _ : D => α) Bool} (hA : ProbOracleComp.IsQueryBounded A q) :
    ∑ f : D → α, (μ₁ f).toReal * oracleAcceptProb A f =
      ∑ f : D → α, (μ₂ f).toReal * oracleAcceptProb A f := by
  have heq := congrFun (congrArg DFunLike.coe (adaptive_query_indistinguishable hrest hA)) true
  have htoReal := congrArg ENNReal.toReal heq
  have hside : ∀ μ : PMF (D → α),
      (μ.bind (fun f => OracleComp.evalWith
        (OracleComp.sumHandler ProbComp.unifOracle (detOracle f)) A) true).toReal =
      ∑ f : D → α, (μ f).toReal * oracleAcceptProb A f := by
    intro μ
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun f _ => ?_
      rw [ENNReal.toReal_mul, oracleAcceptProb_eq]
    · intro f _
      exact ENNReal.mul_ne_top (PMF.apply_ne_top μ f) (PMF.apply_ne_top _ true)
  rw [hside μ₁, hside μ₂] at htoReal
  exact htoReal

end CslibFrontier.PropertyTesting
