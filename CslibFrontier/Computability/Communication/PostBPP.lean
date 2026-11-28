module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Operations
public import CslibFrontier.Computability.Communication.XorMissingStringRect
public import Mathlib.Analysis.Complex.Exponential

import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Postselected Randomized (`PostBPP`) Communication Complexity and `XOR-Missing-String` Lower Bounds

Defines postselected public-coin two-party communication protocols (`PostBPPCommProtocol`) on top of
`Cslib.Communication.Protocol`, proves the reduction from `PostBPP` communication protocols to
Approximate Majority Covers (`postbpp_protocol_to_amc`), establishes exponential `AMC` size and
`Ω(√(m / n))` `PostBPP` communication lower bounds for `XOR-Missing-String`, proves Hoeffding
majority-vote error reduction for pseudodeterministic `PostBPP` protocols
(`pseudo_det_error_reduction`), and generalizes the communication lower bound to `k`-element
list-solving (`postbpp_xorMissingString_list_comm_lb`).

## Main definitions

* `CslibFrontier.Computability.Communication.PostBPPCommProtocol`: public-coin postselected
  communication protocol with `Option α` leaves (`none` representing abort).
* `CslibFrontier.Computability.Communication.PostBPPCommProtocol.Solves`: conditional error bound.
* `CslibFrontier.Computability.Communication.PostBPPCommProtocol.IsPseudodeterministic`: canonical
  output agreement under postselection.
* `CslibFrontier.Computability.Communication.XorMissingStringListSol`: `k`-list search relation.

## Main results

* `CslibFrontier.Computability.Communication.postbpp_protocol_to_amc`: converts a cost-`C` `PostBPP`
  protocol into an Approximate Majority Cover of size `≤ 2 ^ C`.
* `CslibFrontier.Computability.Communication.postbpp_xorMissingString_comm_lb`: lower bound on
  `PostBPP` communication complexity of `XOR-Missing-String`.
* `CslibFrontier.Computability.Communication.pseudo_det_error_reduction`: amplification of
  pseudodeterministic `PostBPP` protocols via independent majority repetition.
* `CslibFrontier.Computability.Communication.postbpp_pseudodet_xorMissingString_comm_lb`:
  constant-error pseudodeterministic `PostBPP` lower bound.
* `CslibFrontier.Computability.Communication.postbpp_xorMissingString_list_comm_lb`:
  `k`-list-solving `PostBPP` communication lower bound for `XOR-Missing-String`.
-/

public section

namespace CslibFrontier.Computability.Communication

open Cslib Cslib.BitString Cslib.Communication Cslib.Probability

/-! ## 1. `PostBPP` Communication Protocols and Reduction to AMCs -/

/-- Postselected randomized (`PostBPP`) communication protocol:
`randBits` public random bits indexing `Cslib.Communication.Protocol`s of depth `≤ commBits`
outputting `Option α` (`none` denotes abort / postselection failure). -/
structure PostBPPCommProtocol (𝒳 𝒴 α : Type*) : Type _ where
  /-- Number of public random bits. -/
  randBits : ℕ
  /-- Worst-case communication depth per random string. -/
  commBits : ℕ
  /-- Deterministic protocol tree for each random string `r`. -/
  trees : BitString randBits → Protocol 𝒳 𝒴 (Option α)
  /-- Depth bound on every tree. -/
  depth_le : ∀ r : BitString randBits, (trees r).depth ≤ commBits

/-- Total communication + randomness cost `randBits + commBits` of a `PostBPP` protocol. -/
def PostBPPCommProtocol.cost {𝒳 𝒴 α : Type*} (P : PostBPPCommProtocol 𝒳 𝒴 α) : ℕ :=
  P.randBits + P.commBits

/-- Expansion of `PostBPPCommProtocol.cost`. -/
theorem PostBPPCommProtocol.cost_eq {𝒳 𝒴 α : Type*} (P : PostBPPCommProtocol 𝒳 𝒴 α) :
    P.cost = P.randBits + P.commBits := by
  rfl

/-- `P` solves search relation `Sol` with postselected error at most `ε`. -/
def PostBPPCommProtocol.Solves {𝒳 𝒴 α : Type*} (P : PostBPPCommProtocol 𝒳 𝒴 α)
    (Sol : 𝒳 → 𝒴 → α → Prop) (ε : ℝ) : Prop :=
  open scoped Classical in
  ∀ (X : 𝒳) (Y : 𝒴),
    (∃ r : BitString P.randBits, (P.trees r).run X Y ≠ none) ∧
      (1 - ε) * ((Finset.univ.filter fun r : BitString P.randBits ↦
          (P.trees r).run X Y ≠ none).card : ℝ) ≤
        ((Finset.univ.filter fun r : BitString P.randBits ↦
          match (P.trees r).run X Y with
          | some s => Sol X Y s
          | none => False).card : ℝ)

/-- Unfolding characterization of `PostBPPCommProtocol.Solves`. -/
theorem PostBPPCommProtocol.solves_iff {𝒳 𝒴 α : Type*} {P : PostBPPCommProtocol 𝒳 𝒴 α}
    {Sol : 𝒳 → 𝒴 → α → Prop} {ε : ℝ} :
    P.Solves Sol ε ↔
      open scoped Classical in
      ∀ (X : 𝒳) (Y : 𝒴),
        (∃ r : BitString P.randBits, (P.trees r).run X Y ≠ none) ∧
          (1 - ε) * ((Finset.univ.filter fun r : BitString P.randBits ↦
              (P.trees r).run X Y ≠ none).card : ℝ) ≤
            ((Finset.univ.filter fun r : BitString P.randBits ↦
              match (P.trees r).run X Y with
              | some s => Sol X Y s
              | none => False).card : ℝ) := by
  rfl

/-- `P` pseudodeterministically solves `Sol` with postselected error at most `ε`:
for every `(X, Y)` there is a canonical valid solution `s` output with conditional probability
`≥ 1 - ε` given non-abort. -/
def PostBPPCommProtocol.IsPseudodeterministic {𝒳 𝒴 α : Type*} (P : PostBPPCommProtocol 𝒳 𝒴 α)
    (Sol : 𝒳 → 𝒴 → α → Prop) (ε : ℝ) : Prop :=
  open scoped Classical in
  ∀ (X : 𝒳) (Y : 𝒴),
    ∃ s : α, Sol X Y s ∧
      (∃ r : BitString P.randBits, (P.trees r).run X Y ≠ none) ∧
      (1 - ε) * ((Finset.univ.filter fun r : BitString P.randBits ↦
          (P.trees r).run X Y ≠ none).card : ℝ) ≤
        ((Finset.univ.filter fun r : BitString P.randBits ↦
          (P.trees r).run X Y = some s).card : ℝ)

/-- Unfolding characterization of `PostBPPCommProtocol.IsPseudodeterministic`. -/
theorem PostBPPCommProtocol.isPseudodeterministic_iff {𝒳 𝒴 α : Type*}
    {P : PostBPPCommProtocol 𝒳 𝒴 α} {Sol : 𝒳 → 𝒴 → α → Prop} {ε : ℝ} :
    P.IsPseudodeterministic Sol ε ↔
      open scoped Classical in
      ∀ (X : 𝒳) (Y : 𝒴),
        ∃ s : α, Sol X Y s ∧
          (∃ r : BitString P.randBits, (P.trees r).run X Y ≠ none) ∧
          (1 - ε) * ((Finset.univ.filter fun r : BitString P.randBits ↦
              (P.trees r).run X Y ≠ none).card : ℝ) ≤
            ((Finset.univ.filter fun r : BitString P.randBits ↦
              (P.trees r).run X Y = some s).card : ℝ) := by
  rfl

/-- Convert a `PostBPP` communication protocol into an Approximate Majority Cover (`AMC`). -/
noncomputable def PostBPPCommProtocol.toAMC {𝒳 𝒴 α : Type*} [Fintype 𝒳] [Fintype 𝒴]
    (P : PostBPPCommProtocol 𝒳 𝒴 α) : AMC 𝒳 𝒴 α :=
  (Finset.univ : Finset (BitString P.randBits)).toList.flatMap fun r ↦
    (protocolToRects (P.trees r)).filterMap fun ro ↦ ro.2.map fun s ↦ (ro.1, s)

private theorem flatMap_length_le {α β : Type*} (l : List α) (f : α → List β) (B : ℕ)
    (hf : ∀ a ∈ l, (f a).length ≤ B) :
    (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := hf a List.mem_cons_self
    have h2 := ih fun x hx ↦ hf x (List.mem_cons_of_mem a hx)
    rw [Nat.add_mul, one_mul]
    omega

private theorem filter_filterMap_opt {𝒳 𝒴 α : Type*} [DecidableEq 𝒳] [DecidableEq 𝒴]
    (l : List (CombRect 𝒳 𝒴 × Option α)) (Q : α → Bool) (X : 𝒳) (Y : 𝒴) :
    ((l.filterMap fun ro ↦ ro.2.map fun s ↦ (ro.1, s)).filter
      (fun rs ↦ decide (rs.1.Mem (X, Y)) && Q rs.2)).length =
      (l.filter (fun ro ↦ decide (ro.1.Mem (X, Y)) &&
        match ro.2 with | some s => Q s | none => false)).length := by
  induction l with
  | nil => rfl
  | cons ro tl ih =>
    rcases ro with ⟨R, o⟩
    cases o with
    | none =>
      simp only [List.filterMap_cons, Option.map_none, List.filter_cons, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]
      exact ih
    | some s =>
      simp only [List.filterMap_cons, Option.map_some, List.filter_cons]
      cases decide (R.Mem (X, Y)) && Q s
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih
      · simp only [↓reduceIte, List.length_cons]
        exact congrArg (· + 1) ih

private theorem flatMap_sum_filter {α β : Type*} (l : List α) (f : α → List β) (p : β → Bool) :
    ((l.flatMap f).filter p).length = (l.map fun a ↦ ((f a).filter p).length).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp [List.flatMap_cons, List.filter_append, ih]

private theorem nodup_indicator_sum {γ : Type*} [DecidableEq γ]
    (P : γ → Prop) [DecidablePred P] (l : List γ) (hn : l.Nodup) :
    (l.map fun x ↦ if P x then 1 else 0).sum = (l.toFinset.filter P).card := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hn
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert, ih hn.2]
    split_ifs with hP
    · rw [Finset.card_insert_of_notMem (by simp [hn.1])]
      omega
    · omega

private theorem toList_indicator_sum {γ : Type*} [Fintype γ]
    (P : γ → Prop) [DecidablePred P] :
    ((Finset.univ : Finset γ).toList.map (fun x ↦ if P x then 1 else 0)).sum =
      (Finset.univ.filter P).card := by
  classical
  rw [nodup_indicator_sum P _ (Finset.nodup_toList _), Finset.toList_toFinset]

/-- **Protocol-to-AMC reduction**: every `PostBPP` communication protocol `P` of cost `C`
solving `Sol` with error `≤ ε` yields an Approximate Majority Cover `P.toAMC` of size `≤ 2 ^ C`
solving `Sol` with error `≤ ε`. -/
theorem postbpp_protocol_to_amc {𝒳 𝒴 α : Type*} [Fintype 𝒳] [Fintype 𝒴]
    (P : PostBPPCommProtocol 𝒳 𝒴 α)
    (Sol : 𝒳 → 𝒴 → α → Prop) (ε : ℝ) (hsol : P.Solves Sol ε) :
    P.toAMC.length ≤ 2 ^ P.cost ∧ AMCSolves Sol ε P.toAMC := by
  classical
  refine ⟨?_, ?_⟩
  · unfold PostBPPCommProtocol.toAMC PostBPPCommProtocol.cost
    have hlen := flatMap_length_le
      (Finset.univ : Finset (BitString P.randBits)).toList
      (fun r ↦ (protocolToRects (P.trees r)).filterMap fun ro ↦ ro.2.map fun s ↦ (ro.1, s))
      (2 ^ P.commBits)
      (fun r _ ↦ le_trans (List.length_filterMap_le _ _)
        (le_trans (length_protocolToRects_le (P.trees r))
          (Nat.pow_le_pow_right (by decide) (P.depth_le r))))
    have hrand : (Finset.univ : Finset (BitString P.randBits)).toList.length =
        2 ^ P.randBits := by
      rw [Finset.length_toList, Finset.card_univ]
      simp [BitString]
    rw [hrand, ← Nat.pow_add] at hlen
    exact hlen
  · rw [amcSolves_iff]
    intro X Y
    obtain ⟨⟨r₀, hr₀⟩, herr⟩ := hsol X Y
    have hact_eq :
        ∀ p1 : CombRect 𝒳 𝒴 × α → Bool,
          (∀ rs, p1 rs = decide (rs.1.Mem (X, Y))) →
          (P.toAMC.filter p1).length =
            (Finset.univ.filter fun r : BitString P.randBits ↦
              (P.trees r).run X Y ≠ none).card := by
      intro p1 hp1
      have h1 : P.toAMC.filter p1 =
          P.toAMC.filter (fun rs ↦ decide (rs.1.Mem (X, Y)) && (fun _ : α ↦ true) rs.2) :=
        List.filter_congr fun rs _ ↦ by simp [hp1 rs]
      rw [h1]
      unfold PostBPPCommProtocol.toAMC
      rw [flatMap_sum_filter]
      have hmap : ((Finset.univ : Finset (BitString P.randBits)).toList.map fun r ↦
          (((protocolToRects (P.trees r)).filterMap fun ro ↦ ro.2.map fun s ↦ (ro.1, s)).filter
            (fun rs ↦ decide (rs.1.Mem (X, Y)) && (fun _ : α ↦ true) rs.2)).length) =
          ((Finset.univ : Finset (BitString P.randBits)).toList.map fun r ↦
            if (P.trees r).run X Y ≠ none then 1 else 0) := by
        refine List.map_congr_left fun r _ ↦ ?_
        rw [filter_filterMap_opt (protocolToRects (P.trees r)) (fun _ ↦ true) X Y,
          count_protocolToRects_filter (P.trees r)
            (fun o ↦ match o with | some _ => true | none => false) X Y]
        cases (P.trees r).run X Y <;> simp
      rw [hmap, toList_indicator_sum]
    have hgood_eq :
        ∀ p2 : CombRect 𝒳 𝒴 × α → Bool,
          (∀ rs, p2 rs = (decide (rs.1.Mem (X, Y)) && decide (Sol X Y rs.2))) →
          (P.toAMC.filter p2).length =
            (Finset.univ.filter fun r : BitString P.randBits ↦
              match (P.trees r).run X Y with
              | some s => Sol X Y s
              | none => False).card := by
      intro p2 hp2
      have h1 : P.toAMC.filter p2 =
          P.toAMC.filter (fun rs ↦
            decide (rs.1.Mem (X, Y)) && (fun s ↦ decide (Sol X Y s)) rs.2) :=
        List.filter_congr fun rs _ ↦ hp2 rs
      rw [h1]
      unfold PostBPPCommProtocol.toAMC
      rw [flatMap_sum_filter]
      have hmap : ((Finset.univ : Finset (BitString P.randBits)).toList.map fun r ↦
          (((protocolToRects (P.trees r)).filterMap fun ro ↦ ro.2.map fun s ↦ (ro.1, s)).filter
            (fun rs ↦ decide (rs.1.Mem (X, Y)) && (fun s ↦ decide (Sol X Y s)) rs.2)).length) =
          ((Finset.univ : Finset (BitString P.randBits)).toList.map fun r ↦
            if (match (P.trees r).run X Y with | some s => Sol X Y s | none => False)
            then 1 else 0) := by
        refine List.map_congr_left fun r _ ↦ ?_
        rw [filter_filterMap_opt (protocolToRects (P.trees r)) (fun s ↦ decide (Sol X Y s)) X Y,
          count_protocolToRects_filter (P.trees r)
            (fun o ↦ match o with | some s => decide (Sol X Y s) | none => false) X Y]
        cases (P.trees r).run X Y <;> simp
      rw [hmap, toList_indicator_sum]
    have hpos : 0 < (Finset.univ.filter fun r : BitString P.randBits ↦
        (P.trees r).run X Y ≠ none).card :=
      Finset.card_pos.mpr ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hr₀⟩⟩
    refine ⟨?_, ?_⟩
    · rw [hact_eq _ (fun _ ↦ by simp)]
      exact hpos
    · rw [hact_eq _ (fun _ ↦ by simp), hgood_eq _ (fun _ ↦ by simp [Bool.decide_and])]
      simpa using herr

/-! ## 4. `AMC` and `PostBPP` Communication Lower Bounds for `XOR-Missing-String` -/

/-- **AMC size lower bound (`amc_xorMissingString_size_lb`)**: for `1 ≤ n`, `20 * n ≤ m`, any
Majority Cover solving `XOR-Missing-String(n, m)` with error `≤ 2 ^ (-5n)` has size strictly
greater than `2 ^ (m / 2)`. -/
theorem amc_xorMissingString_size_lb {n m : ℕ} (hn : 1 ≤ n) (hm : 20 * n ≤ m)
    (_hmn : m * m < 2 ^ n)
    (amc : AMC (Fin m → BitString n) (Fin m → BitString n) (BitString n))
    (hsol : AMCSolves (XorMissingStringSol n m) ((1 : ℝ) / (2 : ℝ) ^ (5 * n)) amc) :
    2 ^ (m / 2) < amc.length := by
  classical
  rw [amcSolves_iff] at hsol
  let 𝒳 := Fin m → BitString n
  have hm1 : 1 ≤ m := by omega
  let S_nat : ℕ := (amc.map fun rs ↦ rs.1.card).sum
  have hS_eq : (∑ p : 𝒳 × 𝒳,
      (amc.filter fun rs ↦ decide (rs.1.Mem p) && true).length) = S_nat := by
    have hdc := amc_double_count_bool amc (fun _ _ _ ↦ true)
    simpa [S_nat, CombRect.card_eq, Finset.card_product] using hdc
  have hcard_univ : Fintype.card (𝒳 × 𝒳) = 2 ^ (2 * n * m) := by
    have h1 : Fintype.card 𝒳 = 2 ^ (n * m) := by simp [𝒳, BitString, Nat.pow_mul]
    rw [Fintype.card_prod, h1, ← Nat.pow_add]
    congr 1
    ring
  have hS_lb : 2 ^ (2 * n * m) ≤ S_nat := by
    rw [← hcard_univ, ← hS_eq]
    calc
      Fintype.card (𝒳 × 𝒳) = ∑ _p : 𝒳 × 𝒳, 1 := by simp
      _ ≤ ∑ p : 𝒳 × 𝒳, (amc.filter fun rs ↦ decide (rs.1.Mem p) && true).length := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        have h1 := (hsol p.1 p.2).1
        refine le_of_le_of_eq (Nat.succ_le_of_lt h1) ?_
        exact congrArg List.length (List.filter_congr fun rs _ ↦ by simp)
  have hS_pos : (0 : ℝ) < (S_nat : ℝ) := by
    have h1 : 0 < 2 ^ (2 * n * m) := Nat.pos_of_ne_zero (by positivity)
    exact Nat.cast_pos.mpr (lt_of_lt_of_le h1 hS_lb)
  let rectCorr (rs : CombRect 𝒳 𝒳 × BitString n) : ℕ :=
    ((rs.1.fstSet ×ˢ rs.1.sndSet).filter fun p ↦ XorMissingStringSol n m p.1 p.2 rs.2).card
  let C_corr : ℕ := (amc.map rectCorr).sum
  have hC_lb : (1 - (1 : ℝ) / (2 : ℝ) ^ (5 * n)) * (S_nat : ℝ) ≤ (C_corr : ℝ) := by
    have hdc := amc_double_count_bool amc (fun X Y s ↦ decide (XorMissingStringSol n m X Y s))
    have hdc' : (∑ p : 𝒳 × 𝒳,
        (amc.filter fun rs ↦
          decide (rs.1.Mem p) && decide (XorMissingStringSol n m p.1 p.2 rs.2)).length) =
        C_corr := by
      simpa [C_corr, rectCorr] using hdc
    have hsum_ge :
        ∑ p : 𝒳 × 𝒳, (1 - (1 : ℝ) / (2 : ℝ) ^ (5 * n)) *
            ((amc.filter fun rs ↦ decide (rs.1.Mem p) && true).length : ℝ) ≤
          ∑ p : 𝒳 × 𝒳,
            ((amc.filter fun rs ↦ decide (rs.1.Mem p) &&
              decide (XorMissingStringSol n m p.1 p.2 rs.2)).length : ℝ) := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      have h2 := (hsol p.1 p.2).2
      refine le_of_le_of_eq (le_of_eq_of_le ?_ h2) ?_
      · congr 2
        exact congrArg List.length (List.filter_congr fun rs _ ↦ by simp)
      · congr 1
        exact congrArg List.length (List.filter_congr fun rs _ ↦ by simp [Bool.decide_and])
    rw [← Finset.mul_sum, ← Nat.cast_sum, hS_eq, ← Nat.cast_sum, hdc'] at hsum_ge
    exact hsum_ge
  have hrect_ub : ∀ rs ∈ amc,
      (rectCorr rs : ℝ) ≤
        (1 - (1 : ℝ) / (2 : ℝ) ^ (2 * n + 2)) * (rs.1.card : ℝ) +
          ((4 : ℝ) / (2 : ℝ) ^ m) * (S_nat : ℝ) := by
    intro rs _
    by_cases hlarge : 4 * 2 ^ (2 * n * m) ≤ 2 ^ m * rs.1.card
    · obtain ⟨X', hX', Y', hY', hsub_card, hbad⟩ :=
        xorMissingString_rect_nonSolution_subrect hn hm1 rs.1.fstSet rs.1.sndSet
          (by simpa [CombRect.card_eq] using hlarge) rs.2
      have hdisj_card : rectCorr rs + X'.card * Y'.card ≤ rs.1.card := by
        have hsub1 : X' ×ˢ Y' ⊆ (rs.1.fstSet ×ˢ rs.1.sndSet).filter
            (fun p ↦ ¬XorMissingStringSol n m p.1 p.2 rs.2) := by
          intro ⟨X, Y⟩ hXY
          rcases Finset.mem_product.mp hXY with ⟨hX, hY⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hX' hX, hY' hY⟩, hbad X hX Y hY⟩
        have hc1 := Finset.card_le_card hsub1
        rw [Finset.card_product] at hc1
        have hpart := Finset.card_filter_add_card_filter_not
          (s := rs.1.fstSet ×ˢ rs.1.sndSet) (p := fun p ↦ XorMissingStringSol n m p.1 p.2 rs.2)
        have hprod_c : (rs.1.fstSet ×ˢ rs.1.sndSet).card = rs.1.card := by
          rw [Finset.card_product, CombRect.card_eq]
        change ((rs.1.fstSet ×ˢ rs.1.sndSet).filter
          fun p ↦ XorMissingStringSol n m p.1 p.2 rs.2).card + X'.card * Y'.card ≤ rs.1.card
        omega
      have hmul_nat : 2 ^ (2 * n + 2) * rectCorr rs + rs.1.card ≤
          2 ^ (2 * n + 2) * rs.1.card := by
        have hmul1 : 2 ^ (2 * n + 2) * rectCorr rs + 2 ^ (2 * n + 2) * (X'.card * Y'.card) ≤
            2 ^ (2 * n + 2) * rs.1.card := by
          rw [← Nat.mul_add]
          exact Nat.mul_le_mul_left _ hdisj_card
        have hsub_card' : rs.1.card ≤ 2 ^ (2 * n + 2) * (X'.card * Y'.card) := by
          simpa [CombRect.card_eq] using hsub_card
        omega
      have hreal1 : (rectCorr rs : ℝ) ≤
          (1 - (1 : ℝ) / (2 : ℝ) ^ (2 * n + 2)) * (rs.1.card : ℝ) := by
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * n + 2) := by positivity
        have hcast : ((2 ^ (2 * n + 2) * rectCorr rs + rs.1.card : ℕ) : ℝ) ≤
            ((2 ^ (2 * n + 2) * rs.1.card : ℕ) : ℝ) := Nat.cast_le.mpr hmul_nat
        push_cast at hcast
        have hmul_le : (2 : ℝ) ^ (2 * n + 2) * (rectCorr rs : ℝ) ≤
            ((2 : ℝ) ^ (2 * n + 2) - 1) * (rs.1.card : ℝ) := by linarith
        calc
          (rectCorr rs : ℝ) =
              ((2 : ℝ) ^ (2 * n + 2))⁻¹ * ((2 : ℝ) ^ (2 * n + 2) * (rectCorr rs : ℝ)) := by
            field_simp [ne_of_gt hpow_pos]
          _ ≤ ((2 : ℝ) ^ (2 * n + 2))⁻¹ * (((2 : ℝ) ^ (2 * n + 2) - 1) * (rs.1.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul_le (by positivity)
          _ = (1 - (1 : ℝ) / (2 : ℝ) ^ (2 * n + 2)) * (rs.1.card : ℝ) := by
            field_simp [ne_of_gt hpow_pos]
      have hnonneg2 : (0 : ℝ) ≤ ((4 : ℝ) / (2 : ℝ) ^ m) * (S_nat : ℝ) := by positivity
      linarith
    · push Not at hlarge
      have hrc_le : rectCorr rs ≤ rs.1.card := by
        calc
          rectCorr rs ≤ (rs.1.fstSet ×ˢ rs.1.sndSet).card := Finset.card_filter_le _ _
          _ = rs.1.card := by rw [Finset.card_product, CombRect.card_eq]
      have hsmall_nat : 2 ^ m * rectCorr rs ≤ 4 * S_nat := by
        calc
          2 ^ m * rectCorr rs ≤ 2 ^ m * rs.1.card := Nat.mul_le_mul_left _ hrc_le
          _ ≤ 4 * 2 ^ (2 * n * m) := le_of_lt hlarge
          _ ≤ 4 * S_nat := Nat.mul_le_mul_left 4 hS_lb
      have hsmall_real : (rectCorr rs : ℝ) ≤ ((4 : ℝ) / (2 : ℝ) ^ m) * (S_nat : ℝ) := by
        have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        have hcast : ((2 ^ m * rectCorr rs : ℕ) : ℝ) ≤ ((4 * S_nat : ℕ) : ℝ) :=
          Nat.cast_le.mpr hsmall_nat
        push_cast at hcast
        calc
          (rectCorr rs : ℝ) = ((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m * (rectCorr rs : ℝ)) := by
            field_simp [ne_of_gt h2m_pos]
          _ ≤ ((2 : ℝ) ^ m)⁻¹ * (4 * (S_nat : ℝ)) :=
            mul_le_mul_of_nonneg_left hcast (by positivity)
          _ = ((4 : ℝ) / (2 : ℝ) ^ m) * (S_nat : ℝ) := by ring
      have h1_ge : (0 : ℝ) ≤ (1 - (1 : ℝ) / (2 : ℝ) ^ (2 * n + 2)) * (rs.1.card : ℝ) := by
        have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * n + 2) := one_le_pow₀ (by norm_num)
        have hle1 : (1 : ℝ) / (2 : ℝ) ^ (2 * n + 2) ≤ 1 := div_le_one_of_le₀ hge1 (by positivity)
        exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
      linarith
  have hsum_ub :
      (C_corr : ℝ) ≤
        (1 - (1 : ℝ) / (2 : ℝ) ^ (2 * n + 2)) * (S_nat : ℝ) +
          (amc.length : ℝ) * (((4 : ℝ) / (2 : ℝ) ^ m) * (S_nat : ℝ)) := by
    have hlist : ∀ l : AMC 𝒳 𝒳 (BitString n),
        (∀ rs ∈ l, (rectCorr rs : ℝ) ≤
          (1 - (1 : ℝ) / (2 : ℝ) ^ (2 * n + 2)) * (rs.1.card : ℝ) +
            ((4 : ℝ) / (2 : ℝ) ^ m) * (S_nat : ℝ)) →
        (((l.map rectCorr).sum : ℕ) : ℝ) ≤
          (1 - (1 : ℝ) / (2 : ℝ) ^ (2 * n + 2)) * (((l.map fun rs ↦ rs.1.card).sum : ℕ) : ℝ) +
            (l.length : ℝ) * (((4 : ℝ) / (2 : ℝ) ^ m) * (S_nat : ℝ)) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons hd tl ih =>
        intro hl
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add]
        have hhd := hl hd List.mem_cons_self
        have htl := ih fun x hx ↦ hl x (List.mem_cons_of_mem hd hx)
        linarith
    exact hlist amc hrect_ub
  by_contra hlen_le
  push Not at hlen_le
  have hlen_real : (amc.length : ℝ) ≤ (2 : ℝ) ^ (m / 2) := by exact_mod_cast hlen_le
  have hexp_half : m / 2 + 10 * n ≤ m := by omega
  have hpow_split : (2 : ℝ) ^ (m / 2) * (2 : ℝ) ^ (10 * n) ≤ (2 : ℝ) ^ m := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hexp_half
  have hfrac_le : (amc.length : ℝ) * ((4 : ℝ) / (2 : ℝ) ^ m) ≤ (4 : ℝ) / (2 : ℝ) ^ (10 * n) := by
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have h210_pos : (0 : ℝ) < (2 : ℝ) ^ (10 * n) := by positivity
    rw [show (amc.length : ℝ) * ((4 : ℝ) / (2 : ℝ) ^ m) =
      (4 * (amc.length : ℝ)) / (2 : ℝ) ^ m by ring]
    rw [div_le_div_iff₀ h2m_pos h210_pos]
    nlinarith
  have hcomb :
      (1 - (1 : ℝ) / (2 : ℝ) ^ (5 * n)) * (S_nat : ℝ) ≤
        (1 - (1 : ℝ) / (2 : ℝ) ^ (2 * n + 2) + (4 : ℝ) / (2 : ℝ) ^ (10 * n)) * (S_nat : ℝ) := by
    have hmul_S : (amc.length : ℝ) * (((4 : ℝ) / (2 : ℝ) ^ m) * (S_nat : ℝ)) ≤
        ((4 : ℝ) / (2 : ℝ) ^ (10 * n)) * (S_nat : ℝ) := by
      calc
        (amc.length : ℝ) * (((4 : ℝ) / (2 : ℝ) ^ m) * (S_nat : ℝ)) =
          ((amc.length : ℝ) * ((4 : ℝ) / (2 : ℝ) ^ m)) * (S_nat : ℝ) := by ring
        _ ≤ ((4 : ℝ) / (2 : ℝ) ^ (10 * n)) * (S_nat : ℝ) :=
          mul_le_mul_of_nonneg_right hfrac_le (le_of_lt hS_pos)
    linarith
  have hcoeff_le :
      1 - (1 : ℝ) / (2 : ℝ) ^ (5 * n) ≤
        1 - (1 : ℝ) / (2 : ℝ) ^ (2 * n + 2) + (4 : ℝ) / (2 : ℝ) ^ (10 * n) :=
    le_of_mul_le_mul_right hcomb hS_pos
  have hgap : (1 : ℝ) / (2 : ℝ) ^ (2 * n + 2) ≤
      (1 : ℝ) / (2 : ℝ) ^ (5 * n) + (4 : ℝ) / (2 : ℝ) ^ (10 * n) := by linarith
  have hmul10 : (2 : ℝ) ^ (10 * n) * ((1 : ℝ) / (2 : ℝ) ^ (2 * n + 2)) ≤
      (2 : ℝ) ^ (10 * n) * ((1 : ℝ) / (2 : ℝ) ^ (5 * n) + (4 : ℝ) / (2 : ℝ) ^ (10 * n)) :=
    mul_le_mul_of_nonneg_left hgap (by positivity)
  have h10_lhs : (2 : ℝ) ^ (8 * n - 2) =
      (2 : ℝ) ^ (10 * n) * ((1 : ℝ) / (2 : ℝ) ^ (2 * n + 2)) := by
    have hexp : (8 * n - 2) + (2 * n + 2) = 10 * n := by omega
    have hp : (2 : ℝ) ^ (2 * n + 2) ≠ 0 := by positivity
    rw [one_div, ← div_eq_mul_inv, eq_div_iff hp, ← pow_add, hexp]
  have h10_rhs :
      (2 : ℝ) ^ (10 * n) * ((1 : ℝ) / (2 : ℝ) ^ (5 * n) + (4 : ℝ) / (2 : ℝ) ^ (10 * n)) =
      (2 : ℝ) ^ (5 * n) + 4 := by
    have hp5 : (2 : ℝ) ^ (5 * n) ≠ 0 := by positivity
    have hp10 : (2 : ℝ) ^ (10 * n) ≠ 0 := by positivity
    rw [mul_add]
    have h1 : (2 : ℝ) ^ (10 * n) * ((1 : ℝ) / (2 : ℝ) ^ (5 * n)) = (2 : ℝ) ^ (5 * n) := by
      rw [one_div, ← div_eq_mul_inv, div_eq_iff hp5, ← pow_add,
        show 5 * n + 5 * n = 10 * n by ring]
    have h2 : (2 : ℝ) ^ (10 * n) * ((4 : ℝ) / (2 : ℝ) ^ (10 * n)) = 4 := by
      field_simp [hp10]
    rw [h1, h2]
  rw [← h10_lhs, h10_rhs] at hmul10
  have h5_gt_4 : (4 : ℝ) < (2 : ℝ) ^ (5 * n) := by
    have h5le : (2 : ℝ) ^ 5 ≤ (2 : ℝ) ^ (5 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at h5le
    linarith
  have h8_ge : (2 : ℝ) ^ (5 * n + 1) ≤ (2 : ℝ) ^ (8 * n - 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_succ] at h8_ge
  linarith

/-- **`PostBPP` communication lower bound**: for `1 ≤ n`, `20 * n ≤ m`, and `m ^ 2 < 2 ^ n`, any
`PostBPP` communication protocol solving `XOR-Missing-String(n, m)` with postselected error at
most `2 ^ (-5n)` requires communication cost `m / 2 < P.cost`. -/
theorem postbpp_xorMissingString_comm_lb {n m : ℕ} (hn : 1 ≤ n) (hm : 20 * n ≤ m)
    (hmn : m * m < 2 ^ n)
    (P : PostBPPCommProtocol (Fin m → BitString n) (Fin m → BitString n) (BitString n))
    (hsol : P.Solves (XorMissingStringSol n m) ((1 : ℝ) / (2 : ℝ) ^ (5 * n))) :
    m / 2 < P.cost := by
  obtain ⟨hlen_le, hamc_sol⟩ := postbpp_protocol_to_amc P (XorMissingStringSol n m) _ hsol
  have hlen_gt := amc_xorMissingString_size_lb hn hm hmn P.toAMC hamc_sol
  have hpow_lt : 2 ^ (m / 2) < 2 ^ P.cost := lt_of_lt_of_le hlen_gt hlen_le
  by_contra hle
  push Not at hle
  exact Nat.lt_irrefl _ (lt_of_lt_of_le hpow_lt (Nat.pow_le_pow_right (by decide) hle))

/-! ## 5. Pseudodeterministic Error Reduction and Constant-Error Lower Bound -/

/-- Canonical equivalence splitting a `BitString (t * r)` into `t` independent blocks of
`BitString r`. -/
def splitBitStringEquiv (t r : ℕ) : BitString (t * r) ≃ (Fin t → BitString r) where
  toFun R j k := R ⟨j.val * r + k.val, by
    have h1 : j.val + 1 ≤ t := j.isLt
    have h2 : j.val * r + r = (j.val + 1) * r := by ring
    have h3 : (j.val + 1) * r ≤ t * r := Nat.mul_le_mul_right r h1
    omega⟩
  invFun f idx :=
    if hr : 0 < r then
      f ⟨idx.val / r, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (mul_comm t r))⟩
        ⟨idx.val % r, Nat.mod_lt _ hr⟩
    else
      False.elim (by have := idx.isLt; simp [show r = 0 by omega] at this)
  left_inv R := by
    funext idx
    have hr : 0 < r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      have := idx.isLt
      simp [hr0] at this
    simp only [hr, ↓reduceDIte]
    congr 1
    ext
    dsimp only
    rw [mul_comm, Nat.div_add_mod]
  right_inv f := by
    funext j k
    have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
    simp only [hr, ↓reduceDIte]
    have hdiv : (j.val * r + k.val) / r = j.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt k.isLt, Nat.zero_add]
    have hmod : (j.val * r + k.val) % r = k.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
    congr 1
    · exact Fin.ext hdiv
    · exact Fin.ext hmod

/-- Strict-majority combiner on `t` optional outputs: aborts (`none`) if any run aborts; otherwise
returns the unique value appearing strictly more than `t / 2` times if one exists, else the first
output. -/
noncomputable def combineMajOpt {α : Type*} {t : ℕ} (outs : Fin t → Option α) : Option α := by
  classical
  exact if hok : ∀ j : Fin t, (outs j).isSome then
    let vals : Fin t → α := fun j ↦ (outs j).get (hok j)
    if hex : ∃ j : Fin t, t < 2 * (Finset.univ.filter fun i : Fin t ↦ vals i = vals j).card then
      some (vals (Classical.choose hex))
    else
      if ht : 0 < t then some (vals ⟨0, ht⟩) else none
  else none

/-- `combineMajOpt outs` succeeds iff every coordinate succeeds (for `t > 0`). -/
theorem combineMajOpt_ne_none_iff {α : Type*} {t : ℕ} (ht : 0 < t)
    (outs : Fin t → Option α) :
    combineMajOpt outs ≠ none ↔ ∀ j : Fin t, outs j ≠ none := by
  classical
  unfold combineMajOpt
  split_ifs with hok
  · dsimp only
    split_ifs
    · exact ⟨fun _ j ↦ Option.isSome_iff_ne_none.mp (hok j), fun _ ↦ Option.some_ne_none _⟩
    · exact ⟨fun _ j ↦ Option.isSome_iff_ne_none.mp (hok j), fun _ ↦ Option.some_ne_none _⟩
  · exact ⟨fun h ↦ (h rfl).elim,
      fun hall ↦ (hok fun j ↦ Option.isSome_iff_ne_none.mpr (hall j)).elim⟩

/-- If every coordinate succeeds and `some s` occurs strictly more than `t / 2` times, then
`combineMajOpt outs = some s`. -/
theorem combineMajOpt_eq_some_of_strictMaj {α : Type*} [DecidableEq α] {t : ℕ} (ht : 0 < t)
    (outs : Fin t → Option α) (s : α) (hok : ∀ j : Fin t, outs j ≠ none)
    (hmaj : t < 2 * (Finset.univ.filter fun j : Fin t ↦ outs j = some s).card) :
    combineMajOpt outs = some s := by
  classical
  have hsome : ∀ j : Fin t, (outs j).isSome := fun j ↦ Option.isSome_iff_ne_none.mpr (hok j)
  let vals : Fin t → α := fun j ↦ (outs j).get (hsome j)
  have hfilt_eq : (Finset.univ.filter fun j : Fin t ↦ vals j = s) =
      (Finset.univ.filter fun j : Fin t ↦ outs j = some s) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, vals]
    exact ⟨fun h ↦ by rw [← h, Option.some_get], fun h ↦ by simp [h]⟩
  have hpos : 0 < (Finset.univ.filter fun j : Fin t ↦ vals j = s).card := by
    rw [hfilt_eq]
    omega
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hpos
  have hj₀_eq : vals j₀ = s := (Finset.mem_filter.mp hj₀).2
  have hex : ∃ j : Fin t, t < 2 * (Finset.univ.filter fun i : Fin t ↦ vals i = vals j).card := by
    refine ⟨j₀, ?_⟩
    rw [hj₀_eq, hfilt_eq]
    exact hmaj
  unfold combineMajOpt
  split_ifs
  dsimp only
  split_ifs with h2
  · congr 1
    set j₁ := Classical.choose h2
    have hj₁ : t < 2 * (Finset.univ.filter fun i : Fin t ↦ vals i = vals j₁).card := by
      have hspec := Classical.choose_spec h2
      convert hspec using 2
      exact congrArg Finset.card (by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, vals, j₁])
    by_contra hne
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin t ↦ vals i = vals j₁)
        (Finset.univ.filter fun i : Fin t ↦ vals i = s) := by
      rw [Finset.disjoint_filter]
      intro i _ h1' h2'
      exact hne (h1'.symm.trans h2')
    have hunion_le :
        (Finset.univ.filter fun i : Fin t ↦ vals i = vals j₁).card +
          (Finset.univ.filter fun i : Fin t ↦ vals i = s).card ≤ t := by
      rw [← Finset.card_union_of_disjoint hdisj]
      calc
        ((Finset.univ.filter fun i : Fin t ↦ vals i = vals j₁) ∪
            (Finset.univ.filter fun i : Fin t ↦ vals i = s)).card
          ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_le_univ _
        _ = t := by simp
    rw [hfilt_eq] at hunion_le
    omega
  · exfalso
    apply h2
    rcases hex with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    convert hj using 2
    exact congrArg Finset.card (by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, vals])

/-- `t`-fold independent majority repetition of a `PostBPP` communication protocol `P`,
postselecting on all `t` runs succeeding. -/
@[expose]
noncomputable def PostBPPCommProtocol.repeatMaj {𝒳 𝒴 α : Type*}
    (P : PostBPPCommProtocol 𝒳 𝒴 α) (t : ℕ) : PostBPPCommProtocol 𝒳 𝒴 α where
  randBits := t * P.randBits
  commBits := t * P.commBits
  trees R := Protocol.runAll (fun j : Fin t ↦ P.trees (splitBitStringEquiv t P.randBits R j))
    combineMajOpt
  depth_le _ := Protocol.depth_runAll_le fun _ ↦ P.depth_le _

/-- Randomness bit-count of `P.repeatMaj t`. -/
@[simp]
theorem PostBPPCommProtocol.randBits_repeatMaj {𝒳 𝒴 α : Type*}
    (P : PostBPPCommProtocol 𝒳 𝒴 α) (t : ℕ) :
    (P.repeatMaj t).randBits = t * P.randBits := by
  rfl

/-- Communication bit-count of `P.repeatMaj t`. -/
@[simp]
theorem PostBPPCommProtocol.commBits_repeatMaj {𝒳 𝒴 α : Type*}
    (P : PostBPPCommProtocol 𝒳 𝒴 α) (t : ℕ) :
    (P.repeatMaj t).commBits = t * P.commBits := by
  rfl

/-- Execution formula for `P.repeatMaj t`. -/
theorem PostBPPCommProtocol.run_repeatMaj {𝒳 𝒴 α : Type*}
    (P : PostBPPCommProtocol 𝒳 𝒴 α) (t : ℕ) (R : BitString (t * P.randBits)) (X : 𝒳) (Y : 𝒴) :
    ((P.repeatMaj t).trees R).run X Y =
      combineMajOpt (fun j : Fin t ↦ (P.trees (splitBitStringEquiv t P.randBits R j)).run X Y) := by
  exact Protocol.run_runAll _ _ X Y

/-- Cost of `P.repeatMaj t` equals `t * P.cost`. -/
theorem PostBPPCommProtocol.cost_repeatMaj {𝒳 𝒴 α : Type*}
    (P : PostBPPCommProtocol 𝒳 𝒴 α) (t : ℕ) :
    (P.repeatMaj t).cost = t * P.cost := by
  unfold PostBPPCommProtocol.cost PostBPPCommProtocol.repeatMaj
  dsimp only
  ring

/-- **General Hoeffding amplification for `PostBPP` majority repetition**: if `P`
outputs a canonical value `s` with conditional probability `≥ p` (`1/2 < p`) given non-abort on
`(X, Y)`, then `P.repeatMaj t` (`t ≥ 1`) outputs `some s` with conditional error at most
`exp (-2 * t * (p - 1 / 2) ^ 2)` given non-abort. -/
theorem postbpp_amplify_canonical_ge {𝒳 𝒴 α : Type*} [DecidableEq α]
    (P : PostBPPCommProtocol 𝒳 𝒴 α) {t : ℕ} (ht : 0 < t) {p : ℝ} (hp : (1 : ℝ) / 2 < p)
    (X : 𝒳) (Y : 𝒴) (s : α)
    (hsurv : ∃ r : BitString P.randBits, (P.trees r).run X Y ≠ none)
    (hgood : p * ((Finset.univ.filter fun r : BitString P.randBits ↦
        (P.trees r).run X Y ≠ none).card : ℝ) ≤
      ((Finset.univ.filter fun r : BitString P.randBits ↦
        (P.trees r).run X Y = some s).card : ℝ)) :
    (∃ R : BitString (P.repeatMaj t).randBits, ((P.repeatMaj t).trees R).run X Y ≠ none) ∧
      (1 - Real.exp (-2 * (t : ℝ) * (p - 1 / 2) ^ 2)) *
        ((Finset.univ.filter fun R : BitString (P.repeatMaj t).randBits ↦
          ((P.repeatMaj t).trees R).run X Y ≠ none).card : ℝ) ≤
      ((Finset.univ.filter fun R : BitString (P.repeatMaj t).randBits ↦
        ((P.repeatMaj t).trees R).run X Y = some s).card : ℝ) := by
  let Surv₁ : Finset (BitString P.randBits) :=
    Finset.univ.filter fun r ↦ (P.trees r).run X Y ≠ none
  have hSurv₁_ne : Surv₁.Nonempty := by
    rcases hsurv with ⟨r₀, hr₀⟩
    exact ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀⟩⟩
  have : Nonempty Surv₁ := ⟨⟨hSurv₁_ne.choose, hSurv₁_ne.choose_spec⟩⟩
  let SurvT : Finset (BitString (t * P.randBits)) :=
    Finset.univ.filter fun R ↦ ((P.repeatMaj t).trees R).run X Y ≠ none
  let GoodT : Finset (BitString (t * P.randBits)) :=
    Finset.univ.filter fun R ↦ ((P.repeatMaj t).trees R).run X Y = some s
  let BadT : Finset (BitString (t * P.randBits)) :=
    SurvT.filter fun R ↦ ((P.repeatMaj t).trees R).run X Y ≠ some s
  have hSurvT_eq : ∀ R : BitString (t * P.randBits),
      R ∈ SurvT ↔ ∀ j : Fin t, splitBitStringEquiv t P.randBits R j ∈ Surv₁ := by
    intro R
    simp only [SurvT, Surv₁, Finset.mem_filter, Finset.mem_univ, true_and,
      PostBPPCommProtocol.run_repeatMaj]
    exact combineMajOpt_ne_none_iff ht _
  have hSurvT_card : SurvT.card = Surv₁.card ^ t := by
    have hbij : SurvT.card = Fintype.card (Fin t → Surv₁) := by
      refine Finset.card_bij
        (fun R hR j ↦ ⟨splitBitStringEquiv t P.randBits R j, (hSurvT_eq R).mp hR j⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro R₁ _ R₂ _ heq
        apply (splitBitStringEquiv t P.randBits).injective
        funext j
        exact congrArg Subtype.val (congrFun heq j)
      · intro ω _
        let R := (splitBitStringEquiv t P.randBits).symm fun j ↦ (ω j).1
        refine ⟨R, (hSurvT_eq R).mpr fun j ↦ by simp [R, (ω j).2], ?_⟩
        funext j
        apply Subtype.ext
        simp [R]
    rw [hbij, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  have hSurvT_pos : 0 < SurvT.card := by
    rw [hSurvT_card]
    exact Nat.pow_pos hSurv₁_ne.card_pos
  refine ⟨?_, ?_⟩
  · obtain ⟨R₀, hR₀⟩ := Finset.card_pos.mp hSurvT_pos
    exact ⟨R₀, (Finset.mem_filter.mp hR₀).2⟩
  · let score : Fin t → Surv₁ → ℝ := fun _ r ↦
      if (P.trees r.1).run X Y = some s then 1 else 0
    have hscore_Icc : ∀ (j : Fin t) (a : Surv₁),
        a ∈ (PMF.uniformOfFintype Surv₁).support → score j a ∈ Set.Icc (0 : ℝ) 1 := by
      intro j a _
      dsimp only [score]
      split_ifs <;> simp
    have hmean_ge :
        p * t ≤ ∑ j : Fin t, ∑ a : Surv₁, ((PMF.uniformOfFintype Surv₁) a).toReal * score j a := by
      have h1 : ∀ j : Fin t,
          p ≤ ∑ a : Surv₁, ((PMF.uniformOfFintype Surv₁) a).toReal * score j a := by
        intro j
        have hsum_eq : (∑ a : Surv₁, ((PMF.uniformOfFintype Surv₁) a).toReal * score j a) =
            ((Surv₁.filter fun r ↦ (P.trees r).run X Y = some s).card : ℝ) / (Surv₁.card : ℝ) := by
          have hite : (∑ a : Surv₁, ((PMF.uniformOfFintype Surv₁) a).toReal * score j a) =
              ∑ a : Surv₁, if (P.trees a.1).run X Y = some s then
                ((PMF.uniformOfFintype Surv₁) a).toReal else 0 := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            dsimp only [score]
            split_ifs <;> ring
          rw [hite]
          exact PMF.sum_subtype_uniformOfFintype_ite_toReal Surv₁
            (fun r ↦ (P.trees r).run X Y = some s)
        rw [hsum_eq]
        have hsub : (Surv₁.filter fun r ↦ (P.trees r).run X Y = some s) =
            (Finset.univ.filter fun r : BitString P.randBits ↦
              (P.trees r).run X Y = some s) := by
          ext r
          simp only [Surv₁, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
          intro hr
          rw [hr]
          simp
        rw [hsub]
        have hpos : (0 : ℝ) < (Surv₁.card : ℝ) := Nat.cast_pos.mpr hSurv₁_ne.card_pos
        rw [le_div_iff₀ hpos]
        exact hgood
      calc
        p * t = ∑ _j : Fin t, p := by simp [mul_comm]
        _ ≤ ∑ j : Fin t, ∑ a : Surv₁, ((PMF.uniformOfFintype Surv₁) a).toReal * score j a :=
          Finset.sum_le_sum fun j _ ↦ h1 j
    have hhoeff := PMF.pi_sum_le_mean_sub_card_mul
      (fun _ : Fin t ↦ PMF.uniformOfFintype Surv₁) score hscore_Icc
      (γ := p - 1 / 2) (by linarith)
    simp only [Fintype.card_fin] at hhoeff
    let BadΩ : Finset (Fin t → Surv₁) :=
      open scoped Classical in
      Finset.univ.filter fun ω ↦
        ∑ j : Fin t, score j (ω j) ≤
          (∑ j : Fin t, ∑ a : Surv₁, ((PMF.uniformOfFintype Surv₁) a).toReal * score j a) -
            (t : ℝ) * (p - 1 / 2)
    have hBadT_le_BadΩ : BadT.card ≤ BadΩ.card := by
      classical
      let mapBad : {R // R ∈ BadT} → {ω // ω ∈ BadΩ} := fun R ↦
        have hR_surv : R.1 ∈ SurvT := (Finset.mem_filter.mp R.2).1
        have hR_bad : ((P.repeatMaj t).trees R.1).run X Y ≠ some s := (Finset.mem_filter.mp R.2).2
        let ω : Fin t → Surv₁ := fun j ↦
          ⟨splitBitStringEquiv t P.randBits R.1 j, (hSurvT_eq R.1).mp hR_surv j⟩
        have hω_mem : ω ∈ BadΩ := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hok : ∀ j : Fin t, (P.trees (ω j).1).run X Y ≠ none :=
            fun j ↦ (Finset.mem_filter.mp (ω j).2).2
          have hnotmaj : ¬(t < 2 * (Finset.univ.filter fun j : Fin t ↦
              (P.trees (ω j).1).run X Y = some s).card) := by
            intro hmaj
            apply hR_bad
            rw [PostBPPCommProtocol.run_repeatMaj]
            exact combineMajOpt_eq_some_of_strictMaj ht _ s hok hmaj
          have hsum_eq : ∑ j : Fin t, score j (ω j) =
              ((Finset.univ.filter fun j : Fin t ↦
                (P.trees (ω j).1).run X Y = some s).card : ℝ) := by
            simp [score, Finset.sum_boole]
          have hle_half : ∑ j : Fin t, score j (ω j) ≤ (t : ℝ) / 2 := by
            rw [hsum_eq]
            have hnat : 2 * (Finset.univ.filter fun j : Fin t ↦
                (P.trees (ω j).1).run X Y = some s).card ≤ t := by omega
            have hreal : (2 : ℝ) * ((Finset.univ.filter fun j : Fin t ↦
                (P.trees (ω j).1).run X Y = some s).card : ℝ) ≤ (t : ℝ) := by
              exact_mod_cast hnat
            linarith
          linarith
        ⟨ω, hω_mem⟩
      have hmap_inj : Function.Injective mapBad := by
        intro R₁ R₂ heq
        apply Subtype.ext
        apply (splitBitStringEquiv t P.randBits).injective
        funext j
        exact congrArg Subtype.val (congrFun (congrArg Subtype.val heq) j)
      calc
        BadT.card = Fintype.card {R // R ∈ BadT} := (Fintype.card_coe BadT).symm
        _ ≤ Fintype.card {ω // ω ∈ BadΩ} := Fintype.card_le_of_injective mapBad hmap_inj
        _ = BadΩ.card := Fintype.card_coe BadΩ
    have hBadΩ_bound :
        (BadΩ.card : ℝ) ≤ (SurvT.card : ℝ) * Real.exp (-2 * (t : ℝ) * (p - 1 / 2) ^ 2) := by
      classical
      have hcnt := PMF.card_filter_pi_le_of_toOuterMeasure_le (ι := Fin t) (β := Surv₁)
        (fun ω ↦ ∑ j : Fin t, score j (ω j) ≤
          (∑ j : Fin t, ∑ a : Surv₁, ((PMF.uniformOfFintype Surv₁) a).toReal * score j a) -
            (t : ℝ) * (p - 1 / 2))
        hhoeff
      simpa only [BadΩ, hSurvT_card, Fintype.card_coe, Fintype.card_fin, Nat.cast_pow] using hcnt
    have hGoodT_eq : GoodT = SurvT.filter fun R ↦ ((P.repeatMaj t).trees R).run X Y = some s := by
      ext R
      constructor
      · intro h
        have hs : ((P.repeatMaj t).trees R).run X Y = some s := (Finset.mem_filter.mp h).2
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hs]⟩, hs⟩
      · intro h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩
    have hpart : GoodT.card + BadT.card = SurvT.card := by
      rw [hGoodT_eq]
      exact Finset.card_filter_add_card_filter_not _
    have hBadT_bound :
        (BadT.card : ℝ) ≤ (SurvT.card : ℝ) * Real.exp (-2 * (t : ℝ) * (p - 1 / 2) ^ 2) :=
      le_trans (Nat.cast_le.mpr hBadT_le_BadΩ) hBadΩ_bound
    have hpartR : (GoodT.card : ℝ) + (BadT.card : ℝ) = (SurvT.card : ℝ) := by
      exact_mod_cast hpart
    change (1 - Real.exp (-2 * (t : ℝ) * (p - 1 / 2) ^ 2)) * (SurvT.card : ℝ) ≤ (GoodT.card : ℝ)
    linarith

/-- **Canonical-output Hoeffding amplification for `PostBPP` majority repetition**: if `P` outputs a
canonical value `s` with conditional probability `≥ 2/3` given non-abort on `(X, Y)`, then
`P.repeatMaj t` (`t ≥ 1`) outputs `some s` with conditional error at most `exp (-t / 18)` given
non-abort. -/
theorem postbpp_amplify_canonical {𝒳 𝒴 α : Type*} [DecidableEq α]
    (P : PostBPPCommProtocol 𝒳 𝒴 α) {t : ℕ} (ht : 0 < t) (X : 𝒳) (Y : 𝒴) (s : α)
    (hsurv : ∃ r : BitString P.randBits, (P.trees r).run X Y ≠ none)
    (hgood : (2 / 3 : ℝ) * ((Finset.univ.filter fun r : BitString P.randBits ↦
        (P.trees r).run X Y ≠ none).card : ℝ) ≤
      ((Finset.univ.filter fun r : BitString P.randBits ↦
        (P.trees r).run X Y = some s).card : ℝ)) :
    (∃ R : BitString (P.repeatMaj t).randBits, ((P.repeatMaj t).trees R).run X Y ≠ none) ∧
      (1 - Real.exp (-(t : ℝ) / 18)) *
        ((Finset.univ.filter fun R : BitString (P.repeatMaj t).randBits ↦
          ((P.repeatMaj t).trees R).run X Y ≠ none).card : ℝ) ≤
      ((Finset.univ.filter fun R : BitString (P.repeatMaj t).randBits ↦
        ((P.repeatMaj t).trees R).run X Y = some s).card : ℝ) := by
  have h := postbpp_amplify_canonical_ge P ht (p := 2 / 3) (by norm_num) X Y s hsurv hgood
  have hexp : -2 * (t : ℝ) * ((2 : ℝ) / 3 - 1 / 2) ^ 2 = -(t : ℝ) / 18 := by ring
  rwa [hexp] at h

/-- **Pseudodeterministic error reduction (`pseudo_det_error_reduction`)**: repeating a `PostBPP`
protocol with error `≤ 1/3` `65 * n` times lowers the error to `≤ 2 ^ (-5n)` at cost
`65 * n * P.cost`. -/
theorem pseudo_det_error_reduction {𝒳 𝒴 α : Type*} {n : ℕ} (hn : 1 ≤ n)
    (P : PostBPPCommProtocol 𝒳 𝒴 α) (Sol : 𝒳 → 𝒴 → α → Prop)
    (hpd : P.IsPseudodeterministic Sol (1 / 3)) :
    (P.repeatMaj (65 * n)).Solves Sol ((1 : ℝ) / (2 : ℝ) ^ (5 * n)) := by
  classical
  have ht : 0 < 65 * n := by omega
  have hexp_le : Real.exp (-(65 * n : ℝ) / 18) ≤ (1 : ℝ) / (2 : ℝ) ^ (5 * n) := by
    have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hn_pos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have harg : -(65 * n : ℝ) / 18 ≤ -(5 * n : ℝ) * Real.log 2 := by nlinarith
    calc
      Real.exp (-(65 * n : ℝ) / 18) ≤ Real.exp (-(5 * n : ℝ) * Real.log 2) :=
        Real.exp_le_exp.mpr harg
      _ = (Real.exp ((5 * n : ℝ) * Real.log 2))⁻¹ := by
        rw [show -(5 * n : ℝ) * Real.log 2 = -((5 * n : ℝ) * Real.log 2) by ring, Real.exp_neg]
      _ = ((Real.exp (Real.log 2)) ^ (5 * n))⁻¹ := by
        rw [← Real.exp_nat_mul]
        congr 2
        push_cast
        ring
      _ = (1 : ℝ) / (2 : ℝ) ^ (5 * n) := by
        rw [Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  rw [PostBPPCommProtocol.solves_iff]
  rw [PostBPPCommProtocol.isPseudodeterministic_iff] at hpd
  intro X Y
  obtain ⟨s, hsSol, hsurv, hgood⟩ := hpd X Y
  have hgood' : (2 / 3 : ℝ) * ((Finset.univ.filter fun r : BitString P.randBits ↦
      (P.trees r).run X Y ≠ none).card : ℝ) ≤
      ((Finset.univ.filter fun r : BitString P.randBits ↦
        (P.trees r).run X Y = some s).card : ℝ) := by
    have h13 : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
    rw [h13] at hgood
    convert hgood using 2
  obtain ⟨hsurvT, hamp⟩ := postbpp_amplify_canonical P ht X Y s hsurv hgood'
  refine ⟨hsurvT, ?_⟩
  have hsub : (Finset.univ.filter fun R : BitString (P.repeatMaj (65 * n)).randBits ↦
      ((P.repeatMaj (65 * n)).trees R).run X Y = some s).card ≤
      (Finset.univ.filter fun R : BitString (P.repeatMaj (65 * n)).randBits ↦
        match ((P.repeatMaj (65 * n)).trees R).run X Y with
        | some s' => Sol X Y s'
        | none => False).card := by
    refine Finset.card_le_card fun R hR ↦ ?_
    rw [Finset.mem_filter] at hR ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hR.2]
    exact hsSol
  have hsubR : ((Finset.univ.filter fun R : BitString (P.repeatMaj (65 * n)).randBits ↦
      ((P.repeatMaj (65 * n)).trees R).run X Y = some s).card : ℝ) ≤
      ((Finset.univ.filter fun R : BitString (P.repeatMaj (65 * n)).randBits ↦
        match ((P.repeatMaj (65 * n)).trees R).run X Y with
        | some s' => Sol X Y s'
        | none => False).card : ℝ) := Nat.cast_le.mpr hsub
  have hsurv_nn : (0 : ℝ) ≤
      ((Finset.univ.filter fun R : BitString (P.repeatMaj (65 * n)).randBits ↦
        ((P.repeatMaj (65 * n)).trees R).run X Y ≠ none).card : ℝ) := Nat.cast_nonneg _
  have h1 : ((1 : ℝ) - (1 : ℝ) / (2 : ℝ) ^ (5 * n)) *
      ((Finset.univ.filter fun R : BitString (P.repeatMaj (65 * n)).randBits ↦
        ((P.repeatMaj (65 * n)).trees R).run X Y ≠ none).card : ℝ) ≤
      ((1 : ℝ) - Real.exp (-(65 * n : ℝ) / 18)) *
      ((Finset.univ.filter fun R : BitString (P.repeatMaj (65 * n)).randBits ↦
        ((P.repeatMaj (65 * n)).trees R).run X Y ≠ none).card : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hsurv_nn
  have hcast : ((65 * n : ℕ) : ℝ) = 65 * (n : ℝ) := by push_cast; ring
  rw [hcast] at hamp
  have hcomb : ((1 : ℝ) - (1 : ℝ) / (2 : ℝ) ^ (5 * n)) *
      ((Finset.univ.filter fun R : BitString (P.repeatMaj (65 * n)).randBits ↦
        ((P.repeatMaj (65 * n)).trees R).run X Y ≠ none).card : ℝ) ≤
      ((Finset.univ.filter fun R : BitString (P.repeatMaj (65 * n)).randBits ↦
        match ((P.repeatMaj (65 * n)).trees R).run X Y with
        | some s' => Sol X Y s'
        | none => False).card : ℝ) :=
    le_trans h1 (le_trans hamp hsubR)
  refine le_trans (le_of_eq ?_) (le_trans hcomb (le_of_eq ?_))
  · exact congrArg₂ (· * ·) (by norm_num)
      (congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card
        (Finset.ext fun R ↦ by simp only [Finset.mem_filter])))
  · exact congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card
      (Finset.ext fun R ↦ by simp only [Finset.mem_filter]; exact Iff.rfl))

/-- **Constant-error pseudodeterministic `PostBPP` lower bound**: any pseudodeterministic `PostBPP`
communication protocol solving `XOR-Missing-String(n, m)` with error `≤ 1/3` (for `1 ≤ n`,
`20 * n ≤ m`, `m ^ 2 < 2 ^ n`) satisfies `m / 2 < 65 * n * P.cost`. -/
theorem postbpp_pseudodet_xorMissingString_comm_lb {n m : ℕ} (hn : 1 ≤ n) (hm : 20 * n ≤ m)
    (hmn : m * m < 2 ^ n)
    (P : PostBPPCommProtocol (Fin m → BitString n) (Fin m → BitString n) (BitString n))
    (hpd : P.IsPseudodeterministic (XorMissingStringSol n m) (1 / 3)) :
    m / 2 < 65 * n * P.cost := by
  have hsol := pseudo_det_error_reduction hn P (XorMissingStringSol n m) hpd
  have hlb := postbpp_xorMissingString_comm_lb hn hm hmn (P.repeatMaj (65 * n)) hsol
  rwa [PostBPPCommProtocol.cost_repeatMaj] at hlb

/-! ## 6. List-Solving `XOR-Missing-String` in `PostBPP` -/

/-- Valid solutions for the `k`-list version of `XOR-Missing-String(n, m)`: a tuple of `k` strings
containing at least one valid solution. -/
def XorMissingStringListSol (n m k : ℕ) (X Y : Fin m → BitString n)
    (L : Fin k → BitString n) : Prop :=
  ∃ i : Fin k, XorMissingStringSol n m X Y (L i)

/-- Unfolding characterization of `XorMissingStringListSol`. -/
theorem xorMissingStringListSol_iff {n m k : ℕ} {X Y : Fin m → BitString n}
    {L : Fin k → BitString n} :
    XorMissingStringListSol n m k X Y L ↔ ∃ i : Fin k, XorMissingStringSol n m X Y (L i) := by
  rfl

/-- **List-solving AMC size lower bound**: for `3 ≤ n`, `1 ≤ k`, `20 * n * k ≤ m`,
any Approximate Majority Cover solving `XorMissingStringListSol n m k` with error `≤ 2 ^ (-5nk)`
has size strictly greater than `2 ^ (m / 2)`. -/
theorem amc_xorMissingString_list_size_lb {n m k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hm : 20 * n * k ≤ m)
    (amc : AMC (Fin m → BitString n) (Fin m → BitString n) (Fin k → BitString n))
    (hsol : AMCSolves (XorMissingStringListSol n m k) ((1 : ℝ) / (2 : ℝ) ^ (5 * n * k)) amc) :
    2 ^ (m / 2) < amc.length := by
  classical
  rw [amcSolves_iff] at hsol
  let 𝒳 := Fin m → BitString n
  have hn1 : 1 ≤ n := by omega
  have hm1 : 1 ≤ m := by nlinarith
  let S_nat : ℕ := (amc.map fun rs ↦ rs.1.card).sum
  have hS_eq : (∑ p : 𝒳 × 𝒳,
      (amc.filter fun rs ↦ decide (rs.1.Mem p) && true).length) = S_nat := by
    have hdc := amc_double_count_bool amc (fun _ _ _ ↦ true)
    simpa [S_nat, CombRect.card_eq, Finset.card_product] using hdc
  have hcard_univ : Fintype.card (𝒳 × 𝒳) = 2 ^ (2 * n * m) := by
    have h1 : Fintype.card 𝒳 = 2 ^ (n * m) := by simp [𝒳, BitString, Nat.pow_mul]
    rw [Fintype.card_prod, h1, ← Nat.pow_add]
    congr 1
    ring
  have hS_lb : 2 ^ (2 * n * m) ≤ S_nat := by
    rw [← hcard_univ, ← hS_eq]
    calc
      Fintype.card (𝒳 × 𝒳) = ∑ _p : 𝒳 × 𝒳, 1 := by simp
      _ ≤ ∑ p : 𝒳 × 𝒳, (amc.filter fun rs ↦ decide (rs.1.Mem p) && true).length := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        have h1 := (hsol p.1 p.2).1
        refine le_of_le_of_eq (Nat.succ_le_of_lt h1) ?_
        exact congrArg List.length (List.filter_congr fun rs _ ↦ by simp)
  have hS_pos : (0 : ℝ) < (S_nat : ℝ) := by
    have h1 : 0 < 2 ^ (2 * n * m) := Nat.pos_of_ne_zero (by positivity)
    exact Nat.cast_pos.mpr (lt_of_lt_of_le h1 hS_lb)
  let rectCorr (rs : CombRect 𝒳 𝒳 × (Fin k → BitString n)) : ℕ :=
    ((rs.1.fstSet ×ˢ rs.1.sndSet).filter fun p ↦
      XorMissingStringListSol n m k p.1 p.2 rs.2).card
  let C_corr : ℕ := (amc.map rectCorr).sum
  have hC_lb : (1 - (1 : ℝ) / (2 : ℝ) ^ (5 * n * k)) * (S_nat : ℝ) ≤ (C_corr : ℝ) := by
    have hdc := amc_double_count_bool amc
      (fun X Y L ↦ decide (XorMissingStringListSol n m k X Y L))
    have hdc' : (∑ p : 𝒳 × 𝒳,
        (amc.filter fun rs ↦
          decide (rs.1.Mem p) && decide (XorMissingStringListSol n m k p.1 p.2 rs.2)).length) =
        C_corr := by
      simpa [C_corr, rectCorr] using hdc
    have hsum_ge :
        ∑ p : 𝒳 × 𝒳, (1 - (1 : ℝ) / (2 : ℝ) ^ (5 * n * k)) *
            ((amc.filter fun rs ↦ decide (rs.1.Mem p) && true).length : ℝ) ≤
          ∑ p : 𝒳 × 𝒳,
            ((amc.filter fun rs ↦
              decide (rs.1.Mem p) &&
                decide (XorMissingStringListSol n m k p.1 p.2 rs.2)).length : ℝ) := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      have h2 := (hsol p.1 p.2).2
      refine le_of_le_of_eq (le_of_eq_of_le ?_ h2) ?_
      · congr 2
        exact congrArg List.length (List.filter_congr fun rs _ ↦ by simp)
      · congr 1
        exact congrArg List.length (List.filter_congr fun rs _ ↦ by simp [Bool.decide_and])
    rw [← Finset.mul_sum, ← Nat.cast_sum, hS_eq, ← Nat.cast_sum, hdc'] at hsum_ge
    exact hsum_ge
  let E : ℕ := (2 * n + 2) * k
  have hE_le : E ≤ 3 * n * k := by
    dsimp [E]
    nlinarith
  have hrect_ub : ∀ rs ∈ amc,
      (rectCorr rs : ℝ) ≤
        (1 - (1 : ℝ) / (2 : ℝ) ^ E) * (rs.1.card : ℝ) +
          ((4 : ℝ) * (2 : ℝ) ^ E / (2 : ℝ) ^ m) * (S_nat : ℝ) := by
    intro rs _
    by_cases hlarge : 4 * 2 ^ (2 * n * m + E) ≤ 2 ^ m * rs.1.card
    · have hlen_cands : (List.ofFn rs.2).length = k := List.length_ofFn
      have hlarge' :
          4 * 2 ^ (2 * n * m + (2 * n + 2) * (List.ofFn rs.2).length) ≤
            2 ^ m * (rs.1.fstSet.card * rs.1.sndSet.card) := by
        simpa [E, hlen_cands, CombRect.card_eq] using hlarge
      obtain ⟨X', hX', Y', hY', hsub_card, hbad⟩ :=
        xorMissingString_rect_list_nonSolution hn1 hm1 (List.ofFn rs.2)
          rs.1.fstSet rs.1.sndSet hlarge'
      rw [hlen_cands] at hsub_card
      have hdisj_card : rectCorr rs + X'.card * Y'.card ≤ rs.1.card := by
        have hsub1 : X' ×ˢ Y' ⊆ (rs.1.fstSet ×ˢ rs.1.sndSet).filter
            (fun p ↦ ¬XorMissingStringListSol n m k p.1 p.2 rs.2) := by
          intro ⟨X, Y⟩ hXY
          rcases Finset.mem_product.mp hXY with ⟨hX, hY⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hX' hX, hY' hY⟩, ?_⟩
          rintro ⟨i, hi⟩
          exact hbad (rs.2 i) (List.mem_ofFn.mpr ⟨i, rfl⟩) X hX Y hY hi
        have hc1 := Finset.card_le_card hsub1
        rw [Finset.card_product] at hc1
        have hpart := Finset.card_filter_add_card_filter_not
          (s := rs.1.fstSet ×ˢ rs.1.sndSet)
          (p := fun p ↦ XorMissingStringListSol n m k p.1 p.2 rs.2)
        have hprod_c : (rs.1.fstSet ×ˢ rs.1.sndSet).card = rs.1.card := by
          rw [Finset.card_product, CombRect.card_eq]
        change ((rs.1.fstSet ×ˢ rs.1.sndSet).filter
          fun p ↦ XorMissingStringListSol n m k p.1 p.2 rs.2).card + X'.card * Y'.card ≤ rs.1.card
        omega
      have hmul_nat : 2 ^ E * rectCorr rs + rs.1.card ≤ 2 ^ E * rs.1.card := by
        have hmul1 : 2 ^ E * rectCorr rs + 2 ^ E * (X'.card * Y'.card) ≤ 2 ^ E * rs.1.card := by
          rw [← Nat.mul_add]
          exact Nat.mul_le_mul_left _ hdisj_card
        have hsub_card' : rs.1.card ≤ 2 ^ E * (X'.card * Y'.card) := by
          simpa [CombRect.card_eq] using hsub_card
        omega
      have hreal1 : (rectCorr rs : ℝ) ≤ (1 - (1 : ℝ) / (2 : ℝ) ^ E) * (rs.1.card : ℝ) := by
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ E := by positivity
        have hcast : ((2 ^ E * rectCorr rs + rs.1.card : ℕ) : ℝ) ≤
            ((2 ^ E * rs.1.card : ℕ) : ℝ) := Nat.cast_le.mpr hmul_nat
        push_cast at hcast
        have hmul_le : (2 : ℝ) ^ E * (rectCorr rs : ℝ) ≤
            ((2 : ℝ) ^ E - 1) * (rs.1.card : ℝ) := by linarith
        calc
          (rectCorr rs : ℝ) = ((2 : ℝ) ^ E)⁻¹ * ((2 : ℝ) ^ E * (rectCorr rs : ℝ)) := by
            field_simp [ne_of_gt hpow_pos]
          _ ≤ ((2 : ℝ) ^ E)⁻¹ * (((2 : ℝ) ^ E - 1) * (rs.1.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul_le (by positivity)
          _ = (1 - (1 : ℝ) / (2 : ℝ) ^ E) * (rs.1.card : ℝ) := by
            field_simp [ne_of_gt hpow_pos]
      have hnonneg2 : (0 : ℝ) ≤ ((4 : ℝ) * (2 : ℝ) ^ E / (2 : ℝ) ^ m) * (S_nat : ℝ) := by
        positivity
      linarith
    · push Not at hlarge
      have hrc_le : rectCorr rs ≤ rs.1.card := by
        calc
          rectCorr rs ≤ (rs.1.fstSet ×ˢ rs.1.sndSet).card := Finset.card_filter_le _ _
          _ = rs.1.card := by rw [Finset.card_product, CombRect.card_eq]
      have hsmall_nat : 2 ^ m * rectCorr rs ≤ 4 * 2 ^ E * S_nat := by
        calc
          2 ^ m * rectCorr rs ≤ 2 ^ m * rs.1.card := Nat.mul_le_mul_left _ hrc_le
          _ ≤ 4 * 2 ^ (2 * n * m + E) := le_of_lt hlarge
          _ = 4 * 2 ^ E * 2 ^ (2 * n * m) := by rw [Nat.pow_add]; ring
          _ ≤ 4 * 2 ^ E * S_nat := Nat.mul_le_mul_left _ hS_lb
      have hsmall_real : (rectCorr rs : ℝ) ≤
          ((4 : ℝ) * (2 : ℝ) ^ E / (2 : ℝ) ^ m) * (S_nat : ℝ) := by
        have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        have hcast : ((2 ^ m * rectCorr rs : ℕ) : ℝ) ≤ ((4 * 2 ^ E * S_nat : ℕ) : ℝ) :=
          Nat.cast_le.mpr hsmall_nat
        push_cast at hcast
        calc
          (rectCorr rs : ℝ) = ((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m * (rectCorr rs : ℝ)) := by
            field_simp [ne_of_gt h2m_pos]
          _ ≤ ((2 : ℝ) ^ m)⁻¹ * (4 * (2 : ℝ) ^ E * (S_nat : ℝ)) :=
            mul_le_mul_of_nonneg_left hcast (by positivity)
          _ = ((4 : ℝ) * (2 : ℝ) ^ E / (2 : ℝ) ^ m) * (S_nat : ℝ) := by ring
      have h1_ge : (0 : ℝ) ≤ (1 - (1 : ℝ) / (2 : ℝ) ^ E) * (rs.1.card : ℝ) := by
        have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ E := one_le_pow₀ (by norm_num)
        have hle1 : (1 : ℝ) / (2 : ℝ) ^ E ≤ 1 := div_le_one_of_le₀ hge1 (by positivity)
        exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
      linarith
  have hsum_ub :
      (C_corr : ℝ) ≤
        (1 - (1 : ℝ) / (2 : ℝ) ^ E) * (S_nat : ℝ) +
          (amc.length : ℝ) * (((4 : ℝ) * (2 : ℝ) ^ E / (2 : ℝ) ^ m) * (S_nat : ℝ)) := by
    have hlist : ∀ l : AMC 𝒳 𝒳 (Fin k → BitString n),
        (∀ rs ∈ l, (rectCorr rs : ℝ) ≤
          (1 - (1 : ℝ) / (2 : ℝ) ^ E) * (rs.1.card : ℝ) +
            ((4 : ℝ) * (2 : ℝ) ^ E / (2 : ℝ) ^ m) * (S_nat : ℝ)) →
        (((l.map rectCorr).sum : ℕ) : ℝ) ≤
          (1 - (1 : ℝ) / (2 : ℝ) ^ E) * (((l.map fun rs ↦ rs.1.card).sum : ℕ) : ℝ) +
            (l.length : ℝ) * (((4 : ℝ) * (2 : ℝ) ^ E / (2 : ℝ) ^ m) * (S_nat : ℝ)) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons hd tl ih =>
        intro hl
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add]
        have hhd := hl hd List.mem_cons_self
        have htl := ih fun x hx ↦ hl x (List.mem_cons_of_mem hd hx)
        linarith
    exact hlist amc hrect_ub
  by_contra hlen_le
  push Not at hlen_le
  have hlen_real : (amc.length : ℝ) ≤ (2 : ℝ) ^ (m / 2) := by exact_mod_cast hlen_le
  have hm_half : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
  have hexp_split : m / 2 + 7 * n * k + E ≤ m := by nlinarith
  have hpow_split : (2 : ℝ) ^ (m / 2) * (2 : ℝ) ^ E * (2 : ℝ) ^ (7 * n * k) ≤ (2 : ℝ) ^ m := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hfrac_le :
      (amc.length : ℝ) * ((4 : ℝ) * (2 : ℝ) ^ E / (2 : ℝ) ^ m) ≤
        (4 : ℝ) / (2 : ℝ) ^ (7 * n * k) := by
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have h27_pos : (0 : ℝ) < (2 : ℝ) ^ (7 * n * k) := by positivity
    rw [show (amc.length : ℝ) * ((4 : ℝ) * (2 : ℝ) ^ E / (2 : ℝ) ^ m) =
      (4 * (amc.length : ℝ) * (2 : ℝ) ^ E) / (2 : ℝ) ^ m by ring]
    rw [div_le_div_iff₀ h2m_pos h27_pos]
    have h1 : (amc.length : ℝ) * (2 : ℝ) ^ E * (2 : ℝ) ^ (7 * n * k) ≤
        (2 : ℝ) ^ (m / 2) * (2 : ℝ) ^ E * (2 : ℝ) ^ (7 * n * k) := by
      gcongr
    linarith
  have hcomb :
      (1 - (1 : ℝ) / (2 : ℝ) ^ (5 * n * k)) * (S_nat : ℝ) ≤
        (1 - (1 : ℝ) / (2 : ℝ) ^ E + (4 : ℝ) / (2 : ℝ) ^ (7 * n * k)) * (S_nat : ℝ) := by
    have hmul_S : (amc.length : ℝ) * (((4 : ℝ) * (2 : ℝ) ^ E / (2 : ℝ) ^ m) * (S_nat : ℝ)) ≤
        ((4 : ℝ) / (2 : ℝ) ^ (7 * n * k)) * (S_nat : ℝ) := by
      calc
        (amc.length : ℝ) * (((4 : ℝ) * (2 : ℝ) ^ E / (2 : ℝ) ^ m) * (S_nat : ℝ)) =
          ((amc.length : ℝ) * ((4 : ℝ) * (2 : ℝ) ^ E / (2 : ℝ) ^ m)) * (S_nat : ℝ) := by ring
        _ ≤ ((4 : ℝ) / (2 : ℝ) ^ (7 * n * k)) * (S_nat : ℝ) :=
          mul_le_mul_of_nonneg_right hfrac_le (le_of_lt hS_pos)
    linarith
  have hcoeff_le := le_of_mul_le_mul_right hcomb hS_pos
  have hgap : (1 : ℝ) / (2 : ℝ) ^ E ≤
      (1 : ℝ) / (2 : ℝ) ^ (5 * n * k) + (4 : ℝ) / (2 : ℝ) ^ (7 * n * k) := by linarith
  have hE_gap : (1 : ℝ) / (2 : ℝ) ^ (3 * n * k) ≤ (1 : ℝ) / (2 : ℝ) ^ E := by
    gcongr
    norm_num
  have hgap3 : (1 : ℝ) / (2 : ℝ) ^ (3 * n * k) ≤
      (1 : ℝ) / (2 : ℝ) ^ (5 * n * k) + (4 : ℝ) / (2 : ℝ) ^ (7 * n * k) :=
    le_trans hE_gap hgap
  have hmul7 := mul_le_mul_of_nonneg_left hgap3 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (7 * n * k))
  have h7_lhs : (2 : ℝ) ^ (7 * n * k) * ((1 : ℝ) / (2 : ℝ) ^ (3 * n * k)) =
      (2 : ℝ) ^ (4 * n * k) := by
    have hp : (2 : ℝ) ^ (3 * n * k) ≠ 0 := by positivity
    rw [one_div, ← div_eq_mul_inv, div_eq_iff hp, ← pow_add,
      show 4 * n * k + 3 * n * k = 7 * n * k by ring]
  have h7_rhs :
      (2 : ℝ) ^ (7 * n * k) * ((1 : ℝ) / (2 : ℝ) ^ (5 * n * k) + (4 : ℝ) / (2 : ℝ) ^ (7 * n * k)) =
      (2 : ℝ) ^ (2 * n * k) + 4 := by
    have hp5 : (2 : ℝ) ^ (5 * n * k) ≠ 0 := by positivity
    have hp7 : (2 : ℝ) ^ (7 * n * k) ≠ 0 := by positivity
    rw [mul_add]
    have h1 : (2 : ℝ) ^ (7 * n * k) * ((1 : ℝ) / (2 : ℝ) ^ (5 * n * k)) =
        (2 : ℝ) ^ (2 * n * k) := by
      rw [one_div, ← div_eq_mul_inv, div_eq_iff hp5, ← pow_add,
        show 2 * n * k + 5 * n * k = 7 * n * k by ring]
    have h2 : (2 : ℝ) ^ (7 * n * k) * ((4 : ℝ) / (2 : ℝ) ^ (7 * n * k)) = 4 := by
      field_simp [hp7]
    rw [h1, h2]
  rw [h7_lhs, h7_rhs] at hmul7
  have hnk : 3 ≤ n * k := by nlinarith
  have h4_lt : (4 : ℝ) < (2 : ℝ) ^ (2 * n * k) := by
    have hle : (2 : ℝ) ^ 6 ≤ (2 : ℝ) ^ (2 * n * k) :=
      pow_le_pow_right₀ (by norm_num) (by nlinarith)
    norm_num at hle
    linarith
  have h4_ge : (2 : ℝ) ^ (2 * n * k + 1) ≤ (2 : ℝ) ^ (4 * n * k) :=
    pow_le_pow_right₀ (by norm_num) (by nlinarith)
  rw [pow_succ] at h4_ge
  linarith

/-- **List-solving `PostBPP` lower bound**: for `1 ≤ n`, `1 ≤ k`, `20 * n * k ≤ m`, and
`m ^ 2 < 2 ^ n`, any `PostBPP` `k`-list-solver for `XOR-Missing-String(n, m)` with postselected
error `≤ 2 ^ (-5nk)` requires communication cost `m / 2 < P.cost`. -/
theorem postbpp_xorMissingString_list_comm_lb {n m k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hm : 20 * n * k ≤ m) (hmn : m * m < 2 ^ n)
    (P : PostBPPCommProtocol (Fin m → BitString n) (Fin m → BitString n) (Fin k → BitString n))
    (hsol : P.Solves (XorMissingStringListSol n m k) ((1 : ℝ) / (2 : ℝ) ^ (5 * n * k))) :
    m / 2 < P.cost := by
  have hn3 : 3 ≤ n := by
    by_contra hlt
    push Not at hlt
    have hm20 : 20 ≤ m := by nlinarith
    have h2n : 2 ^ n ≤ 4 := by
      have : n ≤ 2 := by omega
      exact le_trans (Nat.pow_le_pow_right (by decide) this) (by decide)
    nlinarith
  obtain ⟨hlen_le, hamc_sol⟩ := postbpp_protocol_to_amc P (XorMissingStringListSol n m k) _ hsol
  have hlen_gt := amc_xorMissingString_list_size_lb hn3 hk hm P.toAMC hamc_sol
  have hpow_lt : 2 ^ (m / 2) < 2 ^ P.cost := lt_of_lt_of_le hlen_gt hlen_le
  by_contra hle
  push Not at hle
  exact Nat.lt_irrefl _ (lt_of_lt_of_le hpow_lt (Nat.pow_le_pow_right (by decide) hle))


end CslibFrontier.Computability.Communication
