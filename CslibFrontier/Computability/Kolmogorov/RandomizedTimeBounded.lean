module


public import CslibFrontier.Computability.Kolmogorov.TimeBounded
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Probability.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Correct
import CslibFrontier.Computability.Probabilistic.PPT.Clock
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Polynomial
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Cslib.Foundations.Data.Polynomial.Monotone
import Mathlib.Data.ENat.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Randomized Time-Bounded Kolmogorov Complexity (`rK_δ^t`)

This module defines randomized time-bounded Kolmogorov complexity $rK_\delta^t(x)$ on top of
`Turing.MultiTapeTM.Universal` using a separator-delimited random tape on the universal machine's
input tape: a binary program `p` is parsed into its machine description `decodeDesc (unframe p)`
and argument `dropFrame p`, and executed on `(dropFrame p).map eBit ++ [2] ++ r.map eBit` for `t`
steps of the described machine.

Because `eBit false = 0` and `eBit true = 1`, the symbol `2` cleanly separates the unframed program
argument `dropFrame p` from the random tape `r` with zero length blowup on `p` and zero step
overhead for deterministic machines.

## Main definitions

* `randUniversalTMRunFor`: clocked evaluation of a binary program `p` with random tape `r` for `t`
  steps.
* `randSuccessProb`: the fraction of random tapes `r ∈ {0, 1}^t` on which `p` outputs `x` in `t`
  steps.
* `randTimeBoundedAt`, `randTimeBounded`, `randTimeBoundedNat`: step-indexed and function-indexed
  randomized time-bounded Kolmogorov complexity $rK_\delta^t(x)$.

## Main results

* `computableInPolyTime_randUniversalTMRunFor`: polynomial-time evaluation of
  `randUniversalTMRunFor` with unary step budget.
* `exists_randTimeBoundedAt_le_ofMultiTapeTM`: clock-preserving simulation of any deterministic
  binary `MultiTapeTM` with zero step overhead.
* `exists_randTimeBounded_of_isPPTOn`: every uniform strict PPT program `F` induces a polynomial
  time bound `pF` and constant `c` such that `rK_δ^t(x) ≤ |z| + c` whenever `Pr[F(z) = x] ≥ δ` and
  `t(|x|) ≥ pF(|z|)`.
* `card_filter_randTimeBoundedAt_le_lt`: counting bound on strings of small `rK_δ^t` complexity.
-/

public section

namespace CslibFrontier.Computability.Kolmogorov

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal
open Cslib Cslib.Probability Cslib.Kolmogorov
open scoped BigOperators ENNReal

/-! ### Universal randomized execution with separator-delimited random tape -/

/-- Clocked evaluation of a binary program `p` with random tape `r` for `t` steps of the described
multi-tape machine. The input tape holds `(dropFrame p).map eBit`, followed by the separator
symbol `2`, followed by `r.map eBit`. -/
@[expose] def randUniversalTMRunFor (p r : List Bool) (t : ℕ) : Option (List Bool) :=
  ((decodeDesc (unframe p)).runFor ((dropFrame p).map eBit ++ [2] ++ r.map eBit) t).map
    (List.map (· != 0))

private theorem randUniversalTMRunFor_eq_ite (p r : List Bool) (t : ℕ) :
    randUniversalTMRunFor p r t =
      let res := simulate (decodeDesc (unframe p)) ((dropFrame p).map eBit ++ [2] ++ r.map eBit) t
      if res.2 then some (res.1.map (· != 0)) else none := by
  unfold randUniversalTMRunFor Desc.runFor
  dsimp only
  cases (simulate (decodeDesc (unframe p))
    ((dropFrame p).map eBit ++ [2] ++ r.map eBit) t).2 <;> rfl

theorem mem_randUniversalTMRunFor_iff {p r x : List Bool} {t : ℕ} :
    x ∈ randUniversalTMRunFor p r t ↔
      ∃ out : List ℕ,
        simulate (decodeDesc (unframe p)) ((dropFrame p).map eBit ++ [2] ++ r.map eBit) t =
            (out, true) ∧
          out.map (· != 0) = x := by
  rw [randUniversalTMRunFor, Option.mem_def, Option.map_eq_some_iff]
  simp only [← Option.mem_def, Desc.mem_runFor_iff]

theorem randUniversalTMRunFor_mono (p r : List Bool) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) {x : List Bool}
    (h : x ∈ randUniversalTMRunFor p r t₁) :
    x ∈ randUniversalTMRunFor p r t₂ := by
  obtain ⟨out, hout, rfl⟩ := mem_randUniversalTMRunFor_iff.mp h
  exact mem_randUniversalTMRunFor_iff.mpr ⟨out, simulate_eq_of_halted ht hout, rfl⟩

@[simp]
theorem randUniversalTMRunFor_zero (p r : List Bool) : randUniversalTMRunFor p r 0 = none := by
  rw [randUniversalTMRunFor_eq_ite]
  rfl

/-- Evaluating `randUniversalTMRunFor` on `(p, (r, t))` with `t` in unary is computable in
polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_randUniversalTMRunFor :
    ComputableInPolyTime
      (fun prt : List Bool × (List Bool × ℕ) => randUniversalTMRunFor prt.1 prt.2.1 prt.2.2)
      (encPair encBits (encPair encBits encUnary)) (encOption encBits) := by
  open ComputableInPolyTime in
  have hp := fst encBits (encPair encBits encUnary)
  have hr := (fst encBits encUnary).comp (snd encBits (encPair encBits encUnary))
  have ht := (snd encBits encUnary).comp (snd encBits (encPair encBits encUnary))
  have hd := computableInPolyTime_decodeDesc.comp (unframe.comp hp)
  have hw := computableInPolyTime_map_eBit.comp (dropFrame.comp hp)
  have hr' := computableInPolyTime_map_eBit.comp hr
  have hsep : ComputableInPolyTime
      (fun _ : List Bool × (List Bool × ℕ) => ([2] : List ℕ))
      (encPair encBits (encPair encBits encUnary)) (encList encUnary) := const [2]
  have hinp1 := (listAppend encUnary).comp (hw.prod hsep)
  have hinp := (listAppend encUnary).comp (hinp1.prod hr')
  have hsim := computableInPolyTime_universal.comp (hd.prod (hinp.prod ht))
  have hf : ComputableInPolyTime (fun res : List ℕ × Bool => res.1) eOut (encList encUnary) :=
    fst (encList encUnary) encBool
  have hs : ComputableInPolyTime (fun res : List ℕ × Bool => res.2) eOut encBool :=
    snd (encList encUnary) encBool
  have hout := (optionSome encBits).comp (computableInPolyTime_map_ne_zero.comp (hf.comp hsim))
  convert ite' (hs.comp hsim) hout (const (encOut := encOption encBits) none) using 1
  funext ⟨p, r, t⟩
  exact randUniversalTMRunFor_eq_ite p r t

/-! ### Randomized time-bounded Kolmogorov complexity (`rK_δ^t`) -/

/-- The fraction of `t`-bit random tapes `r` on which program `p` outputs `x` within `t` steps. -/
@[expose] noncomputable def randSuccessProb (p : List Bool) (t : ℕ) (x : List Bool) : ℝ :=
  ((Finset.univ.filter fun r : BitString t =>
      randUniversalTMRunFor p (List.ofFn r) t = some x).card : ℝ) / (2 : ℝ) ^ t

theorem randSuccessProb_nonneg (p : List Bool) (t : ℕ) (x : List Bool) :
    0 ≤ randSuccessProb p t x := by
  unfold randSuccessProb
  positivity

theorem randSuccessProb_le_one (p : List Bool) (t : ℕ) (x : List Bool) :
    randSuccessProb p t x ≤ 1 := by
  unfold randSuccessProb
  rw [div_le_one (by positivity)]
  have hcard : (Finset.univ.filter fun r : BitString t =>
      randUniversalTMRunFor p (List.ofFn r) t = some x).card ≤ 2 ^ t := by
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
      Finset.card_filter_le (Finset.univ : Finset (BitString t)) _
  exact_mod_cast hcard

theorem randSuccessProb_eq_uniformList (p : List Bool) (t : ℕ) (x : List Bool) :
    randSuccessProb p t x =
      (((BitString.uniformList t).map fun r =>
        decide (randUniversalTMRunFor p r t = some x)) true).toReal := by
  unfold randSuccessProb BitString.uniformList
  rw [PMF.map_comp, PMF.uniformOfFintype_map_apply]
  have hcard : Nat.card {a : BitString t //
      ((fun r => decide (randUniversalTMRunFor p r t = some x)) ∘ List.ofFn) a = true} =
      (Finset.univ.filter fun r : BitString t =>
        randUniversalTMRunFor p (List.ofFn r) t = some x).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [Function.comp_apply, decide_eq_true_eq]
  rw [hcard, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  simp [Fintype.card_bool, Fintype.card_fin]

/-- Step-indexed randomized time-bounded Kolmogorov complexity $rK_\delta^t(x)$ in `ℕ∞`. -/
@[expose] noncomputable def randTimeBoundedAt (δ : ℝ) (t : ℕ) (x : List Bool) : ℕ∞ :=
  ⨅ (p : List Bool) (_ : δ ≤ randSuccessProb p t x), (p.length : ℕ∞)

/-- Function-indexed randomized time-bounded Kolmogorov complexity $rK_\delta^t(x)$ in `ℕ∞`. -/
@[expose] noncomputable def randTimeBounded (δ : ℝ) (t : ℕ → ℕ) (x : List Bool) : ℕ∞ :=
  randTimeBoundedAt δ (t x.length) x

/-- Natural-number wrapper for `randTimeBounded`. -/
@[expose] noncomputable def randTimeBoundedNat (δ : ℝ) (t : ℕ → ℕ) (x : List Bool) : ℕ :=
  (randTimeBounded δ t x).toNat

@[simp]
theorem randTimeBounded_eq_at (δ : ℝ) (t : ℕ → ℕ) (x : List Bool) :
    randTimeBounded δ t x = randTimeBoundedAt δ (t x.length) x := rfl

theorem randTimeBoundedAt_le_length {δ : ℝ} {t : ℕ} {p x : List Bool}
    (h : δ ≤ randSuccessProb p t x) :
    randTimeBoundedAt δ t x ≤ (p.length : ℕ∞) :=
  iInf₂_le p h

theorem randTimeBoundedAt_le_natCast_iff {δ : ℝ} {t k : ℕ} {x : List Bool} :
    randTimeBoundedAt δ t x ≤ (k : ℕ∞) ↔
      ∃ p : List Bool, p.length ≤ k ∧ δ ≤ randSuccessProb p t x := by
  constructor
  · intro h
    have hlt : randTimeBoundedAt δ t x < ((k + 1 : ℕ) : ℕ∞) :=
      h.trans_lt (by exact_mod_cast Nat.lt_succ_self k)
    simp only [randTimeBoundedAt, iInf_lt_iff] at hlt
    obtain ⟨p, hp, hlen⟩ := hlt
    exact ⟨p, Nat.lt_succ_iff.mp (ENat.natCast_lt_natCast.mp hlen), hp⟩
  · rintro ⟨p, hlen, hp⟩
    exact (randTimeBoundedAt_le_length hp).trans (ENat.natCast_le_natCast.mpr hlen)

theorem randTimeBounded_le_natCast_iff {δ : ℝ} {t : ℕ → ℕ} {k : ℕ} {x : List Bool} :
    randTimeBounded δ t x ≤ (k : ℕ∞) ↔
      ∃ p : List Bool, p.length ≤ k ∧ δ ≤ randSuccessProb p (t x.length) x :=
  randTimeBoundedAt_le_natCast_iff

theorem randTimeBoundedAt_lt_natCast_iff {δ : ℝ} {t k : ℕ} {x : List Bool} :
    randTimeBoundedAt δ t x < (k : ℕ∞) ↔
      ∃ p : List Bool, p.length < k ∧ δ ≤ randSuccessProb p t x := by
  simp only [randTimeBoundedAt, iInf_lt_iff, ENat.natCast_lt_natCast]
  exact ⟨fun ⟨p, hp, hlen⟩ => ⟨p, hlen, hp⟩, fun ⟨p, hlen, hp⟩ => ⟨p, hp, hlen⟩⟩

theorem randTimeBounded_lt_natCast_iff {δ : ℝ} {t : ℕ → ℕ} {k : ℕ} {x : List Bool} :
    randTimeBounded δ t x < (k : ℕ∞) ↔
      ∃ p : List Bool, p.length < k ∧ δ ≤ randSuccessProb p (t x.length) x :=
  randTimeBoundedAt_lt_natCast_iff

/-- Monotonicity of `randTimeBoundedAt` in the success probability threshold `δ`. -/
theorem randTimeBoundedAt_mono_prob {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (t : ℕ) (x : List Bool) :
    randTimeBoundedAt δ₁ t x ≤ randTimeBoundedAt δ₂ t x :=
  le_iInf₂ fun _ hp => randTimeBoundedAt_le_length (hδ.trans hp)

theorem randTimeBounded_mono_prob {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (t : ℕ → ℕ) (x : List Bool) :
    randTimeBounded δ₁ t x ≤ randTimeBounded δ₂ t x :=
  randTimeBoundedAt_mono_prob hδ (t x.length) x

/-! ### Monotonicity in step bound via prefix-independence of `t`-step runs -/

private theorem stepOut_input_prefix_agree (d : Desc) (x y : List ℕ) (s : ℕ)
    (hpre : ∀ p ≤ s, inputSymbol x p = inputSymbol y p) :
    ∀ k ≤ s,
      (stepOut d x)^[k] (init d, []) = (stepOut d y)^[k] (init d, []) ∧
        ((stepOut d x)^[k] (init d, [])).1.inputPos ≤ k + 1 := by
  intro k hk
  induction k with
  | zero => simp [init]
  | succ k ih =>
    obtain ⟨heq, hpos⟩ := ih (Nat.le_of_succ_le hk)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heq]
    set c := (stepOut d y)^[k] (init d, [])
    have hcpos : c.1.inputPos ≤ k + 1 := heq ▸ hpos
    have hsym : inputSymbol x c.1.inputPos = inputSymbol y c.1.inputPos :=
      hpre c.1.inputPos (by omega)
    have hstep : step d x c.1 = step d y c.1 := by
      rw [step_eq_stepWith, step_eq_stepWith, hsym]
    refine ⟨by simp [stepOut, hstep], ?_⟩
    simp only [stepOut, step_eq_stepWith]
    cases hst : c.1.state with
    | none => simpa [stepWith, hst] using Nat.le_succ_of_le hcpos
    | some q =>
      simp only [stepWith, hst]
      cases d.table.find? (·.1 = ⟨q, inputSymbol x c.1.inputPos, c.1.workTapes.map Tape.read⟩) with
      | none => exact Nat.le_succ_of_le hcpos
      | some e =>
        dsimp only
        cases e.2.inputTape <;> simp only [moveInput]
        · exact Nat.le_succ_of_le hcpos
        · omega
        · split_ifs <;> omega

/-- A `t`-step simulation reads at most the first `t` symbols after the prefix `a`: appending
arbitrary extra symbols after `a ++ r` (when `t ≤ r.length`) does not change `simulate d _ t`. -/
private theorem simulate_append_tail_eq (d : Desc) (a r₁ r₂ : List ℕ) (t : ℕ)
    (h : t ≤ a.length + r₁.length) :
    simulate d (a ++ r₁ ++ r₂) t = simulate d (a ++ r₁) t := by
  have hpre : ∀ p ≤ t, inputSymbol (a ++ r₁ ++ r₂) p = inputSymbol (a ++ r₁) p := by
    intro p hp
    unfold inputSymbol
    split_ifs with hp0
    · rfl
    · have hlt : p - 1 < (a ++ r₁).length := by
        rw [List.length_append]
        omega
      rw [List.drop_append_of_le_length (Nat.le_of_lt hlt)]
      cases hdrop : (a ++ r₁).drop (p - 1) with
      | nil =>
        have := List.drop_eq_nil_iff.mp hdrop
        omega
      | cons _ _ => rfl
  have hrun := (stepOut_input_prefix_agree d (a ++ r₁ ++ r₂) (a ++ r₁) t hpre t le_rfl).1
  simp only [simulate, hrun]

private theorem randUniversalTMRunFor_take_eq (p r : List Bool) {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) (hr : r.length = t₂) :
    randUniversalTMRunFor p r t₁ = randUniversalTMRunFor p (r.take t₁) t₁ := by
  rw [randUniversalTMRunFor_eq_ite, randUniversalTMRunFor_eq_ite]
  have hsplit : r = r.take t₁ ++ r.drop t₁ := (List.take_append_drop t₁ r).symm
  have hmap : ((dropFrame p).map eBit ++ [2] ++ r.map eBit) =
      ((dropFrame p).map eBit ++ [2]) ++ (r.take t₁).map eBit ++ (r.drop t₁).map eBit := by
    conv_lhs => rw [hsplit]
    simp [List.append_assoc]
  have hmap2 : ((dropFrame p).map eBit ++ [2] ++ (r.take t₁).map eBit) =
      ((dropFrame p).map eBit ++ [2]) ++ (r.take t₁).map eBit := by
    simp [List.append_assoc]
  rw [hmap, hmap2, simulate_append_tail_eq]
  simp [List.length_take, hr, ht]

/-- Success probability is monotone in the step bound: giving more steps (and proportionally more
random bits) cannot decrease the probability that `p` outputs `x`. -/
theorem randSuccessProb_mono_time (p : List Bool) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (x : List Bool) :
    randSuccessProb p t₁ x ≤ randSuccessProb p t₂ x := by
  rw [randSuccessProb_eq_uniformList, randSuccessProb_eq_uniformList]
  have htake : (BitString.uniformList t₂).map (List.take t₁) = BitString.uniformList t₁ :=
    BitString.uniformList_take ht
  rw [← htake, PMF.map_comp]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_le_tsum fun r => ?_
  by_cases hmem : r ∈ (BitString.uniformList t₂).support
  · have hlen : r.length = t₂ := BitString.length_of_mem_support_uniformList hmem
    by_cases htrue : randUniversalTMRunFor p (r.take t₁) t₁ = some x
    · have htrue₂ : randUniversalTMRunFor p r t₂ = some x := by
        rw [← randUniversalTMRunFor_take_eq p r ht hlen] at htrue
        exact randUniversalTMRunFor_mono p r ht htrue
      simp [htrue, htrue₂]
    · simp [htrue]
  · have h0 : BitString.uniformList t₂ r = 0 := (PMF.apply_eq_zero_iff _ _).mpr hmem
    simp [h0]

/-- Antitonicity of `randTimeBoundedAt` in the step bound `t`. -/
theorem randTimeBoundedAt_anti_time {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (δ : ℝ) (x : List Bool) :
    randTimeBoundedAt δ t₂ x ≤ randTimeBoundedAt δ t₁ x :=
  le_iInf₂ fun p hp => randTimeBoundedAt_le_length (hp.trans (randSuccessProb_mono_time p ht x))

/-- Antitonicity of `randTimeBounded` in the time bound function `t`. -/
theorem randTimeBounded_anti_time {t₁ t₂ : ℕ → ℕ} (ht : ∀ n, t₁ n ≤ t₂ n) (δ : ℝ)
    (x : List Bool) :
    randTimeBounded δ t₂ x ≤ randTimeBounded δ t₁ x :=
  randTimeBoundedAt_anti_time (ht x.length) δ x

/-! ### Counting bound for randomized time-bounded Kolmogorov complexity -/

private theorem sum_randSuccessProb_le_one (p : List Bool) (t : ℕ) (S : Finset (List Bool)) :
    ∑ x ∈ S, randSuccessProb p t x ≤ 1 := by
  unfold randSuccessProb
  rw [← Finset.sum_div, div_le_one (by positivity)]
  have hdisj : (S : Set (List Bool)).PairwiseDisjoint fun x =>
      Finset.univ.filter fun r : BitString t =>
        randUniversalTMRunFor p (List.ofFn r) t = some x := by
    intro x _ y _ hxy
    refine Finset.disjoint_left.mpr fun r hx hy => hxy ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact Option.some.inj (hx.symm.trans hy)
  have hbi : (S.biUnion fun x => Finset.univ.filter fun r : BitString t =>
      randUniversalTMRunFor p (List.ofFn r) t = some x).card =
      ∑ x ∈ S, (Finset.univ.filter fun r : BitString t =>
        randUniversalTMRunFor p (List.ofFn r) t = some x).card :=
    Finset.card_biUnion hdisj
  have hle : ((S.biUnion fun x => Finset.univ.filter fun r : BitString t =>
      randUniversalTMRunFor p (List.ofFn r) t = some x) : Finset (BitString t)).card ≤ 2 ^ t := by
    simpa [Fintype.card_bool, Fintype.card_fin] using
      Finset.card_le_univ (S.biUnion fun x => Finset.univ.filter fun r : BitString t =>
        randUniversalTMRunFor p (List.ofFn r) t = some x)
  have hsum_nat : ∑ x ∈ S, (Finset.univ.filter fun r : BitString t =>
      randUniversalTMRunFor p (List.ofFn r) t = some x).card ≤ 2 ^ t := by
    omega
  exact_mod_cast hsum_nat

/-- **Counting strings of small `rK_δ^t` complexity**: for every `δ : ℝ`, the number of `n`-bit
strings with `randTimeBoundedAt δ t x ≤ s` satisfies
`δ * |{x ∈ {0,1}^n : rK_δ^t(x) ≤ s}| < 2 ^ (s + 1)`. -/
theorem mul_card_filter_randTimeBoundedAt_le_lt (δ : ℝ) (n t s : ℕ) :
    δ * ((Finset.univ.filter fun x : BitString n =>
        randTimeBoundedAt δ t (List.ofFn x) ≤ (s : ℕ∞)).card : ℝ) < (2 : ℝ) ^ (s + 1) := by
  classical
  let A : Finset (BitString n) :=
    Finset.univ.filter fun x => randTimeBoundedAt δ t (List.ofFn x) ≤ (s : ℕ∞)
  let P : Finset (List Bool) :=
    (Finset.range (s + 1)).biUnion fun m =>
      (Finset.univ : Finset (BitString m)).image List.ofFn
  have hP_card : P.card < 2 ^ (s + 1) := by
    have hsum : P.card ≤ ∑ m ∈ Finset.range (s + 1), 2 ^ m := by
      refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun m _ => ?_)
      exact Finset.card_image_le.trans (by simp [Fintype.card_bool, Fintype.card_fin])
    have hgeom : ∀ k, ∑ m ∈ Finset.range (k + 1), 2 ^ m = 2 ^ (k + 1) - 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ two_pos
        rw [pow_succ']
        omega
    have hgeom_s := hgeom s
    have hpos : 1 ≤ 2 ^ (s + 1) := Nat.one_le_pow _ _ two_pos
    omega
  have hwitness : ∀ x ∈ A, ∃ p ∈ P, δ ≤ randSuccessProb p t (List.ofFn x) := by
    intro x hx
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and,
      randTimeBoundedAt_le_natCast_iff] at hx
    obtain ⟨p, hlen, hp⟩ := hx
    refine ⟨p, ?_, hp⟩
    simp only [P, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨p.length, Nat.lt_succ_of_le hlen, fun i => p.get i, List.ofFn_get p⟩
  choose witness hwP hwprob using hwitness
  have hδA : δ * (A.card : ℝ) ≤ ∑ p ∈ P, ∑ x ∈ A.filter (fun x =>
      ∃ h : x ∈ A, witness x h = p), randSuccessProb p t (List.ofFn x) := by
    calc δ * (A.card : ℝ)
        = ∑ x ∈ A.attach, δ := by simp [mul_comm]
      _ ≤ ∑ x ∈ A.attach, randSuccessProb (witness x.1 x.2) t (List.ofFn x.1) :=
          Finset.sum_le_sum fun x _ => hwprob x.1 x.2
      _ = ∑ p ∈ P, ∑ x ∈ A.attach.filter (fun x => witness x.1 x.2 = p),
            randSuccessProb p t (List.ofFn x.1) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : {x // x ∈ A} => witness x.1 x.2)
            (fun x _ => hwP x.1 x.2)]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun x hx => ?_
          rw [(Finset.mem_filter.mp hx).2]
      _ = ∑ p ∈ P, ∑ x ∈ A.filter (fun x => ∃ h : x ∈ A, witness x h = p),
            randSuccessProb p t (List.ofFn x) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          refine Finset.sum_nbij Subtype.val ?_ ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hx ⊢
            exact ⟨x.2, x.2, hx⟩
          · intro x _ y _ hxy; exact Subtype.ext hxy
          · intro x hx
            simp only [Finset.mem_coe, Finset.mem_filter] at hx
            obtain ⟨hxA, ⟨_, hwx⟩⟩ := hx
            refine ⟨⟨x, hxA⟩, ?_, rfl⟩
            simp [hwx]
          · intro x _; rfl
  have hinner : ∀ p ∈ P,
      ∑ x ∈ A.filter (fun x => ∃ h : x ∈ A, witness x h = p),
        randSuccessProb p t (List.ofFn x) ≤ 1 := by
    intro p _
    have hinj : Function.Injective (List.ofFn (α := Bool) (n := n)) := List.ofFn_injective
    rw [← Finset.sum_image (f := fun y => randSuccessProb p t y) (fun a _ b _ h => hinj h)]
    exact sum_randSuccessProb_le_one p t _
  have hle_P : δ * (A.card : ℝ) ≤ (P.card : ℝ) := by
    calc δ * (A.card : ℝ)
        ≤ ∑ p ∈ P, ∑ x ∈ A.filter (fun x => ∃ h : x ∈ A, witness x h = p),
            randSuccessProb p t (List.ofFn x) := hδA
      _ ≤ ∑ _p ∈ P, (1 : ℝ) := Finset.sum_le_sum hinner
      _ = (P.card : ℝ) := by simp
  have hP_lt : (P.card : ℝ) < (2 : ℝ) ^ (s + 1) := by exact_mod_cast hP_card
  exact hle_P.trans_lt hP_lt

/-- Specialization of the counting bound for `δ = 1/3`: the number of `n`-bit strings with
`rK_{1/3}^t(x) ≤ s` is strictly less than `3 * 2 ^ (s + 1)`. -/
theorem card_filter_randTimeBoundedAt_oneThird_le_lt (n t s : ℕ) :
    (Finset.univ.filter fun x : BitString n =>
        randTimeBoundedAt (1 / 3) t (List.ofFn x) ≤ (s : ℕ∞)).card < 3 * 2 ^ (s + 1) := by
  have h := mul_card_filter_randTimeBoundedAt_le_lt (1 / 3) n t s
  have h' : ((Finset.univ.filter fun x : BitString n =>
      randTimeBoundedAt (1 / 3) t (List.ofFn x) ≤ (s : ℕ∞)).card : ℝ) <
      ((3 * 2 ^ (s + 1) : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h'

/-! ### Encoding `Option Bool` into `ℕ` with `none ↦ 2` as separator -/

/-- Embedding of `Option Bool` into `ℕ`: `some false ↦ 0`, `some true ↦ 1`, `none ↦ 2`. -/
private def eOptBool : Option Bool ↪ ℕ where
  toFun
    | some b => eBit b
    | none => 2
  inj' := by
    intro a b h
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b => cases b <;> cases h
    | some a =>
      cases b with
      | none => cases a <;> cases h
      | some b =>
        cases a <;> cases b <;> first | rfl | cases h

private theorem map_eOptBool_sep (w r : List Bool) :
    (w.map some ++ [none] ++ r.map some).map eOptBool =
      w.map eBit ++ [2] ++ r.map eBit := by
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
  rfl

private theorem map_ne_zero_eOptBool_some (out : List Bool) :
    ((out.map some).map eOptBool).map (· != 0) = out := by
  induction out with
  | nil => rfl
  | cons b out ih =>
    cases b
    · change false :: ((out.map some).map eOptBool).map (· != 0) = false :: out
      rw [ih]
    · change true :: ((out.map some).map eOptBool).map (· != 0) = true :: out
      rw [ih]

/-! ### Clock-preserving simulation of deterministic binary `MultiTapeTM`s -/

/-- Lift a deterministic binary `MultiTapeTM` to `Option Bool` symbols, treating the separator
`some none` on the input tape as the right-end blank `none` and clamping rightward input moves. -/
private noncomputable def liftIgnoreRand {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State) :
    MultiTapeTM k (Option Bool) State :=
  MultiTapeTM.ofTr tm.q₀ fun q inp work =>
    let inpB : Option Bool := inp.join
    let workB : Fin k → Option Bool := fun i => (work i).join
    let act := tm.tr q inpB workB
    let move := match inp with
      | some none => if act.inputTape = .pos then .zero else act.inputTape
      | _ => act.inputTape
    { inputTape := move
      workTapes := fun i => ((act.workTapes i).1.map (Option.map some), (act.workTapes i).2)
      output := act.output.map some
      state := act.state }

private def liftCfg {k : ℕ} {State : Type} {w r : List Bool}
    (c : Cfg k Bool State w) : Cfg k (Option Bool) State (w.map some ++ [none] ++ r.map some) where
  state := c.state
  inputPos := ⟨c.inputPos.val, by simp; omega⟩
  workTapes i z := (c.workTapes i z).map some
  workTapePos := c.workTapePos
  output := c.output.map some

private theorem liftCfg_inputSymbol {k : ℕ} {State : Type} {w r : List Bool}
    (c : Cfg k Bool State w) :
    (liftCfg (r := r) c).inputSymbol =
      if c.inputPos.val = w.length + 1 then some none
      else c.inputSymbol.map some := by
  have hlt_c := c.inputPos.isLt
  unfold Cfg.inputSymbol liftCfg
  dsimp only
  by_cases h0 : c.inputPos.val = 0
  · have hfin2 : c.inputPos = 0 := Fin.ext h0
    simp [hfin2]
  · have hfin1 : (⟨c.inputPos.val, by simp; omega⟩ :
        Fin ((w.map some ++ [none] ++ r.map some).length + 2)) ≠ 0 :=
      fun heq => h0 (congrArg Fin.val heq)
    have hfin2 : c.inputPos ≠ 0 := fun heq => h0 (congrArg Fin.val heq)
    by_cases h1 : c.inputPos.val = w.length + 1
    · have hne2 : c.inputPos.val ≠ (w.map some ++ [none] ++ r.map some).length + 1 := by
        simp; omega
      simp only [hfin1, hne2, ↓reduceDIte]
      simp only [h1, ↓reduceIte]
      congr 1
      have hidx : w.length + 1 - 1 = w.length := by omega
      simp only [hidx]
      rw [List.getElem_append_left (by simp)]
      rw [List.getElem_append_right (by simp)]
      simp
    · have hne2 : c.inputPos.val ≠ (w.map some ++ [none] ++ r.map some).length + 1 := by
        simp; omega
      simp only [hfin1, hne2, hfin2, h1, ↓reduceIte, ↓reduceDIte, Option.map_some,
        Option.some.injEq]
      rw [List.getElem_append_left (by simp; omega)]
      rw [List.getElem_append_left (by simp; omega)]
      simp

private theorem liftIgnoreRand_step {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    {w r : List Bool} (c : Cfg k Bool State w) :
    (liftIgnoreRand tm).step (liftCfg (r := r) c) = liftCfg (r := r) (tm.step c) := by
  have hlt_c := c.inputPos.isLt
  cases hst : c.state with
  | none =>
    have h1 : tm.step c = c := by
      simpa [MultiTapeTM.runFrom_one, runFrom] using
        MultiTapeTM.runFrom_eq_of_halt tm c (τ := 0) (t := 1) (Nat.zero_le 1) hst
    have h2 : (liftIgnoreRand tm).step (liftCfg (r := r) c) = liftCfg (r := r) c := by
      simpa [MultiTapeTM.runFrom_one, runFrom] using
        MultiTapeTM.runFrom_eq_of_halt (liftIgnoreRand tm) (liftCfg (r := r) c)
          (τ := 0) (t := 1) (Nat.zero_le 1) (by simp [runFrom, liftCfg, hst])
    rw [h1, h2]
  | some q =>
    have hst' : (liftCfg (r := r) c).state = some q := by simp [liftCfg, hst]
    rw [MultiTapeTM.step_of_state hst, MultiTapeTM.step_of_state hst']
    rw [liftIgnoreRand, MultiTapeTM.tr_ofTr]
    have hinp := liftCfg_inputSymbol (r := r) c
    have hjoin : (liftCfg (r := r) c).inputSymbol.join = c.inputSymbol := by
      rw [hinp]
      split_ifs with h1
      · have hfin : c.inputPos ≠ 0 := fun h => by
          have hv : c.inputPos.val = 0 := by simpa using congrArg Fin.val h
          omega
        unfold Cfg.inputSymbol
        simp only [hfin, h1, ↓reduceDIte]
        rfl
      · cases c.inputSymbol <;> rfl
    have hwork : (fun i => ((liftCfg (r := r) c).workTapeSymbols i).join) = c.workTapeSymbols := by
      funext i
      simp only [Cfg.workTapeSymbols, liftCfg]
      cases c.workTapes i (c.workTapePos i) <;> rfl
    rw [hjoin, hwork]
    dsimp only
    refine Cfg.ext ?_ (Fin.ext ?_) ?_ ?_ ?_
    · simp [Action.apply, liftCfg]
    · set act := tm.tr q c.inputSymbol c.workTapeSymbols
      have hv2 := val_moveInputPos_eq c.inputPos act.inputTape
      simp only [Action.apply_inputPos, liftCfg]
      change ((moveInputPos (liftCfg (r := r) c).inputPos
        (match (liftCfg (r := r) c).inputSymbol with
         | some none => if act.inputTape = .pos then .zero else act.inputTape
         | _ => act.inputTape)).val : ℕ) = (moveInputPos c.inputPos act.inputTape).val
      have hv1' : ((moveInputPos (liftCfg (r := r) c).inputPos
          (match (liftCfg (r := r) c).inputSymbol with
           | some none => if act.inputTape = .pos then .zero else act.inputTape
           | _ => act.inputTape)).val : ℤ) =
          min (((w.map some ++ [none] ++ r.map some).length : ℤ) + 1)
            (max (0 : ℤ) ((c.inputPos.val : ℤ) +
              ((match (liftCfg (r := r) c).inputSymbol with
               | some none => if act.inputTape = .pos then .zero else act.inputTape
               | _ => act.inputTape : SignType) : ℤ))) :=
        val_moveInputPos_eq (liftCfg (r := r) c).inputPos _
      rw [hinp] at hv1' ⊢
      by_cases h1 : c.inputPos.val = w.length + 1
      · simp only [h1, ↓reduceIte] at hv1' ⊢
        cases hm : act.inputTape <;> simp [hm, SignType.cast] at hv1' hv2 ⊢ <;> omega
      · simp only [h1, ↓reduceIte] at hv1' ⊢
        cases hi : c.inputSymbol <;> cases hm : act.inputTape <;>
          simp [hi, hm, SignType.cast] at hv1' hv2 ⊢ <;> omega
    · funext i z
      simp only [Action.apply_workTapes, liftCfg]
      cases (tm.tr q c.inputSymbol c.workTapeSymbols).workTapes i with
      | mk wopt dir =>
        cases wopt with
        | none => rfl
        | some s => simp [Function.update_apply, apply_ite (Option.map some)]
    · funext i
      simp [Action.apply_workTapePos, liftCfg]
    · simp only [Action.apply_output, liftCfg]
      cases (tm.tr q c.inputSymbol c.workTapeSymbols).output <;> simp

private theorem liftIgnoreRand_runFrom {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (w r : List Bool) (t : ℕ) :
    (liftIgnoreRand tm).runFrom ((liftIgnoreRand tm).initCfg (w.map some ++ [none] ++ r.map some))
        t = liftCfg (r := r) (tm.runFrom (tm.initCfg w) t) := by
  induction t with
  | zero =>
    refine Cfg.ext ?_ (Fin.ext rfl) (funext fun _ => funext fun _ => rfl) rfl rfl
    simp [runFrom, MultiTapeNTM.initCfg, Cfg.init, liftIgnoreRand, MultiTapeTM.q₀_ofTr, liftCfg]
  | succ t ih =>
    rw [runFrom_succ, runFrom_succ, ih, liftIgnoreRand_step]

/-- **Clock-preserving simulation of deterministic binary `MultiTapeTM`s**: any finite-state
deterministic binary `MultiTapeTM` is simulated by `randUniversalTMRunFor` with constant program
overhead `c` and zero step overhead, independently of the random tape `r`. -/
theorem exists_randUniversalTMRunFor_ofMultiTapeTM {k : ℕ} {State : Type} [Finite State]
    (tm : MultiTapeTM k Bool State) :
    ∃ hdr : List Bool, ∀ (w r : List Bool) (t : ℕ),
      randUniversalTMRunFor (hdr ++ w) r t = tm.runFor w t := by
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let tm' := liftIgnoreRand tm
  let d := desc eS eOptBool tm'
  refine ⟨frame (eDesc d), fun w r t => ?_⟩
  rw [randUniversalTMRunFor_eq_ite, unframe_frame_append, decodeDesc_eDesc, dropFrame_frame_append]
  rw [← map_eOptBool_sep w r, simulate_desc eS eOptBool tm' (w.map some ++ [none] ++ r.map some) t]
  rw [liftIgnoreRand_runFrom tm w r t]
  simp only [liftCfg, map_ne_zero_eOptBool_some]
  unfold MultiTapeTM.runFor
  simp only [Cfg.Halted, Option.isNone_iff_eq_none]

/-- Deterministic `MultiTapeTM` complexity bounds `randTimeBoundedAt` with constant program
overhead and zero step overhead, for every `δ ≤ 1`. -/
theorem exists_randTimeBoundedAt_le_ofMultiTapeTM {k : ℕ} {State : Type} [Finite State]
    (tm : MultiTapeTM k Bool State) :
    ∃ c : ℕ, ∀ (δ : ℝ), δ ≤ 1 → ∀ (t : ℕ) (w x : List Bool),
      tm.RunsInTime w t → tm.Computes w x →
        randTimeBoundedAt δ t x ≤ (w.length + c : ℕ) := by
  obtain ⟨hdr, hhdr⟩ := exists_randUniversalTMRunFor_ofMultiTapeTM tm
  refine ⟨hdr.length, fun δ hδ t w x htime hcomp => ?_⟩
  have hrun : tm.runFor w t = some x := by
    have hmem : x ∈ ((DescriptionMethod.ofMultiTapeTM tm).run w).runFor t :=
      DescriptionMethod.mem_ofMultiTapeTM_runFor_iff.mpr ⟨htime, hcomp⟩
    exact hmem
  have hprob : randSuccessProb (hdr ++ w) t x = 1 := by
    unfold randSuccessProb
    have hall : ∀ r : BitString t, randUniversalTMRunFor (hdr ++ w) (List.ofFn r) t = some x :=
      fun r => by rw [hhdr w (List.ofFn r) t, hrun]
    simp [hall, Fintype.card_bool, Fintype.card_fin]
  refine (randTimeBoundedAt_le_length (hδ.trans_eq hprob.symm)).trans ?_
  rw [List.length_append, Nat.add_comm]

/-- Any polynomial-time deterministic function `G : α → List Bool` gives an `rK_δ^t` upper bound
`|enc a| + c` once `t(|G a|) ≥ pG(|enc a|)`. -/
theorem exists_randTimeBounded_of_computableInPolyTime {α : Type*} {enc : α ↪ List Bool}
    {G : α → List Bool} (hG : ComputableInPolyTime G enc encBits) :
    ∃ (pG : Polynomial ℕ) (c : ℕ),
      (∀ n, n + 1 ≤ pG.eval n) ∧
      Monotone pG.eval ∧
      ∀ {δ : ℝ}, δ ≤ 1 → ∀ {t : ℕ → ℕ} (a : α), pG.eval (enc a).length ≤ t (G a).length →
        randTimeBounded δ t (G a) ≤ ((enc a).length + c : ℕ) := by
  obtain ⟨tG, sG, htG, _, k, State, hfin, tm, htm⟩ := hG
  obtain ⟨pG, hpG⟩ := htG.exists_polynomial_le
  obtain ⟨c_sim, hsim⟩ := exists_randTimeBoundedAt_le_ofMultiTapeTM tm
  refine ⟨pG, c_sim, fun n => (hpG n).1, pG.monotone_eval, fun {δ} hδ {t} a hstep' => ?_⟩
  have hcomp := htm a
  have hstep : tG (enc a).length ≤ t (G a).length := (hpG _).2.trans hstep'
  exact hsim δ hδ (t (G a).length) (enc a) (G a) (hcomp.2.1.mono hstep) hcomp.1

/-! ### Simulation of intrinsically halting `MultiTapePTM`s on separator-delimited random tapes -/

private inductive SimPTMState (State : Type) where
  | init : SimPTMState State
  | copyW : SimPTMState State
  | rewindW : SimPTMState State
  | run : State → SimPTMState State
  deriving DecidableEq

private instance {State : Type} [Finite State] : Finite (SimPTMState State) := by
  have : Finite (Fin 3 ⊕ State) := inferInstance
  refine Finite.of_surjective
    (fun s : Fin 3 ⊕ State => match s with
      | .inl 0 => SimPTMState.init
      | .inl 1 => SimPTMState.copyW
      | .inl 2 => SimPTMState.rewindW
      | .inr q => SimPTMState.run q) ?_
  intro s
  cases s with
  | init => exact ⟨.inl 0, rfl⟩
  | copyW => exact ⟨.inl 1, rfl⟩
  | rewindW => exact ⟨.inl 2, rfl⟩
  | run q => exact ⟨.inr q, rfl⟩

/-- Deterministic `(k + 1)`-tape machine over `Option Bool` that simulates a closed probabilistic
`MultiTapePTM k Bool State` on input `w.map some ++ [none] ++ r.map some`, using work tape `0`
to buffer `w` (with left sentinel `some none` at cell `0`) and reading coins directly from `r` on
the input tape. -/
private def simulatePTMOnSep {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State) :
    MultiTapeTM (k + 1) (Option Bool) (SimPTMState State) :=
  MultiTapeTM.ofTr .init fun q inp work =>
    match q with
    | .init =>
      -- Write sentinel `some none` at work tape 0 cell 0 and move work tape 0 right to cell 1.
      { inputTape := .zero
        workTapes := Fin.cons (some (some none), .pos) (fun _ => (none, .zero))
        output := none
        state := some .copyW }
    | .copyW =>
      match inp with
      | some (some b) =>
        { inputTape := .pos
          workTapes := Fin.cons (some (some (some b)), .pos) (fun _ => (none, .zero))
          output := none
          state := some .copyW }
      | some none =>
        -- Reached separator: advance input head to `r[0]` and move work tape 0 left to `w[|w|-1]`
        -- (or sentinel `0` if `w = []`).
        { inputTape := .pos
          workTapes := Fin.cons (none, .neg) (fun _ => (none, .zero))
          output := none
          state := some .rewindW }
      | none =>
        MultiTapeTM.haltAction
    | .rewindW =>
      match work 0 with
      | some (some _) =>
        { inputTape := .zero
          workTapes := Fin.cons (none, .neg) (fun _ => (none, .zero))
          output := none
          state := some .rewindW }
      | some none =>
        -- Reached sentinel at cell 0: move right to cell 1 and begin simulating `machine`.
        { inputTape := .zero
          workTapes := Fin.cons (none, .pos) (fun _ => (none, .zero))
          output := none
          state := some (.run machine.initial) }
      | none =>
        MultiTapeTM.haltAction
    | .run st =>
      let coin : Bool := match inp with
        | some (some true) => true
        | _ => false
      let inpB : Option Bool := (work 0).join
      let workB : Fin k → Option Bool := fun i => (work i.succ).join
      match machine.tr st inpB workB Empty.elim coin with
      | .step act _ _ =>
        let w0Move : SignType := match work 0 with
          | some none => if act.inputTape = .neg then .zero else act.inputTape
          | none => if act.inputTape = .pos then .zero else act.inputTape
          | some (some _) => act.inputTape
        { inputTape := .pos
          workTapes := Fin.cons (none, w0Move) fun i =>
            ((act.workTapes i).1.map (Option.map some), (act.workTapes i).2)
          output := act.output.map some
          state := act.state.map SimPTMState.run }
      | .query o _ => o.elim

/-- Work tape 0 layout holding sentinel `some none` at cell `0` and `w` at cells `1..w.length`. -/
private def bufTape (w : List Bool) (z : ℤ) : Option (Option Bool) :=
  if z = 0 then some none
  else if h : 1 ≤ z ∧ z ≤ (w.length : ℤ) then
    some (some (w[(z - 1).toNat]'(by omega)))
  else none

private def simCfg {k : ℕ} {State : Type} {w r : List Bool}
    (c : MultiTapeMachine.Config k Bool State Empty w) (coinIdx : ℕ)
    (hidx : w.length + 2 + coinIdx ≤ (w.map some ++ [none] ++ r.map some).length + 1) :
    Cfg (k + 1) (Option Bool) (SimPTMState State) (w.map some ++ [none] ++ r.map some) where
  state := c.tapes.state.map SimPTMState.run
  inputPos := ⟨w.length + 2 + coinIdx, Nat.lt_succ_of_le hidx⟩
  workTapes := Fin.cons (bufTape w) fun i z => (c.tapes.workTapes i z).map some
  workTapePos := Fin.cons (c.tapes.inputPos.val : ℤ) c.tapes.workTapePos
  output := c.tapes.output.map some

private theorem bufTape_at_inputPos {w : List Bool} (pos : Fin (w.length + 2)) :
    bufTape w (pos.val : ℤ) =
      if h0 : pos.val = 0 then some none
      else if h : pos.val ≤ w.length then
        some (some (w[pos.val - 1]'(by omega)))
      else none := by
  unfold bufTape
  by_cases h0 : pos.val = 0
  · simp [h0]
  · have hne0 : (pos.val : ℤ) ≠ 0 := by omega
    simp only [hne0, ↓reduceIte, h0, ↓reduceDIte]
    by_cases hle : pos.val ≤ w.length
    · have hr : (1 : ℤ) ≤ pos.val ∧ (pos.val : ℤ) ≤ w.length := by omega
      have hidx : ((pos.val : ℤ) - 1).toNat = pos.val - 1 := by omega
      simp [hr, hle, hidx]
    · have hr : ¬((1 : ℤ) ≤ pos.val ∧ (pos.val : ℤ) ≤ w.length) := by omega
      simp [hle]

private theorem bufTape_join_eq_inputSymbol {k : ℕ} {State : Type} {w : List Bool}
    (c : Cfg k Bool State w) :
    (bufTape w (c.inputPos.val : ℤ)).join = c.inputSymbol := by
  have hlt := c.inputPos.isLt
  rw [bufTape_at_inputPos]
  unfold Cfg.inputSymbol
  by_cases h0 : c.inputPos.val = 0
  · have hfin : c.inputPos = 0 := Fin.ext h0
    simp only [h0, ↓reduceDIte]
    simp only [hfin, ↓reduceDIte]
    rfl
  · have hfin : c.inputPos ≠ 0 := fun h => h0 (congrArg Fin.val h)
    by_cases h1 : c.inputPos.val = w.length + 1
    · have hle : ¬(c.inputPos.val ≤ w.length) := by omega
      simp only [h0, hle, ↓reduceDIte]
      simp only [hfin, h1, ↓reduceDIte]
      rfl
    · have hle : c.inputPos.val ≤ w.length := by omega
      simp only [h0, hle, ↓reduceDIte]
      simp only [hfin, h1, ↓reduceDIte]
      rfl

private theorem simCfg_inputSymbol_coin {k : ℕ} {State : Type} {w r : List Bool}
    (c : MultiTapeMachine.Config k Bool State Empty w) {coinIdx : ℕ}
    (hc : coinIdx < r.length)
    (hidx : w.length + 2 + coinIdx ≤ (w.map some ++ [none] ++ r.map some).length + 1) :
    (simCfg (r := r) c coinIdx hidx).inputSymbol = some (some (r[coinIdx]'hc)) := by
  unfold Cfg.inputSymbol simCfg
  dsimp only
  have h0 : (⟨w.length + 2 + coinIdx, Nat.lt_succ_of_le hidx⟩ :
      Fin ((w.map some ++ [none] ++ r.map some).length + 2)) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have h1 : w.length + 2 + coinIdx ≠ (w.map some ++ [none] ++ r.map some).length + 1 := by
    simp; omega
  simp only [h0, h1, ↓reduceDIte]
  congr 1
  rw [List.getElem_append_right (by simp)]
  simp

private theorem simulatePTMOnSep_step_run {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State) {w r : List Bool}
    (c : MultiTapeMachine.Config k Bool State Empty w) (coinIdx : ℕ)
    (hc : coinIdx < r.length)
    (hidx : w.length + 2 + coinIdx ≤ (w.map some ++ [none] ++ r.map some).length + 1)
    (hidx' : w.length + 2 + (coinIdx + 1) ≤ (w.map some ++ [none] ++ r.map some).length + 1)
    (hactive : c.tapes.state.isSome) :
    (simulatePTMOnSep machine).step (simCfg (r := r) c coinIdx hidx) =
      simCfg (r := r) ((machine.withCoin (r[coinIdx]'hc)).step c) (coinIdx + 1) hidx' := by
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp hactive
  have hst' : (simCfg (r := r) c coinIdx hidx).state = some (.run st) := by
    simp [simCfg, hst]
  rw [MultiTapeTM.step_of_state hst', simulatePTMOnSep, MultiTapeTM.tr_ofTr]
  have hcoin_sym : (simCfg (r := r) c coinIdx hidx).inputSymbol = some (some (r[coinIdx]'hc)) :=
    simCfg_inputSymbol_coin c hc hidx
  have hcoin_match : (match (simCfg (r := r) c coinIdx hidx).inputSymbol with
      | some (some true) => true
      | _ => false) = r[coinIdx]'hc := by
    rw [hcoin_sym]; cases r[coinIdx]'hc <;> rfl
  have hwork0 : (simCfg (r := r) c coinIdx hidx).workTapeSymbols 0 =
      bufTape w (c.tapes.inputPos.val : ℤ) := rfl
  have hjoin : ((simCfg (r := r) c coinIdx hidx).workTapeSymbols 0).join =
      c.tapes.inputSymbol := by
    rw [hwork0]; exact bufTape_join_eq_inputSymbol c.tapes
  have hworkB : (fun i : Fin k => ((simCfg (r := r) c coinIdx hidx).workTapeSymbols i.succ).join) =
      c.tapes.workTapeSymbols := by
    funext i
    simp only [Cfg.workTapeSymbols, simCfg, Fin.cons_succ]
    cases c.tapes.workTapes i (c.tapes.workTapePos i) <;> rfl
  have htr_cases : ∃ act f g,
      machine.tr st c.tapes.inputSymbol c.tapes.workTapeSymbols Empty.elim (r[coinIdx]'hc) =
        .step act f g := by
    cases h : machine.tr st c.tapes.inputSymbol c.tapes.workTapeSymbols Empty.elim (r[coinIdx]'hc)
    · exact ⟨_, _, _, rfl⟩
    · rename_i o _; exact o.elim
  obtain ⟨act, f, g, htr⟩ := htr_cases
  have hstep_c : (machine.withCoin (r[coinIdx]'hc)).step c =
      ⟨act.apply c.tapes, Empty.elim⟩ := by
    have heq : c.answerSymbols = Empty.elim := funext fun o => o.elim
    simp only [MultiTapeMachine.step, MultiTapePTM.withCoin, hst, heq, htr]
    exact MultiTapeMachine.Config.ext rfl (funext fun o => o.elim)
  rw [hstep_c]
  simp only [hcoin_match, hjoin, hworkB, htr]
  refine Cfg.ext ?_ (Fin.ext ?_) ?_ ?_ ?_
  · simp [Action.apply, simCfg]
  · simp only [Action.apply_inputPos, simCfg]
    have hv := val_moveInputPos_eq (simCfg (r := r) c coinIdx hidx).inputPos .pos
    simp only [simCfg, SignType.cast] at hv
    have hlt : w.length + 2 + coinIdx < (w.map some ++ [none] ++ r.map some).length + 1 := by
      simp; omega
    omega
  · funext i z
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Action.apply_workTapes, simCfg]
    · simp only [Action.apply_workTapes, simCfg, Fin.cons_succ]
      cases (act.workTapes j).1 with
      | none => rfl
      | some s => simp [Function.update_apply, apply_ite (Option.map some)]
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Action.apply_workTapePos, simCfg, Fin.cons_zero]
      change (c.tapes.inputPos.val : ℤ) + (((match bufTape w (c.tapes.inputPos.val : ℤ) with
        | some none => if act.inputTape = .neg then SignType.zero else act.inputTape
        | none => if act.inputTape = .pos then SignType.zero else act.inputTape
        | some (some _) => act.inputTape : SignType) : ℤ)) =
        ((moveInputPos c.tapes.inputPos act.inputTape).val : ℤ)
      rw [bufTape_at_inputPos]
      have hv := val_moveInputPos_eq c.tapes.inputPos act.inputTape
      have hlt_c := c.tapes.inputPos.isLt
      by_cases h0 : c.tapes.inputPos.val = 0
      · simp only [h0, ↓reduceDIte]
        cases hm : act.inputTape <;> simp [hm, SignType.cast] at hv ⊢ <;> omega
      · by_cases hle : c.tapes.inputPos.val ≤ w.length
        · simp only [h0, hle, ↓reduceDIte]
          cases hm : act.inputTape <;> simp [hm, SignType.cast] at hv ⊢ <;> omega
        · simp only [h0, hle, ↓reduceDIte]
          cases hm : act.inputTape <;> simp [hm, SignType.cast] at hv ⊢ <;> omega
    · simp [Action.apply_workTapePos, simCfg]
  · simp only [Action.apply_output, simCfg]
    cases act.output <;> simp

private theorem simulatePTMOnSep_runFrom_coins {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State) {w r : List Bool}
    (c : MultiTapeMachine.Config k Bool State Empty w) (coinIdx steps : ℕ)
    (hsteps : coinIdx + steps ≤ r.length)
    (hidx : w.length + 2 + coinIdx ≤ (w.map some ++ [none] ++ r.map some).length + 1)
    (hhalt : (machine.runClosedConfigFromCoins ((r.drop coinIdx).take steps) c).tapes.state =
      none) :
    ((simulatePTMOnSep machine).runFrom (simCfg (r := r) c coinIdx hidx) steps).state = none ∧
    ((simulatePTMOnSep machine).runFrom (simCfg (r := r) c coinIdx hidx) steps).output =
      (machine.runClosedConfigFromCoins ((r.drop coinIdx).take steps) c).tapes.output.map some := by
  induction steps generalizing c coinIdx with
  | zero =>
    simp only [List.take_zero, MultiTapePTM.runClosedConfigFromCoins, List.foldl_nil] at hhalt ⊢
    simp [runFrom, simCfg, hhalt]
  | succ steps ih =>
    have hc : coinIdx < r.length := by omega
    have htake : (r.drop coinIdx).take (steps + 1) =
        r[coinIdx]'hc :: (r.drop (coinIdx + 1)).take steps := by
      have hdrop : r.drop coinIdx = r[coinIdx]'hc :: r.drop (coinIdx + 1) := by
        rw [List.drop_eq_getElem_cons hc]
      rw [hdrop, List.take_succ_cons]
    rw [htake] at hhalt ⊢
    cases hst : c.tapes.state with
    | none =>
      have hsim_halt : (simCfg (r := r) c coinIdx hidx).Halted := by
        simp [Cfg.Halted, simCfg, hst]
      have hrun_eq := MultiTapeTM.runFrom_eq_of_halt (simulatePTMOnSep machine)
        (simCfg (r := r) c coinIdx hidx) (τ := 0) (t := steps + 1) (Nat.zero_le (steps + 1))
        hsim_halt
      have hptm_eq : machine.runClosedConfigFromCoins
          (r[coinIdx]'hc :: (r.drop (coinIdx + 1)).take steps) c = c := by
        have hfold_halt : ∀ (cs : List Bool), machine.runClosedConfigFromCoins cs c = c := by
          intro cs
          induction cs with
          | nil => rfl
          | cons b cs ih =>
            have hstep0 : (machine.withCoin b).step c = c := by
              simp [MultiTapeMachine.step, hst]
            change machine.runClosedConfigFromCoins cs ((machine.withCoin b).step c) = c
            rw [hstep0]
            exact ih
        exact hfold_halt _
      rw [hrun_eq, hptm_eq]
      simp [runFrom, simCfg, hst]
    | some st =>
      have hidx' : w.length + 2 + (coinIdx + 1) ≤
          (w.map some ++ [none] ++ r.map some).length + 1 := by
        simp; omega
      have hstep_sim := simulatePTMOnSep_step_run machine c coinIdx hc hidx hidx' (by simp [hst])
      rw [show steps + 1 = 1 + steps by omega, MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one,
        hstep_sim]
      have hfold : machine.runClosedConfigFromCoins
          (r[coinIdx]'hc :: (r.drop (coinIdx + 1)).take steps) c =
          machine.runClosedConfigFromCoins ((r.drop (coinIdx + 1)).take steps)
            ((machine.withCoin (r[coinIdx]'hc)).step c) := rfl
      rw [hfold] at hhalt ⊢
      exact ih ((machine.withCoin (r[coinIdx]'hc)).step c) (coinIdx + 1) (by omega) hidx' hhalt

private def copyPrefixTape (w : List Bool) (j : ℕ) (z : ℤ) : Option (Option Bool) :=
  if z = 0 then some none
  else if 1 ≤ z ∧ z ≤ (j : ℤ) then
    if hlt : (z - 1).toNat < w.length then some (some (w[(z - 1).toNat]'hlt)) else none
  else none

private def copyStateCfg {k : ℕ} {State : Type} (w r : List Bool) (j : ℕ) (hj : j ≤ w.length) :
    Cfg (k + 1) (Option Bool) (SimPTMState State) (w.map some ++ [none] ++ r.map some) where
  state := some .copyW
  inputPos := ⟨j + 1, by simp; omega⟩
  workTapes := Fin.cons (copyPrefixTape w j) (fun _ _ => none)
  workTapePos := Fin.cons ((j + 1 : ℕ) : ℤ) (fun _ => 0)
  output := []

private theorem simulatePTMOnSep_copyW {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State) (w r : List Bool) :
    ∀ j (hj : j ≤ w.length),
      (simulatePTMOnSep machine).runFrom (copyStateCfg (k := k) (State := State) w r 0
        (Nat.zero_le _)) j = copyStateCfg w r j hj := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [runFrom_succ, ih (Nat.le_of_succ_le hj)]
    rw [MultiTapeTM.step_of_state (q := .copyW) rfl, simulatePTMOnSep, MultiTapeTM.tr_ofTr]
    have hinp : (copyStateCfg (k := k) (State := State) w r j (Nat.le_of_succ_le hj)).inputSymbol =
        some (some (w[j]'(by omega))) := by
      unfold Cfg.inputSymbol copyStateCfg
      dsimp only
      have h0 : (⟨j + 1, by simp; omega⟩ :
          Fin ((w.map some ++ [none] ++ r.map some).length + 2)) ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this
      have h1 : j + 1 ≠ (w.map some ++ [none] ++ r.map some).length + 1 := by simp; omega
      simp only [h0, h1, ↓reduceDIte]
      congr 1
      rw [List.getElem_append_left (by simp; omega)]
      rw [List.getElem_append_left (by simp; omega)]
      simp
    simp only [hinp]
    refine Cfg.ext rfl (Fin.ext ?_) ?_ ?_ (by simp [Action.apply_output, copyStateCfg])
    · simp only [Action.apply_inputPos, copyStateCfg]
      have hv := val_moveInputPos_eq (copyStateCfg (k := k) (State := State) w r j
        (Nat.le_of_succ_le hj)).inputPos .pos
      simp only [copyStateCfg, SignType.cast] at hv
      have hlt : j + 1 < (w.map some ++ [none] ++ r.map some).length + 1 := by simp; omega
      omega
    · funext i z
      refine Fin.cases ?_ (fun _ => rfl) i
      simp only [Action.apply_workTapes, copyStateCfg, Fin.cons_zero, Function.update_apply]
      unfold copyPrefixTape
      split_ifs with h1 <;> try omega
      · subst h1; simp
      all_goals rfl
    · funext i
      refine Fin.cases ?_
        (fun _ => by simp [Action.apply_workTapePos, copyStateCfg, SignType.cast]) i
      simp [Action.apply_workTapePos, copyStateCfg, SignType.cast]

private def rewindStateCfg {k : ℕ} {State : Type} (w r : List Bool) (pos : ℕ) :
    Cfg (k + 1) (Option Bool) (SimPTMState State) (w.map some ++ [none] ++ r.map some) where
  state := some .rewindW
  inputPos := ⟨w.length + 2, by simp⟩
  workTapes := Fin.cons (bufTape w) (fun _ _ => none)
  workTapePos := Fin.cons (pos : ℤ) (fun _ => 0)
  output := []

private theorem simulatePTMOnSep_rewindW {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State) (w r : List Bool) :
    ∀ pos, pos ≤ w.length →
      (simulatePTMOnSep machine).runFrom (rewindStateCfg (k := k) (State := State) w r pos) pos =
        rewindStateCfg w r 0 := by
  intro pos
  induction pos with
  | zero => intro _; rfl
  | succ pos ih =>
    intro hpos
    have hsplit : (simulatePTMOnSep machine).runFrom
        (rewindStateCfg (k := k) (State := State) w r (pos + 1)) (pos + 1) =
        (simulatePTMOnSep machine).runFrom
          ((simulatePTMOnSep machine).step
            (rewindStateCfg (k := k) (State := State) w r (pos + 1))) pos := by
      have h1 : (simulatePTMOnSep machine).runFrom
          (rewindStateCfg (k := k) (State := State) w r (pos + 1)) (1 + pos) =
          (simulatePTMOnSep machine).runFrom
            ((simulatePTMOnSep machine).runFrom
              (rewindStateCfg (k := k) (State := State) w r (pos + 1)) 1) pos :=
        MultiTapeTM.runFrom_add _ 1 pos
      rw [Nat.add_comm 1 pos] at h1
      simpa [MultiTapeTM.runFrom_one] using h1
    rw [hsplit]
    have hstep : (simulatePTMOnSep machine).step (rewindStateCfg (k := k) (State := State) w r
        (pos + 1)) = rewindStateCfg w r pos := by
      rw [MultiTapeTM.step_of_state (q := .rewindW) rfl]
      have hw0 : (rewindStateCfg (k := k) (State := State) w r (pos + 1)).workTapeSymbols 0 =
          some (some (w[pos]'(by omega))) := by
        simp only [Cfg.workTapeSymbols, rewindStateCfg, Fin.cons_zero]
        unfold bufTape
        split_ifs with h0 hr
        · omega
        · simp only [Option.some.injEq]
          congr 1
          omega
        · omega
      rw [simulatePTMOnSep, MultiTapeTM.tr_ofTr]
      simp only [hw0]
      refine Cfg.ext rfl (Fin.ext ?_) ?_ ?_ (by simp [Action.apply_output, rewindStateCfg])
      · simp [Action.apply_inputPos, rewindStateCfg]
      · funext i z
        refine Fin.cases ?_ (fun _ => rfl) i
        simp [Action.apply_workTapes, rewindStateCfg]
      · funext i
        refine Fin.cases ?_
          (fun _ => by simp [Action.apply_workTapePos, rewindStateCfg, SignType.cast]) i
        simp [Action.apply_workTapePos, rewindStateCfg, SignType.cast]
    rw [hstep]
    exact ih (Nat.le_of_succ_le hpos)

private theorem simulatePTMOnSep_startup {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State) (w r : List Bool) :
    (simulatePTMOnSep machine).runFrom
        ((simulatePTMOnSep machine).initCfg (w.map some ++ [none] ++ r.map some))
        (2 * w.length + 3) =
      simCfg (r := r) (machine.initialConfig w) 0 (by simp) := by
  have h1 : (simulatePTMOnSep machine).runFrom
      ((simulatePTMOnSep machine).initCfg (w.map some ++ [none] ++ r.map some)) 1 =
      copyStateCfg w r 0 (Nat.zero_le _) := by
    rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state (q := .init) (by
      simp [MultiTapeNTM.initCfg, Cfg.init, simulatePTMOnSep, MultiTapeTM.q₀_ofTr])]
    rw [simulatePTMOnSep, MultiTapeTM.tr_ofTr]
    refine Cfg.ext rfl (Fin.ext ?_) ?_ ?_
      (by simp [Action.apply_output, MultiTapeNTM.initCfg, Cfg.init, copyStateCfg])
    · simp [Action.apply_inputPos, MultiTapeNTM.initCfg, Cfg.init, copyStateCfg]
    · funext i z
      refine Fin.cases ?_ (fun _ => by simp [Action.apply_workTapes, MultiTapeNTM.initCfg,
        Cfg.init, copyStateCfg]) i
      simp only [Action.apply_workTapes, MultiTapeNTM.initCfg, Cfg.init, copyStateCfg,
        Fin.cons_zero, Function.update_apply, copyPrefixTape]
      split_ifs <;> try omega
      all_goals rfl
    · funext i
      refine Fin.cases ?_ (fun _ => by simp [Action.apply_workTapePos, MultiTapeNTM.initCfg,
        Cfg.init, copyStateCfg, SignType.cast]) i
      simp [Action.apply_workTapePos, MultiTapeNTM.initCfg, Cfg.init, copyStateCfg, SignType.cast]
  have h2 : (simulatePTMOnSep machine).step (copyStateCfg (k := k) (State := State) w r w.length
      le_rfl) = rewindStateCfg w r w.length := by
    rw [MultiTapeTM.step_of_state (q := .copyW) rfl, simulatePTMOnSep, MultiTapeTM.tr_ofTr]
    have hinp : (copyStateCfg (k := k) (State := State) w r w.length le_rfl).inputSymbol =
        some none := by
      unfold Cfg.inputSymbol copyStateCfg
      dsimp only
      have h0 : (⟨w.length + 1, by simp⟩ :
          Fin ((w.map some ++ [none] ++ r.map some).length + 2)) ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this
      have h1' : w.length + 1 ≠ (w.map some ++ [none] ++ r.map some).length + 1 := by simp
      simp only [h0, h1', ↓reduceDIte]
      congr 1
      rw [List.getElem_append_left (by simp)]
      rw [List.getElem_append_right (by simp)]
      simp
    simp only [hinp]
    refine Cfg.ext rfl (Fin.ext ?_) ?_ ?_ (by simp [Action.apply_output, copyStateCfg,
      rewindStateCfg])
    · simp only [Action.apply_inputPos, copyStateCfg, rewindStateCfg]
      have hv := val_moveInputPos_eq (copyStateCfg (k := k) (State := State) w r w.length
        le_rfl).inputPos .pos
      simp only [copyStateCfg, SignType.cast] at hv
      have hlt : w.length + 1 < (w.map some ++ [none] ++ r.map some).length + 1 := by simp
      omega
    · funext i z
      refine Fin.cases ?_ (fun _ => rfl) i
      simp only [Action.apply_workTapes, copyStateCfg, rewindStateCfg, Fin.cons_zero]
      unfold copyPrefixTape bufTape
      split_ifs <;> try omega
      all_goals rfl
    · funext i
      refine Fin.cases ?_ (fun _ => by simp [Action.apply_workTapePos, copyStateCfg, rewindStateCfg,
        SignType.cast]) i
      simp [Action.apply_workTapePos, copyStateCfg, rewindStateCfg, SignType.cast]
  have h3 : (simulatePTMOnSep machine).step (rewindStateCfg (k := k) (State := State) w r 0) =
      simCfg (r := r) (machine.initialConfig w) 0 (by simp) := by
    rw [MultiTapeTM.step_of_state (q := .rewindW) rfl, simulatePTMOnSep, MultiTapeTM.tr_ofTr]
    have hw0 : (rewindStateCfg (k := k) (State := State) w r 0).workTapeSymbols 0 = some none := by
      simp [Cfg.workTapeSymbols, rewindStateCfg, bufTape]
    simp only [hw0]
    refine Cfg.ext rfl (Fin.ext ?_) ?_ ?_ (by simp [Action.apply_output, rewindStateCfg, simCfg,
      MultiTapeMachine.initialConfig])
    · simp [Action.apply_inputPos, rewindStateCfg, simCfg]
    · funext i z
      refine Fin.cases ?_ (fun _ => by simp [Action.apply_workTapes, rewindStateCfg, simCfg,
        MultiTapeMachine.initialConfig]) i
      simp [Action.apply_workTapes, rewindStateCfg, simCfg]
    · funext i
      refine Fin.cases ?_ (fun _ => by simp [Action.apply_workTapePos, rewindStateCfg, simCfg,
        MultiTapeMachine.initialConfig, SignType.cast]) i
      simp [Action.apply_workTapePos, rewindStateCfg, simCfg, MultiTapeMachine.initialConfig,
        SignType.cast]
  let tm := simulatePTMOnSep machine
  let c₀ := tm.initCfg (w.map some ++ [none] ++ r.map some)
  have h2' : tm.runFrom (copyStateCfg (k := k) (State := State) w r w.length le_rfl) 1 =
      rewindStateCfg w r w.length := by
    rw [MultiTapeTM.runFrom_one]; exact h2
  calc tm.runFrom c₀ (2 * w.length + 3)
      = tm.runFrom (tm.runFrom (tm.runFrom (tm.runFrom (tm.runFrom c₀ 1)
          w.length) 1) w.length) 1 := by
        rw [show 2 * w.length + 3 = (((1 + w.length) + 1) + w.length) + 1 by omega]
        simp only [MultiTapeTM.runFrom_add]
    _ = tm.runFrom (tm.runFrom (tm.runFrom (tm.runFrom (copyStateCfg w r 0 (Nat.zero_le _))
          w.length) 1) w.length) 1 := by rw [h1]
    _ = tm.runFrom (tm.runFrom (tm.runFrom (copyStateCfg w r w.length le_rfl) 1) w.length) 1 := by
        rw [simulatePTMOnSep_copyW machine w r w.length le_rfl]
    _ = tm.runFrom (tm.runFrom (rewindStateCfg w r w.length) w.length) 1 := by
        rw [h2']
    _ = tm.runFrom (rewindStateCfg w r 0) 1 := by
        rw [simulatePTMOnSep_rewindW machine w r w.length le_rfl]
    _ = simCfg (r := r) (machine.initialConfig w) 0 (by simp) := by
        rw [MultiTapeTM.runFrom_one, h3]

/-- **PPT upper bound on `rK_δ^t`**: for every uniform strict PPT algorithm
`F : List Bool → ProbComp (List Bool)`, there exist a monotone polynomial `pF` (with
`n + 1 ≤ pF.eval n`) and a constant `c` such that whenever `pF.eval z.length ≤ t x.length` and
`δ ≤ ((ProbComp.eval (F z)) x).toReal`, we have `randTimeBounded δ t x ≤ z.length + c`. -/
theorem exists_randTimeBounded_of_isPPTOn {F : List Bool → ProbComp (List Bool)}
    (hF : IsPPTOn encBits encBits F) :
    ∃ (pF : Polynomial ℕ) (c : ℕ),
      (∀ n, n + 1 ≤ pF.eval n) ∧
      Monotone pF.eval ∧
      ∀ {t : ℕ → ℕ} {δ : ℝ} (z x : List Bool),
        pF.eval z.length ≤ t x.length →
        δ ≤ ((ProbComp.eval (F z)) x).toReal →
        randTimeBounded δ t x ≤ (z.length + c : ℕ) := by
  obtain ⟨k, State, hfin, machine, c_m, d_m, hlaw, hhalt⟩ := hF.exists_halting_machine
  have := Fintype.ofFinite (SimPTMState State)
  let eS : SimPTMState State ↪ ℕ :=
    (Fintype.equivFin (SimPTMState State)).toEmbedding.trans Fin.valEmbedding
  let tm := simulatePTMOnSep machine
  let hdr := frame (eDesc (desc eS eOptBool tm))
  let pF : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X + Polynomial.C 3 +
      Polynomial.C c_m * (Polynomial.X + 1) ^ d_m
  refine ⟨pF, hdr.length, fun n => by simp [pF]; omega, pF.monotone_eval,
    fun {t} {δ} z x hstep hprob => ?_⟩
  set B := c_m * (z.length + 1) ^ d_m
  have hpF_eval : pF.eval z.length = 2 * z.length + 3 + B := by simp [pF, B]
  have hstep' : 2 * z.length + 3 + B ≤ t x.length := hpF_eval ▸ hstep
  have hB_le : B ≤ t x.length := by omega
  have hrun_eq : ∀ r : List Bool, r.length = t x.length →
      randUniversalTMRunFor (hdr ++ z) r (t x.length) =
        some (machine.runClosedCoins (r.take B) z) := by
    intro r hr
    rw [randUniversalTMRunFor_eq_ite, unframe_frame_append, decodeDesc_eDesc,
      dropFrame_frame_append, ← map_eOptBool_sep z r,
      simulate_desc eS eOptBool tm (z.map some ++ [none] ++ r.map some) (t x.length)]
    have hcoins_halt : (machine.runClosedConfigFromCoins ((r.drop 0).take B)
        (machine.initialConfig z)).tapes.state = none := by
      have hlen_take : ((r.drop 0).take B).length = B := by simp [hr, hB_le]
      have hmem := machine.runClosedConfigFromCoins_mem_support ((r.drop 0).take B)
        (machine.initialConfig z)
      rw [hlen_take] at hmem
      exact hhalt z _ hmem
    have hrunB := simulatePTMOnSep_runFrom_coins machine (w := z) (r := r)
      (machine.initialConfig z) 0 B (by omega) (by simp) hcoins_halt
    have hstart := simulatePTMOnSep_startup machine z r
    have hrun_at : tm.runFrom (tm.initCfg (z.map some ++ [none] ++ r.map some))
        (2 * z.length + 3 + B) =
        tm.runFrom (simCfg (r := r) (machine.initialConfig z) 0 (by simp)) B := by
      rw [MultiTapeTM.runFrom_add, hstart]
    have hhalted_at : (tm.runFrom (tm.initCfg (z.map some ++ [none] ++ r.map some))
        (2 * z.length + 3 + B)).Halted := by
      rw [Cfg.Halted, hrun_at]; exact hrunB.1
    have hrun_t := MultiTapeTM.runFrom_eq_of_halt tm
      (tm.initCfg (z.map some ++ [none] ++ r.map some)) hstep' hhalted_at
    rw [hrun_t, hrun_at, hrunB.1, hrunB.2]
    dsimp only
    rw [map_ne_zero_eOptBool_some]
    simp [MultiTapePTM.runClosedCoins]
  have hsucc_eq : randSuccessProb (hdr ++ z) (t x.length) x =
      ((ProbComp.eval (F z)) x).toReal := by
    rw [randSuccessProb_eq_uniformList]
    have hFz : ProbComp.eval (F z) =
        (BitString.uniformList B).map (fun coins => machine.runClosedCoins coins z) := by
      have h := hlaw z
      have hid : (⇑encBits : List Bool → List Bool) = id := rfl
      rw [hid, PMF.map_id] at h
      change ProbComp.eval (F z) = (machine.runClosed B z).eval at h
      rw [h, machine.eval_runClosed_eq_map_coins]
    rw [hFz, ← BitString.uniformList_take hB_le, PMF.map_comp]
    have hmap_eq : ((BitString.uniformList (t x.length)).map fun r =>
          decide (randUniversalTMRunFor (hdr ++ z) r (t x.length) = some x)) true =
        ((BitString.uniformList (t x.length)).map
          ((fun coins => machine.runClosedCoins coins z) ∘ List.take B)) x := by
      rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun r => ?_
      by_cases hmem : r ∈ (BitString.uniformList (t x.length)).support
      · have hlen := BitString.length_of_mem_support_uniformList hmem
        rw [hrun_eq r hlen]
        simp [eq_comm]
      · have h0 := (PMF.apply_eq_zero_iff _ _).mpr hmem
        simp [h0]
    rw [hmap_eq]
  refine (randTimeBoundedAt_le_length (hprob.trans_eq hsucc_eq.symm)).trans ?_
  rw [List.length_append, Nat.add_comm]

end CslibFrontier.Computability.Kolmogorov
