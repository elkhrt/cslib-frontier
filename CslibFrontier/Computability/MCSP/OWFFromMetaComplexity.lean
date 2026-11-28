/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.AverageCase
public import CslibFrontier.Computability.Kolmogorov.AverageCase
public import CslibFrontier.Computability.Kolmogorov.KraftChaitin
public import CslibFrontier.Computability.Kolmogorov.PrefixFree
public import CslibFrontier.Computability.Kolmogorov.TimeBounded
public import CslibFrontier.Crypto.Computational.OneWay.CondEPPRG
public import CslibFrontier.Crypto.Computational.OneWay.LiuPass
public import CslibFrontier.Crypto.Computational.OneWay.LiuPassConverse
public import CslibFrontier.Crypto.Computational.OneWay.MCSP
public import CslibFrontier.Crypto.Computational.OneWay.NP
public import CslibFrontier.Crypto.Computational.OneWay.Weak
public import Mathlib.Data.List.TFAE
import CslibFrontier.Computability.Kolmogorov.TimeBounded.Counting
import CslibFrontier.Computability.Kolmogorov.TimeBounded.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Search
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Polynomial
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.Entropy.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.UniformNat
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PPT

/-!
# Time-Bounded Kolmogorov Complexity, Universal Samplers, and One-Way Functions

This module develops a self-contained textbook treatment of the equivalence between average-case
hardness of time-bounded Kolmogorov complexity and the existence of one-way functions, together
with prefix-free step-bounded universal machines, polynomial-time universal samplers,
entropy-preserving samplers, decisional threshold hardness, and meta-complexity consequences.

## Mathematical overview

1. **Universal prefix-free step-bounded machine (`universalPrefixTM`):**
   A program `q : List Bool` is self-delimiting when it has the exact form
   `encodePrefixProgram d w = frame d ++ frame (encNat w.length) ++ w`, consisting of a framed
   multi-tape Turing machine description `d`, a framed canonical binary length header for `w`,
   and the exact `w.length` input bits with no trailing symbols. The set of valid programs is
   prefix-free (`isPrefixFree_validPrefixProgram`), so the clocked universal description method
   `universalPrefixTM` is simultaneously prefix-free (`isPrefixFree_universalPrefixTM`),
   evaluable in polynomial time (`computableInPolyTime_universalPrefixTMRunFor`), satisfies
   Kraft's inequality (`tsum_two_inv_pow_length_universalPrefixTM_le_one`), and yields
   prefix-free time-bounded Kolmogorov complexity `prefixTimeBounded` (`K_pf^t`) and
   `prefixTimeBoundedNat`. Because the length header has logarithmic size `2 * |w|.size + 1`,
   plain and prefix-free time-bounded complexities agree up to `O(log n)` at the exact same step
   budget `t`:
   `timeBoundedAt t x ≤ prefixTimeBoundedAt t x ≤ timeBoundedAt t x + 2 * (K^t(x)).size + 2`.

2. **Polynomial-time universal prefix-free sampler and coding lower bound:**
   On an `L`-bit coin tape `r`, `universalPrefixSample t L r` scans prefixes `r.take i`
   (`i ≤ L`) for the unique halting prefix-free program within `t` steps. Prefix-freeness makes
   this scan unambiguous, polynomial-time computable (`computableInPolyTime_universalPrefixSample`),
   and gives the time-bounded coding lower bound: for every string `x` with
   `prefixTimeBoundedAt t x ≤ L`, the induced universal distribution `universalPrefixDist t L`
   assigns probability at least `2 ^ (-K_pf^t(x))` to `some x`
   (`two_pow_neg_prefixTimeBoundedAt_le_universalPrefixDist`).

3. **Entropy-preserving samplers and threshold distinguishers:**
   `EntropyPreservingSampler S outLen μ α` abstracts deterministic polynomial-time samplers
   `S` mapping `n`-bit seeds conditioned on a nonempty event `E n` to `outLen n`-bit strings
   with Shannon entropy at least `n - α ⌊log₂ n⌋` and distinguishing error at most `μ n` against
   the uniform distribution. Every conditional entropy-preserving PRG is an instance
   (`CondEPPRG.entropyPreservingSampler`), and the identity map is an unconditional witness
   (`entropyPreservingSampler_id`). Any entropy-preserving sampler with stretch
   `n + γ ⌊log₂ n⌋` (`γ ≥ 3`) and error `1 / n^2` induces average-case hardness of `K^t` and
   `K_pf^t` via threshold distinguishers (`uniformList_prefixThreshold_accept_ge`,
   `sampler_prefixThreshold_accept_le`).

4. **Prefix-free universal candidate OWF and search-to-decision equivalence:**
   Because the prefix-free complexity upper bound `maxPrefixComplexity n` exceeds `n` by only
   `2 * (n + copyOverhead).size + copyOverhead + 2 = O(log n)`, planting shortest prefix-free
   programs inside `{0, 1}^{prefixInputSchedule n}` has inverse-polynomial density `Ω(1 / n^3)`.
   Thus mild average-case hardness of `prefixTimeBoundedNat t` directly yields a weak and hence
   strong one-way function (`weakOneWay_reindex_prefixUniversalCore`,
   `exists_oneWay_of_mildlyHardOnAverage_prefixTimeBoundedNat`). Independently, for any function
   `f : List Bool → ℕ` bounded by a polynomial-time unary function `bound`, exact average-case
   hardness `MildlyHardOnAverage f` is equivalent to decisional average-case hardness
   `MildlyHardOnAverageDecision bound f` of deciding `f x ≤ s` on uniform `(x, s)`
   (`mildlyHardOnAverageDecision_iff_mildlyHardOnAverage`).

5. **Unified structural equivalence and MCSP consequences:**
   `exists_oneWay_metacomplexity_tfae` unifies strong OWFs, weak OWFs, plain `K^p` hardness,
   prefix-free `K_pf^p` hardness, prefix-free `O(log n)`-approximation hardness, decisional
   plain and prefix-free threshold hardness, and conditional entropy-preserving samplers into a
   single equivalence, and connects average-case `K^t` / `K_pf^t` hardness to `MCSP ∉ BPP` and
   `SAT ∉ P`.

## Main definitions

* `Cslib.Kolmogorov.encodePrefixProgram`, `Cslib.Kolmogorov.isValidPrefixProgram`,
  `Cslib.Kolmogorov.parsePrefixProgram`: self-delimiting prefix-free program encoding and parser.
* `Cslib.Kolmogorov.DescriptionMethod.universalPrefixTMRunFor`,
  `Cslib.Kolmogorov.DescriptionMethod.universalPrefixTM`: polynomial-time clocked universal
  prefix-free multi-tape description method.
* `Cslib.Kolmogorov.prefixTimeBoundedAt`, `Cslib.Kolmogorov.prefixTimeBounded`,
  `Cslib.Kolmogorov.prefixTimeBoundedNat`: prefix-free time-bounded Kolmogorov complexity.
* `Cslib.Kolmogorov.universalPrefixSample`, `Cslib.Kolmogorov.universalPrefixDist`:
  polynomial-time universal prefix-free sampler and its induced distribution.
* `Cslib.Crypto.EntropyPreservingSampler`: general conditional entropy-preserving pseudorandom
  sampler predicate.
* `Cslib.Crypto.PrefixUniversalOWF.prefixUniversalCore`: prefix-free universal-sampler weak
  one-way function candidate.
* `Cslib.Complexity.MildlyHardOnAverageDecision`: decisional average-case hardness for threshold
  queries `f x ≤ s` on uniform `(x, s)`.

## Main results

* `Cslib.Kolmogorov.DescriptionMethod.isPrefixFree_universalPrefixTM`,
  `Cslib.Kolmogorov.DescriptionMethod.tsum_two_inv_pow_length_universalPrefixTM_le_one`,
  `Cslib.Kolmogorov.DescriptionMethod.computableInPolyTime_universalPrefixTMRunFor`:
  prefix-freeness, Kraft's inequality, and polynomial-time evaluation of `universalPrefixTM`.
* `Cslib.Kolmogorov.timeBoundedAt_le_prefixTimeBoundedAt`,
  `Cslib.Kolmogorov.prefixTimeBoundedAt_le_timeBoundedAt_add`: two-sided `O(log n)` comparison
  between plain and prefix-free time-bounded complexity at the same step budget.
* `Cslib.Kolmogorov.two_pow_neg_prefixTimeBoundedAt_le_universalPrefixDist`: time-bounded
  coding lower bound for the polynomial-time universal prefix-free sampler.
* `Cslib.Crypto.weakOneWay_reindex_prefixUniversalCore`,
  `Cslib.Crypto.exists_oneWay_of_mildlyHardOnAverage_prefixTimeBoundedNat`:
  average-case hardness of prefix-free `K_pf^t` directly implies weak and strong one-way
  functions.
* `Cslib.Complexity.mildlyHardOnAverageDecision_iff_mildlyHardOnAverage`: general
  search-to-decision equivalence for average-case threshold hardness.
* `Cslib.MCSP.exists_oneWay_metacomplexity_tfae`: eight-way structural equivalence connecting
  one-way functions, entropy-preserving samplers, and plain/prefix-free/decisional `K^t`
  average-case hardness.
* `Cslib.MCSP.MCSP_notMem_BPP_of_mildlyHardOnAverage_prefixTimeBoundedNat`,
  `Cslib.MCSP.SAT_notMem_P_of_mildlyHardOnAverage_prefixTimeBoundedNat`: complexity
  separations implied by average-case `K_pf^t` hardness.
-/

public section

/-! ## : Universal Prefix-Free Step-Bounded Machine and `K_pf^t` -/

namespace Cslib.Kolmogorov

open Filter Cslib.Probability Cslib.Probability.PMF
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal
open scoped BigOperators ENNReal

/-- If `frame u₁ ++ r₁` is a prefix of `frame u₂ ++ r₂`, then `u₁ = u₂` and `r₁` is a prefix of
`r₂`. -/
theorem eq_and_prefix_of_frame_append_prefix :
    ∀ {u₁ u₂ r₁ r₂ : List Bool},
      frame u₁ ++ r₁ <+: frame u₂ ++ r₂ → u₁ = u₂ ∧ r₁ <+: r₂
  | [], [], _, _, h => by
    simp only [frame_nil, List.singleton_append, List.cons_prefix_cons, true_and] at h
    exact ⟨rfl, h⟩
  | [], _ :: _, _, _, h => by
    simp [frame_nil, frame_cons] at h
  | _ :: _, [], _, _, h => by
    simp [frame_nil, frame_cons] at h
  | b₁ :: u₁, b₂ :: u₂, r₁, r₂, h => by
    simp only [frame_cons, List.cons_append, List.cons_prefix_cons, true_and] at h
    obtain ⟨rfl, hrest⟩ := h
    obtain ⟨rfl, hr⟩ := eq_and_prefix_of_frame_append_prefix hrest
    exact ⟨rfl, hr⟩

/-- Self-delimiting prefix-free program encoding: a framed machine description `descBits`,
followed by the framed canonical binary encoding of `inputBits.length`, followed by `inputBits`
with no trailing bits. -/
@[expose] def encodePrefixProgram (descBits inputBits : List Bool) : List Bool :=
  frame descBits ++ frame (encNat inputBits.length) ++ inputBits

/-- Exact bit length of `encodePrefixProgram descBits inputBits`:
`2 * |descBits| + 2 * |inputBits|.size + |inputBits| + 2`. -/
theorem length_encodePrefixProgram (descBits inputBits : List Bool) :
    (encodePrefixProgram descBits inputBits).length =
      2 * descBits.length + 2 * inputBits.length.size + inputBits.length + 2 := by
  simp only [encodePrefixProgram, List.length_append, length_frame, encNat_apply,
    ← Nat.size_eq_bits_len]
  omega

/-- Decidable check that `q` is a canonically encoded prefix-free program with no trailing
symbols. -/
@[expose] def isValidPrefixProgram (q : List Bool) : Bool :=
  let d := unframe q
  let rem := dropFrame q
  let lenBits := unframe rem
  let w := dropFrame rem
  (frame d ++ rem == q) && (frame lenBits ++ w == rem) && (encNat w.length == lenBits)

/-- Strict partial parser for `encodePrefixProgram`: returns `some (d, w)` if and only if
`q = encodePrefixProgram d w`. -/
@[expose] def parsePrefixProgram (q : List Bool) : Option (List Bool × List Bool) :=
  if isValidPrefixProgram q then
    some (unframe q, dropFrame (dropFrame q))
  else
    none

/-- `isValidPrefixProgram q = true` if and only if `q` is `encodePrefixProgram d w` for some
`d` and `w`. -/
theorem isValidPrefixProgram_eq_true_iff {q : List Bool} :
    isValidPrefixProgram q = true ↔ ∃ d w : List Bool, q = encodePrefixProgram d w := by
  constructor
  · intro h
    simp only [isValidPrefixProgram, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨unframe q, dropFrame (dropFrame q), ?_⟩
    rw [encodePrefixProgram, List.append_assoc, h3, h2, h1]
  · rintro ⟨d, w, rfl⟩
    simp only [isValidPrefixProgram, encodePrefixProgram, List.append_assoc,
      unframe_frame_append, dropFrame_frame_append, beq_self_eq_true, Bool.and_self]

/-- Evaluating `isValidPrefixProgram` on `encodePrefixProgram d w` always returns `true`. -/
@[simp]
theorem isValidPrefixProgram_encodePrefixProgram (d w : List Bool) :
    isValidPrefixProgram (encodePrefixProgram d w) = true :=
  isValidPrefixProgram_eq_true_iff.mpr ⟨d, w, rfl⟩

/-- The empty word is not a valid prefix-free program. -/
@[simp]
theorem isValidPrefixProgram_nil : isValidPrefixProgram [] = false := by
  decide

/-- `parsePrefixProgram q = some (d, w)` if and only if `q = encodePrefixProgram d w`. -/
theorem parsePrefixProgram_eq_some_iff {q d w : List Bool} :
    parsePrefixProgram q = some (d, w) ↔ q = encodePrefixProgram d w := by
  constructor
  · intro h
    simp only [parsePrefixProgram] at h
    split_ifs at h with hv
    cases h
    simp only [isValidPrefixProgram, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨h1, h2⟩, h3⟩ := hv
    rw [encodePrefixProgram, List.append_assoc, h3, h2, h1]
  · rintro rfl
    rw [parsePrefixProgram, isValidPrefixProgram_encodePrefixProgram]
    simp only [↓reduceIte, encodePrefixProgram, List.append_assoc, unframe_frame_append,
      dropFrame_frame_append]

/-- `parsePrefixProgram` is an exact left inverse of `encodePrefixProgram`. -/
@[simp]
theorem parsePrefixProgram_encodePrefixProgram (d w : List Bool) :
    parsePrefixProgram (encodePrefixProgram d w) = some (d, w) :=
  parsePrefixProgram_eq_some_iff.mpr rfl

/-- `encodePrefixProgram` is injective in both arguments. -/
theorem encodePrefixProgram_injective {d₁ d₂ w₁ w₂ : List Bool}
    (h : encodePrefixProgram d₁ w₁ = encodePrefixProgram d₂ w₂) :
    d₁ = d₂ ∧ w₁ = w₂ := by
  have hp := congrArg parsePrefixProgram h
  simp only [parsePrefixProgram_encodePrefixProgram, Option.some.injEq, Prod.mk.injEq] at hp
  exact hp

/-- **Prefix-freeness of valid prefix-free programs:** no valid `encodePrefixProgram` word is a
strict prefix of another. -/
theorem isPrefixFree_validPrefixProgram :
    InformationTheory.IsPrefixFree {q : List Bool | isValidPrefixProgram q = true} := by
  intro q₁ hq₁ q₂ hq₂ hpref
  obtain ⟨d₁, w₁, rfl⟩ := isValidPrefixProgram_eq_true_iff.mp hq₁
  obtain ⟨d₂, w₂, rfl⟩ := isValidPrefixProgram_eq_true_iff.mp hq₂
  rw [encodePrefixProgram, encodePrefixProgram, List.append_assoc, List.append_assoc] at hpref
  obtain ⟨rfl, hrem⟩ := eq_and_prefix_of_frame_append_prefix hpref
  obtain ⟨hlen_enc, hw_pref⟩ := eq_and_prefix_of_frame_append_prefix hrem
  have hlen : w₁.length = w₂.length := encNat.injective hlen_enc
  have hw_eq : w₁ = w₂ := hw_pref.eq_of_length hlen
  rw [hw_eq]

/-- Appending any nonempty suffix to a valid prefix-free program yields an invalid program. -/
theorem isValidPrefixProgram_encodePrefixProgram_append_eq_false {d w s : List Bool}
    (hs : s ≠ []) :
    isValidPrefixProgram (encodePrefixProgram d w ++ s) = false := by
  cases hv : isValidPrefixProgram (encodePrefixProgram d w ++ s)
  · rfl
  · exfalso
    have heq := isPrefixFree_validPrefixProgram (encodePrefixProgram d w)
      (isValidPrefixProgram_encodePrefixProgram d w) (encodePrefixProgram d w ++ s) hv
      (List.prefix_append _ _)
    have hlen := congrArg List.length heq
    rw [List.length_append] at hlen
    exact hs (List.eq_nil_of_length_eq_zero (by omega))

/-- Concrete boundary witness: distinct valid prefix-free programs are prefix-disjoint. -/
theorem prefixDisjoint_encodePrefixProgram_witness :
    PrefixDisjoint (encodePrefixProgram [] [false]) (encodePrefixProgram [] [false, true]) := by
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · have h := isPrefixFree_validPrefixProgram _ (isValidPrefixProgram_encodePrefixProgram _ _)
      _ (isValidPrefixProgram_encodePrefixProgram _ _) hp
    have := (encodePrefixProgram_injective h).2
    simp at this
  · have h := isPrefixFree_validPrefixProgram _ (isValidPrefixProgram_encodePrefixProgram _ _)
      _ (isValidPrefixProgram_encodePrefixProgram _ _) hp
    have := (encodePrefixProgram_injective h).2
    simp at this

/-- Polynomial-time certificate for `isValidPrefixProgram`. -/
@[fun_prop]
theorem computableInPolyTime_isValidPrefixProgram :
    ComputableInPolyTime isValidPrefixProgram encBits encBool := by
  have hid : ComputableInPolyTime (fun q : List Bool => q) encBits encBits :=
    ComputableInPolyTime.id'
  have hd : ComputableInPolyTime unframe encBits encBits := ComputableInPolyTime.unframe
  have hrem : ComputableInPolyTime dropFrame encBits encBits := ComputableInPolyTime.dropFrame
  have hlenBits : ComputableInPolyTime (fun q : List Bool => unframe (dropFrame q))
      encBits encBits := hd.comp hrem
  have hw : ComputableInPolyTime (fun q : List Bool => dropFrame (dropFrame q))
      encBits encBits := hrem.comp hrem
  have hc1 : ComputableInPolyTime (fun q : List Bool => frame (unframe q) ++ dropFrame q == q)
      encBits encBool :=
    (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.frame.comp hd) hrem).beq hid
  have hc2 : ComputableInPolyTime
      (fun q : List Bool => frame (unframe (dropFrame q)) ++ dropFrame (dropFrame q) == dropFrame q)
      encBits encBool :=
    (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.frame.comp hlenBits) hw).beq hrem
  have hencLen : ComputableInPolyTime
      (fun q : List Bool => encNat (dropFrame (dropFrame q)).length) encBits encBits :=
    (ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.encoding_length encBits).comp hw)).of_enc_eq fun _ => rfl
  have hc3 : ComputableInPolyTime
      (fun q : List Bool => encNat (dropFrame (dropFrame q)).length == unframe (dropFrame q))
      encBits encBool :=
    hencLen.beq hlenBits
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hc1 hc2) hc3

namespace DescriptionMethod

/-- Clocked evaluation of a binary program `q` for `t` steps under the universal prefix-free
multi-tape machine: rejects invalid programs with `none`, and on `encodePrefixProgram d w`
simulates `decodeDesc d` on `w` for `t` steps. -/
@[expose] def universalPrefixTMRunFor (q : List Bool) (t : ℕ) : Option (List Bool) :=
  if isValidPrefixProgram q then
    universalTMRunFor (frame (unframe q) ++ dropFrame (dropFrame q)) t
  else
    none

/-- On a valid encoded prefix-free program `encodePrefixProgram d w`, `universalPrefixTMRunFor`
reduces directly to `universalTMRunFor (frame d ++ w) t`. -/
@[simp]
theorem universalPrefixTMRunFor_encodePrefixProgram (d w : List Bool) (t : ℕ) :
    universalPrefixTMRunFor (encodePrefixProgram d w) t =
      universalTMRunFor (frame d ++ w) t := by
  rw [universalPrefixTMRunFor, isValidPrefixProgram_encodePrefixProgram]
  simp only [↓reduceIte, encodePrefixProgram, List.append_assoc, unframe_frame_append,
    dropFrame_frame_append]

/-- Running `universalPrefixTMRunFor` for `0` steps always returns `none`. -/
@[simp]
theorem universalPrefixTMRunFor_zero (q : List Bool) : universalPrefixTMRunFor q 0 = none := by
  unfold universalPrefixTMRunFor
  split_ifs <;> simp

/-- Running `universalPrefixTMRunFor` on the empty program always returns `none`. -/
@[simp]
theorem universalPrefixTMRunFor_nil (t : ℕ) : universalPrefixTMRunFor [] t = none := by
  simp [universalPrefixTMRunFor]

/-- Step monotonicity of `universalPrefixTMRunFor`. -/
theorem universalPrefixTMRunFor_mono (q : List Bool) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) {x : List Bool}
    (h : x ∈ universalPrefixTMRunFor q t₁) :
    x ∈ universalPrefixTMRunFor q t₂ := by
  unfold universalPrefixTMRunFor at h ⊢
  split_ifs at h ⊢
  · exact universalTMRunFor_mono _ ht h
  · simp at h

/-- Any program returning `some x` under `universalPrefixTMRunFor` is valid. -/
theorem isValidPrefixProgram_of_mem_universalPrefixTMRunFor {q x : List Bool} {t : ℕ}
    (h : x ∈ universalPrefixTMRunFor q t) :
    isValidPrefixProgram q = true := by
  unfold universalPrefixTMRunFor at h
  split_ifs at h with hv
  · exact hv
  · simp at h

/-- **Polynomial-time evaluation of `universalPrefixTMRunFor`:** evaluating the prefix-free
universal machine on a program `q` and unary step budget `t` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_universalPrefixTMRunFor :
    ComputableInPolyTime (fun qt : List Bool × ℕ => universalPrefixTMRunFor qt.1 qt.2)
      (encPair encBits encUnary) (encOption encBits) := by
  have hq := ComputableInPolyTime.fst encBits encUnary
  have ht := ComputableInPolyTime.snd encBits encUnary
  have hv := computableInPolyTime_isValidPrefixProgram.comp hq
  have hprog : ComputableInPolyTime
      (fun qt : List Bool × ℕ => frame (unframe qt.1) ++ dropFrame (dropFrame qt.1))
      (encPair encBits encUnary) encBits :=
    ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.frame.comp (ComputableInPolyTime.unframe.comp hq))
      (ComputableInPolyTime.dropFrame.comp (ComputableInPolyTime.dropFrame.comp hq))
  have hrun := computableInPolyTime_universalTMRunFor.comp (hprog.prod ht)
  exact ComputableInPolyTime.ite' hv hrun (ComputableInPolyTime.const none)

/-- **The universal prefix-free step-bounded multi-tape description method
(`universalPrefixTM`).** -/
@[expose] def universalPrefixTM : DescriptionMethod (List Bool) where
  run q := ⟨universalPrefixTMRunFor q, fun t _ hx => universalPrefixTMRunFor_mono q t.le_succ hx⟩

/-- `(universalPrefixTM.run q).runFor t` is `universalPrefixTMRunFor q t`. -/
@[simp]
theorem universalPrefixTM_runFor (q : List Bool) (t : ℕ) :
    (universalPrefixTM.run q).runFor t = universalPrefixTMRunFor q t :=
  rfl

/-- Every halting program of `universalPrefixTM` is a valid self-delimiting prefix program. -/
theorem isValidPrefixProgram_of_mem_haltingSet_universalPrefixTM {q : List Bool}
    (hq : q ∈ universalPrefixTM.haltingSet) :
    isValidPrefixProgram q = true := by
  obtain ⟨x, hx⟩ := hq
  obtain ⟨t, ht⟩ := produces_iff_exists_mem_runFor.mp hx
  exact isValidPrefixProgram_of_mem_universalPrefixTMRunFor ht

/-- **`universalPrefixTM` is prefix-free.** -/
theorem isPrefixFree_universalPrefixTM : universalPrefixTM.IsPrefixFree :=
  isPrefixFree_validPrefixProgram.anti fun _ hq =>
    isValidPrefixProgram_of_mem_haltingSet_universalPrefixTM hq

/-- **Kraft's inequality for `universalPrefixTM` (infinite sum form):** the binary Kraft sum over
all halting programs of `universalPrefixTM` is at most `1`. -/
theorem tsum_two_inv_pow_length_universalPrefixTM_le_one :
    ∑' q : universalPrefixTM.haltingSet, (2 : ℝ)⁻¹ ^ (q : List Bool).length ≤ 1 := by
  simpa only [Fintype.card_bool, Nat.cast_ofNat, one_div] using
    isPrefixFree_universalPrefixTM.tsum_one_div_card_pow_length_le_one

/-- **Kraft's inequality for `universalPrefixTM` (finite subset form):** any finite set `S` of
programs halting under `universalPrefixTM` satisfies `∑ q ∈ S, 2⁻¹ ^ |q| ≤ 1`. -/
theorem finsetSum_two_inv_pow_length_universalPrefixTM_le_one {S : Finset (List Bool)}
    (hS : (S : Set (List Bool)) ⊆ universalPrefixTM.haltingSet) :
    ∑ q ∈ S, (2 : ℝ)⁻¹ ^ q.length ≤ 1 := by
  simpa only [Fintype.card_bool, Nat.cast_ofNat, one_div] using
    (isPrefixFree_universalPrefixTM.anti hS).finsetSum_one_div_card_pow_length_le_one

end DescriptionMethod

open DescriptionMethod

/-! ### Prefix-free time-bounded Kolmogorov complexity (`K_pf^t`) -/

/-- Step-indexed prefix-free time-bounded Kolmogorov complexity `K_pf^t(x)` at step budget `t`,
in `ℕ∞`. -/
@[expose] noncomputable def prefixTimeBoundedAt (t : ℕ) (x : List Bool) : ℕ∞ :=
  universalPrefixTM.etimeBoundedComplexity t x

/-- Function-indexed prefix-free time-bounded Kolmogorov complexity `K_pf^t(x)` at step budget
`t |x|`, in `ℕ∞`. -/
@[expose] noncomputable def prefixTimeBounded (t : ℕ → ℕ) (x : List Bool) : ℕ∞ :=
  prefixTimeBoundedAt (t x.length) x

/-- Natural-number wrapper for `prefixTimeBounded t x`. -/
@[expose] noncomputable def prefixTimeBoundedNat (t : ℕ → ℕ) (x : List Bool) : ℕ :=
  (prefixTimeBounded t x).toNat

@[simp]
theorem prefixTimeBounded_eq_prefixTimeBoundedAt (t : ℕ → ℕ) (x : List Bool) :
    prefixTimeBounded t x = prefixTimeBoundedAt (t x.length) x :=
  rfl

@[simp]
theorem prefixTimeBoundedAt_zero (x : List Bool) : prefixTimeBoundedAt 0 x = ⊤ := by
  rw [prefixTimeBoundedAt, etimeBoundedComplexity_eq_top_iff]
  intro q
  simp

theorem prefixTimeBoundedAt_le_natCast_iff {t : ℕ} {x : List Bool} {k : ℕ} :
    prefixTimeBoundedAt t x ≤ k ↔
      ∃ q : List Bool, q.length ≤ k ∧ x ∈ (universalPrefixTM.run q).runFor t :=
  etimeBoundedComplexity_le_natCast_iff

theorem prefixTimeBounded_le_natCast_iff {t : ℕ → ℕ} {x : List Bool} {k : ℕ} :
    prefixTimeBounded t x ≤ k ↔
      ∃ q : List Bool, q.length ≤ k ∧ x ∈ (universalPrefixTM.run q).runFor (t x.length) :=
  prefixTimeBoundedAt_le_natCast_iff

theorem prefixTimeBoundedAt_anti {t₁ t₂ : ℕ} {x : List Bool} (h : t₁ ≤ t₂) :
    prefixTimeBoundedAt t₂ x ≤ prefixTimeBoundedAt t₁ x :=
  universalPrefixTM.etimeBoundedComplexity_antitone x h

theorem prefixTimeBounded_anti {t₁ t₂ : ℕ → ℕ} (h : t₁ ≤ t₂) (x : List Bool) :
    prefixTimeBounded t₂ x ≤ prefixTimeBounded t₁ x :=
  prefixTimeBoundedAt_anti (h x.length)

theorem natCast_prefixTimeBoundedNat {t : ℕ → ℕ} {x : List Bool}
    (h : prefixTimeBounded t x ≠ ⊤) :
    (prefixTimeBoundedNat t x : ℕ∞) = prefixTimeBounded t x :=
  ENat.natCast_toNat h

theorem prefixTimeBoundedNat_le_iff {t : ℕ → ℕ} {x : List Bool} {k : ℕ}
    (h : prefixTimeBounded t x ≠ ⊤) :
    prefixTimeBoundedNat t x ≤ k ↔ prefixTimeBounded t x ≤ k := by
  rw [← ENat.natCast_le_natCast, natCast_prefixTimeBoundedNat h]

theorem exists_length_eq_prefixTimeBoundedAt {t : ℕ} {x : List Bool}
    (h : prefixTimeBoundedAt t x ≠ ⊤) :
    ∃ q : List Bool,
      x ∈ (universalPrefixTM.run q).runFor t ∧ q.length = (prefixTimeBoundedAt t x).toNat := by
  obtain ⟨q, hq, hlen⟩ := exists_length_eq_etimeBoundedComplexity h
  refine ⟨q, hq, ?_⟩
  exact ENat.natCast_inj.mp (hlen.trans (ENat.natCast_toNat h).symm)

theorem exists_length_eq_prefixTimeBoundedNat {t : ℕ → ℕ} {x : List Bool}
    (h : prefixTimeBounded t x ≠ ⊤) :
    ∃ q : List Bool,
      x ∈ (universalPrefixTM.run q).runFor (t x.length) ∧ q.length = prefixTimeBoundedNat t x :=
  exists_length_eq_prefixTimeBoundedAt h

/-! ### Exact two-sided comparison between plain `K^t` and prefix-free `K_pf^t` -/

private theorem length_frame_unframe_add_dropFrame_le :
    ∀ p : List Bool, (frame (unframe p)).length + (dropFrame p).length ≤ p.length + 1
  | [] => by simp [unframe, dropFrame]
  | [false] => by simp [unframe, dropFrame]
  | [true] => by simp [unframe, dropFrame]
  | false :: v => by
    simp only [unframe, dropFrame, frame_nil, List.length_cons, List.length_nil]
    omega
  | true :: b :: v => by
    have ih := length_frame_unframe_add_dropFrame_le v
    simp only [unframe, dropFrame, frame_cons, List.length_cons] at ih ⊢
    omega

private theorem length_dropFrame_le : ∀ p : List Bool, (dropFrame p).length ≤ p.length
  | [] => by simp [dropFrame]
  | [false] => by simp [dropFrame]
  | [true] => by simp [dropFrame]
  | false :: v => by simp [dropFrame]
  | true :: _ :: v => by
    have ih := length_dropFrame_le v
    simp only [dropFrame, List.length_cons] at ih ⊢
    omega

/-- **Lower bound (`K^t(x) ≤ K_pf^t(x)` with zero additive overhead):** every prefix-free program
for `universalPrefixTM` strips its length header to a shorter-or-equal plain program for
`universalTM` running in the exact same step budget `t`. -/
theorem timeBoundedAt_le_prefixTimeBoundedAt (t : ℕ) (x : List Bool) :
    timeBoundedAt t x ≤ prefixTimeBoundedAt t x := by
  refine le_iInf₂ fun q hq => ?_
  have hv := isValidPrefixProgram_of_mem_universalPrefixTMRunFor hq
  obtain ⟨d, w, rfl⟩ := isValidPrefixProgram_eq_true_iff.mp hv
  rw [universalPrefixTM_runFor, universalPrefixTMRunFor_encodePrefixProgram] at hq
  have hle : timeBoundedAt t x ≤ (frame d ++ w).length :=
    etimeBoundedComplexity_le_length (M := universalTM) hq
  refine hle.trans (Nat.cast_le.mpr ?_)
  simp only [encodePrefixProgram, List.length_append]
  omega

/-- Function-indexed lower bound `timeBounded t x ≤ prefixTimeBounded t x`. -/
theorem timeBounded_le_prefixTimeBounded (t : ℕ → ℕ) (x : List Bool) :
    timeBounded t x ≤ prefixTimeBounded t x :=
  timeBoundedAt_le_prefixTimeBoundedAt (t x.length) x

/-- **Upper bound (`K_pf^t(x) ≤ K^t(x) + 2 · size(K^t(x)) + 2`):** any plain program `p` of
length at most `k` outputting `x` in `t` steps re-encodes into a prefix-free program of length
at most `k + 2 * k.size + 2` outputting `x` in the exact same step budget `t`. -/
theorem prefixTimeBoundedAt_le_of_timeBoundedAt_le {t k : ℕ} {x : List Bool}
    (h : timeBoundedAt t x ≤ k) :
    prefixTimeBoundedAt t x ≤ (k + 2 * k.size + 2 : ℕ) := by
  obtain ⟨p, hplen, hp⟩ := timeBoundedAt_le_natCast_iff.mp h
  let d := unframe p
  let w := dropFrame p
  let q := encodePrefixProgram d w
  have hrun : x ∈ (universalPrefixTM.run q).runFor t := by
    rw [universalPrefixTM_runFor, universalPrefixTMRunFor_encodePrefixProgram]
    simpa only [universalTM_runFor, universalTMRunFor, unframe_frame_append,
      dropFrame_frame_append, d, w] using hp
  have hw_le : w.length ≤ k := (length_dropFrame_le p).trans hplen
  have hsize_le : w.length.size ≤ k.size :=
    Nat.size_le.mpr (hw_le.trans_lt (Nat.lt_size_self k))
  have hq_len : q.length ≤ k + 2 * k.size + 2 := by
    have hfd := length_frame_unframe_add_dropFrame_le p
    rw [length_frame] at hfd
    rw [show q = encodePrefixProgram d w from rfl, length_encodePrefixProgram]
    dsimp only [d, w] at hsize_le ⊢
    omega
  exact (etimeBoundedComplexity_le_length hrun).trans (Nat.cast_le.mpr hq_len)

/-- Explicit `ℕ∞` two-sided comparison whenever `timeBoundedAt t x ≠ ⊤`. -/
theorem prefixTimeBoundedAt_le_timeBoundedAt_add {t : ℕ} {x : List Bool}
    (h : timeBoundedAt t x ≠ ⊤) :
    prefixTimeBoundedAt t x ≤
      timeBoundedAt t x + (2 * (timeBoundedAt t x).toNat.size + 2 : ℕ) := by
  have hle : timeBoundedAt t x ≤ ((timeBoundedAt t x).toNat : ℕ∞) := (ENat.natCast_toNat h).ge
  have hup := prefixTimeBoundedAt_le_of_timeBoundedAt_le hle
  rw [Nat.add_assoc, Nat.cast_add, ENat.natCast_toNat h] at hup
  exact hup

/-- Explicit natural-number upper bound on `prefixTimeBoundedNat t x` for `t |x| ≥ |x| + 1`. -/
@[expose] noncomputable def maxPrefixComplexity (n : ℕ) : ℕ :=
  n + copyOverhead + 2 * (n + copyOverhead).size + 2

/-- Whenever `x.length + 1 ≤ t`, `prefixTimeBoundedAt t x ≤ maxPrefixComplexity x.length`. -/
theorem prefixTimeBoundedAt_le_maxPrefixComplexity {t : ℕ} {x : List Bool}
    (ht : x.length + 1 ≤ t) :
    prefixTimeBoundedAt t x ≤ (maxPrefixComplexity x.length : ℕ) :=
  prefixTimeBoundedAt_le_of_timeBoundedAt_le (timeBoundedAt_le_length_add ht)

/-- Whenever `x.length + 1 ≤ t x.length`, `prefixTimeBounded t x` is finite. -/
theorem prefixTimeBounded_ne_top {t : ℕ → ℕ} {x : List Bool} (ht : x.length + 1 ≤ t x.length) :
    prefixTimeBounded t x ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top _) (prefixTimeBoundedAt_le_maxPrefixComplexity ht)

/-- Natural-number upper bound `prefixTimeBoundedNat t x ≤ maxPrefixComplexity x.length`. -/
theorem prefixTimeBoundedNat_le_maxPrefixComplexity {t : ℕ → ℕ} {x : List Bool}
    (ht : x.length + 1 ≤ t x.length) :
    prefixTimeBoundedNat t x ≤ maxPrefixComplexity x.length :=
  (prefixTimeBoundedNat_le_iff (prefixTimeBounded_ne_top ht)).mpr
    (prefixTimeBoundedAt_le_maxPrefixComplexity ht)

/-- Natural-number two-sided comparison between `timeBoundedNat t x` and
`prefixTimeBoundedNat t x` whenever `x.length + 1 ≤ t x.length`. -/
theorem timeBoundedNat_le_prefixTimeBoundedNat {t : ℕ → ℕ} {x : List Bool}
    (ht : x.length + 1 ≤ t x.length) :
    timeBoundedNat t x ≤ prefixTimeBoundedNat t x := by
  rw [← ENat.natCast_le_natCast, natCast_timeBoundedNat (timeBounded_ne_top ht),
    natCast_prefixTimeBoundedNat (prefixTimeBounded_ne_top ht)]
  exact timeBounded_le_prefixTimeBounded t x

/-- Natural-number upper comparison:
`prefixTimeBoundedNat t x ≤ timeBoundedNat t x + 2 * (x.length + copyOverhead).size + 2`. -/
theorem prefixTimeBoundedNat_le_timeBoundedNat_add {t : ℕ → ℕ} {x : List Bool}
    (ht : x.length + 1 ≤ t x.length) :
    prefixTimeBoundedNat t x ≤
      timeBoundedNat t x + 2 * (x.length + copyOverhead).size + 2 := by
  have hkt_le : timeBoundedNat t x ≤ x.length + copyOverhead := timeBoundedNat_le_length_add ht
  have hsize_le : (timeBoundedNat t x).size ≤ (x.length + copyOverhead).size :=
    Nat.size_le.mpr (hkt_le.trans_lt (Nat.lt_size_self _))
  have h1 : timeBounded t x ≤ (timeBoundedNat t x : ℕ∞) :=
    (natCast_timeBoundedNat (timeBounded_ne_top ht)).ge
  have h2 := prefixTimeBoundedAt_le_of_timeBoundedAt_le h1
  have h3 := (prefixTimeBoundedNat_le_iff (prefixTimeBounded_ne_top ht)).mpr h2
  omega

/-- **Clock-preserving prefix-free simulation of any binary `MultiTapeTM`:** for every
finite-state binary multi-tape Turing machine `tm`, there is a constant `c` such that whenever
`tm` computes `x` from `w` within `t` steps, `prefixTimeBoundedAt t x ≤ |w| + 2 * |w|.size + c`. -/
theorem exists_prefixTimeBoundedAt_le_ofMultiTapeTM {k : ℕ} {State : Type} [Finite State]
    (tm : MultiTapeTM k Bool State) :
    ∃ c : ℕ, ∀ (t : ℕ) (w x : List Bool),
      tm.RunsInTime w t → tm.Computes w x →
        prefixTimeBoundedAt t x ≤ (w.length + 2 * w.length.size + c : ℕ) := by
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let d := eDesc (desc eS eBit tm)
  refine ⟨2 * d.length + 2, fun t w x htime hcomp => ?_⟩
  let q := encodePrefixProgram d w
  have hmem : x ∈ (universalPrefixTM.run q).runFor t := by
    rw [universalPrefixTM_runFor, universalPrefixTMRunFor_encodePrefixProgram,
      universalTMRunFor_frame_eDesc_append]
    exact mem_ofMultiTapeTM_runFor_iff.mpr ⟨htime, hcomp⟩
  refine (etimeBoundedComplexity_le_length hmem).trans (Nat.cast_le.mpr ?_)
  rw [length_encodePrefixProgram]
  omega

/-- **Prefix-free compression bound for polynomial-time generators/samplers:** for any
polynomial-time function `G : List Bool → List Bool`, there exist a monotone polynomial `pG`
(with `n + 1 ≤ pG.eval n`) and a constant `c` such that whenever
`pG.eval z.length ≤ t (G z).length`, `prefixTimeBounded t (G z) ≤ |z| + 2 * |z|.size + c`. -/
theorem exists_prefixTimeBounded_of_computableInPolyTime {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) :
    ∃ (pG : Polynomial ℕ) (c : ℕ),
      (∀ n, n + 1 ≤ pG.eval n) ∧
      Monotone pG.eval ∧
      ∀ {t : ℕ → ℕ} (z : List Bool), pG.eval z.length ≤ t (G z).length →
        prefixTimeBounded t (G z) ≤ (z.length + 2 * z.length.size + c : ℕ) := by
  obtain ⟨tG, sG, htG, _, k, State, hfin, tm, htm⟩ := hG
  obtain ⟨pG, hpG⟩ := htG.exists_polynomial_le
  obtain ⟨c, hc⟩ := exists_prefixTimeBoundedAt_le_ofMultiTapeTM tm
  refine ⟨pG, c, fun n => (hpG n).1, pG.monotone_eval, fun {t} z hstep => ?_⟩
  have hcomp := htm z
  have hst : tG z.length ≤ t (G z).length := (hpG z.length).2.trans hstep
  exact (prefixTimeBoundedAt_anti hst).trans (hc (tG z.length) z (G z) hcomp.2.1 hcomp.1)

/-! ### Incompressibility and uniform counting for `prefixTimeBounded` -/

/-- Fewer than `2 ^ r` strings of length `n` have `prefixTimeBounded t x < r`. -/
theorem encard_setOf_prefixTimeBounded_lt (t : ℕ → ℕ) (n r : ℕ) :
    {x : List Bool | x.length = n ∧ prefixTimeBounded t x < r}.encard < 2 ^ r := by
  refine (Set.encard_le_encard ?_).trans_lt
    (universalPrefixTM.encard_setOf_etimeBoundedComplexity_lt (t n) r)
  rintro x ⟨rfl, hx⟩
  exact hx

/-- **Existence of `K_pf^t`-incompressible strings:** for every length `n`, some `n`-bit string
satisfies `n ≤ prefixTimeBounded t x` simultaneously for every time bound `t`. -/
theorem exists_length_eq_forall_le_prefixTimeBounded (n : ℕ) :
    ∃ x : List Bool, x.length = n ∧ ∀ t : ℕ → ℕ, (n : ℕ∞) ≤ prefixTimeBounded t x := by
  obtain ⟨x, hx, hall⟩ := universalPrefixTM.exists_length_eq_forall_le_etimeBoundedComplexity n
  exact ⟨x, hx, fun t => hall (t x.length)⟩

/-- Fewer than `2 ^ r` bitstrings of length `n` have `prefixTimeBoundedNat t (List.ofFn x) < r`
whenever `n + 1 ≤ t n`. -/
theorem card_filter_prefixTimeBoundedNat_lt {t : ℕ → ℕ} {n : ℕ} (ht : n + 1 ≤ t n) (r : ℕ) :
    ((Finset.univ : Finset (BitString n)).filter fun x =>
      prefixTimeBoundedNat t (List.ofFn x) < r).card < 2 ^ r := by
  refine (Finset.card_le_card fun x hx => ?_).trans_lt
    (card_filter_timeBoundedNat_lt ht r)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact (timeBoundedNat_le_prefixTimeBoundedNat (by simpa [List.length_ofFn] using ht)).trans_lt hx

/-- Probability that a uniformly random `n`-bit string has `prefixTimeBoundedNat t x < n - k` is
at most `2 ^ (-k)`. -/
theorem sum_uniform_prefixTimeBoundedNat_lt_le {t : ℕ → ℕ} {n : ℕ} (ht : n + 1 ≤ t n) (k : ℕ) :
    (∑ x : BitString n, (PMF.uniformOfFintype (BitString n) x).toReal *
      if prefixTimeBoundedNat t (List.ofFn x) < n - k then (1 : ℝ) else 0) ≤
      (2 : ℝ) ^ (-(k : ℝ)) := by
  refine (Finset.sum_le_sum fun x _ => ?_).trans (sum_uniform_timeBoundedNat_lt_le ht k)
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    exact h2 ((timeBoundedNat_le_prefixTimeBoundedNat
      (by simpa [List.length_ofFn] using ht)).trans_lt h1)
  · norm_num
  · exact le_rfl

/-! ## : Polynomial-Time Universal Prefix-Free Sampler and Coding Lower Bound -/

/-- The unique halting prefix length `≤ L` on coin tape `r` under `universalPrefixTM` at step
budget `t`, or `0` if no prefix of length `≤ L` halts. -/
@[expose] def universalPrefixHaltLen (t L : ℕ) (r : List Bool) : ℕ :=
  Nat.findGreatest (fun i => (universalPrefixTMRunFor (r.take i) t).isSome = true) L

/-- **Polynomial-time universal prefix-free sampler:** on coin tape `r` of length `L`, returns
the output of the unique halting prefix `r.take i` (`i ≤ L`) under `universalPrefixTM` within
`t` steps, or `none` if no prefix halts. -/
@[expose] def universalPrefixSample (t L : ℕ) (r : List Bool) : Option (List Bool) :=
  universalPrefixTMRunFor (r.take (universalPrefixHaltLen t L r)) t

/-- Prefix-freeness guarantees that at most one prefix of `r` halts under `universalPrefixTM`. -/
theorem eq_of_universalPrefixTMRunFor_take_isSome {t i₁ i₂ : ℕ} {r : List Bool}
    (h₁ : (universalPrefixTMRunFor (r.take i₁) t).isSome = true)
    (h₂ : (universalPrefixTMRunFor (r.take i₂) t).isSome = true)
    (hi₁ : i₁ ≤ r.length) (hi₂ : i₂ ≤ r.length) :
    i₁ = i₂ := by
  obtain ⟨x₁, hx₁⟩ := Option.isSome_iff_exists.mp h₁
  obtain ⟨x₂, hx₂⟩ := Option.isSome_iff_exists.mp h₂
  have hv₁ := isValidPrefixProgram_of_mem_universalPrefixTMRunFor (Option.mem_def.mpr hx₁)
  have hv₂ := isValidPrefixProgram_of_mem_universalPrefixTMRunFor (Option.mem_def.mpr hx₂)
  rcases le_total i₁ i₂ with hle | hle
  · have hpref : r.take i₁ <+: r.take i₂ := List.take_prefix_take_left hle
    have heq := isPrefixFree_validPrefixProgram _ hv₁ _ hv₂ hpref
    have hlen := congrArg List.length heq
    rw [List.length_take_of_le hi₁, List.length_take_of_le hi₂] at hlen
    exact hlen
  · have hpref : r.take i₂ <+: r.take i₁ := List.take_prefix_take_left hle
    have heq := isPrefixFree_validPrefixProgram _ hv₂ _ hv₁ hpref
    have hlen := congrArg List.length heq
    rw [List.length_take_of_le hi₂, List.length_take_of_le hi₁] at hlen
    exact hlen.symm

/-- On any tape `r` of length `L`, `universalPrefixSample t L r = some x` if and only if some
prefix `r.take i` (`i ≤ L`) outputs `x` within `t` steps under `universalPrefixTM`. -/
theorem universalPrefixSample_eq_some_iff {t L : ℕ} {r x : List Bool} (hr : r.length = L) :
    universalPrefixSample t L r = some x ↔
      ∃ i ≤ L, universalPrefixTMRunFor (r.take i) t = some x := by
  constructor
  · intro h
    exact ⟨universalPrefixHaltLen t L r, Nat.findGreatest_le L, h⟩
  · rintro ⟨i, hi, hrun⟩
    have hisSome : (universalPrefixTMRunFor (r.take i) t).isSome = true := by simp [hrun]
    have hspec : (universalPrefixTMRunFor (r.take (universalPrefixHaltLen t L r)) t).isSome =
        true :=
      Nat.findGreatest_spec
        (P := fun j => (universalPrefixTMRunFor (r.take j) t).isSome = true) hi hisSome
    have hlen_eq : universalPrefixHaltLen t L r = i :=
      eq_of_universalPrefixTMRunFor_take_isSome hspec hisSome
        ((Nat.findGreatest_le L).trans_eq hr.symm) (hi.trans_eq hr.symm)
    rw [universalPrefixSample, hlen_eq, hrun]

/-- **Polynomial-time computability of the universal prefix-free sampler:** given unary step and
tape budgets `(t, L)` and a coin tape `r`, `universalPrefixSample t L r` is computable in
polynomial time. -/
theorem computableInPolyTime_universalPrefixSample :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => universalPrefixSample p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encBits) (encOption encBits) := by
  let EIn := encPair (encPair encUnary encUnary) encBits
  let EStep := encPair EIn encUnary
  have ht : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.1.1) EIn encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp
      (ComputableInPolyTime.fst (encPair encUnary encUnary) encBits)
  have hL : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.1.2) EIn encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp
      (ComputableInPolyTime.fst (encPair encUnary encUnary) encBits)
  have hr : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.2) EIn encBits :=
    ComputableInPolyTime.snd (encPair encUnary encUnary) encBits
  have hpred : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List Bool) × ℕ =>
        decide ((universalPrefixTMRunFor (q.1.2.take q.2) q.1.1.1).isSome = true))
      EStep encBool := by
    have hsimp_eq :
        (fun q : ((ℕ × ℕ) × List Bool) × ℕ =>
          decide ((universalPrefixTMRunFor (q.1.2.take q.2) q.1.1.1).isSome = true)) =
        (fun q : ((ℕ × ℕ) × List Bool) × ℕ =>
          (universalPrefixTMRunFor (q.1.2.take q.2) q.1.1.1).isSome) := by
      funext q
      have hdecide (b : Bool) : decide (b = true) = b := by cases b <;> rfl
      exact hdecide _
    rw [hsimp_eq]
    have hfst : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × List Bool) × ℕ => q.1) EStep EIn :=
      ComputableInPolyTime.fst EIn encUnary
    have hsnd : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × List Bool) × ℕ => q.2) EStep encUnary :=
      ComputableInPolyTime.snd EIn encUnary
    have htake : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × List Bool) × ℕ => q.1.2.take q.2) EStep encBits :=
      ComputableInPolyTime.bitsTakeWithInput (hr.comp hfst) hsnd
    have htq : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × List Bool) × ℕ => q.1.1.1) EStep encUnary :=
      ht.comp hfst
    have hrun : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × List Bool) × ℕ =>
          universalPrefixTMRunFor (q.1.2.take q.2) q.1.1.1)
        EStep (encOption encBits) := by
      simpa only [Function.comp_def] using
        computableInPolyTime_universalPrefixTMRunFor.comp (htake.prod htq)
    exact ComputableInPolyTime.optionIsSome hrun
  have hbest : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => universalPrefixHaltLen p.1.1 p.1.2 p.2) EIn encUnary := by
    unfold universalPrefixHaltLen
    exact ComputableInPolyTime.findGreatest hL hpred
  unfold universalPrefixSample
  simpa only [Function.comp_def] using
    computableInPolyTime_universalPrefixTMRunFor.comp
      ((ComputableInPolyTime.bitsTakeWithInput hr hbest).prod ht)

/-- **Time-bounded universal prefix-free distribution `m_pf^{t, L}`:** pushforward of the uniform
distribution on `L`-bit coin tapes through `universalPrefixSample t L`. -/
@[expose] noncomputable def universalPrefixDist (t L : ℕ) : PMF (Option (List Bool)) :=
  (BitString.uniformList L).map (universalPrefixSample t L)

/-- **Time-bounded coding theorem (lower bound):** whenever `prefixTimeBoundedAt t x ≤ L`,
the polynomial-time universal prefix-free sampler outputs `some x` with probability at least
`2 ^ (-K_pf^t(x))`. -/
theorem two_pow_neg_prefixTimeBoundedAt_le_universalPrefixDist {t L : ℕ} {x : List Bool}
    (hle : prefixTimeBoundedAt t x ≤ L) :
    (2 : ℝ) ^ (-((prefixTimeBoundedAt t x).toNat : ℝ)) ≤
      (universalPrefixDist t L (some x)).toReal := by
  have hne : prefixTimeBoundedAt t x ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top L) hle
  obtain ⟨q, hq_run, hq_len⟩ := exists_length_eq_prefixTimeBoundedAt hne
  have hqL : q.length ≤ L := by
    rw [hq_len]
    exact ENat.natCast_le_natCast.mp ((ENat.natCast_toNat hne).le.trans hle)
  let embed (tail : BitString (L - q.length)) : BitString L :=
    BitString.ofList L (q ++ List.ofFn tail)
  have hembed_ofFn (tail : BitString (L - q.length)) :
      List.ofFn (embed tail) = q ++ List.ofFn tail :=
    BitString.ofFn_ofList (by rw [List.length_append, List.length_ofFn]; omega)
  have hembed_inj : Function.Injective embed := fun a b hab => by
    have h := congrArg List.ofFn hab
    rw [hembed_ofFn, hembed_ofFn] at h
    exact List.ofFn_inj.mp (List.append_cancel_left h)
  have hembed_hit (tail : BitString (L - q.length)) :
      universalPrefixSample t L (List.ofFn (embed tail)) = some x := by
    rw [universalPrefixSample_eq_some_iff List.length_ofFn]
    refine ⟨q.length, hqL, ?_⟩
    rw [hembed_ofFn, List.take_left]
    exact Option.mem_def.mp hq_run
  have hdist_eq : universalPrefixDist t L (some x) =
      ∑ r : BitString L,
        if universalPrefixSample t L (List.ofFn r) = some x then
          (2 ^ L : ENNReal)⁻¹
        else 0 := by
    rw [universalPrefixDist, BitString.uniformList, PMF.map_comp, PMF.map_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Function.comp_apply, PMF.uniformOfFintype_apply, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, eq_comm]
  have hmass_ge :
      ((2 ^ (L - q.length) : ℕ) : ENNReal) * (2 ^ L : ENNReal)⁻¹ ≤
        universalPrefixDist t L (some x) := by
    rw [hdist_eq]
    calc ((2 ^ (L - q.length) : ℕ) : ENNReal) * (2 ^ L : ENNReal)⁻¹
        = ∑ _tail : BitString (L - q.length), (2 ^ L : ENNReal)⁻¹ := by
          simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin]
      _ = ∑ r ∈ Finset.univ.image embed,
            if universalPrefixSample t L (List.ofFn r) = some x then
              (2 ^ L : ENNReal)⁻¹
            else 0 := by
          rw [Finset.sum_image (fun _ _ _ _ h => hembed_inj h)]
          refine Finset.sum_congr rfl fun tail _ => by simp [hembed_hit tail]
      _ ≤ ∑ r : BitString L,
            if universalPrefixSample t L (List.ofFn r) = some x then
              (2 ^ L : ENNReal)⁻¹
            else 0 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le
  have hreal := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hmass_ge
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat] at hreal
  refine le_trans ?_ hreal
  rw [← hq_len, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, Nat.cast_pow,
    Nat.cast_ofNat, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add,
    Nat.sub_add_cancel hqL]

/-- Finite-sum probability conservation for `universalPrefixDist`: the sum of probabilities of
`some x` over any finite set of strings is at most `1`. -/
theorem sum_universalPrefixDist_le_one (t L : ℕ) (S : Finset (List Bool)) :
    ∑ x ∈ S, (universalPrefixDist t L (some x)).toReal ≤ 1 := by
  have hle : ∑ x ∈ S, universalPrefixDist t L (some x) ≤ 1 := by
    have hinj : Function.Injective (Option.some : List Bool → Option (List Bool)) :=
      Option.some_injective _
    calc ∑ x ∈ S, universalPrefixDist t L (some x)
        = ∑ y ∈ S.image Option.some, universalPrefixDist t L y :=
          (Finset.sum_image fun _ _ _ _ h => hinj h).symm
      _ ≤ ∑' y, universalPrefixDist t L y :=
          sum_le_tsum (S.image Option.some)
      _ = 1 := PMF.tsum_coe _
  have hreal := ENNReal.toReal_mono ENNReal.one_ne_top hle
  rw [ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _), ENNReal.toReal_one] at hreal
  exact hreal

/-! ### Prefix-free threshold distinguisher bounds -/

/-- Acceptance probability lower bound for a threshold distinguisher using a `K_pf^t`
approximator on the uniform distribution `U_m`. -/
theorem uniformList_prefixThreshold_accept_ge {t : ℕ → ℕ} {m : ℕ} (ht : m + 1 ≤ t m)
    (k g_err : ℕ) (q : List Bool → PMF ℕ) :
    (((BitString.uniformList m).bind fun y =>
        (q y).map fun v =>
          decide (prefixTimeBoundedNat t y - g_err ≤ v ∧
            v ≤ prefixTimeBoundedNat t y)) true).toReal -
      (2 : ℝ) ^ (-(k : ℝ)) ≤
    (((BitString.uniformList m).bind fun y =>
        (q y).map fun v => decide (m - k - g_err ≤ v)) true).toReal := by
  let approx (y : List Bool) : PMF Bool :=
    (q y).map fun v => decide (prefixTimeBoundedNat t y - g_err ≤ v ∧ v ≤ prefixTimeBoundedNat t y)
  let accept (y : List Bool) : PMF Bool :=
    (q y).map fun v => decide (m - k - g_err ≤ v)
  have hpoint (x : BitString m) :
      (approx (List.ofFn x) true).toReal ≤
        (accept (List.ofFn x) true).toReal +
          if prefixTimeBoundedNat t (List.ofFn x) < m - k then (1 : ℝ) else 0 := by
    by_cases hlt : prefixTimeBoundedNat t (List.ofFn x) < m - k
    · simp only [hlt, ↓reduceIte]
      linarith [toReal_apply_le_one (approx (List.ofFn x)) true,
        ENNReal.toReal_nonneg (a := accept (List.ofFn x) true)]
    · simp only [hlt, ↓reduceIte, add_zero]
      exact ENNReal.toReal_mono (PMF.apply_ne_top _ _)
        (map_true_mono _ fun v _ hv => by simp only [decide_eq_true_eq] at hv ⊢; omega)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    mul_le_mul_of_nonneg_left (hpoint x)
      (ENNReal.toReal_nonneg (a := PMF.uniformOfFintype (BitString m) x))
  simp only [mul_add, Finset.sum_add_distrib] at hsum
  have hbind (f : List Bool → PMF Bool) : (((BitString.uniformList m).bind f) true).toReal =
      ∑ x : BitString m, (PMF.uniformOfFintype (BitString m) x).toReal *
        (f (List.ofFn x) true).toReal := by
    simp only [BitString.uniformList, PMF.bind_map, bind_apply_toReal, Function.comp_apply]
  linarith [hbind approx, hbind accept, sum_uniform_prefixTimeBoundedNat_lt_le ht k]

private theorem pmf_map_true_le_one_sub_of_imp_false {α : Type*} (q : PMF α) (P Q : α → Bool)
    (hdisj : ∀ v, P v = true → Q v = false) :
    ((q.map P) true).toReal ≤ 1 - ((q.map Q) true).toReal := by
  have h := map_true_mono q (E := P) (F := fun a => !Q a) fun v _ hv => by simp [hdisj v hv]
  rw [← ENNReal.toReal_one, ← ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top]
  exact ENNReal.toReal_mono (ENNReal.sub_ne_top ENNReal.one_ne_top) (map_not_true q Q ▸ h)

/-- Acceptance probability upper bound for a threshold distinguisher on any high-entropy
distribution supported on strings of small prefix-free complexity `K_pf^t`. -/
theorem sampler_prefixThreshold_accept_le {t : ℕ → ℕ} {m : ℕ} (hm : 1 ≤ m)
    {pS : PMF (BitString m)} {B : ℝ} (hB3 : 3 ≤ B) (hent : B ≤ entropy pS)
    (k g_err : ℕ)
    (hlow : ∀ x ∈ pS.support, prefixTimeBoundedNat t (List.ofFn x) < m - k - g_err)
    (q : List Bool → PMF ℕ) :
    ((((pS.map List.ofFn).bind fun y =>
        (q y).map fun v => decide (m - k - g_err ≤ v)) true).toReal) ≤
      1 - 1 / (m : ℝ) + (2 : ℝ) ^ ((m : ℝ) - (B - 3)) *
        (1 - (((BitString.uniformList m).bind fun y =>
          (q y).map fun v =>
            decide (prefixTimeBoundedNat t y - g_err ≤ v ∧
              v ≤ prefixTimeBoundedNat t y)) true).toReal) := by
  let approx (y : List Bool) : PMF Bool :=
    (q y).map fun v => decide (prefixTimeBoundedNat t y - g_err ≤ v ∧ v ≤ prefixTimeBoundedNat t y)
  let accept (y : List Bool) : PMF Bool :=
    (q y).map fun v => decide (m - k - g_err ≤ v)
  let fail (x : BitString m) : ℝ := 1 - (approx (List.ofFn x) true).toReal
  have hfail_nonneg (x : BitString m) : 0 ≤ fail x :=
    sub_nonneg.mpr (toReal_apply_le_one _ _)
  have hpoint (x : BitString m) :
      (pS x).toReal * (accept (List.ofFn x) true).toReal ≤ (pS x).toReal * fail x := by
    by_cases hx : x ∈ pS.support
    · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      refine pmf_map_true_le_one_sub_of_imp_false (q (List.ofFn x)) _ _ fun v hv => ?_
      have hkx := hlow x hx
      simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hv ⊢
      omega
    · simp_all [PMF.mem_support_iff]
  let S : Finset (BitString m) :=
    Finset.univ.filter fun x => (pS x).toReal ≤ (2 : ℝ) ^ (-(B - 3))
  have hS_mass : 1 / (m : ℝ) ≤ ∑ x ∈ S, (pS x).toReal :=
    sum_filter_mass_le_ge_of_entropy_ge hm pS hB3 hent
  have hS_sum :
      ∑ x ∈ S, (pS x).toReal * (accept (List.ofFn x) true).toReal ≤
        (2 : ℝ) ^ (-(B - 3)) * ∑ x : BitString m, fail x := by
    calc
      ∑ x ∈ S, (pS x).toReal * (accept (List.ofFn x) true).toReal
        ≤ ∑ x ∈ S, (2 : ℝ) ^ (-(B - 3)) * fail x := Finset.sum_le_sum fun x hx =>
          (hpoint x).trans (mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hx).2 (hfail_nonneg x))
      _ ≤ (2 : ℝ) ^ (-(B - 3)) * ∑ x : BitString m, fail x := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (by positivity) (hfail_nonneg x)
  have hSc_sum :
      ∑ x ∈ Sᶜ, (pS x).toReal * (accept (List.ofFn x) true).toReal ≤ 1 - 1 / (m : ℝ) := by
    have hcompl : (∑ x ∈ S, (pS x).toReal) + ∑ x ∈ Sᶜ, (pS x).toReal = 1 := by
      rw [Finset.sum_add_sum_compl, sum_toReal]
    linarith [Finset.sum_le_sum fun x (_ : x ∈ Sᶜ) =>
      mul_le_of_le_one_right (ENNReal.toReal_nonneg (a := pS x))
        (toReal_apply_le_one (accept (List.ofFn x)) true)]
  have hfail_sum :
      (2 : ℝ) ^ (-(B - 3)) * ∑ x : BitString m, fail x =
        (2 : ℝ) ^ ((m : ℝ) - (B - 3)) *
          (1 - (((BitString.uniformList m).bind approx) true).toReal) := by
    have hbind_approx :
        1 - (((BitString.uniformList m).bind approx) true).toReal =
          ((2 : ℝ) ^ m)⁻¹ * ∑ x : BitString m, fail x := by
      simp only [BitString.uniformList, PMF.bind_map, bind_apply_toReal, Function.comp_apply,
        PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, Nat.cast_pow, Nat.cast_ofNat,
        ← Finset.mul_sum, fail, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
      field_simp
    rw [hbind_approx, ← mul_assoc]
    congr 1
    rw [← Real.rpow_natCast 2 m, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  have hbind_pS :
      (((pS.map List.ofFn).bind accept) true).toReal =
        (∑ x ∈ S, (pS x).toReal * (accept (List.ofFn x) true).toReal) +
          ∑ x ∈ Sᶜ, (pS x).toReal * (accept (List.ofFn x) true).toReal := by
    rw [PMF.bind_map, bind_apply_toReal, ← Finset.sum_add_sum_compl S]; rfl
  linarith

end Cslib.Kolmogorov

/-! ## : Decisional Average-Case Threshold Hardness -/

namespace Cslib.Complexity

open Filter Cslib.Probability Cslib.Probability.PMF Turing.MultiTapeTM
open scoped BigOperators ENNReal

/-- **Decisional mild average-case hardness (`MildlyHardOnAverageDecision`):**
for a function `f : List Bool → ℕ` and an upper-bound schedule `bound : ℕ → ℕ`, deciding whether
`f x ≤ s` on a uniform `n`-bit string `x ← {0, 1}^n` and a uniform threshold
`s ← {0, ..., bound n}` (with `s` encoded in unary) has failure probability at least `1 / p(n)`
for some fixed positive polynomial `p` and every uniform strict PPT decider. -/
@[expose] def MildlyHardOnAverageDecision (bound : ℕ → ℕ) (f : List Bool → ℕ) : Prop :=
  ∃ p : Polynomial ℕ, (∀ n, 0 < p.eval n) ∧
    ∀ D : List Bool × ℕ → ProbComp Bool,
      IsPPTOn (encPair encBits encUnary) encBool D →
      ∀ᶠ n in atTop,
        ((do
          let x ← BitString.uniformList n
          let s ← PMF.uniformOfFintype (Fin (bound n + 1))
          (ProbComp.eval (D (x, s.val))).map fun b =>
            decide (b = decide (f x ≤ s.val)) : PMF Bool) true).toReal ≤
          1 - 1 / ((p.eval n : ℕ) : ℝ)

private def decCoinBudget (bound : ℕ → ℕ) (cD dD n : ℕ) : ℕ :=
  cD * (2 * n + bound n + 2) ^ dD

private theorem le_decCoinBudget (bound : ℕ → ℕ) (cD dD : ℕ) {n s : ℕ} {x : List Bool}
    (hx : x.length = n) (hs : s ≤ bound n) :
    cD * ((encPair encBits encUnary (x, s)).length + 1) ^ dD ≤
      decCoinBudget bound cD dD n := by
  rw [decCoinBudget, length_encPair, encBits_apply, encUnary_apply, List.length_replicate, hx]
  exact Nat.mul_le_mul_left cD (Nat.pow_le_pow_left (by omega) dD)

private def decBestSlack (bound : ℕ → ℕ) (evalD : (List Bool × ℕ) → List Bool → Bool)
    (x coins : List Bool) : ℕ :=
  Nat.findGreatest
    (fun k => evalD (x, bound x.length - k) coins = true)
    (bound x.length)

private def decHeuristicCand (bound : ℕ → ℕ) (evalD : (List Bool × ℕ) → List Bool → Bool)
    (x coins : List Bool) : ℕ :=
  bound x.length - decBestSlack bound evalD x coins

private theorem decHeuristicCand_eq_of_forall_correct {bound : ℕ → ℕ} {f : List Bool → ℕ}
    {evalD : (List Bool × ℕ) → List Bool → Bool} {n : ℕ} {x coins : List Bool}
    (hx : x.length = n) (hfx : f x ≤ bound n)
    (hcorr : ∀ s : Fin (bound n + 1), evalD (x, s.val) coins = decide (f x ≤ s.val)) :
    decHeuristicCand bound evalD x coins = f x := by
  subst hx
  set B := bound x.length
  set k₀ := B - f x
  have hk₀_le : k₀ ≤ B := Nat.sub_le B (f x)
  have hsub_k₀ : B - k₀ = f x := Nat.sub_sub_self hfx
  have hk₀_true : evalD (x, B - k₀) coins = true := by
    have h := hcorr ⟨f x, Nat.lt_succ_of_le hfx⟩
    simpa only [hsub_k₀, le_rfl, decide_true] using h
  have hbest_true : evalD (x, B - decBestSlack bound evalD x coins) coins = true :=
    Nat.findGreatest_spec
      (P := fun k => evalD (x, B - k) coins = true) hk₀_le hk₀_true
  have hbest_le : decBestSlack bound evalD x coins ≤ B := Nat.findGreatest_le B
  have hk₀_le_best : k₀ ≤ decBestSlack bound evalD x coins := Nat.le_findGreatest hk₀_le hk₀_true
  have hle_val : f x ≤ B - decBestSlack bound evalD x coins := by
    have h := hcorr ⟨B - decBestSlack bound evalD x coins, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
    rw [hbest_true] at h
    exact decide_eq_true_eq.mp h.symm
  have hbest_eq : decBestSlack bound evalD x coins = k₀ := by omega
  rw [decHeuristicCand, hbest_eq, hsub_k₀]

private theorem isPPTOn_decHeuristic {bound : ℕ → ℕ}
    (hbound : ComputableInPolyTime bound encUnary encUnary)
    {cD dD : ℕ} {evalD : (List Bool × ℕ) → List Bool → Bool}
    (hevalD : ComputableInPolyTime (fun p : (List Bool × ℕ) × List Bool => evalD p.1 p.2)
      (encPair (encPair encBits encUnary) encBits) encBool) :
    IsPPTOn encBits encNat
      (fun x : List Bool =>
        decHeuristicCand bound evalD x <$>
          BitString.sampleList (decCoinBudget bound cD dD x.length)) := by
  let E2 := encPair encBits encBits
  let E3 := encPair E2 encUnary
  have hlen : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary :=
    ComputableInPolyTime.encoding_length encBits
  have hb_x : ComputableInPolyTime (fun x : List Bool => bound x.length) encBits encUnary :=
    hbound.comp hlen
  have hbudget : ComputableInPolyTime
      (fun x : List Bool => decCoinBudget bound cD dD x.length) encBits encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const cD)
      ((ComputableInPolyTime.unary_pow dD).comp
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hlen) hb_x)
          (ComputableInPolyTime.const 2)))
  have hpred : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × ℕ =>
        decide (evalD (q.1.1, bound q.1.1.length - q.2) q.1.2 = true))
      E3 encBool := by
    have hsimp_eq :
        (fun q : (List Bool × List Bool) × ℕ =>
          decide (evalD (q.1.1, bound q.1.1.length - q.2) q.1.2 = true)) =
        (fun q : (List Bool × List Bool) × ℕ =>
          evalD (q.1.1, bound q.1.1.length - q.2) q.1.2) := by
      funext q
      have hdecide (b : Bool) : decide (b = true) = b := by cases b <;> rfl
      exact hdecide _
    rw [hsimp_eq]
    have hx : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => q.1.1) E3 encBits :=
      (ComputableInPolyTime.fst _ _).fst'
    have hcoins : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => q.1.2) E3 encBits :=
      (ComputableInPolyTime.fst _ _).snd'
    have hk : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => q.2) E3 encUnary :=
      ComputableInPolyTime.snd _ _
    have hs : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × ℕ => bound q.1.1.length - q.2) E3 encUnary :=
      ComputableInPolyTime.unary_sub' (hb_x.comp hx) hk
    exact hevalD.comp ((hx.prod hs).prod hcoins)
  have hbest : ComputableInPolyTime
      (fun p : List Bool × List Bool => decBestSlack bound evalD p.1 p.2) E2 encUnary :=
    ComputableInPolyTime.findGreatest (hb_x.comp (ComputableInPolyTime.fst _ _)) hpred
  have hcand_unary : ComputableInPolyTime
      (fun p : List Bool × List Bool => decHeuristicCand bound evalD p.1 p.2) E2 encUnary :=
    ComputableInPolyTime.unary_sub' (hb_x.comp (ComputableInPolyTime.fst _ _)) hbest
  exact IsPPTOn.map_with (ComputableInPolyTime.sampleList hbudget)
    (ComputableInPolyTime.unary_to_binary.comp hcand_unary)

/-- **Search-to-decision equivalence for mild average-case hardness:**
whenever `f x ≤ bound |x|` for a unary polynomial-time upper bound `bound`, deciding threshold
queries `f x ≤ s` on uniform `(x, s)` is mildly hard on average if and only if computing `f x`
exactly on uniform `x` is mildly hard on average. -/
theorem mildlyHardOnAverageDecision_iff_mildlyHardOnAverage {bound : ℕ → ℕ} {f : List Bool → ℕ}
    (hbound_poly : ComputableInPolyTime bound encUnary encUnary)
    (hbound_le : ∀ x : List Bool, f x ≤ bound x.length) :
    MildlyHardOnAverageDecision bound f ↔ MildlyHardOnAverage f := by
  constructor
  · rintro ⟨p, hp, hdec⟩
    refine ⟨p, hp, fun H hH => ?_⟩
    let D (xs : List Bool × ℕ) : ProbComp Bool := (fun v => decide (v ≤ xs.2)) <$> H xs.1
    have hD_ppt : IsPPTOn (encPair encBits encUnary) encBool D := by
      have hH' : IsPPTOn (encPair encBits encUnary) encNat (fun xs : List Bool × ℕ => H xs.1) :=
        hH.preprocess (ComputableInPolyTime.fst encBits encUnary)
      refine hH'.map_with ?_
      have hv := ComputableInPolyTime.snd (encPair encBits encUnary) encNat
      have hs := ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd encBits encUnary).comp
          (ComputableInPolyTime.fst (encPair encBits encUnary) encNat))
      exact ComputableInPolyTime.binary_le' hv hs
    filter_upwards [hdec D hD_ppt] with n hn
    refine (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_).trans hn
    change ((BitString.uniformList n).bind fun x =>
        (ProbComp.eval (H x)).map fun v => decide (v = f x)) true ≤
      ((BitString.uniformList n).bind fun x =>
        (PMF.uniformOfFintype (Fin (bound n + 1))).bind fun s =>
          (ProbComp.eval (D (x, s.val))).map fun b =>
            decide (b = decide (f x ≤ s.val))) true
    refine PMF.bind_apply_mono_on_support _ true fun x _ => ?_
    have hconst :
        ((ProbComp.eval (H x)).map fun v => decide (v = f x)) true =
          ((PMF.uniformOfFintype (Fin (bound n + 1))).bind fun _ =>
            (ProbComp.eval (H x)).map fun v => decide (v = f x)) true := by
      rw [PMF.bind_const]
    rw [hconst]
    refine PMF.bind_apply_mono_on_support _ true fun s _ => ?_
    simp only [D, ProbComp.eval_map, PMF.map_comp]
    refine map_true_mono _ fun v _ hv => ?_
    have hv_eq : v = f x := decide_eq_true_eq.mp hv
    simp [hv_eq]
  · rintro ⟨p, hp, hhard⟩
    obtain ⟨cB, dB, hB_le⟩ := hbound_poly.polyBounded_length.exists_le
    simp only [encUnary_apply, List.length_replicate] at hB_le
    let q : Polynomial ℕ := (Polynomial.C cB * (Polynomial.X + 1) ^ dB + 1) * p
    have hq_ge (n : ℕ) : (bound n + 1) * p.eval n ≤ q.eval n := by
      simp only [q, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (hB_le n) 1)
    have hq_pos (n : ℕ) : 0 < q.eval n :=
      lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _) (hp n)) (hq_ge n)
    refine ⟨q, hq_pos, fun D hD => ?_⟩
    obtain ⟨cD, dD, evalD, hevalD, _, hlawD⟩ := hD.exists_total_seeded_evaluator
    let H (x : List Bool) : ProbComp ℕ :=
      decHeuristicCand bound evalD x <$> BitString.sampleList (decCoinBudget bound cD dD x.length)
    have hH_ppt : IsPPTOn encBits encNat H := isPPTOn_decHeuristic hbound_poly hevalD
    filter_upwards [hhard H hH_ppt] with n hn_H
    let B := decCoinBudget bound cD dD n
    let distH : PMF Bool :=
      (BitString.uniformList n).bind fun x =>
        (BitString.uniformList B).map fun coins =>
          decide (decHeuristicCand bound evalD x coins = f x)
    let distD : PMF Bool :=
      (BitString.uniformList n).bind fun x =>
        (PMF.uniformOfFintype (Fin (bound n + 1))).bind fun s =>
          (ProbComp.eval (D (x, s.val))).map fun b =>
            decide (b = decide (f x ≤ s.val))
    have hdistH_eq :
        ((BitString.uniformList n).bind fun x =>
          (ProbComp.eval (H x)).map fun v => decide (v = f x)) = distH := by
      dsimp only [distH, H]
      refine PMF.bind_congr_on_support _ _ _ fun x hx => ?_
      have hlen : x.length = n := BitString.length_of_mem_support_uniformList hx
      simp [hlen, B, PMF.map, Function.comp_def]
    rw [PMF.monad_bind_eq_bind, hdistH_eq] at hn_H
    have hunion :
        distH false ≤ ((bound n + 1 : ℕ) : ENNReal) * distD false := by
      have hpoint (x : List Bool) (hx : x.length = n) :
          ((BitString.uniformList B).map fun coins =>
              decide (decHeuristicCand bound evalD x coins = f x)) false ≤
            ∑ s : Fin (bound n + 1),
              ((ProbComp.eval (D (x, s.val))).map fun b =>
                decide (b = decide (f x ≤ s.val))) false := by
        have hD_term (s : Fin (bound n + 1)) :
            ((ProbComp.eval (D (x, s.val))).map fun b =>
                decide (b = decide (f x ≤ s.val))) false =
              ((BitString.uniformList B).map fun coins =>
                decide (evalD (x, s.val) coins = decide (f x ≤ s.val))) false := by
          rw [hlawD (x, s.val) B (le_decCoinBudget bound cD dD hx (Nat.le_of_lt_succ s.isLt)),
            PMF.map_comp]
          rfl
        simp_rw [hD_term, BitString.uniformList, PMF.map_comp, PMF.map_apply, tsum_fintype,
          Function.comp_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun r _ => ?_
        set coins := List.ofFn r
        by_cases hfail : (false : Bool) = decide (decHeuristicCand bound evalD x coins = f x)
        · rw [ite_eq_left hfail]
          have hne : decHeuristicCand bound evalD x coins ≠ f x := by
            intro heq
            simp [heq] at hfail
          have hex : ∃ s : Fin (bound n + 1),
              evalD (x, s.val) coins ≠ decide (f x ≤ s.val) := by
            by_contra hall
            push Not at hall
            exact hne (decHeuristicCand_eq_of_forall_correct hx (hx ▸ hbound_le x) hall)
          obtain ⟨s₀, hs₀⟩ := hex
          have hs₀_eq :
              (false : Bool) = decide (evalD (x, s₀.val) coins = decide (f x ≤ s₀.val)) := by
            simp [hs₀]
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ s₀))
          rw [ite_eq_left hs₀_eq]
        · rw [ite_eq_right hfail]
          exact zero_le
      have hdistD_mul :
          ((bound n + 1 : ℕ) : ENNReal) * distD false =
            ∑' x : List Bool, BitString.uniformList n x *
              ∑ s : Fin (bound n + 1),
                ((ProbComp.eval (D (x, s.val))).map fun b =>
                  decide (b = decide (f x ≤ s.val))) false := by
        dsimp only [distD]
        rw [PMF.bind_apply, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun x => ?_
        rw [PMF.bind_apply, tsum_fintype, ← mul_assoc, mul_comm ((bound n + 1 : ℕ) : ENNReal),
          mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [PMF.uniformOfFintype_apply, Fintype.card_fin, ← mul_assoc,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
            (ENNReal.natCast_ne_top _), one_mul]
      rw [hdistD_mul]
      dsimp only [distH]
      rw [PMF.bind_apply]
      refine tsum_le_tsum fun x => ?_
      by_cases hx : x ∈ (BitString.uniformList n).support
      · exact mul_le_mul_of_nonneg_left
          (hpoint x (BitString.length_of_mem_support_uniformList hx)) zero_le
      · have h0 : BitString.uniformList n x = 0 := by simpa [PMF.mem_support_iff] using hx
        simp [h0]
    have hunion_real : (distH false).toReal ≤ ((bound n + 1 : ℕ) : ℝ) * (distD false).toReal := by
      have h := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _)) hunion
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
    have hsumH := PMF.toReal_true_add_toReal_false distH
    have hsumD := PMF.toReal_true_add_toReal_false distD
    have hfailH_ge : 1 / ((p.eval n : ℕ) : ℝ) ≤ (distH false).toReal := by linarith
    have hq_real : ((bound n + 1 : ℕ) : ℝ) * ((p.eval n : ℕ) : ℝ) ≤ ((q.eval n : ℕ) : ℝ) := by
      exact_mod_cast hq_ge n
    have hfailD_ge : 1 / ((q.eval n : ℕ) : ℝ) ≤ (distD false).toReal := by
      have hposB : (0 : ℝ) < ((bound n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      have hposP : (0 : ℝ) < ((p.eval n : ℕ) : ℝ) := Nat.cast_pos.mpr (hp n)
      calc 1 / ((q.eval n : ℕ) : ℝ)
          ≤ 1 / (((bound n + 1 : ℕ) : ℝ) * ((p.eval n : ℕ) : ℝ)) :=
            one_div_le_one_div_of_le (mul_pos hposB hposP) hq_real
        _ = (1 / ((p.eval n : ℕ) : ℝ)) / ((bound n + 1 : ℕ) : ℝ) := by
            rw [div_div, mul_comm]
        _ ≤ (distH false).toReal / ((bound n + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hfailH_ge hposB.le
        _ ≤ (distD false).toReal := (div_le_iff₀ hposB).mpr (by linarith)
    change (distD true).toReal ≤ _
    linarith

/-- Non-vacuity witness: a constant function `fun _ => c` is never `MildlyHardOnAverageDecision`
for any schedule `bound`. -/
theorem not_mildlyHardOnAverageDecision_const (bound : ℕ → ℕ) (c : ℕ) :
    ¬ MildlyHardOnAverageDecision bound (fun _ => c) := by
  rintro ⟨p, hp, hdec⟩
  let D (xs : List Bool × ℕ) : ProbComp Bool := pure (decide (c ≤ xs.2))
  have hD_ppt : IsPPTOn (encPair encBits encUnary) encBool D :=
    (ComputableInPolyTime.unary_le' (ComputableInPolyTime.const c)
      (ComputableInPolyTime.snd encBits encUnary)).isPPTOn
  obtain ⟨n, hn⟩ := (hdec D hD_ppt).exists
  have h1 :
      ((do
        let x ← BitString.uniformList n
        let s ← PMF.uniformOfFintype (Fin (bound n + 1))
        (ProbComp.eval (D (x, s.val))).map fun b =>
          decide (b = decide (c ≤ s.val)) : PMF Bool) true).toReal = 1 := by
    have heq :
        (do
          let x ← BitString.uniformList n
          let s ← PMF.uniformOfFintype (Fin (bound n + 1))
          (ProbComp.eval (D (x, s.val))).map fun b =>
            decide (b = decide (c ≤ s.val)) : PMF Bool) = PMF.pure true := by
      simp only [D, ProbComp.eval_pure, PMF.pure_map, decide_true,
        PMF.monad_bind_eq_bind, PMF.bind_const]
    rw [heq, PMF.pure_apply_self, ENNReal.toReal_one]
  rw [h1] at hn
  linarith [one_div_pos.mpr ((Nat.cast_pos (α := ℝ)).mpr (hp n))]

end Cslib.Complexity

/-! ## : Entropy-Preserving Samplers and Prefix-Free `K_pf^t` Equivalence to OWFs -/

namespace Cslib.Crypto

open Cslib.Complexity Probability Probability.PMF BitString Filter Kolmogorov Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-- **Conditional entropy-preserving pseudorandom sampler (`EntropyPreservingSampler`):**
a deterministic polynomial-time sampler `S : List Bool → List Bool` mapping `n`-bit seeds to
`outLen n`-bit strings, together with nonempty conditioning events `E n ⊆ BitString n` such that
eventually:
1. every uniform strict PPT distinguisher has advantage at most `μ n` between `S(U_n | E_n)`
   and the uniform distribution `U_{outLen n}`, and
2. `S(U_n | E_n)` preserves at least `n - α * ⌊log₂ n⌋` bits of Shannon entropy. -/
@[expose] def EntropyPreservingSampler (S : List Bool → List Bool) (outLen : ℕ → ℕ)
    (μ : ℕ → ℝ) (α : ℕ) : Prop :=
  ComputableInPolyTime S encBits encBits ∧
  (∀ z : List Bool, (S z).length = outLen z.length) ∧
  ∃ (E : ∀ n, Finset (BitString n)) (hE : ∀ n, (E n).Nonempty),
    (∀ adversary : Distinguisher, IsPPT encBool adversary →
      ∀ᶠ n : ℕ in atTop,
        (Game.advantage
          ((((PMF.uniformOfFinset (E n) (hE n)).map List.ofFn).map S).bind
            fun y => ProbComp.eval (adversary n y))
          ((BitString.uniformList (outLen n)).bind
            fun y => ProbComp.eval (adversary n y)) : ℝ) ≤ μ n) ∧
    (∀ᶠ n : ℕ in atTop,
      (n : ℝ) - (α : ℝ) * (Nat.log 2 n : ℝ) ≤
        PMF.entropy ((PMF.uniformOfFinset (E n) (hE n)).map fun x =>
          BitString.ofList (outLen n) (S (List.ofFn x))))

/-- Every conditional entropy-preserving PRG (`CondEPPRG`) is an `EntropyPreservingSampler` with
output length `fun n => n + γ * Nat.log 2 n`. -/
theorem CondEPPRG.entropyPreservingSampler {G : List Bool → List Bool} {μ : ℕ → ℝ} {γ α : ℕ}
    (hG : CondEPPRG G μ γ α) :
    EntropyPreservingSampler G (fun n => n + γ * Nat.log 2 n) μ α :=
  hG

/-- Conversely, an `EntropyPreservingSampler` with output length `fun n => n + γ * Nat.log 2 n`
is a `CondEPPRG`. -/
theorem EntropyPreservingSampler.condEPPRG {G : List Bool → List Bool} {μ : ℕ → ℝ} {γ α : ℕ}
    (hG : EntropyPreservingSampler G (fun n => n + γ * Nat.log 2 n) μ α) :
    CondEPPRG G μ γ α :=
  hG

/-- Non-vacuity witness: the identity map is an unconditional `(0, 0)`-entropy-preserving sampler
at stretch `id`, with exact Shannon entropy `n` and distinguishing advantage `0`. -/
theorem entropyPreservingSampler_id :
    EntropyPreservingSampler id id (fun _ => 0) 0 := by
  have huniv (n : ℕ) :
      PMF.uniformOfFinset (Finset.univ : Finset (BitString n)) Finset.univ_nonempty =
        PMF.uniformOfFintype (BitString n) := by
    ext x
    simp [PMF.uniformOfFinset_apply, PMF.uniformOfFintype_apply]
  refine ⟨ComputableInPolyTime.id', fun _ => rfl, fun n => Finset.univ,
    fun _ => Finset.univ_nonempty, ?_, ?_⟩
  · intro adversary _
    refine Eventually.of_forall fun n => ?_
    have hunif :
        ((PMF.uniformOfFinset (Finset.univ : Finset (BitString n)) Finset.univ_nonempty).map
          List.ofFn).map id = BitString.uniformList n := by
      rw [PMF.map_id, huniv n]
      rfl
    rw [hunif]
    simp [Game.advantage]
  · refine Eventually.of_forall fun n => ?_
    simp only [id_eq]
    have hmap :
        (PMF.uniformOfFinset (Finset.univ : Finset (BitString n)) Finset.univ_nonempty).map
          (fun x : BitString n => BitString.ofList n (List.ofFn x)) =
          PMF.uniformOfFintype (BitString n) := by
      rw [huniv n]
      have hfn : (fun x : BitString n => BitString.ofList n (List.ofFn x)) = id := by
        funext x
        exact BitString.ofList_ofFn x
      rw [hfn, PMF.map_id]
    rw [hmap, PMF.entropy_uniform]
    simp [Fintype.card_bool, Fintype.card_fin, Real.logb_pow]

/-- **Gap transfer from plain `K^t` to prefix-free `K_pf^t`:**
because `K^t(x) ≤ K_pf^t(x) ≤ K^t(x) + 2 · (|x| + copyOverhead).size + 2`, symmetric
`((d + 3) * (⌊log₂ n⌋ + 1))`-approximation hardness of `timeBoundedNat t` implies symmetric
`(d * (⌊log₂ n⌋ + 1))`-approximation hardness of `prefixTimeBoundedNat t`. -/
theorem mildlyHardOnAverageToApprox_prefixTimeBoundedNat_of_timeBoundedNat
    {t : ℕ → ℕ} (ht : ∀ n, n + 1 ≤ t n) (d : ℕ)
    (h : MildlyHardOnAverageToApprox (fun n => (d + 3) * (Nat.log 2 n + 1)) (timeBoundedNat t)) :
    MildlyHardOnAverageToApprox (fun n => d * (Nat.log 2 n + 1)) (prefixTimeBoundedNat t) := by
  refine MildlyHardOnAverageWith.mono ?_ h
  filter_upwards [eventually_ge_atTop (copyOverhead + 1),
    Nat.eventually_le_log 6 Nat.one_lt_two] with n hn_cov hlog_ge x hx v hv
  simp only [decide_eq_true_eq] at hv ⊢
  have htx : x.length + 1 ≤ t x.length := ht x.length
  have hlo : timeBoundedNat t x ≤ prefixTimeBoundedNat t x :=
    timeBoundedNat_le_prefixTimeBoundedNat htx
  have hhi : prefixTimeBoundedNat t x ≤
      timeBoundedNat t x + 2 * (x.length + copyOverhead).size + 2 :=
    prefixTimeBoundedNat_le_timeBoundedNat_add htx
  have hsize_le : (n + copyOverhead).size ≤ Nat.log 2 n + 2 := by
    have hlt : n + copyOverhead < 2 ^ (Nat.log 2 n + 2) := by
      have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two n
      rw [pow_succ']
      omega
    exact Nat.size_le.mpr hlt
  have hdelta : 2 * (x.length + copyOverhead).size + 2 ≤ 3 * (Nat.log 2 n + 1) := by
    rw [hx]
    omega
  rw [add_mul]
  unfold Nat.dist at hv ⊢
  omega

/-- **Forward direction for prefix-free `K_pf^t`:** if `f` is a one-way function, then for every
approximation constant `d` there exists a polynomial `p(n) ≥ n + 1` such that for all `t ≥ p`,
`prefixTimeBoundedNat t` is mildly hard on average to approximate within `d * (⌊log₂ n⌋ + 1)`. -/
theorem OneWay.exists_mildlyHardOnAverageToApprox_prefixTimeBoundedNat_log_succ
    {f : List Bool → List Bool} (hf : OneWay f) (d : ℕ) :
    ∃ p : Polynomial ℕ, (∀ n, n + 1 ≤ p.eval n) ∧
      ∀ {t : ℕ → ℕ}, (∀ n, p.eval n ≤ t n) →
        MildlyHardOnAverageToApprox
          (fun n => d * (Nat.log 2 n + 1)) (prefixTimeBoundedNat t) := by
  obtain ⟨p, hp, h⟩ := hf.exists_mildlyHardOnAverageToApprox_timeBoundedNat_log_succ (d + 3)
  exact ⟨p, hp, fun ht =>
    mildlyHardOnAverageToApprox_prefixTimeBoundedNat_of_timeBoundedNat
      (fun n => (hp n).trans (ht n)) d (h ht)⟩

/-- Forward direction for prefix-free `K_pf^t` with floor-log window `d * ⌊log₂ n⌋`. -/
theorem OneWay.exists_mildlyHardOnAverageToApprox_prefixTimeBoundedNat
    {f : List Bool → List Bool} (hf : OneWay f) (d : ℕ) :
    ∃ p : Polynomial ℕ, (∀ n, n + 1 ≤ p.eval n) ∧
      ∀ {t : ℕ → ℕ}, (∀ n, p.eval n ≤ t n) →
        MildlyHardOnAverageToApprox (fun n => d * Nat.log 2 n) (prefixTimeBoundedNat t) := by
  obtain ⟨p, hp, h⟩ := hf.exists_mildlyHardOnAverageToApprox_prefixTimeBoundedNat_log_succ d
  exact ⟨p, hp, fun ht => (h ht).mono fun _ => Nat.mul_le_mul_left d (Nat.le_succ _)⟩

/-- Forward direction for exact average-case hardness of prefix-free `K_pf^t`. -/
theorem OneWay.exists_mildlyHardOnAverage_prefixTimeBoundedNat
    {f : List Bool → List Bool} (hf : OneWay f) :
    ∃ p : Polynomial ℕ, (∀ n, n + 1 ≤ p.eval n) ∧
      ∀ {t : ℕ → ℕ}, (∀ n, p.eval n ≤ t n) →
        MildlyHardOnAverage (prefixTimeBoundedNat t) := by
  obtain ⟨p, hp, h⟩ := hf.exists_mildlyHardOnAverageToApprox_prefixTimeBoundedNat_log_succ 0
  exact ⟨p, hp, fun ht => (h ht).mildlyHardOnAverage⟩

/-! ### Prefix-free universal-sampler candidate OWF (converse for `K_pf^t`) -/

namespace PrefixUniversalOWF

/-- Bit width `⌊log₂(maxPrefixComplexity n)⌋ + 1` for binary encoding of prefix-free program
lengths `i ≤ maxPrefixComplexity n`. -/
noncomputable def prefixLenWidth (n : ℕ) : ℕ :=
  Nat.log 2 (maxPrefixComplexity n) + 1

/-- Total input length `prefixLenWidth n + maxPrefixComplexity n` of the prefix-free universal
candidate at parameter `n`. -/
noncomputable def prefixInputSchedule (n : ℕ) : ℕ :=
  prefixLenWidth n + maxPrefixComplexity n

theorem le_prefixInputSchedule (n : ℕ) : n + 1 ≤ prefixInputSchedule n := by
  dsimp [prefixInputSchedule, prefixLenWidth, maxPrefixComplexity]
  omega

/-- Decode the length prefix `i ≤ maxPrefixComplexity n` from `x`. -/
noncomputable def decodePrefixLen (n : ℕ) (x : List Bool) : ℕ :=
  BitString.boundedBinaryValue (maxPrefixComplexity n) (x.take (prefixLenWidth n))

theorem decodePrefixLen_le (n : ℕ) (x : List Bool) :
    decodePrefixLen n x ≤ maxPrefixComplexity n :=
  BitString.boundedBinaryValue_le _ _

/-- Extract the candidate prefix-free program of length at most `decodePrefixLen n x`. -/
noncomputable def decodePrefixProg (n : ℕ) (x : List Bool) : List Bool :=
  (x.drop (prefixLenWidth n)).take (decodePrefixLen n x)

theorem length_decodePrefixProg_le (n : ℕ) (x : List Bool) :
    (decodePrefixProg n x).length ≤ decodePrefixLen n x :=
  List.length_take_le _ _

/-- **Prefix-free universal-sampler candidate OWF family:** parses `x` into a program length
`i ≤ maxPrefixComplexity n` and a candidate prefix-free program `q` of length `i`, runs
`universalPrefixTMRunFor q (t n)`, and outputs `(i, universalPrefixTMRunFor q (t n))`. -/
@[expose] noncomputable def prefixUniversalCore (t : ℕ → ℕ) (n : ℕ) (x : List Bool) : List Bool :=
  encPair encUnary (encOption encBits)
    (decodePrefixLen n x, DescriptionMethod.universalPrefixTMRunFor (decodePrefixProg n x) (t n))

/-- Framed target image `(i, some y)` for `prefixUniversalCore`. -/
def targetImage (i : ℕ) (y : List Bool) : List Bool :=
  encPair encUnary (encOption encBits) (i, some y)

@[simp]
theorem targetImage_inj {i₁ i₂ : ℕ} {y₁ y₂ : List Bool} :
    targetImage i₁ y₁ = targetImage i₂ y₂ ↔ i₁ = i₂ ∧ y₁ = y₂ := by
  rw [targetImage, targetImage, (encPair encUnary (encOption encBits)).injective.eq_iff,
    Prod.mk.injEq, Option.some.injEq]

theorem prefixUniversalCore_eq_targetImage_iff {t : ℕ → ℕ} {n i : ℕ} {x y : List Bool} :
    prefixUniversalCore t n x = targetImage i y ↔
      decodePrefixLen n x = i ∧
        DescriptionMethod.universalPrefixTMRunFor (decodePrefixProg n x) (t n) = some y := by
  rw [prefixUniversalCore, targetImage, (encPair encUnary (encOption encBits)).injective.eq_iff,
    Prod.mk.injEq]

private theorem computableInPolyTime_natSize :
    ComputableInPolyTime Nat.size encUnary encUnary := by
  have h := (ComputableInPolyTime.encoding_length encNat).comp
    ComputableInPolyTime.unary_to_binary
  convert h using 1
  funext n
  simp only [Function.comp_apply, encNat_apply, Nat.size_eq_bits_len]

/-- `maxPrefixComplexity` is computable in unary polynomial time. -/
theorem computableInPolyTime_maxPrefixComplexity :
    ComputableInPolyTime maxPrefixComplexity encUnary encUnary := by
  unfold maxPrefixComplexity
  have hbase : ComputableInPolyTime (fun n : ℕ => n + copyOverhead) encUnary encUnary :=
    ComputableInPolyTime.unary_add' ComputableInPolyTime.id'
      (ComputableInPolyTime.const copyOverhead)
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' hbase
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        (computableInPolyTime_natSize.comp hbase)))
    (ComputableInPolyTime.const 2)

private theorem computableInPolyTime_prefixLenWidth :
    ComputableInPolyTime prefixLenWidth encUnary encUnary :=
  ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_log_two.comp computableInPolyTime_maxPrefixComplexity)
    (ComputableInPolyTime.const 1)

theorem computableInPolyTime_prefixInputSchedule :
    ComputableInPolyTime prefixInputSchedule encUnary encUnary :=
  ComputableInPolyTime.unary_add' computableInPolyTime_prefixLenWidth
    computableInPolyTime_maxPrefixComplexity

private theorem computableInPolyTime_decodePrefixLen {α : Type} {input : α ↪ List Bool}
    {n : α → ℕ} {x : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hx : ComputableInPolyTime x input encBits) :
    ComputableInPolyTime (fun a => decodePrefixLen (n a) (x a)) input encUnary :=
  ComputableInPolyTime.bitsBoundedBinaryValueWithInput
    (computableInPolyTime_maxPrefixComplexity.comp hn)
    (ComputableInPolyTime.bitsTakeWithInput hx (computableInPolyTime_prefixLenWidth.comp hn))

private theorem computableInPolyTime_decodePrefixProg {α : Type} {input : α ↪ List Bool}
    {n : α → ℕ} {x : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hx : ComputableInPolyTime x input encBits) :
    ComputableInPolyTime (fun a => decodePrefixProg (n a) (x a)) input encBits :=
  ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput hx (computableInPolyTime_prefixLenWidth.comp hn))
    (computableInPolyTime_decodePrefixLen hn hx)

private theorem computableInPolyTime_prefixUniversalCoreWithInput {α : Type} {input : α ↪ List Bool}
    {t : ℕ → ℕ} {n : α → ℕ} {x : α → List Bool}
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hx : ComputableInPolyTime x input encBits) :
    ComputableInPolyTime (fun a => prefixUniversalCore t (n a) (x a)) input encBits := by
  have hrun := DescriptionMethod.computableInPolyTime_universalPrefixTMRunFor.comp
    ((computableInPolyTime_decodePrefixProg hn hx).prod (ht.comp hn))
  exact ((computableInPolyTime_decodePrefixLen hn hx).prod hrun).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_targetImage {α : Type} {input : α ↪ List Bool}
    {i : α → ℕ} {y : α → List Bool}
    (hi : ComputableInPolyTime i input encUnary)
    (hy : ComputableInPolyTime y input encBits) :
    ComputableInPolyTime (fun a => targetImage (i a) (y a)) input encBits :=
  (hi.prod ((ComputableInPolyTime.optionSome encBits).comp hy)).of_enc_eq fun _ => rfl

theorem computableInPolyTime_prefixUniversalCore {t : ℕ → ℕ}
    (ht : ComputableInPolyTime t encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × List Bool => prefixUniversalCore t p.1 p.2)
      (encPair encUnary encBits) encBits :=
  computableInPolyTime_prefixUniversalCoreWithInput ht
    (ComputableInPolyTime.fst encUnary encBits)
    (ComputableInPolyTime.snd encUnary encBits)

/-- Preimage soundness: any preimage of `targetImage i y` under `prefixUniversalCore t n`
certifies `prefixTimeBoundedNat t y ≤ i`. -/
theorem prefixTimeBoundedNat_le_of_prefixUniversalCore_eq_targetImage
    {t : ℕ → ℕ} {n i : ℕ} {x y : List Bool}
    (hy : y.length = n) (ht : n + 1 ≤ t n) (h : prefixUniversalCore t n x = targetImage i y) :
    prefixTimeBoundedNat t y ≤ i := by
  obtain ⟨hdec, hrun⟩ := prefixUniversalCore_eq_targetImage_iff.mp h
  have ht_y : y.length + 1 ≤ t y.length := hy ▸ ht
  rw [prefixTimeBoundedNat_le_iff (prefixTimeBounded_ne_top ht_y), prefixTimeBounded_le_natCast_iff]
  refine ⟨decodePrefixProg n x, (length_decodePrefixProg_le n x).trans hdec.le, ?_⟩
  rw [hy, DescriptionMethod.universalPrefixTM_runFor, Option.mem_def, hrun]

private noncomputable def plantPrefix (t : ℕ → ℕ) (ht : ∀ n, n + 1 ≤ t n) (n : ℕ)
    (y : List Bool) : List Bool :=
  if hy : y.length = n then
    let i := prefixTimeBoundedNat t y
    let prog :=
      (exists_length_eq_prefixTimeBoundedNat (prefixTimeBounded_ne_top (hy ▸ ht n))).choose
    BitString.binaryWord (prefixLenWidth n) i ++ prog ++
      List.replicate (maxPrefixComplexity n - i) false
  else
    List.replicate (prefixInputSchedule n + 1) false ++ y

private theorem length_plantPrefix {t : ℕ → ℕ} (ht : ∀ n, n + 1 ≤ t n) {n : ℕ} {y : List Bool}
    (hy : y.length = n) :
    (plantPrefix t ht n y).length = prefixInputSchedule n := by
  subst hy
  have hi_le : prefixTimeBoundedNat t y ≤ maxPrefixComplexity y.length :=
    prefixTimeBoundedNat_le_maxPrefixComplexity (ht y.length)
  have hbw_len : (BitString.binaryWord (prefixLenWidth y.length)
      (prefixTimeBoundedNat t y)).length = prefixLenWidth y.length :=
    BitString.length_binaryWord
      (lt_of_le_of_lt hi_le (lt_dyadicSize (maxPrefixComplexity y.length)))
  have hprog_len :=
    (exists_length_eq_prefixTimeBoundedNat (prefixTimeBounded_ne_top (ht y.length))).choose_spec.2
  simp only [plantPrefix, ↓reduceDIte, List.length_append, hbw_len, hprog_len,
    List.length_replicate, prefixInputSchedule]
  omega

private theorem prefixUniversalCore_plantPrefix {t : ℕ → ℕ} (ht : ∀ n, n + 1 ≤ t n)
    {n : ℕ} {y : List Bool} (hy : y.length = n) :
    prefixUniversalCore t n (plantPrefix t ht n y) =
      targetImage (prefixTimeBoundedNat t y) y := by
  subst hy
  rw [prefixUniversalCore_eq_targetImage_iff]
  set i := prefixTimeBoundedNat t y
  set prog :=
    (exists_length_eq_prefixTimeBoundedNat (prefixTimeBounded_ne_top (ht y.length))).choose
  have hprog_spec :=
    (exists_length_eq_prefixTimeBoundedNat (prefixTimeBounded_ne_top (ht y.length))).choose_spec
  have hi_le : i ≤ maxPrefixComplexity y.length :=
    prefixTimeBoundedNat_le_maxPrefixComplexity (ht y.length)
  have hbw_len : (BitString.binaryWord (prefixLenWidth y.length) i).length =
      prefixLenWidth y.length :=
    BitString.length_binaryWord
      (lt_of_le_of_lt hi_le (lt_dyadicSize (maxPrefixComplexity y.length)))
  have hplant_eq : plantPrefix t ht y.length y =
      BitString.binaryWord (prefixLenWidth y.length) i ++
        (prog ++ List.replicate (maxPrefixComplexity y.length - i) false) := by
    simp only [plantPrefix, ↓reduceDIte, i, prog, List.append_assoc]
  have hdec : decodePrefixLen y.length (plantPrefix t ht y.length y) = i := by
    rw [decodePrefixLen, hplant_eq, List.take_left' hbw_len, BitString.boundedBinaryValue_eq,
      BitString.binaryValue_binaryWord, Nat.min_eq_right hi_le]
  refine ⟨hdec, ?_⟩
  rw [decodePrefixProg, hdec, hplant_eq, List.drop_left' hbw_len, List.take_left' hprog_spec.2,
    ← Option.mem_def, ← DescriptionMethod.universalPrefixTM_runFor]
  exact hprog_spec.1

private theorem plantPrefix_injective (t : ℕ → ℕ) (ht : ∀ n, n + 1 ≤ t n) (n : ℕ) :
    Function.Injective (plantPrefix t ht n) := by
  have hlen_iff (y : List Bool) :
      (plantPrefix t ht n y).length = prefixInputSchedule n ↔ y.length = n :=
    ⟨fun h => by
      by_contra hne
      simp only [plantPrefix, hne, ↓reduceDIte, List.length_append, List.length_replicate] at h
      omega, length_plantPrefix ht⟩
  intro y₁ y₂ h
  have hiff : y₁.length = n ↔ y₂.length = n := by rw [← hlen_iff, ← hlen_iff, h]
  by_cases hy₁ : y₁.length = n
  · have hy₂ : y₂.length = n := hiff.mp hy₁
    have hcore := congrArg (prefixUniversalCore t n) h
    rw [prefixUniversalCore_plantPrefix ht hy₁, prefixUniversalCore_plantPrefix ht hy₂,
      targetImage_inj] at hcore
    exact hcore.2
  · have hy₂ : y₂.length ≠ n := mt hiff.mpr hy₁
    simpa only [plantPrefix, hy₁, hy₂, ↓reduceDIte, List.append_cancel_left_eq] using h

private noncomputable def tryPrefixComplexity (t : ℕ → ℕ)
    (evalA : (ℕ × List Bool) → List Bool → List Bool)
    (n : ℕ) (y coins : List Bool) (i : ℕ) : Bool :=
  prefixUniversalCore t n ((evalA (n, targetImage i y) coins).take (prefixInputSchedule n)) ==
    targetImage i y

private noncomputable def bestPrefixSlack (t : ℕ → ℕ)
    (evalA : (ℕ × List Bool) → List Bool → List Bool)
    (n : ℕ) (y coins : List Bool) : ℕ :=
  Nat.findGreatest
    (fun k => tryPrefixComplexity t evalA n y coins (maxPrefixComplexity n - k) = true)
    (maxPrefixComplexity n)

private noncomputable def prefixHeuristicCand (t : ℕ → ℕ)
    (evalA : (ℕ × List Bool) → List Bool → List Bool)
    (y coins : List Bool) : ℕ :=
  maxPrefixComplexity y.length - bestPrefixSlack t evalA y.length y coins

private theorem prefixHeuristicCand_eq_of_tryPrefixComplexity {t : ℕ → ℕ}
    {evalA : (ℕ × List Bool) → List Bool → List Bool} {n : ℕ} {y coins : List Bool}
    (hy : y.length = n) (ht : n + 1 ≤ t n)
    (htry : tryPrefixComplexity t evalA n y coins (prefixTimeBoundedNat t y) = true) :
    prefixHeuristicCand t evalA y coins = prefixTimeBoundedNat t y := by
  have hi_le : prefixTimeBoundedNat t y ≤ maxPrefixComplexity n :=
    hy ▸ prefixTimeBoundedNat_le_maxPrefixComplexity (hy ▸ ht)
  set k₀ := maxPrefixComplexity n - prefixTimeBoundedNat t y
  have hk₀_le : k₀ ≤ maxPrefixComplexity n := Nat.sub_le _ _
  have hsub_k₀ : maxPrefixComplexity n - k₀ = prefixTimeBoundedNat t y := Nat.sub_sub_self hi_le
  have hk₀_try : tryPrefixComplexity t evalA n y coins (maxPrefixComplexity n - k₀) = true :=
    hsub_k₀.symm ▸ htry
  have hprop : tryPrefixComplexity t evalA n y coins
      (maxPrefixComplexity n - bestPrefixSlack t evalA n y coins) = true :=
    Nat.findGreatest_spec
      (P := fun k => tryPrefixComplexity t evalA n y coins (maxPrefixComplexity n - k) = true)
      hk₀_le hk₀_try
  have hle := prefixTimeBoundedNat_le_of_prefixUniversalCore_eq_targetImage hy ht
    (beq_iff_eq.mp hprop)
  have hk₀_best : k₀ ≤ bestPrefixSlack t evalA n y coins := Nat.le_findGreatest hk₀_le hk₀_try
  have hbest_max : bestPrefixSlack t evalA n y coins ≤ maxPrefixComplexity n :=
    Nat.findGreatest_le (maxPrefixComplexity n)
  have hbest_eq : bestPrefixSlack t evalA n y coins = k₀ := by omega
  rw [prefixHeuristicCand, hy, hbest_eq, hsub_k₀]

private noncomputable def prefixCoinBudget (cA dA n : ℕ) : ℕ :=
  cA * (3 * n + 2 * maxPrefixComplexity n + 5) ^ dA

private theorem le_prefixCoinBudget (cA dA : ℕ) {n i : ℕ} {y : List Bool}
    (hy : y.length = n) (hi : i ≤ maxPrefixComplexity n) :
    cA * ((encPair encUnary encBits (n, targetImage i y)).length + 1) ^ dA ≤
      prefixCoinBudget cA dA n := by
  rw [prefixCoinBudget, targetImage, length_encPair, encBits_apply, length_encPair]
  simp only [encUnary_apply, List.length_replicate, encOption_some, List.length_cons,
    encBits_apply, hy]
  exact Nat.mul_le_mul_left cA (Nat.pow_le_pow_left (by omega) dA)

private theorem isPPTOn_prefixHeuristic {t : ℕ → ℕ}
    (ht : ComputableInPolyTime t encUnary encUnary)
    {cA dA : ℕ} {evalA : (ℕ × List Bool) → List Bool → List Bool}
    (hevalA : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => evalA p.1 p.2)
      (encPair (encPair encUnary encBits) encBits) encBits) :
    IsPPTOn encBits encNat
      (fun y : List Bool =>
        prefixHeuristicCand t evalA y <$>
          BitString.sampleList (prefixCoinBudget cA dA y.length)) := by
  let E2 := encPair encBits encBits
  let E3 := encPair E2 encUnary
  have hlen_y : ComputableInPolyTime (fun y : List Bool => y.length) encBits encUnary :=
    ComputableInPolyTime.encoding_length encBits
  have hmax_y : ComputableInPolyTime
      (fun y : List Bool => maxPrefixComplexity y.length) encBits encUnary :=
    computableInPolyTime_maxPrefixComplexity.comp hlen_y
  have hbudget : ComputableInPolyTime
      (fun y : List Bool => prefixCoinBudget cA dA y.length) encBits encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const cA)
      ((ComputableInPolyTime.unary_pow dA).comp
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hlen_y)
            (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hmax_y))
          (ComputableInPolyTime.const 5)))
  have htry : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × ℕ =>
        decide (tryPrefixComplexity t evalA q.1.1.length q.1.1 q.1.2
          (maxPrefixComplexity q.1.1.length - q.2) = true))
      E3 encBool := by
    have hsimp_eq : (fun q : (List Bool × List Bool) × ℕ =>
        decide (tryPrefixComplexity t evalA q.1.1.length q.1.1 q.1.2
          (maxPrefixComplexity q.1.1.length - q.2) = true)) =
      (fun q : (List Bool × List Bool) × ℕ =>
        prefixUniversalCore t q.1.1.length
          ((evalA (q.1.1.length,
            targetImage (maxPrefixComplexity q.1.1.length - q.2) q.1.1) q.1.2).take
            (prefixInputSchedule q.1.1.length)) ==
          targetImage (maxPrefixComplexity q.1.1.length - q.2) q.1.1) := by
      funext q
      have hdecide (b : Bool) : decide (b = true) = b := by cases b <;> rfl
      exact hdecide _
    rw [hsimp_eq]
    have hy : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => q.1.1)
        E3 encBits := (ComputableInPolyTime.fst _ _).fst'
    have hcoins : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => q.1.2)
        E3 encBits := (ComputableInPolyTime.fst _ _).snd'
    have hk : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => q.2)
        E3 encUnary := ComputableInPolyTime.snd _ _
    have hn : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => q.1.1.length)
        E3 encUnary := hlen_y.comp hy
    have hi : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × ℕ => maxPrefixComplexity q.1.1.length - q.2)
        E3 encUnary :=
      ComputableInPolyTime.unary_sub' (computableInPolyTime_maxPrefixComplexity.comp hn) hk
    have htarget := computableInPolyTime_targetImage hi hy
    have hev : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × ℕ =>
          evalA (q.1.1.length, targetImage (maxPrefixComplexity q.1.1.length - q.2) q.1.1) q.1.2)
        E3 encBits := hevalA.comp ((hn.prod htarget).prod hcoins)
    have htk := ComputableInPolyTime.bitsTakeWithInput hev
      (computableInPolyTime_prefixInputSchedule.comp hn)
    exact (computableInPolyTime_prefixUniversalCoreWithInput ht hn htk).beq htarget
  have hbest : ComputableInPolyTime
      (fun p : List Bool × List Bool => bestPrefixSlack t evalA p.1.length p.1 p.2)
      E2 encUnary :=
    ComputableInPolyTime.findGreatest (hmax_y.comp (ComputableInPolyTime.fst _ _)) htry
  have hcand_unary : ComputableInPolyTime
      (fun p : List Bool × List Bool => prefixHeuristicCand t evalA p.1 p.2)
      E2 encUnary :=
    ComputableInPolyTime.unary_sub' (hmax_y.comp (ComputableInPolyTime.fst _ _)) hbest
  exact IsPPTOn.map_with (ComputableInPolyTime.sampleList hbudget)
    (ComputableInPolyTime.unary_to_binary.comp hcand_unary)

private theorem two_pow_natSize_le (m : ℕ) : 2 ^ m.size ≤ 2 * m + 1 := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  · have hpos : 0 < m.size := Nat.size_pos.mpr hm
    have h1 : 2 ^ (m.size - 1) ≤ m := Nat.lt_size.mp (by omega)
    have h2 : 2 ^ m.size = 2 * 2 ^ (m.size - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
    omega

private theorem two_pow_prefix_overhead_le (n : ℕ) :
    2 ^ (prefixLenWidth n + copyOverhead + 2 * (n + copyOverhead).size + 2) ≤
      2 ^ (copyOverhead + 3) * (3 * (n + copyOverhead) + 5) *
        (2 * (n + copyOverhead) + 1) ^ 2 := by
  have hsz_le : (n + copyOverhead).size ≤ n + copyOverhead := Nat.size_le_self _
  have hmax_le : maxPrefixComplexity n + 1 ≤ 3 * (n + copyOverhead) + 5 := by
    unfold maxPrefixComplexity; omega
  have hlw : 2 ^ prefixLenWidth n ≤ 2 * (3 * (n + copyOverhead) + 5) :=
    (dyadicSize_le (maxPrefixComplexity n)).trans (Nat.mul_le_mul_left 2 hmax_le)
  have h2sz : 2 ^ (2 * (n + copyOverhead).size) ≤ (2 * (n + copyOverhead) + 1) ^ 2 := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (two_pow_natSize_le _) 2
  calc 2 ^ (prefixLenWidth n + copyOverhead + 2 * (n + copyOverhead).size + 2)
      = 2 ^ prefixLenWidth n * 2 ^ (copyOverhead + 2) * 2 ^ (2 * (n + copyOverhead).size) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
    _ ≤ (2 * (3 * (n + copyOverhead) + 5)) * 2 ^ (copyOverhead + 2) *
          (2 * (n + copyOverhead) + 1) ^ 2 := by
        gcongr
    _ = 2 ^ (copyOverhead + 3) * (3 * (n + copyOverhead) + 5) *
          (2 * (n + copyOverhead) + 1) ^ 2 := by
        rw [show copyOverhead + 3 = (copyOverhead + 2) + 1 by omega, pow_succ']
        ring

private theorem prefix_heuristic_fail_mul_le_family_fail {t : ℕ → ℕ} (ht : ∀ n, n + 1 ≤ t n)
    {A : Inverter} {cA dA : ℕ} {evalA : (ℕ × List Bool) → List Bool → List Bool}
    (hlawA : ∀ (a : ℕ × List Bool) (length : ℕ),
      cA * ((encPair encUnary encBits a).length + 1) ^ dA ≤ length →
        ProbComp.eval (A a.1 a.2) = (BitString.uniformList length).map (evalA a))
    (n : ℕ) :
    (2 ^ (prefixLenWidth n + copyOverhead + 2 * (n + copyOverhead).size + 2) : ENNReal)⁻¹ *
      (((BitString.uniformList n).bind fun y =>
        (BitString.uniformList (prefixCoinBudget cA dA n)).map fun coins =>
          decide (prefixHeuristicCand t evalA y coins = prefixTimeBoundedNat t y)) false) ≤
      (ProbComp.eval
        (OneWayReindex.familyInversionGame
          prefixInputSchedule (prefixUniversalCore t) A n)) false := by
  classical
  let B := prefixCoinBudget cA dA n
  let failH (y : List Bool) : ENNReal :=
    ((BitString.uniformList B).map fun coins =>
      decide (prefixHeuristicCand t evalA y coins = prefixTimeBoundedNat t y)) false
  let failA (x : List Bool) : ENNReal :=
    ((ProbComp.eval (A n (prefixUniversalCore t n x))).map fun candidate =>
      prefixUniversalCore t n (candidate.take (prefixInputSchedule n)) ==
        prefixUniversalCore t n x) false
  let plantBS (y : BitString n) : BitString (prefixInputSchedule n) :=
    BitString.ofList (prefixInputSchedule n) (plantPrefix t ht n (List.ofFn y))
  have hplantBS_ofFn (y : BitString n) :
      List.ofFn (plantBS y) = plantPrefix t ht n (List.ofFn y) :=
    BitString.ofFn_ofList (length_plantPrefix ht List.length_ofFn)
  have hplantBS_inj : Function.Injective plantBS := fun y₁ y₂ h => by
    have h1 := congrArg List.ofFn h
    rw [hplantBS_ofFn, hplantBS_ofFn] at h1
    exact List.ofFn_inj.mp (plantPrefix_injective t ht n h1)
  have hunif_bind_apply {α : Type} (m : ℕ) (P : List Bool → PMF α) (a : α) :
      ((BitString.uniformList m).bind P) a =
        ∑ x : BitString m, (2 ^ m : ENNReal)⁻¹ * P (List.ofFn x) a := by
    simp only [BitString.uniformList, PMF.bind_map, PMF.bind_apply, tsum_fintype,
      PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat, Function.comp_def]
  have hgame :
      (ProbComp.eval
        (OneWayReindex.familyInversionGame prefixInputSchedule (prefixUniversalCore t) A n)) false =
        ∑ x : BitString (prefixInputSchedule n),
          (2 ^ prefixInputSchedule n : ENNReal)⁻¹ * failA (List.ofFn x) := by
    have h1 :
        ProbComp.eval
          (OneWayReindex.familyInversionGame prefixInputSchedule (prefixUniversalCore t) A n) =
          (BitString.uniformList (prefixInputSchedule n)).bind fun x =>
            (ProbComp.eval (A n (prefixUniversalCore t n x))).map fun candidate =>
              prefixUniversalCore t n (candidate.take (prefixInputSchedule n)) ==
                prefixUniversalCore t n x := by
      unfold OneWayReindex.familyInversionGame
      simp only [ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure, PMF.map,
        Function.comp_def]
    rw [h1, hunif_bind_apply]
  rw [hgame, hunif_bind_apply, Finset.mul_sum]
  set ov := prefixLenWidth n + copyOverhead + 2 * (n + copyOverhead).size + 2
  have hsched_eq : prefixInputSchedule n = ov + n := by
    dsimp [ov, prefixInputSchedule, maxPrefixComplexity]
    omega
  have hpow_inv :
      (2 ^ ov : ENNReal)⁻¹ * (2 ^ n : ENNReal)⁻¹ = (2 ^ prefixInputSchedule n : ENNReal)⁻¹ := by
    rw [hsched_eq, pow_add (2 : ENNReal) ov n,
      ENNReal.mul_inv (Or.inl (by positivity))
        (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))]
  have hterm (y : BitString n) :
      (2 ^ ov : ENNReal)⁻¹ * ((2 ^ n : ENNReal)⁻¹ * failH (List.ofFn y)) ≤
        (2 ^ prefixInputSchedule n : ENNReal)⁻¹ * failA (List.ofFn (plantBS y)) := by
    rw [← mul_assoc, hpow_inv]
    gcongr
    have hy : (List.ofFn y).length = n := List.length_ofFn
    have hty : (List.ofFn y).length + 1 ≤ t (List.ofFn y).length := by
      rw [hy]; exact ht n
    have hi_le : prefixTimeBoundedNat t (List.ofFn y) ≤ maxPrefixComplexity n := by
      simpa only [hy] using prefixTimeBoundedNat_le_maxPrefixComplexity hty
    have hcore_p :
        prefixUniversalCore t n (List.ofFn (plantBS y)) =
          targetImage (prefixTimeBoundedNat t (List.ofFn y)) (List.ofFn y) := by
      rw [hplantBS_ofFn]
      exact prefixUniversalCore_plantPrefix ht hy
    have hbudget := le_prefixCoinBudget cA dA hy hi_le
    have hfailA_eq :
        failA (List.ofFn (plantBS y)) =
          ((BitString.uniformList B).map fun coins =>
            tryPrefixComplexity t evalA n (List.ofFn y) coins
              (prefixTimeBoundedNat t (List.ofFn y))) false := by
      dsimp only [failA, tryPrefixComplexity]
      rw [hcore_p, hlawA (n, targetImage (prefixTimeBoundedNat t (List.ofFn y)) (List.ofFn y)) B
        hbudget, PMF.map_comp]
      rfl
    rw [hfailA_eq]
    dsimp only [failH]
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_le_tsum fun coins => ?_
    split_ifs with h1 h2
    · rfl
    · cases hb : tryPrefixComplexity t evalA n (List.ofFn y) coins
          (prefixTimeBoundedNat t (List.ofFn y))
      · exact (h2 hb.symm).elim
      · exact absurd (prefixHeuristicCand_eq_of_tryPrefixComplexity hy (ht n) hb)
          (by simpa using h1)
    · exact zero_le
    · rfl
  calc
    ∑ y : BitString n, (2 ^ ov : ENNReal)⁻¹ * ((2 ^ n : ENNReal)⁻¹ * failH (List.ofFn y)) ≤
      ∑ y : BitString n,
        (2 ^ prefixInputSchedule n : ENNReal)⁻¹ * failA (List.ofFn (plantBS y)) :=
      Finset.sum_le_sum fun y _ => hterm y
    _ = ∑ x ∈ Finset.univ.image plantBS,
        (2 ^ prefixInputSchedule n : ENNReal)⁻¹ * failA (List.ofFn x) :=
      (Finset.sum_image (f := fun x =>
        (2 ^ prefixInputSchedule n : ENNReal)⁻¹ * failA (List.ofFn x))
        fun _ _ _ _ h => hplantBS_inj h).symm
    _ ≤ ∑ x : BitString (prefixInputSchedule n),
        (2 ^ prefixInputSchedule n : ENNReal)⁻¹ * failA (List.ofFn x) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le

end PrefixUniversalOWF

open PrefixUniversalOWF

/-- **Prefix-free universal-sampler weak OWF:** if `prefixTimeBoundedNat t` is mildly hard on
average for a unary polynomial-time `t(n) ≥ n + 1`, then the schedule-reindexed prefix-free
universal sampler `OneWayReindex.reindex prefixInputSchedule (prefixUniversalCore t)` is a
weak one-way function. -/
theorem weakOneWay_reindex_prefixUniversalCore
    {t : ℕ → ℕ} (ht_comp : ComputableInPolyTime t encUnary encUnary)
    (ht : ∀ n, n + 1 ≤ t n)
    (hK : MildlyHardOnAverage (prefixTimeBoundedNat t)) :
    WeakOneWay (OneWayReindex.reindex prefixInputSchedule (prefixUniversalCore t)) := by
  obtain ⟨p, hp_pos, hK_hard⟩ := hK
  let C : ℕ := 2 ^ (copyOverhead + 3)
  let polyOv : Polynomial ℕ :=
    Polynomial.C C *
      (Polynomial.C 3 * (Polynomial.X + Polynomial.C copyOverhead) + Polynomial.C 5) *
      (Polynomial.C 2 * (Polynomial.X + Polynomial.C copyOverhead) + 1) ^ 2
  let q : Polynomial ℕ := polyOv * p
  have hpolyOv_eval (n : ℕ) :
      polyOv.eval n = C * (3 * (n + copyOverhead) + 5) * (2 * (n + copyOverhead) + 1) ^ 2 := by
    simp [polyOv]
  have hpolyOv_pos (n : ℕ) : 0 < polyOv.eval n := by
    rw [hpolyOv_eval]; positivity
  have hq_eval (n : ℕ) : q.eval n = polyOv.eval n * p.eval n := by simp [q]
  have hq_pos (n : ℕ) : 0 < q.eval n := by
    rw [hq_eval]; exact Nat.mul_pos (hpolyOv_pos n) (hp_pos n)
  refine OneWayReindex.weakOneWay computableInPolyTime_prefixInputSchedule le_prefixInputSchedule
    (computableInPolyTime_prefixUniversalCore ht_comp) hq_pos fun A hA => ?_
  obtain ⟨cA, dA, evalA, hevalA, _, hlawA⟩ := hA.on.exists_total_seeded_evaluator
  let H (y : List Bool) : ProbComp ℕ :=
    prefixHeuristicCand t evalA y <$> BitString.sampleList (prefixCoinBudget cA dA y.length)
  have hH_ppt : IsPPTOn encBits encNat H := isPPTOn_prefixHeuristic ht_comp hevalA
  filter_upwards [hK_hard H hH_ppt] with n hn_H
  let B := prefixCoinBudget cA dA n
  let distH : PMF Bool :=
    (BitString.uniformList n).bind fun y =>
      (BitString.uniformList B).map fun coins =>
        decide (prefixHeuristicCand t evalA y coins = prefixTimeBoundedNat t y)
  let distA : PMF Bool :=
    ProbComp.eval
      (OneWayReindex.familyInversionGame prefixInputSchedule (prefixUniversalCore t) A n)
  have hdistH_eq :
      ((BitString.uniformList n).bind fun y =>
        (ProbComp.eval (H y)).map fun v => decide (v = prefixTimeBoundedNat t y)) = distH := by
    dsimp only [distH, H]
    refine PMF.bind_congr_on_support _ _ _ fun y hy => ?_
    have hlen : y.length = n := BitString.length_of_mem_support_uniformList hy
    simp [hlen, B, PMF.map, Function.comp_def]
  rw [PMF.monad_bind_eq_bind, hdistH_eq] at hn_H
  have hsumH := PMF.toReal_true_add_toReal_false distH
  have hsumA := PMF.toReal_true_add_toReal_false distA
  have hfailH_ge : 1 / ((p.eval n : ℕ) : ℝ) ≤ (distH false).toReal := by linarith
  have hfail_real := prefix_heuristic_fail_mul_le_family_fail ht hlawA n
  ennreal_to_real at hfail_real
  have hpow_le : (2 : ℝ) ^ (prefixLenWidth n + copyOverhead + 2 * (n + copyOverhead).size + 2) ≤
      ((polyOv.eval n : ℕ) : ℝ) := by
    rw [hpolyOv_eval]
    exact_mod_cast two_pow_prefix_overhead_le n
  have hinv_ge :
      1 / ((polyOv.eval n : ℕ) : ℝ) ≤
        ((2 : ℝ) ^ (prefixLenWidth n + copyOverhead + 2 * (n + copyOverhead).size + 2))⁻¹ := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity) hpow_le
  have hfailA_ge : 1 / ((q.eval n : ℕ) : ℝ) ≤ (distA false).toReal := by
    have hq_cast : ((q.eval n : ℕ) : ℝ) = ((polyOv.eval n : ℕ) : ℝ) * ((p.eval n : ℕ) : ℝ) := by
      rw [hq_eval]; push_cast; ring
    rw [hq_cast, ← one_div_mul_one_div]
    exact (mul_le_mul hinv_ge hfailH_ge (by positivity) (by positivity)).trans hfail_real
  change (distA true).toReal ≤ _
  linarith

/-- Average-case hardness of prefix-free `K_pf^t` implies the existence of a strong one-way
function (via Yao hardness amplification on the prefix-free universal-sampler weak OWF). -/
theorem exists_oneWay_of_mildlyHardOnAverage_prefixTimeBoundedNat
    {t : ℕ → ℕ} (ht_comp : ComputableInPolyTime t encUnary encUnary)
    (ht : ∀ n, n + 1 ≤ t n)
    (hK : MildlyHardOnAverage (prefixTimeBoundedNat t)) :
    ∃ F : List Bool → List Bool, OneWay F :=
  exists_oneWay_of_exists_weakOneWay
    ⟨OneWayReindex.reindex prefixInputSchedule (prefixUniversalCore t),
      weakOneWay_reindex_prefixUniversalCore ht_comp ht hK⟩

/-- Existential polynomial time-bound form: average-case hardness of `prefixTimeBoundedNat p.eval`
implies the existence of one-way functions. -/
theorem exists_oneWay_of_exists_mildlyHardOnAverage_prefixTimeBoundedNat
    (h : ∃ p : Polynomial ℕ, (∀ n, n + 1 ≤ p.eval n) ∧
      MildlyHardOnAverage (prefixTimeBoundedNat fun n => p.eval n)) :
    ∃ F : List Bool → List Bool, OneWay F :=
  let ⟨p, hp, hK⟩ := h
  exists_oneWay_of_mildlyHardOnAverage_prefixTimeBoundedNat
    (ComputableInPolyTime.unary_eval p) hp hK

/-- **Prefix-free `K_pf^t` characterization of one-way functions:** one-way functions exist if and
only if there exists a polynomial `p(n) ≥ n + 1` such that `prefixTimeBoundedNat p.eval` is
mildly hard on average against uniform strict PPT heuristics. -/
theorem exists_oneWay_iff_exists_mildlyHardOnAverage_prefixTimeBoundedNat :
    (∃ f : List Bool → List Bool, OneWay f) ↔
      (∃ p : Polynomial ℕ, (∀ n, n + 1 ≤ p.eval n) ∧
        MildlyHardOnAverage (prefixTimeBoundedNat fun n => p.eval n)) :=
  ⟨fun ⟨_, hf⟩ =>
    let ⟨p, hp, hhard⟩ := hf.exists_mildlyHardOnAverage_prefixTimeBoundedNat
    ⟨p, hp, hhard fun _ => le_rfl⟩,
    exists_oneWay_of_exists_mildlyHardOnAverage_prefixTimeBoundedNat⟩

/-- **Prefix-free `O(log n)`-approximation characterization of one-way functions:** one-way
functions exist if and only if for every `d` there exists a polynomial `p(n) ≥ n + 1` such that
for all `t ≥ p`, `prefixTimeBoundedNat t` is mildly hard on average to symmetrically approximate
within `d * ⌊log₂ n⌋`. -/
theorem exists_oneWay_iff_forall_exists_mildlyHardOnAverageToApprox_prefixTimeBoundedNat :
    (∃ f : List Bool → List Bool, OneWay f) ↔
      (∀ d : ℕ, ∃ p : Polynomial ℕ, (∀ n, n + 1 ≤ p.eval n) ∧
        ∀ {t : ℕ → ℕ}, (∀ n, p.eval n ≤ t n) →
          MildlyHardOnAverageToApprox (fun n => d * Nat.log 2 n) (prefixTimeBoundedNat t)) :=
  ⟨fun ⟨_, hf⟩ d => hf.exists_mildlyHardOnAverageToApprox_prefixTimeBoundedNat d, fun h =>
    let ⟨p, hp, hhard⟩ := h 0
    exists_oneWay_of_exists_mildlyHardOnAverage_prefixTimeBoundedNat
      ⟨p, hp, (hhard fun _ => le_rfl).mildlyHardOnAverage⟩⟩

/-- **Entropy-preserving sampler characterization of one-way functions:** one-way functions exist
if and only if there exists a `(1 / n^2)`-secure entropy-preserving sampler with stretch
`n + 3 * ⌊log₂ n⌋`. -/
theorem exists_oneWay_iff_exists_entropyPreservingSampler :
    (∃ f : List Bool → List Bool, OneWay f) ↔
      (∃ (G : List Bool → List Bool) (α : ℕ),
        EntropyPreservingSampler G (fun n => n + 3 * Nat.log 2 n)
          (fun n => 1 / (n : ℝ) ^ 2) α) := by
  constructor
  · rintro ⟨_, hf⟩
    obtain ⟨G, α, hG⟩ := hf.exists_condEPPRG 2 3
    exact ⟨G, α, hG.entropyPreservingSampler⟩
  · rintro ⟨G, α, hG⟩
    obtain ⟨p, hp, hhard⟩ := hG.condEPPRG.exists_mildlyHardOnAverage_timeBoundedNat le_rfl
    exact exists_oneWay_of_exists_mildlyHardOnAverage_timeBoundedNat
      ⟨p, hp, hhard fun _ => le_rfl⟩

end Cslib.Crypto

/-! ## : Unified Structural Equivalence, MCSP Consequences, and Non-Vacuity -/

namespace Cslib.MCSP

open Cslib.Complexity Cslib.Crypto Cslib.Kolmogorov Turing.MultiTapeTM

/-- **Decisional plain `K^t` search-to-decision equivalence:** for any unary polynomial-time
time bound `t(n) ≥ n + 1`, deciding `timeBoundedNat t x ≤ s` on uniform `(x, s)` is mildly hard
on average if and only if computing `timeBoundedNat t x` exactly is mildly hard on average. -/
theorem mildlyHardOnAverageDecision_timeBoundedNat_iff {t : ℕ → ℕ}
    (ht : ∀ n, n + 1 ≤ t n) :
    MildlyHardOnAverageDecision LiuPassConverse.maxComplexity (timeBoundedNat t) ↔
      MildlyHardOnAverage (timeBoundedNat t) := by
  have hmax_poly : ComputableInPolyTime LiuPassConverse.maxComplexity encUnary encUnary :=
    ComputableInPolyTime.unary_add' ComputableInPolyTime.id'
      (ComputableInPolyTime.const copyOverhead)
  exact mildlyHardOnAverageDecision_iff_mildlyHardOnAverage hmax_poly fun x =>
    timeBoundedNat_le_length_add (ht x.length)

/-- **Decisional prefix-free `K_pf^t` search-to-decision equivalence:** for any time bound
`t(n) ≥ n + 1`, deciding `prefixTimeBoundedNat t x ≤ s` on uniform `(x, s)` is mildly hard on
average if and only if computing `prefixTimeBoundedNat t x` exactly is mildly hard on average. -/
theorem mildlyHardOnAverageDecision_prefixTimeBoundedNat_iff {t : ℕ → ℕ}
    (ht : ∀ n, n + 1 ≤ t n) :
    MildlyHardOnAverageDecision maxPrefixComplexity (prefixTimeBoundedNat t) ↔
      MildlyHardOnAverage (prefixTimeBoundedNat t) :=
  mildlyHardOnAverageDecision_iff_mildlyHardOnAverage
    PrefixUniversalOWF.computableInPolyTime_maxPrefixComplexity
    fun x => prefixTimeBoundedNat_le_maxPrefixComplexity (ht x.length)

/-- **Unified structural equivalence between one-way functions, entropy-preserving samplers, and
average-case time-bounded Kolmogorov complexity hardness:**
the following eight statements are equivalent:
1. Strong one-way functions exist;
2. Weak one-way functions exist;
3. There exists a polynomial `p(n) ≥ n + 1` such that plain `K^p` is mildly hard on average;
4. There exists a polynomial `p(n) ≥ n + 1` such that prefix-free `K_pf^p` is mildly hard on
   average;
5. For every `d`, there exists a polynomial `p(n) ≥ n + 1` such that for all `t ≥ p`,
   prefix-free `K_pf^t` is mildly hard on average to approximate within `d * ⌊log₂ n⌋`;
6. There exists a polynomial `p(n) ≥ n + 1` such that the decisional threshold problem for plain
   `K^p` is mildly hard on average on uniform `(x, s)`;
7. There exists a polynomial `p(n) ≥ n + 1` such that the decisional threshold problem for
   prefix-free `K_pf^p` is mildly hard on average on uniform `(x, s)`;
8. There exists a `(1 / n^2)`-secure conditional entropy-preserving sampler with stretch
   `n + 3 * ⌊log₂ n⌋`. -/
theorem exists_oneWay_metacomplexity_tfae :
    List.TFAE
      [ (∃ f : List Bool → List Bool, OneWay f),
        (∃ f : List Bool → List Bool, WeakOneWay f),
        (∃ p : Polynomial ℕ, (∀ n, n + 1 ≤ p.eval n) ∧
          MildlyHardOnAverage (timeBoundedNat fun n => p.eval n)),
        (∃ p : Polynomial ℕ, (∀ n, n + 1 ≤ p.eval n) ∧
          MildlyHardOnAverage (prefixTimeBoundedNat fun n => p.eval n)),
        (∀ d : ℕ, ∃ p : Polynomial ℕ, (∀ n, n + 1 ≤ p.eval n) ∧
          ∀ {t : ℕ → ℕ}, (∀ n, p.eval n ≤ t n) →
            MildlyHardOnAverageToApprox (fun n => d * Nat.log 2 n) (prefixTimeBoundedNat t)),
        (∃ p : Polynomial ℕ, (∀ n, n + 1 ≤ p.eval n) ∧
          MildlyHardOnAverageDecision LiuPassConverse.maxComplexity
            (timeBoundedNat fun n => p.eval n)),
        (∃ p : Polynomial ℕ, (∀ n, n + 1 ≤ p.eval n) ∧
          MildlyHardOnAverageDecision maxPrefixComplexity
            (prefixTimeBoundedNat fun n => p.eval n)),
        (∃ (G : List Bool → List Bool) (α : ℕ),
          EntropyPreservingSampler G (fun n => n + 3 * Nat.log 2 n)
            (fun n => 1 / (n : ℝ) ^ 2) α) ] := by
  have h12 : (∃ f : List Bool → List Bool, OneWay f) ↔
      (∃ f : List Bool → List Bool, WeakOneWay f) :=
    ⟨fun ⟨f, hf⟩ => ⟨f, hf.weakOneWay⟩, exists_oneWay_of_exists_weakOneWay⟩
  have h13 := exists_oneWay_iff_exists_mildlyHardOnAverage_timeBoundedNat
  have h14 := exists_oneWay_iff_exists_mildlyHardOnAverage_prefixTimeBoundedNat
  have h15 := exists_oneWay_iff_forall_exists_mildlyHardOnAverageToApprox_prefixTimeBoundedNat
  have h36 :
      (∃ p : Polynomial ℕ, (∀ n, n + 1 ≤ p.eval n) ∧
        MildlyHardOnAverage (timeBoundedNat fun n => p.eval n)) ↔
      (∃ p : Polynomial ℕ, (∀ n, n + 1 ≤ p.eval n) ∧
        MildlyHardOnAverageDecision LiuPassConverse.maxComplexity
          (timeBoundedNat fun n => p.eval n)) :=
    exists_congr fun p => and_congr_right fun hp =>
      (mildlyHardOnAverageDecision_timeBoundedNat_iff hp).symm
  have h47 :
      (∃ p : Polynomial ℕ, (∀ n, n + 1 ≤ p.eval n) ∧
        MildlyHardOnAverage (prefixTimeBoundedNat fun n => p.eval n)) ↔
      (∃ p : Polynomial ℕ, (∀ n, n + 1 ≤ p.eval n) ∧
        MildlyHardOnAverageDecision maxPrefixComplexity
          (prefixTimeBoundedNat fun n => p.eval n)) :=
    exists_congr fun p => and_congr_right fun hp =>
      (mildlyHardOnAverageDecision_prefixTimeBoundedNat_iff hp).symm
  have h18 := exists_oneWay_iff_exists_entropyPreservingSampler
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := h13
  tfae_have 1 ↔ 4 := h14
  tfae_have 1 ↔ 5 := h15
  tfae_have 3 ↔ 6 := h36
  tfae_have 4 ↔ 7 := h47
  tfae_have 1 ↔ 8 := h18
  tfae_finish

/-- If prefix-free `K_pf^t` is mildly hard on average for some unary polynomial-time time bound
`t(n) ≥ n + 1`, then `MCSP` is not in `BPP`. -/
theorem MCSP_notMem_BPP_of_mildlyHardOnAverage_prefixTimeBoundedNat
    {t : ℕ → ℕ} (ht_comp : ComputableInPolyTime t encUnary encUnary)
    (ht : ∀ n, n + 1 ≤ t n)
    (hK : MildlyHardOnAverage (prefixTimeBoundedNat t)) :
    MCSP ∉ BPP MCSP.encInstance := fun hBPP =>
  let ⟨f, hf⟩ := exists_oneWay_of_mildlyHardOnAverage_prefixTimeBoundedNat ht_comp ht hK
  not_oneWay_of_MCSP_mem_BPP hBPP f hf

/-- If the decisional threshold problem for plain `K^t` is mildly hard on average for some unary
polynomial-time `t(n) ≥ n + 1`, then `MCSP` is not in `BPP`. -/
theorem MCSP_notMem_BPP_of_mildlyHardOnAverageDecision_timeBoundedNat
    {t : ℕ → ℕ} (ht_comp : ComputableInPolyTime t encUnary encUnary)
    (ht : ∀ n, n + 1 ≤ t n)
    (hK : MildlyHardOnAverageDecision LiuPassConverse.maxComplexity (timeBoundedNat t)) :
    MCSP ∉ BPP MCSP.encInstance := fun hBPP =>
  let ⟨f, hf⟩ := exists_oneWay_of_mildlyHardOnAverage_timeBoundedNat ht_comp ht
    ((mildlyHardOnAverageDecision_timeBoundedNat_iff ht).mp hK)
  not_oneWay_of_MCSP_mem_BPP hBPP f hf

/-- If prefix-free `K_pf^t` is mildly hard on average for some unary polynomial-time `t(n) ≥ n + 1`,
then `SAT ∉ P` (and in particular `P ≠ NP`). -/
theorem SAT_notMem_P_of_mildlyHardOnAverage_prefixTimeBoundedNat
    {t : ℕ → ℕ} (ht_comp : ComputableInPolyTime t encUnary encUnary)
    (ht : ∀ n, n + 1 ≤ t n)
    (hK : MildlyHardOnAverage (prefixTimeBoundedNat t)) :
    SAT ∉ P encCNF :=
  let ⟨_, hf⟩ := exists_oneWay_of_mildlyHardOnAverage_prefixTimeBoundedNat ht_comp ht hK
  hf.SAT_notMem_P

/-- Contrapositive: if `MCSP ∈ BPP`, then no unary polynomial-time `t(n) ≥ n + 1` makes
`prefixTimeBoundedNat t` mildly hard on average. -/
theorem not_mildlyHardOnAverage_prefixTimeBoundedNat_of_MCSP_mem_BPP
    (hBPP : MCSP ∈ BPP MCSP.encInstance)
    {t : ℕ → ℕ} (ht_comp : ComputableInPolyTime t encUnary encUnary)
    (ht : ∀ n, n + 1 ≤ t n) :
    ¬ MildlyHardOnAverage (prefixTimeBoundedNat t) := fun hK =>
  MCSP_notMem_BPP_of_mildlyHardOnAverage_prefixTimeBoundedNat ht_comp ht hK hBPP

/-- Non-vacuity witness for the clock hypothesis `∀ n, n + 1 ≤ t n`: at the zero step budget
`t = 0`, `prefixTimeBoundedNat (fun _ => 0)` is identically `0` and therefore fails both exact
and decisional mild average-case hardness. -/
theorem not_mildlyHardOnAverage_prefixTimeBoundedNat_zero :
    ¬ MildlyHardOnAverage (prefixTimeBoundedNat fun _ => 0) := by
  have hzero : prefixTimeBoundedNat (fun _ => 0) = fun _ => 0 := by
    funext x
    simp [prefixTimeBoundedNat]
  rw [hzero]
  exact not_mildlyHardOnAverage_zero

/-- Zero step budget also fails decisional mild average-case hardness. -/
theorem not_mildlyHardOnAverageDecision_prefixTimeBoundedNat_zero :
    ¬ MildlyHardOnAverageDecision maxPrefixComplexity (prefixTimeBoundedNat fun _ => 0) := by
  have hzero : prefixTimeBoundedNat (fun _ => 0) = fun _ => 0 := by
    funext x
    simp [prefixTimeBoundedNat]
  rw [hzero]
  exact not_mildlyHardOnAverageDecision_const maxPrefixComplexity 0

end Cslib.MCSP
