module

public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.Divergence
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.PMF.Event
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.EReal.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Flat Distributions, Conditional Relative Entropy, Quantile KL Divergence, and Rejection Convexity

This module develops discrete information-theoretic primitives for finite probability mass
functions on top of `Cslib.Probability.PMF` and `InformationTheory.klDiv`:

* **Flat distributions**: discrete distributions that are uniform over their support, together with
  support-cardinality formulas for surprisal and Shannon entropy, preservation under injective maps,
  and the chain rule for sample and expected Shannon entropy.
* **Sample and conditional relative entropy in bits**: extended-real sample relative entropy
  `sampleKLDiv`, bit-scaled Kullback–Leibler divergence `klDivBits`, conditional sample and expected
  relative entropy (`condSampleKLDiv`, `condKLDivBits`), the chain rules for sample and expected
  relative entropy, data processing under deterministic maps, and the entropy-difference identity
  for flat target distributions.
* **Quantile ($\delta$-min) relative entropy**: `minKLDiv`, the lower $\delta$-quantile of sample
  relative entropy, with exact finite-support threshold equivalences (`lt_minKLDiv_iff`,
  `minKLDiv_le_iff`).
* **Rejection-sampling convexity**: convexity of the continuous extension of
  $x \mapsto x / (1 - (1 - x)^t)$ on $[0, 1]$ for real $t \ge 1$ (`convexOn_rejFun`), yielding
  the expected logarithmic penalty bound for $T$-trial rejection sampling over finite alphabets
  (`expected_log_inv_one_sub_pow_le`).

## Main definitions

* `CslibFrontier.Probability.Divergence.IsFlat`: uniformity on the support of a `PMF`.
* `CslibFrontier.Probability.Divergence.supportCard`: cardinality of the support of a `PMF`.
* `CslibFrontier.Probability.Divergence.sampleKLDiv`: sample relative entropy in bits (`EReal`).
* `CslibFrontier.Probability.Divergence.klDivBits`: Kullback–Leibler divergence in bits (`EReal`).
* `CslibFrontier.Probability.Divergence.condSampleKLDiv`,
  `CslibFrontier.Probability.Divergence.condKLDivBits`: conditional sample and expected relative
  entropy in bits.
* `CslibFrontier.Probability.Divergence.minKLDiv`: $\delta$-quantile of sample relative entropy.
* `CslibFrontier.Probability.Divergence.rejFun`: continuous extension of
  $x \mapsto x / (1 - (1 - x)^t)$ on $[0, 1]$.

## Main results

* `CslibFrontier.Probability.Divergence.sampleEntropy_chain_rule`,
  `CslibFrontier.Probability.Divergence.entropy_chain_rule`: chain rules for sample and Shannon
  entropy.
* `CslibFrontier.Probability.Divergence.sampleKLDiv_chain_rule`,
  `CslibFrontier.Probability.Divergence.klDivBits_chain_rule`: chain rules for sample and expected
  relative entropy.
* `CslibFrontier.Probability.Divergence.klDivBits_map_le`: data-processing inequality in bits.
* `CslibFrontier.Probability.Divergence.klDivBits_eq_entropy_sub_of_isFlat`: relative entropy from
  a flat distribution equals the difference of Shannon entropies.
* `CslibFrontier.Probability.Divergence.lt_minKLDiv_iff`,
  `CslibFrontier.Probability.Divergence.minKLDiv_le_iff`: threshold characterizations of
  `minKLDiv`.
* `CslibFrontier.Probability.Divergence.convexOn_rejFun`,
  `CslibFrontier.Probability.Divergence.expected_log_inv_one_sub_pow_le`: convexity and expected
  logarithmic penalty bound for finite-trial rejection sampling.
-/

public section

namespace CslibFrontier.Probability.Divergence

open Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

section FlatAndEntropy

variable {α β : Type*}

/-- A discrete distribution is flat if it assigns the same probability mass to every element in
its support (equivalently, it is uniform over its support). -/
@[expose] def IsFlat (p : PMF α) : Prop :=
  ∀ a ∈ p.support, ∀ b ∈ p.support, p a = p b

/-- Cardinality of the support of a distribution. -/
@[expose] noncomputable def supportCard (p : PMF α) : ℕ :=
  Nat.card p.support

/-- A flat distribution on a finite type assigns mass `1 / |Supp(p)|` to every supported element. -/
theorem IsFlat.apply_eq_inv_card [Finite α] {p : PMF α} (hp : IsFlat p)
    {a : α} (ha : a ∈ p.support) :
    (p a).toReal = (supportCard p : ℝ)⁻¹ := by
  classical
  let _ := Fintype.ofFinite α
  let S : Finset α := univ.filter fun x => x ∈ p.support
  have hScard : S.card = supportCard p := by
    rw [supportCard, Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun x => ⟨x.1, (mem_filter.mp x.2).2⟩
        invFun := fun x => ⟨x.1, mem_filter.mpr ⟨mem_univ x.1, x.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hsum : ∑ x ∈ S, (p x).toReal = 1 := by
    rw [← sum_toReal p, ← sum_filter_add_sum_filter_not univ (fun x => x ∈ p.support)]
    have hzero : ∑ x ∈ univ.filter fun x => x ∉ p.support, (p x).toReal = 0 :=
      sum_eq_zero fun x hx => by
        have hnot : x ∉ p.support := (mem_filter.mp hx).2
        simp [(PMF.apply_eq_zero_iff p x).mpr hnot]
    simp only [S, hzero, add_zero]
  have hconst : ∑ x ∈ S, (p x).toReal = (S.card : ℝ) * (p a).toReal := by
    rw [sum_congr rfl fun x hx => congrArg ENNReal.toReal (hp x (mem_filter.mp hx).2 a ha),
      sum_const, nsmul_eq_mul]
  rw [← hScard]
  exact eq_inv_of_mul_eq_one_right (hconst.symm.trans hsum)

/-- On a finite type, a flat distribution has constant sample entropy equal to
`logb 2 |Supp(p)|` on its support. -/
theorem IsFlat.surprisal_eq_logb_card [Finite α] {p : PMF α} (hp : IsFlat p)
    {a : α} (ha : a ∈ p.support) :
    surprisal p a = Real.logb 2 (supportCard p : ℝ) := by
  rw [surprisal, hp.apply_eq_inv_card ha, Real.logb_inv, neg_neg]

/-- On a finite type, the Shannon entropy of a flat distribution equals `logb 2 |Supp(p)|`. -/
theorem IsFlat.entropy_eq_logb_card [Finite α] {p : PMF α} (hp : IsFlat p) :
    entropy p = Real.logb 2 (supportCard p : ℝ) := by
  let _ := Fintype.ofFinite α
  rw [entropy_eq_sum_surprisal]
  have hterm (x : α) : (p x).toReal * surprisal p x =
      (p x).toReal * Real.logb 2 (supportCard p : ℝ) := by
    by_cases hx : x ∈ p.support
    · rw [hp.surprisal_eq_logb_card hx]
    · simp [(PMF.apply_eq_zero_iff p x).mpr hx]
  simp only [hterm, ← Finset.sum_mul, sum_toReal, one_mul]

/-- The uniform distribution on a finite nonempty type is flat. -/
theorem isFlat_uniformOfFintype [Fintype α] [Nonempty α] :
    IsFlat (PMF.uniformOfFintype α) := by
  intro a _ b _
  simp [PMF.uniformOfFintype_apply]

/-- Pushforward of a flat distribution along an injective map is flat. -/
theorem IsFlat.map_of_injective {p : PMF α} (hp : IsFlat p) {f : α → β}
    (hf : Function.Injective f) : IsFlat (p.map f) := by
  intro y₁ hy₁ y₂ hy₂
  obtain ⟨x₁, hx₁, rfl⟩ := (PMF.mem_support_map_iff f p y₁).mp hy₁
  obtain ⟨x₂, hx₂, rfl⟩ := (PMF.mem_support_map_iff f p y₂).mp hy₂
  rw [Cslib.Probability.PMF.map_apply_of_injective p hf x₁,
    Cslib.Probability.PMF.map_apply_of_injective p hf x₂]
  exact hp x₁ hx₁ x₂ hx₂

/-- For any function `f : α → β` and uniform `X` on finite nonempty `α`, the graph distribution
`(f(X), X)` is flat. -/
theorem isFlat_uniform_map_graph [Fintype α] [Nonempty α] (f : α → β) :
    IsFlat ((PMF.uniformOfFintype α).map fun x => (f x, x)) :=
  isFlat_uniformOfFintype.map_of_injective fun _ _ h => congrArg Prod.snd h

/-- Chain rule for sample entropy: on the support of a joint distribution, the joint surprisal
splits into the conditional surprisal plus the marginal surprisal. -/
theorem sampleEntropy_chain_rule (joint : PMF (α × β)) {x : α} {a : β}
    (hxa : (x, a) ∈ joint.support) :
    surprisal joint (x, a) =
      surprisal (conditionalSnd joint x) a + surprisal (joint.map Prod.fst) x := by
  have hx : x ∈ (joint.map Prod.fst).support :=
    (PMF.mem_support_map_iff Prod.fst joint x).mpr ⟨(x, a), hxa, rfl⟩
  have ha : a ∈ (conditionalSnd joint x).support :=
    (mem_support_conditionalSnd_iff joint x hx a).mpr hxa
  have hx_pos : (joint.map Prod.fst x).toReal ≠ 0 := by
    ennreal_to_real using (PMF.mem_support_iff _ _).mp hx
  have ha_pos : (conditionalSnd joint x a).toReal ≠ 0 := by
    ennreal_to_real using (PMF.mem_support_iff _ _).mp ha
  rw [surprisal, surprisal, surprisal, ← marginal_mul_conditionalSnd joint x a,
    ENNReal.toReal_mul, Real.logb_mul hx_pos ha_pos]
  ring

/-- Chain rule for Shannon entropy of a joint distribution on finite types. -/
theorem entropy_chain_rule [Finite α] [Finite β] (joint : PMF (α × β)) :
    entropy joint = conditionalEntropy joint + entropy (joint.map Prod.fst) := by
  rw [conditionalEntropy]
  ring

end FlatAndEntropy

section RelativeEntropy

variable {α β : Type*}

/-- Sample relative entropy `logb 2 (p a / q a)` in bits as an `EReal`, equal to `0` outside
`p.support` and `⊤` on `p.support \ q.support`. -/
@[expose] noncomputable def sampleKLDiv (p q : PMF α) (a : α) : EReal :=
  if p a = 0 then 0
  else if q a = 0 then ⊤
  else (Real.logb 2 ((p a).toReal / (q a).toReal) : EReal)

/-- Sample relative entropy vanishes at zero-mass outcomes of the first distribution. -/
theorem sampleKLDiv_of_apply_eq_zero {p q : PMF α} {a : α} (hp : p a = 0) :
    sampleKLDiv p q a = 0 := by
  simp [sampleKLDiv, hp]

/-- Sample relative entropy is `⊤` when `a` lies in `p.support` but not `q.support`. -/
theorem sampleKLDiv_of_mem_support_of_not_mem {p q : PMF α} {a : α}
    (hp : a ∈ p.support) (hq : a ∉ q.support) :
    sampleKLDiv p q a = ⊤ := by
  have hp0 : p a ≠ 0 := (PMF.mem_support_iff p a).mp hp
  have hq0 : q a = 0 := (PMF.apply_eq_zero_iff q a).mpr hq
  simp [sampleKLDiv, hp0, hq0]

/-- Formula for sample relative entropy on the intersection of supports. -/
theorem sampleKLDiv_of_mem_support {p q : PMF α} {a : α}
    (hp : a ∈ p.support) (hq : a ∈ q.support) :
    sampleKLDiv p q a = (Real.logb 2 ((p a).toReal / (q a).toReal) : EReal) := by
  have hp0 : p a ≠ 0 := (PMF.mem_support_iff p a).mp hp
  have hq0 : q a ≠ 0 := (PMF.mem_support_iff q a).mp hq
  simp [sampleKLDiv, hp0, hq0]

/-- Sample relative entropy of any distribution against itself vanishes identically. -/
theorem sampleKLDiv_self (p : PMF α) (a : α) : sampleKLDiv p p a = 0 := by
  by_cases ha : a ∈ p.support
  · rw [sampleKLDiv_of_mem_support ha ha, div_self]
    · simp
    · ennreal_to_real using (PMF.mem_support_iff p a).mp ha
  · exact sampleKLDiv_of_apply_eq_zero ((PMF.apply_eq_zero_iff p a).mpr ha)

/-- Sample relative entropy is never `⊥`. -/
theorem sampleKLDiv_ne_bot (p q : PMF α) (a : α) : sampleKLDiv p q a ≠ ⊥ := by
  unfold sampleKLDiv
  split_ifs <;> simp

/-- On the intersection of supports, sample relative entropy equals
`surprisal q a - surprisal p a`. -/
theorem sampleKLDiv_eq_sub_surprisal {p q : PMF α} {a : α}
    (hp : a ∈ p.support) (hq : a ∈ q.support) :
    sampleKLDiv p q a = ((surprisal q a - surprisal p a : ℝ) : EReal) := by
  rw [sampleKLDiv_of_mem_support hp hq]
  congr 1
  have hp' : (p a).toReal ≠ 0 := by ennreal_to_real using (PMF.mem_support_iff p a).mp hp
  have hq' : (q a).toReal ≠ 0 := by ennreal_to_real using (PMF.mem_support_iff q a).mp hq
  rw [surprisal, surprisal, Real.logb_div hp' hq']
  ring

/-- For every `a ∈ p.support`, the probability ratio `(q a).toReal / (p a).toReal` equals
`2 ^ (-(sampleKLDiv p q a).toReal)` (with `0` when `sampleKLDiv p q a = ⊤`). -/
theorem rpow_neg_sampleKLDiv_eq_div {p q : PMF α} {a : α} (hp : a ∈ p.support) :
    (if sampleKLDiv p q a = ⊤ then (0 : ℝ) else (2 : ℝ) ^ (-(sampleKLDiv p q a).toReal)) =
      (q a).toReal / (p a).toReal := by
  by_cases hq : a ∈ q.support
  · rw [sampleKLDiv_of_mem_support hp hq]
    have hp_pos : 0 < (p a).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff p a).mp hp) (PMF.apply_ne_top p a)
    have hq_pos : 0 < (q a).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff q a).mp hq) (PMF.apply_ne_top q a)
    simp only [EReal.coe_ne_top, ↓reduceIte, EReal.toReal_coe]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
        (div_pos hp_pos hq_pos), inv_div]
  · rw [sampleKLDiv_of_mem_support_of_not_mem hp hq]
    have hq0 : q a = 0 := (PMF.apply_eq_zero_iff q a).mpr hq
    simp [hq0]

/-- Kullback–Leibler divergence in bits as an `EReal`, defined from Mathlib's
`InformationTheory.klDiv` on the discrete measurable space scaled by `1 / Real.log 2`. -/
@[expose] noncomputable def klDivBits (p q : PMF α) : EReal :=
  let : MeasurableSpace α := ⊤
  let d := InformationTheory.klDiv p.toMeasure q.toMeasure
  if d = ⊤ then ⊤ else ((d.toReal / Real.log 2 : ℝ) : EReal)

/-- Relative entropy in bits is finite iff `p.support ⊆ q.support`. -/
theorem klDivBits_ne_top_iff [Finite α] {p q : PMF α} :
    klDivBits p q ≠ ⊤ ↔ p.support ⊆ q.support := by
  let : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  unfold klDivBits
  dsimp only
  rw [← klDiv_toMeasure_ne_top_iff (p := p) (q := q)]
  split_ifs with h <;> simp [h]

/-- Relative entropy in bits is `⊤` when `p.support` is not contained in `q.support`. -/
theorem klDivBits_eq_top_of_not_subset [Finite α] {p q : PMF α}
    (h : ¬ p.support ⊆ q.support) : klDivBits p q = ⊤ :=
  by_contra fun hne => h (klDivBits_ne_top_iff.mp hne)

/-- Relative entropy in bits is never `⊥`. -/
theorem klDivBits_ne_bot (p q : PMF α) : klDivBits p q ≠ ⊥ := by
  unfold klDivBits
  dsimp only
  split_ifs <;> simp

/-- Finite-sum formula for `klDivBits` when `p.support ⊆ q.support`. -/
theorem klDivBits_eq_sum [Fintype α] {p q : PMF α} (h : p.support ⊆ q.support) :
    klDivBits p q =
      ((∑ a, (p a).toReal * Real.logb 2 ((p a).toReal / (q a).toReal) : ℝ) : EReal) := by
  let : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  have hne : InformationTheory.klDiv p.toMeasure q.toMeasure ≠ ⊤ :=
    klDiv_toMeasure_ne_top_iff.mpr h
  unfold klDivBits
  dsimp only
  rw [ite_eq_right_iff.mpr (fun heq => absurd heq hne), toReal_klDiv_toMeasure h]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.logb, mul_div_assoc]

/-- Real-valued expectation formula for `klDivBits` when `p.support ⊆ q.support`. -/
theorem toReal_klDivBits_eq_sum [Fintype α] {p q : PMF α} (h : p.support ⊆ q.support) :
    (klDivBits p q).toReal =
      ∑ a, (p a).toReal * Real.logb 2 ((p a).toReal / (q a).toReal) := by
  rw [klDivBits_eq_sum h, EReal.toReal_coe]

/-- Gibbs' inequality: relative entropy in bits is nonnegative. -/
theorem klDivBits_nonneg (p q : PMF α) : (0 : EReal) ≤ klDivBits p q := by
  let : MeasurableSpace α := ⊤
  unfold klDivBits
  dsimp only
  split_ifs
  · exact le_top
  · exact EReal.coe_nonneg.mpr (div_nonneg ENNReal.toReal_nonneg (Real.log_nonneg one_le_two))

/-- Relative entropy of identical distributions is zero. -/
@[simp] theorem klDivBits_self [Finite α] (p : PMF α) : klDivBits p p = 0 := by
  let _ := Fintype.ofFinite α
  rw [klDivBits_eq_sum subset_rfl]
  have h0 : ∑ a, (p a).toReal * Real.logb 2 ((p a).toReal / (p a).toReal) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases hp : (p a).toReal = 0
    · simp [hp]
    · simp [div_self hp]
  rw [h0]
  rfl

/-- Data-processing inequality: applying any deterministic map cannot increase relative entropy in
bits. -/
theorem klDivBits_map_le [Countable α] (p q : PMF α) (f : α → β) :
    klDivBits (p.map f) (q.map f) ≤ klDivBits p q := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  have hle := klDiv_toMeasure_map_le p q f
  unfold klDivBits
  dsimp only
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (top_le_iff.mp (h1 ▸ hle)) h2
  · exact le_top
  · exact EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right
      (ENNReal.toReal_mono h2 hle) (Real.log_nonneg one_le_two))

/-- Injective re-encoding preserves relative entropy in bits. -/
theorem klDivBits_map_of_injective [Countable α] [Countable β] (p q : PMF α) {f : α → β}
    (hf : Function.Injective f) :
    klDivBits (p.map f) (q.map f) = klDivBits p q := by
  let : Nonempty α := ⟨p.support_nonempty.choose⟩
  refine le_antisymm (klDivBits_map_le p q f) ?_
  have hle := klDivBits_map_le (p.map f) (q.map f) (Function.invFun f)
  simpa only [PMF.map_comp, Function.invFun_comp hf, PMF.map_id] using hle

/-- Conditional sample relative entropy in bits, where the conditioning variable is the first
component of the joint distribution on `α × β`. -/
@[expose] noncomputable def condSampleKLDiv (P Q : PMF (α × β)) (x : α) (a : β) : EReal :=
  if P (x, a) = 0 then 0
  else if Q (x, a) = 0 then ⊤
  else sampleKLDiv (conditionalSnd P x) (conditionalSnd Q x) a

/-- Conditional sample relative entropy is never `⊥`. -/
theorem condSampleKLDiv_ne_bot (P Q : PMF (α × β)) (x : α) (a : β) :
    condSampleKLDiv P Q x a ≠ ⊥ := by
  unfold condSampleKLDiv
  split_ifs
  · simp
  · simp
  · exact sampleKLDiv_ne_bot _ _ _

/-- Chain rule for sample relative entropy on the support of a joint distribution. -/
theorem sampleKLDiv_chain_rule (P Q : PMF (α × β)) {x : α} {a : β}
    (hxa : (x, a) ∈ P.support) :
    sampleKLDiv P Q (x, a) =
      condSampleKLDiv P Q x a + sampleKLDiv (P.map Prod.fst) (Q.map Prod.fst) x := by
  have hP0 : P (x, a) ≠ 0 := (PMF.mem_support_iff P (x, a)).mp hxa
  have hxP : x ∈ (P.map Prod.fst).support :=
    (PMF.mem_support_map_iff Prod.fst P x).mpr ⟨(x, a), hxa, rfl⟩
  by_cases hQ : (x, a) ∈ Q.support
  · have hQ0 : Q (x, a) ≠ 0 := (PMF.mem_support_iff Q (x, a)).mp hQ
    have hxQ : x ∈ (Q.map Prod.fst).support :=
      (PMF.mem_support_map_iff Prod.fst Q x).mpr ⟨(x, a), hQ, rfl⟩
    have haP : a ∈ (conditionalSnd P x).support :=
      (mem_support_conditionalSnd_iff P x hxP a).mpr hxa
    have haQ : a ∈ (conditionalSnd Q x).support :=
      (mem_support_conditionalSnd_iff Q x hxQ a).mpr hQ
    rw [sampleKLDiv_of_mem_support hxa hQ, condSampleKLDiv]
    simp only [hP0, hQ0, ↓reduceIte]
    rw [sampleKLDiv_of_mem_support haP haQ, sampleKLDiv_of_mem_support hxP hxQ, ← EReal.coe_add]
    congr 1
    have hcP : (conditionalSnd P x a).toReal ≠ 0 := by
      ennreal_to_real using (PMF.mem_support_iff _ _).mp haP
    have hcQ : (conditionalSnd Q x a).toReal ≠ 0 := by
      ennreal_to_real using (PMF.mem_support_iff _ _).mp haQ
    have hmP : ((P.map Prod.fst) x).toReal ≠ 0 := by
      ennreal_to_real using (PMF.mem_support_iff _ _).mp hxP
    have hmQ : ((Q.map Prod.fst) x).toReal ≠ 0 := by
      ennreal_to_real using (PMF.mem_support_iff _ _).mp hxQ
    rw [← marginal_mul_conditionalSnd P x a, ← marginal_mul_conditionalSnd Q x a,
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      show (((P.map Prod.fst) x).toReal * (conditionalSnd P x a).toReal) /
          (((Q.map Prod.fst) x).toReal * (conditionalSnd Q x a).toReal) =
        ((conditionalSnd P x a).toReal / (conditionalSnd Q x a).toReal) *
          (((P.map Prod.fst) x).toReal / ((Q.map Prod.fst) x).toReal) by ring,
      Real.logb_mul (div_ne_zero hcP hcQ) (div_ne_zero hmP hmQ)]
  · have hQ0 : Q (x, a) = 0 := (PMF.apply_eq_zero_iff Q (x, a)).mpr hQ
    rw [sampleKLDiv_of_mem_support_of_not_mem hxa hQ, condSampleKLDiv]
    simp only [hP0, hQ0, ↓reduceIte]
    rw [EReal.top_add_of_ne_bot (sampleKLDiv_ne_bot _ _ _)]

/-- Conditional relative entropy in bits for joint distributions on `α × β`. -/
@[expose] noncomputable def condKLDivBits [Finite α] (P Q : PMF (α × β)) : EReal := by
  classical
  let _ := Fintype.ofFinite α
  exact if P.support ⊆ Q.support then
    ((∑ x, ((P.map Prod.fst) x).toReal *
      (klDivBits (conditionalSnd P x) (conditionalSnd Q x)).toReal : ℝ) : EReal)
  else ⊤

/-- Conditional relative entropy equals the marginal expectation of conditional KL divergences
when `P.support ⊆ Q.support`. -/
theorem condKLDivBits_eq_sum [Fintype α] {P Q : PMF (α × β)}
    (h : P.support ⊆ Q.support) :
    condKLDivBits P Q =
      ((∑ x, ((P.map Prod.fst) x).toReal *
        (klDivBits (conditionalSnd P x) (conditionalSnd Q x)).toReal : ℝ) : EReal) := by
  classical
  unfold condKLDivBits
  simp only [h, ↓reduceIte]
  rw [Subsingleton.elim (Fintype.ofFinite α) ‹Fintype α›]

/-- Conditional relative entropy equals the joint expectation of `condSampleKLDiv` when
`P.support ⊆ Q.support`. -/
theorem condKLDivBits_eq_sum_sample [Fintype α] [Fintype β] {P Q : PMF (α × β)}
    (h : P.support ⊆ Q.support) :
    condKLDivBits P Q =
      ((∑ p : α × β, (P p).toReal * (condSampleKLDiv P Q p.1 p.2).toReal : ℝ) : EReal) := by
  rw [condKLDivBits_eq_sum h, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ (P.map Prod.fst).support
  · have hxQ : x ∈ (Q.map Prod.fst).support := by
      obtain ⟨⟨x', a⟩, hxa, rfl⟩ := (PMF.mem_support_map_iff Prod.fst P x).mp hx
      exact (PMF.mem_support_map_iff Prod.fst Q x').mpr ⟨(x', a), h hxa, rfl⟩
    have hsub : (conditionalSnd P x).support ⊆ (conditionalSnd Q x).support := fun a ha =>
      (mem_support_conditionalSnd_iff Q x hxQ a).mpr
        (h ((mem_support_conditionalSnd_iff P x hx a).mp ha))
    rw [toReal_klDivBits_eq_sum hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_assoc, ← ENNReal.toReal_mul, marginal_mul_conditionalSnd]
    by_cases hPa : P (x, a) = 0
    · simp [hPa]
    · have hxa : (x, a) ∈ P.support := (PMF.mem_support_iff P (x, a)).mpr hPa
      have hQa : Q (x, a) ≠ 0 := (PMF.mem_support_iff Q (x, a)).mp (h hxa)
      have haP : a ∈ (conditionalSnd P x).support :=
        (mem_support_conditionalSnd_iff P x hx a).mpr hxa
      have haQ : a ∈ (conditionalSnd Q x).support :=
        (mem_support_conditionalSnd_iff Q x hxQ a).mpr (h hxa)
      rw [condSampleKLDiv]
      simp only [hPa, hQa, ↓reduceIte]
      rw [sampleKLDiv_of_mem_support haP haQ, EReal.toReal_coe]
  · have hx0 : (P.map Prod.fst) x = 0 := (PMF.apply_eq_zero_iff _ x).mpr hx
    simp only [hx0, ENNReal.toReal_zero, zero_mul]
    symm
    refine Finset.sum_eq_zero fun a _ => ?_
    have hPa : P (x, a) = 0 :=
      le_antisymm (hx0 ▸ apply_le_map_fst P x a) bot_le
    simp [hPa]

/-- Chain rule for relative entropy in bits on finite product types. -/
theorem klDivBits_chain_rule [Finite α] [Finite β] (P Q : PMF (α × β)) :
    klDivBits P Q = condKLDivBits P Q + klDivBits (P.map Prod.fst) (Q.map Prod.fst) := by
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  by_cases h : P.support ⊆ Q.support
  · have hfst : (P.map Prod.fst).support ⊆ (Q.map Prod.fst).support := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff Prod.fst P x).mp hx
      exact (PMF.mem_support_map_iff Prod.fst Q p.1).mpr ⟨p, h hp, rfl⟩
    rw [klDivBits_eq_sum h, condKLDivBits_eq_sum_sample h, klDivBits_eq_sum hfst, ← EReal.coe_add]
    congr 1
    rw [sum_map_mul P Prod.fst (fun x =>
      Real.logb 2 (((P.map Prod.fst) x).toReal / ((Q.map Prod.fst) x).toReal)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p ∈ P.support
    · have hq : p ∈ Q.support := h hp
      have hxP : p.1 ∈ (P.map Prod.fst).support :=
        (PMF.mem_support_map_iff Prod.fst P p.1).mpr ⟨p, hp, rfl⟩
      have hxQ : p.1 ∈ (Q.map Prod.fst).support := hfst hxP
      have hchain := sampleKLDiv_chain_rule P Q hp
      have hP0 : P p ≠ 0 := (PMF.mem_support_iff P p).mp hp
      have hQ0 : Q p ≠ 0 := (PMF.mem_support_iff Q p).mp hq
      have haP : p.2 ∈ (conditionalSnd P p.1).support :=
        (mem_support_conditionalSnd_iff P p.1 hxP p.2).mpr hp
      have haQ : p.2 ∈ (conditionalSnd Q p.1).support :=
        (mem_support_conditionalSnd_iff Q p.1 hxQ p.2).mpr hq
      rw [sampleKLDiv_of_mem_support hp hq, sampleKLDiv_of_mem_support hxP hxQ,
        condSampleKLDiv] at hchain
      simp only [hP0, hQ0, ↓reduceIte] at hchain
      rw [sampleKLDiv_of_mem_support haP haQ, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hchain
      rw [condSampleKLDiv]
      simp only [hP0, hQ0, ↓reduceIte]
      rw [sampleKLDiv_of_mem_support haP haQ, EReal.toReal_coe, ← mul_add, hchain]
    · simp [(PMF.apply_eq_zero_iff P p).mpr hp]
  · rw [klDivBits_eq_top_of_not_subset h]
    unfold condKLDivBits
    simp only [h, ↓reduceIte]
    rw [EReal.top_add_of_ne_bot (klDivBits_ne_bot _ _)]

/-- When `q` is flat and `p.support ⊆ q.support`, `klDivBits p q = H(q) - H(p)`. -/
theorem klDivBits_eq_entropy_sub_of_isFlat [Finite α] {p q : PMF α}
    (hq : IsFlat q) (hsub : p.support ⊆ q.support) :
    klDivBits p q = ((entropy q - entropy p : ℝ) : EReal) := by
  let _ := Fintype.ofFinite α
  rw [klDivBits_eq_sum hsub, hq.entropy_eq_logb_card, entropy_eq_sum_surprisal]
  congr 1
  have h1 : Real.logb 2 (supportCard q : ℝ) =
      ∑ a, (p a).toReal * Real.logb 2 (supportCard q : ℝ) := by
    rw [← Finset.sum_mul, sum_toReal, one_mul]
  rw [h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ p.support
  · have haq : a ∈ q.support := hsub ha
    rw [← mul_sub, ← hq.surprisal_eq_logb_card haq]
    have hkl := sampleKLDiv_eq_sub_surprisal ha haq
    rw [sampleKLDiv_of_mem_support ha haq, EReal.coe_eq_coe_iff] at hkl
    rw [hkl]
  · simp [(PMF.apply_eq_zero_iff p a).mpr ha]

end RelativeEntropy

section MinKLDiv

variable {α : Type*}

/-- Lower `δ`-quantile of sample relative entropy, valued in `EReal` (`⊥` when `δ = 0`, `⊤` when
`δ > Pr_{x ← p}[x ∈ q.support]`). -/
@[expose] noncomputable def minKLDiv (δ : ℝ) (p q : PMF α) : EReal :=
  sInf ((fun Δ : ℝ => (Δ : EReal)) '' { Δ : ℝ |
    δ ≤ (p.toOuterMeasure { x | sampleKLDiv p q x ≤ (Δ : EReal) }).toReal })

/-- Threshold characterization of `minKLDiv` on finite types: `Δ < minKLDiv δ p q` iff the
probability under `p` that `sampleKLDiv p q x ≤ Δ` is strictly less than `δ`. -/
theorem lt_minKLDiv_iff [Finite α] (δ : ℝ) (p q : PMF α) (Δ : ℝ) :
    ((Δ : EReal) < minKLDiv δ p q) ↔
      (p.toOuterMeasure { x | sampleKLDiv p q x ≤ (Δ : EReal) }).toReal < δ := by
  classical
  let _ := Fintype.ofFinite α
  set F : ℝ → ℝ := fun t => (p.toOuterMeasure { x | sampleKLDiv p q x ≤ (t : EReal) }).toReal
  set S : Set ℝ := { t : ℝ | δ ≤ F t }
  change ((Δ : EReal) < sInf ((fun t : ℝ => (t : EReal)) '' S)) ↔ F Δ < δ
  have hF_le_of_sub : ∀ {t : ℝ},
      ({ x | sampleKLDiv p q x ≤ (t : EReal) } ∩ p.support ⊆
        { x | sampleKLDiv p q x ≤ (Δ : EReal) }) → F t ≤ F Δ := by
    intro t hsub
    refine ENNReal.toReal_mono (toOuterMeasure_ne_top p _) ?_
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun x => ?_
    by_cases hxp : x ∈ p.support
    · by_cases hx1 : sampleKLDiv p q x ≤ (t : EReal)
      · have hx2 : sampleKLDiv p q x ≤ (Δ : EReal) := hsub ⟨hx1, hxp⟩
        simp [hx1, hx2]
      · simp [Set.indicator_apply, hx1]
    · have hp0 : p x = 0 := (PMF.apply_eq_zero_iff p x).mpr hxp
      simp [Set.indicator_apply, hp0]
  constructor
  · intro hlt
    by_contra hle
    push Not at hle
    have hmem : (Δ : EReal) ∈ (fun t : ℝ => (t : EReal)) '' S := ⟨Δ, hle, rfl⟩
    exact (sInf_le hmem).not_gt hlt
  · intro hlt
    by_cases hEmpty : S = ∅
    · simp [hEmpty]
    · let T : Finset α := univ.filter fun x =>
        x ∈ p.support ∧ x ∈ q.support ∧ (Δ : EReal) < sampleKLDiv p q x
      have hT_nonempty : T.Nonempty := by
        obtain ⟨t, ht⟩ := Set.nonempty_iff_ne_empty.mpr hEmpty
        by_contra hTe
        rw [Finset.not_nonempty_iff_eq_empty] at hTe
        have hFt_le : F t ≤ F Δ := hF_le_of_sub fun x ⟨hxt, hxp⟩ => by
          by_cases hxq : x ∈ q.support
          · by_contra hle
            have hgt : (Δ : EReal) < sampleKLDiv p q x := not_le.mp hle
            have hxT : x ∈ T := mem_filter.mpr ⟨mem_univ x, hxp, hxq, hgt⟩
            rw [hTe] at hxT
            exact notMem_empty x hxT
          · have htop : sampleKLDiv p q x = ⊤ := sampleKLDiv_of_mem_support_of_not_mem hxp hxq
            have hxt' : sampleKLDiv p q x ≤ (t : EReal) := hxt
            rw [htop] at hxt'
            exact absurd (top_le_iff.mp hxt') (EReal.coe_ne_top t)
        have ht' : δ ≤ F t := ht
        linarith
      let vals : Finset ℝ := T.image fun x => (sampleKLDiv p q x).toReal
      have hvals_ne : vals.Nonempty := hT_nonempty.image _
      set m : ℝ := vals.min' hvals_ne
      have hΔ_lt_m : Δ < m := by
        have hm_mem : m ∈ vals := Finset.min'_mem vals hvals_ne
        obtain ⟨x, hxT, hxm⟩ := Finset.mem_image.mp hm_mem
        obtain ⟨_, hxp, hxq, hgt⟩ := mem_filter.mp hxT
        rw [sampleKLDiv_of_mem_support hxp hxq, EReal.coe_lt_coe_iff] at hgt
        rw [sampleKLDiv_of_mem_support hxp hxq, EReal.toReal_coe] at hxm
        linarith
      have hm_lb : (m : EReal) ≤ sInf ((fun t : ℝ => (t : EReal)) '' S) := by
        refine le_sInf ?_
        rintro _ ⟨t, ht, rfl⟩
        rw [EReal.coe_le_coe_iff]
        by_contra htm
        push Not at htm
        have hFt_le : F t ≤ F Δ := hF_le_of_sub fun x ⟨hxt, hxp⟩ => by
          by_cases hxq : x ∈ q.support
          · by_contra hle
            have hgt : (Δ : EReal) < sampleKLDiv p q x := not_le.mp hle
            have hxT : x ∈ T := mem_filter.mpr ⟨mem_univ x, hxp, hxq, hgt⟩
            have hle_m : m ≤ (sampleKLDiv p q x).toReal :=
              Finset.min'_le vals _ (Finset.mem_image_of_mem _ hxT)
            have hxt' : sampleKLDiv p q x ≤ (t : EReal) := hxt
            rw [sampleKLDiv_of_mem_support hxp hxq, EReal.coe_le_coe_iff] at hxt'
            rw [sampleKLDiv_of_mem_support hxp hxq, EReal.toReal_coe] at hle_m
            linarith
          · have htop : sampleKLDiv p q x = ⊤ := sampleKLDiv_of_mem_support_of_not_mem hxp hxq
            have hxt' : sampleKLDiv p q x ≤ (t : EReal) := hxt
            rw [htop] at hxt'
            exact absurd (top_le_iff.mp hxt') (EReal.coe_ne_top t)
        have ht' : δ ≤ F t := ht
        linarith
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hΔ_lt_m) hm_lb

/-- Complementary threshold characterization of `minKLDiv` on finite types. -/
theorem minKLDiv_le_iff [Finite α] (δ : ℝ) (p q : PMF α) (Δ : ℝ) :
    (minKLDiv δ p q ≤ (Δ : EReal)) ↔
      δ ≤ (p.toOuterMeasure { x | sampleKLDiv p q x ≤ (Δ : EReal) }).toReal := by
  rw [← not_lt, lt_minKLDiv_iff, not_lt]

/-- At `δ = 0`, `minKLDiv 0 p q = ⊥`. -/
theorem minKLDiv_zero (p q : PMF α) : minKLDiv 0 p q = ⊥ := by
  have hmem : ∀ Δ : ℝ, (Δ : EReal) ∈ (fun t : ℝ => (t : EReal)) '' { t : ℝ |
      (0 : ℝ) ≤ (p.toOuterMeasure { x | sampleKLDiv p q x ≤ (t : EReal) }).toReal } :=
    fun Δ => ⟨Δ, ENNReal.toReal_nonneg, rfl⟩
  by_contra hne
  have hlt : (⊥ : EReal) < minKLDiv 0 p q := bot_lt_iff_ne_bot.mpr hne
  obtain ⟨r, _, hr2⟩ := EReal.exists_between_coe_real hlt
  exact (sInf_le (hmem (r - 1))).not_gt
    (lt_trans (EReal.coe_lt_coe_iff.mpr (by linarith)) hr2)

end MinKLDiv

section RejectionConvexity

/-- Continuous extension of `x ↦ x / (1 - (1 - x) ^ t)` on `[0, 1]` with value `1 / t` at `0`. -/
@[expose] noncomputable def rejFun (t x : ℝ) : ℝ :=
  if x = 0 then 1 / t else x / (1 - (1 - x) ^ t)

/-- Auxiliary function `(1 - x) / (1 - x ^ t)` on `[0, 1)` extended by `1 / t` at `1`. -/
private noncomputable def rejFunFlip (t x : ℝ) : ℝ :=
  if x = 1 then 1 / t else (1 - x) / (1 - x ^ t)

private theorem rejFunFlip_one_sub (t x : ℝ) : rejFunFlip t (1 - x) = rejFun t x := by
  unfold rejFunFlip rejFun
  have h : (1 - x = 1) ↔ (x = 0) := by constructor <;> intro h <;> linarith
  simp only [h, sub_sub_cancel]

private theorem hasDerivAt_rejFunFlip {t x : ℝ} (ht : 1 ≤ t) (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (rejFunFlip t)
      ((-1 + t * x ^ (t - 1) - (t - 1) * x ^ t) / (1 - x ^ t) ^ 2) x := by
  have hpow_lt : x ^ t < 1 := Real.rpow_lt_one hx0.le hx1 (by linarith)
  have hdenom : 1 - x ^ t ≠ 0 := by linarith
  have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) x := (hasDerivAt_id x).const_sub (1 : ℝ)
  have h2 : HasDerivAt (fun u : ℝ => 1 - u ^ t) (-(t * x ^ (t - 1))) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).const_sub (1 : ℝ)
  have hdiv := h1.div h2 hdenom
  have hlocal : rejFunFlip t =ᶠ[nhds x] fun u => (1 - u) / (1 - u ^ t) := by
    filter_upwards [eventually_lt_nhds hx1] with u hu
    simp [rejFunFlip, hu.ne]
  refine (hdiv.congr_of_eventuallyEq hlocal).congr_deriv ?_
  have hxt : x ^ (t - 1) * x = x ^ t := by
    rw [← Real.rpow_add_one hx0.ne', sub_add_cancel]
  field_simp [hdenom]
  rw [← hxt]
  ring

private theorem hasDerivAt_rejFunFlip_deriv {t x : ℝ} (ht : 1 ≤ t) (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun u => (-1 + t * u ^ (t - 1) - (t - 1) * u ^ t) / (1 - u ^ t) ^ 2)
      (x ^ (t - 2) * t * (t * (1 - x) * (x ^ t + 1) - (1 + x) * (1 - x ^ t)) /
        (1 - x ^ t) ^ 3) x := by
  have hpow_lt : x ^ t < 1 := Real.rpow_lt_one hx0.le hx1 (by linarith)
  have hdenom : 1 - x ^ t ≠ 0 := by linarith
  have hnum : HasDerivAt (fun u : ℝ => -1 + t * u ^ (t - 1) - (t - 1) * u ^ t)
      (t * ((t - 1) * x ^ (t - 2)) - (t - 1) * (t * x ^ (t - 1))) x := by
    have hsub : t - 1 - 1 = t - 2 := by ring
    have ha : HasDerivAt (fun u : ℝ => t * u ^ (t - 1)) (t * ((t - 1) * x ^ (t - 2))) x := by
      simpa [hsub] using (Real.hasDerivAt_rpow_const (p := t - 1) (Or.inl hx0.ne')).const_mul t
    have hb : HasDerivAt (fun u : ℝ => (t - 1) * u ^ t) ((t - 1) * (t * x ^ (t - 1))) x :=
      (Real.hasDerivAt_rpow_const (p := t) (Or.inl hx0.ne')).const_mul (t - 1)
    exact (ha.const_add (-1 : ℝ)).fun_sub hb
  have hden : HasDerivAt (fun u : ℝ => (1 - u ^ t) ^ 2)
      (2 * (1 - x ^ t) * (-(t * x ^ (t - 1)))) x := by
    have hbase : HasDerivAt (fun u : ℝ => 1 - u ^ t) (-(t * x ^ (t - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).const_sub (1 : ℝ)
    simpa [pow_one] using hbase.fun_pow 2
  have hdiv := hnum.div hden (pow_ne_zero 2 hdenom)
  refine hdiv.congr_deriv ?_
  have hxm1 : x ^ (t - 1) = x ^ (t - 2) * x := by
    rw [← Real.rpow_add_one hx0.ne', show t - 2 + 1 = t - 1 by ring]
  have hxt : x ^ t = x ^ (t - 2) * x ^ 2 := by
    rw [show x ^ (2 : ℕ) = x ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hx0,
      show t - 2 + 2 = t by ring]
  field_simp [hdenom]
  rw [hxm1, hxt]
  ring

private theorem aux_g_nonneg {t x : ℝ} (ht : 1 ≤ t) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ t * (1 - x) * (x ^ t + 1) - (1 + x) * (1 - x ^ t) := by
  let g : ℝ → ℝ := fun u => t * (1 - u) * (u ^ t + 1) - (1 + u) * (1 - u ^ t)
  let g' : ℝ → ℝ := fun u => (t + 1) * (-1 + t * u ^ (t - 1) - (t - 1) * u ^ t)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    have hpow : ContinuousOn (fun u : ℝ => u ^ t) (Set.Icc 0 1) :=
      fun u _ =>
        (Real.continuousAt_rpow_const u t (Or.inr (by linarith : 0 ≤ t))).continuousWithinAt
    exact (((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).mul
      (hpow.add continuousOn_const)).sub
      ((continuousOn_const.add continuousOn_id).mul (continuousOn_const.sub hpow)))
  have hg'_cont : ContinuousOn g' (Set.Ioc 0 1) := by
    have hp1 : ContinuousOn (fun u : ℝ => u ^ (t - 1)) (Set.Ioc 0 1) :=
      fun u hu => (Real.continuousAt_rpow_const u (t - 1) (Or.inl hu.1.ne')).continuousWithinAt
    have hp2 : ContinuousOn (fun u : ℝ => u ^ t) (Set.Ioc 0 1) :=
      fun u hu => (Real.continuousAt_rpow_const u t (Or.inl hu.1.ne')).continuousWithinAt
    exact continuousOn_const.mul
      ((continuousOn_const.add (continuousOn_const.mul hp1)).sub (continuousOn_const.mul hp2))
  have hg_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' u) u := by
    intro u hu
    have hpow : HasDerivAt (fun v : ℝ => v ^ t) (t * u ^ (t - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu.1.ne')
    have hA : HasDerivAt (fun v : ℝ => t * (1 - v) * (v ^ t + 1))
        ((t * (-1)) * (u ^ t + 1) + t * (1 - u) * (t * u ^ (t - 1))) u := by
      have h1 : HasDerivAt (fun v : ℝ => t * (1 - v)) (t * (-1)) u :=
        ((hasDerivAt_id u).const_sub (1 : ℝ)).const_mul t
      exact h1.fun_mul (hpow.add_const 1)
    have hB : HasDerivAt (fun v : ℝ => (1 + v) * (1 - v ^ t))
        (1 * (1 - u ^ t) + (1 + u) * (-(t * u ^ (t - 1)))) u := by
      have h1 : HasDerivAt (fun v : ℝ => 1 + v) 1 u := (hasDerivAt_id u).const_add (1 : ℝ)
      have h2 : HasDerivAt (fun v : ℝ => 1 - v ^ t) (-(t * u ^ (t - 1))) u := hpow.const_sub (1 : ℝ)
      exact h1.fun_mul h2
    refine (hA.fun_sub hB).congr_deriv ?_
    have hxt : u ^ (t - 1) * u = u ^ t := by
      rw [← Real.rpow_add_one hu.1.ne', sub_add_cancel]
    dsimp only [g']
    rw [← hxt]
    ring
  have hg'_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g' (t * (t ^ 2 - 1) * (1 - u) * u ^ (t - 2)) u := by
    intro u hu
    have hsub : t - 1 - 1 = t - 2 := by ring
    have ha : HasDerivAt (fun v : ℝ => t * v ^ (t - 1)) (t * ((t - 1) * u ^ (t - 2))) u := by
      simpa [hsub] using (Real.hasDerivAt_rpow_const (p := t - 1) (Or.inl hu.1.ne')).const_mul t
    have hb : HasDerivAt (fun v : ℝ => (t - 1) * v ^ t) ((t - 1) * (t * u ^ (t - 1))) u :=
      (Real.hasDerivAt_rpow_const (p := t) (Or.inl hu.1.ne')).const_mul (t - 1)
    have h := ((ha.const_add (-1 : ℝ)).fun_sub hb).const_mul (t + 1)
    refine h.congr_deriv ?_
    have hxm1 : u ^ (t - 1) = u ^ (t - 2) * u := by
      rw [← Real.rpow_add_one hu.1.ne', show t - 2 + 1 = t - 1 by ring]
    rw [hxm1]
    ring
  have hg'_mono : MonotoneOn g' (Set.Ioc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 1) hg'_cont
      (fun u hu => by
        rw [interior_Ioc] at hu
        exact (hg'_deriv u hu).hasDerivWithinAt) ?_
    intro u hu
    rw [interior_Ioc] at hu
    have h1 : 0 ≤ t ^ 2 - 1 := by nlinarith
    have h2 : 0 ≤ 1 - u := by linarith [hu.2]
    have h3 : 0 ≤ u ^ (t - 2) := Real.rpow_nonneg hu.1.le _
    positivity
  have hg'_nonpos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, g' u ≤ 0 := by
    intro u hu
    have hle := hg'_mono (Set.mem_Ioc.mpr ⟨hu.1, hu.2.le⟩)
      (Set.mem_Ioc.mpr ⟨zero_lt_one, le_rfl⟩) hu.2.le
    have hg'1 : g' 1 = 0 := by
      dsimp only [g']
      rw [Real.one_rpow, Real.one_rpow]
      ring
    linarith
  have hg_anti : AntitoneOn g (Set.Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hg_cont
      (fun u hu => by
        rw [interior_Icc] at hu
        exact (hg_deriv u hu).hasDerivWithinAt) ?_
    intro u hu
    rw [interior_Icc] at hu
    exact hg'_nonpos u hu
  have hg1 : g 1 = 0 := by simp [g]
  have hge := hg_anti (Set.mem_Icc.mpr ⟨hx0, hx1⟩) (Set.mem_Icc.mpr ⟨zero_le_one, le_rfl⟩) hx1
  linarith

private theorem continuousOn_rejFunFlip {t : ℝ} (ht : 1 ≤ t) :
    ContinuousOn (rejFunFlip t) (Set.Icc 0 1) := by
  intro x hx
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · rw [ContinuousWithinAt, rejFunFlip]
    simp only [↓reduceIte]
    have hderiv : HasDerivAt (fun u : ℝ => u ^ t) t 1 := by
      simpa using Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := t) (Or.inl one_ne_zero)
    rw [hasDerivAt_iff_tendsto_slope_zero] at hderiv
    have hslope : Filter.Tendsto (fun u : ℝ => (1 - u ^ t) / (1 - u)) (nhdsWithin 1 (Set.Iio 1))
        (nhds t) := by
      have hsub : Filter.Tendsto (fun u : ℝ => u - 1) (nhdsWithin 1 (Set.Iio 1))
          (nhdsWithin 0 {0}ᶜ) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨((continuous_id.sub continuous_const).tendsto' 1 0 (sub_self 1)).mono_left
          nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with u (hu : u < 1)
        exact sub_ne_zero.mpr hu.ne
      have hcomp := hderiv.comp hsub
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u (hu : u < 1)
      have hne : 1 - u ≠ 0 := sub_ne_zero.mpr hu.ne'
      simp only [Function.comp_apply, smul_eq_mul, add_sub_cancel, Real.one_rpow]
      field_simp [hne, sub_ne_zero.mpr hu.ne]
      ring
    have hinv : Filter.Tendsto (fun u : ℝ => (1 - u) / (1 - u ^ t)) (nhdsWithin 1 (Set.Iio 1))
        (nhds (1 / t)) := by
      have h : Filter.Tendsto (fun u : ℝ => ((1 - u ^ t) / (1 - u))⁻¹)
          (nhdsWithin 1 (Set.Iio 1)) (nhds (1 / t)) := by
        rw [one_div]
        exact hslope.inv₀ (by linarith : t ≠ 0)
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u _
      simp only [inv_div]
    rw [Metric.tendsto_nhdsWithin_nhds] at hinv ⊢
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := hinv ε hε
    refine ⟨δ, hδ, fun u hu hdist => ?_⟩
    rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · simp [rejFunFlip, hε]
    · simpa [rejFunFlip, hu1.ne] using hball hu1 hdist
  · have hpow_lt : x ^ t < 1 := Real.rpow_lt_one hx.1 hx1 (by linarith)
    have hdenom : 1 - x ^ t ≠ 0 := by linarith
    have hpow_cont : ContinuousWithinAt (fun u : ℝ => u ^ t) (Set.Icc 0 1) x :=
      (Real.continuousAt_rpow_const x t (Or.inr (by linarith : 0 ≤ t))).continuousWithinAt
    have hquot : ContinuousWithinAt (fun u : ℝ => (1 - u) / (1 - u ^ t)) (Set.Icc 0 1) x :=
      (continuousWithinAt_const.sub continuousWithinAt_id).div
        (continuousWithinAt_const.sub hpow_cont) hdenom
    refine hquot.congr_of_eventuallyEq ?_ (by simp [rejFunFlip, hx1.ne])
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hx1)] with u hu
    simp [rejFunFlip, hu.ne]

/-- For every real `t ≥ 1`, the continuous extension of `x ↦ x / (1 - (1 - x) ^ t)` is convex on
`[0, 1]`. -/
theorem convexOn_rejFun {t : ℝ} (ht : 1 ≤ t) :
    ConvexOn ℝ (Set.Icc 0 1) (rejFun t) := by
  have hflip : ConvexOn ℝ (Set.Icc 0 1) (rejFunFlip t) := by
    refine convexOn_of_deriv2_nonneg (convex_Icc 0 1) (continuousOn_rejFunFlip ht) ?_ ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_rejFunFlip ht hx.1 hx.2).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hlocal : deriv (rejFunFlip t) =ᶠ[nhds x]
          fun u => (-1 + t * u ^ (t - 1) - (t - 1) * u ^ t) / (1 - u ^ t) ^ 2 := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
        exact (hasDerivAt_rejFunFlip ht hu.1 hu.2).deriv
      exact ((hasDerivAt_rejFunFlip_deriv ht hx.1 hx.2).congr_of_eventuallyEq
        hlocal).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hlocal : deriv (rejFunFlip t) =ᶠ[nhds x]
          fun u => (-1 + t * u ^ (t - 1) - (t - 1) * u ^ t) / (1 - u ^ t) ^ 2 := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
        exact (hasDerivAt_rejFunFlip ht hu.1 hu.2).deriv
      have hderiv2 := ((hasDerivAt_rejFunFlip_deriv ht hx.1 hx.2).congr_of_eventuallyEq
        hlocal).deriv
      change 0 ≤ deriv (deriv (rejFunFlip t)) x
      rw [hderiv2]
      have hpow_lt : x ^ t < 1 := Real.rpow_lt_one hx.1.le hx.2 (by linarith)
      have h1 : 0 ≤ x ^ (t - 2) := Real.rpow_nonneg hx.1.le _
      have h2 : 0 ≤ t * (1 - x) * (x ^ t + 1) - (1 + x) * (1 - x ^ t) :=
        aux_g_nonneg ht hx.1.le hx.2.le
      have h3 : 0 ≤ (1 - x ^ t) ^ 3 := pow_nonneg (by linarith) 3
      exact div_nonneg (mul_nonneg (mul_nonneg h1 (by linarith)) h2) h3
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  rw [← rejFunFlip_one_sub, ← rejFunFlip_one_sub, ← rejFunFlip_one_sub]
  have h1 : 1 - (a • x + b • y) = a • (1 - x) + b • (1 - y) := by
    simp only [smul_eq_mul]; nlinarith
  rw [h1]
  exact hflip.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩
    ⟨by linarith [hy.2], by linarith [hy.1]⟩ ha hb hab

/-- Pointwise affine upper bound on `rejFun t x` over `[0, 1]` from convexity. -/
theorem rejFun_le_affine {t x : ℝ} (ht : 1 ≤ t) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    rejFun t x ≤ 1 / t + (1 - 1 / t) * x := by
  have hconv := (convexOn_rejFun ht).2 (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) (sub_nonneg.mpr hx1) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hconv
  have h0 : rejFun t 0 = 1 / t := by simp [rejFun]
  have h1 : rejFun t 1 = 1 := by
    simp [rejFun, Real.zero_rpow (by linarith : t ≠ 0)]
  rw [h0, h1] at hconv
  linarith

/-- Expected logarithmic penalty bound for `T`-trial rejection sampling over a finite nonempty
alphabet `β`: `∑ y, p(y) * logb 2 (1 / (1 - (1 - p(y)) ^ T)) ≤ logb 2 (1 + (|β| - 1) / T)`. -/
theorem expected_log_inv_one_sub_pow_le {β : Type*} [Fintype β]
    (p : PMF β) {T : ℕ} (hT : 1 ≤ T) :
    (∑ y : β, (p y).toReal * Real.logb 2 (1 / (1 - (1 - (p y).toReal) ^ T))) ≤
      Real.logb 2 (1 + ((Fintype.card β : ℝ) - 1) / (T : ℝ)) := by
  classical
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  have hT_ge : (1 : ℝ) ≤ T := by exact_mod_cast hT
  let supp : Finset β := univ.filter fun y => p y ≠ 0
  have hsupp_ne : supp.Nonempty := by
    obtain ⟨y, hy⟩ := p.support_nonempty
    exact ⟨y, mem_filter.mpr ⟨mem_univ y, (PMF.mem_support_iff p y).mp hy⟩⟩
  have hsum_supp : ∑ y ∈ supp, (p y).toReal = 1 := by
    rw [← sum_toReal p, ← sum_filter_add_sum_filter_not univ (fun y => p y ≠ 0)]
    have h0 : ∑ y ∈ univ.filter fun y => ¬ p y ≠ 0, (p y).toReal = 0 :=
      sum_eq_zero fun y hy => by
        have hpy : p y = 0 := not_not.mp (mem_filter.mp hy).2
        simp [hpy]
    rw [h0, add_zero]
  have hlhs_eq : (∑ y : β, (p y).toReal * Real.logb 2 (1 / (1 - (1 - (p y).toReal) ^ T))) =
      ∑ y ∈ supp, (p y).toReal * Real.logb 2 (1 / (1 - (1 - (p y).toReal) ^ T)) := by
    rw [← sum_filter_add_sum_filter_not univ (fun y => p y ≠ 0)]
    have h0 : ∑ y ∈ univ.filter fun y => ¬ p y ≠ 0,
        (p y).toReal * Real.logb 2 (1 / (1 - (1 - (p y).toReal) ^ T)) = 0 :=
      sum_eq_zero fun y hy => by
        have hpy : p y = 0 := not_not.mp (mem_filter.mp hy).2
        simp [hpy]
    rw [h0, add_zero]
  have hpos_val : ∀ y ∈ supp, 0 < 1 / (1 - (1 - (p y).toReal) ^ T) := by
    intro y hy
    have hpy_pos : 0 < (p y).toReal :=
      ENNReal.toReal_pos (mem_filter.mp hy).2 (PMF.apply_ne_top p y)
    have hpy_le : (p y).toReal ≤ 1 := toReal_apply_le_one p y
    have hsub_lt : (1 - (p y).toReal) ^ T < 1 :=
      pow_lt_one₀ (by linarith) (by linarith) (by omega)
    exact div_pos one_pos (by linarith)
  have hjensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := supp)
    (w := fun y => (p y).toReal)
    (p := fun y => 1 / (1 - (1 - (p y).toReal) ^ T))
    (fun _ _ => ENNReal.toReal_nonneg) hsum_supp (fun y hy => hpos_val y hy)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hstep1 : (∑ y ∈ supp, (p y).toReal * Real.logb 2 (1 / (1 - (1 - (p y).toReal) ^ T))) ≤
      Real.logb 2 (∑ y ∈ supp, (p y).toReal / (1 - (1 - (p y).toReal) ^ T)) := by
    simp_rw [Real.logb, ← mul_div_assoc]
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hlog2.le
    simpa only [smul_eq_mul, mul_one_div] using hjensen
  have hsum_pos : 0 < ∑ y ∈ supp, (p y).toReal / (1 - (1 - (p y).toReal) ^ T) := by
    obtain ⟨y₀, hy₀⟩ := hsupp_ne
    refine Finset.sum_pos' (fun y hy => ?_) ⟨y₀, hy₀, ?_⟩
    · have := hpos_val y hy
      rw [one_div] at this
      exact div_nonneg ENNReal.toReal_nonneg (inv_pos.mp this).le
    · have hpy_pos : 0 < (p y₀).toReal :=
        ENNReal.toReal_pos (mem_filter.mp hy₀).2 (PMF.apply_ne_top p y₀)
      have := hpos_val y₀ hy₀
      rw [one_div] at this
      exact div_pos hpy_pos (inv_pos.mp this)
  have hsum_bound :
      (∑ y ∈ supp, (p y).toReal / (1 - (1 - (p y).toReal) ^ T)) ≤
        1 + ((Fintype.card β : ℝ) - 1) / (T : ℝ) := by
    calc (∑ y ∈ supp, (p y).toReal / (1 - (1 - (p y).toReal) ^ T))
        ≤ ∑ y ∈ supp, (1 / (T : ℝ) + (1 - 1 / (T : ℝ)) * (p y).toReal) := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hpy_pos : 0 < (p y).toReal :=
            ENNReal.toReal_pos (mem_filter.mp hy).2 (PMF.apply_ne_top p y)
          have hpy_le : (p y).toReal ≤ 1 := toReal_apply_le_one p y
          have hrej : rejFun (T : ℝ) (p y).toReal =
              (p y).toReal / (1 - (1 - (p y).toReal) ^ T) := by
            simp [rejFun, hpy_pos.ne', Real.rpow_natCast]
          rw [← hrej]
          exact rejFun_le_affine hT_ge hpy_pos.le hpy_le
      _ = (supp.card : ℝ) * (1 / (T : ℝ)) + (1 - 1 / (T : ℝ)) * 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hsum_supp]
      _ ≤ (Fintype.card β : ℝ) * (1 / (T : ℝ)) + (1 - 1 / (T : ℝ)) * 1 := by
          have hcard : (supp.card : ℝ) ≤ (Fintype.card β : ℝ) := by
            exact_mod_cast Finset.card_le_univ supp
          gcongr
      _ = 1 + ((Fintype.card β : ℝ) - 1) / (T : ℝ) := by ring
  rw [hlhs_eq]
  exact hstep1.trans (Real.logb_le_logb_of_le one_lt_two hsum_pos hsum_bound)

/-- Elementary strict upper bound `logb 2 (1 + (L - 1) / T) < L / (T * Real.log 2)` for `L ≥ 1`
and `T ≥ 1`. -/
theorem logb_one_add_sub_one_div_lt {L T : ℕ} (hL : 1 ≤ L) (hT : 1 ≤ T) :
    Real.logb 2 (1 + ((L : ℝ) - 1) / (T : ℝ)) < (L : ℝ) / ((T : ℝ) * Real.log 2) := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  have hL_ge : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hu_nonneg : 0 ≤ ((L : ℝ) - 1) / (T : ℝ) := div_nonneg (by linarith) hT_pos.le
  have hlog_le : Real.log (1 + ((L : ℝ) - 1) / (T : ℝ)) ≤ ((L : ℝ) - 1) / (T : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + ((L : ℝ) - 1) / (T : ℝ))
    linarith
  have hstrict : ((L : ℝ) - 1) / (T : ℝ) < (L : ℝ) / (T : ℝ) :=
    div_lt_div_of_pos_right (by linarith) hT_pos
  rw [Real.logb, ← div_div]
  exact div_lt_div_of_pos_right (lt_of_le_of_lt hlog_le hstrict) hlog2

end RejectionConvexity

end CslibFrontier.Probability.Divergence
