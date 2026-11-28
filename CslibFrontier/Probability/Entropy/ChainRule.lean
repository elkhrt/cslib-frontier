module

public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.Entropy.Fano
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chain Rule, Independence Characterization, and Kraft–Gibbs Bounds for Shannon Entropy

This module extends finite-support Shannon entropy and conditional entropy with the tuple chain
rule, conditional chain rule, subadditivity, the independence characterization of equality in
conditioning reduces entropy, binary Fano's inequality, and the Kraft–Gibbs entropy bound for
prefix-free length assignments.

## Main definitions

* `CslibFrontier.Probability.Entropy.binEntropyBits`: base-2 binary entropy `H₂(x)`.
* `CslibFrontier.Probability.Entropy.AreIndep`: independence of the two coordinates of a joint
  `PMF`.
* `CslibFrontier.Probability.Entropy.tuplePrefix`: prefix projection `(X₀, ..., X_{i-1})` of a
  dependent tuple over `Fin m`.

## Main results

* `CslibFrontier.Probability.Entropy.entropy_le_log_card_of_support_subset`: support-cardinality
  upper bound on Shannon entropy.
* `CslibFrontier.Probability.Entropy.condEntropy_le_entropy`: conditioning reduces entropy.
* `CslibFrontier.Probability.Entropy.condEntropy_eq_entropy_iff_indep`: `H(X | Y) = H(X)` iff
  `X` and `Y` are independent.
* `CslibFrontier.Probability.Entropy.entropy_chain_rule` and
  `CslibFrontier.Probability.Entropy.condEntropy_chain_rule`: unconditional and conditional chain
  rules for finite tuples of random variables.
* `CslibFrontier.Probability.Entropy.entropy_subadditive` and
  `CslibFrontier.Probability.Entropy.condEntropy_subadditive`: unconditional and conditional
  subadditivity of Shannon entropy.
* `CslibFrontier.Probability.Entropy.fano_binary`: Fano's inequality for binary targets.
* `CslibFrontier.Probability.Entropy.entropy_le_expect_len_of_kraft`: Kraft–Gibbs entropy bound
  for any length assignment satisfying Kraft's inequality.
-/

public section

namespace CslibFrontier.Probability.Entropy

open Cslib.Probability.PMF
open scoped ENNReal

/-- Binary entropy in bits: `H₂(x) = (-x log x - (1 - x) log (1 - x)) / log 2`. -/
noncomputable def binEntropyBits (x : ℝ) : ℝ :=
  Real.binEntropy x / Real.log 2

/-- Conversion between binary entropy in bits and natural-logarithm binary entropy. -/
theorem binEntropyBits_mul_log_two (x : ℝ) :
    binEntropyBits x * Real.log 2 = Real.binEntropy x :=
  div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne'

@[simp] theorem binEntropyBits_zero : binEntropyBits 0 = 0 := by
  simp [binEntropyBits]

@[simp] theorem binEntropyBits_one : binEntropyBits 1 = 0 := by
  simp [binEntropyBits]

theorem binEntropyBits_half : binEntropyBits (1 / 2) = 1 := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [binEntropyBits, one_div, Real.binEntropy_two_inv, div_self hlog]

theorem binEntropyBits_one_sub (x : ℝ) : binEntropyBits (1 - x) = binEntropyBits x := by
  simp [binEntropyBits]

theorem binEntropyBits_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ binEntropyBits x :=
  div_nonneg (Real.binEntropy_nonneg hx0 hx1) (Real.log_nonneg one_le_two)

theorem binEntropyBits_le_one (x : ℝ) : binEntropyBits x ≤ 1 :=
  (div_le_one (Real.log_pos one_lt_two)).mpr Real.binEntropy_le_log_two

theorem binEntropyBits_monoOn : MonotoneOn binEntropyBits (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hx' : x ∈ Set.Icc (0 : ℝ) 2⁻¹ := by simpa [one_div] using hx
  have hy' : y ∈ Set.Icc (0 : ℝ) 2⁻¹ := by simpa [one_div] using hy
  exact div_le_div_of_nonneg_right (Real.binEntropy_strictMonoOn.monotoneOn hx' hy' hxy) hlog.le

theorem binEntropyBits_antiOn : AntitoneOn binEntropyBits (Set.Icc (1 / 2) 1) := by
  intro x hx y hy hxy
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hx' : x ∈ Set.Icc (2⁻¹ : ℝ) 1 := by simpa [one_div] using hx
  have hy' : y ∈ Set.Icc (2⁻¹ : ℝ) 1 := by simpa [one_div] using hy
  exact div_le_div_of_nonneg_right (Real.binEntropy_strictAntiOn.antitoneOn hx' hy' hxy) hlog.le

/-- Two random variables with joint law `joint : PMF (α × β)` are independent when the joint mass
factors as the product of its marginals. -/
def AreIndep {α β : Type*} (joint : PMF (α × β)) : Prop :=
  ∀ a b, joint (a, b) = (joint.map Prod.fst) a * (joint.map Prod.snd) b

theorem areIndep_iff {α β : Type*} {joint : PMF (α × β)} :
    AreIndep joint ↔ ∀ a b, joint (a, b) = (joint.map Prod.fst) a * (joint.map Prod.snd) b :=
  Iff.rfl

/-- `H(X) ≤ log₂ |S|` whenever the support of `p` is contained in a `Finset S`. -/
theorem entropy_le_log_card_of_support_subset {α : Type*} [Finite α] (p : PMF α)
    {S : Finset α} (hS : ∀ a ∈ p.support, a ∈ S) :
    entropy p ≤ Real.logb 2 S.card := by
  classical
  let := Fintype.ofFinite α
  let q : PMF S := PMF.ofFintype (fun s => p s.1) (by
    rw [Finset.univ_eq_attach, Finset.sum_attach S (fun a => p a)]
    have hsum : ∑ a ∈ S, p a = ∑ a : α, p a := by
      refine Finset.sum_subset (Finset.subset_univ S) fun a _ ha => ?_
      exact (PMF.apply_eq_zero_iff p a).mpr fun hsupp => ha (hS a hsupp)
    have htsum : (∑ a : α, p a) = ∑' a : α, p a := (tsum_fintype _).symm
    rw [hsum, htsum, p.tsum_coe])
  have hmap : q.map Subtype.val = p := by
    ext a
    rw [PMF.map_apply, tsum_fintype]
    by_cases ha : a ∈ S
    · rw [Finset.sum_eq_single ⟨a, ha⟩]
      · simp [q]
      · intro s _ hs
        simp [show a ≠ s.1 from fun h => hs (Subtype.ext h.symm)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero]
      · exact ((PMF.apply_eq_zero_iff p a).mpr fun hsupp => ha (hS a hsupp)).symm
      · intro s _
        simp [show a ≠ s.1 from fun h => ha (h ▸ s.2)]
  rw [← Fintype.card_coe S, ← hmap, entropy_map_of_injective q Subtype.val_injective]
  exact entropy_le_log_card q

/-- Conditioning reduces entropy: `H(X | Y) ≤ H(X)`. -/
theorem condEntropy_le_entropy {α β : Type*} [Finite α] [Finite β] (joint : PMF (β × α)) :
    conditionalEntropy joint ≤ entropy (joint.map Prod.snd) := by
  let := Fintype.ofFinite β
  rw [conditionalEntropy_eq_sum]
  have hbind : (joint.map Prod.fst).bind (conditionalSnd joint) = joint.map Prod.snd := by
    have h := congrArg (PMF.map Prod.snd) (bind_conditionalSnd joint)
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def,
      show (fun x : α => x) = id from rfl, PMF.map_id] at h
    exact h
  rw [← hbind]
  exact sum_mul_entropy_le_entropy_bind (joint.map Prod.fst) (conditionalSnd joint)

/-- Equality characterization for conditioning reduces entropy: `H(X | Y) = H(X)` iff `X` and `Y`
are independent. -/
theorem condEntropy_eq_entropy_iff_indep {α β : Type*} [Finite α] [Finite β]
    (joint : PMF (β × α)) :
    conditionalEntropy joint = entropy (joint.map Prod.snd) ↔ AreIndep joint := by
  classical
  let := Fintype.ofFinite β
  let := Fintype.ofFinite α
  set pY := joint.map Prod.fst with hpY
  set pX := joint.map Prod.snd with hpX
  constructor
  · intro heq
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hdiff : (entropy pX - conditionalEntropy joint) * Real.log 2 =
        ∑ pair : β × α,
          if (joint pair).toReal = 0 then 0
          else (joint pair).toReal *
            Real.log ((joint pair).toReal / ((pY pair.1).toReal * (pX pair.2).toReal)) := by
      have hH : entropy pX * Real.log 2 = ∑ x : α, Real.negMulLog (pX x).toReal := by
        rw [entropy_eq_sum, div_mul_cancel₀ _ hlog2.ne']
      have hHC : conditionalEntropy joint * Real.log 2 =
          ∑ y : β, (pY y).toReal * ∑ x : α, Real.negMulLog (conditionalSnd joint y x).toReal := by
        rw [conditionalEntropy_eq_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [entropy_eq_sum, mul_div_assoc', div_mul_cancel₀ _ hlog2.ne']
      rw [sub_mul, hH, hHC]
      have hXsum : ∑ x : α, Real.negMulLog (pX x).toReal =
          ∑ pair : β × α, -(joint pair).toReal * Real.log (pX pair.2).toReal := by
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hmx : ∑ y : β, (joint (y, x)).toReal = (pX x).toReal := by
          have h := map_apply_toReal joint Prod.snd x
          rw [hpX, h, Fintype.sum_prod_type_right, Finset.sum_eq_single x]
          · simp
          · intro x' _ hx'
            exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx']
          · intro hx; exact (hx (Finset.mem_univ x)).elim
        dsimp only
        simp_rw [neg_mul]
        rw [Finset.sum_neg_distrib, ← Finset.sum_mul, hmx, Real.negMulLog, neg_mul]
      have hCsum :
          ∑ y : β, (pY y).toReal * ∑ x : α, Real.negMulLog (conditionalSnd joint y x).toReal =
          ∑ pair : β × α,
            if (joint pair).toReal = 0 then 0
            else -(joint pair).toReal * Real.log ((joint pair).toReal / (pY pair.1).toReal) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h0 : (joint (y, x)).toReal = 0
        · simp only [h0, ↓reduceIte]
          have hmul : (pY y).toReal * (conditionalSnd joint y x).toReal = 0 := by
            rw [← ENNReal.toReal_mul, marginal_mul_conditionalSnd, h0]
          rcases mul_eq_zero.mp hmul with hy0 | hcx0
          · simp [hy0]
          · simp [hcx0]
        · simp only [h0, ↓reduceIte]
          have hne0 : joint (y, x) ≠ 0 := fun h => h0 (by simp [h])
          have hyne0 : pY y ≠ 0 := by
            intro hy0
            have hle := apply_le_map_fst joint y x
            rw [← hpY, hy0] at hle
            exact hne0 (le_antisymm hle bot_le)
          have hcond : (conditionalSnd joint y x).toReal =
              (joint (y, x)).toReal / (pY y).toReal := by
            rw [conditionalSnd_apply joint y ((PMF.mem_support_iff _ _).mpr hyne0),
              ENNReal.toReal_div]
          rw [Real.negMulLog, hcond]
          have hy_pos : (pY y).toReal ≠ 0 :=
            (ENNReal.toReal_pos hyne0 (PMF.apply_ne_top _ _)).ne'
          field_simp
      rw [hXsum, hCsum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun pair _ => ?_
      by_cases h0 : (joint pair).toReal = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        have hne0 : joint pair ≠ 0 := fun h => h0 (by simp [h])
        have hyne0 : pY pair.1 ≠ 0 := by
          intro hy0
          exact hne0 (le_antisymm (hy0 ▸ apply_le_map_fst joint pair.1 pair.2) bot_le)
        have hxne0 : pX pair.2 ≠ 0 := by
          intro hx0
          have hle : joint pair ≤ pX pair.2 := le_map_apply joint Prod.snd pair
          rw [hx0] at hle
          exact hne0 (le_antisymm hle bot_le)
        have hjpos : 0 < (joint pair).toReal := ENNReal.toReal_pos hne0 (PMF.apply_ne_top _ _)
        have hypos : 0 < (pY pair.1).toReal := ENNReal.toReal_pos hyne0 (PMF.apply_ne_top _ _)
        have hxpos : 0 < (pX pair.2).toReal := ENNReal.toReal_pos hxne0 (PMF.apply_ne_top _ _)
        rw [Real.log_div hjpos.ne' (mul_pos hypos hxpos).ne',
          Real.log_mul hypos.ne' hxpos.ne',
          Real.log_div hjpos.ne' hypos.ne']
        ring
    have hsum_prod : ∑ pair : β × α, (pY pair.1).toReal * (pX pair.2).toReal = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, sum_toReal, mul_one, sum_toReal]
    have hsum_joint : ∑ pair : β × α, (joint pair).toReal = 1 := sum_toReal joint
    let term (pair : β × α) : ℝ :=
      (if (joint pair).toReal = 0 then 0
       else (joint pair).toReal *
         Real.log ((joint pair).toReal / ((pY pair.1).toReal * (pX pair.2).toReal))) +
        ((pY pair.1).toReal * (pX pair.2).toReal - (joint pair).toReal)
    have hterm_nonneg : ∀ pair : β × α, 0 ≤ term pair := by
      intro pair
      dsimp only [term]
      by_cases h0 : (joint pair).toReal = 0
      · simp only [h0, ↓reduceIte, zero_add, sub_zero]
        exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      · simp only [h0, ↓reduceIte]
        have hne0 : joint pair ≠ 0 := fun h => h0 (by simp [h])
        have hyne0 : pY pair.1 ≠ 0 := fun hy0 =>
          hne0 (le_antisymm (hy0 ▸ apply_le_map_fst joint pair.1 pair.2) bot_le)
        have hxne0 : pX pair.2 ≠ 0 := fun hx0 =>
          hne0 (le_antisymm (hx0 ▸ le_map_apply joint Prod.snd pair) bot_le)
        have hjpos : 0 < (joint pair).toReal := ENNReal.toReal_pos hne0 (PMF.apply_ne_top _ _)
        have hprod_pos : 0 < (pY pair.1).toReal * (pX pair.2).toReal :=
          mul_pos (ENNReal.toReal_pos hyne0 (PMF.apply_ne_top _ _))
            (ENNReal.toReal_pos hxne0 (PMF.apply_ne_top _ _))
        have hlog := Real.log_le_sub_one_of_pos (div_pos hprod_pos hjpos)
        rw [Real.log_div hprod_pos.ne' hjpos.ne', ← neg_sub,
          ← Real.log_div hjpos.ne' hprod_pos.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hjpos.le
        rw [mul_sub, mul_div_cancel₀ _ hjpos.ne', mul_one] at hmul
        linarith
    have hsum_term : ∑ pair : β × α, term pair = 0 := by
      simp only [term, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_prod, hsum_joint,
        sub_self, add_zero, ← hdiff, heq, sub_self, zero_mul]
    have hterm_zero : ∀ pair : β × α, term pair = 0 := fun pair =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hterm_nonneg x)).mp hsum_term pair
        (Finset.mem_univ pair)
    intro y x
    have ht := hterm_zero (y, x)
    dsimp only [term] at ht
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))).mp
    rw [ENNReal.toReal_mul]
    by_cases h0 : (joint (y, x)).toReal = 0
    · simp only [h0, ↓reduceIte] at ht
      linarith
    · simp only [h0, ↓reduceIte] at ht
      have hne0 : joint (y, x) ≠ 0 := fun h => h0 (by simp [h])
      have hyne0 : pY y ≠ 0 := fun hy0 =>
        hne0 (le_antisymm (hy0 ▸ apply_le_map_fst joint y x) bot_le)
      have hxne0 : pX x ≠ 0 := fun hx0 =>
        hne0 (le_antisymm (hx0 ▸ le_map_apply joint Prod.snd (y, x)) bot_le)
      have hjpos : 0 < (joint (y, x)).toReal := ENNReal.toReal_pos hne0 (PMF.apply_ne_top _ _)
      have hprod_pos : 0 < (pY y).toReal * (pX x).toReal :=
        mul_pos (ENNReal.toReal_pos hyne0 (PMF.apply_ne_top _ _))
          (ENNReal.toReal_pos hxne0 (PMF.apply_ne_top _ _))
      set r := (pY y).toReal * (pX x).toReal / (joint (y, x)).toReal
      have hr_pos : 0 < r := div_pos hprod_pos hjpos
      have hlog_eq : Real.log r = r - 1 := by
        have h1 :
            Real.log ((joint (y, x)).toReal / ((pY y).toReal * (pX x).toReal)) = -Real.log r := by
          rw [Real.log_div hjpos.ne' hprod_pos.ne', Real.log_div hprod_pos.ne' hjpos.ne']; ring
        rw [h1] at ht
        have h2 : (joint (y, x)).toReal * (r - 1) =
            (pY y).toReal * (pX x).toReal - (joint (y, x)).toReal := by
          dsimp only [r]; field_simp
        nlinarith
      have hr1 : r = 1 := by
        by_contra hr
        have hlt := Real.add_one_lt_exp (sub_ne_zero.mpr hr)
        rw [sub_add_cancel] at hlt
        have hexp := congrArg Real.exp hlog_eq
        rw [Real.exp_log hr_pos] at hexp
        linarith
      dsimp only [r] at hr1
      exact ((div_eq_one_iff_eq hjpos.ne').mp hr1).symm
  · intro hind
    have hprod : joint = pY.bind (fun y => pX.map (y, ·)) := by
      ext ⟨y, x⟩
      rw [bind_map_prodMk_apply]
      exact hind y x
    rw [hprod, conditionalEntropy_bind_pair, ← Finset.sum_mul, sum_toReal, one_mul]

/-- Conditioning on an additional observation cannot increase conditional entropy:
`H(X | Y, Z) ≤ H(X | Y)`. -/
theorem condEntropy_pair_le {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (joint : PMF ((α × β) × γ)) :
    conditionalEntropy joint ≤ conditionalEntropy (joint.map fun x => (x.1.1, x.2)) :=
  conditionalEntropy_map_fst_ge joint Prod.fst

/-- Conditional entropy is invariant under an injective map on the conditioning variable. -/
theorem condEntropy_map_fst_of_injective {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (joint : PMF (α × β)) {f : α → γ} (hf : Function.Injective f) :
    conditionalEntropy (joint.map fun x => (f x.1, x.2)) = conditionalEntropy joint := by
  have h1 : Function.Injective (fun x : α × β => (f x.1, x.2)) := fun _ _ h =>
    Prod.ext (hf (Prod.mk.inj h).1) (Prod.mk.inj h).2
  simp only [conditionalEntropy, entropy_map_of_injective _ h1, PMF.map_comp, Function.comp_def]
  have h2 : (joint.map fun x => f x.1) = (joint.map Prod.fst).map f := by
    simp [PMF.map_comp, Function.comp_def]
  rw [h2, entropy_map_of_injective _ hf]

/-- Conditional entropy is invariant under applying an injective map to the target variable. -/
theorem condEntropy_map_snd_of_injective {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (joint : PMF (α × β)) {g : β → γ} (hg : Function.Injective g) :
    conditionalEntropy (joint.map fun x => (x.1, g x.2)) = conditionalEntropy joint := by
  have h1 : Function.Injective (fun x : α × β => (x.1, g x.2)) := fun _ _ h =>
    Prod.ext (Prod.mk.inj h).1 (hg (Prod.mk.inj h).2)
  simp only [conditionalEntropy, entropy_map_of_injective _ h1, PMF.map_comp, Function.comp_def]

/-- Conditional chain rule for two variables: `H(X, Y | Z) = H(X | Z) + H(Y | Z, X)`. -/
theorem condEntropy_pair_snd {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (p : PMF (α × (β × γ))) :
    conditionalEntropy p =
      conditionalEntropy (p.map fun t => (t.1, t.2.1)) +
        conditionalEntropy (p.map fun t => ((t.1, t.2.1), t.2.2)) := by
  have hbij : Function.Injective (fun t : α × (β × γ) => ((t.1, t.2.1), t.2.2)) := by
    rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2)
  simp only [conditionalEntropy, entropy_map_of_injective p hbij, PMF.map_comp, Function.comp_def]
  ring

/-- Conditional subadditivity for a pair: `H(X, Y | Z) ≤ H(X | Z) + H(Y | Z)`. -/
theorem condEntropy_pair_snd_le {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (p : PMF (α × (β × γ))) :
    conditionalEntropy p ≤
      conditionalEntropy (p.map fun t => (t.1, t.2.1)) +
        conditionalEntropy (p.map fun t => (t.1, t.2.2)) := by
  rw [condEntropy_pair_snd p]
  have h := condEntropy_pair_le (p.map fun t => ((t.1, t.2.1), t.2.2))
  simp only [PMF.map_comp, Function.comp_def] at h
  linarith

/-- Prefix projection `(X₀, ..., X_{i-1})` of a tuple `x : ∀ j : Fin m, α j`. -/
def tuplePrefix {m : ℕ} {α : Fin m → Type*} (x : ∀ j, α j) (i : Fin m) :
    ∀ j : Fin i.1, α ⟨j.1, j.2.trans i.2⟩ :=
  fun j => x ⟨j.1, j.2.trans i.2⟩

@[simp] theorem tuplePrefix_apply {m : ℕ} {α : Fin m → Type*} (x : ∀ j, α j) (i : Fin m)
    (j : Fin i.1) : tuplePrefix x i j = x ⟨j.1, j.2.trans i.2⟩ := by
  simp [tuplePrefix]

/-- Chain rule of Shannon entropy for a tuple of `m` random variables:
`H(X₀, …, X_{m-1}) = ∑ i, H(Xᵢ | X_{< i})`. -/
theorem entropy_chain_rule :
    ∀ {m : ℕ} {α : Fin m → Type*} [∀ i, Finite (α i)] (p : PMF (∀ i, α i)),
      entropy p = ∑ i : Fin m, conditionalEntropy (p.map fun x => (tuplePrefix x i, x i))
  | 0, α, _, p => by
    have hsub : p.support.Subsingleton := fun x _ y _ => funext fun i => i.elim0
    simp [entropy_eq_zero_of_subsingleton_support p hsub]
  | m + 1, α, _, p => by
    let split : (∀ i : Fin (m + 1), α i) → (∀ j : Fin m, α j.castSucc) × α (Fin.last m) :=
      fun x => (fun j => x j.castSucc, x (Fin.last m))
    have hsplit_inj : Function.Injective split := by
      intro x y h
      funext i
      rcases Fin.lastCases (motive := fun i => x i = y i)
        (congrArg Prod.snd h) (fun j => congrFun (congrArg Prod.fst h) j) i with hi
      exact hi
    have hstep : entropy p =
        entropy (p.map fun x => fun j : Fin m => x j.castSucc) +
          conditionalEntropy (p.map split) := by
      have hc : conditionalEntropy (p.map split) =
          entropy (p.map split) - entropy ((p.map split).map Prod.fst) := rfl
      rw [entropy_map_of_injective p hsplit_inj, PMF.map_comp] at hc
      have hfst : Prod.fst ∘ split = fun x (j : Fin m) => x j.castSucc := rfl
      rw [hfst] at hc
      linarith
    rw [hstep, entropy_chain_rule (p.map fun x => fun j : Fin m => x j.castSucc),
      Fin.sum_univ_castSucc]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PMF.map_comp]
    rfl

/-- Conditional chain rule for a tuple of `m` random variables given an observation `Z`:
`H(X₀, …, X_{m-1} | Z) = ∑ i, H(Xᵢ | Z, X_{< i})`. -/
theorem condEntropy_chain_rule :
    ∀ {m : ℕ} {γ : Type*} {α : Fin m → Type*} [Finite γ] [∀ i, Finite (α i)]
      (p : PMF (γ × ∀ i, α i)),
      conditionalEntropy p =
        ∑ i : Fin m, conditionalEntropy (p.map fun t => ((t.1, tuplePrefix t.2 i), t.2 i))
  | 0, γ, α, _, _, p => by
    have hbij : Function.Injective (Prod.fst : γ × (∀ i : Fin 0, α i) → γ) := by
      rintro ⟨z₁, x₁⟩ ⟨z₂, x₂⟩ h
      exact Prod.ext h (funext fun i => i.elim0)
    simp [conditionalEntropy, entropy_map_of_injective p hbij]
  | m + 1, γ, α, _, _, p => by
    have hsplit_inj : Function.Injective (fun x : ∀ i : Fin (m + 1), α i =>
        (fun j : Fin m => x j.castSucc, x (Fin.last m))) := by
      intro x y h
      funext i
      exact Fin.lastCases (congrArg Prod.snd h) (fun j => congrFun (congrArg Prod.fst h) j) i
    have h0 := condEntropy_map_snd_of_injective p hsplit_inj
    rw [← h0, condEntropy_pair_snd]
    simp only [PMF.map_comp, Function.comp_def]
    rw [condEntropy_chain_rule (p.map fun t => (t.1, fun j : Fin m => t.2 j.castSucc)),
      Fin.sum_univ_castSucc]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [PMF.map_comp, Function.comp_def]
    rfl

/-- Subadditivity of Shannon entropy: `H(X₀, …, X_{m-1}) ≤ ∑ i, H(Xᵢ)`. -/
theorem entropy_subadditive {m : ℕ} {α : Fin m → Type*} [∀ i, Finite (α i)]
    (p : PMF (∀ i, α i)) :
    entropy p ≤ ∑ i : Fin m, entropy (p.map fun x => x i) := by
  rw [entropy_chain_rule p]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa [PMF.map_comp, Function.comp_def] using
    condEntropy_le_entropy (p.map fun x => (tuplePrefix x i, x i))

/-- Conditional subadditivity of entropy: `H(X₀, …, X_{m-1} | Z) ≤ ∑ i, H(Xᵢ | Z)`. -/
theorem condEntropy_subadditive {m : ℕ} {γ : Type*} {α : Fin m → Type*}
    [Finite γ] [∀ i, Finite (α i)] (p : PMF (γ × ∀ i, α i)) :
    conditionalEntropy p ≤ ∑ i : Fin m, conditionalEntropy (p.map fun t => (t.1, t.2 i)) := by
  rw [condEntropy_chain_rule p]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa [PMF.map_comp, Function.comp_def] using
    condEntropy_pair_le (p.map fun t => ((t.1, tuplePrefix t.2 i), t.2 i))

/-- Binary Fano's inequality: if an estimator `g (Y ω)` predicts a Boolean random variable `X ω`
with probability at least `1 - δ` for `0 ≤ δ ≤ 1 / 2`, then `H(X | Y) ≤ H₂(δ)`. -/
theorem fano_binary {Ω β : Type*} [Finite β] (ν : PMF Ω) (X : Ω → Bool) (Y : Ω → β)
    (g : β → Bool) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hsucc : 1 - δ ≤ (ν.toOuterMeasure {ω | g (Y ω) = X ω}).toReal) :
    conditionalEntropy (ν.map fun ω => (Y ω, X ω)) ≤ binEntropyBits δ := by
  have hfano := conditionalEntropy_map_le_binEntropy_add_mul_logb ν X Y g
  simp only [Fintype.card_bool, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, Real.logb_one,
    mul_zero, add_zero] at hfano
  have herr_le : (ν.toOuterMeasure {ω | g (Y ω) ≠ X ω}).toReal ≤ δ := by
    have hcomp : {ω | g (Y ω) ≠ X ω} = {ω | g (Y ω) = X ω}ᶜ := rfl
    have hsum := toOuterMeasure_toReal_add_compl ν {ω | g (Y ω) = X ω}
    rw [← hcomp] at hsum
    linarith
  have herr_nonneg : 0 ≤ (ν.toOuterMeasure {ω | g (Y ω) ≠ X ω}).toReal := ENNReal.toReal_nonneg
  exact hfano.trans (binEntropyBits_monoOn ⟨herr_nonneg, herr_le.trans hδ1⟩ ⟨hδ0, hδ1⟩ herr_le)

/-- Kraft–Gibbs entropy bound: if a length assignment `len : α → ℕ` satisfies Kraft's inequality
`∑ a, 2 ^ (-(len a : ℝ)) ≤ 1`, then every finite distribution `p : PMF α` satisfies
`H(p) ≤ ∑ a, (p a).toReal * len a`. -/
theorem entropy_le_expect_len_of_kraft {α : Type*} [Fintype α] (p : PMF α) (len : α → ℕ)
    (hkraft : ∑ a : α, (2 : ℝ) ^ (-(len a : ℝ)) ≤ 1) :
    entropy p ≤ ∑ a : α, (p a).toReal * (len a : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [entropy_eq_sum, div_le_iff₀ hlog2]
  have hterm : ∀ a : α, Real.negMulLog (p a).toReal - (p a).toReal * (len a : ℝ) * Real.log 2 ≤
      (2 : ℝ) ^ (-(len a : ℝ)) - (p a).toReal := by
    intro a
    by_cases h0 : (p a).toReal = 0
    · simp only [h0, Real.negMulLog_zero, zero_mul, sub_zero]
      positivity
    · have hp_pos : 0 < (p a).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
      have hq_pos : 0 < (2 : ℝ) ^ (-(len a : ℝ)) := Real.rpow_pos_of_pos two_pos _
      have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
      rw [Real.log_div hq_pos.ne' hp_pos.ne', Real.log_rpow two_pos] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ hp_pos.ne', mul_one] at hmul
      rw [Real.negMulLog]
      linarith
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hterm a
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_toReal, ← Finset.sum_mul] at hsum
  linarith

end CslibFrontier.Probability.Entropy
