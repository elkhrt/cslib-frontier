module

public import Cslib.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypergeometric Concentration Bounds for Uniform `t`-Subsets

This module proves exponential tail bounds on the intersection and complement sizes `|(S \ X')|`
when `S` is drawn uniformly from the `t`-element subsets of `Fin n` and `X' ⊆ Fin n` is fixed.
The proof uses negative-association-style moment generating function domination along injective
`t`-tuples sampled without replacement.

## Main results

* `CslibFrontier.Probability.kSubsets`: the `Finset` of `t`-element subsets of `Fin n`.
* `CslibFrontier.Probability.hypergeometric_tail_lt_half`: for `w ∈ (0, 1/2)`, `k ≥ 2`,
  `2 * k * t ≤ n`, and `X'.card ≤ (k - 1) * t`, the fraction of uniform `t`-subsets `S` with
  `(S \ X').card < t * w` is at most `Real.exp (- t * (1 / 2 - w) ^ 2 / 2)`.
* `CslibFrontier.Probability.hypergeometric_tail_slack`: for `w ∈ (0, 1)`, `k ≥ 2`,
  `2 * k * t ≤ (1 - w) * n`, and `X'.card ≤ (k - 1) * t`, the fraction of uniform `t`-subsets `S`
  with `(S \ X').card < t * w` is at most
  `Real.exp (- (Real.log (3 / 2) - 1 / 3) * t * (1 - w))`.
-/

public section

namespace CslibFrontier.Probability

open Finset

/-- The `Finset` of `t`-element subsets of `Fin n`. -/
@[expose] def kSubsets (n t : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.powersetCard t

theorem card_kSubsets (n t : ℕ) : (kSubsets n t).card = n.choose t := by
  simp [kSubsets]

theorem nonempty_kSubsets (n t : ℕ) (ht : t ≤ n) : Nonempty (kSubsets n t) := by
  have hpos : 0 < (kSubsets n t).card := by
    rw [card_kSubsets]
    exact Nat.choose_pos ht
  obtain ⟨S, hS⟩ := Finset.card_pos.mp hpos
  exact ⟨⟨S, hS⟩⟩

private lemma mul_descFactorial_sub_one (m t : ℕ) (hm : 0 < m) :
    m * (m - 1).descFactorial t = m.descFactorial (t + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Nat.succ_sub_one, Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
    Finset.prod_range_succ']
  simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
  rw [mul_comm]

/-- Injective `t`-tuples into a ground `Finset U`. -/
private def injTuples {n : ℕ} (U : Finset (Fin n)) : (t : ℕ) → Finset (Fin t → Fin n)
  | 0 => {Fin.elim0}
  | t + 1 =>
      U.biUnion fun a =>
        (injTuples (U.erase a) t).image (Fin.cons a)

private lemma mem_injTuples {n : ℕ} {U : Finset (Fin n)} {t : ℕ} {f : Fin t → Fin n} :
    f ∈ injTuples U t ↔ Function.Injective f ∧ ∀ i, f i ∈ U := by
  induction t generalizing U with
  | zero =>
    simp only [injTuples, mem_singleton]
    constructor
    · rintro rfl
      exact ⟨fun i => i.elim0, fun i => i.elim0⟩
    · intro _
      exact Subsingleton.elim f Fin.elim0
  | succ t ih =>
    simp only [injTuples, mem_biUnion, mem_image, ih]
    constructor
    · rintro ⟨a, haU, g, ⟨hg_inj, hgU⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · intro i j hij
        refine Fin.cases (fun j => ?_) (fun i' j => ?_) i j hij
        · refine Fin.cases (fun _ => rfl) (fun j' h => ?_) j
          exfalso
          have hmem := hgU j'
          simp only [Fin.cons_zero, Fin.cons_succ] at h
          rw [← h] at hmem
          exact (mem_erase.mp hmem).1 rfl
        · refine Fin.cases (fun h => ?_) (fun j' h => ?_) j
          · exfalso
            have hmem := hgU i'
            simp only [Fin.cons_succ, Fin.cons_zero] at h
            rw [h] at hmem
            exact (mem_erase.mp hmem).1 rfl
          · simp only [Fin.cons_succ] at h
            exact congrArg Fin.succ (hg_inj h)
      · intro i
        refine Fin.cases ?_ (fun i' => ?_) i
        · simpa using haU
        · exact (mem_erase.mp (hgU i')).2
    · rintro ⟨hf_inj, hfU⟩
      refine ⟨f 0, hfU 0, Fin.tail f, ⟨?_, ?_⟩, Fin.cons_self_tail f⟩
      · intro i j hij
        exact Fin.succ_injective _ (hf_inj hij)
      · intro i
        refine mem_erase.mpr ⟨?_, hfU i.succ⟩
        intro h
        exact Fin.succ_ne_zero i (hf_inj h)

private lemma fin_cons_injective {α : Type*} {t : ℕ} (a : α) :
    Function.Injective (fun g : Fin t → α => (Fin.cons a g : Fin (t + 1) → α)) := by
  intro g₁ g₂ h
  ext i
  simpa using congrArg (fun f => f i.succ) h

private lemma card_injTuples_succ {n : ℕ} {U : Finset (Fin n)} {t : ℕ} :
    (injTuples U (t + 1)).card =
      ∑ a ∈ U, (injTuples (U.erase a) t).card := by
  rw [injTuples, card_biUnion]
  · refine sum_congr rfl fun a _ => card_image_of_injective _ (fin_cons_injective a)
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro f hfa hfb
    rcases mem_image.mp hfa with ⟨g₁, _, rfl⟩
    rcases mem_image.mp hfb with ⟨g₂, _, hcons⟩
    exact hab (by simpa using congrArg (fun h => h 0) hcons.symm)

private lemma card_injTuples {n : ℕ} (U : Finset (Fin n)) (t : ℕ) :
    (injTuples U t).card = U.card.descFactorial t := by
  induction t generalizing U with
  | zero => simp [injTuples]
  | succ t ih =>
    rcases Nat.eq_zero_or_pos U.card with hU0 | hUpos
    · rw [card_eq_zero.mp hU0]
      simp [injTuples]
    · rw [card_injTuples_succ]
      have hconst : ∀ a ∈ U, (injTuples (U.erase a) t).card = (U.card - 1).descFactorial t := by
        intro a ha
        rw [ih, card_erase_of_mem ha]
      rw [sum_congr rfl hconst, sum_const, smul_eq_mul, mul_descFactorial_sub_one U.card t hUpos]

private lemma injTuples_fiber_card {n t : ℕ} (S : Finset (Fin n)) (hS : S.card = t) :
    ((injTuples Finset.univ t).filter fun f => Finset.univ.image f = S).card = t.factorial := by
  let e₀ : Fin t ≃ S := (Fintype.equivFinOfCardEq (by simp [hS])).symm
  let F := ((injTuples (Finset.univ : Finset (Fin n)) t).filter
    fun f => Finset.univ.image f = S)
  have hbij : Fintype.card F = Fintype.card (Equiv.Perm (Fin t)) := by
    refine Fintype.card_congr ?_
    refine
      { toFun := fun ⟨f, hf⟩ =>
          have hf_mem := mem_filter.mp hf
          have hfinj := (mem_injTuples.mp hf_mem.1).1
          have himg : Finset.univ.image f = S := hf_mem.2
          have hf_to_S : ∀ i, f i ∈ S := fun i => himg ▸ mem_image_of_mem f (mem_univ i)
          Equiv.ofBijective (fun i => e₀.symm ⟨f i, hf_to_S i⟩) ?_
        invFun := fun σ =>
          ⟨fun i => (e₀ (σ i)).1, mem_filter.mpr ⟨mem_injTuples.mpr
            ⟨fun i j h => σ.injective (e₀.injective (Subtype.ext h)), fun _ => mem_univ _⟩,
            Finset.ext fun x => by
              simp only [mem_image, mem_univ, true_and]
              constructor
              · rintro ⟨i, rfl⟩; exact (e₀ (σ i)).2
              · intro hx
                refine ⟨σ.symm (e₀.symm ⟨x, hx⟩), ?_⟩
                simp⟩⟩
        left_inv := fun ⟨f, hf⟩ => by
          ext i
          simp
        right_inv := fun σ => by
          ext i
          simp }
    · refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro i j hij
      have h1 := congrArg (fun x => (e₀ x).1) hij
      simp only [Equiv.apply_symm_apply] at h1
      exact (mem_injTuples.mp (mem_filter.mp hf).1).1 h1
  simpa only [Fintype.card_coe, Fintype.card_perm, Fintype.card_fin] using hbij

private lemma card_filter_kSubsets_mul_factorial {n t : ℕ}
    (P : Finset (Fin n) → Prop) [DecidablePred P] :
    ((kSubsets n t).filter P).card * t.factorial =
      ((injTuples Finset.univ t).filter fun f => P (Finset.univ.image f)).card := by
  have hmap : ∀ f ∈ (injTuples Finset.univ t).filter (fun f => P (Finset.univ.image f)),
      Finset.univ.image f ∈ (kSubsets n t).filter P := by
    intro f hf
    rcases mem_filter.mp hf with ⟨hf1, hf2⟩
    have hf_inj := (mem_injTuples.mp hf1).1
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, hf2⟩
    rw [card_image_of_injective _ hf_inj, card_univ, Fintype.card_fin]
  have hfib := Finset.card_eq_sum_card_fiberwise hmap
  rw [hfib]
  have hconst : ∀ S ∈ (kSubsets n t).filter P,
      (((injTuples Finset.univ t).filter fun f => P (Finset.univ.image f)).filter
        fun f => Finset.univ.image f = S).card = t.factorial := by
    intro S hS
    have hScard : S.card = t := (mem_powersetCard.mp (mem_filter.mp hS).1).2
    have hP : P S := (mem_filter.mp hS).2
    rw [← injTuples_fiber_card S hScard]
    refine congrArg Finset.card (Finset.ext fun f => ?_)
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hf1, _⟩, rfl⟩; exact ⟨hf1, rfl⟩
    · rintro ⟨hf1, rfl⟩; exact ⟨⟨hf1, hP⟩, rfl⟩
  rw [sum_congr rfl hconst, sum_const, smul_eq_mul]

private lemma sum_exp_injTuples_le {n t : ℕ} (U X' : Finset (Fin n)) (ht : t ≤ U.card)
    {lam pMax : ℝ} (hlam : 0 ≤ lam)
    (hpMax : (X'.card : ℝ) / ((U.card : ℝ) - (t : ℝ) + 1) ≤ pMax) :
    ∑ f ∈ injTuples U t, Real.exp (lam * ((Finset.univ.filter fun i => f i ∈ X').card : ℝ)) ≤
      ((injTuples U t).card : ℝ) * Real.exp (t * pMax * (Real.exp lam - 1)) := by
  induction t generalizing U with
  | zero =>
    simp [injTuples]
  | succ t ih =>
    have hUpos : 0 < U.card := by omega
    have hdenom : 0 < (U.card : ℝ) - ((t + 1 : ℕ) : ℝ) + 1 := by
      have hle : ((t + 1 : ℕ) : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast ht
      linarith
    have hp_step : (X'.card : ℝ) / (U.card : ℝ) ≤ pMax := by
      refine le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hdenom ?_) hpMax
      have : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
      push_cast
      linarith
    have hsum_eq : ∑ f ∈ injTuples U (t + 1),
        Real.exp (lam * ((Finset.univ.filter fun i => f i ∈ X').card : ℝ)) =
        ∑ a ∈ U, Real.exp (lam * (if a ∈ X' then 1 else 0)) *
          ∑ g ∈ injTuples (U.erase a) t,
            Real.exp (lam * ((Finset.univ.filter fun i => g i ∈ X').card : ℝ)) := by
      rw [injTuples, sum_biUnion]
      · refine sum_congr rfl fun a _ => ?_
        rw [sum_image (fun _ _ _ _ h => fin_cons_injective a h), Finset.mul_sum]
        refine sum_congr rfl fun g _ => ?_
        have hcard : (Finset.univ.filter
            (fun i : Fin (t + 1) => (Fin.cons a g : Fin (t + 1) → Fin n) i ∈ X')).card =
            (if a ∈ X' then 1 else 0) + (Finset.univ.filter fun i : Fin t => g i ∈ X').card := by
          rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]
          simp
        rw [hcard]
        push_cast
        rw [mul_add, Real.exp_add]
      · intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro f hfa hfb
        rcases mem_image.mp hfa with ⟨g₁, _, rfl⟩
        rcases mem_image.mp hfb with ⟨g₂, _, hcons⟩
        exact hab (by simpa using congrArg (fun h => h 0) hcons.symm)
    have hinner : ∀ a ∈ U,
        ∑ g ∈ injTuples (U.erase a) t,
          Real.exp (lam * ((Finset.univ.filter fun i => g i ∈ X').card : ℝ)) ≤
          ((injTuples (U.erase a) t).card : ℝ) *
            Real.exp ((t : ℝ) * pMax * (Real.exp lam - 1)) := by
      intro a ha
      have hcard_er : (U.erase a).card = U.card - 1 := card_erase_of_mem ha
      refine ih (U.erase a) (by omega) ?_
      rw [hcard_er]
      have hsub : ((U.card - 1 : ℕ) : ℝ) - (t : ℝ) + 1 = (U.card : ℝ) - ((t + 1 : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [hsub]
      exact hpMax
    have houter : ∑ a ∈ U, Real.exp (lam * (if a ∈ X' then 1 else 0)) *
        ((injTuples (U.erase a) t).card : ℝ) ≤
        ((injTuples U (t + 1)).card : ℝ) * Real.exp (pMax * (Real.exp lam - 1)) := by
      have hexp_split : ∀ a : Fin n,
          Real.exp (lam * (if a ∈ X' then (1 : ℝ) else 0)) =
            if a ∈ X' then Real.exp lam else 1 := fun a => by split_ifs <;> simp
      have hconst_er : ∀ a ∈ U, (injTuples (U.erase a) t).card =
          (U.card - 1).descFactorial t := fun a ha => by
        rw [card_injTuples, card_erase_of_mem ha]
      have hcard_tot : (injTuples U (t + 1)).card = U.card * (U.card - 1).descFactorial t := by
        rw [card_injTuples, mul_descFactorial_sub_one U.card t hUpos]
      simp_rw [hexp_split]
      have hsum_er : ∑ a ∈ U, (if a ∈ X' then Real.exp lam else (1 : ℝ)) *
          ((injTuples (U.erase a) t).card : ℝ) =
          (((U.card - 1).descFactorial t : ℕ) : ℝ) *
            ∑ a ∈ U, (if a ∈ X' then Real.exp lam else (1 : ℝ)) := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun a ha => ?_
        rw [hconst_er a ha, mul_comm]
      rw [hsum_er, hcard_tot, Nat.cast_mul]
      have hsum_ite : ∑ a ∈ U, (if a ∈ X' then Real.exp lam else (1 : ℝ)) =
          (U.card : ℝ) + ((U ∩ X').card : ℝ) * (Real.exp lam - 1) := by
        have h1 : ∀ a ∈ U, (if a ∈ X' then Real.exp lam else (1 : ℝ)) =
            1 + (if a ∈ X' then Real.exp lam - 1 else 0) := fun a _ => by split_ifs <;> ring
        rw [sum_congr rfl h1, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
        congr 1
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have hfilt_eq : U.filter (· ∈ X') = U ∩ X' := Finset.ext fun a => by simp
        rw [hfilt_eq]
      rw [hsum_ite]
      have hexp_ge0 : 0 ≤ Real.exp lam - 1 := sub_nonneg.mpr (Real.one_le_exp hlam)
      have hUX : ((U ∩ X').card : ℝ) ≤ (X'.card : ℝ) := by
        exact_mod_cast card_le_card inter_subset_right
      have hU_pos : (0 : ℝ) < U.card := by exact_mod_cast hUpos
      have hineq : (U.card : ℝ) + ((U ∩ X').card : ℝ) * (Real.exp lam - 1) ≤
          (U.card : ℝ) * Real.exp (pMax * (Real.exp lam - 1)) := by
        calc (U.card : ℝ) + ((U ∩ X').card : ℝ) * (Real.exp lam - 1)
            ≤ (U.card : ℝ) + (X'.card : ℝ) * (Real.exp lam - 1) := by gcongr
          _ = (U.card : ℝ) * (1 + ((X'.card : ℝ) / (U.card : ℝ)) * (Real.exp lam - 1)) := by
              field_simp
          _ ≤ (U.card : ℝ) * (1 + pMax * (Real.exp lam - 1)) := by gcongr
          _ ≤ (U.card : ℝ) * Real.exp (pMax * (Real.exp lam - 1)) := by
              gcongr
              linarith [Real.add_one_le_exp (pMax * (Real.exp lam - 1))]
      calc (((U.card - 1).descFactorial t : ℕ) : ℝ) *
            ((U.card : ℝ) + ((U ∩ X').card : ℝ) * (Real.exp lam - 1))
          ≤ (((U.card - 1).descFactorial t : ℕ) : ℝ) *
              ((U.card : ℝ) * Real.exp (pMax * (Real.exp lam - 1))) := by gcongr
        _ = (U.card : ℝ) * (((U.card - 1).descFactorial t : ℕ) : ℝ) *
              Real.exp (pMax * (Real.exp lam - 1)) := by ring
    calc ∑ f ∈ injTuples U (t + 1),
          Real.exp (lam * ((Finset.univ.filter fun i => f i ∈ X').card : ℝ))
        = ∑ a ∈ U, Real.exp (lam * (if a ∈ X' then 1 else 0)) *
            ∑ g ∈ injTuples (U.erase a) t,
              Real.exp (lam * ((Finset.univ.filter fun i => g i ∈ X').card : ℝ)) := hsum_eq
      _ ≤ ∑ a ∈ U, Real.exp (lam * (if a ∈ X' then 1 else 0)) *
            (((injTuples (U.erase a) t).card : ℝ) *
              Real.exp ((t : ℝ) * pMax * (Real.exp lam - 1))) := by
            refine sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hinner a ha)
              (Real.exp_pos _).le
      _ = (∑ a ∈ U, Real.exp (lam * (if a ∈ X' then 1 else 0)) *
            ((injTuples (U.erase a) t).card : ℝ)) *
            Real.exp ((t : ℝ) * pMax * (Real.exp lam - 1)) := by
            rw [Finset.sum_mul]
            refine sum_congr rfl fun a _ => by ring
      _ ≤ ((injTuples U (t + 1)).card : ℝ) * Real.exp (pMax * (Real.exp lam - 1)) *
            Real.exp ((t : ℝ) * pMax * (Real.exp lam - 1)) := by
            gcongr
      _ = ((injTuples U (t + 1)).card : ℝ) *
            Real.exp (((t + 1 : ℕ) : ℝ) * pMax * (Real.exp lam - 1)) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            push_cast
            ring

private lemma kSubsets_markov_exp {n t : ℕ} (ht : t ≤ n) (X' : Finset (Fin n))
    {lam pMax K : ℝ} (hlam : 0 ≤ lam)
    (hpMax : (X'.card : ℝ) / ((n : ℝ) - (t : ℝ) + 1) ≤ pMax) :
    (((kSubsets n t).filter fun S => K ≤ ((S ∩ X').card : ℝ)).card : ℝ) / (n.choose t : ℝ) ≤
      Real.exp (- lam * K + t * pMax * (Real.exp lam - 1)) := by
  have hchoose : 0 < (n.choose t : ℝ) := by exact_mod_cast Nat.choose_pos ht
  have hfact : 0 < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
  have hinj_card : ((injTuples (Finset.univ : Finset (Fin n)) t).card : ℝ) =
      (n.choose t : ℝ) * (t.factorial : ℝ) := by
    rw [card_injTuples, card_univ, Fintype.card_fin, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    ring
  have hfilt : ((kSubsets n t).filter fun S => K ≤ ((S ∩ X').card : ℝ)).card * t.factorial =
      ((injTuples Finset.univ t).filter fun f =>
        K ≤ (((Finset.univ.image f) ∩ X').card : ℝ)).card :=
    card_filter_kSubsets_mul_factorial (fun S => K ≤ ((S ∩ X').card : ℝ))
  have hmarkov : (((injTuples Finset.univ t).filter fun f =>
      K ≤ (((Finset.univ.image f) ∩ X').card : ℝ)).card : ℝ) * Real.exp (lam * K) ≤
      ∑ f ∈ injTuples Finset.univ t,
        Real.exp (lam * ((Finset.univ.filter fun i => f i ∈ X').card : ℝ)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun f => K ≤ ((Finset.univ.image f ∩ X').card : ℝ)) (injTuples Finset.univ t))
      fun _ _ _ => (Real.exp_pos _).le)
    refine sum_le_sum fun f hf => ?_
    have hf_mem := mem_filter.mp hf
    have hf_inj := (mem_injTuples.mp hf_mem.1).1
    have hcard_eq : ((Finset.univ.image f) ∩ X').card =
        (Finset.univ.filter fun i => f i ∈ X').card := by
      have himg : (Finset.univ.image f) ∩ X' = (Finset.univ.filter fun i => f i ∈ X').image f := by
        ext x
        simp only [mem_inter, mem_image, mem_univ, true_and, mem_filter]
        exact ⟨fun ⟨⟨i, hi⟩, hx⟩ => ⟨i, hi ▸ hx, hi⟩, fun ⟨i, hi, hix⟩ => ⟨⟨i, hix⟩, hix ▸ hi⟩⟩
      rw [himg, card_image_of_injective _ hf_inj]
    rw [← hcard_eq]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hf_mem.2 hlam)
  have hmgf := sum_exp_injTuples_le (Finset.univ : Finset (Fin n)) X'
    (by simpa using ht) hlam (by simpa using hpMax)
  have hcomb : (((kSubsets n t).filter fun S => K ≤ ((S ∩ X').card : ℝ)).card : ℝ) *
      (t.factorial : ℝ) * Real.exp (lam * K) ≤
      ((n.choose t : ℝ) * (t.factorial : ℝ)) * Real.exp (t * pMax * (Real.exp lam - 1)) := by
    calc (((kSubsets n t).filter fun S => K ≤ ((S ∩ X').card : ℝ)).card : ℝ) *
          (t.factorial : ℝ) * Real.exp (lam * K)
        = (((injTuples Finset.univ t).filter fun f =>
            K ≤ (((Finset.univ.image f) ∩ X').card : ℝ)).card : ℝ) * Real.exp (lam * K) := by
          exact_mod_cast congrArg (fun x : ℕ => (x : ℝ) * Real.exp (lam * K)) hfilt
      _ ≤ ∑ f ∈ injTuples Finset.univ t,
            Real.exp (lam * ((Finset.univ.filter fun i => f i ∈ X').card : ℝ)) := hmarkov
      _ ≤ ((injTuples Finset.univ t).card : ℝ) *
            Real.exp (t * pMax * (Real.exp lam - 1)) := hmgf
      _ = ((n.choose t : ℝ) * (t.factorial : ℝ)) *
            Real.exp (t * pMax * (Real.exp lam - 1)) := by rw [hinj_card]
  have hdiv : (((kSubsets n t).filter fun S => K ≤ ((S ∩ X').card : ℝ)).card : ℝ) *
      Real.exp (lam * K) ≤ (n.choose t : ℝ) * Real.exp (t * pMax * (Real.exp lam - 1)) := by
    nlinarith [hfact]
  rw [div_le_iff₀ hchoose, Real.exp_add, show -lam * K = -(lam * K) by ring, Real.exp_neg]
  rw [← le_div_iff₀ (Real.exp_pos (lam * K)), div_eq_mul_inv] at hdiv
  calc (((kSubsets n t).filter fun S => K ≤ ((S ∩ X').card : ℝ)).card : ℝ)
      ≤ ((n.choose t : ℝ) * Real.exp (t * pMax * (Real.exp lam - 1))) * (Real.exp (lam * K))⁻¹ :=
        hdiv
    _ = (Real.exp (lam * K))⁻¹ * Real.exp (t * pMax * (Real.exp lam - 1)) * (n.choose t : ℝ) := by
        ring

private lemma exp_sub_one_le_add_sq {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    Real.exp lam - 1 ≤ lam + lam ^ 2 := by
  have h := Real.exp_bound (x := lam) (by rw [abs_of_nonneg h0]; exact h1) (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
    Nat.cast_one, div_one, zero_add, Nat.cast_ofNat] at h
  norm_num at h
  have hup := (abs_le.mp h).2
  have hsq : 0 ≤ lam ^ 2 := sq_nonneg lam
  linarith

/-- For `w ∈ (0, 1/2)`, `k ≥ 2`, `2 * k * t ≤ n`, and `X'.card ≤ (k - 1) * t`, the fraction of
`t`-element subsets `S` of `Fin n` with `(S \ X').card < t * w` is at most
`Real.exp (- t * (1 / 2 - w) ^ 2 / 2)`. -/
theorem hypergeometric_tail_lt_half {n k t : ℕ} {w : ℝ} (hk : 2 ≤ k) (_hw0 : 0 < w)
    (hw : w < 1 / 2) (hn : 2 * k * t ≤ n) (X' : Finset (Fin n)) (hX' : X'.card ≤ (k - 1) * t) :
    (((kSubsets n t).filter fun S => ((S \ X').card : ℝ) < t * w).card : ℝ) / (n.choose t : ℝ) ≤
      Real.exp (- (t : ℝ) * (1 / 2 - w) ^ 2 / 2) := by
  have ht : t ≤ n := by nlinarith
  have hpMax : (X'.card : ℝ) / ((n : ℝ) - (t : ℝ) + 1) ≤ 1 / 2 := by
    have hdenom : (0 : ℝ) < (n : ℝ) - (t : ℝ) + 1 := by
      have : (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast ht
      linarith
    rw [div_le_iff₀ hdenom]
    have hX'_r : (X'.card : ℝ) ≤ ((k : ℝ) - 1) * (t : ℝ) := by
      have hk1 : 1 ≤ k := by omega
      have hcast : (((k - 1) * t : ℕ) : ℝ) = ((k : ℝ) - 1) * (t : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub hk1, Nat.cast_one]
      exact_mod_cast (by exact_mod_cast hX' : (X'.card : ℝ) ≤ (((k - 1) * t : ℕ) : ℝ)).trans_eq
        hcast
    have hn_r : 2 * (k : ℝ) * (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  let lam : ℝ := 1 / 2 - w
  have hlam0 : 0 ≤ lam := by simp only [lam]; linarith
  have hlam1 : lam ≤ 1 := by simp only [lam]; linarith
  have hsub : ((kSubsets n t).filter fun S => ((S \ X').card : ℝ) < t * w) ⊆
      ((kSubsets n t).filter fun S => (t : ℝ) * (1 - w) ≤ ((S ∩ X').card : ℝ)) := by
    intro S hS
    rcases mem_filter.mp hS with ⟨hSk, hlt⟩
    have hScard : S.card = t := (mem_powersetCard.mp hSk).2
    have hsplit : (S \ X').card + (S ∩ X').card = S.card := card_sdiff_add_card_inter S X'
    refine mem_filter.mpr ⟨hSk, ?_⟩
    have hsplit_r : ((S \ X').card : ℝ) + ((S ∩ X').card : ℝ) = (t : ℝ) := by
      exact_mod_cast hsplit.trans hScard
    linarith
  calc (((kSubsets n t).filter fun S => ((S \ X').card : ℝ) < t * w).card : ℝ) / (n.choose t : ℝ)
      ≤ (((kSubsets n t).filter fun S => (t : ℝ) * (1 - w) ≤ ((S ∩ X').card : ℝ)).card : ℝ) /
          (n.choose t : ℝ) := by
        gcongr
    _ ≤ Real.exp (- lam * ((t : ℝ) * (1 - w)) + (t : ℝ) * (1 / 2) * (Real.exp lam - 1)) :=
        kSubsets_markov_exp ht X' hlam0 hpMax
    _ ≤ Real.exp (- (t : ℝ) * (1 / 2 - w) ^ 2 / 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hexp : Real.exp lam - 1 ≤ lam + lam ^ 2 := exp_sub_one_le_add_sq hlam0 hlam1
        have hcalc : - lam * ((t : ℝ) * (1 - w)) + (t : ℝ) * (1 / 2) * (lam + lam ^ 2) =
            - (t : ℝ) * (1 / 2 - w) ^ 2 / 2 := by
          simp only [lam]
          ring
        linarith [mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ (t : ℝ) * (1 / 2))]

/-- For `w ∈ (0, 1)`, `k ≥ 2`, `2 * k * t ≤ (1 - w) * n`, and `X'.card ≤ (k - 1) * t`, the
fraction of `t`-element subsets `S` of `Fin n` with `(S \ X').card < t * w` is at most
`Real.exp (- (Real.log (3 / 2) - 1 / 3) * t * (1 - w))`. -/
theorem hypergeometric_tail_slack {n k t : ℕ} {w : ℝ} (hk : 2 ≤ k) (_hw0 : 0 < w)
    (_hw1 : w < 1) (hn : 2 * k * t ≤ (1 - w) * n) (X' : Finset (Fin n))
    (hX' : X'.card ≤ (k - 1) * t) :
    (((kSubsets n t).filter fun S => ((S \ X').card : ℝ) < t * w).card : ℝ) / (n.choose t : ℝ) ≤
      Real.exp (- (Real.log (3 / 2) - 1 / 3) * (t : ℝ) * (1 - w)) := by
  have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have ht_le : 4 * (t : ℝ) ≤ (1 - w) * (n : ℝ) := by
    have : 4 * (t : ℝ) ≤ 2 * (k : ℝ) * (t : ℝ) := by nlinarith [(t.cast_nonneg : (0 : ℝ) ≤ t)]
    exact this.trans hn
  have ht_n : (t : ℝ) ≤ (n : ℝ) / 4 := by nlinarith
  have ht : t ≤ n := by
    have : (t : ℝ) ≤ (n : ℝ) := ht_n.trans (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
    exact_mod_cast this
  have hpMax : (X'.card : ℝ) / ((n : ℝ) - (t : ℝ) + 1) ≤ 2 / 3 * (1 - w) := by
    have hdenom : (0 : ℝ) < (n : ℝ) - (t : ℝ) + 1 := by
      have : (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast ht
      linarith
    rw [div_le_iff₀ hdenom]
    have hX'_r : (X'.card : ℝ) ≤ (k : ℝ) * (t : ℝ) := by
      have : X'.card ≤ k * t := hX'.trans (Nat.mul_le_mul_right t (Nat.sub_le k 1))
      exact_mod_cast this
    have h2 : (X'.card : ℝ) ≤ (1 - w) * (n : ℝ) / 2 := by linarith
    have h3 : (3 : ℝ) / 4 * (n : ℝ) ≤ (n : ℝ) - (t : ℝ) + 1 := by linarith
    calc (X'.card : ℝ) ≤ (1 - w) * (n : ℝ) / 2 := h2
      _ = 2 / 3 * (1 - w) * ((3 / 4) * (n : ℝ)) := by ring
      _ ≤ 2 / 3 * (1 - w) * ((n : ℝ) - (t : ℝ) + 1) := by gcongr
  let lam : ℝ := Real.log (3 / 2)
  have hlam0 : 0 ≤ lam := Real.log_nonneg (by norm_num)
  have hexp_lam : Real.exp lam = 3 / 2 := Real.exp_log (by norm_num)
  have hsub : ((kSubsets n t).filter fun S => ((S \ X').card : ℝ) < t * w) ⊆
      ((kSubsets n t).filter fun S => (t : ℝ) * (1 - w) ≤ ((S ∩ X').card : ℝ)) := by
    intro S hS
    rcases mem_filter.mp hS with ⟨hSk, hlt⟩
    have hScard : S.card = t := (mem_powersetCard.mp hSk).2
    have hsplit : (S \ X').card + (S ∩ X').card = S.card := card_sdiff_add_card_inter S X'
    refine mem_filter.mpr ⟨hSk, ?_⟩
    have hsplit_r : ((S \ X').card : ℝ) + ((S ∩ X').card : ℝ) = (t : ℝ) := by
      exact_mod_cast hsplit.trans hScard
    linarith
  calc (((kSubsets n t).filter fun S => ((S \ X').card : ℝ) < t * w).card : ℝ) / (n.choose t : ℝ)
      ≤ (((kSubsets n t).filter fun S => (t : ℝ) * (1 - w) ≤ ((S ∩ X').card : ℝ)).card : ℝ) /
          (n.choose t : ℝ) := by
        gcongr
    _ ≤ Real.exp (- lam * ((t : ℝ) * (1 - w)) +
          (t : ℝ) * (2 / 3 * (1 - w)) * (Real.exp lam - 1)) :=
        kSubsets_markov_exp ht X' hlam0 hpMax
    _ = Real.exp (- (Real.log (3 / 2) - 1 / 3) * (t : ℝ) * (1 - w)) := by
        congr 1
        rw [hexp_lam]
        simp only [lam]
        ring

end CslibFrontier.Probability
