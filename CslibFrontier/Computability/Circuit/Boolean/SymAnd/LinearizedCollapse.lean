module
-- upstream: candidate

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Depth
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Basic
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.Collapse
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.Mobius
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.Restrict
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Polynomial
import CslibFrontier.Foundations.Data.Polynomial.ModulusAmplifier
import CslibFrontier.Foundations.Data.Polynomial.ParityAmplifier
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linearized `ACC⁰` to `SYM ∘ AND` Collapse

This module formalizes linearized modular-layer collapse for `SYM ∘ AND` circuits over towers of
prime-modulus polynomial layers (`ModPolyLayer`), replacing the quadratic fan-in blowup `F ↦ F²`
per modular layer with linear fan-in growth `F ↦ O(B · p · D · F)` via finite-field linearization
of conjunctions of `MOD_p` indicators.

## Main results

* `linearizedAmplifiedCount_mem_lowDegree`, `linearizedAmplifiedCount_modEq`: degree and
  congruence properties of the linearized amplified count polynomial.
* `eval_linearizedCollapseStep`, `fanIn_linearizedCollapseStep_le`,
  `size_linearizedCollapseStep_le`: single-layer linearized collapse of a `SYM ∘ AND` circuit
  through a prime-modulus polynomial layer.
* `exists_linearized_collapseRun`: iterated linearized collapse across a list of prime-modulus
  polynomial layers.
* `exists_symAnd_linearized_of_acc0`: every depth-`d`, size-`s` `ACC⁰[m]` circuit (`m ≥ 2`
  having `r` distinct prime factors) is equivalent to a `SYM ∘ AND` circuit of fan-in
  `O((B · m · D) ^ (d · (r + 1)) · ℓ)` and size `2 ^ O((B · m · D) ^ (d · (r + 1)) · ℓ)` where
  `ℓ = ⌊log₂(n + s)⌋ + 1`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Boolean

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean BitString Polynomial

/-! ### Part 1: Linearized Collapse of `ModPolyLayer` Towers -/

section LinearizedCollapse

variable {T : Type*} [DecidableEq T]

/-- Finite-field linearization identity over `ℤ` for a prime `p` and a finite set `U`:
if `U` is nonempty and `#U ≤ F`, then
`(p - 1) * p ^ F * 1[∀ t ∈ U, p ∣ z t] =`
`(p - 1) * p ^ F - p ^ (F + 1 - #U) * ∑ c : U → Fin p, 1[p ∤ ∑ t, c t * z t]`. -/
private lemma prime_linearization_indicator {p F : ℕ} (hp : p.Prime)
    {U : Finset T} (hU_ne : U.Nonempty) (hUF : #U ≤ F) (z : T → ℤ) :
    ((p - 1) * p ^ F : ℤ) * (if ∀ t ∈ U, (p : ℤ) ∣ z t then 1 else 0) =
      ((p - 1) * p ^ F : ℤ) -
        (p ^ (F + 1 - #U) : ℤ) *
          ∑ c : U → Fin p,
            if ((∑ t : U, ((c t).val : ℤ) * z t.1) % (p : ℤ) ≠ 0) then (1 : ℤ) else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  split_ifs with hall
  · rw [mul_one]
    have hzero : ∑ c : U → Fin p,
        (if ((∑ t : U, ((c t).val : ℤ) * z t.1) % (p : ℤ) ≠ 0) then (1 : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      have hdvd : (p : ℤ) ∣ ∑ t : U, ((c t).val : ℤ) * z t.1 :=
        Finset.dvd_sum fun t _ => dvd_mul_of_dvd_right (hall t.1 t.2) _
      have hmod : (∑ t : U, ((c t).val : ℤ) * z t.1) % (p : ℤ) = 0 :=
        Int.emod_eq_zero_of_dvd hdvd
      simp only [hmod, ne_eq, not_true_eq_false, ↓reduceIte]
    rw [hzero, mul_zero, sub_zero]
  · rw [mul_zero]
    push Not at hall
    obtain ⟨t₀, ht₀U, ht₀ndvd⟩ := hall
    let t₀' : U := ⟨t₀, ht₀U⟩
    have hcount : (∑ c : U → Fin p,
        if ((∑ t : U, ((c t).val : ℤ) * z t.1) % (p : ℤ) ≠ 0) then (1 : ℤ) else 0) =
        ((p - 1 : ℕ) : ℤ) * (p ^ (#U - 1) : ℤ) := by
      have hz0 : (z t₀ : ZMod p) ≠ 0 := by
        rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
      let rest := {t : U // t ≠ t₀'} → Fin p
      let proj : (U → Fin p) → rest := fun c t => c t.1
      rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := univ) (fun _ _ => mem_univ _)]
      have hfib : ∀ c' : rest,
          ∑ c ∈ univ with proj c = c',
            (if ((∑ t : U, ((c t).val : ℤ) * z t.1) % (p : ℤ) ≠ 0) then (1 : ℤ) else 0) =
          ((p - 1 : ℕ) : ℤ) := by
        intro c'
        let S₀ : ZMod p := ∑ t : {t : U // t ≠ t₀'}, ((c' t).val : ZMod p) * (z t.1.1 : ZMod p)
        have hbij : ∑ c ∈ univ with proj c = c',
            (if ((∑ t : U, ((c t).val : ℤ) * z t.1) % (p : ℤ) ≠ 0) then (1 : ℤ) else 0) =
            ∑ x : ZMod p, if x * (z t₀ : ZMod p) + S₀ ≠ 0 then (1 : ℤ) else 0 := by
          refine Finset.sum_bij (fun c _ => ((c t₀').val : ZMod p)) (fun _ _ => mem_univ _)
            (fun c₁ hc₁ c₂ hc₂ h0 => ?_)
            (fun x _ => ⟨fun t => if h : t = t₀' then ⟨x.val, ZMod.val_lt x⟩ else c' ⟨t, h⟩,
              ?_, by simp⟩)
            (fun c hc => ?_)
          · funext t
            by_cases ht : t = t₀'
            · subst ht
              ext
              have := congrArg ZMod.val h0
              rwa [ZMod.val_natCast_of_lt (c₁ t₀').isLt,
                ZMod.val_natCast_of_lt (c₂ t₀').isLt] at this
            · exact (congrFun (mem_filter.1 hc₁).2 ⟨t, ht⟩).trans
                (congrFun (mem_filter.1 hc₂).2 ⟨t, ht⟩).symm
          · simp only [mem_filter, mem_univ, true_and]
            funext t; simp [proj, t.2]
          · have hproj : proj c = c' := (mem_filter.1 hc).2
            have hiff : ((∑ t : U, ((c t).val : ℤ) * z t.1) % (p : ℤ) ≠ 0) ↔
                ((c t₀').val : ZMod p) * (z t₀ : ZMod p) + S₀ ≠ 0 := by
              rw [ne_eq, ← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
              refine not_congr (iff_of_eq (congrArg (· = 0) ?_))
              rw [Int.cast_sum, ← Finset.add_sum_erase univ _ (mem_univ t₀')]
              simp only [Int.cast_mul, Int.cast_natCast, t₀']
              congr 1
              rw [Finset.sum_subtype (p := fun t => t ≠ t₀') (univ.erase t₀') (fun t => by simp)]
              refine Finset.sum_congr rfl fun t _ => ?_
              have : c t.1 = c' t := congrFun hproj t
              rw [this]
            simp only [hiff]
        rw [hbij]
        let f : ZMod p ≃ ZMod p :=
          { toFun := fun x => x * (z t₀ : ZMod p) + S₀
            invFun := fun y => (y - S₀) * (z t₀ : ZMod p)⁻¹
            left_inv := fun x => by simp [mul_assoc, mul_inv_cancel₀ hz0]
            right_inv := fun y => by simp [mul_assoc, inv_mul_cancel₀ hz0] }
        change ∑ x : ZMod p, (if f x ≠ 0 then (1 : ℤ) else 0) = _
        rw [Equiv.sum_comp f (fun y : ZMod p => if y ≠ 0 then (1 : ℤ) else 0)]
        rw [Finset.sum_boole, Finset.filter_ne', Finset.card_erase_of_mem (mem_univ _),
          Finset.card_univ, ZMod.card]
      have hcard_rest : Fintype.card rest = p ^ (#U - 1) := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe,
          Fintype.card_subtype_eq]
      simp only [hfib, Finset.sum_const, Finset.card_univ, hcard_rest, nsmul_eq_mul, Nat.cast_pow]
      ring
    rw [hcount]
    have hUpos : 1 ≤ #U := Finset.card_pos.2 hU_ne
    have hexp : (F + 1 - #U) + (#U - 1) = F := by omega
    have hp_sub : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := Nat.cast_sub hp.one_lt.le
    rw [hp_sub]
    calc (0 : ℤ) = ((p : ℤ) - 1) * (p : ℤ) ^ F - ((p : ℤ) - 1) * (p : ℤ) ^ F := by ring
      _ = ((p : ℤ) - 1) * (p : ℤ) ^ F -
            (p : ℤ) ^ (F + 1 - #U) * (((p : ℤ) - 1) * (p : ℤ) ^ (#U - 1)) := by
          rw [← mul_left_comm, ← pow_add, hexp]

/-- Linearized modulus-amplified count of `C` after a single prime `ModPolyLayer L`!
Unlike `SymAnd.amplifiedCount`, this applies `parityAmplifier k` ONLY to single linear combinations
of slot polynomials (never multiplying `F` amplified gates together), so its polynomial degree is
at most `(2 * k - 1) * ((L.p - 1) * D)` with NO factor of `F`! -/
@[expose] noncomputable def linearizedAmplifiedCount (C : SymAnd T) (L : ModPolyLayer T)
    (F k : ℕ) (v : T → Bool) : ℤ :=
  (C.gates.map fun S =>
    ∑ U ∈ S.powerset, ((-1 : ℤ) ^ #U) *
      if U = ∅ then ((L.p - 1) * L.p ^ F : ℤ)
      else ((L.p - 1) * L.p ^ F : ℤ) -
        (L.p ^ (F + 1 - #U) : ℤ) *
          ∑ c : U → Fin L.p,
            (1 - (parityAmplifier k).eval
              ((∑ t : U, ((c t).val : ℤ) * L.q t.1 v) ^ (L.p - 1)))).sum

/-- **Key degree bound**: `linearizedAmplifiedCount C L F k` has degree at most
`(2 * k - 1) * ((L.p - 1) * D)` — INDEPENDENT of `F`! -/
theorem linearizedAmplifiedCount_mem_lowDegree (C : SymAnd T) (L : ModPolyLayer T) {D : ℕ}
    (hq : ∀ t, L.q t ∈ lowDegree ℤ T D) (F k : ℕ) :
    linearizedAmplifiedCount C L F k ∈ lowDegree ℤ T ((2 * k - 1) * ((L.p - 1) * D)) := by
  unfold linearizedAmplifiedCount
  refine Multiset.induction_on C.gates (Submodule.zero_mem _) fun S G ih => ?_
  simp only [Multiset.map_cons, Multiset.sum_cons]
  refine Submodule.add_mem _ ?_ ih
  have hsum : (fun v => ∑ U ∈ S.powerset, ((-1 : ℤ) ^ #U) *
      if U = ∅ then ((L.p - 1) * L.p ^ F : ℤ)
      else ((L.p - 1) * L.p ^ F : ℤ) -
        (L.p ^ (F + 1 - #U) : ℤ) *
          ∑ c : U → Fin L.p,
            (1 - (parityAmplifier k).eval
              ((∑ t : U, ((c t).val : ℤ) * L.q t.1 v) ^ (L.p - 1)))) =
      ∑ U ∈ S.powerset, fun v => ((-1 : ℤ) ^ #U) *
      if U = ∅ then ((L.p - 1) * L.p ^ F : ℤ)
      else ((L.p - 1) * L.p ^ F : ℤ) -
        (L.p ^ (F + 1 - #U) : ℤ) *
          ∑ c : U → Fin L.p,
            (1 - (parityAmplifier k).eval
              ((∑ t : U, ((c t).val : ℤ) * L.q t.1 v) ^ (L.p - 1))) := by
    funext v; simp
  rw [hsum]
  refine Submodule.sum_mem _ fun U _ => ?_
  refine Submodule.smul_mem _ ((-1 : ℤ) ^ #U) ?_
  by_cases hU : U = ∅
  · simp only [hU, ↓reduceIte]
    exact const_mem_lowDegree (R := ℤ) _ _
  · simp only [hU, ↓reduceIte]
    refine Submodule.sub_mem _ (const_mem_lowDegree (R := ℤ) _ _) ?_
    refine Submodule.smul_mem _ (L.p ^ (F + 1 - #U) : ℤ) ?_
    have hsum_c : (fun v => ∑ c : U → Fin L.p,
        (1 - (parityAmplifier k).eval
          ((∑ t : U, ((c t).val : ℤ) * L.q t.1 v) ^ (L.p - 1)))) =
        ∑ c : U → Fin L.p, fun v =>
          (1 - (parityAmplifier k).eval
            ((∑ t : U, ((c t).val : ℤ) * L.q t.1 v) ^ (L.p - 1))) := by
      funext v; simp
    rw [hsum_c]
    refine Submodule.sum_mem _ fun c _ => ?_
    refine one_sub_mem_lowDegree (polynomial_eval_mem_lowDegree ?_ (natDegree_parityAmplifier_le k))
    have hlin : (fun v => ∑ t : U, ((c t).val : ℤ) * L.q t.1 v) ∈ lowDegree ℤ T D := by
      have hlin_eq : (fun v => ∑ t : U, ((c t).val : ℤ) * L.q t.1 v) =
          ∑ t : U, fun v => ((c t).val : ℤ) * L.q t.1 v := by funext v; simp
      rw [hlin_eq]
      exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hq t.1)
    exact pow_mem_lowDegree hlin (L.p - 1)

/-- **Correctness modulo `p ^ k`**: `linearizedAmplifiedCount C L F k v` is congruent modulo `p ^ k`
to `(p - 1) * p ^ F * C.count (L.step v)` whenever `C.fanIn ≤ F` and `L.p` is prime. -/
theorem linearizedAmplifiedCount_modEq (C : SymAnd T) (L : ModPolyLayer T) (hp : L.p.Prime)
    {F : ℕ} (hF : C.fanIn ≤ F) (k : ℕ) (v : T → Bool) :
    linearizedAmplifiedCount C L F k v ≡
      (((L.p - 1) * L.p ^ F * C.count (L.step v) : ℕ) : ℤ) [ZMOD ((L.p ^ k : ℕ) : ℤ)] := by
  rw [Nat.cast_mul, C.natCast_count_eq_sum (R := ℤ), ← ZMod.intCast_eq_intCast_iff]
  simp only [linearizedAmplifiedCount, Int.cast_multiset_sum, Multiset.map_map, Function.comp_def,
    Int.cast_mul]
  rw [← Multiset.sum_map_mul_left]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun S hS => ?_)
  have hSF : #S ≤ F := (C.card_le_fanIn hS).trans hF
  have hincl : (((L.p - 1) * L.p ^ F : ℕ) : ℤ) * monomial ℤ S (L.step v) =
      ∑ U ∈ S.powerset, ((-1 : ℤ) ^ #U) *
        if U = ∅ then ((L.p - 1) * L.p ^ F : ℤ)
        else ((L.p - 1) * L.p ^ F : ℤ) -
          (L.p ^ (F + 1 - #U) : ℤ) *
            ∑ c : U → Fin L.p,
              if ((∑ t : U, ((c t).val : ℤ) * L.q t.1 v) % (L.p : ℤ) ≠ 0) then (1 : ℤ) else 0 := by
    have hmon : monomial ℤ S (L.step v) =
        ∑ U ∈ S.powerset, ((-1 : ℤ) ^ #U) * (if ∀ t ∈ U, (L.p : ℤ) ∣ L.q t v then 1 else 0) := by
      have hprod : monomial ℤ S (L.step v) =
          ∏ t ∈ S, (1 - (if (L.p : ℤ) ∣ L.q t v then (1 : ℤ) else 0)) := by
        rw [BitString.monomial]
        refine Finset.prod_congr rfl fun t _ => ?_
        simp only [ModPolyLayer.step, bitVal, Int.dvd_iff_emod_eq_zero]
        by_cases h : L.q t v % (L.p : ℤ) = 0 <;> simp [h]
      rw [hprod, Finset.prod_sub]
      refine Finset.sum_congr rfl fun U _ => ?_
      have hprodU : ∏ t ∈ U, (if (L.p : ℤ) ∣ L.q t v then (1 : ℤ) else 0) =
          if ∀ t ∈ U, (L.p : ℤ) ∣ L.q t v then 1 else 0 := by
        split_ifs with h
        · exact Finset.prod_eq_one fun t ht => by simp [h t ht]
        · push Not at h; obtain ⟨t, ht, hnt⟩ := h
          exact Finset.prod_eq_zero ht (by simp [hnt])
      rw [Finset.prod_const_one, mul_one, hprodU]
    rw [hmon, Finset.mul_sum]
    refine Finset.sum_congr rfl fun U hU => ?_
    have hUF : #U ≤ F := (Finset.card_le_card (mem_powerset.1 hU)).trans hSF
    have hp_cast : (((L.p - 1) * L.p ^ F : ℕ) : ℤ) = ((L.p - 1) * L.p ^ F : ℤ) := by
      push_cast [Nat.cast_sub hp.one_lt.le]; rfl
    rw [hp_cast, mul_left_comm]
    congr 1
    by_cases hUe : U = ∅
    · subst hUe; simp
    · simp only [hUe, ↓reduceIte]
      exact prime_linearization_indicator hp (Finset.nonempty_iff_ne_empty.2 hUe) hUF
        (fun t => L.q t v)
  rw [← Int.cast_mul, hincl, Int.cast_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  simp only [Int.cast_mul]
  congr 1
  by_cases hUe : U = ∅
  · simp [hUe]
  · simp only [hUe, ↓reduceIte, Int.cast_sub, Int.cast_mul, Int.cast_sum]
    congr 2
    refine Finset.sum_congr rfl fun c _ => ?_
    have hmod := Polynomial.one_sub_parityAmplifier_eval_pow_modEq hp k
      (∑ t : U, ((c t).val : ℤ) * L.q t.1 v)
    rw [← Nat.cast_pow] at hmod
    rw [← Int.cast_sub]
    exact (ZMod.intCast_eq_intCast_iff _ _ (L.p ^ k)).2 hmod

/-- **One linearized collapse step**: collapses a single prime `ModPolyLayer L` into a `SymAnd`
circuit with NO multiplicative blowup by `C.fanIn` in the degree! -/
@[expose] noncomputable def linearizedCollapseStep [Fintype T] (C : SymAnd T)
    (L : ModPolyLayer T) (F k D : ℕ) : SymAnd T :=
  SymAnd.ofLowDegree ((2 * k - 1) * ((L.p - 1) * D)) (L.p ^ k)
    (linearizedAmplifiedCount C L F k) (fun z => C.out (z / ((L.p - 1) * L.p ^ F)))

theorem eval_linearizedCollapseStep [Fintype T] (C : SymAnd T)
    (L : ModPolyLayer T) (hp : L.p.Prime) {F D k : ℕ} (hF : C.fanIn ≤ F)
    (hq : ∀ t, L.q t ∈ lowDegree ℤ T D) (hk : (L.p - 1) * L.p ^ F * C.size < L.p ^ k)
    (v : T → Bool) :
    (linearizedCollapseStep C L F k D).eval v = C.eval (L.step v) := by
  rw [linearizedCollapseStep,
    SymAnd.eval_ofLowDegree (linearizedAmplifiedCount_mem_lowDegree C L hq F k) (pow_pos hp.pos k)]
  have h1 : linearizedAmplifiedCount C L F k v % ((L.p ^ k : ℕ) : ℤ) =
      (((L.p - 1) * L.p ^ F * C.count (L.step v) : ℕ) : ℤ) % ((L.p ^ k : ℕ) : ℤ) :=
    linearizedAmplifiedCount_modEq C L hp hF k v
  have hlt : (L.p - 1) * L.p ^ F * C.count (L.step v) < L.p ^ k :=
    (Nat.mul_le_mul_left _ (C.count_le_size _)).trans_lt hk
  rw [h1, ← Int.natCast_mod, Nat.mod_eq_of_lt hlt, Int.toNat_natCast]
  have hpos : 0 < (L.p - 1) * L.p ^ F :=
    Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos F)
  rw [Nat.mul_div_cancel_left _ hpos]
  rfl

theorem fanIn_linearizedCollapseStep_le [Fintype T] (C : SymAnd T)
    (L : ModPolyLayer T) (F k D : ℕ) :
    (linearizedCollapseStep C L F k D).fanIn ≤ (2 * k - 1) * ((L.p - 1) * D) :=
  SymAnd.fanIn_ofLowDegree_le _ _ _ _

theorem size_linearizedCollapseStep_le [Fintype T] (C : SymAnd T)
    (L : ModPolyLayer T) (hp : 0 < L.p) (F k D : ℕ) :
    (linearizedCollapseStep C L F k D).size ≤
      L.p ^ k * (Fintype.card T + 1) ^ ((2 * k - 1) * ((L.p - 1) * D)) :=
  SymAnd.size_ofLowDegree_le _ (pow_pos hp k) _ _

end LinearizedCollapse

section LinearizedCollapseRun

variable {T : Type*}

/-- **Linearized collapse of a tower of modular layers**: each layer multiplies the parameter
`M = log₂(size) + fanIn + 2` by at most `12 * B * P * D`, yielding a SINGLE-EXPONENTIAL
fan-in `(12 * B * P * D) ^ Ls.length * M₀` instead of double-exponential growth. -/
theorem exists_linearized_collapseRun [Fintype T] (C : SymAnd T) (Ls : List (ModPolyLayer T))
    {B P D M₀ : ℕ} (hB : 1 ≤ B) (hP : 2 ≤ P) (hD : 1 ≤ D)
    (hLs : ∀ L ∈ Ls, L.p.Prime ∧ L.p ≤ P ∧ ∀ t, L.q t ∈ lowDegree ℤ T D)
    (hT : Fintype.card T + 1 ≤ 2 ^ B) (hPB : P ≤ 2 ^ B)
    (hF : C.fanIn ≤ M₀) (hS : C.size ≤ 2 ^ M₀) (hM₀ : 1 ≤ M₀) :
    ∃ C' : SymAnd T,
      (∀ v, C'.eval v = C.eval (ModPolyLayer.run Ls v)) ∧
      C'.fanIn ≤ (12 * B * P * D) ^ Ls.length * M₀ ∧
      C'.size ≤ 2 ^ ((12 * B * P * D) ^ Ls.length * M₀) := by
  classical
  induction Ls generalizing C M₀ with
  | nil =>
    exact ⟨C, fun _ => rfl, by simpa using hF, by simpa using hS⟩
  | cons L Ls ih =>
    obtain ⟨hp, hpP, hq⟩ := hLs L List.mem_cons_self
    set k := 2 * M₀ + 2
    have hk : (L.p - 1) * L.p ^ M₀ * C.size < L.p ^ k := by
      have hp_sub : L.p - 1 < L.p := Nat.sub_lt hp.pos Nat.one_pos
      calc (L.p - 1) * L.p ^ M₀ * C.size
          < L.p * L.p ^ M₀ * (C.size + 1) := by
            have h1 : (L.p - 1) * L.p ^ M₀ < L.p * L.p ^ M₀ :=
              Nat.mul_lt_mul_of_pos_right hp_sub (pow_pos hp.pos M₀)
            calc (L.p - 1) * L.p ^ M₀ * C.size
                ≤ (L.p - 1) * L.p ^ M₀ * (C.size + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
              _ < L.p * L.p ^ M₀ * (C.size + 1) :=
                  Nat.mul_lt_mul_of_pos_right h1 (Nat.succ_pos _)
        _ ≤ L.p * L.p ^ M₀ * (2 ^ M₀ + 1) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hS 1)
        _ ≤ L.p * L.p ^ M₀ * (2 ^ (M₀ + 1)) := by
            have : 2 ^ M₀ + 1 ≤ 2 ^ (M₀ + 1) := by
              rw [pow_succ]; have := Nat.one_le_two_pow (n := M₀); omega
            exact Nat.mul_le_mul_left _ this
        _ ≤ L.p * L.p ^ M₀ * (L.p ^ (M₀ + 1)) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp.two_le _)
        _ = L.p ^ k := by rw [← pow_succ', ← pow_add]; congr 1; omega
    set C₁ := linearizedCollapseStep C L M₀ k D
    set M₁ := 12 * B * P * D * M₀
    have hM₁_pos : 1 ≤ M₁ := by
      have h12B : 1 ≤ 12 * B := by omega
      have hPD : 1 ≤ P * D := Nat.mul_pos (by omega) hD
      have h1 : 1 ≤ (12 * B) * (P * D) := Nat.mul_pos h12B hPD
      have h2 : (12 * B) * (P * D) * M₀ = M₁ := by ring
      rw [← h2]; exact Nat.mul_pos h1 hM₀
    have hdeg_le : (2 * k - 1) * ((L.p - 1) * D) ≤ 8 * P * D * M₀ := by
      have hk1 : 2 * k - 1 ≤ 8 * M₀ := by omega
      calc (2 * k - 1) * ((L.p - 1) * D)
          ≤ (8 * M₀) * (P * D) := Nat.mul_le_mul hk1 (Nat.mul_le_mul_right D (by omega))
        _ = 8 * P * D * M₀ := by ring
    have hF₁ : C₁.fanIn ≤ M₁ := by
      refine (fanIn_linearizedCollapseStep_le C L M₀ k D).trans (hdeg_le.trans ?_)
      have h8 : 8 ≤ 12 * B := by omega
      have h1 : 8 * (P * D * M₀) ≤ (12 * B) * (P * D * M₀) := Nat.mul_le_mul_right _ h8
      calc 8 * P * D * M₀ = 8 * (P * D * M₀) := by ring
        _ ≤ (12 * B) * (P * D * M₀) := h1
        _ = M₁ := by ring
    have hS₁ : C₁.size ≤ 2 ^ M₁ := by
      refine (size_linearizedCollapseStep_le C L hp.pos M₀ k D).trans ?_
      have hp2B : L.p ≤ 2 ^ B := hpP.trans hPB
      have h1 : L.p ^ k * (Fintype.card T + 1) ^ ((2 * k - 1) * ((L.p - 1) * D)) ≤
          (2 ^ B) ^ k * (2 ^ B) ^ (8 * P * D * M₀) := by
        exact Nat.mul_le_mul (Nat.pow_le_pow_left hp2B k)
          ((Nat.pow_le_pow_left hT _).trans (Nat.pow_le_pow_right (Nat.one_le_two_pow) hdeg_le))
      refine h1.trans ?_
      rw [← pow_mul, ← pow_mul, ← pow_add]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      have hk_le : k ≤ 4 * M₀ := by omega
      have hBk : B * k ≤ 4 * B * M₀ := by
        calc B * k ≤ B * (4 * M₀) := Nat.mul_le_mul_left B hk_le
          _ = 4 * B * M₀ := by ring
      have hPD : 1 ≤ P * D := Nat.mul_pos (by omega) hD
      have h2 : 4 * B * M₀ ≤ 4 * B * P * D * M₀ := by
        calc 4 * B * M₀ = (4 * B * M₀) * 1 := (mul_one _).symm
          _ ≤ (4 * B * M₀) * (P * D) := Nat.mul_le_mul_left _ hPD
          _ = 4 * B * P * D * M₀ := by ring
      have h3 : B * (8 * P * D * M₀) = 8 * B * P * D * M₀ := by ring
      have h4 : 4 * B * P * D * M₀ + 8 * B * P * D * M₀ = M₁ := by ring
      omega
    obtain ⟨C', hC'eval, hC'F, hC'S⟩ := ih C₁ (fun L' hL' => hLs L' (List.mem_cons_of_mem L hL'))
      hF₁ hS₁ hM₁_pos
    have hpow : (12 * B * P * D) ^ Ls.length * M₁ =
        (12 * B * P * D) ^ (L :: Ls).length * M₀ := by
      rw [List.length_cons, pow_succ]
      simp only [M₁]; ring
    refine ⟨C', fun v => ?_, hC'F.trans_eq hpow, hC'S.trans_eq (by rw [hpow])⟩
    rw [hC'eval, ModPolyLayer.run_cons, eval_linearizedCollapseStep C L hp hF hq hk]

/-! ### Part 2: Chen–Papakonstantinou `ACC⁰[m]`-to-`SYM ∘ AND` Reduction -/

/-- Prime-factor-only version of `ACC0ToSymAnd.macroS`: uses ONLY the `r = m.primeFactors.card`
prime factors of `m` (plus one `MOD_2` combine layer), giving `r + 1` layers per circuit depth
instead of `m + 2`. -/
@[expose] noncomputable def macroSFactors {n g : ℕ} (P : Program Unbounded.extSignature n g)
    (m ℓ : ℕ) : List (ACC0ToSymAnd.SLayer (ACC0ToSymAnd.Seed ℓ) (ACC0ToSymAnd.Slot n g m)) :=
  ⟨2, fun r => ACC0ToSymAnd.combineQ P r⟩ ::
    m.primeFactors.toList.map fun p₀ => ⟨p₀, fun _ => ACC0ToSymAnd.digitQ P p₀⟩

/-- `d` rounds of `macroSFactors`. -/
@[expose] noncomputable def towerSFactors {n g : ℕ} (P : Program Unbounded.extSignature n g)
    (m ℓ : ℕ) : ℕ → List (ACC0ToSymAnd.SLayer (ACC0ToSymAnd.Seed ℓ) (ACC0ToSymAnd.Slot n g m))
  | 0 => []
  | d + 1 => macroSFactors P m ℓ ++ towerSFactors P m ℓ d

private lemma length_towerSFactors {n g : ℕ} (P : Program Unbounded.extSignature n g) (m ℓ d : ℕ) :
    (towerSFactors P m ℓ d).length = d * (m.primeFactors.card + 1) := by
  induction d with
  | zero => simp [towerSFactors]
  | succ d ih =>
    simp only [towerSFactors, List.length_append, macroSFactors, List.length_cons, List.length_map,
      Finset.length_toList, ih]
    ring

private lemma decide_bitVal_emod_aux {p : ℕ} (hp : 1 < p) (b : Bool) :
    decide (bitVal ℤ b % (p : ℤ) ≠ 0) = b := by
  cases b <;> simp only [bitVal]
  · simp
  · simp [Int.emod_eq_of_lt zero_le_one (by exact_mod_cast hp : (1 : ℤ) < p)]

private lemma run_digitQ_eq_iff {n g m : ℕ} (P : Program Unbounded.extSignature n g)
    (ps : List ℕ) (hps : ∀ p ∈ ps, 1 < p) (u : ACC0ToSymAnd.Slot n g m → Bool) :
    (∀ w, ModPolyLayer.run (ps.map fun p₀ =>
        (⟨p₀, ACC0ToSymAnd.digitQ P p₀⟩ : ModPolyLayer (ACC0ToSymAnd.Slot n g m))) u
        (.inl w) = u (.inl w)) ∧
    (∀ k pi,
      ModPolyLayer.run (ps.map fun p₀ =>
          (⟨p₀, ACC0ToSymAnd.digitQ P p₀⟩ : ModPolyLayer (ACC0ToSymAnd.Slot n g m))) u
          (.inr (k, pi)) =
        if (pi.1 : ℕ) ∈ ps ∧ pi ∈ ACC0ToSymAnd.rel m then
          decide (ACC0ToSymAnd.digitPoly (P.lines k) ((pi.1 : ℕ) ^ (pi.2 : ℕ)) u %
            ((pi.1 : ℕ) : ℤ) ≠ 0)
        else u (.inr (k, pi))) := by
  induction ps with
  | nil => simp
  | cons p₀ ps ih =>
    obtain ⟨ihw, iha⟩ := ih fun p hp => hps p (List.mem_cons_of_mem p₀ hp)
    have hp₀ : 1 < p₀ := hps p₀ List.mem_cons_self
    refine ⟨fun w => ?_, fun k pi => ?_⟩
    · simp only [List.map_cons, ModPolyLayer.run_cons, ModPolyLayer.step, ACC0ToSymAnd.digitQ,
        decide_bitVal_emod_aux hp₀, ihw]
    · simp only [List.map_cons, ModPolyLayer.run_cons, ModPolyLayer.step, ACC0ToSymAnd.digitQ,
        List.mem_cons]
      by_cases hpi : (pi.1 : ℕ) = p₀ ∧ pi ∈ ACC0ToSymAnd.rel m
      · rcases hpi with ⟨hp1, hrel⟩
        simp only [hp1, hrel, and_self, ↓reduceIte, true_or]
        have heq : ACC0ToSymAnd.digitPoly (P.lines k) (p₀ ^ (pi.2 : ℕ))
            (ModPolyLayer.run (ps.map fun p =>
              (⟨p, ACC0ToSymAnd.digitQ P p⟩ : ModPolyLayer (ACC0ToSymAnd.Slot n g m))) u) =
            ACC0ToSymAnd.digitPoly (P.lines k) (p₀ ^ (pi.2 : ℕ)) u := by
          simp only [ACC0ToSymAnd.digitPoly, BitString.monomial, ihw]
        rw [heq]
      · simp only [hpi, ↓reduceIte, decide_bitVal_emod_aux hp₀, iha]
        by_cases hrel : pi ∈ ACC0ToSymAnd.rel m
        · have hne : (pi.1 : ℕ) ≠ p₀ := fun h => hpi ⟨h, hrel⟩
          simp [hne, hrel]
        · simp [hrel]

private lemma run_macroSFactors_eq_macroS {n g ℓ : ℕ} (P : Program Unbounded.extSignature n g)
    {m : ℕ} (hm : 0 < m) (r : ACC0ToSymAnd.Seed ℓ) (u : ACC0ToSymAnd.Slot n g m → Bool) :
    ModPolyLayer.run ((macroSFactors P m ℓ).map fun L => L.atSeed r) u =
      ModPolyLayer.run ((ACC0ToSymAnd.macroS P m ℓ).map fun L => L.atSeed r) u := by
  have hps1 : ∀ p ∈ m.primeFactors.toList, 1 < p := fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_toList.1 hp)).one_lt
  have hps2 : ∀ p ∈ ACC0ToSymAnd.primes m, 1 < p := fun p hp =>
    (ACC0ToSymAnd.mem_primes.1 hp).2.one_lt
  have h1 := run_digitQ_eq_iff P m.primeFactors.toList hps1 u
  have h2 := run_digitQ_eq_iff P (ACC0ToSymAnd.primes m) hps2 u
  have hdig_eq :
      ModPolyLayer.run (m.primeFactors.toList.map fun p₀ =>
        (⟨p₀, ACC0ToSymAnd.digitQ P p₀⟩ : ModPolyLayer (ACC0ToSymAnd.Slot n g m))) u =
      ModPolyLayer.run ((ACC0ToSymAnd.primes m).map fun p₀ =>
        (⟨p₀, ACC0ToSymAnd.digitQ P p₀⟩ : ModPolyLayer (ACC0ToSymAnd.Slot n g m))) u := by
    funext s
    cases s with
    | inl w => rw [h1.1 w, h2.1 w]
    | inr kp =>
      rcases kp with ⟨k, pi⟩
      rw [h1.2 k pi, h2.2 k pi]
      by_cases hrel : pi ∈ ACC0ToSymAnd.rel m
      · have hp_pr : (pi.1 : ℕ).Prime := (ACC0ToSymAnd.mem_rel.1 hrel).1
        have hp_dvd : (pi.1 : ℕ) ∣ m :=
          (dvd_pow_self _ (Nat.succ_ne_zero _)).trans (ACC0ToSymAnd.mem_rel.1 hrel).2
        have hmem1 : (pi.1 : ℕ) ∈ m.primeFactors.toList :=
          Finset.mem_toList.2 (Nat.mem_primeFactors.2 ⟨hp_pr, hp_dvd, hm.ne'⟩)
        have hmem2 : (pi.1 : ℕ) ∈ ACC0ToSymAnd.primes m :=
          ACC0ToSymAnd.mem_primes.2 ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hm hp_dvd), hp_pr⟩
        simp [hrel, hmem1, hmem2]
      · simp [hrel]
  have hmap1 : (macroSFactors P m ℓ).map (fun L => L.atSeed r) =
      ⟨2, ACC0ToSymAnd.combineQ P r⟩ ::
        m.primeFactors.toList.map fun p₀ => ⟨p₀, ACC0ToSymAnd.digitQ P p₀⟩ := by
    simp [macroSFactors, ACC0ToSymAnd.SLayer.atSeed, List.map_map, Function.comp_def]
  rw [hmap1, ACC0ToSymAnd.map_atSeed_macroS, ModPolyLayer.run_cons, ModPolyLayer.run_cons, hdig_eq]

private lemma run_towerSFactors_eq_towerS {n g ℓ : ℕ} (P : Program Unbounded.extSignature n g)
    {m : ℕ} (hm : 0 < m) (r : ACC0ToSymAnd.Seed ℓ) (d : ℕ) (u : ACC0ToSymAnd.Slot n g m → Bool) :
    ModPolyLayer.run ((towerSFactors P m ℓ d).map fun L => L.atSeed r) u =
      ModPolyLayer.run ((ACC0ToSymAnd.towerS P m ℓ d).map fun L => L.atSeed r) u := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [towerSFactors, ACC0ToSymAnd.towerS, List.map_append, ModPolyLayer.run_append, ih]
    exact run_macroSFactors_eq_macroS P hm r _

private lemma mem_macroSFactors_of_mem_towerSFactors {n g ℓ : ℕ}
    (P : Program Unbounded.extSignature n g) {m d : ℕ}
    {L : ACC0ToSymAnd.SLayer (ACC0ToSymAnd.Seed ℓ) (ACC0ToSymAnd.Slot n g m)}
    (hL : L ∈ towerSFactors P m ℓ d) : L ∈ macroSFactors P m ℓ := by
  induction d with
  | zero => simp [towerSFactors] at hL
  | succ d ih =>
    simp only [towerSFactors, List.mem_append] at hL
    exact hL.elim id ih

/-- **Chen–Papakonstantinou `ACC⁰[m]`-to-`SYM ∘ AND` Theorem**: Every depth-`d`, size-`s`
`ACC⁰[m]` circuit (`m ≥ 2`, with `r = m.primeFactors.card` distinct prime factors) on `n` inputs
is equivalent to a `SYM ∘ AND` circuit of size at most
`2 ^ ((12 * B * m * D) ^ (d * (r + 1)) * (2 * ℓ + 2))` where `ℓ = log₂(n + s) + 1`,
`B = 3 * ℓ + 2 * (m + 1) + 4`, `D = 2 * ℓ + 2 + (m + 1) ^ 2`.
In particular, the exponent of `log₂(n + s)` is linear in `r * d`. -/
theorem exists_symAnd_linearized_of_acc0 {n : ℕ} (C : Circuit Unbounded.extSignature n 1)
    {m : ℕ} (hm : 2 ≤ m) :
    let ℓ := Nat.log 2 (n + C.size) + 1
    let B := 3 * ℓ + 2 * (m + 1) + 4
    let D := 2 * ℓ + 2 + (m + 1) ^ 2
    ∃ C' : SymAnd (Fin n),
      C'.eval = (fun x => C.eval (Unbounded.extInterpretation (modGate m)) x 0) ∧
      C'.fanIn ≤ (12 * B * m * D) ^ (C.depth * (m.primeFactors.card + 1)) * (2 * ℓ + 2) ∧
      C'.size ≤ 2 ^ ((12 * B * m * D) ^ (C.depth * (m.primeFactors.card + 1)) * (2 * ℓ + 2)) := by
  set ℓ := Nat.log 2 (n + C.size) + 1
  set B := 3 * ℓ + 2 * (m + 1) + 4
  set D := 2 * ℓ + 2 + (m + 1) ^ 2
  have hm_pos : 0 < m := by omega
  have hN : n + C.size < 2 ^ ℓ := Nat.lt_pow_succ_log_self one_lt_two _
  let Ls := (towerSFactors C.program m ℓ C.depth).map ACC0ToSymAnd.SLayer.lift
  have hLs : ∀ L ∈ Ls, L.p.Prime ∧ L.p ≤ m ∧
      ∀ t, L.q t ∈ lowDegree ℤ (ACC0ToSymAnd.Seed ℓ × ACC0ToSymAnd.Slot n C.size m) D := by
    intro L hL
    obtain ⟨L₀, hL₀, rfl⟩ := List.mem_map.1 hL
    have hL₀' := mem_macroSFactors_of_mem_towerSFactors C.program hL₀
    simp only [macroSFactors, List.mem_cons, List.mem_map] at hL₀'
    rcases hL₀' with rfl | ⟨p₀, hp₀, rfl⟩
    · refine ⟨Nat.prime_two, hm, ACC0ToSymAnd.SLayer.lift_mem_lowDegree _ fun r s =>
        ACC0ToSymAnd.combineQ_mem_lowDegree C.program r s⟩
    · have hp : p₀.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_toList.1 hp₀)
      have hp_le : p₀ ≤ m :=
        Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_primeFactors (Finset.mem_toList.1 hp₀))
      have hmD : m ≤ D := by
        have : m ≤ (m + 1) ^ 2 := by nlinarith
        omega
      exact ⟨hp, hp_le, ACC0ToSymAnd.SLayer.lift_mem_lowDegree _ fun _ s =>
        lowDegree_mono hmD (ACC0ToSymAnd.digitQ_mem_lowDegree C.program hm_pos p₀ s)⟩
  have hT : Fintype.card (ACC0ToSymAnd.Seed ℓ × ACC0ToSymAnd.Slot n C.size m) + 1 ≤ 2 ^ B := by
    have hslot : Fintype.card (ACC0ToSymAnd.Slot n C.size m) =
        n + C.size + C.size * (m + 1) ^ 2 := by
      simp [ACC0ToSymAnd.Slot, Fintype.card_sum, Wire.card, Fintype.card_prod, Fintype.card_fin, sq]
    have hm_pow : (m + 1) ^ 2 + 1 ≤ 2 ^ (2 * (m + 1)) := by
      have h1 : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
      have h2 : (m + 1) ^ 2 + 1 ≤ (2 ^ (m + 1)) ^ 2 := by nlinarith
      simpa [← pow_mul, Nat.mul_comm] using h2
    have hslot_lt : n + C.size + C.size * (m + 1) ^ 2 < 2 ^ ℓ * 2 ^ (2 * (m + 1)) := by
      have hle : n + C.size + C.size * (m + 1) ^ 2 ≤ (n + C.size) * ((m + 1) ^ 2 + 1) := by
        nlinarith
      calc n + C.size + C.size * (m + 1) ^ 2
          ≤ (n + C.size) * ((m + 1) ^ 2 + 1) := hle
        _ < 2 ^ ℓ * ((m + 1) ^ 2 + 1) := Nat.mul_lt_mul_of_pos_right hN (by positivity)
        _ ≤ 2 ^ ℓ * 2 ^ (2 * (m + 1)) := Nat.mul_le_mul_left _ hm_pow
    rw [Fintype.card_prod, hslot, Cslib.BinaryField.card (by omega)]
    have hlt : 2 ^ (2 * ℓ + 2) * (n + C.size + C.size * (m + 1) ^ 2) <
        2 ^ (2 * ℓ + 2) * (2 ^ ℓ * 2 ^ (2 * (m + 1))) :=
      Nat.mul_lt_mul_of_pos_left hslot_lt (Nat.two_pow_pos _)
    have heq : 2 ^ (2 * ℓ + 2) * (2 ^ ℓ * 2 ^ (2 * (m + 1))) = 2 ^ (3 * ℓ + 2 * (m + 1) + 2) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [heq] at hlt
    have hleB : 2 ^ (3 * ℓ + 2 * (m + 1) + 2) ≤ 2 ^ B :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hmB : m ≤ 2 ^ B := by
    have : m < 2 ^ m := Nat.lt_two_pow_self
    exact this.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  let topC := ACC0ToSymAnd.top ℓ (Sum.inl (C.outputs 0) : ACC0ToSymAnd.Slot n C.size m)
  have hF0 : topC.fanIn ≤ 2 * ℓ + 2 := (ACC0ToSymAnd.fanIn_top_le _).trans (by omega)
  have hS0 : topC.size ≤ 2 ^ (2 * ℓ + 2) := by
    rw [ACC0ToSymAnd.size_top, Cslib.BinaryField.card (by omega)]
  obtain ⟨C₁, hC₁eval, hC₁F, hC₁S⟩ :=
    exists_linearized_collapseRun topC Ls (by omega) hm (by omega) hLs hT hmB hF0 hS0 (by omega)
  have hlen : Ls.length = C.depth * (m.primeFactors.card + 1) := by
    simp [Ls, length_towerSFactors]
  rw [hlen] at hC₁F hC₁S
  refine ⟨C₁.restrict ACC0ToSymAnd.slotInput, funext fun x => ?_,
    (SymAnd.fanIn_restrict_le _ _).trans hC₁F, (SymAnd.size_restrict_le _ _).trans hC₁S⟩
  rw [SymAnd.eval_restrict, hC₁eval, ACC0ToSymAnd.eval_top]
  refine ACC0ToSymAnd.decide_majority (fun r => ACC0ToSymAnd.Good C.program m x r) _ _
    (fun r hr => ?_) ?_
  · simp only [Ls, ACC0ToSymAnd.SLayer.run_lift, ACC0ToSymAnd.slotInput_elim,
      run_towerSFactors_eq_towerS C.program hm_pos r C.depth]
    exact ACC0ToSymAnd.wiresOK_run_towerS C.program hm_pos x hr C.depth _
      (C.outputDepths_le_depth 0)
  · linarith only [ACC0ToSymAnd.card_not_good_le (ℓ := ℓ) C.program m x,
      ACC0ToSymAnd.four_mul_lt_card_seed (ℓ := ℓ) (g := C.size) hN]

end LinearizedCollapseRun

end CslibFrontier.Computability.Circuit.Boolean
