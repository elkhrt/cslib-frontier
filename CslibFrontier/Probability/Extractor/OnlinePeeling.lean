module

public import CslibFrontier.Probability.Extractor.AllScalesCondenser
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Evaluation Fingerprints and Online Monotone Peeling

Provides two combinatorial building blocks for list-decodable compression and recovery:

1. **Polynomial evaluation fingerprints** `polyFP` / `polyFPBits` over the explicit binary
   trinomial fields `Cslib.TrinomialField a` (degree `2 * 3 ^ a`), computed in polynomial time via
   `hornerBits`, with collision probability at most `n / 2 ^ (2 * 3 ^ a)` for distinct `n`-bit
   strings.
2. **Online monotone layer peeling** `peelStep` / `peelRun`: given any all-scales condenser
   `C : BitString n → BitString d → BitString L` with entropy loss `loss` and any duplicate-free
   list `ys` of at most `2 ^ m` length-`n` strings containing `x`, online peeling into `m + 1`
   monotone layers followed by polynomial fingerprinting recovers `x` with probability at least
   `1 - 2 ^ (-eLog)` over uniform independent `(s, α)`.

## Main definitions

* `CslibFrontier.Probability.Extractor.fpExp`, `fpLimb`, `fpWidth`: trinomial-field fingerprint
  width
  parameters.
* `CslibFrontier.Probability.Extractor.polyFP`, `polyFPBits`: mathematical and bit-list polynomial
  evaluation fingerprints over `TrinomialField a`.
* `CslibFrontier.Probability.Extractor.peelBucketCount`, `peelBadSeedCount`, `peelFindLayer`,
  `peelLayersStep`, `peelStep`, `peelRun`: online monotone peeling and recovery.

## Main results

* `CslibFrontier.Probability.Extractor.card_polyFP_collision_le`: at most `n` colliding evaluation
  points
  for distinct `n`-bit strings.
* `CslibFrontier.Probability.Extractor.computableInPolyTime_polyFPBits`,
  `computableInPolyTime_fpLimb`,
  `computableInPolyTime_fpWidth`: polynomial-time certificates.
* `CslibFrontier.Probability.Extractor.peelRun_prefix_mono`: prefix stability of online peeling
  search.
* `CslibFrontier.Probability.Extractor.peelRun_good_recovery`: high-probability recovery theorem
  under any
  all-scales condenser.
-/

public section

namespace CslibFrontier.Probability.Extractor

open CslibFrontier.Foundations.FieldTheory.Finite

open Cslib Cslib.BinaryField Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open Finset Polynomial Turing.MultiTapeTM ComputableInPolyTime
open scoped NNReal

attribute [local irreducible] ComputableInPolyTime

/-! ### 1. Polynomial evaluation fingerprints over `TrinomialField a` -/

/-- Trinomial-field exponent `a = ⌈log₃(w + 1)⌉` for desired fingerprint parameter `w`. -/
@[expose] def fpExp (w : ℕ) : ℕ :=
  Nat.clog 3 (w + 1)

/-- Trinomial limb `r = 3 ^ fpExp w` for desired fingerprint parameter `w`. -/
@[expose] def fpLimb (w : ℕ) : ℕ :=
  3 ^ fpExp w

/-- Fingerprint bit width `2 * fpLimb w = 2 * 3 ^ fpExp w`. -/
@[expose] def fpWidth (w : ℕ) : ℕ :=
  2 * fpLimb w

/-- `1 ≤ fpLimb w` for all `w`. -/
theorem one_le_fpLimb (w : ℕ) : 1 ≤ fpLimb w :=
  Nat.one_le_pow _ 3 (by decide)

/-- `fpLimb w = 3 ^ fpExp w`. -/
theorem fpLimb_eq_three_pow (w : ℕ) : fpLimb w = 3 ^ fpExp w := rfl

/-- `fpWidth w = 2 * 3 ^ fpExp w`. -/
theorem fpWidth_eq_two_mul_three_pow (w : ℕ) : fpWidth w = 2 * 3 ^ fpExp w := rfl

/-- Lower bound `2 * w + 2 ≤ fpWidth w`. -/
theorem fpWidth_ge (w : ℕ) : 2 * w + 2 ≤ fpWidth w := by
  have h : w + 1 ≤ 3 ^ Nat.clog 3 (w + 1) := Nat.le_pow_clog (by decide) (w + 1)
  unfold fpWidth fpLimb fpExp
  omega

/-- Upper bound `fpWidth w ≤ 6 * w + 6`. -/
theorem fpWidth_le (w : ℕ) : fpWidth w ≤ 6 * w + 6 := by
  unfold fpWidth fpLimb fpExp
  by_cases hw : w = 0
  · subst hw; decide
  · have h1 : 1 < w + 1 := by omega
    have hc1 : 1 ≤ Nat.clog 3 (w + 1) := Nat.clog_pos (by decide) h1
    have hlt : 3 ^ (Nat.clog 3 (w + 1) - 1) < w + 1 := by
      simpa only [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self 3 h1
    have hpow : 3 ^ Nat.clog 3 (w + 1) = 3 * 3 ^ (Nat.clog 3 (w + 1) - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hc1, pow_succ']
    omega

/-- `fpLimb` is computable in polynomial time on unary input. -/
@[fun_prop]
theorem computableInPolyTime_fpLimb : ComputableInPolyTime fpLimb encUnary encUnary := by
  unfold fpLimb fpExp
  exact unary_pow_clog_const (by fun_prop) 3 3

/-- `fpWidth` is computable in polynomial time on unary input. -/
@[fun_prop]
theorem computableInPolyTime_fpWidth : ComputableInPolyTime fpWidth encUnary encUnary := by
  unfold fpWidth
  exact unary_mul' (const 2) computableInPolyTime_fpLimb

/-- Bit-list polynomial evaluation fingerprint of `x` at `α` using trinomial limb `r`. -/
@[expose] def polyFPBits (r : ℕ) (x α : List Bool) : List Bool :=
  hornerBits (trinomialTableOfLimb r) (x.map fun b => [b]) α

/-- Length of `polyFPBits r x α` equals `2 * r` whenever `1 ≤ r`. -/
theorem length_polyFPBits {r : ℕ} (hr : 1 ≤ r) (x α : List Bool) :
    (polyFPBits r x α).length = 2 * r := by
  rw [polyFPBits, length_hornerBits, length_trinomialTableOfLimb hr]

/-- Mathematical polynomial evaluation fingerprint over `TrinomialField a`. -/
@[expose] noncomputable def polyFP (a : ℕ) {n : ℕ} (x : BitString n)
    (α : BitString (2 * 3 ^ a)) : BitString (2 * 3 ^ a) :=
  TrinomialField.equivBits a
    (∑ i : Fin n, (if x i then (1 : TrinomialField a) else 0) *
      ((TrinomialField.equivBits a).symm α) ^ i.1)

private theorem fieldOfBits_singleton_trinomial (a : ℕ) (b : Bool) :
    fieldOfBits (TrinomialField.basis a) [b] = if b then (1 : TrinomialField a) else 0 := by
  rw [fieldOfBits, BinaryField.ofBits]
  have h0 : 0 < 2 * 3 ^ a := by have := Nat.one_le_pow a 3 (by decide); omega
  rw [Finset.sum_eq_single (⟨0, h0⟩ : Fin (2 * 3 ^ a))]
  · have hb0 : TrinomialField.basis a ⟨0, h0⟩ = 1 := by
      rw [TrinomialField.basis_apply a ⟨0, h0⟩, pow_zero]
    rw [hb0]
    cases b <;> simp [bitEquiv_symm_false, bitEquiv_symm_true]
  · intro j _ hj
    have hjpos : 0 < j.1 := by
      by_contra h
      exact hj (Fin.ext (by change j.1 = 0; omega))
    have hget : ([b]).getD j.1 false = false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
    rw [hget, bitEquiv_symm_false, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact agreement between `polyFPBits (3 ^ a)` and `polyFP a` on `List.ofFn`. -/
theorem polyFPBits_ofFn (a : ℕ) {n : ℕ} (x : BitString n) (α : BitString (2 * 3 ^ a)) :
    polyFPBits (3 ^ a) (List.ofFn x) (List.ofFn α) = List.ofFn (polyFP a x α) := by
  have hr : 1 ≤ 3 ^ a := Nat.one_le_pow a 3 (by decide)
  apply List.ext_getElem (by simp [length_polyFPBits hr])
  intro j hj hj'
  have hj_lt : j < 2 * 3 ^ a := by simpa [length_polyFPBits hr] using hj
  rw [List.getElem_ofFn]
  have hhorner := fieldOfBits_hornerBits (isMulTable_trinomialTable a)
    ((List.ofFn x).map fun b => [b]) (List.ofFn α)
  have hcoord := equivBits_fieldOfBits_trinomial a
    (polyFPBits (3 ^ a) (List.ofFn x) (List.ofFn α)) ⟨j, hj_lt⟩
  have hget : (polyFPBits (3 ^ a) (List.ofFn x) (List.ofFn α)).getD j false =
      (polyFPBits (3 ^ a) (List.ofFn x) (List.ofFn α))[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  rw [← hget, ← hcoord]
  change TrinomialField.equivBits a
      (fieldOfBits (TrinomialField.basis a)
        (hornerBits (trinomialTable a) ((List.ofFn x).map fun b => [b]) (List.ofFn α))) ⟨j, hj_lt⟩ =
    polyFP a x α ⟨j, hj_lt⟩
  rw [hhorner, fieldOfBits_trinomial_ofFn]
  unfold polyFP
  refine congrArg (fun z => TrinomialField.equivBits a z ⟨j, hj_lt⟩) ?_
  have hlen : ((List.ofFn x).map fun b => [b]).length = n := by simp
  refine Finset.sum_bij (fun (i : Fin ((List.ofFn x).map fun b => [b]).length) _ =>
      (⟨i.1, by omega⟩ : Fin n))
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
    (fun i _ => ⟨⟨i.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun i _ => ?_
  have hi_n : i.1 < n := by omega
  have hget_c : ((List.ofFn x).map fun b => [b])[i.1] = [x ⟨i.1, hi_n⟩] := by simp
  rw [hget_c, fieldOfBits_singleton_trinomial]

/-- **Polynomial fingerprint collision bound**: for any distinct `x, y : BitString n`, at most `n`
evaluation points `α : BitString (2 * 3 ^ a)` satisfy `polyFP a x α = polyFP a y α`. -/
theorem card_polyFP_collision_le (a : ℕ) {n : ℕ} {x y : BitString n} (hxy : x ≠ y) :
    (Finset.univ.filter fun α : BitString (2 * 3 ^ a) => polyFP a x α = polyFP a y α).card ≤ n := by
  let p : Polynomial (TrinomialField a) :=
    ∑ i : Fin n, Polynomial.C
      ((if x i then (1 : TrinomialField a) else 0) -
        (if y i then (1 : TrinomialField a) else 0)) * Polynomial.X ^ i.1
  have hp_eval : ∀ z : TrinomialField a,
      p.eval z =
        (∑ i : Fin n, (if x i then (1 : TrinomialField a) else 0) * z ^ i.1) -
        (∑ i : Fin n, (if y i then (1 : TrinomialField a) else 0) * z ^ i.1) := by
    intro z
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hp_coeff : ∀ i : Fin n,
      p.coeff i.1 =
        (if x i then (1 : TrinomialField a) else 0) -
        (if y i then (1 : TrinomialField a) else 0) := by
    intro i
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : i.1 ≠ j.1 := fun h => hji (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hp_ne : p ≠ 0 := by
    intro hp0
    apply hxy
    funext i
    have hc := hp_coeff i
    rw [hp0, Polynomial.coeff_zero] at hc
    cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hc ⊢
  have hp_deg : p.natDegree < n := by
    have hle : p.natDegree ≤ n - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_X_pow_le i.1).trans (by omega))
    have hn_pos : 0 < n := by
      by_contra h0
      apply hxy; funext i; exact absurd i.2 (by omega)
    omega
  have hsub : (Finset.univ.filter fun α : BitString (2 * 3 ^ a) =>
        polyFP a x α = polyFP a y α).image (TrinomialField.equivBits a).symm ⊆
      p.roots.toFinset := by
    intro z hz
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨α, hα, rfl⟩ := hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot, hp_eval]
    have hinj := (TrinomialField.equivBits a).injective hα
    exact sub_eq_zero.mpr hinj
  calc (Finset.univ.filter fun α : BitString (2 * 3 ^ a) => polyFP a x α = polyFP a y α).card
      = ((Finset.univ.filter fun α : BitString (2 * 3 ^ a) =>
          polyFP a x α = polyFP a y α).image (TrinomialField.equivBits a).symm).card :=
        (Finset.card_image_of_injective _ (TrinomialField.equivBits a).symm.injective).symm
    _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p
    _ ≤ n := hp_deg.le

/-- `polyFPBits` is computable in polynomial time uniformly in unary `r` and `(x, α)`. -/
@[fun_prop]
theorem computableInPolyTime_polyFPBits :
    ComputableInPolyTime
      (fun p : ℕ × (List Bool × List Bool) => polyFPBits p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBits := by
  unfold polyFPBits
  set encIn := encPair encUnary (encPair encBits encBits)
  have hr : ComputableInPolyTime (fun p : ℕ × (List Bool × List Bool) => p.1) encIn encUnary := by
    fun_prop
  have hx : ComputableInPolyTime (fun p : ℕ × (List Bool × List Bool) => p.2.1) encIn encBits := by
    fun_prop
  have hα : ComputableInPolyTime (fun p : ℕ × (List Bool × List Bool) => p.2.2) encIn encBits := by
    fun_prop
  have htab : ComputableInPolyTime (fun p : ℕ × (List Bool × List Bool) => trinomialTableOfLimb p.1)
      encIn encTable := computableInPolyTime_trinomialTableOfLimb.comp hr
  have hcoeffs : ComputableInPolyTime
      (fun p : ℕ × (List Bool × List Bool) => p.2.1.map fun b => [b]) encIn (encList encBits) := by
    have hmap : ComputableInPolyTime (fun l : List Bool => l.map fun b => [b])
        encBits (encList encBits) := by
      have hsingle : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits :=
        of_finite _
      have hbitsList := (bits_encList_polyTime encBool).1
      exact (map hsingle).comp hbitsList
    exact hmap.comp hx
  simpa only [Function.comp_def] using
    computableInPolyTime_hornerBits.comp ((htab.prod hα).prod hcoeffs)

/-! ### 2. Online monotone peeling into `m + 1` layers -/

/-- Number of strings in `layer` hashing to `v` under seed `s` for condenser `Cbits`. -/
@[expose] def peelBucketCount (Cbits : List Bool → List Bool → List Bool)
    (layer : List (List Bool)) (s v : List Bool) : ℕ :=
  (layer.filter fun z => decide (Cbits z s = v)).length

/-- Number of seeds `s' ∈ seeds` whose bucket `(s', Cbits y s')` in `layer` has size `≥ B`. -/
@[expose] def peelBadSeedCount (Cbits : List Bool → List Bool → List Bool)
    (seeds : List (List Bool)) (B : ℕ) (y : List Bool) (layer : List (List Bool)) : ℕ :=
  (seeds.filter fun s' => decide (B ≤ peelBucketCount Cbits layer s' (Cbits y s'))).length

/-- Smallest layer index `j < layers.length` where `< 2^d / 2^(eLog + 2)` seeds are full for `y`. -/
@[expose] def peelFindLayer (Cbits : List Bool → List Bool → List Bool)
    (seeds : List (List Bool)) (B eLog d : ℕ) (y : List Bool)
    (layers : List (List (List Bool))) : Option ℕ :=
  (List.range layers.length).find? fun j =>
    decide (peelBadSeedCount Cbits seeds B y (layers.getD j []) * 2 ^ (eLog + 2) < 2 ^ d)

/-- Pure online layering step (independent of the target `(s, v, α, fp)`). -/
@[expose] def peelLayersStep (Cbits : List Bool → List Bool → List Bool)
    (seeds : List (List Bool)) (B eLog d : ℕ)
    (layers : List (List (List Bool))) (y : List Bool) : List (List (List Bool)) :=
  match peelFindLayer Cbits seeds B eLog d y layers with
  | none => layers
  | some j => layers.set j (layers.getD j [] ++ [y])

/-- Online peeling search step with target `(s, v, α, fp)` and early stopping on first match. -/
@[expose] def peelStep (Cbits fpBits : List Bool → List Bool → List Bool)
    (seeds : List (List Bool)) (B eLog d : ℕ) (s v α fp : List Bool)
    (st : List (List (List Bool)) × Option (List Bool)) (y : List Bool) :
    List (List (List Bool)) × Option (List Bool) :=
  match st.2 with
  | some _ => st
  | none =>
    match peelFindLayer Cbits seeds B eLog d y st.1 with
    | none => st
    | some j =>
      let L := st.1.getD j []
      let st' := st.1.set j (L ++ [y])
      if decide (Cbits y s = v) && decide (peelBucketCount Cbits L s v < B) &&
          decide (fpBits y α = fp) then
        (st', some y)
      else
        (st', none)

/-- Run online peeling search over an enumerated list `ys` into `m + 1` layers. -/
@[expose] def peelRun (Cbits fpBits : List Bool → List Bool → List Bool)
    (seeds : List (List Bool)) (m B eLog d : ℕ) (s v α fp : List Bool)
    (ys : List (List Bool)) : Option (List Bool) :=
  (ys.foldl (peelStep Cbits fpBits seeds B eLog d s v α fp)
    (List.replicate (m + 1) [], none)).2

/-- Filter-length characterization of `peelBucketCount`. -/
theorem peelBucketCount_eq_length_filter (Cbits : List Bool → List Bool → List Bool)
    (layer : List (List Bool)) (s v : List Bool) :
    peelBucketCount Cbits layer s v = (layer.filter fun z => decide (Cbits z s = v)).length := rfl

/-- Filter-length characterization of `peelBadSeedCount`. -/
theorem peelBadSeedCount_eq_length_filter (Cbits : List Bool → List Bool → List Bool)
    (seeds : List (List Bool)) (B : ℕ) (y : List Bool) (layer : List (List Bool)) :
    peelBadSeedCount Cbits seeds B y layer =
      (seeds.filter fun s' => decide (B ≤ peelBucketCount Cbits layer s' (Cbits y s'))).length :=
  rfl

/-- `List.find?` characterization of `peelFindLayer`. -/
theorem peelFindLayer_eq_find? (Cbits : List Bool → List Bool → List Bool)
    (seeds : List (List Bool)) (B eLog d : ℕ) (y : List Bool)
    (layers : List (List (List Bool))) :
    peelFindLayer Cbits seeds B eLog d y layers =
      (List.range layers.length).find? fun j =>
        decide (peelBadSeedCount Cbits seeds B y (layers.getD j []) * 2 ^ (eLog + 2) < 2 ^ d) := rfl

/-- `peelStep` preserves a previously found string `some z`. -/
theorem peelStep_some (Cbits fpBits : List Bool → List Bool → List Bool)
    (seeds : List (List Bool)) (B eLog d : ℕ) (s v α fp : List Bool)
    (layers : List (List (List Bool))) (z y : List Bool) :
    peelStep Cbits fpBits seeds B eLog d s v α fp (layers, some z) y = (layers, some z) := rfl

/-- `peelStep` when no string has been found yet. -/
theorem peelStep_none (Cbits fpBits : List Bool → List Bool → List Bool)
    (seeds : List (List Bool)) (B eLog d : ℕ) (s v α fp : List Bool)
    (layers : List (List (List Bool))) (y : List Bool) :
    peelStep Cbits fpBits seeds B eLog d s v α fp (layers, none) y =
      match peelFindLayer Cbits seeds B eLog d y layers with
      | none => (layers, none)
      | some j =>
        let L := layers.getD j []
        let st' := layers.set j (L ++ [y])
        if decide (Cbits y s = v) && decide (peelBucketCount Cbits L s v < B) &&
            decide (fpBits y α = fp) then
          (st', some y)
        else
          (st', none) := rfl

/-- Fold characterization of `peelRun`. -/
theorem peelRun_eq_foldl_snd (Cbits fpBits : List Bool → List Bool → List Bool)
    (seeds : List (List Bool)) (m B eLog d : ℕ) (s v α fp : List Bool)
    (ys : List (List Bool)) :
    peelRun Cbits fpBits seeds m B eLog d s v α fp ys =
      (ys.foldl (peelStep Cbits fpBits seeds B eLog d s v α fp)
        (List.replicate (m + 1) [], none)).2 := rfl

/-- Once `peelStep` reaches `some z`, further elements leave the state unchanged. -/
private theorem foldl_peelStep_of_some (Cbits fpBits : List Bool → List Bool → List Bool)
    (seeds : List (List Bool)) (B eLog d : ℕ) (s v α fp : List Bool)
    (layers : List (List (List Bool))) (z : List Bool) (ys : List (List Bool)) :
    (ys.foldl (peelStep Cbits fpBits seeds B eLog d s v α fp) (layers, some z)).2 = some z := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simpa [peelStep] using ih

/-- **Prefix stability of `peelRun`**: if `ys₁ <+: ys₂` and `peelRun` finds `some z` on `ys₁`, then
it returns the exact same `some z` on `ys₂`. -/
theorem peelRun_prefix_mono (Cbits fpBits : List Bool → List Bool → List Bool)
    (seeds : List (List Bool)) (m B eLog d : ℕ) (s v α fp : List Bool)
    {ys₁ ys₂ : List (List Bool)} (hpref : ys₁ <+: ys₂) {z : List Bool}
    (hres : peelRun Cbits fpBits seeds m B eLog d s v α fp ys₁ = some z) :
    peelRun Cbits fpBits seeds m B eLog d s v α fp ys₂ = some z := by
  obtain ⟨rest, rfl⟩ := hpref
  unfold peelRun at hres ⊢
  rw [List.foldl_append]
  set st := ys₁.foldl (peelStep Cbits fpBits seeds B eLog d s v α fp)
    (List.replicate (m + 1) [], none)
  have hst : st = (st.1, some z) := Prod.ext rfl hres
  rw [hst]
  exact foldl_peelStep_of_some ..

private theorem length_peelLayersStep (Cbits : List Bool → List Bool → List Bool)
    (seeds : List (List Bool)) (B eLog d : ℕ) (layers : List (List (List Bool))) (y : List Bool) :
    (peelLayersStep Cbits seeds B eLog d layers y).length = layers.length := by
  unfold peelLayersStep
  cases peelFindLayer Cbits seeds B eLog d y layers <;> simp

private theorem length_foldl_peelLayersStep (Cbits : List Bool → List Bool → List Bool)
    (seeds : List (List Bool)) (B eLog d : ℕ) (init : List (List (List Bool)))
    (ys : List (List Bool)) :
    (ys.foldl (peelLayersStep Cbits seeds B eLog d) init).length = init.length := by
  induction ys generalizing init with
  | nil => rfl
  | cons y ys ih => rw [List.foldl_cons, ih, length_peelLayersStep]

private theorem getD_peelLayersStep_prefix (Cbits : List Bool → List Bool → List Bool)
    (seeds : List (List Bool)) (B eLog d : ℕ) (layers : List (List (List Bool)))
    (y : List Bool) (j : ℕ) :
    layers.getD j [] <+: (peelLayersStep Cbits seeds B eLog d layers y).getD j [] := by
  unfold peelLayersStep
  cases hf : peelFindLayer Cbits seeds B eLog d y layers with
  | none => exact List.prefix_rfl
  | some k =>
    by_cases hjk : j = k
    · subst hjk
      have hk_lt : j < layers.length := by
        have hmem := List.mem_of_find?_eq_some hf
        exact List.mem_range.mp hmem
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self hk_lt, Option.getD_some]
      exact List.prefix_append _ _
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjk)]
      exact List.prefix_rfl

private theorem getD_foldl_peelLayersStep_prefix (Cbits : List Bool → List Bool → List Bool)
    (seeds : List (List Bool)) (B eLog d : ℕ) (init : List (List (List Bool)))
    (ys : List (List Bool)) (j : ℕ) :
    init.getD j [] <+: (ys.foldl (peelLayersStep Cbits seeds B eLog d) init).getD j [] := by
  induction ys generalizing init with
  | nil => exact List.prefix_rfl
  | cons y ys ih =>
    rw [List.foldl_cons]
    exact (getD_peelLayersStep_prefix ..).trans (ih _)

private theorem peelBucketCount_mono_prefix (Cbits : List Bool → List Bool → List Bool)
    {L₁ L₂ : List (List Bool)} (hpref : L₁ <+: L₂) (s v : List Bool) :
    peelBucketCount Cbits L₁ s v ≤ peelBucketCount Cbits L₂ s v := by
  obtain ⟨r, rfl⟩ := hpref
  simp only [peelBucketCount, List.filter_append, List.length_append]
  omega

private theorem peelBadSeedCount_mono_prefix (Cbits : List Bool → List Bool → List Bool)
    (seeds : List (List Bool)) (B : ℕ) (y : List Bool)
    {L₁ L₂ : List (List Bool)} (hpref : L₁ <+: L₂) :
    peelBadSeedCount Cbits seeds B y L₁ ≤ peelBadSeedCount Cbits seeds B y L₂ := by
  unfold peelBadSeedCount
  have hsub : ∀ l : List (List Bool),
      (l.filter fun s' => decide (B ≤ peelBucketCount Cbits L₁ s' (Cbits y s'))).length ≤
        (l.filter fun s' => decide (B ≤ peelBucketCount Cbits L₂ s' (Cbits y s'))).length := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.filter_cons]
      have hle := peelBucketCount_mono_prefix Cbits hpref a (Cbits y a)
      by_cases h1 : B ≤ peelBucketCount Cbits L₁ a (Cbits y a)
      · have h2 : B ≤ peelBucketCount Cbits L₂ a (Cbits y a) := h1.trans hle
        simp [h1, h2, ih]
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> simp <;> omega
  exact hsub seeds

private theorem peelFindLayer_lt_rejects (Cbits : List Bool → List Bool → List Bool)
    (seeds : List (List Bool)) (B eLog d : ℕ) (y : List Bool)
    (layers : List (List (List Bool))) {j k : ℕ}
    (hf : peelFindLayer Cbits seeds B eLog d y layers = some j) (hk : k < j) :
    2 ^ d ≤ peelBadSeedCount Cbits seeds B y (layers.getD k []) * 2 ^ (eLog + 2) := by
  have hk_lt : k < layers.length := hk.trans (List.mem_range.mp (List.mem_of_find?_eq_some hf))
  have hfalse : decide (peelBadSeedCount Cbits seeds B y (layers.getD k []) * 2 ^ (eLog + 2) <
      2 ^ d) = false := by
    have hidx : (List.range layers.length)[k]'(by simp [hk_lt]) = k := List.getElem_range ..
    have hj_lt : j < layers.length := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hspec := List.find?_eq_some_iff_getElem.mp hf
    obtain ⟨_, i, hi, hij, hprev⟩ := hspec
    have hi_eq : i = j := by simpa [List.getElem_range] using hij
    subst hi_eq
    have := hprev k hk
    simpa [List.getElem_range] using this
  simp only [decide_eq_false_iff_not, not_lt] at hfalse
  exact hfalse

private theorem peelFindLayer_accepts (Cbits : List Bool → List Bool → List Bool)
    (seeds : List (List Bool)) (B eLog d : ℕ) (y : List Bool)
    (layers : List (List (List Bool))) {j : ℕ}
    (hf : peelFindLayer Cbits seeds B eLog d y layers = some j) :
    j < layers.length ∧
      peelBadSeedCount Cbits seeds B y (layers.getD j []) * 2 ^ (eLog + 2) < 2 ^ d := by
  refine ⟨List.mem_range.mp (List.mem_of_find?_eq_some hf), ?_⟩
  have htrue := List.find?_some hf
  simpa only [decide_eq_true_eq] using htrue

/-- Invariants maintained during pure online layering `foldl peelLayersStep`. -/
private theorem peelLayers_invariants (Cbits : List Bool → List Bool → List Bool)
    (seeds : List (List Bool)) (m B eLog d : ℕ) (ys : List (List Bool)) (hnodup : ys.Nodup) :
    let final := ys.foldl (peelLayersStep Cbits seeds B eLog d) (List.replicate (m + 1) [])
    final.length = m + 1 ∧
      (∀ j, (final.getD j []).Nodup) ∧
      (∀ j y, y ∈ final.getD j [] → y ∈ ys) ∧
      (∀ j, 1 ≤ j → ∀ y ∈ final.getD j [],
        2 ^ d ≤ peelBadSeedCount Cbits seeds B y (final.getD (j - 1) []) * 2 ^ (eLog + 2)) := by
  have hgen : ∀ (l : List (List Bool)), l.Nodup →
      let st := l.foldl (peelLayersStep Cbits seeds B eLog d) (List.replicate (m + 1) [])
      st.length = m + 1 ∧
        (∀ j, (st.getD j []).Nodup) ∧
        (∀ j y, y ∈ st.getD j [] → y ∈ l) ∧
        (∀ j, 1 ≤ j → ∀ y ∈ st.getD j [],
          2 ^ d ≤ peelBadSeedCount Cbits seeds B y (st.getD (j - 1) []) * 2 ^ (eLog + 2)) := by
    intro l hl
    induction l using List.reverseRecOn with
    | nil =>
      refine ⟨by simp, fun j => ?_, fun j y hy => ?_, fun j _ y hy => ?_⟩
      · by_cases hj : j < m + 1 <;> simp [List.getD_eq_getElem?_getD, hj]
      · by_cases hj : j < m + 1 <;> simp [List.getD_eq_getElem?_getD, hj] at hy
      · by_cases hj : j < m + 1 <;> simp [List.getD_eq_getElem?_getD, hj] at hy
    | append_singleton xs a ih =>
      have hxs_nodup : xs.Nodup := (List.nodup_append.mp hl).1
      have ha_notMem : a ∉ xs := fun ha => (List.nodup_append.mp hl).2.2 a ha a (by simp) rfl
      obtain ⟨hlen, hnd, hmem, hrej⟩ := ih hxs_nodup
      set st0 := xs.foldl (peelLayersStep Cbits seeds B eLog d) (List.replicate (m + 1) [])
      have hfold : (xs ++ [a]).foldl (peelLayersStep Cbits seeds B eLog d)
          (List.replicate (m + 1) []) = peelLayersStep Cbits seeds B eLog d st0 a := by
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only
      rw [hfold]
      refine ⟨by rw [length_peelLayersStep, hlen], ?_, ?_, ?_⟩
      · intro j
        unfold peelLayersStep
        cases hf : peelFindLayer Cbits seeds B eLog d a st0 with
        | none => exact hnd j
        | some k =>
          by_cases hjk : j = k
          · subst hjk
            have hk_lt : j < st0.length := (peelFindLayer_accepts _ _ _ _ _ _ _ hf).1
            simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self hk_lt, Option.getD_some,
              List.nodup_append, List.nodup_singleton, List.mem_singleton, true_and]
            refine ⟨hnd j, fun x hx y hy heq => ?_⟩
            subst heq; subst hy; exact ha_notMem (hmem j x hx)
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjk)]
            exact hnd j
      · intro j y hy
        unfold peelLayersStep at hy
        cases hf : peelFindLayer Cbits seeds B eLog d a st0 with
        | none => exact List.mem_append_left _ (hmem j y (by simpa [hf] using hy))
        | some k =>
          rw [hf] at hy
          by_cases hjk : j = k
          · subst hjk
            have hk_lt : j < st0.length := (peelFindLayer_accepts _ _ _ _ _ _ _ hf).1
            simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self hk_lt, Option.getD_some,
              List.mem_append, List.mem_singleton] at hy
            rcases hy with hy0 | rfl
            · exact List.mem_append_left _ (hmem j y hy0)
            · exact List.mem_append_right _ (by simp)
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjk)] at hy
            exact List.mem_append_left _ (hmem j y hy)
      · intro j hj1 y hy
        have hmono := peelBadSeedCount_mono_prefix Cbits seeds B y
          (getD_peelLayersStep_prefix Cbits seeds B eLog d st0 a (j - 1))
        unfold peelLayersStep at hy
        cases hf : peelFindLayer Cbits seeds B eLog d a st0 with
        | none =>
          rw [hf] at hy
          exact (hrej j hj1 y hy).trans (Nat.mul_le_mul_right _ hmono)
        | some k =>
          rw [hf] at hy
          by_cases hjk : j = k
          · subst hjk
            have hk_lt : j < st0.length := (peelFindLayer_accepts _ _ _ _ _ _ _ hf).1
            simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self hk_lt, Option.getD_some,
              List.mem_append, List.mem_singleton] at hy
            rcases hy with hy0 | rfl
            · exact (hrej j hj1 y hy0).trans (Nat.mul_le_mul_right _ hmono)
            · have hy_rej :=
                peelFindLayer_lt_rejects Cbits seeds B eLog d y st0 hf (k := j - 1) (by omega)
              exact hy_rej.trans (Nat.mul_le_mul_right _ hmono)
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjk)] at hy
            exact (hrej j hj1 y hy).trans (Nat.mul_le_mul_right _ hmono)
  exact hgen ys hnodup

/-- Double-counting bound: if every element of a set `T` of size `≥ 2^(m-j)` is rejected by a
previous layer of size `≤ 2^(m-j+1)`, this contradicts the all-scales condenser guarantee. -/
private theorem peel_layer_card_lt {n d L m eLog loss j : ℕ}
    {C : BitString n → BitString d → BitString L}
    {Cbits : List Bool → List Bool → List Bool}
    (hCbits : ∀ x s, Cbits (List.ofFn x) (List.ofFn s) = List.ofFn (C x s))
    {seeds : List (List Bool)} (hseeds_nd : seeds.Nodup)
    (hseeds_mem : ∀ s, s ∈ seeds ↔ s.length = d)
    (hcond : ∀ (k : ℝ), k ≤ (m : ℝ) → ∀ src : PMF (BitString n), k ≤ minEntropy src →
      IsSource (src.bind fun x => (PMF.uniformOfFintype (BitString d)).map fun s => (s, C x s))
        ((d : ℝ) + k - (loss : ℝ)) ⟨(2 : ℝ) ^ (-((eLog + 3 : ℕ) : ℤ)), by positivity⟩)
    {prev cur : List (List Bool)}
    (hcur_nd : cur.Nodup) (hprev_nd : prev.Nodup)
    (hcur_len : ∀ y ∈ cur, y.length = n) (hprev_len : ∀ y ∈ prev, y.length = n)
    (hcur_cap : cur.length ≤ 2 ^ m)
    (hprev_cap : prev.length ≤ 2 ^ (m - (j - 1)))
    (hj1 : 1 ≤ j) (hjm : j ≤ m)
    (hrej : ∀ y ∈ cur,
      2 ^ d ≤ peelBadSeedCount Cbits seeds (2 ^ (loss + eLog + 5)) y prev * 2 ^ (eLog + 2)) :
    cur.length < 2 ^ (m - j) := by
  classical
  by_contra hge
  push Not at hge
  set B := 2 ^ (loss + eLog + 5)
  let T : Finset (BitString n) := Finset.univ.filter fun x => List.ofFn x ∈ cur
  let P : Finset (BitString n) := Finset.univ.filter fun x => List.ofFn x ∈ prev
  have hT_card : T.card = cur.length := by
    have hbij : T.card = cur.toFinset.card := by
      refine Finset.card_bij (fun x _ => List.ofFn x) ?_ (fun _ _ _ _ h => List.ofFn_injective h) ?_
      · intro x hx; exact List.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
      · intro y hy
        have hy_mem := List.mem_toFinset.mp hy
        have hyl := hcur_len y hy_mem
        refine ⟨fun i => y[i.1]'(by omega), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · convert hy_mem using 1
          apply List.ext_getElem (by simp [hyl]); intro i hi hi'; simp
        · apply List.ext_getElem (by simp [hyl]); intro i hi hi'; simp
    rw [hbij, List.toFinset_card_of_nodup hcur_nd]
  have hP_card : P.card = prev.length := by
    have hbij : P.card = prev.toFinset.card := by
      refine Finset.card_bij (fun x _ => List.ofFn x) ?_ (fun _ _ _ _ h => List.ofFn_injective h) ?_
      · intro x hx; exact List.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
      · intro y hy
        have hy_mem := List.mem_toFinset.mp hy
        have hyl := hprev_len y hy_mem
        refine ⟨fun i => y[i.1]'(by omega), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · convert hy_mem using 1
          apply List.ext_getElem (by simp [hyl]); intro i hi hi'; simp
        · apply List.ext_getElem (by simp [hyl]); intro i hi hi'; simp
    rw [hbij, List.toFinset_card_of_nodup hprev_nd]
  have hT_pos : 0 < T.card := by
    have : 1 ≤ 2 ^ (m - j) := Nat.one_le_two_pow; omega
  have hT_ne : T.Nonempty := Finset.card_pos.mp hT_pos
  let src : PMF (BitString n) := PMF.uniformOfFinset T hT_ne
  let k : ℝ := Real.logb 2 (T.card : ℝ)
  have hk_le_m : k ≤ (m : ℝ) := by
    have hTm : (T.card : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (hT_card ▸ hcur_cap)
    calc k ≤ Real.logb 2 ((2 : ℝ) ^ m) :=
          Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast hT_pos) hTm
      _ = (m : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hsrc_ent : k ≤ minEntropy src := by
    rw [le_minEntropy_iff]
    intro x
    have hpow : (2 : ℝ) ^ (-k) = ((T.card : ℝ))⁻¹ := by
      rw [Real.rpow_neg zero_le_two, Real.rpow_logb two_pos (by norm_num)
        (by exact_mod_cast hT_pos)]
    rw [hpow]
    by_cases hx : x ∈ T
    · simp [src, PMF.uniformOfFinset_apply, hx]
    · simp only [src, PMF.uniformOfFinset_apply, hx, ↓reduceIte, ENNReal.toReal_zero]
      positivity
  have hsource := hcond k hk_le_m src hsrc_ent
  obtain ⟨R, hR_ent, hdist⟩ := hsource
  let Heavy : Finset (BitString d × BitString L) :=
    Finset.univ.filter fun sv => B ≤ (P.filter fun z => C z sv.1 = sv.2).card
  have hHeavy_card : Heavy.card * B ≤ 2 ^ d * P.card := by
    have hsum_ge : Heavy.card * B ≤ ∑ sv ∈ Heavy, (P.filter fun z => C z sv.1 = sv.2).card := by
      calc Heavy.card * B = ∑ _sv ∈ Heavy, B := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ sv ∈ Heavy, (P.filter fun z => C z sv.1 = sv.2).card :=
          Finset.sum_le_sum fun sv hsv => (Finset.mem_filter.mp hsv).2
    have hsum_le : ∑ sv ∈ Heavy, (P.filter fun z => C z sv.1 = sv.2).card ≤
        ∑ s : BitString d, ∑ v : BitString L, (P.filter fun z => C z s = v).card := by
      calc ∑ sv ∈ Heavy, (P.filter fun z => C z sv.1 = sv.2).card
          ≤ ∑ sv : BitString d × BitString L, (P.filter fun z => C z sv.1 = sv.2).card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = ∑ s : BitString d, ∑ v : BitString L, (P.filter fun z => C z s = v).card :=
            Fintype.sum_prod_type _
    have hfib (s : BitString d) :
        ∑ v : BitString L, (P.filter fun z => C z s = v).card = P.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext z; simp
      · intro v₁ _ v₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        exact hne ((Finset.mem_filter.mp hz1).2.symm.trans (Finset.mem_filter.mp hz2).2)
    simp_rw [hfib] at hsum_le
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, smul_eq_mul] at hsum_le
    exact hsum_ge.trans hsum_le
  let Q := src.bind fun x => (PMF.uniformOfFintype (BitString d)).map fun s => (s, C x s)
  have hQ_ge : (2 : ℝ) ^ (-((eLog + 2 : ℕ) : ℤ)) ≤ (Q.toOuterMeasure (Heavy : Set _)).toReal := by
    have hper_x : ∀ x ∈ T,
        (2 : ℝ) ^ (-((eLog + 2 : ℕ) : ℤ)) ≤
          (((PMF.uniformOfFintype (BitString d)).map fun s => (s, C x s)).toOuterMeasure
            (Heavy : Set _)).toReal := by
      intro x hx
      have hcard_eq : (Finset.univ.filter fun s : BitString d => (s, C x s) ∈ Heavy).card =
          peelBadSeedCount Cbits seeds B (List.ofFn x) prev := by
        have hbucket (s : BitString d) :
            (P.filter fun z => C z s = C x s).card =
              peelBucketCount Cbits prev (List.ofFn s) (Cbits (List.ofFn x) (List.ofFn s)) := by
          have hbij : (P.filter fun z => C z s = C x s).card =
              (prev.filter fun z =>
                decide (Cbits z (List.ofFn s) =
                  Cbits (List.ofFn x) (List.ofFn s))).toFinset.card := by
            refine Finset.card_bij (fun z _ => List.ofFn z) ?_
              (fun _ _ _ _ h => List.ofFn_injective h) ?_
            · intro z hz
              obtain ⟨hzP, hCz⟩ := Finset.mem_filter.mp hz
              rw [List.mem_toFinset, List.mem_filter]
              exact ⟨(Finset.mem_filter.mp hzP).2, by simp [hCbits, hCz]⟩
            · intro z hz
              rw [List.mem_toFinset, List.mem_filter] at hz
              obtain ⟨hzp, hcz⟩ := hz
              have hzl := hprev_len z hzp
              let zb : BitString n := fun i => z[i.1]'(by omega)
              have hzb : List.ofFn zb = z := by
                apply List.ext_getElem (by simp [hzl]); intro i hi hi'; simp [zb]
              refine ⟨zb, Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzb ▸ hzp⟩, ?_⟩, hzb⟩
              have heq : List.ofFn (C zb s) = List.ofFn (C x s) := by
                rw [← hCbits, ← hCbits, hzb]; exact of_decide_eq_true hcz
              exact List.ofFn_injective heq
          rw [hbij, List.toFinset_card_of_nodup (hprev_nd.filter _)]
          rfl
        have hsbij : (Finset.univ.filter fun s : BitString d => (s, C x s) ∈ Heavy).card =
            (seeds.filter fun s' => decide (B ≤ peelBucketCount Cbits prev s'
              (Cbits (List.ofFn x) s'))).toFinset.card := by
          refine Finset.card_bij (fun s _ => List.ofFn s) ?_
            (fun _ _ _ _ h => List.ofFn_injective h) ?_
          · intro s hs
            have hsv := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).2).2
            rw [List.mem_toFinset, List.mem_filter]
            exact ⟨(hseeds_mem _).mpr (List.length_ofFn ..), by
              rw [decide_eq_true_eq, ← hbucket s]; exact hsv⟩
          · intro s' hs'
            rw [List.mem_toFinset, List.mem_filter] at hs'
            obtain ⟨hs'm, hs'b⟩ := hs'
            have hsl := (hseeds_mem s').mp hs'm
            let sb : BitString d := fun i => s'[i.1]'(by omega)
            have hsb : List.ofFn sb = s' := by
              apply List.ext_getElem (by simp [hsl]); intro i hi hi'; simp [sb]
            refine ⟨sb, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, hsb⟩
            rw [hbucket sb, hsb]
            exact of_decide_eq_true hs'b
        rw [hsbij, List.toFinset_card_of_nodup (hseeds_nd.filter _)]
        rfl
      have hx_rej := hrej (List.ofFn x) (Finset.mem_filter.mp hx).2
      rw [← hcard_eq] at hx_rej
      have hmeas : (((PMF.uniformOfFintype (BitString d)).map fun s => (s, C x s)).toOuterMeasure
            (Heavy : Set _)).toReal =
          ((Finset.univ.filter fun s : BitString d => (s, C x s) ∈ Heavy).card : ℝ) /
            (2 : ℝ) ^ d := by
        rw [PMF.toOuterMeasure_map_apply,
          show (fun s => (s, C x s)) ⁻¹' (Heavy : Set _) =
              ((Finset.univ.filter fun s : BitString d => (s, C x s) ∈ Heavy) : Set _) by
            ext s; simp,
          PMF.toOuterMeasure_apply_finset,
          ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
        have hsum : ∑ s ∈ Finset.univ.filter fun s : BitString d => (s, C x s) ∈ Heavy,
            (PMF.uniformOfFintype (BitString d) s).toReal =
            ∑ _s ∈ Finset.univ.filter fun s : BitString d => (s, C x s) ∈ Heavy,
              ((2 : ℝ) ^ d)⁻¹ :=
          Finset.sum_congr rfl fun _ _ => by
            simp [PMF.uniformOfFintype_apply, Fintype.card_bool, Fintype.card_fin]
        rw [hsum, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      rw [hmeas, zpow_neg, zpow_natCast, inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast hx_rej
    have hQ_eq : (Q.toOuterMeasure (Heavy : Set _)).toReal =
        ∑ x ∈ T, ((T.card : ℝ))⁻¹ *
          (((PMF.uniformOfFintype (BitString d)).map fun s => (s, C x s)).toOuterMeasure
            (Heavy : Set _)).toReal := by
      simp only [Q, PMF.toOuterMeasure_bind_apply]
      rw [tsum_fintype, ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.toOuterMeasure_ne_top _ _))]
      rw [← Finset.sum_subset (Finset.subset_univ T)]
      · refine Finset.sum_congr rfl fun x hx => ?_
        rw [ENNReal.toReal_mul]; simp [src, PMF.uniformOfFinset_apply, hx]
      · intro x _ hx; simp [src, PMF.uniformOfFinset_apply, hx]
    rw [hQ_eq]
    calc (2 : ℝ) ^ (-((eLog + 2 : ℕ) : ℤ))
        = ∑ _x ∈ T, ((T.card : ℝ))⁻¹ * (2 : ℝ) ^ (-((eLog + 2 : ℕ) : ℤ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
            mul_inv_cancel₀ (by exact_mod_cast hT_pos.ne'), one_mul]
      _ ≤ ∑ x ∈ T, ((T.card : ℝ))⁻¹ *
            (((PMF.uniformOfFintype (BitString d)).map fun s => (s, C x s)).toOuterMeasure
              (Heavy : Set _)).toReal :=
          Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hper_x x hx) (by positivity)
  have hQ_le : (Q.toOuterMeasure (Heavy : Set _)).toReal ≤
      (R.toOuterMeasure (Heavy : Set _)).toReal + dist Q R := by
    have hsub_le : (Q.toOuterMeasure (Heavy : Set _)).toReal -
        (R.toOuterMeasure (Heavy : Set _)).toReal ≤ dist Q R := by
      rw [PMF.toOuterMeasure_apply_finset, PMF.toOuterMeasure_apply_finset,
        ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _),
        ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _),
        ← Finset.sum_sub_distrib, Cslib.Probability.PMF.dist_eq_sum_filter_lt]
      calc ∑ a ∈ Heavy, ((Q a).toReal - (R a).toReal)
          ≤ ∑ a ∈ Heavy.filter (fun a => (R a).toReal < (Q a).toReal),
              ((Q a).toReal - (R a).toReal) := by
            rw [← Finset.sum_filter_add_sum_filter_not Heavy (fun a => (R a).toReal < (Q a).toReal)]
            have hnp : ∑ a ∈ Heavy.filter (fun a => ¬ (R a).toReal < (Q a).toReal),
                ((Q a).toReal - (R a).toReal) ≤ 0 :=
              Finset.sum_nonpos fun a ha => by
                have := (Finset.mem_filter.mp ha).2; linarith
            linarith
        _ ≤ ∑ a ∈ Finset.univ.filter (fun a => (R a).toReal < (Q a).toReal),
              ((Q a).toReal - (R a).toReal) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun a ha => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha.2)
              (fun a ha _ => by
                have := (Finset.mem_filter.mp ha).2; linarith)
    linarith
  have hR_le : (R.toOuterMeasure (Heavy : Set _)).toReal ≤
      (Heavy.card : ℝ) * (2 : ℝ) ^ (-((d : ℝ) + k - (loss : ℝ))) := by
    rw [PMF.toOuterMeasure_apply_finset, ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
    calc ∑ sv ∈ Heavy, (R sv).toReal
        ≤ ∑ _sv ∈ Heavy, (2 : ℝ) ^ (-((d : ℝ) + k - (loss : ℝ))) :=
          Finset.sum_le_sum fun sv _ => (le_minEntropy_iff R).mp hR_ent sv
      _ = (Heavy.card : ℝ) * (2 : ℝ) ^ (-((d : ℝ) + k - (loss : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hrpow_eq : (2 : ℝ) ^ (-((d : ℝ) + k - (loss : ℝ))) =
      (2 : ℝ) ^ loss / ((2 : ℝ) ^ d * (T.card : ℝ)) := by
    have h1 : -((d : ℝ) + k - (loss : ℝ)) = (loss : ℝ) + (-(d : ℝ) + -k) := by ring
    rw [h1, Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_natCast,
      Real.rpow_neg zero_le_two, Real.rpow_natCast, Real.rpow_neg zero_le_two,
      Real.rpow_logb two_pos (by norm_num) (by exact_mod_cast hT_pos)]
    ring
  have hR_bound : (R.toOuterMeasure (Heavy : Set _)).toReal ≤
      (2 : ℝ) ^ (-((eLog + 4 : ℕ) : ℤ)) := by
    have hHB : (Heavy.card : ℝ) ≤ (2 : ℝ) ^ d * (P.card : ℝ) / (B : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast hHeavy_card
    have hP_le : (P.card : ℝ) ≤ 2 * (T.card : ℝ) := by
      have hexp : m - (j - 1) = (m - j) + 1 := by omega
      have hnat : P.card ≤ 2 * T.card := by
        calc P.card = prev.length := hP_card
          _ ≤ 2 ^ (m - (j - 1)) := hprev_cap
          _ = 2 * 2 ^ (m - j) := by rw [hexp, pow_succ']
          _ ≤ 2 * cur.length := Nat.mul_le_mul_left 2 hge
          _ = 2 * T.card := by rw [hT_card]
      exact_mod_cast hnat
    have hB_eq : (B : ℝ) = (2 : ℝ) ^ loss * (2 : ℝ) ^ (eLog + 5) := by
      simp only [B, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, add_assoc]
    calc (R.toOuterMeasure (Heavy : Set _)).toReal
        ≤ (Heavy.card : ℝ) * ((2 : ℝ) ^ loss / ((2 : ℝ) ^ d * (T.card : ℝ))) := by
          rwa [hrpow_eq] at hR_le
      _ ≤ ((2 : ℝ) ^ d * (P.card : ℝ) / (B : ℝ)) *
            ((2 : ℝ) ^ loss / ((2 : ℝ) ^ d * (T.card : ℝ))) := by
          gcongr
      _ ≤ ((2 : ℝ) ^ d * (2 * (T.card : ℝ)) / (B : ℝ)) *
            ((2 : ℝ) ^ loss / ((2 : ℝ) ^ d * (T.card : ℝ))) := by
          gcongr
      _ = 2 * (2 : ℝ) ^ loss / (B : ℝ) := by
          have hd_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
          have hT_ne' : (T.card : ℝ) ≠ 0 := by exact_mod_cast hT_pos.ne'
          field_simp [hd_ne, hT_ne']
      _ = (2 : ℝ) ^ (-((eLog + 4 : ℕ) : ℤ)) := by
          rw [hB_eq, zpow_neg, zpow_natCast, show eLog + 5 = (eLog + 4) + 1 by omega, pow_succ']
          have h1 : (2 : ℝ) ^ loss ≠ 0 := by positivity
          have h2 : (2 : ℝ) ^ (eLog + 4) ≠ 0 := by positivity
          field_simp [h1, h2]
  have hdist_r : dist Q R ≤ (2 : ℝ) ^ (-((eLog + 3 : ℕ) : ℤ)) := hdist
  have hcomb : (2 : ℝ) ^ (-((eLog + 4 : ℕ) : ℤ)) + (2 : ℝ) ^ (-((eLog + 3 : ℕ) : ℤ)) <
      (2 : ℝ) ^ (-((eLog + 2 : ℕ) : ℤ)) := by
    have hp : (0 : ℝ) < (2 : ℝ) ^ (-((eLog + 4 : ℕ) : ℤ)) := by positivity
    have h3 : (2 : ℝ) ^ (-((eLog + 3 : ℕ) : ℤ)) = 2 * (2 : ℝ) ^ (-((eLog + 4 : ℕ) : ℤ)) := by
      simp only [zpow_neg, zpow_natCast, show eLog + 4 = (eLog + 3) + 1 by omega, pow_succ']
      field_simp
    have h2 : (2 : ℝ) ^ (-((eLog + 2 : ℕ) : ℤ)) = 4 * (2 : ℝ) ^ (-((eLog + 4 : ℕ) : ℤ)) := by
      simp only [zpow_neg, zpow_natCast, show eLog + 4 = (eLog + 2) + 2 by omega, pow_add]
      norm_num; field_simp
    rw [h3, h2]; linarith
  linarith

/-- Every string in a duplicate-free list of size `≤ 2 ^ m` is placed in some layer `j < m + 1`
during online peeling under an all-scales condenser. -/
private theorem peelLayers_all_placed {n d L m eLog loss : ℕ}
    {C : BitString n → BitString d → BitString L}
    {Cbits : List Bool → List Bool → List Bool}
    (hCbits : ∀ x s, Cbits (List.ofFn x) (List.ofFn s) = List.ofFn (C x s))
    {seeds : List (List Bool)} (hseeds_nd : seeds.Nodup)
    (hseeds_mem : ∀ s, s ∈ seeds ↔ s.length = d)
    (hcond : ∀ (k : ℝ), k ≤ (m : ℝ) → ∀ src : PMF (BitString n), k ≤ minEntropy src →
      IsSource (src.bind fun x => (PMF.uniformOfFintype (BitString d)).map fun s => (s, C x s))
        ((d : ℝ) + k - (loss : ℝ)) ⟨(2 : ℝ) ^ (-((eLog + 3 : ℕ) : ℤ)), by positivity⟩)
    {ys : List (List Bool)} (hnodup : ys.Nodup) (hcap : ys.length ≤ 2 ^ m)
    (hlen : ∀ y ∈ ys, y.length = n) :
    let B := 2 ^ (loss + eLog + 5)
    ∀ (pref : List (List Bool)) (y : List Bool), pref ++ [y] <+: ys →
      (peelFindLayer Cbits seeds B eLog d y
        (pref.foldl (peelLayersStep Cbits seeds B eLog d) (List.replicate (m + 1) []))).isSome := by
  intro B
  have hfinal_sizes : ∀ (l : List (List Bool)), l.Nodup → l.length ≤ 2 ^ m →
      (∀ y ∈ l, y.length = n) →
      let st := l.foldl (peelLayersStep Cbits seeds B eLog d) (List.replicate (m + 1) [])
      ∀ j ≤ m, (st.getD j []).length ≤ 2 ^ (m - j) ∧
        (1 ≤ j → (st.getD j []).length < 2 ^ (m - j)) := by
    intro l hl_nd hl_cap hl_len st j hjm
    obtain ⟨_, hnd, hmem, hrej⟩ := peelLayers_invariants Cbits seeds m B eLog d l hl_nd
    induction j with
    | zero =>
      refine ⟨?_, fun h => by omega⟩
      have hsub : (st.getD 0 []).toFinset ⊆ l.toFinset := fun y hy =>
        List.mem_toFinset.mpr (hmem 0 y (List.mem_toFinset.mp hy))
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup (hnd 0), List.toFinset_card_of_nodup hl_nd] at hcard
      simpa using hcard.trans hl_cap
    | succ j ih =>
      have hprev := (ih (by omega)).1
      have hcur_cap : (st.getD (j + 1) []).length ≤ 2 ^ m := by
        have hsub : (st.getD (j + 1) []).toFinset ⊆ l.toFinset := fun y hy =>
          List.mem_toFinset.mpr (hmem (j + 1) y (List.mem_toFinset.mp hy))
        have hcard := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup (hnd (j + 1)), List.toFinset_card_of_nodup hl_nd] at hcard
        exact hcard.trans hl_cap
      have hlt := peel_layer_card_lt hCbits hseeds_nd hseeds_mem hcond (hnd (j + 1)) (hnd j)
        (fun y hy => hl_len y (hmem (j + 1) y hy)) (fun y hy => hl_len y (hmem j y hy))
        hcur_cap hprev (by omega) hjm (hrej (j + 1) (by omega))
      exact ⟨hlt.le, fun _ => hlt⟩
  intro pref y hpref
  obtain ⟨tail, rfl⟩ := hpref
  have hpref_nd : pref.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnodup).1).1
  have hpref_cap : pref.length ≤ 2 ^ m := by
    simp only [List.length_append, List.length_singleton] at hcap; omega
  have hpref_len : ∀ z ∈ pref, z.length = n := fun z hz => hlen z (by simp [hz])
  set st := pref.foldl (peelLayersStep Cbits seeds B eLog d) (List.replicate (m + 1) [])
  have hst_len : st.length = m + 1 := by
    rw [length_foldl_peelLayersStep, List.length_replicate]
  have hLm_empty : st.getD m [] = [] := by
    by_cases hm0 : m = 0
    · subst hm0
      have hp0 : pref = [] := by
        simp only [List.length_append, List.length_singleton, pow_zero] at hcap
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hp0; rfl
    · have hlt := (hfinal_sizes pref hpref_nd hpref_cap hpref_len m le_rfl).2 (by omega)
      change (st.getD m []).length < 2 ^ (m - m) at hlt
      simp only [Nat.sub_self, pow_zero] at hlt
      exact List.eq_nil_of_length_eq_zero (by omega)
  have hbad0 : peelBadSeedCount Cbits seeds B y (st.getD m []) = 0 := by
    rw [hLm_empty]
    have hBpos : 0 < B := Nat.one_le_two_pow
    have hnil : (seeds.filter fun s' =>
        decide (B ≤ peelBucketCount Cbits [] s' (Cbits y s'))) = [] := by
      rw [List.filter_eq_nil_iff]
      intro s' _; simp [peelBucketCount]; omega
    simp [peelBadSeedCount, hnil]
  have hok : decide (peelBadSeedCount Cbits seeds B y (st.getD m []) * 2 ^ (eLog + 2) < 2 ^ d) =
      true := by
    rw [hbad0, zero_mul, decide_eq_true_eq]
    exact Nat.one_le_two_pow
  rw [Option.isSome_iff_exists]
  have hex : ∃ j ∈ List.range st.length,
      decide (peelBadSeedCount Cbits seeds B y (st.getD j []) * 2 ^ (eLog + 2) < 2 ^ d) = true :=
    ⟨m, List.mem_range.mpr (by omega), hok⟩
  exact List.find?_isSome.mpr hex |> Option.isSome_iff_exists.mp

/-- Single step of `peelAcceptedList`. -/
private def peelAccStep (Cbits : List Bool → List Bool → List Bool)
    (seeds : List (List Bool)) (B eLog d : ℕ) (s v : List Bool)
    (acc : List (List (List Bool)) × List (List Bool)) (y : List Bool) :
    List (List (List Bool)) × List (List Bool) :=
  match peelFindLayer Cbits seeds B eLog d y acc.1 with
  | none => acc
  | some j =>
    let L := acc.1.getD j []
    let st' := acc.1.set j (L ++ [y])
    if Cbits y s = v ∧ peelBucketCount Cbits L s v < B then (st', acc.2 ++ [y])
    else (st', acc.2)

/-- Given a list `ys`, collect all elements accepted into ANY layer for `(s, v)` (i.e. placed in
layer `j` when `< B` earlier elements of layer `j` matched `(s, v)`). -/
private def peelAcceptedList (Cbits : List Bool → List Bool → List Bool)
    (seeds : List (List Bool)) (B eLog d : ℕ) (s v : List Bool)
    (init : List (List (List Bool))) (ys : List (List Bool)) : List (List Bool) :=
  (ys.foldl (peelAccStep Cbits seeds B eLog d s v) (init, [])).2

private theorem peelAcceptedList_length_le (Cbits : List Bool → List Bool → List Bool)
    (seeds : List (List Bool)) (m B eLog d : ℕ) (s v : List Bool) (ys : List (List Bool)) :
    (peelAcceptedList Cbits seeds B eLog d s v (List.replicate (m + 1) []) ys).length ≤
      (m + 1) * B := by
  have hinv : ∀ (l : List (List Bool)),
      let res := l.foldl (peelAccStep Cbits seeds B eLog d s v) (List.replicate (m + 1) [], [])
      res.1.length = m + 1 ∧
        res.2.length ≤
          ∑ j ∈ Finset.range (m + 1), min B (peelBucketCount Cbits (res.1.getD j []) s v) := by
    intro l
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton xs a ih =>
      obtain ⟨hlen, hle⟩ := ih
      dsimp only
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize hacc : xs.foldl (peelAccStep Cbits seeds B eLog d s v)
        (List.replicate (m + 1) [], []) = acc at hlen hle ⊢
      unfold peelAccStep
      cases hf : peelFindLayer Cbits seeds B eLog d a acc.1 with
      | none => exact ⟨hlen, hle⟩
      | some k =>
        dsimp only
        have hk_lt : k < m + 1 := hlen ▸ (peelFindLayer_accepts _ _ _ _ _ _ _ hf).1
        have hlen' : (acc.1.set k (acc.1.getD k [] ++ [a])).length = m + 1 := by simp [hlen]
        have hother : ∀ j ∈ Finset.range (m + 1), j ≠ k →
            min B (peelBucketCount Cbits ((acc.1.set k (acc.1.getD k [] ++ [a])).getD j []) s v) =
              min B (peelBucketCount Cbits (acc.1.getD j []) s v) := by
          intro j _ hjk
          simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjk)]
        have hself : (acc.1.set k (acc.1.getD k [] ++ [a])).getD k [] = acc.1.getD k [] ++ [a] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_set_self (hlen.symm ▸ hk_lt)]
        split_ifs with hc
        · refine ⟨hlen', ?_⟩
          rw [List.length_append, List.length_singleton]
          have hcnt : peelBucketCount Cbits (acc.1.getD k [] ++ [a]) s v =
              peelBucketCount Cbits (acc.1.getD k []) s v + 1 := by
            simp [peelBucketCount, List.filter_append, hc.1]
          have hk_inc : min B (peelBucketCount Cbits (acc.1.getD k [] ++ [a]) s v) =
              min B (peelBucketCount Cbits (acc.1.getD k []) s v) + 1 := by
            rw [hcnt]; omega
          have hsum_inc :
              ∑ j ∈ Finset.range (m + 1),
                min B (peelBucketCount Cbits
                  ((acc.1.set k (acc.1.getD k [] ++ [a])).getD j []) s v) =
              (∑ j ∈ Finset.range (m + 1),
                min B (peelBucketCount Cbits (acc.1.getD j []) s v)) + 1 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hk_lt),
              ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hk_lt), hself, hk_inc]
            have hrest : ∑ j ∈ (Finset.range (m + 1)).erase k,
                min B (peelBucketCount Cbits
                  ((acc.1.set k (acc.1.getD k [] ++ [a])).getD j []) s v) =
                ∑ j ∈ (Finset.range (m + 1)).erase k,
                  min B (peelBucketCount Cbits (acc.1.getD j []) s v) :=
              Finset.sum_congr rfl fun j hj =>
                hother j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
            rw [hrest]; omega
          dsimp only; omega
        · refine ⟨hlen', hle.trans (Finset.sum_le_sum fun j hj => ?_)⟩
          by_cases hjk : j = k
          · subst hjk; rw [hself]
            exact min_le_min_left B
              (peelBucketCount_mono_prefix Cbits (List.prefix_append _ _) s v)
          · rw [hother j hj hjk]
  have h := (hinv ys).2
  calc (peelAcceptedList Cbits seeds B eLog d s v (List.replicate (m + 1) []) ys).length
      ≤ ∑ j ∈ Finset.range (m + 1), min B (peelBucketCount Cbits _ s v) := h
    _ ≤ ∑ _j ∈ Finset.range (m + 1), B := Finset.sum_le_sum fun _ _ => Nat.min_le_left _ _
    _ = (m + 1) * B := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

private theorem peelAcceptedList_fst (Cbits : List Bool → List Bool → List Bool)
    (seeds : List (List Bool)) (B eLog d : ℕ) (s v : List Bool)
    (init : List (List (List Bool))) (ys : List (List Bool)) :
    (ys.foldl (peelAccStep Cbits seeds B eLog d s v) (init, [])).1 =
      ys.foldl (peelLayersStep Cbits seeds B eLog d) init := by
  have hgen : ∀ (ys : List (List Bool)) (st : List (List (List Bool))) (acc : List (List Bool)),
      (ys.foldl (peelAccStep Cbits seeds B eLog d s v) (st, acc)).1 =
        ys.foldl (peelLayersStep Cbits seeds B eLog d) st := by
    intro ys
    induction ys with
    | nil => intros; rfl
    | cons y ys ih =>
      intro st acc
      rw [List.foldl_cons, List.foldl_cons]
      unfold peelAccStep peelLayersStep
      cases hf : peelFindLayer Cbits seeds B eLog d y st with
      | none => exact ih st acc
      | some j =>
        dsimp only
        split_ifs <;> exact ih _ _
  exact hgen ys init []

private theorem peelAcceptedList_mem_of_prefix (Cbits : List Bool → List Bool → List Bool)
    (seeds : List (List Bool)) (B eLog d : ℕ) (s v : List Bool)
    (init : List (List (List Bool))) {ys₁ ys₂ : List (List Bool)} (hpref : ys₁ <+: ys₂)
    {y : List Bool} (hy : y ∈ peelAcceptedList Cbits seeds B eLog d s v init ys₁) :
    y ∈ peelAcceptedList Cbits seeds B eLog d s v init ys₂ := by
  obtain ⟨rest, rfl⟩ := hpref
  unfold peelAcceptedList at hy ⊢
  rw [List.foldl_append]
  have hmono : ∀ (l : List (List Bool)) (p : List (List (List Bool)) × List (List Bool)),
      y ∈ p.2 → y ∈ (l.foldl (peelAccStep Cbits seeds B eLog d s v) p).2 := by
    intro l
    induction l with
    | nil => intro p hp; exact hp
    | cons z l ih =>
      intro p hp
      rw [List.foldl_cons]
      unfold peelAccStep
      cases peelFindLayer Cbits seeds B eLog d z p.1 with
      | none => exact ih p hp
      | some j =>
        dsimp only
        split_ifs
        · exact ih _ (List.mem_append_left _ hp)
        · exact ih _ hp
  exact hmono rest _ hy

private theorem peelAcceptedList_subset (Cbits : List Bool → List Bool → List Bool)
    (seeds : List (List Bool)) (B eLog d : ℕ) (s v : List Bool)
    (init : List (List (List Bool))) (ys : List (List Bool)) :
    ∀ y ∈ peelAcceptedList Cbits seeds B eLog d s v init ys, y ∈ ys := by
  have hgen : ∀ (l : List (List Bool)) (st : List (List (List Bool))) (acc : List (List Bool)),
      ∀ y ∈ (l.foldl (peelAccStep Cbits seeds B eLog d s v) (st, acc)).2, y ∈ acc ∨ y ∈ l := by
    intro l
    induction l with
    | nil => intro _ _ y hy; exact Or.inl hy
    | cons z l ih =>
      intro st acc y hy
      rw [List.foldl_cons] at hy
      unfold peelAccStep at hy
      cases hf : peelFindLayer Cbits seeds B eLog d z st with
      | none =>
        rw [hf] at hy
        rcases ih st acc y hy with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      | some j =>
        rw [hf] at hy; dsimp only at hy
        split_ifs at hy
        · rcases ih _ _ y hy with h | h
          · simp only [List.mem_append, List.mem_singleton] at h
            rcases h with h | rfl
            · exact Or.inl h
            · exact Or.inr (List.mem_cons_self ..)
          · exact Or.inr (List.mem_cons_of_mem _ h)
        · rcases ih _ _ y hy with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)
  intro y hy
  rcases hgen ys init [] y hy with h | h
  · simp at h
  · exact h

/-- Deterministic recovery lemma: if `x` is accepted into its layer for `(s, v)` and no distinct
element of `peelAcceptedList` collides with `x` under `fpBits · α`, `peelRun` returns `some x`. -/
private theorem peelRun_eq_some_of_good (Cbits fpBits : List Bool → List Bool → List Bool)
    (seeds : List (List Bool)) (m B eLog d : ℕ) (s v α : List Bool)
    {ys pref tail : List (List Bool)} {x : List Bool} (hys : ys = pref ++ x :: tail)
    (hx_notMem : x ∉ pref) (hCx : Cbits x s = v)
    {j₀ : ℕ}
    (hj₀ : peelFindLayer Cbits seeds B eLog d x
      (pref.foldl (peelLayersStep Cbits seeds B eLog d) (List.replicate (m + 1) [])) = some j₀)
    (hx_acc : peelBucketCount Cbits
      ((pref.foldl (peelLayersStep Cbits seeds B eLog d) (List.replicate (m + 1) [])).getD j₀ [])
      s v < B)
    (hno_coll : ∀ y ∈ peelAcceptedList Cbits seeds B eLog d s v (List.replicate (m + 1) []) ys,
      y ≠ x → fpBits y α ≠ fpBits x α) :
    peelRun Cbits fpBits seeds m B eLog d s v α (fpBits x α) ys = some x := by
  subst hys
  have hpref_none :
      pref.foldl (peelStep Cbits fpBits seeds B eLog d s v α (fpBits x α))
        (List.replicate (m + 1) [], none) =
      (pref.foldl (peelLayersStep Cbits seeds B eLog d) (List.replicate (m + 1) []), none) := by
    have hgen : ∀ (l : List (List Bool)), l <+: pref →
        l.foldl (peelStep Cbits fpBits seeds B eLog d s v α (fpBits x α))
          (List.replicate (m + 1) [], none) =
        (l.foldl (peelLayersStep Cbits seeds B eLog d) (List.replicate (m + 1) []), none) := by
      intro l hl
      induction l using List.reverseRecOn with
      | nil => rfl
      | append_singleton xs a ih =>
        have hxs_pref : xs <+: pref := (List.prefix_append xs [a]).trans hl
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil, ih hxs_pref]
        generalize hst :
          xs.foldl (peelLayersStep Cbits seeds B eLog d) (List.replicate (m + 1) []) = st
        unfold peelStep peelLayersStep
        dsimp only
        cases hf : peelFindLayer Cbits seeds B eLog d a st with
        | none => rfl
        | some j =>
          dsimp only
          have hfalse : (decide (Cbits a s = v) &&
              decide (peelBucketCount Cbits (st.getD j []) s v < B) &&
              decide (fpBits a α = fpBits x α)) = false := by
            by_contra hne
            have htrue : (decide (Cbits a s = v) &&
                decide (peelBucketCount Cbits (st.getD j []) s v < B) &&
                decide (fpBits a α = fpBits x α)) = true := by
              cases h : (decide (Cbits a s = v) &&
                decide (peelBucketCount Cbits (st.getD j []) s v < B) &&
                decide (fpBits a α = fpBits x α)) <;> simp_all
            simp only [Bool.and_eq_true, decide_eq_true_eq] at htrue
            obtain ⟨⟨hCa, hBa⟩, hfa⟩ := htrue
            have ha_in_acc : a ∈ peelAcceptedList Cbits seeds B eLog d s v
                (List.replicate (m + 1) []) (xs ++ [a]) := by
              unfold peelAcceptedList
              rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
              have hfst := peelAcceptedList_fst Cbits seeds B eLog d s v
                (List.replicate (m + 1) []) xs
              generalize hacc :
                xs.foldl (peelAccStep Cbits seeds B eLog d s v)
                  (List.replicate (m + 1) [], []) = acc at hfst ⊢
              unfold peelAccStep
              rw [hfst, hst, hf]
              simp only [hCa, hBa, and_self, ↓reduceIte, List.mem_append, List.mem_singleton,
                or_true]
            have ha_in_all : a ∈ peelAcceptedList Cbits seeds B eLog d s v
                (List.replicate (m + 1) []) (pref ++ x :: tail) :=
              peelAcceptedList_mem_of_prefix Cbits seeds B eLog d s v _
                (hl.trans (List.prefix_append pref (x :: tail))) ha_in_acc
            have ha_ne : a ≠ x := fun h => hx_notMem (hl.subset (by simp [h]))
            exact hno_coll a ha_in_all ha_ne hfa
          rw [hfalse]; rfl
    exact hgen pref List.prefix_rfl
  unfold peelRun
  rw [List.foldl_append, List.foldl_cons, hpref_none]
  unfold peelStep
  dsimp only
  rw [hj₀]
  have hcond : (decide (Cbits x s = v) &&
      decide (peelBucketCount Cbits
        ((pref.foldl (peelLayersStep Cbits seeds B eLog d)
          (List.replicate (m + 1) [])).getD j₀ []) s v < B) &&
      decide (fpBits x α = fpBits x α)) = true := by
    simp only [hCx, hx_acc, decide_true, Bool.and_self]
  dsimp only
  rw [hcond]
  exact foldl_peelStep_of_some ..

/-- **High-probability online peeling recovery theorem**: given an all-scales condenser
`C : BitString n → BitString d → BitString L` with entropy loss `loss`, a polynomial fingerprint
field `TrinomialField a` with
`(m + 1) * 2 ^ (loss + eLog + 5) * n * 2 ^ (eLog + 3) ≤ 2 ^ (2 * 3 ^ a)`,
and any duplicate-free list `ys` of at most `2 ^ m` length-`n` strings containing `List.ofFn x`,
online peeling recovers `List.ofFn x` with probability at least `1 - 2 ^ (-eLog)` over uniform
independent `(s, α)`. -/
theorem peelRun_good_recovery {n d L m eLog loss a : ℕ}
    {C : BitString n → BitString d → BitString L}
    {Cbits : List Bool → List Bool → List Bool}
    (hCbits : ∀ x s, Cbits (List.ofFn x) (List.ofFn s) = List.ofFn (C x s))
    {seeds : List (List Bool)} (hseeds_nd : seeds.Nodup)
    (hseeds_mem : ∀ s, s ∈ seeds ↔ s.length = d)
    (hcond : ∀ (k : ℝ), k ≤ (m : ℝ) → ∀ src : PMF (BitString n), k ≤ minEntropy src →
      IsSource (src.bind fun x => (PMF.uniformOfFintype (BitString d)).map fun s => (s, C x s))
        ((d : ℝ) + k - (loss : ℝ)) ⟨(2 : ℝ) ^ (-((eLog + 3 : ℕ) : ℤ)), by positivity⟩)
    (hfp_width : (m + 1) * 2 ^ (loss + eLog + 5) * n * 2 ^ (eLog + 3) ≤ 2 ^ (2 * 3 ^ a))
    {ys : List (List Bool)} (hnodup : ys.Nodup) (hcap : ys.length ≤ 2 ^ m)
    (hlen : ∀ y ∈ ys, y.length = n)
    (x : BitString n) (hx_mem : List.ofFn x ∈ ys) :
    1 - (2 : ℝ) ^ (-(eLog : ℤ)) ≤
      (((PMF.uniformOfFintype (BitString d)).bind fun s =>
          (PMF.uniformOfFintype (BitString (2 * 3 ^ a))).map fun α => (s, α)).toOuterMeasure
        {p | peelRun Cbits (polyFPBits (3 ^ a)) seeds m (2 ^ (loss + eLog + 5)) eLog d
          (List.ofFn p.1) (List.ofFn (C x p.1)) (List.ofFn p.2) (List.ofFn (polyFP a x p.2)) ys =
            some (List.ofFn x)}).toReal := by
  classical
  set B := 2 ^ (loss + eLog + 5)
  obtain ⟨pref, tail, hsplit⟩ := List.append_of_mem hx_mem
  have hx_notMem : List.ofFn x ∉ pref := by
    rw [hsplit, List.nodup_append] at hnodup
    intro h
    exact hnodup.2.2 (List.ofFn x) h (List.ofFn x) (List.mem_cons_self ..) rfl
  have hpref_sub : pref ++ [List.ofFn x] <+: ys := by
    refine ⟨tail, ?_⟩; simp [hsplit]
  have hplaced := peelLayers_all_placed hCbits hseeds_nd hseeds_mem hcond hnodup hcap hlen
    pref (List.ofFn x) hpref_sub
  obtain ⟨j₀, hj₀⟩ := Option.isSome_iff_exists.mp hplaced
  set st_pre := pref.foldl (peelLayersStep Cbits seeds B eLog d) (List.replicate (m + 1) [])
  have hbad_lt := (peelFindLayer_accepts Cbits seeds B eLog d (List.ofFn x) st_pre hj₀).2
  let BadS : Finset (BitString d) := Finset.univ.filter fun s =>
    B ≤ peelBucketCount Cbits (st_pre.getD j₀ []) (List.ofFn s) (Cbits (List.ofFn x) (List.ofFn s))
  have hBadS_card : BadS.card =
      peelBadSeedCount Cbits seeds B (List.ofFn x) (st_pre.getD j₀ []) := by
    have hbij : BadS.card =
        (seeds.filter fun s' => decide (B ≤ peelBucketCount Cbits (st_pre.getD j₀ []) s'
          (Cbits (List.ofFn x) s'))).toFinset.card := by
      refine Finset.card_bij (fun s _ => List.ofFn s) ?_
        (fun _ _ _ _ h => List.ofFn_injective h) ?_
      · intro s hs
        rw [List.mem_toFinset, List.mem_filter]
        exact ⟨(hseeds_mem _).mpr (List.length_ofFn ..),
          decide_eq_true (Finset.mem_filter.mp hs).2⟩
      · intro s' hs'
        rw [List.mem_toFinset, List.mem_filter] at hs'
        have hsl := (hseeds_mem s').mp hs'.1
        let sb : BitString d := fun i => s'[i.1]'(by omega)
        have hsb : List.ofFn sb = s' := by
          apply List.ext_getElem (by simp [hsl]); intro i hi hi'; simp [sb]
        exact ⟨sb, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [hsb]; exact of_decide_eq_true hs'.2⟩, hsb⟩
    rw [hbij, List.toFinset_card_of_nodup (hseeds_nd.filter _)]
    rfl
  let Joint := (PMF.uniformOfFintype (BitString d)).bind fun s =>
    (PMF.uniformOfFintype (BitString (2 * 3 ^ a))).map fun α => (s, α)
  let Good : Set (BitString d × BitString (2 * 3 ^ a)) :=
    {p | peelRun Cbits (polyFPBits (3 ^ a)) seeds m B eLog d
      (List.ofFn p.1) (List.ofFn (C x p.1)) (List.ofFn p.2) (List.ofFn (polyFP a x p.2)) ys =
        some (List.ofFn x)}
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl Joint Good
  suffices hfail : (Joint.toOuterMeasure Goodᶜ).toReal ≤ (2 : ℝ) ^ (-(eLog : ℤ)) by linarith
  have hper_s : ∀ s : BitString d, s ∉ BadS →
      ((PMF.uniformOfFintype (BitString (2 * 3 ^ a))).toOuterMeasure
        {α | (s, α) ∉ Good}).toReal ≤ (2 : ℝ) ^ (-((eLog + 3 : ℕ) : ℤ)) := by
    intro s hs_good
    have hx_acc :
        peelBucketCount Cbits (st_pre.getD j₀ []) (List.ofFn s) (List.ofFn (C x s)) < B := by
      have hnot := (Finset.mem_filter.not.mp hs_good)
      simp only [Finset.mem_univ, true_and, not_le, hCbits] at hnot
      exact hnot
    let accList := peelAcceptedList Cbits seeds B eLog d (List.ofFn s) (List.ofFn (C x s))
      (List.replicate (m + 1) []) ys
    have hacc_len : accList.length ≤ (m + 1) * B :=
      peelAcceptedList_length_le Cbits seeds m B eLog d _ _ ys
    let Coll : Finset (BitString (2 * 3 ^ a)) :=
      Finset.univ.filter fun α =>
        ∃ y ∈ accList, y ≠ List.ofFn x ∧
          polyFPBits (3 ^ a) y (List.ofFn α) = List.ofFn (polyFP a x α)
    have hsub_coll : {α : BitString (2 * 3 ^ a) | (s, α) ∉ Good} ⊆ (Coll : Set _) := by
      intro α hα
      by_contra hnot
      apply hα
      have hno_coll : ∀ y ∈ accList, y ≠ List.ofFn x →
          polyFPBits (3 ^ a) y (List.ofFn α) ≠ polyFPBits (3 ^ a) (List.ofFn x) (List.ofFn α) := by
        intro y hy hne heq
        rw [polyFPBits_ofFn] at heq
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy, hne, heq⟩)
      have hrec := peelRun_eq_some_of_good Cbits (polyFPBits (3 ^ a)) seeds m B eLog d
        (List.ofFn s) (List.ofFn (C x s)) (List.ofFn α) hsplit hx_notMem (hCbits x s) hj₀
        hx_acc hno_coll
      simpa only [Good, Set.mem_ofPred_eq, polyFPBits_ofFn] using hrec
    have hColl_card : Coll.card ≤ (m + 1) * B * n := by
      let CollOf (y : List Bool) : Finset (BitString (2 * 3 ^ a)) :=
        Finset.univ.filter fun α =>
          y ≠ List.ofFn x ∧ polyFPBits (3 ^ a) y (List.ofFn α) = List.ofFn (polyFP a x α)
      have hsubU : Coll ⊆ accList.toFinset.biUnion CollOf := by
        intro α hα
        obtain ⟨y, hy, hne, heq⟩ := (Finset.mem_filter.mp hα).2
        exact Finset.mem_biUnion.mpr ⟨y, List.mem_toFinset.mpr hy,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, heq⟩⟩
      have hper_y : ∀ y ∈ accList.toFinset, (CollOf y).card ≤ n := by
        intro y hy
        have hy_acc := List.mem_toFinset.mp hy
        have hy_ys := peelAcceptedList_subset Cbits seeds B eLog d _ _ _ ys y hy_acc
        have hyl := hlen y hy_ys
        let yb : BitString n := fun i => y[i.1]'(by omega)
        have hyb : List.ofFn yb = y := by
          apply List.ext_getElem (by simp [hyl]); intro i hi hi'; simp [yb]
        by_cases hxy : yb = x
        · have hnil : CollOf y = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro α hα
            exact (Finset.mem_filter.mp hα).2.1 (hyb.symm.trans (congrArg List.ofFn hxy))
          rw [hnil]; simp
        · have hsubC : CollOf y ⊆ Finset.univ.filter fun α => polyFP a yb α = polyFP a x α := by
            intro α hα
            have heq := (Finset.mem_filter.mp hα).2.2
            rw [← hyb, polyFPBits_ofFn] at heq
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.ofFn_injective heq⟩
          exact (Finset.card_le_card hsubC).trans (card_polyFP_collision_le a hxy)
      calc Coll.card ≤ (accList.toFinset.biUnion CollOf).card := Finset.card_le_card hsubU
        _ ≤ ∑ y ∈ accList.toFinset, (CollOf y).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ accList.toFinset, n := Finset.sum_le_sum hper_y
        _ = accList.toFinset.card * n := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ accList.length * n := Nat.mul_le_mul_right n (List.toFinset_card_le _)
        _ ≤ (m + 1) * B * n := Nat.mul_le_mul_right n hacc_len
    have hmeas_coll :
        ((PMF.uniformOfFintype (BitString (2 * 3 ^ a))).toOuterMeasure (Coll : Set _)).toReal =
          (Coll.card : ℝ) / (2 : ℝ) ^ (2 * 3 ^ a) := by
      rw [PMF.toOuterMeasure_apply_finset, ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
      have hsum : ∑ α ∈ Coll, (PMF.uniformOfFintype (BitString (2 * 3 ^ a)) α).toReal =
          ∑ _α ∈ Coll, ((2 : ℝ) ^ (2 * 3 ^ a))⁻¹ :=
        Finset.sum_congr rfl fun _ _ => by
          simp [PMF.uniformOfFintype_apply, Fintype.card_bool, Fintype.card_fin]
      rw [hsum, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    calc ((PMF.uniformOfFintype (BitString (2 * 3 ^ a))).toOuterMeasure
            {α | (s, α) ∉ Good}).toReal
        ≤ ((PMF.uniformOfFintype (BitString (2 * 3 ^ a))).toOuterMeasure (Coll : Set _)).toReal :=
          Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub_coll
      _ = (Coll.card : ℝ) / (2 : ℝ) ^ (2 * 3 ^ a) := hmeas_coll
      _ ≤ (((m + 1) * B * n : ℕ) : ℝ) / (2 : ℝ) ^ (2 * 3 ^ a) := by gcongr
      _ ≤ (2 : ℝ) ^ (-((eLog + 3 : ℕ) : ℤ)) := by
          rw [zpow_neg, zpow_natCast, inv_eq_one_div,
            div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          exact_mod_cast hfp_width
  have hJoint_eq : (Joint.toOuterMeasure Goodᶜ).toReal =
      ∑ s : BitString d, ((2 : ℝ) ^ d)⁻¹ *
        ((PMF.uniformOfFintype (BitString (2 * 3 ^ a))).toOuterMeasure
          {α | (s, α) ∉ Good}).toReal := by
    simp only [Joint, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply]
    rw [tsum_fintype, ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.toOuterMeasure_ne_top _ _))]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rfl
  rw [hJoint_eq]
  have hbad_prob : (BadS.card : ℝ) / (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (-((eLog + 2 : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (hBadS_card ▸ hbad_lt.le)
  have hsum_le : ∑ s : BitString d, ((2 : ℝ) ^ d)⁻¹ *
      ((PMF.uniformOfFintype (BitString (2 * 3 ^ a))).toOuterMeasure
        {α | (s, α) ∉ Good}).toReal ≤
      (BadS.card : ℝ) / (2 : ℝ) ^ d + (2 : ℝ) ^ (-((eLog + 3 : ℕ) : ℤ)) := by
    calc ∑ s : BitString d, ((2 : ℝ) ^ d)⁻¹ *
          ((PMF.uniformOfFintype (BitString (2 * 3 ^ a))).toOuterMeasure
            {α | (s, α) ∉ Good}).toReal
        ≤ ∑ s : BitString d, ((if s ∈ BadS then ((2 : ℝ) ^ d)⁻¹ else 0) +
            ((2 : ℝ) ^ d)⁻¹ * (2 : ℝ) ^ (-((eLog + 3 : ℕ) : ℤ))) := by
          refine Finset.sum_le_sum fun s _ => ?_
          by_cases hs : s ∈ BadS
          · rw [ite_eq_left hs]
            have h1 := Cslib.Probability.PMF.toOuterMeasure_toReal_le_one
              (PMF.uniformOfFintype (BitString (2 * 3 ^ a))) {α | (s, α) ∉ Good}
            have h0 : (0 : ℝ) ≤ ((2 : ℝ) ^ d)⁻¹ * (2 : ℝ) ^ (-((eLog + 3 : ℕ) : ℤ)) := by
              positivity
            nlinarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ d)⁻¹ by positivity]
          · rw [ite_eq_right hs, zero_add]
            exact mul_le_mul_of_nonneg_left (hper_s s hs) (by positivity)
      _ = (∑ s : BitString d, if s ∈ BadS then ((2 : ℝ) ^ d)⁻¹ else 0) +
            ∑ _s : BitString d, ((2 : ℝ) ^ d)⁻¹ * (2 : ℝ) ^ (-((eLog + 3 : ℕ) : ℤ)) :=
          Finset.sum_add_distrib
      _ = (BadS.card : ℝ) / (2 : ℝ) ^ d + (2 : ℝ) ^ (-((eLog + 3 : ℕ) : ℤ)) := by
          congr 1
          · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
              div_eq_mul_inv]
          · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
              mul_inv_cancel₀ (by positivity), one_mul]
  have hcomb : (2 : ℝ) ^ (-((eLog + 2 : ℕ) : ℤ)) + (2 : ℝ) ^ (-((eLog + 3 : ℕ) : ℤ)) ≤
      (2 : ℝ) ^ (-(eLog : ℤ)) := by
    have h2 : (2 : ℝ) ^ (-((eLog + 2 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(eLog : ℤ)) / 4 := by
      simp only [zpow_neg, zpow_natCast, pow_add]; norm_num; ring
    have h3 : (2 : ℝ) ^ (-((eLog + 3 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(eLog : ℤ)) / 8 := by
      simp only [zpow_neg, zpow_natCast, pow_add]; norm_num; ring
    rw [h2, h3]
    have : (0 : ℝ) ≤ (2 : ℝ) ^ (-(eLog : ℤ)) := by positivity
    linarith
  linarith

end CslibFrontier.Probability.Extractor
