module

public import CslibFrontier.Foundations.FieldTheory.Finite.TrinomialCode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.List.Binary
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Trevisan Strong Extractor via Hartman–Raz Weak Designs

Constructs an explicit polynomial-time `𝔽₂`-linear strong seeded extractor using:

1. A polynomial-time Hartman–Raz polynomial weak design `polyWeakDesign` with overlap factor
   `r = 4` and universe size `t * 2 ^ ⌈log₂ (2 * t)⌉ ≤ 4 * t ^ 2`, built over
   `Cslib.BinaryField (Nat.clog 2 (2 * t))`.
2. The resulting polynomial-time strong extractor `polyTrevisanExt` / `polyTrevisanBits` combining
   `polyWeakDesign` with `trinomialRSHadamardCode`, achieving seed length `O(log² (n * m / ε))`
   and entropy threshold `4 * m + 3 * log₂ (m / ε) + 2 ≤ k`.

## Main definitions

* `CslibFrontier.Probability.Extractor.polyWeakDesign`: Hartman–Raz polynomial weak design (`r =
  4`).
* `CslibFrontier.Probability.Extractor.polyTrevisanExt`, `polyTrevisanBits`: polynomial-time
  Trevisan
  strong seeded extractor and its bit-list realization.

## Main results

* `CslibFrontier.Probability.Extractor.computableInPolyTime_unary_log`: variable-base discrete
  logarithm
  in polynomial time on unary inputs.
* `CslibFrontier.Probability.Extractor.isLinearStrongExtractor_polyTrevisan`: strong extraction
  guarantee.
* `CslibFrontier.Probability.Extractor.computableInPolyTime_polyTrevisanBits`: polynomial-time
  certificate.
-/

public section

namespace CslibFrontier.Probability.Extractor

open CslibFrontier.Foundations.FieldTheory.Finite

open Cslib Cslib.AffineDisperser.Li Cslib.BinaryField Cslib.BitString
open Cslib.Probability Finset Polynomial Turing.MultiTapeTM ComputableInPolyTime

attribute [local irreducible] ComputableInPolyTime

/-! ### 1. Variable-base unary logarithm and Hartman–Raz polynomial weak design -/

/-- Variable-base discrete logarithm `Nat.log q m` is polynomial-time on unary `(q, m)`. -/
@[fun_prop]
theorem computableInPolyTime_unary_log :
    ComputableInPolyTime (fun p : ℕ × ℕ => Nat.log p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  let step (q : ℕ) (state : ℕ × ℕ) : ℕ × ℕ :=
    if 2 ≤ q ∧ q ≤ state.1 then (state.1 / q, state.2 + 1) else state
  have hstep : ComputableInPolyTime (fun r : (ℕ × (ℕ × ℕ)) × Bool => step r.1.1 r.1.2)
      (encPair (encPair encUnary (encPair encUnary encUnary)) encBool)
      (encPair encUnary encUnary) := by
    have htest : ComputableInPolyTime
        (fun r : (ℕ × (ℕ × ℕ)) × Bool => decide (2 ≤ r.1.1) && decide (r.1.1 ≤ r.1.2.1))
        (encPair (encPair encUnary (encPair encUnary encUnary)) encBool) encBool := by fun_prop
    have hdiv : ComputableInPolyTime
        (fun r : (ℕ × (ℕ × ℕ)) × Bool => (r.1.2.1 / r.1.1, r.1.2.2 + 1))
        (encPair (encPair encUnary (encPair encUnary encUnary)) encBool)
        (encPair encUnary encUnary) := by fun_prop
    have helse : ComputableInPolyTime
        (fun r : (ℕ × (ℕ × ℕ)) × Bool => r.1.2)
        (encPair (encPair encUnary (encPair encUnary encUnary)) encBool)
        (encPair encUnary encUnary) := (fst _ _).snd'
    have hite := ComputableInPolyTime.ite htest hdiv helse
    convert hite using 1
    funext r
    simp only [step, Bool.and_eq_true, decide_eq_true_eq]
  have hinv : ∀ p : ℕ × ℕ,
      let f := (List.replicate p.2 true).foldl (fun st _ => step p.1 st) (p.2, 0)
      f.2 = Nat.log p.1 p.2 := by
    intro p
    rcases le_or_gt p.1 1 with hq | hq
    · have hconst : ∀ k : ℕ,
          (List.replicate k true).foldl (fun st _ => step p.1 st) (p.2, 0) = (p.2, 0) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [List.replicate_succ', List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
          simp [step, show ¬ 2 ≤ p.1 by omega]
      rw [hconst, Nat.log_of_left_le_one hq]
    · have hloop : ∀ k : ℕ,
          let st := (List.replicate k true).foldl (fun st _ => step p.1 st) (p.2, 0)
          st.1 ≤ p.2 ∧ st.2 ≤ k ∧ (st.1 < p.1 ∨ st.1 + k ≤ p.2) ∧
            Nat.log p.1 st.1 + st.2 = Nat.log p.1 p.2 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          set st := (List.replicate k true).foldl (fun st _ => step p.1 st) (p.2, 0)
          rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil]
          change (step p.1 st).1 ≤ p.2 ∧ (step p.1 st).2 ≤ k + 1 ∧
            ((step p.1 st).1 < p.1 ∨ (step p.1 st).1 + (k + 1) ≤ p.2) ∧
            Nat.log p.1 (step p.1 st).1 + (step p.1 st).2 = Nat.log p.1 p.2
          dsimp only [step]
          split_ifs with htest
          · have hdrop : st.1 / p.1 < st.1 :=
              Nat.div_lt_self (lt_of_lt_of_le (by omega) htest.2) hq
            have hprog := ih.2.2.1.resolve_left (by omega)
            have hlog := Nat.log_of_one_lt_of_le hq htest.2
            exact ⟨(Nat.div_le_self _ _).trans ih.1, by omega, Or.inr (by omega),
              by dsimp only; omega⟩
          · exact ⟨ih.1, by omega, Or.inl (by omega), ih.2.2.2⟩
      have hf := hloop p.2
      have hsmall : ((List.replicate p.2 true).foldl (fun st _ => step p.1 st) (p.2, 0)).1 <
          p.1 := by
        rcases hf.2.2.1 with h | h <;> omega
      have := hf.2.2.2
      rw [Nat.log_of_lt hsmall, zero_add] at this
      exact this
  have hB : PolyBounded (fun p : ℕ × ℕ => (encPair encUnary encUnary p).length)
      (fun p => 3 * p.2 + 1) := by
    have h3 : ComputableInPolyTime (fun p : ℕ × ℕ => 3 * p.2 + 1)
        (encPair encUnary encUnary) encUnary := by fun_prop
    exact h3.polyBounded
  have hfold := foldlWith (encA := encBool) (encL := encBits)
    (par := Prod.fst) (list := fun p : ℕ × ℕ => List.replicate p.2 true)
    (init := fun p : ℕ × ℕ => (p.2, 0)) (step := fun q st _ => step q st)
    (fst encUnary encUnary) (by fun_prop) (by fun_prop) hstep hB (fun p i hi => by
      simp only [List.take_replicate, length_encPair, encUnary_apply, List.length_replicate]
      have hstep_le : ∀ k : ℕ,
          let st := (List.replicate k true).foldl (fun st _ => step p.1 st) (p.2, 0)
          st.1 ≤ p.2 ∧ st.2 ≤ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          set st := (List.replicate k true).foldl (fun st _ => step p.1 st) (p.2, 0)
          rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil]
          change (step p.1 st).1 ≤ p.2 ∧ (step p.1 st).2 ≤ k + 1
          dsimp only [step]
          split_ifs
          · exact ⟨(Nat.div_le_self _ _).trans ih.1, by omega⟩
          · exact ⟨ih.1, by omega⟩
      have hle := hstep_le (min i p.2)
      simp only [List.length_replicate] at hi
      omega)
  have hres := hfold.snd'
  simpa only [Function.comp_def, hinv] using hres

/-- Binary-field degree `b = ⌈log₂ (2 * t)⌉` used by the Hartman–Raz polynomial weak design. -/
@[expose] def designFieldDeg (t : ℕ) : ℕ := Nat.clog 2 (2 * t)

/-- Base-`q` field size `q = 2 ^ designFieldDeg t` used by `polyWeakDesign`. -/
@[expose] def designFieldCard (t : ℕ) : ℕ := 2 ^ designFieldDeg t

/-- Degree bound `deg = ⌊log_q m⌋ + 1` of the Hartman–Raz polynomials. -/
@[expose] def designPolyDeg (t m : ℕ) : ℕ := Nat.log (designFieldCard t) m + 1

private theorem designFieldDeg_pos {t : ℕ} (ht : 0 < t) : 0 < designFieldDeg t := by
  unfold designFieldDeg
  rw [Nat.lt_clog_iff_pow_lt one_lt_two]
  omega

private theorem two_mul_le_designFieldCard (t : ℕ) : 2 * t ≤ designFieldCard t := by
  unfold designFieldCard designFieldDeg
  exact Nat.le_pow_clog one_lt_two (2 * t)

private theorem designFieldCard_lt {t : ℕ} (ht : 0 < t) : designFieldCard t < 4 * t := by
  unfold designFieldCard designFieldDeg
  have hpos : 0 < Nat.clog 2 (2 * t) := designFieldDeg_pos ht
  have hprev : 2 ^ (Nat.clog 2 (2 * t) - 1) < 2 * t := by
    rw [← Nat.lt_clog_iff_pow_lt one_lt_two]
    omega
  have hpow : 2 ^ Nat.clog 2 (2 * t) = 2 * 2 ^ (Nat.clog 2 (2 * t) - 1) := by
    conv_lhs => rw [show Nat.clog 2 (2 * t) = (Nat.clog 2 (2 * t) - 1) + 1 by omega, pow_succ']
  omega

/-- Embed a natural `u < 2 ^ b` into `BinaryField b` via its `b` low binary bits. -/
private noncomputable def designEmbed (b : ℕ) (hb : b ≠ 0) (u : ℕ) : BinaryField b :=
  fieldOfBits (BinaryField.basis hb) (lowBits b u)

private theorem designEmbed_injOn {b : ℕ} (hb : b ≠ 0) {u v : ℕ}
    (hu : u < 2 ^ b) (hv : v < 2 ^ b) (h : designEmbed b hb u = designEmbed b hb v) : u = v := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  by_cases hj : j < b
  · have hbits := congrArg (fun z => BinaryField.equivBits hb z ⟨j, hj⟩) h
    simp only [designEmbed, equivBits_fieldOfBits, lowBits, List.getD_eq_getElem?_getD] at hbits
    rw [List.getElem?_eq_getElem (by simp [hj]), List.getElem?_eq_getElem (by simp [hj]),
      Option.getD_some, Option.getD_some, List.getElem_map, List.getElem_map] at hbits
    simpa using hbits
  · rw [Nat.testBit_lt_two_pow (hu.trans_le (Nat.pow_le_pow_right two_pos (by omega))),
      Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right two_pos (by omega)))]

/-- The `i`-th Hartman–Raz polynomial over `BinaryField (designFieldDeg t)` whose coefficients
are the base-`q` digits of `i`. -/
private noncomputable def designPoly (t m : ℕ) (ht : 0 < t) (i : ℕ) :
    Polynomial (BinaryField (designFieldDeg t)) :=
  ∑ r ∈ Finset.range (designPolyDeg t m),
    Polynomial.C (designEmbed (designFieldDeg t) (designFieldDeg_pos ht).ne'
      ((i / (designFieldCard t) ^ r) % designFieldCard t)) * X ^ r

private theorem coeff_designPoly (t m : ℕ) (ht : 0 < t) (i r : ℕ) :
    (designPoly t m ht i).coeff r =
      if r < designPolyDeg t m then
        designEmbed (designFieldDeg t) (designFieldDeg_pos ht).ne'
          ((i / (designFieldCard t) ^ r) % designFieldCard t)
      else 0 := by
  rw [designPoly]
  change (Polynomial.lcoeff (BinaryField (designFieldDeg t)) r) _ = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]

private theorem degree_designPoly_lt (t m : ℕ) (ht : 0 < t) (i : ℕ) :
    (designPoly t m ht i).degree < designPolyDeg t m := by
  refine (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun r hr => ?_
  rw [coeff_designPoly, ite_eq_right (by omega)]

private theorem designPoly_injOn {t m : ℕ} (ht : 0 < t)
    {i j : ℕ} (hi : i < m) (hj : j < m) (h : designPoly t m ht i = designPoly t m ht j) :
    i = j := by
  set q := designFieldCard t
  have hq : 1 < q := by have := two_mul_le_designFieldCard t; omega
  have hlt : m < q ^ designPolyDeg t m := Nat.lt_pow_succ_log_self hq m
  have hdigits : ∀ k ≤ designPolyDeg t m, i % q ^ k = j % q ^ k := by
    intro k hk
    induction k with
    | zero => simp [Nat.mod_one]
    | succ k ih =>
      have hk_lt : k < designPolyDeg t m := by omega
      have hcoeff := congrArg (fun p => p.coeff k) h
      rw [coeff_designPoly, coeff_designPoly, ite_eq_left hk_lt, ite_eq_left hk_lt] at hcoeff
      have hdig : i / q ^ k % q = j / q ^ k % q :=
        designEmbed_injOn (designFieldDeg_pos ht).ne'
          (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity)) hcoeff
      have hsplit (x : ℕ) : x % q ^ (k + 1) = (x / q ^ k % q) * q ^ k + x % q ^ k := by
        have h1 := Nat.div_add_mod x (q ^ k)
        have h2 := Nat.div_add_mod (x / q ^ k) q
        have hlt_rem : (x / q ^ k % q) * q ^ k + x % q ^ k < q ^ (k + 1) := by
          have ha : x / q ^ k % q + 1 ≤ q := Nat.mod_lt _ (by omega)
          have hb : x % q ^ k < q ^ k := Nat.mod_lt _ (by positivity)
          calc (x / q ^ k % q) * q ^ k + x % q ^ k
              < (x / q ^ k % q) * q ^ k + q ^ k := Nat.add_lt_add_left hb _
            _ = (x / q ^ k % q + 1) * q ^ k := by ring
            _ ≤ q * q ^ k := Nat.mul_le_mul_right _ ha
            _ = q ^ (k + 1) := (pow_succ' _ _).symm
        have hdecomp : x = q ^ (k + 1) * (x / q ^ k / q) +
            ((x / q ^ k % q) * q ^ k + x % q ^ k) := by
          calc x = q ^ k * (x / q ^ k) + x % q ^ k := h1.symm
            _ = q ^ k * (q * (x / q ^ k / q) + x / q ^ k % q) + x % q ^ k := by rw [h2]
            _ = q ^ (k + 1) * (x / q ^ k / q) + ((x / q ^ k % q) * q ^ k + x % q ^ k) := by
                rw [pow_succ']; ring
        conv_lhs => rw [hdecomp]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_rem]
      rw [hsplit i, hsplit j, hdig, ih (by omega)]
  have hfinal := hdigits (designPolyDeg t m) le_rfl
  rwa [Nat.mod_eq_of_lt (hi.trans hlt), Nat.mod_eq_of_lt (hj.trans hlt)] at hfinal

/-- Evaluation map `u ↦ p_i(ι u)` from `Fin t` to `Fin (designFieldCard t)`. -/
private noncomputable def designGraphFn (t m : ℕ) (ht : 0 < t) (i : Fin m) (u : Fin t) :
    Fin (designFieldCard t) :=
  BitString.equivFin (designFieldDeg t)
    (BinaryField.equivBits (designFieldDeg_pos ht).ne'
      ((designPoly t m ht i.1).eval
        (designEmbed (designFieldDeg t) (designFieldDeg_pos ht).ne' u.1)))

/-- Graph block of `f : Fin t → Fin q` embedded into `Fin (t * q)`. -/
private def designGraphBlock {t q : ℕ} (f : Fin t → Fin q) : Finset (Fin (t * q)) :=
  Finset.univ.map ⟨fun u : Fin t => finProdFinEquiv (u, f u),
    fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)⟩

private theorem card_designGraphBlock {t q : ℕ} (f : Fin t → Fin q) :
    #(designGraphBlock f) = t := by
  rw [designGraphBlock, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem card_inter_designGraphBlock {t q : ℕ} (f g : Fin t → Fin q) :
    #(designGraphBlock f ∩ designGraphBlock g) = #{u : Fin t | f u = g u} := by
  have heq : designGraphBlock f ∩ designGraphBlock g =
      ({u : Fin t | f u = g u} : Finset (Fin t)).map
        ⟨fun u : Fin t => finProdFinEquiv (u, f u),
          fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)⟩ := by
    ext p
    simp only [designGraphBlock, Finset.mem_inter, Finset.mem_map, Finset.mem_univ, true_and,
      Finset.mem_filter]
    constructor
    · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
      change finProdFinEquiv (u, f u) = p at hu
      change finProdFinEquiv (v, g v) = p at hv
      obtain ⟨rfl, hfg⟩ := Prod.ext_iff.mp (finProdFinEquiv.injective (hu.trans hv.symm))
      exact ⟨u, hfg, hu⟩
    · rintro ⟨u, hfg, hu⟩
      change finProdFinEquiv (u, f u) = p at hu
      exact ⟨⟨u, hu⟩, ⟨u, by change finProdFinEquiv (u, g u) = p; rw [← hfg, hu]⟩⟩
  rw [heq, Finset.card_map]

private theorem strictMono_finProdFinEquiv_graph {t q : ℕ} (f : Fin t → Fin q) :
    StrictMono (fun u : Fin t => finProdFinEquiv (u, f u)) := by
  intro u₁ u₂ hlt
  change (f u₁).1 + q * u₁.1 < (f u₂).1 + q * u₂.1
  have hu : u₁.1 + 1 ≤ u₂.1 := hlt
  have hv₁ : (f u₁).1 < q := (f u₁).2
  nlinarith

/-- Key counting lemma for the Hartman–Raz polynomial weak design: for any fixed `i : Fin m`
and any subset `A : Finset (Fin t)`, the number of `j < i` whose polynomials agree with `p_i`
on every point of `A` is at most `(2 * m) / q ^ #A`. -/
private theorem card_agree_designPoly_le {t m : ℕ} (ht : 0 < t) (hm : 0 < m)
    (i : Fin m) (A : Finset (Fin t)) :
    (#({j : Fin i | ∀ u ∈ A, designGraphFn t m ht i u =
        designGraphFn t m ht (Fin.castLE i.isLt.le j) u} : Finset (Fin i)) : ℝ) ≤
      (2 * (m : ℝ)) * ((designFieldCard t : ℝ)⁻¹) ^ #A := by
  set b := designFieldDeg t
  have hb : b ≠ 0 := (designFieldDeg_pos ht).ne'
  set q := designFieldCard t
  have hqb : q = 2 ^ b := rfl
  have hq_pos : 0 < q := hqb ▸ Nat.two_pow_pos b
  have hq_gt : 1 < q := by have := two_mul_le_designFieldCard t; omega
  have ht_lt_2b : t < 2 ^ b := by have := two_mul_le_designFieldCard t; omega
  set d := designPolyDeg t m
  have hd_pos : 0 < d := Nat.succ_pos _
  set L := (m + q ^ (d - 1) - 1) / q ^ (d - 1)
  have hqpow_le : q ^ (d - 1) ≤ m := by
    simp only [d, designPolyDeg, Nat.add_sub_cancel]
    exact Nat.pow_log_le_self q hm.ne'
  have hL_mul : L * q ^ (d - 1) ≤ 2 * m := by
    have h1 : L * q ^ (d - 1) ≤ m + q ^ (d - 1) - 1 := Nat.div_mul_le_self _ _
    omega
  by_cases hA : d ≤ #A
  · have hempty : ({j : Fin i | ∀ u ∈ A, designGraphFn t m ht i u =
        designGraphFn t m ht (Fin.castLE i.isLt.le j) u} : Finset (Fin i)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      have hagree := (Finset.mem_filter.mp hj).2
      let ι : Fin t ↪ BinaryField b :=
        ⟨fun u => designEmbed b hb u.1, fun u v huv => Fin.ext <|
          designEmbed_injOn hb (lt_trans u.2 ht_lt_2b) (lt_trans v.2 ht_lt_2b) huv⟩
      have hpeq : designPoly t m ht i.1 = designPoly t m ht j.1 := by
        refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq (A.map ι) ?_ ?_
        · have hsub : (designPoly t m ht i.1 - designPoly t m ht j.1).degree < d :=
            (Polynomial.degree_sub_le _ _).trans_lt
              (max_lt (degree_designPoly_lt t m ht i.1) (degree_designPoly_lt t m ht j.1))
          rw [Finset.card_map]
          exact hsub.trans_le (by exact_mod_cast hA)
        · intro x hx
          rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
          have hfu := hagree u hu
          have hfb := (BitString.equivFin b).injective hfu
          exact (BinaryField.equivBits hb).injective hfb
      have hij := designPoly_injOn ht i.2 (lt_trans j.2 i.2) hpeq
      exact absurd hij (ne_of_gt j.2)
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity
  · push Not at hA
    let ι : Fin t ↪ BinaryField b :=
      ⟨fun u => designEmbed b hb u.1, fun u v huv => Fin.ext <|
        designEmbed_injOn hb (lt_trans u.2 ht_lt_2b) (lt_trans v.2 ht_lt_2b) huv⟩
    let g : Polynomial (BinaryField b) := ∏ u ∈ A, (X - C (ι u))
    have hg_monic : g.Monic :=
      Polynomial.monic_prod_of_monic A _ fun _ _ => Polynomial.monic_X_sub_C _
    have hg_deg : g.natDegree = #A := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
      simp
    have hg_ne : g ≠ 0 := hg_monic.ne_zero
    let S := ({j : Fin i | ∀ u ∈ A, designGraphFn t m ht i u =
      designGraphFn t m ht (Fin.castLE i.isLt.le j) u} : Finset (Fin i))
    have htop_lt (j : Fin i) : (j.1 / q ^ (d - 1)) % q < L := by
      have hdiv_lt : j.1 / q ^ (d - 1) < L := by
        have hjm : j.1 < m := lt_trans j.2 i.2
        have hpos : 0 < q ^ (d - 1) := by positivity
        rw [Nat.div_lt_iff_lt_mul hpos]
        have hceil : m ≤ L * q ^ (d - 1) := by
          have h1 := Nat.div_add_mod (m + q ^ (d - 1) - 1) (q ^ (d - 1))
          have h2 := Nat.mod_lt (m + q ^ (d - 1) - 1) hpos
          have h3 : q ^ (d - 1) * L = L * q ^ (d - 1) := mul_comm _ _
          have h1' : q ^ (d - 1) * L + (m + q ^ (d - 1) - 1) % q ^ (d - 1) =
              m + q ^ (d - 1) - 1 := h1
          omega
        omega
      exact (Nat.mod_le _ _).trans_lt hdiv_lt
    let encode (j : Fin i) : Fin L × (Fin (d - 1 - #A) → BinaryField b) :=
      let h := (designPoly t m ht j.1 - designPoly t m ht i.1) /ₘ g
      (⟨(j.1 / q ^ (d - 1)) % q, htop_lt j⟩, fun r => h.coeff r.1)
    have hcard_le : #S ≤ L * q ^ (d - 1 - #A) := by
      have hinj : Set.InjOn encode S := by
        intro j₁ hj₁ j₂ hj₂ heq
        have hdiv_eq (j : Fin i) (hj : j ∈ S) :
            g * ((designPoly t m ht j.1 - designPoly t m ht i.1) /ₘ g) =
              designPoly t m ht j.1 - designPoly t m ht i.1 := by
          have hdvd : g ∣ designPoly t m ht j.1 - designPoly t m ht i.1 := by
            refine Finset.prod_dvd_of_coprime ?_ ?_
            · intro u₁ hu₁ u₂ hu₂ hne
              exact Polynomial.pairwise_coprime_X_sub_C ι.injective hne
            · intro u hu
              rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero]
              have hfu := (Finset.mem_filter.mp hj).2 u hu
              exact ((BinaryField.equivBits hb).injective
                ((BitString.equivFin b).injective hfu)).symm
          have hrem := Polynomial.modByMonic_add_div
            (designPoly t m ht j.1 - designPoly t m ht i.1) g
          rw [(Polynomial.modByMonic_eq_zero_iff_dvd hg_monic).mpr hdvd, zero_add] at hrem
          exact hrem
        set h₁ := (designPoly t m ht j₁.1 - designPoly t m ht i.1) /ₘ g
        set h₂ := (designPoly t m ht j₂.1 - designPoly t m ht i.1) /ₘ g
        have hh_deg (j : Fin i) (hj : j ∈ S) :
            ((designPoly t m ht j.1 - designPoly t m ht i.1) /ₘ g).degree < (d - #A : ℕ) := by
          set h := (designPoly t m ht j.1 - designPoly t m ht i.1) /ₘ g
          by_cases hh0 : h = 0
          · rw [hh0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · have hmul_deg : (g * h).degree < d := by
              rw [hdiv_eq j hj]
              exact (Polynomial.degree_sub_le _ _).trans_lt
                (max_lt (degree_designPoly_lt t m ht j.1) (degree_designPoly_lt t m ht i.1))
            rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hg_ne, hg_deg,
              Polynomial.degree_eq_natDegree hh0] at hmul_deg
            rw [Polynomial.degree_eq_natDegree hh0]
            norm_cast at hmul_deg ⊢
            omega
        have htop_coeff (j : Fin i) (hj : j ∈ S) :
            ((designPoly t m ht j.1 - designPoly t m ht i.1) /ₘ g).coeff (d - 1 - #A) =
              (designPoly t m ht j.1).coeff (d - 1) - (designPoly t m ht i.1).coeff (d - 1) := by
          set h := (designPoly t m ht j.1 - designPoly t m ht i.1) /ₘ g
          have hc := congrArg (fun p => p.coeff (d - 1)) (hdiv_eq j hj)
          rw [Polynomial.coeff_sub] at hc
          rw [← hc, Polynomial.coeff_mul]
          have hdeg_lt : ∀ r, d - #A ≤ r → h.coeff r = 0 :=
            fun r hr => Polynomial.coeff_eq_zero_of_degree_lt
              ((hh_deg j hj).trans_le (by exact_mod_cast hr))
          rw [Finset.sum_eq_single (#A, d - 1 - #A)]
          · rw [← hg_deg, hg_monic.coeff_natDegree, one_mul]
          · rintro ⟨a, c⟩ hmem hne
            have hac : a + c = d - 1 := Finset.mem_antidiagonal.mp hmem
            by_cases ha : #A < a
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hg_deg ▸ ha), zero_mul]
            · have hc_ge : d - #A ≤ c := by
                have : a ≠ #A := fun h => hne (Prod.ext h (by omega))
                omega
              rw [hdeg_lt c hc_ge, mul_zero]
          · intro hnot
            exfalso
            apply hnot
            rw [Finset.mem_antidiagonal]
            omega
        have hh_eq : h₁ = h₂ := by
          ext r
          rcases lt_trichotomy r (d - 1 - #A) with hlt | rfl | hgt
          · exact congrFun (congrArg Prod.snd heq) ⟨r, hlt⟩
          · rw [htop_coeff j₁ hj₁, htop_coeff j₂ hj₂]
            have hdig : j₁.1 / q ^ (d - 1) % q = j₂.1 / q ^ (d - 1) % q :=
              congrArg (fun x => x.1.1) heq
            rw [coeff_designPoly t m ht j₁.1 (d - 1), coeff_designPoly t m ht j₂.1 (d - 1),
              ite_eq_left (by omega), ite_eq_left (by omega)]
            change designEmbed b hb (j₁.1 / q ^ (d - 1) % q) - _ =
              designEmbed b hb (j₂.1 / q ^ (d - 1) % q) - _
            rw [hdig]
          · rw [Polynomial.coeff_eq_zero_of_degree_lt
              ((hh_deg j₁ hj₁).trans_le (by exact_mod_cast (by omega : d - #A ≤ r))),
              Polynomial.coeff_eq_zero_of_degree_lt
              ((hh_deg j₂ hj₂).trans_le (by exact_mod_cast (by omega : d - #A ≤ r)))]
        have hp_eq : designPoly t m ht j₁.1 = designPoly t m ht j₂.1 := by
          have hsub : designPoly t m ht j₁.1 - designPoly t m ht i.1 =
              designPoly t m ht j₂.1 - designPoly t m ht i.1 := by
            rw [← hdiv_eq j₁ hj₁, ← hdiv_eq j₂ hj₂]
            exact congrArg (g * ·) hh_eq
          exact sub_left_inj.mp hsub
        exact Fin.ext (designPoly_injOn ht (lt_trans j₁.2 i.2) (lt_trans j₂.2 i.2) hp_eq)
      calc #S = #(S.image encode) := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card (Fin L × (Fin (d - 1 - #A) → BinaryField b)) := Finset.card_le_univ _
        _ = L * q ^ (d - 1 - #A) := by
          simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const,
            Finset.card_univ, BinaryField.card hb, hqb]
    have hcard_r : (#S : ℝ) ≤ (L : ℝ) * (q : ℝ) ^ (d - 1 - #A) := by exact_mod_cast hcard_le
    have hpow_eq : (q : ℝ) ^ (d - 1 - #A) = (q : ℝ) ^ (d - 1) * ((q : ℝ)⁻¹) ^ #A := by
      have hq_ne : (q : ℝ) ≠ 0 := by positivity
      rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (by positivity), ← pow_add,
        show d - 1 - #A + #A = d - 1 by omega]
    calc (#S : ℝ) ≤ (L : ℝ) * ((q : ℝ) ^ (d - 1) * ((q : ℝ)⁻¹) ^ #A) := hpow_eq ▸ hcard_r
      _ = ((L * q ^ (d - 1) : ℕ) : ℝ) * ((q : ℝ)⁻¹) ^ #A := by push_cast; ring
      _ ≤ (2 * (m : ℝ)) * ((q : ℝ)⁻¹) ^ #A := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hL_mul

/-- **Hartman–Raz polynomial weak design**: for any `t > 0` and `m > 0`, produces a
`WeakDesign (t * designFieldCard t) t m 4` whose blocks are graphs of polynomials over
`BinaryField (Nat.clog 2 (2 * t))`. -/
noncomputable def polyWeakDesign (t m : ℕ) (ht : 0 < t) (hm : 0 < m) :
    WeakDesign (t * designFieldCard t) t m 4 where
  block i := designGraphBlock (designGraphFn t m ht i)
  card_block i := card_designGraphBlock _
  sum_two_pow_inter_le i := by
    set q := designFieldCard t
    have hq_ge : 2 * t ≤ q := two_mul_le_designFieldCard t
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hpow_sum (j : Fin i) :
        (2 : ℝ) ^ #(designGraphBlock (designGraphFn t m ht i) ∩
            designGraphBlock (designGraphFn t m ht (Fin.castLE i.isLt.le j))) =
          ∑ A : Finset (Fin t),
            if ∀ u ∈ A, designGraphFn t m ht i u =
                designGraphFn t m ht (Fin.castLE i.isLt.le j) u
            then (1 : ℝ) else 0 := by
      rw [card_inter_designGraphBlock]
      let E : Finset (Fin t) := {u : Fin t | designGraphFn t m ht i u =
        designGraphFn t m ht (Fin.castLE i.isLt.le j) u}
      have hcard_pow : (2 : ℝ) ^ #E = ∑ _A ∈ E.powerset, (1 : ℝ) := by
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_one, Nat.cast_pow,
          Nat.cast_ofNat]
      rw [hcard_pow, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext A
      simp [E, Finset.mem_powerset, Finset.subset_iff]
    simp_rw [hpow_sum]
    rw [Finset.sum_comm]
    have hinner (A : Finset (Fin t)) :
        (∑ j : Fin i, if ∀ u ∈ A, designGraphFn t m ht i u =
            designGraphFn t m ht (Fin.castLE i.isLt.le j) u then (1 : ℝ) else 0) =
          (#({j : Fin i | ∀ u ∈ A, designGraphFn t m ht i u =
              designGraphFn t m ht (Fin.castLE i.isLt.le j) u} : Finset (Fin i)) : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp_rw [hinner]
    have hsum_powerset : ∑ A : Finset (Fin t), ((q : ℝ)⁻¹) ^ #A = (1 + (q : ℝ)⁻¹) ^ t := by
      have h1 : (Finset.univ : Finset (Finset (Fin t))) =
          (Finset.univ : Finset (Fin t)).powerset := by
        ext A; simp
      rw [h1, add_comm, add_pow, Finset.sum_powerset]
      refine Finset.sum_congr (by simp) fun k hk => ?_
      rw [Finset.sum_congr rfl (fun s hs => by rw [(Finset.mem_powersetCard.mp hs).2]),
        Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, one_pow, mul_one, mul_comm]
    have hexp : (1 + (q : ℝ)⁻¹) ^ t ≤ 2 := by
      have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
      have hinv : (q : ℝ)⁻¹ ≤ (2 * (t : ℝ))⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast hq_ge)
      have h1 : (1 + (q : ℝ)⁻¹) ^ t ≤ Real.exp ((1 : ℝ) / 2) := by
        calc (1 + (q : ℝ)⁻¹) ^ t
            ≤ (1 + (2 * (t : ℝ))⁻¹) ^ t := pow_le_pow_left₀ (by positivity) (by linarith) t
          _ ≤ (Real.exp ((2 * (t : ℝ))⁻¹)) ^ t :=
              pow_le_pow_left₀ (by positivity)
                (by linarith [Real.add_one_le_exp ((2 * (t : ℝ))⁻¹)]) t
          _ = Real.exp ((t : ℝ) * (2 * (t : ℝ))⁻¹) := by rw [← Real.exp_nat_mul]
          _ = Real.exp ((1 : ℝ) / 2) := by congr 1; field_simp
      have h2 : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
        have hsq : Real.exp ((1 : ℝ) / 2) ^ 2 ≤ (2 : ℝ) ^ 2 := by
          rw [sq, ← Real.exp_add]
          norm_num
          linarith [Real.exp_one_lt_d9]
        exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) two_ne_zero).mp hsq
      exact h1.trans h2
    calc ∑ A : Finset (Fin t),
            (#({j : Fin i | ∀ u ∈ A, designGraphFn t m ht i u =
                designGraphFn t m ht (Fin.castLE i.isLt.le j) u} : Finset (Fin i)) : ℝ)
        ≤ ∑ A : Finset (Fin t), (2 * (m : ℝ)) * ((q : ℝ)⁻¹) ^ #A :=
          Finset.sum_le_sum fun A _ => card_agree_designPoly_le ht hm i A
      _ = (2 * (m : ℝ)) * ∑ A : Finset (Fin t), ((q : ℝ)⁻¹) ^ #A := by rw [← Finset.mul_sum]
      _ = (2 * (m : ℝ)) * (1 + (q : ℝ)⁻¹) ^ t := by rw [hsum_powerset]
      _ ≤ (2 * (m : ℝ)) * 2 := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 4 * (m : ℝ) := by ring

private theorem polyWeakDesign_restrict_apply {t m : ℕ} (ht : 0 < t) (hm : 0 < m)
    (i : Fin m) (z : BitString (t * designFieldCard t)) (u : Fin t) :
    (polyWeakDesign t m ht hm).restrict i z u =
      z (finProdFinEquiv (u, designGraphFn t m ht i u)) := by
  simp only [WeakDesign.restrict, Function.comp_apply]
  congr 1
  have huniq := Finset.orderEmbOfFin_unique
    ((polyWeakDesign t m ht hm).card_block i)
    (f := fun u : Fin t => finProdFinEquiv (u, designGraphFn t m ht i u))
    (fun u => Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩)
    (strictMono_finProdFinEquiv_graph _)
  exact congrFun huniq.symm u

/-! ### 2. Polynomial-time Trevisan strong seeded extractor -/

/-- Seed length of `polyTrevisanExt` for trinomial parameter `a`. -/
@[expose] def polyTrevisanSeedLen (a : ℕ) : ℕ :=
  let t := 2 * 3 ^ a + 2 * 3 ^ a
  t * designFieldCard t

/-- `polyTrevisanSeedLen a` is strictly positive for all `a`. -/
theorem polyTrevisanSeedLen_pos (a : ℕ) : 0 < polyTrevisanSeedLen a := by
  unfold polyTrevisanSeedLen designFieldCard designFieldDeg
  exact Nat.mul_pos (by positivity) (by positivity)

/-- Closed-form power expression for `polyTrevisanSeedLen a`. -/
theorem polyTrevisanSeedLen_eq_mul_pow (a : ℕ) :
    polyTrevisanSeedLen a = (4 * 3 ^ a) * 2 ^ Nat.clog 2 (2 * (4 * 3 ^ a)) := by
  unfold polyTrevisanSeedLen designFieldCard designFieldDeg
  have h4 : 2 * 3 ^ a + 2 * 3 ^ a = 4 * 3 ^ a := by ring
  rw [h4]

/-- Upper bound `polyTrevisanSeedLen a ≤ 64 * 3 ^ (2 * a)`. -/
theorem polyTrevisanSeedLen_le (a : ℕ) : polyTrevisanSeedLen a ≤ 64 * 3 ^ (2 * a) := by
  unfold polyTrevisanSeedLen
  set t := 2 * 3 ^ a + 2 * 3 ^ a
  have ht : 0 < t := by positivity
  have hq : designFieldCard t < 4 * t := designFieldCard_lt ht
  calc t * designFieldCard t ≤ t * (4 * t) := Nat.mul_le_mul_left t hq.le
    _ = 64 * 3 ^ (2 * a) := by
      have : 3 ^ (2 * a) = (3 ^ a) ^ 2 := by rw [mul_comm, pow_mul]
      rw [this]
      ring

/-- **Polynomial-time Trevisan strong seeded extractor**: instantiates `trevisanExt` with the
Hartman–Raz polynomial weak design `polyWeakDesign` (`r = 4`) and `trinomialRSHadamardCode`. -/
noncomputable def polyTrevisanExt (n m a : ℕ) (hm : 0 < m)
    (x : BitString n) (z : BitString (polyTrevisanSeedLen a)) : BitString m :=
  trevisanExt
    (polyWeakDesign (2 * 3 ^ a + 2 * 3 ^ a) m (by positivity) hm)
    (trinomialRSHadamardCode n a) x z

/-- **Unconditional strong extraction for `polyTrevisanExt`**: for every `n`, `m > 0`, `ε > 0`,
and trinomial parameter `a` satisfying `2 * n * m ^ 2 ≤ ε ^ 2 * 2 ^ (2 * 3 ^ a)`,
`polyTrevisanExt n m a hm` is an `𝔽₂`-linear strong `(k, ε)`-extractor whenever
`4 * m + 3 * log₂ (m / ε) + 2 ≤ k`. -/
theorem isLinearStrongExtractor_polyTrevisan {n m a : ℕ} (hm : 0 < m)
    {k ε : ℝ} (hε : 0 < ε)
    (ha_bound : 2 * (n : ℝ) * (m : ℝ) ^ 2 ≤ ε ^ 2 * (2 : ℝ) ^ (2 * 3 ^ a))
    (hk : 4 * (m : ℝ) + 3 * Real.logb 2 ((m : ℝ) / ε) + 2 ≤ k) :
    IsLinearStrongExtractor (polyTrevisanExt n m a hm) k ε := by
  have hw : 0 < 2 * 3 ^ a := by positivity
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  set δ : ℝ := ε / (2 * (m : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hdeg_le : (rsDeg n (2 * 3 ^ a) : ℝ) ≤ n := by
    have : rsDeg n (2 * 3 ^ a) ≤ n := by
      unfold rsDeg
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [Nat.div_eq_of_lt (show 2 * 3 ^ a - 1 < 2 * 3 ^ a by omega)]
      · rw [Nat.div_le_iff_le_mul_add_pred hw]
        have hmul : 1 * (2 * 3 ^ a - 1) ≤ n * (2 * 3 ^ a - 1) := Nat.mul_le_mul_right _ hn
        have h1 : (2 * 3 ^ a) * n = n * (2 * 3 ^ a - 1) + n := by
          rw [mul_comm]
          conv_lhs => rw [show 2 * 3 ^ a = (2 * 3 ^ a - 1) + 1 by omega, Nat.mul_add, mul_one]
        omega
    exact_mod_cast this
  have hparam : (rsDeg n (2 * 3 ^ a) : ℝ) / (2 * (2 : ℝ) ^ (2 * 3 ^ a)) ≤ δ ^ 2 := by
    calc (rsDeg n (2 * 3 ^ a) : ℝ) / (2 * (2 : ℝ) ^ (2 * 3 ^ a))
        ≤ (n : ℝ) / (2 * (2 : ℝ) ^ (2 * 3 ^ a)) := by gcongr
      _ ≤ (ε / (2 * (m : ℝ))) ^ 2 := by
          rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  have hlist : ∀ recv : BitString (2 * 3 ^ a + 2 * 3 ^ a) → Bool,
      (#({x : BitString n |
          (1 / 2 + δ) * (2 : ℝ) ^ (2 * 3 ^ a + 2 * 3 ^ a) ≤
            #{idx : BitString (2 * 3 ^ a + 2 * 3 ^ a) |
              trinomialRSHadamardCode n a x idx = recv idx}} :
        Finset (BitString n)) : ℝ) ≤ 1 / (2 * δ ^ 2) := by
    intro recv
    exact (le_div_iff₀ (by positivity)).mpr
      (card_filter_trinomialRSHadamardCode_agree_mul_lt_one n a hδ_pos.le hparam recv).le
  refine isLinearStrongExtractor_trevisan hm hε (by positivity : (0 : ℝ) ≤ 1 / (2 * δ ^ 2))
    (polyWeakDesign (2 * 3 ^ a + 2 * 3 ^ a) m (by positivity) hm) (trinomialRSHadamardCode n a)
    (trinomialRSHadamardCode_add n a) hlist ?_
  have hratio_pos : 0 < (m : ℝ) / ε := div_pos hm_pos hε
  have hpow : (2 : ℝ) ^ (4 * (m : ℝ) + 3 * Real.logb 2 ((m : ℝ) / ε) + 2) ≤ (2 : ℝ) ^ k :=
    Real.rpow_le_rpow_of_exponent_le one_le_two hk
  have hlog_pow : (2 : ℝ) ^ (3 * Real.logb 2 ((m : ℝ) / ε)) = ((m : ℝ) / ε) ^ 3 := by
    rw [mul_comm (3 : ℝ), Real.rpow_mul zero_le_two,
      Real.rpow_logb two_pos (by norm_num) hratio_pos, Real.rpow_ofNat]
  have hexpand : (2 : ℝ) ^ (4 * (m : ℝ) + 3 * Real.logb 2 ((m : ℝ) / ε) + 2) =
      4 * ((m : ℝ) / ε) ^ 3 * (2 : ℝ) ^ (4 * (m : ℝ)) := by
    rw [Real.rpow_add two_pos, Real.rpow_add two_pos, hlog_pow, Real.rpow_ofNat]
    ring
  rw [hexpand] at hpow
  rw [Real.rpow_neg zero_le_two]
  have hlhs : 1 / (2 * δ ^ 2) * (2 : ℝ) ^ (4 * (m : ℝ)) * ((2 : ℝ) ^ k)⁻¹ =
      (2 * ((m : ℝ) / ε) ^ 2 * (2 : ℝ) ^ (4 * (m : ℝ))) / (2 : ℝ) ^ k := by
    dsimp only [δ]; field_simp
  rw [hlhs, div_le_iff₀ (by positivity)]
  calc 2 * ((m : ℝ) / ε) ^ 2 * (2 : ℝ) ^ (4 * (m : ℝ))
      = ε / (2 * (m : ℝ)) * (4 * ((m : ℝ) / ε) ^ 3 * (2 : ℝ) ^ (4 * (m : ℝ))) := by
        field_simp; norm_num
    _ ≤ ε / (2 * (m : ℝ)) * (2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left hpow (by positivity)

/-! ### 3. Executable polynomial-time bit-list realization of `polyTrevisanExt` -/

/-- Compute the `deg` least-significant base-`q` digits of `i`, each encoded as `lowBits b d`,
by repeated division by `q` (keeping every intermediate remainder `≤ i`). -/
@[expose] def baseQDigitBits (b q deg i : ℕ) : List (List Bool) :=
  ((List.replicate deg true).foldl
    (fun (st : ℕ × List (List Bool)) _ =>
      (st.1 / q, st.2 ++ [lowBits b (st.1 % q)]))
    (i, [])).2

private theorem baseQDigitBits_spec (b q deg i : ℕ) :
    let st := (List.replicate deg true).foldl
      (fun (st : ℕ × List (List Bool)) _ =>
        (st.1 / q, st.2 ++ [lowBits b (st.1 % q)]))
      (i, [])
    st.1 = i / q ^ deg ∧
      st.2 = (List.range deg).map fun r => lowBits b ((i / q ^ r) % q) := by
  induction deg with
  | zero => simp
  | succ deg ih =>
    rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.range_succ, List.map_append, List.map_singleton]
    refine ⟨?_, ?_⟩
    · rw [ih.1, Nat.div_div_eq_div_mul, ← pow_succ]
    · rw [ih.1, ih.2]

private theorem computableInPolyTime_baseQDigitBits :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) => baseQDigitBits p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) (encList encBits) := by
  unfold baseQDigitBits
  let step (par : ℕ × ℕ) (st : ℕ × List (List Bool)) (_ : Bool) : ℕ × List (List Bool) :=
    (st.1 / par.2, st.2 ++ [lowBits par.1 (st.1 % par.2)])
  set encStep := encPair (encPair (encPair encUnary encUnary)
    (encPair encUnary (encList encBits))) encBool
  have hstep : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × (ℕ × List (List Bool))) × Bool => step r.1.1 r.1.2 r.2)
      encStep (encPair encUnary (encList encBits)) := by
    unfold step
    have hlow : ComputableInPolyTime
        (fun r : ((ℕ × ℕ) × (ℕ × List (List Bool))) × Bool =>
          lowBits r.1.1.1 (r.1.2.1 % r.1.1.2)) encStep encBits :=
      bitsLow (by fun_prop) (unary_to_binary.comp (by fun_prop))
    have hsing : ComputableInPolyTime
        (fun r : ((ℕ × ℕ) × (ℕ × List (List Bool))) × Bool =>
          [lowBits r.1.1.1 (r.1.2.1 % r.1.1.2)]) encStep (encList encBits) :=
      (ComputableInPolyTime.cons encBits).comp (hlow.prod (const []))
    have hacc : ComputableInPolyTime
        (fun r : ((ℕ × ℕ) × (ℕ × List (List Bool))) × Bool => r.1.2.2)
        encStep (encList encBits) := by fun_prop
    have happ : ComputableInPolyTime
        (fun r : ((ℕ × ℕ) × (ℕ × List (List Bool))) × Bool =>
          r.1.2.2 ++ [lowBits r.1.1.1 (r.1.2.1 % r.1.1.2)]) encStep (encList encBits) :=
      (listAppend encBits).comp (hacc.prod hsing)
    exact (by fun_prop : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × (ℕ × List (List Bool))) × Bool => r.1.2.1 / r.1.1.2)
      encStep encUnary).prod happ
  have hB : PolyBounded
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
        (encPair (encPair encUnary encUnary) (encPair encUnary encUnary) p).length)
      (fun p => 2 * p.2.2 + 1 + p.2.1 * (2 * p.1.1 + 1)) := by
    have hcomp : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × (ℕ × ℕ) => 2 * p.2.2 + 1 + p.2.1 * (2 * p.1.1 + 1))
        (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encUnary := by fun_prop
    exact hcomp.polyBounded
  have hfold := foldlWith (encA := encBool) (encL := encBits)
    (par := Prod.fst) (list := fun p : (ℕ × ℕ) × (ℕ × ℕ) => List.replicate p.2.1 true)
    (init := fun p : (ℕ × ℕ) × (ℕ × ℕ) => (p.2.2, [])) (step := step)
    (fst _ _) (by fun_prop) (by fun_prop) hstep hB (fun p k hk => by
      simp only [List.take_replicate, length_encPair, encUnary_apply, List.length_replicate]
      have hspec := baseQDigitBits_spec p.1.1 p.1.2 (min k p.2.1) p.2.2
      have h1 : ((List.replicate (min k p.2.1) true).foldl (step p.1) (p.2.2, [])).1 ≤ p.2.2 := by
        simpa only [step, hspec.1] using Nat.div_le_self p.2.2 (p.1.2 ^ min k p.2.1)
      have h2 : (encList encBits ((List.replicate (min k p.2.1) true).foldl
          (step p.1) (p.2.2, [])).2).length ≤ p.2.1 * (2 * p.1.1 + 1) := by
        have heq : ((List.replicate (min k p.2.1) true).foldl (step p.1) (p.2.2, [])).2 =
            (List.range (min k p.2.1)).map fun r => lowBits p.1.1 ((p.2.2 / p.1.2 ^ r) % p.1.2) :=
          hspec.2
        rw [heq]
        have hlen_enc (l : List (List Bool)) (hl : ∀ w ∈ l, w.length = p.1.1) :
            (encList encBits l).length = l.length * (2 * p.1.1 + 1) := by
          induction l with
          | nil => simp
          | cons w ws ih =>
            simp only [encList_cons, List.length_append, length_frame, encBits_apply,
              hl w List.mem_cons_self, ih (fun u hu => hl u (List.mem_cons_of_mem _ hu)),
              List.length_cons]
            ring
        rw [hlen_enc _ (fun w hw => by
          rcases List.mem_map.mp hw with ⟨_, _, rfl⟩; simp)]
        simp only [List.length_map, List.length_range]
        exact Nat.mul_le_mul_right _ (Nat.min_le_right k p.2.1)
      simp only [List.length_replicate] at hk
      omega)
  exact hfold.snd'

/-- Multiplication table of `BinaryField (designFieldDeg t)` computed in polynomial time in `t`. -/
@[expose] def designFieldTable (t : ℕ) : List (List (List Bool)) :=
  powerMulTable (leastIrreducibleCode (2 * designFieldCard t) (designFieldDeg t)).bits

private theorem computableInPolyTime_designFieldCard :
    ComputableInPolyTime designFieldCard encUnary encUnary := by
  unfold designFieldCard designFieldDeg
  exact unary_pow_clog_const (by fun_prop) 2 2

private theorem computableInPolyTime_designFieldDeg :
    ComputableInPolyTime designFieldDeg encUnary encUnary := by
  unfold designFieldDeg
  fun_prop

private theorem computableInPolyTime_designFieldTable :
    ComputableInPolyTime designFieldTable encUnary encTable := by
  unfold designFieldTable
  have h2q := unary_mul' (const 2) computableInPolyTime_designFieldCard
  exact computableInPolyTime_powerMulTable.comp
    (computableInPolyTime_bits_unary.comp
      (computableInPolyTime_leastIrreducibleCode.comp
        (h2q.prod computableInPolyTime_designFieldDeg)))

/-- Extract the `i`-th design block from seed `z` for parameters `(t, m)`. -/
@[expose] def polyWeakDesignBlockBits (t m i : ℕ) (z : List Bool) : List Bool :=
  let b := designFieldDeg t
  let q := designFieldCard t
  let deg := designPolyDeg t m
  let ftab := designFieldTable t
  let coeffs := baseQDigitBits b q deg i
  (List.range t).map fun u =>
    let val := hornerBits ftab coeffs (lowBits b u)
    let v := boundedBinaryValue q val.reverse
    z.getD (u * q + v) false

/-- Executable polynomial-time bit-list realization of `polyTrevisanExt` parameterized by output
length `m` and trinomial limb `r = 3 ^ a`. -/
@[expose] def polyTrevisanBits (m r : ℕ) (x z : List Bool) : List Bool :=
  let t := 2 * r + 2 * r
  let ttab := trinomialTableOfLimb r
  (List.range m).map fun i =>
    trinomialRSHadamardBits ttab x (polyWeakDesignBlockBits t m i z)

/-- `polyTrevisanBits` has output length `m`. -/
@[simp]
theorem length_polyTrevisanBits (m r : ℕ) (x z : List Bool) :
    (polyTrevisanBits m r x z).length = m := by
  simp [polyTrevisanBits]

/-- `polyWeakDesignBlockBits` agrees with `(polyWeakDesign t m ht hm).restrict` on `List.ofFn`. -/
private theorem polyWeakDesignBlockBits_ofFn (t m : ℕ) (ht : 0 < t) (hm : 0 < m)
    (i : Fin m) (z : BitString (t * designFieldCard t)) :
    polyWeakDesignBlockBits t m i.1 (List.ofFn z) =
      List.ofFn ((polyWeakDesign t m ht hm).restrict i z) := by
  let b := designFieldDeg t
  have hb : b ≠ 0 := (designFieldDeg_pos ht).ne'
  let q := designFieldCard t
  let deg := designPolyDeg t m
  have h2q : 2 * q = 2 ^ (b + 1) := by
    simp only [q, designFieldCard, b, pow_succ']
  have hftab : designFieldTable t = fieldTable b := by
    rw [designFieldTable, h2q, fieldTable, modulusBits]
  apply List.ext_getElem (by simp [polyWeakDesignBlockBits])
  intro u hu hu'
  simp only [List.length_ofFn] at hu'
  simp only [polyWeakDesignBlockBits, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    polyWeakDesign_restrict_apply ht hm i z ⟨u, hu'⟩]
  change (List.ofFn z).getD
      (u * q + boundedBinaryValue q
        (hornerBits (designFieldTable t) (baseQDigitBits b q deg i.1) (lowBits b u)).reverse)
      false = z (finProdFinEquiv (⟨u, hu'⟩, designGraphFn t m ht i ⟨u, hu'⟩))
  rw [hftab]
  set val := hornerBits (fieldTable b) (baseQDigitBits b q deg i.1) (lowBits b u)
  have hval_len : val.length = b := by
    rw [length_hornerBits, (isMulTable_fieldTable hb).1]
  have hval_eval : fieldOfBits (BinaryField.basis hb) val =
      (designPoly t m ht i.1).eval (designEmbed b hb u) := by
    rw [fieldOfBits_hornerBits (isMulTable_fieldTable hb)]
    have hspec := (baseQDigitBits_spec b q deg i.1).2
    have hlen_c : (baseQDigitBits b q deg i.1).length = deg := by
      rw [baseQDigitBits, hspec, List.length_map, List.length_range]
    rw [designPoly]
    change _ = Polynomial.evalRingHom (designEmbed b hb u) _
    rw [map_sum]
    refine (Fintype.sum_equiv (finCongr hlen_c) _
        (fun r : Fin deg => designEmbed b hb (i.1 / q ^ r.1 % q) * (designEmbed b hb u) ^ r.1)
        fun r => ?_).trans ?_
    · simp only [finCongr_apply, Fin.val_cast, designEmbed]
      congr 1
      simp only [baseQDigitBits, hspec, List.getElem_map, List.getElem_range]
    · rw [Fin.sum_univ_eq_sum_range (fun r : ℕ =>
        designEmbed b hb (i.1 / q ^ r % q) * (designEmbed b hb u) ^ r)]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rfl
  have hv_eq : boundedBinaryValue q val.reverse = (designGraphFn t m ht i ⟨u, hu'⟩).1 := by
    have hlt : binaryValue val.reverse < q := by
      change binaryValue val.reverse < 2 ^ b
      simpa only [List.length_reverse, hval_len] using binaryValue_lt_two_pow val.reverse
    rw [boundedBinaryValue_eq, Nat.min_eq_right hlt.le]
    have hofFn : val = List.ofFn
        (BinaryField.equivBits hb ((designPoly t m ht i.1).eval (designEmbed b hb u))) := by
      apply List.ext_getElem (by simp [hval_len])
      intro j hj hj'
      simp only [List.length_ofFn] at hj'
      have hget : val.getD j false = val[j]'hj := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      rw [← hget, ← equivBits_fieldOfBits hb val ⟨j, hj'⟩, hval_eval, List.getElem_ofFn]
    rw [hofFn, binaryValue_reverse_ofFn]
    rfl
  have hidx : u * q + boundedBinaryValue q val.reverse =
      (finProdFinEquiv ((⟨u, hu'⟩ : Fin t), designGraphFn t m ht i ⟨u, hu'⟩)).1 := by
    rw [hv_eq]
    change u * q + (designGraphFn t m ht i ⟨u, hu'⟩).1 =
      (designGraphFn t m ht i ⟨u, hu'⟩).1 + q * u
    ring
  have hlt_len : u * q + boundedBinaryValue q val.reverse < (List.ofFn z).length := by
    rw [List.length_ofFn, hidx]
    exact (finProdFinEquiv ((⟨u, hu'⟩ : Fin t), designGraphFn t m ht i ⟨u, hu'⟩)).2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_len, Option.getD_some,
    List.getElem_ofFn]
  exact congrArg z (Fin.ext hidx)

/-- `polyTrevisanBits m (3 ^ a)` agrees with `polyTrevisanExt n m a hm` on `List.ofFn`. -/
theorem polyTrevisanBits_ofFn (n m a : ℕ) (hm : 0 < m)
    (x : BitString n) (z : BitString (polyTrevisanSeedLen a)) :
    polyTrevisanBits m (3 ^ a) (List.ofFn x) (List.ofFn z) =
      List.ofFn (polyTrevisanExt n m a hm x z) := by
  apply List.ext_getElem (by simp [polyTrevisanBits])
  intro i hi hi'
  simp only [List.length_ofFn] at hi'
  simp only [polyTrevisanBits, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    polyTrevisanExt, trevisanExt]
  change trinomialRSHadamardBits (trinomialTable a) (List.ofFn x)
      (polyWeakDesignBlockBits (2 * 3 ^ a + 2 * 3 ^ a) m i (List.ofFn z)) = _
  have hblk := polyWeakDesignBlockBits_ofFn (2 * 3 ^ a + 2 * 3 ^ a) m (by positivity) hm ⟨i, hi'⟩ z
  exact (congrArg (trinomialRSHadamardBits (trinomialTable a) (List.ofFn x)) hblk).trans
    (trinomialRSHadamardBits_ofFn n a x _)

/-- `polyWeakDesignBlockBits` is computable in polynomial time uniformly in `(t, m, i, z)`. -/
private theorem computableInPolyTime_polyWeakDesignBlockBits :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × List Bool) =>
        polyWeakDesignBlockBits p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encUnary) (encPair encUnary encBits)) encBits := by
  unfold polyWeakDesignBlockBits designPolyDeg
  set encP := encPair (encPair encUnary encUnary) (encPair encUnary encBits)
  have htP : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × List Bool) => p.1.1) encP encUnary := by
    fun_prop
  have hmP : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × List Bool) => p.1.2) encP encUnary := by
    fun_prop
  have hiP : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × List Bool) => p.2.1) encP encUnary := by
    fun_prop
  have hbP := computableInPolyTime_designFieldDeg.comp htP
  have hqP := computableInPolyTime_designFieldCard.comp htP
  have hdegP := unary_add' (computableInPolyTime_unary_log.comp (hqP.prod hmP)) (const 1)
  have hftabP := computableInPolyTime_designFieldTable.comp htP
  have hcoeffs := computableInPolyTime_baseQDigitBits.comp ((hbP.prod hqP).prod (hdegP.prod hiP))
  refine mapToBitsWithInput (range.comp htP) ?_
  set encQ := encPair encP encUnary
  have hfst : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (ℕ × List Bool)) × ℕ => q.1) encQ encP :=
    fst encP encUnary
  have hu : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (ℕ × List Bool)) × ℕ => q.2) encQ encUnary :=
    snd encP encUnary
  have hbQ := hbP.comp hfst
  have hqQ := hqP.comp hfst
  have hftabQ := hftabP.comp hfst
  have hcoeffsQ := hcoeffs.comp hfst
  have hzQ : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (ℕ × List Bool)) × ℕ => q.1.2.2) encQ encBits := by fun_prop
  have hlow := bitsLow hbQ (unary_to_binary.comp hu)
  have hval := computableInPolyTime_hornerBits' hftabQ hcoeffsQ hlow
  have hv := bitsBoundedBinaryValueWithInput hqQ (bitsReverse.comp hval)
  have hidx := unary_add' (unary_mul' hu hqQ) hv
  exact bitsGetDWithInput hzQ hidx false

/-- **Polynomial-time certificate for `polyTrevisanBits`**: computable in polynomial time
uniformly in unary `(m, r)` and bit strings `(x, z)`. -/
@[fun_prop]
theorem computableInPolyTime_polyTrevisanBits :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List Bool × List Bool) =>
        polyTrevisanBits p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encUnary) (encPair encBits encBits)) encBits := by
  unfold polyTrevisanBits
  set encIn := encPair (encPair encUnary encUnary) (encPair encBits encBits)
  have hm : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List Bool × List Bool) => p.1.1) encIn encUnary := by fun_prop
  refine mapToBitsWithInput (range.comp hm) ?_
  set encQ := encPair encIn encUnary
  have ht : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (List Bool × List Bool)) × ℕ => 2 * q.1.1.2 + 2 * q.1.1.2)
      encQ encUnary := by fun_prop
  have hmQ : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (List Bool × List Bool)) × ℕ => q.1.1.1) encQ encUnary := by fun_prop
  have hi : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (List Bool × List Bool)) × ℕ => q.2) encQ encUnary := snd encIn encUnary
  have hz : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (List Bool × List Bool)) × ℕ => q.1.2.2) encQ encBits := by fun_prop
  have hx : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (List Bool × List Bool)) × ℕ => q.1.2.1) encQ encBits := by fun_prop
  have httab : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (List Bool × List Bool)) × ℕ => trinomialTableOfLimb q.1.1.2)
      encQ encTable := by fun_prop
  have hblk : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (List Bool × List Bool)) × ℕ =>
        polyWeakDesignBlockBits (2 * q.1.1.2 + 2 * q.1.1.2) q.1.1.1 q.2 q.1.2.2)
      encQ encBits := by
    simpa only [Function.comp_def] using
      computableInPolyTime_polyWeakDesignBlockBits.comp ((ht.prod hmQ).prod (hi.prod hz))
  simpa only [Function.comp_def] using
    computableInPolyTime_trinomialRSHadamardBits.comp (httab.prod (hx.prod hblk))

end CslibFrontier.Probability.Extractor
