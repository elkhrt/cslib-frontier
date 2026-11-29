module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Probability.StatisticalDistance.TotalVariation
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict PPT Approximate Uniform Permutation Sampling

This module constructs a strict polynomial-time probabilistic Fisher–Yates permutation sampler
`samplePermList` that takes a unary precision parameter `w` and a list of bit-strings `xs` of
length `m`, and outputs a random permutation of `xs` whose entire support consists strictly of
permutations of `xs` and whose distribution lies within statistical distance `m * (m + 1) / 2 ^ w`
of the exact uniform permutation distribution.

## Main definitions

* `permStep`: One deterministic Fisher–Yates extraction step on `(remaining, output)`.
* `samplePermList`: Strict PPT approximate uniform random permutation sampler.

## Main results

* `isPPTOn_samplePermList`: `samplePermList` runs in strict probabilistic polynomial time.
* `mem_support_samplePermList`: Support elements are strictly permutations of the input list.
* `closeTo_sampleModNat_fin`: Statistical closeness of `sampleModNat` projected to `Fin q`.
* `closeTo_samplePermList`: Statistical closeness of `samplePermList` to the exact uniform
  permutation distribution within `m * (m + 1) / 2 ^ width`.
-/

open scoped BigOperators ENNReal
open Cslib Cslib.Probability Cslib.ProbComp Cslib.BitString
open Turing.MultiTapeTM

public section

namespace CslibFrontier.Computability.Probabilistic

/-! ### Statistical closeness helpers for `sampleModNat` -/

/-- Projecting `sampleModNat width q` to `Fin q` is within statistical distance `q / 2 ^ width`
of the uniform distribution on `Fin q`. -/
theorem closeTo_sampleModNat_fin (width q : ℕ) [NeZero q] :
    CloseTo ((ProbComp.eval (sampleModNat width q)).map
        fun i => (⟨i % q, Nat.mod_lt i (NeZero.pos q)⟩ : Fin q))
      (PMF.uniformOfFintype (Fin q)) (ENNReal.ofReal ((q : ℝ) / (2 : ℝ) ^ width)) := by
  let e : ZMod q ≃ Fin q :=
    { toFun := fun z => ⟨z.val, z.val_lt⟩
      invFun := fun i => (i.val : ZMod q)
      left_inv := fun z => ZMod.natCast_zmod_val z
      right_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt) }
  have he_map :
      ((ProbComp.eval (sampleModNat width q)).map
          fun i => (⟨i % q, Nat.mod_lt i (NeZero.pos q)⟩ : Fin q)) =
        ((ProbComp.eval (sampleModNat width q)).map (Nat.cast : ℕ → ZMod q)).map e := by
    rw [PMF.map_comp]
    refine congrArg (fun g => PMF.map g _) (funext fun i => ?_)
    ext
    simp only [Function.comp_def, e, Equiv.coe_fn_mk, ZMod.val_natCast]
  have hunif : PMF.uniformOfFintype (Fin q) = (PMF.uniformOfFintype (ZMod q)).map e :=
    (PMF.uniformOfFintype_map_equiv e).symm
  rw [he_map, hunif]
  exact (closeTo_of_dist_le_ofReal (dist_map_natCast_eval_sampleModNat_le width q)).map e

/-! ### Fisher–Yates permutation step and strict PPT sampler -/

/-- One deterministic Fisher–Yates extraction step: pick index `j = binaryValue r % rem.length`,
remove the `j`-th element from `rem`, and prepend it to `acc`. -/
@[expose] def permStep (st : List (List Bool) × List (List Bool)) (r : List Bool) :
    List (List Bool) × List (List Bool) :=
  if st.1.length == 0 then ([], st.2)
  else
    let m := st.1.length
    let j := min m (BitString.binaryValue r % m)
    let x := st.1.getD j []
    (st.1.take j ++ st.1.drop (j + 1), x :: st.2)

/-- Strict PPT approximate uniform random permutation of a list of bit-strings using `width`
random bits per extraction step. -/
@[expose] noncomputable def samplePermList (width : ℕ) (xs : List (List Bool)) :
    ProbComp (List (List Bool)) := do
  let rs ← OracleComp.replicate xs.length (BitString.sampleList width)
  pure (rs.foldl permStep (xs, [])).2

private theorem length_encList_append {α : Type} (enc : α ↪ List Bool) (a b : List α) :
    (encList enc (a ++ b)).length = (encList enc a).length + (encList enc b).length := by
  induction a with
  | nil =>
    change (encList enc b).length = ([] : List Bool).length + (encList enc b).length
    simp
  | cons x xs ih =>
    simp only [List.cons_append, encList_cons, List.length_append, ih, add_assoc]

private theorem permStep_enc_length_le (st : List (List Bool) × List (List Bool)) (r : List Bool) :
    (encPair (encList encBits) (encList encBits) (permStep st r)).length ≤
      (encPair (encList encBits) (encList encBits) st).length + 0 := by
  unfold permStep
  by_cases h0 : st.1.length = 0
  · have hnil : st.1 = [] := List.eq_nil_of_length_eq_zero h0
    simp [hnil]
  · have hne : (st.1.length == 0) = false := beq_false_of_ne h0
    simp only [hne, Bool.false_eq_true, ↓reduceIte, add_zero]
    set m := st.1.length
    have hm_pos : 0 < m := Nat.pos_of_ne_zero h0
    have hmod_lt : BitString.binaryValue r % m < m := Nat.mod_lt _ hm_pos
    set j := min m (BitString.binaryValue r % m)
    have hj_lt : j < st.1.length := by
      dsimp only [j, m]
      rw [min_eq_right hmod_lt.le]
      exact hmod_lt
    have hsplit : st.1 = st.1.take j ++ st.1.getD j [] :: st.1.drop (j + 1) := by
      have hget : st.1.getD j [] = st.1[j] := by
        simp [List.getD_eq_getElem?_getD, hj_lt]
      rw [hget, ← List.drop_eq_getElem_cons hj_lt, List.take_append_drop]
    have hlen_split : (encList encBits st.1).length =
        (encList encBits (st.1.take j)).length + (frame (st.1.getD j [])).length +
          (encList encBits (st.1.drop (j + 1))).length := by
      conv_lhs => rw [hsplit]
      rw [length_encList_append, encList_cons, List.length_append, encBits_apply]
      omega
    simp only [length_encPair, length_encList_append, encList_cons, List.length_append,
      encBits_apply]
    omega

private theorem computable_permStep :
    ComputableInPolyTime
      (fun p : (List (List Bool) × List (List Bool)) × List Bool => permStep p.1 p.2)
      (encPair (encPair (encList encBits) (encList encBits)) encBits)
      (encPair (encList encBits) (encList encBits)) := by
  let eL := encList encBits
  let eS := encPair eL eL
  let eIn := encPair eS encBits
  have hrem : ComputableInPolyTime
      (fun p : (List (List Bool) × List (List Bool)) × List Bool => p.1.1) eIn eL :=
    (ComputableInPolyTime.fst eL eL).comp (ComputableInPolyTime.fst eS encBits)
  have hacc : ComputableInPolyTime
      (fun p : (List (List Bool) × List (List Bool)) × List Bool => p.1.2) eIn eL :=
    (ComputableInPolyTime.snd eL eL).comp (ComputableInPolyTime.fst eS encBits)
  have hr : ComputableInPolyTime
      (fun p : (List (List Bool) × List (List Bool)) × List Bool => p.2) eIn encBits :=
    ComputableInPolyTime.snd eS encBits
  have hm : ComputableInPolyTime
      (fun p : (List (List Bool) × List (List Bool)) × List Bool => p.1.1.length) eIn encUnary :=
    (ComputableInPolyTime.length_list encBits).comp hrem
  have hzero : ComputableInPolyTime
      (fun p : (List (List Bool) × List (List Bool)) × List Bool => p.1.1.length == 0)
      eIn encBool :=
    ComputableInPolyTime.unary_beq hm (.const 0)
  have hval : ComputableInPolyTime
      (fun p : (List (List Bool) × List (List Bool)) × List Bool => BitString.binaryValue p.2)
      eIn encNat :=
    ComputableInPolyTime.bitsBinaryValue.comp hr
  have hmod : ComputableInPolyTime
      (fun p : (List (List Bool) × List (List Bool)) × List Bool =>
        BitString.binaryValue p.2 % p.1.1.length) eIn encNat :=
    ComputableInPolyTime.binary_mod' hval (ComputableInPolyTime.unary_to_binary.comp hm)
  have hj : ComputableInPolyTime
      (fun p : (List (List Bool) × List (List Bool)) × List Bool =>
        min p.1.1.length (BitString.binaryValue p.2 % p.1.1.length)) eIn encUnary :=
    ComputableInPolyTime.binary_min_unary' hm hmod
  have hx : ComputableInPolyTime
      (fun p : (List (List Bool) × List (List Bool)) × List Bool =>
        p.1.1.getD (min p.1.1.length (BitString.binaryValue p.2 % p.1.1.length)) []) eIn encBits :=
    (ComputableInPolyTime.listGetD []).comp (hrem.prod hj)
  have htake : ComputableInPolyTime
      (fun p : (List (List Bool) × List (List Bool)) × List Bool =>
        p.1.1.take (min p.1.1.length (BitString.binaryValue p.2 % p.1.1.length))) eIn eL :=
    ComputableInPolyTime.listTakeWithInput hrem hj
  have hdrop : ComputableInPolyTime
      (fun p : (List (List Bool) × List (List Bool)) × List Bool =>
        p.1.1.drop (min p.1.1.length (BitString.binaryValue p.2 % p.1.1.length) + 1)) eIn eL :=
    ComputableInPolyTime.listDropWithInput hrem (ComputableInPolyTime.unary_add' hj (.const 1))
  have hrem' := ComputableInPolyTime.listAppend' htake hdrop
  have hacc' := ComputableInPolyTime.cons' hx hacc
  exact ComputableInPolyTime.ite' hzero ((ComputableInPolyTime.const []).prod hacc)
    (hrem'.prod hacc')

/-- `samplePermList` is strict PPT in `(width, xs)`. -/
theorem isPPTOn_samplePermList :
    IsPPTOn (encPair encUnary (encList encBits)) (encList encBits)
      (fun p => samplePermList p.1 p.2) := by
  let eL := encList encBits
  let e0 := encPair encUnary eL
  have hw : ComputableInPolyTime (fun p : ℕ × List (List Bool) => p.1) e0 encUnary :=
    ComputableInPolyTime.fst _ _
  have hxs : ComputableInPolyTime (fun p : ℕ × List (List Bool) => p.2) e0 eL :=
    ComputableInPolyTime.snd _ _
  have hlen : ComputableInPolyTime (fun p : ℕ × List (List Bool) => p.2.length) e0 encUnary :=
    (ComputableInPolyTime.length_list encBits).comp hxs
  have hrep : IsPPTOn e0 eL (fun p => OracleComp.replicate p.2.length (BitString.sampleList p.1)) :=
    (isPPTOn_sampleList.preprocess hw).replicate hlen
  refine IsPPTOn.bind_with hrep ?_
  let e1 := encPair e0 eL
  have hrs : ComputableInPolyTime (fun q : (ℕ × List (List Bool)) × List (List Bool) => q.2)
      e1 eL := ComputableInPolyTime.snd _ _
  have hinit : ComputableInPolyTime
      (fun q : (ℕ × List (List Bool)) × List (List Bool) => (q.1.2, ([] : List (List Bool))))
      e1 (encPair eL eL) :=
    (hxs.comp (ComputableInPolyTime.fst _ _)).prod (.const [])
  have hfold : ComputableInPolyTime
      (fun q : (ℕ × List (List Bool)) × List (List Bool) => q.2.foldl permStep (q.1.2, []))
      e1 (encPair eL eL) :=
    ComputableInPolyTime.foldl_of_bounded_growth hrs hinit computable_permStep
      permStep_enc_length_le
  exact ((ComputableInPolyTime.snd eL eL).comp hfold).isPPTOn

/-! ### Support and total variation guarantees -/

private theorem take_append_drop_ofFn {m : ℕ} (xs : Fin (m + 1) → List Bool) (j : Fin (m + 1)) :
    (List.ofFn xs).take j.val ++ (List.ofFn xs).drop (j.val + 1) =
      List.ofFn (fun k : Fin m => xs (j.succAbove k)) := by
  refine List.ext_getElem (by simp; omega) fun k hk1 hk2 => ?_
  have hkm : k < m := by simpa using hk2
  rw [List.getElem_ofFn]
  by_cases hlt : k < j.val
  · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_ofFn]
    have hlt' : (⟨k, hkm⟩ : Fin m).castSucc < j := by exact hlt
    simp [Fin.succAbove_of_castSucc_lt _ _ hlt']
  · rw [List.getElem_append_right (by simp; omega)]
    have hlen_t : ((List.ofFn xs).take j.val).length = j.val := by simp [j.isLt.le]
    simp only [hlen_t, List.getElem_drop, List.getElem_ofFn]
    have hle' : j ≤ (⟨k, hkm⟩ : Fin m).castSucc := by
      change j.val ≤ k; omega
    simp only [Fin.succAbove_of_le_castSucc _ _ hle']
    congr 1; ext; dsimp; omega

private def insertZeroPerm {m' : ℕ} (j : Fin (m' + 1)) : Equiv.Perm (Fin (m' + 1)) where
  toFun := Fin.cases j j.succAbove
  invFun := j.succAboveCases 0 Fin.succ
  left_inv := fun i => by
    refine Fin.cases ?_ (fun k => ?_) i
    · simp
    · simp
  right_inv := fun i => by
    refine j.succAboveCases ?_ (fun k => ?_) i
    · simp
    · simp

private def succAbovePermEquiv (m' : ℕ) :
    Fin (m' + 1) × Equiv.Perm (Fin m') ≃ Equiv.Perm (Fin (m' + 1)) where
  toFun := fun p => insertZeroPerm p.1 * Equiv.Perm.decomposeFin.symm (0, p.2)
  invFun := fun π => (π 0, (Equiv.Perm.decomposeFin ((insertZeroPerm (π 0)).symm * π)).2)
  left_inv := fun ⟨j, σ⟩ => by
    have h0 : (insertZeroPerm j * Equiv.Perm.decomposeFin.symm (0, σ)) 0 = j := by
      simp [Equiv.Perm.coe_mul, insertZeroPerm]
    refine Prod.ext h0 ?_
    dsimp only
    rw [h0]
    change (Equiv.Perm.decomposeFin ((insertZeroPerm j)⁻¹ *
      (insertZeroPerm j * Equiv.Perm.decomposeFin.symm (0, σ)))).2 = σ
    rw [inv_mul_cancel_left, Equiv.apply_symm_apply]
  right_inv := fun π => by
    dsimp only
    have hfst : (Equiv.Perm.decomposeFin ((insertZeroPerm (π 0)).symm * π)).1 = 0 := by
      simp [Equiv.Perm.decomposeFin, Equiv.Perm.coe_mul, insertZeroPerm]
    have hpair : (0, (Equiv.Perm.decomposeFin ((insertZeroPerm (π 0)).symm * π)).2) =
        Equiv.Perm.decomposeFin ((insertZeroPerm (π 0)).symm * π) :=
      Prod.ext hfst.symm rfl
    rw [hpair, Equiv.symm_apply_apply]
    change insertZeroPerm (π 0) * ((insertZeroPerm (π 0))⁻¹ * π) = π
    rw [mul_inv_cancel_left]

private theorem succAbovePermEquiv_apply_zero {m' : ℕ} (j : Fin (m' + 1))
    (σ : Equiv.Perm (Fin m')) :
    succAbovePermEquiv m' (j, σ) 0 = j := by
  simp [succAbovePermEquiv, Equiv.Perm.coe_mul, insertZeroPerm]

private theorem succAbovePermEquiv_apply_succ {m' : ℕ} (j : Fin (m' + 1))
    (σ : Equiv.Perm (Fin m')) (k : Fin m') :
    succAbovePermEquiv m' (j, σ) k.succ = j.succAbove (σ k) := by
  simp [succAbovePermEquiv, Equiv.Perm.coe_mul, insertZeroPerm,
    Equiv.Perm.decomposeFin_symm_apply_succ]

private theorem foldl_permStep_exists_perm {m : ℕ} :
    ∀ (xs : Fin m → List Bool) (acc rs : List (List Bool)), rs.length = m →
      ∃ π : Equiv.Perm (Fin m),
        (rs.foldl permStep (List.ofFn xs, acc)).2 = (List.ofFn (xs ∘ π)).reverse ++ acc := by
  induction m with
  | zero =>
    intro xs acc rs hrs
    have hnil : rs = [] := List.eq_nil_of_length_eq_zero hrs
    subst hnil
    exact ⟨1, by simp⟩
  | succ m' ih =>
    intro xs acc rs hrs
    cases rs with
    | nil => simp at hrs
    | cons r rs' =>
      have hrs' : rs'.length = m' := by simpa using hrs
      have hj_lt : BitString.binaryValue r % (m' + 1) < m' + 1 := Nat.mod_lt _ (by omega)
      let jFin : Fin (m' + 1) := ⟨BitString.binaryValue r % (m' + 1), hj_lt⟩
      have hmin : min (m' + 1) (BitString.binaryValue r % (m' + 1)) = jFin.val :=
        min_eq_right hj_lt.le
      have hget : (List.ofFn xs).getD jFin.val [] = xs jFin := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        simp [jFin.isLt]
      have hne0 : (m' + 1 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero m')
      have hstep : permStep (List.ofFn xs, acc) r =
          (List.ofFn (fun k : Fin m' => xs (jFin.succAbove k)), xs jFin :: acc) := by
        simp only [permStep, List.length_ofFn, hne0, Bool.false_eq_true, ↓reduceIte, hmin, hget,
          take_append_drop_ofFn]
      rw [List.foldl_cons, hstep]
      obtain ⟨σ, hσ⟩ := ih (fun k : Fin m' => xs (jFin.succAbove k)) (xs jFin :: acc) rs' hrs'
      let π : Equiv.Perm (Fin (m' + 1)) := succAbovePermEquiv m' (jFin, σ)
      refine ⟨π, ?_⟩
      rw [hσ]
      have hofFn : List.ofFn (xs ∘ π) =
          xs jFin :: List.ofFn (fun k : Fin m' => xs (jFin.succAbove (σ k))) := by
        rw [List.ofFn_succ]
        simp [π, succAbovePermEquiv_apply_zero, succAbovePermEquiv_apply_succ]
      rw [hofFn, List.reverse_cons, List.append_assoc, List.singleton_append]
      rfl

/-- Every output in the support of `samplePermList width (List.ofFn xs)` is an exact permutation
`List.ofFn (xs ∘ π)` of `xs`. -/
theorem mem_support_samplePermList {width m : ℕ} (xs : Fin m → List Bool) {ys : List (List Bool)}
    (hys : ys ∈ (ProbComp.eval (samplePermList width (List.ofFn xs))).support) :
    ∃ π : Equiv.Perm (Fin m), ys = List.ofFn (xs ∘ π) := by
  have heval : ProbComp.eval (samplePermList width (List.ofFn xs)) =
      (ProbComp.eval (OracleComp.replicate m (BitString.sampleList width))).map
        fun rs => (rs.foldl permStep (List.ofFn xs, [])).2 := by
    simp only [samplePermList, List.length_ofFn, ProbComp.eval_bind, ProbComp.eval_pure]
    rfl
  rw [heval, PMF.mem_support_map_iff] at hys
  rcases hys with ⟨rs, hrs, rfl⟩
  have hrs_len : rs.length = m := by
    rw [ProbComp.eval_replicate_sampleList, PMF.mem_support_map_iff] at hrs
    rcases hrs with ⟨words, _, rfl⟩
    simp
  obtain ⟨π, hπ⟩ := foldl_permStep_exists_perm xs [] rs hrs_len
  refine ⟨π * Fin.revPerm, ?_⟩
  rw [hπ, List.append_nil]
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  have him : i < m := by simpa using hi2
  rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
  simp only [List.length_ofFn, Function.comp_def, Equiv.Perm.coe_mul, Fin.revPerm_apply, Fin.rev]
  congr 2; ext; simp only; omega

private theorem eval_sampleList_map_binaryValue_mod (width q : ℕ) :
    (BitString.uniformList width).map (fun r => BitString.binaryValue r % q) =
      ProbComp.eval (sampleModNat width q) := by
  simp only [sampleModNat, sampleBinaryNat, ProbComp.eval_map, BitString.eval_sampleList,
    PMF.map_comp]
  rfl

private theorem closeTo_replicate_foldl_permStep (width m : ℕ) :
    ∀ (xs : Fin m → List Bool) (acc : List (List Bool)),
      CloseTo
        ((ProbComp.eval (OracleComp.replicate m (BitString.sampleList width))).map
          fun rs => (rs.foldl permStep (List.ofFn xs, acc)).2)
        ((PMF.uniformOfFintype (Equiv.Perm (Fin m))).map
          fun π : Equiv.Perm (Fin m) => (List.ofFn (xs ∘ π)).reverse ++ acc)
        (ENNReal.ofReal (((m * (m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ width)) := by
  induction m with
  | zero =>
    intro xs acc
    have hL : ((ProbComp.eval (OracleComp.replicate 0 (BitString.sampleList width))).map
        fun rs => (rs.foldl permStep (List.ofFn xs, acc)).2) = PMF.pure acc := by
      simp
    have hR : ((PMF.uniformOfFintype (Equiv.Perm (Fin 0))).map
        fun π : Equiv.Perm (Fin 0) => (List.ofFn (xs ∘ π)).reverse ++ acc) = PMF.pure acc := by
      have hconst : (fun π : Equiv.Perm (Fin 0) => (List.ofFn (xs ∘ π)).reverse ++ acc) =
          Function.const _ acc := by
        funext π; simp
      rw [hconst, PMF.map_const]
    rw [hL, hR]
    simp [CloseTo.refl]
  | succ m' ih =>
    intro xs acc
    let stepKernel (jFin : Fin (m' + 1)) : PMF (List (List Bool)) :=
      (ProbComp.eval (OracleComp.replicate m' (BitString.sampleList width))).map
        fun rs' => (rs'.foldl permStep
          (List.ofFn (fun k : Fin m' => xs (jFin.succAbove k)), xs jFin :: acc)).2
    let idealKernel (jFin : Fin (m' + 1)) : PMF (List (List Bool)) :=
      (PMF.uniformOfFintype (Equiv.Perm (Fin m'))).map
        fun σ : Equiv.Perm (Fin m') =>
          (List.ofFn (fun k : Fin m' => xs (jFin.succAbove (σ k)))).reverse ++ (xs jFin :: acc)
    let jDist : PMF (Fin (m' + 1)) :=
      (ProbComp.eval (sampleModNat width (m' + 1))).map
        fun i => ⟨i % (m' + 1), Nat.mod_lt i (Nat.succ_pos m')⟩
    have hLHS :
        ((ProbComp.eval (OracleComp.replicate (m' + 1) (BitString.sampleList width))).map
          fun rs => (rs.foldl permStep (List.ofFn xs, acc)).2) = jDist.bind stepKernel := by
      rw [OracleComp.replicate_succ, ProbComp.eval_bind]
      simp_rw [ProbComp.eval_map]
      rw [BitString.eval_sampleList, PMF.map_bind]
      simp only [jDist, ← eval_sampleList_map_binaryValue_mod width (m' + 1), PMF.map_comp,
        PMF.bind_map, Function.comp_def, Nat.mod_mod]
      refine congrArg (PMF.bind _) (funext fun r => ?_)
      dsimp only [stepKernel]
      refine congrArg (fun g => PMF.map g _) (funext fun rs' => ?_)
      have hj_lt : BitString.binaryValue r % (m' + 1) < m' + 1 := Nat.mod_lt _ (Nat.succ_pos m')
      let jFin : Fin (m' + 1) := ⟨BitString.binaryValue r % (m' + 1), hj_lt⟩
      have hmin : min (m' + 1) (BitString.binaryValue r % (m' + 1)) = jFin.val :=
        min_eq_right hj_lt.le
      have hget : (List.ofFn xs).getD jFin.val [] = xs jFin := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        simp [jFin.isLt]
      have hne0 : (m' + 1 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero m')
      have hstep : permStep (List.ofFn xs, acc) r =
          (List.ofFn (fun k : Fin m' => xs (jFin.succAbove k)), xs jFin :: acc) := by
        simp only [permStep, List.length_ofFn, hne0, Bool.false_eq_true, ↓reduceIte, hmin, hget,
          take_append_drop_ofFn]
      rw [List.foldl_cons, hstep]
    have hRHS :
        ((PMF.uniformOfFintype (Equiv.Perm (Fin (m' + 1)))).map
          fun π : Equiv.Perm (Fin (m' + 1)) => (List.ofFn (xs ∘ π)).reverse ++ acc) =
        (PMF.uniformOfFintype (Fin (m' + 1))).bind idealKernel := by
      have hunif_prod : PMF.uniformOfFintype (Equiv.Perm (Fin (m' + 1))) =
          ((PMF.uniformOfFintype (Fin (m' + 1))).bind fun jFin =>
            (PMF.uniformOfFintype (Equiv.Perm (Fin m'))).map fun σ =>
              succAbovePermEquiv m' (jFin, σ)) := by
        rw [← PMF.uniformOfFintype_map_equiv (succAbovePermEquiv m')]
        ext π
        simp only [PMF.map_apply, PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype,
          Fintype.card_prod]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun jFin _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        split_ifs
        · rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
            (Or.inl (ENNReal.natCast_ne_top _))]
        · simp
      rw [hunif_prod, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun jFin => ?_)
      rw [PMF.map_comp]
      refine congrArg (fun g => PMF.map g _) (funext fun σ => ?_)
      have hofFn : List.ofFn (xs ∘ succAbovePermEquiv m' (jFin, σ)) =
          xs jFin :: List.ofFn (fun k : Fin m' => xs (jFin.succAbove (σ k))) := by
        rw [List.ofFn_succ]
        simp [succAbovePermEquiv_apply_zero, succAbovePermEquiv_apply_succ]
      change (List.ofFn (xs ∘ succAbovePermEquiv m' (jFin, σ))).reverse ++ acc = _
      rw [hofFn, List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [hLHS, hRHS]
    have hstep1 := (closeTo_sampleModNat_fin width (m' + 1)).bind_left stepKernel
    have hstep2 := CloseTo.bind_right (PMF.uniformOfFintype (Fin (m' + 1))) fun jFin _ =>
      ih (fun k => xs (jFin.succAbove k)) (xs jFin :: acc)
    have hsum := hstep1.trans hstep2
    refine hsum.mono ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    push_cast
    nlinarith

/-- Statistical closeness between `samplePermList width (List.ofFn xs)` and the exact uniform
random permutation of `xs` within `m * (m + 1) / 2 ^ width`. -/
theorem closeTo_samplePermList (width m : ℕ) (xs : Fin m → List Bool) :
    CloseTo (ProbComp.eval (samplePermList width (List.ofFn xs)))
      ((PMF.uniformOfFintype (Equiv.Perm (Fin m))).map
        fun π : Equiv.Perm (Fin m) => List.ofFn (xs ∘ π))
      (ENNReal.ofReal (((m * (m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ width)) := by
  have hL : ProbComp.eval (samplePermList width (List.ofFn xs)) =
      (ProbComp.eval (OracleComp.replicate m (BitString.sampleList width))).map
        fun rs => (rs.foldl permStep (List.ofFn xs, [])).2 := by
    simp only [samplePermList, List.length_ofFn, ProbComp.eval_bind, ProbComp.eval_pure]
    rfl
  have hR : ((PMF.uniformOfFintype (Equiv.Perm (Fin m))).map
        fun π : Equiv.Perm (Fin m) => List.ofFn (xs ∘ π)) =
      ((PMF.uniformOfFintype (Equiv.Perm (Fin m))).map
        fun π : Equiv.Perm (Fin m) => (List.ofFn (xs ∘ π)).reverse ++ []) := by
    let revMul : Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin m) := Equiv.mulRight Fin.revPerm
    conv_lhs => rw [← PMF.uniformOfFintype_map_equiv revMul, PMF.map_comp]
    refine congrArg (fun g => PMF.map g _) (funext fun π => ?_)
    simp only [Function.comp_def, List.append_nil]
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    have him : i < m := by simpa using hi1
    rw [List.getElem_ofFn, List.getElem_reverse, List.getElem_ofFn]
    change xs (((π * Fin.revPerm : Equiv.Perm (Fin m)) ⟨i, him⟩)) =
      xs (π ⟨(List.ofFn (xs ∘ π)).length - 1 - i, _⟩)
    rw [Equiv.Perm.coe_mul, Function.comp_apply, Fin.revPerm_apply]
    congr 2; ext; simp [Fin.rev]; omega
  rw [hL, hR]
  exact closeTo_replicate_foldl_permStep width m xs []

end CslibFrontier.Computability.Probabilistic
