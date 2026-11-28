module

public import CslibFrontier.Languages.Probabilistic.Iteration
public import CslibFrontier.Computability.Complexity.ConvexOracle.FrankWolfe

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Oracle Reduction from Weak Validity to Weak Membership

Certified strict deterministic polynomial-time word-query oracle reduction (`IsOraclePPTOn`) from
weak membership (`WMEM`) to weak validity (`WVAL`) for families of well-bounded centered compact
convex bodies whose inverse relative tolerance `R / δ` has a unary polynomial-time upper bound:

- Word-query `WVAL` wrapper (`queryWvalWord`) matching `Cslib.Complexity.languageOracle`.
- Certified adaptive oracle loops (`approxSupComp`, `secantSearchComp`, `coordLmoComp`,
  `frankWolfeComp`) verified via `Cslib.Probability.IsOraclePPTOn.iterateWith_spec` with
  oracle-independent arithmetic encoding-length invariants.
- Unconditional single-instance (`centeredWmem_polyPrecision_oraclePPT`) and family-level
  (`exists_oraclePPT_centeredWmem_polyPrecision`) oracle polynomial-time reductions.
-/

public section

namespace CslibFrontier.Complexity

open Cslib Cslib.Complexity Cslib.Probability Turing.MultiTapeTM
open scoped CslibFrontier.Complexity

/-! ### Deterministic Polynomial-Time Helpers for Pure Subroutines -/

private theorem computableInPolyTime_prodDenRatList :
    ComputableInPolyTime prodDenRatList (encList encRat) encIntBin := by
  have hmap : ComputableInPolyTime (fun l : List ℚ ↦ l.map fun q ↦ (q.den : ℤ))
      (encList encRat) (encList encIntBin) :=
    ComputableInPolyTime.mapWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.intBin_natCast.comp
        (ComputableInPolyTime.rat_den.comp (ComputableInPolyTime.snd (encList encRat) encRat)))
  exact ComputableInPolyTime.intBin_prod.comp hmap

private theorem computableInPolyTime_sumRatList :
    ComputableInPolyTime sumRatList (encList encRat) encRat := by
  have hD : ComputableInPolyTime (fun l : List ℚ ↦ (prodDenRatList l).toNat)
      (encList encRat) encNat :=
    ComputableInPolyTime.intBin_toNat.comp computableInPolyTime_prodDenRatList
  have hterms : ComputableInPolyTime
      (fun l : List ℚ ↦ l.map fun q ↦ q.num * ((((prodDenRatList l).toNat) / q.den : ℕ) : ℤ))
      (encList encRat) (encList encIntBin) := by
    refine ComputableInPolyTime.mapWithInput ComputableInPolyTime.id' ?_
    have hD' := hD.comp (ComputableInPolyTime.fst (encList encRat) encRat)
    have hqnum := ComputableInPolyTime.rat_num.comp
      (ComputableInPolyTime.snd (encList encRat) encRat)
    have hqden := ComputableInPolyTime.rat_den.comp
      (ComputableInPolyTime.snd (encList encRat) encRat)
    exact ComputableInPolyTime.intBin_mul' hqnum
      (ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.binary_div' hD' hqden))
  have hnum := ComputableInPolyTime.intBin_sum.comp hterms
  exact ComputableInPolyTime.rat_divInt' hnum (ComputableInPolyTime.intBin_natCast.comp hD)

private theorem computableInPolyTime_dotRatList :
    ComputableInPolyTime (fun p : List ℚ × List ℚ ↦ dotRatList p.1 p.2)
      (encPair (encList encRat) (encList encRat)) encRat := by
  have hzip := ComputableInPolyTime.zip encRat encRat
  have hmul : ComputableInPolyTime (fun l : List (ℚ × ℚ) ↦ l.map fun p ↦ p.1 * p.2)
      (encList (encPair encRat encRat)) (encList encRat) :=
    ComputableInPolyTime.mapWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.rat_mul.comp
        (ComputableInPolyTime.snd (encList (encPair encRat encRat)) (encPair encRat encRat)))
  exact computableInPolyTime_sumRatList.comp (hmul.comp hzip)

private theorem computableInPolyTime_sumNumAbs :
    ComputableInPolyTime sumNumAbs (encList encRat) encNat := by
  have hmap : ComputableInPolyTime (fun c : List ℚ ↦ c.map fun q ↦ q.num.natAbs)
      (encList encRat) (encList encNat) :=
    ComputableInPolyTime.mapWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.intBin_natAbs.comp
        (ComputableInPolyTime.rat_num.comp (ComputableInPolyTime.snd (encList encRat) encRat)))
  exact ComputableInPolyTime.binary_sum.comp hmap

private theorem computableInPolyTime_approxSupBoundExp :
    ComputableInPolyTime approxSupBoundExp (encList encRat) encUnary :=
  ComputableInPolyTime.binary_size.comp
    (ComputableInPolyTime.binary_add' computableInPolyTime_sumNumAbs
      (ComputableInPolyTime.const 1))

private theorem computableInPolyTime_approxSupQueryExp :
    ComputableInPolyTime
      (fun p : (CenteredWmemInput × List ℚ) × ℕ ↦ approxSupQueryExp p.1.1 p.1.2 p.2)
      (encPair (encPair encCenteredWmemInput (encList encRat)) encUnary) encUnary := by
  let encIn := encPair (encPair encCenteredWmemInput (encList encRat)) encUnary
  have hp1 : ComputableInPolyTime (fun p : (CenteredWmemInput × List ℚ) × ℕ ↦ p.1)
      encIn (encPair encCenteredWmemInput (encList encRat)) :=
    ComputableInPolyTime.fst (encPair encCenteredWmemInput (encList encRat)) encUnary
  have hinp := hp1.fst'
  have hc := hp1.snd'
  have hE := ComputableInPolyTime.snd (encPair encCenteredWmemInput (encList encRat)) encUnary
  have hBc := computableInPolyTime_approxSupBoundExp.comp hc
  have hrSz := ComputableInPolyTime.binary_size.comp
    (ComputableInPolyTime.rat_den.comp (encCenteredWmemInput_r_polyTime hinp))
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hE hBc) hrSz)
    (ComputableInPolyTime.const 4)

private theorem computableInPolyTime_approxSupSteps :
    ComputableInPolyTime (fun p : List ℚ × ℕ ↦ approxSupSteps p.1 p.2)
      (encPair (encList encRat) encUnary) encUnary :=
  ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add'
      (computableInPolyTime_approxSupBoundExp.comp
        (ComputableInPolyTime.fst (encList encRat) encUnary))
      (ComputableInPolyTime.snd (encList encRat) encUnary))
    (ComputableInPolyTime.const 2)

private theorem computableInPolyTime_addAt :
    ComputableInPolyTime (fun p : (List ℚ × ℕ) × ℚ ↦ addAt p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encRat) encUnary) encRat) (encList encRat) := by
  let encIn := encPair (encPair (encList encRat) encUnary) encRat
  have hzip : ComputableInPolyTime (fun p : (List ℚ × ℕ) × ℚ ↦ p.1.1.zipIdx)
      encIn (encList (encPair encRat encUnary)) :=
    (ComputableInPolyTime.zipIdx encRat).comp
      ((ComputableInPolyTime.fst (encPair (encList encRat) encUnary) encRat).fst')
  refine ComputableInPolyTime.mapWithInput hzip ?_
  have hpar := ComputableInPolyTime.fst encIn (encPair encRat encUnary)
  have helem := ComputableInPolyTime.snd encIn (encPair encRat encUnary)
  have hr := hpar.fst'.snd'
  have hdelta := hpar.snd'
  have hval := helem.fst'
  have hidx := helem.snd'
  have hcond : ComputableInPolyTime
      (fun q : ((List ℚ × ℕ) × ℚ) × (ℚ × ℕ) ↦ decide (q.2.2 = q.1.1.2))
      (encPair encIn (encPair encRat encUnary)) encBool :=
    (ComputableInPolyTime.unary_beq hidx hr).of_enc_eq fun q ↦
      congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
  exact hcond.ite' (ComputableInPolyTime.rat_add' hval hdelta) hval

private theorem computableInPolyTime_coordExp :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ coordExp p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have h : (fun p : ℕ × ℕ ↦ coordExp p.1 p.2) = fun p ↦ (p.1 + 2) + p.2 * (3 * p.1 + 16) :=
    funext fun p ↦ coordExp_eq_formula p.1 p.2
  rw [h]
  fun_prop

private theorem computableInPolyTime_normalizedPoint :
    ComputableInPolyTime normalizedPoint encCenteredWmemInput (encList encRat) := by
  have hzip : ComputableInPolyTime (fun inp : CenteredWmemInput ↦ inp.point.zip inp.center)
      encCenteredWmemInput (encList (encPair encRat encRat)) :=
    (ComputableInPolyTime.zip encRat encRat).comp
      ((encCenteredWmemInput_point_polyTime ComputableInPolyTime.id').prod
        (encCenteredWmemInput_center_polyTime ComputableInPolyTime.id'))
  refine ComputableInPolyTime.mapWithInput hzip ?_
  have hR := encCenteredWmemInput_R_polyTime
    (ComputableInPolyTime.fst encCenteredWmemInput (encPair encRat encRat))
  have hp := ComputableInPolyTime.snd encCenteredWmemInput (encPair encRat encRat)
  exact ComputableInPolyTime.rat_div'
    (ComputableInPolyTime.rat_sub' hp.fst' hp.snd') hR

private theorem computableInPolyTime_fwPrecExp :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ fwPrecExp p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have h : (fun p : ℕ × ℕ ↦ fwPrecExp p.1 p.2) =
      fun p ↦ Nat.log 2 (64 * (p.1 + 1) * p.2 * p.2) + 1 :=
    funext fun p ↦ fwPrecExp_eq_log p.1 p.2
  rw [h]
  fun_prop

private theorem computableInPolyTime_fwSteps :
    ComputableInPolyTime fwSteps encUnary encUnary := by
  have h : fwSteps = fun D ↦ 128 * D * D := funext fwSteps_eq_mul
  rw [h]
  fun_prop

private theorem computableInPolyTime_fwIterateList :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℤ ↦ fwIterateList p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList encIntBin)) (encList encRat) := by
  let encIn := encPair (encPair encUnary encUnary) (encList encIntBin)
  have hp1 := ComputableInPolyTime.fst (encPair encUnary encUnary) (encList encIntBin)
  have hg := hp1.fst'
  have ht := hp1.snd'
  have hS := ComputableInPolyTime.snd (encPair encUnary encUnary) (encList encIntBin)
  have hcond : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℤ ↦ decide (p.1.2 = 0)) encIn encBool :=
    (ComputableInPolyTime.unary_beq ht (ComputableInPolyTime.const 0)).of_enc_eq fun p ↦
      congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
  have hzero : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℤ ↦ p.2.map fun _ ↦ (0 : ℚ))
      encIn (encList encRat) :=
    ComputableInPolyTime.mapWithInput hS (ComputableInPolyTime.const (0 : ℚ))
  have hnonzero : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℤ ↦
        let den : ℤ := ((p.1.2 * (p.1.2 + 1) : ℕ) : ℤ) * (2 : ℤ) ^ (p.1.1 + 5)
        p.2.map fun z ↦ Rat.divInt (2 * z) den)
      encIn (encList encRat) := by
    refine ComputableInPolyTime.mapWithInput hS ?_
    have hp0 := ComputableInPolyTime.fst encIn encIntBin
    have hz := ComputableInPolyTime.snd encIn encIntBin
    have hg' := hg.comp hp0
    have ht' := ht.comp hp0
    have htt1 := ComputableInPolyTime.unary_mul.comp
      (ht'.prod (ComputableInPolyTime.unary_add' ht' (ComputableInPolyTime.const 1)))
    have hpow := ComputableInPolyTime.intBin_pow' (ComputableInPolyTime.const (2 : ℤ))
      (ComputableInPolyTime.unary_add' hg' (ComputableInPolyTime.const 5))
    have hden := ComputableInPolyTime.intBin_mul'
      (ComputableInPolyTime.intBin_natCast_unary.comp htt1) hpow
    have hnum := ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const (2 : ℤ)) hz
    exact ComputableInPolyTime.rat_divInt' hnum hden
  exact hcond.ite' hzero hnonzero

private theorem computableInPolyTime_intBin_min' {α : Type} {enc : α ↪ List Bool}
    {f g : α → ℤ} (hf : ComputableInPolyTime f enc encIntBin)
    (hg : ComputableInPolyTime g enc encIntBin) :
    ComputableInPolyTime (fun x ↦ min (f x) (g x)) enc encIntBin :=
  ((ComputableInPolyTime.intBin_le' hf hg).ite' hf hg).of_enc_eq fun x ↦ by
    congr 1
    by_cases h : f x ≤ g x
    · simp only [h, decide_true, ↓reduceIte, min_eq_left h]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, min_eq_right (le_of_not_ge h)]

private theorem computableInPolyTime_intBin_max' {α : Type} {enc : α ↪ List Bool}
    {f g : α → ℤ} (hf : ComputableInPolyTime f enc encIntBin)
    (hg : ComputableInPolyTime g enc encIntBin) :
    ComputableInPolyTime (fun x ↦ max (f x) (g x)) enc encIntBin :=
  ((ComputableInPolyTime.intBin_le' hf hg).ite' hg hf).of_enc_eq fun x ↦ by
    congr 1
    by_cases h : f x ≤ g x
    · simp only [h, decide_true, ↓reduceIte, max_eq_right h]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, max_eq_left (le_of_not_ge h)]

/-! ### Encoding-Length Bounds for `approxSupBoundExp` and Integers -/

private theorem approxSupBoundExp_le (c : List ℚ) :
    approxSupBoundExp c ≤ 2 * (encList encRat c).length + 2 := by
  rw [approxSupBoundExp_eq_size]
  have hmem : ∀ n ∈ c.map (fun q : ℚ ↦ q.num.natAbs), n.size ≤ (encList encRat c).length := by
    intro n hn
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hn
    have h1 : q.num.natAbs.size ≤ (encIntBin q.num).length := by rw [length_encIntBin]; omega
    have h2 : (encIntBin q.num).length ≤ (encRat q).length := length_encRat_num_le q
    have h3 : (encRat q).length ≤ (encList encRat c).length :=
      SizedListEncoding.length_elem_le (encA := encRat) (encL := encList encRat) c q hq
    omega
  have hsum : (sumNumAbs c).size ≤ (encList encRat c).length + c.length.size := by
    have := Nat.size_sum_le hmem
    rwa [List.length_map] at this
  have hlen : c.length ≤ (encList encRat c).length :=
    SizedListEncoding.length_le (encA := encRat) (encL := encList encRat) c
  have hlen_sz : c.length.size ≤ c.length := Nat.size_le_self c.length
  have hadd : (sumNumAbs c + 1).size ≤ (sumNumAbs c).size + 1 := by
    refine Nat.size_le.mpr ?_
    have h1 := Nat.lt_size_self (sumNumAbs c)
    have h2 : 0 < 2 ^ (sumNumAbs c).size := Nat.two_pow_pos _
    rw [Nat.pow_succ]
    omega
  omega

private theorem nat_size_le_of_le_two_pow {n k : ℕ} (h : n ≤ 2 ^ k) : n.size ≤ k + 1 := by
  refine Nat.size_le.mpr ?_
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [Nat.pow_succ]
  omega

/-! ### Generic `Id`-Interpretation Lemma for `OracleComp.iterate` -/

private theorem interpret_id_iterate_eq {State : Type} (A : Set (List Bool))
    (stepC : State → WordQueryComp Unit State) (stepD : State → State)
    (hstep : ∀ st, OracleComp.interpret (m := Id) (languageOracle A) (stepC st) = stepD st)
    (n : ℕ) (init : State) :
    OracleComp.interpret (m := Id) (languageOracle A) (OracleComp.iterate n stepC init) =
      stepD^[n] init := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [OracleComp.iterate_succ, OracleComp.interpret_bind, Function.iterate_succ_apply']
    change OracleComp.interpret (m := Id) (languageOracle A)
      (stepC (OracleComp.interpret (m := Id) (languageOracle A)
        (OracleComp.iterate n stepC init))) = _
    rw [ih, hstep]

/-! ### Single `WVAL` Word Query -/

/-- Issue one `WVAL` word query on channel `()`, reading only the first bit of the reply. -/
@[expose] def queryWvalWord (w : WvalQuery) : WordQueryComp Unit Bool :=
  (fun reply ↦ reply.headD false) <$> (List.take 1 <$> OracleComp.query ((), encWvalQuery w))

@[simp]
theorem interpret_id_queryWvalWord (A : Set (List Bool)) (w : WvalQuery) :
    OracleComp.interpret (m := Id) (languageOracle A) (queryWvalWord w) =
      @decide (encWvalQuery w ∈ A) (Classical.propDecidable _) := by
  change (List.take 1 (languageOracle A ((), encWvalQuery w))).headD false = _
  simp only [languageOracle_apply, List.take_succ_cons, List.take_zero, List.headD_cons]

private theorem isOraclePPTOn_queryWvalWord :
    IsOraclePPTOn encWvalQuery encBool
      (fun w ↦ OracleComp.interpret ProbOracleComp.query (queryWvalWord w)) := by
  have hq : IsOraclePPTOn encWvalQuery encBits
      (fun w : WvalQuery ↦ List.take 1 <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool ↦ List Bool)
          ((), encWvalQuery w)) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.of_eq fun _ ↦ rfl)
      (ComputableInPolyTime.const 1)
  have hmap := hq.map (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false)
  refine hmap.congr fun w State oracle s ↦ ?_
  simp only [queryWvalWord, OracleComp.interpret_map, OracleComp.interpret_query]

/-! ### Stage 1 Oracle Program: Dyadic Support-Function Bisection (`approxSupComp`) -/

private abbrev ApproxSupIn : Type := ((CenteredWmemInput × List ℚ) × ℕ) × ℚ

private def encApproxSupIn : ApproxSupIn ↪ List Bool :=
  encPair (encPair (encPair encCenteredWmemInput (encList encRat)) encUnary) encRat

private def encApproxSupState : ℕ × ℤ ↪ List Bool :=
  encPair encUnary encIntBin

/-- One oracle step of support-function bisection. -/
@[expose] def approxSupStepComp (inp : CenteredWmemInput) (c : List ℚ) (E : ℕ) (cDotA0 : ℚ)
    (st : ℕ × ℤ) : WordQueryComp Unit (ℕ × ℤ) :=
  let K_sup := approxSupSteps c E
  let half : ℤ := (2 : ℤ) ^ (K_sup - 1 - st.1)
  let midInt : ℤ := st.2 + half
  let γ₁ : ℚ := Rat.divInt midInt ((2 : ℤ) ^ (E + 1))
  let γ_K : ℚ := inp.R * γ₁ + cDotA0
  let ε_K : ℚ := Rat.divInt 1 ((2 : ℤ) ^ (approxSupQueryExp inp c E))
  (fun b ↦ (st.1 + 1, if b then midInt else st.2)) <$> queryWvalWord ⟨c, γ_K, ε_K⟩

/-- Oracle program computing `approxSupLoop` against a `WVAL` language oracle. -/
@[expose] def approxSupComp (inp : CenteredWmemInput) (c : List ℚ) (E : ℕ) :
    WordQueryComp Unit ℤ :=
  let B_c := approxSupBoundExp c
  let cDotA0 := dotRatList c inp.center
  let init : ℕ × ℤ := (0, -((2 : ℤ) ^ (B_c + E + 1)))
  Prod.snd <$> OracleComp.iterate (approxSupSteps c E)
    (approxSupStepComp inp c E cDotA0) init

@[simp]
theorem interpret_id_approxSupComp (A : Set (List Bool))
    (inp : CenteredWmemInput) (c : List ℚ) (E : ℕ) :
    OracleComp.interpret (m := Id) (languageOracle A) (approxSupComp inp c E) =
      approxSupLoop (fun w ↦ @decide (encWvalQuery w ∈ A) (Classical.propDecidable _)) inp c E := by
  rw [approxSupLoop_eq_iterate]
  dsimp only [approxSupComp]
  have hstep : ∀ st : ℕ × ℤ,
      OracleComp.interpret (m := Id) (languageOracle A)
        (approxSupStepComp inp c E (dotRatList c inp.center) st) =
      approxSupStep (fun w ↦ @decide (encWvalQuery w ∈ A) (Classical.propDecidable _))
        inp c E (dotRatList c inp.center) st := fun st ↦ by
    rw [approxSupStep_eq_pair]
    dsimp only [approxSupStepComp]
    rw [OracleComp.interpret_map]
    change (fun b : Bool ↦
        (st.1 + 1, if b then st.2 + (2 : ℤ) ^ (approxSupSteps c E - 1 - st.1) else st.2))
      (OracleComp.interpret (m := Id) (languageOracle A) (queryWvalWord _)) = _
    rw [interpret_id_queryWvalWord]
  rw [OracleComp.interpret_map]
  exact congrArg Prod.snd (interpret_id_iterate_eq A _ _ hstep _ _)

private def approxSupQueryOf (q : ApproxSupIn × (ℕ × ℤ)) : WvalQuery :=
  let K_sup := approxSupSteps q.1.1.1.2 q.1.1.2
  let half : ℤ := (2 : ℤ) ^ (K_sup - 1 - q.2.1)
  let midInt : ℤ := q.2.2 + half
  let γ₁ : ℚ := Rat.divInt midInt ((2 : ℤ) ^ (q.1.1.2 + 1))
  let γ_K : ℚ := q.1.1.1.1.R * γ₁ + q.1.2
  let ε_K : ℚ := Rat.divInt 1 ((2 : ℤ) ^ (approxSupQueryExp q.1.1.1.1 q.1.1.1.2 q.1.1.2))
  ⟨q.1.1.1.2, γ_K, ε_K⟩

private def approxSupUpdateOf (q : ApproxSupIn × (ℕ × ℤ)) (b : Bool) : ℕ × ℤ :=
  let K_sup := approxSupSteps q.1.1.1.2 q.1.1.2
  let half : ℤ := (2 : ℤ) ^ (K_sup - 1 - q.2.1)
  let midInt : ℤ := q.2.2 + half
  (q.2.1 + 1, if b then midInt else q.2.2)

private theorem isOraclePPTOn_approxSupStepComp :
    IsOraclePPTOn (encPair encApproxSupIn encApproxSupState) encApproxSupState
      (fun q ↦ OracleComp.interpret ProbOracleComp.query
        (approxSupStepComp q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)) := by
  have hpa := ComputableInPolyTime.fst encApproxSupIn encApproxSupState
  have hst := ComputableInPolyTime.snd encApproxSupIn encApproxSupState
  have hinp := hpa.fst'.fst'.fst'
  have hc := hpa.fst'.fst'.snd'
  have hE := hpa.fst'.snd'
  have hdot := hpa.snd'
  have hKsup := computableInPolyTime_approxSupSteps.comp (hc.prod hE)
  have hexpHalf := ComputableInPolyTime.unary_sub.comp
    ((ComputableInPolyTime.unary_sub.comp (hKsup.prod (ComputableInPolyTime.const 1))).prod
      hst.fst')
  have hhalf := ComputableInPolyTime.intBin_pow' (ComputableInPolyTime.const (2 : ℤ)) hexpHalf
  have hmid := ComputableInPolyTime.intBin_add' hst.snd' hhalf
  have hpowE1 := ComputableInPolyTime.intBin_pow' (ComputableInPolyTime.const (2 : ℤ))
    (ComputableInPolyTime.unary_add' hE (ComputableInPolyTime.const 1))
  have hγ1 := ComputableInPolyTime.rat_divInt' hmid hpowE1
  have hγK := ComputableInPolyTime.rat_add'
    (ComputableInPolyTime.rat_mul' (encCenteredWmemInput_R_polyTime hinp) hγ1) hdot
  have hEq := computableInPolyTime_approxSupQueryExp.comp hpa.fst'
  have hεK := ComputableInPolyTime.rat_divInt' (ComputableInPolyTime.const (1 : ℤ))
    (ComputableInPolyTime.intBin_pow' (ComputableInPolyTime.const (2 : ℤ)) hEq)
  have hmkQ : ComputableInPolyTime approxSupQueryOf
      (encPair encApproxSupIn encApproxSupState) encWvalQuery :=
    (encWvalQuery_mk_polyTime hc hγK hεK).of_enc_eq fun q ↦
      congrArg encWvalQuery (by dsimp only [Function.comp_def, approxSupQueryOf])
  have hpost : ComputableInPolyTime (fun p : (ApproxSupIn × (ℕ × ℤ)) × Bool ↦
      approxSupUpdateOf p.1 p.2)
      (encPair (encPair encApproxSupIn encApproxSupState) encBool) encApproxSupState := by
    have hp1 := ComputableInPolyTime.fst (encPair encApproxSupIn encApproxSupState) encBool
    have hb := ComputableInPolyTime.snd (encPair encApproxSupIn encApproxSupState) encBool
    have hi' := ComputableInPolyTime.unary_add' (hst.fst'.comp hp1) (ComputableInPolyTime.const 1)
    exact (hi'.prod (hb.ite' (hmid.comp hp1) (hst.snd'.comp hp1))).of_enc_eq fun p ↦
      congrArg encApproxSupState (by dsimp only [Function.comp_def, approxSupUpdateOf])
  have hq := IsOraclePPTOn.map_with (f := approxSupUpdateOf)
    (isOraclePPTOn_queryWvalWord.preprocess hmkQ) hpost
  refine hq.congr fun q State oracle s ↦ ?_
  simp only [approxSupStepComp, approxSupQueryOf, OracleComp.interpret_map]
  rfl

private theorem isOraclePPTOn_approxSupComp :
    IsOraclePPTOn (encPair (encPair encCenteredWmemInput (encList encRat)) encUnary) encIntBin
      (fun p ↦ OracleComp.interpret ProbOracleComp.query (approxSupComp p.1.1 p.1.2 p.2)) := by
  let encIn := encPair (encPair encCenteredWmemInput (encList encRat)) encUnary
  let prep : ((CenteredWmemInput × List ℚ) × ℕ) → ApproxSupIn :=
    fun p ↦ (p, dotRatList p.1.2 p.1.1.center)
  have hprep : ComputableInPolyTime prep encIn encApproxSupIn := by
    have hp1 := ComputableInPolyTime.fst (encPair encCenteredWmemInput (encList encRat)) encUnary
    have ha0 := encCenteredWmemInput_center_polyTime hp1.fst'
    exact (ComputableInPolyTime.id'.prod
      (computableInPolyTime_dotRatList.comp (hp1.snd'.prod ha0))).of_enc_eq fun p ↦
        congrArg encApproxSupIn (by dsimp only [Function.comp_def, prep])
  have hcount : ComputableInPolyTime (fun a : ApproxSupIn ↦ approxSupSteps a.1.1.2 a.1.2)
      encApproxSupIn encUnary := by
    have ha1 := ComputableInPolyTime.fst
      (encPair (encPair encCenteredWmemInput (encList encRat)) encUnary) encRat
    exact (computableInPolyTime_approxSupSteps.comp (ha1.fst'.snd'.prod ha1.snd')).of_enc_eq
      fun a ↦ congrArg encUnary (by dsimp only [Function.comp_def])
  have hinit : ComputableInPolyTime
      (fun a : ApproxSupIn ↦ (0, -((2 : ℤ) ^ (approxSupBoundExp a.1.1.2 + a.1.2 + 1))))
      encApproxSupIn encApproxSupState := by
    have ha1 := ComputableInPolyTime.fst
      (encPair (encPair encCenteredWmemInput (encList encRat)) encUnary) encRat
    have hexp := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (computableInPolyTime_approxSupBoundExp.comp ha1.fst'.snd')
        ha1.snd')
      (ComputableInPolyTime.const 1)
    exact ((ComputableInPolyTime.const 0).prod
      (ComputableInPolyTime.intBin_neg.comp
        (ComputableInPolyTime.intBin_pow' (ComputableInPolyTime.const (2 : ℤ)) hexp))).of_enc_eq
      fun a ↦ congrArg encApproxSupState (by dsimp only [Function.comp_def])
  have hloop := IsOraclePPTOn.iterateWith_spec
    (input := encApproxSupIn) (stateEncoding := encApproxSupState)
    (count := fun a ↦ approxSupSteps a.1.1.2 a.1.2)
    (initial := fun a ↦ (0, -((2 : ℤ) ^ (approxSupBoundExp a.1.1.2 + a.1.2 + 1))))
    (step := fun a st ↦ OracleComp.interpret ProbOracleComp.query
      (approxSupStepComp a.1.1.1 a.1.1.2 a.1.2 a.2 st))
    hcount hinit isOraclePPTOn_approxSupStepComp
    (invariant := fun a i st ↦
      st.1 = i ∧ -((2 : ℤ) ^ (approxSupBoundExp a.1.1.2 + a.1.2 + 1)) ≤ st.2 ∧
        st.2 + (2 : ℤ) ^ (approxSupSteps a.1.1.2 a.1.2 - i) ≤
          (2 : ℤ) ^ (approxSupBoundExp a.1.1.2 + a.1.2 + 1))
    (hbase := fun a ↦ by
      refine ⟨rfl, le_rfl, ?_⟩
      have hK : (2 : ℤ) ^ approxSupSteps a.1.1.2 a.1.2 =
          2 * (2 : ℤ) ^ (approxSupBoundExp a.1.1.2 + a.1.2 + 1) := by
        rw [approxSupSteps_eq_add, pow_succ, mul_comm]
      rw [Nat.sub_zero, hK]; omega)
    (hpreserve := fun a i st hi ⟨h1, hlo, hhi⟩ next hnext ↦ by
      simp only [approxSupStepComp, OracleComp.interpret_map,
        OracleComp.mem_supportWith_map_iff] at hnext
      obtain ⟨b, _, rfl⟩ := hnext
      rw [h1]
      set half : ℤ := (2 : ℤ) ^ (approxSupSteps a.1.1.2 a.1.2 - 1 - i)
      have hsplit : (2 : ℤ) ^ (approxSupSteps a.1.1.2 a.1.2 - i) = 2 * half := by
        have : approxSupSteps a.1.1.2 a.1.2 - i =
            (approxSupSteps a.1.1.2 a.1.2 - 1 - i) + 1 := by omega
        rw [this, pow_succ, mul_comm]
      have hnextPow : (2 : ℤ) ^ (approxSupSteps a.1.1.2 a.1.2 - (i + 1)) = half := by
        congr 1; omega
      have hhalf_nn : (0 : ℤ) ≤ half := by positivity
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact ⟨trivial, hlo, by rw [hnextPow]; omega⟩
      · exact ⟨trivial, by omega, by rw [hnextPow]; omega⟩)
    (size := fun a ↦ 9 * (encApproxSupIn a).length + 20)
    (hsize := PolyBounded.of_forall_le 29 1 fun a ↦ by simp; omega)
    (hbound := fun a i st hi ⟨h1, hlo, hhi⟩ ↦ by
      have hhalf_nn : (0 : ℤ) ≤ (2 : ℤ) ^ (approxSupSteps a.1.1.2 a.1.2 - i) := by positivity
      have habs : st.2.natAbs ≤ 2 ^ (approxSupBoundExp a.1.1.2 + a.1.2 + 1) := by
        zify; rw [abs_le]; exact ⟨hlo, by omega⟩
      have hsz : st.2.natAbs.size ≤ approxSupBoundExp a.1.1.2 + a.1.2 + 2 :=
        nat_size_le_of_le_two_pow habs
      have hBc : approxSupBoundExp a.1.1.2 ≤ 2 * (encList encRat a.1.1.2).length + 2 :=
        approxSupBoundExp_le a.1.1.2
      have hcL : (encList encRat a.1.1.2).length ≤ (encApproxSupIn a).length :=
        (length_le_encPair_right _ _ _).trans
          ((length_le_encPair_left _ _ _).trans (length_le_encPair_left _ _ _))
      have hEL : a.1.2 ≤ (encApproxSupIn a).length := by
        have h1' : (encUnary a.1.2).length ≤ (encApproxSupIn a).length :=
          (length_le_encPair_right _ _ _).trans (length_le_encPair_left _ _ _)
        simpa [encUnary_apply] using h1'
      dsimp only [encApproxSupState]
      rw [length_encPair, encUnary_apply, List.length_replicate, length_encIntBin, h1]
      rw [approxSupSteps_eq_add] at hi
      omega)
  have hres := (hloop.1.map (ComputableInPolyTime.snd encUnary encIntBin)).preprocess hprep
  refine hres.congr fun p State oracle s ↦ ?_
  simp only [approxSupComp, prep, OracleComp.interpret_map, OracleComp.interpret_iterate]

/-! ### Stage 2 Oracle Program: 1D Convex Secant Binary Search (`secantSearchComp`) -/

private abbrev SecantIn : Type := ((CenteredWmemInput × List ℚ) × (ℕ × ℕ)) × ℕ

private def encSecantIn : SecantIn ↪ List Bool :=
  encPair (encPair (encPair encCenteredWmemInput (encList encRat)) (encPair encUnary encUnary))
    encUnary

private def encSecantState : SecantState ↪ List Bool :=
  encPair (encPair encUnary encNat) (encPair encIntBin encIntBin)

/-- Deterministic update of `SecantState` given the two bisection answers `h1Int, h2Int`. -/
@[expose] def secantSearchUpdate (g : ℕ) (st : SecantState) (h1Int h2Int : ℤ) : SecantState :=
  let K_bs := g + 6
  let j := st.1.1
  let aInt := st.1.2
  let sLInt := st.2.1
  let sRInt := st.2.2
  let qStep : ℕ := 4 ^ (K_bs - 1 - j)
  let shift : ℕ := 2 * (K_bs - j) - 1
  let sRoundInt : ℤ := (Rat.divInt (h2Int - h1Int) ((2 : ℤ) ^ shift)).floor
  let sClamped : ℤ := max sLInt (min sRInt sRoundInt)
  if decide (sClamped - sLInt ≤ sRInt - sClamped) then
    ((j + 1, aInt), (sLInt, sClamped))
  else
    ((j + 1, aInt + 3 * qStep), (sClamped, sRInt))

/-- One oracle step of 1D quarter-split convex secant binary search. -/
@[expose] def secantSearchStepComp (inp : CenteredWmemInput) (c : List ℚ) (r P g : ℕ)
    (st : SecantState) : WordQueryComp Unit SecantState := do
  let K_bs := g + 6
  let qStep : ℕ := 4 ^ (K_bs - 1 - st.1.1)
  let denT : ℤ := (2 : ℤ) ^ (P + 2 * K_bs)
  let m1 : ℚ := Rat.divInt ((st.1.2 + qStep : ℕ) : ℤ) denT
  let m2 : ℚ := Rat.divInt ((st.1.2 + 3 * qStep : ℕ) : ℤ) denT
  let E_r := P + 2 * K_bs + g + 4
  let h1Int ← approxSupComp inp (addAt c r m1) E_r
  let h2Int ← approxSupComp inp (addAt c r m2) E_r
  pure (secantSearchUpdate g st h1Int h2Int)

/-- Oracle program computing `secantSearchLoop` against a `WVAL` language oracle. -/
@[expose] def secantSearchComp (inp : CenteredWmemInput) (c : List ℚ) (r P g : ℕ) :
    WordQueryComp Unit (ℕ × ℤ) :=
  let K_bs := g + 6
  let S_unit : ℤ := (2 : ℤ) ^ (g + 5)
  let init : SecantState := ((0, 0), (-S_unit, S_unit))
  (fun fin : SecantState ↦ (fin.1.2, fin.2.1)) <$>
    OracleComp.iterate K_bs (secantSearchStepComp inp c r P g) init

@[simp]
theorem interpret_id_secantSearchComp (A : Set (List Bool))
    (inp : CenteredWmemInput) (c : List ℚ) (r P g : ℕ) :
    OracleComp.interpret (m := Id) (languageOracle A) (secantSearchComp inp c r P g) =
      secantSearchLoop (fun w ↦ @decide (encWvalQuery w ∈ A) (Classical.propDecidable _))
        inp c r P g := by
  rw [secantSearchLoop_eq_iterate]
  dsimp only [secantSearchComp]
  have hstep : ∀ st : SecantState,
      OracleComp.interpret (m := Id) (languageOracle A) (secantSearchStepComp inp c r P g st) =
      secantSearchStep (fun w ↦ @decide (encWvalQuery w ∈ A) (Classical.propDecidable _))
        inp c r P g st := fun st ↦ by
    rw [secantSearchStep_eq_ite]
    dsimp only [secantSearchStepComp, secantSearchUpdate]
    simp only [OracleComp.interpret_bind, OracleComp.interpret_pure, interpret_id_approxSupComp]
    rfl
  rw [OracleComp.interpret_map]
  exact congrArg (fun fin : SecantState ↦ (fin.1.2, fin.2.1))
    (interpret_id_iterate_eq A _ _ hstep _ _)

private def secantArg1 (q : SecantIn × SecantState) : (CenteredWmemInput × List ℚ) × ℕ :=
  let K_bs := q.1.2 + 6
  let qStep : ℕ := 4 ^ (K_bs - 1 - q.2.1.1)
  let denT : ℤ := (2 : ℤ) ^ (q.1.1.2.2 + 2 * K_bs)
  let m1 : ℚ := Rat.divInt ((q.2.1.2 + qStep : ℕ) : ℤ) denT
  ((q.1.1.1.1, addAt q.1.1.1.2 q.1.1.2.1 m1), q.1.1.2.2 + 2 * K_bs + q.1.2 + 4)

private def secantArg2 (q : SecantIn × SecantState) : (CenteredWmemInput × List ℚ) × ℕ :=
  let K_bs := q.1.2 + 6
  let qStep : ℕ := 4 ^ (K_bs - 1 - q.2.1.1)
  let denT : ℤ := (2 : ℤ) ^ (q.1.1.2.2 + 2 * K_bs)
  let m2 : ℚ := Rat.divInt ((q.2.1.2 + 3 * qStep : ℕ) : ℤ) denT
  ((q.1.1.1.1, addAt q.1.1.1.2 q.1.1.2.1 m2), q.1.1.2.2 + 2 * K_bs + q.1.2 + 4)

private theorem computableInPolyTime_secantArgs :
    ComputableInPolyTime secantArg1 (encPair encSecantIn encSecantState)
      (encPair (encPair encCenteredWmemInput (encList encRat)) encUnary) ∧
    ComputableInPolyTime secantArg2 (encPair encSecantIn encSecantState)
      (encPair (encPair encCenteredWmemInput (encList encRat)) encUnary) := by
  have hpa := ComputableInPolyTime.fst encSecantIn encSecantState
  have hst := ComputableInPolyTime.snd encSecantIn encSecantState
  have hinp := hpa.fst'.fst'.fst'
  have hc := hpa.fst'.fst'.snd'
  have hr := hpa.fst'.snd'.fst'
  have hP := hpa.fst'.snd'.snd'
  have hg := hpa.snd'
  have hKbs := ComputableInPolyTime.unary_add' hg (ComputableInPolyTime.const 6)
  have hqExp := ComputableInPolyTime.unary_sub.comp
    ((ComputableInPolyTime.unary_sub.comp (hKbs.prod (ComputableInPolyTime.const 1))).prod
      hst.fst'.fst')
  have hqStep := ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 4) hqExp
  have hP2K := ComputableInPolyTime.unary_add' hP
    (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hKbs))
  have hdenT := ComputableInPolyTime.intBin_pow' (ComputableInPolyTime.const (2 : ℤ)) hP2K
  have hm1 := ComputableInPolyTime.rat_divInt'
    (ComputableInPolyTime.intBin_natCast.comp
      (ComputableInPolyTime.binary_add' hst.fst'.snd' hqStep)) hdenT
  have hm2 := ComputableInPolyTime.rat_divInt'
    (ComputableInPolyTime.intBin_natCast.comp
      (ComputableInPolyTime.binary_add' hst.fst'.snd'
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3) hqStep))) hdenT
  have hEr := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' hP2K hg) (ComputableInPolyTime.const 4)
  refine ⟨?_, ?_⟩
  · exact ((hinp.prod (computableInPolyTime_addAt.comp ((hc.prod hr).prod hm1))).prod hEr).of_enc_eq
      fun q ↦ congrArg (encPair (encPair encCenteredWmemInput (encList encRat)) encUnary)
        (by dsimp only [Function.comp_def, secantArg1])
  · exact ((hinp.prod (computableInPolyTime_addAt.comp ((hc.prod hr).prod hm2))).prod hEr).of_enc_eq
      fun q ↦ congrArg (encPair (encPair encCenteredWmemInput (encList encRat)) encUnary)
        (by dsimp only [Function.comp_def, secantArg2])

private def secantUpdateOf (p : (SecantIn × SecantState) × ℤ) (h2Int : ℤ) : SecantState :=
  secantSearchUpdate p.1.1.2 p.1.2 p.2 h2Int

private theorem computableInPolyTime_secantSearchUpdate :
    ComputableInPolyTime
      (fun p : ((SecantIn × SecantState) × ℤ) × ℤ ↦ secantUpdateOf p.1 p.2)
      (encPair (encPair (encPair encSecantIn encSecantState) encIntBin) encIntBin)
      encSecantState := by
  let encMid := encPair (encPair encSecantIn encSecantState) encIntBin
  have hp0 := (ComputableInPolyTime.fst encMid encIntBin).fst'
  have hh1 := (ComputableInPolyTime.fst encMid encIntBin).snd'
  have hh2 := ComputableInPolyTime.snd encMid encIntBin
  have hpa := (ComputableInPolyTime.fst encSecantIn encSecantState).comp hp0
  have hst' := (ComputableInPolyTime.snd encSecantIn encSecantState).comp hp0
  have hKbs' := ComputableInPolyTime.unary_add' hpa.snd' (ComputableInPolyTime.const 6)
  have hj' := hst'.fst'.fst'
  have ha' := hst'.fst'.snd'
  have hsL' := hst'.snd'.fst'
  have hsR' := hst'.snd'.snd'
  have hqExp' := ComputableInPolyTime.unary_sub.comp
    ((ComputableInPolyTime.unary_sub.comp (hKbs'.prod (ComputableInPolyTime.const 1))).prod hj')
  have hqStep' := ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 4) hqExp'
  have hshift := ComputableInPolyTime.unary_sub.comp
    ((ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const 2).prod
        (ComputableInPolyTime.unary_sub.comp (hKbs'.prod hj')))).prod
      (ComputableInPolyTime.const 1))
  have hsRound := ComputableInPolyTime.rat_floor'
    (ComputableInPolyTime.rat_divInt' (ComputableInPolyTime.intBin_sub' hh2 hh1)
      (ComputableInPolyTime.intBin_pow' (ComputableInPolyTime.const (2 : ℤ)) hshift))
  have hsClamped := computableInPolyTime_intBin_max' hsL'
    (computableInPolyTime_intBin_min' hsR' hsRound)
  have hcond := ComputableInPolyTime.intBin_le'
    (ComputableInPolyTime.intBin_sub' hsClamped hsL')
    (ComputableInPolyTime.intBin_sub' hsR' hsClamped)
  have hj1 := ComputableInPolyTime.unary_add' hj' (ComputableInPolyTime.const 1)
  have hbr1 := (hj1.prod ha').prod (hsL'.prod hsClamped)
  have hbr2 := (hj1.prod (ComputableInPolyTime.binary_add' ha'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3) hqStep'))).prod
    (hsClamped.prod hsR')
  exact (hcond.ite' hbr1 hbr2).of_enc_eq fun p ↦
    congrArg encSecantState (by dsimp only [Function.comp_def, secantUpdateOf, secantSearchUpdate])

private theorem isOraclePPTOn_secantSearchStepComp :
    IsOraclePPTOn (encPair encSecantIn encSecantState) encSecantState
      (fun q ↦ OracleComp.interpret ProbOracleComp.query
        (secantSearchStepComp q.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)) := by
  have harg1 := computableInPolyTime_secantArgs.1
  have harg2' : ComputableInPolyTime
      (fun p : (SecantIn × SecantState) × ℤ ↦ secantArg2 p.1)
      (encPair (encPair encSecantIn encSecantState) encIntBin)
      (encPair (encPair encCenteredWmemInput (encList encRat)) encUnary) :=
    (computableInPolyTime_secantArgs.2.comp
      (ComputableInPolyTime.fst (encPair encSecantIn encSecantState) encIntBin)).of_enc_eq
      fun _ ↦ congrArg (encPair (encPair encCenteredWmemInput (encList encRat)) encUnary) rfl
  have hcall1 := isOraclePPTOn_approxSupComp.preprocess harg1
  have hcall2 := isOraclePPTOn_approxSupComp.preprocess harg2'
  have hstep2 := IsOraclePPTOn.map_with (f := secantUpdateOf) hcall2
    computableInPolyTime_secantSearchUpdate
  have hcomp := IsOraclePPTOn.bind_with
    (second := fun q h1Int ↦
      secantUpdateOf (q, h1Int) <$>
        OracleComp.interpret ProbOracleComp.query
          (approxSupComp (secantArg2 q).1.1 (secantArg2 q).1.2 (secantArg2 q).2))
    hcall1 hstep2
  have heq : ∀ q : SecantIn × SecantState,
      (do
        let h1Int ← OracleComp.interpret ProbOracleComp.query
          (approxSupComp (secantArg1 q).1.1 (secantArg1 q).1.2 (secantArg1 q).2)
        secantUpdateOf (q, h1Int) <$>
          OracleComp.interpret ProbOracleComp.query
            (approxSupComp (secantArg2 q).1.1 (secantArg2 q).1.2 (secantArg2 q).2)) =
      OracleComp.interpret ProbOracleComp.query
        (secantSearchStepComp q.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2) := by
    intro q
    dsimp only [secantSearchStepComp, secantArg1, secantArg2]
    rw [OracleComp.interpret_bind]
    congr 1
    funext h1Int
    rw [OracleComp.interpret_bind]
    simp only [OracleComp.interpret_pure, bind_pure_comp]
    rfl
  exact hcomp.congr fun q State oracle s ↦
    congrArg (fun c ↦ ProbOracleComp.runWith oracle c s) (heq q)

private theorem isOraclePPTOn_secantSearchComp_and_support :
    IsOraclePPTOn encSecantIn (encPair encNat encIntBin)
      (fun a ↦ OracleComp.interpret ProbOracleComp.query
        (secantSearchComp a.1.1.1 a.1.1.2 a.1.2.1 a.1.2.2 a.2)) ∧
    ∀ a : SecantIn, ∀ res ∈ OracleComp.support
      (OracleComp.interpret ProbOracleComp.query
        (secantSearchComp a.1.1.1 a.1.1.2 a.1.2.1 a.1.2.2 a.2)),
      res.1 < 4 ^ (a.2 + 6) ∧ res.2.natAbs ≤ 2 ^ (a.2 + 5) := by
  have hcount : ComputableInPolyTime (fun a : SecantIn ↦ a.2 + 6) encSecantIn encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.snd
        (encPair (encPair encCenteredWmemInput (encList encRat)) (encPair encUnary encUnary))
        encUnary)
      (ComputableInPolyTime.const 6)
  have hinit : ComputableInPolyTime
      (fun a : SecantIn ↦ (((0, 0), (-((2 : ℤ) ^ (a.2 + 5)), (2 : ℤ) ^ (a.2 + 5))) : SecantState))
      encSecantIn encSecantState := by
    have hg := ComputableInPolyTime.snd
      (encPair (encPair encCenteredWmemInput (encList encRat)) (encPair encUnary encUnary)) encUnary
    have hS := ComputableInPolyTime.intBin_pow' (ComputableInPolyTime.const (2 : ℤ))
      (ComputableInPolyTime.unary_add' hg (ComputableInPolyTime.const 5))
    exact ((ComputableInPolyTime.const 0).prod (ComputableInPolyTime.const 0)).prod
      ((ComputableInPolyTime.intBin_neg.comp hS).prod hS)
  have hloop := IsOraclePPTOn.iterateWith_spec
    (input := encSecantIn) (stateEncoding := encSecantState)
    (count := fun a ↦ a.2 + 6)
    (initial := fun a ↦ ((0, 0), (-((2 : ℤ) ^ (a.2 + 5)), (2 : ℤ) ^ (a.2 + 5))))
    (step := fun a st ↦ OracleComp.interpret ProbOracleComp.query
      (secantSearchStepComp a.1.1.1 a.1.1.2 a.1.2.1 a.1.2.2 a.2 st))
    hcount hinit isOraclePPTOn_secantSearchStepComp
    (invariant := fun a i st ↦
      st.1.1 = i ∧ st.1.2 + 4 ^ (a.2 + 6 - i) ≤ 4 ^ (a.2 + 6) ∧
        -((2 : ℤ) ^ (a.2 + 5)) ≤ st.2.1 ∧ st.2.1 ≤ st.2.2 ∧ st.2.2 ≤ (2 : ℤ) ^ (a.2 + 5))
    (hbase := fun a ↦ by
      have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ (a.2 + 5) := by positivity
      dsimp only
      exact ⟨rfl, by simp, le_rfl, by omega, le_rfl⟩)
    (hpreserve := fun a i st hi ⟨h1, ha, hL, hLR, hR⟩ next hnext ↦ by
      simp only [secantSearchStepComp, OracleComp.interpret_bind, OracleComp.interpret_pure,
        OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
        Set.mem_singleton_iff] at hnext
      obtain ⟨h1Int, _, h2Int, _, rfl⟩ := hnext
      dsimp only [secantSearchUpdate]
      rw [h1]
      set qStep : ℕ := 4 ^ (a.2 + 6 - 1 - i)
      have hq4 : 4 ^ (a.2 + 6 - i) = 4 * qStep := by
        have : a.2 + 6 - i = (a.2 + 6 - 1 - i) + 1 := by omega
        rw [this, pow_succ, mul_comm]
      have hqNext : 4 ^ (a.2 + 6 - (i + 1)) = qStep := by congr 1; omega
      set sRound := (Rat.divInt (h2Int - h1Int) ((2 : ℤ) ^ (2 * (a.2 + 6 - i) - 1))).floor
      set sClamped := max st.2.1 (min st.2.2 sRound)
      have hcl_lo : st.2.1 ≤ sClamped := le_max_left _ _
      have hcl_hi : sClamped ≤ st.2.2 := max_le hLR (min_le_left _ _)
      split_ifs
      · dsimp only
        exact ⟨rfl, by rw [hqNext]; rw [hq4] at ha; omega, hL, hcl_lo, hcl_hi.trans hR⟩
      · dsimp only
        exact ⟨rfl, by rw [hqNext]; rw [hq4] at ha; omega, hL.trans hcl_lo, hcl_hi, hR⟩)
    (size := fun a ↦ 12 * (encSecantIn a).length + 80)
    (hsize := PolyBounded.of_forall_le 92 1 fun a ↦ by simp; omega)
    (hbound := fun a i st hi ⟨h1, ha, hL, hLR, hR⟩ ↦ by
      have ha_pow : st.1.2 ≤ 2 ^ (2 * (a.2 + 6)) := by
        have h4 : 4 ^ (a.2 + 6) = 2 ^ (2 * (a.2 + 6)) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        exact (Nat.le_add_right _ _).trans (h4 ▸ ha)
      have ha_sz : st.1.2.size ≤ 2 * (a.2 + 6) + 1 := nat_size_le_of_le_two_pow ha_pow
      have hL_sz : st.2.1.natAbs.size ≤ a.2 + 6 :=
        nat_size_le_of_le_two_pow (by zify; rw [abs_le]; exact ⟨hL, hLR.trans hR⟩)
      have hR_sz : st.2.2.natAbs.size ≤ a.2 + 6 :=
        nat_size_le_of_le_two_pow (by zify; rw [abs_le]; exact ⟨hL.trans hLR, hR⟩)
      have hgL : a.2 ≤ (encSecantIn a).length := by
        have hle : (encUnary a.2).length ≤ (encSecantIn a).length :=
          length_le_encPair_right
            (encPair (encPair encCenteredWmemInput (encList encRat)) (encPair encUnary encUnary))
            encUnary a
        simpa only [encUnary_apply, List.length_replicate] using hle
      dsimp only [encSecantState]
      simp only [length_encPair, encUnary_apply, List.length_replicate, encNat_apply,
        Nat.size_eq_bits_len, length_encIntBin, h1]
      omega)
  have hproj : ComputableInPolyTime (fun fin : SecantState ↦ (fin.1.2, fin.2.1))
      encSecantState (encPair encNat encIntBin) :=
    (ComputableInPolyTime.fst (encPair encUnary encNat) (encPair encIntBin encIntBin)).snd'.prod
      (ComputableInPolyTime.snd (encPair encUnary encNat) (encPair encIntBin encIntBin)).fst'
  refine ⟨?_, fun a res hres ↦ ?_⟩
  · refine (hloop.1.map hproj).congr fun a State oracle s ↦ ?_
    simp only [secantSearchComp, OracleComp.interpret_map, OracleComp.interpret_iterate]
  · simp only [secantSearchComp, OracleComp.interpret_map, OracleComp.interpret_iterate,
      OracleComp.mem_supportWith_map_iff] at hres
    obtain ⟨fin, hfin, rfl⟩ := hres
    obtain ⟨_, ha, hL, hLR, hR⟩ := hloop.2 a fin hfin
    rw [Nat.sub_self, pow_zero] at ha
    exact ⟨by omega, by zify; rw [abs_le]; exact ⟨hL, hLR.trans hR⟩⟩

/-! ### Stage 3 Oracle Program: Coordinate-by-Coordinate Inexact LMO (`coordLmoComp`) -/

private abbrev CoordLmoIn : Type := (CenteredWmemInput × List ℚ) × ℕ

private def encCoordLmoIn : CoordLmoIn ↪ List Bool :=
  encPair (encPair encCenteredWmemInput (encList encRat)) encUnary

private def encCoordLmoState : CoordLmoState ↪ List Bool :=
  encPair (encPair encUnary (encList encRat)) (encList encIntBin)

/-- One oracle step of coordinate-by-coordinate LMO. -/
@[expose] def coordLmoStepComp (inp : CenteredWmemInput) (g : ℕ) (st : CoordLmoState) :
    WordQueryComp Unit CoordLmoState := do
  let r := st.1.1
  let cCur := st.1.2
  let P_r := coordExp g r
  let K_bs := g + 6
  let res ← secantSearchComp inp cCur r P_r g
  let t_r : ℚ := Rat.divInt ((2 * res.1 + 1 : ℕ) : ℤ) ((2 : ℤ) ^ (P_r + 2 * K_bs + 1))
  pure ((r + 1, addAt cCur r t_r), res.2 :: st.2)

/-- Oracle program computing `coordLmoLoop` against a `WVAL` language oracle. -/
@[expose] def coordLmoComp (inp : CenteredWmemInput) (c : List ℚ) (g : ℕ) :
    WordQueryComp Unit (List ℤ) :=
  (fun st : CoordLmoState ↦ st.2.reverse) <$>
    OracleComp.iterate c.length (coordLmoStepComp inp g) ((0, c), [])

@[simp]
theorem interpret_id_coordLmoComp (A : Set (List Bool))
    (inp : CenteredWmemInput) (c : List ℚ) (g : ℕ) :
    OracleComp.interpret (m := Id) (languageOracle A) (coordLmoComp inp c g) =
      coordLmoLoop (fun w ↦ @decide (encWvalQuery w ∈ A) (Classical.propDecidable _)) inp c g := by
  rw [coordLmoLoop_eq_iterate]
  dsimp only [coordLmoComp]
  have hstep : ∀ st : CoordLmoState,
      OracleComp.interpret (m := Id) (languageOracle A) (coordLmoStepComp inp g st) =
      coordLmoStep (fun w ↦ @decide (encWvalQuery w ∈ A) (Classical.propDecidable _)) inp g st :=
    fun st ↦ by
      rw [coordLmoStep_eq_cons]
      dsimp only [coordLmoStepComp]
      simp only [OracleComp.interpret_bind, OracleComp.interpret_pure,
        interpret_id_secantSearchComp]
      rfl
  rw [OracleComp.interpret_map]
  exact congrArg (fun st : CoordLmoState ↦ st.2.reverse)
    (interpret_id_iterate_eq A _ _ hstep _ _)

private def coordLmoUpdateOf (q : CoordLmoIn × CoordLmoState) (res : ℕ × ℤ) : CoordLmoState :=
  let r := q.2.1.1
  let cCur := q.2.1.2
  let P_r := coordExp q.1.2 r
  let K_bs := q.1.2 + 6
  let t_r : ℚ := Rat.divInt ((2 * res.1 + 1 : ℕ) : ℤ) ((2 : ℤ) ^ (P_r + 2 * K_bs + 1))
  ((r + 1, addAt cCur r t_r), res.2 :: q.2.2)

private theorem isOraclePPTOn_coordLmoStepComp :
    IsOraclePPTOn (encPair encCoordLmoIn encCoordLmoState) encCoordLmoState
      (fun q ↦ OracleComp.interpret ProbOracleComp.query (coordLmoStepComp q.1.1.1 q.1.2 q.2)) := by
  have hpa := ComputableInPolyTime.fst encCoordLmoIn encCoordLmoState
  have hst := ComputableInPolyTime.snd encCoordLmoIn encCoordLmoState
  have hinp := hpa.fst'.fst'
  have hg := hpa.snd'
  have hr := hst.fst'.fst'
  have hcCur := hst.fst'.snd'
  have hPr := computableInPolyTime_coordExp.comp (hg.prod hr)
  have harg : ComputableInPolyTime
      (fun q : CoordLmoIn × CoordLmoState ↦
        (((q.1.1.1, q.2.1.2), (q.2.1.1, coordExp q.1.2 q.2.1.1)), q.1.2))
      (encPair encCoordLmoIn encCoordLmoState) encSecantIn :=
    (((hinp.prod hcCur).prod (hr.prod hPr)).prod hg).of_enc_eq fun q ↦
      congrArg encSecantIn (by dsimp only [Function.comp_def])
  have hcall := isOraclePPTOn_secantSearchComp_and_support.1.preprocess harg
  have hpost : ComputableInPolyTime
      (fun p : (CoordLmoIn × CoordLmoState) × (ℕ × ℤ) ↦ coordLmoUpdateOf p.1 p.2)
      (encPair (encPair encCoordLmoIn encCoordLmoState) (encPair encNat encIntBin))
      encCoordLmoState := by
    have hp0 := ComputableInPolyTime.fst (encPair encCoordLmoIn encCoordLmoState)
      (encPair encNat encIntBin)
    have hres := ComputableInPolyTime.snd (encPair encCoordLmoIn encCoordLmoState)
      (encPair encNat encIntBin)
    have hg' := hg.comp hp0
    have hr' := hr.comp hp0
    have hcCur' := hcCur.comp hp0
    have hsRev' := hst.snd'.comp hp0
    have hPr' := hPr.comp hp0
    have hKbs' := ComputableInPolyTime.unary_add' hg' (ComputableInPolyTime.const 6)
    have hexp := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' hPr'
        (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hKbs')))
      (ComputableInPolyTime.const 1)
    have hnum := ComputableInPolyTime.intBin_natCast.comp
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hres.fst')
        (ComputableInPolyTime.const 1))
    have hden := ComputableInPolyTime.intBin_pow' (ComputableInPolyTime.const (2 : ℤ)) hexp
    have htr := ComputableInPolyTime.rat_divInt' hnum hden
    have hr1 := ComputableInPolyTime.unary_add' hr' (ComputableInPolyTime.const 1)
    have hcNext := computableInPolyTime_addAt.comp ((hcCur'.prod hr').prod htr)
    have hsNext := (ComputableInPolyTime.cons encIntBin).comp (hres.snd'.prod hsRev')
    exact ((hr1.prod hcNext).prod hsNext).of_enc_eq fun p ↦
      congrArg encCoordLmoState (by dsimp only [Function.comp_def, coordLmoUpdateOf])
  refine (IsOraclePPTOn.map_with (f := coordLmoUpdateOf) hcall hpost).congr
    fun q State oracle s ↦ ?_
  simp only [coordLmoStepComp, bind_pure_comp, OracleComp.interpret_map]
  rfl

private theorem isOraclePPTOn_coordLmoComp_and_support :
    IsOraclePPTOn encCoordLmoIn (encList encIntBin)
      (fun a ↦ OracleComp.interpret ProbOracleComp.query (coordLmoComp a.1.1 a.1.2 a.2)) ∧
    ∀ a : CoordLmoIn, ∀ sInt ∈ OracleComp.support
      (OracleComp.interpret ProbOracleComp.query (coordLmoComp a.1.1 a.1.2 a.2)),
      sInt.length = a.1.2.length ∧ ∀ z ∈ sInt, z.natAbs ≤ 2 ^ (a.2 + 5) := by
  have ha1 := ComputableInPolyTime.fst (encPair encCenteredWmemInput (encList encRat)) encUnary
  have hcount : ComputableInPolyTime (fun a : CoordLmoIn ↦ a.1.2.length) encCoordLmoIn encUnary :=
    (ComputableInPolyTime.length_list encRat).comp ha1.snd'
  have hinit : ComputableInPolyTime (fun a : CoordLmoIn ↦ (((0, a.1.2), []) : CoordLmoState))
      encCoordLmoIn encCoordLmoState :=
    ((ComputableInPolyTime.const 0).prod ha1.snd').prod (ComputableInPolyTime.const [])
  let coordRatCap (a : CoordLmoIn) : ℕ :=
    3 * ((encList encRat a.1.2).length + coordExp a.2 a.1.2.length + 6 * (a.2 + 6) + 12)
  have hloop := IsOraclePPTOn.iterateWith_spec
    (input := encCoordLmoIn) (stateEncoding := encCoordLmoState)
    (count := fun a ↦ a.1.2.length)
    (initial := fun a ↦ ((0, a.1.2), []))
    (step := fun a st ↦ OracleComp.interpret ProbOracleComp.query
      (coordLmoStepComp a.1.1 a.2 st))
    hcount hinit isOraclePPTOn_coordLmoStepComp
    (invariant := fun a i st ↦
      st.1.1 = i ∧ st.1.2.length = a.1.2.length ∧ st.2.length = i ∧
        (∀ z ∈ st.2, z.natAbs ≤ 2 ^ (a.2 + 5)) ∧
        (∀ k (hk : k < st.1.2.length),
          if k < i then (encRat (st.1.2[k]'hk)).length ≤ coordRatCap a
          else st.1.2[k]'hk = a.1.2.getD k 0))
    (hbase := fun a ↦ by
      refine ⟨rfl, rfl, rfl, (fun _ h ↦ by cases h), fun k hk ↦ ?_⟩
      simp only [Nat.not_lt_zero, ↓reduceIte, List.getD_eq_getElem _ _ hk])
    (hpreserve := fun a i st hi ⟨h1, hlen, hsLen, hsAbs, hcoords⟩ next hnext ↦ by
      simp only [coordLmoStepComp, OracleComp.interpret_bind, OracleComp.interpret_pure,
        OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
        Set.mem_singleton_iff] at hnext
      obtain ⟨res, hres, rfl⟩ := hnext
      rw [h1] at hres ⊢
      have hres_bd := isOraclePPTOn_secantSearchComp_and_support.2
        (((a.1.1, st.1.2), (i, coordExp a.2 i)), a.2) res hres
      set K_bs := a.2 + 6
      set t_r : ℚ := Rat.divInt ((2 * res.1 + 1 : ℕ) : ℤ)
        ((2 : ℤ) ^ (coordExp a.2 i + 2 * K_bs + 1))
      refine ⟨rfl, by rw [length_addAt, hlen], by simp [hsLen], fun z hz ↦ ?_, fun k hk ↦ ?_⟩
      · rcases List.mem_cons.mp hz with rfl | hmem
        · exact hres_bd.2
        · exact hsAbs z hmem
      · have hk_old : k < st.1.2.length := by simpa [length_addAt] using hk
        have hget : (addAt st.1.2 i t_r)[k]'hk =
            if k = i then st.1.2[k]'hk_old + t_r else st.1.2[k]'hk_old := by
          have := getD_addAt hk_old (r := i) t_r
          rwa [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk_old] at this
        rw [hget]
        by_cases hki : k = i
        · subst hki
          simp only [Nat.lt_succ_self, ↓reduceIte]
          have hcur_eq : st.1.2[k]'hk_old = a.1.2.getD k 0 := by
            have := hcoords k hk_old
            simpa using this
          rw [hcur_eq]
          have hq_mem : a.1.2.getD k 0 ∈ a.1.2 := by
            rw [List.getD_eq_getElem _ _ (hlen ▸ hk_old)]
            exact List.getElem_mem _
          have hq_len : (encRat (a.1.2.getD k 0)).length ≤ (encList encRat a.1.2).length :=
            SizedListEncoding.length_elem_le (encA := encRat) (encL := encList encRat) a.1.2 _
              hq_mem
          have hnum_le : 2 * res.1 + 1 ≤ 2 ^ (2 * K_bs + 1) := by
            have h4 : 4 ^ K_bs = 2 ^ (2 * K_bs) := by
              rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
            have := hres_bd.1
            rw [h4] at this
            rw [pow_succ]; omega
          have hnum_sz : (2 * res.1 + 1).size ≤ 2 * K_bs + 2 :=
            nat_size_le_of_le_two_pow hnum_le
          have hden_sz : ((2 : ℤ) ^ (coordExp a.2 k + 2 * K_bs + 1)).natAbs.size ≤
              coordExp a.2 a.1.2.length + 2 * K_bs + 2 := by
            rw [Int.natAbs_pow]
            refine nat_size_le_of_le_two_pow ?_
            have hle : coordExp a.2 k ≤ coordExp a.2 a.1.2.length :=
              coordExp_mono le_rfl (by omega)
            exact Nat.pow_le_pow_right (by norm_num) (by omega)
          have htr_len : (encRat t_r).length ≤
              coordExp a.2 a.1.2.length + 6 * K_bs + 12 := by
            have hdiv := length_encRat_divInt_le ((2 * res.1 + 1 : ℕ) : ℤ)
              ((2 : ℤ) ^ (coordExp a.2 k + 2 * K_bs + 1))
            rw [length_encIntBin, length_encIntBin, Int.natAbs_natCast] at hdiv
            dsimp only [t_r]
            omega
          have hadd := length_encRat_add_le (a.1.2.getD k 0) t_r
          dsimp only [coordRatCap, K_bs] at htr_len ⊢
          omega
        · simp only [hki, ↓reduceIte]
          have hiff : k < i + 1 ↔ k < i := by omega
          by_cases hlt : k < i
          · simp only [hiff.mpr hlt, ↓reduceIte]
            have := hcoords k hk_old
            simp only [hlt, ↓reduceIte] at this
            exact this
          · simp only [mt hiff.mp hlt, ↓reduceIte]
            have := hcoords k hk_old
            simp only [hlt, ↓reduceIte] at this
            exact this)
    (size := fun a ↦ 800 * ((encCoordLmoIn a).length + 1) ^ 3)
    (hsize := PolyBounded.of_forall_le 800 3 fun _ ↦ le_rfl)
    (hbound := fun a i st hi ⟨h1, hlen, hsLen, hsAbs, hcoords⟩ ↦ by
      set L := (encCoordLmoIn a).length
      have hcL : (encList encRat a.1.2).length ≤ L :=
        (length_le_encPair_right _ _ _).trans (length_le_encPair_left _ _ _)
      have hmL : a.1.2.length ≤ L :=
        (SizedListEncoding.length_le (encA := encRat) (encL := encList encRat) a.1.2).trans hcL
      have hgL : a.2 ≤ L := by
        have hle : (encUnary a.2).length ≤ L :=
          length_le_encPair_right (encPair encCenteredWmemInput (encList encRat)) encUnary a
        simpa only [encUnary_apply, List.length_replicate] using hle
      have hcoord_all : ∀ q ∈ st.1.2, (encRat q).length ≤ coordRatCap a := by
        intro q hq
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
        have hc := hcoords k hk
        by_cases hlt : k < i
        · simpa [hlt] using hc
        · simp only [hlt, ↓reduceIte] at hc
          rw [hc, List.getD_eq_getElem _ _ (hlen ▸ hk)]
          have hle := SizedListEncoding.length_elem_le (encA := encRat) (encL := encList encRat)
            a.1.2 a.1.2[k] (List.getElem_mem (hlen ▸ hk))
          dsimp only [coordRatCap]; omega
      have hlistRat : (encList encRat st.1.2).length ≤
          a.1.2.length * (2 * coordRatCap a + 1) := by
        have := length_encList_le encRat st.1.2 hcoord_all
        rwa [hlen] at this
      have hlistInt : (encList encIntBin st.2).length ≤
          a.1.2.length * (2 * (a.2 + 7) + 1) := by
        have h1' : ∀ z ∈ st.2, (encIntBin z).length ≤ a.2 + 7 := fun z hz ↦ by
          rw [length_encIntBin]
          have := nat_size_le_of_le_two_pow (hsAbs z hz)
          omega
        exact (length_encList_le encIntBin st.2 h1').trans
          (Nat.mul_le_mul_right _ (by omega))
      have hcoordExp_le : coordExp a.2 a.1.2.length ≤ L + 2 + L * (3 * L + 16) := by
        rw [coordExp_eq_formula]
        have hm1 : a.1.2.length * (3 * a.2 + 16) ≤ L * (3 * L + 16) :=
          Nat.mul_le_mul hmL (by omega)
        omega
      have hcap_le : coordRatCap a ≤ 9 * L * L + 72 * L + 150 := by
        dsimp only [coordRatCap]; nlinarith
      have hlistRat_L : (encList encRat st.1.2).length ≤
          L * (2 * (9 * L * L + 72 * L + 150) + 1) :=
        hlistRat.trans (Nat.mul_le_mul hmL (by omega))
      have hlistInt_L : (encList encIntBin st.2).length ≤ L * (2 * (L + 7) + 1) :=
        hlistInt.trans (Nat.mul_le_mul hmL (by omega))
      dsimp only [encCoordLmoState]
      rw [length_encPair, length_encPair, encUnary_apply, List.length_replicate, h1]
      nlinarith)
  have hpost : ComputableInPolyTime (fun st : CoordLmoState ↦ st.2.reverse)
      encCoordLmoState (encList encIntBin) :=
    (ComputableInPolyTime.listReverse encIntBin).comp
      (ComputableInPolyTime.snd (encPair encUnary (encList encRat)) (encList encIntBin))
  refine ⟨?_, fun a sInt hs ↦ ?_⟩
  · refine (hloop.1.map hpost).congr fun a State oracle s ↦ ?_
    simp only [coordLmoComp, OracleComp.interpret_map, OracleComp.interpret_iterate]
  · simp only [coordLmoComp, OracleComp.interpret_map, OracleComp.interpret_iterate,
      OracleComp.mem_supportWith_map_iff] at hs
    obtain ⟨fin, hfin, rfl⟩ := hs
    obtain ⟨_, _, hsLen, hsAbs, _⟩ := hloop.2 a fin hfin
    exact ⟨by rw [List.length_reverse, hsLen], fun z hz ↦ hsAbs z (List.mem_reverse.mp hz)⟩

/-! ### Stage 4 Oracle Program: Inexact Frank–Wolfe Weak Membership (`centeredWmemPolyPrecComp`) -/

private abbrev FwIn : Type := (CenteredWmemInput × List ℚ) × (ℕ × ℕ)

private def encFwIn : FwIn ↪ List Bool :=
  encPair (encPair encCenteredWmemInput (encList encRat)) (encPair encUnary encUnary)

private def encFwState : ℕ × List ℤ ↪ List Bool :=
  encPair encUnary (encList encIntBin)

/-- One oracle step of inexact Frank–Wolfe. -/
@[expose] def frankWolfeStepComp (inp : CenteredWmemInput) (y1 : List ℚ) (g : ℕ)
    (st : ℕ × List ℤ) : WordQueryComp Unit (ℕ × List ℤ) := do
  let t := st.1
  let xList := fwIterateList g t st.2
  let cList := (y1.zip xList).map fun p ↦ p.1 - p.2
  let sInt ← coordLmoComp inp cList g
  let w : ℤ := ((t + 1 : ℕ) : ℤ)
  let S' := (st.2.zip sInt).map fun p ↦ p.1 + w * p.2
  pure (t + 1, S')

/-- Oracle program executing `T` iterations of inexact Frank–Wolfe. -/
@[expose] def frankWolfeComp (inp : CenteredWmemInput) (y1 : List ℚ) (g T : ℕ) :
    WordQueryComp Unit (ℕ × List ℤ) :=
  OracleComp.iterate T (frankWolfeStepComp inp y1 g) (0, List.replicate inp.center.length 0)

/-- Full polynomial-precision oracle program deciding centered weak membership (`WMEM`) from a
weak-validity (`WVAL`) language oracle given `(inp, invRelTol)`. -/
@[expose] def centeredWmemPolyPrecComp (p : CenteredWmemInput × ℕ) : WordQueryComp Unit Bool :=
  let inp := p.1
  let invRelTol := p.2
  if inp.center.isEmpty then pure true
  else
    let m := inp.center.length
    let D := if decide (invRelTol = 0) then 1 else invRelTol
    let g := fwPrecExp m D
    let T := fwSteps D
    let y1 := normalizedPoint inp
    (fun fin : ℕ × List ℤ ↦
      let xFin := fwIterateList g T fin.2
      let diff := (xFin.zip y1).map fun q ↦ q.1 - q.2
      let normSq := sumRatList (diff.map fun q ↦ q * q)
      let δ1 := inp.tol / inp.R
      decide (normSq ≤ δ1 * δ1 / 2)) <$> frankWolfeComp inp y1 g T

@[simp]
theorem centeredWmemPolyPrecComp_empty (inp : CenteredWmemInput) (invRelTol : ℕ)
    (h : inp.center.isEmpty = true) :
    centeredWmemPolyPrecComp (inp, invRelTol) = pure true := by
  simp [centeredWmemPolyPrecComp, h]

@[simp]
theorem interpret_id_centeredWmemPolyPrecComp (A : Set (List Bool))
    (inp : CenteredWmemInput) (invRelTol : ℕ) :
    OracleComp.interpret (m := Id) (languageOracle A)
        (centeredWmemPolyPrecComp (inp, invRelTol)) =
      frankWolfeWmem (fun w ↦ @decide (encWvalQuery w ∈ A) (Classical.propDecidable _))
        inp invRelTol := by
  by_cases hemp : inp.center.isEmpty = true
  · rw [centeredWmemPolyPrecComp_empty _ _ hemp, frankWolfeWmem_empty _ _ _ hemp,
      OracleComp.interpret_pure]
    rfl
  · have hemp_f : inp.center.isEmpty = false := Bool.eq_false_iff.mpr hemp
    rw [frankWolfeWmem_nonempty _ _ _ hemp_f]
    dsimp only [centeredWmemPolyPrecComp]
    simp only [hemp_f, Bool.false_eq_true, ↓reduceIte]
    set D := if decide (invRelTol = 0) then 1 else invRelTol
    set g := fwPrecExp inp.center.length D
    set T := fwSteps D
    set y1 := normalizedPoint inp
    have hstep : ∀ st : ℕ × List ℤ,
        OracleComp.interpret (m := Id) (languageOracle A) (frankWolfeStepComp inp y1 g st) =
        frankWolfeStep (fun w ↦ @decide (encWvalQuery w ∈ A) (Classical.propDecidable _))
          inp y1 g st := fun st ↦ by
      rw [frankWolfeStep_eq_pair]
      dsimp only [frankWolfeStepComp]
      simp only [OracleComp.interpret_bind, OracleComp.interpret_pure, interpret_id_coordLmoComp]
      rfl
    rw [OracleComp.interpret_map]
    exact congrArg _ (interpret_id_iterate_eq A _ _ hstep T _)

private def frankWolfeUpdateOf (q : FwIn × (ℕ × List ℤ)) (sInt : List ℤ) : ℕ × List ℤ :=
  let t := q.2.1
  let w : ℤ := ((t + 1 : ℕ) : ℤ)
  (t + 1, (q.2.2.zip sInt).map fun r ↦ r.1 + w * r.2)

private def frankWolfeArgOf (q : FwIn × (ℕ × List ℤ)) : CoordLmoIn :=
  let xList := fwIterateList q.1.2.1 q.2.1 q.2.2
  let cList := (q.1.1.2.zip xList).map fun p ↦ p.1 - p.2
  ((q.1.1.1, cList), q.1.2.1)

private theorem isOraclePPTOn_frankWolfeStepComp :
    IsOraclePPTOn (encPair encFwIn encFwState) encFwState
      (fun q ↦ OracleComp.interpret ProbOracleComp.query
        (frankWolfeStepComp q.1.1.1 q.1.1.2 q.1.2.1 q.2)) := by
  have hpa := ComputableInPolyTime.fst encFwIn encFwState
  have hst := ComputableInPolyTime.snd encFwIn encFwState
  have hinp := hpa.fst'.fst'
  have hy1 := hpa.fst'.snd'
  have hg := hpa.snd'.fst'
  have ht := hst.fst'
  have hS := hst.snd'
  have hxList := computableInPolyTime_fwIterateList.comp ((hg.prod ht).prod hS)
  have hsubMap : ComputableInPolyTime (fun l : List (ℚ × ℚ) ↦ l.map fun p ↦ p.1 - p.2)
      (encList (encPair encRat encRat)) (encList encRat) :=
    ComputableInPolyTime.mapWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.rat_sub.comp
        (ComputableInPolyTime.snd (encList (encPair encRat encRat)) (encPair encRat encRat)))
  have hcList := hsubMap.comp ((ComputableInPolyTime.zip encRat encRat).comp (hy1.prod hxList))
  have harg : ComputableInPolyTime frankWolfeArgOf (encPair encFwIn encFwState) encCoordLmoIn :=
    ((hinp.prod hcList).prod hg).of_enc_eq fun q ↦
      congrArg encCoordLmoIn (by dsimp only [Function.comp_def, frankWolfeArgOf])
  have hcall := isOraclePPTOn_coordLmoComp_and_support.1.preprocess harg
  have hpost : ComputableInPolyTime
      (fun p : (FwIn × (ℕ × List ℤ)) × List ℤ ↦ frankWolfeUpdateOf p.1 p.2)
      (encPair (encPair encFwIn encFwState) (encList encIntBin)) encFwState := by
    let encP := encPair (encPair encFwIn encFwState) (encList encIntBin)
    have hp0 := ComputableInPolyTime.fst (encPair encFwIn encFwState) (encList encIntBin)
    have hsInt := ComputableInPolyTime.snd (encPair encFwIn encFwState) (encList encIntBin)
    have ht' := ht.comp hp0
    have hS' := hS.comp hp0
    have ht1 := ComputableInPolyTime.unary_add' ht' (ComputableInPolyTime.const 1)
    have hzip := (ComputableInPolyTime.zip encIntBin encIntBin).comp (hS'.prod hsInt)
    have hSnext : ComputableInPolyTime
        (fun p : (FwIn × (ℕ × List ℤ)) × List ℤ ↦
          (p.1.2.2.zip p.2).map fun q ↦ q.1 + ((p.1.2.1 + 1 : ℕ) : ℤ) * q.2)
        encP (encList encIntBin) := by
      refine ComputableInPolyTime.mapWithInput hzip ?_
      have hw := ComputableInPolyTime.intBin_natCast_unary.comp
        (ht1.comp (ComputableInPolyTime.fst encP (encPair encIntBin encIntBin)))
      have hq := ComputableInPolyTime.snd encP (encPair encIntBin encIntBin)
      exact ComputableInPolyTime.intBin_add' hq.fst'
        (ComputableInPolyTime.intBin_mul' hw hq.snd')
    exact (ht1.prod hSnext).of_enc_eq fun p ↦
      congrArg encFwState (by dsimp only [Function.comp_def, frankWolfeUpdateOf])
  refine (IsOraclePPTOn.map_with (f := frankWolfeUpdateOf) hcall hpost).congr
    fun q State oracle s ↦ ?_
  simp only [frankWolfeStepComp, frankWolfeArgOf, bind_pure_comp, OracleComp.interpret_map]
  rfl

private theorem isOraclePPTOn_frankWolfeComp :
    IsOraclePPTOn encFwIn encFwState
      (fun a ↦ OracleComp.interpret ProbOracleComp.query
        (frankWolfeComp a.1.1 a.1.2 a.2.1 a.2.2)) := by
  have ha1 := ComputableInPolyTime.fst (encPair encCenteredWmemInput (encList encRat))
    (encPair encUnary encUnary)
  have ha2 := ComputableInPolyTime.snd (encPair encCenteredWmemInput (encList encRat))
    (encPair encUnary encUnary)
  have hcount : ComputableInPolyTime (fun a : FwIn ↦ a.2.2) encFwIn encUnary := ha2.snd'
  have hinit : ComputableInPolyTime
      (fun a : FwIn ↦ (0, List.replicate a.1.1.center.length (0 : ℤ)))
      encFwIn encFwState := by
    have hm := (ComputableInPolyTime.length_list encRat).comp
      (encCenteredWmemInput_center_polyTime ha1.fst')
    exact (ComputableInPolyTime.const 0).prod
      (ComputableInPolyTime.replicate hm (ComputableInPolyTime.const (0 : ℤ)))
  have hloop := IsOraclePPTOn.iterateWith_spec
    (input := encFwIn) (stateEncoding := encFwState)
    (count := fun a ↦ a.2.2)
    (initial := fun a ↦ (0, List.replicate a.1.1.center.length (0 : ℤ)))
    (step := fun a st ↦ OracleComp.interpret ProbOracleComp.query
      (frankWolfeStepComp a.1.1 a.1.2 a.2.1 st))
    hcount hinit isOraclePPTOn_frankWolfeStepComp
    (invariant := fun a i st ↦
      st.1 = i ∧ st.2.length ≤ a.1.1.center.length ∧
        ∀ z ∈ st.2, z.natAbs ≤ i * (i + 1) * 2 ^ (a.2.1 + 4))
    (hbase := fun a ↦ by
      refine ⟨rfl, by simp, fun z hz ↦ ?_⟩
      simp [List.eq_of_mem_replicate hz])
    (hpreserve := fun a i st hi ⟨h1, hlen, habs⟩ next hnext ↦ by
      simp only [frankWolfeStepComp, OracleComp.interpret_bind, OracleComp.interpret_pure,
        OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
        Set.mem_singleton_iff] at hnext
      obtain ⟨sInt, hsInt, rfl⟩ := hnext
      rw [h1] at hsInt ⊢
      let cList := (a.1.2.zip (fwIterateList a.2.1 i st.2)).map fun p ↦ p.1 - p.2
      have hs_bd := (isOraclePPTOn_coordLmoComp_and_support.2 ((a.1.1, cList), a.2.1) sInt hsInt).2
      refine ⟨rfl, by simp; omega, fun z hz ↦ ?_⟩
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := List.mem_map.mp hz
      have hu := habs u (List.of_mem_zip huv).1
      have hv := hs_bd v (List.of_mem_zip huv).2
      have htri : (u + ((i + 1 : ℕ) : ℤ) * v).natAbs ≤ u.natAbs + (i + 1) * v.natAbs := by
        calc (u + ((i + 1 : ℕ) : ℤ) * v).natAbs
            ≤ u.natAbs + (((i + 1 : ℕ) : ℤ) * v).natAbs := Int.natAbs_add_le _ _
          _ = u.natAbs + (i + 1) * v.natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
      have h2eq : 2 ^ (a.2.1 + 5) = 2 * 2 ^ (a.2.1 + 4) := by rw [pow_succ, mul_comm]
      have hmul_v : (i + 1) * v.natAbs ≤ (i + 1) * (2 * 2 ^ (a.2.1 + 4)) :=
        Nat.mul_le_mul_left _ (h2eq ▸ hv)
      have hsum_eq : i * (i + 1) * 2 ^ (a.2.1 + 4) + (i + 1) * (2 * 2 ^ (a.2.1 + 4)) =
          (i + 1) * (i + 2) * 2 ^ (a.2.1 + 4) := by ring
      exact htri.trans ((Nat.add_le_add hu hmul_v).trans hsum_eq.le))
    (size := fun a ↦ 20 * ((encFwIn a).length + 1) ^ 2)
    (hsize := PolyBounded.of_forall_le 20 2 fun _ ↦ le_rfl)
    (hbound := fun a i st hi ⟨h1, hlen, habs⟩ ↦ by
      set L := (encFwIn a).length
      have hmL : a.1.1.center.length ≤ L :=
        (SizedListEncoding.length_le (encA := encRat) (encL := encList encRat) a.1.1.center).trans
          ((encCenteredWmemInput_center_length_le a.1.1).trans
            ((length_le_encPair_left _ _ _).trans (length_le_encPair_left _ _ _)))
      have hgL : a.2.1 ≤ L := by
        have hle : (encUnary a.2.1).length ≤ L :=
          (length_le_encPair_left encUnary encUnary a.2).trans
            (length_le_encPair_right (encPair encCenteredWmemInput (encList encRat))
              (encPair encUnary encUnary) a)
        simpa only [encUnary_apply, List.length_replicate] using hle
      have hTL : a.2.2 ≤ L := by
        have hle : (encUnary a.2.2).length ≤ L :=
          (length_le_encPair_right encUnary encUnary a.2).trans
            (length_le_encPair_right (encPair encCenteredWmemInput (encList encRat))
              (encPair encUnary encUnary) a)
        simpa only [encUnary_apply, List.length_replicate] using hle
      have hz_len : ∀ z ∈ st.2, (encIntBin z).length ≤ 2 * a.2.2 + a.2.1 + 8 := fun z hz ↦ by
        rw [length_encIntBin]
        have h1' := habs z hz
        have hsz1 : (i * (i + 1) * 2 ^ (a.2.1 + 4)).size ≤
            (i * (i + 1)).size + (2 ^ (a.2.1 + 4)).size := Nat.size_mul_le _ _
        have hsz2 : (i * (i + 1)).size ≤ i.size + (i + 1).size := Nat.size_mul_le _ _
        have hsz3 : i.size ≤ i := Nat.size_le_self i
        have hsz4 : (i + 1).size ≤ i + 1 := Nat.size_le_self (i + 1)
        have hsz5 : (2 ^ (a.2.1 + 4)).size ≤ a.2.1 + 5 := nat_size_le_of_le_two_pow le_rfl
        have hsz_z := Nat.size_le_size h1'
        omega
      have hlist := length_encList_le encIntBin st.2 hz_len
      dsimp only [encFwState]
      rw [length_encPair, encUnary_apply, List.length_replicate, h1]
      have hmul : st.2.length * (2 * (2 * a.2.2 + a.2.1 + 8) + 1) ≤ L * (6 * L + 17) :=
        Nat.mul_le_mul (hlen.trans hmL) (by omega)
      nlinarith)
  refine hloop.1.congr fun a State oracle s ↦ ?_
  simp only [frankWolfeComp, OracleComp.interpret_iterate]

private def fwFinalDecide (p : CenteredWmemInput × ℕ) (fin : ℕ × List ℤ) : Bool :=
  let m := p.1.center.length
  let D := if decide (p.2 = 0) then 1 else p.2
  let g := fwPrecExp m D
  let T := fwSteps D
  let y1 := normalizedPoint p.1
  let xFin := fwIterateList g T fin.2
  let diff := (xFin.zip y1).map fun r ↦ r.1 - r.2
  let normSq := sumRatList (diff.map fun r ↦ r * r)
  let δ1 := p.1.tol / p.1.R
  decide (normSq ≤ δ1 * δ1 / 2)

/-- **Unconditional polynomial-precision `WVAL` → `WMEM` reduction**: `centeredWmemPolyPrecComp`
is a certified strict oracle-PPT word-query program (`IsOraclePPTOn`) that returns a valid
weak-membership reply `ValidWmemReply K inp.point inp.tol` against every valid `WVAL` oracle
whenever `R / δ ≤ invRelTol`. -/
theorem centeredWmem_polyPrecision_oraclePPT :
    IsOraclePPTOn (encPair encCenteredWmemInput encUnary) encBool
      (fun p ↦ OracleComp.interpret ProbOracleComp.query (centeredWmemPolyPrecComp p)) ∧
    ∀ (inp : CenteredWmemInput) (invRelTol : ℕ)
      (K : Set (EuclideanSpace ℝ (Fin inp.center.length))) (A : Set (List Bool)),
      inp.point.length = inp.center.length →
      0 < inp.tol →
      (inp.R : ℝ) / (inp.tol : ℝ) ≤ (invRelTol : ℝ) →
      IsWellBoundedCenteredBody K (ratListToEuclid inp.center.length inp.center)
        (inp.r : ℝ) (inp.R : ℝ) →
      IsWvalOracleFor inp.center.length K A →
      ValidWmemReply K inp.point inp.tol
        (OracleComp.interpret (m := Id) (languageOracle A)
          (centeredWmemPolyPrecComp (inp, invRelTol))) := by
  constructor
  · have hinp := ComputableInPolyTime.fst encCenteredWmemInput encUnary
    have hinv := ComputableInPolyTime.snd encCenteredWmemInput encUnary
    have hcond : ComputableInPolyTime
        (fun p : CenteredWmemInput × ℕ ↦ p.1.center.isEmpty)
        (encPair encCenteredWmemInput encUnary) encBool :=
      (ComputableInPolyTime.listIsEmpty' encRat).comp (encCenteredWmemInput_center_polyTime hinp)
    have hD_cond : ComputableInPolyTime
        (fun p : CenteredWmemInput × ℕ ↦ decide (p.2 = 0))
        (encPair encCenteredWmemInput encUnary) encBool :=
      (ComputableInPolyTime.unary_beq hinv (ComputableInPolyTime.const 0)).of_enc_eq fun p ↦
        congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
    have hD := hD_cond.ite' (ComputableInPolyTime.const 1) hinv
    have hm := (ComputableInPolyTime.length_list encRat).comp
      (encCenteredWmemInput_center_polyTime hinp)
    have hg := computableInPolyTime_fwPrecExp.comp (hm.prod hD)
    have hT := computableInPolyTime_fwSteps.comp hD
    have hy1 := computableInPolyTime_normalizedPoint.comp hinp
    have hfwArg : ComputableInPolyTime
        (fun p : CenteredWmemInput × ℕ ↦
          let D := if decide (p.2 = 0) then 1 else p.2
          ((p.1, normalizedPoint p.1), (fwPrecExp p.1.center.length D, fwSteps D)))
        (encPair encCenteredWmemInput encUnary) encFwIn :=
      ((hinp.prod hy1).prod (hg.prod hT)).of_enc_eq fun p ↦
        congrArg encFwIn (by dsimp only [Function.comp_def])
    have hfw := isOraclePPTOn_frankWolfeComp.preprocess hfwArg
    have hpost : ComputableInPolyTime
        (fun q : (CenteredWmemInput × ℕ) × (ℕ × List ℤ) ↦ fwFinalDecide q.1 q.2)
        (encPair (encPair encCenteredWmemInput encUnary) encFwState) encBool := by
      have hp0 := ComputableInPolyTime.fst (encPair encCenteredWmemInput encUnary) encFwState
      have hfin := ComputableInPolyTime.snd (encPair encCenteredWmemInput encUnary) encFwState
      have hxFin := computableInPolyTime_fwIterateList.comp
        (((hg.comp hp0).prod (hT.comp hp0)).prod hfin.snd')
      have hsubMap : ComputableInPolyTime (fun l : List (ℚ × ℚ) ↦ l.map fun r ↦ r.1 - r.2)
          (encList (encPair encRat encRat)) (encList encRat) :=
        ComputableInPolyTime.mapWithInput ComputableInPolyTime.id'
          (ComputableInPolyTime.rat_sub.comp
            (ComputableInPolyTime.snd (encList (encPair encRat encRat)) (encPair encRat encRat)))
      have hdiff := hsubMap.comp
        ((ComputableInPolyTime.zip encRat encRat).comp (hxFin.prod (hy1.comp hp0)))
      have hsqMap : ComputableInPolyTime (fun l : List ℚ ↦ l.map fun r ↦ r * r)
          (encList encRat) (encList encRat) :=
        ComputableInPolyTime.mapWithInput ComputableInPolyTime.id'
          (ComputableInPolyTime.rat_mul'
            (ComputableInPolyTime.snd (encList encRat) encRat)
            (ComputableInPolyTime.snd (encList encRat) encRat))
      have hnormSq := computableInPolyTime_sumRatList.comp (hsqMap.comp hdiff)
      have hδ1 := ComputableInPolyTime.rat_div'
        (encCenteredWmemInput_tol_polyTime (hinp.comp hp0))
        (encCenteredWmemInput_R_polyTime (hinp.comp hp0))
      have hrhs := ComputableInPolyTime.rat_div'
        (ComputableInPolyTime.rat_mul' hδ1 hδ1) (ComputableInPolyTime.const (2 : ℚ))
      exact (ComputableInPolyTime.rat_le' hnormSq hrhs).of_enc_eq fun q ↦
        congrArg encBool (by dsimp only [Function.comp_def, fwFinalDecide])
    have hbranch := IsOraclePPTOn.cond hcond
      (ComputableInPolyTime.const true).isOraclePPTOn
      (IsOraclePPTOn.map_with (f := fwFinalDecide) hfw hpost)
    refine hbranch.congr fun p State oracle s ↦ ?_
    dsimp only [centeredWmemPolyPrecComp, fwFinalDecide]
    by_cases hemp : p.1.center.isEmpty = true
    · simp only [hemp, ↓reduceIte, OracleComp.interpret_pure]
    · have hemp_f : p.1.center.isEmpty = false := Bool.eq_false_iff.mpr hemp
      simp only [hemp_f, Bool.false_eq_true, ↓reduceIte, OracleComp.interpret_map]
      rfl
  · intro inp invRelTol K A hlen htol hinv hbody hA
    rw [interpret_id_centeredWmemPolyPrecComp]
    exact frankWolfeWmem_valid hlen htol hinv hbody hA

/-- **Family-level polynomial-precision `WVAL` → `WMEM` reduction**: given any polynomial-time
construction `toInput : α → CenteredWmemInput` and unary polynomial-time bound
`invRelTol : α → ℕ` with `R / δ ≤ invRelTol`, there exists a single deterministic word-query
oracle program `prog : α → WordQueryComp Unit Bool` certified `IsOraclePPTOn encA encBool` that
returns a valid weak-membership reply against every valid `WVAL` oracle. -/
theorem exists_oraclePPT_centeredWmem_polyPrecision {α : Type} (encA : α ↪ List Bool)
    (toInput : α → CenteredWmemInput) (invRelTol : α → ℕ)
    (hto : ComputableInPolyTime toInput encA encCenteredWmemInput)
    (hinv : ComputableInPolyTime invRelTol encA encUnary) :
    ∃ prog : α → WordQueryComp Unit Bool,
      IsOraclePPTOn encA encBool
        (fun x ↦ OracleComp.interpret ProbOracleComp.query (prog x)) ∧
      ∀ (x : α) (K : Set (EuclideanSpace ℝ (Fin (toInput x).center.length)))
        (A : Set (List Bool)),
        (toInput x).point.length = (toInput x).center.length →
        0 < (toInput x).tol →
        ((toInput x).R : ℝ) / ((toInput x).tol : ℝ) ≤ (invRelTol x : ℝ) →
        IsWellBoundedCenteredBody K
          (ratListToEuclid (toInput x).center.length (toInput x).center)
          ((toInput x).r : ℝ) ((toInput x).R : ℝ) →
        IsWvalOracleFor (toInput x).center.length K A →
        ValidWmemReply K (toInput x).point (toInput x).tol
          (OracleComp.interpret (m := Id) (languageOracle A) (prog x)) :=
  ⟨fun x ↦ centeredWmemPolyPrecComp (toInput x, invRelTol x),
    centeredWmem_polyPrecision_oraclePPT.1.preprocess (hto.prod hinv),
    fun x K A hlen htol hinvR hbody hA ↦
      centeredWmem_polyPrecision_oraclePPT.2 (toInput x) (invRelTol x) K A
        hlen htol hinvR hbody hA⟩

end CslibFrontier.Complexity
