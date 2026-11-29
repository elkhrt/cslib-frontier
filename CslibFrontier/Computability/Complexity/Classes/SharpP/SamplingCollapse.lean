module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Operators
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.PH.SipserLautemann
public import CslibFrontier.Computability.Complexity.Classes.SharpP
public import CslibFrontier.Computability.Complexity.Classes.Toda.SharpSAT
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Probability.ApproximateCounting.Relative
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.PH.Collapse
import CslibFrontier.Computability.Complexity.Classes.PH.Oracle
import CslibFrontier.Computability.Complexity.Classes.PH.OracleNP
import CslibFrontier.Computability.Complexity.Classes.PH.Reduction
import CslibFrontier.Computability.Complexity.Classes.SharpP.ApproximateCounting
import CslibFrontier.Computability.Complexity.Classes.Toda
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import Mathlib.Tactic

/-!
# Relativized Sipser–Lautemann and Sampling-to-PH Collapse

This module establishes the relativized Sipser–Gács–Lautemann inclusion
`BP·P^{Σₖ} ⊆ Σₖ₊₂ ∩ Πₖ₊₂` (and in particular `BPP^{SAT} ⊆ Σ₃ ∩ Π₃`), padded Stockmeyer
approximate counting for polynomial-time samplers, and the Toda + Stockmeyer collapse: if any
`#P`-hard counting function admits a bounded-error polynomial-time algorithm with a `SAT` oracle,
then `PH = Σ₃ = Π₃` under every encoding.

## Main results

* `Cslib.Complexity.computableInPolyTimeWithOracle_map_range_bool`: mapping an oracle
  polynomial-time Boolean predicate over `List.range (n a)` stays oracle polynomial-time.
* `Cslib.Complexity.BPOp_PWithOracle_subset_SigmaP_succ_succ`: relativized
  Sipser–Lautemann, `BP·P^A ⊆ Σₖ₊₂ ∩ Πₖ₊₂` for every `A ∈ Σₖ`.
* `Cslib.Complexity.BPOp_PWithOracle_SAT_subset_SigmaP_three`: `BP·P^{SAT} ⊆ Σ₃ ∩ Π₃`.
* `Cslib.Complexity.PH_eq_SigmaP_three_of_sharpPHard_FBPP_SAT`: if a `#P`-hard function is
  computed with probability `≥ 2/3` by a polynomial-time `SAT`-oracle algorithm, then
  `PH = Σ₃ = Π₃`.
* `Cslib.Complexity.exists_approxCount_SAT_of_sampler`: Stockmeyer approximate counting for
  output frequencies of any polynomial-time sampler with arbitrarily small inverse-exponential
  failure probability.
-/

public section

namespace Cslib.Complexity

open Cslib Cslib.Complexity Cslib.Probability Finset Turing.MultiTapeTM

section RelativizedSipserLautemann

variable {α β : Type} {enc : α ↪ List Bool} {A : Set (List Bool)}

/-- Evaluating a polynomial-time oracle Boolean predicate `f (a, i)` across `i = 0, ..., n a - 1`
is computable in polynomial time relative to the same oracle `A`. -/
theorem computableInPolyTimeWithOracle_map_range_bool {n : α → ℕ} {f : α × ℕ → Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hf : ComputableInPolyTimeWithOracle A f (encPair enc encUnary) encBool) :
    ComputableInPolyTimeWithOracle A (fun a => (List.range (n a)).map fun i => f (a, i))
      enc encBits := by
  obtain ⟨prog, hprog, hfeq⟩ := hf
  let step : α → ℕ × List Bool → WordQueryComp Unit (ℕ × List Bool) :=
    fun a st => (fun b => (st.1 + 1, st.2 ++ [b])) <$> prog (a, st.1)
  let run : α → WordQueryComp Unit (List Bool) :=
    fun a => Prod.snd <$> OracleComp.iterate (n a) (step a) (0, [])
  refine ⟨run, ?_, fun a => ?_⟩
  · have hstep_ppt : IsOraclePPTOn (encPair enc (encPair encUnary encBits))
        (encPair encUnary encBits)
        (fun p : α × (ℕ × List Bool) =>
          OracleComp.interpret ProbOracleComp.query (step p.1 p.2)) := by
      have hpre : IsOraclePPTOn (encPair enc (encPair encUnary encBits)) encBool
          (fun p : α × (ℕ × List Bool) =>
            OracleComp.interpret ProbOracleComp.query (prog (p.1, p.2.1))) :=
        hprog.preprocess (by fun_prop)
      have hpost : ComputableInPolyTime
          (fun q : (α × (ℕ × List Bool)) × Bool => (q.1.2.1 + 1, q.1.2.2 ++ [q.2]))
          (encPair (encPair enc (encPair encUnary encBits)) encBool)
          (encPair encUnary encBits) := by
        refine (ComputableInPolyTime.unary_add' (by fun_prop) (by fun_prop)).prod ?_
        exact ComputableInPolyTime.bitsAppend (by fun_prop)
          (ComputableInPolyTime.of_eq (encIn := encBool) (encOut := encBits)
            (f := fun b : Bool => [b]) (fun _ => rfl) |>.comp (by fun_prop))
      simpa only [step, OracleComp.interpret_map] using hpre.map_with hpost
    have hgrowth : ∀ (a : α) (st : ℕ × List Bool),
        ∀ next ∈ OracleComp.support (OracleComp.interpret ProbOracleComp.query (step a st)),
          (encPair encUnary encBits next).length ≤
            (encPair encUnary encBits st).length + 3 := by
      intro a st next hnext
      simp only [step, OracleComp.interpret_map] at hnext
      obtain ⟨b, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      simp only [length_encPair, encUnary_apply, encBits_apply, List.length_replicate,
        List.length_append, List.length_singleton]
      omega
    have hinit : ComputableInPolyTime (fun _ : α => (0, ([] : List Bool))) enc
        (encPair encUnary encBits) := by fun_prop
    have hiter := IsOraclePPTOn.iterateWith_of_bounded_growth hn hinit hstep_ppt (.const 3) hgrowth
    have hrun_eq : (fun a => OracleComp.interpret ProbOracleComp.query (run a)) =
        (fun a => Prod.snd <$> OracleComp.iterate (n a)
          (fun st => OracleComp.interpret ProbOracleComp.query (step a st)) (0, [])) := by
      funext a
      simp only [run, OracleComp.interpret_map, OracleComp.interpret_iterate]
    rw [hrun_eq]
    exact hiter.map (ComputableInPolyTime.snd encUnary encBits)
  · have hloop : ∀ (k i : ℕ) (acc : List Bool),
        OracleComp.interpret (m := Id) (languageOracle A)
          (OracleComp.iterate k (step a) (i, acc)) =
        (i + k, acc ++ (List.range k).map fun j => f (a, i + j)) := by
      intro k
      induction k with
      | zero =>
        intro i acc
        simp only [OracleComp.iterate, Nat.add_zero, List.range_zero, List.map_nil, List.append_nil]
        rfl
      | succ k ih =>
        intro i acc
        rw [OracleComp.iterate_succ_bind, OracleComp.interpret_bind]
        change OracleComp.interpret (m := Id) (languageOracle A)
          (OracleComp.iterate k (step a)
            (OracleComp.interpret (m := Id) (languageOracle A) (step a (i, acc)))) = _
        have h1 : OracleComp.interpret (m := Id) (languageOracle A) (step a (i, acc)) =
            (i + 1, acc ++ [f (a, i)]) := by
          simp only [step, OracleComp.interpret_map, hfeq (a, i)]
          rfl
        rw [h1, ih (i + 1) (acc ++ [f (a, i)])]
        refine Prod.ext (by omega) ?_
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Function.comp_def, Nat.add_zero, List.append_assoc, List.singleton_append]
        congr 2
        refine List.map_congr_left fun j _ => ?_
        congr 2; omega
    simp only [run, OracleComp.interpret_map, hloop (n a) 0 [], List.nil_append, Nat.zero_add]
    rfl

/-- If `V` is computable in polynomial time relative to oracle `A`, then so is the
Sipser–Lautemann matrix verifier `SipserLautemann.verifier enc p V`. -/
theorem computableInPolyTimeWithOracle_sipserLautemann_verifier {p : Polynomial ℕ}
    {V : α × List Bool → Bool}
    (hV : ComputableInPolyTimeWithOracle A V (encPair enc encBits) encBool) :
    ComputableInPolyTimeWithOracle A (SipserLautemann.verifier enc p V)
      (encPair enc encBits) encBool := by
  -- Step 1: evaluate `shiftAccepts` for each shift `i`
  have hshift : ComputableInPolyTimeWithOracle A
      (fun q : (α × List Bool) × ℕ => SipserLautemann.shiftAccepts enc p V q.1.1 q.1.2 q.2)
      (encPair (encPair enc encBits) encUnary) encBool := by
    have hruns : ComputableInPolyTime
        (fun q : (α × List Bool) × ℕ => SipserLautemann.runs (p.eval (enc q.1.1).length))
        (encPair (encPair enc encBits) encUnary) encUnary := by
      unfold SipserLautemann.runs SipserLautemann.halfRuns; fun_prop
    have htrial : ComputableInPolyTime
        (fun r : ((α × List Bool) × ℕ) × ℕ =>
          (r.1.1.1, SipserLautemann.trialSeed (p.eval (enc r.1.1.1).length) r.1.1.2 r.1.2 r.2))
        (encPair (encPair (encPair enc encBits) encUnary) encUnary) (encPair enc encBits) := by
      unfold SipserLautemann.trialSeed SipserLautemann.shifts SipserLautemann.runs
        SipserLautemann.halfRuns
      fun_prop
    have hmap := computableInPolyTimeWithOracle_map_range_bool hruns (hV.preprocess htrial)
    have hpost : ComputableInPolyTime
        (fun z : ((α × List Bool) × ℕ) × List Bool =>
          decide (SipserLautemann.halfRuns (p.eval (enc z.1.1.1).length) < z.2.count true))
        (encPair (encPair (encPair enc encBits) encUnary) encBits) encBool := by
      unfold SipserLautemann.halfRuns
      exact ComputableInPolyTime.unary_lt' (by fun_prop) (by fun_prop)
    have hcomp := hmap.map_with
      (g := fun q bs => decide (SipserLautemann.halfRuns (p.eval (enc q.1.1).length) <
        bs.count true)) hpost
    convert hcomp using 1
    funext q
    unfold SipserLautemann.shiftAccepts
    dsimp only
    have hcnt : ∀ (l : List ℕ) (g : ℕ → Bool), (l.map g).count true = l.countP g := by
      intro l g
      induction l with
      | nil => rfl
      | cons x xs ih => cases g x <;> simp [List.count_cons, List.countP_cons, ih]
    rw [hcnt]
  -- Step 2: evaluate `verifier` by mapping `shiftAccepts` across `0, ..., shifts m - 1`
  have hshifts : ComputableInPolyTime
      (fun x : α × List Bool => SipserLautemann.shifts (p.eval (enc x.1).length))
      (encPair enc encBits) encUnary := by
    unfold SipserLautemann.shifts SipserLautemann.runs SipserLautemann.halfRuns; fun_prop
  have hmap2 := computableInPolyTimeWithOracle_map_range_bool hshifts hshift
  have hany : ComputableInPolyTime (fun bs : List Bool => bs.any id) encBits encBool :=
    ComputableInPolyTime.bitsAnyWithInput .id' (by fun_prop)
  convert hmap2.map hany using 1
  funext x
  unfold SipserLautemann.verifier
  simp [List.any_map]

/-- **Relativized Sipser–Gács–Lautemann theorem (`Σₖ₊₂` form):** for every `A ∈ Σₖ`,
`BP·P^A ⊆ Σₖ₊₂`. -/
theorem BPOp_PWithOracle_subset_SigmaP_succ_succ {k : ℕ} (hA : A ∈ SigmaP k encBits) :
    BPOp enc (PWithOracle A (encPair enc encBits)) ⊆ SigmaP (k + 2) enc := by
  rintro L ⟨p, L', ⟨V, hV, hL'⟩, hdec⟩
  have hdec' : DecidesWithBoundedError enc p V L := by
    convert hdec using 1
    funext x
    exact (decide_eq_decide.mpr (hL' x)).symm
  have halt := SipserLautemann.isAlternatingVerifier_verifier hdec'
  have hver := computableInPolyTimeWithOracle_sipserLautemann_verifier (p := p) hV
  -- `W = {((a, u), r) | verifier enc p V (a, u ++ r) = true} ∈ P^A ⊆ Π_{k+1}`
  let W : Set ((α × List Bool) × List Bool) :=
    {x | SipserLautemann.verifier enc p V (x.1.1, x.1.2 ++ x.2) = true}
  have hW_oracle : W ∈ PWithOracle A (encPair (encPair enc encBits) encBits) := by
    refine ⟨fun x => SipserLautemann.verifier enc p V (x.1.1, x.1.2 ++ x.2),
      hver.preprocess ((ComputableInPolyTime.fst _ _).fst'.prod
        (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.fst _ _).snd'
          (ComputableInPolyTime.snd _ _))),
      fun _ => Iff.rfl⟩
  have hW_pi : W ∈ PiP (k + 1) (encPair (encPair enc encBits) encBits) :=
    (iUnion_PWithOracle_subset_SigmaP_succ_inter_PiP_succ k _
      (Set.mem_iUnion₂.mpr ⟨A, hA, hW_oracle⟩)).2
  -- Merge `∀ r` of length `seedPoly p |enc a|` into `Π_{k+1}`
  have hseed : ComputableInPolyTime
      (fun y : α × List Bool => (SipserLautemann.seedPoly p).eval (enc y.1).length)
      (encPair enc encBits) encUnary := by
    exact (ComputableInPolyTime.unary_eval (SipserLautemann.seedPoly p)).comp (by fun_prop)
  have hU_pi : {y : α × List Bool | ∀ r : List Bool,
      r.length = (SipserLautemann.seedPoly p).eval (enc y.1).length → (y, r) ∈ W} ∈
      PiP (k + 1) (encPair enc encBits) :=
    mem_PiP_of_forall_length (Nat.le_add_left 1 k) hseed hW_pi
  -- Add outer `∃ u` of length `witnessPoly p |enc a|` to land in `Σ_{k+2}`
  have hL_eq : L = {a | ∃ u : List Bool,
      u.length = (SipserLautemann.witnessPoly p).eval (enc a).length ∧
      ∀ r : List Bool, r.length = (SipserLautemann.seedPoly p).eval (enc a).length →
        ((a, u), r) ∈ W} := by
    ext a
    rw [halt a]
    simp only [List.map_cons, List.map_nil, alternation_true_cons, alternation_false_cons,
      alternation_nil, List.append_nil, Set.mem_ofPred_eq, W]
  rw [hL_eq]
  exact mem_SigmaP_succ_iff.mpr ⟨SipserLautemann.witnessPoly p, _, hU_pi, rfl⟩

/-- **Relativized Sipser–Gács–Lautemann theorem:** for every `A ∈ Σₖ`,
`BP·P^A ⊆ Σₖ₊₂ ∩ Πₖ₊₂`. -/
theorem BPOp_PWithOracle_subset_SigmaP_inter_PiP {k : ℕ} (hA : A ∈ SigmaP k encBits) :
    BPOp enc (PWithOracle A (encPair enc encBits)) ⊆ SigmaP (k + 2) enc ∩ PiP (k + 2) enc := by
  intro L hL
  refine ⟨BPOp_PWithOracle_subset_SigmaP_succ_succ hA hL, ?_⟩
  have hcompl_P : ∀ L' ∈ PWithOracle A (encPair enc encBits),
      L'ᶜ ∈ PWithOracle A (encPair enc encBits) := by
    rintro L' ⟨f, hf, hL'⟩
    exact ⟨fun x => !f x, hf.map (by fun_prop), fun x => by simp [hL' x]⟩
  have hcompl : Lᶜ ∈ BPOp enc (PWithOracle A (encPair enc encBits)) :=
    compl_mem_BPOp hcompl_P hL
  exact compl_mem_SigmaP_iff.mp (BPOp_PWithOracle_subset_SigmaP_succ_succ hA hcompl)

/-- **`BP·P^A ⊆ Σ₃ ∩ Π₃` for every `A ∈ NP`.** -/
theorem BPOp_PWithOracle_NP_subset_SigmaP_three (hA : A ∈ NP encBits) :
    BPOp enc (PWithOracle A (encPair enc encBits)) ⊆ SigmaP 3 enc ∩ PiP 3 enc :=
  BPOp_PWithOracle_subset_SigmaP_inter_PiP (k := 1) (SigmaP_one ▸ hA)

/-- **`BP·P^{SAT} ⊆ Σ₃ ∩ Π₃`.** -/
theorem BPOp_PWithOracle_SAT_subset_SigmaP_three :
    BPOp enc (PWithOracle (encCNF '' SAT) (encPair enc encBits)) ⊆ SigmaP 3 enc ∩ PiP 3 enc :=
  BPOp_PWithOracle_NP_subset_SigmaP_three image_SAT_mem_NP

end RelativizedSipserLautemann

section TodaAndStockmeyerCollapse

variable {α β : Type} {enc : α ↪ List Bool} {encβ : β ↪ List Bool}

/-- Extending a random seed from length `m` to `M ≥ m` preserves the acceptance density when the
predicate only inspects the first `m` bits. -/
private lemma card_filter_take_bitString {m M : ℕ} (hle : m ≤ M) (P : BitString m → Prop)
    [DecidablePred P] :
    #{s : BitString M | P (fun i => s ⟨i.1, lt_of_lt_of_le i.2 hle⟩)} =
      2 ^ (M - m) * #{r : BitString m | P r} := by
  classical
  let e : BitString M ≃ BitString m × BitString (M - m) :=
    { toFun := fun s =>
        (fun i => s ⟨i.1, lt_of_lt_of_le i.2 hle⟩,
         fun j => s ⟨m + j.1, by omega⟩)
      invFun := fun ⟨r, t⟩ k =>
        if hk : k.1 < m then r ⟨k.1, hk⟩ else t ⟨k.1 - m, by omega⟩
      left_inv := fun s => by
        funext k
        by_cases hk : k.1 < m
        · simp [hk]
        · simp only [hk, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun ⟨r, t⟩ => by
        ext i
        · simp [i.2]
        · simp [show ¬(m + i.1 < m) by omega] }
  have hbij : #{s : BitString M | P (fun i => s ⟨i.1, lt_of_lt_of_le i.2 hle⟩)} =
      #{p : BitString m × BitString (M - m) | P p.1} := by
    refine Finset.card_bij (fun s _ => e s) ?_ ?_ ?_
    · intro s hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩
    · intro _ _ _ _ h; exact e.injective h
    · intro p hp
      refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
      have h1 : (fun i : Fin m => e.symm p ⟨i.1, lt_of_lt_of_le i.2 hle⟩) = p.1 :=
        congrArg Prod.fst (e.apply_symm_apply p)
      exact h1 ▸ (Finset.mem_filter.mp hp).2
  rw [hbij]
  have hprod : (Finset.univ.filter fun p : BitString m × BitString (M - m) => P p.1) =
      (Finset.univ.filter P) ×ˢ (Finset.univ : Finset (BitString (M - m))) := by
    ext ⟨r, t⟩; simp
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, mul_comm]

/-- Polynomials over `ℕ` are monotone. -/
private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-- **Toda + Relativized Sipser–Lautemann collapse**: if a `#P`-hard function `f : β → ℕ` can be
computed exactly with probability at least `2 / 3` by a polynomial-time `SAT`-oracle algorithm,
then the entire polynomial hierarchy collapses to `Σ₃ = Π₃` under every encoding `enc`. -/
theorem PH_eq_SigmaP_three_of_sharpPHard_FBPP_SAT {f : β → ℕ} (hf : SharpPHard encβ f)
    {ℓ : Polynomial ℕ} {E : β × List Bool → ℕ}
    (hE : ComputableInPolyTimeWithOracle (encCNF '' SAT) E (encPair encβ encBits) encNat)
    (hprob : ∀ b, 2 * 2 ^ ℓ.eval (encβ b).length ≤
      3 * #{r : BitString (ℓ.eval (encβ b).length) | E (b, List.ofFn r) = f b}) :
    PH enc = SigmaP 3 enc ∧ PH enc = PiP 3 enc := by
  have hsub : PH enc ⊆ SigmaP 3 enc ∩ PiP 3 enc := by
    intro L hL
    obtain ⟨g, hg, p, hgL⟩ := exists_SharpP_testBit_of_mem_BPOp_ParityP (PH_subset_BPOp_ParityP hL)
    obtain ⟨red, hred, hgf⟩ := hf enc g hg
    obtain ⟨q₀, hq₀⟩ := hred.polyBounded_length.exists_polynomial
    let q : Polynomial ℕ := ℓ.comp q₀
    have hq : ∀ a, ℓ.eval (encβ (red a)).length ≤ q.eval (enc a).length := fun a => by
      dsimp only [q]; rw [Polynomial.eval_comp]; exact poly_eval_mono ℓ (hq₀ a)
    let V : α × List Bool → Bool := fun aw =>
      (E (red aw.1, aw.2.take (ℓ.eval (encβ (red aw.1)).length))).testBit
        (p.eval (enc aw.1).length)
    have hE' : ComputableInPolyTimeWithOracle (encCNF '' SAT)
        (fun aw : α × List Bool => E (red aw.1, aw.2.take (ℓ.eval (encβ (red aw.1)).length)))
        (encPair enc encBits) encNat := by
      refine hE.preprocess ?_
      have hfst : ComputableInPolyTime (fun aw : α × List Bool => red aw.1)
          (encPair enc encBits) encβ := hred.comp (ComputableInPolyTime.fst enc encBits)
      have hlen : ComputableInPolyTime
          (fun aw : α × List Bool => ℓ.eval (encβ (red aw.1)).length)
          (encPair enc encBits) encUnary :=
        (ComputableInPolyTime.unary_eval ℓ).comp
          ((ComputableInPolyTime.encoding_length encβ).comp hfst)
      exact hfst.prod (ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.snd enc encBits) hlen)
    have hV : ComputableInPolyTimeWithOracle (encCNF '' SAT) V (encPair enc encBits) encBool := by
      have hp : ComputableInPolyTime
          (fun z : (α × List Bool) × ℕ => p.eval (enc z.1.1).length)
          (encPair (encPair enc encBits) encNat) encUnary := by fun_prop
      exact hE'.map_with (g := fun aw n => n.testBit (p.eval (enc aw.1).length))
        (ComputableInPolyTime.binary_testBit (ComputableInPolyTime.snd _ _) hp)
    have hL'_mem : {x : α × List Bool | V x = true} ∈
        PWithOracle (encCNF '' SAT) (encPair enc encBits) :=
      ⟨V, hV, fun _ => Iff.rfl⟩
    have hdec : DecidesWithBoundedError enc q (fun x => decide (x ∈ {y | V y = true})) L := by
      intro a
      have hmle : ℓ.eval (encβ (red a)).length ≤ q.eval (enc a).length := hq a
      set m := ℓ.eval (encβ (red a)).length
      set M := q.eval (enc a).length
      have htake_eq : ∀ s : BitString M,
          (List.ofFn s).take m = List.ofFn (fun i : Fin m => s ⟨i.1, lt_of_lt_of_le i.2 hmle⟩) := by
        intro s
        apply List.ext_getElem (by simp [Nat.min_eq_left hmle])
        intro i hi1 _
        simp
      have hgood_card : 2 * 2 ^ M ≤
          3 * #{s : BitString M | E (red a, (List.ofFn s).take m) = f (red a)} := by
        have hrew : #{s : BitString M | E (red a, (List.ofFn s).take m) = f (red a)} =
            2 ^ (M - m) * #{r : BitString m | E (red a, List.ofFn r) = f (red a)} := by
          rw [← card_filter_take_bitString hmle (fun r => E (red a, List.ofFn r) = f (red a))]
          congr 1; ext s; simp [htake_eq s]
        rw [hrew]
        have hpow : 2 ^ M = 2 ^ (M - m) * 2 ^ m := by
          rw [← pow_add, Nat.sub_add_cancel hmle]
        rw [hpow]
        calc 2 * (2 ^ (M - m) * 2 ^ m) = 2 ^ (M - m) * (2 * 2 ^ m) := by ring
          _ ≤ 2 ^ (M - m) * (3 * #{r : BitString m | E (red a, List.ofFn r) = f (red a)}) :=
            Nat.mul_le_mul_left _ (hprob (red a))
          _ = 3 * (2 ^ (M - m) * #{r : BitString m | E (red a, List.ofFn r) = f (red a)}) := by
            ring
      constructor
      · intro ha
        have hbit : (f (red a)).testBit (p.eval (enc a).length) = true := by
          rw [← hgf a]; exact (hgL a).1 ha
        refine hgood_card.trans (Nat.mul_le_mul_left 3 (Finset.card_le_card fun s hs => ?_))
        have hEq := (Finset.mem_filter.mp hs).2
        dsimp only [m] at hEq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
          decide_eq_true_eq, V, hEq, hbit]
      · intro hna
        have hbit : (f (red a)).testBit (p.eval (enc a).length) = false := by
          rw [← hgf a, Bool.eq_false_iff]
          exact fun ht => hna ((hgL a).2 ht)
        refine hgood_card.trans (Nat.mul_le_mul_left 3 (Finset.card_le_card fun s hs => ?_))
        have hEq := (Finset.mem_filter.mp hs).2
        dsimp only [m] at hEq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
          decide_eq_false_iff_not, Bool.not_eq_true, V, hEq, hbit]
    exact BPOp_PWithOracle_SAT_subset_SigmaP_three ⟨q, _, hL'_mem, by convert hdec⟩
  exact ⟨Set.Subset.antisymm (hsub.trans Set.inter_subset_left) (SigmaP_subset_PH 3),
    Set.Subset.antisymm (hsub.trans Set.inter_subset_right) (PiP_subset_PH 3)⟩

/-- **Stockmeyer approximate counting for polynomial-time samplers with inverse-exponential
failure probability**: given a polynomial-time sampler `S : α × List Bool → List Bool` using
`p |enc a|` coins, a positive precision denominator `c ≠ 0`, and a security padding `pad : ℕ`, there
is a polynomial-time `SAT`-oracle estimator `E` approximating the exact hit count
`#{r | S (a, r) = y}` within multiplicative error `1 / c` with failure probability at most
`2 ^ (-(|(a, y)| + pad))`. -/
theorem exists_approxCount_SAT_of_sampler {p : Polynomial ℕ} {S : α × List Bool → List Bool}
    (hS : ComputableInPolyTime S (encPair enc encBits) encBits) {c : ℕ} (hc : c ≠ 0) (pad : ℕ) :
    ∃ (ℓ : Polynomial ℕ) (E : (α × List Bool) × List Bool → ℕ),
      ComputableInPolyTimeWithOracle (encCNF '' SAT) E
        (encPair (encPair enc encBits) encBits) encNat ∧
      ∀ (a : α) (y : List Bool),
        let cnt : ℕ := #{r : BitString (p.eval (enc a).length) | S (a, List.ofFn r) = y}
        dens {r : BitString (ℓ.eval (encPair enc encBits (a, y)).length) |
          (cnt : ℚ) / c < |(E ((a, y), List.ofFn r) : ℚ) - cnt|} ≤
        (2 ^ ((encPair enc encBits (a, y)).length + pad))⁻¹ := by
  let enc' : (α × List Bool) × List Bool ↪ List Bool :=
    encPair (encPair enc encBits) encBits
  let f : (α × List Bool) × List Bool → ℕ := fun x =>
    #{r : BitString (p.eval (enc x.1.1).length) | S (x.1.1, List.ofFn r) = x.1.2}
  have hf : f ∈ SharpP enc' := by
    let V : ((α × List Bool) × List Bool) × List Bool → Bool := fun xw =>
      let m := p.eval (enc xw.1.1.1).length
      decide (S (xw.1.1.1, xw.2.take m) = xw.1.1.2) && (xw.2.drop m).all (!·)
    have hV : ComputableInPolyTime V (encPair enc' encBits) encBool := by
      have hm : ComputableInPolyTime
          (fun xw : ((α × List Bool) × List Bool) × List Bool => p.eval (enc xw.1.1.1).length)
          (encPair enc' encBits) encUnary := by
        exact (ComputableInPolyTime.unary_eval p).comp
          ((ComputableInPolyTime.encoding_length enc).comp (by fun_prop))
      have htake := ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.snd enc' encBits) hm
      have hdrop := ComputableInPolyTime.bitsDropWithInput
        (ComputableInPolyTime.snd enc' encBits) hm
      have hS' : ComputableInPolyTime
          (fun xw : ((α × List Bool) × List Bool) × List Bool =>
            S (xw.1.1.1, xw.2.take (p.eval (enc xw.1.1.1).length)))
          (encPair enc' encBits) encBits :=
        hS.comp ((by fun_prop : ComputableInPolyTime
          (fun xw : ((α × List Bool) × List Bool) × List Bool => xw.1.1.1)
          (encPair enc' encBits) enc).prod htake)
      have heq : ComputableInPolyTime
          (fun xw : ((α × List Bool) × List Bool) × List Bool =>
            decide (S (xw.1.1.1, xw.2.take (p.eval (enc xw.1.1.1).length)) = xw.1.1.2))
          (encPair enc' encBits) encBool := by
        have hcomp := ComputableInPolyTime.beq hS'
          (by fun_prop : ComputableInPolyTime
            (fun xw : ((α × List Bool) × List Bool) × List Bool => xw.1.1.2)
            (encPair enc' encBits) encBits)
        convert hcomp using 1
        funext xw
        exact Bool.eq_iff_iff.mpr (by simp [beq_iff_eq])
      have hall : ComputableInPolyTime
          (fun xw : ((α × List Bool) × List Bool) × List Bool =>
            (xw.2.drop (p.eval (enc xw.1.1.1).length)).all (!·))
          (encPair enc' encBits) encBool :=
        ComputableInPolyTime.bitsAllWithInput hdrop (by fun_prop)
      exact ComputableInPolyTime.bool_and.comp (heq.prod hall)
    refine ⟨p, V, hV, fun x => ?_⟩
    have hlen_le : (enc x.1.1).length ≤ (enc' x).length := by
      simp only [enc', length_encPair, encBits_apply]
      omega
    have hmle : p.eval (enc x.1.1).length ≤ p.eval (enc' x).length := poly_eval_mono p hlen_le
    let m := p.eval (enc x.1.1).length
    let M := p.eval (enc' x).length
    unfold acceptCount f
    refine Finset.card_bij
      (fun r _ => (fun k : Fin M => if hk : k.1 < m then r ⟨k.1, hk⟩ else false)) ?_ ?_ ?_
    · intro r hr
      have hSr : S (x.1.1, List.ofFn r) = x.1.2 := (Finset.mem_filter.mp hr).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [V, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true']
      have htk : (List.ofFn (fun k : Fin M => if hk : k.1 < m then r ⟨k.1, hk⟩ else false)).take m =
          List.ofFn r := by
        apply List.ext_getElem
        · rw [List.length_take, List.length_ofFn, List.length_ofFn, Nat.min_eq_left hmle]
        · intro i hi1 _
          have him : i < m := by
            rw [List.length_take, List.length_ofFn, Nat.min_eq_left hmle] at hi1; exact hi1
          simp [him]
      refine ⟨by rw [htk, hSr], fun b hb => ?_⟩
      rw [List.mem_iff_getElem] at hb
      obtain ⟨j, hj, rfl⟩ := hb
      simp only [List.getElem_drop, List.getElem_ofFn]
      split_ifs with h
      · exfalso; dsimp only [m] at h; omega
      · rfl
    · intro r₁ _ r₂ _ h
      funext i
      have hi := congrFun h ⟨i.1, lt_of_lt_of_le i.2 hmle⟩
      have hilt : i.1 < m := i.2
      simp only [hilt, ↓reduceDIte] at hi
      exact hi
    · intro s hs
      have hVs := (Finset.mem_filter.mp hs).2
      simp only [V, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.not_eq_true'] at hVs
      refine ⟨fun i => s ⟨i.1, lt_of_lt_of_le i.2 hmle⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have htk : (List.ofFn s).take m =
            List.ofFn (fun i : Fin m => s ⟨i.1, lt_of_lt_of_le i.2 hmle⟩) := by
          apply List.ext_getElem
          · rw [List.length_take, List.length_ofFn, List.length_ofFn, Nat.min_eq_left hmle]
          · intro i hi1 _; simp
        rw [← htk]; exact hVs.1
      · funext k
        by_cases hk : k.1 < m
        · simp [hk]
        · simp only [hk, ↓reduceDIte]
          have hmem : s k ∈ (List.ofFn s).drop m := by
            rw [List.mem_iff_getElem]
            refine ⟨k.1 - m, by simp; dsimp only [m, M]; omega, ?_⟩
            simp only [List.getElem_drop, List.getElem_ofFn]
            congr 1; apply Fin.ext; dsimp only; omega
          exact (hVs.2 (s k) hmem).symm
  obtain ⟨ℓ₀, E₀, hE₀, herr₀⟩ :=
    SharpP.exists_approxCount_SAT hf (Polynomial.C c) (fun _ => by simpa using hc)
  let padBits : List Bool := List.replicate pad true
  let ℓ : Polynomial ℕ := ℓ₀.comp (2 * Polynomial.X + Polynomial.C (1 + pad))
  let E : (α × List Bool) × List Bool → ℕ := fun p => E₀ ((p.1, padBits), p.2)
  refine ⟨ℓ, E, ?_, fun a y => ?_⟩
  · have hpre : ComputableInPolyTime
        (fun z : (α × List Bool) × List Bool => ((z.1, padBits), z.2))
        (encPair (encPair enc encBits) encBits) (encPair enc' encBits) := by
      refine ((ComputableInPolyTime.fst _ _).prod (ComputableInPolyTime.const padBits)).prod
        (ComputableInPolyTime.snd _ _)
    exact hE₀.preprocess hpre
  · dsimp only
    have hlen_eq : (enc' ((a, y), padBits)).length =
        2 * (encPair enc encBits (a, y)).length + (1 + pad) := by
      simp only [enc', length_encPair, encBits_apply, padBits, List.length_replicate]
      omega
    have hℓ_eq : ℓ.eval (encPair enc encBits (a, y)).length =
        ℓ₀.eval (enc' ((a, y), padBits)).length := by
      simp only [ℓ, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_C, hlen_eq]
    have hbound := herr₀ ((a, y), padBits)
    simp only [Polynomial.eval_C, f] at hbound
    have hle_pow : (encPair enc encBits (a, y)).length + pad ≤
        (enc' ((a, y), padBits)).length := by omega
    have hdens_eq : dens {r : BitString (ℓ.eval (encPair enc encBits (a, y)).length) |
        (#{r : BitString (p.eval (enc a).length) | S (a, List.ofFn r) = y} : ℚ) / c <
          |(E ((a, y), List.ofFn r) : ℚ) -
            #{r : BitString (p.eval (enc a).length) | S (a, List.ofFn r) = y}|} =
      dens {r : BitString (ℓ₀.eval (enc' ((a, y), padBits)).length) |
        (#{r : BitString (p.eval (enc a).length) | S (a, List.ofFn r) = y} : ℚ) / c <
          |(E₀ (((a, y), padBits), List.ofFn r) : ℚ) -
            #{r : BitString (p.eval (enc a).length) | S (a, List.ofFn r) = y}|} := by
      rw [hℓ_eq]
    rw [hdens_eq]
    exact hbound.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hle_pow))

end TodaAndStockmeyerCollapse

end Cslib.Complexity

end
