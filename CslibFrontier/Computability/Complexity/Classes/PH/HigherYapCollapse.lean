module

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Computability.Complexity.Classes.NP.Advice
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Counting
public import CslibFrontier.Computability.Complexity.Classes.PH.Closure
public import CslibFrontier.Computability.Complexity.Classes.PH.OracleNP
public import CslibFrontier.Computability.Complexity.Classes.PH.Reduction
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Reduction.CountingTuring
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Complexity.Classes.Oracle.CanonicalReplay
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.PH.Projection
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.ListOracle
import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.GetD

/-!
# Higher-Level Nonuniform Polynomial-Hierarchy Collapse and Oracle Advice Substitution

Generalizes Yap's nonuniform collapse of the polynomial hierarchy to every level `k ≥ 1`, and
provides reusable advice-substitution and bit-graph transport lemmas for oracle polynomial-time
computations:

* `CslibFrontier.Complexity.SigmaPPoly` and `CslibFrontier.Complexity.PiPPoly`: nonuniform
  advice classes `Σₖ/poly` and `Πₖ/poly`.
* `CslibFrontier.Complexity.PiP_add_two_subset_SigmaP_add_two_of_PiP_subset_SigmaPPoly` and
  `CslibFrontier.Complexity.PH_eq_SigmaP_add_two_of_SigmaP_encBits_subset_PiPPoly`: for every
  `k ≥ 1`, `Σₖ ⊆ Πₖ/poly` implies `Πₖ₊₂ ⊆ Σₖ₊₂` and `PH = Σₖ₊₂`.
* `CslibFrontier.Complexity.PH_eq_SigmaP_four_of_SigmaP_two_subset_PiPPoly_two`: specialization
  at `k = 2` (`Σ₂ ⊆ Π₂/poly ⇒ PH = Σ₄`).
* `CslibFrontier.Complexity.mem_PiPPoly_two_of_PWithOracle_advice`: `P^A/poly ⊆ Π₂/poly` for any
  oracle `A ∈ NP`.
* `CslibFrontier.Complexity.encCNF_image_SAT_mem_NP`: `encCNF '' SAT ∈ NP encBits`.
* `CslibFrontier.Complexity.PWithOracle_subset_PWithOracle_advice_of_mem`: oracle substitution
  with polynomial-size advice (`O₁ ∈ P^{O₂}/poly ⇒ P^{O₁} ⊆ P^{O₂}/poly`).
* `CslibFrontier.Complexity.bitGraph_mem_PWithOracle_advice` and
  `CslibFrontier.Complexity.bitGraph_mem_PWithOracle_of_countingTuringReducible`: bit-graph
  transport under `FP^{O}/poly` and counting Turing reductions.
-/

public section

namespace CslibFrontier.Complexity

open Cslib Cslib.Complexity Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime

variable {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}

/-- **`Σₖ/poly`**: problems decided by a `Σₖ` predicate on `(adv |enc a|, a)` for polynomially
bounded advice `adv : ℕ → List Bool`. -/
def SigmaPPoly (k : ℕ) (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ adv : ℕ → List Bool, PolynomiallyBounded (fun n => (adv n).length) ∧
    ∃ B ∈ SigmaP k (encPair encBits enc), ∀ a, a ∈ A ↔ (adv (enc a).length, a) ∈ B}

/-- **`Πₖ/poly`**: complements of problems in `Σₖ/poly`. -/
def PiPPoly (k : ℕ) (enc : α ↪ List Bool) : Set (Set α) :=
  {A | Aᶜ ∈ SigmaPPoly k enc}

/-- Characterization of `Πₖ/poly` via a `Πₖ` predicate on `(adv |enc a|, a)`. -/
theorem mem_PiPPoly_iff {k : ℕ} {A : Set α} :
    A ∈ PiPPoly k enc ↔
      ∃ adv : ℕ → List Bool, PolynomiallyBounded (fun n => (adv n).length) ∧
        ∃ B ∈ PiP k (encPair encBits enc), ∀ a, a ∈ A ↔ (adv (enc a).length, a) ∈ B := by
  constructor
  · rintro ⟨adv, hadv, B, hB, hAB⟩
    refine ⟨adv, hadv, Bᶜ, compl_mem_PiP_of_mem_SigmaP hB, fun a => ?_⟩
    have h := not_congr (hAB a)
    simpa [Set.mem_compl_iff] using h
  · rintro ⟨adv, hadv, B, hB, hAB⟩
    refine ⟨adv, hadv, Bᶜ, compl_mem_SigmaP_of_mem_PiP hB, fun a => ?_⟩
    have h := not_congr (hAB a)
    simpa [Set.mem_compl_iff] using h

/-- `Σₖ ⊆ Πₖ/poly` holds if and only if `Πₖ ⊆ Σₖ/poly`. -/
theorem SigmaP_subset_PiPPoly_iff {k : ℕ} :
    SigmaP k enc ⊆ PiPPoly k enc ↔ PiP k enc ⊆ SigmaPPoly k enc := by
  constructor
  · intro h A hA
    have hAc : Aᶜ ∈ SigmaP k enc := compl_mem_SigmaP_of_mem_PiP hA
    simpa [PiPPoly, compl_compl] using h hAc
  · intro h A hA
    exact h (compl_mem_PiP_of_mem_SigmaP hA)

private theorem sum_frame_lengths_le (adv : ℕ → List Bool) (N M : ℕ)
    (h : ∀ m < N, (adv m).length ≤ M) :
    ((List.range N).map fun m => 2 * (adv m).length + 1).sum ≤ N * (2 * M + 1) := by
  refine (List.sum_le_length_nsmul _ (2 * M + 1) ?_).trans_eq (by simp)
  simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact fun m hm => Nat.add_le_add_right (Nat.mul_le_mul_left 2 (h m hm)) 1

/-- `Σₖ/poly` is closed downward under polynomial-time many-one reductions. -/
theorem PolyTimeReducible_mem_SigmaPPoly {k : ℕ} {A : Set α} {B : Set β}
    (h : PolyTimeReducible enc encB A B) (hB : B ∈ SigmaPPoly k encB) :
    A ∈ SigmaPPoly k enc := by
  obtain ⟨f, hf, hAB⟩ := h
  obtain ⟨adv, hadv, B', hB', hBB'⟩ := hB
  obtain ⟨q, hq⟩ := hf.polyBounded_length.exists_polynomial
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.1 hadv
  let adv' : ℕ → List Bool := fun n => encList encBits ((List.range (q.eval n + 1)).map adv)
  let D := Decoder.list Decoder.bits
  let g : List Bool × α → List Bool × β :=
    fun x => ((D.decode x.1).getD (encB (f x.2)).length [], f x.2)
  have hg : ComputableInPolyTime g (encPair encBits enc) (encPair encBits encB) := by
    refine ComputableInPolyTime.prod ?_ (hf.comp (snd encBits enc))
    exact listGetDWithInput (D.computableInPolyTime.comp (fst encBits enc))
      ((encoding_length encB).comp (hf.comp (snd encBits enc))) []
  refine ⟨adv', ?_, g ⁻¹' B', PolyTimeReducible.mem_SigmaP ⟨g, hg, fun _ => Iff.rfl⟩ hB',
    fun a => ?_⟩
  · refine PolynomiallyBounded.mono_of_le (g := fun n =>
      (q.eval n + 1) * (2 * (c * (q.eval n + 1) ^ d) + 1)) (by fun_prop) fun n => ?_
    simp only [adv', length_encList, List.map_map, Function.comp_def]
    refine sum_frame_lengths_le adv _ _ fun m hm => (hcd m).trans ?_
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
  · have hlt : (encB (f a)).length <
        ((List.range (q.eval (enc a).length + 1)).map adv).length := by
      simpa using Nat.lt_succ_of_le (hq a)
    simpa only [Set.mem_preimage, g, adv', D.decode_enc, List.getD_eq_getElem _ _ hlt,
      List.getElem_map, List.getElem_range] using (hAB a).trans (hBB' (f a))

/-- `Πₖ/poly` is closed downward under polynomial-time many-one reductions. -/
theorem PolyTimeReducible_mem_PiPPoly {k : ℕ} {A : Set α} {B : Set β}
    (h : PolyTimeReducible enc encB A B) (hB : B ∈ PiPPoly k encB) :
    A ∈ PiPPoly k enc :=
  PolyTimeReducible_mem_SigmaPPoly h.compl hB

/-- `Σₖ ⊆ Πₖ/poly` on bit strings transfers to every instance encoding. -/
theorem SigmaP_encBits_subset_PiPPoly_iff {k : ℕ} :
    SigmaP k encBits ⊆ PiPPoly k encBits ↔
      ∀ {γ : Type} (encC : γ ↪ List Bool), SigmaP k encC ⊆ PiPPoly k encC := by
  refine ⟨fun h γ encC A hA => ?_, fun h => h encBits⟩
  obtain ⟨B, hB, hpre⟩ := exists_mem_SigmaP_encBits_preimage hA
  have hred : PolyTimeReducible encC encBits A B :=
    ⟨encC, (id' (encIn := encC)).encoding_comp, fun a => by rw [← hpre]; rfl⟩
  exact PolyTimeReducible_mem_PiPPoly hred (h hB)

/-- **Higher-level Yap step**: for every `k ≥ 1`, if `Πₖ ⊆ Σₖ/poly` on `encPair enc encBits`,
then `Πₖ₊₂ ⊆ Σₖ₊₂` on `enc`. -/
theorem PiP_add_two_subset_SigmaP_add_two_of_PiP_subset_SigmaPPoly {k : ℕ} (hk : 1 ≤ k)
    (h : PiP k (encPair enc encBits) ⊆ SigmaPPoly k (encPair enc encBits)) :
    PiP (k + 2) enc ⊆ SigmaP (k + 2) enc := by
  intro A hA
  have hAc : Aᶜ ∈ SigmaP (k + 2) enc := compl_mem_SigmaP_of_mem_PiP hA
  obtain ⟨p₁, B₁, hB₁, hAB₁⟩ := exists_mem_PiP_of_mem_SigmaP_succ hAc
  have hB₁c : B₁ᶜ ∈ SigmaP (k + 1) (encPair enc encBits) := compl_mem_SigmaP_of_mem_PiP hB₁
  obtain ⟨p₂, B₂, hB₂, hB₁B₂⟩ := exists_mem_PiP_of_mem_SigmaP_succ hB₁c
  let q₂ : Polynomial ℕ := p₂.comp (2 * Polynomial.X + 1 + p₁)
  have hlen_pair (a : α) (u₁ : List Bool) (hu₁ : u₁.length = p₁.eval (enc a).length) :
      p₂.eval (encPair enc encBits (a, u₁)).length = q₂.eval (enc a).length := by
    simp only [q₂, length_encPair, encBits_apply, hu₁, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  let splitProj : α × List Bool → (α × List Bool) × List Bool :=
    fun y => ((y.1, y.2.take (p₁.eval (enc y.1).length)), y.2.drop (p₁.eval (enc y.1).length))
  have hsplitProj : ComputableInPolyTime splitProj (encPair enc encBits)
      (encPair (encPair enc encBits) encBits) := by
    have hn : ComputableInPolyTime (fun y : α × List Bool => p₁.eval (enc y.1).length)
        (encPair enc encBits) encUnary :=
      (unary_eval p₁).comp ((encoding_length enc).comp (fst enc encBits))
    exact ((fst enc encBits).prod ((snd enc encBits).bitsTakeWithInput hn)).prod
      ((snd enc encBits).bitsDropWithInput hn)
  let E : Set (α × List Bool) := splitProj ⁻¹' B₂ᶜ
  have hE : E ∈ SigmaP k (encPair enc encBits) :=
    PolyTimeReducible.mem_SigmaP ⟨splitProj, hsplitProj, fun _ => Iff.rfl⟩
      (compl_mem_SigmaP_of_mem_PiP hB₂)
  obtain ⟨adv, hadv, B, hB, hEB⟩ := h (compl_mem_PiP_of_mem_SigmaP hE)
  let m : Polynomial ℕ := p₁ + q₂
  let M : Polynomial ℕ := 2 * Polynomial.X + 1 + m
  have hlen (a : α) (s : List Bool) (hs : s.length = m.eval (enc a).length) :
      (encPair enc encBits (a, s)).length = M.eval (enc a).length := by
    simp only [length_encPair, encBits_apply, hs, M, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  obtain ⟨cK, dK, hK⟩ :=
    polynomiallyBounded_iff_le.1 (hadv.comp (PolynomiallyBounded.polynomial_eval M))
  let K : Polynomial ℕ := Polynomial.C cK * (Polynomial.X + 1) ^ dK
  let W : Polynomial ℕ := 2 * K + 1
  let BadPair : Set ((α × List Bool) × List Bool) :=
    {z | (unframe z.1.2, (z.1.1, z.2)) ∈ B ∧ (z.1.1, z.2) ∈ E}
  have hBadB : PolyTimeReducible (encPair (encPair enc encBits) encBits)
      (encPair encBits (encPair enc encBits))
      {z : (α × List Bool) × List Bool | (unframe z.1.2, (z.1.1, z.2)) ∈ B} B :=
    ⟨fun z => (unframe z.1.2, (z.1.1, z.2)),
      (unframe.comp (fst _ _).snd').prod ((fst _ _).fst'.prod (snd _ _)), fun _ => Iff.rfl⟩
  have hBadE : PolyTimeReducible (encPair (encPair enc encBits) encBits) (encPair enc encBits)
      {z : (α × List Bool) × List Bool | (z.1.1, z.2) ∈ E} E :=
    ⟨fun z => (z.1.1, z.2), (fst _ _).fst'.prod (snd _ _), fun _ => Iff.rfl⟩
  have hBadPair : BadPair ∈ SigmaP k (encPair (encPair enc encBits) encBits) :=
    inter_mem_SigmaP (hBadB.mem_SigmaP hB) (hBadE.mem_SigmaP hE)
  have hNm : ComputableInPolyTime (fun x : α × List Bool => m.eval (enc x.1).length)
      (encPair enc encBits) encUnary :=
    (unary_eval m).comp ((encoding_length enc).comp (fst enc encBits))
  let SoundSet : Set (α × List Bool) :=
    {x | ∀ s : List Bool, s.length = m.eval (enc x.1).length → (x, s) ∈ BadPairᶜ}
  have hSoundSet : SoundSet ∈ PiP (k + 1) (encPair enc encBits) :=
    PiP_subset_PiP_succ k
      (mem_PiP_of_forall_length hk hNm (compl_mem_PiP_of_mem_SigmaP hBadPair))
  have hNq₂ : ComputableInPolyTime
      (fun y : (α × List Bool) × List Bool => q₂.eval (enc y.1.1).length)
      (encPair (encPair enc encBits) encBits) encUnary :=
    (unary_eval q₂).comp ((encoding_length enc).comp (fst _ _).fst')
  have hNp₁ : ComputableInPolyTime (fun x : α × List Bool => p₁.eval (enc x.1).length)
      (encPair enc encBits) encUnary :=
    (unary_eval p₁).comp ((encoding_length enc).comp (fst enc encBits))
  let InnerSet : Set ((α × List Bool) × List Bool) :=
    {y | ∃ u₂ : List Bool, u₂.length = q₂.eval (enc y.1.1).length ∧
      (y.1, y.2 ++ u₂) ∈ {z : (α × List Bool) × List Bool | (unframe z.1.2, (z.1.1, z.2)) ∈ B}}
  have hInner : InnerSet ∈ PiP (k + 1) (encPair (encPair enc encBits) encBits) :=
    SigmaP_subset_PiP_succ k (mem_SigmaP_of_exists_append hk hNq₂ (hBadB.mem_SigmaP hB))
  let MainSet : Set (α × List Bool) :=
    {x | ∀ u₁ : List Bool, u₁.length = p₁.eval (enc x.1).length → (x, u₁) ∈ InnerSet}
  have hMainSet : MainSet ∈ PiP (k + 1) (encPair enc encBits) :=
    mem_PiP_of_forall_length (by omega) hNp₁ hInner
  have hTarget : {a | ∃ w : List Bool, w.length = W.eval (enc a).length ∧
      (a, w) ∈ SoundSet ∩ MainSet} ∈ SigmaP (k + 2) enc :=
    mem_SigmaP_of_exists (by omega)
      (PiP_subset_SigmaP_succ (k + 1) (inter_mem_PiP hSoundSet hMainSet)) W
  convert hTarget using 1
  ext a
  have hA_iff : a ∈ A ↔ ∀ u₁ : List Bool, u₁.length = p₁.eval (enc a).length →
      ∃ u₂ : List Bool, u₂.length = q₂.eval (enc a).length ∧ (a, u₁ ++ u₂) ∉ E := by
    have h1 : a ∈ A ↔ a ∉ Aᶜ := by simp
    rw [h1, hAB₁ a]
    push Not
    refine forall_congr' fun u₁ => imp_congr_right fun hu₁ => ?_
    have h2 : (a, u₁) ∉ B₁ ↔ (a, u₁) ∈ B₁ᶜ := Iff.rfl
    rw [h2, hB₁B₂ (a, u₁), hlen_pair a u₁ hu₁]
    refine exists_congr fun u₂ => and_congr_right fun _ => ?_
    simp [E, splitProj, hu₁]
  rw [hA_iff]
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · intro ha
    have hframe_le : (frame (adv (M.eval (enc a).length))).length ≤ W.eval (enc a).length := by
      have h1 : (adv (M.eval (enc a).length)).length ≤ cK * ((enc a).length + 1) ^ dK :=
        hK (enc a).length
      have h2 : K.eval (enc a).length = cK * ((enc a).length + 1) ^ dK := by
        simp only [K, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      simp only [length_frame, W, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_one, h2]
      omega
    let w := frame (adv (M.eval (enc a).length)) ++
      List.replicate (W.eval (enc a).length - (frame (adv (M.eval (enc a).length))).length) false
    have hw : w.length = W.eval (enc a).length := by
      simp only [w, List.length_append, List.length_replicate]; omega
    have hunf : unframe w = adv (M.eval (enc a).length) := unframe_frame_append _ _
    refine ⟨w, hw, fun s hs ⟨hBs, hEs⟩ => ?_, fun u₁ hu₁ => ?_⟩
    · exact (hEB (a, s)).2 (by rwa [hlen a s hs, ← hunf]) hEs
    · obtain ⟨u₂, hu₂, hnotE⟩ := ha u₁ hu₁
      have hs : (u₁ ++ u₂).length = m.eval (enc a).length := by simp [m, hu₁, hu₂]
      exact ⟨u₂, hu₂, by have h' := (hEB (a, u₁ ++ u₂)).1 hnotE; rwa [hlen a _ hs, ← hunf] at h'⟩
  · rintro ⟨w, -, hSound, hMain⟩ u₁ hu₁
    obtain ⟨u₂, hu₂, hBu⟩ := hMain u₁ hu₁
    have hs : (u₁ ++ u₂).length = m.eval (enc a).length := by simp [m, hu₁, hu₂]
    exact ⟨u₂, hu₂, fun hEu => hSound (u₁ ++ u₂) hs ⟨hBu, hEu⟩⟩

/-- **Higher-level nonuniform PH collapse**: for every `k ≥ 1`, if `Σₖ ⊆ Πₖ/poly` on bit strings,
then the polynomial hierarchy collapses to `Σₖ₊₂` for every instance encoding. -/
theorem PH_eq_SigmaP_add_two_of_SigmaP_encBits_subset_PiPPoly {k : ℕ} (hk : 1 ≤ k)
    (h : SigmaP k encBits ⊆ PiPPoly k encBits) :
    PH enc = SigmaP (k + 2) enc :=
  PH_eq_SigmaP_of_PiP_subset_SigmaP (by omega) fun encB =>
    PiP_add_two_subset_SigmaP_add_two_of_PiP_subset_SigmaPPoly hk
      (SigmaP_subset_PiPPoly_iff.mp (SigmaP_encBits_subset_PiPPoly_iff.mp h (encPair encB encBits)))

/-- **Level-4 collapse (`Σ₂ ⊆ Π₂/poly ⇒ PH = Σ₄`)**: specializing the generalized Yap collapse to
`k = 2` collapses the polynomial hierarchy to its fourth level. -/
theorem PH_eq_SigmaP_four_of_SigmaP_two_subset_PiPPoly_two
    (h : SigmaP 2 encBits ⊆ PiPPoly 2 encBits) :
    PH enc = SigmaP 4 enc :=
  PH_eq_SigmaP_add_two_of_SigmaP_encBits_subset_PiPPoly (k := 2) (by decide) h

/-- **`P^A/poly ⊆ Π₂/poly` for any `A ∈ NP`**: a language decided by a polynomial-time oracle
machine with oracle `A ∈ NP` and polynomial-length advice lies in `Π₂/poly`. -/
theorem mem_PiPPoly_two_of_PWithOracle_advice {A : Set (List Bool)} (hA : A ∈ NP encBits)
    {L : Set α} (adv : ℕ → List Bool) (hadv : PolynomiallyBounded (fun n => (adv n).length))
    (B : Set (List Bool × α)) (hB : B ∈ PWithOracle A (encPair encBits enc))
    (hL : ∀ a, a ∈ L ↔ (adv (enc a).length, a) ∈ B) :
    L ∈ PiPPoly 2 enc :=
  mem_PiPPoly_iff.mpr ⟨adv, hadv, B, PWithOracle_subset_PiP_two hA hB, hL⟩

/-- The encoded satisfiability language `encCNF '' SAT` belongs to `NP encBits`. -/
theorem encCNF_image_SAT_mem_NP : encCNF '' SAT ∈ NP encBits := by
  obtain ⟨p, V, hV, hsat⟩ := SAT.mem_NP
  let V' : List Bool × List Bool → Bool := fun x =>
    decide (encCNF (cnfDecoder.decode x.1) = x.1) && V (cnfDecoder.decode x.1, x.2)
  have hdec : ComputableInPolyTime cnfDecoder.decode encBits encCNF :=
    cnfDecoder.computableInPolyTime
  have henc : ComputableInPolyTime encCNF encCNF encBits := .id'
  have hcheck1 : ComputableInPolyTime
      (fun w : List Bool => decide (encCNF (cnfDecoder.decode w) = w)) encBits encBool := by
    fun_prop
  have hcheck : ComputableInPolyTime
      (fun x : List Bool × List Bool => decide (encCNF (cnfDecoder.decode x.1) = x.1))
      (encPair encBits encBits) encBool :=
    hcheck1.comp (fst encBits encBits)
  have hV' : ComputableInPolyTime V' (encPair encBits encBits) encBool :=
    bool_and' hcheck (hV.comp ((hdec.comp (fst encBits encBits)).prod (snd encBits encBits)))
  refine ⟨p, V', hV', fun w => ?_⟩
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    obtain ⟨y, hy_len, hy_ok⟩ := (hsat φ).mp hφ
    refine ⟨y, hy_len, ?_⟩
    simp only [V', cnfDecoder.decode_enc, decide_true, Bool.true_and, hy_ok]
  · rintro ⟨y, hy_len, hy_ok⟩
    simp only [V', Bool.and_eq_true, decide_eq_true_eq] at hy_ok
    rcases hy_ok with ⟨hw_eq, hVy⟩
    refine ⟨cnfDecoder.decode w, (hsat (cnfDecoder.decode w)).mpr ⟨y, ?_, hVy⟩, hw_eq⟩
    simpa only [hw_eq, encBits_apply] using hy_len

/-- Oracle substitution with polynomial-size advice: if `O₁ ∈ P^{O₂}/poly`, then every language
in `P^{O₁}` lies in `P^{O₂}/poly`. -/
theorem PWithOracle_subset_PWithOracle_advice_of_mem {α : Type} {enc : α ↪ List Bool}
    {O₁ O₂ : Set (List Bool)}
    (adv₁ : ℕ → List Bool) (hadv₁ : PolynomiallyBounded (fun n => (adv₁ n).length))
    (dec₁ : List Bool × List Bool → Bool)
    (hdec₁ : ComputableInPolyTimeWithOracle O₂ dec₁ (encPair encBits encBits) encBool)
    (hO₁ : ∀ w : List Bool, w ∈ O₁ ↔ dec₁ (adv₁ w.length, w) = true)
    {L : Set α} (hL : L ∈ PWithOracle O₁ enc) :
    ∃ (adv : ℕ → List Bool) (B : Set (List Bool × α)),
      PolynomiallyBounded (fun n => (adv n).length) ∧
      B ∈ PWithOracle O₂ (encPair encBits enc) ∧
      ∀ a : α, a ∈ L ↔ (adv (enc a).length, a) ∈ B := by
  classical
  obtain ⟨f, ⟨prog, hprog, hprog_eq⟩, hLf⟩ := hL
  obtain ⟨prog₁, hprog₁, hprog₁_eq⟩ := hdec₁
  obtain ⟨k, m, machine, c, d, hrun⟩ := hprog.exists_fin_run_pure_false
  obtain ⟨c₁, d₁, hadv₁_le⟩ := polynomiallyBounded_iff_le.mp hadv₁
  let T : ℕ → ℕ := fun n => c * (n + 1) ^ d
  let advTable : ℕ → List (List Bool) := fun n => (List.range (T n)).map adv₁
  let adv : ℕ → List Bool := fun n => encList encBits (advTable n)
  have hadv_poly : PolynomiallyBounded (fun n => (adv n).length) := by
    refine PolynomiallyBounded.mono_of_le
      (g := fun n => T n * (2 * (c₁ * (T n + 1) ^ d₁) + 1)) (by dsimp only [T]; fun_prop)
      fun n => ?_
    rw [show adv n = encList encBits (advTable n) from rfl, length_encList]
    have hsum : ((advTable n).map fun w => 2 * (encBits w).length + 1).sum ≤
        (advTable n).length * (2 * (c₁ * (T n + 1) ^ d₁) + 1) := by
      simpa only [List.length_map, smul_eq_mul] using
        List.sum_le_length_nsmul ((advTable n).map fun w => 2 * (encBits w).length + 1)
          (2 * (c₁ * (T n + 1) ^ d₁) + 1) fun _ hx => by
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
            have hi_lt : i < T n := List.mem_range.mp hi
            have h1 := hadv₁_le i
            have h2 := Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left (by omega : i + 1 ≤ T n + 1) d₁)
            simp only [encBits_apply]; omega
    simpa only [advTable, List.length_map, List.length_range] using hsum
  let decList : Decoder (encList encBits) := Decoder.list Decoder.bits
  let G : (List Bool × α) → Unit × List Bool → WordQueryComp Unit (List Bool) :=
    fun p q => (fun b => [b]) <$> prog₁ ((decList.decode p.1).getD q.2.length [], q.2)
  let combProg : List Bool × α → WordQueryComp Unit Bool :=
    fun p => OracleComp.interpret (G p) (prog p.2)
  have hcomb_ppt : IsOraclePPTOn (encPair encBits enc) encBool
      (fun p => OracleComp.interpret ProbOracleComp.query (combProg p)) := by
    let ECall := encPair (encPair encBits enc) (encPair (encFinEnum Unit) encBits)
    have hlookup : ComputableInPolyTime
        (fun x : (List Bool × α) × (Unit × List Bool) =>
          ((decList.decode x.1.1).getD x.2.2.length [], x.2.2))
        ECall (encPair encBits encBits) := by
      have hlist : ComputableInPolyTime
          (fun x : (List Bool × α) × (Unit × List Bool) => decList.decode x.1.1)
          ECall (encList encBits) :=
        decList.computableInPolyTime.comp ((fst encBits enc).comp (fst _ _))
      have hq : ComputableInPolyTime
          (fun x : (List Bool × α) × (Unit × List Bool) => x.2.2) ECall encBits :=
        (snd (encFinEnum Unit) encBits).comp (snd _ _)
      exact (listGetDWithInput hlist (length_bits.comp hq) []).prod hq
    have htoBits : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits :=
      .of_eq fun _ => rfl
    have hhandler : IsOraclePPTOn ECall encBits
        (fun x : (List Bool × α) × (Unit × List Bool) =>
          OracleComp.interpret ProbOracleComp.query (G x.1 x.2)) := by
      have h1 := (hprog₁.preprocess hlookup).map htoBits
      refine h1.congr fun x State oracle s => ?_
      dsimp only [G]
      rw [OracleComp.interpret_map]
    have hsub := hprog.interpret_preprocess_open'
      (input := encPair encBits enc) (operationEncoding := encFinEnum Unit)
      (prepare := Prod.snd) (snd encBits enc)
      (handler := fun p q => OracleComp.interpret ProbOracleComp.query (G p q))
      hhandler (resources := fun _ _ => 1) (const 1) fun p q reply hreply => by
        dsimp only [G] at hreply
        rw [OracleComp.interpret_map] at hreply
        obtain ⟨b, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hreply
        simp
    refine hsub.congr fun p State oracle s => ?_
    dsimp only [combProg]
    congr 1
    rw [OracleComp.interpret_interpret, OracleComp.interpret_interpret]
    congr 1; funext q
    simp only [ProbOracleComp.query, OracleComp.interpret_query]
  let g : List Bool × α → Bool :=
    fun p => OracleComp.interpret (m := Id) (languageOracle O₂) (combProg p)
  have hg : ComputableInPolyTimeWithOracle O₂ g (encPair encBits enc) encBool :=
    ⟨combProg, hcomb_ppt, fun _ => rfl⟩
  refine ⟨adv, {p | g p = true}, hadv_poly, ⟨g, hg, fun _ => Iff.rfl⟩, fun a => ?_⟩
  rw [hLf a]
  change f a = true ↔ g (adv (enc a).length, a) = true
  let O_loc : Set (List Bool) :=
    {w | dec₁ ((advTable (enc a).length).getD w.length [], w) = true}
  have hg_eq : g (adv (enc a).length, a) =
      OracleComp.interpret (m := Id) (languageOracle O_loc) (prog a) := by
    dsimp only [g, combProg]
    rw [OracleComp.interpret_interpret]
    congr 1; funext q
    dsimp only [G]
    rw [OracleComp.interpret_map, decList.decode_enc, hprog₁_eq]
    rw [languageOracle_apply]
    exact congrArg (fun b => [b]) (by simp [O_loc])
  have hloc_eq : OracleComp.interpret (m := Id) (languageOracle O_loc) (prog a) = f a := by
    apply encBool.injective
    let g_loc : List Bool → Bool :=
      fun w => dec₁ ((advTable (enc a).length).getD w.length [], w)
    let g_1 : List Bool → Bool := fun w => dec₁ (adv₁ w.length, w)
    have hL1 : languageOracle (Operation := Unit) O_loc = fun q => [g_loc q.2] := by
      funext q; rw [languageOracle_apply]; simp [O_loc, g_loc]
    have hL2 : languageOracle (Operation := Unit) O₁ = fun q => [g_1 q.2] := by
      funext q; rw [languageOracle_apply]; simp [hO₁, g_1]
    rw [← hrun a (languageOracle O_loc), ← hprog_eq a, ← hrun a (languageOracle O₁),
      hL1, hL2,
      ← machine.replayOutput_oracleReplies g_loc (T (enc a).length) (enc a),
      ← machine.replayOutput_oracleReplies g_1 (T (enc a).length) (enc a)]
    congr 1
    set ans := machine.oracleReplies g_loc (T (enc a).length) (enc a)
    have hlen : ans.length = T (enc a).length := machine.length_oracleReplies _ _ _
    rw [← hlen, machine.eq_oracleReplies_iff]
    intro i hi
    rw [show ans = machine.oracleReplies g_loc (T (enc a).length) (enc a) from rfl,
      machine.getD_oracleReplies g_loc (T (enc a).length) (enc a) i (hlen ▸ hi)]
    dsimp only
    split_ifs with hq
    · set w := machine.pendingRequest (machine.replayPrefix (enc a) ans i)
      have hw_le : w.length ≤ min i ans.length :=
        machine.length_pendingRequest_replayPrefix_le (enc a) ans i
      have hw_lt : w.length < T (enc a).length := lt_of_le_of_lt (hw_le.trans (min_le_left _ _))
        (hlen ▸ hi)
      have hget : (advTable (enc a).length).getD w.length [] = adv₁ w.length := by
        have hlen_tab : w.length < (advTable (enc a).length).length := by
          simp only [advTable, List.length_map, List.length_range]; exact hw_lt
        rw [List.getD_eq_getElem _ _ hlen_tab]
        simp [advTable]
      simp only [g_loc, g_1, hget]
    · rfl
  rw [hg_eq, hloc_eq]

/-- If `g : β → ℕ` is computable in `FP^{O₂}/poly` and `encβ` has a polynomial-time decoder, then
its bit graph `bitGraph encβ g` lies in `P^{O₂}/poly`. -/
theorem bitGraph_mem_PWithOracle_advice {β : Type} {encβ : β ↪ List Bool}
    {O₂ : Set (List Bool)} {g : β → ℕ} (D : Decoder encβ)
    (adv : ℕ → List Bool) (hadv : PolynomiallyBounded (fun n => (adv n).length))
    (G : List Bool × β → ℕ)
    (hG : ComputableInPolyTimeWithOracle O₂ G (encPair encBits encβ) encNat)
    (hGg : ∀ b : β, G (adv (encβ b).length, b) = g b) :
    ∃ (adv' : ℕ → List Bool) (dec' : List Bool × List Bool → Bool),
      PolynomiallyBounded (fun n => (adv' n).length) ∧
      ComputableInPolyTimeWithOracle O₂ dec' (encPair encBits encBits) encBool ∧
      ∀ w : List Bool, w ∈ bitGraph encβ g ↔ dec' (adv' w.length, w) = true := by
  obtain ⟨c, d, hadv_le⟩ := polynomiallyBounded_iff_le.mp hadv
  let advTab : ℕ → List (List Bool) := fun n => (List.range (n + 1)).map adv
  let adv' : ℕ → List Bool := fun n => encList encBits (advTab n)
  have hadv'_poly : PolynomiallyBounded (fun n => (adv' n).length) := by
    refine PolynomiallyBounded.mono_of_le
      (g := fun n => (n + 1) * (2 * (c * (n + 1) ^ d) + 1)) (by fun_prop) fun n => ?_
    rw [show adv' n = encList encBits (advTab n) from rfl, length_encList]
    have hsum : ((advTab n).map fun w => 2 * (encBits w).length + 1).sum ≤
        (advTab n).length * (2 * (c * (n + 1) ^ d) + 1) := by
      simpa only [List.length_map, smul_eq_mul] using
        List.sum_le_length_nsmul ((advTab n).map fun w => 2 * (encBits w).length + 1)
          (2 * (c * (n + 1) ^ d) + 1) fun _ hx => by
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
            have hi_le : i ≤ n := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
            have h1 := hadv_le i
            have h2 := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega : i + 1 ≤ n + 1) d)
            simp only [encBits_apply]; omega
    simpa only [advTab, List.length_map, List.length_range] using hsum
  let D' := D.pair Decoder.nat
  let decList : Decoder (encList encBits) := Decoder.list Decoder.bits
  let dec' : List Bool × List Bool → Bool := fun p =>
    let q := D'.decode p.2
    let a := (decList.decode p.1).getD (encβ q.1).length []
    let v := G (a, q.1)
    decide (encPair encβ encNat q = p.2) && v.testBit (min v.size q.2)
  have hdec' : ComputableInPolyTimeWithOracle O₂ dec' (encPair encBits encBits) encBool := by
    let E := encPair encBits encBits
    have hq : ComputableInPolyTime (fun p : List Bool × List Bool => D'.decode p.2)
        E (encPair encβ encNat) :=
      D'.computableInPolyTime.comp (snd encBits encBits)
    have hb : ComputableInPolyTime (fun p : List Bool × List Bool => (D'.decode p.2).1)
        E encβ := (fst encβ encNat).comp hq
    have hblen : ComputableInPolyTime (fun p : List Bool × List Bool =>
        (encβ (D'.decode p.2).1).length) E encUnary :=
      length_bits.comp ((of_eq (encIn := encβ) (encOut := encBits) fun _ => rfl).comp hb)
    have htab : ComputableInPolyTime (fun p : List Bool × List Bool => decList.decode p.1)
        E (encList encBits) :=
      decList.computableInPolyTime.comp (fst encBits encBits)
    have hprep : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          ((decList.decode p.1).getD (encβ (D'.decode p.2).1).length [], (D'.decode p.2).1))
        E (encPair encBits encβ) :=
      (listGetDWithInput htab hblen []).prod hb
    have hval : ComputableInPolyTimeWithOracle O₂
        (fun p : List Bool × List Bool =>
          G ((decList.decode p.1).getD (encβ (D'.decode p.2).1).length [], (D'.decode p.2).1))
        E encNat := hG.preprocess hprep
    have hpost : ComputableInPolyTime
        (fun x : (List Bool × List Bool) × ℕ =>
          decide (encPair encβ encNat (D'.decode x.1.2) = x.1.2) &&
            x.2.testBit (min x.2.size (D'.decode x.1.2).2))
        (encPair E encNat) encBool := by
      let EP := encPair E encNat
      have hw : ComputableInPolyTime (fun x : (List Bool × List Bool) × ℕ => x.1.2) EP encBits :=
        (snd encBits encBits).comp (fst E encNat)
      have hq' : ComputableInPolyTime (fun x : (List Bool × List Bool) × ℕ => D'.decode x.1.2)
          EP (encPair encβ encNat) := D'.computableInPolyTime.comp hw
      have hv : ComputableInPolyTime (fun x : (List Bool × List Bool) × ℕ => x.2) EP encNat :=
        snd E encNat
      have hvSize : ComputableInPolyTime (fun x : (List Bool × List Bool) × ℕ => x.2.size)
          EP encUnary := by
        have hbits := (of_eq (encIn := encNat) (encOut := encBits) (f := Nat.bits)
          fun _ => rfl).comp hv
        simpa only [Function.comp_def, Nat.size_eq_bits_len] using length_bits_comp hbits
      have hidx := binary_min_unary' hvSize ((snd encβ encNat).comp hq')
      have hbit := binary_testBit hv hidx
      have henc1 : ComputableInPolyTime
          (fun w : List Bool => decide (encPair encβ encNat (D'.decode w) = w))
          encBits encBool := by
        have hdec1 : ComputableInPolyTime D'.decode encBits (encPair encβ encNat) :=
          D'.computableInPolyTime
        have henc' : ComputableInPolyTime (encPair encβ encNat) (encPair encβ encNat) encBits :=
          .id'
        fun_prop
      exact bool_and' (henc1.comp hw) hbit
    exact hval.map_with
      (g := fun p v => decide (encPair encβ encNat (D'.decode p.2) = p.2) &&
        v.testBit (min v.size (D'.decode p.2).2)) hpost
  refine ⟨adv', dec', hadv'_poly, hdec', fun w => ?_⟩
  have hmin : ∀ (n i : ℕ), n.testBit (min n.size i) = n.testBit i := fun n i => by
    rcases le_total i n.size with h | h
    · rw [min_eq_right h]
    · rw [min_eq_left h, Nat.testBit_eq_false_of_lt (Nat.lt_size_self n),
        Nat.testBit_eq_false_of_lt
          ((Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by decide) h))]
  constructor
  · rintro ⟨⟨b, i⟩, hbi, rfl⟩
    have hdec_eq : D'.decode (encPair encβ encNat (b, i)) = (b, i) := D'.decode_enc (b, i)
    have hblen_le : (encβ b).length ≤ (encPair encβ encNat (b, i)).length := by
      simp only [length_encPair]; omega
    have hget : (decList.decode (adv' (encPair encβ encNat (b, i)).length)).getD
        (encβ b).length [] = adv (encβ b).length := by
      rw [show adv' _ = encList encBits (advTab _) from rfl, decList.decode_enc]
      have hlt : (encβ b).length < (advTab (encPair encβ encNat (b, i)).length).length := by
        simp only [advTab, List.length_map, List.length_range]; omega
      rw [List.getD_eq_getElem _ _ hlt]
      simp [advTab]
    dsimp only [dec']
    rw [hdec_eq, hget, hGg b, hmin]
    have hbi' : (g b).testBit i = true := hbi
    simpa only [decide_true, Bool.true_and] using hbi'
  · intro hok
    dsimp only [dec'] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨henc_eq, hbit⟩
    set b := (D'.decode w).1
    set i := (D'.decode w).2
    have hblen_le : (encβ b).length ≤ w.length := by
      have h1 : (encβ (D'.decode w).1).length ≤ (encPair encβ encNat (D'.decode w)).length := by
        simp only [length_encPair]; omega
      rw [henc_eq] at h1; exact h1
    have hget : (decList.decode (adv' w.length)).getD (encβ b).length [] = adv (encβ b).length := by
      rw [show adv' w.length = encList encBits (advTab w.length) from rfl, decList.decode_enc]
      have hlt : (encβ b).length < (advTab w.length).length := by
        simp only [advTab, List.length_map, List.length_range]; omega
      rw [List.getD_eq_getElem _ _ hlt]
      simp [advTab]
    rw [hget, hGg b, hmin] at hbit
    exact ⟨(b, i), hbit, henc_eq⟩

/-- If `f : α → ℕ` reduces to `g : β → ℕ` via `CountingTuringReducible` and `encα` has a decoder,
then `bitGraph encα f ∈ PWithOracle (bitGraph encβ g) encBits`. -/
theorem bitGraph_mem_PWithOracle_of_countingTuringReducible {α β : Type}
    {encα : α ↪ List Bool} {encβ : β ↪ List Bool} {f : α → ℕ} {g : β → ℕ}
    (D : Decoder encα) (hred : CountingTuringReducible encα encβ f g) :
    bitGraph encα f ∈ PWithOracle (bitGraph encβ g) encBits := by
  obtain ⟨hf_g, hfg_comp, hfg_eq⟩ :=
    hred.exists_computableInPolyTimeWithOracle (answersBits_bitGraph encβ g)
  subst hfg_eq
  let D' := D.pair Decoder.nat
  have hval : ComputableInPolyTimeWithOracle (bitGraph encβ g)
      (fun w : List Bool => hf_g (D'.decode w).1) encBits encNat :=
    hfg_comp.preprocess ((fst encα encNat).comp D'.computableInPolyTime)
  have hpost : ComputableInPolyTime
      (fun x : List Bool × ℕ =>
        decide (encPair encα encNat (D'.decode x.1) = x.1) &&
          x.2.testBit (min x.2.size (D'.decode x.1).2))
      (encPair encBits encNat) encBool := by
    let EP := encPair encBits encNat
    have hw : ComputableInPolyTime (fun x : List Bool × ℕ => x.1) EP encBits := fst _ _
    have hq' : ComputableInPolyTime (fun x : List Bool × ℕ => D'.decode x.1)
        EP (encPair encα encNat) := D'.computableInPolyTime.comp hw
    have hv : ComputableInPolyTime (fun x : List Bool × ℕ => x.2) EP encNat := snd _ _
    have hvSize : ComputableInPolyTime (fun x : List Bool × ℕ => x.2.size) EP encUnary := by
      have hbits := (of_eq (encIn := encNat) (encOut := encBits) (f := Nat.bits)
        fun _ => rfl).comp hv
      simpa only [Function.comp_def, Nat.size_eq_bits_len] using length_bits_comp hbits
    have hidx := binary_min_unary' hvSize ((snd encα encNat).comp hq')
    have hbit := binary_testBit hv hidx
    have henc1 : ComputableInPolyTime
        (fun w : List Bool => decide (encPair encα encNat (D'.decode w) = w)) encBits encBool := by
      have hdec1 : ComputableInPolyTime D'.decode encBits (encPair encα encNat) :=
        D'.computableInPolyTime
      have henc' : ComputableInPolyTime (encPair encα encNat) (encPair encα encNat) encBits := .id'
      fun_prop
    exact bool_and' (henc1.comp hw) hbit
  refine ⟨_, hval.map_with
      (g := fun w v => decide (encPair encα encNat (D'.decode w) = w) &&
        v.testBit (min v.size (D'.decode w).2)) hpost, fun w => ?_⟩
  have hmin : ∀ (n i : ℕ), n.testBit (min n.size i) = n.testBit i := fun n i => by
    rcases le_total i n.size with h | h
    · rw [min_eq_right h]
    · rw [min_eq_left h, Nat.testBit_eq_false_of_lt (Nat.lt_size_self n),
        Nat.testBit_eq_false_of_lt
          ((Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by decide) h))]
  constructor
  · rintro ⟨⟨a, i⟩, hai, rfl⟩
    simp only [D'.decode_enc, decide_true, Bool.true_and, hmin]
    exact hai
  · intro hok
    simp only [Bool.and_eq_true, decide_eq_true_eq, hmin] at hok
    exact ⟨D'.decode w, hok.2, hok.1⟩

end CslibFrontier.Complexity
