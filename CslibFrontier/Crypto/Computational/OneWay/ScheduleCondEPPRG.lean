module

public import CslibFrontier.Crypto.Computational.OneWay.ScheduleCondEPPRGCore
public import CslibFrontier.Crypto.Computational.OneWay.Normalize
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.LinearHash
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.Pseudoentropy.WordReduction
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Primitives.PRG.NextBit
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PPT

/-!
# Schedule-Indexed Conditional Entropy-Preserving PRGs from One-Way Functions

This module proves `exists_schedule_condEPPRG`: every one-way function yields a single
deterministic polynomial-time conditional entropy-preserving generator $G$ with stretch
$\gamma \lfloor \log_2 s \rfloor$ and entropy loss $\alpha \lfloor \log_2 s \rfloor$ that is
simultaneously $(1 / s^\delta)$-pseudorandom against every PPT distinguisher indexed by any
polynomially related challenge schedule $N \mapsto \mathrm{seedOf}(N)$ with
$\mathrm{seedOf}(N) \le N \le (2 \cdot \mathrm{seedOf}(N) + 2)^{C_{\mathrm{pad}}}$.

This schedule-indexed formulation avoids signed cancellation when reducing distinguishers that only
succeed on an arbitrary infinite subset of challenge lengths $N$ (as in `ioPromiseBPP`).
-/

public section

namespace CslibFrontier.Crypto

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Cslib.BitString Filter
open Turing.MultiTapeTM ScheduleCondEPPRG
open scoped NNReal ENNReal

attribute [local fun_prop]
  ScheduleCondEPPRG.computableInPolyTime_regWidth
  ScheduleCondEPPRG.computableInPolyTime_mMax
  ScheduleCondEPPRG.computableInPolyTime_h2Rows
  ScheduleCondEPPRG.computableInPolyTime_coreSeedLen
  ScheduleCondEPPRG.computableInPolyTime_mActual
  ScheduleCondEPPRG.computableInPolyTime_l2Val
  ScheduleCondEPPRG.computableInPolyTime_l1Val

@[local fun_prop]
private theorem computableInPolyTime_pow_const {α : Type} {encode : α ↪ List Bool}
    {f : α → ℕ} (hf : ComputableInPolyTime f encode encUnary) (c : ℕ) :
    ComputableInPolyTime (fun a => f a ^ c) encode encUnary := by
  induction c with
  | zero => simpa using ComputableInPolyTime.const (encIn := encode) (encOut := encUnary) 1
  | succ c ih =>
    simpa only [pow_succ] using ComputableInPolyTime.unary_mul' ih hf

/-! ### Goldreich–Levin hybrid reduction with external challenge index `N` -/

private def spliceMatrixWord (k idx : ℕ) (h2 query : List Bool) : List Bool :=
  h2.take (idx * k) ++ query ++ h2.drop ((idx + 1) * k)

@[local fun_prop]
private theorem computableInPolyTime_spliceMatrixWord {α : Type} {encode : α ↪ List Bool}
    {k idx : α → ℕ} {h2 query : α → List Bool}
    (hk : ComputableInPolyTime k encode encUnary)
    (hidx : ComputableInPolyTime idx encode encUnary)
    (hh2 : ComputableInPolyTime h2 encode encBits)
    (hquery : ComputableInPolyTime query encode encBits) :
    ComputableInPolyTime
      (fun a => spliceMatrixWord (k a) (idx a) (h2 a) (query a)) encode encBits :=
  .bitsAppend (.bitsAppend (.bitsTakeWithInput hh2 (.unary_mul' hidx hk)) hquery)
    (.bitsDropWithInput hh2 (.unary_mul' (.unary_add' hidx (.const 1)) hk))

private def wordChallenge (k m1 idx : ℕ) (pad h1 image h2 digest r_word z_tail query : List Bool) :
    List Bool :=
  pad ++ h1 ++ LinearHash.wordHash m1 h1 image ++
    spliceMatrixWord k idx h2 query ++ digest ++ r_word ++ z_tail

@[local fun_prop]
private theorem computableInPolyTime_wordChallenge {α : Type} {encode : α ↪ List Bool}
    {k m1 idx : α → ℕ} {pad h1 image h2 digest r_word z_tail query : α → List Bool}
    (hk : ComputableInPolyTime k encode encUnary)
    (hm1 : ComputableInPolyTime m1 encode encUnary)
    (hidx : ComputableInPolyTime idx encode encUnary)
    (hpad : ComputableInPolyTime pad encode encBits)
    (hh1 : ComputableInPolyTime h1 encode encBits)
    (himage : ComputableInPolyTime image encode encBits)
    (hh2 : ComputableInPolyTime h2 encode encBits)
    (hdigest : ComputableInPolyTime digest encode encBits)
    (hr_word : ComputableInPolyTime r_word encode encBits)
    (hz_tail : ComputableInPolyTime z_tail encode encBits)
    (hquery : ComputableInPolyTime query encode encBits) :
    ComputableInPolyTime
      (fun a => wordChallenge (k a) (m1 a) (idx a) (pad a) (h1 a) (image a)
        (h2 a) (digest a) (r_word a) (z_tail a) (query a)) encode encBits :=
  .bitsAppend (.bitsAppend (.bitsAppend (.bitsAppend (.bitsAppend (.bitsAppend hpad hh1)
    (LinearHash.computableInPolyTime_wordHash hm1 hh1 himage))
    (computableInPolyTime_spliceMatrixWord hk hidx hh2 hquery)) hdigest) hr_word) hz_tail

private def wordStepPredictor (evaluate : (ℕ × List Bool) → List Bool → Bool)
    (N k m1 idx : ℕ)
    (pad h1 image h2 digest r_word pol_word z_tail coins query : List Bool) : Bool :=
  let r_bit := r_word.headD false
  let pol := pol_word.headD false
  (if evaluate (N, wordChallenge k m1 idx pad h1 image h2 digest r_word z_tail query) coins then
    r_bit
  else !r_bit) ^^ pol

@[local fun_prop]
private theorem computableInPolyTime_wordStepPredictor {α : Type} {encode : α ↪ List Bool}
    {evaluate : (ℕ × List Bool) → List Bool → Bool}
    {N k m1 idx : α → ℕ}
    {pad h1 image h2 digest r_word pol_word z_tail coins query : α → List Bool}
    (hevaluate : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => evaluate p.1 p.2)
      (encPair (encPair encUnary encBits) encBits) encBool)
    (hN : ComputableInPolyTime N encode encUnary)
    (hk : ComputableInPolyTime k encode encUnary)
    (hm1 : ComputableInPolyTime m1 encode encUnary)
    (hidx : ComputableInPolyTime idx encode encUnary)
    (hpad : ComputableInPolyTime pad encode encBits)
    (hh1 : ComputableInPolyTime h1 encode encBits)
    (himage : ComputableInPolyTime image encode encBits)
    (hh2 : ComputableInPolyTime h2 encode encBits)
    (hdigest : ComputableInPolyTime digest encode encBits)
    (hr_word : ComputableInPolyTime r_word encode encBits)
    (hpol_word : ComputableInPolyTime pol_word encode encBits)
    (hz_tail : ComputableInPolyTime z_tail encode encBits)
    (hcoins : ComputableInPolyTime coins encode encBits)
    (hquery : ComputableInPolyTime query encode encBits) :
    ComputableInPolyTime
      (fun a => wordStepPredictor evaluate (N a) (k a) (m1 a) (idx a) (pad a) (h1 a)
        (image a) (h2 a) (digest a) (r_word a) (pol_word a) (z_tail a) (coins a) (query a))
      encode encBool := by
  have heval : ComputableInPolyTime
      (fun a => evaluate (N a, wordChallenge (k a) (m1 a) (idx a) (pad a) (h1 a) (image a) (h2 a)
        (digest a) (r_word a) (z_tail a) (query a)) (coins a)) encode encBool :=
    hevaluate.comp' ((hN.prod (computableInPolyTime_wordChallenge hk hm1 hidx hpad hh1
      himage hh2 hdigest hr_word hz_tail hquery)).prod hcoins)
  have hr_bit : ComputableInPolyTime (fun a => (r_word a).headD false) encode encBool :=
    (ComputableInPolyTime.headD false).comp' hr_word
  exact ComputableInPolyTime.bool_xor.comp'
    ((heval.ite hr_bit (ComputableInPolyTime.bool_not.comp' hr_bit)).prod
      ((ComputableInPolyTime.headD (encA := encBool) false).comp' hpol_word))

/-- Coin budget for the distinguisher on input `(N, w)` with `|w| ≤ N + γ * log₂ N`. -/
private def schedCoinBudget (c_eval d_eval γ N : ℕ) : ℕ :=
  c_eval * (3 * N + γ * Nat.log 2 N + 4) ^ d_eval

@[local fun_prop]
private theorem computableInPolyTime_schedCoinBudget {α : Type} {encode : α ↪ List Bool}
    (c_eval d_eval γ : ℕ) {N : α → ℕ}
    (hN : ComputableInPolyTime N encode encUnary) :
    ComputableInPolyTime (fun a => schedCoinBudget c_eval d_eval γ (N a))
      encode encUnary := by unfold schedCoinBudget; fun_prop

private noncomputable def innerGuessInverter (g : List Bool → List Bool)
    (evaluate : (ℕ × List Bool) → List Bool → Bool)
    (d γ_core deg N k r_val j : ℕ)
    (pad h1 image r_word pol_word z_tail coins : List Bool) : ProbComp (List Bool) := do
  let h2 ← BitString.sampleList (h2Rows d γ_core k * k)
  let digest ← BitString.sampleList (l2Val d k r_val + j)
  let masks ← BitString.sampleList
    (GoldreichLevin.maskCount k (GoldreichLevin.precision deg k) * k)
  return GoldreichLevin.wordDecode g
    (wordStepPredictor evaluate N k (l1Val d k r_val) (l2Val d k r_val + j)
      pad h1 image h2 digest r_word pol_word z_tail coins)
    deg k image masks

@[local fun_prop]
private theorem isPPTOn_innerGuessInverter {α : Type} {encode : α ↪ List Bool}
    {g : List Bool → List Bool} {evaluate : (ℕ × List Bool) → List Bool → Bool}
    (d γ_core deg : ℕ)
    {N k r_val j : α → ℕ} {pad h1 image r_word pol_word z_tail coins : α → List Bool}
    (hg : ComputableInPolyTime g encBits encBits)
    (hevaluate : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => evaluate p.1 p.2)
      (encPair (encPair encUnary encBits) encBits) encBool)
    (hN : ComputableInPolyTime N encode encUnary)
    (hk : ComputableInPolyTime k encode encUnary)
    (hr_val : ComputableInPolyTime r_val encode encUnary)
    (hj : ComputableInPolyTime j encode encUnary)
    (hpad : ComputableInPolyTime pad encode encBits)
    (hh1 : ComputableInPolyTime h1 encode encBits)
    (himage : ComputableInPolyTime image encode encBits)
    (hr_word : ComputableInPolyTime r_word encode encBits)
    (hpol_word : ComputableInPolyTime pol_word encode encBits)
    (hz_tail : ComputableInPolyTime z_tail encode encBits)
    (hcoins : ComputableInPolyTime coins encode encBits) :
    IsPPTOn encode encBits (fun a => innerGuessInverter g evaluate d γ_core deg
      (N a) (k a) (r_val a) (j a) (pad a) (h1 a) (image a)
      (r_word a) (pol_word a) (z_tail a) (coins a)) := by
  unfold innerGuessInverter
  fun_prop

private noncomputable def schedStepAuxInverter (g : List Bool → List Bool) (imgLen : ℕ → ℕ)
    (seedOf : ℕ → ℕ) (evaluate : (ℕ × List Bool) → List Bool → Bool)
    (d γ_core γ c_eval d_eval deg k r_val N j : ℕ)
    (image : List Bool) : ProbComp (List Bool) := do
  let pad ← BitString.sampleList (seedOf N - coreSeedLen imgLen d γ_core k)
  let h1 ← BitString.sampleList (k * imgLen k)
  let r_word ← BitString.sampleList 1
  let pol_word ← BitString.sampleList 1
  let z_tail ← BitString.sampleList (mActual d γ k (seedOf N) - (j + 1))
  let coins ← BitString.sampleList (schedCoinBudget c_eval d_eval γ N)
  innerGuessInverter g evaluate d γ_core deg N k r_val j pad h1 image r_word pol_word z_tail coins

@[local fun_prop]
private theorem isPPTOn_schedStepAuxInverter {α : Type} {encode : α ↪ List Bool}
    {g : List Bool → List Bool} {imgLen seedOf : ℕ → ℕ}
    {evaluate : (ℕ × List Bool) → List Bool → Bool}
    (d γ_core γ c_eval d_eval deg : ℕ)
    {k r_val N j : α → ℕ} {image : α → List Bool}
    (hg : ComputableInPolyTime g encBits encBits)
    (himgLen : ComputableInPolyTime imgLen encUnary encUnary)
    (hseedOf : ComputableInPolyTime seedOf encUnary encUnary)
    (hevaluate : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => evaluate p.1 p.2)
      (encPair (encPair encUnary encBits) encBits) encBool)
    (hk : ComputableInPolyTime k encode encUnary)
    (hr_val : ComputableInPolyTime r_val encode encUnary)
    (hN : ComputableInPolyTime N encode encUnary)
    (hj : ComputableInPolyTime j encode encUnary)
    (himage : ComputableInPolyTime image encode encBits) :
    IsPPTOn encode encBits (fun a => schedStepAuxInverter g imgLen seedOf evaluate d γ_core γ
      c_eval d_eval deg (k a) (r_val a) (N a) (j a) (image a)) := by
  unfold schedStepAuxInverter
  fun_prop

private noncomputable def schedCondInverter (g : List Bool → List Bool) (imgLen : ℕ → ℕ)
    (seedOf : ℕ → ℕ) (evaluate : (ℕ × List Bool) → List Bool → Bool)
    (d γ_core γ c_eval d_eval deg C_pad : ℕ) : Inverter := fun k image => do
  let r_val ← ProbComp.sampleDyadicIndex (k + 1)
  let N ← ProbComp.sampleDyadicIndex ((2 * coreSeedLen imgLen d γ_core (k + 1) + 2) ^ C_pad)
  let j ← ProbComp.sampleDyadicIndex (mActual d γ k (seedOf N))
  schedStepAuxInverter g imgLen seedOf evaluate d γ_core γ c_eval d_eval deg k r_val N j image

private theorem isPPT_schedCondInverter {g : List Bool → List Bool} {imgLen seedOf : ℕ → ℕ}
    {evaluate : (ℕ × List Bool) → List Bool → Bool}
    (hg : ComputableInPolyTime g encBits encBits)
    (himgLen : ComputableInPolyTime imgLen encUnary encUnary)
    (hseedOf : ComputableInPolyTime seedOf encUnary encUnary)
    (hevaluate : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => evaluate p.1 p.2)
      (encPair (encPair encUnary encBits) encBits) encBool)
    (d γ_core γ c_eval d_eval deg C_pad : ℕ) :
    IsPPT encBits
      (schedCondInverter g imgLen seedOf evaluate d γ_core γ c_eval d_eval deg C_pad) := by
  unfold schedCondInverter
  fun_prop

/-! ### Hybrid analysis parameterized by external index `N` and seed length `n = seedOf N` -/

private def stepPredictor (evaluate : (ℕ × List Bool) → List Bool → Bool)
    (N k imgLen_k d γ_core r_val j : ℕ)
    (pad h1 r_word pol_word z_tail coins : List Bool)
    (image : BitString imgLen_k)
    (rows : Fin (h2Rows d γ_core k) → BitString k)
    (digest : BitString (l2Val d k r_val + j))
    (query : BitString k) : Bool :=
  wordStepPredictor evaluate N k (l1Val d k r_val) (l2Val d k r_val + j)
    pad h1 (List.ofFn image)
    (List.ofFn ((blocksEquiv (m := h2Rows d γ_core k) (k := k)).symm rows))
    (List.ofFn digest) r_word pol_word z_tail coins (List.ofFn query)

private theorem eval_innerGuessInverter {k imgLen_k : ℕ}
    (g : List Bool → List Bool) (f : BitString k → BitString imgLen_k)
    (hf : ∀ x : BitString k, g (List.ofFn x) = List.ofFn (f x))
    (evaluate : (ℕ × List Bool) → List Bool → Bool)
    (d γ_core deg N r_val j : ℕ)
    (pad h1 r_word pol_word z_tail coins : List Bool) (image : BitString imgLen_k) :
    ProbComp.eval (innerGuessInverter g evaluate d γ_core deg N k r_val j
        pad h1 (List.ofFn image) r_word pol_word z_tail coins) =
      (Pseudoentropy.guessInverter f
        (stepPredictor evaluate N k imgLen_k d γ_core r_val j pad h1 r_word pol_word z_tail coins
          image)
        (PMF.uniformOfFintype (Fin (h2Rows d γ_core k) → BitString k))
        (GoldreichLevin.precision deg k) image).map List.ofFn := by
  have hmatrix : uniformList (h2Rows d γ_core k * k) =
      (PMF.uniformOfFintype (Fin (h2Rows d γ_core k) → BitString k)).map
        (fun rows => List.ofFn ((blocksEquiv (m := h2Rows d γ_core k) (k := k)).symm rows)) := by
    rw [uniformList,
      ← PMF.uniformOfFintype_map_equiv (blocksEquiv (m := h2Rows d γ_core k) (k := k)).symm,
      PMF.map_comp]
    rfl
  have hfunction : (fun bits : BitString k => g (List.ofFn bits)) =
      (List.ofFn : BitString imgLen_k → List Bool) ∘ f := funext hf
  have hdecode (predictor : List Bool → Bool) :
      (uniformList (GoldreichLevin.maskCount k (GoldreichLevin.precision deg k) * k)).bind
        (fun masks => PMF.pure (GoldreichLevin.wordDecode g predictor deg k
          (List.ofFn image) masks)) =
      (GoldreichLevin.invertFixed f (fun query => predictor (List.ofFn query))
        (GoldreichLevin.maskCount k (GoldreichLevin.precision deg k)) image).map List.ofFn := by
    change (uniformList _).map (GoldreichLevin.wordDecode g predictor deg k (List.ofFn image)) = _
    rw [GoldreichLevin.uniform_wordDecode, hfunction,
      GoldreichLevin.invertFixed_comp_injective f List.ofFn (fun _ _ h => List.ofFn_inj.mp h)]
  simp only [innerGuessInverter, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList]
  simp_rw [hdecode, hmatrix]
  simp only [pmf_norm, uniformList, Pseudoentropy.guessInverter]
  rfl

private theorem spliceMatrixWord_eq_ofFn_update {m k : ℕ} (rows : Fin m → BitString k)
    (idx : Fin m) (query : BitString k) :
    spliceMatrixWord k idx.val
        (List.ofFn ((blocksEquiv (m := m) (k := k)).symm rows)) (List.ofFn query) =
      List.ofFn ((blocksEquiv (m := m) (k := k)).symm (Function.update rows idx query)) := by
  have hidx_le : (idx.val + 1) * k ≤ m * k := Nat.mul_le_mul_right k idx.isLt
  have htake_len : (List.take (idx.val * k) (List.ofFn (blocksEquiv.symm rows))).length =
      idx.val * k := by
    simp only [List.length_take, List.length_ofFn]; rw [Nat.add_mul, one_mul] at hidx_le; omega
  refine List.ext_getElem (by
    simp only [spliceMatrixWord, List.length_append, List.length_take, List.length_drop,
      List.length_ofFn]
    rw [Nat.add_mul, one_mul] at hidx_le ⊢; omega) fun p hp₁ hp₂ => ?_
  rw [List.length_ofFn] at hp₂
  let q := finProdFinEquiv.symm ⟨p, hp₂⟩
  have hp_eq : p = q.1.val * k + q.2.val := by
    have := congrArg Fin.val (finProdFinEquiv.apply_symm_apply ⟨p, hp₂⟩)
    simpa only [q, finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm] using this.symm
  simp only [List.getElem_ofFn, blocksEquiv_symm_apply, spliceMatrixWord]
  rcases lt_trichotomy q.1.val idx.val with hlt | heq | hgt
  · have hlt_p : p < idx.val * k := by
      have : (q.1.val + 1) * k ≤ idx.val * k := Nat.mul_le_mul_right k hlt
      rw [Nat.add_mul, one_mul] at this; have := q.2.isLt; omega
    rw [List.getElem_append_left (by simp only [List.length_append, htake_len]; omega),
      List.getElem_append_left (by omega), List.getElem_take, List.getElem_ofFn,
      blocksEquiv_symm_apply, Function.update_of_ne (Fin.ne_of_val_ne hlt.ne)]
  · rw [List.getElem_append_left (by
        simp only [List.length_append, htake_len, List.length_ofFn, hp_eq, heq]; have := q.2.isLt
        omega),
      List.getElem_append_right (by simp only [htake_len, hp_eq, heq]; exact Nat.le_add_right _ _),
      List.getElem_ofFn, show Function.update rows idx query q.1 = query by
        rw [Fin.ext heq, Function.update_self]]
    refine congrArg query (Fin.ext ?_)
    change p - (List.take (idx.val * k) (List.ofFn (blocksEquiv.symm rows))).length = q.2.val
    rw [htake_len, hp_eq, heq, add_tsub_cancel_left]
  · have hge_p : (idx.val + 1) * k ≤ p :=
      (Nat.mul_le_mul_right k hgt).trans (by rw [hp_eq]; exact Nat.le_add_right _ _)
    have hmid_len :
        (List.take (idx.val * k) (List.ofFn (blocksEquiv.symm rows)) ++ List.ofFn query).length =
          (idx.val + 1) * k := by
      rw [List.length_append, htake_len, List.length_ofFn, Nat.add_mul, one_mul]
    rw [List.getElem_append_right (by rw [hmid_len]; exact hge_p), List.getElem_drop,
      List.getElem_ofFn, blocksEquiv_symm_apply, Function.update_of_ne (Fin.ne_of_val_ne hgt.ne')]
    exact congrArg (fun x : Fin (m * k) =>
      rows (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2)
      (Fin.ext (by dsimp only; rw [hmid_len]; exact Nat.add_sub_of_le hge_p))

private theorem update_comp_castLE_of_eq {c2 m_pre : ℕ} {α : Type*}
    (rows : Fin c2 → α) (idx : Fin c2) (query : α)
    (hlen : m_pre ≤ c2) (hidx : m_pre = idx.val) :
    Function.update rows idx query ∘ Fin.castLE hlen = rows ∘ Fin.castLE hlen := by
  funext i
  simp only [Function.comp_apply]
  have hne : (Fin.castLE hlen i).val ≠ idx.val := by
    simp only [Fin.val_castLE, ← hidx]
    exact ne_of_lt i.isLt
  exact Function.update_of_ne (Fin.ne_of_val_ne hne) _ _

private theorem sum_bool_agreement_eq {k : ℕ} (evalBit : BitString k → Bool → Bool)
    (x : BitString k) :
    (∑ r_bit : Bool, (PMF.uniformOfFintype Bool r_bit).toReal *
      (2 * GoldreichLevin.agreement
        (fun query => if evalBit query r_bit then r_bit else !r_bit) x - 1)) =
    2 * ((((PMF.uniformOfFintype (BitString k)).map
          (fun query => evalBit query (x ⬝ᵥ query))) true).toReal -
        (((PMF.uniformOfFintype (BitString k)).bind fun query =>
          (PMF.uniformOfFintype Bool).map (evalBit query)) true).toReal) := by
  have hsum :
      ∑ r_bit : Bool, (PMF.uniformOfFintype Bool r_bit).toReal *
        GoldreichLevin.agreement (fun query => if evalBit query r_bit then r_bit else !r_bit) x =
      1 / 2 +
        (((PMF.uniformOfFintype (BitString k)).map
          (fun query => evalBit query (x ⬝ᵥ query))) true).toReal -
        (((PMF.uniformOfFintype (BitString k)).bind fun query =>
          (PMF.uniformOfFintype Bool).map (evalBit query)) true).toReal := by
    refine Eq.symm <| (PRG.toReal_bind_guessOfDistinguisher (PMF.uniformOfFintype (BitString k))
      (fun query => x ⬝ᵥ query) (fun query b => PMF.pure (evalBit query b))).symm.trans ?_
    simp only [pmf_norm, GoldreichLevin.agreement_eq_probability, PRG.guessOfDistinguisher,
      PMF.map, beq_eq_decide]
    rw [PMF.bind_comm, PMF.bind_apply_toReal]
  simp_rw [mul_sub, mul_one, mul_left_comm _ (2 : ℝ)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, PMF.sum_toReal, hsum]
  ring

private theorem cond_xor_eq (b r_bit pol : Bool) :
    ((if b then r_bit else !r_bit) ^^ pol) = (if (b ^^ pol) then r_bit else !r_bit) := by
  cases b <;> cases r_bit <;> cases pol <;> rfl

private theorem sum_mul_sum_mul_sum_comm {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (wa : α → ℝ) (wb : β → ℝ) (wc : γ → ℝ) (f : α → β → γ → ℝ) :
    (∑ a : α, wa a * ∑ b : β, wb b * ∑ c : γ, wc c * f a b c) =
    ∑ c : γ, wc c * ∑ a : α, wa a * ∑ b : β, wb b * f a b c := by
  simp_rw [Finset.mul_sum]
  trans (∑ a : α, ∑ c : γ, ∑ b : β, wa a * (wb b * (wc c * f a b c)))
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => by ring

private noncomputable def fiberErr (deg k m2 fibCard : ℕ) : ℝ :=
  1 / (GoldreichLevin.precision deg k : ℝ) +
    if m2 = 0 then 0 else 2 * Real.sqrt ((2 : ℝ) ^ m2 / fibCard)

private noncomputable def stepWordEval {k imgLen_k : ℕ}
    (f : BitString k → BitString imgLen_k) (x₀ : BitString k)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (pol : Bool)
    (N d γ_core r_val j : ℕ) (pad h1 z_tail coins : List Bool)
    (hlen : l2Val d k r_val + j ≤ h2Rows d γ_core k)
    (rows : Fin (h2Rows d γ_core k) → BitString k) (x : BitString k) (b : Bool) : Bool :=
  (evaluate (N, pad ++ h1 ++ LinearHash.wordHash (l1Val d k r_val) h1 (List.ofFn (f x₀)) ++
    List.ofFn ((blocksEquiv (m := h2Rows d γ_core k) (k := k)).symm rows) ++
    List.ofFn (LinearHash.hash (rows ∘ Fin.castLE hlen) x) ++ [b] ++ z_tail) coins) ^^ pol

private noncomputable def stepGuessHit {k imgLen_k : ℕ}
    (f : BitString k → BitString imgLen_k) (x₀ : BitString k)
    (evaluate : (ℕ × List Bool) → List Bool → Bool)
    (N d γ_core r_val j deg : ℕ) (pad h1 z_tail coins : List Bool) (r_bit pol : Bool) : PMF Bool :=
  (Pseudoentropy.guessInverter f
    (stepPredictor evaluate N k imgLen_k d γ_core r_val j pad h1 [r_bit] [pol]
      z_tail coins (f x₀))
    (PMF.uniformOfFintype (Fin (h2Rows d γ_core k) → BitString k))
    (GoldreichLevin.precision deg k) (f x₀)).map (fun z => f z == f x₀)

private noncomputable def fiberStepDist {k imgLen_k : ℕ}
    (f : BitString k → BitString imgLen_k) (x₀ : BitString k)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (pol : Bool)
    (N d γ_core r_val j : ℕ) (pad h1 z_tail coins : List Bool)
    (hidx_lt : l2Val d k r_val + j < h2Rows d γ_core k) (real : Bool) : PMF Bool :=
  have : Nonempty {x : BitString k // f x = f x₀} := ⟨⟨x₀, rfl⟩⟩
  (PMF.uniformOfFintype (Fin (h2Rows d γ_core k) → BitString k)).bind fun rows =>
    (PMF.uniformOfFintype {x : BitString k // f x = f x₀}).bind fun x =>
      let body b := stepWordEval f x₀ evaluate pol N d γ_core r_val j pad h1 z_tail coins
        hidx_lt.le rows x.val b
      if real then PMF.pure (body (x.val ⬝ᵥ rows ⟨l2Val d k r_val + j, hidx_lt⟩))
      else (PMF.uniformOfFintype Bool).map body

private theorem fiber_step_diff_le {k imgLen_k : ℕ}
    (f : BitString k → BitString imgLen_k) (x₀ : BitString k)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (pol : Bool)
    (N d γ_core r_val j deg : ℕ)
    (pad h1 z_tail coins : List Bool)
    (hidx_lt : l2Val d k r_val + j < h2Rows d γ_core k) :
    2 * ((fiberStepDist f x₀ evaluate pol N d γ_core r_val j pad h1 z_tail coins hidx_lt true
            true).toReal -
          (fiberStepDist f x₀ evaluate pol N d γ_core r_val j pad h1 z_tail coins hidx_lt false
            true).toReal) ≤
      fiberErr deg k (l2Val d k r_val) (Nat.card {x : BitString k // f x = f x₀}) +
      2 ^ (j + 1) *
        ∑ r_bit : Bool, (PMF.uniformOfFintype Bool r_bit).toReal *
          (stepGuessHit f x₀ evaluate N d γ_core r_val j deg pad h1 z_tail coins r_bit pol
            true).toReal := by
  have : Nonempty {x : BitString k // f x = f x₀} := ⟨⟨x₀, rfl⟩⟩
  let hlen : l2Val d k r_val + j ≤ h2Rows d γ_core k := hidx_lt.le
  let c2 := h2Rows d γ_core k
  let idx : Fin c2 := ⟨l2Val d k r_val + j, hidx_lt⟩
  let evalBit (rows : Fin c2 → BitString k) (x query : BitString k) (b : Bool) : Bool :=
    (evaluate (N, wordChallenge k (l1Val d k r_val) (l2Val d k r_val + j) pad h1
      (List.ofFn (f x₀)) (List.ofFn ((blocksEquiv (m := c2) (k := k)).symm rows))
      (List.ofFn (LinearHash.hash (rows ∘ Fin.castLE hlen) x)) [b] z_tail
      (List.ofFn query)) coins) ^^ pol
  have hupd (rows : Fin c2 → BitString k) (query x : BitString k) (b : Bool) :
      stepWordEval f x₀ evaluate pol N d γ_core r_val j pad h1 z_tail coins hlen
        (Function.update rows idx query) x b = evalBit rows x query b := by
    simp only [stepWordEval, evalBit, wordChallenge,
      (spliceMatrixWord_eq_ofFn_update rows idx query).symm,
      update_comp_castLE_of_eq rows idx query hlen rfl]
    rfl
  have hp_real : fiberStepDist f x₀ evaluate pol N d γ_core r_val j pad h1 z_tail coins
        hidx_lt true =
      (PMF.uniformOfFintype (Fin c2 → BitString k)).bind fun rows =>
        (PMF.uniformOfFintype {x : BitString k // f x = f x₀}).bind fun x =>
          (PMF.uniformOfFintype (BitString k)).map fun query =>
            evalBit rows x.val query (x.val ⬝ᵥ query) := by
    dsimp only [fiberStepDist]; rw [PMF.bind_uniformOfFintype_update idx]
    pmf_swap with rows x query
    simp only [ite_true, hupd]
    exact congrArg (fun v => PMF.pure (evalBit rows x.val query (x.val ⬝ᵥ v)))
      (Function.update_self idx query rows)
  have hp_rand : fiberStepDist f x₀ evaluate pol N d γ_core r_val j pad h1 z_tail coins
        hidx_lt false =
      (PMF.uniformOfFintype (Fin c2 → BitString k)).bind fun rows =>
        (PMF.uniformOfFintype {x : BitString k // f x = f x₀}).bind fun x =>
          (PMF.uniformOfFintype (BitString k)).bind fun query =>
            (PMF.uniformOfFintype Bool).map (evalBit rows x.val query) := by
    dsimp only [fiberStepDist]; rw [PMF.bind_uniformOfFintype_update idx]
    pmf_swap with rows x query
    simp only [Bool.false_eq_true, ite_false, hupd]
  have hpred_eq (r_bit : Bool) (rows : Fin c2 → BitString k) (x : BitString k) :
      (fun query => if evalBit rows x query r_bit then r_bit else !r_bit) =
      stepPredictor evaluate N k imgLen_k d γ_core r_val j pad h1 [r_bit] [pol]
        z_tail coins (f x₀) rows (LinearHash.hash (rows ∘ Fin.castLE hlen) x) :=
    funext fun query => by
      simp only [stepPredictor, wordStepPredictor, evalBit, cond_xor_eq, List.headD_cons]
  rw [hp_real, hp_rand, PMF.bind_apply_toReal, PMF.bind_apply_toReal, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine le_trans (le_of_eq ?_) (PMF.sum_le_affine (PMF.uniformOfFintype Bool) fun r_bit =>
    Pseudoentropy.matrix_fiber_correlation_le f (f x₀) hlen
      (stepPredictor evaluate N k imgLen_k d γ_core r_val j pad h1 [r_bit] [pol] z_tail coins
        (f x₀))
      (GoldreichLevin.precision deg k) (GoldreichLevin.precision_pos deg k))
  refine (Finset.sum_congr rfl fun rows _ => ?_).trans (sum_mul_sum_mul_sum_comm _ _ _ _)
  rw [PMF.bind_apply_toReal, PMF.bind_apply_toReal, ← mul_sub, ← Finset.sum_sub_distrib,
    mul_left_comm, Finset.mul_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun x _ => ?_)
  rw [← mul_sub, mul_left_comm, ← sum_bool_agreement_eq (evalBit rows x.val) x.val]
  simp_rw [hpred_eq _ rows x.val]

private theorem ofFn_hash_castLE_succ {k c2 w : ℕ} (rows : Fin c2 → BitString k) (x : BitString k)
    (hlen : w ≤ c2) (hidx_lt : w < c2) :
    List.ofFn (LinearHash.hash (rows ∘ Fin.castLE (Nat.succ_le_of_lt hidx_lt)) x) =
      List.ofFn (LinearHash.hash (rows ∘ Fin.castLE hlen) x) ++ [x ⬝ᵥ rows ⟨w, hidx_lt⟩] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  refine congrArg₂ (· ++ ·) rfl ?_
  simp only [LinearHash.hash, Function.comp_apply, dotProduct_comm]
  rfl

private theorem uniformList_one_eq :
    BitString.uniformList 1 = (PMF.uniformOfFintype Bool).map (fun b => [b]) := by
  rw [BitString.uniformList_succ 0, BitString.uniformList_zero]
  simp only [pmf_norm]
  rfl

private theorem le_two_mul_sum_uniformOfFintype_bool (G : Bool → ℝ) (hG : ∀ p, 0 ≤ G p)
    (pol : Bool) :
    G pol ≤ 2 * ∑ p : Bool, (PMF.uniformOfFintype Bool p).toReal * G p := by
  have hle : (PMF.uniformOfFintype Bool pol).toReal * G pol ≤
      ∑ p : Bool, (PMF.uniformOfFintype Bool p).toReal * G p :=
    Finset.single_le_sum (fun p _ => mul_nonneg ENNReal.toReal_nonneg (hG p)) (Finset.mem_univ pol)
  rw [uniformOfFintype_bool_toReal] at hle
  linarith

private noncomputable def fiberHybridAcceptDist {k imgLen_k : ℕ}
    (f : BitString k → BitString imgLen_k) (x₀ : BitString k)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (pol : Bool)
    (N d γ_core r_val padLen m coinLen j : ℕ)
    (hlen : l2Val d k r_val + j ≤ h2Rows d γ_core k) : PMF Bool :=
  have : Nonempty {x : BitString k // f x = f x₀} := ⟨⟨x₀, rfl⟩⟩
  do
    let pad ← BitString.uniformList padLen
    let h1 ← BitString.uniformList (k * imgLen_k)
    let z_tail ← BitString.uniformList (m - j)
    let coins ← BitString.uniformList coinLen
    let rows ← PMF.uniformOfFintype (Fin (h2Rows d γ_core k) → BitString k)
    (PMF.uniformOfFintype {x : BitString k // f x = f x₀}).map fun x =>
      (evaluate (N, pad ++ h1 ++
        LinearHash.wordHash (l1Val d k r_val) h1 (List.ofFn (f x₀)) ++
        List.ofFn ((blocksEquiv (m := h2Rows d γ_core k) (k := k)).symm rows) ++
        List.ofFn (LinearHash.hash (rows ∘ Fin.castLE hlen) x.val) ++ z_tail) coins) ^^ pol

private theorem eval_schedStepAuxInverter_map_eq (g : List Bool → List Bool) (imgLen : ℕ → ℕ)
    (seedOf : ℕ → ℕ) {k : ℕ} (f : BitString k → BitString (imgLen k))
    (hf : ∀ x : BitString k, g (List.ofFn x) = List.ofFn (f x))
    (x₀ : BitString k)
    (evaluate : (ℕ × List Bool) → List Bool → Bool)
    (d γ_core γ c_eval d_eval deg r_val N j : ℕ) :
    let n := seedOf N
    let padLen := n - coreSeedLen imgLen d γ_core k
    let m := mActual d γ k n
    let coinLen := schedCoinBudget c_eval d_eval γ N
    let Aux := BitString padLen × BitString (k * imgLen k) × BitString (m - (j + 1)) ×
      BitString coinLen
    (ProbComp.eval (schedStepAuxInverter g imgLen seedOf evaluate d γ_core γ c_eval d_eval deg
      k r_val N j (List.ofFn (f x₀)))).map (fun w => decide (g w = List.ofFn (f x₀))) =
    (PMF.uniformOfFintype Aux).bind fun a =>
      (PMF.uniformOfFintype Bool).bind fun r_bit =>
        (PMF.uniformOfFintype Bool).bind fun p =>
          stepGuessHit f x₀ evaluate N d γ_core r_val j deg
            (List.ofFn a.1) (List.ofFn a.2.1) (List.ofFn a.2.2.1) (List.ofFn a.2.2.2) r_bit p := by
  intro n padLen m coinLen Aux
  simp only [schedStepAuxInverter, ProbComp.eval_bind, BitString.eval_sampleList, PMF.map_bind,
    uniformList_one_eq, PMF.bind_map, Function.comp_def]
  simp only [Aux, BitString.uniformList, ← PMF.uniformOfFintype_prod, pmf_norm]
  pmf_swap with pad h1 z_tail coins r_bit p
  rw [eval_innerGuessInverter g f hf, PMF.map_comp]
  congr 1; funext z
  simp only [Function.comp_apply, hf z, List.ofFn_inj, beq_eq_decide]

private theorem two_mul_bind_sub_toReal_le {α : Type*} [Fintype α]
    (μ : PMF α) (p₁ p₂ : α → PMF Bool) (C W : ℝ) (G : α → ℝ)
    (hpoint : ∀ a, μ a ≠ 0 →
      2 * ((p₁ a true).toReal - (p₂ a true).toReal) ≤ C + W * G a) :
    2 * (((μ.bind p₁) true).toReal - ((μ.bind p₂) true).toReal) ≤
      C + W * ∑ a : α, (μ a).toReal * G a := by
  simp only [PMF.bind_apply_toReal, ← Finset.sum_sub_distrib, Finset.mul_sum, ← mul_sub,
    mul_left_comm (2 : ℝ)]
  rw [← Finset.mul_sum]
  refine (Finset.sum_le_sum fun a _ => ?_).trans_eq (PMF.sum_affine μ C W G)
  by_cases ha : μ a = 0
  · simp only [ha, ENNReal.toReal_zero, zero_mul, le_refl]
  · exact mul_le_mul_of_nonneg_left (hpoint a ha) ENNReal.toReal_nonneg

private theorem fiberHybrid_step_le (g : List Bool → List Bool) (imgLen : ℕ → ℕ) (seedOf : ℕ → ℕ)
    {k : ℕ} (f : BitString k → BitString (imgLen k))
    (hf : ∀ x : BitString k, g (List.ofFn x) = List.ofFn (f x))
    (x₀ : BitString k)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (pol : Bool)
    (d γ_core γ c_eval d_eval deg r_val N j : ℕ)
    (hj : j < mActual d γ k (seedOf N))
    (hlen : l2Val d k r_val + j ≤ h2Rows d γ_core k)
    (hidx_lt : l2Val d k r_val + j < h2Rows d γ_core k) :
    let n := seedOf N
    let padLen := n - coreSeedLen imgLen d γ_core k
    let m := mActual d γ k n
    let coinLen := schedCoinBudget c_eval d_eval γ N
    2 * ((fiberHybridAcceptDist f x₀ evaluate pol N d γ_core r_val padLen m coinLen (j + 1)
          (Nat.succ_le_of_lt hidx_lt) true).toReal -
        (fiberHybridAcceptDist f x₀ evaluate pol N d γ_core r_val padLen m coinLen j
          hlen true).toReal) ≤
      1 / (GoldreichLevin.precision deg k : ℝ) +
      (if l2Val d k r_val = 0 then 0 else
        2 * Real.sqrt ((2 : ℝ) ^ (l2Val d k r_val) / Nat.card {x : BitString k // f x = f x₀})) +
      2 ^ (j + 2) *
        (((ProbComp.eval (schedStepAuxInverter g imgLen seedOf evaluate d γ_core γ c_eval d_eval
          deg k r_val N j (List.ofFn (f x₀)))).map
            (fun w => decide (g w = List.ofFn (f x₀)))) true).toReal := by
  intro n padLen m coinLen
  let Aux := BitString padLen × BitString (k * imgLen k) × BitString (m - (j + 1)) ×
    BitString coinLen
  let stepD (real : Bool) (a : Aux) : PMF Bool :=
    fiberStepDist f x₀ evaluate pol N d γ_core r_val j
      (List.ofFn a.1) (List.ofFn a.2.1) (List.ofFn a.2.2.1) (List.ofFn a.2.2.2) hidx_lt real
  let invHit (a : Aux) (r_bit p : Bool) : PMF Bool :=
    stepGuessHit f x₀ evaluate N d γ_core r_val j deg
      (List.ofFn a.1) (List.ofFn a.2.1) (List.ofFn a.2.2.1) (List.ofFn a.2.2.2) r_bit p
  have hsucc_eq :
      fiberHybridAcceptDist f x₀ evaluate pol N d γ_core r_val padLen m coinLen (j + 1)
        (Nat.succ_le_of_lt hidx_lt) = (PMF.uniformOfFintype Aux).bind (stepD true) := by
    simp only [pmf_norm, fiberHybridAcceptDist, Aux, stepD, fiberStepDist, stepWordEval,
      ↓reduceIte, ← PMF.uniformOfFintype_prod, BitString.uniformList]
    pmf_swap with pad h1 z_tail coins rows x
    simp only [List.append_assoc]
    exact congrArg (fun s => PMF.pure (evaluate (N, List.ofFn pad ++ (List.ofFn h1 ++
      (LinearHash.wordHash (l1Val d k r_val) (List.ofFn h1) (List.ofFn (f x₀)) ++
        (List.ofFn ((blocksEquiv (m := h2Rows d γ_core k) (k := k)).symm rows) ++ s))))
      (List.ofFn coins) ^^ pol))
      ((congrArg (· ++ List.ofFn z_tail)
        (ofFn_hash_castLE_succ rows x.val hlen hidx_lt)).trans (List.append_assoc _ _ _))
  have hcurr_eq :
      fiberHybridAcceptDist f x₀ evaluate pol N d γ_core r_val padLen m coinLen j hlen =
      (PMF.uniformOfFintype Aux).bind (stepD false) := by
    have hm_sub : m - j = (m - (j + 1)) + 1 := by dsimp [m, n]; omega
    unfold fiberHybridAcceptDist
    rw [hm_sub, BitString.uniformList_succ]
    simp only [pmf_norm, Aux, stepD, fiberStepDist, stepWordEval, Bool.false_eq_true, ↓reduceIte,
      ← PMF.uniformOfFintype_prod, BitString.uniformList]
    pmf_swap with pad h1 z_tail coins rows x b
    simp only [List.append_assoc, List.singleton_append]
  rw [hsucc_eq, hcurr_eq]
  let C : ℝ := fiberErr deg k (l2Val d k r_val) (Nat.card {x : BitString k // f x = f x₀})
  refine (two_mul_bind_sub_toReal_le (PMF.uniformOfFintype Aux) (stepD true) (stepD false)
    C ((2 : ℝ) ^ (j + 2))
    (fun a => ∑ r_bit : Bool, (PMF.uniformOfFintype Bool r_bit).toReal *
      ∑ p : Bool, (PMF.uniformOfFintype Bool p).toReal * (invHit a r_bit p true).toReal)
    fun a _ => ?_).trans_eq ?_
  · have hfib := fiber_step_diff_le f x₀ evaluate pol N d γ_core r_val j deg
      (List.ofFn a.1) (List.ofFn a.2.1) (List.ofFn a.2.2.1) (List.ofFn a.2.2.2) hidx_lt
    have hsum_le :
        (∑ r_bit : Bool, (PMF.uniformOfFintype Bool r_bit).toReal *
          (invHit a r_bit pol true).toReal) ≤
        2 * ∑ r_bit : Bool, (PMF.uniformOfFintype Bool r_bit).toReal *
          ∑ p : Bool, (PMF.uniformOfFintype Bool p).toReal * (invHit a r_bit p true).toReal := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r_bit _ => ?_
      have hbool := le_two_mul_sum_uniformOfFintype_bool
        (fun p => (invHit a r_bit p true).toReal) (fun _ => ENNReal.toReal_nonneg) pol
      have := mul_le_mul_of_nonneg_left hbool
        (ENNReal.toReal_nonneg : 0 ≤ (PMF.uniformOfFintype Bool r_bit).toReal)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (j + 1))
    have hpow : (2 : ℝ) ^ (j + 2) = (2 : ℝ) ^ (j + 1) * 2 := by ring
    rw [← mul_assoc, ← hpow] at hmul
    dsimp only [stepD, C, invHit] at hfib hmul ⊢
    linarith
  · rw [eval_schedStepAuxInverter_map_eq g imgLen seedOf f hf x₀ evaluate d γ_core γ c_eval
      d_eval deg r_val N j]
    simp only [C, fiberErr, invHit, PMF.bind_apply_toReal]
    rfl

private theorem sum_le_mul_sampleDyadicIndex {α : Type} (bound : ℕ) (s : Finset ℕ)
    (hs : s ⊆ Finset.range (dyadicSize bound)) (P : ℕ → ProbComp α) (E : α → Bool) :
    ∑ j ∈ s, (((ProbComp.eval (P j)).map E) true).toReal ≤
      (dyadicSize bound : ℝ) *
        (((ProbComp.eval (do let j ← ProbComp.sampleDyadicIndex bound; P j)).map E)
          true).toReal := by
  have hpos : (0 : ℝ) < dyadicSize bound := Nat.cast_pos.mpr (dyadicSize_pos bound)
  simp only [pmf_norm, ProbComp.eval_sampleDyadicIndex, PMF.bind_apply_toReal,
    PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  rw [Fin.sum_univ_eq_sum_range fun j => (((ProbComp.eval (P j)).map E) true).toReal]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => ENNReal.toReal_nonneg

private theorem single_le_mul_sampleDyadicIndex {α : Type} (bound i : ℕ) (hi : i ≤ bound)
    (P : ℕ → ProbComp α) (E : α → Bool) :
    (((ProbComp.eval (P i)).map E) true).toReal ≤
      (dyadicSize bound : ℝ) *
        (((ProbComp.eval (do let j ← ProbComp.sampleDyadicIndex bound; P j)).map E)
          true).toReal := by
  simpa only [Finset.sum_singleton] using sum_le_mul_sampleDyadicIndex bound {i}
    (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (lt_of_le_of_lt hi (lt_dyadicSize _))))
    P E

private theorem sum_range_le_mul_sampleDyadicIndex {α : Type} (bound : ℕ)
    (P : ℕ → ProbComp α) (E : α → Bool) :
    ∑ j ∈ Finset.range bound, (((ProbComp.eval (P j)).map E) true).toReal ≤
      (dyadicSize bound : ℝ) *
        (((ProbComp.eval (do let j ← ProbComp.sampleDyadicIndex bound; P j)).map E)
          true).toReal :=
  sum_le_mul_sampleDyadicIndex bound (Finset.range bound)
    (Finset.range_mono (lt_dyadicSize bound).le) P E

private theorem fiberHybrid_total_le (g : List Bool → List Bool) (imgLen : ℕ → ℕ) (seedOf : ℕ → ℕ)
    {k : ℕ} (f : BitString k → BitString (imgLen k))
    (hf : ∀ x : BitString k, g (List.ofFn x) = List.ofFn (f x))
    (x₀ : BitString k)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (pol : Bool)
    (d γ_core γ c_eval d_eval deg C_pad r_val N : ℕ)
    (hr_le : r_val ≤ k + 1)
    (hN_le : N ≤ (2 * coreSeedLen imgLen d γ_core (k + 1) + 2) ^ C_pad)
    (hm_le : l2Val d k r_val + mActual d γ k (seedOf N) ≤ h2Rows d γ_core k) :
    let n := seedOf N
    let padLen := n - coreSeedLen imgLen d γ_core k
    let m := mActual d γ k n
    let coinLen := schedCoinBudget c_eval d_eval γ N
    let N_bound := (2 * coreSeedLen imgLen d γ_core (k + 1) + 2) ^ C_pad
    2 * ((fiberHybridAcceptDist f x₀ evaluate pol N d γ_core r_val padLen m coinLen m
          hm_le true).toReal -
        (fiberHybridAcceptDist f x₀ evaluate pol N d γ_core r_val padLen m coinLen 0
          (by omega) true).toReal) ≤
      (m : ℝ) * (1 / (GoldreichLevin.precision deg k : ℝ) +
        (if l2Val d k r_val = 0 then 0 else
          2 * Real.sqrt ((2 : ℝ) ^ (l2Val d k r_val) / Nat.card {x : BitString k // f x = f x₀}))) +
      (2 : ℝ) ^ (m + 1) * (dyadicSize m : ℝ) *
        (dyadicSize N_bound : ℝ) * (dyadicSize (k + 1) : ℝ) *
        (((ProbComp.eval (schedCondInverter g imgLen seedOf evaluate d γ_core γ c_eval d_eval deg
          C_pad k (List.ofFn (f x₀)))).map
            (fun w => decide (g w = List.ofFn (f x₀)))) true).toReal := by
  intro n padLen m coinLen N_bound
  let F (j : ℕ) : ℝ :=
    if hj : l2Val d k r_val + j ≤ h2Rows d γ_core k then
      (fiberHybridAcceptDist f x₀ evaluate pol N d γ_core r_val padLen m coinLen j hj true).toReal
    else 0
  let C : ℝ := 1 / (GoldreichLevin.precision deg k : ℝ) +
    (if l2Val d k r_val = 0 then 0 else
      2 * Real.sqrt ((2 : ℝ) ^ (l2Val d k r_val) / Nat.card {x : BitString k // f x = f x₀}))
  let stepInv (j : ℕ) : ℝ :=
    (((ProbComp.eval (schedStepAuxInverter g imgLen seedOf evaluate d γ_core γ c_eval d_eval deg
      k r_val N j (List.ofFn (f x₀)))).map
        (fun w => decide (g w = List.ofFn (f x₀)))) true).toReal
  have hsum_step : 2 * (F m - F 0) ≤
      (m : ℝ) * C + (2 : ℝ) ^ (m + 1) * ∑ j ∈ Finset.range m, stepInv j := by
    have hm_sum : (m : ℝ) * C + (2 : ℝ) ^ (m + 1) * ∑ j ∈ Finset.range m, stepInv j =
        ∑ j ∈ Finset.range m, (C + (2 : ℝ) ^ (m + 1) * stepInv j) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum]
    rw [← Finset.sum_range_sub, Finset.mul_sum, hm_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hidx_lt : l2Val d k r_val + j < h2Rows d γ_core k := by
      dsimp only [m, n] at hj_lt; omega
    rw [show F (j + 1) = _ from dite_eq_left (Nat.succ_le_of_lt hidx_lt),
      show F j = _ from dite_eq_left hidx_lt.le]
    have h1 := fiberHybrid_step_le g imgLen seedOf f hf x₀ evaluate pol d γ_core γ c_eval d_eval
      deg r_val N j hj_lt hidx_lt.le hidx_lt
    have hmul : (2 : ℝ) ^ (j + 2) * stepInv j ≤ (2 : ℝ) ^ (m + 1) * stepInv j :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (by dsimp [m] at hj_lt; omega)) ENNReal.toReal_nonneg
    dsimp only [C, stepInv] at h1 ⊢; linarith
  let E (w : List Bool) := decide (g w = List.ofFn (f x₀))
  let runN r_v N' := do
    let j ← ProbComp.sampleDyadicIndex (mActual d γ k (seedOf N'))
    schedStepAuxInverter g imgLen seedOf evaluate d γ_core γ c_eval d_eval deg k r_v N' j
      (List.ofFn (f x₀))
  have hdyadic := (sum_range_le_mul_sampleDyadicIndex m
    (schedStepAuxInverter g imgLen seedOf evaluate d γ_core γ c_eval d_eval deg k r_val N ·
      (List.ofFn (f x₀))) E).trans <|
    mul_le_mul_of_nonneg_left
      ((single_le_mul_sampleDyadicIndex N_bound N hN_le (runN r_val) E).trans <|
        mul_le_mul_of_nonneg_left (single_le_mul_sampleDyadicIndex (k + 1) r_val hr_le
          (fun r_v => do
            let N' ← ProbComp.sampleDyadicIndex N_bound
            runN r_v N') E) (by positivity))
      (by positivity)
  rw [show F m = _ from dite_eq_left hm_le,
    show F 0 = _ from dite_eq_left (by omega)] at hsum_step
  have hmul_inv := mul_le_mul_of_nonneg_left hdyadic (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1))
  dsimp only [C, stepInv, schedCondInverter, E, runN, N_bound] at hsum_step hmul_inv ⊢
  linarith

private theorem inversionGame_succProbability_eq (g : List Bool → List Bool) {k imgLen_k : ℕ}
    (f : BitString k → BitString imgLen_k)
    (hf : ∀ x : BitString k, g (List.ofFn x) = List.ofFn (f x))
    (adversary : Inverter) :
    (Game.succProbability (ProbComp.eval (inversionGame g adversary k)) : ℝ) =
      ∑ x₀ : BitString k, (PMF.uniformOfFintype (BitString k) x₀).toReal *
        (((ProbComp.eval (adversary k (List.ofFn (f x₀)))).map
          (fun w => decide (g w = List.ofFn (f x₀)))) true).toReal := by
  rw [Game.coe_succProbability]
  simp only [pmf_norm, inversionGame, inversionExperiment, BitString.eval_sampleList,
    BitString.uniformList, PMF.bind_apply_toReal, beq_eq_decide]
  refine Finset.sum_congr rfl fun x₀ _ => ?_
  rw [hf x₀]
  rfl

private theorem bucketHybrid_total_le (g : List Bool → List Bool) (imgLen : ℕ → ℕ) (seedOf : ℕ → ℕ)
    {k : ℕ} (f : BitString k → BitString (imgLen k))
    (hf : ∀ x : BitString k, g (List.ofFn x) = List.ofFn (f x))
    (r : Fin (k + 1)) (hS : (regularityBucket f r).Nonempty)
    (hdense : 2 ^ k ≤ (k + 1) * (regularityBucket f r).card)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (pol : Bool)
    (d γ_core γ c_eval d_eval deg C_pad N : ℕ)
    (hgap : r.val + d * Nat.log 2 k ≤ k)
    (hN_le : N ≤ (2 * coreSeedLen imgLen d γ_core (k + 1) + 2) ^ C_pad)
    (hm_le : l2Val d k r.val + mActual d γ k (seedOf N) ≤ h2Rows d γ_core k) :
    let n := seedOf N
    let padLen := n - coreSeedLen imgLen d γ_core k
    let m := mActual d γ k n
    let coinLen := schedCoinBudget c_eval d_eval γ N
    let N_bound := (2 * coreSeedLen imgLen d γ_core (k + 1) + 2) ^ C_pad
    let side := PMF.uniformOfFinset (regularityBucket f r) hS
    2 * (((side.bind fun x₀ =>
          fiberHybridAcceptDist f x₀ evaluate pol N d γ_core r.val padLen m coinLen m
            hm_le) true).toReal -
        ((side.bind fun x₀ =>
          fiberHybridAcceptDist f x₀ evaluate pol N d γ_core r.val padLen m coinLen 0
            (by omega)) true).toReal) ≤
      (m : ℝ) * (1 / (GoldreichLevin.precision deg k : ℝ) +
        2 * Real.sqrt (1 / (2 : ℝ) ^ (d * Nat.log 2 k))) +
      (2 : ℝ) ^ (m + 1) * (dyadicSize m : ℝ) *
        (dyadicSize N_bound : ℝ) * (dyadicSize (k + 1) : ℝ) * (k + 1 : ℝ) *
        (Game.succProbability (ProbComp.eval
          (inversionGame g
            (schedCondInverter g imgLen seedOf evaluate d γ_core γ c_eval d_eval deg C_pad)
            k)) : ℝ) := by
  intro n padLen m coinLen N_bound side
  let invX (x₀ : BitString k) : ℝ :=
    (((ProbComp.eval (schedCondInverter g imgLen seedOf evaluate d γ_core γ c_eval d_eval deg
      C_pad k (List.ofFn (f x₀)))).map (fun w => decide (g w = List.ofFn (f x₀)))) true).toReal
  let W : ℝ := (2 : ℝ) ^ (m + 1) * (dyadicSize m : ℝ) *
    (dyadicSize N_bound : ℝ) * (dyadicSize (k + 1) : ℝ)
  refine (two_mul_bind_sub_toReal_le side
    (fun x₀ => fiberHybridAcceptDist f x₀ evaluate pol N d γ_core r.val padLen m coinLen m hm_le)
    (fun x₀ => fiberHybridAcceptDist f x₀ evaluate pol N d γ_core r.val padLen m coinLen 0
      (by omega))
    ((m : ℝ) * (1 / (GoldreichLevin.precision deg k : ℝ) +
      2 * Real.sqrt (1 / (2 : ℝ) ^ (d * Nat.log 2 k)))) W invX fun x₀ ha => by
    have hx₀ : x₀ ∈ regularityBucket f r := by
      by_contra hnot
      exact ha (by simp only [side, PMF.uniformOfFinset_apply, hnot, ↓reduceIte])
    have htot := fiberHybrid_total_le g imgLen seedOf f hf x₀ evaluate pol d γ_core γ c_eval
      d_eval deg C_pad r.val N r.isLt.le hN_le hm_le
    have hfib_err :
        (if l2Val d k r.val = 0 then 0 else
          2 * Real.sqrt ((2 : ℝ) ^ (l2Val d k r.val) /
            Nat.card {x : BitString k // f x = f x₀})) ≤
        2 * Real.sqrt (1 / (2 : ℝ) ^ (d * Nat.log 2 k)) :=
      sqrt_l2Val_fiber_le (by norm_num) hgap
        (by exact_mod_cast (card_fiber_of_mem_regularityBucket f r hx₀).1)
    have hm_err := mul_le_mul_of_nonneg_left
      (add_le_add_left hfib_err (1 / (GoldreichLevin.precision deg k : ℝ)))
      (Nat.cast_nonneg (α := ℝ) m)
    dsimp only [W, invX, m, n, padLen, coinLen, N_bound] at htot hm_err ⊢
    linarith).trans ?_
  have hbucket_le := sum_uniformOfFinset_le_mul_uniformOfFintype (regularityBucket f r) hS hdense
    invX (fun _ => ENNReal.toReal_nonneg)
  rw [← inversionGame_succProbability_eq g f hf
    (schedCondInverter g imgLen seedOf evaluate d γ_core γ c_eval d_eval deg C_pad)] at hbucket_le
  have hmul_W := mul_le_mul_of_nonneg_left hbucket_le (by positivity : 0 ≤ W)
  dsimp only [W, side] at hmul_W ⊢
  linarith

private theorem bind_fiberHybridAcceptDist_eq {k imgLen_k : ℕ}
    (f : BitString k → BitString imgLen_k) (r : Fin (k + 1))
    (hS : (regularityBucket f r).Nonempty)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (pol : Bool)
    (N d γ_core padLen m coinLen j : ℕ)
    (hlen : l2Val d k r.val + j ≤ h2Rows d γ_core k) :
    ((PMF.uniformOfFinset (regularityBucket f r) hS).bind fun x₀ =>
      fiberHybridAcceptDist f x₀ evaluate pol N d γ_core r.val padLen m coinLen j hlen) =
    (PMF.uniformOfFinset (regularityBucket f r) hS).bind fun x =>
      (BitString.uniformList padLen).bind fun pad =>
        (BitString.uniformList (k * imgLen_k)).bind fun h1 =>
          (BitString.uniformList (m - j)).bind fun z_tail =>
            (BitString.uniformList coinLen).bind fun coins =>
              (PMF.uniformOfFintype (BitString (h2Rows d γ_core k * k))).map fun h2 =>
                (evaluate (N, pad ++ h1 ++
                  LinearHash.wordHash (l1Val d k r.val) h1 (List.ofFn (f x)) ++
                  List.ofFn h2 ++
                  List.ofFn (LinearHash.hash (block h2 ∘ Fin.castLE hlen) x) ++
                  z_tail) coins) ^^ pol := by
  have (x₀ : BitString k) : Nonempty {x : BitString k // f x = f x₀} := ⟨⟨x₀, rfl⟩⟩
  conv_rhs => rw [← bind_regularityBucket_fiber_eq f r hS]
  simp only [fiberHybridAcceptDist, pmf_norm,
    ← PMF.uniformOfFintype_map_equiv (blocksEquiv (m := h2Rows d γ_core k) (k := k))]
  congr 1; funext x₀
  pmf_swap with x pad h1 z_tail coins h2
  rw [x.property, Equiv.symm_apply_apply]
  rfl

private noncomputable def evalCore {k imgLen_k m1 m2 c2 : ℕ}
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (pol : Bool)
    (N padLen m coinLen : ℕ)
    (c : (BitString (k * imgLen_k) × BitString m1) × (BitString (c2 * k) × BitString m2)) :
    PMF Bool := do
  let pad ← BitString.uniformList padLen
  let z_tail ← BitString.uniformList m
  (BitString.uniformList coinLen).map fun coins =>
    (evaluate (N, pad ++ List.ofFn c.1.1 ++ List.ofFn c.1.2 ++
      List.ofFn c.2.1 ++ List.ofFn c.2.2 ++ z_tail) coins) ^^ pol

private theorem bind_fiberHybridAcceptDist_zero_eq {k imgLen_k : ℕ}
    (f : BitString k → BitString imgLen_k) (r : Fin (k + 1))
    (hS : (regularityBucket f r).Nonempty)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (pol : Bool)
    (N d γ_core padLen m coinLen : ℕ)
    (hlen0 : l2Val d k r.val + 0 ≤ h2Rows d γ_core k) :
    ((PMF.uniformOfFinset (regularityBucket f r) hS).bind fun x₀ =>
      fiberHybridAcceptDist f x₀ evaluate pol N d γ_core r.val padLen m coinLen 0 hlen0) =
    (coreLHLDist f r hS (l1Val_le d k r.val) (l2Val_le_h2Rows d γ_core k r.val)).bind
      (evalCore evaluate pol N padLen m coinLen) := by
  rw [bind_fiberHybridAcceptDist_eq]
  unfold coreLHLDist evalCore
  simp only [pmf_norm, Nat.sub_zero, BitString.uniformList]
  pmf_swap with x h1 h2 pad z_tail coins
  have hw := wordHash_ofFn_prefix (l1Val_le d k r.val) h1 (f x)
  simp only [Function.comp_def] at hw ⊢
  rw [hw]
  rfl

private theorem unifCoreDist_bind_evalCore_eq (k imgLen_k m1 m2 c2 : ℕ)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (pol : Bool)
    (N padLen m coinLen L : ℕ)
    (hL : padLen + k * imgLen_k + m1 + c2 * k + m2 + m = L) :
    (unifCoreDist k imgLen_k m1 m2 c2).bind (evalCore evaluate pol N padLen m coinLen) =
      (BitString.uniformList L).bind fun y =>
        (BitString.uniformList coinLen).map fun coins => (evaluate (N, y) coins) ^^ pol := by
  have hstep :
      (unifCoreDist k imgLen_k m1 m2 c2).bind (evalCore evaluate pol N padLen m coinLen) =
      (((unifCoreDist k imgLen_k m1 m2 c2).bind fun c =>
        (PMF.uniformOfFintype (BitString padLen)).map fun pad =>
          List.ofFn pad ++ List.ofFn c.1.1 ++ List.ofFn c.1.2 ++
            List.ofFn c.2.1 ++ List.ofFn c.2.2).bind fun prefix_word =>
        (BitString.uniformList m).map fun z_tail => prefix_word ++ z_tail).bind fun y =>
          (BitString.uniformList coinLen).map fun coins => (evaluate (N, y) coins) ^^ pol := by
    unfold evalCore
    simp only [BitString.uniformList, pmf_norm]
  rw [hstep, unifCoreDist_bind_pad_append, ← BitString.uniformList_add, hL]

private theorem bind_fiberHybridAcceptDist_top_eq (g : List Bool → List Bool) (imgLen : ℕ → ℕ)
    (d γ_core γ : ℕ) (S : ∀ k, Finset (BitString k)) (hS : ∀ k, (S k).Nonempty)
    (r : ∀ k, Fin (k + 1))
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (pol : Bool)
    {N n k coinLen : ℕ}
    (hk : k = GeneratorReindex.parameter (coreSeedLen imgLen d γ_core) n)
    (hfits : coreSeedLen imgLen d γ_core k ≤ n)
    (hk_2d : 2 * (d * Nat.log 2 k) ≤ k)
    (hf : ∀ x : BitString k, g (List.ofFn x) = List.ofFn (ofList (imgLen k) (g (List.ofFn x))))
    (hS_eq : S k = regularityBucket
      (fun x : BitString k => ofList (imgLen k) (g (List.ofFn x))) (r k))
    (hm_le : l2Val d k (r k).val + mActual d γ k n ≤ h2Rows d γ_core k) :
    let f (x : BitString k) : BitString (imgLen k) := ofList (imgLen k) (g (List.ofFn x))
    ((PMF.uniformOfFinset (regularityBucket f (r k)) (hS_eq ▸ hS k)).bind fun x₀ =>
      fiberHybridAcceptDist f x₀ evaluate pol N d γ_core (r k).val
        (n - coreSeedLen imgLen d γ_core k) (mActual d γ k n) coinLen (mActual d γ k n) hm_le) =
    ((PMF.uniformOfFinset (condSeedSet imgLen d γ_core S r n)
      (condSeedSet_nonempty imgLen d γ_core S hS r n)).map List.ofFn).bind fun seed =>
        (BitString.uniformList coinLen).map fun coins =>
          (evaluate (N, fullGen g imgLen d γ_core γ seed) coins) ^^ pol := by
  subst hk
  set k := GeneratorReindex.parameter (coreSeedLen imgLen d γ_core) n
  intro f
  rw [bind_fiberHybridAcceptDist_eq,
    uniformOfFinset_condSeedSet_map_ofFn imgLen d γ_core S hS r rfl hfits (hS_eq ▸ hS k) hS_eq]
  rw [Nat.sub_self, BitString.uniformList_zero]
  simp only [pmf_norm, BitString.uniformList]
  congr 1; funext x
  pmf_swap with h1 h2 pad coins
  rw [List.append_nil, fullGen_packSeedWords g imgLen d γ_core γ n (r k).val
    (Nat.le_of_lt_succ (r k).isLt) hfits hk_2d (x, h1, h2, pad),
    hf x, wordHash_ofFn_prefix hm_le h2 x]
  rfl

private theorem dist_bool_le_of_xor_sub_le (P₁ P₂ : PMF Bool) (B : ℝ)
    (h : ∀ pol : Bool,
      ((P₁.map (fun b => b ^^ pol)) true).toReal -
        ((P₂.map (fun b => b ^^ pol)) true).toReal ≤ B) :
    dist P₁ P₂ ≤ B := by
  have hfalse : (P₁ true).toReal - (P₂ true).toReal ≤ B := by
    simpa only [Bool.xor_false, show (fun b : Bool => b) = id from rfl, PMF.map_id] using h false
  have htrue : (1 - (P₁ true).toReal) - (1 - (P₂ true).toReal) ≤ B := by
    simpa only [Bool.xor_true, PMF.map_apply, tsum_fintype, Fintype.sum_bool,
      Bool.not_true, Bool.not_false, Bool.true_eq_false, reduceIte, add_zero, zero_add,
      PMF.toReal_false_eq_one_sub] using h true
  rw [dist_bool, abs_sub_le_iff]
  exact ⟨hfalse, by linarith⟩

private theorem length_encPair_le_schedCoinBudget (c_eval d_eval γ N n : ℕ) {w : List Bool}
    (hn : n ≤ N) (hw : w.length = n + γ * Nat.log 2 n) :
    c_eval * ((encPair encUnary encBits (N, w)).length + 1) ^ d_eval ≤
      schedCoinBudget c_eval d_eval γ N := by
  have hlog : Nat.log 2 n ≤ Nat.log 2 N := Nat.log_mono_right hn
  have hγlog : γ * Nat.log 2 n ≤ γ * Nat.log 2 N := Nat.mul_le_mul_left γ hlog
  unfold schedCoinBudget
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  enc_len [hw]

private theorem dist_condSeedSet_uniform_le (g : List Bool → List Bool) (imgLen : ℕ → ℕ)
    (seedOf : ℕ → ℕ) (d γ_core γ c_eval d_eval deg C_pad : ℕ)
    (S : ∀ k, Finset (BitString k)) (hS : ∀ k, (S k).Nonempty)
    (r : ∀ k, Fin (k + 1))
    (evaluate : (ℕ × List Bool) → List Bool → Bool)
    (adversary : Distinguisher)
    (hlaw : ∀ (a : ℕ × List Bool) length,
      c_eval * ((encPair encUnary encBits a).length + 1) ^ d_eval ≤ length →
      ProbComp.eval (adversary a.1 a.2) = (BitString.uniformList length).map (evaluate a))
    {N k : ℕ}
    (hk : k = GeneratorReindex.parameter (coreSeedLen imgLen d γ_core) (seedOf N))
    (hseed_le : seedOf N ≤ N)
    (hN_le : N ≤ (2 * coreSeedLen imgLen d γ_core (k + 1) + 2) ^ C_pad)
    (hfits : coreSeedLen imgLen d γ_core k ≤ seedOf N)
    (hk_2d : 2 * (d * Nat.log 2 k) ≤ k)
    (hgap : (r k).val + d * Nat.log 2 k ≤ k)
    (hm_le : l2Val d k (r k).val + mActual d γ k (seedOf N) ≤ h2Rows d γ_core k)
    (hf : ∀ x : BitString k, g (List.ofFn x) = List.ofFn (ofList (imgLen k) (g (List.ofFn x))))
    (hS_eq : S k = regularityBucket
      (fun x : BitString k => ofList (imgLen k) (g (List.ofFn x))) (r k))
    (hdense : 2 ^ k ≤ (k + 1) *
      (regularityBucket (fun x : BitString k => ofList (imgLen k) (g (List.ofFn x))) (r k)).card) :
    let n := seedOf N
    let m := mActual d γ k n
    let N_bound := (2 * coreSeedLen imgLen d γ_core (k + 1) + 2) ^ C_pad
    (Game.advantage
      ((((PMF.uniformOfFinset (condSeedSet imgLen d γ_core S r n)
        (condSeedSet_nonempty imgLen d γ_core S hS r n)).map List.ofFn).map
          (fullGen g imgLen d γ_core γ)).bind fun y => ProbComp.eval (adversary N y))
      ((BitString.uniformList (n + γ * Nat.log 2 n)).bind
        fun y => ProbComp.eval (adversary N y)) : ℝ) ≤
      Real.sqrt (2 * (k + 1 : ℝ) / (2 : ℝ) ^ (d * Nat.log 2 k)) +
      (m : ℝ) / (2 * (GoldreichLevin.precision deg k : ℝ)) +
      (m : ℝ) * Real.sqrt (1 / (2 : ℝ) ^ (d * Nat.log 2 k)) +
      (1 / 2) * (2 : ℝ) ^ (m + 1) * (dyadicSize m : ℝ) *
        (dyadicSize N_bound : ℝ) *
        (dyadicSize (k + 1) : ℝ) * (k + 1 : ℝ) *
        (Game.succProbability (ProbComp.eval
          (inversionGame g
            (schedCondInverter g imgLen seedOf evaluate d γ_core γ c_eval d_eval deg C_pad)
            k)) : ℝ) := by
  subst hk
  intro n m N_bound
  set k := GeneratorReindex.parameter (coreSeedLen imgLen d γ_core) n
  let f (x : BitString k) : BitString (imgLen k) := ofList (imgLen k) (g (List.ofFn x))
  let hS_reg : (regularityBucket f (r k)).Nonempty := hS_eq ▸ hS k
  let padLen := n - coreSeedLen imgLen d γ_core k
  let coinLen := schedCoinBudget c_eval d_eval γ N
  let P₁ : PMF Bool :=
    ((PMF.uniformOfFinset (condSeedSet imgLen d γ_core S r n)
      (condSeedSet_nonempty imgLen d γ_core S hS r n)).map List.ofFn).bind fun seed =>
        (BitString.uniformList coinLen).map (evaluate (N, fullGen g imgLen d γ_core γ seed))
  let P₂ : PMF Bool :=
    (BitString.uniformList (n + γ * Nat.log 2 n)).bind fun y =>
      (BitString.uniformList coinLen).map (evaluate (N, y))
  have hreal : ((((PMF.uniformOfFinset (condSeedSet imgLen d γ_core S r n)
        (condSeedSet_nonempty imgLen d γ_core S hS r n)).map List.ofFn).map
          (fullGen g imgLen d γ_core γ)).bind fun y => ProbComp.eval (adversary N y)) = P₁ := by
    simp only [P₁, PMF.bind_map, Function.comp_def]
    exact congrArg _ (funext fun x => hlaw _ coinLen
      (length_encPair_le_schedCoinBudget c_eval d_eval γ N n hseed_le
        ((length_fullGen _ _ _ _ _ _).trans (by rw [List.length_ofFn]))))
  have hideal : ((BitString.uniformList (n + γ * Nat.log 2 n)).bind
        fun y => ProbComp.eval (adversary N y)) = P₂ := by
    simp only [P₂, BitString.uniformList, PMF.bind_map, Function.comp_def]
    exact congrArg _ (funext fun y => hlaw _ coinLen
      (length_encPair_le_schedCoinBudget c_eval d_eval γ N n hseed_le List.length_ofFn))
  rw [hreal, hideal, Game.advantage_eq_nndist, coe_nndist]
  refine dist_bool_le_of_xor_sub_le P₁ P₂ _ fun pol => ?_
  have hP₁ : P₁.map (· ^^ pol) =
      (PMF.uniformOfFinset (regularityBucket f (r k)) hS_reg).bind fun x₀ =>
        fiberHybridAcceptDist f x₀ evaluate pol N d γ_core (r k).val padLen m
          coinLen m hm_le := by
    rw [bind_fiberHybridAcceptDist_top_eq g imgLen d γ_core γ S hS r evaluate pol
      rfl hfits hk_2d hf hS_eq hm_le]
    simp only [P₁, pmf_norm]
  have hL : padLen + k * imgLen k + l1Val d k (r k).val + h2Rows d γ_core k * k +
      l2Val d k (r k).val + m = n + γ * Nat.log 2 n := by
    have h1 := lhlPrefixLen_split imgLen d γ_core (r k).val hfits hk_2d
    have hcs : coreSeedLen imgLen d γ_core k =
        (Nat.log 2 k + 1) + k + k * imgLen k + h2Rows d γ_core k * k := rfl
    have h3 := lhlPrefixLen_add_mActual (γ := γ) (d := d) (k := k) (n := n) (by omega)
    dsimp only [m, padLen, n, k] at h1 h3 ⊢; omega
  have hP₂ : P₂.map (· ^^ pol) =
      (unifCoreDist k (imgLen k) (l1Val d k (r k).val) (l2Val d k (r k).val)
        (h2Rows d γ_core k)).bind (evalCore evaluate pol N padLen m coinLen) := by
    rw [unifCoreDist_bind_evalCore_eq _ _ _ _ _ _ _ _ _ _ _ _ hL]
    simp only [P₂, pmf_norm]
  have hlen0 : l2Val d k (r k).val + 0 ≤ h2Rows d γ_core k :=
    (Nat.add_zero _).le.trans (l2Val_le_h2Rows d γ_core k (r k).val)
  let P₀ : PMF Bool :=
    (PMF.uniformOfFinset (regularityBucket f (r k)) hS_reg).bind fun x₀ =>
      fiberHybridAcceptDist f x₀ evaluate pol N d γ_core (r k).val padLen m coinLen 0 hlen0
  have hdist_core : (P₀ true).toReal - ((P₂.map (· ^^ pol)) true).toReal ≤
      Real.sqrt (2 * (k + 1 : ℝ) / (2 : ℝ) ^ (d * Nat.log 2 k)) := by
    refine ((le_abs_self _).trans_eq (dist_bool P₀ _).symm).trans ?_
    rw [show P₀ = (coreLHLDist f (r k) hS_reg (l1Val_le d k (r k).val)
        (l2Val_le_h2Rows d γ_core k (r k).val)).bind (evalCore evaluate pol N padLen m coinLen)
      from bind_fiberHybridAcceptDist_zero_eq f (r k) hS_reg evaluate pol N d γ_core padLen m
        coinLen hlen0, hP₂]
    exact (PMF.dist_bind_le _ _ _).trans
      (dist_coreLHLDist_unifCoreDist_le_of_gap f (r k) hS_reg hdense hgap)
  have hbucket := bucketHybrid_total_le g imgLen seedOf f hf (r k) hS_reg hdense evaluate pol
    d γ_core γ c_eval d_eval deg C_pad N hgap hN_le hm_le
  dsimp only [m, coinLen, padLen, N_bound] at hbucket ⊢
  rw [hP₁]
  linarith [show (m : ℝ) * (1 / (GoldreichLevin.precision deg k : ℝ) +
      2 * Real.sqrt (1 / (2 : ℝ) ^ (d * Nat.log 2 k))) =
      2 * ((m : ℝ) / (2 * (GoldreichLevin.precision deg k : ℝ)) +
        (m : ℝ) * Real.sqrt (1 / (2 : ℝ) ^ (d * Nat.log 2 k))) by ring]

private theorem schedInv_term_le {E δ d γ_core C_pad k n m cs_succ : ℕ} {succProb : ℝ}
    (hk : 2 * d + γ_core + 8 ≤ k) (hn_pos : 1 ≤ n) (hn : n ≤ k ^ E)
    (hcs : cs_succ ≤ k ^ E) (hm : m ≤ mMax d γ_core k) (hsucc_nonneg : 0 ≤ succProb)
    (hsucc : succProb ≤
      1 / ((k + 1 : ℝ) ^
        ((2 * d + γ_core + 2) + 3 + ((E + 1) * C_pad + 1) + 2 + 2 + E * δ))) :
    (1 / 2) * (2 : ℝ) ^ (m + 1) * (dyadicSize m : ℝ) *
      (dyadicSize ((2 * cs_succ + 2) ^ C_pad) : ℝ) *
      (dyadicSize (k + 1) : ℝ) * (k + 1 : ℝ) * succProb ≤
      1 / (4 * (n : ℝ) ^ δ) := by
  let D_inv := (2 * d + γ_core + 2) + 3 + ((E + 1) * C_pad + 1) + 2 + 2 + E * δ
  have hk_sq : 8 * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right k (by omega)
  have hm' : m ≤ (2 * d + γ_core + 1) * Nat.log 2 k + 1 := by
    rw [show (2 * d + γ_core + 1) * Nat.log 2 k =
      2 * (d * Nat.log 2 k) + γ_core * Nat.log 2 k + Nat.log 2 k by ring]
    unfold mMax at hm
    omega
  have h1 : 2 ^ (m + 1) ≤ k ^ (2 * d + γ_core + 2) := calc
    2 ^ (m + 1) ≤ 2 ^ ((2 * d + γ_core + 1) * Nat.log 2 k + 2) :=
      Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    _ = 4 * 2 ^ ((2 * d + γ_core + 1) * Nat.log 2 k) := by rw [pow_add]; ring
    _ ≤ k * k ^ (2 * d + γ_core + 1) :=
      Nat.mul_le_mul (by omega) (two_pow_mul_log_le_pow _ (by omega))
    _ = k ^ (2 * d + γ_core + 2) := (pow_succ' k _).symm
  have h2 : dyadicSize m ≤ k ^ 3 := by
    have := Nat.mul_le_mul_left (2 * d + γ_core + 1) (Nat.log_le_self 2 k)
    calc dyadicSize m ≤ 2 * (m + 1) := dyadicSize_le m
      _ ≤ 2 * ((2 * d + γ_core + 1) * k + 2) := by omega
      _ ≤ 4 * (k * k) := by nlinarith
      _ ≤ k * k ^ 2 := by
          rw [sq]
          exact Nat.mul_le_mul_right _ (by omega)
      _ = k ^ 3 := (pow_succ' k 2).symm
  have h3 : dyadicSize ((2 * cs_succ + 2) ^ C_pad) ≤ k ^ ((E + 1) * C_pad + 1) := by
    have hkE_pos : 1 ≤ k ^ E := Nat.one_le_pow E k (by omega)
    have hbase : 2 * cs_succ + 2 ≤ k ^ (E + 1) := calc
      2 * cs_succ + 2 ≤ 4 * k ^ E := by omega
      _ ≤ k * k ^ E := Nat.mul_le_mul_right _ (by omega)
      _ = k ^ (E + 1) := (pow_succ' k E).symm
    have hpow : (2 * cs_succ + 2) ^ C_pad ≤ k ^ ((E + 1) * C_pad) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left hbase C_pad
    have hpow_pos : 1 ≤ k ^ ((E + 1) * C_pad) := Nat.one_le_pow _ k (by omega)
    calc dyadicSize ((2 * cs_succ + 2) ^ C_pad)
        ≤ 2 * ((2 * cs_succ + 2) ^ C_pad + 1) := dyadicSize_le _
      _ ≤ 4 * k ^ ((E + 1) * C_pad) := by omega
      _ ≤ k * k ^ ((E + 1) * C_pad) := Nat.mul_le_mul_right _ (by omega)
      _ = k ^ ((E + 1) * C_pad + 1) := (pow_succ' k _).symm
  have h4 : dyadicSize (k + 1) ≤ k ^ 2 := (dyadicSize_le _).trans (by omega)
  let P_nat := 2 ^ (m + 1) * dyadicSize m * dyadicSize ((2 * cs_succ + 2) ^ C_pad) *
    dyadicSize (k + 1) * (k + 1)
  have hprod_nat : P_nat * (4 * n ^ δ) ≤ (k + 1) ^ D_inv := calc
    P_nat * (4 * n ^ δ)
      = 2 ^ (m + 1) * dyadicSize m * dyadicSize ((2 * cs_succ + 2) ^ C_pad) *
          dyadicSize (k + 1) * (4 * (k + 1)) * n ^ δ := by dsimp [P_nat]; ring
    _ ≤ k ^ (2 * d + γ_core + 2) * k ^ 3 * k ^ ((E + 1) * C_pad + 1) * k ^ 2 * k ^ 2 *
          (k ^ E) ^ δ := by gcongr; omega
    _ = k ^ D_inv := by rw [← pow_mul]; simp only [D_inv, pow_add]
    _ ≤ (k + 1) ^ D_inv := Nat.pow_le_pow_left (by omega) D_inv
  calc (1 / 2) * (2 : ℝ) ^ (m + 1) * (dyadicSize m : ℝ) *
        (dyadicSize ((2 * cs_succ + 2) ^ C_pad) : ℝ) *
        (dyadicSize (k + 1) : ℝ) * (k + 1 : ℝ) * succProb
      = (1 / 2) * (P_nat : ℝ) * succProb := by dsimp [P_nat]; push_cast; ring
    _ ≤ (P_nat : ℝ) * (1 / (k + 1 : ℝ) ^ D_inv) :=
        (mul_le_mul_of_nonneg_right (by linarith) hsucc_nonneg).trans
          (mul_le_mul_of_nonneg_left hsucc (Nat.cast_nonneg _))
    _ ≤ 1 / (4 * (n : ℝ) ^ δ) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact_mod_cast hprod_nat

private theorem fullGen_sched_advantage_le
    {g : List Bool → List Bool} {imgLen seedOf : ℕ → ℕ}
    (himgLen : ∀ x, (g x).length = imgLen x.length)
    (E δ γ d γ_core c_eval d_eval C_pad : ℕ)
    (hd : d = 2 * (E * (2 * δ + 4) + 4)) (hγ_core : γ_core = γ * (2 * E))
    (S : ∀ k, Finset (BitString k)) (hS : ∀ k, (S k).Nonempty) (r : ∀ k, Fin (k + 1))
    (hS_eq : ∀ k,
      S k = regularityBucket (fun x : BitString k => ofList (imgLen k) (g (List.ofFn x))) (r k))
    (hdense : ∀ k, 2 ^ k ≤ (k + 1) * (S k).card)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (adversary : Distinguisher)
    (hlaw : ∀ (a : ℕ × List Bool) length,
      c_eval * ((encPair encUnary encBits a).length + 1) ^ d_eval ≤ length →
      ProbComp.eval (adversary a.1 a.2) = (BitString.uniformList length).map (evaluate a))
    {N k : ℕ}
    (hk_eq : k = GeneratorReindex.parameter (coreSeedLen imgLen d γ_core) (seedOf N))
    (hseed_le : seedOf N ≤ N)
    (hN_upper : N ≤ (2 * seedOf N + 2) ^ C_pad)
    (hn0 : coreSeedLen imgLen d γ_core 0 ≤ seedOf N)
    (hk_min : 2 * d + γ_core + γ + 8 ≤ k)
    (hk_2d : 2 * (d * Nat.log 2 k) ≤ k)
    (hgap : (r k).val + d * Nat.log 2 k ≤ k)
    (hcs_pow : coreSeedLen imgLen d γ_core (k + 1) ≤ k ^ E)
    (hinv_le : (Game.succProbability (ProbComp.eval
      (inversionGame g (schedCondInverter g imgLen seedOf evaluate d γ_core γ c_eval d_eval
        (E * (δ + 2) + 2) C_pad) k)) : ℝ) ≤
      1 / ((k + 1 : ℝ) ^
        ((2 * d + γ_core + 2) + 3 + ((E + 1) * C_pad + 1) + 2 + 2 + E * δ))) :
    let n := seedOf N
    (Game.advantage
      ((((PMF.uniformOfFinset (condSeedSet imgLen d γ_core S r n)
        (condSeedSet_nonempty imgLen d γ_core S hS r n)).map List.ofFn).map
          (fullGen g imgLen d γ_core γ)).bind fun y => ProbComp.eval (adversary N y))
      ((BitString.uniformList (n + γ * Nat.log 2 n)).bind
        fun y => ProbComp.eval (adversary N y)) : ℝ) ≤ 1 / (n : ℝ) ^ δ := by
  subst hk_eq
  set n := seedOf N
  set k := GeneratorReindex.parameter (coreSeedLen imgLen d γ_core) n
  obtain ⟨hfits, hlt_next, hn_le_pow, hk_lt_n, hn_pos⟩ :=
    coreSeedLen_parameter_bounds (k := k) rfl hn0 hcs_pow
  have hN_le : N ≤ (2 * coreSeedLen imgLen d γ_core (k + 1) + 2) ^ C_pad :=
    hN_upper.trans (Nat.pow_le_pow_left (by omega) C_pad)
  have hlog_le := log_le_two_mul_log_of_le_pow (by omega : 2 ≤ k) hn_le_pow
  have hm_le_mMax : mActual d γ k n ≤ mMax d γ_core k := mActual_le_mMax (by
    rw [hγ_core, Nat.mul_assoc]; exact Nat.mul_le_mul_left γ hlog_le)
  have hm_le : l2Val d k (r k).val + mActual d γ k n ≤ h2Rows d γ_core k := by
    have := l2Val_le d k (r k).val; unfold h2Rows; omega
  have hm_le_n2 : mActual d γ k n ≤ n ^ 2 := by
    have hcs : coreSeedLen imgLen d γ_core k =
        (Nat.log 2 k + 1) + k + k * imgLen k + h2Rows d γ_core k * k := rfl
    have hγ_log := Nat.mul_le_mul_left γ (Nat.log_le_self 2 n)
    unfold mActual
    calc _ ≤ (γ + 1) * n := by
          rw [show (γ + 1) * n = γ * n + n by ring]; omega
      _ ≤ n * n := Nat.mul_le_mul_right n (by omega)
      _ = n ^ 2 := (sq n).symm
  have hdist := dist_condSeedSet_uniform_le g imgLen seedOf d γ_core γ c_eval d_eval
    (E * (δ + 2) + 2) C_pad S hS r evaluate adversary hlaw rfl hseed_le hN_le hfits hk_2d hgap
    hm_le (fun x => (finiteFn_ofFn himgLen x).symm) (hS_eq k)
    (by rw [← hS_eq k]; exact hdense k)
  have hlhl_err : Real.sqrt (2 * (k + 1 : ℝ) / (2 : ℝ) ^ (d * Nat.log 2 k)) ≤
      1 / (4 * (n : ℝ) ^ (δ + 2)) := by
    rw [hd]; exact sqrt_lhl_err_le (δ := δ) (by omega) hn_pos hn_le_pow
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hterm1 : Real.sqrt (2 * (k + 1 : ℝ) / (2 : ℝ) ^ (d * Nat.log 2 k)) ≤
      1 / (4 * (n : ℝ) ^ δ) := hlhl_err.trans <| one_div_le_one_div_of_le (by positivity) <|
    mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_le_pow_right hn_pos (Nat.le_add_right δ 2))
      (by norm_num)
  have hterm2 := gl_err_le (δ := δ) (by omega) hn_pos hn_le_pow hm_le_n2
  have hterm3 : (mActual d γ k n : ℝ) * Real.sqrt (1 / (2 : ℝ) ^ (d * Nat.log 2 k)) ≤
      1 / (4 * (n : ℝ) ^ δ) := by
    have hs := (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (by linarith : (1 : ℝ) ≤ 2 * (k + 1 : ℝ)) (by positivity))).trans hlhl_err
    have hm_r : (mActual d γ k n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hm_le_n2
    refine (mul_le_mul hm_r hs (by positivity) (by positivity)).trans_eq ?_
    rw [pow_add (n : ℝ) δ 2]; field_simp
  have hterm4 := schedInv_term_le (C_pad := C_pad) (by omega) hn_pos hn_le_pow hcs_pow hm_le_mMax
    (by positivity) hinv_le
  dsimp only [k] at hdist hterm1 hterm2 hterm3 hterm4
  linarith only [hdist, hterm1, hterm2, hterm3, hterm4,
    show 4 * (1 / (4 * (n : ℝ) ^ δ)) = 1 / (n : ℝ) ^ δ by ring]

/-! ### Main theorem: schedule-indexed conditional entropy-preserving PRG from any OWF -/

/-- **Schedule-indexed conditional entropy-preserving PRG from any one-way function.**
Every one-way function $f$ yields a single deterministic polynomial-time generator $G$ with
stretch $\gamma \lfloor \log_2 s \rfloor$, an entropy-loss constant $\alpha$, and nonempty
conditioning events $E_s \subseteq \{0, 1\}^s$ such that:
1. $G(U_s \mid E_s)$ has Shannon entropy at least $s - \alpha \lfloor \log_2 s \rfloor$ for all
   sufficiently large $s$; and
2. for every polynomial schedule $N \mapsto \mathrm{seedOf}(N)$ with
   $\mathrm{seedOf}(N) \to \infty$ and
   $\mathrm{seedOf}(N) \le N \le (2 \cdot \mathrm{seedOf}(N) + 2)^{C_{\mathrm{pad}}}$,
   every uniform PPT distinguisher indexed by $N$ has advantage at most
   $1 / \mathrm{seedOf}(N)^\delta$ for all sufficiently large $N$. -/
theorem exists_schedule_condEPPRG {f : List Bool → List Bool} (hf : OneWay f) (δ γ : ℕ) :
    ∃ (G : List Bool → List Bool) (α : ℕ)
      (E : ∀ s, Finset (BitString s)) (hE : ∀ s, (E s).Nonempty),
      ComputableInPolyTime G encBits encBits ∧
      (∀ z : List Bool, (G z).length = z.length + γ * Nat.log 2 z.length) ∧
      (∀ᶠ s : ℕ in atTop,
        (s : ℝ) - (α : ℝ) * (Nat.log 2 s : ℝ) ≤
          PMF.entropy ((PMF.uniformOfFinset (E s) (hE s)).map fun x =>
            BitString.ofList (s + γ * Nat.log 2 s) (G (List.ofFn x)))) ∧
      (∀ (C_pad : ℕ) (seedOf : ℕ → ℕ),
        ComputableInPolyTime seedOf encUnary encUnary →
        Tendsto seedOf atTop atTop →
        (∀ N, seedOf N ≤ N) →
        (∀ N, N ≤ (2 * seedOf N + 2) ^ C_pad) →
        ∀ adversary : Distinguisher, IsPPT encBool adversary →
          ∀ᶠ N : ℕ in atTop,
            (Game.advantage
              ((((PMF.uniformOfFinset (E (seedOf N)) (hE (seedOf N))).map List.ofFn).map G).bind
                fun y => ProbComp.eval (adversary N y))
              ((BitString.uniformList (seedOf N + γ * Nat.log 2 (seedOf N))).bind
                fun y => ProbComp.eval (adversary N y)) : ℝ) ≤ 1 / (seedOf N : ℝ) ^ δ) := by
  obtain ⟨g, imgLen, hg, himgLen, himgLen_poly⟩ := hf.exists_fixedOutputLength
  obtain ⟨c_i, d_i, himg_raw⟩ := hg.polyTime.polyBounded_length.exists_le
  have himg_le : ∀ k, imgLen k ≤ c_i * (k + 1) ^ d_i := fun k => by
    simpa only [encBits_apply, himgLen, List.length_replicate] using
      himg_raw (List.replicate k false)
  let E := d_i + 4
  let γ_core := γ * (2 * E)
  let d := 2 * (E * (2 * δ + 4) + 4)
  let α := 2 * d + 4
  let deg := E * (δ + 2) + 2
  let f_fin (k : ℕ) (x : BitString k) : BitString (imgLen k) :=
    ofList (imgLen k) (g (List.ofFn x))
  have hbucket (k : ℕ) := exists_regularity_bucket (f_fin k)
  let r (k : ℕ) : Fin (k + 1) := (hbucket k).choose
  let S (k : ℕ) : Finset (BitString k) := regularityBucket (f_fin k) (r k)
  have hS (k : ℕ) : (S k).Nonempty := (hbucket k).choose_spec.1
  have hdense (k : ℕ) : 2 ^ k ≤ (k + 1) * (S k).card := (hbucket k).choose_spec.2.1
  have hparam_tendsto := GeneratorReindex.parameter_tendsto (coreSeedLen imgLen d γ_core)
  have hev_k_base : ∀ᶠ k : ℕ in atTop,
      (2 * d + γ_core + γ + 8 ≤ k) ∧
      (2 * (d * Nat.log 2 k) ≤ k) ∧
      ((r k).val + d * Nat.log 2 k ≤ k) ∧
      (coreSeedLen imgLen d γ_core (k + 1) ≤ k ^ E) := by
    filter_upwards [eventually_ge_atTop (2 * d + γ_core + γ + 8),
      Nat.eventually_add_mul_log_le 0 (2 * d) Nat.one_lt_two,
      eventually_regularity_gap hg himgLen r hdense d,
      eventually_coreSeedLen_succ_le_pow himg_le d γ_core] with k hk1 hk2 hk3 hk4
    exact ⟨hk1, by rw [← Nat.mul_assoc]; omega, hk3, hk4⟩
  refine ⟨fullGen g imgLen d γ_core γ, α,
    condSeedSet imgLen d γ_core S r, condSeedSet_nonempty imgLen d γ_core S hS r,
    computableInPolyTime_fullGen hg.polyTime himgLen_poly d γ_core γ,
    length_fullGen g imgLen d γ_core γ, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (coreSeedLen imgLen d γ_core 0),
      Nat.eventually_le_log 1 Nat.one_lt_two,
      hparam_tendsto.eventually hev_k_base] with
      s hs0 hlog_s1 ⟨hk_min, hk_2d, hgap, hcs_pow⟩
    exact fullGen_condSeedSet_entropy_ge himgLen E δ γ d γ_core rfl S hS r (fun _ => rfl) hdense
      rfl hs0 hlog_s1 (by omega) hk_2d hgap hcs_pow
  · intro C_pad seedOf hseedOf_poly hseedOf_tendsto hseedOf_le hN_upper adversary hadv
    obtain ⟨c_eval, d_eval, evaluate, hevaluate, -, hlaw⟩ := hadv.exists_total_seeded_evaluator
    let D_inv := (2 * d + γ_core + 2) + 3 + ((E + 1) * C_pad + 1) + 2 + 2 + E * δ
    have hinv_ppt : IsPPT encBits
        (schedCondInverter g imgLen seedOf evaluate d γ_core γ c_eval d_eval deg C_pad) :=
      isPPT_schedCondInverter hg.polyTime himgLen_poly hseedOf_poly hevaluate d γ_core γ c_eval
        d_eval deg C_pad
    have hinv_neg :=
      (hg.inversion_negligible _ hinv_ppt).eventually_le_inv_polynomial
        (p := fun k => (k + 1) ^ D_inv) (by fun_prop) (fun k => by positivity)
    filter_upwards
      [hseedOf_tendsto.eventually (eventually_ge_atTop (coreSeedLen imgLen d γ_core 0)),
       (hparam_tendsto.comp hseedOf_tendsto).eventually (hev_k_base.and hinv_neg)] with
      N hn0 ⟨⟨hk_min, hk_2d, hgap, hcs_pow⟩, hinv_le⟩
    exact fullGen_sched_advantage_le himgLen E δ γ d γ_core c_eval d_eval C_pad rfl rfl
      S hS r (fun _ => rfl) hdense evaluate adversary hlaw rfl (hseedOf_le N) (hN_upper N) hn0
      hk_min hk_2d hgap hcs_pow
      (by simpa only [Function.comp_apply, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using
        hinv_le)

end CslibFrontier.Crypto
