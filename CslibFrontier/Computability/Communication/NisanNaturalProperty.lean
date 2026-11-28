module

public import CslibFrontier.Computability.Circuit.Boolean.NaturalProof
public import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold
public import CslibFrontier.Computability.Communication.ThresholdProtocol
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nisan's natural property against exponential-size majority-of-threshold circuits

Splitting an `n`-bit input into `⌈n / 2⌉` and `⌊n / 2⌋` bits, Nisan's box-norm property consists
of those Boolean functions `f : BitString n → Bool` satisfying
`(2 ^ n * R_2(f)) ^ 3 ≤ 2 ^ (2 * n)` (equivalently `2 ^ n * R_2(f) ≤ 2 ^ (2 n / 3)`).

We prove all three Razborov–Rudich naturality conditions under standard Lean axioms:
1. **Constructivity (`P` and `P/poly`)**: multiplying by `2 ^ (3 n)` converts the condition to the
   exact integer inequality `(4 ^ n * R_2(f)) ^ 3 ≤ 2 ^ (5 n)`, where `4 ^ n * R_2(f)` is computed
   from a `2 ^ n`-bit truth table in polynomial time by summing squared row-correlation counts.
2. **Largeness (density at least `1 / 2`)**: the uniform expectation
   `𝔼_f [2 ^ n * R_2(f)] = 2 ^ ⌊n / 2⌋ + 2 ^ ⌈n / 2⌉ - 1` yields density at least `1 / 2` for all
   `n ≥ 16` via Markov's inequality.
3. **Usefulness against `MAJ_{2^{n / c}} ∘ THR`**: Nisan's public-coin protocol together with the
   two-party box-norm bound forces every `MAJ_s ∘ THR` circuit with `1 ≤ s ≤ 2 ^ (n / 600)` outside
   the property for all sufficiently large `n`.

## Main definitions

* `CslibFrontier.Computability.Communication.splitBitStringEquiv`: canonical bipartition of `Fin n`
  into `Fin ((n + 1) / 2) ⊕ Fin (n / 2)`.
* `CslibFrontier.Computability.Communication.splitBitString`: reassembly of a bipartitioned `n`-bit
  string.
* `CslibFrontier.Computability.Communication.nisanNaturalProperty`: the property
  `(2 ^ n * R_2(f)) ^ 3 ≤ 2 ^ (2 n)`.

## Main results

* `CslibFrontier.Computability.Communication.nisanNaturalProperty_density_ge_half`: density at least
  `1 / 2` for all `n ≥ 16`.
* `CslibFrontier.Computability.Communication.isLarge_nisanNaturalProperty`: Razborov–Rudich
  largeness.
* `CslibFrontier.Computability.Communication.nisanNaturalProperty_notMem_of_isMajThr`: usefulness
  against `MAJ_{2^{n / 600}} ∘ THR` circuits.
* `CslibFrontier.Computability.Communication.truthTableLanguage_nisanNaturalProperty_mem_P`:
  polynomial-time (`P`) constructivity of the truth-table language.
* `CslibFrontier.Computability.Communication.isNatural_P_nisanNaturalProperty`,
  `CslibFrontier.Computability.Communication.isNatural_PPoly_nisanNaturalProperty`: `P`-naturality
  and `P/poly`-naturality.
-/

public section

namespace CslibFrontier.Computability.Communication

open Finset Cslib Cslib.BitString Cslib.Communication Cslib.Circuits.Boolean
  Cslib.Circuits.Boolean.NaturalProof
  Cslib.Complexity Cslib.MCSP Cslib.Probability Turing.MultiTapeTM Filter
open scoped BigOperators

/-! ### Majority-of-threshold circuits and majority sampling -/

/-- Unweighted majority gate on `s` Boolean inputs: outputs `true` iff at least half of the inputs
are `true` (`s ≤ 2 * weight v`). -/
@[expose] def majGate {s : ℕ} (v : Fin s → Bool) : Bool :=
  decide (s ≤ 2 * BitString.weight v)

/-- Majority of `s` inputs is `true` iff at least half of the inputs are `true`. -/
theorem majGate_eq_true_iff {s : ℕ} (v : Fin s → Bool) :
    majGate v = true ↔ s ≤ 2 * BitString.weight v :=
  decide_eq_true_iff

/-- Majority of `s` inputs is `false` iff fewer than half of the inputs are `true`. -/
theorem majGate_eq_false_iff {s : ℕ} (v : Fin s → Bool) :
    majGate v = false ↔ ¬(s ≤ 2 * BitString.weight v) :=
  decide_eq_false_iff_not

/-- Majority of `s ≥ 1` all-`false` inputs is `false`. -/
@[simp]
theorem majGate_const_false {s : ℕ} (hs : 1 ≤ s) :
    majGate (fun _ : Fin s => false) = false := by
  have hwt : BitString.weight (fun _ : Fin s => false) = 0 := by
    simp [BitString.weight]
  rw [majGate_eq_false_iff, hwt]
  omega

/-- Majority of `s` all-`true` inputs is `true`. -/
@[simp]
theorem majGate_const_true {s : ℕ} :
    majGate (fun _ : Fin s => true) = true := by
  have hwt : BitString.weight (fun _ : Fin s => true) = s := by
    simp [BitString.weight]
  rw [majGate_eq_true_iff, hwt]
  omega

/-- A Boolean function `f : BooleanFunction n` is realizable by a `MAJ_s ∘ THR` circuit (a majority
of `s` real-weight linear threshold gates). -/
@[expose] def IsMajThr (n s : ℕ) (f : BooleanFunction n) : Prop :=
  ∃ (w : Fin s → Fin n → ℝ) (θ : Fin s → ℝ),
    ∀ x, f x = majGate (fun i => WeightedThreshold.ltfEval (w i) (θ i) x)

/-- `IsMajThr n s f` is equivalent to realizability by
`Cslib.Circuits.Boolean.WeightedThreshold.depthTwo`
with top majority gate `⟨s, fun _ => 1, s / 2⟩`. -/
theorem isMajThr_iff_depthTwo (n s : ℕ) (f : BooleanFunction n) :
    IsMajThr n s f ↔
      ∃ (bottom : Fin s → WeightedThreshold.Op) (args : ∀ j, Fin (bottom j).arity → Fin n),
        ∀ x, f x = (WeightedThreshold.depthTwo ⟨s, fun _ => 1, (s : ℝ) / 2⟩ bottom args).eval
          WeightedThreshold.interpretation x 0 := by
  have htop (v : Fin s → Bool) :
      WeightedThreshold.interpretation ⟨s, fun _ => 1, (s : ℝ) / 2⟩ v = majGate v := by
    simp only [WeightedThreshold.interpretation, one_mul, majGate, decide_eq_decide,
      BitString.weight_eq_sum_toNat]
    have hsum : (∑ a : Fin s, ((v a).toNat : ℝ)) = ((∑ a : Fin s, (v a).toNat : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hsum, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm _ (2 : ℝ)]
    exact_mod_cast (Iff.rfl : s ≤ 2 * ∑ a : Fin s, (v a).toNat ↔ s ≤ 2 * ∑ a : Fin s, (v a).toNat)
  constructor
  · rintro ⟨w, θ, hf⟩
    refine ⟨fun j => ⟨n, w j, θ j⟩, fun _ a => a, fun x => ?_⟩
    rw [WeightedThreshold.eval_depthTwo, htop]
    exact hf x
  · rintro ⟨bottom, args, hf⟩
    refine ⟨fun j i => ∑ a with args j a = i, (bottom j).weight a, fun j => (bottom j).threshold,
      fun x => ?_⟩
    rw [hf x, WeightedThreshold.eval_depthTwo, htop]
    congr 1
    funext j
    simp only [WeightedThreshold.interpretation, WeightedThreshold.ltfEval]
    congr 2
    rw [← Finset.sum_fiberwise Finset.univ (args j)
      (fun a => (bottom j).weight a * ((x (args j a)).toNat : ℝ))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.mp ha).2]

/-- Majority sampling for public-coin protocols: if each of `s ≥ 1` Boolean functions `g i` has a
public-coin protocol of depth at most `c` and error at most `1 / (4 * (s + 1))`, then their
majority `majGate (fun i => g i x y)` has a public-coin protocol of depth at most `c` and error
at most `1 / 2 - 1 / (4 * (s + 1))`. -/
theorem majGate_publicCoin_ecomplexity_le {X Y : Type*} {s c : ℕ} (hs : 1 ≤ s)
    (g : Fin s → X → Y → Bool)
    (hg : ∀ i : Fin s, PublicCoin.ecomplexityFun (1 / (4 * (s + 1 : ℝ))) (g i) ≤ c) :
    PublicCoin.ecomplexityFun (1 / 2 - 1 / (4 * (s + 1 : ℝ)))
      (fun x y => majGate (fun i => g i x y)) ≤ c := by
  classical
  choose π hπ hdepth using fun i => PublicCoin.ecomplexity_le_iff.mp (hg i)
  have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hs1pos : (0 : ℝ) < s + 1 := by linarith
  have hne : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
  by_cases hodd : s % 2 = 1
  · -- Odd `s`: pick uniform `i : Fin s` and run `π i`.
    let μ : PublicCoin X Y Bool := (PMF.uniformOfFintype (Fin s)).bind π
    refine PublicCoin.ecomplexity_le_iff.mpr ⟨μ, ?_, ?_⟩
    · intro x _ y _
      let target := majGate (fun j => g j x y)
      have herr_eq : μ.errorProb (fun x y b => majGate (fun i => g i x y) = b) x y =
          (∑ i : Fin s, (π i).errorProb (fun _ _ b => target = b) x y) / s := by
        simp only [PublicCoin.errorProb, PMF.errorProb, μ, PMF.toOuterMeasure_bind_apply,
          PMF.uniformOfFintype_apply, Fintype.card_fin, target]
        rw [tsum_fintype, ENNReal.toReal_sum (fun i _ =>
          ENNReal.mul_ne_top (by simp; omega) (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _))]
        simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          ← Finset.mul_sum, div_eq_inv_mul]
      rw [herr_eq]
      have hterm (i : Fin s) :
          (π i).errorProb (fun _ _ b => target = b) x y ≤
            (if g i x y = target then (0 : ℝ) else 1) + 1 / (4 * (s + 1 : ℝ)) := by
        by_cases hgi : g i x y = target
        · simp only [hgi, ↓reduceIte, zero_add]
          have heq : (π i).errorProb (fun _ _ b => target = b) x y =
              (π i).errorProb (fun x y b => g i x y = b) x y := by
            simp [PublicCoin.errorProb, PMF.errorProb, hgi]
          rw [heq]
          exact hπ i x trivial y trivial
        · simp only [hgi, ↓reduceIte]
          linarith [PublicCoin.errorProb_le_one (μ := π i)
            (R := fun _ _ b => target = b) (x := x) (y := y),
            show (0 : ℝ) ≤ 1 / (4 * (s + 1 : ℝ)) by positivity]
      have hsum : (∑ i : Fin s, (π i).errorProb (fun _ _ b => target = b) x y) ≤
          (#(Finset.univ.filter fun i : Fin s => g i x y ≠ target) : ℝ) +
            s * (1 / (4 * (s + 1 : ℝ))) := by
        calc ∑ i : Fin s, (π i).errorProb (fun _ _ b => target = b) x y
            ≤ ∑ i : Fin s, ((if g i x y = target then (0 : ℝ) else 1) + 1 / (4 * (s + 1 : ℝ))) :=
              Finset.sum_le_sum fun i _ => hterm i
          _ = (∑ i : Fin s, if g i x y ≠ target then (1 : ℝ) else 0) +
                s * (1 / (4 * (s + 1 : ℝ))) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
              congr 1
              refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp_all
          _ = _ := by rw [Finset.sum_boole]
      have hdis : 2 * #(Finset.univ.filter fun i : Fin s => g i x y ≠ target) ≤ s - 1 := by
        have hw := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin s)))
          (fun i => g i x y = true)
        rw [Finset.card_univ, Fintype.card_fin] at hw
        change BitString.weight (fun i => g i x y) + _ = s at hw
        by_cases ht : target = true
        · have hge : s ≤ 2 * BitString.weight (fun i => g i x y) := by
            simpa [target, majGate] using ht
          have hcard : #(Finset.univ.filter fun i : Fin s => g i x y ≠ target) =
              #(Finset.univ.filter fun i : Fin s => ¬(g i x y = true)) := by
            congr 1; ext i; simp [ht]
          rw [hcard]; omega
        · have hlt : 2 * BitString.weight (fun i => g i x y) < s := by
            simpa [target, majGate] using ht
          have hf : target = false := Bool.eq_false_iff.mpr ht
          have hcard : #(Finset.univ.filter fun i : Fin s => g i x y ≠ target) =
              BitString.weight (fun i => g i x y) := by
            unfold BitString.weight; congr 1; ext i; simp [hf]
          rw [hcard]; omega
      have hdisR : (#(Finset.univ.filter fun i : Fin s => g i x y ≠ target) : ℝ) ≤
          ((s : ℝ) - 1) / 2 := by
        have hnat : 2 * #(Finset.univ.filter fun i : Fin s => g i x y ≠ target) + 1 ≤ s := by
          omega
        have hR : (2 * (#(Finset.univ.filter fun i : Fin s => g i x y ≠ target) : ℝ)) + 1 ≤
            (s : ℝ) := by exact_mod_cast hnat
        linarith
      calc (∑ i : Fin s, (π i).errorProb (fun _ _ b => target = b) x y) / s
          ≤ (((s : ℝ) - 1) / 2 + s * (1 / (4 * (s + 1 : ℝ)))) / s :=
            div_le_div_of_nonneg_right (hsum.trans (by linarith)) hspos.le
        _ = 1 / 2 - 1 / (2 * s) + 1 / (4 * (s + 1 : ℝ)) := by field_simp
        _ ≤ 1 / 2 - 1 / (4 * (s + 1 : ℝ)) := by
            have hcmp : (1 : ℝ) / (2 * (s + 1 : ℝ)) ≤ 1 / (2 * s) :=
              one_div_le_one_div_of_le (by positivity) (by linarith)
            have hhalf : (1 : ℝ) / (4 * (s + 1 : ℝ)) + 1 / (4 * (s + 1 : ℝ)) =
                1 / (2 * (s + 1 : ℝ)) := by
              have hne1 : (s : ℝ) + 1 ≠ 0 := by positivity
              field_simp
              ring
            linarith
    · rw [PublicCoin.depth_le_iff]
      intro p hp
      simp only [μ, PMF.mem_support_bind_iff] at hp
      obtain ⟨i, _, hpi⟩ := hp
      exact (PublicCoin.depth_le_depth hpi).trans (hdepth i)
  · -- Even `s`: with probability `s / (s + 1)` run uniform `π i`, with `1 / (s + 1)` output `true`.
    let branch : Fin (s + 1) → PublicCoin X Y Bool := fun k =>
      if h : k.val < s then π ⟨k.val, h⟩ else PMF.pure (.output true)
    let μ : PublicCoin X Y Bool := (PMF.uniformOfFintype (Fin (s + 1))).bind branch
    refine PublicCoin.ecomplexity_le_iff.mpr ⟨μ, ?_, ?_⟩
    · intro x _ y _
      let target := majGate (fun j => g j x y)
      have herr_eq : μ.errorProb (fun x y b => majGate (fun i => g i x y) = b) x y =
          (∑ k : Fin (s + 1), (branch k).errorProb (fun _ _ b => target = b) x y) / (s + 1) := by
        simp only [PublicCoin.errorProb, PMF.errorProb, μ, PMF.toOuterMeasure_bind_apply,
          PMF.uniformOfFintype_apply, Fintype.card_fin, target]
        rw [tsum_fintype, ENNReal.toReal_sum (fun i _ =>
          ENNReal.mul_ne_top (by simp) (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _))]
        simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          ← Finset.mul_sum, div_eq_inv_mul]
        push_cast
        rfl
      rw [herr_eq, Fin.sum_univ_castSucc]
      have hcast (i : Fin s) : branch i.castSucc = π i := by
        simp [branch, i.isLt]
      have hlast : branch (Fin.last s) = PMF.pure (.output true) := by
        simp [branch]
      simp_rw [hcast, hlast]
      have hterm (i : Fin s) :
          (π i).errorProb (fun _ _ b => target = b) x y ≤
            (if g i x y = target then (0 : ℝ) else 1) + 1 / (4 * (s + 1 : ℝ)) := by
        by_cases hgi : g i x y = target
        · simp only [hgi, ↓reduceIte, zero_add]
          have heq : (π i).errorProb (fun _ _ b => target = b) x y =
              (π i).errorProb (fun x y b => g i x y = b) x y := by
            simp [PublicCoin.errorProb, PMF.errorProb, hgi]
          rw [heq]
          exact hπ i x trivial y trivial
        · simp only [hgi, ↓reduceIte]
          linarith [PublicCoin.errorProb_le_one (μ := π i)
            (R := fun _ _ b => target = b) (x := x) (y := y),
            show (0 : ℝ) ≤ 1 / (4 * (s + 1 : ℝ)) by positivity]
      have hlast_err :
          PublicCoin.errorProb (PMF.pure (Protocol.output (X := X) (Y := Y) true))
            (fun _ _ b => target = b) x y = if target = true then 0 else 1 := by
        simp only [PublicCoin.errorProb, PMF.errorProb, PMF.toOuterMeasure_pure_apply]
        by_cases ht : target = true <;> simp [ht]
      have hsum :
          (∑ i : Fin s, (π i).errorProb (fun _ _ b => target = b) x y) +
            (if target = true then (0 : ℝ) else 1) ≤
          ((#(Finset.univ.filter fun i : Fin s => g i x y ≠ target) : ℝ) +
            if target = true then 0 else 1) + s * (1 / (4 * (s + 1 : ℝ))) := by
        have h1 : (∑ i : Fin s, (π i).errorProb (fun _ _ b => target = b) x y) ≤
            (#(Finset.univ.filter fun i : Fin s => g i x y ≠ target) : ℝ) +
              s * (1 / (4 * (s + 1 : ℝ))) := by
          calc ∑ i : Fin s, (π i).errorProb (fun _ _ b => target = b) x y
              ≤ ∑ i : Fin s, ((if g i x y = target then (0 : ℝ) else 1) +
                  1 / (4 * (s + 1 : ℝ))) := Finset.sum_le_sum fun i _ => hterm i
            _ = (∑ i : Fin s, if g i x y ≠ target then (1 : ℝ) else 0) +
                  s * (1 / (4 * (s + 1 : ℝ))) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul]
                congr 1
                refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp_all
            _ = _ := by rw [Finset.sum_boole]
        linarith
      have hdis :
          2 * (#(Finset.univ.filter fun i : Fin s => g i x y ≠ target) +
            if target = true then 0 else 1) ≤ s := by
        have hw := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin s)))
          (fun i => g i x y = true)
        rw [Finset.card_univ, Fintype.card_fin] at hw
        change BitString.weight (fun i => g i x y) + _ = s at hw
        by_cases ht : target = true
        · have hge : s ≤ 2 * BitString.weight (fun i => g i x y) := by
            simpa [target, majGate] using ht
          have hcard : #(Finset.univ.filter fun i : Fin s => g i x y ≠ target) =
              #(Finset.univ.filter fun i : Fin s => ¬(g i x y = true)) := by
            congr 1; ext i; simp [ht]
          rw [hcard]
          simp only [ht, ↓reduceIte, add_zero]
          omega
        · have hlt : 2 * BitString.weight (fun i => g i x y) < s := by
            simpa [target, majGate] using ht
          have hf : target = false := Bool.eq_false_iff.mpr ht
          have hcard : #(Finset.univ.filter fun i : Fin s => g i x y ≠ target) =
              BitString.weight (fun i => g i x y) := by
            unfold BitString.weight; congr 1; ext i; simp [hf]
          rw [hcard]
          simp only [hf, Bool.false_eq_true, ↓reduceIte]
          omega
      have hdisR :
          (#(Finset.univ.filter fun i : Fin s => g i x y ≠ target) : ℝ) +
            (if target = true then 0 else 1) ≤ (s : ℝ) / 2 := by
        have hnat : (2 * (#(Finset.univ.filter fun i : Fin s => g i x y ≠ target) +
            if target = true then 0 else 1) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hdis
        split_ifs at hnat ⊢ <;> linarith
      rw [hlast_err]
      calc ((∑ i : Fin s, (π i).errorProb (fun _ _ b => target = b) x y) +
              if target = true then 0 else 1) / ((s : ℝ) + 1)
          ≤ ((s : ℝ) / 2 + s * (1 / (4 * (s + 1 : ℝ)))) / ((s : ℝ) + 1) :=
            div_le_div_of_nonneg_right (hsum.trans (by linarith)) hs1pos.le
        _ ≤ ((s : ℝ) / 2 + (s + 1) * (1 / (4 * (s + 1 : ℝ)))) / ((s : ℝ) + 1) := by
            gcongr; linarith
        _ = 1 / 2 - 1 / (4 * (s + 1 : ℝ)) := by field_simp; ring
    · rw [PublicCoin.depth_le_iff]
      intro p hp
      simp only [μ, PMF.mem_support_bind_iff] at hp
      obtain ⟨k, _, hpk⟩ := hp
      dsimp only [branch] at hpk
      split_ifs at hpk with hk
      · exact (PublicCoin.depth_le_depth hpk).trans (hdepth ⟨k.val, hk⟩)
      · rw [PMF.support_pure, Set.mem_singleton_iff] at hpk
        subst hpk
        simp

/-- **Nisan's communication upper bound for `MAJ_s ∘ THR`**: every `MAJ_s ∘ THR` circuit on `n`
bits (`s ≥ 1`) has public-coin communication complexity at most
`36 * (⌈log₂(|ι₁| + 2)⌉ + ⌈log₂(4 (s + 1))⌉) + 1` with bias at least `1 / (4 (s + 1))` under
every bipartition `Fin n ≃ ι₁ ⊕ ι₂`. -/
theorem nisan_majThr_ecomplexity_le {n s : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁]
    (hs : 1 ≤ s) (e : Fin n ≃ ι₁ ⊕ ι₂) {f : BooleanFunction n} (hf : IsMajThr n s f) :
    PublicCoin.ecomplexityFun (1 / 2 - 1 / (4 * (s + 1 : ℝ)))
      (fun (x : ι₁ → Bool) (y : ι₂ → Bool) => f (Sum.elim x y ∘ e)) ≤
      36 * (Nat.clog 2 (Fintype.card ι₁ + 2) + Nat.clog 2 (4 * (s + 1))) + 1 := by
  classical
  have instFin₂ : Fintype ι₂ :=
    Fintype.ofInjective (fun b => e.symm (.inr b)) (e.symm.injective.comp Sum.inr_injective)
  obtain ⟨w, θ, hfeq⟩ := hf
  let m := Nat.clog 2 (4 * (s + 1))
  have hm : ((1 / 2 : ℝ) ^ m) ≤ 1 / (4 * (s + 1 : ℝ)) := by
    have hpow : 4 * (s + 1) ≤ 2 ^ m := Nat.le_pow_clog one_lt_two (4 * (s + 1))
    have hpowR : (4 * (s + 1 : ℝ)) ≤ (2 : ℝ) ^ m := by exact_mod_cast hpow
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) hpowR
  have hfun : (fun (x : ι₁ → Bool) (y : ι₂ → Bool) => f (Sum.elim x y ∘ e)) =
      fun x y => majGate (fun i =>
        decide (θ i ≤ (∑ a : ι₁, w i (e.symm (.inl a)) * (x a).toNat) +
          @Finset.sum ι₂ ℝ _ (@Finset.univ ι₂ instFin₂)
            fun b => w i (e.symm (.inr b)) * (y b).toNat)) := by
    funext x y
    rw [hfeq]
    congr 1
    funext i
    simp only [WeightedThreshold.ltfEval]
    congr 2
    rw [← @Equiv.sum_comp (ι₁ ⊕ ι₂) (Fin n) ℝ (@instFintypeSum ι₁ ι₂ _ instFin₂) _ _ e.symm,
      @Fintype.sum_sum_type ι₁ ι₂ ℝ _ instFin₂ _]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by simp
  rw [hfun]
  refine majGate_publicCoin_ecomplexity_le hs _ fun i => ?_
  exact (PublicCoin.ecomplexity_anti hm).trans
    (@ltf_publicCoin_ecomplexity_le ι₁ ι₂ _ instFin₂ (fun a => w i (e.symm (.inl a)))
      (fun b => w i (e.symm (.inr b))) (θ i) m)

/-- **Product-distribution box norm lower bound for `MAJ_s ∘ THR`**: combining Nisan's protocol
with the two-party box norm bound yields an explicit lower bound on `R_2^{μ, ρ}(f)` for every
`MAJ_s ∘ THR` circuit and every product distribution `μ × ρ`. -/
theorem nisan_majThr_boxNorm_ge {n s : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    (hs : 1 ≤ s) (e : Fin n ≃ ι₁ ⊕ ι₂) {f : BooleanFunction n} (hf : IsMajThr n s f)
    (μ : PMF (ι₁ → Bool)) (ρ : PMF (ι₂ → Bool)) :
    (1 / (2 * (s + 1 : ℝ))) ^ 4 ≤
      ((2 : ℝ) ^ (36 * (Nat.clog 2 (Fintype.card ι₁ + 2) + Nat.clog 2 (4 * (s + 1))) + 1)) ^ 4 *
        twoPartyBoxNorm μ ρ (fun x y => f (Sum.elim x y ∘ e)) := by
  have hcc := nisan_majThr_ecomplexity_le hs e hf
  have h := two_mul_gamma_pow_four_le_of_ecomplexity μ ρ
    (fun x y => f (Sum.elim x y ∘ e)) (by positivity : (0 : ℝ) ≤ 1 / (4 * (s + 1 : ℝ))) hcc
  refine le_trans ?_ h
  have heq : 2 * (1 / (4 * (s + 1 : ℝ))) = 1 / (2 * (s + 1 : ℝ)) := by
    have hne1 : (s : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [heq]


/-! ### Canonical balanced bipartition and Nisan's box-norm property -/

/-- Canonical bipartition `Fin n ≃ Fin ((n + 1) / 2) ⊕ Fin (n / 2)` splitting the first `⌈n / 2⌉`
coordinates from the last `⌊n / 2⌋` coordinates. -/
def splitBitStringEquiv (n : ℕ) : Fin n ≃ Fin ((n + 1) / 2) ⊕ Fin (n / 2) :=
  (finCongr (by omega : n = (n + 1) / 2 + n / 2)).trans finSumFinEquiv.symm

/-- Reassemble `x : BitString ((n + 1) / 2)` and `y : BitString (n / 2)` into `BitString n` along
`splitBitStringEquiv n`. -/
def splitBitString (n : ℕ) (x : BitString ((n + 1) / 2)) (y : BitString (n / 2)) : BitString n :=
  Sum.elim x y ∘ splitBitStringEquiv n

/-- Left-half projection of `splitBitString`. -/
@[simp]
theorem splitBitString_symm_inl (n : ℕ) (x : BitString ((n + 1) / 2)) (y : BitString (n / 2))
    (i : Fin ((n + 1) / 2)) :
    splitBitString n x y ((splitBitStringEquiv n).symm (.inl i)) = x i := by
  simp [splitBitString]

/-- Right-half projection of `splitBitString`. -/
@[simp]
theorem splitBitString_symm_inr (n : ℕ) (x : BitString ((n + 1) / 2)) (y : BitString (n / 2))
    (j : Fin (n / 2)) :
    splitBitString n x y ((splitBitStringEquiv n).symm (.inr j)) = y j := by
  simp [splitBitString]

/-- Equivalence between `BitString ((n + 1) / 2) × BitString (n / 2)` and `BitString n`. -/
private def splitBitStringProdEquiv (n : ℕ) :
    BitString ((n + 1) / 2) × BitString (n / 2) ≃ BitString n where
  toFun p := splitBitString n p.1 p.2
  invFun z := (fun i => z ((splitBitStringEquiv n).symm (.inl i)),
    fun j => z ((splitBitStringEquiv n).symm (.inr j)))
  left_inv p := by
    ext i <;> simp [splitBitString]
  right_inv z := by
    funext k
    simp only [splitBitString, Function.comp_apply]
    cases h : splitBitStringEquiv n k with
    | inl i =>
      have hk : (splitBitStringEquiv n).symm (.inl i) = k := by rw [← h]; simp
      simp [hk]
    | inr j =>
      have hk : (splitBitStringEquiv n).symm (.inr j) = k := by rw [← h]; simp
      simp [hk]

/-- Index arithmetic for `BitString.equivFin` on `splitBitString n x y`: least-significant bits come
from `x` and most-significant bits from `y`. -/
private theorem val_equivFin_splitBitString (n : ℕ)
    (x : BitString ((n + 1) / 2)) (y : BitString (n / 2)) :
    (BitString.equivFin n (splitBitString n x y) : ℕ) =
      (BitString.equivFin ((n + 1) / 2) x : ℕ) +
        2 ^ ((n + 1) / 2) * (BitString.equivFin (n / 2) y : ℕ) := by
  have hval (m : ℕ) (z : BitString m) :
      (BitString.equivFin m z : ℕ) = ∑ i : Fin m, (z i).toNat * 2 ^ i.val := by
    simp only [BitString.equivFin, Equiv.trans_apply, finFunctionFinEquiv_apply,
      Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_symm, Equiv.refl_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases z i <;> rfl
  rw [hval, hval, hval, Finset.mul_sum]
  rw [← Equiv.sum_comp (splitBitStringEquiv n).symm, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hidx : ((splitBitStringEquiv n).symm (.inl i) : ℕ) = i.val := by
      simp [splitBitStringEquiv]
    simp [splitBitString, hidx]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hidx : ((splitBitStringEquiv n).symm (.inr j) : ℕ) = (n + 1) / 2 + j.val := by
      simp [splitBitStringEquiv]
    simp only [splitBitString, Function.comp_apply, Equiv.apply_symm_apply, Sum.elim_inr, hidx,
      pow_add]
    ring

/-- The uniform two-party box norm of `f : BooleanFunction n` under the balanced bipartition. -/
noncomputable def balancedBoxNorm (n : ℕ) (f : BooleanFunction n) : ℝ :=
  twoPartyBoxNorm
    (PMF.uniformOfFintype (BitString ((n + 1) / 2)))
    (PMF.uniformOfFintype (BitString (n / 2)))
    (fun x y => f (splitBitString n x y))

/-- The balanced box norm is always nonnegative. -/
theorem balancedBoxNorm_nonneg (n : ℕ) (f : BooleanFunction n) :
    0 ≤ balancedBoxNorm n f :=
  twoPartyBoxNorm_nonneg _ _ _

/-- **Nisan's box-norm natural property**: `f : BooleanFunction n` satisfies
`(2 ^ n * R_2(f)) ^ 3 ≤ 2 ^ (2 * n)` (equivalently `2 ^ n * R_2(f) ≤ 2 ^ (2 n / 3)`). -/
def nisanNaturalProperty (n : ℕ) : Set (BooleanFunction n) :=
  {f | ((2 : ℝ) ^ n * balancedBoxNorm n f) ^ 3 ≤ (2 : ℝ) ^ (2 * n)}

/-- Membership characterization for `nisanNaturalProperty`. -/
theorem mem_nisanNaturalProperty_iff {n : ℕ} {f : BooleanFunction n} :
    f ∈ nisanNaturalProperty n ↔ ((2 : ℝ) ^ n * balancedBoxNorm n f) ^ 3 ≤ (2 : ℝ) ^ (2 * n) :=
  Iff.rfl

/-! ### Largeness (density at least `1 / 2`) -/

/-- Exact uniform expectation of `balancedBoxNorm n f` over `f : BooleanFunction n`. -/
theorem expect_balancedBoxNorm (n : ℕ) :
    𝔼 f : BooleanFunction n, balancedBoxNorm n f =
      ((2 : ℝ) ^ ((n + 1) / 2))⁻¹ + ((2 : ℝ) ^ (n / 2))⁻¹ - ((2 : ℝ) ^ n)⁻¹ := by
  let e : (BitString ((n + 1) / 2) → BitString (n / 2) → Bool) ≃ BooleanFunction n :=
    (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr (splitBitStringProdEquiv n) (Equiv.refl Bool))
  have heq : 𝔼 f : BooleanFunction n, balancedBoxNorm n f =
      𝔼 g : BitString ((n + 1) / 2) → BitString (n / 2) → Bool,
        twoPartyBoxNorm (PMF.uniformOfFintype (BitString ((n + 1) / 2)))
          (PMF.uniformOfFintype (BitString (n / 2))) g := by
    rw [← Fintype.expect_equiv e
      (fun g => twoPartyBoxNorm (PMF.uniformOfFintype _) (PMF.uniformOfFintype _) g)
      (balancedBoxNorm n) fun g => ?_]
    unfold balancedBoxNorm
    congr 1
    funext x y
    change g x y = g ((splitBitStringProdEquiv n).symm (splitBitString n x y)).1
      ((splitBitStringProdEquiv n).symm (splitBitString n x y)).2
    have hinv : (splitBitStringProdEquiv n).symm (splitBitString n x y) = (x, y) :=
      (splitBitStringProdEquiv n).symm_apply_apply (x, y)
    rw [hinv]
  rw [heq, expect_twoPartyBoxNorm_uniform]
  simp only [BitString.card, Nat.cast_pow, Nat.cast_ofNat]
  rw [← pow_add, show (n + 1) / 2 + n / 2 = n by omega]

/-- **Density at least `1 / 2`**: for every `n ≥ 16`, at least half of all `n`-bit Boolean
functions belong to `nisanNaturalProperty n`. -/
theorem nisanNaturalProperty_density_ge_half {n : ℕ} (hn : 16 ≤ n) :
    2 ^ 2 ^ n ≤ 2 * (nisanNaturalProperty n).ncard := by
  classical
  have hmean : 𝔼 f : BooleanFunction n, (2 : ℝ) ^ n * balancedBoxNorm n f =
      (2 : ℝ) ^ (n / 2) + (2 : ℝ) ^ ((n + 1) / 2) - 1 := by
    rw [← Finset.mul_expect, expect_balancedBoxNorm]
    have hsplit : (2 : ℝ) ^ n = (2 : ℝ) ^ ((n + 1) / 2) * (2 : ℝ) ^ (n / 2) := by
      rw [← pow_add, show (n + 1) / 2 + n / 2 = n by omega]
    have h1 : (2 : ℝ) ^ ((n + 1) / 2) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ (n / 2) ≠ 0 := by positivity
    have h3 : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [mul_sub, mul_add, mul_inv_cancel₀ h3, hsplit]
    field_simp
  let B : Finset (BooleanFunction n) := Finset.univ.filter fun f => f ∉ nisanNaturalProperty n
  let G : Finset (BooleanFunction n) := Finset.univ.filter fun f => f ∈ nisanNaturalProperty n
  have hGcard : (nisanNaturalProperty n).ncard = #G := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext f
    simp [G]
  have hBG : #G + #B = 2 ^ 2 ^ n := by
    have h := Finset.card_filter_add_card_filter_not (s :=
      (Finset.univ : Finset (BooleanFunction n)))
      (fun f => f ∈ nisanNaturalProperty n)
    simpa [G, B, BitString.card] using h
  -- Lower-bound the expectation by `(#B / 2 ^ 2 ^ n) * T` where `T = (2 ^ (2 * n)) ^ (1 / 3)`.
  set T : ℝ := ((2 : ℝ) ^ (2 * n)) ^ ((1 : ℝ) / 3)
  have hTpos : 0 < T := by positivity
  have hT3 : T ^ 3 = (2 : ℝ) ^ (2 * n) := by
    rw [← Real.rpow_natCast T 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have hmarkov : (#B : ℝ) / (2 : ℝ) ^ (2 ^ n) * T ≤
      𝔼 f : BooleanFunction n, (2 : ℝ) ^ n * balancedBoxNorm n f := by
    have hcard : (Fintype.card (BooleanFunction n) : ℝ) = (2 : ℝ) ^ (2 ^ n) := by
      simp
    rw [Fintype.expect_eq_sum_div_card, hcard, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc (#B : ℝ) * T = ∑ _f ∈ B, T := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ f ∈ B, (2 : ℝ) ^ n * balancedBoxNorm n f := by
          refine Finset.sum_le_sum fun f hf => ?_
          have hnot : ¬(((2 : ℝ) ^ n * balancedBoxNorm n f) ^ 3 ≤ (2 : ℝ) ^ (2 * n)) :=
            (Finset.mem_filter.mp hf).2
          have hlt : T ^ 3 < ((2 : ℝ) ^ n * balancedBoxNorm n f) ^ 3 := by
            rw [hT3]; exact lt_of_not_ge hnot
          have hnn : 0 ≤ (2 : ℝ) ^ n * balancedBoxNorm n f :=
            mul_nonneg (by positivity) (twoPartyBoxNorm_nonneg _ _ _)
          exact le_of_lt (lt_of_pow_lt_pow_left₀ 3 hnn hlt)
      _ ≤ ∑ f : BooleanFunction n, (2 : ℝ) ^ n * balancedBoxNorm n f :=
          Finset.sum_le_univ_sum_of_nonneg fun f =>
            mul_nonneg (by positivity) (twoPartyBoxNorm_nonneg _ _ _)
  -- Compare `2 * (2^(n/2) + 2^((n+1)/2) - 1)` against `T` by cubing both sides.
  have hcube : (2 * ((2 : ℝ) ^ (n / 2) + (2 : ℝ) ^ ((n + 1) / 2) - 1)) ^ 3 ≤ T ^ 3 := by
    rw [hT3]
    have hstep : (2 : ℝ) ^ (n / 2) + (2 : ℝ) ^ ((n + 1) / 2) - 1 ≤ 3 * (2 : ℝ) ^ (n / 2) := by
      have h1 : (2 : ℝ) ^ ((n + 1) / 2) ≤ 2 * (2 : ℝ) ^ (n / 2) := by
        have hle : (n + 1) / 2 ≤ n / 2 + 1 := by omega
        calc (2 : ℝ) ^ ((n + 1) / 2) ≤ (2 : ℝ) ^ (n / 2 + 1) :=
              pow_le_pow_right₀ (by norm_num) hle
          _ = 2 * (2 : ℝ) ^ (n / 2) := by rw [pow_succ, mul_comm]
      linarith
    have hnn1 : 0 ≤ 2 * ((2 : ℝ) ^ (n / 2) + (2 : ℝ) ^ ((n + 1) / 2) - 1) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (n / 2) := one_le_pow₀ (by norm_num)
      have : (0 : ℝ) ≤ (2 : ℝ) ^ ((n + 1) / 2) := by positivity
      linarith
    calc (2 * ((2 : ℝ) ^ (n / 2) + (2 : ℝ) ^ ((n + 1) / 2) - 1)) ^ 3
        ≤ (6 * (2 : ℝ) ^ (n / 2)) ^ 3 := pow_le_pow_left₀ hnn1 (by linarith) 3
      _ = 216 * (2 : ℝ) ^ (3 * (n / 2)) := by rw [mul_pow, ← pow_mul, mul_comm (n / 2) 3]; norm_num
      _ ≤ 256 * (2 : ℝ) ^ (3 * (n / 2)) := by gcongr; norm_num
      _ = (2 : ℝ) ^ (8 + 3 * (n / 2)) := by rw [pow_add]; norm_num
      _ ≤ (2 : ℝ) ^ (2 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2mean_le_T : 2 * ((2 : ℝ) ^ (n / 2) + (2 : ℝ) ^ ((n + 1) / 2) - 1) ≤ T :=
    le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) hTpos.le hcube
  have hB_half : (2 : ℝ) * (#B : ℝ) ≤ (2 : ℝ) ^ (2 ^ n) := by
    rw [hmean] at hmarkov
    have hmul : (#B : ℝ) * T ≤
      (2 : ℝ) ^ (2 ^ n) * ((2 : ℝ) ^ (n / 2) + (2 : ℝ) ^ ((n + 1) / 2) - 1) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hmarkov
      linarith
    have h2 : 2 * (#B : ℝ) * T ≤ (2 : ℝ) ^ (2 ^ n) * T := by
      calc 2 * (#B : ℝ) * T = 2 * ((#B : ℝ) * T) := by ring
        _ ≤ 2 * ((2 : ℝ) ^ (2 ^ n) * ((2 : ℝ) ^ (n / 2) + (2 : ℝ) ^ ((n + 1) / 2) - 1)) := by
            linarith
        _ = (2 : ℝ) ^ (2 ^ n) * (2 * ((2 : ℝ) ^ (n / 2) + (2 : ℝ) ^ ((n + 1) / 2) - 1)) := by ring
        _ ≤ (2 : ℝ) ^ (2 ^ n) * T := mul_le_mul_of_nonneg_left h2mean_le_T (by positivity)
    exact le_of_mul_le_mul_right h2 hTpos
  have hB_nat : 2 * #B ≤ 2 ^ 2 ^ n := by exact_mod_cast hB_half
  rw [hGcard]
  omega

/-- Nisan's box-norm property is large in the sense of Razborov–Rudich (`IsLarge`). -/
theorem isLarge_nisanNaturalProperty : IsLarge nisanNaturalProperty := by
  refine ⟨1, eventually_atTop.mpr ⟨16, fun n hn => ?_⟩⟩
  have h := nisanNaturalProperty_density_ge_half hn
  have h2 : 2 ^ 1 ≤ 2 ^ (1 * n) := Nat.pow_le_pow_right (by decide) (by omega)
  exact h.trans (Nat.mul_le_mul_right _ (by simpa using h2))

/-! ### Usefulness against `MAJ_{2^{n / 600}} ∘ THR` -/

/-- **Usefulness against exponential-size `MAJ_s ∘ THR` circuits**: for all `n ≥ 300000` and all
`1 ≤ s ≤ 2 ^ (n / 600)`, no function realizable by `MAJ_s ∘ THR` lies in
`nisanNaturalProperty n`. -/
theorem nisanNaturalProperty_notMem_of_isMajThr {n s : ℕ} (hn : 300000 ≤ n) (hs1 : 1 ≤ s)
    (hs : s ≤ 2 ^ (n / 600)) {f : BooleanFunction n} (hf : IsMajThr n s f) :
    f ∉ nisanNaturalProperty n := by
  have hbox := nisan_majThr_boxNorm_ge hs1 (splitBitStringEquiv n) hf
    (PMF.uniformOfFintype (BitString ((n + 1) / 2)))
    (PMF.uniformOfFintype (BitString (n / 2)))
  change (1 / (2 * (s + 1 : ℝ))) ^ 4 ≤
    ((2 : ℝ) ^ (36 * (Nat.clog 2 (Fintype.card (Fin ((n + 1) / 2)) + 2) +
      Nat.clog 2 (4 * (s + 1))) + 1)) ^ 4 * balancedBoxNorm n f at hbox
  rw [Fintype.card_fin] at hbox
  -- Bound `clog 2 ((n + 1) / 2 + 2)` and `clog 2 (4 * (s + 1))`.
  have hclog_n : Nat.clog 2 ((n + 1) / 2 + 2) ≤ n / 2000 + 20 := by
    refine Nat.clog_le_of_le_pow ?_
    have h20 : 2000 ≤ 2 ^ 20 := by norm_num
    have hlin : (n + 1) / 2 + 2 ≤ 2 ^ (n / 2000) * 2 ^ 20 := by
      have hsub : n / 2000 + 1 ≤ 2 ^ (n / 2000) := Nat.lt_two_pow_self
      calc (n + 1) / 2 + 2 ≤ 2000 * (n / 2000 + 1) := by omega
        _ ≤ 2 ^ 20 * 2 ^ (n / 2000) := Nat.mul_le_mul h20 hsub
        _ = 2 ^ (n / 2000) * 2 ^ 20 := Nat.mul_comm _ _
    rwa [pow_add]
  have hs_bound : 4 * (s + 1) ≤ 2 ^ (n / 600 + 3) := by
    have hpow : 1 ≤ 2 ^ (n / 600) := Nat.one_le_two_pow
    calc 4 * (s + 1) ≤ 4 * (2 ^ (n / 600) + 2 ^ (n / 600)) := by omega
      _ = 2 ^ (n / 600 + 3) := by rw [pow_add]; ring
  have hclog_s : Nat.clog 2 (4 * (s + 1)) ≤ n / 600 + 3 :=
    Nat.clog_le_of_le_pow hs_bound
  have hs_real : 2 * (s + 1 : ℝ) ≤ (2 : ℝ) ^ (n / 600 + 2) := by
    have hnat : 2 * (s + 1) ≤ 2 ^ (n / 600 + 2) := by
      have hpow : 1 ≤ 2 ^ (n / 600) := Nat.one_le_two_pow
      calc 2 * (s + 1) ≤ 2 * (2 ^ (n / 600) + 2 ^ (n / 600)) := by omega
        _ = 2 ^ (n / 600 + 2) := by rw [pow_add]; ring
    exact_mod_cast hnat
  set C : ℕ := 36 * (Nat.clog 2 ((n + 1) / 2 + 2) + Nat.clog 2 (4 * (s + 1))) + 1
  have hC : C ≤ 36 * (n / 2000 + n / 600 + 23) + 1 := by omega
  have hpow_total : 4 * (C + (n / 600 + 2)) < n / 3 := by omega
  have hlower : (1 : ℝ) < (2 : ℝ) ^ (n / 3) * balancedBoxNorm n f := by
    have hmul : (1 : ℝ) ≤ ((2 : ℝ) ^ (C + (n / 600 + 2))) ^ 4 * balancedBoxNorm n f := by
      have h1 : (1 : ℝ) ≤ (2 * (s + 1 : ℝ)) ^ 4 * ((2 : ℝ) ^ C) ^ 4 * balancedBoxNorm n f := by
        have hpos : (0 : ℝ) < (2 * (s + 1 : ℝ)) ^ 4 := by positivity
        rw [one_div_pow, one_div, inv_le_iff_one_le_mul₀' hpos] at hbox
        simpa only [mul_assoc] using hbox
      refine h1.trans ?_
      have hle2 : (2 * (s + 1 : ℝ)) ^ 4 * ((2 : ℝ) ^ C) ^ 4 ≤
          ((2 : ℝ) ^ (C + (n / 600 + 2))) ^ 4 := by
        rw [← mul_pow, pow_add (2 : ℝ) C (n / 600 + 2), mul_comm ((2 : ℝ) ^ C)]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right hs_real (by positivity)) 4
      exact mul_le_mul_of_nonneg_right hle2 (twoPartyBoxNorm_nonneg _ _ _)
    have hstrict : ((2 : ℝ) ^ (C + (n / 600 + 2))) ^ 4 < (2 : ℝ) ^ (n / 3) := by
      rw [← pow_mul, mul_comm (C + (n / 600 + 2)) 4]
      exact pow_lt_pow_right₀ (by norm_num) hpow_total
    have hbn_pos : 0 < balancedBoxNorm n f := by
      by_contra h0
      have hle0 : balancedBoxNorm n f ≤ 0 := le_of_not_gt h0
      have hge0 : 0 ≤ balancedBoxNorm n f := twoPartyBoxNorm_nonneg _ _ _
      have heq0 : balancedBoxNorm n f = 0 := le_antisymm hle0 hge0
      rw [heq0, mul_zero] at hmul
      norm_num at hmul
    exact lt_of_le_of_lt hmul (mul_lt_mul_of_pos_right hstrict hbn_pos)
  intro hmem
  simp only [nisanNaturalProperty, Set.mem_ofPred_eq] at hmem
  have hgt : (2 : ℝ) ^ (2 * n) < ((2 : ℝ) ^ n * balancedBoxNorm n f) ^ 3 := by
    have h3 : (1 : ℝ) < ((2 : ℝ) ^ (n / 3) * balancedBoxNorm n f) ^ 3 :=
      one_lt_pow₀ hlower (by decide)
    have hpow : ((2 : ℝ) ^ (n / 3)) ^ 3 ≤ (2 : ℝ) ^ n := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hmul : (2 : ℝ) ^ (2 * n) < (2 : ℝ) ^ (2 * n) * (((2 : ℝ) ^ (n / 3)) ^ 3 *
        balancedBoxNorm n f ^ 3) := by
      rw [← mul_pow]
      exact lt_mul_of_one_lt_right (by positivity) h3
    refine lt_of_lt_of_le hmul ?_
    rw [mul_pow, ← pow_mul (2 : ℝ) n 3, mul_comm n 3]
    have h2n : (2 : ℝ) ^ (2 * n) * ((2 : ℝ) ^ (n / 3)) ^ 3 ≤ (2 : ℝ) ^ (3 * n) := by
      calc (2 : ℝ) ^ (2 * n) * ((2 : ℝ) ^ (n / 3)) ^ 3
          ≤ (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (2 : ℝ) ^ (3 * n) := by rw [← pow_add, show 2 * n + n = 3 * n by omega]
    calc (2 : ℝ) ^ (2 * n) * (((2 : ℝ) ^ (n / 3)) ^ 3 * balancedBoxNorm n f ^ 3)
        = ((2 : ℝ) ^ (2 * n) * ((2 : ℝ) ^ (n / 3)) ^ 3) * balancedBoxNorm n f ^ 3 := by ring
      _ ≤ (2 : ℝ) ^ (3 * n) * balancedBoxNorm n f ^ 3 :=
          mul_le_mul_of_nonneg_right h2n (pow_nonneg (twoPartyBoxNorm_nonneg _ _ _) 3)
  exact not_le_of_gt hgt hmem

/-! ### Polynomial-time (`P`) and `P/poly` constructivity -/

/-- Agreement count `#{y < M₂ | T[x₀ + M₁ * y] = T[x₁ + M₁ * y]}` on a truth-table word `T`. -/
private def rowAgreeCount (T : List Bool) (M₁ M₂ x₀ x₁ : ℕ) : ℕ :=
  ((List.range M₂).map fun y =>
    if T.getD (x₀ + M₁ * y) false == T.getD (x₁ + M₁ * y) false then 1 else 0).sum

/-- Exact integer scaled box norm `4 ^ n * R_2(f)` computed directly from a `2 ^ n`-bit truth
table `T` by summing squared row-correlation counts. -/
private def scaledBoxSum (T : List Bool) (M₁ M₂ : ℕ) : ℕ :=
  ((List.range M₁).map fun x₀ =>
    ((List.range M₁).map fun x₁ =>
      let a := rowAgreeCount T M₁ M₂ x₀ x₁
      let d := (2 * a - M₂) + (M₂ - 2 * a)
      d * d).sum).sum

/-- Polynomial-time decider for the truth-table language of `nisanNaturalProperty`. -/
private def nisanTruthTableDecider (T : List Bool) : Bool :=
  let N := T.length
  let n := Nat.log 2 N
  let M₁ := min N (2 ^ ((n + 1) / 2))
  let M₂ := min N (2 ^ (n / 2))
  decide (0 < N) && decide (2 ^ n = N) && decide ((scaledBoxSum T M₁ M₂) ^ 3 ≤ 2 ^ (5 * n))

private theorem list_sum_map_range (m : ℕ) (g : ℕ → ℕ) :
    ((List.range m).map g).sum = ∑ i : Fin m, g i.val := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

private theorem scaledBoxSum_eq_four_pow_mul_balancedBoxNorm (n : ℕ) (f : BooleanFunction n) :
    (scaledBoxSum (List.ofFn (truthTable n f)) (2 ^ ((n + 1) / 2)) (2 ^ (n / 2)) : ℝ) =
      ((2 : ℝ) ^ (2 * n)) * balancedBoxNorm n f := by
  set T := List.ofFn (truthTable n f)
  set n₁ := (n + 1) / 2
  set n₂ := n / 2
  set M₁ := 2 ^ n₁
  set M₂ := 2 ^ n₂
  have hM₁ : M₁ = Fintype.card (BitString n₁) := by simp [M₁]
  have hM₂ : M₂ = Fintype.card (BitString n₂) := by simp [M₂]
  have hM₁M₂ : M₁ * M₂ = 2 ^ n := by
    simp only [M₁, M₂, ← pow_add, n₁, n₂, show (n + 1) / 2 + n / 2 = n by omega]
  have hget (x : BitString n₁) (y : BitString n₂) :
      T.getD ((BitString.equivFin n₁ x : ℕ) + M₁ * (BitString.equivFin n₂ y : ℕ)) false =
        f (splitBitString n x y) := by
    have hidx : (BitString.equivFin n₁ x : ℕ) + M₁ * (BitString.equivFin n₂ y : ℕ) =
        (BitString.equivFin n (splitBitString n x y) : ℕ) :=
      (val_equivFin_splitBitString n x y).symm
    rw [hidx, List.getD_eq_getElem?_getD]
    have hlt : (BitString.equivFin n (splitBitString n x y) : ℕ) < T.length := by
      simp [T]
    rw [List.getElem?_eq_getElem hlt]
    simp [T, truthTable_apply]
  have hrow (x₀ x₁ : BitString n₁) :
      (((2 * rowAgreeCount T M₁ M₂ (BitString.equivFin n₁ x₀) (BitString.equivFin n₁ x₁) - M₂) +
        (M₂ - 2 * rowAgreeCount T M₁ M₂ (BitString.equivFin n₁ x₀) (BitString.equivFin n₁ x₁)) : ℕ)
          : ℝ) ^ 2 =
      ((M₂ : ℝ) * signCorr (PMF.uniformOfFintype (BitString n₂))
        (fun y => f (splitBitString n x₀ y)) (fun y => f (splitBitString n x₁ y))) ^ 2 := by
    have hagree : rowAgreeCount T M₁ M₂ (BitString.equivFin n₁ x₀) (BitString.equivFin n₁ x₁) =
        #(Finset.univ.filter fun y : BitString n₂ =>
          f (splitBitString n x₀ y) = f (splitBitString n x₁ y)) := by
      unfold rowAgreeCount
      rw [list_sum_map_range, ← (BitString.equivFin n₂).sum_comp, Finset.card_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hget x₀ y, hget x₁ y]
      cases f (splitBitString n x₀ y) <;> cases f (splitBitString n x₁ y) <;> simp
    have hcorr : (M₂ : ℝ) * signCorr (PMF.uniformOfFintype (BitString n₂))
        (fun y => f (splitBitString n x₀ y)) (fun y => f (splitBitString n x₁ y)) =
        2 * (rowAgreeCount T M₁ M₂ (BitString.equivFin n₁ x₀) (BitString.equivFin n₁ x₁) : ℝ) -
          (M₂ : ℝ) := by
      rw [signCorr_eq_two_mul_agree_sub_one,
        Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, ← hM₂]
      have hM₂pos : (M₂ : ℝ) ≠ 0 := by positivity
      have hfilt : #{y : BitString n₂ |
          y ∈ {y | f (splitBitString n x₀ y) = f (splitBitString n x₁ y)}} =
          rowAgreeCount T M₁ M₂ (BitString.equivFin n₁ x₀) (BitString.equivFin n₁ x₁) := by
        rw [hagree]; rfl
      rw [hfilt]
      field_simp
    rw [hcorr]
    set a := rowAgreeCount T M₁ M₂ (BitString.equivFin n₁ x₀) (BitString.equivFin n₁ x₁)
    by_cases h : M₂ ≤ 2 * a
    · have h1 : M₂ - 2 * a = 0 := Nat.sub_eq_zero_of_le h
      rw [h1, add_zero, Nat.cast_sub h]
      push_cast
      ring
    · have hlt : 2 * a ≤ M₂ := by omega
      have h1 : 2 * a - M₂ = 0 := Nat.sub_eq_zero_of_le hlt
      rw [h1, zero_add, Nat.cast_sub hlt]
      push_cast
      ring
  unfold scaledBoxSum balancedBoxNorm
  rw [twoPartyBoxNorm_eq_sum_sq_signCorr]
  rw [list_sum_map_range]
  simp_rw [list_sum_map_range]
  push_cast
  rw [← (BitString.equivFin n₁).sum_comp]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₀ _ => ?_
  rw [← (BitString.equivFin n₁).sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  have hsq : (((2 * rowAgreeCount T M₁ M₂ (BitString.equivFin n₁ x₀) (BitString.equivFin n₁ x₁) -
    M₂) +
      (M₂ - 2 * rowAgreeCount T M₁ M₂ (BitString.equivFin n₁ x₀) (BitString.equivFin n₁ x₁)) : ℕ)
        : ℝ) *
      (((2 * rowAgreeCount T M₁ M₂ (BitString.equivFin n₁ x₀) (BitString.equivFin n₁ x₁) - M₂) +
      (M₂ - 2 * rowAgreeCount T M₁ M₂ (BitString.equivFin n₁ x₀) (BitString.equivFin n₁ x₁)) : ℕ)
        : ℝ) =
      ((M₂ : ℝ) * signCorr (PMF.uniformOfFintype (BitString n₂))
        (fun y => f (splitBitString n x₀ y)) (fun y => f (splitBitString n x₁ y))) ^ 2 := by
    rw [← sq]
    exact hrow x₀ x₁
  simp only [Nat.cast_add] at hsq
  rw [hsq]
  have hM₁' : Fintype.card (BitString ((n + 1) / 2)) = M₁ := hM₁.symm
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hM₁']
  have h4n : (2 : ℝ) ^ (2 * n) = (M₁ : ℝ) ^ 2 * (M₂ : ℝ) ^ 2 := by
    have : (2 : ℝ) ^ (2 * n) = ((2 : ℝ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm n 2]
    rw [this, ← mul_pow]
    have hR : (M₁ : ℝ) * (M₂ : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hM₁M₂
    rw [hR]
  have hM₁pos : (M₁ : ℝ) ≠ 0 := by positivity
  rw [h4n, mul_pow]
  field_simp
  rfl

private theorem nisanTruthTableDecider_iff (T : List Bool) :
    T ∈ (truthTableLanguage nisanNaturalProperty : Set (List Bool)) ↔
      nisanTruthTableDecider T = true := by
  classical
  constructor
  · intro hT
    rcases hT with ⟨n, hlen, hf⟩
    let f : BooleanFunction n :=
      (MCSP.truthTable n).symm (fun i => T[i.val]'(i.isLt.trans_eq hlen.symm))
    have hTeq : T = List.ofFn (truthTable n f) := by
      refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
      simp [f]
    rw [hTeq]
    unfold nisanTruthTableDecider
    have hlen' : (List.ofFn (truthTable n f)).length = 2 ^ n := by simp
    have hlog : Nat.log 2 (2 ^ n) = n := Nat.log_pow one_lt_two n
    have hM₁ : min (2 ^ n) (2 ^ ((n + 1) / 2)) = 2 ^ ((n + 1) / 2) :=
      min_eq_right (Nat.pow_le_pow_right (by decide) (by omega))
    have hM₂ : min (2 ^ n) (2 ^ (n / 2)) = 2 ^ (n / 2) :=
      min_eq_right (Nat.pow_le_pow_right (by decide) (by omega))
    simp only [hlen', hlog, hM₁, hM₂, Nat.two_pow_pos, decide_true, Bool.true_and,
      decide_eq_true_eq]
    have hf' : ((2 : ℝ) ^ n * balancedBoxNorm n f) ^ 3 ≤ (2 : ℝ) ^ (2 * n) := hf
    have hscale := scaledBoxSum_eq_four_pow_mul_balancedBoxNorm n f
    have hR : (scaledBoxSum (List.ofFn (truthTable n f)) (2 ^ ((n +
      1) / 2)) (2 ^ (n / 2)) : ℝ) ^ 3 ≤
        (2 : ℝ) ^ (5 * n) := by
      rw [hscale]
      have hlhs : ((2 : ℝ) ^ (2 * n) * balancedBoxNorm n f) ^ 3 =
          (2 : ℝ) ^ (3 * n) * ((2 : ℝ) ^ n * balancedBoxNorm n f) ^ 3 := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]
        congr 2; omega
      rw [hlhs]
      calc (2 : ℝ) ^ (3 * n) * ((2 : ℝ) ^ n * balancedBoxNorm n f) ^ 3
          ≤ (2 : ℝ) ^ (3 * n) * (2 : ℝ) ^ (2 * n) :=
            mul_le_mul_of_nonneg_left hf' (by positivity)
        _ = (2 : ℝ) ^ (5 * n) := by rw [← pow_add, show 3 * n + 2 * n = 5 * n by omega]
    exact_mod_cast hR
  · intro hdec
    unfold nisanTruthTableDecider at hdec
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hdec
    obtain ⟨⟨hpos, hpow⟩, hbox⟩ := hdec
    set n := Nat.log 2 T.length
    have hM₁ : min T.length (2 ^ ((n + 1) / 2)) = 2 ^ ((n + 1) / 2) := by
      rw [← hpow]
      exact min_eq_right (Nat.pow_le_pow_right (by decide) (by omega))
    have hM₂ : min T.length (2 ^ (n / 2)) = 2 ^ (n / 2) := by
      rw [← hpow]
      exact min_eq_right (Nat.pow_le_pow_right (by decide) (by omega))
    rw [hM₁, hM₂] at hbox
    let vec : BitString (2 ^ n) := fun i => T[i.val]'(by omega)
    let f : BooleanFunction n := (truthTable n).symm vec
    have hTeq : T = List.ofFn (truthTable n f) := by
      refine List.ext_getElem (by simp [hpow]) fun i h1 h2 => ?_
      simp [f, vec]
    rw [hTeq] at hbox ⊢
    rw [show (List.ofFn (truthTable n f) ∈
        (truthTableLanguage nisanNaturalProperty : Set (List Bool))) ↔
        List.ofFn (truthTable n f) ∈ truthTableLanguage nisanNaturalProperty from Iff.rfl,
      ofFn_mem_truthTableLanguage]
    simp only [Equiv.symm_apply_apply, nisanNaturalProperty, Set.mem_ofPred_eq]
    have hscale := scaledBoxSum_eq_four_pow_mul_balancedBoxNorm n f
    have hR : ((2 : ℝ) ^ (2 * n) * balancedBoxNorm n f) ^ 3 ≤ (2 : ℝ) ^ (5 * n) := by
      rw [← hscale]
      exact_mod_cast hbox
    have hlhs : ((2 : ℝ) ^ (2 * n) * balancedBoxNorm n f) ^ 3 =
        (2 : ℝ) ^ (3 * n) * ((2 : ℝ) ^ n * balancedBoxNorm n f) ^ 3 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]
      congr 2; omega
    have hrhs : (2 : ℝ) ^ (5 * n) = (2 : ℝ) ^ (3 * n) * (2 : ℝ) ^ (2 * n) := by
      rw [← pow_add, show 3 * n + 2 * n = 5 * n by omega]
    rw [hlhs, hrhs] at hR
    exact le_of_mul_le_mul_left hR (by positivity)

private theorem computableInPolyTime_rowAgreeCount :
    ComputableInPolyTime
      (fun p : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ =>
        rowAgreeCount p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encBits encUnary) encUnary) encUnary) encUnary)
      encNat := by
  unfold rowAgreeCount
  let encP := encPair (encPair (encPair (encPair encBits encUnary) encUnary) encUnary) encUnary
  have hT : ComputableInPolyTime (fun p : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.1)
      encP encBits := by fun_prop
  have hM₁ : ComputableInPolyTime (fun p : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.2)
      encP encUnary := by fun_prop
  have hM₂ : ComputableInPolyTime (fun p : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.2)
      encP encUnary := by fun_prop
  have hx₀ : ComputableInPolyTime (fun p : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ => p.1.2)
      encP encUnary := by fun_prop
  have hx₁ : ComputableInPolyTime (fun p : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ => p.2)
      encP encUnary := by fun_prop
  have hbody : ComputableInPolyTime
      (fun q : ((((List Bool × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        if q.1.1.1.1.1.getD (q.1.1.2 + q.1.1.1.1.2 * q.2) false ==
           q.1.1.1.1.1.getD (q.1.2 + q.1.1.1.1.2 * q.2) false then (1 : ℕ) else 0)
      (encPair encP encUnary) encNat := by
    have hb0 : ComputableInPolyTime
        (fun q : ((((List Bool × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
          q.1.1.1.1.1.getD (q.1.1.2 + q.1.1.1.1.2 * q.2) false)
        (encPair encP encUnary) encBool :=
      ComputableInPolyTime.bitsGetDWithInput (by fun_prop) (by fun_prop) false
    have hb1 : ComputableInPolyTime
        (fun q : ((((List Bool × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
          q.1.1.1.1.1.getD (q.1.2 + q.1.1.1.1.2 * q.2) false)
        (encPair encP encUnary) encBool :=
      ComputableInPolyTime.bitsGetDWithInput (by fun_prop) (by fun_prop) false
    have heq : ComputableInPolyTime
        (fun q : ((((List Bool × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
          q.1.1.1.1.1.getD (q.1.1.2 + q.1.1.1.1.2 * q.2) false ==
            q.1.1.1.1.1.getD (q.1.2 + q.1.1.1.1.2 * q.2) false)
        (encPair encP encUnary) encBool := by fun_prop
    exact heq.ite' (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0)
  exact ComputableInPolyTime.binary_sum.comp
    (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hM₂) hbody)

private theorem computableInPolyTime_scaledBoxSum :
    ComputableInPolyTime
      (fun p : (List Bool × ℕ) × ℕ => scaledBoxSum p.1.1 p.1.2 p.2)
      (encPair (encPair encBits encUnary) encUnary) encNat := by
  unfold scaledBoxSum
  let encA := encPair (encPair encBits encUnary) encUnary
  have hM₁ : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ => p.1.2) encA encUnary := by
    fun_prop
  have hinnerBody : ComputableInPolyTime
      (fun q : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ =>
        let a := rowAgreeCount q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2
        let d := (2 * a - q.1.1.2) + (q.1.1.2 - 2 * a)
        d * d)
      (encPair (encPair encA encUnary) encUnary) encNat := by
    have ha : ComputableInPolyTime
        (fun q : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ =>
          rowAgreeCount q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
        (encPair (encPair encA encUnary) encUnary) encNat := computableInPolyTime_rowAgreeCount
    have hM₂b : ComputableInPolyTime
        (fun q : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.2)
        (encPair (encPair encA encUnary) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have h2a : ComputableInPolyTime
        (fun q : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ =>
          2 * rowAgreeCount q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
        (encPair (encPair encA encUnary) encUnary) encNat :=
      ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) ha
    have hd : ComputableInPolyTime
        (fun q : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ =>
          (2 * rowAgreeCount q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2 - q.1.1.2) +
            (q.1.1.2 - 2 * rowAgreeCount q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2))
        (encPair (encPair encA encUnary) encUnary) encNat :=
      ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_sub' h2a hM₂b)
        (ComputableInPolyTime.binary_sub' hM₂b h2a)
    exact ComputableInPolyTime.binary_mul' hd hd
  have houterBody : ComputableInPolyTime
      (fun r : ((List Bool × ℕ) × ℕ) × ℕ =>
        ((List.range r.1.1.2).map fun x₁ =>
          let a := rowAgreeCount r.1.1.1 r.1.1.2 r.1.2 r.2 x₁
          let d := (2 * a - r.1.2) + (r.1.2 - 2 * a)
          d * d).sum)
      (encPair encA encUnary) encNat :=
    ComputableInPolyTime.binary_sum.comp
      (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp (by fun_prop)) hinnerBody)
  exact ComputableInPolyTime.binary_sum.comp
    (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hM₁) houterBody)

private theorem computableInPolyTime_deciderOf (F : List Bool → ℕ → ℕ → ℕ)
    (hF : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ => F p.1.1 p.1.2 p.2)
      (encPair (encPair encBits encUnary) encUnary) encNat) :
    ComputableInPolyTime
      (fun T : List Bool =>
        let N := T.length
        let n := Nat.log 2 N
        let M₁ := min N (2 ^ ((n + 1) / 2))
        let M₂ := min N (2 ^ (n / 2))
        decide (0 < N) && decide (2 ^ n = N) && decide ((F T M₁ M₂) ^ 3 ≤ 2 ^ (5 * n)))
      encBits encBool := by
  have hN : ComputableInPolyTime (fun T : List Bool => T.length) encBits encUnary :=
    ComputableInPolyTime.length_bits
  have hn : ComputableInPolyTime (fun T : List Bool => Nat.log 2 T.length) encBits encUnary :=
    ComputableInPolyTime.unary_log_two.comp hN
  have hdiv1 : ComputableInPolyTime (fun T : List Bool => (Nat.log 2 T.length + 1) / 2)
      encBits encUnary :=
    (ComputableInPolyTime.unary_div_const 2).comp
      (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1))
  have hdiv2 : ComputableInPolyTime (fun T : List Bool => Nat.log 2 T.length / 2)
      encBits encUnary :=
    (ComputableInPolyTime.unary_div_const 2).comp hn
  have h5n : ComputableInPolyTime (fun T : List Bool => 5 * Nat.log 2 T.length)
      encBits encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 5) hn
  have hM₁ : ComputableInPolyTime
      (fun T : List Bool => min T.length (2 ^ ((Nat.log 2 T.length + 1) / 2)))
      encBits encUnary :=
    ComputableInPolyTime.binary_min_unary' hN (ComputableInPolyTime.binary_two_pow.comp hdiv1)
  have hM₂ : ComputableInPolyTime
      (fun T : List Bool => min T.length (2 ^ (Nat.log 2 T.length / 2)))
      encBits encUnary :=
    ComputableInPolyTime.binary_min_unary' hN (ComputableInPolyTime.binary_two_pow.comp hdiv2)
  have hsum : ComputableInPolyTime
      (fun T : List Bool => F T
        (min T.length (2 ^ ((Nat.log 2 T.length + 1) / 2)))
        (min T.length (2 ^ (Nat.log 2 T.length / 2))))
      encBits encNat :=
    hF.comp ((ComputableInPolyTime.id'.prod hM₁).prod hM₂)
  have hNb : ComputableInPolyTime (fun T : List Bool => T.length) encBits encNat :=
    ComputableInPolyTime.unary_to_binary.comp hN
  have hc1 : ComputableInPolyTime (fun T : List Bool => decide (0 < T.length)) encBits encBool :=
    ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0) hNb
  have hle_of {f g : List Bool → ℕ}
      (hf : ComputableInPolyTime f encBits encNat) (hg : ComputableInPolyTime g encBits encNat) :
      ComputableInPolyTime (fun T => decide (f T ≤ g T)) encBits encBool := by
    have hite : ComputableInPolyTime
        (fun T => if decide (g T < f T) then false else true) encBits encBool :=
      (ComputableInPolyTime.binary_lt' hg hf).ite'
        (ComputableInPolyTime.const false) (ComputableInPolyTime.const true)
    have heq : (fun T => decide (f T ≤ g T)) =
        (fun T => if decide (g T < f T) then false else true) := by
      funext T
      by_cases h : f T ≤ g T
      · have hlt : ¬(g T < f T) := not_lt.mpr h
        simp [h, hlt]
      · have hlt : g T < f T := lt_of_not_ge h
        simp [h, hlt]
    rw [heq]
    exact hite
  have hand_of {p q : List Bool → Bool}
      (hp : ComputableInPolyTime p encBits encBool)
      (hq : ComputableInPolyTime q encBits encBool) :
      ComputableInPolyTime (fun T => p T && q T) encBits encBool := by
    have hite : ComputableInPolyTime (fun T => if p T then q T else false) encBits encBool :=
      hp.ite' hq (ComputableInPolyTime.const false)
    have heq : (fun T => p T && q T) = (fun T => if p T then q T else false) := by
      funext T; cases p T <;> rfl
    rw [heq]
    exact hite
  have hc2 : ComputableInPolyTime
      (fun T : List Bool => decide (2 ^ Nat.log 2 T.length = T.length)) encBits encBool := by
    have hpow : ComputableInPolyTime (fun T : List Bool => 2 ^ Nat.log 2 T.length) encBits encNat :=
      ComputableInPolyTime.binary_two_pow.comp hn
    have hboth := hand_of (hle_of hpow hNb) (hle_of hNb hpow)
    have heq : (fun T : List Bool => decide (2 ^ Nat.log 2 T.length = T.length)) =
        (fun T => decide (2 ^ Nat.log 2 T.length ≤ T.length) &&
          decide (T.length ≤ 2 ^ Nat.log 2 T.length)) := by
      funext T
      by_cases h1 : 2 ^ Nat.log 2 T.length ≤ T.length <;>
        by_cases h2 : T.length ≤ 2 ^ Nat.log 2 T.length <;>
        simp [h1, h2, le_antisymm_iff]
    rw [heq]
    exact hboth
  have hcube : ComputableInPolyTime (fun x : ℕ => x ^ 3) encNat encNat := by
    have h2 : ComputableInPolyTime (fun x : ℕ => x * x) encNat encNat :=
      ComputableInPolyTime.binary_mul' ComputableInPolyTime.id' ComputableInPolyTime.id'
    have h3 : ComputableInPolyTime (fun x : ℕ => x * x * x) encNat encNat :=
      ComputableInPolyTime.binary_mul' h2 ComputableInPolyTime.id'
    have heq : (fun x : ℕ => x ^ 3) = (fun x : ℕ => x * x * x) := by funext x; ring
    rw [heq]
    exact h3
  have hsum3 : ComputableInPolyTime
      (fun T : List Bool => (F T
        (min T.length (2 ^ ((Nat.log 2 T.length + 1) / 2)))
        (min T.length (2 ^ (Nat.log 2 T.length / 2)))) ^ 3)
      encBits encNat :=
    hcube.comp hsum
  have hc3 : ComputableInPolyTime
      (fun T : List Bool => decide ((F T
        (min T.length (2 ^ ((Nat.log 2 T.length + 1) / 2)))
        (min T.length (2 ^ (Nat.log 2 T.length / 2)))) ^ 3 ≤ 2 ^ (5 * Nat.log 2 T.length)))
      encBits encBool :=
    hle_of hsum3 (ComputableInPolyTime.binary_two_pow.comp h5n)
  exact hand_of (hand_of hc1 hc2) hc3

private theorem computableInPolyTime_nisanTruthTableDecider :
    ComputableInPolyTime nisanTruthTableDecider encBits encBool :=
  computableInPolyTime_deciderOf scaledBoxSum computableInPolyTime_scaledBoxSum

/-- **Polynomial-time constructivity**: the truth-table language of `nisanNaturalProperty` belongs
to `P` (`Cslib.Complexity.P`). -/
theorem truthTableLanguage_nisanNaturalProperty_mem_P :
    ((truthTableLanguage nisanNaturalProperty : Language Bool) : Set (List Bool)) ∈
      Complexity.P encBits :=
  ⟨nisanTruthTableDecider, computableInPolyTime_nisanTruthTableDecider, nisanTruthTableDecider_iff⟩

/-- **`P`-naturality** of Nisan's box-norm property. -/
theorem isNatural_P_nisanNaturalProperty :
    IsNatural {L : Language Bool | (L : Set (List Bool)) ∈ Complexity.P encBits}
      nisanNaturalProperty :=
  ⟨nisanNaturalProperty, fun _ => le_rfl, isLarge_nisanNaturalProperty,
    truthTableLanguage_nisanNaturalProperty_mem_P⟩

/-- **`P/poly`-naturality** of Nisan's box-norm property. -/
theorem isNatural_PPoly_nisanNaturalProperty :
    IsNatural PPoly nisanNaturalProperty :=
  isNatural_P_nisanNaturalProperty.PPoly_of_P

end CslibFrontier.Computability.Communication
