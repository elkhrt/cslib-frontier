module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Multilinear.Balancing
public import CslibFrontier.Computability.Circuit.Arithmetic.Multilinear.DepthFour
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Rat.Defs

/-!
# Depth Reductions for Syntactically Multi-$k$-ic Circuits

Proves general depth-$2\Delta$ and depth-4 depth reductions for syntactically multi-$k$-ic
circuits over any commutative ring `K`, together with lower-bound amplification from depth-4
syntactically multilinear circuits to general syntactically multilinear circuits:

* Any syntactically multi-$k$-ic circuit `C` in `n` variables of edge count at most `s` (`s ≥ 2`)
  has an equivalent syntactically multi-$k$-ic $(\Sigma\Pi)^\Delta$ circuit `C'` (`Δ ≥ 1`) of
  total size (gates + edges) at most `s ^ (c * Δ * max 1 ((k * n / Real.log s) ^ (1 / Δ)))`.
* At `Δ = 2`, this yields an equivalent depth-4 ($\Sigma\Pi\Sigma\Pi$) syntactically
  multi-$k$-ic circuit of size `s ^ (O(√(k * n / Real.log s)))`.
* Any $n$-variate polynomial family requiring depth-4 syntactically multilinear circuits of size
  `n ^ Ω(√d(n))` with `d(n) = ω(n / log n)` cannot be computed by any polynomially bounded family
  of syntactically multilinear circuits.

## Main results

* `CslibFrontier.Circuits.Arithmetic.Multilinear.balanced_depth_reduction_delta`: Inductive
  $(\Sigma\Pi)^\Delta$ depth reduction for balanced `SPCircuit`s.
* `CslibFrontier.Circuits.Arithmetic.Multilinear.multiKic_depth_reduction_delta`: General
  depth-$2\Delta$ reduction for binary syntactically multi-$k$-ic circuits.
* `CslibFrontier.Circuits.Arithmetic.Multilinear.multiKic_depth_reduction_delta_sp`: General
  depth-$2\Delta$ reduction for unbounded fan-in syntactically multi-$k$-ic `SPCircuit`s.
* `CslibFrontier.Circuits.Arithmetic.Multilinear.multiKic_depth_reduction_depth_four`: Depth-4
  specialization for binary syntactically multi-$k$-ic circuits.
* `CslibFrontier.Circuits.Arithmetic.Multilinear.multiKic_depth_reduction_depth_four_sp`: Depth-4
  specialization for unbounded fan-in syntactically multi-$k$-ic `SPCircuit`s.
* `CslibFrontier.Circuits.Arithmetic.Multilinear.multilinear_superpoly_of_depth_four_lb`:
  Superpolynomial lower bound for binary syntactically multilinear circuits from depth-4 lower
  bounds.
* `CslibFrontier.Circuits.Arithmetic.Multilinear.multilinear_superpoly_of_depth_four_lb_sp`:
  Superpolynomial lower bound for unbounded fan-in syntactically multilinear `SPCircuit`s from
  depth-4 lower bounds.
* `CslibFrontier.Circuits.Arithmetic.Multilinear.depth_reduction_nonvacuous_witness`: Concrete
  4-variable multilinear circuit witness satisfying all depth-reduction hypotheses simultaneously.
-/

public section

namespace CslibFrontier.Circuits.Arithmetic.Multilinear

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

/-! ### Elementary real logarithm and power helpers -/

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_two_lt_d9
  linarith

private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_two_gt_d9
  linarith

private theorem logb_two_ge_one {S : ℕ} (hS : 2 ≤ S) : 1 ≤ Real.logb 2 (S : ℝ) := by
  have hS2 : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : Real.log 2 ≤ Real.log (S : ℝ) := Real.log_le_log (by norm_num) hS2
  rw [Real.logb, one_le_div hlog2]
  exact hle

private theorem log_le_logb_two {s S : ℕ} (hs : 2 ≤ s) (hS : s ≤ S) :
    Real.log (s : ℝ) ≤ Real.logb 2 (S : ℝ) := by
  have hs0 : (0 : ℝ) < (s : ℝ) := by positivity
  have hsS : (s : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hlogS : 0 < Real.log (S : ℝ) := Real.log_pos (by
    have : (1 : ℝ) < (s : ℝ) := by exact_mod_cast (show 1 < s by omega)
    linarith)
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := log_two_le_one
  have h1 : Real.log (s : ℝ) ≤ Real.log (S : ℝ) := Real.log_le_log hs0 hsS
  have h2 : Real.log (S : ℝ) ≤ Real.log (S : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2pos]
    nlinarith
  exact le_trans h1 h2

private theorem two_rpow_eq_rpow_div_logb {S : ℕ} (hS : 2 ≤ S) (x : ℝ) :
    (2 : ℝ) ^ x = (S : ℝ) ^ (x / Real.logb 2 (S : ℝ)) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  have hLpos : 0 < Real.logb 2 (S : ℝ) := lt_of_lt_of_le zero_lt_one (logb_two_ge_one hS)
  have h2L : (2 : ℝ) ^ Real.logb 2 (S : ℝ) = (S : ℝ) :=
    Real.rpow_logb (by norm_num) (by norm_num) hSpos
  calc (2 : ℝ) ^ x
      = (2 : ℝ) ^ (Real.logb 2 (S : ℝ) * (x / Real.logb 2 (S : ℝ))) := by
          congr 1; field_simp [ne_of_gt hLpos]
    _ = ((2 : ℝ) ^ Real.logb 2 (S : ℝ)) ^ (x / Real.logb 2 (S : ℝ)) :=
          Real.rpow_mul (by norm_num) _ _
    _ = (S : ℝ) ^ (x / Real.logb 2 (S : ℝ)) := by rw [h2L]

private theorem real_le_two_mul_two_rpow {x : ℝ} (hx : 0 ≤ x) :
    x ≤ 2 * (2 : ℝ) ^ x := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_log_two
  have hexp : x * Real.log 2 ≤ Real.exp (x * Real.log 2) := by
    linarith [Real.add_one_le_exp (x * Real.log 2)]
  have hpow : (2 : ℝ) ^ x = Real.exp (Real.log 2 * x) := Real.rpow_def_of_pos (by norm_num) x
  rw [mul_comm] at hexp
  rw [← hpow] at hexp
  nlinarith

/-! ### Inductive $(\Sigma\Pi)^\Delta$ reduction from balanced circuits -/

/-- Strengthened inductive $(\Sigma\Pi)^\Delta$ depth reduction from a balanced `SPCircuit` `C`
for balanced circuits: for every depth parameter `Δ ≥ 1`, size parameter
`S ≥ max 2 (1 + edgeCount C)`, weight bound `M`, and wire `g₀` with `|\mathrm{Var}(g₀)| ≤ M`, there
exists
an equivalent $(\Sigma\Pi)^\Delta$ circuit `C'` with `.add` output gate, gate-wire degree vectors
bounded by `spVarVec C.program g₀`, and total size (gates + edges) at most
`S ^ (50 * Δ * max 1 ((M / log₂ S) ^ (1 / Δ)))`. -/
theorem balanced_depth_reduction_delta {K : Type*} [CommSemiring K] {n : ℕ}
    (C : SPCircuit K n) (hbal : IsBalancedSP C)
    {S : ℕ} (hS2 : 2 ≤ S) (hSE : 1 + edgeCount C ≤ S) :
    ∀ (Δ : ℕ), 1 ≤ Δ → ∀ (M : ℕ) (g₀ : Wire n C.size),
      varWeight (spVarVec C.program g₀) ≤ M →
      ∃ C' : SPCircuit K n,
        C'.polynomial = spPoly C.program g₀ ∧
        IsSigmaPiDelta Δ C' ∧
        (∀ k : Fin C'.size, spVarVec C'.program (.gate k) ≤ spVarVec C.program g₀) ∧
        (∃ (k₀ : Fin C'.size) (bm : ℕ) (bc : Fin bm → K),
          C'.outputs 0 = .gate k₀ ∧ (C'.program.lines k₀).op = .add bm bc) ∧
        ((C'.size + edgeCount C' : ℕ) : ℝ) ≤
          (S : ℝ) ^ ((50 : ℝ) * (Δ : ℝ) *
            max 1 (((M : ℝ) / Real.logb 2 (S : ℝ)) ^ ((1 : ℝ) / (Δ : ℝ)))) := by
  have hS1r : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast (show 1 ≤ S by omega)
  have hS2r : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS2
  have hSpos : (0 : ℝ) < (S : ℝ) := by linarith
  have hLge1 : 1 ≤ Real.logb 2 (S : ℝ) := logb_two_ge_one hS2
  have hLpos : 0 < Real.logb 2 (S : ℝ) := by linarith
  have hdirect : ∀ (Δ M : ℕ) (g₀ : Wire n C.size), 1 ≤ Δ →
      varWeight (spVarVec C.program g₀) ≤ M →
      ∃ C' : SPCircuit K n,
        C'.polynomial = spPoly C.program g₀ ∧
        IsSigmaPiDelta Δ C' ∧
        (∀ k : Fin C'.size, spVarVec C'.program (.gate k) ≤ spVarVec C.program g₀) ∧
        (∃ (k₀ : Fin C'.size) (bm : ℕ) (bc : Fin bm → K),
          C'.outputs 0 = .gate k₀ ∧ (C'.program.lines k₀).op = .add bm bc) ∧
        ((C'.size + edgeCount C' : ℕ) : ℝ) ≤
          (S : ℝ) ^ ((2 * (M : ℝ) + 2) / Real.logb 2 (S : ℝ)) := by
    intro Δ M g₀ hΔ hM
    let rB := buildBottomSigmaPi (spPoly C.program g₀) (spVarVec C.program g₀) M
      (degreeOf_spPoly_le C.program g₀) hM
    refine ⟨rB.1, rB.2.1, ?_, rB.2.2.2.2.1, rB.2.2.2.2.2.2.2, ?_⟩
    · rw [isSigmaPiDelta_iff]
      exact ⟨le_trans rB.2.2.1 hΔ, le_trans rB.2.2.2.1 (by omega)⟩
    · have hG := rB.2.2.2.2.2.1
      have hE := rB.2.2.2.2.2.2.1
      have hnat : rB.1.size + edgeCount rB.1 ≤ 2 ^ (2 * M + 2) := by
        have hM1 : M + 1 ≤ 2 ^ M := nat_add_one_le_two_pow M
        have h12M : 1 ≤ 2 ^ M := Nat.one_le_pow M 2 (by omega)
        have hpow : 2 ^ (2 * M + 2) = 4 * (2 ^ M * 2 ^ M) := by
          rw [Nat.pow_add, two_mul, Nat.pow_add]; ring
        have hcomb : (2 ^ M + 1) + (M + 1) * 2 ^ M = (M + 2) * 2 ^ M + 1 := by ring
        rw [hpow]
        nlinarith
      have hcast : ((rB.1.size + edgeCount rB.1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((2 * (M : ℝ) + 2)) := by
        have h1 : ((rB.1.size + edgeCount rB.1 : ℕ) : ℝ) ≤ ((2 ^ (2 * M + 2) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        have h2 : ((2 ^ (2 * M + 2) : ℕ) : ℝ) = (2 : ℝ) ^ ((2 * (M : ℝ) + 2)) := by
          push_cast
          rw [← Real.rpow_natCast]
          push_cast
          rfl
        linarith
      rwa [two_rpow_eq_rpow_div_logb hS2] at hcast
  intro Δ
  induction Δ with
  | zero => intro h; omega
  | succ d ih =>
    intro hΔ M g₀ hM
    by_cases hd0 : d = 0
    · subst hd0
      obtain ⟨C', hpoly, hspd, hvar, hout, hsize⟩ := hdirect 1 M g₀ le_rfl hM
      refine ⟨C', hpoly, hspd, hvar, hout, le_trans hsize ?_⟩
      refine Real.rpow_le_rpow_of_exponent_le hS1r ?_
      have h1 : ((1 : ℝ) / ((0 + 1 : ℕ) : ℝ)) = 1 := by norm_num
      rw [h1, Real.rpow_one]
      have hdiv : (2 * (M : ℝ) + 2) / Real.logb 2 (S : ℝ) =
          2 * ((M : ℝ) / Real.logb 2 (S : ℝ)) + 2 / Real.logb 2 (S : ℝ) := by ring
      rw [hdiv]
      have h2L : 2 / Real.logb 2 (S : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hLpos]; linarith
      have hmax1 : 1 ≤ max (1 : ℝ) ((M : ℝ) / Real.logb 2 (S : ℝ)) := le_max_left _ _
      have hmax2 : (M : ℝ) / Real.logb 2 (S : ℝ) ≤ max (1 : ℝ) ((M : ℝ) / Real.logb 2 (S : ℝ)) :=
        le_max_right _ _
      push_cast
      linarith
    · have hd1 : 1 ≤ d := by omega
      have hΔpos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
      have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
      let L := Real.logb 2 (S : ℝ)
      let x := (M : ℝ) / L
      by_cases hx1 : x ≤ 1
      · obtain ⟨C', hpoly, hspd, hvar, hout, hsize⟩ := hdirect (d + 1) M g₀ hΔ hM
        refine ⟨C', hpoly, hspd, hvar, hout, le_trans hsize ?_⟩
        refine Real.rpow_le_rpow_of_exponent_le hS1r ?_
        have hdiv : (2 * (M : ℝ) + 2) / L = 2 * x + 2 / L := by dsimp only [x]; ring
        rw [hdiv]
        have h2L : 2 / L ≤ 2 := by rw [div_le_iff₀ hLpos]; linarith
        have hmax1 : 1 ≤ max (1 : ℝ) (x ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ))) := le_max_left _ _
        have hd2 : (2 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ d + 1 by omega)
        nlinarith
      · have hxgt1 : 1 < x := lt_of_not_ge hx1
        have hxpos : 0 < x := by linarith
        let R := x ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ))
        have hRgt1 : 1 < R := Real.one_lt_rpow hxgt1 (by positivity)
        have hRpos : 0 < R := by linarith
        have hmaxR : max (1 : ℝ) R = R := max_eq_right (le_of_lt hRgt1)
        let treal := (M : ℝ) / R
        have htreal_eq : treal = L * x ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) := by
          have hM_eq : (M : ℝ) = L * x := by
            dsimp only [x]
            rw [mul_div_cancel₀ _ (ne_of_gt hLpos)]
          have hsub : (1 : ℝ) - (1 : ℝ) / ((d + 1 : ℕ) : ℝ) = (d : ℝ) / ((d + 1 : ℕ) : ℝ) := by
            push_cast; field_simp; ring
          calc treal = (L * x) / x ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) := by
                dsimp only [treal, R]; rw [hM_eq]
            _ = L * (x ^ (1 : ℝ) / x ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ))) := by
                rw [mul_div_assoc, Real.rpow_one]
            _ = L * x ^ ((1 : ℝ) - (1 : ℝ) / ((d + 1 : ℕ) : ℝ)) := by
                rw [Real.rpow_sub hxpos]
            _ = L * x ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) := by rw [hsub]
        have htreal_gt1 : 1 < treal := by
          rw [htreal_eq]
          have hpow1 : 1 < x ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) :=
            Real.one_lt_rpow hxgt1 (by positivity)
          nlinarith
        let t := Nat.floor treal
        have ht1 : 1 ≤ t := Nat.le_floor (by norm_cast; exact le_of_lt htreal_gt1)
        have htPos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
        have ht_le : (t : ℝ) ≤ treal := Nat.floor_le (by linarith)
        have htreal_lt : treal < (t : ℝ) + 1 := Nat.lt_floor_add_one treal
        have htreal_le2t : treal ≤ 2 * (t : ℝ) := by
          have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
          linarith
        have hM_div_t : (M : ℝ) / (t : ℝ) ≤ 2 * R := by
          rw [div_le_iff₀ htPos]
          have h1 : (M : ℝ) = treal * R := by dsimp only [treal]; field_simp
          nlinarith
        have ht_rpow_le : ((t : ℝ) / L) ^ ((1 : ℝ) / (d : ℝ)) ≤ R := by
          have htL : (t : ℝ) / L ≤ x ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) := by
            rw [div_le_iff₀ hLpos]
            calc (t : ℝ) ≤ treal := ht_le
              _ = L * x ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) := htreal_eq
              _ = x ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) * L := mul_comm _ _
          have hnonneg : 0 ≤ (t : ℝ) / L := by positivity
          calc ((t : ℝ) / L) ^ ((1 : ℝ) / (d : ℝ))
              ≤ (x ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ))) ^ ((1 : ℝ) / (d : ℝ)) :=
                Real.rpow_le_rpow hnonneg htL (by positivity)
            _ = x ^ (((d : ℝ) / ((d + 1 : ℕ) : ℝ)) * ((1 : ℝ) / (d : ℝ))) :=
                (Real.rpow_mul (le_of_lt hxpos) _ _).symm
            _ = R := by
                dsimp only [R]; congr 1; field_simp
        have hmaxT : max (1 : ℝ) (((t : ℝ) / L) ^ ((1 : ℝ) / (d : ℝ))) ≤ R :=
          max_le (le_of_lt hRgt1) ht_rpow_le
        let Rset := reachableWires C.program g₀
        let decomp := balanced_top_layer_decomp C hbal g₀ ht1
        let Rsmall := (Rset.filter fun w ↦ decide (varWeight (spVarVec C.program w) ≤ t)).toList
        have hRcard : Rset.card ≤ S := by
          have h1 := card_reachableWires_le C.program g₀
          rw [← edgeCount_eq] at h1
          exact le_trans h1 hSE
        have hRsmallLen : Rsmall.length ≤ S := by
          rw [Finset.length_toList]
          exact le_trans (Finset.card_filter_le _ _) hRcard
        let subBound : ℕ := Nat.floor ((S : ℝ) ^ ((50 : ℝ) * (d : ℝ) * R))
        have hsubEx : ∀ w ∈ Rsmall, ∃ Cw : SPCircuit K n,
            Cw.polynomial = spPoly C.program w ∧
            IsSigmaPiDelta d Cw ∧
            (∀ k : Fin Cw.size, spVarVec Cw.program (.gate k) ≤ spVarVec C.program w) ∧
            (∃ (k₀ : Fin Cw.size) (bm : ℕ) (bc : Fin bm → K),
              Cw.outputs 0 = .gate k₀ ∧ (Cw.program.lines k₀).op = .add bm bc) ∧
            Cw.size + edgeCount Cw ≤ subBound := by
          intro w hw
          have hwt : varWeight (spVarVec C.program w) ≤ t :=
            of_decide_eq_true (Finset.mem_filter.mp (Finset.mem_toList.mp hw)).2
          obtain ⟨Cw, hpoly, hspd, hvar, hout, hsz⟩ := ih hd1 t w hwt
          refine ⟨Cw, hpoly, hspd, hvar, hout, ?_⟩
          refine Nat.le_floor ?_
          exact le_trans hsz (Real.rpow_le_rpow_of_exponent_le hS1r (by nlinarith))
        classical
        let subC : Wire n C.size → SPCircuit K n := fun w ↦
          if hw : w ∈ Rsmall then Classical.choose (hsubEx w hw)
          else (buildBottomSigmaPi (0 : MvPolynomial (Fin n) K) 0 0
            (fun i ↦ by simp [MvPolynomial.degreeOf_zero]) (by simp)).1
        have hsubSpec : ∀ w ∈ Rsmall,
            (subC w).polynomial = spPoly C.program w ∧
            (subC w).productDepth ≤ d ∧
            (subC w).depth ≤ 2 * d ∧
            (∀ k : Fin (subC w).size, spVarVec (subC w).program (.gate k) ≤ spVarVec C.program w) ∧
            (∃ (k₀ : Fin (subC w).size) (bm : ℕ) (bc : Fin bm → K),
              (subC w).outputs 0 = .gate k₀ ∧ ((subC w).program.lines k₀).op = .add bm bc) ∧
            (subC w).size + edgeCount (subC w) ≤ subBound := by
          intro w hw
          have hsubEq : subC w = Classical.choose (hsubEx w hw) := by
            simp only [subC, hw, ↓reduceDIte]
          rw [hsubEq]
          have hs := Classical.choose_spec (hsubEx w hw)
          have hspd := (isSigmaPiDelta_iff d _).mp hs.2.1
          exact ⟨hs.1, hspd.1, hspd.2, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩
        let D := 16 * varWeight (spVarVec C.program g₀) / t
        let res := composeSumProd Rsmall subC (spPoly C.program) (spVarVec C.program)
          (spVarVec C.program g₀) d (2 * d) subBound subBound (1 + 4 * D) decomp.terms
          (fun w hw ↦ (hsubSpec w hw).1)
          (fun w hw ↦ by
            rcases (hsubSpec w hw).2.2.2.2.1 with ⟨k₀, _, _, hk₀, _⟩
            rw [hk₀]; exact (hsubSpec w hw).2.2.2.1 k₀)
          (fun w hw k ↦ le_trans ((hsubSpec w hw).2.2.2.1 k)
            (spVarVec_le_of_mem_reachableWires C.program
              (Finset.mem_filter.mp (Finset.mem_toList.mp hw)).1))
          (fun w hw ↦ (hsubSpec w hw).2.1)
          (fun w hw ↦ (hsubSpec w hw).2.2.1)
          (fun w hw ↦ le_trans (Nat.le_add_right _ _) (hsubSpec w hw).2.2.2.2.2)
          (fun w hw ↦ le_trans (Nat.le_add_left _ _) (hsubSpec w hw).2.2.2.2.2)
          (fun p hp w hw ↦ Finset.mem_toList.mpr (Finset.mem_filter.mpr
            ⟨decomp.mem_reachable p hp w hw, decide_eq_true (decomp.weight_le p hp w hw)⟩))
          decomp.prod_len_le
          decomp.varSum_le
          (fun w hw ↦ (hsubSpec w hw).2.2.2.2.1)
          Set.univ t
          (fun w hw ↦ ⟨Set.mem_univ _,
            of_decide_eq_true (Finset.mem_filter.mp (Finset.mem_toList.mp hw)).2⟩)
        refine ⟨res.1, ?_, ?_, res.2.2.2.2.1, res.2.2.2.2.2.2.2.1, ?_⟩
        · rw [res.2.1, decomp.poly_eq]
        · rw [isSigmaPiDelta_iff]
          exact ⟨res.2.2.1, by have := res.2.2.2.1; omega⟩
        · rw [hmaxR]
          have hG := res.2.2.2.2.2.1
          have hE := res.2.2.2.2.2.2.1
          have hDle : (D : ℝ) ≤ 32 * R := by
            have hD1 : D ≤ 16 * M / t := Nat.div_le_div_right (by omega)
            have hD2 : ((16 * M / t : ℕ) : ℝ) ≤ (16 * M : ℝ) / (t : ℝ) := by
              rw [le_div_iff₀ htPos]
              exact_mod_cast Nat.div_mul_le_self (16 * M) t
            have hD3 : (D : ℝ) ≤ ((16 * M / t : ℕ) : ℝ) := by exact_mod_cast hD1
            have hD4 : (16 * M : ℝ) / (t : ℝ) = 16 * ((M : ℝ) / (t : ℝ)) := by ring
            linarith
          have htopLe : (decomp.terms.length : ℝ) ≤ (S : ℝ) ^ (32 * R) := by
            have h1 : decomp.terms.length ≤ S ^ D :=
              le_trans decomp.length_le (Nat.pow_le_pow_left (max_le (by omega) hRcard) D)
            have h2 : (decomp.terms.length : ℝ) ≤ (S : ℝ) ^ (D : ℝ) := by
              rw [Real.rpow_natCast]; exact_mod_cast h1
            exact le_trans h2 (Real.rpow_le_rpow_of_exponent_le hS1r hDle)
          have hsubReal : (subBound : ℝ) ≤ (S : ℝ) ^ ((50 : ℝ) * (d : ℝ) * R) :=
            Nat.floor_le (Real.rpow_nonneg (le_of_lt hSpos) _)
          have hterm1 : (2 * Rsmall.length * subBound : ℝ) ≤
              (S : ℝ) ^ ((50 : ℝ) * (d : ℝ) * R + 2) := by
            have hRsmallr : (Rsmall.length : ℝ) ≤ (S : ℝ) := by exact_mod_cast hRsmallLen
            have h2S : (2 : ℝ) * (Rsmall.length : ℝ) ≤ (S : ℝ) ^ (2 : ℝ) := by
              calc (2 : ℝ) * (Rsmall.length : ℝ)
                  ≤ (S : ℝ) * (S : ℝ) :=
                    mul_le_mul hS2r hRsmallr (Nat.cast_nonneg _) (le_of_lt hSpos)
                _ = (S : ℝ) ^ (2 : ℝ) := by
                    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
            have hmul : (2 * Rsmall.length * subBound : ℝ) ≤
                (S : ℝ) ^ (2 : ℝ) * (S : ℝ) ^ ((50 : ℝ) * (d : ℝ) * R) :=
              mul_le_mul h2S hsubReal (Nat.cast_nonneg _) (Real.rpow_nonneg (le_of_lt hSpos) _)
            rw [← Real.rpow_add hSpos, add_comm] at hmul
            exact hmul
          have hfac : (3 + 4 * (D : ℝ)) ≤ (S : ℝ) ^ ((9 : ℝ) + R) := by
            have h1 : (3 + 4 * (D : ℝ)) ≤ 131 * R := by linarith only [hDle, hRgt1]
            have h2 : R ≤ 2 * (2 : ℝ) ^ R := real_le_two_mul_two_rpow (le_of_lt hRpos)
            have h3 : (262 : ℝ) ≤ (2 : ℝ) ^ (9 : ℝ) := by
              rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
            have h4 : (2 : ℝ) ^ ((9 : ℝ) + R) ≤ (S : ℝ) ^ ((9 : ℝ) + R) :=
              Real.rpow_le_rpow (by norm_num) hS2r (by linarith only [hRpos])
            rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at h4
            have h5 : (262 : ℝ) * (2 : ℝ) ^ R ≤ (2 : ℝ) ^ (9 : ℝ) * (2 : ℝ) ^ R :=
              mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (by norm_num) R)
            linarith only [h1, h2, h4, h5]
          have hterm2 : (decomp.terms.length : ℝ) * (3 + 4 * (D : ℝ)) + 1 ≤
              (S : ℝ) ^ ((43 : ℝ) * R) := by
            have h1 : (decomp.terms.length : ℝ) * (3 + 4 * (D : ℝ)) ≤
                (S : ℝ) ^ (32 * R) * (S : ℝ) ^ ((9 : ℝ) + R) :=
              mul_le_mul htopLe hfac (by positivity) (Real.rpow_nonneg (le_of_lt hSpos) _)
            rw [← Real.rpow_add hSpos] at h1
            have hexp : 32 * R + (9 + R) ≤ 42 * R := by linarith only [hRgt1]
            have h2 : (S : ℝ) ^ (32 * R + (9 + R)) ≤ (S : ℝ) ^ (42 * R) :=
              Real.rpow_le_rpow_of_exponent_le hS1r hexp
            have hge1 : (1 : ℝ) ≤ (S : ℝ) ^ (42 * R) :=
              Real.one_le_rpow hS1r (by linarith only [hRpos])
            have h3 : (S : ℝ) ^ (42 * R) + (S : ℝ) ^ (42 * R) ≤
                (S : ℝ) ^ (1 : ℝ) * (S : ℝ) ^ (42 * R) := by
              rw [Real.rpow_one]
              have := mul_le_mul_of_nonneg_right hS2r (Real.rpow_nonneg (le_of_lt hSpos) (42 * R))
              linarith only [this]
            rw [← Real.rpow_add hSpos] at h3
            have h4 : (S : ℝ) ^ (1 + 42 * R) ≤ (S : ℝ) ^ (43 * R) :=
              Real.rpow_le_rpow_of_exponent_le hS1r (by linarith only [hRgt1])
            linarith only [h1, h2, hge1, h3, h4]
          have hsumNat : res.1.size + edgeCount res.1 ≤
              2 * Rsmall.length * subBound + decomp.terms.length * (3 + 4 * D) + 1 := by
            have hcomb : Rsmall.length * subBound + decomp.terms.length + 1 +
                (Rsmall.length * subBound + decomp.terms.length * (1 + 4 * D) +
                  decomp.terms.length) =
                2 * Rsmall.length * subBound + decomp.terms.length * (3 + 4 * D) + 1 := by ring
            have hadd := Nat.add_le_add hG hE
            rw [hcomb] at hadd
            exact hadd
          have hsumReal : ((res.1.size + edgeCount res.1 : ℕ) : ℝ) ≤
              (2 * Rsmall.length * subBound : ℝ) +
                ((decomp.terms.length : ℝ) * (3 + 4 * (D : ℝ)) + 1) := by
            have hcast : ((res.1.size + edgeCount res.1 : ℕ) : ℝ) ≤
                ((2 * Rsmall.length * subBound + decomp.terms.length * (3 + 4 * D) + 1 : ℕ) : ℝ) :=
              by exact_mod_cast hsumNat
            push_cast at hcast ⊢
            linarith only [hcast]
          have hdR1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
          have hcommon1 : (S : ℝ) ^ ((50 : ℝ) * (d : ℝ) * R + 2) ≤
              (S : ℝ) ^ (((50 : ℝ) * (d : ℝ) + 49) * R) :=
            Real.rpow_le_rpow_of_exponent_le hS1r (by nlinarith only [hRgt1])
          have hcommon2 : (S : ℝ) ^ ((43 : ℝ) * R) ≤
              (S : ℝ) ^ (((50 : ℝ) * (d : ℝ) + 49) * R) :=
            Real.rpow_le_rpow_of_exponent_le hS1r (by nlinarith only [hdR1, hRpos])
          have hdbl : (S : ℝ) ^ (((50 : ℝ) * (d : ℝ) + 49) * R) +
              (S : ℝ) ^ (((50 : ℝ) * (d : ℝ) + 49) * R) ≤
              (S : ℝ) ^ (1 : ℝ) * (S : ℝ) ^ (((50 : ℝ) * (d : ℝ) + 49) * R) := by
            rw [Real.rpow_one]
            have hnn : 0 ≤ (S : ℝ) ^ (((50 : ℝ) * (d : ℝ) + 49) * R) :=
              Real.rpow_nonneg (le_of_lt hSpos) _
            have := mul_le_mul_of_nonneg_right hS2r hnn
            linarith only [this]
          rw [← Real.rpow_add hSpos] at hdbl
          have hfin : (S : ℝ) ^ (1 + ((50 : ℝ) * (d : ℝ) + 49) * R) ≤
              (S : ℝ) ^ ((50 : ℝ) * ((d + 1 : ℕ) : ℝ) * R) := by
            refine Real.rpow_le_rpow_of_exponent_le hS1r ?_
            push_cast
            nlinarith only [hRgt1]
          linarith only [hsumReal, hterm1, hterm2, hcommon1, hcommon2, hdbl, hfin]

/-! ### General depth-$2\Delta$ and depth-4 reductions -/

/-- General depth-$2\Delta$ reduction for binary syntactically multi-$k$-ic arithmetic circuits
over any commutative ring `K`: any syntactically multi-$k$-ic circuit `C` in `n` variables of edge
count at most `s` (`2 ≤ s`) has an equivalent syntactically multi-$k$-ic $(\Sigma\Pi)^\Delta$
circuit `C'` (`1 ≤ Δ`) of size (gates + edges) at most
`s ^ (1150 * Δ * max 1 ((k * n / Real.log s) ^ (1 / Δ)))`. -/
theorem multiKic_depth_reduction_delta {K : Type*} [CommRing K] {n k s Δ : ℕ}
    (C : Circuit (arithSignature K) n 1) (hmk : IsArithMultiKic k C)
    (hs2 : 2 ≤ s) (hs : edgeCount C ≤ s) (hΔ : 1 ≤ Δ) :
    ∃ C' : SPCircuit K n,
      C'.polynomial = C.polynomial 0 ∧
      IsSPMultiKic k C' ∧
      IsSigmaPiDelta Δ C' ∧
      ((C'.size + edgeCount C' : ℕ) : ℝ) ≤
        (s : ℝ) ^ ((1150 : ℝ) * (Δ : ℝ) *
          max 1 (((k * n : ℝ) / Real.log (s : ℝ)) ^ ((1 : ℝ) / (Δ : ℝ)))) := by
  obtain ⟨Cbal, hpolyB, hszB, _, hbalB, _, hmkB⟩ := balancing_circuits C
  have hmkB' : IsSPMultiKic k Cbal := hmkB k hmk
  let S := max s (1 + edgeCount Cbal)
  have hS2 : 2 ≤ S := le_trans hs2 (le_max_left _ _)
  have hSE : 1 + edgeCount Cbal ≤ S := le_max_right _ _
  have hW : varWeight (spVarVec Cbal.program (Cbal.outputs 0)) ≤ k * n := by
    rw [varWeight_eq_sum]
    calc (∑ i : Fin n, spVarVec Cbal.program (Cbal.outputs 0) i)
        ≤ ∑ _i : Fin n, k := Finset.sum_le_sum fun i _ ↦ (isSPMultiKic_iff k Cbal).mp hmkB' _ i
      _ = n * k := by simp
      _ = k * n := Nat.mul_comm _ _
  obtain ⟨C', hpoly', hspd', hvar', _, hsz'⟩ :=
    balanced_depth_reduction_delta Cbal hbalB hS2 hSE Δ hΔ (k * n) (Cbal.outputs 0) hW
  have hmkC' : IsSPMultiKic k C' := by
    rw [isSPMultiKic_iff]
    intro w i
    cases w with
    | input j =>
      simpa only [spVarVec_input] using (isSPMultiKic_iff k Cbal).mp hmkB' (.input j) i
    | gate g' =>
      exact le_trans (hvar' g' i) ((isSPMultiKic_iff k Cbal).mp hmkB' (Cbal.outputs 0) i)
  have hSle : S ≤ s ^ 23 := by
    have hs1 : s ≤ s ^ 23 := by
      calc s = s ^ 1 := (pow_one s).symm
        _ ≤ s ^ 23 := Nat.pow_le_pow_right (by omega) (by omega)
    have hEbal : 1 + edgeCount Cbal ≤ s ^ 23 := by
      have h1 : edgeCount C + 1 ≤ 2 * s := by omega
      have h2 : 548 * (edgeCount C + 1) ^ 6 ≤ 35072 * s ^ 6 := by
        calc 548 * (edgeCount C + 1) ^ 6 ≤ 548 * (2 * s) ^ 6 :=
              Nat.mul_le_mul_left 548 (Nat.pow_le_pow_left h1 6)
          _ = 35072 * s ^ 6 := by ring
      have h3 : 35073 ≤ s ^ 17 := by
        calc 35073 ≤ 2 ^ 17 := by norm_num
          _ ≤ s ^ 17 := Nat.pow_le_pow_left hs2 17
      have h4 : 1 ≤ s ^ 6 := Nat.one_le_pow 6 s (by omega)
      have h5 : 1 + 35072 * s ^ 6 ≤ 35073 * s ^ 6 := by omega
      have h6 : 35073 * s ^ 6 ≤ s ^ 17 * s ^ 6 := Nat.mul_le_mul_right _ h3
      have h7 : s ^ 17 * s ^ 6 = s ^ 23 := by rw [← Nat.pow_add]
      omega
    exact max_le hs1 hEbal
  have hspos : (0 : ℝ) < (s : ℝ) := by positivity
  have hs1r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  have hS1r : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast (show 1 ≤ S by omega)
  have hlogs_pos : 0 < Real.log (s : ℝ) := Real.log_pos (by
    exact_mod_cast (show 1 < s by omega))
  have hlogLe : Real.log (s : ℝ) ≤ Real.logb 2 (S : ℝ) := log_le_logb_two hs2 (le_max_left _ _)
  have hdivLe : ((k * n : ℕ) : ℝ) / Real.logb 2 (S : ℝ) ≤ (k * n : ℝ) / Real.log (s : ℝ) := by
    push_cast
    exact div_le_div_of_nonneg_left (by positivity) hlogs_pos hlogLe
  have hrpowLe : (((k * n : ℕ) : ℝ) / Real.logb 2 (S : ℝ)) ^ ((1 : ℝ) / (Δ : ℝ)) ≤
      ((k * n : ℝ) / Real.log (s : ℝ)) ^ ((1 : ℝ) / (Δ : ℝ)) :=
    Real.rpow_le_rpow
      (div_nonneg (Nat.cast_nonneg _) (le_of_lt (lt_of_lt_of_le hlogs_pos hlogLe)))
      hdivLe (by positivity)
  have hmaxLe : max (1 : ℝ) ((((k * n : ℕ) : ℝ) / Real.logb 2 (S : ℝ)) ^ ((1 : ℝ) / (Δ : ℝ))) ≤
      max (1 : ℝ) (((k * n : ℝ) / Real.log (s : ℝ)) ^ ((1 : ℝ) / (Δ : ℝ))) :=
    max_le_max_left 1 hrpowLe
  have hSreal : (S : ℝ) ≤ (s : ℝ) ^ (23 : ℝ) := by
    rw [show (23 : ℝ) = ((23 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast hSle
  refine ⟨C', ?_, hmkC', hspd', ?_⟩
  · rw [hpoly', ← spCircuit_polynomial_eq_spPoly, hpolyB]
  · let E := max (1 : ℝ) (((k * n : ℝ) / Real.log (s : ℝ)) ^ ((1 : ℝ) / (Δ : ℝ)))
    have hEpos : 0 ≤ (50 : ℝ) * (Δ : ℝ) * E := by positivity
    calc ((C'.size + edgeCount C' : ℕ) : ℝ)
        ≤ (S : ℝ) ^ ((50 : ℝ) * (Δ : ℝ) *
            max 1 ((((k * n : ℕ) : ℝ) / Real.logb 2 (S : ℝ)) ^ ((1 : ℝ) / (Δ : ℝ)))) := hsz'
      _ ≤ (S : ℝ) ^ ((50 : ℝ) * (Δ : ℝ) * E) :=
            Real.rpow_le_rpow_of_exponent_le hS1r (by
              have : (0 : ℝ) ≤ (50 : ℝ) * (Δ : ℝ) := by positivity
              exact mul_le_mul_of_nonneg_left hmaxLe this)
      _ ≤ ((s : ℝ) ^ (23 : ℝ)) ^ ((50 : ℝ) * (Δ : ℝ) * E) :=
            Real.rpow_le_rpow (le_of_lt hSpos) hSreal hEpos
      _ = (s : ℝ) ^ ((23 : ℝ) * ((50 : ℝ) * (Δ : ℝ) * E)) :=
            (Real.rpow_mul (le_of_lt hspos) _ _).symm
      _ = (s : ℝ) ^ ((1150 : ℝ) * (Δ : ℝ) * E) := by congr 1; ring

/-- General depth-$2\Delta$ reduction for unbounded fan-in
`SPCircuit`s over any commutative ring `K`: any syntactically multi-$k$-ic `SPCircuit` `C` in `n`
variables of edge count at most `s` (`2 ≤ s`) has an equivalent syntactically multi-$k$-ic
$(\Sigma\Pi)^\Delta$ circuit `C'` (`1 ≤ Δ`) of size (gates + edges) at most
`s ^ (1550 * Δ * max 1 ((k * n / Real.log s) ^ (1 / Δ)))`. -/
theorem multiKic_depth_reduction_delta_sp {K : Type*} [CommRing K] {n k s Δ : ℕ}
    (C : SPCircuit K n) (hmk : IsSPMultiKic k C)
    (hs2 : 2 ≤ s) (hs : edgeCount C ≤ s) (hΔ : 1 ≤ Δ) :
    ∃ C' : SPCircuit K n,
      C'.polynomial = C.polynomial ∧
      IsSPMultiKic k C' ∧
      IsSigmaPiDelta Δ C' ∧
      ((C'.size + edgeCount C' : ℕ) : ℝ) ≤
        (s : ℝ) ^ ((1550 : ℝ) * (Δ : ℝ) *
          max 1 (((k * n : ℝ) / Real.log (s : ℝ)) ^ ((1 : ℝ) / (Δ : ℝ)))) := by
  obtain ⟨Cbal, hpolyB, hszB, _, hbalB, _, hmkB⟩ := balancing_circuits_sp C
  have hmkB' : IsSPMultiKic k Cbal := hmkB k hmk
  let S := max s (1 + edgeCount Cbal)
  have hS2 : 2 ≤ S := le_trans hs2 (le_max_left _ _)
  have hSE : 1 + edgeCount Cbal ≤ S := le_max_right _ _
  have hW : varWeight (spVarVec Cbal.program (Cbal.outputs 0)) ≤ k * n := by
    rw [varWeight_eq_sum]
    calc (∑ i : Fin n, spVarVec Cbal.program (Cbal.outputs 0) i)
        ≤ ∑ _i : Fin n, k := Finset.sum_le_sum fun i _ ↦ (isSPMultiKic_iff k Cbal).mp hmkB' _ i
      _ = n * k := by simp
      _ = k * n := Nat.mul_comm _ _
  obtain ⟨C', hpoly', hspd', hvar', _, hsz'⟩ :=
    balanced_depth_reduction_delta Cbal hbalB hS2 hSE Δ hΔ (k * n) (Cbal.outputs 0) hW
  have hmkC' : IsSPMultiKic k C' := by
    rw [isSPMultiKic_iff]
    intro w i
    cases w with
    | input j =>
      simpa only [spVarVec_input] using (isSPMultiKic_iff k Cbal).mp hmkB' (.input j) i
    | gate g' =>
      exact le_trans (hvar' g' i) ((isSPMultiKic_iff k Cbal).mp hmkB' (Cbal.outputs 0) i)
  have hSle : S ≤ s ^ 31 := by
    have hs1 : s ≤ s ^ 31 := by
      calc s = s ^ 1 := (pow_one s).symm
        _ ≤ s ^ 31 := Nat.pow_le_pow_right (by omega) (by omega)
    have hEbal : 1 + edgeCount Cbal ≤ s ^ 31 := by
      have h1 : 4 * edgeCount C + 1 ≤ 5 * s := by omega
      have h2 : 548 * (4 * edgeCount C + 1) ^ 6 ≤ 8562500 * s ^ 6 := by
        calc 548 * (4 * edgeCount C + 1) ^ 6 ≤ 548 * (5 * s) ^ 6 :=
              Nat.mul_le_mul_left 548 (Nat.pow_le_pow_left h1 6)
          _ = 8562500 * s ^ 6 := by ring
      have h3 : 8562501 ≤ s ^ 25 := by
        calc 8562501 ≤ 2 ^ 25 := by norm_num
          _ ≤ s ^ 25 := Nat.pow_le_pow_left hs2 25
      have h4 : 1 ≤ s ^ 6 := Nat.one_le_pow 6 s (by omega)
      have h5 : 1 + 8562500 * s ^ 6 ≤ 8562501 * s ^ 6 := by omega
      have h6 : 8562501 * s ^ 6 ≤ s ^ 25 * s ^ 6 := Nat.mul_le_mul_right _ h3
      have h7 : s ^ 25 * s ^ 6 = s ^ 31 := by rw [← Nat.pow_add]
      omega
    exact max_le hs1 hEbal
  have hspos : (0 : ℝ) < (s : ℝ) := by positivity
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  have hS1r : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast (show 1 ≤ S by omega)
  have hlogs_pos : 0 < Real.log (s : ℝ) := Real.log_pos (by
    exact_mod_cast (show 1 < s by omega))
  have hlogLe : Real.log (s : ℝ) ≤ Real.logb 2 (S : ℝ) := log_le_logb_two hs2 (le_max_left _ _)
  have hdivLe : ((k * n : ℕ) : ℝ) / Real.logb 2 (S : ℝ) ≤ (k * n : ℝ) / Real.log (s : ℝ) := by
    push_cast
    exact div_le_div_of_nonneg_left (by positivity) hlogs_pos hlogLe
  have hrpowLe : (((k * n : ℕ) : ℝ) / Real.logb 2 (S : ℝ)) ^ ((1 : ℝ) / (Δ : ℝ)) ≤
      ((k * n : ℝ) / Real.log (s : ℝ)) ^ ((1 : ℝ) / (Δ : ℝ)) :=
    Real.rpow_le_rpow
      (div_nonneg (Nat.cast_nonneg _) (le_of_lt (lt_of_lt_of_le hlogs_pos hlogLe)))
      hdivLe (by positivity)
  have hmaxLe : max (1 : ℝ) ((((k * n : ℕ) : ℝ) / Real.logb 2 (S : ℝ)) ^ ((1 : ℝ) / (Δ : ℝ))) ≤
      max (1 : ℝ) (((k * n : ℝ) / Real.log (s : ℝ)) ^ ((1 : ℝ) / (Δ : ℝ))) :=
    max_le_max_left 1 hrpowLe
  have hSreal : (S : ℝ) ≤ (s : ℝ) ^ (31 : ℝ) := by
    rw [show (31 : ℝ) = ((31 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast hSle
  refine ⟨C', ?_, hmkC', hspd', ?_⟩
  · rw [hpoly', ← spCircuit_polynomial_eq_spPoly, hpolyB]
  · let E := max (1 : ℝ) (((k * n : ℝ) / Real.log (s : ℝ)) ^ ((1 : ℝ) / (Δ : ℝ)))
    have hEpos : 0 ≤ (50 : ℝ) * (Δ : ℝ) * E := by positivity
    calc ((C'.size + edgeCount C' : ℕ) : ℝ)
        ≤ (S : ℝ) ^ ((50 : ℝ) * (Δ : ℝ) *
            max 1 ((((k * n : ℕ) : ℝ) / Real.logb 2 (S : ℝ)) ^ ((1 : ℝ) / (Δ : ℝ)))) := hsz'
      _ ≤ (S : ℝ) ^ ((50 : ℝ) * (Δ : ℝ) * E) :=
            Real.rpow_le_rpow_of_exponent_le hS1r (by
              have : (0 : ℝ) ≤ (50 : ℝ) * (Δ : ℝ) := by positivity
              exact mul_le_mul_of_nonneg_left hmaxLe this)
      _ ≤ ((s : ℝ) ^ (31 : ℝ)) ^ ((50 : ℝ) * (Δ : ℝ) * E) :=
            Real.rpow_le_rpow (le_of_lt hSpos) hSreal hEpos
      _ = (s : ℝ) ^ ((31 : ℝ) * ((50 : ℝ) * (Δ : ℝ) * E)) :=
            (Real.rpow_mul (le_of_lt hspos) _ _).symm
      _ = (s : ℝ) ^ ((1550 : ℝ) * (Δ : ℝ) * E) := by congr 1; ring

/-- Depth-4 reduction for binary syntactically multi-$k$-ic arithmetic circuits over
any commutative ring `K`: any syntactically multi-$k$-ic circuit `C` in `n` variables of edge count
at most `s` (`2 ≤ s`) has an equivalent syntactically multi-$k$-ic depth-4 ($\Sigma\Pi\Sigma\Pi$,
`IsSigmaPiDelta 2`) circuit `C'` of size (gates + edges) at most
`s ^ (2300 * max 1 (√(k * n / Real.log s)))`. -/
theorem multiKic_depth_reduction_depth_four {K : Type*} [CommRing K] {n k s : ℕ}
    (C : Circuit (arithSignature K) n 1) (hmk : IsArithMultiKic k C)
    (hs2 : 2 ≤ s) (hs : edgeCount C ≤ s) :
    ∃ C' : SPCircuit K n,
      C'.polynomial = C.polynomial 0 ∧
      IsSPMultiKic k C' ∧
      IsSigmaPiDelta 2 C' ∧
      ((C'.size + edgeCount C' : ℕ) : ℝ) ≤
        (s : ℝ) ^ ((2300 : ℝ) * max 1 (Real.sqrt ((k * n : ℝ) / Real.log (s : ℝ)))) := by
  obtain ⟨C', hpoly, hmk', hspd, hsz⟩ :=
    multiKic_depth_reduction_delta C hmk hs2 hs (Δ := 2) (by omega)
  refine ⟨C', hpoly, hmk', hspd, ?_⟩
  rw [Real.sqrt_eq_rpow]
  have hcast : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
  rw [hcast] at hsz
  convert hsz using 2
  ring

/-- Depth-4 reduction for unbounded fan-in syntactically multi-$k$-ic `SPCircuit`s
over any commutative ring `K`. -/
theorem multiKic_depth_reduction_depth_four_sp {K : Type*} [CommRing K] {n k s : ℕ}
    (C : SPCircuit K n) (hmk : IsSPMultiKic k C)
    (hs2 : 2 ≤ s) (hs : edgeCount C ≤ s) :
    ∃ C' : SPCircuit K n,
      C'.polynomial = C.polynomial ∧
      IsSPMultiKic k C' ∧
      IsSigmaPiDelta 2 C' ∧
      ((C'.size + edgeCount C' : ℕ) : ℝ) ≤
        (s : ℝ) ^ ((3100 : ℝ) * max 1 (Real.sqrt ((k * n : ℝ) / Real.log (s : ℝ)))) := by
  obtain ⟨C', hpoly, hmk', hspd, hsz⟩ :=
    multiKic_depth_reduction_delta_sp C hmk hs2 hs (Δ := 2) (by omega)
  refine ⟨C', hpoly, hmk', hspd, ?_⟩
  rw [Real.sqrt_eq_rpow]
  have hcast : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
  rw [hcast] at hsz
  convert hsz using 2
  ring

/-! ### Lower-bound amplification from depth-4 to general multilinear circuits -/

/-- Helper contradiction deriving superpolynomial circuit lower bounds from any depth-4
reduction with constant `C0`. -/
private theorem no_poly_of_depth_four_reduction {K : Type*} [CommRing K]
    (f : (n : ℕ) → MvPolynomial (Fin n) K) (d : ℕ → ℕ)
    (hd_omega : ∀ M : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      M * ((n : ℝ) / Real.log (n : ℝ)) ≤ (d n : ℝ))
    (hlb : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ C' : SPCircuit K n, C'.polynomial = f n → IsSPMultilinear C' → IsSigmaPiDelta 2 C' →
        (n : ℝ) ^ (c * Real.sqrt (d n : ℝ)) ≤ ((C'.size + edgeCount C' : ℕ) : ℝ))
    (C0 : ℝ) (hC0 : 0 < C0) (sizeFn : ℕ → ℕ) (hpoly : Cslib.PolynomiallyBounded sizeFn)
    (hred : ∀ (n s : ℕ), 2 ≤ s → sizeFn n ≤ s →
      ∃ C' : SPCircuit K n, C'.polynomial = f n ∧ IsSPMultilinear C' ∧ IsSigmaPiDelta 2 C' ∧
        ((C'.size + edgeCount C' : ℕ) : ℝ) ≤
          (s : ℝ) ^ (C0 * max 1 (Real.sqrt ((n : ℝ) / Real.log (s : ℝ))))) :
    False := by
  rcases hlb with ⟨c, hcpos, hlbEv⟩
  obtain ⟨A, B, hAB⟩ := Cslib.polynomiallyBounded_iff_le.mp hpoly
  let D : ℕ := 2 * B + 2
  let M : ℝ := ((C0 * (D : ℝ) + 1) / c) ^ 2 + 1
  have hEv : ∀ᶠ n : ℕ in Filter.atTop,
      max 3 A ≤ n ∧
      M * ((n : ℝ) / Real.log (n : ℝ)) ≤ (d n : ℝ) ∧
      ∀ C' : SPCircuit K n, C'.polynomial = f n → IsSPMultilinear C' → IsSigmaPiDelta 2 C' →
        (n : ℝ) ^ (c * Real.sqrt (d n : ℝ)) ≤ ((C'.size + edgeCount C' : ℕ) : ℝ) :=
    (Filter.eventually_ge_atTop (max 3 A)).and ((hd_omega M).and hlbEv)
  obtain ⟨n, hn3A, hdM, hlbN⟩ := hEv.exists
  have hn3 : 3 ≤ n := le_trans (le_max_left 3 A) hn3A
  have hAn : A ≤ n := le_trans (le_max_right 3 A) hn3A
  let s : ℕ := n ^ D
  have hs2 : 2 ≤ s := by
    calc 2 ≤ n := by omega
      _ = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ D := Nat.pow_le_pow_right (by omega) (by dsimp [D]; omega)
  have hszLe : sizeFn n ≤ s := by
    have h1 := hAB n
    have h2 : n + 1 ≤ 2 * n := by omega
    have h3 : (n + 1) ^ B ≤ (2 * n) ^ B := Nat.pow_le_pow_left h2 B
    have h4 : 2 ^ B ≤ n ^ B := Nat.pow_le_pow_left (by omega) B
    have h5 : (2 * n) ^ B = 2 ^ B * n ^ B := Nat.mul_pow 2 n B
    have h6 : A * (n + 1) ^ B ≤ n * (n ^ B * n ^ B) := by
      calc A * (n + 1) ^ B ≤ n * (2 * n) ^ B := Nat.mul_le_mul hAn h3
        _ = n * (2 ^ B * n ^ B) := by rw [h5]
        _ ≤ n * (n ^ B * n ^ B) := Nat.mul_le_mul_left n (Nat.mul_le_mul_right _ h4)
    have h7 : n * (n ^ B * n ^ B) ≤ n ^ D := by
      have heq : n * (n ^ B * n ^ B) = n ^ (2 * B + 1) := by
        rw [← Nat.pow_add, two_mul, Nat.pow_succ']
      rw [heq]
      exact Nat.pow_le_pow_right (by omega) (by dsimp [D]; omega)
    exact le_trans h1 (le_trans h6 h7)
  obtain ⟨C', hC'poly, hC'ml, hC'd4, hC'sz⟩ := hred n s hs2 hszLe
  have hlbApply := hlbN C' hC'poly hC'ml hC'd4
  have hn1r : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1r
  have hlogn_lt_n : Real.log (n : ℝ) < (n : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hnpos]
  have h1_le_ratio : 1 ≤ (n : ℝ) / Real.log (n : ℝ) := by
    rw [one_le_div hlogn_pos]; exact le_of_lt hlogn_lt_n
  have hsqrt_ge1 : 1 ≤ Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt h1_le_ratio
  have hs_cast : (s : ℝ) = (n : ℝ) ^ (D : ℝ) := by
    dsimp only [s]; rw [Real.rpow_natCast]; push_cast; rfl
  have hlogs_ge : Real.log (n : ℝ) ≤ Real.log (s : ℝ) := by
    apply Real.log_le_log hnpos
    have : n ≤ s := by
      calc n = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ D := Nat.pow_le_pow_right (by omega) (by dsimp [D]; omega)
    exact_mod_cast this
  have hratio_le : (n : ℝ) / Real.log (s : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) :=
    div_le_div_of_nonneg_left (le_of_lt hnpos) hlogn_pos hlogs_ge
  have hsqrt_le : Real.sqrt ((n : ℝ) / Real.log (s : ℝ)) ≤
      Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := Real.sqrt_le_sqrt hratio_le
  have hmax_le : max (1 : ℝ) (Real.sqrt ((n : ℝ) / Real.log (s : ℝ))) ≤
      Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := max_le hsqrt_ge1 hsqrt_le
  have hupper : ((C'.size + edgeCount C' : ℕ) : ℝ) ≤
      (n : ℝ) ^ ((D : ℝ) * (C0 * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)))) := by
    have h1 : (s : ℝ) ^ (C0 * max 1 (Real.sqrt ((n : ℝ) / Real.log (s : ℝ)))) ≤
        (s : ℝ) ^ (C0 * Real.sqrt ((n : ℝ) / Real.log (n : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ s by omega))
        (mul_le_mul_of_nonneg_left hmax_le (le_of_lt hC0))
    have h2 : (s : ℝ) ^ (C0 * Real.sqrt ((n : ℝ) / Real.log (n : ℝ))) =
        (n : ℝ) ^ ((D : ℝ) * (C0 * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)))) := by
      rw [hs_cast, ← Real.rpow_mul (le_of_lt hnpos)]
    linarith
  have hexpLe : c * Real.sqrt (d n : ℝ) ≤
      (D : ℝ) * (C0 * Real.sqrt ((n : ℝ) / Real.log (n : ℝ))) :=
    (Real.rpow_le_rpow_left_iff hn1r).mp (le_trans hlbApply hupper)
  have hMpos : 0 < M := by positivity
  have hsqrtM : (C0 * (D : ℝ) + 1) / c < Real.sqrt M := by
    have hpos1 : 0 ≤ (C0 * (D : ℝ) + 1) / c := by positivity
    rw [← Real.sqrt_sq hpos1]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by dsimp only [M]; linarith)
  have hsqrtD : Real.sqrt M * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ≤ Real.sqrt (d n : ℝ) := by
    rw [← Real.sqrt_mul (le_of_lt hMpos)]
    exact Real.sqrt_le_sqrt hdM
  have hcM : C0 * (D : ℝ) + 1 < c * Real.sqrt M := by
    have := mul_lt_mul_of_pos_left hsqrtM hcpos
    rwa [mul_div_cancel₀ _ (ne_of_gt hcpos)] at this
  have hstrict : (D : ℝ) * (C0 * Real.sqrt ((n : ℝ) / Real.log (n : ℝ))) <
      c * Real.sqrt (d n : ℝ) := by
    have h1 : (D : ℝ) * C0 < c * Real.sqrt M := by linarith
    have h2 : ((D : ℝ) * C0) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) <
        (c * Real.sqrt M) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) :=
      mul_lt_mul_of_pos_right h1 (lt_of_lt_of_le zero_lt_one hsqrt_ge1)
    have h3 : (c * Real.sqrt M) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ≤
        c * Real.sqrt (d n : ℝ) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hsqrtD (le_of_lt hcpos)
    linarith
  linarith

/-- Superpolynomial lower-bound amplification for binary syntactically multilinear circuits over
commutative ring `K`: if `{f_n}` is a polynomial family with parameter `d(n) = ω(n / log n)` such
that every multilinear $\Sigma\Pi\Sigma\Pi$ circuit computing `f_n` has size at least
`n ^ Ω(√d(n))`, then `{f_n}` has no polynomially bounded family of syntactically multilinear
binary arithmetic circuits. -/
theorem multilinear_superpoly_of_depth_four_lb {K : Type*} [CommRing K]
    (f : (n : ℕ) → MvPolynomial (Fin n) K) (d : ℕ → ℕ)
    (hd_omega : ∀ M : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      M * ((n : ℝ) / Real.log (n : ℝ)) ≤ (d n : ℝ))
    (hlb : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ C' : SPCircuit K n, C'.polynomial = f n → IsSPMultilinear C' → IsSigmaPiDelta 2 C' →
        (n : ℝ) ^ (c * Real.sqrt (d n : ℝ)) ≤ ((C'.size + edgeCount C' : ℕ) : ℝ)) :
    ¬ ∃ (C : (n : ℕ) → Circuit (arithSignature K) n 1),
      (∀ n, (C n).polynomial 0 = f n) ∧
      (∀ n, IsArithMultilinear (C n)) ∧
      Cslib.PolynomiallyBounded (fun n ↦ edgeCount (C n)) := by
  rintro ⟨C, hpoly, hml, hpb⟩
  refine no_poly_of_depth_four_reduction f d hd_omega hlb 2300 (by norm_num)
    (fun n ↦ edgeCount (C n)) hpb fun n s hs2 hs ↦ ?_
  obtain ⟨C', hC'p, hC'mk, hC'd4, hC'sz⟩ :=
    multiKic_depth_reduction_depth_four (C n) ((isArithMultilinear_iff (C n)).mp (hml n)) hs2 hs
  refine ⟨C', hC'p.trans (hpoly n), (isSPMultilinear_iff C').mpr hC'mk, hC'd4, ?_⟩
  simpa only [Nat.cast_one, one_mul] using hC'sz

/-- Superpolynomial lower-bound amplification for unbounded fan-in `SPCircuit`s over any
commutative ring `K`. -/
theorem multilinear_superpoly_of_depth_four_lb_sp {K : Type*} [CommRing K]
    (f : (n : ℕ) → MvPolynomial (Fin n) K) (d : ℕ → ℕ)
    (hd_omega : ∀ M : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      M * ((n : ℝ) / Real.log (n : ℝ)) ≤ (d n : ℝ))
    (hlb : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ C' : SPCircuit K n, C'.polynomial = f n → IsSPMultilinear C' → IsSigmaPiDelta 2 C' →
        (n : ℝ) ^ (c * Real.sqrt (d n : ℝ)) ≤ ((C'.size + edgeCount C' : ℕ) : ℝ)) :
    ¬ ∃ (C : (n : ℕ) → SPCircuit K n),
      (∀ n, (C n).polynomial = f n) ∧
      (∀ n, IsSPMultilinear (C n)) ∧
      Cslib.PolynomiallyBounded (fun n ↦ edgeCount (C n)) := by
  rintro ⟨C, hpoly, hml, hpb⟩
  refine no_poly_of_depth_four_reduction f d hd_omega hlb 3100 (by norm_num)
    (fun n ↦ edgeCount (C n)) hpb fun n s hs2 hs ↦ ?_
  obtain ⟨C', hC'p, hC'mk, hC'd4, hC'sz⟩ :=
    multiKic_depth_reduction_depth_four_sp (C n) ((isSPMultilinear_iff (C n)).mp (hml n)) hs2 hs
  refine ⟨C', hC'p.trans (hpoly n), (isSPMultilinear_iff C').mpr hC'mk, hC'd4, ?_⟩
  simpa only [Nat.cast_one, one_mul] using hC'sz

/-! ### Non-degenerate joint non-vacuity witness -/

/-- Concrete non-degenerate 4-variable syntactically multilinear circuit over `ℚ` computing
`(X 0 + X 1) * (X 2 + X 3)` with 3 gates and 6 edges, witnessing joint non-vacuity of the
hypotheses of circuit balancing and depth reduction simultaneously. -/
theorem depth_reduction_nonvacuous_witness :
    ∃ C : Circuit (arithSignature ℚ) 4 1,
      C.polynomial 0 = (X 0 + X 1) * (X 2 + X 3) ∧
      C.polynomial 0 ≠ 0 ∧
      C.size = 3 ∧
      edgeCount C = 6 ∧
      IsArithMultilinear C ∧
      (∃ C' : SPCircuit ℚ 4,
        C'.polynomial = (X 0 + X 1) * (X 2 + X 3) ∧
        IsSPMultilinear C' ∧
        IsSigmaPiDelta 2 C') := by
  let p0 : Program (arithSignature ℚ) 4 0 := .empty
  let p1 : Program (arithSignature ℚ) 4 1 := p0.gate ⟨.add, ![.input 0, .input 1]⟩
  let p2 : Program (arithSignature ℚ) 4 2 := p1.gate ⟨.add, ![.input 2, .input 3]⟩
  let p3 : Program (arithSignature ℚ) 4 3 := p2.gate ⟨.mul, ![.gate 0, .gate 1]⟩
  let C : Circuit (arithSignature ℚ) 4 1 :=
    { size := 3, program := p3, outputs := fun _ ↦ .gate 2 }
  have hpoly : C.polynomial 0 = (X 0 + X 1) * (X 2 + X 3) := by
    rw [arithCircuit_polynomial_eq_gatePoly]
    change gatePoly p3 (.gate (Fin.last 2)) = _
    rw [gatePoly_eq_trace, Program.trace_gate_last]
    simp only [arithInterpretationWith_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← gatePoly_eq_trace]
    have h0 : gatePoly p2 (.gate 0) = X 0 + X 1 := by
      change gatePoly (p1.gate _) (Wire.gate (0 : Fin 1)).castSucc = _
      rw [gatePoly_eq_trace, Program.trace_gate_castSucc, ← gatePoly_eq_trace]
      change gatePoly (p0.gate _) (.gate (Fin.last 0)) = _
      rw [gatePoly_eq_trace, Program.trace_gate_last]
      simp [arithInterpretationWith_add]
    have h1 : gatePoly p2 (.gate 1) = X 2 + X 3 := by
      change gatePoly (p1.gate _) (.gate (Fin.last 1)) = _
      rw [gatePoly_eq_trace, Program.trace_gate_last]
      simp [arithInterpretationWith_add]
    rw [h0, h1]
  have hne0 : C.polynomial 0 ≠ 0 := by
    rw [hpoly]
    intro heq
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 4 ↦ (1 : ℚ))) heq
    simp at hev
  have hedge : edgeCount C = 6 := by
    rw [edgeCount_eq]
    simp [C, p3, p2, p1, p0, edgeCountProgram_gate, edgeCountProgram_empty, arithSignature,
      ArithOp.arity]
  have hml : IsArithMultilinear C := by
    rw [isArithMultilinear_iff, isArithMultiKic_iff]
    have hv0 : ∀ i : Fin 4, arithVarVec p1 (.gate 0) i = if i = 0 ∨ i = 1 then 1 else 0 := by
      intro i
      change arithVarVec (p0.gate _) (.gate (Fin.last 0)) i = _
      rw [arithVarVec_gate_last, varOpArith_add]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, arithVarVec_input]
      fin_cases i <;> decide
    have hv1 : ∀ i : Fin 4, arithVarVec p2 (.gate 1) i = if i = 2 ∨ i = 3 then 1 else 0 := by
      intro i
      change arithVarVec (p1.gate _) (.gate (Fin.last 1)) i = _
      rw [arithVarVec_gate_last, varOpArith_add]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, arithVarVec_input]
      fin_cases i <;> decide
    have hv0' : ∀ i : Fin 4, arithVarVec p2 (.gate 0) i = if i = 0 ∨ i = 1 then 1 else 0 := by
      intro i
      change arithVarVec (p1.gate _) (Wire.gate (0 : Fin 1)).castSucc i = _
      rw [arithVarVec_gate_castSucc]
      exact hv0 i
    intro w i
    cases w with
    | input j =>
      rw [arithVarVec_input]; dsimp only; split_ifs <;> omega
    | gate k =>
      fin_cases k
      · change arithVarVec (p2.gate _) (Wire.gate (0 : Fin 2)).castSucc i ≤ 1
        rw [arithVarVec_gate_castSucc, hv0' i]; split_ifs <;> omega
      · change arithVarVec (p2.gate _) (Wire.gate (1 : Fin 2)).castSucc i ≤ 1
        rw [arithVarVec_gate_castSucc, hv1 i]; split_ifs <;> omega
      · change arithVarVec (p2.gate _) (.gate (Fin.last 2)) i ≤ 1
        rw [arithVarVec_gate_last, varOpArith_mul]
        change arithVarVec p2 (.gate 0) i + arithVarVec p2 (.gate 1) i ≤ 1
        rw [hv0' i, hv1 i]
        fin_cases i <;> decide
  obtain ⟨C', hC'p, hC'mk, hC'd4, -⟩ :=
    multiKic_depth_reduction_depth_four C ((isArithMultilinear_iff C).mp hml) (s := 6) (by omega)
      (by omega)
  exact ⟨C, hpoly, hne0, rfl, hedge, hml,
    ⟨C', hC'p.trans hpoly, (isSPMultilinear_iff C').mpr hC'mk, hC'd4⟩⟩

end CslibFrontier.Circuits.Arithmetic.Multilinear
