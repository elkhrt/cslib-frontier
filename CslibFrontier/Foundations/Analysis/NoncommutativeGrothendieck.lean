/-
Copyright (c) 2026 Lean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.NoncommutativeGrothendieck.BilinearForms
public import CslibFrontier.Foundations.Analysis.NoncommutativeGrothendieck.Commutative
public import CslibFrontier.Foundations.Analysis.NoncommutativeGrothendieck.MatrixSpectral
public import CslibFrontier.Foundations.Analysis.NoncommutativeGrothendieck.StateExtraction
public import CslibFrontier.Foundations.Analysis.NoncommutativeGrothendieck.MatrixForms
public import CslibFrontier.Foundations.Analysis.NoncommutativeGrothendieck.CompletelyBounded
public import CslibFrontier.Computability.PCP.TwoProverGame.XORGame
public import CslibFrontier.Computability.PCP.TwoProverGame.Tsirelson
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grothendieck bilinear form inequalities, matrix norm bounds, and entangled XOR games

This module provides a unified interface to the commutative and noncommutative Grothendieck
inequality suite together with direct applications bounding the entangled value of two-prover XOR
games in terms of their classical value and game-matrix operator norm:

1. **Finite-dimensional bilinear forms**
   (`CslibFrontier.Foundations.Analysis.NoncommutativeGrothendieck.BilinearForms`):
   real sign norm `signBilinNorm`, complex unit-disc norm `complexDiscBilinNorm`, the extreme-point
   hypercube theorem, and `ℓ²` spectral dominance.
2. **Commutative Grothendieck / Krivine inequalities**
   (`CslibFrontier.Foundations.Analysis.NoncommutativeGrothendieck.Commutative`):
   Gaussian hyperplane rounding identity `(2 / π) arcsin ⟪u, v⟫`, positive-semidefinite `π / 2`
   Grothendieck bound, Krivine's real Grothendieck inequality with explicit constant
   `krivineConstant = π / (2 * log (1 + √2))`, CHSH `√2` lower bound, and complex Grothendieck
   inequality.
3. **Noncommutative Grothendieck inequality and completely bounded norms**
   (`MatrixSpectral`, `StateExtraction`, `MatrixForms`, `CompletelyBounded`):
   spectral clamp decomposition, noncommutative 4th-moment Khintchine inequality, Hahn–Banach state
   extraction, full noncommutative Grothendieck inequality on finite matrix C*-algebras with
   explicit constant `81 / 16`, finite-sum row/column operator-norm dominance, and completely
   bounded norms (`cbNorm`, `bilinCBNorm`, Kraus / completely positive Russo–Dye identity,
   Christensen–Sinclair sandwiched dominance).
4. **Two-prover XOR game applications** (proved below):
   - exact identity `G.value - G.trivialWinProb = (1 / 2) * signBilinNorm (xorGameMatrix G)`,
   - Grothendieck–Krivine entangled-vs-classical bias bound
     `G.quantumValue - G.trivialWinProb ≤ krivineConstant * (G.value - G.trivialWinProb)`,
   - sharpened `π / 2` bound for positive-semidefinite XOR game matrices,
   - matrix spectral bound
     `G.quantumValue - G.trivialWinProb ≤ (1 / 2) * ‖xorGameMatrix G‖ * √(|X| * |Y|)`, and
   - exact CHSH tightness and non-vacuity witnesses.

## Main definitions

* `Cslib.Analysis.Grothendieck.xorGameMatrix`: signed game matrix
  `M x y = π(x, y) * xorCoeff(x, y)` associated with a binary two-prover game.

## Main results

* `Cslib.Analysis.Grothendieck.value_sub_trivialWinProb_eq_half_signBilinNorm`: exact classical
  bias identity via `signBilinNorm`.
* `Cslib.Analysis.Grothendieck.quantumWinProb_sub_trivialWinProb_le_krivine`: per-strategy
  Grothendieck–Krivine entangled-vs-classical bias bound.
* `Cslib.Analysis.Grothendieck.quantumValue_sub_trivialWinProb_le_krivine`: entangled value bias
  bound `ω_q(G) - τ(G) ≤ krivineConstant * (ω_c(G) - τ(G))`.
* `Cslib.Analysis.Grothendieck.quantumValue_xorGame_sub_half_le_krivine`: specialization to
  canonical `TwoProverGame.xorGame μ f`.
* `Cslib.Analysis.Grothendieck.quantumValue_sub_trivialWinProb_le_pi_div_two_of_posSemidef`:
  sharpened `π / 2` entangled-vs-classical bound for positive-semidefinite XOR games.
* `Cslib.Analysis.Grothendieck.quantumValue_sub_trivialWinProb_le_l2_opNorm`: matrix spectral
  bound on entangled XOR game bias.
* `Cslib.Analysis.Grothendieck.chsh_spectral_bound_tight`: exact tightness of the spectral XOR
  bound on the CHSH game.
-/

@[expose] public section

namespace Cslib.Analysis.Grothendieck

open Finset Matrix Real Cslib.PCP
open Cslib.BitString (signVal)
open Cslib.Probability.PMF (uniformOfFintype_apply)
open scoped BigOperators Matrix.Norms.L2Operator

/-! ### Positive-semidefinite pair bound for vector bilinear forms -/

section PosSemidefPair

private theorem vecBilinForm_posSemidef_nonneg {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (w : ι → E) :
    0 ≤ vecBilinForm M w w := by
  obtain ⟨d, w', _, _, _, _, hinn⟩ := exists_euclidean_realization_real w w
  have hrew : vecBilinForm M w w =
      ∑ r : Fin d, (fun i => (w' i).ofLp r) ⬝ᵥ (M *ᵥ fun j => (w' j).ofLp r) := by
    unfold vecBilinForm
    have h1 : (∑ i : ι, ∑ j : ι, M i j * inner ℝ (w i) (w j)) =
        ∑ i : ι, ∑ j : ι, ∑ r : Fin d, M i j * ((w' i).ofLp r * (w' j).ofLp r) := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [← hinn i j, PiLp.inner_apply, mul_sum]
      refine sum_congr rfl fun r _ => ?_
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    rw [h1]
    trans ∑ i : ι, ∑ r : Fin d, ∑ j : ι, M i j * ((w' i).ofLp r * (w' j).ofLp r)
    · exact sum_congr rfl fun i _ => sum_comm
    · rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      simp only [dotProduct, mulVec, mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [hrew]
  refine sum_nonneg fun r _ => ?_
  have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (fun i => (w' i).ofLp r)
  simpa only [star_trivial] using hpsd

/-- **Two-family positive-semidefinite Grothendieck inequality (`π / 2` bound)**:
for any positive semidefinite real matrix `M` and unit-ball vectors `u_i, v_j` in a real inner
product space, `vecBilinForm M u v ≤ (π / 2) * signBilinNorm M`. -/
theorem vecBilinForm_posSemidef_pair_le_pi_div_two {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    {u v : ι → E} (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    vecBilinForm M u v ≤ (π / 2) * signBilinNorm M := by
  have hdiff_nn : 0 ≤ vecBilinForm M (fun i => u i - v i) (fun j => u j - v j) :=
    vecBilinForm_posSemidef_nonneg hM (fun i => u i - v i)
  have hsymm : vecBilinForm M v u = vecBilinForm M u v := by
    unfold vecBilinForm
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have hMji : M j i = M i j := by
      have h := hM.isHermitian.apply i j
      simpa using h
    rw [hMji, real_inner_comm]
  have hexpand : vecBilinForm M (fun i => u i - v i) (fun j => u j - v j) =
      vecBilinForm M u u + vecBilinForm M v v - 2 * vecBilinForm M u v := by
    have hstep : vecBilinForm M (fun i => u i - v i) (fun j => u j - v j) =
        vecBilinForm M u u - vecBilinForm M u v - vecBilinForm M v u + vecBilinForm M v v := by
      unfold vecBilinForm
      simp only [inner_sub_left, inner_sub_right, mul_sub, sum_sub_distrib]
      ring
    linarith [hstep, hsymm]
  have huu := vecBilinForm_posSemidef_le_pi_div_two hM hu
  have hvv := vecBilinForm_posSemidef_le_pi_div_two hM hv
  linarith

end PosSemidefPair

/-! ### Direct applications to two-prover XOR games -/

section XORGameApplications

/-- The signed game matrix `M(x, y) = π(x, y) * xorCoeff(x, y)` of a binary two-prover game. -/
noncomputable def xorGameMatrix {X Y : Type*} (G : TwoProverGame X Y Bool Bool)
    [∀ x y a b, Decidable (G.accepts x y a b)] : Matrix X Y ℝ :=
  Matrix.of fun x y => (G.questions (x, y)).toReal * G.xorCoeff x y

@[simp]
theorem xorGameMatrix_apply {X Y : Type*} (G : TwoProverGame X Y Bool Bool)
    [∀ x y a b, Decidable (G.accepts x y a b)] (x : X) (y : Y) :
    xorGameMatrix G x y = (G.questions (x, y)).toReal * G.xorCoeff x y :=
  rfl

/-- Exact classical bias identity: for any finite XOR game `G`,
`ω_c(G) - τ(G) = (1 / 2) * signBilinNorm (xorGameMatrix G)`. -/
theorem value_sub_trivialWinProb_eq_half_signBilinNorm {X Y : Type*} [Fintype X] [Fintype Y]
    {G : TwoProverGame X Y Bool Bool} [∀ x y a b, Decidable (G.accepts x y a b)]
    (hG : G.IsXORGame) :
    G.value - G.trivialWinProb = (1 / 2 : ℝ) * signBilinNorm (xorGameMatrix G) := by
  rw [G.value_sub_trivialWinProb hG, signBilinNorm_eq_iSup_signed]
  congr 1
  refine iSup_congr fun ha => iSup_congr fun hb => ?_
  unfold bilinForm
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [xorGameMatrix_apply]
  ring

/-- **Per-strategy Grothendieck–Krivine bound for XOR games**: every quantum strategy `S`
(arbitrary finite local dimensions and POVMs) has advantage over trivial random play bounded by
`krivineConstant * (ω_c(G) - τ(G))`. -/
theorem quantumWinProb_sub_trivialWinProb_le_krivine {X Y : Type*} [Finite X] [Finite Y]
    {G : TwoProverGame X Y Bool Bool} (hG : G.IsXORGame)
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : QuantumStrategy X Y Bool Bool ι κ) :
    G.quantumWinProb S - G.trivialWinProb ≤ krivineConstant * (G.value - G.trivialWinProb) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  obtain ⟨M, _, u, v, hu, hv, hcorr⟩ := S.exists_unit_vectors_correlation
  rw [G.quantumWinProb_sub_trivialWinProb hG S, value_sub_trivialWinProb_eq_half_signBilinNorm hG]
  have hvec : (∑ x : X, ∑ y : Y,
      (G.questions (x, y)).toReal * G.xorCoeff x y * S.correlation x y) =
      vecBilinForm (xorGameMatrix G) u v := by
    unfold vecBilinForm
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [xorGameMatrix_apply, hcorr x y]
  rw [hvec]
  have hg := (le_abs_self _).trans
    (grothendieck_real_inequality (xorGameMatrix G) (fun x => (hu x).le) (fun y => (hv y).le))
  linarith

/-- **Grothendieck–Krivine bound for entangled XOR games**: for every finite nonempty XOR game `G`,
`ω_q(G) - τ(G) ≤ krivineConstant * (ω_c(G) - τ(G))`. -/
theorem quantumValue_sub_trivialWinProb_le_krivine {X Y : Type*} [Finite X] [Finite Y]
    [Nonempty X] [Nonempty Y] {G : TwoProverGame X Y Bool Bool} (hG : G.IsXORGame) :
    G.quantumValue - G.trivialWinProb ≤ krivineConstant * (G.value - G.trivialWinProb) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  obtain ⟨u, v, hu, hv, _, hval⟩ := TwoProverGame.exists_max_unit_vectors_xorGame hG
  rw [hval, value_sub_trivialWinProb_eq_half_signBilinNorm hG]
  have hvec : (∑ x : X, ∑ y : Y,
      (G.questions (x, y)).toReal * G.xorCoeff x y * inner ℝ (u x) (v y)) =
      vecBilinForm (xorGameMatrix G) u v :=
    sum_congr rfl fun x _ => sum_congr rfl fun y _ => rfl
  rw [hvec]
  have hg := (le_abs_self _).trans
    (grothendieck_real_inequality (xorGameMatrix G) (fun x => (hu x).le) (fun y => (hv y).le))
  linarith

/-- **Grothendieck–Krivine bound for canonical XOR games** `TwoProverGame.xorGame μ f`:
`ω_q(G) - 1/2 ≤ krivineConstant * (ω_c(G) - 1/2)`. -/
theorem quantumValue_xorGame_sub_half_le_krivine {X Y : Type*} [Finite X] [Finite Y]
    [Nonempty X] [Nonempty Y] (μ : PMF (X × Y)) (f : X → Y → Bool) :
    (TwoProverGame.xorGame μ f).quantumValue - 1 / 2 ≤
      krivineConstant * ((TwoProverGame.xorGame μ f).value - 1 / 2) := by
  have htriv : (TwoProverGame.xorGame μ f).trivialWinProb = 1 / 2 :=
    TwoProverGame.trivialWinProb_xorGame μ f
  simpa only [htriv] using
    quantumValue_sub_trivialWinProb_le_krivine (TwoProverGame.isXORGame_xorGame μ f)

/-- **Positive-semidefinite `π / 2` bound for symmetric XOR games**: whenever `xorGameMatrix G`
is positive semidefinite, `ω_q(G) - τ(G) ≤ (π / 2) * (ω_c(G) - τ(G))`. -/
theorem quantumValue_sub_trivialWinProb_le_pi_div_two_of_posSemidef {X : Type*} [Finite X]
    [Nonempty X] {G : TwoProverGame X X Bool Bool} [∀ x y a b, Decidable (G.accepts x y a b)]
    (hG : G.IsXORGame) (hpsd : (xorGameMatrix G).PosSemidef) :
    G.quantumValue - G.trivialWinProb ≤ (π / 2) * (G.value - G.trivialWinProb) := by
  let _ : Fintype X := Fintype.ofFinite X
  obtain ⟨u, v, hu, hv, _, hval⟩ := TwoProverGame.exists_max_unit_vectors_xorGame hG
  rw [hval, value_sub_trivialWinProb_eq_half_signBilinNorm hG]
  have hvec : (∑ x : X, ∑ y : X,
      (G.questions (x, y)).toReal * G.xorCoeff x y * inner ℝ (u x) (v y)) =
      vecBilinForm (xorGameMatrix G) u v :=
    sum_congr rfl fun x _ => sum_congr rfl fun y _ => rfl
  rw [hvec]
  have hg := vecBilinForm_posSemidef_pair_le_pi_div_two hpsd
    (fun x => (hu x).le) (fun y => (hv y).le)
  linarith

/-- **Spectral operator-norm bound for entangled XOR games**:
`ω_q(G) - τ(G) ≤ (1 / 2) * ‖xorGameMatrix G‖ * √(|X| * |Y|)`. -/
theorem quantumValue_sub_trivialWinProb_le_l2_opNorm {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq Y]
    {G : TwoProverGame X Y Bool Bool} [∀ x y a b, Decidable (G.accepts x y a b)]
    (hG : G.IsXORGame) :
    G.quantumValue - G.trivialWinProb ≤
      (1 / 2 : ℝ) * ‖xorGameMatrix G‖ * √((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
  obtain ⟨u, v, hu, hv, _, hval⟩ := TwoProverGame.exists_max_unit_vectors_xorGame hG
  rw [hval]
  have hvec : (∑ x : X, ∑ y : Y,
      (G.questions (x, y)).toReal * G.xorCoeff x y * inner ℝ (u x) (v y)) =
      vecBilinForm (xorGameMatrix G) u v :=
    sum_congr rfl fun x _ => sum_congr rfl fun y _ => rfl
  rw [hvec]
  have hbd := (le_abs_self _).trans
    (abs_vecBilinForm_le_l2_opNorm_card (xorGameMatrix G) (fun x => (hu x).le) (fun y => (hv y).le))
  linarith

/-! ### Concrete CHSH witnesses and tightness -/

/-- The XOR game matrix of `TwoProverGame.chsh` is `(1 / 4) • chshMatrix`. -/
theorem xorGameMatrix_chsh :
    xorGameMatrix TwoProverGame.chsh = (1 / 4 : ℝ) • chshMatrix := by
  ext x y
  rw [xorGameMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  have hq : (TwoProverGame.chsh.questions (x, y)).toReal = 1 / 4 := by
    rw [TwoProverGame.chsh_eq_xorGame]
    simp [TwoProverGame.xorGame, uniformOfFintype_apply]
  have hc : TwoProverGame.chsh.xorCoeff x y = chshMatrix x y := by
    cases x <;> cases y <;> simp [TwoProverGame.xorCoeff, TwoProverGame.chsh, chshMatrix]
  rw [hq, hc]

/-- The `ℓ²` operator norm of `xorGameMatrix TwoProverGame.chsh` equals `√2 / 4`. -/
theorem l2_opNorm_xorGameMatrix_chsh :
    ‖xorGameMatrix TwoProverGame.chsh‖ = √2 / 4 := by
  rw [xorGameMatrix_chsh, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
    l2_opNorm_chshMatrix]
  ring

/-- The spectral XOR bound `quantumValue_sub_trivialWinProb_le_l2_opNorm` is **exact** on CHSH:
both sides equal `√2 / 4 = cos²(π / 8) - 1 / 2`. -/
theorem chsh_spectral_bound_tight :
    TwoProverGame.chsh.quantumValue - TwoProverGame.chsh.trivialWinProb =
      (1 / 2 : ℝ) * ‖xorGameMatrix TwoProverGame.chsh‖ *
        √((Fintype.card Bool : ℝ) * (Fintype.card Bool : ℝ)) := by
  have htriv : TwoProverGame.chsh.trivialWinProb = 1 / 2 := by
    rw [TwoProverGame.chsh_eq_xorGame, TwoProverGame.trivialWinProb_xorGame]
  rw [TwoProverGame.quantumValue_chsh, Real.cos_sq_pi_div_eight, htriv,
    l2_opNorm_xorGameMatrix_chsh, Fintype.card_bool]
  have hsq : √((2 : ℝ) * 2) = 2 := by
    rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Nat.cast_ofNat, hsq]
  ring

/-- Explicit non-vacuity witness on CHSH: classical bias is `1 / 4`, entangled bias is `√2 / 4`,
matching the Grothendieck ratio `√2 ≤ krivineConstant`. -/
theorem chsh_grothendieck_witness :
    TwoProverGame.chsh.value - TwoProverGame.chsh.trivialWinProb = 1 / 4 ∧
    TwoProverGame.chsh.quantumValue - TwoProverGame.chsh.trivialWinProb = √2 / 4 := by
  have htriv : TwoProverGame.chsh.trivialWinProb = 1 / 2 := by
    rw [TwoProverGame.chsh_eq_xorGame, TwoProverGame.trivialWinProb_xorGame]
  constructor
  · rw [TwoProverGame.value_chsh, htriv]; norm_num
  · rw [TwoProverGame.quantumValue_chsh, Real.cos_sq_pi_div_eight, htriv]; ring

end XORGameApplications

end Cslib.Analysis.Grothendieck
