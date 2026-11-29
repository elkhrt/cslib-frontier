module

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compressed Oracle Operators for Quantum Query Complexity

Formalizes the unitary decompression and compressed-oracle operators on finite random-oracle
databases `D : Fin M → Option (Fin n → ZMod 2)`:

## Main definitions

- `BitStr`, `bitDot`, `bitPhase`: binary strings and Walsh–Hadamard phase characters.
- `OracleTable`, `CompDB`, `emptyDB`, `dbSize`: standard and compressed oracle database types.
- `stdDecompEntry`, `cpho'Entry`, `cphoEntry`: single-entry standard decompression and compressed
  phase oracle operators.
- `ketHat`, `hadamardBasisIso`: Fourier-basis states on compressed oracle entries.
- `liftCoord`, `stdDecompCoord`, `decompressSubset`, `decompressAll`: multi-coordinate database
  decompression unitaries.

## Main results

- `stdDecompEntry_involutive`, `decompressSubset_involutive`, `decompressAll_involutive`:
  involution properties of local and global decompression.
- `cphoEntry_ket_none`, `cphoEntry_ket_some`: explicit transition formulas of the compressed
  phase oracle on empty and populated entries.
- `orthonormal_ketHat`, `cphoEntry_ketHat`: orthonormality and shift action in the Fourier basis.
- `decompressAll_ket_empty`: decompression maps the empty database ket to the uniform superposition
  over all oracle truth tables.
-/

public section

namespace CslibFrontier.Computability.QueryComplexity.Quantum

open Finset

/-! ### Binary Strings and Walsh–Hadamard Phase Characters -/

/-- `n`-bit string type `𝔽₂ⁿ = Fin n → ZMod 2`. -/
abbrev BitStr (n : ℕ) := Fin n → ZMod 2

/-- Inner product modulo 2 of two `n`-bit strings: `⟨a, b⟩ = ∑ᵢ aᵢ bᵢ (mod 2)`. -/
def bitDot {n : ℕ} (a b : BitStr n) : ZMod 2 := ∑ i, a i * b i

/-- Phase character `(-1)^{⟨a, b⟩} ∈ {±1} ⊂ ℂ`. -/
noncomputable def bitPhase {n : ℕ} (a b : BitStr n) : ℂ := (-1 : ℂ) ^ (bitDot a b).val

theorem bitDot_comm {n : ℕ} (a b : BitStr n) : bitDot a b = bitDot b a := by
  simp only [bitDot, mul_comm]

theorem bitDot_zero_left {n : ℕ} (b : BitStr n) : bitDot 0 b = 0 := by
  simp [bitDot]

theorem bitDot_zero_right {n : ℕ} (a : BitStr n) : bitDot a 0 = 0 := by
  simp [bitDot]

theorem bitDot_add_left {n : ℕ} (a b c : BitStr n) :
    bitDot (a + b) c = bitDot a c + bitDot b c := by
  simp only [bitDot, Pi.add_apply, add_mul, sum_add_distrib]

theorem bitDot_add_right {n : ℕ} (a b c : BitStr n) :
    bitDot a (b + c) = bitDot a b + bitDot a c := by
  simp only [bitDot, Pi.add_apply, mul_add, sum_add_distrib]

@[simp] theorem bitStr_add_self {n : ℕ} (a : BitStr n) : a + a = 0 := by
  ext i
  have : (2 : ZMod 2) = 0 := rfl
  simp only [Pi.add_apply, Pi.zero_apply]
  have h : a i + a i = (2 : ZMod 2) * a i := by ring
  rw [h, this, zero_mul]

private theorem neg_one_pow_zmod_two_add (x y : ZMod 2) :
    (-1 : ℂ) ^ (x + y).val = (-1 : ℂ) ^ x.val * (-1 : ℂ) ^ y.val := by
  rw [ZMod.val_add, ← pow_add]
  have hmod : ∀ m : ℕ, (-1 : ℂ) ^ (m % 2) = (-1 : ℂ) ^ m := by
    intro m
    have hdiv := (Nat.div_add_mod m 2).symm
    conv_rhs => rw [hdiv, pow_add, pow_mul]
    norm_num
  exact hmod (x.val + y.val)

@[simp] theorem bitPhase_zero_left {n : ℕ} (b : BitStr n) : bitPhase 0 b = 1 := by
  simp [bitPhase, bitDot_zero_left]

@[simp] theorem bitPhase_zero_right {n : ℕ} (a : BitStr n) : bitPhase a 0 = 1 := by
  simp [bitPhase, bitDot_zero_right]

theorem bitPhase_comm {n : ℕ} (a b : BitStr n) : bitPhase a b = bitPhase b a := by
  simp only [bitPhase, bitDot_comm]

theorem bitPhase_add_left {n : ℕ} (a b c : BitStr n) :
    bitPhase (a + b) c = bitPhase a c * bitPhase b c := by
  simp only [bitPhase, bitDot_add_left, neg_one_pow_zmod_two_add]

theorem bitPhase_add_right {n : ℕ} (a b c : BitStr n) :
    bitPhase a (b + c) = bitPhase a b * bitPhase a c := by
  simp only [bitPhase, bitDot_add_right, neg_one_pow_zmod_two_add]

@[simp] theorem bitPhase_mul_self {n : ℕ} (a b : BitStr n) :
    bitPhase a b * bitPhase a b = 1 := by
  rw [← bitPhase_add_left, bitStr_add_self, bitPhase_zero_left]

@[simp] theorem star_bitPhase {n : ℕ} (a b : BitStr n) :
    star (bitPhase a b) = bitPhase a b := by
  simp [bitPhase]

@[simp] theorem norm_bitPhase {n : ℕ} (a b : BitStr n) : ‖bitPhase a b‖ = 1 := by
  simp [bitPhase]

/-- Walsh–Hadamard character orthogonality: `∑_{y ∈ 𝔽₂ⁿ} (-1)^{⟨u, y⟩} = 2ⁿ` if `u = 0`, else `0`.
-/
theorem sum_bitPhase {n : ℕ} (u : BitStr n) :
    (∑ y : BitStr n, bitPhase u y) = if u = 0 then ((2 ^ n : ℕ) : ℂ) else 0 := by
  classical
  split_ifs with hu
  · subst hu
    simp [bitPhase_zero_left, Fintype.card_pi, ZMod.card]
  · have hne : ∃ i : Fin n, u i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hu (funext hall)
    obtain ⟨i₀, hi₀⟩ := hne
    have hui₀ : u i₀ = 1 := by
      have hlt : (u i₀).val < 2 := ZMod.val_lt (u i₀)
      have hne0 : (u i₀).val ≠ 0 := fun h0 ↦ hi₀ ((ZMod.val_eq_zero _).mp h0)
      have h1 : (u i₀).val = 1 := by omega
      rw [← ZMod.natCast_zmod_val (u i₀), h1]
      rfl
    let e : BitStr n := fun i ↦ if i = i₀ then 1 else 0
    have hdot : bitDot u e = 1 := by
      simp [bitDot, e, hui₀]
    have hphase : bitPhase u e = -1 := by
      simp [bitPhase, hdot, ZMod.val_one]
    have hsum : (∑ y : BitStr n, bitPhase u y) = ∑ y : BitStr n, bitPhase u (y + e) :=
      (Fintype.sum_equiv (Equiv.addRight e) _ _ fun _ ↦ rfl).symm
    have hneg : (∑ y : BitStr n, bitPhase u (y + e)) = - ∑ y : BitStr n, bitPhase u y := by
      simp only [bitPhase_add_right, hphase, mul_neg_one, sum_neg_distrib]
    linear_combination (hsum.trans hneg) / 2

/-! ### Database and Register Types -/

/-- A standard random oracle truth table `H : [M] → 𝔽₂ⁿ`. -/
abbrev OracleTable (M n : ℕ) := Fin M → BitStr n

/-- A compressed-oracle database `D : [M] → 𝔽₂ⁿ ∪ {⊥}`, with `none` representing `⊥`. -/
abbrev CompDB (M n : ℕ) := Fin M → Option (BitStr n)

/-- Embedding of a standard truth table `H` as a fully-defined compressed database `some ∘ H`. -/
@[expose] def OracleTable.toCompDB {M n : ℕ} (H : OracleTable M n) : CompDB M n :=
  fun x ↦ some (H x)

theorem OracleTable.toCompDB_injective {M n : ℕ} :
    Function.Injective (@OracleTable.toCompDB M n) := by
  intro H₁ H₂ h
  funext x
  exact Option.some_injective _ (congrFun h x)

/-- The empty compressed database `∅ = (⊥, …, ⊥)`. -/
@[expose] def emptyDB (M n : ℕ) : CompDB M n := fun _ ↦ none

/-- Number of non-`⊥` entries `|D|` in a compressed database `D`. -/
@[expose] def dbSize {M n : ℕ} (D : CompDB M n) : ℕ :=
  (univ.filter (fun x : Fin M ↦ (D x).isSome)).card

@[simp] theorem dbSize_empty (M n : ℕ) : dbSize (emptyDB M n) = 0 := by
  simp [dbSize, emptyDB]

theorem dbSize_update_le_succ {M n : ℕ} (D : CompDB M n) (x : Fin M) (v : Option (BitStr n)) :
    dbSize (Function.update D x v) ≤ dbSize D + 1 := by
  classical
  have hsub : univ.filter (fun z : Fin M ↦ (Function.update D x v z).isSome) ⊆
      insert x (univ.filter (fun z : Fin M ↦ (D z).isSome)) := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and, mem_insert] at hz ⊢
    by_cases hzx : z = x
    · exact Or.inl hzx
    · exact Or.inr (by simpa [Function.update, hzx] using hz)
  exact (card_le_card hsub).trans (card_insert_le _ _)

/-- Algorithm register tuple `(x, u, w, r)` on `Fin M × BitStr n × W × R`. -/
abbrev AlgReg (M n : ℕ) (W R : Type*) := Fin M × BitStr n × W × R

/-- Joint quantum state space `ℂ^{(X × U × W × R) × D}`. -/
abbrev JointState (M n : ℕ) (W R D : Type*) := EuclideanSpace ℂ (AlgReg M n W R × D)

/-! ### Single-entry `StdDecomp`, `CPhO`, and Hadamard basis -/

/-- The single-entry `StdDecomp` matrix entry on `Option (BitStr n)`:
swaps `|⊥⟩` with `|+⟩ = 2^{-n/2} ∑_y |y⟩` and fixes all `|û⟩` (`u ≠ 0`). -/
noncomputable def stdDecompCoeff (n : ℕ) : Option (BitStr n) → Option (BitStr n) → ℂ
  | none, none => 0
  | none, some _ => ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ)
  | some _, none => ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ)
  | some y, some y' => (if y = y' then 1 else 0) - (((2 ^ n : ℕ) : ℂ)⁻¹)

theorem stdDecompCoeff_symm (n : ℕ) (a b : Option (BitStr n)) :
    stdDecompCoeff n a b = stdDecompCoeff n b a := by
  cases a <;> cases b <;> simp [stdDecompCoeff, eq_comm]

theorem star_stdDecompCoeff (n : ℕ) (a b : Option (BitStr n)) :
    star (stdDecompCoeff n a b) = stdDecompCoeff n a b := by
  cases a <;> cases b <;> simp [stdDecompCoeff]

/-- Single-entry `StdDecomp` linear map on `ℂ^{Option (BitStr n)}`. -/
noncomputable def stdDecompEntryLM (n : ℕ) :
    EuclideanSpace ℂ (Option (BitStr n)) →ₗ[ℂ] EuclideanSpace ℂ (Option (BitStr n)) where
  toFun v := WithLp.toLp 2 fun a ↦ ∑ b : Option (BitStr n), stdDecompCoeff n a b * v.ofLp b
  map_add' u v := by
    ext a; simp [mul_add, sum_add_distrib]
  map_smul' c v := by
    ext a
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring

theorem stdDecompEntryLM_apply_none (n : ℕ) (v : EuclideanSpace ℂ (Option (BitStr n))) :
    (stdDecompEntryLM n v).ofLp none =
      (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * ∑ y : BitStr n, v.ofLp (some y) := by
  simp [stdDecompEntryLM, Fintype.sum_option, stdDecompCoeff, mul_sum]

theorem stdDecompEntryLM_apply_some (n : ℕ) (v : EuclideanSpace ℂ (Option (BitStr n)))
    (y : BitStr n) :
    (stdDecompEntryLM n v).ofLp (some y) =
      v.ofLp (some y) + (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * v.ofLp none -
        (((2 ^ n : ℕ) : ℂ)⁻¹) * ∑ y' : BitStr n, v.ofLp (some y') := by
  simp only [stdDecompEntryLM, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
    Fintype.sum_option, stdDecompCoeff, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib,
    sum_ite_eq, mem_univ, ite_true, mul_sum]
  ring

theorem inv_sqrt_pow_two_mul_self (n : ℕ) :
    (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) =
      (((2 ^ n : ℕ) : ℂ)⁻¹) := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  push_cast
  rfl

private theorem card_bitStr_complex (n : ℕ) :
    (Fintype.card (BitStr n) : ℂ) = ((2 ^ n : ℕ) : ℂ) := by
  simp [Fintype.card_pi, ZMod.card]

theorem stdDecompEntryLM_involutive (n : ℕ) (v : EuclideanSpace ℂ (Option (BitStr n))) :
    stdDecompEntryLM n (stdDecompEntryLM n v) = v := by
  have hN0 : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero n two_ne_zero)
  have hsq := inv_sqrt_pow_two_mul_self n
  have hsq_r : Real.sqrt (2 ^ n : ℝ) * Real.sqrt (2 ^ n : ℝ) = ((2 ^ n : ℕ) : ℝ) := by
    rw [Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  have hs_pos : 0 < Real.sqrt (2 ^ n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hsum : (∑ y : BitStr n, (stdDecompEntryLM n v).ofLp (some y)) =
      (((Real.sqrt (2 ^ n : ℝ)) : ℂ)) * v.ofLp none := by
    simp only [stdDecompEntryLM_apply_some, sum_sub_distrib, sum_add_distrib, sum_const,
      card_univ, nsmul_eq_mul, card_bitStr_complex]
    have hmul : ((2 ^ n : ℕ) : ℂ) * (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) =
        ((Real.sqrt (2 ^ n : ℝ)) : ℂ) := by
      have hreal : ((2 ^ n : ℕ) : ℝ) * (Real.sqrt (2 ^ n : ℝ))⁻¹ = Real.sqrt (2 ^ n : ℝ) := by
        rw [← hsq_r]; field_simp [hs_pos.ne']
      have hcm := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
      simpa only [Complex.ofReal_mul, Complex.ofReal_natCast] using hcm
    have hcancel : ((2 ^ n : ℕ) : ℂ) * (((2 ^ n : ℕ) : ℂ)⁻¹ *
        ∑ y' : BitStr n, v.ofLp (some y')) = ∑ y' : BitStr n, v.ofLp (some y') := by
      rw [← mul_assoc, mul_inv_cancel₀ hN0, one_mul]
    rw [hcancel, ← mul_assoc, hmul]
    ring
  ext a
  cases a with
  | none =>
    rw [stdDecompEntryLM_apply_none, hsum, ← mul_assoc]
    have hs : (((Real.sqrt (2 ^ n : ℝ)) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have hinv : (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * ((Real.sqrt (2 ^ n : ℝ)) : ℂ) = 1 := by
      rw [Complex.ofReal_inv, inv_mul_cancel₀ hs]
    rw [hinv, one_mul]
  | some y =>
    rw [stdDecompEntryLM_apply_some, stdDecompEntryLM_apply_some, stdDecompEntryLM_apply_none,
      hsum]
    have h1 : (((2 ^ n : ℕ) : ℂ)⁻¹) * (((Real.sqrt (2 ^ n : ℝ)) : ℂ)) =
        (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) := by
      have hreal : ((2 ^ n : ℕ) : ℝ)⁻¹ * Real.sqrt (2 ^ n : ℝ) = (Real.sqrt (2 ^ n : ℝ))⁻¹ := by
        rw [← hsq_r]; field_simp [hs_pos.ne']
      have hcm := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
      simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast] using hcm
    linear_combination (∑ y' : BitStr n, v.ofLp (some y')) * hsq - v.ofLp none * h1

theorem stdDecompEntryLM_inner (n : ℕ) (u v : EuclideanSpace ℂ (Option (BitStr n))) :
    inner ℂ u (stdDecompEntryLM n v) = inner ℂ (stdDecompEntryLM n u) v := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    stdDecompEntryLM, LinearMap.coe_mk, AddHom.coe_mk, star_sum, star_mul',
    star_stdDecompCoeff, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  rw [stdDecompCoeff_symm]
  ring

/-- Single-entry `StdDecomp` as a linear isometry equivalence `≃ₗᵢ[ℂ]`. -/
noncomputable def stdDecompEntry (n : ℕ) :
    EuclideanSpace ℂ (Option (BitStr n)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Option (BitStr n)) where
  toLinearEquiv :=
    LinearEquiv.ofLinearMap (stdDecompEntryLM n) (stdDecompEntryLM n)
      (LinearMap.ext (stdDecompEntryLM_involutive n))
      (LinearMap.ext (stdDecompEntryLM_involutive n))
  norm_map' v := by
    have hsq : ‖stdDecompEntryLM n v‖ ^ 2 = ‖v‖ ^ 2 := by
      have h1 : ((‖stdDecompEntryLM n v‖ : ℂ) ^ 2) =
          inner ℂ (stdDecompEntryLM n v) (stdDecompEntryLM n v) :=
        (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (stdDecompEntryLM n v)).symm
      have h2 : ((‖v‖ : ℂ) ^ 2) = inner ℂ v v :=
        (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v).symm
      have h3 : inner ℂ (stdDecompEntryLM n v) (stdDecompEntryLM n v) = inner ℂ v v := by
        rw [stdDecompEntryLM_inner, stdDecompEntryLM_involutive]
      have h4 : ((‖stdDecompEntryLM n v‖ ^ 2 : ℝ) : ℂ) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
        simpa only [Complex.ofReal_pow] using (h1.trans h3).trans h2.symm
      exact Complex.ofReal_inj.mp h4
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem stdDecompEntry_symm (n : ℕ) :
    (stdDecompEntry n).symm = stdDecompEntry n := by
  ext v a
  rfl

@[simp] theorem stdDecompEntry_apply_none (n : ℕ) (v : EuclideanSpace ℂ (Option (BitStr n))) :
    (stdDecompEntry n v).ofLp none =
      (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * ∑ y : BitStr n, v.ofLp (some y) :=
  stdDecompEntryLM_apply_none n v

@[simp] theorem stdDecompEntry_apply_some (n : ℕ) (v : EuclideanSpace ℂ (Option (BitStr n)))
    (y : BitStr n) :
    (stdDecompEntry n v).ofLp (some y) =
      v.ofLp (some y) + (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * v.ofLp none -
        (((2 ^ n : ℕ) : ℂ)⁻¹) * ∑ y' : BitStr n, v.ofLp (some y') :=
  stdDecompEntryLM_apply_some n v y

@[simp] theorem stdDecompEntry_involutive (n : ℕ) (v : EuclideanSpace ℂ (Option (BitStr n))) :
    stdDecompEntry n (stdDecompEntry n v) = v :=
  stdDecompEntryLM_involutive n v

/-- Single-entry `CPhO'` operator multiplying `|some y⟩` by `(-1)^{⟨u, y⟩}` and fixing `|⊥⟩`. -/
noncomputable def cpho'Entry (n : ℕ) (u : BitStr n) :
    EuclideanSpace ℂ (Option (BitStr n)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Option (BitStr n)) where
  toLinearEquiv :=
    { toFun := fun v ↦ WithLp.toLp 2 fun a ↦
        match a with
        | none => v.ofLp none
        | some y => bitPhase u y * v.ofLp (some y)
      map_add' := fun v w ↦ by
        ext a; cases a <;> simp [mul_add]
      map_smul' := fun c v ↦ by
        ext a; cases a <;> simp [smul_eq_mul]; ring
      invFun := fun v ↦ WithLp.toLp 2 fun a ↦
        match a with
        | none => v.ofLp none
        | some y => bitPhase u y * v.ofLp (some y)
      left_inv := fun v ↦ by
        ext a; cases a with
        | none => rfl
        | some y => simp [← mul_assoc]
      right_inv := fun v ↦ by
        ext a; cases a with
        | none => rfl
        | some y => simp [← mul_assoc] }
  norm_map' v := by
    have hsq : ‖WithLp.toLp 2 (fun a : Option (BitStr n) ↦
        match a with
        | none => v.ofLp none
        | some y => bitPhase u y * v.ofLp (some y))‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine sum_congr rfl fun a _ ↦ ?_
      cases a <;> simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem cpho'Entry_apply_none (n : ℕ) (u : BitStr n)
    (v : EuclideanSpace ℂ (Option (BitStr n))) :
    (cpho'Entry n u v).ofLp none = v.ofLp none := by
  simp [cpho'Entry]

theorem cpho'Entry_apply_some (n : ℕ) (u : BitStr n)
    (v : EuclideanSpace ℂ (Option (BitStr n))) (y : BitStr n) :
    (cpho'Entry n u v).ofLp (some y) = bitPhase u y * v.ofLp (some y) := by
  simp [cpho'Entry]

@[simp] theorem cpho'Entry_zero (n : ℕ) (v : EuclideanSpace ℂ (Option (BitStr n))) :
    cpho'Entry n 0 v = v := by
  ext a; cases a <;> simp [cpho'Entry_apply_none, cpho'Entry_apply_some]

/-- Single-entry compressed phase oracle `CPhO_u = StdDecomp ∘ CPhO'_u ∘ StdDecomp`. -/
noncomputable def cphoEntry (n : ℕ) (u : BitStr n) :
    EuclideanSpace ℂ (Option (BitStr n)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Option (BitStr n)) :=
  (stdDecompEntry n).trans ((cpho'Entry n u).trans (stdDecompEntry n))

theorem cphoEntry_eq (n : ℕ) (u : BitStr n) :
    cphoEntry n u = (stdDecompEntry n).trans ((cpho'Entry n u).trans (stdDecompEntry n)) := by
  simp [cphoEntry]

@[simp] theorem cphoEntry_zero (n : ℕ) (v : EuclideanSpace ℂ (Option (BitStr n))) :
    cphoEntry n 0 v = v := by
  simp [cphoEntry]

/-- Compressed phase oracle action on an empty database entry (`D(x) = none`):
for `u ≠ 0`, `CPhO_u |⊥⟩ = ∑_y ((-1)^{⟨u, y⟩} / √N) |y⟩`. -/
theorem cphoEntry_ket_none (n : ℕ) {u : BitStr n} (hu : u ≠ 0) :
    cphoEntry n u (Cslib.Quantum.ket none) =
      WithLp.toLp 2 fun a : Option (BitStr n) ↦
        match a with
        | none => 0
        | some y => (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * bitPhase u y := by
  have hsum_u : (∑ y : BitStr n, bitPhase u y) = 0 := by
    simp [sum_bitPhase, hu]
  have h1 : (stdDecompEntry n (Cslib.Quantum.ket none)).ofLp none = 0 := by
    simp [Cslib.Quantum.ket_apply]
  have h2 : ∀ y : BitStr n, (stdDecompEntry n (Cslib.Quantum.ket none)).ofLp (some y) =
      (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) := by
    intro y; simp [Cslib.Quantum.ket_apply]
  ext a
  cases a with
  | none =>
    simp only [cphoEntry, LinearIsometryEquiv.trans_apply, stdDecompEntry_apply_none,
      cpho'Entry_apply_some, h2]
    have hmul : (∑ x : BitStr n, bitPhase u x * (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ)) =
        (∑ x : BitStr n, bitPhase u x) * (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) :=
      (sum_mul ..).symm
    rw [hmul, hsum_u, zero_mul, mul_zero]
  | some y =>
    simp only [cphoEntry, LinearIsometryEquiv.trans_apply, stdDecompEntry_apply_some,
      cpho'Entry_apply_some, cpho'Entry_apply_none, h1, h2, mul_zero, add_zero]
    have hmul : (∑ x : BitStr n, bitPhase u x * (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ)) =
        (∑ x : BitStr n, bitPhase u x) * (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) :=
      (sum_mul ..).symm
    rw [hmul, hsum_u, zero_mul, mul_zero, sub_zero, mul_comm]

/-- Compressed phase oracle action on a populated database entry (`D(x) = some z`):
for `u ≠ 0` and `z : BitStr n`, `CPhO_u |z⟩` has exact amplitudes
`(-1)^{⟨u, z⟩}/√N` on `|⊥⟩`, `(1 + (-1)^{⟨u, z⟩}(N - 2))/N` on `|z⟩`, and
`(1 - (-1)^{⟨u, y⟩} - (-1)^{⟨u, z⟩})/N` on `|y⟩` for `y ≠ z`. -/
theorem cphoEntry_ket_some (n : ℕ) {u : BitStr n} (hu : u ≠ 0) (z : BitStr n) :
    cphoEntry n u (Cslib.Quantum.ket (some z)) =
      WithLp.toLp 2 fun a : Option (BitStr n) ↦
        match a with
        | none => bitPhase u z * (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ)
        | some y =>
          if y = z then
            (1 + bitPhase u z * (((2 ^ n : ℕ) : ℂ) - 2)) * (((2 ^ n : ℕ) : ℂ)⁻¹)
          else
            (1 - bitPhase u y - bitPhase u z) * (((2 ^ n : ℕ) : ℂ)⁻¹) := by
  have hsum_u : (∑ y : BitStr n, bitPhase u y) = 0 := by
    simp [sum_bitPhase, hu]
  have hN0 : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero n two_ne_zero)
  have hsq := inv_sqrt_pow_two_mul_self n
  have h1 : (stdDecompEntry n (Cslib.Quantum.ket (some z))).ofLp none =
      (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) := by
    simp [Cslib.Quantum.ket_apply]
  have h2 : ∀ y : BitStr n, (stdDecompEntry n (Cslib.Quantum.ket (some z))).ofLp (some y) =
      (if y = z then (1 : ℂ) else 0) - (((2 ^ n : ℕ) : ℂ)⁻¹) := by
    intro y; simp [Cslib.Quantum.ket_apply]
  have hsum_mid : (∑ y' : BitStr n,
      (cpho'Entry n u (stdDecompEntry n (Cslib.Quantum.ket (some z)))).ofLp (some y')) =
      bitPhase u z := by
    simp only [cpho'Entry_apply_some, h2, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib,
      sum_ite_eq', mem_univ, ite_true]
    rw [← sum_mul, hsum_u, zero_mul, sub_zero]
  ext a
  cases a with
  | none =>
    simp only [cphoEntry, LinearIsometryEquiv.trans_apply, stdDecompEntry_apply_none,
      hsum_mid, mul_comm]
  | some y =>
    simp only [cphoEntry, LinearIsometryEquiv.trans_apply, stdDecompEntry_apply_some]
    rw [hsum_mid]
    simp only [cpho'Entry_apply_none, cpho'Entry_apply_some, h1, h2]
    split_ifs with hyz
    · subst hyz
      have hNcancel : ((2 ^ n : ℕ) : ℂ) * (((2 ^ n : ℕ) : ℂ)⁻¹) = 1 := mul_inv_cancel₀ hN0
      linear_combination hsq - bitPhase u y * hNcancel
    · linear_combination hsq

/-- Compressed Hadamard basis vector `|d̂⟩`: `|0̂⟩ = |⊥⟩`, and
`|d̂⟩ = 2^{-n/2} ∑_y (-1)^{⟨d, y⟩} |y⟩` for `d ≠ 0`. -/
@[expose] noncomputable def ketHat {n : ℕ} (d : BitStr n) : EuclideanSpace ℂ (Option (BitStr n)) :=
  if d = 0 then Cslib.Quantum.ket none
  else WithLp.toLp 2 fun a ↦
    match a with
    | none => 0
    | some y => (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * bitPhase d y

theorem stdDecompEntry_ketHat {n : ℕ} (d : BitStr n) :
    stdDecompEntry n (ketHat d) =
      WithLp.toLp 2 fun a ↦
        match a with
        | none => 0
        | some y => (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * bitPhase d y := by
  by_cases hd : d = 0
  · subst hd
    ext a
    cases a with
    | none => simp [ketHat, Cslib.Quantum.ket_apply]
    | some y => simp [ketHat, Cslib.Quantum.ket_apply]
  · have hsum_d : (∑ y : BitStr n, bitPhase d y) = 0 := by simp [sum_bitPhase, hd]
    ext a
    cases a with
    | none =>
      simp only [ketHat, hd, ↓reduceIte, stdDecompEntry_apply_none]
      rw [← mul_sum, hsum_d, mul_zero, mul_zero]
    | some y =>
      simp only [ketHat, hd, ↓reduceIte, stdDecompEntry_apply_some, mul_zero, add_zero]
      rw [← mul_sum, hsum_d, mul_zero, mul_zero, sub_zero]

/-- **Action of `CPhO_u` in the Hadamard basis**: `CPhO_u |d̂⟩ = |d + û⟩`
in the Fourier/Hadamard basis. -/
theorem cphoEntry_ketHat {n : ℕ} (u d : BitStr n) :
    cphoEntry n u (ketHat d) = ketHat (d + u) := by
  have hstep : cpho'Entry n u (stdDecompEntry n (ketHat d)) =
      stdDecompEntry n (ketHat (d + u)) := by
    ext a
    cases a with
    | none => simp [cpho'Entry_apply_none, stdDecompEntry_ketHat]
    | some y =>
      simp only [cpho'Entry_apply_some, stdDecompEntry_ketHat, PiLp.toLp_apply,
        bitPhase_add_left]
      ring
  calc cphoEntry n u (ketHat d)
      = stdDecompEntry n (cpho'Entry n u (stdDecompEntry n (ketHat d))) := rfl
    _ = stdDecompEntry n (stdDecompEntry n (ketHat (d + u))) := by rw [hstep]
    _ = ketHat (d + u) := stdDecompEntry_involutive n _

theorem orthonormal_ketHat (n : ℕ) : Orthonormal ℂ (@ketHat n) := by
  have h1 : ∀ d : BitStr n, ‖ketHat d‖ = 1 := by
    intro d
    rw [← (stdDecompEntry n).norm_map]
    have hsq : ‖stdDecompEntry n (ketHat d)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
      simp only [stdDecompEntry_ketHat, PiLp.toLp_apply, norm_zero, zero_pow two_ne_zero, zero_add,
        norm_mul, norm_bitPhase, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ n), sum_const, card_univ, nsmul_eq_mul,
        Fintype.card_pi, ZMod.card, prod_const, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [pow_ne_zero n (two_ne_zero : (2 : ℝ) ≠ 0)]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  refine ⟨h1, ?_⟩
  intro d₁ d₂ hne
  rw [← (stdDecompEntry n).inner_map_map]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    Fintype.sum_option, stdDecompEntry_ketHat, star_zero, zero_mul, zero_add,
    star_mul', star_bitPhase]
  have hrew : (∑ y : BitStr n,
      (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * bitPhase d₂ y *
        (star (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * bitPhase d₁ y)) =
      (((2 ^ n : ℕ) : ℂ)⁻¹) * ∑ y : BitStr n, bitPhase (d₁ + d₂) y := by
    rw [mul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [Complex.star_def, Complex.conj_ofReal, bitPhase_add_left]
    have hsq := inv_sqrt_pow_two_mul_self n
    linear_combination (bitPhase d₁ y * bitPhase d₂ y) * hsq
  have hadd_ne : d₁ + d₂ ≠ 0 := by
    intro hadd
    apply hne
    have := congrArg (· + d₂) hadd
    simpa [add_assoc] using this
  rw [hrew, sum_bitPhase]
  simp [hadd_ne]

/-- The Hadamard basis embedding sending `|d⟩ ↦ |d̂⟩` on `Option (BitStr n)`. -/
noncomputable def hadamardBasisIso (n : ℕ) :
    EuclideanSpace ℂ (BitStr n) →ₗᵢ[ℂ] EuclideanSpace ℂ (Option (BitStr n)) where
  toLinearMap :=
    { toFun := fun v ↦ ∑ d : BitStr n, v.ofLp d • ketHat d
      map_add' := fun u v ↦ by simp [add_smul, sum_add_distrib]
      map_smul' := fun c v ↦ by simp [smul_sum, mul_smul] }
  norm_map' v := by
    have hsq : ‖∑ d : BitStr n, v.ofLp d • ketHat d‖ ^ 2 = ‖v‖ ^ 2 := by
      have hinner : inner ℂ (∑ d : BitStr n, v.ofLp d • ketHat d)
          (∑ d : BitStr n, v.ofLp d • ketHat d) =
          ∑ d : BitStr n, ((‖v.ofLp d‖ ^ 2 : ℝ) : ℂ) := by
        rw [sum_inner]
        refine sum_congr rfl fun d _ ↦ ?_
        rw [inner_sum, sum_eq_single d]
        · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
            (orthonormal_ketHat n).1 d]
          simp only [map_one, one_pow, mul_one]
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        · intro d' _ hd'
          rw [inner_smul_left, inner_smul_right, (orthonormal_ketHat n).2 hd'.symm,
            mul_zero, mul_zero]
        · intro h; exact absurd (mem_univ d) h
      have hreal : ‖∑ d : BitStr n, v.ofLp d • ketHat d‖ ^ 2 = ∑ d : BitStr n, ‖v.ofLp d‖ ^ 2 := by
        have h0 := congrArg Complex.re
          (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ d : BitStr n, v.ofLp d • ketHat d))
        rw [hinner] at h0
        simpa [sq] using h0.symm
      rw [hreal, EuclideanSpace.norm_sq_eq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem hadamardBasisIso_ket {n : ℕ} (d : BitStr n) :
    hadamardBasisIso n (Cslib.Quantum.ket d) = ketHat d := by
  change (∑ d' : BitStr n, (Cslib.Quantum.ket d).ofLp d' • ketHat d') = ketHat d
  rw [sum_eq_single d]
  · simp [Cslib.Quantum.ket_apply]
  · intro d' _ hd'; simp [Cslib.Quantum.ket_apply, hd']
  · intro h; exact absurd (mem_univ d) h

/-! ### Lifting Single-Coordinate Operators to `CompDB M n` -/

/-- Lift a linear map `L` on a single entry `Option (BitStr n)` to coordinate `x : Fin M` of a
compressed database `CompDB M n`. -/
noncomputable def liftCoordLM {M n : ℕ} (x : Fin M)
    (L : EuclideanSpace ℂ (Option (BitStr n)) →ₗ[ℂ] EuclideanSpace ℂ (Option (BitStr n))) :
    EuclideanSpace ℂ (CompDB M n) →ₗ[ℂ] EuclideanSpace ℂ (CompDB M n) where
  toFun ψ := WithLp.toLp 2 fun D ↦
    (L (WithLp.toLp 2 fun v ↦ ψ.ofLp (Function.update D x v))).ofLp (D x)
  map_add' ψ φ := by
    ext D
    have h : (WithLp.toLp 2 fun v ↦ (ψ + φ).ofLp (Function.update D x v)) =
        (WithLp.toLp 2 fun v ↦ ψ.ofLp (Function.update D x v)) +
        (WithLp.toLp 2 fun v ↦ φ.ofLp (Function.update D x v)) := rfl
    change (L (WithLp.toLp 2 fun v ↦ (ψ + φ).ofLp (Function.update D x v))).ofLp (D x) = _
    rw [h, map_add]; rfl
  map_smul' c ψ := by
    ext D
    have h : (WithLp.toLp 2 fun v ↦ (c • ψ).ofLp (Function.update D x v)) =
        c • (WithLp.toLp 2 fun v ↦ ψ.ofLp (Function.update D x v)) := rfl
    change (L (WithLp.toLp 2 fun v ↦ (c • ψ).ofLp (Function.update D x v))).ofLp (D x) = _
    rw [h, map_smul]; rfl

theorem liftCoordLM_comp {M n : ℕ} (x : Fin M)
    (L₁ L₂ : EuclideanSpace ℂ (Option (BitStr n)) →ₗ[ℂ] EuclideanSpace ℂ (Option (BitStr n)))
    (ψ : EuclideanSpace ℂ (CompDB M n)) :
    liftCoordLM x L₁ (liftCoordLM x L₂ ψ) = liftCoordLM x (L₁.comp L₂) ψ := by
  ext D
  have hinner : (WithLp.toLp 2 fun v ↦
      (L₂ (WithLp.toLp 2 fun w ↦ ψ.ofLp (Function.update (Function.update D x v) x w))).ofLp
        (Function.update D x v x)) =
      L₂ (WithLp.toLp 2 fun w ↦ ψ.ofLp (Function.update D x w)) := by
    ext v
    simp only [Function.update_self]
    have hupd : (WithLp.toLp 2 fun w ↦ ψ.ofLp (Function.update (Function.update D x v) x w)) =
        (WithLp.toLp 2 fun w ↦ ψ.ofLp (Function.update D x w)) := by
      ext w; simp [Function.update_idem]
    rw [hupd]
  change (L₁ (WithLp.toLp 2 fun v ↦
      (L₂ (WithLp.toLp 2 fun w ↦ ψ.ofLp (Function.update (Function.update D x v) x w))).ofLp
        (Function.update D x v x))).ofLp (D x) = _
  rw [hinner]; rfl

theorem liftCoordLM_id {M n : ℕ} (x : Fin M) :
    liftCoordLM x (LinearMap.id : EuclideanSpace ℂ (Option (BitStr n)) →ₗ[ℂ] _) =
      LinearMap.id := by
  ext ψ D
  simp [liftCoordLM]

/-- Decompose `CompDB M n` as
`(Fin M → Option (BitStr n)) ≃ Option (BitStr n) × ({y // y ≠ x} → Option (BitStr n))`. -/
@[expose] def compDBSplitEquiv {M n : ℕ} (x : Fin M) :
    CompDB M n ≃ Option (BitStr n) × ({ y : Fin M // y ≠ x } → Option (BitStr n)) where
  toFun D := (D x, fun y ↦ D y.1)
  invFun p y := if h : y = x then p.1 else p.2 ⟨y, h⟩
  left_inv D := by ext y; by_cases h : y = x <;> simp [h]
  right_inv p := Prod.ext (by simp) (funext fun ⟨y, hy⟩ ↦ by simp [hy])

theorem update_compDBSplitEquiv_symm {M n : ℕ} (x : Fin M)
    (v w : Option (BitStr n)) (rest : { y : Fin M // y ≠ x } → Option (BitStr n)) :
    Function.update ((compDBSplitEquiv x).symm (v, rest)) x w =
      (compDBSplitEquiv x).symm (w, rest) := by
  ext y
  by_cases h : y = x <;> simp [Function.update, compDBSplitEquiv, h]

/-- Lift a single-entry linear isometry equivalence to coordinate `x` of `CompDB M n`. -/
noncomputable def liftCoord {M n : ℕ} (x : Fin M)
    (U : EuclideanSpace ℂ (Option (BitStr n)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Option (BitStr n))) :
    EuclideanSpace ℂ (CompDB M n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (CompDB M n) where
  toLinearEquiv :=
    LinearEquiv.ofLinearMap (liftCoordLM x U.toLinearMap) (liftCoordLM x U.symm.toLinearMap)
      (LinearMap.ext fun ψ ↦ by
        change liftCoordLM x U.toLinearMap (liftCoordLM x U.symm.toLinearMap ψ) = ψ
        rw [liftCoordLM_comp]
        have hid : U.toLinearMap.comp U.symm.toLinearMap = LinearMap.id := by
          ext v a; exact congrArg (fun w : EuclideanSpace ℂ _ ↦ w.ofLp a) (U.apply_symm_apply v)
        rw [hid, liftCoordLM_id]; rfl)
      (LinearMap.ext fun ψ ↦ by
        change liftCoordLM x U.symm.toLinearMap (liftCoordLM x U.toLinearMap ψ) = ψ
        rw [liftCoordLM_comp]
        have hid : U.symm.toLinearMap.comp U.toLinearMap = LinearMap.id := by
          ext v a; exact congrArg (fun w : EuclideanSpace ℂ _ ↦ w.ofLp a) (U.symm_apply_apply v)
        rw [hid, liftCoordLM_id]; rfl)
  norm_map' ψ := by
    have hsq : ‖liftCoordLM x U.toLinearMap ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rw [← Fintype.sum_equiv (compDBSplitEquiv x).symm _ _ (fun _ ↦ rfl)]
      rw [← Fintype.sum_equiv (compDBSplitEquiv x).symm _ _ (fun _ ↦ rfl)]
      rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
      refine sum_congr rfl fun rest _ ↦ ?_
      let slice : EuclideanSpace ℂ (Option (BitStr n)) :=
        WithLp.toLp 2 fun v ↦ ψ.ofLp ((compDBSplitEquiv x).symm (v, rest))
      have hnorm : ‖U slice‖ ^ 2 = ‖slice‖ ^ 2 := by rw [U.norm_map]
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hnorm
      convert hnorm using 2 with v
      have hx : (compDBSplitEquiv x).symm (v, rest) x = v := by simp [compDBSplitEquiv]
      have hupd : (WithLp.toLp 2 fun w ↦
          ψ.ofLp (Function.update ((compDBSplitEquiv x).symm (v, rest)) x w)) = slice := by
        ext w; exact congrArg ψ.ofLp (update_compDBSplitEquiv_symm x v w rest)
      change ‖(U (WithLp.toLp 2 fun w ↦
        ψ.ofLp (Function.update ((compDBSplitEquiv x).symm (v, rest)) x w))).ofLp
          ((compDBSplitEquiv x).symm (v, rest) x)‖ ^ 2 = _
      rw [hx, hupd]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem liftCoord_apply {M n : ℕ} (x : Fin M)
    (U : EuclideanSpace ℂ (Option (BitStr n)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Option (BitStr n)))
    (ψ : EuclideanSpace ℂ (CompDB M n)) (D : CompDB M n) :
    (liftCoord x U ψ).ofLp D =
      (U (WithLp.toLp 2 fun v ↦ ψ.ofLp (Function.update D x v))).ofLp (D x) := by
  simp [liftCoord, liftCoordLM]

theorem liftCoord_trans {M n : ℕ} (x : Fin M)
    (U₁ U₂ : EuclideanSpace ℂ (Option (BitStr n)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Option (BitStr n)))
    (ψ : EuclideanSpace ℂ (CompDB M n)) :
    liftCoord x U₂ (liftCoord x U₁ ψ) = liftCoord x (U₁.trans U₂) ψ := by
  ext D
  rw [liftCoord_apply, liftCoord_apply, LinearIsometryEquiv.trans_apply]
  have hslice : (WithLp.toLp 2 fun v ↦ (liftCoord x U₁ ψ).ofLp (Function.update D x v)) =
      U₁ (WithLp.toLp 2 fun w ↦ ψ.ofLp (Function.update D x w)) := by
    ext v
    rw [PiLp.toLp_apply, liftCoord_apply, Function.update_self]
    have hupd : (WithLp.toLp 2 fun w ↦ ψ.ofLp (Function.update (Function.update D x v) x w)) =
        WithLp.toLp 2 fun w ↦ ψ.ofLp (Function.update D x w) := by
      ext w; simp [Function.update_idem]
    rw [hupd]
  rw [hslice]

/-- Single-coordinate `StdDecomp` on coordinate `x : Fin M` of the database register. -/
noncomputable def stdDecompCoord {M n : ℕ} (x : Fin M) :
    EuclideanSpace ℂ (CompDB M n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (CompDB M n) :=
  liftCoord x (stdDecompEntry n)

theorem stdDecompCoord_eq {M n : ℕ} (x : Fin M) :
    @stdDecompCoord M n x = liftCoord x (stdDecompEntry n) := by
  simp [stdDecompCoord]

theorem stdDecompCoord_apply {M n : ℕ} (x : Fin M) (ψ : EuclideanSpace ℂ (CompDB M n))
    (D : CompDB M n) :
    (stdDecompCoord x ψ).ofLp D =
      (stdDecompEntry n (WithLp.toLp 2 fun v ↦ ψ.ofLp (Function.update D x v))).ofLp (D x) :=
  liftCoord_apply x (stdDecompEntry n) ψ D

theorem stdDecompCoord_involutive {M n : ℕ} (x : Fin M) (ψ : EuclideanSpace ℂ (CompDB M n)) :
    stdDecompCoord x (stdDecompCoord x ψ) = ψ := by
  change liftCoordLM x (stdDecompEntry n).toLinearMap
    (liftCoordLM x (stdDecompEntry n).toLinearMap ψ) = ψ
  rw [liftCoordLM_comp]
  have hid : (stdDecompEntry n).toLinearMap.comp (stdDecompEntry n).toLinearMap = LinearMap.id := by
    ext v a; exact congrArg (fun w : EuclideanSpace ℂ _ ↦ w.ofLp a) (stdDecompEntry_involutive n v)
  rw [hid, liftCoordLM_id]
  rfl

theorem stdDecompCoord_comm {M n : ℕ} (x y : Fin M) (ψ : EuclideanSpace ℂ (CompDB M n)) :
    stdDecompCoord x (stdDecompCoord y ψ) = stdDecompCoord y (stdDecompCoord x ψ) := by
  by_cases hxy : x = y
  · subst hxy; rfl
  ext D
  change ∑ a : Option (BitStr n), stdDecompCoeff n (D x) a *
      (∑ b : Option (BitStr n), stdDecompCoeff n (Function.update D x a y) b *
        ψ.ofLp (Function.update (Function.update D x a) y b)) =
    ∑ b : Option (BitStr n), stdDecompCoeff n (D y) b *
      (∑ a : Option (BitStr n), stdDecompCoeff n (Function.update D y b x) a *
        ψ.ofLp (Function.update (Function.update D y b) x a))
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ ↦ sum_congr rfl fun a _ ↦ ?_
  have h1 : Function.update D x a y = D y := Function.update_of_ne (Ne.symm hxy) a D
  have h2 : Function.update D y b x = D x := Function.update_of_ne hxy b D
  have h3 : Function.update (Function.update D x a) y b =
      Function.update (Function.update D y b) x a := Function.update_comm hxy a b D
  rw [h1, h2, h3]
  ring

/-- Apply `StdDecomp` on every coordinate `x ∈ s` of the database register `CompDB M n`. -/
noncomputable def decompressSubset (M n : ℕ) (s : Finset (Fin M)) :
    EuclideanSpace ℂ (CompDB M n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (CompDB M n) :=
  s.noncommProd (fun x ↦ @stdDecompCoord M n x) (fun x _ y _ _ ↦ by
    ext ψ D
    exact congrArg (fun w : EuclideanSpace ℂ _ ↦ w.ofLp D) (stdDecompCoord_comm x y ψ))

/-- Apply `StdDecomp` on all coordinates `x ∈ Fin M` (`DecompressAll`). -/
noncomputable def decompressAll (M n : ℕ) :
    EuclideanSpace ℂ (CompDB M n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (CompDB M n) :=
  decompressSubset M n (univ : Finset (Fin M))

theorem decompressSubset_empty (M n : ℕ) :
    decompressSubset M n (∅ : Finset (Fin M)) =
      LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (CompDB M n)) :=
  Finset.noncommProd_empty _ _

theorem decompressSubset_insert {M n : ℕ} {s : Finset (Fin M)} {x : Fin M} (hx : x ∉ s) :
    decompressSubset M n (insert x s) = (decompressSubset M n s).trans (stdDecompCoord x) := by
  ext ψ D
  have hprod := Finset.noncommProd_insert_of_notMem s x (fun z ↦ @stdDecompCoord M n z)
    (fun a _ b _ _ ↦ by
      ext φ d
      exact congrArg (fun w : EuclideanSpace ℂ _ ↦ w.ofLp d) (stdDecompCoord_comm a b φ)) hx
  change ((insert x s).noncommProd (fun z ↦ @stdDecompCoord M n z) _ ψ).ofLp D = _
  rw [hprod]
  rfl

theorem decompressSubset_involutive {M n : ℕ} (s : Finset (Fin M))
    (ψ : EuclideanSpace ℂ (CompDB M n)) :
    decompressSubset M n s (decompressSubset M n s ψ) = ψ := by
  classical
  induction s using Finset.induction_on generalizing ψ with
  | empty => simp [decompressSubset_empty]
  | insert x s hx ih =>
    rw [decompressSubset_insert hx]
    simp only [LinearIsometryEquiv.trans_apply]
    have hcomm : ∀ φ, stdDecompCoord x (decompressSubset M n s φ) =
        decompressSubset M n s (stdDecompCoord x φ) := by
      clear ih ψ
      induction s using Finset.induction_on with
      | empty => intro φ; simp [decompressSubset_empty]
      | insert y s' hy ihs =>
        intro φ
        rw [decompressSubset_insert hy]
        simp only [LinearIsometryEquiv.trans_apply]
        rw [stdDecompCoord_comm, ihs (fun h ↦ hx (mem_insert_of_mem h))]
    rw [← hcomm, stdDecompCoord_involutive, ih]

theorem decompressAll_involutive {M n : ℕ} (ψ : EuclideanSpace ℂ (CompDB M n)) :
    decompressAll M n (decompressAll M n ψ) = ψ :=
  decompressSubset_involutive univ ψ

theorem decompressAll_split {M n : ℕ} (x : Fin M) (ψ : EuclideanSpace ℂ (CompDB M n)) :
    decompressAll M n ψ = stdDecompCoord x (decompressSubset M n (univ.erase x) ψ) := by
  classical
  have h : insert x (univ.erase x) = (univ : Finset (Fin M)) := insert_erase (mem_univ x)
  conv_lhs => rw [decompressAll, ← h, decompressSubset_insert (notMem_erase x univ)]
  rfl

theorem decompressSubset_union_disjoint {M n : ℕ} {s t : Finset (Fin M)} (hd : Disjoint s t)
    (ψ : EuclideanSpace ℂ (CompDB M n)) :
    decompressSubset M n (s ∪ t) ψ = decompressSubset M n s (decompressSubset M n t ψ) := by
  classical
  have hprod := Finset.noncommProd_union_of_disjoint hd (f := fun z ↦ @stdDecompCoord M n z)
    (fun a _ b _ _ ↦ by
      ext φ d
      exact congrArg (fun w : EuclideanSpace ℂ _ ↦ w.ofLp d) (stdDecompCoord_comm a b φ))
  change ((s ∪ t).noncommProd (fun z ↦ @stdDecompCoord M n z) _ ψ) = _
  rw [hprod]
  rfl

theorem decompressSubset_singleton {M n : ℕ} (x : Fin M) :
    decompressSubset M n {x} = stdDecompCoord x := by
  simp [decompressSubset]

theorem decompressAll_eq (M n : ℕ) :
    decompressAll M n = decompressSubset M n (univ : Finset (Fin M)) := by
  simp [decompressAll]

/-- Helper: `decompressAll` splits as `decompressSubset (univ.erase x) ∘ stdDecompCoord x`. -/
theorem decompressAll_split_right {M n : ℕ} (x : Fin M) (φ : EuclideanSpace ℂ (CompDB M n)) :
    decompressAll M n φ = decompressSubset M n (univ.erase x) (stdDecompCoord x φ) := by
  classical
  have huniv : (univ : Finset (Fin M)) = univ.erase x ∪ {x} := by
    ext z; by_cases hz : z = x <;> simp [hz]
  conv_lhs =>
    rw [decompressAll, huniv, decompressSubset_union_disjoint (by simp), decompressSubset_singleton]

/-- `decompressAll |⊥, …, ⊥⟩ = N^{-M/2} ∑_H |some ∘ H⟩`, the uniform superposition over all
standard random oracles. -/
@[expose] noncomputable def uniformStdOracleState (M n : ℕ) : EuclideanSpace ℂ (CompDB M n) :=
  WithLp.toLp 2 fun D ↦
    if ∀ x, (D x).isSome then (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) ^ M else 0

theorem decompressSubset_ket_empty {M n : ℕ} (s : Finset (Fin M)) :
    decompressSubset M n s (Cslib.Quantum.ket (emptyDB M n)) =
      WithLp.toLp 2 fun D ↦
        if ∀ x, (D x).isSome ↔ x ∈ s then
          (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) ^ s.card
        else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [decompressSubset_empty]
    ext D
    simp only [LinearIsometryEquiv.coe_refl, id_eq, Cslib.Quantum.ket_apply,
      notMem_empty, iff_false, card_empty, pow_zero]
    have hiff : (D = emptyDB M n) ↔ ∀ x, D x = none := funext_iff
    by_cases h : D = emptyDB M n
    · simp [h, emptyDB]
    · simp [h, mt hiff.mpr h]
  | insert x s hx ih =>
    rw [decompressSubset_insert hx, LinearIsometryEquiv.trans_apply, ih]
    ext D
    rw [stdDecompCoord_apply]
    have hcond : ∀ v : Option (BitStr n),
        (∀ z, (Function.update D x v z).isSome ↔ z ∈ s) ↔
          (v = none ∧ ∀ z, z ≠ x → ((D z).isSome ↔ z ∈ s)) := by
      intro v
      constructor
      · intro h
        refine ⟨?_, fun z hz ↦ by simpa [Function.update_of_ne hz] using h z⟩
        cases hv : v with
        | none => rfl
        | some y =>
          have := (h x).mp (by simp [hv])
          exact absurd this hx
      · rintro ⟨rfl, hrest⟩ z
        by_cases hzx : z = x
        · subst hzx; simp [Function.update_self, hx]
        · simpa [Function.update_of_ne hzx] using hrest z hzx
    have htarget : (∀ z, (D z).isSome ↔ z ∈ insert x s) ↔
        ((D x).isSome ∧ ∀ z, z ≠ x → ((D z).isSome ↔ z ∈ s)) := by
      constructor
      · intro h
        refine ⟨(h x).mpr (mem_insert_self x s), fun z hz ↦ ?_⟩
        simpa [mem_insert, hz] using h z
      · rintro ⟨hx', hrest⟩ z
        by_cases hzx : z = x
        · subst hzx; simp [hx']
        · simpa [mem_insert, hzx] using hrest z hzx
    cases hDx : D x with
    | none =>
      rw [stdDecompEntry_apply_none]
      have hnot : ¬(∀ z, (D z).isSome ↔ z ∈ insert x s) := by rw [htarget, hDx]; simp
      simp only [hnot, ↓reduceIte]
      have hzero : ∀ y : BitStr n,
          (if ∀ z, (Function.update D x (some y) z).isSome ↔ z ∈ s then
            (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) ^ s.card else 0) = 0 := by
        intro y; simp [hcond]
      rw [sum_eq_zero fun y _ ↦ hzero y, mul_zero]
    | some y =>
      rw [stdDecompEntry_apply_some]
      have hzero : ∀ y' : BitStr n,
          (if ∀ z, (Function.update D x (some y') z).isSome ↔ z ∈ s then
            (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) ^ s.card else 0) = 0 := by
        intro y'; simp [hcond]
      simp only [hzero, sum_const_zero, mul_zero, zero_add, sub_zero]
      simp only [hcond none, htarget, hDx, true_and, Option.isSome_some,
        card_insert_of_notMem hx, pow_succ']
      split_ifs <;> ring

theorem decompressAll_ket_empty (M n : ℕ) :
    decompressAll M n (Cslib.Quantum.ket (emptyDB M n)) = uniformStdOracleState M n := by
  rw [decompressAll, decompressSubset_ket_empty]
  ext D
  simp [uniformStdOracleState, card_univ, Fintype.card_fin]

end CslibFrontier.Computability.QueryComplexity.Quantum
