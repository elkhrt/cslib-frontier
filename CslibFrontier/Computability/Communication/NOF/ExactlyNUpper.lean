module

public import CslibFrontier.Computability.Communication.NOF.ExactlyN
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sublogarithmic Deterministic NOF Upper Bound for Exactly-N

This module constructs explicit deterministic three-party number-on-forehead (NOF) protocols for
integer vector exact-sum (`exactTZ`) and for `Exactly-N` (`Cslib.Communication.NOF.exactlyN`),
improving the trivial linear upper bound `N + 1` to `O(√(log N))`.

## Overview

1. **Vector exact-sum (`exactTZProtocol`)**: To decide whether `x + y + z = T` in `ℤ^d` with
   `x, y, z ∈ [m]^d` and `|T_i| ≤ B`, the three players form their respective estimates of the
   weighted vector `x + 2 y + 3 z`:
   - Player 0 computes `v_x = T + y + 2 z`,
   - Player 1 computes `v_y = 2 T - x + z`,
   - Player 2 computes `v_z = 3 T - 2 x - y`.
   The squared Euclidean norms satisfy
   `‖v_x‖₂² + ‖v_z‖₂² - 2 ‖v_y‖₂² = 2 ‖T - x - y - z‖₂²`,
   so `‖v_x‖₂² = ‖v_y‖₂² = ‖v_z‖₂²` if and only if `x + y + z = T`. Player 0 transmits `‖v_x‖₂²`
   in `⌈log₂(d * (B + 3 m)² + 1)⌉` bits and Players 1 and 2 each send 1 bit checking equality.

2. **Base-`m` carry-vector reduction (`exactlyNProtocol`)**: Writing `x, y, z, N ∈ {0, …, N}` in
   base `m ≥ 2` with `n` digits (`N < m^n`), each player infers a carry vector `C ∈ {0, 1, 2}^n`
   from the two visible numbers and `N`. Player 0 sends `C` in `2 n` bits; Players 1 and 2 verify
   agreement with `C` (and `C_{n-1} = 0` to prevent wrap-around overflow `x + y + z = N + m^n`),
   and the players invoke `exactTZProtocol` on the carry-adjusted digit target
   `T'_i = N_i + m C_i - C_{i-1}`.

3. **Parameter optimization (`ecomplexityFun_le_sqrt_log`)**: Choosing
   `m = 2 ^ (⌊√⌈log₂(N + 1)⌉⌋ + 1)` and `n = ⌊⌈log₂(N + 1)⌉ / (⌊√⌈log₂(N + 1)⌉⌋ + 1)⌋ + 1`
   gives the unconditional deterministic NOF communication complexity upper bound
   `Protocol.ecomplexityFun (exactlyN N) ≤ 6 * Nat.sqrt (Nat.clog 2 (N + 1)) + 20`.
-/

namespace Cslib.Communication.NOF.ExactlyN

/-! ### Binary Encoding Helpers -/

/-- Binary encoding of `j : Fin m` into `Nat.clog 2 m` bits (LSB first). -/
@[expose] public def finToBitString (m : ℕ) (j : Fin m) : Cslib.BitString (Nat.clog 2 m) :=
  fun i => j.val.testBit i.val

/-- Decoding a bitstring of length `d` to a natural number in binary (LSB first). -/
@[expose] public def bitStringToNat {d : ℕ} (b : Cslib.BitString d) : ℕ :=
  ∑ i : Fin d, if b i then 2 ^ i.val else 0

private lemma bitStringToNat_finToBitString {m : ℕ} (j : Fin m) :
    bitStringToNat (finToBitString m j) = j.val := by
  have hlt : j.val < 2 ^ Nat.clog 2 m :=
    lt_of_lt_of_le j.isLt (Nat.le_pow_clog (by decide) m)
  suffices ∀ (d n : ℕ), n < 2 ^ d →
      (∑ i : Fin d, if n.testBit i.val then 2 ^ i.val else 0) = n by
    exact this (Nat.clog 2 m) j.val hlt
  intro d
  induction d with
  | zero =>
    intro n hn
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    omega
  | succ d ih =>
    intro n hn
    rw [Fin.sum_univ_succ]
    have hdiv : n / 2 < 2 ^ d := by
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    have htail :
        (∑ i : Fin d, if n.testBit i.succ.val then 2 ^ i.succ.val else 0) =
          2 * (∑ i : Fin d, if (n / 2).testBit i.val then 2 ^ i.val else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.val_succ, Nat.testBit_succ, pow_succ']
      split_ifs <;> ring
    rw [htail, ih (n / 2) hdiv, Fin.val_zero, Nat.testBit_zero, pow_zero]
    by_cases hmod : n % 2 = 1
    · simp [hmod]; omega
    · have h0 : n % 2 = 0 := by omega
      simp [h0]; omega

/-! ### Three-Party Exact-`T` over `ℤ^d` -/

/-- Three-party exact-sum function on `([m]^d)^3`: `true` iff `x + y + z = T` in `ℤ^d`. -/
@[expose] public def exactTZ (d m : ℕ) (T : Fin d → ℤ)
    (v : Fin 3 → (Fin d → Fin m)) : Bool :=
  decide (∀ i : Fin d, (v 0 i : ℤ) + (v 1 i : ℤ) + (v 2 i : ℤ) = T i)

/-- Player 0's estimate `T + y + 2 z` of `x + 2 y + 3 z`. -/
@[expose] public def estVx {d m : ℕ} (T : Fin d → ℤ) (y z : Fin d → Fin m) : Fin d → ℤ :=
  fun i => T i + (y i : ℤ) + 2 * (z i : ℤ)

/-- Player 1's estimate `2 T - x + z` of `x + 2 y + 3 z`. -/
@[expose] public def estVy {d m : ℕ} (T : Fin d → ℤ) (x z : Fin d → Fin m) : Fin d → ℤ :=
  fun i => 2 * T i - (x i : ℤ) + (z i : ℤ)

/-- Player 2's estimate `3 T - 2 x - y` of `x + 2 y + 3 z`. -/
@[expose] public def estVz {d m : ℕ} (T : Fin d → ℤ) (x y : Fin d → Fin m) : Fin d → ℤ :=
  fun i => 3 * T i - 2 * (x i : ℤ) - (y i : ℤ)

/-- Squared Euclidean norm `‖u‖₂²` of an integer vector `u : Fin d → ℤ`. -/
@[expose] public def sqNormNat {d : ℕ} (u : Fin d → ℤ) : ℕ :=
  ∑ i : Fin d, (u i).natAbs ^ 2

private lemma sqNormNat_cast_int {d : ℕ} (u : Fin d → ℤ) :
    (sqNormNat u : ℤ) = ∑ i : Fin d, (u i) ^ 2 := by
  simp only [sqNormNat, Nat.cast_sum, Nat.cast_pow, Int.natAbs_sq]

/-- Equality of the three squared Euclidean norms holds iff `x + y + z = T`. -/
public theorem sqNormNat_eq_iff {d m : ℕ} (T : Fin d → ℤ) (x y z : Fin d → Fin m) :
    (sqNormNat (estVx T y z) = sqNormNat (estVy T x z) ∧
      sqNormNat (estVx T y z) = sqNormNat (estVz T x y)) ↔
      ∀ i : Fin d, (x i : ℤ) + (y i : ℤ) + (z i : ℤ) = T i := by
  constructor
  · rintro ⟨hxy, hxz⟩
    have hZ : (sqNormNat (estVx T y z) : ℤ) + (sqNormNat (estVz T x y) : ℤ) -
        2 * (sqNormNat (estVy T x z) : ℤ) = 0 := by
      have h1 : (sqNormNat (estVx T y z) : ℤ) = (sqNormNat (estVy T x z) : ℤ) :=
        congrArg Nat.cast hxy
      have h2 : (sqNormNat (estVx T y z) : ℤ) = (sqNormNat (estVz T x y) : ℤ) :=
        congrArg Nat.cast hxz
      linarith
    rw [sqNormNat_cast_int, sqNormNat_cast_int, sqNormNat_cast_int] at hZ
    have hsum : ∑ i : Fin d, (T i - (x i : ℤ) - (y i : ℤ) - (z i : ℤ)) ^ 2 = 0 := by
      have hid : (∑ i : Fin d, (estVx T y z i) ^ 2) + (∑ i : Fin d, (estVz T x y i) ^ 2) -
          2 * (∑ i : Fin d, (estVy T x z i) ^ 2) =
          2 * ∑ i : Fin d, (T i - (x i : ℤ) - (y i : ℤ) - (z i : ℤ)) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [estVx, estVy, estVz]
        ring
      linarith
    intro i
    have hterm : (T i - (x i : ℤ) - (y i : ℤ) - (z i : ℤ)) ^ 2 = 0 := by
      have hle : (T i - (x i : ℤ) - (y i : ℤ) - (z i : ℤ)) ^ 2 ≤
          ∑ j : Fin d, (T j - (x j : ℤ) - (y j : ℤ) - (z j : ℤ)) ^ 2 :=
        Finset.single_le_sum
          (f := fun j => (T j - (x j : ℤ) - (y j : ℤ) - (z j : ℤ)) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have hge : 0 ≤ (T i - (x i : ℤ) - (y i : ℤ) - (z i : ℤ)) ^ 2 := sq_nonneg _
      linarith
    have hzero : T i - (x i : ℤ) - (y i : ℤ) - (z i : ℤ) = 0 := sq_eq_zero_iff.mp hterm
    linarith
  · intro h
    have hvxy : estVx T y z = estVy T x z := by
      funext i; have hi := h i; simp only [estVx, estVy]; linarith
    have hvxz : estVx T y z = estVz T x y := by
      funext i; have hi := h i; simp only [estVx, estVz]; linarith
    exact ⟨congrArg sqNormNat hvxy, congrArg sqNormNat hvxz⟩

/-- Upper bound on `sqNormNat (estVx T y z)` when `|T i| ≤ B` for all `i`. -/
public lemma sqNormNat_estVx_lt {d m B : ℕ} {T : Fin d → ℤ} (hT : ∀ i, (T i).natAbs ≤ B)
    (y z : Fin d → Fin m) :
    sqNormNat (estVx T y z) < d * (B + 3 * m) ^ 2 + 1 := by
  have hterm : ∀ i : Fin d, (estVx T y z i).natAbs ≤ B + 3 * m := by
    intro i
    have hTi : (T i).natAbs ≤ B := hT i
    have hyi : (y i).val < m := (y i).isLt
    have hzi : (z i).val < m := (z i).isLt
    have habs : ((estVx T y z i).natAbs : ℤ) ≤ (B + 3 * m : ℕ) := by
      rw [← Int.abs_eq_natAbs]
      have hTiZ : |T i| ≤ (B : ℤ) := by
        rw [Int.abs_eq_natAbs]; exact_mod_cast hTi
      have h1 := abs_le.mp hTiZ
      rw [abs_le]
      simp only [estVx, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      constructor <;> linarith
    exact_mod_cast habs
  have hsum : sqNormNat (estVx T y z) ≤ d * (B + 3 * m) ^ 2 := by
    calc sqNormNat (estVx T y z)
        ≤ ∑ _i : Fin d, (B + 3 * m) ^ 2 :=
          Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left (hterm i) 2
      _ = d * (B + 3 * m) ^ 2 := by simp
  omega

/-- Deterministic 3-party NOF protocol deciding `x + y + z = T` over `([m]^d)^3` using
`⌈log₂(d * (B + 3 m)² + 1)⌉ + 2` bits whenever `|T i| ≤ B`. -/
@[expose] public def exactTZProtocol {d m B : ℕ} (T : Fin d → ℤ) (hT : ∀ i, (T i).natAbs ≤ B) :
    Protocol (fun _ : Fin 3 => Fin d → Fin m) Bool :=
  let M : ℕ := d * (B + 3 * m) ^ 2 + 1
  Protocol.sendBits (0 : Fin 3) (Nat.clog 2 M)
    (fun a =>
      let y := a ⟨1, by decide⟩
      let z := a ⟨2, by decide⟩
      finToBitString M ⟨sqNormNat (estVx T y z), sqNormNat_estVx_lt hT y z⟩)
    (fun msg =>
      let s := bitStringToNat msg
      Protocol.speak (1 : Fin 3)
        (fun a => decide (sqNormNat (estVy T (a ⟨0, by decide⟩) (a ⟨2, by decide⟩)) = s))
        (Protocol.output false)
        (Protocol.speak (2 : Fin 3)
          (fun a => decide (sqNormNat (estVz T (a ⟨0, by decide⟩) (a ⟨1, by decide⟩)) = s))
          (Protocol.output false)
          (Protocol.output true)))

/-- `exactTZProtocol` computes `exactTZ`. -/
public theorem exactTZProtocol_run {d m B : ℕ} (T : Fin d → ℤ) (hT : ∀ i, (T i).natAbs ≤ B)
    (v : Fin 3 → (Fin d → Fin m)) :
    (exactTZProtocol (m := m) T hT).run v = exactTZ d m T v := by
  simp only [exactTZProtocol, Protocol.run_sendBits, Protocol.run_speak, Protocol.run_output,
    bitStringToNat_finToBitString, view]
  apply Bool.eq_iff_iff.mpr
  rw [exactTZ, decide_eq_true_eq, ← sqNormNat_eq_iff T (v 0) (v 1) (v 2)]
  cases h1 : decide (sqNormNat (estVy T (v 0) (v 2)) = sqNormNat (estVx T (v 1) (v 2))) <;>
    cases h2 : decide (sqNormNat (estVz T (v 0) (v 1)) = sqNormNat (estVx T (v 1) (v 2))) <;>
    simp_all [eq_comm]

/-- Depth bound for `exactTZProtocol`: at most `⌈log₂(d * (B + 3 m)² + 1)⌉ + 2` bits. -/
public theorem exactTZProtocol_depth_le {d m B : ℕ} (T : Fin d → ℤ) (hT : ∀ i, (T i).natAbs ≤ B) :
    (exactTZProtocol (m := m) T hT).depth ≤ Nat.clog 2 (d * (B + 3 * m) ^ 2 + 1) + 2 := by
  unfold exactTZProtocol
  refine Protocol.depth_sendBits_le fun _ => ?_
  simp [Protocol.depth]

/-! ### Base-`m` Carry-Vector Protocol for `Exactly-N` -/

/-- The `i`-th base-`m` digit of `a : ℕ` (least significant digit at `i = 0`). -/
@[expose] public def baseDigit (m a i : ℕ) : ℕ :=
  (a / m ^ i) % m

/-- Every base-`m` digit is strictly less than `m` when `0 < m`. -/
public lemma baseDigit_lt {m : ℕ} (hm : 0 < m) (a i : ℕ) : baseDigit m a i < m :=
  Nat.mod_lt _ hm

private lemma baseDigit_sum_eq_mod {m : ℕ} (hm : 0 < m) (a : ℕ) :
    ∀ n : ℕ, ∑ i : Fin n, baseDigit m a i.val * m ^ i.val = a % m ^ n := by
  intro n
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    simp only [baseDigit]
    have hdiv : a % m ^ (n + 1) = a % m ^ n + m ^ n * ((a / m ^ n) % m) := by
      have h1 : a = m ^ n * (a / m ^ n) + a % m ^ n := (Nat.div_add_mod a (m ^ n)).symm
      have h2 : a / m ^ n = m * ((a / m ^ n) / m) + (a / m ^ n) % m :=
        (Nat.div_add_mod (a / m ^ n) m).symm
      have h3 : a = m ^ (n + 1) * ((a / m ^ n) / m) +
          (a % m ^ n + m ^ n * ((a / m ^ n) % m)) := by
        calc a = m ^ n * (m * ((a / m ^ n) / m) + (a / m ^ n) % m) + a % m ^ n := by
              conv_lhs => rw [h1, h2]
          _ = m ^ (n + 1) * ((a / m ^ n) / m) + (a % m ^ n + m ^ n * ((a / m ^ n) % m)) := by
              rw [pow_succ]; ring
      have hlt : a % m ^ n + m ^ n * ((a / m ^ n) % m) < m ^ (n + 1) := by
        have hlt1 : a % m ^ n < m ^ n := Nat.mod_lt _ (pow_pos hm n)
        have hlt2 : (a / m ^ n) % m + 1 ≤ m := Nat.mod_lt _ hm
        calc a % m ^ n + m ^ n * ((a / m ^ n) % m)
            < m ^ n + m ^ n * ((a / m ^ n) % m) := by omega
          _ = m ^ n * ((a / m ^ n) % m + 1) := by ring
          _ ≤ m ^ n * m := Nat.mul_le_mul_left _ hlt2
          _ = m ^ (n + 1) := (pow_succ m n).symm
      conv_lhs => rw [h3]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hdiv, mul_comm (m ^ n)]

private lemma baseDigit_sum_eq {m n a : ℕ} (hm : 0 < m) (ha : a < m ^ n) :
    ∑ i : Fin n, baseDigit m a i.val * m ^ i.val = a := by
  rw [baseDigit_sum_eq_mod hm a n, Nat.mod_eq_of_lt ha]

/-- Single-digit carry inference returning the unique `k ∈ {0, 1, 2}` such that
`t + (k - 1) * m < uv + cprev ≤ t + k * m`. -/
@[expose] public def carryStep (m t uv cprev : ℕ) : Fin 3 :=
  if uv + cprev ≤ t then 0
  else if uv + cprev ≤ t + m then 1
  else 2

/-- Recursive carry vector computed from two visible inputs `u, v` and target `N` in base `m`. -/
@[expose] public def carryVecAux (m N u v : ℕ) : (i : ℕ) → Fin 3
  | 0 => carryStep m (baseDigit m N 0) (baseDigit m u 0 + baseDigit m v 0) 0
  | i + 1 =>
    carryStep m (baseDigit m N (i + 1)) (baseDigit m u (i + 1) + baseDigit m v (i + 1))
      (carryVecAux m N u v i).val

/-- Previous carry entry (`0` at index `0`, `C (i - 1)` otherwise). -/
@[expose] public def prevCarry {n : ℕ} (C : Fin n → Fin 3) (i : Fin n) : ℕ :=
  if h : i.val = 0 then 0 else (C ⟨i.val - 1, by omega⟩).val

/-- Most significant carry entry (`0` when `n = 0`, `C (n - 1)` when `n ≥ 1`). -/
@[expose] public def lastCarry {n : ℕ} (C : Fin n → Fin 3) : ℕ :=
  if h : 0 < n then (C ⟨n - 1, by omega⟩).val else 0

/-- Carry-adjusted digit target `N_i + m * C_i - C_{i-1}` in `ℤ^n`. -/
@[expose] public def adjustedTarget (m n N : ℕ) (C : Fin n → Fin 3) : Fin n → ℤ :=
  fun i => (baseDigit m N i.val : ℤ) + (m : ℤ) * (C i).val - (prevCarry C i : ℤ)

/-- Entrywise bound `|adjustedTarget m n N C i| ≤ 3 * m` when `2 ≤ m`. -/
public lemma adjustedTarget_abs_le {m n N : ℕ} (hm : 2 ≤ m) (C : Fin n → Fin 3) (i : Fin n) :
    (adjustedTarget m n N C i).natAbs ≤ 3 * m := by
  have hT : baseDigit m N i.val < m := baseDigit_lt (by omega) N i.val
  have hCi : (C i).val ≤ 2 := by omega
  have hCp : prevCarry C i ≤ 2 := by
    unfold prevCarry; split_ifs
    · omega
    · have := (C ⟨i.val - 1, by omega⟩).isLt; omega
  have habs : ((adjustedTarget m n N C i).natAbs : ℤ) ≤ (3 * m : ℕ) := by
    rw [← Int.abs_eq_natAbs, abs_le]
    simp only [adjustedTarget, Nat.cast_mul, Nat.cast_ofNat]
    have hCiZ : ((C i).val : ℤ) ≤ 2 := by exact_mod_cast hCi
    have hCpZ : (prevCarry C i : ℤ) ≤ 2 := by exact_mod_cast hCp
    have hmZ : (2 : ℤ) ≤ m := by exact_mod_cast hm
    have hTZ : (baseDigit m N i.val : ℤ) < m := by exact_mod_cast hT
    constructor <;> nlinarith
  exact_mod_cast habs

private def trueCarry (m x y z : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => (baseDigit m x i + baseDigit m y i + baseDigit m z i + trueCarry m x y z i) / m

private lemma trueCarry_eq_div (m x y z : ℕ) (hm : 0 < m) :
    ∀ i : ℕ, trueCarry m x y z i = (x % m ^ i + y % m ^ i + z % m ^ i) / m ^ i := by
  intro i
  induction i with
  | zero => simp [trueCarry, Nat.mod_one]
  | succ i ih =>
    simp only [trueCarry, ih]
    have hsplit : ∀ a : ℕ, a % m ^ (i + 1) = a % m ^ i + m ^ i * baseDigit m a i := by
      intro a
      have h := baseDigit_sum_eq_mod hm a (i + 1)
      rw [Fin.sum_univ_castSucc] at h
      simp only [Fin.val_castSucc, Fin.val_last] at h
      rw [baseDigit_sum_eq_mod hm a i] at h
      linarith
    rw [hsplit x, hsplit y, hsplit z]
    set S := x % m ^ i + y % m ^ i + z % m ^ i
    set D := baseDigit m x i + baseDigit m y i + baseDigit m z i
    have hrew : (x % m ^ i + m ^ i * baseDigit m x i) + (y % m ^ i + m ^ i * baseDigit m y i) +
        (z % m ^ i + m ^ i * baseDigit m z i) = m ^ i * D + S := by ring
    rw [hrew, pow_succ, ← Nat.div_div_eq_div_mul,
      Nat.mul_add_div (pow_pos hm i), Nat.add_comm]

private lemma trueCarry_le_two {m x y z : ℕ} (hm : 0 < m) (i : ℕ) :
    trueCarry m x y z i ≤ 2 := by
  rw [trueCarry_eq_div m x y z hm i]
  have h1 : x % m ^ i < m ^ i := Nat.mod_lt _ (pow_pos hm i)
  have h2 : y % m ^ i < m ^ i := Nat.mod_lt _ (pow_pos hm i)
  have h3 : z % m ^ i < m ^ i := Nat.mod_lt _ (pow_pos hm i)
  have hlt : x % m ^ i + y % m ^ i + z % m ^ i < 3 * m ^ i := by omega
  exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))

private lemma trueCarry_step_eq {m x y z N : ℕ} (hm : 0 < m) (hsum : x + y + z = N) (i : ℕ) :
    baseDigit m x i + baseDigit m y i + baseDigit m z i + trueCarry m x y z i =
      baseDigit m N i + m * trueCarry m x y z (i + 1) := by
  have hmod : (baseDigit m x i + baseDigit m y i + baseDigit m z i + trueCarry m x y z i) % m =
      baseDigit m N i := by
    have h1 := trueCarry_eq_div m x y z hm i
    have hN : N / m ^ i = (x / m ^ i) + (y / m ^ i) + (z / m ^ i) + trueCarry m x y z i := by
      have hx := (Nat.div_add_mod x (m ^ i)).symm
      have hy := (Nat.div_add_mod y (m ^ i)).symm
      have hz := (Nat.div_add_mod z (m ^ i)).symm
      have htot : N = m ^ i * (x / m ^ i + y / m ^ i + z / m ^ i) +
          (x % m ^ i + y % m ^ i + z % m ^ i) := by
        linarith
      rw [htot, Nat.mul_add_div (pow_pos hm i), h1]
    simp only [baseDigit, hN]
    have hcong : (x / m ^ i + y / m ^ i + z / m ^ i + trueCarry m x y z i) % m =
        ((x / m ^ i) % m + (y / m ^ i) % m + (z / m ^ i) % m + trueCarry m x y z i) % m := by
      simp [Nat.add_mod]
    exact hcong.symm
  have hdiv : (baseDigit m x i + baseDigit m y i + baseDigit m z i + trueCarry m x y z i) / m =
      trueCarry m x y z (i + 1) := rfl
  have hdm := Nat.div_add_mod
    (baseDigit m x i + baseDigit m y i + baseDigit m z i + trueCarry m x y z i) m
  rw [hdiv, hmod] at hdm
  omega

private lemma carryVecAux_eq_trueCarry {m x y z N : ℕ} (hm : 0 < m) (hsum : x + y + z = N) :
    ∀ i : ℕ, (carryVecAux m N y z i).val = trueCarry m x y z (i + 1) := by
  intro i
  induction i with
  | zero =>
    have hstep := trueCarry_step_eq hm hsum 0
    have htc0 : trueCarry m x y z 0 = 0 := rfl
    rw [htc0, add_zero] at hstep
    have hx : baseDigit m x 0 < m := baseDigit_lt hm x 0
    have hc : trueCarry m x y z 1 ≤ 2 := trueCarry_le_two hm 1
    simp only [carryVecAux, carryStep]
    rcases (by omega : trueCarry m x y z 1 = 0 ∨ trueCarry m x y z 1 = 1 ∨
        trueCarry m x y z 1 = 2) with h | h | h
    · rw [h] at hstep ⊢; split_ifs <;> simp <;> omega
    · rw [h] at hstep ⊢; split_ifs <;> simp <;> omega
    · rw [h] at hstep ⊢; split_ifs <;> simp <;> omega
  | succ i ih =>
    have hstep := trueCarry_step_eq hm hsum (i + 1)
    have hx : baseDigit m x (i + 1) < m := baseDigit_lt hm x (i + 1)
    have hc : trueCarry m x y z (i + 2) ≤ 2 := trueCarry_le_two hm (i + 2)
    simp only [carryVecAux, ih, carryStep]
    rcases (by omega : trueCarry m x y z (i + 2) = 0 ∨ trueCarry m x y z (i + 2) = 1 ∨
        trueCarry m x y z (i + 2) = 2) with h | h | h
    · rw [h] at hstep ⊢; split_ifs <;> simp <;> omega
    · rw [h] at hstep ⊢; split_ifs <;> simp <;> omega
    · rw [h] at hstep ⊢; split_ifs <;> simp <;> omega

private lemma sum_eq_of_adjustedTarget {m n N x y z : ℕ} (hm : 0 < m)
    (hN : N < m ^ n) (hx : x < m ^ n) (hy : y < m ^ n) (hz : z < m ^ n)
    (C : Fin n → Fin 3) (hlast : lastCarry C = 0)
    (hdig : ∀ i : Fin n,
      (baseDigit m x i.val : ℤ) + (baseDigit m y i.val : ℤ) + (baseDigit m z i.val : ℤ) =
        adjustedTarget m n N C i) :
    x + y + z = N := by
  have htel : ∀ k : ℕ, (hk : k ≤ n) →
      ∑ i : Fin k, ((m : ℤ) * (C ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).val -
          (prevCarry C ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : ℤ)) * (m : ℤ) ^ i.val =
        if h0 : k = 0 then 0 else ((C ⟨k - 1, by omega⟩).val : ℤ) * (m : ℤ) ^ k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      by_cases hk0 : k = 0
      · subst hk0
        simp [prevCarry]; ring
      · simp only [hk0, ↓reduceDIte]
        have hp : prevCarry C ⟨k, hk⟩ = (C ⟨k - 1, by omega⟩).val := by
          simp [prevCarry, hk0]
        rw [hp, pow_succ]
        ring
  have hsumZ : (x : ℤ) + (y : ℤ) + (z : ℤ) = (N : ℤ) := by
    have hxZ : (x : ℤ) = ∑ i : Fin n, (baseDigit m x i.val : ℤ) * (m : ℤ) ^ i.val := by
      exact_mod_cast (baseDigit_sum_eq hm hx).symm
    have hyZ : (y : ℤ) = ∑ i : Fin n, (baseDigit m y i.val : ℤ) * (m : ℤ) ^ i.val := by
      exact_mod_cast (baseDigit_sum_eq hm hy).symm
    have hzZ : (z : ℤ) = ∑ i : Fin n, (baseDigit m z i.val : ℤ) * (m : ℤ) ^ i.val := by
      exact_mod_cast (baseDigit_sum_eq hm hz).symm
    have hNZ : (N : ℤ) = ∑ i : Fin n, (baseDigit m N i.val : ℤ) * (m : ℤ) ^ i.val := by
      exact_mod_cast (baseDigit_sum_eq hm hN).symm
    rw [hxZ, hyZ, hzZ, hNZ, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hcomb :
        ∑ i : Fin n, ((baseDigit m x i.val : ℤ) * (m : ℤ) ^ i.val +
            (baseDigit m y i.val : ℤ) * (m : ℤ) ^ i.val +
            (baseDigit m z i.val : ℤ) * (m : ℤ) ^ i.val) =
        (∑ i : Fin n, (baseDigit m N i.val : ℤ) * (m : ℤ) ^ i.val) +
          ∑ i : Fin n, ((m : ℤ) * (C i).val - (prevCarry C i : ℤ)) * (m : ℤ) ^ i.val := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := hdig i
      simp only [adjustedTarget] at hi
      linear_combination hi * (m : ℤ) ^ i.val
    rw [hcomb]
    have ht := htel n le_rfl
    have ht' : ∑ i : Fin n, ((m : ℤ) * (C i).val - (prevCarry C i : ℤ)) * (m : ℤ) ^ i.val = 0 := by
      rw [ht]
      by_cases hn0 : n = 0
      · simp [hn0]
      · simp only [hn0, ↓reduceDIte]
        have hpos : 0 < n := Nat.pos_of_ne_zero hn0
        have hl : (C ⟨n - 1, by omega⟩).val = 0 := by simpa [lastCarry, hpos] using hlast
        simp [hl]
    rw [ht', add_zero]
  exact_mod_cast hsumZ

/-- Encode a carry vector `C : Fin n → Fin 3` into a bitstring of length `2 * n`. -/
@[expose] public def encodeCarryVec {n : ℕ} (C : Fin n → Fin 3) : Cslib.BitString (2 * n) :=
  fun k =>
    let idx : Fin n := ⟨k.val / 2, by omega⟩
    if k.val % 2 = 0 then (C idx).val.testBit 0 else (C idx).val.testBit 1

/-- Decode a bitstring of length `2 * n` back to a carry vector `Fin n → Fin 3`. -/
@[expose] public def decodeCarryVec {n : ℕ} (b : Cslib.BitString (2 * n)) : Fin n → Fin 3 :=
  fun i =>
    let b0 : ℕ := if b ⟨2 * i.val, by omega⟩ then 1 else 0
    let b1 : ℕ := if b ⟨2 * i.val + 1, by omega⟩ then 2 else 0
    if h : b0 + b1 < 3 then ⟨b0 + b1, h⟩ else 0

private lemma decodeCarryVec_encodeCarryVec {n : ℕ} (C : Fin n → Fin 3) :
    decodeCarryVec (encodeCarryVec C) = C := by
  funext i
  ext
  simp only [decodeCarryVec, encodeCarryVec]
  have h0 : (2 * i.val) / 2 = i.val := by omega
  have h1 : (2 * i.val + 1) / 2 = i.val := by omega
  have hm0 : (2 * i.val) % 2 = 0 := by omega
  have hm1 : (2 * i.val + 1) % 2 ≠ 0 := by omega
  have hidx0 : (⟨(2 * i.val) / 2, by omega⟩ : Fin n) = i := Fin.ext h0
  have hidx1 : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin n) = i := Fin.ext h1
  simp only [hm0, ↓reduceIte, hm1, hidx0, hidx1]
  have h3 : ∀ c : Fin 3,
      ((if h : ((if c.val.testBit 0 then 1 else 0) +
          (if c.val.testBit 1 then 2 else 0)) < 3
        then (⟨(if c.val.testBit 0 then 1 else 0) +
          (if c.val.testBit 1 then 2 else 0), h⟩ : Fin 3)
        else 0) : Fin 3).val = c.val := by
    intro c; fin_cases c <;> decide
  exact h3 (C i)

/-- Pull back a digit-vector protocol along the base-`m` expansion map
`Fin (N + 1) → (Fin n → Fin m)`. -/
@[expose] public def liftDigitProtocol {m n N : ℕ} (hm : 0 < m) :
    Protocol (fun _ : Fin 3 => Fin n → Fin m) Bool →
      Protocol (fun _ : Fin 3 => Fin (N + 1)) Bool
  | .output z => .output z
  | .speak i bit p₀ p₁ =>
    .speak i
      (fun v => bit (fun j k => ⟨baseDigit m (v j).val k.val, baseDigit_lt hm _ _⟩))
      (liftDigitProtocol hm p₀) (liftDigitProtocol hm p₁)

private lemma run_liftDigitProtocol {m n N : ℕ} (hm : 0 < m)
    (p : Protocol (fun _ : Fin 3 => Fin n → Fin m) Bool)
    (v : Fin 3 → Fin (N + 1)) :
    (liftDigitProtocol (N := N) hm p).run v =
      p.run (fun i k => ⟨baseDigit m (v i).val k.val, baseDigit_lt hm _ _⟩) := by
  induction p with
  | output z => rfl
  | speak i bit p₀ p₁ ih₀ ih₁ =>
    simp only [liftDigitProtocol, Protocol.run_speak]
    have hview : (fun j : {j : Fin 3 // j ≠ i} =>
        fun k : Fin n => (⟨baseDigit m (view i v j).val k.val, baseDigit_lt hm _ _⟩ : Fin m)) =
        view i (fun r k => ⟨baseDigit m (v r).val k.val, baseDigit_lt hm _ _⟩) := rfl
    rw [hview]
    cases bit (view i (fun r k => ⟨baseDigit m (v r).val k.val, baseDigit_lt hm _ _⟩))
    · exact ih₀
    · exact ih₁

private lemma depth_liftDigitProtocol {m n N : ℕ} (hm : 0 < m)
    (p : Protocol (fun _ : Fin 3 => Fin n → Fin m) Bool) :
    (liftDigitProtocol (N := N) hm p).depth = p.depth := by
  induction p with
  | output z => rfl
  | speak i bit p₀ p₁ ih₀ ih₁ =>
    simp only [liftDigitProtocol, Protocol.depth_speak, ih₀, ih₁]

/-- Deterministic 3-party NOF protocol for `exactlyN N` using base `m ≥ 2` and `n` digits
(`N < m ^ n`). -/
@[expose] public def exactlyNProtocol {m n N : ℕ} (hm : 2 ≤ m) :
    Protocol (fun _ : Fin 3 => Fin (N + 1)) Bool :=
  Protocol.sendBits (0 : Fin 3) (2 * n)
    (fun a =>
      let y := (a ⟨1, by decide⟩).val
      let z := (a ⟨2, by decide⟩).val
      encodeCarryVec (fun i : Fin n => carryVecAux m N y z i.val))
    (fun msg =>
      let C := decodeCarryVec msg
      Protocol.speak (1 : Fin 3)
        (fun a =>
          let x := (a ⟨0, by decide⟩).val
          let z := (a ⟨2, by decide⟩).val
          decide ((fun i : Fin n => carryVecAux m N x z i.val) = C ∧ lastCarry C = 0))
        (Protocol.output false)
        (Protocol.speak (2 : Fin 3)
          (fun a =>
            let x := (a ⟨0, by decide⟩).val
            let y := (a ⟨1, by decide⟩).val
            decide ((fun i : Fin n => carryVecAux m N x y i.val) = C))
          (Protocol.output false)
          (liftDigitProtocol (by omega : 0 < m)
            (exactTZProtocol (m := m) (B := 3 * m) (adjustedTarget m n N C)
              (adjustedTarget_abs_le hm C)))))

/-- For every base `m ≥ 2` and digit count `n` with `N < m ^ n`, `exactlyNProtocol` computes
`exactlyN N`. -/
public theorem exactlyNProtocol_run {m n N : ℕ} (hm : 2 ≤ m) (hN : N < m ^ n)
    (v : Fin 3 → Fin (N + 1)) :
    (exactlyNProtocol (N := N) (n := n) hm).run v = exactlyN N v := by
  have hmpos : 0 < m := by omega
  have hv0 : (v 0).val < m ^ n := lt_of_le_of_lt (Nat.le_of_lt_succ (v 0).isLt) hN
  have hv1 : (v 1).val < m ^ n := lt_of_le_of_lt (Nat.le_of_lt_succ (v 1).isLt) hN
  have hv2 : (v 2).val < m ^ n := lt_of_le_of_lt (Nat.le_of_lt_succ (v 2).isLt) hN
  let Cx : Fin n → Fin 3 := fun i => carryVecAux m N (v 1).val (v 2).val i.val
  let Cy : Fin n → Fin 3 := fun i => carryVecAux m N (v 0).val (v 2).val i.val
  let Cz : Fin n → Fin 3 := fun i => carryVecAux m N (v 0).val (v 1).val i.val
  simp only [exactlyNProtocol, Protocol.run_sendBits, Protocol.run_speak, Protocol.run_output,
    decodeCarryVec_encodeCarryVec, view]
  apply Bool.eq_iff_iff.mpr
  rw [exactlyN_eq_true_iff]
  change (bif decide (Cy = Cx ∧ lastCarry Cx = 0) then
      bif decide (Cz = Cx) then
        (liftDigitProtocol (N := N) hmpos
          (exactTZProtocol (m := m) (B := 3 * m) (adjustedTarget m n N Cx)
            (adjustedTarget_abs_le hm Cx))).run v
      else false
    else false) = true ↔ (v 0).val + (v 1).val + (v 2).val = N
  rw [run_liftDigitProtocol, exactTZProtocol_run, exactTZ]
  constructor
  · intro hrun
    by_cases h1 : Cy = Cx ∧ lastCarry Cx = 0
    · simp only [h1.1, h1.2, and_self, decide_true, Bool.cond_true] at hrun
      by_cases h2 : Cz = Cx
      · simp only [h2, decide_true, Bool.cond_true, decide_eq_true_eq] at hrun
        exact sum_eq_of_adjustedTarget hmpos hN hv0 hv1 hv2 Cx h1.2 hrun
      · simp [h2] at hrun
    · simp [h1] at hrun
  · intro hsum
    have hCx : ∀ i : Fin n, (Cx i).val = trueCarry m (v 0).val (v 1).val (v 2).val (i.val + 1) :=
      fun i => carryVecAux_eq_trueCarry hmpos hsum i.val
    have hCy : ∀ i : Fin n, (Cy i).val = trueCarry m (v 0).val (v 1).val (v 2).val (i.val + 1) := by
      intro i
      have hsum' : (v 1).val + (v 0).val + (v 2).val = N := by omega
      have h := carryVecAux_eq_trueCarry hmpos hsum' i.val
      have htc : trueCarry m (v 1).val (v 0).val (v 2).val (i.val + 1) =
          trueCarry m (v 0).val (v 1).val (v 2).val (i.val + 1) := by
        rw [trueCarry_eq_div _ _ _ _ hmpos, trueCarry_eq_div _ _ _ _ hmpos]
        congr 1; omega
      exact h.trans htc
    have hCz : ∀ i : Fin n, (Cz i).val = trueCarry m (v 0).val (v 1).val (v 2).val (i.val + 1) := by
      intro i
      have hsum' : (v 2).val + (v 0).val + (v 1).val = N := by omega
      have h := carryVecAux_eq_trueCarry hmpos hsum' i.val
      have htc : trueCarry m (v 2).val (v 0).val (v 1).val (i.val + 1) =
          trueCarry m (v 0).val (v 1).val (v 2).val (i.val + 1) := by
        rw [trueCarry_eq_div _ _ _ _ hmpos, trueCarry_eq_div _ _ _ _ hmpos]
        congr 1; omega
      exact h.trans htc
    have hCyCx : Cy = Cx := funext fun i => Fin.ext ((hCy i).trans (hCx i).symm)
    have hCzCx : Cz = Cx := funext fun i => Fin.ext ((hCz i).trans (hCx i).symm)
    have hlast : lastCarry Cx = 0 := by
      unfold lastCarry
      split_ifs with hn0
      · rw [hCx ⟨n - 1, by omega⟩]
        have hidx : n - 1 + 1 = n := by omega
        rw [hidx, trueCarry_eq_div _ _ _ _ hmpos, Nat.mod_eq_of_lt hv0, Nat.mod_eq_of_lt hv1,
          Nat.mod_eq_of_lt hv2, hsum]
        exact Nat.div_eq_of_lt hN
      · rfl
    simp only [hCyCx, hCzCx, hlast, and_self, decide_true, Bool.cond_true, decide_eq_true_eq]
    intro i
    have hstep := trueCarry_step_eq hmpos hsum i.val
    have hprev : prevCarry Cx i = trueCarry m (v 0).val (v 1).val (v 2).val i.val := by
      unfold prevCarry
      split_ifs with hi0
      · rw [hi0]; rfl
      · rw [hCx ⟨i.val - 1, by omega⟩]
        have : i.val - 1 + 1 = i.val := by omega
        rw [this]
    have hcur : (Cx i).val = trueCarry m (v 0).val (v 1).val (v 2).val (i.val + 1) := hCx i
    simp only [adjustedTarget]
    have hstepZ : (baseDigit m (v 0).val i.val : ℤ) + (baseDigit m (v 1).val i.val : ℤ) +
        (baseDigit m (v 2).val i.val : ℤ) + (prevCarry Cx i : ℤ) =
        (baseDigit m N i.val : ℤ) + (m : ℤ) * ((Cx i).val : ℤ) := by
      rw [hprev, hcur]
      exact_mod_cast hstep
    linarith

/-- Depth bound for `exactlyNProtocol`: at most `2 * n + ⌈log₂(36 * n * m² + 1)⌉ + 4` bits. -/
public theorem exactlyNProtocol_depth_le {m n N : ℕ} (hm : 2 ≤ m) :
    (exactlyNProtocol (N := N) (n := n) hm).depth ≤
      2 * n + Nat.clog 2 (36 * n * m ^ 2 + 1) + 4 := by
  unfold exactlyNProtocol
  rw [Nat.add_assoc]
  refine Protocol.depth_sendBits_le fun msg => ?_
  simp only [Protocol.depth_speak, Protocol.depth_output, max_eq_right (Nat.zero_le _),
    depth_liftDigitProtocol]
  have htz := exactTZProtocol_depth_le (m := m) (B := 3 * m)
    (adjustedTarget m n N (decodeCarryVec msg)) (adjustedTarget_abs_le hm (decodeCarryVec msg))
  have hmul : n * (3 * m + 3 * m) ^ 2 + 1 = 36 * n * m ^ 2 + 1 := by ring
  rw [hmul] at htz
  omega

/-- Sublogarithmic upper bound on the deterministic 3-party NOF communication complexity of
`Exactly-N`: `Protocol.ecomplexityFun (exactlyN N) ≤ 6 * √(⌈log₂(N + 1)⌉) + 20`. -/
public theorem ecomplexityFun_le_sqrt_log (N : ℕ) :
    Protocol.ecomplexityFun (exactlyN N) ≤ (6 * Nat.sqrt (Nat.clog 2 (N + 1)) + 20 : ℕ) := by
  set L : ℕ := Nat.clog 2 (N + 1)
  set r : ℕ := Nat.sqrt L
  set s : ℕ := r + 1
  set m : ℕ := 2 ^ s
  set n : ℕ := L / s + 1
  have hm : 2 ≤ m := by
    have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
    simpa [m] using this
  have hN : N < m ^ n := by
    have hL : N + 1 ≤ 2 ^ L := Nat.le_pow_clog (by decide) (N + 1)
    have hLs : L ≤ s * n := by
      have hdm := Nat.div_add_mod L s
      have hlt : L % s < s := Nat.mod_lt L (by omega)
      have hsn : s * n = s * (L / s) + s := by dsimp only [n]; ring
      omega
    have hpow : 2 ^ L ≤ m ^ n := by
      calc 2 ^ L ≤ 2 ^ (s * n) := Nat.pow_le_pow_right (by decide) hLs
        _ = (2 ^ s) ^ n := Nat.pow_mul 2 s n
    omega
  have hn_le : n ≤ s + 1 := by
    have hsq : L < s * s := Nat.lt_succ_sqrt L
    have hdiv : L / s ≤ s := by
      have := Nat.div_lt_of_lt_mul hsq
      omega
    omega
  have hclog_le : Nat.clog 2 (36 * n * m ^ 2 + 1) ≤ 2 * s + 2 * r + 10 := by
    refine Nat.clog_le_of_le_pow ?_
    have h36 : 36 * n + 1 ≤ 2 ^ (2 * r + 10) := by
      have h2r : r + 2 ≤ 2 ^ (2 * r + 2) := by
        have h1 : r + 2 ≤ 2 * r + 2 := by omega
        exact h1.trans (Nat.lt_two_pow_self.le)
      have hn2 : n ≤ r + 2 := by omega
      calc 36 * n + 1 ≤ 36 * (r + 2) + 1 := by omega
        _ ≤ 64 * (r + 2) := by omega
        _ ≤ 64 * 2 ^ (2 * r + 2) := Nat.mul_le_mul_left 64 h2r
        _ = 2 ^ (2 * r + 8) := by rw [show (64 : ℕ) = 2 ^ 6 by decide, ← pow_add]; ring_nf
        _ ≤ 2 ^ (2 * r + 10) := Nat.pow_le_pow_right (by decide) (by omega)
    have hm2 : m ^ 2 = 2 ^ (2 * s) := by
      calc m ^ 2 = (2 ^ s) ^ 2 := rfl
        _ = 2 ^ (s * 2) := (Nat.pow_mul 2 s 2).symm
        _ = 2 ^ (2 * s) := by ring_nf
    calc 36 * n * m ^ 2 + 1
        ≤ (36 * n + 1) * m ^ 2 := by
          have : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (by omega)
          nlinarith
      _ ≤ 2 ^ (2 * r + 10) * 2 ^ (2 * s) := by rw [hm2]; exact Nat.mul_le_mul_right _ h36
      _ = 2 ^ (2 * s + 2 * r + 10) := by rw [← pow_add]; ring_nf
  have hdepth : (exactlyNProtocol (N := N) (n := n) hm).depth ≤ 6 * r + 20 := by
    have hd := exactlyNProtocol_depth_le (N := N) (n := n) hm
    omega
  rw [Protocol.ecomplexityFun_le_iff]
  exact ⟨exactlyNProtocol (N := N) (n := n) hm, funext (exactlyNProtocol_run hm hN), hdepth⟩

end Cslib.Communication.NOF.ExactlyN
