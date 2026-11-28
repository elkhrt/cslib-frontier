module

public import CslibFrontier.Computability.Circuit.Boolean.Oracle
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import Mathlib.Order.Filter.AtTopBot.Basic
import Cslib.Computability.Circuit.Boolean.Lupanov
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Asymptotic, Infinitely-Often, and Relativized Boolean Circuit Size Classes

Defines asymptotic (`EventuallySIZE`, `BigOSIZE`) and infinitely-often (`IoSIZE`, `IoBigOSIZE`)
Boolean circuit size classes, wire-weighted relativized oracle-circuit size classes
(`SIZEOracle`, `EventuallySIZEOracle`, `IoSIZEOracle`), and the Range Avoidance non-image
predicates (`IsNonImage`, `IsOracleNonImage`) on top of `Cslib.Circuits.Boolean`.

## Main definitions

* `EventuallySIZE`, `IoSIZE`, `BigOSIZE`, `IoBigOSIZE`: asymptotic and infinitely-often Boolean
  circuit size classes over the De Morgan basis.
* `oracleGateCost`, `oracleCircuitSize`, `SIZEOracle`, `EventuallySIZEOracle`, `IoSIZEOracle`:
  wire-weighted oracle-circuit cost and relativized circuit size classes.
* `IsNonImage`, `IsOracleNonImage`: non-image predicates for multi-output De Morgan and oracle
  circuits.

## Main results

* `SIZE_subset_eventuallySIZE`, `eventuallySIZE_subset_ioSIZE`, `eventuallySIZE_mono`,
  `ioSIZE_mono`: basic inclusions and monotonicity.
* `mem_bigOSIZE_two_pow_div`, `mem_ioBigOSIZE_two_pow_div`: consequence of Lupanov's upper bound
  showing every language lies in `O(2 ^ n / n)` circuit size.
* `oracleCircuitSize_mapOp_toOracle`, `size_le_oracleCircuitSize`,
  `fanInAtMost_oracleCircuitSize`: structural properties of wire-weighted oracle-circuit size.
* `SIZEOracle_empty_eq_SIZE`, `ioSIZEOracle_empty_eq_ioSIZE`: equivalence between empty-oracle
  and plain De Morgan circuit size classes.
* `exists_not_mem_range_of_lt`, `exists_isNonImage`, `exists_isOracleNonImage`: pigeonhole
  totality of non-images for expanding circuits.
-/

public section

namespace CslibFrontier.Computability.Circuit.Boolean

open Cslib.Circuits Cslib.Circuits.Boolean Filter

/-! ### Asymptotic and Infinitely-Often Circuit Size Classes -/

/-- Languages computable by De Morgan circuits of size at most `s n` for all sufficiently large
input lengths `n`. -/
@[expose] def EventuallySIZE (s : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∀ᶠ n in atTop, complexity interpretation (single (L.slice n)) ≤ s n}

/-- Languages computable by De Morgan circuits of size at most `s n` for infinitely many input
lengths `n` (`i.o.-SIZE[s(n)]`). -/
@[expose] def IoSIZE (s : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∃ᶠ n in atTop, complexity interpretation (single (L.slice n)) ≤ s n}

/-- Languages computable by De Morgan circuits of size `O(s n)` for all sufficiently large `n`. -/
@[expose] def BigOSIZE (s : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∃ c : ℕ, ∀ᶠ n in atTop, complexity interpretation (single (L.slice n)) ≤ c * s n + c}

/-- Languages computable by De Morgan circuits of size `O(s n)` for infinitely many `n`. -/
@[expose] def IoBigOSIZE (s : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∃ c : ℕ, ∃ᶠ n in atTop, complexity interpretation (single (L.slice n)) ≤ c * s n + c}

/-- Every language in `Cslib.Circuits.Boolean.SIZE s` lies in `EventuallySIZE s`. -/
theorem SIZE_subset_eventuallySIZE (s : ℕ → ℕ) : SIZE s ⊆ EventuallySIZE s :=
  fun _ hL => Eventually.of_forall hL

/-- Every language in `EventuallySIZE s` lies in `IoSIZE s`. -/
theorem eventuallySIZE_subset_ioSIZE (s : ℕ → ℕ) : EventuallySIZE s ⊆ IoSIZE s :=
  fun _ hL => hL.frequently

/-- `EventuallySIZE` is monotone in the size bound. -/
theorem eventuallySIZE_mono {s₁ s₂ : ℕ → ℕ} (h : ∀ n, s₁ n ≤ s₂ n) :
    EventuallySIZE s₁ ⊆ EventuallySIZE s₂ :=
  fun _ hL => hL.mono fun n hn => hn.trans (h n)

/-- `IoSIZE` is monotone in the size bound. -/
theorem ioSIZE_mono {s₁ s₂ : ℕ → ℕ} (h : ∀ n, s₁ n ≤ s₂ n) :
    IoSIZE s₁ ⊆ IoSIZE s₂ :=
  fun _ hL => hL.mono fun n hn => hn.trans (h n)

/-- By Lupanov's upper bound, every Boolean language is computable by De Morgan circuits of size
at most `2 * (2 ^ n / n) + 2` for all sufficiently large `n`. -/
theorem mem_bigOSIZE_two_pow_div (L : Language Bool) :
    L ∈ BigOSIZE (fun n => 2 ^ n / n) := by
  obtain ⟨m, hm⟩ := Lupanov.complexity_le (1 / 2) (by positivity)
  refine ⟨2, eventually_atTop.mpr ⟨max m 2, fun n hn => ?_⟩⟩
  have hm' : m ≤ n := le_of_max_le_left hn
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcomp : (complexity interpretation (single (L.slice n)) : ℝ) ≤
      (1 + 1 / 2 : ℝ) * (2 : ℝ) ^ n / (n : ℝ) := hm n hm' (L.slice n)
  have hdiv : (2 : ℝ) ^ n / (n : ℝ) ≤ (2 ^ n / n : ℕ) + 1 := by
    have hmod : 2 ^ n < n * (2 ^ n / n + 1) := by
      have := Nat.lt_mul_div_succ (2 ^ n) (by omega : 0 < n)
      linarith
    have hmodR : ((2 : ℝ) ^ n) < (n : ℝ) * (((2 ^ n / n : ℕ) : ℝ) + 1) := by
      exact_mod_cast hmod
    exact ((div_lt_iff₀ hn0).mpr (by linarith)).le
  have hmul : (1 + 1 / 2 : ℝ) * (2 : ℝ) ^ n / (n : ℝ) =
      (3 / 2 : ℝ) * ((2 : ℝ) ^ n / (n : ℝ)) := by ring
  have hbound : (complexity interpretation (single (L.slice n)) : ℝ) ≤
      (2 * (2 ^ n / n) + 2 : ℕ) := by
    push_cast
    linarith [hcomp, hdiv, hmul]
  exact_mod_cast hbound

/-- Consequence of Lupanov's upper bound: every Boolean language lies in
`IoBigOSIZE (fun n => 2 ^ n / n)`. -/
theorem mem_ioBigOSIZE_two_pow_div (L : Language Bool) :
    L ∈ IoBigOSIZE (fun n => 2 ^ n / n) := by
  obtain ⟨c, hc⟩ := mem_bigOSIZE_two_pow_div L
  exact ⟨c, hc.frequently⟩

/-! ### Wire-Weighted Relativized Oracle Circuit Size Classes -/

/-- Wire-weighted gate cost for oracle circuits: each De Morgan gate costs `1`, and each arity-`q`
oracle gate costs `max 1 q`. -/
@[expose] def oracleGateCost : OracleOp → ℕ
  | .base _ => 1
  | .query q => max 1 q

/-- Wire-weighted size of an oracle circuit over `Cslib.Circuits.Boolean.oracleSignature`. -/
@[expose] def oracleCircuitSize {n m : ℕ} (C : Cslib.Circuits.Circuit oracleSignature n m) : ℕ :=
  C.program.cost oracleGateCost

/-- `oracleCircuitSize` of a plain De Morgan circuit embedded via `toOracle` equals its De Morgan
gate count `C.size`. -/
@[simp] theorem oracleCircuitSize_mapOp_toOracle {n m : ℕ}
    (C : Cslib.Circuits.Circuit signature n m) :
    oracleCircuitSize (C.mapOp toOracle) = C.size := by
  change (C.program.mapOp toOracle).cost oracleGateCost = C.size
  rw [Program.cost_mapOp]
  have h1 : oracleGateCost ∘ ⇑toOracle = fun _ => 1 := funext fun _ => rfl
  rw [h1, Program.cost_const, Nat.one_mul]

/-- The gate count of an oracle circuit is at most its wire-weighted size. -/
theorem size_le_oracleCircuitSize {n m : ℕ}
    (C : Cslib.Circuits.Circuit oracleSignature n m) :
    C.size ≤ oracleCircuitSize C := by
  rw [oracleCircuitSize, Program.cost_eq_sum]
  calc C.size = ∑ _k : Fin C.size, 1 := by simp
    _ ≤ ∑ k : Fin C.size, oracleGateCost (C.program.lines k).op := by
      refine Finset.sum_le_sum fun k _ => ?_
      cases (C.program.lines k).op with
      | base _ => exact le_rfl
      | query q => exact le_max_left 1 q

/-- Every gate in an oracle circuit has fan-in at most `max 2 (oracleCircuitSize C)`. -/
theorem fanInAtMost_oracleCircuitSize {n m : ℕ}
    (C : Cslib.Circuits.Circuit oracleSignature n m) :
    C.FanInAtMost (max 2 (oracleCircuitSize C)) := by
  rw [Cslib.Circuits.Circuit.FanInAtMost, Program.fanInAtMost_iff]
  intro k
  have hle : oracleGateCost (C.program.lines k).op ≤ oracleCircuitSize C := by
    rw [oracleCircuitSize, Program.cost_eq_sum]
    exact Finset.single_le_sum (f := fun j : Fin C.size => oracleGateCost (C.program.lines j).op)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  cases hop : (C.program.lines k).op with
  | base op =>
    have har : oracleSignature.Arity (.base op) ≤ 2 := by
      cases op <;> simp [OracleOp.arity]
    exact har.trans (le_max_left _ _)
  | query q =>
    rw [hop] at hle
    exact (le_max_right 1 q).trans (hle.trans (le_max_right _ _))

/-- Relativized exact circuit size class `SIZE^A[s(n)]`. -/
@[expose] def SIZEOracle (A : Language Bool) (s : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∀ n, ∃ C : Cslib.Circuits.Circuit oracleSignature n 1,
    oracleCircuitSize C ≤ s n ∧ C.Computes (oracleInterpretation A) (single (L.slice n))}

/-- Relativized asymptotic circuit size class. -/
@[expose] def EventuallySIZEOracle (A : Language Bool) (s : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∀ᶠ n in atTop, ∃ C : Cslib.Circuits.Circuit oracleSignature n 1,
    oracleCircuitSize C ≤ s n ∧ C.Computes (oracleInterpretation A) (single (L.slice n))}

/-- Relativized infinitely-often circuit size class `i.o.-SIZE^A[s(n)]`. -/
@[expose] def IoSIZEOracle (A : Language Bool) (s : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∃ᶠ n in atTop, ∃ C : Cslib.Circuits.Circuit oracleSignature n 1,
    oracleCircuitSize C ≤ s n ∧ C.Computes (oracleInterpretation A) (single (L.slice n))}

/-- `SIZEOracle A` is monotone in the size bound. -/
theorem sizeOracle_mono (A : Language Bool) {s₁ s₂ : ℕ → ℕ} (h : ∀ n, s₁ n ≤ s₂ n) :
    SIZEOracle A s₁ ⊆ SIZEOracle A s₂ :=
  fun _ hL n => let ⟨C, hs, hC⟩ := hL n; ⟨C, hs.trans (h n), hC⟩

/-- `IoSIZEOracle A` is monotone in the size bound. -/
theorem ioSIZEOracle_mono (A : Language Bool) {s₁ s₂ : ℕ → ℕ} (h : ∀ n, s₁ n ≤ s₂ n) :
    IoSIZEOracle A s₁ ⊆ IoSIZEOracle A s₂ :=
  fun _ hL => hL.mono fun n ⟨C, hs, hC⟩ => ⟨C, hs.trans (h n), hC⟩

/-- Plain De Morgan circuits embed into `A`-oracle circuits without increasing size. -/
theorem SIZE_subset_SIZEOracle (A : Language Bool) (s : ℕ → ℕ) :
    SIZE s ⊆ SIZEOracle A s := by
  intro L hL n
  obtain ⟨C, hC, hsz⟩ :=
    exists_computes_size_eq_complexity (I := interpretation) (f := single (L.slice n))
  refine ⟨C.mapOp toOracle, ?_, hC.mapOp⟩
  rw [oracleCircuitSize_mapOp_toOracle, hsz]
  exact hL n

/-- Unrelativized `IoSIZE s` lies in `IoSIZEOracle A s` for every oracle `A`. -/
theorem ioSIZE_subset_ioSIZEOracle (A : Language Bool) (s : ℕ → ℕ) :
    IoSIZE s ⊆ IoSIZEOracle A s := by
  intro L hL
  refine hL.mono fun n hn => ?_
  obtain ⟨C, hC, hsz⟩ :=
    exists_computes_size_eq_complexity (I := interpretation) (f := single (L.slice n))
  exact ⟨C.mapOp toOracle, by rw [oracleCircuitSize_mapOp_toOracle, hsz]; exact hn, hC.mapOp⟩

/-- Every empty-oracle circuit can be inlined to a plain De Morgan circuit of no larger size by
replacing each oracle gate with `const false`. -/
theorem exists_deMorgan_of_oracle_empty {n m : ℕ}
    (C : Cslib.Circuits.Circuit oracleSignature n m) :
    ∃ D : Cslib.Circuits.Circuit signature n m, D.size ≤ oracleCircuitSize C ∧
      D.eval interpretation = C.eval (oracleInterpretation (0 : Language Bool)) := by
  let zeroCirc : ∀ q, Cslib.Circuits.Circuit signature q 1 :=
    fun q => Cslib.Circuits.Circuit.oneGate (.const false) Fin.elim0
  refine ⟨inlineOracle C zeroCirc, ?_, ?_⟩
  · rw [size_inlineOracle, oracleCircuitSize, Program.cost_eq_sum, Program.cost_eq_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    cases (C.program.lines k).op with
    | base _ => exact le_rfl
    | query q =>
      change (zeroCirc q).size ≤ max 1 q
      simp [zeroCirc]
  · refine eval_inlineOracle C (A := (0 : Language Bool)) fun q x => ?_
    ext j
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    simp [zeroCirc, single, Language.slice_zero, interpretation]

/-- Relative to the empty oracle, `SIZEOracle 0 s` coincides with `SIZE s`. -/
theorem SIZEOracle_empty_eq_SIZE (s : ℕ → ℕ) :
    SIZEOracle (0 : Language Bool) s = SIZE s := by
  refine Set.Subset.antisymm (fun L hL n => ?_) (SIZE_subset_SIZEOracle 0 s)
  obtain ⟨C, hs, hC⟩ := hL n
  obtain ⟨D, hDs, hDeval⟩ := exists_deMorgan_of_oracle_empty C
  exact (complexity_le_of_computes D
    (by simpa [Cslib.Circuits.Circuit.Computes, hDeval] using hC)).trans (hDs.trans hs)

/-- Relative to the empty oracle, `IoSIZEOracle 0 s` coincides with `IoSIZE s`. -/
theorem ioSIZEOracle_empty_eq_ioSIZE (s : ℕ → ℕ) :
    IoSIZEOracle (0 : Language Bool) s = IoSIZE s := by
  refine Set.Subset.antisymm (fun L hL => hL.mono fun n ⟨C, hs, hC⟩ => ?_)
    (ioSIZE_subset_ioSIZEOracle 0 s)
  obtain ⟨D, hDs, hDeval⟩ := exists_deMorgan_of_oracle_empty C
  exact (complexity_le_of_computes D
    (by simpa [Cslib.Circuits.Circuit.Computes, hDeval] using hC)).trans (hDs.trans hs)

/-! ### Non-Images for Multi-Output Circuits -/

/-- `y` is a non-image of the De Morgan circuit `C : {0,1}^n → {0,1}^m`. -/
@[expose] def IsNonImage {n m : ℕ} (C : Cslib.Circuits.Circuit signature n m)
    (y : List Bool) : Prop :=
  y.length = m ∧ ∀ x : Fin n → Bool, List.ofFn (C.eval interpretation x) ≠ y

/-- `y` is a non-image of the `A`-oracle circuit `C : {0,1}^n → {0,1}^m`. -/
@[expose] def IsOracleNonImage (A : Language Bool) {n m : ℕ}
    (C : Cslib.Circuits.Circuit oracleSignature n m) (y : List Bool) : Prop :=
  y.length = m ∧ ∀ x : Fin n → Bool, List.ofFn (C.eval (oracleInterpretation A) x) ≠ y

/-- Embedding a De Morgan circuit into the oracle basis preserves non-images for every
oracle `A`. -/
theorem isOracleNonImage_mapOp_toOracle (A : Language Bool) {n m : ℕ}
    (C : Cslib.Circuits.Circuit signature n m) (y : List Bool) :
    IsOracleNonImage A (C.mapOp toOracle) y ↔ IsNonImage C y := by
  have hev : ∀ x, (C.mapOp toOracle).eval (oracleInterpretation A) x = C.eval interpretation x :=
    fun x => C.eval_mapOp (I := interpretation) (J := oracleInterpretation A) x
  simp only [IsOracleNonImage, IsNonImage, hev]

/-- Every function `(Fin n → Bool) → (Fin m → Bool)` with `n < m` misses at least one `m`-bit
string (pigeonhole principle). -/
theorem exists_not_mem_range_of_lt {n m : ℕ} (hnm : n < m)
    (f : (Fin n → Bool) → (Fin m → Bool)) :
    ∃ y : Fin m → Bool, ∀ x : Fin n → Bool, f x ≠ y := by
  by_contra h
  push Not at h
  have hsurj : Function.Surjective f := h
  have hle : Fintype.card (Fin m → Bool) ≤ Fintype.card (Fin n → Bool) :=
    Fintype.card_le_of_surjective f hsurj
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
  have hlt : 2 ^ n < 2 ^ m := Nat.pow_lt_pow_right (by decide) hnm
  omega

/-- Totality of range avoidance for expanding De Morgan circuits. -/
theorem exists_isNonImage {n m : ℕ} (hnm : n < m)
    (C : Cslib.Circuits.Circuit signature n m) :
    ∃ y : List Bool, IsNonImage C y := by
  obtain ⟨y, hy⟩ := exists_not_mem_range_of_lt hnm (C.eval interpretation)
  refine ⟨List.ofFn y, List.length_ofFn, fun x hx => hy x ?_⟩
  exact List.ofFn_injective hx

/-- Totality of relativized range avoidance for expanding `A`-oracle circuits. -/
theorem exists_isOracleNonImage (A : Language Bool) {n m : ℕ} (hnm : n < m)
    (C : Cslib.Circuits.Circuit oracleSignature n m) :
    ∃ y : List Bool, IsOracleNonImage A C y := by
  obtain ⟨y, hy⟩ := exists_not_mem_range_of_lt hnm (C.eval (oracleInterpretation A))
  refine ⟨List.ofFn y, List.length_ofFn, fun x hx => hy x ?_⟩
  exact List.ofFn_injective hx

end CslibFrontier.Computability.Circuit.Boolean
