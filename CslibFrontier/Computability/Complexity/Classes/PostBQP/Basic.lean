module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.PathSum
public import CslibFrontier.Computability.Complexity.Classes.BQP.Time
public import CslibFrontier.Computability.Complexity.Classes.PP
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
import CslibFrontier.Computability.Circuit.Quantum.Output
import CslibFrontier.Computability.Complexity.Classes.BQP.Counting
import CslibFrontier.Computability.Complexity.Classes.PP.Characterization
import CslibFrontier.Computability.Complexity.Classes.SharpP.Aggregation
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.PolyTime

/-!
# Postselected Bounded-Error Quantum Polynomial Time (`PostBQP`), `PostBQP ⊆ PP`, and Tail Bounds

This module defines postselected bounded-error quantum polynomial time (`PostBQP`) and its
promise-problem counterpart (`PromisePostBQP`) over polynomial-time uniform Hadamard–Toffoli
quantum circuit families (`Cslib.Quantum.UniformCircuitFamily`), proves
`PostBQP = ⋃ k, PostBQTIME[n ^ k]`, establishes the inclusion `PromisePostBQP ⊆ promiseClass PP`
(hence `PostBQP ⊆ PP`) via `GapP` path-sum counting, and provides elementary binomial tail bounds.

## Main definitions

* `CslibFrontier.Complexity.IsPostBQPDecider`: postselected bounded-error acceptance condition on
  a promise problem.
* `CslibFrontier.Complexity.PromisePostBQP`: promise problems decided in postselected bounded-error
  quantum polynomial time.
* `CslibFrontier.Complexity.PostBQP`: decision problems in postselected bounded-error quantum
  polynomial time.

## Main results

* `CslibFrontier.Complexity.PostBQP_eq_iUnion_PostBQTIME`: `PostBQP` is the union of
  `PostBQTIME[n ^ k]` over polynomial exponents `k`.
* `CslibFrontier.Complexity.onesGap_mem_GapP`: the projected amplitude-squared path-sum gap of a
  uniform quantum circuit family lies in `GapP`.
* `CslibFrontier.Complexity.PromisePostBQP_subset_promiseClass_PP`:
  `PromisePostBQP enc ⊆ promiseClass (PP enc)`.
* `CslibFrontier.Complexity.PostBQP_subset_PP`: `PostBQP enc ⊆ PP enc`.
-/

public section

open Cslib Cslib.Quantum Cslib.Complexity Finset Turing.MultiTapeTM

namespace CslibFrontier.Complexity

variable {α : Type}

/-! ### 1. Definition of `PromisePostBQP` and `PostBQP` -/

/-- A `UniformCircuitFamily` `F` decides a promise problem `Q` in `PostBQP` when on every instance
in the promise, qubit `1` reads `1` with strictly positive probability, and conditioned on qubit `1`
reading `1`, qubit `0` reads `1` with probability at least `2 / 3` on yes-instances and at most
`1 / 3` on no-instances, matching `Cslib.Quantum.UniformCircuitFamily.postselectedAcceptProb`
and `Cslib.Complexity.PostBQTIME`. -/
def IsPostBQPDecider (enc : α ↪ List Bool) (F : UniformCircuitFamily)
    (Q : PromiseProblem α) : Prop :=
  ∀ a, (a ∈ Q.yes → 0 < F.onesProb [1] (enc a) ∧ 2 / 3 ≤ F.postselectedAcceptProb (enc a)) ∧
    (a ∈ Q.no → 0 < F.onesProb [1] (enc a) ∧ F.postselectedAcceptProb (enc a) ≤ 1 / 3)

theorem isPostBQPDecider_iff {enc : α ↪ List Bool} {F : UniformCircuitFamily}
    {Q : PromiseProblem α} :
    IsPostBQPDecider enc F Q ↔
      ∀ a, (a ∈ Q.yes → 0 < F.onesProb [1] (enc a) ∧ 2 / 3 ≤ F.postselectedAcceptProb (enc a)) ∧
        (a ∈ Q.no → 0 < F.onesProb [1] (enc a) ∧ F.postselectedAcceptProb (enc a) ≤ 1 / 3) := by
  rfl

/-- `PromisePostBQP enc` is the class of promise problems decided by a polynomial-time uniform
quantum circuit family with postselection on qubit `1`. -/
def PromisePostBQP (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {Q | ∃ F : UniformCircuitFamily, IsPostBQPDecider enc F Q}

theorem mem_PromisePostBQP {enc : α ↪ List Bool} {Q : PromiseProblem α} :
    Q ∈ PromisePostBQP enc ↔ ∃ F : UniformCircuitFamily, IsPostBQPDecider enc F Q := by
  rfl

/-- `PostBQP enc` consists of decision problems whose associated promise problem lies in
`PromisePostBQP enc`. -/
def PostBQP (enc : α ↪ List Bool) : Set (Set α) :=
  {A | PromiseProblem.ofSet A ∈ PromisePostBQP enc}

theorem mem_PostBQP {enc : α ↪ List Bool} {A : Set α} :
    A ∈ PostBQP enc ↔ ∃ F : UniformCircuitFamily, ∀ a,
      0 < F.onesProb [1] (enc a) ∧
      (a ∈ A → 2 / 3 ≤ F.postselectedAcceptProb (enc a)) ∧
      (a ∉ A → F.postselectedAcceptProb (enc a) ≤ 1 / 3) := by
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨F, fun a => ?_⟩
    by_cases ha : a ∈ A
    · exact ⟨((hF a).1 ha).1, fun _ => ((hF a).1 ha).2, fun h => (h ha).elim⟩
    · exact ⟨((hF a).2 ha).1, fun h => (ha h).elim, fun _ => ((hF a).2 ha).2⟩
  · rintro ⟨F, hF⟩
    exact ⟨F, fun a => ⟨fun ha => ⟨(hF a).1, (hF a).2.1 ha⟩,
      fun ha => ⟨(hF a).1, (hF a).2.2 ha⟩⟩⟩

/-- Every `PostBQTIME` class lies in `PostBQP`. -/
theorem PostBQTIME_subset_PostBQP (enc : α ↪ List Bool) (t : ℕ → ℕ) :
    PostBQTIME enc t ⊆ PostBQP enc := fun _ ⟨F, _, _, _, hF⟩ =>
  mem_PostBQP.mpr ⟨F, hF⟩

/-- `PostBQP` is the union of `PostBQTIME[n ^ k]` over all polynomial exponents `k`. -/
theorem PostBQP_eq_iUnion_PostBQTIME (enc : α ↪ List Bool) :
    PostBQP enc = ⋃ k : ℕ, PostBQTIME enc fun n => n ^ k := by
  refine Set.Subset.antisymm (fun A hA => ?_)
    (Set.iUnion_subset fun _ => PostBQTIME_subset_PostBQP enc _)
  obtain ⟨F, hF⟩ := mem_PostBQP.mp hA
  obtain ⟨c, d, hc⟩ := F.computableInPolyTime_gates.polyBounded_length.exists_le
  refine Set.mem_iUnion.mpr ⟨d, F, c * 2 ^ d, c, fun n => ?_, hF⟩
  have h1 := (Turing.MultiTapeTM.length_le_length_encList encGateCode (F.gates n)).trans (hc n)
  rw [encUnary_apply, List.length_replicate] at h1
  have h2 : (n + 1) ^ d ≤ 2 ^ d * n ^ d + 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · simp [Nat.zero_pow hd]
    · calc (n + 1) ^ d ≤ (2 * n) ^ d := Nat.pow_le_pow_left (by omega) d
        _ = 2 ^ d * n ^ d := mul_pow 2 n d
        _ ≤ _ := Nat.le_succ _
  calc (F.gates n).length ≤ c * (n + 1) ^ d := h1
    _ ≤ c * (2 ^ d * n ^ d + 1) := Nat.mul_le_mul_left _ h2
    _ = c * 2 ^ d * n ^ d + c := by ring

/-! ### 2. `PromisePostBQP ⊆ promiseClass PP` and `PostBQP ⊆ PP` -/

/-- For any fixed list of measured qubits `S`, the projected gap `onesGap S` of a polynomial-time
uniform quantum circuit family is a `GapP` function. -/
theorem onesGap_mem_GapP {enc : α ↪ List Bool} (S : List ℕ) (F : UniformCircuitFamily) :
    (fun a => onesGap S (F.gates (enc a).length)
      (List.ofFn (inputState (F.width (enc a).length) (enc a)))) ∈ GapP enc := by
  have hg_poly := F.computableInPolyTime_gates
  have hw_poly := F.computableInPolyTime_width
  let gs : α → List GateCode := fun a => F.gates (enc a).length
  have hgs : ComputableInPolyTime gs enc (encList encGateCode) := by
    dsimp only [gs]; fun_prop
  let X : α → List Bool := fun a =>
    enc a ++ List.replicate (F.width (enc a).length - (enc a).length) false
  have hX : ComputableInPolyTime X enc encBits := by dsimp only [X]; fun_prop
  let h : α → ℕ := fun a => hadamardCount (gs a)
  have hh : ComputableInPolyTime h enc encUnary := by
    simp only [h, hadamardCount_eq_countP]; fun_prop
  let run₁ : (α × List Bool) × List Bool → List Bool × List Bool × Bool := fun p =>
    (gs p.1.1).foldl pathStep (X p.1.1, p.1.2, false)
  let run₂ : (α × List Bool) × List Bool → List Bool × List Bool × Bool := fun p =>
    (gs p.1.1).foldl pathStep (X p.1.1, p.2, false)
  have hrun₁ : ComputableInPolyTime run₁ (encPair (encPair enc encBits) encBits)
      (encPair encBits (encPair encBits encBool)) :=
    computableInPolyTime_foldl_pathStep (by fun_prop) (by fun_prop)
  have hrun₂ : ComputableInPolyTime run₂ (encPair (encPair enc encBits) encBits)
      (encPair encBits (encPair encBits encBool)) :=
    computableInPolyTime_foldl_pathStep (by fun_prop) (by fun_prop)
  have hall : ComputableInPolyTime
      (fun p : (α × List Bool) × List Bool => S.all fun j => (run₁ p).1.getD j false)
      (encPair (encPair enc encBits) encBits) encBool :=
    ComputableInPolyTime.allWithInput (ComputableInPolyTime.const S)
      (ComputableInPolyTime.bitsGetDWithInput
        ((ComputableInPolyTime.fst _ _).comp (hrun₁.comp (ComputableInPolyTime.fst _ _)))
        (ComputableInPolyTime.snd _ _) false)
  let T : (α × List Bool) × List Bool → ℤ := fun p =>
    if (run₁ p).1 = (run₂ p).1 ∧ (S.all fun j => (run₁ p).1.getD j false) = true then
      (if (run₁ p).2.2 ^^ (run₂ p).2.2 then -1 else 1) else 0
  have hT : T ∈ GapP (encPair (encPair enc encBits) encBits) :=
    mem_GapP_of_polyTime (by dsimp only [T]; fun_prop)
  have hsum := GapP.sum_bits_mem (GapP.sum_bits_mem hT
    (r := fun p : α × List Bool => h p.1) (by fun_prop)) hh
  convert hsum using 2 with a
  rw [ofFn_inputState (F.le_width _), onesGap]
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun π' _ => ?_
  dsimp only [T, run₁, run₂, gs, X, onesTerm, pathRun]
  rfl

/-- `PromisePostBQP ⊆ promiseClass PP`: the separating `GapP` function
`2 * onesGap [0, 1] - onesGap [1]` is strictly positive on yes-instances and nonpositive on
no-instances. -/
theorem PromisePostBQP_subset_promiseClass_PP (enc : α ↪ List Bool) :
    PromisePostBQP enc ⊆ promiseClass (PP enc) := by
  rintro Q ⟨F, hF⟩
  let g₀₁ : α → ℤ := fun a => onesGap [0, 1] (F.gates (enc a).length)
    (List.ofFn (inputState (F.width (enc a).length) (enc a)))
  let g₁ : α → ℤ := fun a => onesGap [1] (F.gates (enc a).length)
    (List.ofFn (inputState (F.width (enc a).length) (enc a)))
  have hg₀₁ : g₀₁ ∈ GapP enc := onesGap_mem_GapP [0, 1] F
  have hg₁ : g₁ ∈ GapP enc := onesGap_mem_GapP [1] F
  let G : α → ℤ := fun a => 2 * g₀₁ a - g₁ a
  have hG : G ∈ GapP enc :=
    GapP.sub_mem' (GapP.mul_mem (mem_GapP_of_polyTime (ComputableInPolyTime.const 2)) hg₀₁) hg₁
  refine ⟨{a | 0 < G a}, mem_PP_iff_exists_GapP.mpr ⟨G, hG, fun _ => Iff.rfl⟩, ?_, ?_⟩
  · intro a ha
    obtain ⟨hpos, hacc⟩ := (hF a).1 ha
    have hp₀₁ : F.onesProb [0, 1] (enc a) =
        (g₀₁ a : ℝ) / 2 ^ hadamardCount (F.gates (enc a).length) :=
      onesProb_eq_onesGap _ (F.wellFormed _) [0, 1] (enc a)
    have hp₁ : F.onesProb [1] (enc a) =
        (g₁ a : ℝ) / 2 ^ hadamardCount (F.gates (enc a).length) :=
      onesProb_eq_onesGap _ (F.wellFormed _) [1] (enc a)
    have h2 : (0 : ℝ) < 2 ^ hadamardCount (F.gates (enc a).length) := by positivity
    rw [UniformCircuitFamily.postselectedAcceptProb, hp₀₁, hp₁,
      div_div_div_cancel_right₀ h2.ne'] at hacc
    rw [hp₁, div_pos_iff_of_pos_right h2] at hpos
    rw [le_div_iff₀ hpos] at hacc
    have hGr : (0 : ℝ) < (G a : ℝ) := by
      simp only [G]
      push_cast
      linarith
    exact_mod_cast hGr
  · rw [Set.disjoint_left]
    intro a ha hno
    obtain ⟨hpos, hacc⟩ := (hF a).2 hno
    have hp₀₁ : F.onesProb [0, 1] (enc a) =
        (g₀₁ a : ℝ) / 2 ^ hadamardCount (F.gates (enc a).length) :=
      onesProb_eq_onesGap _ (F.wellFormed _) [0, 1] (enc a)
    have hp₁ : F.onesProb [1] (enc a) =
        (g₁ a : ℝ) / 2 ^ hadamardCount (F.gates (enc a).length) :=
      onesProb_eq_onesGap _ (F.wellFormed _) [1] (enc a)
    have h2 : (0 : ℝ) < 2 ^ hadamardCount (F.gates (enc a).length) := by positivity
    rw [UniformCircuitFamily.postselectedAcceptProb, hp₀₁, hp₁,
      div_div_div_cancel_right₀ h2.ne'] at hacc
    rw [hp₁, div_pos_iff_of_pos_right h2] at hpos
    rw [div_le_iff₀ hpos] at hacc
    have hGpos : (0 : ℝ) < (G a : ℝ) := by exact_mod_cast ha
    simp only [G] at hGpos
    push_cast at hGpos
    linarith

/-- **`PostBQP ⊆ PP`**. -/
theorem PostBQP_subset_PP (enc : α ↪ List Bool) : PostBQP enc ⊆ PP enc := fun _ hA =>
  ofSet_mem_promiseClass.mp (PromisePostBQP_subset_promiseClass_PP enc hA)

/-! ### 3. Elementary Rational Binomial Tail Bounds -/

/-- Exact product identity: `∑_{u : Fin n → Bool} ∏ j, f j (u j) = ∏ j, (f j false + f j true)`. -/
theorem sum_prod_bool_eq {n : ℕ} (f : Fin n → Bool → ℝ) :
    ∑ u : Fin n → Bool, ∏ j, f j (u j) = ∏ j, (f j false + f j true) := by
  rw [← Fintype.prod_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool, add_comm]

/-- Exponential Markov tail bound for `Bin(4r, p)` when `p ≤ 1 / 2`: the probability that at least
`3r` out of `4r` independent `Bernoulli(p)` trials yield `false` is at most `(2 / 3) ^ r`. -/
theorem sum_prod_ge_three_quarters_le (r : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) :
    (∑ u : Fin (4 * r) → Bool with 3 * r ≤ (univ.filter fun j => u j = false).card,
        ∏ j, (if u j then 1 - p else p)) ≤ (2 / 3 : ℝ) ^ r := by
  have h2pow : ∀ u : Fin (4 * r) → Bool,
      3 * r ≤ (univ.filter fun j => u j = false).card →
      (8 : ℝ) ^ r * (∏ j, (if u j then 1 - p else p)) ≤
        ∏ j, (if u j then 1 - p else 2 * p) := by
    intro u hu
    have hprod_eq : (∏ j, (if u j then 1 - p else 2 * p)) =
        (2 : ℝ) ^ (univ.filter fun j => u j = false).card *
          ∏ j, (if u j then 1 - p else p) := by
      have hfactor : ∀ j : Fin (4 * r),
          (if u j then 1 - p else 2 * p) =
            (if u j = false then (2 : ℝ) else 1) * (if u j then 1 - p else p) := by
        intro j; cases u j <;> simp
      simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one,
        mul_one, Finset.prod_const]
    rw [hprod_eq]
    have hnn : 0 ≤ ∏ j, (if u j then 1 - p else p) :=
      Finset.prod_nonneg fun j _ => by cases u j <;> simp <;> linarith
    refine mul_le_mul_of_nonneg_right ?_ hnn
    have h8 : (8 : ℝ) ^ r = (2 : ℝ) ^ (3 * r) := by
      rw [pow_mul]
      norm_num
    rw [h8]
    exact pow_le_pow_right₀ (by norm_num) hu
  have hsum_le : (8 : ℝ) ^ r *
      (∑ u : Fin (4 * r) → Bool with 3 * r ≤ (univ.filter fun j => u j = false).card,
          ∏ j, (if u j then 1 - p else p)) ≤
      ∑ u : Fin (4 * r) → Bool, ∏ j, (if u j then 1 - p else 2 * p) := by
    rw [Finset.mul_sum]
    have h1 : (∑ u ∈ univ.filter (fun u : Fin (4 * r) → Bool =>
            3 * r ≤ (univ.filter fun j => u j = false).card),
          (8 : ℝ) ^ r * (∏ j, (if u j then 1 - p else p))) ≤
        ∑ u ∈ univ.filter (fun u : Fin (4 * r) → Bool =>
            3 * r ≤ (univ.filter fun j => u j = false).card),
          ∏ j, (if u j then 1 - p else 2 * p) :=
      Finset.sum_le_sum fun u hu => h2pow u (Finset.mem_filter.mp hu).2
    have h2 : (∑ u ∈ univ.filter (fun u : Fin (4 * r) → Bool =>
            3 * r ≤ (univ.filter fun j => u j = false).card),
          ∏ j, (if u j then 1 - p else 2 * p)) ≤
        ∑ u : Fin (4 * r) → Bool, ∏ j, (if u j then 1 - p else 2 * p) :=
      Finset.sum_le_univ_sum_of_nonneg fun u =>
        Finset.prod_nonneg fun j _ => by cases u j <;> simp <;> linarith
    exact h1.trans h2
  have hmgf : (∑ u : Fin (4 * r) → Bool, ∏ j, (if u j then 1 - p else 2 * p)) =
      (1 + p) ^ (4 * r) := by
    have h := sum_prod_bool_eq (n := 4 * r) (fun _ b => if b then 1 - p else 2 * p)
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at h
    rw [h]
    ring_nf
  rw [hmgf] at hsum_le
  have h8pos : (0 : ℝ) < (8 : ℝ) ^ r := by positivity
  calc
    (∑ u : Fin (4 * r) → Bool with 3 * r ≤ (univ.filter fun j => u j = false).card,
        ∏ j, (if u j then 1 - p else p))
      ≤ (1 + p) ^ (4 * r) / (8 : ℝ) ^ r := (le_div_iff₀ h8pos).mpr (by linarith)
    _ = ((1 + p) ^ 4 / 8) ^ r := by rw [pow_mul, div_pow]
    _ ≤ (2 / 3 : ℝ) ^ r := by
        refine pow_le_pow_left₀ (by positivity) ?_ r
        have h1 : (1 + p) ^ 4 ≤ (3 / 2 : ℝ) ^ 4 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 4
        linarith [show (3 / 2 : ℝ) ^ 4 / 8 ≤ 2 / 3 by norm_num]

/-- Exponential Markov tail bound for `Bin(4r, p)` when `9 / 10 ≤ p ≤ 1`: the probability that
fewer than `3r` out of `4r` independent `Bernoulli(p)` trials yield `false` is at most
`(3 / 4) ^ r`. -/
theorem sum_prod_lt_three_quarters_le (r : ℕ) {p : ℝ} (hp : 9 / 10 ≤ p) (hp1 : p ≤ 1) :
    (∑ u : Fin (4 * r) → Bool with (univ.filter fun j => u j = false).card < 3 * r,
        ∏ j, (if u j then 1 - p else p)) ≤ (3 / 4 : ℝ) ^ r := by
  have h4pow : ∀ u : Fin (4 * r) → Bool,
      (univ.filter fun j => u j = false).card < 3 * r →
      (4 : ℝ) ^ r * (∏ j, (if u j then 1 - p else p)) ≤
        ∏ j, (if u j then 4 * (1 - p) else p) := by
    intro u hu
    have htrue : r ≤ (univ.filter fun j => u j = true).card := by
      have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (4 * r))))
        (fun j => u j = false)
      simp only [Bool.not_eq_false, Finset.card_univ, Fintype.card_fin] at hsum
      omega
    have hprod_eq : (∏ j, (if u j then 4 * (1 - p) else p)) =
        (4 : ℝ) ^ (univ.filter fun j => u j = true).card *
          ∏ j, (if u j then 1 - p else p) := by
      have hfactor : ∀ j : Fin (4 * r),
          (if u j then 4 * (1 - p) else p) =
            (if u j = true then (4 : ℝ) else 1) * (if u j then 1 - p else p) := by
        intro j; cases u j <;> simp
      simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one,
        mul_one, Finset.prod_const]
    rw [hprod_eq]
    have hnn : 0 ≤ ∏ j, (if u j then 1 - p else p) :=
      Finset.prod_nonneg fun j _ => by cases u j <;> simp <;> linarith
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) htrue) hnn
  have hsum_le : (4 : ℝ) ^ r *
      (∑ u : Fin (4 * r) → Bool with (univ.filter fun j => u j = false).card < 3 * r,
          ∏ j, (if u j then 1 - p else p)) ≤
      ∑ u : Fin (4 * r) → Bool, ∏ j, (if u j then 4 * (1 - p) else p) := by
    rw [Finset.mul_sum]
    have h1 : (∑ u ∈ univ.filter (fun u : Fin (4 * r) → Bool =>
            (univ.filter fun j => u j = false).card < 3 * r),
          (4 : ℝ) ^ r * (∏ j, (if u j then 1 - p else p))) ≤
        ∑ u ∈ univ.filter (fun u : Fin (4 * r) → Bool =>
            (univ.filter fun j => u j = false).card < 3 * r),
          ∏ j, (if u j then 4 * (1 - p) else p) :=
      Finset.sum_le_sum fun u hu => h4pow u (Finset.mem_filter.mp hu).2
    have h2 : (∑ u ∈ univ.filter (fun u : Fin (4 * r) → Bool =>
            (univ.filter fun j => u j = false).card < 3 * r),
          ∏ j, (if u j then 4 * (1 - p) else p)) ≤
        ∑ u : Fin (4 * r) → Bool, ∏ j, (if u j then 4 * (1 - p) else p) :=
      Finset.sum_le_univ_sum_of_nonneg fun u =>
        Finset.prod_nonneg fun j _ => by cases u j <;> simp <;> linarith
    exact h1.trans h2
  have hmgf : (∑ u : Fin (4 * r) → Bool, ∏ j, (if u j then 4 * (1 - p) else p)) =
      (4 - 3 * p) ^ (4 * r) := by
    have h := sum_prod_bool_eq (n := 4 * r) (fun _ b => if b then 4 * (1 - p) else p)
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at h
    rw [h]
    ring_nf
  rw [hmgf] at hsum_le
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ r := by positivity
  calc
    (∑ u : Fin (4 * r) → Bool with (univ.filter fun j => u j = false).card < 3 * r,
        ∏ j, (if u j then 1 - p else p))
      ≤ (4 - 3 * p) ^ (4 * r) / (4 : ℝ) ^ r := (le_div_iff₀ h4pos).mpr (by linarith)
    _ = ((4 - 3 * p) ^ 4 / 4) ^ r := by rw [pow_mul, div_pow]
    _ ≤ (3 / 4 : ℝ) ^ r := by
        refine pow_le_pow_left₀ (by positivity) ?_ r
        have h1 : (4 - 3 * p) ^ 4 ≤ (13 / 10 : ℝ) ^ 4 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 4
        linarith [show (13 / 10 : ℝ) ^ 4 / 4 ≤ 3 / 4 by norm_num]

/-- For every `m : ℕ`, `(m + 1) * (2 / 3) ^ (4 * (m + 1)) ≤ 1 / 3`. -/
theorem succ_mul_two_thirds_pow_le (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (4 * (m + 1)) ≤ 1 / 3 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hstep : ((m + 2 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (4 * (m + 2)) =
        (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ 4) *
          (((m + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (4 * (m + 1))) := by
      have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hexp : 4 * (m + 2) = 4 + 4 * (m + 1) := by omega
      rw [hexp, pow_add]
      field_simp
    rw [hstep]
    have hratio : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      push_cast
      linarith
    have hfac : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ 4 ≤ 1 := by
      nlinarith [show (2 / 3 : ℝ) ^ 4 = 16 / 81 by norm_num]
    have hnn : 0 ≤ ((m + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (4 * (m + 1)) := by positivity
    calc
      (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ 4) *
          (((m + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (4 * (m + 1)))
        ≤ 1 * (((m + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (4 * (m + 1))) :=
          mul_le_mul_of_nonneg_right hfac hnn
      _ = ((m + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (4 * (m + 1)) := one_mul _
      _ ≤ 1 / 3 := ih

end CslibFrontier.Complexity
