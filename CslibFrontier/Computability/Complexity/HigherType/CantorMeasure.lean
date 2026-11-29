/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Measure.Basic
public import CslibFrontier.Computability.Complexity.Classes.Measure.Conservation
public import CslibFrontier.Computability.Complexity.HigherType.SecondOrderPoly
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Resource-bounded martingales and measure basics on Cantor space

This module develops martingales, supermartingales, and resource-bounded p-measure basics on
Cantor space `ℕ → Bool`, connecting directly to `Cslib.Complexity.Measure` and to `{0, 1}`-valued
function oracles `Cslib.Complexity.HigherType.cantorOracle`.

## Main definitions

* `Cslib.Complexity.HigherType.prefixOf`, `Cslib.Complexity.HigherType.cantorCylinder`:
  finite prefixes and cylinder sets in Cantor space `ℕ → Bool`.
* `Cslib.Complexity.HigherType.cantorOracle`: embedding of `ω : ℕ → Bool` as a `{0, 1}`-valued
  function oracle `ℕ → ℕ`.
* `Cslib.Complexity.HigherType.languageOfCantor`, `Cslib.Complexity.HigherType.cantorOfLanguage`:
  bijection between Cantor space `ℕ → Bool` and languages `Set (List Bool)` along the standard
  word enumeration `Cslib.Complexity.Measure.stdWord`.
* `Cslib.Complexity.HigherType.IsSupermartingale`,
  `Cslib.Complexity.HigherType.IsPSupermartingale`: supermartingales and polynomial-time
  approximable supermartingales on binary words.
* `Cslib.Complexity.HigherType.exactify`: exact martingale dominating a supermartingale with the
  same initial capital.
* `Cslib.Complexity.HigherType.cantorSuccessSet`,
  `Cslib.Complexity.HigherType.HasCantorPMeasureZero`: success sets and p-measure zero on Cantor
  space.
* `Cslib.Complexity.HigherType.biasedMartingale`: concrete biased polynomial-time martingale.

## Main results

* `Cslib.Complexity.HigherType.IsSupermartingale.sum_extensions_le`,
  `Cslib.Complexity.HigherType.isMartingale_sum_extensions_eq`: level-sum inequalities and
  conservation across all `2 ^ k` extensions of length `k`.
* `Cslib.Complexity.HigherType.IsSupermartingale.sum_prefixFree_le`,
  `Cslib.Complexity.HigherType.IsSupermartingale.cylinderMeasure_le_div`,
  `Cslib.Complexity.HigherType.kraft_inequality`: prefix-free supermartingale inequality, Ville's
  maximal cylinder-measure inequality, and Kraft's inequality.
* `Cslib.Complexity.HigherType.IsSupermartingale.exists_mem_cantorCylinder_notMem_successSet`:
  no supermartingale succeeds on every sequence in any cylinder.
* `Cslib.Complexity.HigherType.IsSupermartingale.isMartingale_exactify`,
  `Cslib.Complexity.HigherType.IsPSupermartingale.isPMartingale_exactify`,
  `Cslib.Complexity.HigherType.hasCantorPMeasureZero_iff_exists_pSupermartingale`: exactification
  of supermartingales and equivalence of p-supermartingales with p-martingales.
* `Cslib.Complexity.HigherType.hasCantorPMeasureZero_singleton_of_polyTime`,
  `Cslib.Complexity.HigherType.hasCantorPMeasureZero_sparse`: concrete p-measure-zero classes,
  including an uncountable sparse Cantor class.
-/

public section

namespace Cslib.Complexity.HigherType

open Turing Turing.MultiTapeTM Cslib.Complexity

/-! ### Cantor space, prefixes, cylinders, and bridge to `Cslib.Complexity.Measure` -/

/-- The prefix of length `n` of an infinite binary sequence `ω : ℕ → Bool`. -/
def prefixOf (ω : ℕ → Bool) (n : ℕ) : List Bool :=
  (List.range n).map ω

@[simp]
theorem length_prefixOf (ω : ℕ → Bool) (n : ℕ) : (prefixOf ω n).length = n := by
  simp [prefixOf]

@[simp]
theorem prefixOf_zero (ω : ℕ → Bool) : prefixOf ω 0 = [] := by rfl

theorem prefixOf_succ (ω : ℕ → Bool) (n : ℕ) :
    prefixOf ω (n + 1) = prefixOf ω n ++ [ω n] := by
  simp only [prefixOf, List.range_succ, List.map_append, List.map_singleton]

theorem getElem_prefixOf (ω : ℕ → Bool) {n j : ℕ} (hj : j < (prefixOf ω n).length) :
    (prefixOf ω n)[j] = ω j := by
  simp only [prefixOf, List.getElem_map, List.getElem_range]

/-- The cylinder set in Cantor space determined by a finite prefix `w : List Bool`. -/
def cantorCylinder (w : List Bool) : Set (ℕ → Bool) :=
  {ω | prefixOf ω w.length = w}

theorem mem_cantorCylinder_iff {w : List Bool} {ω : ℕ → Bool} :
    ω ∈ cantorCylinder w ↔ prefixOf ω w.length = w := Iff.rfl

@[simp]
theorem cantorCylinder_nil : cantorCylinder [] = Set.univ := by
  ext ω
  simp [mem_cantorCylinder_iff]

/-- Embed an infinite binary sequence `ω : ℕ → Bool` as a `{0, 1}`-valued function oracle
`ℕ → ℕ`. -/
def cantorOracle (ω : ℕ → Bool) : ℕ → ℕ :=
  fun n => (ω n).toNat

theorem cantorOracle_le_one (ω : ℕ → Bool) (n : ℕ) : cantorOracle ω n ≤ 1 := by
  unfold cantorOracle
  cases ω n <;> simp

theorem oracleLength_cantorOracle_le_one (ω : ℕ → Bool) (n : ℕ) :
    oracleLength (cantorOracle ω) n ≤ 1 :=
  oracleLength_le_one_of_le_one (cantorOracle_le_one ω) n

/-- The language `A ⊆ {0, 1}*` whose characteristic sequence along `Measure.stdWord` is `ω`. -/
def languageOfCantor (ω : ℕ → Bool) : Set (List Bool) :=
  {w | ω (Measure.stdIndex w) = true}

open Classical in
/-- The characteristic sequence in Cantor space `ℕ → Bool` of a language `A ⊆ {0, 1}*`. -/
noncomputable def cantorOfLanguage (A : Set (List Bool)) : ℕ → Bool :=
  fun n => decide (Measure.stdWord n ∈ A)

@[simp]
theorem languageOfCantor_cantorOfLanguage (A : Set (List Bool)) :
    languageOfCantor (cantorOfLanguage A) = A := by
  ext w
  simp only [languageOfCantor, cantorOfLanguage, Set.mem_ofPred_eq, Measure.stdWord_stdIndex,
    decide_eq_true_eq]

@[simp]
theorem cantorOfLanguage_languageOfCantor (ω : ℕ → Bool) :
    cantorOfLanguage (languageOfCantor ω) = ω := by
  funext n
  simp only [cantorOfLanguage, languageOfCantor, Set.mem_ofPred_eq, Measure.stdIndex_stdWord,
    Bool.decide_eq_true]

theorem charPrefix_languageOfCantor (ω : ℕ → Bool) (n : ℕ) :
    Measure.charPrefix (languageOfCantor ω) n = prefixOf ω n := by
  apply List.ext_getElem
  · simp
  · intro j hj₁ hj₂
    rw [getElem_prefixOf ω hj₂]
    exact Bool.eq_iff_iff.mpr <| by
      rw [Measure.getElem_charPrefix_eq_true_iff hj₁]
      simp only [languageOfCantor, Set.mem_ofPred_eq, Measure.stdIndex_stdWord]

theorem languageOfCantor_mem_cylinder_iff (ω : ℕ → Bool) (w : List Bool) :
    languageOfCantor ω ∈ Measure.cylinder w ↔ ω ∈ cantorCylinder w := by
  rw [Measure.mem_cylinder_iff, mem_cantorCylinder_iff, charPrefix_languageOfCantor]

/-! ### Supermartingales, level-sum conservation, and Kraft/Ville inequalities -/

/-- A **supermartingale** on binary words: a nonnegative function `d : List Bool → ℝ` whose value
at each word is at least the average of its values at the two one-bit extensions. -/
structure IsSupermartingale (d : List Bool → ℝ) : Prop where
  /-- Capital is always nonnegative. -/
  nonneg : ∀ w, 0 ≤ d w
  /-- Average capital on one-bit extensions never exceeds current capital. -/
  super : ∀ w, (d (w ++ [false]) + d (w ++ [true])) / 2 ≤ d w

/-- Every exact martingale (`Cslib.Complexity.Measure.IsMartingale`) is a supermartingale. -/
theorem isSupermartingale_of_isMartingale {d : List Bool → ℝ} (hd : Measure.IsMartingale d) :
    IsSupermartingale d where
  nonneg := hd.nonneg
  super w := (hd.average w).ge

theorem isSupermartingale_const {c : ℝ} (hc : 0 ≤ c) : IsSupermartingale fun _ => c where
  nonneg _ := hc
  super _ := by linarith

theorem IsSupermartingale.add {d d' : List Bool → ℝ} (hd : IsSupermartingale d)
    (hd' : IsSupermartingale d') : IsSupermartingale (d + d') where
  nonneg w := add_nonneg (hd.nonneg w) (hd'.nonneg w)
  super w := by
    simp only [Pi.add_apply]
    linarith [hd.super w, hd'.super w]

theorem IsSupermartingale.smul {d : List Bool → ℝ} (hd : IsSupermartingale d) {c : ℝ}
    (hc : 0 ≤ c) : IsSupermartingale (fun w => c * d w) where
  nonneg w := mul_nonneg hc (hd.nonneg w)
  super w := by
    have h := mul_le_mul_of_nonneg_left (hd.super w) hc
    linarith

/-- The Cantor-space **success set** of `d`: the sequences `ω : ℕ → Bool` along whose prefixes
the capital `d (prefixOf ω n)` is unbounded. -/
def cantorSuccessSet (d : List Bool → ℝ) : Set (ℕ → Bool) :=
  {ω | ∀ C : ℝ, ∃ n, C < d (prefixOf ω n)}

theorem mem_cantorSuccessSet_iff {d : List Bool → ℝ} {ω : ℕ → Bool} :
    ω ∈ cantorSuccessSet d ↔ ∀ C : ℝ, ∃ n, C < d (prefixOf ω n) := Iff.rfl

theorem mem_cantorSuccessSet_iff_measure {d : List Bool → ℝ} {ω : ℕ → Bool} :
    ω ∈ cantorSuccessSet d ↔ languageOfCantor ω ∈ Measure.successSet d := by
  simp only [mem_cantorSuccessSet_iff, Measure.mem_successSet_iff, charPrefix_languageOfCantor]

theorem cantorSuccessSet_mono {d d' : List Bool → ℝ} (h : ∀ w, d w ≤ d' w) :
    cantorSuccessSet d ⊆ cantorSuccessSet d' :=
  fun _ hω C => (hω C).imp fun _ hn => hn.trans_le (h _)

/-- **Level-sum supermartingale inequality**: the sum of a supermartingale over all `2 ^ k`
length-`k` extensions of `w` is at most `2 ^ k * d w`. -/
theorem IsSupermartingale.sum_extensions_le {d : List Bool → ℝ} (hd : IsSupermartingale d)
    (w : List Bool) (k : ℕ) :
    ∑ u : Fin k → Bool, d (w ++ List.ofFn u) ≤ (2 : ℝ) ^ k * d w := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    let e : (Bool × (Fin k → Bool)) ≃ (Fin (k + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun u => (u 0, Fin.tail u)
        left_inv := fun ⟨b, v⟩ => Prod.ext rfl (funext fun _ => rfl)
        right_inv := fun u => Fin.cons_self_tail u }
    rw [← Equiv.sum_comp e]
    simp only [e, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    have hsplit : ∀ b : Bool, ∀ v : Fin k → Bool,
        w ++ (b :: List.ofFn v) = (w ++ [b]) ++ List.ofFn v := fun b v => by
      simp [List.append_assoc]
    simp_rw [hsplit]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    dsimp only
    have h0 := ih (w ++ [false])
    have h1 := ih (w ++ [true])
    have havg := hd.super w
    have hpow : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 := by rw [pow_succ]
    rw [hpow]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]

/-- **Level-sum martingale conservation**: the sum of an exact martingale over all `2 ^ k`
length-`k` extensions of `w` equals `2 ^ k * d w`. -/
theorem isMartingale_sum_extensions_eq {d : List Bool → ℝ} (hd : Measure.IsMartingale d)
    (w : List Bool) (k : ℕ) :
    ∑ u : Fin k → Bool, d (w ++ List.ofFn u) = (2 : ℝ) ^ k * d w := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    let e : (Bool × (Fin k → Bool)) ≃ (Fin (k + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun u => (u 0, Fin.tail u)
        left_inv := fun ⟨b, v⟩ => Prod.ext rfl (funext fun _ => rfl)
        right_inv := fun u => Fin.cons_self_tail u }
    rw [← Equiv.sum_comp e]
    simp only [e, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    have hsplit : ∀ b : Bool, ∀ v : Fin k → Bool,
        w ++ (b :: List.ofFn v) = (w ++ [b]) ++ List.ofFn v := fun b v => by
      simp [List.append_assoc]
    simp_rw [hsplit]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    dsimp only
    rw [ih (w ++ [false]), ih (w ++ [true])]
    rw [hd.average w, pow_succ]
    ring

private theorem IsSupermartingale.sum_prefixFree_aux {d : List Bool → ℝ}
    (hd : IsSupermartingale d) :
    ∀ k (r : List Bool) (S : Finset (List Bool)),
      (∀ u ∈ S, ∀ v ∈ S, u <+: v → u = v) →
      (∀ w ∈ S, r <+: w ∧ w.length ≤ r.length + k) →
      ∑ w ∈ S, d w / (2 : ℝ) ^ w.length ≤ d r / (2 : ℝ) ^ r.length := by
  intro k
  induction k with
  | zero =>
    intro r S _ hbound
    by_cases hr : r ∈ S
    · have hS : S = {r} := by
        ext w
        simp only [Finset.mem_singleton]
        refine ⟨fun hw => ?_, fun h => h ▸ hr⟩
        obtain ⟨hpref, hlen⟩ := hbound w hw
        obtain ⟨t, rfl⟩ := hpref
        simp only [List.length_append, Nat.add_zero] at hlen
        have ht : t = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp [ht]
      rw [hS, Finset.sum_singleton]
    · have hS : S = ∅ := by
        ext w
        simp only [Finset.notMem_empty, iff_false]
        intro hw
        obtain ⟨hpref, hlen⟩ := hbound w hw
        obtain ⟨t, rfl⟩ := hpref
        simp only [List.length_append, Nat.add_zero] at hlen
        have ht : t = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp only [ht, List.append_nil] at hw
        exact hr hw
      rw [hS, Finset.sum_empty]
      exact div_nonneg (hd.nonneg r) (by positivity)
  | succ k ih =>
    intro r S hpf hbound
    by_cases hr : r ∈ S
    · have hS : S = {r} := by
        ext w
        simp only [Finset.mem_singleton]
        exact ⟨fun hw => (hpf r hr w hw (hbound w hw).1).symm, fun h => h ▸ hr⟩
      rw [hS, Finset.sum_singleton]
    · classical
      let S₀ := S.filter fun w => (r ++ [false]) <+: w
      let S₁ := S.filter fun w => (r ++ [true]) <+: w
      have hdisj : Disjoint S₀ S₁ := by
        rw [Finset.disjoint_left]
        intro w hw₀ hw₁
        simp only [S₀, S₁, Finset.mem_filter] at hw₀ hw₁
        obtain ⟨t₀, ht₀⟩ := hw₀.2
        obtain ⟨t₁, ht₁⟩ := hw₁.2
        have heq := ht₀.trans ht₁.symm
        simp only [List.append_assoc, List.append_cancel_left_eq, List.singleton_append,
          List.cons.injEq] at heq
        exact Bool.false_ne_true heq.1
      have hunion : S = S₀ ∪ S₁ := by
        ext w
        simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
        refine ⟨fun hw => ?_, fun h => h.elim And.left And.left⟩
        obtain ⟨⟨t, rfl⟩, _⟩ := hbound w hw
        cases t with
        | nil =>
          simp only [List.append_nil] at hw
          exact absurd hw hr
        | cons b rest =>
          cases b
          · left
            refine ⟨hw, rest, ?_⟩
            simp [List.append_assoc]
          · right
            refine ⟨hw, rest, ?_⟩
            simp [List.append_assoc]
      have h0 : ∑ w ∈ S₀, d w / (2 : ℝ) ^ w.length ≤
          d (r ++ [false]) / (2 : ℝ) ^ (r ++ [false]).length := by
        apply ih (r ++ [false]) S₀
        · intro u hu v hv huv
          exact hpf u (Finset.mem_of_mem_filter u hu) v (Finset.mem_of_mem_filter v hv) huv
        · intro w hw
          simp only [S₀, Finset.mem_filter] at hw
          have hb := (hbound w hw.1).2
          exact ⟨hw.2, by simp only [List.length_append, List.length_singleton]; omega⟩
      have h1 : ∑ w ∈ S₁, d w / (2 : ℝ) ^ w.length ≤
          d (r ++ [true]) / (2 : ℝ) ^ (r ++ [true]).length := by
        apply ih (r ++ [true]) S₁
        · intro u hu v hv huv
          exact hpf u (Finset.mem_of_mem_filter u hu) v (Finset.mem_of_mem_filter v hv) huv
        · intro w hw
          simp only [S₁, Finset.mem_filter] at hw
          have hb := (hbound w hw.1).2
          exact ⟨hw.2, by simp only [List.length_append, List.length_singleton]; omega⟩
      rw [hunion, Finset.sum_union hdisj]
      have hlen0 : (r ++ [false]).length = r.length + 1 := by simp
      have hlen1 : (r ++ [true]).length = r.length + 1 := by simp
      rw [hlen0] at h0
      rw [hlen1] at h1
      have hpow : (0 : ℝ) < (2 : ℝ) ^ r.length := by positivity
      have hstep : d (r ++ [false]) / (2 : ℝ) ^ (r.length + 1) +
          d (r ++ [true]) / (2 : ℝ) ^ (r.length + 1) ≤ d r / (2 : ℝ) ^ r.length := by
        rw [pow_succ]
        have havg := hd.super r
        have : d (r ++ [false]) / ((2 : ℝ) ^ r.length * 2) +
            d (r ++ [true]) / ((2 : ℝ) ^ r.length * 2) =
            ((d (r ++ [false]) + d (r ++ [true])) / 2) / (2 : ℝ) ^ r.length := by ring
        rw [this]
        exact div_le_div_of_nonneg_right havg hpow.le
      exact (add_le_add h0 h1).trans hstep

/-- **Prefix-free supermartingale inequality**: for any prefix-free finite set `S` of binary words
and any supermartingale `d`, the cylinder-weighted sum `∑ w ∈ S, d w / 2 ^ |w|` is at most
`d []`. -/
theorem IsSupermartingale.sum_prefixFree_le {d : List Bool → ℝ} (hd : IsSupermartingale d)
    {S : Finset (List Bool)} (hpf : ∀ u ∈ S, ∀ v ∈ S, u <+: v → u = v) :
    ∑ w ∈ S, d w / (2 : ℝ) ^ w.length ≤ d [] := by
  have h := hd.sum_prefixFree_aux (S.sup List.length) [] S hpf (fun w hw =>
    ⟨List.nil_prefix, by
      simpa only [List.length_nil, Nat.zero_add] using Finset.le_sup (f := List.length) hw⟩)
  simpa only [List.length_nil, pow_zero, div_one] using h

/-- **Ville's maximal cylinder-measure inequality**: if a supermartingale `d` attains at least
`C > 0` on every word of a prefix-free set `S`, then the total Cantor cylinder measure of `S` is
at most `d [] / C`. -/
theorem IsSupermartingale.cylinderMeasure_le_div {d : List Bool → ℝ} (hd : IsSupermartingale d)
    {S : Finset (List Bool)} (hpf : ∀ u ∈ S, ∀ v ∈ S, u <+: v → u = v)
    {C : ℝ} (hC : 0 < C) (hS : ∀ w ∈ S, C ≤ d w) :
    ∑ w ∈ S, (1 : ℝ) / (2 : ℝ) ^ w.length ≤ d [] / C := by
  have h1 : C * ∑ w ∈ S, (1 : ℝ) / (2 : ℝ) ^ w.length ≤ ∑ w ∈ S, d w / (2 : ℝ) ^ w.length := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw => ?_
    have hpow : (0 : ℝ) < (2 : ℝ) ^ w.length := by positivity
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (hS w hw) hpow.le
  exact (le_div_iff₀' hC).mpr (h1.trans (hd.sum_prefixFree_le hpf))

/-- **Kraft's inequality**: every prefix-free finite set `S` of binary words has total cylinder
measure at most `1`. -/
theorem kraft_inequality {S : Finset (List Bool)}
    (hpf : ∀ u ∈ S, ∀ v ∈ S, u <+: v → u = v) :
    ∑ w ∈ S, (1 : ℝ) / (2 : ℝ) ^ w.length ≤ 1 := by
  have h := (isSupermartingale_const (c := 1) zero_le_one).cylinderMeasure_le_div
    hpf zero_lt_one (fun _ _ => le_rfl)
  simpa only [div_one] using h

/-- Greedy non-increasing extension step for a supermartingale `d`. -/
private noncomputable def greedyStep (d : List Bool → ℝ) (w : List Bool) : List Bool :=
  open Classical in
  if d (w ++ [false]) ≤ d (w ++ [true]) then w ++ [false] else w ++ [true]

private noncomputable def greedyBits (d : List Bool → ℝ) (z : List Bool) (n : ℕ) : List Bool :=
  (greedyStep d)^[n] z

private theorem greedyBits_zero (d : List Bool → ℝ) (z : List Bool) :
    greedyBits d z 0 = z := rfl

private theorem greedyBits_succ (d : List Bool → ℝ) (z : List Bool) (n : ℕ) :
    greedyBits d z (n + 1) = greedyStep d (greedyBits d z n) := by
  simp only [greedyBits, Function.iterate_succ_apply']

private theorem length_greedyBits (d : List Bool → ℝ) (z : List Bool) (n : ℕ) :
    (greedyBits d z n).length = z.length + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [greedyBits_succ]
    unfold greedyStep
    split <;> simp [ih, Nat.add_assoc]

private theorem greedyBits_prefix (d : List Bool → ℝ) (z : List Bool) {m n : ℕ} (h : m ≤ n) :
    greedyBits d z m <+: greedyBits d z n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih =>
    rw [greedyBits_succ]
    unfold greedyStep
    split <;> exact ih.trans (List.prefix_append _ _)

private theorem le_of_greedyBits {d : List Bool → ℝ} (hd : IsSupermartingale d)
    (z : List Bool) (n : ℕ) : d (greedyBits d z n) ≤ d z := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [greedyBits_succ]
    unfold greedyStep
    have havg := hd.super (greedyBits d z n)
    split
    · linarith
    · linarith

/-- **Cantor conservation for supermartingales**: inside every cylinder `cantorCylinder z`, every
supermartingale `d` fails on some infinite sequence `ω` (with capital bounded by `d z` along all
extensions of `z`). -/
theorem IsSupermartingale.exists_mem_cantorCylinder_notMem_successSet {d : List Bool → ℝ}
    (hd : IsSupermartingale d) (z : List Bool) :
    ∃ ω ∈ cantorCylinder z,
      (∀ n, z.length ≤ n → d (prefixOf ω n) ≤ d z) ∧ ω ∉ cantorSuccessSet d := by
  let ω : ℕ → Bool := fun j => (greedyBits d z (j + 1)).getD j false
  have hgetD : ∀ m n j, j < z.length + m → j < z.length + n →
      (greedyBits d z m).getD j false = (greedyBits d z n).getD j false := by
    intro m n j hm hn
    wlog hmn : m ≤ n generalizing m n
    · exact (this n m hn hm (Nat.le_of_not_ge hmn)).symm
    have hpref := greedyBits_prefix d z hmn
    have hm' : j < (greedyBits d z m).length := by rwa [length_greedyBits]
    have hn' : j < (greedyBits d z n).length := by rwa [length_greedyBits]
    rw [List.getD_eq_getElem _ _ hm', List.getD_eq_getElem _ _ hn']
    exact List.IsPrefix.getElem hpref hm'
  have hpref_eq : ∀ k, prefixOf ω (z.length + k) = greedyBits d z k := by
    intro k
    apply List.ext_getElem
    · simp [length_greedyBits]
    · intro j hj₁ hj₂
      rw [getElem_prefixOf ω hj₁]
      dsimp only [ω]
      rw [hgetD (j + 1) k j (by omega) (by rw [← length_greedyBits d z k]; exact hj₂)]
      exact List.getD_eq_getElem _ false hj₂
  have hmem : ω ∈ cantorCylinder z := by
    rw [mem_cantorCylinder_iff]
    simpa only [Nat.add_zero, greedyBits_zero] using hpref_eq 0
  have hbd : ∀ n, z.length ≤ n → d (prefixOf ω n) ≤ d z := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [hpref_eq k]
    exact le_of_greedyBits hd z k
  refine ⟨ω, hmem, hbd, ?_⟩
  intro hsucc
  have hall : ∃ C : ℝ, ∀ n, d (prefixOf ω n) ≤ C := by
    refine ⟨d z + ∑ i ∈ Finset.range z.length, d (prefixOf ω i), fun n => ?_⟩
    by_cases hn : z.length ≤ n
    · have hsum : 0 ≤ ∑ i ∈ Finset.range z.length, d (prefixOf ω i) :=
        Finset.sum_nonneg fun _ _ => hd.nonneg _
      linarith [hbd n hn]
    · have hlt : n < z.length := Nat.lt_of_not_ge hn
      have hle := Finset.single_le_sum (f := fun i => d (prefixOf ω i))
        (fun _ _ => hd.nonneg _) (Finset.mem_range.mpr hlt)
      linarith [hd.nonneg z]
  obtain ⟨C, hC⟩ := hall
  obtain ⟨n, hn⟩ := hsucc C
  exact not_lt_of_ge (hC n) hn

/-! ### Exactification of supermartingales into exact martingales -/

/-- Convert a supermartingale `d` into an exact martingale with the same initial capital `d []`
by adding back the accumulated one-step capital burn along all proper prefixes of `w`. -/
noncomputable def exactify (d : List Bool → ℝ) (w : List Bool) : ℝ :=
  d w + ∑ i ∈ Finset.range w.length,
    (d (w.take i) - (d (w.take i ++ [false]) + d (w.take i ++ [true])) / 2)

@[simp]
theorem exactify_nil (d : List Bool → ℝ) : exactify d [] = d [] := by
  simp [exactify]

/-- Every supermartingale is pointwise dominated by its exactification. -/
theorem IsSupermartingale.le_exactify {d : List Bool → ℝ} (hd : IsSupermartingale d)
    (w : List Bool) : d w ≤ exactify d w := by
  unfold exactify
  have hsum : 0 ≤ ∑ i ∈ Finset.range w.length,
      (d (w.take i) - (d (w.take i ++ [false]) + d (w.take i ++ [true])) / 2) :=
    Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hd.super (w.take i))
  linarith

/-- The exactification of any supermartingale is an exact `Measure.IsMartingale`. -/
theorem IsSupermartingale.isMartingale_exactify {d : List Bool → ℝ} (hd : IsSupermartingale d) :
    Measure.IsMartingale (exactify d) where
  nonneg w := (hd.nonneg w).trans (hd.le_exactify w)
  average w := by
    have hexp : ∀ b : Bool,
        exactify d (w ++ [b]) =
          d (w ++ [b]) +
            (∑ i ∈ Finset.range w.length,
              (d (w.take i) - (d (w.take i ++ [false]) + d (w.take i ++ [true])) / 2)) +
            (d w - (d (w ++ [false]) + d (w ++ [true])) / 2) := by
      intro b
      unfold exactify
      rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
      have htake_last : (w ++ [b]).take w.length = w := by simp
      rw [htake_last]
      have htake_eq : ∀ i ∈ Finset.range w.length, (w ++ [b]).take i = w.take i := fun i hi => by
        rw [List.take_append_of_le_length (Nat.le_of_lt (Finset.mem_range.mp hi))]
      have hsum_eq :
          ∑ i ∈ Finset.range w.length,
            (d ((w ++ [b]).take i) -
              (d ((w ++ [b]).take i ++ [false]) + d ((w ++ [b]).take i ++ [true])) / 2) =
          ∑ i ∈ Finset.range w.length,
            (d (w.take i) - (d (w.take i ++ [false]) + d (w.take i ++ [true])) / 2) :=
        Finset.sum_congr rfl fun i hi => by rw [htake_eq i hi]
      rw [hsum_eq]
      ring
    rw [hexp false, hexp true]
    unfold exactify
    ring

theorem IsSupermartingale.cantorSuccessSet_subset_exactify {d : List Bool → ℝ}
    (hd : IsSupermartingale d) : cantorSuccessSet d ⊆ cantorSuccessSet (exactify d) :=
  cantorSuccessSet_mono hd.le_exactify

/-- A **p-supermartingale**: a supermartingale `d` admitting a polynomial-time computable dyadic
approximation `dhat : ℕ × List Bool → ℕ` within `2 ^ (-r)`. -/
structure IsPSupermartingale (d : List Bool → ℝ) : Prop where
  /-- Underlying supermartingale property. -/
  isSupermartingale : IsSupermartingale d
  /-- Polynomial-time dyadic rational approximation `dhat (r, w) / 2 ^ r`. -/
  exists_approx : ∃ dhat : ℕ × List Bool → ℕ,
    ComputableInPolyTime dhat (encPair encUnary encBits) encNat ∧
      ∀ r w, |(dhat (r, w) : ℝ) / 2 ^ r - d w| ≤ 1 / 2 ^ r

/-- Every p-martingale is a p-supermartingale. -/
theorem isPSupermartingale_of_isPMartingale {d : List Bool → ℝ} (hd : Measure.IsPMartingale d) :
    IsPSupermartingale d where
  isSupermartingale := isSupermartingale_of_isMartingale hd.isMartingale
  exists_approx := hd.exists_approx

private theorem two_mul_add_one_le_two_pow_add_two (n : ℕ) : 2 * n + 1 ≤ 2 ^ (n + 2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hpow : 2 ^ (n + 1 + 2) = 2 ^ (n + 2) + 2 ^ (n + 2) := by
      rw [show n + 1 + 2 = (n + 2) + 1 by omega, Nat.pow_succ]; ring
    have hpos : 2 ≤ 2 ^ (n + 2) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right two_pos (by omega)
    omega

private theorem exactify_approx_error {d : List Bool → ℝ} {dhat : ℕ × List Bool → ℕ}
    (hd : IsSupermartingale d)
    (happ : ∀ s u, |(dhat (s, u) : ℝ) / 2 ^ s - d u| ≤ 1 / 2 ^ s)
    (r : ℕ) (w : List Bool) :
    let s := r + w.length + 3
    let posPart :=
      2 * (dhat (s, w) + ((List.range w.length).map fun i => dhat (s, w.take i)).sum)
    let negPart :=
      ((List.range w.length).map fun i =>
        dhat (s, w.take i ++ [false]) + dhat (s, w.take i ++ [true])).sum
    let q := (posPart - negPart + 2 ^ (w.length + 3)) >>> (w.length + 4)
    |(q : ℝ) / 2 ^ r - exactify d w| ≤ 1 / 2 ^ r := by
  intro s posPart negPart q
  have h2r : (0 : ℝ) < 2 ^ r := by positivity
  have h2s : (0 : ℝ) < 2 ^ s := by positivity
  have h2s1 : (0 : ℝ) < 2 ^ (s + 1) := by positivity
  have h2K : (0 : ℝ) < 2 ^ (w.length + 4) := by positivity
  have hpos_cast : (posPart : ℝ) / 2 ^ (s + 1) =
      (dhat (s, w) : ℝ) / 2 ^ s +
        ∑ i ∈ Finset.range w.length, (dhat (s, w.take i) : ℝ) / 2 ^ s := by
    have hsum_map : (((List.range w.length).map fun i => dhat (s, w.take i)).sum : ℝ) =
        ∑ i ∈ Finset.range w.length, (dhat (s, w.take i) : ℝ) := by
      rw [← List.sum_toFinset _ (List.nodup_range)]
      simp only [List.toFinset_range, Nat.cast_sum]
    change (2 * (dhat (s, w) + ((List.range w.length).map fun i => dhat (s, w.take i)).sum) : ℕ) /
        (2 : ℝ) ^ (s + 1) = _
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, hsum_map, pow_succ, mul_comm ((2 : ℝ) ^ s) 2,
      mul_div_mul_left _ _ two_ne_zero, add_div, Finset.sum_div]
  have hneg_cast : (negPart : ℝ) / 2 ^ (s + 1) =
      ∑ i ∈ Finset.range w.length,
        ((dhat (s, w.take i ++ [false]) : ℝ) / 2 ^ s +
          (dhat (s, w.take i ++ [true]) : ℝ) / 2 ^ s) / 2 := by
    have hsum_map :
        (((List.range w.length).map fun i =>
            dhat (s, w.take i ++ [false]) + dhat (s, w.take i ++ [true])).sum : ℝ) =
          ∑ i ∈ Finset.range w.length,
            ((dhat (s, w.take i ++ [false]) : ℝ) + (dhat (s, w.take i ++ [true]) : ℝ)) := by
      rw [← List.sum_toFinset _ (List.nodup_range)]
      simp only [List.toFinset_range, Nat.cast_sum, Nat.cast_add]
    change (((List.range w.length).map fun i =>
        dhat (s, w.take i ++ [false]) + dhat (s, w.take i ++ [true])).sum : ℕ) /
        (2 : ℝ) ^ (s + 1) = _
    rw [hsum_map, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ]
    ring
  have hdiff_eq :
      ((posPart : ℝ) / 2 ^ (s + 1) - (negPart : ℝ) / 2 ^ (s + 1)) - exactify d w =
        ((dhat (s, w) : ℝ) / 2 ^ s - d w) +
          ∑ i ∈ Finset.range w.length,
            (((dhat (s, w.take i) : ℝ) / 2 ^ s - d (w.take i)) -
              (((dhat (s, w.take i ++ [false]) : ℝ) / 2 ^ s - d (w.take i ++ [false])) +
                ((dhat (s, w.take i ++ [true]) : ℝ) / 2 ^ s - d (w.take i ++ [true]))) / 2) := by
    rw [hpos_cast, hneg_cast, exactify]
    have hsum_sub :
        (∑ i ∈ Finset.range w.length, (dhat (s, w.take i) : ℝ) / 2 ^ s) -
          (∑ i ∈ Finset.range w.length,
            ((dhat (s, w.take i ++ [false]) : ℝ) / 2 ^ s +
              (dhat (s, w.take i ++ [true]) : ℝ) / 2 ^ s) / 2) -
          (∑ i ∈ Finset.range w.length,
            (d (w.take i) - (d (w.take i ++ [false]) + d (w.take i ++ [true])) / 2)) =
        ∑ i ∈ Finset.range w.length,
          (((dhat (s, w.take i) : ℝ) / 2 ^ s - d (w.take i)) -
            (((dhat (s, w.take i ++ [false]) : ℝ) / 2 ^ s - d (w.take i ++ [false])) +
              ((dhat (s, w.take i ++ [true]) : ℝ) / 2 ^ s - d (w.take i ++ [true]))) / 2) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hsum_err :
      |((posPart : ℝ) / 2 ^ (s + 1) - (negPart : ℝ) / 2 ^ (s + 1)) - exactify d w| ≤
        (2 * w.length + 1 : ℝ) / 2 ^ s := by
    rw [hdiff_eq]
    have h2div : (2 : ℝ) / 2 ^ s = 1 / 2 ^ s + 1 / 2 ^ s := by ring
    have hterm : ∀ i ∈ Finset.range w.length,
        |((dhat (s, w.take i) : ℝ) / 2 ^ s - d (w.take i)) -
          (((dhat (s, w.take i ++ [false]) : ℝ) / 2 ^ s - d (w.take i ++ [false])) +
            ((dhat (s, w.take i ++ [true]) : ℝ) / 2 ^ s - d (w.take i ++ [true]))) / 2| ≤
          2 / 2 ^ s := by
      intro i _
      have h1 := happ s (w.take i)
      have h2 := happ s (w.take i ++ [false])
      have h3 := happ s (w.take i ++ [true])
      rw [abs_le] at h1 h2 h3 ⊢
      constructor <;> linarith
    have htr := (abs_add_le _ _).trans
      (add_le_add (happ s w)
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)))
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htr
    have hrhs : (1 : ℝ) / 2 ^ s + (w.length : ℝ) * (2 / 2 ^ s) =
        (2 * w.length + 1 : ℝ) / 2 ^ s := by ring
    linarith
  have hhalf_err : (2 * w.length + 1 : ℝ) / 2 ^ s ≤ 1 / (2 * 2 ^ r) := by
    have hnat : (2 * w.length + 1 : ℝ) ≤ (2 : ℝ) ^ (w.length + 2) := by
      exact_mod_cast two_mul_add_one_le_two_pow_add_two w.length
    have hs_eq : (2 : ℝ) ^ s = (2 : ℝ) ^ (w.length + 2) * (2 * 2 ^ r) := by
      dsimp only [s]
      rw [show r + w.length + 3 = (w.length + 2) + (r + 1) by omega, pow_add, pow_succ]
      ring
    rw [hs_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hclamp_err : |((posPart - negPart : ℕ) : ℝ) / 2 ^ (s + 1) - exactify d w| ≤
      1 / (2 * 2 ^ r) := by
    have hex_nonneg : 0 ≤ exactify d w := (hd.nonneg w).trans (hd.le_exactify w)
    by_cases hpn : negPart ≤ posPart
    · rw [Nat.cast_sub hpn, sub_div]
      exact hsum_err.trans hhalf_err
    · have hzero : posPart - negPart = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hpn)
      have hneg : (posPart : ℝ) / 2 ^ (s + 1) - (negPart : ℝ) / 2 ^ (s + 1) ≤ 0 := by
        have hlt : (posPart : ℝ) < (negPart : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hpn
        rw [← sub_div]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) h2s1.le
      rw [hzero, Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_nonneg hex_nonneg]
      have habs := (abs_le.mp (hsum_err.trans hhalf_err)).1
      linarith
  set M : ℕ := posPart - negPart
  have hq_div : q = (M + 2 ^ (w.length + 3)) / 2 ^ (w.length + 4) := by
    dsimp only [q, M]
    rw [Nat.shiftRight_eq_div_pow]
  have hq1 : (2 : ℝ) ^ (w.length + 4) * q ≤ (M : ℝ) + 2 ^ (w.length + 3) := by
    have h : 2 ^ (w.length + 4) * q ≤ M + 2 ^ (w.length + 3) := by
      rw [hq_div]
      exact Nat.mul_div_le _ _
    exact_mod_cast h
  have hq2 : (M : ℝ) + 2 ^ (w.length + 3) < (2 : ℝ) ^ (w.length + 4) * q + 2 ^ (w.length + 4) := by
    have h : M + 2 ^ (w.length + 3) < 2 ^ (w.length + 4) * q + 2 ^ (w.length + 4) := by
      rw [hq_div]
      have hmod := Nat.div_add_mod (M + 2 ^ (w.length + 3)) (2 ^ (w.length + 4))
      have hlt := Nat.mod_lt (M + 2 ^ (w.length + 3)) (Nat.pow_pos (n := w.length + 4) two_pos)
      omega
    exact_mod_cast h
  have hround_err : |(q : ℝ) / 2 ^ r - (M : ℝ) / 2 ^ (s + 1)| ≤ 1 / (2 * 2 ^ r) := by
    have hs1 : (2 : ℝ) ^ (s + 1) = (2 : ℝ) ^ (w.length + 4) * 2 ^ r := by
      dsimp only [s]
      rw [show r + w.length + 3 + 1 = (w.length + 4) + r by omega, pow_add]
    have hhalfK : (2 : ℝ) ^ (w.length + 4) = 2 * (2 : ℝ) ^ (w.length + 3) := by
      rw [pow_succ]; ring
    have hsub : (q : ℝ) / 2 ^ r - (M : ℝ) / 2 ^ (s + 1) =
        ((2 : ℝ) ^ (w.length + 4) * q - M) / (2 ^ (w.length + 4) * 2 ^ r) := by
      rw [hs1]; field_simp
    have hbound_num : |(2 : ℝ) ^ (w.length + 4) * q - M| ≤ (2 : ℝ) ^ (w.length + 3) := by
      rw [abs_le]; constructor <;> linarith
    have hden_pos : (0 : ℝ) < 2 ^ (w.length + 4) * 2 ^ r := by positivity
    rw [hsub, abs_div, abs_of_pos hden_pos]
    calc |(2 : ℝ) ^ (w.length + 4) * q - M| / (2 ^ (w.length + 4) * 2 ^ r)
        ≤ (2 : ℝ) ^ (w.length + 3) / (2 ^ (w.length + 4) * 2 ^ r) :=
          div_le_div_of_nonneg_right hbound_num hden_pos.le
      _ = 1 / (2 * 2 ^ r) := by rw [hhalfK]; field_simp
  have htri : |(q : ℝ) / 2 ^ r - exactify d w| ≤
      |(q : ℝ) / 2 ^ r - (M : ℝ) / 2 ^ (s + 1)| +
        |(M : ℝ) / 2 ^ (s + 1) - exactify d w| := by
    have := abs_add_le ((q : ℝ) / 2 ^ r - (M : ℝ) / 2 ^ (s + 1))
      ((M : ℝ) / 2 ^ (s + 1) - exactify d w)
    simpa only [sub_add_sub_cancel] using this
  have hhalf_add : (1 : ℝ) / (2 * 2 ^ r) + 1 / (2 * 2 ^ r) = 1 / 2 ^ r := by ring
  linarith

/-- **Polynomial-time exactification of p-supermartingales**: the exactification `exactify d` of
every p-supermartingale `d` is a p-martingale (`Cslib.Complexity.Measure.IsPMartingale`). -/
theorem IsPSupermartingale.isPMartingale_exactify {d : List Bool → ℝ}
    (hd : IsPSupermartingale d) : Measure.IsPMartingale (exactify d) where
  isMartingale := hd.isSupermartingale.isMartingale_exactify
  exists_approx := by
    obtain ⟨dhat, hdhat, happ⟩ := hd.exists_approx
    let sFn : ℕ × List Bool → ℕ := fun p => p.1 + p.2.length + 3
    let posFn : ℕ × List Bool → ℕ := fun p =>
      2 * (dhat (sFn p, p.2) + ((List.range p.2.length).map fun i => dhat (sFn p, p.2.take i)).sum)
    let negFn : ℕ × List Bool → ℕ := fun p =>
      ((List.range p.2.length).map fun i =>
        dhat (sFn p, p.2.take i ++ [false]) + dhat (sFn p, p.2.take i ++ [true])).sum
    let qFn : ℕ × List Bool → ℕ := fun p =>
      (posFn p - negFn p + 2 ^ (p.2.length + 3)) >>> (p.2.length + 4)
    refine ⟨qFn, ?_, fun r w => exactify_approx_error hd.isSupermartingale happ r w⟩
    have hfst : ComputableInPolyTime (fun p : ℕ × List Bool => p.1)
        (encPair encUnary encBits) encUnary :=
      ComputableInPolyTime.fst encUnary encBits
    have hsnd : ComputableInPolyTime (fun p : ℕ × List Bool => p.2)
        (encPair encUnary encBits) encBits :=
      ComputableInPolyTime.snd encUnary encBits
    have hlen : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.length)
        (encPair encUnary encBits) encUnary :=
      ComputableInPolyTime.length_bits.comp hsnd
    have hs_poly : ComputableInPolyTime sFn (encPair encUnary encBits) encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_add.comp (hfst.prod hlen)).prod
          (ComputableInPolyTime.const 3))
    have hrange : ComputableInPolyTime (fun p : ℕ × List Bool => List.range p.2.length)
        (encPair encUnary encBits) (encList encUnary) :=
      ComputableInPolyTime.range.comp hlen
    have hpar_take : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × ℕ => q.1.2.take q.2)
        (encPair (encPair encUnary encBits) encUnary) encBits :=
      ComputableInPolyTime.bitsTakeWithInput
        (hsnd.comp (ComputableInPolyTime.fst (encPair encUnary encBits) encUnary))
        (ComputableInPolyTime.snd (encPair encUnary encBits) encUnary)
    have hpar_s : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => sFn q.1)
        (encPair (encPair encUnary encBits) encUnary) encUnary :=
      hs_poly.comp (ComputableInPolyTime.fst (encPair encUnary encBits) encUnary)
    have hpos_elem : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × ℕ => dhat (sFn q.1, q.1.2.take q.2))
        (encPair (encPair encUnary encBits) encUnary) encNat :=
      hdhat.comp (hpar_s.prod hpar_take)
    have hpos_list : ComputableInPolyTime
        (fun p : ℕ × List Bool => (List.range p.2.length).map fun i => dhat (sFn p, p.2.take i))
        (encPair encUnary encBits) (encList encNat) :=
      ComputableInPolyTime.mapWith hpos_elem ComputableInPolyTime.id' hrange
    have hpos_poly : ComputableInPolyTime posFn (encPair encUnary encBits) encNat :=
      ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.binary_add'
          (hdhat.comp (hs_poly.prod hsnd))
          (ComputableInPolyTime.binary_sum.comp hpos_list))
    have hneg_elem : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × ℕ =>
          dhat (sFn q.1, q.1.2.take q.2 ++ [false]) + dhat (sFn q.1, q.1.2.take q.2 ++ [true]))
        (encPair (encPair encUnary encBits) encUnary) encNat :=
      ComputableInPolyTime.binary_add'
        (hdhat.comp (hpar_s.prod
          (ComputableInPolyTime.bitsAppend hpar_take (ComputableInPolyTime.const [false]))))
        (hdhat.comp (hpar_s.prod
          (ComputableInPolyTime.bitsAppend hpar_take (ComputableInPolyTime.const [true]))))
    have hneg_list : ComputableInPolyTime
        (fun p : ℕ × List Bool => (List.range p.2.length).map fun i =>
          dhat (sFn p, p.2.take i ++ [false]) + dhat (sFn p, p.2.take i ++ [true]))
        (encPair encUnary encBits) (encList encNat) :=
      ComputableInPolyTime.mapWith hneg_elem ComputableInPolyTime.id' hrange
    have hneg_poly : ComputableInPolyTime negFn (encPair encUnary encBits) encNat :=
      ComputableInPolyTime.binary_sum.comp hneg_list
    have hpow_poly : ComputableInPolyTime (fun p : ℕ × List Bool => 2 ^ (p.2.length + 3))
        (encPair encUnary encBits) encNat :=
      ComputableInPolyTime.binary_two_pow.comp
        (ComputableInPolyTime.unary_add.comp (hlen.prod (ComputableInPolyTime.const 3)))
    have hshift_poly : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.length + 4)
        (encPair encUnary encBits) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add.comp (hlen.prod (ComputableInPolyTime.const 4)))
    exact ComputableInPolyTime.binary_shiftRight'
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_sub' hpos_poly hneg_poly) hpow_poly)
      hshift_poly

/-! ### Cantor p-measure zero, conservation, and concrete examples -/

/-- A class `X` of infinite binary sequences in Cantor space has **p-measure zero** when some
p-martingale succeeds on every member of `X`. -/
def HasCantorPMeasureZero (X : Set (ℕ → Bool)) : Prop :=
  ∃ d, Measure.IsPMartingale d ∧ X ⊆ cantorSuccessSet d

/-- Equivalently, `X` has Cantor p-measure zero iff some p-supermartingale succeeds on `X`. -/
theorem hasCantorPMeasureZero_iff_exists_pSupermartingale {X : Set (ℕ → Bool)} :
    HasCantorPMeasureZero X ↔ ∃ d, IsPSupermartingale d ∧ X ⊆ cantorSuccessSet d := by
  constructor
  · rintro ⟨d, hd, hX⟩
    exact ⟨d, isPSupermartingale_of_isPMartingale hd, hX⟩
  · rintro ⟨d, hd, hX⟩
    exact ⟨exactify d, hd.isPMartingale_exactify,
      hX.trans hd.isSupermartingale.cantorSuccessSet_subset_exactify⟩

/-- Bridge to `Cslib.Complexity.Measure.HasPMeasureZero`. -/
theorem hasCantorPMeasureZero_iff_measure {X : Set (ℕ → Bool)} :
    HasCantorPMeasureZero X ↔ Measure.HasPMeasureZero (languageOfCantor '' X) := by
  rw [Measure.hasPMeasureZero_iff]
  constructor
  · rintro ⟨d, hd, hX⟩
    refine ⟨d, hd, ?_⟩
    rintro _ ⟨ω, hω, rfl⟩
    exact mem_cantorSuccessSet_iff_measure.mp (hX hω)
  · rintro ⟨d, hd, hX⟩
    refine ⟨d, hd, fun ω hω => ?_⟩
    exact mem_cantorSuccessSet_iff_measure.mpr (hX ⟨ω, hω, rfl⟩)

theorem HasCantorPMeasureZero.mono {X Y : Set (ℕ → Bool)} (hY : HasCantorPMeasureZero Y)
    (h : X ⊆ Y) : HasCantorPMeasureZero X := by
  obtain ⟨d, hd, hY⟩ := hY
  exact ⟨d, hd, h.trans hY⟩

theorem hasCantorPMeasureZero_empty : HasCantorPMeasureZero ∅ :=
  ⟨fun _ => ((0 : ℕ) : ℝ), Measure.isPMartingale_const 0, Set.empty_subset _⟩

theorem HasCantorPMeasureZero.union {X Y : Set (ℕ → Bool)} (hX : HasCantorPMeasureZero X)
    (hY : HasCantorPMeasureZero Y) : HasCantorPMeasureZero (X ∪ Y) := by
  obtain ⟨d, hd, hX⟩ := hX
  obtain ⟨d', hd', hY⟩ := hY
  exact ⟨d + d', hd.add hd',
    Set.union_subset
      (hX.trans (cantorSuccessSet_mono fun w => by simpa using hd'.isMartingale.nonneg w))
      (hY.trans (cantorSuccessSet_mono fun w => by simpa using hd.isMartingale.nonneg w))⟩

theorem hasCantorPMeasureZero_biUnion {ι : Type*} {s : Set ι} (hs : s.Finite)
    {X : ι → Set (ℕ → Bool)} (hX : ∀ i ∈ s, HasCantorPMeasureZero (X i)) :
    HasCantorPMeasureZero (⋃ i ∈ s, X i) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa using hasCantorPMeasureZero_empty
  | @insert a s _ _ ih =>
    rw [Set.biUnion_insert]
    exact (hX a (Set.mem_insert a s)).union (ih fun i hi => hX i (Set.mem_insert_of_mem a hi))

/-- No cylinder in Cantor space has p-measure zero (Cantor measure conservation). -/
theorem not_hasCantorPMeasureZero_cylinder (z : List Bool) :
    ¬ HasCantorPMeasureZero (cantorCylinder z) := by
  rintro ⟨d, hd, hsub⟩
  have hsup := isSupermartingale_of_isMartingale hd.isMartingale
  obtain ⟨ω, hω, _, hnot⟩ := hsup.exists_mem_cantorCylinder_notMem_successSet z
  exact hnot (hsub hω)

theorem not_hasCantorPMeasureZero_univ : ¬ HasCantorPMeasureZero Set.univ := by
  simpa only [cantorCylinder_nil] using not_hasCantorPMeasureZero_cylinder []

/-- Every polynomial-time computable sequence `ω : ℕ → Bool` (with unary index) forms a singleton
of Cantor p-measure zero. -/
theorem hasCantorPMeasureZero_singleton_of_polyTime {ω : ℕ → Bool}
    (hω : ComputableInPolyTime ω encUnary encBool) :
    HasCantorPMeasureZero {ω} := by
  let matchesSeq (w : List Bool) : Bool :=
    (List.range w.length).all fun j => w.getD j false == ω j
  let d : List Bool → ℝ := fun w => if matchesSeq w then (2 : ℝ) ^ w.length else 0
  have hmatches_iff : ∀ w, matchesSeq w = true ↔ ∀ j (hj : j < w.length), w[j] = ω j := by
    intro w
    simp only [matchesSeq, List.all_eq_true, List.mem_range, beq_iff_eq]
    refine forall_congr' fun j => ⟨fun h hj => ?_, fun h hj => ?_⟩
    · rw [← List.getD_eq_getElem w false hj]; exact h hj
    · rw [List.getD_eq_getElem w false hj]; exact h hj
  have hmart : Measure.IsMartingale d := by
    refine ⟨fun w => by dsimp only [d]; split <;> positivity, fun w => ?_⟩
    have hext : ∀ b : Bool, matchesSeq (w ++ [b]) = (matchesSeq w && (b == ω w.length)) := by
      intro b
      apply Bool.eq_iff_iff.mpr
      rw [hmatches_iff, Bool.and_eq_true, hmatches_iff, beq_iff_eq]
      constructor
      · intro h
        refine ⟨fun j hj => ?_, ?_⟩
        · have hj' : j < (w ++ [b]).length := by simp; omega
          simpa only [List.getElem_append_left hj] using h j hj'
        · have hj' : w.length < (w ++ [b]).length := by simp
          simpa only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
            using h w.length hj'
      · rintro ⟨hw, hb⟩ j hj
        simp only [List.length_append, List.length_singleton] at hj
        by_cases hlt : j < w.length
        · rw [List.getElem_append_left hlt]; exact hw j hlt
        · have hjeq : j = w.length := by omega
          subst hjeq
          simpa only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
            using hb
    dsimp only [d]
    rw [hext false, hext true, List.length_append, List.length_singleton]
    cases matchesSeq w <;> cases ω w.length <;> simp [pow_succ]
  have hpmart : Measure.IsPMartingale d := by
    refine ⟨hmart, fun p => if matchesSeq p.2 then 2 ^ (p.1 + p.2.length) else 0, ?_, ?_⟩
    · have htest : ComputableInPolyTime
          (fun q : List Bool × ℕ => q.1.getD q.2 false == ω q.2)
          (encPair encBits encUnary) encBool :=
        (ComputableInPolyTime.of_finite (fun p : Bool × Bool => p.1 == p.2)).comp
          ((ComputableInPolyTime.bitsGetDWithInput
            (ComputableInPolyTime.fst encBits encUnary)
            (ComputableInPolyTime.snd encBits encUnary) false).prod
            (hω.comp (ComputableInPolyTime.snd encBits encUnary)))
      have hmatch_w : ComputableInPolyTime matchesSeq encBits encBool :=
        ComputableInPolyTime.allWith htest ComputableInPolyTime.id'
          (ComputableInPolyTime.range.comp ComputableInPolyTime.length_bits)
      have hmatch_poly : ComputableInPolyTime (fun p : ℕ × List Bool => matchesSeq p.2)
          (encPair encUnary encBits) encBool :=
        hmatch_w.comp (ComputableInPolyTime.snd encUnary encBits)
      have hpow_poly : ComputableInPolyTime (fun p : ℕ × List Bool => 2 ^ (p.1 + p.2.length))
          (encPair encUnary encBits) encNat :=
        ComputableInPolyTime.binary_two_pow.comp
          (ComputableInPolyTime.unary_add.comp
            ((ComputableInPolyTime.fst encUnary encBits).prod
              (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encUnary encBits))))
      exact ComputableInPolyTime.ite' hmatch_poly hpow_poly (ComputableInPolyTime.const 0)
    · intro r w
      dsimp only [d]
      cases matchesSeq w
      · simp
      · simp only [↓reduceIte]
        rw [Nat.cast_pow, Nat.cast_ofNat, pow_add, mul_div_cancel_left₀ _ (by positivity),
          sub_self, abs_zero]
        positivity
  refine ⟨d, hpmart, ?_⟩
  intro ω' hmem C
  rw [Set.mem_singleton_iff.mp hmem]
  obtain ⟨n, hn⟩ := exists_nat_gt C
  refine ⟨n, ?_⟩
  have hm : matchesSeq (prefixOf ω n) = true := (hmatches_iff _).mpr fun j hj =>
    getElem_prefixOf ω hj
  dsimp only [d]
  rw [hm]
  simp only [↓reduceIte, length_prefixOf]
  have h2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
  linarith

/-- A concrete biased exact martingale on binary words: bets factor `3/2` on `false` and `1/2`
on `true`, so `biasedMartingale w = 3 ^ (w.count false) / 2 ^ w.length`. -/
noncomputable def biasedMartingale (w : List Bool) : ℝ :=
  (3 : ℝ) ^ (w.count false) / (2 : ℝ) ^ w.length

theorem isMartingale_biasedMartingale : Measure.IsMartingale biasedMartingale where
  nonneg w := by unfold biasedMartingale; positivity
  average w := by
    unfold biasedMartingale
    have hfalse : (w ++ [false]).count false = w.count false + 1 := by
      simp [List.count_append]
    have htrue : (w ++ [true]).count false = w.count false := by
      simp [List.count_append]
    rw [hfalse, htrue]
    simp only [List.length_append, List.length_singleton, pow_succ]
    ring

theorem isPMartingale_biasedMartingale : Measure.IsPMartingale biasedMartingale where
  isMartingale := isMartingale_biasedMartingale
  exists_approx := by
    let approx : ℕ × List Bool → ℕ := fun p =>
      (3 ^ (p.2.count false) * 2 ^ p.1) / 2 ^ p.2.length
    refine ⟨approx, ?_, ?_⟩
    · have hcnt : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.count false)
          (encPair encUnary encBits) encUnary :=
        ComputableInPolyTime.countWithInput
          (ComputableInPolyTime.bitsToList.comp (ComputableInPolyTime.snd encUnary encBits))
          (ComputableInPolyTime.const false)
      have h3pow : ComputableInPolyTime (fun p : ℕ × List Bool => 3 ^ (p.2.count false))
          (encPair encUnary encBits) encNat :=
        ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 3) hcnt
      have h2r : ComputableInPolyTime (fun p : ℕ × List Bool => 2 ^ p.1)
          (encPair encUnary encBits) encNat :=
        ComputableInPolyTime.binary_two_pow.comp (ComputableInPolyTime.fst encUnary encBits)
      have h2w : ComputableInPolyTime (fun p : ℕ × List Bool => 2 ^ p.2.length)
          (encPair encUnary encBits) encNat :=
        ComputableInPolyTime.binary_two_pow.comp
          (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encUnary encBits))
      exact ComputableInPolyTime.binary_div' (ComputableInPolyTime.binary_mul' h3pow h2r) h2w
    · intro r w
      dsimp only [approx]
      set q : ℕ := (3 ^ (w.count false) * 2 ^ r) / 2 ^ w.length
      have hq1 : (q : ℝ) * 2 ^ w.length ≤ (3 ^ (w.count false) : ℝ) * 2 ^ r := by
        exact_mod_cast Nat.div_mul_le_self (3 ^ (w.count false) * 2 ^ r) (2 ^ w.length)
      have hq2 : (3 ^ (w.count false) : ℝ) * 2 ^ r < (q + 1) * 2 ^ w.length := by
        exact_mod_cast (Nat.add_one_mul q (2 ^ w.length)).symm ▸
          Nat.lt_div_mul_add (a := 3 ^ (w.count false) * 2 ^ r) (by positivity)
      have hP : (0 : ℝ) < 2 ^ r := by positivity
      have hL : (0 : ℝ) < 2 ^ w.length := by positivity
      have h1 : (q : ℝ) ≤ (3 ^ (w.count false) : ℝ) * 2 ^ r / 2 ^ w.length :=
        (le_div_iff₀ hL).mpr hq1
      have h2 : (3 ^ (w.count false) : ℝ) * 2 ^ r / 2 ^ w.length < q + 1 :=
        (div_lt_iff₀ hL).mpr hq2
      have hm : biasedMartingale w = (3 ^ (w.count false) : ℝ) * 2 ^ r / 2 ^ w.length / 2 ^ r := by
        unfold biasedMartingale; field_simp
      rw [hm, ← sub_div, abs_div, abs_of_pos hP, div_le_div_iff_of_pos_right hP, abs_le]
      constructor <;> linarith

/-- **Uncountable Cantor p-measure-zero class**: the set of all infinite binary sequences with
`ω (3 * k) = false` and `ω (3 * k + 1) = false` for all `k` (leaving every third bit arbitrary)
has Cantor p-measure zero, witnessed by `biasedMartingale`. -/
theorem hasCantorPMeasureZero_sparse :
    HasCantorPMeasureZero {ω : ℕ → Bool | ∀ k, ω (3 * k) = false ∧ ω (3 * k + 1) = false} := by
  refine ⟨biasedMartingale, isPMartingale_biasedMartingale, fun ω hω C => ?_⟩
  have hcnt : ∀ m : ℕ, 2 * m ≤ (prefixOf ω (3 * m)).count false := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 3 * (m + 1) = (3 * m + 1) + 1 + 1 by omega, prefixOf_succ, prefixOf_succ,
        prefixOf_succ]
      have h0 : ω (3 * m) = false := (hω m).1
      have h1 : ω (3 * m + 1) = false := (hω m).2
      simp only [List.count_append, List.count_singleton, h0, h1, beq_self_eq_true, ↓reduceIte]
      omega
  obtain ⟨m, hm⟩ := exists_nat_gt (8 * C)
  refine ⟨3 * m, ?_⟩
  unfold biasedMartingale
  rw [length_prefixOf]
  have hpow_ge : (3 : ℝ) ^ (2 * m) ≤ (3 : ℝ) ^ ((prefixOf ω (3 * m)).count false) :=
    pow_le_pow_right₀ (by norm_num) (hcnt m)
  have hratio : (3 : ℝ) ^ (2 * m) / (2 : ℝ) ^ (3 * m) = ((9 : ℝ) / 8) ^ m := by
    rw [pow_mul, pow_mul, ← div_pow]
    norm_num
  have hbern : 1 + (m : ℝ) * (1 / 8) ≤ (1 + (1 : ℝ) / 8) ^ m :=
    one_add_mul_le_pow (by norm_num) m
  have h98 : (1 : ℝ) + 1 / 8 = 9 / 8 := by norm_num
  have hdiv : (3 : ℝ) ^ (2 * m) / (2 : ℝ) ^ (3 * m) ≤
      (3 : ℝ) ^ ((prefixOf ω (3 * m)).count false) / (2 : ℝ) ^ (3 * m) :=
    div_le_div_of_nonneg_right hpow_ge (by positivity)
  rw [hratio, ← h98] at hdiv
  linarith

end Cslib.Complexity.HigherType
