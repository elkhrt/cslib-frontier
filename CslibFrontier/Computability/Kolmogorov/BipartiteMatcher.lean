/-
Copyright (c) 2026 Cslib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Probability.BitString.LinearHash
public import CslibFrontier.Probability.BitString.ToeplitzHash
public import CslibFrontier.Probability.UniversalHash
import CslibFrontier.Probability.PairwiseIndependentHash.Universal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Bipartite Extractors, Hash-Family Collision Avoidance, and Online Layered Bipartite Matchers

This module formalizes the combinatorial foundations for conditional compression:

1. **Collision-avoidance hash families and unique-neighbor bipartite extractors:** Given a hash
   family `h : Seed → U → W`, a seed `s` isolates `x` within a target set `T` (`IsIsolatedIn`) when
   no other element of `T` shares `h s x`. Lossless expansion in the seed-tagged bipartite graph
   (`IsUniqueNeighborExpander`) implies collision avoidance (`IsCollisionAvoiding`) by double
   counting (`two_mul_card_hashNeighborhood_le`). We prove the probabilistic existence of small-seed
   unique-neighbor bipartite extractors with `2 * (n + 4)` seeds and output space `8 * 2 ^ k`
   (`exists_isUniqueNeighborExpander`, `exists_isCollisionAvoiding`), and bridge two-universal hash
   families — including explicit Boolean linear and Toeplitz hashes — to target-set isolation
   (`IsTwoUniversal.exists_isolatedIn`).
2. **Halving expanders and online layered bipartite matching extractors:** A `(K, L)`-halving
   expander (`IsHalvingExpander`) ensures that at most `L` left vertices can have all `D` of their
   neighbors trapped in any right-side set of size at most `K`. We establish by elementary finite
   counting that `(2 ^ j, 2 ^ (j - 1))`-halving expanders of left degree `n + 5` and right size
   `4 * 2 ^ j` exist for all `n` and `j ≥ 1` (`exists_isHalvingExpander_fin`). Stacking `k` layers
   yields a `LayeredMatcher n k` whose deterministic greedy online algorithm `onlineLayeredMatch`
   assigns every element of any duplicate-free online stream of length at most `2 ^ k` a unique
   `(k + 3)`-bit label (`encodeMatchedLabel`) and an `O(log n)`-bit edge hint, with online prefix
   monotonicity (`onlineLayeredMatch_mem_of_prefix`, `onlineLayeredMatch_spec`).

## Main definitions

* `Cslib.Kolmogorov.IsIsolatedIn`, `Cslib.Kolmogorov.HasUniqueWitness`,
  `Cslib.Kolmogorov.IsCollisionAvoiding`: target-set isolation and collision avoidance.
* `Cslib.Kolmogorov.hashNeighborhood`, `Cslib.Kolmogorov.IsUniqueNeighborExpander`: seed-tagged
  bipartite expansion.
* `Cslib.Kolmogorov.IsHalvingExpander`, `Cslib.Kolmogorov.LayeredMatcher`: halving expanders and
  layered online matching graphs.
* `Cslib.Kolmogorov.greedyLayerMatch`, `Cslib.Kolmogorov.MatchedLabel`,
  `Cslib.Kolmogorov.encodeMatchedLabel`, `Cslib.Kolmogorov.onlineLayeredMatch`: deterministic online
  layered bipartite matching and its injective `(k + 3)`-bit label encoding.

## Main results

* `Cslib.Kolmogorov.two_mul_card_hashNeighborhood_le`,
  `Cslib.Kolmogorov.IsUniqueNeighborExpander.isCollisionAvoiding`: lossless expansion implies every
  small target set has a uniquely hashed witness.
* `Cslib.Kolmogorov.exists_isUniqueNeighborExpander`,
  `Cslib.Kolmogorov.exists_isCollisionAvoiding`: probabilistic existence of small-seed collision-
  avoidance bipartite extractors.
* `Cslib.Kolmogorov.IsTwoUniversal.exists_isolatedIn`,
  `Cslib.Kolmogorov.linearHash_exists_isolatedIn`,
  `Cslib.Kolmogorov.toeplitzHash_exists_isolatedIn`: isolation for two-universal, linear, and
  Toeplitz hash families.
* `Cslib.Kolmogorov.exists_isHalvingExpander_fin`, `Cslib.Kolmogorov.exists_layeredMatcher`:
  existence of halving expanders and layered online matching extractors.
* `Cslib.Kolmogorov.greedyLayerMatch_prefix`,
  `Cslib.Kolmogorov.greedyLayerMatch_overflow_length_le`,
  `Cslib.Kolmogorov.encodeMatchedLabel_lt`, `Cslib.Kolmogorov.encodeMatchedLabel_injective`,
  `Cslib.Kolmogorov.onlineLayeredMatch_mem_of_prefix`, `Cslib.Kolmogorov.onlineLayeredMatch_spec`:
  soundness, completeness, label injectivity, and online prefix consistency.
-/

@[expose] public section

namespace Cslib.Kolmogorov

open Cslib.BitString

/-! ### Collision-avoidance hash families and unique-neighbor bipartite extractors -/

/-- Seed `s` uniquely hashes (isolates) `x` within target set `T`: no other element of `T` shares
the hash value `h s x`. -/
def IsIsolatedIn {Seed U W : Type*} (h : Seed → U → W) (T : Finset U) (x : U) (s : Seed) :
    Prop :=
  ∀ z ∈ T, h s z = h s x → z = x

/-- Target set `T` contains at least one element `x` that is uniquely hashed by some seed `s`. -/
def HasUniqueWitness {Seed U W : Type*} (h : Seed → U → W) (T : Finset U) : Prop :=
  ∃ x ∈ T, ∃ s : Seed, IsIsolatedIn h T x s

/-- A hash family `h : Seed → U → W` is **collision-avoiding** for sets of size at most `K` when
every nonempty target set `T` with `|T| ≤ K` has a uniquely hashed witness. -/
def IsCollisionAvoiding {Seed U W : Type*} (h : Seed → U → W) (K : ℕ) : Prop :=
  ∀ T : Finset U, T.Nonempty → T.card ≤ K → HasUniqueWitness h T

/-- The seed-tagged bipartite neighborhood `{(s, h s x) | x ∈ T, s : Seed}` of a target set `T`
under a hash family `h : Seed → U → W`. -/
def hashNeighborhood {Seed U W : Type*} [Fintype Seed] [DecidableEq Seed] [DecidableEq W]
    (h : Seed → U → W) (T : Finset U) : Finset (Seed × W) :=
  (T ×ˢ (Finset.univ : Finset Seed)).image fun p => (p.2, h p.2 p.1)

/-- A hash family `h : Seed → U → W` is a **unique-neighbor bipartite extractor** up to size `K`
when every nonempty target set `T` of size at most `K` expands strictly beyond half of its
incident edges in the seed-tagged bipartite graph: `|Seed| * |T| < 2 * |N(T)|`. -/
def IsUniqueNeighborExpander {Seed U W : Type*} [Fintype Seed] [DecidableEq Seed] [DecidableEq W]
    (h : Seed → U → W) (K : ℕ) : Prop :=
  ∀ T : Finset U, T.Nonempty → T.card ≤ K →
    Fintype.card Seed * T.card < 2 * (hashNeighborhood h T).card

open scoped Classical in
/-- **Double-counting bound for unique neighbors:** in the seed-tagged bipartite graph of `h` on
`T`, twice the neighborhood size is at most the total number of incident edges `|Seed| * |T|` plus
the number of isolated `(x, s)` pairs. -/
theorem two_mul_card_hashNeighborhood_le {Seed U W : Type*} [Fintype Seed] [DecidableEq Seed]
    [DecidableEq W] (h : Seed → U → W) (T : Finset U) :
    2 * (hashNeighborhood h T).card ≤
      Fintype.card Seed * T.card +
        ((T ×ˢ (Finset.univ : Finset Seed)).filter
          fun p : U × Seed => IsIsolatedIn h T p.1 p.2).card := by
  classical
  let E : Finset (U × Seed) := T ×ˢ (Finset.univ : Finset Seed)
  let f : U × Seed → Seed × W := fun p => (p.2, h p.2 p.1)
  let N : Finset (Seed × W) := E.image f
  let fiber : Seed × W → Finset (U × Seed) := fun v => E.filter fun p => f p = v
  let S₁ : Finset (Seed × W) := N.filter fun v => (fiber v).card = 1
  let uniq : Finset (U × Seed) := E.filter fun p => IsIsolatedIn h T p.1 p.2
  have hsum_deg : ∑ v ∈ N, (fiber v).card = E.card := by
    simpa [N, fiber] using (Finset.card_eq_sum_card_fiberwise (f := f) (s := E) (t := N)
      fun p hp => Finset.mem_image_of_mem f hp).symm
  have hpoint : ∀ v ∈ N, 2 ≤ (fiber v).card + if v ∈ S₁ then 1 else 0 := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    have hpos : 1 ≤ (fiber (f p)).card :=
      Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    by_cases h1 : (fiber (f p)).card = 1
    · have hmem : f p ∈ S₁ := Finset.mem_filter.mpr ⟨hv, h1⟩
      simp [h1, hmem]
    · have hge2 : 2 ≤ (fiber (f p)).card := by omega
      omega
  have h2N : 2 * N.card ≤ E.card + S₁.card := by
    calc 2 * N.card = ∑ _v ∈ N, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ N, ((fiber v).card + if v ∈ S₁ then 1 else 0) := Finset.sum_le_sum hpoint
      _ = (∑ v ∈ N, (fiber v).card) + ∑ v ∈ N, if v ∈ S₁ then 1 else 0 := Finset.sum_add_distrib
      _ = E.card + S₁.card := by
        rw [hsum_deg]
        congr 1
        rw [Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
  have hS₁_sub : S₁ ⊆ uniq.image f := by
    intro v hv
    obtain ⟨_, hcard1⟩ := Finset.mem_filter.mp hv
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard1
    have hp_mem : p ∈ fiber v := by rw [hp]; exact Finset.mem_singleton_self p
    obtain ⟨hpE, hfp⟩ := Finset.mem_filter.mp hp_mem
    have hiso : IsIsolatedIn h T p.1 p.2 := by
      intro z hz hhz
      have hz_mem : (z, p.2) ∈ fiber v := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz, Finset.mem_univ _⟩, ?_⟩
        simpa [f, hhz] using hfp
      rw [hp, Finset.mem_singleton] at hz_mem
      exact congrArg Prod.fst hz_mem
    exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpE, hiso⟩, hfp⟩
  have hS₁_le : S₁.card ≤ uniq.card :=
    (Finset.card_le_card hS₁_sub).trans Finset.card_image_le
  have hEcard : E.card = Fintype.card Seed * T.card := by
    simp [E, Finset.card_product, mul_comm]
  have hNeq : N = hashNeighborhood h T := rfl
  have huniq : uniq =
      (T ×ˢ (Finset.univ : Finset Seed)).filter
        fun p : U × Seed => IsIsolatedIn h T p.1 p.2 := by
    congr 1
  rw [← hNeq, ← huniq, ← hEcard]
  omega

/-- Every unique-neighbor bipartite extractor is a collision-avoiding hash family: every nonempty
target set of size at most `K` has a uniquely hashed witness. -/
theorem IsUniqueNeighborExpander.isCollisionAvoiding {Seed U W : Type*} [Fintype Seed]
    [DecidableEq Seed] [DecidableEq W] {h : Seed → U → W} {K : ℕ}
    (hexp : IsUniqueNeighborExpander h K) : IsCollisionAvoiding h K := by
  classical
  intro T hTne hTcard
  have h1 := hexp T hTne hTcard
  have h2 := two_mul_card_hashNeighborhood_le h T
  have hpos : 0 < ((T ×ˢ (Finset.univ : Finset Seed)).filter
      fun p : U × Seed => IsIsolatedIn h T p.1 p.2).card := by omega
  obtain ⟨⟨x, s⟩, hxs⟩ := Finset.card_pos.mp hpos
  obtain ⟨hmem, hiso⟩ := Finset.mem_filter.mp hxs
  exact ⟨x, (Finset.mem_product.mp hmem).1, s, hiso⟩

/-- **Two-universal hashing isolates every member of a small target set:** for any two-universal
hash family with `|T| ≤ |Output|`, every element `x ∈ T` admits a seed isolating it inside `T`. -/
theorem IsTwoUniversal.exists_isolatedIn {Seed Input Output : Type*} [Finite Seed]
    [Fintype Output] {seed : PMF Seed} {hash : Seed → Input → Output}
    (hhash : Cslib.Probability.IsTwoUniversal seed hash) {T : Finset Input} {x : Input}
    (hx : x ∈ T) (hcard : T.card ≤ Fintype.card Output) :
    ∃ s : Seed, IsIsolatedIn hash T x s := by
  classical
  let _ := Fintype.ofFinite Seed
  by_contra hno
  unfold IsIsolatedIn at hno
  push Not at hno
  have hall : ∀ s : Seed, ∃ z ∈ T, z ≠ x ∧ hash s z = hash s x := by
    intro s
    obtain ⟨z, hz, heq, hne⟩ := hno s
    exact ⟨z, hz, hne, heq⟩
  have hsum : (∑ s : Seed,
      if ∃ z ∈ T, z ≠ x ∧ hash s z = hash s x then (seed s).toReal else 0) = 1 := by
    simp only [hall, ↓reduceIte]
    exact Cslib.Probability.PMF.sum_toReal seed
  have hbound := hhash.collision_with_set_le T x
  rw [hsum] at hbound
  have herase : (T.erase x).card < Fintype.card Output := by
    have hpos : 0 < T.card := Finset.card_pos.mpr ⟨x, hx⟩
    rw [Finset.card_erase_of_mem hx]
    omega
  have hout_pos : (0 : ℝ) < Fintype.card Output := by
    exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le _) herase
  have hlt : ((T.erase x).card : ℝ) / Fintype.card Output < 1 := by
    rw [div_lt_one hout_pos]
    exact_mod_cast herase
  linarith

/-- Explicit Boolean linear hashing (`Cslib.BitString.LinearHash.hash`) isolates every element of
any target set `T ⊆ BitString n` of size at most `2 ^ m`. -/
theorem linearHash_exists_isolatedIn (n m : ℕ) {T : Finset (BitString n)} {x : BitString n}
    (hx : x ∈ T) (hcard : T.card ≤ 2 ^ m) :
    ∃ rows : Fin m → BitString n, IsIsolatedIn Cslib.BitString.LinearHash.hash T x rows := by
  refine IsTwoUniversal.exists_isolatedIn (Cslib.BitString.LinearHash.isTwoUniversal n m) hx ?_
  simpa using hcard

/-- Explicit Boolean Toeplitz hashing (`Cslib.Probability.toeplitzHash`) isolates every element of
any target set `T ⊆ BitString n` of size at most `2 ^ m`. -/
theorem toeplitzHash_exists_isolatedIn (n m : ℕ) {T : Finset (BitString n)} {x : BitString n}
    (hx : x ∈ T) (hcard : T.card ≤ 2 ^ m) :
    ∃ seed : (Fin (m + n - 1) → Bool) × BitString m,
      IsIsolatedIn (Cslib.Probability.toeplitzHash :
        (Fin (m + n - 1) → Bool) × BitString m → BitString n → BitString m) T x seed := by
  refine IsTwoUniversal.exists_isolatedIn
    (Cslib.Probability.IsPairwiseIndependentHash.isTwoUniversal
      (Cslib.BitString.isPairwiseIndependentHash_toeplitzHash_bool (m := m) (n := n))) hx ?_
  simpa using hcard

/-! ### Probabilistic existence of small-seed unique-neighbor bipartite extractors -/

private lemma nat_choose_le_pow_div_factorial_real (m r : ℕ) :
    (m.choose r : ℝ) ≤ (m : ℝ) ^ r / (r.factorial : ℝ) := by
  have hnat : r.factorial * m.choose r ≤ m ^ r := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow m r
  have hreal : (r.factorial : ℝ) * (m.choose r : ℝ) ≤ (m : ℝ) ^ r := by exact_mod_cast hnat
  have hpos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  rw [le_div_iff₀ hpos]
  linarith

private lemma nat_choose_le_pow_real (m r : ℕ) : (m.choose r : ℝ) ≤ (m : ℝ) ^ r := by
  have h := nat_choose_le_pow_div_factorial_real m r
  have h1 : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  exact h.trans (div_le_self (by positivity) h1)

private lemma pow_div_factorial_le_three_pow (r : ℕ) :
    (r : ℝ) ^ r / (r.factorial : ℝ) ≤ (3 : ℝ) ^ r := by
  have hsum := Real.sum_le_exp_of_nonneg (x := (r : ℝ)) (Nat.cast_nonneg r) (r + 1)
  have hterm : (r : ℝ) ^ r / (r.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (r + 1), (r : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i => (r : ℝ) ^ i / (i.factorial : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self r))
  have hexp : Real.exp (r : ℝ) ≤ (3 : ℝ) ^ r := by
    have h1 : Real.exp (r : ℝ) = (Real.exp 1) ^ r := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [h1]
    have he3 : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9
      linarith
    exact pow_le_pow_left₀ (Real.exp_pos 1).le he3 r
  exact (hterm.trans hsum).trans hexp

private lemma sum_inv_two_pow_Icc_lt_one (m : ℕ) :
    ∑ a ∈ Finset.Icc 1 m, ((1 : ℝ) / 2) ^ a < 1 := by
  have hsum_eq : ∀ k : ℕ, ∑ a ∈ Finset.Icc 1 k, ((1 : ℝ) / 2) ^ a = 1 - ((1 : ℝ) / 2) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [Finset.sum_Icc_succ_top (by omega), ihk]
      ring
  rw [hsum_eq m]
  have hpos : (0 : ℝ) < ((1 : ℝ) / 2) ^ m := by positivity
  linarith

private lemma card_filter_maps_into_box {U : Type*} [Fintype U] [DecidableEq U]
    {D M : ℕ} (T : Finset U) (B : Finset (Fin D × Fin M)) :
    (Finset.univ.filter fun h : Fin D → U → Fin M =>
      ∀ x ∈ T, ∀ s : Fin D, (s, h s x) ∈ B).card =
      (∏ s : Fin D, (Finset.univ.filter fun w : Fin M => (s, w) ∈ B).card) ^ T.card *
        M ^ (D * (Fintype.card U - T.card)) := by
  classical
  let Bslice : Fin D → Finset (Fin M) := fun s => Finset.univ.filter fun w : Fin M => (s, w) ∈ B
  let LHS := {h : Fin D → U → Fin M // ∀ x ∈ T, ∀ s : Fin D, (s, h s x) ∈ B}
  let RHS := ((s : Fin D) → (x : {u : U // u ∈ T}) → {w : Fin M // w ∈ Bslice s}) ×
    ((s : Fin D) → (x : {u : U // u ∉ T}) → Fin M)
  let e : LHS ≃ RHS :=
    { toFun := fun ⟨h, hh⟩ =>
        (fun s x => ⟨h s x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh x.1 x.2 s⟩⟩,
          fun s x => h s x.1)
      invFun := fun ⟨f₁, f₂⟩ =>
        ⟨fun s u => if hu : u ∈ T then (f₁ s ⟨u, hu⟩).1 else f₂ s ⟨u, hu⟩,
          fun x hx s => by
            simp only [hx, ↓reduceDIte]
            exact (Finset.mem_filter.mp (f₁ s ⟨x, hx⟩).2).2⟩
      left_inv := fun ⟨h, _⟩ => by
        apply Subtype.ext
        funext s u
        by_cases hu : u ∈ T <;> simp [hu]
      right_inv := fun ⟨f₁, f₂⟩ => by
        ext s x
        · simp [x.2]
        · simp [x.2] }
  have hcard_lhs : (Finset.univ.filter fun h : Fin D → U → Fin M =>
      ∀ x ∈ T, ∀ s : Fin D, (s, h s x) ∈ B).card = Fintype.card LHS := by
    rw [Fintype.card_subtype]
  rw [hcard_lhs, Fintype.card_congr e]
  simp only [RHS, Fintype.card_prod, Fintype.card_pi, Fintype.card_coe, Fintype.card_fin]
  congr 1
  · simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← Finset.prod_pow, Bslice]
  · simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← pow_mul]
    congr 1
    have hcomp : Fintype.card {u : U // u ∉ T} = Fintype.card U - T.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    rw [hcomp, mul_comm]

private lemma sum_card_slice_eq {D M : ℕ} (B : Finset (Fin D × Fin M)) :
    ∑ s : Fin D, (Finset.univ.filter fun w : Fin M => (s, w) ∈ B).card = B.card := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := B)
    (t := (Finset.univ : Finset (Fin D))) (fun _ _ => Finset.mem_univ _)
  rw [h]
  refine Finset.sum_congr rfl fun s _ => ?_
  refine Finset.card_bij (fun w _ => (s, w)) ?_ ?_ ?_
  · intro w hw
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).2, rfl⟩
  · intro w₁ _ w₂ _ heq
    exact (Prod.mk.inj heq).2
  · intro p hp
    rcases p with ⟨s', w⟩
    obtain ⟨hpB, hp1⟩ := Finset.mem_filter.mp hp
    simp only at hp1
    subst hp1
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpB⟩, rfl⟩

private lemma prod_rpow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma prod_nat_le_div_pow {D : ℕ} (hD : 0 < D) (b : Fin D → ℕ) {S : ℕ}
    (hsum : ∑ s : Fin D, b s = S) :
    (∏ s : Fin D, (b s : ℝ)) ≤ ((S : ℝ) / D) ^ D := by
  have hDreal : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hw_sum : ∑ _s : Fin D, (D : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hDreal.ne']
  have ham := Real.geom_mean_le_arith_mean_weighted (s := Finset.univ)
    (w := fun _ : Fin D => (D : ℝ)⁻¹) (z := fun s : Fin D => (b s : ℝ))
    (fun _ _ => by positivity) hw_sum (fun _ _ => Nat.cast_nonneg _)
  have hlhs : ∏ s : Fin D, (b s : ℝ) ^ (D : ℝ)⁻¹ =
      (∏ s : Fin D, (b s : ℝ)) ^ (D : ℝ)⁻¹ :=
    (prod_rpow_eq Finset.univ (fun s => (b s : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (D : ℝ)⁻¹).symm
  have hrhs : ∑ s : Fin D, (D : ℝ)⁻¹ * (b s : ℝ) = (S : ℝ) / D := by
    rw [← Finset.mul_sum, ← Nat.cast_sum, hsum, div_eq_inv_mul]
  rw [hlhs, hrhs] at ham
  have hpow := pow_le_pow_left₀ (by positivity) ham D
  have hcancel : ((∏ s : Fin D, (b s : ℝ)) ^ (D : ℝ)⁻¹) ^ D = ∏ s : Fin D, (b s : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _),
      inv_mul_cancel₀ hDreal.ne', Real.rpow_one]
  rwa [hcancel] at hpow

/-- **Existence of small-seed unique-neighbor bipartite extractors (collision-avoidance hash
families):** for every `n` and `k`, there exists a hash family
`h : Fin (2 * (n + 4)) → BitString n → Fin (8 * 2 ^ k)` (seed length `O(log n)`, output length
`k + 3`) satisfying `IsUniqueNeighborExpander h (2 ^ k)`, and hence `IsCollisionAvoiding h (2 ^ k)`.
-/
theorem exists_isUniqueNeighborExpander (n k : ℕ) :
    ∃ h : Fin (2 * (n + 4)) → BitString n → Fin (8 * 2 ^ k),
      IsUniqueNeighborExpander h (2 ^ k) := by
  classical
  let d : ℕ := n + 4
  let D : ℕ := 2 * d
  let M : ℕ := 8 * 2 ^ k
  let H := Fin D → BitString n → Fin M
  let Bad : Finset H := Finset.univ.filter fun h => ¬ IsUniqueNeighborExpander h (2 ^ k)
  let BadAt : ℕ → Finset H := fun a =>
    ((Finset.univ : Finset (BitString n)).powersetCard a).biUnion fun T =>
      ((Finset.univ : Finset (Fin D × Fin M)).powersetCard (d * a)).biUnion fun B =>
        Finset.univ.filter fun h : H => ∀ x ∈ T, ∀ s : Fin D, (s, h s x) ∈ B
  have hBad_sub : Bad ⊆ (Finset.Icc 1 (min (2 ^ k) (2 ^ n))).biUnion BadAt := by
    intro h hh
    have hnot : ¬ IsUniqueNeighborExpander h (2 ^ k) := (Finset.mem_filter.mp hh).2
    unfold IsUniqueNeighborExpander at hnot
    push Not at hnot
    obtain ⟨T, hTne, hTle, hexp⟩ := hnot
    let a := T.card
    have ha1 : 1 ≤ a := Finset.card_pos.mpr hTne
    have han : a ≤ 2 ^ n := by
      have := Finset.card_le_univ T
      simpa using this
    have ha_mem : a ∈ Finset.Icc 1 (min (2 ^ k) (2 ^ n)) :=
      Finset.mem_Icc.mpr ⟨ha1, le_min hTle han⟩
    have hN_le : (hashNeighborhood h T).card ≤ d * a := by
      have : 2 * (hashNeighborhood h T).card ≤ 2 * (d * a) := by
        simpa [D, a, mul_assoc] using hexp
      omega
    have hda_le : d * a ≤ (Finset.univ : Finset (Fin D × Fin M)).card := by
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      have h1 : a ≤ M := hTle.trans (by omega)
      have h2 : d ≤ D := by omega
      exact Nat.mul_le_mul h2 h1
    obtain ⟨B, hsubB, hBcard⟩ := Finset.exists_superset_card_eq hN_le hda_le
    refine Finset.mem_biUnion.mpr ⟨a, ha_mem, Finset.mem_biUnion.mpr ⟨T, ?_, ?_⟩⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩
    · refine Finset.mem_biUnion.mpr ⟨B, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hBcard⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx s => hsubB ?_⟩⟩
      exact Finset.mem_image.mpr ⟨(x, s), Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩
  have hHcard : (Fintype.card H : ℝ) = (M : ℝ) ^ (D * 2 ^ n) := by
    have : Fintype.card H = M ^ (D * 2 ^ n) := by
      simp only [H, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul, mul_comm]
    exact_mod_cast this
  have hBadAt_le : ∀ a ∈ Finset.Icc 1 (min (2 ^ k) (2 ^ n)),
      ((BadAt a).card : ℝ) ≤ (Fintype.card H : ℝ) * ((1 : ℝ) / 2) ^ a := by
    intro a ha
    obtain ⟨ha1, hamax⟩ := Finset.mem_Icc.mp ha
    have hak : a ≤ 2 ^ k := hamax.trans (min_le_left _ _)
    have han : a ≤ 2 ^ n := hamax.trans (min_le_right _ _)
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have hDpos : 0 < D := by omega
    have hbox : ∀ (T : Finset (BitString n)), T.card = a →
        ∀ (B : Finset (Fin D × Fin M)), B.card = d * a →
          ((Finset.univ.filter fun h : H => ∀ x ∈ T, ∀ s : Fin D, (s, h s x) ∈ B).card : ℝ) ≤
            (Fintype.card H : ℝ) * ((a : ℝ) / (2 * M)) ^ (D * a) := by
      intro T hT B hB
      rw [card_filter_maps_into_box T B, hT]
      have hprod_le : (∏ s : Fin D,
          ((Finset.univ.filter fun w : Fin M => (s, w) ∈ B).card : ℝ)) ≤
          ((a : ℝ) / 2) ^ D := by
        have h1 := prod_nat_le_div_pow hDpos
          (fun s => (Finset.univ.filter fun w : Fin M => (s, w) ∈ B).card)
          ((sum_card_slice_eq B).trans hB)
        have hdiv : ((d * a : ℕ) : ℝ) / (D : ℝ) = (a : ℝ) / 2 := by
          push_cast [D]
          have hdpos : (d : ℝ) ≠ 0 := by positivity
          field_simp [hdpos]
        rwa [hdiv] at h1
      have hcard_bs : Fintype.card (BitString n) = 2 ^ n := by simp
      rw [hcard_bs, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_prod]
      have hsplit : (Fintype.card H : ℝ) =
          (M : ℝ) ^ (D * a) * (M : ℝ) ^ (D * (2 ^ n - a)) := by
        rw [hHcard, ← pow_add, ← mul_add, Nat.add_sub_of_le han]
      rw [hsplit]
      have h1 : (∏ s : Fin D,
          ((Finset.univ.filter fun w : Fin M => (s, w) ∈ B).card : ℝ)) ^ a ≤
          (((a : ℝ) / 2) ^ D) ^ a :=
        pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) hprod_le a
      have h2 : (((a : ℝ) / 2) ^ D) ^ a = (M : ℝ) ^ (D * a) * ((a : ℝ) / (2 * M)) ^ (D * a) := by
        rw [← pow_mul, ← mul_pow]
        congr 1
        field_simp [hMpos.ne']
      calc (∏ s : Fin D, ((Finset.univ.filter fun w : Fin M => (s, w) ∈ B).card : ℝ)) ^ a *
            (M : ℝ) ^ (D * (2 ^ n - a))
          ≤ (((a : ℝ) / 2) ^ D) ^ a * (M : ℝ) ^ (D * (2 ^ n - a)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (M : ℝ) ^ (D * a) * (M : ℝ) ^ (D * (2 ^ n - a)) * ((a : ℝ) / (2 * M)) ^ (D * a) := by
            rw [h2]; ring
    have hcard_union : ((BadAt a).card : ℝ) ≤
        ((2 ^ n).choose a : ℝ) * ((D * M).choose (d * a) : ℝ) *
          ((Fintype.card H : ℝ) * ((a : ℝ) / (2 * M)) ^ (D * a)) := by
      have hstep1 : (BadAt a).card ≤
          ∑ T ∈ (Finset.univ : Finset (BitString n)).powersetCard a,
            ∑ B ∈ (Finset.univ : Finset (Fin D × Fin M)).powersetCard (d * a),
              (Finset.univ.filter fun h : H => ∀ x ∈ T, ∀ s : Fin D, (s, h s x) ∈ B).card := by
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun T _ => Finset.card_biUnion_le)
      have hstep1R : ((BadAt a).card : ℝ) ≤
          ∑ T ∈ (Finset.univ : Finset (BitString n)).powersetCard a,
            ∑ B ∈ (Finset.univ : Finset (Fin D × Fin M)).powersetCard (d * a),
              ((Finset.univ.filter fun h : H =>
                ∀ x ∈ T, ∀ s : Fin D, (s, h s x) ∈ B).card : ℝ) := by
        exact_mod_cast hstep1
      refine hstep1R.trans ?_
      have hstep2 : ∑ T ∈ (Finset.univ : Finset (BitString n)).powersetCard a,
          ∑ B ∈ (Finset.univ : Finset (Fin D × Fin M)).powersetCard (d * a),
            ((Finset.univ.filter fun h : H =>
              ∀ x ∈ T, ∀ s : Fin D, (s, h s x) ∈ B).card : ℝ) ≤
          ∑ _T ∈ (Finset.univ : Finset (BitString n)).powersetCard a,
            ∑ _B ∈ (Finset.univ : Finset (Fin D × Fin M)).powersetCard (d * a),
              ((Fintype.card H : ℝ) * ((a : ℝ) / (2 * M)) ^ (D * a)) := by
        refine Finset.sum_le_sum fun T hT => Finset.sum_le_sum fun B hB => ?_
        exact hbox T (Finset.mem_powersetCard.mp hT).2 B (Finset.mem_powersetCard.mp hB).2
      refine hstep2.trans ?_
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
      exact le_of_eq (by ring)
    refine hcard_union.trans ?_
    let r : ℕ := d * a
    have hDr : D * a = 2 * r := by dsimp only [D, r]; ring
    have hch1 : ((2 ^ n).choose a : ℝ) ≤ ((2 : ℝ) ^ n) ^ a := by
      simpa using nat_choose_le_pow_real (2 ^ n) a
    have hch2 : ((D * M).choose r : ℝ) ≤ (D * M : ℝ) ^ r / (r.factorial : ℝ) := by
      simpa using nat_choose_le_pow_div_factorial_real (D * M) r
    have hbase : (2 : ℝ) ^ n * (3 * (a : ℝ) / (2 * M)) ^ d ≤ (1 : ℝ) / 2 := by
      have hfrac : 3 * (a : ℝ) / (2 * M) ≤ (1 : ℝ) / 4 := by
        have haR : (a : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hak
        have hMR : (M : ℝ) = 8 * (2 : ℝ) ^ k := by dsimp [M]; push_cast; ring
        rw [div_le_iff₀ (by positivity)]
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
      have hpow_le : (3 * (a : ℝ) / (2 * M)) ^ d ≤ ((1 : ℝ) / 4) ^ d :=
        pow_le_pow_left₀ (by positivity) hfrac d
      have hcalc : (2 : ℝ) ^ n * ((1 : ℝ) / 4) ^ d ≤ (1 : ℝ) / 2 := by
        have h4 : ((1 : ℝ) / 4) ^ d = ((2 : ℝ) ^ (2 * d))⁻¹ := by
          rw [one_div, inv_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
        rw [h4, show 2 * d = n + (n + 8) by omega, pow_add, mul_inv, ← mul_assoc,
          mul_inv_cancel₀ (by positivity : ((2 : ℝ) ^ n) ≠ 0), one_mul]
        rw [one_div]
        refine inv_anti₀ (by positivity) ?_
        have h28 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (n + 8) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        simpa using h28
      exact (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans hcalc
    have hmid : ((D * M : ℝ) ^ r / (r.factorial : ℝ)) * ((a : ℝ) / (2 * M)) ^ (2 * r) =
        ((r : ℝ) ^ r / (r.factorial : ℝ)) * ((a : ℝ) / (2 * M)) ^ r := by
      have hDM : (D * M : ℝ) * ((a : ℝ) / (2 * M)) = (r : ℝ) := by
        dsimp only [D, r]
        push_cast
        field_simp [hMpos.ne']
      rw [show 2 * r = r + r by ring, pow_add, div_mul_eq_mul_div, ← mul_assoc, ← mul_pow, hDM,
        div_mul_eq_mul_div]
    have hprod_bound : ((2 ^ n).choose a : ℝ) * ((D * M).choose r : ℝ) *
        ((a : ℝ) / (2 * M)) ^ (D * a) ≤ ((1 : ℝ) / 2) ^ a := by
      rw [hDr]
      calc ((2 ^ n).choose a : ℝ) * ((D * M).choose r : ℝ) * ((a : ℝ) / (2 * M)) ^ (2 * r)
          ≤ ((2 : ℝ) ^ n) ^ a * ((D * M : ℝ) ^ r / (r.factorial : ℝ)) *
              ((a : ℝ) / (2 * M)) ^ (2 * r) := by
            gcongr
        _ = ((2 : ℝ) ^ n) ^ a *
              (((D * M : ℝ) ^ r / (r.factorial : ℝ)) * ((a : ℝ) / (2 * M)) ^ (2 * r)) := by ring
        _ = ((2 : ℝ) ^ n) ^ a *
              (((r : ℝ) ^ r / (r.factorial : ℝ)) * ((a : ℝ) / (2 * M)) ^ r) := by rw [hmid]
        _ ≤ ((2 : ℝ) ^ n) ^ a * ((3 : ℝ) ^ r * ((a : ℝ) / (2 * M)) ^ r) := by
            gcongr
            exact pow_div_factorial_le_three_pow r
        _ = ((2 : ℝ) ^ n * (3 * (a : ℝ) / (2 * M)) ^ d) ^ a := by
            rw [← mul_pow, mul_div_assoc', show r = d * a from rfl, pow_mul, ← mul_pow]
        _ ≤ ((1 : ℝ) / 2) ^ a := pow_le_pow_left₀ (by positivity) hbase a
    calc ((2 ^ n).choose a : ℝ) * ((D * M).choose r : ℝ) *
          ((Fintype.card H : ℝ) * ((a : ℝ) / (2 * M)) ^ (D * a))
        = (Fintype.card H : ℝ) *
            (((2 ^ n).choose a : ℝ) * ((D * M).choose r : ℝ) * ((a : ℝ) / (2 * M)) ^ (D * a)) := by
          ring
      _ ≤ (Fintype.card H : ℝ) * ((1 : ℝ) / 2) ^ a :=
          mul_le_mul_of_nonneg_left hprod_bound (Nat.cast_nonneg _)
  have hBad_lt : (Bad.card : ℝ) < (Fintype.card H : ℝ) := by
    have h1 : (Bad.card : ℝ) ≤ ∑ a ∈ Finset.Icc 1 (min (2 ^ k) (2 ^ n)), ((BadAt a).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hBad_sub).trans Finset.card_biUnion_le
    have h2 : ∑ a ∈ Finset.Icc 1 (min (2 ^ k) (2 ^ n)), ((BadAt a).card : ℝ) ≤
        (Fintype.card H : ℝ) * ∑ a ∈ Finset.Icc 1 (min (2 ^ k) (2 ^ n)), ((1 : ℝ) / 2) ^ a := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hBadAt_le
    have hHpos : (0 : ℝ) < (Fintype.card H : ℝ) := by
      rw [hHcard]
      positivity
    calc (Bad.card : ℝ)
        ≤ (Fintype.card H : ℝ) *
            ∑ a ∈ Finset.Icc 1 (min (2 ^ k) (2 ^ n)), ((1 : ℝ) / 2) ^ a := h1.trans h2
      _ < (Fintype.card H : ℝ) * 1 :=
          mul_lt_mul_of_pos_left (sum_inv_two_pow_Icc_lt_one _) hHpos
      _ = (Fintype.card H : ℝ) := mul_one _
  have hBad_lt_nat : Bad.card < (Finset.univ : Finset H).card := by
    rw [Finset.card_univ]
    exact_mod_cast hBad_lt
  obtain ⟨h, _, hhnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hBad_lt_nat
  refine ⟨h, ?_⟩
  by_contra hfail
  exact hhnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfail⟩)

/-- For every `n` and `k`, there exists a collision-avoiding hash family with `2 * (n + 4)` seeds
and `8 * 2 ^ k` outputs: every nonempty target set of size at most `2 ^ k` has a uniquely hashed
witness. -/
theorem exists_isCollisionAvoiding (n k : ℕ) :
    ∃ h : Fin (2 * (n + 4)) → BitString n → Fin (8 * 2 ^ k),
      IsCollisionAvoiding h (2 ^ k) :=
  let ⟨h, hh⟩ := exists_isUniqueNeighborExpander n k
  ⟨h, hh.isCollisionAvoiding⟩

/-! ### Halving expanders and online bipartite matching extractors -/

open scoped Classical in
/-- A `D`-regular bipartite graph `h : Fin D → U → W` is a **`(K, L)`-halving expander** if
whenever at most `K` right vertices are occupied (`B.card ≤ K`), at most `L` left vertices have
all `D` of their neighbors trapped inside `B`. -/
def IsHalvingExpander {U W : Type*} [Fintype U] [Fintype W] {D : ℕ}
    (h : Fin D → U → W) (K L : ℕ) : Prop :=
  ∀ B : Finset W, B.card ≤ K →
    (Finset.univ.filter fun x : U => ∀ s : Fin D, h s x ∈ B).card ≤ L

/-- **Elementary counting existence of halving expanders:** for all `n` and `j ≥ 1`, there exists
a `(2 ^ j, 2 ^ (j - 1))`-halving expander from `Fin (2 ^ n)` to `Fin (4 * 2 ^ j)` of left degree
`n + 5`. -/
theorem exists_isHalvingExpander_fin (n j : ℕ) (hj : 1 ≤ j) :
    ∃ h : Fin (n + 5) → Fin (2 ^ n) → Fin (4 * 2 ^ j),
      IsHalvingExpander h (2 ^ j) (2 ^ (j - 1)) := by
  classical
  let D : ℕ := n + 5
  let K : ℕ := 2 ^ j
  let L : ℕ := 2 ^ (j - 1)
  let M : ℕ := 4 * K
  let N : ℕ := 2 ^ n
  by_cases hLN : N ≤ L
  · refine ⟨fun _ _ => ⟨0, by positivity⟩, fun B _ => ?_⟩
    exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; exact hLN)
  · have hL1_le_N : L + 1 ≤ N := by omega
    let H := Fin D → Fin N → Fin M
    let Bad : Finset H := Finset.univ.filter fun h => ¬ IsHalvingExpander h K L
    let BadSet : Finset H :=
      ((Finset.univ : Finset (Fin N)).powersetCard (L + 1)).biUnion fun A =>
        ((Finset.univ : Finset (Fin M)).powersetCard K).biUnion fun B =>
          Finset.univ.filter fun h : H => ∀ x ∈ A, ∀ s : Fin D, h s x ∈ B
    have hBad_sub : Bad ⊆ BadSet := by
      intro h hh
      have hnot : ¬ IsHalvingExpander h K L := (Finset.mem_filter.mp hh).2
      unfold IsHalvingExpander at hnot
      push Not at hnot
      obtain ⟨B₀, hB₀card, hAgt⟩ := hnot
      have hK_le_M : K ≤ (Finset.univ : Finset (Fin M)).card := by
        simp only [Finset.card_univ, Fintype.card_fin]
        dsimp [M]
        omega
      obtain ⟨B, hB₀sub, hBcard⟩ := Finset.exists_superset_card_eq hB₀card hK_le_M
      obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hAgt)
      refine Finset.mem_biUnion.mpr ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAcard⟩,
        Finset.mem_biUnion.mpr ⟨B, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hBcard⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx s => ?_⟩⟩⟩
      have hx' : ∀ s : Fin D, h s x ∈ B₀ := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hAsub hx
      exact hB₀sub (hx' s)
    have hbox_card : ∀ (A : Finset (Fin N)), A.card = L + 1 →
        ∀ (B : Finset (Fin M)), B.card = K →
          (Finset.univ.filter fun h : H => ∀ x ∈ A, ∀ s : Fin D, h s x ∈ B).card =
            K ^ (D * (L + 1)) * M ^ (D * (N - (L + 1))) := by
      intro A hA B hB
      let Bbox : Finset (Fin D × Fin M) := (Finset.univ : Finset (Fin D)) ×ˢ B
      have hbox := card_filter_maps_into_box A Bbox
      rw [hA, Fintype.card_fin] at hbox
      have heq : (Finset.univ.filter fun h : H => ∀ x ∈ A, ∀ s : Fin D, h s x ∈ B).card =
          (∏ s : Fin D, (Finset.univ.filter fun w : Fin M => (s, w) ∈ Bbox).card) ^ (L + 1) *
            M ^ (D * (N - (L + 1))) := by
        rw [← hbox]
        congr 1
        ext h
        simp [Bbox]
      rw [heq]
      congr 1
      have hslice : ∀ s : Fin D,
          (Finset.univ.filter fun w : Fin M => (s, w) ∈ Bbox).card = K := by
        intro s
        have : (Finset.univ.filter fun w : Fin M => (s, w) ∈ Bbox) = B := by
          ext w; simp [Bbox]
        rw [this, hB]
      simp [hslice, Finset.prod_const, ← pow_mul]
    have hBad_card : Bad.card ≤
        N.choose (L + 1) * M.choose K * (K ^ (D * (L + 1)) * M ^ (D * (N - (L + 1)))) := by
      calc Bad.card ≤ BadSet.card := Finset.card_le_card hBad_sub
        _ ≤ ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard (L + 1),
              ∑ B ∈ (Finset.univ : Finset (Fin M)).powersetCard K,
                (Finset.univ.filter fun h : H => ∀ x ∈ A, ∀ s : Fin D, h s x ∈ B).card :=
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
        _ = ∑ _A ∈ (Finset.univ : Finset (Fin N)).powersetCard (L + 1),
              ∑ _B ∈ (Finset.univ : Finset (Fin M)).powersetCard K,
                (K ^ (D * (L + 1)) * M ^ (D * (N - (L + 1)))) := by
            refine Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun B hB =>
              hbox_card A (Finset.mem_powersetCard.mp hA).2 B (Finset.mem_powersetCard.mp hB).2
        _ = N.choose (L + 1) * M.choose K * (K ^ (D * (L + 1)) * M ^ (D * (N - (L + 1)))) := by
            simp [Finset.sum_const, Finset.card_powersetCard, mul_assoc]
    have hch1 : N.choose (L + 1) ≤ 2 ^ (n * (L + 1)) := by
      have h1 : N.choose (L + 1) ≤ N ^ (L + 1) := by
        have := Nat.descFactorial_le_pow N (L + 1)
        rw [Nat.descFactorial_eq_factorial_mul_choose] at this
        exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans this
      simpa [N, pow_mul] using h1
    have hch2 : M.choose K ≤ 2 ^ (8 * L) := by
      have hM_eq : M = 8 * L := by
        have hj_eq : 2 ^ j = 2 * 2 ^ (j - 1) := by
          cases j with
          | zero => omega
          | succ j' => simp [pow_succ, mul_comm]
        dsimp [M, K, L]
        omega
      rw [← hM_eq]
      have hsum := Nat.sum_range_choose M
      exact (Finset.single_le_sum (f := fun i => M.choose i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by dsimp [M, K]; omega))).trans hsum.le
    have hcoeff_lt : N.choose (L + 1) * M.choose K < 2 ^ (2 * D * (L + 1)) := by
      have hexp : n * (L + 1) + 8 * L < 2 * D * (L + 1) := by
        have hLpos : 1 ≤ L := Nat.one_le_pow _ _ (by omega)
        dsimp [D]
        nlinarith
      calc N.choose (L + 1) * M.choose K
          ≤ 2 ^ (n * (L + 1)) * 2 ^ (8 * L) := Nat.mul_le_mul hch1 hch2
        _ = 2 ^ (n * (L + 1) + 8 * L) := (pow_add 2 _ _).symm
        _ < 2 ^ (2 * D * (L + 1)) := Nat.pow_lt_pow_right (by omega) hexp
    have hHcard : Fintype.card H =
        2 ^ (2 * D * (L + 1)) * (K ^ (D * (L + 1)) * M ^ (D * (N - (L + 1)))) := by
      have h1 : Fintype.card H = M ^ (D * N) := by
        simp [H, ← pow_mul, mul_comm]
      rw [h1, show D * N = D * (L + 1) + D * (N - (L + 1)) by
        rw [← mul_add, Nat.add_sub_of_le hL1_le_N], pow_add]
      have hMpow : M ^ (D * (L + 1)) = 2 ^ (2 * D * (L + 1)) * K ^ (D * (L + 1)) := by
        dsimp [M]
        rw [mul_pow, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, mul_assoc]
      rw [hMpow, mul_assoc]
    have hpos_tail : 0 < K ^ (D * (L + 1)) * M ^ (D * (N - (L + 1))) := by positivity
    have hBad_lt : Bad.card < (Finset.univ : Finset H).card := by
      rw [Finset.card_univ, hHcard]
      exact hBad_card.trans_lt (Nat.mul_lt_mul_of_pos_right hcoeff_lt hpos_tail)
    obtain ⟨h, _, hhnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hBad_lt
    refine ⟨h, ?_⟩
    by_contra hfail
    exact hhnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfail⟩)

/-- **Greedy online single-layer matching step:** given a left vertex `x`, match `x` to its first
unoccupied neighbor `g s x` in `Fin D`, or route `x` to the overflow stream if all `D` neighbors
are already occupied. -/
def greedyLayerMatchStep {U W : Type*} [DecidableEq W] {D : ℕ}
    (g : Fin D → U → W) (state : List (U × Fin D × W) × List U × List W) (x : U) :
    List (U × Fin D × W) × List U × List W :=
  match (List.finRange D).find? (fun s => decide (g s x ∉ state.2.2)) with
  | some s => (state.1 ++ [(x, s, g s x)], state.2.1, state.2.2 ++ [g s x])
  | none => (state.1, state.2.1 ++ [x], state.2.2)

/-- **Greedy online single-layer matching:** processes an online stream `xs` from left to right,
returning `(matched, overflow)`. -/
def greedyLayerMatch {U W : Type*} [DecidableEq W] {D : ℕ}
    (g : Fin D → U → W) (xs : List U) : List (U × Fin D × W) × List U :=
  let st := xs.foldl (greedyLayerMatchStep g) ([], [], [])
  (st.1, st.2.1)

private lemma greedyLayerMatchStep_prefix {U W : Type*} [DecidableEq W] {D : ℕ}
    (g : Fin D → U → W) (st : List (U × Fin D × W) × List U × List W) (x : U) :
    st.1 <+: (greedyLayerMatchStep g st x).1 ∧
      st.2.1 <+: (greedyLayerMatchStep g st x).2.1 ∧
      st.2.2 <+: (greedyLayerMatchStep g st x).2.2 := by
  unfold greedyLayerMatchStep
  cases (List.finRange D).find? (fun s => decide (g s x ∉ st.2.2)) with
  | none => exact ⟨List.prefix_refl _, List.prefix_append _ _, List.prefix_refl _⟩
  | some s => exact ⟨List.prefix_append _ _, List.prefix_refl _, List.prefix_append _ _⟩

private lemma foldl_greedyLayerMatchStep_prefix {U W : Type*} [DecidableEq W] {D : ℕ}
    (g : Fin D → U → W) (st : List (U × Fin D × W) × List U × List W) (ys : List U) :
    st.1 <+: (ys.foldl (greedyLayerMatchStep g) st).1 ∧
      st.2.1 <+: (ys.foldl (greedyLayerMatchStep g) st).2.1 ∧
      st.2.2 <+: (ys.foldl (greedyLayerMatchStep g) st).2.2 := by
  induction ys generalizing st with
  | nil => exact ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩
  | cons y ys ih =>
    simp only [List.foldl_cons]
    have h1 := greedyLayerMatchStep_prefix g st y
    have h2 := ih (greedyLayerMatchStep g st y)
    exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

/-- **Online prefix consistency of `greedyLayerMatch`:** extending the input stream extends both
the matched list and the overflow stream by appending at the right. -/
theorem greedyLayerMatch_prefix {U W : Type*} [DecidableEq W] {D : ℕ}
    (g : Fin D → U → W) {xs ys : List U} (hpre : xs <+: ys) :
    (greedyLayerMatch g xs).1 <+: (greedyLayerMatch g ys).1 ∧
      (greedyLayerMatch g xs).2 <+: (greedyLayerMatch g ys).2 := by
  obtain ⟨zs, rfl⟩ := hpre
  simp only [greedyLayerMatch, List.foldl_append]
  have h := foldl_greedyLayerMatchStep_prefix g (xs.foldl (greedyLayerMatchStep g) ([], [], [])) zs
  exact ⟨h.1, h.2.1⟩

private structure GreedyStateInv {U W : Type*} {D : ℕ} (g : Fin D → U → W) (xs : List U)
    (st : List (U × Fin D × W) × List U × List W) : Prop where
  used_eq : st.2.2 = st.1.map fun t => t.2.2
  nodup_right : (st.1.map fun t => t.2.2).Nodup
  edges : ∀ t ∈ st.1, g t.2.1 t.1 = t.2.2
  cover : ∀ x ∈ xs, (∃ s w, (x, s, w) ∈ st.1) ∨ x ∈ st.2.1
  sound_left : ∀ t ∈ st.1, t.1 ∈ xs
  sound_ovf : ∀ x ∈ st.2.1, x ∈ xs
  trapped : ∀ x ∈ st.2.1, ∀ s : Fin D, g s x ∈ st.2.2
  len_sum : st.1.length + st.2.1.length = xs.length
  nodup_ovf : xs.Nodup → st.2.1.Nodup

private lemma greedyLayerMatch_inv {U W : Type*} [DecidableEq W] {D : ℕ}
    (g : Fin D → U → W) (xs : List U) :
    GreedyStateInv g xs (xs.foldl (greedyLayerMatchStep g) ([], [], [])) := by
  induction xs using List.reverseRecOn with
  | nil =>
    exact ⟨rfl, List.nodup_nil, fun _ h => by simp at h, fun _ h => by simp at h,
      fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h, rfl,
      fun _ => List.nodup_nil⟩
  | append_singleton xs x ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := xs.foldl (greedyLayerMatchStep g) ([], [], [])
    unfold greedyLayerMatchStep
    cases hfind : (List.finRange D).find? (fun s => decide (g s x ∉ st.2.2)) with
    | some s =>
      have hnotmem : g s x ∉ st.2.2 := by
        have hpred := List.find?_some hfind
        simpa using hpred
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [ih.used_eq]
      · simp only [List.map_append, List.map_cons, List.map_nil]
        rw [List.nodup_append]
        refine ⟨ih.nodup_right, List.nodup_singleton _, fun w hw w' hw' => ?_⟩
        simp only [List.mem_singleton] at hw'
        subst hw'
        intro heq
        exact hnotmem (ih.used_eq ▸ heq ▸ hw)
      · intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · exact ih.edges t ht
        · simp only [List.mem_singleton] at ht
          subst ht; rfl
      · intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · rcases ih.cover u hu with ⟨s', w', hsw⟩ | hovf
          · exact .inl ⟨s', w', List.mem_append_left _ hsw⟩
          · exact .inr hovf
        · simp only [List.mem_singleton] at hu
          rcases hu with rfl
          exact .inl ⟨s, g s u, List.mem_append_right _ (List.mem_singleton_self _)⟩
      · intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · exact List.mem_append_left _ (ih.sound_left t ht)
        · simp only [List.mem_singleton] at ht
          rcases ht with rfl
          exact List.mem_append_right _ (List.mem_singleton_self _)
      · intro u hu
        exact List.mem_append_left _ (ih.sound_ovf u hu)
      · intro u hu s'
        exact List.mem_append_left _ (ih.trapped u hu s')
      · have hlen := ih.len_sum
        simp only [List.length_append, List.length_singleton]
        omega
      · intro hnd
        exact ih.nodup_ovf (List.nodup_append.mp hnd).1
    | none =>
      have hall : ∀ s : Fin D, g s x ∈ st.2.2 := by
        intro s
        have hnone := List.find?_eq_none.mp hfind s (List.mem_finRange s)
        simpa using hnone
      refine ⟨ih.used_eq, ih.nodup_right, ih.edges, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · rcases ih.cover u hu with ⟨s', w', hsw⟩ | hovf
          · exact .inl ⟨s', w', hsw⟩
          · exact .inr (List.mem_append_left _ hovf)
        · simp only [List.mem_singleton] at hu
          rcases hu with rfl
          exact .inr (List.mem_append_right _ (List.mem_singleton_self _))
      · intro t ht
        exact List.mem_append_left _ (ih.sound_left t ht)
      · intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · exact List.mem_append_left _ (ih.sound_ovf u hu)
        · simp only [List.mem_singleton] at hu
          rcases hu with rfl
          exact List.mem_append_right _ (List.mem_singleton_self _)
      · intro u hu s'
        rcases List.mem_append.mp hu with hu | hu
        · exact ih.trapped u hu s'
        · simp only [List.mem_singleton] at hu
          rcases hu with rfl
          exact hall s'
      · have hlen := ih.len_sum
        simp only [List.length_append, List.length_singleton]
        omega
      · intro hnd
        have hnd' := List.nodup_append.mp hnd
        rw [List.nodup_append]
        refine ⟨ih.nodup_ovf hnd'.1, List.nodup_singleton _, fun u hu v hv => ?_⟩
        simp only [List.mem_singleton] at hv
        rcases hv with rfl
        intro heq
        rcases heq with rfl
        exact hnd'.2.2 u (ih.sound_ovf u hu) u (List.mem_singleton_self _) rfl

/-- **Halving bound on greedy online matching overflow:** if `g` is a `(K, L)`-halving expander
and `xs` is a duplicate-free stream of length at most `K`, then the overflow of `greedyLayerMatch`
is duplicate-free and has length at most `L`. -/
theorem greedyLayerMatch_overflow_length_le {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq W] {D K L : ℕ} {g : Fin D → U → W}
    (hexp : IsHalvingExpander g K L) {xs : List U} (hnd : xs.Nodup) (hlen : xs.length ≤ K) :
    (greedyLayerMatch g xs).2.Nodup ∧ (greedyLayerMatch g xs).2.length ≤ L := by
  classical
  have hinv := greedyLayerMatch_inv g xs
  set st := xs.foldl (greedyLayerMatchStep g) ([], [], [])
  have hovf_nd : st.2.1.Nodup := hinv.nodup_ovf hnd
  refine ⟨hovf_nd, ?_⟩
  let B : Finset W := st.2.2.toFinset
  have hBcard : B.card ≤ K := by
    calc B.card ≤ st.2.2.length := List.toFinset_card_le _
      _ = st.1.length := by rw [hinv.used_eq, List.length_map]
      _ ≤ xs.length := by have := hinv.len_sum; omega
      _ ≤ K := hlen
  have hsub : st.2.1.toFinset ⊆ Finset.univ.filter fun u : U => ∀ s : Fin D, g s u ∈ B := by
    intro u hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s => ?_⟩
    exact List.mem_toFinset.mpr (hinv.trapped u (List.mem_toFinset.mp hu) s)
  calc st.2.1.length = st.2.1.toFinset.card := (List.toFinset_card_of_nodup hovf_nd).symm
    _ ≤ (Finset.univ.filter fun u : U => ∀ s : Fin D, g s u ∈ B).card := Finset.card_le_card hsub
    _ ≤ L := by convert hexp B hBcard

/-- A matched label in a `k`-layer online bipartite matching extractor: either the single final
overflow slot (`overflow`), or a right vertex `v : Fin (4 * 2 ^ (j.val + 1))` at layer `j : Fin k`.
-/
inductive MatchedLabel (k : ℕ) where
  | overflow : MatchedLabel k
  | atLayer (j : Fin k) (v : Fin (4 * 2 ^ (j.val + 1))) : MatchedLabel k
  deriving DecidableEq

/-- Explicit injective encoding of `MatchedLabel k` into `[0, 2 ^ (k + 3))`:
`overflow ↦ 0` and `atLayer j v ↦ 8 * 2 ^ j - 7 + v`. -/
def encodeMatchedLabel {k : ℕ} : MatchedLabel k → ℕ
  | .overflow => 0
  | .atLayer j v => 8 * 2 ^ j.val - 7 + v.val

/-- Every encoded `MatchedLabel k` is strictly less than `2 ^ (k + 3)`, hence fits in `k + 3`
bits. -/
theorem encodeMatchedLabel_lt {k : ℕ} (lbl : MatchedLabel k) :
    encodeMatchedLabel lbl < 2 ^ (k + 3) := by
  cases lbl with
  | overflow =>
    simp [encodeMatchedLabel]
  | atLayer j v =>
    simp only [encodeMatchedLabel]
    have hpow1 : 1 ≤ 2 ^ j.val := Nat.one_le_pow _ _ (by omega)
    have hpow2 : 2 ^ (j.val + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) j.isLt
    have hv : v.val < 4 * 2 ^ (j.val + 1) := v.isLt
    have h2 : 2 ^ (j.val + 1) = 2 * 2 ^ j.val := by rw [pow_succ, mul_comm]
    have hk3 : 2 ^ (k + 3) = 8 * 2 ^ k := by rw [pow_add]; ring
    omega

/-- `encodeMatchedLabel` is injective on `MatchedLabel k`. -/
theorem encodeMatchedLabel_injective {k : ℕ} :
    Function.Injective (encodeMatchedLabel (k := k)) := by
  intro a b hab
  cases a with
  | overflow =>
    cases b with
    | overflow => rfl
    | atLayer j v =>
      simp only [encodeMatchedLabel] at hab
      have h1 : 1 ≤ 2 ^ j.val := Nat.one_le_pow _ _ (by omega)
      omega
  | atLayer j₁ v₁ =>
    cases b with
    | overflow =>
      simp only [encodeMatchedLabel] at hab
      have h1 : 1 ≤ 2 ^ j₁.val := Nat.one_le_pow _ _ (by omega)
      omega
    | atLayer j₂ v₂ =>
      simp only [encodeMatchedLabel] at hab
      have hlt_contra : ∀ (ja jb : Fin k) (va : Fin (4 * 2 ^ (ja.val + 1)))
          (vb : Fin (4 * 2 ^ (jb.val + 1))),
          ja.val < jb.val → 8 * 2 ^ ja.val - 7 + va.val < 8 * 2 ^ jb.val - 7 + vb.val := by
        intro ja jb va vb hlt
        have h1 : 1 ≤ 2 ^ ja.val := Nat.one_le_pow _ _ (by omega)
        have h2 : 2 ^ (ja.val + 1) ≤ 2 ^ jb.val := Nat.pow_le_pow_right (by omega) hlt
        have h3 : 2 ^ (ja.val + 1) = 2 * 2 ^ ja.val := by rw [pow_succ, mul_comm]
        have hva : va.val < 4 * 2 ^ (ja.val + 1) := va.isLt
        omega
      rcases lt_trichotomy j₁.val j₂.val with hlt | heq | hgt
      · exact absurd hab (ne_of_lt (hlt_contra j₁ j₂ v₁ v₂ hlt))
      · have hj : j₁ = j₂ := Fin.ext heq
        subst hj
        have hv : v₁ = v₂ := Fin.ext (by omega)
        subst hv
        rfl
      · exact absurd hab.symm (ne_of_lt (hlt_contra j₂ j₁ v₂ v₁ hgt))

/-- A `k`-layer online bipartite matching extractor on `Fin (2 ^ n)` with degree `n + 5` per layer,
handling any online stream of up to `2 ^ k` distinct elements. -/
structure LayeredMatcher (n k : ℕ) where
  /-- Layer `j : Fin k` handles streams of size up to `2 ^ (j + 1)` with right space
  `Fin (4 * 2 ^ (j + 1))`. -/
  layer : (j : Fin k) → Fin (n + 5) → Fin (2 ^ n) → Fin (4 * 2 ^ (j.val + 1))
  /-- Each layer `j` satisfies the `(2 ^ (j + 1), 2 ^ j)`-halving expansion property. -/
  isHalving : ∀ j : Fin k, IsHalvingExpander (layer j) (2 ^ (j.val + 1)) (2 ^ j.val)

/-- Existence of a `k`-layer online bipartite matching extractor on `Fin (2 ^ n)` for all `n, k`.
-/
theorem exists_layeredMatcher (n k : ℕ) : Nonempty (LayeredMatcher n k) := by
  classical
  have hex : ∀ j : Fin k,
      ∃ g : Fin (n + 5) → Fin (2 ^ n) → Fin (4 * 2 ^ (j.val + 1)),
        IsHalvingExpander g (2 ^ (j.val + 1)) (2 ^ j.val) :=
    fun j => exists_isHalvingExpander_fin n (j.val + 1) (Nat.succ_pos _)
  choose layer hlayer using hex
  exact ⟨⟨layer, hlayer⟩⟩

/-- Drop the top layer of a `(k + 1)`-layer matcher to obtain a `k`-layer matcher. -/
def LayeredMatcher.tail {n k : ℕ} (G : LayeredMatcher n (k + 1)) : LayeredMatcher n k where
  layer j := G.layer j.castSucc
  isHalving j := G.isHalving j.castSucc

/-- Embed a `MatchedLabel k` into `MatchedLabel (k + 1)` via `Fin.castSucc`. -/
def MatchedLabel.castSucc {k : ℕ} : MatchedLabel k → MatchedLabel (k + 1)
  | .overflow => .overflow
  | .atLayer j v => .atLayer j.castSucc v

/-- Embed an optional edge hint from `k` layers into `k + 1` layers. -/
def liftHint {n k : ℕ} :
    Option (Fin k × Fin (n + 5)) → Option (Fin (k + 1) × Fin (n + 5))
  | none => none
  | some (j, s) => some (j.castSucc, s)

/-- **Deterministic online greedy layered matching:** given a `LayeredMatcher n k` and an online
stream `xs : List (Fin (2 ^ n))`, returns triples `(x, hint, lbl)` assigning each `x` a matched
label and its `O(log n)`-bit edge hint `(layer, seed)`. -/
def onlineLayeredMatch {n : ℕ} :
    {k : ℕ} → LayeredMatcher n k → List (Fin (2 ^ n)) →
      List (Fin (2 ^ n) × Option (Fin k × Fin (n + 5)) × MatchedLabel k)
  | 0, _, xs =>
    match xs with
    | [] => []
    | x :: _ => [(x, none, .overflow)]
  | k + 1, G, xs =>
    let res := greedyLayerMatch (G.layer (Fin.last k)) xs
    let top := res.1.map fun t =>
      (t.1, some (Fin.last k, t.2.1), MatchedLabel.atLayer (Fin.last k) t.2.2)
    let lower := (onlineLayeredMatch G.tail res.2).map fun t =>
      (t.1, liftHint t.2.1, t.2.2.castSucc)
    top ++ lower

/-- **Online monotonicity of `onlineLayeredMatch`:** for duplicate-free streams of length at most
`2 ^ k`, every assignment made on a prefix `xs` persists unchanged on any extension `ys`. -/
theorem onlineLayeredMatch_mem_of_prefix {n : ℕ} :
    ∀ {k : ℕ} (G : LayeredMatcher n k) {xs ys : List (Fin (2 ^ n))},
      xs <+: ys → ys.Nodup → ys.length ≤ 2 ^ k →
        ∀ entry ∈ onlineLayeredMatch G xs, entry ∈ onlineLayeredMatch G ys
  | 0, G, xs, ys, hpre, _, hylen, entry, hentry => by
    cases xs with
    | nil => simp [onlineLayeredMatch] at hentry
    | cons x xs' =>
      obtain ⟨zs, rfl⟩ := hpre
      simpa [onlineLayeredMatch] using hentry
  | k + 1, G, xs, ys, hpre, hynd, hylen, entry, hentry => by
    simp only [onlineLayeredMatch, List.mem_append, List.mem_map] at hentry ⊢
    have hgp := greedyLayerMatch_prefix (G.layer (Fin.last k)) hpre
    have hovf := greedyLayerMatch_overflow_length_le (G.isHalving (Fin.last k)) hynd hylen
    rcases hentry with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact .inl ⟨t, hgp.1.subset ht, rfl⟩
    · exact .inr ⟨t, onlineLayeredMatch_mem_of_prefix G.tail hgp.2 hovf.1 hovf.2 t ht, rfl⟩

/-- **Complete specification of `onlineLayeredMatch`:** on any duplicate-free online stream `xs`
of length at most `2 ^ k`:
1. Every `x ∈ xs` receives an assignment `(x, hint, lbl)`.
2. Every assigned label is realized by `hint` on `x` (either `overflow` with `hint = none`, or
   `atLayer j (G.layer j s x)` with `hint = some (j, s)`).
3. All assigned labels are pairwise distinct (`Nodup`), hence have distinct `(k + 3)`-bit
   encodings under `encodeMatchedLabel`. -/
theorem onlineLayeredMatch_spec {n : ℕ} :
    ∀ {k : ℕ} (G : LayeredMatcher n k) {xs : List (Fin (2 ^ n))},
      xs.Nodup → xs.length ≤ 2 ^ k →
        (∀ x ∈ xs, ∃ hint lbl, (x, hint, lbl) ∈ onlineLayeredMatch G xs) ∧
        (∀ x hint lbl, (x, hint, lbl) ∈ onlineLayeredMatch G xs →
          (hint = none ∧ lbl = .overflow) ∨
            ∃ j s, hint = some (j, s) ∧ lbl = .atLayer j (G.layer j s x)) ∧
        ((onlineLayeredMatch G xs).map fun t => t.2.2).Nodup
  | 0, G, xs, _, hlen => by
    cases xs with
    | nil =>
      refine ⟨fun _ h => by simp at h, fun _ _ _ h => by simp [onlineLayeredMatch] at h,
        List.nodup_nil⟩
    | cons x xs' =>
      have hnil : xs' = [] := List.eq_nil_of_length_eq_zero (by
        simp only [List.length_cons, pow_zero] at hlen; omega)
      subst hnil
      refine ⟨fun u hu => ?_, fun u hint lbl h => ?_, ?_⟩
      · simp only [List.mem_singleton] at hu
        subst hu
        exact ⟨none, .overflow, by simp [onlineLayeredMatch]⟩
      · simp only [onlineLayeredMatch, List.mem_singleton, Prod.mk.injEq] at h
        exact .inl ⟨h.2.1, h.2.2⟩
      · simp [onlineLayeredMatch]
  | k + 1, G, xs, hnd, hlen => by
    have hinv := greedyLayerMatch_inv (G.layer (Fin.last k)) xs
    have hovf := greedyLayerMatch_overflow_length_le (G.isHalving (Fin.last k)) hnd hlen
    have ih := onlineLayeredMatch_spec G.tail hovf.1 hovf.2
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases hinv.cover x hx with ⟨s, w, hsw⟩ | hxovf
      · refine ⟨some (Fin.last k, s), .atLayer (Fin.last k) w, ?_⟩
        simp only [onlineLayeredMatch, List.mem_append, List.mem_map]
        exact .inl ⟨(x, s, w), hsw, rfl⟩
      · obtain ⟨hint, lbl, hmem⟩ := ih.1 x hxovf
        refine ⟨liftHint hint, lbl.castSucc, ?_⟩
        simp only [onlineLayeredMatch, List.mem_append, List.mem_map]
        exact .inr ⟨(x, hint, lbl), hmem, rfl⟩
    · intro x hint lbl hmem
      simp only [onlineLayeredMatch, List.mem_append, List.mem_map] at hmem
      rcases hmem with ⟨t, ht, heq⟩ | ⟨t, ht, heq⟩
      · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
        exact .inr ⟨Fin.last k, t.2.1, rfl, by rw [hinv.edges t ht]⟩
      · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
        rcases ih.2.1 t.1 t.2.1 t.2.2 ht with ⟨h1, h2⟩ | ⟨j, s, h1, h2⟩
        · exact .inl ⟨by simp [h1, liftHint], by simp [h2, MatchedLabel.castSucc]⟩
        · exact .inr ⟨j.castSucc, s, by simp [h1, liftHint],
            by simp [h2, MatchedLabel.castSucc, LayeredMatcher.tail]⟩
    · simp only [onlineLayeredMatch, List.map_append, List.map_map]
      rw [List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · simpa only [greedyLayerMatch, List.map_map, Function.comp_def] using hinv.nodup_right.map
          (f := MatchedLabel.atLayer (Fin.last k)) fun v₁ v₂ h => by
            simp only [MatchedLabel.atLayer.injEq, true_and, heq_eq_eq] at h
            exact h
      · have hcast_inj : Function.Injective (MatchedLabel.castSucc (k := k)) := by
          intro a b hab
          cases a with
          | overflow =>
            cases b with
            | overflow => rfl
            | atLayer _ _ => simp [MatchedLabel.castSucc] at hab
          | atLayer j₁ v₁ =>
            cases b with
            | overflow => simp [MatchedLabel.castSucc] at hab
            | atLayer j₂ v₂ =>
              simp only [MatchedLabel.castSucc, MatchedLabel.atLayer.injEq] at hab
              have hj : j₁ = j₂ := Fin.castSucc_inj.mp hab.1
              subst hj
              exact congrArg (MatchedLabel.atLayer j₁) (eq_of_heq hab.2)
        have hlow : ((onlineLayeredMatch G.tail
            (greedyLayerMatch (G.layer (Fin.last k)) xs).2).map
            fun t => t.2.2.castSucc).Nodup := by
          rw [show (fun t : Fin (2 ^ n) × Option (Fin k × Fin (n + 5)) × MatchedLabel k =>
              t.2.2.castSucc) = MatchedLabel.castSucc ∘ (fun t => t.2.2) from rfl, ← List.map_map]
          exact ih.2.2.map hcast_inj
        exact hlow
      · intro l₁ hl₁ l₂ hl₂
        simp only [List.mem_map, Function.comp_apply] at hl₁ hl₂
        obtain ⟨t₁, _, rfl⟩ := hl₁
        obtain ⟨t₂, _, rfl⟩ := hl₂
        cases t₂.2.2 with
        | overflow => simp [MatchedLabel.castSucc]
        | atLayer j v =>
          simp only [MatchedLabel.castSucc, ne_eq, MatchedLabel.atLayer.injEq, not_and]
          intro hjeq
          exact absurd (congrArg Fin.val hjeq) (by have := j.isLt; simp; omega)

end Cslib.Kolmogorov
