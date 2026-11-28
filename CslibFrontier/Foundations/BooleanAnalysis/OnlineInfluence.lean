module

public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import CslibFrontier.Foundations.BooleanAnalysis.Monotone
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Sign
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Influence of Boolean Functions

For a Boolean function `f : BitString ℓ → Bool`, the *online influence* of coordinate `i`
measures the expected change in the conditional expectation of `f` when bit `i` is fixed after
revealing the prefix `x_0, …, x_{i-1}` and averaging over the uniform suffix `x_{i+1}, …, x_{ℓ-1}`:

`onlineInfluence i f = 𝔼_{u ~ U_i} |𝔼_{v ~ U_{ℓ - 1 - i}} f(u, 1, v) - 𝔼_{v} f(u, 0, v)|`.

This module develops the basic comparison with standard influence, the exact Fourier expansion of
online influence over subsets whose maximum element is `i`, the two-sided Parseval bounds
`oI_i[f] ^ 2 ≤ ∑_{max S = i} f̂(S) ^ 2 ≤ oI_i[f]`, the online Poincaré inequality
`Var(signVal ∘ f) ≤ totalOnlineInfluence f ≤ √(ℓ · Var(signVal ∘ f))`, and the maximum online
influence lower bound `Var(signVal ∘ f) / ℓ ≤ maxOnlineInfluence hℓ f`.

## Main definitions

* `CslibFrontier.BooleanAnalysis.joinAt`: reassemble a bit string from prefix, bit `i`, and suffix.
* `CslibFrontier.BooleanAnalysis.splitAtEquiv`: equivalence
  `BitString i × Bool × BitString (ℓ - 1 - i) ≃ BitString ℓ`.
* `CslibFrontier.BooleanAnalysis.onlineInfluence`: online influence of coordinate `i` on `f`.
* `CslibFrontier.BooleanAnalysis.totalOnlineInfluence`: sum of online influences over coordinates.
* `CslibFrontier.BooleanAnalysis.maxOnlineInfluence`: maximum online influence across coordinates.

## Main results

* `CslibFrontier.BooleanAnalysis.onlineInfluence_le_influence`: online influence never exceeds
  standard influence.
* `CslibFrontier.BooleanAnalysis.onlineInfluence_last_eq`: online and standard influence coincide on
  the last coordinate.
* `CslibFrontier.BooleanAnalysis.onlineInfluence_eq_influence_of_monotone`: online and standard
  influence coincide on every coordinate for monotone Boolean functions.
* `CslibFrontier.BooleanAnalysis.onlineInfluence_eq_fourier`: Fourier representation of online
  influence.
* `CslibFrontier.BooleanAnalysis.onlineInfluence_fourier_bounds`: two-sided Parseval bounds relating
  online influence to Fourier weight on sets with maximum element `i`.
* `CslibFrontier.BooleanAnalysis.totalOnlineInfluence_bounds`: online Poincaré inequality and
  Cauchy–Schwarz upper bound.
* `CslibFrontier.BooleanAnalysis.variance_div_le_maxOnlineInfluence`: lower bound on maximum online
  influence in terms of variance.
-/

public section

namespace CslibFrontier.BooleanAnalysis

open Cslib Cslib.BitString Finset
open scoped BigOperators

/-- Reassemble a bit string of length `ℓ` from prefix `u` of length `i`, bit `b` at position `i`,
and suffix `v` of length `ℓ - 1 - i`. -/
@[expose] def joinAt {ℓ : ℕ} (i : Fin ℓ) (u : BitString i.1) (b : Bool)
    (v : BitString (ℓ - 1 - i.1)) : BitString ℓ := fun j =>
  if hlt : j.1 < i.1 then u ⟨j.1, hlt⟩
  else if heq : j.1 = i.1 then b
  else v ⟨j.1 - i.1 - 1, by omega⟩

/-- The `i`-th coordinate of `joinAt i u b v` is `b`. -/
@[simp] theorem joinAt_self {ℓ : ℕ} (i : Fin ℓ) (u : BitString i.1) (b : Bool)
    (v : BitString (ℓ - 1 - i.1)) : joinAt i u b v i = b := by
  simp [joinAt]

/-- Coordinates strictly before `i` in `joinAt i u b v` come from `u`. -/
theorem joinAt_of_lt {ℓ : ℕ} (i : Fin ℓ) (u : BitString i.1) (b : Bool)
    (v : BitString (ℓ - 1 - i.1)) {j : Fin ℓ} (hj : j.1 < i.1) :
    joinAt i u b v j = u ⟨j.1, hj⟩ := by
  simp [joinAt, hj]

/-- Coordinates strictly after `i` in `joinAt i u b v` come from `v`. -/
theorem joinAt_of_gt {ℓ : ℕ} (i : Fin ℓ) (u : BitString i.1) (b : Bool)
    (v : BitString (ℓ - 1 - i.1)) {j : Fin ℓ} (hj : i.1 < j.1) :
    joinAt i u b v j = v ⟨j.1 - i.1 - 1, by omega⟩ := by
  have h1 : ¬j.1 < i.1 := by omega
  have h2 : j.1 ≠ i.1 := by omega
  simp [joinAt, h1, h2]

/-- Updating position `i` of `joinAt i u b v` to `b'` yields `joinAt i u b' v`. -/
@[simp] theorem update_joinAt {ℓ : ℕ} (i : Fin ℓ) (u : BitString i.1) (b b' : Bool)
    (v : BitString (ℓ - 1 - i.1)) :
    Function.update (joinAt i u b v) i b' = joinAt i u b' v := by
  funext j
  by_cases hji : j = i
  · subst hji; simp
  · rw [Function.update_of_ne hji]
    have hval : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
    by_cases hlt : j.1 < i.1
    · simp [joinAt, hlt]
    · simp [joinAt, hlt, hval]

/-- Bijection splitting `BitString ℓ` at coordinate `i` into `(prefix, bit, suffix)`. -/
@[expose] def splitAtEquiv {ℓ : ℕ} (i : Fin ℓ) :
    BitString i.1 × Bool × BitString (ℓ - 1 - i.1) ≃ BitString ℓ where
  toFun p := joinAt i p.1 p.2.1 p.2.2
  invFun x :=
    (fun j => x ⟨j.1, lt_trans j.2 i.2⟩,
     x i,
     fun j => x ⟨i.1 + 1 + j.1, by omega⟩)
  left_inv p := by
    refine Prod.ext (funext fun j => ?_) (Prod.ext ?_ (funext fun j => ?_))
    · exact joinAt_of_lt i p.1 p.2.1 p.2.2 j.2
    · exact joinAt_self i p.1 p.2.1 p.2.2
    · dsimp only
      have hgt : i.1 < (⟨i.1 + 1 + j.1, by omega⟩ : Fin ℓ).1 := by
        dsimp only; omega
      rw [joinAt_of_gt i p.1 p.2.1 p.2.2 hgt]
      exact congrArg p.2.2 (Fin.ext (by dsimp only; omega))
  right_inv x := by
    funext j
    dsimp only
    rcases lt_trichotomy j.1 i.1 with hlt | heq | hgt
    · rw [joinAt_of_lt i _ _ _ hlt]
    · have hji : j = i := Fin.ext heq
      rw [hji, joinAt_self]
    · rw [joinAt_of_gt i _ _ _ hgt]
      exact congrArg x (Fin.ext (by dsimp only; omega))

/-- Online influence of coordinate `i` on `f : BitString ℓ → Bool`. -/
@[expose] noncomputable def onlineInfluence {ℓ : ℕ} (i : Fin ℓ) (f : BitString ℓ → Bool) : ℝ :=
  𝔼 u : BitString i.1,
    |(𝔼 v : BitString (ℓ - 1 - i.1), bitVal ℝ (f (joinAt i u true v))) -
     (𝔼 v : BitString (ℓ - 1 - i.1), bitVal ℝ (f (joinAt i u false v)))|

/-- Total online influence summed over all coordinates. -/
@[expose] noncomputable def totalOnlineInfluence {ℓ : ℕ} (f : BitString ℓ → Bool) : ℝ :=
  ∑ i : Fin ℓ, onlineInfluence i f

/-- Maximum online influence over all coordinates of a nonempty cube. -/
@[expose] noncomputable def maxOnlineInfluence {ℓ : ℕ} (hℓ : 0 < ℓ)
    (f : BitString ℓ → Bool) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hℓ⟩⟩)
    fun i : Fin ℓ => onlineInfluence i f

/-- Online influence is nonnegative. -/
theorem onlineInfluence_nonneg {ℓ : ℕ} (i : Fin ℓ) (f : BitString ℓ → Bool) :
    0 ≤ onlineInfluence i f :=
  expect_nonneg fun _ _ => abs_nonneg _

private theorem expect_splitAt {ℓ : ℕ} (i : Fin ℓ) (g : BitString ℓ → ℝ) :
    𝔼 x : BitString ℓ, g x =
      𝔼 u : BitString i.1, 𝔼 b : Bool, 𝔼 v : BitString (ℓ - 1 - i.1), g (joinAt i u b v) := by
  rw [← Fintype.expect_equiv (splitAtEquiv i)
    (fun p => g (joinAt i p.1 p.2.1 p.2.2)) g (fun _ => rfl)]
  rw [Fintype.expect_prod_type]
  refine expect_congr rfl fun u _ => ?_
  exact Fintype.expect_prod_type _

/-- Standard influence of a Boolean function in coordinate `i` expressed via `joinAt`. -/
theorem influence_signVal_eq_expect_abs_joinAt {ℓ : ℕ} (i : Fin ℓ) (f : BitString ℓ → Bool) :
    influence i (fun x => signVal (f x)) =
      𝔼 u : BitString i.1, 𝔼 v : BitString (ℓ - 1 - i.1),
        |bitVal ℝ (f (joinAt i u true v)) - bitVal ℝ (f (joinAt i u false v))| := by
  rw [influence, expect_splitAt i]
  refine expect_congr rfl fun u _ => ?_
  have hinner (b : Bool) (v : BitString (ℓ - 1 - i.1)) :
      derivative i (fun x => signVal (f x)) (joinAt i u b v) ^ 2 =
        |bitVal ℝ (f (joinAt i u true v)) - bitVal ℝ (f (joinAt i u false v))| := by
    rw [derivative, update_joinAt, update_joinAt,
      signVal_eq_one_sub_two_mul_bitVal, signVal_eq_one_sub_two_mul_bitVal]
    cases f (joinAt i u false v) <;> cases f (joinAt i u true v) <;> norm_num
  simp_rw [hinner]
  exact expect_const univ_nonempty _

/-- Online influence never exceeds standard influence. -/
theorem onlineInfluence_le_influence {ℓ : ℕ} (i : Fin ℓ) (f : BitString ℓ → Bool) :
    onlineInfluence i f ≤ influence i (fun x => signVal (f x)) := by
  rw [onlineInfluence, influence_signVal_eq_expect_abs_joinAt]
  refine expect_le_expect fun u _ => ?_
  rw [← expect_sub_distrib]
  exact abs_expect_le _ _

/-- Online influence equals standard influence on the last coordinate. -/
theorem onlineInfluence_last_eq {m : ℕ} (f : BitString (m + 1) → Bool) :
    onlineInfluence (Fin.last m) f = influence (Fin.last m) (fun x => signVal (f x)) := by
  rw [onlineInfluence, influence_signVal_eq_expect_abs_joinAt]
  refine expect_congr rfl fun u _ => ?_
  have huniq : ∀ v : BitString (m + 1 - 1 - (Fin.last m).1),
      v = fun j => False.elim (by have h := j.2; simp only [Fin.val_last] at h; omega) :=
    fun v => funext fun j => False.elim (by have h := j.2; simp only [Fin.val_last] at h; omega)
  set v₀ : BitString (m + 1 - 1 - (Fin.last m).1) :=
    fun j => False.elim (by have h := j.2; simp only [Fin.val_last] at h; omega)
  have huniv : (Finset.univ : Finset (BitString (m + 1 - 1 - (Fin.last m).1))) = {v₀} := by
    ext v; simp [v₀, huniq v]
  simp only [huniv, expect_singleton]

/-- For every monotone Boolean function, online influence equals standard influence. -/
theorem onlineInfluence_eq_influence_of_monotone {ℓ : ℕ} {f : BitString ℓ → Bool}
    (hf : Monotone f) (i : Fin ℓ) :
    onlineInfluence i f = influence i (fun x => signVal (f x)) := by
  rw [onlineInfluence, influence_signVal_eq_expect_abs_joinAt]
  refine expect_congr rfl fun u _ => ?_
  have hle (v : BitString (ℓ - 1 - i.1)) :
      bitVal ℝ (f (joinAt i u false v)) ≤ bitVal ℝ (f (joinAt i u true v)) := by
    have hcomp : joinAt i u false v ≤ joinAt i u true v := by
      intro j
      rw [← update_joinAt i u false true v]
      by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne hji]
    have hfm : f (joinAt i u false v) ≤ f (joinAt i u true v) := hf hcomp
    cases h1 : f (joinAt i u false v) <;> cases h2 : f (joinAt i u true v)
    · norm_num
    · norm_num
    · rw [h1, h2] at hfm; exact absurd hfm (by decide)
    · norm_num
  rw [← expect_sub_distrib, abs_of_nonneg (expect_nonneg fun v _ => sub_nonneg.mpr (hle v))]
  refine expect_congr rfl fun v _ => ?_
  exact (abs_of_nonneg (sub_nonneg.mpr (hle v))).symm

/-- Prefix subset `S ∩ {0, …, i - 1}` viewed inside `Fin i.1`. -/
@[expose] def prefixSet {ℓ : ℕ} (i : Fin ℓ) (S : Finset (Fin ℓ)) : Finset (Fin i.1) :=
  Finset.univ.filter fun j : Fin i.1 => ⟨j.1, lt_trans j.2 i.2⟩ ∈ S

/-- Embed a subset of `Fin i.1` into `Fin ℓ` together with `i`. -/
@[expose] def liftPrefixSet {ℓ : ℕ} (i : Fin ℓ) (T : Finset (Fin i.1)) : Finset (Fin ℓ) :=
  insert i (T.map ⟨fun j : Fin i.1 => ⟨j.1, lt_trans j.2 i.2⟩,
    fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩)

private theorem mem_liftPrefixSet {ℓ : ℕ} (i : Fin ℓ) (T : Finset (Fin i.1)) (j : Fin ℓ) :
    j ∈ liftPrefixSet i T ↔ j = i ∨ ∃ hj : j.1 < i.1, ⟨j.1, hj⟩ ∈ T := by
  simp only [liftPrefixSet, mem_insert, mem_map]
  constructor
  · rintro (rfl | ⟨a, ha, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨a.2, ha⟩
  · rintro (rfl | ⟨hj, hT⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨j.1, hj⟩, hT, Fin.ext rfl⟩

private theorem prefixSet_liftPrefixSet {ℓ : ℕ} (i : Fin ℓ) (T : Finset (Fin i.1)) :
    prefixSet i (liftPrefixSet i T) = T := by
  ext j
  simp only [prefixSet, mem_filter, mem_univ, true_and, mem_liftPrefixSet]
  constructor
  · rintro (heq | ⟨_, hT⟩)
    · exact False.elim (ne_of_lt j.2 (congrArg Fin.val heq))
    · exact hT
  · intro hT; exact Or.inr ⟨j.2, hT⟩

private theorem liftPrefixSet_prefixSet {ℓ : ℕ} (i : Fin ℓ) {S : Finset (Fin ℓ)}
    (hi : i ∈ S) (hle : ∀ j ∈ S, j.1 ≤ i.1) :
    liftPrefixSet i (prefixSet i S) = S := by
  ext j
  rw [mem_liftPrefixSet]
  simp only [prefixSet, mem_filter, mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨hj, hS⟩); exacts [hi, hS]
  · intro hjS
    rcases lt_or_eq_of_le (hle j hjS) with hlt | heq
    · exact Or.inr ⟨hlt, hjS⟩
    · exact Or.inl (Fin.ext heq)

private theorem chi_joinAt {ℓ : ℕ} (i : Fin ℓ) (S : Finset (Fin ℓ))
    (u : BitString i.1) (b : Bool) (v : BitString (ℓ - 1 - i.1)) :
    chi ℝ S (joinAt i u b v) =
      chi ℝ (prefixSet i S) u *
      (if i ∈ S then signVal b else 1) *
      chi ℝ (Finset.univ.filter fun j : Fin (ℓ - 1 - i.1) =>
        (⟨i.1 + 1 + j.1, by omega⟩ : Fin ℓ) ∈ S) v := by
  classical
  set S₁ := S.filter fun j : Fin ℓ => j.1 < i.1
  set S₂ := S.filter fun j : Fin ℓ => j.1 = i.1
  set S₃ := S.filter fun j : Fin ℓ => i.1 < j.1
  have hpart : S = S₁ ∪ (S₂ ∪ S₃) := by
    ext j
    simp only [S₁, S₂, S₃, mem_union, mem_filter]
    constructor
    · intro hj
      rcases lt_trichotomy j.1 i.1 with h | h | h
      · exact Or.inl ⟨hj, h⟩
      · exact Or.inr (Or.inl ⟨hj, h⟩)
      · exact Or.inr (Or.inr ⟨hj, h⟩)
    · rintro (⟨hj, _⟩ | ⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
  have hdisj1 : Disjoint S₁ (S₂ ∪ S₃) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj23
    have h1 := (mem_filter.mp hj1).2
    rcases mem_union.mp hj23 with h2 | h3
    · exact absurd (mem_filter.mp h2).2 (ne_of_lt h1)
    · exact absurd (mem_filter.mp h3).2 (not_lt_of_gt h1)
  have hdisj2 : Disjoint S₂ S₃ := by
    rw [Finset.disjoint_left]
    intro j hj2 hj3
    exact absurd (mem_filter.mp hj3).2 (by rw [(mem_filter.mp hj2).2]; exact lt_irrefl _)
  conv_lhs => rw [hpart, chi_union hdisj1, chi_union hdisj2, ← mul_assoc]
  congr 1
  · congr 1
    · have hmap : (prefixSet i S).map
          ⟨fun j : Fin i.1 => ⟨j.1, lt_trans j.2 i.2⟩,
            fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩ = S₁ := by
        ext j
        simp only [S₁, prefixSet, mem_map, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨a, ha, h⟩ => h ▸ ⟨ha, a.2⟩, fun ⟨hjS, hlt⟩ => ⟨⟨j.1, hlt⟩, hjS, Fin.ext rfl⟩⟩
      rw [← hmap, chi, chi, prod_map]
      refine prod_congr rfl fun j _ => ?_
      exact congrArg (fun c : Bool => (-1 : ℝ) ^ c.toNat)
        (joinAt_of_lt i u b v (j := ⟨j.1, lt_trans j.2 i.2⟩) j.2)
    · by_cases hi : i ∈ S
      · have hS2 : S₂ = {i} := by
          ext j; simp only [S₂, mem_filter, mem_singleton]
          exact ⟨fun ⟨_, heq⟩ => Fin.ext heq, fun h => by subst h; exact ⟨hi, rfl⟩⟩
        rw [ite_eq_left hi, hS2, chi_singleton, joinAt_self]
      · have hS2 : S₂ = ∅ := by
          ext j; simp only [S₂, mem_filter, notMem_empty, iff_false, not_and]
          intro hjS heq; exact hi (Fin.ext heq ▸ hjS)
        rw [ite_eq_right hi, hS2, chi_empty]
  · set Tsuf : Finset (Fin (ℓ - 1 - i.1)) :=
      Finset.univ.filter fun j => (⟨i.1 + 1 + j.1, by omega⟩ : Fin ℓ) ∈ S
    let embSuf : Fin (ℓ - 1 - i.1) ↪ Fin ℓ :=
      ⟨fun j => ⟨i.1 + 1 + j.1, by omega⟩,
        fun a b h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
    have hemb (j : Fin (ℓ - 1 - i.1)) : (embSuf j).1 = i.1 + 1 + j.1 := rfl
    have hmap : Tsuf.map embSuf = S₃ := by
      ext j
      simp only [S₃, Tsuf, mem_map, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨ha, by rw [hemb]; omega⟩
      · rintro ⟨hjS, hgt⟩
        refine ⟨⟨j.1 - i.1 - 1, by omega⟩, ?_, Fin.ext (by rw [hemb]; dsimp only; omega)⟩
        convert hjS using 1
        exact Fin.ext (by dsimp only; omega)
    rw [← hmap, chi, chi, prod_map]
    refine prod_congr rfl fun j _ => ?_
    have hgt : i.1 < (embSuf j).1 := by rw [hemb]; omega
    rw [joinAt_of_gt i u b v hgt]
    have hidx : (⟨(embSuf j).1 - i.1 - 1, by omega⟩ : Fin (ℓ - 1 - i.1)) = j :=
      Fin.ext (by dsimp only; rw [hemb]; omega)
    rw [hidx]

private theorem expect_bitVal_sub_eq_fourier {ℓ : ℕ} (i : Fin ℓ) (f : BitString ℓ → Bool)
    (u : BitString i.1) :
    (𝔼 v : BitString (ℓ - 1 - i.1), bitVal ℝ (f (joinAt i u true v))) -
    (𝔼 v : BitString (ℓ - 1 - i.1), bitVal ℝ (f (joinAt i u false v))) =
      ∑ T : Finset (Fin i.1),
        fourierCoeff (fun x => signVal (f x)) (liftPrefixSet i T) * chi ℝ T u := by
  classical
  have hbit (b : Bool) :
      𝔼 v : BitString (ℓ - 1 - i.1), bitVal ℝ (f (joinAt i u b v)) =
        (1 - 𝔼 v : BitString (ℓ - 1 - i.1), signVal (f (joinAt i u b v))) / 2 := by
    have hpt (v : BitString (ℓ - 1 - i.1)) :
        bitVal ℝ (f (joinAt i u b v)) = (1 - signVal (f (joinAt i u b v))) / 2 := by
      rw [signVal_eq_one_sub_two_mul_bitVal]; ring
    simp_rw [hpt, div_eq_mul_inv]
    rw [← Finset.expect_mul, Finset.expect_sub_distrib, Finset.expect_const univ_nonempty,
      ← div_eq_mul_inv]
  have hexp_sign (b : Bool) :
      𝔼 v : BitString (ℓ - 1 - i.1), signVal (f (joinAt i u b v)) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin ℓ) => ∀ j ∈ S, j.1 ≤ i.1),
          fourierCoeff (fun x => signVal (f x)) S *
            chi ℝ (prefixSet i S) u * (if i ∈ S then signVal b else 1) := by
    have hexpand (v : BitString (ℓ - 1 - i.1)) :
        signVal (f (joinAt i u b v)) =
          ∑ S : Finset (Fin ℓ),
            (fourierCoeff (fun x => signVal (f x)) S *
              chi ℝ (prefixSet i S) u * (if i ∈ S then signVal b else 1)) *
            chi ℝ (Finset.univ.filter fun j : Fin (ℓ - 1 - i.1) =>
              (⟨i.1 + 1 + j.1, by omega⟩ : Fin ℓ) ∈ S) v := by
      rw [← sum_fourierCoeff_mul_chi (fun x => signVal (f x)) (joinAt i u b v)]
      refine sum_congr rfl fun S _ => ?_
      rw [chi_joinAt i S u b v]; ring
    simp_rw [hexpand]
    rw [expect_sum_comm]
    simp_rw [← mul_expect, expect_chi, sum_filter]
    refine sum_congr rfl fun S _ => ?_
    have hiff : (Finset.univ.filter fun j : Fin (ℓ - 1 - i.1) =>
        (⟨i.1 + 1 + j.1, by omega⟩ : Fin ℓ) ∈ S) = ∅ ↔ ∀ j ∈ S, j.1 ≤ i.1 := by
      rw [Finset.eq_empty_iff_forall_notMem]
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro h j hjS
        by_contra hgt
        push Not at hgt
        have hmem := h ⟨j.1 - i.1 - 1, by omega⟩
        apply hmem
        convert hjS using 1
        exact Fin.ext (by dsimp only; omega)
      · intro h j hjS
        have := h _ hjS
        dsimp only at this; omega
    by_cases hle : ∀ j ∈ S, j.1 ≤ i.1
    · rw [ite_eq_left (hiff.mpr hle), mul_one, ite_eq_left hle]
    · rw [ite_eq_right (mt hiff.mp hle), mul_zero, ite_eq_right hle]
  rw [hbit true, hbit false, hexp_sign true, hexp_sign false]
  have hdiff :
      ((1 - ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin ℓ) => ∀ j ∈ S, j.1 ≤ i.1),
          fourierCoeff (fun x => signVal (f x)) S * chi ℝ (prefixSet i S) u *
            (if i ∈ S then signVal true else 1)) / 2) -
      ((1 - ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin ℓ) => ∀ j ∈ S, j.1 ≤ i.1),
          fourierCoeff (fun x => signVal (f x)) S * chi ℝ (prefixSet i S) u *
            (if i ∈ S then signVal false else 1)) / 2) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin ℓ) => i ∈ S ∧ ∀ j ∈ S, j.1 ≤ i.1),
        fourierCoeff (fun x => signVal (f x)) S * chi ℝ (prefixSet i S) u := by
    rw [← sub_div, sub_sub_sub_cancel_left, ← sum_sub_distrib, sum_div, sum_filter, sum_filter]
    refine sum_congr rfl fun S _ => ?_
    by_cases hi : i ∈ S
    · simp [hi, signVal_false, signVal_true]
    · simp [hi]
  rw [hdiff]
  symm
  refine Finset.sum_bij (fun T _ => liftPrefixSet i T) ?_ ?_ ?_ ?_
  · intro T _
    simp only [mem_filter, mem_univ, true_and, mem_liftPrefixSet]
    refine ⟨Or.inl trivial, fun j hj => ?_⟩
    rcases hj with rfl | ⟨hlt, _⟩
    · exact le_rfl
    · exact le_of_lt hlt
  · intro T₁ _ T₂ _ h
    have := congrArg (prefixSet i) h
    rwa [prefixSet_liftPrefixSet, prefixSet_liftPrefixSet] at this
  · intro S hS
    obtain ⟨hi, hle⟩ := (mem_filter.mp hS).2
    exact ⟨prefixSet i S, mem_univ _, liftPrefixSet_prefixSet i hi hle⟩
  · intro T _
    rw [prefixSet_liftPrefixSet]

/-- Fourier characterization of online influence:
`onlineInfluence i f = 𝔼_{u ~ U_i} |∑_{T ⊆ Fin i} f̂(T ∪ {i}) χ_T(u)|`. -/
theorem onlineInfluence_eq_fourier {ℓ : ℕ} (i : Fin ℓ) (f : BitString ℓ → Bool) :
    onlineInfluence i f =
      𝔼 u : BitString i.1,
        |∑ T : Finset (Fin i.1),
          fourierCoeff (fun x => signVal (f x)) (liftPrefixSet i T) * chi ℝ T u| := by
  rw [onlineInfluence]
  exact expect_congr rfl fun u _ => congrArg abs (expect_bitVal_sub_eq_fourier i f u)

/-- Two-sided Parseval bounds relating online influence to the Fourier weight on sets whose
maximum element is `i`. -/
theorem onlineInfluence_fourier_bounds {ℓ : ℕ} (i : Fin ℓ) (f : BitString ℓ → Bool) :
    onlineInfluence i f ^ 2 ≤
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin ℓ) => i ∈ S ∧ ∀ j ∈ S, j.1 ≤ i.1),
        fourierCoeff (fun x => signVal (f x)) S ^ 2 ∧
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin ℓ) => i ∈ S ∧ ∀ j ∈ S, j.1 ≤ i.1),
        fourierCoeff (fun x => signVal (f x)) S ^ 2 ≤
      onlineInfluence i f := by
  classical
  let g : BitString i.1 → ℝ := fun u =>
    ∑ T : Finset (Fin i.1),
      fourierCoeff (fun x => signVal (f x)) (liftPrefixSet i T) * chi ℝ T u
  have hg_abs_le (u : BitString i.1) : |g u| ≤ 1 := by
    dsimp only [g]
    rw [← expect_bitVal_sub_eq_fourier i f u]
    have h01 (b : Bool) :
        0 ≤ (𝔼 v : BitString (ℓ - 1 - i.1), bitVal ℝ (f (joinAt i u b v))) ∧
        (𝔼 v : BitString (ℓ - 1 - i.1), bitVal ℝ (f (joinAt i u b v))) ≤ 1 := by
      constructor
      · exact expect_nonneg fun v _ => by cases f (joinAt i u b v) <;> norm_num
      · exact expect_le univ_nonempty fun v _ => by cases f (joinAt i u b v) <;> norm_num
    rw [abs_le]
    constructor <;> linarith [h01 true, h01 false]
  have hg_parseval :
      𝔼 u : BitString i.1, g u ^ 2 =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin ℓ) => i ∈ S ∧ ∀ j ∈ S, j.1 ≤ i.1),
          fourierCoeff (fun x => signVal (f x)) S ^ 2 := by
    rw [expect_sq_eq_sum_fourierCoeff_sq]
    have hcoeff (T : Finset (Fin i.1)) :
        fourierCoeff g T = fourierCoeff (fun x => signVal (f x)) (liftPrefixSet i T) :=
      fourierCoeff_sum_mul_chi _ T
    simp_rw [hcoeff]
    refine Finset.sum_bij (fun T _ => liftPrefixSet i T) ?_ ?_ ?_ ?_
    · intro T _
      simp only [mem_filter, mem_univ, true_and, mem_liftPrefixSet]
      refine ⟨Or.inl trivial, fun j hj => ?_⟩
      rcases hj with rfl | ⟨hlt, _⟩
      · exact le_rfl
      · exact le_of_lt hlt
    · intro T₁ _ T₂ _ h
      have := congrArg (prefixSet i) h
      rwa [prefixSet_liftPrefixSet, prefixSet_liftPrefixSet] at this
    · intro S hS
      obtain ⟨hi, hle⟩ := (mem_filter.mp hS).2
      exact ⟨prefixSet i S, mem_univ _, liftPrefixSet_prefixSet i hi hle⟩
    · intro _ _; rfl
  have hoI : onlineInfluence i f = 𝔼 u : BitString i.1, |g u| :=
    onlineInfluence_eq_fourier i f
  constructor
  · rw [hoI, ← hg_parseval]
    have hcs := sq_expect_le_expect_sq (s := (Finset.univ : Finset (BitString i.1)))
      (f := fun u => |g u|)
    simpa only [sq_abs] using hcs
  · rw [hoI, ← hg_parseval]
    refine expect_le_expect fun u _ => ?_
    rw [← sq_abs, sq]
    exact mul_le_of_le_one_left (abs_nonneg _) (hg_abs_le u)

/-- Partition of nonempty subsets of `Fin ℓ` by their maximum element. -/
theorem sum_nonempty_eq_sum_max {ℓ : ℕ} (w : Finset (Fin ℓ) → ℝ) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin ℓ) => S ≠ ∅), w S =
      ∑ i : Fin ℓ, ∑ S ∈ Finset.univ.filter
        (fun S : Finset (Fin ℓ) => i ∈ S ∧ ∀ j ∈ S, j.1 ≤ i.1), w S := by
  classical
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · intro hne
      have hS : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      exact ⟨S.max' hS, Finset.max'_mem S hS, fun j hj => Finset.le_max' S j hj⟩
    · rintro ⟨i, hi, _⟩
      exact Finset.ne_empty_of_mem hi
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S hSi hSj
    obtain ⟨hiS, hile⟩ := (mem_filter.mp hSi).2
    obtain ⟨hjS, hjle⟩ := (mem_filter.mp hSj).2
    exact hij (Fin.ext (le_antisymm (hjle i hiS) (hile j hjS)))

/-- **Online Poincaré inequality and Cauchy–Schwarz upper bound**:
for every `f : BitString ℓ → Bool`,
`Var(signVal ∘ f) ≤ totalOnlineInfluence f ≤ √(ℓ · Var(signVal ∘ f))`. -/
theorem totalOnlineInfluence_bounds {ℓ : ℕ} (f : BitString ℓ → Bool) :
    𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2 ≤ totalOnlineInfluence f ∧
    totalOnlineInfluence f ≤
      Real.sqrt ((ℓ : ℝ) * 𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) := by
  rw [expect_sub_expect_sq_eq_sum_fourierCoeff_sq, sum_nonempty_eq_sum_max, totalOnlineInfluence]
  constructor
  · exact sum_le_sum fun i _ => (onlineInfluence_fourier_bounds i f).2
  · refine Real.le_sqrt_of_sq_le ?_
    calc (∑ i : Fin ℓ, onlineInfluence i f) ^ 2
        ≤ (#(Finset.univ : Finset (Fin ℓ)) : ℝ) * ∑ i : Fin ℓ, onlineInfluence i f ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ (ℓ : ℝ) * ∑ i : Fin ℓ,
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin ℓ) => i ∈ S ∧ ∀ j ∈ S, j.1 ≤ i.1),
              fourierCoeff (fun x => signVal (f x)) S ^ 2 := by
          simp only [card_univ, Fintype.card_fin]
          exact mul_le_mul_of_nonneg_left
            (sum_le_sum fun i _ => (onlineInfluence_fourier_bounds i f).1) (Nat.cast_nonneg ℓ)

/-- Maximum online influence is at least `Var(signVal ∘ f) / ℓ`. -/
theorem variance_div_le_maxOnlineInfluence {ℓ : ℕ} (hℓ : 0 < ℓ) (f : BitString ℓ → Bool) :
    (𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) / (ℓ : ℝ) ≤ maxOnlineInfluence hℓ f := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  rw [div_le_iff₀ hℓ_pos]
  calc 𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2
      ≤ totalOnlineInfluence f := (totalOnlineInfluence_bounds f).1
    _ ≤ ∑ _i : Fin ℓ, maxOnlineInfluence hℓ f :=
        sum_le_sum fun i _ => Finset.le_sup' (fun j : Fin ℓ => onlineInfluence j f) (mem_univ i)
    _ = maxOnlineInfluence hℓ f * (ℓ : ℝ) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

end CslibFrontier.BooleanAnalysis
