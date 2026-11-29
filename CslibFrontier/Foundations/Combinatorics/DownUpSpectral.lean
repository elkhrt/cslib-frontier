module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Gap and Expander Mixing for the Johnson Down-Up Walk

Combinatorial and spectral foundations for the complete simplicial complex on a finite ground set
`α`: `k`-element subset types (`KSub`), superset and subset fibers (`SupKSub`, `SubKSub`),
exact-overlap pair fibers (`OverlapPairs`), the Down and Up averaging operators (`downOp`, `upOp`),
exact second-eigenvalue contraction `𝔼[(D_{b → a} f)^2] ≤ (a / b) * 𝔼[f^2]` for mean-zero
functions on `KSub α b`, and the Expander Mixing Lemma for the bipartite inclusion / Down-Up walk.

## Main definitions

* `CslibFrontier.Combinatorics.DownUpSpectral.KSub`: subtype of `k`-element subsets of `α`.
* `CslibFrontier.Combinatorics.DownUpSpectral.SupKSub`,
  `CslibFrontier.Combinatorics.DownUpSpectral.SubKSub`,
  `CslibFrontier.Combinatorics.DownUpSpectral.OverlapPairs`: superset, subset, and exact-overlap
  pair fibers.
* `CslibFrontier.Combinatorics.DownUpSpectral.downOp`,
  `CslibFrontier.Combinatorics.DownUpSpectral.upOp`: Down and Up averaging operators between
  `KSub α b` and `KSub α a`.

## Main results

* `CslibFrontier.Combinatorics.DownUpSpectral.expect_mul_downOp_eq_expect_upOp_mul`: adjointness of
  Down and Up averaging operators under uniform expectation.
* `CslibFrontier.Combinatorics.DownUpSpectral.expect_downOp_sq_le`: spectral contraction
  `𝔼[(D_{b → a} f)^2] ≤ (a / b) * 𝔼[f^2]` for mean-zero functions `f : KSub α b → ℝ`.
* `CslibFrontier.Combinatorics.DownUpSpectral.downUp_expander_mixing`: Expander Mixing Lemma for
  the Johnson Down-Up walk.
-/

public section

namespace CslibFrontier.Combinatorics.DownUpSpectral

open Finset
open scoped BigOperators

/-! ### `k`-element subsets and basic fiber counting -/

section KSubBasics

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The type of `k`-element subsets of `α`. -/
abbrev KSub (α : Type*) (k : ℕ) : Type _ :=
  {S : Finset α // S.card = k}

/-- `ℓ`-element subsets of `α` containing a given finset `I`. -/
abbrev SupKSub {α : Type*} (I : Finset α) (ℓ : ℕ) : Type _ :=
  {S : KSub α ℓ // I ⊆ S.1}

/-- `t`-element subsets of a given finset `S`. -/
abbrev SubKSub {α : Type*} (S : Finset α) (t : ℕ) : Type _ :=
  {T : KSub α t // T.1 ⊆ S}

/-- Ordered pairs of `ℓ`-subsets of `α` with intersection of exact cardinality `a`. -/
abbrev OverlapPairs (α : Type*) [DecidableEq α] (ℓ a : ℕ) : Type _ :=
  {p : KSub α ℓ × KSub α ℓ // (p.1.1 ∩ p.2.1).card = a}

theorem card_kSub (α : Type*) [Fintype α] (k : ℕ) :
    Fintype.card (KSub α k) = (Fintype.card α).choose k := by
  classical
  rw [← Finset.card_univ, ← Finset.card_univ (α := α),
    ← Finset.card_powersetCard k (univ : Finset α)]
  refine Finset.card_bij (fun S _ ↦ S.1) ?_ ?_ ?_
  · intro S _; exact mem_powersetCard.2 ⟨subset_univ _, S.2⟩
  · intro _ _ _ _ h; exact Subtype.ext h
  · intro S hS; exact ⟨⟨S, (mem_powersetCard.1 hS).2⟩, mem_univ _, rfl⟩

theorem nonempty_kSub {α : Type*} [Fintype α] {k : ℕ} (hk : k ≤ Fintype.card α) :
    Nonempty (KSub α k) := by
  classical
  rw [← Fintype.card_pos_iff, card_kSub]
  exact Nat.choose_pos hk

theorem card_subKSub (S : Finset α) (t : ℕ) :
    Fintype.card (SubKSub S t) = S.card.choose t := by
  classical
  rw [← Finset.card_univ, ← Finset.card_powersetCard t S]
  refine Finset.card_bij (fun T _ ↦ T.1.1) ?_ ?_ ?_
  · intro T _; exact mem_powersetCard.2 ⟨T.2, T.1.2⟩
  · intro _ _ _ _ h; exact Subtype.ext (Subtype.ext h)
  · intro T hT
    rcases mem_powersetCard.1 hT with ⟨hsub, hcard⟩
    exact ⟨⟨⟨T, hcard⟩, hsub⟩, mem_univ _, rfl⟩

theorem card_supKSub (I : Finset α) {ℓ : ℕ} (hI : I.card ≤ ℓ) :
    Fintype.card (SupKSub I ℓ) = (Fintype.card α - I.card).choose (ℓ - I.card) := by
  classical
  have hcompl : (univ \ I).card = Fintype.card α - I.card := by
    rw [card_sdiff_of_subset (subset_univ I), card_univ]
  rw [← Finset.card_univ, ← hcompl, ← Finset.card_powersetCard (ℓ - I.card) (univ \ I)]
  refine Finset.card_bij (fun S _ ↦ S.1.1 \ I) ?_ ?_ ?_
  · intro S _
    refine mem_powersetCard.2 ⟨sdiff_subset_sdiff (subset_univ _) Subset.rfl, ?_⟩
    rw [card_sdiff_of_subset S.2, S.1.2]
  · intro S₁ _ S₂ _ h
    apply Subtype.ext; apply Subtype.ext
    rw [← union_sdiff_of_subset S₁.2, ← union_sdiff_of_subset S₂.2, h]
  · intro R hR
    rcases mem_powersetCard.1 hR with ⟨hRsub, hRcard⟩
    have hdisj : Disjoint I R := disjoint_of_subset_right hRsub disjoint_sdiff_self_right
    have hcard : (I ∪ R).card = ℓ := by
      rw [card_union_of_disjoint hdisj, hRcard]; omega
    refine ⟨⟨⟨I ∪ R, hcard⟩, subset_union_left⟩, mem_univ _, ?_⟩
    rw [union_sdiff_cancel_left hdisj]

theorem nonempty_supKSub {α : Type*} [Fintype α] (I : Finset α) {ℓ : ℕ}
    (hI : I.card ≤ ℓ) (hℓ : ℓ ≤ Fintype.card α) :
    Nonempty (SupKSub I ℓ) := by
  classical
  rw [← Fintype.card_pos_iff, card_supKSub I hI]
  exact Nat.choose_pos (by omega)

theorem card_overlapPairs (ℓ a : ℕ) :
    Fintype.card (OverlapPairs α ℓ a) =
      (Fintype.card α).choose ℓ * ℓ.choose a * (Fintype.card α - ℓ).choose (ℓ - a) := by
  classical
  by_cases ha : a ≤ ℓ
  · rw [← card_kSub α ℓ]
    have hsum : Fintype.card (OverlapPairs α ℓ a) =
        ∑ S₁ : KSub α ℓ,
          #{S₂ : KSub α ℓ | (S₁.1 ∩ S₂.1).card = a} := by
      rw [← Finset.card_univ]
      calc #(univ : Finset (OverlapPairs α ℓ a))
          = ∑ S₁ : KSub α ℓ, #{p : OverlapPairs α ℓ a | p.1.1 = S₁} := by
            rw [← Finset.card_biUnion]
            · congr 1; ext p; simp
            · intro x _ y _ hxy; rw [Function.onFun, disjoint_left]
              intro p hp1 hp2
              exact hxy ((mem_filter.1 hp1).2.symm.trans (mem_filter.1 hp2).2)
        _ = ∑ S₁ : KSub α ℓ, #{S₂ : KSub α ℓ | (S₁.1 ∩ S₂.1).card = a} := by
            refine Finset.sum_congr rfl fun S₁ _ ↦ Finset.card_bij (fun p _ ↦ p.1.2) ?_ ?_ ?_
            · intro p hp
              rcases mem_filter.1 hp with ⟨_, hp1⟩
              exact mem_filter.2 ⟨mem_univ _, by rw [← hp1]; exact p.2⟩
            · intro p₁ hp₁ p₂ hp₂ h
              apply Subtype.ext; apply Prod.ext
              · exact (mem_filter.1 hp₁).2.trans (mem_filter.1 hp₂).2.symm
              · exact h
            · intro S₂ hS₂
              exact ⟨⟨(S₁, S₂), (mem_filter.1 hS₂).2⟩, mem_filter.2 ⟨mem_univ _, rfl⟩, rfl⟩
    rw [hsum]
    have hfib : ∀ S₁ : KSub α ℓ,
        #{S₂ : KSub α ℓ | (S₁.1 ∩ S₂.1).card = a} =
          ℓ.choose a * (Fintype.card α - ℓ).choose (ℓ - a) := fun S₁ ↦ by
      have h1 : #{S₂ : KSub α ℓ | (S₁.1 ∩ S₂.1).card = a} =
          #(powersetCard a S₁.1 ×ˢ powersetCard (ℓ - a) (univ \ S₁.1)) := by
        refine Finset.card_bij (fun S₂ _ ↦ (S₁.1 ∩ S₂.1, S₂.1 \ S₁.1)) ?_ ?_ ?_
        · intro S₂ hS₂
          have hcard := (mem_filter.1 hS₂).2
          rw [mem_product, mem_powersetCard, mem_powersetCard]
          refine ⟨⟨inter_subset_left, hcard⟩, ⟨sdiff_subset_sdiff (subset_univ _) Subset.rfl, ?_⟩⟩
          have hsub : S₁.1 ∩ S₂.1 ⊆ S₂.1 := inter_subset_right
          have hsdiff : S₂.1 \ S₁.1 = S₂.1 \ (S₁.1 ∩ S₂.1) := by ext x; simp
          rw [hsdiff, card_sdiff_of_subset hsub, S₂.2, hcard]
        · intro S₂ _ S₂' _ h
          have h1 : S₁.1 ∩ S₂.1 = S₁.1 ∩ S₂'.1 := congrArg Prod.fst h
          have h2 : S₂.1 \ S₁.1 = S₂'.1 \ S₁.1 := congrArg Prod.snd h
          apply Subtype.ext
          rw [← sdiff_union_inter S₂.1 S₁.1, ← sdiff_union_inter S₂'.1 S₁.1,
            inter_comm S₂.1 S₁.1, inter_comm S₂'.1 S₁.1, h1, h2]
        · intro q hq
          rw [mem_product, mem_powersetCard, mem_powersetCard] at hq
          rcases hq with ⟨⟨hIsub, hIcard⟩, ⟨hYsub, hYcard⟩⟩
          have hdisj : Disjoint q.1 q.2 :=
            disjoint_sdiff_self_right.mono hIsub hYsub
          have hcard : (q.1 ∪ q.2).card = ℓ := by
            rw [card_union_of_disjoint hdisj, hIcard, hYcard]; omega
          have hinter : S₁.1 ∩ (q.1 ∪ q.2) = q.1 := by
            ext x; simp only [mem_inter, mem_union]
            constructor
            · rintro ⟨hx1, hx | hx⟩
              · exact hx
              · exact absurd hx1 (mem_sdiff.1 (hYsub hx)).2
            · intro hx; exact ⟨hIsub hx, Or.inl hx⟩
          have hsdiff : (q.1 ∪ q.2) \ S₁.1 = q.2 := by
            ext x; simp only [mem_sdiff, mem_union]
            constructor
            · rintro ⟨hx | hx, hx1⟩
              · exact absurd (hIsub hx) hx1
              · exact hx
            · intro hx; exact ⟨Or.inr hx, (mem_sdiff.1 (hYsub hx)).2⟩
          refine ⟨⟨q.1 ∪ q.2, hcard⟩, mem_filter.2 ⟨mem_univ _, by rw [hinter, hIcard]⟩,
            Prod.ext hinter hsdiff⟩
      rw [h1, card_product, card_powersetCard, card_powersetCard, S₁.2,
        card_sdiff_of_subset (subset_univ _), card_univ, S₁.2]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc]
  · have ha' : ℓ < a := Nat.lt_of_not_le ha
    rw [Nat.choose_eq_zero_of_lt ha', mul_zero, zero_mul]
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun p ↦ ?_⟩
    have hle : (p.1.1.1 ∩ p.1.2.1).card ≤ ℓ := by
      calc (p.1.1.1 ∩ p.1.2.1).card ≤ p.1.1.1.card := card_le_card inter_subset_left
        _ = ℓ := p.1.1.2
    omega

/-- Double-counting identity for `t ≤ ℓ ≤ |α|`: `C(m, t) * C(m - t, ℓ - t) = C(m, ℓ) * C(ℓ, t)`. -/
theorem choose_mul_choose_sub (m ℓ t : ℕ) (ht : t ≤ ℓ) (hℓ : ℓ ≤ m) :
    m.choose t * (m - t).choose (ℓ - t) = m.choose ℓ * ℓ.choose t := by
  have h1 := Nat.choose_mul (n := m) (k := ℓ) (s := t) ht
  have h2 : m - t - (ℓ - t) = m - ℓ := by omega
  have h3 : (m - t).choose (ℓ - t) = (m - t).choose (m - ℓ) := by
    rw [← Nat.choose_symm (by omega : ℓ - t ≤ m - t), h2]
  have h4 : (m - (ℓ - t)) = m - ℓ + t := by omega
  have h5 := Nat.choose_mul (n := m) (k := ℓ) (s := ℓ - t) (by omega : ℓ - t ≤ ℓ)
  have h6 : ℓ - (ℓ - t) = t := by omega
  rw [h6] at h5
  -- Direct factorial identity
  have hfac1 : m.choose t * t.factorial * (m - t).factorial = m.factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have hfac2 : (m - t).choose (ℓ - t) * (ℓ - t).factorial * (m - ℓ).factorial =
      (m - t).factorial := by
    rw [← h2]; exact Nat.choose_mul_factorial_mul_factorial (by omega)
  have hfac3 : m.choose ℓ * ℓ.factorial * (m - ℓ).factorial = m.factorial :=
    Nat.choose_mul_factorial_mul_factorial hℓ
  have hfac4 : ℓ.choose t * t.factorial * (ℓ - t).factorial = ℓ.factorial :=
    Nat.choose_mul_factorial_mul_factorial ht
  have hpos : 0 < t.factorial * (ℓ - t).factorial * (m - ℓ).factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc m.choose t * (m - t).choose (ℓ - t) * (t.factorial * (ℓ - t).factorial * (m - ℓ).factorial)
      = m.choose t * t.factorial *
          ((m - t).choose (ℓ - t) * (ℓ - t).factorial * (m - ℓ).factorial) := by ring
    _ = m.choose t * t.factorial * (m - t).factorial := by rw [hfac2]
    _ = m.factorial := hfac1
    _ = m.choose ℓ * ℓ.factorial * (m - ℓ).factorial := hfac3.symm
    _ = m.choose ℓ * (ℓ.choose t * t.factorial * (ℓ - t).factorial) * (m - ℓ).factorial := by
        rw [hfac4]
    _ = m.choose ℓ * ℓ.choose t * (t.factorial * (ℓ - t).factorial * (m - ℓ).factorial) := by ring

/-- Double counting of sums over nested pairs `(T, S)` with `T ⊆ S`. -/
theorem sum_down_up_eq_sum_up_down {t ℓ : ℕ} (F : KSub α t → KSub α ℓ → ℝ) :
    ∑ T : KSub α t, ∑ S : SupKSub T.1 ℓ, F T S.1 =
      ∑ S : KSub α ℓ, ∑ T : SubKSub S.1 t, F T.1 S := by
  classical
  calc ∑ T : KSub α t, ∑ S : SupKSub T.1 ℓ, F T S.1
      = ∑ T : KSub α t, ∑ S : KSub α ℓ, if T.1 ⊆ S.1 then F T S else 0 := by
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun S _ ↦ S.1) ?_ ?_ ?_ ?_
        · intro S _; exact mem_filter.2 ⟨mem_univ _, S.2⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro S hS; exact ⟨⟨S, (mem_filter.1 hS).2⟩, mem_univ _, rfl⟩
        · intro _ _; rfl
    _ = ∑ S : KSub α ℓ, ∑ T : KSub α t, if T.1 ⊆ S.1 then F T S else 0 := Finset.sum_comm
    _ = ∑ S : KSub α ℓ, ∑ T : SubKSub S.1 t, F T.1 S := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [← Finset.sum_filter]
        refine (Finset.sum_bij (fun T _ ↦ T.1) ?_ ?_ ?_ ?_).symm
        · intro T _; exact mem_filter.2 ⟨mem_univ _, T.2⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro T hT; exact ⟨⟨T, (mem_filter.1 hT).2⟩, mem_univ _, rfl⟩
        · intro _ _; rfl

/-- Double counting of expectations over nested pairs `(T, S)` with `T ⊆ S`. -/
theorem expect_down_up_eq_expect_up_down {t ℓ : ℕ} (ht : t ≤ ℓ) (hℓ : ℓ ≤ Fintype.card α)
    (F : KSub α t → KSub α ℓ → ℝ) :
    𝔼 T : KSub α t, 𝔼 S : SupKSub T.1 ℓ, F T S.1 =
      𝔼 S : KSub α ℓ, 𝔼 T : SubKSub S.1 t, F T.1 S := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  simp_rw [Fintype.expect_eq_sum_div_card]
  have hsub_card : ∀ S : KSub α ℓ, (Fintype.card (SubKSub S.1 t) : ℝ) = (ℓ.choose t : ℝ) := by
    intro S; rw [card_subKSub, S.2]
  have hsup_card : ∀ T : KSub α t,
      (Fintype.card (SupKSub T.1 ℓ) : ℝ) = ((Fintype.card α - t).choose (ℓ - t) : ℝ) := by
    intro T; rw [card_supKSub T.1 (by rw [T.2]; exact ht), T.2]
  simp_rw [hsub_card, hsup_card, ← Finset.sum_div, div_div, card_kSub]
  rw [sum_down_up_eq_sum_up_down]
  congr 1
  rw [mul_comm _ ((Fintype.card α).choose t : ℝ), mul_comm (ℓ.choose t : ℝ)]
  exact_mod_cast choose_mul_choose_sub (Fintype.card α) ℓ t ht hℓ

/-- Composition of Down-Up expectations over three nested levels `a ≤ b ≤ c ≤ |α|`. -/
theorem expect_sub_sub_eq {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (F : KSub α a → KSub α c → ℝ) :
    𝔼 S : KSub α c, 𝔼 J : SubKSub S.1 b, 𝔼 I : SubKSub J.1.1 a, F I.1 S =
      𝔼 S : KSub α c, 𝔼 I : SubKSub S.1 a, F I.1 S := by
  refine Finset.expect_congr rfl fun S _ ↦ ?_
  classical
  have h1 : ∀ J : SubKSub S.1 b,
      (Fintype.card (SubKSub J.1.1 a) : ℝ) = (b.choose a : ℝ) := fun J ↦ by
    rw [card_subKSub, J.1.2]
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  simp_rw [Fintype.expect_eq_sum_div_card, h1, ← Finset.sum_div, div_div, card_subKSub, S.2]
  have hsum : ∑ J : SubKSub S.1 b, ∑ I : SubKSub J.1.1 a, F I.1 S =
      ((c - a).choose (b - a) : ℝ) * ∑ I : SubKSub S.1 a, F I.1 S := by
    calc ∑ J : SubKSub S.1 b, ∑ I : SubKSub J.1.1 a, F I.1 S
        = ∑ J : SubKSub S.1 b, ∑ I : SubKSub S.1 a, if I.1.1 ⊆ J.1.1 then F I.1 S else 0 := by
          refine Finset.sum_congr rfl fun J _ ↦ ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun I _ ↦ ⟨I.1, I.2.trans J.2⟩) ?_ ?_ ?_ ?_
          · intro I _; exact mem_filter.2 ⟨mem_univ _, I.2⟩
          · intro _ _ _ _ h; exact Subtype.ext (congrArg (fun x : SubKSub S.1 a ↦ x.1) h)
          · intro I hI; exact ⟨⟨I.1, (mem_filter.1 hI).2⟩, mem_univ _, rfl⟩
          · intro _ _; rfl
      _ = ∑ I : SubKSub S.1 a, ∑ J : SubKSub S.1 b, if I.1.1 ⊆ J.1.1 then F I.1 S else 0 :=
          Finset.sum_comm
      _ = ∑ I : SubKSub S.1 a, ((c - a).choose (b - a) : ℝ) * F I.1 S := by
          refine Finset.sum_congr rfl fun I _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hcard : #{J : SubKSub S.1 b | I.1.1 ⊆ J.1.1} = (c - a).choose (b - a) := by
            have hsd : (S.1 \ I.1.1).card = c - a := by
              rw [card_sdiff_of_subset I.2, S.2, I.1.2]
            rw [← hsd, ← Finset.card_powersetCard (b - a) (S.1 \ I.1.1)]
            refine Finset.card_bij (fun J _ ↦ J.1.1 \ I.1.1) ?_ ?_ ?_
            · intro J hJ
              have hIJ := (mem_filter.1 hJ).2
              refine mem_powersetCard.2 ⟨sdiff_subset_sdiff J.2 Subset.rfl, ?_⟩
              rw [card_sdiff_of_subset hIJ, J.1.2, I.1.2]
            · intro J₁ hJ₁ J₂ hJ₂ h
              apply Subtype.ext; apply Subtype.ext
              rw [← union_sdiff_of_subset (mem_filter.1 hJ₁).2,
                ← union_sdiff_of_subset (mem_filter.1 hJ₂).2, h]
            · intro R hR
              rcases mem_powersetCard.1 hR with ⟨hRsub, hRcard⟩
              have hdisj : Disjoint I.1.1 R :=
                disjoint_of_subset_right hRsub disjoint_sdiff_self_right
              have hc' : (I.1.1 ∪ R).card = b := by
                rw [card_union_of_disjoint hdisj, I.1.2, hRcard]; omega
              have hsub' : I.1.1 ∪ R ⊆ S.1 :=
                union_subset I.2 (hRsub.trans sdiff_subset)
              refine ⟨⟨⟨I.1.1 ∪ R, hc'⟩, hsub'⟩, mem_filter.2 ⟨mem_univ _, subset_union_left⟩, ?_⟩
              rw [union_sdiff_cancel_left hdisj]
          exact_mod_cast hcard
      _ = ((c - a).choose (b - a) : ℝ) * ∑ I : SubKSub S.1 a, F I.1 S := by
          rw [Finset.mul_sum]
  rw [hsum]
  have hmul : (c.choose a : ℝ) * ((c - a).choose (b - a) : ℝ) =
      (c.choose b : ℝ) * (b.choose a : ℝ) := by
    exact_mod_cast choose_mul_choose_sub c b a hab hbc
  have hpos1 : (0 : ℝ) < (c.choose b : ℝ) := by exact_mod_cast Nat.choose_pos hbc
  have hpos2 : (0 : ℝ) < (b.choose a : ℝ) := by exact_mod_cast Nat.choose_pos hab
  have hpos3 : (0 : ℝ) < (c.choose a : ℝ) := by exact_mod_cast Nat.choose_pos (hab.trans hbc)
  rw [div_eq_div_iff (by positivity) hpos3.ne']
  calc ((c - a).choose (b - a) : ℝ) * (∑ I : SubKSub S.1 a, F I.1 S) * (c.choose a : ℝ)
      = ((c.choose a : ℝ) * ((c - a).choose (b - a) : ℝ)) * ∑ I : SubKSub S.1 a, F I.1 S := by
        ring
    _ = ((c.choose b : ℝ) * (b.choose a : ℝ)) * ∑ I : SubKSub S.1 a, F I.1 S := by rw [hmul]
    _ = (∑ I : SubKSub S.1 a, F I.1 S) * ((b.choose a : ℝ) * (c.choose b : ℝ)) := by ring

end KSubBasics

/-! ### Down and Up averaging operators and exact spectral contraction -/

section DownUpSpectral

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Down averaging operator `D_{b → a}` mapping functions on `KSub α b` to `KSub α a`:
`(D_{b → a} f)(I) = 𝔼_{S ⊇ I} [f(S)]`. -/
@[expose] noncomputable def downOp (b a : ℕ) (f : KSub α b → ℝ) (I : KSub α a) : ℝ :=
  𝔼 S : SupKSub I.1 b, f S.1

/-- Up averaging operator `U_{a → b}` mapping functions on `KSub α a` to `KSub α b`:
`(U_{a → b} g)(S) = 𝔼_{I ⊆ S} [g(I)]`. -/
noncomputable def upOp (a b : ℕ) (g : KSub α a → ℝ) (S : KSub α b) : ℝ :=
  𝔼 I : SubKSub S.1 a, g I.1

theorem downOp_sub_const {a b : ℕ} (hab : a ≤ b) (hb : b ≤ Fintype.card α)
    (f : KSub α b → ℝ) (c : ℝ) (I : KSub α a) :
    downOp b a (fun S ↦ f S - c) I = downOp b a f I - c := by
  have : Nonempty (SupKSub I.1 b) := nonempty_supKSub I.1 (by rw [I.2]; exact hab) hb
  unfold downOp
  rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]

theorem downOp_sq_eq_expect_pair {a b : ℕ} (f : KSub α b → ℝ) (I : KSub α a) :
    (downOp b a f I) ^ 2 =
      𝔼 S₁ : SupKSub I.1 b, 𝔼 S₂ : SupKSub I.1 b, f S₁.1 * f S₂.1 := by
  unfold downOp
  rw [sq, Finset.expect_mul]
  refine Finset.expect_congr rfl fun S₁ _ ↦ ?_
  rw [Finset.mul_expect]

theorem expect_downOp {a b : ℕ} (hab : a ≤ b) (hb : b ≤ Fintype.card α) (f : KSub α b → ℝ) :
    𝔼 I : KSub α a, downOp b a f I = 𝔼 S : KSub α b, f S := by
  unfold downOp
  rw [expect_down_up_eq_expect_up_down hab hb (fun _ S ↦ f S)]
  refine Finset.expect_congr rfl fun S _ ↦ ?_
  have : Nonempty (SubKSub S.1 a) := by
    rw [← Fintype.card_pos_iff, card_subKSub, S.2]; exact Nat.choose_pos hab
  rw [Finset.expect_const Finset.univ_nonempty]

theorem expect_mul_downOp_eq_expect_upOp_mul {a b : ℕ} (hab : a ≤ b) (hb : b ≤ Fintype.card α)
    (g : KSub α a → ℝ) (f : KSub α b → ℝ) :
    𝔼 I : KSub α a, g I * downOp b a f I = 𝔼 S : KSub α b, upOp a b g S * f S := by
  unfold downOp upOp
  simp_rw [Finset.mul_expect, Finset.expect_mul]
  exact expect_down_up_eq_expect_up_down hab hb (fun I S ↦ g I * f S)

theorem downOp_comp {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ Fintype.card α)
    (f : KSub α c → ℝ) :
    downOp b a (downOp c b f) = downOp c a f := by
  funext I
  unfold downOp
  classical
  have h1 : ∀ J : SupKSub I.1 b,
      (Fintype.card (SupKSub J.1.1 c) : ℝ) = ((Fintype.card α - b).choose (c - b) : ℝ) := fun J ↦ by
    rw [card_supKSub J.1.1 (by rw [J.1.2]; exact hbc), J.1.2]
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  simp_rw [Fintype.expect_eq_sum_div_card, h1, ← Finset.sum_div]
  rw [div_div, card_supKSub I.1 (by rw [I.2]; exact hab),
    card_supKSub I.1 (by rw [I.2]; exact hab.trans hbc), I.2]
  have hsum : ∑ J : SupKSub I.1 b, ∑ S : SupKSub J.1.1 c, f S.1 =
      ((c - a).choose (b - a) : ℝ) * ∑ S : SupKSub I.1 c, f S.1 := by
    calc ∑ J : SupKSub I.1 b, ∑ S : SupKSub J.1.1 c, f S.1
        = ∑ J : SupKSub I.1 b, ∑ S : SupKSub I.1 c, if J.1.1 ⊆ S.1.1 then f S.1 else 0 := by
          refine Finset.sum_congr rfl fun J _ ↦ ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun S _ ↦ ⟨S.1, J.2.trans S.2⟩) ?_ ?_ ?_ ?_
          · intro S _; exact mem_filter.2 ⟨mem_univ _, S.2⟩
          · intro _ _ _ _ h; exact Subtype.ext (congrArg (fun x : SupKSub I.1 c ↦ x.1) h)
          · intro S hS; exact ⟨⟨S.1, (mem_filter.1 hS).2⟩, mem_univ _, rfl⟩
          · intro _ _; rfl
      _ = ∑ S : SupKSub I.1 c, ∑ J : SupKSub I.1 b, if J.1.1 ⊆ S.1.1 then f S.1 else 0 :=
          Finset.sum_comm
      _ = ∑ S : SupKSub I.1 c, ((c - a).choose (b - a) : ℝ) * f S.1 := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hcard : #{J : SupKSub I.1 b | J.1.1 ⊆ S.1.1} = (c - a).choose (b - a) := by
            have hsd : (S.1.1 \ I.1).card = c - a := by
              rw [card_sdiff_of_subset S.2, S.1.2, I.2]
            rw [← hsd, ← Finset.card_powersetCard (b - a) (S.1.1 \ I.1)]
            refine Finset.card_bij (fun J _ ↦ J.1.1 \ I.1) ?_ ?_ ?_
            · intro J hJ
              have hJS := (mem_filter.1 hJ).2
              refine mem_powersetCard.2 ⟨sdiff_subset_sdiff hJS Subset.rfl, ?_⟩
              rw [card_sdiff_of_subset J.2, J.1.2, I.2]
            · intro J₁ _ J₂ _ h
              apply Subtype.ext; apply Subtype.ext
              rw [← union_sdiff_of_subset J₁.2, ← union_sdiff_of_subset J₂.2, h]
            · intro R hR
              rcases mem_powersetCard.1 hR with ⟨hRsub, hRcard⟩
              have hdisj : Disjoint I.1 R :=
                disjoint_of_subset_right hRsub disjoint_sdiff_self_right
              have hc' : (I.1 ∪ R).card = b := by
                rw [card_union_of_disjoint hdisj, I.2, hRcard]; omega
              have hsub' : I.1 ∪ R ⊆ S.1.1 := union_subset S.2 (hRsub.trans sdiff_subset)
              refine ⟨⟨⟨I.1 ∪ R, hc'⟩, subset_union_left⟩, mem_filter.2 ⟨mem_univ _, hsub'⟩, ?_⟩
              rw [union_sdiff_cancel_left hdisj]
          exact_mod_cast hcard
      _ = ((c - a).choose (b - a) : ℝ) * ∑ S : SupKSub I.1 c, f S.1 := by rw [Finset.mul_sum]
  rw [hsum]
  have hmul : ((Fintype.card α - a).choose (b - a) : ℝ) *
      ((Fintype.card α - b).choose (c - b) : ℝ) =
      ((Fintype.card α - a).choose (c - a) : ℝ) * ((c - a).choose (b - a) : ℝ) := by
    have h := choose_mul_choose_sub (Fintype.card α - a) (c - a) (b - a) (by omega) (by omega)
    have hsub1 : Fintype.card α - a - (b - a) = Fintype.card α - b := by omega
    have hsub2 : c - a - (b - a) = c - b := by omega
    rw [hsub1, hsub2] at h
    exact_mod_cast h
  have hpos1 : (0 : ℝ) < ((Fintype.card α - a).choose (b - a) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hpos2 : (0 : ℝ) < ((Fintype.card α - b).choose (c - b) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hpos3 : (0 : ℝ) < ((Fintype.card α - a).choose (c - a) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  rw [div_eq_div_iff (by positivity) hpos3.ne']
  calc ((c - a).choose (b - a) : ℝ) * (∑ S : SupKSub I.1 c, f S.1) *
        ((Fintype.card α - a).choose (c - a) : ℝ)
      = ((Fintype.card α - a).choose (c - a) : ℝ) * ((c - a).choose (b - a) : ℝ) *
          ∑ S : SupKSub I.1 c, f S.1 := by ring
    _ = ((Fintype.card α - a).choose (b - a) : ℝ) * ((Fintype.card α - b).choose (c - b) : ℝ) *
          ∑ S : SupKSub I.1 c, f S.1 := by rw [← hmul]
    _ = (∑ S : SupKSub I.1 c, f S.1) * (((Fintype.card α - b).choose (c - b) : ℝ) *
          ((Fintype.card α - a).choose (b - a) : ℝ)) := by ring

/-- Exact identity relating `‖U_{k → k+1} h‖²` and `‖D_{k → k-1} h‖²` on `KSub α k` via the
single-swap Johnson adjacency sum. -/
private theorem up_down_norm_identity {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ Fintype.card α)
    (h : KSub α k → ℝ) :
    𝔼 S : KSub α (k + 1), (upOp k (k + 1) h S) ^ 2 =
      ((Fintype.card α : ℝ) - 2 * (k : ℝ)) / (((k + 1 : ℕ) : ℝ) * ((Fintype.card α - k : ℕ) : ℝ)) *
          (𝔼 J : KSub α k, h J ^ 2) +
        ((k : ℝ) * ((Fintype.card α - k + 1 : ℕ) : ℝ)) /
          (((k + 1 : ℕ) : ℝ) * ((Fintype.card α - k : ℕ) : ℝ)) *
          (𝔼 T : KSub α (k - 1), (downOp k (k - 1) h T) ^ 2) := by
  classical
  set m := Fintype.card α
  -- Express both LHS and RHS in terms of `diagSum = ∑ J, h J ^ 2` and
  -- `adjSum = ∑ J₁, ∑ J₂ with (J₁ ∩ J₂).card = k - 1, h J₁ * h J₂`.
  set diagSum : ℝ := ∑ J : KSub α k, h J ^ 2
  set adjSum : ℝ :=
    ∑ J₁ : KSub α k, ∑ J₂ : KSub α k with (J₁.1 ∩ J₂.1).card = k - 1, h J₁ * h J₂
  have hm_k_pos : (0 : ℝ) < ((m - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - k)
  have hm_k1_pos : (0 : ℝ) < ((m - k + 1 : ℕ) : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hcm_k : (0 : ℝ) < (m.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ m)
  have hcm_k1 : (0 : ℝ) < (m.choose (k + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hk2
  have hcm_km1 : (0 : ℝ) < (m.choose (k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ m)
  -- Helper: number of `S : KSub α (k + 1)` containing `J₁ ∪ J₂` when `J₁ = J₂` is `m - k`,
  -- when `(J₁ ∩ J₂).card = k - 1` is `1`, else `0`.
  have hup_sum :
      ∑ S : KSub α (k + 1), (∑ J : SubKSub S.1 k, h J.1) ^ 2 =
        ((m - k : ℕ) : ℝ) * diagSum + adjSum := by
    have hstep1 : ∀ S : KSub α (k + 1),
        (∑ J : SubKSub S.1 k, h J.1) ^ 2 =
          ∑ J₁ : KSub α k, ∑ J₂ : KSub α k,
            if J₁.1 ⊆ S.1 ∧ J₂.1 ⊆ S.1 then h J₁ * h J₂ else 0 := fun S ↦ by
      rw [sq, Finset.sum_mul]
      calc ∑ J₁ : SubKSub S.1 k, h J₁.1 * ∑ J₂ : SubKSub S.1 k, h J₂.1
          = ∑ J₁ : SubKSub S.1 k, ∑ J₂ : SubKSub S.1 k, h J₁.1 * h J₂.1 := by
            refine Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
        _ = ∑ J₁ : KSub α k, ∑ J₂ : KSub α k,
              if J₁.1 ⊆ S.1 ∧ J₂.1 ⊆ S.1 then h J₁ * h J₂ else 0 := by
            have hinner : ∀ J₁ : KSub α k, J₁.1 ⊆ S.1 →
                ∑ J₂ : SubKSub S.1 k, h J₁ * h J₂.1 =
                  ∑ J₂ : KSub α k, if J₁.1 ⊆ S.1 ∧ J₂.1 ⊆ S.1 then h J₁ * h J₂ else 0 := by
              intro J₁ hJ₁
              simp_rw [hJ₁, true_and, ← Finset.sum_filter]
              refine Finset.sum_bij (fun J₂ _ ↦ J₂.1) ?_ ?_ ?_ ?_
              · intro J₂ _; exact mem_filter.2 ⟨mem_univ _, J₂.2⟩
              · intro _ _ _ _ h; exact Subtype.ext h
              · intro J₂ hJ₂; exact ⟨⟨J₂, (mem_filter.1 hJ₂).2⟩, mem_univ _, rfl⟩
              · intro _ _; rfl
            calc ∑ J₁ : SubKSub S.1 k, ∑ J₂ : SubKSub S.1 k, h J₁.1 * h J₂.1
                = ∑ J₁ : SubKSub S.1 k, ∑ J₂ : KSub α k,
                    if J₁.1.1 ⊆ S.1 ∧ J₂.1 ⊆ S.1 then h J₁.1 * h J₂ else 0 :=
                  Finset.sum_congr rfl fun J₁ _ ↦ hinner J₁.1 J₁.2
              _ = ∑ J₁ : KSub α k with J₁.1 ⊆ S.1, ∑ J₂ : KSub α k,
                    if J₁.1 ⊆ S.1 ∧ J₂.1 ⊆ S.1 then h J₁ * h J₂ else 0 := by
                  refine Finset.sum_bij (fun J₁ _ ↦ J₁.1) ?_ ?_ ?_ ?_
                  · intro J₁ _; exact mem_filter.2 ⟨mem_univ _, J₁.2⟩
                  · intro _ _ _ _ h; exact Subtype.ext h
                  · intro J₁ hJ₁; exact ⟨⟨J₁, (mem_filter.1 hJ₁).2⟩, mem_univ _, rfl⟩
                  · intro _ _; rfl
              _ = ∑ J₁ : KSub α k, ∑ J₂ : KSub α k,
                    if J₁.1 ⊆ S.1 ∧ J₂.1 ⊆ S.1 then h J₁ * h J₂ else 0 := by
                  rw [Finset.sum_filter]
                  refine Finset.sum_congr rfl fun J₁ _ ↦ ?_
                  split_ifs with h1
                  · rfl
                  · symm; refine Finset.sum_eq_zero fun J₂ _ ↦ by simp [h1]
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    have hcomm : ∑ J₁ : KSub α k, ∑ S : KSub α (k + 1), ∑ J₂ : KSub α k,
          (if J₁.1 ⊆ S.1 ∧ J₂.1 ⊆ S.1 then h J₁ * h J₂ else 0) =
        ∑ J₁ : KSub α k, ∑ J₂ : KSub α k,
          (#{S : KSub α (k + 1) | J₁.1 ⊆ S.1 ∧ J₂.1 ⊆ S.1} : ℝ) * (h J₁ * h J₂) := by
      refine Finset.sum_congr rfl fun J₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J₂ _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hcomm]
    have hcnt : ∀ J₁ J₂ : KSub α k,
        #{S : KSub α (k + 1) | J₁.1 ⊆ S.1 ∧ J₂.1 ⊆ S.1} =
          if J₁ = J₂ then m - k
          else if (J₁.1 ∩ J₂.1).card = k - 1 then 1 else 0 := fun J₁ J₂ ↦ by
      by_cases heq : J₁ = J₂
      · subst heq
        simp only [↓reduceIte, and_self]
        have h1 : #{S : KSub α (k + 1) | J₁.1 ⊆ S.1} = Fintype.card (SupKSub J₁.1 (k + 1)) := by
          rw [← Finset.card_univ]
          refine (Finset.card_bij (fun S _ ↦ S.1) ?_ ?_ ?_).symm
          · intro S _; exact mem_filter.2 ⟨mem_univ _, S.2⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro S hS; exact ⟨⟨S, (mem_filter.1 hS).2⟩, mem_univ _, rfl⟩
        rw [h1, card_supKSub J₁.1 (by rw [J₁.2]; omega), J₁.2]
        have hsub : k + 1 - k = 1 := by omega
        rw [hsub, Nat.choose_one_right]
      · simp only [heq, ↓reduceIte]
        have hunion_card : (J₁.1 ∪ J₂.1).card + (J₁.1 ∩ J₂.1).card = 2 * k := by
          have := card_union_add_card_inter J₁.1 J₂.1
          rw [J₁.2, J₂.2] at this; omega
        by_cases hadj : (J₁.1 ∩ J₂.1).card = k - 1
        · simp only [hadj, ↓reduceIte]
          have huc : (J₁.1 ∪ J₂.1).card = k + 1 := by omega
          have hfilt : filter (fun S : KSub α (k + 1) ↦ J₁.1 ⊆ S.1 ∧ J₂.1 ⊆ S.1) univ =
              {⟨J₁.1 ∪ J₂.1, huc⟩} := by
            ext S; simp only [mem_filter, mem_univ, true_and, mem_singleton]
            constructor
            · rintro ⟨h1, h2⟩
              apply Subtype.ext
              exact eq_of_subset_of_card_le (union_subset h1 h2) (by rw [S.2, huc]) |>.symm
            · rintro rfl; exact ⟨subset_union_left, subset_union_right⟩
          rw [hfilt, card_singleton]
        · simp only [hadj, ↓reduceIte]
          have hlt : (J₁.1 ∩ J₂.1).card < k := by
            have hle : (J₁.1 ∩ J₂.1).card ≤ k := by
              calc (J₁.1 ∩ J₂.1).card ≤ J₁.1.card := card_le_card inter_subset_left
                _ = k := J₁.2
            by_contra hge
            have heq_card : (J₁.1 ∩ J₂.1).card = k := by omega
            have h1 : J₁.1 ∩ J₂.1 = J₁.1 :=
              eq_of_subset_of_card_le inter_subset_left (by rw [J₁.2, heq_card])
            have h2 : J₁.1 ∩ J₂.1 = J₂.1 :=
              eq_of_subset_of_card_le inter_subset_right (by rw [J₂.2, heq_card])
            exact heq (Subtype.ext (h1.symm.trans h2))
          have hgt : k + 1 < (J₁.1 ∪ J₂.1).card := by omega
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro S _ ⟨h1, h2⟩
          have hle := card_le_card (union_subset h1 h2)
          rw [S.2] at hle; omega
    simp_rw [hcnt]
    have hsplit : ∀ J₁ : KSub α k,
        ∑ J₂ : KSub α k,
          ((if J₁ = J₂ then m - k else if (J₁.1 ∩ J₂.1).card = k - 1 then 1 else 0 : ℕ) : ℝ) *
            (h J₁ * h J₂) =
        ((m - k : ℕ) : ℝ) * h J₁ ^ 2 +
          ∑ J₂ : KSub α k with (J₁.1 ∩ J₂.1).card = k - 1, h J₁ * h J₂ := fun J₁ ↦ by
      rw [← Finset.add_sum_erase _ _ (mem_univ J₁)]
      simp only [↓reduceIte, sq]
      congr 1
      rw [Finset.sum_filter]
      have hne_self : (J₁.1 ∩ J₁.1).card ≠ k - 1 := by rw [inter_self, J₁.2]; omega
      rw [← Finset.add_sum_erase _ _ (mem_univ J₁)]
      simp only [hne_self, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun J₂ hJ₂ ↦ ?_
      have hne : J₁ ≠ J₂ := (mem_erase.1 hJ₂).1.symm
      simp only [hne, ↓reduceIte]
      split_ifs <;> simp
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Similarly for `downOp k (k - 1)`:
  have hdown_sum :
      ∑ T : KSub α (k - 1), (∑ J : SupKSub T.1 k, h J.1) ^ 2 =
        (k : ℝ) * diagSum + adjSum := by
    have hstep1 : ∀ T : KSub α (k - 1),
        (∑ J : SupKSub T.1 k, h J.1) ^ 2 =
          ∑ J₁ : KSub α k, ∑ J₂ : KSub α k,
            if T.1 ⊆ J₁.1 ∧ T.1 ⊆ J₂.1 then h J₁ * h J₂ else 0 := fun T ↦ by
      rw [sq, Finset.sum_mul]
      calc ∑ J₁ : SupKSub T.1 k, h J₁.1 * ∑ J₂ : SupKSub T.1 k, h J₂.1
          = ∑ J₁ : SupKSub T.1 k, ∑ J₂ : SupKSub T.1 k, h J₁.1 * h J₂.1 :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
        _ = ∑ J₁ : KSub α k, ∑ J₂ : KSub α k,
              if T.1 ⊆ J₁.1 ∧ T.1 ⊆ J₂.1 then h J₁ * h J₂ else 0 := by
            have hinner : ∀ J₁ : KSub α k, T.1 ⊆ J₁.1 →
                ∑ J₂ : SupKSub T.1 k, h J₁ * h J₂.1 =
                  ∑ J₂ : KSub α k, if T.1 ⊆ J₁.1 ∧ T.1 ⊆ J₂.1 then h J₁ * h J₂ else 0 := by
              intro J₁ hJ₁
              simp_rw [hJ₁, true_and, ← Finset.sum_filter]
              refine Finset.sum_bij (fun J₂ _ ↦ J₂.1) ?_ ?_ ?_ ?_
              · intro J₂ _; exact mem_filter.2 ⟨mem_univ _, J₂.2⟩
              · intro _ _ _ _ h; exact Subtype.ext h
              · intro J₂ hJ₂; exact ⟨⟨J₂, (mem_filter.1 hJ₂).2⟩, mem_univ _, rfl⟩
              · intro _ _; rfl
            calc ∑ J₁ : SupKSub T.1 k, ∑ J₂ : SupKSub T.1 k, h J₁.1 * h J₂.1
                = ∑ J₁ : SupKSub T.1 k, ∑ J₂ : KSub α k,
                    if T.1 ⊆ J₁.1.1 ∧ T.1 ⊆ J₂.1 then h J₁.1 * h J₂ else 0 :=
                  Finset.sum_congr rfl fun J₁ _ ↦ hinner J₁.1 J₁.2
              _ = ∑ J₁ : KSub α k with T.1 ⊆ J₁.1, ∑ J₂ : KSub α k,
                    if T.1 ⊆ J₁.1 ∧ T.1 ⊆ J₂.1 then h J₁ * h J₂ else 0 := by
                  refine Finset.sum_bij (fun J₁ _ ↦ J₁.1) ?_ ?_ ?_ ?_
                  · intro J₁ _; exact mem_filter.2 ⟨mem_univ _, J₁.2⟩
                  · intro _ _ _ _ h; exact Subtype.ext h
                  · intro J₁ hJ₁; exact ⟨⟨J₁, (mem_filter.1 hJ₁).2⟩, mem_univ _, rfl⟩
                  · intro _ _; rfl
              _ = ∑ J₁ : KSub α k, ∑ J₂ : KSub α k,
                    if T.1 ⊆ J₁.1 ∧ T.1 ⊆ J₂.1 then h J₁ * h J₂ else 0 := by
                  rw [Finset.sum_filter]
                  refine Finset.sum_congr rfl fun J₁ _ ↦ ?_
                  split_ifs with h1
                  · rfl
                  · symm; refine Finset.sum_eq_zero fun J₂ _ ↦ by simp [h1]
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    have hcomm : ∑ J₁ : KSub α k, ∑ T : KSub α (k - 1), ∑ J₂ : KSub α k,
          (if T.1 ⊆ J₁.1 ∧ T.1 ⊆ J₂.1 then h J₁ * h J₂ else 0) =
        ∑ J₁ : KSub α k, ∑ J₂ : KSub α k,
          (#{T : KSub α (k - 1) | T.1 ⊆ J₁.1 ∧ T.1 ⊆ J₂.1} : ℝ) * (h J₁ * h J₂) := by
      refine Finset.sum_congr rfl fun J₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J₂ _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hcomm]
    have hcnt : ∀ J₁ J₂ : KSub α k,
        #{T : KSub α (k - 1) | T.1 ⊆ J₁.1 ∧ T.1 ⊆ J₂.1} =
          if J₁ = J₂ then k
          else if (J₁.1 ∩ J₂.1).card = k - 1 then 1 else 0 := fun J₁ J₂ ↦ by
      have hsub_inter : ∀ T : KSub α (k - 1), (T.1 ⊆ J₁.1 ∧ T.1 ⊆ J₂.1) ↔ T.1 ⊆ J₁.1 ∩ J₂.1 :=
        fun _ ↦ subset_inter_iff.symm
      simp_rw [hsub_inter]
      have hcard_eq : #{T : KSub α (k - 1) | T.1 ⊆ J₁.1 ∩ J₂.1} =
          (J₁.1 ∩ J₂.1).card.choose (k - 1) := by
        rw [← card_subKSub (J₁.1 ∩ J₂.1) (k - 1), ← Finset.card_univ]
        refine (Finset.card_bij (fun T _ ↦ T.1) ?_ ?_ ?_).symm
        · intro T _; exact mem_filter.2 ⟨mem_univ _, T.2⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro T hT; exact ⟨⟨T, (mem_filter.1 hT).2⟩, mem_univ _, rfl⟩
      rw [hcard_eq]
      by_cases heq : J₁ = J₂
      · subst heq
        simp only [↓reduceIte, inter_self, J₁.2]
        rw [← Nat.choose_symm (by omega : k - 1 ≤ k)]
        have : k - (k - 1) = 1 := by omega
        rw [this, Nat.choose_one_right]
      · simp only [heq, ↓reduceIte]
        by_cases hadj : (J₁.1 ∩ J₂.1).card = k - 1
        · simp [hadj]
        · simp only [hadj, ↓reduceIte]
          have hlt : (J₁.1 ∩ J₂.1).card < k - 1 := by
            have hle : (J₁.1 ∩ J₂.1).card ≤ k := by
              calc (J₁.1 ∩ J₂.1).card ≤ J₁.1.card := card_le_card inter_subset_left
                _ = k := J₁.2
            by_contra hge
            have heq_card : (J₁.1 ∩ J₂.1).card = k := by omega
            have h1 : J₁.1 ∩ J₂.1 = J₁.1 :=
              eq_of_subset_of_card_le inter_subset_left (by rw [J₁.2, heq_card])
            have h2 : J₁.1 ∩ J₂.1 = J₂.1 :=
              eq_of_subset_of_card_le inter_subset_right (by rw [J₂.2, heq_card])
            exact heq (Subtype.ext (h1.symm.trans h2))
          exact Nat.choose_eq_zero_of_lt hlt
    simp_rw [hcnt]
    have hsplit : ∀ J₁ : KSub α k,
        ∑ J₂ : KSub α k,
          ((if J₁ = J₂ then k else if (J₁.1 ∩ J₂.1).card = k - 1 then 1 else 0 : ℕ) : ℝ) *
            (h J₁ * h J₂) =
        (k : ℝ) * h J₁ ^ 2 +
          ∑ J₂ : KSub α k with (J₁.1 ∩ J₂.1).card = k - 1, h J₁ * h J₂ := fun J₁ ↦ by
      rw [← Finset.add_sum_erase _ _ (mem_univ J₁)]
      simp only [↓reduceIte, sq]
      congr 1
      rw [Finset.sum_filter]
      have hne_self : (J₁.1 ∩ J₁.1).card ≠ k - 1 := by rw [inter_self, J₁.2]; omega
      rw [← Finset.add_sum_erase _ _ (mem_univ J₁)]
      simp only [hne_self, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun J₂ hJ₂ ↦ ?_
      have hne : J₁ ≠ J₂ := (mem_erase.1 hJ₂).1.symm
      simp only [hne, ↓reduceIte]
      split_ifs <;> simp
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Convert expectations to normalized sums and close by algebra
  have hlhs : 𝔼 S : KSub α (k + 1), (upOp k (k + 1) h S) ^ 2 =
      (((m - k : ℕ) : ℝ) * diagSum + adjSum) /
        ((m.choose (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) ^ 2)) := by
    unfold upOp
    rw [Fintype.expect_eq_sum_div_card, card_kSub]
    have hsc : ∀ S : KSub α (k + 1),
        (𝔼 J : SubKSub S.1 k, h J.1) ^ 2 =
          (∑ J : SubKSub S.1 k, h J.1) ^ 2 / (((k + 1 : ℕ) : ℝ) ^ 2) := fun S ↦ by
      rw [Fintype.expect_eq_sum_div_card, div_pow, card_subKSub, S.2]
      have : (k + 1).choose k = k + 1 := by
        rw [← Nat.choose_symm (by omega : k ≤ k + 1)]; simp
      rw [this]
    simp_rw [hsc, ← Finset.sum_div, hup_sum, div_div, mul_comm (((k + 1 : ℕ) : ℝ) ^ 2)]
    rfl
  have hrhs_down : 𝔼 T : KSub α (k - 1), (downOp k (k - 1) h T) ^ 2 =
      ((k : ℝ) * diagSum + adjSum) /
        ((m.choose (k - 1) : ℝ) * (((m - k + 1 : ℕ) : ℝ) ^ 2)) := by
    unfold downOp
    rw [Fintype.expect_eq_sum_div_card, card_kSub]
    have htc : ∀ T : KSub α (k - 1),
        (𝔼 J : SupKSub T.1 k, h J.1) ^ 2 =
          (∑ J : SupKSub T.1 k, h J.1) ^ 2 / (((m - k + 1 : ℕ) : ℝ) ^ 2) := fun T ↦ by
      rw [Fintype.expect_eq_sum_div_card, div_pow,
        card_supKSub T.1 (by rw [T.2]; omega), T.2]
      have h1 : m - (k - 1) = m - k + 1 := by omega
      have h2 : k - (k - 1) = 1 := by omega
      rw [h1, h2, Nat.choose_one_right]
    simp_rw [htc, ← Finset.sum_div, hdown_sum, div_div, mul_comm (((m - k + 1 : ℕ) : ℝ) ^ 2)]
    rfl
  have hdiag : 𝔼 J : KSub α k, h J ^ 2 = diagSum / (m.choose k : ℝ) := by
    rw [Fintype.expect_eq_sum_div_card, card_kSub]
  -- Binomial relations: `m.choose (k + 1) * (k + 1) = m.choose k * (m - k)` and
  -- `m.choose (k - 1) * (m - k + 1) = m.choose k * k`.
  have hbin1 : (m.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
      (m.choose k : ℝ) * ((m - k : ℕ) : ℝ) := by
    have h := choose_mul_choose_sub m (k + 1) k (by omega) hk2
    have h1 : (k + 1).choose k = k + 1 := by
      rw [← Nat.choose_symm (by omega : k ≤ k + 1)]; simp
    have h2 : k + 1 - k = 1 := by omega
    rw [h1, h2, Nat.choose_one_right] at h
    exact_mod_cast h.symm
  have hbin2 : (m.choose (k - 1) : ℝ) * ((m - k + 1 : ℕ) : ℝ) =
      (m.choose k : ℝ) * (k : ℝ) := by
    have h := choose_mul_choose_sub m k (k - 1) (by omega) (by omega)
    have h1 : k.choose (k - 1) = k := by
      rw [← Nat.choose_symm (by omega : k - 1 ≤ k)]
      have : k - (k - 1) = 1 := by omega
      rw [this, Nat.choose_one_right]
    have h2 : m - (k - 1) = m - k + 1 := by omega
    have h3 : k - (k - 1) = 1 := by omega
    rw [h1, h2, h3, Nat.choose_one_right] at h
    exact_mod_cast h
  have hcast1 : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
  have hcast2 : ((m - k + 1 : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_one, hcast1]
  rw [hlhs, hrhs_down, hdiag]
  have hd1 : (m.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 =
      (m.choose k : ℝ) * ((m - k : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
    calc (m.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2
        = ((m.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) * ((k + 1 : ℕ) : ℝ) := by ring
      _ = (m.choose k : ℝ) * ((m - k : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by rw [hbin1]
  have hd2 : (m.choose (k - 1) : ℝ) * ((m - k + 1 : ℕ) : ℝ) ^ 2 =
      (m.choose k : ℝ) * (k : ℝ) * ((m - k + 1 : ℕ) : ℝ) := by
    calc (m.choose (k - 1) : ℝ) * ((m - k + 1 : ℕ) : ℝ) ^ 2
        = ((m.choose (k - 1) : ℝ) * ((m - k + 1 : ℕ) : ℝ)) * ((m - k + 1 : ℕ) : ℝ) := by ring
      _ = (m.choose k : ℝ) * (k : ℝ) * ((m - k + 1 : ℕ) : ℝ) := by rw [hbin2]
  rw [hd1, hd2]
  field_simp [hcm_k.ne', hm_k_pos.ne', hk1_pos.ne', hk_pos.ne', hm_k1_pos.ne']
  rw [hcast1]
  ring

/-- Single-step spectral contraction of `downOp k (k - 1)` on mean-zero functions. -/
theorem expect_downOp_step_sq_le :
    ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card α →
      ∀ f : KSub α k → ℝ, (𝔼 S : KSub α k, f S = 0) →
        𝔼 T : KSub α (k - 1), (downOp k (k - 1) f T) ^ 2 ≤
          (((k - 1 : ℕ) : ℝ) * ((Fintype.card α - k : ℕ) : ℝ)) /
            ((k : ℝ) * ((Fintype.card α - k + 1 : ℕ) : ℝ)) *
            (𝔼 S : KSub α k, f S ^ 2) := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ hk f hf0
    set m := Fintype.card α
    by_cases hk0 : k = 0
    · subst hk0
      have hzero : ∀ T : KSub α 0, downOp 1 0 f T = 0 := fun T ↦ by
        unfold downOp
        have hT : T.1 = ∅ := Finset.card_eq_zero.1 T.2
        have h1 : 𝔼 S : SupKSub T.1 1, f S.1 = 𝔼 S : KSub α 1, f S := by
          let e : SupKSub T.1 1 ≃ KSub α 1 :=
            { toFun := fun S ↦ S.1
              invFun := fun S ↦ ⟨S, by rw [hT]; exact empty_subset _⟩
              left_inv := fun _ ↦ Subtype.ext rfl
              right_inv := fun _ ↦ rfl }
          exact Fintype.expect_equiv e _ _ (fun _ ↦ rfl)
        rw [h1, hf0]
      simp [hzero]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      -- Use duality: `‖D_{k+1 → k} f‖² = ⟨D_{k+1 → k} f, D_{k+1 → k} f⟩ = ⟨U_{k → k+1} (D f), f⟩`
      -- and Cauchy–Schwarz: `‖D f‖⁴ ≤ ‖U (D f)‖² * ‖f‖²`.
      set g : KSub α k → ℝ := downOp (k + 1) k f
      have hg0 : 𝔼 J : KSub α k, g J = 0 := by
        rw [expect_downOp (by omega) hk f, hf0]
      have h_id := up_down_norm_identity hk1 hk g
      have h_ih := ih hk1 (by omega) g hg0
      set lam : ℝ :=
        ((k : ℝ) * ((m - (k + 1) : ℕ) : ℝ)) /
          (((k + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ))
      have h_up_le : 𝔼 S : KSub α (k + 1), (upOp k (k + 1) g S) ^ 2 ≤
          lam * (𝔼 J : KSub α k, g J ^ 2) := by
        rw [h_id]
        have hc2_nn : 0 ≤ ((k : ℝ) * ((m - k + 1 : ℕ) : ℝ)) /
            (((k + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ)) := by positivity
        have hstep := mul_le_mul_of_nonneg_left h_ih hc2_nn
        have hcoeff_eq :
            ((m : ℝ) - 2 * (k : ℝ)) / (((k + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ)) +
              ((k : ℝ) * ((m - k + 1 : ℕ) : ℝ)) / (((k + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ)) *
                ((((k - 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ)) /
                  ((k : ℝ) * ((m - k + 1 : ℕ) : ℝ))) = lam := by
          dsimp only [lam]
          have hpos1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
          have hpos2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have hpos3 : (0 : ℝ) < ((m - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - k)
          have hpos4 : (0 : ℝ) < ((m - k + 1 : ℕ) : ℝ) := by positivity
          have hcm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
          have hcm2 : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
          have hcm3 : ((m - (k + 1) : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) - 1 := by
            rw [Nat.cast_sub hk, Nat.cast_add, Nat.cast_one]; ring
          field_simp [hpos1.ne', hpos2.ne', hpos3.ne', hpos4.ne']
          rw [hcm1, hcm2, hcm3]
          ring
        change ((m : ℝ) - 2 * (k : ℝ)) / (((k + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ)) *
            (𝔼 J : KSub α k, g J ^ 2) +
            ((k : ℝ) * ((m - k + 1 : ℕ) : ℝ)) / (((k + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ)) *
            (𝔼 T : KSub α (k - 1), (downOp k (k - 1) g T) ^ 2) ≤
            lam * (𝔼 J : KSub α k, g J ^ 2)
        calc ((m : ℝ) - 2 * (k : ℝ)) / (((k + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ)) *
                (𝔼 J : KSub α k, g J ^ 2) +
                ((k : ℝ) * ((m - k + 1 : ℕ) : ℝ)) / (((k + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ)) *
                (𝔼 T : KSub α (k - 1), (downOp k (k - 1) g T) ^ 2)
            ≤ ((m : ℝ) - 2 * (k : ℝ)) / (((k + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ)) *
                (𝔼 J : KSub α k, g J ^ 2) +
                ((k : ℝ) * ((m - k + 1 : ℕ) : ℝ)) / (((k + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ)) *
                ((((k - 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ)) /
                  ((k : ℝ) * ((m - k + 1 : ℕ) : ℝ)) * (𝔼 J : KSub α k, g J ^ 2)) := by linarith
          _ = (((m : ℝ) - 2 * (k : ℝ)) / (((k + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ)) +
                ((k : ℝ) * ((m - k + 1 : ℕ) : ℝ)) / (((k + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ)) *
                  ((((k - 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ)) /
                    ((k : ℝ) * ((m - k + 1 : ℕ) : ℝ)))) * (𝔼 J : KSub α k, g J ^ 2) := by ring
          _ = lam * (𝔼 J : KSub α k, g J ^ 2) := by rw [hcoeff_eq]
      -- Now `‖g‖² = ⟨g, D f⟩ = ⟨U g, f⟩ ≤ √(‖U g‖² * ‖f‖²)`
      have hinner : 𝔼 J : KSub α k, g J ^ 2 =
          𝔼 S : KSub α (k + 1), upOp k (k + 1) g S * f S := by
        simpa [sq] using expect_mul_downOp_eq_expect_upOp_mul (by omega : k ≤ k + 1) hk g f
      have hcs : (𝔼 J : KSub α k, g J ^ 2) ^ 2 ≤
          (𝔼 S : KSub α (k + 1), (upOp k (k + 1) g S) ^ 2) *
            (𝔼 S : KSub α (k + 1), f S ^ 2) := by
        rw [hinner, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
          Fintype.expect_eq_sum_div_card, div_pow, div_mul_div_comm, ← sq]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact Finset.sum_mul_sq_le_sq_mul_sq univ (upOp k (k + 1) g) f
      have hsq_le : (𝔼 J : KSub α k, g J ^ 2) ^ 2 ≤
          (lam * (𝔼 J : KSub α k, g J ^ 2)) * (𝔼 S : KSub α (k + 1), f S ^ 2) := by
        have hf2_nn : 0 ≤ 𝔼 S : KSub α (k + 1), f S ^ 2 :=
          Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
        exact hcs.trans (mul_le_mul_of_nonneg_right h_up_le hf2_nn)
      have hg2_nn : 0 ≤ 𝔼 J : KSub α k, g J ^ 2 := Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
      have hgoal_eq :
          (((k + 1 - 1 : ℕ) : ℝ) * ((m - (k + 1) : ℕ) : ℝ)) /
            (((k + 1 : ℕ) : ℝ) * ((m - (k + 1) + 1 : ℕ) : ℝ)) = lam := by
        have hsub : m - (k + 1) + 1 = m - k := by omega
        simp [lam, hsub]
      rw [hgoal_eq]
      change 𝔼 J : KSub α k, g J ^ 2 ≤ lam * (𝔼 S : KSub α (k + 1), f S ^ 2)
      by_cases hgz : 𝔼 J : KSub α k, g J ^ 2 = 0
      · rw [hgz]
        have hf2_nn : 0 ≤ 𝔼 S : KSub α (k + 1), f S ^ 2 :=
          Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
        have hlam_nn : 0 ≤ lam := by positivity
        exact mul_nonneg hlam_nn hf2_nn
      · have hg2_pos : 0 < 𝔼 J : KSub α k, g J ^ 2 := lt_of_le_of_ne hg2_nn (Ne.symm hgz)
        nlinarith

/-- Multi-step spectral contraction of `downOp b a` on mean-zero functions:
`𝔼[(D_{b → a} f)^2] ≤ (a / b) * 𝔼[f^2]`. -/
theorem expect_downOp_sq_le {a b : ℕ} (hab : a ≤ b) (hb : b ≤ Fintype.card α)
    (f : KSub α b → ℝ) (hf0 : 𝔼 S : KSub α b, f S = 0) :
    𝔼 I : KSub α a, (downOp b a f I) ^ 2 ≤
      ((a : ℝ) / (b : ℝ)) * (𝔼 S : KSub α b, f S ^ 2) := by
  have hexact : ∀ d : ℕ, ∀ b' : ℕ, a + d = b' → b' ≤ Fintype.card α →
      ∀ f' : KSub α b' → ℝ, (𝔼 S : KSub α b', f' S = 0) →
        𝔼 I : KSub α a, (downOp b' a f' I) ^ 2 ≤
          ((a : ℝ) / (b' : ℝ)) * (𝔼 S : KSub α b', f' S ^ 2) := by
    intro d
    induction d with
    | zero =>
      intro b' hEq _ f' _
      have hab' : a = b' := by omega
      subst hab'
      have hself : downOp a a f' = f' := by
        funext I
        unfold downOp
        have huniq : ∀ S : SupKSub I.1 a, S.1 = I := fun S ↦
          Subtype.ext (eq_of_subset_of_card_le S.2 (by rw [S.1.2, I.2])).symm
        have : Unique (SupKSub I.1 a) :=
          { default := ⟨I, Subset.rfl⟩
            uniq := fun S ↦ Subtype.ext (huniq S) }
        rw [Fintype.expect_eq_sum_div_card]
        simp only [Fintype.card_unique, Nat.cast_one, div_one, Fintype.sum_unique]
        exact congrArg f' (huniq default)
      rw [hself]
      by_cases ha0 : a = 0
      · subst ha0
        have h0 : ∀ S : KSub α 0, f' S = 0 := fun S ↦ by
          have : Unique (KSub α 0) :=
            { default := ⟨∅, rfl⟩
              uniq := fun J ↦ Subtype.ext (Finset.card_eq_zero.1 J.2) }
          have h := ‹𝔼 S : KSub α 0, f' S = 0›
          rw [Fintype.expect_eq_sum_div_card] at h
          simp only [Fintype.card_unique, Nat.cast_one, div_one, Fintype.sum_unique] at h
          have hS : S = default := Unique.eq_default S
          rw [hS]; exact h
        simp [h0]
      · have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha0
        rw [div_self ha_pos.ne', one_mul]
    | succ d ih =>
      intro b' hEq hb' f' hf0'
      have hb1 : 1 ≤ b' := by omega
      have ha_le : a ≤ b' - 1 := by omega
      have hcomp : downOp b' a f' = downOp (b' - 1) a (downOp b' (b' - 1) f') :=
        (downOp_comp ha_le (by omega) hb' f').symm
      rw [hcomp]
      have hg0 : 𝔼 T : KSub α (b' - 1), downOp b' (b' - 1) f' T = 0 := by
        rw [expect_downOp (by omega) hb' f', hf0']
      have h1 := ih (b' - 1) (by omega) (by omega) (downOp b' (b' - 1) f') hg0
      have h2 := expect_downOp_step_sq_le b' hb1 hb' f' hf0'
      have hstep_le :
          (((b' - 1 : ℕ) : ℝ) * ((Fintype.card α - b' : ℕ) : ℝ)) /
            ((b' : ℝ) * ((Fintype.card α - b' + 1 : ℕ) : ℝ)) ≤
            ((b' - 1 : ℕ) : ℝ) / (b' : ℝ) := by
        have hpos1 : (0 : ℝ) < (b' : ℝ) := by exact_mod_cast hb1
        have hpos2 : (0 : ℝ) < ((Fintype.card α - b' + 1 : ℕ) : ℝ) := by positivity
        rw [div_le_div_iff₀ (by positivity) hpos1]
        have hle : ((Fintype.card α - b' : ℕ) : ℝ) ≤ ((Fintype.card α - b' + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_succ _
        have hmul_nn : 0 ≤ ((b' - 1 : ℕ) : ℝ) * (b' : ℝ) := by positivity
        nlinarith
      have hf2_nn : 0 ≤ 𝔼 S : KSub α b', f' S ^ 2 := Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
      have h2' : 𝔼 T : KSub α (b' - 1), (downOp b' (b' - 1) f' T) ^ 2 ≤
          (((b' - 1 : ℕ) : ℝ) / (b' : ℝ)) * (𝔼 S : KSub α b', f' S ^ 2) :=
        h2.trans (mul_le_mul_of_nonneg_right hstep_le hf2_nn)
      have ha_nn : 0 ≤ (a : ℝ) / ((b' - 1 : ℕ) : ℝ) := by positivity
      calc 𝔼 I : KSub α a, (downOp (b' - 1) a (downOp b' (b' - 1) f') I) ^ 2
          ≤ ((a : ℝ) / ((b' - 1 : ℕ) : ℝ)) *
              (𝔼 T : KSub α (b' - 1), (downOp b' (b' - 1) f' T) ^ 2) := h1
        _ ≤ ((a : ℝ) / ((b' - 1 : ℕ) : ℝ)) *
              ((((b' - 1 : ℕ) : ℝ) / (b' : ℝ)) * (𝔼 S : KSub α b', f' S ^ 2)) :=
            mul_le_mul_of_nonneg_left h2' ha_nn
        _ ≤ ((a : ℝ) / (b' : ℝ)) * (𝔼 S : KSub α b', f' S ^ 2) := by
            by_cases hbm1 : b' - 1 = 0
            · have ha0 : a = 0 := by omega
              subst ha0; simp
            · have hpos : (0 : ℝ) < ((b' - 1 : ℕ) : ℝ) := by
                exact_mod_cast Nat.pos_of_ne_zero hbm1
              have hsimp : ((a : ℝ) / ((b' - 1 : ℕ) : ℝ)) * (((b' - 1 : ℕ) : ℝ) / (b' : ℝ)) =
                  (a : ℝ) / (b' : ℝ) := by field_simp [hpos.ne']
              rw [← mul_assoc, hsimp]
  exact hexact (b - a) b (by omega) hb f hf0

/-- Expander Mixing Lemma for the PSD Down-Up walk `P_{b → a → b}` on `KSub α b`. -/
theorem downUp_expander_mixing {a b : ℕ} (hab : a ≤ b) (hb : b ≤ Fintype.card α)
    (A B : Finset (KSub α b)) :
    let indA : KSub α b → ℝ := fun S ↦ if S ∈ A then 1 else 0
    let indB : KSub α b → ℝ := fun S ↦ if S ∈ B then 1 else 0
    let μA : ℝ := 𝔼 S : KSub α b, indA S
    let μB : ℝ := 𝔼 S : KSub α b, indB S
    𝔼 I : KSub α a, downOp b a indA I * downOp b a indB I ≤
      μA * μB + ((a : ℝ) / (b : ℝ)) * Real.sqrt (μA * μB) := by
  intro indA indB μA μB
  have : Nonempty (KSub α b) := nonempty_kSub hb
  have : Nonempty (KSub α a) := nonempty_kSub (hab.trans hb)
  let fA : KSub α b → ℝ := fun S ↦ indA S - μA
  let fB : KSub α b → ℝ := fun S ↦ indB S - μB
  have hfA0 : 𝔼 S : KSub α b, fA S = 0 := by
    simp [fA, μA, Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]
  have hfB0 : 𝔼 S : KSub α b, fB S = 0 := by
    simp [fB, μB, Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]
  have hDA : ∀ I : KSub α a, downOp b a indA I = μA + downOp b a fA I := fun I ↦ by
    have : Nonempty (SupKSub I.1 b) := nonempty_supKSub I.1 (by rw [I.2]; exact hab) hb
    unfold downOp
    simp [fA, Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]
  have hDB : ∀ I : KSub α a, downOp b a indB I = μB + downOp b a fB I := fun I ↦ by
    have : Nonempty (SupKSub I.1 b) := nonempty_supKSub I.1 (by rw [I.2]; exact hab) hb
    unfold downOp
    simp [fB, Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]
  have hDfA0 : 𝔼 I : KSub α a, downOp b a fA I = 0 := by
    rw [expect_downOp hab hb fA, hfA0]
  have hDfB0 : 𝔼 I : KSub α a, downOp b a fB I = 0 := by
    rw [expect_downOp hab hb fB, hfB0]
  have hexpand : 𝔼 I : KSub α a, downOp b a indA I * downOp b a indB I =
      μA * μB + 𝔼 I : KSub α a, downOp b a fA I * downOp b a fB I := by
    simp_rw [hDA, hDB, add_mul, mul_add]
    rw [Finset.expect_add_distrib, Finset.expect_add_distrib, Finset.expect_add_distrib,
      Finset.expect_const Finset.univ_nonempty]
    have h1 : 𝔼 I : KSub α a, μA * downOp b a fB I = 0 := by
      rw [← Finset.mul_expect, hDfB0, mul_zero]
    have h2 : 𝔼 I : KSub α a, downOp b a fA I * μB = 0 := by
      rw [← Finset.expect_mul, hDfA0, zero_mul]
    rw [h1, h2]
    ring
  rw [hexpand]
  have hnormA : 𝔼 S : KSub α b, fA S ^ 2 ≤ μA := by
    have hsq : ∀ S : KSub α b, indA S ^ 2 = indA S := fun S ↦ by
      dsimp only [indA]; split_ifs <;> norm_num
    have h1 : 𝔼 S : KSub α b, fA S ^ 2 = μA - μA ^ 2 := by
      have hexp : ∀ S : KSub α b, fA S ^ 2 = indA S - 2 * μA * indA S + μA ^ 2 := fun S ↦ by
        dsimp only [fA]; rw [sub_sq, hsq]; ring
      simp_rw [hexp]
      rw [Finset.expect_add_distrib, Finset.expect_sub_distrib,
        Finset.expect_const Finset.univ_nonempty]
      have hm : 𝔼 S : KSub α b, 2 * μA * indA S = 2 * μA * μA := by
        rw [← Finset.mul_expect]
      rw [hm]
      change μA - 2 * μA * μA + μA ^ 2 = μA - μA ^ 2
      ring
    rw [h1]; nlinarith [sq_nonneg μA]
  have hnormB : 𝔼 S : KSub α b, fB S ^ 2 ≤ μB := by
    have hsq : ∀ S : KSub α b, indB S ^ 2 = indB S := fun S ↦ by
      dsimp only [indB]; split_ifs <;> norm_num
    have h1 : 𝔼 S : KSub α b, fB S ^ 2 = μB - μB ^ 2 := by
      have hexp : ∀ S : KSub α b, fB S ^ 2 = indB S - 2 * μB * indB S + μB ^ 2 := fun S ↦ by
        dsimp only [fB]; rw [sub_sq, hsq]; ring
      simp_rw [hexp]
      rw [Finset.expect_add_distrib, Finset.expect_sub_distrib,
        Finset.expect_const Finset.univ_nonempty]
      have hm : 𝔼 S : KSub α b, 2 * μB * indB S = 2 * μB * μB := by
        rw [← Finset.mul_expect]
      rw [hm]
      change μB - 2 * μB * μB + μB ^ 2 = μB - μB ^ 2
      ring
    rw [h1]; nlinarith [sq_nonneg μB]
  have hcs : (𝔼 I : KSub α a, downOp b a fA I * downOp b a fB I) ^ 2 ≤
      (𝔼 I : KSub α a, (downOp b a fA I) ^ 2) * (𝔼 I : KSub α a, (downOp b a fB I) ^ 2) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
      Fintype.expect_eq_sum_div_card, div_pow, div_mul_div_comm, ← sq]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact Finset.sum_mul_sq_le_sq_mul_sq univ (downOp b a fA) (downOp b a fB)
  have hDfA_le : 𝔼 I : KSub α a, (downOp b a fA I) ^ 2 ≤ ((a : ℝ) / (b : ℝ)) * μA :=
    (expect_downOp_sq_le hab hb fA hfA0).trans (mul_le_mul_of_nonneg_left hnormA (by positivity))
  have hDfB_le : 𝔼 I : KSub α a, (downOp b a fB I) ^ 2 ≤ ((a : ℝ) / (b : ℝ)) * μB :=
    (expect_downOp_sq_le hab hb fB hfB0).trans (mul_le_mul_of_nonneg_left hnormB (by positivity))
  have hμA_nn : 0 ≤ μA :=
    Finset.expect_nonneg fun S _ ↦ by dsimp only [indA]; split_ifs <;> norm_num
  have hμB_nn : 0 ≤ μB :=
    Finset.expect_nonneg fun S _ ↦ by dsimp only [indB]; split_ifs <;> norm_num
  have hprod_le : (𝔼 I : KSub α a, downOp b a fA I * downOp b a fB I) ^ 2 ≤
      (((a : ℝ) / (b : ℝ)) * Real.sqrt (μA * μB)) ^ 2 := by
    calc (𝔼 I : KSub α a, downOp b a fA I * downOp b a fB I) ^ 2
        ≤ (𝔼 I : KSub α a, (downOp b a fA I) ^ 2) * (𝔼 I : KSub α a, (downOp b a fB I) ^ 2) := hcs
      _ ≤ (((a : ℝ) / (b : ℝ)) * μA) * (((a : ℝ) / (b : ℝ)) * μB) :=
          mul_le_mul hDfA_le hDfB_le (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = ((a : ℝ) / (b : ℝ)) ^ 2 * (μA * μB) := by ring
      _ = (((a : ℝ) / (b : ℝ)) * Real.sqrt (μA * μB)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg hμA_nn hμB_nn)]
  have hlin : 𝔼 I : KSub α a, downOp b a fA I * downOp b a fB I ≤
      ((a : ℝ) / (b : ℝ)) * Real.sqrt (μA * μB) := by
    have hnn : 0 ≤ ((a : ℝ) / (b : ℝ)) * Real.sqrt (μA * μB) := by positivity
    nlinarith [sq_nonneg (𝔼 I : KSub α a, downOp b a fA I * downOp b a fB I -
      ((a : ℝ) / (b : ℝ)) * Real.sqrt (μA * μB))]
  linarith

end DownUpSpectral

/-! ### Ensembles, majority decoding, and agreement error -/


end CslibFrontier.Combinatorics.DownUpSpectral
