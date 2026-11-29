/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Combinatorics.AffineDisperser.Basic
import CslibFrontier.Foundations.Data.BitString.Affine
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# Support Size Lower Bounds for Affine Dispersers

Every `k`-affine disperser `f : BitString n → Bool` with `k ≤ n` takes both values `true` and
`false` on each of the `2 ^ (n - k)` parallel `k`-dimensional coordinate subcubes of `{0, 1}ⁿ`,
and hence both `f⁻¹(true)` and `f⁻¹(false)` have cardinality at least `2 ^ (n - k)`.

## Main results

* `Cslib.BitString.card_support_ge_of_isAffineDisperser`: every `k`-affine disperser on `n` bits
  with `k ≤ n` accepts at least `2 ^ (n - k)` inputs and rejects at least `2 ^ (n - k)` inputs.
-/

@[expose] public section

namespace Cslib.BitString

open Finset

/-- Every `k`-affine disperser on `n` bits (`k ≤ n`) accepts at least `2 ^ (n - k)` inputs and
rejects at least `2 ^ (n - k)` inputs, proved by partitioning `{0, 1}ⁿ` into `2 ^ (n - k)`
parallel `k`-dimensional coordinate subcubes. -/
theorem card_support_ge_of_isAffineDisperser {n k : ℕ} (hk : k ≤ n) {f : BitString n → Bool}
    (hf : IsAffineDisperser f k) :
    2 ^ (n - k) ≤ ((Finset.univ : Finset (BitString n)).filter fun x => f x = true).card ∧
    2 ^ (n - k) ≤ ((Finset.univ : Finset (BitString n)).filter fun x => f x = false).card := by
  classical
  let mkSub (y : BitString (n - k)) (u : BitString k) : BitString n := fun i =>
    if hi : i.1 < k then u ⟨i.1, hi⟩ else y ⟨i.1 - k, by omega⟩
  have hmk_inj (y : BitString (n - k)) : Function.Injective (mkSub y) := by
    intro u₁ u₂ h
    funext ⟨j, hj⟩
    have := congrFun h ⟨j, by omega⟩
    simpa [mkSub, hj] using this
  have hmk_aff (y : BitString (n - k)) : IsAffine (mkSub y) := by
    intro u₁ u₂ u₃
    funext i
    by_cases hi : i.1 < k
    · simp [mkSub, hi]
    · simp only [Pi.add_apply, mkSub, hi, ↓reduceDIte]
      cases y ⟨i.1 - k, by omega⟩ <;> rfl
  have hex_tf (y : BitString (n - k)) :
      (∃ u, f (mkSub y u) = true) ∧ (∃ u, f (mkSub y u) = false) := by
    obtain ⟨u₁, u₂, hne⟩ := hf (mkSub y) (hmk_aff y) (hmk_inj y)
    cases h1 : f (mkSub y u₁) <;> cases h2 : f (mkSub y u₂)
    · simp_all
    · exact ⟨⟨u₂, h2⟩, ⟨u₁, h1⟩⟩
    · exact ⟨⟨u₁, h1⟩, ⟨u₂, h2⟩⟩
    · simp_all
  choose ut hut using fun y => (hex_tf y).1
  choose uf huf using fun y => (hex_tf y).2
  have ht_inj : Function.Injective (fun y => mkSub y (ut y)) := by
    intro y₁ y₂ h
    funext ⟨j, hj⟩
    have hge : ¬ (j + k < k) := by omega
    have hev := congrFun h ⟨j + k, by omega⟩
    simpa [mkSub, hge, Nat.add_sub_cancel] using hev
  have hf_inj : Function.Injective (fun y => mkSub y (uf y)) := by
    intro y₁ y₂ h
    funext ⟨j, hj⟩
    have hge : ¬ (j + k < k) := by omega
    have hev := congrFun h ⟨j + k, by omega⟩
    simpa [mkSub, hge, Nat.add_sub_cancel] using hev
  constructor
  · calc 2 ^ (n - k) = (Finset.univ : Finset (BitString (n - k))).card := by
          simp [Fintype.card_bool, Fintype.card_fin]
      _ ≤ ((Finset.univ : Finset (BitString n)).filter fun x => f x = true).card :=
          Finset.card_le_card_of_injOn (fun y => mkSub y (ut y))
            (fun y _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, hut y⟩)
            (fun y₁ _ y₂ _ h => ht_inj h)
  · calc 2 ^ (n - k) = (Finset.univ : Finset (BitString (n - k))).card := by
          simp [Fintype.card_bool, Fintype.card_fin]
      _ ≤ ((Finset.univ : Finset (BitString n)).filter fun x => f x = false).card :=
          Finset.card_le_card_of_injOn (fun y => mkSub y (uf y))
            (fun y _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, huf y⟩)
            (fun y₁ _ y₂ _ h => hf_inj h)

end Cslib.BitString
