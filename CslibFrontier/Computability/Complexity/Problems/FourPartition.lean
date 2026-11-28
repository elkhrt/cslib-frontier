/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.FourPartitionGadget
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strong NP-Completeness of Unary 4-Partition

Correctness of the mixed-radix Newton power-sum reduction `x3cToFourPartition` from
`Cslib.Complexity.ThreeExactCover` to `UnaryFourPartition`, establishing
`UnaryFourPartition_npComplete`.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

private theorem sig_bounds_of_triple {N : ℕ} {τ : List ℕ}
    (hl : τ.length = 3) (hbd : ∀ u ∈ τ, u < N) :
    sig1 τ ≤ 3 * N ∧ sig2 τ ≤ 3 * N * N ∧ sig3 τ ≤ 3 * N * N * N := by
  have h3 : ∃ x y z, τ = [x, y, z] := by
    rcases τ with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩
    · exact absurd hl (by simp)
    · exact absurd hl (by simp)
    · exact absurd hl (by simp)
    · exact ⟨x, y, z, rfl⟩
    · exact absurd hl (by simp)
  rcases h3 with ⟨x, y, z, rfl⟩
  have hx : x + 1 ≤ N := hbd x (by simp)
  have hy : y + 1 ≤ N := hbd y (by simp)
  have hz : z + 1 ≤ N := hbd z (by simp)
  have hx2 := Nat.mul_le_mul hx hx
  have hy2 := Nat.mul_le_mul hy hy
  have hz2 := Nat.mul_le_mul hz hz
  have hx3 := Nat.mul_le_mul hx2 hx
  have hy3 := Nat.mul_le_mul hy2 hy
  have hz3 := Nat.mul_le_mul hz2 hz
  simp only [sig1, sig2, sig3, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  exact ⟨by omega, by nlinarith, by nlinarith⟩

private theorem classify_real_quad {N t : ℕ} {T : List (List ℕ)}
    (htlen : T.length = t)
    (hTspec : ∀ τ ∈ T, τ.length = 3 ∧ ∀ u ∈ τ, u < N)
    {q : List Item4} (hlen : q.length = 4)
    (hvalid : ∀ it ∈ q, match it with
      | .ts j | .tu j | .itemA j | .itemB j => j < t
      | .elem u _ => u < N
      | .itemC _ => True)
    (hdig_fn : ∀ i1 i2 i3 i4, q = [i1, i2, i3, i4] →
      (((item4Digit N t T i1).add (item4Digit N t T i2)).add
        (item4Digit N t T i3)).add (item4Digit N t T i4) = target4Digit N t)
    (hreal : ∃ u, Item4.elem u true ∈ q) :
    ∃ j u1 u2 u3, j < t ∧ q.Perm [.ts j, .elem u1 true, .elem u2 true, .elem u3 true] ∧
      [u1, u2, u3].Perm (T.getD j []) := by
  rcases hreal with ⟨u0, hu0⟩
  have h4 : ∃ i1 i2 i3 i4, q = [i1, i2, i3, i4] := by
    rcases q with _ | ⟨i1, _ | ⟨i2, _ | ⟨i3, _ | ⟨i4, _ | _⟩⟩⟩⟩
    · exact absurd hlen (by simp)
    · exact absurd hlen (by simp)
    · exact absurd hlen (by simp)
    · exact absurd hlen (by simp)
    · exact ⟨i1, i2, i3, i4, rfl⟩
    · exact absurd hlen (by simp)
  rcases h4 with ⟨i1, i2, i3, i4, rfl⟩
  have hdig := hdig_fn i1 i2 i3 i4 rfl
  have hd5 : (item4Digit N t T i1).d5 + (item4Digit N t T i2).d5 +
      (item4Digit N t T i3).d5 + (item4Digit N t T i4).d5 = 16 := congrArg Digit7.d5 hdig
  have hd4 : (item4Digit N t T i1).d4 + (item4Digit N t T i2).d4 +
      (item4Digit N t T i3).d4 + (item4Digit N t T i4).d4 = 3 := congrArg Digit7.d4 hdig
  have h5p : ∀ it, let x := (item4Digit N t T it).d5; x = 10 ∨ x = 4 ∨ x = 2 ∨ x = 1 := by
    intro it; cases it <;> simp [item4Digit]
  have hhas2 : (item4Digit N t T i1).d5 = 2 ∨ (item4Digit N t T i2).d5 = 2 ∨
      (item4Digit N t T i3).d5 = 2 ∨ (item4Digit N t T i4).d5 = 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu0
    rcases hu0 with rfl | rfl | rfl | rfl <;> simp [item4Digit]
  have c1 := h5p i1; have c2 := h5p i2; have c3 := h5p i3; have c4 := h5p i4
  have h10 : (item4Digit N t T i1).d5 = 10 ∨ (item4Digit N t T i2).d5 = 10 ∨
      (item4Digit N t T i3).d5 = 10 ∨ (item4Digit N t T i4).d5 = 10 := by
    by_contra hn
    have : (item4Digit N t T i1).d5 ≤ 4 := by omega
    have : (item4Digit N t T i2).d5 ≤ 4 := by omega
    have : (item4Digit N t T i3).d5 ≤ 4 := by omega
    have : (item4Digit N t T i4).d5 ≤ 4 := by omega
    omega
  have h6 : ∀ a b c : ℕ, (a = 10 ∨ a = 4 ∨ a = 2 ∨ a = 1) →
      (b = 10 ∨ b = 4 ∨ b = 2 ∨ b = 1) → (c = 10 ∨ c = 4 ∨ c = 2 ∨ c = 1) →
      a + b + c = 6 → (a = 2 ∨ b = 2 ∨ c = 2) → a = 2 ∧ b = 2 ∧ c = 2 := by
    intro a b c _ _ _ _ _; omega
  have reorder : ∃ a b c d, [i1, i2, i3, i4].Perm [a, b, c, d] ∧
      (item4Digit N t T a).d5 = 10 ∧ (item4Digit N t T b).d5 = 2 ∧
      (item4Digit N t T c).d5 = 2 ∧ (item4Digit N t T d).d5 = 2 := by
    rcases h10 with a1 | a2 | a3 | a4
    · obtain ⟨b2, b3, b4⟩ := h6 _ _ _ c2 c3 c4 (by omega) (by omega)
      exact ⟨i1, i2, i3, i4, List.Perm.refl _, a1, b2, b3, b4⟩
    · obtain ⟨b1, b3, b4⟩ := h6 _ _ _ c1 c3 c4 (by omega) (by omega)
      exact ⟨i2, i1, i3, i4, List.Perm.swap _ _ _, a2, b1, b3, b4⟩
    · obtain ⟨b1, b2, b4⟩ := h6 _ _ _ c1 c2 c4 (by omega) (by omega)
      exact ⟨i3, i1, i2, i4,
        (List.Perm.cons i1 (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _), a3, b1, b2, b4⟩
    · obtain ⟨b1, b2, b3⟩ := h6 _ _ _ c1 c2 c3 (by omega) (by omega)
      exact ⟨i4, i1, i2, i3,
        ((List.Perm.cons i1 (List.Perm.cons i2 (List.Perm.swap _ _ _))).trans
          (List.Perm.cons i1 (List.Perm.swap _ _ _))).trans (List.Perm.swap _ _ _),
        a4, b1, b2, b3⟩
  obtain ⟨a, b, c, d, hp, ha5, hb5, hc5, hd5'⟩ := reorder
  have hsum_d : ∀ f : Item4 → ℕ, f a + f b + f c + f d = f i1 + f i2 + f i3 + f i4 := by
    intro f
    have hs := (hp.map f).sum_eq
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hs
    omega
  have hd4' : (item4Digit N t T a).d4 + (item4Digit N t T b).d4 +
      (item4Digit N t T c).d4 + (item4Digit N t T d).d4 = 3 :=
    (hsum_d (fun it => (item4Digit N t T it).d4)).trans hd4
  have hreal_in : Item4.elem u0 true ∈ [a, b, c, d] := hp.mem_iff.mp hu0
  have hb_el : ∃ u r, b = .elem u r := by
    cases b with
    | elem u r => exact ⟨u, r, rfl⟩
    | _ => exact absurd hb5 (by simp [item4Digit])
  have hc_el : ∃ u r, c = .elem u r := by
    cases c with
    | elem u r => exact ⟨u, r, rfl⟩
    | _ => exact absurd hc5 (by simp [item4Digit])
  have hd_el : ∃ u r, d = .elem u r := by
    cases d with
    | elem u r => exact ⟨u, r, rfl⟩
    | _ => exact absurd hd5' (by simp [item4Digit])
  obtain ⟨u1, r1, rfl⟩ := hb_el
  obtain ⟨u2, r2, rfl⟩ := hc_el
  obtain ⟨u3, r3, rfl⟩ := hd_el
  have ha_ts : ∃ j, a = .ts j := by
    cases a with
    | ts j => exact ⟨j, rfl⟩
    | tu j =>
      exfalso
      change 3 + (if r1 = true then 1 else 0) + (if r2 = true then 1 else 0) +
        (if r3 = true then 1 else 0) = 3 at hd4'
      simp only [List.mem_cons, reduceCtorEq, Item4.elem.injEq, List.not_mem_nil,
        or_false, false_or] at hreal_in
      rcases hreal_in with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [↓reduceIte] at hd4' <;>
        omega
    | _ => exfalso; exact absurd ha5 (by simp [item4Digit])
  obtain ⟨j, rfl⟩ := ha_ts
  have hr : r1 = true ∧ r2 = true ∧ r3 = true := by
    change 0 + (if r1 = true then 1 else 0) + (if r2 = true then 1 else 0) +
      (if r3 = true then 1 else 0) = 3 at hd4'
    cases r1 <;> cases r2 <;> cases r3 <;> simp at hd4' ⊢
  rcases hr with ⟨rfl, rfl, rfl⟩
  have hj : j < t := hvalid (.ts j) (hp.mem_iff.mpr (by simp))
  have hjT : j < T.length := htlen ▸ hj
  have hmem : T.getD j [] ∈ T := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjT, Option.getD_some]
    exact List.getElem_mem hjT
  obtain ⟨hl, hbd⟩ := hTspec _ hmem
  obtain ⟨s1, s2, s3⟩ := sig_bounds_of_triple hl hbd
  have e0 : 3 * N + 1 - sig1 (T.getD j []) + (u1 + 1) + (u2 + 1) + (u3 + 1) = 3 * N + 1 :=
    (hsum_d (fun it => (item4Digit N t T it).d0)).trans (congrArg Digit7.d0 hdig)
  have e1 : 3 * N * N + 1 - sig2 (T.getD j []) + (u1 + 1) * (u1 + 1) +
      (u2 + 1) * (u2 + 1) + (u3 + 1) * (u3 + 1) = 3 * N * N + 1 :=
    (hsum_d (fun it => (item4Digit N t T it).d1)).trans (congrArg Digit7.d1 hdig)
  have e2 : 3 * N * N * N + 1 - sig3 (T.getD j []) + (u1 + 1) * (u1 + 1) * (u1 + 1) +
      (u2 + 1) * (u2 + 1) * (u2 + 1) + (u3 + 1) * (u3 + 1) * (u3 + 1) = 3 * N * N * N + 1 :=
    (hsum_d (fun it => (item4Digit N t T it).d2)).trans (congrArg Digit7.d2 hdig)
  have hτ3 : ∃ x y z, T.getD j [] = [x, y, z] := by
    rcases hτ : T.getD j [] with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩
    · exact absurd (hτ ▸ hl) (by simp)
    · exact absurd (hτ ▸ hl) (by simp)
    · exact absurd (hτ ▸ hl) (by simp)
    · exact ⟨x, y, z, rfl⟩
    · exact absurd (hτ ▸ hl) (by simp)
  rcases hτ3 with ⟨x, y, z, hτ⟩
  have p1 : (u1 + 1) + (u2 + 1) + (u3 + 1) = sig1 (T.getD j []) := by omega
  have p2 : (u1 + 1) * (u1 + 1) + (u2 + 1) * (u2 + 1) + (u3 + 1) * (u3 + 1) =
      sig2 (T.getD j []) := by omega
  have p3 : (u1 + 1) * (u1 + 1) * (u1 + 1) + (u2 + 1) * (u2 + 1) * (u2 + 1) +
      (u3 + 1) * (u3 + 1) * (u3 + 1) = sig3 (T.getD j []) := by omega
  rw [hτ] at p1 p2 p3
  simp only [sig1, sig2, sig3, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some] at p1 p2 p3
  have hperm3 := perm_triple_of_power_sums_eq p1
    (by simpa only [pow_two] using p2)
    (by simpa only [pow_three, Nat.mul_assoc] using p3)
  exact ⟨j, u1, u2, u3, hj, hp, by
    rw [hτ]
    have hm := hperm3.map (· - 1)
    simp only [List.map_cons, List.map_nil, Nat.add_sub_cancel] at hm
    exact hm⟩

private theorem count_flat_elem_triples (T : List (List ℕ))
    (hT3 : ∀ τ ∈ T, τ.length = 3 ∧ τ.Nodup) (js : List ℕ) (r : Bool) (u : ℕ)
    (hjs : ∀ j ∈ js, j < T.length) :
    ((js.map fun j =>
      let τ := T.getD j []
      [Item4.elem (τ.getD 0 0) r, .elem (τ.getD 1 0) r,
        .elem (τ.getD 2 0) r]).flatten).count (.elem u r) =
    (js.filter fun j => decide (u ∈ T.getD j [])).length := by
  induction js with
  | nil => simp
  | cons j js ih =>
    have hjt := hjs j List.mem_cons_self
    have hm : T.getD j [] ∈ T := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjt, Option.getD_some]
      exact List.getElem_mem hjt
    obtain ⟨hl, hnd⟩ := hT3 _ hm
    rw [List.map_cons, List.flatten_cons, List.count_append,
      ih (fun k hk => hjs k (List.mem_cons_of_mem _ hk)), List.filter_cons]
    have hτ3 : ∃ x y z, T.getD j [] = [x, y, z] := by
      rcases hτ : T.getD j [] with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩
      · exact absurd (hτ ▸ hl) (by simp)
      · exact absurd (hτ ▸ hl) (by simp)
      · exact absurd (hτ ▸ hl) (by simp)
      · exact ⟨x, y, z, rfl⟩
      · exact absurd (hτ ▸ hl) (by simp)
    rcases hτ3 with ⟨x, y, z, hτ⟩
    rw [hτ] at hnd ⊢
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true] at hnd
    obtain ⟨⟨hxy, hxz⟩, hyz⟩ := hnd
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, List.count_cons, List.count_nil, beq_iff_eq, Item4.elem.injEq,
      and_true, List.mem_cons, List.not_mem_nil, or_false]
    by_cases hx : x = u
    · subst hx; simp only [↓reduceIte, Ne.symm hxy, Ne.symm hxz, true_or, decide_true,
        List.length_cons]; omega
    · by_cases hy : y = u
      · subst hy; simp only [hx, ↓reduceIte, Ne.symm hyz, true_or, or_true, decide_true,
          List.length_cons]; omega
      · by_cases hz : z = u
        · subst hz; simp only [hx, hy, ↓reduceIte, or_true, decide_true, List.length_cons]; omega
        · simp only [hx, hy, hz, Ne.symm hx, Ne.symm hy, Ne.symm hz, ↓reduceIte, or_self,
            decide_false, Bool.false_eq_true]; omega

private theorem construct_four_partition_of_cover (N m : ℕ) (T : List (List ℕ)) (J : Finset ℕ)
    (hTspec : ∀ τ ∈ T, τ.length = 3 ∧ τ.Nodup ∧ (∀ u ∈ τ, u < N))
    (hocc_mem : ∀ τ ∈ T, ∀ u,
      (decide (τ.getD 0 0 = u) || decide (τ.getD 1 0 = u) || decide (τ.getD 2 0 = u)) = true ↔
        u ∈ τ)
    (ht_pos : 1 ≤ T.length)
    (hJ_sub : ∀ j ∈ J, j < T.length)
    (hJ_card : J.card = m)
    (hJ_cov : ∀ u < N, (J.filter fun j => u ∈ T.getD j []).card = 1)
    (hitems_len : (buildItems4 N m T).length = 8 * T.length)
    (hB4_ge4 : 4 ≤ pack7 N T.length (target4Digit N T.length))
    (hitem_strict : ∀ e ∈ (buildItems4 N m T).map
        (fun it => pack7 N T.length (item4Digit N T.length T it)),
      pack7 N T.length (target4Digit N T.length) < 5 * e ∧
        3 * e < pack7 N T.length (target4Digit N T.length)) :
    ((buildItems4 N m T).map (fun it => pack7 N T.length (item4Digit N T.length T it)),
      pack7 N T.length (target4Digit N T.length)) ∈ UnaryFourPartition := by
  classical
  set t := T.length
  let wOf (it : Item4) : ℕ := pack7 N t (item4Digit N t T it)
  let B4 : ℕ := pack7 N t (target4Digit N t)
  let items := buildItems4 N m T
  let selL : List ℕ := (List.range t).filter (· ∈ J)
  let unsL : List ℕ := (List.range t).filter (· ∉ J)
  let mkSel1 (j : ℕ) : List Item4 :=
    let τ := T.getD j []
    [.ts j, .elem (τ.getD 0 0) true, .elem (τ.getD 1 0) true, .elem (τ.getD 2 0) true]
  let mkSel2 (j : ℕ) : List Item4 := [.tu j, .itemA j, .itemB j, .itemC false]
  let mkUns1 (j : ℕ) : List Item4 :=
    let τ := T.getD j []
    [.tu j, .elem (τ.getD 0 0) false, .elem (τ.getD 1 0) false, .elem (τ.getD 2 0) false]
  let mkUns2 (j : ℕ) : List Item4 := [.ts j, .itemA j, .itemB j, .itemC true]
  let iquads : List (List Item4) :=
    selL.map mkSel1 ++ selL.map mkSel2 ++ unsL.map mkUns1 ++ unsL.map mkUns2
  have hsu_perm : (selL ++ unsL).Perm (List.range t) :=
    List.filter_append_perm (· ∈ J) (List.range t)
  have hsel_len : selL.length = m := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    have heq : selL.toFinset = J := by
      ext j; simp only [selL, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hJ_sub j h, h⟩⟩
    rw [heq, hJ_card]
  have huns_len : unsL.length = t - m := by
    have : selL.length + unsL.length = t := by simpa using hsu_perm.length_eq
    omega
  have hbin_sum : ∀ q ∈ iquads, q.length = 4 ∧ (q.map wOf).sum = B4 := by
    have sig_le : ∀ j < t, sig1 (T.getD j []) ≤ 3 * N ∧ sig2 (T.getD j []) ≤ 3 * N * N ∧
        sig3 (T.getD j []) ≤ 3 * N * N * N := fun j hj => by
      have hm : T.getD j [] ∈ T := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        exact List.getElem_mem hj
      exact sig_bounds_of_triple (hTspec _ hm).1 (hTspec _ hm).2.2
    have sum4 : ∀ a b c d : Item4,
        (((item4Digit N t T a).add (item4Digit N t T b)).add
          (item4Digit N t T c)).add (item4Digit N t T d) = target4Digit N t →
        ([a, b, c, d].map wOf).sum = B4 := by
      intro a b c d heq
      have h := congrArg (pack7 N t) heq
      rw [pack7_add, pack7_add, pack7_add] at h
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      dsimp only [wOf, B4]
      rw [← Nat.add_assoc, ← Nat.add_assoc]
      exact h
    have mk_eq : ∀ {a b : Digit7}, a.d0 = b.d0 → a.d1 = b.d1 → a.d2 = b.d2 →
        a.d3 = b.d3 → a.d4 = b.d4 → a.d5 = b.d5 → a.d6 = b.d6 → a = b := by
      rintro ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩ rfl rfl rfl rfl rfl rfl rfl; rfl
    have hsub_add3 : ∀ M a b c : ℕ, a + b + c ≤ M → (M - (a + b + c)) + a + b + c = M :=
      fun M a b c h => by
        rw [Nat.add_assoc (M - _), Nat.add_assoc (M - _)]
        exact Nat.sub_add_cancel h
    have hsub_add1 : ∀ M s : ℕ, s ≤ M → M - s + s + 0 + 0 = M :=
      fun _ _ h => by simp only [Nat.add_zero]; exact Nat.sub_add_cancel h
    have hd3_eq1 : 0 + (t + 1) + (t + 1) + (t + 1) = 3 * (t + 1) := by ring
    have hd3_eq2 : ∀ j < t, 0 + ((t + 1) + (j + 1)) + (2 * (t + 1) - (j + 1)) + 0 =
        3 * (t + 1) := fun j hj => by omega
    intro q hqm
    simp only [iquads, List.mem_append, List.mem_map] at hqm
    rcases hqm with (((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
    · obtain ⟨s1, s2, s3⟩ := sig_le j (List.mem_range.mp (List.mem_filter.mp hj).1)
      exact ⟨rfl, sum4 _ _ _ _ (mk_eq
        (hsub_add3 (3 * N + 1) _ _ _ (le_trans s1 (Nat.le_succ _)))
        (hsub_add3 (3 * N * N + 1) _ _ _ (le_trans s2 (Nat.le_succ _)))
        (hsub_add3 (3 * N * N * N + 1) _ _ _ (le_trans s3 (Nat.le_succ _)))
        hd3_eq1 rfl rfl rfl)⟩
    · have hjt := List.mem_range.mp (List.mem_filter.mp hj).1
      obtain ⟨s1, s2, s3⟩ := sig_le j hjt
      exact ⟨rfl, sum4 _ _ _ _ (mk_eq
        (hsub_add1 (3 * N + 1) _ (le_trans s1 (Nat.le_succ _)))
        (hsub_add1 (3 * N * N + 1) _ (le_trans s2 (Nat.le_succ _)))
        (hsub_add1 (3 * N * N * N + 1) _ (le_trans s3 (Nat.le_succ _)))
        (hd3_eq2 j hjt) rfl rfl rfl)⟩
    · obtain ⟨s1, s2, s3⟩ := sig_le j (List.mem_range.mp (List.mem_filter.mp hj).1)
      exact ⟨rfl, sum4 _ _ _ _ (mk_eq
        (hsub_add3 (3 * N + 1) _ _ _ (le_trans s1 (Nat.le_succ _)))
        (hsub_add3 (3 * N * N + 1) _ _ _ (le_trans s2 (Nat.le_succ _)))
        (hsub_add3 (3 * N * N * N + 1) _ _ _ (le_trans s3 (Nat.le_succ _)))
        hd3_eq1 rfl rfl rfl)⟩
    · have hjt := List.mem_range.mp (List.mem_filter.mp hj).1
      obtain ⟨s1, s2, s3⟩ := sig_le j hjt
      exact ⟨rfl, sum4 _ _ _ _ (mk_eq
        (hsub_add1 (3 * N + 1) _ (le_trans s1 (Nat.le_succ _)))
        (hsub_add1 (3 * N * N + 1) _ (le_trans s2 (Nat.le_succ _)))
        (hsub_add1 (3 * N * N * N + 1) _ (le_trans s3 (Nat.le_succ _)))
        (hd3_eq2 j hjt) rfl rfl rfl)⟩
  have count_one_map : ∀ (js : List ℕ) (f : ℕ → Item4) (g : ℕ → List Item4) (x : Item4),
      (∀ j ∈ js, (g j).count x = ([f j]).count x) →
      (js.map g).flatten.count x = (js.map f).count x := by
    intro js f g x hg; induction js with
    | nil => simp
    | cons j js ih =>
      rw [List.map_cons, List.flatten_cons, List.count_append,
        hg j List.mem_cons_self, ih (fun k hk => hg k (List.mem_cons_of_mem _ hk)),
        List.map_cons, List.count_cons, List.count_cons, List.count_nil]
      omega
  have count_zero : ∀ (l : List Item4) (x : Item4), x ∉ l → l.count x = 0 :=
    fun _ _ => List.count_eq_zero_of_not_mem
  have count_zero_map : ∀ (js : List ℕ) (g : ℕ → List Item4) (x : Item4),
      (∀ j ∈ js, x ∉ g j) → (js.map g).flatten.count x = 0 := by
    intro js g x h; refine List.count_eq_zero_of_not_mem ?_
    simp only [List.mem_flatten, List.mem_map]
    rintro ⟨_, ⟨a, ha, rfl⟩, hx⟩; exact h a ha hx
  have count_su : ∀ (f : ℕ → Item4) (x : Item4),
      (selL.map f).count x + (unsL.map f).count x = ((List.range t).map f).count x := by
    intro f x
    have hp := (hsu_perm.map f).count_eq x
    rwa [List.map_append, List.count_append] at hp
  have hiperm : iquads.flatten.Perm items := by
    rw [List.perm_iff_count]
    intro x
    have hL : iquads.flatten.count x =
        (selL.map mkSel1).flatten.count x + (selL.map mkSel2).flatten.count x +
        (unsL.map mkUns1).flatten.count x + (unsL.map mkUns2).flatten.count x := by
      simp only [iquads, List.flatten_append, List.count_append]
    have hR : items.count x =
        ((List.range t).map Item4.ts).count x +
        ((List.range t).map Item4.tu).count x +
        ((List.range N).map (fun u => Item4.elem u true)).count x +
        ((List.range N).flatMap fun u =>
          List.replicate (occIn T u - 1) (Item4.elem u false)).count x +
        ((List.range t).map Item4.itemA).count x +
        ((List.range t).map Item4.itemB).count x +
        (List.replicate m (Item4.itemC false)).count x +
        (List.replicate (t - m) (Item4.itemC true)).count x := by
      dsimp only [items, buildItems4, t]
      simp only [List.count_append]
    rw [hL, hR]
    have cz_map : ∀ (n : ℕ) (f : ℕ → Item4) (y : Item4), (∀ k, f k ≠ y) →
        ((List.range n).map f).count y = 0 := fun n f y hf =>
      List.count_eq_zero_of_not_mem (by simp [hf])
    have cz_rep : ∀ (n : ℕ) (a y : Item4), a ≠ y → (List.replicate n a).count y = 0 :=
      fun n a y h => List.count_eq_zero_of_not_mem fun hm => h (List.eq_of_mem_replicate hm).symm
    have cz_dum : ∀ (y : Item4), (∀ v, Item4.elem v false ≠ y) →
        ((List.range N).flatMap fun u =>
          List.replicate (occIn T u - 1) (Item4.elem u false)).count y = 0 := fun y hy =>
      List.count_eq_zero_of_not_mem fun hm => by
        obtain ⟨v, -, hmr⟩ := List.mem_flatMap.mp hm
        exact hy v (List.eq_of_mem_replicate hmr).symm
    cases x with
    | ts j =>
      rw [count_one_map selL Item4.ts mkSel1 _ (fun k _ => by
            simp only [mkSel1, List.count_cons, List.count_nil, beq_iff_eq, reduceCtorEq,
              ↓reduceIte, Nat.add_zero]),
        count_zero_map selL mkSel2 _ (fun k _ => by simp [mkSel2]),
        count_zero_map unsL mkUns1 _ (fun k _ => by simp [mkUns1]),
        count_one_map unsL Item4.ts mkUns2 _ (fun k _ => by
            simp only [mkUns2, List.count_cons, List.count_nil, beq_iff_eq, reduceCtorEq,
              ↓reduceIte, Nat.add_zero]),
        cz_map t Item4.tu _ (fun _ => by simp),
        cz_map N (fun u => .elem u true) _ (fun _ => by simp),
        cz_dum _ (fun _ => by simp),
        cz_map t Item4.itemA _ (fun _ => by simp),
        cz_map t Item4.itemB _ (fun _ => by simp),
        cz_rep m _ _ (by simp), cz_rep (t - m) _ _ (by simp)]
      have := count_su Item4.ts (.ts j); omega
    | tu j =>
      rw [count_zero_map selL mkSel1 _ (fun k _ => by simp [mkSel1]),
        count_one_map selL Item4.tu mkSel2 _ (fun k _ => by
            simp only [mkSel2, List.count_cons, List.count_nil, beq_iff_eq, reduceCtorEq,
              ↓reduceIte, Nat.add_zero]),
        count_one_map unsL Item4.tu mkUns1 _ (fun k _ => by
            simp only [mkUns1, List.count_cons, List.count_nil, beq_iff_eq, reduceCtorEq,
              ↓reduceIte, Nat.add_zero]),
        count_zero_map unsL mkUns2 _ (fun k _ => by simp [mkUns2]),
        cz_map t Item4.ts _ (fun _ => by simp),
        cz_map N (fun u => .elem u true) _ (fun _ => by simp),
        cz_dum _ (fun _ => by simp),
        cz_map t Item4.itemA _ (fun _ => by simp),
        cz_map t Item4.itemB _ (fun _ => by simp),
        cz_rep m _ _ (by simp), cz_rep (t - m) _ _ (by simp)]
      have := count_su Item4.tu (.tu j); omega
    | itemA j =>
      rw [count_zero_map selL mkSel1 _ (fun k _ => by simp [mkSel1]),
        count_one_map selL Item4.itemA mkSel2 _ (fun k _ => by
            simp only [mkSel2, List.count_cons, List.count_nil, beq_iff_eq, reduceCtorEq,
              ↓reduceIte, Nat.zero_add, Nat.add_zero]),
        count_zero_map unsL mkUns1 _ (fun k _ => by simp [mkUns1]),
        count_one_map unsL Item4.itemA mkUns2 _ (fun k _ => by
            simp only [mkUns2, List.count_cons, List.count_nil, beq_iff_eq, reduceCtorEq,
              ↓reduceIte, Nat.zero_add, Nat.add_zero]),
        cz_map t Item4.ts _ (fun _ => by simp),
        cz_map t Item4.tu _ (fun _ => by simp),
        cz_map N (fun u => .elem u true) _ (fun _ => by simp),
        cz_dum _ (fun _ => by simp),
        cz_map t Item4.itemB _ (fun _ => by simp),
        cz_rep m _ _ (by simp), cz_rep (t - m) _ _ (by simp)]
      have := count_su Item4.itemA (.itemA j); omega
    | itemB j =>
      rw [count_zero_map selL mkSel1 _ (fun k _ => by simp [mkSel1]),
        count_one_map selL Item4.itemB mkSel2 _ (fun k _ => by
            simp only [mkSel2, List.count_cons, List.count_nil, beq_iff_eq, reduceCtorEq,
              ↓reduceIte, Nat.zero_add, Nat.add_zero]),
        count_zero_map unsL mkUns1 _ (fun k _ => by simp [mkUns1]),
        count_one_map unsL Item4.itemB mkUns2 _ (fun k _ => by
            simp only [mkUns2, List.count_cons, List.count_nil, beq_iff_eq, reduceCtorEq,
              ↓reduceIte, Nat.zero_add, Nat.add_zero]),
        cz_map t Item4.ts _ (fun _ => by simp),
        cz_map t Item4.tu _ (fun _ => by simp),
        cz_map N (fun u => .elem u true) _ (fun _ => by simp),
        cz_dum _ (fun _ => by simp),
        cz_map t Item4.itemA _ (fun _ => by simp),
        cz_rep m _ _ (by simp), cz_rep (t - m) _ _ (by simp)]
      have := count_su Item4.itemB (.itemB j); omega
    | itemC r =>
      rw [cz_map t Item4.ts _ (fun _ => by simp),
        cz_map t Item4.tu _ (fun _ => by simp),
        cz_map N (fun u => .elem u true) _ (fun _ => by simp),
        cz_dum _ (fun _ => by simp),
        cz_map t Item4.itemA _ (fun _ => by simp),
        cz_map t Item4.itemB _ (fun _ => by simp),
        count_zero_map selL mkSel1 _ (fun k _ => by simp [mkSel1]),
        count_zero_map unsL mkUns1 _ (fun k _ => by simp [mkUns1])]
      cases r
      · rw [count_one_map selL (fun _ => .itemC false) mkSel2 _ (fun k _ => by
              simp only [mkSel2, List.count_cons, List.count_nil, beq_iff_eq, reduceCtorEq,
                ↓reduceIte, Nat.zero_add]),
          count_zero_map unsL mkUns2 _ (fun k _ => by simp [mkUns2]),
          List.map_const', List.count_replicate_self, hsel_len,
          List.count_replicate_self, cz_rep (t - m) _ _ (by simp)]
      · rw [count_zero_map selL mkSel2 _ (fun k _ => by simp [mkSel2]),
          count_one_map unsL (fun _ => .itemC true) mkUns2 _ (fun k _ => by
              simp only [mkUns2, List.count_cons, List.count_nil, beq_iff_eq, reduceCtorEq,
                ↓reduceIte, Nat.zero_add]),
          List.map_const', List.count_replicate_self, huns_len,
          cz_rep m _ _ (by simp), List.count_replicate_self]
    | elem u r =>
      rw [cz_map t Item4.ts _ (fun _ => by simp),
        cz_map t Item4.tu _ (fun _ => by simp),
        cz_map t Item4.itemA _ (fun _ => by simp),
        cz_map t Item4.itemB _ (fun _ => by simp),
        cz_rep m _ _ (by simp), cz_rep (t - m) _ _ (by simp),
        count_zero_map selL mkSel2 _ (fun k _ => by simp [mkSel2]),
        count_zero_map unsL mkUns2 _ (fun k _ => by simp [mkUns2])]
      have drop_hd : ∀ (js : List ℕ) (hd : ℕ → Item4) (b : Bool),
          (∀ k, Item4.elem u b ≠ hd k) →
          ((js.map fun k =>
            let τ := T.getD k []
            hd k :: [.elem (τ.getD 0 0) b, .elem (τ.getD 1 0) b,
              .elem (τ.getD 2 0) b]).flatten).count (.elem u b) =
          ((js.map fun k =>
            let τ := T.getD k []
            [Item4.elem (τ.getD 0 0) b, .elem (τ.getD 1 0) b,
              .elem (τ.getD 2 0) b]).flatten).count (.elem u b) := by
        intro js hd b hne; induction js with
        | nil => rfl
        | cons k js ih =>
          rw [List.map_cons, List.flatten_cons, List.count_append,
            List.map_cons, List.flatten_cons, List.count_append, ih]
          dsimp only
          rw [List.count_cons_of_ne (hne k).symm]
      have hsel_cnt : ∀ hu : u < N, (selL.filter fun j => decide (u ∈ T.getD j [])).length = 1 := by
        intro hu
        rw [← List.toFinset_card_of_nodup ((List.nodup_range.filter _).filter _)]
        have heq : (selL.filter fun j => decide (u ∈ T.getD j [])).toFinset =
            J.filter fun j => u ∈ T.getD j [] := by
          ext j; simp only [selL, List.mem_toFinset, List.mem_filter, List.mem_range,
            decide_eq_true_eq, Finset.mem_filter]
          exact ⟨fun ⟨⟨_, hJ⟩, hu'⟩ => ⟨hJ, hu'⟩, fun ⟨hJ, hu'⟩ => ⟨⟨hJ_sub j hJ, hJ⟩, hu'⟩⟩
        rw [heq, hJ_cov u hu]
      cases r
      · rw [count_zero_map selL mkSel1 _ (fun k _ => by simp [mkSel1]),
          cz_map N (fun v => .elem v true) _ (fun _ => by simp),
          drop_hd unsL Item4.tu false (fun _ => by simp),
          count_flat_elem_triples T (fun τ hτ => ⟨(hTspec τ hτ).1, (hTspec τ hτ).2.1⟩)
            unsL false u (fun j hj => List.mem_range.mp (List.mem_filter.mp hj).1)]
        simp only [Nat.zero_add, Nat.add_zero]
        by_cases hu : u < N
        · have htot : ((selL ++ unsL).filter fun j => decide (u ∈ T.getD j [])).length =
              occIn T u := by
            rw [(hsu_perm.filter _).length_eq]
            have hT_range : T = (List.range t).map (T.getD · []) := by
              apply List.ext_getElem (by simp [t])
              intro k hk1 _; simp [List.getD_eq_getElem?_getD, hk1]
            have hfl : (T.filter fun τ =>
                decide (τ.getD 0 0 = u) || decide (τ.getD 1 0 = u) ||
                  decide (τ.getD 2 0 = u)).length =
                ((List.range t).filter fun j => decide (u ∈ T.getD j [])).length := by
              conv_lhs => rw [hT_range]
              rw [List.filter_map, List.length_map]
              congr 1
              refine List.filter_congr fun j hj => ?_
              have hjt := List.mem_range.mp hj
              have hm : T.getD j [] ∈ T := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjt, Option.getD_some]
                exact List.getElem_mem hjt
              dsimp only [Function.comp_def]
              rw [Bool.eq_iff_iff, hocc_mem _ hm u, decide_eq_true_eq]
            exact hfl.symm
          rw [List.filter_append, List.length_append, hsel_cnt hu] at htot
          have hdum : ((List.range N).flatMap fun v =>
              List.replicate (occIn T v - 1) (Item4.elem v false)).count (.elem u false) =
              occIn T u - 1 := by
            have aux : ∀ l : List ℕ, l.Nodup → u ∈ l →
                (l.flatMap fun v =>
                  List.replicate (occIn T v - 1) (Item4.elem v false)).count (.elem u false) =
                  occIn T u - 1 := by
              intro l hnd hml; induction l with
              | nil => exact absurd hml (List.not_mem_nil)
              | cons v vs ih =>
                rw [List.nodup_cons] at hnd
                rw [List.flatMap_cons, List.count_append]
                rcases List.mem_cons.mp hml with rfl | hml
                · rw [List.count_replicate_self, count_zero _ _ (fun hm => by
                    obtain ⟨w, hw, hmr⟩ := List.mem_flatMap.mp hm
                    have he : w = u := by cases List.eq_of_mem_replicate hmr; rfl
                    exact hnd.1 (he ▸ hw)), Nat.add_zero]
                · rw [count_zero _ _ (fun hm => by
                    have he : v = u := by cases List.eq_of_mem_replicate hm; rfl
                    exact hnd.1 (he ▸ hml)), ih hnd.2 hml, Nat.zero_add]
            exact aux _ List.nodup_range (List.mem_range.mpr hu)
          rw [hdum]; omega
        · have h1 : (unsL.filter fun j => decide (u ∈ T.getD j [])).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro j hj; simp only [decide_eq_true_eq]; intro huj
            have hjt := List.mem_range.mp (List.mem_filter.mp hj).1
            have hm : T.getD j [] ∈ T := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjt, Option.getD_some]
              exact List.getElem_mem hjt
            exact hu ((hTspec _ hm).2.2 u huj)
          have h2 : ((List.range N).flatMap fun v =>
              List.replicate (occIn T v - 1) (Item4.elem v false)).count (.elem u false) = 0 :=
            count_zero _ _ fun hm => by
              obtain ⟨v, hv, hmr⟩ := List.mem_flatMap.mp hm
              have he : v = u := by cases List.eq_of_mem_replicate hmr; rfl
              exact hu (he ▸ List.mem_range.mp hv)
          rw [h1, h2]
      · rw [drop_hd selL Item4.ts true (fun _ => by simp),
          count_flat_elem_triples T (fun τ hτ => ⟨(hTspec τ hτ).1, (hTspec τ hτ).2.1⟩)
            selL true u (fun j hj => List.mem_range.mp (List.mem_filter.mp hj).1),
          count_zero_map unsL mkUns1 _ (fun k _ => by simp [mkUns1]),
          cz_dum _ (fun _ => by simp)]
        simp only [Nat.zero_add, Nat.add_zero]
        by_cases hu : u < N
        · have h1 : ((List.range N).map fun v => Item4.elem v true).count (.elem u true) = 1 :=
            List.count_eq_one_of_mem
              (List.nodup_range.map fun a b h => by cases h; rfl)
              (List.mem_map.mpr ⟨u, List.mem_range.mpr hu, rfl⟩)
          rw [hsel_cnt hu, h1]
        · have h1 : (selL.filter fun j => decide (u ∈ T.getD j [])).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro j hj; simp only [decide_eq_true_eq]; intro huj
            have hjt := List.mem_range.mp (List.mem_filter.mp hj).1
            have hm : T.getD j [] ∈ T := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjt, Option.getD_some]
              exact List.getElem_mem hjt
            exact hu ((hTspec _ hm).2.2 u huj)
          have h2 : ((List.range N).map fun v => Item4.elem v true).count (.elem u true) = 0 :=
            count_zero _ _ fun hm => by
              obtain ⟨v, hv, he⟩ := List.mem_map.mp hm
              cases he; exact hu (List.mem_range.mp hv)
          rw [h1, h2]
  let quads : List (List ℕ) := iquads.map (List.map wOf)
  have hqperm : quads.flatten.Perm (items.map wOf) := by
    have hfl : ∀ ls : List (List Item4), (ls.map (List.map wOf)).flatten = ls.flatten.map wOf := by
      intro ls; induction ls with
      | nil => rfl
      | cons q qs ih =>
        rw [List.map_cons, List.flatten_cons, List.flatten_cons, List.map_append, ih]
    rw [hfl iquads]; exact hiperm.map wOf
  have hm_le_t : m ≤ t := by
    have : selL.length + unsL.length = t := by simpa using hsu_perm.length_eq
    omega
  have hq_len : quads.length = 2 * t := by
    simp only [quads, iquads, List.length_map, List.length_append, hsel_len, huns_len]
    omega
  have hq_spec : ∀ q ∈ quads, q.length = 4 ∧ q.sum = B4 := by
    intro q hq
    obtain ⟨iq, hiq, rfl⟩ := List.mem_map.mp hq
    exact ⟨by rw [List.length_map, (hbin_sum iq hiq).1], (hbin_sum iq hiq).2⟩
  have hsum_tot : (items.map wOf).sum = 2 * t * B4 := by
    rw [← hqperm.sum_eq, List.sum_flatten, List.map_congr_left (fun q hq => (hq_spec q hq).2),
      List.map_const', List.sum_replicate, smul_eq_mul, hq_len]
  exact ⟨⟨2 * t, by omega, by rw [List.length_map, hitems_len]; omega, hsum_tot⟩,
    hB4_ge4, hitem_strict, quads, hq_spec, hqperm⟩

/-- Correctness of `x3cToFourPartition`. -/
theorem x3cToFourPartition_mem_iff (C : List (List ℕ)) :
    x3cToFourPartition C ∈ UnaryFourPartition ↔ C ∈ ThreeExactCover := by
  unfold x3cToFourPartition
  by_cases htr : C.all isTriple3 = true
  · simp only [htr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hC3 : ∀ S ∈ C, S.length = 3 ∧ S.Nodup := fun S hS =>
      (isTriple3_iff S).mp (List.all_eq_true.mp htr S hS)
    set U := nubNat C.flatten
    set N := U.length
    have hUnod : U.Nodup := nodup_nubNat C.flatten
    have hUmem : ∀ x, x ∈ U ↔ x ∈ C.flatten := mem_nubNat C.flatten
    by_cases hN0 : N = 0
    · simp only [hN0, beq_self_eq_true, ↓reduceIte, yesFourPartition_mem, true_iff]
      have hCnil : C = [] := by
        cases C with
        | nil => rfl
        | cons S cs =>
          have h3 := (hC3 S List.mem_cons_self).1
          rcases S with _ | ⟨x, _⟩; · simp at h3
          have : x ∈ U := (hUmem x).mpr (by simp)
          have : 0 < N := List.length_pos_of_mem this
          omega
      subst hCnil
      exact ⟨by simp, ∅, by simp [IsExactCover]⟩
    · simp only [beq_iff_eq, hN0, ↓reduceIte]
      by_cases hmod : N % 3 ≠ 0
      · simp only [bne_iff_ne, ne_eq, hmod, not_false_eq_true, ↓reduceIte]
        refine ⟨fun h => False.elim (noFourPartition_not_mem h), fun ⟨_, D, hDsub, hDcov⟩ => ?_⟩
        classical
        have hpart : U.toFinset.card = ∑ S ∈ D, S.toFinset.card := by
          have hbi : D.biUnion List.toFinset = U.toFinset := by
            ext x
            simp only [Finset.mem_biUnion, List.mem_toFinset, hUmem]
            constructor
            · rintro ⟨S, hSD, hxS⟩; exact List.mem_flatten_of_mem (hDsub S hSD) hxS
            · intro hx
              have h1 := hDcov x hx
              obtain ⟨S, hSf⟩ := Finset.card_pos.mp (by omega : 0 < (D.filter (x ∈ ·)).card)
              exact ⟨S, (Finset.mem_filter.mp hSf).1, (Finset.mem_filter.mp hSf).2⟩
          rw [← hbi, Finset.card_biUnion]
          intro S₁ h1 S₂ h2 hne
          refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
          rw [List.mem_toFinset] at hx1 hx2
          have hxf : x ∈ C.flatten := List.mem_flatten_of_mem (hDsub S₁ h1) hx1
          have hsub2 : ({S₁, S₂} : Finset (List ℕ)) ⊆ D.filter (x ∈ ·) := by
            intro S hS
            rcases Finset.mem_insert.mp hS with rfl | hS
            · exact Finset.mem_filter.mpr ⟨h1, hx1⟩
            · rw [Finset.mem_singleton.mp hS]; exact Finset.mem_filter.mpr ⟨h2, hx2⟩
          have hc2 := Finset.card_le_card hsub2
          rw [Finset.card_pair hne, hDcov x hxf] at hc2; omega
        have h3each : ∀ S ∈ D, S.toFinset.card = 3 := fun S hS => by
          obtain ⟨hl, hn⟩ := hC3 S (hDsub S hS)
          rw [List.toFinset_card_of_nodup hn, hl]
        rw [List.toFinset_card_of_nodup hUnod, Finset.sum_congr rfl h3each,
          Finset.sum_const, smul_eq_mul] at hpart
        exact False.elim (hmod (by change U.length % 3 = 0; rw [hpart]; omega))
      · rw [Classical.not_not] at hmod
        simp only [bne_iff_ne, ne_eq, hmod, not_true_eq_false, ↓reduceIte]
        set m := N / 3
        have hNm : N = 3 * m := by omega
        have hm1 : 1 ≤ m := by omega
        let encodeSet (S : List ℕ) : List ℕ :=
          sort3 (idxIn U (S.getD 0 0)) (idxIn U (S.getD 1 0)) (idxIn U (S.getD 2 0))
        set rawT := C.map encodeSet
        have hrawT_spec : ∀ S ∈ C,
            (encodeSet S).length = 3 ∧ (encodeSet S).Nodup ∧
            (encodeSet S).Pairwise (· ≤ ·) ∧
            (∀ u, u ∈ encodeSet S ↔ ∃ x ∈ S, idxIn U x = u) ∧
            (∀ u ∈ encodeSet S, u < N) := by
          intro S hS
          obtain ⟨hlen, hnod⟩ := hC3 S hS
          rcases S with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hlen
          have haU : a ∈ U := (hUmem a).mpr (List.mem_flatten_of_mem hS (by simp))
          have hbU : b ∈ U := (hUmem b).mpr (List.mem_flatten_of_mem hS (by simp))
          have hcU : c ∈ U := (hUmem c).mpr (List.mem_flatten_of_mem hS (by simp))
          have hp := sort3_perm (idxIn U a) (idxIn U b) (idxIn U c)
          have hnod3 : [idxIn U a, idxIn U b, idxIn U c].Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, and_true, not_false_eq_true] at hnod ⊢
            exact ⟨⟨fun h => hnod.1.1 (idxIn_inj hUnod haU hbU h),
              fun h => hnod.1.2 (idxIn_inj hUnod haU hcU h)⟩,
              fun h => hnod.2 (idxIn_inj hUnod hbU hcU h)⟩
          refine ⟨hp.length_eq, hp.nodup_iff.mpr hnod3, sort3_sorted _ _ _,
            fun u => ?_, fun u hu => ?_⟩
          · rw [show encodeSet [a, b, c] = sort3 (idxIn U a) (idxIn U b) (idxIn U c) from rfl,
              hp.mem_iff]
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro (rfl | rfl | rfl)
              exacts [⟨a, Or.inl rfl, rfl⟩, ⟨b, Or.inr (Or.inl rfl), rfl⟩,
                ⟨c, Or.inr (Or.inr rfl), rfl⟩]
            · rintro ⟨x, rfl | rfl | rfl, rfl⟩ <;> simp
          · rw [show encodeSet [a, b, c] = sort3 (idxIn U a) (idxIn U b) (idxIn U c) from rfl,
              hp.mem_iff] at hu
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl | rfl
            exacts [(idxIn_spec hUnod haU).1, (idxIn_spec hUnod hbU).1,
              (idxIn_spec hUnod hcU).1]
        set T := nubTriples rawT
        obtain ⟨hTnod, hTmem⟩ := nubTriples_spec (ts := rawT) (fun τ hτ => by
          obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hτ; exact (hrawT_spec S hS).1)
        have hTspec : ∀ τ ∈ T, τ.length = 3 ∧ τ.Nodup ∧ τ.Pairwise (· ≤ ·) ∧ ∀ u ∈ τ, u < N := by
          intro τ hτ
          obtain ⟨S, hS, rfl⟩ := List.mem_map.mp ((hTmem τ).mp hτ)
          obtain ⟨h1, h2, h3, -, h5⟩ := hrawT_spec S hS
          exact ⟨h1, h2, h3, h5⟩
        set t := T.length
        have hocc_mem : ∀ τ ∈ T, ∀ u,
            (decide (τ.getD 0 0 = u) || decide (τ.getD 1 0 = u) || decide (τ.getD 2 0 = u)) = true ↔
            u ∈ τ := by
          intro τ hτ u
          have hl := (hTspec τ hτ).1
          rcases τ with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩
          · exact absurd hl (by simp)
          · exact absurd hl (by simp)
          · exact absurd hl (by simp)
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, Bool.or_eq_true, decide_eq_true_eq,
              List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro ((rfl | rfl) | rfl) <;> simp
            · rintro (rfl | rfl | rfl) <;> simp
          · exact absurd hl (by simp)
        have hocc_pos : ∀ u < N, 1 ≤ occIn T u := by
          intro u hu
          have hxU : U[u] ∈ C.flatten := (hUmem U[u]).mp (List.getElem_mem hu)
          obtain ⟨S, hSC, hxS⟩ := List.mem_flatten.mp hxU
          have hτT : encodeSet S ∈ T := (hTmem _).mpr (List.mem_map_of_mem hSC)
          have hidx : idxIn U U[u] = u := by
            have hs := idxIn_spec hUnod (List.getElem_mem hu)
            have hge : U[idxIn U U[u]]'hs.1 = U[u] := by
              simpa [List.getD_eq_getElem?_getD, hs.1] using hs.2
            have hfin : (⟨idxIn U U[u], hs.1⟩ : Fin U.length) = ⟨u, hu⟩ :=
              (List.nodup_iff_injective_getElem.mp hUnod) hge
            exact congrArg Fin.val hfin
          have huτ : u ∈ encodeSet S := (hrawT_spec S hSC).2.2.2.1 u |>.mpr ⟨U[u], hxS, hidx⟩
          have hmemf : encodeSet S ∈ T.filter (fun τ =>
              decide (τ.getD 0 0 = u) || decide (τ.getD 1 0 = u) || decide (τ.getD 2 0 = u)) :=
            List.mem_filter.mpr ⟨hτT, (hocc_mem _ hτT u).mpr huτ⟩
          exact List.length_pos_of_mem hmemf
        have hsum_occ : ((List.range N).map (occIn T)).sum = 3 * t := by
          have := sum_occIn_weighted N T (fun τ hτ =>
            ⟨(hTspec τ hτ).1, (hTspec τ hτ).2.1, (hTspec τ hτ).2.2.2⟩) (fun _ => 1)
          simp only [Nat.mul_one, List.map_const', List.sum_replicate, smul_eq_mul] at this
          rw [this]; change t * 3 = 3 * t; ring
        have hmt : m ≤ t := by
          have hge : ((List.range N).map fun _ => 1).sum ≤ ((List.range N).map (occIn T)).sum := by
            have aux : ∀ l : List ℕ, (∀ u ∈ l, 1 ≤ occIn T u) →
                (l.map fun _ => 1).sum ≤ (l.map (occIn T)).sum := by
              intro l hl; induction l with
              | nil => simp
              | cons a as ih =>
                simp only [List.map_cons, List.sum_cons]
                have := hl a List.mem_cons_self
                have := ih (fun u hu => hl u (List.mem_cons_of_mem _ hu)); omega
            exact aux _ (fun u hu => hocc_pos u (List.mem_range.mp hu))
          simp only [List.map_const', List.length_range, List.sum_replicate, smul_eq_mul,
            Nat.mul_one, hsum_occ] at hge
          omega
        have ht1 : 1 ≤ t := by omega
        let items := buildItems4 N m T
        let wOf (it : Item4) : ℕ := pack7 N t (item4Digit N t T it)
        set B4 := pack7 N t (target4Digit N t)
        suffices hmain : (items.map wOf, B4) ∈ UnaryFourPartition ↔ C ∈ ThreeExactCover by
          have rep_eq : ∀ (k : ℕ) (f : Item4 → ℕ) (x : Item4),
              (List.range k).map (fun _ => f x) = (List.replicate k x).map f := by
            intro k f x; apply List.ext_getElem (by simp); simp
          have hmap_eq : ∀ (f : Item4 → ℕ),
              (((((List.range t).map fun j => f (.ts j)) ++
                ((List.range t).map fun j => f (.tu j))) ++
                ((List.range N).map fun u => f (.elem u true))) ++
                ((List.range N).flatMap fun u =>
                  (List.range (occIn T u - 1)).map fun _ => f (.elem u false))) ++
                ((List.range t).map fun j => f (.itemA j)) ++
                ((List.range t).map fun j => f (.itemB j)) ++
                ((List.range m).map fun _ => f (.itemC false)) ++
                ((List.range (t - m)).map fun _ => f (.itemC true)) = items.map f := by
            intro f
            dsimp only [items, buildItems4]
            simp only [List.map_append, List.map_map, List.map_flatMap, Function.comp_def,
              rep_eq _ f, List.append_assoc]; rfl
          exact (Eq.to_iff (congrArg (fun l => (l, B4) ∈ UnaryFourPartition) (hmap_eq wOf))).trans
            hmain
        have hitems_valid : ∀ it ∈ items,
            match it with
            | .ts j | .tu j | .itemA j | .itemB j => j < t
            | .elem u _ => u < N
            | .itemC _ => True := by
          intro it hit
          simp only [items, buildItems4, List.mem_append, List.mem_map, List.mem_range,
            List.mem_flatMap, List.mem_replicate] at hit
          rcases hit with (((((((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨u, hu, rfl⟩) |
            ⟨u, hu, -, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨-, rfl⟩) | ⟨-, rfl⟩) <;>
            trivial
        have hitems_len : items.length = 4 * (2 * t) := by
          have hdummy_len : ((List.range N).flatMap fun u =>
              List.replicate (occIn T u - 1) (Item4.elem u false)).length = 3 * t - N := by
            rw [List.length_flatMap]
            simp only [List.length_replicate]
            have hadd : ∀ l : List ℕ, (∀ u ∈ l, 1 ≤ occIn T u) →
                (l.map fun u => occIn T u - 1).sum + l.length = (l.map (occIn T)).sum := by
              intro l hl; induction l with
              | nil => simp
              | cons a as ih =>
                simp only [List.map_cons, List.sum_cons, List.length_cons]
                have := hl a List.mem_cons_self
                have := ih (fun u hu => hl u (List.mem_cons_of_mem _ hu)); omega
            have := hadd (List.range N) (fun u hu => hocc_pos u (List.mem_range.mp hu))
            rw [List.length_range, hsum_occ] at this; omega
          dsimp [items, buildItems4]
          simp only [List.length_append, List.length_map, List.length_range, hdummy_len,
            List.length_replicate]
          change t + t + N + (3 * t - N) + t + t + m + (t - m) = 4 * (2 * t)
          omega
        have hN2 : 4 * (3 * N * N) = 12 * N * N := by ring
        have hN3 : 4 * (3 * N * N * N) = 12 * N * N * N := by ring
        have hB4_bd : (target4Digit N t).Bounded N t := by
          dsimp [Digit7.Bounded, target4Digit]; exact ⟨by omega, by omega, by omega, by omega,
            by omega, by omega⟩
        have hitem_strict : ∀ w ∈ items.map wOf, B4 < 5 * w ∧ 3 * w < B4 := by
          intro w hw
          obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hw
          have hv := item4_valid ht1 rfl (fun τ hτ => ⟨(hTspec τ hτ).1, (hTspec τ hτ).2.2.2⟩)
            it (hitems_valid it hit)
          have hbd : (item4Digit N t T it).Bounded N t := by
            dsimp [Digit7.Bounded]; obtain ⟨h0, h1, h2, h3, h4, h5, _⟩ := hv
            exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
          set P6 := (12 * N + 8) * (12 * N * N + 8) * (12 * N * N * N + 8) * (8 * t + 16) * 16 * 64
          have hP6 : 1 ≤ P6 := by
            dsimp [P6]
            repeat apply Nat.mul_pos <;> try omega
          have hwB := pack7_bounds hbd
          have htB := pack7_bounds hB4_bd
          change (item4Digit N t T it).d6 * P6 ≤ wOf it ∧
            wOf it < ((item4Digit N t T it).d6 + 1) * P6 at hwB
          rw [hv.2.2.2.2.2.2] at hwB
          change 20 * P6 ≤ B4 ∧ B4 < 21 * P6 at htB
          have hB4_gt : 20 * P6 < B4 := by
            let r : Digit7 := ⟨3 * N + 1, 3 * N * N + 1, 3 * N * N * N + 1, 3 * (t + 1), 3, 16, 0⟩
            have hadd : B4 = pack7 N t ⟨0, 0, 0, 0, 0, 0, 20⟩ + pack7 N t r := by
              rw [← pack7_add]; dsimp [B4, target4Digit, Digit7.add, r]; simp
            have hz : pack7 N t ⟨0, 0, 0, 0, 0, 0, 20⟩ = 20 * P6 := by
              change 0 + (12 * N + 8) * (0 + (12 * N * N + 8) *
                (0 + (12 * N * N * N + 8) * (0 + (8 * t + 16) * (0 + 16 * (0 + 64 * 20))))) =
                20 * P6
              simp only [Nat.zero_add]
              dsimp only [P6]
              ac_rfl
            have hr : 1 ≤ pack7 N t r :=
              le_trans (show 1 ≤ 3 * N + 1 by omega) (Nat.le_add_right (3 * N + 1) _)
            omega
          exact ⟨by omega, by omega⟩
        have hB4_ge4 : 4 ≤ B4 :=
          le_trans (show 4 ≤ 3 * N + 1 by omega) (Nat.le_add_right (3 * N + 1) _)
        have quad_digits : ∀ i1 i2 i3 i4 : Item4,
            i1 ∈ items → i2 ∈ items → i3 ∈ items → i4 ∈ items →
            wOf i1 + wOf i2 + wOf i3 + wOf i4 = B4 →
            (((item4Digit N t T i1).add (item4Digit N t T i2)).add
              (item4Digit N t T i3)).add (item4Digit N t T i4) = target4Digit N t := by
          intro i1 i2 i3 i4 h1 h2 h3 h4 hsum
          have v1 := item4_valid ht1 rfl (fun τ hτ => ⟨(hTspec τ hτ).1, (hTspec τ hτ).2.2.2⟩)
            i1 (hitems_valid i1 h1)
          have v2 := item4_valid ht1 rfl (fun τ hτ => ⟨(hTspec τ hτ).1, (hTspec τ hτ).2.2.2⟩)
            i2 (hitems_valid i2 h2)
          have v3 := item4_valid ht1 rfl (fun τ hτ => ⟨(hTspec τ hτ).1, (hTspec τ hτ).2.2.2⟩)
            i3 (hitems_valid i3 h3)
          have v4 := item4_valid ht1 rfl (fun τ hτ => ⟨(hTspec τ hτ).1, (hTspec τ hτ).2.2.2⟩)
            i4 (hitems_valid i4 h4)
          refine pack7_injective ?_ hB4_bd ?_
          · have hN2 : 4 * (3 * N * N) = 12 * N * N := by ring
            have hN3 : 4 * (3 * N * N * N) = 12 * N * N * N := by ring
            dsimp [Digit7.Bounded, Digit7.add]
            exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
          · simp only [pack7_add]; exact hsum
        have perm_lift : ∀ {α β : Type} (f : α → β) (xs : List α) (gss : List (List β)),
            gss.flatten.Perm (xs.map f) →
            ∃ hss : List (List α), hss.map (List.map f) = gss ∧ hss.flatten.Perm xs := by
          have split_perm : ∀ {α β : Type} (f : α → β) (xs : List α) (l1 l2 : List β),
              (l1 ++ l2).Perm (xs.map f) →
              ∃ x1 x2 : List α, x1.map f = l1 ∧ l2.Perm (x2.map f) ∧ (x1 ++ x2).Perm xs := by
            intro α β f xs l1
            induction l1 generalizing xs with
            | nil => intro l2 hp; exact ⟨[], xs, rfl, hp, List.Perm.refl _⟩
            | cons b bs ih =>
              intro l2 hp
              have hb : b ∈ xs.map f := hp.mem_iff.mp (by simp)
              obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
              obtain ⟨p1, p2, rfl⟩ := List.append_of_mem ha
              have hxsp : (a :: (p1 ++ p2)).Perm (p1 ++ a :: p2) := List.perm_middle.symm
              have hp' : (bs ++ l2).Perm ((p1 ++ p2).map f) := by
                refine List.Perm.cons_inv (a := f a) ?_
                simpa using hp.trans (hxsp.symm.map f)
              obtain ⟨x1, x2, h1, h2, h3⟩ := ih (p1 ++ p2) l2 hp'
              exact ⟨a :: x1, x2, by simp [h1], h2, (h3.cons a).trans hxsp⟩
          intro α β f xs gss
          induction gss generalizing xs with
          | nil =>
            intro hp
            have : xs = [] := by
              have := hp.length_eq; simp at this; exact List.eq_nil_of_length_eq_zero this.symm
            subst this; exact ⟨[], rfl, List.Perm.refl _⟩
          | cons g gs ih =>
            intro hp
            rw [List.flatten_cons] at hp
            obtain ⟨x1, x2, h1, h2, h3⟩ := split_perm f xs g gs.flatten hp
            obtain ⟨hs, hmap, hfl⟩ := ih x2 h2
            exact ⟨x1 :: hs, by simp [h1, hmap],
              by rw [List.flatten_cons]; exact (hfl.append_left x1).trans h3⟩
        constructor
        · -- Soundness: 4-partition → ThreeExactCover
          rintro ⟨-, -, -, quads, hq, hperm⟩
          obtain ⟨iquads, rfl, hiperm⟩ := perm_lift wOf items quads hperm
          have hiq : ∀ q ∈ iquads, q.length = 4 ∧ (q.map wOf).sum = B4 := fun q hqm =>
            by simpa using hq (q.map wOf) (List.mem_map_of_mem hqm)
          -- Classify every bin containing a `real(u)` item: it has a unique `ts j` (`j < t`)
          -- and 3 `real` items forming a permutation of `T.getD j []`!
          have real_bin : ∀ q ∈ iquads, (∃ u, Item4.elem u true ∈ q) →
              ∃ j u1 u2 u3, j < t ∧ q.Perm [.ts j, .elem u1 true, .elem u2 true, .elem u3 true] ∧
                [u1, u2, u3].Perm (T.getD j []) := by
            intro q hqm hreal
            obtain ⟨hlen, hsum⟩ := hiq q hqm
            have hmemq : ∀ it ∈ q, it ∈ items := fun it hit =>
              hiperm.mem_iff.mp (List.mem_flatten_of_mem hqm hit)
            refine classify_real_quad rfl
              (fun τ hτ => ⟨(hTspec τ hτ).1, (hTspec τ hτ).2.2.2⟩) hlen
              (fun it hit => hitems_valid it (hmemq it hit))
              (fun i1 i2 i3 i4 hq4 => ?_) hreal
            subst hq4
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              Nat.add_zero] at hsum
            exact quad_digits i1 i2 i3 i4 (hmemq i1 (by simp)) (hmemq i2 (by simp))
              (hmemq i3 (by simp)) (hmemq i4 (by simp)) (by omega)
          -- Collect selected indices `J = {j < t | ∃ q ∈ iquads, ts j ∈ q ∧ ∃ u, elem u true ∈ q}`
          classical
          let J : Finset ℕ := (Finset.range t).filter fun j =>
            ∃ q ∈ iquads, Item4.ts j ∈ q ∧ ∃ u, Item4.elem u true ∈ q
          have hts_count : ∀ j < t, iquads.flatten.count (.ts j) = 1 := by
            intro j hj
            rw [hiperm.count_eq]
            dsimp [items, buildItems4]
            simp only [List.count_append]
            have h1 : ((List.range t).map Item4.ts).count (.ts j) = 1 :=
              List.count_eq_one_of_mem
                (List.nodup_range.map fun a b h => by cases h; rfl)
                (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
            have hz : ∀ {l : List Item4}, Item4.ts j ∉ l → l.count (.ts j) = 0 :=
              fun h => List.count_eq_zero_of_not_mem h
            rw [h1, hz (by simp), hz (by simp), hz (by simp [List.mem_replicate]),
              hz (by simp), hz (by simp), hz (by simp [List.mem_replicate]),
              hz (by simp [List.mem_replicate])]
          have hreal_count : ∀ u < N, iquads.flatten.count (.elem u true) = 1 := by
            intro u hu
            rw [hiperm.count_eq]
            dsimp [items, buildItems4]
            simp only [List.count_append]
            have h1 : ((List.range N).map fun v => Item4.elem v true).count (.elem u true) = 1 :=
              List.count_eq_one_of_mem
                (List.nodup_range.map fun a b h => by cases h; rfl)
                (List.mem_map.mpr ⟨u, List.mem_range.mpr hu, rfl⟩)
            have hz : ∀ {l : List Item4}, Item4.elem u true ∉ l → l.count (.elem u true) = 0 :=
              fun h => List.count_eq_zero_of_not_mem h
            rw [hz (by simp), hz (by simp), h1, hz (by simp [List.mem_replicate]),
              hz (by simp), hz (by simp), hz (by simp [List.mem_replicate]),
              hz (by simp [List.mem_replicate])]
          have count_two_bins : ∀ {x : Item4} {l : List (List Item4)} {i j : ℕ}
              (hi : i < l.length) (hj : j < l.length), i ≠ j →
              x ∈ l[i] → x ∈ l[j] → 2 ≤ l.flatten.count x := by
            intro x l
            induction l with
            | nil => intro _ _ hi; simp at hi
            | cons g gs ih =>
              intro i j hi hj hne hxi hxj
              rw [List.flatten_cons, List.count_append]
              cases i with
              | zero =>
                cases j with
                | zero => exact absurd rfl hne
                | succ j' =>
                  have c1 : 1 ≤ g.count x := List.count_pos_iff.mpr hxi
                  have c2 : 1 ≤ gs.flatten.count x :=
                    List.count_pos_iff.mpr (List.mem_flatten_of_mem (List.getElem_mem _) hxj)
                  omega
              | succ i' =>
                cases j with
                | zero =>
                  have c1 : 1 ≤ g.count x := List.count_pos_iff.mpr hxj
                  have c2 : 1 ≤ gs.flatten.count x :=
                    List.count_pos_iff.mpr (List.mem_flatten_of_mem (List.getElem_mem _) hxi)
                  omega
                | succ j' =>
                  have := ih (by simp at hi; omega) (by simp at hj; omega) (by omega) hxi hxj
                  omega
          have hJ_cover : ∀ u < N, (J.filter fun j => u ∈ T.getD j []).card = 1 := by
            intro u hu
            have hmem : Item4.elem u true ∈ iquads.flatten :=
              List.count_pos_iff.mp (by rw [hreal_count u hu]; decide)
            obtain ⟨q0, hq0m, huq0⟩ := List.mem_flatten.mp hmem
            obtain ⟨k0, hk0, rfl⟩ := List.mem_iff_getElem.mp hq0m
            obtain ⟨j0, u1, u2, u3, hj0, hp0, htr0⟩ := real_bin iquads[k0] hq0m ⟨u, huq0⟩
            have hu_in0 : u ∈ T.getD j0 [] := by
              have : Item4.elem u true ∈ [Item4.ts j0, .elem u1 true, .elem u2 true,
                .elem u3 true] :=
                hp0.mem_iff.mp huq0
              have : u ∈ [u1, u2, u3] := by simpa using this
              exact htr0.mem_iff.mp this
            refine Finset.card_eq_one.mpr ⟨j0, ?_⟩
            ext j
            simp only [Finset.mem_filter, J, Finset.mem_range, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨hj, q, hqm, htsq, hur⟩, huj⟩
              obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hqm
              obtain ⟨j', v1, v2, v3, -, hp', htr'⟩ := real_bin iquads[k] hqm hur
              have hjj' : j = j' := by
                have := hp'.mem_iff.mp htsq; simpa using this
              subst hjj'
              have huq : Item4.elem u true ∈ iquads[k] := by
                have : u ∈ [v1, v2, v3] := htr'.mem_iff.mpr huj
                refine hp'.mem_iff.mpr ?_
                rcases List.mem_cons.mp this with rfl | h
                · simp
                · rcases List.mem_cons.mp h with rfl | h
                  · simp
                  · rw [List.mem_singleton.mp h]; simp
              have hkk0 : k = k0 := by
                by_contra hne
                have := count_two_bins hk hk0 hne huq huq0
                rw [hreal_count u hu] at this; omega
              subst hkk0
              have : Item4.ts j ∈ [Item4.ts j0, .elem u1 true, .elem u2 true, .elem u3 true] :=
                hp0.mem_iff.mp htsq
              simpa using this
            · rintro rfl
              exact ⟨⟨hj0, iquads[k0], hq0m, hp0.mem_iff.mpr (by simp), u, huq0⟩, hu_in0⟩
          -- Map each `j ∈ J` back to a set `pick j ∈ C` with `encodeSet (pick j) = T.getD j []`
          have hexC : ∀ j ∈ J, ∃ S ∈ C, encodeSet S = T.getD j [] := by
            intro j hj
            have hjt : j < t := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
            have hτT : T.getD j [] ∈ T := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjt, Option.getD_some]
              exact List.getElem_mem hjt
            exact List.mem_map.mp ((hTmem _).mp hτT)
          let pick (j : ℕ) : List ℕ :=
            if hj : j ∈ J then Classical.choose (hexC j hj) else []
          have hpick_spec : ∀ j (hj : j ∈ J),
              pick j ∈ C ∧ encodeSet (pick j) = T.getD j [] := fun j hj => by
            simpa [pick, hj] using Classical.choose_spec (hexC j hj)
          have hpick_inj : Set.InjOn pick J := by
            intro j1 hj1 j2 hj2 heq
            have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hj1).1
            have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hj2).1
            have ht_eq : T[j1]'h1 = T[j2]'h2 := by
              have e1 := (hpick_spec j1 hj1).2
              have e2 := (hpick_spec j2 hj2).2
              rw [heq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
                Option.getD_some] at e1
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at e2
              exact e1.symm.trans e2
            have hfin : (⟨j1, h1⟩ : Fin T.length) = ⟨j2, h2⟩ :=
              (List.nodup_iff_injective_get.mp hTnod) (by simpa [List.get_eq_getElem] using ht_eq)
            exact congrArg (fun x : Fin T.length => x.val) hfin
          refine ⟨hC3, J.image pick, fun S hS => ?_, fun x hx => ?_⟩
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hS
            exact (hpick_spec j hj).1
          · have hxU : x ∈ U := (hUmem x).mpr hx
            let u := idxIn U x
            have huN : u < N := (idxIn_spec hUnod hxU).1
            have hmem_iff : ∀ j (hj : j ∈ J), x ∈ pick j ↔ u ∈ T.getD j [] := by
              intro j hj
              obtain ⟨hpC, hpE⟩ := hpick_spec j hj
              rw [← hpE, (hrawT_spec (pick j) hpC).2.2.2.1]
              constructor
              · intro hxp; exact ⟨x, hxp, rfl⟩
              · rintro ⟨y, hyp, hyu⟩
                have hyU : y ∈ U := (hUmem y).mpr (List.mem_flatten_of_mem hpC hyp)
                exact idxIn_inj hUnod hxU hyU hyu.symm ▸ hyp
            have hflt_eq : (J.image pick).filter (x ∈ ·) =
                (J.filter fun j => u ∈ T.getD j []).image pick := by
              ext S
              simp only [Finset.mem_filter, Finset.mem_image]
              constructor
              · rintro ⟨⟨j, hj, rfl⟩, hxS⟩
                exact ⟨j, ⟨hj, (hmem_iff j hj).mp hxS⟩, rfl⟩
              · rintro ⟨j, ⟨hj, huj⟩, rfl⟩
                exact ⟨⟨j, hj, rfl⟩, (hmem_iff j hj).mpr huj⟩
            rw [hflt_eq, Finset.card_image_of_injOn
              (hpick_inj.mono fun j hj => (Finset.mem_filter.mp hj).1)]
            exact hJ_cover u huN
        · -- Completeness: ThreeExactCover → 4-partition
          rintro ⟨_, D, hDsub, hDcov⟩
          classical
          -- Map `D` to subset `J ⊆ Finset.range t` covering each `u < N` once
          have hDT : ∀ S ∈ D, ∃ j < t, T.getD j [] = encodeSet S := by
            intro S hSD
            have hτT : encodeSet S ∈ T := (hTmem _).mpr (List.mem_map_of_mem (hDsub S hSD))
            obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hτT
            exact ⟨j, hj, by simp [List.getD_eq_getElem?_getD, hj, heq]⟩
          let J : Finset ℕ := (Finset.range t).filter fun j => ∃ S ∈ D, T.getD j [] = encodeSet S
          have hD_same : ∀ S₁ ∈ D, ∀ S₂ ∈ D, encodeSet S₁ = encodeSet S₂ → S₁ = S₂ := by
            intro S₁ h1 S₂ h2 heq
            by_contra hne
            obtain ⟨hl, -⟩ := hC3 S₁ (hDsub S₁ h1)
            rcases S₁ with _ | ⟨x, rest⟩; · simp at hl
            have hx1 : x ∈ x :: rest := List.mem_cons_self
            have hxU : x ∈ U := (hUmem x).mpr (List.mem_flatten_of_mem (hDsub _ h1) hx1)
            have hu2 : idxIn U x ∈ encodeSet S₂ := by
              rw [← heq, (hrawT_spec _ (hDsub _ h1)).2.2.2.1]; exact ⟨x, hx1, rfl⟩
            obtain ⟨y, hy2, hyx⟩ := ((hrawT_spec S₂ (hDsub S₂ h2)).2.2.2.1 _).mp hu2
            have hyU : y ∈ U := (hUmem y).mpr (List.mem_flatten_of_mem (hDsub S₂ h2) hy2)
            have hxy := idxIn_inj hUnod hyU hxU hyx
            subst hxy
            have hsub2 : ({y :: rest, S₂} : Finset (List ℕ)) ⊆ D.filter (y ∈ ·) := by
              intro S hS
              rcases Finset.mem_insert.mp hS with rfl | hS
              · exact Finset.mem_filter.mpr ⟨h1, hx1⟩
              · rw [Finset.mem_singleton.mp hS]; exact Finset.mem_filter.mpr ⟨h2, hy2⟩
            have hc2 := Finset.card_le_card hsub2
            rw [Finset.card_pair hne,
              hDcov y (List.mem_flatten_of_mem (hDsub _ h1) hx1)] at hc2
            omega
          have hJ_cov : ∀ u < N, (J.filter fun j => u ∈ T.getD j []).card = 1 := by
            intro u hu
            let x := U[u]
            have hxF : x ∈ C.flatten := (hUmem x).mp (List.getElem_mem hu)
            have hidx : idxIn U x = u := by
              have hs := idxIn_spec hUnod (List.getElem_mem hu)
              have hge : U[idxIn U x]'hs.1 = U[u] := by
                have h2 := hs.2
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs.1,
                  Option.getD_some] at h2
                exact h2
              have hfin : (⟨idxIn U x, hs.1⟩ : Fin U.length) = ⟨u, hu⟩ :=
                (List.nodup_iff_injective_get.mp hUnod) (by simpa [List.get_eq_getElem] using hge)
              exact congrArg (fun z : Fin U.length => z.val) hfin
            obtain ⟨S0, hS0f⟩ := Finset.card_eq_one.mp (hDcov x hxF)
            have hS0mem : S0 ∈ D.filter (x ∈ ·) := by
              rw [hS0f]; exact Finset.mem_singleton_self S0
            obtain ⟨hS0D, hxS0⟩ := Finset.mem_filter.mp hS0mem
            obtain ⟨j0, hj0, hTj0⟩ := hDT S0 hS0D
            refine Finset.card_eq_one.mpr ⟨j0, ?_⟩
            ext j
            simp only [Finset.mem_filter, J, Finset.mem_range, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨hj, S, hSD, hTj⟩, huj⟩
              rw [hTj, (hrawT_spec S (hDsub S hSD)).2.2.2.1] at huj
              obtain ⟨y, hyS, hyu⟩ := huj
              have hyU : y ∈ U := (hUmem y).mpr (List.mem_flatten_of_mem (hDsub S hSD) hyS)
              have hyx : y = x := idxIn_inj hUnod hyU (List.getElem_mem hu) (hyu.trans hidx.symm)
              subst hyx
              have hSS0 : S = S0 :=
                Finset.mem_singleton.mp (hS0f ▸ Finset.mem_filter.mpr ⟨hSD, hyS⟩)
              subst hSS0
              have hTeq : T[j]'hj = T[j0]'hj0 := by
                have e1 := hTj; have e2 := hTj0
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
                  Option.getD_some] at e1
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj0,
                  Option.getD_some] at e2
                exact e1.trans e2.symm
              have hfin : (⟨j, hj⟩ : Fin T.length) = ⟨j0, hj0⟩ :=
                (List.nodup_iff_injective_get.mp hTnod) (by simpa [List.get_eq_getElem] using hTeq)
              exact congrArg (fun x : Fin T.length => x.val) hfin
            · rintro rfl
              refine ⟨⟨hj0, S0, hS0D, hTj0⟩, ?_⟩
              rw [hTj0, (hrawT_spec S0 (hDsub S0 hS0D)).2.2.2.1]
              exact ⟨x, hxS0, hidx⟩
          have hJ_card : J.card = m := by
            have hsumJ : ∑ j ∈ J, (T.getD j []).toFinset.card = (Finset.range N).card := by
              rw [← Finset.card_biUnion]
              · congr 1; ext u
                simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_range]
                constructor
                · rintro ⟨j, hj, huj⟩
                  have hjt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
                  have hτT : T.getD j [] ∈ T := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjt, Option.getD_some]
                    exact List.getElem_mem hjt
                  exact (hTspec _ hτT).2.2.2 u huj
                · intro hu
                  obtain ⟨j, hjf⟩ := Finset.card_eq_one.mp (hJ_cov u hu)
                  have := Finset.mem_filter.mp (hjf ▸ Finset.mem_singleton_self j)
                  exact ⟨j, this.1, this.2⟩
              · intro j1 h1 j2 h2 hne
                refine Finset.disjoint_left.mpr fun u hu1 hu2 => ?_
                rw [List.mem_toFinset] at hu1 hu2
                have hjt := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
                have hτT : T.getD j1 [] ∈ T := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjt, Option.getD_some]
                  exact List.getElem_mem hjt
                have huN := (hTspec _ hτT).2.2.2 u hu1
                have hsub : ({j1, j2} : Finset ℕ) ⊆ J.filter (fun j => u ∈ T.getD j []) := by
                  intro j hj
                  rcases Finset.mem_insert.mp hj with rfl | hj
                  · exact Finset.mem_filter.mpr ⟨h1, hu1⟩
                  · rw [Finset.mem_singleton.mp hj]; exact Finset.mem_filter.mpr ⟨h2, hu2⟩
                have hc := Finset.card_le_card hsub
                rw [Finset.card_pair hne, hJ_cov u huN] at hc; omega
            have h3J : ∀ j ∈ J, (T.getD j []).toFinset.card = 3 := by
              intro j hj
              have hjt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
              have hτT : T.getD j [] ∈ T := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjt, Option.getD_some]
                exact List.getElem_mem hjt
              rw [List.toFinset_card_of_nodup (hTspec _ hτT).2.1, (hTspec _ hτT).1]
            rw [Finset.sum_congr rfl h3J, Finset.sum_const, smul_eq_mul,
              Finset.card_range, hNm] at hsumJ
            omega
          exact construct_four_partition_of_cover N m T J
            (fun τ hτ => ⟨(hTspec τ hτ).1, (hTspec τ hτ).2.1, (hTspec τ hτ).2.2.2⟩)
            hocc_mem (by omega)
            (fun j hj => Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
            (by omega) hJ_cov (by change items.length = 8 * t; omega) hB4_ge4 hitem_strict
  · have hnot : C.all isTriple3 = false := Bool.eq_false_iff.mpr htr
    simp only [hnot, Bool.not_false, ↓reduceIte]
    refine ⟨fun h => False.elim (noFourPartition_not_mem h), fun ⟨hC3, _⟩ => ?_⟩
    exact False.elim (htr (List.all_eq_true.mpr fun S hS => (isTriple3_iff S).mpr (hC3 S hS)))

/-- **Unary 4-Partition is NP-complete.** -/
theorem UnaryFourPartition_npComplete : NPComplete encUnaryThreePartition UnaryFourPartition :=
  ⟨UnaryFourPartition_mem_NP, ThreeExactCover_npHard.trans
    ⟨x3cToFourPartition, computableInPolyTime_x3cToFourPartition,
      fun C => (x3cToFourPartition_mem_iff C).symm⟩⟩

end Cslib.Complexity
