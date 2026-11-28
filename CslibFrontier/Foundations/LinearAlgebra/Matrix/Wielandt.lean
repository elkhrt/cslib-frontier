module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primitivity Criteria and Wielandt's Exponent Bound for Nonnegative Matrices

This module develops combinatorial criteria for primitivity of entrywise nonnegative real square
matrices over a finite nonempty index type `V`, building directly on Mathlib's
`Matrix.IsIrreducible` and `Matrix.IsPrimitive`.

## Main results

- `CslibFrontier.Matrix.exists_pos_row_of_isIrreducible` and
  `CslibFrontier.Matrix.exists_pos_col_of_isIrreducible`: every row and column of an irreducible
  nonnegative matrix on a finite nonempty index type contains a strictly positive entry.
- `CslibFrontier.Matrix.isPrimitive_of_isIrreducible_of_trace_pos`: an irreducible nonnegative
  square matrix with strictly positive trace is primitive.
- `CslibFrontier.Matrix.isPrimitive_iff_pow_wielandt_pos`: Wielandt's exponent theorem — an
  `n × n` (`n ≥ 1`) nonnegative real matrix `M` is primitive if and only if
  `M ^ (n ^ 2 + 2 - 2 * n)` is entrywise strictly positive.
-/

public section

open scoped Finset Matrix

namespace CslibFrontier.Matrix

/-- Product of two entrywise nonnegative square matrices is entrywise nonnegative. -/
theorem nonneg_mul {V : Type*} [Fintype V] {M₁ M₂ : _root_.Matrix V V ℝ}
    (h₁ : ∀ i j, 0 ≤ M₁ i j) (h₂ : ∀ i j, 0 ≤ M₂ i j) :
    ∀ i j, 0 ≤ (M₁ * M₂) i j := fun i j ↦
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (h₁ i k) (h₂ k j)

/-- Every natural-number power of an entrywise nonnegative square matrix is entrywise
nonnegative. -/
theorem nonneg_pow {V : Type*} [Fintype V] [DecidableEq V] {M : _root_.Matrix V V ℝ}
    (hM : ∀ i j, 0 ≤ M i j) :
    ∀ k : ℕ, ∀ i j, 0 ≤ (M ^ k) i j
  | 0, i, j => by
    simp only [pow_zero, _root_.Matrix.one_apply]
    split_ifs <;> norm_num
  | k + 1, i, j => by
    rw [pow_succ]
    exact nonneg_mul (nonneg_pow hM k) hM i j

/-- Positivity of an entry in a product of two entrywise nonnegative matrices. -/
theorem mul_apply_pos_iff {V : Type*} [Fintype V] {M₁ M₂ : _root_.Matrix V V ℝ}
    (h₁ : ∀ i j, 0 ≤ M₁ i j) (h₂ : ∀ i j, 0 ≤ M₂ i j) (i j : V) :
    0 < (M₁ * M₂) i j ↔ ∃ k : V, 0 < M₁ i k ∧ 0 < M₂ k j := by
  rw [_root_.Matrix.mul_apply,
    Finset.sum_pos_iff_of_nonneg (fun k _ ↦ mul_nonneg (h₁ i k) (h₂ k j))]
  constructor
  · rintro ⟨k, _, hk⟩
    have h1 : 0 < M₁ i k := lt_of_le_of_ne (h₁ i k) fun h0 ↦ by
      rw [← h0, zero_mul] at hk; exact lt_irrefl 0 hk
    have h2 : 0 < M₂ k j := lt_of_le_of_ne (h₂ k j) fun h0 ↦ by
      rw [← h0, mul_zero] at hk; exact lt_irrefl 0 hk
    exact ⟨k, h1, h2⟩
  · rintro ⟨k, h1, h2⟩
    exact ⟨k, Finset.mem_univ k, mul_pos h1 h2⟩

/-- Combining strictly positive entries across powers of a nonnegative matrix. -/
theorem pow_add_apply_pos {V : Type*} [Fintype V] [DecidableEq V] {M : _root_.Matrix V V ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {a b : ℕ} {i k j : V}
    (ha : 0 < (M ^ a) i k) (hb : 0 < (M ^ b) k j) :
    0 < (M ^ (a + b)) i j := by
  rw [pow_add]
  exact (mul_apply_pos_iff (nonneg_pow hM a) (nonneg_pow hM b) i j).mpr ⟨k, ha, hb⟩

/-- Every row of an irreducible nonnegative matrix on a finite type has a strictly positive
entry. -/
theorem exists_pos_row_of_isIrreducible {V : Type*} [Finite V]
    {M : _root_.Matrix V V ℝ} (hM : M.IsIrreducible) (i : V) : ∃ j : V, 0 < M i j := by
  let : Fintype V := Fintype.ofFinite V
  classical
  obtain ⟨k, hk, hpos⟩ := (_root_.Matrix.isIrreducible_iff_exists_pow_pos hM.nonneg).mp hM i i
  cases k with
  | zero => omega
  | succ m =>
    rw [pow_succ'] at hpos
    obtain ⟨j, hij, _⟩ := (mul_apply_pos_iff hM.nonneg (nonneg_pow hM.nonneg m) i i).mp hpos
    exact ⟨j, hij⟩

/-- Every column of an irreducible nonnegative matrix on a finite type has a strictly positive
entry. -/
theorem exists_pos_col_of_isIrreducible {V : Type*} [Finite V]
    {M : _root_.Matrix V V ℝ} (hM : M.IsIrreducible) (j : V) : ∃ i : V, 0 < M i j := by
  obtain ⟨i, hi⟩ := exists_pos_row_of_isIrreducible hM.transpose j
  exact ⟨i, hi⟩

/-- Any irreducible nonnegative square matrix on a finite nonempty index type with strictly
positive trace is primitive. -/
theorem isPrimitive_of_isIrreducible_of_trace_pos {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {M : _root_.Matrix V V ℝ} (hM : M.IsIrreducible) (htr : 0 < M.trace) :
    M.IsPrimitive := by
  have hdiag : ∃ v₀ : V, 0 < M v₀ v₀ := by
    simp only [_root_.Matrix.trace, _root_.Matrix.diag_apply] at htr
    obtain ⟨v₀, _, hv₀⟩ := Finset.sum_pos_iff_of_nonneg (fun v _ ↦ hM.nonneg v v) |>.mp htr
    exact ⟨v₀, hv₀⟩
  obtain ⟨v₀, hv₀⟩ := hdiag
  have hloop : ∀ m : ℕ, 0 < (M ^ m) v₀ v₀ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      exact (mul_apply_pos_iff (nonneg_pow hM.nonneg m) hM.nonneg v₀ v₀).mpr ⟨v₀, ih, hv₀⟩
  have hacc := (_root_.Matrix.isIrreducible_iff_exists_pow_pos hM.nonneg).mp hM
  choose a _ ha using fun i : V ↦ hacc i v₀
  choose b _ hb using fun j : V ↦ hacc v₀ j
  let Amax := Finset.univ.sup' Finset.univ_nonempty a
  let Bmax := Finset.univ.sup' Finset.univ_nonempty b
  refine ⟨hM.nonneg, Amax + Bmax + 1, by omega, fun i j ↦ ?_⟩
  have hai : a i ≤ Amax := Finset.le_sup' a (Finset.mem_univ i)
  have hbj : b j ≤ Bmax := Finset.le_sup' b (Finset.mem_univ j)
  have hsplit : Amax + Bmax + 1 = a i + (Amax + Bmax + 1 - a i - b j) + b j := by omega
  rw [hsplit]
  exact pow_add_apply_pos hM.nonneg
    (pow_add_apply_pos hM.nonneg (ha i) (hloop _)) (hb j)

private lemma exists_walk_list_of_pow_pos {V : Type*} [Fintype V] [DecidableEq V]
    {M : _root_.Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    ∀ (k : ℕ), 1 ≤ k → ∀ i j : V, 0 < (M ^ k) i j →
      ∃ L : List V, L.length = k ∧ ∃ hne : L ≠ [], L.head hne = i ∧
        L.IsChain (fun u v ↦ 0 < M u v) ∧ 0 < M (L.getLast hne) j
  | 0, hk, _, _, _ => by omega
  | 1, _, i, j, hij => by
    rw [pow_one] at hij
    exact ⟨[i], rfl, List.cons_ne_nil _ _, rfl, List.isChain_singleton _, hij⟩
  | k + 2, _, i, j, hij => by
    rw [pow_succ'] at hij
    obtain ⟨z, hiz, hzj⟩ :=
      (mul_apply_pos_iff hM (nonneg_pow hM (k + 1)) i j).mp hij
    obtain ⟨L, hlen, hne, hhead, hch, hlast⟩ :=
      exists_walk_list_of_pow_pos hM (k + 1) (by omega) z j hzj
    refine ⟨i :: L, by simp [hlen], List.cons_ne_nil _ _, rfl, ?_, ?_⟩
    · refine List.isChain_cons.mpr ⟨?_, hch⟩
      intro b hb
      cases L with
      | nil => simp at hb
      | cons b' t =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        subst hb
        have : b' = z := by simpa using hhead
        exact this ▸ hiz
    · have hgl : (i :: L).getLast (List.cons_ne_nil i L) = L.getLast hne := by
        cases L with
        | nil => exact absurd rfl hne
        | cons _ _ => rfl
      rw [hgl]
      exact hlast

private lemma pow_pos_of_walk_list {V : Type*} [Fintype V] [DecidableEq V]
    {M : _root_.Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    ∀ (L : List V) (hne : L ≠ []) (j : V),
      L.IsChain (fun u v ↦ 0 < M u v) → 0 < M (L.getLast hne) j →
      0 < (M ^ L.length) (L.head hne) j
  | [], hne, _, _, _ => absurd rfl hne
  | [x], _, j, _, hlast => by
    simpa [pow_one] using hlast
  | x :: y :: t, _, j, hch, hlast => by
    have hxy : 0 < M x y := (List.isChain_cons_cons.mp hch).1
    have htail : (y :: t).IsChain (fun u v ↦ 0 < M u v) := (List.isChain_cons_cons.mp hch).2
    have hih := pow_pos_of_walk_list hM (y :: t) (List.cons_ne_nil y t) j htail hlast
    rw [List.length_cons, pow_succ']
    exact (mul_apply_pos_iff hM (nonneg_pow hM (y :: t).length) x j).mpr ⟨y, hxy, hih⟩

private lemma exists_append_cons_of_not_nodup {α : Type*} :
    ∀ {L : List α}, ¬ L.Nodup → ∃ as x bs cs, L = as ++ x :: bs ++ x :: cs
  | [], h => absurd List.nodup_nil h
  | a :: t, h => by
    rw [List.nodup_cons, not_and_or, not_not] at h
    rcases h with ha | ht
    · obtain ⟨bs, cs, rfl⟩ := List.append_of_mem ha
      exact ⟨[], a, bs, cs, rfl⟩
    · obtain ⟨as, x, bs, cs, rfl⟩ := exists_append_cons_of_not_nodup ht
      exact ⟨a :: as, x, bs, cs, rfl⟩

private lemma dvd_length_of_all_simple_cycles_length {V : Type*} {M : _root_.Matrix V V ℝ} {n : ℕ}
    (hall : ∀ C : List V, (hne : C ≠ []) → C.Nodup →
      C.IsChain (fun u v ↦ 0 < M u v) → 0 < M (C.getLast hne) (C.head hne) → C.length = n) :
    ∀ k : ℕ, ∀ C : List V, C.length = k → (hne : C ≠ []) →
      C.IsChain (fun u v ↦ 0 < M u v) → 0 < M (C.getLast hne) (C.head hne) → n ∣ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro C hk hne hch hadj
    by_cases hnd : C.Nodup
    · rw [← hk, hall C hne hnd hch hadj]
    · obtain ⟨as, x, bs, cs, rfl⟩ := exists_append_cons_of_not_nodup hnd
      let C₁ : List V := x :: bs
      let C₂ : List V := as ++ x :: cs
      have hC₁_ne : C₁ ≠ [] := List.cons_ne_nil x bs
      have hC₂_ne : C₂ ≠ [] := List.append_ne_nil_of_right_ne_nil as (List.cons_ne_nil x cs)
      have hlen : C₁.length + C₂.length = (as ++ x :: bs ++ x :: cs).length := by
        simp [C₁, C₂]; omega
      have hlt₁ : C₁.length < k := by rw [← hk]; simp [C₁]; omega
      have hlt₂ : C₂.length < k := by rw [← hk]; simp [C₂]; omega
      have hch₁ : C₁.IsChain (fun u v ↦ 0 < M u v) :=
        hch.infix ⟨as, x :: cs, by simp [C₁, List.append_assoc]⟩
      have hadj₁ : 0 < M (C₁.getLast hC₁_ne) (C₁.head hC₁_ne) := by
        have hinf : [C₁.getLast hC₁_ne, x] <:+: (as ++ x :: bs ++ x :: cs) := by
          refine ⟨as ++ C₁.dropLast, cs, ?_⟩
          have heq : C₁.dropLast ++ [C₁.getLast hC₁_ne] = x :: bs :=
            List.dropLast_append_getLast hC₁_ne
          calc as ++ C₁.dropLast ++ [C₁.getLast hC₁_ne, x] ++ cs
              = as ++ (C₁.dropLast ++ [C₁.getLast hC₁_ne]) ++ x :: cs := by
                simp [List.append_assoc]
            _ = as ++ (x :: bs) ++ x :: cs := by rw [heq]
            _ = as ++ x :: bs ++ x :: cs := by simp [List.append_assoc]
        exact (List.isChain_cons_cons.mp (hch.infix hinf)).1
      have hch₂ : C₂.IsChain (fun u v ↦ 0 < M u v) := by
        have hc1 : (as ++ [x]).IsChain (fun u v ↦ 0 < M u v) :=
          hch.prefix ⟨bs ++ x :: cs, by simp [List.append_assoc]⟩
        have hc2 : (x :: cs).IsChain (fun u v ↦ 0 < M u v) :=
          hch.suffix ⟨as ++ x :: bs, by simp [List.append_assoc]⟩
        simpa [C₂] using hc1.append_overlap hc2 (List.cons_ne_nil x [])
      have hadj₂ : 0 < M (C₂.getLast hC₂_ne) (C₂.head hC₂_ne) := by
        have hhead : C₂.head hC₂_ne = (as ++ x :: bs ++ x :: cs).head hne := by
          cases as <;> simp [C₂]
        have hlast : C₂.getLast hC₂_ne = (as ++ x :: bs ++ x :: cs).getLast hne := by
          cases cs with
          | nil =>
            have hl1 : (as ++ [x]).getLast hC₂_ne = x :=
              List.getLast_append_singleton (l := as) (a := x)
            have heq : as ++ x :: bs ++ [x] = (as ++ x :: bs) ++ [x] := by simp [List.append_assoc]
            have hl2 : (as ++ x :: bs ++ [x]).getLast hne = x := by
              rw [List.getLast_congr hne
                (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil x [])) heq]
              exact List.getLast_append_singleton (l := as ++ x :: bs) (a := x)
            exact hl1.trans hl2.symm
          | cons c cs' =>
            have heq1 : as ++ x :: c :: cs' = (as ++ [x]) ++ (c :: cs') := by
              simp [List.append_assoc]
            have hl1 : (as ++ x :: c :: cs').getLast hC₂_ne =
                (c :: cs').getLast (List.cons_ne_nil c cs') := by
              rw [List.getLast_congr hC₂_ne
                (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil c cs')) heq1]
              exact List.getLast_append_of_right_ne_nil (as ++ [x]) (c :: cs')
                (List.cons_ne_nil c cs')
            have heq2 : as ++ x :: bs ++ x :: c :: cs' =
                (as ++ x :: bs ++ [x]) ++ (c :: cs') := by simp [List.append_assoc]
            have hl2 : (as ++ x :: bs ++ x :: c :: cs').getLast hne =
                (c :: cs').getLast (List.cons_ne_nil c cs') := by
              rw [List.getLast_congr hne
                (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil c cs')) heq2]
              exact List.getLast_append_of_right_ne_nil (as ++ x :: bs ++ [x]) (c :: cs')
                (List.cons_ne_nil c cs')
            exact hl1.trans hl2.symm
        rw [hhead, hlast]
        exact hadj
      have hd₁ := ih C₁.length hlt₁ C₁ rfl hC₁_ne hch₁ hadj₁
      have hd₂ := ih C₂.length hlt₂ C₂ rfl hC₂_ne hch₂ hadj₂
      rw [← hk, ← hlen]
      exact dvd_add hd₁ hd₂

private lemma exists_short_simple_cycle_of_isPrimitive {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {M : _root_.Matrix V V ℝ} (hprim : M.IsPrimitive) (hn : 2 ≤ Fintype.card V) :
    ∃ (C : List V) (hne : C ≠ []), C.Nodup ∧ 1 ≤ C.length ∧ C.length ≤ Fintype.card V - 1 ∧
      C.IsChain (fun u v ↦ 0 < M u v) ∧ 0 < M (C.getLast hne) (C.head hne) := by
  by_contra hnone
  push Not at hnone
  have hall : ∀ C : List V, (hne : C ≠ []) → C.Nodup →
      C.IsChain (fun u v ↦ 0 < M u v) → 0 < M (C.getLast hne) (C.head hne) →
      C.length = Fintype.card V := by
    intro C hne hnd hch hadj
    have hle : C.length ≤ Fintype.card V := by
      have := List.Nodup.length_le_card hnd
      simpa using this
    have hpos : 1 ≤ C.length := List.length_pos_of_ne_nil hne
    by_contra hne_len
    exact (hnone C hne hnd hpos (by omega) hch).not_gt hadj
  obtain ⟨hnn, K, hK, hposK⟩ := hprim
  have hirr : M.IsIrreducible :=
    (_root_.Matrix.isIrreducible_iff_exists_pow_pos hnn).mpr fun i j ↦ ⟨K, hK, hposK i j⟩
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hposK1 : 0 < (M ^ (K + 1)) v₀ v₀ := by
    obtain ⟨z, hz⟩ := exists_pos_col_of_isIrreducible hirr v₀
    rw [pow_succ]
    exact (mul_apply_pos_iff (nonneg_pow hnn K) hnn v₀ v₀).mpr ⟨z, hposK v₀ z, hz⟩
  obtain ⟨C₁, hlen₁, hne₁, hhead₁, hch₁, hlast₁⟩ :=
    exists_walk_list_of_pow_pos hnn K hK v₀ v₀ (hposK v₀ v₀)
  obtain ⟨C₂, hlen₂, hne₂, hhead₂, hch₂, hlast₂⟩ :=
    exists_walk_list_of_pow_pos hnn (K + 1) (by omega) v₀ v₀ hposK1
  have hdvd₁ : Fintype.card V ∣ K :=
    dvd_length_of_all_simple_cycles_length hall K C₁ hlen₁ hne₁ hch₁ (hhead₁.symm ▸ hlast₁)
  have hdvd₂ : Fintype.card V ∣ K + 1 :=
    dvd_length_of_all_simple_cycles_length hall (K + 1) C₂ hlen₂ hne₂ hch₂ (hhead₂.symm ▸ hlast₂)
  have hdvd1 : Fintype.card V ∣ 1 := (Nat.dvd_add_right hdvd₁).mp hdvd₂
  have hle1 : Fintype.card V ≤ 1 := Nat.le_of_dvd (by omega) hdvd1
  omega

private lemma pow_pos_of_le_of_isIrreducible {V : Type*} [Fintype V] [DecidableEq V]
    {M : _root_.Matrix V V ℝ} (hirr : M.IsIrreducible) {t : ℕ} {u : V}
    (ht : ∀ y : V, 0 < (M ^ t) u y) :
    ∀ t' : ℕ, t ≤ t' → ∀ y : V, 0 < (M ^ t') u y := by
  intro t' hle
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => simpa using ht
  | succ d ih =>
    intro y
    obtain ⟨z, hzy⟩ := exists_pos_col_of_isIrreducible hirr y
    rw [← Nat.add_assoc, pow_succ]
    exact (mul_apply_pos_iff (nonneg_pow hirr.nonneg (t + d)) hirr.nonneg u y).mpr
      ⟨z, ih z, hzy⟩

private lemma exists_short_path_to_finset {V : Type*} [Fintype V] [DecidableEq V]
    {M : _root_.Matrix V V ℝ} (hirr : M.IsIrreducible) (S : Finset V) (hSne : S.Nonempty) (u : V) :
    ∃ (d : ℕ) (w : V), w ∈ S ∧ d ≤ Fintype.card V - S.card ∧ 0 < (M ^ d) u w := by
  classical
  by_cases huS : u ∈ S
  · exact ⟨0, u, huS, Nat.zero_le _, by simp⟩
  · have hex : ∃ d : ℕ, ∃ w ∈ S, 0 < (M ^ d) u w := by
      obtain ⟨w₀, hw₀⟩ := hSne
      obtain ⟨d, _, hd⟩ := (_root_.Matrix.isIrreducible_iff_exists_pow_pos hirr.nonneg).mp hirr u w₀
      exact ⟨d, w₀, hw₀, hd⟩
    set d := Nat.find hex with hd_def
    obtain ⟨w, hwS, hdw⟩ := Nat.find_spec hex
    rw [← hd_def] at hdw
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      rw [hd0, pow_zero, _root_.Matrix.one_apply] at hdw
      split_ifs at hdw with h
      · exact huS (h ▸ hwS)
      · exact lt_irrefl 0 hdw
    obtain ⟨L, hlen, hne, hhead, hch, hlast⟩ :=
      exists_walk_list_of_pow_pos hirr.nonneg d hd_pos u w hdw
    have hdisj : ∀ x ∈ L, x ∉ S := by
      intro x hx hxS
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have hi_lt : i < d := hlen ▸ hi
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · have h0 : L[0] = u := by simpa [List.head_eq_getElem_zero] using hhead
        exact huS (h0 ▸ hxS)
      · let L' := L.take i
        have hL'_ne : L' ≠ [] := by
          intro h
          have : L'.length = 0 := by rw [h]; rfl
          rw [List.length_take, Nat.min_eq_left (by omega)] at this
          omega
        have hL'_len : L'.length = i := by
          rw [List.length_take, Nat.min_eq_left (by omega)]
        have hL'_ch : L'.IsChain (fun a b ↦ 0 < M a b) := hch.prefix (List.take_prefix i L)
        have hL'_head : L'.head hL'_ne = u := by
          rw [List.head_eq_getElem_zero hL'_ne, List.getElem_take,
            ← List.head_eq_getElem_zero hne, hhead]
        have hL'_last : 0 < M (L'.getLast hL'_ne) L[i] := by
          have hstep : 0 < M (L[i - 1]'(by omega)) L[i] := by
            have h := List.isChain_iff_getElem.mp hch (i - 1) (by omega)
            have heq : L[i - 1 + 1]'(by omega) = L[i] := by congr 1; omega
            rwa [heq] at h
          have hgl : L'.getLast hL'_ne = L[i - 1]'(by omega) := by
            rw [List.getLast_eq_getElem]
            simp [L', hL'_len]
          rwa [hgl]
        have hpos_i : 0 < (M ^ i) u L[i] := by
          have hpow := pow_pos_of_walk_list hirr.nonneg L' hL'_ne L[i] hL'_ch hL'_last
          rwa [hL'_len, hL'_head] at hpow
        exact Nat.find_min hex hi_lt ⟨L[i], hxS, hpos_i⟩
    have hnd : L.Nodup := by
      by_contra hnot
      obtain ⟨as, x, bs, cs, hEq⟩ := exists_append_cons_of_not_nodup hnot
      let L₂ := as ++ x :: cs
      have hL₂_ne : L₂ ≠ [] := List.append_ne_nil_of_right_ne_nil as (List.cons_ne_nil x cs)
      have hL₂_lt : L₂.length < d := by
        rw [← hlen, hEq]
        simp [L₂]; omega
      have hL₂_ch : L₂.IsChain (fun a b ↦ 0 < M a b) := by
        rw [hEq] at hch
        have hc1 : (as ++ [x]).IsChain (fun a b ↦ 0 < M a b) :=
          hch.prefix ⟨bs ++ x :: cs, by simp [List.append_assoc]⟩
        have hc2 : (x :: cs).IsChain (fun a b ↦ 0 < M a b) :=
          hch.suffix ⟨as ++ x :: bs, by simp [List.append_assoc]⟩
        simpa [L₂] using hc1.append_overlap hc2 (List.cons_ne_nil x [])
      have hL₂_head : L₂.head hL₂_ne = u := by
        rw [← hhead]
        subst hEq
        cases as <;> simp [L₂]
      have hL₂_last : 0 < M (L₂.getLast hL₂_ne) w := by
        have hgl : L₂.getLast hL₂_ne = L.getLast hne := by
          subst hEq
          cases cs with
          | nil =>
            have hl1 : (as ++ [x]).getLast hL₂_ne = x :=
              List.getLast_append_singleton (l := as) (a := x)
            have heq : as ++ x :: bs ++ [x] = (as ++ x :: bs) ++ [x] := by simp [List.append_assoc]
            have hl2 : (as ++ x :: bs ++ [x]).getLast hne = x := by
              rw [List.getLast_congr hne
                (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil x [])) heq]
              exact List.getLast_append_singleton (l := as ++ x :: bs) (a := x)
            exact hl1.trans hl2.symm
          | cons c cs' =>
            have heq1 : as ++ x :: c :: cs' = (as ++ [x]) ++ (c :: cs') := by
              simp [List.append_assoc]
            have hl1 : (as ++ x :: c :: cs').getLast hL₂_ne =
                (c :: cs').getLast (List.cons_ne_nil c cs') := by
              rw [List.getLast_congr hL₂_ne
                (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil c cs')) heq1]
              exact List.getLast_append_of_right_ne_nil (as ++ [x]) (c :: cs')
                (List.cons_ne_nil c cs')
            have heq2 : as ++ x :: bs ++ x :: c :: cs' =
                (as ++ x :: bs ++ [x]) ++ (c :: cs') := by simp [List.append_assoc]
            have hl2 : (as ++ x :: bs ++ x :: c :: cs').getLast hne =
                (c :: cs').getLast (List.cons_ne_nil c cs') := by
              rw [List.getLast_congr hne
                (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil c cs')) heq2]
              exact List.getLast_append_of_right_ne_nil (as ++ x :: bs ++ [x]) (c :: cs')
                (List.cons_ne_nil c cs')
            exact hl1.trans hl2.symm
        rwa [hgl]
      have hpos2 : 0 < (M ^ L₂.length) u w := by
        rw [← hL₂_head]
        exact pow_pos_of_walk_list hirr.nonneg L₂ hL₂_ne w hL₂_ch hL₂_last
      exact Nat.find_min hex hL₂_lt ⟨w, hwS, hpos2⟩
    have hcard : d ≤ Fintype.card V - S.card := by
      have hsub : L.toFinset ⊆ Finset.univ \ S := by
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hdisj x (List.mem_toFinset.mp hx)⟩
      have h1 : d = L.toFinset.card := by rw [← hlen, List.toFinset_card_of_nodup hnd]
      have h2 : L.toFinset.card ≤ (Finset.univ \ S).card := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ] at h2
      omega
    exact ⟨d, w, hwS, hcard, hdw⟩

/-- **Wielandt's exponent theorem**: an `n × n` entrywise nonnegative real matrix `M` (`n ≥ 1`) is
primitive if and only if its `(n ^ 2 - 2 * n + 2)`-th power (written `n ^ 2 + 2 - 2 * n` to avoid
natural-number truncation at `n = 1`) is entrywise strictly positive. -/
theorem isPrimitive_iff_pow_wielandt_pos {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {M : _root_.Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    M.IsPrimitive ↔
      ∀ i j : V, 0 < (M ^ (Fintype.card V ^ 2 + 2 - 2 * Fintype.card V)) i j := by
  classical
  set n := Fintype.card V
  have hn1 : 1 ≤ n := Fintype.card_pos
  have hexp_pos : 0 < n ^ 2 + 2 - 2 * n := by
    have : 2 * n ≤ n ^ 2 + 1 := by nlinarith
    omega
  constructor
  · intro hprim
    rcases Nat.eq_or_lt_of_le hn1 with hn_eq | hn2
    · have hexp1 : n ^ 2 + 2 - 2 * n = 1 := by rw [← hn_eq]; norm_num
      rw [hexp1, pow_one]
      have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      obtain ⟨_, K, hK, hposK⟩ := hprim
      intro i j
      have hij : i = j := Subsingleton.elim i j
      subst hij
      by_contra hle
      have h0 : M i i = 0 := le_antisymm (not_lt.mp hle) (hM i i)
      have hpow0 : ∀ m ≥ 1, (M ^ m) i i = 0 := by
        intro m hm
        cases m with
        | zero => omega
        | succ m' =>
          rw [pow_succ, _root_.Matrix.mul_apply]
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          rw [Subsingleton.elim z i, h0, mul_zero]
      exact (hposK i i).ne' (hpow0 K hK)
    · have hn_ge2 : 2 ≤ n := hn2
      have hirr : M.IsIrreducible := hprim.isIrreducible
      obtain ⟨C, hCne, hCnd, hs1, hs_le, hCch, hClast⟩ :=
        exists_short_simple_cycle_of_isPrimitive hprim hn_ge2
      set s := C.length
      have hloopC : ∀ w ∈ C, 0 < (M ^ s) w w := by
        intro w hw
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
        let C' := C.rotate k
        have hC'_len : C'.length = s := List.length_rotate C k
        have hC'_ne : C' ≠ [] := by
          intro h
          have : C'.length = 0 := by rw [h]; rfl
          omega
        have hC'_head : C'.head hC'_ne = C[k] := by
          rw [List.head_eq_getElem_zero]
          simp [C', List.getElem_rotate, Nat.mod_eq_of_lt hk]
        have hC_step : ∀ j (hj : j < C.length),
            0 < M C[j] (C[(j + 1) % C.length]'(Nat.mod_lt _ (by omega))) := by
          intro j hj
          by_cases hlast : j + 1 = C.length
          · have h1 : C[j] = C.getLast hCne := by
              rw [List.getLast_eq_getElem]; congr 1; omega
            have h2 : C[(j + 1) % C.length]'(Nat.mod_lt _ (by omega)) = C.head hCne := by
              rw [List.head_eq_getElem_zero]; congr 1; rw [hlast, Nat.mod_self]
            rw [h1, h2]; exact hClast
          · have hlt : j + 1 < C.length := by omega
            have h2 : C[(j + 1) % C.length]'(Nat.mod_lt _ (by omega)) = C[j + 1] := by
              congr 1; exact Nat.mod_eq_of_lt hlt
            rw [h2]; exact List.isChain_iff_getElem.mp hCch j hlt
        have hC'_chain : C'.IsChain (fun a b ↦ 0 < M a b) := by
          rw [List.isChain_iff_getElem]
          intro i hi
          simp only [C', List.getElem_rotate]
          have hcongr : C[(i + 1 + k) % C.length]'(Nat.mod_lt _ (by omega)) =
              C[((i + k) % C.length + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by
            congr 1
            rw [Nat.add_right_comm, Nat.mod_add_mod]
          rw [hcongr]
          exact hC_step ((i + k) % C.length) (Nat.mod_lt _ (by omega))
        have hC'_last : 0 < M (C'.getLast hC'_ne) (C'.head hC'_ne) := by
          rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
          simp only [C', List.getElem_rotate, List.length_rotate]
          have hcongr : C[(0 + k) % C.length]'(Nat.mod_lt _ (by omega)) =
              C[((C.length - 1 + k) % C.length + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by
            congr 1
            rw [Nat.mod_add_mod, show C.length - 1 + k + 1 = k + C.length by omega,
              Nat.add_mod_right, zero_add]
          rw [hcongr]
          exact hC_step ((C.length - 1 + k) % C.length) (Nat.mod_lt _ (by omega))
        have hpow := pow_pos_of_walk_list hM C' hC'_ne (C'.head hC'_ne) hC'_chain hC'_last
        rwa [hC'_len, hC'_head] at hpow
      have hreach_C : ∀ w ∈ C, ∀ y : V, 0 < (M ^ ((n - 1) * s)) w y := by
        intro w hw
        let R : ℕ → Finset V := fun k ↦ Finset.univ.filter fun y ↦ 0 < (M ^ (k * s)) w y
        have hR0 : w ∈ R 0 := by simp [R]
        have hRmono : ∀ k, R k ⊆ R (k + 1) := by
          intro k y hy
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          rw [Nat.add_one_mul, Nat.add_comm]
          exact pow_add_apply_pos hM (hloopC w hw) hy
        have hRstep : ∀ k, R k = R (k + 1) → ∀ m, R (k + m) = R k := by
          intro k heq m
          induction m with
          | zero => simp
          | succ m ih =>
            ext y
            simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
            have hkm : ∀ a : ℕ, (0 < (M ^ ((a + 1) * s)) w y) ↔
                ∃ z ∈ R a, 0 < (M ^ s) z y := by
              intro a
              rw [Nat.add_one_mul, pow_add,
                mul_apply_pos_iff (nonneg_pow hM (a * s)) (nonneg_pow hM s)]
              simp [R]
            rw [← Nat.add_assoc, hkm (k + m), ih, ← hkm k]
            have := Finset.ext_iff.mp heq y
            simpa [R] using this.symm
        have hRfull_of_eq : ∀ k, R k = R (k + 1) → R k = Finset.univ := by
          intro k heq
          obtain ⟨_, K, hK, hposK⟩ := hprim
          have hKm : K ≤ (k + K) * s := by nlinarith
          have hfull : ∀ y, 0 < (M ^ ((k + K) * s)) w y :=
            pow_pos_of_le_of_isIrreducible hirr (hposK w) ((k + K) * s) hKm
          have hRuniv : R (k + K) = Finset.univ := by
            ext y; simp [R, hfull y]
          rw [← hRstep k heq K, hRuniv]
        have hcard_ge : ∀ k : ℕ, R k = Finset.univ ∨ k + 1 ≤ (R k).card := by
          intro k
          induction k with
          | zero =>
            exact Or.inr (Finset.one_le_card.mpr ⟨w, hR0⟩)
          | succ k ih =>
            rcases ih with huniv | hcard
            · left
              exact Finset.eq_univ_iff_forall.mpr fun y ↦ hRmono k (huniv ▸ Finset.mem_univ y)
            · by_cases heq : R k = R (k + 1)
              · left
                rw [← heq]
                exact hRfull_of_eq k heq
              · right
                have hssub : R k ⊂ R (k + 1) := ssubset_iff_subset_ne.mpr ⟨hRmono k, heq⟩
                have hlt := Finset.card_lt_card hssub
                omega
        have hfinal : R (n - 1) = Finset.univ := by
          rcases hcard_ge (n - 1) with huniv | hcard
          · exact huniv
          · exact Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by omega))
        intro y
        have hy : y ∈ R (n - 1) := hfinal ▸ Finset.mem_univ y
        exact (Finset.mem_filter.mp hy).2
      intro u y
      have hSne : C.toFinset.Nonempty := ⟨C.head hCne, List.mem_toFinset.mpr (List.head_mem hCne)⟩
      obtain ⟨d, w, hwS, hd_le, hduw⟩ := exists_short_path_to_finset hirr C.toFinset hSne u
      have hwC : w ∈ C := List.mem_toFinset.mp hwS
      have hScard : C.toFinset.card = s := List.toFinset_card_of_nodup hCnd
      have hreach_u : ∀ z : V, 0 < (M ^ (d + (n - 1) * s)) u z := fun z ↦
        pow_add_apply_pos hM hduw (hreach_C w hwC z)
      have hbound : d + (n - 1) * s ≤ n ^ 2 + 2 - 2 * n := by
        have h1 : d ≤ n - s := hScard ▸ hd_le
        have h2 : n + (n - 2) * s ≤ n + (n - 2) * (n - 1) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left (n - 2) hs_le) n
        have h3 : d + (n - 1) * s ≤ n + (n - 2) * s := by
          zify [show s ≤ n by omega, show 1 ≤ n by omega, show 2 ≤ n by omega] at h1 ⊢
          nlinarith
        have h4 : n + (n - 2) * (n - 1) = n ^ 2 + 2 - 2 * n := by
          zify [show 1 ≤ n by omega, show 2 ≤ n by omega,
            show 2 * n ≤ n ^ 2 + 2 by nlinarith]
          ring
        omega
      exact pow_pos_of_le_of_isIrreducible hirr hreach_u (n ^ 2 + 2 - 2 * n) hbound y
  · intro hpos
    exact ⟨hM, n ^ 2 + 2 - 2 * n, hexp_pos, hpos⟩

end CslibFrontier.Matrix
