module

public import CslibFrontier.Computability.Circuit.Monotone.Synthesis
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push

/-!
# Monotone Circuit Upper Bound for Threshold-2

This module defines the threshold-2 Boolean function `T₂` on `n` Boolean inputs and constructs a
monotone Boolean circuit over `{AND, OR, const}` computing `T₂(x₁, ..., xₙ)` using at most
`2n + √(2n) + O(n^{1/3})` gates. The construction embeds the `n` input wires as edges of a
complete multipartite graph `K_{p × q}` with `p = ⌈n^{1/6}⌉ + 1` parts of size `q = ⌈√2 · n^{1/3}⌉`,
computes vertex-incidence disjunctions, evaluates per-part `(T₁, T₂)` pairs via a square-root grid
decomposition, and combines the part-level outputs with a sequential threshold-3 counter.

## Main definitions

* `CslibFrontier.Computability.Circuit.Monotone.threshold2`: the threshold-2 Boolean function.
* `CslibFrontier.Computability.Circuit.Monotone.MultipartiteEdge`: canonical edge index of the
  complete `p`-partite graph with `q` vertices per part.

## Main results

* `CslibFrontier.Computability.Circuit.Monotone.card_multipartiteEdge`: edge count of `K_{p × q}`.
* `CslibFrontier.Computability.Circuit.Monotone.exists_monotone_threshold2_circuit`: existence of a
  monotone Boolean circuit for `threshold2 n` with `2n + √(2n) + O(n^{1/3})` gates.
-/

public section

namespace CslibFrontier.Computability.Circuit.Monotone

open Cslib.Circuits

/-- The threshold-2 Boolean function on `n` inputs: returns `true` iff at least two coordinates
of `τ` are `true`. -/
def threshold2 (n : ℕ) (τ : Fin n → Bool) : Bool :=
  decide (2 ≤ (Finset.univ.filter fun i : Fin n => τ i = true).card)

/-- `threshold2 n τ = true` iff there exist two distinct indices where `τ` is `true`. -/
theorem threshold2_eq_true_iff {n : ℕ} {τ : Fin n → Bool} :
    threshold2 n τ = true ↔ ∃ a b : Fin n, a ≠ b ∧ τ a = true ∧ τ b = true := by
  simp only [threshold2, decide_eq_true_eq]
  rw [show (2 ≤ (Finset.univ.filter fun i : Fin n => τ i = true).card) ↔
      1 < (Finset.univ.filter fun i : Fin n => τ i = true).card from by omega,
    Finset.one_lt_card_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a, b, ha, hb, hne⟩ => ⟨a, b, hne, ha, hb⟩,
    fun ⟨a, b, hne, ha, hb⟩ => ⟨a, b, ha, hb, hne⟩⟩

/-- Canonical edges of the complete `p`-partite graph with `q` vertices per part, represented as
ordered endpoint pairs `(fst, snd)` with `fst.1 < snd.1`. -/
@[ext]
structure MultipartiteEdge (p q : ℕ) : Type where
  /-- First endpoint `(part₁, vertex₁)`. -/
  fst : Fin p × Fin q
  /-- Second endpoint `(part₂, vertex₂)`. -/
  snd : Fin p × Fin q
  /-- Strict ordering on part indices giving each undirected edge a unique representative. -/
  part_lt : fst.1 < snd.1

/-- `MultipartiteEdge p q` has decidable equality. -/
instance instDecidableEqMultipartiteEdge (p q : ℕ) : DecidableEq (MultipartiteEdge p q) :=
  fun a b => decidable_of_iff (a.fst = b.fst ∧ a.snd = b.snd)
    ⟨fun ⟨h1, h2⟩ => MultipartiteEdge.ext h1 h2, fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- `MultipartiteEdge p q` is finite. -/
instance instFintypeMultipartiteEdge (p q : ℕ) : Fintype (MultipartiteEdge p q) :=
  Fintype.ofEquiv ({ ab : Fin p × Fin p // ab.1 < ab.2 } × (Fin q × Fin q))
    { toFun := fun x => ⟨(x.1.1.1, x.2.1), (x.1.1.2, x.2.2), x.1.2⟩
      invFun := fun e => (⟨(e.fst.1, e.snd.1), e.part_lt⟩, (e.fst.2, e.snd.2))
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, _⟩ => rfl }

/-- The complete `p`-partite graph with `q` vertices per part has `p * (p - 1) / 2 * q^2` edges. -/
theorem card_multipartiteEdge (p q : ℕ) :
    Fintype.card (MultipartiteEdge p q) = (p * (p - 1) / 2) * (q * q) := by
  let eEquiv : MultipartiteEdge p q ≃
      { ab : Fin p × Fin p // ab.1 < ab.2 } × (Fin q × Fin q) :=
    { toFun := fun e => (⟨(e.fst.1, e.snd.1), e.part_lt⟩, (e.fst.2, e.snd.2))
      invFun := fun x => ⟨(x.1.1.1, x.2.1), (x.1.1.2, x.2.2), x.1.2⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, _⟩⟩ => rfl }
  rw [Fintype.card_congr eEquiv, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
  congr 1
  have hlt : Fintype.card { ab : Fin p × Fin p // ab.1 < ab.2 } =
      (Finset.univ.filter fun ab : Fin p × Fin p => ab.1 < ab.2).card :=
    Fintype.card_subtype _
  rw [hlt]
  let Slt := Finset.univ.filter fun ab : Fin p × Fin p => ab.1 < ab.2
  let Sgt := Finset.univ.filter fun ab : Fin p × Fin p => ab.2 < ab.1
  have hdisj : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro ab h1 h2
    simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hswap : Slt.card = Sgt.card := by
    refine Finset.card_bij (fun ab _ => (ab.2, ab.1)) ?_ ?_ ?_
    · intro ab hab
      simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
      exact hab
    · intro a _ b _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro ab hab
      refine ⟨(ab.2, ab.1), ?_, rfl⟩
      simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
      exact hab
  have hunion : Slt ∪ Sgt = (Finset.univ : Finset (Fin p)).offDiag := by
    ext ⟨a, b⟩
    simp only [Slt, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag, ne_eq]
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h, ne_of_lt]
    · simp
    · simp [h, ne_of_gt]
  have hdouble : 2 * Slt.card = p * (p - 1) := by
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, ← hswap] at h1
    have h2 : p * p - p = p * (p - 1) := by
      cases p with
      | zero => simp
      | succ k => simp [Nat.mul_succ, Nat.succ_mul]
    omega
  rw [← hdouble, Nat.mul_div_right _ (by norm_num)]

/-- Endpoints of a `MultipartiteEdge` are distinct. -/
theorem multipartiteEdge_endpoints_ne {p q : ℕ} (e : MultipartiteEdge p q) :
    e.fst ≠ e.snd := fun h => ne_of_lt e.part_lt (congrArg Prod.fst h)

private theorem rpow_sixth_bounds {n : ℕ} (hn : 1 ≤ n) :
    let x : ℝ := (n : ℝ) ^ ((1 : ℝ) / 6)
    1 ≤ x ∧ x * x = (n : ℝ) ^ ((1 : ℝ) / 3) ∧
      x * x * x = Real.sqrt n ∧
      (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) = (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨Real.one_le_rpow hn1 (by norm_num), ?_, ?_, ?_⟩
  · rw [← Real.rpow_add (by positivity : (0 : ℝ) < n)]; norm_num
  · rw [← Real.rpow_add (by positivity : (0 : ℝ) < n),
      ← Real.rpow_add (by positivity : (0 : ℝ) < n), Real.sqrt_eq_rpow]
    norm_num
  · rw [← Real.rpow_add (by positivity : (0 : ℝ) < n)]; norm_num

private theorem monotone_orList {n : ℕ} {s : Set ((Fin n → Bool) → Bool)}
    (fs : List ((Fin n → Bool) → Bool)) (hfs : ∀ f ∈ fs, f ∈ s) (hne : fs ≠ []) :
    Synthesis Monotone.interpretation s {fun x => fs.any (· x)} (fs.length - 1) := by
  induction fs with
  | nil => exact absurd rfl hne
  | cons f rest ih =>
    cases rest with
    | nil =>
      simpa using Synthesis.of_mem (I := Monotone.interpretation) (hfs f List.mem_cons_self)
    | cons g rest' =>
      have h1 := Synthesis.of_mem (I := Monotone.interpretation) (hfs f List.mem_cons_self)
      have h2 := ih (fun h hh => hfs h (List.mem_cons_of_mem _ hh)) (List.cons_ne_nil _ _)
      have hcomb := Synthesis.monotone_or h1 h2
      simpa [Nat.add_comm, Nat.add_left_comm] using hcomb.mono Set.Subset.rfl Set.Subset.rfl
        (by simp)

private theorem monotone_orList_any {n : ℕ} {s : Set ((Fin n → Bool) → Bool)}
    (fs : List ((Fin n → Bool) → Bool)) (hfs : ∀ f ∈ fs, f ∈ s) :
    Synthesis Monotone.interpretation s {fun x => fs.any (· x)}
      (if fs = [] then 1 else fs.length - 1) := by
  by_cases hne : fs = []
  · subst hne
    simpa using Synthesis.monotone_const (n := n) (s := s) false
  · simpa [hne] using monotone_orList fs hfs hne

private theorem monotone_seq_t1_t2 {n : ℕ} {s : Set ((Fin n → Bool) → Bool)}
    (fs : List ((Fin n → Bool) → Bool)) (hfs : ∀ f ∈ fs, f ∈ s) :
    Synthesis Monotone.interpretation s
      {fun x => decide (1 ≤ fs.countP (· x)), fun x => decide (2 ≤ fs.countP (· x))}
      (3 * fs.length + 2) := by
  induction fs with
  | nil =>
    have h0 := Synthesis.monotone_const (n := n) (s := s) false
    have hsub : ({fun _ : Fin n → Bool => decide (1 ≤ (0 : ℕ)),
        fun _ : Fin n → Bool => decide (2 ≤ (0 : ℕ))} : Set ((Fin n → Bool) → Bool)) ⊆
        {fun _ => false} := by
      intro f hf
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf ⊢
      rcases hf with rfl | rfl <;> funext x <;> rfl
    exact h0.mono Set.Subset.rfl hsub (by omega)
  | cons f rest ih =>
    have hrec := ih (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
    set s1 : (Fin n → Bool) → Bool := fun x => decide (1 ≤ rest.countP (· x))
    set s2 : (Fin n → Bool) → Bool := fun x => decide (2 ≤ rest.countP (· x))
    have hstep1 : Synthesis Monotone.interpretation (s ∪ {s1, s2})
        {fun x => f x || s1 x} 1 := by
      have hf : Synthesis Monotone.interpretation (s ∪ {s1, s2}) {f} 0 :=
        Synthesis.of_mem (Set.mem_union_left _ (hfs f List.mem_cons_self))
      have hs1 : Synthesis Monotone.interpretation (s ∪ {s1, s2}) {s1} 0 :=
        Synthesis.of_mem (Set.mem_union_right _ (by simp))
      simpa using Synthesis.monotone_or hf hs1
    have hstep2 : Synthesis Monotone.interpretation (s ∪ {s1, s2})
        {fun x => s2 x || (f x && s1 x)} 2 := by
      have hf : Synthesis Monotone.interpretation (s ∪ {s1, s2}) {f} 0 :=
        Synthesis.of_mem (Set.mem_union_left _ (hfs f List.mem_cons_self))
      have hs1 : Synthesis Monotone.interpretation (s ∪ {s1, s2}) {s1} 0 :=
        Synthesis.of_mem (Set.mem_union_right _ (by simp))
      have hs2 : Synthesis Monotone.interpretation (s ∪ {s1, s2}) {s2} 0 :=
        Synthesis.of_mem (Set.mem_union_right _ (by simp))
      simpa using Synthesis.monotone_or hs2 (Synthesis.monotone_and hf hs1)
    have hboth := hrec.trans (hstep1.union hstep2)
    have heq1 : (fun x => f x || s1 x) = (fun x => decide (1 ≤ (f :: rest).countP (· x))) := by
      funext x
      simp only [s1, List.countP_cons]
      by_cases h1 : 1 ≤ rest.countP (· x) <;> cases f x <;> simp [h1]
    have heq2 : (fun x => s2 x || (f x && s1 x)) =
        (fun x => decide (2 ≤ (f :: rest).countP (· x))) := by
      funext x
      simp only [s1, s2, List.countP_cons]
      by_cases h1 : 1 ≤ rest.countP (· x) <;>
        by_cases h2 : 2 ≤ rest.countP (· x) <;>
        cases f x <;> simp [h1, h2]; omega
    have hsub : ({fun x => decide (1 ≤ (f :: rest).countP (· x)),
        fun x => decide (2 ≤ (f :: rest).countP (· x))} : Set ((Fin n → Bool) → Bool)) ⊆
        {fun x => f x || s1 x} ∪ {fun x => s2 x || (f x && s1 x)} := by
      rw [heq1, heq2]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union] at hg ⊢
      tauto
    exact hboth.mono Set.Subset.rfl hsub (by simp; omega)

private theorem monotone_seq_t3 {n : ℕ} {s : Set ((Fin n → Bool) → Bool)}
    (fs : List ((Fin n → Bool) → Bool)) (hfs : ∀ f ∈ fs, f ∈ s) :
    Synthesis Monotone.interpretation s {fun x => decide (3 ≤ fs.countP (· x))}
      (5 * fs.length + 3) := by
  suffices h : Synthesis Monotone.interpretation s
      {fun x => decide (1 ≤ fs.countP (· x)),
       fun x => decide (2 ≤ fs.countP (· x)),
       fun x => decide (3 ≤ fs.countP (· x))} (5 * fs.length + 3) by
    exact h.mono Set.Subset.rfl (by intro f hf; simp only [Set.mem_singleton_iff] at hf; simp [hf])
      le_rfl
  induction fs with
  | nil =>
    have h0 := Synthesis.monotone_const (n := n) (s := s) false
    have hsub : ({fun _ : Fin n → Bool => decide (1 ≤ (0 : ℕ)),
        fun _ : Fin n → Bool => decide (2 ≤ (0 : ℕ)),
        fun _ : Fin n → Bool => decide (3 ≤ (0 : ℕ))} : Set ((Fin n → Bool) → Bool)) ⊆
        {fun _ => false} := by
      intro f hf
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf ⊢
      rcases hf with rfl | rfl | rfl <;> funext x <;> rfl
    exact h0.mono Set.Subset.rfl hsub (by omega)
  | cons f rest ih =>
    have hrec := ih (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
    set s1 : (Fin n → Bool) → Bool := fun x => decide (1 ≤ rest.countP (· x))
    set s2 : (Fin n → Bool) → Bool := fun x => decide (2 ≤ rest.countP (· x))
    set s3 : (Fin n → Bool) → Bool := fun x => decide (3 ≤ rest.countP (· x))
    set s' := s ∪ {s1, s2, s3}
    have hf : Synthesis Monotone.interpretation s' {f} 0 :=
      Synthesis.of_mem (Set.mem_union_left _ (hfs f List.mem_cons_self))
    have hs1 : Synthesis Monotone.interpretation s' {s1} 0 :=
      Synthesis.of_mem (Set.mem_union_right _ (by simp))
    have hs2 : Synthesis Monotone.interpretation s' {s2} 0 :=
      Synthesis.of_mem (Set.mem_union_right _ (by simp))
    have hs3 : Synthesis Monotone.interpretation s' {s3} 0 :=
      Synthesis.of_mem (Set.mem_union_right _ (by simp))
    have h1 : Synthesis Monotone.interpretation s' {fun x => f x || s1 x} 1 := by
      simpa using Synthesis.monotone_or hf hs1
    have h2 : Synthesis Monotone.interpretation s' {fun x => s2 x || (f x && s1 x)} 2 := by
      simpa using Synthesis.monotone_or hs2 (Synthesis.monotone_and hf hs1)
    have h3 : Synthesis Monotone.interpretation s' {fun x => s3 x || (f x && s2 x)} 2 := by
      simpa using Synthesis.monotone_or hs3 (Synthesis.monotone_and hf hs2)
    have hall := hrec.trans ((h1.union h2).union h3)
    have heq1 : (fun x => f x || s1 x) = (fun x => decide (1 ≤ (f :: rest).countP (· x))) := by
      funext x
      simp only [s1, List.countP_cons]
      by_cases h1 : 1 ≤ rest.countP (· x) <;> cases f x <;> simp [h1]
    have heq2 : (fun x => s2 x || (f x && s1 x)) =
        (fun x => decide (2 ≤ (f :: rest).countP (· x))) := by
      funext x
      simp only [s1, s2, List.countP_cons]
      by_cases h1 : 1 ≤ rest.countP (· x) <;>
        by_cases h2 : 2 ≤ rest.countP (· x) <;>
        cases f x <;> simp [h1, h2]; omega
    have heq3 : (fun x => s3 x || (f x && s2 x)) =
        (fun x => decide (3 ≤ (f :: rest).countP (· x))) := by
      funext x
      simp only [s2, s3, List.countP_cons]
      by_cases h2 : 2 ≤ rest.countP (· x) <;>
        by_cases h3 : 3 ≤ rest.countP (· x) <;>
        cases f x <;> simp [h2, h3]; omega
    have hsub : ({fun x => decide (1 ≤ (f :: rest).countP (· x)),
        fun x => decide (2 ≤ (f :: rest).countP (· x)),
        fun x => decide (3 ≤ (f :: rest).countP (· x))} : Set ((Fin n → Bool) → Bool)) ⊆
        ({fun x => f x || s1 x} ∪ {fun x => s2 x || (f x && s1 x)}) ∪
          {fun x => s3 x || (f x && s2 x)} := by
      rw [heq1, heq2, heq3]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union] at hg ⊢
      tauto
    exact hall.mono Set.Subset.rfl hsub (by simp; omega)

private theorem monotone_S2_grid {n : ℕ} {s : Set ((Fin n → Bool) → Bool)}
    (fs : List ((Fin n → Bool) → Bool)) (hfs : ∀ f ∈ fs, f ∈ s) :
    Synthesis Monotone.interpretation s
      {fun x => decide (1 ≤ fs.countP (· x)), fun x => decide (2 ≤ fs.countP (· x))}
      (2 * fs.length + 10 * Nat.ceil (Real.sqrt fs.length) + 10) := by
  by_cases hm0 : fs.length = 0
  · obtain rfl : fs = [] := List.eq_nil_of_length_eq_zero hm0
    exact (monotone_seq_t1_t2 [] hfs).mono Set.Subset.rfl Set.Subset.rfl (by simp)
  · set m := fs.length
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    let r : ℕ := Nat.ceil (Real.sqrt m)
    have hr_ge : Real.sqrt m ≤ (r : ℝ) := Nat.le_ceil _
    have hr_pos : 0 < r := by
      have : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le (by positivity) hr_ge
      exact_mod_cast this
    have hmr : m ≤ r * r := by
      have hreal : (m : ℝ) ≤ (r : ℝ) * (r : ℝ) := by
        calc
          (m : ℝ) = Real.sqrt m * Real.sqrt m := (Real.mul_self_sqrt (by positivity)).symm
          _ ≤ (r : ℝ) * (r : ℝ) := mul_le_mul hr_ge hr_ge (by positivity) (by positivity)
      exact_mod_cast hreal
    let fAt (idx : Fin m) : (Fin n → Bool) → Bool := fs[idx.val]
    have hfAt_mem : ∀ idx : Fin m, fAt idx ∈ s := fun idx => hfs _ (List.getElem_mem _)
    let rowIdx (a : Fin r) : List (Fin m) :=
      (List.finRange m).filter fun idx => decide (idx.val / r = a.val)
    let colIdx (b : Fin r) : List (Fin m) :=
      (List.finRange m).filter fun idx => decide (idx.val % r = b.val)
    let rowFn (a : Fin r) : (Fin n → Bool) → Bool :=
      fun x => (rowIdx a).any (fun idx => fAt idx x)
    let colFn (b : Fin r) : (Fin n → Bool) → Bool :=
      fun x => (colIdx b).any (fun idx => fAt idx x)
    have hrow_syn : ∀ a : Fin r, Synthesis Monotone.interpretation s {rowFn a}
        (if (rowIdx a).map fAt = [] then 1 else ((rowIdx a).map fAt).length - 1) := by
      intro a
      have h := monotone_orList_any ((rowIdx a).map fAt) fun g hg => by
        obtain ⟨idx, -, rfl⟩ := List.mem_map.mp hg
        exact hfAt_mem idx
      have heq : (fun x => ((rowIdx a).map fAt).any (· x)) = rowFn a := by
        funext x; simp [rowFn, List.any_map]; rfl
      rwa [heq] at h
    have hcol_syn : ∀ b : Fin r, Synthesis Monotone.interpretation s {colFn b}
        (if (colIdx b).map fAt = [] then 1 else ((colIdx b).map fAt).length - 1) := by
      intro b
      have h := monotone_orList_any ((colIdx b).map fAt) fun g hg => by
        obtain ⟨idx, -, rfl⟩ := List.mem_map.mp hg
        exact hfAt_mem idx
      have heq : (fun x => ((colIdx b).map fAt).any (· x)) = colFn b := by
        funext x; simp [colFn, List.any_map]; rfl
      rwa [heq] at h
    have hrow_sum : (∑ a : Fin r,
        if (rowIdx a).map fAt = [] then 1 else ((rowIdx a).map fAt).length - 1) ≤ m + r := by
      have hle : ∀ a : Fin r,
          (if (rowIdx a).map fAt = [] then 1 else ((rowIdx a).map fAt).length - 1) ≤
            (rowIdx a).length + 1 := fun a => by
        split_ifs
        · omega
        · simp only [List.length_map]; omega
      calc
        ∑ a : Fin r, (if (rowIdx a).map fAt = [] then 1 else ((rowIdx a).map fAt).length - 1)
            ≤ ∑ a : Fin r, ((rowIdx a).length + 1) := Finset.sum_le_sum fun a _ => hle a
        _ = (∑ a : Fin r, (rowIdx a).length) + r := by rw [Finset.sum_add_distrib]; simp
        _ = m + r := by
          congr 1
          have hcard : ∑ a : Fin r, (rowIdx a).length =
              ∑ a : Fin r, (Finset.univ.filter fun idx : Fin m => idx.val / r = a.val).card := by
            refine Finset.sum_congr rfl fun a _ => ?_
            have hnd : (rowIdx a).Nodup := (List.nodup_finRange m).filter _
            rw [← List.toFinset_card_of_nodup hnd]
            congr 1; ext idx; simp [rowIdx]
          have hsum_eq :
              ∑ a : Fin r, (Finset.univ.filter fun idx : Fin m => idx.val / r = a.val).card =
                m := by
            rw [← Finset.card_biUnion]
            · have : Finset.univ.biUnion (fun a : Fin r =>
                  Finset.univ.filter fun idx : Fin m => idx.val / r = a.val) = Finset.univ := by
                ext idx
                simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
                  iff_true]
                exact ⟨⟨idx.val / r, Nat.div_lt_of_lt_mul (lt_of_lt_of_le idx.isLt hmr)⟩, rfl⟩
              rw [this, Finset.card_univ, Fintype.card_fin]
            · intro a _ b _ hab
              rw [Function.onFun, Finset.disjoint_left]
              intro idx h1 h2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              exact hab (Fin.ext (h1.symm.trans h2))
          rw [hcard, hsum_eq]
    have hcol_sum : (∑ b : Fin r,
        if (colIdx b).map fAt = [] then 1 else ((colIdx b).map fAt).length - 1) ≤ m + r := by
      have hle : ∀ b : Fin r,
          (if (colIdx b).map fAt = [] then 1 else ((colIdx b).map fAt).length - 1) ≤
            (colIdx b).length + 1 := fun b => by
        split_ifs
        · omega
        · simp only [List.length_map]; omega
      calc
        ∑ b : Fin r, (if (colIdx b).map fAt = [] then 1 else ((colIdx b).map fAt).length - 1)
            ≤ ∑ b : Fin r, ((colIdx b).length + 1) := Finset.sum_le_sum fun b _ => hle b
        _ = (∑ b : Fin r, (colIdx b).length) + r := by rw [Finset.sum_add_distrib]; simp
        _ = m + r := by
          congr 1
          have hcard : ∑ b : Fin r, (colIdx b).length =
              ∑ b : Fin r, (Finset.univ.filter fun idx : Fin m => idx.val % r = b.val).card := by
            refine Finset.sum_congr rfl fun b _ => ?_
            have hnd : (colIdx b).Nodup := (List.nodup_finRange m).filter _
            rw [← List.toFinset_card_of_nodup hnd]
            congr 1; ext idx; simp [colIdx]
          have hsum_eq :
              ∑ b : Fin r, (Finset.univ.filter fun idx : Fin m => idx.val % r = b.val).card =
                m := by
            rw [← Finset.card_biUnion]
            · have : Finset.univ.biUnion (fun b : Fin r =>
                  Finset.univ.filter fun idx : Fin m => idx.val % r = b.val) = Finset.univ := by
                ext idx
                simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
                  iff_true]
                exact ⟨⟨idx.val % r, Nat.mod_lt idx.val hr_pos⟩, rfl⟩
              rw [this, Finset.card_univ, Fintype.card_fin]
            · intro a _ b _ hab
              rw [Function.onFun, Finset.disjoint_left]
              intro idx h1 h2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              exact hab (Fin.ext (h1.symm.trans h2))
          rw [hcard, hsum_eq]
    have hstage1 : Synthesis Monotone.interpretation s (Set.range rowFn ∪ Set.range colFn)
        (2 * m + 2 * r) := by
      have h1 := Synthesis.family rowFn _ hrow_syn
      have h2 := Synthesis.family colFn _ hcol_syn
      exact (h1.union h2).mono Set.Subset.rfl Set.Subset.rfl (by omega)
    let rowsList : List ((Fin n → Bool) → Bool) := (List.finRange r).map rowFn
    let colsList : List ((Fin n → Bool) → Bool) := (List.finRange r).map colFn
    set s1 := s ∪ (Set.range rowFn ∪ Set.range colFn)
    have hrows_t := monotone_seq_t1_t2 (s := s1) rowsList fun g hg => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hg
      exact Set.mem_union_right _ (Set.mem_union_left _ ⟨a, rfl⟩)
    have hcols_t := monotone_seq_t1_t2 (s := s1) colsList fun g hg => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp hg
      exact Set.mem_union_right _ (Set.mem_union_right _ ⟨b, rfl⟩)
    let r1 : (Fin n → Bool) → Bool := fun x => decide (1 ≤ rowsList.countP (· x))
    let r2 : (Fin n → Bool) → Bool := fun x => decide (2 ≤ rowsList.countP (· x))
    let c2 : (Fin n → Bool) → Bool := fun x => decide (2 ≤ colsList.countP (· x))
    have hstage2 :
        Synthesis Monotone.interpretation s1 {r1, fun x => r2 x || c2 x} (6 * r + 5) := by
      have hcomb := hrows_t.union hcols_t
      set s2' : Set ((Fin n → Bool) → Bool) :=
        s1 ∪ ({r1, r2} ∪ {fun x => decide (1 ≤ colsList.countP (· x)), c2})
      have hor : Synthesis Monotone.interpretation s2' {r1, fun x => r2 x || c2 x} 1 := by
        have hr1_m : Synthesis Monotone.interpretation s2' {r1} 0 :=
          Synthesis.of_mem (Set.mem_union_right _ (Set.mem_union_left _ (Set.mem_insert r1 _)))
        have hr2_m : Synthesis Monotone.interpretation s2' {r2} 0 :=
          Synthesis.of_mem (Set.mem_union_right _ (Set.mem_union_left _
            (Set.mem_insert_of_mem r1 (Set.mem_singleton r2))))
        have hc2_m : Synthesis Monotone.interpretation s2' {c2} 0 :=
          Synthesis.of_mem (Set.mem_union_right _ (Set.mem_union_right _
            (Set.mem_insert_of_mem _ (Set.mem_singleton c2))))
        exact (hr1_m.union (Synthesis.monotone_or hr2_m hc2_m)).mono Set.Subset.rfl
          (by
            intro g hg
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union] at hg ⊢
            tauto)
          (by omega)
      have htot := hcomb.trans hor
      refine htot.mono Set.Subset.rfl Set.Subset.rfl ?_
      simp [rowsList, colsList]; omega
    have hcount_eq : ∀ x : Fin n → Bool,
        fs.countP (· x) = (Finset.univ.filter fun idx : Fin m => fAt idx x = true).card := by
      intro x
      have hfs_eq : fs = (List.finRange m).map fAt := by
        apply List.ext_getElem
        · simp [m]
        · intro i h1 h2; simp [fAt]
      conv_lhs => rw [hfs_eq]
      rw [List.countP_map, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
      congr 1; ext idx; simp
    have hrow_count : ∀ x : Fin n → Bool,
        rowsList.countP (· x) = (Finset.univ.filter fun a : Fin r => rowFn a x = true).card := by
      intro x
      rw [List.countP_map, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((List.nodup_finRange r).filter _)]
      congr 1; ext a; simp
    have hcol_count : ∀ x : Fin n → Bool,
        colsList.countP (· x) = (Finset.univ.filter fun b : Fin r => colFn b x = true).card := by
      intro x
      rw [List.countP_map, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((List.nodup_finRange r).filter _)]
      congr 1; ext b; simp
    have hr1_eq : r1 = fun x => decide (1 ≤ fs.countP (· x)) := by
      funext x
      rw [Bool.eq_iff_iff]
      simp only [r1, decide_eq_true_eq, hcount_eq, hrow_count, Finset.one_le_card, Finset.Nonempty,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ha⟩
        simp only [rowFn, List.any_eq_true] at ha
        obtain ⟨idx, -, hidx⟩ := ha
        exact ⟨idx, hidx⟩
      · rintro ⟨idx, hidx⟩
        refine ⟨⟨idx.val / r, Nat.div_lt_of_lt_mul (lt_of_lt_of_le idx.isLt hmr)⟩, ?_⟩
        simp only [rowFn, List.any_eq_true]
        exact ⟨idx, List.mem_filter.mpr ⟨List.mem_finRange _, by simp⟩, hidx⟩
    have hr2c2_eq : (fun x => r2 x || c2 x) = fun x => decide (2 ≤ fs.countP (· x)) := by
      funext x
      rw [Bool.eq_iff_iff]
      simp only [r2, c2, Bool.or_eq_true, decide_eq_true_eq, hcount_eq, hrow_count, hcol_count]
      have hcard2 : ∀ {α : Type} (S : Finset α),
          2 ≤ S.card ↔ ∃ a ∈ S, ∃ b ∈ S, a ≠ b := fun S => by
        rw [show (2 ≤ S.card) ↔ 1 < S.card from by omega, Finset.one_lt_card_iff]
        exact ⟨fun ⟨a, b, ha, hb, h⟩ => ⟨a, ha, b, hb, h⟩,
          fun ⟨a, ha, b, hb, h⟩ => ⟨a, b, ha, hb, h⟩⟩
      simp only [hcard2]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨a₁, ha₁, a₂, ha₂, hne⟩ | ⟨b₁, hb₁, b₂, hb₂, hne⟩)
        · simp only [rowFn, List.any_eq_true, rowIdx, List.mem_filter, List.mem_finRange,
            decide_eq_true_eq, true_and] at ha₁ ha₂
          obtain ⟨i₁, hi₁, h1⟩ := ha₁
          obtain ⟨i₂, hi₂, h2⟩ := ha₂
          exact ⟨i₁, h1, i₂, h2, fun heq => hne (Fin.ext (hi₁.symm.trans (heq ▸ hi₂)))⟩
        · simp only [colFn, List.any_eq_true, colIdx, List.mem_filter, List.mem_finRange,
            decide_eq_true_eq, true_and] at hb₁ hb₂
          obtain ⟨i₁, hi₁, h1⟩ := hb₁
          obtain ⟨i₂, hi₂, h2⟩ := hb₂
          exact ⟨i₁, h1, i₂, h2, fun heq => hne (Fin.ext (hi₁.symm.trans (heq ▸ hi₂)))⟩
      · rintro ⟨i₁, h1, i₂, h2, hne⟩
        by_cases hdiv : i₁.val / r = i₂.val / r
        · right
          have hmod : i₁.val % r ≠ i₂.val % r := by
            intro hm
            have e1 := Nat.div_add_mod i₁.val r
            have e2 := Nat.div_add_mod i₂.val r
            exact hne (Fin.ext (by nlinarith))
          refine ⟨⟨i₁.val % r, Nat.mod_lt _ hr_pos⟩, ?_,
            ⟨i₂.val % r, Nat.mod_lt _ hr_pos⟩, ?_, fun heq => hmod (congrArg Fin.val heq)⟩
          · simp only [colFn, List.any_eq_true, colIdx, List.mem_filter, List.mem_finRange,
              decide_eq_true_eq, true_and]
            exact ⟨i₁, rfl, h1⟩
          · simp only [colFn, List.any_eq_true, colIdx, List.mem_filter, List.mem_finRange,
              decide_eq_true_eq, true_and]
            exact ⟨i₂, rfl, h2⟩
        · left
          refine ⟨⟨i₁.val / r, Nat.div_lt_of_lt_mul (lt_of_lt_of_le i₁.isLt hmr)⟩, ?_,
            ⟨i₂.val / r, Nat.div_lt_of_lt_mul (lt_of_lt_of_le i₂.isLt hmr)⟩, ?_,
            fun heq => hdiv (congrArg Fin.val heq)⟩
          · simp only [rowFn, List.any_eq_true, rowIdx, List.mem_filter, List.mem_finRange,
              decide_eq_true_eq, true_and]
            exact ⟨i₁, rfl, h1⟩
          · simp only [rowFn, List.any_eq_true, rowIdx, List.mem_filter, List.mem_finRange,
              decide_eq_true_eq, true_and]
            exact ⟨i₂, rfl, h2⟩
    have hfin := hstage1.trans hstage2
    rw [hr1_eq, hr2c2_eq] at hfin
    exact hfin.mono Set.Subset.rfl Set.Subset.rfl (by omega)

private theorem sum_filter_prod_card {p q : ℕ} (S : Finset (Fin p × Fin q)) :
    ∑ k : Fin p, ((List.finRange q).filter fun j => decide ((k, j) ∈ S)).length = S.card := by
  have hk : ∀ k : Fin p, ((List.finRange q).filter fun j => decide ((k, j) ∈ S)).length =
      (Finset.univ.filter fun j : Fin q => (k, j) ∈ S).card := by
    intro k
    have hnd : ((List.finRange q).filter fun j => decide ((k, j) ∈ S)).Nodup :=
      (List.nodup_finRange q).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext j; simp
  calc
    ∑ k : Fin p, ((List.finRange q).filter fun j => decide ((k, j) ∈ S)).length
        = ∑ k : Fin p, (Finset.univ.filter fun j : Fin q => (k, j) ∈ S).card :=
          Finset.sum_congr rfl fun k _ => hk k
    _ = ∑ k : Fin p, ∑ j : Fin q, if (k, j) ∈ S then 1 else 0 :=
          Finset.sum_congr rfl fun k _ => by rw [Finset.sum_boole, Nat.cast_id]
    _ = ∑ u : Fin p × Fin q, if u ∈ S then 1 else 0 :=
          (Fintype.sum_prod_type (f := fun u : Fin p × Fin q => if u ∈ S then 1 else 0)).symm
    _ = S.card := by simp

private theorem exists_multipartite_circuit_params {n : ℕ} (hn1 : 1 ≤ n) :
    ∃ p q : ℕ,
      n ≤ Fintype.card (MultipartiteEdge p q) ∧
      2 * (n : ℝ) + (p : ℝ) * (q : ℝ) +
          10 * ((p : ℝ) * (Nat.ceil (Real.sqrt q) : ℝ)) + 16 * (p : ℝ) + 5 ≤
        2 * (n : ℝ) + Real.sqrt (2 * n) + 200 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  obtain ⟨hx1, hx2, hx3, h13_23⟩ := rpow_sixth_bounds hn1
  set x : ℝ := (n : ℝ) ^ ((1 : ℝ) / 6)
  set y : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
  let p : ℕ := Nat.ceil x + 1
  let q : ℕ := Nat.ceil (Real.sqrt 2 * y)
  have hp_ge : x + 1 ≤ (p : ℝ) := by push_cast [p]; linarith [Nat.le_ceil x]
  have hp_le : (p : ℝ) ≤ x + 2 := by
    push_cast [p]; linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ x by linarith)]
  have hq_ge : Real.sqrt 2 * y ≤ (q : ℝ) := Nat.le_ceil _
  have hq_le : (q : ℝ) ≤ Real.sqrt 2 * y + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have h2n_eq : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * (x * y) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← hx3, ← hx2]; ring
  have hedge_card : n ≤ Fintype.card (MultipartiteEdge p q) := by
    rw [card_multipartiteEdge]
    have hdiv : 2 ∣ p * (p - 1) := Nat.even_mul_pred_self p |>.two_dvd
    have hreal : 2 * (n : ℝ) ≤ (p * (p - 1) : ℕ) * (q * q : ℕ) := by
      have hp1 : x ≤ ((p - 1 : ℕ) : ℝ) := by
        have : p - 1 = Nat.ceil x := by simp [p]
        rw [this]; exact Nat.le_ceil x
      have hpp : y ≤ (p : ℝ) * ((p - 1 : ℕ) : ℝ) := by
        rw [← hx2]; exact mul_le_mul (by linarith) hp1 (by linarith) (by linarith)
      have hqq : 2 * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (q : ℝ) * (q : ℝ) := by
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hy2 : y * y = (n : ℝ) ^ ((2 : ℝ) / 3) := by
          rw [← Real.rpow_add (by positivity : (0 : ℝ) < n)]; norm_num
        calc
          2 * (n : ℝ) ^ ((2 : ℝ) / 3) = (Real.sqrt 2 * y) * (Real.sqrt 2 * y) := by
            rw [← hy2]; nlinarith [hsq2]
          _ ≤ (q : ℝ) * (q : ℝ) := mul_le_mul hq_ge hq_ge (by positivity) (by positivity)
      have hprod : 2 * (n : ℝ) ≤ ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) * ((q : ℝ) * (q : ℝ)) := by
        calc
          2 * (n : ℝ) = y * (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) := by linarith [h13_23]
          _ ≤ ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) * ((q : ℝ) * (q : ℝ)) :=
            mul_le_mul hpp hqq (by positivity) (by positivity)
      simpa [Nat.cast_mul] using hprod
    have hnat : 2 * n ≤ p * (p - 1) * (q * q) := by exact_mod_cast hreal
    obtain ⟨t, ht⟩ := hdiv
    rw [ht] at hnat ⊢
    have : 2 * t / 2 = t := Nat.mul_div_right t (by norm_num)
    rw [this]; nlinarith
  refine ⟨p, q, hedge_card, ?_⟩
  have hsq2_le : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hy_ge1 : 1 ≤ y := by rw [← hx2]; nlinarith only [hx1]
  have hx_le_y : x ≤ y := by rw [← hx2]; nlinarith only [hx1]
  have hq_le_3y : (q : ℝ) ≤ 3 * y := by nlinarith only [hq_le, hsq2_le, hy_ge1]
  have hsqq_le : Real.sqrt q ≤ 2 * x := by
    rw [Real.sqrt_le_left (by linarith only [hx1])]
    nlinarith only [hq_le_3y, hx2, hx1]
  have hceil_sqq : (Nat.ceil (Real.sqrt q) : ℝ) ≤ 3 * x := by
    have hlt := Nat.ceil_lt_add_one (Real.sqrt_nonneg (q : ℝ))
    linarith only [hlt, hsqq_le, hx1]
  have hp_le_3x : (p : ℝ) ≤ 3 * x := by linarith only [hp_le, hx1]
  have hp_le_3y : (p : ℝ) ≤ 3 * y := by linarith only [hp_le_3x, hx_le_y]
  have hpq_le : (p : ℝ) * (q : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) + 7 * y := by
    rw [h2n_eq]
    have h1 : (p : ℝ) * (q : ℝ) ≤ (x + 2) * (Real.sqrt 2 * y + 1) :=
      mul_le_mul hp_le hq_le (by positivity) (by linarith only [hx1])
    nlinarith only [h1, hsq2_le, hx_le_y, hy_ge1, hx1]
  have hpceil : (p : ℝ) * (Nat.ceil (Real.sqrt q) : ℝ) ≤ 9 * y := by
    have h1 : (p : ℝ) * (Nat.ceil (Real.sqrt q) : ℝ) ≤ (3 * x) * (3 * x) :=
      mul_le_mul hp_le_3x hceil_sqq (by positivity) (by linarith only [hx1])
    nlinarith only [h1, hx2]
  linarith only [hpq_le, hpceil, hp_le_3y, hy_ge1]

private def mpInc {n p q : ℕ} (edgeOf : Fin n → MultipartiteEdge p q)
    (u : Fin p × Fin q) : List (Fin n) :=
  (List.finRange n).filter fun i => decide ((edgeOf i).fst = u ∨ (edgeOf i).snd = u)

private def mpActive {n p q : ℕ} (edgeOf : Fin n → MultipartiteEdge p q) :
    Finset (Fin p × Fin q) :=
  Finset.univ.filter fun u => mpInc edgeOf u ≠ []

private def mpYFn {n p q : ℕ} (edgeOf : Fin n → MultipartiteEdge p q)
    (u : Fin p × Fin q) : (Fin n → Bool) → Bool :=
  fun x => (mpInc edgeOf u).any (fun i => x i)

private def mpActivePart {n p q : ℕ} (edgeOf : Fin n → MultipartiteEdge p q)
    (k : Fin p) : List (Fin q) :=
  (List.finRange q).filter fun j => decide ((k, j) ∈ mpActive edgeOf)

private def mpPartFns {n p q : ℕ} (edgeOf : Fin n → MultipartiteEdge p q)
    (k : Fin p) : List ((Fin n → Bool) → Bool) :=
  (mpActivePart edgeOf k).map fun j => mpYFn edgeOf (k, j)

private def mpZFn {n p q : ℕ} (edgeOf : Fin n → MultipartiteEdge p q)
    (k : Fin p) : (Fin n → Bool) → Bool :=
  fun x => decide (1 ≤ (mpPartFns edgeOf k).countP (· x))

private def mpWFn {n p q : ℕ} (edgeOf : Fin n → MultipartiteEdge p q)
    (k : Fin p) : (Fin n → Bool) → Bool :=
  fun x => decide (2 ≤ (mpPartFns edgeOf k).countP (· x))

private def mpOutFn {n p q : ℕ} (edgeOf : Fin n → MultipartiteEdge p q) :
    (Fin n → Bool) → Bool :=
  fun x => ((List.finRange p).map (mpWFn edgeOf)).any (· x) ||
    decide (3 ≤ ((List.finRange p).map (mpZFn edgeOf)).countP (· x))

private theorem mpOutFn_eq_threshold2 {n p q : ℕ}
    (edgeOf : Fin n → MultipartiteEdge p q) (hedgeOf_inj : Function.Injective edgeOf) :
    mpOutFn edgeOf = threshold2 n := by
  funext xv
  rw [Bool.eq_iff_iff, threshold2_eq_true_iff]
  have hy_iff : ∀ u : Fin p × Fin q,
      mpYFn edgeOf u xv = true ↔
        ∃ i : Fin n, xv i = true ∧ ((edgeOf i).fst = u ∨ (edgeOf i).snd = u) := by
    intro u
    simp only [mpYFn, List.any_eq_true, mpInc, List.mem_filter, List.mem_finRange,
      decide_eq_true_eq, true_and]
    exact ⟨fun ⟨i, h1, h2⟩ => ⟨i, h2, h1⟩, fun ⟨i, h1, h2⟩ => ⟨i, h2, h1⟩⟩
  have hpart_count : ∀ k : Fin p,
      (mpPartFns edgeOf k).countP (· xv) =
        (Finset.univ.filter fun j : Fin q => mpYFn edgeOf (k, j) xv = true).card := by
    intro k
    rw [mpPartFns, mpActivePart, List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (((List.nodup_finRange q).filter _).filter _)]
    congr 1; ext j
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange,
      decide_eq_true_eq, true_and, Finset.mem_filter, Finset.mem_univ, Function.comp_apply]
    constructor
    · exact And.right
    · intro hy
      refine ⟨?_, hy⟩
      simp only [mpActive, Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨i, -, hi⟩ := (hy_iff (k, j)).mp hy
      exact List.ne_nil_of_mem
        (List.mem_filter.mpr ⟨List.mem_finRange i, by simpa using hi⟩)
  have hz_count :
      ((List.finRange p).map (mpZFn edgeOf)).countP (· xv) =
        (Finset.univ.filter fun k : Fin p => mpZFn edgeOf k xv = true).card := by
    rw [List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange p).filter _)]
    congr 1; ext k; simp
  have hz_iff : ∀ k : Fin p, mpZFn edgeOf k xv = true ↔
      ∃ j : Fin q, ∃ i : Fin n,
        xv i = true ∧ ((edgeOf i).fst = (k, j) ∨ (edgeOf i).snd = (k, j)) := by
    intro k
    simp only [mpZFn, decide_eq_true_eq, hpart_count, Finset.one_le_card, Finset.Nonempty,
      Finset.mem_filter, Finset.mem_univ, true_and, hy_iff]
  simp only [mpOutFn, Bool.or_eq_true, List.any_eq_true, List.mem_map, List.mem_finRange,
    true_and, exists_exists_eq_and, decide_eq_true_eq]
  constructor
  · rintro (⟨k, hk⟩ | h3)
    · simp only [mpWFn, decide_eq_true_eq, hpart_count] at hk
      have hlt : 1 < (Finset.univ.filter fun j : Fin q => mpYFn edgeOf (k, j) xv = true).card := by
        omega
      obtain ⟨j₁, j₂, hj₁, hj₂, hjne⟩ := Finset.one_lt_card_iff.mp hlt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      obtain ⟨i₁, hi₁, hu₁⟩ := (hy_iff (k, j₁)).mp hj₁
      obtain ⟨i₂, hi₂, hu₂⟩ := (hy_iff (k, j₂)).mp hj₂
      refine ⟨i₁, i₂, ?_, hi₁, hi₂⟩
      intro heq; subst heq
      rcases hu₁ with hu₁ | hu₁ <;> rcases hu₂ with hu₂ | hu₂
      · exact hjne (congrArg Prod.snd (hu₁.symm.trans hu₂))
      · have h := (edgeOf i₁).part_lt; rw [hu₁, hu₂] at h; exact lt_irrefl _ h
      · have h := (edgeOf i₁).part_lt; rw [hu₁, hu₂] at h; exact lt_irrefl _ h
      · exact hjne (congrArg Prod.snd (hu₁.symm.trans hu₂))
    · rw [hz_count] at h3
      have hlt : 2 < (Finset.univ.filter fun k : Fin p => mpZFn edgeOf k xv = true).card := by omega
      obtain ⟨k₁, hk₁, k₂, hk₂, k₃, hk₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hlt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂ hk₃
      obtain ⟨j₁, i₁, hi₁, hu₁⟩ := (hz_iff k₁).mp hk₁
      obtain ⟨j₂, i₂, hi₂, hu₂⟩ := (hz_iff k₂).mp hk₂
      obtain ⟨j₃, i₃, hi₃, hu₃⟩ := (hz_iff k₃).mp hk₃
      by_cases h12i : i₁ = i₂
      · subst h12i
        by_cases h13i : i₁ = i₃
        · subst h13i
          exfalso
          rcases hu₁ with hu₁ | hu₁ <;> rcases hu₂ with hu₂ | hu₂ <;> rcases hu₃ with hu₃ | hu₃
          · exact h12 (congrArg Prod.fst (hu₁.symm.trans hu₂))
          · exact h12 (congrArg Prod.fst (hu₁.symm.trans hu₂))
          · exact h13 (congrArg Prod.fst (hu₁.symm.trans hu₃))
          · exact h23 (congrArg Prod.fst (hu₂.symm.trans hu₃))
          · exact h23 (congrArg Prod.fst (hu₂.symm.trans hu₃))
          · exact h13 (congrArg Prod.fst (hu₁.symm.trans hu₃))
          · exact h12 (congrArg Prod.fst (hu₁.symm.trans hu₂))
          · exact h12 (congrArg Prod.fst (hu₁.symm.trans hu₂))
        · exact ⟨i₁, i₃, h13i, hi₁, hi₃⟩
      · exact ⟨i₁, i₂, h12i, hi₁, hi₂⟩
  · rintro ⟨a, b, hab, ha, hb⟩
    set u1 := (edgeOf a).fst
    set u2 := (edgeOf a).snd
    set w1 := (edgeOf b).fst
    set w2 := (edgeOf b).snd
    have hya1 : mpYFn edgeOf u1 xv = true := (hy_iff u1).mpr ⟨a, ha, Or.inl rfl⟩
    have hya2 : mpYFn edgeOf u2 xv = true := (hy_iff u2).mpr ⟨a, ha, Or.inr rfl⟩
    have hyb1 : mpYFn edgeOf w1 xv = true := (hy_iff w1).mpr ⟨b, hb, Or.inl rfl⟩
    have hyb2 : mpYFn edgeOf w2 xv = true := (hy_iff w2).mpr ⟨b, hb, Or.inr rfl⟩
    have hza1 : mpZFn edgeOf u1.1 xv = true := (hz_iff u1.1).mpr ⟨u1.2, a, ha, Or.inl rfl⟩
    have hza2 : mpZFn edgeOf u2.1 xv = true := (hz_iff u2.1).mpr ⟨u2.2, a, ha, Or.inr rfl⟩
    have hzb1 : mpZFn edgeOf w1.1 xv = true := (hz_iff w1.1).mpr ⟨w1.2, b, hb, Or.inl rfl⟩
    have hzb2 : mpZFn edgeOf w2.1 xv = true := (hz_iff w2.1).mpr ⟨w2.2, b, hb, Or.inr rfl⟩
    have hu12_ne : u1.1 ≠ u2.1 := ne_of_lt (edgeOf a).part_lt
    by_cases h3parts : w1.1 ≠ u1.1 ∧ w1.1 ≠ u2.1
    · right
      rw [hz_count]
      have hsub : ({u1.1, u2.1, w1.1} : Finset (Fin p)) ⊆
          Finset.univ.filter fun k : Fin p => mpZFn edgeOf k xv = true := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hk with rfl | rfl | rfl <;> assumption
      have hcard3 : ({u1.1, u2.1, w1.1} : Finset (Fin p)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair]
        · exact Ne.symm h3parts.2
        · simp [hu12_ne, Ne.symm h3parts.1]
      exact hcard3 ▸ Finset.card_le_card hsub
    · by_cases h3parts2 : w2.1 ≠ u1.1 ∧ w2.1 ≠ u2.1
      · right
        rw [hz_count]
        have hsub : ({u1.1, u2.1, w2.1} : Finset (Fin p)) ⊆
            Finset.univ.filter fun k : Fin p => mpZFn edgeOf k xv = true := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hk with rfl | rfl | rfl <;> assumption
        have hcard3 : ({u1.1, u2.1, w2.1} : Finset (Fin p)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair]
          · exact Ne.symm h3parts2.2
          · simp [hu12_ne, Ne.symm h3parts2.1]
        exact hcard3 ▸ Finset.card_le_card hsub
      · have hw1_in : w1.1 = u1.1 ∨ w1.1 = u2.1 :=
          Classical.or_iff_not_imp_left.mpr fun h1 => not_not.mp fun h2 => h3parts ⟨h1, h2⟩
        have hw2_in : w2.1 = u1.1 ∨ w2.1 = u2.1 :=
          Classical.or_iff_not_imp_left.mpr fun h1 => not_not.mp fun h2 => h3parts2 ⟨h1, h2⟩
        have hu12 : u1.1 < u2.1 := (edgeOf a).part_lt
        have hw12 : w1.1 < w2.1 := (edgeOf b).part_lt
        have hp1 : w1.1 = u1.1 := by
          rcases hw1_in with h1 | h1 <;> rcases hw2_in with h2 | h2
          · exact h1
          · exact h1
          · exfalso; rw [h1, h2] at hw12; exact lt_asymm hu12 hw12
          · exfalso; rw [h1, h2] at hw12; exact lt_irrefl _ hw12
        have hp2 : w2.1 = u2.1 := by
          rcases hw2_in with h2 | h2
          · exfalso; rw [hp1, h2] at hw12; exact lt_irrefl _ hw12
          · exact h2
        left
        by_cases hj1 : w1.2 ≠ u1.2
        · refine ⟨u1.1, ?_⟩
          simp only [mpWFn, decide_eq_true_eq, hpart_count]
          have hsub : ({u1.2, w1.2} : Finset (Fin q)) ⊆
              Finset.univ.filter fun j : Fin q => mpYFn edgeOf (u1.1, j) xv = true := by
            intro j hj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hj with rfl | rfl
            · exact hya1
            · exact hp1 ▸ hyb1
          exact (Finset.card_pair (Ne.symm hj1)) ▸ Finset.card_le_card hsub
        · have hj2 : w2.2 ≠ u2.2 := by
            intro heq2
            have huw1 : w1 = u1 := Prod.ext hp1 (not_not.mp hj1)
            have huw2 : w2 = u2 := Prod.ext hp2 heq2
            exact hab (hedgeOf_inj (MultipartiteEdge.ext huw1.symm huw2.symm))
          refine ⟨u2.1, ?_⟩
          simp only [mpWFn, decide_eq_true_eq, hpart_count]
          have hsub : ({u2.2, w2.2} : Finset (Fin q)) ⊆
              Finset.univ.filter fun j : Fin q => mpYFn edgeOf (u2.1, j) xv = true := by
            intro j hj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hj with rfl | rfl
            · exact hya2
            · exact hp2 ▸ hyb2
          exact (Finset.card_pair (Ne.symm hj2)) ▸ Finset.card_le_card hsub

private theorem synthesize_threshold2_multipartite {n p q : ℕ}
    (edgeOf : Fin n → MultipartiteEdge p q) (hedgeOf_inj : Function.Injective edgeOf) :
    ∃ c : Circuit Monotone.signature n 1,
      c.Computes Monotone.interpretation (single (threshold2 n)) ∧
      c.size ≤ 2 * n + p * q + 10 * p * Nat.ceil (Real.sqrt q) + 16 * p + 5 := by
  have hdeg_sum : ∑ u ∈ mpActive edgeOf, (mpInc edgeOf u).length = 2 * n := by
    have hcard_u : ∀ u : Fin p × Fin q, (mpInc edgeOf u).length =
        (Finset.univ.filter fun i : Fin n => (edgeOf i).fst = u ∨ (edgeOf i).snd = u).card := by
      intro u
      have hnd : (mpInc edgeOf u).Nodup := (List.nodup_finRange n).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1; ext i; simp [mpInc]
    have hall : ∑ u ∈ mpActive edgeOf, (mpInc edgeOf u).length =
        ∑ u : Fin p × Fin q, (mpInc edgeOf u).length := by
      refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
      simp only [mpActive, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu
      simp [hu]
    rw [hall]
    calc
      ∑ u : Fin p × Fin q, (mpInc edgeOf u).length
          = ∑ u : Fin p × Fin q,
              ∑ i : Fin n, if (edgeOf i).fst = u ∨ (edgeOf i).snd = u then 1 else 0 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [hcard_u u, Finset.sum_boole, Nat.cast_id]
      _ = ∑ i : Fin n,
            ∑ u : Fin p × Fin q, if (edgeOf i).fst = u ∨ (edgeOf i).snd = u then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ i : Fin n, 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_boole, Nat.cast_id]
            have hset : (Finset.univ.filter fun u : Fin p × Fin q =>
                (edgeOf i).fst = u ∨ (edgeOf i).snd = u) = {(edgeOf i).fst, (edgeOf i).snd} := by
              ext u; simp [eq_comm]
            rw [hset, Finset.card_pair (multipartiteEdge_endpoints_ne (edgeOf i))]
      _ = 2 * n := by simp [mul_comm]
  have hactive_le : (mpActive edgeOf).card ≤ 2 * n := by
    calc
      (mpActive edgeOf).card = ∑ _u ∈ mpActive edgeOf, 1 := by simp
      _ ≤ ∑ u ∈ mpActive edgeOf, (mpInc edgeOf u).length := by
        refine Finset.sum_le_sum fun u hu => ?_
        simp only [mpActive, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact Nat.one_le_iff_ne_zero.mpr (List.length_pos_of_ne_nil hu |>.ne')
      _ = 2 * n := hdeg_sum
  have hstage1 : Synthesis Monotone.interpretation (inputs n)
      (⋃ u ∈ mpActive edgeOf, {mpYFn edgeOf u}) (2 * n - (mpActive edgeOf).card) := by
    have hsyn : ∀ u ∈ mpActive edgeOf, Synthesis Monotone.interpretation (inputs n) {mpYFn edgeOf u}
        ((mpInc edgeOf u).length - 1) := by
      intro u hu
      simp only [mpActive, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have h := monotone_orList (s := inputs n) ((mpInc edgeOf u).map fun i x => x i)
        (fun g hg => by obtain ⟨i, -, rfl⟩ := List.mem_map.mp hg; exact ⟨i, rfl⟩)
        (by simpa using hu)
      have heq : (fun x => ((mpInc edgeOf u).map fun i (x : Fin n → Bool) => x i).any (· x)) =
          mpYFn edgeOf u := by
        funext x; simp [mpYFn, List.any_map]; rfl
      rw [heq] at h
      simpa using h
    have hbi := Synthesis.biUnion (mpActive edgeOf) (fun u => {mpYFn edgeOf u})
      (fun u => (mpInc edgeOf u).length - 1) hsyn
    have hsum_sub :
        ∑ u ∈ mpActive edgeOf, ((mpInc edgeOf u).length - 1) = 2 * n - (mpActive edgeOf).card := by
      have hpos : ∀ u ∈ mpActive edgeOf, 1 ≤ (mpInc edgeOf u).length := fun u hu => by
        simp only [mpActive, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact Nat.one_le_iff_ne_zero.mpr (List.length_pos_of_ne_nil hu |>.ne')
      have hadd : (∑ u ∈ mpActive edgeOf, ((mpInc edgeOf u).length - 1)) +
          (mpActive edgeOf).card = 2 * n := by
        calc
          (∑ u ∈ mpActive edgeOf, ((mpInc edgeOf u).length - 1)) + (mpActive edgeOf).card
              = ∑ u ∈ mpActive edgeOf, (((mpInc edgeOf u).length - 1) + 1) := by
                rw [Finset.sum_add_distrib]; simp
          _ = ∑ u ∈ mpActive edgeOf, (mpInc edgeOf u).length :=
                Finset.sum_congr rfl fun u hu => Nat.sub_add_cancel (hpos u hu)
          _ = 2 * n := hdeg_sum
      omega
    rwa [hsum_sub] at hbi
  set s1 := inputs n ∪ ⋃ u ∈ mpActive edgeOf, {mpYFn edgeOf u}
  have hpart_len_le : ∀ k : Fin p, (mpPartFns edgeOf k).length ≤ q := fun k => by
    simp only [mpPartFns, mpActivePart, List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  have hpart_sum : ∑ k : Fin p, (mpPartFns edgeOf k).length = (mpActive edgeOf).card := by
    simpa [mpPartFns, mpActivePart] using sum_filter_prod_card (mpActive edgeOf)
  have hstage2 : Synthesis Monotone.interpretation s1
      (⋃ k : Fin p, {mpZFn edgeOf k, mpWFn edgeOf k})
      (2 * (mpActive edgeOf).card + 10 * p * Nat.ceil (Real.sqrt q) + 10 * p) := by
    have hsyn : ∀ k : Fin p, Synthesis Monotone.interpretation s1 {mpZFn edgeOf k, mpWFn edgeOf k}
        (2 * (mpPartFns edgeOf k).length + 10 * Nat.ceil (Real.sqrt q) + 10) := by
      intro k
      have h := monotone_S2_grid (s := s1) (mpPartFns edgeOf k) fun g hg => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
        have hmem : (k, j) ∈ mpActive edgeOf := by
          simp only [mpActivePart, List.mem_filter, decide_eq_true_eq] at hj
          exact hj.2
        exact Set.mem_union_right _ (Set.mem_biUnion hmem rfl)
      have hceil_le :
          Nat.ceil (Real.sqrt (mpPartFns edgeOf k).length) ≤ Nat.ceil (Real.sqrt q) :=
        Nat.ceil_mono (Real.sqrt_le_sqrt (by exact_mod_cast hpart_len_le k))
      exact h.mono Set.Subset.rfl Set.Subset.rfl (by omega)
    have hbi := Synthesis.iUnion (fun k : Fin p => {mpZFn edgeOf k, mpWFn edgeOf k}) _ hsyn
    have hsum_eq :
        (∑ k : Fin p, (2 * (mpPartFns edgeOf k).length + 10 * Nat.ceil (Real.sqrt q) + 10)) =
          2 * (mpActive edgeOf).card + 10 * p * Nat.ceil (Real.sqrt q) + 10 * p := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hpart_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    rwa [hsum_eq] at hbi
  set s2 := inputs n ∪ ⋃ k : Fin p, {mpZFn edgeOf k, mpWFn edgeOf k}
  let wList : List ((Fin n → Bool) → Bool) := (List.finRange p).map (mpWFn edgeOf)
  let zList : List ((Fin n → Bool) → Bool) := (List.finRange p).map (mpZFn edgeOf)
  have hstage3 : Synthesis Monotone.interpretation s2 {mpOutFn edgeOf} (6 * p + 5) := by
    have hw := monotone_orList_any (s := s2) wList fun g hg => by
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hg
      exact Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨k, by simp⟩)
    have hz := monotone_seq_t3 (s := s2) zList fun g hg => by
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hg
      exact Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨k, by simp⟩)
    have hor := Synthesis.monotone_or hw hz
    refine hor.mono Set.Subset.rfl Set.Subset.rfl ?_
    have hwl : (if wList = [] then 1 else wList.length - 1) ≤ p + 1 := by
      split_ifs
      · omega
      · simp only [wList, List.length_map, List.length_finRange]; omega
    have hzl : zList.length = p := by simp [zList]
    omega
  have hfull := (hstage1.trans hstage2).trans hstage3
  rw [mpOutFn_eq_threshold2 edgeOf hedgeOf_inj] at hfull
  obtain ⟨c, hc_comp, hc_size⟩ := hfull.exists_circuit
  have hactive_pq : (mpActive edgeOf).card ≤ p * q := by
    calc
      (mpActive edgeOf).card ≤ (Finset.univ : Finset (Fin p × Fin q)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = p * q := by simp
  exact ⟨c, hc_comp, by omega⟩

/-- There exists a constant `C > 0` such that for every `n ≥ 1`, there is a monotone Boolean
circuit computing `threshold2 n` with at most `2n + √(2n) + C · n^{1/3}` gates. -/
theorem exists_monotone_threshold2_circuit :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ c : Circuit Monotone.signature n 1,
        c.Computes Monotone.interpretation (single (threshold2 n)) ∧
        (c.size : ℝ) ≤ 2 * (n : ℝ) + Real.sqrt (2 * n) + C * (n : ℝ) ^ ((1 : ℝ) / 3) := by
  refine ⟨200, by norm_num, fun n hn1 => ?_⟩
  obtain ⟨p, q, hedge_card, hbound⟩ := exists_multipartite_circuit_params hn1
  let edgeOf : Fin n → MultipartiteEdge p q :=
    fun i => (Fintype.equivFin (MultipartiteEdge p q)).symm (Fin.castLE hedge_card i)
  have hedgeOf_inj : Function.Injective edgeOf := by
    intro a b h
    have h1 := (Fintype.equivFin (MultipartiteEdge p q)).symm.injective h
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  obtain ⟨c, hc_comp, hc_size⟩ := synthesize_threshold2_multipartite edgeOf hedgeOf_inj
  refine ⟨c, hc_comp, ?_⟩
  have htotR : (c.size : ℝ) ≤
      2 * (n : ℝ) + (p : ℝ) * (q : ℝ) + 10 * ((p : ℝ) * (Nat.ceil (Real.sqrt q) : ℝ)) +
        16 * (p : ℝ) + 5 := by
    have : (c.size : ℝ) ≤
        ((2 * n + p * q + 10 * p * Nat.ceil (Real.sqrt q) + 16 * p + 5 : ℕ) : ℝ) := by
      exact_mod_cast hc_size
    push_cast at this
    linarith only [this]
  exact htotR.trans hbound

end CslibFrontier.Computability.Circuit.Monotone
