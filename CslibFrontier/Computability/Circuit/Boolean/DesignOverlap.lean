/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Boolean.Complexity
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson
import CslibFrontier.Computability.Circuit.Boolean.Formula
import CslibFrontier.Computability.Circuit.Boolean.Lookup
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Multi-Output Bitstring Circuit Combinators and Design-Overlap Lookup Bounds

This module provides reusable De Morgan Boolean circuit size bounds for multi-output bitstring
constructions, prefix-free framing and pairing encodings, `P/poly` composition, and combinatorial
design-overlap lookup tables.

## Main results

* `complexity_const_le`, `complexity_ite_const_le`, `complexity_all_list_le`: elementary constant,
  constant-output conditional, and finite list-conjunction gate-count bounds.
* `complexity_finAppend_le`, `complexity_flatten_fixed_le`, `complexity_cast_out`: horizontal
  concatenation and fixed-width flattening combinators for multi-output Boolean circuits.
* `complexity_const_bits_le`, `complexity_frame_bits_le`, `complexity_encPair_bits_le`: circuit
  size bounds for constant bitstrings, prefix-free framing (`frame`), and bitstring pairing.
* `complexity_design_overlap_le`: any `R`-bit function of a Nisan--Wigderson design restriction
  `D.restrict x (D.extend xLast y a)` at `x ≠ xLast` has De Morgan circuit complexity at most
  `2 ^ n * (2 * n + 1) + R * (2 ^ n + 1) + 2`.
* `complexity_mem_PPoly_comp_bits_le`: composing a `SIZE`-bounded language slice with a fixed-width
  multi-output circuit adds their gate complexities.
-/

public section

namespace CslibFrontier.Computability.Circuit.Boolean

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Crypto.PRG.NisanWigderson
open Turing.MultiTapeTM

/-- A constant Boolean function on `N` inputs has De Morgan complexity at most `1`. -/
theorem complexity_const_le (N : ℕ) (b : Bool) :
    complexity interpretation (single (fun _ : Fin N → Bool => b)) ≤ 1 := by
  have hc : ((Formula.const b : Formula Boolean.signature N).toCircuit).Computes
      interpretation (single fun _ : Fin N → Bool => b) := by
    intro x; funext i; fin_cases i; simp [Formula.const, interpretation]
  exact (complexity_le_of_computes _ hc).trans (by simp [Formula.const])

/-- Selecting between two fixed constant bits `b₁, b₀` based on a Boolean predicate `p` costs at
most `complexity p + 1` De Morgan gates. -/
theorem complexity_ite_const_le {N : ℕ} (p : BooleanFunction N) (b₁ b₀ : Bool) :
    complexity interpretation (single fun y => if p y then b₁ else b₀) ≤
      complexity interpretation (single p) + 1 := by
  cases b₁ <;> cases b₀
  · have h : (fun y => if p y then false else false) = fun _ => false := by
      funext y; cases p y <;> rfl
    rw [h]; exact (complexity_const_le N false).trans (Nat.le_add_left 1 _)
  · have h : (fun y => if p y then false else true) = fun y => !p y := by
      funext y; cases p y <;> rfl
    rw [h]; exact complexity_not_le p
  · have h : (fun y => if p y then true else false) = p := by
      funext y; cases p y <;> rfl
    rw [h]; exact Nat.le_succ _
  · have h : (fun y => if p y then true else true) = fun _ => true := by
      funext y; cases p y <;> rfl
    rw [h]; exact (complexity_const_le N true).trans (Nat.le_add_left 1 _)

/-- Conjoining a list of `k` Boolean predicates of complexity `≤ B` costs `≤ k * (B + 1) + 1`. -/
theorem complexity_all_list_le {N : ℕ} (fs : List (BooleanFunction N)) (B : ℕ)
    (hfs : ∀ f ∈ fs, complexity interpretation (single f) ≤ B) :
    complexity interpretation (single fun y => fs.all fun f => f y) ≤
      fs.length * (B + 1) + 1 := by
  induction fs with
  | nil => simpa using complexity_const_le N true
  | cons f tl ih =>
    have hf := hfs f (List.mem_cons_self ..)
    have htl := ih fun g hg => hfs g (List.mem_cons_of_mem _ hg)
    have heq : (fun y => (f :: tl).all fun g => g y) =
        fun y => f y && tl.all fun g => g y := by
      funext y; simp
    rw [heq]
    have h1 := complexity_and_le f (fun y => tl.all fun g => g y)
    simp only [List.length_cons]
    nlinarith

/-- Pairing two multi-output circuits on the same `N` inputs (`Fin.append`) costs at most the sum
of their complexities. -/
theorem complexity_finAppend_le {N M₁ M₂ : ℕ}
    (f₁ : (Fin N → Bool) → Fin M₁ → Bool) (f₂ : (Fin N → Bool) → Fin M₂ → Bool) :
    complexity interpretation (fun y => Fin.append (f₁ y) (f₂ y)) ≤
      complexity interpretation f₁ + complexity interpretation f₂ := by
  obtain ⟨c₁, hc₁, hs₁⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := f₁)
  obtain ⟨c₂, hc₂, hs₂⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := f₂)
  exact (complexity_le_of_computes (c₁.append c₂) (hc₁.append hc₂)).trans
    (by rw [Circuit.size_append, hs₁, hs₂])

/-- Re-indexing the output length of a multi-output Boolean function along an equality `M₁ = M₂`
preserves De Morgan circuit complexity. -/
theorem complexity_cast_out {N M₁ M₂ : ℕ} (h : M₁ = M₂)
    (f : (Fin N → Bool) → Fin M₁ → Bool) :
    complexity interpretation (fun y (j : Fin M₂) => f y (Fin.cast h.symm j)) ≤
      complexity interpretation f := by
  subst h; exact le_rfl

/-- Concatenating a list of fixed-length bitstring functions `g_j : (Fin N → Bool) → Fin L → Bool`
(each of circuit complexity `≤ S`) has circuit complexity `≤ gs.length * S`. -/
theorem complexity_flatten_fixed_le {N L : ℕ}
    (gs : List ((Fin N → Bool) → Fin L → Bool)) (S : ℕ)
    (hgs : ∀ g ∈ gs, complexity interpretation g ≤ S) :
    complexity interpretation
        (fun (y : Fin N → Bool) (j : Fin (gs.length * L)) =>
          ((gs.map fun g => List.ofFn (g y)).flatten).getD j.1 false) ≤
      gs.length * S := by
  induction gs with
  | nil =>
    simp only [List.length_nil]
    have h0 : (fun (y : Fin N → Bool) (j : Fin (0 * L)) =>
        ((([] : List ((Fin N → Bool) → Fin L → Bool)).map fun g => List.ofFn (g y)).flatten).getD
          j.1 false) =
        (Circuit.wiring Boolean.signature
          (fun j : Fin (0 * L) => Fin.elim0 (by simpa using j))).eval interpretation := by
      funext y j; exact Fin.elim0 (by simpa using j)
    rw [h0]
    exact (complexity_le_of_computes _ fun _ => rfl).trans (by simp)
  | cons g tl ih =>
    have hg := hgs g (List.mem_cons_self ..)
    have htl := ih fun h hh => hgs h (List.mem_cons_of_mem _ hh)
    have hpair := complexity_finAppend_le g
      (fun (y : Fin N → Bool) (j : Fin (tl.length * L)) =>
        ((tl.map fun h => List.ofFn (h y)).flatten).getD j.1 false)
    have heq_len : L + tl.length * L = (g :: tl).length * L := by
      simp [List.length_cons, Nat.add_mul, Nat.add_comm]
    let wire : Circuit Boolean.signature (L + tl.length * L) ((g :: tl).length * L) :=
      Circuit.wiring Boolean.signature (fun j => Fin.cast heq_len.symm j)
    have hrew : (fun (y : Fin N → Bool) (j : Fin ((g :: tl).length * L)) =>
          (((g :: tl).map fun h => List.ofFn (h y)).flatten).getD j.1 false) =
        wire.eval interpretation ∘ fun y => Fin.append (g y)
          (fun j : Fin (tl.length * L) =>
            ((tl.map fun h => List.ofFn (h y)).flatten).getD j.1 false) := by
      funext y j
      simp only [Function.comp_apply, wire, Circuit.eval_wiring, List.map_cons, List.flatten_cons]
      have hlt_all : j.1 < L + ((tl.map fun h => List.ofFn (h y)).flatten).length := by
        have htl_len : ((tl.map fun h => List.ofFn (h y)).flatten).length = tl.length * L := by
          simp [List.length_flatten, List.map_map, Function.comp_def, List.sum_replicate]
        rw [htl_len]; have := j.2; omega
      by_cases hj : j.1 < L
      · have hcast : Fin.cast heq_len.symm j = Fin.castAdd (tl.length * L) ⟨j.1, hj⟩ := by
          ext; rfl
        rw [hcast, Fin.append_left, List.getD_eq_getElem _ _ (by simp [List.length_ofFn]; omega),
          List.getElem_append_left (by simp [hj]), List.getElem_ofFn]
      · have hj2 : j.1 - L < tl.length * L := by have := j.2; omega
        have hcast : Fin.cast heq_len.symm j = Fin.natAdd L ⟨j.1 - L, hj2⟩ := by
          ext; simp [Fin.natAdd]; omega
        have htl_len : ((tl.map fun h => List.ofFn (h y)).flatten).length = tl.length * L := by
          simp [List.length_flatten, List.map_map, Function.comp_def, List.sum_replicate]
        rw [hcast, Fin.append_right,
          List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_ofFn]; exact hlt_all),
          List.getElem_append_right (by rw [List.length_ofFn]; omega),
          List.getD_eq_getElem _ _ (by rw [htl_len]; exact hj2)]
        simp only [List.length_ofFn]
    rw [hrew]
    have hcomp := complexity_comp_le (I := interpretation)
      (fun y => Fin.append (g y)
        (fun j : Fin (tl.length * L) =>
          ((tl.map fun h => List.ofFn (h y)).flatten).getD j.1 false))
      (wire.eval interpretation)
    have hw0 : complexity interpretation (wire.eval interpretation) = 0 :=
      Nat.eq_zero_of_le_zero ((complexity_le_of_computes wire fun _ => rfl).trans (by simp [wire]))
    rw [hw0, add_zero] at hcomp
    calc _ ≤ _ := hcomp
      _ ≤ _ := hpair
      _ ≤ S + tl.length * S := Nat.add_le_add hg htl
      _ = (g :: tl).length * S := by simp [List.length_cons, Nat.add_mul, Nat.add_comm]

/-- A constant bitstring output of length `bs.length` has De Morgan circuit complexity at most `2`.
-/
theorem complexity_const_bits_le (N : ℕ) (bs : List Bool) :
    complexity interpretation (fun (_ : Fin N → Bool) (j : Fin bs.length) => bs.getD j.1 false) ≤
      2 := by
  let ρ : Fin bs.length → Fin N ⊕ Bool := fun j => .inr bs[j.1]
  have heq : (fun (_ : Fin N → Bool) (j : Fin bs.length) => bs.getD j.1 false) = substitute ρ := by
    funext _ j
    rw [List.getD_eq_getElem _ _ j.2]; rfl
  rw [heq]
  exact complexity_substitute_le_two ρ

/-- Prefix-free framing of a fixed-length bitstring output costs at most `2` extra De Morgan gates.
-/
theorem complexity_frame_bits_le {N M : ℕ} (f : (Fin N → Bool) → Fin M → Bool) :
    complexity interpretation
        (fun (y : Fin N → Bool) (j : Fin (2 * M + 1)) =>
          (frame (List.ofFn (f y))).getD j.1 false) ≤
      complexity interpretation f + 2 := by
  let ρ : Fin (2 * M + 1) → Fin M ⊕ Bool := fun j =>
    if h1 : j.1 < 2 * M then
      if j.1 % 2 = 0 then .inr true else .inl ⟨j.1 / 2, by omega⟩
    else .inr false
  have hrew : (fun (y : Fin N → Bool) (j : Fin (2 * M + 1)) =>
        (frame (List.ofFn (f y))).getD j.1 false) =
      substitute ρ ∘ f := by
    funext y j
    have hlen : (frame (List.ofFn (f y))).length = 2 * M + 1 := by simp [length_frame]
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact j.2), getElem_frame]
    simp only [Function.comp_apply, List.length_ofFn, List.getElem_ofFn, substitute, ρ]
    by_cases hj : j.1 < 2 * M
    · simp only [hj, ↓reduceDIte]
      split_ifs <;> simp
    · have hjeq : j.1 = 2 * M := by have := j.2; omega
      simp [hjeq]
  rw [hrew]
  have hcomp := complexity_comp_le (I := interpretation) f (substitute ρ)
  have hsub := complexity_substitute_le_two ρ
  omega

/-- Pairing two fixed-length bitstring circuits via `frame f₁ ++ f₂` costs at most the sum of their
complexities plus `2` De Morgan gates. -/
theorem complexity_encPair_bits_le {N M₁ M₂ : ℕ}
    (f₁ : (Fin N → Bool) → Fin M₁ → Bool) (f₂ : (Fin N → Bool) → Fin M₂ → Bool) :
    complexity interpretation
        (fun (y : Fin N → Bool) (j : Fin (2 * M₁ + 1 + M₂)) =>
          (frame (List.ofFn (f₁ y)) ++ List.ofFn (f₂ y)).getD j.1 false) ≤
      complexity interpretation f₁ + complexity interpretation f₂ + 2 := by
  let g₁ : (Fin N → Bool) → Fin (2 * M₁ + 1) → Bool :=
    fun y j => (frame (List.ofFn (f₁ y))).getD j.1 false
  have heq : (fun (y : Fin N → Bool) (j : Fin (2 * M₁ + 1 + M₂)) =>
        (frame (List.ofFn (f₁ y)) ++ List.ofFn (f₂ y)).getD j.1 false) =
      fun y => Fin.append (g₁ y) (f₂ y) := by
    funext y j
    have hlen1 : (frame (List.ofFn (f₁ y))).length = 2 * M₁ + 1 := by simp [length_frame]
    have hlen2 : (List.ofFn (f₂ y)).length = M₂ := List.length_ofFn
    rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen1, hlen2]; exact j.2)]
    by_cases hj : j.1 < 2 * M₁ + 1
    · rw [List.getElem_append_left (by omega)]
      have hcast : j = Fin.castAdd M₂ ⟨j.1, hj⟩ := by ext; rfl
      conv_rhs => rw [hcast, Fin.append_left]
      simp only [g₁, List.getD_eq_getElem _ _ (by rw [hlen1]; exact hj)]
    · have hj2 : j.1 - (2 * M₁ + 1) < M₂ := by have := j.2; omega
      rw [List.getElem_append_right (by omega), List.getElem_ofFn]
      have hcast : j = Fin.natAdd (2 * M₁ + 1) ⟨j.1 - (2 * M₁ + 1), hj2⟩ := by
        ext; simp [Fin.natAdd]; omega
      conv_rhs => rw [hcast, Fin.append_right]
      simp only [hlen1]
  rw [heq]
  have h1 := complexity_finAppend_le g₁ f₂
  have h2 : complexity interpretation g₁ ≤ complexity interpretation f₁ + 2 :=
    complexity_frame_bits_le f₁
  calc complexity interpretation (fun y => Fin.append (g₁ y) (f₂ y))
      ≤ complexity interpretation g₁ + complexity interpretation f₂ := h1
    _ ≤ (complexity interpretation f₁ + 2) + complexity interpretation f₂ :=
        Nat.add_le_add_right h2 _
    _ = complexity interpretation f₁ + complexity interpretation f₂ + 2 :=
        Nat.add_right_comm _ 2 _

/-- **Design-overlap lookup bound**: for any Nisan--Wigderson combinatorial design
`D : Design m' N (n - 1) (2 ^ n)`, distinct blocks `x ≠ xLast`, fixed background assignment `a`,
and arbitrary `R`-bit function `G` of the restricted block `D.restrict x (D.extend xLast y a)`,
the map `y ↦ G (D.restrict x (D.extend xLast y a))` depends on at most `n` bits of `y` and hence
has De Morgan circuit complexity at most `2 ^ n * (2 * n + 1) + R * (2 ^ n + 1) + 2`. -/
theorem complexity_design_overlap_le {n N m' R : ℕ}
    (D : Design m' N (n - 1) (2 ^ n)) {xLast x : Fin (2 ^ n)} (hx : x ≠ xLast)
    (a : Fin m' → Bool) (G : (Fin N → Bool) → Fin R → Bool) :
    complexity interpretation (fun y : Fin N → Bool => G (D.restrict x (D.extend xLast y a))) ≤
      2 ^ n * (2 * n + 1) + R * (2 ^ n + 1) + 2 := by
  classical
  let embLast := (D.block xLast).orderEmbOfFin (D.card_block xLast)
  let S : Finset (Fin N) := Finset.univ.filter fun j => embLast j ∈ D.block x
  have hScard : S.card ≤ n := by
    have hsub : S.image embLast ⊆ D.block x ∩ D.block xLast := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_inter.mpr ⟨hj, Finset.orderEmbOfFin_mem _ _ _⟩
    have hinj : (S.image embLast).card = S.card :=
      Finset.card_image_of_injective _ embLast.injective
    have hinter := D.card_inter_le hx
    have hle := Finset.card_le_card hsub
    omega
  set k := S.card
  let embS := S.orderEmbOfFin rfl
  let proj : Fin k → Fin N ⊕ Bool := fun i => .inl (embS i)
  let padY (z : Fin k → Bool) : Fin N → Bool := fun j =>
    if h : j ∈ S then z ((S.orderIsoOfFin rfl).symm ⟨j, h⟩) else false
  let tbl : (Fin k → Bool) → Fin R → Bool := fun z => G (D.restrict x (D.extend xLast (padY z) a))
  have hrew : (fun y : Fin N → Bool => G (D.restrict x (D.extend xLast y a))) =
      tbl ∘ substitute proj := by
    funext y
    dsimp only [Function.comp_apply, tbl]
    congr 1
    funext i
    simp only [Design.restrict_apply]
    set p := (D.block x).orderEmbOfFin (D.card_block x) i
    have hp_x : p ∈ D.block x := Finset.orderEmbOfFin_mem _ _ _
    by_cases hp_last : p ∈ D.block xLast
    · let j : Fin N := ((D.block xLast).orderIsoOfFin (D.card_block xLast)).symm ⟨p, hp_last⟩
      have hj_eq : embLast j = p := by
        dsimp only [embLast, j]
        rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
      have hjS : j ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hj_eq]; exact hp_x
      have h1 := D.extend_apply_orderEmbOfFin xLast y a j
      have h2 := D.extend_apply_orderEmbOfFin xLast (padY (substitute proj y)) a j
      rw [hj_eq] at h1 h2
      rw [h1, h2]
      simp only [padY, hjS, ↓reduceDIte, substitute, proj, embS]
      have h3 : S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨j, hjS⟩) = j := by
        rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
      rw [h3]; rfl
    · rw [D.extend_apply_of_notMem xLast _ _ hp_last, D.extend_apply_of_notMem xLast _ _ hp_last]
  rw [hrew]
  have hcomp := complexity_comp_le (I := interpretation) (substitute proj) tbl
  have htbl := complexity_le_lookup tbl
  have hsub := complexity_substitute_le_two proj
  have h2k : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hScard
  have hmul1 : 2 ^ k * (2 * k + 1) ≤ 2 ^ n * (2 * n + 1) :=
    Nat.mul_le_mul h2k (by omega)
  have hmul2 : R * (2 ^ k + 1) ≤ R * (2 ^ n + 1) :=
    Nat.mul_le_mul_left R (Nat.add_le_add_right h2k 1)
  omega

/-- Composing a `SIZE`-bounded language `L` (with size bound `c * (m + 1) ^ c`) with a fixed-length
multi-output circuit of width `M` and complexity `≤ S` yields a single-output Boolean function of
complexity `≤ c * (M + 1) ^ c + S`. -/
theorem complexity_mem_PPoly_comp_bits_le {N M c S : ℕ} {L : Language Bool}
    (hL : L ∈ SIZE fun m => c * (m + 1) ^ c)
    (g : (Fin N → Bool) → Fin M → Bool) (hg : complexity interpretation g ≤ S) :
    complexity interpretation (single fun y => L.slice M (g y)) ≤
      c * (M + 1) ^ c + S := by
  have h1 := complexity_comp_le (I := interpretation) g (single (L.slice M))
  have h2 : complexity interpretation (single (L.slice M)) ≤ c * (M + 1) ^ c := hL M
  have heq : (single fun y => L.slice M (g y)) = single (L.slice M) ∘ g := rfl
  rw [heq]
  exact h1.trans ((Nat.add_le_add hg h2).trans (by omega))

end CslibFrontier.Computability.Circuit.Boolean
