/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Combinators
public import CslibFrontier.Computability.Circuit.Boolean.Synthesis
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Circuit
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Design
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fixed-Coordinate Padding for Nisan–Wigderson Designs and Circuit Error Patching

Two reusable constructions for pseudorandom generators and average-case hardness over De Morgan
Boolean circuits:

1. **Fixed-coordinate design padding (`Design.padFixed`)**: adjoining `f_pad` shared coordinates
   to every block of a `(ℓ', n'', a')`-design with `m` blocks produces a
   `(f_pad + ℓ', f_pad + n'', f_pad + a')`-design with `m` blocks, trading overlap size for
   near-linear seed length while preserving the Nisan–Wigderson circuit-security reduction.
2. **De Morgan circuit error patching (`complexity_error_patch_le`)**: any Boolean function `g`
   on `n` bits that disagrees with `f` on a set `E` of inputs can be patched via XOR with the
   disjunctive indicator of `E` to compute `f` exactly using at most
   `complexity(g) + #E * (2 * n + 2) + 5` De Morgan gates.

## Main definitions

* `CslibFrontier.Crypto.PRG.NisanWigderson.Design.padFixed`: adjoining `f_pad` common coordinates
  to every block of a Nisan–Wigderson design.

## Main results

* `CslibFrontier.Crypto.PRG.NisanWigderson.Design.nonempty_padFixed_four_mul_sq`: existence of
  padded designs of parameters `(f_pad + 4 * n''^2, f_pad + n'', f_pad + (k - 1))` with
  `(n'' + 1)^k` blocks.
* `toReal_realExperiment_sub_toReal_idealExperiment_lt_padFixed`:
  security of the Nisan–Wigderson generator on a padded design against bounded-size De Morgan
  circuits.
* `CslibFrontier.Crypto.PRG.NisanWigderson.complexity_pointIndicator_le`,
  `CslibFrontier.Crypto.PRG.NisanWigderson.complexity_mem_finset_le`,
  `CslibFrontier.Crypto.PRG.NisanWigderson.complexity_error_patch_le`, and
  `CslibFrontier.Crypto.PRG.NisanWigderson.worstCase_to_avgCase_hard_of_error_patch`:
  exact De Morgan circuit error-patching bounds and worst-case-to-average-case hardness reduction.
-/

public section

namespace CslibFrontier.Crypto.PRG.NisanWigderson

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto.PRG
open Cslib.Crypto.PRG.NisanWigderson Finset

/-- Adjoining `f_pad` shared fixed coordinates `{0, ..., f_pad - 1}` to every block of a
`(ℓ', n'', a')`-design with `m` blocks produces a `(f_pad + ℓ', f_pad + n'', f_pad + a')`-design
with `m` blocks. -/
@[expose] def Design.padFixed {ℓ' n'' a' m : ℕ} (D' : Design ℓ' n'' a' m) (f_pad : ℕ) :
    Design (f_pad + ℓ') (f_pad + n'') (f_pad + a') m where
  block i :=
    (Finset.univ : Finset (Fin f_pad)).map (Fin.castAddEmb ℓ') ∪
      (D'.block i).map (Fin.natAddEmb f_pad)
  card_block i := by
    have hdisj : Disjoint ((Finset.univ : Finset (Fin f_pad)).map (Fin.castAddEmb ℓ'))
        ((D'.block i).map (Fin.natAddEmb f_pad)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨a, _, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨b, _, h⟩
      have hv := congrArg Fin.val h
      simp only [Fin.natAddEmb_apply, Fin.val_natAdd, Fin.castAddEmb_apply, Fin.val_castAdd] at hv
      omega
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, Finset.card_univ,
      Fintype.card_fin, D'.card_block i]
  card_inter_le {i j} hij := by
    have hdisj : ∀ (S : Finset (Fin ℓ')),
        Disjoint ((Finset.univ : Finset (Fin f_pad)).map (Fin.castAddEmb ℓ'))
          (S.map (Fin.natAddEmb f_pad)) := by
      intro S
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨a, _, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨b, _, h⟩
      have hv := congrArg Fin.val h
      simp only [Fin.natAddEmb_apply, Fin.val_natAdd, Fin.castAddEmb_apply, Fin.val_castAdd] at hv
      omega
    have hinter :
        ((Finset.univ : Finset (Fin f_pad)).map (Fin.castAddEmb ℓ') ∪
          (D'.block i).map (Fin.natAddEmb f_pad)) ∩
        ((Finset.univ : Finset (Fin f_pad)).map (Fin.castAddEmb ℓ') ∪
          (D'.block j).map (Fin.natAddEmb f_pad)) =
        (Finset.univ : Finset (Fin f_pad)).map (Fin.castAddEmb ℓ') ∪
          ((D'.block i ∩ D'.block j).map (Fin.natAddEmb f_pad)) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_map]
      constructor
      · rintro ⟨h1 | ⟨b₁, hb₁, rfl⟩, h2 | ⟨b₂, hb₂, heq⟩⟩
        · exact Or.inl h1
        · exact Or.inl h1
        · exact Or.inl h2
        · have hb : b₁ = b₂ := (Fin.natAddEmb f_pad).injective heq.symm
          exact Or.inr ⟨b₁, ⟨hb₁, hb ▸ hb₂⟩, rfl⟩
      · rintro (h | ⟨b, ⟨hb₁, hb₂⟩, rfl⟩)
        · exact ⟨Or.inl h, Or.inl h⟩
        · exact ⟨Or.inr ⟨b, hb₁, rfl⟩, Or.inr ⟨b, hb₂, rfl⟩⟩
    rw [hinter, Finset.card_union_of_disjoint (hdisj _), Finset.card_map, Finset.card_map,
      Finset.card_univ, Fintype.card_fin]
    exact Nat.add_le_add_left (D'.card_inter_le hij) f_pad

/-- Unconditional existence of fixed-coordinate padded designs of parameters
`(f_pad + 4 * n''^2, f_pad + n'', f_pad + (k - 1))` with `(n'' + 1)^k` blocks. -/
theorem Design.nonempty_padFixed_four_mul_sq (f_pad n'' k : ℕ) :
    Nonempty (Design (f_pad + 4 * n'' ^ 2) (f_pad + n'') (f_pad + (k - 1)) ((n'' + 1) ^ k)) := by
  obtain ⟨D'⟩ := Design.nonempty_four_mul_sq n'' k
  exact ⟨Design.padFixed D' f_pad⟩

/-- Security of the Nisan–Wigderson generator instantiated on a fixed-coordinate padded design
against bounded-size De Morgan circuits. -/
theorem toReal_realExperiment_sub_toReal_idealExperiment_lt_padFixed {ℓ' n'' a' m S : ℕ}
    (f_pad : ℕ) (D' : Design ℓ' n'' a' m) (f : BooleanFunction (f_pad + n'')) (hm : 0 < m) {ε : ℝ}
    (hf : ∀ g : BooleanFunction (f_pad + n''),
      complexity interpretation (single g) ≤
        S + m * (2 ^ (f_pad + a') * (2 * (f_pad + a') + 3) + 1) + 1 →
        (#{x | g x = f x} : ℝ) / 2 ^ (f_pad + n'') < 1 / 2 + ε / m)
    (test : BooleanFunction m) (htest : complexity interpretation (single test) ≤ S) :
    ((generator (Design.padFixed D' f_pad) f).realExperiment
        (fun y ↦ PMF.pure (test y)) true).toReal -
      (Generator.idealExperiment (fun y ↦ PMF.pure (test y)) true).toReal < ε :=
  toReal_realExperiment_sub_toReal_idealExperiment_lt (Design.padFixed D' f_pad) f hm hf test htest

/-- The point-equality indicator `x ↦ decide (x = a)` on `n` bits has De Morgan circuit
complexity at most `2 * n + 1`. -/
theorem complexity_pointIndicator_le (n : ℕ) (a : BitString n) :
    complexity interpretation (single fun x : BitString n ↦ decide (x = a)) ≤ 2 * n + 1 := by
  let c : List (BooleanFunction n × Bool) :=
    (List.finRange n).map fun i ↦ (fun x : BitString n ↦ x i, a i)
  have hc : ∀ l ∈ c, l.1 ∈ inputs n := by
    intro l hl
    rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩
  have hsyn := Synthesis.all_literal hc
  have hiff : ∀ x : BitString n,
      (c.all fun l ↦ decide (l.1 x = l.2)) = true ↔ decide (x = a) = true := by
    intro x
    simp only [c, List.all_map, List.all_eq_true, List.mem_finRange, Function.comp_apply,
      decide_eq_true_eq, forall_true_left]
    exact ⟨fun h ↦ funext h, fun h i ↦ congrFun h i⟩
  have hlen : c.length = n := by simp [c]
  simpa [hlen] using (Synthesis.congr_iff hsyn hiff).complexity_le

/-- The membership indicator `x ↦ decide (x ∈ E)` for a finite set `E` of `n`-bit strings has
De Morgan circuit complexity at most `#E * (2 * n + 2) + 1`. -/
theorem complexity_mem_finset_le (n : ℕ) (E : Finset (BitString n)) :
    complexity interpretation (single fun x : BitString n ↦ decide (x ∈ E)) ≤
      E.card * (2 * n + 2) + 1 := by
  have heq : (fun x : BitString n ↦ decide (x ∈ E)) =
      fun x : BitString n ↦ decide (∃ a ∈ E, decide (x = a) = true) := by
    funext x
    simp
  rw [heq]
  exact complexity_decide_exists_mem_le E (fun a x ↦ decide (x = a))
    (fun a _ ↦ complexity_pointIndicator_le n a)

/-- Exact De Morgan circuit error patching: patching the set `E = {x | g x ≠ f x}` of mistakes via
XOR yields `complexity(f) ≤ complexity(g) + #E * (2 * n + 2) + 5`. -/
theorem complexity_error_patch_le (n : ℕ) (f g : BooleanFunction n) :
    complexity interpretation (single f) ≤
      complexity interpretation (single g) +
        (Finset.univ.filter fun x : BitString n ↦ g x ≠ f x).card * (2 * n + 2) + 5 := by
  set E : Finset (BitString n) := Finset.univ.filter fun x : BitString n ↦ g x ≠ f x
  have hxor : f = fun x ↦ g x ^^ decide (x ∈ E) := by
    funext x
    by_cases h : g x = f x
    · have hnot : x ∉ E := by simp [E, h]
      simp [h, hnot]
    · have hmem : x ∈ E := by simp [E, h]
      simp only [hmem, decide_true, Bool.xor_true]
      cases hgx : g x <;> cases hfx : f x <;> simp_all
  conv_lhs => rw [hxor]
  exact (complexity_xor_le g (fun x ↦ decide (x ∈ E))).trans <|
    (Nat.add_le_add_right (Nat.add_le_add_left (complexity_mem_finset_le n E) _) 4).trans
      (by omega)

/-- Worst-case-to-average-case circuit hardness reduction via exact error patching: if every
circuit of size at most `S_avg` making at most `ε * 2^n` errors can be patched within budget
`S_wc < complexity(f)`, then no circuit of size at most `S_avg` errs on at most an `ε` fraction
of inputs. -/
theorem worstCase_to_avgCase_hard_of_error_patch {n S_wc S_avg : ℕ} {ε : ℝ}
    (f : BooleanFunction n)
    (hwc : S_wc < complexity interpretation (single f))
    (hbudget : ∀ k : ℕ, (k : ℝ) ≤ ε * (2 : ℝ) ^ n → S_avg + k * (2 * n + 2) + 5 ≤ S_wc)
    (g : BooleanFunction n) (hg : complexity interpretation (single g) ≤ S_avg) :
    ε < ((Finset.univ.filter fun x : BitString n ↦ g x ≠ f x).card : ℝ) / (2 : ℝ) ^ n := by
  by_contra hle
  push Not at hle
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hk : ((Finset.univ.filter fun x : BitString n ↦ g x ≠ f x).card : ℝ) ≤ ε * (2 : ℝ) ^ n :=
    (div_le_iff₀ h2pos).mp hle
  have hpatch := complexity_error_patch_le n f g
  have hbud := hbudget _ hk
  omega

end CslibFrontier.Crypto.PRG.NisanWigderson

end
