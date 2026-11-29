/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import CslibFrontier.Logics.Polymorphism.BooleanClone
public import CslibFrontier.Logics.Propositional.CSP.PrimitivePositive
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Odd-Cardinality Affine Classification of Non-Bounded-Width Boolean Clones

Every positive-arity Boolean clone lacking the five bounded-width Schaefer operations—the unary
constants `false` and `true`, binary `AND`, binary `OR`, and ternary `majority`—consists purely
of parity functions over odd-cardinality coordinate subsets `T` and their Boolean negations.

Consequently, every finite Boolean constraint language lacking all five bounded-width
polymorphisms admits primitive-positive gadgets (without equality) for both the quaternary
even-parity relation `x₀ ⊕ x₁ ⊕ x₂ ⊕ x₃ = false` and the binary disequality relation `x₀ ≠ x₁`.

## Main results

* `Cslib.Logic.BooleanClone.binary_idempotent_proj_of_missing`: an idempotent binary operation
  in a clone missing `AND` and `OR` is a coordinate projection.
* `Cslib.Logic.BooleanClone.ternary_idempotent_linear_of_missing`: an idempotent ternary
  operation in a clone missing `AND`, `OR`, and `majority` is `F₂`-linear.
* `Cslib.Logic.BooleanClone.exists_parityOn_of_missing_boundedWidth`: every positive-arity
  operation in a clone missing the five bounded-width generators is `parityOn T` or `!parityOn T`
  for an odd-cardinality coordinate subset `T`.
* `Cslib.Logic.PL.CSP.exists_ppGadget_evenParityFour_of_missing_boundedWidth`: primitive-positive
  gadget for quaternary even parity when all five bounded-width polymorphisms are absent.
* `Cslib.Logic.PL.CSP.exists_ppGadget_neqTwo_of_missing_boundedWidth`: primitive-positive gadget
  for binary disequality when all five bounded-width polymorphisms are absent.
-/

public section

namespace Cslib.Logic
namespace BooleanClone

private lemma unary_id_or_not_of_missing (C : BooleanClone)
    (h0 : (fun _ : Fin 1 → Bool => false) ∉ C.operations 1)
    (h1 : (fun _ : Fin 1 → Bool => true) ∉ C.operations 1)
    {u : (Fin 1 → Bool) → Bool} (hu : u ∈ C.operations 1) :
    (∀ a, u a = a 0) ∨ (∀ a, u a = !(a 0)) := by
  cases hf : u ![false] <;> cases ht : u ![true]
  · exfalso
    apply h0
    convert hu using 1
    funext a
    have ha : a = ![a 0] := funext fun i => by rw [Fin.eq_zero i]; rfl
    rw [ha]
    cases a 0 <;> simp [hf, ht]
  · left
    intro a
    have ha : a = ![a 0] := funext fun i => by rw [Fin.eq_zero i]; rfl
    rw [ha]
    cases a 0 <;> simp [hf, ht]
  · right
    intro a
    have ha : a = ![a 0] := funext fun i => by rw [Fin.eq_zero i]; rfl
    rw [ha]
    cases a 0 <;> simp [hf, ht]
  · exfalso
    apply h1
    convert hu using 1
    funext a
    have ha : a = ![a 0] := funext fun i => by rw [Fin.eq_zero i]; rfl
    rw [ha]
    cases a 0 <;> simp [hf, ht]

/-- An idempotent binary operation in a Boolean clone missing `AND` and `OR` is a coordinate
projection. -/
theorem binary_idempotent_proj_of_missing (C : BooleanClone)
    (hand : andOp ∉ C.operations 2)
    (hor : orOp ∉ C.operations 2)
    {f : (Fin 2 → Bool) → Bool} (hf : f ∈ C.operations 2)
    (hid : ∀ c, f (fun _ => c) = c) :
    ∃ i : Fin 2, ∀ a, f a = a i := by
  have h00 : f ![false, false] = false :=
    (show ![false, false] = (fun _ => false) by decide) ▸ hid false
  have h11 : f ![true, true] = true :=
    (show ![true, true] = (fun _ => true) by decide) ▸ hid true
  rw [binaryTable_eq f, h00, h11] at hf ⊢
  generalize f ![false, true] = b01 at *
  generalize f ![true, false] = b10 at *
  cases b01 <;> cases b10
  · exact False.elim (hand (by convert hf using 1; decide))
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact False.elim (hor (by convert hf using 1; decide))

private lemma selfDual_of_binaryMinors {n : ℕ} {f : (Fin n → Bool) → Bool}
    (h : ∀ p : Fin n → Fin 2, ∃ j, ∀ a, f (a ∘ p) = a j) :
    ∀ a, f (fun i => !(a i)) = !(f a) := by
  intro a
  obtain ⟨j, hj⟩ := h (fun i => if a i then 1 else 0)
  have he0 : (![false, true] : Fin 2 → Bool) ∘ (fun i => if a i then 1 else 0) = a :=
    funext fun i => by cases ha : a i <;> simp [ha]
  have he1 : (![true, false] : Fin 2 → Bool) ∘ (fun i => if a i then 1 else 0) =
      fun i => !(a i) :=
    funext fun i => by cases ha : a i <;> simp [ha]
  rw [← he1, hj, ← he0, hj]
  fin_cases j <;> rfl

private def ternarySelfDualTable (b0 b1 b2 : Bool) (a : Fin 3 → Bool) : Bool :=
  if a 0 then
    if a 1 then if a 2 then true else !b2 else if a 2 then !b1 else b0
  else
    if a 1 then if a 2 then !b0 else b1 else if a 2 then b2 else false

private lemma ternarySelfDualTable_eq {f : (Fin 3 → Bool) → Bool}
    (hid : ∀ b, f (fun _ => b) = b) (hself : ∀ a, f (fun i => !(a i)) = !(f a)) :
    f = ternarySelfDualTable (f ![true, false, false]) (f ![false, true, false])
      (f ![false, false, true]) := by
  have h000 : f ![false, false, false] = false :=
    (show ![false, false, false] = (fun _ => false) by decide) ▸ hid false
  have h111 : f ![true, true, true] = true :=
    (show ![true, true, true] = (fun _ => true) by decide) ▸ hid true
  have h011 : f ![false, true, true] = !(f ![true, false, false]) :=
    (show (fun i => !(![true, false, false] i)) = ![false, true, true] by decide) ▸ hself _
  have h101 : f ![true, false, true] = !(f ![false, true, false]) :=
    (show (fun i => !(![false, true, false] i)) = ![true, false, true] by decide) ▸ hself _
  have h110 : f ![true, true, false] = !(f ![false, false, true]) :=
    (show (fun i => !(![false, false, true] i)) = ![true, true, false] by decide) ▸ hself _
  funext a
  have ha : a = ![a 0, a 1, a 2] := by ext i; fin_cases i <;> rfl
  conv_lhs => rw [ha]
  grind [ternarySelfDualTable]

/-- An idempotent ternary operation in a Boolean clone missing `AND`, `OR`, and `majority`
is linear over `F₂`: `f (x + y) = f x ^^ f y`. -/
theorem ternary_idempotent_linear_of_missing (C : BooleanClone)
    (hand : andOp ∉ C.operations 2)
    (hor : orOp ∉ C.operations 2)
    (hmaj : Cslib.majority 3 ∉ C.operations 3)
    {f : (Fin 3 → Bool) → Bool} (hf : f ∈ C.operations 3)
    (hid : ∀ b, f (fun _ => b) = b) :
    ∀ x y, f (x + y) = (f x ^^ f y) := by
  have hself : ∀ a, f (fun i => !(a i)) = !(f a) :=
    selfDual_of_binaryMinors fun p =>
      binary_idempotent_proj_of_missing C hand hor (C.minor (by decide) (by decide) hf p) hid
  have hupd (k : Fin 3) : (fun a : Fin 3 → Bool => f (fun i => if i = k then f a else a i)) ∈
      C.operations 3 :=
    C.comp (Nat.zero_lt_succ 2) (Nat.zero_lt_succ 2) hf fun i => by
      by_cases hi : i = k <;> simp [hi, hf, C.projection]
  have h0 := hupd 0
  have h1 := hupd 1
  have h2 := hupd 2
  rw [ternarySelfDualTable_eq hid hself] at hf h0 h1 h2 ⊢
  generalize f ![true, false, false] = b0 at *
  generalize f ![false, true, false] = b1 at *
  generalize f ![false, false, true] = b2 at *
  cases b0 <;> cases b1 <;> cases b2
  · exact False.elim (hmaj (by convert hf using 1; decide))
  · have hp : ternarySelfDualTable false false true = fun a => a 2 := by
      funext a
      have ha : a = ![a 0, a 1, a 2] := by ext i; fin_cases i <;> rfl
      rw [ha]; cases a 0 <;> cases a 1 <;> cases a 2 <;> decide
    intro x y; rw [hp]; simp [Pi.add_apply, Bool.add_eq_xor]
  · have hp : ternarySelfDualTable false true false = fun a => a 1 := by
      funext a
      have ha : a = ![a 0, a 1, a 2] := by ext i; fin_cases i <;> rfl
      rw [ha]; cases a 0 <;> cases a 1 <;> cases a 2 <;> decide
    intro x y; rw [hp]; simp [Pi.add_apply, Bool.add_eq_xor]
  · exact False.elim (hmaj (by convert h0 using 1; decide))
  · have hp : ternarySelfDualTable true false false = fun a => a 0 := by
      funext a
      have ha : a = ![a 0, a 1, a 2] := by ext i; fin_cases i <;> rfl
      rw [ha]; cases a 0 <;> cases a 1 <;> cases a 2 <;> decide
    intro x y; rw [hp]; simp [Pi.add_apply, Bool.add_eq_xor]
  · exact False.elim (hmaj (by convert h1 using 1; decide))
  · exact False.elim (hmaj (by convert h2 using 1; decide))
  · have hpar : ternarySelfDualTable true true true = Cslib.parity 3 := by
      funext a
      have ha : a = ![a 0, a 1, a 2] := by ext i; fin_cases i <;> rfl
      rw [ha]
      cases a 0 <;> cases a 1 <;> cases a 2 <;> decide
    intro x y
    rw [hpar]
    exact Cslib.parityOn_add Finset.univ x y

/-- Every positive-arity operation in a Boolean clone missing the five bounded-width generators
(`false`, `true`, `andOp`, `orOp`, and `Cslib.majority 3`) is either `Cslib.parityOn T` or its
Boolean negation for an odd-cardinality coordinate subset `T : Finset (Fin k)`. -/
theorem exists_parityOn_of_missing_boundedWidth (C : BooleanClone)
    (h0 : (fun _ : Fin 1 → Bool => false) ∉ C.operations 1)
    (h1 : (fun _ : Fin 1 → Bool => true) ∉ C.operations 1)
    (hand : andOp ∉ C.operations 2)
    (hor : orOp ∉ C.operations 2)
    (hmaj : Cslib.majority 3 ∉ C.operations 3)
    {k : ℕ} (hk : 0 < k) {f : (Fin k → Bool) → Bool} (hf : f ∈ C.operations k) :
    ∃ T : Finset (Fin k), Cslib.parityOn T (fun _ => true) = true ∧
      ((∀ a, f a = Cslib.parityOn T a) ∨ (∀ a, f a = !(Cslib.parityOn T a))) := by
  classical
  have hdiag := unary_id_or_not_of_missing C h0 h1 (C.diagonal hk hf)
  let flip : Bool := f (fun _ => false)
  let g : (Fin k → Bool) → Bool := fun a => if flip then !(f a) else f a
  have hg_mem : g ∈ C.operations k := by
    rcases hdiag with hid | hnot
    · have hfl : flip = false := hid (fun _ => false)
      simpa [g, hfl] using hf
    · have hfl : flip = true := hnot (fun _ => false)
      have hcomp := C.comp (by decide : 0 < 1) hk (C.diagonal hk hf) (fun _ : Fin 1 => hf)
      have hfun : (fun a : Fin k → Bool => f (fun _ => f a)) = g := by
        funext a
        have heq := hnot (fun _ => f a)
        simpa [g, hfl] using heq
      rwa [hfun] at hcomp
  have hg_id : ∀ b : Bool, g (fun _ => b) = b := by
    rcases hdiag with hid | hnot
    · have hfl : flip = false := hid (fun _ => false)
      intro b
      simpa [g, hfl] using hid (fun _ => b)
    · have hfl : flip = true := hnot (fun _ => false)
      intro b
      have heq := hnot (fun _ => b)
      simp [g, hfl, heq]
  have hdisj : ∀ x y : Fin k → Bool, (∀ i, !(x i && y i)) →
      g (x + y) = (g x ^^ g y) := by
    intro x y hxy
    let p : Fin k → Fin 3 := fun i => if x i then 0 else if y i then 1 else 2
    let t : (Fin 3 → Bool) → Bool := fun a => g (a ∘ p)
    have ht_mem : t ∈ C.operations 3 := C.minor hk (by decide) hg_mem p
    have ht_id : ∀ b : Bool, t (fun _ => b) = b := fun b => hg_id b
    have ht_lin := ternary_idempotent_linear_of_missing C hand hor hmaj ht_mem ht_id
    have hx0 : (![true, false, false] : Fin 3 → Bool) ∘ p = x := funext fun i => by
      cases hxi : x i <;> cases hyi : y i <;> simp [p, hxi, hyi]
    have hy0 : (![false, true, false] : Fin 3 → Bool) ∘ p = y := funext fun i => by
      have hnd := hxy i
      cases hxi : x i <;> cases hyi : y i <;> simp_all [p]
    have hsum0 : ((![true, false, false] + ![false, true, false] : Fin 3 → Bool) ∘ p) = x + y := by
      funext i
      have hnd := hxy i
      change (![true, false, false] (p i) + ![false, true, false] (p i)) = x i + y i
      have hadd_ff : (false + false : Bool) = false := rfl
      have hadd_tf : (true + false : Bool) = true := rfl
      have hadd_ft : (false + true : Bool) = true := rfl
      cases hxi : x i <;> cases hyi : y i <;>
        simp [p, hxi, hyi, hadd_ff, hadd_tf, hadd_ft] at hnd ⊢
    have hcalc := ht_lin ![true, false, false] ![false, true, false]
    dsimp only [t] at hcalc
    rwa [hsum0, hx0, hy0] at hcalc
  let ind : Finset (Fin k) → Fin k → Bool := fun S i => decide (i ∈ S)
  have hS : ∀ S : Finset (Fin k), g (ind S) = ∑ i ∈ S, g (ind {i}) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have hemp : ind ∅ = fun _ => false := funext fun i => by simp [ind]
      rw [hemp, hg_id false, Finset.sum_empty]
      rfl
    | @insert j S hj ih =>
      have hdis : ∀ i, !(ind {j} i && ind S i) := fun i => by
        by_cases hij : i = j
        · subst hij; simp [ind, hj]
        · simp [ind, hij]
      have hadd : ind {j} + ind S = ind (insert j S) := funext fun i => by
        by_cases hij : i = j
        · subst hij; simp [ind, hj, Bool.add_eq_xor]
        · simp [ind, hij, Bool.add_eq_xor]
      rw [← hadd, hdisj _ _ hdis, ih, ← Bool.add_eq_xor, Finset.sum_insert hj]
  let T : Finset (Fin k) := Finset.univ.filter fun i => g (ind {i}) = true
  have hg_eq : ∀ a : Fin k → Bool, g a = Cslib.parityOn T a := by
    intro a
    let Sa : Finset (Fin k) := Finset.univ.filter fun i => a i = true
    have ha_ind : ind Sa = a := funext fun i => by
      cases hai : a i <;> simp [ind, Sa, hai]
    have hb0 : (0 : Bool) = false := rfl
    have h1 : g a = ∑ i ∈ Sa, g (ind {i}) := by rw [← ha_ind, hS]
    have h2 : ∑ i ∈ Sa, g (ind {i}) = ∑ i : Fin k, (a i && g (ind {i})) := by
      rw [show Sa = Finset.univ.filter (fun i => a i = true) from rfl, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases a i <;> simp [hb0]
    have h3 : (∑ i : Fin k, (a i && g (ind {i}))) = ∑ i ∈ T, a i := by
      rw [show T = Finset.univ.filter (fun i => g (ind {i}) = true) from rfl, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases g (ind {i}) <;> simp [hb0]
    rw [h1, h2, h3, Cslib.parityOn_eq_sum]
  refine ⟨T, ?_, ?_⟩
  · rw [← hg_eq, hg_id true]
  · rcases hdiag with hid | hnot
    · have hfl : flip = false := hid (fun _ => false)
      left
      intro a
      simpa [g, hfl] using hg_eq a
    · have hfl : flip = true := hnot (fun _ => false)
      right
      intro a
      have := congrArg Bool.not (hg_eq a)
      simpa [g, hfl] using this

end BooleanClone

namespace PL.CSP

/-- Quaternary Boolean even-parity relation `x₀ ⊕ x₁ ⊕ x₂ ⊕ x₃ = false`. -/
@[expose] def evenParityFourRel : Set (Fin 4 → Bool) :=
  {a | ((a 0 ^^ a 1) ^^ (a 2 ^^ a 3)) = false}

/-- Binary Boolean disequality relation `x₀ ≠ x₁`. -/
@[expose] def neqTwoRel : Set (Fin 2 → Bool) :=
  {a | a 0 ≠ a 1}

/-- Any parity operation `parityOn T` or its negation preserves `evenParityFourRel`. -/
theorem isPolymorphism_evenParityFourRel_of_parityOn {k : ℕ} {f : (Fin k → Bool) → Bool}
    (T : Finset (Fin k))
    (hf : (∀ a, f a = Cslib.parityOn T a) ∨ (∀ a, f a = !(Cslib.parityOn T a))) :
    IsPolymorphism f evenParityFourRel := by
  have hsum4_iff : ∀ x : Fin 4 → Bool, x ∈ evenParityFourRel ↔ (∑ i : Fin 4, x i) = false := by
    intro x
    simp only [evenParityFourRel, Set.mem_ofPred_eq, Fin.sum_univ_four, Bool.add_eq_xor]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> decide
  have hlin : IsPolymorphism (Cslib.parityOn T) evenParityFourRel := by
    intro a ha
    rw [hsum4_iff]
    simp_rw [Cslib.parityOn_eq_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    exact (hsum4_iff (a j)).mp (ha j)
  rcases hf with hf | hf
  · intro a ha
    have heq : (fun i => f (fun j => a j i)) = fun i => Cslib.parityOn T (fun j => a j i) :=
      funext fun i => hf _
    rw [heq]
    exact hlin a ha
  · intro a ha
    have heq : (fun i => f (fun j => a j i)) = fun i => !(Cslib.parityOn T (fun j => a j i)) :=
      funext fun i => hf _
    rw [heq]
    have h4 := hlin a ha
    simp only [evenParityFourRel, Set.mem_ofPred_eq] at h4 ⊢
    cases hb0 : Cslib.parityOn T (fun j => a j 0) <;>
      cases hb1 : Cslib.parityOn T (fun j => a j 1) <;>
      cases hb2 : Cslib.parityOn T (fun j => a j 2) <;>
      cases hb3 : Cslib.parityOn T (fun j => a j 3) <;> simp_all

/-- Any odd-cardinality parity operation `parityOn T` or its negation preserves `neqTwoRel`. -/
theorem isPolymorphism_neqTwoRel_of_parityOn {k : ℕ} {f : (Fin k → Bool) → Bool}
    (T : Finset (Fin k)) (hT : Cslib.parityOn T (fun _ => true) = true)
    (hf : (∀ a, f a = Cslib.parityOn T a) ∨ (∀ a, f a = !(Cslib.parityOn T a))) :
    IsPolymorphism f neqTwoRel := by
  have hlin : IsPolymorphism (Cslib.parityOn T) neqTwoRel := by
    intro a ha
    have hadd : (fun j => a j 0) + (fun j => a j 1) = (fun _ => true) := by
      funext j
      have haj : a j 0 ≠ a j 1 := ha j
      cases ha0 : a j 0 <;> cases ha1 : a j 1 <;> simp_all [Bool.add_eq_xor]
    have hsum := Cslib.parityOn_add T (fun j => a j 0) (fun j => a j 1)
    rw [hadd, hT] at hsum
    change Cslib.parityOn T (fun j => a j 0) ≠ Cslib.parityOn T (fun j => a j 1)
    intro heq
    rw [heq, Bool.xor_self] at hsum
    exact Bool.false_ne_true hsum.symm
  rcases hf with hf | hf
  · intro a ha
    change f (fun j => a j 0) ≠ f (fun j => a j 1)
    rw [hf, hf]
    exact hlin a ha
  · intro a ha
    change f (fun j => a j 0) ≠ f (fun j => a j 1)
    rw [hf, hf, ne_eq, Bool.not_inj_iff]
    exact hlin a ha

private lemma evenParityFourRel_nonempty : evenParityFourRel.Nonempty :=
  ⟨fun _ => false, by simp [evenParityFourRel]⟩

private lemma evenParityFourRel_separates : SeparatesCoordinates evenParityFourRel := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | exact ⟨![true, true, false, false], by simp [evenParityFourRel], by decide⟩
    | exact ⟨![true, false, true, false], by simp [evenParityFourRel], by decide⟩

private lemma neqTwoRel_nonempty : neqTwoRel.Nonempty :=
  ⟨![false, true], by simp [neqTwoRel]⟩

private lemma neqTwoRel_separates : SeparatesCoordinates neqTwoRel := by
  intro i j hij
  refine ⟨![false, true], by simp [neqTwoRel], ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all

/-- Any finite Boolean constraint language missing the five bounded-width Schaefer polymorphisms
admits an equality-free primitive-positive gadget for quaternary even parity. -/
theorem exists_ppGadget_evenParityFour_of_missing_boundedWidth {Rel : Type} [Finite Rel]
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (h0 : ¬ HasPolymorphism arity sem (fun _ : Fin 1 → Bool => false))
    (h1 : ¬ HasPolymorphism arity sem (fun _ : Fin 1 → Bool => true))
    (hand : ¬ HasPolymorphism arity sem BooleanClone.andOp)
    (hor : ¬ HasPolymorphism arity sem BooleanClone.orOp)
    (hmaj : ¬ HasPolymorphism arity sem (Cslib.majority 3)) :
    Nonempty (PPGadget arity sem evenParityFourRel) :=
  exists_ppGadget_of_polymorphisms arity sem evenParityFourRel
    evenParityFourRel_nonempty evenParityFourRel_separates fun k hk f hf => by
      let C := polymorphismClone arity sem
      have h0c : (fun _ : Fin 1 → Bool => false) ∉ C.operations 1 := fun h => h0 h.2
      have h1c : (fun _ : Fin 1 → Bool => true) ∉ C.operations 1 := fun h => h1 h.2
      have handc : BooleanClone.andOp ∉ C.operations 2 := fun h => hand h.2
      have horc : BooleanClone.orOp ∉ C.operations 2 := fun h => hor h.2
      have hmajc : Cslib.majority 3 ∉ C.operations 3 := fun h => hmaj h.2
      obtain ⟨T, _, hT⟩ := BooleanClone.exists_parityOn_of_missing_boundedWidth
        C h0c h1c handc horc hmajc hk ⟨hk, hf⟩
      exact isPolymorphism_evenParityFourRel_of_parityOn T hT

/-- Any finite Boolean constraint language missing the five bounded-width Schaefer polymorphisms
admits an equality-free primitive-positive gadget for binary disequality. -/
theorem exists_ppGadget_neqTwo_of_missing_boundedWidth {Rel : Type} [Finite Rel]
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (h0 : ¬ HasPolymorphism arity sem (fun _ : Fin 1 → Bool => false))
    (h1 : ¬ HasPolymorphism arity sem (fun _ : Fin 1 → Bool => true))
    (hand : ¬ HasPolymorphism arity sem BooleanClone.andOp)
    (hor : ¬ HasPolymorphism arity sem BooleanClone.orOp)
    (hmaj : ¬ HasPolymorphism arity sem (Cslib.majority 3)) :
    Nonempty (PPGadget arity sem neqTwoRel) :=
  exists_ppGadget_of_polymorphisms arity sem neqTwoRel
    neqTwoRel_nonempty neqTwoRel_separates fun k hk f hf => by
      let C := polymorphismClone arity sem
      have h0c : (fun _ : Fin 1 → Bool => false) ∉ C.operations 1 := fun h => h0 h.2
      have h1c : (fun _ : Fin 1 → Bool => true) ∉ C.operations 1 := fun h => h1 h.2
      have handc : BooleanClone.andOp ∉ C.operations 2 := fun h => hand h.2
      have horc : BooleanClone.orOp ∉ C.operations 2 := fun h => hor h.2
      have hmajc : Cslib.majority 3 ∉ C.operations 3 := fun h => hmaj h.2
      obtain ⟨T, hT1, hT⟩ := BooleanClone.exists_parityOn_of_missing_boundedWidth
        C h0c h1c handc horc hmajc hk ⟨hk, hf⟩
      exact isPolymorphism_neqTwoRel_of_parityOn T hT1 hT

end PL.CSP
end Cslib.Logic
