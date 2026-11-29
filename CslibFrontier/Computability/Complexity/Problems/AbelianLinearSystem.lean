/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.AbelianLinearSystem.ModPrimePower
public import Mathlib.GroupTheory.FiniteAbelian.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FunProp

/-!
# Polynomial-Time Linear System Solver over Any Fixed Finite Abelian Group

This module lifts the prime-power modular solver `modSolve` (`ModPrimePower.lean`) across the
fundamental theorem of finite abelian groups (`AddCommGroup.equiv_directSum_zmod_of_finite`)
to solve dense linear systems over any fixed finite `AddCommGroup A` in native multi-tape
polynomial time.

## Main definitions

* `CslibFrontier.Complexity.AbelianLinearSystem.abelianDot`:
integer-coefficient linear combination in an additive
  commutative monoid `A`.
* `CslibFrontier.Complexity.AbelianLinearSystem.AbelianInput`:
dense linear-system input `(width, rows)` over `A`.
* `CslibFrontier.Complexity.AbelianLinearSystem.solveAbelian`:
polynomial-time solver over any fixed finite
  `AddCommGroup A`.

## Main results

* `CslibFrontier.Complexity.AbelianLinearSystem.solveAbelian_correct`:
completeness and soundness of `solveAbelian`
  on every well-formed satisfiable system.
* `CslibFrontier.Complexity.AbelianLinearSystem.computableInPolyTime_solveAbelian`:
native multi-tape
  polynomial-time computability of `solveAbelian A`.
-/

public section

namespace CslibFrontier.Complexity.AbelianLinearSystem

open Turing.MultiTapeTM
open scoped DirectSum BigOperators

/-- Dot product `∑_j coeffs[j] • xs[j]` in an additive commutative monoid `A`. -/
@[expose] def abelianDot {A : Type*} [AddCommMonoid A] : List ℕ → List A → A
  | c :: cs, x :: xs => c • x + abelianDot cs xs
  | _, _ => 0

/-- A dense linear equation row `∑_j coeffs[j] • x_j = rhs` over a finite abelian group `A`. -/
abbrev AbelianRow (A : Type) := List ℕ × A

/-- A dense linear-system input `(width, rows)` over a finite abelian group `A`. -/
abbrev AbelianInput (A : Type) := ℕ × List (AbelianRow A)

/-- Framing encoding of dense abelian linear systems with unary width and unary coefficients. -/
@[expose] noncomputable def encAbelianInput (A : Type) [Finite A] : AbelianInput A ↪ List Bool :=
  encPair encUnary (encList (encPair (encList encUnary) (encFinite A)))

/-- Every row has exact length `n`. -/
@[expose] def AbelianWidth {A : Type} (n : ℕ) (F : List (AbelianRow A)) : Prop :=
  ∀ r ∈ F, r.1.length = n

/-- Assignment `xs` satisfies every equation in `F`. -/
@[expose] def AbelianHolds {A : Type} [AddCommMonoid A] (F : List (AbelianRow A))
    (xs : List A) : Prop :=
  ∀ r ∈ F, abelianDot r.1 xs = r.2

/-- Existence of a solution of exact length `n` in `A`. -/
@[expose] def AbelianSatisfiable {A : Type} [AddCommMonoid A] (n : ℕ)
    (F : List (AbelianRow A)) : Prop :=
  ∃ xs : List A, xs.length = n ∧ AbelianHolds F xs

private theorem abelianDot_map_hom {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (φ : A →+ B) (cs : List ℕ) (xs : List A) :
    φ (abelianDot cs xs) = abelianDot cs (xs.map φ) := by
  induction cs generalizing xs with
  | nil => simp [abelianDot]
  | cons c cs ih =>
    cases xs with
    | nil => simp [abelianDot]
    | cons x xs =>
      simp only [List.map_cons, abelianDot, map_add, map_nsmul, ih]

private theorem abelianDot_zmod {m : ℕ} (cs : List ℕ) (xs : List (ZMod m)) :
    abelianDot cs xs = modDot (cs.map (Nat.cast : ℕ → ZMod m)) xs := by
  induction cs generalizing xs with
  | nil => simp [abelianDot, modDot]
  | cons c cs ih =>
    cases xs with
    | nil => simp [abelianDot, modDot]
    | cons x xs =>
      simp only [List.map_cons, abelianDot, modDot, nsmul_eq_mul, ih]

/-- Decompose a finite `AddCommGroup A` into cyclic prime-power factors via
`AddCommGroup.equiv_directSum_zmod_of_finite` and solve `AbelianInput A` in polynomial time. -/
noncomputable def solveAbelian (A : Type) [AddCommGroup A] [Finite A]
    (q : AbelianInput A) : List A :=
  let h := AddCommGroup.equiv_directSum_zmod_of_finite (G := A)
  let ι := h.choose
  letI : Fintype ι := h.choose_spec.choose
  let p := h.choose_spec.choose_spec.choose
  let hp : ∀ i : ι, (p i).Prime := h.choose_spec.choose_spec.choose_spec.choose
  let e := h.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let φ : A ≃+ ⨁ i : ι, ZMod (p i ^ e i) :=
    h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.some
  letI : ∀ i : ι, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
  letI : DecidableEq ι := Classical.decEq ι
  let factorSol (i : ι) : List (ZMod (p i ^ e i)) :=
    modSolve (p i ^ e i)
      (q.1, q.2.map fun r ↦ (r.1.map (Nat.cast : ℕ → ZMod (p i ^ e i)), φ r.2 i))
  (List.range q.1).map fun j ↦
    φ.symm (DirectSum.mk (fun i : ι ↦ ZMod (p i ^ e i)) Finset.univ
      fun i ↦ (factorSol i.1).getD j 0)

theorem solveAbelian_correct (A : Type) [AddCommGroup A] [Finite A] (q : AbelianInput A)
    (hw : AbelianWidth q.1 q.2) (hsat : AbelianSatisfiable q.1 q.2) :
    (solveAbelian A q).length = q.1 ∧ AbelianHolds q.2 (solveAbelian A q) := by
  let h := AddCommGroup.equiv_directSum_zmod_of_finite (G := A)
  let ι := h.choose
  let _ : Fintype ι := h.choose_spec.choose
  let p := h.choose_spec.choose_spec.choose
  let hp : ∀ i : ι, (p i).Prime := h.choose_spec.choose_spec.choose_spec.choose
  let e := h.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let φ : A ≃+ ⨁ i : ι, ZMod (p i ^ e i) :=
    h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.some
  let _ : ∀ i : ι, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
  let _ : DecidableEq ι := Classical.decEq ι
  let q_i (i : ι) : ModInput (p i ^ e i) :=
    (q.1, q.2.map fun r ↦ (r.1.map (Nat.cast : ℕ → ZMod (p i ^ e i)), φ r.2 i))
  have hfactor (i : ι) :
      (modSolve (p i ^ e i) (q_i i)).length = q.1 ∧
        ModHolds (q_i i).2 (modSolve (p i ^ e i) (q_i i)) := by
    apply modSolve_correct (hp i) (q_i i)
    · intro r hr
      obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
      simp [q_i, hw r₀ hr₀]
    · obtain ⟨xs, hxs, hholds⟩ := hsat
      refine ⟨xs.map (fun a ↦ φ a i), by simp [q_i, hxs], ?_⟩
      intro r' hr'
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
      have hh := congrArg (fun d ↦ d i) (congrArg φ (hholds r hr))
      let πi : A →+ ZMod (p i ^ e i) :=
        (DirectSum.component ℕ ι _ i).toAddMonoidHom.comp φ.toAddMonoidHom
      have hπ : πi (abelianDot r.1 xs) = φ r.2 i := hh
      rw [abelianDot_map_hom, abelianDot_zmod] at hπ
      exact hπ
  refine ⟨by simp [solveAbelian], fun r hr ↦ ?_⟩
  apply φ.injective
  ext i
  let πi : A →+ ZMod (p i ^ e i) :=
    (DirectSum.component ℕ ι _ i).toAddMonoidHom.comp φ.toAddMonoidHom
  change πi (abelianDot r.1 (solveAbelian A q)) = φ r.2 i
  rw [abelianDot_map_hom, abelianDot_zmod]
  have hmap : (solveAbelian A q).map πi = modSolve (p i ^ e i) (q_i i) := by
    refine List.ext_getElem (by simp [solveAbelian, (hfactor i).1]) fun j h1 h2 ↦ ?_
    simp only [solveAbelian, List.map_map, List.getElem_map, List.getElem_range,
      Function.comp_apply, πi, AddMonoidHom.comp_apply]
    change (DirectSum.component ℕ ι (fun k ↦ ZMod (p k ^ e k)) i)
      (φ (φ.symm (DirectSum.mk (fun k : ι ↦ ZMod (p k ^ e k)) Finset.univ
        fun k ↦ (modSolve (p k.1 ^ e k.1) (q_i k.1)).getD j 0))) = _
    rw [φ.apply_symm_apply]
    change (DirectSum.mk (fun k : ι ↦ ZMod (p k ^ e k)) Finset.univ
      fun k ↦ (modSolve (p k.1 ^ e k.1) (q_i k.1)).getD j 0) i = _
    rw [DirectSum.mk_apply_of_mem (Finset.mem_univ i), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h2, Option.getD_some]
  rw [hmap]
  exact (hfactor i).2 _ (List.mem_map.mpr ⟨r, hr, rfl⟩)

/-- `solveAbelian` runs in polynomial time on a native multi-tape Turing machine. -/
theorem computableInPolyTime_solveAbelian (A : Type) [AddCommGroup A] [Finite A] :
    ComputableInPolyTime (solveAbelian A) (encAbelianInput A) (encList (encFinite A)) := by
  let h := AddCommGroup.equiv_directSum_zmod_of_finite (G := A)
  let ι := h.choose
  let _ : Fintype ι := h.choose_spec.choose
  let p := h.choose_spec.choose_spec.choose
  let hp : ∀ i : ι, (p i).Prime := h.choose_spec.choose_spec.choose_spec.choose
  let e := h.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let φ : A ≃+ ⨁ i : ι, ZMod (p i ^ e i) :=
    h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.some
  let _ : ∀ i : ι, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
  let _ : DecidableEq ι := Classical.decEq ι
  let factorSol (i : ι) (q : AbelianInput A) : List (ZMod (p i ^ e i)) :=
    modSolve (p i ^ e i)
      (q.1, q.2.map fun r ↦ (r.1.map (Nat.cast : ℕ → ZMod (p i ^ e i)), φ r.2 i))
  have hfactor_pt (i : ι) :
      ComputableInPolyTime (factorSol i) (encAbelianInput A) (encList (encZMod (p i ^ e i))) := by
    have hrow : ComputableInPolyTime
        (fun r : AbelianRow A ↦ (r.1.map (Nat.cast : ℕ → ZMod (p i ^ e i)), φ r.2 i))
        (encPair (encList encUnary) (encFinite A)) (encModRow (p i ^ e i)) :=
      ((ComputableInPolyTime.map (computableInPolyTime_natCastZMod (p i ^ e i))).comp
        (ComputableInPolyTime.fst (encList encUnary) (encFinite A))).prod
        ((ComputableInPolyTime.of_finite (fun a : A ↦ φ a i)).comp
          (ComputableInPolyTime.snd (encList encUnary) (encFinite A)))
    have hsys : ComputableInPolyTime
        (fun q : AbelianInput A ↦
          (q.1, q.2.map fun r ↦ (r.1.map (Nat.cast : ℕ → ZMod (p i ^ e i)), φ r.2 i)))
        (encAbelianInput A) (encModInput (p i ^ e i)) :=
      (ComputableInPolyTime.fst encUnary _).prod
        ((ComputableInPolyTime.map hrow).comp (ComputableInPolyTime.snd encUnary _))
    exact (computableInPolyTime_modSolve (p i ^ e i)).comp hsys
  have hget_pt (i : ι) :
      ComputableInPolyTime
        (fun p' : AbelianInput A × ℕ ↦ (factorSol i p'.1).getD p'.2 0)
        (encPair (encAbelianInput A) encUnary) (encZMod (p i ^ e i)) :=
    (ComputableInPolyTime.listGetD (0 : ZMod (p i ^ e i))).comp
      (((hfactor_pt i).comp (ComputableInPolyTime.fst (encAbelianInput A) encUnary)).prod
        (ComputableInPolyTime.snd (encAbelianInput A) encUnary))
  let tupleAt (q : AbelianInput A) (j : ℕ) : ∀ i : ι, ZMod (p i ^ e i) :=
    fun i ↦ (factorSol i q).getD j 0
  have hrecomb : ComputableInPolyTime
      (fun t : ∀ i : ι, ZMod (p i ^ e i) ↦
        φ.symm (DirectSum.mk (fun i : ι ↦ ZMod (p i ^ e i)) Finset.univ fun i ↦ t i.1))
      (encFinite (∀ i : ι, ZMod (p i ^ e i))) (encFinite A) := .of_finite _
  have htuple_sub : ∀ (s : List ι),
      ComputableInPolyTime
        (fun p' : AbelianInput A × ℕ ↦
          (fun i : ι ↦ if i ∈ s then (factorSol i p'.1).getD p'.2 0 else 0))
        (encPair (encAbelianInput A) encUnary) (encFinite (∀ i : ι, ZMod (p i ^ e i))) := by
    intro s
    induction s with
    | nil => exact .const (fun _ ↦ 0)
    | cons i₀ s ih =>
      have hupd : ComputableInPolyTime
          (fun z : ZMod (p i₀ ^ e i₀) × (∀ i : ι, ZMod (p i ^ e i)) ↦
            fun i : ι ↦ if h : i = i₀ then h ▸ z.1 else z.2 i)
          (encPair (encZMod (p i₀ ^ e i₀)) (encFinite (∀ i : ι, ZMod (p i ^ e i))))
          (encFinite (∀ i : ι, ZMod (p i ^ e i))) := .of_finite _
      have hcomp := hupd.comp ((hget_pt i₀).prod ih)
      refine hcomp.of_enc_eq fun p' ↦ ?_
      congr 1
      funext i
      by_cases h : i = i₀
      · subst h; simp
      · simp [h]
  have htuple : ComputableInPolyTime
      (fun p' : AbelianInput A × ℕ ↦ tupleAt p'.1 p'.2)
      (encPair (encAbelianInput A) encUnary) (encFinite (∀ i : ι, ZMod (p i ^ e i))) := by
    refine (htuple_sub (Finset.univ : Finset ι).toList).of_enc_eq fun p' ↦ ?_
    congr 1
    funext i
    simp [tupleAt]
  have hrange : ComputableInPolyTime (fun q : AbelianInput A ↦ List.range q.1)
      (encAbelianInput A) (encList encUnary) :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary _)
  let bodyFn (q : AbelianInput A) (j : ℕ) : A :=
    φ.symm (DirectSum.mk (fun i : ι ↦ ZMod (p i ^ e i)) Finset.univ
      fun i ↦ tupleAt q j i.1)
  have hbody : ComputableInPolyTime (fun p' : AbelianInput A × ℕ ↦ bodyFn p'.1 p'.2)
      (encPair (encAbelianInput A) encUnary) (encFinite A) :=
    hrecomb.comp htuple
  have hres := ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encFinite A)
    (f := bodyFn) hrange hbody
  have hfun : (fun q : AbelianInput A ↦
      (List.range q.1).map fun j ↦
        φ.symm (DirectSum.mk (fun i : ι ↦ ZMod (p i ^ e i)) Finset.univ
          fun i ↦ (factorSol i.1 q).getD j 0)) = solveAbelian A := by
    funext q
    unfold solveAbelian
    rfl
  rwa [hfun] at hres

end CslibFrontier.Complexity.AbelianLinearSystem
