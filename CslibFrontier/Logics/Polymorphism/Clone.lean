/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism
public import CslibFrontier.Logics.BooleanClone.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Lattice.Indexed

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# General-domain positive-arity clones, special polymorphisms, and absorption

A positive-arity clone on a domain `D` contains every coordinate projection and is closed under
superposition of positive-arity operations. This generalizes `Cslib.Logic.BooleanClone` from
`Bool` to an arbitrary domain `D` and links relational polymorphism sets
(`Cslib.Logic.IsPolymorphism`) directly to clone-theoretic operations used in the algebraic
theory of constraint satisfaction problems.

We also define the standard special polymorphism classes on an arbitrary domain (idempotent,
semilattice, binary commutative, majority, Mal'cev, near-unanimity, weak near-unanimity, cyclic,
and 3-edge operations), star and cyclic compositions of operations, and algebraic absorption of a
subset by an operation, proving their hierarchy, closure under clone composition, and preservation
under conjunction, variable substitution, and existential projection.

## Main definitions

* `Cslib.Logic.Clone`: positive-arity function clones on an arbitrary domain `D`.
* `Cslib.Logic.Clone.ofRelations`: polymorphism clone of an indexed family of relations.
* `Cslib.Logic.Clone.equivBooleanClone`: equivalence between `Clone Bool` and `BooleanClone`.
* `Cslib.Logic.IsIdempotentOp`, `Cslib.Logic.IsSemilatticeOp`, `Cslib.Logic.IsBinaryCommutativeOp`,
  `Cslib.Logic.IsMajorityOp`, `Cslib.Logic.IsMalcevOp`, `Cslib.Logic.IsNearUnanimityOp`,
  `Cslib.Logic.IsWeakNearUnanimityOp`, `Cslib.Logic.IsCyclicOp`, `Cslib.Logic.IsThreeEdgeOp`:
  standard equational classes of polymorphisms.
* `Cslib.Logic.starComp`, `Cslib.Logic.cyclicComp`: star and cyclic composition of operations.
* `Cslib.Logic.IsAbsorbingBy`: coordinatewise absorption of a subset by a positive-arity operation.

## Main results

* `Cslib.Logic.Clone.minor`, `Cslib.Logic.Clone.diagonal`: closure under variable identification,
  permutation, and dummy variables.
* `Cslib.Logic.isMajorityOp_isNearUnanimityOp`,
  `Cslib.Logic.isNearUnanimityOp_isWeakNearUnanimityOp`,
  `Cslib.Logic.isMajorityOp_isThreeEdgeOp`, `Cslib.Logic.isMalcevOp_isThreeEdgeOp`: implication
  hierarchy among special polymorphism classes.
* `Cslib.Logic.starComp_mem_clone`, `Cslib.Logic.cyclicComp_mem_clone`,
  `Cslib.Logic.starComp_isCyclicOp`, `Cslib.Logic.cyclicComp_isCyclicOp`: clone closure and
  cyclicity preservation of star and cyclic composition.
* `Cslib.Logic.isAbsorbingBy_starComp_left`, `Cslib.Logic.isAbsorbingBy_starComp_right`:
  simultaneous absorption witnessing via star composition.
* `Cslib.Logic.IsAbsorbingBy.iInter`, `Cslib.Logic.IsAbsorbingBy.substitute`,
  `Cslib.Logic.IsAbsorbingBy.project_of_mem`: preservation of absorption under primitive-positive
  constructions.
-/

public section

namespace Cslib.Logic

universe u v

/-! ### Positive-arity clones on arbitrary domains -/

/-- A clone of positive-arity operations on an arbitrary domain `D`. Nullary operations are
excluded, matching `BooleanClone`. -/
@[ext]
structure Clone (D : Type u) where
  /-- Operations of each arity. -/
  operations : (n : ℕ) → Set ((Fin n → D) → D)
  /-- There are no nullary operations. -/
  nullary : operations 0 = ∅
  /-- Every coordinate projection belongs to the clone. -/
  projection {n : ℕ} (i : Fin n) : (fun a => a i) ∈ operations n
  /-- Superposition of positive-arity operations belongs to the clone. -/
  comp {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {f : (Fin m → D) → D} {g : Fin m → (Fin n → D) → D}
    (hf : f ∈ operations m) (hg : ∀ i, g i ∈ operations n) :
    (fun a => f (fun i => g i a)) ∈ operations n

namespace Clone

variable {D E : Type*}

/-- Every operation in a positive-arity clone has positive arity. -/
theorem arity_pos (C : Clone D) {n : ℕ} {f : (Fin n → D) → D} (hf : f ∈ C.operations n) :
    0 < n := by
  cases n with
  | zero => simp only [C.nullary, Set.mem_empty_iff_false] at hf
  | succ n => exact Nat.succ_pos n

/-- Identifying, permuting, or adding dummy variables preserves clone membership. -/
theorem minor (C : Clone D) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {f : (Fin m → D) → D} (hf : f ∈ C.operations m) (p : Fin m → Fin n) :
    (fun a => f (a ∘ p)) ∈ C.operations n :=
  C.comp hm hn hf (fun i => C.projection (p i))

/-- Identifying all arguments of an operation yields a unary operation in the clone. -/
theorem diagonal (C : Clone D) {n : ℕ} (hn : 0 < n) {f : (Fin n → D) → D}
    (hf : f ∈ C.operations n) :
    (fun a : Fin 1 → D => f (fun _ => a 0)) ∈ C.operations 1 :=
  C.minor hn (by decide) hf (fun _ => 0)

/-- The positive-arity polymorphism clone of an arbitrary indexed family of relations on `D`. -/
@[expose] def ofRelations {Rel : Type*} {I : Rel → Type*}
    (R : ∀ r, Set (I r → D)) : Clone D where
  operations n := {f | 0 < n ∧ ∀ r, IsPolymorphism f (R r)}
  nullary := by ext f; simp
  projection i := ⟨lt_of_le_of_lt (Nat.zero_le _) i.isLt,
    fun r => isPolymorphism_projection i (R r)⟩
  comp _ hn _ _ hf hg := ⟨hn, fun r => (hf.2 r).comp (fun i => (hg i).2 r)⟩

/-- Transport a clone along an equivalence of domains. -/
@[expose] def mapEquiv (C : Clone D) (e : D ≃ E) : Clone E where
  operations n := {f | (fun a => e.symm (f (fun i => e (a i)))) ∈ C.operations n}
  nullary := by ext f; simp [C.nullary]
  projection i := by
    change (fun a : Fin _ → D => e.symm (e (a i))) ∈ C.operations _
    simpa only [Equiv.symm_apply_apply] using C.projection i
  comp := fun {m n} hm hn {f g} hf hg => by
    change (fun a => e.symm (f (fun i => g i (fun j => e (a j))))) ∈ C.operations _
    have h := C.comp hm hn hf hg
    convert h using 1
    funext a
    congr 1
    congr 1
    funext i
    exact (e.apply_symm_apply _).symm

/-- Equivalence between `Clone Bool` and `BooleanClone`. -/
@[expose] def equivBooleanClone : Clone Bool ≃ BooleanClone where
  toFun C := ⟨C.operations, C.nullary, C.projection, C.comp⟩
  invFun C := ⟨C.operations, C.nullary, C.projection, C.comp⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Clone

/-! ### Standard equational classes of polymorphisms -/

section SpecialOps

variable {D : Type*}

/-- Cyclic shift `(0 1 ... n-1)` on `Fin n`. -/
@[expose] def cycShift {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩

/-- An operation is idempotent if `f(x, ..., x) = x` for all `x`. -/
@[expose] def IsIdempotentOp {n : ℕ} (f : (Fin n → D) → D) : Prop :=
  ∀ x : D, f (fun _ => x) = x

/-- A binary operation is commutative if `f(x, y) = f(y, x)`. -/
@[expose] def IsBinaryCommutativeOp (f : (Fin 2 → D) → D) : Prop :=
  ∀ x y : D, f ![x, y] = f ![y, x]

/-- A binary operation is a semilattice operation if it is idempotent, commutative, and
associative. -/
@[expose] def IsSemilatticeOp (f : (Fin 2 → D) → D) : Prop :=
  (∀ x : D, f ![x, x] = x) ∧
  (∀ x y : D, f ![x, y] = f ![y, x]) ∧
  (∀ x y z : D, f ![f ![x, y], z] = f ![x, f ![y, z]])

/-- A ternary operation is a majority operation if `f(x, x, y) = f(x, y, x) = f(y, x, x) = x`. -/
@[expose] def IsMajorityOp (m : (Fin 3 → D) → D) : Prop :=
  ∀ x y : D, m ![x, x, y] = x ∧ m ![x, y, x] = x ∧ m ![y, x, x] = x

/-- A ternary operation is a Mal'cev operation if `p(y, x, x) = y` and `p(x, x, y) = y`. -/
@[expose] def IsMalcevOp (p : (Fin 3 → D) → D) : Prop :=
  ∀ x y : D, p ![y, x, x] = y ∧ p ![x, x, y] = y

/-- An operation of arity `n ≥ 3` is a near-unanimity (NU) operation if any `n - 1` equal inputs
determine the output. -/
@[expose] def IsNearUnanimityOp {n : ℕ} (f : (Fin n → D) → D) : Prop :=
  3 ≤ n ∧ ∀ (x y : D) (i : Fin n), f (Function.update (fun _ => x) i y) = x

/-- An operation is a weak near-unanimity (WNU) operation if it is idempotent and
`f(y, x, ..., x) = f(x, y, x, ..., x) = ... = f(x, ..., x, y)`. -/
@[expose] def IsWeakNearUnanimityOp {n : ℕ} (f : (Fin n → D) → D) : Prop :=
  IsIdempotentOp f ∧
  ∀ (x y : D) (i j : Fin n),
    f (Function.update (fun _ => x) i y) = f (Function.update (fun _ => x) j y)

/-- An operation is cyclic if it is invariant under cyclic shifts of its arguments. -/
@[expose] def IsCyclicOp {n : ℕ} (f : (Fin n → D) → D) : Prop :=
  ∀ x : Fin n → D, f x = f (fun i => x (cycShift i))

/-- A 4-ary operation is a 3-edge operation if
`e(y, y, x, x) = e(y, x, y, x) = e(x, x, x, y) = x`. -/
@[expose] def IsThreeEdgeOp (e : (Fin 4 → D) → D) : Prop :=
  ∀ x y : D, e ![y, y, x, x] = x ∧ e ![y, x, y, x] = x ∧ e ![x, x, x, y] = x

/-- Every majority operation is idempotent. -/
theorem isMajorityOp_isIdempotentOp {m : (Fin 3 → D) → D} (hm : IsMajorityOp m) :
    IsIdempotentOp m := fun x => by
  have h : (fun _ : Fin 3 => x) = ![x, x, x] := by ext i; fin_cases i <;> rfl
  rw [h]; exact (hm x x).1

/-- Every Mal'cev operation is idempotent. -/
theorem isMalcevOp_isIdempotentOp {p : (Fin 3 → D) → D} (hp : IsMalcevOp p) :
    IsIdempotentOp p := fun x => by
  have h : (fun _ : Fin 3 => x) = ![x, x, x] := by ext i; fin_cases i <;> rfl
  rw [h]; exact (hp x x).1

/-- Every majority operation is a ternary near-unanimity operation. -/
theorem isMajorityOp_isNearUnanimityOp {m : (Fin 3 → D) → D} (hm : IsMajorityOp m) :
    IsNearUnanimityOp m := by
  refine ⟨le_rfl, fun x y i => ?_⟩
  fin_cases i
  · convert (hm x y).2.2 using 1; congr 1; ext j; fin_cases j <;> simp
  · convert (hm x y).2.1 using 1; congr 1; ext j; fin_cases j <;> simp
  · convert (hm x y).1 using 1; congr 1; ext j; fin_cases j <;> simp

/-- Every near-unanimity operation is a weak near-unanimity operation. -/
theorem isNearUnanimityOp_isWeakNearUnanimityOp {n : ℕ} {f : (Fin n → D) → D}
    (hf : IsNearUnanimityOp f) : IsWeakNearUnanimityOp f := by
  refine ⟨fun x => ?_, fun x y i j => (hf.2 x y i).trans (hf.2 x y j).symm⟩
  have h0 : 0 < n := by have := hf.1; omega
  have heq : Function.update (fun _ : Fin n => x) ⟨0, h0⟩ x = fun _ => x := by
    funext k; by_cases hk : k = ⟨0, h0⟩ <;> simp [hk]
  rw [← heq]; exact hf.2 x x ⟨0, h0⟩

/-- Every majority operation induces a 3-edge operation via `e(x, y, z, w) = m(y, z, w)`. -/
theorem isMajorityOp_isThreeEdgeOp {m : (Fin 3 → D) → D} (hm : IsMajorityOp m) :
    IsThreeEdgeOp (fun u : Fin 4 → D => m ![u 1, u 2, u 3]) := fun x y =>
  ⟨(hm x y).2.2, (hm x y).2.1, (hm x y).1⟩

/-- Every Mal'cev operation induces a 3-edge operation via `e(x, y, z, w) = p(y, x, z)`. -/
theorem isMalcevOp_isThreeEdgeOp {p : (Fin 3 → D) → D} (hp : IsMalcevOp p) :
    IsThreeEdgeOp (fun u : Fin 4 → D => p ![u 1, u 0, u 2]) := fun x y =>
  ⟨(hp y x).2, (hp y x).1, (hp x x).1⟩

/-! ### Star and cyclic compositions -/

/-- Star composition `t * s` of a `p`-ary operation `t` and a `q`-ary operation `s`, yielding a
`(p * q)`-ary operation. -/
@[expose] def starComp {p q : ℕ} (t : (Fin p → D) → D) (s : (Fin q → D) → D) :
    (Fin (p * q) → D) → D :=
  fun x => t fun i : Fin p => s fun j : Fin q =>
    x ⟨j.1 * p + i.1, by
      calc j.1 * p + i.1 < j.1 * p + p := Nat.add_lt_add_left i.2 _
        _ = (j.1 + 1) * p := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ q * p := Nat.mul_le_mul_right p j.2
        _ = p * q := Nat.mul_comm q p⟩

/-- Cyclic composition of two `n`-ary operations `t` and `s`:
`(cyclicComp t s)(x) = t(s(x), s(shift x), ..., s(shift^{n-1} x))`. -/
@[expose] def cyclicComp {n : ℕ} (t s : (Fin n → D) → D) : (Fin n → D) → D :=
  fun x => t fun i : Fin n => s fun j : Fin n =>
    x ⟨(i.1 + j.1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩

/-- Any clone is closed under star composition. -/
theorem starComp_mem_clone {C : Clone D} {p q : ℕ}
    {t : (Fin p → D) → D} {s : (Fin q → D) → D}
    (ht : t ∈ C.operations p) (hs : s ∈ C.operations q) :
    starComp t s ∈ C.operations (p * q) := by
  have hp : 0 < p := C.arity_pos ht
  have hq : 0 < q := C.arity_pos hs
  have hpq : 0 < p * q := Nat.mul_pos hp hq
  exact C.comp hp hpq (f := t) ht fun i => C.minor hq hpq hs fun j =>
    ⟨j.1 * p + i.1, by
      calc j.1 * p + i.1 < j.1 * p + p := Nat.add_lt_add_left i.2 _
        _ = (j.1 + 1) * p := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ q * p := Nat.mul_le_mul_right p j.2
        _ = p * q := Nat.mul_comm q p⟩

/-- Any clone is closed under cyclic composition. -/
theorem cyclicComp_mem_clone {C : Clone D} {n : ℕ}
    {t s : (Fin n → D) → D} (ht : t ∈ C.operations n) (hs : s ∈ C.operations n) :
    cyclicComp t s ∈ C.operations n := by
  have hn : 0 < n := C.arity_pos ht
  exact C.comp hn hn (f := t) ht fun i => C.minor hn hn hs fun j =>
    ⟨(i.1 + j.1) % n, Nat.mod_lt _ hn⟩

/-- Star composition of two cyclic operations is cyclic. -/
theorem starComp_isCyclicOp {p q : ℕ} {t : (Fin p → D) → D} {s : (Fin q → D) → D}
    (ht : IsCyclicOp t) (hs : IsCyclicOp s) : IsCyclicOp (starComp t s) := by
  intro x
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact congrArg t (funext fun i => i.elim0)
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact congrArg t (funext fun _ => congrArg s (funext fun j => j.elim0))
    · have hpq : 0 < p * q := Nat.mul_pos hp hq
      calc starComp t s x
          = t (fun i : Fin p => s (fun j : Fin q => x ⟨j.1 * p + i.1, _⟩)) := rfl
        _ = t (fun i : Fin p =>
              s (fun j : Fin q => x ⟨j.1 * p + (cycShift i).1, _⟩)) := ht _
        _ = t (fun i : Fin p =>
              s (fun j : Fin q => x (cycShift ⟨j.1 * p + i.1, _⟩))) := by
            congr 1; funext i
            by_cases hi : i.1 + 1 < p
            · congr 1; funext j; congr 1; apply Fin.ext
              dsimp only [cycShift]
              rw [Nat.mod_eq_of_lt hi,
                Nat.mod_eq_of_lt (show j.1 * p + i.1 + 1 < p * q by nlinarith [j.2])]
              omega
            · have hi_eq : i.1 + 1 = p := by have := i.2; omega
              have hci : (cycShift i).1 = 0 := by
                dsimp only [cycShift]; rw [hi_eq, Nat.mod_self]
              rw [hs (fun j : Fin q => x ⟨j.1 * p + (cycShift i).1, _⟩)]
              congr 1; funext j; congr 1; apply Fin.ext
              dsimp only [cycShift]
              rw [hi_eq, Nat.mod_self, Nat.add_zero]
              by_cases hj : j.1 + 1 < q
              · rw [Nat.mod_eq_of_lt hj]
                have hlt : j.1 * p + i.1 + 1 < p * q := by nlinarith [j.2]
                rw [Nat.mod_eq_of_lt hlt]
                calc (j.1 + 1) * p = j.1 * p + p := by rw [Nat.add_mul, Nat.one_mul]
                  _ = j.1 * p + i.1 + 1 := by omega
              · have hj_eq : j.1 + 1 = q := by have := j.2; omega
                rw [hj_eq, Nat.mod_self, Nat.zero_mul]
                have hfull : j.1 * p + i.1 + 1 = p * q := by nlinarith
                rw [hfull, Nat.mod_self]

/-- Cyclic composition with a cyclic outer operation is cyclic. -/
theorem cyclicComp_isCyclicOp {n : ℕ} {t s : (Fin n → D) → D}
    (ht : IsCyclicOp t) : IsCyclicOp (cyclicComp t s) := by
  intro x
  cases n with
  | zero => exact congrArg t (funext fun i => i.elim0)
  | succ m =>
    have hn : 0 < m + 1 := Nat.succ_pos m
    calc cyclicComp t s x
        = t (fun i : Fin (m + 1) => s (fun j : Fin (m + 1) =>
            x ⟨(i.1 + j.1) % (m + 1), Nat.mod_lt _ hn⟩)) := rfl
      _ = t (fun i : Fin (m + 1) => s (fun j : Fin (m + 1) =>
            x ⟨((cycShift i).1 + j.1) % (m + 1), Nat.mod_lt _ hn⟩)) := ht _
      _ = t (fun i : Fin (m + 1) => s (fun j : Fin (m + 1) =>
            x (cycShift ⟨(i.1 + j.1) % (m + 1), Nat.mod_lt _ hn⟩))) := by
          congr 1; funext i; congr 1; funext j; congr 1; apply Fin.ext
          dsimp only [cycShift]
          rw [Nat.mod_add_mod, Nat.mod_add_mod]
          congr 1; omega

/-! ### Algebraic absorption and primitive-positive preservation -/

/-- A subset `B ⊆ D` is absorbed by an `n`-ary operation `f` if `f(x) ∈ B` whenever at most one
coordinate of `x` lies outside `B`. -/
@[expose] def IsAbsorbingBy (B : Set D) {n : ℕ} (f : (Fin n → D) → D) : Prop :=
  ∀ x : Fin n → D, (∀ i j : Fin n, i ≠ j → x i ∈ B ∨ x j ∈ B) → f x ∈ B

/-- Star composition `t * s` inherits absorption from the outer operation `t` whenever `B` is
closed under `s`. -/
theorem isAbsorbingBy_starComp_left {B : Set D} {p q : ℕ}
    {t : (Fin p → D) → D} {s : (Fin q → D) → D}
    (ht : IsAbsorbingBy B t)
    (hs_sub : ∀ x : Fin q → D, (∀ j, x j ∈ B) → s x ∈ B) :
    IsAbsorbingBy B (starComp t s) := by
  intro x hx
  refine ht _ fun i₁ i₂ hi => ?_
  by_cases h1 : ∀ j : Fin q, x ⟨j.1 * p + i₁.1, by nlinarith [i₁.2, j.2]⟩ ∈ B
  · exact Or.inl (hs_sub _ h1)
  · push Not at h1
    obtain ⟨j₁, hj₁⟩ := h1
    refine Or.inr (hs_sub _ fun j₂ => ?_)
    have hne : (⟨j₁.1 * p + i₁.1, by nlinarith [i₁.2, j₁.2]⟩ : Fin (p * q)) ≠
        ⟨j₂.1 * p + i₂.1, by nlinarith [i₂.2, j₂.2]⟩ := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp at hval
      have hmod := congrArg (· % p) hval
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt i₁.2, Nat.mod_eq_of_lt i₂.2] at hmod
      exact hi (Fin.ext hmod)
    exact (hx _ _ hne).resolve_left hj₁

/-- Star composition `t * s` inherits absorption from the inner operation `s` whenever `B` is
closed under `t`. -/
theorem isAbsorbingBy_starComp_right {B : Set D} {p q : ℕ}
    {t : (Fin p → D) → D} {s : (Fin q → D) → D}
    (ht_sub : ∀ x : Fin p → D, (∀ i, x i ∈ B) → t x ∈ B)
    (hs : IsAbsorbingBy B s) :
    IsAbsorbingBy B (starComp t s) := by
  intro x hx
  refine ht_sub _ fun i => hs _ fun j₁ j₂ hj => ?_
  have hne : (⟨j₁.1 * p + i.1, by nlinarith [i.2, j₁.2]⟩ : Fin (p * q)) ≠
      ⟨j₂.1 * p + i.1, by nlinarith [i.2, j₂.2]⟩ := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp at hval
    have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
    have hmul : j₁.1 * p = j₂.1 * p := Nat.add_right_cancel hval
    exact hj (Fin.ext (Nat.eq_of_mul_eq_mul_right hp hmul))
  exact hx _ _ hne

/-- Coordinatewise lifting of an operation `f` to `I → D`. -/
@[expose] def liftOp (I : Type*) {n : ℕ} (f : (Fin n → D) → D) :
    (Fin n → I → D) → (I → D) :=
  fun a i => f (fun j => a j i)

/-- Absorption of a family of relations by the same operation passes to their intersection. -/
theorem IsAbsorbingBy.iInter {I K : Type*} {n : ℕ} {f : (Fin n → D) → D}
    {R : K → Set (I → D)} (h : ∀ k, IsAbsorbingBy (R k) (liftOp I f)) :
    IsAbsorbingBy (⋂ k, R k) (liftOp I f) := by
  intro a ha
  refine Set.mem_iInter.mpr fun k => h k a fun i j hij => ?_
  exact (ha i j hij).imp (fun hi => Set.mem_iInter.mp hi k) (fun hj => Set.mem_iInter.mp hj k)

/-- Absorption is preserved under variable substitution. -/
theorem IsAbsorbingBy.substitute {I K : Type*} {n : ℕ} {f : (Fin n → D) → D}
    {R : Set (I → D)} (h : IsAbsorbingBy R (liftOp I f)) (p : I → K) :
    IsAbsorbingBy {a : K → D | a ∘ p ∈ R} (liftOp K f) :=
  fun a ha => h (fun j => a j ∘ p) ha

/-- Absorption passes to existential coordinate projections on tuples lying in the projection of
the ambient relation `R`: if `f` absorbs `S ⊆ R` and preserves `R`, and at most one input tuple
lies outside `proj_p S` while all input tuples lie in `proj_p R`, then `f(a) ∈ proj_p S`. -/
theorem IsAbsorbingBy.project_of_mem {I K : Type*} {n : ℕ} {f : (Fin n → D) → D}
    {S R : Set (I → D)} (hS : IsAbsorbingBy S (liftOp I f))
    (p : K → I) {a : Fin n → K → D}
    (haR : ∀ j : Fin n, ∃ b ∈ R, b ∘ p = a j)
    (haS : ∀ i j : Fin n, i ≠ j →
      (∃ b ∈ S, b ∘ p = a i) ∨ (∃ b ∈ S, b ∘ p = a j)) :
    ∃ b ∈ S, b ∘ p = liftOp K f a := by
  classical
  have hex : ∀ j : Fin n, ∃ b : I → D, b ∘ p = a j ∧ ((∃ c ∈ S, c ∘ p = a j) → b ∈ S) := fun j => by
    by_cases h : ∃ c ∈ S, c ∘ p = a j
    · obtain ⟨c, hcS, hce⟩ := h
      exact ⟨c, hce, fun _ => hcS⟩
    · obtain ⟨b, _, hbe⟩ := haR j
      exact ⟨b, hbe, fun h' => (h h').elim⟩
  choose b hb_eq hbS using hex
  refine ⟨liftOp I f b, hS b fun i j hij => (haS i j hij).imp (hbS i) (hbS j), ?_⟩
  funext k
  exact congrArg f (funext fun j => congrFun (hb_eq j) k)

end SpecialOps

end Cslib.Logic
