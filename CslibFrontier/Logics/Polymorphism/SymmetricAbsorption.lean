module

public import CslibFrontier.Logics.Polymorphism.SymmetricAlgebra
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Absorption and Linkedness for Symmetric-Operation Algebras

This module formalizes term absorption (`IsAbsorbingInBy`, `IsAbsorbingBy`, `IsAbsorbing`),
binary and ternary absorption-freeness (`IsBinAbsFree`, `IsAbsFree23`), relational composition and
linkedness (`relComp`, `IsSubdirect`, `IsLinked`), and the absorption theorem for finite
idempotent algebras with symmetric operations of all positive arities.

## Main definitions

- `CslibFrontier.Logics.Polymorphism.IsAbsorbingInBy`, `IsAbsorbingBy`, `IsAbsorbing`: `k`-ary
  term absorption inside a `SymAlg`.
- `CslibFrontier.Logics.Polymorphism.IsBinAbsFree`, `IsAbsFree23`: absence of proper binary (and
  ternary) absorbing subalgebras.
- `CslibFrontier.Logics.Polymorphism.relComp`, `relRev`, `relPow`, `IsSubdirect`, `IsLinked`,
  `linkedCongL`, `linkedCongR`: relational composition, linkedness, and linkedness congruences.

## Main results

- `CslibFrontier.Logics.Polymorphism.left_center_ternary_absorbing_of_no_binabs`: every proper
  nonempty left center of a subdirect relation into a binary-absorption-free algebra is ternary
  absorbing.
- `CslibFrontier.Logics.Polymorphism.subdirect_linked_eq_univ`: every linked subdirect relation
  between finite `IsAbsFree23` algebras is universal.
- `CslibFrontier.Logics.Polymorphism.IsAbsFree23.prod`, `IsAbsFree23.pi`: finite products preserve
  binary and ternary absorption-freeness.
-/

public section

namespace CslibFrontier.Logics.Polymorphism

universe u v w

/-! ### Absorption Definitions and Basic Properties -/

/-- `B` absorbs `Q` via the `k`-ary term `t` inside `A`. -/
@[expose] def IsAbsorbingInBy {α : Type u} {k : ℕ} (A : SymAlg α) (t : SymTerm k)
    (B Q : Set α) : Prop :=
  IsSubalg A B ∧ IsSubalg A Q ∧ B ⊆ Q ∧
    ∀ (x : Fin k → α) (j : Fin k), (∀ i, x i ∈ Q) → (∀ i ≠ j, x i ∈ B) → t.eval A x ∈ B

/-- `B` absorbs `A` via the `k`-ary term `t`. -/
@[expose] def IsAbsorbingBy {α : Type u} {k : ℕ} (A : SymAlg α) (t : SymTerm k) (B : Set α) :
    Prop :=
  IsAbsorbingInBy A t B Set.univ

/-- `B` is a `k`-ary absorbing subuniverse of `A`. -/
@[expose] def IsAbsorbing {α : Type u} (A : SymAlg α) (k : ℕ) (B : Set α) : Prop :=
  ∃ t : SymTerm k, IsAbsorbingBy A t B

/-- `A` has no nonempty proper binary absorbing subuniverse. -/
@[expose] def IsBinAbsFree {α : Type u} (A : SymAlg α) : Prop :=
  ∀ B : Set α, B.Nonempty → B ≠ Set.univ → ¬ IsAbsorbing A 2 B

/-- `A` has no nonempty proper binary or ternary absorbing subuniverse. -/
@[expose] def IsAbsFree23 {α : Type u} (A : SymAlg α) : Prop :=
  ∀ k : ℕ, k = 2 ∨ k = 3 → ∀ B : Set α, B.Nonempty → B ≠ Set.univ → ¬ IsAbsorbing A k B

lemma IsAbsFree23.isBinAbsFree {α : Type u} {A : SymAlg α} (hA : IsAbsFree23 A) :
    IsBinAbsFree A :=
  hA 2 (Or.inl rfl)

lemma IsAbsorbingBy.preimage {α : Type u} {β : Type v} {A : SymAlg α} {B : SymAlg β}
    (f : SymHom A B) {k : ℕ} {t : SymTerm k} {S : Set β} (hS : IsAbsorbingBy B t S) :
    IsAbsorbingBy A t (f.toFun ⁻¹' S) := by
  refine ⟨f.isSubalg_preimage hS.1, isSubalg_univ A, Set.subset_univ _, ?_⟩
  intro x j _ hx
  change f.toFun (t.eval A x) ∈ S
  rw [f.map_eval]
  exact hS.2.2.2 (f.toFun ∘ x) j (fun _ ↦ trivial) hx

lemma IsAbsorbingBy.image {α : Type u} {β : Type v} {A : SymAlg α} {B : SymAlg β}
    (f : SymHom A B) (hf : Function.Surjective f.toFun)
    {k : ℕ} {t : SymTerm k} {S : Set α} (hS : IsAbsorbingBy A t S) :
    IsAbsorbingBy B t (f.toFun '' S) := by
  refine ⟨f.isSubalg_image hS.1, isSubalg_univ B, Set.subset_univ _, ?_⟩
  intro y j _ hy
  have hex : ∀ i : Fin k, ∃ a : α, f.toFun a = y i ∧ (i ≠ j → a ∈ S) := by
    intro i
    by_cases hi : i = j
    · obtain ⟨a, ha⟩ := hf (y i)
      exact ⟨a, ha, fun h ↦ (h hi).elim⟩
    · obtain ⟨a, haS, haf⟩ := hy i hi
      exact ⟨a, haf, fun _ ↦ haS⟩
  choose a haf haS using hex
  refine ⟨t.eval A a, hS.2.2.2 a j (fun _ ↦ trivial) haS, ?_⟩
  rw [f.map_eval]
  congr 1; funext i; exact haf i

lemma IsAbsorbingInBy.inter {α : Type u} {A : SymAlg α} {k : ℕ} {t : SymTerm k}
    {B₁ B₂ Q : Set α} (h₁ : IsAbsorbingInBy A t B₁ Q) (h₂ : IsAbsorbingInBy A t B₂ Q) :
    IsAbsorbingInBy A t (B₁ ∩ B₂) Q :=
  ⟨h₁.1.inter h₂.1, h₁.2.1, Set.inter_subset_left.trans h₁.2.2.1,
    fun x j hxQ hxB ↦ ⟨h₁.2.2.2 x j hxQ (fun i hi ↦ (hxB i hi).1),
      h₂.2.2.2 x j hxQ (fun i hi ↦ (hxB i hi).2)⟩⟩

lemma isAbsorbingInBy_iInter {α : Type u} {ι : Sort*} {A : SymAlg α} {k : ℕ} {t : SymTerm k}
    {B : ι → Set α} {Q : Set α} (hQ : IsSubalg A Q) (hB : ∀ i, IsAbsorbingInBy A t (B i) Q)
    (hne : Nonempty ι) :
    IsAbsorbingInBy A t (⋂ i, B i) Q := by
  obtain ⟨i₀⟩ := hne
  refine ⟨isSubalg_iInter (fun i ↦ (hB i).1), hQ,
    (Set.iInter_subset B i₀).trans (hB i₀).2.2.1, ?_⟩
  intro x j hxQ hxB
  rw [Set.mem_iInter]
  intro i
  exact (hB i).2.2.2 x j hxQ (fun l hl ↦ (Set.mem_iInter.1 (hxB l hl)) i)

lemma IsBinAbsFree.of_surj {α : Type u} {β : Type v} {A : SymAlg α} {B : SymAlg β}
    (f : SymHom A B) (hf : Function.Surjective f.toFun) (hA : IsBinAbsFree A) :
    IsBinAbsFree B := by
  intro S hSne hSneU ⟨t, ht⟩
  have hpreNe : (f.toFun ⁻¹' S).Nonempty := by
    obtain ⟨b, hb⟩ := hSne
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨a, hb⟩
  have hpreNeU : f.toFun ⁻¹' S ≠ Set.univ := by
    intro hU
    apply hSneU
    ext b
    simp only [Set.mem_univ, iff_true]
    obtain ⟨a, rfl⟩ := hf b
    have : a ∈ f.toFun ⁻¹' S := by rw [hU]; trivial
    exact this
  exact hA (f.toFun ⁻¹' S) hpreNe hpreNeU ⟨t, ht.preimage f⟩

lemma IsAbsFree23.of_surj {α : Type u} {β : Type v} {A : SymAlg α} {B : SymAlg β}
    (f : SymHom A B) (hf : Function.Surjective f.toFun) (hA : IsAbsFree23 A) :
    IsAbsFree23 B := by
  intro k hk S hSne hSneU ⟨t, ht⟩
  have hpreNe : (f.toFun ⁻¹' S).Nonempty := by
    obtain ⟨b, hb⟩ := hSne
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨a, hb⟩
  have hpreNeU : f.toFun ⁻¹' S ≠ Set.univ := by
    intro hU
    apply hSneU
    ext b
    simp only [Set.mem_univ, iff_true]
    obtain ⟨a, rfl⟩ := hf b
    have : a ∈ f.toFun ⁻¹' S := by rw [hU]; trivial
    exact this
  exact hA k hk (f.toFun ⁻¹' S) hpreNe hpreNeU ⟨t, ht.preimage f⟩

lemma IsAbsFree23.of_subsingleton {α : Type u} [Subsingleton α] (A : SymAlg α) :
    IsAbsFree23 A := by
  intro _ _ B ⟨b, hb⟩ hneU _
  apply hneU
  ext a
  simp only [Set.mem_univ, iff_true]
  rwa [Subsingleton.elim a b]

/-- Subalgebra generated by a set `G ⊆ α`. -/
inductive Subgen {α : Type u} (A : SymAlg α) (G : Set α) : α → Prop
  | mem {x : α} (hx : x ∈ G) : Subgen A G x
  | op {r : ℕ} (hr : 0 < r) {x : Fin r → α} (hx : ∀ i, Subgen A G (x i)) :
      Subgen A G (A.op r hr x)

lemma Subgen.eval {α : Type u} {A : SymAlg α} {G : Set α} {k : ℕ}
    (t : SymTerm k) {x : Fin k → α} (hx : ∀ i, Subgen A G (x i)) :
    Subgen A G (t.eval A x) := by
  induction t with
  | var i => exact hx i
  | op r hr args ih => exact Subgen.op hr (fun j ↦ ih j)

lemma Subgen.op2 {α : Type u} {A : SymAlg α} {G : Set α} {a b : α}
    (ha : Subgen A G a) (hb : Subgen A G b) : Subgen A G (A.op2 a b) := by
  have h := Subgen.eval (SymTerm.op2 (.var 0) (.var 1)) (x := ![a, b]) (fun i ↦ by
    fin_cases i
    · exact ha
    · exact hb)
  simpa [SymTerm.eval_op2, SymTerm.eval_var] using h

/-- Complete binary tree term of arity `2^n` built from `g₂`. -/
private def binTree : (n : ℕ) → SymTerm (2 ^ n)
  | 0 => .var ⟨0, by decide⟩
  | n + 1 =>
    let half := 2 ^ n
    have hmul : 2 ^ (n + 1) = half + half := by
      change 2 ^ (n + 1) = 2 ^ n + 2 ^ n; ring
    let left : SymTerm (2 ^ (n + 1)) :=
      (binTree n).subst (fun i ↦ .var ⟨i.1, by omega⟩)
    let right : SymTerm (2 ^ (n + 1)) :=
      (binTree n).subst (fun i ↦ .var ⟨half + i.1, by omega⟩)
    SymTerm.op2 left right

/-! ### Left-Center Ternary Absorption Theorem -/

/-- If `B` is binary-absorption-free and `R ⊆ α × β` is a subdirect subalgebra whose left center
`C = {a | ∀ b, (a, b) ∈ R}` is nonempty and proper, then `C` is ternary absorbing in `A`. -/
theorem left_center_ternary_absorbing_of_no_binabs {α : Type u} {β : Type v}
    [Finite α] {A : SymAlg α} {B : SymAlg β}
    (hB : IsBinAbsFree B) {R : Set (α × β)} (hR : IsSubalg (A.prod B) R)
    (hR1 : ∀ a : α, ∃ b : β, (a, b) ∈ R)
    (hCne : {a : α | ∀ b : β, (a, b) ∈ R}.Nonempty)
    (hCneU : {a : α | ∀ b : β, (a, b) ∈ R} ≠ Set.univ) :
    IsAbsorbing A 3 {a : α | ∀ b : β, (a, b) ∈ R} := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let C : Set α := {a : α | ∀ b : β, (a, b) ∈ R}
  have hCsub : IsSubalg A C := IsSubalg.mk fun {r} hr x hx b ↦ by
    have h := hR.op_mem hr (fun i ↦ (x i, b)) (fun i ↦ hx i b)
    rw [SymAlg.prod_op] at h
    change (A.op r hr x, B.op r hr (fun _ ↦ b)) ∈ R at h
    rwa [B.op_idem] at h
  let D : α → Set β := fun a ↦ {b : β | (a, b) ∈ R}
  have hDsub : ∀ a : α, IsSubalg B (D a) := fun a ↦ IsSubalg.mk fun {r} hr y hy ↦ by
    have h := hR.op_mem hr (fun i ↦ (a, y i)) hy
    rw [SymAlg.prod_op] at h
    change (A.op r hr (fun _ ↦ a), B.op r hr y) ∈ R at h
    rwa [A.op_idem] at h
  have hDne : ∀ a : α, (D a).Nonempty := hR1
  have hDneU : ∀ a : α, a ∉ C → D a ≠ Set.univ := by
    intro a ha hU
    apply ha
    intro b
    have : b ∈ D a := by rw [hU]; trivial
    exact this
  let Egen : α → Set (α × α) := fun a ↦ (C ×ˢ C) ∪ (C ×ˢ {a}) ∪ ({a} ×ˢ C)
  have hSubgen_term : ∀ (a u v : α), Subgen (A.prod A) (Egen a) (u, v) →
      ∃ f : SymTerm 2,
        (∀ x y : β, y ∈ D a → (u, f.eval B ![x, y]) ∈ R) ∧
        (∀ x y : β, x ∈ D a → (v, f.eval B ![x, y]) ∈ R) := by
    intro a u v huv
    generalize hp : (u, v) = p at huv
    induction huv generalizing u v with
    | mem hx =>
      subst hp
      rcases hx with (⟨huC, hvC⟩ | ⟨huC, rfl⟩) | ⟨rfl, hvC⟩
      · refine ⟨.var 0, ?_, ?_⟩
        · intro x _ _; exact huC x
        · intro x _ _; exact hvC x
      · refine ⟨.var 0, ?_, ?_⟩
        · intro x _ _; exact huC x
        · intro x _ hxD; exact hxD
      · refine ⟨.var 1, ?_, ?_⟩
        · intro _ y hyD; exact hyD
        · intro _ y _; exact hvC y
    | @op r hr x _ ih =>
      have hterm : ∀ i : Fin r, ∃ f : SymTerm 2,
          (∀ x₀ y₀ : β, y₀ ∈ D a → ((x i).1, f.eval B ![x₀, y₀]) ∈ R) ∧
          (∀ x₀ y₀ : β, x₀ ∈ D a → ((x i).2, f.eval B ![x₀, y₀]) ∈ R) :=
        fun i ↦ ih i (x i).1 (x i).2 rfl
      choose fs hfs1 hfs2 using hterm
      refine ⟨.op r hr fs, ?_, ?_⟩
      · intro x₀ y₀ hyD
        have h := hR.op_mem hr (fun i ↦ ((x i).1, (fs i).eval B ![x₀, y₀]))
          (fun i ↦ hfs1 i x₀ y₀ hyD)
        rw [SymAlg.prod_op] at h
        have hu : u = A.op r hr (Prod.fst ∘ x) := by
          simpa [SymAlg.prod_op] using congrArg Prod.fst hp
        rw [hu]
        exact h
      · intro x₀ y₀ hxD
        have h := hR.op_mem hr (fun i ↦ ((x i).2, (fs i).eval B ![x₀, y₀]))
          (fun i ↦ hfs2 i x₀ y₀ hxD)
        rw [SymAlg.prod_op] at h
        have hv : v = A.op r hr (Prod.snd ∘ x) := by
          simpa [SymAlg.prod_op] using congrArg Prod.snd hp
        rw [hv]
        exact h
  let edge : α → α → Prop := fun a a' ↦ a ∉ C ∧ a' ∉ C ∧ Subgen (A.prod A) (Egen a) (a', a')
  have hno_cycle : ∀ (m : ℕ) (hm : 0 < m) (cyc : Fin m → α),
      ¬ (∀ i : Fin m, edge (cyc i) (cyc ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩)) := by
    intro m hm cyc hcyc
    have hstep : ∀ i : Fin m, ∃ f : SymTerm 2,
        (∀ x y : β, y ∈ D (cyc i) → f.eval B ![x, y] ∈ D (cyc ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩)) ∧
        (∀ x y : β, x ∈ D (cyc i) → f.eval B ![x, y] ∈ D (cyc ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩)) :=
      fun i ↦ hSubgen_term (cyc i) _ _ (hcyc i).2.2
    choose f hfR hfL using hstep
    let F : ℕ → SymTerm 2 := fun r ↦
      Nat.rec (f ⟨0, hm⟩) (fun k acc ↦
        (f ⟨(k + 1) % m, Nat.mod_lt _ hm⟩).subst ![acc, .var 1]) r
    have hF : ∀ r : ℕ,
        (∀ x y : β, y ∈ D (cyc ⟨0, hm⟩) →
          (F r).eval B ![x, y] ∈ D (cyc ⟨(r + 1) % m, Nat.mod_lt _ hm⟩)) ∧
        (∀ x y : β, x ∈ D (cyc ⟨0, hm⟩) →
          (F r).eval B ![x, y] ∈ D (cyc ⟨(r + 1) % m, Nat.mod_lt _ hm⟩)) := by
      intro r
      induction r with
      | zero => exact ⟨hfR ⟨0, hm⟩, hfL ⟨0, hm⟩⟩
      | succ k ih =>
        have hmod : (⟨(((k + 1) % m) + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) =
            ⟨(k + 1 + 1) % m, Nat.mod_lt _ hm⟩ := by
          ext; dsimp
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        constructor
        · intro x y hy
          change ((f ⟨(k + 1) % m, Nat.mod_lt _ hm⟩).subst ![F k, .var 1]).eval B ![x, y] ∈ _
          rw [SymTerm.eval_subst]
          have harg : (fun i : Fin 2 ↦ (![F k, .var 1] i).eval B ![x, y]) =
              ![(F k).eval B ![x, y], y] := by
            ext i; fin_cases i <;> rfl
          rw [harg, ← hmod]
          exact hfL ⟨(k + 1) % m, Nat.mod_lt _ hm⟩ ((F k).eval B ![x, y]) y (ih.1 x y hy)
        · intro x y hx
          change ((f ⟨(k + 1) % m, Nat.mod_lt _ hm⟩).subst ![F k, .var 1]).eval B ![x, y] ∈ _
          rw [SymTerm.eval_subst]
          have harg : (fun i : Fin 2 ↦ (![F k, .var 1] i).eval B ![x, y]) =
              ![(F k).eval B ![x, y], y] := by
            ext i; fin_cases i <;> rfl
          rw [harg, ← hmod]
          exact hfL ⟨(k + 1) % m, Nat.mod_lt _ hm⟩ ((F k).eval B ![x, y]) y (ih.2 x y hx)
    have hFm := hF (m - 1)
    have hm_idx : (⟨(m - 1 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨0, hm⟩ := by
      ext; dsimp
      have : m - 1 + 1 = m := by omega
      rw [this, Nat.mod_self]
    rw [hm_idx] at hFm
    apply hB (D (cyc ⟨0, hm⟩)) (hDne _) (hDneU _ (hcyc ⟨0, hm⟩).1)
    refine ⟨F (m - 1), hDsub _, isSubalg_univ B, Set.subset_univ _, ?_⟩
    intro x j _ hx
    have hvec : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    rw [hvec]
    fin_cases j
    · exact hFm.1 (x 0) (x 1) (hx 1 (by decide))
    · exact hFm.2 (x 0) (x 1) (hx 0 (by decide))
  have hno_long_path : ∀ (path : Fin (Fintype.card α + 1) → α),
      ¬ (∀ i : Fin (Fintype.card α), edge (path i.castSucc) (path i.succ)) := by
    intro path hpath
    have hltCard : Fintype.card α < Fintype.card (Fin (Fintype.card α + 1)) := by simp
    obtain ⟨i, j, hij, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt path hltCard
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this j i hij.symm hEq.symm
        (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hij).symm)
    let m : ℕ := j.1 - i.1
    have hm : 0 < m := Nat.sub_pos_of_lt hlt
    let cyc : Fin m → α := fun t ↦ path ⟨i.1 + t.1, by omega⟩
    apply hno_cycle m hm cyc
    intro t
    have ht := hpath ⟨i.1 + t.1, by omega⟩
    by_cases h1 : t.1 + 1 < m
    · have hmod : (t.1 + 1) % m = t.1 + 1 := Nat.mod_eq_of_lt h1
      have hidx : (⟨i.1 + (t.1 + 1) % m, by omega⟩ : Fin (Fintype.card α + 1)) =
          (⟨i.1 + t.1, by omega⟩ : Fin (Fintype.card α)).succ := by
        ext; dsimp [hmod]; omega
      change edge (path ⟨i.1 + t.1, by omega⟩) (path ⟨i.1 + (t.1 + 1) % m, by omega⟩)
      rw [hidx]
      exact ht
    · have ht1 : t.1 + 1 = m := by omega
      have hmod : (t.1 + 1) % m = 0 := by rw [ht1, Nat.mod_self]
      have hsucc : (⟨i.1 + t.1, by omega⟩ : Fin (Fintype.card α)).succ = j := by
        ext; dsimp; omega
      have hcyc0 : cyc ⟨(t.1 + 1) % m, Nat.mod_lt _ hm⟩ = path i := by
        simp only [cyc, hmod, Nat.add_zero]
      rw [hcyc0, hEq, ← hsucc]
      exact ht
  have htree_step : ∀ (n : ℕ) (x : Fin (2 ^ n) → α) (j : Fin (2 ^ n)),
      (∀ i ≠ j, x i ∈ C) →
      (binTree n).eval A x ∈ C ∨
        ∃ path : Fin (n + 1) → α,
          path ⟨0, by omega⟩ = x j ∧
          path ⟨n, by omega⟩ = (binTree n).eval A x ∧
          ∀ i : Fin n, edge (path i.castSucc) (path i.succ) := by
    intro n
    induction n with
    | zero =>
      intro x j _
      have hj0 : j = ⟨0, by decide⟩ := Fin.ext (by have := j.2; change j.1 < 1 at this; omega)
      by_cases hj : x j ∈ C
      · left; subst hj0; exact hj
      · right
        refine ⟨fun _ ↦ x j, rfl, ?_, fun i ↦ Fin.elim0 i⟩
        subst hj0; rfl
    | succ n ih =>
      intro x j hx
      let half := 2 ^ n
      have hmul : 2 ^ (n + 1) = half + half := by
        change 2 ^ (n + 1) = 2 ^ n + 2 ^ n; ring
      let xL : Fin half → α := fun i ↦ x ⟨i.1, by omega⟩
      let xR : Fin half → α := fun i ↦ x ⟨half + i.1, by omega⟩
      have heval : (binTree (n + 1)).eval A x =
          A.op2 ((binTree n).eval A xL) ((binTree n).eval A xR) := by
        change (SymTerm.op2 _ _).eval A x = _
        rw [SymTerm.eval_op2, SymTerm.eval_subst, SymTerm.eval_subst]
        rfl
      rw [heval]
      by_cases hside : j.1 < half
      · have hRall : ∀ i : Fin half, xR i ∈ C := fun i ↦
          hx _ (fun hEq ↦ by have := congrArg Fin.val hEq; dsimp at this; omega)
        have hRC : (binTree n).eval A xR ∈ C := hCsub.eval_mem (binTree n) hRall
        have hLx : ∀ i ≠ (⟨j.1, hside⟩ : Fin half), xL i ∈ C := fun i hi ↦
          hx _ (fun hEq ↦ hi (Fin.ext (by have := congrArg Fin.val hEq; exact this)))
        rcases ih xL ⟨j.1, hside⟩ hLx with hLC | ⟨p, hp0, hpn, hpEdge⟩
        · exact Or.inl (hCsub.op2_mem hLC hRC)
        · by_cases hres : A.op2 ((binTree n).eval A xL) ((binTree n).eval A xR) ∈ C
          · exact Or.inl hres
          · right
            have hLnotC : (binTree n).eval A xL ∉ C := fun hLC ↦ hres (hCsub.op2_mem hLC hRC)
            have hedge_last : edge ((binTree n).eval A xL)
                (A.op2 ((binTree n).eval A xL) ((binTree n).eval A xR)) := by
              refine ⟨hLnotC, hres, ?_⟩
              have h1 : Subgen (A.prod A) (Egen ((binTree n).eval A xL))
                  ((binTree n).eval A xL, (binTree n).eval A xR) :=
                Subgen.mem (Or.inr ⟨rfl, hRC⟩)
              have h2 : Subgen (A.prod A) (Egen ((binTree n).eval A xL))
                  ((binTree n).eval A xR, (binTree n).eval A xL) :=
                Subgen.mem (Or.inl (Or.inr ⟨hRC, rfl⟩))
              have hop := Subgen.op2 h1 h2
              rw [SymAlg.prod_op2, A.op2_comm ((binTree n).eval A xR)] at hop
              exact hop
            refine ⟨fun k ↦ if hk : k.1 ≤ n then p ⟨k.1, by omega⟩
              else A.op2 ((binTree n).eval A xL) ((binTree n).eval A xR), ?_, ?_, ?_⟩
            · simp only [Nat.zero_le, ↓reduceDIte, hp0, xL]
            · simp
            · intro i
              by_cases hi : i.1 < n
              · have h1 : i.castSucc.1 ≤ n := by dsimp; omega
                have h2 : i.succ.1 ≤ n := by dsimp; omega
                simp only [h1, h2, ↓reduceDIte]
                exact hpEdge ⟨i.1, hi⟩
              · have hiEq : i.1 = n := by omega
                have h1 : i.castSucc.1 ≤ n := by dsimp; omega
                have h2 : ¬ i.succ.1 ≤ n := by dsimp; omega
                simp only [h1, h2, ↓reduceDIte]
                have hpi : p ⟨i.castSucc.1, by omega⟩ = p ⟨n, by omega⟩ := by
                  congr 1; ext; dsimp; exact hiEq
                rw [hpi, hpn]
                exact hedge_last
      · have hLall : ∀ i : Fin half, xL i ∈ C := fun i ↦
          hx _ (fun hEq ↦ by have := congrArg Fin.val hEq; dsimp at this; omega)
        have hLC : (binTree n).eval A xL ∈ C := hCsub.eval_mem (binTree n) hLall
        have hjR : j.1 - half < half := by omega
        have hRx : ∀ i ≠ (⟨j.1 - half, hjR⟩ : Fin half), xR i ∈ C := fun i hi ↦
          hx _ (fun hEq ↦ hi (Fin.ext (by
            have hv : half + i.1 = j.1 := congrArg Fin.val hEq
            dsimp; omega)))
        rcases ih xR ⟨j.1 - half, hjR⟩ hRx with hRC | ⟨p, hp0, hpn, hpEdge⟩
        · exact Or.inl (hCsub.op2_mem hLC hRC)
        · by_cases hres : A.op2 ((binTree n).eval A xL) ((binTree n).eval A xR) ∈ C
          · exact Or.inl hres
          · right
            have hRnotC : (binTree n).eval A xR ∉ C := fun hRC ↦ hres (hCsub.op2_mem hLC hRC)
            have hedge_last : edge ((binTree n).eval A xR)
                (A.op2 ((binTree n).eval A xL) ((binTree n).eval A xR)) := by
              refine ⟨hRnotC, hres, ?_⟩
              have h1 : Subgen (A.prod A) (Egen ((binTree n).eval A xR))
                  ((binTree n).eval A xL, (binTree n).eval A xR) :=
                Subgen.mem (Or.inl (Or.inr ⟨hLC, rfl⟩))
              have h2 : Subgen (A.prod A) (Egen ((binTree n).eval A xR))
                  ((binTree n).eval A xR, (binTree n).eval A xL) :=
                Subgen.mem (Or.inr ⟨rfl, hLC⟩)
              have hop := Subgen.op2 h1 h2
              rw [SymAlg.prod_op2, A.op2_comm ((binTree n).eval A xR)] at hop
              exact hop
            refine ⟨fun k ↦ if hk : k.1 ≤ n then p ⟨k.1, by omega⟩
              else A.op2 ((binTree n).eval A xL) ((binTree n).eval A xR), ?_, ?_, ?_⟩
            · simp only [Nat.zero_le, ↓reduceDIte, hp0, xR]
              congr 1; ext; dsimp; omega
            · simp
            · intro i
              by_cases hi : i.1 < n
              · have h1 : i.castSucc.1 ≤ n := by dsimp; omega
                have h2 : i.succ.1 ≤ n := by dsimp; omega
                simp only [h1, h2, ↓reduceDIte]
                exact hpEdge ⟨i.1, hi⟩
              · have hiEq : i.1 = n := by omega
                have h1 : i.castSucc.1 ≤ n := by dsimp; omega
                have h2 : ¬ i.succ.1 ≤ n := by dsimp; omega
                simp only [h1, h2, ↓reduceDIte]
                have hpi : p ⟨i.castSucc.1, by omega⟩ = p ⟨n, by omega⟩ := by
                  congr 1; ext; dsimp; exact hiEq
                rw [hpi, hpn]
                exact hedge_last
  have hbase : IsAbsorbing A (2 ^ Fintype.card α) C := by
    refine ⟨binTree (Fintype.card α), hCsub, isSubalg_univ A, Set.subset_univ _, ?_⟩
    intro x j _ hx
    rcases htree_step (Fintype.card α) x j hx with hmem | ⟨path, _, _, hpath⟩
    · exact hmem
    · exact (hno_long_path path hpath).elim
  have hstep_down : ∀ (k : ℕ), 4 ≤ k → IsAbsorbing A k C → IsAbsorbing A (k - 1) C := by
    intro k hk ⟨f, hf⟩
    let m : ℕ := k - 1
    have hm3 : 3 ≤ m := by omega
    let f1 : SymTerm m :=
      f.subst (fun i : Fin k ↦
        if _ : i.1 < 2 then .var ⟨0, by omega⟩
        else .var ⟨i.1 - 1, by omega⟩)
    let f2 : SymTerm m :=
      f.subst (fun i : Fin k ↦
        if _ : i.1 = 0 then .var ⟨1, by omega⟩
        else if _ : i.1 = 1 then .var ⟨2, by omega⟩
        else if _ : i.1 < 4 then .var ⟨0, by omega⟩
        else .var ⟨i.1 - 1, by omega⟩)
    let h0 : SymTerm m := SymTerm.op2 f1 f2
    have hh0_pos : ∀ (x : Fin m → α) (j : Fin m), j.1 ≠ 0 → (∀ i ≠ j, x i ∈ C) →
        h0.eval A x ∈ C := by
      intro x j hj0 hx
      rw [SymTerm.eval_op2]
      have hf1 : f1.eval A x ∈ C := by
        rw [SymTerm.eval_subst]
        apply hf.2.2.2 _ ⟨j.1 + 1, by omega⟩ (fun _ ↦ trivial)
        intro i hi
        by_cases hlt2 : i.1 < 2
        · simp only [hlt2, ↓reduceDIte, SymTerm.eval_var]
          exact hx ⟨0, by omega⟩ (fun h ↦ hj0 (congrArg Fin.val h).symm)
        · simp only [hlt2, ↓reduceDIte, SymTerm.eval_var]
          exact hx ⟨i.1 - 1, by omega⟩ (fun h ↦ hi (Fin.ext (by
            have hv : i.1 - 1 = j.1 := congrArg Fin.val h
            dsimp; omega)))
      have hf2 : f2.eval A x ∈ C := by
        rw [SymTerm.eval_subst]
        let j' : Fin k :=
          if j.1 = 1 then ⟨0, by omega⟩
          else if j.1 = 2 then ⟨1, by omega⟩
          else ⟨j.1 + 1, by omega⟩
        apply hf.2.2.2 _ j' (fun _ ↦ trivial)
        intro i hi
        by_cases h0i : i.1 = 0
        · simp only [h0i, ↓reduceDIte, SymTerm.eval_var]
          apply hx ⟨1, by omega⟩
          intro hEq
          have hj1 : j.1 = 1 := (congrArg Fin.val hEq).symm
          apply hi; ext; simp [j', hj1, h0i]
        · by_cases h1i : i.1 = 1
          · simp only [h1i, ↓reduceDIte]
            apply hx ⟨2, by omega⟩
            intro hEq
            have hj2 : j.1 = 2 := (congrArg Fin.val hEq).symm
            apply hi; ext; simp [j', hj2, h1i]
          · by_cases h2i : i.1 < 4
            · simp only [h0i, h1i, h2i, ↓reduceDIte, SymTerm.eval_var]
              exact hx ⟨0, by omega⟩ (fun h ↦ hj0 (congrArg Fin.val h).symm)
            · simp only [h0i, h1i, h2i, ↓reduceDIte, SymTerm.eval_var]
              apply hx ⟨i.1 - 1, by omega⟩
              intro hEq
              have hjv : j.1 = i.1 - 1 := (congrArg Fin.val hEq).symm
              have hjne1 : j.1 ≠ 1 := by omega
              have hjne2 : j.1 ≠ 2 := by omega
              apply hi; ext; simp [j', hjne1, hjne2]; omega
      exact hCsub.op2_mem hf1 hf2
    have hh0_zero : ∀ (x : Fin m → α), (∀ i : Fin m, i.1 ≠ 0 → x i ∈ C) →
        x ⟨0, by omega⟩ ∉ C →
        h0.eval A x ∈ C ∨ edge (x ⟨0, by omega⟩) (h0.eval A x) := by
      intro x hx haC
      by_cases hres : h0.eval A x ∈ C
      · exact Or.inl hres
      · right
        refine ⟨haC, hres, ?_⟩
        let a := x ⟨0, by omega⟩
        let u := f1.eval A x
        let v := f2.eval A x
        have huv : Subgen (A.prod A) (Egen a) (u, v) := by
          have heq : (u, v) = f.eval (A.prod A) (fun i : Fin k ↦
              ((if _ : i.1 < 2 then .var ⟨0, by omega⟩
                else .var ⟨i.1 - 1, by omega⟩ : SymTerm m).eval A x,
               (if _ : i.1 = 0 then .var ⟨1, by omega⟩
                else if _ : i.1 = 1 then .var ⟨2, by omega⟩
                else if _ : i.1 < 4 then .var ⟨0, by omega⟩
                else .var ⟨i.1 - 1, by omega⟩ : SymTerm m).eval A x)) := by
            rw [SymTerm.eval_prod]
            exact Prod.ext (SymTerm.eval_subst A f _ x) (SymTerm.eval_subst A f _ x)
          rw [heq]
          apply Subgen.eval f
          intro i
          apply Subgen.mem
          by_cases h0i : i.1 = 0
          · simp only [h0i, ↓reduceDIte, SymTerm.eval_var]
            exact Or.inr ⟨rfl, hx ⟨1, by omega⟩ (by dsimp; omega)⟩
          · by_cases h1i : i.1 = 1
            · simp only [h1i, ↓reduceDIte]
              exact Or.inr ⟨rfl, hx ⟨2, by omega⟩ (by dsimp; omega)⟩
            · by_cases h2i : i.1 < 4
              · have hlt2 : ¬ i.1 < 2 := by omega
                simp only [hlt2, h0i, h1i, h2i, ↓reduceDIte, SymTerm.eval_var]
                exact Or.inl (Or.inr ⟨hx ⟨i.1 - 1, by omega⟩ (by dsimp; omega), rfl⟩)
              · have hlt2 : ¬ i.1 < 2 := by omega
                simp only [hlt2, h0i, h1i, h2i, ↓reduceDIte, SymTerm.eval_var]
                exact Or.inl (Or.inl ⟨hx ⟨i.1 - 1, by omega⟩ (by dsimp; omega),
                  hx ⟨i.1 - 1, by omega⟩ (by dsimp; omega)⟩)
        have hvu : Subgen (A.prod A) (Egen a) (v, u) := by
          have hsym : ∀ p : α × α, Subgen (A.prod A) (Egen a) p →
              Subgen (A.prod A) (Egen a) (p.2, p.1) := by
            intro p hp
            induction hp with
            | mem h =>
              apply Subgen.mem
              rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
              · exact Or.inl (Or.inl ⟨h2, h1⟩)
              · exact Or.inr ⟨h2, h1⟩
              · exact Or.inl (Or.inr ⟨h2, h1⟩)
            | op hr _ ih =>
              have h := Subgen.op hr ih
              rw [SymAlg.prod_op] at h ⊢
              exact h
          exact hsym (u, v) huv
        have hop := Subgen.op2 huv hvu
        rw [SymAlg.prod_op2, A.op2_comm v u] at hop
        have hh0eq : h0.eval A x = A.op2 u v := SymTerm.eval_op2 A f1 f2 x
        rw [hh0eq]
        exact hop
    let p : ℕ → SymTerm m := fun r ↦
      Nat.rec (.var ⟨0, by omega⟩) (fun _ acc ↦
        h0.subst (fun i : Fin m ↦ if i.1 = 0 then acc else .var i)) r
    have hp_pos : ∀ (r : ℕ) (x : Fin m → α) (j : Fin m), j.1 ≠ 0 → (∀ i ≠ j, x i ∈ C) →
        (p r).eval A x ∈ C := by
      intro r
      induction r with
      | zero =>
        intro x j hj0 hx
        exact hx ⟨0, by omega⟩ (fun h ↦ hj0 (congrArg Fin.val h).symm)
      | succ r ih =>
        intro x j hj0 hx
        change (h0.subst _).eval A x ∈ C
        rw [SymTerm.eval_subst]
        apply hh0_pos _ j hj0
        intro i hi
        by_cases hi0 : i.1 = 0
        · simp only [hi0, ↓reduceIte]
          exact ih x j hj0 hx
        · simp only [hi0, ↓reduceIte, SymTerm.eval_var]
          exact hx i hi
    have hp_zero : ∀ (x : Fin m → α), (∀ i : Fin m, i.1 ≠ 0 → x i ∈ C) →
        (p (Fintype.card α)).eval A x ∈ C := by
      intro x hx
      by_contra hnotC
      have hallNotC : ∀ r : ℕ, r ≤ Fintype.card α → (p r).eval A x ∉ C := by
        intro r hr hmem
        have hstay : ∀ d : ℕ, (p (r + d)).eval A x ∈ C := by
          intro d
          induction d with
          | zero => simpa using hmem
          | succ d ihd =>
            change (h0.subst _).eval A x ∈ C
            rw [SymTerm.eval_subst]
            apply hCsub.eval_mem h0
            intro i
            by_cases hi0 : i.1 = 0
            · simp only [hi0, ↓reduceIte]; exact ihd
            · simp only [hi0, ↓reduceIte, SymTerm.eval_var]; exact hx i hi0
        have hEq : r + (Fintype.card α - r) = Fintype.card α := by omega
        exact hnotC (hEq ▸ hstay (Fintype.card α - r))
      apply hno_long_path (fun r : Fin (Fintype.card α + 1) ↦ (p r.1).eval A x)
      intro r
      have hstep : (p (r.1 + 1)).eval A x =
          h0.eval A (fun i : Fin m ↦ if i.1 = 0 then (p r.1).eval A x else x i) := by
        change (h0.subst (fun i : Fin m ↦ if i.1 = 0 then p r.1 else .var i)).eval A x = _
        rw [SymTerm.eval_subst]
        congr 1; funext i
        by_cases hi0 : i.1 = 0 <;> simp [hi0]
      have hnextNotC : (p (r.1 + 1)).eval A x ∉ C := hallNotC (r.1 + 1) (by omega)
      have hcurNotC : (p r.1).eval A x ∉ C := hallNotC r.1 (by omega)
      have hres := hh0_zero (fun i : Fin m ↦ if i.1 = 0 then (p r.1).eval A x else x i)
        (fun i hi0 ↦ by simp [hi0, hx i hi0]) (by simpa using hcurNotC)
      rw [← hstep] at hres
      rcases hres with hC | hE
      · exact (hnextNotC hC).elim
      · simpa using hE
    refine ⟨p (Fintype.card α), hCsub, isSubalg_univ A, Set.subset_univ _, ?_⟩
    intro x j _ hx
    by_cases hj0 : j.1 = 0
    · apply hp_zero x
      intro i hi0
      exact hx i (fun h ↦ hi0 (hj0 ▸ congrArg Fin.val h))
    · exact hp_pos (Fintype.card α) x j hj0 hx
  have hcard2 : 2 ≤ Fintype.card α := by
    obtain ⟨c, hc⟩ := hCne
    have : ∃ a : α, a ∉ C := by
      by_contra hall
      push Not at hall
      apply hCneU
      ext a; exact ⟨fun _ ↦ trivial, fun _ ↦ hall a⟩
    obtain ⟨a, ha⟩ := this
    have hne : a ≠ c := fun h ↦ ha (h ▸ hc)
    have : Nontrivial α := ⟨⟨a, c, hne⟩⟩
    exact Fintype.one_lt_card
  have hpow4 : 4 ≤ 2 ^ Fintype.card α := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ Fintype.card α := Nat.pow_le_pow_right (by omega) hcard2
  have hdown : ∀ (d : ℕ), IsAbsorbing A (3 + d) C → IsAbsorbing A 3 C := by
    intro d
    induction d with
    | zero => exact id
    | succ d ih =>
      intro h
      exact ih (hstep_down (3 + (d + 1)) (by omega) h)
  have hEq : 3 + (2 ^ Fintype.card α - 3) = 2 ^ Fintype.card α := by omega
  exact hdown (2 ^ Fintype.card α - 3) (by rw [hEq]; exact hbase)

/-! ### Relation Composition, Linkedness, and the Barto–Kozik Absorption Theorem -/

/-- Composition of binary relations viewed as subsets of products. -/
@[expose] def relComp {α : Type u} {β : Type v} {γ : Type w}
    (R : Set (α × β)) (S : Set (β × γ)) : Set (α × γ) :=
  {p | ∃ b : β, (p.1, b) ∈ R ∧ (b, p.2) ∈ S}

/-- Converse of a binary relation. -/
@[expose] def relRev {α : Type u} {β : Type v} (R : Set (α × β)) : Set (β × α) :=
  {p | (p.2, p.1) ∈ R}

/-- `n`-th relational power (`n = 0` is diagonal). -/
@[expose] def relPow {α : Type u} (R : Set (α × α)) : ℕ → Set (α × α)
  | 0 => {p | p.1 = p.2}
  | n + 1 => relComp (relPow R n) R

lemma mem_relComp_iff {α : Type u} {β : Type v} {γ : Type w}
    (R : Set (α × β)) (S : Set (β × γ)) (p : α × γ) :
    p ∈ relComp R S ↔ ∃ b : β, (p.1, b) ∈ R ∧ (b, p.2) ∈ S := by rfl

lemma mem_relRev_iff {α : Type u} {β : Type v} (R : Set (α × β)) (p : β × α) :
    p ∈ relRev R ↔ (p.2, p.1) ∈ R := by rfl

lemma mem_relPow_zero_iff {α : Type u} (R : Set (α × α)) (p : α × α) :
    p ∈ relPow R 0 ↔ p.1 = p.2 := by rfl

lemma relPow_succ {α : Type u} (R : Set (α × α)) (n : ℕ) :
    relPow R (n + 1) = relComp (relPow R n) R := rfl

lemma isSubalg_relComp {α : Type u} {β : Type v} {γ : Type w}
    {A : SymAlg α} {B : SymAlg β} {C : SymAlg γ}
    {R : Set (α × β)} {S : Set (β × γ)}
    (hR : IsSubalg (A.prod B) R) (hS : IsSubalg (B.prod C) S) :
    IsSubalg (A.prod C) (relComp R S) := IsSubalg.mk fun hr x hx ↦ by
  choose b hbR hbS using hx
  rw [SymAlg.prod_op]
  refine ⟨B.op _ hr b, ?_, ?_⟩
  · simpa [SymAlg.prod_op, Function.comp_def] using
      hR.op_mem hr (fun i ↦ ((x i).1, b i)) hbR
  · simpa [SymAlg.prod_op, Function.comp_def] using
      hS.op_mem hr (fun i ↦ (b i, (x i).2)) hbS

lemma isSubalg_relRev {α : Type u} {β : Type v} {A : SymAlg α} {B : SymAlg β}
    {R : Set (α × β)} (hR : IsSubalg (A.prod B) R) :
    IsSubalg (B.prod A) (relRev R) := IsSubalg.mk fun hr x hx ↦ by
  rw [SymAlg.prod_op]
  change (A.op _ hr (Prod.snd ∘ x), B.op _ hr (Prod.fst ∘ x)) ∈ R
  simpa [SymAlg.prod_op, Function.comp_def] using
    hR.op_mem hr (fun i ↦ ((x i).2, (x i).1)) hx

lemma isSubalg_relPow {α : Type u} {A : SymAlg α} {R : Set (α × α)}
    (hR : IsSubalg (A.prod A) R) : ∀ n : ℕ, IsSubalg (A.prod A) (relPow R n)
  | 0 => IsSubalg.mk fun {r} hr x hx ↦ by
    rw [SymAlg.prod_op]
    change A.op r hr (Prod.fst ∘ x) = A.op r hr (Prod.snd ∘ x)
    congr 1; funext i; exact hx i
  | n + 1 => isSubalg_relComp (isSubalg_relPow hR n) hR

lemma relComp_assoc {α β γ δ : Type*}
    (R : Set (α × β)) (S : Set (β × γ)) (T : Set (γ × δ)) :
    relComp (relComp R S) T = relComp R (relComp S T) := by
  ext ⟨a, d⟩
  simp only [relComp, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, ⟨b, hab, hbc⟩, hcd⟩; exact ⟨b, hab, c, hbc, hcd⟩
  · rintro ⟨b, hab, c, hbc, hcd⟩; exact ⟨c, ⟨b, hab, hbc⟩, hcd⟩

lemma relRev_relComp {α β γ : Type*} (R : Set (α × β)) (S : Set (β × γ)) :
    relRev (relComp R S) = relComp (relRev S) (relRev R) := by
  ext ⟨c, a⟩
  simp only [relRev, relComp, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨b, hab, hbc⟩; exact ⟨b, hbc, hab⟩
  · rintro ⟨b, hbc, hab⟩; exact ⟨b, hab, hbc⟩

lemma relRev_relPow {α : Type*} {R : Set (α × α)} (hR : relRev R = R) :
    ∀ n : ℕ, relRev (relPow R n) = relPow R n
  | 0 => by ext ⟨a, b⟩; simp [relRev, relPow, eq_comm]
  | n + 1 => by
    have hcomm : ∀ k, relComp R (relPow R k) = relPow R (k + 1) := by
      intro k
      induction k with
      | zero => ext ⟨a, b⟩; simp [relComp, relPow]
      | succ k ih =>
        change relComp R (relComp (relPow R k) R) = relComp (relPow R (k + 1)) R
        rw [← relComp_assoc, ih]
    change relRev (relComp (relPow R n) R) = relComp (relPow R n) R
    rw [relRev_relComp, hR, relRev_relPow hR n, hcomm n]
    rfl

lemma relPow_add {α : Type*} (R : Set (α × α)) (m n : ℕ) :
    relComp (relPow R m) (relPow R n) = relPow R (m + n) := by
  induction n with
  | zero => ext ⟨a, b⟩; simp [relComp, relPow]
  | succ n ih =>
    change relComp (relPow R m) (relComp (relPow R n) R) = relComp (relPow R (m + n)) R
    rw [← relComp_assoc, ih]

lemma relPow_mono_of_refl {α : Type*} {R : Set (α × α)} (hrefl : ∀ a, (a, a) ∈ R) :
    ∀ {m n : ℕ}, m ≤ n → relPow R m ⊆ relPow R n := by
  intro m n hmn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => exact Set.Subset.rfl
  | succ k ih =>
    intro p hp
    exact ⟨p.2, ih (Nat.le_add_right m k) hp, hrefl p.2⟩

/-- A binary relation `R ⊆ α × β` is subdirect if both coordinate projections are surjective. -/
@[expose] def IsSubdirect {α : Type u} {β : Type v} (R : Set (α × β)) : Prop :=
  (∀ a : α, ∃ b : β, (a, b) ∈ R) ∧ (∀ b : β, ∃ a : α, (a, b) ∈ R)

/-- A binary relation `R ⊆ α × β` is linked if some positive power of `R ∘ R⁻¹` is `Set.univ`. -/
@[expose] def IsLinked {α : Type u} {β : Type v} (R : Set (α × β)) : Prop :=
  ∃ d : ℕ, 0 < d ∧ relPow (relComp R (relRev R)) d = Set.univ

/-- `2`-linked subdirect relations between `IsAbsFree23` algebras are full. -/
private lemma full_of_two_linked {α : Type u} {β : Type v} [Finite α] [Finite β]
    {A : SymAlg α} {B : SymAlg β} (hA : IsAbsFree23 A) (hB : IsAbsFree23 B)
    {R : Set (α × β)} (hR : IsSubalg (A.prod B) R) (hSub : IsSubdirect R)
    (h2 : relComp R (relRev R) = Set.univ) :
    R = Set.univ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  by_cases hαEmpty : IsEmpty α
  · ext ⟨a, _⟩; exact hαEmpty.elim a
  have hall_common : ∀ (k : ℕ), 2 ≤ k → (∀ s : Fin k → α, ∃ b : β, ∀ i, (s i, b) ∈ R) →
      (∀ s : Fin (k + 1) → α, ∃ b : β, ∀ i, (s i, b) ∈ R) := by
    intro k hk ih s
    by_contra hno
    let a₁ := s ⟨0, by omega⟩
    let aₖ := s ⟨k - 1, by omega⟩
    let aₖ₁ := s ⟨k, by omega⟩
    let E : Set (α × α) :=
      {p | ∃ b : β, (∀ i : Fin (k - 1), (s ⟨i.1, by omega⟩, b) ∈ R) ∧
        (p.1, b) ∈ R ∧ (p.2, b) ∈ R}
    have hEsub : IsSubalg (A.prod A) E := IsSubalg.mk fun {r} hr x hx ↦ by
      choose b hb1 hb2 hb3 using hx
      rw [SymAlg.prod_op]
      refine ⟨B.op r hr b, fun i ↦ ?_, ?_, ?_⟩
      · have h := hR.op_mem hr (fun j ↦ (s ⟨i.1, by omega⟩, b j)) (fun j ↦ hb1 j i)
        rw [SymAlg.prod_op] at h
        change (A.op r hr (fun _ ↦ s ⟨i.1, by omega⟩), B.op r hr b) ∈ R at h
        rwa [A.op_idem] at h
      · simpa [SymAlg.prod_op, Function.comp_def] using
          hR.op_mem hr (fun j ↦ ((x j).1, b j)) hb2
      · simpa [SymAlg.prod_op, Function.comp_def] using
          hR.op_mem hr (fun j ↦ ((x j).2, b j)) hb3
    have hErefl : ∀ a : α, (a, a) ∈ E := by
      intro a
      let s' : Fin k → α := fun i ↦ if _ : i.1 < k - 1 then s ⟨i.1, by omega⟩ else a
      obtain ⟨b, hb⟩ := ih s'
      refine ⟨b, fun i ↦ ?_, ?_, ?_⟩
      · have := hb ⟨i.1, by omega⟩
        simp only [s', i.2, ↓reduceDIte] at this
        exact this
      · have := hb ⟨k - 1, by omega⟩
        simp only [s', lt_irrefl, ↓reduceDIte] at this
        exact this
      · have := hb ⟨k - 1, by omega⟩
        simp only [s', lt_irrefl, ↓reduceDIte] at this
        exact this
    have hE1 : ∀ a : α, ∃ a' : α, (a, a') ∈ E := fun a ↦ ⟨a, hErefl a⟩
    have hCne : {a : α | ∀ a' : α, (a, a') ∈ E}.Nonempty := by
      refine ⟨a₁, fun a' ↦ ?_⟩
      let s' : Fin k → α := fun i ↦ if _ : i.1 < k - 1 then s ⟨i.1, by omega⟩ else a'
      obtain ⟨b, hb⟩ := ih s'
      refine ⟨b, fun i ↦ ?_, ?_, ?_⟩
      · have := hb ⟨i.1, by omega⟩
        simp only [s', i.2, ↓reduceDIte] at this
        exact this
      · have := hb ⟨0, by omega⟩
        have h0 : 0 < k - 1 := by omega
        simp only [s', h0, ↓reduceDIte] at this
        exact this
      · have := hb ⟨k - 1, by omega⟩
        simp only [s', lt_irrefl, ↓reduceDIte] at this
        exact this
    have hCneU : {a : α | ∀ a' : α, (a, a') ∈ E} ≠ Set.univ := by
      intro hU
      have hak : aₖ ∈ {a : α | ∀ a' : α, (a, a') ∈ E} := by rw [hU]; trivial
      obtain ⟨b, hb1, hbk, hbk1⟩ := hak aₖ₁
      apply hno
      refine ⟨b, fun i ↦ ?_⟩
      by_cases hi : i.1 < k - 1
      · exact hb1 ⟨i.1, hi⟩
      · by_cases hi' : i.1 = k - 1
        · have : i = ⟨k - 1, by omega⟩ := Fin.ext hi'
          rw [this]; exact hbk
        · have hik : i.1 = k := by have := i.2; omega
          have : i = ⟨k, by omega⟩ := Fin.ext hik
          rw [this]; exact hbk1
    have hAbs3 := left_center_ternary_absorbing_of_no_binabs hA.isBinAbsFree hEsub hE1 hCne hCneU
    exact hA 3 (Or.inr rfl) _ hCne hCneU hAbs3
  have h2_init : ∀ s : Fin 2 → α, ∃ b : β, ∀ i, (s i, b) ∈ R := by
    intro s
    have hmem : (s 0, s 1) ∈ relComp R (relRev R) := by rw [h2]; trivial
    obtain ⟨b, hb0, hb1⟩ := hmem
    exact ⟨b, fun i ↦ by fin_cases i <;> assumption⟩
  have hfor_all : ∀ k : ℕ, 2 ≤ k → ∀ s : Fin k → α, ∃ b : β, ∀ i, (s i, b) ∈ R := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => exact h2_init
    | succ d ih => exact hall_common (2 + d) (by omega) (ih (by omega))
  have hex_b₀ : ∃ b₀ : β, ∀ a : α, (a, b₀) ∈ R := by
    let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
    by_cases hc : Fintype.card α ≤ 1
    · obtain ⟨a₀⟩ := not_isEmpty_iff.1 hαEmpty
      obtain ⟨b₀, hb₀⟩ := hSub.1 a₀
      refine ⟨b₀, fun a ↦ ?_⟩
      have : Subsingleton α := Fintype.card_le_one_iff_subsingleton.1 hc
      rwa [Subsingleton.elim a a₀]
    · obtain ⟨b₀, hb₀⟩ := hfor_all (Fintype.card α) (by omega) e
      refine ⟨b₀, fun a ↦ ?_⟩
      have := hb₀ (e.symm a)
      simpa using this
  by_contra hneU
  have hCne : {b : β | ∀ a : α, (b, a) ∈ relRev R}.Nonempty := hex_b₀
  have hCneU : {b : β | ∀ a : α, (b, a) ∈ relRev R} ≠ Set.univ := by
    intro hU
    apply hneU
    ext ⟨a, b⟩
    simp only [Set.mem_univ, iff_true]
    have hb : b ∈ {b : β | ∀ a : α, (b, a) ∈ relRev R} := by rw [hU]; trivial
    exact hb a
  have hAbs3 := left_center_ternary_absorbing_of_no_binabs hA.isBinAbsFree
    (isSubalg_relRev hR) hSub.2 hCne hCneU
  exact hB 3 (Or.inr rfl) _ hCne hCneU hAbs3

/-- Barto–Kozik Absorption Theorem for `IsAbsFree23` algebras: every subdirect linked subalgebra
relation `R ⊆ α × β` is full (`R = Set.univ`). -/
theorem subdirect_linked_eq_univ {α : Type u} {β : Type v} [Finite α] [Finite β]
    {A : SymAlg α} {B : SymAlg β} (hA : IsAbsFree23 A) (hB : IsAbsFree23 B)
    {R : Set (α × β)} (hR : IsSubalg (A.prod B) R) (hSub : IsSubdirect R)
    (hLink : IsLinked R) :
    R = Set.univ := by
  classical
  let RR : Set (α × α) := relComp R (relRev R)
  have hRRsub : IsSubalg (A.prod A) RR := isSubalg_relComp hR (isSubalg_relRev hR)
  have hRRrev : relRev RR = RR := by
    change relRev (relComp R (relRev R)) = relComp R (relRev R)
    rw [relRev_relComp]; rfl
  have hRRrefl : ∀ a : α, (a, a) ∈ RR := by
    intro a
    obtain ⟨b, hb⟩ := hSub.1 a
    exact ⟨b, hb, hb⟩
  have hEx : ∃ d : ℕ, 0 < d ∧ relPow RR d = Set.univ := hLink
  let d := Nat.find hEx
  have hd_spec : 0 < d ∧ relPow RR d = Set.univ := Nat.find_spec hEx
  by_cases hd1 : d = 1
  · have h2 : RR = Set.univ := by
      have h := hd_spec.2
      rw [hd1] at h
      simpa [relPow, relComp] using h
    exact full_of_two_linked hA hB hR hSub h2
  · have hd2 : 2 ≤ d := by omega
    let Q : Set (α × α) := relPow RR (d - 1)
    have hQsub : IsSubalg (A.prod A) Q := isSubalg_relPow hRRsub (d - 1)
    have hQrefl : ∀ a : α, (a, a) ∈ Q := fun a ↦
      relPow_mono_of_refl hRRrefl (Nat.zero_le (d - 1)) rfl
    have hQsubd : IsSubdirect Q := ⟨fun a ↦ ⟨a, hQrefl a⟩, fun a ↦ ⟨a, hQrefl a⟩⟩
    have hQrev : relRev Q = Q := relRev_relPow hRRrev (d - 1)
    have hQ2 : relComp Q (relRev Q) = Set.univ := by
      rw [hQrev]
      have hpow : relComp (relPow RR (d - 1)) (relPow RR (d - 1)) =
          relPow RR ((d - 1) + (d - 1)) := relPow_add RR (d - 1) (d - 1)
      rw [hpow]
      exact Set.eq_univ_of_subset
        (relPow_mono_of_refl hRRrefl (by omega : d ≤ (d - 1) + (d - 1))) hd_spec.2
    have hQuniv : Q = Set.univ := full_of_two_linked hA hA hQsub hQsubd hQ2
    have hlt : d - 1 < d := by omega
    exact (Nat.find_min hEx hlt ⟨by omega, hQuniv⟩).elim

/-! ### Linkedness Congruences, Product Closure of `IsAbsFree23`, and Helly-2 -/

/-- Linkedness congruence of a subdirect relation `R ⊆ α × β` on the left factor `α`. -/
def linkedCongL {α : Type u} {β : Type v} {A : SymAlg α} {B : SymAlg β}
    {R : Set (α × β)} (hR : IsSubalg (A.prod B) R) (hSub : IsSubdirect R) : SymCong A where
  r x y := ∃ n : ℕ, (x, y) ∈ relPow (relComp R (relRev R)) n
  refl x := ⟨0, rfl⟩
  symm := by
    rintro x y ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hrev : relRev (relComp R (relRev R)) = relComp R (relRev R) := by
      rw [relRev_relComp]; rfl
    have h := relRev_relPow hrev n
    change (x, y) ∈ relRev (relPow (relComp R (relRev R)) n)
    rwa [h]
  trans := by
    rintro x y z ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    rw [← relPow_add]
    exact ⟨y, hm, hn⟩
  op_rel {k} hk x y h := by
    classical
    choose n hn using h
    let N : ℕ := Finset.univ.sup n
    have hrefl : ∀ a : α, (a, a) ∈ relComp R (relRev R) := fun a ↦
      let ⟨b, hb⟩ := hSub.1 a; ⟨b, hb, hb⟩
    refine ⟨N, ?_⟩
    have hsub : IsSubalg (A.prod A) (relPow (relComp R (relRev R)) N) :=
      isSubalg_relPow (isSubalg_relComp hR (isSubalg_relRev hR)) N
    simpa [SymAlg.prod_op, Function.comp_def] using hsub.op_mem hk (fun i ↦ (x i, y i))
      (fun i ↦ relPow_mono_of_refl hrefl (Finset.le_sup (Finset.mem_univ i)) (hn i))

/-- Linkedness congruence of a subdirect relation `R ⊆ α × β` on the right factor `β`. -/
def linkedCongR {α : Type u} {β : Type v} {A : SymAlg α} {B : SymAlg β}
    {R : Set (α × β)} (hR : IsSubalg (A.prod B) R) (hSub : IsSubdirect R) : SymCong B :=
  linkedCongL (isSubalg_relRev hR) ⟨hSub.2, hSub.1⟩

lemma linkedCongL_r {α : Type u} {β : Type v} {A : SymAlg α} {B : SymAlg β}
    {R : Set (α × β)} (hR : IsSubalg (A.prod B) R) (hSub : IsSubdirect R) (a₁ a₂ : α) :
    (linkedCongL hR hSub).r a₁ a₂ ↔ ∃ n : ℕ, (a₁, a₂) ∈ relPow (relComp R (relRev R)) n := by rfl

lemma linkedCongR_r {α : Type u} {β : Type v} {A : SymAlg α} {B : SymAlg β}
    {R : Set (α × β)} (hR : IsSubalg (A.prod B) R) (hSub : IsSubdirect R) (b₁ b₂ : β) :
    (linkedCongR hR hSub).r b₁ b₂ ↔ ∃ n : ℕ, (b₁, b₂) ∈ relPow (relComp (relRev R) R) n := by rfl

lemma linkedCongL_top_iff_isLinked {α : Type u} {β : Type v} [Finite α]
    {A : SymAlg α} {B : SymAlg β} {R : Set (α × β)}
    (hR : IsSubalg (A.prod B) R) (hSub : IsSubdirect R) :
    linkedCongL hR hSub = SymCong.top A ↔ IsLinked R := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hrefl : ∀ a : α, (a, a) ∈ relComp R (relRev R) := fun a ↦
    let ⟨b, hb⟩ := hSub.1 a; ⟨b, hb, hb⟩
  constructor
  · intro htop
    have hall : ∀ p : α × α, ∃ n : ℕ, p ∈ relPow (relComp R (relRev R)) n := by
      intro p
      have : (linkedCongL hR hSub).r p.1 p.2 := by rw [htop, SymCong.top_r]; trivial
      exact this
    choose n hn using hall
    let N : ℕ := max 1 (Finset.univ.sup n)
    refine ⟨N, by omega, ?_⟩
    ext p
    simp only [Set.mem_univ, iff_true]
    exact relPow_mono_of_refl hrefl
      (le_trans (Finset.le_sup (Finset.mem_univ p)) (le_max_right _ _)) (hn p)
  · rintro ⟨d, _, hd⟩
    ext x y
    rw [SymCong.top_r]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨d, by rw [hd]; trivial⟩⟩

private lemma relPow_link_step {α : Type u} {β : Type v} {R : Set (α × β)} (n : ℕ)
    {x₁ x₂ : α} {y₁ y₂ : β} (h₁ : (x₁, y₁) ∈ R) (h₂ : (x₂, y₂) ∈ R)
    (h : (x₁, x₂) ∈ relPow (relComp R (relRev R)) n) :
    (y₁, y₂) ∈ relPow (relComp (relRev R) R) (n + 1) := by
  induction n generalizing x₂ y₂ with
  | zero =>
    have hx : x₁ = x₂ := h
    subst hx
    exact ⟨y₁, rfl, ⟨x₁, h₁, h₂⟩⟩
  | succ n ih =>
    rcases h with ⟨x', hx', ⟨y', hy'1, hy'2⟩⟩
    exact ⟨y', ih hy'1 hx', ⟨x₂, hy'2, h₂⟩⟩

lemma linkedCongL_iff_linkedCongR {α : Type u} {β : Type v}
    {A : SymAlg α} {B : SymAlg β} {R : Set (α × β)}
    (hR : IsSubalg (A.prod B) R) (hSub : IsSubdirect R)
    {a₁ a₂ : α} {b₁ b₂ : β} (h₁ : (a₁, b₁) ∈ R) (h₂ : (a₂, b₂) ∈ R) :
    (linkedCongL hR hSub).r a₁ a₂ ↔ (linkedCongR hR hSub).r b₁ b₂ := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, relPow_link_step n h₁ h₂ hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, relPow_link_step (R := relRev R) n h₁ h₂ hn⟩

/-- Product of two `IsAbsFree23` algebras is `IsAbsFree23`. -/
theorem IsAbsFree23.prod {α : Type u} {β : Type v} [Finite α] [Finite β]
    {A : SymAlg α} {B : SymAlg β} (hA : IsAbsFree23 A) (hB : IsAbsFree23 B) :
    IsAbsFree23 (A.prod B) := by
  intro k hk S hSne hSneU ⟨t, ht⟩
  obtain ⟨⟨a₀, b₀⟩, hab₀⟩ := hSne
  have : Nonempty α := ⟨a₀⟩
  have : Nonempty β := ⟨b₀⟩
  have hS1 : (Prod.fst '' S) = Set.univ := by
    by_contra hne
    have hne1 : (Prod.fst '' S).Nonempty := ⟨a₀, ⟨(a₀, b₀), hab₀, rfl⟩⟩
    have hfst : IsAbsorbingBy A t (Prod.fst '' S) := by
      simpa [SymHom.fst_toFun] using
        ht.image (SymHom.fst A B) (by rw [SymHom.fst_toFun]; exact Prod.fst_surjective)
    exact hA k hk _ hne1 hne ⟨t, hfst⟩
  have hS2 : (Prod.snd '' S) = Set.univ := by
    by_contra hne
    have hne2 : (Prod.snd '' S).Nonempty := ⟨b₀, ⟨(a₀, b₀), hab₀, rfl⟩⟩
    have hsnd : IsAbsorbingBy B t (Prod.snd '' S) := by
      simpa [SymHom.snd_toFun] using
        ht.image (SymHom.snd A B) (by rw [SymHom.snd_toFun]; exact Prod.snd_surjective)
    exact hB k hk _ hne2 hne ⟨t, hsnd⟩
  have hSub : IsSubdirect S := by
    constructor
    · intro a
      have ha : a ∈ Prod.fst '' S := by rw [hS1]; trivial
      obtain ⟨⟨a', b⟩, hab, rfl⟩ := ha
      exact ⟨b, hab⟩
    · intro b
      have hb : b ∈ Prod.snd '' S := by rw [hS2]; trivial
      obtain ⟨⟨a, b'⟩, hab, rfl⟩ := hb
      exact ⟨a, hab⟩
  by_cases hlink : IsLinked S
  · exact hSneU (subdirect_linked_eq_univ hA hB ht.1 hSub hlink)
  · let θ := linkedCongL ht.1 hSub
    let η := linkedCongR ht.1 hSub
    have hθne : θ ≠ SymCong.top A := by
      intro htop
      exact hlink ((linkedCongL_top_iff_isLinked ht.1 hSub).1 htop)
    have hηne : η ≠ SymCong.top B := by
      intro htop
      apply hθne
      ext a₁ a₂
      rw [SymCong.top_r]
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      obtain ⟨b₁, hb₁⟩ := hSub.1 a₁
      obtain ⟨b₂, hb₂⟩ := hSub.1 a₂
      have hηr : η.r b₁ b₂ := by rw [htop, SymCong.top_r]; trivial
      exact (linkedCongL_iff_linkedCongR ht.1 hSub hb₁ hb₂).2 hηr
    let qHom : SymHom (A.prod B) (θ.quotAlg.prod η.quotAlg) :=
      { toFun := fun p ↦ (θ.mkHom.toFun p.1, η.mkHom.toFun p.2)
        map_op := fun hr x ↦ by
          rw [SymAlg.prod_op, SymAlg.prod_op]
          exact Prod.ext (θ.mkHom.map_op hr (Prod.fst ∘ x)) (η.mkHom.map_op hr (Prod.snd ∘ x)) }
    have hqSurj : Function.Surjective qHom.toFun := by
      rintro ⟨qa, qb⟩
      obtain ⟨a, rfl⟩ := θ.mkHom_surjective qa
      obtain ⟨b, rfl⟩ := η.mkHom_surjective qb
      exact ⟨(a, b), rfl⟩
    have hSq : IsAbsorbingBy (θ.quotAlg.prod η.quotAlg) t (qHom.toFun '' S) :=
      ht.image qHom hqSurj
    let qb₀ := η.mkHom.toFun b₀
    have hsing_abs : IsAbsorbing η.quotAlg k {qb₀} := by
      refine ⟨t, isSubalg_singleton η.quotAlg qb₀, isSubalg_univ _, Set.subset_univ _, ?_⟩
      intro y j _ hy
      have hqa : ∀ i : Fin k, i ≠ j → (θ.mkHom.toFun a₀, y i) ∈ qHom.toFun '' S := by
        intro i hi
        rw [hy i hi]
        exact ⟨(a₀, b₀), hab₀, rfl⟩
      have hmem := hSq.2.2.2 (fun i ↦ (θ.mkHom.toFun a₀, y i)) j (fun _ ↦ trivial) hqa
      rw [SymTerm.eval_prod] at hmem
      have hfst : Prod.fst ∘ (fun i : Fin k ↦ (θ.mkHom.toFun a₀, y i)) =
          fun _ ↦ θ.mkHom.toFun a₀ := rfl
      have hsnd : Prod.snd ∘ (fun i : Fin k ↦ (θ.mkHom.toFun a₀, y i)) = y := rfl
      rw [hfst, hsnd, SymTerm.eval_const] at hmem
      obtain ⟨⟨a', b'⟩, hab', hEq⟩ := hmem
      have ha' : θ.r a' a₀ := (θ.mkHom_eq_iff).1 (congrArg Prod.fst hEq)
      have hb' : η.mkHom.toFun b' = t.eval η.quotAlg y := congrArg Prod.snd hEq
      have hηeq : η.r b' b₀ := (linkedCongL_iff_linkedCongR ht.1 hSub hab' hab₀).1 ha'
      change t.eval η.quotAlg y = qb₀
      rw [← hb']
      exact (η.mkHom_eq_iff).2 hηeq
    have hη_absfree : IsAbsFree23 η.quotAlg := hB.of_surj η.mkHom η.mkHom_surjective
    have hneU_sing : ({qb₀} : Set (Quotient η.toSetoid)) ≠ Set.univ := by
      intro hU
      apply hηne
      ext b₁ b₂
      rw [SymCong.top_r]
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      have h1 : η.mkHom.toFun b₁ ∈ ({qb₀} : Set _) := by rw [hU]; trivial
      have h2 : η.mkHom.toFun b₂ ∈ ({qb₀} : Set _) := by rw [hU]; trivial
      exact (η.mkHom_eq_iff).1 (h1.trans h2.symm)
    exact hη_absfree k hk {qb₀} ⟨qb₀, rfl⟩ hneU_sing hsing_abs

/-- Finite indexed product of `IsAbsFree23` algebras is `IsAbsFree23`. -/
theorem IsAbsFree23.pi {ι : Type u} [Finite ι] {β : ι → Type v}
    [∀ i, Finite (β i)] {F : ∀ i, SymAlg (β i)} (hF : ∀ i, IsAbsFree23 (F i)) :
    IsAbsFree23 (SymAlg.pi F) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hfin : ∀ (s : Finset ι), IsAbsFree23 (SymAlg.pi (fun i : ↥s ↦ F i.1)) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      have : Subsingleton (∀ i : ↥(∅ : Finset ι), β i.1) :=
        ⟨fun f g ↦ funext fun i ↦ (Finset.notMem_empty i.1 i.2).elim⟩
      exact IsAbsFree23.of_subsingleton _
    | @insert a s _ ih =>
      have : ∀ i : ↥s, Fintype (β i.1) := fun i ↦ Fintype.ofFinite _
      have : Finite (∀ i : ↥s, β i.1) := Fintype.finite inferInstance
      have hprod : IsAbsFree23 ((F a).prod (SymAlg.pi (fun i : ↥s ↦ F i.1))) :=
        (hF a).prod ih
      let φ : SymHom ((F a).prod (SymAlg.pi (fun i : ↥s ↦ F i.1)))
          (SymAlg.pi (fun i : ↥(insert a s) ↦ F i.1)) :=
        { toFun := fun p i ↦
            if h : i.1 = a then Eq.rec (motive := fun x _ ↦ β x) p.1 h.symm
            else p.2 ⟨i.1, (Finset.mem_insert.1 i.2).resolve_left h⟩
          map_op := fun {r} hr x ↦ by
            funext i
            rw [SymAlg.pi_op]
            by_cases h : i.1 = a
            · cases i with | mk iv hi =>
              dsimp at h; subst h
              simp [SymAlg.prod_op]; rfl
            · simp [h, SymAlg.pi_op] }
      have hφ_surj : Function.Surjective φ.toFun := by
        intro z
        refine ⟨(z ⟨a, Finset.mem_insert_self a s⟩,
          fun i ↦ z ⟨i.1, Finset.mem_insert_of_mem i.2⟩), ?_⟩
        funext i
        by_cases h : i.1 = a
        · cases i with | mk iv hi =>
          dsimp at h; subst h; simp [φ]
        · simp [φ, h]
      exact hprod.of_surj φ hφ_surj
  let ψ : SymHom (SymAlg.pi (fun i : ↥(Finset.univ : Finset ι) ↦ F i.1)) (SymAlg.pi F) :=
    { toFun := fun z i ↦ z ⟨i, Finset.mem_univ i⟩
      map_op := fun hr x ↦ by funext i; rw [SymAlg.pi_op, SymAlg.pi_op]; rfl }
  have hψ_surj : Function.Surjective ψ.toFun := fun z ↦ ⟨fun i ↦ z i.1, rfl⟩
  exact (hfin Finset.univ).of_surj ψ hψ_surj


end CslibFrontier.Logics.Polymorphism
