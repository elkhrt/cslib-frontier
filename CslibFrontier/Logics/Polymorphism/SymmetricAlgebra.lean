module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Set.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases

/-!
# Finite Idempotent Algebras with Symmetric Operations of All Arities

This module formalizes finite idempotent algebras equipped with symmetric operations of every
positive arity (`SymAlg`), together with formal terms, subalgebras, homomorphisms, finite
products, congruences, quotient algebras, directed-cycle diagonal lemmas, absence of nontrivial
finite quasigroups, and existence and characterization of maximal congruences.

## Main definitions

- `CslibFrontier.Logics.Polymorphism.SymAlg`: an idempotent algebra equipped with symmetric
  operations `op r hr : (Fin r → α) → α` for every positive arity `r ≥ 1`.
- `CslibFrontier.Logics.Polymorphism.SymTerm`, `SymTerm.eval`: formal terms built from `{op r hr}`
  and their evaluation in a `SymAlg`.
- `CslibFrontier.Logics.Polymorphism.IsSubalg`, `SymHom`, `SymCong`, `SymAlg.prod`, `SymAlg.pi`,
  `SymCong.quotAlg`: subalgebras, homomorphisms, congruences, finite products, and quotients.

## Main results

- `CslibFrontier.Logics.Polymorphism.exists_diag_of_outdeg_pos`, `exists_diag_of_indeg_pos`: every
  subalgebra relation with positive out-degree or in-degree contains a diagonal element.
- `CslibFrontier.Logics.Polymorphism.subsingleton_of_quasigroup`: no nontrivial finite quasigroup
  exists in the variety of finite idempotent algebras with symmetric operations of all arities.
- `CslibFrontier.Logics.Polymorphism.SymCong.isSimple_quotAlg_iff_isMaxCong`,
  `SymCong.exists_maxCong_of_nontrivial`: characterization and existence of maximal congruences on
  finite nontrivial `SymAlg`s.
-/

public section

namespace CslibFrontier.Logics.Polymorphism

universe u v w

/-! ### Algebras, Terms, Subalgebras, Homomorphisms, Products, and Congruences -/

/-- An idempotent algebra equipped with symmetric operations of every positive arity `r ≥ 1`. -/
@[ext]
structure SymAlg (α : Type u) where
  /-- Symmetric idempotent `r`-ary operation for each `r > 0`. -/
  op : (r : ℕ) → 0 < r → (Fin r → α) → α
  /-- Symmetry: permuting arguments leaves `op` unchanged. -/
  op_perm : ∀ {r : ℕ} (hr : 0 < r) (x : Fin r → α) (σ : Equiv.Perm (Fin r)),
    op r hr (x ∘ σ) = op r hr x
  /-- Idempotency: `op r hr (a, ..., a) = a`. -/
  op_idem : ∀ {r : ℕ} (hr : 0 < r) (a : α), op r hr (fun _ ↦ a) = a

namespace SymAlg

/-- The binary symmetric idempotent operation `g₂`. -/
def op2 {α : Type u} (A : SymAlg α) (a b : α) : α :=
  A.op 2 (by omega) ![a, b]

/-- The ternary symmetric idempotent operation `g₃`. -/
def op3 {α : Type u} (A : SymAlg α) (a b c : α) : α :=
  A.op 3 (by omega) ![a, b, c]

lemma op2_comm {α : Type u} (A : SymAlg α) (a b : α) : A.op2 a b = A.op2 b a := by
  unfold op2
  have h : (![b, a] : Fin 2 → α) = ![a, b] ∘ Equiv.swap (0 : Fin 2) 1 := by
    ext i; fin_cases i <;> rfl
  rw [h, A.op_perm]

lemma op2_idem {α : Type u} (A : SymAlg α) (a : α) : A.op2 a a = a := by
  unfold op2
  have h : (![a, a] : Fin 2 → α) = fun _ ↦ a := by
    ext i; fin_cases i <;> rfl
  rw [h, A.op_idem]

lemma op3_idem {α : Type u} (A : SymAlg α) (a : α) : A.op3 a a a = a := by
  unfold op3
  have h : (![a, a, a] : Fin 3 → α) = fun _ ↦ a := by
    ext i; fin_cases i <;> rfl
  rw [h, A.op_idem]

/-- Product of two `SymAlg` structures. -/
def prod {α : Type u} {β : Type v} (A : SymAlg α) (B : SymAlg β) : SymAlg (α × β) where
  op r hr x := (A.op r hr (Prod.fst ∘ x), B.op r hr (Prod.snd ∘ x))
  op_perm hr x σ := by
    ext
    · exact A.op_perm hr (Prod.fst ∘ x) σ
    · exact B.op_perm hr (Prod.snd ∘ x) σ
  op_idem hr p := by
    ext
    · exact A.op_idem hr p.1
    · exact B.op_idem hr p.2

@[simp] lemma prod_op {α : Type u} {β : Type v} (A : SymAlg α) (B : SymAlg β)
    {r : ℕ} (hr : 0 < r) (x : Fin r → α × β) :
    (A.prod B).op r hr x = (A.op r hr (Prod.fst ∘ x), B.op r hr (Prod.snd ∘ x)) := by rfl

@[simp] lemma prod_op2 {α : Type u} {β : Type v} (A : SymAlg α) (B : SymAlg β)
    (p q : α × β) :
    (A.prod B).op2 p q = (A.op2 p.1 q.1, B.op2 p.2 q.2) := by
  unfold op2
  rw [prod_op]
  exact Prod.ext
    (congrArg (A.op 2 _) (funext fun i ↦ by fin_cases i <;> rfl))
    (congrArg (B.op 2 _) (funext fun i ↦ by fin_cases i <;> rfl))

/-- Indexed product of `SymAlg` structures. -/
def pi {ι : Type u} {β : ι → Type v} (F : ∀ i, SymAlg (β i)) : SymAlg (∀ i, β i) where
  op r hr x i := (F i).op r hr (fun j ↦ x j i)
  op_perm hr x σ := by
    funext i
    exact (F i).op_perm hr (fun j ↦ x j i) σ
  op_idem hr x := by
    funext i
    exact (F i).op_idem hr (x i)

@[simp] lemma pi_op {ι : Type u} {β : ι → Type v} (F : ∀ i, SymAlg (β i))
    {r : ℕ} (hr : 0 < r) (x : Fin r → ∀ i, β i) (i : ι) :
    (SymAlg.pi F).op r hr x i = (F i).op r hr (fun j ↦ x j i) := by rfl

end SymAlg

/-- Formal `k`-ary terms built from projections and the symmetric operations `{op r hr}`. -/
inductive SymTerm (k : ℕ) : Type
  | var (i : Fin k) : SymTerm k
  | op (r : ℕ) (hr : 0 < r) (args : Fin r → SymTerm k) : SymTerm k

namespace SymTerm

/-- Evaluate a `k`-ary term in a `SymAlg`. -/
@[expose] def eval {α : Type u} (A : SymAlg α) {k : ℕ} : SymTerm k → (Fin k → α) → α
  | .var i, x => x i
  | .op r hr args, x => A.op r hr (fun j ↦ (args j).eval A x)

@[simp] lemma eval_var {α : Type u} (A : SymAlg α) {k : ℕ} (i : Fin k) (x : Fin k → α) :
    (SymTerm.var i).eval A x = x i := rfl

@[simp] lemma eval_op {α : Type u} (A : SymAlg α) {k r : ℕ} (hr : 0 < r)
    (args : Fin r → SymTerm k) (x : Fin k → α) :
    (SymTerm.op r hr args).eval A x = A.op r hr (fun j ↦ (args j).eval A x) := rfl

lemma eval_const {α : Type u} (A : SymAlg α) {k : ℕ} (t : SymTerm k) (a : α) :
    t.eval A (fun _ ↦ a) = a := by
  induction t with
  | var i => rfl
  | op r hr args ih =>
    simp only [eval_op]
    have h : (fun j ↦ (args j).eval A (fun _ ↦ a)) = fun _ ↦ a := by
      funext j; exact ih j
    rw [h, A.op_idem]

/-- Substitute `m`-ary terms into the `k` variables of a `k`-ary term. -/
@[expose] def subst {k m : ℕ} : SymTerm k → (Fin k → SymTerm m) → SymTerm m
  | .var i, s => s i
  | .op r hr args, s => .op r hr (fun j ↦ (args j).subst s)

lemma eval_subst {α : Type u} (A : SymAlg α) {k m : ℕ} (t : SymTerm k)
    (s : Fin k → SymTerm m) (x : Fin m → α) :
    (t.subst s).eval A x = t.eval A (fun i ↦ (s i).eval A x) := by
  induction t with
  | var i => rfl
  | op r hr args ih =>
    simp only [subst, eval_op]
    congr 1; funext j; exact ih j

/-- Binary operation term `g₂(t₁, t₂)`. -/
def op2 {k : ℕ} (t₁ t₂ : SymTerm k) : SymTerm k :=
  .op 2 (by omega) ![t₁, t₂]

lemma eval_op2 {α : Type u} (A : SymAlg α) {k : ℕ} (t₁ t₂ : SymTerm k) (x : Fin k → α) :
    (op2 t₁ t₂).eval A x = A.op2 (t₁.eval A x) (t₂.eval A x) := by
  simp only [op2, eval_op, SymAlg.op2]
  congr 1; ext i; fin_cases i <;> rfl

lemma eval_prod {α : Type u} {β : Type v} (A : SymAlg α) (B : SymAlg β) {k : ℕ}
    (t : SymTerm k) (x : Fin k → α × β) :
    t.eval (A.prod B) x = (t.eval A (Prod.fst ∘ x), t.eval B (Prod.snd ∘ x)) := by
  induction t with
  | var i => rfl
  | op r hr args ih =>
    simp only [eval_op, SymAlg.prod_op]
    exact Prod.ext
      (congrArg (A.op r hr) (funext fun j ↦ congrArg Prod.fst (ih j)))
      (congrArg (B.op r hr) (funext fun j ↦ congrArg Prod.snd (ih j)))

lemma eval_pi {ι : Type u} {β : ι → Type v} (F : ∀ i, SymAlg (β i)) {k : ℕ}
    (t : SymTerm k) (x : Fin k → ∀ i, β i) (i : ι) :
    t.eval (SymAlg.pi F) x i = t.eval (F i) (fun j ↦ x j i) := by
  induction t with
  | var m => rfl
  | op r hr args ih =>
    simp only [eval_op, SymAlg.pi_op]
    congr 1; funext j; exact ih j

end SymTerm

/-- A subset `S ⊆ α` is a subalgebra of `A` if it is closed under all `A.op r hr`. -/
def IsSubalg {α : Type u} (A : SymAlg α) (S : Set α) : Prop :=
  ∀ {r : ℕ} (hr : 0 < r) (x : Fin r → α), (∀ i, x i ∈ S) → A.op r hr x ∈ S

lemma IsSubalg.mk {α : Type u} {A : SymAlg α} {S : Set α}
    (h : ∀ {r : ℕ} (hr : 0 < r) (x : Fin r → α), (∀ i, x i ∈ S) → A.op r hr x ∈ S) :
    IsSubalg A S := h

lemma IsSubalg.op_mem {α : Type u} {A : SymAlg α} {S : Set α} (hS : IsSubalg A S)
    {r : ℕ} (hr : 0 < r) (x : Fin r → α) (hx : ∀ i, x i ∈ S) : A.op r hr x ∈ S :=
  hS hr x hx

lemma IsSubalg.op2_mem {α : Type u} {A : SymAlg α} {S : Set α} (hS : IsSubalg A S)
    {a b : α} (ha : a ∈ S) (hb : b ∈ S) : A.op2 a b ∈ S :=
  hS (by omega) ![a, b] (fun i ↦ by fin_cases i <;> assumption)

lemma IsSubalg.eval_mem {α : Type u} {A : SymAlg α} {S : Set α} (hS : IsSubalg A S)
    {k : ℕ} (t : SymTerm k) {x : Fin k → α} (hx : ∀ i, x i ∈ S) : t.eval A x ∈ S := by
  induction t with
  | var i => exact hx i
  | op r hr args ih => exact hS hr _ (fun j ↦ ih j)

lemma isSubalg_univ {α : Type u} (A : SymAlg α) : IsSubalg A Set.univ :=
  fun _ _ _ ↦ trivial

lemma isSubalg_singleton {α : Type u} (A : SymAlg α) (a : α) : IsSubalg A {a} := by
  intro r hr x hx
  have h : x = fun _ ↦ a := by funext i; exact hx i
  rw [h, A.op_idem]
  rfl

lemma IsSubalg.inter {α : Type u} {A : SymAlg α} {S T : Set α}
    (hS : IsSubalg A S) (hT : IsSubalg A T) : IsSubalg A (S ∩ T) :=
  fun hr x hx ↦ ⟨hS hr x (fun i ↦ (hx i).1), hT hr x (fun i ↦ (hx i).2)⟩

lemma isSubalg_iInter {α : Type u} {ι : Sort*} {A : SymAlg α} {S : ι → Set α}
    (hS : ∀ i, IsSubalg A (S i)) : IsSubalg A (⋂ i, S i) := by
  intro r hr x hx
  rw [Set.mem_iInter]
  intro i
  exact hS i hr x (fun j ↦ (Set.mem_iInter.1 (hx j)) i)

lemma IsSubalg.prod {α : Type u} {β : Type v} {A : SymAlg α} {B : SymAlg β}
    {S : Set α} {T : Set β} (hS : IsSubalg A S) (hT : IsSubalg B T) :
    IsSubalg (A.prod B) (S ×ˢ T) :=
  fun hr _ hx ↦ ⟨hS hr _ (fun i ↦ (hx i).1), hT hr _ (fun i ↦ (hx i).2)⟩

/-- Restricting a `SymAlg` to a subalgebra subtype. -/
def IsSubalg.subtypeAlg {α : Type u} {A : SymAlg α} {S : Set α} (hS : IsSubalg A S) :
    SymAlg S where
  op r hr x := ⟨A.op r hr (fun i ↦ (x i).1), hS hr _ (fun i ↦ (x i).2)⟩
  op_perm hr x σ := Subtype.ext (A.op_perm hr (fun i ↦ (x i).1) σ)
  op_idem hr a := Subtype.ext (A.op_idem hr a.1)

@[simp] lemma IsSubalg.subtypeAlg_op_val {α : Type u} {A : SymAlg α} {S : Set α}
    (hS : IsSubalg A S) {r : ℕ} (hr : 0 < r) (x : Fin r → S) :
    (hS.subtypeAlg.op r hr x).1 = A.op r hr (Subtype.val ∘ x) := by rfl

/-- A homomorphism between `SymAlg` structures. -/
@[ext]
structure SymHom {α : Type u} {β : Type v} (A : SymAlg α) (B : SymAlg β) where
  /-- Underlying function. -/
  toFun : α → β
  /-- Compatibility with every symmetric operation `op r hr`. -/
  map_op : ∀ {r : ℕ} (hr : 0 < r) (x : Fin r → α),
    toFun (A.op r hr x) = B.op r hr (toFun ∘ x)

namespace SymHom

variable {α : Type u} {β : Type v} {γ : Type w} {A : SymAlg α} {B : SymAlg β} {C : SymAlg γ}

lemma map_eval (f : SymHom A B) {k : ℕ} (t : SymTerm k) (x : Fin k → α) :
    f.toFun (t.eval A x) = t.eval B (f.toFun ∘ x) := by
  induction t with
  | var i => rfl
  | op r hr args ih =>
    simp only [SymTerm.eval_op, f.map_op]
    congr 1; funext j; exact ih j

lemma isSubalg_preimage (f : SymHom A B) {S : Set β} (hS : IsSubalg B S) :
    IsSubalg A (f.toFun ⁻¹' S) := by
  intro r hr x hx
  change f.toFun (A.op r hr x) ∈ S
  rw [f.map_op]
  exact hS hr _ hx

lemma isSubalg_image (f : SymHom A B) {S : Set α} (hS : IsSubalg A S) :
    IsSubalg B (f.toFun '' S) := by
  intro r hr y hy
  choose x hxS hxf using hy
  refine ⟨A.op r hr x, hS hr x hxS, ?_⟩
  rw [f.map_op]
  congr 1; funext i; exact hxf i

/-- Composition of homomorphisms. -/
def comp (g : SymHom B C) (f : SymHom A B) : SymHom A C where
  toFun := g.toFun ∘ f.toFun
  map_op hr x := by
    simp only [Function.comp_apply, f.map_op, g.map_op]
    rfl

/-- Inclusion of a subalgebra as a homomorphism. -/
def subtypeVal {S : Set α} (hS : IsSubalg A S) : SymHom hS.subtypeAlg A where
  toFun := Subtype.val
  map_op _ _ := rfl

/-- First projection of a product algebra. -/
def fst (A : SymAlg α) (B : SymAlg β) : SymHom (A.prod B) A where
  toFun := Prod.fst
  map_op _ _ := rfl

@[simp] lemma fst_toFun (A : SymAlg α) (B : SymAlg β) : (fst A B).toFun = Prod.fst := by rfl

/-- Second projection of a product algebra. -/
def snd (A : SymAlg α) (B : SymAlg β) : SymHom (A.prod B) B where
  toFun := Prod.snd
  map_op _ _ := rfl

@[simp] lemma snd_toFun (A : SymAlg α) (B : SymAlg β) : (snd A B).toFun = Prod.snd := by rfl

/-- Coordinate projection of an indexed product algebra. -/
def evalPi {ι : Type*} {δ : ι → Type*} (F : ∀ i, SymAlg (δ i)) (i : ι) :
    SymHom (SymAlg.pi F) (F i) where
  toFun z := z i
  map_op _ _ := rfl

@[simp] lemma evalPi_apply {ι : Type*} {δ : ι → Type*} (F : ∀ i, SymAlg (δ i)) (i : ι)
    (z : ∀ j, δ j) : (evalPi F i).toFun z = z i := by rfl

@[simp] lemma comp_apply (g : SymHom B C) (f : SymHom A B) (a : α) :
    (g.comp f).toFun a = g.toFun (f.toFun a) := by rfl

@[simp] lemma subtypeVal_apply {S : Set α} (hS : IsSubalg A S) (a : S) :
    (subtypeVal hS).toFun a = a.1 := by rfl

end SymHom

/-- A congruence on a `SymAlg`: an equivalence relation compatible with all `op r hr`. -/
@[ext]
structure SymCong {α : Type u} (A : SymAlg α) where
  /-- Underlying equivalence relation. -/
  r : α → α → Prop
  /-- Reflexivity. -/
  refl : ∀ x, r x x
  /-- Symmetry. -/
  symm : ∀ {x y}, r x y → r y x
  /-- Transitivity. -/
  trans : ∀ {x y z}, r x y → r y z → r x z
  /-- Compatibility with every symmetric operation `op r hr`. -/
  op_rel : ∀ {n : ℕ} (hn : 0 < n) (x y : Fin n → α), (∀ i, r (x i) (y i)) →
    r (A.op n hn x) (A.op n hn y)

namespace SymCong

variable {α : Type u} {A : SymAlg α}

/-- Setoid associated to a congruence. -/
def toSetoid (θ : SymCong A) : Setoid α where
  r := θ.r
  iseqv := ⟨θ.refl, fun h ↦ θ.symm h, fun h₁ h₂ ↦ θ.trans h₁ h₂⟩

lemma toSetoid_r (θ : SymCong A) (x y : α) : θ.toSetoid.r x y ↔ θ.r x y := by rfl

/-- Quotient `SymAlg` by a congruence. -/
noncomputable def quotAlg (θ : SymCong A) : SymAlg (Quotient θ.toSetoid) where
  op n hn x :=
    Quotient.mk θ.toSetoid (A.op n hn (fun i ↦ Quotient.out (x i)))
  op_perm {n} hn x σ := by
    apply Quotient.sound
    change θ.r _ _
    have hperm := A.op_perm hn (fun i ↦ Quotient.out (x i)) σ
    rw [← hperm]
    exact θ.refl _
  op_idem {n} hn q := by
    change Quotient.mk θ.toSetoid (A.op n hn (fun _ ↦ Quotient.out q)) = q
    rw [A.op_idem]
    exact Quotient.out_eq q

/-- Quotient homomorphism `A → A / θ`. -/
noncomputable def mkHom (θ : SymCong A) : SymHom A θ.quotAlg where
  toFun := Quotient.mk θ.toSetoid
  map_op {n} hn x := by
    apply Quotient.sound
    change θ.r (A.op n hn x) (A.op n hn (fun i ↦ Quotient.out (Quotient.mk θ.toSetoid (x i))))
    apply θ.op_rel hn
    intro i
    exact θ.symm (Quotient.exact (Quotient.out_eq (Quotient.mk θ.toSetoid (x i))))

@[simp] lemma mkHom_apply (θ : SymCong A) (x : α) :
    θ.mkHom.toFun x = Quotient.mk θ.toSetoid x := by rfl

lemma mkHom_surjective (θ : SymCong A) : Function.Surjective θ.mkHom.toFun :=
  fun q ↦ Quotient.exists_rep q

lemma mkHom_eq_iff (θ : SymCong A) {x y : α} :
    θ.mkHom.toFun x = θ.mkHom.toFun y ↔ θ.r x y :=
  Quotient.eq (r := θ.toSetoid)

lemma isSubalg_class (θ : SymCong A) (a : α) : IsSubalg A {x | θ.r x a} := by
  intro r hr x hx
  have h := θ.op_rel hr x (fun _ ↦ a) hx
  rw [A.op_idem] at h
  exact h

/-- Equality congruence `0_A`. -/
def bot (A : SymAlg α) : SymCong A where
  r := Eq
  refl _ := rfl
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂
  op_rel _ _ _ h := by congr 1; funext i; exact h i

@[simp] lemma bot_r (A : SymAlg α) (x y : α) : (bot A).r x y ↔ x = y := by rfl

/-- Total congruence `1_A`. -/
def top (A : SymAlg α) : SymCong A where
  r _ _ := True
  refl _ := trivial
  symm _ := trivial
  trans _ _ := trivial
  op_rel _ _ _ _ := trivial

@[simp] lemma top_r (A : SymAlg α) (x y : α) : (top A).r x y ↔ True := by rfl

/-- Kernel congruence of a homomorphism. -/
def ker {β : Type v} {B : SymAlg β} (f : SymHom A B) : SymCong A where
  r x y := f.toFun x = f.toFun y
  refl _ := rfl
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂
  op_rel hn x y h := by
    rw [f.map_op hn, f.map_op hn]
    congr 1; funext i; exact h i

@[simp] lemma ker_r {β : Type v} {B : SymAlg β} (f : SymHom A B) (x y : α) :
    (ker f).r x y ↔ f.toFun x = f.toFun y := by rfl

/-- Intersection of a family of congruences. -/
def iInf {ι : Sort*} (F : ι → SymCong A) : SymCong A where
  r x y := ∀ i, (F i).r x y
  refl x i := (F i).refl x
  symm h i := (F i).symm (h i)
  trans h₁ h₂ i := (F i).trans (h₁ i) (h₂ i)
  op_rel hn x y h i := (F i).op_rel hn x y (fun j ↦ h j i)

@[simp] lemma iInf_r {ι : Sort*} (F : ι → SymCong A) (x y : α) :
    (iInf F).r x y ↔ ∀ i, (F i).r x y := by rfl

/-- Pullback of a congruence along a homomorphism. -/
def comap {β : Type v} {B : SymAlg β} (f : SymHom A B) (η : SymCong B) : SymCong A where
  r x y := η.r (f.toFun x) (f.toFun y)
  refl x := η.refl _
  symm h := η.symm h
  trans h₁ h₂ := η.trans h₁ h₂
  op_rel hn x y h := by
    rw [f.map_op hn, f.map_op hn]
    exact η.op_rel hn (f.toFun ∘ x) (f.toFun ∘ y) h

@[simp] lemma comap_r {β : Type v} {B : SymAlg β} (f : SymHom A B) (η : SymCong B) (x y : α) :
    (comap f η).r x y ↔ η.r (f.toFun x) (f.toFun y) := by rfl

/-- Pushforward of a congruence `η ≥ θ` to `A / θ`. -/
def pushQuot (θ η : SymCong A) (hle : ∀ x y, θ.r x y → η.r x y) : SymCong θ.quotAlg where
  r := Quotient.lift₂ η.r (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ propext ⟨
    fun h ↦ η.trans (η.symm (hle _ _ h₁)) (η.trans h (hle _ _ h₂)),
    fun h ↦ η.trans (hle _ _ h₁) (η.trans h (η.symm (hle _ _ h₂)))⟩)
  refl q := Quotient.inductionOn q (fun a ↦ η.refl a)
  symm {q₁ q₂} := Quotient.inductionOn₂ q₁ q₂ (fun _ _ h ↦ η.symm h)
  trans {q₁ q₂ q₃} := Quotient.inductionOn₃ q₁ q₂ q₃ (fun _ _ _ h₁ h₂ ↦ η.trans h₁ h₂)
  op_rel hn x y h := by
    change η.r (A.op _ hn (fun i ↦ Quotient.out (x i)))
      (A.op _ hn (fun i ↦ Quotient.out (y i)))
    apply η.op_rel hn
    intro i
    have hi := h i
    have hx : Quotient.mk θ.toSetoid (Quotient.out (x i)) = x i := Quotient.out_eq (x i)
    have hy : Quotient.mk θ.toSetoid (Quotient.out (y i)) = y i := Quotient.out_eq (y i)
    rw [← hx, ← hy] at hi
    exact hi

lemma pushQuot_r (θ η : SymCong A) (hle : ∀ x y, θ.r x y → η.r x y) (x y : α) :
    (pushQuot θ η hle).r (θ.mkHom.toFun x) (θ.mkHom.toFun y) ↔ η.r x y := by rfl

/-- First isomorphism theorem: a surjective homomorphism `f : A → B` induces an equivalence
between `A / ker f` and `B`. -/
noncomputable def quotKerEquiv {β : Type v} {B : SymAlg β} (f : SymHom A B)
    (hf : Function.Surjective f.toFun) :
    Equiv (Quotient (ker f).toSetoid) β :=
  Equiv.ofBijective
    (Quotient.lift f.toFun (fun _ _ h ↦ h))
    ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂ q₁ q₂ (fun _ _ h' ↦ Quotient.sound h') h,
     fun b ↦ let ⟨a, ha⟩ := hf b; ⟨Quotient.mk _ a, ha⟩⟩

/-- A `SymAlg` is simple if it is nontrivial and has only `bot` and `top` congruences. -/
@[expose] def IsSimple (A : SymAlg α) : Prop :=
  Nontrivial α ∧ ∀ θ : SymCong A, θ = bot A ∨ θ = top A

/-- A congruence `θ` is maximal if `θ ≠ top` and no congruence lies strictly between `θ` and
`top`. -/
@[expose] def IsMaxCong (θ : SymCong A) : Prop :=
  θ ≠ top A ∧ ∀ η : SymCong A, (∀ x y, θ.r x y → η.r x y) → η = θ ∨ η = top A

lemma isSimple_quotAlg_iff_isMaxCong (θ : SymCong A) :
    IsSimple θ.quotAlg ↔ IsMaxCong θ := by
  constructor
  · rintro ⟨hnt, hsimp⟩
    refine ⟨?_, ?_⟩
    · intro htop
      obtain ⟨q₁, q₂, hne⟩ := hnt
      refine Quotient.inductionOn₂ q₁ q₂ (fun a b hab ↦ hab ?_) hne
      apply Quotient.sound
      change θ.r a b
      rw [htop]; trivial
    · intro η hle
      rcases hsimp (pushQuot θ η hle) with hbot | htop
      · left
        ext x y
        constructor
        · intro hxy
          have hq : (pushQuot θ η hle).r (θ.mkHom.toFun x) (θ.mkHom.toFun y) :=
            (pushQuot_r θ η hle x y).2 hxy
          rw [hbot, bot_r] at hq
          exact (θ.mkHom_eq_iff).1 hq
        · exact hle x y
      · right
        ext x y
        constructor
        · intro _; trivial
        · intro _
          have hq : (pushQuot θ η hle).r (θ.mkHom.toFun x) (θ.mkHom.toFun y) := by
            rw [htop, top_r]; trivial
          exact (pushQuot_r θ η hle x y).1 hq
  · rintro ⟨hneTop, hmax⟩
    refine ⟨?_, ?_⟩
    · have : ∃ x y, ¬ θ.r x y := by
        by_contra hall
        push Not at hall
        apply hneTop
        ext x y
        exact ⟨fun _ ↦ trivial, fun _ ↦ hall x y⟩
      obtain ⟨x, y, hxy⟩ := this
      exact ⟨θ.mkHom.toFun x, θ.mkHom.toFun y, fun h ↦ hxy ((θ.mkHom_eq_iff).1 h)⟩
    · intro ξ
      have hle : ∀ x y, θ.r x y → (comap θ.mkHom ξ).r x y := by
        intro x y hxy
        rw [comap_r, (θ.mkHom_eq_iff).2 hxy]
        exact ξ.refl _
      rcases hmax (comap θ.mkHom ξ) hle with hEq | hTop
      · left
        ext q₁ q₂
        refine Quotient.inductionOn₂ q₁ q₂ (fun a b ↦ ?_)
        rw [bot_r]
        constructor
        · intro h
          have hab : (comap θ.mkHom ξ).r a b := (comap_r θ.mkHom ξ a b).2 h
          rw [hEq] at hab
          exact (θ.mkHom_eq_iff).2 hab
        · intro h
          rw [h]; exact ξ.refl _
      · right
        ext q₁ q₂
        refine Quotient.inductionOn₂ q₁ q₂ (fun a b ↦ ?_)
        rw [top_r]
        constructor
        · intro _; trivial
        · intro _
          have hab : (comap θ.mkHom ξ).r a b := by rw [hTop, top_r]; trivial
          exact (comap_r θ.mkHom ξ a b).1 hab

lemma exists_maxCong_ge [Finite α] (θ : SymCong A) (hθ : θ ≠ top A) :
    ∃ η : SymCong A, (∀ x y, θ.r x y → η.r x y) ∧ IsMaxCong η := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let P : Set (SymCong A) := {η | η ≠ top A ∧ ∀ x y, θ.r x y → η.r x y}
  have hPne : P.Nonempty := ⟨θ, hθ, fun _ _ h ↦ h⟩
  let toSet : SymCong A → Set (α × α) := fun η ↦ {p | η.r p.1 p.2}
  have hPfin : P.Finite := by
    refine Set.Finite.of_finite_image (f := toSet) (Set.toFinite _) ?_
    intro η₁ _ η₂ _ hEq
    ext x y
    exact Set.ext_iff.1 hEq (x, y)
  let f : SymCong A → ℕ := fun η ↦ (Finset.univ.filter fun p : α × α ↦ η.r p.1 p.2).card
  obtain ⟨η, hηmem, hηmax⟩ :=
    Finset.exists_max_image hPfin.toFinset f (by simpa [Set.Finite.toFinset_nonempty] using hPne)
  have hηP : η ∈ P := hPfin.mem_toFinset.1 hηmem
  refine ⟨η, hηP.2, hηP.1, ?_⟩
  intro ξ hle
  by_cases htop : ξ = top A
  · exact Or.inr htop
  · left
    have hξP : ξ ∈ P := ⟨htop, fun x y h ↦ hle x y (hηP.2 x y h)⟩
    have hsub : (Finset.univ.filter fun p : α × α ↦ η.r p.1 p.2) ⊆
        (Finset.univ.filter fun p : α × α ↦ ξ.r p.1 p.2) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hle p.1 p.2 hp
    have hcard : f ξ ≤ f η := hηmax ξ (hPfin.mem_toFinset.2 hξP)
    have hEqFin : (Finset.univ.filter fun p : α × α ↦ η.r p.1 p.2) =
        (Finset.univ.filter fun p : α × α ↦ ξ.r p.1 p.2) :=
      Finset.eq_of_subset_of_card_le hsub hcard
    ext x y
    have hmem := Finset.ext_iff.1 hEqFin (x, y)
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hmem.symm

lemma exists_maxCong_of_nontrivial [Finite α] [Nontrivial α] (A : SymAlg α) :
    ∃ η : SymCong A, IsMaxCong η := by
  have hbot : bot A ≠ top A := by
    intro h
    obtain ⟨x, y, hxy⟩ := exists_pair_ne α
    have : (bot A).r x y := by rw [h, top_r]; trivial
    exact hxy ((bot_r A x y).1 this)
  obtain ⟨η, _, hmax⟩ := exists_maxCong_ge (bot A) hbot
  exact ⟨η, hmax⟩

end SymCong

/-! ### Directed-Cycle Fixed Points and No Quasigroup Theorem -/

/-- If `R ⊆ S × S` is a subalgebra of `A × A` (with `S` finite and nonempty) such that every
`a ∈ S` has an out-neighbor in `R`, then `R` contains a diagonal element `(a, a)`. -/
theorem exists_diag_of_outdeg_pos {α : Type u} [Finite α] {A : SymAlg α}
    {S : Set α} {R : Set (α × α)}
    (hS : IsSubalg A S) (hR : IsSubalg (A.prod A) R)
    (hSne : S.Nonempty) (_hRS : ∀ p ∈ R, p.1 ∈ S ∧ p.2 ∈ S)
    (hout : ∀ a ∈ S, ∃ b ∈ S, (a, b) ∈ R) :
    ∃ a ∈ S, (a, a) ∈ R := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨a₀, ha₀⟩ := hSne
  let step : {x // x ∈ S} → {x // x ∈ S} := fun x ↦
    ⟨Classical.choose (hout x.1 x.2), (Classical.choose_spec (hout x.1 x.2)).1⟩
  have hstep_mem : ∀ x : {x // x ∈ S}, (x.1, (step x).1) ∈ R :=
    fun x ↦ (Classical.choose_spec (hout x.1 x.2)).2
  let seq : ℕ → {x // x ∈ S} := fun k ↦ step^[k] ⟨a₀, ha₀⟩
  have hcard :
      Fintype.card {x // x ∈ S} < Fintype.card (Fin (Fintype.card {x // x ∈ S} + 1)) := by
    simp
  obtain ⟨i, j, hij, hEq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card {x // x ∈ S} + 1) ↦ seq k.1)
      hcard
  wlog hlt : i.1 < j.1 generalizing i j
  · exact this j i hij.symm hEq.symm
      (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hij).symm)
  let m : ℕ := j.1 - i.1
  have hm : 0 < m := Nat.sub_pos_of_lt hlt
  let cyc : Fin m → α := fun t ↦ (seq (i.1 + t.1)).1
  have hcyc_mem : ∀ t : Fin m, cyc t ∈ S := fun t ↦ (seq (i.1 + t.1)).2
  let shift : Equiv.Perm (Fin m) :=
    { toFun := fun t ↦ ⟨(t.1 + 1) % m, Nat.mod_lt _ hm⟩
      invFun := fun t ↦ ⟨(t.1 + m - 1) % m, Nat.mod_lt _ hm⟩
      left_inv := fun t ↦ by
        ext; dsimp
        by_cases h1 : t.1 + 1 < m
        · have hm1 : (t.1 + 1) % m = t.1 + 1 := Nat.mod_eq_of_lt h1
          rw [hm1]
          have : t.1 + 1 + m - 1 = t.1 + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt t.2]
        · have ht : t.1 + 1 = m := by omega
          rw [ht, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
      right_inv := fun t ↦ by
        ext; dsimp
        by_cases h0 : t.1 = 0
        · rw [h0, Nat.zero_add]
          have hm1 : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
          rw [hm1]
          have h1 : m - 1 + 1 = m := by omega
          rw [h1, Nat.mod_self]
        · have h1 : t.1 + m - 1 = (t.1 - 1) + m := by omega
          rw [h1, Nat.add_mod_right]
          have hm1 : (t.1 - 1) % m = t.1 - 1 := Nat.mod_eq_of_lt (by omega)
          rw [hm1]
          have h2 : t.1 - 1 + 1 = t.1 := by omega
          rw [h2, Nat.mod_eq_of_lt t.2] }
  have hedge : ∀ t : Fin m, (cyc t, cyc (shift t)) ∈ R := by
    intro t
    have hstep_t := hstep_mem (seq (i.1 + t.1))
    have hseq_succ : step (seq (i.1 + t.1)) = seq (i.1 + t.1 + 1) := by
      simp only [seq, Function.iterate_succ_apply']
    rw [hseq_succ] at hstep_t
    have hshift_eq : seq (i.1 + t.1 + 1) = seq (i.1 + (shift t).1) := by
      by_cases h1 : t.1 + 1 < m
      · have hs : (shift t).1 = t.1 + 1 := Nat.mod_eq_of_lt h1
        rw [hs, Nat.add_assoc]
      · have ht : t.1 + 1 = m := by omega
        have hs : (shift t).1 = 0 := by simp [shift, ht]
        have hj : i.1 + t.1 + 1 = j.1 := by omega
        simp [hs, hj, ← hEq]
    rw [hshift_eq] at hstep_t
    exact hstep_t
  let astar : α := A.op m hm cyc
  refine ⟨astar, hS hm cyc hcyc_mem, ?_⟩
  have hprod := hR hm (fun t ↦ (cyc t, cyc (shift t))) hedge
  have hfst : Prod.fst ∘ (fun t ↦ (cyc t, cyc (shift t))) = cyc := rfl
  have hsnd : Prod.snd ∘ (fun t ↦ (cyc t, cyc (shift t))) = cyc ∘ shift := rfl
  change (A.op m hm (Prod.fst ∘ _), A.op m hm (Prod.snd ∘ _)) ∈ R at hprod
  rw [hfst, hsnd, A.op_perm] at hprod
  exact hprod

/-- Symmetric version for positive in-degree: every `b ∈ S` has an in-neighbor in `R`. -/
theorem exists_diag_of_indeg_pos {α : Type u} [Finite α] {A : SymAlg α}
    {S : Set α} {R : Set (α × α)}
    (hS : IsSubalg A S) (hR : IsSubalg (A.prod A) R)
    (hSne : S.Nonempty) (hRS : ∀ p ∈ R, p.1 ∈ S ∧ p.2 ∈ S)
    (hin : ∀ b ∈ S, ∃ a ∈ S, (a, b) ∈ R) :
    ∃ a ∈ S, (a, a) ∈ R := by
  let Rrev : Set (α × α) := {p | (p.2, p.1) ∈ R}
  have hRrev : IsSubalg (A.prod A) Rrev := fun hr x hx ↦ hR hr (fun i ↦ ((x i).2, (x i).1)) hx
  obtain ⟨a, haS, haR⟩ := exists_diag_of_outdeg_pos hS hRrev hSne
    (fun p hp ↦ ⟨(hRS _ hp).2, (hRS _ hp).1⟩) hin
  exact ⟨a, haS, haR⟩

@[instance_reducible]
private def mkAddCommGroup {γ : Type w} (add : γ → γ → γ) (e : γ) (neg : γ → γ)
    (hassoc : ∀ x y z, add (add x y) z = add x (add y z))
    (hzero : ∀ x, add e x = x) (haddz : ∀ x, add x e = x)
    (hneg : ∀ x, add (neg x) x = e) (hcomm : ∀ x y, add x y = add y x) :
    AddCommGroup γ :=
  let : Zero γ := ⟨e⟩
  let : Add γ := ⟨add⟩
  let : Neg γ := ⟨neg⟩
  { add := add
    add_assoc := hassoc
    zero := e
    zero_add := hzero
    add_zero := haddz
    nsmul := nsmulRec
    neg := neg
    zsmul := zsmulRec
    neg_add_cancel := hneg
    add_comm := hcomm }

/-- No nontrivial finite quasigroup exists in the variety of `SymAlg`. -/
theorem subsingleton_of_quasigroup {α : Type u} {β : Type v} {γ : Type w}
    [Nonempty α] [Finite γ] {A : SymAlg α} {B : SymAlg β} {C : SymAlg γ}
    (f : SymHom (A.prod B) C)
    (hleft : ∀ a : α, Function.Bijective (fun b ↦ f.toFun (a, b)))
    (hright : ∀ b : β, Function.Bijective (fun a ↦ f.toFun (a, b))) :
    Subsingleton γ := by
  classical
  have : Fintype γ := Fintype.ofFinite γ
  by_cases hne : Nonempty γ
  · obtain ⟨c₀⟩ := hne
    obtain ⟨a₀⟩ := ‹Nonempty α›
    obtain ⟨b₀, _⟩ := (hleft a₀).2 c₀
    let e : γ := f.toFun (a₀, b₀)
    let eL : α ≃ γ := Equiv.ofBijective (fun a ↦ f.toFun (a, b₀)) (hright b₀)
    let eR : β ≃ γ := Equiv.ofBijective (fun b ↦ f.toFun (a₀, b)) (hleft a₀)
    let φ : γ → α := eL.symm
    let ψ : γ → β := eR.symm
    have hφ_spec : ∀ x : γ, f.toFun (φ x, b₀) = x := fun x ↦ eL.apply_symm_apply x
    have hψ_spec : ∀ y : γ, f.toFun (a₀, ψ y) = y := fun y ↦ eR.apply_symm_apply y
    have hφ_e : φ e = a₀ := eL.injective (eL.apply_symm_apply e)
    have hψ_e : ψ e = b₀ := eR.injective (eR.apply_symm_apply e)
    have hφ_op : ∀ {r : ℕ} (hr : 0 < r) (x : Fin r → γ),
        φ (C.op r hr x) = A.op r hr (φ ∘ x) := by
      intro r hr x
      apply eL.injective
      change f.toFun (φ (C.op r hr x), b₀) = f.toFun (A.op r hr (φ ∘ x), b₀)
      rw [hφ_spec]
      have hb : b₀ = B.op r hr (fun _ ↦ b₀) := (B.op_idem hr b₀).symm
      conv_rhs => rw [hb]
      have h := f.map_op hr (fun i ↦ (φ (x i), b₀))
      change f.toFun (A.op r hr (φ ∘ x), B.op r hr (fun _ ↦ b₀)) =
        C.op r hr (fun i ↦ f.toFun (φ (x i), b₀)) at h
      rw [h]
      congr 1; funext i; exact (hφ_spec (x i)).symm
    have hψ_op : ∀ {r : ℕ} (hr : 0 < r) (y : Fin r → γ),
        ψ (C.op r hr y) = B.op r hr (ψ ∘ y) := by
      intro r hr y
      apply eR.injective
      change f.toFun (a₀, ψ (C.op r hr y)) = f.toFun (a₀, B.op r hr (ψ ∘ y))
      rw [hψ_spec]
      have ha : a₀ = A.op r hr (fun _ ↦ a₀) := (A.op_idem hr a₀).symm
      conv_rhs => rw [ha]
      have h := f.map_op hr (fun i ↦ (a₀, ψ (y i)))
      change f.toFun (A.op r hr (fun _ ↦ a₀), B.op r hr (ψ ∘ y)) =
        C.op r hr (fun i ↦ f.toFun (a₀, ψ (y i))) at h
      rw [h]
      congr 1; funext i; exact (hψ_spec (y i)).symm
    let add : γ → γ → γ := fun x y ↦ f.toFun (φ x, ψ y)
    have hadd_zero : ∀ x : γ, add x e = x := fun x ↦ by simp only [add, hψ_e, hφ_spec]
    have hzero_add : ∀ y : γ, add e y = y := fun y ↦ by simp only [add, hφ_e, hψ_spec]
    have hadd_op : ∀ {r : ℕ} (hr : 0 < r) (x y : Fin r → γ),
        add (C.op r hr x) (C.op r hr y) = C.op r hr (fun i ↦ add (x i) (y i)) := by
      intro r hr x y
      simp only [add, hφ_op, hψ_op]
      exact f.map_op hr (fun i ↦ (φ (x i), ψ (y i)))
    let h2 : γ → γ := fun x ↦ C.op2 x e
    have h2_add : ∀ x y : γ, add (h2 x) (h2 y) = C.op2 x y := by
      intro x y
      change add (C.op 2 (by omega) ![x, e]) (C.op 2 (by omega) ![y, e]) = _
      have hcomm : C.op 2 (by omega) ![y, e] = C.op 2 (by omega) ![e, y] := C.op2_comm y e
      rw [hcomm, hadd_op]
      unfold SymAlg.op2
      congr 1; ext i; fin_cases i
      · exact hadd_zero x
      · exact hzero_add y
    have h2_surj : Function.Surjective h2 := by
      refine Finite.surjective_of_injective (fun x y hxy ↦ ?_)
      have hx : add (h2 x) (h2 x) = x := by rw [h2_add, C.op2_idem]
      have hy : add (h2 y) (h2 y) = y := by rw [h2_add, C.op2_idem]
      rw [← hx, ← hy, hxy]
    have hadd_comm : ∀ x y : γ, add x y = add y x := by
      intro x y
      obtain ⟨u, rfl⟩ := h2_surj x
      obtain ⟨v, rfl⟩ := h2_surj y
      rw [h2_add, h2_add, C.op2_comm]
    let h3 : γ → γ := fun x ↦ C.op3 x e e
    have h3_perm1 : ∀ y : γ, h3 y = C.op 3 (by omega) ![e, y, e] := by
      intro y; unfold h3 SymAlg.op3
      have hp : (![e, y, e] : Fin 3 → γ) = ![y, e, e] ∘ Equiv.swap (0 : Fin 3) 1 := by
        ext i; fin_cases i <;> rfl
      rw [hp, C.op_perm]
    have h3_perm2 : ∀ z : γ, h3 z = C.op 3 (by omega) ![e, e, z] := by
      intro z; unfold h3 SymAlg.op3
      have hp : (![e, e, z] : Fin 3 → γ) = ![z, e, e] ∘ Equiv.swap (0 : Fin 3) 2 := by
        ext i; fin_cases i <;> rfl
      rw [hp, C.op_perm]
    have h3_add : ∀ x y z : γ, add (add (h3 x) (h3 y)) (h3 z) = C.op3 x y z := by
      intro x y z
      conv_lhs => rw [h3_perm1 y, h3_perm2 z]
      unfold h3 SymAlg.op3
      rw [hadd_op, hadd_op]
      congr 1; ext i; fin_cases i
      · simp [hadd_zero]
      · simp [hzero_add, hadd_zero]
      · simp [hzero_add]
    have h3_add' : ∀ x y z : γ, add (h3 x) (add (h3 y) (h3 z)) = C.op3 x y z := by
      intro x y z
      conv_lhs => rw [h3_perm1 y, h3_perm2 z]
      unfold h3 SymAlg.op3
      rw [hadd_op, hadd_op]
      congr 1; ext i; fin_cases i
      · simp [hadd_zero]
      · simp [hzero_add, hadd_zero]
      · simp [hzero_add]
    have h3_surj : Function.Surjective h3 := by
      refine Finite.surjective_of_injective (fun x y hxy ↦ ?_)
      have hx : add (add (h3 x) (h3 x)) (h3 x) = x := by rw [h3_add, C.op3_idem]
      have hy : add (add (h3 y) (h3 y)) (h3 y) = y := by rw [h3_add, C.op3_idem]
      rw [← hx, ← hy, hxy]
    have hadd_assoc : ∀ x y z : γ, add (add x y) z = add x (add y z) := by
      intro x y z
      obtain ⟨u, rfl⟩ := h3_surj x
      obtain ⟨v, rfl⟩ := h3_surj y
      obtain ⟨w, rfl⟩ := h3_surj z
      rw [h3_add, h3_add']
    have hneg_ex : ∀ x : γ, ∃ y : γ, add y x = e := by
      intro x
      obtain ⟨a, ha⟩ := (hright (ψ x)).2 e
      exact ⟨eL a, by change f.toFun (φ (eL a), ψ x) = e; simp [φ, ha]⟩
    let neg : γ → γ := fun x ↦ Classical.choose (hneg_ex x)
    have hneg : ∀ x : γ, add (neg x) x = e := fun x ↦ Classical.choose_spec (hneg_ex x)
    let instGrp : AddCommGroup γ :=
      mkAddCommGroup add e neg hadd_assoc hzero_add hadd_zero hneg hadd_comm
    let m : ℕ := Fintype.card γ
    have hm : 0 < m := Fintype.card_pos
    let q : γ → γ := fun x ↦ C.op m hm (Function.update (fun _ ↦ e) ⟨0, hm⟩ x)
    have hq_idx : ∀ (x : γ) (j : Fin m),
        q x = C.op m hm (Function.update (fun _ ↦ e) j x) := by
      intro x j
      unfold q
      have hupd : Function.update (fun _ : Fin m ↦ e) j x =
          Function.update (fun _ : Fin m ↦ e) ⟨0, hm⟩ x ∘ Equiv.swap j ⟨0, hm⟩ := by
        funext i
        simp only [Function.comp_apply]
        by_cases h1 : i = j
        · subst h1; simp
        · by_cases h2 : i = ⟨0, hm⟩
          · subst h2
            rw [Function.update_of_ne h1, Equiv.swap_apply_right,
              Function.update_of_ne (Ne.symm h1)]
          · rw [Function.update_of_ne h1, Equiv.swap_apply_of_ne_of_ne h1 h2,
              Function.update_of_ne h2]
      rw [hupd, C.op_perm]
    have hnsmul : ∀ (n : ℕ) (hn : n ≤ m) (x : γ),
        @nsmulRec γ instGrp.toZero instGrp.toAdd n (q x) =
          C.op m hm (fun i : Fin m ↦ if i.1 < n then x else e) := by
      intro n
      induction n with
      | zero =>
        intro _ x
        change e = C.op m hm (fun i : Fin m ↦ if i.1 < 0 then x else e)
        have h : (fun i : Fin m ↦ if i.1 < 0 then x else e) = fun _ ↦ e := by
          funext i; simp
        rw [h, C.op_idem]
      | succ n ih =>
        intro hn x
        change add (@nsmulRec γ instGrp.toZero instGrp.toAdd n (q x)) (q x) = _
        rw [ih (Nat.le_of_succ_le hn) x, hq_idx x ⟨n, hn⟩, hadd_op]
        congr 1; funext i
        by_cases hlt : i.1 < n
        · have hne : i ≠ ⟨n, hn⟩ := fun h ↦ by subst h; exact Nat.lt_irrefl _ hlt
          have hlt' : i.1 < n + 1 := Nat.lt_succ_of_lt hlt
          simp [hlt, hlt', hne, hadd_zero]
        · by_cases heq : i.1 = n
          · have hi : i = ⟨n, hn⟩ := Fin.ext heq
            simp [hi, hzero_add]
          · have hne : i ≠ ⟨n, hn⟩ := fun h ↦ heq (congrArg Fin.val h)
            have hlt' : ¬ i.1 < n + 1 := by omega
            simp [hlt, hlt', hne, hadd_zero]
    refine ⟨fun x y ↦ ?_⟩
    have hkill : ∀ z : γ, z = e := by
      intro z
      have h1 := hnsmul m le_rfl z
      have h2 : (fun i : Fin m ↦ if i.1 < m then z else e) = fun _ ↦ z := by
        funext i; simp [i.2]
      rw [h2, C.op_idem] at h1
      rw [← h1]
      exact @card_nsmul_eq_zero γ instGrp.toAddGroup _ (q z)
    rw [hkill x, hkill y]
  · exact ⟨fun x ↦ (hne ⟨x⟩).elim⟩

end CslibFrontier.Logics.Polymorphism
