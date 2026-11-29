module

public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Data.Fintype.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.ModelTheory.Basic
public import Mathlib.ModelTheory.Fraisse
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Finite.Range
import Mathlib.ModelTheory.PartialEquiv

/-!
# Countable Relational Fraïssé Limits and Universality

This module establishes the classical Fraïssé limit existence theorem and countable universality for
finite relational signatures in first-order model theory:
* `FinRelSignature`: a finite relational signature (finitely many relation symbols with fixed
  arities and no function symbols), together with its Mathlib `FirstOrder.Language`.
* `exists_fraisse_limit_rel`: every hereditary, amalgamable class `P` of finite relational
  structures over a positive-arity finite relational signature containing the empty structure admits
  a countable ultrahomogeneous structure `M` whose age is precisely `P`.
* `exists_embedding_of_countable`: every countable relational structure whose finite induced
  substructures embed into an ultrahomogeneous structure `M` itself embeds into `M`.
* `finite_orbits_of_isUltrahomogeneous`: the automorphism group of a countable ultrahomogeneous
  structure over a finite relational signature is oligomorphic (has finitely many orbits on
  `k`-tuples for every `k`).
-/

public section

namespace CslibFrontier.ModelTheory.FraisseRel

open FirstOrder Language Structure Substructure

/-- A finite relational signature with `numRels` relation symbols and specified arities. -/
@[ext]
structure FinRelSignature where
  /-- Number of relation symbols. -/
  numRels : ℕ
  /-- Arity of each relation symbol. -/
  arity : Fin numRels → ℕ

namespace FinRelSignature

/-- First-order language associated with a finite relational signature (no function symbols). -/
@[expose]
def toLanguage (τ : FinRelSignature) : FirstOrder.Language where
  Functions _ := Empty
  Relations k := { r : Fin τ.numRels // τ.arity r = k }

instance (τ : FinRelSignature) : τ.toLanguage.IsRelational :=
  fun _ => inferInstanceAs (IsEmpty Empty)

/-- Build an embedding between relational `τ`-structures from an injective map preserving and
reflecting all relations. -/
@[expose]
def mkEmbedding {τ : FinRelSignature} {A B : Type*}
    (SA : τ.toLanguage.Structure A) (SB : τ.toLanguage.Structure B)
    (f : A → B) (hinj : Function.Injective f)
    (hrel : ∀ {k : ℕ} (r : τ.toLanguage.Relations k) (t : Fin k → A),
      SB.RelMap r (f ∘ t) ↔ SA.RelMap r t) :
    @FirstOrder.Language.Embedding τ.toLanguage A B SA SB where
  toFun := f
  inj' := hinj
  map_fun' f' _ := Empty.elim f'
  map_rel' r t := hrel r t

/-- Build an isomorphism between relational `τ`-structures from a bijection preserving and
reflecting all relations. -/
@[expose]
def mkEquiv {τ : FinRelSignature} {A B : Type*}
    (SA : τ.toLanguage.Structure A) (SB : τ.toLanguage.Structure B)
    (e : A ≃ B)
    (hrel : ∀ {k : ℕ} (r : τ.toLanguage.Relations k) (t : Fin k → A),
      SB.RelMap r (e ∘ t) ↔ SA.RelMap r t) :
    @FirstOrder.Language.Equiv τ.toLanguage A B SA SB where
  toEquiv := e
  map_fun' f' _ := Empty.elim f'
  map_rel' r t := hrel r t

/-- Induced relational `τ`-structure on `Fin k` along a function `e : Fin k → D`. -/
@[expose, instance_reducible]
def inducedStructure {τ : FinRelSignature} {D : Type*}
    (S : τ.toLanguage.Structure D) {k : ℕ} (e : Fin k → D) :
    τ.toLanguage.Structure (Fin k) where
  RelMap {_} r t := S.RelMap r (e ∘ t)

end FinRelSignature

/-- Automorphism group of a relational `τ`-structure as a subgroup of `Equiv.Perm D`. -/
def structAutGroup {τ : FinRelSignature} {D : Type*}
    (S : τ.toLanguage.Structure D) : Subgroup (Equiv.Perm D) where
  carrier := { α : Equiv.Perm D |
    ∀ {k : ℕ} (r : τ.toLanguage.Relations k) (t : Fin k → D),
      S.RelMap r ((α : D → D) ∘ t) ↔ S.RelMap r t }
  mul_mem' {α β} hα hβ {k} r t := by
    have hcomp : ((α * β : Equiv.Perm D) : D → D) ∘ t = (α : D → D) ∘ ((β : D → D) ∘ t) := rfl
    rw [hcomp, hα r ((β : D → D) ∘ t), hβ r t]
  one_mem' {_} _ _ := Iff.rfl
  inv_mem' {α} hα {k} r t := by
    have h := hα r ((α⁻¹ : Equiv.Perm D) ∘ t)
    have hcomp : ((α : D → D) ∘ ((α⁻¹ : Equiv.Perm D) ∘ t)) = t := by
      funext i; exact α.apply_symm_apply (t i)
    rw [hcomp] at h
    exact h.symm

private theorem mem_closure_rel_iff {τ : FinRelSignature} {D : Type*}
    [τ.toLanguage.Structure D] (s : Set D) (x : D) :
    x ∈ Substructure.closure τ.toLanguage s ↔ x ∈ s := by
  rw [Substructure.mem_closure_iff_exists_term]
  constructor
  · rintro ⟨t, rfl⟩
    cases t with
    | var i => exact i.2
    | func fn _ => exact Empty.elim fn
  · intro hx
    exact ⟨Term.var ⟨x, hx⟩, rfl⟩

private theorem finite_of_fg_rel {τ : FinRelSignature} {D : Type*}
    [τ.toLanguage.Structure D] {S : τ.toLanguage.Substructure D} (hS : S.FG) :
    (S : Set D).Finite := by
  rcases hS with ⟨s, hs⟩
  have hsub : (S : Set D) ⊆ (s : Set D) := by
    intro x hx
    exact (mem_closure_rel_iff (s : Set D) x).1 (hs.symm ▸ hx)
  exact s.finite_toSet.subset hsub

private theorem snoc_injective {D : Type*} {k : ℕ} {e : Fin k → D} {m : D}
    (he : Function.Injective e) (hm : m ∉ Set.range e) :
    Function.Injective (Fin.snoc e m) := by
  intro a b hab
  revert hab
  refine Fin.lastCases ?_ (fun i => ?_) a
  · refine Fin.lastCases (fun _ => rfl) (fun j hab => ?_) b
    simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
    exact absurd ⟨j, hab.symm⟩ hm
  · refine Fin.lastCases (fun hab => ?_) (fun j hab => ?_) b
    · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
      exact absurd ⟨i, hab⟩ hm
    · simp only [Fin.snoc_castSucc] at hab
      exact congrArg Fin.castSucc (he hab)

private noncomputable def atomicType {τ : FinRelSignature} {D : Type*}
    (S : τ.toLanguage.Structure D) {k : ℕ} (t : Fin k → D) :
    (Fin k → Fin k → Bool) ×
      (∀ r : Fin τ.numRels, (Fin (τ.arity r) → Fin k) → Bool) :=
  (fun i j => @decide (t i = t j) (Classical.propDecidable _),
   fun r σ => @decide (S.RelMap ⟨r, rfl⟩ (t ∘ σ)) (Classical.propDecidable _))

private theorem finite_orbits_of_isUltrahomogeneous_aux {τ : FinRelSignature} {D : Type*}
    [S : τ.toLanguage.Structure D] (hhom : τ.toLanguage.IsUltrahomogeneous D) (k : ℕ) :
    Finite (Quotient (MulAction.orbitRel (structAutGroup S) (Fin k → D))) := by
  classical
  let T := (Fin k → Fin k → Bool) ×
    (∀ r : Fin τ.numRels, (Fin (τ.arity r) → Fin k) → Bool)
  let key : Quotient (MulAction.orbitRel (structAutGroup S) (Fin k → D)) → T :=
    Quotient.lift (atomicType S) fun a b hab => by
      rcases hab with ⟨⟨α, hαrel⟩, rfl⟩
      ext i j
      · simp [atomicType]
      · simp only [atomicType, decide_eq_decide]
        exact hαrel ⟨i, rfl⟩ (b ∘ j)
  have hkey_inj : Function.Injective key := by
    intro x y hxy
    refine Quotient.inductionOn₂ x y (fun a b hab => ?_) hxy
    change atomicType S a = atomicType S b at hab
    have heq_eq : ∀ i j : Fin k, a i = a j ↔ b i = b j := by
      intro i j
      have h1 := congrFun (congrFun (congrArg Prod.fst hab) i) j
      simpa [atomicType] using h1
    have hrel_eq : ∀ (r : Fin τ.numRels) (σ : Fin (τ.arity r) → Fin k),
        S.RelMap ⟨r, rfl⟩ (a ∘ σ) ↔ S.RelMap ⟨r, rfl⟩ (b ∘ σ) := by
      intro r σ
      have h1 := congrFun (congrFun (congrArg Prod.snd hab) r) σ
      simpa [atomicType] using h1
    let A : τ.toLanguage.Substructure D := Substructure.closure τ.toLanguage (Set.range a)
    have hA_fg : A.FG := Substructure.fg_closure (Set.finite_range a)
    have hdef : ∀ x : A, ∃ i : Fin k, a i = x.1 := fun x =>
      (mem_closure_rel_iff (Set.range a) x.1).1 x.2
    let ffun : A → D := fun x => b (Classical.choose (hdef x))
    have hffun_apply : ∀ i : Fin k,
        ffun ⟨a i, (mem_closure_rel_iff (Set.range a) (a i)).2 ⟨i, rfl⟩⟩ = b i := by
      intro i
      have hch := Classical.choose_spec
        (hdef ⟨a i, (mem_closure_rel_iff (Set.range a) (a i)).2 ⟨i, rfl⟩⟩)
      exact (heq_eq _ i).1 hch
    have hffun_inj : Function.Injective ffun := by
      intro x y hxy'
      have hx := Classical.choose_spec (hdef x)
      have hy := Classical.choose_spec (hdef y)
      apply Subtype.ext
      rw [← hx, ← hy]
      exact (heq_eq _ _).2 hxy'
    have hffun_rel : ∀ {m : ℕ} (r : τ.toLanguage.Relations m) (t : Fin m → A),
        S.RelMap r (ffun ∘ t) ↔ (inferInstance : τ.toLanguage.Structure A).RelMap r t := by
      intro m r t
      rcases r with ⟨r', rfl⟩
      let σ : Fin (τ.arity r') → Fin k := fun j => Classical.choose (hdef (t j))
      have ht_eq : (fun j => (t j).1) = a ∘ σ := by
        funext j
        exact (Classical.choose_spec (hdef (t j))).symm
      change S.RelMap ⟨r', rfl⟩ (b ∘ σ) ↔ S.RelMap ⟨r', rfl⟩ (fun j => (t j).1)
      rw [ht_eq]
      exact (hrel_eq r' σ).symm
    let emb : A ↪[τ.toLanguage] D :=
      FinRelSignature.mkEmbedding inferInstance S ffun hffun_inj hffun_rel
    obtain ⟨g, hg⟩ := hhom A hA_fg emb
    refine Quotient.sound ⟨⟨g.symm.toEquiv, fun r t => g.symm.map_rel' r t⟩, ?_⟩
    funext i
    change g.symm.toEquiv (b i) = a i
    have hgi := congrArg (fun (e : A ↪[τ.toLanguage] D) =>
      e.toFun ⟨a i, (mem_closure_rel_iff (Set.range a) (a i)).2 ⟨i, rfl⟩⟩) hg
    have hga : g.toEquiv (a i) = b i := by
      change ffun ⟨a i, (mem_closure_rel_iff (Set.range a) (a i)).2 ⟨i, rfl⟩⟩ =
        g.toEquiv (a i) at hgi
      exact hgi.symm.trans (hffun_apply i)
    rw [← hga]
    exact g.toEquiv.symm_apply_apply (a i)
  exact Finite.of_injective key hkey_inj

/-- An ultrahomogeneous structure over a finite relational signature has finitely many orbits on
`k`-tuples under its automorphism group for every `k`. -/
theorem finite_orbits_of_isUltrahomogeneous {τ : FinRelSignature} {D : Type*}
    {S : τ.toLanguage.Structure D}
    (hhom : @FirstOrder.Language.IsUltrahomogeneous τ.toLanguage D S) (k : ℕ) :
    Finite (Quotient (MulAction.orbitRel (structAutGroup S) (Fin k → D))) :=
  @finite_orbits_of_isUltrahomogeneous_aux τ D S hhom k

private abbrev FinStructBits (τ : FinRelSignature) (n : ℕ) : Type :=
  ∀ r : Fin τ.numRels, (Fin (τ.arity r) → Fin n) → Bool

@[instance_reducible]
private def FinStructBits.toStructure {τ : FinRelSignature} {n : ℕ}
    (b : FinStructBits τ n) : τ.toLanguage.Structure (Fin n) where
  RelMap {_} r t := b r.1 (t ∘ Fin.cast r.2) = true

private noncomputable def structureToBits {τ : FinRelSignature} {n : ℕ}
    (S : τ.toLanguage.Structure (Fin n)) : FinStructBits τ n :=
  fun r t => @decide (S.RelMap ⟨r, rfl⟩ t) (Classical.propDecidable _)

private theorem toStructure_structureToBits {τ : FinRelSignature} {n : ℕ}
    (S : τ.toLanguage.Structure (Fin n)) :
    (structureToBits S).toStructure = S := by
  cases S with
  | mk funMap relMap =>
    dsimp only [FinStructBits.toStructure, structureToBits]
    congr 1
    · funext m f; exact Empty.elim f
    · funext m r t
      rcases r with ⟨r', rfl⟩
      simp

private theorem exists_perm_comp_eq_castLE {m p : ℕ} (f : Fin m → Fin p)
    (hf : Function.Injective f) :
    ∃ (hm : m ≤ p) (π : Equiv.Perm (Fin p)), ∀ i : Fin m, π (f i) = Fin.castLE hm i := by
  classical
  have hm : m ≤ p := by
    have hcard := Fintype.card_le_of_injective f hf
    simpa using hcard
  let e1 : Fin m ≃ Set.range f := Equiv.ofInjective f hf
  let e2 : Fin m ≃ { x : Fin p // x.1 < m } :=
    { toFun := fun i => ⟨Fin.castLE hm i, i.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcompl_card : Fintype.card { x : Fin p // x ∉ Set.range f } =
      Fintype.card { x : Fin p // ¬ x.1 < m } := by
    have h1 := Fintype.card_subtype_compl (fun x : Fin p => x ∈ Set.range f)
    have h2 := Fintype.card_subtype_compl (fun x : Fin p => x.1 < m)
    have h3 : Fintype.card { x : Fin p // x ∈ Set.range f } = m := by
      rw [← Fintype.card_congr e1, Fintype.card_fin]
    have h4 : Fintype.card { x : Fin p // x.1 < m } = m := by
      rw [← Fintype.card_congr e2, Fintype.card_fin]
    omega
  obtain ⟨eCompl⟩ := Fintype.card_eq.1 hcompl_card
  let eDom : Set.range f ≃ { x : Fin p // x.1 < m } := e1.symm.trans e2
  let π : Equiv.Perm (Fin p) :=
    (Equiv.sumCompl (· ∈ Set.range f)).symm.trans
      ((Equiv.sumCongr eDom eCompl).trans (Equiv.sumCompl (fun x : Fin p => x.1 < m)))
  refine ⟨hm, π, fun i => ?_⟩
  have hmem : f i ∈ Set.range f := ⟨i, rfl⟩
  have hsum : (Equiv.sumCompl (· ∈ Set.range f)).symm (f i) = Sum.inl ⟨f i, hmem⟩ := by
    simp [Equiv.sumCompl_symm_apply_of_pos hmem]
  have he1 : e1.symm ⟨f i, hmem⟩ = i := e1.symm_apply_apply i
  simp [π, hsum, eDom, he1, e2]

private theorem amalg_castLE {τ : FinRelSignature}
    (P : ∀ n : ℕ, τ.toLanguage.Structure (Fin n) → Prop)
    (hHer : ∀ {m n : ℕ} {A : τ.toLanguage.Structure (Fin m)} {B : τ.toLanguage.Structure (Fin n)},
      Nonempty (@FirstOrder.Language.Embedding τ.toLanguage (Fin m) (Fin n) A B) →
      P n B → P m A)
    (hAmalg : ∀ {k m n : ℕ} {C : τ.toLanguage.Structure (Fin k)}
      {A : τ.toLanguage.Structure (Fin m)} {B : τ.toLanguage.Structure (Fin n)},
      P m A → P n B →
      ∀ (f : @FirstOrder.Language.Embedding τ.toLanguage (Fin k) (Fin m) C A)
        (g : @FirstOrder.Language.Embedding τ.toLanguage (Fin k) (Fin n) C B),
      ∃ (p : ℕ) (D : τ.toLanguage.Structure (Fin p))
        (f' : @FirstOrder.Language.Embedding τ.toLanguage (Fin m) (Fin p) A D)
        (g' : @FirstOrder.Language.Embedding τ.toLanguage (Fin n) (Fin p) B D),
        P p D ∧ f'.comp f = g'.comp g)
    {k m n : ℕ} {C : τ.toLanguage.Structure (Fin k)}
    {A : τ.toLanguage.Structure (Fin m)} {B : τ.toLanguage.Structure (Fin n)}
    (hPA : P m A) (hPB : P n B)
    (f : @FirstOrder.Language.Embedding τ.toLanguage (Fin k) (Fin m) C A)
    (g : @FirstOrder.Language.Embedding τ.toLanguage (Fin k) (Fin n) C B) :
    ∃ (p : ℕ) (hm : m ≤ p) (D : τ.toLanguage.Structure (Fin p))
      (g' : @FirstOrder.Language.Embedding τ.toLanguage (Fin n) (Fin p) B D),
      P p D ∧
      (∀ {rAr : ℕ} (r : τ.toLanguage.Relations rAr) (u : Fin rAr → Fin m),
        D.RelMap r (Fin.castLE hm ∘ u) ↔ A.RelMap r u) ∧
      ∀ i : Fin k, g' (g i) = Fin.castLE hm (f i) := by
  obtain ⟨p, D₀, f', g₀, hPD₀, hcomm⟩ := hAmalg hPA hPB f g
  have hf'_rel : ∀ {rAr : ℕ} (r : τ.toLanguage.Relations rAr) (u : Fin rAr → Fin m),
      D₀.RelMap r (f'.toFun ∘ u) ↔ A.RelMap r u := fun r u => f'.map_rel' r u
  have hg₀_rel : ∀ {rAr : ℕ} (r : τ.toLanguage.Relations rAr) (u : Fin rAr → Fin n),
      D₀.RelMap r (g₀.toFun ∘ u) ↔ B.RelMap r u := fun r u => g₀.map_rel' r u
  have hci_all : ∀ i : Fin k, f'.toFun (f.toFun i) = g₀.toFun (g.toFun i) := fun i =>
    congrArg (fun (e : @FirstOrder.Language.Embedding τ.toLanguage (Fin k) (Fin p) C D₀) =>
      e.toFun i) hcomm
  obtain ⟨hm, π, hπ⟩ := exists_perm_comp_eq_castLE f'.toFun f'.inj'
  let D : τ.toLanguage.Structure (Fin p) :=
    { RelMap := fun {_} r t => D₀.RelMap r (π.symm ∘ t) }
  have hD_iso : @FirstOrder.Language.Embedding τ.toLanguage (Fin p) (Fin p) D D₀ :=
    FinRelSignature.mkEmbedding D D₀ π.symm π.symm.injective fun _ _ => Iff.rfl
  have hPD : P p D := hHer ⟨hD_iso⟩ hPD₀
  have hcast_rel : ∀ {rAr : ℕ} (r : τ.toLanguage.Relations rAr) (u : Fin rAr → Fin m),
      D.RelMap r (Fin.castLE hm ∘ u) ↔ A.RelMap r u := by
    intro rAr r u
    have hcomp : (π.symm : Fin p → Fin p) ∘ Fin.castLE hm ∘ u = f'.toFun ∘ u := by
      funext j; simp [← hπ (u j)]
    change D₀.RelMap r ((π.symm : Fin p → Fin p) ∘ Fin.castLE hm ∘ u) ↔ A.RelMap r u
    rw [hcomp]
    exact hf'_rel r u
  let g' : @FirstOrder.Language.Embedding τ.toLanguage (Fin n) (Fin p) B D :=
    FinRelSignature.mkEmbedding B D (π ∘ g₀.toFun) (π.injective.comp g₀.inj') fun r u => by
      change D₀.RelMap r ((π.symm : Fin p → Fin p) ∘ (π : Fin p → Fin p) ∘ g₀.toFun ∘ u) ↔
        B.RelMap r u
      have hcomp : (π.symm : Fin p → Fin p) ∘ (π : Fin p → Fin p) ∘ g₀.toFun ∘ u =
          g₀.toFun ∘ u := by
        funext j; simp
      rw [hcomp]
      exact hg₀_rel r u
  refine ⟨p, hm, D, g', hPD, hcast_rel, fun i => ?_⟩
  change π (g₀.toFun (g.toFun i)) = Fin.castLE hm (f.toFun i)
  rw [← hci_all i, hπ (f.toFun i)]

private def ChainCarrier (sz : ℕ → ℕ) : Type := { x : ℕ // ∃ t, x < sz t }

private instance (sz : ℕ → ℕ) : Countable (ChainCarrier sz) :=
  inferInstanceAs (Countable { x : ℕ // ∃ t, x < sz t })

@[instance_reducible]
private def chainLimitStructure {τ : FinRelSignature} (sz : ℕ → ℕ)
    (str : ∀ t : ℕ, τ.toLanguage.Structure (Fin (sz t))) :
    τ.toLanguage.Structure (ChainCarrier sz) where
  RelMap {_} r t := ∃ (s : ℕ) (hs : ∀ i, (t i).1 < sz s),
    (str s).RelMap r (fun i => ⟨(t i).1, hs i⟩)

private theorem isUltrahomogeneous_of_onePoint_ext {τ : FinRelSignature} {D : Type*}
    [Countable D] [M : τ.toLanguage.Structure D]
    (hExt : ∀ (k : ℕ) (e₁ e₂ : Fin k → D) (m : D),
      Function.Injective e₁ → Function.Injective e₂ →
      (∀ {rAr : ℕ} (r : τ.toLanguage.Relations rAr) (u : Fin rAr → Fin k),
        M.RelMap r (e₁ ∘ u) ↔ M.RelMap r (e₂ ∘ u)) →
      m ∉ Set.range e₁ →
      ∃ m' : D, m' ∉ Set.range e₂ ∧
        ∀ {rAr : ℕ} (r : τ.toLanguage.Relations rAr) (u : Fin rAr → Fin (k + 1)),
          M.RelMap r (Fin.snoc e₁ m ∘ u) ↔ M.RelMap r (Fin.snoc e₂ m' ∘ u)) :
    τ.toLanguage.IsUltrahomogeneous D := by
  classical
  rw [isUltrahomogeneous_iff_IsExtensionPair (L := τ.toLanguage) (M := D) cg_of_countable]
  rintro ⟨f, hf_fg⟩ m
  by_cases hm : m ∈ f.dom
  · exact ⟨⟨f, hf_fg⟩, hm, le_rfl⟩
  · have hdom_fin : (f.dom : Set D).Finite := finite_of_fg_rel hf_fg
    let domFin : Finset D := hdom_fin.toFinset
    let k := domFin.card
    let equivFin : Fin k ≃ domFin := (Fintype.equivFinOfCardEq (by simp [k])).symm
    let e₁ : Fin k → D := fun i => (equivFin i).1
    have he₁_mem : ∀ i : Fin k, e₁ i ∈ f.dom := fun i =>
      hdom_fin.mem_toFinset.1 (equivFin i).2
    have he₁_inj : Function.Injective e₁ := fun i j hij =>
      equivFin.injective (Subtype.ext hij)
    let e₂ : Fin k → D := fun i => (f.toEquiv ⟨e₁ i, he₁_mem i⟩).1
    have he₂_inj : Function.Injective e₂ := by
      intro i j hij
      have h1 : (⟨e₁ i, he₁_mem i⟩ : f.dom) = ⟨e₁ j, he₁_mem j⟩ :=
        f.toEquiv.injective (Subtype.ext hij)
      exact he₁_inj (congrArg (Subtype.val : f.dom → D) h1)
    have he₁₂_rel : ∀ {rAr : ℕ} (r : τ.toLanguage.Relations rAr) (u : Fin rAr → Fin k),
        M.RelMap r (e₁ ∘ u) ↔ M.RelMap r (e₂ ∘ u) := by
      intro rAr r u
      exact (f.toEquiv.map_rel' r (fun j => ⟨e₁ (u j), he₁_mem (u j)⟩)).symm
    have hm_not : m ∉ Set.range e₁ := by
      rintro ⟨i, hi⟩
      exact hm (hi ▸ he₁_mem i)
    obtain ⟨m', hm'_not, hsnoc_rel⟩ := hExt k e₁ e₂ m he₁_inj he₂_inj he₁₂_rel hm_not
    have he₁_range : Set.range e₁ = (f.dom : Set D) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩; exact he₁_mem i
      · intro hx
        have hxf : x ∈ domFin := hdom_fin.mem_toFinset.2 hx
        exact ⟨equivFin.symm ⟨x, hxf⟩, by simp [e₁]⟩
    let e₁' : Fin (k + 1) → D := Fin.snoc e₁ m
    let e₂' : Fin (k + 1) → D := Fin.snoc e₂ m'
    have he₁'_inj : Function.Injective e₁' := snoc_injective he₁_inj hm_not
    have he₂'_inj : Function.Injective e₂' := snoc_injective he₂_inj hm'_not
    let dom' : τ.toLanguage.Substructure D := Substructure.closure τ.toLanguage (Set.range e₁')
    let cod' : τ.toLanguage.Substructure D := Substructure.closure τ.toLanguage (Set.range e₂')
    have hdom'_fg : dom'.FG := Substructure.fg_closure (Set.finite_range e₁')
    let eqv1 : Fin (k + 1) ≃ dom' :=
      (Equiv.ofInjective e₁' he₁'_inj).trans
        (Equiv.subtypeEquivRight fun x => (mem_closure_rel_iff (Set.range e₁') x).symm)
    let eqv2 : Fin (k + 1) ≃ cod' :=
      (Equiv.ofInjective e₂' he₂'_inj).trans
        (Equiv.subtypeEquivRight fun y => (mem_closure_rel_iff (Set.range e₂') y).symm)
    let eqv12 : dom' ≃ cod' := eqv1.symm.trans eqv2
    have heqv12_apply : ∀ j : Fin (k + 1),
        (eqv12 ⟨e₁' j, (mem_closure_rel_iff (Set.range e₁') _).2 ⟨j, rfl⟩⟩).1 = e₂' j := by
      intro j
      have h1 : eqv1.symm ⟨e₁' j, (mem_closure_rel_iff (Set.range e₁') _).2 ⟨j, rfl⟩⟩ = j := by
        apply eqv1.injective; apply Subtype.ext; simp [eqv1]
      simp [eqv12, h1, eqv2]
    let gEquiv : dom' ≃[τ.toLanguage] cod' :=
      FinRelSignature.mkEquiv inferInstance inferInstance eqv12 fun r u => by
        let idx : Fin _ → Fin (k + 1) := fun j => eqv1.symm (u j)
        have hu1 : (fun j => (u j).1) = e₁' ∘ idx := by
          funext j
          exact (congrArg (Subtype.val : dom' → D) (eqv1.apply_symm_apply (u j))).symm
        have hu2 : (fun j => (eqv12 (u j)).1) = e₂' ∘ idx := by
          funext j; simp [eqv12, eqv2, idx]
        change M.RelMap r (fun j => (eqv12 (u j)).1) ↔ M.RelMap r (fun j => (u j).1)
        rw [hu1, hu2]
        exact (hsnoc_rel r idx).symm
    let g : D ≃ₚ[τ.toLanguage] D := ⟨dom', cod', gEquiv⟩
    have hdom_le : f.dom ≤ dom' := by
      intro x hx
      rw [mem_closure_rel_iff]
      have hx' : x ∈ Set.range e₁ := by rw [he₁_range]; exact hx
      rcases hx' with ⟨i, rfl⟩
      exact ⟨i.castSucc, by simp [e₁']⟩
    refine ⟨⟨g, hdom'_fg⟩,
      (mem_closure_rel_iff (Set.range e₁') m).2 ⟨Fin.last k, by simp [e₁']⟩, hdom_le, ?_⟩
    ext x
    have hx' : x.1 ∈ Set.range e₁ := by rw [he₁_range]; exact x.2
    rcases hx' with ⟨i, hi⟩
    have hx_eq : x = ⟨e₁ i, he₁_mem i⟩ := Subtype.ext hi.symm
    subst hx_eq
    have he1_cast : e₁' i.castSucc = e₁ i := by simp [e₁']
    have he2_cast : e₂' i.castSucc = e₂ i := by simp [e₂']
    change (eqv12 ⟨e₁ i, (mem_closure_rel_iff (Set.range e₁') _).2 ⟨i.castSucc, he1_cast⟩⟩).1 =
      e₂ i
    have hpt : (⟨e₁ i, (mem_closure_rel_iff (Set.range e₁') _).2 ⟨i.castSucc, he1_cast⟩⟩ : dom') =
        ⟨e₁' i.castSucc, (mem_closure_rel_iff (Set.range e₁') _).2 ⟨i.castSucc, rfl⟩⟩ :=
      Subtype.ext he1_cast.symm
    rw [hpt, heqv12_apply i.castSucc, he2_cast]

private structure ChainStage {τ : FinRelSignature}
    (P : ∀ n : ℕ, τ.toLanguage.Structure (Fin n) → Prop) where
  sz : ℕ
  str : τ.toLanguage.Structure (Fin sz)
  valid : P sz str

private structure ChainStepResult {τ : FinRelSignature}
    (P : ∀ n : ℕ, τ.toLanguage.Structure (Fin n) → Prop)
    (st : ChainStage P) where
  next : ChainStage P
  le : st.sz ≤ next.sz
  rel_iff : ∀ {rAr : ℕ} (r : τ.toLanguage.Relations rAr) (u : Fin rAr → Fin st.sz),
    next.str.RelMap r (Fin.castLE le ∘ u) ↔ st.str.RelMap r u

private noncomputable def fraisseStepFun {τ : FinRelSignature}
    (P : ∀ n : ℕ, τ.toLanguage.Structure (Fin n) → Prop)
    (hHer : ∀ {m n : ℕ} {A : τ.toLanguage.Structure (Fin m)} {B : τ.toLanguage.Structure (Fin n)},
      Nonempty (@FirstOrder.Language.Embedding τ.toLanguage (Fin m) (Fin n) A B) →
      P n B → P m A)
    (hAmalg : ∀ {k m n : ℕ} {C : τ.toLanguage.Structure (Fin k)}
      {A : τ.toLanguage.Structure (Fin m)} {B : τ.toLanguage.Structure (Fin n)},
      P m A → P n B →
      ∀ (f : @FirstOrder.Language.Embedding τ.toLanguage (Fin k) (Fin m) C A)
        (g : @FirstOrder.Language.Embedding τ.toLanguage (Fin k) (Fin n) C B),
      ∃ (p : ℕ) (D : τ.toLanguage.Structure (Fin p))
        (f' : @FirstOrder.Language.Embedding τ.toLanguage (Fin m) (Fin p) A D)
        (g' : @FirstOrder.Language.Embedding τ.toLanguage (Fin n) (Fin p) B D),
        P p D ∧ f'.comp f = g'.comp g)
    (enum : ℕ → (Σ k : ℕ, (Fin k → ℕ) × FinStructBits τ (k + 1)))
    (t : ℕ) (st : ChainStage P) :
    Σ' (res : ChainStepResult P st),
      let task := enum (Nat.unpair t).1
      let k := task.1
      let raw := task.2.1
      let B := task.2.2.toStructure
      ∀ (_ : P (k + 1) B) (hbd : ∀ i : Fin k, raw i < st.sz)
        (_ : Function.Injective fun i : Fin k => (⟨raw i, hbd i⟩ : Fin st.sz))
        (_ : ∀ {rAr : ℕ} (r : τ.toLanguage.Relations rAr) (u : Fin rAr → Fin k),
          st.str.RelMap r (fun j => ⟨raw (u j), hbd (u j)⟩) ↔ B.RelMap r (Fin.castSucc ∘ u)),
        ∃ g' : @FirstOrder.Language.Embedding τ.toLanguage (Fin (k + 1)) (Fin res.next.sz)
            B res.next.str,
          ∀ i : Fin k, (g'.toFun (Fin.castSucc i)).1 = raw i := by
  classical
  let task := enum (Nat.unpair t).1
  let k := task.1
  let raw := task.2.1
  let B : τ.toLanguage.Structure (Fin (k + 1)) := task.2.2.toStructure
  let C : τ.toLanguage.Structure (Fin k) := FinRelSignature.inducedStructure B Fin.castSucc
  let gCB : @FirstOrder.Language.Embedding τ.toLanguage (Fin k) (Fin (k + 1)) C B :=
    FinRelSignature.mkEmbedding C B Fin.castSucc (Fin.castSucc_injective k) fun _ _ => Iff.rfl
  by_cases hvalid :
      ∃ (hPB : P (k + 1) B) (hbd : ∀ i : Fin k, raw i < st.sz)
        (hinj : Function.Injective fun i : Fin k => (⟨raw i, hbd i⟩ : Fin st.sz)),
        ∀ {rAr : ℕ} (r : τ.toLanguage.Relations rAr) (u : Fin rAr → Fin k),
          st.str.RelMap r (fun j => ⟨raw (u j), hbd (u j)⟩) ↔ B.RelMap r (Fin.castSucc ∘ u)
  · rcases Classical.indefiniteDescription _ hvalid with ⟨hPB, h1⟩
    rcases Classical.indefiniteDescription _ h1 with ⟨hbd, h2⟩
    rcases Classical.indefiniteDescription _ h2 with ⟨hinj, hrel⟩
    let fCs : @FirstOrder.Language.Embedding τ.toLanguage (Fin k) (Fin st.sz) C st.str :=
      FinRelSignature.mkEmbedding C st.str (fun i => ⟨raw i, hbd i⟩) hinj fun r u => hrel r u
    have hex := amalg_castLE P hHer hAmalg st.valid hPB fCs gCB
    rcases Classical.indefiniteDescription _ hex with ⟨p, hx1⟩
    rcases Classical.indefiniteDescription _ hx1 with ⟨hm, hx2⟩
    rcases Classical.indefiniteDescription _ hx2 with ⟨D, hx3⟩
    rcases Classical.indefiniteDescription _ hx3 with ⟨g', hPD, hcast_rel, hcomm⟩
    refine ⟨⟨⟨p, D, hPD⟩, hm, fun {_} r u => hcast_rel r u⟩, ?_⟩
    dsimp only
    intro _ _ _ _
    have hD_rel : ∀ {rAr : ℕ} (r : τ.toLanguage.Relations rAr) (u : Fin rAr → Fin (k + 1)),
        D.RelMap r (g'.toFun ∘ u) ↔ B.RelMap r u := fun r u => g'.map_rel' r u
    exact ⟨FinRelSignature.mkEmbedding B D g'.toFun g'.inj' hD_rel,
      fun i => congrArg Fin.val (hcomm i)⟩
  · refine ⟨⟨st, le_rfl, fun _ _ => Iff.rfl⟩, ?_⟩
    dsimp only
    intro hPB' hbd' hinj' hrel'
    exact absurd ⟨hPB', hbd', hinj', hrel'⟩ hvalid

/-- **Countable Relational Fraïssé Limit Existence Theorem**: every hereditary, amalgamable class
`P` of finite relational structures over a positive-arity finite relational signature `τ`
containing the empty structure admits a countable ultrahomogeneous structure `M` whose age is
precisely `P`. -/
theorem exists_fraisse_limit_rel {τ : FinRelSignature} (hpos : ∀ r : Fin τ.numRels, 0 < τ.arity r)
    (P : ∀ n : ℕ, τ.toLanguage.Structure (Fin n) → Prop)
    (hP0 : ∀ S : τ.toLanguage.Structure (Fin 0), P 0 S)
    (hHer : ∀ {m n : ℕ} {A : τ.toLanguage.Structure (Fin m)} {B : τ.toLanguage.Structure (Fin n)},
      Nonempty (@FirstOrder.Language.Embedding τ.toLanguage (Fin m) (Fin n) A B) →
      P n B → P m A)
    (hAmalg : ∀ {k m n : ℕ} {C : τ.toLanguage.Structure (Fin k)}
      {A : τ.toLanguage.Structure (Fin m)} {B : τ.toLanguage.Structure (Fin n)},
      P m A → P n B →
      ∀ (f : @FirstOrder.Language.Embedding τ.toLanguage (Fin k) (Fin m) C A)
        (g : @FirstOrder.Language.Embedding τ.toLanguage (Fin k) (Fin n) C B),
      ∃ (p : ℕ) (D : τ.toLanguage.Structure (Fin p))
        (f' : @FirstOrder.Language.Embedding τ.toLanguage (Fin m) (Fin p) A D)
        (g' : @FirstOrder.Language.Embedding τ.toLanguage (Fin n) (Fin p) B D),
        P p D ∧ f'.comp f = g'.comp g) :
    ∃ (D : Type) (_ : Countable D) (M : τ.toLanguage.Structure D),
      @FirstOrder.Language.IsUltrahomogeneous τ.toLanguage D M ∧
      ∀ (n : ℕ) (A : τ.toLanguage.Structure (Fin n)),
        Nonempty (@FirstOrder.Language.Embedding τ.toLanguage (Fin n) D A M) ↔ P n A := by
  classical
  let Task := Σ k : ℕ, (Fin k → ℕ) × FinStructBits τ (k + 1)
  have hTask_cnt : Countable Task := inferInstance
  have hTask_ne : Nonempty Task := ⟨⟨0, Fin.elim0, fun _ _ => false⟩⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat Task
  let init0 : τ.toLanguage.Structure (Fin 0) := { RelMap := fun {_} _ _ => False }
  let chain : ℕ → ChainStage P :=
    Nat.rec ⟨0, init0, hP0 init0⟩ fun t st => (fraisseStepFun P hHer hAmalg enum t st).1.next
  let sz (t : ℕ) : ℕ := (chain t).sz
  let str (t : ℕ) : τ.toLanguage.Structure (Fin (sz t)) := (chain t).str
  have hP_chain : ∀ t : ℕ, P (sz t) (str t) := fun t => (chain t).valid
  have hsz_step : ∀ t : ℕ, sz t ≤ sz (t + 1) := fun t =>
    (fraisseStepFun P hHer hAmalg enum t (chain t)).1.le
  have hrel_step : ∀ (t : ℕ) {rAr : ℕ} (r : τ.toLanguage.Relations rAr) (u : Fin rAr → Fin (sz t)),
      (str (t + 1)).RelMap r (Fin.castLE (hsz_step t) ∘ u) ↔ (str t).RelMap r u :=
    fun t {_} r u => (fraisseStepFun P hHer hAmalg enum t (chain t)).1.rel_iff r u
  have hsz_mono : ∀ {s t : ℕ}, s ≤ t → sz s ≤ sz t := by
    intro s t hst
    induction hst with
    | refl => exact le_rfl
    | @step m _ ih => exact ih.trans (hsz_step m)
  have hrel_mono : ∀ {s t : ℕ} (hst : s ≤ t) {rAr : ℕ} (r : τ.toLanguage.Relations rAr)
      (u : Fin rAr → Fin (sz s)),
      (str t).RelMap r (Fin.castLE (hsz_mono hst) ∘ u) ↔ (str s).RelMap r u := by
    intro s t hst
    induction hst with
    | refl => intro _ _ _; rfl
    | @step m hsm ih =>
      intro _ r u
      exact (hrel_step m r (Fin.castLE (hsz_mono hsm) ∘ u)).trans (ih r u)
  let M : τ.toLanguage.Structure (ChainCarrier sz) := chainLimitStructure sz str
  have hM_rel_at : ∀ {s rAr : ℕ} (r : τ.toLanguage.Relations rAr)
      (u : Fin rAr → ChainCarrier sz) (hs : ∀ i, (u i).1 < sz s),
      M.RelMap r u ↔ (str s).RelMap r (fun i => ⟨(u i).1, hs i⟩) := by
    intro s _ r u hs
    constructor
    · rintro ⟨s', hs', hrel'⟩
      let m := max s s'
      have hsm : s ≤ m := le_max_left s s'
      have hs'm : s' ≤ m := le_max_right s s'
      have h1 := (hrel_mono hs'm r (fun i => ⟨(u i).1, hs' i⟩)).2 hrel'
      have h2 : (Fin.castLE (hsz_mono hs'm) ∘ fun i => (⟨(u i).1, hs' i⟩ : Fin (sz s'))) =
          (Fin.castLE (hsz_mono hsm) ∘ fun i => (⟨(u i).1, hs i⟩ : Fin (sz s))) := by
        funext i; exact Fin.ext rfl
      rw [h2] at h1
      exact (hrel_mono hsm r (fun i => ⟨(u i).1, hs i⟩)).1 h1
    · intro hrel; exact ⟨s, hs, hrel⟩
  have hOnePoint : ∀ (k : ℕ) (e : Fin k → ChainCarrier sz)
      (B : τ.toLanguage.Structure (Fin (k + 1))),
      Function.Injective e → P (k + 1) B →
      (∀ {rAr : ℕ} (r : τ.toLanguage.Relations rAr) (u : Fin rAr → Fin k),
        M.RelMap r (e ∘ u) ↔ B.RelMap r (Fin.castSucc ∘ u)) →
      ∃ m' : ChainCarrier sz, m' ∉ Set.range e ∧
        ∀ {rAr : ℕ} (r : τ.toLanguage.Relations rAr) (u : Fin rAr → Fin (k + 1)),
          M.RelMap r (Fin.snoc e m' ∘ u) ↔ B.RelMap r u := by
    intro k e B he_inj hPB hrel_e
    have hs_ex : ∃ s : ℕ, ∀ i : Fin k, (e i).1 < sz s := by
      have hchoose : ∀ i : Fin k, ∃ s, (e i).1 < sz s := fun i => (e i).2
      let sMax : ℕ := Finset.univ.sup fun i : Fin k => Classical.choose (hchoose i)
      refine ⟨sMax, fun i => ?_⟩
      exact lt_of_lt_of_le (Classical.choose_spec (hchoose i))
        (hsz_mono (Finset.le_sup (f := fun j : Fin k => Classical.choose (hchoose j))
          (Finset.mem_univ i)))
    obtain ⟨s0, hs0⟩ := hs_ex
    let raw : Fin k → ℕ := fun i => (e i).1
    let Bbits : FinStructBits τ (k + 1) := structureToBits B
    obtain ⟨idx, hidx⟩ := henum ⟨k, raw, Bbits⟩
    let t := Nat.pair idx s0
    have hs0_le_t : s0 ≤ t := Nat.right_le_pair idx s0
    have hunpair : (Nat.unpair t).1 = idx := by simp [t, Nat.unpair_pair]
    have hbd_t : ∀ i : Fin k, raw i < sz t := fun i =>
      lt_of_lt_of_le (hs0 i) (hsz_mono hs0_le_t)
    have hB_eq : Bbits.toStructure = B := toStructure_structureToBits B
    have htask_eq : enum (Nat.unpair t).1 = ⟨k, raw, Bbits⟩ := by rw [hunpair, hidx]
    have hstep_prop := (fraisseStepFun P hHer hAmalg enum t (chain t)).2
    let propOf (task : Task) :=
      ∀ (_ : P (task.1 + 1) task.2.2.toStructure)
        (hbd : ∀ i : Fin task.1, task.2.1 i < (chain t).sz)
        (_ : Function.Injective fun i : Fin task.1 => (⟨task.2.1 i, hbd i⟩ : Fin (chain t).sz))
        (_ : ∀ {rAr : ℕ} (r : τ.toLanguage.Relations rAr) (u : Fin rAr → Fin task.1),
          (chain t).str.RelMap r (fun j => ⟨task.2.1 (u j), hbd (u j)⟩) ↔
            task.2.2.toStructure.RelMap r (Fin.castSucc ∘ u)),
        ∃ g' : @FirstOrder.Language.Embedding τ.toLanguage (Fin (task.1 + 1))
            (Fin (sz (t + 1))) task.2.2.toStructure (str (t + 1)),
          ∀ i : Fin task.1, (g'.toFun (Fin.castSucc i)).1 = task.2.1 i
    have hprop_pair : propOf ⟨k, raw, Bbits⟩ := by
      have h0 : propOf (enum (Nat.unpair t).1) := hstep_prop
      rwa [htask_eq] at h0
    have hrel_t : ∀ {rAr : ℕ} (r : τ.toLanguage.Relations rAr) (u : Fin rAr → Fin k),
        (chain t).str.RelMap r (fun j => ⟨raw (u j), hbd_t (u j)⟩) ↔
          Bbits.toStructure.RelMap r (Fin.castSucc ∘ u) := by
      intro _ r u
      have h1 := (hM_rel_at r (e ∘ u) fun j => hbd_t (u j)).symm.trans (hrel_e r u)
      change (str t).RelMap r (fun j => ⟨(e (u j)).1, hbd_t (u j)⟩) ↔
        Bbits.toStructure.RelMap r (Fin.castSucc ∘ u)
      rw [hB_eq]
      exact h1
    obtain ⟨g', hg'_comm⟩ := hprop_pair (hB_eq.symm ▸ hPB) hbd_t
      (fun i j hij => he_inj (Subtype.ext (Fin.mk.inj hij))) hrel_t
    let y : Fin (sz (t + 1)) := g'.toFun (Fin.last k)
    let m' : ChainCarrier sz := ⟨y.1, ⟨t + 1, y.2⟩⟩
    have hm'_not : m' ∉ Set.range e := by
      rintro ⟨i, hi⟩
      have hval : (g'.toFun (Fin.castSucc i)).1 = (g'.toFun (Fin.last k)).1 := by
        rw [hg'_comm i]; exact congrArg Subtype.val hi
      exact Fin.castSucc_ne_last i (g'.inj' (Fin.ext hval))
    let sn : Fin (k + 1) → ChainCarrier sz := Fin.snoc e m'
    have hsn_val : ∀ x : Fin (k + 1), (sn x).1 = (g'.toFun x).1 :=
      Fin.lastCases (by simp only [sn, Fin.snoc_last]; rfl)
        (fun i => by simpa [sn, raw] using (hg'_comm i).symm)
    refine ⟨m', hm'_not, fun {rAr} r u => ?_⟩
    have hbd_snoc : ∀ j : Fin rAr, ((sn ∘ u) j).1 < sz (t + 1) := by
      intro j
      change (sn (u j)).1 < sz (t + 1)
      rw [hsn_val (u j)]
      exact (g'.toFun (u j)).2
    change M.RelMap r (sn ∘ u) ↔ B.RelMap r u
    rw [@hM_rel_at (t + 1) rAr r (sn ∘ u) hbd_snoc]
    have hcomp : (fun i : Fin rAr => (⟨((sn ∘ u) i).1, hbd_snoc i⟩ : Fin (sz (t + 1)))) =
        g'.toFun ∘ u := funext fun i => Fin.ext (hsn_val (u i))
    rw [hcomp]
    have hrel_g' : (str (t + 1)).RelMap r (g'.toFun ∘ u) ↔ Bbits.toStructure.RelMap r u :=
      @FirstOrder.Language.Embedding.map_rel' τ.toLanguage (Fin (k + 1)) (Fin (sz (t + 1)))
        Bbits.toStructure (str (t + 1)) g' rAr r u
    exact hrel_g'.trans (by rw [hB_eq])
  refine ⟨ChainCarrier sz, inferInstance, M, ?_, ?_⟩
  · refine @isUltrahomogeneous_of_onePoint_ext τ (ChainCarrier sz) _ M ?_
    intro k e₁ e₂ m he₁ he₂ hrel hm_not
    let sn₁ : Fin (k + 1) → ChainCarrier sz := Fin.snoc e₁ m
    let B : τ.toLanguage.Structure (Fin (k + 1)) := FinRelSignature.inducedStructure M sn₁
    have hsnoc_inj : Function.Injective sn₁ := snoc_injective he₁ hm_not
    have hPB : P (k + 1) B := by
      have hchoose : ∀ i : Fin (k + 1), ∃ s, (sn₁ i).1 < sz s := fun i => (sn₁ i).2
      let sMax : ℕ := Finset.univ.sup fun i => Classical.choose (hchoose i)
      have hbd : ∀ i : Fin (k + 1), (sn₁ i).1 < sz sMax := fun i =>
        lt_of_lt_of_le (Classical.choose_spec (hchoose i))
          (hsz_mono (Finset.le_sup (f := fun j => Classical.choose (hchoose j))
            (Finset.mem_univ i)))
      let emb : @FirstOrder.Language.Embedding τ.toLanguage
          (Fin (k + 1)) (Fin (sz sMax)) B (str sMax) :=
        FinRelSignature.mkEmbedding B (str sMax) (fun i => ⟨(sn₁ i).1, hbd i⟩)
          (fun i j hij => hsnoc_inj (Subtype.ext (Fin.mk.inj hij))) fun r u =>
            (hM_rel_at r (sn₁ ∘ u) fun j => hbd (u j)).symm
      exact hHer ⟨emb⟩ (hP_chain sMax)
    obtain ⟨m', hm'_not, hsnoc'⟩ := hOnePoint k e₂ B he₂ hPB fun r u => by
      have h1 := (hrel r u).symm
      have h2 : sn₁ ∘ Fin.castSucc ∘ u = e₁ ∘ u := funext fun j => by simp [sn₁]
      change M.RelMap r (e₂ ∘ u) ↔ M.RelMap r (sn₁ ∘ Fin.castSucc ∘ u)
      rw [h2]
      exact h1
    exact ⟨m', hm'_not, fun r u => (hsnoc' r u).symm⟩
  · intro n A
    constructor
    · rintro ⟨emb⟩
      have hchoose : ∀ i : Fin n, ∃ s, (emb i).1 < sz s := fun i => (emb i).2
      let sMax : ℕ := Finset.univ.sup fun i => Classical.choose (hchoose i)
      have hbd : ∀ i : Fin n, (emb i).1 < sz sMax := fun i =>
        lt_of_lt_of_le (Classical.choose_spec (hchoose i))
          (hsz_mono (Finset.le_sup (f := fun j => Classical.choose (hchoose j))
            (Finset.mem_univ i)))
      let embFin : @FirstOrder.Language.Embedding τ.toLanguage
          (Fin n) (Fin (sz sMax)) A (str sMax) :=
        FinRelSignature.mkEmbedding A (str sMax) (fun i => ⟨(emb i).1, hbd i⟩)
          (fun i j hij => emb.injective (Subtype.ext (Fin.mk.inj hij))) fun r u =>
            (hM_rel_at r (emb ∘ u) fun j => hbd (u j)).symm.trans (emb.map_rel' r u)
      exact hHer ⟨embFin⟩ (hP_chain sMax)
    · intro hPA
      induction n with
      | zero =>
        refine ⟨FinRelSignature.mkEmbedding A M Fin.elim0 (fun i => Fin.elim0 i) fun r u => ?_⟩
        rcases r with ⟨r', hr'⟩
        have hgt := hpos r'
        exact Fin.elim0 (u ⟨0, by omega⟩)
      | succ k ih =>
        let A₀ : τ.toLanguage.Structure (Fin k) := FinRelSignature.inducedStructure A Fin.castSucc
        have hPA₀ : P k A₀ := hHer
          ⟨FinRelSignature.mkEmbedding A₀ A Fin.castSucc
            (Fin.castSucc_injective k) fun _ _ => Iff.rfl⟩
          hPA
        obtain ⟨emb₀⟩ := ih A₀ hPA₀
        obtain ⟨m', hm'_not, hsnoc⟩ := hOnePoint k emb₀ A emb₀.injective hPA fun r u =>
          emb₀.map_rel' r u
        exact ⟨FinRelSignature.mkEmbedding A M (Fin.snoc emb₀ m')
          (snoc_injective emb₀.injective hm'_not) hsnoc⟩

private theorem exists_embedding_of_countable_aux {τ : FinRelSignature}
    (hpos : ∀ r : Fin τ.numRels, 0 < τ.arity r) {D₁ D₂ : Type*}
    [Countable D₁] [A : τ.toLanguage.Structure D₁] [M : τ.toLanguage.Structure D₂]
    (hM : τ.toLanguage.IsUltrahomogeneous D₂)
    (hFin : ∀ (n : ℕ) (S : τ.toLanguage.Structure (Fin n)),
      Nonempty (@FirstOrder.Language.Embedding τ.toLanguage (Fin n) D₁ S A) →
      Nonempty (@FirstOrder.Language.Embedding τ.toLanguage (Fin n) D₂ S M)) :
    Nonempty (@FirstOrder.Language.Embedding τ.toLanguage D₁ D₂ A M) := by
  classical
  have hExtPair : τ.toLanguage.IsExtensionPair D₁ D₂ := by
    rintro ⟨f, hf_fg⟩ a
    by_cases ha : a ∈ f.dom
    · exact ⟨⟨f, hf_fg⟩, ha, le_rfl⟩
    · let S := f.dom ⊔ Substructure.closure τ.toLanguage {a}
      have hS_fg : S.FG := hf_fg.sup (Substructure.fg_closure_singleton a)
      have hS_fin : (S : Set D₁).Finite := finite_of_fg_rel hS_fg
      let sFin : Finset D₁ := hS_fin.toFinset
      let k := sFin.card
      let eFin : Fin k ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe sFin)).symm.trans
        (Equiv.subtypeEquivRight fun x => hS_fin.mem_toFinset)
      let SF : τ.toLanguage.Structure (Fin k) :=
        FinRelSignature.inducedStructure A (fun i => (eFin i).1)
      have hSF_embA : @FirstOrder.Language.Embedding τ.toLanguage (Fin k) D₁ SF A :=
        FinRelSignature.mkEmbedding SF A (fun i => (eFin i).1)
          (fun i j hij => eFin.injective (Subtype.ext hij)) fun _ _ => Iff.rfl
      obtain ⟨embSF⟩ := hFin k SF ⟨hSF_embA⟩
      have hS_embM : @FirstOrder.Language.Embedding τ.toLanguage S D₂ inferInstance M :=
        FinRelSignature.mkEmbedding inferInstance M (fun x => embSF (eFin.symm x))
          (embSF.injective.comp eFin.symm.injective) fun r u => by
            have h1 := embSF.map_rel' r (fun i => eFin.symm (u i))
            have h2 : (fun i => (eFin (eFin.symm (u i))).1) = fun i => (u i).1 :=
              funext fun i => by simp
            change M.RelMap r (embSF.toFun ∘ fun i => eFin.symm (u i)) ↔
              A.RelMap r (fun i => (u i).1)
            rw [h1]
            change A.RelMap r (fun i => (eFin (eFin.symm (u i))).1) ↔ A.RelMap r (fun i => (u i).1)
            rw [h2]
      have hdom_le_S : f.dom ≤ S := le_sup_left
      let ⟨f', eq_f'⟩ := @IsUltrahomogeneous.extend_embedding τ.toLanguage D₂ M hM
        f.dom inferInstance (f.dom.fg_iff_structure_fg.1 hf_fg)
        S inferInstance ⟨hS_embM⟩
        ((Substructure.subtype f.cod).comp f.toEquiv.toEmbedding)
        (Substructure.inclusion hdom_le_S)
      refine ⟨⟨⟨S, f'.toHom.range, f'.equivRange⟩, hS_fg⟩,
        Substructure.subset_closure.trans (le_sup_right : _ ≤ S) (Set.mem_singleton a),
        ⟨hdom_le_S, ?_⟩⟩
      ext x
      simp only [Embedding.comp_apply, Substructure.coe_subtype, eq_f', Substructure.coe_inclusion]
      rfl
  have hbot_empty_A : ∀ x : D₁, x ∉ (⊥ : τ.toLanguage.Substructure D₁) := fun x hx =>
    (mem_closure_rel_iff (∅ : Set D₁) x).1
      ((Substructure.closure_empty (L := τ.toLanguage) (M := D₁)).symm ▸ hx)
  have hbot_empty_M : ∀ y : D₂, y ∉ (⊥ : τ.toLanguage.Substructure D₂) := fun y hy =>
    (mem_closure_rel_iff (∅ : Set D₂) y).1
      ((Substructure.closure_empty (L := τ.toLanguage) (M := D₂)).symm ▸ hy)
  let botEquiv : (⊥ : τ.toLanguage.Substructure D₁) ≃[τ.toLanguage]
      (⊥ : τ.toLanguage.Substructure D₂) :=
    FinRelSignature.mkEquiv inferInstance inferInstance
      { toFun := fun x => False.elim (hbot_empty_A x.1 x.2)
        invFun := fun y => False.elim (hbot_empty_M y.1 y.2)
        left_inv := fun x => False.elim (hbot_empty_A x.1 x.2)
        right_inv := fun y => False.elim (hbot_empty_M y.1 y.2) }
      fun r u => by
        rcases r with ⟨r', hr'⟩
        have hgt := hpos r'
        exact False.elim (hbot_empty_A (u ⟨0, by omega⟩).1 (u ⟨0, by omega⟩).2)
  let base : τ.toLanguage.FGEquiv D₁ D₂ := ⟨⟨⊥, ⊥, botEquiv⟩, Substructure.fg_bot⟩
  obtain ⟨emb, _⟩ := embedding_from_cg (L := τ.toLanguage) (M := D₁) (N := D₂)
    cg_of_countable base hExtPair
  exact ⟨emb⟩

/-- **Countable Universality Theorem**: any countable structure over a positive-arity finite
relational signature whose finite induced substructures embed into an ultrahomogeneous structure
`M` itself embeds into `M`. -/
theorem exists_embedding_of_countable {τ : FinRelSignature}
    (hpos : ∀ r : Fin τ.numRels, 0 < τ.arity r) {D₁ D₂ : Type*}
    [Countable D₁] {A : τ.toLanguage.Structure D₁} {M : τ.toLanguage.Structure D₂}
    (hM : @FirstOrder.Language.IsUltrahomogeneous τ.toLanguage D₂ M)
    (hFin : ∀ (n : ℕ) (S : τ.toLanguage.Structure (Fin n)),
      Nonempty (@FirstOrder.Language.Embedding τ.toLanguage (Fin n) D₁ S A) →
      Nonempty (@FirstOrder.Language.Embedding τ.toLanguage (Fin n) D₂ S M)) :
    Nonempty (@FirstOrder.Language.Embedding τ.toLanguage D₁ D₂ A M) :=
  @exists_embedding_of_countable_aux τ hpos D₁ D₂ _ A M hM hFin

end CslibFrontier.ModelTheory.FraisseRel
