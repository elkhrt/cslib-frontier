/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Cslib.Computability.Languages.SyntacticMonoid
public import Mathlib.Order.BooleanSubalgebra

import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic

/-!
# Varieties of Finite Monoids, Language Varieties, and Eilenberg's Variety Theorem

Algebraic theory of varieties of finite monoids (pseudovarieties closed under submonoids,
quotients, and finite direct products) and varieties of regular languages (families of Boolean
subalgebras of regular languages closed under inverse free-monoid homomorphisms and two-sided
quotients), culminating in Eilenberg's bijective variety correspondence `eilenbergEquiv`, together
with standard commutative varieties (`varTriv`, `varAb2`, `varJ1`, `varGCom`, `varJ1JoinGCom`,
`varCom`).

## Main definitions

* `regularLanguages`: the Boolean subalgebra of regular languages over an alphabet `A`.
* `FiniteMonoidVariety` and `LanguageVariety`: varieties of finite monoids and regular languages.
* `monoidsToLanguages` and `languagesToMonoids`: the Eilenberg correspondence maps.
* `varTriv`, `varAb2`, `varJ1`, `varGCom`, `varJ1JoinGCom`, `varCom`: concrete commutative
  monoid varieties.

## Main results

* `eilenbergEquiv`: Eilenberg's variety theorem establishing an equivalence
  `FiniteMonoidVariety ≃ LanguageVariety`.
* `isCommutative_monoidsToLanguages_iff`: commutativity equivalence across Eilenberg duality.
* `pow_factorial_const_of_finite`: stabilization and idempotence of `x ^ n!` in finite monoids.
-/

public section

namespace CslibFrontier.Computability.Languages

open Set FreeMonoid

section RegularSubalgebra

/-- The Boolean subalgebra of all regular languages over an alphabet `A`. -/
def regularLanguages (A : Type) : BooleanSubalgebra (Set (List A)) where
  carrier := {L : Language A | L.IsRegular}
  supClosed' _ h₁ _ h₂ := Cslib.Language.IsRegular.add h₁ h₂
  infClosed' _ h₁ _ h₂ := Cslib.Language.IsRegular.inf h₁ h₂
  compl_mem' hL := Cslib.Language.IsRegular.compl hL
  bot_mem' := Cslib.Language.IsRegular.zero

/-- Membership in `regularLanguages A` is `Language.IsRegular`. -/
@[simp]
theorem mem_regularLanguages {A : Type} {L : Set (List A)} :
    L ∈ regularLanguages A ↔ Language.IsRegular L := Iff.rfl

/-- Preimage of a language along a free-monoid homomorphism `FreeMonoid A →* FreeMonoid B`. -/
def preimageHom {A B : Type} (φ : FreeMonoid A →* FreeMonoid B) (L : Set (List B)) :
    Set (List A) :=
  (fun w : List A ↦ (φ (ofList w)).toList) ⁻¹' L

/-- Left quotient `a⁻¹ L = {w | a :: w ∈ L}`. -/
def leftQuot {A : Type} (a : A) (L : Set (List A)) : Set (List A) :=
  {w | a :: w ∈ L}

/-- Right quotient `L a⁻¹ = {w | w ++ [a] ∈ L}`. -/
def rightQuot {A : Type} (a : A) (L : Set (List A)) : Set (List A) :=
  {w | w ++ [a] ∈ L}

/-- Two-sided quotient `x⁻¹ L y⁻¹ = {w | x ++ w ++ y ∈ L}`. -/
def twoSidedQuot {A : Type} (x y : List A) (L : Set (List A)) : Set (List A) :=
  {w | x ++ w ++ y ∈ L}

/-- Preimage of a language recognized by `ψ : FreeMonoid B →* M` under `φ : FreeMonoid A →*
FreeMonoid B` is recognized by `ψ.comp φ`. -/
theorem preimageHom_recognized {A B M : Type} [Monoid M]
    (φ : FreeMonoid A →* FreeMonoid B) (ψ : FreeMonoid B →* M) (S : Set M) :
    preimageHom φ ((ψ ∘ ofList) ⁻¹' S) = ((ψ.comp φ) ∘ ofList) ⁻¹' S := by
  ext w
  simp [preimageHom, Function.comp]

/-- Left quotient of a monoid-recognized language is recognized by the same monoid. -/
theorem leftQuot_recognized {A M : Type} [Monoid M]
    (φ : FreeMonoid A →* M) (S : Set M) (a : A) :
    leftQuot a ((φ ∘ ofList) ⁻¹' S) =
      (φ ∘ ofList) ⁻¹' {m : M | φ (of a) * m ∈ S} := by
  ext w
  change φ (ofList (a :: w)) ∈ S ↔ φ (of a) * φ (ofList w) ∈ S
  have hcons : ofList (a :: w) = of a * ofList w := rfl
  rw [hcons, map_mul]

/-- Right quotient of a monoid-recognized language is recognized by the same monoid. -/
theorem rightQuot_recognized {A M : Type} [Monoid M]
    (φ : FreeMonoid A →* M) (S : Set M) (a : A) :
    rightQuot a ((φ ∘ ofList) ⁻¹' S) =
      (φ ∘ ofList) ⁻¹' {m : M | m * φ (of a) ∈ S} := by
  ext w
  change φ (ofList (w ++ [a])) ∈ S ↔ φ (ofList w) * φ (of a) ∈ S
  rw [ofList_append, map_mul]
  rfl

end RegularSubalgebra

section Varieties

/-- A variety of finite monoids: a class of finite monoids closed under submonoids (injective
homomorphisms), quotients (surjective homomorphisms), and finite direct products. -/
@[ext]
structure FiniteMonoidVariety where
  /-- Membership of a finite monoid `M` in the variety. -/
  mem : ∀ (M : Type) [Monoid M] [Finite M], Prop
  /-- Closure under injective homomorphisms (submonoids and isomorphisms). -/
  of_injective : ∀ {M N : Type} [Monoid M] [Finite M] [Monoid N] [Finite N]
    (f : N →* M), Function.Injective f → mem M → mem N
  /-- Closure under surjective homomorphisms (quotients and isomorphisms). -/
  of_surjective : ∀ {M N : Type} [Monoid M] [Finite M] [Monoid N] [Finite N]
    (f : M →* N), Function.Surjective f → mem M → mem N
  /-- Closure under finite products. -/
  pi : ∀ {ι : Type} [Fintype ι] (M : ι → Type) [∀ i, Monoid (M i)] [∀ i, Finite (M i)],
    (∀ i, mem (M i)) → mem (∀ i, M i)

namespace FiniteMonoidVariety

/-- Every variety of finite monoids contains the trivial monoid `PUnit`. -/
theorem mem_punit (V : FiniteMonoidVariety) : V.mem PUnit := by
  have hpi : V.mem (∀ _ : PEmpty, PUnit) := V.pi (fun _ ↦ PUnit) (fun i ↦ i.elim)
  let f : (∀ _ : PEmpty, PUnit) →* PUnit :=
    { toFun := fun _ ↦ PUnit.unit
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  exact V.of_surjective f (fun ⟨⟩ ↦ ⟨fun i ↦ i.elim, rfl⟩) hpi

/-- Every variety of finite monoids is closed under binary products. -/
theorem mem_prod (V : FiniteMonoidVariety) {M N : Type} [Monoid M] [Finite M]
    [Monoid N] [Finite N] (hM : V.mem M) (hN : V.mem N) : V.mem (M × N) := by
  let F : Bool → Type := fun b ↦ match b with | false => N | true => M
  let _ : ∀ b, Monoid (F b) := fun b ↦ match b with | false => ‹Monoid N› | true => ‹Monoid M›
  have _ : ∀ b, Finite (F b) := fun b ↦ match b with | false => ‹Finite N› | true => ‹Finite M›
  have hF : ∀ b, V.mem (F b) := fun b ↦ match b with | false => hN | true => hM
  have hpi : V.mem (∀ b, F b) := V.pi F hF
  let e : (M × N) →* (∀ b, F b) :=
    { toFun := fun p b ↦ match b with | false => p.2 | true => p.1
      map_one' := by funext b; cases b <;> rfl
      map_mul' := fun p q ↦ by funext b; cases b <;> rfl }
  refine V.of_injective e (fun p q hpq ↦ Prod.ext ?_ ?_) hpi
  · exact congrFun hpq true
  · exact congrFun hpq false

/-- Every variety of finite monoids is closed under finite indexed products `[Finite ι]`. -/
theorem mem_pi_finite (V : FiniteMonoidVariety) {ι : Type} [Finite ι] (M : ι → Type)
    [∀ i, Monoid (M i)] [∀ i, Finite (M i)] (h : ∀ i, V.mem (M i)) : V.mem (∀ i, M i) := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  exact V.pi M h

/-- A language `L` over `A` is recognized by a variety of finite monoids `V`. -/
def RecognizedBy (V : FiniteMonoidVariety) (A : Type) (L : Set (List A)) : Prop :=
  ∃ (M : Type) (_ : Monoid M) (_ : Finite M),
    V.mem M ∧ ∃ (φ : FreeMonoid A →* M) (S : Set M), (φ ∘ ofList) ⁻¹' S = L

/-- Characterization of `FiniteMonoidVariety.RecognizedBy`. -/
theorem recognizedBy_iff {V : FiniteMonoidVariety} {A : Type} {L : Set (List A)} :
    V.RecognizedBy A L ↔
      ∃ (M : Type) (_ : Monoid M) (_ : Finite M),
        V.mem M ∧ ∃ (φ : FreeMonoid A →* M) (S : Set M), (φ ∘ ofList) ⁻¹' S = L :=
  Iff.rfl

/-- A variety of finite monoids is commutative if every member monoid is commutative. -/
def IsCommutative (V : FiniteMonoidVariety) : Prop :=
  ∀ (M : Type) [Monoid M] [Finite M], V.mem M → ∀ x y : M, x * y = y * x

/-- Commutativity of a monoid in a commutative variety. -/
theorem IsCommutative.mul_comm {V : FiniteMonoidVariety} (h : V.IsCommutative)
    {M : Type} [Monoid M] [Finite M] (hM : V.mem M) (x y : M) : x * y = y * x :=
  h M hM x y

/-- A variety of finite monoids is nontrivial if it contains a nontrivial monoid. -/
def IsNontrivial (V : FiniteMonoidVariety) : Prop :=
  ∃ (M : Type) (_ : Monoid M) (_ : Finite M), V.mem M ∧ Nontrivial M

/-- Unfolding lemma for `FiniteMonoidVariety.IsNontrivial`. -/
theorem isNontrivial_iff {V : FiniteMonoidVariety} :
    V.IsNontrivial ↔ ∃ (M : Type) (_ : Monoid M) (_ : Finite M), V.mem M ∧ Nontrivial M :=
  Iff.rfl

/-- Non-involution condition: `V` contains a finite monoid with an element `x` satisfying
`x ^ 2 ≠ 1`. -/
def HasNonInvolution (V : FiniteMonoidVariety) : Prop :=
  ∃ (M : Type) (_ : Monoid M) (_ : Finite M), V.mem M ∧ ∃ x : M, x ^ 2 ≠ 1

/-- Unfolding lemma for `FiniteMonoidVariety.HasNonInvolution`. -/
theorem hasNonInvolution_iff {V : FiniteMonoidVariety} :
    V.HasNonInvolution ↔
      ∃ (M : Type) (_ : Monoid M) (_ : Finite M), V.mem M ∧ ∃ x : M, x ^ 2 ≠ 1 :=
  Iff.rfl

/-- Every variety with a non-involution is nontrivial. -/
theorem IsNontrivial.of_hasNonInvolution {V : FiniteMonoidVariety}
    (h : V.HasNonInvolution) : V.IsNontrivial := by
  obtain ⟨M, _, _, hM, x, hx⟩ := h
  refine ⟨M, _, _, hM, ⟨x, 1, fun h1 ↦ hx ?_⟩⟩
  simp [h1]

/-- If `L` is recognized by `M ∈ V`, then `Language.SyntacticMonoid L` lies in `V`. -/
theorem syntacticMonoid_mem_of_recognized (V : FiniteMonoidVariety) {A : Type}
    {L : Language A} [Finite (Language.SyntacticMonoid L)] (hL : V.RecognizedBy A L) :
    V.mem (Language.SyntacticMonoid L) := by
  obtain ⟨M, _, _, hMV, φ, S, hEqL⟩ := hL
  let Img : Submonoid M := MonoidHom.mrange φ
  have _ : Finite Img := Subtype.finite
  have hImg : V.mem Img := V.of_injective Img.subtype Subtype.val_injective hMV
  let φ' : FreeMonoid A →* Img := φ.mrangeRestrict
  have hsurj : Function.Surjective φ' := fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
  have hfac : ∀ x y : FreeMonoid A, φ' x = φ' y →
      Language.homSyntacticMonoid L x = Language.homSyntacticMonoid L y := by
    intro x y hxy
    have hφ : φ x = φ y := congrArg Subtype.val hxy
    have hx : x = ofList x.toList := (ofList_toList x).symm
    have hy : y = ofList y.toList := (ofList_toList y).symm
    rw [hx, hy, Language.homSyntacticMonoid_iff_myhillCongruence]
    intro w z
    rw [← hEqL]
    change φ (ofList (w ++ x.toList ++ z)) ∈ S ↔ φ (ofList (w ++ y.toList ++ z)) ∈ S
    simp only [ofList_append, map_mul, ofList_toList, hφ]
  let qFun : Img → Language.SyntacticMonoid L := fun m ↦
    Language.homSyntacticMonoid L (Classical.choose (hsurj m))
  have hqFun_eq : ∀ x : FreeMonoid A, qFun (φ' x) = Language.homSyntacticMonoid L x := fun x ↦
    hfac _ _ (Classical.choose_spec (hsurj (φ' x)))
  let q : Img →* Language.SyntacticMonoid L :=
    { toFun := qFun
      map_one' := by rw [← map_one φ', hqFun_eq, map_one]
      map_mul' := fun m₁ m₂ ↦ by
        obtain ⟨x₁, rfl⟩ := hsurj m₁
        obtain ⟨x₂, rfl⟩ := hsurj m₂
        rw [← map_mul φ', hqFun_eq, map_mul, hqFun_eq, hqFun_eq] }
  refine V.of_surjective q ?_ hImg
  intro y
  refine Quotient.inductionOn' y fun x ↦ ⟨φ' x, hqFun_eq x⟩

end FiniteMonoidVariety

/-- A variety of regular languages: a family of Boolean subalgebras of regular languages closed
under inverse free-monoid homomorphisms and left and right quotients. -/
@[ext]
structure LanguageVariety where
  /-- The Boolean algebra `𝒱_A` of languages over each finite alphabet `A`. -/
  langs : ∀ (A : Type) [Finite A], BooleanSubalgebra (Set (List A))
  /-- Every language in `𝒱_A` is regular. -/
  isRegular : ∀ {A : Type} [Finite A] {L : Set (List A)}, L ∈ langs A → Language.IsRegular L
  /-- Closure under inverse free-monoid homomorphisms. -/
  preimage_hom : ∀ {A B : Type} [Finite A] [Finite B] (φ : FreeMonoid A →* FreeMonoid B)
    {L : Set (List B)}, L ∈ langs B → preimageHom φ L ∈ langs A
  /-- Closure under left letter quotients. -/
  left_quot : ∀ {A : Type} [Finite A] (a : A) {L : Set (List A)},
    L ∈ langs A → leftQuot a L ∈ langs A
  /-- Closure under right letter quotients. -/
  right_quot : ∀ {A : Type} [Finite A] (a : A) {L : Set (List A)},
    L ∈ langs A → rightQuot a L ∈ langs A

namespace LanguageVariety

/-- Closure of `𝒱` under two-sided word quotients `x⁻¹ L y⁻¹`. -/
theorem twoSidedQuot_mem (𝒱 : LanguageVariety) {A : Type} [Finite A]
    (x y : List A) {L : Set (List A)} (hL : L ∈ 𝒱.langs A) :
    twoSidedQuot x y L ∈ 𝒱.langs A := by
  have hleft : ∀ (u : List A) {K : Set (List A)}, K ∈ 𝒱.langs A →
      {w | u ++ w ∈ K} ∈ 𝒱.langs A := by
    intro u
    induction u with
    | nil => intro K hK; simpa using hK
    | cons a u ih =>
      intro K hK
      have h1 : {w | (a :: u) ++ w ∈ K} = {w | u ++ w ∈ leftQuot a K} := rfl
      rw [h1]
      exact ih (𝒱.left_quot a hK)
  have hright : ∀ (v : List A) {K : Set (List A)}, K ∈ 𝒱.langs A →
      {w | w ++ v ∈ K} ∈ 𝒱.langs A := by
    intro v
    induction v with
    | nil => intro K hK; simpa using hK
    | cons a v ih =>
      intro K hK
      have h1 : {w | w ++ (a :: v) ∈ K} = rightQuot a {u | u ++ v ∈ K} := by
        ext w
        change w ++ (a :: v) ∈ K ↔ (w ++ [a]) ++ v ∈ K
        simp [List.append_assoc]
      rw [h1]
      exact 𝒱.right_quot a (ih hK)
  have h2 : twoSidedQuot x y L = {w | w ++ y ∈ {u | x ++ u ∈ L}} := by
    ext w
    change x ++ w ++ y ∈ L ↔ x ++ (w ++ y) ∈ L
    rw [List.append_assoc]
  rw [h2]
  exact hright y (hleft x hL)

/-- A variety of languages is commutative if every language in it is closed under letter
permutations. -/
def IsCommutative (𝒱 : LanguageVariety) : Prop :=
  ∀ {A : Type} [Finite A] {L : Set (List A)}, L ∈ 𝒱.langs A →
    ∀ u v : List A, u.Perm v → (u ∈ L ↔ v ∈ L)

end LanguageVariety

/-- Eilenberg map from varieties of finite monoids to varieties of regular languages. -/
def monoidsToLanguages (V : FiniteMonoidVariety) : LanguageVariety where
  langs A _ :=
    { carrier := {L | V.RecognizedBy A L}
      supClosed' := by
        rintro L₁ ⟨M₁, _, _, hM₁, φ₁, S₁, rfl⟩ L₂ ⟨M₂, _, _, hM₂, φ₂, S₂, rfl⟩
        refine ⟨M₁ × M₂, inferInstance, inferInstance, V.mem_prod hM₁ hM₂,
          φ₁.prod φ₂, {p | p.1 ∈ S₁ ∨ p.2 ∈ S₂}, ?_⟩
        ext w; simp
      infClosed' := by
        rintro L₁ ⟨M₁, _, _, hM₁, φ₁, S₁, rfl⟩ L₂ ⟨M₂, _, _, hM₂, φ₂, S₂, rfl⟩
        refine ⟨M₁ × M₂, inferInstance, inferInstance, V.mem_prod hM₁ hM₂,
          φ₁.prod φ₂, {p | p.1 ∈ S₁ ∧ p.2 ∈ S₂}, ?_⟩
        ext w; simp
      compl_mem' := by
        rintro L ⟨M, _, _, hM, φ, S, rfl⟩
        refine ⟨M, _, _, hM, φ, Sᶜ, ?_⟩
        ext w; simp
      bot_mem' := by
        refine ⟨PUnit, inferInstance, inferInstance, V.mem_punit, 1, ∅, ?_⟩
        ext w; simp }
  isRegular := by
    rintro A _ L ⟨M, _, _, _, φ, S, rfl⟩
    exact Language.IsRegular.of_finite_monoid φ S
  preimage_hom := by
    rintro A B _ _ φ L ⟨M, _, _, hM, ψ, S, rfl⟩
    exact ⟨M, _, _, hM, ψ.comp φ, S, (preimageHom_recognized φ ψ S).symm⟩
  left_quot := by
    rintro A _ a L ⟨M, _, _, hM, φ, S, rfl⟩
    exact ⟨M, _, _, hM, φ, {m | φ (of a) * m ∈ S}, (leftQuot_recognized φ S a).symm⟩
  right_quot := by
    rintro A _ a L ⟨M, _, _, hM, φ, S, rfl⟩
    exact ⟨M, _, _, hM, φ, {m | m * φ (of a) ∈ S}, (rightQuot_recognized φ S a).symm⟩

/-- Membership in `(monoidsToLanguages V).langs A` is `V.RecognizedBy A`. -/
theorem mem_monoidsToLanguages_langs {V : FiniteMonoidVariety} {A : Type} [Finite A]
    {L : Set (List A)} :
    L ∈ (monoidsToLanguages V).langs A ↔ V.RecognizedBy A L :=
  Iff.rfl

/-- Eilenberg map from varieties of regular languages to varieties of finite monoids. -/
def languagesToMonoids (𝒱 : LanguageVariety) : FiniteMonoidVariety where
  mem M _ _ := ∀ (A : Type) [Finite A] (φ : FreeMonoid A →* M) (S : Set M),
    (φ ∘ ofList) ⁻¹' S ∈ 𝒱.langs A
  of_injective := by
    intro M N _ _ _ _ f hf hM A _ φ S
    have hEq : (φ ∘ ofList) ⁻¹' S = ((f.comp φ) ∘ ofList) ⁻¹' (f '' S) := by
      ext w
      simp [Function.comp, hf.mem_set_image]
    rw [hEq]
    exact hM A (f.comp φ) (f '' S)
  of_surjective := by
    intro M N _ _ _ _ f hf hM A _ φ S
    let liftMap : A → M := fun a ↦ Classical.choose (hf (φ (of a)))
    let ψ : FreeMonoid A →* M := FreeMonoid.lift liftMap
    have hcomp : f.comp ψ = φ := by
      apply FreeMonoid.hom_eq
      intro a
      exact Classical.choose_spec (hf (φ (of a)))
    have hEq : (φ ∘ ofList) ⁻¹' S = (ψ ∘ ofList) ⁻¹' (f ⁻¹' S) := by
      ext w
      simp only [mem_preimage, Function.comp_apply, ← hcomp, MonoidHom.comp_apply]
    rw [hEq]
    exact hM A ψ (f ⁻¹' S)
  pi := by
    classical
    intro ι _ M _ _ hM A _ φ S
    have hfinS : S.Finite := Set.toFinite S
    have hEq : (φ ∘ ofList) ⁻¹' S = ⋃ m ∈ S, ⋂ i : ι,
        ((Pi.evalMonoidHom M i).comp φ ∘ ofList) ⁻¹' {m i} := by
      ext w
      simp only [mem_preimage, Function.comp_apply, mem_iUnion, mem_iInter,
        MonoidHom.comp_apply, Pi.evalMonoidHom_apply, mem_singleton_iff]
      constructor
      · intro hw
        exact ⟨φ (ofList w), hw, fun _ ↦ rfl⟩
      · rintro ⟨m, hm, hEqm⟩
        have : φ (ofList w) = m := funext hEqm
        rwa [this]
    rw [hEq]
    have hinner : ∀ m ∈ S, (⋂ i : ι, ((Pi.evalMonoidHom M i).comp φ ∘ ofList) ⁻¹' {m i}) ∈
        𝒱.langs A := fun m _ ↦ by
      have := (𝒱.langs A).iInf_mem fun i ↦ hM i A ((Pi.evalMonoidHom M i).comp φ) {m i}
      simpa only [Set.iInf_eq_iInter] using this
    have := (𝒱.langs A).biSup_mem hfinS hinner
    simpa only [Set.iSup_eq_iUnion] using this

/-- The syntactic monoid of every language `L ∈ 𝒱.langs A` belongs to `languagesToMonoids 𝒱`. -/
theorem syntacticMonoid_mem_languagesToMonoids (𝒱 : LanguageVariety) {A : Type} [Finite A]
    {L : Language A} [Finite (Language.SyntacticMonoid L)] (hL : L ∈ 𝒱.langs A) :
    (languagesToMonoids 𝒱).mem (Language.SyntacticMonoid L) := by
  classical
  have _ : Fintype (Language.SyntacticMonoid L) := Fintype.ofFinite _
  intro B _ φ S
  have hsurj : Function.Surjective (Language.homSyntacticMonoid L) :=
    fun y ↦ Quotient.inductionOn' y fun x ↦ ⟨x, rfl⟩
  let lift : B → FreeMonoid A := fun b ↦ Classical.choose (hsurj (φ (of b)))
  let ψ : FreeMonoid B →* FreeMonoid A := FreeMonoid.lift lift
  have hcomp : (Language.homSyntacticMonoid L).comp ψ = φ := by
    apply FreeMonoid.hom_eq
    intro b
    exact Classical.choose_spec (hsurj (φ (of b)))
  have hfiber : ∀ m : Language.SyntacticMonoid L,
      (Language.homSyntacticMonoid L ∘ ofList) ⁻¹' {m} ∈ 𝒱.langs A := by
    intro m
    obtain ⟨w₀, hw₀⟩ := hsurj m
    have hsep : ∀ m' : Language.SyntacticMonoid L, m' ≠ m →
        ∃ x y : List A, ((x ++ w₀.toList ++ y ∈ L) ↔
          ¬ (x ++ (Classical.choose (hsurj m')).toList ++ y ∈ L)) := by
      intro m' hm'
      by_contra hall
      apply hm'
      rw [← hw₀, ← Classical.choose_spec (hsurj m')]
      have h1 : Classical.choose (hsurj m') = ofList (Classical.choose (hsurj m')).toList :=
        (ofList_toList _).symm
      have h2 : w₀ = ofList w₀.toList := (ofList_toList _).symm
      rw [h1, h2, Language.homSyntacticMonoid_iff_myhillCongruence]
      intro x y
      by_cases hA : x ++ w₀.toList ++ y ∈ L <;>
        by_cases hB : x ++ (Classical.choose (hsurj m')).toList ++ y ∈ L
      · exact ⟨fun _ ↦ hA, fun _ ↦ hB⟩
      · exact (hall ⟨x, y, ⟨fun _ ↦ hB, fun _ ↦ hA⟩⟩).elim
      · exact (hall ⟨x, y, ⟨fun h ↦ (hA h).elim, fun h ↦ (h hB).elim⟩⟩).elim
      · exact ⟨fun h ↦ (hB h).elim, fun h ↦ (hA h).elim⟩
    let sepSet : ∀ m' : {m' : Language.SyntacticMonoid L // m' ≠ m}, Set (List A) := fun m' ↦
      let x := Classical.choose (hsep m'.1 m'.2)
      let y := Classical.choose (Classical.choose_spec (hsep m'.1 m'.2))
      if x ++ w₀.toList ++ y ∈ L then twoSidedQuot x y L else (twoSidedQuot x y L)ᶜ
    have hsepMem : ∀ m' : {m' : Language.SyntacticMonoid L // m' ≠ m},
        sepSet m' ∈ 𝒱.langs A := by
      intro m'
      dsimp only [sepSet]
      split_ifs
      · exact 𝒱.twoSidedQuot_mem _ _ hL
      · exact (𝒱.langs A).compl_mem (𝒱.twoSidedQuot_mem _ _ hL)
    have hEq : (Language.homSyntacticMonoid L ∘ ofList) ⁻¹' {m} =
        ⋂ m' : {m' : Language.SyntacticMonoid L // m' ≠ m}, sepSet m' := by
      ext u
      simp only [mem_preimage, Function.comp_apply, mem_singleton_iff, mem_iInter]
      constructor
      · intro hu m'
        dsimp only [sepSet]
        set x := Classical.choose (hsep m'.1 m'.2)
        set y := Classical.choose (Classical.choose_spec (hsep m'.1 m'.2))
        have heqv : (Language.MyhillCongruence L).eq u w₀.toList := by
          rw [← Language.homSyntacticMonoid_iff_myhillCongruence, ofList_toList, hu, hw₀]
        have hxy : x ++ u ++ y ∈ L ↔ x ++ w₀.toList ++ y ∈ L := heqv x y
        split_ifs with hw
        · exact hxy.mpr hw
        · exact fun h ↦ hw (hxy.mp h)
      · intro hall
        by_contra hne
        have hm' := hall ⟨Language.homSyntacticMonoid L (ofList u), hne⟩
        dsimp only [sepSet] at hm'
        set m' : {m' : Language.SyntacticMonoid L // m' ≠ m} :=
          ⟨Language.homSyntacticMonoid L (ofList u), hne⟩
        set x := Classical.choose (hsep m'.1 m'.2)
        set y := Classical.choose (Classical.choose_spec (hsep m'.1 m'.2))
        have hspec := Classical.choose_spec (Classical.choose_spec (hsep m'.1 m'.2))
        have heqv : (Language.MyhillCongruence L).eq u
            (Classical.choose (hsurj m'.1)).toList := by
          rw [← Language.homSyntacticMonoid_iff_myhillCongruence, ofList_toList,
            Classical.choose_spec (hsurj m'.1)]
        have hxy : x ++ u ++ y ∈ L ↔ x ++ (Classical.choose (hsurj m'.1)).toList ++ y ∈ L :=
          heqv x y
        split_ifs at hm' with hw
        · exact (hspec.mp hw) (hxy.mp hm')
        · have hnot : ¬ (x ++ (Classical.choose (hsurj m'.1)).toList ++ y ∈ L) → False :=
            fun h ↦ hw (hspec.mpr h)
          exact hm' (hxy.mpr (by by_contra h; exact hnot h))
    rw [hEq]
    have := (𝒱.langs A).iInf_mem hsepMem
    simpa only [Set.iInf_eq_iInter] using this
  have hS : (Language.homSyntacticMonoid L ∘ ofList) ⁻¹' S ∈ 𝒱.langs A := by
    have hEq : (Language.homSyntacticMonoid L ∘ ofList) ⁻¹' S =
        ⋃ m ∈ S, (Language.homSyntacticMonoid L ∘ ofList) ⁻¹' {m} := by
      ext w; simp
    rw [hEq]
    have := (𝒱.langs A).biSup_mem (Set.toFinite S) (fun m _ ↦ hfiber m)
    simpa only [Set.iSup_eq_iUnion] using this
  have hpre : (φ ∘ ofList) ⁻¹' S =
      preimageHom ψ ((Language.homSyntacticMonoid L ∘ ofList) ⁻¹' S) := by
    ext w
    simp only [preimageHom, mem_preimage, Function.comp_apply, ofList_toList, ← hcomp,
      MonoidHom.comp_apply]
  rw [hpre]
  exact 𝒱.preimage_hom ψ hS

/-- Eilenberg's Variety Theorem: mutually inverse bijective correspondence between varieties of
finite monoids and varieties of regular languages. -/
def eilenbergEquiv : FiniteMonoidVariety ≃ LanguageVariety where
  toFun := monoidsToLanguages
  invFun := languagesToMonoids
  left_inv V := by
    classical
    apply FiniteMonoidVariety.ext
    funext M _ _
    apply propext
    constructor
    · intro hM
      have _ : Fintype M := Fintype.ofFinite M
      let evalM : FreeMonoid M →* M := FreeMonoid.lift id
      let Lm : M → Language M := fun m ↦ (evalM ∘ ofList) ⁻¹' {m}
      have _ : ∀ m : M, Finite (Language.SyntacticMonoid (Lm m)) := fun m ↦
        (Language.IsRegular.iff_finite_syntacticMonoid (Lm m)).mp
          (Language.IsRegular.of_finite_monoid evalM {m})
      have hMem : ∀ m : M, V.mem (Language.SyntacticMonoid (Lm m)) := fun m ↦
        V.syntacticMonoid_mem_of_recognized (hM M evalM {m})
      have hprod : V.mem (∀ m : M, Language.SyntacticMonoid (Lm m)) := V.pi _ hMem
      let emb : M →* ∀ m : M, Language.SyntacticMonoid (Lm m) :=
        { toFun := fun x m ↦ Language.homSyntacticMonoid (Lm m) (of x)
          map_one' := by
            funext m
            have : of (1 : M) = ofList [1] := rfl
            rw [this]
            change Language.homSyntacticMonoid (Lm m) (ofList [1]) =
              Language.homSyntacticMonoid (Lm m) (ofList [])
            rw [Language.homSyntacticMonoid_iff_myhillCongruence]
            intro w z
            change evalM (ofList (w ++ [1] ++ z)) = m ↔ evalM (ofList (w ++ [] ++ z)) = m
            simp [evalM]
          map_mul' := fun x y ↦ by
            funext m
            change Language.homSyntacticMonoid (Lm m) (ofList [x * y]) =
              Language.homSyntacticMonoid (Lm m) (ofList [x, y])
            rw [Language.homSyntacticMonoid_iff_myhillCongruence]
            intro w z
            change evalM (ofList (w ++ [x * y] ++ z)) = m ↔
              evalM (ofList (w ++ [x, y] ++ z)) = m
            simp [evalM, mul_assoc] }
      refine V.of_injective emb ?_ hprod
      intro x y hxy
      have hmx := congrFun hxy x
      change Language.homSyntacticMonoid (Lm x) (ofList [x]) =
        Language.homSyntacticMonoid (Lm x) (ofList [y]) at hmx
      rw [Language.homSyntacticMonoid_iff_myhillCongruence] at hmx
      have hspec := hmx [] []
      change evalM (ofList [x]) = x ↔ evalM (ofList [y]) = x at hspec
      have hx : evalM (ofList [x]) = x := by simp [evalM]
      have hy : evalM (ofList [y]) = x := hspec.mp hx
      simpa [evalM] using hy.symm
    · intro hMV A _ φ S
      exact ⟨M, _, _, hMV, φ, S, rfl⟩
  right_inv 𝒱 := by
    apply LanguageVariety.ext
    funext A _
    apply BooleanSubalgebra.ext
    intro L
    constructor
    · rintro ⟨M, _, _, hM, φ, S, rfl⟩
      exact hM A φ S
    · intro hL
      let L' : Language A := L
      have hreg : L'.IsRegular := 𝒱.isRegular hL
      have _ : Finite (Language.SyntacticMonoid L') :=
        (Language.IsRegular.iff_finite_syntacticMonoid L').mp hreg
      refine ⟨Language.SyntacticMonoid L', inferInstance, inferInstance,
        syntacticMonoid_mem_languagesToMonoids 𝒱 (L := L') hL,
        Language.homSyntacticMonoid L',
        (Language.homSyntacticMonoid L' ∘ ofList) '' L, ?_⟩
      ext w
      constructor
      · rintro ⟨u, hu, heq⟩
        simp only [Function.comp_apply] at heq
        rw [Language.homSyntacticMonoid_iff_myhillCongruence] at heq
        have hspec := heq [] []
        simp only [List.nil_append, List.append_nil] at hspec
        exact hspec.mp hu
      · intro hw
        exact ⟨w, hw, rfl⟩

/-- Eilenberg left inverse: `languagesToMonoids (monoidsToLanguages V) = V`. -/
theorem languagesToMonoids_monoidsToLanguages (V : FiniteMonoidVariety) :
    languagesToMonoids (monoidsToLanguages V) = V :=
  eilenbergEquiv.left_inv V

/-- Eilenberg right inverse: `monoidsToLanguages (languagesToMonoids 𝒱) = 𝒱`. -/
theorem monoidsToLanguages_languagesToMonoids (𝒱 : LanguageVariety) :
    monoidsToLanguages (languagesToMonoids 𝒱) = 𝒱 :=
  eilenbergEquiv.right_inv 𝒱

/-- Commutativity of `monoidsToLanguages V` is equivalent to commutativity of `V`. -/
theorem isCommutative_monoidsToLanguages_iff (V : FiniteMonoidVariety) :
    (monoidsToLanguages V).IsCommutative ↔ V.IsCommutative := by
  constructor
  · intro hC M _ _ hMV x y
    have hL : (FreeMonoid.lift id ∘ ofList) ⁻¹' ({x * y} : Set M) ∈
        (monoidsToLanguages V).langs M := ⟨M, _, _, hMV, FreeMonoid.lift id, {x * y}, rfl⟩
    have hperm : ([x, y] : List M).Perm [y, x] := List.Perm.swap y x []
    have hmem : [x, y] ∈ (FreeMonoid.lift id ∘ ofList) ⁻¹' ({x * y} : Set M) := by
      simp
    have hmem' := (hC hL [x, y] [y, x] hperm).mp hmem
    simpa using hmem'.symm
  · intro hC A _ L hL u v huv
    obtain ⟨M, _, _, hMV, φ, S, rfl⟩ := hL
    have hφ : ∀ {w₁ w₂ : List A}, w₁.Perm w₂ → φ (ofList w₁) = φ (ofList w₂) := by
      intro w₁ w₂ hp
      induction hp with
      | nil => rfl
      | cons a _ ih =>
        change φ (of a * ofList _) = φ (of a * ofList _)
        rw [map_mul, map_mul, ih]
      | swap a b l =>
        change φ (of b * (of a * ofList l)) = φ (of a * (of b * ofList l))
        simp only [map_mul, ← mul_assoc, hC M hMV (φ (of b)) (φ (of a))]
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    simp only [mem_preimage, Function.comp_apply, hφ huv]

/-- In any finite monoid `M`, the powers `x ^ n!` are constant for `n ≥ Fintype.card M` and
equal an idempotent of `M`. -/
theorem pow_factorial_const_of_finite {M : Type} [Monoid M] [Fintype M] (x : M) :
    (∀ n ≥ Fintype.card M, x ^ n.factorial = x ^ (Fintype.card M).factorial) ∧
    x ^ (Fintype.card M).factorial * x ^ (Fintype.card M).factorial =
      x ^ (Fintype.card M).factorial := by
  let f : Fin (Fintype.card M + 1) → M := fun i ↦ x ^ (i.1 + 1)
  have hnotinj : ¬ Function.Injective f := fun hinj ↦ by
    have := Fintype.card_le_of_injective f hinj
    simp at this
  rw [Function.not_injective_iff] at hnotinj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
  wlog hlt : i.1 < j.1 generalizing i j
  · exact this j i hij_eq.symm hij_ne.symm
      (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hij_ne).symm)
  set a := i.1 + 1
  set p := j.1 - i.1
  have hp_pos : 0 < p := Nat.sub_pos_of_lt hlt
  have hp_le : p ≤ Fintype.card M := by omega
  have ha_le : a ≤ Fintype.card M := by omega
  have hstep : x ^ (a + p) = x ^ a := by
    have : a + p = j.1 + 1 := by omega
    rw [this]
    exact hij_eq.symm
  have hmul_p : ∀ k : ℕ, ∀ m ≥ a, x ^ (m + k * p) = x ^ m := by
    intro k
    induction k with
    | zero => intro m _; simp
    | succ k ih =>
      intro m hm
      have h1 : m + (k + 1) * p = (m - a) + (a + p) + k * p := by
        rw [Nat.succ_mul]
        omega
      have h2 : m = (m - a) + a := by omega
      rw [h1, pow_add, pow_add, hstep, ← pow_add, ← h2, ← pow_add]
      exact ih m hm
  have hdvd_le : ∀ n ≥ Fintype.card M, p ∣ n.factorial ∧ a ≤ n.factorial := by
    intro n hn
    exact ⟨Nat.dvd_factorial hp_pos (hp_le.trans hn),
      ha_le.trans (hn.trans (Nat.self_le_factorial n))⟩
  have hconst : ∀ n ≥ Fintype.card M, x ^ n.factorial = x ^ (Fintype.card M).factorial := by
    intro n hn
    obtain ⟨⟨q₁, hq₁⟩, _⟩ := hdvd_le n hn
    obtain ⟨⟨q₂, hq₂⟩, ha₂⟩ := hdvd_le (Fintype.card M) le_rfl
    have hle : (Fintype.card M).factorial ≤ n.factorial := Nat.factorial_le hn
    have hsum : n.factorial = (Fintype.card M).factorial + (q₁ - q₂) * p := by
      have hmul : (q₁ - q₂) * p = q₁ * p - q₂ * p := Nat.sub_mul q₁ q₂ p
      have hq1' : n.factorial = q₁ * p := by rw [hq₁, Nat.mul_comm]
      have hq2' : (Fintype.card M).factorial = q₂ * p := by rw [hq₂, Nat.mul_comm]
      omega
    rw [hsum]
    exact hmul_p (q₁ - q₂) _ ha₂
  refine ⟨hconst, ?_⟩
  obtain ⟨⟨q, hq⟩, ha₂⟩ := hdvd_le (Fintype.card M) le_rfl
  rw [← pow_add]
  have hsum : (Fintype.card M).factorial + (Fintype.card M).factorial =
      (Fintype.card M).factorial + q * p := by
    have : q * p = p * q := Nat.mul_comm q p
    omega
  rw [hsum]
  exact hmul_p q _ ha₂

end Varieties

section ConcreteVarieties

/-- The trivial variety of finite monoids (only subsingleton monoids). -/
def varTriv : FiniteMonoidVariety where
  mem M _ _ := Subsingleton M
  of_injective f hf _ := Function.Injective.subsingleton hf
  of_surjective f hf _ := Function.Surjective.subsingleton hf
  pi M _ _ h := by
    have _ : ∀ i, Subsingleton (M i) := h
    infer_instance

/-- The variety `Ab₂` of finite elementary abelian 2-groups (`xy = yx` and `x² = 1`). -/
def varAb2 : FiniteMonoidVariety where
  mem M _ _ := (∀ x y : M, x * y = y * x) ∧ (∀ x : M, x ^ 2 = 1)
  of_injective f hf h :=
    ⟨fun x y ↦ hf (by rw [map_mul, map_mul, h.1]),
      fun x ↦ hf (by rw [map_pow, map_one, h.2])⟩
  of_surjective f hf h :=
    ⟨fun x y ↦ by
        obtain ⟨a, rfl⟩ := hf x
        obtain ⟨b, rfl⟩ := hf y
        rw [← map_mul, ← map_mul, h.1],
      fun x ↦ by
        obtain ⟨a, rfl⟩ := hf x
        rw [← map_pow, h.2, map_one]⟩
  pi _ _ _ h :=
    ⟨fun x y ↦ funext fun i ↦ (h i).1 (x i) (y i),
      fun x ↦ funext fun i ↦ (h i).2 (x i)⟩

/-- The variety `J₁` of finite idempotent commutative monoids (`xy = yx` and `x² = x`). -/
def varJ1 : FiniteMonoidVariety where
  mem M _ _ := (∀ x y : M, x * y = y * x) ∧ (∀ x : M, x ^ 2 = x)
  of_injective f hf h :=
    ⟨fun x y ↦ hf (by rw [map_mul, map_mul, h.1]),
      fun x ↦ hf (by rw [map_pow, h.2])⟩
  of_surjective f hf h :=
    ⟨fun x y ↦ by
        obtain ⟨a, rfl⟩ := hf x
        obtain ⟨b, rfl⟩ := hf y
        rw [← map_mul, ← map_mul, h.1],
      fun x ↦ by
        obtain ⟨a, rfl⟩ := hf x
        rw [← map_pow, h.2]⟩
  pi _ _ _ h :=
    ⟨fun x y ↦ funext fun i ↦ (h i).1 (x i) (y i),
      fun x ↦ funext fun i ↦ (h i).2 (x i)⟩

/-- The variety `GCom` of finite abelian groups (`xy = yx` and every element has an inverse). -/
def varGCom : FiniteMonoidVariety where
  mem M _ _ := (∀ x y : M, x * y = y * x) ∧ (∀ x : M, ∃ y : M, x * y = 1)
  of_injective := fun {M N} _ _ _ _ f hf h ↦
    ⟨fun x y ↦ hf (by rw [map_mul, map_mul, h.1]),
      fun x ↦ by
        classical
        have _ : Fintype N := Fintype.ofFinite N
        obtain ⟨_, hpow⟩ := pow_factorial_const_of_finite x
        obtain ⟨y, hy⟩ := h.2 (f x)
        have h1 : (f x) ^ (Fintype.card N).factorial = 1 := by
          have hxy : (f x) ^ (Fintype.card N).factorial * y ^ (Fintype.card N).factorial = 1 := by
            clear hpow
            induction (Fintype.card N).factorial with
            | zero => simp
            | succ k ih =>
              rw [pow_succ, pow_succ]
              calc
                (f x) ^ k * f x * (y ^ k * y) = ((f x) ^ k * y ^ k) * (f x * y) := by
                  simp only [mul_assoc]
                  congr 1
                  rw [← mul_assoc (f x), h.1 (f x) (y ^ k), mul_assoc]
                _ = 1 * 1 := by rw [ih, hy]
                _ = 1 := one_mul 1
          calc
            (f x) ^ (Fintype.card N).factorial
                = (f x) ^ (Fintype.card N).factorial * 1 := (mul_one _).symm
            _ = (f x) ^ (Fintype.card N).factorial *
                  ((f x) ^ (Fintype.card N).factorial * y ^ (Fintype.card N).factorial) := by
                rw [hxy]
            _ = ((f x) ^ (Fintype.card N).factorial * (f x) ^ (Fintype.card N).factorial) *
                  y ^ (Fintype.card N).factorial := (mul_assoc _ _ _).symm
            _ = (f x) ^ (Fintype.card N).factorial * y ^ (Fintype.card N).factorial := by
                rw [← map_pow, ← map_mul, hpow, map_pow]
            _ = 1 := hxy
        have hx1 : x ^ (Fintype.card N).factorial = 1 := hf (by rw [map_pow, map_one, h1])
        have hpos : 0 < (Fintype.card N).factorial := Nat.factorial_pos _
        refine ⟨x ^ ((Fintype.card N).factorial - 1), ?_⟩
        rw [← pow_succ', Nat.sub_add_cancel hpos, hx1]⟩
  of_surjective f hf h :=
    ⟨fun x y ↦ by
        obtain ⟨a, rfl⟩ := hf x
        obtain ⟨b, rfl⟩ := hf y
        rw [← map_mul, ← map_mul, h.1],
      fun x ↦ by
        obtain ⟨a, rfl⟩ := hf x
        obtain ⟨b, hb⟩ := h.2 a
        exact ⟨f b, by rw [← map_mul, hb, map_one]⟩⟩
  pi _ _ _ h :=
    ⟨fun x y ↦ funext fun i ↦ (h i).1 (x i) (y i),
      fun x ↦ ⟨fun i ↦ Classical.choose ((h i).2 (x i)),
        funext fun i ↦ Classical.choose_spec ((h i).2 (x i))⟩⟩

/-- The variety `Com` of all finite commutative monoids (`xy = yx`). -/
def varCom : FiniteMonoidVariety where
  mem M _ _ := ∀ x y : M, x * y = y * x
  of_injective f hf h x y := hf (by rw [map_mul, map_mul, h])
  of_surjective f hf h x y := by
    obtain ⟨a, rfl⟩ := hf x
    obtain ⟨b, rfl⟩ := hf y
    rw [← map_mul, ← map_mul, h]
  pi _ _ _ h x y := funext fun i ↦ h i (x i) (y i)

/-- The variety `J₁ ∨ GCom` of finite commutative regular monoids (`xy = yx` and `∃ k ≥ 1,
x^{k+1} = x`). -/
def varJ1JoinGCom : FiniteMonoidVariety where
  mem M _ _ := (∀ x y : M, x * y = y * x) ∧ (∀ x : M, ∃ k : ℕ, 0 < k ∧ x ^ (k + 1) = x)
  of_injective f hf h :=
    ⟨fun x y ↦ hf (by rw [map_mul, map_mul, h.1]),
      fun x ↦ by
        obtain ⟨k, hk, hxk⟩ := h.2 (f x)
        exact ⟨k, hk, hf (by rw [map_pow, hxk])⟩⟩
  of_surjective f hf h :=
    ⟨fun x y ↦ by
        obtain ⟨a, rfl⟩ := hf x
        obtain ⟨b, rfl⟩ := hf y
        rw [← map_mul, ← map_mul, h.1],
      fun x ↦ by
        obtain ⟨a, rfl⟩ := hf x
        obtain ⟨k, hk, hak⟩ := h.2 a
        exact ⟨k, hk, by rw [← map_pow, hak]⟩⟩
  pi := fun {ι} _ M _ _ h ↦
    ⟨fun x y ↦ funext fun i ↦ (h i).1 (x i) (y i),
      fun x ↦ by
        choose k hk hxk using fun i ↦ (h i).2 (x i)
        let K : ℕ := ∏ i : ι, k i
        have hKpos : 0 < K := Finset.prod_pos fun i _ ↦ hk i
        refine ⟨K, hKpos, funext fun i ↦ ?_⟩
        have hdvd : k i ∣ K := Finset.dvd_prod_of_mem k (Finset.mem_univ i)
        obtain ⟨q, hq⟩ := hdvd
        have hstep : ∀ r : ℕ, (x i) ^ (r * k i + 1) = x i := by
          intro r
          induction r with
          | zero => simp
          | succ r ih =>
            have : (r + 1) * k i + 1 = (r * k i + 1) + k i := by ring
            rw [this, pow_add, ih, ← pow_succ', hxk i]
        change (x i) ^ (K + 1) = x i
        rw [hq, Nat.mul_comm]
        exact hstep q⟩

/-- `varJ1` is commutative. -/
theorem varJ1_isCommutative : varJ1.IsCommutative := fun _ _ _ h ↦ h.1

/-- `varGCom` is commutative. -/
theorem varGCom_isCommutative : varGCom.IsCommutative := fun _ _ _ h ↦ h.1

/-- `varJ1JoinGCom` is commutative. -/
theorem varJ1JoinGCom_isCommutative : varJ1JoinGCom.IsCommutative := fun _ _ _ h ↦ h.1

/-- `varCom` is commutative. -/
theorem varCom_isCommutative : varCom.IsCommutative := fun _ _ _ h ↦ h

/-- `varAb2` is commutative. -/
theorem varAb2_isCommutative : varAb2.IsCommutative := fun _ _ _ h ↦ h.1

/-- `varTriv` is commutative. -/
theorem varTriv_isCommutative : varTriv.IsCommutative := fun _ _ _ h x y ↦ h.elim (x * y) (y * x)

/-- `varJ1` has a non-involution (`Bool` under `&&` has `false ^ 2 = false ≠ true`). -/
theorem varJ1_hasNonInvolution : varJ1.HasNonInvolution := by
  let _ : Monoid Bool :=
    { one := true
      mul := and
      mul_assoc := Bool.and_assoc
      one_mul := Bool.true_and
      mul_one := Bool.and_true }
  refine ⟨Bool, ‹Monoid Bool›, inferInstance, ⟨?_, ?_⟩, false, ?_⟩
  · intro x y; exact Bool.and_comm x y
  · intro x; cases x <;> rfl
  · decide

/-- `varGCom` has a non-involution (`Multiplicative (ZMod 3)` has `1 ^ 2 = 2 ≠ 0`). -/
theorem varGCom_hasNonInvolution : varGCom.HasNonInvolution := by
  have _ : Finite (Multiplicative (ZMod 3)) :=
    Finite.of_equiv (ZMod 3) Multiplicative.ofAdd
  refine ⟨Multiplicative (ZMod 3), inferInstance, inferInstance,
    ⟨fun x y ↦ mul_comm x y, fun x ↦ ⟨x⁻¹, mul_inv_cancel x⟩⟩,
    Multiplicative.ofAdd (1 : ZMod 3), ?_⟩
  decide

/-- `varJ1JoinGCom` has a non-involution. -/
theorem varJ1JoinGCom_hasNonInvolution : varJ1JoinGCom.HasNonInvolution := by
  obtain ⟨M, _, _, hM, x, hx⟩ := varJ1_hasNonInvolution
  exact ⟨M, inferInstance, inferInstance, ⟨hM.1, fun y ↦ ⟨1, one_pos, hM.2 y⟩⟩, x, hx⟩

/-- `varCom` has a non-involution. -/
theorem varCom_hasNonInvolution : varCom.HasNonInvolution := by
  obtain ⟨M, _, _, hM, x, hx⟩ := varJ1_hasNonInvolution
  exact ⟨M, inferInstance, inferInstance, hM.1, x, hx⟩

/-- Membership characterization for `varTriv`. -/
theorem mem_varTriv_iff {M : Type} [Monoid M] [Finite M] :
    varTriv.mem M ↔ Subsingleton M :=
  Iff.rfl

/-- Membership characterization for `varAb2`. -/
theorem mem_varAb2_iff {M : Type} [Monoid M] [Finite M] :
    varAb2.mem M ↔ (∀ x y : M, x * y = y * x) ∧ (∀ x : M, x ^ 2 = 1) :=
  Iff.rfl

/-- Membership characterization for `varJ1`. -/
theorem mem_varJ1_iff {M : Type} [Monoid M] [Finite M] :
    varJ1.mem M ↔ (∀ x y : M, x * y = y * x) ∧ (∀ x : M, x ^ 2 = x) :=
  Iff.rfl

/-- Membership characterization for `varGCom`. -/
theorem mem_varGCom_iff {M : Type} [Monoid M] [Finite M] :
    varGCom.mem M ↔ (∀ x y : M, x * y = y * x) ∧ (∀ x : M, ∃ y : M, x * y = 1) :=
  Iff.rfl

/-- Membership characterization for `varCom`. -/
theorem mem_varCom_iff {M : Type} [Monoid M] [Finite M] :
    varCom.mem M ↔ ∀ x y : M, x * y = y * x :=
  Iff.rfl

/-- Membership characterization for `varJ1JoinGCom`. -/
theorem mem_varJ1JoinGCom_iff {M : Type} [Monoid M] [Finite M] :
    varJ1JoinGCom.mem M ↔
      (∀ x y : M, x * y = y * x) ∧ (∀ x : M, ∃ k : ℕ, 0 < k ∧ x ^ (k + 1) = x) :=
  Iff.rfl

end ConcreteVarieties

end CslibFrontier.Computability.Languages
