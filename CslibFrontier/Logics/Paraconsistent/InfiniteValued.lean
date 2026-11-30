/-
Copyright (c) 2026 CslibFrontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CslibFrontier Contributors
-/

module

public import CslibFrontier.Logics.Paraconsistent.TruthValue
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.ProdSigma
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Paraconsistent infinite-valued and finite-valued propositional logics

This module formalizes the syntax, semantics, finite-domain reduction, decidability, and
pigeonhole separation hierarchy for the family of paraconsistent many-valued propositional logics
over `TruthValue ι`.

When `ι` is empty, `TruthValue ι` collapses to `Bool` and the logic validates classical explosion;
whenever `ι` is nonempty, the logic is paraconsistent. Every formula `φ` over finitely many
propositional atoms reduces to the finite-valued logic with `|φ.atoms|` indeterminate values,
which simultaneously implies that all infinite indeterminate domains define the exact same set of
valid formulas and that validity in the infinite-valued logic is decidable. Conversely, a family
of pigeonhole formulas separates every finite-valued logic from every strictly larger finite-valued
logic and from the infinite-valued logic.

## Main definitions

* `CslibFrontier.Logics.Paraconsistent.Formula`: propositional formulas over an arbitrary atom
  type `α`, with primitive connectives `atom`, `top`, `neg`, `conj`, `eqv`, `iff`.
* `CslibFrontier.Logics.Paraconsistent.Formula.eval`: truth-value semantics in `TruthValue ι`.
* `CslibFrontier.Logics.Paraconsistent.Formula.Valid`, `ValidIn`: validity over `TruthValue ι`
  and over a restricted subdomain `TruthValue.domain U`.
* `CslibFrontier.Logics.Paraconsistent.Formula.pigeonholeFormula`: pigeonhole separation formula
  on a list of propositional atoms.

## Main results

* `Formula.eval_congr`: coincidence lemma (evaluation depends only on `φ.atoms`).
* `Formula.eval_map_of_injective`, `Formula.Valid.of_injective`, `Formula.valid_iff_of_equiv`:
  functoriality along injections, contravariant monotonicity, and bijection invariance of validity.
* `Formula.valid_empty_imp_explosion`, `Formula.not_valid_imp_explosion_of_nonempty`: classical
  explosion for empty `ι` and paraconsistency for every nonempty `ι`.
* `Formula.valid_of_embedding_atoms`, `Formula.valid_nat_iff_fin`,
  `Formula.valid_iff_of_infinite`: finite-domain reduction and uniformity of infinite domains.
* `Formula.decidableValid_of_fintype`, `Formula.decidableValid_of_infinite`: decidability of
  validity for both finite and infinite indeterminate domains.
* `Formula.valid_pigeonholeFormula_iff_card_lt`, `Formula.valid_fin_eq_iff`,
  `Formula.valid_ne_valid_of_infinite_finite`, `Formula.valid_ne_validIn_of_finite`:
  strict hierarchy of finite-valued logics and separation from the infinite-valued logic.
-/

@[expose] public section

universe u v w

namespace CslibFrontier.Logics.Paraconsistent

/-- Propositional formulas of the paraconsistent many-valued logic over atom type `α`. -/
inductive Formula (α : Type u) : Type u where
  /-- A propositional atom. -/
  | atom : α → Formula α
  /-- Verum (`⊤`). -/
  | top : Formula α
  /-- Paraconsistent negation (`¬`). -/
  | neg : Formula α → Formula α
  /-- General conjunction (`∧`). -/
  | conj : Formula α → Formula α → Formula α
  /-- Determinate equality (`⇔`). -/
  | eqv : Formula α → Formula α → Formula α
  /-- General biconditional (`↔`). -/
  | iff : Formula α → Formula α → Formula α
  deriving DecidableEq, Repr

namespace Formula

variable {α : Type u} {ι : Type v} {κ : Type w}

/-! ### Derived connectives -/

/-- Falsum `⊥ ≡ ¬ ⊤`. -/
def bot : Formula α := neg top

/-- General disjunction `p ∨ q ≡ ¬ (¬ p ∧ ¬ q)`. -/
def disj (p q : Formula α) : Formula α := neg (conj (neg p) (neg q))

/-- Purely determinate implication `p ⇒ q ≡ p ⇔ (p ∧ q)`. -/
def imp (p q : Formula α) : Formula α := eqv p (conj p q)

/-- General implication `p → q ≡ p ↔ (p ∧ q)`. -/
def gimp (p q : Formula α) : Formula α := iff p (conj p q)

/-- Determinate truth operator `□ p ≡ p ⇔ ⊤`. -/
def box (p : Formula α) : Formula α := eqv p top

/-- Purely determinate negation `□ (¬ p)`. -/
def cneg (p : Formula α) : Formula α := box (neg p)

/-- Purely determinate conjunction `□ (p ∧ q)`. -/
def cconj (p q : Formula α) : Formula α := box (conj p q)

/-- Purely determinate disjunction `□ (p ∨ q)`. -/
def cdisj (p q : Formula α) : Formula α := box (disj p q)

/-- Determinacy operator `(□ p) ⩖ (p ⇔ ⊥)`. -/
def detOp (p : Formula α) : Formula α := cdisj (box p) (eqv p bot)

/-- Indeterminacy operator `¬ (detOp p)`. -/
def indetOp (p : Formula α) : Formula α := neg (detOp p)

/-- Finite set of propositional atoms occurring in a formula. -/
def atoms [DecidableEq α] : Formula α → Finset α
  | atom x => {x}
  | top => ∅
  | neg p => p.atoms
  | conj p q => p.atoms ∪ q.atoms
  | eqv p q => p.atoms ∪ q.atoms
  | iff p q => p.atoms ∪ q.atoms

/-! ### Semantics and validity -/

/-- Evaluate a formula in `TruthValue ι` under a valuation `v : α → TruthValue ι`. -/
def eval [DecidableEq ι] (v : α → TruthValue ι) : Formula α → TruthValue ι
  | atom x => v x
  | top => .det true
  | neg p => TruthValue.neg (p.eval v)
  | conj p q => TruthValue.conj (p.eval v) (q.eval v)
  | eqv p q => TruthValue.eqv (p.eval v) (q.eval v)
  | iff p q => TruthValue.iff (p.eval v) (q.eval v)

/-- A formula is valid over indeterminate domain `ι` if it evaluates to `det true` under every
valuation into `TruthValue ι`. -/
def Valid (ι : Type v) [DecidableEq ι] (φ : Formula α) : Prop :=
  ∀ v : α → TruthValue ι, φ.eval v = .det true

/-- A formula is valid in the restricted subdomain `TruthValue.domain U` if it evaluates to
`det true` under every valuation whose range lies in `TruthValue.domain U`. -/
def ValidIn [DecidableEq ι] (U : Set ι) (φ : Formula α) : Prop :=
  ∀ v : α → TruthValue ι, Set.range v ⊆ TruthValue.domain U → φ.eval v = .det true

section Semantics

variable [DecidableEq ι]

@[simp] theorem eval_atom (v : α → TruthValue ι) (x : α) : (atom x).eval v = v x := rfl
@[simp] theorem eval_top (v : α → TruthValue ι) : (top : Formula α).eval v = .det true := rfl
@[simp] theorem eval_bot (v : α → TruthValue ι) : (bot : Formula α).eval v = .det false := rfl

@[simp] theorem eval_disj (v : α → TruthValue ι) (p q : Formula α) :
    (disj p q).eval v = TruthValue.disj (p.eval v) (q.eval v) := rfl

theorem eval_box (v : α → TruthValue ι) (p : Formula α) :
    (box p).eval v = .det (decide (p.eval v = .det true)) := rfl

theorem eval_cconj (v : α → TruthValue ι) (p q : Formula α) :
    (cconj p q).eval v = .det (decide (p.eval v = .det true ∧ q.eval v = .det true)) := by
  simp only [cconj, eval_box, eval, TruthValue.conj_eq_true_iff]

theorem eval_cdisj_of_isDet (v : α → TruthValue ι) (p q : Formula α)
    (hp : (p.eval v).isDet = true) (hq : (q.eval v).isDet = true) :
    (cdisj p q).eval v = .det (decide (p.eval v = .det true ∨ q.eval v = .det true)) := by
  obtain ⟨bp, hbp⟩ := TruthValue.isDet_eq_true_iff.mp hp
  obtain ⟨bq, hbq⟩ := TruthValue.isDet_eq_true_iff.mp hq
  cases bp <;> cases bq <;> simp [cdisj, eval_box, hbp, hbq]

theorem eval_detOp (v : α → TruthValue ι) (p : Formula α) :
    (detOp p).eval v = .det (p.eval v).isDet := by
  have h1 : ((box p).eval v).isDet = true := rfl
  have h2 : ((eqv p bot).eval v).isDet = true := rfl
  rw [detOp, eval_cdisj_of_isDet v (box p) (eqv p bot) h1 h2]
  cases hp : p.eval v with
  | det b => cases b <;> simp [box, eval, TruthValue.eqv, hp]
  | indet x => simp [box, eval, TruthValue.eqv, hp]

theorem eval_indetOp (v : α → TruthValue ι) (p : Formula α) :
    (indetOp p).eval v = .det (p.eval v).isIndet := by
  simp [indetOp, eval, eval_detOp, TruthValue.isIndet]

theorem eval_imp_false_of (v : α → TruthValue ι) {p q : Formula α}
    (hp : p.eval v = .det true) (hq : q.eval v = .det false) :
    (imp p q).eval v = .det false := by
  simp [imp, eval, TruthValue.eqv, hp, hq]

theorem eval_imp_true_of_isDet (v : α → TruthValue ι) {p q : Formula α}
    (hp : (p.eval v).isDet = true) (hq : (q.eval v).isDet = true)
    (h : p.eval v = .det true → q.eval v = .det true) :
    (imp p q).eval v = .det true := by
  obtain ⟨bp, hbp⟩ := TruthValue.isDet_eq_true_iff.mp hp
  obtain ⟨bq, hbq⟩ := TruthValue.isDet_eq_true_iff.mp hq
  cases bp
  · cases bq <;> simp [imp, eval, TruthValue.eqv, hbp, hbq]
  · have hqtrue := h hbp
    simp [imp, eval, TruthValue.eqv, hbp, hqtrue]

/-- Coincidence lemma: valuations agreeing on `φ.atoms` evaluate `φ` to the same truth value. -/
theorem eval_congr [DecidableEq α] {v₁ v₂ : α → TruthValue ι} (φ : Formula α)
    (h : ∀ a ∈ φ.atoms, v₁ a = v₂ a) : φ.eval v₁ = φ.eval v₂ := by
  induction φ with
  | atom x => exact h x (by simp [atoms])
  | top => rfl
  | neg p ih => simp only [eval, ih h]
  | conj p q ihp ihq =>
    simp only [eval, ihp (fun a ha => h a (Finset.mem_union_left _ ha)),
      ihq (fun a ha => h a (Finset.mem_union_right _ ha))]
  | eqv p q ihp ihq =>
    simp only [eval, ihp (fun a ha => h a (Finset.mem_union_left _ ha)),
      ihq (fun a ha => h a (Finset.mem_union_right _ ha))]
  | iff p q ihp ihq =>
    simp only [eval, ihp (fun a ha => h a (Finset.mem_union_left _ ha)),
      ihq (fun a ha => h a (Finset.mem_union_right _ ha))]

/-- Evaluation preserves membership in a restricted subdomain `TruthValue.domain U`. -/
theorem eval_mem_domain (U : Set ι) {v : α → TruthValue ι}
    (hv : Set.range v ⊆ TruthValue.domain U) (φ : Formula α) :
    φ.eval v ∈ TruthValue.domain U := by
  induction φ with
  | atom x => exact hv ⟨x, rfl⟩
  | top => exact TruthValue.det_mem_domain U true
  | neg p ih => exact TruthValue.neg_mem_domain ih
  | conj p q ihp ihq => exact TruthValue.conj_mem_domain ihp ihq
  | eqv p q _ _ => exact TruthValue.eqv_mem_domain _ _
  | iff p q ihp ihq => exact TruthValue.iff_mem_domain ihp ihq

/-- Injective maps between indeterminate index types commute with formula evaluation. -/
theorem eval_map_of_injective [DecidableEq κ] {f : ι → κ} (hf : Function.Injective f)
    (v : α → TruthValue ι) (φ : Formula α) :
    φ.eval (TruthValue.map f ∘ v) = TruthValue.map f (φ.eval v) := by
  induction φ with
  | atom x => rfl
  | top => rfl
  | neg p ih => simp only [eval, ih, TruthValue.map_neg]
  | conj p q ihp ihq => simp only [eval, ihp, ihq, TruthValue.map_conj_of_injective hf]
  | eqv p q ihp ihq => simp only [eval, ihp, ihq, TruthValue.map_eqv_of_injective hf]
  | iff p q ihp ihq => simp only [eval, ihp, ihq, TruthValue.map_iff_of_injective hf]

/-- Validity is contravariant along injections between indeterminate index types. -/
theorem Valid.of_injective [DecidableEq κ] {f : ι → κ} (hf : Function.Injective f)
    {φ : Formula α} (hv : Valid κ φ) : Valid ι φ := by
  intro v
  have h := hv (TruthValue.map f ∘ v)
  rw [eval_map_of_injective hf v φ, TruthValue.map_eq_det_iff] at h
  exact h

/-- Equivalent indeterminate index types validate the exact same formulas. -/
theorem valid_iff_of_equiv [DecidableEq κ] (e : ι ≃ κ) (φ : Formula α) :
    Valid ι φ ↔ Valid κ φ :=
  ⟨Valid.of_injective e.symm.injective, Valid.of_injective e.injective⟩

/-- Restricted-domain validity on `U : Set ι` coincides with validity over the subtype `U`. -/
theorem validIn_iff_valid_subtype (U : Set ι) (φ : Formula α) :
    ValidIn U φ ↔ Valid U φ := by
  constructor
  · intro hv w
    have hrange : Set.range (TruthValue.map Subtype.val ∘ w) ⊆ TruthValue.domain U := by
      rintro _ ⟨a, rfl⟩
      exact (TruthValue.mem_domain_iff_exists_map U _).mpr ⟨w a, rfl⟩
    have h := hv (TruthValue.map Subtype.val ∘ w) hrange
    rw [eval_map_of_injective Subtype.val_injective w φ, TruthValue.map_eq_det_iff] at h
    exact h
  · intro hv v hrange
    let w : α → TruthValue U := fun a =>
      match h : v a with
      | .det b => .det b
      | .indet x =>
        .indet ⟨x, (TruthValue.indet_mem_domain_iff U x).mp (h ▸ hrange ⟨a, rfl⟩)⟩
    have hcomp : TruthValue.map Subtype.val ∘ w = v := by
      funext a
      dsimp only [Function.comp_apply, w]
      split
      · next b hb => exact hb.symm
      · next x hx => exact hx.symm
    rw [← hcomp, eval_map_of_injective Subtype.val_injective w φ, hv w]
    rfl

/-- Validity over `ι` implies validity in every restricted subdomain `U : Set ι`. -/
theorem Valid.validIn (U : Set ι) {φ : Formula α} (hv : Valid ι φ) : ValidIn U φ :=
  (validIn_iff_valid_subtype U φ).mpr (hv.of_injective Subtype.val_injective)

end Semantics

/-! ### Classicality vs. paraconsistency -/

theorem valid_top [DecidableEq ι] : Valid ι (top : Formula α) :=
  fun _ => rfl

theorem not_valid_atom [DecidableEq ι] (a : α) : ¬ Valid ι (atom a) := by
  intro hv
  have h := hv (fun _ => .det false)
  cases h

/-- When `ι` is empty, the logic collapses to classical propositional logic and validates
explosion for determinate implication. -/
theorem valid_empty_imp_explosion [DecidableEq ι] [IsEmpty ι] (a b : α) :
    Valid ι (imp (conj (atom a) (neg (atom a))) (atom b)) := by
  intro v
  cases ha : v a with
  | indet x => exact isEmptyElim x
  | det ba =>
    cases hb : v b with
    | indet y => exact isEmptyElim y
    | det bb => cases ba <;> cases bb <;> simp [imp, eval, TruthValue.eqv, ha, hb]

/-- When `ι` is empty, the logic validates explosion for general implication. -/
theorem valid_empty_gimp_explosion [DecidableEq ι] [IsEmpty ι] (a b : α) :
    Valid ι (gimp (conj (atom a) (neg (atom a))) (atom b)) := by
  intro v
  cases ha : v a with
  | indet x => exact isEmptyElim x
  | det ba =>
    cases hb : v b with
    | indet y => exact isEmptyElim y
    | det bb => cases ba <;> cases bb <;> simp [gimp, eval, ha, hb]

/-- Whenever `ι` is nonempty, determinate implication is paraconsistent: `(a ∧ ¬a) ⇒ b` fails for
distinct atoms `a ≠ b`. -/
theorem not_valid_imp_explosion_of_nonempty [DecidableEq ι] [Nonempty ι]
    {a b : α} (hab : a ≠ b) :
    ¬ Valid ι (imp (conj (atom a) (neg (atom a))) (atom b)) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty ι›
  intro hv
  have h := hv (fun c => if c = a then .indet x₀ else .det false)
  simp [imp, eval, TruthValue.eqv, hab.symm] at h

/-- Whenever `ι` is nonempty, general implication is paraconsistent: `(a ∧ ¬a) → b` fails for
distinct atoms `a ≠ b`. -/
theorem not_valid_gimp_explosion_of_nonempty [DecidableEq ι] [Nonempty ι]
    {a b : α} (hab : a ≠ b) :
    ¬ Valid ι (gimp (conj (atom a) (neg (atom a))) (atom b)) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty ι›
  intro hv
  have h := hv (fun c => if c = a then .indet x₀ else .det false)
  simp [gimp, eval, TruthValue.iff, hab.symm] at h

/-! ### Small-domain reduction and decidability -/

/-- Small-domain reduction: if `κ` admits an injection from `Fin φ.atoms.card`, then validity of
`φ` over `κ` implies validity of `φ` over any indeterminate domain `ι`. -/
theorem valid_of_embedding_atoms [DecidableEq α] [DecidableEq ι] [DecidableEq κ]
    (φ : Formula α) (e : Fin φ.atoms.card ↪ κ) (hv : Valid κ φ) : Valid ι φ := by
  intro v
  let usedAtom : α → Finset ι := fun a =>
    match v a with
    | .det _ => ∅
    | .indet x => {x}
  let used : Finset ι := φ.atoms.biUnion usedAtom
  have hcard : used.card ≤ φ.atoms.card := by
    calc used.card ≤ ∑ a ∈ φ.atoms, (usedAtom a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ φ.atoms, 1 := by
        refine Finset.sum_le_sum fun a _ => ?_
        dsimp only [usedAtom]
        split <;> simp
      _ = φ.atoms.card := by simp
  let eUsed : used ≃ Fin used.card := used.equivFin
  let h : used → κ := fun x => e ⟨(eUsed x).1, lt_of_lt_of_le (eUsed x).2 hcard⟩
  have hh_inj : Function.Injective h := by
    intro x y hxy
    have hfin : (⟨(eUsed x).1, lt_of_lt_of_le (eUsed x).2 hcard⟩ : Fin φ.atoms.card) =
        ⟨(eUsed y).1, lt_of_lt_of_le (eUsed y).2 hcard⟩ := e.injective hxy
    exact eUsed.injective (Fin.ext (Fin.mk.inj hfin))
  let vUsed : α → TruthValue used := fun a =>
    if ha : a ∈ φ.atoms then
      match hval : v a with
      | .det b => .det b
      | .indet x => .indet ⟨x, Finset.mem_biUnion.mpr ⟨a, ha, by simp [usedAtom, hval]⟩⟩
    else .det true
  have hagree : φ.eval (TruthValue.map Subtype.val ∘ vUsed) = φ.eval v := by
    refine eval_congr φ fun a ha => ?_
    simp only [Function.comp_apply, vUsed, ha, ↓reduceDIte]
    split
    · next b hb => exact hb.symm
    · next x hx => exact hx.symm
  have heval_k := hv (TruthValue.map h ∘ vUsed)
  rw [eval_map_of_injective hh_inj vUsed φ, TruthValue.map_eq_det_iff] at heval_k
  rw [← hagree, eval_map_of_injective Subtype.val_injective vUsed φ, heval_k]
  rfl

/-- If `κ` is finite with `φ.atoms.card ≤ Fintype.card κ` and embeds into `ι`, then validity of
`φ` over `ι` is equivalent to validity of `φ` over `κ`. -/
theorem valid_iff_of_card_le [DecidableEq α] [DecidableEq ι] [DecidableEq κ] [Fintype κ]
    (φ : Formula α) (hcard : φ.atoms.card ≤ Fintype.card κ) (e : κ ↪ ι) :
    Valid ι φ ↔ Valid κ φ := by
  refine ⟨Valid.of_injective e.injective, fun hv => ?_⟩
  let eFin : Fin φ.atoms.card ↪ κ :=
    ⟨fun k => (Fintype.equivFin κ).symm ⟨k.1, lt_of_lt_of_le k.2 hcard⟩, fun x y hxy => by
      have hfin : (⟨x.1, lt_of_lt_of_le x.2 hcard⟩ : Fin (Fintype.card κ)) =
          ⟨y.1, lt_of_lt_of_le y.2 hcard⟩ := (Fintype.equivFin κ).symm.injective hxy
      exact Fin.ext (Fin.mk.inj hfin)⟩
  exact valid_of_embedding_atoms φ eFin hv

/-- Finite-domain reduction for `ℕ`: a formula with at most `n` atoms is valid in the countably
infinite-valued logic iff it is valid in the `(n + 2)`-valued logic over `Fin n`. -/
theorem valid_nat_iff_fin [DecidableEq α] (φ : Formula α) {n : ℕ} (hn : φ.atoms.card ≤ n) :
    Valid ℕ φ ↔ Valid (Fin n) φ :=
  valid_iff_of_card_le φ (by simpa using hn) ⟨Fin.val, Fin.val_injective⟩

/-- All infinite indeterminate domains define the exact same set of valid formulas. -/
theorem valid_iff_of_infinite [DecidableEq ι] [DecidableEq κ]
    [Infinite ι] [Infinite κ] (φ : Formula α) :
    Valid ι φ ↔ Valid κ φ := by
  classical
  constructor
  · intro hv
    let e : Fin φ.atoms.card ↪ ι :=
      ⟨fun k => Infinite.natEmbedding ι k.1, fun x y hxy =>
        Fin.ext ((Infinite.natEmbedding ι).injective hxy)⟩
    exact valid_of_embedding_atoms φ e hv
  · intro hv
    let e : Fin φ.atoms.card ↪ κ :=
      ⟨fun k => Infinite.natEmbedding κ k.1, fun x y hxy =>
        Fin.ext ((Infinite.natEmbedding κ).injective hxy)⟩
    exact valid_of_embedding_atoms φ e hv

/-- Reduction of validity over an infinite domain `ι` to a restricted subdomain `U : Set ι`
whenever `U` is infinite or finite of size at least `φ.atoms.card`. -/
theorem valid_iff_validIn [DecidableEq α] [DecidableEq ι] [Infinite ι]
    (U : Set ι) (φ : Formula α)
    (hU : U.Infinite ∨ ∃ hfin : U.Finite, φ.atoms.card ≤ hfin.toFinset.card) :
    Valid ι φ ↔ ValidIn U φ := by
  rw [validIn_iff_valid_subtype]
  rcases hU with hinf | ⟨hfin, hcard⟩
  · have : Infinite U := hinf.to_subtype
    exact valid_iff_of_infinite φ
  · have : Fintype U := hfin.fintype
    have hcard' : φ.atoms.card ≤ Fintype.card U := by
      rwa [Set.Finite.card_toFinset] at hcard
    exact valid_iff_of_card_le φ hcard' ⟨Subtype.val, Subtype.val_injective⟩

/-- Validity of `φ` is equivalent to universal evaluation over assignments restricted to
`φ.atoms`. -/
theorem valid_iff_forall_atoms [DecidableEq α] [DecidableEq ι] (φ : Formula α) :
    Valid ι φ ↔
      ∀ v : φ.atoms → TruthValue ι,
        φ.eval (fun a => if h : a ∈ φ.atoms then v ⟨a, h⟩ else .det true) = .det true := by
  constructor
  · intro hv v
    exact hv _
  · intro hv v
    have hcongr := eval_congr φ (v₁ := v)
      (v₂ := fun a => if h : a ∈ φ.atoms then v a else .det true)
      (fun a ha => by simp [ha])
    rw [hcongr]
    exact hv (fun x => v x.1)

/-- Validity over any finite indeterminate domain is decidable. -/
instance decidableValid_of_fintype [DecidableEq α] [DecidableEq ι] [Fintype ι]
    (φ : Formula α) : Decidable (Valid ι φ) :=
  decidable_of_iff' _ (valid_iff_forall_atoms φ)

/-- Validity over any infinite indeterminate domain (in particular `ℕ`) is decidable via
reduction to `Fin φ.atoms.card`. -/
noncomputable def decidableValid_of_infinite [DecidableEq α] [DecidableEq ι] [Infinite ι]
    (φ : Formula α) : Decidable (Valid ι φ) :=
  decidable_of_iff (Valid (Fin φ.atoms.card) φ)
    ((valid_iff_of_infinite (ι := ι) (κ := ℕ) φ).trans (valid_nat_iff_fin φ le_rfl)).symm

/-- Constructive decidability of validity over `ℕ`. -/
instance decidableValid_nat [DecidableEq α] (φ : Formula α) : Decidable (Valid ℕ φ) :=
  decidable_of_iff (Valid (Fin φ.atoms.card) φ) (valid_nat_iff_fin φ le_rfl).symm

/-! ### Pigeonhole separation and strict hierarchy -/

/-- Purely determinate conjunction over a list of formulas. -/
def listCConj : List (Formula α) → Formula α
  | [] => top
  | p :: ps => cconj p (listCConj ps)

/-- Purely determinate disjunction over a list of formulas. -/
def listCDisj : List (Formula α) → Formula α
  | [] => bot
  | p :: ps => cdisj p (listCDisj ps)

/-- Formula asserting that every formula in `ps` is indeterminate. -/
def listIndet (ps : List (Formula α)) : Formula α :=
  listCConj (ps.map indetOp)

/-- Off-diagonal Cartesian product of two lists. -/
def listOffDiagProd {β : Type*} [DecidableEq β] (l₁ l₂ : List β) : List (β × β) :=
  (l₁.product l₂).filter (fun xy => xy.1 ≠ xy.2)

/-- Formula asserting that two distinct formulas in `ps` take the same truth value. -/
def existsDistinctEqv [DecidableEq α] (ps : List (Formula α)) : Formula α :=
  listCDisj ((listOffDiagProd ps ps).map (fun xy => eqv xy.1 xy.2))

/-- Pigeonhole separation formula on a list of atoms: if all atoms in `vars` are indeterminate,
then two distinct atoms in `vars` are equivalent. -/
def pigeonholeFormula [DecidableEq α] (vars : List α) : Formula α :=
  imp (listIndet (vars.map atom)) (existsDistinctEqv (vars.map atom))

/-- Standard `n`-variable pigeonhole formula over `ℕ`. -/
def natPigeonholeFormula (n : ℕ) : Formula ℕ :=
  pigeonholeFormula (List.range n)

section Pigeonhole

variable [DecidableEq ι]

theorem eval_listCConj (v : α → TruthValue ι) (ps : List (Formula α)) :
    (listCConj ps).eval v = .det (decide (∀ p ∈ ps, p.eval v = .det true)) := by
  induction ps with
  | nil => simp [listCConj]
  | cons p ps ih => simp [listCConj, eval_cconj, ih]

theorem eval_listCDisj (v : α → TruthValue ι) (ps : List (Formula α))
    (hdet : ∀ p ∈ ps, (p.eval v).isDet = true) :
    (listCDisj ps).eval v = .det (decide (∃ p ∈ ps, p.eval v = .det true)) := by
  induction ps with
  | nil => simp [listCDisj]
  | cons p ps ih =>
    have hp : (p.eval v).isDet = true := hdet p (by simp)
    have hps : ∀ q ∈ ps, (q.eval v).isDet = true := fun q hq => hdet q (by simp [hq])
    have ih' := ih hps
    have htail : ((listCDisj ps).eval v).isDet = true := by rw [ih']; rfl
    simp [listCDisj, eval_cdisj_of_isDet v p (listCDisj ps) hp htail, ih']

theorem eval_listIndet (v : α → TruthValue ι) (ps : List (Formula α)) :
    (listIndet ps).eval v = .det (decide (∀ p ∈ ps, (p.eval v).isIndet = true)) := by
  simp only [listIndet, eval_listCConj, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, eval_indetOp, TruthValue.det.injEq]

theorem eval_existsDistinctEqv [DecidableEq α] (v : α → TruthValue ι) (ps : List (Formula α)) :
    (existsDistinctEqv ps).eval v =
      .det (decide (∃ p₁ ∈ ps, ∃ p₂ ∈ ps, p₁ ≠ p₂ ∧ p₁.eval v = p₂.eval v)) := by
  unfold existsDistinctEqv listOffDiagProd
  rw [eval_listCDisj]
  · congr 1
    rw [decide_eq_decide]
    simp only [List.mem_map, List.mem_filter, Prod.exists, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨p₁, p₂, ⟨hprod, hne⟩, rfl⟩, heq⟩
      change (p₁, p₂) ∈ ps ×ˢ ps at hprod
      rw [List.mem_product] at hprod
      rw [eval, TruthValue.eqv_eq_true_iff] at heq
      exact ⟨p₁, hprod.1, p₂, hprod.2, hne, heq⟩
    · rintro ⟨p₁, hp₁, p₂, hp₂, hne, heq⟩
      refine ⟨eqv p₁ p₂, ⟨p₁, p₂, ⟨?_, hne⟩, rfl⟩, ?_⟩
      · change (p₁, p₂) ∈ ps ×ˢ ps
        exact List.mem_product.mpr ⟨hp₁, hp₂⟩
      · simp [eval, heq]
  · intro q hq
    simp only [List.mem_map] at hq
    rcases hq with ⟨xy, _, rfl⟩
    exact TruthValue.isDet_eqv _ _

/-- If `vars` has no duplicates and `Fintype.card ι < vars.length`, then `pigeonholeFormula vars`
is valid over `ι`. -/
theorem valid_pigeonholeFormula_of_card_lt [DecidableEq α] [Fintype ι]
    {vars : List α} (hnd : vars.Nodup) (hcard : Fintype.card ι < vars.length) :
    Valid ι (pigeonholeFormula vars) := by
  intro v
  have hdet1 : ((listIndet (vars.map atom)).eval v).isDet = true := by
    rw [eval_listIndet]; rfl
  have hdet2 : ((existsDistinctEqv (vars.map atom)).eval v).isDet = true := by
    rw [eval_existsDistinctEqv]; rfl
  refine eval_imp_true_of_isDet v hdet1 hdet2 fun h => ?_
  rw [eval_listIndet, TruthValue.det.injEq, decide_eq_true_eq] at h
  have hindet : ∀ k : Fin vars.length, ∃ x : ι, v (vars.get k) = .indet x := by
    intro k
    have hk := h (atom (vars.get k)) (List.mem_map.mpr ⟨vars.get k, List.get_mem vars k, rfl⟩)
    exact TruthValue.isIndet_eq_true_iff.mp hk
  choose g hg using hindet
  have hcard' : Fintype.card ι < Fintype.card (Fin vars.length) := by
    simpa using hcard
  obtain ⟨k₁, k₂, hne, hgeq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard'
  rw [eval_existsDistinctEqv, TruthValue.det.injEq, decide_eq_true_eq]
  refine ⟨atom (vars.get k₁), List.mem_map.mpr ⟨vars.get k₁, List.get_mem vars k₁, rfl⟩,
    atom (vars.get k₂), List.mem_map.mpr ⟨vars.get k₂, List.get_mem vars k₂, rfl⟩, ?_, ?_⟩
  · intro heq
    have hvar : vars.get k₁ = vars.get k₂ := atom.inj heq
    exact hne (hnd.get_inj_iff.mp hvar)
  · change v (vars.get k₁) = v (vars.get k₂)
    rw [hg k₁, hg k₂, hgeq]

/-- If `ι` admits an embedding of `Fin vars.length`, then `pigeonholeFormula vars` is not valid
over `ι`. -/
theorem not_valid_pigeonholeFormula_of_embedding [DecidableEq α]
    {vars : List α} (e : Fin vars.length ↪ ι) :
    ¬ Valid ι (pigeonholeFormula vars) := by
  intro hv
  let v : α → TruthValue ι := fun a =>
    if h : a ∈ vars then
      .indet (e ⟨vars.idxOf a, List.idxOf_lt_length_iff.mpr h⟩)
    else .det true
  have heval : (pigeonholeFormula vars).eval v = .det false := by
    refine eval_imp_false_of v ?_ ?_
    · rw [eval_listIndet]
      congr 1
      rw [decide_eq_true_eq]
      intro p hp
      rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
      simp [v, ha]
    · rw [eval_existsDistinctEqv]
      congr 1
      rw [decide_eq_false_iff_not]
      rintro ⟨p₁, hp₁, p₂, hp₂, hne, heq⟩
      rcases List.mem_map.mp hp₁ with ⟨a₁, ha₁, rfl⟩
      rcases List.mem_map.mp hp₂ with ⟨a₂, ha₂, rfl⟩
      simp only [eval_atom, v, ha₁, ha₂, ↓reduceDIte, TruthValue.indet.injEq] at heq
      have hidx : vars.idxOf a₁ = vars.idxOf a₂ :=
        congrArg Fin.val (e.injective heq)
      have ha_eq : a₁ = a₂ := by
        have h1 : vars[vars.idxOf a₁]'(List.idxOf_lt_length_iff.mpr ha₁) = a₁ :=
          List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha₁)
        have h2 : vars[vars.idxOf a₂]'(List.idxOf_lt_length_iff.mpr ha₂) = a₂ :=
          List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha₂)
        rw [← h1, ← h2]
        congr 1
      exact hne (congrArg atom ha_eq)
  have htrue := hv v
  rw [heval] at htrue
  cases htrue

/-- Exact cardinality characterization: for finite `ι` and duplicate-free `vars`,
`pigeonholeFormula vars` is valid over `ι` iff `Fintype.card ι < vars.length`. -/
theorem valid_pigeonholeFormula_iff_card_lt [DecidableEq α] [Fintype ι]
    {vars : List α} (hnd : vars.Nodup) :
    Valid ι (pigeonholeFormula vars) ↔ Fintype.card ι < vars.length := by
  constructor
  · intro hv
    by_contra hnotlt
    have hle : vars.length ≤ Fintype.card ι := Nat.le_of_not_lt hnotlt
    let e : Fin vars.length ↪ ι :=
      ⟨fun k => (Fintype.equivFin ι).symm ⟨k.1, lt_of_lt_of_le k.2 hle⟩, fun x y hxy => by
        have hfin : (⟨x.1, lt_of_lt_of_le x.2 hle⟩ : Fin (Fintype.card ι)) =
            ⟨y.1, lt_of_lt_of_le y.2 hle⟩ := (Fintype.equivFin ι).symm.injective hxy
        exact Fin.ext (Fin.mk.inj hfin)⟩
    exact not_valid_pigeonholeFormula_of_embedding e hv
  · exact valid_pigeonholeFormula_of_card_lt hnd

/-- Over any infinite indeterminate domain, `pigeonholeFormula vars` is invalid for every list of
atoms `vars`. -/
theorem not_valid_pigeonholeFormula_of_infinite [DecidableEq α] [Infinite ι]
    (vars : List α) :
    ¬ Valid ι (pigeonholeFormula vars) := by
  let e : Fin vars.length ↪ ι :=
    ⟨fun k => Infinite.natEmbedding ι k.1, fun x y hxy =>
      Fin.ext ((Infinite.natEmbedding ι).injective hxy)⟩
  exact not_valid_pigeonholeFormula_of_embedding e

/-- Exact cardinality characterization for `natPigeonholeFormula n` over finite `ι`. -/
theorem valid_natPigeonholeFormula_iff [Fintype ι] (n : ℕ) :
    Valid ι (natPigeonholeFormula n) ↔ Fintype.card ι < n := by
  simpa [natPigeonholeFormula] using
    valid_pigeonholeFormula_iff_card_lt (ι := ι) (List.nodup_range (n := n))

/-- `natPigeonholeFormula n` is invalid in every infinite indeterminate domain. -/
theorem not_valid_natPigeonholeFormula_of_infinite [Infinite ι] (n : ℕ) :
    ¬ Valid ι (natPigeonholeFormula n) :=
  not_valid_pigeonholeFormula_of_infinite (ι := ι) (List.range n)

/-- Distinct finite cardinalities define distinct finite-valued logics. -/
theorem valid_fin_eq_iff (m n : ℕ) :
    (∀ φ : Formula ℕ, Valid (Fin m) φ ↔ Valid (Fin n) φ) ↔ m = n := by
  constructor
  · intro h
    have h1 := (h (natPigeonholeFormula (n + 1))).mpr
      ((valid_natPigeonholeFormula_iff (ι := Fin n) (n + 1)).mpr (by simp))
    have h2 := (h (natPigeonholeFormula (m + 1))).mp
      ((valid_natPigeonholeFormula_iff (ι := Fin m) (m + 1)).mpr (by simp))
    rw [valid_natPigeonholeFormula_iff, Fintype.card_fin] at h1 h2
    omega
  · rintro rfl _
    exact Iff.rfl

/-- Strict hierarchy of finite-valued logics: if `m < n`, every formula valid over `Fin n` is
valid over `Fin m`, and there exists a formula valid over `Fin m` but not over `Fin n`. -/
theorem valid_fin_strict_hierarchy {m n : ℕ} (hmn : m < n) :
    (∀ φ : Formula ℕ, Valid (Fin n) φ → Valid (Fin m) φ) ∧
      ∃ φ : Formula ℕ, Valid (Fin m) φ ∧ ¬ Valid (Fin n) φ := by
  refine ⟨fun φ hv => hv.of_injective (Fin.castLE_injective hmn.le),
    natPigeonholeFormula n, ?_, ?_⟩
  · rw [valid_natPigeonholeFormula_iff, Fintype.card_fin]
    exact hmn
  · rw [valid_natPigeonholeFormula_iff, Fintype.card_fin]
    exact lt_irrefl n

/-- The infinite-valued logic differs from every finite-valued logic. -/
theorem valid_ne_valid_of_infinite_finite [DecidableEq κ] [Infinite ι] [Finite κ] :
    (Valid ι : Formula ℕ → Prop) ≠ Valid κ := by
  have : Fintype κ := Fintype.ofFinite κ
  intro h
  have hvalid : Valid κ (natPigeonholeFormula (Fintype.card κ + 1)) :=
    (valid_natPigeonholeFormula_iff (ι := κ) _).mpr (Nat.lt_succ_self _)
  rw [← h] at hvalid
  exact not_valid_natPigeonholeFormula_of_infinite (ι := ι) _ hvalid

/-- The infinite-valued logic differs from every finite-subdomain logic `ValidIn U`. -/
theorem valid_ne_validIn_of_finite [Infinite ι] (U : Set ι) (hU : U.Finite) :
    (Valid ι : Formula ℕ → Prop) ≠ ValidIn U := by
  intro h
  have : Finite U := hU.to_subtype
  have hsub : (Valid ι : Formula ℕ → Prop) = Valid U := by
    funext φ
    rw [← validIn_iff_valid_subtype U φ]
    exact congrFun h φ
  exact valid_ne_valid_of_infinite_finite (ι := ι) (κ := U) hsub

end Pigeonhole

end Formula

end CslibFrontier.Logics.Paraconsistent
