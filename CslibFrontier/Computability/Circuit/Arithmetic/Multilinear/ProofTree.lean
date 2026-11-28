module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Multilinear.ProofTreeDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Proof-Tree Expansions, Degree Bounds, and Frontier Decompositions

Proves proof-tree sum formulas for gate polynomials and gate quotients, coordinatewise degree
vector monotonicity and subadditivity inequalities, and weight-threshold frontier decompositions
for binary arithmetic straight-line programs.

## Main results

* `CslibFrontier.Circuits.Arithmetic.Multilinear.gatePoly_eq_sum_proofTree`,
  `CslibFrontier.Circuits.Arithmetic.Multilinear.gateQuotient_eq_sum_snippedProofTree`: express
  gate polynomials and gate quotients as sums over proof-trees and snipped proof-trees.
* `CslibFrontier.Circuits.Arithmetic.Multilinear.proofTreeVarVec_eq_arithVarVec` and monotonicity
  and recursion lemmas for `arithVarVec` and `snippedVarVec`.
* `CslibFrontier.Circuits.Arithmetic.Multilinear.snippedVarVec_add_arithVarVec_le`,
  `CslibFrontier.Circuits.Arithmetic.Multilinear.snippedVarVec_add_snippedVarVec_le`:
  coordinatewise subadditivity of snipped and gate syntactic degree vectors.
* `CslibFrontier.Circuits.Arithmetic.Multilinear.gatePoly_frontier_decomp`,
  `CslibFrontier.Circuits.Arithmetic.Multilinear.gateQuotient_frontier_decomp`: frontier
  decomposition identities for gate polynomials and gate quotients.
-/

public section

namespace CslibFrontier.Circuits.Arithmetic.Multilinear

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

/-! ### Gate polynomials and gate quotients via proof-trees -/

/-- The formal polynomial `[u]` equals the sum of values of all proof-trees rooted at `u`
in a binary arithmetic program. -/
theorem gatePoly_eq_sum_proofTree {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) (u : Wire n g) :
    gatePoly p u = ∑ T : ProofTree p u, T.value := by
  suffices h : ∀ (m : ℕ) (u : Wire n g), u.toNat = m →
      gatePoly p u = ∑ T : ProofTree p u, T.value from h u.toNat u rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro u hu
    cases u with
    | input i =>
      rw [gatePoly_input]
      rw [Fintype.sum_equiv (proofTreeInputEquiv p i) _ (fun _ ↦ X i) (fun T ↦ by cases T; simp)]
      simp
    | gate k =>
      rcases hl : lineGate (p.lines k) with c | ⟨w₀, w₁⟩ | ⟨wL, wR⟩
      · rw [gatePoly_const p hl]
        rw [Fintype.sum_equiv (proofTreeConstEquiv p k hl) _ (fun _ ↦ C c) (fun T ↦ by
          cases T with
          | const _ hc => exact ProofTree.value_const hc hl
          | addLeft _ _ _ h' _ => rw [hl] at h'; cases h'
          | addRight _ _ _ h' _ => rw [hl] at h'; cases h'
          | mul _ _ _ h' _ _ => rw [hl] at h'; cases h')]
        simp
      · have hlt := lineGate_add_toNat_lt p hl
        rw [gatePoly_add p hl, ih w₀.toNat (hu ▸ hlt.1) w₀ rfl, ih w₁.toNat (hu ▸ hlt.2) w₁ rfl]
        rw [Fintype.sum_equiv (proofTreeAddEquiv p k hl) _
          (Sum.elim ProofTree.value ProofTree.value) (fun T ↦ by
            cases T with
            | const _ hc => rw [hl, ArithGate.isConst_add] at hc; cases hc
            | addLeft _ _ _ h' child =>
              have heq := h'.symm.trans hl; cases heq; simp
            | addRight _ _ _ h' child =>
              have heq := h'.symm.trans hl; cases heq; simp
            | mul _ _ _ h' _ _ => rw [hl] at h'; cases h')]
        rw [Fintype.sum_sum_type]
        rfl
      · have hlt := lineGate_mul_toNat_lt p hl
        rw [gatePoly_mul p hl, ih wL.toNat (hu ▸ hlt.1) wL rfl, ih wR.toNat (hu ▸ hlt.2) wR rfl]
        rw [Fintype.sum_equiv (proofTreeMulEquiv p k hl) _
          (fun x ↦ x.1.value * x.2.value) (fun T ↦ by
            cases T with
            | const _ hc => rw [hl, ArithGate.isConst_mul] at hc; cases hc
            | addLeft _ _ _ h' _ => rw [hl] at h'; cases h'
            | addRight _ _ _ h' _ => rw [hl] at h'; cases h'
            | mul _ _ _ h' _ _ =>
              have heq := h'.symm.trans hl; cases heq; simp)]
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- The gate quotient `[u : v]` equals the sum of values of all `v`-snipped proof-trees rooted
at `u`. -/
theorem gateQuotient_eq_sum_snippedProofTree {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) (u v : Wire n g) :
    gateQuotient p u v = ∑ T : SnippedProofTree p v u, T.value := by
  suffices h : ∀ (m : ℕ) (u : Wire n g), u.toNat = m →
      gateQuotient p u v = ∑ T : SnippedProofTree p v u, T.value from h u.toNat u rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro u hu
    by_cases heq : u = v
    · subst heq
      rw [gateQuotient_self]
      rw [Fintype.sum_equiv (snippedProofTreeSelfEquiv p u) _ (fun _ ↦ (1 : MvPolynomial (Fin n) K))
        (fun T ↦ by
          cases T with
          | snip => simp
          | addLeft _ hne _ _ _ _ => exact absurd rfl hne
          | addRight _ hne _ _ _ _ => exact absurd rfl hne
          | mul _ hne _ _ _ _ _ => exact absurd rfl hne)]
      simp
    · cases u with
      | input i =>
        rw [gateQuotient_input_ne p heq]
        rw [Fintype.sum_equiv (snippedProofTreeInputNeEquiv p heq) _ (fun x ↦ x.elim)
          (fun T ↦ by cases T; exact absurd rfl heq)]
        simp
      | gate k =>
        rcases hl : lineGate (p.lines k) with c | ⟨w₀, w₁⟩ | ⟨wL, wR⟩
        · rw [gateQuotient_const_ne p heq hl]
          rw [Fintype.sum_equiv (snippedProofTreeConstNeEquiv p k heq hl) _ (fun x ↦ x.elim)
            (fun T ↦ by
              cases T with
              | snip => exact absurd rfl heq
              | addLeft _ _ _ _ h' _ => rw [hl] at h'; cases h'
              | addRight _ _ _ _ h' _ => rw [hl] at h'; cases h'
              | mul _ _ _ _ h' _ _ => rw [hl] at h'; cases h')]
          simp
        · have hlt := lineGate_add_toNat_lt p hl
          rw [gateQuotient_add_ne p heq hl,
            ih w₀.toNat (hu ▸ hlt.1) w₀ rfl, ih w₁.toNat (hu ▸ hlt.2) w₁ rfl]
          rw [Fintype.sum_equiv (snippedProofTreeAddNeEquiv p k heq hl) _
            (Sum.elim SnippedProofTree.value SnippedProofTree.value) (fun T ↦ by
              cases T with
              | snip => exact absurd rfl heq
              | addLeft _ _ _ _ h' _ =>
                have h'eq := h'.symm.trans hl; cases h'eq; simp
              | addRight _ _ _ _ h' _ =>
                have h'eq := h'.symm.trans hl; cases h'eq; simp
              | mul _ _ _ _ h' _ _ => rw [hl] at h'; cases h')]
          rw [Fintype.sum_sum_type]
          rfl
        · have hlt := lineGate_mul_toNat_lt p hl
          rw [gateQuotient_mul_ne p heq hl, gatePoly_eq_sum_proofTree p wL,
            ih wR.toNat (hu ▸ hlt.2) wR rfl]
          rw [Fintype.sum_equiv (snippedProofTreeMulNeEquiv p k heq hl) _
            (fun x ↦ x.1.value * x.2.value) (fun T ↦ by
              cases T with
              | snip => exact absurd rfl heq
              | addLeft _ _ _ _ h' _ => rw [hl] at h'; cases h'
              | addRight _ _ _ _ h' _ => rw [hl] at h'; cases h'
              | mul _ _ _ _ h' _ _ =>
                have h'eq := h'.symm.trans hl; cases h'eq; simp)]
          rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

/-! ### Helper lemmas on `Finset.sup` over sums and products -/

private theorem sup_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (f : α → ℕ) (g : β → ℕ) (h : ∀ a, f a = g (e a)) :
    Finset.univ.sup f = Finset.univ.sup g := by
  apply le_antisymm
  · refine Finset.sup_le fun a _ ↦ ?_
    rw [h a]
    exact Finset.le_sup (f := g) (Finset.mem_univ (e a))
  · refine Finset.sup_le fun b _ ↦ ?_
    have h' : g b = f (e.symm b) := by rw [h (e.symm b), e.apply_symm_apply]
    rw [h']
    exact Finset.le_sup (f := f) (Finset.mem_univ (e.symm b))

private theorem sup_sum_type {α β : Type*} [Fintype α] [Fintype β] (f : α → ℕ) (g : β → ℕ) :
    Finset.univ.sup (Sum.elim f g) = max (Finset.univ.sup f) (Finset.univ.sup g) := by
  apply le_antisymm
  · refine Finset.sup_le fun x _ ↦ ?_
    cases x with
    | inl a => exact le_max_of_le_left (Finset.le_sup (f := f) (Finset.mem_univ a))
    | inr b => exact le_max_of_le_right (Finset.le_sup (f := g) (Finset.mem_univ b))
  · refine max_le (Finset.sup_le fun a _ ↦ ?_) (Finset.sup_le fun b _ ↦ ?_)
    · exact Finset.le_sup (f := Sum.elim f g) (Finset.mem_univ (Sum.inl a))
    · exact Finset.le_sup (f := Sum.elim f g) (Finset.mem_univ (Sum.inr b))

private theorem sup_prod_add {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (f : α → ℕ) (g : β → ℕ) :
    Finset.univ.sup (fun x : α × β ↦ f x.1 + g x.2) =
      Finset.univ.sup f + Finset.univ.sup g := by
  apply le_antisymm
  · refine Finset.sup_le fun x _ ↦ ?_
    exact Nat.add_le_add (Finset.le_sup (f := f) (Finset.mem_univ x.1))
      (Finset.le_sup (f := g) (Finset.mem_univ x.2))
  · obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
    obtain ⟨b, -, hb⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty g
    rw [ha, hb]
    exact Finset.le_sup (f := fun x : α × β ↦ f x.1 + g x.2) (Finset.mem_univ (a, b))

/-! ### Properties of `arithVarVec` and `snippedVarVec` -/

/-- The proof-tree maximum-degree definition `proofTreeVarVec p u` agrees identically with the
inductive trace definition `arithVarVec p u`. -/
theorem proofTreeVarVec_eq_arithVarVec {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) (u : Wire n g) :
    proofTreeVarVec p u = arithVarVec p u := by
  suffices h : ∀ (m : ℕ) (u : Wire n g), u.toNat = m →
      proofTreeVarVec p u = arithVarVec p u from h u.toNat u rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro u hu
    funext i
    cases u with
    | input j =>
      rw [proofTreeVarVec_apply, arithVarVec_input]
      rw [sup_equiv (proofTreeInputEquiv p j) _ (fun _ ↦ if j = i then 1 else 0)
        (fun T ↦ by cases T; simp)]
      simp
    | gate k =>
      rcases hl : lineGate (p.lines k) with c | ⟨w₀, w₁⟩ | ⟨wL, wR⟩
      · rw [proofTreeVarVec_apply, arithVarVec_const p hl]
        rw [sup_equiv (proofTreeConstEquiv p k hl) _ (fun _ ↦ 0) (fun T ↦ by
          cases T with
          | const _ _ => simp
          | addLeft _ _ _ h' _ => rw [hl] at h'; cases h'
          | addRight _ _ _ h' _ => rw [hl] at h'; cases h'
          | mul _ _ _ h' _ _ => rw [hl] at h'; cases h')]
        simp
      · have hlt := lineGate_add_toNat_lt p hl
        rw [proofTreeVarVec_apply, arithVarVec_add p hl]
        rw [sup_equiv (proofTreeAddEquiv p k hl) _
          (Sum.elim (fun T ↦ T.degVec i) (fun T ↦ T.degVec i)) (fun T ↦ by
            cases T with
            | const _ hc => rw [hl, ArithGate.isConst_add] at hc; cases hc
            | addLeft _ _ _ h' _ => have heq := h'.symm.trans hl; cases heq; simp
            | addRight _ _ _ h' _ => have heq := h'.symm.trans hl; cases heq; simp
            | mul _ _ _ h' _ _ => rw [hl] at h'; cases h')]
        rw [sup_sum_type]
        have h0 := congrFun (ih w₀.toNat (hu ▸ hlt.1) w₀ rfl) i
        have h1 := congrFun (ih w₁.toNat (hu ▸ hlt.2) w₁ rfl) i
        rw [proofTreeVarVec_apply] at h0 h1
        exact congrArg₂ max h0 h1
      · have hlt := lineGate_mul_toNat_lt p hl
        rw [proofTreeVarVec_apply, arithVarVec_mul p hl, Pi.add_apply]
        rw [sup_equiv (proofTreeMulEquiv p k hl) _
          (fun x ↦ x.1.degVec i + x.2.degVec i) (fun T ↦ by
            cases T with
            | const _ hc => rw [hl, ArithGate.isConst_mul] at hc; cases hc
            | addLeft _ _ _ h' _ => rw [hl] at h'; cases h'
            | addRight _ _ _ h' _ => rw [hl] at h'; cases h'
            | mul _ _ _ h' _ _ => have heq := h'.symm.trans hl; cases heq; simp)]
        have _ : Nonempty (ProofTree p wL) := nonempty_proofTree p wL
        have _ : Nonempty (ProofTree p wR) := nonempty_proofTree p wR
        rw [sup_prod_add (f := fun T : ProofTree p wL ↦ T.degVec i)
          (g := fun T : ProofTree p wR ↦ T.degVec i)]
        have hL := congrFun (ih wL.toNat (hu ▸ hlt.1) wL rfl) i
        have hR := congrFun (ih wR.toNat (hu ▸ hlt.2) wR rfl) i
        rw [proofTreeVarVec_apply] at hL hR
        exact congrArg₂ (· + ·) hL hR

/-- If `T : SnippedProofTree p v u`, then `v.toNat ≤ u.toNat`. -/
theorem SnippedProofTree.toNat_le {K : Type*} {n g : ℕ} {p : Program (arithSignature K) n g}
    {v u : Wire n g} (T : SnippedProofTree p v u) : v.toNat ≤ u.toNat := by
  induction T with
  | snip => exact le_rfl
  | addLeft k _ _ _ h _ ih => exact ih.trans (Nat.le_of_lt (lineGate_add_toNat_lt p h).1)
  | addRight k _ _ _ h _ ih => exact ih.trans (Nat.le_of_lt (lineGate_add_toNat_lt p h).2)
  | mul k _ _ _ h _ _ ih => exact ih.trans (Nat.le_of_lt (lineGate_mul_toNat_lt p h).2)

/-- If `HasRightPath p u v` and `u ≠ v`, then `v.toNat < u.toNat`. -/
theorem hasRightPath_toNat_lt {K : Type*} {n g : ℕ} {p : Program (arithSignature K) n g}
    {u v : Wire n g} (hr : HasRightPath p u v) (hne : u ≠ v) : v.toNat < u.toNat := by
  obtain ⟨T⟩ := (hasRightPath_iff p u v).mp hr
  have hle := T.toNat_le
  have hneNat : v.toNat ≠ u.toNat := fun h ↦ hne (Wire.toNat_injective h.symm)
  omega

/-- If `¬ HasRightPath p u v`, then `[u : v] = 0`. -/
theorem gateQuotient_eq_zero_of_not_hasRightPath {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) {u v : Wire n g} (h : ¬ HasRightPath p u v) :
    gateQuotient p u v = 0 := by
  rw [gateQuotient_eq_sum_snippedProofTree]
  have _ : IsEmpty (SnippedProofTree p v u) :=
    not_nonempty_iff.mp ((hasRightPath_iff p u v).not.mp h)
  exact Fintype.sum_empty _

/-- If `¬ HasRightPath p u v`, then `snippedVarVec p u v = 0`. -/
theorem snippedVarVec_eq_zero_of_not_hasRightPath {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) {u v : Wire n g} (h : ¬ HasRightPath p u v) :
    snippedVarVec p u v = 0 := by
  funext i
  have _ : IsEmpty (SnippedProofTree p v u) :=
    not_nonempty_iff.mp ((hasRightPath_iff p u v).not.mp h)
  rw [snippedVarVec_apply]
  simp

/-- If `0 < varWeight (snippedVarVec p u v)`, then `HasRightPath p u v` holds. -/
theorem hasRightPath_of_varWeight_snippedVarVec_pos {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) {u v : Wire n g}
    (hpos : 0 < varWeight (snippedVarVec p u v)) : HasRightPath p u v := by
  by_contra hno
  rw [snippedVarVec_eq_zero_of_not_hasRightPath p hno, varWeight_zero] at hpos
  omega

/-- `snippedVarVec p v v = 0`. -/
@[simp] theorem snippedVarVec_self {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) (v : Wire n g) :
    snippedVarVec p v v = 0 := by
  funext i
  rw [snippedVarVec_apply, sup_equiv (snippedProofTreeSelfEquiv p v) _ (fun _ ↦ 0) (fun T ↦ by
    cases T with
    | snip => simp
    | addLeft _ hne _ _ _ _ => exact absurd rfl hne
    | addRight _ hne _ _ _ _ => exact absurd rfl hne
    | mul _ hne _ _ _ _ _ => exact absurd rfl hne)]
  simp

/-- `snippedVarVec p (.input i) v = 0` for all `i` and `v`. -/
@[simp] theorem snippedVarVec_input {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) (i : Fin n) (v : Wire n g) :
    snippedVarVec p (.input i) v = 0 := by
  by_cases heq : Wire.input i = v
  · subst heq; exact snippedVarVec_self p _
  · refine snippedVarVec_eq_zero_of_not_hasRightPath p fun hr ↦ ?_
    rcases (hasRightPath_iff p (.input i) v).mp hr with ⟨T⟩
    cases T
    exact heq rfl

/-- `snippedVarVec p (.gate k) v = 0` at a constant gate. -/
theorem snippedVarVec_const {K : Type*} {n g : ℕ} (p : Program (arithSignature K) n g)
    {k : Fin g} {c : K} (hl : lineGate (p.lines k) = .const c) (v : Wire n g) :
    snippedVarVec p (.gate k) v = 0 := by
  by_cases heq : Wire.gate k = v
  · subst heq; exact snippedVarVec_self p _
  · refine snippedVarVec_eq_zero_of_not_hasRightPath p fun hr ↦ ?_
    rcases (hasRightPath_iff p (.gate k) v).mp hr with ⟨T⟩
    exact (snippedProofTreeConstNeEquiv p k heq hl T).elim

/-- At any addition gate `k = w₀ + w₁`, `snippedVarVec p (.gate k) v` equals the coordinatewise
maximum of `snippedVarVec p w₀ v` and `snippedVarVec p w₁ v`. -/
theorem snippedVarVec_add {K : Type*} {n g : ℕ} (p : Program (arithSignature K) n g)
    {k : Fin g} {w₀ w₁ : Wire n g} (hl : lineGate (p.lines k) = .add w₀ w₁) (v : Wire n g) :
    snippedVarVec p (.gate k) v =
      fun i ↦ max (snippedVarVec p w₀ v i) (snippedVarVec p w₁ v i) := by
  by_cases heq : Wire.gate k = v
  · subst heq
    have hlt := lineGate_add_toNat_lt p hl
    have h0 : ¬ HasRightPath p w₀ (.gate k) := fun hr ↦ by
      rcases (hasRightPath_iff p w₀ (.gate k)).mp hr with ⟨T⟩
      have := T.toNat_le; omega
    have h1 : ¬ HasRightPath p w₁ (.gate k) := fun hr ↦ by
      rcases (hasRightPath_iff p w₁ (.gate k)).mp hr with ⟨T⟩
      have := T.toNat_le; omega
    rw [snippedVarVec_self, snippedVarVec_eq_zero_of_not_hasRightPath p h0,
      snippedVarVec_eq_zero_of_not_hasRightPath p h1]
    funext i
    simp
  · funext i
    rw [snippedVarVec_apply, sup_equiv (snippedProofTreeAddNeEquiv p k heq hl) _
      (Sum.elim (fun T ↦ T.degVec i) (fun T ↦ T.degVec i)) (fun T ↦ by
        cases T with
        | snip => exact absurd rfl heq
        | addLeft _ _ _ _ h' _ => have h'eq := h'.symm.trans hl; cases h'eq; simp
        | addRight _ _ _ _ h' _ => have h'eq := h'.symm.trans hl; cases h'eq; simp
        | mul _ _ _ _ h' _ _ => rw [hl] at h'; cases h')]
    rw [sup_sum_type, snippedVarVec_apply, snippedVarVec_apply]

/-- At a multiplication gate `k = wL × wR` with `gate k ≠ v` and `HasRightPath p wR v`,
`snippedVarVec p (.gate k) v = arithVarVec p wL + snippedVarVec p wR v`. -/
theorem snippedVarVec_mul_of_hasRightPath {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) {k : Fin g} {wL wR v : Wire n g}
    (hne : Wire.gate k ≠ v) (hl : lineGate (p.lines k) = .mul wL wR)
    (hr : HasRightPath p wR v) :
    snippedVarVec p (.gate k) v = arithVarVec p wL + snippedVarVec p wR v := by
  funext i
  rw [snippedVarVec_apply, Pi.add_apply, ← proofTreeVarVec_eq_arithVarVec p wL]
  rw [sup_equiv (snippedProofTreeMulNeEquiv p k hne hl) _
    (fun x ↦ x.1.degVec i + x.2.degVec i) (fun T ↦ by
      cases T with
      | snip => exact absurd rfl hne
      | addLeft _ _ _ _ h' _ => rw [hl] at h'; cases h'
      | addRight _ _ _ _ h' _ => rw [hl] at h'; cases h'
      | mul _ _ _ _ h' _ _ => have h'eq := h'.symm.trans hl; cases h'eq; simp)]
  have _ : Nonempty (ProofTree p wL) := nonempty_proofTree p wL
  have _ : Nonempty (SnippedProofTree p v wR) := (hasRightPath_iff p wR v).mp hr
  rw [sup_prod_add (f := fun T : ProofTree p wL ↦ T.degVec i)
    (g := fun T : SnippedProofTree p v wR ↦ T.degVec i), proofTreeVarVec_apply,
    snippedVarVec_apply]

/-- At a multiplication gate `k = wL × wR` with `gate k ≠ v` and `¬ HasRightPath p wR v`,
`¬ HasRightPath p (.gate k) v` and hence `snippedVarVec p (.gate k) v = 0`. -/
theorem snippedVarVec_mul_of_not_hasRightPath {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) {k : Fin g} {wL wR v : Wire n g}
    (hne : Wire.gate k ≠ v) (hl : lineGate (p.lines k) = .mul wL wR)
    (hnr : ¬ HasRightPath p wR v) :
    snippedVarVec p (.gate k) v = 0 := by
  refine snippedVarVec_eq_zero_of_not_hasRightPath p fun hr ↦ ?_
  rcases (hasRightPath_iff p (.gate k) v).mp hr with ⟨T⟩
  exact hnr ((hasRightPath_iff p wR v).mpr ⟨(snippedProofTreeMulNeEquiv p k hne hl T).2⟩)

/-- Monotonicity of `arithVarVec`: if `u` is reachable from `w`, then
`arithVarVec p u ≤ arithVarVec p w`. -/
theorem arithVarVec_le_of_mem_reachableWires {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) {u w : Wire n g} (hu : u ∈ reachableWires p w) :
    arithVarVec p u ≤ arithVarVec p w := by
  induction p with
  | empty =>
    simp only [reachableWires_empty, Finset.mem_singleton] at hu
    subst hu
    exact le_rfl
  | @gate g q line ih =>
    induction w using Wire.lastCases with
    | last =>
      rw [reachableWires_gate_last] at hu
      rcases Finset.mem_insert.mp hu with rfl | hmem
      · exact le_rfl
      · rcases Finset.mem_biUnion.mp hmem with ⟨a, -, ha⟩
        rcases Finset.mem_image.mp ha with ⟨u₀, hu₀, rfl⟩
        have hle := ih hu₀
        intro i
        rw [congrFun (arithVarVec_gate_castSucc q line u₀) i,
          congrFun (arithVarVec_gate_last q line) i]
        rcases line with ⟨op, wires⟩
        cases op with
        | const _ => exact a.elim0
        | add =>
          rw [varOpArith_add]
          fin_cases a
          · exact (hle i).trans (le_max_left _ _)
          · exact (hle i).trans (le_max_right _ _)
        | mul =>
          rw [varOpArith_mul]
          fin_cases a
          · exact (hle i).trans (Nat.le_add_right _ _)
          · exact (hle i).trans (Nat.le_add_left _ _)
    | castSucc w' =>
      rw [reachableWires_gate_castSucc] at hu
      rcases Finset.mem_image.mp hu with ⟨u₀, hu₀, rfl⟩
      intro i
      rw [congrFun (arithVarVec_gate_castSucc q line u₀) i,
        congrFun (arithVarVec_gate_castSucc q line w') i]
      exact ih hu₀ i

/-! ### Coordinatewise subadditivity in syntactic degree decompositions -/

/-- Glue a `w`-snipped proof-tree rooted at `u` with a proof-tree rooted at `w` to obtain a
proof-tree rooted at `u`. -/
def SnippedProofTree.glueProofTree {K : Type*} {n g : ℕ}
    {p : Program (arithSignature K) n g} {w : Wire n g} :
    {u : Wire n g} → SnippedProofTree p w u → ProofTree p w → ProofTree p u
  | _, .snip, T₂ => T₂
  | _, .addLeft k _ w₀ w₁ h child, T₂ => .addLeft k w₀ w₁ h (child.glueProofTree T₂)
  | _, .addRight k _ w₀ w₁ h child, T₂ => .addRight k w₀ w₁ h (child.glueProofTree T₂)
  | _, .mul k _ wL wR h left right, T₂ => .mul k wL wR h left (right.glueProofTree T₂)

/-- Degree vectors add under `glueProofTree`. -/
theorem SnippedProofTree.degVec_glueProofTree {K : Type*} {n g : ℕ}
    {p : Program (arithSignature K) n g} {w u : Wire n g}
    (T₁ : SnippedProofTree p w u) (T₂ : ProofTree p w) :
    (T₁.glueProofTree T₂).degVec = T₁.degVec + T₂.degVec := by
  induction T₁ with
  | snip => simp [glueProofTree]
  | addLeft _ _ _ _ _ _ ih =>
    simp only [glueProofTree, ProofTree.degVec_addLeft, degVec_addLeft, ih]
  | addRight _ _ _ _ _ _ ih =>
    simp only [glueProofTree, ProofTree.degVec_addRight, degVec_addRight, ih]
  | mul _ _ _ _ _ _ _ ih =>
    simp only [glueProofTree, ProofTree.degVec_mul, degVec_mul, ih, add_assoc]

/-- Glue a `w`-snipped proof-tree rooted at `u` with a `v`-snipped proof-tree rooted at `w` to
obtain a `v`-snipped proof-tree rooted at `u`. -/
def SnippedProofTree.glueSnipped {K : Type*} {n g : ℕ}
    {p : Program (arithSignature K) n g} {v w : Wire n g} :
    {u : Wire n g} → SnippedProofTree p w u → SnippedProofTree p v w → SnippedProofTree p v u
  | _, .snip, T₂ => T₂
  | _, .addLeft k _ w₀ w₁ h child, T₂ =>
    have hne : Wire.gate k ≠ v := by
      intro heq
      have h1 := T₂.toNat_le
      have h2 := child.toNat_le
      have h3 := (lineGate_add_toNat_lt p h).1
      have h4 : (Wire.gate k : Wire n g).toNat = v.toNat := congrArg Wire.toNat heq
      omega
    .addLeft k hne w₀ w₁ h (child.glueSnipped T₂)
  | _, .addRight k _ w₀ w₁ h child, T₂ =>
    have hne : Wire.gate k ≠ v := by
      intro heq
      have h1 := T₂.toNat_le
      have h2 := child.toNat_le
      have h3 := (lineGate_add_toNat_lt p h).2
      have h4 : (Wire.gate k : Wire n g).toNat = v.toNat := congrArg Wire.toNat heq
      omega
    .addRight k hne w₀ w₁ h (child.glueSnipped T₂)
  | _, .mul k _ wL wR h left right, T₂ =>
    have hne : Wire.gate k ≠ v := by
      intro heq
      have h1 := T₂.toNat_le
      have h2 := right.toNat_le
      have h3 := (lineGate_mul_toNat_lt p h).2
      have h4 : (Wire.gate k : Wire n g).toNat = v.toNat := congrArg Wire.toNat heq
      omega
    .mul k hne wL wR h left (right.glueSnipped T₂)

/-- Degree vectors add under `glueSnipped`. -/
theorem SnippedProofTree.degVec_glueSnipped {K : Type*} {n g : ℕ}
    {p : Program (arithSignature K) n g} {v w u : Wire n g}
    (T₁ : SnippedProofTree p w u) (T₂ : SnippedProofTree p v w) :
    (T₁.glueSnipped T₂).degVec = T₁.degVec + T₂.degVec := by
  induction T₁ with
  | snip => simp [glueSnipped]
  | addLeft _ _ _ _ _ _ ih => simp only [glueSnipped, degVec_addLeft, ih]
  | addRight _ _ _ _ _ _ ih => simp only [glueSnipped, degVec_addRight, ih]
  | mul _ _ _ _ _ _ _ ih => simp only [glueSnipped, degVec_mul, ih, add_assoc]

/-- Coordinatewise subadditivity relating a snipped degree vector and a target gate vector:
if `w` appears on the rightmost path of some proof-tree rooted at `u`, then
`Var(u : w) + Var(w) ≤ Var(u)` coordinatewise. -/
theorem snippedVarVec_add_arithVarVec_le {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) {u w : Wire n g} (hr : HasRightPath p u w) :
    snippedVarVec p u w + arithVarVec p w ≤ arithVarVec p u := by
  intro i
  rw [Pi.add_apply, ← proofTreeVarVec_eq_arithVarVec p w, ← proofTreeVarVec_eq_arithVarVec p u]
  have _ : Nonempty (SnippedProofTree p w u) := (hasRightPath_iff p u w).mp hr
  have _ : Nonempty (ProofTree p w) := nonempty_proofTree p w
  obtain ⟨T₁, -, hT₁⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun T : SnippedProofTree p w u ↦ T.degVec i)
  obtain ⟨T₂, -, hT₂⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun T : ProofTree p w ↦ T.degVec i)
  rw [snippedVarVec_apply, proofTreeVarVec_apply, proofTreeVarVec_apply, hT₁, hT₂]
  have hgl : T₁.degVec i + T₂.degVec i = (T₁.glueProofTree T₂).degVec i := by
    rw [T₁.degVec_glueProofTree]; rfl
  rw [hgl]
  exact Finset.le_sup (f := fun T : ProofTree p u ↦ T.degVec i)
    (Finset.mem_univ (T₁.glueProofTree T₂))

/-- Coordinatewise subadditivity relating two composed snipped degree vectors:
if `w` appears on the rightmost path of some `v`-snipped proof-tree rooted at `u`, then
`Var(u : w) + Var(w : v) ≤ Var(u : v)` coordinatewise. -/
theorem snippedVarVec_add_snippedVarVec_le {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) {u w v : Wire n g}
    (hr₁ : HasRightPath p u w) (hr₂ : HasRightPath p w v) :
    snippedVarVec p u w + snippedVarVec p w v ≤ snippedVarVec p u v := by
  intro i
  rw [Pi.add_apply]
  have _ : Nonempty (SnippedProofTree p w u) := (hasRightPath_iff p u w).mp hr₁
  have _ : Nonempty (SnippedProofTree p v w) := (hasRightPath_iff p w v).mp hr₂
  obtain ⟨T₁, -, hT₁⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun T : SnippedProofTree p w u ↦ T.degVec i)
  obtain ⟨T₂, -, hT₂⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun T : SnippedProofTree p v w ↦ T.degVec i)
  rw [snippedVarVec_apply, snippedVarVec_apply, snippedVarVec_apply, hT₁, hT₂]
  have hgl : T₁.degVec i + T₂.degVec i = (T₁.glueSnipped T₂).degVec i := by
    rw [T₁.degVec_glueSnipped]; rfl
  rw [hgl]
  exact Finset.le_sup (f := fun T : SnippedProofTree p v u ↦ T.degVec i)
    (Finset.mem_univ (T₁.glueSnipped T₂))

/-- Monotonicity of `snippedVarVec` along right-paths: if `HasRightPath p u w` and
`HasRightPath p w v`, then `snippedVarVec p w v ≤ snippedVarVec p u v`. -/
theorem snippedVarVec_le_of_hasRightPath {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) {u w v : Wire n g}
    (hr₁ : HasRightPath p u w) (hr₂ : HasRightPath p w v) :
    snippedVarVec p w v ≤ snippedVarVec p u v :=
  le_trans (fun _ ↦ Nat.le_add_left _ _) (snippedVarVec_add_snippedVarVec_le p hr₁ hr₂)

/-- Every `v`-snipped proof-tree rooted at `u` can be extended to a proof-tree rooted at `u`,
so `snippedVarVec p u v ≤ arithVarVec p u` whenever `HasRightPath p u v` (and hence always). -/
theorem snippedVarVec_le_arithVarVec {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) (u v : Wire n g) :
    snippedVarVec p u v ≤ arithVarVec p u := by
  by_cases hr : HasRightPath p u v
  · exact le_trans (fun _ ↦ Nat.le_add_right _ _) (snippedVarVec_add_arithVarVec_le p hr)
  · rw [snippedVarVec_eq_zero_of_not_hasRightPath p hr]
    intro _
    exact Nat.zero_le _

/-- If `|\mathrm{Var}(u)| < m ≤ |\mathrm{Var}(w)|`, then `¬ HasRightPath p u w` and hence `[u : w] =
0`. -/
theorem not_hasRightPath_of_varWeight_lt {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) {u w : Wire n g} {m : ℕ}
    (hu : varWeight (arithVarVec p u) < m) (hw : m ≤ varWeight (arithVarVec p w)) :
    ¬ HasRightPath p u w := by
  intro hr
  have hle := varWeight_mono (snippedVarVec_add_arithVarVec_le p hr)
  rw [varWeight_add] at hle
  omega

/-- If `|\mathrm{Var}(u : v)| < m ≤ |\mathrm{Var}(w : v)|`, then `¬ HasRightPath p u w`. -/
theorem not_hasRightPath_of_snippedVarWeight_lt {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) {u w v : Wire n g} {m : ℕ}
    (hu : varWeight (snippedVarVec p u v) < m) (hw : m ≤ varWeight (snippedVarVec p w v)) :
    ¬ HasRightPath p u w := by
  intro hr
  have hr₂ : HasRightPath p w v :=
    hasRightPath_of_varWeight_snippedVarVec_pos p (by omega)
  have hle := varWeight_mono (snippedVarVec_add_snippedVarVec_le p hr hr₂)
  rw [varWeight_add] at hle
  omega

/-! ### Weight-threshold frontier decompositions -/

/-- Summand of a multiplication frontier gate `k` in the gate-polynomial decomposition. -/
@[expose] noncomputable def mulFrontierTerm {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) (u : Wire n g) (k : Fin g) : MvPolynomial (Fin n) K :=
  match lineGate (p.lines k) with
  | .mul wL wR => gateQuotient p u (.gate k) * gatePoly p wL * gatePoly p wR
  | _ => 0

/-- Summand of an addition frontier edge `e` in the gate-polynomial decomposition. -/
@[expose] noncomputable def addFrontierTerm {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) (u : Wire n g) (e : Fin g × Fin 2) :
    MvPolynomial (Fin n) K :=
  match lineGate (p.lines e.1) with
  | .add w₀ w₁ => gateQuotient p u (.gate e.1) * gatePoly p (if e.2 = 0 then w₀ else w₁)
  | _ => 0

/-- Summand of a multiplication frontier gate `k` in the gate-quotient decomposition. -/
@[expose] noncomputable def mulFrontierRelTerm {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) (u v : Wire n g) (k : Fin g) : MvPolynomial (Fin n) K :=
  match lineGate (p.lines k) with
  | .mul wL wR => gateQuotient p u (.gate k) * gatePoly p wL * gateQuotient p wR v
  | _ => 0

/-- Summand of an addition frontier edge `e` in the gate-quotient decomposition. -/
@[expose] noncomputable def addFrontierRelTerm {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) (u v : Wire n g) (e : Fin g × Fin 2) :
    MvPolynomial (Fin n) K :=
  match lineGate (p.lines e.1) with
  | .add w₀ w₁ =>
    gateQuotient p u (.gate e.1) * gateQuotient p (if e.2 = 0 then w₀ else w₁) v
  | _ => 0

/-- Semantic characterization of `mulFrontierTerm` at a multiplication gate. -/
theorem mulFrontierTerm_of_lineGate {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) (u : Wire n g) {k : Fin g} {wL wR : Wire n g}
    (h : lineGate (p.lines k) = .mul wL wR) :
    mulFrontierTerm p u k = gateQuotient p u (.gate k) * gatePoly p wL * gatePoly p wR := by
  simp only [mulFrontierTerm, h]

/-- Semantic characterization of `addFrontierTerm` at an addition gate. -/
theorem addFrontierTerm_of_lineGate {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) (u : Wire n g) {e : Fin g × Fin 2} {w₀ w₁ : Wire n g}
    (h : lineGate (p.lines e.1) = .add w₀ w₁) :
    addFrontierTerm p u e =
      gateQuotient p u (.gate e.1) * gatePoly p (if e.2 = 0 then w₀ else w₁) := by
  simp only [addFrontierTerm, h]

/-- Semantic characterization of `mulFrontierRelTerm` at a multiplication gate. -/
theorem mulFrontierRelTerm_of_lineGate {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) (u v : Wire n g) {k : Fin g} {wL wR : Wire n g}
    (h : lineGate (p.lines k) = .mul wL wR) :
    mulFrontierRelTerm p u v k =
      gateQuotient p u (.gate k) * gatePoly p wL * gateQuotient p wR v := by
  simp only [mulFrontierRelTerm, h]

/-- Semantic characterization of `addFrontierRelTerm` at an addition gate. -/
theorem addFrontierRelTerm_of_lineGate {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) (u v : Wire n g) {e : Fin g × Fin 2} {w₀ w₁ : Wire n g}
    (h : lineGate (p.lines e.1) = .add w₀ w₁) :
    addFrontierRelTerm p u v e =
      gateQuotient p u (.gate e.1) * gateQuotient p (if e.2 = 0 then w₀ else w₁) v := by
  simp only [addFrontierRelTerm, h]

/-- Frontier decomposition of a gate polynomial `[u]` at threshold `m ≥ 2`:
for `2 ≤ m` and `m ≤ |\mathrm{Var}(u)|`, `[u]` decomposes along the `m`-frontier edges. -/
theorem gatePoly_frontier_decomp {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) {u : Wire n g} {m : ℕ}
    (hm : 2 ≤ m) (hu : m ≤ varWeight (arithVarVec p u)) :
    gatePoly p u =
      (∑ k ∈ mulFrontier p m, mulFrontierTerm p u k) +
        (∑ e ∈ addFrontier p m, addFrontierTerm p u e) := by
  suffices h : ∀ (r : ℕ) (u : Wire n g), u.toNat = r → m ≤ varWeight (arithVarVec p u) →
      gatePoly p u =
        (∑ k ∈ mulFrontier p m, mulFrontierTerm p u k) +
          (∑ e ∈ addFrontier p m, addFrontierTerm p u e) from h u.toNat u rfl hu
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro u hur huw
    cases u with
    | input i =>
      rw [arithVarVec_input, varWeight_single] at huw
      omega
    | gate k =>
      rcases hl : lineGate (p.lines k) with c | ⟨w₀, w₁⟩ | ⟨wL, wR⟩
      · rw [arithVarVec_const p hl, varWeight_zero] at huw
        omega
      · -- Case 2: u = w₀ + w₁
        have hlt := lineGate_add_toNat_lt p hl
        have hne_mul : ∀ k' ∈ mulFrontier p m, (Wire.gate k : Wire n g) ≠ Wire.gate k' := by
          intro k' hk' heq
          have hk'eq : k = k' := Wire.gate.inj heq
          subst hk'eq
          rcases (mem_mulFrontier p m k).mp hk' with ⟨_, _, hl', _, _⟩
          rw [hl] at hl'; cases hl'
        have hmul_split :
            ∑ k' ∈ mulFrontier p m, mulFrontierTerm p (.gate k) k' =
              (∑ k' ∈ mulFrontier p m, mulFrontierTerm p w₀ k') +
                (∑ k' ∈ mulFrontier p m, mulFrontierTerm p w₁ k') := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k' hk' ↦ ?_
          simp only [mulFrontierTerm]
          rcases hl' : lineGate (p.lines k') with _ | ⟨_, _⟩ | ⟨aL, aR⟩
          · simp
          · simp
          · dsimp only
            rw [gateQuotient_add_ne p (hne_mul k' hk') hl, add_mul, add_mul]
        have hadd_ne : ∀ e ∈ addFrontier p m, e.1 ≠ k →
            addFrontierTerm p (.gate k) e =
              addFrontierTerm p w₀ e + addFrontierTerm p w₁ e := by
          intro e _ hne
          simp only [addFrontierTerm]
          rcases hl' : lineGate (p.lines e.1) with _ | ⟨a₀, a₁⟩ | ⟨_, _⟩
          · simp
          · dsimp only
            rw [gateQuotient_add_ne p (fun h ↦ hne (Wire.gate.inj h).symm) hl, add_mul]
          · simp
        have hzero_self : ∀ (u' : Wire n g), u'.toNat < (Wire.gate k : Wire n g).toNat →
            gateQuotient p u' (.gate k) = 0 := fun u' hlt' ↦
          gateQuotient_eq_zero_of_not_hasRightPath p fun hr ↦ by
            rcases (hasRightPath_iff p u' (.gate k)).mp hr with ⟨T⟩
            have := T.toNat_le; omega
        have hadd_eq : ∀ (j : Fin 2),
            (if (k, j) ∈ addFrontier p m then addFrontierTerm p (.gate k) (k, j) else 0) =
              if varWeight (arithVarVec p (if j = 0 then w₀ else w₁)) < m then
                gatePoly p (if j = 0 then w₀ else w₁)
              else 0 := by
          intro j
          by_cases hj : varWeight (arithVarVec p (if j = 0 then w₀ else w₁)) < m
          · have hmem : (k, j) ∈ addFrontier p m :=
              (mem_addFrontier p m (k, j)).mpr ⟨w₀, w₁, hl, huw, hj⟩
            simp [hmem, hj, addFrontierTerm, hl]
          · have hmem : (k, j) ∉ addFrontier p m := by
              intro hmem
              rcases (mem_addFrontier p m (k, j)).mp hmem with ⟨a₀, a₁, hl', _, hlt'⟩
              rw [hl] at hl'; cases hl'; exact hj hlt'
            simp [hmem, hj]
        have hadd_split :
            ∑ e ∈ addFrontier p m, addFrontierTerm p (.gate k) e =
              (∑ e ∈ addFrontier p m, addFrontierTerm p w₀ e) +
                (∑ e ∈ addFrontier p m, addFrontierTerm p w₁ e) +
                (if varWeight (arithVarVec p w₀) < m then gatePoly p w₀ else 0) +
                (if varWeight (arithVarVec p w₁) < m then gatePoly p w₁ else 0) := by
          let S_ne := (addFrontier p m).filter fun e ↦ e.1 ≠ k
          let S_eq := (addFrontier p m).filter fun e ↦ e.1 = k
          have hpart : ∀ f : Fin g × Fin 2 → MvPolynomial (Fin n) K,
              ∑ e ∈ addFrontier p m, f e = (∑ e ∈ S_ne, f e) + (∑ e ∈ S_eq, f e) := fun f ↦ by
            simpa [S_ne, S_eq] using (Finset.sum_filter_add_sum_filter_not (addFrontier p m)
              (fun e ↦ e.1 ≠ k) f).symm
          have hEq0 : ∑ e ∈ S_eq, addFrontierTerm p w₀ e = 0 :=
            Finset.sum_eq_zero fun e he ↦ by
              have hk' : e.1 = k := (Finset.mem_filter.mp he).2
              simp only [addFrontierTerm, hk', hl, hzero_self w₀ hlt.1, zero_mul]
          have hEq1 : ∑ e ∈ S_eq, addFrontierTerm p w₁ e = 0 :=
            Finset.sum_eq_zero fun e he ↦ by
              have hk' : e.1 = k := (Finset.mem_filter.mp he).2
              simp only [addFrontierTerm, hk', hl, hzero_self w₁ hlt.2, zero_mul]
          have hSne : ∑ e ∈ S_ne, addFrontierTerm p (.gate k) e =
              (∑ e ∈ S_ne, addFrontierTerm p w₀ e) + (∑ e ∈ S_ne, addFrontierTerm p w₁ e) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun e he ↦
              hadd_ne e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
          have hSeq : ∑ e ∈ S_eq, addFrontierTerm p (.gate k) e =
              (if varWeight (arithVarVec p w₀) < m then gatePoly p w₀ else 0) +
                (if varWeight (arithVarVec p w₁) < m then gatePoly p w₁ else 0) := by
            have hsub : S_eq = ({(k, 0), (k, 1)} : Finset (Fin g × Fin 2)).filter
                (fun e ↦ e ∈ addFrontier p m) := by
              ext ⟨k', j⟩
              simp only [S_eq, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                Prod.mk.injEq]
              constructor
              · rintro ⟨hm, rfl⟩
                refine ⟨?_, hm⟩
                fin_cases j <;> simp
              · rintro ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hm⟩ <;> exact ⟨hm, rfl⟩
            have hpair : ((k, (0 : Fin 2)) : Fin g × Fin 2) ≠ (k, 1) := by
              intro h
              have h2 : (0 : Fin 2) = 1 := (Prod.mk.inj h).2
              exact absurd h2 (by decide)
            rw [hsub, Finset.sum_filter, Finset.sum_pair hpair]
            have h0 := hadd_eq 0
            have h1 := hadd_eq 1
            have h10 : (1 : Fin 2) ≠ 0 := by decide
            simp only [↓reduceIte] at h0
            simp only [h10, ↓reduceIte] at h1
            rw [h0, h1]
          rw [hpart (addFrontierTerm p (.gate k)), hpart (addFrontierTerm p w₀),
            hpart (addFrontierTerm p w₁), hEq0, hEq1, add_zero, add_zero, hSne, hSeq]
          ring
        have hchild : ∀ (w : Wire n g), w.toNat < (Wire.gate k : Wire n g).toNat →
            (∑ k' ∈ mulFrontier p m, mulFrontierTerm p w k') +
              (∑ e ∈ addFrontier p m, addFrontierTerm p w e) +
              (if varWeight (arithVarVec p w) < m then gatePoly p w else 0) =
            gatePoly p w := by
          intro w hwlt
          by_cases hwm : varWeight (arithVarVec p w) < m
          · have hm0 : ∑ k' ∈ mulFrontier p m, mulFrontierTerm p w k' = 0 :=
              Finset.sum_eq_zero fun k' hk' ↦ by
                simp only [mulFrontierTerm]
                rcases hl' : lineGate (p.lines k') with _ | ⟨_, _⟩ | ⟨aL, aR⟩
                · rfl
                · rfl
                · dsimp only
                  rcases (mem_mulFrontier p m k').mp hk' with ⟨_, _, _, hwk', _⟩
                  rw [gateQuotient_eq_zero_of_not_hasRightPath p
                    (not_hasRightPath_of_varWeight_lt p hwm hwk'), zero_mul, zero_mul]
            have ha0 : ∑ e ∈ addFrontier p m, addFrontierTerm p w e = 0 :=
              Finset.sum_eq_zero fun e he ↦ by
                simp only [addFrontierTerm]
                rcases hl' : lineGate (p.lines e.1) with _ | ⟨a₀, a₁⟩ | ⟨_, _⟩
                · rfl
                · dsimp only
                  rcases (mem_addFrontier p m e).mp he with ⟨_, _, _, hwk', _⟩
                  rw [gateQuotient_eq_zero_of_not_hasRightPath p
                    (not_hasRightPath_of_varWeight_lt p hwm hwk'), zero_mul]
                · rfl
            simp [hm0, ha0, hwm]
          · have hge : m ≤ varWeight (arithVarVec p w) := Nat.le_of_not_lt hwm
            simp only [hwm, ↓reduceIte, add_zero]
            exact (ih w.toNat (hur ▸ hwlt) w rfl hge).symm
        have hc0 := hchild w₀ hlt.1
        have hc1 := hchild w₁ hlt.2
        rw [gatePoly_add p hl, ← hc0, ← hc1, hmul_split, hadd_split]
        ring
      · -- Case 1: u = wL × wR
        have hlt := lineGate_mul_toNat_lt p hl
        by_cases hR : m ≤ varWeight (arithVarVec p wR)
        · -- Subcase: |Var(wR)| ≥ m
          have hne_mul : ∀ k' ∈ mulFrontier p m, (Wire.gate k : Wire n g) ≠ Wire.gate k' := by
            intro k' hk' heq
            have hk'eq : k = k' := Wire.gate.inj heq
            subst hk'eq
            rcases (mem_mulFrontier p m k).mp hk' with ⟨_, _, hl', _, hR'⟩
            rw [hl] at hl'; cases hl'; omega
          have hne_add : ∀ e ∈ addFrontier p m, (Wire.gate k : Wire n g) ≠ Wire.gate e.1 := by
            intro e he heq
            have hk'eq : k = e.1 := Wire.gate.inj heq
            rcases (mem_addFrontier p m e).mp he with ⟨_, _, hl', _, _⟩
            rw [← hk'eq, hl] at hl'; cases hl'
          have hmul_eq : ∑ k' ∈ mulFrontier p m, mulFrontierTerm p (.gate k) k' =
              gatePoly p wL * ∑ k' ∈ mulFrontier p m, mulFrontierTerm p wR k' := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k' hk' ↦ ?_
            simp only [mulFrontierTerm]
            rcases hl' : lineGate (p.lines k') with _ | ⟨_, _⟩ | ⟨aL, aR⟩
            · simp
            · simp
            · rw [gateQuotient_mul_ne p (hne_mul k' hk') hl]; ring
          have hadd_eq : ∑ e ∈ addFrontier p m, addFrontierTerm p (.gate k) e =
              gatePoly p wL * ∑ e ∈ addFrontier p m, addFrontierTerm p wR e := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e he ↦ ?_
            simp only [addFrontierTerm]
            rcases hl' : lineGate (p.lines e.1) with _ | ⟨a₀, a₁⟩ | ⟨_, _⟩
            · simp
            · rw [gateQuotient_mul_ne p (hne_add e he) hl]; ring
            · simp
          rw [gatePoly_mul p hl, ih wR.toNat (hur ▸ hlt.2) wR rfl hR,
            hmul_eq, hadd_eq, mul_add]
        · -- Subcase: |Var(wR)| < m
          have hRlt : varWeight (arithVarVec p wR) < m := Nat.lt_of_not_le hR
          have hkmem : k ∈ mulFrontier p m :=
            (mem_mulFrontier p m k).mpr ⟨wL, wR, hl, huw, hRlt⟩
          have hadd_zero : ∑ e ∈ addFrontier p m, addFrontierTerm p (.gate k) e = 0 :=
            Finset.sum_eq_zero fun e he ↦ by
              simp only [addFrontierTerm]
              rcases hl' : lineGate (p.lines e.1) with _ | ⟨a₀, a₁⟩ | ⟨_, _⟩
              · rfl
              · dsimp only
                have hne : (Wire.gate k : Wire n g) ≠ Wire.gate e.1 := fun h ↦ by
                  have h' := Wire.gate.inj h; rw [← h', hl] at hl'; cases hl'
                rcases (mem_addFrontier p m e).mp he with ⟨_, _, _, hwm, _⟩
                rw [gateQuotient_mul_ne p hne hl,
                  gateQuotient_eq_zero_of_not_hasRightPath p
                    (not_hasRightPath_of_varWeight_lt p hRlt hwm),
                  mul_zero, zero_mul]
              · rfl
          have hmul_single : ∑ k' ∈ mulFrontier p m, mulFrontierTerm p (.gate k) k' =
              mulFrontierTerm p (.gate k) k := by
            refine Finset.sum_eq_single k (fun k' hk' hne ↦ ?_) (fun hk' ↦ absurd hkmem hk')
            simp only [mulFrontierTerm]
            rcases hl' : lineGate (p.lines k') with _ | ⟨_, _⟩ | ⟨aL, aR⟩
            · rfl
            · rfl
            · dsimp only
              have hneW : (Wire.gate k : Wire n g) ≠ Wire.gate k' :=
                fun h ↦ hne (Wire.gate.inj h).symm
              rcases (mem_mulFrontier p m k').mp hk' with ⟨_, _, _, hwm, _⟩
              rw [gateQuotient_mul_ne p hneW hl,
                gateQuotient_eq_zero_of_not_hasRightPath p
                  (not_hasRightPath_of_varWeight_lt p hRlt hwm),
                mul_zero, zero_mul, zero_mul]
          rw [hmul_single, hadd_zero, add_zero]
          simp only [mulFrontierTerm, hl, gateQuotient_self, one_mul, gatePoly_mul p hl]

/-- Frontier decomposition of a gate quotient `[u : v]` at threshold `1 ≤ m ≤ |Var(u : v)|`:
for `1 ≤ m` and `m ≤ |\mathrm{Var}(u : v)|`, `[u : v]` decomposes along the `m`-frontier edges
relative
to `v`. -/
theorem gateQuotient_frontier_decomp {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) {u v : Wire n g} {m : ℕ}
    (hm : 1 ≤ m) (hu : m ≤ varWeight (snippedVarVec p u v)) :
    gateQuotient p u v =
      (∑ k ∈ mulFrontierRel p m v, mulFrontierRelTerm p u v k) +
        (∑ e ∈ addFrontierRel p m v, addFrontierRelTerm p u v e) := by
  classical
  suffices h : ∀ (r : ℕ) (u : Wire n g), u.toNat = r → m ≤ varWeight (snippedVarVec p u v) →
      gateQuotient p u v =
        (∑ k ∈ mulFrontierRel p m v, mulFrontierRelTerm p u v k) +
          (∑ e ∈ addFrontierRel p m v, addFrontierRelTerm p u v e) from h u.toNat u rfl hu
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro u hur huw
    have huv : u ≠ v := by
      intro heq; subst heq; rw [snippedVarVec_self, varWeight_zero] at huw; omega
    cases u with
    | input i =>
      rw [snippedVarVec_input, varWeight_zero] at huw
      omega
    | gate k =>
      rcases hl : lineGate (p.lines k) with c | ⟨w₀, w₁⟩ | ⟨wL, wR⟩
      · rw [snippedVarVec_const p hl, varWeight_zero] at huw
        omega
      · -- Case 2: u = w₀ + w₁
        have hlt := lineGate_add_toNat_lt p hl
        have hne_mul : ∀ k' ∈ mulFrontierRel p m v, (Wire.gate k : Wire n g) ≠ Wire.gate k' := by
          intro k' hk' heq
          have hk'eq : k = k' := Wire.gate.inj heq
          subst hk'eq
          rcases (mem_mulFrontierRel p m v k).mp hk' with ⟨_, _, hl', _, _⟩
          rw [hl] at hl'; cases hl'
        have hmul_split :
            ∑ k' ∈ mulFrontierRel p m v, mulFrontierRelTerm p (.gate k) v k' =
              (∑ k' ∈ mulFrontierRel p m v, mulFrontierRelTerm p w₀ v k') +
                (∑ k' ∈ mulFrontierRel p m v, mulFrontierRelTerm p w₁ v k') := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k' hk' ↦ ?_
          simp only [mulFrontierRelTerm]
          rcases hl' : lineGate (p.lines k') with _ | ⟨_, _⟩ | ⟨aL, aR⟩
          · simp
          · simp
          · dsimp only
            rw [gateQuotient_add_ne p (hne_mul k' hk') hl, add_mul, add_mul]
        have hadd_ne : ∀ e ∈ addFrontierRel p m v, e.1 ≠ k →
            addFrontierRelTerm p (.gate k) v e =
              addFrontierRelTerm p w₀ v e + addFrontierRelTerm p w₁ v e := by
          intro e _ hne
          simp only [addFrontierRelTerm]
          rcases hl' : lineGate (p.lines e.1) with _ | ⟨a₀, a₁⟩ | ⟨_, _⟩
          · simp
          · dsimp only
            rw [gateQuotient_add_ne p (fun h ↦ hne (Wire.gate.inj h).symm) hl, add_mul]
          · simp
        have hzero_self : ∀ (u' : Wire n g), u'.toNat < (Wire.gate k : Wire n g).toNat →
            gateQuotient p u' (.gate k) = 0 := fun u' hlt' ↦
          gateQuotient_eq_zero_of_not_hasRightPath p fun hr ↦ by
            rcases (hasRightPath_iff p u' (.gate k)).mp hr with ⟨T⟩
            have := T.toNat_le; omega
        have hadd_eq : ∀ (j : Fin 2),
            (if (k, j) ∈ addFrontierRel p m v then addFrontierRelTerm p (.gate k) v (k, j)
             else 0) =
              if varWeight (snippedVarVec p (if j = 0 then w₀ else w₁) v) < m then
                gateQuotient p (if j = 0 then w₀ else w₁) v
              else 0 := by
          intro j
          by_cases hj : varWeight (snippedVarVec p (if j = 0 then w₀ else w₁) v) < m
          · have hmem : (k, j) ∈ addFrontierRel p m v :=
              (mem_addFrontierRel p m v (k, j)).mpr ⟨w₀, w₁, hl, huw, hj⟩
            simp [hmem, hj, addFrontierRelTerm, hl]
          · have hmem : (k, j) ∉ addFrontierRel p m v := by
              intro hmem
              rcases (mem_addFrontierRel p m v (k, j)).mp hmem with ⟨a₀, a₁, hl', _, hlt'⟩
              rw [hl] at hl'; cases hl'; exact hj hlt'
            simp [hmem, hj]
        have hadd_split :
            ∑ e ∈ addFrontierRel p m v, addFrontierRelTerm p (.gate k) v e =
              (∑ e ∈ addFrontierRel p m v, addFrontierRelTerm p w₀ v e) +
                (∑ e ∈ addFrontierRel p m v, addFrontierRelTerm p w₁ v e) +
                (if varWeight (snippedVarVec p w₀ v) < m then gateQuotient p w₀ v else 0) +
                (if varWeight (snippedVarVec p w₁ v) < m then gateQuotient p w₁ v else 0) := by
          let S_ne := (addFrontierRel p m v).filter fun e ↦ e.1 ≠ k
          let S_eq := (addFrontierRel p m v).filter fun e ↦ e.1 = k
          have hpart : ∀ f : Fin g × Fin 2 → MvPolynomial (Fin n) K,
              ∑ e ∈ addFrontierRel p m v, f e = (∑ e ∈ S_ne, f e) + (∑ e ∈ S_eq, f e) := fun f ↦ by
            simpa [S_ne, S_eq] using (Finset.sum_filter_add_sum_filter_not (addFrontierRel p m v)
              (fun e ↦ e.1 ≠ k) f).symm
          have hEq0 : ∑ e ∈ S_eq, addFrontierRelTerm p w₀ v e = 0 :=
            Finset.sum_eq_zero fun e he ↦ by
              have hk' : e.1 = k := (Finset.mem_filter.mp he).2
              simp only [addFrontierRelTerm, hk', hl, hzero_self w₀ hlt.1, zero_mul]
          have hEq1 : ∑ e ∈ S_eq, addFrontierRelTerm p w₁ v e = 0 :=
            Finset.sum_eq_zero fun e he ↦ by
              have hk' : e.1 = k := (Finset.mem_filter.mp he).2
              simp only [addFrontierRelTerm, hk', hl, hzero_self w₁ hlt.2, zero_mul]
          have hSne : ∑ e ∈ S_ne, addFrontierRelTerm p (.gate k) v e =
              (∑ e ∈ S_ne, addFrontierRelTerm p w₀ v e) +
                (∑ e ∈ S_ne, addFrontierRelTerm p w₁ v e) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun e he ↦
              hadd_ne e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
          have hSeq : ∑ e ∈ S_eq, addFrontierRelTerm p (.gate k) v e =
              (if varWeight (snippedVarVec p w₀ v) < m then gateQuotient p w₀ v else 0) +
                (if varWeight (snippedVarVec p w₁ v) < m then gateQuotient p w₁ v else 0) := by
            have hsub : S_eq = ({(k, 0), (k, 1)} : Finset (Fin g × Fin 2)).filter
                (fun e ↦ e ∈ addFrontierRel p m v) := by
              ext ⟨k', j⟩
              simp only [S_eq, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                Prod.mk.injEq]
              constructor
              · rintro ⟨hmem, rfl⟩
                refine ⟨?_, hmem⟩
                fin_cases j <;> simp
              · rintro ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hmem⟩ <;> exact ⟨hmem, rfl⟩
            have hpair : ((k, (0 : Fin 2)) : Fin g × Fin 2) ≠ (k, 1) := by
              intro h
              have h2 : (0 : Fin 2) = 1 := (Prod.mk.inj h).2
              exact absurd h2 (by decide)
            rw [hsub, Finset.sum_filter, Finset.sum_pair hpair]
            have h0 := hadd_eq 0
            have h1 := hadd_eq 1
            have h10 : (1 : Fin 2) ≠ 0 := by decide
            simp only [↓reduceIte] at h0
            simp only [h10, ↓reduceIte] at h1
            rw [h0, h1]
          rw [hpart (addFrontierRelTerm p (.gate k) v), hpart (addFrontierRelTerm p w₀ v),
            hpart (addFrontierRelTerm p w₁ v), hEq0, hEq1, add_zero, add_zero, hSne, hSeq]
          ring
        have hchild : ∀ (w : Wire n g), w.toNat < (Wire.gate k : Wire n g).toNat →
            (∑ k' ∈ mulFrontierRel p m v, mulFrontierRelTerm p w v k') +
              (∑ e ∈ addFrontierRel p m v, addFrontierRelTerm p w v e) +
              (if varWeight (snippedVarVec p w v) < m then gateQuotient p w v else 0) =
            gateQuotient p w v := by
          intro w hwlt
          by_cases hwm : varWeight (snippedVarVec p w v) < m
          · have hm0 : ∑ k' ∈ mulFrontierRel p m v, mulFrontierRelTerm p w v k' = 0 :=
              Finset.sum_eq_zero fun k' hk' ↦ by
                simp only [mulFrontierRelTerm]
                rcases hl' : lineGate (p.lines k') with _ | ⟨_, _⟩ | ⟨aL, aR⟩
                · rfl
                · rfl
                · dsimp only
                  rcases (mem_mulFrontierRel p m v k').mp hk' with ⟨_, _, _, hwk', _⟩
                  rw [gateQuotient_eq_zero_of_not_hasRightPath p
                    (not_hasRightPath_of_snippedVarWeight_lt p hwm hwk'), zero_mul, zero_mul]
            have ha0 : ∑ e ∈ addFrontierRel p m v, addFrontierRelTerm p w v e = 0 :=
              Finset.sum_eq_zero fun e he ↦ by
                simp only [addFrontierRelTerm]
                rcases hl' : lineGate (p.lines e.1) with _ | ⟨a₀, a₁⟩ | ⟨_, _⟩
                · rfl
                · dsimp only
                  rcases (mem_addFrontierRel p m v e).mp he with ⟨_, _, _, hwk', _⟩
                  rw [gateQuotient_eq_zero_of_not_hasRightPath p
                    (not_hasRightPath_of_snippedVarWeight_lt p hwm hwk'), zero_mul]
                · rfl
            simp [hm0, ha0, hwm]
          · have hge : m ≤ varWeight (snippedVarVec p w v) := Nat.le_of_not_lt hwm
            simp only [hwm, ↓reduceIte, add_zero]
            exact (ih w.toNat (hur ▸ hwlt) w rfl hge).symm
        have hc0 := hchild w₀ hlt.1
        have hc1 := hchild w₁ hlt.2
        rw [gateQuotient_add_ne p huv hl, ← hc0, ← hc1, hmul_split, hadd_split]
        ring
      · -- Case 1: u = wL × wR
        have hlt := lineGate_mul_toNat_lt p hl
        by_cases hR : m ≤ varWeight (snippedVarVec p wR v)
        · have hne_mul : ∀ k' ∈ mulFrontierRel p m v, (Wire.gate k : Wire n g) ≠ Wire.gate k' := by
            intro k' hk' heq
            have hk'eq : k = k' := Wire.gate.inj heq
            subst hk'eq
            rcases (mem_mulFrontierRel p m v k).mp hk' with ⟨_, _, hl', _, hR'⟩
            rw [hl] at hl'; cases hl'; omega
          have hne_add : ∀ e ∈ addFrontierRel p m v, (Wire.gate k : Wire n g) ≠ Wire.gate e.1 := by
            intro e he heq
            have hk'eq : k = e.1 := Wire.gate.inj heq
            rcases (mem_addFrontierRel p m v e).mp he with ⟨_, _, hl', _, _⟩
            rw [← hk'eq, hl] at hl'; cases hl'
          have hmul_eq : ∑ k' ∈ mulFrontierRel p m v, mulFrontierRelTerm p (.gate k) v k' =
              gatePoly p wL * ∑ k' ∈ mulFrontierRel p m v, mulFrontierRelTerm p wR v k' := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k' hk' ↦ ?_
            simp only [mulFrontierRelTerm]
            rcases hl' : lineGate (p.lines k') with _ | ⟨_, _⟩ | ⟨aL, aR⟩
            · simp
            · simp
            · rw [gateQuotient_mul_ne p (hne_mul k' hk') hl]; ring
          have hadd_eq : ∑ e ∈ addFrontierRel p m v, addFrontierRelTerm p (.gate k) v e =
              gatePoly p wL * ∑ e ∈ addFrontierRel p m v, addFrontierRelTerm p wR v e := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e he ↦ ?_
            simp only [addFrontierRelTerm]
            rcases hl' : lineGate (p.lines e.1) with _ | ⟨a₀, a₁⟩ | ⟨_, _⟩
            · simp
            · rw [gateQuotient_mul_ne p (hne_add e he) hl]; ring
            · simp
          rw [gateQuotient_mul_ne p huv hl, ih wR.toNat (hur ▸ hlt.2) wR rfl hR,
            hmul_eq, hadd_eq, mul_add]
        · have hRlt : varWeight (snippedVarVec p wR v) < m := Nat.lt_of_not_le hR
          have hkmem : k ∈ mulFrontierRel p m v :=
            (mem_mulFrontierRel p m v k).mpr ⟨wL, wR, hl, huw, hRlt⟩
          have hadd_zero : ∑ e ∈ addFrontierRel p m v, addFrontierRelTerm p (.gate k) v e = 0 :=
            Finset.sum_eq_zero fun e he ↦ by
              simp only [addFrontierRelTerm]
              rcases hl' : lineGate (p.lines e.1) with _ | ⟨a₀, a₁⟩ | ⟨_, _⟩
              · rfl
              · dsimp only
                have hne : (Wire.gate k : Wire n g) ≠ Wire.gate e.1 := fun h ↦ by
                  have h' := Wire.gate.inj h; rw [← h', hl] at hl'; cases hl'
                rcases (mem_addFrontierRel p m v e).mp he with ⟨_, _, _, hwm, _⟩
                rw [gateQuotient_mul_ne p hne hl,
                  gateQuotient_eq_zero_of_not_hasRightPath p
                    (not_hasRightPath_of_snippedVarWeight_lt p hRlt hwm),
                  mul_zero, zero_mul]
              · rfl
          have hmul_single : ∑ k' ∈ mulFrontierRel p m v, mulFrontierRelTerm p (.gate k) v k' =
              mulFrontierRelTerm p (.gate k) v k := by
            refine Finset.sum_eq_single k (fun k' hk' hne ↦ ?_) (fun hk' ↦ absurd hkmem hk')
            simp only [mulFrontierRelTerm]
            rcases hl' : lineGate (p.lines k') with _ | ⟨_, _⟩ | ⟨aL, aR⟩
            · rfl
            · rfl
            · dsimp only
              have hneW : (Wire.gate k : Wire n g) ≠ Wire.gate k' :=
                fun h ↦ hne (Wire.gate.inj h).symm
              rcases (mem_mulFrontierRel p m v k').mp hk' with ⟨_, _, _, hwm, _⟩
              rw [gateQuotient_mul_ne p hneW hl,
                gateQuotient_eq_zero_of_not_hasRightPath p
                  (not_hasRightPath_of_snippedVarWeight_lt p hRlt hwm),
                mul_zero, zero_mul, zero_mul]
          rw [hmul_single, hadd_zero, add_zero]
          simp only [mulFrontierRelTerm, hl, gateQuotient_self, one_mul,
            gateQuotient_mul_ne p huv hl]

/-- Filtered version of `(4.1)` keeping only frontier gates reachable on a rightmost path from
`u`. -/
theorem gatePoly_frontier_decomp_rightPath {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) {u : Wire n g} {m : ℕ}
    (hm : 2 ≤ m) (hu : m ≤ varWeight (arithVarVec p u)) :
    gatePoly p u =
      (∑ k ∈ (mulFrontier p m).filter (fun k ↦
          @decide (HasRightPath p u (.gate k)) (Classical.propDecidable _)),
        mulFrontierTerm p u k) +
      (∑ e ∈ (addFrontier p m).filter (fun e ↦
          @decide (HasRightPath p u (.gate e.1)) (Classical.propDecidable _)),
        addFrontierTerm p u e) := by
  classical
  rw [gatePoly_frontier_decomp p hm hu]
  congr 1
  · symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
    simp only [Finset.mem_filter, decide_eq_true_eq, not_and] at hk
    have hnr : ¬ HasRightPath p u (.gate k) := fun hr ↦ hk (by assumption) hr
    simp only [mulFrontierTerm]
    rcases lineGate (p.lines k) with _ | ⟨_, _⟩ | ⟨wL, wR⟩
    · rfl
    · rfl
    · simp only [gateQuotient_eq_zero_of_not_hasRightPath p hnr, zero_mul]
  · symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun e _ he ↦ ?_
    simp only [Finset.mem_filter, decide_eq_true_eq, not_and] at he
    have hnr : ¬ HasRightPath p u (.gate e.1) := fun hr ↦ he (by assumption) hr
    simp only [addFrontierTerm]
    rcases lineGate (p.lines e.1) with _ | ⟨w₀, w₁⟩ | ⟨_, _⟩
    · rfl
    · simp only [gateQuotient_eq_zero_of_not_hasRightPath p hnr, zero_mul]
    · rfl

/-- Filtered version of `(4.2)` keeping only frontier gates reachable on a rightmost path from
`u`. -/
theorem gateQuotient_frontier_decomp_rightPath {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) {u v : Wire n g} {m : ℕ}
    (hm : 1 ≤ m) (hu : m ≤ varWeight (snippedVarVec p u v)) :
    gateQuotient p u v =
      (∑ k ∈ (mulFrontierRel p m v).filter (fun k ↦
          @decide (HasRightPath p u (.gate k)) (Classical.propDecidable _)),
        mulFrontierRelTerm p u v k) +
      (∑ e ∈ (addFrontierRel p m v).filter (fun e ↦
          @decide (HasRightPath p u (.gate e.1)) (Classical.propDecidable _)),
        addFrontierRelTerm p u v e) := by
  classical
  rw [gateQuotient_frontier_decomp p hm hu]
  congr 1
  · symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
    simp only [Finset.mem_filter, decide_eq_true_eq, not_and] at hk
    have hnr : ¬ HasRightPath p u (.gate k) := fun hr ↦ hk (by assumption) hr
    simp only [mulFrontierRelTerm]
    rcases lineGate (p.lines k) with _ | ⟨_, _⟩ | ⟨wL, wR⟩
    · rfl
    · rfl
    · simp only [gateQuotient_eq_zero_of_not_hasRightPath p hnr, zero_mul]
  · symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun e _ he ↦ ?_
    simp only [Finset.mem_filter, decide_eq_true_eq, not_and] at he
    have hnr : ¬ HasRightPath p u (.gate e.1) := fun hr ↦ he (by assumption) hr
    simp only [addFrontierRelTerm]
    rcases lineGate (p.lines e.1) with _ | ⟨w₀, w₁⟩ | ⟨_, _⟩
    · rfl
    · simp only [gateQuotient_eq_zero_of_not_hasRightPath p hnr, zero_mul]
    · rfl

/-! ### Formalization-note witness counterexamples -/

end CslibFrontier.Circuits.Arithmetic.Multilinear
