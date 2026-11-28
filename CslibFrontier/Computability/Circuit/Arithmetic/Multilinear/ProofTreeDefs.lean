module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Multilinear.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Proof-Trees, Gate Quotients, and Frontier Edge Definitions

Defines unfolded proof-trees (`ProofTree`), `v`-snipped proof-trees (`SnippedProofTree`),
proof-tree syntactic degree vectors (`proofTreeVarVec`, `snippedVarVec`), gate quotients
(`gateQuotient`), and threshold frontier edge sets (`mulFrontier`, `addFrontier`,
`mulFrontierRel`, `addFrontierRel`) for binary arithmetic straight-line programs.

## Main definitions

* `CslibFrontier.Circuits.Arithmetic.Multilinear.ProofTree`,
  `CslibFrontier.Circuits.Arithmetic.Multilinear.SnippedProofTree`: unfolded proof-trees and
  `v`-snipped proof-trees.
* `CslibFrontier.Circuits.Arithmetic.Multilinear.proofTreeVarVec`,
  `CslibFrontier.Circuits.Arithmetic.Multilinear.snippedVarVec`: coordinatewise maximum variable
  degrees over proof-trees and snipped proof-trees.
* `CslibFrontier.Circuits.Arithmetic.Multilinear.HasRightPath`: existence of a `v`-snipped
  proof-tree rooted at `u`.
* `CslibFrontier.Circuits.Arithmetic.Multilinear.gateQuotient`: gate quotient polynomial `[u : v]`.
* `CslibFrontier.Circuits.Arithmetic.Multilinear.mulFrontier`,
  `CslibFrontier.Circuits.Arithmetic.Multilinear.addFrontier`,
  `CslibFrontier.Circuits.Arithmetic.Multilinear.mulFrontierRel`,
  `CslibFrontier.Circuits.Arithmetic.Multilinear.addFrontierRel`: $m$-frontier edges and
  $m$-frontier edges relative to `v`.
-/

public section

namespace CslibFrontier.Circuits.Arithmetic.Multilinear

open Cslib.Circuits MvPolynomial

/-! ### Proof-trees and snipped proof-trees -/

/-- Unfolded proof-tree rooted at wire `u` in a binary arithmetic program `p`
obtained by choosing one child at each addition gate and both children at each product gate. -/
inductive ProofTree {K : Type*} {n g : ℕ} (p : Program (arithSignature K) n g) :
    Wire n g → Type where
  /-- Leaf proof-tree at input variable `i`. -/
  | input (i : Fin n) : ProofTree p (.input i)
  /-- Leaf proof-tree at a constant gate `k`. -/
  | const (k : Fin g) (h : (lineGate (p.lines k)).isConst = true) : ProofTree p (.gate k)
  /-- Addition gate `k` taking its left child `w₀`. -/
  | addLeft (k : Fin g) (w₀ w₁ : Wire n g) (h : lineGate (p.lines k) = .add w₀ w₁)
      (child : ProofTree p w₀) : ProofTree p (.gate k)
  /-- Addition gate `k` taking its right child `w₁`. -/
  | addRight (k : Fin g) (w₀ w₁ : Wire n g) (h : lineGate (p.lines k) = .add w₀ w₁)
      (child : ProofTree p w₁) : ProofTree p (.gate k)
  /-- Multiplication gate `k` combining proof-trees for both children `wL` and `wR`. -/
  | mul (k : Fin g) (wL wR : Wire n g) (h : lineGate (p.lines k) = .mul wL wR)
      (left : ProofTree p wL) (right : ProofTree p wR) : ProofTree p (.gate k)

/-- A `v`-snipped proof-tree rooted at wire `u` in a binary arithmetic program `p`, obtained by
replacing `v` on the rightmost path by a leaf labelled `1`. -/
inductive SnippedProofTree {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) (v : Wire n g) : Wire n g → Type where
  /-- The trivial `v`-snipped proof-tree rooted at `v` itself (value `1`). -/
  | snip : SnippedProofTree p v v
  /-- Addition gate `k ≠ v` taking its left child `w₀`. -/
  | addLeft (k : Fin g) (hne : Wire.gate k ≠ v) (w₀ w₁ : Wire n g)
      (h : lineGate (p.lines k) = .add w₀ w₁)
      (child : SnippedProofTree p v w₀) : SnippedProofTree p v (.gate k)
  /-- Addition gate `k ≠ v` taking its right child `w₁`. -/
  | addRight (k : Fin g) (hne : Wire.gate k ≠ v) (w₀ w₁ : Wire n g)
      (h : lineGate (p.lines k) = .add w₀ w₁)
      (child : SnippedProofTree p v w₁) : SnippedProofTree p v (.gate k)
  /-- Multiplication gate `k ≠ v` with a full proof-tree on `wL` and a `v`-snipped proof-tree
  on its rightmost child `wR`. -/
  | mul (k : Fin g) (hne : Wire.gate k ≠ v) (wL wR : Wire n g)
      (h : lineGate (p.lines k) = .mul wL wR)
      (left : ProofTree p wL) (right : SnippedProofTree p v wR) :
      SnippedProofTree p v (.gate k)

/-- Monomial value of a proof-tree in `MvPolynomial (Fin n) K`. -/
noncomputable def ProofTree.value {K : Type*} [CommSemiring K] {n g : ℕ}
    {p : Program (arithSignature K) n g} : {u : Wire n g} → ProofTree p u → MvPolynomial (Fin n) K
  | _, .input i => X i
  | _, .const k _ =>
    match lineGate (p.lines k) with
    | .const c => C c
    | _ => 0
  | _, .addLeft _ _ _ _ child => child.value
  | _, .addRight _ _ _ _ child => child.value
  | _, .mul _ _ _ _ left right => left.value * right.value

/-- Value of an input proof-tree. -/
@[simp] theorem ProofTree.value_input {K : Type*} [CommSemiring K] {n g : ℕ}
    {p : Program (arithSignature K) n g} (i : Fin n) :
    (ProofTree.input (p := p) i).value = X i := by rfl

/-- Value of a constant proof-tree. -/
theorem ProofTree.value_const {K : Type*} [CommSemiring K] {n g : ℕ}
    {p : Program (arithSignature K) n g} {k : Fin g} {c : K}
    (hc : (lineGate (p.lines k)).isConst = true) (h : lineGate (p.lines k) = .const c) :
    (ProofTree.const k hc).value = C c := by
  simp [ProofTree.value, h]

/-- Value of an `addLeft` proof-tree. -/
@[simp] theorem ProofTree.value_addLeft {K : Type*} [CommSemiring K] {n g : ℕ}
    {p : Program (arithSignature K) n g} (k : Fin g) (w₀ w₁ : Wire n g)
    (h : lineGate (p.lines k) = .add w₀ w₁) (child : ProofTree p w₀) :
    (ProofTree.addLeft k w₀ w₁ h child).value = child.value := by rfl

/-- Value of an `addRight` proof-tree. -/
@[simp] theorem ProofTree.value_addRight {K : Type*} [CommSemiring K] {n g : ℕ}
    {p : Program (arithSignature K) n g} (k : Fin g) (w₀ w₁ : Wire n g)
    (h : lineGate (p.lines k) = .add w₀ w₁) (child : ProofTree p w₁) :
    (ProofTree.addRight k w₀ w₁ h child).value = child.value := by rfl

/-- Value of a `mul` proof-tree. -/
@[simp] theorem ProofTree.value_mul {K : Type*} [CommSemiring K] {n g : ℕ}
    {p : Program (arithSignature K) n g} (k : Fin g) (wL wR : Wire n g)
    (h : lineGate (p.lines k) = .mul wL wR) (left : ProofTree p wL) (right : ProofTree p wR) :
    (ProofTree.mul k wL wR h left right).value = left.value * right.value := by rfl

/-- Variable-degree vector of a proof-tree in `Fin n → ℕ`. -/
def ProofTree.degVec {K : Type*} {n g : ℕ} {p : Program (arithSignature K) n g} :
    {u : Wire n g} → ProofTree p u → (Fin n → ℕ)
  | _, .input i => fun j ↦ if i = j then 1 else 0
  | _, .const _ _ => 0
  | _, .addLeft _ _ _ _ child => child.degVec
  | _, .addRight _ _ _ _ child => child.degVec
  | _, .mul _ _ _ _ left right => left.degVec + right.degVec

/-- Degree vector of an input proof-tree. -/
@[simp] theorem ProofTree.degVec_input {K : Type*} {n g : ℕ}
    {p : Program (arithSignature K) n g} (i : Fin n) :
    (ProofTree.input (p := p) i).degVec = fun j ↦ if i = j then 1 else 0 := by rfl

/-- Degree vector of a constant proof-tree. -/
@[simp] theorem ProofTree.degVec_const {K : Type*} {n g : ℕ}
    {p : Program (arithSignature K) n g} (k : Fin g) (hc : (lineGate (p.lines k)).isConst = true) :
    (ProofTree.const k hc).degVec = 0 := by rfl

/-- Degree vector of an `addLeft` proof-tree. -/
@[simp] theorem ProofTree.degVec_addLeft {K : Type*} {n g : ℕ}
    {p : Program (arithSignature K) n g} (k : Fin g) (w₀ w₁ : Wire n g)
    (h : lineGate (p.lines k) = .add w₀ w₁) (child : ProofTree p w₀) :
    (ProofTree.addLeft k w₀ w₁ h child).degVec = child.degVec := by rfl

/-- Degree vector of an `addRight` proof-tree. -/
@[simp] theorem ProofTree.degVec_addRight {K : Type*} {n g : ℕ}
    {p : Program (arithSignature K) n g} (k : Fin g) (w₀ w₁ : Wire n g)
    (h : lineGate (p.lines k) = .add w₀ w₁) (child : ProofTree p w₁) :
    (ProofTree.addRight k w₀ w₁ h child).degVec = child.degVec := by rfl

/-- Degree vector of a `mul` proof-tree. -/
@[simp] theorem ProofTree.degVec_mul {K : Type*} {n g : ℕ}
    {p : Program (arithSignature K) n g} (k : Fin g) (wL wR : Wire n g)
    (h : lineGate (p.lines k) = .mul wL wR) (left : ProofTree p wL) (right : ProofTree p wR) :
    (ProofTree.mul k wL wR h left right).degVec = left.degVec + right.degVec := by rfl

/-- Monomial value of a `v`-snipped proof-tree in `MvPolynomial (Fin n) K`. -/
noncomputable def SnippedProofTree.value {K : Type*} [CommSemiring K] {n g : ℕ}
    {p : Program (arithSignature K) n g} {v : Wire n g} :
    {u : Wire n g} → SnippedProofTree p v u → MvPolynomial (Fin n) K
  | _, .snip => 1
  | _, .addLeft _ _ _ _ _ child => child.value
  | _, .addRight _ _ _ _ _ child => child.value
  | _, .mul _ _ _ _ _ left right => left.value * right.value

/-- Value of `.snip` is `1`. -/
@[simp] theorem SnippedProofTree.value_snip {K : Type*} [CommSemiring K] {n g : ℕ}
    {p : Program (arithSignature K) n g} {v : Wire n g} :
    (SnippedProofTree.snip (p := p) (v := v)).value = 1 := by rfl

/-- Value of an `addLeft` snipped proof-tree. -/
@[simp] theorem SnippedProofTree.value_addLeft {K : Type*} [CommSemiring K] {n g : ℕ}
    {p : Program (arithSignature K) n g} {v : Wire n g} (k : Fin g) (hne : Wire.gate k ≠ v)
    (w₀ w₁ : Wire n g) (h : lineGate (p.lines k) = .add w₀ w₁) (child : SnippedProofTree p v w₀) :
    (SnippedProofTree.addLeft k hne w₀ w₁ h child).value = child.value := by rfl

/-- Value of an `addRight` snipped proof-tree. -/
@[simp] theorem SnippedProofTree.value_addRight {K : Type*} [CommSemiring K] {n g : ℕ}
    {p : Program (arithSignature K) n g} {v : Wire n g} (k : Fin g) (hne : Wire.gate k ≠ v)
    (w₀ w₁ : Wire n g) (h : lineGate (p.lines k) = .add w₀ w₁) (child : SnippedProofTree p v w₁) :
    (SnippedProofTree.addRight k hne w₀ w₁ h child).value = child.value := by rfl

/-- Value of a `mul` snipped proof-tree. -/
@[simp] theorem SnippedProofTree.value_mul {K : Type*} [CommSemiring K] {n g : ℕ}
    {p : Program (arithSignature K) n g} {v : Wire n g} (k : Fin g) (hne : Wire.gate k ≠ v)
    (wL wR : Wire n g) (h : lineGate (p.lines k) = .mul wL wR)
    (left : ProofTree p wL) (right : SnippedProofTree p v wR) :
    (SnippedProofTree.mul k hne wL wR h left right).value = left.value * right.value := by rfl

/-- Variable-degree vector of a `v`-snipped proof-tree in `Fin n → ℕ`. -/
def SnippedProofTree.degVec {K : Type*} {n g : ℕ}
    {p : Program (arithSignature K) n g} {v : Wire n g} :
    {u : Wire n g} → SnippedProofTree p v u → (Fin n → ℕ)
  | _, .snip => 0
  | _, .addLeft _ _ _ _ _ child => child.degVec
  | _, .addRight _ _ _ _ _ child => child.degVec
  | _, .mul _ _ _ _ _ left right => left.degVec + right.degVec

/-- Degree vector of `.snip` is `0`. -/
@[simp] theorem SnippedProofTree.degVec_snip {K : Type*} {n g : ℕ}
    {p : Program (arithSignature K) n g} {v : Wire n g} :
    (SnippedProofTree.snip (p := p) (v := v)).degVec = 0 := by rfl

/-- Degree vector of an `addLeft` snipped proof-tree. -/
@[simp] theorem SnippedProofTree.degVec_addLeft {K : Type*} {n g : ℕ}
    {p : Program (arithSignature K) n g} {v : Wire n g} (k : Fin g) (hne : Wire.gate k ≠ v)
    (w₀ w₁ : Wire n g) (h : lineGate (p.lines k) = .add w₀ w₁) (child : SnippedProofTree p v w₀) :
    (SnippedProofTree.addLeft k hne w₀ w₁ h child).degVec = child.degVec := by rfl

/-- Degree vector of an `addRight` snipped proof-tree. -/
@[simp] theorem SnippedProofTree.degVec_addRight {K : Type*} {n g : ℕ}
    {p : Program (arithSignature K) n g} {v : Wire n g} (k : Fin g) (hne : Wire.gate k ≠ v)
    (w₀ w₁ : Wire n g) (h : lineGate (p.lines k) = .add w₀ w₁) (child : SnippedProofTree p v w₁) :
    (SnippedProofTree.addRight k hne w₀ w₁ h child).degVec = child.degVec := by rfl

/-- Degree vector of a `mul` snipped proof-tree. -/
@[simp] theorem SnippedProofTree.degVec_mul {K : Type*} {n g : ℕ}
    {p : Program (arithSignature K) n g} {v : Wire n g} (k : Fin g) (hne : Wire.gate k ≠ v)
    (wL wR : Wire n g) (h : lineGate (p.lines k) = .mul wL wR)
    (left : ProofTree p wL) (right : SnippedProofTree p v wR) :
    (SnippedProofTree.mul k hne wL wR h left right).degVec = left.degVec + right.degVec := by rfl

/-- Every wire in a binary arithmetic program has at least one proof-tree. -/
theorem nonempty_proofTree {K : Type*} {n g : ℕ} (p : Program (arithSignature K) n g)
    (u : Wire n g) : Nonempty (ProofTree p u) := by
  refine arith_wire_induction p (P := fun u ↦ Nonempty (ProofTree p u))
    (fun i ↦ ⟨.input i⟩) ?_ ?_ ?_ u
  · intro k c hl
    exact ⟨.const k (by rw [hl, ArithGate.isConst_const])⟩
  · intro k w₀ w₁ hl ih₀ _
    obtain ⟨T₀⟩ := ih₀
    exact ⟨.addLeft k w₀ w₁ hl T₀⟩
  · intro k wL wR hl ihL ihR
    obtain ⟨TL⟩ := ihL
    obtain ⟨TR⟩ := ihR
    exact ⟨.mul k wL wR hl TL TR⟩

/-- Equivalence decomposing `ProofTree p (.input i)` as `Unit`. -/
def proofTreeInputEquiv {K : Type*} {n g : ℕ} (p : Program (arithSignature K) n g)
    (i : Fin n) : ProofTree p (.input i) ≃ Unit where
  toFun _ := ()
  invFun _ := .input i
  left_inv T := by cases T; rfl
  right_inv _ := rfl

/-- Equivalence decomposing `ProofTree p (.gate k)` at a constant gate as `Unit`. -/
def proofTreeConstEquiv {K : Type*} {n g : ℕ} (p : Program (arithSignature K) n g)
    (k : Fin g) {c : K} (h : lineGate (p.lines k) = .const c) :
    ProofTree p (.gate k) ≃ Unit where
  toFun _ := ()
  invFun _ := .const k (by rw [h, ArithGate.isConst_const])
  left_inv T := by
    cases T with
    | const _ _ => rfl
    | addLeft _ _ _ h' _ => rw [h] at h'; cases h'
    | addRight _ _ _ h' _ => rw [h] at h'; cases h'
    | mul _ _ _ h' _ _ => rw [h] at h'; cases h'
  right_inv _ := rfl

/-- Equivalence decomposing `ProofTree p (.gate k)` at an addition gate into a sum of its
children's proof-trees. -/
def proofTreeAddEquiv {K : Type*} {n g : ℕ} (p : Program (arithSignature K) n g)
    (k : Fin g) {w₀ w₁ : Wire n g} (h : lineGate (p.lines k) = .add w₀ w₁) :
    ProofTree p (.gate k) ≃ ProofTree p w₀ ⊕ ProofTree p w₁ where
  toFun T := by
    cases T with
    | const _ hc => rw [h, ArithGate.isConst_add] at hc; cases hc
    | addLeft _ _ _ h' child =>
      exact Sum.inl ((ArithGate.add.inj (h'.symm.trans h)).1 ▸ child)
    | addRight _ _ _ h' child =>
      exact Sum.inr ((ArithGate.add.inj (h'.symm.trans h)).2 ▸ child)
    | mul _ _ _ h' _ _ => rw [h] at h'; cases h'
  invFun
    | .inl child => .addLeft k w₀ w₁ h child
    | .inr child => .addRight k w₀ w₁ h child
  left_inv T := by
    cases T with
    | const _ hc => rw [h, ArithGate.isConst_add] at hc; cases hc
    | addLeft _ w₀' w₁' h' child =>
      have heq := h'.symm.trans h
      cases heq
      rfl
    | addRight _ w₀' w₁' h' child =>
      have heq := h'.symm.trans h
      cases heq
      rfl
    | mul _ _ _ h' _ _ => rw [h] at h'; cases h'
  right_inv x := by cases x <;> rfl

/-- Evaluation of `proofTreeAddEquiv` on `.addLeft`. -/
@[simp] theorem proofTreeAddEquiv_addLeft {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) (k : Fin g) {w₀ w₁ : Wire n g}
    (h : lineGate (p.lines k) = .add w₀ w₁) (child : ProofTree p w₀) :
    proofTreeAddEquiv p k h (.addLeft k w₀ w₁ h child) = Sum.inl child := by rfl

/-- Evaluation of `proofTreeAddEquiv` on `.addRight`. -/
@[simp] theorem proofTreeAddEquiv_addRight {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) (k : Fin g) {w₀ w₁ : Wire n g}
    (h : lineGate (p.lines k) = .add w₀ w₁) (child : ProofTree p w₁) :
    proofTreeAddEquiv p k h (.addRight k w₀ w₁ h child) = Sum.inr child := by rfl

/-- Equivalence decomposing `ProofTree p (.gate k)` at a multiplication gate into pairs of its
children's proof-trees. -/
def proofTreeMulEquiv {K : Type*} {n g : ℕ} (p : Program (arithSignature K) n g)
    (k : Fin g) {wL wR : Wire n g} (h : lineGate (p.lines k) = .mul wL wR) :
    ProofTree p (.gate k) ≃ ProofTree p wL × ProofTree p wR where
  toFun T := by
    cases T with
    | const _ hc => rw [h, ArithGate.isConst_mul] at hc; cases hc
    | addLeft _ _ _ h' _ => rw [h] at h'; cases h'
    | addRight _ _ _ h' _ => rw [h] at h'; cases h'
    | mul _ _ _ h' left right =>
      exact ((ArithGate.mul.inj (h'.symm.trans h)).1 ▸ left,
        (ArithGate.mul.inj (h'.symm.trans h)).2 ▸ right)
  invFun x := .mul k wL wR h x.1 x.2
  left_inv T := by
    cases T with
    | const _ hc => rw [h, ArithGate.isConst_mul] at hc; cases hc
    | addLeft _ _ _ h' _ => rw [h] at h'; cases h'
    | addRight _ _ _ h' _ => rw [h] at h'; cases h'
    | mul _ _ _ h' _ _ =>
      have heq := h'.symm.trans h
      cases heq
      rfl
  right_inv _ := rfl

/-- Evaluation of `proofTreeMulEquiv` on `.mul`. -/
@[simp] theorem proofTreeMulEquiv_mul {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) (k : Fin g) {wL wR : Wire n g}
    (h : lineGate (p.lines k) = .mul wL wR) (left : ProofTree p wL) (right : ProofTree p wR) :
    proofTreeMulEquiv p k h (.mul k wL wR h left right) = (left, right) := by rfl

/-- Every wire has finitely many unfolded proof-trees. -/
noncomputable instance instFintypeProofTree {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) (u : Wire n g) : Fintype (ProofTree p u) :=
  match u with
  | .input i => Fintype.ofEquiv Unit (proofTreeInputEquiv p i).symm
  | .gate k =>
    match hl : lineGate (p.lines k) with
    | .const _ => Fintype.ofEquiv Unit (proofTreeConstEquiv p k hl).symm
    | .add w₀ w₁ =>
      have hlt : w₀.toNat < n + k.val ∧ w₁.toNat < n + k.val := by
        simpa [Wire.toNat_gate] using lineGate_add_toNat_lt p hl
      let _ : Fintype (ProofTree p w₀) := instFintypeProofTree p w₀
      let _ : Fintype (ProofTree p w₁) := instFintypeProofTree p w₁
      Fintype.ofEquiv _ (proofTreeAddEquiv p k hl).symm
    | .mul wL wR =>
      have hlt : wL.toNat < n + k.val ∧ wR.toNat < n + k.val := by
        simpa [Wire.toNat_gate] using lineGate_mul_toNat_lt p hl
      let _ : Fintype (ProofTree p wL) := instFintypeProofTree p wL
      let _ : Fintype (ProofTree p wR) := instFintypeProofTree p wR
      Fintype.ofEquiv _ (proofTreeMulEquiv p k hl).symm
termination_by u.toNat
decreasing_by all_goals (simp only [Wire.toNat_gate]; omega)

/-- Equivalence showing `SnippedProofTree p v v` has a unique inhabitant `.snip`. -/
def snippedProofTreeSelfEquiv {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) (v : Wire n g) :
    SnippedProofTree p v v ≃ Unit where
  toFun _ := ()
  invFun _ := .snip
  left_inv T := by
    cases T with
    | snip => rfl
    | addLeft _ hne _ _ _ _ => exact absurd rfl hne
    | addRight _ hne _ _ _ _ => exact absurd rfl hne
    | mul _ hne _ _ _ _ _ => exact absurd rfl hne
  right_inv _ := rfl

/-- Equivalence showing `SnippedProofTree p v (.input i)` is empty when `.input i ≠ v`. -/
def snippedProofTreeInputNeEquiv {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) {v : Wire n g} {i : Fin n} (hne : Wire.input i ≠ v) :
    SnippedProofTree p v (.input i) ≃ Empty where
  toFun T := by cases T; exact absurd rfl hne
  invFun x := x.elim
  left_inv T := by cases T; exact absurd rfl hne
  right_inv x := x.elim

/-- Equivalence showing `SnippedProofTree p v (.gate k)` is empty at a constant gate `≠ v`. -/
def snippedProofTreeConstNeEquiv {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) {v : Wire n g} (k : Fin g) (hne : Wire.gate k ≠ v)
    {c : K} (h : lineGate (p.lines k) = .const c) :
    SnippedProofTree p v (.gate k) ≃ Empty where
  toFun T := by
    cases T with
    | snip => exact absurd rfl hne
    | addLeft _ _ _ _ h' _ => rw [h] at h'; cases h'
    | addRight _ _ _ _ h' _ => rw [h] at h'; cases h'
    | mul _ _ _ _ h' _ _ => rw [h] at h'; cases h'
  invFun x := x.elim
  left_inv T := by
    cases T with
    | snip => exact absurd rfl hne
    | addLeft _ _ _ _ h' _ => rw [h] at h'; cases h'
    | addRight _ _ _ _ h' _ => rw [h] at h'; cases h'
    | mul _ _ _ _ h' _ _ => rw [h] at h'; cases h'
  right_inv x := x.elim

/-- Equivalence decomposing `SnippedProofTree p v (.gate k)` at an addition gate `≠ v`. -/
def snippedProofTreeAddNeEquiv {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) {v : Wire n g} (k : Fin g) (hne : Wire.gate k ≠ v)
    {w₀ w₁ : Wire n g} (h : lineGate (p.lines k) = .add w₀ w₁) :
    SnippedProofTree p v (.gate k) ≃
      SnippedProofTree p v w₀ ⊕ SnippedProofTree p v w₁ where
  toFun T := by
    cases T with
    | snip => exact absurd rfl hne
    | addLeft _ _ _ _ h' child =>
      exact Sum.inl ((ArithGate.add.inj (h'.symm.trans h)).1 ▸ child)
    | addRight _ _ _ _ h' child =>
      exact Sum.inr ((ArithGate.add.inj (h'.symm.trans h)).2 ▸ child)
    | mul _ _ _ _ h' _ _ => rw [h] at h'; cases h'
  invFun
    | .inl child => .addLeft k hne w₀ w₁ h child
    | .inr child => .addRight k hne w₀ w₁ h child
  left_inv T := by
    cases T with
    | snip => exact absurd rfl hne
    | addLeft _ _ _ _ h' _ =>
      have heq := h'.symm.trans h
      cases heq
      rfl
    | addRight _ _ _ _ h' _ =>
      have heq := h'.symm.trans h
      cases heq
      rfl
    | mul _ _ _ _ h' _ _ => rw [h] at h'; cases h'
  right_inv x := by cases x <;> rfl

/-- Evaluation of `snippedProofTreeAddNeEquiv` on `.addLeft`. -/
@[simp] theorem snippedProofTreeAddNeEquiv_addLeft {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) {v : Wire n g} (k : Fin g) (hne : Wire.gate k ≠ v)
    {w₀ w₁ : Wire n g} (h : lineGate (p.lines k) = .add w₀ w₁) (child : SnippedProofTree p v w₀) :
    snippedProofTreeAddNeEquiv p k hne h (.addLeft k hne w₀ w₁ h child) = Sum.inl child := by rfl

/-- Evaluation of `snippedProofTreeAddNeEquiv` on `.addRight`. -/
@[simp] theorem snippedProofTreeAddNeEquiv_addRight {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) {v : Wire n g} (k : Fin g) (hne : Wire.gate k ≠ v)
    {w₀ w₁ : Wire n g} (h : lineGate (p.lines k) = .add w₀ w₁) (child : SnippedProofTree p v w₁) :
    snippedProofTreeAddNeEquiv p k hne h (.addRight k hne w₀ w₁ h child) = Sum.inr child := by rfl

/-- Equivalence decomposing `SnippedProofTree p v (.gate k)` at a multiplication gate `≠ v`. -/
def snippedProofTreeMulNeEquiv {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) {v : Wire n g} (k : Fin g) (hne : Wire.gate k ≠ v)
    {wL wR : Wire n g} (h : lineGate (p.lines k) = .mul wL wR) :
    SnippedProofTree p v (.gate k) ≃
      ProofTree p wL × SnippedProofTree p v wR where
  toFun T := by
    cases T with
    | snip => exact absurd rfl hne
    | addLeft _ _ _ _ h' _ => rw [h] at h'; cases h'
    | addRight _ _ _ _ h' _ => rw [h] at h'; cases h'
    | mul _ _ _ _ h' left right =>
      exact ((ArithGate.mul.inj (h'.symm.trans h)).1 ▸ left,
        (ArithGate.mul.inj (h'.symm.trans h)).2 ▸ right)
  invFun x := .mul k hne wL wR h x.1 x.2
  left_inv T := by
    cases T with
    | snip => exact absurd rfl hne
    | addLeft _ _ _ _ h' _ => rw [h] at h'; cases h'
    | addRight _ _ _ _ h' _ => rw [h] at h'; cases h'
    | mul _ _ _ _ h' _ _ =>
      have heq := h'.symm.trans h
      cases heq
      rfl
  right_inv _ := rfl

/-- Evaluation of `snippedProofTreeMulNeEquiv` on `.mul`. -/
@[simp] theorem snippedProofTreeMulNeEquiv_mul {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) {v : Wire n g} (k : Fin g) (hne : Wire.gate k ≠ v)
    {wL wR : Wire n g} (h : lineGate (p.lines k) = .mul wL wR)
    (left : ProofTree p wL) (right : SnippedProofTree p v wR) :
    snippedProofTreeMulNeEquiv p k hne h (.mul k hne wL wR h left right) = (left, right) := by rfl

/-- Every pair of wires has finitely many snipped proof-trees. -/
noncomputable instance instFintypeSnippedProofTree {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) (v u : Wire n g) :
    Fintype (SnippedProofTree p v u) :=
  if heq : u = v then
    heq.symm ▸ Fintype.ofEquiv Unit (snippedProofTreeSelfEquiv p v).symm
  else
    match u, heq with
    | .input _, hne => Fintype.ofEquiv Empty (snippedProofTreeInputNeEquiv p hne).symm
    | .gate k, hne =>
      match hl : lineGate (p.lines k) with
      | .const _ => Fintype.ofEquiv Empty (snippedProofTreeConstNeEquiv p k hne hl).symm
      | .add w₀ w₁ =>
        have hlt : w₀.toNat < n + k.val ∧ w₁.toNat < n + k.val := by
          simpa [Wire.toNat_gate] using lineGate_add_toNat_lt p hl
        let _ : Fintype (SnippedProofTree p v w₀) := instFintypeSnippedProofTree p v w₀
        let _ : Fintype (SnippedProofTree p v w₁) := instFintypeSnippedProofTree p v w₁
        Fintype.ofEquiv _ (snippedProofTreeAddNeEquiv p k hne hl).symm
      | .mul _ wR =>
        have hlt : wR.toNat < n + k.val := by
          simpa [Wire.toNat_gate] using (lineGate_mul_toNat_lt p hl).2
        let _ : Fintype (SnippedProofTree p v wR) := instFintypeSnippedProofTree p v wR
        Fintype.ofEquiv _ (snippedProofTreeMulNeEquiv p k hne hl).symm
termination_by u.toNat
decreasing_by all_goals (simp only [Wire.toNat_gate]; omega)

/-- The proof-tree definition of $\mathrm{Var}(u)$: coordinatewise maximum degree over all
proof-trees
rooted at `u`. -/
noncomputable def proofTreeVarVec {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) (u : Wire n g) : Fin n → ℕ :=
  fun i ↦ Finset.univ.sup fun T : ProofTree p u ↦ T.degVec i

/-- Coordinate value of `proofTreeVarVec`. -/
theorem proofTreeVarVec_apply {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) (u : Wire n g) (i : Fin n) :
    proofTreeVarVec p u i = Finset.univ.sup fun T : ProofTree p u ↦ T.degVec i := by rfl

/-- The proof-tree definition of $\mathrm{Var}(u : v)$: coordinatewise maximum degree over all
$v$-snipped proof-trees rooted at `u`, defaulting to `0` if none exist. -/
noncomputable def snippedVarVec {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) (u v : Wire n g) : Fin n → ℕ :=
  fun i ↦ Finset.univ.sup fun T : SnippedProofTree p v u ↦ T.degVec i

/-- Coordinate value of `snippedVarVec`. -/
theorem snippedVarVec_apply {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) (u v : Wire n g) (i : Fin n) :
    snippedVarVec p u v i = Finset.univ.sup fun T : SnippedProofTree p v u ↦ T.degVec i := by rfl

/-- Predicate asserting that `v` appears on the rightmost path of at least one proof-tree rooted
at `u`. -/
def HasRightPath {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) (u v : Wire n g) : Prop :=
  Nonempty (SnippedProofTree p v u)

/-- Characterization of `HasRightPath`. -/
theorem hasRightPath_iff {K : Type*} {n g : ℕ}
    (p : Program (arithSignature K) n g) (u v : Wire n g) :
    HasRightPath p u v ↔ Nonempty (SnippedProofTree p v u) := by rfl

/-! ### Gate quotients -/

/-- The gate quotient `[u : v]` of wire `u` with respect to wire `v`
defined recursively along right-hand children of multiplication gates. -/
noncomputable def gateQuotient {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) (u v : Wire n g) : MvPolynomial (Fin n) K :=
  if u = v then 1
  else
    match u with
    | .input _ => 0
    | .gate k =>
      match hl : lineGate (p.lines k) with
      | .const _ => 0
      | .add w₀ w₁ =>
        have hlt : w₀.toNat < n + k.val ∧ w₁.toNat < n + k.val := by
          simpa [Wire.toNat_gate] using lineGate_add_toNat_lt p hl
        gateQuotient p w₀ v + gateQuotient p w₁ v
      | .mul wL wR =>
        have hlt : wR.toNat < n + k.val := by
          simpa [Wire.toNat_gate] using (lineGate_mul_toNat_lt p hl).2
        gatePoly p wL * gateQuotient p wR v
termination_by u.toNat
decreasing_by all_goals (simp only [Wire.toNat_gate]; omega)

/-- `[v : v] = 1`. -/
@[simp] theorem gateQuotient_self {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) (v : Wire n g) :
    gateQuotient p v v = 1 := by
  rw [gateQuotient.eq_def]
  simp

/-- `[input i : v] = 0` whenever `input i ≠ v`. -/
theorem gateQuotient_input_ne {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) {i : Fin n} {v : Wire n g} (hne : Wire.input i ≠ v) :
    gateQuotient p (.input i) v = 0 := by
  rw [gateQuotient.eq_def]
  simp [hne]

/-- `[gate k : v] = 0` at a constant gate `k` whenever `gate k ≠ v`. -/
theorem gateQuotient_const_ne {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) {k : Fin g} {v : Wire n g} (hne : Wire.gate k ≠ v)
    {c : K} (h : lineGate (p.lines k) = .const c) :
    gateQuotient p (.gate k) v = 0 := by
  rw [gateQuotient.eq_def]
  simp only [hne, ↓reduceIte]
  split <;> rename_i h' <;> rw [h] at h' <;> cases h'

/-- `[u : v] = [w₀ : v] + [w₁ : v]` at an addition gate `u = w₀ + w₁` with `u ≠ v`. -/
theorem gateQuotient_add_ne {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) {k : Fin g} {v : Wire n g} (hne : Wire.gate k ≠ v)
    {w₀ w₁ : Wire n g} (h : lineGate (p.lines k) = .add w₀ w₁) :
    gateQuotient p (.gate k) v = gateQuotient p w₀ v + gateQuotient p w₁ v := by
  rw [gateQuotient.eq_def]
  simp only [hne, ↓reduceIte]
  split <;> rename_i h' <;> rw [h] at h' <;> cases h'
  rfl

/-- `[u : v] = [wL] * [wR : v]` at a multiplication gate `u = wL × wR` with `u ≠ v`. -/
theorem gateQuotient_mul_ne {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) n g) {k : Fin g} {v : Wire n g} (hne : Wire.gate k ≠ v)
    {wL wR : Wire n g} (h : lineGate (p.lines k) = .mul wL wR) :
    gateQuotient p (.gate k) v = gatePoly p wL * gateQuotient p wR v := by
  rw [gateQuotient.eq_def]
  simp only [hne, ↓reduceIte]
  split <;> rename_i h' <;> rw [h] at h' <;> cases h'
  rfl

/-! ### Frontier edges -/

/-- Multiplication $m$-frontier gates $\mathcal{F}_m^\times$: multiplication gates `w = wL × wR`
whose right edge satisfies $|\mathrm{Var}(w)| \ge m$ and $|\mathrm{Var}(wR)| < m$. -/
noncomputable def mulFrontier {K : Type*} {n g : ℕ} (p : Program (arithSignature K) n g) (m : ℕ) :
    Finset (Fin g) := by
  classical
  exact Finset.univ.filter fun k ↦
    match lineGate (p.lines k) with
    | .mul _ wR => m ≤ varWeight (arithVarVec p (.gate k)) ∧ varWeight (arithVarVec p wR) < m
    | _ => False

/-- Addition $m$-frontier edges $\mathcal{F}_m^+$: port-indexed edges `(w, j)` of addition gates
`w = w₀ + w₁` with $|\mathrm{Var}(w)| \ge m$ and $|\mathrm{Var}(w_j)| < m$. -/
noncomputable def addFrontier {K : Type*} {n g : ℕ} (p : Program (arithSignature K) n g) (m : ℕ) :
    Finset (Fin g × Fin 2) := by
  classical
  exact Finset.univ.filter fun e ↦
    match lineGate (p.lines e.1) with
    | .add w₀ w₁ =>
      m ≤ varWeight (arithVarVec p (.gate e.1)) ∧
        varWeight (arithVarVec p (if e.2 = 0 then w₀ else w₁)) < m
    | _ => False

/-- Multiplication $m$-frontier gates relative to `v`, $\mathcal{F}_{m,v}^\times$:
multiplication gates `w = wL × wR` with $|\mathrm{Var}(w : v)| \ge m$ and $|\mathrm{Var}(wR : v)| <
m$. -/
noncomputable def mulFrontierRel {K : Type*} {n g : ℕ} (p : Program (arithSignature K) n g)
    (m : ℕ) (v : Wire n g) : Finset (Fin g) := by
  classical
  exact Finset.univ.filter fun k ↦
    match lineGate (p.lines k) with
    | .mul _ wR =>
      m ≤ varWeight (snippedVarVec p (.gate k) v) ∧ varWeight (snippedVarVec p wR v) < m
    | _ => False

/-- Addition $m$-frontier edges relative to `v`, $\mathcal{F}_{m,v}^+$: port-indexed edges
`(w, j)` of addition gates `w = w₀ + w₁` with $|\mathrm{Var}(w : v)| \ge m$ and
$|\mathrm{Var}(w_j : v)| < m$. -/
noncomputable def addFrontierRel {K : Type*} {n g : ℕ} (p : Program (arithSignature K) n g)
    (m : ℕ) (v : Wire n g) : Finset (Fin g × Fin 2) := by
  classical
  exact Finset.univ.filter fun e ↦
    match lineGate (p.lines e.1) with
    | .add w₀ w₁ =>
      m ≤ varWeight (snippedVarVec p (.gate e.1) v) ∧
        varWeight (snippedVarVec p (if e.2 = 0 then w₀ else w₁) v) < m
    | _ => False

/-- Membership in `mulFrontier p m`. -/
theorem mem_mulFrontier {K : Type*} {n g : ℕ} (p : Program (arithSignature K) n g) (m : ℕ)
    (k : Fin g) :
    k ∈ mulFrontier p m ↔
      ∃ wL wR, lineGate (p.lines k) = .mul wL wR ∧
        m ≤ varWeight (arithVarVec p (.gate k)) ∧ varWeight (arithVarVec p wR) < m := by
  classical
  simp only [mulFrontier, Finset.mem_filter, Finset.mem_univ, true_and]
  cases h : lineGate (p.lines k) with
  | const _ => simp
  | add _ _ => simp
  | mul wL wR => simp

/-- Membership in `addFrontier p m`. -/
theorem mem_addFrontier {K : Type*} {n g : ℕ} (p : Program (arithSignature K) n g) (m : ℕ)
    (e : Fin g × Fin 2) :
    e ∈ addFrontier p m ↔
      ∃ w₀ w₁, lineGate (p.lines e.1) = .add w₀ w₁ ∧
        m ≤ varWeight (arithVarVec p (.gate e.1)) ∧
        varWeight (arithVarVec p (if e.2 = 0 then w₀ else w₁)) < m := by
  classical
  simp only [addFrontier, Finset.mem_filter, Finset.mem_univ, true_and]
  cases h : lineGate (p.lines e.1) with
  | const _ => simp
  | add w₀ w₁ => simp
  | mul _ _ => simp

/-- Membership in `mulFrontierRel p m v`. -/
theorem mem_mulFrontierRel {K : Type*} {n g : ℕ} (p : Program (arithSignature K) n g)
    (m : ℕ) (v : Wire n g) (k : Fin g) :
    k ∈ mulFrontierRel p m v ↔
      ∃ wL wR, lineGate (p.lines k) = .mul wL wR ∧
        m ≤ varWeight (snippedVarVec p (.gate k) v) ∧ varWeight (snippedVarVec p wR v) < m := by
  classical
  simp only [mulFrontierRel, Finset.mem_filter, Finset.mem_univ, true_and]
  cases h : lineGate (p.lines k) with
  | const _ => simp
  | add _ _ => simp
  | mul wL wR => simp

/-- Membership in `addFrontierRel p m v`. -/
theorem mem_addFrontierRel {K : Type*} {n g : ℕ} (p : Program (arithSignature K) n g)
    (m : ℕ) (v : Wire n g) (e : Fin g × Fin 2) :
    e ∈ addFrontierRel p m v ↔
      ∃ w₀ w₁, lineGate (p.lines e.1) = .add w₀ w₁ ∧
        m ≤ varWeight (snippedVarVec p (.gate e.1) v) ∧
        varWeight (snippedVarVec p (if e.2 = 0 then w₀ else w₁) v) < m := by
  classical
  simp only [addFrontierRel, Finset.mem_filter, Finset.mem_univ, true_and]
  cases h : lineGate (p.lines e.1) with
  | const _ => simp
  | add w₀ w₁ => simp
  | mul _ _ => simp

end CslibFrontier.Circuits.Arithmetic.Multilinear
