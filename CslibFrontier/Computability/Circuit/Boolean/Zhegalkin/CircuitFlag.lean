module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.Complexity
public import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.BoolANF
public import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.ExteriorAlgebra
public import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.QuadraticEquiv
import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.Decomposition
import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.Synthesis
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unrestricted Boolean Circuit Flags and Flag Normalization

Formalizes unrestricted XOR--AND circuit flags and flag-normalization primitives:

* The unrestricted XOR--AND circuit flag model `XorAndFlag n r` in `BoolANF (Fin n)` and its
  exact equivalence (`multiplicativeComplexity_le_iff_exists_flag`) with
  `Cslib.Circuits.Boolean.Zhegalkin.multiplicativeComplexity`.
* Target dimension `targetDim T V`, usefulness, and the one-gate dimension bound
  (`targetDim_sup_singleton_le`).
* First-entry replacement (`firstEntry_replacement`) and front-commutation of affine-factor
  gates (`commute_affine_gate_to_pos`).
* The model hierarchy (`IsQuadraticFlag`, `IsSigmaPiSigmaQuadratic`, `IsBilinearFlag`) and the
  circuit-level Boyar--Find quadratic-span corollary
  (`exists_decomposable_span_of_isQuadraticFlag`).
-/

public section

namespace CslibFrontier.Computability.Circuit.Boolean.Zhegalkin

open Finset BoolANF Cslib.Circuits Cslib.Circuits.Boolean.Zhegalkin

/-! ## Unrestricted XOR--AND circuit flags -/

section XorAndFlagModel

/-- Subspace spanned by affine functions `affSpace (Fin n)` and the first `j` entries of a
gate-output family `g : Fin r → BoolANF (Fin n)`. -/
def spanPrefix {n r : ℕ} (g : Fin r → BoolANF (Fin n)) (j : ℕ) :
    Submodule (ZMod 2) (BoolANF (Fin n)) :=
  affSpace (Fin n) ⊔ Submodule.span (ZMod 2) { f | ∃ k : Fin r, k.1 < j ∧ f = g k }

/-- At step `0`, `spanPrefix g 0` equals `affSpace (Fin n)`. -/
theorem spanPrefix_zero {n r : ℕ} (g : Fin r → BoolANF (Fin n)) :
    spanPrefix g 0 = affSpace (Fin n) := by
  have hempty : ({ f | ∃ k : Fin r, k.1 < 0 ∧ f = g k } : Set (BoolANF (Fin n))) = ∅ := by
    ext f; simp
  simp only [spanPrefix, hempty, Submodule.span_empty, sup_bot_eq]

/-- `affSpace (Fin n)` is contained in every prefix span. -/
theorem affSpace_le_spanPrefix {n r : ℕ} (g : Fin r → BoolANF (Fin n)) (j : ℕ) :
    affSpace (Fin n) ≤ spanPrefix g j :=
  le_sup_left

/-- `spanPrefix g` is monotone in the prefix length. -/
theorem spanPrefix_mono {n r : ℕ} (g : Fin r → BoolANF (Fin n)) {i j : ℕ} (hij : i ≤ j) :
    spanPrefix g i ≤ spanPrefix g j := by
  refine sup_le_sup_left (Submodule.span_mono ?_) _
  rintro f ⟨k, hk, rfl⟩
  exact ⟨k, lt_of_lt_of_le hk hij, rfl⟩

/-- Step relation `spanPrefix g (k + 1) = spanPrefix g k ⊔ span{g k}`. -/
theorem spanPrefix_succ {n r : ℕ} (g : Fin r → BoolANF (Fin n)) (k : Fin r) :
    spanPrefix g (k.1 + 1) = spanPrefix g k.1 ⊔ Submodule.span (ZMod 2) {g k} := by
  have hset : ({ f | ∃ i : Fin r, i.1 < k.1 + 1 ∧ f = g i } : Set (BoolANF (Fin n))) =
      { f | ∃ i : Fin r, i.1 < k.1 ∧ f = g i } ∪ {g k} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact Or.inl ⟨i, hlt, rfl⟩
      · exact Or.inr (congr_arg g (Fin.ext heq))
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
      · exact ⟨k, Nat.lt_succ_self _, rfl⟩
  simp only [spanPrefix, hset, Submodule.span_union, sup_assoc]

/-- Any entry `g k` with `k < j` belongs to `spanPrefix g j`. -/
theorem mem_spanPrefix_of_lt {n r : ℕ} (g : Fin r → BoolANF (Fin n)) {k : Fin r} {j : ℕ}
    (hkj : k.1 < j) : g k ∈ spanPrefix g j :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨k, hkj, rfl⟩)

/-- An unrestricted `r`-AND-gate XOR--AND circuit flag on `n` Boolean inputs, represented directly
in `BoolANF (Fin n)`. Each AND gate `k` multiplies two wires `left k` and `right k` lying in the
linear span of affine functions and the outputs of earlier AND gates `0, ..., k - 1`. -/
structure XorAndFlag (n r : ℕ) where
  /-- Left input wire to each AND gate. -/
  left : Fin r → BoolANF (Fin n)
  /-- Right input wire to each AND gate. -/
  right : Fin r → BoolANF (Fin n)
  /-- Causality of left gate inputs. -/
  left_mem : ∀ k : Fin r, left k ∈ spanPrefix (fun i ↦ left i * right i) k.1
  /-- Causality of right gate inputs. -/
  right_mem : ∀ k : Fin r, right k ∈ spanPrefix (fun i ↦ left i * right i) k.1

namespace XorAndFlag

/-- Output ANF of AND gate `k`. -/
def gateOut {n r : ℕ} (F : XorAndFlag n r) (k : Fin r) : BoolANF (Fin n) :=
  F.left k * F.right k

/-- Definitional equation for `XorAndFlag.gateOut` across module boundaries. -/
theorem gateOut_eq {n r : ℕ} (F : XorAndFlag n r) (k : Fin r) :
    F.gateOut k = F.left k * F.right k := by
  rfl

/-- Wire space `V_j` available after the first `j` AND gates. -/
def wireSpace {n r : ℕ} (F : XorAndFlag n r) (j : ℕ) :
    Submodule (ZMod 2) (BoolANF (Fin n)) :=
  spanPrefix F.gateOut j

/-- Final wire space `V_r` available after all `r` AND gates. -/
def finalSpace {n r : ℕ} (F : XorAndFlag n r) : Submodule (ZMod 2) (BoolANF (Fin n)) :=
  F.wireSpace r

/-- Definitional characterization of `finalSpace` across module boundaries. -/
theorem finalSpace_eq_wireSpace {n r : ℕ} (F : XorAndFlag n r) :
    F.finalSpace = F.wireSpace r := by
  rfl

/-- A flag `F` computes a vector-valued Boolean function `f : (Fin n → Bool) → Fin m → Bool`
when every output coordinate lies in its final wire space. -/
def Computes {n m r : ℕ} (F : XorAndFlag n r) (f : (Fin n → Bool) → Fin m → Bool) : Prop :=
  ∀ j : Fin m, evalBoolEquiv.symm (fun x ↦ f x j) ∈ F.finalSpace

/-- Characterization of `XorAndFlag.Computes` across module boundaries. -/
theorem computes_iff {n m r : ℕ} (F : XorAndFlag n r) (f : (Fin n → Bool) → Fin m → Bool) :
    F.Computes f ↔ ∀ j : Fin m, evalBoolEquiv.symm (fun x ↦ f x j) ∈ F.finalSpace := by
  rfl

/-- Initial wire space `V_0` is the affine space `Aff`. -/
@[simp] theorem wireSpace_zero {n r : ℕ} (F : XorAndFlag n r) :
    F.wireSpace 0 = affSpace (Fin n) :=
  spanPrefix_zero F.gateOut

/-- Every wire space contains the affine space. -/
theorem affSpace_le_wireSpace {n r : ℕ} (F : XorAndFlag n r) (j : ℕ) :
    affSpace (Fin n) ≤ F.wireSpace j :=
  affSpace_le_spanPrefix F.gateOut j

/-- Wire spaces form an increasing flag. -/
theorem wireSpace_mono {n r : ℕ} (F : XorAndFlag n r) {i j : ℕ} (hij : i ≤ j) :
    F.wireSpace i ≤ F.wireSpace j :=
  spanPrefix_mono F.gateOut hij

/-- Recursive step `V_{k+1} = V_k + ⟨g_k⟩`. -/
theorem wireSpace_succ {n r : ℕ} (F : XorAndFlag n r) (k : Fin r) :
    F.wireSpace (k.1 + 1) = F.wireSpace k.1 ⊔ Submodule.span (ZMod 2) {F.gateOut k} :=
  spanPrefix_succ F.gateOut k

/-- Gate `k` lies in `V_j` whenever `k < j`. -/
theorem gateOut_mem_wireSpace {n r : ℕ} (F : XorAndFlag n r) {k : Fin r} {j : ℕ}
    (hkj : k.1 < j) : F.gateOut k ∈ F.wireSpace j :=
  mem_spanPrefix_of_lt F.gateOut hkj

/-- Every gate output lies in the final wire space. -/
theorem gateOut_mem_finalSpace {n r : ℕ} (F : XorAndFlag n r) (k : Fin r) :
    F.gateOut k ∈ F.finalSpace :=
  F.gateOut_mem_wireSpace k.isLt

/-- Left gate input lies in `V_k`. -/
theorem left_mem_wireSpace {n r : ℕ} (F : XorAndFlag n r) (k : Fin r) :
    F.left k ∈ F.wireSpace k.1 :=
  F.left_mem k

/-- Right gate input lies in `V_k`. -/
theorem right_mem_wireSpace {n r : ℕ} (F : XorAndFlag n r) (k : Fin r) :
    F.right k ∈ F.wireSpace k.1 :=
  F.right_mem k

/-- Append one AND gate `(u, v)` with `u, v ∈ F.finalSpace` to an `r`-gate flag. -/
def snoc {n r : ℕ} (F : XorAndFlag n r) (u v : BoolANF (Fin n))
    (hu : u ∈ F.finalSpace) (hv : v ∈ F.finalSpace) : XorAndFlag n (r + 1) where
  left := fun i ↦ if h : i.1 < r then F.left ⟨i.1, h⟩ else u
  right := fun i ↦ if h : i.1 < r then F.right ⟨i.1, h⟩ else v
  left_mem k := by
    have hpre : ∀ j ≤ r,
        spanPrefix (fun i : Fin (r + 1) ↦
          (if h : i.1 < r then F.left ⟨i.1, h⟩ else u) *
          (if h : i.1 < r then F.right ⟨i.1, h⟩ else v)) j = F.wireSpace j := by
      intro j hj
      unfold wireSpace spanPrefix
      congr 2
      ext f
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hir : i.1 < r := lt_of_lt_of_le hi hj
        refine ⟨⟨i.1, hir⟩, hi, ?_⟩
        simp [hir, gateOut]
      · rintro ⟨i, hi, rfl⟩
        refine ⟨i.castSucc, hi, ?_⟩
        simp [i.isLt, gateOut]
    by_cases hkr : k.1 < r
    · simp only [hkr, ↓reduceDIte]
      rw [hpre k.1 (le_of_lt hkr)]
      exact F.left_mem ⟨k.1, hkr⟩
    · have hk : k.1 = r := by omega
      simp only [hkr, ↓reduceDIte]
      rw [hk, hpre r le_rfl]
      exact hu
  right_mem k := by
    have hpre : ∀ j ≤ r,
        spanPrefix (fun i : Fin (r + 1) ↦
          (if h : i.1 < r then F.left ⟨i.1, h⟩ else u) *
          (if h : i.1 < r then F.right ⟨i.1, h⟩ else v)) j = F.wireSpace j := by
      intro j hj
      unfold wireSpace spanPrefix
      congr 2
      ext f
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hir : i.1 < r := lt_of_lt_of_le hi hj
        refine ⟨⟨i.1, hir⟩, hi, ?_⟩
        simp [hir, gateOut]
      · rintro ⟨i, hi, rfl⟩
        refine ⟨i.castSucc, hi, ?_⟩
        simp [i.isLt, gateOut]
    by_cases hkr : k.1 < r
    · simp only [hkr, ↓reduceDIte]
      rw [hpre k.1 (le_of_lt hkr)]
      exact F.right_mem ⟨k.1, hkr⟩
    · have hk : k.1 = r := by omega
      simp only [hkr, ↓reduceDIte]
      rw [hk, hpre r le_rfl]
      exact hv

/-- Earlier gate outputs are unchanged by `snoc`. -/
theorem snoc_gateOut_castSucc {n r : ℕ} (F : XorAndFlag n r) (u v : BoolANF (Fin n))
    (hu : u ∈ F.finalSpace) (hv : v ∈ F.finalSpace) (i : Fin r) :
    (F.snoc u v hu hv).gateOut i.castSucc = F.gateOut i := by
  simp [snoc, gateOut, i.isLt]

/-- The final gate output of `F.snoc u v` is `u * v`. -/
theorem snoc_gateOut_last {n r : ℕ} (F : XorAndFlag n r) (u v : BoolANF (Fin n))
    (hu : u ∈ F.finalSpace) (hv : v ∈ F.finalSpace) :
    (F.snoc u v hu hv).gateOut (Fin.last r) = u * v := by
  simp [snoc, gateOut]

/-- Appending `(u, v)` extends `finalSpace` by `span{u * v}`. -/
theorem snoc_finalSpace {n r : ℕ} (F : XorAndFlag n r) (u v : BoolANF (Fin n))
    (hu : u ∈ F.finalSpace) (hv : v ∈ F.finalSpace) :
    (F.snoc u v hu hv).finalSpace = F.finalSpace ⊔ Submodule.span (ZMod 2) {u * v} := by
  have hpre : (F.snoc u v hu hv).wireSpace r = F.finalSpace := by
    unfold finalSpace wireSpace spanPrefix
    congr 2
    ext f
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i.1, hi⟩, hi, ?_⟩
      simp [snoc, gateOut, hi]
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i.castSucc, hi, (snoc_gateOut_castSucc F u v hu hv i).symm⟩
  have hsucc := (F.snoc u v hu hv).wireSpace_succ (Fin.last r)
  simp only [Fin.val_last, snoc_gateOut_last] at hsucc
  rw [finalSpace, hsucc, hpre]

/-- Pad an `r`-gate flag to `r' ≥ r` gates with dummy zero products, preserving `finalSpace`. -/
def pad {n r r' : ℕ} (F : XorAndFlag n r) (hrr' : r ≤ r') : XorAndFlag n r' where
  left := fun k ↦ if h : k.1 < r then F.left ⟨k.1, h⟩ else 0
  right := fun k ↦ if h : k.1 < r then F.right ⟨k.1, h⟩ else 0
  left_mem k := by
    by_cases hkr : k.1 < r
    · simp only [hkr, ↓reduceDIte]
      have hsub : F.wireSpace k.1 ≤
          spanPrefix (fun i : Fin r' ↦
            (if h : i.1 < r then F.left ⟨i.1, h⟩ else 0) *
            (if h : i.1 < r then F.right ⟨i.1, h⟩ else 0)) k.1 := by
        refine sup_le (affSpace_le_spanPrefix _ _) (Submodule.span_le.mpr ?_)
        rintro _ ⟨i, hi, rfl⟩
        have hmem := mem_spanPrefix_of_lt (r := r') (k := ⟨i.1, lt_of_lt_of_le i.isLt hrr'⟩)
          (j := k.1) (fun t : Fin r' ↦
            (if h : t.1 < r then F.left ⟨t.1, h⟩ else 0) *
            (if h : t.1 < r then F.right ⟨t.1, h⟩ else 0)) hi
        simpa [i.isLt, gateOut] using hmem
      exact hsub (F.left_mem ⟨k.1, hkr⟩)
    · simp only [hkr, ↓reduceDIte]; exact Submodule.zero_mem _
  right_mem k := by
    by_cases hkr : k.1 < r
    · simp only [hkr, ↓reduceDIte]
      have hsub : F.wireSpace k.1 ≤
          spanPrefix (fun i : Fin r' ↦
            (if h : i.1 < r then F.left ⟨i.1, h⟩ else 0) *
            (if h : i.1 < r then F.right ⟨i.1, h⟩ else 0)) k.1 := by
        refine sup_le (affSpace_le_spanPrefix _ _) (Submodule.span_le.mpr ?_)
        rintro _ ⟨i, hi, rfl⟩
        have hmem := mem_spanPrefix_of_lt (r := r') (k := ⟨i.1, lt_of_lt_of_le i.isLt hrr'⟩)
          (j := k.1) (fun t : Fin r' ↦
            (if h : t.1 < r then F.left ⟨t.1, h⟩ else 0) *
            (if h : t.1 < r then F.right ⟨t.1, h⟩ else 0)) hi
        simpa [i.isLt, gateOut] using hmem
      exact hsub (F.right_mem ⟨k.1, hkr⟩)
    · simp only [hkr, ↓reduceDIte]; exact Submodule.zero_mem _

/-- Padding a flag with zero gates preserves its final wire space. -/
theorem pad_finalSpace {n r r' : ℕ} (F : XorAndFlag n r) (hrr' : r ≤ r') :
    (F.pad hrr').finalSpace = F.finalSpace := by
  apply le_antisymm
  · refine sup_le (F.affSpace_le_wireSpace r) (Submodule.span_le.mpr ?_)
    rintro _ ⟨k, _, rfl⟩
    by_cases hkr : k.1 < r
    · have hgk : (F.pad hrr').gateOut k = F.gateOut ⟨k.1, hkr⟩ := by
        simp [pad, gateOut, hkr]
      rw [hgk]; exact F.gateOut_mem_finalSpace ⟨k.1, hkr⟩
    · have hgk : (F.pad hrr').gateOut k = 0 := by simp [pad, gateOut, hkr]
      rw [hgk]; exact Submodule.zero_mem _
  · refine sup_le ((F.pad hrr').affSpace_le_wireSpace r') (Submodule.span_le.mpr ?_)
    rintro _ ⟨k, _, rfl⟩
    have hgk : (F.pad hrr').gateOut ⟨k.1, lt_of_lt_of_le k.isLt hrr'⟩ = F.gateOut k := by
      simp [pad, gateOut, k.isLt]
    rw [← hgk]
    exact (F.pad hrr').gateOut_mem_finalSpace ⟨k.1, lt_of_lt_of_le k.isLt hrr'⟩

/-- Build a `ΣΠΣ` quadratic flag directly from `r` pairs of affine factors. -/
def ofAffineFactors {n r : ℕ} (u v : Fin r → BoolANF (Fin n))
    (hu : ∀ k, u k ∈ affSpace (Fin n)) (hv : ∀ k, v k ∈ affSpace (Fin n)) : XorAndFlag n r where
  left := u
  right := v
  left_mem k := affSpace_le_spanPrefix _ k.1 (hu k)
  right_mem k := affSpace_le_spanPrefix _ k.1 (hv k)

/-- Gate `k` of `ofAffineFactors u v` outputs `u k * v k`. -/
@[simp] theorem ofAffineFactors_gateOut {n r : ℕ} (u v : Fin r → BoolANF (Fin n))
    (hu : ∀ k, u k ∈ affSpace (Fin n)) (hv : ∀ k, v k ∈ affSpace (Fin n)) (k : Fin r) :
    (ofAffineFactors u v hu hv).gateOut k = u k * v k := by
  rfl

end XorAndFlag

/-! ## Equivalence with `Cslib.Circuits.Boolean.Zhegalkin.multiplicativeComplexity` -/

private theorem zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c; decide

private theorem evalBoolEquiv_symm_const_true (n : ℕ) :
    evalBoolEquiv.symm (fun _ : Fin n → Bool ↦ true) = (1 : BoolANF (Fin n)) := by
  apply evalBoolEquiv.injective
  rw [Equiv.apply_symm_apply]
  funext x
  rw [evalBoolEquiv_apply, evalBool_one]

private theorem evalBoolEquiv_symm_var (n : ℕ) (i : Fin n) :
    evalBoolEquiv.symm (fun x : Fin n → Bool ↦ x i) = var i := by
  apply evalBoolEquiv.injective
  rw [Equiv.apply_symm_apply]
  funext x
  rw [evalBoolEquiv_apply, evalBool_var]

private theorem evalBoolEquiv_symm_xor {n : ℕ} (f g : (Fin n → Bool) → Bool) :
    evalBoolEquiv.symm (fun x ↦ f x ^^ g x) =
      evalBoolEquiv.symm f + evalBoolEquiv.symm g := by
  apply evalBoolEquiv.injective
  rw [Equiv.apply_symm_apply]
  funext x
  rw [evalBoolEquiv_apply, evalBool_add, ← evalBoolEquiv_apply, ← evalBoolEquiv_apply,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem evalBoolEquiv_symm_and {n : ℕ} (f g : (Fin n → Bool) → Bool) :
    evalBoolEquiv.symm (fun x ↦ f x && g x) =
      evalBoolEquiv.symm f * evalBoolEquiv.symm g := by
  apply evalBoolEquiv.injective
  rw [Equiv.apply_symm_apply]
  funext x
  rw [evalBoolEquiv_apply, evalBool_mul, ← evalBoolEquiv_apply, ← evalBoolEquiv_apply,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem exists_flag_of_program {n g : ℕ} (p : Program signature n g) :
    ∃ F : XorAndFlag n (p.cost andCost),
      ∀ w : Wire n g,
        evalBoolEquiv.symm (fun x ↦ p.trace interpretation x w) ∈ F.finalSpace := by
  induction p with
  | empty =>
    refine ⟨{
      left := Fin.elim0
      right := Fin.elim0
      left_mem := fun k ↦ k.elim0
      right_mem := fun k ↦ k.elim0 }, ?_⟩
    intro w
    cases w with
    | input i =>
      have h : (fun x ↦ Program.empty.trace interpretation x (.input i)) = fun x ↦ x i := rfl
      rw [h, evalBoolEquiv_symm_var]
      exact XorAndFlag.affSpace_le_wireSpace _ 0 (var_mem_affSpace i)
    | gate j => exact j.elim0
  | gate q line ih =>
    obtain ⟨F, hF⟩ := ih
    rcases line with ⟨op, wires⟩
    cases op with
    | one =>
      have hcost : (q.gate ⟨Op.one, wires⟩).cost andCost = q.cost andCost := by simp
      refine ⟨hcost ▸ F, fun w ↦ ?_⟩
      cases hcost
      refine Wire.lastCases ?_ (fun w₀ ↦ ?_) w
      · have h : (fun x ↦ (q.gate ⟨Op.one, wires⟩).trace interpretation x (.gate (Fin.last _))) =
            fun _ ↦ true := by
          funext x
          change (q.gate ⟨Op.one, wires⟩).eval interpretation x (Fin.last _) = true
          rw [Program.eval_gate_last]; rfl
        rw [h, evalBoolEquiv_symm_const_true]
        exact F.affSpace_le_wireSpace _ one_mem_affSpace
      · have h : (fun x ↦ (q.gate ⟨Op.one, wires⟩).trace interpretation x w₀.castSucc) =
            fun x ↦ q.trace interpretation x w₀ := by
          funext x; exact Program.trace_gate_castSucc _ _ _ _ _
        rw [h]
        exact hF w₀
    | xor =>
      have hcost : (q.gate ⟨Op.xor, wires⟩).cost andCost = q.cost andCost := by simp
      refine ⟨hcost ▸ F, fun w ↦ ?_⟩
      cases hcost
      refine Wire.lastCases ?_ (fun w₀ ↦ ?_) w
      · have h : (fun x ↦ (q.gate ⟨Op.xor, wires⟩).trace interpretation x (.gate (Fin.last _))) =
            fun x ↦ q.trace interpretation x (wires 0) ^^ q.trace interpretation x (wires 1) := by
          funext x
          change (q.gate ⟨Op.xor, wires⟩).eval interpretation x (Fin.last _) = _
          rw [Program.eval_gate_last]; rfl
        rw [h, evalBoolEquiv_symm_xor]
        exact Submodule.add_mem _ (hF (wires 0)) (hF (wires 1))
      · have h : (fun x ↦ (q.gate ⟨Op.xor, wires⟩).trace interpretation x w₀.castSucc) =
            fun x ↦ q.trace interpretation x w₀ := by
          funext x; exact Program.trace_gate_castSucc _ _ _ _ _
        rw [h]
        exact hF w₀
    | and =>
      have hcost : (q.gate ⟨Op.and, wires⟩).cost andCost = q.cost andCost + 1 := by simp
      let u := evalBoolEquiv.symm (fun x ↦ q.trace interpretation x (wires 0))
      let v := evalBoolEquiv.symm (fun x ↦ q.trace interpretation x (wires 1))
      let F' := F.snoc u v (hF (wires 0)) (hF (wires 1))
      refine ⟨hcost ▸ F', fun w ↦ ?_⟩
      cases hcost
      refine Wire.lastCases ?_ (fun w₀ ↦ ?_) w
      · have h : (fun x ↦ (q.gate ⟨Op.and, wires⟩).trace interpretation x (.gate (Fin.last _))) =
            fun x ↦ q.trace interpretation x (wires 0) && q.trace interpretation x (wires 1) := by
          funext x
          change (q.gate ⟨Op.and, wires⟩).eval interpretation x (Fin.last _) = _
          rw [Program.eval_gate_last]; rfl
        rw [h, evalBoolEquiv_symm_and]
        have := F'.gateOut_mem_finalSpace (Fin.last _)
        simpa [F', XorAndFlag.snoc_gateOut_last, u, v] using this
      · have h : (fun x ↦ (q.gate ⟨Op.and, wires⟩).trace interpretation x w₀.castSucc) =
            fun x ↦ q.trace interpretation x w₀ := by
          funext x; exact Program.trace_gate_castSucc _ _ _ _ _
        rw [h]
        have hle : F.finalSpace ≤ F'.finalSpace := by
          rw [XorAndFlag.snoc_finalSpace]; exact le_sup_left
        exact hle (hF w₀)

private theorem exists_costSynth_of_mem_wireSpace {n r : ℕ} (F : XorAndFlag n r) (j : ℕ)
    {s : Set ((Fin n → Bool) → Bool)}
    (h0 : constZero n ∈ s) (h1 : constOne n ∈ s) (hin : inputs n ⊆ s)
    (hg : ∀ k : Fin r, k.1 < j → evalBool (F.gateOut k) ∈ s)
    {h : BoolANF (Fin n)} (hh : h ∈ F.wireSpace j) :
    ∃ a : ℕ, CostSynthesis interpretation andCost s {evalBool h} a 0 := by
  let P : BoolANF (Fin n) → Prop :=
    fun f ↦ ∃ a : ℕ, CostSynthesis interpretation andCost s {evalBool f} a 0
  have hP0 : P 0 := ⟨0, CostSynthesis.of_mem (by
    have h0eq : evalBool (0 : BoolANF (Fin n)) = constZero n := funext evalBool_zero
    rwa [h0eq])⟩
  have hPadd : ∀ {f₁ f₂}, P f₁ → P f₂ → P (f₁ + f₂) := by
    rintro f₁ f₂ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
    have hxor := add_two_of_mem (G := Bool) (I := interpretation) (w := andCost) (addOp := Op.xor)
      (s := s ∪ ({evalBool f₁} ∪ {evalBool f₂})) (f := evalBool f₁) (g := evalBool f₂)
      rfl (fun _ ↦ rfl) rfl (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
    refine ⟨(a₁ + a₂) + 1, ((ha₁.union ha₂).trans hxor).mono Set.Subset.rfl ?_ le_rfl (by omega)⟩
    rintro _ rfl
    apply Set.mem_singleton_iff.mpr
    funext x
    exact evalBool_add f₁ f₂ x
  have hPsmul : ∀ (c : ZMod 2) {f}, P f → P (c • f) := by
    intro c f hf
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simpa using hP0
    · simpa using hf
  have hPaff : ∀ f ∈ affSpace (Fin n), P f := by
    intro f hf
    rw [eq_const_add_linForm_of_mem_affSpace hf, linForm_eq_sum_var]
    refine hPadd (hPsmul _ ⟨0, CostSynthesis.of_mem (by
      have h1eq : evalBool (1 : BoolANF (Fin n)) = constOne n := funext evalBool_one
      rwa [h1eq])⟩) ?_
    refine Finset.induction_on (Finset.univ : Finset (Fin n)) (by simpa using hP0) ?_
    intro i S hi ihS
    rw [Finset.sum_insert hi]
    refine hPadd (hPsmul _ ⟨0, CostSynthesis.of_mem ?_⟩) ihS
    exact hin ⟨i, funext fun x ↦ (evalBool_var i x).symm⟩
  have hPspan : ∀ f ∈ Submodule.span (ZMod 2) { f | ∃ k : Fin r, k.1 < j ∧ f = F.gateOut k },
      P f := by
    intro f hf
    refine Submodule.span_induction ?_ hP0 (fun _ _ _ _ ↦ hPadd) (fun c _ _ ↦ hPsmul c) hf
    rintro _ ⟨k, hkj, rfl⟩
    exact ⟨0, CostSynthesis.of_mem (hg k hkj)⟩
  rcases Submodule.mem_sup.mp hh with ⟨f₁, hf₁, f₂, hf₂, rfl⟩
  exact hPadd (hPaff f₁ hf₁) (hPspan f₂ hf₂)

/-- **Exact Equivalence of Circuit Flag Model and Zhegalkin Multiplicative Complexity**:
an `n`-input `m`-output Boolean function `f` has `multiplicativeComplexity f ≤ r` (in the upstream
`Cslib.Circuits.Boolean.Zhegalkin` basis `{⊕, ∧, 1}`) if and only if there exists an `r`-AND-gate
`XorAndFlag n r` computing `f` in `BoolANF (Fin n)`. -/
theorem multiplicativeComplexity_le_iff_exists_flag {n m r : ℕ}
    {f : (Fin n → Bool) → Fin m → Bool} :
    multiplicativeComplexity f ≤ r ↔ ∃ F : XorAndFlag n r, F.Computes f := by
  rw [multiplicativeComplexity_le_iff]
  constructor
  · rintro ⟨c, hc, hcost⟩
    obtain ⟨F, hF⟩ := exists_flag_of_program c.program
    refine ⟨F.pad hcost, fun j ↦ ?_⟩
    rw [XorAndFlag.pad_finalSpace]
    have hfun : (fun x ↦ f x j) = fun x ↦ c.program.trace interpretation x (c.outputs j) := by
      funext x
      exact (congr_fun (hc x) j).symm
    rw [hfun]
    exact hF (c.outputs j)
  · rintro ⟨F, hF⟩
    let base : Set ((Fin n → Bool) → Bool) := inputs n ∪ {constZero n, constOne n}
    have hstage : ∀ j ≤ r,
        ∃ a : ℕ, CostSynthesis interpretation andCost base
          { g | ∃ k : Fin r, k.1 < j ∧ g = evalBool (F.gateOut k) } a j := by
      intro j hj
      induction j with
      | zero =>
        refine ⟨0, (CostSynthesis.of_subset (Set.empty_subset base)).mono Set.Subset.rfl ?_
          le_rfl le_rfl⟩
        rintro _ ⟨k, hk, _⟩; exact absurd hk (Nat.not_lt_zero _)
      | succ j ih =>
        obtain ⟨a, ha⟩ := ih (Nat.le_of_succ_le hj)
        let k : Fin r := ⟨j, hj⟩
        let s' := base ∪ { g | ∃ i : Fin r, i.1 < j ∧ g = evalBool (F.gateOut i) }
        have h0 : constZero n ∈ s' := Or.inl (Or.inr (Set.mem_insert _ _))
        have h1 : constOne n ∈ s' := Or.inl (Or.inr (Set.mem_insert_of_mem _ rfl))
        have hin : inputs n ⊆ s' := Set.subset_union_left.trans Set.subset_union_left
        have hg : ∀ i : Fin r, i.1 < j → evalBool (F.gateOut i) ∈ s' :=
          fun i hi ↦ Or.inr ⟨i, hi, rfl⟩
        obtain ⟨aL, haL⟩ := exists_costSynth_of_mem_wireSpace F j h0 h1 hin hg (F.left_mem k)
        obtain ⟨aR, haR⟩ := exists_costSynth_of_mem_wireSpace F j h0 h1 hin hg (F.right_mem k)
        let args : Fin (signature.Arity Op.and) → (Fin n → Bool) → Bool :=
          fun idx ↦ if idx.1 = 0 then evalBool (F.left k) else evalBool (F.right k)
        have hand : CostSynthesis interpretation andCost
            (s' ∪ ({evalBool (F.left k)} ∪ {evalBool (F.right k)}))
            {evalBool (F.gateOut k)} 1 1 := by
          have hg' := CostSynthesis.gate (I := interpretation) (w := andCost)
            (s := s' ∪ ({evalBool (F.left k)} ∪ {evalBool (F.right k)})) Op.and args fun idx ↦ by
              dsimp only [args]
              split_ifs
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
          refine hg'.mono Set.Subset.rfl ?_ le_rfl le_rfl
          rintro _ rfl
          apply Set.mem_singleton_iff.mpr
          funext x
          exact evalBool_mul (F.left k) (F.right k) x
        have hnew := (haL.union haR).trans hand
        have htot := ha.comp hnew
        refine ⟨a + ((aL + aR) + 1), htot.mono Set.Subset.rfl ?_ le_rfl (by omega)⟩
        rintro _ ⟨i, hi, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact Or.inl ⟨i, hlt, rfl⟩
        · have hik : i = k := Fin.ext heq
          exact Or.inr (Set.mem_singleton_iff.mpr (by rw [hik]))
    obtain ⟨aG, haG⟩ := hstage r le_rfl
    let sFinal := base ∪ { g | ∃ k : Fin r, k.1 < r ∧ g = evalBool (F.gateOut k) }
    have h0 : constZero n ∈ sFinal := Or.inl (Or.inr (Set.mem_insert _ _))
    have h1 : constOne n ∈ sFinal := Or.inl (Or.inr (Set.mem_insert_of_mem _ rfl))
    have hin : inputs n ⊆ sFinal := Set.subset_union_left.trans Set.subset_union_left
    have hg : ∀ k : Fin r, k.1 < r → evalBool (F.gateOut k) ∈ sFinal :=
      fun k hk ↦ Or.inr ⟨k, hk, rfl⟩
    have hout_each : ∀ j : Fin m,
        ∃ a : ℕ, CostSynthesis interpretation andCost sFinal {fun x ↦ f x j} a 0 := by
      intro j
      obtain ⟨a, ha⟩ := exists_costSynth_of_mem_wireSpace F r h0 h1 hin hg (hF j)
      refine ⟨a, ha.mono Set.Subset.rfl ?_ le_rfl le_rfl⟩
      rintro _ rfl
      apply Set.mem_singleton_iff.mpr
      funext x
      have h' := congr_fun (evalBoolEquiv.apply_symm_apply (fun x ↦ f x j)) x
      rw [evalBoolEquiv_apply] at h'
      exact h'.symm
    choose aOut haOut using hout_each
    have hOutAll : CostSynthesis interpretation andCost sFinal
        (Set.range (fun j x ↦ f x j)) (∑ j : Fin m, aOut j) 0 := by
      have hbi := CostSynthesis.biUnion (Finset.univ : Finset (Fin m))
        (fun j ↦ {fun x ↦ f x j}) aOut (fun _ ↦ 0) (fun j _ ↦ haOut j)
      refine hbi.mono Set.Subset.rfl ?_ le_rfl (by simp)
      rintro _ ⟨j, rfl⟩
      exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, rfl⟩
    have hAll : CostSynthesis interpretation andCost (inputs n)
        (Set.range (fun j x ↦ f x j)) (2 + (aG + ∑ j : Fin m, aOut j)) r := by
      have hstep := (synth_consts n).trans (haG.trans hOutAll)
      exact hstep.mono Set.Subset.rfl Set.Subset.rfl le_rfl (by omega)
    obtain ⟨c, hc, _, hcost⟩ := hAll.exists_circuit_outputs
    exact ⟨c, hc, hcost⟩

end XorAndFlagModel

/-! ## Target dimension, usefulness, and one-gate dimension bound -/

section TargetDimension

/-- Target dimension `d_T(V) = dim((V ∩ (Aff + T)) / Aff)`. -/
noncomputable def targetDim {n : ℕ}
    (T V : Submodule (ZMod 2) (BoolANF (Fin n))) : ℕ :=
  Module.finrank (ZMod 2)
    (↥(V ⊓ (affSpace (Fin n) ⊔ T)) ⧸
      (affSpace (Fin n)).comap (V ⊓ (affSpace (Fin n) ⊔ T)).subtype)

/-- An extension of `V` by `g` is useful (for target `T`) when `d_T(V + ⟨g⟩) = d_T(V) + 1`. -/
def IsUsefulExt {n : ℕ} (T V : Submodule (ZMod 2) (BoolANF (Fin n)))
    (g : BoolANF (Fin n)) : Prop :=
  targetDim T (V ⊔ Submodule.span (ZMod 2) {g}) = targetDim T V + 1

/-- Gate `k` of flag `F` is useful when adjoining `F.gateOut k` raises `d_T` by `1`. -/
def XorAndFlag.IsUsefulGate {n r : ℕ} (T : Submodule (ZMod 2) (BoolANF (Fin n)))
    (F : XorAndFlag n r) (k : Fin r) : Prop :=
  IsUsefulExt T (F.wireSpace k.1) (F.gateOut k)

/-- Characterization of `XorAndFlag.IsUsefulGate` across module boundaries. -/
theorem XorAndFlag.isUsefulGate_iff {n r : ℕ} (T : Submodule (ZMod 2) (BoolANF (Fin n)))
    (F : XorAndFlag n r) (k : Fin r) :
    F.IsUsefulGate T k ↔ IsUsefulExt T (F.wireSpace k.1) (F.gateOut k) := by
  rfl

/-- For `Aff ≤ V`, `d_T(V) = dim(V ∩ (Aff + T)) - dim(Aff)`. -/
theorem targetDim_eq_sub {n : ℕ} {T V : Submodule (ZMod 2) (BoolANF (Fin n))}
    (hV : affSpace (Fin n) ≤ V) :
    targetDim T V =
      Module.finrank (ZMod 2) ↥(V ⊓ (affSpace (Fin n) ⊔ T)) -
        Module.finrank (ZMod 2) (affSpace (Fin n)) := by
  have hle : affSpace (Fin n) ≤ V ⊓ (affSpace (Fin n) ⊔ T) := le_inf hV le_sup_left
  have hadd := Submodule.finrank_quotient_add_finrank
    ((affSpace (Fin n)).comap (V ⊓ (affSpace (Fin n) ⊔ T)).subtype)
  have hcomap : Module.finrank (ZMod 2)
      ((affSpace (Fin n)).comap (V ⊓ (affSpace (Fin n) ⊔ T)).subtype) =
      Module.finrank (ZMod 2) (affSpace (Fin n)) := by
    have hmap : ((affSpace (Fin n)).comap (V ⊓ (affSpace (Fin n) ⊔ T)).subtype).map
        (V ⊓ (affSpace (Fin n) ⊔ T)).subtype = affSpace (Fin n) := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hle]
    let f := (V ⊓ (affSpace (Fin n) ⊔ T)).subtype.comp
      ((affSpace (Fin n)).comap (V ⊓ (affSpace (Fin n) ⊔ T)).subtype).subtype
    have hf : Function.Injective f :=
      (Submodule.injective_subtype _).comp (Submodule.injective_subtype _)
    have hrange : LinearMap.range f = affSpace (Fin n) := by
      rw [LinearMap.range_comp, Submodule.range_subtype, hmap]
    calc Module.finrank (ZMod 2)
            ((affSpace (Fin n)).comap (V ⊓ (affSpace (Fin n) ⊔ T)).subtype)
        = Module.finrank (ZMod 2) (LinearMap.range f) := (LinearEquiv.ofInjective f hf).finrank_eq
      _ = Module.finrank (ZMod 2) (affSpace (Fin n)) := by rw [hrange]
  unfold targetDim
  omega

/-- Target dimension of the affine space itself is `0`. -/
@[simp] theorem targetDim_affSpace {n : ℕ} (T : Submodule (ZMod 2) (BoolANF (Fin n))) :
    targetDim T (affSpace (Fin n)) = 0 := by
  rw [targetDim_eq_sub le_rfl, inf_eq_left.mpr le_sup_left, Nat.sub_self]

/-- Target dimension is monotone in `V` when `Aff ≤ V₁ ≤ V₂`. -/
theorem targetDim_mono {n : ℕ} {T V₁ V₂ : Submodule (ZMod 2) (BoolANF (Fin n))}
    (hV₁ : affSpace (Fin n) ≤ V₁) (h12 : V₁ ≤ V₂) :
    targetDim T V₁ ≤ targetDim T V₂ := by
  rw [targetDim_eq_sub hV₁, targetDim_eq_sub (hV₁.trans h12)]
  exact Nat.sub_le_sub_right (Submodule.finrank_mono (inf_le_inf_right _ h12)) _

/-- One gate increases target dimension by at most one:
if `Aff ≤ V`, adjoining a single element `g` increases `d_T` by `0` or `1`. -/
theorem targetDim_sup_singleton_le {n : ℕ} {T V : Submodule (ZMod 2) (BoolANF (Fin n))}
    (hV : affSpace (Fin n) ≤ V) (g : BoolANF (Fin n)) :
    targetDim T V ≤ targetDim T (V ⊔ Submodule.span (ZMod 2) {g}) ∧
      targetDim T (V ⊔ Submodule.span (ZMod 2) {g}) ≤ targetDim T V + 1 := by
  set V' := V ⊔ Submodule.span (ZMod 2) {g}
  set W := affSpace (Fin n) ⊔ T
  have hVV' : V ≤ V' := le_sup_left
  refine ⟨targetDim_mono hV hVV', ?_⟩
  rw [targetDim_eq_sub hV, targetDim_eq_sub (hV.trans hVV')]
  have hA_le : Module.finrank (ZMod 2) (affSpace (Fin n)) ≤
      Module.finrank (ZMod 2) ↥(V ⊓ W) :=
    Submodule.finrank_mono (le_inf hV le_sup_left)
  have hdim_step : Module.finrank (ZMod 2) ↥(V' ⊓ W) ≤ Module.finrank (ZMod 2) ↥(V ⊓ W) + 1 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (V' ⊓ W) V
    have hinf : (V' ⊓ W) ⊓ V = V ⊓ W := by
      ext x; simp only [Submodule.mem_inf]; exact ⟨fun ⟨⟨_, hw⟩, hv⟩ ↦ ⟨hv, hw⟩,
        fun ⟨hv, hw⟩ ↦ ⟨⟨hVV' hv, hw⟩, hv⟩⟩
    have hsup_le : (V' ⊓ W) ⊔ V ≤ V' := sup_le inf_le_left hVV'
    have hV'_le : Module.finrank (ZMod 2) V' ≤ Module.finrank (ZMod 2) V + 1 := by
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq V (Submodule.span (ZMod 2) {g})
      have hspan : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {g}) ≤ 1 := by
        simpa [Finset.coe_singleton] using
          finrank_span_le_card (R := ZMod 2) ({g} : Set (BoolANF (Fin n)))
      change Module.finrank (ZMod 2) V' + _ = _ at h2
      omega
    have hmono := Submodule.finrank_mono hsup_le
    rw [hinf] at h1
    omega
  dsimp only [V', W] at hA_le hdim_step ⊢
  omega

/-- Algebraic characterization of usefulness: for `Aff ≤ V`, adjoining `g` is useful iff some
`v ∈ V` puts `g + v ∈ (Aff + T) \ V`. -/
theorem isUsefulExt_iff {n : ℕ} {T V : Submodule (ZMod 2) (BoolANF (Fin n))}
    (hV : affSpace (Fin n) ≤ V) (g : BoolANF (Fin n)) :
    IsUsefulExt T V g ↔
      ∃ v ∈ V, g + v ∈ affSpace (Fin n) ⊔ T ∧ g + v ∉ V := by
  set V' := V ⊔ Submodule.span (ZMod 2) {g}
  set W := affSpace (Fin n) ⊔ T
  have hA_le : Module.finrank (ZMod 2) (affSpace (Fin n)) ≤ Module.finrank (ZMod 2) ↥(V ⊓ W) :=
    Submodule.finrank_mono (le_inf hV le_sup_left)
  have hlt_iff : IsUsefulExt T V g ↔ V ⊓ W < V' ⊓ W := by
    unfold IsUsefulExt
    have hle := targetDim_sup_singleton_le (T := T) hV g
    change targetDim T V ≤ targetDim T V' ∧ targetDim T V' ≤ targetDim T V + 1 at hle
    change targetDim T V' = targetDim T V + 1 ↔ _
    rw [targetDim_eq_sub hV, targetDim_eq_sub (hV.trans le_sup_left)] at hle ⊢
    constructor
    · intro heq
      refine lt_of_le_of_ne (inf_le_inf_right W le_sup_left) fun hEq ↦ ?_
      dsimp only [V', W] at hEq hA_le hle heq
      rw [hEq] at heq; omega
    · intro hlt
      have hstrict := Submodule.finrank_lt_finrank_of_lt hlt
      dsimp only [V', W] at hstrict hA_le hle ⊢
      omega
  rw [hlt_iff]
  constructor
  · intro hlt
    have hnot : ¬ (V' ⊓ W ≤ V ⊓ W) := not_le_of_gt hlt
    rw [IsConcreteLE.not_le_iff_exists] at hnot
    obtain ⟨w, ⟨hwV', hwW⟩, hwnot⟩ := hnot
    have hwnotV : w ∉ V := fun hv ↦ hwnot ⟨hv, hwW⟩
    rcases Submodule.mem_sup.mp hwV' with ⟨v, hv, z, hz, rfl⟩
    rw [Submodule.mem_span_singleton] at hz
    obtain ⟨c, rfl⟩ := hz
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp only [zero_smul, add_zero] at hwnotV; exact absurd hv hwnotV
    · simp only [one_smul] at hwW hwnotV
      rw [add_comm] at hwW hwnotV
      exact ⟨v, hv, hwW, hwnotV⟩
  · rintro ⟨v, hv, hW, hnotV⟩
    refine lt_of_le_of_ne (inf_le_inf_right W le_sup_left) fun hEq ↦ ?_
    have hmem : g + v ∈ V' ⊓ W :=
      ⟨Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.subset_span rfl))
        (Submodule.mem_sup_left hv), hW⟩
    rw [← hEq] at hmem
    exact hnotV hmem.1

/-- Equivalently, for `Aff ≤ V`, adjoining `g` is useful iff there exist `t ∈ T` (`t ∉ V`),
`a ∈ Aff`, and `v ∈ V` with `g + v = a + t`. -/
theorem isUsefulExt_iff_exists_target {n : ℕ} {T V : Submodule (ZMod 2) (BoolANF (Fin n))}
    (hV : affSpace (Fin n) ≤ V) (g : BoolANF (Fin n)) :
    IsUsefulExt T V g ↔
      ∃ t ∈ T, t ∉ V ∧ ∃ v ∈ V, g + v = t := by
  rw [isUsefulExt_iff hV]
  constructor
  · rintro ⟨v, hv, hW, hnotV⟩
    rcases Submodule.mem_sup.mp hW with ⟨a, ha, t, ht, hat⟩
    refine ⟨t, ht, ?_, v + a, Submodule.add_mem _ hv (hV ha), ?_⟩
    · intro htV
      apply hnotV
      rw [← hat]
      exact Submodule.add_mem _ (hV ha) htV
    · calc g + (v + a) = (g + v) + a := by abel
        _ = (a + t) + a := by rw [← hat]
        _ = t + (a + a) := by abel
        _ = t := by rw [add_self, add_zero]
  · rintro ⟨t, ht, htnot, v, hv, heq⟩
    exact ⟨v, hv, heq ▸ Submodule.mem_sup_right ht, heq ▸ htnot⟩

/-- In any `r`-gate flag, `d_T(V_j)` equals the number of useful gates among `0, ..., j - 1`. -/
theorem targetDim_wireSpace_eq_card_useful {n r : ℕ}
    (T : Submodule (ZMod 2) (BoolANF (Fin n))) (F : XorAndFlag n r) (j : ℕ) (hj : j ≤ r) :
    targetDim T (F.wireSpace j) =
      @Finset.card (Fin r) (@Finset.filter (Fin r)
        (fun k ↦ k.1 < j ∧ F.IsUsefulGate T k) (Classical.decPred _) Finset.univ) := by
  let _ : DecidablePred (fun k : Fin r ↦ F.IsUsefulGate T k) := Classical.decPred _
  suffices h : targetDim T (F.wireSpace j) =
      (Finset.univ.filter (fun k : Fin r ↦ k.1 < j ∧ F.IsUsefulGate T k)).card by
    convert h
  induction j with
  | zero =>
    simp [XorAndFlag.wireSpace_zero]
  | succ j ih =>
    let k : Fin r := ⟨j, hj⟩
    have hsucc := F.wireSpace_succ k
    have hle := targetDim_sup_singleton_le (T := T) (F.affSpace_le_wireSpace j) (F.gateOut k)
    have hfilt : (Finset.univ.filter (fun i : Fin r ↦ i.1 < j + 1 ∧ F.IsUsefulGate T i)) =
        if F.IsUsefulGate T k then
          insert k (Finset.univ.filter (fun i : Fin r ↦ i.1 < j ∧ F.IsUsefulGate T i))
        else Finset.univ.filter (fun i : Fin r ↦ i.1 < j ∧ F.IsUsefulGate T i) := by
      split_ifs with hk
      · ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hi, hui⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · exact Or.inr ⟨hlt, hui⟩
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | ⟨hlt, hui⟩)
          · exact ⟨Nat.lt_succ_self _, hk⟩
          · exact ⟨Nat.lt_succ_of_lt hlt, hui⟩
      · ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hi, hui⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · exact ⟨hlt, hui⟩
          · have hik : i = k := Fin.ext heq
            exact absurd (hik ▸ hui) hk
        · rintro ⟨hlt, hui⟩
          exact ⟨Nat.lt_succ_of_lt hlt, hui⟩
    have hnotmem : k ∉ Finset.univ.filter (fun i : Fin r ↦ i.1 < j ∧ F.IsUsefulGate T i) := by
      simp [k]
    rw [hfilt]
    split_ifs with hk
    · rw [Finset.card_insert_of_notMem hnotmem, ← ih (Nat.le_of_succ_le hj)]
      exact hsucc ▸ hk
    · have heq : targetDim T (F.wireSpace (j + 1)) = targetDim T (F.wireSpace j) := by
        rw [hsucc]
        have hne : targetDim T (F.wireSpace j ⊔ Submodule.span (ZMod 2) {F.gateOut k}) ≠
            targetDim T (F.wireSpace j) + 1 := by
          simpa [k, XorAndFlag.IsUsefulGate, IsUsefulExt] using hk
        change targetDim T (F.wireSpace j ⊔ Submodule.span (ZMod 2) {F.gateOut k}) = _
        omega
      rw [heq, ih (Nat.le_of_succ_le hj)]

/-- In any `r`-gate flag, `d_T(V_r) ≤ r`. -/
theorem targetDim_finalSpace_le {n r : ℕ} (T : Submodule (ZMod 2) (BoolANF (Fin n)))
    (F : XorAndFlag n r) : targetDim T F.finalSpace ≤ r := by
  rw [XorAndFlag.finalSpace, targetDim_wireSpace_eq_card_useful T F r le_rfl]
  calc (@Finset.filter (Fin r) (fun k ↦ k.1 < r ∧ F.IsUsefulGate T k)
        (Classical.decPred _) Finset.univ).card
      ≤ (Finset.univ : Finset (Fin r)).card :=
        @Finset.card_filter_le (Fin r) Finset.univ
          (fun k ↦ k.1 < r ∧ F.IsUsefulGate T k) (Classical.decPred _)
    _ = r := Fintype.card_fin r

/-- If `T ≤ F.finalSpace` and `T ⊓ Aff = ⊥`, then `d_T(F.finalSpace) = dim T`. -/
theorem targetDim_finalSpace_eq_finrank {n r : ℕ}
    {T : Submodule (ZMod 2) (BoolANF (Fin n))} (F : XorAndFlag n r)
    (hT : T ≤ F.finalSpace) (hdisj : T ⊓ affSpace (Fin n) = ⊥) :
    targetDim T F.finalSpace = Module.finrank (ZMod 2) T := by
  have haff : affSpace (Fin n) ≤ F.finalSpace := F.affSpace_le_wireSpace r
  rw [targetDim_eq_sub haff]
  have hinf : F.finalSpace ⊓ (affSpace (Fin n) ⊔ T) = affSpace (Fin n) ⊔ T :=
    inf_eq_right.mpr (sup_le haff hT)
  rw [hinf]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (affSpace (Fin n)) T
  have hinf2 : affSpace (Fin n) ⊓ T = ⊥ := by rw [inf_comm]; exact hdisj
  rw [hinf2, finrank_bot, add_zero] at hsup
  omega

/-- If every gate of `F` is useful and `V_0 = Aff ≤ W = Aff + T`, then every wire space lies in
`Aff + T`. -/
theorem wireSpace_le_of_all_useful {n r : ℕ}
    {T : Submodule (ZMod 2) (BoolANF (Fin n))} (F : XorAndFlag n r)
    (hall : ∀ k : Fin r, F.IsUsefulGate T k) :
    ∀ j ≤ r, F.wireSpace j ≤ affSpace (Fin n) ⊔ T := by
  intro j hj
  induction j with
  | zero => rw [F.wireSpace_zero]; exact le_sup_left
  | succ j ih =>
    let k : Fin r := ⟨j, hj⟩
    have hV : F.wireSpace j ≤ affSpace (Fin n) ⊔ T := ih (Nat.le_of_succ_le hj)
    obtain ⟨v, hv, hW, _⟩ := (isUsefulExt_iff (F.affSpace_le_wireSpace j) (F.gateOut k)).mp (hall k)
    have hgW : F.gateOut k ∈ affSpace (Fin n) ⊔ T := by
      have hsum : F.gateOut k = (F.gateOut k + v) + v := by rw [add_assoc, add_self, add_zero]
      rw [hsum]
      exact Submodule.add_mem _ hW (hV hv)
    rw [F.wireSpace_succ k]
    exact sup_le hV (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hgW))

end TargetDimension

/-! ## Flag normalization: first-entry replacement and front-commutation -/

section FlagNormalization

/-- Every element `t ∈ F.finalSpace \ Aff` has a unique first-entry gate `j` with
`t ∈ V_{j+1} \ V_j`. -/
theorem exists_first_entry {n r : ℕ} (F : XorAndFlag n r) {t : BoolANF (Fin n)}
    (ht_in : t ∈ F.finalSpace) (ht_not : t ∉ affSpace (Fin n)) :
    ∃ j : Fin r, t ∈ F.wireSpace (j.1 + 1) ∧ t ∉ F.wireSpace j.1 := by
  have hex : ∃ m : ℕ, m ≤ r ∧ t ∈ F.wireSpace m := ⟨r, le_rfl, ht_in⟩
  classical
  let m := Nat.find hex
  have hm : m ≤ r ∧ t ∈ F.wireSpace m := Nat.find_spec hex
  have hm_ne : m ≠ 0 := fun h0 ↦ ht_not (by simpa [h0, F.wireSpace_zero] using hm.2)
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_ne
  refine ⟨⟨m - 1, by omega⟩, ?_, ?_⟩
  · simpa [Nat.sub_add_cancel hm_pos] using hm.2
  · intro hmem
    exact Nat.find_min hex (Nat.sub_lt hm_pos Nat.zero_lt_one) ⟨by omega, hmem⟩

/-- First-entry replacement for an XOR--AND flag:
if `t ∈ V_{j+1} \ V_j` and `u, v ∈ V_j` satisfy `u * v = t`, replacing gate `j` by `(u, v)`
yields a valid `r`-gate flag with identical wire space `V_k` for every `k : ℕ`. -/
theorem firstEntry_replacement {n r : ℕ} (F : XorAndFlag n r) (j : Fin r)
    {t u v : BoolANF (Fin n)}
    (ht_in : t ∈ F.wireSpace (j.1 + 1)) (ht_not : t ∉ F.wireSpace j.1)
    (hu : u ∈ F.wireSpace j.1) (hv : v ∈ F.wireSpace j.1) (huv : u * v = t) :
    ∃ F' : XorAndFlag n r,
      F'.left j = u ∧ F'.right j = v ∧ F'.gateOut j = t ∧
      (∀ k : Fin r, k ≠ j → F'.left k = F.left k ∧ F'.right k = F.right k) ∧
      (∀ m : ℕ, F'.wireSpace m = F.wireSpace m) := by
  classical
  let L' : Fin r → BoolANF (Fin n) := fun k ↦ if k = j then u else F.left k
  let R' : Fin r → BoolANF (Fin n) := fun k ↦ if k = j then v else F.right k
  let G' : Fin r → BoolANF (Fin n) := fun k ↦ L' k * R' k
  have hG'_j : G' j = t := by simp [G', L', R', huv]
  have hG'_ne : ∀ k : Fin r, k ≠ j → G' k = F.gateOut k := by
    intro k hk; simp [G', L', R', hk, XorAndFlag.gateOut]
  have hspan_eq : ∀ m : ℕ, spanPrefix G' m = F.wireSpace m := by
    intro m
    induction m with
    | zero => rw [spanPrefix_zero, F.wireSpace_zero]
    | succ m ih =>
      by_cases hm : m < r
      · let k : Fin r := ⟨m, hm⟩
        rw [spanPrefix_succ G' k, F.wireSpace_succ k, ih]
        by_cases hkj : k = j
        · subst hkj
          rw [hG'_j]
          have hmem_t : t ∈ F.wireSpace k.1 ⊔ Submodule.span (ZMod 2) {F.gateOut k} :=
            F.wireSpace_succ k ▸ ht_in
          rcases Submodule.mem_sup.mp hmem_t with ⟨w, hw, z, hz, hwt⟩
          rw [Submodule.mem_span_singleton] at hz
          obtain ⟨c, rfl⟩ := hz
          rcases zmod2_eq_zero_or_one c with rfl | rfl
          · simp only [zero_smul, add_zero] at hwt
            exact absurd (hwt ▸ hw) ht_not
          · simp only [one_smul] at hwt
            have hg_eq : F.gateOut k = w + t := by
              rw [← hwt, ← add_assoc, add_self, zero_add]
            apply le_antisymm
            · exact sup_le le_sup_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem_t))
            · refine sup_le le_sup_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
              rw [hg_eq]
              exact Submodule.add_mem _ (Submodule.mem_sup_left hw)
                (Submodule.mem_sup_right (Submodule.subset_span rfl))
        · rw [hG'_ne k hkj]
      · have hge : r ≤ m := Nat.le_of_not_lt hm
        have h1 : spanPrefix G' (m + 1) = spanPrefix G' m := by
          unfold spanPrefix; congr 2; ext f
          simp only [Set.mem_ofPred_eq]
          exact ⟨fun ⟨k, _, hf⟩ ↦ ⟨k, lt_of_lt_of_le k.isLt hge, hf⟩,
            fun ⟨k, hk, hf⟩ ↦ ⟨k, Nat.lt_succ_of_lt hk, hf⟩⟩
        have h2 : F.wireSpace (m + 1) = F.wireSpace m := by
          unfold XorAndFlag.wireSpace spanPrefix; congr 2; ext f
          simp only [Set.mem_ofPred_eq]
          exact ⟨fun ⟨k, _, hf⟩ ↦ ⟨k, lt_of_lt_of_le k.isLt hge, hf⟩,
            fun ⟨k, hk, hf⟩ ↦ ⟨k, Nat.lt_succ_of_lt hk, hf⟩⟩
        rw [h1, h2, ih]
  let F' : XorAndFlag n r :=
    { left := L'
      right := R'
      left_mem := fun k ↦ by
        rw [show spanPrefix (fun i ↦ L' i * R' i) k.1 = F.wireSpace k.1 from hspan_eq k.1]
        dsimp only [L']
        split_ifs with hkj
        · exact hkj ▸ hu
        · exact F.left_mem k
      right_mem := fun k ↦ by
        rw [show spanPrefix (fun i ↦ L' i * R' i) k.1 = F.wireSpace k.1 from hspan_eq k.1]
        dsimp only [R']
        split_ifs with hkj
        · exact hkj ▸ hv
        · exact F.right_mem k }
  refine ⟨F', by simp [F', L'], by simp [F', R'], ?_, fun k hk ↦ by simp [F', L', R', hk],
    fun m ↦ hspan_eq m⟩
  change G' j = t
  exact hG'_j

/-- Commute an affine-factor gate `j` backward to position `i₀ ≤ j`, preserving earlier gates
`0, ..., i₀ - 1` and preserving `finalSpace`. -/
theorem commute_affine_gate_to_pos {n r : ℕ} (F : XorAndFlag n r) (i₀ j : Fin r) (hij : i₀.1 ≤ j.1)
    (hL : F.left j ∈ affSpace (Fin n)) (hR : F.right j ∈ affSpace (Fin n)) :
    ∃ F' : XorAndFlag n r,
      F'.gateOut i₀ = F.gateOut j ∧
      (∀ k : Fin r, k.1 < i₀.1 → F'.left k = F.left k ∧ F'.right k = F.right k ∧
        F'.gateOut k = F.gateOut k) ∧
      F'.finalSpace = F.finalSpace := by
  let idx : Fin r → Fin r := fun k ↦
    if k.1 < i₀.1 then k
    else if k.1 = i₀.1 then j
    else if h : k.1 ≤ j.1 then ⟨k.1 - 1, by omega⟩
    else k
  let L' : Fin r → BoolANF (Fin n) := fun k ↦ F.left (idx k)
  let R' : Fin r → BoolANF (Fin n) := fun k ↦ F.right (idx k)
  let G' : Fin r → BoolANF (Fin n) := fun k ↦ L' k * R' k
  have hG'_eq : ∀ k : Fin r, G' k = F.gateOut (idx k) := fun _ ↦ rfl
  have hidx_lt : ∀ k : Fin r, k.1 < i₀.1 → idx k = k := fun k hk ↦ by
    simp only [idx, hk, ↓reduceIte]
  have hidx_i0 : idx i₀ = j := by
    dsimp only [idx]; split_ifs <;> first | rfl | omega
  have hidx_mid : ∀ k : Fin r, i₀.1 < k.1 → k.1 ≤ j.1 → idx k = ⟨k.1 - 1, by omega⟩ := by
    intro k h1 h2
    dsimp only [idx]; split_ifs <;> first | rfl | omega
  have hidx_gt : ∀ k : Fin r, j.1 < k.1 → idx k = k := by
    intro k hk
    dsimp only [idx]; split_ifs <;> first | rfl | omega
  have hpre_le : ∀ k : Fin r, k.1 < i₀.1 → F.wireSpace k.1 ≤ spanPrefix G' k.1 := by
    intro k hk
    refine sup_le (affSpace_le_spanPrefix _ _) (Submodule.span_le.mpr ?_)
    rintro _ ⟨t, ht, rfl⟩
    exact mem_spanPrefix_of_lt G' (k := t) (by omega) |> fun h ↦ by
      rwa [hG'_eq t, hidx_lt t (by omega)] at h
  have hpre_mid : ∀ k : Fin r, i₀.1 < k.1 → k.1 ≤ j.1 →
      F.wireSpace (k.1 - 1) ≤ spanPrefix G' k.1 := by
    intro k h1 h2
    refine sup_le (affSpace_le_spanPrefix _ _) (Submodule.span_le.mpr ?_)
    rintro _ ⟨t, ht, rfl⟩
    by_cases hti : t.1 < i₀.1
    · have := mem_spanPrefix_of_lt G' (k := t) (j := k.1) (by omega)
      rwa [hG'_eq t, hidx_lt t hti] at this
    · let t' : Fin r := ⟨t.1 + 1, by omega⟩
      have ht'v : t'.1 = t.1 + 1 := rfl
      have hmem := mem_spanPrefix_of_lt G' (k := t') (j := k.1) (by omega)
      rw [hG'_eq t', hidx_mid t' (by omega) (by omega)] at hmem
      have heq : (⟨t'.1 - 1, by omega⟩ : Fin r) = t := Fin.ext (by change t'.1 - 1 = t.1; omega)
      rwa [heq] at hmem
  have hpre_gt : ∀ m : ℕ, j.1 < m → F.wireSpace m ≤ spanPrefix G' m := by
    intro m hm
    refine sup_le (affSpace_le_spanPrefix _ _) (Submodule.span_le.mpr ?_)
    rintro _ ⟨t, ht, rfl⟩
    by_cases hti : t.1 < i₀.1
    · have := mem_spanPrefix_of_lt G' (k := t) (j := m) (by omega)
      rwa [hG'_eq t, hidx_lt t hti] at this
    · by_cases htj : t.1 < j.1
      · let t' : Fin r := ⟨t.1 + 1, by omega⟩
        have ht'v : t'.1 = t.1 + 1 := rfl
        have hmem := mem_spanPrefix_of_lt G' (k := t') (j := m) (by omega)
        rw [hG'_eq t', hidx_mid t' (by omega) (by omega)] at hmem
        have heq : (⟨t'.1 - 1, by omega⟩ : Fin r) = t := Fin.ext (by change t'.1 - 1 = t.1; omega)
        rwa [heq] at hmem
      · by_cases htjeq : t.1 = j.1
        · have := mem_spanPrefix_of_lt G' (k := i₀) (j := m) (by omega)
          rw [hG'_eq i₀, hidx_i0] at this
          exact (Fin.ext htjeq : t = j).symm ▸ this
        · have := mem_spanPrefix_of_lt G' (k := t) (j := m) (by omega)
          rwa [hG'_eq t, hidx_gt t (by omega)] at this
  let F' : XorAndFlag n r :=
    { left := L'
      right := R'
      left_mem := fun k ↦ by
        change L' k ∈ spanPrefix G' k.1
        dsimp only [L']
        by_cases h1 : k.1 < i₀.1
        · rw [hidx_lt k h1]; exact hpre_le k h1 (F.left_mem k)
        · by_cases h2 : k.1 = i₀.1
          · have hk : k = i₀ := Fin.ext h2
            rw [hk, hidx_i0]; exact affSpace_le_spanPrefix _ _ hL
          · by_cases h3 : k.1 ≤ j.1
            · rw [hidx_mid k (by omega) h3]
              exact hpre_mid k (by omega) h3 (F.left_mem ⟨k.1 - 1, by omega⟩)
            · rw [hidx_gt k (by omega)]; exact hpre_gt k.1 (by omega) (F.left_mem k)
      right_mem := fun k ↦ by
        change R' k ∈ spanPrefix G' k.1
        dsimp only [R']
        by_cases h1 : k.1 < i₀.1
        · rw [hidx_lt k h1]; exact hpre_le k h1 (F.right_mem k)
        · by_cases h2 : k.1 = i₀.1
          · have hk : k = i₀ := Fin.ext h2
            rw [hk, hidx_i0]; exact affSpace_le_spanPrefix _ _ hR
          · by_cases h3 : k.1 ≤ j.1
            · rw [hidx_mid k (by omega) h3]
              exact hpre_mid k (by omega) h3 (F.right_mem ⟨k.1 - 1, by omega⟩)
            · rw [hidx_gt k (by omega)]; exact hpre_gt k.1 (by omega) (F.right_mem k) }
  refine ⟨F', ?_, ?_, ?_⟩
  · change G' i₀ = F.gateOut j; rw [hG'_eq, hidx_i0]
  · intro k hk
    refine ⟨by simp [F', L', hidx_lt k hk], by simp [F', R', hidx_lt k hk], ?_⟩
    change G' k = F.gateOut k; rw [hG'_eq, hidx_lt k hk]
  · apply le_antisymm
    · refine sup_le (F.affSpace_le_wireSpace r) (Submodule.span_le.mpr ?_)
      rintro _ ⟨k, _, rfl⟩
      exact F.gateOut_mem_finalSpace (idx k)
    · exact hpre_gt r j.isLt

end FlagNormalization

/-! ## Quadratic, `ΣΠΣ`, and bilinear circuit hierarchy -/

section ModelHierarchy

/-- A circuit flag is *quadratic* (degree-`≤ 2` internally) when every gate computes a Boolean
function of algebraic degree at most `2`. -/
def IsQuadraticFlag {n r : ℕ} (F : XorAndFlag n r) : Prop :=
  ∀ k : Fin r, F.gateOut k ∈ degLe (Fin n) 2

/-- Characterization of `IsQuadraticFlag` across module boundaries. -/
theorem isQuadraticFlag_iff {n r : ℕ} {F : XorAndFlag n r} :
    IsQuadraticFlag F ↔ ∀ k : Fin r, F.gateOut k ∈ degLe (Fin n) 2 := by
  rfl

/-- A circuit flag is `ΣΠΣ`-quadratic when every AND gate multiplies two affine functions. -/
def IsSigmaPiSigmaQuadratic {n r : ℕ} (F : XorAndFlag n r) : Prop :=
  ∀ k : Fin r, F.left k ∈ affSpace (Fin n) ∧ F.right k ∈ affSpace (Fin n)

/-- A circuit flag on `2 * m` inputs `(a_0, ..., a_{m-1}, b_0, ..., b_{m-1})` is *bilinear* when
each AND gate multiplies a linear combination of the `a`-variables by a linear combination of the
`b`-variables. -/
def IsBilinearFlag (m : ℕ) {r : ℕ} (F : XorAndFlag (2 * m) r) : Prop :=
  ∀ k : Fin r,
    (∃ u : Fin m → ZMod 2, F.left k = ∑ i : Fin m, u i • var ⟨i.1, by omega⟩) ∧
    (∃ v : Fin m → ZMod 2, F.right k = ∑ j : Fin m, v j • var ⟨m + j.1, by omega⟩)

/-- Every `ΣΠΣ`-quadratic flag is a degree-`≤ 2` quadratic flag. -/
theorem isQuadraticFlag_of_isSigmaPiSigmaQuadratic {n r : ℕ} {F : XorAndFlag n r}
    (h : IsSigmaPiSigmaQuadratic F) : IsQuadraticFlag F :=
  fun k ↦ mul_mem_degLe (h k).1 (h k).2

/-- Every bilinear flag is `ΣΠΣ`-quadratic. -/
theorem isSigmaPiSigmaQuadratic_of_isBilinearFlag {m r : ℕ} {F : XorAndFlag (2 * m) r}
    (h : IsBilinearFlag m F) : IsSigmaPiSigmaQuadratic F := by
  intro k
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := h k
  refine ⟨?_, ?_⟩
  · rw [hu]; exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (var_mem_affSpace _)
  · rw [hv]; exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (var_mem_affSpace _)

/-- **Boyar--Find Circuit-Level Equivalence**:
if an `r`-AND-gate flag `F` has every gate of algebraic degree at most `2`, then there exist `r`
decomposable `2`-forms `ω : Fin r → BoolANF (Fin n)` such that `π₂(f) ∈ span{ω_0, ..., ω_{r-1}}`
for every `f ∈ F.finalSpace`. -/
theorem exists_decomposable_span_of_isQuadraticFlag {n r : ℕ} {F : XorAndFlag n r}
    (hquad : IsQuadraticFlag F) :
    ∃ ω : Fin r → BoolANF (Fin n),
      (∀ k : Fin r, IsDecomposable (ω k)) ∧
      ∀ f ∈ F.finalSpace, quadPart f ∈ Submodule.span (ZMod 2) (Set.range ω) := by
  have hdeg : ∀ j ≤ r, F.wireSpace j ≤ degLe (Fin n) 2 := by
    intro j _
    refine sup_le (degLe_mono (by omega)) (Submodule.span_le.mpr ?_)
    rintro _ ⟨k, _, rfl⟩
    exact hquad k
  have hstep : ∀ k : Fin r, ∃ (a b : ZMod 2) (ℓ m : Fin n → ZMod 2),
      quadPart (F.gateOut k) =
        a • quadPart (F.left k) + b • quadPart (F.right k) + wedge (linForm ℓ) (linForm m) :=
    fun k ↦ quadPart_mul_of_degLe_two
      (hdeg k.1 (le_of_lt k.isLt) (F.left_mem k))
      (hdeg k.1 (le_of_lt k.isLt) (F.right_mem k))
      (hquad k)
  choose a b ℓ m hstep_eq using hstep
  let ω : Fin r → BoolANF (Fin n) := fun k ↦ wedge (linForm (ℓ k)) (linForm (m k))
  refine ⟨ω, fun k ↦ isDecomposable_iff.mpr ⟨ℓ k, m k, rfl⟩, ?_⟩
  have hq_aff : ∀ f ∈ affSpace (Fin n), quadPart f = 0 := by
    intro f hf
    ext S
    simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
    intro h2
    exact (mem_degLe_iff.mp hf) S (by omega)
  have hprefix : ∀ j ≤ r, ∀ f ∈ F.wireSpace j,
      quadPart f ∈ Submodule.span (ZMod 2) (Set.range ω) := by
    intro j hj
    induction j with
    | zero =>
      intro f hf
      rw [F.wireSpace_zero] at hf
      rw [hq_aff f hf]
      exact Submodule.zero_mem _
    | succ j ih =>
      let k : Fin r := ⟨j, hj⟩
      have hV := ih (Nat.le_of_succ_le hj)
      have hgk : quadPart (F.gateOut k) ∈ Submodule.span (ZMod 2) (Set.range ω) := by
        rw [hstep_eq k]
        exact Submodule.add_mem _
          (Submodule.add_mem _
            (Submodule.smul_mem _ _ (hV _ (F.left_mem k)))
            (Submodule.smul_mem _ _ (hV _ (F.right_mem k))))
          (Submodule.subset_span ⟨k, rfl⟩)
      intro f hf
      rw [F.wireSpace_succ k] at hf
      rcases Submodule.mem_sup.mp hf with ⟨f₁, hf₁, f₂, hf₂, rfl⟩
      rw [map_add]
      refine Submodule.add_mem _ (hV f₁ hf₁) ?_
      rw [Submodule.mem_span_singleton] at hf₂
      obtain ⟨c, rfl⟩ := hf₂
      rw [map_smul]
      exact Submodule.smul_mem _ _ hgk
  exact hprefix r le_rfl

end ModelHierarchy


end CslibFrontier.Computability.Circuit.Boolean.Zhegalkin
