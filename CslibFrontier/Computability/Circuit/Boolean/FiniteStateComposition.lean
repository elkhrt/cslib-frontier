module

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Circuit.Balanced
public import CslibFrontier.Computability.Circuit.Pi
public import CslibFrontier.Computability.Circuit.Boolean.Simps
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balanced-Tree Composition of Finite-State Boolean Transition Matrices

Constructs fan-in-2 De Morgan circuits (`Boolean.signature`) for composing sequences of finite-state
transition functions `Fin K → Fin K` along a balanced binary tree in logarithmic depth:

* `matOfFn`, `boolMatMul`: Boolean `(Bool, ||, &&)` transition-matrix representation of functions
  `Fin K → Fin K`, together with associativity (`boolMatMul_assoc`), identity (`boolMatMul_id`),
  and functoriality (`boolMatMul_matOfFn`).
* `boolMatMulC`: constant-depth `1 + ⌈log₂ K⌉` Boolean matrix-multiplication circuit of size at
  most `K ^ 2 * (1 + 2 * K)`.
* `matComposeC`: balanced binary-tree composition of `L` transition-matrix circuits of depth `≤ D`,
  achieving depth `max D 1 + (1 + ⌈log₂ K⌉) * ⌈log₂ L⌉` and polynomial size.
* `matApplyC`: applies a composed transition-matrix circuit to a one-hot state indicator in depth
  `max (max Dm Di + 1) 1 + ⌈log₂ K⌉`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Boolean

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

private def constBitC (n : ℕ) (b : Bool) : Circuit Boolean.signature n 1 :=
  (Circuit.oneGate (σ := Boolean.signature) (.const b) Fin.elim0).comp
    (Circuit.wiring Boolean.signature Fin.elim0)

private lemma eval_constBitC (n : ℕ) (b : Bool) (x : BitString n) (o : Fin 1) :
    (constBitC n b).eval Boolean.interpretation x o = b := rfl

private lemma size_constBitC_le (n : ℕ) (b : Bool) : (constBitC n b).size ≤ 1 := by
  simp [constBitC]

private lemma depth_constBitC_le (n : ℕ) (b : Bool) : (constBitC n b).depth ≤ 1 := by
  rw [constBitC]
  exact (Circuit.depth_comp_le _ _).trans (by simp)

private def and2C {n : ℕ} (C D : Circuit Boolean.signature n 1) :
    Circuit Boolean.signature n 1 :=
  (Circuit.oneGate (σ := Boolean.signature) .and id).comp (C.append D)

private lemma eval_and2C {n : ℕ} (C D : Circuit Boolean.signature n 1) (x : BitString n)
    (o : Fin 1) :
    (and2C C D).eval Boolean.interpretation x o =
      (C.eval Boolean.interpretation x 0 && D.eval Boolean.interpretation x 0) := by
  simp only [and2C, Circuit.eval_comp, Circuit.eval_append]
  rfl

private lemma size_and2C_le {n : ℕ} (C D : Circuit Boolean.signature n 1) :
    (and2C C D).size ≤ C.size + D.size + 1 := by
  rw [and2C, Circuit.size_comp, Circuit.size_append]
  have h1 : (Circuit.oneGate (σ := Boolean.signature) .and id).size ≤ 1 := le_rfl
  omega

private lemma depth_and2C_le {n : ℕ} (C D : Circuit Boolean.signature n 1) :
    (and2C C D).depth ≤ max C.depth D.depth + 1 := by
  rw [and2C]
  have h1 := Circuit.depth_comp_le (Circuit.oneGate (σ := Boolean.signature) .and id) (C.append D)
  have h2 := Circuit.depth_append_le C D
  have h3 : (Circuit.oneGate (σ := Boolean.signature) .and id).depth ≤ 1 := le_rfl
  omega

private def orTreeC {n : ℕ} (cs : List (Circuit Boolean.signature n 1)) :
    Circuit Boolean.signature n 1 :=
  Circuit.balanced (Circuit.oneGate (σ := Boolean.signature) .or id) (constBitC n false) cs

private lemma eval_orTreeC {n : ℕ} (cs : List (Circuit Boolean.signature n 1)) (x : BitString n) :
    (orTreeC cs).eval Boolean.interpretation x 0 =
      decide (∃ C ∈ cs, C.eval Boolean.interpretation x 0 = true) := by
  have hind := List.balancedFold_induction
    (op := fun u v : BitString 1 ↦
      (Circuit.oneGate (σ := Boolean.signature) .or id).eval Boolean.interpretation
        (Fin.append u v))
    (e := (constBitC n false).eval Boolean.interpretation x)
    (f := fun C : Circuit Boolean.signature n 1 ↦ C.eval Boolean.interpretation x)
    (p := fun l (v : BitString 1) ↦
      v 0 = decide (∃ C ∈ l, C.eval Boolean.interpretation x 0 = true))
    (by simp [eval_constBitC])
    (fun C ↦ by
      simp only [List.mem_singleton, exists_eq_left]
      cases C.eval Boolean.interpretation x 0 <;> rfl)
    (fun l₁ l₂ u v _ _ hu hv ↦ by
      have ha : (Circuit.oneGate (σ := Boolean.signature) .or id).eval Boolean.interpretation
          (Fin.append u v) 0 = (u 0 || v 0) := rfl
      rw [ha, hu, hv, Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_iff,
        decide_eq_true_iff, decide_eq_true_iff]
      simp only [List.mem_append]
      constructor
      · rintro (⟨C, hC, hv'⟩ | ⟨C, hC, hv'⟩)
        · exact ⟨C, Or.inl hC, hv'⟩
        · exact ⟨C, Or.inr hC, hv'⟩
      · rintro ⟨C, hC | hC, hv'⟩
        · exact Or.inl ⟨C, hC, hv'⟩
        · exact Or.inr ⟨C, hC, hv'⟩)
    cs
  rw [orTreeC, Circuit.eval_balanced]
  exact hind

private lemma size_orTreeC_le {n : ℕ} (cs : List (Circuit Boolean.signature n 1)) :
    (orTreeC cs).size ≤ 1 + (cs.map Circuit.size).sum + cs.length := by
  rw [orTreeC]
  have h := Circuit.size_balanced_le
    (Circuit.oneGate (σ := Boolean.signature) .or id) (constBitC n false) cs
  have hc := size_constBitC_le n false
  have ho : (Circuit.oneGate (σ := Boolean.signature) .or id).size ≤ 1 := le_rfl
  have hm : cs.length * (Circuit.oneGate (σ := Boolean.signature) .or id).size ≤ cs.length :=
    (Nat.mul_le_mul_left cs.length ho).trans_eq (mul_one _)
  omega

private lemma depth_orTreeC_le {n : ℕ} {cs : List (Circuit Boolean.signature n 1)} {D : ℕ}
    (hD : ∀ C ∈ cs, C.depth ≤ D) :
    (orTreeC cs).depth ≤ max D 1 + Nat.clog 2 cs.length := by
  rw [orTreeC]
  have h := Circuit.depth_balanced_le_max
    (Circuit.oneGate (σ := Boolean.signature) .or id) (constBitC n false) hD
  have hc := depth_constBitC_le n false
  have ho : (Circuit.oneGate (σ := Boolean.signature) .or id).depth ≤ 1 := le_rfl
  have hm :
      (Circuit.oneGate (σ := Boolean.signature) .or id).depth * Nat.clog 2 cs.length ≤
        Nat.clog 2 cs.length :=
    (Nat.mul_le_mul_right (Nat.clog 2 cs.length) ho).trans_eq (one_mul _)
  omega

/-- Row-major index `(i, j) ↦ i * K + j` into a flattened `K × K` Boolean matrix. -/
@[expose] def matIdx {K : ℕ} (i j : Fin K) : Fin (K * K) :=
  ⟨i.1 * K + j.1, by
    calc i.1 * K + j.1 < i.1 * K + K := Nat.add_lt_add_left j.2 _
      _ = (i.1 + 1) * K := by ring
      _ ≤ K * K := Nat.mul_le_mul_right K i.2⟩

private lemma matIdx_div {K : ℕ} (hK : 0 < K) (i j : Fin K) :
    (matIdx i j).1 / K = i.1 := by
  dsimp only [matIdx]
  rw [mul_comm, Nat.mul_add_div hK, Nat.div_eq_of_lt j.2, add_zero]

private lemma matIdx_mod {K : ℕ} (i j : Fin K) :
    (matIdx i j).1 % K = j.1 := by
  dsimp only [matIdx]
  rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]

/-- Boolean `K × K` transition matrix representing `f : Fin K → Fin K`, with entry `(i, j)`
equal to `decide (f i = j)`. -/
@[expose] def matOfFn (K : ℕ) (f : Fin K → Fin K) : BitString (K * K) :=
  fun idx ↦
    if hK : K = 0 then False.elim (by subst hK; exact Fin.elim0 idx)
    else
      let i : Fin K := ⟨idx.1 / K, Nat.div_lt_of_lt_mul idx.2⟩
      let j : Fin K := ⟨idx.1 % K, Nat.mod_lt idx.1 (Nat.pos_of_ne_zero hK)⟩
      decide (f i = j)

/-- Entry `(i, j)` of `matOfFn K f` equals `decide (f i = j)`. -/
@[simp] theorem matOfFn_matIdx {K : ℕ} (f : Fin K → Fin K) (i j : Fin K) :
    matOfFn K f (matIdx i j) = decide (f i = j) := by
  have hK : K ≠ 0 := by rintro rfl; exact Fin.elim0 i
  simp only [matOfFn, hK, ↓reduceDIte, matIdx_div (Nat.pos_of_ne_zero hK), matIdx_mod]

/-- Boolean `(Bool, ||, &&)` multiplication of two `K × K` Boolean matrices. -/
@[expose] def boolMatMul (K : ℕ) (A B : BitString (K * K)) : BitString (K * K) :=
  fun idx ↦
    if hK : K = 0 then False.elim (by subst hK; exact Fin.elim0 idx)
    else
      let i : Fin K := ⟨idx.1 / K, Nat.div_lt_of_lt_mul idx.2⟩
      let j : Fin K := ⟨idx.1 % K, Nat.mod_lt idx.1 (Nat.pos_of_ne_zero hK)⟩
      decide (∃ t : Fin K, A (matIdx i t) = true ∧ B (matIdx t j) = true)

/-- Entry `(i, j)` of `boolMatMul K A B` is the Boolean inner product of row `i` of `A` and
column `j` of `B`. -/
@[simp] theorem boolMatMul_matIdx {K : ℕ} (A B : BitString (K * K)) (i j : Fin K) :
    boolMatMul K A B (matIdx i j) =
      decide (∃ t : Fin K, A (matIdx i t) = true ∧ B (matIdx t j) = true) := by
  have hK : K ≠ 0 := by rintro rfl; exact Fin.elim0 i
  simp only [boolMatMul, hK, ↓reduceDIte, matIdx_div (Nat.pos_of_ne_zero hK), matIdx_mod]

private lemma boolMatMul_ext {K : ℕ} {A B : BitString (K * K)}
    (h : ∀ i j : Fin K, A (matIdx i j) = B (matIdx i j)) : A = B := by
  funext idx
  by_cases hK : K = 0
  · subst hK; exact Fin.elim0 idx
  · have hpos : 0 < K := Nat.pos_of_ne_zero hK
    let i : Fin K := ⟨idx.1 / K, Nat.div_lt_of_lt_mul idx.2⟩
    let j : Fin K := ⟨idx.1 % K, Nat.mod_lt idx.1 hpos⟩
    have hidx : matIdx i j = idx := Fin.ext (by
      change (idx.1 / K) * K + idx.1 % K = idx.1
      rw [mul_comm, Nat.div_add_mod])
    rw [← hidx]
    exact h i j

/-- Associativity of Boolean `K × K` matrix multiplication. -/
theorem boolMatMul_assoc (K : ℕ) : Std.Associative (boolMatMul K) :=
  ⟨fun A B C ↦ boolMatMul_ext fun i j ↦ by
    rw [boolMatMul_matIdx, boolMatMul_matIdx, decide_eq_decide]
    constructor
    · rintro ⟨u, hAB, hC⟩
      rw [boolMatMul_matIdx, decide_eq_true_iff] at hAB
      rcases hAB with ⟨t, hA, hB⟩
      refine ⟨t, hA, ?_⟩
      rw [boolMatMul_matIdx, decide_eq_true_iff]
      exact ⟨u, hB, hC⟩
    · rintro ⟨t, hA, hBC⟩
      rw [boolMatMul_matIdx, decide_eq_true_iff] at hBC
      rcases hBC with ⟨u, hB, hC⟩
      refine ⟨u, ?_, hC⟩
      rw [boolMatMul_matIdx, decide_eq_true_iff]
      exact ⟨t, hA, hB⟩⟩

/-- The identity matrix `matOfFn K id` is a two-sided identity for `boolMatMul K`. -/
theorem boolMatMul_id (K : ℕ) : Std.LawfulIdentity (boolMatMul K) (matOfFn K id) where
  left_id A := boolMatMul_ext fun i j ↦ by
    rw [boolMatMul_matIdx]
    simp [matOfFn_matIdx]
  right_id A := boolMatMul_ext fun i j ↦ by
    rw [boolMatMul_matIdx]
    simp [matOfFn_matIdx]

/-- Matrix multiplication corresponds to reversed function composition `g ∘ f`. -/
theorem boolMatMul_matOfFn (K : ℕ) (f g : Fin K → Fin K) :
    boolMatMul K (matOfFn K f) (matOfFn K g) = matOfFn K (g ∘ f) :=
  boolMatMul_ext fun i j ↦ by
    rw [boolMatMul_matIdx, matOfFn_matIdx, decide_eq_decide]
    simp [matOfFn_matIdx]

/-- De Morgan circuit multiplying two `K × K` Boolean transition matrices in depth
`≤ 1 + ⌈log₂ K⌉`. -/
def boolMatMulC (K : ℕ) : Circuit Boolean.signature (K * K + K * K) (K * K) :=
  Circuit.pi fun idx ↦
    if hK : K = 0 then False.elim (by subst hK; exact Fin.elim0 idx)
    else
      let i : Fin K := ⟨idx.1 / K, Nat.div_lt_of_lt_mul idx.2⟩
      let j : Fin K := ⟨idx.1 % K, Nat.mod_lt idx.1 (Nat.pos_of_ne_zero hK)⟩
      orTreeC
        (List.ofFn fun t : Fin K ↦
          and2C
            (Circuit.wiring Boolean.signature fun _ : Fin 1 ↦ Fin.castAdd (K * K) (matIdx i t))
            (Circuit.wiring Boolean.signature fun _ : Fin 1 ↦ Fin.natAdd (K * K) (matIdx t j)))

/-- Correctness of `boolMatMulC`. -/
theorem eval_boolMatMulC (K : ℕ) (A B : BitString (K * K)) :
    (boolMatMulC K).eval Boolean.interpretation (Fin.append A B) = boolMatMul K A B := by
  funext idx
  rw [boolMatMulC, Circuit.eval_pi]
  by_cases hK : K = 0
  · subst hK; exact Fin.elim0 idx
  · simp only [hK, ↓reduceDIte, eval_orTreeC, boolMatMul, List.mem_ofFn, exists_exists_eq_and,
      eval_and2C, Circuit.eval_wiring, Function.comp_apply, Fin.append_left, Fin.append_right,
      Bool.and_eq_true]

/-- Depth bound for `boolMatMulC`: at most `1 + ⌈log₂ K⌉`. -/
theorem depth_boolMatMulC_le (K : ℕ) :
    (boolMatMulC K).depth ≤ 1 + Nat.clog 2 K := by
  rw [boolMatMulC]
  refine Circuit.depth_pi_le _ fun idx ↦ ?_
  by_cases hK : K = 0
  · subst hK; exact Fin.elim0 idx
  · simp only [hK, ↓reduceDIte]
    have hD : ∀ C ∈ List.ofFn (fun t : Fin K ↦
        and2C
          (Circuit.wiring Boolean.signature fun _ : Fin 1 ↦ Fin.castAdd (K * K)
            (matIdx ⟨idx.1 / K, Nat.div_lt_of_lt_mul idx.2⟩ t))
          (Circuit.wiring Boolean.signature fun _ : Fin 1 ↦ Fin.natAdd (K * K)
            (matIdx t ⟨idx.1 % K, Nat.mod_lt idx.1 (Nat.pos_of_ne_zero hK)⟩))),
        C.depth ≤ 1 := by
      intro C hC
      rcases List.mem_ofFn.1 hC with ⟨t, rfl⟩
      have h1 := depth_and2C_le
        (Circuit.wiring Boolean.signature fun _ : Fin 1 ↦ Fin.castAdd (K * K)
          (matIdx ⟨idx.1 / K, Nat.div_lt_of_lt_mul idx.2⟩ t))
        (Circuit.wiring Boolean.signature fun _ : Fin 1 ↦ Fin.natAdd (K * K)
          (matIdx t ⟨idx.1 % K, Nat.mod_lt idx.1 (Nat.pos_of_ne_zero hK)⟩))
      simp only [Circuit.depth_wiring] at h1
      exact h1.trans (by omega)
    have hd := depth_orTreeC_le hD
    simpa [List.length_ofFn] using hd

/-- Size bound for `boolMatMulC`: at most `K * K * (1 + 2 * K)`. -/
theorem size_boolMatMulC_le (K : ℕ) :
    (boolMatMulC K).size ≤ K * K * (1 + 2 * K) := by
  rw [boolMatMulC, Circuit.size_pi]
  have hcell : ∀ idx : Fin (K * K),
      (if hK : K = 0 then False.elim (by subst hK; exact Fin.elim0 idx)
      else
        let i : Fin K := ⟨idx.1 / K, Nat.div_lt_of_lt_mul idx.2⟩
        let j : Fin K := ⟨idx.1 % K, Nat.mod_lt idx.1 (Nat.pos_of_ne_zero hK)⟩
        orTreeC
          (List.ofFn fun t : Fin K ↦
            and2C
              (Circuit.wiring Boolean.signature fun _ : Fin 1 ↦ Fin.castAdd (K * K) (matIdx i t))
              (Circuit.wiring Boolean.signature fun _ : Fin 1 ↦
                Fin.natAdd (K * K) (matIdx t j)))).size ≤ 1 + 2 * K := fun idx ↦ by
    by_cases hK : K = 0
    · subst hK; exact Fin.elim0 idx
    · simp only [hK, ↓reduceDIte]
      have hs := size_orTreeC_le
        (List.ofFn fun t : Fin K ↦
          and2C
            (Circuit.wiring Boolean.signature fun _ : Fin 1 ↦ Fin.castAdd (K * K)
              (matIdx ⟨idx.1 / K, Nat.div_lt_of_lt_mul idx.2⟩ t))
            (Circuit.wiring Boolean.signature fun _ : Fin 1 ↦ Fin.natAdd (K * K)
              (matIdx t ⟨idx.1 % K, Nat.mod_lt idx.1 (Nat.pos_of_ne_zero hK)⟩)))
      have hsum : ((List.ofFn fun t : Fin K ↦
          and2C
            (Circuit.wiring Boolean.signature fun _ : Fin 1 ↦ Fin.castAdd (K * K)
              (matIdx ⟨idx.1 / K, Nat.div_lt_of_lt_mul idx.2⟩ t))
            (Circuit.wiring Boolean.signature fun _ : Fin 1 ↦ Fin.natAdd (K * K)
              (matIdx t ⟨idx.1 % K, Nat.mod_lt idx.1 (Nat.pos_of_ne_zero hK)⟩))).map
          Circuit.size).sum ≤ K := by
        rw [List.map_ofFn, List.sum_ofFn]
        calc ∑ t : Fin K, _ ≤ ∑ _ : Fin K, 1 := Finset.sum_le_sum fun t _ ↦ by
                have ha := size_and2C_le
                  (Circuit.wiring Boolean.signature fun _ : Fin 1 ↦ Fin.castAdd (K * K)
                    (matIdx ⟨idx.1 / K, Nat.div_lt_of_lt_mul idx.2⟩ t))
                  (Circuit.wiring Boolean.signature fun _ : Fin 1 ↦ Fin.natAdd (K * K)
                    (matIdx t ⟨idx.1 % K, Nat.mod_lt idx.1 (Nat.pos_of_ne_zero hK)⟩))
                simp only [Circuit.size_wiring] at ha
                exact ha.trans (by omega)
          _ = K := by simp
      simp only [List.length_ofFn] at hs
      omega
  exact (Finset.sum_le_sum (g := fun _ ↦ 1 + 2 * K) fun idx _ ↦ hcell idx).trans_eq (by simp)

/-- Constant `K × K` identity transition matrix circuit on `n` inputs. -/
def constIdMatC (K n : ℕ) : Circuit Boolean.signature n (K * K) :=
  Circuit.pi fun idx ↦ constBitC n (matOfFn K id idx)

/-- Evaluation of `constIdMatC`. -/
theorem eval_constIdMatC (K n : ℕ) (x : BitString n) :
    (constIdMatC K n).eval Boolean.interpretation x = matOfFn K id := by
  funext idx; simp [constIdMatC, eval_constBitC]

/-- Depth bound for `constIdMatC`. -/
theorem depth_constIdMatC_le (K n : ℕ) : (constIdMatC K n).depth ≤ 1 :=
  Circuit.depth_pi_le _ fun _ ↦ depth_constBitC_le n _

/-- Size bound for `constIdMatC`. -/
theorem size_constIdMatC_le (K n : ℕ) : (constIdMatC K n).size ≤ K * K := by
  rw [constIdMatC, Circuit.size_pi]
  exact (Finset.sum_le_sum (g := fun _ ↦ 1) fun _ _ ↦ size_constBitC_le n _).trans_eq (by simp)

/-- Compose a list of `K × K` Boolean transition matrix circuits along a balanced binary tree. -/
def matComposeC {n : ℕ} (K : ℕ)
    (mats : List (Circuit Boolean.signature n (K * K))) :
    Circuit Boolean.signature n (K * K) :=
  Circuit.balanced (boolMatMulC K) (constIdMatC K n) mats

/-- Depth bound for `matComposeC`: at most `max D 1 + (1 + ⌈log₂ K⌉) * ⌈log₂ mats.length⌉`. -/
theorem depth_matComposeC_le {n : ℕ} (K : ℕ)
    (mats : List (Circuit Boolean.signature n (K * K))) {D : ℕ}
    (hD : ∀ C ∈ mats, C.depth ≤ D) :
    (matComposeC K mats).depth ≤ max D 1 + (1 + Nat.clog 2 K) * Nat.clog 2 mats.length := by
  rw [matComposeC]
  have h1 := Circuit.depth_balanced_le_max (boolMatMulC K) (constIdMatC K n) hD
  have h2 := depth_constIdMatC_le K n
  have h3 := depth_boolMatMulC_le K
  have hmax : max D (constIdMatC K n).depth ≤ max D 1 := max_le_max_left D h2
  have hmul : (boolMatMulC K).depth * Nat.clog 2 mats.length ≤
      (1 + Nat.clog 2 K) * Nat.clog 2 mats.length :=
    Nat.mul_le_mul_right _ h3
  omega

/-- Size bound for `matComposeC`. -/
theorem size_matComposeC_le {n : ℕ} (K : ℕ)
    (mats : List (Circuit Boolean.signature n (K * K))) :
    (matComposeC K mats).size ≤
      K * K + (mats.map Circuit.size).sum + mats.length * (K * K * (1 + 2 * K)) := by
  rw [matComposeC]
  have h1 := Circuit.size_balanced_le (boolMatMulC K) (constIdMatC K n) mats
  have h2 := size_constIdMatC_le K n
  have h3 := Nat.mul_le_mul_left mats.length (size_boolMatMulC_le K)
  omega

private lemma matOfFn_foldr {K L : ℕ} (fns : Fin L → Fin K → Fin K) :
    (List.ofFn fun u : Fin L ↦ matOfFn K (fns u)).foldr (boolMatMul K) (matOfFn K id) =
      matOfFn K ((List.ofFn fns).foldr (fun f acc ↦ acc ∘ f) id) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.foldr_cons, List.foldr_cons,
      ih (fun u ↦ fns u.succ), boolMatMul_matOfFn]

/-- Correctness of `matComposeC` on a `Fin L`-indexed family of transition-matrix circuits. -/
theorem eval_matComposeC_ofFn {n K L : ℕ}
    (mats : Fin L → Circuit Boolean.signature n (K * K))
    (fns : Fin L → Fin K → Fin K) (x : BitString n)
    (hmats : ∀ u : Fin L, (mats u).eval Boolean.interpretation x = matOfFn K (fns u)) :
    (matComposeC K (List.ofFn mats)).eval Boolean.interpretation x =
      matOfFn K ((List.ofFn fns).foldr (fun f acc ↦ acc ∘ f) id) := by
  have : Std.Associative (boolMatMul K) := boolMatMul_assoc K
  have : Std.LawfulIdentity (boolMatMul K) (matOfFn K id) := boolMatMul_id K
  rw [matComposeC, Circuit.eval_balanced]
  have hhom := List.balancedFold_hom (α := BitString (K * K))
    (β := Circuit Boolean.signature n (K * K)) (γ := BitString (K * K)) id
    (op := fun u v ↦ (boolMatMulC K).eval Boolean.interpretation (Fin.append u v))
    (op' := boolMatMul K) (e := (constIdMatC K n).eval Boolean.interpretation x)
    (f := fun C ↦ C.eval Boolean.interpretation x) (fun u v ↦ eval_boolMatMulC K u v)
    (List.ofFn mats)
  change (List.ofFn mats).balancedFold _ _ _ = _
  rw [show ((List.ofFn mats).balancedFold (fun u v ↦ (boolMatMulC K).eval Boolean.interpretation
      (Fin.append u v)) ((constIdMatC K n).eval Boolean.interpretation x)
      fun C ↦ C.eval Boolean.interpretation x) =
      (List.ofFn mats).balancedFold (boolMatMul K) (matOfFn K id)
        (fun C ↦ C.eval Boolean.interpretation x) by
    simpa [eval_constIdMatC] using hhom]
  rw [List.balancedFold_eq_foldr, List.map_ofFn]
  have heq : ((fun C : Circuit Boolean.signature n (K * K) ↦ C.eval Boolean.interpretation x) ∘
      mats) = (fun u : Fin L ↦ matOfFn K (fns u)) := funext hmats
  rw [heq, matOfFn_foldr]

/-- Left-to-right sequential execution matches the `foldr` composition order of
`eval_matComposeC_ofFn`. -/
theorem foldr_comp_ofFn_eq_seq {K L : ℕ} (fns : Fin L → Fin K → Fin K) (seq : ℕ → Fin K)
    (hstep : ∀ (u : ℕ) (hu : u < L), seq (u + 1) = fns ⟨u, hu⟩ (seq u)) :
    ((List.ofFn fns).foldr (fun f acc ↦ acc ∘ f) id) (seq 0) = seq L := by
  induction L generalizing seq with
  | zero => simp
  | succ L ih =>
    rw [List.ofFn_succ, List.foldr_cons, Function.comp_apply]
    have h0 : fns 0 (seq 0) = seq 1 := (hstep 0 (Nat.succ_pos L)).symm
    rw [h0]
    exact ih (fun u ↦ fns u.succ) (fun u ↦ seq (u + 1))
      fun u hu ↦ hstep (u + 1) (Nat.succ_lt_succ hu)

/-- Apply a `K × K` Boolean transition matrix circuit `matC` to a one-hot state indicator
`initC : Fin K → Circuit Boolean.signature n 1`, outputting the one-hot indicator of the target
state in depth `max (max Dm Di + 1) 1 + ⌈log₂ K⌉`. -/
def matApplyC (K : ℕ) {n : ℕ} (matC : Circuit Boolean.signature n (K * K))
    (initC : Fin K → Circuit Boolean.signature n 1) : Fin K → Circuit Boolean.signature n 1 :=
  fun j ↦ orTreeC
    (List.ofFn fun i : Fin K ↦
      and2C (initC i)
        ((Circuit.wiring Boolean.signature fun _ : Fin 1 ↦ matIdx i j).comp matC))

/-- Correctness of `matApplyC` on one-hot inputs. -/
theorem eval_matApplyC (K : ℕ) {n : ℕ} (matC : Circuit Boolean.signature n (K * K))
    (initC : Fin K → Circuit Boolean.signature n 1) (F : Fin K → Fin K) (s0 : Fin K)
    (x : BitString n)
    (hmat : matC.eval Boolean.interpretation x = matOfFn K F)
    (hinit : ∀ i : Fin K, (initC i).eval Boolean.interpretation x 0 = decide (i = s0))
    (j : Fin K) :
    (matApplyC K matC initC j).eval Boolean.interpretation x 0 = decide (j = F s0) := by
  rw [matApplyC, eval_orTreeC, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  simp only [List.mem_ofFn, exists_exists_eq_and, eval_and2C, Circuit.eval_comp,
    Circuit.eval_wiring, Function.comp_apply, hmat, matOfFn_matIdx, hinit,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i, rfl, hF⟩; exact hF.symm
  · intro hj; exact ⟨s0, rfl, hj.symm⟩

/-- Depth bound for `matApplyC`. -/
theorem depth_matApplyC_le (K : ℕ) {n : ℕ} (matC : Circuit Boolean.signature n (K * K))
    (initC : Fin K → Circuit Boolean.signature n 1) {Dm Di : ℕ}
    (hDm : matC.depth ≤ Dm) (hDi : ∀ i, (initC i).depth ≤ Di) (j : Fin K) :
    (matApplyC K matC initC j).depth ≤ max (max Dm Di + 1) 1 + Nat.clog 2 K := by
  rw [matApplyC]
  have hD : ∀ C ∈ List.ofFn (fun i : Fin K ↦
      and2C (initC i)
        ((Circuit.wiring Boolean.signature fun _ : Fin 1 ↦ matIdx i j).comp matC)),
      C.depth ≤ max Dm Di + 1 := by
    intro C hC
    rcases List.mem_ofFn.1 hC with ⟨i, rfl⟩
    have h1 := depth_and2C_le
      (initC i) ((Circuit.wiring Boolean.signature fun _ : Fin 1 ↦ matIdx i j).comp matC)
    have h2 : ((Circuit.wiring Boolean.signature fun _ : Fin 1 ↦ matIdx i j).comp matC).depth ≤
        Dm :=
      (Circuit.depth_comp_le _ _).trans (by rw [Circuit.depth_wiring, zero_add]; exact hDm)
    have h3 := hDi i
    omega
  simpa [List.length_ofFn] using depth_orTreeC_le hD

/-- Size bound for `matApplyC`. -/
theorem size_matApplyC_le (K : ℕ) {n : ℕ} (matC : Circuit Boolean.signature n (K * K))
    (initC : Fin K → Circuit Boolean.signature n 1) {Si : ℕ} (hSi : ∀ i, (initC i).size ≤ Si)
    (j : Fin K) :
    (matApplyC K matC initC j).size ≤ 1 + K * (Si + matC.size + 1) + K := by
  rw [matApplyC]
  have hs := size_orTreeC_le
    (List.ofFn fun i : Fin K ↦
      and2C (initC i)
        ((Circuit.wiring Boolean.signature fun _ : Fin 1 ↦ matIdx i j).comp matC))
  have hsum : ((List.ofFn fun i : Fin K ↦
      and2C (initC i)
        ((Circuit.wiring Boolean.signature fun _ : Fin 1 ↦ matIdx i j).comp matC)).map
      Circuit.size).sum ≤ K * (Si + matC.size + 1) := by
    rw [List.map_ofFn, List.sum_ofFn]
    calc ∑ i : Fin K, _ ≤ ∑ _ : Fin K, (Si + matC.size + 1) := Finset.sum_le_sum fun i _ ↦ by
            dsimp only [Function.comp_apply]
            have ha := size_and2C_le
              (initC i)
              ((Circuit.wiring Boolean.signature fun _ : Fin 1 ↦ matIdx i j).comp matC)
            have hw : ((Circuit.wiring Boolean.signature fun _ : Fin 1 ↦
                matIdx i j).comp matC).size = matC.size := by
              rw [Circuit.size_comp, Circuit.size_wiring, add_zero]
            have hi := hSi i
            omega
      _ = K * (Si + matC.size + 1) := by simp
  simp only [List.length_ofFn] at hs
  omega

end CslibFrontier.Computability.Circuit.Boolean
