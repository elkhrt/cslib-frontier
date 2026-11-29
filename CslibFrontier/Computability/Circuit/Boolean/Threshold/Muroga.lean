module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Muroga's Integer-Weight Theorem and Base-R Carry-Lookahead

This module formalizes Muroga's integer-weight theorem for Linear Threshold Functions (LTFs)
on Boolean hypercubes, together with binary and base-`R` digit expansion and carry-lookahead
threshold equivalences:

* `ltfEval`: evaluation of a real-weighted Linear Threshold Function on `BitString n`.
* `exists_int_weights_of_ltfEval`: every `n`-variable real-weighted LTF admits an exact
  integer-weight representation with every weight and threshold bounded in absolute value by
  `2 * (2 * n + 2)!`.
* `sum_testBit_mul_two_pow`, `sum_baseR_digits`, `baseR_carry_lookahead`: binary and base-`R`
  digit reconstructions and carry-lookahead characterization of base-`R` overflow.
-/

public section

namespace CslibFrontier.Computability.Circuit.Boolean

open Finset Cslib

/-! ### Part 1: Muroga's Integer-Weight Theorem for LTFs -/

/-- Evaluation of a Linear Threshold Function (LTF) with real weights `w : Fin n → ℝ` and
threshold `t : ℝ`: `true` iff `t ≤ ∑ i, w i * (x i).toNat`. -/
@[expose] noncomputable def ltfEval {n : ℕ} (w : Fin n → ℝ) (t : ℝ) (x : BitString n) : Bool :=
  decide (t ≤ ∑ i : Fin n, w i * ((x i).toNat : ℝ))

/-- Leibniz determinant bound for `m × m` integer matrices with entries in `[-1, 1]`:
`|M.det| ≤ m!`. -/
private theorem abs_det_le_factorial {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : ∀ i j, |M i j| ≤ 1) :
    |M.det| ≤ (Nat.factorial m : ℤ) := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ i : Fin m, M (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin m), |Equiv.Perm.sign σ • ∏ i : Fin m, M (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), (1 : ℤ) := Finset.sum_le_sum fun σ _ => by
        rw [Units.smul_def, zsmul_eq_mul, abs_mul]
        have hsign : |((Equiv.Perm.sign σ : ℤˣ) : ℤ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        have hprod : |∏ i : Fin m, M (σ i) i| ≤ 1 := by
          rw [Finset.abs_prod]
          have haux : ∀ s : Finset (Fin m), ∏ i ∈ s, |M (σ i) i| ≤ 1 := by
            intro s
            induction s using Finset.induction with
            | empty => simp
            | @insert a s has ih =>
              rw [Finset.prod_insert has]
              have h1 : 0 ≤ ∏ i ∈ s, |M (σ i) i| := Finset.prod_nonneg fun i _ => abs_nonneg _
              have h2 : |M (σ a) a| ≤ 1 := hM (σ a) a
              nlinarith
          exact haux Finset.univ
        calc |((Equiv.Perm.sign σ : ℤˣ) : ℤ)| * |∏ i : Fin m, M (σ i) i|
            = 1 * |∏ i : Fin m, M (σ i) i| := by rw [hsign]
          _ ≤ 1 := by linarith
    _ = (Fintype.card (Equiv.Perm (Fin m)) : ℤ) := by simp
    _ = (Nat.factorial m : ℤ) := by rw [Fintype.card_perm, Fintype.card_fin]

/-- Extract `m` linearly independent vectors from a finite spanning family `A : ι → (Fin m → ℝ)`. -/
private theorem exists_linIndep_rows_of_span_top {m : ℕ} {ι : Type} (s : Finset ι)
    (A : ι → (Fin m → ℝ))
    (hspan : Submodule.span ℝ (A '' (s : Set ι)) = ⊤) :
    ∃ f : Fin m → ι, (∀ r, f r ∈ s) ∧ LinearIndependent ℝ (fun r => A (f r)) := by
  have hbuild : ∀ k : ℕ, k ≤ m →
      ∃ f : Fin k → ι, (∀ r, f r ∈ s) ∧ LinearIndependent ℝ (fun r => A (f r)) := by
    intro k hk
    induction k with
    | zero => exact ⟨Fin.elim0, fun r => r.elim0, linearIndependent_empty_type⟩
    | succ k ih =>
      obtain ⟨f0, hf0_mem, hf0_li⟩ := ih (by omega)
      let W : Submodule ℝ (Fin m → ℝ) := Submodule.span ℝ (Set.range (fun r => A (f0 r)))
      have hW_dim : Module.finrank ℝ W = k := by
        rw [finrank_span_eq_card hf0_li, Fintype.card_fin]
      have hW_ne_top : W ≠ ⊤ := by
        intro htop
        have h1 : Module.finrank ℝ W = m := by
          rw [htop, finrank_top, Module.finrank_fin_fun]
        omega
      have hex_out : ∃ a ∈ s, A a ∉ W := by
        by_contra hall
        push Not at hall
        have hle : Submodule.span ℝ (A '' (s : Set ι)) ≤ W := by
          rw [Submodule.span_le]
          rintro _ ⟨a, ha, rfl⟩
          exact hall a ha
        rw [hspan] at hle
        exact hW_ne_top (top_le_iff.1 hle)
      obtain ⟨a0, ha0_mem, ha0_nmem⟩ := hex_out
      let f1 : Fin (k + 1) → ι := Fin.snoc f0 a0
      refine ⟨f1, fun r => Fin.lastCases (by simpa [f1] using ha0_mem)
          (fun r' => by simpa [f1] using hf0_mem r') r, ?_⟩
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsplit : ∑ r : Fin (k + 1), g r • A (f1 r) =
          (∑ r' : Fin k, g r'.castSucc • A (f0 r')) + g (Fin.last k) • A a0 := by
        rw [Fin.sum_univ_castSucc]
        simp [f1]
      rw [hsplit] at hg
      have hlast0 : g (Fin.last k) = 0 := by
        by_contra hne
        have hmem : A a0 ∈ W := by
          have h1 : A a0 = (-(g (Fin.last k))⁻¹) • ∑ r' : Fin k, g r'.castSucc • A (f0 r') := by
            have h2 : g (Fin.last k) • A a0 = -∑ r' : Fin k, g r'.castSucc • A (f0 r') :=
              eq_neg_of_add_eq_zero_right hg
            calc A a0 = (g (Fin.last k))⁻¹ • (g (Fin.last k) • A a0) := by
                  rw [inv_smul_smul₀ hne]
              _ = (g (Fin.last k))⁻¹ • (-∑ r' : Fin k, g r'.castSucc • A (f0 r')) := by rw [h2]
              _ = (-(g (Fin.last k))⁻¹) • ∑ r' : Fin k, g r'.castSucc • A (f0 r') := by
                  rw [smul_neg, neg_smul]
          rw [h1]
          exact W.smul_mem _ (W.sum_mem fun r' _ =>
            W.smul_mem _ (Submodule.subset_span ⟨r', rfl⟩))
        exact ha0_nmem hmem
      rw [hlast0, zero_smul, add_zero] at hg
      have hrest := (Fintype.linearIndependent_iff.1 hf0_li) (fun r' => g r'.castSucc) hg
      intro r
      exact Fin.lastCases hlast0 hrest r
  exact hbuild m le_rfl

/-- Given a proper subspace `V < ⊤` of `Fin m → ℝ` (`finrank V < m`), there exists a nonzero vector
`d : Fin m → ℝ` orthogonal to every `v ∈ V` under `dotProduct`. -/
private theorem exists_nonzero_ortho {m : ℕ} (V : Submodule ℝ (Fin m → ℝ))
    (hV : Module.finrank ℝ V < m) :
    ∃ d : Fin m → ℝ, d ≠ 0 ∧ ∀ v ∈ V, dotProduct v d = 0 := by
  let B := Module.finBasis ℝ V
  let k := Module.finrank ℝ V
  let L : (Fin m → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun d j => dotProduct (B j).1 d
      map_add' := fun d1 d2 => funext fun j => dotProduct_add _ _ _
      map_smul' := fun c d => funext fun j => dotProduct_smul _ _ _ }
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    have h2 : Module.finrank ℝ (LinearMap.range L) ≤ k := by
      calc Module.finrank ℝ (LinearMap.range L)
          ≤ Module.finrank ℝ (Fin k → ℝ) := Submodule.finrank_le _
        _ = k := Module.finrank_fin_fun ℝ
    have h3 : Module.finrank ℝ (Fin m → ℝ) = m := Module.finrank_fin_fun ℝ
    omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨d, hd_mem, hd_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨d, hd_ne, fun v hv => ?_⟩
  have hdecomp : (⟨v, hv⟩ : V) = ∑ j : Fin k, B.repr ⟨v, hv⟩ j • B j :=
    (B.sum_repr ⟨v, hv⟩).symm
  have hv_eq : v = ∑ j : Fin k, B.repr ⟨v, hv⟩ j • (B j).1 := by
    have h := congrArg Subtype.val hdecomp
    rw [Submodule.coe_sum] at h
    exact h
  rw [hv_eq, sum_dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [smul_dotProduct]
  have hLj : L d j = 0 := congrFun (LinearMap.mem_ker.1 hd_mem) j
  change B.repr ⟨v, hv⟩ j * L d j = 0
  rw [hLj, mul_zero]

/-- **Muroga's Integer-Weight Theorem**: Every `n`-variable Linear Threshold Function `ltfEval w t`
can be represented by integer weights `w' : Fin n → ℤ` and threshold `t' : ℤ` bounded in absolute
value by `2 * (2 * n + 2)!`. -/
theorem exists_int_weights_of_ltfEval {n : ℕ} (w : Fin n → ℝ) (t : ℝ) :
    ∃ (w' : Fin n → ℤ) (t' : ℤ),
      (∀ i, |w' i| ≤ 2 * (Nat.factorial (2 * n + 2) : ℤ)) ∧
      |t'| ≤ 2 * (Nat.factorial (2 * n + 2) : ℤ) ∧
      ∀ x : BitString n,
        ltfEval w t x = decide (t' ≤ ∑ i : Fin n, w' i * ((x i).toNat : ℤ)) := by
  classical
  let m : ℕ := 2 * n + 2
  let S0 : Finset (BitString n) := Finset.univ.filter fun x => ltfEval w t x = false
  by_cases hS0 : S0.Nonempty
  · -- Perturb and scale `(w, t)` so margin is `≥ 1` on every `x : BitString n`.
    let gap (x : BitString n) : ℝ := t - ∑ i : Fin n, w i * ((x i).toNat : ℝ)
    let δ : ℝ := S0.inf' hS0 gap
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro x hx
      have hf : ltfEval w t x = false := (mem_filter.1 hx).2
      simp only [ltfEval, decide_eq_false_iff_not, not_le] at hf
      dsimp only [gap]; linarith
    let w1 : Fin n → ℝ := fun i => (2 / δ) * w i
    let t1 : ℝ := (2 / δ) * (t - δ / 2)
    have hsep1 : ∀ x : BitString n,
        (ltfEval w t x = true → 1 ≤ (∑ i : Fin n, w1 i * ((x i).toNat : ℝ)) - t1) ∧
        (ltfEval w t x = false → 1 ≤ t1 - ∑ i : Fin n, w1 i * ((x i).toNat : ℝ)) := by
      intro x
      have hsum1 : ∑ i : Fin n, w1 i * ((x i).toNat : ℝ) =
          (2 / δ) * ∑ i : Fin n, w i * ((x i).toNat : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; dsimp only [w1]; ring
      constructor
      · intro ht
        simp only [ltfEval, decide_eq_true_iff] at ht
        rw [hsum1]; dsimp only [t1]
        have : (2 / δ) * (δ / 2) = 1 := by field_simp
        have hpos : 0 < 2 / δ := by positivity
        nlinarith
      · intro hf
        have hxS0 : x ∈ S0 := mem_filter.2 ⟨mem_univ x, hf⟩
        have hδ_le : δ ≤ gap x := Finset.inf'_le gap hxS0
        rw [hsum1]; dsimp only [t1, gap] at hδ_le ⊢
        have : (2 / δ) * (δ / 2) = 1 := by field_simp
        have hpos : 0 < 2 / δ := by positivity
        nlinarith
    -- Nonnegative split `u : Fin m → ℝ`: `(2*i, 2*i+1)` for `w1 i`, `(2*n, 2*n+1)` for `t1`.
    let ι := BitString n ⊕ Fin m
    let A_int (a : ι) (j : Fin m) : ℤ :=
      match a with
      | .inl x =>
        let sgn : ℤ := if ltfEval w t x then 1 else -1
        if h : j.val < 2 * n then
          let i : Fin n := ⟨j.val / 2, by omega⟩
          let xi : ℤ := ((x i).toNat : ℤ)
          if j.val % 2 = 0 then sgn * xi else -(sgn * xi)
        else if j.val = 2 * n then -sgn else sgn
      | .inr k => if j = k then 1 else 0
    let b_int (a : ι) : ℤ := match a with | .inl _ => 1 | .inr _ => 0
    let A (a : ι) (j : Fin m) : ℝ := (A_int a j : ℝ)
    let b (a : ι) : ℝ := (b_int a : ℝ)
    have hA_abs : ∀ a j, |A_int a j| ≤ 1 := by
      intro a j
      cases a with
      | inl x =>
        dsimp only [A_int]
        by_cases hlt : j.val < 2 * n
        · simp only [hlt, ↓reduceDIte]
          cases hfx : ltfEval w t x <;> split_ifs <;>
            cases x ⟨j.val / 2, by omega⟩ <;> norm_num
        · simp only [hlt, ↓reduceDIte]
          cases hfx : ltfEval w t x <;> split_ifs <;> norm_num
      | inr k =>
        dsimp only [A_int]
        split_ifs <;> norm_num
    have hb_abs : ∀ a, |b_int a| ≤ 1 := by
      intro a; cases a <;> norm_num [b_int]
    -- Helper relating `dotProduct (A (.inl x)) u` to `w(u), t(u)`.
    have hdot_inl : ∀ (u : Fin m → ℝ) (x : BitString n),
        dotProduct (A (.inl x)) u =
          (if ltfEval w t x then (1 : ℝ) else -1) *
            ((∑ i : Fin n, (u ⟨2 * i.val, by omega⟩ - u ⟨2 * i.val + 1, by omega⟩) *
                ((x i).toNat : ℝ)) -
              (u ⟨2 * n, by omega⟩ - u ⟨2 * n + 1, by omega⟩)) := by
      intro u x
      dsimp only [dotProduct]
      let f_term (j : Fin m) : ℝ := A (.inl x) j * u j
      have hsplit_m : ∑ j : Fin m, f_term j =
          (∑ i : Fin n, (f_term ⟨2 * i.val, by omega⟩ + f_term ⟨2 * i.val + 1, by omega⟩)) +
            f_term ⟨2 * n, by omega⟩ + f_term ⟨2 * n + 1, by omega⟩ := by
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have h2n : ∑ j : Fin (2 * n), f_term j.castSucc.castSucc =
            ∑ i : Fin n, (f_term ⟨2 * i.val, by omega⟩ + f_term ⟨2 * i.val + 1, by omega⟩) := by
          let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
            { toFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
              invFun := fun k => (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩)
              left_inv := fun ⟨i, b⟩ => Prod.ext (Fin.ext (by dsimp; omega))
                (Fin.ext (by dsimp; omega))
              right_inv := fun k => Fin.ext (by dsimp; omega) }
          rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fin.sum_univ_two]
          simp only [e, Equiv.coe_fn_mk, Fin.val_zero, add_zero, Fin.val_one]
          rfl
        rw [h2n]; rfl
      rw [hsplit_m]
      have hpair : ∀ i : Fin n,
          f_term ⟨2 * i.val, by omega⟩ + f_term ⟨2 * i.val + 1, by omega⟩ =
            (if ltfEval w t x then (1 : ℝ) else -1) *
              ((u ⟨2 * i.val, by omega⟩ - u ⟨2 * i.val + 1, by omega⟩) * ((x i).toNat : ℝ)) := by
        intro i
        dsimp only [f_term, A, A_int]
        have h1 : 2 * i.val < 2 * n := by omega
        have h2 : 2 * i.val + 1 < 2 * n := by omega
        have h3 : (2 * i.val) % 2 = 0 := by omega
        have h4 : ¬ ((2 * i.val + 1) % 2 = 0) := by omega
        have hd1 : (⟨(2 * i.val) / 2, by omega⟩ : Fin n) = i := by ext; dsimp; omega
        have hd2 : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin n) = i := by ext; dsimp; omega
        simp only [h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte, hd1, hd2]
        cases ltfEval w t x <;> simp <;> ring
      have hlast1 : f_term ⟨2 * n, by omega⟩ =
          -(if ltfEval w t x then (1 : ℝ) else -1) * u ⟨2 * n, by omega⟩ := by
        dsimp only [f_term, A, A_int]
        have h1 : ¬ (2 * n < 2 * n) := by omega
        simp only [h1, ↓reduceDIte, ↓reduceIte]
        cases ltfEval w t x <;> simp
      have hlast2 : f_term ⟨2 * n + 1, by omega⟩ =
          (if ltfEval w t x then (1 : ℝ) else -1) * u ⟨2 * n + 1, by omega⟩ := by
        dsimp only [f_term, A, A_int]
        have h1 : ¬ (2 * n + 1 < 2 * n) := by omega
        have h2 : ¬ (2 * n + 1 = 2 * n) := by omega
        simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
        cases ltfEval w t x <;> simp
      simp_rw [hpair, hlast1, hlast2, ← Finset.mul_sum]
      ring
    have hdot_inr : ∀ (u : Fin m → ℝ) (k : Fin m), dotProduct (A (.inr k)) u = u k := by
      intro u k
      dsimp only [dotProduct, A, A_int]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk]
      · intro hk; exact absurd (mem_univ k) hk
    -- Construct initial feasible point `u0`.
    let u0 : Fin m → ℝ := fun j =>
      if h : j.val < 2 * n then
        let i : Fin n := ⟨j.val / 2, by omega⟩
        if j.val % 2 = 0 then max (w1 i) 0 else max (-w1 i) 0
      else if j.val = 2 * n then max t1 0 else max (-t1) 0
    have hu0_feas : ∀ a : ι, b a ≤ dotProduct (A a) u0 := by
      intro a
      cases a with
      | inr k =>
        rw [hdot_inr]; dsimp only [b, b_int, u0]
        split_ifs <;> simp
      | inl x =>
        rw [hdot_inl]; dsimp only [b, b_int]
        have hw1_eq : ∀ i : Fin n,
            u0 ⟨2 * i.val, by omega⟩ - u0 ⟨2 * i.val + 1, by omega⟩ = w1 i := by
          intro i
          dsimp only [u0]
          have h1 : 2 * i.val < 2 * n := by omega
          have h2 : 2 * i.val + 1 < 2 * n := by omega
          have h3 : (2 * i.val) % 2 = 0 := by omega
          have h4 : ¬ ((2 * i.val + 1) % 2 = 0) := by omega
          have hd1 : (⟨(2 * i.val) / 2, by omega⟩ : Fin n) = i := by ext; dsimp; omega
          have hd2 : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin n) = i := by ext; dsimp; omega
          simp only [h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte, hd1, hd2]
          rcases le_or_gt (w1 i) 0 with hle | hgt
          · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
          · rw [max_eq_left hgt.le, max_eq_right (by linarith)]; ring
        have ht1_eq : u0 ⟨2 * n, by omega⟩ - u0 ⟨2 * n + 1, by omega⟩ = t1 := by
          dsimp only [u0]
          have h1 : ¬ (2 * n < 2 * n) := by omega
          have h2 : ¬ (2 * n + 1 < 2 * n) := by omega
          have h3 : ¬ (2 * n + 1 = 2 * n) := by omega
          simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte]
          rcases le_or_gt t1 0 with hle | hgt
          · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
          · rw [max_eq_left hgt.le, max_eq_right (by linarith)]; ring
        simp_rw [hw1_eq, ht1_eq]
        cases hfx : ltfEval w t x
        · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_one]
          linarith [(hsep1 x).2 hfx]
        · simp only [↓reduceIte, Int.cast_one, one_mul]
          exact (hsep1 x).1 hfx
    -- Walk to a vertex (basic feasible solution) by induction on `m - finrank (V u)`.
    let Tight (u : Fin m → ℝ) : Finset ι := Finset.univ.filter fun a => dotProduct (A a) u = b a
    let V (u : Fin m → ℝ) : Submodule ℝ (Fin m → ℝ) := Submodule.span ℝ (A '' (Tight u : Set ι))
    have hvertex : ∀ gapDim : ℕ, ∀ u : Fin m → ℝ,
        (∀ a, b a ≤ dotProduct (A a) u) → m - Module.finrank ℝ (V u) ≤ gapDim →
        ∃ uStar : Fin m → ℝ, (∀ a, b a ≤ dotProduct (A a) uStar) ∧ V uStar = ⊤ := by
      intro gapDim
      induction gapDim with
      | zero =>
        intro u hfeas hgap
        have hdim_le : Module.finrank ℝ (V u) ≤ m := by
          calc Module.finrank ℝ (V u) ≤ Module.finrank ℝ (Fin m → ℝ) := Submodule.finrank_le _
            _ = m := Module.finrank_fin_fun ℝ
        have hdim_eq : Module.finrank ℝ (V u) = m := by omega
        exact ⟨u, hfeas, Submodule.eq_top_of_finrank_eq
          (hdim_eq.trans (Module.finrank_fin_fun ℝ).symm)⟩
      | succ gapDim ih =>
        intro u hfeas hgap
        by_cases hlt : Module.finrank ℝ (V u) < m
        · obtain ⟨d0, hd0_ne, hd0_ortho⟩ := exists_nonzero_ortho (V u) hlt
          -- Ensure `∃ k, d k < 0` by flipping `d0` to `-d0` if necessary.
          have hex_neg : ∃ d : Fin m → ℝ, (∀ v ∈ V u, dotProduct v d = 0) ∧ ∃ k, d k < 0 := by
            have hex_nz : ∃ k, d0 k ≠ 0 := by
              by_contra hall; push Not at hall; exact hd0_ne (funext hall)
            obtain ⟨k, hk⟩ := hex_nz
            rcases lt_or_gt_of_ne hk with hneg | hpos
            · exact ⟨d0, hd0_ortho, k, hneg⟩
            · exact ⟨-d0, fun v hv => by rw [dotProduct_neg, hd0_ortho v hv, neg_zero], k,
                by simp [hpos]⟩
          obtain ⟨d, hd_ortho, k0, hk0_neg⟩ := hex_neg
          let Block : Finset ι := Finset.univ.filter fun a => dotProduct (A a) d < 0
          have hBlock_ne : Block.Nonempty :=
            ⟨.inr k0, mem_filter.2 ⟨mem_univ _, by rw [hdot_inr]; exact hk0_neg⟩⟩
          let step (a : ι) : ℝ := (dotProduct (A a) u - b a) / (-dotProduct (A a) d)
          obtain ⟨aStar, haStar_mem, haStar_min⟩ := Block.exists_min_image step hBlock_ne
          let tStar : ℝ := step aStar
          have hAd_neg : dotProduct (A aStar) d < 0 := (mem_filter.1 haStar_mem).2
          have htStar_nn : 0 ≤ tStar := by
            dsimp only [tStar, step]
            exact div_nonneg (sub_nonneg.2 (hfeas aStar)) (by linarith)
          let u' : Fin m → ℝ := u + tStar • d
          have hu'_feas : ∀ a : ι, b a ≤ dotProduct (A a) u' := by
            intro a
            dsimp only [u']
            rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
            by_cases ha : dotProduct (A a) d < 0
            · have haB : a ∈ Block := mem_filter.2 ⟨mem_univ a, ha⟩
              have hle : tStar ≤ step a := haStar_min a haB
              dsimp only [step] at hle
              have hpos : 0 < -dotProduct (A a) d := by linarith
              rw [le_div_iff₀ hpos] at hle
              linarith
            · push Not at ha
              have := hfeas a
              nlinarith
          have hTight_sub : Tight u ⊆ Tight u' := by
            intro a ha
            have ha_eq : dotProduct (A a) u = b a := (mem_filter.1 ha).2
            have ha_memV : A a ∈ V u := Submodule.subset_span ⟨a, ha, rfl⟩
            have ha_orth : dotProduct (A a) d = 0 := hd_ortho (A a) ha_memV
            refine mem_filter.2 ⟨mem_univ a, ?_⟩
            dsimp only [u']
            rw [dotProduct_add, dotProduct_smul, smul_eq_mul, ha_eq, ha_orth, mul_zero, add_zero]
          have haStar_tight : aStar ∈ Tight u' := by
            refine mem_filter.2 ⟨mem_univ aStar, ?_⟩
            dsimp only [u', tStar, step]
            rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
            have hne : -dotProduct (A aStar) d ≠ 0 := by linarith
            have hmul : (dotProduct (A aStar) u - b aStar) / (-dotProduct (A aStar) d) *
                dotProduct (A aStar) d = -(dotProduct (A aStar) u - b aStar) := by
              rw [div_mul_eq_mul_div, div_eq_iff hne]
              ring
            linarith
          have hV_lt : V u < V u' := by
            refine lt_of_le_of_ne (Submodule.span_mono (Set.image_mono hTight_sub)) ?_
            intro heq
            have hmem : A aStar ∈ V u := heq ▸ Submodule.subset_span ⟨aStar, haStar_tight, rfl⟩
            have hzero := hd_ortho (A aStar) hmem
            linarith
          have hdim_lt : Module.finrank ℝ (V u) < Module.finrank ℝ (V u') :=
            Submodule.finrank_lt_finrank_of_lt hV_lt
          exact ih u' hu'_feas (by omega)
        · have hdim_le : Module.finrank ℝ (V u) ≤ m := by
            calc Module.finrank ℝ (V u) ≤ Module.finrank ℝ (Fin m → ℝ) := Submodule.finrank_le _
              _ = m := Module.finrank_fin_fun ℝ
          have hdim_eq : Module.finrank ℝ (V u) = m := by omega
          exact ⟨u, hfeas, Submodule.eq_top_of_finrank_eq
            (hdim_eq.trans (Module.finrank_fin_fun ℝ).symm)⟩
    obtain ⟨uStar, huStar_feas, huStar_top⟩ := hvertex m u0 hu0_feas (Nat.sub_le _ _)
    obtain ⟨fRow, hfRow_mem, hfRow_li⟩ :=
      exists_linIndep_rows_of_span_top (Tight uStar) A huStar_top
    -- Form `M_int : Matrix (Fin m) (Fin m) ℤ` and solve via adjugate / Cramer's rule.
    let M_int : Matrix (Fin m) (Fin m) ℤ := fun r j => A_int (fRow r) j
    let rhs_int : Fin m → ℤ := fun r => b_int (fRow r)
    let M_real : Matrix (Fin m) (Fin m) ℝ := (Int.castRingHom ℝ).mapMatrix M_int
    let rhs_real : Fin m → ℝ := fun r => (rhs_int r : ℝ)
    have hM_mul : M_real.mulVec uStar = rhs_real := by
      funext r
      have ht := (mem_filter.1 (hfRow_mem r)).2
      exact ht
    have hdet_ne : M_int.det ≠ 0 := by
      intro h0
      have hM_det0 : M_real.det = 0 := by
        dsimp only [M_real]
        rw [← RingHom.map_det (Int.castRingHom ℝ), h0, map_zero]
      obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hM_det0
      have hv_zero := (Fintype.linearIndependent_iff.1 hfRow_li) v (by
        funext j
        have hj := congrFun hv_mul j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        simp only [Matrix.vecMul, dotProduct, M_real, RingHom.mapMatrix_apply,
          Int.coe_castRingHom, M_int, Pi.zero_apply] at hj
        exact hj)
      exact hv_ne (funext hv_zero)
    have hadj_eq : (M_int.det : ℝ) • uStar = fun j => ((M_int.adjugate.mulVec rhs_int) j : ℝ) := by
      have h1 : M_real.adjugate.mulVec (M_real.mulVec uStar) = M_real.det • uStar := by
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [hM_mul] at h1
      have hdet_cast : M_real.det = (M_int.det : ℝ) := by
        dsimp only [M_real]
        rw [← RingHom.map_det (Int.castRingHom ℝ)]; rfl
      have hadj_cast : M_real.adjugate = (Int.castRingHom ℝ).mapMatrix M_int.adjugate := by
        dsimp only [M_real]
        exact (RingHom.map_adjugate (Int.castRingHom ℝ) M_int).symm
      rw [hdet_cast] at h1
      rw [← h1, hadj_cast]
      funext j
      simp [Matrix.mulVec, dotProduct, rhs_real, RingHom.mapMatrix_apply, Matrix.map_apply]
    let sgnD : ℤ := if 0 < M_int.det then 1 else -1
    let D : ℤ := |M_int.det|
    have hD_pos : 0 < D := abs_pos.2 hdet_ne
    have hD_eq : D = sgnD * M_int.det := by
      dsimp only [D, sgnD]
      split_ifs with hpos
      · rw [abs_of_pos hpos, one_mul]
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 hpos) hdet_ne)]; ring
    let v_int : Fin m → ℤ := fun j => sgnD * (M_int.adjugate.mulVec rhs_int) j
    have hv_eq : ∀ j : Fin m, (v_int j : ℝ) = (D : ℝ) * uStar j := by
      intro j
      have hj := congrFun hadj_eq j
      simp only [Pi.smul_apply, smul_eq_mul] at hj
      dsimp only [v_int]
      rw [hD_eq, Int.cast_mul, Int.cast_mul, ← hj]
      ring
    have hv_abs : ∀ j : Fin m, |v_int j| ≤ (Nat.factorial m : ℤ) := by
      intro j
      dsimp only [v_int]
      rw [abs_mul]
      have hsgn : |sgnD| = 1 := by dsimp only [sgnD]; split_ifs <;> norm_num
      rw [hsgn, one_mul]
      have hcram : (M_int.adjugate.mulVec rhs_int) j = (M_int.updateCol j rhs_int).det := by
        rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
      rw [hcram]
      refine abs_det_le_factorial _ fun r c => ?_
      by_cases hcj : c = j
      · subst hcj; simp only [Matrix.updateCol_self]; exact hb_abs _
      · simp only [Matrix.updateCol_ne hcj]; exact hA_abs _ _
    let w' : Fin n → ℤ := fun i =>
      v_int ⟨2 * i.val, by omega⟩ - v_int ⟨2 * i.val + 1, by omega⟩
    let t' : ℤ := v_int ⟨2 * n, by omega⟩ - v_int ⟨2 * n + 1, by omega⟩
    refine ⟨w', t', fun i => ?_, ?_, fun x => ?_⟩
    · calc |w' i| ≤ |v_int ⟨2 * i.val, by omega⟩| + |v_int ⟨2 * i.val + 1, by omega⟩| :=
            abs_sub _ _
        _ ≤ (Nat.factorial m : ℤ) + (Nat.factorial m : ℤ) :=
            add_le_add (hv_abs _) (hv_abs _)
        _ = 2 * (Nat.factorial (2 * n + 2) : ℤ) := by ring
    · calc |t'| ≤ |v_int ⟨2 * n, by omega⟩| + |v_int ⟨2 * n + 1, by omega⟩| := abs_sub _ _
        _ ≤ (Nat.factorial m : ℤ) + (Nat.factorial m : ℤ) := add_le_add (hv_abs _) (hv_abs _)
        _ = 2 * (Nat.factorial (2 * n + 2) : ℤ) := by ring
    · have hfeas_x := huStar_feas (.inl x)
      rw [hdot_inl] at hfeas_x
      dsimp only [b, b_int] at hfeas_x
      have hD_pos_r : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
      have hdiff_r : ((∑ i : Fin n, w' i * ((x i).toNat : ℤ) - t' : ℤ) : ℝ) =
          (D : ℝ) * ((∑ i : Fin n, (uStar ⟨2 * i.val, by omega⟩ -
              uStar ⟨2 * i.val + 1, by omega⟩) * ((x i).toNat : ℝ)) -
            (uStar ⟨2 * n, by omega⟩ - uStar ⟨2 * n + 1, by omega⟩)) := by
        push_cast
        dsimp only [w', t']
        push_cast
        simp_rw [hv_eq]
        rw [mul_sub, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_; ring
        · ring
      cases hfx : ltfEval w t x
      · simp only [hfx, Bool.false_eq_true, ↓reduceIte, Int.cast_one] at hfeas_x
        symm
        simp only [decide_eq_false_iff_not, not_le]
        have hlt_r : ((∑ i : Fin n, w' i * ((x i).toNat : ℤ) - t' : ℤ) : ℝ) < 0 := by
          rw [hdiff_r]; nlinarith
        have hlt_z : (∑ i : Fin n, w' i * ((x i).toNat : ℤ)) - t' < 0 := by exact_mod_cast hlt_r
        omega
      · simp only [hfx, ↓reduceIte, Int.cast_one, one_mul] at hfeas_x
        symm
        simp only [decide_eq_true_iff]
        have hge_r : 0 ≤ ((∑ i : Fin n, w' i * ((x i).toNat : ℤ) - t' : ℤ) : ℝ) := by
          rw [hdiff_r]; nlinarith
        have hge_z : 0 ≤ (∑ i : Fin n, w' i * ((x i).toNat : ℤ)) - t' := by exact_mod_cast hge_r
        omega
  · -- Degenerate case: `ltfEval w t x = true` for all `x`.
    refine ⟨fun _ => 0, 0, fun _ => by positivity, by positivity, fun x => ?_⟩
    have hnot : x ∉ S0 := fun hx => hS0 ⟨x, hx⟩
    have htrue : ltfEval w t x = true := by
      by_contra hf
      have hf' : ltfEval w t x = false := Bool.eq_false_iff.2 hf
      exact hnot (mem_filter.2 ⟨mem_univ x, hf'⟩)
    simp [htrue]

/-! ### Part 2: Binary / Base-`R` Expansion and Carry-Lookahead Helpers -/

/-- Binary expansion identity: if `a < 2 ^ L`, then
`∑ b : Fin L, (Nat.testBit a b.val).toNat * 2 ^ b.val = a`. -/
theorem sum_testBit_mul_two_pow {L a : ℕ} (ha : a < 2 ^ L) :
    ∑ b : Fin L, (Nat.testBit a b.val).toNat * 2 ^ b.val = a := by
  induction L generalizing a with
  | zero =>
    simp only [pow_zero] at ha
    simp [show a = 0 by omega]
  | succ L ih =>
    rw [Fin.sum_univ_succ]
    have hdiv : a / 2 < 2 ^ L := by
      have : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ, mul_comm]
      omega
    have h0 : (Nat.testBit a 0).toNat * 2 ^ 0 = a % 2 := by
      rw [Nat.testBit_zero, pow_zero, mul_one]
      rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]
    have hrest : ∑ b : Fin L, (Nat.testBit a b.succ.val).toNat * 2 ^ b.succ.val =
        2 * ∑ b : Fin L, (Nat.testBit (a / 2) b.val).toNat * 2 ^ b.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Fin.val_succ, ← Nat.testBit_div_two, pow_succ]
      ring
    rw [Fin.val_zero, h0, hrest, ih hdiv]
    omega

/-- Base-`R` expansion identity: if `R ≥ 2` and `Z < R ^ k`, then
`∑ m : Fin k, ((Z / R ^ m.val) % R) * R ^ m.val = Z`. -/
theorem sum_baseR_digits {R k Z : ℕ} (hR : 2 ≤ R) (hZ : Z < R ^ k) :
    ∑ m : Fin k, ((Z / R ^ m.val) % R) * R ^ m.val = Z := by
  induction k generalizing Z with
  | zero =>
    simp only [pow_zero] at hZ
    simp [show Z = 0 by omega]
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    have hdiv : Z / R < R ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      simpa [pow_succ, mul_comm] using hZ
    have hrest : ∑ m : Fin k, ((Z / R ^ m.succ.val) % R) * R ^ m.succ.val =
        R * ∑ m : Fin k, (((Z / R) / R ^ m.val) % R) * R ^ m.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Fin.val_succ, pow_succ, mul_comm (R ^ m.val) R, ← Nat.div_div_eq_div_mul]
      ring
    rw [Fin.val_zero, pow_zero, Nat.div_one, mul_one, hrest, ih hdiv]
    have := Nat.div_add_mod Z R
    omega

/-- **Base-`R` Carry-Lookahead Equivalence**: for any radix `R ≥ 2`, `M : ℕ`, digits
`D : Fin (M + 1) → ℕ` satisfying `D m ≤ 2 * R - 2`, and overflow `D_top : ℕ`:
`R ^ (M + 1) ≤ (∑ m, D m * R ^ m) + D_top * R ^ (M + 1)` iff
`1 ≤ D_top ∨ ∃ b, R ≤ D b ∧ ∀ k > b, R - 1 ≤ D k`. -/
theorem baseR_carry_lookahead {R M : ℕ} (hR : 2 ≤ R)
    (D : Fin (M + 1) → ℕ) (hD : ∀ m, D m ≤ 2 * R - 2) (D_top : ℕ) :
    R ^ (M + 1) ≤ (∑ m : Fin (M + 1), D m * R ^ m.val) + D_top * R ^ (M + 1) ↔
      1 ≤ D_top ∨ ∃ b : Fin (M + 1), R ≤ D b ∧ ∀ k : Fin (M + 1), b < k → R - 1 ≤ D k := by
  -- Auxiliary upper bound on `(M + 1)`-digit sum: `∑_{m=0}^M D m * R^m < 2 * R^(M + 1)`.
  have hsum_lt : ∀ {k : ℕ} (E : Fin k → ℕ), (∀ m, E m ≤ 2 * R - 2) →
      ∑ m : Fin k, E m * R ^ m.val < 2 * R ^ k := by
    intro k
    induction k with
    | zero => intro _ _; simp
    | succ k ih =>
      intro E hE
      rw [Fin.sum_univ_castSucc]
      have h1 := ih (fun m => E m.castSucc) (fun m => hE m.castSucc)
      have h2 := hE (Fin.last k)
      have hpow : R ^ (k + 1) = R * R ^ k := by rw [pow_succ, mul_comm]
      have hmul : E (Fin.last k) * R ^ k ≤ (2 * R - 2) * R ^ k := Nat.mul_le_mul_right _ h2
      have hmul2 : (2 * R - 2) * R ^ k + 2 * R ^ k = 2 * R ^ (k + 1) := by
        rw [← Nat.add_mul, hpow]
        have : 2 * R - 2 + 2 = 2 * R := by omega
        rw [this, mul_assoc]
      simp only [Fin.val_castSucc, Fin.val_last]
      omega
  induction M generalizing D_top with
  | zero =>
    have hsum1 : ∑ m : Fin (0 + 1), D m * R ^ m.val = D 0 := by
      rw [Fin.sum_univ_one]; simp
    rw [hsum1]
    have hR1 : R ^ (0 + 1) = R := by simp
    rw [hR1]
    constructor
    · intro h
      by_cases ht : 1 ≤ D_top
      · exact Or.inl ht
      · have ht0 : D_top = 0 := by omega
        rw [ht0, zero_mul, add_zero] at h
        exact Or.inr ⟨0, h, fun k hk => by omega⟩
    · rintro (ht | ⟨b, hb, _⟩)
      · have hle : R ≤ D_top * R := Nat.le_mul_of_pos_left R ht
        exact hle.trans (Nat.le_add_left _ _)
      · have hb0 : b = 0 := Fin.ext (by omega)
        rw [hb0] at hb
        exact hb.trans (Nat.le_add_right _ _)
  | succ M ih =>
    by_cases ht : 1 ≤ D_top
    · constructor
      · intro _; exact Or.inl ht
      · intro _
        have hle : R ^ (M + 2) ≤ D_top * R ^ (M + 2) := Nat.le_mul_of_pos_left _ ht
        exact hle.trans (Nat.le_add_left _ _)
    · have ht0 : D_top = 0 := by omega
      rw [ht0, zero_mul, add_zero, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      let SumLo := ∑ m : Fin (M + 1), D m.castSucc * R ^ m.val
      have hLo_lt : SumLo < 2 * R ^ (M + 1) :=
        hsum_lt (fun m => D m.castSucc) (fun m => hD m.castSucc)
      have hpow : R ^ (M + 2) = R * R ^ (M + 1) := by rw [pow_succ, mul_comm]
      by_cases hlast_ge : R ≤ D (Fin.last (M + 1))
      · constructor
        · intro _
          exact Or.inr ⟨Fin.last (M + 1), hlast_ge, fun k hk => by
            exfalso; exact not_lt_of_ge (Fin.le_last k) hk⟩
        · intro _
          have hle : R ^ (M + 2) ≤ D (Fin.last (M + 1)) * R ^ (M + 1) := by
            rw [hpow]; exact Nat.mul_le_mul_right _ hlast_ge
          exact hle.trans (Nat.le_add_left _ _)
      · by_cases hlast_eq : D (Fin.last (M + 1)) = R - 1
        · have hlhs : R ^ (M + 2) ≤ SumLo + D (Fin.last (M + 1)) * R ^ (M + 1) ↔
              R ^ (M + 1) ≤ SumLo := by
            rw [hlast_eq, hpow]
            have : (R - 1) * R ^ (M + 1) + R ^ (M + 1) = R * R ^ (M + 1) := by
              have h1 : (R - 1 + 1) * R ^ (M + 1) = R * R ^ (M + 1) := by
                congr 1; omega
              linarith
            omega
          rw [hlhs]
          have hih := ih (fun m => D m.castSucc) (fun m => hD m.castSucc) 0
          simp only [zero_mul, add_zero, show ¬ (1 ≤ 0) by omega, false_or] at hih
          dsimp only [SumLo]
          refine hih.trans ?_
          constructor
          · rintro ⟨b, hb, hprop⟩
            refine Or.inr ⟨b.castSucc, hb, fun k => ?_⟩
            refine Fin.lastCases ?_ (fun k' hk => ?_) k
            · intro _; rw [hlast_eq]
            · exact hprop k' (Fin.castSucc_lt_castSucc_iff.1 hk)
          · rintro (h1 | ⟨b, hb, hprop⟩)
            · omega
            · refine Fin.lastCases ?_ (fun b' hb' hprop' => ?_) b hb hprop
              · intro hb' _; omega
              · exact ⟨b', hb', fun k' hk' =>
                  hprop' k'.castSucc (Fin.castSucc_lt_castSucc_iff.2 hk')⟩
        · -- `D (last) ≤ R - 2`: both sides are false!
          have hlast_le : D (Fin.last (M + 1)) ≤ R - 2 := by omega
          have hfalse_lhs : ¬ (R ^ (M + 2) ≤ SumLo + D (Fin.last (M + 1)) * R ^ (M + 1)) := by
            have h1 : D (Fin.last (M + 1)) * R ^ (M + 1) ≤ (R - 2) * R ^ (M + 1) :=
              Nat.mul_le_mul_right _ hlast_le
            have h2 : (R - 2) * R ^ (M + 1) + 2 * R ^ (M + 1) = R ^ (M + 2) := by
              rw [← Nat.add_mul, hpow]; congr 1; omega
            omega
          have hfalse_rhs : ¬ (1 ≤ 0 ∨ ∃ b : Fin (M + 2),
              R ≤ D b ∧ ∀ k : Fin (M + 2), b < k → R - 1 ≤ D k) := by
            rintro (h1 | ⟨b, hb, hprop⟩)
            · omega
            · by_cases hbl : b = Fin.last (M + 1)
              · subst hbl; omega
              · have hlt : b < Fin.last (M + 1) := lt_of_le_of_ne (Fin.le_last b) hbl
                have := hprop (Fin.last (M + 1)) hlt
                omega
          exact iff_of_false hfalse_lhs hfalse_rhs

end CslibFrontier.Computability.Circuit.Boolean
