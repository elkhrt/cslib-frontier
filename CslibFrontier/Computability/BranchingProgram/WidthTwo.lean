module

public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import CslibFrontier.Probability.Fooling
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Width-2 Multi-Bit Layered Branching Programs and Low-Degree Decomposition

Defines `(k, t, n)` width-2 layered branching programs that read `k` input bits at each transition,
together with their `L₁`-bounded decomposition into `±1`-valued degree-`≤ k` polynomials over `𝔽₂`
and the resulting pseudorandomness transfer from degree-`k` polynomials to width-2 branching
programs.

## Main definitions

* `CslibFrontier.BranchingPrograms.Width2BP`: a layered width-2 branching program of length `t`
  over `n` Boolean variables reading `k` bits per transition.
* `CslibFrontier.BranchingPrograms.Width2BP.eval`: evaluation of a width-2 branching program.
* `CslibFrontier.BranchingPrograms.Width2BPClass`: the class of Boolean functions computed by a
  `(k, t, n)` width-2 branching program.
* `CslibFrontier.BranchingPrograms.F2PolyClass`: Boolean functions of `𝔽₂`-degree at most `k`.
* `CslibFrontier.BranchingPrograms.KDNF`: `k`-DNF Boolean formulas.

## Main results

* `CslibFrontier.BranchingPrograms.exists_signVal_decomp`: every Boolean function computed by a
  `(k, t, n)` width-2 branching program (`1 ≤ t`) admits a real linear combination
  `(-1)^f(x) = ∑ᵢ αᵢ (-1)^{gᵢ(x)}` with `gᵢ ∈ F2PolyClass n k` and `∑ᵢ |αᵢ| ≤ t`.
* `CslibFrontier.BranchingPrograms.fools_width2BPClass_of_f2PolyClass`: any distribution that
  `ε`-fools `F2PolyClass n k` also `(t * ε)`-fools `Width2BPClass k t n`.
* `CslibFrontier.BranchingPrograms.kdnf_mem_width2BPClass`,
  `CslibFrontier.BranchingPrograms.f2PolyClass_mem_width2BPClass`: every `k`-DNF with `s` terms
  and every degree-`≤ k` polynomial over `𝔽₂` is computed by a width-2 branching program.
-/

public section

namespace CslibFrontier.BranchingPrograms

open Finset Cslib Cslib.BitString
open scoped BigOperators

/-- The class of Boolean functions `f : {0, 1}^n → {0, 1}` of degree at most `k` over `𝔽₂`. -/
def F2PolyClass (n k : ℕ) : Set (BooleanFunction n) :=
  {f | (fun x => bitVal (ZMod 2) (f x)) ∈ lowDegree (ZMod 2) (Fin n) k}

/-- Membership characterization for `F2PolyClass`. -/
theorem mem_f2PolyClass_iff {n k : ℕ} {f : BooleanFunction n} :
    f ∈ F2PolyClass n k ↔ (fun x => bitVal (ZMod 2) (f x)) ∈ lowDegree (ZMod 2) (Fin n) k :=
  Iff.rfl

/-- Constant functions belong to `F2PolyClass n k`. -/
theorem const_mem_f2PolyClass (n k : ℕ) (b : Bool) :
    (fun _ : BitString n => b) ∈ F2PolyClass n k :=
  const_mem_lowDegree (R := ZMod 2) (ι := Fin n) k (bitVal (ZMod 2) b)

/-- Pointwise XOR of two degree-`≤ k` Boolean functions over `𝔽₂` has degree at most `k`. -/
theorem xor_mem_f2PolyClass {n k : ℕ} {f g : BooleanFunction n}
    (hf : f ∈ F2PolyClass n k) (hg : g ∈ F2PolyClass n k) :
    (fun x => f x ^^ g x) ∈ F2PolyClass n k := by
  have hadd : (fun x => bitVal (ZMod 2) (f x ^^ g x)) =
      (fun x => bitVal (ZMod 2) (f x)) + (fun x => bitVal (ZMod 2) (g x)) := by
    funext x
    simp only [Pi.add_apply]
    cases f x <;> cases g x <;> decide
  rw [F2PolyClass, Set.mem_ofPred_eq, hadd]
  exact Submodule.add_mem _ hf hg

/-- Pullback of a low-degree function along any coordinate map `ρ : ι → κ` preserves degree. -/
theorem comp_mem_lowDegree {R : Type*} [CommRing R] {ι κ : Type*} {D : ℕ}
    (ρ : ι → κ) {h : (ι → Bool) → R} (hh : h ∈ lowDegree R ι D) :
    (fun x : κ → Bool => h (x ∘ ρ)) ∈ lowDegree R κ D := by
  classical
  refine (Submodule.span_le.2 ?_ : lowDegree R ι D ≤
    (lowDegree R κ D).comap (LinearMap.funLeft R R fun (x : κ → Bool) => x ∘ ρ)) hh
  rintro _ ⟨S, hS, rfl⟩
  change (fun x : κ → Bool => monomial R S (x ∘ ρ)) ∈ lowDegree R κ D
  have heq : (fun x : κ → Bool => monomial R S (x ∘ ρ)) = monomial R (S.image ρ) := by
    funext x
    simp only [monomial_apply, Function.comp_apply, mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
  rw [heq]
  exact monomial_mem_lowDegree (card_image_le.trans hS)

/-- Any Boolean function depending only on `k` coordinates `x ∘ ρ` has `𝔽₂`-degree at most `k`. -/
theorem comp_mem_f2PolyClass {n k : ℕ} (ρ : Fin k → Fin n) (p : BitString k → Bool) :
    (fun x : BitString n => p (x ∘ ρ)) ∈ F2PolyClass n k := by
  have hp : (fun y : BitString k => bitVal (ZMod 2) (p y)) ∈ lowDegree (ZMod 2) (Fin k) k := by
    simpa only [Fintype.card_fin] using
      mem_lowDegree_self (R := ZMod 2) (fun y : BitString k => bitVal (ZMod 2) (p y))
  exact comp_mem_lowDegree ρ hp

/-- Twice the `{0, 1}`-expectation gap equals the `±1`-expectation gap. -/
theorem two_mul_abs_bitVal_sub_eq_abs_signVal_sub {n : ℕ} (D : PMF (BitString n))
    (f : BooleanFunction n) :
    2 * |∑ x, (D x).toReal * bitVal ℝ (f x) - 𝔼 x, bitVal ℝ (f x)| =
      |∑ x, (D x).toReal * signVal (f x) - 𝔼 x, signVal (f x)| := by
  have h1 : ∑ x, (D x).toReal * signVal (f x) =
      1 - 2 * ∑ x, (D x).toReal * bitVal ℝ (f x) := by
    simp only [signVal_eq_one_sub_two_mul_bitVal, mul_sub, mul_one, sum_sub_distrib,
      Cslib.Probability.PMF.sum_toReal, mul_sum]
    congr 1
    exact sum_congr rfl fun x _ => by ring
  have h2 : 𝔼 x : BitString n, signVal (f x) = 1 - 2 * 𝔼 x, bitVal ℝ (f x) := by
    simp only [signVal_eq_one_sub_two_mul_bitVal, expect_sub_distrib, expect_const univ_nonempty,
      Fintype.expect_eq_sum_div_card, ← mul_sum, mul_div_assoc]
  rw [h1, h2]
  have hsub :
      1 - 2 * ∑ x, (D x).toReal * bitVal ℝ (f x) - (1 - 2 * 𝔼 x, bitVal ℝ (f x)) =
        -(2 * (∑ x, (D x).toReal * bitVal ℝ (f x) - 𝔼 x, bitVal ℝ (f x))) := by ring
  rw [hsub, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

/-- A layered width-2 branching program with `t` layers (`t - 1` transitions), starting at node
`false` in layer `1` and reading `k` coordinates of an `n`-bit input at each transition. -/
@[ext]
structure Width2BP (k t n : ℕ) where
  /-- Input coordinates queried at each transition `j < t - 1`. -/
  vars : Fin (t - 1) → Fin k → Fin n
  /-- Transition function at layer `j`, mapping current state and queried `k`-bit block to next
  state. -/
  step : Fin (t - 1) → Bool → BitString k → Bool

namespace Width2BP

/-- Evaluate a width-2 branching program on input `x : BitString n`. -/
def eval {k t n : ℕ} (B : Width2BP k t n) (x : BitString n) : Bool :=
  Fin.foldl (t - 1) (fun s j => B.step j s (x ∘ B.vars j)) false

/-- Prefix truncation of a `(k, t + 2, n)` width-2 branching program to `t + 1` layers. -/
def prefixBP {k t n : ℕ} (B : Width2BP k (t + 2) n) : Width2BP k (t + 1) n where
  vars j := B.vars j.castSucc
  step j := B.step j.castSucc

/-- Unfolding lemma for `Width2BP.eval`. -/
theorem eval_eq_foldl {k t n : ℕ} (B : Width2BP k t n) (x : BitString n) :
    B.eval x = Fin.foldl (t - 1) (fun s j => B.step j s (x ∘ B.vars j)) false := by
  rfl

@[simp]
theorem eval_zero {k n : ℕ} (B : Width2BP k 0 n) (x : BitString n) : B.eval x = false := by
  simp [eval]

@[simp]
theorem eval_one {k n : ℕ} (B : Width2BP k 1 n) (x : BitString n) : B.eval x = false := by
  simp [eval]

@[simp]
theorem eval_two {k n : ℕ} (B : Width2BP k 2 n) (x : BitString n) :
    B.eval x = B.step 0 false (x ∘ B.vars 0) := by
  unfold eval
  change Fin.foldl 1 (fun s j => B.step j s (x ∘ B.vars j)) false = _
  rw [Fin.foldl_succ]
  rfl

/-- Evaluating a `(k, t + 2, n)` width-2 branching program applies the final transition to
`prefixBP.eval x`. -/
theorem eval_succ_succ {k t n : ℕ} (B : Width2BP k (t + 2) n) (x : BitString n) :
    B.eval x = B.step (Fin.last t) (B.prefixBP.eval x) (x ∘ B.vars (Fin.last t)) := by
  unfold eval prefixBP
  change Fin.foldl (t + 1) (fun s j => B.step j s (x ∘ B.vars j)) false = _
  rw [Fin.foldl_succ_last]
  rfl

end Width2BP

/-- Boolean functions computed by a `(k, t, n)` width-2 branching program. -/
def Width2BPClass (k t n : ℕ) : Set (BooleanFunction n) :=
  {f | ∃ B : Width2BP k t n, B.eval = f}

/-- Membership characterization for `Width2BPClass`. -/
theorem mem_width2BPClass_iff {k t n : ℕ} {f : BooleanFunction n} :
    f ∈ Width2BPClass k t n ↔ ∃ B : Width2BP k t n, B.eval = f :=
  Iff.rfl

private theorem signVal_cond_eq (z b₀ b₁ : Bool) :
    signVal (if z then b₁ else b₀) =
      (signVal b₀ - signVal b₁) / 2 * signVal z + (signVal b₀ + signVal b₁) / 2 := by
  cases z <;> simp only [signVal_false, signVal_true, Bool.false_eq_true, ↓reduceIte] <;> ring

private theorem exists_signVal_decomp_aux (k n : ℕ) :
    ∀ (steps : ℕ) (B : Width2BP k (steps + 1) n),
      ∃ (s : ℕ) (α : Fin s → ℝ) (g : Fin s → BooleanFunction n),
        (∀ x, signVal (B.eval x) = ∑ i, α i * signVal (g i x)) ∧
        (∀ i, g i ∈ F2PolyClass n k) ∧
        ∑ i, |α i| ≤ (steps + 1 : ℕ)
  | 0, B => by
    refine ⟨1, fun _ => 1, fun _ _ => false, fun x => ?_, fun _ => const_mem_f2PolyClass n k false,
      by simp⟩
    simp [Width2BP.eval_one]
  | 1, B => by
    refine ⟨1, fun _ => 1, fun _ => B.eval, fun x => by simp, fun _ => ?_, by norm_num⟩
    have heq : B.eval = fun x => B.step 0 false (x ∘ B.vars 0) := funext B.eval_two
    rw [heq]
    exact comp_mem_f2PolyClass (B.vars 0) (B.step 0 false)
  | steps + 2, B => by
    obtain ⟨s, α, g, hrep, hdeg, hnorm⟩ := exists_signVal_decomp_aux k n (steps + 1) B.prefixBP
    let ρ : Fin k → Fin n := B.vars (Fin.last (steps + 1))
    let P : Bool → BitString k → Bool := B.step (Fin.last (steps + 1))
    let p₀ : BooleanFunction n := fun x => P false (x ∘ ρ)
    let p₁ : BooleanFunction n := fun x => P true (x ∘ ρ)
    have hp₀ : p₀ ∈ F2PolyClass n k := comp_mem_f2PolyClass ρ (P false)
    have hp₁ : p₁ ∈ F2PolyClass n k := comp_mem_f2PolyClass ρ (P true)
    let boolFin2 : Bool ≃ Fin 2 :=
      { toFun := fun b => if b then 1 else 0
        invFun := fun i => decide (i = 1)
        left_inv := fun b => by cases b <;> decide
        right_inv := fun i => by fin_cases i <;> decide }
    let e : (Fin s ⊕ Fin s) ⊕ Bool ≃ Fin (s + s + 2) :=
      (Equiv.sumCongr finSumFinEquiv boolFin2).trans finSumFinEquiv
    let β₀ : (Fin s ⊕ Fin s) ⊕ Bool → ℝ
      | .inl (.inl i) => α i / 2
      | .inl (.inr i) => -(α i / 2)
      | .inr false => 1 / 2
      | .inr true => 1 / 2
    let h₀ : (Fin s ⊕ Fin s) ⊕ Bool → BooleanFunction n
      | .inl (.inl i) => fun x => p₀ x ^^ g i x
      | .inl (.inr i) => fun x => p₁ x ^^ g i x
      | .inr false => p₀
      | .inr true => p₁
    refine ⟨s + s + 2, fun i => β₀ (e.symm i), fun i => h₀ (e.symm i), ?_, ?_, ?_⟩
    · intro x
      rw [Fintype.sum_equiv e.symm _ (fun u => β₀ u * signVal (h₀ u x)) (fun _ => rfl)]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
      simp only [β₀, h₀, signVal_xor]
      have hstep : B.eval x = if B.prefixBP.eval x then p₁ x else p₀ x := by
        rw [B.eval_succ_succ x]
        cases B.prefixBP.eval x <;> rfl
      rw [hstep, signVal_cond_eq, hrep x]
      have hsum₁ :
          ∑ i : Fin s, α i / 2 * (signVal (p₀ x) * signVal (g i x)) =
            signVal (p₀ x) / 2 * ∑ i : Fin s, α i * signVal (g i x) := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
      have hsum₂ :
          ∑ i : Fin s, -(α i / 2) * (signVal (p₁ x) * signVal (g i x)) =
            -(signVal (p₁ x) / 2) * ∑ i : Fin s, α i * signVal (g i x) := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
      rw [hsum₁, hsum₂]
      ring
    · intro j
      dsimp only
      rcases hu : e.symm j with (i | i) | (⟨⟩ | ⟨⟩)
      · exact xor_mem_f2PolyClass hp₀ (hdeg i)
      · exact xor_mem_f2PolyClass hp₁ (hdeg i)
      · exact hp₀
      · exact hp₁
    · rw [Fintype.sum_equiv e.symm _ (fun u => |β₀ u|) (fun _ => rfl)]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
      simp only [β₀, abs_neg, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2), ← sum_div]
      push_cast at hnorm ⊢
      linarith

/-- Every Boolean function computed by a `(k, t, n)` width-2 branching program (`1 ≤ t`) admits an
`L₁`-bounded real linear combination `(-1)^f(x) = ∑ᵢ αᵢ (-1)^{gᵢ(x)}` of degree-`≤ k` polynomials
with `∑ᵢ |αᵢ| ≤ t`. -/
theorem exists_signVal_decomp {k t n : ℕ} (ht : 1 ≤ t) {f : BooleanFunction n}
    (hf : f ∈ Width2BPClass k t n) :
    ∃ (s : ℕ) (α : Fin s → ℝ) (g : Fin s → BooleanFunction n),
      (∀ x, signVal (f x) = ∑ i, α i * signVal (g i x)) ∧
      (∀ i, g i ∈ F2PolyClass n k) ∧
      ∑ i, |α i| ≤ t := by
  rw [mem_width2BPClass_iff] at hf
  obtain ⟨B, rfl⟩ := hf
  cases t with
  | zero => omega
  | succ steps => exact exists_signVal_decomp_aux k n steps B

/-- Any distribution `D` on `{0, 1}^n` that `ε`-fools every Boolean function of `𝔽₂`-degree at most
`k` also `(t * ε)`-fools every function computed by a `(k, t, n)` width-2 branching program. -/
theorem fools_width2BPClass_of_f2PolyClass {k t n : ℕ} {D : PMF (BitString n)} {ε : ℝ}
    (hD : ∀ g ∈ F2PolyClass n k, Fools D ε fun x => bitVal ℝ (g x)) :
    ∀ f ∈ Width2BPClass k t n, Fools D (t * ε) fun x => bitVal ℝ (f x) := by
  have hε0 : 0 ≤ ε := by
    have h0 := hD (fun _ => false) (const_mem_f2PolyClass n k false)
    rw [Fools] at h0
    exact (abs_nonneg _).trans h0
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · intro f hf
    rw [mem_width2BPClass_iff] at hf
    obtain ⟨B, rfl⟩ := hf
    have hconst : B.eval = fun _ => false := funext fun x => B.eval_zero x
    rw [hconst, Fools]
    have hunif : 𝔼 _ : BitString n, bitVal ℝ false = 0 := by simp [bitVal]
    have hsum : ∑ x : BitString n, (D x).toReal * bitVal ℝ false = 0 := by simp [bitVal]
    rw [hsum, hunif, sub_self, abs_zero]
    simp
  · intro f hf
    obtain ⟨s, α, g, hrep, hdeg, hnorm⟩ := exists_signVal_decomp ht hf
    rw [Fools]
    have hlin :
        ∑ x, (D x).toReal * signVal (f x) - 𝔼 x, signVal (f x) =
          ∑ i : Fin s, α i *
            (∑ x, (D x).toReal * signVal (g i x) - 𝔼 x, signVal (g i x)) := by
      have hDsum :
          ∑ x, (D x).toReal * signVal (f x) =
            ∑ i : Fin s, α i * ∑ x, (D x).toReal * signVal (g i x) := by
        simp_rw [hrep, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring
      have hUsum :
          𝔼 x : BitString n, signVal (f x) =
            ∑ i : Fin s, α i * 𝔼 x : BitString n, signVal (g i x) := by
        simp_rw [hrep, Fintype.expect_eq_sum_div_card]
        rw [sum_comm, sum_div]
        refine sum_congr rfl fun i _ => ?_
        rw [← mul_sum, mul_div_assoc]
      rw [hDsum, hUsum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => (mul_sub _ _ _).symm
    have hbound :
        2 * |∑ x, (D x).toReal * bitVal ℝ (f x) - 𝔼 x, bitVal ℝ (f x)| ≤ 2 * (t * ε) := by
      calc 2 * |∑ x, (D x).toReal * bitVal ℝ (f x) - 𝔼 x, bitVal ℝ (f x)|
          = |∑ x, (D x).toReal * signVal (f x) - 𝔼 x, signVal (f x)| :=
            two_mul_abs_bitVal_sub_eq_abs_signVal_sub D f
        _ = |∑ i : Fin s, α i *
              (∑ x, (D x).toReal * signVal (g i x) - 𝔼 x, signVal (g i x))| := by
            rw [hlin]
        _ ≤ ∑ i : Fin s, |α i *
              (∑ x, (D x).toReal * signVal (g i x) - 𝔼 x, signVal (g i x))| :=
            abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin s, |α i| *
              (2 * |∑ x, (D x).toReal * bitVal ℝ (g i x) - 𝔼 x, bitVal ℝ (g i x)|) := by
            refine sum_congr rfl fun i _ => ?_
            rw [abs_mul, two_mul_abs_bitVal_sub_eq_abs_signVal_sub D (g i)]
        _ ≤ ∑ i : Fin s, |α i| * (2 * ε) := by
            refine sum_le_sum fun i _ => ?_
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hD (g i) (hdeg i)) (by norm_num)) (abs_nonneg _)
        _ = (∑ i : Fin s, |α i|) * (2 * ε) := (sum_mul _ _ _).symm
        _ ≤ t * (2 * ε) := mul_le_mul_of_nonneg_right hnorm (by linarith)
        _ = 2 * (t * ε) := by ring
    linarith

/-- A `k`-DNF formula with `s` terms over `n` Boolean variables. -/
@[ext]
structure KDNF (k s n : ℕ) where
  /-- Variable indices in each term. -/
  vars : Fin s → Fin k → Fin n
  /-- Literal polarity (`true` for positive, `false` for negated). -/
  pol : Fin s → Fin k → Bool

/-- Evaluate a `k`-DNF formula on an `n`-bit input. -/
def KDNF.eval {k s n : ℕ} (φ : KDNF k s n) (x : BitString n) : Bool :=
  decide (∃ j : Fin s, ∀ r : Fin k, x (φ.vars j r) = φ.pol j r)

/-- Every `k`-DNF with `s` terms is computed by a `(k, s + 1, n)` width-2 branching program. -/
theorem kdnf_mem_width2BPClass {k s n : ℕ} (φ : KDNF k s n) :
    φ.eval ∈ Width2BPClass k (s + 1) n := by
  rw [mem_width2BPClass_iff]
  let B : Width2BP k (s + 1) n :=
    { vars := fun j => φ.vars j
      step := fun j acc block => acc || decide (∀ r : Fin k, block r = φ.pol j r) }
  refine ⟨B, funext fun x => ?_⟩
  have hfold : ∀ (m : ℕ) (hm : m ≤ s),
      Fin.foldl m (fun acc (j : Fin m) =>
        acc || decide (∀ r : Fin k, x (φ.vars ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩ r) =
          φ.pol ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩ r)) false =
      decide (∃ j : Fin m, ∀ r : Fin k,
        x (φ.vars ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩ r) =
          φ.pol ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩ r) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.foldl_succ_last]
      simp only [Fin.val_castSucc]
      rw [ih (Nat.le_of_succ_le hm)]
      rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff,
        decide_eq_true_iff, Fin.exists_fin_succ']
      rfl
  simpa [Width2BP.eval_eq_foldl, B, KDNF.eval] using hfold s le_rfl

/-- Every Boolean function of `𝔽₂`-degree at most `k` on `n ≥ 1` variables is computed by a
`(k, t, n)` width-2 branching program for some `t ≥ 1`. -/
theorem f2PolyClass_mem_width2BPClass {k n : ℕ} (hn : 1 ≤ n) {f : BooleanFunction n}
    (hf : f ∈ F2PolyClass n k) : ∃ t : ℕ, 1 ≤ t ∧ f ∈ Width2BPClass k t n := by
  have hfold_add : ∀ (s₁ s₂ : ℕ) (u : Fin (s₁ + s₂) → Bool),
      Fin.foldl (s₁ + s₂) (fun acc j => acc ^^ u j) false =
        (Fin.foldl s₁ (fun acc j => acc ^^ u (Fin.castAdd s₂ j)) false ^^
          Fin.foldl s₂ (fun acc j => acc ^^ u (Fin.natAdd s₁ j)) false) := by
    intro s₁ s₂
    induction s₂ with
    | zero => intro u; simp
    | succ s₂ ih =>
      intro u
      change Fin.foldl (s₁ + s₂ + 1) (fun acc j => acc ^^ u j) false = _
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last, ih (fun j => u j.castSucc)]
      have h1 : ∀ j : Fin s₁, (Fin.castAdd s₂ j).castSucc = Fin.castAdd (s₂ + 1) j := fun _ => rfl
      have h2 : ∀ j : Fin s₂, (Fin.natAdd s₁ j).castSucc = Fin.natAdd s₁ j.castSucc := fun _ => by
        ext; simp
      have h3 : Fin.last (s₁ + s₂) = Fin.natAdd s₁ (Fin.last s₂) := by ext; simp
      simp_rw [h1, h2, h3]
      cases Fin.foldl s₁ (fun acc j => acc ^^ u (Fin.castAdd (s₂ + 1) j)) false <;>
        cases Fin.foldl s₂ (fun acc j => acc ^^ u (Fin.natAdd s₁ j.castSucc)) false <;>
        cases u (Fin.natAdd s₁ (Fin.last s₂)) <;> rfl
  let P : (BitString n → ZMod 2) → Prop := fun g =>
    ∃ (s : ℕ) (vars : Fin s → Fin k → Fin n) (terms : Fin s → BitString k → Bool),
      ∀ x : BitString n, g x =
        bitVal (ZMod 2) (Fin.foldl s (fun acc j => acc ^^ terms j (x ∘ vars j)) false)
  have hP : P (fun x => bitVal (ZMod 2) (f x)) := by
    refine Submodule.span_induction (p := fun g _ => P g) ?_ ?_ ?_ ?_ (mem_f2PolyClass_iff.mp hf)
    · rintro _ ⟨S, hS, rfl⟩
      let e : Fin S.card ≃ S := S.equivFin.symm
      let v : Fin k → Fin n := fun r =>
        if hr : r.val < S.card then (e ⟨r.val, hr⟩).1 else ⟨0, hn⟩
      let term : BitString k → Bool := fun block =>
        decide (∀ r : Fin k, r.val < S.card → block r = true)
      refine ⟨1, fun _ => v, fun _ => term, fun x => ?_⟩
      change monomial (ZMod 2) S x = bitVal (ZMod 2) (false ^^ term (x ∘ v))
      rw [Bool.false_xor, monomial_apply]
      have hiff : (∀ r : Fin k, r.val < S.card → (x ∘ v) r = true) ↔ ∀ i ∈ S, x i = true := by
        constructor
        · intro h i hi
          let j : Fin S.card := e.symm ⟨i, hi⟩
          have hr : j.val < k := Nat.lt_of_lt_of_le j.isLt hS
          have hxr := h ⟨j.val, hr⟩ j.isLt
          have hvj : v ⟨j.val, hr⟩ = i := by
            simp only [v, j.isLt, ↓reduceDIte]
            exact congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
          simpa only [Function.comp_apply, hvj] using hxr
        · intro h r hr
          simp only [Function.comp_apply, v, hr, ↓reduceDIte]
          exact h (e ⟨r.val, hr⟩).1 (e ⟨r.val, hr⟩).2
      by_cases hmon : ∀ i ∈ S, x i = true
      · have ht : term (x ∘ v) = true := decide_eq_true (hiff.mpr hmon)
        rw [ite_eq_left hmon, ht]
        rfl
      · have ht : term (x ∘ v) = false := decide_eq_false (fun h => hmon (hiff.mp h))
        rw [ite_eq_right hmon, ht]
        rfl
    · exact ⟨0, Fin.elim0, Fin.elim0, fun _ => rfl⟩
    · rintro g₁ g₂ _ _ ⟨s₁, vars₁, terms₁, h₁⟩ ⟨s₂, vars₂, terms₂, h₂⟩
      refine ⟨s₁ + s₂, Fin.addCases vars₁ vars₂, Fin.addCases terms₁ terms₂, fun x => ?_⟩
      rw [Pi.add_apply, h₁ x, h₂ x, hfold_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
      generalize Fin.foldl s₁ (fun acc j => acc ^^ terms₁ j (x ∘ vars₁ j)) false = b₁
      generalize Fin.foldl s₂ (fun acc j => acc ^^ terms₂ j (x ∘ vars₂ j)) false = b₂
      cases b₁ <;> cases b₂ <;> rfl
    · rintro c g _ ⟨s, vars, terms, h⟩
      fin_cases c
      · refine ⟨0, Fin.elim0, Fin.elim0, fun x => ?_⟩
        change (0 : ZMod 2) * g x = bitVal (ZMod 2) false
        simp [bitVal]
      · refine ⟨s, vars, terms, fun x => ?_⟩
        change (1 : ZMod 2) * g x = _
        rw [one_mul]
        exact h x
  obtain ⟨s, vars, terms, h⟩ := hP
  let B : Width2BP k (s + 1) n :=
    { vars := vars
      step := fun j acc block => acc ^^ terms j block }
  refine ⟨s + 1, Nat.succ_le_succ (Nat.zero_le _),
    mem_width2BPClass_iff.mpr ⟨B, funext fun x => ?_⟩⟩
  have hx : bitVal (ZMod 2) (f x) = bitVal (ZMod 2) (B.eval x) := by
    rw [B.eval_eq_foldl]
    exact h x
  cases hf' : f x <;> cases hB' : B.eval x <;> simp_all [bitVal]

end CslibFrontier.BranchingPrograms
