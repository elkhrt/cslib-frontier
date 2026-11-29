module

public import CslibFrontier.Computability.Circuit.Arithmetic.Symmetric.HenselNewton

/-!
# Arithmetic Circuits for Power-Series Inversion and Approximate Vieta Roots

Constructs small arithmetic circuits implementing iterative formal power-series inversion and
simultaneous polynomial Newton approximation of the shifted Vieta roots:

* Power-series inverse iteration `p_{k+1} = p_k · (2 - g · p_k)` (`invIter`,
  `invIter_one_sub_mul_modIdealPow`, `invIter_modIdealPow_inv`,
  `arithCircuitComplexity_invIter_le`).
* Simultaneous `n`-output arithmetic circuit of size `O(n^2 ℓ + n ℓ^2)` computing degree-`2^ℓ`
  modular approximations to all `n` Vieta power-series roots (`polyNewtonIter`,
  `polyNewtonIter_modIdealPow`, `exists_circuit_approx_vietaRoots`,
  `arithMultiComplexity_approx_vietaRoots_le`).
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open Cslib.Circuits Cslib.Circuits.Arithmetic Finset

universe u

/-! ### Iterative formal power-series inversion -/

section InverseIteration

variable {K : Type u} [Field K]

/-- Newton inverse iteration: given `g ∈ K[u_1, …, u_n]` with `g(0) ≠ 0`,
`p_0 = 1 / g(0)` and `p_{k+1} = p_k · (2 - g · p_k)`. -/
noncomputable def invIter {n : ℕ} (g : MvPolynomial (Fin n) K) : ℕ → MvPolynomial (Fin n) K
  | 0 => MvPolynomial.C (MvPolynomial.constantCoeff g)⁻¹
  | k + 1 => invIter g k * (2 - g * invIter g k)

/-- Quadratic convergence of power-series inverse iteration:
`1 - g · p_k ∈ I^{2^k}` for every `k : ℕ`. -/
theorem invIter_one_sub_mul_modIdealPow {n : ℕ} {g : MvPolynomial (Fin n) K}
    (hg : MvPolynomial.constantCoeff g ≠ 0) (k : ℕ) :
    ModIdealPow (2 ^ k)
      (1 - (g : MvPowerSeries (Fin n) K) * (invIter g k : MvPowerSeries (Fin n) K)) 0 := by
  induction k with
  | zero =>
    rw [pow_zero, modIdealPow_one_iff, map_zero, map_sub, map_one, map_mul]
    have hcg : MvPowerSeries.constantCoeff (g : MvPowerSeries (Fin n) K) =
        MvPolynomial.constantCoeff g := rfl
    have hcp : MvPowerSeries.constantCoeff (invIter g 0 : MvPowerSeries (Fin n) K) =
        (MvPolynomial.constantCoeff g)⁻¹ := by
      simp [invIter]
    rw [hcg, hcp, mul_inv_cancel₀ hg, sub_self]
  | succ k ih =>
    have hsq :
        1 - (g : MvPowerSeries (Fin n) K) * (invIter g (k + 1) : MvPowerSeries (Fin n) K) =
          (1 - (g : MvPowerSeries (Fin n) K) * (invIter g k : MvPowerSeries (Fin n) K)) ^ 2 := by
      have hcoe : (invIter g (k + 1) : MvPowerSeries (Fin n) K) =
          (invIter g k : MvPowerSeries (Fin n) K) *
            (2 - (g : MvPowerSeries (Fin n) K) * (invIter g k : MvPowerSeries (Fin n) K)) := by
        rw [invIter, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_mul, map_sub, map_mul,
          map_ofNat]
        simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply]
      rw [hcoe]
      ring
    rw [hsq, pow_succ']
    exact ih.sq_zero

/-- Inverse congruence form: if `g(0) ≠ 0`, then `p_ℓ ≡ g⁻¹ mod I^{2^ℓ}`. -/
theorem invIter_modIdealPow_inv {n : ℕ} {g : MvPolynomial (Fin n) K}
    (hg : MvPolynomial.constantCoeff g ≠ 0) (ℓ : ℕ) :
    ModIdealPow (2 ^ ℓ) (invIter g ℓ : MvPowerSeries (Fin n) K)
      (g : MvPowerSeries (Fin n) K)⁻¹ := by
  have h1 := invIter_one_sub_mul_modIdealPow hg ℓ
  rw [modIdealPow_iff_sub_zero]
  have hcg : MvPowerSeries.constantCoeff (g : MvPowerSeries (Fin n) K) ≠ 0 := hg
  have hdiff : (invIter g ℓ : MvPowerSeries (Fin n) K) - (g : MvPowerSeries (Fin n) K)⁻¹ =
      -(g : MvPowerSeries (Fin n) K)⁻¹ *
        (1 - (g : MvPowerSeries (Fin n) K) * (invIter g ℓ : MvPowerSeries (Fin n) K)) := by
    calc
      (invIter g ℓ : MvPowerSeries (Fin n) K) - (g : MvPowerSeries (Fin n) K)⁻¹
          = -(g : MvPowerSeries (Fin n) K)⁻¹ +
              ((g : MvPowerSeries (Fin n) K)⁻¹ * (g : MvPowerSeries (Fin n) K)) *
                (invIter g ℓ : MvPowerSeries (Fin n) K) := by
            rw [MvPowerSeries.inv_mul_cancel _ hcg, one_mul]
            ring
      _ = -(g : MvPowerSeries (Fin n) K)⁻¹ *
            (1 - (g : MvPowerSeries (Fin n) K) * (invIter g ℓ : MvPowerSeries (Fin n) K)) := by
            ring
  rw [hdiff]
  exact h1.mul_left_zero (-(g : MvPowerSeries (Fin n) K)⁻¹)

/-- Synthesis bound for power-series inversion: given `g` available in `s`, `invIter g ℓ` (on
symbolic inputs `x`) can be synthesized in at most `4 * ℓ + 3` additional gates. -/
theorem synthesis_invIter {n : ℕ}
    {s : Set ((Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K)}
    {G : (Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K}
    (hG : G ∈ s) (c₀ : K) (ℓ : ℕ) :
    Synthesis (arithInterpretationWith K MvPolynomial.C) s
      {Nat.rec
        (motive := fun _ ↦ (Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K)
        (fun _ ↦ MvPolynomial.C c₀)
        (fun _ prev x ↦ prev x * (MvPolynomial.C 2 + MvPolynomial.C (-1) * (G x * prev x))) ℓ}
      (4 * ℓ + 3) := by
  let pFn : ℕ → (Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K :=
    Nat.rec (motive := fun _ ↦ (Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K)
      (fun _ ↦ MvPolynomial.C c₀)
      (fun _ prev x ↦ prev x * (MvPolynomial.C 2 + MvPolynomial.C (-1) * (G x * prev x)))
  let consts : Set ((Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K) :=
    ({fun _ ↦ MvPolynomial.C (2 : K)} ∪ {fun _ ↦ MvPolynomial.C (-1 : K)}) ∪
      {fun _ ↦ MvPolynomial.C c₀}
  have hconsts : Synthesis (arithInterpretationWith K MvPolynomial.C) s consts 3 :=
    ((Synthesis.arith_const (2 : K)).union (Synthesis.arith_const (-1 : K))).union
      (Synthesis.arith_const c₀)
  have hloop : ∀ k : ℕ,
      Synthesis (arithInterpretationWith K MvPolynomial.C) (s ∪ consts) {pFn k} (4 * k) := by
    intro k
    induction k with
    | zero =>
      exact Synthesis.of_mem (Set.mem_union_right _ (Set.mem_union_right _ rfl))
    | succ k ih =>
      let t₀ := (s ∪ consts) ∪ {pFn k}
      have h1 : Synthesis (arithInterpretationWith K MvPolynomial.C) t₀
          {fun x ↦ G x * pFn k x} 1 :=
        Synthesis.arith_mul (Set.mem_union_left _ (Set.mem_union_left _ hG))
          (Set.mem_union_right _ rfl)
      have h2 : Synthesis (arithInterpretationWith K MvPolynomial.C)
          (t₀ ∪ {fun x ↦ G x * pFn k x})
          {fun x ↦ MvPolynomial.C (-1 : K) * (G x * pFn k x)} 1 :=
        Synthesis.arith_mul
          (Set.mem_union_left _ (Set.mem_union_left _
            (Set.mem_union_right _ (Set.mem_union_left _ (Set.mem_union_right _ rfl)))))
          (Set.mem_union_right _ rfl)
      have h3 : Synthesis (arithInterpretationWith K MvPolynomial.C)
          ((t₀ ∪ {fun x ↦ G x * pFn k x}) ∪ {fun x ↦ MvPolynomial.C (-1 : K) * (G x * pFn k x)})
          {fun x ↦ MvPolynomial.C (2 : K) + MvPolynomial.C (-1 : K) * (G x * pFn k x)} 1 :=
        Synthesis.arith_add
          (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
            (Set.mem_union_right _ (Set.mem_union_left _ (Set.mem_union_left _ rfl))))))
          (Set.mem_union_right _ rfl)
      have h4 : Synthesis (arithInterpretationWith K MvPolynomial.C)
          (((t₀ ∪ {fun x ↦ G x * pFn k x}) ∪
              {fun x ↦ MvPolynomial.C (-1 : K) * (G x * pFn k x)}) ∪
            {fun x ↦ MvPolynomial.C (2 : K) + MvPolynomial.C (-1 : K) * (G x * pFn k x)})
          {pFn (k + 1)} 1 :=
        Synthesis.arith_mul
          (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
            (Set.mem_union_right _ rfl))))
          (Set.mem_union_right _ rfl)
      have hstep : Synthesis (arithInterpretationWith K MvPolynomial.C) t₀ {pFn (k + 1)} 4 := by
        have h12 := h1.comp h2
        have h123 := h12.comp (h3.mono (by
          intro u hu
          rcases hu with (hu | hu) | hu
          · exact Or.inl hu
          · exact Or.inr (Or.inl hu)
          · exact Or.inr (Or.inr hu)) Set.Subset.rfl le_rfl)
        have h1234 := h123.trans (h4.mono (by
          intro u hu
          rcases hu with ((hu | hu) | hu) | hu
          · exact Or.inl hu
          · exact Or.inr (Or.inl (Or.inl hu))
          · exact Or.inr (Or.inl (Or.inr hu))
          · exact Or.inr (Or.inr hu)) Set.Subset.rfl le_rfl)
        exact h1234.mono Set.Subset.rfl Set.Subset.rfl (by omega)
      exact (ih.trans hstep).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  exact (hconsts.trans (hloop ℓ)).mono Set.Subset.rfl Set.Subset.rfl (by omega)

/-- Circuit complexity of power-series inversion: if `g ∈ K[u_1, …, u_n]` has `g(0) ≠ 0`,
then for any `ℓ : ℕ`, `p = invIter g ℓ` satisfies `p ≡ g⁻¹ mod I^{2^ℓ}` and
`L(p) ≤ L(g) + 4 · ℓ + 3 = L(g) + O(ℓ)`. -/
theorem arithCircuitComplexity_invIter_le {n : ℕ} (g : MvPolynomial (Fin n) K) (ℓ : ℕ) :
    arithCircuitComplexity (invIter g ℓ) ≤ arithCircuitComplexity g + 4 * ℓ + 3 := by
  obtain ⟨cg, hcg, hcg_size⟩ := exists_min_arithCircuit g
  let gFn : (Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K :=
    fun x ↦ cg.eval (arithInterpretationWith K MvPolynomial.C) x 0
  have hg_syn : Synthesis (arithInterpretationWith K MvPolynomial.C) (inputs n) {gFn} cg.size := by
    intro g₁ p₁ _
    let p₂ := p₁.append Wire.input cg.program
    refine ⟨g₁ + cg.size, p₂, le_rfl, ?_, ?_⟩
    · intro fn hfn
      obtain ⟨w, hw⟩ := mem_available.mp hfn
      exact mem_available.mpr ⟨w.castAdd cg.size, fun x ↦
        (Program.trace_append_castAdd p₁ Wire.input _ x cg.program w).trans (hw x)⟩
    · rw [Set.singleton_subset_iff]
      refine mem_available.mpr ⟨Program.appendedWire Wire.input (cg.outputs 0), fun x ↦ ?_⟩
      change (p₁.append Wire.input cg.program).trace (arithInterpretationWith K MvPolynomial.C) x
        (Program.appendedWire Wire.input (cg.outputs 0)) = gFn x
      rw [Program.trace_append_appendedWire]
      simp [gFn, Circuit.eval]
  have hval :
      (Nat.rec
        (motive := fun _ ↦ (Fin n → MvPolynomial (Fin n) K) → MvPolynomial (Fin n) K)
        (fun _ ↦ MvPolynomial.C (MvPolynomial.constantCoeff g)⁻¹)
        (fun _ prev x ↦ prev x * (MvPolynomial.C 2 + MvPolynomial.C (-1) * (gFn x * prev x)))
        ℓ) MvPolynomial.X = invIter g ℓ := by
    induction ℓ with
    | zero => rfl
    | succ ℓ ih =>
      simp only [invIter]
      rw [ih]
      have hgX : gFn MvPolynomial.X = g := hcg
      rw [hgX]
      simp [sub_eq_add_neg, map_ofNat]
  have hinv := synthesis_invIter
    (Set.mem_union_right (inputs n) (Set.mem_singleton gFn))
    (MvPolynomial.constantCoeff g)⁻¹ ℓ
  have htot := hg_syn.trans hinv
  refine (arithCircuitComplexity_le_of_synthesis hval htot).trans ?_
  rw [hcg_size]
  omega

end InverseIteration

/-! ### Polynomial Newton Iteration Circuits -/

section PolynomialNewton

/-- Polynomial Newton iteration for the shifted Vieta polynomial `shiftedVietaPolyMv n`,
using `invIter` to invert `F'(D_k)` modulo `I^{2^{k+1}}`. -/
noncomputable def polyNewtonIter (n : ℕ) (α : ℂ) : ℕ → MvPolynomial (Fin n) ℂ
  | 0 => MvPolynomial.C α
  | k + 1 =>
    let D := polyNewtonIter n α k
    let F := shiftedVietaPolyMv n
    D - F.eval D * invIter (F.derivative.eval D) (k + 1)

/-- Quadratic convergence of polynomial Newton iteration:
`polyNewtonIter n (unityRoot n i) k ≡ vietaRoot n i mod I^{2^k}` for all `k : ℕ`. -/
theorem polyNewtonIter_modIdealPow {n : ℕ} (hn : 1 ≤ n) (i : Fin n) (k : ℕ) :
    ModIdealPow (2 ^ k) (polyNewtonIter n (unityRoot n i) k : MvPowerSeries (Fin n) ℂ)
      (vietaRoot n i) := by
  induction k with
  | zero =>
    rw [pow_zero, modIdealPow_one_iff, constantCoeff_vietaRoot hn i]
    simp [polyNewtonIter]
  | succ k ih =>
    set D := polyNewtonIter n (unityRoot n i) k
    set A := vietaRoot n i
    set F := shiftedVietaPoly n
    have hD_const :
        MvPowerSeries.constantCoeff (D : MvPowerSeries (Fin n) ℂ) = unityRoot n i := by
      have := ih.constantCoeff_eq Nat.one_le_two_pow
      exact this.trans (constantCoeff_vietaRoot hn i)
    have hF'0 : MvPolynomial.constantCoeff ((shiftedVietaPolyMv n).derivative.eval D) ≠ 0 := by
      have h1 : MvPolynomial.constantCoeff ((shiftedVietaPolyMv n).derivative.eval D) =
          MvPowerSeries.constantCoeff (F.derivative.eval (D : MvPowerSeries (Fin n) ℂ)) := by
        rw [← coe_eval_deriv_shiftedVietaPolyMv]
        rfl
      rw [h1, constantCoeff_eval, polyAtZero_derivative, hD_const]
      exact polyAtZero_shiftedVietaPoly_deriv_unityRoot hn i
    have hinv_mod :
        ModIdealPow (2 ^ (k + 1))
          (invIter ((shiftedVietaPolyMv n).derivative.eval D) (k + 1) : MvPowerSeries (Fin n) ℂ)
          (F.derivative.eval (D : MvPowerSeries (Fin n) ℂ))⁻¹ := by
      have h := invIter_modIdealPow_inv hF'0 (k + 1)
      rwa [coe_eval_deriv_shiftedVietaPolyMv] at h
    set u := F.derivative.eval (D : MvPowerSeries (Fin n) ℂ)
    have hu0 : MvPowerSeries.constantCoeff u ≠ 0 := by
      rw [constantCoeff_eval, polyAtZero_derivative, hD_const]
      exact polyAtZero_shiftedVietaPoly_deriv_unityRoot hn i
    have hexact : ModIdealPow (2 ^ (k + 1))
        ((D : MvPowerSeries (Fin n) ℂ) - F.eval (D : MvPowerSeries (Fin n) ℂ) * u⁻¹) A := by
      set δ := A - (D : MvPowerSeries (Fin n) ℂ)
      have hδ : ModIdealPow (2 ^ k) δ 0 := modIdealPow_iff_sub_zero.mp ih.symm
      obtain ⟨q, hq⟩ := poly_taylor_remainder F (D : MvPowerSeries (Fin n) ℂ) δ
      have hDA : (D : MvPowerSeries (Fin n) ℂ) + δ = A := by ring
      rw [hDA, eval_vietaRoot hn i] at hq
      have hdiff :
          ((D : MvPowerSeries (Fin n) ℂ) - F.eval (D : MvPowerSeries (Fin n) ℂ) * u⁻¹) - A =
            (δ ^ 2 * q) * u⁻¹ := by
        have hF_eq : F.eval (D : MvPowerSeries (Fin n) ℂ) = -(δ * u + δ ^ 2 * q) := by
          have : F.eval (D : MvPowerSeries (Fin n) ℂ) + (δ * u + δ ^ 2 * q) = 0 := by
            linear_combination -hq
          exact eq_neg_of_add_eq_zero_left this
        rw [hF_eq]
        calc
          (D : MvPowerSeries (Fin n) ℂ) - -(δ * u + δ ^ 2 * q) * u⁻¹ - A
              = -δ + δ * (u * u⁻¹) + (δ ^ 2 * q) * u⁻¹ := by ring
          _ = -δ + δ * 1 + (δ ^ 2 * q) * u⁻¹ := by rw [MvPowerSeries.mul_inv_cancel u hu0]
          _ = (δ ^ 2 * q) * u⁻¹ := by ring
      rw [modIdealPow_iff_sub_zero, hdiff, pow_succ']
      exact ((hδ.sq_zero).mul_right_zero q).mul_right_zero u⁻¹
    have herr : ModIdealPow (2 ^ (k + 1))
        (polyNewtonIter n (unityRoot n i) (k + 1) : MvPowerSeries (Fin n) ℂ)
        ((D : MvPowerSeries (Fin n) ℂ) - F.eval (D : MvPowerSeries (Fin n) ℂ) * u⁻¹) := by
      have hcoe : (polyNewtonIter n (unityRoot n i) (k + 1) : MvPowerSeries (Fin n) ℂ) =
          (D : MvPowerSeries (Fin n) ℂ) -
            F.eval (D : MvPowerSeries (Fin n) ℂ) *
              (invIter ((shiftedVietaPolyMv n).derivative.eval D) (k + 1) :
                MvPowerSeries (Fin n) ℂ) := by
        rw [polyNewtonIter, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_mul,
          MvPolynomial.coeToMvPowerSeries.ringHom_apply,
          MvPolynomial.coeToMvPowerSeries.ringHom_apply,
          MvPolynomial.coeToMvPowerSeries.ringHom_apply,
          coe_eval_shiftedVietaPolyMv]
      rw [hcoe]
      exact (ModIdealPow.refl _ _).sub ((ModIdealPow.refl _ _).mul hinv_mod)
    exact herr.trans hexact

/-- Synthesizing all powers `1, D, D^2, …, D^n` from an available `D ∈ s` costs at most `n + 1`
gates. -/
private theorem synthesis_powers {n : ℕ}
    {s : Set ((Fin n → MvPolynomial (Fin n) ℂ) → MvPolynomial (Fin n) ℂ)}
    {D : (Fin n → MvPolynomial (Fin n) ℂ) → MvPolynomial (Fin n) ℂ}
    (hD : D ∈ s) :
    Synthesis (arithInterpretationWith ℂ MvPolynomial.C) s
      (Set.range fun j : Fin (n + 1) ↦ fun x ↦ D x ^ j.1) (n + 1) := by
  have hrec : ∀ m : ℕ,
      Synthesis (arithInterpretationWith ℂ MvPolynomial.C) s
        (Set.range fun j : Fin (m + 1) ↦ fun x ↦ D x ^ j.1) (m + 1) := by
    intro m
    induction m with
    | zero =>
      have h1 : Synthesis (arithInterpretationWith ℂ MvPolynomial.C) s
          {fun _ : Fin n → MvPolynomial (Fin n) ℂ ↦ (1 : MvPolynomial (Fin n) ℂ)} 1 := by
        simpa only [map_one] using Synthesis.arith_const (constant := MvPolynomial.C) (1 : ℂ)
      refine h1.mono Set.Subset.rfl ?_ le_rfl
      rintro _ ⟨j, rfl⟩
      fin_cases j
      simp
    | succ m ih =>
      have hmul : Synthesis (arithInterpretationWith ℂ MvPolynomial.C)
          (s ∪ Set.range fun j : Fin (m + 1) ↦ fun x ↦ D x ^ j.1)
          {fun x ↦ D x ^ m * D x} 1 :=
        Synthesis.arith_mul (Set.mem_union_right _ ⟨Fin.last m, rfl⟩) (Set.mem_union_left _ hD)
      have hcomp := ih.comp hmul
      refine hcomp.mono Set.Subset.rfl ?_ (by omega)
      rintro _ ⟨j, rfl⟩
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · refine Set.mem_union_right _ ?_
        funext x
        simp [pow_succ]
      · exact Set.mem_union_left _ ⟨j', rfl⟩
  exact hrec n

/-- One polynomial Newton step `D ↦ D - F(D) * invIter (F'(D)) (k + 1)` can be synthesized from
`inputs n ∪ {D}` in at most `9 * n + 4 * k + 19` gates. -/
private theorem synthesis_polyNewtonStep {n : ℕ} (α : ℂ) (k : ℕ)
    {s : Set ((Fin n → MvPolynomial (Fin n) ℂ) → MvPolynomial (Fin n) ℂ)}
    (hinp : inputs n ⊆ s)
    {D : (Fin n → MvPolynomial (Fin n) ℂ) → MvPolynomial (Fin n) ℂ}
    (hD : D ∈ s) (hDX : D MvPolynomial.X = polyNewtonIter n α k) :
    ∃ Dnext : (Fin n → MvPolynomial (Fin n) ℂ) → MvPolynomial (Fin n) ℂ,
      Dnext MvPolynomial.X = polyNewtonIter n α (k + 1) ∧
      Synthesis (arithInterpretationWith ℂ MvPolynomial.C) s {Dnext} (9 * n + 4 * k + 19) := by
  let FFn : (Fin n → MvPolynomial (Fin n) ℂ) → MvPolynomial (Fin n) ℂ :=
    fun x ↦ D x ^ n + MvPolynomial.C (-1 : ℂ) +
      ∑ j : Fin n, MvPolynomial.C ((-1 : ℂ) ^ (j.1 + 1)) * x j * D x ^ (n - 1 - j.1)
  let F'Fn : (Fin n → MvPolynomial (Fin n) ℂ) → MvPolynomial (Fin n) ℂ :=
    fun x ↦ MvPolynomial.C (n : ℂ) * D x ^ (n - 1) +
      ∑ j : Fin n,
        MvPolynomial.C (((-1 : ℂ) ^ (j.1 + 1)) * ((n - 1 - j.1 : ℕ) : ℂ)) *
          x j * D x ^ (n - 1 - j.1 - 1)
  let c₀ : ℂ := (MvPolynomial.constantCoeff
    ((shiftedVietaPolyMv n).derivative.eval (polyNewtonIter n α k)))⁻¹
  let invFn : (Fin n → MvPolynomial (Fin n) ℂ) → MvPolynomial (Fin n) ℂ :=
    Nat.rec (motive := fun _ ↦ (Fin n → MvPolynomial (Fin n) ℂ) → MvPolynomial (Fin n) ℂ)
      (fun _ ↦ MvPolynomial.C c₀)
      (fun _ prev x ↦ prev x * (MvPolynomial.C 2 + MvPolynomial.C (-1) * (F'Fn x * prev x)))
      (k + 1)
  let Dnext : (Fin n → MvPolynomial (Fin n) ℂ) → MvPolynomial (Fin n) ℂ :=
    fun x ↦ D x - FFn x * invFn x
  refine ⟨Dnext, ?_, ?_⟩
  · have hFX : FFn MvPolynomial.X = (shiftedVietaPolyMv n).eval (polyNewtonIter n α k) := by
      rw [eval_shiftedVietaPolyMv, ← hDX]
      simp [FFn, sub_eq_add_neg]
    have hF'X : F'Fn MvPolynomial.X =
        (shiftedVietaPolyMv n).derivative.eval (polyNewtonIter n α k) := by
      rw [eval_deriv_shiftedVietaPolyMv, ← hDX]
    have hinvX : invFn MvPolynomial.X =
        invIter ((shiftedVietaPolyMv n).derivative.eval (polyNewtonIter n α k)) (k + 1) := by
      suffices ∀ r : ℕ,
          (Nat.rec
            (motive := fun _ ↦ (Fin n → MvPolynomial (Fin n) ℂ) → MvPolynomial (Fin n) ℂ)
            (fun _ ↦ MvPolynomial.C c₀)
            (fun _ prev x ↦ prev x * (MvPolynomial.C 2 + MvPolynomial.C (-1) * (F'Fn x * prev x)))
            r) MvPolynomial.X =
          invIter ((shiftedVietaPolyMv n).derivative.eval (polyNewtonIter n α k)) r from
        this (k + 1)
      intro r
      induction r with
      | zero => rfl
      | succ r ihr =>
        simp only [invIter]
        rw [ihr, hF'X]
        simp [sub_eq_add_neg, map_ofNat]
    simp [Dnext, polyNewtonIter, hDX, hFX, hinvX]
  · have hpows := synthesis_powers hD
    let powSet := Set.range fun j : Fin (n + 1) ↦ fun x ↦ D x ^ j.1
    have h0 : Synthesis (arithInterpretationWith ℂ MvPolynomial.C) (s ∪ powSet)
        {fun _ : Fin n → MvPolynomial (Fin n) ℂ ↦ (0 : MvPolynomial (Fin n) ℂ)} 1 := by
      simpa only [map_zero] using Synthesis.arith_const (constant := MvPolynomial.C) (0 : ℂ)
    let s₁ := (s ∪ powSet) ∪ {fun _ : Fin n → MvPolynomial (Fin n) ℂ ↦ (0 : _)}
    have hF_syn : Synthesis (arithInterpretationWith ℂ MvPolynomial.C) s₁ {FFn} (4 * n + 3) := by
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          Synthesis (arithInterpretationWith ℂ MvPolynomial.C) s₁
            {fun x ↦ MvPolynomial.C ((-1 : ℂ) ^ (j.1 + 1)) * x j * D x ^ (n - 1 - j.1)} 3 := by
        intro j _
        have hc : Synthesis (arithInterpretationWith ℂ MvPolynomial.C) s₁
            {fun _ ↦ MvPolynomial.C ((-1 : ℂ) ^ (j.1 + 1))} 1 :=
          Synthesis.arith_const _
        have hm1 : Synthesis (arithInterpretationWith ℂ MvPolynomial.C)
            (s₁ ∪ {fun _ ↦ MvPolynomial.C ((-1 : ℂ) ^ (j.1 + 1))})
            {fun x ↦ MvPolynomial.C ((-1 : ℂ) ^ (j.1 + 1)) * x j} 1 :=
          Synthesis.arith_mul (Set.mem_union_right _ rfl)
            (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ (hinp ⟨j, rfl⟩))))
        have hm2 : Synthesis (arithInterpretationWith ℂ MvPolynomial.C)
            ((s₁ ∪ {fun _ ↦ MvPolynomial.C ((-1 : ℂ) ^ (j.1 + 1))}) ∪
              {fun x ↦ MvPolynomial.C ((-1 : ℂ) ^ (j.1 + 1)) * x j})
            {fun x ↦ MvPolynomial.C ((-1 : ℂ) ^ (j.1 + 1)) * x j * D x ^ (n - 1 - j.1)} 1 :=
          Synthesis.arith_mul (Set.mem_union_right _ rfl)
            (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
              (Set.mem_union_right _ ⟨⟨n - 1 - j.1, by omega⟩, rfl⟩))))
        exact ((hc.comp hm1).trans (hm2.mono (by
          intro u hu
          rcases hu with (hu | hu) | hu
          · exact Or.inl hu
          · exact Or.inr (Or.inl hu)
          · exact Or.inr (Or.inr hu)) Set.Subset.rfl le_rfl)).mono
          Set.Subset.rfl Set.Subset.rfl (by omega)
      have hsum := Synthesis.arith_sum (constant := MvPolynomial.C)
        (Finset.univ : Finset (Fin n))
        (fun j x ↦ MvPolynomial.C ((-1 : ℂ) ^ (j.1 + 1)) * x j * D x ^ (n - 1 - j.1))
        (fun _ ↦ 3) (Set.mem_union_right _ rfl) hterm
      have hlead : Synthesis (arithInterpretationWith ℂ MvPolynomial.C) s₁
          {fun x ↦ D x ^ n + MvPolynomial.C (-1 : ℂ)} 2 := by
        have hc : Synthesis (arithInterpretationWith ℂ MvPolynomial.C) s₁
            {fun _ ↦ MvPolynomial.C (-1 : ℂ)} 1 := Synthesis.arith_const (-1 : ℂ)
        have ha : Synthesis (arithInterpretationWith ℂ MvPolynomial.C)
            (s₁ ∪ {fun _ ↦ MvPolynomial.C (-1 : ℂ)})
            {fun x ↦ D x ^ n + MvPolynomial.C (-1 : ℂ)} 1 :=
          Synthesis.arith_add
            (Set.mem_union_left _ (Set.mem_union_left _
              (Set.mem_union_right _ ⟨Fin.last n, rfl⟩)))
            (Set.mem_union_right _ rfl)
        exact hc.trans ha
      exact (hlead.combine hsum
        (Synthesis.arith_add (Set.mem_insert _ _)
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)))).mono
        Set.Subset.rfl Set.Subset.rfl (by simp; omega)
    have hF'_syn : Synthesis (arithInterpretationWith ℂ MvPolynomial.C) s₁ {F'Fn} (4 * n + 3) := by
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          Synthesis (arithInterpretationWith ℂ MvPolynomial.C) s₁
            {fun x ↦ MvPolynomial.C (((-1 : ℂ) ^ (j.1 + 1)) * ((n - 1 - j.1 : ℕ) : ℂ)) *
              x j * D x ^ (n - 1 - j.1 - 1)} 3 := by
        intro j _
        have hc : Synthesis (arithInterpretationWith ℂ MvPolynomial.C) s₁
            {fun _ ↦ MvPolynomial.C (((-1 : ℂ) ^ (j.1 + 1)) * ((n - 1 - j.1 : ℕ) : ℂ))} 1 :=
          Synthesis.arith_const _
        have hm1 : Synthesis (arithInterpretationWith ℂ MvPolynomial.C)
            (s₁ ∪ {fun _ ↦ MvPolynomial.C (((-1 : ℂ) ^ (j.1 + 1)) * ((n - 1 - j.1 : ℕ) : ℂ))})
            {fun x ↦ MvPolynomial.C (((-1 : ℂ) ^ (j.1 + 1)) * ((n - 1 - j.1 : ℕ) : ℂ)) * x j}
            1 :=
          Synthesis.arith_mul (Set.mem_union_right _ rfl)
            (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ (hinp ⟨j, rfl⟩))))
        have hm2 : Synthesis (arithInterpretationWith ℂ MvPolynomial.C)
            ((s₁ ∪ {fun _ ↦ MvPolynomial.C (((-1 : ℂ) ^ (j.1 + 1)) * ((n - 1 - j.1 : ℕ) : ℂ))}) ∪
              {fun x ↦ MvPolynomial.C (((-1 : ℂ) ^ (j.1 + 1)) * ((n - 1 - j.1 : ℕ) : ℂ)) * x j})
            {fun x ↦ MvPolynomial.C (((-1 : ℂ) ^ (j.1 + 1)) * ((n - 1 - j.1 : ℕ) : ℂ)) *
              x j * D x ^ (n - 1 - j.1 - 1)} 1 :=
          Synthesis.arith_mul (Set.mem_union_right _ rfl)
            (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
              (Set.mem_union_right _ ⟨⟨n - 1 - j.1 - 1, by omega⟩, rfl⟩))))
        exact ((hc.comp hm1).trans (hm2.mono (by
          intro u hu
          rcases hu with (hu | hu) | hu
          · exact Or.inl hu
          · exact Or.inr (Or.inl hu)
          · exact Or.inr (Or.inr hu)) Set.Subset.rfl le_rfl)).mono
          Set.Subset.rfl Set.Subset.rfl (by omega)
      have hsum := Synthesis.arith_sum (constant := MvPolynomial.C)
        (Finset.univ : Finset (Fin n))
        (fun j x ↦ MvPolynomial.C (((-1 : ℂ) ^ (j.1 + 1)) * ((n - 1 - j.1 : ℕ) : ℂ)) *
          x j * D x ^ (n - 1 - j.1 - 1))
        (fun _ ↦ 3) (Set.mem_union_right _ rfl) hterm
      have hlead : Synthesis (arithInterpretationWith ℂ MvPolynomial.C) s₁
          {fun x ↦ MvPolynomial.C (n : ℂ) * D x ^ (n - 1)} 2 := by
        have hc : Synthesis (arithInterpretationWith ℂ MvPolynomial.C) s₁
            {fun _ ↦ MvPolynomial.C (n : ℂ)} 1 := Synthesis.arith_const (n : ℂ)
        have hm : Synthesis (arithInterpretationWith ℂ MvPolynomial.C)
            (s₁ ∪ {fun _ ↦ MvPolynomial.C (n : ℂ)})
            {fun x ↦ MvPolynomial.C (n : ℂ) * D x ^ (n - 1)} 1 :=
          Synthesis.arith_mul (Set.mem_union_right _ rfl)
            (Set.mem_union_left _ (Set.mem_union_left _
              (Set.mem_union_right _ ⟨⟨n - 1, by omega⟩, rfl⟩)))
        exact hc.trans hm
      exact (hlead.combine hsum
        (Synthesis.arith_add (Set.mem_insert _ _)
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)))).mono
        Set.Subset.rfl Set.Subset.rfl (by simp; omega)
    have hboth := hF_syn.union hF'_syn
    have hinv := synthesis_invIter (s := s₁ ∪ ({FFn} ∪ {F'Fn}))
      (Set.mem_union_right _ (Set.mem_union_right _ rfl)) c₀ (k + 1)
    have hmul : Synthesis (arithInterpretationWith ℂ MvPolynomial.C)
        ((s₁ ∪ ({FFn} ∪ {F'Fn})) ∪ {invFn}) {fun x ↦ FFn x * invFn x} 1 :=
      Synthesis.arith_mul
        (Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_union_left _ rfl)))
        (Set.mem_union_right _ rfl)
    have hsub : Synthesis (arithInterpretationWith ℂ MvPolynomial.C)
        (((s₁ ∪ ({FFn} ∪ {F'Fn})) ∪ {invFn}) ∪ {fun x ↦ FFn x * invFn x}) {Dnext} 3 :=
      synthesis_arith_sub
        (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
          (Set.mem_union_left _ (Set.mem_union_left _ hD)))))
        (Set.mem_union_right _ rfl)
    have htail := (hinv.comp hmul).trans (hsub.mono (by
      intro u hu
      rcases hu with (hu | hu) | hu
      · exact Or.inl hu
      · exact Or.inr (Or.inl hu)
      · exact Or.inr (Or.inr hu)) Set.Subset.rfl le_rfl)
    have hfrom_s1 := hboth.trans htail
    have hprep := hpows.comp h0
    have hfull := hprep.trans (hfrom_s1.mono (by
      intro u hu
      rcases hu with (hu | hu) | hu
      · exact Or.inl hu
      · exact Or.inr (Or.inl hu)
      · exact Or.inr (Or.inr hu)) Set.Subset.rfl le_rfl)
    exact hfull.mono Set.Subset.rfl Set.Subset.rfl (by omega)

/-- Synthesizing `polyNewtonIter n α ℓ` from `inputs n` costs at most
`1 + (9 * n + 19) * ℓ + 2 * ℓ ^ 2` gates. -/
private theorem synthesis_polyNewtonIter (n : ℕ) (α : ℂ) (ℓ : ℕ) :
    ∃ D : (Fin n → MvPolynomial (Fin n) ℂ) → MvPolynomial (Fin n) ℂ,
      D MvPolynomial.X = polyNewtonIter n α ℓ ∧
      Synthesis (arithInterpretationWith ℂ MvPolynomial.C) (inputs n) {D}
        (1 + (9 * n + 19) * ℓ + 2 * ℓ ^ 2) := by
  induction ℓ with
  | zero =>
    refine ⟨fun _ ↦ MvPolynomial.C α, rfl, ?_⟩
    simpa using Synthesis.arith_const (K := ℂ) (n := n) (constant := MvPolynomial.C) α
  | succ ℓ ih =>
    obtain ⟨D, hDX, hDsyn⟩ := ih
    obtain ⟨Dnext, hDnextX, hstep⟩ :=
      synthesis_polyNewtonStep α ℓ Set.subset_union_left
        (Set.mem_union_right (inputs n) (Set.mem_singleton D)) hDX
    refine ⟨Dnext, hDnextX, (hDsyn.trans hstep).mono Set.Subset.rfl Set.Subset.rfl ?_⟩
    ring_nf
    omega

/-- Simultaneous circuit construction for approximate Vieta roots: for `n ≥ 1` and `ℓ : ℕ`,
there is an `n`-output arithmetic circuit `c` of size at most
`n * (1 + (9 * n + 19) * ℓ + 2 * ℓ ^ 2) = O(n^2 ℓ + n ℓ^2 + n)` whose outputs `D_i` satisfy
`D_i ≡ A_i mod I^{2^ℓ}` for all `i : Fin n`. -/
theorem exists_circuit_approx_vietaRoots {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) :
    ∃ c : Circuit (arithSignature ℂ) n n,
      (∀ i : Fin n,
        ModIdealPow (2 ^ ℓ) (c.polynomial i : MvPowerSeries (Fin n) ℂ) (vietaRoot n i)) ∧
      c.size ≤ n * (1 + (9 * n + 19) * ℓ + 2 * ℓ ^ 2) := by
  choose D hDX hDsyn using fun i : Fin n ↦ synthesis_polyNewtonIter n (unityRoot n i) ℓ
  have hfam := Synthesis.family D (fun _ ↦ 1 + (9 * n + 19) * ℓ + 2 * ℓ ^ 2) hDsyn
  obtain ⟨c, hc, hsize⟩ := hfam.exists_circuit_outputs
  refine ⟨c, fun i ↦ ?_, ?_⟩
  · have hpoly : c.polynomial i = polyNewtonIter n (unityRoot n i) ℓ :=
      (congrFun (hc MvPolynomial.X) i).trans (hDX i)
    rw [hpoly]
    exact polyNewtonIter_modIdealPow hn i ℓ
  · simpa using hsize

/-- Multi-output complexity bound: there exist polynomials `D_1, …, D_n ∈ ℂ[e_1, …, e_n]`
with `D_i ≡ A_i mod I^{2^ℓ}` for all `i : Fin n` and
`L({D_1, …, D_n}) ≤ n * (1 + (9 * n + 19) * ℓ + 2 * ℓ ^ 2) = O(n^2 ℓ + n ℓ^2 + n)`. -/
theorem arithMultiComplexity_approx_vietaRoots_le {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) :
    ∃ D : Fin n → MvPolynomial (Fin n) ℂ,
      (∀ i : Fin n, ModIdealPow (2 ^ ℓ) (D i : MvPowerSeries (Fin n) ℂ) (vietaRoot n i)) ∧
      arithMultiComplexity D ≤ n * (1 + (9 * n + 19) * ℓ + 2 * ℓ ^ 2) := by
  obtain ⟨c, hc, hsize⟩ := exists_circuit_approx_vietaRoots hn ℓ
  exact ⟨fun i ↦ c.polynomial i, hc, (arithMultiComplexity_le c fun _ ↦ rfl).trans hsize⟩

end PolynomialNewton

end CslibFrontier.Computability.Circuit.Arithmetic
