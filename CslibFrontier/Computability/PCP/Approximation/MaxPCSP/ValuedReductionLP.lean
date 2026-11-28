module


public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import Mathlib.Data.Matrix.Basic
public import CslibFrontier.Computability.PCP.Approximation.MaxPCSP.ValuedMinion
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational Farkas Duality and Free-Structure Gadget Encoding for Valued Minion Reductions

This module establishes the linear-programming and free-structure gadget machinery supporting
polynomial-time Karp reductions between Maximum Promise CSPs from valued minion homomorphisms:
exact rational Farkas descent (`exists_rat_farkas_of_real`), exclusion of zero-scale
polymorphisms when the target problem has a no-instance (`no_zero_polymorphism_of_no_nonempty`),
feasibility of the constant-dimension gadget LP (`ValuedReductionAux.lp_feasible`), and consistent
variable identification across shared coordinates (`ValuedReductionAux.gadgetVar`,
`ValuedReductionAux.gadgetVar_minor`).

## Main definitions

* `CslibFrontier.Computability.MaxPCSP.ValuedReductionAux.matLP`,
  `CslibFrontier.Computability.MaxPCSP.ValuedReductionAux.rhsLP`
* `CslibFrontier.Computability.MaxPCSP.ValuedReductionAux.gadgetVar`

## Main results

* `CslibFrontier.Computability.MaxPCSP.exists_rat_farkas_of_real`
* `CslibFrontier.Computability.MaxPCSP.no_zero_polymorphism_of_no_nonempty`
* `CslibFrontier.Computability.MaxPCSP.ValuedReductionAux.lp_feasible`
* `CslibFrontier.Computability.MaxPCSP.ValuedReductionAux.gadgetVar_minor`
-/

public section

namespace CslibFrontier.Computability.MaxPCSP

open Cslib.Complexity Turing.MultiTapeTM
open scoped Matrix

/-- Exact rational list summation `List.sum : List ℚ → ℚ` is computable in polynomial time. -/
theorem isPolyTime_list_rat_sum :
    ComputableInPolyTime (List.sum (α := ℚ)) (encList encRat) encRat := by
  have hD : ComputableInPolyTime (fun qs : List ℚ => ((qs.map fun q => (q.den : ℤ)).prod).toNat)
      (encList encRat) encNat := by
    have hmap : ComputableInPolyTime (fun qs : List ℚ => qs.map fun q => (q.den : ℤ))
        (encList encRat) (encList encIntBin) :=
      ComputableInPolyTime.mapWithInput .id'
        ((ComputableInPolyTime.intBin_natCast.comp' ComputableInPolyTime.rat_den).comp' (.snd _ _))
    exact ComputableInPolyTime.intBin_toNat.comp' (ComputableInPolyTime.intBin_prod.comp' hmap)
  have hN : ComputableInPolyTime
      (fun qs : List ℚ =>
        (qs.map fun q =>
          q.num * ((((qs.map fun r => (r.den : ℤ)).prod).toNat / q.den : ℕ) : ℤ)).sum)
      (encList encRat) encIntBin := by
    have hterm : ComputableInPolyTime
        (fun p : List ℚ × ℚ =>
          p.2.num * ((((p.1.map fun r => (r.den : ℤ)).prod).toNat / p.2.den : ℕ) : ℤ))
        (encPair (encList encRat) encRat) encIntBin :=
      ComputableInPolyTime.intBin_mul'
        (ComputableInPolyTime.rat_num.comp' (.snd _ _))
        (ComputableInPolyTime.intBin_natCast.comp'
          (ComputableInPolyTime.binary_div'
            (hD.comp' (.fst _ _))
            (ComputableInPolyTime.rat_den.comp' (.snd _ _))))
    exact ComputableInPolyTime.intBin_sum.comp' (ComputableInPolyTime.mapWithInput .id' hterm)
  refine (ComputableInPolyTime.rat_divInt' hN
    (ComputableInPolyTime.intBin_natCast.comp' hD)).of_enc_eq fun qs => congrArg encRat ?_
  have hD_pos : 0 < (qs.map Rat.den).prod := by
    induction qs with
    | nil => simp
    | cons q l ih => exact Nat.mul_pos q.den_pos ih
  have hprod_eq : ((qs.map fun q => (q.den : ℤ)).prod).toNat = (qs.map Rat.den).prod := by
    have hcast : ∀ l : List ℚ,
        (l.map fun q => (q.den : ℤ)).prod = ((l.map Rat.den).prod : ℤ) := by
      intro l
      induction l with
      | nil => simp
      | cons q ls ih => simp [ih]
    rw [hcast qs, Int.toNat_natCast]
  have hD_dvd : ∀ q ∈ qs, q.den ∣ (qs.map Rat.den).prod := fun q hq =>
    List.dvd_prod (List.mem_map.mpr ⟨q, hq, rfl⟩)
  rw [hprod_eq, Rat.divInt_eq_div, Int.cast_natCast]
  set D : ℕ := (qs.map Rat.den).prod
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  symm
  rw [div_eq_iff hD_ne]
  have haux : ∀ l : List ℚ, (∀ q ∈ l, q.den ∣ D) →
      l.sum * (D : ℚ) = ((l.map fun q => q.num * ((D / q.den : ℕ) : ℤ)).sum : ℚ) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons q ls ih =>
      intro hl
      have hq := hl q List.mem_cons_self
      have htail := ih fun r hr => hl r (List.mem_cons_of_mem _ hr)
      simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, htail]
      congr 1
      have hdiv : ((D / q.den : ℕ) : ℚ) * (q.den : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hq
      have hq_den : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
      have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      rw [Int.cast_mul, Int.cast_natCast]
      calc q * (D : ℚ)
          = (q.num : ℚ) / (q.den : ℚ) * (((D / q.den : ℕ) : ℚ) * (q.den : ℚ)) := by
            rw [← hq_eq, hdiv]
        _ = (q.num : ℚ) * ((D / q.den : ℕ) : ℚ) := by field_simp [hq_den]
  exact (haux qs hD_dvd).symm

/-- If a rational cone `{y ≥ 0 | y ᵥ* A = 0}` contains a real witness `y` with `y ⬝ᵥ b < 0`, then it
contains a rational witness `yq : ι → ℚ` with `yq ≥ 0`, `yq ᵥ* A = 0`, and `∑ i, yq i * b i < 0`. -/
theorem exists_rat_farkas_of_real {ι κ : Type*} [Fintype ι] [Finite κ]
    (A : Matrix ι κ ℚ) (b : ι → ℝ)
    (h : ∃ y : ι → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ j, ∑ i, y i * (A i j : ℝ) = 0) ∧
      ∑ i, y i * b i < 0) :
    ∃ yq : ι → ℚ, (∀ i, 0 ≤ yq i) ∧ (∀ j, ∑ i, yq i * A i j = 0) ∧
      ∑ i, (yq i : ℝ) * b i < 0 := by
  classical
  have _ : Fintype κ := Fintype.ofFinite κ
  obtain ⟨y, hy_nn, hyA, hyb⟩ := h
  set S : ℝ := (∑ i : ι, y i) + 1
  have hS : 0 < S := by
    have hnn : 0 ≤ ∑ i : ι, y i := Finset.sum_nonneg fun i _ => hy_nn i
    linarith
  set eps : ℝ := (-(∑ i : ι, y i * b i)) / (2 * S)
  have heps : 0 < eps := div_pos (by linarith) (by linarith)
  have hbq_ex : ∀ i : ι, ∃ q : ℚ, b i ≤ (q : ℝ) ∧ (q : ℝ) < b i + eps := fun i => by
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (lt_add_of_pos_right (b i) heps)
    exact ⟨q, h1.le, h2⟩
  choose bq hbq_le hbq_lt using hbq_ex
  have hnot_ex : ¬ ∃ x : κ → ℚ, A *ᵥ x ≤ bq := by
    rintro ⟨x, hx⟩
    have hdot1 : 0 ≤ ∑ i : ι, y i * ((bq i : ℝ) - ∑ j : κ, (A i j : ℝ) * (x j : ℝ)) := by
      refine Finset.sum_nonneg fun i _ => mul_nonneg (hy_nn i) ?_
      have hi : (∑ j : κ, A i j * x j : ℚ) ≤ bq i := hx i
      have hi_r : ((∑ j : κ, A i j * x j : ℚ) : ℝ) ≤ (bq i : ℝ) := by exact_mod_cast hi
      push_cast at hi_r
      linarith
    have hzero : ∑ i : ι, y i * ∑ j : κ, (A i j : ℝ) * (x j : ℝ) = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hfactor : ∑ i : ι, y i * ((A i j : ℝ) * (x j : ℝ)) =
          (∑ i : ι, y i * (A i j : ℝ)) * (x j : ℝ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hfactor, hyA j, zero_mul]
    have hdot2 : ∑ i : ι, y i * (bq i : ℝ) < 0 := by
      have hle : ∑ i : ι, y i * (bq i : ℝ) ≤ ∑ i : ι, y i * (b i + eps) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hbq_lt i).le (hy_nn i)
      have hexp : ∑ i : ι, y i * (b i + eps) = (∑ i : ι, y i * b i) + (∑ i : ι, y i) * eps := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hseps : (∑ i : ι, y i) * eps ≤ S * eps :=
        mul_le_mul_of_nonneg_right (by dsimp [S]; linarith) heps.le
      have hSeps : S * eps = -(∑ i : ι, y i * b i) / 2 := by
        dsimp [eps]; field_simp [hS.ne']
      linarith
    have hsplit : ∑ i : ι, y i * ((bq i : ℝ) - ∑ j : κ, (A i j : ℝ) * (x j : ℝ)) =
        (∑ i : ι, y i * (bq i : ℝ)) - ∑ i : ι, y i * ∑ j : κ, (A i j : ℝ) * (x j : ℝ) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith
  obtain ⟨yq, hyq_nn, hyqA, hyqbq⟩ := (Matrix.not_exists_mulVec_le_iff A bq).mp hnot_ex
  refine ⟨yq, fun i => hyq_nn i, fun j => by
    simpa [Matrix.vecMul, dotProduct] using congrFun hyqA j, ?_⟩
  have hle : ∑ i : ι, (yq i : ℝ) * b i ≤ ∑ i : ι, (yq i : ℝ) * (bq i : ℝ) :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hbq_le i) (by exact_mod_cast hyq_nn i)
  have hlt : ∑ i : ι, (yq i : ℝ) * (bq i : ℝ) < 0 := by
    have hq : yq ⬝ᵥ bq < 0 := hyqbq
    have hr : ((yq ⬝ᵥ bq : ℚ) : ℝ) < 0 := by exact_mod_cast hq
    simpa [dotProduct, Rat.cast_sum, Rat.cast_mul] using hr
  linarith

/-- If `(maxPCSP 𝒜 ℬ c s hT).no` is nonempty, then `(𝒜, ℬ, c, s)` admits no `0`-polymorphism. -/
theorem no_zero_polymorphism_of_no_nonempty {σ : RelSignature} {A B : Type}
    [Nonempty A] [Nonempty B]
    {𝒜 : RelStructure σ A} {ℬ : RelStructure σ B} {c s : ℚ}
    {hT : IsMaxPCSPTemplate 𝒜 ℬ c s}
    (hno : (maxPCSP 𝒜 ℬ c s hT).no.Nonempty)
    {n : ℕ} (Ω : Weighting (fullMinion A B) n) :
    ¬ IsKappaPolymorphism 𝒜 ℬ c s 0 Ω := by
  rintro h0
  obtain ⟨Φ_no, hnorm, hreject⟩ := hno
  let a₀ : A := Classical.arbitrary A
  have heval := h0.eval_formula hnorm (fun _ _ => a₀)
  simp only [Rat.cast_zero, zero_mul, ge_iff_le, sub_nonneg] at heval
  have hlt : Ω.outDist.expect (fun f => (Φ_no.eval ℬ (fun _ => f.1 (fun _ => a₀)) : ℝ)) <
      (s : ℝ) := by
    rw [← Ω.outDist.expect_const (s : ℝ)]
    have hstrict : ∀ f ∈ Ω.outDist.support,
        (Φ_no.eval ℬ (fun _ => f.1 (fun _ => a₀)) : ℝ) < (s : ℝ) := fun f _ => by
      exact_mod_cast hreject (fun _ => f.1 (fun _ => a₀))
    have hne : Ω.outDist.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h1 := Ω.outDist.sum_eq_one
      rw [hempty, Finset.sum_empty] at h1
      exact zero_ne_one h1
    obtain ⟨f₀, hf₀⟩ := hne
    have hex_pos : ∃ f₁ ∈ Ω.outDist.support, 0 < Ω.outDist.prob f₁ := by
      by_contra h0p
      push Not at h0p
      have hle : ∑ f ∈ Ω.outDist.support, Ω.outDist.prob f ≤ 0 :=
        Finset.sum_nonpos fun f hf => h0p f hf
      linarith [Ω.outDist.sum_eq_one]
    obtain ⟨f₁, hf₁, hpos₁⟩ := hex_pos
    rw [FinProbDist.expect_eq_sum]
    exact Finset.sum_lt_sum
      (fun f hf => mul_le_mul_of_nonneg_left (hstrict f hf).le (Ω.outDist.nonneg f))
      ⟨f₁, hf₁, mul_lt_mul_of_pos_left (hstrict f₁ hf₁) hpos₁⟩
  linarith

namespace ValuedReductionAux

/-- Arity `N(ψ) = |A'|^{ar(ψ)}` of the free-structure block for symbol `ψ : σ'.Sym`. -/
abbrev N (σ' : RelSignature) (A' : Type) [Fintype A'] (ψ : σ'.Sym) : ℕ :=
  Fintype.card (σ'.Arity ψ → A')

/-- Enumeration of `σ'.Arity ψ → A'` by `Fin (N σ' A' ψ)`. -/
noncomputable abbrev eN (σ' : RelSignature) (A' : Type) [Fintype A'] (ψ : σ'.Sym) :
    (σ'.Arity ψ → A') ≃ Fin (N σ' A' ψ) :=
  Fintype.equivFin (σ'.Arity ψ → A')

/-- Free-structure variable space `Z(ψ) = Fin (N ψ) → A`. -/
abbrev Z (σ' : RelSignature) (A A' : Type) [Fintype A'] (ψ : σ'.Sym) : Type :=
  Fin (N σ' A' ψ) → A

/-- Operation space `Op(ψ) = (Fin (N ψ) → A) → B`. -/
abbrev Op (σ' : RelSignature) (A B A' : Type) [Fintype A'] (ψ : σ'.Sym) : Type :=
  Z σ' A A' ψ → B

/-- Canonical matrix `M_ψ : σ'.Arity ψ → Fin (N ψ) → A'` whose columns list all tuples over `A'`. -/
@[expose] noncomputable def Mψ (σ' : RelSignature) (A' : Type) [Fintype A'] (ψ : σ'.Sym) :
    σ'.Arity ψ → Fin (N σ' A' ψ) → A' :=
  fun r i => (eN σ' A' ψ).symm i r

/-- Indicator vector of a minion homomorphism `ξ` on all pairs `(ψ, g : Op ψ)` relative to `ℬ'`. -/
@[expose] noncomputable def indVec {σ' : RelSignature} {A B A' B' : Type}
    [Nonempty B] [Fintype A'] [Nonempty B'] (ℬ' : RelStructure σ' B')
    (ξ : MinionHom (fullMinion A B) (fullMinion A' B')) :
    (Σ ψ : σ'.Sym, Op σ' A B A' ψ) → Bool := fun ⟨ψ, g⟩ =>
  @decide ((fun r => (ξ.toFun (N σ' A' ψ) ⟨g, trivial⟩).1 (Mψ σ' A' ψ r)) ∈ ℬ'.rel ψ)
    (Classical.propDecidable _)

/-- Finite set of all `{0, 1}`-indicator vectors realized by some minion homomorphism
`fullMinion A B → fullMinion A' B'`. -/
abbrev SHom {σ' : RelSignature} {B' : Type} (A B A' : Type) [Nonempty B] [Fintype A'] [Nonempty B']
    (ℬ' : RelStructure σ' B') : Type :=
  {v : (Σ ψ : σ'.Sym, Op σ' A B A' ψ) → Bool //
    ∃ ξ : MinionHom (fullMinion A B) (fullMinion A' B'), indVec (A := A) (B := B) ℬ' ξ = v}

/-- Atom index type `Σ φ : σ.Sym, (σ.Arity φ → Z ψ)` inside the gadget for `ψ`. -/
abbrev AtomIdx (σ σ' : RelSignature) (A A' : Type) [Fintype A'] (ψ : σ'.Sym) : Type :=
  Σ φ : σ.Sym, (σ.Arity φ → Z σ' A A' ψ)

/-- Constant-dimension LP variable index type: `W_ψ(φ, tup)`, `λ`, `d_ψ`, `e_ψ`, and `μ(v)`. -/
abbrev Var {σ' : RelSignature} {B' : Type} (σ : RelSignature) (A B A' : Type)
    [Nonempty B] [Fintype A'] [Nonempty B'] (ℬ' : RelStructure σ' B') : Type :=
  (Σ ψ : σ'.Sym, AtomIdx σ σ' A A' ψ) ⊕ Unit ⊕ σ'.Sym ⊕ σ'.Sym ⊕ SHom A B A' ℬ'

/-- Constant-dimension LP row index type: nonnegativity, `∑ μ = 1`, `(P1)`, `(P2)`, `(P3)`. -/
abbrev Row {σ' : RelSignature} {B' : Type} (σ : RelSignature) (A B A' : Type)
    [Nonempty B] [Fintype A'] [Nonempty B'] (ℬ' : RelStructure σ' B') : Type :=
  (Σ ψ : σ'.Sym, AtomIdx σ σ' A A' ψ) ⊕ Unit ⊕ SHom A B A' ℬ' ⊕ Bool ⊕
    (Σ ψ : σ'.Sym, Fin (N σ' A' ψ)) ⊕ (Σ ψ : σ'.Sym, Op σ' A B A' ψ) ⊕ Bool

section MatLP

variable {σ σ' : RelSignature} {A B A' B' : Type}
  [Fintype A] [Nonempty A] [DecidableEq A]
  [Fintype B] [Nonempty B] [DecidableEq B]
  [Fintype A'] [Nonempty A'] [DecidableEq A']
  [Fintype B'] [Nonempty B'] [DecidableEq B']

/-- Constant-dimension rational LP constraint matrix `matLP q` for symbol-weight profile `q`. -/
@[expose] noncomputable def matLP (𝒜 : RelStructure σ A) (ℬ : RelStructure σ B) (c s : ℚ)
    (𝒜' : RelStructure σ' A') (ℬ' : RelStructure σ' B') (c' : ℚ)
    (q : σ'.Sym → ℚ) : Matrix (Row σ A B A' ℬ') (Var σ A B A' ℬ') ℚ :=
  fun r x =>
    match r with
    | .inl idx =>
      match x with
      | .inl idx' => if idx = idx' then -1 else 0
      | _ => 0
    | .inr (.inl ()) =>
      match x with
      | .inr (.inl ()) => -1
      | _ => 0
    | .inr (.inr (.inl v)) =>
      match x with
      | .inr (.inr (.inr (.inr v'))) => if v = v' then -1 else 0
      | _ => 0
    | .inr (.inr (.inr (.inl true))) =>
      match x with
      | .inr (.inr (.inr (.inr _))) => 1
      | _ => 0
    | .inr (.inr (.inr (.inl false))) =>
      match x with
      | .inr (.inr (.inr (.inr _))) => -1
      | _ => 0
    | .inr (.inr (.inr (.inr (.inl ⟨ψ, i⟩)))) =>
      match x with
      | .inl ⟨ψ', φ, tup⟩ =>
        if h : ψ' = ψ then
          let tup' : σ.Arity φ → Z σ' A A' ψ := h ▸ tup
          c - @ite _ ((fun r => tup' r i) ∈ 𝒜.rel φ) (Classical.propDecidable _) (1 : ℚ) 0
        else 0
      | .inr (.inl ()) =>
        @ite _ ((eN σ' A' ψ).symm i ∈ 𝒜'.rel ψ) (Classical.propDecidable _) (1 : ℚ) 0 - c'
      | .inr (.inr (.inl ψ')) => if ψ' = ψ then 1 else 0
      | _ => 0
    | .inr (.inr (.inr (.inr (.inr (.inl ⟨ψ, g⟩))))) =>
      match x with
      | .inl ⟨ψ', φ, tup⟩ =>
        if h : ψ' = ψ then
          let tup' : σ.Arity φ → Z σ' A A' ψ := h ▸ tup
          @ite _ ((fun r => g (tup' r)) ∈ ℬ.rel φ) (Classical.propDecidable _) (1 : ℚ) 0 - s
        else 0
      | .inr (.inr (.inr (.inl ψ'))) => if ψ' = ψ then -1 else 0
      | .inr (.inr (.inr (.inr v))) => if v.1 ⟨ψ, g⟩ then -1 else 0
      | _ => 0
    | .inr (.inr (.inr (.inr (.inr (.inr true))))) =>
      match x with
      | .inr (.inr (.inl ψ)) => -q ψ
      | _ => 0
    | .inr (.inr (.inr (.inr (.inr (.inr false))))) =>
      match x with
      | .inr (.inr (.inr (.inl ψ))) => q ψ
      | _ => 0

end MatLP

/-- Constant-dimension rational LP right-hand-side vector `rhsLP`. -/
@[expose] def rhsLP {σ' : RelSignature} {B' : Type} (σ : RelSignature) (A B A' : Type)
    [Nonempty B] [Fintype A'] [Nonempty B'] (ℬ' : RelStructure σ' B') (s' : ℚ) :
    Row σ A B A' ℬ' → ℚ := fun r =>
  match r with
  | .inr (.inr (.inr (.inl true))) => 1
  | .inr (.inr (.inr (.inl false))) => -1
  | .inr (.inr (.inr (.inr (.inr (.inl _))))) => -s'
  | _ => 0

/-- Rational Farkas descent: if a rational linear system `A *ᵥ x ≤ b` has a real solution, then
it has a rational solution. -/
private theorem rat_feas_of_real_feas {ι κ : Type*} [Finite ι] [Fintype κ]
    (A : Matrix ι κ ℚ) (b : ι → ℚ)
    (h : ∃ x : κ → ℝ, ∀ r : ι, ∑ v : κ, (A r v : ℝ) * x v ≤ (b r : ℝ)) :
    ∃ x : κ → ℚ, ∀ r : ι, ∑ v : κ, A r v * x v ≤ b r := by
  have _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨xReal, hxReal⟩ := h
  by_contra hno_q
  have hnot : ¬ ∃ x : κ → ℚ, A *ᵥ x ≤ b := by
    rintro ⟨x, hx⟩
    exact hno_q ⟨x, fun r => by simpa [Matrix.mulVec, dotProduct] using hx r⟩
  obtain ⟨yq, hyq_nn, hyqA, hyqb⟩ := (Matrix.not_exists_mulVec_le_iff A b).mp hnot
  have hnonneg : 0 ≤ ∑ r : ι, (yq r : ℝ) * ((b r : ℝ) - ∑ x : κ, (A r x : ℝ) * xReal x) :=
    Finset.sum_nonneg fun r _ =>
      mul_nonneg (by exact_mod_cast hyq_nn r) (by linarith [hxReal r])
  have hzero : ∑ r : ι, (yq r : ℝ) * ∑ x : κ, (A r x : ℝ) * xReal x = 0 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hfac : ∑ r : ι, (yq r : ℝ) * ((A r x : ℝ) * xReal x) =
        ((∑ r : ι, yq r * A r x : ℚ) : ℝ) * xReal x := by
      push_cast; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    have h0 : ∑ r : ι, yq r * A r x = 0 := by
      simpa [Matrix.vecMul, dotProduct] using congrFun hyqA x
    rw [hfac, h0, Rat.cast_zero, zero_mul]
  have hlt : ∑ r : ι, (yq r : ℝ) * (b r : ℝ) < 0 := by
    have hr : ((yq ⬝ᵥ b : ℚ) : ℝ) < 0 := by exact_mod_cast hyqb
    simpa [dotProduct, Rat.cast_sum, Rat.cast_mul] using hr
  have hsplit : ∑ r : ι, (yq r : ℝ) * ((b r : ℝ) - ∑ x : κ, (A r x : ℝ) * xReal x) =
      (∑ r : ι, (yq r : ℝ) * (b r : ℝ)) - ∑ r : ι, (yq r : ℝ) * ∑ x : κ, (A r x : ℝ) * xReal x := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  linarith

private abbrev Var₀ (σ σ' : RelSignature) (A A' : Type) [Fintype A'] : Type :=
  (Σ ψ : σ'.Sym, AtomIdx σ σ' A A' ψ) ⊕ Unit ⊕ σ'.Sym ⊕ σ'.Sym

private abbrev Row₀ (σ σ' : RelSignature) (A B A' : Type) [Fintype A'] : Type :=
  (Σ ψ : σ'.Sym, AtomIdx σ σ' A A' ψ) ⊕ Unit ⊕
    (Σ ψ : σ'.Sym, Fin (N σ' A' ψ)) ⊕ (Σ ψ : σ'.Sym, Op σ' A B A' ψ) ⊕ Bool

section LPFeasibleReal

variable {σ σ' : RelSignature} {A B A' B' : Type}
  [Fintype A] [Nonempty A] [DecidableEq A]
  [Finite B] [Nonempty B]
  [Fintype A'] [Nonempty A']
  [Nonempty B']

private noncomputable def matLP₀ (𝒜 : RelStructure σ A) (ℬ : RelStructure σ B) (c s : ℚ)
    (𝒜' : RelStructure σ' A') (c' : ℚ) (q : σ'.Sym → ℚ) :
    Matrix (Row₀ σ σ' A B A') (Var₀ σ σ' A A') ℚ := fun r x =>
  match r with
  | .inl idx => match x with | .inl idx' => if idx = idx' then -1 else 0 | _ => 0
  | .inr (.inl ()) => match x with | .inr (.inl ()) => -1 | _ => 0
  | .inr (.inr (.inl ⟨ψ, i⟩)) =>
    match x with
    | .inl ⟨ψ', φ, tup⟩ =>
      if h : ψ' = ψ then
        let tup' : σ.Arity φ → Z σ' A A' ψ := h ▸ tup
        c - @ite _ ((fun r => tup' r i) ∈ 𝒜.rel φ) (Classical.propDecidable _) (1 : ℚ) 0
      else 0
    | .inr (.inl ()) =>
      @ite _ ((eN σ' A' ψ).symm i ∈ 𝒜'.rel ψ) (Classical.propDecidable _) (1 : ℚ) 0 - c'
    | .inr (.inr (.inl ψ')) => if ψ' = ψ then 1 else 0
    | _ => 0
  | .inr (.inr (.inr (.inl ⟨ψ, g⟩))) =>
    match x with
    | .inl ⟨ψ', φ, tup⟩ =>
      if h : ψ' = ψ then
        let tup' : σ.Arity φ → Z σ' A A' ψ := h ▸ tup
        @ite _ ((fun r => g (tup' r)) ∈ ℬ.rel φ) (Classical.propDecidable _) (1 : ℚ) 0 - s
      else 0
    | .inr (.inr (.inr ψ')) => if ψ' = ψ then -1 else 0
    | _ => 0
  | .inr (.inr (.inr (.inr true))) => match x with | .inr (.inr (.inl ψ)) => -q ψ | _ => 0
  | .inr (.inr (.inr (.inr false))) => match x with | .inr (.inr (.inr ψ)) => q ψ | _ => 0

private noncomputable def pΞFun {𝒜 : RelStructure σ A} {ℬ : RelStructure σ B} {c s : ℚ}
    {𝒜' : RelStructure σ' A'} {ℬ' : RelStructure σ' B'} {c' s' : ℚ}
    (Ξ : ValuedMinionHom (Plu 𝒜 ℬ c s) (Plu 𝒜' ℬ' c' s'))
    (ψ : σ'.Sym) (g : Op σ' A B A' ψ) : ℝ :=
  Ξ.dist.expect fun ξ => if indVec ℬ' ξ ⟨ψ, g⟩ then (1 : ℝ) else 0

private noncomputable def rhsLP₀ {𝒜 : RelStructure σ A} {ℬ : RelStructure σ B} {c s : ℚ}
    {𝒜' : RelStructure σ' A'} {ℬ' : RelStructure σ' B'} {c' s' : ℚ}
    (Ξ : ValuedMinionHom (Plu 𝒜 ℬ c s) (Plu 𝒜' ℬ' c' s')) :
    Row₀ σ σ' A B A' → ℝ := fun r =>
  match r with
  | .inr (.inr (.inr (.inl ⟨ψ, g⟩))) => pΞFun Ξ ψ g - (s' : ℝ)
  | _ => 0

private theorem lp_feasible_real
    {𝒜 : RelStructure σ A} {ℬ : RelStructure σ B} {c s : ℚ}
    {hT₁ : IsMaxPCSPTemplate 𝒜 ℬ c s}
    {𝒜' : RelStructure σ' A'} {ℬ' : RelStructure σ' B'} {c' s' : ℚ}
    (hno₁ : (maxPCSP 𝒜 ℬ c s hT₁).no.Nonempty)
    (Ξ : ValuedMinionHom (Plu 𝒜 ℬ c s) (Plu 𝒜' ℬ' c' s'))
    (q : σ'.Sym → ℚ) (hq_nn : ∀ ψ, 0 ≤ q ψ) (hq_sum : ∑ ψ : σ'.Sym, q ψ = 1) :
    ∃ x₀ : Var₀ σ σ' A A' → ℝ,
      ∀ r : Row₀ σ σ' A B A',
        ∑ v : Var₀ σ σ' A A', (matLP₀ 𝒜 ℬ c s 𝒜' c' q r v : ℝ) * x₀ v ≤ rhsLP₀ Ξ r := by
  classical
  have _ : Fintype B := Fintype.ofFinite B
  let A₀ := matLP₀ 𝒜 ℬ c s 𝒜' c' q
  let pΞ := pΞFun Ξ
  let b₀ := rhsLP₀ Ξ
  suffices ∃ x₀ : Var₀ σ σ' A A' → ℝ,
      ∀ r : Row₀ σ σ' A B A', ∑ v : Var₀ σ σ' A A', (A₀ r v : ℝ) * x₀ v ≤ b₀ r by
    exact this
  · by_contra hno_sol
    have hreal_farkas : ∃ y : Row₀ σ σ' A B A' → ℝ, (∀ r, 0 ≤ y r) ∧
        (∀ v, ∑ r : Row₀ σ σ' A B A', y r * (A₀ r v : ℝ) = 0) ∧
          ∑ r : Row₀ σ σ' A B A', y r * b₀ r < 0 := by
      have hnot : ¬ ∃ x₀ : Var₀ σ σ' A A' → ℝ, (A₀.map (Rat.cast : ℚ → ℝ)) *ᵥ x₀ ≤ b₀ := by
        rintro ⟨x₀, hx₀⟩
        exact hno_sol ⟨x₀, fun r => by simpa [Matrix.mulVec, dotProduct] using hx₀ r⟩
      obtain ⟨y, hy_nn, hyA, hyb⟩ := (Matrix.not_exists_mulVec_le_iff _ b₀).mp hnot
      exact ⟨y, fun r => hy_nn r,
        fun v => by simpa [Matrix.vecMul, dotProduct] using congrFun hyA v,
        by simpa [dotProduct] using hyb⟩
    obtain ⟨yq, hyq_nn, hyqA, hyqb⟩ := exists_rat_farkas_of_real A₀ b₀ hreal_farkas
    let u (ψ : σ'.Sym) (i : Fin (N σ' A' ψ)) : ℚ := yq (.inr (.inr (.inl ⟨ψ, i⟩)))
    let v (ψ : σ'.Sym) (g : Op σ' A B A' ψ) : ℚ := yq (.inr (.inr (.inr (.inl ⟨ψ, g⟩))))
    let U : ℚ := yq (.inr (.inr (.inr (.inr true))))
    let V : ℚ := yq (.inr (.inr (.inr (.inr false))))
    have hu_nn : ∀ ψ i, 0 ≤ u ψ i := fun ψ i => hyq_nn _
    have hv_nn : ∀ ψ g, 0 ≤ v ψ g := fun ψ g => hyq_nn _
    have hU_nn : 0 ≤ U := hyq_nn _
    have hV_nn : 0 ≤ V := hyq_nn _
    have hsum_u : ∀ ψ : σ'.Sym, ∑ i : Fin (N σ' A' ψ), u ψ i = U * q ψ := by
      intro ψ
      have h := hyqA (.inr (.inr (.inl ψ)))
      dsimp only [Row₀] at h
      simp only [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sigma,
        A₀, matLP₀, mul_zero, Finset.sum_const_zero, zero_add, add_zero, mul_ite, mul_one,
        mul_neg] at h
      have h1 : ∑ ψ' : σ'.Sym, ∑ i : Fin (N σ' A' ψ'), (if ψ = ψ' then u ψ' i else 0) =
          ∑ i : Fin (N σ' A' ψ), u ψ i := by
        rw [Finset.sum_eq_single ψ]
        · simp
        · intro ψ' _ hne; simp [Ne.symm hne]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      rw [h1] at h
      linarith
    have hsum_v : ∀ ψ : σ'.Sym, ∑ g : Op σ' A B A' ψ, v ψ g = V * q ψ := by
      intro ψ
      have h := hyqA (.inr (.inr (.inr ψ)))
      dsimp only [Row₀] at h
      simp only [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sigma,
        A₀, matLP₀, mul_zero, Finset.sum_const_zero, zero_add, mul_ite, mul_neg, mul_one] at h
      have h1 : ∑ ψ' : σ'.Sym, ∑ g : Op σ' A B A' ψ', (if ψ = ψ' then -v ψ' g else 0) =
          -(∑ g : Op σ' A B A' ψ, v ψ g) := by
        rw [Finset.sum_eq_single ψ]
        · simp [Finset.sum_neg_distrib]
        · intro ψ' _ hne; simp [Ne.symm hne]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      rw [h1] at h
      linarith
    have hdual_lam : 0 ≤ ∑ ψ : σ'.Sym, ∑ i : Fin (N σ' A' ψ),
        u ψ i * ((if (eN σ' A' ψ).symm i ∈ 𝒜'.rel ψ then (1 : ℚ) else 0) - c') := by
      have h := hyqA (.inr (.inl ()))
      dsimp only [Row₀] at h
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_bool, Fintype.sum_sigma,
        A₀, matLP₀, mul_zero, Finset.sum_const_zero, zero_add, add_zero, mul_neg, mul_one] at h
      have hnn : 0 ≤ yq (.inr (.inl ())) := hyq_nn _
      linarith
    have hdual_W : ∀ (ψ : σ'.Sym) (φ : σ.Sym) (tup : σ.Arity φ → Z σ' A A' ψ),
        ∑ i : Fin (N σ' A' ψ),
          u ψ i * ((if (fun r => tup r i) ∈ 𝒜.rel φ then (1 : ℚ) else 0) - c) ≤
        ∑ g : Op σ' A B A' ψ,
          v ψ g * ((if (fun r => g (tup r)) ∈ ℬ.rel φ then (1 : ℚ) else 0) - s) := by
      intro ψ φ tup
      have h := hyqA (.inl ⟨ψ, φ, tup⟩)
      dsimp only [Row₀] at h
      simp only [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sigma,
        A₀, matLP₀, mul_zero, Finset.sum_const_zero, zero_add, add_zero, mul_ite, mul_neg,
        mul_one] at h
      have h1 : ∑ x : σ'.Sym, ∑ x₁ : σ.Sym, ∑ y : σ.Arity x₁ → Z σ' A A' x,
          (if (⟨x, ⟨x₁, y⟩⟩ : Σ ψ' : σ'.Sym, AtomIdx σ σ' A A' ψ') = ⟨ψ, ⟨φ, tup⟩⟩
            then -yq (.inl ⟨x, ⟨x₁, y⟩⟩) else 0) = -yq (.inl ⟨ψ, φ, tup⟩) := by
        have hs : ∀ f : (Σ ψ' : σ'.Sym, AtomIdx σ σ' A A' ψ') → ℚ,
            (∑ x : σ'.Sym, ∑ x₁ : σ.Sym, ∑ y : σ.Arity x₁ → Z σ' A A' x, f ⟨x, ⟨x₁, y⟩⟩) =
              ∑ p : Σ ψ' : σ'.Sym, AtomIdx σ σ' A A' ψ', f p := fun f => by
          simp [Fintype.sum_sigma]
        rw [hs (fun p => if p = ⟨ψ, ⟨φ, tup⟩⟩ then -yq (.inl p) else 0)]
        simp
      have h2 : ∑ ψ' : σ'.Sym, ∑ i : Fin (N σ' A' ψ'),
          u ψ' i * (if hEq : ψ = ψ' then
            c - (if (fun r => (hEq ▸ tup : σ.Arity φ → Z σ' A A' ψ') r i) ∈ 𝒜.rel φ
              then (1 : ℚ) else 0)
            else 0) =
          -(∑ i : Fin (N σ' A' ψ),
            u ψ i * ((if (fun r => tup r i) ∈ 𝒜.rel φ then (1 : ℚ) else 0) - c)) := by
        rw [Finset.sum_eq_single ψ]
        · simp only [↓reduceDIte, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        · intro ψ' _ hne; simp [Ne.symm hne]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      have h3 : ∑ ψ' : σ'.Sym, ∑ g : Op σ' A B A' ψ',
          v ψ' g * (if hEq : ψ = ψ' then
            (if (fun r => g ((hEq ▸ tup : σ.Arity φ → Z σ' A A' ψ') r)) ∈ ℬ.rel φ
              then (1 : ℚ) else 0) - s
            else 0) =
          ∑ g : Op σ' A B A' ψ,
            v ψ g * ((if (fun r => g (tup r)) ∈ ℬ.rel φ then (1 : ℚ) else 0) - s) := by
        rw [Finset.sum_eq_single ψ]
        · simp
        · intro ψ' _ hne; simp [Ne.symm hne]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      rw [h1, h2, h3] at h
      have hnn : 0 ≤ yq (.inl ⟨ψ, φ, tup⟩) := hyq_nn _
      linarith
    have hdual_obj : ∑ ψ : σ'.Sym, ∑ g : Op σ' A B A' ψ,
        (v ψ g : ℝ) * (pΞ ψ g - (s' : ℝ)) < 0 := by
      dsimp only [Row₀] at hyqb
      simpa [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_bool, Fintype.sum_sigma,
        b₀, rhsLP₀, pΞ, v] using hyqb
    have hV_pos : 0 < V := by
      by_contra hle0
      have hV0 : V = 0 := le_antisymm (not_lt.mp hle0) hV_nn
      have hv0 : ∀ ψ g, v ψ g = 0 := fun ψ g => by
        have hs := hsum_v ψ; rw [hV0, zero_mul] at hs
        exact (Finset.sum_eq_zero_iff_of_nonneg fun g' _ => hv_nn ψ g').mp hs g (Finset.mem_univ _)
      simp [hv0] at hdual_obj
    let eCarr (ψ : σ'.Sym) : (fullMinion A B).carrier (N σ' A' ψ) ≃ Op σ' A B A' ψ :=
      { toFun := Subtype.val
        invFun := fun g => ⟨g, Set.mem_univ g⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let PosSym := {ψ : σ'.Sym // 0 < q ψ}
    have hpos_ne : Nonempty PosSym := by
      by_contra h0
      have hall0 : ∀ ψ : σ'.Sym, q ψ = 0 := fun ψ =>
        le_antisymm (not_lt.mp fun hpos => h0 ⟨⟨ψ, hpos⟩⟩) (hq_nn ψ)
      simp [hall0] at hq_sum
    let κ : ℚ := U / V
    have hκ_nn : 0 ≤ κ := div_nonneg hU_nn hV_pos.le
    have hU_pos : 0 < U := by
      by_contra hle0
      have hU0 : U = 0 := le_antisymm (not_lt.mp hle0) hU_nn
      obtain ⟨⟨ψ₀, hψ₀⟩⟩ := hpos_ne
      have hu0 : ∀ i : Fin (N σ' A' ψ₀), u ψ₀ i = 0 := fun i => by
        have hs := hsum_u ψ₀; rw [hU0, zero_mul] at hs
        exact (Finset.sum_eq_zero_iff_of_nonneg fun i' _ => hu_nn ψ₀ i').mp hs i
          (Finset.mem_univ _)
      have hVψ₀ : 0 < V * q ψ₀ := mul_pos hV_pos hψ₀
      have hN_pos : 0 < N σ' A' ψ₀ := Fintype.card_pos
      let Ω₀ : Weighting (fullMinion A B) (N σ' A' ψ₀) :=
        { inDist := FinProbDist.dirac ⟨0, hN_pos⟩
          outDist :=
            { support := Finset.univ
              prob := fun f => ((v ψ₀ f.1 / (V * q ψ₀) : ℚ) : ℝ)
              nonneg := fun f => by exact_mod_cast div_nonneg (hv_nn ψ₀ f.1) hVψ₀.le
              zero_outside := fun _ h => (h (Finset.mem_univ _)).elim
              sum_eq_one := by
                have hs : ∑ f : (fullMinion A B).carrier (N σ' A' ψ₀),
                    (v ψ₀ f.1 / (V * q ψ₀) : ℚ) = 1 := by
                  rw [← Finset.sum_div]
                  have hsum : ∑ f : (fullMinion A B).carrier (N σ' A' ψ₀), v ψ₀ f.1 =
                      ∑ g : Op σ' A B A' ψ₀, v ψ₀ g :=
                    Fintype.sum_equiv (eCarr ψ₀) _ _ fun _ => rfl
                  rw [hsum, hsum_v ψ₀, div_self hVψ₀.ne']
                exact_mod_cast hs } }
      apply no_zero_polymorphism_of_no_nonempty hno₁ Ω₀
      refine ⟨le_rfl, fun φ M => ?_⟩
      simp only [Rat.cast_zero, zero_mul, ge_iff_le, sub_nonneg]
      have hW := hdual_W ψ₀ φ M
      simp only [hu0, zero_mul, Finset.sum_const_zero] at hW
      have hdiv : 0 ≤ (∑ g : Op σ' A B A' ψ₀, v ψ₀ g *
          ((if (fun r => g (M r)) ∈ ℬ.rel φ then (1 : ℚ) else 0) - s)) / (V * q ψ₀) :=
        div_nonneg hW hVψ₀.le
      have hdiv_r : (0 : ℝ) ≤ (((∑ g : Op σ' A B A' ψ₀, v ψ₀ g *
          ((if (fun r => g (M r)) ∈ ℬ.rel φ then (1 : ℚ) else 0) - s)) /
          (V * q ψ₀) : ℚ) : ℝ) := by
        exact_mod_cast hdiv
      have heq : Ω₀.outDist.expect
            (fun f => if (fun r => f.1 (M r)) ∈ ℬ.rel φ then (1 : ℝ) else 0) - (s : ℝ) =
          (((∑ g : Op σ' A B A' ψ₀, v ψ₀ g *
            ((if (fun r => g (M r)) ∈ ℬ.rel φ then (1 : ℚ) else 0) - s)) /
            (V * q ψ₀) : ℚ) : ℝ) := by
        rw [← Ω₀.outDist.expect_const (s : ℝ), ← FinProbDist.expect_sub]
        rw [FinProbDist.expect_eq_sum]
        dsimp only [Ω₀]
        refine (Fintype.sum_equiv (eCarr ψ₀) _
          (fun g : Op σ' A B A' ψ₀ => ((v ψ₀ g / (V * q ψ₀) : ℚ) : ℝ) *
            ((if (fun r => g (M r)) ∈ ℬ.rel φ then (1 : ℝ) else 0) - (s : ℝ)))
          (fun _ => rfl)).trans ?_
        push_cast
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun g _ => ?_
        split_ifs <;> push_cast <;> ring
      linarith
    let ePos := Fintype.equivFin PosSym
    let kPos := Fintype.card PosSym
    let ns : Fin kPos → ℕ := fun idx => N σ' A' (ePos.symm idx).1
    let mkΩ (p : PosSym) : Weighting (fullMinion A B) (N σ' A' p.1) :=
      { inDist :=
          { support := Finset.univ
            prob := fun i => ((u p.1 i / (U * q p.1) : ℚ) : ℝ)
            nonneg := fun i => by
              exact_mod_cast div_nonneg (hu_nn p.1 i) (mul_pos hU_pos p.2).le
            zero_outside := fun _ h => (h (Finset.mem_univ _)).elim
            sum_eq_one := by
              have hs : ∑ i : Fin (N σ' A' p.1), u p.1 i / (U * q p.1) = 1 := by
                rw [← Finset.sum_div, hsum_u p.1, div_self (mul_pos hU_pos p.2).ne']
              exact_mod_cast hs }
        outDist :=
          { support := Finset.univ
            prob := fun f => ((v p.1 f.1 / (V * q p.1) : ℚ) : ℝ)
            nonneg := fun f => by
              exact_mod_cast div_nonneg (hv_nn p.1 f.1) (mul_pos hV_pos p.2).le
            zero_outside := fun _ h => (h (Finset.mem_univ _)).elim
            sum_eq_one := by
              have hs : ∑ f : (fullMinion A B).carrier (N σ' A' p.1),
                  v p.1 f.1 / (V * q p.1) = 1 := by
                rw [← Finset.sum_div]
                have hsum : ∑ f : (fullMinion A B).carrier (N σ' A' p.1), v p.1 f.1 =
                    ∑ g : Op σ' A B A' p.1, v p.1 g :=
                  Fintype.sum_equiv (eCarr p.1) _ _ fun _ => rfl
                rw [hsum, hsum_v p.1, div_self (mul_pos hV_pos p.2).ne']
              exact_mod_cast hs } }
    let Ωs : ∀ j : Fin kPos, Weighting (fullMinion A B) (ns j) := fun j => mkΩ (ePos.symm j)
    have hΩs_mem : Ωs ∈ (Plu 𝒜 ℬ c s).mem ns := by
      refine ⟨κ, fun j => ⟨hκ_nn, fun φ M => ?_⟩⟩
      set p := ePos.symm j
      have hVq : 0 < V * q p.1 := mul_pos hV_pos p.2
      have hW := hdual_W p.1 φ M
      have hW_div : (∑ i : Fin (N σ' A' p.1), u p.1 i *
            ((if (fun r => M r i) ∈ 𝒜.rel φ then (1 : ℚ) else 0) - c)) / (V * q p.1) ≤
          (∑ g : Op σ' A B A' p.1, v p.1 g *
            ((if (fun r => g (M r)) ∈ ℬ.rel φ then (1 : ℚ) else 0) - s)) / (V * q p.1) :=
        div_le_div_of_nonneg_right hW hVq.le
      have hW_r : (((∑ i : Fin (N σ' A' p.1), u p.1 i *
            ((if (fun r => M r i) ∈ 𝒜.rel φ then (1 : ℚ) else 0) - c)) /
            (V * q p.1) : ℚ) : ℝ) ≤
          (((∑ g : Op σ' A B A' p.1, v p.1 g *
            ((if (fun r => g (M r)) ∈ ℬ.rel φ then (1 : ℚ) else 0) - s)) /
            (V * q p.1) : ℚ) : ℝ) := by
        exact_mod_cast hW_div
      have hlhs_eq : (Ωs j).outDist.expect
            (fun f => if (fun r => f.1 (M r)) ∈ ℬ.rel φ then (1 : ℝ) else 0) - (s : ℝ) =
          (((∑ g : Op σ' A B A' p.1, v p.1 g *
            ((if (fun r => g (M r)) ∈ ℬ.rel φ then (1 : ℚ) else 0) - s)) /
            (V * q p.1) : ℚ) : ℝ) := by
        rw [← (Ωs j).outDist.expect_const (s : ℝ), ← FinProbDist.expect_sub]
        rw [FinProbDist.expect_eq_sum]
        dsimp only [Ωs, mkΩ, p]
        refine (Fintype.sum_equiv (eCarr p.1) _
          (fun g : Op σ' A B A' p.1 => ((v p.1 g / (V * q p.1) : ℚ) : ℝ) *
            ((if (fun r => g (M r)) ∈ ℬ.rel φ then (1 : ℝ) else 0) - (s : ℝ)))
          (fun _ => rfl)).trans ?_
        push_cast; rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun g _ => by split_ifs <;> push_cast <;> ring
      have hrhs_eq : (κ : ℝ) *
          ((Ωs j).inDist.expect
            (fun i => if (fun r => M r i) ∈ 𝒜.rel φ then (1 : ℝ) else 0) - (c : ℝ)) =
          (((∑ i : Fin (N σ' A' p.1), u p.1 i *
            ((if (fun r => M r i) ∈ 𝒜.rel φ then (1 : ℚ) else 0) - c)) /
            (V * q p.1) : ℚ) : ℝ) := by
        rw [← (Ωs j).inDist.expect_const (c : ℝ), ← FinProbDist.expect_sub]
        rw [FinProbDist.expect_eq_sum]
        dsimp only [Ωs, mkΩ, κ, p]
        push_cast
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hU_ne : (U : ℝ) ≠ 0 := by exact_mod_cast hU_pos.ne'
        have hV_ne : (V : ℝ) ≠ 0 := by exact_mod_cast hV_pos.ne'
        have hq_ne : (q (ePos.symm j).1 : ℝ) ≠ 0 := by exact_mod_cast (ePos.symm j).2.ne'
        split_ifs <;> push_cast <;> field_simp [hU_ne, hV_ne, hq_ne]
      change (Ωs j).outDist.expect
          (fun f => if (fun r => f.1 (M r)) ∈ ℬ.rel φ then (1 : ℝ) else 0) - (s : ℝ) ≥
        (κ : ℝ) * ((Ωs j).inDist.expect
          (fun i => if (fun r => M r i) ∈ 𝒜.rel φ then (1 : ℝ) else 0) - (c : ℝ))
      rw [hlhs_eq, hrhs_eq]
      exact hW_r
    obtain ⟨κ', hκ'⟩ := Ξ.maps_mem hΩs_mem
    have hge_total : 0 ≤ ∑ ψ : σ'.Sym, ∑ g : Op σ' A B A' ψ,
        (v ψ g : ℝ) * (pΞ ψ g - (s' : ℝ)) := by
      have hv_zero : ∀ ψ : σ'.Sym, ¬ 0 < q ψ → ∀ g : Op σ' A B A' ψ, v ψ g = 0 := fun ψ h0 g => by
        have hq0 : q ψ = 0 := le_antisymm (not_lt.mp h0) (hq_nn ψ)
        have hs := hsum_v ψ; rw [hq0, mul_zero] at hs
        exact (Finset.sum_eq_zero_iff_of_nonneg fun g' _ => hv_nn ψ g').mp hs g (Finset.mem_univ _)
      have hu_zero : ∀ ψ : σ'.Sym, ¬ 0 < q ψ → ∀ i : Fin (N σ' A' ψ), u ψ i = 0 := fun ψ h0 i => by
        have hq0 : q ψ = 0 := le_antisymm (not_lt.mp h0) (hq_nn ψ)
        have hs := hsum_u ψ; rw [hq0, mul_zero] at hs
        exact (Finset.sum_eq_zero_iff_of_nonneg fun i' _ => hu_nn ψ i').mp hs i (Finset.mem_univ _)
      have hper_pos : ∀ p : PosSym,
          ((κ' : ℝ) * ((V : ℝ) / (U : ℝ))) *
            ∑ i : Fin (N σ' A' p.1), (u p.1 i : ℝ) *
              ((if (eN σ' A' p.1).symm i ∈ 𝒜'.rel p.1 then (1 : ℝ) else 0) - (c' : ℝ)) ≤
          ∑ g : Op σ' A B A' p.1, (v p.1 g : ℝ) * (pΞ p.1 g - (s' : ℝ)) := by
        intro p
        obtain ⟨j, rfl⟩ := ePos.symm.surjective p
        have hpoly := (hκ' j).2 (ePos.symm j).1 (Mψ σ' A' (ePos.symm j).1)
        have hVq : (0 : ℝ) < (V : ℝ) * (q (ePos.symm j).1 : ℝ) := by
          exact_mod_cast mul_pos hV_pos (ePos.symm j).2
        have hmul := mul_le_mul_of_nonneg_left hpoly hVq.le
        have hlhs : (V : ℝ) * (q (ePos.symm j).1 : ℝ) *
            (((pushWeighting Ξ.dist (Ωs j)).outDist.expect fun f =>
                if (fun r => f.1 (Mψ σ' A' (ePos.symm j).1 r)) ∈ ℬ'.rel (ePos.symm j).1
                then (1 : ℝ) else 0) -
              (s' : ℝ)) =
            ∑ g : Op σ' A B A' (ePos.symm j).1, (v (ePos.symm j).1 g : ℝ) *
              (pΞ (ePos.symm j).1 g - (s' : ℝ)) := by
          rw [pushWeighting_outDist, FinProbDist.expect_map, FinProbDist.expect_prod]
          dsimp only [Function.comp_def]
          have hswap :
              (Ξ.dist.expect fun ξ => (Ωs j).outDist.expect fun f =>
                if (fun r => (ξ.toFun (ns j) f).1 (Mψ σ' A' (ePos.symm j).1 r)) ∈
                    ℬ'.rel (ePos.symm j).1
                then (1 : ℝ) else 0) =
              (Ωs j).outDist.expect fun f =>
                Ξ.dist.expect fun ξ =>
                  if (fun r => (ξ.toFun (ns j) f).1 (Mψ σ' A' (ePos.symm j).1 r)) ∈
                      ℬ'.rel (ePos.symm j).1
                  then (1 : ℝ) else 0 := by
            simp only [FinProbDist.expect_eq_sum]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun f _ =>
              Finset.sum_congr rfl fun ξ _ => by ring
          rw [hswap]
          conv_lhs => rw [← (Ωs j).outDist.expect_const (s' : ℝ), ← FinProbDist.expect_sub]
          rw [FinProbDist.expect_eq_sum]
          dsimp only [Ωs, mkΩ]
          rw [Finset.mul_sum]
          refine (Fintype.sum_equiv (eCarr (ePos.symm j).1) _
            (fun g : Op σ' A B A' (ePos.symm j).1 =>
              (V : ℝ) * (q (ePos.symm j).1 : ℝ) *
                (((v (ePos.symm j).1 g / (V * q (ePos.symm j).1) : ℚ) : ℝ) *
                  (pΞ (ePos.symm j).1 g - (s' : ℝ))))
            (fun g => by
              congr 3; dsimp only [pΞ, pΞFun]; rw [FinProbDist.expect_eq_sum]
              refine Finset.sum_congr rfl fun ξ _ => ?_
              simp [indVec, ns, eCarr])).trans ?_
          refine Finset.sum_congr rfl fun g _ => ?_
          have hV_ne : (V : ℝ) ≠ 0 := by exact_mod_cast hV_pos.ne'
          have hq_ne : (q (ePos.symm j).1 : ℝ) ≠ 0 := by exact_mod_cast (ePos.symm j).2.ne'
          push_cast
          field_simp [hV_ne, hq_ne]
        have hrhs : (V : ℝ) * (q (ePos.symm j).1 : ℝ) *
            ((κ' : ℝ) * (((pushWeighting Ξ.dist (Ωs j)).inDist.expect fun i =>
                if (fun r => Mψ σ' A' (ePos.symm j).1 r i) ∈ 𝒜'.rel (ePos.symm j).1
                then (1 : ℝ) else 0) - (c' : ℝ))) =
            ((κ' : ℝ) * ((V : ℝ) / (U : ℝ))) *
              ∑ i : Fin (N σ' A' (ePos.symm j).1), (u (ePos.symm j).1 i : ℝ) *
                ((if (eN σ' A' (ePos.symm j).1).symm i ∈ 𝒜'.rel (ePos.symm j).1
                  then (1 : ℝ) else 0) - (c' : ℝ)) := by
          rw [pushWeighting_inDist]
          conv_lhs => rw [← (Ωs j).inDist.expect_const (c' : ℝ), ← FinProbDist.expect_sub]
          rw [FinProbDist.expect_eq_sum]
          dsimp only [Ωs, mkΩ, Mψ]
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hU_ne : (U : ℝ) ≠ 0 := by exact_mod_cast hU_pos.ne'
          have hq_ne : (q (ePos.symm j).1 : ℝ) ≠ 0 := by exact_mod_cast (ePos.symm j).2.ne'
          push_cast
          field_simp [hU_ne, hq_ne]
          rfl
        dsimp only at hmul
        linarith
      have hsum_pos :
          ((κ' : ℝ) * ((V : ℝ) / (U : ℝ))) *
            ∑ ψ : σ'.Sym, ∑ i : Fin (N σ' A' ψ), (u ψ i : ℝ) *
              ((if (eN σ' A' ψ).symm i ∈ 𝒜'.rel ψ then (1 : ℝ) else 0) - (c' : ℝ)) ≤
          ∑ ψ : σ'.Sym, ∑ g : Op σ' A B A' ψ, (v ψ g : ℝ) * (pΞ ψ g - (s' : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ψ _ => ?_
        by_cases hqψ : 0 < q ψ
        · exact hper_pos ⟨ψ, hqψ⟩
        · simp [hv_zero ψ hqψ, hu_zero ψ hqψ]
      have hfac_nn : 0 ≤ (κ' : ℝ) * ((V : ℝ) / (U : ℝ)) := by
        have hκ'nn : (0 : ℝ) ≤ (κ' : ℝ) := by
          obtain ⟨⟨ψ₀, hψ₀⟩⟩ := hpos_ne
          exact_mod_cast (hκ' (ePos ⟨ψ₀, hψ₀⟩)).1
        have hVnn : (0 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV_pos.le
        have hUnn : (0 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU_pos.le
        positivity
      have hlam_r : (0 : ℝ) ≤ ∑ ψ : σ'.Sym, ∑ i : Fin (N σ' A' ψ), (u ψ i : ℝ) *
          ((if (eN σ' A' ψ).symm i ∈ 𝒜'.rel ψ then (1 : ℝ) else 0) - (c' : ℝ)) := by
        have hr : (0 : ℝ) ≤ ((∑ ψ : σ'.Sym, ∑ i : Fin (N σ' A' ψ),
            u ψ i * ((if (eN σ' A' ψ).symm i ∈ 𝒜'.rel ψ then (1 : ℚ) else 0) - c') : ℚ) : ℝ) := by
          exact_mod_cast hdual_lam
        simpa [Rat.cast_sum, Rat.cast_mul, Rat.cast_sub, apply_ite] using hr
      exact (mul_nonneg hfac_nn hlam_r).trans hsum_pos
    linarith

end LPFeasibleReal

section LPFeasible

variable {σ σ' : RelSignature} {A B A' B' : Type}
  [Fintype A] [Nonempty A] [DecidableEq A]
  [Fintype B] [Nonempty B]
  [Fintype A'] [Nonempty A']
  [Nonempty B']

/-- **Key LP Feasibility Theorem**: for every probability vector `q : σ'.Sym → ℚ`
(`q ≥ 0`, `∑ q = 1`), the rational LP `matLP q *ᵥ x ≤ rhsLP` admits an exact rational solution. -/
theorem lp_feasible
    {𝒜 : RelStructure σ A} {ℬ : RelStructure σ B} {c s : ℚ}
    {hT₁ : IsMaxPCSPTemplate 𝒜 ℬ c s}
    {𝒜' : RelStructure σ' A'} {ℬ' : RelStructure σ' B'} {c' s' : ℚ}
    [Fintype (SHom A B A' ℬ')]
    (hno₁ : (maxPCSP 𝒜 ℬ c s hT₁).no.Nonempty)
    (Ξ : ValuedMinionHom (Plu 𝒜 ℬ c s) (Plu 𝒜' ℬ' c' s'))
    (q : σ'.Sym → ℚ) (hq_nn : ∀ ψ, 0 ≤ q ψ) (hq_sum : ∑ ψ : σ'.Sym, q ψ = 1) :
    ∃ x : Var σ A B A' ℬ' → ℚ,
      ∀ r : Row σ A B A' ℬ',
        ∑ v : Var σ A B A' ℬ', matLP 𝒜 ℬ c s 𝒜' ℬ' c' q r v * x v ≤
          rhsLP σ A B A' ℬ' s' r := by
  classical
  obtain ⟨x₀, hx₀⟩ := lp_feasible_real hno₁ Ξ q hq_nn hq_sum
  let μΞ : FinProbDist (SHom A B A' ℬ') := Ξ.dist.map fun ξ => ⟨indVec ℬ' ξ, ⟨ξ, rfl⟩⟩
  let xReal : Var σ A B A' ℬ' → ℝ := fun x =>
    match x with
    | .inl idx => x₀ (.inl idx)
    | .inr (.inl ()) => x₀ (.inr (.inl ()))
    | .inr (.inr (.inl ψ)) => x₀ (.inr (.inr (.inl ψ)))
    | .inr (.inr (.inr (.inl ψ))) => x₀ (.inr (.inr (.inr ψ)))
    | .inr (.inr (.inr (.inr v))) => μΞ.prob v
  have hxReal : ∀ r : Row σ A B A' ℬ',
      ∑ x : Var σ A B A' ℬ', (matLP 𝒜 ℬ c s 𝒜' ℬ' c' q r x : ℝ) * xReal x ≤
        (rhsLP σ A B A' ℬ' s' r : ℝ) := by
    intro r
    have hμ_sum : ∑ v : SHom A B A' ℬ', μΞ.prob v = 1 := by
      have h := μΞ.expect_eq_sum_univ (fun _ => 1)
      simpa [FinProbDist.expect_const] using h.symm
    have hμ_ind : ∀ (ψ : σ'.Sym) (g : Op σ' A B A' ψ),
        ∑ v : SHom A B A' ℬ', (if v.1 ⟨ψ, g⟩ then (1 : ℝ) else 0) * μΞ.prob v = pΞFun Ξ ψ g := by
      intro ψ g
      have h1 : ∑ v : SHom A B A' ℬ', (if v.1 ⟨ψ, g⟩ then (1 : ℝ) else 0) * μΞ.prob v =
          μΞ.expect fun v => if v.1 ⟨ψ, g⟩ then (1 : ℝ) else 0 := by
        rw [μΞ.expect_eq_sum_univ]
        refine Finset.sum_congr rfl fun v _ => mul_comm _ _
      rw [h1, FinProbDist.expect_map]; rfl
    rcases r with idx | ⟨⟩ | v | b | ⟨ψ, i⟩ | ⟨ψ, g⟩ | b
    · have h := hx₀ (.inl idx)
      simpa [Var, Var₀, Fintype.sum_sum_type, matLP, rhsLP, xReal, matLP₀, rhsLP₀] using h
    · have h := hx₀ (.inr (.inl ()))
      simpa [Var, Var₀, Fintype.sum_sum_type, matLP, rhsLP, xReal, matLP₀, rhsLP₀] using h
    · simp only [Var, Fintype.sum_sum_type, matLP, rhsLP, xReal, apply_ite (Rat.cast : ℚ → ℝ),
        Rat.cast_neg, Rat.cast_one, Rat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add,
        ite_mul, neg_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      linarith [μΞ.nonneg v]
    · cases b
      · simp only [Var, Fintype.sum_sum_type, matLP, rhsLP, xReal, Rat.cast_neg, Rat.cast_one,
          Rat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, neg_mul, one_mul,
          Finset.sum_neg_distrib, hμ_sum, le_refl]
      · simp only [Var, Fintype.sum_sum_type, matLP, rhsLP, xReal, Rat.cast_one, Rat.cast_zero,
          zero_mul, Finset.sum_const_zero, zero_add, one_mul, hμ_sum, le_refl]
    · have h := hx₀ (.inr (.inr (.inl ⟨ψ, i⟩)))
      simpa [Var, Var₀, Fintype.sum_sum_type, matLP, rhsLP, xReal, matLP₀, rhsLP₀] using h
    · have h := hx₀ (.inr (.inr (.inr (.inl ⟨ψ, g⟩))))
      have hrew : ∑ x : Var σ A B A' ℬ',
            (matLP 𝒜 ℬ c s 𝒜' ℬ' c' q (.inr (.inr (.inr (.inr (.inr (.inl ⟨ψ, g⟩)))))) x : ℝ) *
              xReal x =
          (∑ x : Var₀ σ σ' A A',
            (matLP₀ 𝒜 ℬ c s 𝒜' c' q (.inr (.inr (.inr (.inl ⟨ψ, g⟩)))) x : ℝ) * x₀ x) -
            pΞFun Ξ ψ g := by
        simp only [Var, Var₀, Fintype.sum_sum_type, matLP, matLP₀, xReal]
        have hmu_neg : ∑ v : SHom A B A' ℬ',
            ((if v.1 ⟨ψ, g⟩ = true then (-1 : ℚ) else 0 : ℚ) : ℝ) * μΞ.prob v =
              -pΞFun Ξ ψ g := by
          rw [← hμ_ind ψ g, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
        rw [hmu_neg]; ring
      rw [hrew]; dsimp only [rhsLP, rhsLP₀] at h ⊢; rw [Rat.cast_neg]; linarith
    · cases b
      · have h := hx₀ (.inr (.inr (.inr (.inr false))))
        simpa [Var, Var₀, Fintype.sum_sum_type, matLP, rhsLP, xReal, matLP₀, rhsLP₀] using h
      · have h := hx₀ (.inr (.inr (.inr (.inr true))))
        simpa [Var, Var₀, Fintype.sum_sum_type, matLP, rhsLP, xReal, matLP₀, rhsLP₀] using h
  exact rat_feas_of_real_feas (matLP 𝒜 ℬ c s 𝒜' ℬ' c' q) (rhsLP σ A B A' ℬ' s') ⟨xReal, hxReal⟩

end LPFeasible

/-! ### Variable-identification gadget encoding -/

/-- Stride `|A' → A|` for shared vertex variables (`1 mod 3`). -/
abbrev KShared (A A' : Type) [Fintype A] [Fintype A'] [DecidableEq A'] : ℕ :=
  Fintype.card (A' → A)

/-- Stride `1 + max_ψ |Z(ψ)|` for private per-atom variables (`2 mod 3`). -/
@[expose] def KPriv (σ' : RelSignature) (A A' : Type) [Fintype A] [Fintype A'] : ℕ :=
  (Finset.univ.sup fun ψ : σ'.Sym => Fintype.card (Z σ' A A' ψ)) + 1

/-- Predicate asserting that `f : A' → A` is constant. -/
@[expose] def isConstFn {A A' : Type} (f : A' → A) : Prop :=
  ∃ a : A, ∀ x : A', f x = a

/-- Shared variable index (`0 mod 3` if constant, `1 mod 3` if non-constant on vertex `v`). -/
@[expose] noncomputable def sharedVar (A A' : Type) [Fintype A] [Fintype A'] [DecidableEq A']
    (v : ℕ) (f : A' → A) : ℕ :=
  @dite _ (isConstFn f) (Classical.propDecidable _)
    (fun h => 3 * (Fintype.equivFin A h.choose).val)
    (fun _ => 3 * (KShared A A' * v + (Fintype.equivFin (A' → A) f).val) + 1)

/-- Classify `F : Z ψ` as depending on a unique non-constant coordinate `(i, f)`, if any. -/
@[expose] noncomputable def singleCoord (σ' : RelSignature) (A A' : Type)
    [Fintype A] [Nonempty A'] [Fintype A'] [DecidableEq A'] (ψ : σ'.Sym) (F : Z σ' A A' ψ) :
    Option (σ'.Arity ψ × (A' → A)) :=
  @ite _ (isConstFn (fun a : A' => F (eN σ' A' ψ (fun _ => a))) ∧
      (∀ x : Fin (N σ' A' ψ), F x = F (eN σ' A' ψ (fun _ => Classical.arbitrary A'))))
    (Classical.propDecidable _) none
    (((finList (σ'.Arity ψ)).flatMap fun i =>
      (finList (A' → A)).filterMap fun f =>
        @ite _ (¬ isConstFn f ∧ (∀ x : Fin (N σ' A' ψ), F x = f ((eN σ' A' ψ).symm x i)))
          (Classical.propDecidable _) (some (i, f)) none).head?)

/-- Global variable index assigned to free-structure element `F : Z ψ` in the `j`-th atom with
scope `y`. -/
@[expose] noncomputable def gadgetVar (σ' : RelSignature) (A A' : Type)
    [Fintype A] [Nonempty A'] [Fintype A'] [DecidableEq A']
    (j : ℕ) (ψ : σ'.Sym) (y : σ'.Arity ψ → ℕ) (F : Z σ' A A' ψ) : ℕ :=
  @dite _ (∃ a : A, ∀ x : Fin (N σ' A' ψ), F x = a) (Classical.propDecidable _)
    (fun h => 3 * (Fintype.equivFin A h.choose).val)
    (fun _ =>
      match singleCoord σ' A A' ψ F with
      | some (i, f) => sharedVar A A' (y i) f
      | none => 3 * (KPriv σ' A A' * j + (Fintype.equivFin (Z σ' A A' ψ) F).val) + 2)

section GadgetLemmas

variable {σ' : RelSignature} {A A' : Type}
  [Fintype A] [Fintype A'] [Nonempty A'] [DecidableEq A']

/-- A non-constant single-coordinate function `x ↦ f (x_i)` is uniquely recognized by
`singleCoord`. -/
theorem singleCoord_unique (ψ : σ'.Sym) (i : σ'.Arity ψ) (f : A' → A)
    (hnc : ¬ isConstFn f) :
    singleCoord σ' A A' ψ (fun x : Fin (N σ' A' ψ) => f ((eN σ' A' ψ).symm x i)) = some (i, f) := by
  classical
  have hnotc : ¬ (isConstFn (fun a : A' => f a) ∧
      ∀ x : Fin (N σ' A' ψ), f ((eN σ' A' ψ).symm x i) = f (Classical.arbitrary A')) := by
    rintro ⟨hc, _⟩; exact hnc hc
  have heq_f : ∀ i' (f' : A' → A),
      (¬ isConstFn f' ∧
        ∀ x : Fin (N σ' A' ψ), f ((eN σ' A' ψ).symm x i) = f' ((eN σ' A' ψ).symm x i')) →
      i' = i ∧ f' = f := by
    intro i' f' ⟨hnc', hagree⟩
    have hi : i' = i := by
      by_contra hne
      have hex : ∃ a₀ a₁ : A', f a₀ ≠ f a₁ := by
        by_contra hall; push Not at hall
        exact hnc ⟨f (Classical.arbitrary A'), fun a => hall a _⟩
      obtain ⟨a₀, a₁, h01⟩ := hex
      let t₀ : σ'.Arity ψ → A' := fun _ => a₀
      let t₁ : σ'.Arity ψ → A' := Function.update t₀ i a₁
      have h0 := hagree (eN σ' A' ψ t₀)
      have h1 := hagree (eN σ' A' ψ t₁)
      simp only [Equiv.symm_apply_apply, t₁, Function.update_self,
        Function.update_of_ne hne, t₀] at h0 h1
      exact h01 (h0.trans h1.symm)
    subst hi
    refine ⟨rfl, funext fun a => ?_⟩
    have h := hagree (eN σ' A' ψ (fun _ => a))
    simpa using h.symm
  unfold singleCoord
  simp only [Equiv.symm_apply_apply, hnotc, ↓reduceIte]
  set L := (finList (σ'.Arity ψ)).flatMap fun i' =>
    (finList (A' → A)).filterMap fun f' =>
      @ite _ (¬ isConstFn f' ∧
          ∀ x : Fin (N σ' A' ψ), f ((eN σ' A' ψ).symm x i) = f' ((eN σ' A' ψ).symm x i'))
        (Classical.propDecidable _) (some (i', f')) none
  have hmem : (i, f) ∈ L := by
    rw [List.mem_flatMap]
    refine ⟨i, ?_, List.mem_filterMap.mpr ⟨f, ?_, ?_⟩⟩
    · exact List.mem_map.mpr ⟨Fintype.equivFin (σ'.Arity ψ) i, List.mem_finRange _, by simp⟩
    · exact List.mem_map.mpr ⟨Fintype.equivFin (A' → A) f, List.mem_finRange _, by simp⟩
    · simp [hnc]
  have hall_eq : ∀ p ∈ L, p = (i, f) := by
    intro ⟨i', f'⟩ hp
    rw [List.mem_flatMap] at hp
    rcases hp with ⟨i'', _, hp'⟩
    rw [List.mem_filterMap] at hp'
    rcases hp' with ⟨f'', _, hsome⟩
    split_ifs at hsome with hcond
    · simp only [Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨rfl, rfl⟩
      rcases heq_f i'' f'' hcond with ⟨rfl, rfl⟩
      rfl
  cases hL : L with
  | nil => rw [hL] at hmem; simp at hmem
  | cons p rest =>
    have hp := hall_eq p (hL ▸ List.mem_cons_self)
    simp [hp]

/-- Consistency of `gadgetVar` with `sharedVar` on every coordinate minor `x ↦ f (x_i)`. -/
theorem gadgetVar_minor (j : ℕ) (ψ : σ'.Sym) (y : σ'.Arity ψ → ℕ)
    (i : σ'.Arity ψ) (f : A' → A) :
    gadgetVar σ' A A' j ψ y (fun x : Fin (N σ' A' ψ) => f ((eN σ' A' ψ).symm x i)) =
      sharedVar A A' (y i) f := by
  classical
  by_cases hc : isConstFn f
  · obtain ⟨a₀, ha₀⟩ := hc
    have hcF : ∃ a : A, ∀ x : Fin (N σ' A' ψ), f ((eN σ' A' ψ).symm x i) = a :=
      ⟨a₀, fun x => ha₀ _⟩
    unfold gadgetVar sharedVar
    simp only [hcF, ↓reduceDIte, show isConstFn f from ⟨a₀, ha₀⟩]
    have h1 : hcF.choose = a₀ :=
      (hcF.choose_spec (eN σ' A' ψ (fun _ => Classical.arbitrary A'))).symm.trans (ha₀ _)
    have h2 : (⟨a₀, ha₀⟩ : isConstFn f).choose = a₀ :=
      ((⟨a₀, ha₀⟩ : isConstFn f).choose_spec (Classical.arbitrary A')).symm.trans (ha₀ _)
    rw [h1, h2]
  · have hnotcF : ¬ ∃ a : A, ∀ x : Fin (N σ' A' ψ), f ((eN σ' A' ψ).symm x i) = a := by
      rintro ⟨a, ha⟩
      exact hc ⟨a, fun b => by simpa using ha (eN σ' A' ψ (fun _ => b))⟩
    unfold gadgetVar
    simp only [hnotcF, ↓reduceDIte, singleCoord_unique ψ i f hc]

/-- Extracting the single-coordinate identity when `singleCoord` returns `some (i, f)`. -/
theorem singleCoord_some_prop {ψ : σ'.Sym} {F : Z σ' A A' ψ} {i : σ'.Arity ψ} {f : A' → A}
    (hsc : singleCoord σ' A A' ψ F = some (i, f)) :
    ¬ isConstFn f ∧ ∀ x : Fin (N σ' A' ψ), F x = f ((eN σ' A' ψ).symm x i) := by
  classical
  unfold singleCoord at hsc
  by_cases hconst : (isConstFn fun a => F (eN σ' A' ψ fun _ => a)) ∧
      ∀ x : Fin (N σ' A' ψ), F x = F (eN σ' A' ψ fun _ => Classical.arbitrary A')
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hconst)] at hsc
    exact absurd hsc (by simp)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hconst)] at hsc
    have hmem : (i, f) ∈ (finList (σ'.Arity ψ)).flatMap fun i' =>
        (finList (A' → A)).filterMap fun f' =>
          @ite _ (¬ isConstFn f' ∧ ∀ x : Fin (N σ' A' ψ), F x = f' ((eN σ' A' ψ).symm x i'))
            (Classical.propDecidable _) (some (i', f')) none := List.mem_of_head? hsc
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨i', _, hmem'⟩
    rw [List.mem_filterMap] at hmem'
    rcases hmem' with ⟨f', _, hsome⟩
    split_ifs at hsome with hcond
    · simp only [Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨rfl, rfl⟩; exact hcond

end GadgetLemmas

end ValuedReductionAux

end CslibFrontier.Computability.MaxPCSP
