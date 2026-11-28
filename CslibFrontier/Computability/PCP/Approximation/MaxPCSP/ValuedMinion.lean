module


public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Cast.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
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
# Maximum Promise CSPs, Function Minions, and Valued Minions

This module formalizes finite-support real probability distributions (`FinProbDist`), finite
relational signatures and structures (`RelSignature`, `RelStructure`), rational payoff formulas and
Maximum Promise Constraint Satisfaction Problems (`PayoffFormula`, `maxPCSP`), function minions and
valued minions (`FunctionMinion`, `ValuedMinion`, `ValuedMinionHom`), plurimorphism valued minions
`Plu`, and a general dictatorship-test criterion (`valuedMinionHomToGLC_of_dictatorship_test`) for
constructing valued minion homomorphisms into Gap Label Cover.

## Main definitions

* `CslibFrontier.Computability.MaxPCSP.FinProbDist`
* `CslibFrontier.Computability.MaxPCSP.RelSignature`,
  `CslibFrontier.Computability.MaxPCSP.RelStructure`,
  `CslibFrontier.Computability.MaxPCSP.PayoffFormula`,
  `CslibFrontier.Computability.MaxPCSP.maxPCSP`
* `CslibFrontier.Computability.MaxPCSP.FunctionMinion`,
  `CslibFrontier.Computability.MaxPCSP.MinionHom`,
  `CslibFrontier.Computability.MaxPCSP.ValuedMinion`,
  `CslibFrontier.Computability.MaxPCSP.ValuedMinionHom`
* `CslibFrontier.Computability.MaxPCSP.Plu`,
  `CslibFrontier.Computability.MaxPCSP.ValuedMinionHomToGLC`

## Main results

* `CslibFrontier.Computability.MaxPCSP.IsKappaPolymorphism.eval_formula`
* `CslibFrontier.Computability.MaxPCSP.valuedMinionHomToGLC_of_dictatorship_test`
-/

public section

namespace CslibFrontier.Computability.MaxPCSP

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Finitely supported probability distributions -/

/-- A finitely supported real probability distribution on an arbitrary type `α`. -/
structure FinProbDist (α : Type*) where
  /-- Finite superset of the support. -/
  support : Finset α
  /-- Probability mass function. -/
  prob : α → ℝ
  /-- Nonnegativity of all masses. -/
  nonneg : ∀ x, 0 ≤ prob x
  /-- Masses vanish outside `support`. -/
  zero_outside : ∀ x, x ∉ support → prob x = 0
  /-- Total mass equals `1`. -/
  sum_eq_one : ∑ x ∈ support, prob x = 1

namespace FinProbDist

/-- Expectation `E_{x ~ μ}[f x]` of a real-valued function under `μ`. -/
@[expose] def expect {α : Type*} (μ : FinProbDist α) (f : α → ℝ) : ℝ :=
  ∑ x ∈ μ.support, μ.prob x * f x

theorem expect_eq_sum {α : Type*} (μ : FinProbDist α) (f : α → ℝ) :
    μ.expect f = ∑ x ∈ μ.support, μ.prob x * f x :=
  rfl

theorem expect_const {α : Type*} (μ : FinProbDist α) (c : ℝ) :
    μ.expect (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]

theorem expect_add {α : Type*} (μ : FinProbDist α) (f g : α → ℝ) :
    μ.expect (fun x => f x + g x) = μ.expect f + μ.expect g := by
  unfold expect
  simp_rw [mul_add, Finset.sum_add_distrib]

theorem expect_sub {α : Type*} (μ : FinProbDist α) (f g : α → ℝ) :
    μ.expect (fun x => f x - g x) = μ.expect f - μ.expect g := by
  unfold expect
  simp_rw [mul_sub, Finset.sum_sub_distrib]

theorem expect_mul_left {α : Type*} (μ : FinProbDist α) (c : ℝ) (f : α → ℝ) :
    μ.expect (fun x => c * f x) = c * μ.expect f := by
  unfold expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

theorem expect_mono {α : Type*} (μ : FinProbDist α) {f g : α → ℝ}
    (h : ∀ x ∈ μ.support, f x ≤ g x) :
    μ.expect f ≤ μ.expect g :=
  Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx) (μ.nonneg x)

theorem expect_eq_sum_univ {α : Type*} [Fintype α] (μ : FinProbDist α) (f : α → ℝ) :
    μ.expect f = ∑ x : α, μ.prob x * f x := by
  unfold expect
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
  rw [μ.zero_outside x hx, zero_mul]

theorem exists_ge_expect {α : Type*} (μ : FinProbDist α) (f : α → ℝ) :
    ∃ x ∈ μ.support, μ.expect f ≤ f x := by
  by_contra hno
  push Not at hno
  have hpos : ∃ x₀ ∈ μ.support, 0 < μ.prob x₀ := by
    by_contra h0
    push Not at h0
    have hsum0 : ∑ x ∈ μ.support, μ.prob x ≤ 0 := Finset.sum_nonpos fun x hx => h0 x hx
    linarith [μ.sum_eq_one]
  obtain ⟨x₀, hx₀, hp₀⟩ := hpos
  have hlt : ∑ x ∈ μ.support, μ.prob x * f x < ∑ x ∈ μ.support, μ.prob x * μ.expect f :=
    Finset.sum_lt_sum (fun x hx => mul_le_mul_of_nonneg_left (hno x hx).le (μ.nonneg x))
      ⟨x₀, hx₀, mul_lt_mul_of_pos_left (hno x₀ hx₀) hp₀⟩
  rw [← Finset.sum_mul, μ.sum_eq_one, one_mul] at hlt
  exact lt_irrefl _ hlt

/-- Point-mass (Dirac) distribution at `x₀`. -/
def dirac {α : Type*} [DecidableEq α] (x₀ : α) : FinProbDist α where
  support := {x₀}
  prob x := if x = x₀ then 1 else 0
  nonneg x := by split_ifs <;> norm_num
  zero_outside x hx := by simp at hx; simp [hx]
  sum_eq_one := by simp

theorem expect_dirac {α : Type*} [DecidableEq α] (x₀ : α) (f : α → ℝ) :
    (dirac x₀).expect f = f x₀ := by
  simp [expect, dirac]

/-- Pushforward distribution `g_* μ`. -/
noncomputable def map {α β : Type*} (μ : FinProbDist α) (g : α → β) : FinProbDist β := by
  classical
  exact
    { support := μ.support.image g
      prob := fun y => ∑ x ∈ μ.support.filter (fun x => g x = y), μ.prob x
      nonneg := fun _ => Finset.sum_nonneg fun x _ => μ.nonneg x
      zero_outside := fun y hy => by
        refine Finset.sum_eq_zero fun x hx => ?_
        exfalso
        exact hy (Finset.mem_image.mpr
          ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩)
      sum_eq_one := by
        rw [Finset.sum_fiberwise_of_maps_to (g := g) (fun x hx => Finset.mem_image_of_mem g hx),
          μ.sum_eq_one] }

theorem expect_map {α β : Type*} (μ : FinProbDist α) (g : α → β) (f : β → ℝ) :
    (μ.map g).expect f = μ.expect (f ∘ g) := by
  classical
  unfold expect map
  dsimp only
  simp_rw [Finset.sum_mul]
  have hcongr : ∀ y ∈ μ.support.image g,
      ∑ x ∈ μ.support.filter (fun x => g x = y), μ.prob x * f y =
      ∑ x ∈ μ.support.filter (fun x => g x = y), μ.prob x * f (g x) := fun y _ =>
    Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl hcongr,
    Finset.sum_fiberwise_of_maps_to (g := g) (fun x hx => Finset.mem_image_of_mem g hx)]
  rfl

/-- Independent product distribution `μ × ν` on `α × β`. -/
def prod {α β : Type*} (μ : FinProbDist α) (ν : FinProbDist β) : FinProbDist (α × β) where
  support := μ.support ×ˢ ν.support
  prob p := μ.prob p.1 * ν.prob p.2
  nonneg p := mul_nonneg (μ.nonneg p.1) (ν.nonneg p.2)
  zero_outside p hp := by
    rw [Finset.mem_product, not_and_or] at hp
    rcases hp with h1 | h2
    · rw [μ.zero_outside p.1 h1, zero_mul]
    · rw [ν.zero_outside p.2 h2, mul_zero]
  sum_eq_one := by
    rw [Finset.sum_product]
    simp_rw [← Finset.mul_sum, ν.sum_eq_one, mul_one, μ.sum_eq_one]

theorem expect_prod {α β : Type*} (μ : FinProbDist α) (ν : FinProbDist β) (f : α × β → ℝ) :
    (μ.prod ν).expect f = μ.expect fun a => ν.expect fun b => f (a, b) := by
  unfold expect prod
  dsimp only
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

/-- Independent finite product distribution `∏_{i : ι} μ i` on `ι → β` for finite `ι, β`. -/
def pi {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] (μ : ι → FinProbDist β) :
    FinProbDist (ι → β) where
  support := Finset.univ
  prob f := ∏ i : ι, (μ i).prob (f i)
  nonneg f := Finset.prod_nonneg fun i _ => (μ i).nonneg (f i)
  zero_outside _ h := (h (Finset.mem_univ _)).elim
  sum_eq_one := by
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun i _ => ?_
    have h := (μ i).expect_eq_sum_univ (fun _ => 1)
    simpa [expect_const] using h.symm

/-- Marginal expectation of a single coordinate under an independent product distribution `pi μ`. -/
theorem expect_pi_eval {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    (μ : ι → FinProbDist β) (i₀ : ι) (g : β → ℝ) :
    (pi μ).expect (fun f => g (f i₀)) = (μ i₀).expect g := by
  unfold expect pi
  dsimp only
  have hrew : ∀ f : ι → β, (∏ i : ι, (μ i).prob (f i)) * g (f i₀) =
      ∏ i : ι, (if i = i₀ then (μ i).prob (f i) * g (f i) else (μ i).prob (f i)) := by
    intro f
    rw [← Finset.mul_prod_erase Finset.univ (fun i => (μ i).prob (f i)) (Finset.mem_univ i₀)]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i => if i = i₀ then (μ i).prob (f i) * g (f i) else (μ i).prob (f i))
      (Finset.mem_univ i₀)]
    simp only [↓reduceIte]
    have heq : ∏ i ∈ Finset.univ.erase i₀,
        (if i = i₀ then (μ i).prob (f i) * g (f i) else (μ i).prob (f i)) =
        ∏ i ∈ Finset.univ.erase i₀, (μ i).prob (f i) :=
      Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
    rw [heq]; ring
  simp_rw [hrew]
  rw [← Fintype.prod_sum (fun i b => if i = i₀ then (μ i).prob b * g b else (μ i).prob b)]
  rw [Finset.prod_eq_single i₀]
  · simp only [↓reduceIte]; exact ((μ i₀).expect_eq_sum_univ g).symm
  · intro i _ hi
    simp only [hi, ↓reduceIte]
    have h := (μ i).expect_eq_sum_univ (fun _ => 1)
    simpa [expect_const] using h.symm
  · intro h; exact (h (Finset.mem_univ _)).elim

end FinProbDist

/-! ### Relational signatures, structures, payoff formulas, and Max-PCSPs -/

/-- A finite relational signature `σ`: a finite set of relation
symbols, each equipped with a finite arity type. -/
structure RelSignature where
  /-- Type of relation symbols. -/
  Sym : Type
  /-- Finiteness of `Sym`. -/
  [fintypeSym : Fintype Sym]
  /-- Decidable equality on `Sym`. -/
  [decEqSym : DecidableEq Sym]
  /-- Arity type `ar(φ)` of each relation symbol `φ`. -/
  Arity : Sym → Type
  /-- Finiteness of each arity type. -/
  [fintypeArity : ∀ φ : Sym, Fintype (Arity φ)]
  /-- Decidable equality on each arity type. -/
  [decEqArity : ∀ φ : Sym, DecidableEq (Arity φ)]

instance RelSignature.instFintypeSym (σ : RelSignature) : Fintype σ.Sym :=
  σ.fintypeSym

instance RelSignature.instDecEqSym (σ : RelSignature) : DecidableEq σ.Sym :=
  σ.decEqSym

instance RelSignature.instFintypeArity (σ : RelSignature) (φ : σ.Sym) : Fintype (σ.Arity φ) :=
  σ.fintypeArity φ

instance RelSignature.instDecEqArity (σ : RelSignature) (φ : σ.Sym) : DecidableEq (σ.Arity φ) :=
  σ.decEqArity φ

/-- A relational `σ`-structure `𝒜` on a universe `A`. -/
structure RelStructure (σ : RelSignature) (A : Type) where
  /-- Interpretation `φ^𝒜 ⊆ A^{ar(φ)}` of each relation symbol `φ ∈ σ`. -/
  rel : ∀ φ : σ.Sym, Set (σ.Arity φ → A)

/-- A single weighted relational atom `w · φ(x)` over a variable set `V`. -/
structure PayoffAtom (σ : RelSignature) (V : Type) where
  /-- Rational weight. -/
  weight : ℚ
  /-- Relation symbol. -/
  sym : σ.Sym
  /-- Variable scope `ar(sym) → V`. -/
  scope : σ.Arity sym → V

/-- A payoff `σ`-formula `Φ = ∑ w_i φ_i(x_i)` over a variable set `V`. -/
@[ext]
structure PayoffFormula (σ : RelSignature) (V : Type) where
  /-- Weighted atoms of the formula. -/
  atoms : List (PayoffAtom σ V)

namespace PayoffFormula

/-- Total weight of a payoff formula. -/
@[expose] def totalWeight {σ : RelSignature} {V : Type} (Φ : PayoffFormula σ V) : ℚ :=
  (Φ.atoms.map PayoffAtom.weight).sum

theorem totalWeight_eq_sum {σ : RelSignature} {V : Type} (Φ : PayoffFormula σ V) :
    Φ.totalWeight = (Φ.atoms.map PayoffAtom.weight).sum :=
  rfl

/-- Normalization condition: nonnegative rational weights summing to `1`. -/
@[expose] def IsNormalized {σ : RelSignature} {V : Type} (Φ : PayoffFormula σ V) : Prop :=
  (∀ a ∈ Φ.atoms, 0 ≤ a.weight) ∧ Φ.totalWeight = 1

theorem isNormalized_iff {σ : RelSignature} {V : Type} (Φ : PayoffFormula σ V) :
    Φ.IsNormalized ↔ (∀ a ∈ Φ.atoms, 0 ≤ a.weight) ∧ Φ.totalWeight = 1 :=
  Iff.rfl

/-- Interpretation `Φ^𝒜(h) = ∑_i w_i ⟦h ∘ x_i ∈ φ_i^𝒜⟧` of `Φ` in `𝒜` under `h : V → A`. -/
@[expose] noncomputable def eval {σ : RelSignature} {A V : Type}
    (𝒜 : RelStructure σ A) (Φ : PayoffFormula σ V) (h : V → A) : ℚ :=
  let _ := Classical.decPred fun (a : PayoffAtom σ V) => (h ∘ a.scope) ∈ 𝒜.rel a.sym
  (Φ.atoms.map fun a => if (h ∘ a.scope) ∈ 𝒜.rel a.sym then a.weight else 0).sum

theorem eval_eq_sum {σ : RelSignature} {A V : Type}
    (𝒜 : RelStructure σ A) (Φ : PayoffFormula σ V) (h : V → A)
    [DecidablePred fun a : PayoffAtom σ V => (h ∘ a.scope) ∈ 𝒜.rel a.sym] :
    Φ.eval 𝒜 h =
      (Φ.atoms.map fun a => if (h ∘ a.scope) ∈ 𝒜.rel a.sym then a.weight else 0).sum := by
  unfold eval
  dsimp only
  congr 1
  refine List.map_congr_left fun a _ => by by_cases ha : (h ∘ a.scope) ∈ 𝒜.rel a.sym <;> simp [ha]

end PayoffFormula

/-- A quadruple `(𝒜, ℬ, c, s)` is a **Max-PCSP template**
if every normalized payoff `σ`-formula that is `c`-satisfiable in `𝒜` is `s`-satisfiable in `ℬ`. -/
@[expose] def IsMaxPCSPTemplate {σ : RelSignature} {A B : Type}
    (𝒜 : RelStructure σ A) (ℬ : RelStructure σ B) (c s : ℚ) : Prop :=
  ∀ Φ : PayoffFormula σ ℕ, Φ.IsNormalized →
    (∃ h : ℕ → A, c ≤ Φ.eval 𝒜 h) → ∃ h : ℕ → B, s ≤ Φ.eval ℬ h

/-- The **Maximum Promise Constraint Satisfaction Problem** `MaxPCSP(𝒜, ℬ, c, s)`. -/
@[expose] def maxPCSP {σ : RelSignature} {A B : Type}
    (𝒜 : RelStructure σ A) (ℬ : RelStructure σ B) (c s : ℚ)
    (hT : IsMaxPCSPTemplate 𝒜 ℬ c s) : PromiseProblem (PayoffFormula σ ℕ) where
  yes := {Φ | Φ.IsNormalized ∧ ∃ h : ℕ → A, c ≤ Φ.eval 𝒜 h}
  no := {Φ | Φ.IsNormalized ∧ ∀ h : ℕ → B, Φ.eval ℬ h < s}
  disjoint := Set.disjoint_left.2 fun Φ ⟨hnorm, hyes⟩ ⟨_, hno⟩ => by
    obtain ⟨h, hh⟩ := hT Φ hnorm hyes
    exact (hno h).not_ge hh

/-- Canonical list of elements of a `Fintype`. -/
@[expose] noncomputable def finList (α : Type*) [Fintype α] : List α :=
  (List.finRange (Fintype.card α)).map (Fintype.equivFin α).symm

theorem finList_eq_map_finRange (α : Type*) [Fintype α] :
    finList α = (List.finRange (Fintype.card α)).map (Fintype.equivFin α).symm :=
  rfl

theorem sum_map_finList_eq {α R : Type*} [Fintype α] [AddCommMonoid R] (f : α → R) :
    ((finList α).map f).sum = ∑ x : α, f x := by
  classical
  unfold finList
  rw [List.map_map, ← List.sum_toFinset _ (List.nodup_finRange _)]
  have hfin : (List.finRange (Fintype.card α)).toFinset = Finset.univ := by
    ext i; simp
  rw [hfin]
  exact Fintype.sum_equiv (Fintype.equivFin α).symm _ _ fun _ => rfl

/-- Binary encoding of a `PayoffAtom σ ℕ` as `(weight, sym, scope_list)`. -/
@[expose] noncomputable def encPayoffAtom (σ : RelSignature) : PayoffAtom σ ℕ ↪ List Bool :=
  let eTuple := encPair encRat (encPair (encFinite σ.Sym) (encList encNat))
  ⟨fun a => eTuple (a.weight, a.sym, (finList (σ.Arity a.sym)).map a.scope), fun a₁ a₂ h => by
    have h' := eTuple.injective h
    have hw : a₁.weight = a₂.weight := congrArg Prod.fst h'
    have hsym : a₁.sym = a₂.sym := congrArg (fun p => p.2.1) h'
    have hsc : (finList (σ.Arity a₁.sym)).map a₁.scope = (finList (σ.Arity a₂.sym)).map a₂.scope :=
      congrArg (fun p => p.2.2) h'
    rcases a₁ with ⟨w₁, s₁, sc₁⟩
    rcases a₂ with ⟨w₂, s₂, sc₂⟩
    dsimp only at hw hsym hsc
    subst hw; subst hsym
    congr 1
    funext i
    let idx := (Fintype.equivFin (σ.Arity s₁) i)
    have hlen : idx.val < ((finList (σ.Arity s₁)).map sc₁).length := by simp [finList]
    have hget : ((finList (σ.Arity s₁)).map sc₁)[idx.val]'hlen =
        ((finList (σ.Arity s₁)).map sc₂)[idx.val]'(hsc ▸ hlen) := by
      congr 1
    simpa [finList, idx] using hget⟩

/-- Binary encoding of a `PayoffFormula σ ℕ`. -/
@[expose] noncomputable def encPayoffFormula (σ : RelSignature) : PayoffFormula σ ℕ ↪ List Bool :=
  ⟨fun Φ => encList (encPayoffAtom σ) Φ.atoms, fun _ _ h =>
    PayoffFormula.ext ((encList (encPayoffAtom σ)).injective h)⟩

/-! ### Function minions, valued minions, polymorphisms, and plurimorphisms -/

/-- Minor `f^{(π)}(x) = f(x ∘ π)` of a multivariate operation `f : (N → A) → B`
along `π : N → M`. -/
@[expose] def minor {A B N M : Type*} (f : (N → A) → B) (π : N → M) : (M → A) → B :=
  fun x => f (x ∘ π)

theorem minor_apply {A B N M : Type*} (f : (N → A) → B) (π : N → M) (x : M → A) :
    minor f π x = f (x ∘ π) :=
  rfl

theorem minor_minor {A B N M K : Type*} (f : (N → A) → B) (π₁ : N → M) (π₂ : M → K) :
    minor (minor f π₁) π₂ = minor f (π₂ ∘ π₁) :=
  rfl

/-- A **function minion** `ℳ` on `(A, B)`, indexed by finite
arities `Fin n` (`n : ℕ`). -/
structure FunctionMinion (A B : Type) where
  /-- Set of `n`-ary operations in the minion. -/
  carrier : ∀ n : ℕ, Set ((Fin n → A) → B)
  /-- Nonemptiness of the minion. -/
  nonempty : ∃ n : ℕ, (carrier n).Nonempty
  /-- Closure under taking minors. -/
  closed_minor : ∀ {n m : ℕ} {f : (Fin n → A) → B},
    f ∈ carrier n → ∀ π : Fin n → Fin m, minor f π ∈ carrier m

/-- The full function minion `𝒪(A, B)` of all multivariate operations `(Fin n → A) → B`. -/
@[expose] def fullMinion (A B : Type) [Nonempty B] : FunctionMinion A B where
  carrier _ := Set.univ
  nonempty := ⟨0, ⟨fun _ => Classical.arbitrary B, trivial⟩⟩
  closed_minor _ _ := trivial

/-- A **minion homomorphism** `ξ : ℳ → ℳ'`. -/
structure MinionHom {A B A' B' : Type} (ℳ : FunctionMinion A B) (ℳ' : FunctionMinion A' B') where
  /-- Map on `n`-ary operations for each `n : ℕ`. -/
  toFun : ∀ (n : ℕ), ℳ.carrier n → ℳ'.carrier n
  /-- Preservation of minors: `ξ(f^{(π)}) = (ξ f)^{(π)}`. -/
  map_minor : ∀ {n m : ℕ} (f : ℳ.carrier n) (π : Fin n → Fin m),
    (toFun m ⟨minor f.1 π, ℳ.closed_minor f.2 π⟩).1 = minor (toFun n f).1 π

/-- An `n`-ary **weighting** `Ω = (Ω^In, Ω^Out)` of a function minion `ℳ`. -/
structure Weighting {A B : Type} (ℳ : FunctionMinion A B) (n : ℕ) where
  /-- Input coordinate distribution `Ω^In ∈ Δ(Fin n)`. -/
  inDist : FinProbDist (Fin n)
  /-- Output operation distribution `Ω^Out ∈ Δ(ℳ^{(n)})`. -/
  outDist : FinProbDist (ℳ.carrier n)

/-- A **valued minion** over a function minion `ℳ`: a collection
of finite families `(Ω_j)_{j : Fin k}` of weightings of `ℳ`. -/
structure ValuedMinion {A B : Type} (ℳ : FunctionMinion A B) where
  /-- Predicate selecting valid finite families of weightings of arities `ns : Fin k → ℕ`. -/
  mem : ∀ {k : ℕ} (ns : Fin k → ℕ), Set (∀ j : Fin k, Weighting ℳ (ns j))

/-- Pushforward of a weighting `Ω` along a probability distribution `Ξ` of minion homomorphisms:
sample `ξ ~ Ξ`, `f ~ Ω^Out`, and output `ξ f`. -/
@[expose] noncomputable def pushWeighting {A B A' B' : Type}
    {ℳ : FunctionMinion A B} {ℳ' : FunctionMinion A' B'}
    (Ξ : FinProbDist (MinionHom ℳ ℳ')) {n : ℕ} (Ω : Weighting ℳ n) : Weighting ℳ' n where
  inDist := Ω.inDist
  outDist := (Ξ.prod Ω.outDist).map fun p => p.1.toFun n p.2

theorem pushWeighting_inDist {A B A' B' : Type}
    {ℳ : FunctionMinion A B} {ℳ' : FunctionMinion A' B'}
    (Ξ : FinProbDist (MinionHom ℳ ℳ')) {n : ℕ} (Ω : Weighting ℳ n) :
    (pushWeighting Ξ Ω).inDist = Ω.inDist :=
  rfl

theorem pushWeighting_outDist {A B A' B' : Type}
    {ℳ : FunctionMinion A B} {ℳ' : FunctionMinion A' B'}
    (Ξ : FinProbDist (MinionHom ℳ ℳ')) {n : ℕ} (Ω : Weighting ℳ n) :
    (pushWeighting Ξ Ω).outDist = (Ξ.prod Ω.outDist).map fun p => p.1.toFun n p.2 :=
  rfl

/-- A **valued minion homomorphism** `𝒱 → 𝒱'`: a probability
distribution `Ξ` over `MinionHom ℳ ℳ'` pushing every valid family in `𝒱` into `𝒱'`. -/
structure ValuedMinionHom {A B A' B' : Type}
    {ℳ : FunctionMinion A B} {ℳ' : FunctionMinion A' B'}
    (𝒱 : ValuedMinion ℳ) (𝒱' : ValuedMinion ℳ') where
  /-- Distribution over minion homomorphisms. -/
  dist : FinProbDist (MinionHom ℳ ℳ')
  /-- Preservation of valid finite families of weightings. -/
  maps_mem : ∀ {k : ℕ} {ns : Fin k → ℕ} {Ωs : ∀ j : Fin k, Weighting ℳ (ns j)},
    Ωs ∈ 𝒱.mem ns → (fun j => pushWeighting dist (Ωs j)) ∈ 𝒱'.mem ns

/-- An `n`-ary weighting `Ω` of `𝒪(A, B)` is a **`κ`-polymorphism** of `(𝒜, ℬ, c, s)` if for
every `φ ∈ σ` and every matrix `M : ar(φ) → Fin n → A`:
`E_{f ~ Ω^Out}[⟦f(M) ∈ φ^ℬ⟧] - s ≥ κ (E_{i ~ Ω^In}[⟦M_i ∈ φ^𝒜⟧] - c)`. -/
@[expose] def IsKappaPolymorphism {σ : RelSignature} {A B : Type} [Nonempty B]
    (𝒜 : RelStructure σ A) (ℬ : RelStructure σ B) (c s : ℚ) (κ : ℚ)
    {n : ℕ} (Ω : Weighting (fullMinion A B) n) : Prop :=
  0 ≤ κ ∧ ∀ (φ : σ.Sym) (M : σ.Arity φ → Fin n → A),
    let _ := Classical.decPred (· ∈ ℬ.rel φ)
    let _ := Classical.decPred (· ∈ 𝒜.rel φ)
    (Ω.outDist.expect fun f => if (fun r => f.1 (M r)) ∈ ℬ.rel φ then (1 : ℝ) else 0) - (s : ℝ) ≥
      (κ : ℝ) *
        ((Ω.inDist.expect fun i => if (fun r => M r i) ∈ 𝒜.rel φ then (1 : ℝ) else 0) - (c : ℝ))

/-- The **valued minion of plurimorphisms** `Plu(𝒜, ℬ, c, s)`:
a finite family `(Ω_j)_{j : Fin k}` belongs to `Plu` iff there exists a shared `κ ∈ ℚ_{≥ 0}` such
that every `Ω_j` is a `κ`-polymorphism. -/
@[expose] def Plu {σ : RelSignature} {A B : Type} [Nonempty B]
    (𝒜 : RelStructure σ A) (ℬ : RelStructure σ B) (c s : ℚ) :
    ValuedMinion (fullMinion A B) where
  mem _ := {Ωs | ∃ κ : ℚ, ∀ j, IsKappaPolymorphism 𝒜 ℬ c s κ (Ωs j)}

/-! ### 2-sorted valued minion of plurimorphisms for Gap Label Cover `GLC_{D,E}(1, α)` -/

/-- The 2-sorted function minion `𝒪(D, D) × 𝒪(E, E)` for Gap Label Cover on finite label sets
`D, E`. -/
structure TwoSortedMinionHom {A B : Type} (ℳ : FunctionMinion A B) (D E : Type) where
  /-- Left-sort component `ℳ^{(n)} → 𝒪(D, D)^{(n)}`. -/
  toLeft : ∀ n : ℕ, ℳ.carrier n → (Fin n → D) → D
  /-- Right-sort component `ℳ^{(n)} → 𝒪(E, E)^{(n)}`. -/
  toRight : ∀ n : ℕ, ℳ.carrier n → (Fin n → E) → E
  /-- Left minor preservation. -/
  map_minor_left : ∀ {n m : ℕ} (f : ℳ.carrier n) (π : Fin n → Fin m),
    toLeft m ⟨minor f.1 π, ℳ.closed_minor f.2 π⟩ = minor (toLeft n f) π
  /-- Right minor preservation. -/
  map_minor_right : ∀ {n m : ℕ} (f : ℳ.carrier n) (π : Fin n → Fin m),
    toRight m ⟨minor f.1 π, ℳ.closed_minor f.2 π⟩ = minor (toRight n f) π

/-- An `n`-ary weighting of the 2-sorted Gap Label Cover minion `𝒪(D, D) × 𝒪(E, E)`. -/
structure GLCWeighting (D E : Type) (n : ℕ) where
  /-- Input distribution on `Fin n`. -/
  inDist : FinProbDist (Fin n)
  /-- Output distribution on `((Fin n → D) → D) × ((Fin n → E) → E)`. -/
  outDist : FinProbDist (((Fin n → D) → D) × ((Fin n → E) → E))

/-- Pushforward of a weighting along a distribution of 2-sorted minion homomorphisms. -/
noncomputable def pushGLCWeighting {A B D E : Type} {ℳ : FunctionMinion A B}
    (Ξ : FinProbDist (TwoSortedMinionHom ℳ D E)) {n : ℕ} (Ω : Weighting ℳ n) :
    GLCWeighting D E n where
  inDist := Ω.inDist
  outDist := (Ξ.prod Ω.outDist).map fun p => (p.1.toLeft n p.2, p.1.toRight n p.2)

/-- A 2-sorted `κ'`-polymorphism of `GLC_{D,E}(1, α)`. -/
def IsGLCKappaPolymorphism {D E : Type} [DecidableEq E] (α : ℝ) (κ' : ℚ)
    {n : ℕ} (Ω : GLCWeighting D E n) : Prop :=
  0 ≤ κ' ∧ ∀ (π : D → E) (d : Fin n → D) (e : Fin n → E),
    (Ω.outDist.expect fun p => if π (p.1 d) = p.2 e then (1 : ℝ) else 0) - α ≥
      (κ' : ℝ) * ((Ω.inDist.expect fun i => if π (d i) = e i then (1 : ℝ) else 0) - 1)

/-- A **valued minion homomorphism** from `Plu(𝒜, ℬ, c, s)` into `Plu(GLC_{D,E}(1, α))`. -/
structure ValuedMinionHomToGLC {σ : RelSignature} {A B D E : Type} [Nonempty B] [DecidableEq E]
    (𝒜 : RelStructure σ A) (ℬ : RelStructure σ B) (c s : ℚ) (α : ℝ) where
  /-- Probability distribution over 2-sorted minion homomorphisms `𝒪(A, B) → 𝒪(D, D) × 𝒪(E, E)`. -/
  dist : FinProbDist (TwoSortedMinionHom (fullMinion A B) D E)
  /-- Maps every finite plurimorphism family of `(𝒜, ℬ, c, s)` into `Plu(GLC_{D,E}(1, α))`. -/
  maps_plu : ∀ {k : ℕ} {ns : Fin k → ℕ} {Ωs : ∀ j : Fin k, Weighting (fullMinion A B) (ns j)},
    Ωs ∈ (Plu 𝒜 ℬ c s).mem ns →
    ∃ κ' : ℚ, ∀ j : Fin k, IsGLCKappaPolymorphism α κ' (pushGLCWeighting dist (Ωs j))

/-! ### Dictatorship-test criterion for valued minion homomorphisms to `GLC_{D,E}(1, α)` -/

/-- Linearity of `IsKappaPolymorphism` over a normalized payoff formula `Φ` on variables `V`
evaluated on column maps `h : V → Fin n → A`. -/
theorem IsKappaPolymorphism.eval_formula {σ : RelSignature} {A B V : Type} [Nonempty B]
    {𝒜 : RelStructure σ A} {ℬ : RelStructure σ B} {c s κ : ℚ} {n : ℕ}
    {Ω : Weighting (fullMinion A B) n} (hΩ : IsKappaPolymorphism 𝒜 ℬ c s κ Ω)
    {Φ : PayoffFormula σ V} (hnorm : Φ.IsNormalized) (h : V → Fin n → A) :
    (Ω.outDist.expect fun f => (Φ.eval ℬ (fun v => f.1 (h v)) : ℝ)) - (s : ℝ) ≥
      (κ : ℝ) * ((Ω.inDist.expect fun i => (Φ.eval 𝒜 (fun v => h v i) : ℝ)) - (c : ℝ)) := by
  classical
  have haux : ∀ (l : List (PayoffAtom σ V)), (∀ a ∈ l, 0 ≤ a.weight) →
      (Ω.outDist.expect fun f =>
        (((l.map fun a => if (fun r => f.1 (h (a.scope r))) ∈ ℬ.rel a.sym
            then a.weight else 0).sum : ℚ) : ℝ)) -
        (((l.map PayoffAtom.weight).sum : ℚ) : ℝ) * (s : ℝ) ≥
      (κ : ℝ) * ((Ω.inDist.expect fun i =>
        (((l.map fun a => if (fun r => h (a.scope r) i) ∈ 𝒜.rel a.sym
            then a.weight else 0).sum : ℚ) : ℝ)) -
        (((l.map PayoffAtom.weight).sum : ℚ) : ℝ) * (c : ℝ)) := by
    intro l
    induction l with
    | nil => intro _; simp [FinProbDist.expect]
    | cons a as ih =>
      intro hl
      have ha_nn : (0 : ℝ) ≤ (a.weight : ℝ) := by exact_mod_cast hl a List.mem_cons_self
      have htail := ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
      simp only [List.map_cons, List.sum_cons, Rat.cast_add, FinProbDist.expect_add, add_mul]
      have hpoly := hΩ.2 a.sym (fun r => h (a.scope r))
      have hheadB : (Ω.outDist.expect fun f =>
            ((if (fun r => f.1 (h (a.scope r))) ∈ ℬ.rel a.sym then a.weight else 0 : ℚ) : ℝ)) =
          (a.weight : ℝ) * (Ω.outDist.expect fun f =>
            if (fun r => f.1 (h (a.scope r))) ∈ ℬ.rel a.sym then (1 : ℝ) else 0) := by
        rw [← FinProbDist.expect_mul_left]
        congr 1; funext f; split_ifs <;> simp
      have hheadA : (Ω.inDist.expect fun i =>
            ((if (fun r => h (a.scope r) i) ∈ 𝒜.rel a.sym then a.weight else 0 : ℚ) : ℝ)) =
          (a.weight : ℝ) * (Ω.inDist.expect fun i =>
            if (fun r => h (a.scope r) i) ∈ 𝒜.rel a.sym then (1 : ℝ) else 0) := by
        rw [← FinProbDist.expect_mul_left]
        congr 1; funext i; split_ifs <;> simp
      rw [hheadB, hheadA]
      have hmul := mul_le_mul_of_nonneg_left hpoly ha_nn
      linarith
  have hfinal := haux Φ.atoms hnorm.1
  have htot : ((Φ.atoms.map PayoffAtom.weight).sum : ℚ) = 1 := hnorm.2
  rw [htot, Rat.cast_one, one_mul, one_mul] at hfinal
  simpa [PayoffFormula.eval, Function.comp_def] using hfinal

/-- **`valuedMinionHomToGLC_of_dictatorship_test`**:
given decoding distributions `Λ_D : ((D → A) → B) → Δ D`, `Λ_E : ((E → A) → B) → Δ E` and
normalized payoff formulas `Φ_π` over `(D → A) ⊕ (E → A)` satisfying completeness `(1)` and
polymorphism soundness `(2)`, there exists a valued minion homomorphism
`Plu(𝒜, ℬ, c, s) → Plu(GLC_{D,E}(1, α))`. -/
theorem valuedMinionHomToGLC_of_dictatorship_test {σ : RelSignature} {A B D E : Type}
    [Finite A] [Finite B] [Nonempty B] [Finite D] [Finite E] [DecidableEq E]
    (𝒜 : RelStructure σ A) (ℬ : RelStructure σ B) (c s : ℚ) (α : ℝ)
    (Λ_D : ((D → A) → B) → FinProbDist D)
    (Λ_E : ((E → A) → B) → FinProbDist E)
    (Φ : (D → E) → PayoffFormula σ ((D → A) ⊕ (E → A)))
    (hnorm : ∀ π : D → E, (Φ π).IsNormalized)
    (hcomp : ∀ (π : D → E) (d₀ : D),
      c ≤ (Φ π).eval 𝒜 (Sum.elim (fun x : D → A => x d₀) (fun y : E → A => y (π d₀))))
    (hsound : ∀ (π : D → E) (n : ℕ) (d : Fin n → D) (e : Fin n → E)
      (Ω : Weighting (fullMinion A B) n) (κ : ℚ),
      IsKappaPolymorphism 𝒜 ℬ c s κ Ω →
      (s : ℝ) ≤ (Ω.outDist.expect fun f =>
        ((Φ π).eval ℬ (Sum.elim (minor f.1 d) (minor f.1 e)) : ℝ)) →
      α ≤ Ω.outDist.expect fun f =>
        (Λ_D (minor f.1 d)).expect fun d' =>
          (Λ_E (minor f.1 e)).expect fun e' => if π d' = e' then (1 : ℝ) else 0) :
    Nonempty (ValuedMinionHomToGLC (D := D) (E := E) 𝒜 ℬ c s α) := by
  classical
  have _ : Fintype A := Fintype.ofFinite A
  have _ : Fintype B := Fintype.ofFinite B
  have _ : Fintype D := Fintype.ofFinite D
  have _ : Fintype E := Fintype.ofFinite E
  -- Build the minion homomorphism `ξ_{λ_D, λ_E}` for any `(λ_D, λ_E)`.
  let mkHom : ((((D → A) → B) → D) × (((E → A) → B) → E)) →
      TwoSortedMinionHom (fullMinion A B) D E := fun p =>
    { toLeft := fun _ f d => p.1 (minor f.1 d)
      toRight := fun _ f e => p.2 (minor f.1 e)
      map_minor_left := fun _ _ => rfl
      map_minor_right := fun _ _ => rfl }
  -- Independent product distribution over `(λ_D, λ_E)`.
  let Ξraw : FinProbDist ((((D → A) → B) → D) × (((E → A) → B) → E)) :=
    (FinProbDist.pi Λ_D).prod (FinProbDist.pi Λ_E)
  let Ξ : FinProbDist (TwoSortedMinionHom (fullMinion A B) D E) := Ξraw.map mkHom
  refine ⟨⟨Ξ, ?_⟩⟩
  intro k ns Ωs ⟨κ, hκ⟩
  -- Pick `m_min > 0` below all positive input probabilities `Ω_j.inDist.prob i`.
  let posPairs : Finset (Σ j : Fin k, Fin (ns j)) :=
    Finset.univ.filter fun p => 0 < (Ωs p.1).inDist.prob p.2
  -- Pick a rational `κ' ≥ 0` large enough to cover every non-1-satisfying `(j, π, d, e)`.
  have hex_κ' : ∃ κ' : ℚ, 0 ≤ κ' ∧
      ∀ (j : Fin k) (i : Fin (ns j)), 0 < (Ωs j).inDist.prob i →
        α ≤ (κ' : ℝ) * (Ωs j).inDist.prob i := by
    by_cases hne : posPairs.Nonempty
    · let m_min : ℝ := posPairs.inf' hne fun p => (Ωs p.1).inDist.prob p.2
      have hm_pos : 0 < m_min := by
        rw [Finset.lt_inf'_iff]
        intro p hp; exact (Finset.mem_filter.mp hp).2
      obtain ⟨κ', hκ'⟩ := exists_nat_gt (max 0 (α / m_min))
      refine ⟨(κ' : ℚ), Nat.cast_nonneg _, fun j i hi => ?_⟩
      have hm_le : m_min ≤ (Ωs j).inDist.prob i :=
        Finset.inf'_le (f := fun p : Σ j : Fin k, Fin (ns j) => (Ωs p.1).inDist.prob p.2)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ ⟨j, i⟩, hi⟩)
      have h1 : α / m_min ≤ (κ' : ℝ) := (le_max_right _ _).trans hκ'.le
      have h2 : α ≤ (κ' : ℝ) * m_min := (div_le_iff₀ hm_pos).mp h1
      have h3 : (κ' : ℝ) * m_min ≤ (κ' : ℝ) * (Ωs j).inDist.prob i :=
        mul_le_mul_of_nonneg_left hm_le (Nat.cast_nonneg _)
      simpa using h2.trans h3
    · refine ⟨0, le_rfl, fun j i hi => ?_⟩
      exact (hne ⟨⟨j, i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩).elim
  obtain ⟨κ', hκ'0, hκ'_bound⟩ := hex_κ'
  refine ⟨κ', fun j => ⟨hκ'0, fun π d e => ?_⟩⟩
  -- Evaluate the pushed-forward LHS using independence of `Λ_D` and `Λ_E` under `Ξ`.
  have hlhs_eq :
      ((pushGLCWeighting Ξ (Ωs j)).outDist.expect
        fun p => if π (p.1 d) = p.2 e then (1 : ℝ) else 0) =
      (Ωs j).outDist.expect fun f =>
        (Λ_D (minor f.1 d)).expect fun d' =>
          (Λ_E (minor f.1 e)).expect fun e' => if π d' = e' then (1 : ℝ) else 0 := by
    unfold pushGLCWeighting
    rw [FinProbDist.expect_map, FinProbDist.expect_prod]
    simp only [Ξ, FinProbDist.expect_map, Function.comp_def, mkHom, Ξraw]
    rw [FinProbDist.expect_prod]
    -- Swap outer `(lD, lE)` expectation with inner `f ~ (Ωs j).outDist` expectation.
    have hswap :
        ((FinProbDist.pi Λ_D).expect fun lD =>
          (FinProbDist.pi Λ_E).expect fun lE =>
            (Ωs j).outDist.expect fun f =>
              if π (lD (minor f.1 d)) = lE (minor f.1 e) then (1 : ℝ) else 0) =
        (Ωs j).outDist.expect fun f =>
          (FinProbDist.pi Λ_D).expect fun lD =>
            (FinProbDist.pi Λ_E).expect fun lE =>
              if π (lD (minor f.1 d)) = lE (minor f.1 e) then (1 : ℝ) else 0 := by
      unfold FinProbDist.expect
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext lE; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun lD _ => ?_
      refine Finset.sum_congr rfl fun lE _ => by ring
    rw [hswap]
    congr 1; funext f
    have hinner : ∀ lD : ((D → A) → B) → D,
        ((FinProbDist.pi Λ_E).expect fun lE =>
          if π (lD (minor f.1 d)) = lE (minor f.1 e) then (1 : ℝ) else 0) =
        (Λ_E (minor f.1 e)).expect fun e' =>
          if π (lD (minor f.1 d)) = e' then (1 : ℝ) else 0 := fun lD =>
      FinProbDist.expect_pi_eval Λ_E (minor f.1 e)
        (fun e' => if π (lD (minor f.1 d)) = e' then 1 else 0)
    simp_rw [hinner]
    exact FinProbDist.expect_pi_eval Λ_D (minor f.1 d)
      (fun d' => (Λ_E (minor f.1 e)).expect fun e' => if π d' = e' then 1 else 0)
  have hin_eq : (pushGLCWeighting Ξ (Ωs j)).inDist = (Ωs j).inDist := rfl
  rw [hlhs_eq, hin_eq]
  -- Case split on whether `π (d i) = e i` for all `i` with positive input probability.
  by_cases hall : ∀ i ∈ (Ωs j).inDist.support, (Ωs j).inDist.prob i = 0 ∨ π (d i) = e i
  · -- Case A: `E_{i ~ Ω^In}[⟦π (d i) = e i⟧] = 1`, so completeness + `hκ j` + `hsound` gives `≥ α`.
    have hin1 : (Ωs j).inDist.expect (fun i => if π (d i) = e i then (1 : ℝ) else 0) = 1 := by
      conv_rhs => rw [← (Ωs j).inDist.expect_const 1]
      unfold FinProbDist.expect
      refine Finset.sum_congr rfl fun i hi => ?_
      rcases hall i hi with h0 | heq
      · simp [h0]
      · simp [heq]
    have hA_ge : (c : ℝ) ≤ (Ωs j).inDist.expect fun i =>
        ((Φ π).eval 𝒜 (Sum.elim (fun x : D → A => x (d i)) (fun y : E → A => y (e i))) : ℝ) := by
      conv_lhs => rw [← (Ωs j).inDist.expect_const (c : ℝ)]
      unfold FinProbDist.expect
      refine Finset.sum_le_sum fun i hi => ?_
      dsimp only
      rcases hall i hi with h0 | heq
      · simp [h0]
      · rw [← heq]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcomp π (d i)) ((Ωs j).inDist.nonneg i)
    have hpoly := (hκ j).eval_formula (hnorm π)
      (Sum.elim (fun (x : D → A) (i : Fin (ns j)) => x (d i))
        (fun (y : E → A) (i : Fin (ns j)) => y (e i)))
    have hS_ge : (s : ℝ) ≤ (Ωs j).outDist.expect fun f =>
        ((Φ π).eval ℬ (Sum.elim (minor f.1 d) (minor f.1 e)) : ℝ) := by
      have hκnn : (0 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast (hκ j).1
      have h1 : ∀ f : (fullMinion A B).carrier (ns j),
          (fun v : (D → A) ⊕ (E → A) =>
            f.1 (Sum.elim (fun x i => x (d i)) (fun y i => y (e i)) v)) =
          Sum.elim (minor f.1 d) (minor f.1 e) := fun f => by
        funext v; cases v <;> rfl
      have h2 : ∀ i : Fin (ns j),
          (fun v : (D → A) ⊕ (E → A) =>
            Sum.elim (fun x i => x (d i)) (fun y i => y (e i)) v i) =
          Sum.elim (fun x => x (d i)) (fun y => y (e i)) := fun i => by
        funext v; cases v <;> rfl
      simp_rw [h1, h2] at hpoly
      nlinarith
    have hα_le := hsound π (ns j) d e (Ωs j) κ (hκ j) hS_ge
    rw [hin1, sub_self, mul_zero]
    linarith
  · -- Case B: some `i₀` has `prob i₀ > 0` and `π (d i₀) ≠ e i₀`.
    push Not at hall
    obtain ⟨i₀, hi₀_supp, hi₀_ne0, hi₀_neq⟩ := hall
    have hi₀_pos : 0 < (Ωs j).inDist.prob i₀ :=
      lt_of_le_of_ne ((Ωs j).inDist.nonneg i₀) (Ne.symm hi₀_ne0)
    have hin_le : (Ωs j).inDist.expect (fun i => if π (d i) = e i then (1 : ℝ) else 0) ≤
        1 - (Ωs j).inDist.prob i₀ := by
      have hdiff : 1 - (Ωs j).inDist.expect (fun i => if π (d i) = e i then (1 : ℝ) else 0) =
          (Ωs j).inDist.expect (fun i => if π (d i) = e i then (0 : ℝ) else 1) := by
        have h1 : (1 : ℝ) = (Ωs j).inDist.expect (fun _ => (1 : ℝ)) :=
          ((Ωs j).inDist.expect_const 1).symm
        conv_lhs => arg 1; rw [h1]
        rw [← FinProbDist.expect_sub]
        congr 1; funext i; split_ifs <;> norm_num
      have hge : (Ωs j).inDist.prob i₀ ≤
          (Ωs j).inDist.expect (fun i => if π (d i) = e i then (0 : ℝ) else 1) := by
        unfold FinProbDist.expect
        have h1 := Finset.single_le_sum
          (f := fun i => (Ωs j).inDist.prob i * if π (d i) = e i then (0 : ℝ) else 1)
          (fun i _ => mul_nonneg ((Ωs j).inDist.nonneg i) (by split_ifs <;> norm_num)) hi₀_supp
        simpa [hi₀_neq] using h1
      linarith
    have hbound := hκ'_bound j i₀ hi₀_pos
    have hκ'nn : (0 : ℝ) ≤ (κ' : ℝ) := by exact_mod_cast hκ'0
    have hlhs_nn : 0 ≤ (Ωs j).outDist.expect fun f =>
        (Λ_D (minor f.1 d)).expect fun d' =>
          (Λ_E (minor f.1 e)).expect fun e' => if π d' = e' then (1 : ℝ) else 0 := by
      unfold FinProbDist.expect
      exact Finset.sum_nonneg fun f _ => mul_nonneg ((Ωs j).outDist.nonneg f)
        (Finset.sum_nonneg fun d' _ => mul_nonneg ((Λ_D _).nonneg d')
          (Finset.sum_nonneg fun e' _ => mul_nonneg ((Λ_E _).nonneg e')
            (by dsimp only; split_ifs <;> norm_num)))
    have hrhs_le : (κ' : ℝ) *
        ((Ωs j).inDist.expect (fun i => if π (d i) = e i then (1 : ℝ) else 0) - 1) ≤ -α := by
      have h1 : (κ' : ℝ) *
          ((Ωs j).inDist.expect (fun i => if π (d i) = e i then (1 : ℝ) else 0) - 1) ≤
          (κ' : ℝ) * (-(Ωs j).inDist.prob i₀) :=
        mul_le_mul_of_nonneg_left (by linarith) hκ'nn
      linarith
    linarith


end CslibFrontier.Computability.MaxPCSP
