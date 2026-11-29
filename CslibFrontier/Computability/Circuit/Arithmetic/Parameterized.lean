module

public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import CslibFrontier.Computability.Circuit.Arithmetic.VNP
public import CslibFrontier.Computability.Circuit.Weft
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max

/-!
# Parameterized Algebraic Complexity Classes (`VFPT` and the `VW`-Hierarchy)

Parameterized algebraic complexity classes over commutative semirings and rings:

- `FptBounded`: functions bounded by `a k * b n` with `b` polynomially bounded;
- `ParamPolynomialFamily`, `IsParamPFamily`, `IsDegreeParameterized`: parameterized families of
  multivariate polynomials;
- `VFPT` and `VFPTDeg`: fixed-parameter tractable algebraic circuit families;
- `IsFptProjection`, `IsFptSubstitution`, and `IsFptCReduction`: parameterized algebraic
  reductions, together with closure and transitivity theorems;
- `UnboundedArithOp`, `unboundedArithSignature`, `weightKBooleanSum`, `VW`, `VWDeg`: the
  parameterized algebraic `VW`-hierarchy defined via bounded-depth bounded-weft unbounded fan-in
  arithmetic circuits summed over weight-`k` Boolean assignments;
- `exists_circuit_finSuccCoeff`: single-variable coefficient extraction for binary arithmetic
  circuits over arbitrary commutative rings;
- `VFPT_eq_VW_of_VNP_subset_VP` and `VP_ne_VNP_of_VFPT_ne_VW`: if `VNP ⊆ VP` over a commutative
  ring `K`, then `VFPT = VW[t]` for every `t : ℕ`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

universe u

/-! ### FPT-bounded functions -/

/-- A two-parameter function `f : ℕ → ℕ → ℕ` is *fpt-bounded* if `f n k ≤ a k * b n` for some
arbitrary `a : ℕ → ℕ` and polynomially bounded `b : ℕ → ℕ`. -/
@[expose] def FptBounded (f : ℕ → ℕ → ℕ) : Prop :=
  ∃ (a b : ℕ → ℕ), PolynomiallyBounded b ∧ ∀ n k, f n k ≤ a k * b n

namespace FptBounded

theorem mono_of_le {f g : ℕ → ℕ → ℕ} (hg : FptBounded g) (h : ∀ n k, f n k ≤ g n k) :
    FptBounded f := by
  obtain ⟨a, b, hb, hgb⟩ := hg
  exact ⟨a, b, hb, fun n k => (h n k).trans (hgb n k)⟩

theorem const (c : ℕ) : FptBounded (fun _ _ => c) :=
  ⟨fun _ => c, fun _ => 1, PolynomiallyBounded.const 1, fun _ _ => by simp⟩

theorem of_poly {b : ℕ → ℕ} (hb : PolynomiallyBounded b) : FptBounded (fun n _ => b n) :=
  ⟨fun _ => 1, b, hb, fun _ _ => by simp⟩

theorem of_param (a : ℕ → ℕ) : FptBounded (fun _ k => a k) :=
  ⟨a, fun _ => 1, PolynomiallyBounded.const 1, fun _ _ => by simp⟩

theorem add {f g : ℕ → ℕ → ℕ} (hf : FptBounded f) (hg : FptBounded g) :
    FptBounded (fun n k => f n k + g n k) := by
  obtain ⟨a₁, b₁, hb₁, h₁⟩ := hf
  obtain ⟨a₂, b₂, hb₂, h₂⟩ := hg
  refine ⟨fun k => a₁ k + a₂ k, fun n => b₁ n + b₂ n, hb₁.add hb₂, fun n k => ?_⟩
  calc f n k + g n k ≤ a₁ k * b₁ n + a₂ k * b₂ n := Nat.add_le_add (h₁ n k) (h₂ n k)
    _ ≤ a₁ k * (b₁ n + b₂ n) + a₂ k * (b₁ n + b₂ n) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
          (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
    _ = (a₁ k + a₂ k) * (b₁ n + b₂ n) := by ring

theorem mul {f g : ℕ → ℕ → ℕ} (hf : FptBounded f) (hg : FptBounded g) :
    FptBounded (fun n k => f n k * g n k) := by
  obtain ⟨a₁, b₁, hb₁, h₁⟩ := hf
  obtain ⟨a₂, b₂, hb₂, h₂⟩ := hg
  refine ⟨fun k => a₁ k * a₂ k, fun n => b₁ n * b₂ n, hb₁.mul hb₂, fun n k => ?_⟩
  calc f n k * g n k ≤ (a₁ k * b₁ n) * (a₂ k * b₂ n) := Nat.mul_le_mul (h₁ n k) (h₂ n k)
    _ = (a₁ k * a₂ k) * (b₁ n * b₂ n) := by ring

theorem pow {f : ℕ → ℕ → ℕ} (hf : FptBounded f) (d : ℕ) :
    FptBounded (fun n k => f n k ^ d) := by
  obtain ⟨a, b, hb, h⟩ := hf
  refine ⟨fun k => a k ^ d, fun n => b n ^ d, hb.pow d, fun n k => ?_⟩
  calc f n k ^ d ≤ (a k * b n) ^ d := Nat.pow_le_pow_left (h n k) d
    _ = a k ^ d * b n ^ d := mul_pow _ _ _

/-- Upper bound of `a j` over `j ≤ t`. -/
@[expose] def paramSup (a : ℕ → ℕ) (t : ℕ) : ℕ :=
  (Finset.range (t + 1)).sup a

theorem le_paramSup (a : ℕ → ℕ) {j t : ℕ} (hj : j ≤ t) : a j ≤ paramSup a t :=
  Finset.le_sup (f := a) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

theorem mono_paramSup (a : ℕ → ℕ) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    paramSup a t₁ ≤ paramSup a t₂ :=
  Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right h 1))

/-- Any polynomially bounded function evaluated at an fpt-bounded argument is fpt-bounded. -/
theorem poly_comp_fpt {p : ℕ → ℕ} (hp : PolynomiallyBounded p) {m : ℕ → ℕ → ℕ}
    (hm : FptBounded m) : FptBounded (fun n k => p (m n k)) := by
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.1 hp
  obtain ⟨a, b, hb, hmb⟩ := hm
  refine ⟨fun k => c * (a k + 1) ^ d, fun n => (b n + 1) ^ d,
    (hb.add (PolynomiallyBounded.const 1)).pow d, fun n k => ?_⟩
  have h1 : m n k + 1 ≤ (a k + 1) * (b n + 1) := by
    have := hmb n k
    nlinarith
  calc p (m n k) ≤ c * (m n k + 1) ^ d := hcd (m n k)
    _ ≤ c * ((a k + 1) * (b n + 1)) ^ d := Nat.mul_le_mul_left c (Nat.pow_le_pow_left h1 d)
    _ = c * (a k + 1) ^ d * (b n + 1) ^ d := by rw [mul_pow, mul_assoc]

/-- Composing an fpt-bounded function with fpt-bounded first argument and `t`-bounded second
argument yields an fpt-bounded function. -/
theorem comp_le {f : ℕ → ℕ → ℕ} (hf : FptBounded f) {m : ℕ → ℕ → ℕ} (hm : FptBounded m)
    {t : ℕ → ℕ} :
    FptBounded (fun n k => (Finset.range (t k + 1)).sup fun k' =>
      (Finset.range (m n k + 1)).sup fun n' => f n' k') := by
  obtain ⟨a, b, hb, hfab⟩ := hf
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.1 hb
  have hbm : FptBounded (fun n k => c * (m n k + 1) ^ d) :=
    (const c).mul ((hm.add (const 1)).pow d)
  refine ((of_param (fun k => paramSup a (t k))).mul hbm).mono_of_le fun n k => ?_
  refine Finset.sup_le fun k' hk' => Finset.sup_le fun n' hn' => ?_
  have hk'le : k' ≤ t k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk')
  have hn'le : n' ≤ m n k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn')
  calc f n' k' ≤ a k' * b n' := hfab n' k'
    _ ≤ paramSup a (t k) * (c * (n' + 1) ^ d) :=
        Nat.mul_le_mul (le_paramSup a hk'le) (hcd n')
    _ ≤ paramSup a (t k) * (c * (m n k + 1) ^ d) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d))

/-- A pointwise bound `f n k ≤ g n' k'` with `n' ≤ m n k` and `k' ≤ t k` preserves
fpt-boundedness. -/
theorem comp_pointwise {g : ℕ → ℕ → ℕ} (hg : FptBounded g) {m : ℕ → ℕ → ℕ} (hm : FptBounded m)
    {t : ℕ → ℕ} {f : ℕ → ℕ → ℕ}
    (h : ∀ n k, ∃ n' ≤ m n k, ∃ k' ≤ t k, f n k ≤ g n' k') :
    FptBounded f := by
  refine (hg.comp_le hm (t := t)).mono_of_le fun n k => ?_
  obtain ⟨n', hn', k', hk', hle⟩ := h n k
  refine hle.trans (le_trans ?_ (Finset.le_sup (f := fun k' =>
    (Finset.range (m n k + 1)).sup fun n' => g n' k')
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk'))))
  exact Finset.le_sup (f := fun n' => g n' k') (Finset.mem_range.mpr (Nat.lt_succ_of_le hn'))

/-- A polynomially bounded function of `n + k` is fpt-bounded. -/
theorem of_poly_add {p : ℕ → ℕ} (hp : PolynomiallyBounded p) :
    FptBounded (fun n k => p (n + k)) :=
  poly_comp_fpt hp ((of_poly PolynomiallyBounded.id).add (of_param id))

/-- A family bounded by `a k * b n` with `b` p-bounded also has a bound of the form `r n * s k`
with `r` p-bounded. -/
theorem exists_poly_mul {f : ℕ → ℕ → ℕ} (hf : FptBounded f) :
    ∃ (r s : ℕ → ℕ), PolynomiallyBounded r ∧ ∀ n k, f n k ≤ r n * s k := by
  obtain ⟨a, b, hb, h⟩ := hf
  exact ⟨b, a, hb, fun n k => by rw [mul_comm]; exact h n k⟩

end FptBounded

/-! ### Parameterized polynomial families -/

/-- A two-index family of polynomials `(p_{n,k})` over `K`, where `p_{n,k}` has `vars n`
variables. -/
structure ParamPolynomialFamily (K : Type u) [CommSemiring K] where
  /-- Number of indeterminates as a function of `n`. -/
  vars : ℕ → ℕ
  /-- The `(n, k)`-th polynomial in `vars n` variables. -/
  poly (n k : ℕ) : MvPolynomial (Fin (vars n)) K

namespace ParamPolynomialFamily

variable {K : Type u} [CommSemiring K]

/-- A *parameterized p-family* has polynomially bounded variable count `vars n` and degree
polynomially bounded in `n + k`. -/
@[expose] def IsParamPFamily (f : ParamPolynomialFamily K) : Prop :=
  PolynomiallyBounded f.vars ∧
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ n k, (f.poly n k).totalDegree ≤ p (n + k)

/-- A parameterized family is *degree-parameterized* if `f_{n,k} = H_{t(k)}(p_n)` for some
p-family `(p_n)` and function `t : ℕ → ℕ` depending solely on `k`. -/
@[expose] def IsDegreeParameterized (f : ParamPolynomialFamily K) : Prop :=
  ∃ (p : ∀ n, MvPolynomial (Fin (f.vars n)) K) (t : ℕ → ℕ),
    (⟨f.vars, p⟩ : PolynomialFamily K).IsPFamily ∧
    ∀ n k, f.poly n k = (p n).homogeneousComponent (t k)

/-- Every degree-parameterized family is a parameterized p-family. -/
theorem IsDegreeParameterized.isParamPFamily {f : ParamPolynomialFamily K}
    (hf : f.IsDegreeParameterized) : f.IsParamPFamily := by
  obtain ⟨p, t, ⟨hvars, hdeg⟩, hfeq⟩ := hf
  refine ⟨hvars, fun m => (Finset.range (m + 1)).sup (fun n => (p n).totalDegree), ?_, ?_⟩
  · obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.1 hdeg
    refine PolynomiallyBounded.of_forall_le c d fun m => Finset.sup_le fun n hn => ?_
    have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    exact (hcd n).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d))
  · intro n k
    rw [hfeq n k]
    have hle : ((p n).homogeneousComponent (t k)).totalDegree ≤ (p n).totalDegree := by
      rw [totalDegree]
      refine Finset.sup_le fun s hs => ?_
      have hs' : s ∈ (p n).support := by
        rw [mem_support_iff] at hs ⊢
        rw [coeff_homogeneousComponent] at hs
        split_ifs at hs with h
        · exact hs
        · exact absurd rfl hs
      exact le_totalDegree hs'
    exact hle.trans (Finset.le_sup (f := fun i => (p i).totalDegree)
      (Finset.mem_range.mpr (by omega)))

end ParamPolynomialFamily

/-! ### The classes `VFPT` and `VFPT_deg` -/

section VFPT

variable {K : Type u} [CommSemiring K]

/-- `VFPT` consists of all parameterized p-families computed by arithmetic circuits of fpt-bounded
size. -/
@[expose] def VFPT (K : Type u) [CommSemiring K] : Set (ParamPolynomialFamily K) :=
  {f | f.IsParamPFamily ∧
    ∃ c : ∀ n, ℕ → Circuit (arithSignature K) (f.vars n) 1,
      FptBounded (fun n k => (c n k).size) ∧
      ∀ n k, (c n k).polynomial 0 = f.poly n k}

/-- `VFPT_deg` is the subclass of `VFPT` of all families parameterized by the degree. -/
@[expose] def VFPTDeg (K : Type u) [CommSemiring K] : Set (ParamPolynomialFamily K) :=
  {f | f ∈ VFPT K ∧ f.IsDegreeParameterized}

theorem VFPT.isParamPFamily {f : ParamPolynomialFamily K} (hf : f ∈ VFPT K) :
    f.IsParamPFamily := hf.1

/-- Characterization of `VFPT` via `ComputedWithin` (matching
`Cslib.Circuits.Arithmetic.mem_VP_iff`). -/
theorem mem_VFPT_iff_computedWithin {f : ParamPolynomialFamily K} :
    f ∈ VFPT K ↔ f.IsParamPFamily ∧
      ∃ b : ℕ → ℕ → ℕ, FptBounded b ∧ ∀ n k, ComputedWithin (f.poly n k) (b n k) := by
  constructor
  · rintro ⟨hf, c, hc, hcf⟩
    refine ⟨hf, fun n k => f.vars n + (c n k).size, (FptBounded.of_poly hf.1).add hc,
      fun n k => ⟨f.vars n, id, c n k, le_rfl, by rw [rename_id, AlgHom.id_apply, hcf]⟩⟩
  · rintro ⟨hf, b, hb, h⟩
    choose m x c hs hc using h
    refine ⟨hf, fun n k => (c n k).mapInputs (x n k),
      hb.mono_of_le fun n k => (Nat.le_add_left _ _).trans (hs n k), fun n k => ?_⟩
    rw [Circuit.polynomial, Circuit.eval_mapInputs, ← Circuit.rename_polynomial, hc]

end VFPT

/-! ### FPT-projections and FPT-substitutions -/

section Reductions

variable {K : Type u} [CommSemiring K]

/-- An *fpt-projection* (`f ≤_p^{fpt} g`): `f_{n,k}` is a projection of `g_{n', k'}` for some
`n' ≤ r n * s k` and `k' ≤ t k` with `r` polynomially bounded. -/
@[expose] def IsFptProjection (f g : ParamPolynomialFamily K) : Prop :=
  ∃ (r s t : ℕ → ℕ), PolynomiallyBounded r ∧
    ∀ n k, ∃ n' ≤ r n * s k, ∃ k' ≤ t k, IsProjection (f.poly n k) (g.poly n' k')

/-- A parameterized family `f` is an fpt-substitution of `g` (`f ≤_s^{fpt} g`). -/
def IsFptSubstitution (f g : ParamPolynomialFamily K) : Prop :=
  ∃ (r s t : ℕ → ℕ) (bDeg bSize : ℕ → ℕ → ℕ),
    PolynomiallyBounded r ∧ FptBounded bDeg ∧ FptBounded bSize ∧
    ∀ n k, ∃ n' ≤ r n * s k, ∃ k' ≤ t k,
      ∃ h : Fin (g.vars n') → MvPolynomial (Fin (f.vars n)) K,
        aeval h (g.poly n' k') = f.poly n k ∧
        (∀ i, (h i).totalDegree ≤ bDeg n k) ∧
        (∀ i, ∃ c : Circuit (arithSignature K) (f.vars n) 1,
          c.polynomial 0 = h i ∧ c.size ≤ bSize n k)

end Reductions

/-! ### Oracle circuits and FPT-c-reductions -/

section OracleCircuits

variable {K : Type u} [CommSemiring K]

/-- Operations of an arithmetic circuit with oracle gates from `G_{nBound, kBound}` of a
parameterized polynomial family `g`. -/
inductive ParamOracleOp (K : Type u) [CommSemiring K] (g : ParamPolynomialFamily K)
    (nBound kBound : ℕ) : Type u
  | add
  | mul
  | const (c : K)
  | oracle (i : Fin (nBound + 1)) (j : Fin (kBound + 1))

/-- Arity of each gate in `ParamOracleOp`: 2 for add/mul, 0 for const, `g.vars i` for an oracle
gate computing `g.poly i j`. -/
abbrev ParamOracleOp.arity {g : ParamPolynomialFamily K} {nBound kBound : ℕ} :
    ParamOracleOp K g nBound kBound → ℕ
  | .add => 2
  | .mul => 2
  | .const _ => 0
  | .oracle i _ => g.vars i.val

/-- Signature of arithmetic circuits with oracle gates from `G_{nBound, kBound}`. -/
abbrev paramOracleSignature (g : ParamPolynomialFamily K) (nBound kBound : ℕ) :
    Signature.{u} where
  Op := ParamOracleOp K g nBound kBound
  Arity := ParamOracleOp.arity

/-- Size cost of a single oracle-circuit gate: 1 for arithmetic gates, `g.vars i + 1` for an
oracle gate of arity `g.vars i`. -/
@[expose] def ParamOracleOp.cost {g : ParamPolynomialFamily K} {nBound kBound : ℕ} :
    ParamOracleOp K g nBound kBound → ℕ
  | .add => 1
  | .mul => 1
  | .const _ => 1
  | .oracle i _ => g.vars i.val + 1

/-- Total oracle-circuit size, charging `g.vars i + 1` per oracle gate and `1` per arithmetic
gate. -/
@[expose] def oracleCircuitSize {g : ParamPolynomialFamily K} {nBound kBound m p : ℕ}
    (c : Circuit (paramOracleSignature g nBound kBound) m p) : ℕ :=
  ∑ idx : Fin c.size, ParamOracleOp.cost (c.program.lines idx).op

/-- Formal polynomial interpretation of oracle circuits in `MvPolynomial (Fin m) K`. -/
@[expose] noncomputable def paramOracleInterp (g : ParamPolynomialFamily K) (nBound kBound m : ℕ) :
    Interpretation (paramOracleSignature g nBound kBound) (MvPolynomial (Fin m) K)
  | .add, x => x 0 + x 1
  | .mul, x => x 0 * x 1
  | .const a, _ => C a
  | .oracle i j, x => aeval x (g.poly i.val j.val)

/-- Formal polynomial computed at output `out` of an oracle circuit. -/
@[expose] noncomputable def oracleCircuitPoly {g : ParamPolynomialFamily K} {nBound kBound m p : ℕ}
    (c : Circuit (paramOracleSignature g nBound kBound) m p) (out : Fin p) :
    MvPolynomial (Fin m) K :=
  c.eval (paramOracleInterp g nBound kBound m) X out

/-- An *fpt-c-reduction* (`f ≤_c^{fpt} g`): `f_{n,k}` is computed by an oracle circuit of
fpt-bounded size using oracle gates from `G_{q n * s k, t k}`. -/
@[expose] def IsFptCReduction (f g : ParamPolynomialFamily K) : Prop :=
  ∃ (q s t : ℕ → ℕ), PolynomiallyBounded q ∧
    ∃ c : ∀ n k, Circuit (paramOracleSignature g (q n * s k) (t k)) (f.vars n) 1,
      FptBounded (fun n k => oracleCircuitSize (c n k)) ∧
      ∀ n k, oracleCircuitPoly (c n k) 0 = f.poly n k

end OracleCircuits

/-! ### Unbounded fan-in arithmetic circuits and the `VW[t]` hierarchy -/

section VW

variable {K : Type u} [CommSemiring K]

/-- Unbounded fan-in arithmetic gate operations: arbitrary-arity addition and multiplication, plus
constants from `K`. Gates of arity `≤ 2` are bounded fan-in; gates of arity `> 2` are unbounded
fan-in (matching `Cslib.Circuits.Circuit.weft`). -/
inductive UnboundedArithOp (K : Type u) : Type u
  | add (arity : ℕ)
  | mul (arity : ℕ)
  | const (c : K)

/-- Arity of an unbounded fan-in arithmetic operation. -/
abbrev UnboundedArithOp.arity : UnboundedArithOp K → ℕ
  | .add m => m
  | .mul m => m
  | .const _ => 0

/-- Signature of unbounded fan-in arithmetic circuits over `K`. -/
abbrev unboundedArithSignature (K : Type u) : Signature.{u} where
  Op := UnboundedArithOp K
  Arity := UnboundedArithOp.arity

/-- Interpretation of unbounded fan-in arithmetic operations in a commutative semiring `R`. -/
@[expose] def unboundedArithInterpWith {R : Type*} [CommSemiring R] (constant : K → R) :
    Interpretation (unboundedArithSignature K) R
  | .add _, x => ∑ i, x i
  | .mul _, x => ∏ i, x i
  | .const a, _ => constant a

/-- Formal polynomial computed at output `j` of an unbounded fan-in arithmetic circuit. -/
@[expose] noncomputable def unboundedPolynomial {n m : ℕ}
    (c : Circuit (unboundedArithSignature K) n m) (j : Fin m) : MvPolynomial (Fin n) K :=
  c.eval (unboundedArithInterpWith (K := K) C) X j

/-- Size of an unbounded fan-in arithmetic circuit (counting wires + gates so fan-in is charged). -/
@[expose] def unboundedSize {n m : ℕ} (c : Circuit (unboundedArithSignature K) n m) : ℕ :=
  ∑ idx : Fin c.size, ((c.program.lines idx).op.arity + 1)

/-- The set `⟨q, k⟩` of Boolean vectors of length `q` with Hamming weight exactly `k`. -/
@[expose] def weightKVectors (q k : ℕ) : Finset (Fin q → Bool) :=
  Finset.univ.filter fun e => (Finset.univ.filter fun i => e i = true).card = k

/-- The bounded exponential sum `∑_{e ∈ ⟨q, k⟩} P(X, e)` over weight-`k` Boolean vectors. -/
@[expose] noncomputable def weightKBooleanSum {n : ℕ} (q k : ℕ)
    (P : MvPolynomial (Fin (n + q)) K) : MvPolynomial (Fin n) K :=
  ∑ e ∈ weightKVectors q k, projection (booleanAssignment e) P

/-- The parameterized family obtained by taking weight-`k` Boolean sums of a polynomial family
`g_n(X_1, …, X_{p n}, Y_1, …, Y_{q n})`. -/
@[expose] noncomputable def weightKSumFamily (p q : ℕ → ℕ)
    (g : ∀ n, MvPolynomial (Fin (p n + q n)) K) : ParamPolynomialFamily K where
  vars := p
  poly n k := weightKBooleanSum (q n) k (g n)

/-- The class `VW[t]` over `K`: a parameterized p-family `f` belongs to `VW[t]` iff it
fpt-substitutes into `∑_{e ∈ ⟨q(n), k⟩} g_n(X, e)` for a p-family `(g_n)` computed by
constant-depth, weft-`≤ t`, polynomial-size unbounded fan-in arithmetic circuits. -/
@[expose] def VW (K : Type u) [CommSemiring K] (t : ℕ) : Set (ParamPolynomialFamily K) :=
  {f | f.IsParamPFamily ∧
    ∃ (p q : ℕ → ℕ) (d : ℕ)
      (c : ∀ n, Circuit (unboundedArithSignature K) (p n + q n) 1),
      PolynomiallyBounded p ∧
      PolynomiallyBounded q ∧
      PolynomiallyBounded (fun n => unboundedSize (c n)) ∧
      PolynomiallyBounded (fun n => (unboundedPolynomial (c n) 0).totalDegree) ∧
      (∀ n, (c n).depth ≤ d) ∧
      (∀ n, (c n).weft ≤ t) ∧
      IsFptSubstitution f (weightKSumFamily p q fun n => unboundedPolynomial (c n) 0)}

/-- `VW_deg[t]` is the subclass of `VW[t]` of families parameterized by the degree. -/
@[expose] def VWDeg (K : Type u) [CommSemiring K] (t : ℕ) : Set (ParamPolynomialFamily K) :=
  {f | f ∈ VW K t ∧ f.IsDegreeParameterized}

/-! ### Hardness and completeness definitions -/

/-- `VW[t]`-hardness under fpt-substitutions. -/
@[expose] def IsVWHardSubst (t : ℕ) (f : ParamPolynomialFamily K) : Prop :=
  ∀ g ∈ VW K t, IsFptSubstitution g f

/-- `VW[t]`-completeness under fpt-substitutions. -/
@[expose] def IsVWCompleteSubst (t : ℕ) (f : ParamPolynomialFamily K) : Prop :=
  f ∈ VW K t ∧ IsVWHardSubst t f

/-- `VW[t]`-hardness under fpt-c-reductions. -/
@[expose] def IsVWHardC (t : ℕ) (f : ParamPolynomialFamily K) : Prop :=
  ∀ g ∈ VW K t, IsFptCReduction g f

/-- `VW[t]`-completeness under fpt-c-reductions. -/
@[expose] def IsVWCompleteC (t : ℕ) (f : ParamPolynomialFamily K) : Prop :=
  f ∈ VW K t ∧ IsVWHardC t f

/-- `VW_deg[t]`-hardness under fpt-substitutions. -/
@[expose] def IsVWDegHardSubst (t : ℕ) (f : ParamPolynomialFamily K) : Prop :=
  ∀ g ∈ VWDeg K t, IsFptSubstitution g f

/-- `VW_deg[t]`-completeness under fpt-substitutions. -/
@[expose] def IsVWDegCompleteSubst (t : ℕ) (f : ParamPolynomialFamily K) : Prop :=
  f ∈ VWDeg K t ∧ IsVWDegHardSubst t f

/-- `VW_deg[t]`-hardness under fpt-projections. -/
@[expose] def IsVWDegHardProj (t : ℕ) (f : ParamPolynomialFamily K) : Prop :=
  ∀ g ∈ VWDeg K t, IsFptProjection g f

/-- `VW_deg[t]`-completeness under fpt-projections. -/
@[expose] def IsVWDegCompleteProj (t : ℕ) (f : ParamPolynomialFamily K) : Prop :=
  f ∈ VWDeg K t ∧ IsVWDegHardProj t f

end VW

section ClosureProperties

variable {K : Type*} [CommSemiring K]

/-- Substituting polynomials of degree at most `B` into a polynomial `P` produces a polynomial of
total degree at most `P.totalDegree * B`. -/
theorem totalDegree_aeval_le_mul {σ τ : Type*} (h : τ → MvPolynomial σ K) (B : ℕ)
    (hB : ∀ i, (h i).totalDegree ≤ B) (P : MvPolynomial τ K) :
    (aeval h P).totalDegree ≤ P.totalDegree * B := by
  classical
  rw [aeval_def, MvPolynomial.eval₂_eq]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [algebraMap_eq]
  have hcmul : (C (P.coeff m) * ∏ i ∈ m.support, h i ^ m i).totalDegree ≤
      (∏ i ∈ m.support, h i ^ m i).totalDegree := by
    simpa [totalDegree_C] using totalDegree_mul (C (P.coeff m)) (∏ i ∈ m.support, h i ^ m i)
  refine hcmul.trans ?_
  have hprod : (∏ i ∈ m.support, h i ^ m i).totalDegree ≤ (m.sum fun _ e => e) * B := by
    rw [Finsupp.sum]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i ∈ m.support, (h i ^ m i).totalDegree
        ≤ ∑ i ∈ m.support, m i * (h i).totalDegree :=
          Finset.sum_le_sum fun i _ => totalDegree_pow _ _
      _ ≤ ∑ i ∈ m.support, m i * B :=
          Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hB i)
      _ = (∑ i ∈ m.support, m i) * B := (Finset.sum_mul _ _ _).symm
  exact hprod.trans (Nat.mul_le_mul_right B (le_totalDegree hm))

/-- Composing a circuit `c` with `m` single-output circuits `hs` computes `aeval` of `c`'s
polynomial at the polynomials of `hs`. -/
theorem polynomial_comp_pi {m n p : ℕ} (c : Circuit (arithSignature K) m p)
    (hs : Fin m → Circuit (arithSignature K) n 1) (j : Fin p) :
    (c.comp (Circuit.pi hs)).polynomial j =
      aeval (fun i => (hs i).polynomial 0) (c.polynomial j) := by
  rw [Circuit.aeval_polynomial_mvPolynomial, Circuit.polynomial, Circuit.eval_comp]
  congr 1 with i : 1
  simp [Circuit.eval_pi, Circuit.polynomial]

/-! ### Closure and transitivity of FPT-projections and FPT-substitutions -/

/-- If `f ∈ VFPT` and a parameterized p-family `g` satisfies `g ≤_p^{fpt} f`, then `g ∈ VFPT`. -/
theorem VFPT.of_isFptProjection {f g : ParamPolynomialFamily K} (hf : f ∈ VFPT K)
    (hg : g.IsParamPFamily) (hgf : IsFptProjection g f) : g ∈ VFPT K := by
  obtain ⟨⟨hfvars, _⟩, cf, hcfSize, hcfPoly⟩ := hf
  obtain ⟨r, s, t, hr, hproj⟩ := hgf
  have hspec : ∀ n k, ∃ c : Circuit (arithSignature K) (g.vars n) 1,
      c.polynomial 0 = g.poly n k ∧
      ∃ n' ≤ r n * s k, ∃ k' ≤ t k, c.size ≤ f.vars n' + (cf n' k').size := by
    intro n k
    obtain ⟨n', hn', k', hk', ρ, hρ⟩ := hproj n k
    refine ⟨(cf n' k').comp (projectionCircuit ρ), ?_, n', hn', k', hk', ?_⟩
    · rw [polynomial_comp_projectionCircuit, hcfPoly, hρ]
    · rw [Circuit.size_comp]
      exact Nat.add_le_add_right (size_projectionCircuit_le ρ) _
  choose cg hcgPoly hcgBound using hspec
  refine ⟨hg, cg, ?_, hcgPoly⟩
  have hbound : FptBounded (fun n' k' => f.vars n' + (cf n' k').size) :=
    (FptBounded.of_poly hfvars).add hcfSize
  exact hbound.comp_pointwise ((FptBounded.of_poly hr).mul (FptBounded.of_param s)) hcgBound

/-- If `f ∈ VFPT_deg` and a degree-parameterized family `g` satisfies `g ≤_p^{fpt} f`, then
`g ∈ VFPT_deg`. -/
theorem VFPTDeg.of_isFptProjection {f g : ParamPolynomialFamily K} (hf : f ∈ VFPTDeg K)
    (hg : g.IsDegreeParameterized) (hgf : IsFptProjection g f) : g ∈ VFPTDeg K :=
  ⟨VFPT.of_isFptProjection hf.1 hg.isParamPFamily hgf, hg⟩

/-- Reflexivity of fpt-projections. -/
theorem IsFptProjection.refl (f : ParamPolynomialFamily K) : IsFptProjection f f :=
  ⟨fun n => n, fun _ => 1, id, PolynomiallyBounded.id,
    fun n k => ⟨n, by simp, k, le_rfl, IsProjection.refl _⟩⟩

/-- Transitivity of fpt-projections (`≤_p^{fpt}`). -/
theorem IsFptProjection.trans {f g h : ParamPolynomialFamily K}
    (hfg : IsFptProjection f g) (hgh : IsFptProjection g h) : IsFptProjection f h := by
  obtain ⟨r₁, s₁, t₁, hr₁, h₁⟩ := hfg
  obtain ⟨r₂, s₂, t₂, hr₂, h₂⟩ := hgh
  have hbound : FptBounded (fun n k =>
      (Finset.range (t₁ k + 1)).sup fun k' =>
        (Finset.range (r₁ n * s₁ k + 1)).sup fun n' => r₂ n' * s₂ k') :=
    ((FptBounded.of_poly hr₂).mul (FptBounded.of_param s₂)).comp_le
      ((FptBounded.of_poly hr₁).mul (FptBounded.of_param s₁)) (t := t₁)
  obtain ⟨r, s, hr, hrs⟩ := hbound.exists_poly_mul
  refine ⟨r, s, fun k => FptBounded.paramSup t₂ (t₁ k), hr, fun n k => ?_⟩
  obtain ⟨n₁, hn₁, k₁, hk₁, hp₁⟩ := h₁ n k
  obtain ⟨n₂, hn₂, k₂, hk₂, hp₂⟩ := h₂ n₁ k₁
  refine ⟨n₂, ?_, k₂, hk₂.trans (FptBounded.le_paramSup t₂ hk₁), hp₁.trans hp₂⟩
  refine hn₂.trans (le_trans ?_ (hrs n k))
  refine le_trans ?_ (Finset.le_sup (f := fun k' =>
    (Finset.range (r₁ n * s₁ k + 1)).sup fun n' => r₂ n' * s₂ k')
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk₁)))
  exact Finset.le_sup (f := fun n' => r₂ n' * s₂ k₁)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn₁))

/-- If `f ∈ VFPT` and a parameterized p-family `g` satisfies `g ≤_s^{fpt} f`, then `g ∈ VFPT`. -/
theorem VFPT.of_isFptSubstitution {f g : ParamPolynomialFamily K} (hf : f ∈ VFPT K)
    (hg : g.IsParamPFamily) (hgf : IsFptSubstitution g f) : g ∈ VFPT K := by
  obtain ⟨⟨hfvars, _⟩, cf, hcfSize, hcfPoly⟩ := hf
  obtain ⟨r, s, t, bDeg, bSize, hr, _, hbSize, hsubst⟩ := hgf
  have hspec : ∀ n k, ∃ c : Circuit (arithSignature K) (g.vars n) 1,
      c.polynomial 0 = g.poly n k ∧
      ∃ n' ≤ r n * s k, ∃ k' ≤ t k,
        c.size ≤ f.vars n' * bSize n k + (cf n' k').size := by
    intro n k
    obtain ⟨n', hn', k', hk', h, hEq, _, hCirc⟩ := hsubst n k
    choose ch hchPoly hchSize using hCirc
    refine ⟨(cf n' k').comp (Circuit.pi ch), ?_, n', hn', k', hk', ?_⟩
    · rw [polynomial_comp_pi, hcfPoly]
      simpa [hchPoly] using hEq
    · rw [Circuit.size_comp, Circuit.size_pi]
      refine Nat.add_le_add_right ?_ _
      calc ∑ i : Fin (f.vars n'), (ch i).size
          ≤ ∑ _i : Fin (f.vars n'), bSize n k := Finset.sum_le_sum fun i _ => hchSize i
        _ = f.vars n' * bSize n k := by simp
  choose cg hcgPoly hcgBound using hspec
  refine ⟨hg, cg, ?_, hcgPoly⟩
  have hvarsBound : FptBounded (fun n k =>
      (Finset.range (r n * s k + 1)).sup f.vars) := by
    have := (FptBounded.of_poly hfvars).comp_le
      ((FptBounded.of_poly hr).mul (FptBounded.of_param s)) (t := fun _ => 0)
    exact this.mono_of_le fun n k =>
      Finset.le_sup (f := fun _ => (Finset.range (r n * s k + 1)).sup f.vars)
        (Finset.mem_range.mpr (Nat.zero_lt_succ 0))
  have hcfBound : FptBounded (fun n k =>
      (Finset.range (t k + 1)).sup fun k' =>
        (Finset.range (r n * s k + 1)).sup fun n' => (cf n' k').size) :=
    hcfSize.comp_le ((FptBounded.of_poly hr).mul (FptBounded.of_param s)) (t := t)
  refine ((hvarsBound.mul hbSize).add hcfBound).mono_of_le fun n k => ?_
  obtain ⟨n', hn', k', hk', hle⟩ := hcgBound n k
  refine hle.trans (Nat.add_le_add ?_ ?_)
  · exact Nat.mul_le_mul_right _ (Finset.le_sup (f := f.vars)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn')))
  · refine le_trans ?_ (Finset.le_sup (f := fun k' =>
      (Finset.range (r n * s k + 1)).sup fun n' => (cf n' k').size)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk')))
    exact Finset.le_sup (f := fun n' => (cf n' k').size)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn'))

/-- Reflexivity of fpt-substitutions. -/
theorem IsFptSubstitution.refl (f : ParamPolynomialFamily K) : IsFptSubstitution f f := by
  refine ⟨fun n => n, fun _ => 1, id, fun _ _ => 1, fun _ _ => 0,
    PolynomiallyBounded.id, FptBounded.const 1, FptBounded.const 0, fun n k => ?_⟩
  refine ⟨n, by simp, k, le_rfl, X, aeval_X_left_apply _, fun i => totalDegree_X_le i, fun i => ?_⟩
  exact ⟨Circuit.wiring _ (fun _ => i), rfl, le_rfl⟩

/-- Every fpt-projection is an fpt-substitution. -/
theorem IsFptProjection.to_isFptSubstitution {f g : ParamPolynomialFamily K}
    (h : IsFptProjection f g) : IsFptSubstitution f g := by
  obtain ⟨r, s, t, hr, hproj⟩ := h
  refine ⟨r, s, t, fun _ _ => 1, fun _ _ => 1, hr, FptBounded.const 1, FptBounded.const 1,
    fun n k => ?_⟩
  obtain ⟨n', hn', k', hk', ρ, hρ⟩ := hproj n k
  refine ⟨n', hn', k', hk', fun i => Sum.elim X C (ρ i), hρ, fun i => ?_, fun i => ?_⟩
  · rcases hρi : ρ i with j | a
    · dsimp only; rw [hρi]; simpa using totalDegree_X_le (R := K) j
    · dsimp only; rw [hρi]; simp [totalDegree_C]
  · rcases hρi : ρ i with j | a
    · exact ⟨Circuit.wiring _ (fun _ => j), by simp [Circuit.polynomial, hρi], by simp⟩
    · exact ⟨Circuit.oneGate (.const a) Fin.elim0, by simp [Circuit.polynomial, hρi], le_rfl⟩

/-- Transitivity of fpt-substitutions (`≤_s^{fpt}`), provided the intermediate family `g` has
polynomially bounded variable count. -/
theorem IsFptSubstitution.trans {f g h : ParamPolynomialFamily K}
    (hgvars : PolynomiallyBounded g.vars)
    (hfg : IsFptSubstitution f g) (hgh : IsFptSubstitution g h) : IsFptSubstitution f h := by
  obtain ⟨r₁, s₁, t₁, bDeg₁, bSize₁, hr₁, hbDeg₁, hbSize₁, h₁⟩ := hfg
  obtain ⟨r₂, s₂, t₂, bDeg₂, bSize₂, hr₂, hbDeg₂, hbSize₂, h₂⟩ := hgh
  have hM : FptBounded (fun n k => r₁ n * s₁ k) :=
    (FptBounded.of_poly hr₁).mul (FptBounded.of_param s₁)
  have hIdxBound : FptBounded (fun n k =>
      (Finset.range (t₁ k + 1)).sup fun k' =>
        (Finset.range (r₁ n * s₁ k + 1)).sup fun n' => r₂ n' * s₂ k') :=
    ((FptBounded.of_poly hr₂).mul (FptBounded.of_param s₂)).comp_le hM (t := t₁)
  obtain ⟨r, s, hr, hrs⟩ := hIdxBound.exists_poly_mul
  let bDeg₂' : ℕ → ℕ → ℕ := fun n k =>
    (Finset.range (t₁ k + 1)).sup fun k' =>
      (Finset.range (r₁ n * s₁ k + 1)).sup fun n' => bDeg₂ n' k'
  let bSize₂' : ℕ → ℕ → ℕ := fun n k =>
    (Finset.range (t₁ k + 1)).sup fun k' =>
      (Finset.range (r₁ n * s₁ k + 1)).sup fun n' => bSize₂ n' k'
  let bVars' : ℕ → ℕ → ℕ := fun n k =>
    (Finset.range (r₁ n * s₁ k + 1)).sup g.vars
  have hbDeg₂' : FptBounded bDeg₂' := hbDeg₂.comp_le hM (t := t₁)
  have hbSize₂' : FptBounded bSize₂' := hbSize₂.comp_le hM (t := t₁)
  have hbVars' : FptBounded bVars' := by
    have := (FptBounded.of_poly hgvars).comp_le hM (t := fun _ => 0)
    exact this.mono_of_le fun n k =>
      Finset.le_sup (f := fun _ => (Finset.range (r₁ n * s₁ k + 1)).sup g.vars)
        (Finset.mem_range.mpr (Nat.zero_lt_succ 0))
  refine ⟨r, s, fun k => FptBounded.paramSup t₂ (t₁ k),
    fun n k => bDeg₂' n k * bDeg₁ n k,
    fun n k => bVars' n k * bSize₁ n k + bSize₂' n k,
    hr, hbDeg₂'.mul hbDeg₁, (hbVars'.mul hbSize₁).add hbSize₂', fun n k => ?_⟩
  obtain ⟨n₁, hn₁, k₁, hk₁, u, huEq, huDeg, huCirc⟩ := h₁ n k
  obtain ⟨n₂, hn₂, k₂, hk₂, v, hvEq, hvDeg, hvCirc⟩ := h₂ n₁ k₁
  choose cu hcuPoly hcuSize using huCirc
  choose cv hcvPoly hcvSize using hvCirc
  refine ⟨n₂, ?_, k₂, hk₂.trans (FptBounded.le_paramSup t₂ hk₁),
    fun i => aeval u (v i), ?_, fun i => ?_, fun i => ?_⟩
  · refine hn₂.trans (le_trans ?_ (hrs n k))
    refine le_trans ?_ (Finset.le_sup (f := fun k' =>
      (Finset.range (r₁ n * s₁ k + 1)).sup fun n' => r₂ n' * s₂ k')
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk₁)))
    exact Finset.le_sup (f := fun n' => r₂ n' * s₂ k₁)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn₁))
  · have hcomp : aeval (fun i => aeval u (v i)) (h.poly n₂ k₂) =
        aeval u (aeval v (h.poly n₂ k₂)) := by
      change (aeval (fun i => aeval u (v i))) (h.poly n₂ k₂) =
        ((aeval u).comp (aeval v)) (h.poly n₂ k₂)
      congr 1
      exact algHom_ext fun i => by simp
    rw [hcomp, hvEq, huEq]
  · refine (totalDegree_aeval_le_mul u (bDeg₁ n k) huDeg (v i)).trans ?_
    refine Nat.mul_le_mul_right _ ((hvDeg i).trans ?_)
    refine le_trans ?_ (Finset.le_sup (f := fun k' =>
      (Finset.range (r₁ n * s₁ k + 1)).sup fun n' => bDeg₂ n' k')
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk₁)))
    exact Finset.le_sup (f := fun n' => bDeg₂ n' k₁)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn₁))
  · refine ⟨(cv i).comp (Circuit.pi cu), ?_, ?_⟩
    · rw [polynomial_comp_pi, hcvPoly i]
      have hfun : (fun j => (cu j).polynomial 0) = u := funext hcuPoly
      rw [hfun]
    · rw [Circuit.size_comp, Circuit.size_pi]
      refine Nat.add_le_add ?_ ?_
      · calc ∑ j : Fin (g.vars n₁), (cu j).size
            ≤ ∑ _j : Fin (g.vars n₁), bSize₁ n k := Finset.sum_le_sum fun j _ => hcuSize j
          _ = g.vars n₁ * bSize₁ n k := by simp
          _ ≤ bVars' n k * bSize₁ n k :=
              Nat.mul_le_mul_right _ (Finset.le_sup (f := g.vars)
                (Finset.mem_range.mpr (Nat.lt_succ_of_le hn₁)))
      · refine (hcvSize i).trans ?_
        refine le_trans ?_ (Finset.le_sup (f := fun k' =>
          (Finset.range (r₁ n * s₁ k + 1)).sup fun n' => bSize₂ n' k')
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hk₁)))
        exact Finset.le_sup (f := fun n' => bSize₂ n' k₁)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hn₁))

/-! ### Hierarchy properties of `VW[t]` and `VW_deg[t]` -/

/-- Every family in `VFPT` belongs to `VW[0]`. -/
theorem VFPT_subset_VW_zero : VFPT K ⊆ VW K 0 := by
  intro f hf
  obtain ⟨hfP, cf, hcfSize, hcfPoly⟩ := hf
  refine ⟨hfP, fun _ => 1, fun _ => 0, 0, fun _ => Circuit.wiring _ (fun _ => 0),
    PolynomiallyBounded.const 1, PolynomiallyBounded.const 0,
    (PolynomiallyBounded.const 0).mono_of_le (fun _ => by simp [unboundedSize]),
    (PolynomiallyBounded.const 1).mono_of_le (fun _ => by
      simpa [unboundedPolynomial] using totalDegree_X_le (R := K) (0 : Fin 1)),
    fun _ => by simp, fun _ => by simp [Circuit.weft], ?_⟩
  have hdegFpt : FptBounded (fun n k => (f.poly n k).totalDegree) := by
    obtain ⟨_, p, hp, hfp⟩ := hfP
    exact (FptBounded.of_poly_add hp).mono_of_le hfp
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun n k => (f.poly n k).totalDegree,
    fun n k => (cf n k).size, PolynomiallyBounded.const 0, hdegFpt, hcfSize, fun n k => ?_⟩
  refine ⟨0, le_rfl, 0, le_rfl, fun _ => f.poly n k, ?_, fun _ => le_rfl,
    fun _ => ⟨cf n k, hcfPoly n k, le_rfl⟩⟩
  change aeval (fun _ : Fin 1 => f.poly n k) (weightKBooleanSum 0 0 (X 0)) = f.poly n k
  have hw : weightKVectors 0 0 = Finset.univ := by
    ext e; simp [weightKVectors]
  have hsum : weightKBooleanSum (K := K) (n := 1) 0 0 (X 0) = X 0 := by
    rw [weightKBooleanSum, hw, Fintype.sum_unique, projection_X]
    rw [show (0 : Fin (1 + 0)) = Fin.castAdd 0 (0 : Fin 1) from rfl, booleanAssignment,
      Fin.append_left]
    rfl
  rw [hsum, aeval_X]

/-- `VW[t]` is closed downward under fpt-substitutions (for parameterized p-families). -/
theorem VW.of_isFptSubstitution {t : ℕ} {f g : ParamPolynomialFamily K} (hg : g ∈ VW K t)
    (hf : f.IsParamPFamily) (hfg : IsFptSubstitution f g) : f ∈ VW K t := by
  obtain ⟨hgP, p, q, d, c, hp, hq, hcSize, hcDeg, hcDepth, hcWeft, hgsub⟩ := hg
  exact ⟨hf, p, q, d, c, hp, hq, hcSize, hcDeg, hcDepth, hcWeft,
    hfg.trans hgP.1 hgsub⟩

/-- Monotonicity of the `VW`-hierarchy: `VW[t] ⊆ VW[t + 1]`. -/
theorem VW_subset_VW_succ (t : ℕ) : VW K t ⊆ VW K (t + 1) := by
  rintro f ⟨hfP, p, q, d, c, hp, hq, hcSize, hcDeg, hcDepth, hcWeft, hsub⟩
  exact ⟨hfP, p, q, d, c, hp, hq, hcSize, hcDeg, hcDepth,
    fun n => (hcWeft n).trans (Nat.le_succ t), hsub⟩

/-- Monotonicity of the degree-parameterized `VW`-hierarchy: `VW_deg[t] ⊆ VW_deg[t + 1]`. -/
theorem VWDeg_subset_VWDeg_succ (t : ℕ) : VWDeg K t ⊆ VWDeg K (t + 1) :=
  fun _ ⟨hvw, hdeg⟩ => ⟨VW_subset_VW_succ t hvw, hdeg⟩

/-- If `f` is `VW[t + 1]`-complete under fpt-substitutions and `f ∈ VW[t]`, then
`VW[t] = VW[t + 1]`. -/
theorem VW_eq_succ_of_complete {t : ℕ} {f : ParamPolynomialFamily K}
    (hcomp : IsVWCompleteSubst (t + 1) f) (hmem : f ∈ VW K t) :
    VW K t = VW K (t + 1) := by
  refine Set.Subset.antisymm (VW_subset_VW_succ t) fun g hg => ?_
  exact VW.of_isFptSubstitution hmem hg.1 (hcomp.2 g hg)

/-- If `f` is `VW_deg[t + 1]`-complete under fpt-substitutions and `f ∈ VW_deg[t]`, then
`VW_deg[t] = VW_deg[t + 1]`. -/
theorem VWDeg_eq_succ_of_complete_subst {t : ℕ} {f : ParamPolynomialFamily K}
    (hcomp : IsVWDegCompleteSubst (t + 1) f) (hmem : f ∈ VWDeg K t) :
    VWDeg K t = VWDeg K (t + 1) := by
  refine Set.Subset.antisymm (VWDeg_subset_VWDeg_succ t) fun g hg => ?_
  exact ⟨VW.of_isFptSubstitution hmem.1 hg.1.1 (hcomp.2 g hg), hg.2⟩

/-- If `f` is `VW_deg[t + 1]`-complete under fpt-projections and `f ∈ VW_deg[t]`, then
`VW_deg[t] = VW_deg[t + 1]`. -/
theorem VWDeg_eq_succ_of_complete_proj {t : ℕ} {f : ParamPolynomialFamily K}
    (hcomp : IsVWDegCompleteProj (t + 1) f) (hmem : f ∈ VWDeg K t) :
    VWDeg K t = VWDeg K (t + 1) := by
  refine Set.Subset.antisymm (VWDeg_subset_VWDeg_succ t) fun g hg => ?_
  exact ⟨VW.of_isFptSubstitution hmem.1 hg.1.1 (hcomp.2 g hg).to_isFptSubstitution, hg.2⟩

end ClosureProperties

/-! ### Strassen single-variable coefficient extraction -/

section StrassenExtraction

variable {K : Type u} [CommSemiring K]

/-- Coefficient of `X 0 ^ r` in `P : MvPolynomial (Fin (m + 1)) K`, viewed as a polynomial in the
remaining `m` variables `X 1, …, X m`. -/
@[expose] noncomputable def finSuccCoeff {m : ℕ} (r : ℕ) (P : MvPolynomial (Fin (m + 1)) K) :
    MvPolynomial (Fin m) K :=
  (MvPolynomial.finSuccEquiv K m P).coeff r

private theorem finSuccCoeff_add {m : ℕ} (r : ℕ) (P Q : MvPolynomial (Fin (m + 1)) K) :
    finSuccCoeff r (P + Q) = finSuccCoeff r P + finSuccCoeff r Q := by
  simp [finSuccCoeff]

private theorem finSuccCoeff_mul {m : ℕ} (r : ℕ) (P Q : MvPolynomial (Fin (m + 1)) K) :
    finSuccCoeff r (P * Q) =
      ∑ j ∈ Finset.range (r + 1), finSuccCoeff j P * finSuccCoeff (r - j) Q := by
  simp only [finSuccCoeff, map_mul, Polynomial.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => ((MvPolynomial.finSuccEquiv K m) P).coeff a *
      ((MvPolynomial.finSuccEquiv K m) Q).coeff b) r

private theorem finSuccCoeff_C {m : ℕ} (r : ℕ) (a : K) :
    finSuccCoeff (m := m) r (C a) = if r = 0 then C a else 0 := by
  rw [finSuccCoeff, finSuccEquiv_apply, eval₂Hom_C, RingHom.comp_apply, Polynomial.coeff_C]

private theorem finSuccCoeff_X_zero {m : ℕ} (r : ℕ) :
    finSuccCoeff (K := K) (m := m) r (X 0) = if r = 1 then 1 else 0 := by
  simp only [finSuccCoeff, finSuccEquiv_X_zero, Polynomial.coeff_X]
  split_ifs with h1 h2 <;> simp_all

private theorem finSuccCoeff_X_succ {m : ℕ} (r : ℕ) (i : Fin m) :
    finSuccCoeff (K := K) (m := m) r (X i.succ) = if r = 0 then X i else 0 := by
  simp only [finSuccCoeff, finSuccEquiv_X_succ, Polynomial.coeff_C]

/-- Helper: build a binary addition tree in a program for a `Fin len`-indexed family of wires. -/
private theorem append_sum_wires {m g : ℕ} (p : Program (arithSignature K) m g)
    (w0 : Wire m g) (hw0 : p.trace (arithInterpretationWith K C) X w0 = 0) :
    ∀ (len : ℕ) (ws : Fin len → Wire m g),
      ∃ (G : ℕ) (q : Program (arithSignature K) m G) (lift : Wire m g → Wire m G)
        (wOut : Wire m G),
        G ≤ g + len ∧
        (∀ u, q.trace (arithInterpretationWith K C) X (lift u) =
          p.trace (arithInterpretationWith K C) X u) ∧
        q.trace (arithInterpretationWith K C) X wOut =
          ∑ i : Fin len, p.trace (arithInterpretationWith K C) X (ws i) := by
  intro len
  induction len with
  | zero =>
    intro _
    exact ⟨g, p, id, w0, le_rfl, fun _ => rfl, by simp [hw0]⟩
  | succ k ih =>
    intro ws
    obtain ⟨G, q, lift, wPrev, hG, hlift, hwPrev⟩ := ih (fun i => ws i.castSucc)
    let lAdd : Line (arithSignature K) m G := ⟨.add, ![wPrev, lift (ws (Fin.last k))]⟩
    refine ⟨G + 1, q.gate lAdd, fun u => (lift u).castSucc, .gate (Fin.last G), by omega,
      fun u => by rw [Program.trace_gate_castSucc, hlift], ?_⟩
    rw [Program.trace_gate_last, Fin.sum_univ_castSucc]
    simp [lAdd, arithInterpretationWith, hwPrev, hlift]

/-- Strassen single-variable degree extraction: given an arithmetic circuit `c` on `m + 1`
variables computing `P(T, X_0, …, X_{m-1})` and a target degree `d`, for every `r ≤ d` there is
a circuit on `m` variables of size at most `c.size * (2 * (d + 1) ^ 2 + 1) + 2` computing
`finSuccCoeff r P`. -/
theorem exists_circuit_finSuccCoeff {m : ℕ} (c : Circuit (arithSignature K) (m + 1) 1) (d : ℕ) :
    ∀ r ≤ d, ∃ c' : Circuit (arithSignature K) m 1,
      c'.polynomial 0 = finSuccCoeff r (c.polynomial 0) ∧
      c'.size ≤ c.size * (2 * (d + 1) ^ 2 + 1) + 2 := by
  have hprog : ∀ {g : ℕ} (p : Program (arithSignature K) (m + 1) g),
      ∃ (G : ℕ) (q : Program (arithSignature K) m G)
        (w0 w1 : Wire m G) (φ : Wire (m + 1) g → Fin (d + 1) → Wire m G),
        q.trace (arithInterpretationWith K C) X w0 = 0 ∧
        q.trace (arithInterpretationWith K C) X w1 = 1 ∧
        (∀ w (r : Fin (d + 1)),
          q.trace (arithInterpretationWith K C) X (φ w r) =
            finSuccCoeff r.val (p.trace (arithInterpretationWith K C) X w)) ∧
        G ≤ g * (2 * (d + 1) ^ 2 + 1) + 2 := by
    intro g p
    induction p with
    | empty =>
      let q0 : Program (arithSignature K) m 0 := .empty
      let q1 := q0.gate ⟨.const 0, Fin.elim0⟩
      let q2 := q1.gate ⟨.const 1, Fin.elim0⟩
      let w0 : Wire m 2 := .gate 0
      let w1 : Wire m 2 := .gate 1
      have hw0 : q2.trace (arithInterpretationWith K C) X w0 = 0 := by
        change q2.trace (arithInterpretationWith K C) X (Wire.gate (Fin.last 0)).castSucc = 0
        rw [Program.trace_gate_castSucc, Program.trace_gate_last]
        simp [arithInterpretationWith]
      have hw1 : q2.trace (arithInterpretationWith K C) X w1 = 1 := by
        change q2.trace (arithInterpretationWith K C) X (Wire.gate (Fin.last 1)) = 1
        rw [Program.trace_gate_last]
        simp [arithInterpretationWith]
      let φ : Wire (m + 1) 0 → Fin (d + 1) → Wire m 2 := fun w r =>
        match w with
        | .input i =>
            Fin.cases (if r.val = 1 then w1 else w0) (fun j => if r.val = 0 then .input j else w0) i
        | .gate j => j.elim0
      refine ⟨2, q2, w0, w1, φ, hw0, hw1, fun w r => ?_, by simp⟩
      cases w with
      | gate j => exact j.elim0
      | input i =>
        induction i using Fin.cases with
        | zero =>
          simp only [φ, Fin.cases_zero, Program.trace_input, finSuccCoeff_X_zero]
          split_ifs <;> simp [hw0, hw1]
        | succ j =>
          simp only [φ, Fin.cases_succ, Program.trace_input, finSuccCoeff_X_succ]
          split_ifs <;> simp [hw0]
    | @gate k p line ih =>
      obtain ⟨G, q, w0, w1, φ, hw0, hw1, hφ, hG⟩ := ih
      have hstep : ∃ (G' : ℕ) (q' : Program (arithSignature K) m G')
          (lift : Wire m G → Wire m G') (wNew : Fin (d + 1) → Wire m G'),
          G' ≤ G + (2 * (d + 1) ^ 2 + 1) ∧
          (∀ u, q'.trace (arithInterpretationWith K C) X (lift u) =
            q.trace (arithInterpretationWith K C) X u) ∧
          (∀ r : Fin (d + 1),
            q'.trace (arithInterpretationWith K C) X (wNew r) =
              finSuccCoeff r.val
                ((p.gate line).trace (arithInterpretationWith K C) X (.gate (Fin.last k)))) := by
        rcases line with ⟨op, wires⟩
        cases op with
        | const a =>
          let lC : Line (arithSignature K) m G := ⟨.const a, Fin.elim0⟩
          refine ⟨G + 1, q.gate lC, Wire.castSucc,
            fun r => if r.val = 0 then .gate (Fin.last G) else w0.castSucc,
            by omega, fun u => Program.trace_gate_castSucc _ _ _ _ _, fun r => ?_⟩
          rw [Program.trace_gate_last]
          simp only [arithInterpretationWith, finSuccCoeff_C]
          split_ifs with hr
          · rw [Program.trace_gate_last]
            rfl
          · rw [Program.trace_gate_castSucc, hw0]
        | add =>
          have hAdd : ∀ (len : ℕ), len ≤ d + 1 →
              ∃ (G' : ℕ) (q' : Program (arithSignature K) m G')
                (lift : Wire m G → Wire m G') (wNew : Fin len → Wire m G'),
                G' ≤ G + len ∧
                (∀ u, q'.trace (arithInterpretationWith K C) X (lift u) =
                  q.trace (arithInterpretationWith K C) X u) ∧
                (∀ r : Fin len,
                  q'.trace (arithInterpretationWith K C) X (wNew r) =
                    finSuccCoeff r.val
                      (p.trace (arithInterpretationWith K C) X (wires 0) +
                        p.trace (arithInterpretationWith K C) X (wires 1))) := by
            intro len
            induction len with
            | zero =>
              intro _
              exact ⟨G, q, id, Fin.elim0, le_rfl, fun _ => rfl, fun r => r.elim0⟩
            | succ l ihl =>
              intro hle
              obtain ⟨G₁, q₁, lift₁, wPrev, hG₁, hlift₁, hwPrev⟩ := ihl (by omega)
              let rLast : Fin (d + 1) := ⟨l, by omega⟩
              let lAdd : Line (arithSignature K) m G₁ :=
                ⟨.add, ![lift₁ (φ (wires 0) rLast), lift₁ (φ (wires 1) rLast)]⟩
              refine ⟨G₁ + 1, q₁.gate lAdd, fun u => (lift₁ u).castSucc,
                Fin.snoc (fun i => (wPrev i).castSucc) (.gate (Fin.last G₁)),
                by omega, fun u => by rw [Program.trace_gate_castSucc, hlift₁], fun r => ?_⟩
              induction r using Fin.lastCases with
              | last =>
                simp only [Fin.snoc_last, Program.trace_gate_last, lAdd, arithInterpretationWith,
                  Matrix.cons_val_zero, Matrix.cons_val_one, hlift₁, hφ, finSuccCoeff_add]
                rfl
              | cast j =>
                simp only [Fin.snoc_castSucc, Program.trace_gate_castSucc]
                exact hwPrev j
          obtain ⟨G', q', lift, wNew, hG', hlift, hwNew⟩ := hAdd (d + 1) le_rfl
          refine ⟨G', q', lift, wNew, by nlinarith, hlift, fun r => ?_⟩
          rw [Program.trace_gate_last]
          simpa [arithInterpretationWith] using hwNew r
        | mul =>
          have hMul : ∀ (len : ℕ), len ≤ d + 1 →
              ∃ (G' : ℕ) (q' : Program (arithSignature K) m G')
                (lift : Wire m G → Wire m G') (wNew : Fin len → Wire m G'),
                G' ≤ G + len * (2 * (d + 1)) ∧
                (∀ u, q'.trace (arithInterpretationWith K C) X (lift u) =
                  q.trace (arithInterpretationWith K C) X u) ∧
                (∀ r : Fin len,
                  q'.trace (arithInterpretationWith K C) X (wNew r) =
                    finSuccCoeff r.val
                      (p.trace (arithInterpretationWith K C) X (wires 0) *
                        p.trace (arithInterpretationWith K C) X (wires 1))) := by
            intro len
            induction len with
            | zero =>
              intro _
              exact ⟨G, q, id, Fin.elim0, by simp, fun _ => rfl, fun r => r.elim0⟩
            | succ l ihl =>
              intro hle
              obtain ⟨G₁, q₁, lift₁, wPrev, hG₁, hlift₁, hwPrev⟩ := ihl (by omega)
              have hProds : ∀ (t : ℕ), t ≤ l + 1 →
                  ∃ (G₂ : ℕ) (q₂ : Program (arithSignature K) m G₂)
                    (lift₂ : Wire m G₁ → Wire m G₂) (prods : Fin t → Wire m G₂),
                    G₂ ≤ G₁ + t ∧
                    (∀ u, q₂.trace (arithInterpretationWith K C) X (lift₂ u) =
                      q₁.trace (arithInterpretationWith K C) X u) ∧
                    (∀ j : Fin t,
                      q₂.trace (arithInterpretationWith K C) X (prods j) =
                        finSuccCoeff j.val (p.trace (arithInterpretationWith K C) X (wires 0)) *
                          finSuccCoeff (l - j.val)
                            (p.trace (arithInterpretationWith K C) X (wires 1))) := by
                intro t
                induction t with
                | zero =>
                  intro _
                  exact ⟨G₁, q₁, id, Fin.elim0, le_rfl, fun _ => rfl, fun j => j.elim0⟩
                | succ s ihs =>
                  intro hs
                  obtain ⟨Ga, qa, lifta, prodsA, hGa, hlifta, hprodsA⟩ := ihs (by omega)
                  let jFin : Fin (d + 1) := ⟨s, by omega⟩
                  let kFin : Fin (d + 1) := ⟨l - s, by omega⟩
                  let lMul : Line (arithSignature K) m Ga :=
                    ⟨.mul, ![lifta (lift₁ (φ (wires 0) jFin)), lifta (lift₁ (φ (wires 1) kFin))]⟩
                  refine ⟨Ga + 1, qa.gate lMul, fun u => (lifta u).castSucc,
                    Fin.snoc (fun i => (prodsA i).castSucc) (.gate (Fin.last Ga)),
                    by omega, fun u => by rw [Program.trace_gate_castSucc, hlifta], fun j => ?_⟩
                  induction j using Fin.lastCases with
                  | last =>
                    simp only [Fin.snoc_last, Program.trace_gate_last, lMul,
                      arithInterpretationWith, Matrix.cons_val_zero, Matrix.cons_val_one,
                      hlifta, hlift₁, hφ]
                    rfl
                  | cast j' =>
                    simp only [Fin.snoc_castSucc, Program.trace_gate_castSucc]
                    exact hprodsA j'
              obtain ⟨G₂, q₂, lift₂, prods, hG₂, hlift₂, hprods⟩ := hProds (l + 1) le_rfl
              obtain ⟨G₃, q₃, lift₃, wSum, hG₃, hlift₃, hwSum⟩ :=
                append_sum_wires q₂ (lift₂ (lift₁ w0))
                  (by rw [hlift₂, hlift₁, hw0]) (l + 1) prods
              refine ⟨G₃, q₃, fun u => lift₃ (lift₂ (lift₁ u)),
                Fin.snoc (fun i => lift₃ (lift₂ (wPrev i))) wSum, ?_,
                fun u => by rw [hlift₃, hlift₂, hlift₁], fun r => ?_⟩
              · have : (l + 1) * (2 * (d + 1)) = l * (2 * (d + 1)) + 2 * (d + 1) := by ring
                omega
              · induction r using Fin.lastCases with
                | last =>
                  simp only [Fin.snoc_last, hwSum, Fin.val_last, finSuccCoeff_mul]
                  rw [← Fin.sum_univ_eq_sum_range]
                  exact Finset.sum_congr rfl fun j _ => hprods j
                | cast j =>
                  simp only [Fin.snoc_castSucc, hlift₃, hlift₂]
                  exact hwPrev j
          obtain ⟨G', q', lift, wNew, hG', hlift, hwNew⟩ := hMul (d + 1) le_rfl
          refine ⟨G', q', lift, wNew, ?_, hlift, fun r => ?_⟩
          · have : (d + 1) * (2 * (d + 1)) = 2 * (d + 1) ^ 2 := by ring
            omega
          · rw [Program.trace_gate_last]
            simpa [arithInterpretationWith] using hwNew r
      obtain ⟨G', q', lift, wNew, hG', hlift, hwNew⟩ := hstep
      let φ' : Wire (m + 1) (k + 1) → Fin (d + 1) → Wire m G' := fun w r =>
        match w with
        | .input i => lift (φ (.input i) r)
        | .gate j =>
            if hjl : j = Fin.last k then wNew r
            else lift (φ (.gate ⟨j.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
              (fun h => hjl (Fin.ext h))⟩) r)
      refine ⟨G', q', lift w0, lift w1, φ',
        by rw [hlift, hw0], by rw [hlift, hw1], fun w r => ?_, ?_⟩
      · cases w with
        | input i =>
          simp only [φ', hlift, hφ, Program.trace_input]
        | gate j =>
          induction j using Fin.lastCases with
          | last =>
            simp only [φ', ↓reduceDIte]
            exact hwNew r
          | cast j' =>
            have hne : j'.castSucc ≠ Fin.last k := Fin.castSucc_ne_last j'
            simp only [φ', hne, ↓reduceDIte, hlift, hφ]
            have hcs : (p.gate line).trace (arithInterpretationWith K C) X (Wire.gate j'.castSucc) =
                p.trace (arithInterpretationWith K C) X (Wire.gate j') :=
              Program.trace_gate_castSucc p line (arithInterpretationWith K C) X (Wire.gate j')
            rw [hcs]
            rfl
      · have : (k + 1) * (2 * (d + 1) ^ 2 + 1) =
            k * (2 * (d + 1) ^ 2 + 1) + (2 * (d + 1) ^ 2 + 1) := by ring
        omega
  intro r hr
  obtain ⟨G, q, _, _, φ, _, _, hφ, hG⟩ := hprog c.program
  refine ⟨⟨q, fun _ => φ (c.outputs 0) ⟨r, Nat.lt_succ_of_le hr⟩⟩, ?_, hG⟩
  simpa [Circuit.polynomial, Circuit.eval] using hφ (c.outputs 0) ⟨r, Nat.lt_succ_of_le hr⟩

end StrassenExtraction

/-! ### Simulating unbounded-fan-in circuits by binary arithmetic circuits -/

section UnboundedSimulation

variable {K : Type u} [CommRing K]

/-- Helper: combine a `Fin len` vector of wires with binary `+` or `*` gates in `≤ len` gates. -/
private theorem append_fold_binop {m g : ℕ} (p : Program (arithSignature K) m g)
    (op : ArithOp K) (wNeutral : Wire m g) :
    ∀ (len : ℕ) (ws : Fin len → Wire m g),
      ∃ (G : ℕ) (q : Program (arithSignature K) m G) (lift : Wire m g → Wire m G)
        (wOut : Wire m G),
        G ≤ g + len ∧
        (∀ u, q.trace (arithInterpretationWith K C) X (lift u) =
          p.trace (arithInterpretationWith K C) X u) ∧
        (op = .add → p.trace (arithInterpretationWith K C) X wNeutral = 0 →
          q.trace (arithInterpretationWith K C) X wOut =
            ∑ i : Fin len, p.trace (arithInterpretationWith K C) X (ws i)) ∧
        (op = .mul → p.trace (arithInterpretationWith K C) X wNeutral = 1 →
          q.trace (arithInterpretationWith K C) X wOut =
            ∏ i : Fin len, p.trace (arithInterpretationWith K C) X (ws i)) := by
  intro len
  induction len with
  | zero =>
    intro _
    exact ⟨g, p, id, wNeutral, le_rfl, fun _ => rfl,
      fun _ h0 => by simp [h0], fun _ h1 => by simp [h1]⟩
  | succ k ih =>
    intro ws
    obtain ⟨G, q, lift, wPrev, hG, hlift, hAdd, hMul⟩ := ih (fun i => ws i.castSucc)
    cases op with
    | add =>
      let l : Line (arithSignature K) m G := ⟨.add, ![wPrev, lift (ws (Fin.last k))]⟩
      refine ⟨G + 1, q.gate l, fun u => (lift u).castSucc, .gate (Fin.last G), by omega,
        fun u => by rw [Program.trace_gate_castSucc, hlift],
        fun _ h0 => by
          rw [Program.trace_gate_last, Fin.sum_univ_castSucc]
          simp [l, arithInterpretationWith, hAdd rfl h0, hlift],
        (fun h => by cases h)⟩
    | mul =>
      let l : Line (arithSignature K) m G := ⟨.mul, ![wPrev, lift (ws (Fin.last k))]⟩
      refine ⟨G + 1, q.gate l, fun u => (lift u).castSucc, .gate (Fin.last G), by omega,
        fun u => by rw [Program.trace_gate_castSucc, hlift],
        (fun h => by cases h),
        fun _ h1 => by
          rw [Program.trace_gate_last, Fin.prod_univ_castSucc]
          simp [l, arithInterpretationWith, hMul rfl h1, hlift]⟩
    | const a =>
      exact ⟨g, p, id, wNeutral, by omega, fun _ => rfl,
        (fun h => by cases h), (fun h => by cases h)⟩

/-- Every unbounded-fan-in arithmetic circuit `c` can be simulated by a standard binary arithmetic
circuit of size at most `unboundedSize c + 2`. -/
theorem exists_binary_circuit_of_unbounded {m : ℕ}
    (c : Circuit (unboundedArithSignature K) m 1) :
    ∃ d : Circuit (arithSignature K) m 1,
      d.polynomial 0 = unboundedPolynomial c 0 ∧ d.size ≤ unboundedSize c + 2 := by
  have hprog : ∀ {g : ℕ} (p : Program (unboundedArithSignature K) m g),
      ∃ (G : ℕ) (q : Program (arithSignature K) m G)
        (w0 w1 : Wire m G) (φ : Wire m g → Wire m G),
        q.trace (arithInterpretationWith K C) X w0 = 0 ∧
        q.trace (arithInterpretationWith K C) X w1 = 1 ∧
        (∀ w, q.trace (arithInterpretationWith K C) X (φ w) =
          p.trace (unboundedArithInterpWith C) X w) ∧
        G ≤ (∑ idx : Fin g, ((p.lines idx).op.arity + 1)) + 2 := by
    intro g p
    induction p with
    | empty =>
      let q0 : Program (arithSignature K) m 0 := .empty
      let q1 := q0.gate ⟨.const 0, Fin.elim0⟩
      let q2 := q1.gate ⟨.const 1, Fin.elim0⟩
      refine ⟨2, q2, .gate 0, .gate 1,
        fun w => match w with | .input i => .input i | .gate j => j.elim0, ?_, ?_,
        fun w => by cases w with | input i => simp | gate j => exact j.elim0, by simp⟩
      · change q2.trace (arithInterpretationWith K C) X (Wire.gate (Fin.last 0)).castSucc = 0
        rw [Program.trace_gate_castSucc, Program.trace_gate_last]
        simp [arithInterpretationWith]
      · change q2.trace (arithInterpretationWith K C) X (Wire.gate (Fin.last 1)) = 1
        rw [Program.trace_gate_last]
        simp [arithInterpretationWith]
    | @gate k p line ih =>
      obtain ⟨G, q, w0, w1, φ, hw0, hw1, hφ, hG⟩ := ih
      have hstep : ∃ (G' : ℕ) (q' : Program (arithSignature K) m G')
          (lift : Wire m G → Wire m G') (wOut : Wire m G'),
          G' ≤ G + (line.op.arity + 1) ∧
          (∀ u, q'.trace (arithInterpretationWith K C) X (lift u) =
            q.trace (arithInterpretationWith K C) X u) ∧
          q'.trace (arithInterpretationWith K C) X wOut =
            (p.gate line).trace (unboundedArithInterpWith C) X (.gate (Fin.last k)) := by
        rcases line with ⟨op, wires⟩
        cases op with
        | const a =>
          let lC : Line (arithSignature K) m G := ⟨.const a, Fin.elim0⟩
          refine ⟨G + 1, q.gate lC, Wire.castSucc, .gate (Fin.last G),
            by simp [UnboundedArithOp.arity],
            fun u => Program.trace_gate_castSucc _ _ _ _ _, ?_⟩
          rw [Program.trace_gate_last, Program.trace_gate_last]
          rfl
        | add a =>
          obtain ⟨G', q', lift, wOut, hG', hlift, hAdd, _⟩ :=
            append_fold_binop q .add w0 a (fun i => φ (wires i))
          refine ⟨G', q', lift, wOut, by simp [UnboundedArithOp.arity]; omega, hlift, ?_⟩
          rw [hAdd rfl hw0, Program.trace_gate_last]
          simp [unboundedArithInterpWith, hφ]
        | mul a =>
          obtain ⟨G', q', lift, wOut, hG', hlift, _, hMul⟩ :=
            append_fold_binop q .mul w1 a (fun i => φ (wires i))
          refine ⟨G', q', lift, wOut, by simp [UnboundedArithOp.arity]; omega, hlift, ?_⟩
          rw [hMul rfl hw1, Program.trace_gate_last]
          simp [unboundedArithInterpWith, hφ]
      obtain ⟨G', q', lift, wOut, hG', hlift, hwOut⟩ := hstep
      let φ' : Wire m (k + 1) → Wire m G' := fun w =>
        match w with
        | .input i => lift (φ (.input i))
        | .gate j =>
            if hjl : j = Fin.last k then wOut
            else lift (φ (.gate ⟨j.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
              (fun h => hjl (Fin.ext h))⟩))
      refine ⟨G', q', lift w0, lift w1, φ',
        by rw [hlift, hw0], by rw [hlift, hw1], fun w => ?_, ?_⟩
      · cases w with
        | input i => simp [φ', hlift, hφ]
        | gate j =>
          induction j using Fin.lastCases with
          | last => simpa [φ'] using hwOut
          | cast j' =>
            have hne : j'.castSucc ≠ Fin.last k := Fin.castSucc_ne_last j'
            simp only [φ', hne, ↓reduceDIte, hlift, hφ]
            have hcs : (p.gate line).trace (unboundedArithInterpWith C) X (Wire.gate j'.castSucc) =
                p.trace (unboundedArithInterpWith C) X (Wire.gate j') :=
              Program.trace_gate_castSucc p line (unboundedArithInterpWith C) X (Wire.gate j')
            rw [hcs]
            rfl
      · rw [Fin.sum_univ_castSucc]
        simp only [Program.lines_gate_castSucc, Program.lines_gate_last, Line.mapWires_op]
        omega
  obtain ⟨G, q, _, _, φ, _, _, hφ, hG⟩ := hprog c.program
  refine ⟨⟨q, fun _ => φ (c.outputs 0)⟩, ?_, hG⟩
  simpa [Circuit.polynomial, Circuit.eval, unboundedPolynomial] using hφ (c.outputs 0)

end UnboundedSimulation

/-! ### Collapse of the `VW`-hierarchy under `VNP ⊆ VP` -/

section CollapseTheorem

variable {K : Type u} [CommRing K]

/-- Weight-tagging multiplier `∏_{j : Fin q} (T * Y_j + 1 - Y_j)` on `(p + 1) + q` variables,
where `T = X 0` and `Y_j = X ((p + 1) + j)`. -/
private noncomputable def weightTagPoly (p q : ℕ) : MvPolynomial (Fin ((p + 1) + q)) K :=
  ∏ j : Fin q,
    (X (Fin.castAdd q (0 : Fin (p + 1))) * X (Fin.natAdd (p + 1) j) +
      1 - X (Fin.natAdd (p + 1) j))

/-- Shift variables of `Fin (p + q)` into `Fin ((p + 1) + q)` by inserting `T` at index `0`. -/
private def shiftVarMap (p q : ℕ) : Fin (p + q) → Fin ((p + 1) + q) :=
  Fin.addCases (fun i => Fin.castAdd q i.succ) (fun j => Fin.natAdd (p + 1) j)

/-- Helper: substituting `e : Fin q → Bool` into `weightTagPoly p q` produces `X 0 ^ (weight e)`. -/
private theorem projection_weightTagPoly (p q : ℕ) (e : Fin q → Bool) :
    projection (booleanAssignment (n := p + 1) e) (weightTagPoly (K := K) p q) =
      X (0 : Fin (p + 1)) ^ (Finset.univ.filter fun j => e j = true).card := by
  unfold weightTagPoly
  rw [map_prod]
  have hterm : ∀ j : Fin q,
      projection (K := K) (booleanAssignment (n := p + 1) e)
        (X (Fin.castAdd q (0 : Fin (p + 1))) * X (Fin.natAdd (p + 1) j) +
          1 - X (Fin.natAdd (p + 1) j)) =
      if e j = true then X (0 : Fin (p + 1)) else 1 := fun j => by
    rw [map_sub, map_add, map_mul, map_one, projection_X, projection_X]
    simp only [booleanAssignment, Fin.append_left, Fin.append_right, Sum.elim_inl, Sum.elim_inr]
    cases hej : e j <;> simp
  rw [Finset.prod_congr rfl fun j _ => hterm j, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const]

/-- Helper: substituting `e : Fin q → Bool` into `rename (shiftVarMap p q) P` lifts
`projection (booleanAssignment e) P` into `Fin (p + 1)` via `Fin.succ`. -/
private theorem projection_rename_shiftVarMap {p q : ℕ} (e : Fin q → Bool)
    (P : MvPolynomial (Fin (p + q)) K) :
    projection (booleanAssignment (n := p + 1) e) (rename (shiftVarMap p q) P) =
      rename Fin.succ (projection (booleanAssignment (n := p) e) P) := by
  change ((projection (booleanAssignment e)).comp (rename (shiftVarMap p q))) P =
    ((rename Fin.succ).comp (projection (booleanAssignment e))) P
  congr 1
  apply algHom_ext
  intro idx
  induction idx using Fin.addCases with
  | left i =>
    simp [shiftVarMap, booleanAssignment]
  | right j =>
    cases e j <;> simp [shiftVarMap, booleanAssignment]

/-- Extracting the `[T^k]` coefficient from `booleanSum q (rename shiftVarMap P * weightTagPoly)`
recovers `weightKBooleanSum q k P` identically! -/
private theorem finSuccCoeff_booleanSum_weightTag {p q : ℕ} (k : ℕ)
    (P : MvPolynomial (Fin (p + q)) K) :
    finSuccCoeff k
      (booleanSum q (rename (shiftVarMap p q) P * weightTagPoly (K := K) p q)) =
      weightKBooleanSum q k P := by
  classical
  rw [booleanSum, finSuccCoeff, map_sum, ← Polynomial.lcoeff_apply, map_sum]
  have hterm : ∀ e : Fin q → Bool,
      Polynomial.lcoeff (MvPolynomial (Fin p) K) k
        ((MvPolynomial.finSuccEquiv K p)
          (projection (booleanAssignment e)
            (rename (shiftVarMap p q) P * weightTagPoly (K := K) p q))) =
      if (Finset.univ.filter fun j => e j = true).card = k then
        projection (booleanAssignment e) P
      else 0 := fun e => by
    rw [Polynomial.lcoeff_apply, map_mul, projection_rename_shiftVarMap, projection_weightTagPoly,
      map_mul, map_pow, finSuccEquiv_X_zero]
    have hC : MvPolynomial.finSuccEquiv K p (rename Fin.succ (projection (booleanAssignment e) P)) =
        Polynomial.C (projection (booleanAssignment e) P) := by
      change ((MvPolynomial.finSuccEquiv K p).toAlgHom.comp (rename Fin.succ))
          (projection (booleanAssignment e) P) =
        (Polynomial.CAlgHom (R := K) (A := MvPolynomial (Fin p) K))
          (projection (booleanAssignment e) P)
      congr 1
      apply algHom_ext
      intro i
      simp [finSuccEquiv_X_succ]
    rw [hC, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h1 h2 <;> simp_all
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rfl

/-- **Collapse Theorem (general `t`)**: over every commutative ring `K`, if `VNP K ⊆ VP K`
(in particular if `VP K = VNP K`), then `VFPT K = VW K t` for every `t : ℕ`. -/
theorem VFPT_eq_VW_of_VNP_subset_VP (hCollapse : VNP K ⊆ VP K) (t : ℕ) :
    VFPT K = VW K t := by
  classical
  refine Set.Subset.antisymm ?_ ?_
  · refine VFPT_subset_VW_zero.trans ?_
    induction t with
    | zero => exact Set.Subset.rfl
    | succ t ih => exact ih.trans (VW_subset_VW_succ t)
  · rintro f ⟨hfP, p, q, d, c, hp, hq, hcSize, hcDeg, hcDepth, hcWeft, hsubst⟩
    let G : PolynomialFamily K :=
      { vars := fun n => (p n + 1) + q n
        poly := fun n =>
          rename (shiftVarMap (p n) (q n)) (unboundedPolynomial (c n) 0) *
            weightTagPoly (K := K) (p n) (q n) }
    let F : PolynomialFamily K :=
      { vars := fun n => p n + 1
        poly := fun n => booleanSum (q n) (G.poly n) }
    have hG_VP : G ∈ VP K := by
      have hGvars : PolynomiallyBounded G.vars := by
        change PolynomiallyBounded (fun n => (p n + 1) + q n)
        exact (hp.add (PolynomiallyBounded.const 1)).add hq
      have hGdeg : PolynomiallyBounded (fun n => (G.poly n).totalDegree) := by
        have hpoly : PolynomiallyBounded
            (fun n => (unboundedPolynomial (c n) 0).totalDegree + 2 * q n) := by
          fun_prop
        refine hpoly.mono_of_le fun n => ?_
        dsimp only
        refine (totalDegree_mul _ _).trans ?_
        have h1 : (rename (shiftVarMap (p n) (q n)) (unboundedPolynomial (c n) 0)).totalDegree ≤
            (unboundedPolynomial (c n) 0).totalDegree := by
          have : rename (shiftVarMap (p n) (q n)) (unboundedPolynomial (c n) 0) =
              projection (fun i => Sum.inl (shiftVarMap (p n) (q n) i))
                (unboundedPolynomial (c n) 0) := by
            congr 1; apply algHom_ext; intro i; simp
          rw [this]
          exact totalDegree_projection_le _ _
        have h2 : (weightTagPoly (K := K) (p n) (q n)).totalDegree ≤ 2 * q n := by
          unfold weightTagPoly
          refine (totalDegree_finsetProd _ _).trans ?_
          calc ∑ j : Fin (q n), _
              ≤ ∑ _j : Fin (q n), 2 := Finset.sum_le_sum fun j _ => by
                rw [sub_eq_add_neg]
                refine (totalDegree_add _ _).trans (max_le ?_ ?_)
                · refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
                  refine (totalDegree_mul _ _).trans ?_
                  have hx1 := totalDegree_X_le (R := K) (Fin.castAdd (q n) (0 : Fin (p n + 1)))
                  have hx2 := totalDegree_X_le (R := K) (Fin.natAdd (p n + 1) j)
                  omega
                · rw [show (-X (Fin.natAdd (p n + 1) j) :
                      MvPolynomial (Fin ((p n + 1) + q n)) K) =
                      C (-1 : K) * X (Fin.natAdd (p n + 1) j) by simp]
                  refine (totalDegree_mul _ _).trans ?_
                  have hx := totalDegree_X_le (R := K) (Fin.natAdd (p n + 1) j)
                  rw [totalDegree_C]
                  omega
            _ = q n * 2 := by simp
            _ = 2 * q n := mul_comm _ _
        omega
      have hGcw : ∀ n, ComputedWithin (G.poly n)
          ((5 * (unboundedSize (c n) + 2 + (p n + q n))) + (14 * q n + 1) + 1) := by
        intro n
        obtain ⟨dc, hdcPoly, hdcSize⟩ := exists_binary_circuit_of_unbounded (c n)
        have hbase : ComputedWithin (unboundedPolynomial (c n) 0)
            (unboundedSize (c n) + 2 + (p n + q n)) :=
          ⟨p n + q n, id, dc, by omega, by rw [rename_id, AlgHom.id_apply, hdcPoly]⟩
        have hren : ComputedWithin
            (rename (shiftVarMap (p n) (q n)) (unboundedPolynomial (c n) 0))
            (5 * (unboundedSize (c n) + 2 + (p n + q n))) := by
          have hpr : IsProjection
              (rename (shiftVarMap (p n) (q n)) (unboundedPolynomial (c n) 0))
              (unboundedPolynomial (c n) 0) := by
            refine ⟨fun i => Sum.inl (shiftVarMap (p n) (q n) i), ?_⟩
            change (projection _) _ = (rename _) _
            congr 1; apply algHom_ext; intro i; simp
          exact hbase.of_isAffineProjection hpr.isAffineProjection
        have htag : ComputedWithin (weightTagPoly (K := K) (p n) (q n)) (14 * q n + 1) := by
          unfold weightTagPoly
          have hfac : ∀ j ∈ (Finset.univ : Finset (Fin (q n))),
              ComputedWithin
                (X (Fin.castAdd (q n) (0 : Fin (p n + 1))) * X (Fin.natAdd (p n + 1) j) +
                  1 - X (Fin.natAdd (p n + 1) j) :
                    MvPolynomial (Fin ((p n + 1) + q n)) K) 13 := by
            intro j _
            have hmul : ComputedWithin
                (X (Fin.castAdd (q n) (0 : Fin (p n + 1))) * X (Fin.natAdd (p n + 1) j) :
                  MvPolynomial (Fin ((p n + 1) + q n)) K) 3 :=
              (computedWithin_X _).mul (computedWithin_X _)
            have hadd1 : ComputedWithin
                (X (Fin.castAdd (q n) (0 : Fin (p n + 1))) * X (Fin.natAdd (p n + 1) j) + 1 :
                  MvPolynomial (Fin ((p n + 1) + q n)) K) 5 := by
              rw [← map_one (C : K →+* MvPolynomial (Fin ((p n + 1) + q n)) K)]
              exact hmul.add (computedWithin_C 1)
            have hneg : ComputedWithin
                (-X (Fin.natAdd (p n + 1) j) : MvPolynomial (Fin ((p n + 1) + q n)) K) 3 := by
              rw [show (-X (Fin.natAdd (p n + 1) j) : MvPolynomial (Fin ((p n + 1) + q n)) K) =
                  C (-1 : K) * X (Fin.natAdd (p n + 1) j) by simp]
              exact (computedWithin_C (-1)).mul (computedWithin_X _)
            rw [sub_eq_add_neg]
            exact (hadd1.add hneg).mono (by omega)
          refine (ComputedWithin.prod Finset.univ hfac).mono ?_
          simp only [Finset.card_univ, Fintype.card_fin]
          omega
        exact hren.mul htag
      have hGcirc : ∀ n, ∃ circ : Circuit (arithSignature K) (G.vars n) 1,
          circ.polynomial 0 = G.poly n ∧
          circ.size ≤
            5 * (unboundedSize (c n) + 2 + (p n + q n)) + (14 * q n + 1) + 1 + G.vars n := by
        intro n
        obtain ⟨k, φ, ck, hk, hpoly⟩ := hGcw n
        refine ⟨ck.comp (Circuit.wiring _ φ), ?_, ?_⟩
        · rw [Circuit.polynomial, Circuit.eval_comp]
          have heq : (ck.eval (arithInterpretationWith K C)
              ((Circuit.wiring (arithSignature K) φ).eval (arithInterpretationWith K C) X)) 0 =
              rename φ (ck.polynomial 0) := by
            rw [rename_eq_aeval, Circuit.aeval_polynomial_mvPolynomial]
            congr 1
          rw [heq, hpoly]
        · rw [Circuit.size_comp, Circuit.size_wiring]
          omega
      choose cG hcGPoly hcGSize using hGcirc
      refine ⟨⟨hGvars, hGdeg⟩, cG, ?_, hcGPoly⟩
      have hpoly : PolynomiallyBounded
          (fun n => 5 * (unboundedSize (c n) + 2 + (p n + q n)) + (14 * q n + 1) + 1 +
            ((p n + 1) + q n)) := by
        fun_prop
      exact hpoly.mono_of_le hcGSize
    have hF_VNP : F ∈ VNP K := ⟨q, G.poly, hG_VP, fun _ => rfl⟩
    have hF_VP : F ∈ VP K := hCollapse hF_VNP
    obtain ⟨_, cF, hcFSize, hcFPoly⟩ := hF_VP
    let gFam : ParamPolynomialFamily K :=
      weightKSumFamily p q fun n => unboundedPolynomial (c n) 0
    have hgP : gFam.IsParamPFamily := by
      refine ⟨hp, fun m => (Finset.range (m + 1)).sup
          (fun n => (unboundedPolynomial (c n) 0).totalDegree), ?_, fun n k => ?_⟩
      · obtain ⟨C₀, D₀, hCD⟩ := polynomiallyBounded_iff_le.1 hcDeg
        refine PolynomiallyBounded.of_forall_le C₀ D₀ fun m => Finset.sup_le fun i hi => ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact (hCD i).trans (Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_left (by omega) D₀))
      · refine (totalDegree_finsetSum_le fun e _ => totalDegree_projection_le _ _).trans ?_
        exact Finset.le_sup (f := fun i => (unboundedPolynomial (c i) 0).totalDegree)
          (Finset.mem_range.mpr (by omega))
    have hgCirc : ∀ n k, ∃ circ : Circuit (arithSignature K) (p n) 1,
        circ.polynomial 0 = gFam.poly n k ∧
        circ.size ≤ (cF n).size * (2 * (q n + 1) ^ 2 + 1) + 2 := by
      intro n k
      by_cases hk : k ≤ q n
      · obtain ⟨c', hc'Poly, hc'Size⟩ :=
          exists_circuit_finSuccCoeff (m := p n) (cF n) (q n) k hk
        refine ⟨c', ?_, hc'Size⟩
        rw [hc'Poly, hcFPoly n]
        exact finSuccCoeff_booleanSum_weightTag k (unboundedPolynomial (c n) 0)
      · refine ⟨Circuit.oneGate (.const 0) Fin.elim0, ?_, by simp⟩
        simp only [Circuit.polynomial, Circuit.eval_oneGate, arithInterpretationWith, map_zero,
          gFam, weightKSumFamily]
        symm
        unfold weightKBooleanSum
        refine Finset.sum_eq_zero fun e he => ?_
        rw [weightKVectors, Finset.mem_filter] at he
        have hle : (Finset.univ.filter fun j : Fin (q n) => e j = true).card ≤ q n := by
          simpa using (Finset.univ.filter fun j : Fin (q n) => e j = true).card_le_univ
        omega
    choose cg hcgPoly hcgSize using hgCirc
    have hgVFPT : gFam ∈ VFPT K := by
      refine ⟨hgP, cg, ?_, hcgPoly⟩
      have hpoly : PolynomiallyBounded
          (fun n => (cF n).size * (2 * (q n + 1) ^ 2 + 1) + 2) := by
        fun_prop
      exact (FptBounded.of_poly hpoly).mono_of_le hcgSize
    exact VFPT.of_isFptSubstitution hgVFPT hfP hsubst

/-- If `VFPT ≠ VW[1]`, then `VP ≠ VNP`. -/
theorem VP_ne_VNP_of_VFPT_ne_VW_one (h : VFPT K ≠ VW K 1) : VP K ≠ VNP K := by
  intro hEq
  exact h (VFPT_eq_VW_of_VNP_subset_VP (hEq ▸ Set.Subset.rfl) 1)

/-- Generalization of for any level `t`, if `VFPT ≠ VW[t]`, then `VP ≠ VNP`. -/
theorem VP_ne_VNP_of_VFPT_ne_VW {t : ℕ} (h : VFPT K ≠ VW K t) : VP K ≠ VNP K := by
  intro hEq
  exact h (VFPT_eq_VW_of_VNP_subset_VP (hEq ▸ Set.Subset.rfl) t)

end CollapseTheorem

end CslibFrontier.Computability.Circuit.Arithmetic
