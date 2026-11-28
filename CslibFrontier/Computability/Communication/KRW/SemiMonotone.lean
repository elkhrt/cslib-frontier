/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.KRW.Universal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Semi-Monotone Composition Lower Bounds via Block-Kronecker Rank and `𝔽₂`-Designs

This module formalizes the semi-monotone composition `U_m ⋄ KW_mono(g)` of the universal search
relation `U_m` with the monotone Karchmer–Wigderson relation of a monotone Boolean function `g`,
together with an unconditional additive lower bound achieved by combining:

1. **Block-Kronecker rank over `ZMod 2`**: given a symmetric involution `A : Matrix ι ι (ZMod 2)`
   whose `1`-vs-`0` submatrix under an embedding `X_row, Y_row : ι → BitString n` of `g` admits a
   rank-`r` factorization on every coordinate `j : Fin n`, the block-Kronecker matrix
   `blockKronM A m` is an involution over `BitString m × (Fin m → ι)` that vanishes on equal
   outer-bit blocks and decomposes across the leaves of any protocol solving `U_m ⋄ KW_mono(g)`,
   yielding `2 ^ (m - 1) * |ι| ≤ minLeaves (U_m ⋄ KW_mono(g)) * r`.
2. **Pattern-matrix `𝔽₂`-design lifting**: for any CNF clause set `φ` on `ℓ` variables and any
   degree-`d` `𝔽₂`-design `L : Finset (Fin ℓ) → ZMod 2`, the equality-gadget pattern matrix
   `patternMatrix L t` is a symmetric involution over `ZMod 2` whose submatrix on every falsified
   clause factors through at most `∑_{|U| < ℓ - d} (2 ^ t) ^ |U|` dimensions.
3. **Reversible pebbling and layered directed `s-t`-connectivity**: the reversible pebbling closure
   on `2 ^ d` vertices with at most `d` pebbles never reaches vertex `2 ^ d - 1`, giving a
   degree-`d` `𝔽₂`-design for the induction-principle CNF. Instantiating the lifting framework with
   layered directed `s-t`-connectivity `stConnFunc (2 ^ d) t` proves the unconditional additive
   depth lower bound `m + (d + 1) * (t - d) - 2 ≤ ecomplexity (U_m ⋄ KW_mono(stConn))` as well as
   the standalone monotone formula depth bound `(d + 1) * (t - d) - 2 ≤ eformulaDepth stConn`.

## Main definitions

* `Cslib.Communication.KRW.SemiMonotoneUnivComp`: semi-monotone composition `U_m ⋄ KW_mono(g)`.
* `Cslib.Communication.KRW.blockKronMPrime`, `Cslib.Communication.KRW.blockKronM`: the
  block-Kronecker involution matrix over `ZMod 2`.
* `Cslib.Communication.KRW.CNFClause`, `Cslib.Communication.KRW.IsF2Design`,
  `Cslib.Communication.KRW.pHat`, `Cslib.Communication.KRW.patternMatrix`: `𝔽₂`-design and
  equality-gadget pattern matrix infrastructure.
* `Cslib.Communication.KRW.toggleVertex`, `Cslib.Communication.KRW.PebbleComp`,
  `Cslib.Communication.KRW.indCNF`, `Cslib.Communication.KRW.indDesign`: reversible pebbling and
  the induction-principle `𝔽₂`-design.
* `Cslib.Communication.KRW.stConnEdges`, `Cslib.Communication.KRW.StEdge`,
  `Cslib.Communication.KRW.stLayerReach`, `Cslib.Communication.KRW.stConnFunc`: layered directed
  `s-t`-connectivity.

## Main results

* `Cslib.Communication.KRW.ecomplexity_semiMonotoneUnivComp_le`: upper bound
  `ecomplexity (U_m ⋄ KW_mono(g)) ≤ ecomplexity U_m + 1 + eformulaDepth g`.
* `Cslib.Communication.KRW.semiMonotone_razborov_leaves_lb`,
  `Cslib.Communication.KRW.semiMonotone_razborov_depth_lb`: block-Kronecker leaf and depth lower
  bounds for `U_m ⋄ KW_mono(g)`.
* `Cslib.Communication.KRW.patternMatrix_sq_eq_one`,
  `Cslib.Communication.KRW.patternMatrix_clause_factor`: involution and clause-rank factorization
  theorems for `𝔽₂`-design pattern matrices.
* `Cslib.Communication.KRW.pebbleComp_max_lt`, `Cslib.Communication.KRW.indDesign_isF2Design`:
  reversible pebbling invariant and `𝔽₂`-design verification.
* `Cslib.Communication.KRW.semiMonotone_stConn_leaves_lb`,
  `Cslib.Communication.KRW.semiMonotone_stConn_depth_lb`,
  `Cslib.Communication.KRW.eformulaDepth_stConn_lb`: unconditional additive lower bounds for
  `U_m ⋄ KW_mono(stConn)` and standalone monotone formula depth of `stConn`.
* `Cslib.Communication.KRW.semiMonotone_stConn_d2_t4`,
  `Cslib.Communication.KRW.semiMonotone_stConn_d3_t6`: explicit concrete witnesses of strict
  additive growth beyond `m`.
-/

@[expose] public section

namespace Cslib.Communication.KRW

open Cslib Cslib.Communication Cslib.Circuits

private theorem zmod2_self_add (x : ZMod 2) : x + x = 0 := by
  have h1 : x + x = 2 * x := by ring
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h1, h2, zero_mul]

/-! ### Semi-Monotone Composition `U_m ⋄ KW_mono(g)` -/

/-- Exact semi-monotone composition `U_m ⋄ KW_mono(g)`: Alice holds `X : Fin m → BitString n` and
Bob holds `Y : Fin m → BitString n`, promised that `i ↦ g (X i)` differs from `i ↦ g (Y i)`.
A valid output `(i, j)` satisfies:
1. `g (X i) = true`, `g (Y i) = false`, and `X i j = true`, `Y i j = false`; or
2. `g (X i) = false`, `g (Y i) = true`, and `X i j = false`, `Y i j = true`; or
3. `g (X i) = g (Y i)` and `X i j ≠ Y i j`. -/
def SemiMonotoneUnivComp (m : ℕ) {n : ℕ} (g : BooleanFunction n) :
    (Fin m → BitString n) → (Fin m → BitString n) → Fin m × Fin n → Prop :=
  PromiseRel
    (fun X Y => (fun i => g (X i)) ≠ (fun i => g (Y i)))
    (fun X Y out =>
      (g (X out.1) = true ∧ g (Y out.1) = false ∧ ExceedsAt (X out.1) (Y out.1) out.2) ∨
      (g (X out.1) = false ∧ g (Y out.1) = true ∧ ExceedsAt (Y out.1) (X out.1) out.2) ∨
      (g (X out.1) = g (Y out.1) ∧ DiffersAt (X out.1) (Y out.1) out.2))

private theorem solves_semiMonotoneUnivComp_of_protocols {m n : ℕ} {g : BooleanFunction n}
    {pu : KWProtocol (Fin m)} {pm : KWProtocol (Fin n)}
    (hpu : pu.Solves (UnivRel m) Set.univ Set.univ)
    (hpm : pm.Solves ExceedsAt {x | g x = true} {y | g y = false}) :
    ((pu.comap (fun X : Fin m → BitString n => fun i => g (X i))
        (fun Y : Fin m → BitString n => fun i => g (Y i))).bind fun i =>
      Protocol.alice (fun X : Fin m → BitString n => g (X i))
        ((pm.swapPlayers.comap (fun X => X i) (fun Y => Y i)).map fun j => (i, j))
        ((pm.comap (fun X => X i) (fun Y => Y i)).map fun j => (i, j))).Solves
      (SemiMonotoneUnivComp m g) Set.univ Set.univ := by
  intro X _ Y _ hne
  let a : BitString m := fun i => g (X i)
  let b : BitString m := fun i => g (Y i)
  let i := pu.run a b
  have hgi_ne : g (X i) ≠ g (Y i) := hpu a trivial b trivial hne
  simp only [Protocol.run_bind, Protocol.run_comap, Protocol.run_alice, Protocol.run_map,
    Protocol.run_swapPlayers]
  change (g (X (cond (g (X i)) (i, pm.run (X i) (Y i)) (i, pm.run (Y i) (X i))).1) = true ∧
      g (Y (cond (g (X i)) (i, pm.run (X i) (Y i)) (i, pm.run (Y i) (X i))).1) = false ∧
      ExceedsAt (X _) (Y _) _) ∨
    (g (X _) = false ∧ g (Y _) = true ∧ ExceedsAt (Y _) (X _) _) ∨
    (g (X _) = g (Y _) ∧ DiffersAt (X _) (Y _) _)
  cases hgx : g (X i)
  · simp only [Bool.cond_false]
    have hgy : g (Y i) = true := by cases hgy' : g (Y i) <;> simp_all
    exact Or.inr (Or.inl ⟨hgx, hgy, hpm (Y i) hgy (X i) hgx⟩)
  · simp only [Bool.cond_true]
    have hgy : g (Y i) = false := by cases hgy' : g (Y i) <;> simp_all
    exact Or.inl ⟨hgx, hgy, hpm (X i) hgx (Y i) hgy⟩

/-- Every monotone Boolean function on `n ≥ 1` bits yields a solvable semi-monotone composition
`U_m ⋄ KW_mono(g)` for all `m ≥ 1`. -/
theorem exists_solves_semiMonotoneUnivComp {m n : ℕ} [NeZero n] (hm : 1 ≤ m)
    {g : BooleanFunction n} (hg : _root_.Monotone g) :
    ∃ p : Protocol (Fin m → BitString n) (Fin m → BitString n) (Fin m × Fin n),
      p.Solves (SemiMonotoneUnivComp m g) Set.univ Set.univ := by
  obtain ⟨pu, hpu⟩ := exists_solves_univRel hm
  have hneM : monoKWComplexity g ≠ ⊤ := by
    rw [monoKWComplexity_eq_eformulaDepth]
    exact Monotone.eformulaDepth_ne_top_iff.2 hg
  obtain ⟨pm, hpm⟩ := Protocol.ecomplexity_ne_top_iff.1 hneM
  exact ⟨_, solves_semiMonotoneUnivComp_of_protocols hpu hpm⟩

/-- **Upper bound for semi-monotone composition**:
`ecomplexity (U_m ⋄ KW_mono(g)) ≤ ecomplexity U_m + 1 + eformulaDepth g`. -/
theorem ecomplexity_semiMonotoneUnivComp_le {m n : ℕ} [NeZero n] (hm : 1 ≤ m)
    {g : BooleanFunction n} (hg : _root_.Monotone g) :
    Protocol.ecomplexity (SemiMonotoneUnivComp m g) Set.univ Set.univ ≤
      Protocol.ecomplexity (UnivRel m) Set.univ Set.univ + 1 + Monotone.eformulaDepth g := by
  obtain ⟨pu, hpu, hdU⟩ := Protocol.exists_solves_depth_eq_ecomplexity (exists_solves_univRel hm)
  have hneM : monoKWComplexity g ≠ ⊤ := by
    rw [monoKWComplexity_eq_eformulaDepth]
    exact Monotone.eformulaDepth_ne_top_iff.2 hg
  obtain ⟨pm, hpm, hdM⟩ := Protocol.exists_solves_depth_eq_ecomplexity
    (Protocol.ecomplexity_ne_top_iff.1 hneM)
  let comb := (pu.comap (fun X : Fin m → BitString n => fun i => g (X i))
      (fun Y : Fin m → BitString n => fun i => g (Y i))).bind fun i =>
    Protocol.alice (fun X : Fin m → BitString n => g (X i))
      ((pm.swapPlayers.comap (fun X => X i) (fun Y => Y i)).map fun j => (i, j))
      ((pm.comap (fun X => X i) (fun Y => Y i)).map fun j => (i, j))
  have hsol : comb.Solves (SemiMonotoneUnivComp m g) Set.univ Set.univ :=
    solves_semiMonotoneUnivComp_of_protocols hpu hpm
  have hd : comb.depth ≤ pu.depth + 1 + pm.depth := by
    have hbind : comb.depth ≤ pu.depth + (pm.depth + 1) := by
      simpa only [Protocol.depth_comap] using
        Protocol.depth_bind_le
          (p := pu.comap (fun X : Fin m → BitString n => fun i => g (X i))
            (fun Y : Fin m → BitString n => fun i => g (Y i)))
          (q := fun i => Protocol.alice (fun X : Fin m → BitString n => g (X i))
            ((pm.swapPlayers.comap (fun X => X i) (fun Y => Y i)).map fun j => (i, j))
            ((pm.comap (fun X => X i) (fun Y => Y i)).map fun j => (i, j)))
          (d := pm.depth + 1) (fun _ => by simp)
    omega
  rw [← monoKWComplexity_eq_eformulaDepth, ← hdU]
  simp only [monoKWComplexity]
  rw [← hdM]
  exact (Protocol.ecomplexity_le_depth hsol).trans (by exact_mod_cast hd)

/-! ### `ZMod 2` Block-Kronecker Rank Lower Bound for `U_m ⋄ KW_mono(g)` -/

/-- Off-block Kronecker matrix `M'` over `BitString m × (Fin m → ι)`. -/
def blockKronMPrime {ι : Type*} [DecidableEq ι] (A : Matrix ι ι (ZMod 2)) (m : ℕ) :
    Matrix (BitString m × (Fin m → ι)) (BitString m × (Fin m → ι)) (ZMod 2) :=
  fun p q => ∏ i : Fin m,
    if p.1 i = q.1 i then (if p.2 i = q.2 i then 1 else 0) else A (p.2 i) (q.2 i)

/-- Block-Kronecker matrix `M = M' + I` for semi-monotone composition `U_m ⋄ KW_mono(g)`. -/
def blockKronM {ι : Type*} [DecidableEq ι] (A : Matrix ι ι (ZMod 2)) (m : ℕ) :
    Matrix (BitString m × (Fin m → ι)) (BitString m × (Fin m → ι)) (ZMod 2) :=
  blockKronMPrime A m + 1

theorem blockKronM_block_diag_zero {ι : Type*} [DecidableEq ι]
    (A : Matrix ι ι (ZMod 2)) (m : ℕ) (p q : BitString m × (Fin m → ι))
    (h : p.1 = q.1) : blockKronM A m p q = 0 := by
  simp only [blockKronM, Matrix.add_apply, blockKronMPrime]
  have h1 : (∏ i : Fin m,
      (if p.1 i = q.1 i then (if p.2 i = q.2 i then (1 : ZMod 2) else 0)
        else A (p.2 i) (q.2 i))) = (1 : Matrix _ _ (ZMod 2)) p q := by
    have hp : ∀ i : Fin m, p.1 i = q.1 i := fun i => congrFun h i
    have hprod : (∏ i : Fin m, (if p.2 i = q.2 i then (1 : ZMod 2) else 0)) =
        if p.2 = q.2 then 1 else 0 := by
      by_cases h2 : p.2 = q.2
      · simp only [h2, ↓reduceIte]
        exact Finset.prod_eq_one fun i _ => by simp
      · have hex : ∃ i : Fin m, p.2 i ≠ q.2 i := by
          by_contra hnot; apply h2; funext i; by_contra hdi; exact hnot ⟨i, hdi⟩
        rcases hex with ⟨i, hi⟩
        simp only [h2, ↓reduceIte]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    calc (∏ i : Fin m, (if p.1 i = q.1 i then (if p.2 i = q.2 i then (1 : ZMod 2) else 0)
            else A (p.2 i) (q.2 i)))
        = ∏ i : Fin m, (if p.2 i = q.2 i then (1 : ZMod 2) else 0) :=
          Finset.prod_congr rfl fun i _ => by simp [hp i]
      _ = if p.2 = q.2 then 1 else 0 := hprod
      _ = (1 : Matrix _ _ (ZMod 2)) p q := by
          rw [Matrix.one_apply]
          by_cases hpq : p = q
          · subst hpq; simp
          · have hp2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h h2)
            simp [hpq, hp2]
  rw [h1]
  exact zmod2_self_add _

private theorem blockKronMPrime_sq_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (ZMod 2)) (hA : A * A = 1) (m : ℕ) (hm : 1 ≤ m) :
    blockKronMPrime A m * blockKronMPrime A m = 0 := by
  ext p q
  rw [Matrix.mul_apply, Matrix.zero_apply, Fintype.sum_prod_type]
  let f : Fin m → Bool → ι → ZMod 2 := fun i b z =>
    (if p.1 i = b then (if p.2 i = z then 1 else 0) else A (p.2 i) z) *
    (if b = q.1 i then (if z = q.2 i then 1 else 0) else A z (q.2 i))
  have hrewrite : (∑ c : BitString m, ∑ Z : Fin m → ι,
      blockKronMPrime A m p (c, Z) * blockKronMPrime A m (c, Z) q) =
      ∑ c : BitString m, ∑ Z : Fin m → ι, ∏ i : Fin m, f i (c i) (Z i) :=
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun Z _ => by
      simp only [blockKronMPrime, ← Finset.prod_mul_distrib, f]
  rw [hrewrite]
  have h1 : ∀ c : BitString m,
      (∑ Z : Fin m → ι, ∏ i : Fin m, f i (c i) (Z i)) =
      ∏ i : Fin m, ∑ z : ι, f i (c i) z :=
    fun c => (Fintype.prod_sum (fun i z => f i (c i) z)).symm
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i b => ∑ z : ι, f i b z)]
  refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hm⟩) ?_
  let i : Fin m := ⟨0, hm⟩
  change (∑ b : Bool, ∑ z : ι, f i b z) = 0
  have hcoord : ∀ b : Bool, ∑ z : ι, f i b z =
      if p.1 i = q.1 i then (1 : Matrix ι ι (ZMod 2)) (p.2 i) (q.2 i)
      else A (p.2 i) (q.2 i) := by
    intro b
    by_cases hpb : p.1 i = b <;> by_cases hbq : b = q.1 i
    · have hpq : p.1 i = q.1 i := hpb.trans hbq
      simp only [hpq, ↓reduceIte]
      calc ∑ z : ι, f i b z
          = ∑ z : ι, (if p.2 i = z then (1 : ZMod 2) else 0) * (if z = q.2 i then 1 else 0) :=
            Finset.sum_congr rfl fun z _ => by simp [f, hpb, hbq]
        _ = (1 : Matrix ι ι (ZMod 2)) (p.2 i) (q.2 i) := by
            rw [Matrix.one_apply]
            by_cases h2 : p.2 i = q.2 i
            · simp only [h2, ↓reduceIte]
              rw [Finset.sum_eq_single (q.2 i)]
              · simp
              · intro z _ hz; simp [hz]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            · simp only [h2, ↓reduceIte]
              refine Finset.sum_eq_zero fun z _ => ?_
              by_cases hzp : p.2 i = z
              · simp [hzp, show z ≠ q.2 i from hzp ▸ h2]
              · simp [hzp]
    · have hpq : p.1 i ≠ q.1 i := fun h => hbq (hpb.symm.trans h)
      simp only [hpq, ↓reduceIte]
      calc ∑ z : ι, f i b z
          = ∑ z : ι, (if p.2 i = z then (1 : ZMod 2) else 0) * A z (q.2 i) :=
            Finset.sum_congr rfl fun z _ => by simp [f, hpb, hbq]
        _ = A (p.2 i) (q.2 i) := by
            rw [Finset.sum_eq_single (p.2 i)]
            · simp
            · intro z _ hz; simp [hz.symm]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · have hpq : p.1 i ≠ q.1 i := fun h => hpb (h.trans hbq.symm)
      simp only [hpq, ↓reduceIte]
      calc ∑ z : ι, f i b z
          = ∑ z : ι, A (p.2 i) z * (if z = q.2 i then (1 : ZMod 2) else 0) :=
            Finset.sum_congr rfl fun z _ => by simp [f, hbq, hpq]
        _ = A (p.2 i) (q.2 i) := by
            rw [Finset.sum_eq_single (q.2 i)]
            · simp
            · intro z _ hz; simp [hz]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · have hpq : p.1 i = q.1 i := by
        cases hpi : p.1 i <;> cases hqi : q.1 i <;> cases hb : b <;> simp_all
      simp only [hpq, ↓reduceIte]
      calc ∑ z : ι, f i b z
          = ∑ z : ι, A (p.2 i) z * A z (q.2 i) :=
            Finset.sum_congr rfl fun z _ => by simp [f, hpb, hbq]
        _ = (A * A) (p.2 i) (q.2 i) := Matrix.mul_apply.symm
        _ = (1 : Matrix ι ι (ZMod 2)) (p.2 i) (q.2 i) := by rw [hA]
  rw [Fintype.sum_bool, hcoord true, hcoord false]
  exact zmod2_self_add _

/-- For `m ≥ 1` and any involution `A` over `ZMod 2`, `blockKronM A m` is an involution. -/
theorem blockKronM_sq_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (ZMod 2)) (hA : A * A = 1) (m : ℕ) (hm : 1 ≤ m) :
    blockKronM A m * blockKronM A m = 1 := by
  have h0 := blockKronMPrime_sq_eq_zero A hA m hm
  ext p q
  simp only [blockKronM, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.add_apply, h0, zero_add]
  calc blockKronMPrime A m p q + (blockKronMPrime A m p q + (1 : Matrix _ _ (ZMod 2)) p q)
      = (blockKronMPrime A m p q + blockKronMPrime A m p q) + (1 : Matrix _ _ (ZMod 2)) p q := by
        ring
    _ = 0 + (1 : Matrix _ _ (ZMod 2)) p q := by rw [zmod2_self_add]
    _ = (1 : Matrix _ _ (ZMod 2)) p q := zero_add _

private def rowE {ι : Type*} [DecidableEq ι] (A : Matrix ι ι (ZMod 2))
    (a : Bool) (u z : ι) : ZMod 2 :=
  if a = false then (if u = z then 1 else 0) else A u z

private def rowF {ι : Type*} [DecidableEq ι] (A : Matrix ι ι (ZMod 2))
    (b : Bool) (v z : ι) : ZMod 2 :=
  if b = false then (if z = v then 1 else 0) else A z v

private theorem sum_rowE_mul_rowF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (ZMod 2)) (hA : A * A = 1) (a b : Bool) (u v : ι) :
    ∑ z : ι, rowE A a u z * rowF A b v z =
      if a = b then (if u = v then 1 else 0) else A u v := by
  cases a <;> cases b
  · simp only [rowE, rowF, ↓reduceIte]
    by_cases huv : u = v
    · subst huv; simp only [↓reduceIte]; rw [Finset.sum_eq_single u] <;> simp +contextual
    · simp only [huv, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => ?_
      split_ifs with h1 h2 <;> simp_all
  · simp only [rowE, rowF, Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_eq_single u]
    · simp
    · intro z _ hz; simp [hz.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [rowE, rowF, Bool.true_eq_false, ↓reduceIte]
    rw [Finset.sum_eq_single v]
    · simp
    · intro z _ hz; simp [hz]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [rowE, rowF, Bool.true_eq_false, ↓reduceIte]
    calc ∑ z : ι, A u z * A z v = (A * A) u v := Matrix.mul_apply.symm
      _ = (1 : Matrix ι ι (ZMod 2)) u v := by rw [hA]
      _ = if u = v then 1 else 0 := Matrix.one_apply

private theorem tailIdx_card {m : ℕ} (i₀ : Fin m) :
    Fintype.card { i : Fin m // i ≠ i₀ } = m - 1 := by
  rw [Fintype.card_subtype, Finset.filter_ne']
  simp only [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]

private theorem semiMonotone_leaf_factor_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (ZMod 2)) (hA_inv : A * A = 1) {m : ℕ} (i₀ : Fin m) (r : ℕ)
    (P0 Q0 P1 Q1 : Fin r → ZMod 2) (p1 q1 : BitString m) (p2 q2 : Fin m → ι) :
    (∑ idx : Fin 2 × Fin r × ({ i : Fin m // i ≠ i₀ } → ι),
      ((match idx.1 with | ⟨0, _⟩ => P0 idx.2.1 | ⟨1, _⟩ => P1 idx.2.1) *
        ∏ i : { i : Fin m // i ≠ i₀ }, rowE A (p1 i.1) (p2 i.1) (idx.2.2 i)) *
      ((match idx.1 with | ⟨0, _⟩ => Q0 idx.2.1 | ⟨1, _⟩ => Q1 idx.2.1) *
        ∏ i : { i : Fin m // i ≠ i₀ }, rowF A (q1 i.1) (q2 i.1) (idx.2.2 i))) =
    (∑ t : Fin r, (P0 t * Q0 t + P1 t * Q1 t)) *
      ∏ i : { i : Fin m // i ≠ i₀ },
        (if p1 i.1 = q1 i.1 then (if p2 i.1 = q2 i.1 then 1 else 0) else A (p2 i.1) (q2 i.1)) := by
  let Tail := { i : Fin m // i ≠ i₀ }
  let gfn : Tail → ι → ZMod 2 := fun i z =>
    rowE A (p1 i.1) (p2 i.1) z * rowF A (q1 i.1) (q2 i.1) z
  have htail : (∑ Z : Tail → ι,
      (∏ i : Tail, rowE A (p1 i.1) (p2 i.1) (Z i)) *
      (∏ i : Tail, rowF A (q1 i.1) (q2 i.1) (Z i))) =
      ∏ i : Tail, (if p1 i.1 = q1 i.1 then (if p2 i.1 = q2 i.1 then 1 else 0)
        else A (p2 i.1) (q2 i.1)) := by
    calc (∑ Z : Tail → ι,
            (∏ i : Tail, rowE A (p1 i.1) (p2 i.1) (Z i)) *
            (∏ i : Tail, rowF A (q1 i.1) (q2 i.1) (Z i)))
        = ∑ Z : Tail → ι, ∏ i : Tail, gfn i (Z i) :=
          Finset.sum_congr rfl fun Z _ => by rw [Finset.prod_mul_distrib]
      _ = ∏ i : Tail, ∑ z : ι, gfn i z := (Fintype.prod_sum gfn).symm
      _ = ∏ i : Tail, (if p1 i.1 = q1 i.1 then (if p2 i.1 = q2 i.1 then 1 else 0)
            else A (p2 i.1) (q2 i.1)) :=
          Finset.prod_congr rfl fun i _ => sum_rowE_mul_rowF A hA_inv _ _ _ _
  have hfin2 : (Finset.univ : Finset (Fin 2)) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by decide
  rw [← htail, Fintype.sum_prod_type, hfin2, Finset.sum_pair (by decide)]
  simp only [Fintype.sum_prod_type]
  calc (∑ t : Fin r, ∑ Z : Tail → ι,
          (P0 t * ∏ i : Tail, rowE A (p1 i.1) (p2 i.1) (Z i)) *
          (Q0 t * ∏ i : Tail, rowF A (q1 i.1) (q2 i.1) (Z i))) +
      (∑ t : Fin r, ∑ Z : Tail → ι,
          (P1 t * ∏ i : Tail, rowE A (p1 i.1) (p2 i.1) (Z i)) *
          (Q1 t * ∏ i : Tail, rowF A (q1 i.1) (q2 i.1) (Z i)))
      = (∑ t : Fin r, (P0 t * Q0 t) * ∑ Z : Tail → ι,
            (∏ i : Tail, rowE A (p1 i.1) (p2 i.1) (Z i)) *
            (∏ i : Tail, rowF A (q1 i.1) (q2 i.1) (Z i))) +
          (∑ t : Fin r, (P1 t * Q1 t) * ∑ Z : Tail → ι,
            (∏ i : Tail, rowE A (p1 i.1) (p2 i.1) (Z i)) *
            (∏ i : Tail, rowF A (q1 i.1) (q2 i.1) (Z i))) := by
        congr 1 <;> refine Finset.sum_congr rfl fun t _ => ?_ <;>
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ t : Fin r, (P0 t * Q0 t + P1 t * Q1 t) *
          (∑ Z : Tail → ι,
            (∏ i : Tail, rowE A (p1 i.1) (p2 i.1) (Z i)) *
            (∏ i : Tail, rowF A (q1 i.1) (q2 i.1) (Z i))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = (∑ t : Fin r, (P0 t * Q0 t + P1 t * Q1 t)) *
          ∑ Z : Tail → ι,
            (∏ i : Tail, rowE A (p1 i.1) (p2 i.1) (Z i)) *
            (∏ i : Tail, rowF A (q1 i.1) (q2 i.1) (Z i)) := (Finset.sum_mul ..).symm

open Classical in
private theorem semiMonotone_leaf_rect {m n r : ℕ} (g : BooleanFunction n)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X_row Y_row : ι → BitString n)
    (A : Matrix ι ι (ZMod 2)) (hA_inv : A * A = 1) (hA_sym : A.transpose = A)
    (P_mat : Fin n → Matrix ι (Fin r) (ZMod 2)) (Q_mat : Fin n → Matrix (Fin r) ι (ZMod 2))
    (hPQ_mat : ∀ j u v, X_row u j = true → Y_row v j = false → A u v = (P_mat j * Q_mat j) u v)
    (rowEmbed : BitString m × (Fin m → ι) → Fin m → BitString n)
    (hrow_def : ∀ p i, rowEmbed p i = if p.1 i then X_row (p.2 i) else Y_row (p.2 i))
    (hrow_g : ∀ p i, g (rowEmbed p i) = p.1 i)
    (entryA entryB : Set (Fin m → BitString n)) (i₀ : Fin m) (j₀ : Fin n)
    (hmono : ∀ p q, rowEmbed p ∈ entryA → rowEmbed q ∈ entryB →
      (fun i => g (rowEmbed p i)) ≠ (fun i => g (rowEmbed q i)) →
      SemiMonotoneUnivComp m g (rowEmbed p) (rowEmbed q) (i₀, j₀)) :
    ∃ (Ps : Matrix (BitString m × (Fin m → ι)) (Fin (2 * r * (Fintype.card ι) ^ (m - 1))) (ZMod 2))
      (Qs : Matrix (Fin (2 * r * (Fintype.card ι) ^ (m - 1))) (BitString m × (Fin m → ι)) (ZMod 2)),
      ∀ p q : BitString m × (Fin m → ι),
        (if rowEmbed p ∈ entryA ∧ rowEmbed q ∈ entryB then blockKronM A m p q else 0) =
          (Ps * Qs) p q := by
  let Ω := BitString m × (Fin m → ι)
  let K := Fintype.card ι
  let B := 2 * r * K ^ (m - 1)
  let Tail := { i : Fin m // i ≠ i₀ }
  let Idx := Fin 2 × Fin r × (Tail → ι)
  have htail_card : Fintype.card Tail = m - 1 := tailIdx_card i₀
  have hcard_idx : Fintype.card Idx = B := by
    simp only [Idx, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, htail_card]
    dsimp only [K, B]
    ring
  let eIdx : Idx ≃ Fin B := Fintype.equivFinOfCardEq hcard_idx
  let Pidx : Matrix Ω Idx (ZMod 2) := fun p idx =>
    (if rowEmbed p ∈ entryA then 1 else 0) *
    (match idx.1 with
      | ⟨0, _⟩ => if p.1 i₀ = true then P_mat j₀ (p.2 i₀) idx.2.1 else 0
      | ⟨1, _⟩ => if p.1 i₀ = false then Q_mat j₀ idx.2.1 (p.2 i₀) else 0) *
    ∏ i : Tail, rowE A (p.1 i.1) (p.2 i.1) (idx.2.2 i)
  let Qidx : Matrix Idx Ω (ZMod 2) := fun idx q =>
    (if rowEmbed q ∈ entryB then 1 else 0) *
    (match idx.1 with
      | ⟨0, _⟩ => if q.1 i₀ = false then Q_mat j₀ idx.2.1 (q.2 i₀) else 0
      | ⟨1, _⟩ => if q.1 i₀ = true then P_mat j₀ (q.2 i₀) idx.2.1 else 0) *
    ∏ i : Tail, rowF A (q.1 i.1) (q.2 i.1) (idx.2.2 i)
  let Ps : Matrix Ω (Fin B) (ZMod 2) := fun p b => Pidx p (eIdx.symm b)
  let Qs : Matrix (Fin B) Ω (ZMod 2) := fun b q => Qidx (eIdx.symm b) q
  refine ⟨Ps, Qs, fun p q => ?_⟩
  have hmul_idx : (Ps * Qs) p q = ∑ idx : Idx, Pidx p idx * Qidx idx q := by
    rw [Matrix.mul_apply]
    exact Fintype.sum_equiv eIdx.symm _ (fun idx => Pidx p idx * Qidx idx q) (fun _ => rfl)
  rw [hmul_idx]
  by_cases hmem : rowEmbed p ∈ entryA ∧ rowEmbed q ∈ entryB
  · simp only [hmem]
    let P0 : Fin r → ZMod 2 := fun t => if p.1 i₀ = true then P_mat j₀ (p.2 i₀) t else 0
    let Q0 : Fin r → ZMod 2 := fun t => if q.1 i₀ = false then Q_mat j₀ t (q.2 i₀) else 0
    let P1 : Fin r → ZMod 2 := fun t => if p.1 i₀ = false then Q_mat j₀ t (p.2 i₀) else 0
    let Q1 : Fin r → ZMod 2 := fun t => if q.1 i₀ = true then P_mat j₀ (q.2 i₀) t else 0
    have hsum_rw : (∑ idx : Idx, Pidx p idx * Qidx idx q) =
        ∑ idx : Idx,
          ((match idx.1 with | ⟨0, _⟩ => P0 idx.2.1 | ⟨1, _⟩ => P1 idx.2.1) *
            ∏ i : Tail, rowE A (p.1 i.1) (p.2 i.1) (idx.2.2 i)) *
          ((match idx.1 with | ⟨0, _⟩ => Q0 idx.2.1 | ⟨1, _⟩ => Q1 idx.2.1) *
            ∏ i : Tail, rowF A (q.1 i.1) (q.2 i.1) (idx.2.2 i)) :=
      Finset.sum_congr rfl fun idx _ => by
        simp only [Pidx, Qidx, hmem.1, hmem.2, ↓reduceIte, one_mul, P0, Q0, P1, Q1]
    rw [hsum_rw, semiMonotone_leaf_factor_sum A hA_inv i₀ r P0 Q0 P1 Q1 p.1 q.1 p.2 q.2]
    have hc0 : (∑ t : Fin r, (P0 t * Q0 t + P1 t * Q1 t)) =
        if p.1 i₀ = q.1 i₀ then 0 else A (p.2 i₀) (q.2 i₀) := by
      rw [Finset.sum_add_distrib]
      by_cases hpi : p.1 i₀ = true <;> by_cases hqi : q.1 i₀ = true
      · simp [P0, Q0, P1, Q1, hpi, hqi]
      · have hqf : q.1 i₀ = false := Bool.eq_false_iff.2 hqi
        simp only [P0, Q0, P1, Q1, hpi, hqf, Bool.true_eq_false, ↓reduceIte, zero_mul,
          Finset.sum_const_zero, add_zero]
        have hne_g : (fun i => g (rowEmbed p i)) ≠ (fun i => g (rowEmbed q i)) := by
          intro hfun; have := congrFun hfun i₀
          rw [hrow_g p i₀, hrow_g q i₀, hpi, hqf] at this; exact Bool.noConfusion this
        have hrel := hmono p q hmem.1 hmem.2 hne_g hne_g
        rcases hrel with ⟨_, _, hx1, hy0⟩ | ⟨hp, _, _⟩ | ⟨heq, _⟩
        · rw [hrow_def p i₀, hpi] at hx1; simp only [↓reduceIte] at hx1
          rw [hrow_def q i₀, hqf] at hy0; simp only [Bool.false_eq_true, ↓reduceIte] at hy0
          rw [hPQ_mat j₀ (p.2 i₀) (q.2 i₀) hx1 hy0, Matrix.mul_apply]
        · rw [hrow_g p i₀, hpi] at hp; exact Bool.noConfusion hp
        · rw [hrow_g p i₀, hrow_g q i₀, hpi, hqf] at heq; exact Bool.noConfusion heq
      · have hpf : p.1 i₀ = false := Bool.eq_false_iff.2 hpi
        simp only [P0, Q0, P1, Q1, hpf, hqi, Bool.false_eq_true, ↓reduceIte, zero_mul,
          Finset.sum_const_zero, zero_add]
        have hne_g : (fun i => g (rowEmbed p i)) ≠ (fun i => g (rowEmbed q i)) := by
          intro hfun; have := congrFun hfun i₀
          rw [hrow_g p i₀, hrow_g q i₀, hpf, hqi] at this; exact Bool.noConfusion this
        have hrel := hmono p q hmem.1 hmem.2 hne_g hne_g
        rcases hrel with ⟨hp, _, _⟩ | ⟨_, _, hy1, hx0⟩ | ⟨heq, _⟩
        · rw [hrow_g p i₀, hpf] at hp; exact Bool.noConfusion hp
        · rw [hrow_def p i₀, hpf] at hx0; simp only [Bool.false_eq_true, ↓reduceIte] at hx0
          rw [hrow_def q i₀, hqi] at hy1; simp only [↓reduceIte] at hy1
          have hsym_eq : A (p.2 i₀) (q.2 i₀) = A (q.2 i₀) (p.2 i₀) := by
            have := congrFun (congrFun hA_sym (q.2 i₀)) (p.2 i₀)
            simpa [Matrix.transpose_apply] using this
          rw [hsym_eq, hPQ_mat j₀ (q.2 i₀) (p.2 i₀) hy1 hx0, Matrix.mul_apply]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        · rw [hrow_g p i₀, hrow_g q i₀, hpf, hqi] at heq; exact Bool.noConfusion heq
      · have hpf : p.1 i₀ = false := Bool.eq_false_iff.2 hpi
        have hqf : q.1 i₀ = false := Bool.eq_false_iff.2 hqi
        simp [P0, Q0, P1, Q1, hpf, hqf]
    rw [hc0]
    by_cases hpq1 : p.1 = q.1
    · have heqi0 : p.1 i₀ = q.1 i₀ := congrFun hpq1 i₀
      rw [blockKronM_block_diag_zero A m p q hpq1]
      simp [heqi0]
    · have hne_g : (fun i => g (rowEmbed p i)) ≠ (fun i => g (rowEmbed q i)) := by
        intro heq; apply hpq1; funext i; simpa [hrow_g] using congrFun heq i
      simp only [blockKronM, Matrix.add_apply,
        Matrix.one_apply_ne (show p ≠ q from fun hpq => hpq1 (congrArg Prod.fst hpq)),
        add_zero, blockKronMPrime]
      have hprod_split : (∏ i : Fin m, (if p.1 i = q.1 i then
          (if p.2 i = q.2 i then (1 : ZMod 2) else 0) else A (p.2 i) (q.2 i))) =
          (if p.1 i₀ = q.1 i₀ then (if p.2 i₀ = q.2 i₀ then 1 else 0)
            else A (p.2 i₀) (q.2 i₀)) *
          ∏ i : Tail, (if p.1 i.1 = q.1 i.1 then (if p.2 i.1 = q.2 i.1 then 1 else 0)
            else A (p.2 i.1) (q.2 i.1)) := by
        rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin m)) _ (Finset.mem_univ i₀)]
        congr 1
        exact Finset.prod_subtype (Finset.univ.erase i₀) (fun i => by simp) _
      rw [hprod_split]
      by_cases heqi0 : p.1 i₀ = q.1 i₀
      · have hne_row : rowEmbed p i₀ j₀ ≠ rowEmbed q i₀ j₀ := by
          have hrel := hmono p q hmem.1 hmem.2 hne_g hne_g
          rcases hrel with ⟨hp, hq, _⟩ | ⟨hp, hq, _⟩ | ⟨_, hne_r⟩
          · rw [hrow_g p i₀] at hp; rw [hrow_g q i₀] at hq
            rw [← heqi0, hp] at hq; exact Bool.noConfusion hq
          · rw [hrow_g p i₀] at hp; rw [hrow_g q i₀] at hq
            rw [← heqi0, hp] at hq; exact Bool.noConfusion hq
          · exact hne_r
        have hne_uv : p.2 i₀ ≠ q.2 i₀ := fun heq_uv =>
          hne_row (by rw [hrow_def p i₀, hrow_def q i₀, heqi0, heq_uv])
        simp [heqi0, hne_uv]
      · simp only [heqi0, ↓reduceIte]
        rfl
  · simp only [hmem, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun idx _ => ?_
    have hor : rowEmbed p ∉ entryA ∨ rowEmbed q ∉ entryB := by tauto
    rcases hor with hp | hq
    · simp [Pidx, hp]
    · simp [Qidx, hq]

/-- **Semi-monotone composition leaf lower bound via `ZMod 2` block-Kronecker rank**: if a monotone
Boolean function `g : BooleanFunction n` embeds a symmetric involution `A : Matrix ι ι (ZMod 2)`
whose `1`-vs-`0` submatrix under `X_row, Y_row : ι → BitString n` has rank at most `r` on each
coordinate `j : Fin n`, then `2 ^ (m - 1) * |ι| ≤ minLeaves (U_m ⋄ KW_mono(g)) * r`. -/
theorem semiMonotone_razborov_leaves_lb {m n : ℕ} (hm : 1 ≤ m) {g : BooleanFunction n}
    (hg : _root_.Monotone g) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X_row Y_row : ι → BitString n)
    (hX : ∀ u : ι, g (X_row u) = true) (hY : ∀ v : ι, g (Y_row v) = false)
    (A : Matrix ι ι (ZMod 2)) (hA_inv : A * A = 1) (hA_sym : A.transpose = A) (r : ℕ)
    (hfactor : ∀ j : Fin n, ∃ (Pj : Matrix ι (Fin r) (ZMod 2))
      (Qj : Matrix (Fin r) ι (ZMod 2)),
      ∀ u v : ι, X_row u j = true → Y_row v j = false → A u v = (Pj * Qj) u v) :
    (2 ^ (m - 1) * Fintype.card ι : ℕ∞) ≤
      minLeaves (SemiMonotoneUnivComp m g) Set.univ Set.univ * r := by
  classical
  by_cases hι : IsEmpty ι
  · simp
  rw [not_isEmpty_iff] at hι
  have : Nonempty ι := hι
  have hn : 0 < n := by
    by_contra hn0
    have hnz : n = 0 := by omega
    subst hnz
    let u₀ : ι := Classical.arbitrary ι
    have hx := hX u₀
    have hy := hY u₀
    have heq : X_row u₀ = Y_row u₀ := funext fun i => i.elim0
    rw [heq, hy] at hx
    exact Bool.noConfusion hx
  have : NeZero n := ⟨by omega⟩
  let K := Fintype.card ι
  let Ω := BitString m × (Fin m → ι)
  let rowEmbed : Ω → (Fin m → BitString n) := fun p i =>
    if p.1 i then X_row (p.2 i) else Y_row (p.2 i)
  have hrow_def : ∀ p : Ω, ∀ i : Fin m,
      rowEmbed p i = if p.1 i then X_row (p.2 i) else Y_row (p.2 i) := fun _ _ => rfl
  have hrow_g : ∀ p : Ω, ∀ i : Fin m, g (rowEmbed p i) = p.1 i := fun p i => by
    cases hp : p.1 i <;> simp [rowEmbed, hp, hX, hY]
  let P_mat : Fin n → Matrix ι (Fin r) (ZMod 2) := fun j => (hfactor j).choose
  let Q_mat : Fin n → Matrix (Fin r) ι (ZMod 2) := fun j => (hfactor j).choose_spec.choose
  have hPQ_mat : ∀ j u v, X_row u j = true → Y_row v j = false →
      A u v = (P_mat j * Q_mat j) u v :=
    fun j => (hfactor j).choose_spec.choose_spec
  obtain ⟨prot, hprot, hmin⟩ :=
    exists_solves_leafCount_eq_minLeaves (exists_solves_semiMonotoneUnivComp hm hg)
  rw [← hmin]
  norm_cast
  let L := prot.leafCount
  let B := 2 * r * K ^ (m - 1)
  have hrec_fact : ∀ s : Fin L, ∃ (Ps : Matrix Ω (Fin B) (ZMod 2))
      (Qs : Matrix (Fin B) Ω (ZMod 2)),
      ∀ p q : Ω,
        (if rowEmbed p ∈ prot.leafAlice s ∧ rowEmbed q ∈ prot.leafBob s
         then blockKronM A m p q else 0) = (Ps * Qs) p q := by
    intro s
    refine semiMonotone_leaf_rect g X_row Y_row A hA_inv hA_sym P_mat Q_mat hPQ_mat
      rowEmbed hrow_def hrow_g (prot.leafAlice s) (prot.leafBob s)
      (prot.leafOutput s).1 (prot.leafOutput s).2 fun p q hp hq hne => ?_
    have hrun := Protocol.run_eq_leafOutput hp hq
    have hsol := hprot (rowEmbed p) trivial (rowEmbed q) trivial
    rw [hrun] at hsol
    exact hsol
  let Ps : Fin L → Matrix Ω (Fin B) (ZMod 2) := fun s => (hrec_fact s).choose
  let Qs : Fin L → Matrix (Fin B) Ω (ZMod 2) := fun s => (hrec_fact s).choose_spec.choose
  have hPsQs : ∀ s : Fin L, ∀ p q,
      (if rowEmbed p ∈ prot.leafAlice s ∧ rowEmbed q ∈ prot.leafBob s
       then blockKronM A m p q else 0) = (Ps s * Qs s) p q :=
    fun s => (hrec_fact s).choose_spec.choose_spec
  have hsum_all : ∀ p q : Ω, blockKronM A m p q = ∑ s : Fin L, (Ps s * Qs s) p q := by
    intro p q
    calc blockKronM A m p q
        = ∑ s : Fin L, if s = prot.leaf (rowEmbed p) (rowEmbed q)
            then blockKronM A m p q else 0 := by
          symm
          rw [Finset.sum_eq_single (prot.leaf (rowEmbed p) (rowEmbed q))]
          · simp
          · intro s _ hs; simp [hs]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
      _ = ∑ s : Fin L, (Ps s * Qs s) p q :=
          Finset.sum_congr rfl fun s _ => by
            rw [← hPsQs s p q]
            by_cases hs : s = prot.leaf (rowEmbed p) (rowEmbed q)
            · subst hs
              simp only [↓reduceIte, Protocol.mem_leafAlice_leaf, Protocol.mem_leafBob_leaf,
                and_self]
            · simp only [hs, ↓reduceIte]
              split_ifs with hboth
              · exact absurd ((Protocol.leaf_eq_iff.2 hboth).symm) hs
              · rfl
  have hcard := card_le_of_sum_factor (blockKronM A m)
    (blockKronM_sq_eq_one A hA_inv m hm) B L Ps Qs hsum_all
  have hcard_Ω : Fintype.card Ω = 2 ^ m * K ^ m := by
    simp only [Ω, Fintype.card_prod, BitString, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, K]
  have hKpos : 0 < K := Fintype.card_pos
  have hm_split : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
  have hpow_m : 2 ^ m * K ^ m = (2 * K ^ (m - 1)) * (2 ^ (m - 1) * K) := by
    conv_lhs => rw [hm_split]
    rw [Nat.pow_succ, Nat.pow_succ]
    ring
  have hrhs_split : L * B = (2 * K ^ (m - 1)) * (L * r) := by
    dsimp only [B]; ring
  rw [hcard_Ω, hpow_m, hrhs_split] at hcard
  exact Nat.le_of_mul_le_mul_left hcard (by positivity)

/-- Depth corollary of `semiMonotone_razborov_leaves_lb`. -/
theorem semiMonotone_razborov_depth_lb {m n : ℕ} (hm : 1 ≤ m) {g : BooleanFunction n}
    (hg : _root_.Monotone g) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X_row Y_row : ι → BitString n)
    (hX : ∀ u : ι, g (X_row u) = true) (hY : ∀ v : ι, g (Y_row v) = false)
    (A : Matrix ι ι (ZMod 2)) (hA_inv : A * A = 1) (hA_sym : A.transpose = A) (r d_add : ℕ)
    (hfactor : ∀ j : Fin n, ∃ (Pj : Matrix ι (Fin r) (ZMod 2))
      (Qj : Matrix (Fin r) ι (ZMod 2)),
      ∀ u v : ι, X_row u j = true → Y_row v j = false → A u v = (Pj * Qj) u v)
    (hr_pos : 0 < r) (hr_gap : r * 2 ^ d_add ≤ Fintype.card ι) :
    ((m - 1 + d_add : ℕ) : ℕ∞) ≤
      Protocol.ecomplexity (SemiMonotoneUnivComp m g) Set.univ Set.univ := by
  by_cases hι : IsEmpty ι
  · exfalso
    have hzero : Fintype.card ι = 0 := Fintype.card_eq_zero
    rw [hzero] at hr_gap
    have : 0 < r * 2 ^ d_add := by positivity
    omega
  rw [not_isEmpty_iff] at hι
  have : Nonempty ι := hι
  have hn : 0 < n := by
    by_contra hn0
    have hnz : n = 0 := by omega
    subst hnz
    let u₀ : ι := Classical.arbitrary ι
    have hx := hX u₀
    have hy := hY u₀
    have heq : X_row u₀ = Y_row u₀ := funext fun i => i.elim0
    rw [heq, hy] at hx
    exact Bool.noConfusion hx
  have : NeZero n := ⟨by omega⟩
  have hleaves := semiMonotone_razborov_leaves_lb hm hg X_row Y_row hX hY A hA_inv hA_sym r hfactor
  have hsol := exists_solves_semiMonotoneUnivComp hm hg
  obtain ⟨prot, _, hd⟩ := Protocol.exists_solves_depth_eq_ecomplexity hsol
  have hcc := minLeaves_le_two_pow_ecomplexity hsol
  rw [← hd] at hcc ⊢
  rw [ENat.toNat_natCast] at hcc
  have hmul : ((2 ^ (m - 1 + d_add) * r : ℕ) : ℕ∞) ≤ ((2 ^ prot.depth * r : ℕ) : ℕ∞) := by
    have heq : 2 ^ (m - 1 + d_add) * r = 2 ^ (m - 1) * (r * 2 ^ d_add) := by
      rw [Nat.pow_add]; ring
    calc ((2 ^ (m - 1 + d_add) * r : ℕ) : ℕ∞)
        = ((2 ^ (m - 1) * (r * 2 ^ d_add) : ℕ) : ℕ∞) := by exact_mod_cast heq
      _ ≤ ((2 ^ (m - 1) * Fintype.card ι : ℕ) : ℕ∞) := by
          exact_mod_cast Nat.mul_le_mul_left _ hr_gap
      _ ≤ minLeaves (SemiMonotoneUnivComp m g) Set.univ Set.univ * r := by
          simpa using hleaves
      _ ≤ ((2 ^ prot.depth : ℕ) : ℕ∞) * r := mul_le_mul_left hcc (r : ℕ∞)
      _ = ((2 ^ prot.depth * r : ℕ) : ℕ∞) := by rw [Nat.cast_mul]
  have hmul' : 2 ^ (m - 1 + d_add) * r ≤ 2 ^ prot.depth * r := by exact_mod_cast hmul
  have hpow : 2 ^ (m - 1 + d_add) ≤ 2 ^ prot.depth := Nat.le_of_mul_le_mul_right hmul' hr_pos
  exact_mod_cast (Nat.pow_le_pow_iff_right one_lt_two).1 hpow

/-! ### Pattern-Matrix `𝔽₂`-Design Lifting -/

/-- A CNF clause over `Fin ℓ`: `pos` variables appear positively (`z_i`), `neg` negatively
(`¬z_i`). -/
structure CNFClause (ℓ : ℕ) where
  /-- Positively occurring variables. -/
  pos : Finset (Fin ℓ)
  /-- Negatively occurring variables. -/
  neg : Finset (Fin ℓ)
  /-- Positive and negative variable sets are disjoint. -/
  disj : Disjoint pos neg

instance {ℓ : ℕ} : DecidableEq (CNFClause ℓ) := fun a b =>
  if h : a.pos = b.pos ∧ a.neg = b.neg then
    isTrue (by cases a; cases b; cases h.1; cases h.2; rfl)
  else
    isFalse fun hab => h (by cases hab; exact ⟨rfl, rfl⟩)

/-- Assignment `z` falsifies clause `C` when every positive literal is `false` and every negative
literal is `true`. -/
def CNFClause.falsified {ℓ : ℕ} (C : CNFClause ℓ) (z : BitString ℓ) : Prop :=
  (∀ i ∈ C.pos, z i = false) ∧ (∀ i ∈ C.neg, z i = true)

/-- Degree-`d` `𝔽₂`-design for a CNF `φ`: `L ∅ = 1` and for every clause `C ∈ φ` and every subset
`R` with `|R ∪ C.pos ∪ C.neg| ≤ d`, the `ZMod 2` sum of `L (R ∪ C.neg ∪ A)` over `A ⊆ C.pos`
vanishes. -/
def IsF2Design {ℓ : ℕ} (φ : Finset (CNFClause ℓ)) (d : ℕ)
    (L : Finset (Fin ℓ) → ZMod 2) : Prop :=
  L ∅ = 1 ∧
  ∀ C ∈ φ, ∀ R : Finset (Fin ℓ), (R ∪ C.pos ∪ C.neg).card ≤ d →
    ∑ A ∈ C.pos.powerset, L (R ∪ C.neg ∪ A) = 0

/-- Möbius transform `pHat L T := ∑_{S ⊆ Tᶜ} L S` over `ZMod 2`. -/
def pHat {ℓ : ℕ} (L : Finset (Fin ℓ) → ZMod 2) (T : Finset (Fin ℓ)) : ZMod 2 :=
  ∑ S ∈ Tᶜ.powerset, L S

/-- Equality-gadget pattern matrix `A_{X, Y} = ∑_T pHat L T * ∏_{i ∈ T} [X_i = Y_i]` over
`ZMod 2`. -/
def patternMatrix {ℓ : ℕ} (L : Finset (Fin ℓ) → ZMod 2) (t : ℕ) :
    Matrix (Fin ℓ → BitString t) (Fin ℓ → BitString t) (ZMod 2) :=
  fun X Y => ∑ T : Finset (Fin ℓ), pHat L T * ∏ i ∈ T, (if X i = Y i then 1 else 0)

theorem patternMatrix_transpose {ℓ : ℕ} (L : Finset (Fin ℓ) → ZMod 2) (t : ℕ) :
    (patternMatrix L t).transpose = patternMatrix L t := by
  ext X Y
  simp only [Matrix.transpose_apply, patternMatrix]
  refine Finset.sum_congr rfl fun T _ => ?_
  congr 1
  exact Finset.prod_congr rfl fun _ _ => by simp [eq_comm]

private theorem patternMatrix_dual_eval {ℓ : ℕ} (L : Finset (Fin ℓ) → ZMod 2) (t : ℕ)
    (X Y : Fin ℓ → BitString t) :
    patternMatrix L t X Y =
      ∑ S : Finset (Fin ℓ), L S * ∏ i ∈ Sᶜ, (if X i = Y i then 0 else 1) := by
  let z : Fin ℓ → ZMod 2 := fun i => if X i = Y i then 1 else 0
  have h1z : ∀ i : Fin ℓ, (1 + z i : ZMod 2) = if X i = Y i then 0 else 1 := fun i => by
    by_cases h : X i = Y i
    · simp only [z, h, ↓reduceIte]; exact zmod2_self_add 1
    · simp only [z, h, ↓reduceIte, add_zero]
  have hprod_expand : ∀ S : Finset (Fin ℓ),
      (∏ i ∈ Sᶜ, (if X i = Y i then (0 : ZMod 2) else 1)) =
      ∑ T ∈ Sᶜ.powerset, ∏ i ∈ T, z i := fun S => by
    calc ∏ i ∈ Sᶜ, (if X i = Y i then (0 : ZMod 2) else 1)
        = ∏ i ∈ Sᶜ, (1 + z i) := Finset.prod_congr rfl fun i _ => (h1z i).symm
      _ = ∑ T ∈ Sᶜ.powerset, ∏ i ∈ T, z i := Finset.prod_one_add Sᶜ
  calc patternMatrix L t X Y
      = ∑ T : Finset (Fin ℓ), ∑ S ∈ Tᶜ.powerset, L S * ∏ i ∈ T, z i := by
        simp only [patternMatrix, pHat, Finset.sum_mul]
        rfl
    _ = ∑ T : Finset (Fin ℓ), ∑ S : Finset (Fin ℓ),
          if T ⊆ Sᶜ then L S * ∏ i ∈ T, z i else 0 := by
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext S
        simp [Finset.subset_compl_comm]
    _ = ∑ S : Finset (Fin ℓ), ∑ T : Finset (Fin ℓ),
          if T ⊆ Sᶜ then L S * ∏ i ∈ T, z i else 0 := Finset.sum_comm
    _ = ∑ S : Finset (Fin ℓ), L S * ∑ T ∈ Sᶜ.powerset, ∏ i ∈ T, z i := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [← Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext T; simp
    _ = ∑ S : Finset (Fin ℓ), L S * ∏ i ∈ Sᶜ, (if X i = Y i then 0 else 1) :=
        Finset.sum_congr rfl fun S _ => by rw [hprod_expand S]

private theorem zmod2_card_bitString (t : ℕ) (ht : 1 ≤ t) :
    (Fintype.card (BitString t) : ZMod 2) = 0 := by
  have hpow : Fintype.card (BitString t) = 2 ^ t := by simp
  rw [hpow]
  obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [Nat.pow_succ, Nat.cast_mul]
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := rfl
  rw [h2, mul_zero]

private theorem zmod2_card_bitString_sub_one (t : ℕ) (ht : 1 ≤ t) :
    ((Fintype.card (BitString t) - 1 : ℕ) : ZMod 2) = 1 := by
  have hpos : 1 ≤ Fintype.card (BitString t) := Fintype.card_pos
  have hz := zmod2_card_bitString t ht
  have hadd : ((Fintype.card (BitString t) - 1 : ℕ) : ZMod 2) + ((1 : ℕ) : ZMod 2) =
      (Fintype.card (BitString t) : ZMod 2) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hpos]
  rw [Nat.cast_one, hz] at hadd
  calc ((Fintype.card (BitString t) - 1 : ℕ) : ZMod 2)
      = ((Fintype.card (BitString t) - 1 : ℕ) : ZMod 2) + (1 + 1) := by
        rw [zmod2_self_add, add_zero]
    _ = (((Fintype.card (BitString t) - 1 : ℕ) : ZMod 2) + 1) + 1 := by ring
    _ = 0 + 1 := by rw [hadd]
    _ = 1 := zero_add 1

private theorem patternMatrix_inner_coord {ℓ t : ℕ} (ht : 1 ≤ t) (S₁ S₂ : Finset (Fin ℓ))
    (x y : BitString t) (i : Fin ℓ) :
    (∑ w : BitString t,
      (if i ∈ S₁ᶜ then (if x = w then (0 : ZMod 2) else 1) else 1) *
      (if i ∈ S₂ᶜ then (if w = y then (0 : ZMod 2) else 1) else 1)) =
    if i ∈ S₁ ∩ S₂ then 0
      else if i ∈ S₁ᶜ ∩ S₂ᶜ then (if x = y then 1 else 0) else 1 := by
  have hcard0 := zmod2_card_bitString t ht
  have hcard1 := zmod2_card_bitString_sub_one t ht
  by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂
  · have hc1 : i ∉ S₁ᶜ := by simpa using h1
    have hc2 : i ∉ S₂ᶜ := by simpa using h2
    have hin : i ∈ S₁ ∩ S₂ := Finset.mem_inter.2 ⟨h1, h2⟩
    simp only [hin, ↓reduceIte, hc1, hc2, one_mul]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard0]
  · have hc1 : i ∉ S₁ᶜ := by simpa using h1
    have hc2 : i ∈ S₂ᶜ := by simpa using h2
    have hin : i ∉ S₁ ∩ S₂ := fun h => h2 (Finset.mem_inter.1 h).2
    have hcin : i ∉ S₁ᶜ ∩ S₂ᶜ := fun h => hc1 (Finset.mem_inter.1 h).1
    simp only [hin, hcin, ↓reduceIte, hc1, hc2, one_mul]
    calc ∑ w : BitString t, (if w = y then (0 : ZMod 2) else 1)
        = ∑ w ∈ Finset.univ.erase y, (1 : ZMod 2) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y)]
          simp only [↓reduceIte, zero_add]
          exact Finset.sum_congr rfl fun w hw => by simp [(Finset.mem_erase.1 hw).1]
      _ = ((Fintype.card (BitString t) - 1 : ℕ) : ZMod 2) := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ _)]
      _ = 1 := hcard1
  · have hc1 : i ∈ S₁ᶜ := by simpa using h1
    have hc2 : i ∉ S₂ᶜ := by simpa using h2
    have hin : i ∉ S₁ ∩ S₂ := fun h => h1 (Finset.mem_inter.1 h).1
    have hcin : i ∉ S₁ᶜ ∩ S₂ᶜ := fun h => hc2 (Finset.mem_inter.1 h).2
    simp only [hin, hcin, ↓reduceIte, hc1, hc2, mul_one]
    calc ∑ w : BitString t, (if x = w then (0 : ZMod 2) else 1)
        = ∑ w ∈ Finset.univ.erase x, (1 : ZMod 2) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
          simp only [↓reduceIte, zero_add]
          exact Finset.sum_congr rfl fun w hw => by simp [(Finset.mem_erase.1 hw).1.symm]
      _ = ((Fintype.card (BitString t) - 1 : ℕ) : ZMod 2) := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ _)]
      _ = 1 := hcard1
  · have hc1 : i ∈ S₁ᶜ := by simpa using h1
    have hc2 : i ∈ S₂ᶜ := by simpa using h2
    have hin : i ∉ S₁ ∩ S₂ := fun h => h1 (Finset.mem_inter.1 h).1
    have hcin : i ∈ S₁ᶜ ∩ S₂ᶜ := Finset.mem_inter.2 ⟨hc1, hc2⟩
    simp only [hin, hcin, ↓reduceIte, hc1, hc2]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      calc ∑ w : BitString t, (if x = w then (0 : ZMod 2) else 1) * (if w = x then 0 else 1)
          = ∑ w ∈ Finset.univ.erase x, (1 : ZMod 2) := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
            simp only [↓reduceIte, mul_zero, zero_add]
            exact Finset.sum_congr rfl fun w hw => by
              have hne : w ≠ x := (Finset.mem_erase.1 hw).1
              simp [hne, hne.symm]
        _ = 1 := by
            simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, nsmul_eq_mul, mul_one]
            exact hcard1
    · simp only [hxy, ↓reduceIte]
      have hex1 : x ∈ Finset.univ := Finset.mem_univ _
      have hex2 : y ∈ Finset.univ.erase x := Finset.mem_erase.2 ⟨Ne.symm hxy, Finset.mem_univ _⟩
      have hsum_ne2 : (∑ w : BitString t,
          (if x = w then (0 : ZMod 2) else 1) * (if w = y then 0 else 1)) =
          ((Fintype.card (BitString t) - 2 : ℕ) : ZMod 2) := by
        rw [← Finset.add_sum_erase Finset.univ _ hex1]
        simp only [↓reduceIte, zero_mul, zero_add]
        rw [← Finset.add_sum_erase (Finset.univ.erase x) _ hex2]
        simp only [↓reduceIte, mul_zero, zero_add]
        have hrest : ∀ w ∈ (Finset.univ.erase x).erase y,
            (if x = w then (0 : ZMod 2) else 1) * (if w = y then 0 else 1) = 1 := by
          intro w hw
          have hwy : w ≠ y := (Finset.mem_erase.1 hw).1
          have hwx : w ≠ x := (Finset.mem_erase.1 (Finset.mem_erase.1 hw).2).1
          simp [hwx.symm, hwy]
        rw [Finset.sum_congr rfl hrest, Finset.sum_const,
          Finset.card_erase_of_mem hex2, Finset.card_erase_of_mem hex1, Finset.card_univ]
        have hsub2 : Fintype.card (BitString t) - 1 - 1 = Fintype.card (BitString t) - 2 := by
          omega
        rw [hsub2, nsmul_eq_mul, mul_one]
      rw [hsum_ne2]
      have hge2 : 2 ≤ Fintype.card (BitString t) := by
        have hpow : 2 ^ 1 ≤ 2 ^ t := Nat.pow_le_pow_right two_pos ht
        simpa using hpow
      have h2 : ((Fintype.card (BitString t) - 2 : ℕ) : ZMod 2) + ((2 : ℕ) : ZMod 2) =
          (Fintype.card (BitString t) : ZMod 2) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hge2]
      have hz2 : ((2 : ℕ) : ZMod 2) = 0 := rfl
      rw [hz2, add_zero, hcard0] at h2
      exact h2

private theorem patternMatrix_prod_eval {ℓ t : ℕ} (ht : 1 ≤ t) (S₁ S₂ : Finset (Fin ℓ))
    (X Y : Fin ℓ → BitString t) :
    (∑ W : Fin ℓ → BitString t,
      (∏ i ∈ S₁ᶜ, (if X i = W i then (0 : ZMod 2) else 1)) *
      (∏ i ∈ S₂ᶜ, (if W i = Y i then (0 : ZMod 2) else 1))) =
    ∏ i : Fin ℓ, (if i ∈ S₁ ∩ S₂ then (0 : ZMod 2)
      else if i ∈ S₁ᶜ ∩ S₂ᶜ then (if X i = Y i then 1 else 0) else 1) := by
  let factor : Finset (Fin ℓ) → Fin ℓ → BitString t → BitString t → ZMod 2 := fun S i a b =>
    if i ∈ Sᶜ then (if a = b then 0 else 1) else 1
  have hprod_rewrite : ∀ W : Fin ℓ → BitString t,
      (∏ i ∈ S₁ᶜ, (if X i = W i then (0 : ZMod 2) else 1)) *
      (∏ i ∈ S₂ᶜ, (if W i = Y i then (0 : ZMod 2) else 1)) =
      ∏ i : Fin ℓ, (factor S₁ i (X i) (W i) * factor S₂ i (W i) (Y i)) := by
    intro W
    have h1 : (∏ i ∈ S₁ᶜ, (if X i = W i then (0 : ZMod 2) else 1)) =
        ∏ i : Fin ℓ, factor S₁ i (X i) (W i) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin ℓ))
        (fun i => i ∈ S₁ᶜ)]
      have hpart2 : (∏ i ∈ Finset.univ.filter (fun i => i ∉ S₁ᶜ), factor S₁ i (X i) (W i)) = 1 :=
        Finset.prod_eq_one fun i hi => by
          have hni : i ∉ S₁ᶜ := (Finset.mem_filter.1 hi).2
          simp only [factor, hni, ↓reduceIte]
      have hpart1 : (∏ i ∈ Finset.univ.filter (fun i => i ∈ S₁ᶜ), factor S₁ i (X i) (W i)) =
          ∏ i ∈ S₁ᶜ, (if X i = W i then (0 : ZMod 2) else 1) := by
        refine Finset.prod_congr (by ext i; simp) fun i hi => ?_
        have hii : i ∈ S₁ᶜ := by simpa using hi
        simp only [factor, hii, ↓reduceIte]
      rw [hpart1, hpart2, mul_one]
    have h2 : (∏ i ∈ S₂ᶜ, (if W i = Y i then (0 : ZMod 2) else 1)) =
        ∏ i : Fin ℓ, factor S₂ i (W i) (Y i) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin ℓ))
        (fun i => i ∈ S₂ᶜ)]
      have hpart2 : (∏ i ∈ Finset.univ.filter (fun i => i ∉ S₂ᶜ), factor S₂ i (W i) (Y i)) = 1 :=
        Finset.prod_eq_one fun i hi => by
          have hni : i ∉ S₂ᶜ := (Finset.mem_filter.1 hi).2
          simp only [factor, hni, ↓reduceIte]
      have hpart1 : (∏ i ∈ Finset.univ.filter (fun i => i ∈ S₂ᶜ), factor S₂ i (W i) (Y i)) =
          ∏ i ∈ S₂ᶜ, (if W i = Y i then (0 : ZMod 2) else 1) := by
        refine Finset.prod_congr (by ext i; simp) fun i hi => ?_
        have hii : i ∈ S₂ᶜ := by simpa using hi
        simp only [factor, hii, ↓reduceIte]
      rw [hpart1, hpart2, mul_one]
    rw [h1, h2, Finset.prod_mul_distrib]
  simp_rw [hprod_rewrite]
  rw [(Fintype.prod_sum (fun i w => factor S₁ i (X i) w * factor S₂ i w (Y i))).symm]
  exact Finset.prod_congr rfl fun i _ => patternMatrix_inner_coord ht S₁ S₂ (X i) (Y i) i

private theorem patternMatrix_sq_swap {ℓ t : ℕ} (ht : 1 ≤ t)
    (L : Finset (Fin ℓ) → ZMod 2) (X Y : Fin ℓ → BitString t) :
    (∑ W : Fin ℓ → BitString t,
      (∑ S₁ : Finset (Fin ℓ), L S₁ * ∏ i ∈ S₁ᶜ, (if X i = W i then (0 : ZMod 2) else 1)) *
      (∑ S₂ : Finset (Fin ℓ), L S₂ * ∏ i ∈ S₂ᶜ, (if W i = Y i then (0 : ZMod 2) else 1))) =
      ∑ p : Finset (Fin ℓ) × Finset (Fin ℓ),
        L p.1 * L p.2 *
          ∏ i : Fin ℓ, (if i ∈ p.1 ∩ p.2 then (0 : ZMod 2)
            else if i ∈ p.1ᶜ ∩ p.2ᶜ then (if X i = Y i then 1 else 0) else 1) := by
  let A₁ : (Fin ℓ → BitString t) → Finset (Fin ℓ) → ZMod 2 := fun W S₁ =>
    ∏ i ∈ S₁ᶜ, (if X i = W i then (0 : ZMod 2) else 1)
  let A₂ : (Fin ℓ → BitString t) → Finset (Fin ℓ) → ZMod 2 := fun W S₂ =>
    ∏ i ∈ S₂ᶜ, (if W i = Y i then (0 : ZMod 2) else 1)
  rw [Fintype.sum_prod_type]
  calc ∑ W : Fin ℓ → BitString t,
        (∑ S₁ : Finset (Fin ℓ), L S₁ * A₁ W S₁) *
        (∑ S₂ : Finset (Fin ℓ), L S₂ * A₂ W S₂)
      = ∑ W, ∑ S₁, ∑ S₂, (L S₁ * L S₂) * (A₁ W S₁ * A₂ W S₂) := by
        refine Finset.sum_congr rfl fun W _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun S₁ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ S₁, ∑ S₂, (L S₁ * L S₂) * ∑ W, A₁ W S₁ * A₂ W S₂ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S₁ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
    _ = ∑ S₁, ∑ S₂, L S₁ * L S₂ *
          ∏ i : Fin ℓ, (if i ∈ S₁ ∩ S₂ then (0 : ZMod 2)
            else if i ∈ S₁ᶜ ∩ S₂ᶜ then (if X i = Y i then 1 else 0) else 1) :=
        Finset.sum_congr rfl fun S₁ _ => Finset.sum_congr rfl fun S₂ _ => by
          rw [patternMatrix_prod_eval ht S₁ S₂ X Y]

/-- Every pattern matrix induced by a function `L` with `L ∅ = 1` is an involution over `ZMod 2`
for all block sizes `t ≥ 1`. -/
theorem patternMatrix_sq_eq_one {ℓ : ℕ} (L : Finset (Fin ℓ) → ZMod 2) (hL0 : L ∅ = 1)
    (t : ℕ) (ht : 1 ≤ t) :
    patternMatrix L t * patternMatrix L t = 1 := by
  ext X Y
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [patternMatrix_dual_eval]
  let symTerm : Finset (Fin ℓ) → Finset (Fin ℓ) → ZMod 2 := fun S₁ S₂ =>
    L S₁ * L S₂ *
      ∏ i : Fin ℓ, (if i ∈ S₁ ∩ S₂ then (0 : ZMod 2)
        else if i ∈ S₁ᶜ ∩ S₂ᶜ then (if X i = Y i then 1 else 0) else 1)
  rw [patternMatrix_sq_swap ht L X Y]
  have hsym_comm : ∀ S₁ S₂ : Finset (Fin ℓ), symTerm S₁ S₂ = symTerm S₂ S₁ := fun S₁ S₂ => by
    simp only [symTerm]
    rw [mul_comm (L S₁) (L S₂), Finset.inter_comm S₁ S₂, Finset.inter_comm S₁ᶜ S₂ᶜ]
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Finset (Fin ℓ) × Finset (Fin ℓ))) (fun p => p.1 = p.2)]
  have hoff_zero :
      (∑ p ∈ Finset.univ.filter (fun p : Finset (Fin ℓ) × Finset (Fin ℓ) => p.1 ≠ p.2),
        symTerm p.1 p.2) = 0 := by
    refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => by
      change symTerm p.1 p.2 + symTerm p.2 p.1 = 0
      rw [hsym_comm p.2 p.1]
      exact zmod2_self_add _) (fun p hp _ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      intro heq
      exact hp (congrArg Prod.fst heq).symm) (fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact Ne.symm hp) (fun _ _ => by simp)
  have hnot_eq :
      Finset.univ.filter (fun p : Finset (Fin ℓ) × Finset (Fin ℓ) => ¬p.1 = p.2) =
      Finset.univ.filter (fun p : Finset (Fin ℓ) × Finset (Fin ℓ) => p.1 ≠ p.2) := by
    ext p; simp
  rw [hnot_eq, hoff_zero, add_zero]
  have hdiag :
      (∑ p ∈ Finset.univ.filter (fun p : Finset (Fin ℓ) × Finset (Fin ℓ) => p.1 = p.2),
        symTerm p.1 p.2) = symTerm ∅ ∅ := by
    rw [Finset.sum_eq_single (∅, ∅)]
    · intro p hp hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hp1 : p.1 ≠ ∅ := fun h => hne (Prod.ext h (hp.symm.trans h))
      rcases Finset.nonempty_iff_ne_empty.2 hp1 with ⟨i, hi⟩
      simp only [symTerm, ← hp, Finset.inter_self]
      have hprod0 : (∏ j : Fin ℓ, (if j ∈ p.1 then (0 : ZMod 2)
          else if j ∈ p.1ᶜ then (if X j = Y j then 1 else 0) else 1)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      rw [hprod0, mul_zero]
    · simp
  rw [hdiag]
  simp only [symTerm, hL0, one_mul, Finset.inter_empty, Finset.notMem_empty, ↓reduceIte,
    Finset.compl_empty, Finset.inter_univ, Finset.mem_univ]
  by_cases hXY : X = Y
  · subst hXY; simp
  · simp only [hXY, ↓reduceIte]
    have hex : ∃ i : Fin ℓ, X i ≠ Y i := by
      by_contra hnot; apply hXY; funext i; by_contra hdi; exact hnot ⟨i, hdi⟩
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- **Pattern-matrix clause factorization**: whenever `C ∈ φ` is falsified by
`i ↦ decide (X i = Y i)`, every subset `T` intersecting `C.pos` vanishes, and by the degree-`d`
`𝔽₂`-design property every `U` disjoint from `C.pos ∪ C.neg` with `|U| ≥ ℓ - d` has zero total
coefficient, leaving rank at most `∑_{|U| < ℓ - d} (2 ^ t) ^ |U|`. -/
theorem patternMatrix_clause_factor {ℓ d t : ℕ}
    {φ : Finset (CNFClause ℓ)} {L : Finset (Fin ℓ) → ZMod 2}
    (hdes : IsF2Design φ d L) {C : CNFClause ℓ} (hC : C ∈ φ) :
    let SmallU := Finset.univ.filter (fun U : Finset (Fin ℓ) =>
      Disjoint U (C.pos ∪ C.neg) ∧ U.card < ℓ - d)
    let r := ∑ U ∈ SmallU, (2 ^ t) ^ U.card
    ∃ (Pc : Matrix (Fin ℓ → BitString t) (Fin r) (ZMod 2))
      (Qc : Matrix (Fin r) (Fin ℓ → BitString t) (ZMod 2)),
      ∀ X Y : Fin ℓ → BitString t,
        C.falsified (fun i => decide (X i = Y i)) →
        patternMatrix L t X Y = (Pc * Qc) X Y := by
  intro SmallU r
  let coeff : Finset (Fin ℓ) → ZMod 2 := fun U => ∑ B ∈ C.neg.powerset, pHat L (U ∪ B)
  have hcoeff_zero : ∀ U : Finset (Fin ℓ), Disjoint U (C.pos ∪ C.neg) → ℓ - d ≤ U.card →
      coeff U = 0 := by
    intro U hdisj hcard
    have hsum_b : ∀ S : Finset (Fin ℓ),
        (∑ B ∈ C.neg.powerset, (if S ⊆ (U ∪ B)ᶜ then (1 : ZMod 2) else 0)) =
        if Disjoint S U ∧ C.neg ⊆ S then 1 else 0 := by
      intro S
      rw [← Finset.sum_filter]
      by_cases hcond : Disjoint S U ∧ C.neg ⊆ S
      · simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
        have huniq : C.neg.powerset.filter (fun B => S ⊆ (U ∪ B)ᶜ) = {∅} := by
          ext B
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
          constructor
          · intro h
            have hdisjBS : Disjoint S B := (Finset.disjoint_union_right.1
              (Finset.subset_compl_iff_disjoint_right.1 h.2)).2
            exact Finset.eq_empty_of_forall_notMem fun x hx =>
              Finset.disjoint_left.1 hdisjBS (hcond.2 (h.1 hx)) hx
          · intro h; subst h
            exact ⟨Finset.empty_subset _, Finset.subset_compl_iff_disjoint_right.2
              (Finset.disjoint_union_right.2 ⟨hcond.1, Finset.disjoint_empty_right _⟩)⟩
        rw [huniq, Finset.sum_singleton]
      · simp only [hcond, ↓reduceIte]
        by_cases hSU : Disjoint S U
        · have hnot : ¬ C.neg ⊆ S := fun hs => hcond ⟨hSU, hs⟩
          rcases Finset.not_subset.1 hnot with ⟨x, hxneg, hxS⟩
          refine Finset.sum_involution (fun B _ => if x ∈ B then B.erase x else insert x B)
            (fun _ _ => zmod2_self_add 1) (fun B _ _ => by
              by_cases hxB : x ∈ B <;> simp only [hxB, ↓reduceIte]
              · intro h; have : x ∈ B.erase x := by rw [h]; exact hxB
                exact Finset.notMem_erase _ _ this
              · intro h; have : x ∈ B := by rw [← h]; exact Finset.mem_insert_self _ _
                exact hxB this)
            (fun B hB => by
              simp only [Finset.mem_filter, Finset.mem_powerset,
                Finset.subset_compl_iff_disjoint_right, Finset.disjoint_union_right] at hB ⊢
              by_cases hxB : x ∈ B <;> simp only [hxB, ↓reduceIte]
              · exact ⟨Finset.Subset.trans (Finset.erase_subset _ _) hB.1,
                  hB.2.1, hB.2.2.mono_right (Finset.erase_subset _ _)⟩
              · exact ⟨Finset.insert_subset_iff.2 ⟨hxneg, hB.1⟩,
                  hB.2.1, Finset.disjoint_insert_right.2 ⟨hxS, hB.2.2⟩⟩)
            (fun B _ => by
              by_cases hxB : x ∈ B <;> simp only [hxB, ↓reduceIte]
              · simp [Finset.insert_erase hxB]
              · simp [Finset.erase_insert hxB])
        · have hem : C.neg.powerset.filter (fun B => S ⊆ (U ∪ B)ᶜ) = ∅ := by
            ext B
            simp only [Finset.mem_filter, Finset.mem_powerset, Finset.notMem_empty, iff_false,
              Finset.subset_compl_iff_disjoint_right, Finset.disjoint_union_right]
            exact fun h => absurd h.2.1 hSU
          rw [hem, Finset.sum_empty]
    have hcoeff_lhs : coeff U =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin ℓ) => Disjoint S U ∧ C.neg ⊆ S), L S := by
      calc coeff U
          = ∑ B ∈ C.neg.powerset, ∑ S : Finset (Fin ℓ),
              (if S ⊆ (U ∪ B)ᶜ then (1 : ZMod 2) else 0) * L S := by
            refine Finset.sum_congr rfl fun B _ => ?_
            simp only [pHat]
            have hfilt : Finset.univ.filter (fun S : Finset (Fin ℓ) => S ⊆ (U ∪ B)ᶜ) =
                (U ∪ B)ᶜ.powerset := by ext S; simp
            rw [← hfilt, Finset.sum_filter]
            exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
        _ = ∑ S : Finset (Fin ℓ),
              (∑ B ∈ C.neg.powerset, (if S ⊆ (U ∪ B)ᶜ then (1 : ZMod 2) else 0)) * L S := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul ..).symm
        _ = ∑ S : Finset (Fin ℓ), (if Disjoint S U ∧ C.neg ⊆ S then L S else 0) :=
            Finset.sum_congr rfl fun S _ => by rw [hsum_b S]; split_ifs <;> simp
        _ = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin ℓ) => Disjoint S U ∧ C.neg ⊆ S), L S :=
            (Finset.sum_filter ..).symm
    have hcoeff_rhs :
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin ℓ) => Disjoint S U ∧ C.neg ⊆ S), L S) =
        ∑ R ∈ (U ∪ C.pos ∪ C.neg)ᶜ.powerset, ∑ A ∈ C.pos.powerset, L (R ∪ C.neg ∪ A) := by
      symm
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun p _ => p.1 ∪ C.neg ∪ p.2) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro p hp
        rcases Finset.mem_product.1 hp with ⟨hR, hA⟩
        have hRc := Finset.subset_compl_iff_disjoint_right.1 (Finset.mem_powerset.1 hR)
        have hAU : Disjoint p.2 U := Finset.disjoint_left.2 fun x hx2 hxU =>
          Finset.disjoint_left.1 hdisj hxU (Finset.mem_union_left _ (Finset.mem_powerset.1 hA hx2))
        have hUn : Disjoint C.neg U := Finset.disjoint_left.2 fun x hxn hxU =>
          Finset.disjoint_left.1 hdisj hxU (Finset.mem_union_right _ hxn)
        have hRU : Disjoint p.1 U := Finset.disjoint_left.2 fun x hx1 hxU =>
          Finset.disjoint_left.1 hRc hx1 (Finset.mem_union_left _ (Finset.mem_union_left _ hxU))
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨hRU, hUn⟩, hAU⟩,
          Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_product.1 hp₁ with ⟨hR₁, hA₁⟩
        rcases Finset.mem_product.1 hp₂ with ⟨hR₂, hA₂⟩
        have hAs₁ := Finset.mem_powerset.1 hA₁
        have hAs₂ := Finset.mem_powerset.1 hA₂
        have hR_eq : ∀ p : Finset (Fin ℓ) × Finset (Fin ℓ),
            p.1 ⊆ (U ∪ C.pos ∪ C.neg)ᶜ → p.2 ⊆ C.pos →
            (p.1 ∪ C.neg ∪ p.2) ∩ (U ∪ C.pos ∪ C.neg)ᶜ = p.1 := fun p h1 h2 => by
          ext x
          simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
          constructor
          · rintro ⟨(hx | hx) | hx, hnot⟩
            · exact hx
            · exact absurd (Or.inr hx) hnot
            · exact absurd (Or.inl (Or.inr (h2 hx))) hnot
          · intro hx
            exact ⟨Or.inl (Or.inl hx), by
              have hmc := Finset.mem_compl.1 (h1 hx)
              simp only [Finset.mem_union] at hmc; tauto⟩
        have hA_eq : ∀ p : Finset (Fin ℓ) × Finset (Fin ℓ),
            p.1 ⊆ (U ∪ C.pos ∪ C.neg)ᶜ → p.2 ⊆ C.pos →
            (p.1 ∪ C.neg ∪ p.2) ∩ C.pos = p.2 := fun p h1 h2 => by
          ext x
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨(hx | hx) | hx, hpos⟩
            · have hnot : x ∉ U ∪ C.pos ∪ C.neg := Finset.mem_compl.1 (h1 hx)
              exact absurd (Finset.mem_union_left _ (Finset.mem_union_right _ hpos)) hnot
            · exact absurd hpos (Finset.disjoint_right.1 C.disj hx)
            · exact hx
          · intro hx
            exact ⟨Or.inr hx, h2 hx⟩
        ext x
        · have := congrArg (fun S => S ∩ (U ∪ C.pos ∪ C.neg)ᶜ) heq
          rw [hR_eq p₁ (Finset.mem_powerset.1 hR₁) hAs₁,
            hR_eq p₂ (Finset.mem_powerset.1 hR₂) hAs₂] at this
          exact Finset.ext_iff.1 this x
        · have := congrArg (fun S => S ∩ C.pos) heq
          rw [hA_eq p₁ (Finset.mem_powerset.1 hR₁) hAs₁,
            hA_eq p₂ (Finset.mem_powerset.1 hR₂) hAs₂] at this
          exact Finset.ext_iff.1 this x
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        refine ⟨(S \ (U ∪ C.pos ∪ C.neg), S ∩ C.pos), Finset.mem_product.2 ⟨?_, ?_⟩, ?_⟩
        · rw [Finset.mem_powerset, Finset.subset_compl_iff_disjoint_right]
          exact Finset.disjoint_left.2 fun _ hx1 hx2 => (Finset.mem_sdiff.1 hx1).2 hx2
        · exact Finset.mem_powerset.2 Finset.inter_subset_right
        · ext x
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
          constructor
          · rintro ((⟨hx, _⟩ | hx) | ⟨hx, _⟩) <;> [exact hx; exact hS.2 hx; exact hx]
          · intro hx
            by_cases hxpn : x ∈ U ∪ C.pos ∪ C.neg
            · rcases Finset.mem_union.1 hxpn with hup | hn
              · rcases Finset.mem_union.1 hup with hu | hp
                · exact absurd hu (Finset.disjoint_left.1 hS.1 hx)
                · exact Or.inr ⟨hx, hp⟩
              · exact Or.inl (Or.inr hn)
            · exact Or.inl (Or.inl ⟨hx, by simp only [Finset.mem_union] at hxpn; tauto⟩)
    rw [hcoeff_lhs, hcoeff_rhs]
    refine Finset.sum_eq_zero fun R hR => ?_
    have hRc := Finset.subset_compl_iff_disjoint_right.1 (Finset.mem_powerset.1 hR)
    have hsubU : R ∪ C.pos ∪ C.neg ⊆ Uᶜ := by
      intro x hx
      rw [Finset.mem_compl]
      rcases Finset.mem_union.1 hx with hxp | hn
      · rcases Finset.mem_union.1 hxp with hr | hp
        · exact fun hxU => Finset.disjoint_left.1 hRc hr
            (Finset.mem_union_left _ (Finset.mem_union_left _ hxU))
        · exact fun hxU => Finset.disjoint_left.1 hdisj hxU (Finset.mem_union_left _ hp)
      · exact fun hxU => Finset.disjoint_left.1 hdisj hxU (Finset.mem_union_right _ hn)
    have hcard_R : (R ∪ C.pos ∪ C.neg).card ≤ d := by
      have h1 : (R ∪ C.pos ∪ C.neg).card ≤ Uᶜ.card := Finset.card_le_card hsubU
      have h2 : Uᶜ.card = ℓ - U.card := by simpa using Finset.card_compl U
      have h3 : U.card ≤ ℓ := by simpa using Finset.card_le_univ U
      omega
    exact hdes.2 C hC R hcard_R
  let IdxC := Σ U : {U : Finset (Fin ℓ) // U ∈ SmallU}, (U.1 → BitString t)
  have hcard_idxC : Fintype.card IdxC = r := by
    rw [Fintype.card_sigma]
    simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe]
    calc ∑ U : {U : Finset (Fin ℓ) // U ∈ SmallU}, (2 ^ t) ^ U.1.card
        = ∑ U ∈ SmallU.attach, (2 ^ t) ^ U.1.card := by rw [Finset.univ_eq_attach]
      _ = ∑ U ∈ SmallU, (2 ^ t) ^ U.card := Finset.sum_attach SmallU fun U => (2 ^ t) ^ U.card
  let eC : IdxC ≃ Fin r := Fintype.equivFinOfCardEq hcard_idxC
  let Pidx : Matrix (Fin ℓ → BitString t) IdxC (ZMod 2) := fun X idx =>
    coeff idx.1.1 * ∏ i : idx.1.1, (if X i.1 = idx.2 i then 1 else 0)
  let Qidx : Matrix IdxC (Fin ℓ → BitString t) (ZMod 2) := fun idx Y =>
    ∏ i : idx.1.1, (if idx.2 i = Y i.1 then 1 else 0)
  let Pc : Matrix (Fin ℓ → BitString t) (Fin r) (ZMod 2) := fun X b => Pidx X (eC.symm b)
  let Qc : Matrix (Fin r) (Fin ℓ → BitString t) (ZMod 2) := fun b Y => Qidx (eC.symm b) Y
  refine ⟨Pc, Qc, fun X Y hfal => ?_⟩
  have hmul : (Pc * Qc) X Y = ∑ idx : IdxC, Pidx X idx * Qidx idx Y := by
    rw [Matrix.mul_apply]
    exact Fintype.sum_equiv eC.symm _ (fun idx => Pidx X idx * Qidx idx Y) (fun _ => rfl)
  rw [hmul, Fintype.sum_sigma]
  have hsum_Z : ∀ U : {U : Finset (Fin ℓ) // U ∈ SmallU},
      (∑ Z : U.1 → BitString t, Pidx X ⟨U, Z⟩ * Qidx ⟨U, Z⟩ Y) =
      coeff U.1 * ∏ i ∈ U.1, (if X i = Y i then 1 else 0) := fun U => by
    calc ∑ Z : U.1 → BitString t,
          (coeff U.1 * ∏ i : U.1, (if X i.1 = Z i then (1 : ZMod 2) else 0)) *
          (∏ i : U.1, (if Z i = Y i.1 then (1 : ZMod 2) else 0))
        = coeff U.1 * ∑ Z : U.1 → BitString t,
            ∏ i : U.1, ((if X i.1 = Z i then (1 : ZMod 2) else 0) *
              (if Z i = Y i.1 then 1 else 0)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by rw [mul_assoc, Finset.prod_mul_distrib]
      _ = coeff U.1 * ∏ i : U.1, ∑ z : BitString t,
            (if X i.1 = z then (1 : ZMod 2) else 0) * (if z = Y i.1 then 1 else 0) := by
          rw [Fintype.prod_sum]
      _ = coeff U.1 * ∏ i : U.1, (if X i.1 = Y i.1 then 1 else 0) := by
          congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single (Y i.1)]
          · simp
          · intro z _ hz; simp [hz]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
      _ = coeff U.1 * ∏ i ∈ U.1, (if X i = Y i then 1 else 0) := by
          congr 1
          exact Finset.prod_coe_sort U.1 fun i => if X i = Y i then (1 : ZMod 2) else 0
  simp_rw [hsum_Z]
  have hrhs_small : (∑ U : {U : Finset (Fin ℓ) // U ∈ SmallU},
      coeff U.1 * ∏ i ∈ U.1, (if X i = Y i then 1 else 0)) =
      ∑ U ∈ SmallU, coeff U * ∏ i ∈ U, (if X i = Y i then 1 else 0) := by
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach SmallU fun U => coeff U * ∏ i ∈ U, (if X i = Y i then 1 else 0)
  rw [hrhs_small]
  have hpos_false : ∀ i ∈ C.pos, X i ≠ Y i := fun i hi => by
    simpa using hfal.1 i hi
  have hneg_true : ∀ i ∈ C.neg, X i = Y i := fun i hi => by
    simpa using hfal.2 i hi
  have hT_split : patternMatrix L t X Y =
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin ℓ) => Disjoint T C.pos),
        pHat L T * ∏ i ∈ T, (if X i = Y i then 1 else 0) := by
    simp only [patternMatrix]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T => Disjoint T C.pos)]
    have hzero : (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin ℓ) => ¬Disjoint T C.pos),
        pHat L T * ∏ i ∈ T, (if X i = Y i then (1 : ZMod 2) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun T hT => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_disjoint_iff] at hT
      rcases hT with ⟨i, hiT, hipos⟩
      have hprod0 : (∏ j ∈ T, (if X j = Y j then (1 : ZMod 2) else 0)) = 0 :=
        Finset.prod_eq_zero hiT (by simp [hpos_false i hipos])
      rw [hprod0, mul_zero]
    rw [hzero, add_zero]
  rw [hT_split]
  have hbij : (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin ℓ) => Disjoint T C.pos),
      pHat L T * ∏ i ∈ T, (if X i = Y i then 1 else 0)) =
      ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin ℓ) => Disjoint U (C.pos ∪ C.neg)),
        coeff U * ∏ i ∈ U, (if X i = Y i then 1 else 0) := by
    calc ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin ℓ) => Disjoint T C.pos),
          pHat L T * ∏ i ∈ T, (if X i = Y i then 1 else 0)
        = ∑ p ∈ (Finset.univ.filter (fun U : Finset (Fin ℓ) => Disjoint U (C.pos ∪ C.neg))) ×ˢ
            C.neg.powerset,
            pHat L (p.1 ∪ p.2) * ∏ i ∈ p.1 ∪ p.2, (if X i = Y i then 1 else 0) := by
          symm
          refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro p hp
            rcases Finset.mem_product.1 hp with ⟨hU, hB⟩
            have hUd := (Finset.mem_filter.1 hU).2
            have hBsub := Finset.mem_powerset.1 hB
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact Finset.disjoint_union_left.2
              ⟨(Finset.disjoint_union_right.1 hUd).1, C.disj.symm.mono_left hBsub⟩
          · intro p₁ hp₁ p₂ hp₂ heq
            rcases Finset.mem_product.1 hp₁ with ⟨hU₁, hB₁⟩
            rcases Finset.mem_product.1 hp₂ with ⟨hU₂, hB₂⟩
            have hUd₁ := (Finset.mem_filter.1 hU₁).2
            have hUd₂ := (Finset.mem_filter.1 hU₂).2
            have hB₁sub := Finset.mem_powerset.1 hB₁
            have hB₂sub := Finset.mem_powerset.1 hB₂
            have hsdiff : ∀ p : Finset (Fin ℓ) × Finset (Fin ℓ),
                Disjoint p.1 (C.pos ∪ C.neg) → p.2 ⊆ C.neg →
                (p.1 ∪ p.2) \ C.neg = p.1 := fun p hd hb => by
              ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
              constructor
              · rintro ⟨hx | hx, hn⟩
                · exact hx
                · exact absurd (hb hx) hn
              · intro hx
                exact ⟨Or.inl hx, fun hn =>
                  Finset.disjoint_left.1 hd hx (Finset.mem_union_right _ hn)⟩
            have hinter : ∀ p : Finset (Fin ℓ) × Finset (Fin ℓ),
                Disjoint p.1 (C.pos ∪ C.neg) → p.2 ⊆ C.neg →
                (p.1 ∪ p.2) ∩ C.neg = p.2 := fun p hd hb => by
              ext x; simp only [Finset.mem_inter, Finset.mem_union]
              constructor
              · rintro ⟨hx | hx, hn⟩
                · exact absurd (Finset.mem_union_right _ hn) (Finset.disjoint_left.1 hd hx)
                · exact hx
              · intro hx; exact ⟨Or.inr hx, hb hx⟩
            ext x
            · have := congrArg (fun S => S \ C.neg) heq
              rw [hsdiff p₁ hUd₁ hB₁sub, hsdiff p₂ hUd₂ hB₂sub] at this
              exact Finset.ext_iff.1 this x
            · have := congrArg (fun S => S ∩ C.neg) heq
              rw [hinter p₁ hUd₁ hB₁sub, hinter p₂ hUd₂ hB₂sub] at this
              exact Finset.ext_iff.1 this x
          · intro T hT
            have hTd := (Finset.mem_filter.1 hT).2
            refine ⟨(T \ C.neg, T ∩ C.neg), Finset.mem_product.2 ⟨?_, ?_⟩, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_union_right]
              exact ⟨hTd.mono_left Finset.sdiff_subset,
                Finset.disjoint_left.2 fun _ hx1 hx2 => (Finset.mem_sdiff.1 hx1).2 hx2⟩
            · exact Finset.mem_powerset.2 Finset.inter_subset_right
            · ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
              constructor
              · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
              · intro hx
                by_cases hn : x ∈ C.neg <;> [exact Or.inr ⟨hx, hn⟩; exact Or.inl ⟨hx, hn⟩]
      _ = ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin ℓ) => Disjoint U (C.pos ∪ C.neg)),
            ∑ B ∈ C.neg.powerset,
              pHat L (U ∪ B) * ∏ i ∈ U, (if X i = Y i then 1 else 0) := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun U hU => Finset.sum_congr rfl fun B hB => ?_
          have hUd := (Finset.mem_filter.1 hU).2
          have hBsub := Finset.mem_powerset.1 hB
          have hdisjUB : Disjoint U B := (Finset.disjoint_union_right.1 hUd).2.mono_right hBsub
          rw [Finset.prod_union hdisjUB]
          have hB1 : (∏ i ∈ B, (if X i = Y i then (1 : ZMod 2) else 0)) = 1 :=
            Finset.prod_eq_one fun i hi => by simp [hneg_true i (hBsub hi)]
          rw [hB1, mul_one]
      _ = ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin ℓ) => Disjoint U (C.pos ∪ C.neg)),
            coeff U * ∏ i ∈ U, (if X i = Y i then 1 else 0) :=
          Finset.sum_congr rfl fun _ _ => by simp only [coeff, Finset.sum_mul]
  rw [hbij, ← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun U : Finset (Fin ℓ) => Disjoint U (C.pos ∪ C.neg)))
    (fun U => U.card < ℓ - d)]
  have hsmall_filter : (Finset.univ.filter (fun U : Finset (Fin ℓ) =>
      Disjoint U (C.pos ∪ C.neg))).filter (fun U => U.card < ℓ - d) = SmallU := by
    ext U; simp [SmallU]
  have hzero_big : (∑ U ∈ (Finset.univ.filter (fun U : Finset (Fin ℓ) =>
      Disjoint U (C.pos ∪ C.neg))).filter (fun U => ¬U.card < ℓ - d),
      coeff U * ∏ i ∈ U, (if X i = Y i then (1 : ZMod 2) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun U hU => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
    rw [hcoeff_zero U hU.1 (Nat.le_of_not_lt hU.2), zero_mul]
  rw [hsmall_filter, hzero_big, add_zero]

private theorem choose_le_pow (n k : ℕ) : Nat.choose n k ≤ n ^ k := by
  have h1 : k.factorial * Nat.choose n k = Nat.descFactorial n k :=
    (Nat.descFactorial_eq_factorial_mul_choose n k).symm
  have h2 : Nat.descFactorial n k ≤ n ^ k := Nat.descFactorial_le_pow n k
  have hfac : 1 ≤ k.factorial := Nat.factorial_pos k
  calc Nat.choose n k = 1 * Nat.choose n k := (one_mul _).symm
    _ ≤ k.factorial * Nat.choose n k := Nat.mul_le_mul_right _ hfac
    _ = Nat.descFactorial n k := h1
    _ ≤ n ^ k := h2

private theorem geom_half_sum_le (X : ℕ) (f : ℕ → ℕ) (m : ℕ)
    (h : ∀ j < m, 2 ^ j * f j ≤ X) : ∑ j ∈ Finset.range m, f j ≤ 2 * X := by
  have hpow : 0 < 2 ^ m := pow_pos two_pos m
  have hmul : 2 ^ m * ∑ j ∈ Finset.range m, f j ≤ 2 ^ m * (2 * X) := by
    have hsplit : 2 ^ m * ∑ j ∈ Finset.range m, f j =
        ∑ j ∈ Finset.range m, 2 ^ (m - j) * (2 ^ j * f j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j < m := Finset.mem_range.1 hj
      calc 2 ^ m * f j = 2 ^ (m - j + j) * f j := by rw [Nat.sub_add_cancel hjm.le]
        _ = (2 ^ (m - j) * 2 ^ j) * f j := by rw [Nat.pow_add]
        _ = 2 ^ (m - j) * (2 ^ j * f j) := by ring
    have hle_sum : ∑ j ∈ Finset.range m, 2 ^ (m - j) * (2 ^ j * f j) ≤
        ∑ j ∈ Finset.range m, 2 ^ (m - j) * X :=
      Finset.sum_le_sum fun j hj => Nat.mul_le_mul_left _ (h j (Finset.mem_range.1 hj))
    have hgeo : ∑ j ∈ Finset.range m, 2 ^ (m - j) ≤ 2 ^ (m + 1) := by
      clear h hsplit hle_sum
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ']
        have hstep : ∑ j ∈ Finset.range m, 2 ^ (m + 1 - (j + 1)) =
            ∑ j ∈ Finset.range m, 2 ^ (m - j) :=
          Finset.sum_congr rfl fun _ _ => by rw [Nat.add_sub_add_right]
        rw [Nat.sub_zero, hstep]
        have hpow_succ' : 2 ^ (m + 1 + 1) = 2 ^ (m + 1) + 2 ^ (m + 1) := by
          rw [Nat.pow_succ]; ring
        omega
    calc 2 ^ m * ∑ j ∈ Finset.range m, f j
        ≤ ∑ j ∈ Finset.range m, 2 ^ (m - j) * X := hsplit ▸ hle_sum
      _ = (∑ j ∈ Finset.range m, 2 ^ (m - j)) * X := (Finset.sum_mul ..).symm
      _ ≤ 2 ^ (m + 1) * X := Nat.mul_le_mul_right X hgeo
      _ = 2 ^ m * (2 * X) := by rw [Nat.pow_succ]; ring
  exact Nat.le_of_mul_le_mul_left hmul hpow

private theorem smallU_sum_le {ℓ d t : ℕ} (hd : d < ℓ) (ht : 2 * ℓ ≤ 2 ^ t)
    (SmallU : Finset (Finset (Fin ℓ)))
    (hSmallU : ∀ U ∈ SmallU, U.card < ℓ - d) :
    (∑ U ∈ SmallU, (2 ^ t) ^ U.card) * (2 ^ t) ^ (d + 1) ≤
      2 * (2 ^ t) ^ ℓ * ℓ ^ (d + 1) := by
  let AllSmall := Finset.univ.filter (fun U : Finset (Fin ℓ) => U.card < ℓ - d)
  have hsub : SmallU ⊆ AllSmall := fun U hU =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hSmallU U hU⟩
  have hle_all : ∑ U ∈ SmallU, (2 ^ t) ^ U.card ≤ ∑ U ∈ AllSmall, (2 ^ t) ^ U.card :=
    Finset.sum_le_sum_of_subset hsub
  have hfib : ∑ U ∈ AllSmall, (2 ^ t) ^ U.card =
      ∑ s ∈ Finset.range (ℓ - d), (Nat.choose ℓ s) * (2 ^ t) ^ s := by
    have hpart : AllSmall =
        (Finset.range (ℓ - d)).biUnion (fun s => Finset.univ.powersetCard s) := by
      ext U
      simp only [AllSmall, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard]
      exact ⟨fun h => ⟨U.card, h, Finset.subset_univ _, rfl⟩, fun ⟨_, hs, _, heq⟩ => heq ▸ hs⟩
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun s _ => ?_
      have hcard :
          (Finset.univ.powersetCard s : Finset (Finset (Fin ℓ))).card = Nat.choose ℓ s := by
        simp [Finset.card_powersetCard]
      calc ∑ U ∈ (Finset.univ : Finset (Fin ℓ)).powersetCard s, (2 ^ t) ^ U.card
          = ∑ _ ∈ (Finset.univ : Finset (Fin ℓ)).powersetCard s, (2 ^ t) ^ s :=
            Finset.sum_congr rfl fun U hU => by rw [(Finset.mem_powersetCard.1 hU).2]
        _ = (Nat.choose ℓ s) * (2 ^ t) ^ s := by rw [Finset.sum_const, hcard, smul_eq_mul]
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro U ha hb
      exact hab ((Finset.mem_powersetCard.1 ha).2.symm.trans (Finset.mem_powersetCard.1 hb).2)
  have hrev : ∑ s ∈ Finset.range (ℓ - d), (Nat.choose ℓ s) * (2 ^ t) ^ s =
      ∑ j ∈ Finset.range (ℓ - d),
        (Nat.choose ℓ (ℓ - (d + 1 + j))) * (2 ^ t) ^ (ℓ - (d + 1 + j)) := by
    refine Finset.sum_bij (fun s _ => ℓ - d - 1 - s)
      (fun s hs => by rw [Finset.mem_range] at hs ⊢; omega)
      (fun s₁ hs₁ s₂ hs₂ heq => by rw [Finset.mem_range] at hs₁ hs₂; omega)
      (fun j hj => ⟨ℓ - d - 1 - j, Finset.mem_range.2 (by rw [Finset.mem_range] at hj; omega),
        by rw [Finset.mem_range] at hj; omega⟩)
      (fun s hs => by
        rw [Finset.mem_range] at hs
        have hidx : ℓ - (d + 1 + (ℓ - d - 1 - s)) = s := by omega
        rw [hidx])
  let f : ℕ → ℕ := fun j =>
    Nat.choose ℓ (ℓ - (d + 1 + j)) * (2 ^ t) ^ (ℓ - (d + 1 + j)) * (2 ^ t) ^ (d + 1)
  have hf_bound : ∀ j < ℓ - d, 2 ^ j * f j ≤ (2 ^ t) ^ ℓ * ℓ ^ (d + 1) := by
    intro j hj
    have hsub_le : d + 1 + j ≤ ℓ := by omega
    have hch : Nat.choose ℓ (ℓ - (d + 1 + j)) = Nat.choose ℓ (d + 1 + j) :=
      Nat.choose_symm hsub_le
    have hch_le : Nat.choose ℓ (d + 1 + j) ≤ ℓ ^ (d + 1 + j) := choose_le_pow ℓ (d + 1 + j)
    have h2l : 2 ^ j * ℓ ^ j ≤ (2 ^ t) ^ j := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left ht j
    have hexp : ℓ - (d + 1 + j) + (d + 1) + j = ℓ := by omega
    calc 2 ^ j * f j
        = 2 ^ j * (Nat.choose ℓ (d + 1 + j) * (2 ^ t) ^ (ℓ - (d + 1 + j)) * (2 ^ t) ^ (d + 1)) := by
          dsimp only [f]; rw [hch]
      _ ≤ 2 ^ j * (ℓ ^ (d + 1 + j) * (2 ^ t) ^ (ℓ - (d + 1 + j)) * (2 ^ t) ^ (d + 1)) := by
          gcongr
      _ = ℓ ^ (d + 1) * ((2 ^ j * ℓ ^ j) * ((2 ^ t) ^ (ℓ - (d + 1 + j)) * (2 ^ t) ^ (d + 1))) := by
          rw [Nat.pow_add ℓ (d + 1) j]; ring
      _ ≤ ℓ ^ (d + 1) * ((2 ^ t) ^ j * ((2 ^ t) ^ (ℓ - (d + 1 + j)) * (2 ^ t) ^ (d + 1))) := by
          gcongr
      _ = ℓ ^ (d + 1) * (2 ^ t) ^ (ℓ - (d + 1 + j) + (d + 1) + j) := by
          rw [← Nat.pow_add, ← Nat.pow_add]; ring_nf
      _ = (2 ^ t) ^ ℓ * ℓ ^ (d + 1) := by rw [hexp, mul_comm]
  have hgeo := geom_half_sum_le ((2 ^ t) ^ ℓ * ℓ ^ (d + 1)) f (ℓ - d) hf_bound
  have hmul_rhs : (∑ U ∈ SmallU, (2 ^ t) ^ U.card) * (2 ^ t) ^ (d + 1) ≤
      ∑ j ∈ Finset.range (ℓ - d), f j := by
    calc (∑ U ∈ SmallU, (2 ^ t) ^ U.card) * (2 ^ t) ^ (d + 1)
        ≤ (∑ U ∈ AllSmall, (2 ^ t) ^ U.card) * (2 ^ t) ^ (d + 1) :=
          Nat.mul_le_mul_right _ hle_all
      _ = (∑ j ∈ Finset.range (ℓ - d),
            Nat.choose ℓ (ℓ - (d + 1 + j)) * (2 ^ t) ^ (ℓ - (d + 1 + j))) * (2 ^ t) ^ (d + 1) := by
          rw [hfib, hrev]
      _ = ∑ j ∈ Finset.range (ℓ - d), f j := Finset.sum_mul ..
  calc (∑ U ∈ SmallU, (2 ^ t) ^ U.card) * (2 ^ t) ^ (d + 1)
      ≤ ∑ j ∈ Finset.range (ℓ - d), f j := hmul_rhs
    _ ≤ 2 * ((2 ^ t) ^ ℓ * ℓ ^ (d + 1)) := hgeo
    _ = 2 * (2 ^ t) ^ ℓ * ℓ ^ (d + 1) := by ring

/-! ### Reversible Pebbling and the Induction-Principle `𝔽₂`-Design -/

/-- Symmetric single-vertex pebble toggle on `Fin N`. -/
def toggleVertex {N : ℕ} (S : Finset (Fin N)) (x : Fin N) : Finset (Fin N) :=
  if x ∈ S then S.erase x else insert x S

private theorem toggleVertex_toggleVertex {N : ℕ} (S : Finset (Fin N)) (x : Fin N) :
    toggleVertex (toggleVertex S x) x = S := by
  by_cases hx : x ∈ S
  · simp [toggleVertex, hx]
  · simp [toggleVertex, hx]

private theorem mem_toggleVertex {N : ℕ} (S : Finset (Fin N)) (x y : Fin N) :
    y ∈ toggleVertex S x ↔ (if y = x then y ∉ S else y ∈ S) := by
  by_cases hyx : y = x
  · subst hyx; by_cases hx : y ∈ S <;> simp [toggleVertex, hx]
  · by_cases hx : x ∈ S <;> simp [toggleVertex, hx, hyx]

/-- Reversible pebbling closure on the line of `2 ^ d` vertices using at most `d` pebbles: vertex
`0` may be toggled freely, and vertex `i + 1` may be toggled whenever vertex `i` holds a pebble,
provided the resulting configuration has cardinality at most `d`. -/
inductive PebbleComp (d : ℕ) : Finset (Fin (2 ^ d)) → Prop
  /-- The empty pebble configuration. -/
  | empty : PebbleComp d ∅
  /-- One reversible pebble move preserving the pebble budget `≤ d`. -/
  | step {S : Finset (Fin (2 ^ d))} {x : Fin (2 ^ d)} :
      PebbleComp d S →
      (x.val = 0 ∨ ∃ _ : 0 < x.val, ⟨x.val - 1, by omega⟩ ∈ S) →
      (toggleVertex S x).card ≤ d →
      PebbleComp d (toggleVertex S x)

private theorem pebbleComp_card_le (d : ℕ) {S : Finset (Fin (2 ^ d))}
    (hS : PebbleComp d S) : S.card ≤ d := by
  cases hS with
  | empty => simp
  | step _ _ hc => exact hc

private def halfLow (d' : ℕ) (S : Finset (Fin (2 ^ (d' + 1)))) : Finset (Fin (2 ^ d')) :=
  Finset.univ.filter fun i : Fin (2 ^ d') => ⟨i.val, by rw [Nat.pow_succ]; omega⟩ ∈ S

private def halfHigh (d' : ℕ) (S : Finset (Fin (2 ^ (d' + 1)))) : Finset (Fin (2 ^ d')) :=
  Finset.univ.filter fun i : Fin (2 ^ d') => ⟨2 ^ d' + i.val, by rw [Nat.pow_succ]; omega⟩ ∈ S

private theorem halfLow_mem {d' : ℕ} (S : Finset (Fin (2 ^ (d' + 1)))) (i : Fin (2 ^ d')) :
    i ∈ halfLow d' S ↔ ⟨i.val, by rw [Nat.pow_succ]; omega⟩ ∈ S := by
  simp [halfLow]

private theorem halfHigh_mem {d' : ℕ} (S : Finset (Fin (2 ^ (d' + 1)))) (i : Fin (2 ^ d')) :
    i ∈ halfHigh d' S ↔ ⟨2 ^ d' + i.val, by rw [Nat.pow_succ]; omega⟩ ∈ S := by
  simp [halfHigh]

private theorem halfSplit_card_add (d' : ℕ) (S : Finset (Fin (2 ^ (d' + 1)))) :
    (halfLow d' S).card + (halfHigh d' S).card = S.card := by
  let f : Fin (2 ^ d') ⊕ Fin (2 ^ d') → Fin (2 ^ (d' + 1)) := fun s => match s with
    | .inl i => ⟨i.val, by rw [Nat.pow_succ]; omega⟩
    | .inr i => ⟨2 ^ d' + i.val, by rw [Nat.pow_succ]; omega⟩
  have hbij : (Finset.univ.filter fun s : Fin (2 ^ d') ⊕ Fin (2 ^ d') => f s ∈ S).card =
      S.card := by
    refine Finset.card_bij (fun s _ => f s) (fun _ hs => (Finset.mem_filter.1 hs).2)
      (fun a _ b _ hab => by
        rcases a with a | a <;> rcases b with b | b <;> simp only [f, Fin.mk.injEq] at hab
        · exact congrArg Sum.inl (Fin.ext hab)
        · omega
        · omega
        · exact congrArg Sum.inr (Fin.ext (by omega)))
      (fun x hx => by
        by_cases hxM : x.val < 2 ^ d'
        · exact ⟨Sum.inl ⟨x.val, hxM⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩, Fin.ext rfl⟩
        · have hx_off : x.val - 2 ^ d' < 2 ^ d' := by
            have hlt : 2 ^ d' + 2 ^ d' = 2 ^ (d' + 1) := by rw [Nat.pow_succ]; ring
            have hxl : x.val < 2 ^ d' + 2 ^ d' := by have := x.isLt; omega
            omega
          refine ⟨Sum.inr ⟨x.val - 2 ^ d', hx_off⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · convert hx using 1; ext; dsimp only [f]; omega
          · ext; dsimp only [f]; omega)
  have hsum_card : (Finset.univ.filter fun s : Fin (2 ^ d') ⊕ Fin (2 ^ d') => f s ∈ S).card =
      (halfLow d' S).card + (halfHigh d' S).card := by
    have hdisj : Disjoint
        ((halfLow d' S).map ⟨Sum.inl, Sum.inl_injective⟩)
        ((halfHigh d' S).map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hs1 hs2
      rcases hs1 with ⟨_, _, rfl⟩
      rcases hs2 with ⟨_, _, heq⟩
      cases heq
    have heq_set : (Finset.univ.filter fun s : Fin (2 ^ d') ⊕ Fin (2 ^ d') => f s ∈ S) =
        ((halfLow d' S).map ⟨Sum.inl, Sum.inl_injective⟩) ∪
        ((halfHigh d' S).map ⟨Sum.inr, Sum.inr_injective⟩) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_map, Function.Embedding.coeFn_mk, halfLow, halfHigh]
      rcases s with i | i
      · exact ⟨fun h => Or.inl ⟨i, h, rfl⟩,
          fun h => by
            rcases h with ⟨i', hi', h⟩ | ⟨_, _, h⟩
            · exact (Sum.inl.inj h) ▸ hi'
            · exact absurd h (by simp)⟩
      · exact ⟨fun h => Or.inr ⟨i, h, rfl⟩,
          fun h => by
            rcases h with ⟨_, _, h⟩ | ⟨i', hi', h⟩
            · exact absurd h (by simp)
            · exact (Sum.inr.inj h) ▸ hi'⟩
    rw [heq_set, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  rw [← hsum_card, hbij]

private theorem halfHigh_toggle_lt {d' : ℕ} (T : Finset (Fin (2 ^ (d' + 1))))
    {x : Fin (2 ^ (d' + 1))} (hxM : x.val < 2 ^ d') :
    halfHigh d' (toggleVertex T x) = halfHigh d' T := by
  ext i
  rw [halfHigh_mem, mem_toggleVertex, halfHigh_mem]
  have hne : (⟨2 ^ d' + i.val, by rw [Nat.pow_succ]; omega⟩ : Fin (2 ^ (d' + 1))) ≠ x := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  simp [hne]

private theorem halfLow_toggle_lt {d' : ℕ} (T : Finset (Fin (2 ^ (d' + 1))))
    {x : Fin (2 ^ (d' + 1))} (hxM : x.val < 2 ^ d') :
    halfLow d' (toggleVertex T x) = toggleVertex (halfLow d' T) ⟨x.val, hxM⟩ := by
  ext i
  simp_rw [halfLow_mem, mem_toggleVertex, halfLow_mem]
  by_cases hix : i = ⟨x.val, hxM⟩
  · simp [hix]
  · have hne : (⟨i.val, by rw [Nat.pow_succ]; omega⟩ : Fin (2 ^ (d' + 1))) ≠ x := fun h =>
      hix (Fin.ext (by have := congrArg Fin.val h; dsimp at this; exact this))
    simp [hix, hne]

private theorem halfLow_toggle_ge {d' : ℕ} (T : Finset (Fin (2 ^ (d' + 1))))
    {x : Fin (2 ^ (d' + 1))} (hxM : ¬x.val < 2 ^ d') :
    halfLow d' (toggleVertex T x) = halfLow d' T := by
  ext i
  rw [halfLow_mem, mem_toggleVertex, halfLow_mem]
  have hne : (⟨i.val, by rw [Nat.pow_succ]; omega⟩ : Fin (2 ^ (d' + 1))) ≠ x := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  simp [hne]

private theorem halfHigh_toggle_ge {d' : ℕ} (T : Finset (Fin (2 ^ (d' + 1))))
    {x : Fin (2 ^ (d' + 1))} (hxM : ¬x.val < 2 ^ d')
    (hx_off : x.val - 2 ^ d' < 2 ^ d') :
    halfHigh d' (toggleVertex T x) = toggleVertex (halfHigh d' T) ⟨x.val - 2 ^ d', hx_off⟩ := by
  ext i
  simp_rw [halfHigh_mem, mem_toggleVertex, halfHigh_mem]
  by_cases hix : i = ⟨x.val - 2 ^ d', hx_off⟩
  · subst hix
    have hxeq : (⟨2 ^ d' + (x.val - 2 ^ d'), by have := x.isLt; omega⟩ :
        Fin (2 ^ (d' + 1))) = x := Fin.ext (by dsimp; omega)
    simp [hxeq]
  · have hne : (⟨2 ^ d' + i.val, by rw [Nat.pow_succ]; omega⟩ : Fin (2 ^ (d' + 1))) ≠ x := by
      intro h
      apply hix
      have hval : 2 ^ d' + i.val = x.val := congrArg Fin.val h
      exact Fin.ext (by dsimp; omega)
    simp [hix, hne]

/-- **Reversible pebbling invariant**: no configuration reachable in `PebbleComp d` (`d ≥ 1`, using
at most `d` pebbles on `2 ^ d` line vertices) ever places a pebble on the final vertex
`2 ^ d - 1`. -/
theorem pebbleComp_max_lt : ∀ (d : ℕ), 1 ≤ d → ∀ S : Finset (Fin (2 ^ d)),
    PebbleComp d S → ∀ x ∈ S, x.val < 2 ^ d - 1 := by
  intro d hd
  induction d with
  | zero => omega
  | succ d' ih =>
    rcases Nat.eq_zero_or_pos d' with rfl | hd'_pos
    · intro S hS x hx
      have hzero : ∀ S' : Finset (Fin (2 ^ 1)), PebbleComp 1 S' → ∀ y ∈ S', y.val = 0 := by
        intro S' hS'
        induction hS' with
        | empty => intro y hy; exact absurd hy (Finset.notMem_empty _)
        | @step T z _ hpre hc ihT =>
          intro y hy
          have hz0 : z.val = 0 := by
            rcases hpre with hz0 | ⟨_, hpred⟩
            · exact hz0
            · exfalso
              have hp0 := ihT _ hpred
              have hz1 : z.val = 1 := by omega
              have hzn : z ∉ T := fun hzT => by have := ihT z hzT; omega
              simp only [toggleVertex, hzn, ↓reduceIte, Finset.card_insert_of_notMem hzn] at hc
              have hposT : 1 ≤ T.card := Finset.card_pos.2 ⟨_, hpred⟩
              omega
          rw [mem_toggleVertex] at hy
          by_cases hyz : y = z
          · exact hyz ▸ hz0
          · simp only [hyz, ↓reduceIte] at hy
            exact ihT y hy
      have := hzero S hS x hx
      omega
    · have ih_sub := ih hd'_pos
      have h2d_pos : 0 < 2 ^ d' := pow_pos two_pos d'
      have hinv : ∀ S : Finset (Fin (2 ^ (d' + 1))), PebbleComp (d' + 1) S →
          PebbleComp d' (halfHigh d' S) ∧
            ((halfHigh d' S).Nonempty → ¬PebbleComp d' (halfLow d' S)) := by
        intro S hS
        induction hS with
        | empty =>
          refine ⟨by
            have hem : halfHigh d' ∅ = ∅ := by ext i; simp [halfHigh_mem]
            rw [hem]; exact PebbleComp.empty, fun hne => ?_⟩
          rcases hne with ⟨i, hi⟩
          rw [halfHigh_mem] at hi
          exact absurd hi (Finset.notMem_empty _)
        | @step T x hT hpre hc ihT =>
          by_cases hxM : x.val < 2 ^ d'
          · have hhigh_eq := halfHigh_toggle_lt T hxM
            have hlow_eq := halfLow_toggle_lt T hxM
            rw [hhigh_eq, hlow_eq]
            refine ⟨ihT.1, fun hne hlow_in => ihT.2 hne ?_⟩
            have hcard_h : 1 ≤ (halfHigh d' T).card := Finset.card_pos.2 hne
            have hcard_l : (halfLow d' T).card ≤ d' := by
              have hcs := halfSplit_card_add d' T
              have hct := pebbleComp_card_le (d' + 1) hT
              omega
            have hrev : halfLow d' T =
                toggleVertex (toggleVertex (halfLow d' T) ⟨x.val, hxM⟩) ⟨x.val, hxM⟩ :=
              (toggleVertex_toggleVertex _ _).symm
            rw [hrev]
            refine PebbleComp.step hlow_in ?_ (by rw [← hrev]; exact hcard_l)
            rcases hpre with hz0 | ⟨hzpos, hpred⟩
            · exact Or.inl hz0
            · right; refine ⟨hzpos, ?_⟩
              have hneq : (⟨x.val - 1, by
                  have hlt : 2 ^ d' + 2 ^ d' = 2 ^ (d' + 1) := by rw [Nat.pow_succ]; ring
                  have hxl : x.val < 2 ^ d' + 2 ^ d' := by have := x.isLt; omega
                  omega⟩ : Fin (2 ^ (d' + 1))) ≠ x := by
                intro h; have hval : x.val - 1 = x.val := congrArg Fin.val h; omega
              rw [← hlow_eq, halfLow_mem, mem_toggleVertex]
              simp only [hneq, ↓reduceIte]
              convert hpred using 1
          · have hx_off : x.val - 2 ^ d' < 2 ^ d' := by
              have hlt : 2 ^ d' + 2 ^ d' = 2 ^ (d' + 1) := by rw [Nat.pow_succ]; ring
              have hxl : x.val < 2 ^ d' + 2 ^ d' := by have := x.isLt; omega
              omega
            have hlow_eq := halfLow_toggle_ge T hxM
            have hhigh_eq := halfHigh_toggle_ge T hxM hx_off
            rw [hlow_eq, hhigh_eq]
            by_cases hxeM : x.val = 2 ^ d'
            · have hM1_mem : (⟨2 ^ d' - 1, Nat.sub_lt h2d_pos Nat.zero_lt_one⟩ : Fin (2 ^ d')) ∈
                  halfLow d' T := by
                rcases hpre with hz0 | ⟨_, hpred⟩
                · omega
                · rw [halfLow_mem]; convert hpred using 1; ext; dsimp; omega
              have hlow_not : ¬PebbleComp d' (halfLow d' T) := by
                intro hc_in
                have hlt := ih_sub (halfLow d' T) hc_in
                  ⟨2 ^ d' - 1, Nat.sub_lt h2d_pos Nat.zero_lt_one⟩ hM1_mem
                dsimp at hlt; omega
              have hlow_pos : 1 ≤ (halfLow d' T).card := Finset.card_pos.2 ⟨_, hM1_mem⟩
              have hhigh_card :
                  (toggleVertex (halfHigh d' T) ⟨x.val - 2 ^ d', hx_off⟩).card ≤ d' := by
                have h1 := halfSplit_card_add d' (toggleVertex T x)
                rw [hlow_eq, hhigh_eq] at h1
                omega
              exact ⟨PebbleComp.step ihT.1 (Or.inl (by dsimp; omega)) hhigh_card, fun _ => hlow_not⟩
            · have hxm1_in : (⟨x.val - 1 - 2 ^ d', by omega⟩ : Fin (2 ^ d')) ∈ halfHigh d' T := by
                rcases hpre with hz0 | ⟨_, hpred⟩
                · exfalso; omega
                · rw [halfHigh_mem]; convert hpred using 1; ext; dsimp; omega
              have hhigh_ne : (halfHigh d' T).Nonempty := ⟨_, hxm1_in⟩
              have hlow_not : ¬PebbleComp d' (halfLow d' T) := ihT.2 hhigh_ne
              have hlow_ne : (halfLow d' T).Nonempty := by
                by_contra hlem
                apply hlow_not
                rw [Finset.not_nonempty_iff_eq_empty.1 hlem]
                exact PebbleComp.empty
              have hlow_pos : 1 ≤ (halfLow d' T).card := Finset.card_pos.2 hlow_ne
              have hhigh_card :
                  (toggleVertex (halfHigh d' T) ⟨x.val - 2 ^ d', hx_off⟩).card ≤ d' := by
                have h1 := halfSplit_card_add d' (toggleVertex T x)
                rw [hlow_eq, hhigh_eq] at h1
                omega
              exact ⟨PebbleComp.step ihT.1 (Or.inr ⟨by dsimp; omega, by
                convert hxm1_in using 1; ext; dsimp; omega⟩) hhigh_card, fun _ => hlow_not⟩
      intro S hS x hx
      suffices hsuf : x.val < 2 ^ d' + 2 ^ d' - 1 by
        have hlt : 2 ^ d' + 2 ^ d' = 2 ^ (d' + 1) := by rw [Nat.pow_succ]; ring
        omega
      by_cases hxM : x.val < 2 ^ d'
      · omega
      · have hx_off : x.val - 2 ^ d' < 2 ^ d' := by
          have hlt : 2 ^ d' + 2 ^ d' = 2 ^ (d' + 1) := by rw [Nat.pow_succ]; ring
          have hxl : x.val < 2 ^ d' + 2 ^ d' := by have := x.isLt; omega
          omega
        have hmem_h : (⟨x.val - 2 ^ d', hx_off⟩ : Fin (2 ^ d')) ∈ halfHigh d' S := by
          rw [halfHigh_mem]; convert hx using 1; ext; dsimp; omega
        have hlt := ih_sub (halfHigh d' S) (hinv S hS).1 ⟨x.val - 2 ^ d', hx_off⟩ hmem_h
        dsimp at hlt
        omega

/-- Induction-principle CNF clauses over `Fin (2 ^ d)`: source clause `z_0`, step clauses
`¬z_i ∨ z_{i+1}` for `0 ≤ i < 2 ^ d - 1`, and sink clause `¬z_{2 ^ d - 1}`. -/
def indCNF (d : ℕ) : Finset (CNFClause (2 ^ d)) :=
  let hpos : 0 < 2 ^ d := pow_pos two_pos d
  let c0 : CNFClause (2 ^ d) := ⟨{⟨0, hpos⟩}, ∅, Finset.disjoint_empty_right _⟩
  let csink : CNFClause (2 ^ d) :=
    ⟨∅, {⟨2 ^ d - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩}, Finset.disjoint_empty_left _⟩
  let csteps : Finset (CNFClause (2 ^ d)) :=
    (Finset.univ : Finset (Fin (2 ^ d - 1))).image fun i =>
      ⟨{⟨i.val + 1, by omega⟩}, {⟨i.val, by omega⟩}, by
        rw [Finset.disjoint_singleton]
        intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
  {c0, csink} ∪ csteps

/-- Indicator of the reversible pebbling closure `PebbleComp d` over `ZMod 2`. -/
noncomputable def indDesign (d : ℕ) (S : Finset (Fin (2 ^ d))) : ZMod 2 :=
  by classical exact if PebbleComp d S then 1 else 0

/-- `indDesign d` is a degree-`d` `𝔽₂`-design for the induction-principle CNF `indCNF d`. -/
theorem indDesign_isF2Design (d : ℕ) (hd : 1 ≤ d) :
    IsF2Design (indCNF d) d (indDesign d) := by
  classical
  refine ⟨by simp [indDesign, PebbleComp.empty], ?_⟩
  intro C hC R hR
  simp only [indCNF, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and] at hC
  rcases hC with (rfl | rfl) | ⟨i, rfl⟩
  · have hpow : ({(⟨0, pow_pos two_pos d⟩ : Fin (2 ^ d))} : Finset (Fin (2 ^ d))).powerset =
        {∅, {⟨0, pow_pos two_pos d⟩}} := by
      ext A
      simp only [Finset.mem_powerset, Finset.subset_singleton_iff, Finset.mem_insert,
        Finset.mem_singleton]
    rw [hpow]
    let x0 : Fin (2 ^ d) := ⟨0, pow_pos two_pos d⟩
    have heq : (∅ : Finset (Fin (2 ^ d))) ≠ {x0} := by
      intro h
      have : x0 ∈ (∅ : Finset (Fin (2 ^ d))) := h ▸ Finset.mem_singleton_self _
      exact absurd this (Finset.notMem_empty _)
    by_cases hx0 : x0 ∈ R
    · simp only [Finset.union_empty]
      rw [Finset.sum_pair heq, Finset.union_empty, Finset.union_singleton,
        Finset.insert_eq_of_mem hx0]
      exact zmod2_self_add _
    · rw [Finset.sum_pair heq, Finset.union_empty, Finset.union_empty, Finset.union_singleton]
      have hcardR : R.card ≤ d :=
        le_trans (Finset.card_le_card (Finset.subset_union_left.trans Finset.subset_union_left)) hR
      have hcardIns : (insert x0 R).card ≤ d := by
        refine le_trans (Finset.card_le_card ?_) hR
        intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hyR
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hyR)
      have htog : toggleVertex R x0 = insert x0 R := by simp [toggleVertex, hx0]
      have hiff : PebbleComp d R ↔ PebbleComp d (insert x0 R) := by
        constructor
        · intro h; rw [← htog]; exact PebbleComp.step h (Or.inl rfl) (by rw [htog]; exact hcardIns)
        · intro h
          have hback : toggleVertex (insert x0 R) x0 = R := by
            rw [← htog, toggleVertex_toggleVertex]
          rw [← hback]
          exact PebbleComp.step h (Or.inl rfl) (by rw [hback]; exact hcardR)
      by_cases hP : PebbleComp d R
      · have hP2 := hiff.1 hP
        simp only [indDesign, hP, hP2, ↓reduceIte]
        exact zmod2_self_add 1
      · have hP2 : ¬PebbleComp d (insert x0 R) := fun h => hP (hiff.2 h)
        simp only [indDesign, hP, hP2, ↓reduceIte, add_zero]
  · simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.union_empty]
    let xtop : Fin (2 ^ d) := ⟨2 ^ d - 1, Nat.sub_lt (Nat.one_le_pow d 2 two_pos) Nat.zero_lt_one⟩
    have hnot : ¬PebbleComp d (R ∪ {xtop}) := by
      intro hP
      have hmem : xtop ∈ R ∪ {xtop} := Finset.mem_union_right _ (Finset.mem_singleton_self _)
      have hlt := pebbleComp_max_lt d hd _ hP xtop hmem
      dsimp only [xtop] at hlt
      omega
    change indDesign d (R ∪ {xtop}) = 0
    simp only [indDesign, hnot, ↓reduceIte]
  · let prev : Fin (2 ^ d) := ⟨i.val, by omega⟩
    let next : Fin (2 ^ d) := ⟨i.val + 1, by omega⟩
    have heq : (∅ : Finset (Fin (2 ^ d))) ≠ {next} := by
      intro h
      have : next ∈ (∅ : Finset (Fin (2 ^ d))) := h ▸ Finset.mem_singleton_self _
      exact absurd this (Finset.notMem_empty _)
    have hpow : ({next} : Finset (Fin (2 ^ d))).powerset = {∅, {next}} := by
      ext A
      simp only [Finset.mem_powerset, Finset.subset_singleton_iff, Finset.mem_insert,
        Finset.mem_singleton]
    let S₀ : Finset (Fin (2 ^ d)) := insert prev R
    have hsum_rw : (∑ A ∈ ({next} : Finset (Fin (2 ^ d))).powerset, indDesign d (R ∪ {prev} ∪ A)) =
        indDesign d S₀ + indDesign d (insert next S₀) := by
      rw [hpow, Finset.sum_pair heq, Finset.union_empty]
      have hs0 : R ∪ {prev} = S₀ := by ext y; simp [S₀]
      have hs1 : R ∪ {prev} ∪ {next} = insert next S₀ := by rw [hs0]; ext y; simp
      rw [hs1, hs0]
    rw [hsum_rw]
    by_cases hmem : next ∈ S₀
    · rw [Finset.insert_eq_of_mem hmem]
      exact zmod2_self_add _
    · have htog : toggleVertex S₀ next = insert next S₀ := by simp [toggleVertex, hmem]
      have hcard0 : S₀.card ≤ d := by
        refine le_trans (Finset.card_le_card ?_) hR
        intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hyR
        · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hyR)
      have hcard1 : (insert next S₀).card ≤ d := by
        refine le_trans (Finset.card_le_card ?_) hR
        intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hyS
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
        · rcases Finset.mem_insert.1 hyS with rfl | hyR
          · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hyR)
      have hprev_in0 : prev ∈ S₀ := Finset.mem_insert_self prev R
      have hprev_in1 : prev ∈ insert next S₀ := Finset.mem_insert_of_mem hprev_in0
      have hiff : PebbleComp d S₀ ↔ PebbleComp d (insert next S₀) := by
        constructor
        · intro h
          rw [← htog]
          exact PebbleComp.step h (Or.inr ⟨by dsimp [next]; omega, by
            simpa [next, prev] using hprev_in0⟩) (by rw [htog]; exact hcard1)
        · intro h
          have hback : toggleVertex (insert next S₀) next = S₀ := by
            rw [← htog, toggleVertex_toggleVertex]
          rw [← hback]
          exact PebbleComp.step h (Or.inr ⟨by dsimp [next]; omega, by
            simpa [next, prev] using hprev_in1⟩) (by rw [hback]; exact hcard0)
      by_cases hP : PebbleComp d S₀
      · have hP2 := hiff.1 hP
        simp only [indDesign, hP, hP2, ↓reduceIte]
        exact zmod2_self_add 1
      · have hP2 : ¬PebbleComp d (insert next S₀) := fun h => hP (hiff.2 h)
        simp only [indDesign, hP, hP2, ↓reduceIte, add_zero]

/-! ### Layered Directed `s-t`-Connectivity and Unconditional Additive Lower Bounds -/

/-- Number of edges in the layered directed `s-t`-connectivity graph over `ℓ` middle layers of
`2 ^ t` vertices each: `2 ^ t` source edges, `(ℓ - 1) * 2 ^ (2 * t)` interlayer edges, and `2 ^ t`
sink edges. -/
def stConnEdges (ℓ t : ℕ) : ℕ :=
  2 ^ t + (ℓ - 1) * 2 ^ (2 * t) + 2 ^ t

instance instNeZeroStConnEdges (ℓ t : ℕ) : NeZero (stConnEdges ℓ t) :=
  ⟨by simp only [stConnEdges]; positivity⟩

/-- Edge index type for the layered directed `s-t`-connectivity graph. -/
inductive StEdge (ℓ t : ℕ) : Type
  /-- Edge from the source `s` to vertex `u` in layer `0`. -/
  | src (u : BitString t) : StEdge ℓ t
  /-- Edge from vertex `u` in layer `i` to vertex `v` in layer `i + 1`. -/
  | mid (i : Fin (ℓ - 1)) (u v : BitString t) : StEdge ℓ t
  /-- Edge from vertex `u` in layer `ℓ - 1` to the sink `t`. -/
  | sink (u : BitString t) : StEdge ℓ t
  deriving DecidableEq

/-- Equivalence enumerating the edges of the layered directed `s-t`-connectivity graph. -/
noncomputable def stEdgeEquiv (ℓ t : ℕ) : StEdge ℓ t ≃ Fin (stConnEdges ℓ t) := by
  let S := BitString t ⊕ (Fin (ℓ - 1) × BitString t × BitString t) ⊕ BitString t
  have hcard : Fintype.card S = stConnEdges ℓ t := by
    simp only [S, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, BitString,
      Fintype.card_fun, Fintype.card_bool, stConnEdges]
    have h2 : 2 ^ t * 2 ^ t = 2 ^ (2 * t) := by rw [← Nat.pow_add, two_mul]
    rw [h2, ← add_assoc]
  let e1 : StEdge ℓ t ≃ S :=
    { toFun := fun e => match e with
        | .src u => Sum.inl u
        | .mid i u v => Sum.inr (Sum.inl (i, u, v))
        | .sink u => Sum.inr (Sum.inr u)
      invFun := fun s => match s with
        | .inl u => .src u
        | .inr (.inl (i, u, v)) => .mid i u v
        | .inr (.inr u) => .sink u
      left_inv := fun e => by cases e <;> rfl
      right_inv := fun s => by rcases s with u | (⟨i, u, v⟩ | u) <;> rfl }
  exact e1.trans (Fintype.equivFinOfCardEq hcard)

/-- Reachability from the source through layers `0 .. r` of a layered directed graph `x`. -/
noncomputable def stLayerReach {ℓ t : ℕ} (hℓ : 1 ≤ ℓ) (x : BitString (stConnEdges ℓ t)) :
    ℕ → BitString t → Bool
  | 0, u => x ((stEdgeEquiv ℓ t) (.src u))
  | r + 1, v =>
      if hr : r < ℓ - 1 then
        decide (∃ u : BitString t,
          stLayerReach hℓ x r u = true ∧
          x ((stEdgeEquiv ℓ t) (.mid ⟨r, hr⟩ u v)) = true)
      else false

/-- **Layered directed `s-t`-connectivity** over `ℓ` layers of width `2 ^ t`: outputs `true` iff
there exists a directed path from the source through layers `0, …, ℓ - 1` to the sink. -/
noncomputable def stConnFunc (ℓ t : ℕ) (hℓ : 1 ≤ ℓ := by omega) :
    BooleanFunction (stConnEdges ℓ t) :=
  fun x => decide (∃ u : BitString t,
    stLayerReach hℓ x (ℓ - 1) u = true ∧ x ((stEdgeEquiv ℓ t) (.sink u)) = true)

private theorem stLayerReach_monotone {ℓ t : ℕ} (hℓ : 1 ≤ ℓ)
    {x y : BitString (stConnEdges ℓ t)} (hle : x ≤ y) :
    ∀ r u, stLayerReach hℓ x r u = true → stLayerReach hℓ y r u = true
  | 0, u, hx => by
      dsimp only [stLayerReach] at hx ⊢
      have h := hle ((stEdgeEquiv ℓ t) (.src u))
      rw [hx] at h
      exact Bool.eq_true_of_true_le h
  | r + 1, v, hx => by
      dsimp only [stLayerReach] at hx ⊢
      split_ifs at hx ⊢ with hr
      rw [decide_eq_true_iff] at hx ⊢
      rcases hx with ⟨u, hru, hedge⟩
      refine ⟨u, stLayerReach_monotone hℓ hle r u hru, ?_⟩
      have h := hle ((stEdgeEquiv ℓ t) (.mid ⟨r, hr⟩ u v))
      rw [hedge] at h
      exact Bool.eq_true_of_true_le h

/-- Layered directed `s-t`-connectivity is a monotone Boolean function. -/
theorem stConnFunc_monotone (ℓ t : ℕ) (hℓ : 1 ≤ ℓ) :
    _root_.Monotone (stConnFunc ℓ t hℓ) := by
  intro x y hle
  cases hx : stConnFunc ℓ t hℓ x
  · exact Bool.false_le _
  · simp only [stConnFunc, decide_eq_true_eq] at hx
    rcases hx with ⟨u, hru, hedge⟩
    have hy : stConnFunc ℓ t hℓ y = true := by
      simp only [stConnFunc, decide_eq_true_eq]
      refine ⟨u, stLayerReach_monotone hℓ hle (ℓ - 1) u hru, ?_⟩
      have h := hle ((stEdgeEquiv ℓ t) (.sink u))
      rw [hedge] at h
      exact Bool.eq_true_of_true_le h
    rw [hy]

private noncomputable def stConnX {ℓ t : ℕ} (hℓ : 1 ≤ ℓ) (X : Fin ℓ → BitString t) :
    BitString (stConnEdges ℓ t) := fun e =>
  match (stEdgeEquiv ℓ t).symm e with
  | .src u => decide (u = X ⟨0, hℓ⟩)
  | .mid i u v => decide (u = X ⟨i.val, by omega⟩ ∧ v = X ⟨i.val + 1, by omega⟩)
  | .sink u => decide (u = X ⟨ℓ - 1, Nat.sub_lt hℓ Nat.zero_lt_one⟩)

private noncomputable def stConnY {ℓ t : ℕ} (hℓ : 1 ≤ ℓ) (Y : Fin ℓ → BitString t) :
    BitString (stConnEdges ℓ t) := fun e =>
  match (stEdgeEquiv ℓ t).symm e with
  | .src u => decide (u = Y ⟨0, hℓ⟩)
  | .mid i u v => decide (u ≠ Y ⟨i.val, by omega⟩ ∨ v = Y ⟨i.val + 1, by omega⟩)
  | .sink u => decide (u ≠ Y ⟨ℓ - 1, Nat.sub_lt hℓ Nat.zero_lt_one⟩)

private theorem stConn_X_true {ℓ t : ℕ} (hℓ : 1 ≤ ℓ) (X : Fin ℓ → BitString t) :
    stConnFunc ℓ t hℓ (stConnX hℓ X) = true := by
  have hreach : ∀ r (hr : r < ℓ), stLayerReach hℓ (stConnX hℓ X) r (X ⟨r, hr⟩) = true := by
    intro r
    induction r with
    | zero =>
      intro hr
      simp [stLayerReach, stConnX]
    | succ r' ih =>
      intro hr
      have hr' : r' < ℓ - 1 := by omega
      simp only [stLayerReach, hr', ↓reduceDIte, decide_eq_true_eq]
      refine ⟨X ⟨r', by omega⟩, ih (by omega), ?_⟩
      simp [stConnX]
  simp only [stConnFunc, decide_eq_true_eq]
  refine ⟨X ⟨ℓ - 1, Nat.sub_lt hℓ Nat.zero_lt_one⟩,
    hreach (ℓ - 1) (Nat.sub_lt hℓ Nat.zero_lt_one), ?_⟩
  simp [stConnX]

private theorem stConn_Y_false {ℓ t : ℕ} (hℓ : 1 ≤ ℓ) (Y : Fin ℓ → BitString t) :
    stConnFunc ℓ t hℓ (stConnY hℓ Y) = false := by
  have huniq : ∀ r (hr : r < ℓ) u,
      stLayerReach hℓ (stConnY hℓ Y) r u = true → u = Y ⟨r, hr⟩ := by
    intro r
    induction r with
    | zero =>
      intro hr u hu
      simpa [stLayerReach, stConnY] using hu
    | succ r' ih =>
      intro hr u hu
      have hr' : r' < ℓ - 1 := by omega
      simp only [stLayerReach, hr', ↓reduceDIte, decide_eq_true_eq] at hu
      rcases hu with ⟨v, hv, hedge⟩
      have hvy : v = Y ⟨r', by omega⟩ := ih (by omega) v hv
      simp only [stConnY, Equiv.symm_apply_apply, decide_eq_true_eq] at hedge
      rcases hedge with hne | heq
      · exact absurd hvy hne
      · exact heq
  rw [Bool.eq_false_iff]
  intro htrue
  simp only [stConnFunc, decide_eq_true_eq] at htrue
  rcases htrue with ⟨u, hru, hedge⟩
  have huy := huniq (ℓ - 1) (Nat.sub_lt hℓ Nat.zero_lt_one) u hru
  simp only [stConnY, Equiv.symm_apply_apply, decide_eq_true_eq] at hedge
  exact hedge huy

/-- **Unconditional leaf-count lower bound for `U_m ⋄ KW_mono(stConn)`**: for all `1 ≤ m`,
`1 ≤ d`, and `d + 1 ≤ t`, composing `U_m` with directed layered `s-t`-connectivity over `2 ^ d`
layers of width `2 ^ t` requires at least `2 ^ (m - 1) * (2 ^ (t - d)) ^ (d + 1) / 2` leaves. -/
theorem semiMonotone_stConn_leaves_lb (m d t : ℕ) (hm : 1 ≤ m) (hd : 1 ≤ d) (ht : d + 1 ≤ t) :
    (2 ^ (m - 1) * (2 ^ (t - d)) ^ (d + 1) : ℕ∞) ≤
      2 * minLeaves (SemiMonotoneUnivComp m (stConnFunc (2 ^ d) t (Nat.one_le_pow d 2 two_pos)))
        Set.univ Set.univ := by
  let ℓ := 2 ^ d
  have hℓ : 1 ≤ ℓ := Nat.one_le_pow d 2 two_pos
  let g := stConnFunc ℓ t hℓ
  have hg := stConnFunc_monotone ℓ t hℓ
  let φ := indCNF d
  let L := indDesign d
  have hdes : IsF2Design φ d L := indDesign_isF2Design d hd
  let A := patternMatrix L t
  have hA_inv : A * A = 1 := patternMatrix_sq_eq_one L hdes.1 t (by omega)
  have hA_sym : A.transpose = A := patternMatrix_transpose L t
  let Rbound := (Finset.univ : Finset (Finset (Fin ℓ))).sum fun U =>
    if U.card < ℓ - d then (2 ^ t) ^ U.card else 0
  have hpow_gt : d < ℓ := by
    dsimp only [ℓ]
    clear A hA_inv hA_sym L hdes φ hg g hm ht hℓ Rbound
    induction d with
    | zero => omega
    | succ k ih =>
      rw [Nat.pow_succ]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · norm_num
      · have := ih hk; omega
  have hR_pos : 0 < Rbound := by
    have h0 : 0 < ℓ - d := by omega
    have hterm : (if (∅ : Finset (Fin ℓ)).card < ℓ - d
        then (2 ^ t) ^ (∅ : Finset (Fin ℓ)).card else 0) = 1 := by
      simp [h0]
    calc 0 < 1 := Nat.zero_lt_one
      _ ≤ Rbound := by
        rw [← hterm]
        exact Finset.single_le_sum (f := fun U : Finset (Fin ℓ) =>
          if U.card < ℓ - d then (2 ^ t) ^ U.card else 0) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ _)
  have hfactor : ∀ j : Fin (stConnEdges ℓ t),
      ∃ (Pj : Matrix (Fin ℓ → BitString t) (Fin Rbound) (ZMod 2))
        (Qj : Matrix (Fin Rbound) (Fin ℓ → BitString t) (ZMod 2)),
        ∀ X Y : Fin ℓ → BitString t,
          stConnX hℓ X j = true → stConnY hℓ Y j = false → A X Y = (Pj * Qj) X Y := by
    intro j
    let e := (stEdgeEquiv ℓ t).symm j
    have hed : ∀ C : CNFClause ℓ, C ∈ φ →
        (∀ X Y, stConnX hℓ X j = true → stConnY hℓ Y j = false →
          C.falsified (fun i => decide (X i = Y i))) →
        ∃ (Pj : Matrix (Fin ℓ → BitString t) (Fin Rbound) (ZMod 2))
          (Qj : Matrix (Fin Rbound) (Fin ℓ → BitString t) (ZMod 2)),
          ∀ X Y, stConnX hℓ X j = true → stConnY hℓ Y j = false → A X Y = (Pj * Qj) X Y := by
      intro C hC hfal
      rcases patternMatrix_clause_factor (t := t) hdes hC with ⟨Pc, Qc, hPQc⟩
      let SmallU := Finset.univ.filter fun U : Finset (Fin ℓ) =>
        Disjoint U (C.pos ∪ C.neg) ∧ U.card < ℓ - d
      let rC := ∑ U ∈ SmallU, (2 ^ t) ^ U.card
      have hrC_le : rC ≤ Rbound := by
        have h1 : rC = ∑ U ∈ SmallU, (if U.card < ℓ - d then (2 ^ t) ^ U.card else 0) :=
          Finset.sum_congr rfl fun U hU => by simp [(Finset.mem_filter.1 hU).2.2]
        rw [h1]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
          Nat.zero_le _
      let Pj : Matrix (Fin ℓ → BitString t) (Fin Rbound) (ZMod 2) := fun X b =>
        if hb : b.val < rC then Pc X ⟨b.val, hb⟩ else 0
      let Qj : Matrix (Fin Rbound) (Fin ℓ → BitString t) (ZMod 2) := fun b Y =>
        if hb : b.val < rC then Qc ⟨b.val, hb⟩ Y else 0
      refine ⟨Pj, Qj, fun X Y hx hy => ?_⟩
      change patternMatrix L t X Y = (Pj * Qj) X Y
      rw [hPQc X Y (hfal X Y hx hy), Matrix.mul_apply, Matrix.mul_apply]
      calc ∑ s : Fin rC, Pc X s * Qc s Y
          = ∑ b : Fin Rbound,
              if hb : b.val < rC then Pc X ⟨b.val, hb⟩ * Qc ⟨b.val, hb⟩ Y else 0 := by
            rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin Rbound))
              (fun b => b.val < rC)]
            have hzero : (∑ b ∈ Finset.univ.filter (fun b : Fin Rbound => ¬b.val < rC),
                if hb : b.val < rC then Pc X ⟨b.val, hb⟩ * Qc ⟨b.val, hb⟩ Y else 0) = 0 :=
              Finset.sum_eq_zero fun b hb => by simp [(Finset.mem_filter.1 hb).2]
            rw [hzero, add_zero]
            refine Finset.sum_bij (fun s _ => ⟨s.val, Nat.lt_of_lt_of_le s.isLt hrC_le⟩)
              (fun s _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, s.isLt⟩)
              (fun s₁ _ s₂ _ heq => Fin.ext (congrArg (Fin.val : Fin Rbound → ℕ) heq))
              (fun b hb => ⟨⟨b.val, (Finset.mem_filter.1 hb).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun s _ => by simp [s.isLt])
        _ = ∑ b : Fin Rbound, Pj X b * Qj b Y :=
            Finset.sum_congr rfl fun b _ => by by_cases hb : b.val < rC <;> simp [Pj, Qj, hb]
    have he_eq : (stEdgeEquiv ℓ t).symm j = e := rfl
    cases he_case : e with
    | src u =>
      let C0 : CNFClause ℓ := ⟨{⟨0, hℓ⟩}, ∅, Finset.disjoint_empty_right _⟩
      have hC0 : C0 ∈ φ := by
        simp only [φ, indCNF, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        exact Or.inl (Or.inl rfl)
      refine hed C0 hC0 fun X Y hx hy => ?_
      simp only [stConnX, stConnY, he_eq, he_case, decide_eq_true_eq,
        decide_eq_false_iff_not] at hx hy
      refine ⟨fun i hi => ?_, fun _ hi => absurd hi (Finset.notMem_empty _)⟩
      rw [Finset.mem_singleton.1 hi, decide_eq_false_iff_not]
      exact fun heq => hy (hx.trans heq)
    | mid i u v =>
      have hi1 : i.val + 1 < ℓ := by have := i.isLt; dsimp only [ℓ] at *; omega
      have hi0 : i.val < ℓ := by have := i.isLt; dsimp only [ℓ] at *; omega
      let Cstep : CNFClause ℓ := ⟨{⟨i.val + 1, hi1⟩}, {⟨i.val, hi0⟩}, by
        rw [Finset.disjoint_singleton]
        intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
      have hCstep : Cstep ∈ φ := by
        simp only [φ, indCNF, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inr ⟨⟨i.val, by have := i.isLt; omega⟩, rfl⟩
      refine hed Cstep hCstep fun X Y hx hy => ?_
      simp only [stConnX, stConnY, he_eq, he_case, decide_eq_true_eq,
        decide_eq_false_iff_not] at hx hy
      push Not at hy
      constructor
      · intro k hk
        rw [Finset.mem_singleton.1 hk, decide_eq_false_iff_not]
        exact fun heq => hy.2 (hx.2.trans heq)
      · intro k hk
        rw [Finset.mem_singleton.1 hk, decide_eq_true_eq]
        exact hx.1.symm.trans hy.1
    | sink u =>
      let Csink : CNFClause ℓ :=
        ⟨∅, {⟨ℓ - 1, Nat.sub_lt hℓ Nat.zero_lt_one⟩}, Finset.disjoint_empty_left _⟩
      have hCsink : Csink ∈ φ := by
        simp only [φ, indCNF, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        exact Or.inl (Or.inr rfl)
      refine hed Csink hCsink fun X Y hx hy => ?_
      simp only [stConnX, stConnY, he_eq, he_case, decide_eq_true_eq,
        decide_eq_false_iff_not] at hx hy
      push Not at hy
      refine ⟨fun _ hi => absurd hi (Finset.notMem_empty _), fun k hk => ?_⟩
      rw [Finset.mem_singleton.1 hk, decide_eq_true_eq]
      exact hx.symm.trans hy
  have hleaves := semiMonotone_razborov_leaves_lb hm hg (stConnX hℓ) (stConnY hℓ)
    (stConn_X_true hℓ) (stConn_Y_false hℓ) A hA_inv hA_sym Rbound hfactor
  obtain ⟨prot, _, hmin⟩ :=
    exists_solves_leafCount_eq_minLeaves (exists_solves_semiMonotoneUnivComp hm hg)
  rw [← hmin] at hleaves ⊢
  norm_cast at hleaves ⊢
  have hK : Fintype.card (Fin ℓ → BitString t) = (2 ^ t) ^ ℓ := by simp
  have h2l : 2 * ℓ ≤ 2 ^ t := by
    have : 2 * ℓ = 2 ^ (d + 1) := by dsimp only [ℓ]; rw [Nat.pow_succ]; ring
    rw [this]
    exact Nat.pow_le_pow_right two_pos ht
  have hR_bound : Rbound * (2 ^ t) ^ (d + 1) ≤ 2 * (2 ^ t) ^ ℓ * ℓ ^ (d + 1) := by
    have hSmall : (Finset.univ.filter (fun U : Finset (Fin ℓ) => U.card < ℓ - d)).sum
        (fun U => (2 ^ t) ^ U.card) = Rbound := by
      simp only [Rbound, ← Finset.sum_filter]
    rw [← hSmall]
    exact smallU_sum_le hpow_gt h2l _ fun U hU => (Finset.mem_filter.1 hU).2
  have htd : (2 ^ (t - d)) ^ (d + 1) * ℓ ^ (d + 1) = (2 ^ t) ^ (d + 1) := by
    rw [← mul_pow]
    have : 2 ^ (t - d) * ℓ = 2 ^ t := by
      dsimp only [ℓ]; rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    rw [this]
  have hpow_le : (2 ^ (m - 1) * (2 ^ (t - d)) ^ (d + 1)) * Rbound * (2 ^ t) ^ (d + 1) ≤
      (2 * prot.leafCount) * Rbound * (2 ^ t) ^ (d + 1) := by
    calc (2 ^ (m - 1) * (2 ^ (t - d)) ^ (d + 1)) * Rbound * (2 ^ t) ^ (d + 1)
        = 2 ^ (m - 1) * (2 ^ (t - d)) ^ (d + 1) * (Rbound * (2 ^ t) ^ (d + 1)) := by ring
      _ ≤ 2 ^ (m - 1) * (2 ^ (t - d)) ^ (d + 1) * (2 * (2 ^ t) ^ ℓ * ℓ ^ (d + 1)) := by gcongr
      _ = 2 * (2 ^ (m - 1) * (2 ^ t) ^ ℓ) * ((2 ^ (t - d)) ^ (d + 1) * ℓ ^ (d + 1)) := by ring
      _ = 2 * (2 ^ (m - 1) * Fintype.card (Fin ℓ → BitString t)) * (2 ^ t) ^ (d + 1) := by
          rw [hK, htd]
      _ ≤ 2 * (prot.leafCount * Rbound) * (2 ^ t) ^ (d + 1) := by gcongr
      _ = (2 * prot.leafCount) * Rbound * (2 ^ t) ^ (d + 1) := by ring
  exact Nat.le_of_mul_le_mul_right
    (Nat.le_of_mul_le_mul_right hpow_le (pow_pos (pow_pos two_pos t) _)) hR_pos

/-- **Unconditional additive depth lower bound for `U_m ⋄ KW_mono(stConn)`**:
`m + (d + 1) * (t - d) - 2 ≤ ecomplexity (U_m ⋄ KW_mono(stConnFunc (2 ^ d) t))`. -/
theorem semiMonotone_stConn_depth_lb (m d t : ℕ) (hm : 1 ≤ m) (hd : 1 ≤ d) (ht : d + 1 ≤ t) :
    ((m + (d + 1) * (t - d) - 2 : ℕ) : ℕ∞) ≤
      Protocol.ecomplexity
        (SemiMonotoneUnivComp m (stConnFunc (2 ^ d) t (Nat.one_le_pow d 2 two_pos)))
        Set.univ Set.univ := by
  have hleaves := semiMonotone_stConn_leaves_lb m d t hm hd ht
  have hsol := exists_solves_semiMonotoneUnivComp hm
    (stConnFunc_monotone (2 ^ d) t (Nat.one_le_pow d 2 two_pos))
  obtain ⟨prot, _, hpd⟩ := Protocol.exists_solves_depth_eq_ecomplexity hsol
  have hcc := minLeaves_le_two_pow_ecomplexity hsol
  rw [← hpd] at hcc ⊢
  rw [ENat.toNat_natCast] at hcc
  have hmul : ((2 ^ (m + (d + 1) * (t - d) - 2) * 2 : ℕ) : ℕ∞) ≤
      ((2 * 2 ^ prot.depth : ℕ) : ℕ∞) := by
    have h1 : 2 ^ (m + (d + 1) * (t - d) - 2) * 2 ≤ 2 ^ (m - 1) * (2 ^ (t - d)) ^ (d + 1) := by
      rw [← Nat.pow_mul, ← Nat.pow_add, mul_comm (t - d) (d + 1), ← Nat.pow_succ]
      refine Nat.pow_le_pow_right two_pos ?_
      have hpos2 : 1 ≤ (d + 1) * (t - d) := Nat.mul_pos (by omega) (by omega)
      omega
    calc ((2 ^ (m + (d + 1) * (t - d) - 2) * 2 : ℕ) : ℕ∞)
        ≤ (2 ^ (m - 1) * (2 ^ (t - d)) ^ (d + 1) : ℕ∞) := by exact_mod_cast h1
      _ ≤ 2 * minLeaves (SemiMonotoneUnivComp m (stConnFunc (2 ^ d) t (Nat.one_le_pow d 2 two_pos)))
            Set.univ Set.univ := hleaves
      _ ≤ 2 * ((2 ^ prot.depth : ℕ) : ℕ∞) := mul_le_mul_right hcc 2
      _ = ((2 * 2 ^ prot.depth : ℕ) : ℕ∞) := by push_cast; rfl
  have hmul' : 2 ^ (m + (d + 1) * (t - d) - 2) * 2 ≤ 2 ^ prot.depth * 2 := by
    have h' : 2 ^ (m + (d + 1) * (t - d) - 2) * 2 ≤ 2 * 2 ^ prot.depth := by
      exact_mod_cast hmul
    omega
  have hpow : 2 ^ (m + (d + 1) * (t - d) - 2) ≤ 2 ^ prot.depth :=
    Nat.le_of_mul_le_mul_right hmul' two_pos
  exact_mod_cast (Nat.pow_le_pow_iff_right one_lt_two).1 hpow

/-- **Standalone monotone formula depth lower bound for layered directed `s-t`-connectivity**:
`(d + 1) * (t - d) - 2 ≤ eformulaDepth (stConnFunc (2 ^ d) t)` (obtained by specializing
`semiMonotone_stConn_depth_lb` to `m = 1`). -/
theorem eformulaDepth_stConn_lb (d t : ℕ) (hd : 1 ≤ d) (ht : d + 1 ≤ t) :
    (((d + 1) * (t - d) - 2 : ℕ) : ℕ∞) ≤
      Monotone.eformulaDepth (stConnFunc (2 ^ d) t (Nat.one_le_pow d 2 two_pos)) := by
  have hlb := semiMonotone_stConn_depth_lb 1 d t le_rfl hd ht
  have hub := ecomplexity_semiMonotoneUnivComp_le (m := 1) le_rfl
    (stConnFunc_monotone (2 ^ d) t (Nat.one_le_pow d 2 two_pos))
  rw [ecomplexity_univRel_one, zero_add] at hub
  have hcomb := hlb.trans hub
  have hfin : Monotone.eformulaDepth (stConnFunc (2 ^ d) t (Nat.one_le_pow d 2 two_pos)) ≠ ⊤ :=
    Monotone.eformulaDepth_ne_top_iff.2 (stConnFunc_monotone (2 ^ d) t (Nat.one_le_pow d 2 two_pos))
  lift Monotone.eformulaDepth (stConnFunc (2 ^ d) t (Nat.one_le_pow d 2 two_pos)) to ℕ
    using hfin with D
  norm_cast at hcomb ⊢
  omega

/-- Concrete non-vacuity witness at `d = 2, t = 4`: for every `m ≥ 1`,
`m + 4 ≤ ecomplexity (U_m ⋄ KW_mono(stConn(4, 4)))` and `4 ≤ eformulaDepth (stConn(4, 4))`. -/
theorem semiMonotone_stConn_d2_t4 (m : ℕ) (hm : 1 ≤ m) :
    ((m + 4 : ℕ) : ℕ∞) ≤
      Protocol.ecomplexity (SemiMonotoneUnivComp m (stConnFunc 4 4 (by norm_num)))
        Set.univ Set.univ ∧
    (4 : ℕ∞) ≤ Monotone.eformulaDepth (stConnFunc 4 4 (by norm_num)) := by
  have h1 := semiMonotone_stConn_depth_lb m 2 4 hm (by omega) (by omega)
  have h2 := eformulaDepth_stConn_lb 2 4 (by omega) (by omega)
  have h4 : stConnFunc (2 ^ 2) 4 (Nat.one_le_pow 2 2 two_pos) =
      stConnFunc 4 4 (by norm_num) := by simp
  rw [h4] at h1 h2
  refine ⟨le_trans ?_ h1, le_trans ?_ h2⟩
  · exact_mod_cast (show m + 4 ≤ m + (2 + 1) * (4 - 2) - 2 by omega)
  · exact_mod_cast (show 4 ≤ (2 + 1) * (4 - 2) - 2 by omega)

/-- Concrete non-vacuity witness at `d = 3, t = 6`: for every `m ≥ 1`,
`m + 10 ≤ ecomplexity (U_m ⋄ KW_mono(stConn(8, 6)))` and `10 ≤ eformulaDepth (stConn(8, 6))`. -/
theorem semiMonotone_stConn_d3_t6 (m : ℕ) (hm : 1 ≤ m) :
    ((m + 10 : ℕ) : ℕ∞) ≤
      Protocol.ecomplexity (SemiMonotoneUnivComp m (stConnFunc 8 6 (by norm_num)))
        Set.univ Set.univ ∧
    (10 : ℕ∞) ≤ Monotone.eformulaDepth (stConnFunc 8 6 (by norm_num)) := by
  have h1 := semiMonotone_stConn_depth_lb m 3 6 hm (by omega) (by omega)
  have h2 := eformulaDepth_stConn_lb 3 6 (by omega) (by omega)
  have h8 : stConnFunc (2 ^ 3) 6 (Nat.one_le_pow 3 2 two_pos) =
      stConnFunc 8 6 (by norm_num) := by simp
  rw [h8] at h1 h2
  refine ⟨le_trans ?_ h1, le_trans ?_ h2⟩
  · exact_mod_cast (show m + 10 ≤ m + (3 + 1) * (6 - 3) - 2 by omega)
  · exact_mod_cast (show 10 ≤ (3 + 1) * (6 - 3) - 2 by omega)

end Cslib.Communication.KRW
