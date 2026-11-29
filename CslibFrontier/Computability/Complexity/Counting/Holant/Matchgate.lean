/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Counting.Holant.SignatureGrid
public import CslibFrontier.Computability.Complexity.Counting.Holant.Tractable
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Matchgate identities, Pfaffian signatures, and holographic matchgates

This module formalizes the **Matchgate Identities** (MGI) characterizing planar matchgate
signatures, proves their fundamental parity and low-arity characterizations, defines Pfaffian
signatures via signed sums over perfect matchings, and proves the **Matchgate Realizability
Theorem**: every Pfaffian signature of every arity over every commutative ring satisfies the
Matchgate Identities.

## Main definitions

* `Cslib.Complexity.Holant.flipBit`: flip a single coordinate of a Boolean assignment.
* `Cslib.Complexity.Holant.diffPositions`: the strictly increasing list of coordinates where two
  Boolean assignments differ.
* `Cslib.Complexity.Holant.mgiSum`: the alternating Matchgate Identity sum for a signature `f` and
  a pair of Boolean assignments `(α, β)`.
* `Cslib.Complexity.Holant.SatisfiesMGI` (and `IsMatchgateSig`): satisfaction of the Matchgate
  Identities for all pairs `(α, β)`.
* `Cslib.Complexity.Holant.HasParity`: support restricted to a single Hamming-weight parity.
* `Cslib.Complexity.Holant.PerfectMatching`: perfect matchings on a subset `S : Finset (Fin n)`
  represented as involutions on `Fin n` fixing `Sᶜ` and moving every element of `S`.
* `Cslib.Complexity.Holant.pfaffian`: the Pfaffian of an `n × n` matrix restricted to a subset `S`
  as a crossing-signed sum over `PerfectMatching S`.
* `Cslib.Complexity.Holant.pfaffianSig`, `Cslib.Complexity.Holant.matchgatePfaffianSig`: Pfaffian
  signatures without and with fixed internal vertices.
* `Cslib.Complexity.Holant.IsHolographicMatchgate`: signatures transformed into matchgate
  signatures by a basis matrix `M`.

## Main results

* `Cslib.Complexity.Holant.SatisfiesMGI.hasParity`: over any integral domain, every signature
  satisfying the Matchgate Identities satisfies the parity condition.
* `Cslib.Complexity.Holant.satisfiesMGI_iff_hasParity_of_le_three`: for arity `k ≤ 3` over an
  integral domain, the Matchgate Identities are equivalent to the parity condition.
* `Cslib.Complexity.Holant.satisfiesMGI_symmetric_arity4_iff`: an even-parity symmetric 4-ary
  signature `[f₀, 0, f₂, 0, f₄]` satisfies MGI iff `f₀ * f₄ = f₂ ^ 2`.
* `Cslib.Complexity.Holant.satisfiesMGI_evenParitySig`,
  `Cslib.Complexity.Holant.satisfiesMGI_oddParitySig`: all parity signatures satisfy MGI.
* `Cslib.Complexity.Holant.pfaffianSig_satisfiesMGI`: every Pfaffian signature satisfies the
  Matchgate Identities over any commutative ring, proved via a sign-reversing fixed-point-free
  involution on alternating paths in unions of two matchings.
* `Cslib.Complexity.Holant.matchgatePfaffianSig_satisfiesMGI`: Pfaffian signatures with internal
  vertices also satisfy MGI.
* `Cslib.Complexity.Holant.isHolographicMatchgate_hadamard_eqSig`: every equality signature `=_k`
  (`k ≥ 1`) is a holographic matchgate signature under the Hadamard basis.
-/

@[expose] public section

namespace Cslib.Complexity.Holant

open Matrix Finset

/-! ### Bit flips, Hamming distance, and Matchgate Identities -/

/-- Flip the coordinate `p` of a Boolean assignment `x : Fin k → Bool`. -/
def flipBit {k : ℕ} (x : Fin k → Bool) (p : Fin k) : Fin k → Bool :=
  Function.update x p (!x p)

@[simp]
theorem flipBit_self {k : ℕ} (x : Fin k → Bool) (p : Fin k) :
    flipBit x p p = !x p := by
  simp [flipBit]

theorem flipBit_ne {k : ℕ} (x : Fin k → Bool) {p q : Fin k} (h : q ≠ p) :
    flipBit x p q = x q := by
  simp [flipBit, h]

@[simp]
theorem flipBit_flipBit {k : ℕ} (x : Fin k → Bool) (p : Fin k) :
    flipBit (flipBit x p) p = x := by
  funext i
  by_cases hi : i = p
  · subst hi; simp [flipBit]
  · simp [flipBit, hi]

theorem flipBit_comm {k : ℕ} (x : Fin k → Bool) (p q : Fin k) :
    flipBit (flipBit x p) q = flipBit (flipBit x q) p := by
  funext i
  by_cases hp : i = p
  · subst hp
    by_cases hq : i = q
    · subst hq; simp [flipBit]
    · simp [flipBit, hq]
  · by_cases hq : i = q
    · subst hq; simp [flipBit, hp]
    · simp [flipBit, hp, hq]

/-- The strictly increasing list of coordinates where `α` and `β` differ. -/
def diffPositions {k : ℕ} (α β : Fin k → Bool) : List (Fin k) :=
  (List.finRange k).filter (fun i => α i != β i)

/-- The Hamming distance between two Boolean assignments `α, β : Fin k → Bool`. -/
def hammingDist {k : ℕ} (α β : Fin k → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin k => α i ≠ β i).card

theorem mem_diffPositions_iff {k : ℕ} (α β : Fin k → Bool) (i : Fin k) :
    i ∈ diffPositions α β ↔ α i ≠ β i := by
  simp [diffPositions, bne_iff_ne]

theorem diffPositions_pairwise_lt {k : ℕ} (α β : Fin k → Bool) :
    (diffPositions α β).Pairwise (· < ·) := by
  unfold diffPositions
  exact (List.pairwise_lt_finRange k).filter _

theorem diffPositions_nodup {k : ℕ} (α β : Fin k → Bool) :
    (diffPositions α β).Nodup :=
  (diffPositions_pairwise_lt α β).imp ne_of_lt

theorem diffPositions_lt_iff {k : ℕ} (α β : Fin k → Bool)
    {i j : Fin (diffPositions α β).length} :
    (diffPositions α β)[i] < (diffPositions α β)[j] ↔ i < j := by
  have hpw := diffPositions_pairwise_lt α β
  constructor
  · intro hlt
    by_contra hge
    have hle : j ≤ i := le_of_not_gt hge
    rcases eq_or_lt_of_le hle with rfl | hji
    · exact lt_irrefl _ hlt
    · have hgt := List.pairwise_iff_getElem.mp hpw j.val i.val j.isLt i.isLt hji
      exact lt_asymm hlt hgt
  · intro hij
    exact List.pairwise_iff_getElem.mp hpw i.val j.val i.isLt j.isLt hij

theorem diffPositions_getElem_inj {k : ℕ} (α β : Fin k → Bool)
    {i j : Fin (diffPositions α β).length}
    (h : (diffPositions α β)[i] = (diffPositions α β)[j]) : i = j := by
  apply Fin.ext
  exact (List.Nodup.getElem_inj_iff (diffPositions_nodup α β)).mp h

theorem diffPositions_length_eq_hammingDist {k : ℕ} (α β : Fin k → Bool) :
    (diffPositions α β).length = hammingDist α β := by
  have hnodup := diffPositions_nodup α β
  rw [← List.toFinset_card_of_nodup hnodup]
  unfold hammingDist
  congr 1
  ext i
  simp [mem_diffPositions_iff]

theorem diffPositions_symm {k : ℕ} (α β : Fin k → Bool) :
    diffPositions α β = diffPositions β α := by
  unfold diffPositions
  congr 1
  funext i
  cases α i <;> cases β i <;> rfl

theorem diffPositions_flipBit_both {k : ℕ} (α β : Fin k → Bool) (p : Fin k) :
    diffPositions (flipBit α p) (flipBit β p) = diffPositions α β := by
  unfold diffPositions
  congr 1
  funext i
  by_cases hi : i = p
  · subst hi; simp only [flipBit_self]; cases α i <;> cases β i <;> rfl
  · simp [flipBit, hi]

theorem even_hammingWeight_flipBit {k : ℕ} (x : Fin k → Bool) (p : Fin k) :
    Even (hammingWeight (flipBit x p)) ↔ ¬ Even (hammingWeight x) := by
  unfold hammingWeight
  cases hxp : x p
  · have hsub :
        (Finset.univ.filter fun i : Fin k => flipBit x p i = true) =
          insert p (Finset.univ.filter fun i : Fin k => x i = true) := by
      ext i
      by_cases hi : i = p
      · subst hi; simp [flipBit, hxp]
      · simp only [mem_filter, mem_univ, true_and, mem_insert, hi, false_or, flipBit_ne _ hi]
    have hnot : p ∉ (Finset.univ.filter fun i : Fin k => x i = true) := by
      simp [hxp]
    rw [hsub, Finset.card_insert_of_notMem hnot, Nat.even_add_one]
  · have hsub :
        (Finset.univ.filter fun i : Fin k => x i = true) =
          insert p (Finset.univ.filter fun i : Fin k => flipBit x p i = true) := by
      ext i
      by_cases hi : i = p
      · subst hi; simp [flipBit, hxp]
      · simp only [mem_filter, mem_univ, true_and, mem_insert, hi, false_or, flipBit_ne _ hi]
    have hnot : p ∉ (Finset.univ.filter fun i : Fin k => flipBit x p i = true) := by
      simp [flipBit, hxp]
    rw [hsub, Finset.card_insert_of_notMem hnot, Nat.even_add_one, not_not]

theorem even_hammingDist_iff {k : ℕ} (α β : Fin k → Bool) :
    Even (hammingDist α β) ↔ (Even (hammingWeight α) ↔ Even (hammingWeight β)) := by
  let A : Finset (Fin k) := Finset.univ.filter (fun i => α i = true)
  let B : Finset (Fin k) := Finset.univ.filter (fun i => β i = true)
  let D : Finset (Fin k) := Finset.univ.filter (fun i => α i ≠ β i)
  have h1 : A = (A ∩ B) ∪ (A \ B) := by
    ext i; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have h2 : B = (A ∩ B) ∪ (B \ A) := by
    ext i; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have hD : D = (A \ B) ∪ (B \ A) := by
    ext i; simp only [D, A, B, mem_filter, mem_univ, true_and, mem_union, mem_sdiff]
    cases α i <;> cases β i <;> simp
  have hdisjA : Disjoint (A ∩ B) (A \ B) := by
    rw [Finset.disjoint_left]; intro i h1' h2'
    exact (Finset.mem_sdiff.mp h2').2 (Finset.mem_inter.mp h1').2
  have hdisjB : Disjoint (A ∩ B) (B \ A) := by
    rw [Finset.disjoint_left]; intro i h1' h2'
    exact (Finset.mem_sdiff.mp h2').2 (Finset.mem_inter.mp h1').1
  have hcA : A.card = (A ∩ B).card + (A \ B).card := by
    conv_lhs => rw [h1]
    exact Finset.card_union_of_disjoint hdisjA
  have hcB : B.card = (A ∩ B).card + (B \ A).card := by
    conv_lhs => rw [h2]
    exact Finset.card_union_of_disjoint hdisjB
  have hdisj : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact (Finset.mem_sdiff.mp hi1).2 (Finset.mem_sdiff.mp hi2).1
  have hcD : D.card = (A \ B).card + (B \ A).card := by
    rw [hD]; exact Finset.card_union_of_disjoint hdisj
  have hrel : hammingWeight α + hammingWeight β = hammingDist α β + 2 * (A ∩ B).card := by
    change A.card + B.card = D.card + 2 * (A ∩ B).card
    omega
  have hev : Even (hammingWeight α + hammingWeight β) ↔ Even (hammingDist α β) := by
    rw [hrel, Nat.even_add]
    simp
  rw [← hev, Nat.even_add]

theorem hammingDist_flipBit_sub {k : ℕ} (x y : Fin k → Bool) {p : Fin k}
    (hp : x p ≠ y p) :
    hammingDist (flipBit x p) y + 1 = hammingDist x y := by
  unfold hammingDist
  have hsub :
      (Finset.univ.filter fun i : Fin k => x i ≠ y i) =
        insert p (Finset.univ.filter fun i : Fin k => flipBit x p i ≠ y i) := by
    ext i
    by_cases hi : i = p
    · subst hi
      simp only [mem_filter, mem_univ, true_and, mem_insert, true_or, iff_true]
      exact hp
    · simp only [mem_filter, mem_univ, true_and, mem_insert, hi, false_or, flipBit_ne _ hi]
  have hnot : p ∉ (Finset.univ.filter fun i : Fin k => flipBit x p i ≠ y i) := by
    simp only [mem_filter, mem_univ, true_and, flipBit_self, not_not]
    cases hx : x p <;> cases hy : y p <;> simp_all
  rw [hsub, Finset.card_insert_of_notMem hnot]

/-- The Matchgate Identity sum for a Boolean signature `f` and assignments `α, β : Fin k → Bool`:
`∑ j : Fin P.length, (-1)^j * f (flipBit α P[j]) * f (flipBit β P[j])` where
`P = diffPositions α β`. -/
def mgiSum {K : Type*} [CommRing K] {k : ℕ}
    (f : Signature Bool K k) (α β : Fin k → Bool) : K :=
  let P := diffPositions α β
  ∑ j : Fin P.length, (-1 : K) ^ (j : ℕ) * f (flipBit α P[j]) * f (flipBit β P[j])

/-- A Boolean signature `f` satisfies the **Matchgate Identities** (`SatisfiesMGI`) if
`mgiSum f α β = 0` for all pairs of Boolean assignments `α, β : Fin k → Bool`. -/
def SatisfiesMGI {K : Type*} [CommRing K] {k : ℕ} (f : Signature Bool K k) : Prop :=
  ∀ α β : Fin k → Bool, mgiSum f α β = 0

/-- Alias for matchgate signatures (`ℳ`): Boolean signatures satisfying the Matchgate
Identities. -/
abbrev IsMatchgateSig {K : Type*} [CommRing K] {k : ℕ} (f : Signature Bool K k) : Prop :=
  SatisfiesMGI f

/-- A Boolean signature `f` satisfies the **parity condition** (`HasParity`) if all assignments in
its support have the same Hamming-weight parity. -/
def HasParity {K : Type*} [Zero K] {k : ℕ} (f : Signature Bool K k) : Prop :=
  ∀ x y : Fin k → Bool, f x ≠ 0 → f y ≠ 0 → (Even (hammingWeight x) ↔ Even (hammingWeight y))

theorem satisfiesMGI_zero {K : Type*} [CommRing K] (k : ℕ) :
    SatisfiesMGI (0 : Signature Bool K k) := by
  intro α β
  simp [mgiSum]

theorem SatisfiesMGI.smul {K : Type*} [CommRing K] {k : ℕ}
    {f : Signature Bool K k} (hf : SatisfiesMGI f) (c : K) :
    SatisfiesMGI (c • f) := by
  intro α β
  unfold mgiSum
  have h :
      (∑ j : Fin (diffPositions α β).length,
        (-1 : K) ^ (j : ℕ) * (c • f) (flipBit α (diffPositions α β)[j]) *
          (c • f) (flipBit β (diffPositions α β)[j])) =
      (c * c) * mgiSum f α β := by
    unfold mgiSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [h, hf α β, mul_zero]

theorem SatisfiesMGI.comp_not {K : Type*} [CommRing K] {k : ℕ}
    {f : Signature Bool K k} (hf : SatisfiesMGI f) :
    SatisfiesMGI (fun x => f (fun i => !x i)) := by
  intro α β
  have hP : diffPositions (fun i => !α i) (fun i => !β i) = diffPositions α β := by
    unfold diffPositions
    congr 1
    funext i
    cases hα : α i <;> cases hβ : β i <;> simp [hα, hβ]
  have hfl : ∀ (x : Fin k → Bool) (p : Fin k),
      (fun i => !flipBit x p i) = flipBit (fun i => !x i) p := by
    intro x p
    funext i
    by_cases hi : i = p
    · subst hi; simp [flipBit]
    · simp [flipBit, hi]
  have heq : mgiSum (fun x => f (fun i => !x i)) α β =
      mgiSum f (fun i => !α i) (fun i => !β i) := by
    unfold mgiSum
    have hlen :
        (diffPositions α β).length = (diffPositions (fun i => !α i) (fun i => !β i)).length := by
      rw [hP]
    refine Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun j => ?_
    have hidx : (diffPositions α β)[j.val] =
        (diffPositions (fun i => !α i) (fun i => !β i))[(Fin.castOrderIso hlen) j] := by
      simp [hP]
    change (-1 : K) ^ (j : ℕ) * f (fun i => !flipBit α (diffPositions α β)[j.val] i) *
        f (fun i => !flipBit β (diffPositions α β)[j.val] i) = _
    rw [hfl, hfl, hidx]
    rfl
  rw [heq, hf]

/-! ### Parity theorem and low-arity characterizations -/

/-- Over any integral domain, every signature satisfying the Matchgate Identities satisfies the
parity condition. -/
theorem SatisfiesMGI.hasParity {K : Type*} [CommRing K] [IsDomain K] {k : ℕ}
    {f : Signature Bool K k} (hf : SatisfiesMGI f) : HasParity f := by
  classical
  by_contra hnot
  have hex : ∃ d : ℕ, ∃ x y : Fin k → Bool,
      f x ≠ 0 ∧ f y ≠ 0 ∧ ¬ (Even (hammingWeight x) ↔ Even (hammingWeight y)) ∧
      hammingDist x y = d := by
    unfold HasParity at hnot
    simp only [not_forall] at hnot
    rcases hnot with ⟨x, y, hx, hy, hpar⟩
    exact ⟨hammingDist x y, x, y, hx, hy, hpar, rfl⟩
  set d := Nat.find hex
  rcases Nat.find_spec hex with ⟨x, y, hx, hy, hpar, hdist⟩
  change hammingDist x y = d at hdist
  have hodd : ¬ Even d := by
    rw [← hdist, even_hammingDist_iff]
    exact hpar
  have hdpos : 0 < d := by
    by_contra hle
    have hd0 : d = 0 := by omega
    rw [hd0] at hodd
    exact hodd ⟨0, rfl⟩
  set P := diffPositions x y
  have hPlen : P.length = d := by
    rw [diffPositions_length_eq_hammingDist, hdist]
  let p₀ : Fin k := P[0]'(by omega)
  let α : Fin k → Bool := flipBit x p₀
  let β : Fin k → Bool := flipBit y p₀
  have hPab : diffPositions α β = P := diffPositions_flipBit_both x y p₀
  have hmgi := hf α β
  unfold mgiSum at hmgi
  have hsum :
      ∑ j : Fin P.length, (-1 : K) ^ (j : ℕ) * f (flipBit α P[j]) * f (flipBit β P[j]) = 0 := by
    have hcast :
        ∑ j : Fin (diffPositions α β).length,
          (-1 : K) ^ (j : ℕ) * f (flipBit α (diffPositions α β)[j]) *
            f (flipBit β (diffPositions α β)[j]) =
        ∑ j : Fin P.length, (-1 : K) ^ (j : ℕ) * f (flipBit α P[j]) * f (flipBit β P[j]) := by
      have hlen : (diffPositions α β).length = P.length := by rw [hPab]
      refine Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun j => ?_
      have hidx : (diffPositions α β)[j.val] = P[(Fin.castOrderIso hlen) j] := by
        simp [hPab]
      change (-1 : K) ^ (j : ℕ) * f (flipBit α (diffPositions α β)[j.val]) *
          f (flipBit β (diffPositions α β)[j.val]) = _
      rw [hidx]
      rfl
    rw [← hcast]
    exact hmgi
  let j₀ : Fin P.length := ⟨0, by omega⟩
  have hzero_other : ∀ j : Fin P.length, j ≠ j₀ →
      (-1 : K) ^ (j : ℕ) * f (flipBit α P[j]) * f (flipBit β P[j]) = 0 := by
    intro j hj
    have hjpos : 0 < j.val := by
      by_contra h0
      apply hj
      exact Fin.ext (by dsimp only [j₀]; omega)
    let p : Fin k := P[j]
    have hp_ne : p ≠ p₀ := by
      have hlt := List.pairwise_iff_getElem.mp (diffPositions_pairwise_lt x y) 0 j.val
        (by change 0 < P.length; omega) j.isLt hjpos
      exact ne_of_gt hlt
    have hp₀_diff : x p₀ ≠ y p₀ :=
      (mem_diffPositions_iff x y p₀).mp (List.getElem_mem _)
    have hp_diff : x p ≠ y p :=
      (mem_diffPositions_iff x y p).mp (List.getElem_mem _)
    have hα_diff : α p ≠ y p := by
      simp only [α, flipBit_ne x hp_ne]
      exact hp_diff
    let x' : Fin k → Bool := flipBit α p
    have hdist1 : hammingDist α y + 1 = d := by
      rw [← hdist]
      exact hammingDist_flipBit_sub x y hp₀_diff
    have hdist2 : hammingDist x' y + 1 = hammingDist α y :=
      hammingDist_flipBit_sub α y hα_diff
    have hpar' : ¬ (Even (hammingWeight x') ↔ Even (hammingWeight y)) := by
      have h1 := even_hammingWeight_flipBit x p₀
      have h2 := even_hammingWeight_flipBit α p
      have heq : Even (hammingWeight x') ↔ Even (hammingWeight x) := by
        dsimp only [x', α] at h1 h2 ⊢
        tauto
      rw [heq]
      exact hpar
    have hfx' : f x' = 0 := by
      by_contra hne
      have hlt : hammingDist x' y < d := by omega
      exact Nat.find_min hex hlt ⟨x', y, hne, hy, hpar', rfl⟩
    change (-1 : K) ^ (j : ℕ) * f x' * f (flipBit β p) = 0
    rw [hfx', mul_zero, zero_mul]
  rw [Finset.sum_eq_single j₀ (fun j _ hj => hzero_other j hj) (by simp)] at hsum
  have hα0 : flipBit α P[j₀] = x := by
    change flipBit (flipBit x p₀) p₀ = x
    exact flipBit_flipBit x p₀
  have hβ0 : flipBit β P[j₀] = y := by
    change flipBit (flipBit y p₀) p₀ = y
    exact flipBit_flipBit y p₀
  rw [hα0, hβ0] at hsum
  simp only [j₀, pow_zero, one_mul] at hsum
  exact mul_ne_zero hx hy hsum

/-- When `diffPositions α β` has odd length, any signature satisfying `HasParity` has
`mgiSum f α β = 0`. -/
theorem mgiSum_eq_zero_of_odd_length {K : Type*} [CommRing K] {k : ℕ}
    {f : Signature Bool K k} (hf : HasParity f) {α β : Fin k → Bool}
    (hodd : ¬ Even (diffPositions α β).length) :
    mgiSum f α β = 0 := by
  unfold mgiSum
  refine Finset.sum_eq_zero fun j _ => ?_
  have hpar_ab : ¬ (Even (hammingWeight α) ↔ Even (hammingWeight β)) := by
    rw [← even_hammingDist_iff, ← diffPositions_length_eq_hammingDist]
    exact hodd
  have hpar_fl :
      ¬ (Even (hammingWeight (flipBit α (diffPositions α β)[j])) ↔
          Even (hammingWeight (flipBit β (diffPositions α β)[j]))) := by
    rw [even_hammingWeight_flipBit, even_hammingWeight_flipBit]
    tauto
  by_cases h1 : f (flipBit α (diffPositions α β)[j]) = 0
  · rw [h1, mul_zero, zero_mul]
  · by_cases h2 : f (flipBit β (diffPositions α β)[j]) = 0
    · rw [h2, mul_zero]
    · exact absurd (hf _ _ h1 h2) hpar_fl

/-- When `diffPositions α β` has length 2, `mgiSum f α β = 0` identically for every signature `f`
over any commutative ring. -/
theorem mgiSum_eq_zero_of_length_two {K : Type*} [CommRing K] {k : ℕ}
    (f : Signature Bool K k) {α β : Fin k → Bool}
    (hlen : (diffPositions α β).length = 2) :
    mgiSum f α β = 0 := by
  unfold mgiSum
  set P := diffPositions α β
  change P.length = 2 at hlen
  have hP0 : P[0]'(by omega) ∈ P := List.getElem_mem _
  have hP1 : P[1]'(by omega) ∈ P := List.getElem_mem _
  have hne : P[0]'(by omega) ≠ P[1]'(by omega) :=
    ne_of_lt (List.pairwise_iff_getElem.mp (diffPositions_pairwise_lt α β) 0 1
      (by change 0 < P.length; omega) (by change 1 < P.length; omega) (by omega))
  have hmem_only : ∀ i : Fin k, α i ≠ β i → i = P[0]'(by omega) ∨ i = P[1]'(by omega) := by
    intro i hi
    have hmem : i ∈ P := (mem_diffPositions_iff α β i).mpr hi
    rcases List.getElem_of_mem hmem with ⟨idx, hidx, hval⟩
    have hcases : idx = 0 ∨ idx = 1 := by omega
    rcases hcases with rfl | rfl
    · exact Or.inl hval.symm
    · exact Or.inr hval.symm
  have h01 : flipBit α (P[0]'(by omega)) = flipBit β (P[1]'(by omega)) := by
    funext i
    by_cases h0 : i = P[0]'(by omega)
    · subst h0
      have hd : α (P[0]'(by omega)) ≠ β (P[0]'(by omega)) :=
        (mem_diffPositions_iff α β _).mp hP0
      rw [flipBit_self, flipBit_ne β hne]
      cases hα : α (P[0]'(by omega)) <;> cases hβ : β (P[0]'(by omega)) <;> simp_all
    · by_cases h1 : i = P[1]'(by omega)
      · subst h1
        have hd : α (P[1]'(by omega)) ≠ β (P[1]'(by omega)) :=
          (mem_diffPositions_iff α β _).mp hP1
        rw [flipBit_ne α (Ne.symm hne), flipBit_self]
        cases hα : α (P[1]'(by omega)) <;> cases hβ : β (P[1]'(by omega)) <;> simp_all
      · rw [flipBit_ne α h0, flipBit_ne β h1]
        by_contra hne_ab
        rcases hmem_only i hne_ab with rfl | rfl <;> contradiction
  have h10 : flipBit α (P[1]'(by omega)) = flipBit β (P[0]'(by omega)) := by
    funext i
    by_cases h0 : i = P[0]'(by omega)
    · subst h0
      have hd : α (P[0]'(by omega)) ≠ β (P[0]'(by omega)) :=
        (mem_diffPositions_iff α β _).mp hP0
      rw [flipBit_ne α hne, flipBit_self]
      cases hα : α (P[0]'(by omega)) <;> cases hβ : β (P[0]'(by omega)) <;> simp_all
    · by_cases h1 : i = P[1]'(by omega)
      · subst h1
        have hd : α (P[1]'(by omega)) ≠ β (P[1]'(by omega)) :=
          (mem_diffPositions_iff α β _).mp hP1
        rw [flipBit_self, flipBit_ne β (Ne.symm hne)]
        cases hα : α (P[1]'(by omega)) <;> cases hβ : β (P[1]'(by omega)) <;> simp_all
      · rw [flipBit_ne α h1, flipBit_ne β h0]
        by_contra hne_ab
        rcases hmem_only i hne_ab with rfl | rfl <;> contradiction
  have hsum :
      ∑ j : Fin P.length, (-1 : K) ^ (j : ℕ) * f (flipBit α P[j]) * f (flipBit β P[j]) =
      ∑ j : Fin 2, (-1 : K) ^ (j : ℕ) * f (flipBit α (P[j.val]'(by omega))) *
        f (flipBit β (P[j.val]'(by omega))) := by
    refine Finset.sum_equiv (Fin.castOrderIso hlen).toEquiv (by simp) fun j _ => ?_
    simp
  change ∑ j : Fin P.length, _ = 0
  rw [hsum, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul]
  rw [h01, h10]
  ring

/-- For every arity `k ≤ 3` over an integral domain, the Matchgate Identities are equivalent to
the parity condition. -/
theorem satisfiesMGI_iff_hasParity_of_le_three {K : Type*} [CommRing K] [IsDomain K]
    {k : ℕ} (hk : k ≤ 3) (f : Signature Bool K k) :
    SatisfiesMGI f ↔ HasParity f := by
  constructor
  · exact SatisfiesMGI.hasParity
  · intro hf α β
    have hle : (diffPositions α β).length ≤ 3 := by
      rw [diffPositions_length_eq_hammingDist]
      calc hammingDist α β
          ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
        _ = k := Fintype.card_fin k
        _ ≤ 3 := hk
    have hcases : (diffPositions α β).length = 0 ∨ (diffPositions α β).length = 1 ∨
        (diffPositions α β).length = 2 ∨ (diffPositions α β).length = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · unfold mgiSum
      have : IsEmpty (Fin (diffPositions α β).length) := by
        rw [h0]; infer_instance
      exact Finset.sum_eq_zero fun j _ => (IsEmpty.false j).elim
    · exact mgiSum_eq_zero_of_odd_length hf (by rw [h1]; decide)
    · exact mgiSum_eq_zero_of_length_two f h2
    · exact mgiSum_eq_zero_of_odd_length hf (by rw [h3]; decide)

/-- Alternating sum of `(-1)^j` over an even number of terms is zero. -/
private theorem sum_neg_one_pow_two_mul {K : Type*} [CommRing K] (m : ℕ) :
    ∑ j : Fin (2 * m), (-1 : K) ^ (j : ℕ) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : 2 * (m + 1) = 2 * m + 2 := by omega
    refine (Fintype.sum_equiv (Fin.castOrderIso h).toEquiv _
      (fun j : Fin (2 * m + 2) => (-1 : K) ^ (j : ℕ)) (fun _ => rfl)).trans ?_
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, zero_add]
    have h1 : (-1 : K) ^ (2 * m) = 1 := by
      rw [pow_mul]; norm_num
    have h2 : (-1 : K) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, h1]; ring
    rw [h1, h2]
    ring

/-- Every even-parity signature `EVEN_k` satisfies the Matchgate Identities. -/
theorem satisfiesMGI_evenParitySig {K : Type*} [CommRing K] (k : ℕ) :
    SatisfiesMGI (evenParitySig (K := K) k) := by
  intro α β
  have hpar : HasParity (evenParitySig (K := K) k) := by
    intro x y hx hy
    unfold evenParitySig at hx hy
    split_ifs at hx hy <;> simp_all
  by_cases hev : Even (diffPositions α β).length
  · rcases hev with ⟨m, hm⟩
    have h2m : (diffPositions α β).length = 2 * m := by omega
    have heq_par : Even (hammingWeight α) ↔ Even (hammingWeight β) := by
      rw [← even_hammingDist_iff, ← diffPositions_length_eq_hammingDist, h2m]
      exact ⟨m, by omega⟩
    unfold mgiSum
    by_cases hα : Even (hammingWeight α)
    · refine Finset.sum_eq_zero fun j _ => ?_
      have hodd : ¬ Even (hammingWeight (flipBit α (diffPositions α β)[j.val])) := by
        rw [even_hammingWeight_flipBit]; exact not_not.mpr hα
      unfold evenParitySig
      split_ifs with h1 <;> first | exact (hodd h1).elim | ring
    · have hβ : ¬ Even (hammingWeight β) := fun h => hα (heq_par.mpr h)
      have hterm : ∀ j : Fin (diffPositions α β).length,
          (-1 : K) ^ (j : ℕ) * evenParitySig (K := K) k (flipBit α (diffPositions α β)[j]) *
            evenParitySig (K := K) k (flipBit β (diffPositions α β)[j]) =
          (-1 : K) ^ (j : ℕ) := by
        intro j
        have ha : Even (hammingWeight (flipBit α (diffPositions α β)[j.val])) := by
          rw [even_hammingWeight_flipBit]; exact hα
        have hb : Even (hammingWeight (flipBit β (diffPositions α β)[j.val])) := by
          rw [even_hammingWeight_flipBit]; exact hβ
        unfold evenParitySig
        split_ifs with h1 h2
        · ring
        · exact (h2 hb).elim
        · exact (h1 ha).elim
        · exact (h1 ha).elim
      simp_rw [hterm]
      refine (Fintype.sum_equiv (Fin.castOrderIso h2m).toEquiv _
        (fun j : Fin (2 * m) => (-1 : K) ^ (j : ℕ)) (fun _ => rfl)).trans ?_
      exact sum_neg_one_pow_two_mul m
  · exact mgiSum_eq_zero_of_odd_length hpar hev

/-- Every odd-parity signature `ODD_k` satisfies the Matchgate Identities. -/
theorem satisfiesMGI_oddParitySig {K : Type*} [CommRing K] (k : ℕ) :
    SatisfiesMGI (oddParitySig (K := K) k) := by
  intro α β
  have hpar : HasParity (oddParitySig (K := K) k) := by
    intro x y hx hy
    unfold oddParitySig at hx hy
    split_ifs at hx hy with h1 h2
    · exact ⟨fun hx' => (Nat.not_even_iff_odd.mpr h1 hx').elim,
        fun hy' => (Nat.not_even_iff_odd.mpr h2 hy').elim⟩
    · simp at hy
    · simp at hx
    · simp at hx
  by_cases hev : Even (diffPositions α β).length
  · rcases hev with ⟨m, hm⟩
    have h2m : (diffPositions α β).length = 2 * m := by omega
    have heq_par : Even (hammingWeight α) ↔ Even (hammingWeight β) := by
      rw [← even_hammingDist_iff, ← diffPositions_length_eq_hammingDist, h2m]
      exact ⟨m, by omega⟩
    unfold mgiSum
    by_cases hα : Even (hammingWeight α)
    · have hβ : Even (hammingWeight β) := heq_par.mp hα
      have hterm : ∀ j : Fin (diffPositions α β).length,
          (-1 : K) ^ (j : ℕ) * oddParitySig (K := K) k (flipBit α (diffPositions α β)[j]) *
            oddParitySig (K := K) k (flipBit β (diffPositions α β)[j]) =
          (-1 : K) ^ (j : ℕ) := by
        intro j
        have ha : Odd (hammingWeight (flipBit α (diffPositions α β)[j.val])) :=
          Nat.not_even_iff_odd.mp (by rw [even_hammingWeight_flipBit]; exact not_not.mpr hα)
        have hb : Odd (hammingWeight (flipBit β (diffPositions α β)[j.val])) :=
          Nat.not_even_iff_odd.mp (by rw [even_hammingWeight_flipBit]; exact not_not.mpr hβ)
        unfold oddParitySig
        split_ifs with h1 h2
        · ring
        · exact (h2 hb).elim
        · exact (h1 ha).elim
        · exact (h1 ha).elim
      simp_rw [hterm]
      refine (Fintype.sum_equiv (Fin.castOrderIso h2m).toEquiv _
        (fun j : Fin (2 * m) => (-1 : K) ^ (j : ℕ)) (fun _ => rfl)).trans ?_
      exact sum_neg_one_pow_two_mul m
    · refine Finset.sum_eq_zero fun j _ => ?_
      have hev' : Even (hammingWeight (flipBit α (diffPositions α β)[j.val])) := by
        rw [even_hammingWeight_flipBit]; exact hα
      unfold oddParitySig
      split_ifs with h1 <;> first | exact (Nat.not_even_iff_odd.mpr h1 hev').elim | ring
  · exact mgiSum_eq_zero_of_odd_length hpar hev

/-- Characterization of even-parity symmetric 4-ary matchgate signatures:
`[f₀, 0, f₂, 0, f₄]` satisfies the Matchgate Identities if and only if `f₀ * f₄ = f₂ ^ 2`. -/
theorem satisfiesMGI_symmetric_arity4_iff {K : Type*} [CommRing K] (f0 f2 f4 : K) :
    SatisfiesMGI (symmetricSig 4 ![f0, 0, f2, 0, f4]) ↔ f0 * f4 = f2 ^ 2 := by
  let f : Signature Bool K 4 := symmetricSig 4 ![f0, 0, f2, 0, f4]
  have hlist4 : ∀ (i : Fin 4), ([0, 1, 2, 3] : List (Fin 4))[i.val] = i := by decide
  constructor
  · intro hf
    let α : Fin 4 → Bool := ![true, false, false, false]
    let β : Fin 4 → Bool := ![false, true, true, true]
    have hP : diffPositions α β = [0, 1, 2, 3] := by decide
    have h0 := hf α β
    unfold mgiSum at h0
    have hcast :
        ∑ j : Fin (diffPositions α β).length,
          (-1 : K) ^ (j : ℕ) * f (flipBit α (diffPositions α β)[j]) *
            f (flipBit β (diffPositions α β)[j]) =
        ∑ j : Fin 4, (-1 : K) ^ (j : ℕ) * f (flipBit α j) * f (flipBit β j) := by
      have hlen : (diffPositions α β).length = 4 := by rw [hP]; rfl
      refine Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun j => ?_
      have hidx : (diffPositions α β)[j.val] = (Fin.castOrderIso hlen) j := by
        have hlt4 : j.val < ([0, 1, 2, 3] : List (Fin 4)).length := by
          simp only [List.length_cons, List.length_nil]; omega
        have h1 : (diffPositions α β)[j.val] = ([0, 1, 2, 3] : List (Fin 4))[j.val]'hlt4 := by
          simp [hP]
        exact h1.trans (hlist4 ((Fin.castOrderIso hlen) j))
      change (-1 : K) ^ (j : ℕ) * f (flipBit α (diffPositions α β)[j.val]) *
          f (flipBit β (diffPositions α β)[j.val]) = _
      rw [hidx]
      rfl
    rw [hcast, Fin.sum_univ_four] at h0
    have hw :
        hammingWeight (flipBit α 0) = 0 ∧ hammingWeight (flipBit β 0) = 4 ∧
        hammingWeight (flipBit α 1) = 2 ∧ hammingWeight (flipBit β 1) = 2 ∧
        hammingWeight (flipBit α 2) = 2 ∧ hammingWeight (flipBit β 2) = 2 ∧
        hammingWeight (flipBit α 3) = 2 ∧ hammingWeight (flipBit β 3) = 2 := by decide
    simp only [f, symmetricSig, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1,
      hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2] at h0
    have hsub : f0 * f4 - f2 ^ 2 = 0 := by
      calc f0 * f4 - f2 ^ 2
          = (-1 : K) ^ (0 : ℕ) * f0 * f4 + (-1 : K) ^ (1 : ℕ) * f2 * f2 +
              (-1 : K) ^ (2 : ℕ) * f2 * f2 + (-1 : K) ^ (3 : ℕ) * f2 * f2 := by ring
        _ = 0 := h0
    exact sub_eq_zero.mp hsub
  · intro heq α β
    have hpar : HasParity f := by
      intro x y hx hy
      have hfx : Even (hammingWeight x) := by
        have hle := hammingWeight_le x
        have hcases : hammingWeight x = 0 ∨ hammingWeight x = 1 ∨ hammingWeight x = 2 ∨
            hammingWeight x = 3 ∨ hammingWeight x = 4 := by omega
        rcases hcases with h | h | h | h | h
        · rw [h]; decide
        · exfalso; apply hx; simp [f, symmetricSig, h]
        · rw [h]; decide
        · exfalso; apply hx; simp [f, symmetricSig, h]
        · rw [h]; decide
      have hfy : Even (hammingWeight y) := by
        have hle := hammingWeight_le y
        have hcases : hammingWeight y = 0 ∨ hammingWeight y = 1 ∨ hammingWeight y = 2 ∨
            hammingWeight y = 3 ∨ hammingWeight y = 4 := by omega
        rcases hcases with h | h | h | h | h
        · rw [h]; decide
        · exfalso; apply hy; simp [f, symmetricSig, h]
        · rw [h]; decide
        · exfalso; apply hy; simp [f, symmetricSig, h]
        · rw [h]; decide
      exact ⟨fun _ => hfy, fun _ => hfx⟩
    have hle : (diffPositions α β).length ≤ 4 := by
      rw [diffPositions_length_eq_hammingDist]
      calc hammingDist α β
          ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_filter_le _ _
        _ = 4 := Fintype.card_fin 4
    have hcases : (diffPositions α β).length = 0 ∨ (diffPositions α β).length = 1 ∨
        (diffPositions α β).length = 2 ∨ (diffPositions α β).length = 3 ∨
        (diffPositions α β).length = 4 := by omega
    rcases hcases with h0 | h1 | h2 | h3 | h4
    · unfold mgiSum
      have : IsEmpty (Fin (diffPositions α β).length) := by rw [h0]; infer_instance
      exact Finset.sum_eq_zero fun j _ => (IsEmpty.false j).elim
    · exact mgiSum_eq_zero_of_odd_length hpar (by rw [h1]; decide)
    · exact mgiSum_eq_zero_of_length_two f h2
    · exact mgiSum_eq_zero_of_odd_length hpar (by rw [h3]; decide)
    · have hβ : β = fun i => !α i := by
        have hcard : (Finset.univ.filter fun i : Fin 4 => α i ≠ β i).card = 4 := by
          rw [← hammingDist, ← diffPositions_length_eq_hammingDist, h4]
        have hall : (Finset.univ.filter fun i : Fin 4 => α i ≠ β i) = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [hcard, Fintype.card_fin])
        funext i
        have hi : α i ≠ β i := by
          have hmem : i ∈ Finset.univ.filter (fun i : Fin 4 => α i ≠ β i) := by
            rw [hall]; exact Finset.mem_univ i
          exact (Finset.mem_filter.mp hmem).2
        cases hαi : α i <;> cases hβi : β i <;> simp_all
      have hP : diffPositions α β = [0, 1, 2, 3] := by
        subst hβ
        unfold diffPositions
        have hfn : (fun i : Fin 4 => α i != !α i) = fun _ => true := by
          funext i; cases α i <;> rfl
        rw [hfn, List.filter_true]
        decide
      have hcast : mgiSum f α β =
          ∑ j : Fin 4, (-1 : K) ^ (j : ℕ) * f (flipBit α j) * f (flipBit β j) := by
        unfold mgiSum
        have hlen : (diffPositions α β).length = 4 := by rw [hP]; rfl
        refine Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun j => ?_
        have hidx : (diffPositions α β)[j.val] = (Fin.castOrderIso hlen) j := by
          have hlt4 : j.val < ([0, 1, 2, 3] : List (Fin 4)).length := by
            simp only [List.length_cons, List.length_nil]; omega
          have h1 : (diffPositions α β)[j.val] = ([0, 1, 2, 3] : List (Fin 4))[j.val]'hlt4 := by
            simp [hP]
          exact h1.trans (hlist4 ((Fin.castOrderIso hlen) j))
        change (-1 : K) ^ (j : ℕ) * f (flipBit α (diffPositions α β)[j.val]) *
            f (flipBit β (diffPositions α β)[j.val]) = _
        rw [hidx]
        rfl
      rw [hcast, hβ]
      have hvec : α = ![α 0, α 1, α 2, α 3] := by
        funext i; fin_cases i <;> rfl
      have hhw4 : ∀ (x : Fin 4 → Bool),
          (Finset.univ.filter fun i : Fin 4 => x i = true).card =
            (if x 0 then 1 else 0) + (if x 1 then 1 else 0) +
            (if x 2 then 1 else 0) + (if x 3 then 1 else 0) := fun x => by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_four]
      rw [hvec, Fin.sum_univ_four]
      cases α 0 <;> cases α 1 <;> cases α 2 <;> cases α 3 <;>
        (simp only [f, symmetricSig, flipBit, hammingWeight, hhw4,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
           Function.update_self, Bool.not_true, Bool.not_false,
           ↓reduceIte, Bool.false_eq_true];
         norm_num)
      all_goals first | linear_combination heq | linear_combination -heq

/-! ### Perfect matchings and Pfaffians -/

/-- A perfect matching on a subset `S : Finset (Fin n)`, represented as an involution on `Fin n`
that moves every element of `S` inside `S` and fixes every element outside `S`. -/
@[ext]
structure PerfectMatching {n : ℕ} (S : Finset (Fin n)) where
  /-- The underlying involution on `Fin n`. -/
  toFun : Fin n → Fin n
  /-- Involution property. -/
  invol : ∀ i, toFun (toFun i) = i
  /-- Vertices in `S` are matched into `S`. -/
  mem_of_mem : ∀ i ∈ S, toFun i ∈ S
  /-- Vertices in `S` have no fixed points. -/
  ne_of_mem : ∀ i ∈ S, toFun i ≠ i
  /-- Vertices outside `S` are fixed. -/
  eq_of_not_mem : ∀ i ∉ S, toFun i = i

instance {n : ℕ} {S : Finset (Fin n)} : CoeFun (PerfectMatching S) (fun _ => Fin n → Fin n) :=
  ⟨PerfectMatching.toFun⟩

instance {n : ℕ} {S : Finset (Fin n)} : DecidableEq (PerfectMatching S) :=
  fun m₁ m₂ =>
    decidable_of_iff (m₁.toFun = m₂.toFun) ⟨fun h => PerfectMatching.ext h, fun h => by rw [h]⟩

/-- Finite type instance for perfect matchings on `S : Finset (Fin n)`. -/
instance {n : ℕ} (S : Finset (Fin n)) : Fintype (PerfectMatching S) :=
  Fintype.ofEquiv
    { f : Fin n → Fin n //
        (∀ i, f (f i) = i) ∧ (∀ i ∈ S, f i ∈ S ∧ f i ≠ i) ∧ (∀ i ∉ S, f i = i) }
    { toFun := fun ⟨f, h1, h2, h3⟩ =>
        ⟨f, h1, fun i hi => (h2 i hi).1, fun i hi => (h2 i hi).2, h3⟩
      invFun := fun m =>
        ⟨m.toFun, m.invol, fun i hi => ⟨m.mem_of_mem i hi, m.ne_of_mem i hi⟩, m.eq_of_not_mem⟩
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun _ => rfl }

theorem PerfectMatching.injective {n : ℕ} {S : Finset (Fin n)} (m : PerfectMatching S) :
    Function.Injective m.toFun :=
  Function.Involutive.injective m.invol

theorem PerfectMatching.lt_mem {n : ℕ} {S : Finset (Fin n)} (m : PerfectMatching S)
    {a : Fin n} (h : a < m a) : a ∈ S := by
  by_contra ha
  exact ne_of_lt h (m.eq_of_not_mem a ha).symm

theorem PerfectMatching.mem_iff_ne {n : ℕ} {S : Finset (Fin n)} (m : PerfectMatching S)
    (i : Fin n) : i ∈ S ↔ m i ≠ i := by
  constructor
  · exact m.ne_of_mem i
  · intro hne
    by_contra hnot
    exact hne (m.eq_of_not_mem i hnot)

/-- The set of smaller endpoints of matched edges in `m`. -/
def PerfectMatching.edges {n : ℕ} {S : Finset (Fin n)} (m : PerfectMatching S) : Finset (Fin n) :=
  Finset.univ.filter fun a => a < m a

/-- The number of crossing pairs of matched edges in `m`, counting pairs `(a, c)` with
`a < c < m a < m c`. -/
def PerfectMatching.crossingCount {n : ℕ} {S : Finset (Fin n)} (m : PerfectMatching S) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ p.2 < m p.1 ∧ m p.1 < m p.2).card

/-- The product of upper-triangular matrix weights `A a (m a)` over all matched edges `a < m a`. -/
def PerfectMatching.weight {K : Type*} [CommRing K] {n : ℕ} {S : Finset (Fin n)}
    (A : Matrix (Fin n) (Fin n) K) (m : PerfectMatching S) : K :=
  ∏ a ∈ m.edges, A a (m a)

/-- The Pfaffian of an `n × n` matrix `A` restricted to the vertex subset `S : Finset (Fin n)`,
defined as the crossing-signed sum of edge-weight products over all perfect matchings on `S`. -/
def pfaffian {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (S : Finset (Fin n)) : K :=
  ∑ m : PerfectMatching S, (-1 : K) ^ m.crossingCount * m.weight A

/-- The Pfaffian signature of arity `n` induced by a matrix `A : Matrix (Fin n) (Fin n) K`,
evaluating at each Boolean assignment `x` to the Pfaffian on `{i | x i = true}`. -/
def pfaffianSig {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) : Signature Bool K n :=
  fun x => pfaffian A (Finset.univ.filter fun i => x i = true)

/-- The Pfaffian matchgate signature of arity `k` with `m` fixed internal vertices, induced by a
`(k + m) × (k + m)` matrix `A`. -/
def matchgatePfaffianSig {K : Type*} [CommRing K] {k m : ℕ}
    (A : Matrix (Fin (k + m)) (Fin (k + m)) K) : Signature Bool K k :=
  fun x => pfaffianSig A (Fin.addCases x (fun _ => true))

/-! ### Basic Pfaffian evaluations -/

theorem pfaffian_empty {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    pfaffian A (∅ : Finset (Fin n)) = 1 := by
  let m0 : PerfectMatching (∅ : Finset (Fin n)) :=
    ⟨id, fun _ => rfl, fun _ h => (Finset.notMem_empty _ h).elim,
      fun _ h => (Finset.notMem_empty _ h).elim, fun _ _ => rfl⟩
  have huniq : ∀ m : PerfectMatching (∅ : Finset (Fin n)), m = m0 := by
    intro m
    exact PerfectMatching.ext (funext fun i => m.eq_of_not_mem i (Finset.notMem_empty i))
  unfold pfaffian
  rw [Finset.sum_eq_single m0 (fun m _ hm => (hm (huniq m)).elim) (by simp)]
  have hc : m0.crossingCount = 0 := by
    unfold PerfectMatching.crossingCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨a, c⟩ _ ⟨h1, h2, _⟩
    exact lt_asymm h1 h2
  have hw : m0.weight A = 1 := by
    simp [PerfectMatching.weight, PerfectMatching.edges, m0]
  rw [hc, hw]
  simp

theorem PerfectMatching.card_eq_two_mul {n : ℕ} {S : Finset (Fin n)} (m : PerfectMatching S) :
    S.card = 2 * m.edges.card := by
  let E₁ : Finset (Fin n) := S.filter (fun i => i < m i)
  let E₂ : Finset (Fin n) := S.filter (fun i => m i < i)
  have hE₁ : E₁ = m.edges := by
    ext i
    simp only [E₁, PerfectMatching.edges, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    exact m.lt_mem
  have hdisj : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : E₁ ∪ E₂ = S := by
    ext i
    simp only [E₁, E₂, mem_union, mem_filter]
    constructor
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    · intro hi
      rcases lt_or_gt_of_ne (m.ne_of_mem i hi) with h | h
      · exact Or.inr ⟨hi, h⟩
      · exact Or.inl ⟨hi, h⟩
  have hbij : E₁.card = E₂.card := by
    refine Finset.card_bij (fun i _ => m i) ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiS, hilt⟩
      refine Finset.mem_filter.mpr ⟨m.mem_of_mem i hiS, ?_⟩
      rw [m.invol]
      exact hilt
    · intro i _ j _ hij
      exact m.injective hij
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjS, hjlt⟩
      refine ⟨m j, Finset.mem_filter.mpr ⟨m.mem_of_mem j hjS, ?_⟩, m.invol j⟩
      rw [m.invol]
      exact hjlt
  conv_lhs => rw [← hunion]
  rw [Finset.card_union_of_disjoint hdisj, ← hbij, hE₁]
  omega

theorem pfaffian_of_odd_card {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) {S : Finset (Fin n)} (hodd : ¬ Even S.card) :
    pfaffian A S = 0 := by
  unfold pfaffian
  refine Finset.sum_eq_zero fun m _ => ?_
  exfalso
  exact hodd ⟨m.edges.card, by rw [m.card_eq_two_mul]; omega⟩

theorem pfaffian_pair {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) {i j : Fin n} (hij : i < j) :
    pfaffian A ({i, j} : Finset (Fin n)) = A i j := by
  let f : Fin n → Fin n := fun x => if x = i then j else if x = j then i else x
  have hne : i ≠ j := ne_of_lt hij
  let m0 : PerfectMatching ({i, j} : Finset (Fin n)) :=
    { toFun := f
      invol := fun x => by
        dsimp only [f]
        split_ifs <;> simp_all
      mem_of_mem := fun x hx => by
        simp only [mem_insert, mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> simp [f, hne, hne.symm]
      ne_of_mem := fun x hx => by
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [f, hne, hne.symm]
      eq_of_not_mem := fun x hx => by
        simp only [mem_insert, mem_singleton, not_or] at hx
        simp [f, hx.1, hx.2] }
  have huniq : ∀ m : PerfectMatching ({i, j} : Finset (Fin n)), m = m0 := by
    intro m
    refine PerfectMatching.ext (funext fun x => ?_)
    by_cases hxi : x = i
    · subst x
      have hm := m.mem_of_mem i (by simp)
      have hmn := m.ne_of_mem i (by simp)
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with h | h
      · exact (hmn h).elim
      · simp [m0, f, h]
    · by_cases hxj : x = j
      · subst x
        have hm := m.mem_of_mem j (by simp)
        have hmn := m.ne_of_mem j (by simp)
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with h | h
        · simp [m0, f, hne.symm, h]
        · exact (hmn h).elim
      · have hnot : x ∉ ({i, j} : Finset (Fin n)) := by simp [hxi, hxj]
        rw [m.eq_of_not_mem x hnot]
        simp [m0, f, hxi, hxj]
  unfold pfaffian
  rw [Finset.sum_eq_single m0 (fun m _ hm => (hm (huniq m)).elim) (by simp)]
  have hedges : m0.edges = {i} := by
    ext x
    simp only [PerfectMatching.edges, mem_filter, mem_univ, true_and, mem_singleton]
    change (x < f x) ↔ x = i
    constructor
    · intro hlt
      by_contra hxi
      by_cases hxj : x = j
      · subst x
        simp only [f, hne.symm, ↓reduceIte] at hlt
        exact lt_asymm hij hlt
      · simp only [f, hxi, hxj, ↓reduceIte] at hlt
        exact lt_irrefl _ hlt
    · rintro rfl
      simp [f, hij]
  have hc : m0.crossingCount = 0 := by
    unfold PerfectMatching.crossingCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨a, c⟩ _ ⟨hac, hca, hcm⟩
    have ha : a ∈ m0.edges := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hac hca⟩
    have hc' : c ∈ m0.edges := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hca hcm⟩
    rw [hedges, Finset.mem_singleton] at ha hc'
    subst ha; subst hc'
    exact lt_irrefl _ hac
  have hw : m0.weight A = A i j := by
    unfold PerfectMatching.weight
    rw [hedges, Finset.prod_singleton]
    change A i (f i) = A i j
    simp [f]
  rw [hc, hw]
  simp

/-- Closed-form Pfaffian of a `4 × 4` matrix on `Finset.univ`:
`A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2`. -/
theorem pfaffian_fin4 {K : Type*} [CommRing K] (A : Matrix (Fin 4) (Fin 4) K) :
    pfaffian A (Finset.univ : Finset (Fin 4)) =
      A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2 := by
  let m1 : PerfectMatching (Finset.univ : Finset (Fin 4)) :=
    ⟨![1, 0, 3, 2], by decide, by decide, by decide, by decide⟩
  let m2 : PerfectMatching (Finset.univ : Finset (Fin 4)) :=
    ⟨![2, 3, 0, 1], by decide, by decide, by decide, by decide⟩
  let m3 : PerfectMatching (Finset.univ : Finset (Fin 4)) :=
    ⟨![3, 2, 1, 0], by decide, by decide, by decide, by decide⟩
  have hmem : ∀ m : PerfectMatching (Finset.univ : Finset (Fin 4)),
      m ∈ ({m1, m2, m3} : Finset (PerfectMatching (Finset.univ : Finset (Fin 4)))) := by
    intro m
    have h0ne : m 0 ≠ 0 := m.ne_of_mem 0 (Finset.mem_univ 0)
    have hcases : m 0 = 1 ∨ m 0 = 2 ∨ m 0 = 3 := by
      have h := (m 0).isLt; omega
    simp only [mem_insert, mem_singleton]
    rcases hcases with h01 | h02 | h03
    · left
      have h10 : m 1 = 0 := by rw [← h01, m.invol]
      have h2ne : m 2 ≠ 2 := m.ne_of_mem 2 (Finset.mem_univ 2)
      have h20 : m 2 ≠ 0 := fun h =>
        absurd (m.injective (h.trans h10.symm)) (by decide)
      have h21 : m 2 ≠ 1 := fun h =>
        absurd (m.injective (h.trans h01.symm)) (by decide)
      have h23 : m 2 = 3 := by have := (m 2).isLt; omega
      have h32 : m 3 = 2 := by rw [← h23, m.invol]
      ext i; fin_cases i <;> simp [m1, h01, h10, h23, h32]
    · right; left
      have h20 : m 2 = 0 := by rw [← h02, m.invol]
      have h1ne : m 1 ≠ 1 := m.ne_of_mem 1 (Finset.mem_univ 1)
      have h10 : m 1 ≠ 0 := fun h =>
        absurd (m.injective (h.trans h20.symm)) (by decide)
      have h12 : m 1 ≠ 2 := fun h =>
        absurd (m.injective (h.trans h02.symm)) (by decide)
      have h13 : m 1 = 3 := by have := (m 1).isLt; omega
      have h31 : m 3 = 1 := by rw [← h13, m.invol]
      ext i; fin_cases i <;> simp [m2, h02, h20, h13, h31]
    · right; right
      have h30 : m 3 = 0 := by rw [← h03, m.invol]
      have h1ne : m 1 ≠ 1 := m.ne_of_mem 1 (Finset.mem_univ 1)
      have h10 : m 1 ≠ 0 := fun h =>
        absurd (m.injective (h.trans h30.symm)) (by decide)
      have h13 : m 1 ≠ 3 := fun h =>
        absurd (m.injective (h.trans h03.symm)) (by decide)
      have h12 : m 1 = 2 := by have := (m 1).isLt; omega
      have h21 : m 2 = 1 := by rw [← h12, m.invol]
      ext i; fin_cases i <;> simp [m3, h03, h30, h12, h21]
  have huniv : (Finset.univ : Finset (PerfectMatching (Finset.univ : Finset (Fin 4)))) =
      {m1, m2, m3} := by
    ext m; simp [hmem m]
  have h12 : m1 ≠ m2 := by
    intro h; have := congrArg (fun m => m 0) h; simp [m1, m2] at this
  have h13 : m1 ≠ m3 := by
    intro h; have := congrArg (fun m => m 0) h; simp [m1, m3] at this
  have h23 : m2 ≠ m3 := by
    intro h; have := congrArg (fun m => m 0) h; simp [m2, m3] at this
  unfold pfaffian
  rw [huniv, Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton]
  have hc1 : m1.crossingCount = 0 := by decide
  have hc2 : m2.crossingCount = 1 := by decide
  have hc3 : m3.crossingCount = 0 := by decide
  have he1 : m1.edges = {0, 2} := by decide
  have he2 : m2.edges = {0, 1} := by decide
  have he3 : m3.edges = {0, 1} := by decide
  rw [hc1, hc2, hc3]
  unfold PerfectMatching.weight
  rw [he1, he2, he3]
  simp only [Finset.prod_insert, Finset.mem_singleton, Fin.reduceEq, not_false_eq_true,
    Finset.prod_singleton, m1, m2, m3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Concrete realization of the even-parity symmetric 4-ary matchgate signature `[1, 0, c, 0, c^2]`
as the Pfaffian signature of the constant upper-triangular matrix `c`. -/
theorem pfaffianSig_const_fin4 {K : Type*} [CommRing K] (c : K) :
    pfaffianSig (Matrix.of fun _ _ : Fin 4 => c) =
      symmetricSig 4 ![1, 0, c, 0, c ^ 2] := by
  let A : Matrix (Fin 4) (Fin 4) K := Matrix.of fun _ _ => c
  funext x
  let S : Finset (Fin 4) := Finset.univ.filter fun i => x i = true
  have hle : S.card ≤ 4 := by
    calc S.card ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_filter_le _ _
      _ = 4 := Fintype.card_fin 4
  have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 := by omega
  change pfaffian A S = symmetricSig 4 ![1, 0, c, 0, c ^ 2] x
  rcases hcases with h0 | h1 | h2 | h3 | h4
  · have hSe : S = ∅ := Finset.card_eq_zero.mp h0
    rw [hSe, pfaffian_empty]
    simp [symmetricSig, hammingWeight, S, h0]
  · rw [pfaffian_of_odd_card A (by rw [h1]; decide)]
    simp [symmetricSig, hammingWeight, S, h1]
  · rcases Finset.card_eq_two.mp h2 with ⟨i, j, hij, hSij⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [hSij, pfaffian_pair A hlt]
      simp [A, symmetricSig, hammingWeight, S, h2]
    · have hSji : S = {j, i} := by rw [hSij, Finset.pair_comm]
      rw [hSji, pfaffian_pair A hgt]
      simp [A, symmetricSig, hammingWeight, S, h2]
  · rw [pfaffian_of_odd_card A (by rw [h3]; decide)]
    simp [symmetricSig, hammingWeight, S, h3]
  · have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by rw [h4, Fintype.card_fin])
    rw [hSu, pfaffian_fin4 A]
    have hhw : hammingWeight x = 4 := h4
    simp only [A, Matrix.of_apply, symmetricSig, hhw]
    change c * c - c * c + c * c = c ^ 2
    ring

/-! ### Matchgate Realizability Theorem (`pfaffianSig_satisfiesMGI`) -/

section Realizability

/-- Pairing lemma: if a finite type admits a fixed-point-free involution `φ` that negates `f`,
then `∑ x, f x = 0` over any commutative ring (including characteristic 2). -/
private theorem sum_eq_zero_of_neg_involution {α : Type*} [Fintype α] {K : Type*} [CommRing K]
    (φ : α → α) (hinv : ∀ x, φ (φ x) = x) (hfix : ∀ x, φ x ≠ x)
    (f : α → K) (hneg : ∀ x, f (φ x) = -f x) :
    ∑ x : α, f x = 0 := by
  classical
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let A : Finset α := Finset.univ.filter (fun x => e x < e (φ x))
  let B : Finset α := Finset.univ.filter (fun x => e (φ x) < e x)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : A ∪ B = Finset.univ := by
    ext x
    simp only [A, B, mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact lt_or_gt_of_ne (fun heq => hfix x (e.injective heq).symm)
  have hsumB : ∑ x ∈ B, f x = ∑ x ∈ A, f (φ x) := by
    refine (Finset.sum_bij (fun x _ => φ x) ?_ ?_ ?_ ?_).symm
    · intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hinv]
      exact (Finset.mem_filter.mp hx).2
    · intro x _ y _ hxy
      have := congrArg φ hxy
      simpa [hinv] using this
    · intro y hy
      refine ⟨φ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hinv y⟩
      rw [hinv]
      exact (Finset.mem_filter.mp hy).2
    · intro _ _; rfl
  rw [← hunion, Finset.sum_union hdisj, hsumB, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [hneg x, add_neg_cancel]

/-- Indicator in `ZMod 2` for whether `z` lies strictly between `x` and `y`. -/
private def betweenZ2 {n : ℕ} (x y z : Fin n) : ZMod 2 :=
  if (x < z ∧ z < y) ∨ (y < z ∧ z < x) then 1 else 0

private theorem betweenZ2_comm {n : ℕ} (x y z : Fin n) :
    betweenZ2 x y z = betweenZ2 y x z := by
  unfold betweenZ2
  congr 1
  exact propext or_comm

private theorem betweenZ2_left {n : ℕ} (x y : Fin n) : betweenZ2 x y x = 0 := by
  simp [betweenZ2]

private theorem betweenZ2_right {n : ℕ} (x y : Fin n) : betweenZ2 x y y = 0 := by
  simp [betweenZ2]

/-- Symmetric indicator in `ZMod 2` for whether edges `{a, b}` (`a < b`) and `{c, d}` (`c < d`)
cross. -/
private def edgesCrossZ2 {n : ℕ} (a b c d : Fin n) : ZMod 2 :=
  if (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b) then 1 else 0

private theorem edgesCrossZ2_eq_betweenZ2 {n : ℕ} {a b c d : Fin n}
    (hab : a < b) (hcd : c < d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    edgesCrossZ2 a b c d = betweenZ2 c d a + betweenZ2 c d b := by
  unfold edgesCrossZ2 betweenZ2
  have h1 : (a : ℕ) < b := hab
  have h2 : (c : ℕ) < d := hcd
  have h3 : (a : ℕ) ≠ c := fun h => hac (Fin.ext h)
  have h4 : (a : ℕ) ≠ d := fun h => had (Fin.ext h)
  have h5 : (b : ℕ) ≠ c := fun h => hbc (Fin.ext h)
  have h6 : (b : ℕ) ≠ d := fun h => hbd (Fin.ext h)
  split_ifs
  all_goals first
    | rfl
    | (exfalso; simp only [Fin.lt_def] at *; omega)

private theorem betweenZ2_swap {n : ℕ} {a b c d : Fin n}
    (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    betweenZ2 c d a + betweenZ2 c d b = betweenZ2 a b c + betweenZ2 a b d := by
  rcases lt_or_gt_of_ne hab with hab' | hba'
  · rcases lt_or_gt_of_ne hcd with hcd' | hdc'
    · rw [← edgesCrossZ2_eq_betweenZ2 hab' hcd' hac had hbc hbd,
        ← edgesCrossZ2_eq_betweenZ2 hcd' hab' hac.symm hbc.symm had.symm hbd.symm]
      unfold edgesCrossZ2; congr 1; exact propext or_comm
    · rw [betweenZ2_comm c d a, betweenZ2_comm c d b, add_comm (betweenZ2 a b c),
        ← edgesCrossZ2_eq_betweenZ2 hab' hdc' had hac hbd hbc,
        ← edgesCrossZ2_eq_betweenZ2 hdc' hab' had.symm hbd.symm hac.symm hbc.symm]
      unfold edgesCrossZ2; congr 1; exact propext or_comm
  · rcases lt_or_gt_of_ne hcd with hcd' | hdc'
    · rw [add_comm (betweenZ2 c d a), betweenZ2_comm a b c, betweenZ2_comm a b d,
        ← edgesCrossZ2_eq_betweenZ2 hba' hcd' hbc hbd hac had,
        ← edgesCrossZ2_eq_betweenZ2 hcd' hba' hbc.symm hac.symm hbd.symm had.symm]
      unfold edgesCrossZ2; congr 1; exact propext or_comm
    · rw [betweenZ2_comm c d a, betweenZ2_comm c d b, add_comm (betweenZ2 d c a),
        betweenZ2_comm a b c, betweenZ2_comm a b d, add_comm (betweenZ2 b a c),
        ← edgesCrossZ2_eq_betweenZ2 hba' hdc' hbd hbc had hac,
        ← edgesCrossZ2_eq_betweenZ2 hdc' hba' hbd.symm had.symm hbc.symm hac.symm]
      unfold edgesCrossZ2; congr 1; exact propext or_comm

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private theorem sum_edges_add_endpoint {n : ℕ} {S : Finset (Fin n)} (m : PerfectMatching S)
    {V : Finset (Fin n)} (hV : ∀ v ∈ V, m v ∈ V) (g : Fin n → ZMod 2) :
    ∑ a ∈ m.edges.filter (· ∈ V), (g a + g (m a)) = ∑ v ∈ V ∩ S, g v := by
  let E₁ : Finset (Fin n) := (V ∩ S).filter (fun v => v < m v)
  let E₂ : Finset (Fin n) := (V ∩ S).filter (fun v => m v < v)
  have hE₁ : E₁ = m.edges.filter (· ∈ V) := by
    ext v
    simp only [E₁, PerfectMatching.edges, mem_filter, mem_inter, mem_univ, true_and]
    exact ⟨fun ⟨⟨hvV, _⟩, hlt⟩ => ⟨hlt, hvV⟩, fun ⟨hlt, hvV⟩ => ⟨⟨hvV, m.lt_mem hlt⟩, hlt⟩⟩
  have hdisj : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : E₁ ∪ E₂ = V ∩ S := by
    ext v
    simp only [E₁, E₂, mem_union, mem_filter, mem_inter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · rintro ⟨hvV, hvS⟩
      rcases lt_or_gt_of_ne (m.ne_of_mem v hvS) with h | h
      · exact Or.inr ⟨⟨hvV, hvS⟩, h⟩
      · exact Or.inl ⟨⟨hvV, hvS⟩, h⟩
  have hE₂ : ∑ v ∈ E₂, g v = ∑ a ∈ E₁, g (m a) := by
    refine (Finset.sum_bij (fun a _ => m a) ?_ ?_ ?_ ?_).symm
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haVS, halt⟩
      rcases Finset.mem_inter.mp haVS with ⟨haV, haS⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hV a haV, m.mem_of_mem a haS⟩, ?_⟩
      rw [m.invol]; exact halt
    · intro a _ b _ hab
      exact m.injective hab
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvVS, hvlt⟩
      rcases Finset.mem_inter.mp hvVS with ⟨hvV, hvS⟩
      refine ⟨m v, Finset.mem_filter.mpr
        ⟨Finset.mem_inter.mpr ⟨hV v hvV, m.mem_of_mem v hvS⟩, ?_⟩, m.invol v⟩
      rw [m.invol]; exact hvlt
    · intro _ _; rfl
  rw [← hunion, Finset.sum_union hdisj, hE₂, ← Finset.sum_add_distrib, hE₁]

private theorem crossingCount_cast_zmod2_split {n : ℕ} {S : Finset (Fin n)}
    (m : PerfectMatching S) (V : Finset (Fin n)) :
    (m.crossingCount : ZMod 2) =
      ((Finset.univ.filter fun p : Fin n × Fin n =>
          p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 < p.2 ∧ p.2 < m p.1 ∧ m p.1 < m p.2).card : ZMod 2) +
      ((Finset.univ.filter fun p : Fin n × Fin n =>
          p.1 ∉ V ∧ p.2 ∉ V ∧ p.1 < p.2 ∧ p.2 < m p.1 ∧ m p.1 < m p.2).card : ZMod 2) +
      ∑ a ∈ m.edges.filter (· ∈ V), ∑ c ∈ m.edges.filter (· ∉ V),
        edgesCrossZ2 a (m a) c (m c) := by
  let X : Finset (Fin n × Fin n) := Finset.univ.filter fun p =>
    p.1 < p.2 ∧ p.2 < m p.1 ∧ m p.1 < m p.2
  let X11 := Finset.univ.filter fun p : Fin n × Fin n =>
    p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 < p.2 ∧ p.2 < m p.1 ∧ m p.1 < m p.2
  let X00 := Finset.univ.filter fun p : Fin n × Fin n =>
    p.1 ∉ V ∧ p.2 ∉ V ∧ p.1 < p.2 ∧ p.2 < m p.1 ∧ m p.1 < m p.2
  let X10 := Finset.univ.filter fun p : Fin n × Fin n =>
    p.1 ∈ V ∧ p.2 ∉ V ∧ p.1 < p.2 ∧ p.2 < m p.1 ∧ m p.1 < m p.2
  let X01 := Finset.univ.filter fun p : Fin n × Fin n =>
    p.1 ∉ V ∧ p.2 ∈ V ∧ p.1 < p.2 ∧ p.2 < m p.1 ∧ m p.1 < m p.2
  have hpart : X.card = X11.card + X00.card + (X10.card + X01.card) := by
    have hdisj1 : Disjoint X11 X00 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
    have hdisj2 : Disjoint X10 X01 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
    have hdisj12 : Disjoint (X11 ∪ X00) (X10 ∪ X01) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [mem_union, mem_filter, mem_univ, true_and, X11, X00, X10, X01] at h1 h2
      tauto
    have hun : (X11 ∪ X00) ∪ (X10 ∪ X01) = X := by
      ext p
      simp only [mem_union, mem_filter, mem_univ, true_and, X, X11, X00, X10, X01]
      tauto
    rw [← hun, Finset.card_union_of_disjoint hdisj12,
      Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2]
  have hcross :
      ((X10.card + X01.card : ℕ) : ZMod 2) =
        ∑ a ∈ m.edges.filter (· ∈ V), ∑ c ∈ m.edges.filter (· ∉ V),
          edgesCrossZ2 a (m a) c (m c) := by
    have hE10 :
        X10.card = (m.edges.filter (· ∈ V) ×ˢ m.edges.filter (· ∉ V) |>.filter
          fun p => p.1 < p.2 ∧ p.2 < m p.1 ∧ m p.1 < m p.2).card := by
      congr 1; ext ⟨a, c⟩
      simp only [X10, PerfectMatching.edges, mem_filter, mem_univ, true_and, mem_product]
      constructor
      · rintro ⟨haV, hcV, h1, h2, h3⟩
        exact ⟨⟨⟨lt_trans h1 h2, haV⟩, ⟨lt_trans h2 h3, hcV⟩⟩, h1, h2, h3⟩
      · rintro ⟨⟨⟨_, haV⟩, ⟨_, hcV⟩⟩, h1, h2, h3⟩
        exact ⟨haV, hcV, h1, h2, h3⟩
    have hE01 :
        X01.card = (m.edges.filter (· ∈ V) ×ˢ m.edges.filter (· ∉ V) |>.filter
          fun p => p.2 < p.1 ∧ p.1 < m p.2 ∧ m p.2 < m p.1).card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · rintro ⟨c, a⟩ hca
        rcases (Finset.mem_filter.mp hca).2 with ⟨hcV, haV, h1, h2, h3⟩
        simp only [PerfectMatching.edges, mem_filter, mem_product, mem_univ, true_and]
        exact ⟨⟨⟨lt_trans h2 h3, haV⟩, ⟨lt_trans h1 h2, hcV⟩⟩, h1, h2, h3⟩
      · rintro ⟨c₁, a₁⟩ _ ⟨c₂, a₂⟩ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
      · rintro ⟨a, c⟩ hac
        simp only [PerfectMatching.edges, mem_filter, mem_product, mem_univ, true_and] at hac
        rcases hac with ⟨⟨⟨_, haV⟩, ⟨_, hcV⟩⟩, h1, h2, h3⟩
        exact ⟨(c, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcV, haV, h1, h2, h3⟩, rfl⟩
    let A := (m.edges.filter (· ∈ V) ×ˢ m.edges.filter (· ∉ V)).filter
      fun p => p.1 < p.2 ∧ p.2 < m p.1 ∧ m p.1 < m p.2
    let B := (m.edges.filter (· ∈ V) ×ˢ m.edges.filter (· ∉ V)).filter
      fun p => p.2 < p.1 ∧ p.1 < m p.2 ∧ m p.2 < m p.1
    have hdisjAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    have hunAB : A ∪ B = (m.edges.filter (· ∈ V) ×ˢ m.edges.filter (· ∉ V)).filter
        fun p => (p.1 < p.2 ∧ p.2 < m p.1 ∧ m p.1 < m p.2) ∨
          (p.2 < p.1 ∧ p.1 < m p.2 ∧ m p.2 < m p.1) := by
      ext p; simp only [A, B, mem_union, mem_filter]; tauto
    rw [hE10, hE01, ← Finset.card_union_of_disjoint hdisjAB, hunAB]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    unfold edgesCrossZ2
    split_ifs <;> simp
  change (X.card : ZMod 2) = _
  rw [hpart, Nat.cast_add, Nat.cast_add, hcross]

/-- The alternating-walk transition permutation `T(v, b) = (μ b v, !b)` induced by two involutions
`m₁, m₂ : Fin n → Fin n`. -/
private def altStep {n : ℕ} (m₁ m₂ : Fin n → Fin n)
    (h₁ : ∀ i, m₁ (m₁ i) = i) (h₂ : ∀ i, m₂ (m₂ i) = i) :
    Equiv.Perm (Fin n × Bool) where
  toFun := fun (v, b) => (if b then m₂ v else m₁ v, !b)
  invFun := fun (v, b) => (if !b then m₂ v else m₁ v, !b)
  left_inv := fun (v, b) => by cases b <;> simp [h₁, h₂]
  right_inv := fun (v, b) => by cases b <;> simp [h₁, h₂]

private def flipColor {n : ℕ} (x : Fin n × Bool) : Fin n × Bool := (x.1, !x.2)

private theorem altStep_conj_flipColor {n : ℕ} (m₁ m₂ : Fin n → Fin n)
    (h₁ : ∀ i, m₁ (m₁ i) = i) (h₂ : ∀ i, m₂ (m₂ i) = i) (x : Fin n × Bool) :
    flipColor (altStep m₁ m₂ h₁ h₂ x) = (altStep m₁ m₂ h₁ h₂)⁻¹ (flipColor x) := by
  rcases x with ⟨v, b⟩
  cases b <;> rfl

private theorem altStep_period_exists {n : ℕ} (T : Equiv.Perm (Fin n × Bool))
    (x₀ : Fin n × Bool) :
    ∃ M : ℕ, 0 < M ∧ (T ^ M) x₀ = x₀ := by
  rcases Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (T ^ k) x₀) with ⟨a, b, hne, hab⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨b - a, by omega, ?_⟩
    have hsplit : b = a + (b - a) := by omega
    rw [hsplit, pow_add, Equiv.Perm.mul_apply] at hab
    exact (T ^ a).injective hab.symm
  · refine ⟨a - b, by omega, ?_⟩
    have hsplit : a = b + (a - b) := by omega
    rw [hsplit, pow_add, Equiv.Perm.mul_apply] at hab
    exact (T ^ b).injective hab

/-- Period of `x₀` under `T`. -/
private noncomputable def orbitPeriod {n : ℕ} (T : Equiv.Perm (Fin n × Bool))
    (x₀ : Fin n × Bool) : ℕ :=
  Nat.find (altStep_period_exists T x₀)

private theorem orbitPeriod_pos {n : ℕ} (T : Equiv.Perm (Fin n × Bool)) (x₀ : Fin n × Bool) :
    0 < orbitPeriod T x₀ :=
  (Nat.find_spec (altStep_period_exists T x₀)).1

private theorem orbitPeriod_pow_eq {n : ℕ} (T : Equiv.Perm (Fin n × Bool)) (x₀ : Fin n × Bool) :
    (T ^ orbitPeriod T x₀) x₀ = x₀ :=
  (Nat.find_spec (altStep_period_exists T x₀)).2

private theorem orbitPeriod_inj {n : ℕ} (T : Equiv.Perm (Fin n × Bool)) (x₀ : Fin n × Bool)
    {a b : ℕ} (ha : a < orbitPeriod T x₀) (hb : b < orbitPeriod T x₀)
    (heq : (T ^ a) x₀ = (T ^ b) x₀) : a = b := by
  unfold orbitPeriod at ha hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : (T ^ (b - a)) x₀ = x₀ := by
      have hs : b = a + (b - a) := by omega
      rw [hs, pow_add, Equiv.Perm.mul_apply] at heq
      exact (T ^ a).injective heq.symm
    exact Nat.find_min (altStep_period_exists T x₀) (by omega) ⟨by omega, hsub⟩
  · have hsub : (T ^ (a - b)) x₀ = x₀ := by
      have hs : a = b + (a - b) := by omega
      rw [hs, pow_add, Equiv.Perm.mul_apply] at heq
      exact (T ^ b).injective heq
    exact Nat.find_min (altStep_period_exists T x₀) (by omega) ⟨by omega, hsub⟩

private theorem orbitPeriod_pow_mod {n : ℕ} (T : Equiv.Perm (Fin n × Bool))
    (x₀ : Fin n × Bool) (k : ℕ) :
    (T ^ k) x₀ = (T ^ (k % orbitPeriod T x₀)) x₀ := by
  let M := orbitPeriod T x₀
  have hmul : ∀ q : ℕ, (T ^ (M * q)) x₀ = x₀ := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, orbitPeriod_pow_eq, ih]
  have hdiv : k = M * (k / M) + k % M := (Nat.div_add_mod k M).symm
  conv_lhs => rw [hdiv, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]

private noncomputable def orbitSet {n : ℕ} (T : Equiv.Perm (Fin n × Bool))
    (x₀ : Fin n × Bool) : Finset (Fin n × Bool) :=
  (Finset.range (orbitPeriod T x₀)).image (fun k => (T ^ k) x₀)

private theorem orbitSet_card {n : ℕ} (T : Equiv.Perm (Fin n × Bool)) (x₀ : Fin n × Bool) :
    (orbitSet T x₀).card = orbitPeriod T x₀ := by
  unfold orbitSet
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb heq
  exact orbitPeriod_inj T x₀ (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) heq

private theorem mem_orbitSet_apply {n : ℕ} (T : Equiv.Perm (Fin n × Bool)) (x₀ : Fin n × Bool)
    {x : Fin n × Bool} (hx : x ∈ orbitSet T x₀) : T x ∈ orbitSet T x₀ := by
  rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
  have h1 : T ((T ^ k) x₀) = (T ^ (k + 1)) x₀ := by
    rw [pow_succ', Equiv.Perm.mul_apply]
  rw [h1, orbitPeriod_pow_mod]
  exact Finset.mem_image.mpr
    ⟨(k + 1) % orbitPeriod T x₀,
      Finset.mem_range.mpr (Nat.mod_lt _ (orbitPeriod_pos T x₀)), rfl⟩

private theorem mem_orbitSet_symm_apply {n : ℕ} (T : Equiv.Perm (Fin n × Bool))
    (x₀ : Fin n × Bool) {x : Fin n × Bool} (hx : x ∈ orbitSet T x₀) :
    T⁻¹ x ∈ orbitSet T x₀ := by
  rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
  let M := orbitPeriod T x₀
  have hkM : k < M := Finset.mem_range.mp hk
  have hMpos : 0 < M := orbitPeriod_pos T x₀
  have h1 : T⁻¹ ((T ^ k) x₀) = (T ^ ((k + M - 1) % M)) x₀ := by
    apply T.injective
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.coe_one, id_eq]
    have h2 : T ((T ^ ((k + M - 1) % M)) x₀) = (T ^ ((k + M - 1) % M + 1)) x₀ := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    conv_rhs => rw [h2, orbitPeriod_pow_mod]
    have hmod : ((k + M - 1) % M + 1) % M = k := by
      by_cases hk0 : k = 0
      · subst hk0
        have hlt : M - 1 < M := by omega
        rw [zero_add, Nat.mod_eq_of_lt hlt, show M - 1 + 1 = M by omega, Nat.mod_self]
      · have heq : k + M - 1 = (k - 1) + M := by omega
        have hkm : k - 1 < M := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hkm,
          show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hkM]
    change (T ^ k) x₀ = (T ^ (((k + M - 1) % M + 1) % M)) x₀
    rw [hmod]
  rw [h1]
  exact Finset.mem_image.mpr
    ⟨(k + M - 1) % M, Finset.mem_range.mpr (Nat.mod_lt _ hMpos), rfl⟩

private theorem flipColor_pow {n : ℕ} (m₁ m₂ : Fin n → Fin n)
    (h₁ : ∀ i, m₁ (m₁ i) = i) (h₂ : ∀ i, m₂ (m₂ i) = i)
    (x₀ : Fin n × Bool) (hfix0 : (altStep m₁ m₂ h₁ h₂)⁻¹ x₀ = flipColor x₀) :
    ∀ k < orbitPeriod (altStep m₁ m₂ h₁ h₂) x₀,
      flipColor ((altStep m₁ m₂ h₁ h₂ ^ k) x₀) =
        (altStep m₁ m₂ h₁ h₂ ^ (orbitPeriod (altStep m₁ m₂ h₁ h₂) x₀ - 1 - k)) x₀ := by
  set T := altStep m₁ m₂ h₁ h₂
  set M := orbitPeriod T x₀
  intro k hk
  induction k with
  | zero =>
    simp only [pow_zero, Equiv.Perm.coe_one, id_eq, Nat.sub_zero]
    rw [← hfix0]
    apply T.injective
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.coe_one, id_eq]
    have hM1 : (M - 1) + 1 = M := by have := orbitPeriod_pos T x₀; omega
    have h1 : T ((T ^ (M - 1)) x₀) = (T ^ M) x₀ := by
      conv_rhs => rw [← hM1, pow_succ', Equiv.Perm.mul_apply]
    rw [h1, orbitPeriod_pow_eq]
  | succ k ih =>
    have hk' : k < M := by omega
    have hstep : (T ^ (k + 1)) x₀ = T ((T ^ k) x₀) := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    rw [hstep, altStep_conj_flipColor, ih hk']
    apply T.injective
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.coe_one, id_eq]
    have hsub : M - 1 - k = (M - 1 - (k + 1)) + 1 := by omega
    conv_lhs => rw [hsub, pow_succ', Equiv.Perm.mul_apply]

private abbrev pfaffPset {n : ℕ} (α β : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => α i ≠ β i)

private abbrev pfaffS₁ {n : ℕ} (α β : Fin n → Bool) (j : Fin (diffPositions α β).length) :
    Finset (Fin n) :=
  Finset.univ.filter (fun i => flipBit α (diffPositions α β)[j] i = true)

private abbrev pfaffS₂ {n : ℕ} (α β : Fin n → Bool) (j : Fin (diffPositions α β).length) :
    Finset (Fin n) :=
  Finset.univ.filter (fun i => flipBit β (diffPositions α β)[j] i = true)

private abbrev PfaffTriple {n : ℕ} (α β : Fin n → Bool) :=
  Σ j : Fin (diffPositions α β).length,
    PerfectMatching (pfaffS₁ α β j) × PerfectMatching (pfaffS₂ α β j)

private theorem pfaff_symm_diff {n : ℕ} (α β : Fin n → Bool)
    (j : Fin (diffPositions α β).length) (i : Fin n) :
    (i ∈ pfaffS₁ α β j ↔ i ∉ pfaffS₂ α β j) ↔ i ∈ pfaffPset α β := by
  simp only [pfaffS₁, pfaffS₂, pfaffPset, mem_filter, mem_univ, true_and]
  by_cases hi : i = (diffPositions α β)[j]
  · subst hi
    simp only [flipBit_self]
    cases α (diffPositions α β)[j] <;> cases β (diffPositions α β)[j] <;> simp
  · simp only [flipBit_ne _ hi]
    cases α i <;> cases β i <;> simp

private theorem pfaff_mem_Pset_iff {n : ℕ} (α β : Fin n → Bool) (i : Fin n) :
    i ∈ pfaffPset α β ↔ i ∈ diffPositions α β := by
  simp only [pfaffPset, mem_filter, mem_univ, true_and, mem_diffPositions_iff]

/-- Given a triple `(j, m₁, m₂)` for `(α, β)`, construct the alternating-path vertex set `V`
starting at `P[j]` and the unique other endpoint index `j' ≠ j`. -/
private noncomputable def pfaffStep {n : ℕ} (α β : Fin n → Bool) (t : PfaffTriple α β) :
    { res : Finset (Fin n) × Fin (diffPositions α β).length //
        let V := res.1
        let j' := res.2
        j' ≠ t.1 ∧
        (∀ v ∈ V, t.2.1 v ∈ V) ∧
        (∀ v ∈ V, t.2.2 v ∈ V) ∧
        V ∩ pfaffPset α β = {(diffPositions α β)[t.1], (diffPositions α β)[j']} ∧
        V = (orbitSet (altStep t.2.1.toFun t.2.2.toFun t.2.1.invol t.2.2.invol)
              ((diffPositions α β)[t.1],
                decide ((diffPositions α β)[t.1] ∈ pfaffS₂ α β t.1))).image Prod.fst } := by
  classical
  let P := diffPositions α β
  let Pset := pfaffPset α β
  let S₁ := pfaffS₁ α β
  let S₂ := pfaffS₂ α β
  have hsymm_diff := pfaff_symm_diff α β
  have hPset_iff := pfaff_mem_Pset_iff α β
  rcases t with ⟨j, m₁, m₂⟩
  let p : Fin n := P[j]
  have hpP : p ∈ Pset := (hPset_iff p).mpr (List.getElem_mem _)
  let b₀ : Bool := decide (p ∈ S₂ j)
  let x₀ : Fin n × Bool := (p, b₀)
  let T := altStep m₁.toFun m₂.toFun m₁.invol m₂.invol
  let C := orbitSet T x₀
  let M := orbitPeriod T x₀
  let V : Finset (Fin n) := C.image Prod.fst
  -- `p` is fixed by the `!b₀`-matching and moved by the `b₀`-matching.
  have hp_fix : (if !b₀ then m₂ p else m₁ p) = p := by
    by_cases h2 : p ∈ S₂ j
    · have h1 : p ∉ S₁ j := (hsymm_diff j p).mpr hpP |>.not.mpr (not_not.mpr h2)
      simp [b₀, h2, m₁.eq_of_not_mem p h1]
    · have h1 : p ∈ S₁ j := (hsymm_diff j p).mpr hpP |>.mpr h2
      simp [b₀, h2, m₂.eq_of_not_mem p h2]
  have hp_move : (if b₀ then m₂ p else m₁ p) ≠ p := by
    by_cases h2 : p ∈ S₂ j
    · simp [b₀, h2, m₂.ne_of_mem p h2]
    · have h1 : p ∈ S₁ j := (hsymm_diff j p).mpr hpP |>.mpr h2
      simp [b₀, h2, m₁.ne_of_mem p h1]
  have hfix0 : T⁻¹ x₀ = flipColor x₀ := by
    change (if !b₀ then m₂ p else m₁ p, !b₀) = (p, !b₀)
    rw [hp_fix]
  -- `C` is closed under `flipColor`, hence `C = V ×ˢ univ` and `M = 2 * V.card`.
  have hC_flip : ∀ x ∈ C, flipColor x ∈ C := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    rw [flipColor_pow m₁.toFun m₂.toFun m₁.invol m₂.invol x₀ hfix0 k (Finset.mem_range.mp hk)]
    exact Finset.mem_image.mpr
      ⟨M - 1 - k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega), rfl⟩
  have hC_prod : C = V ×ˢ (Finset.univ : Finset Bool) := by
    ext ⟨v, b⟩
    simp only [mem_product, mem_univ, and_true, V, mem_image]
    constructor
    · intro h; exact ⟨(v, b), h, rfl⟩
    · rintro ⟨⟨v', b'⟩, hmem, rfl⟩
      by_cases hbb : b = b'
      · subst hbb; exact hmem
      · have hnot : b = !b' := by cases b <;> cases b' <;> simp_all
        subst hnot
        exact hC_flip (v', b') hmem
  have hM_even : M = 2 * V.card := by
    have hc := orbitSet_card T x₀
    change C.card = M at hc
    rw [← hc, hC_prod, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
  -- `V` has at least 2 elements (`p` and `μ b₀ p`).
  have hV_ge2 : 2 ≤ V.card := by
    have hpV : p ∈ V := Finset.mem_image.mpr ⟨x₀,
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (orbitPeriod_pos T x₀), rfl⟩, rfl⟩
    have hqV : (if b₀ then m₂ p else m₁ p) ∈ V := by
      have hTx : T x₀ ∈ C := mem_orbitSet_apply T x₀
        (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (orbitPeriod_pos T x₀), rfl⟩)
      exact Finset.mem_image.mpr ⟨T x₀, hTx, rfl⟩
    have hsub : ({p, if b₀ then m₂ p else m₁ p} : Finset (Fin n)) ⊆ V := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl <;> assumption
    have hc2 : ({p, if b₀ then m₂ p else m₁ p} : Finset (Fin n)).card = 2 :=
      Finset.card_pair hp_move.symm
    rw [← hc2]
    exact Finset.card_le_card hsub
  -- `V` is closed under `m₁` and `m₂`.
  have hm1V : ∀ v ∈ V, m₁ v ∈ V := by
    intro v hv
    have hvC : (v, false) ∈ C := by
      rw [hC_prod]; exact Finset.mem_product.mpr ⟨hv, Finset.mem_univ _⟩
    exact Finset.mem_image.mpr ⟨T (v, false), mem_orbitSet_apply T x₀ hvC, rfl⟩
  have hm2V : ∀ v ∈ V, m₂ v ∈ V := by
    intro v hv
    have hvC : (v, true) ∈ C := by
      rw [hC_prod]; exact Finset.mem_product.mpr ⟨hv, Finset.mem_univ _⟩
    exact Finset.mem_image.mpr ⟨T (v, true), mem_orbitSet_apply T x₀ hvC, rfl⟩
  -- Characterize `T x = flipColor x` on `C`: occurs ONLY at `k = M - 1` and `k = V.card - 1`.
  set L := V.card
  let x₁ := (T ^ (L - 1)) x₀
  let q : Fin n := x₁.1
  have hL1_lt : L - 1 < M := by omega
  have hx₁_C : x₁ ∈ C :=
    Finset.mem_image.mpr ⟨L - 1, Finset.mem_range.mpr hL1_lt, rfl⟩
  have hqV : q ∈ V := Finset.mem_image.mpr ⟨x₁, hx₁_C, rfl⟩
  have hx₁_bounce : T x₁ = flipColor x₁ := by
    have hLsucc : (L - 1) + 1 = L := by omega
    have hTx1 : T x₁ = (T ^ L) x₀ := by
      dsimp only [x₁]
      conv_rhs => rw [← hLsucc, pow_succ', Equiv.Perm.mul_apply]
    rw [hTx1]
    have hfp := flipColor_pow m₁.toFun m₂.toFun m₁.invol m₂.invol x₀ hfix0 (L - 1) hL1_lt
    change flipColor x₁ = (T ^ (M - 1 - (L - 1))) x₀ at hfp
    rw [hfp]
    congr 2
    omega
  -- No degree-0 vertex is in `V` (since `M ≥ 4`).
  have hdeg_pos : ∀ v ∈ V, v ∈ S₁ j ∨ v ∈ S₂ j := by
    intro v hv
    by_contra hneither
    push Not at hneither
    have h1 : m₁ v = v := m₁.eq_of_not_mem v hneither.1
    have h2 : m₂ v = v := m₂.eq_of_not_mem v hneither.2
    have hvC : (v, false) ∈ C := by
      rw [hC_prod]; exact Finset.mem_product.mpr ⟨hv, Finset.mem_univ _⟩
    rcases Finset.mem_image.mp hvC with ⟨k, hk, hvk⟩
    have hT2 : (T ^ 2) (v, false) = (v, false) := by
      change T (T (v, false)) = (v, false)
      simp [T, altStep, h1, h2]
    have hpow : (T ^ (k + 2)) x₀ = (T ^ k) x₀ := by
      rw [add_comm, pow_add, Equiv.Perm.mul_apply, hvk, hT2, ← hvk]
    rw [orbitPeriod_pow_mod] at hpow
    have hmod_eq : (k + 2) % M = k :=
      orbitPeriod_inj T x₀ (Nat.mod_lt _ (orbitPeriod_pos T x₀)) (Finset.mem_range.mp hk) hpow
    have hM4 : 4 ≤ M := by omega
    have h1' : (k + 2) % M ≠ k := by
      have hkM := Finset.mem_range.mp hk
      by_cases hlt : k + 2 < M
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have heq : k + 2 = (k + 2 - M) + M := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    exact h1' hmod_eq
  -- `q ∈ Pset` because `T x₁ = flipColor x₁` means `q` is fixed by one matching, while `q` has
  -- degree ≥ 1.
  have hqP : q ∈ Pset := by
    have hfix_q : (if x₁.2 then m₂ q else m₁ q) = q := by
      have hfst := congrArg Prod.fst hx₁_bounce
      exact hfst
    rcases hdeg_pos q hqV with h1 | h2
    · by_cases h2' : q ∈ S₂ j
      · cases hb : x₁.2
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hfix_q
          exact (m₁.ne_of_mem q h1 hfix_q).elim
        · simp only [hb, ↓reduceIte] at hfix_q
          exact (m₂.ne_of_mem q h2' hfix_q).elim
      · exact (hsymm_diff j q).mp ⟨fun _ => h2', fun _ => h1⟩
    · by_cases h1' : q ∈ S₁ j
      · cases hb : x₁.2
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hfix_q
          exact (m₁.ne_of_mem q h1' hfix_q).elim
        · simp only [hb, ↓reduceIte] at hfix_q
          exact (m₂.ne_of_mem q h2 hfix_q).elim
      · exact (hsymm_diff j q).mp ⟨fun h => (h1' h).elim, fun h => (h h2).elim⟩
  -- `q ≠ p` because `p`'s only lifts in `C` are at indices `0` and `M - 1` (neither is `L - 1`).
  have hqp : q ≠ p := by
    intro hEq
    have hx1_cases : x₁ = x₀ ∨ x₁ = flipColor x₀ := by
      rcases x₁ with ⟨v, b⟩
      dsimp only [q] at hEq
      subst hEq
      cases b <;> cases b₀ <;> simp [x₀, flipColor]
    rcases hx1_cases with h0 | h1
    · have := orbitPeriod_inj T x₀ hL1_lt (orbitPeriod_pos T x₀) h0
      omega
    · have hM1 : flipColor x₀ = (T ^ (M - 1)) x₀ := by
        have := flipColor_pow m₁.toFun m₂.toFun m₁.invol m₂.invol x₀ hfix0 0
          (orbitPeriod_pos T x₀)
        simpa using this
      rw [hM1] at h1
      have := orbitPeriod_inj T x₀ hL1_lt (by omega) h1
      omega
  -- Every `v ∈ V ∩ Pset` must be `p` or `q`.
  have hVP : V ∩ Pset = {p, q} := by
    ext v
    simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hvV, hvP⟩
      have hb_ex : ∃ b : Bool, T (v, b) = flipColor (v, b) := by
        by_cases h1 : v ∈ S₁ j
        · have h2 : v ∉ S₂ j := (hsymm_diff j v).mpr hvP |>.mp h1
          exact ⟨true, by simp [T, altStep, flipColor, m₂.eq_of_not_mem v h2]⟩
        · exact ⟨false, by simp [T, altStep, flipColor, m₁.eq_of_not_mem v h1]⟩
      rcases hb_ex with ⟨b, hTb⟩
      have hvbC : (v, b) ∈ C := by
        rw [hC_prod]; exact Finset.mem_product.mpr ⟨hvV, Finset.mem_univ _⟩
      rcases Finset.mem_image.mp hvbC with ⟨k, hk, hvk⟩
      have hkM : k < M := Finset.mem_range.mp hk
      rw [← hvk] at hTb
      have hTlhs : T ((T ^ k) x₀) = (T ^ ((k + 1) % M)) x₀ := by
        rw [← orbitPeriod_pow_mod, pow_succ', Equiv.Perm.mul_apply]
      have hTrhs : flipColor ((T ^ k) x₀) = (T ^ (M - 1 - k)) x₀ :=
        flipColor_pow m₁.toFun m₂.toFun m₁.invol m₂.invol x₀ hfix0 k hkM
      rw [hTlhs, hTrhs] at hTb
      have hkeq : (k + 1) % M = M - 1 - k :=
        orbitPeriod_inj T x₀ (Nat.mod_lt _ (orbitPeriod_pos T x₀)) (by omega) hTb
      by_cases hk_last : k = M - 1
      · left
        subst hk_last
        have hfp := flipColor_pow m₁.toFun m₂.toFun m₁.invol m₂.invol x₀ hfix0 0
          (orbitPeriod_pos T x₀)
        simp only [pow_zero, Equiv.Perm.coe_one, id_eq, Nat.sub_zero] at hfp
        have : (v, b) = flipColor x₀ := by rw [← hvk, ← hfp]
        exact congrArg Prod.fst this
      · right
        have hmod_id : (k + 1) % M = k + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod_id] at hkeq
        have hkL : k = L - 1 := by omega
        subst hkL
        exact (congrArg Prod.fst hvk).symm
    · rintro (rfl | rfl)
      · exact ⟨Finset.mem_image.mpr ⟨x₀,
          Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (orbitPeriod_pos T x₀), rfl⟩, rfl⟩, hpP⟩
      · exact ⟨hqV, hqP⟩
  -- Extract the index `j' : Fin P.length` with `P[j'] = q`.
  have hq_memP : q ∈ P := (hPset_iff q).mp hqP
  let j' : Fin P.length := ⟨P.idxOf q, List.idxOf_lt_length_of_mem hq_memP⟩
  have hj'_eq : P[j'] = q := List.getElem_idxOf (List.idxOf_lt_length_of_mem hq_memP)
  have hj'_ne : j' ≠ j := fun h => hqp (by rw [← hj'_eq, h])
  refine ⟨(V, j'), hj'_ne, hm1V, hm2V, ?_, rfl⟩
  rw [hj'_eq]
  exact hVP

private theorem pfaffS1_swap_iff {n : ℕ} (α β : Fin n → Bool)
    {V : Finset (Fin n)} {j j' : Fin (diffPositions α β).length}
    (hne : j' ≠ j)
    (hVP : V ∩ pfaffPset α β = {(diffPositions α β)[j], (diffPositions α β)[j']})
    (v : Fin n) :
    v ∈ pfaffS₁ α β j' ↔ (if v ∈ V then v ∈ pfaffS₂ α β j else v ∈ pfaffS₁ α β j) := by
  have hsymm_diff := pfaff_symm_diff α β
  have hPset_iff := pfaff_mem_Pset_iff α β
  by_cases hvV : v ∈ V
  · simp only [hvV, ↓reduceIte]
    by_cases hvP : v ∈ pfaffPset α β
    · have hv_mem : v = (diffPositions α β)[j] ∨ v = (diffPositions α β)[j'] := by
        have : v ∈ ({(diffPositions α β)[j], (diffPositions α β)[j']} : Finset (Fin n)) := by
          rw [← hVP]; exact Finset.mem_inter.mpr ⟨hvV, hvP⟩
        simpa using this
      have hne_p : (diffPositions α β)[j] ≠ (diffPositions α β)[j'] :=
        fun h => hne (diffPositions_getElem_inj α β h).symm
      rcases hv_mem with rfl | rfl
      · simp only [pfaffS₁, pfaffS₂, mem_filter, mem_univ, true_and]
        rw [flipBit_ne α hne_p, flipBit_self]
        have hd : α (diffPositions α β)[j] ≠ β (diffPositions α β)[j] :=
          (mem_diffPositions_iff α β _).mp (List.getElem_mem _)
        cases hα : α (diffPositions α β)[j] <;>
          cases hβ : β (diffPositions α β)[j] <;>
          first | rfl | exact absurd (hα.trans hβ.symm) hd
      · simp only [pfaffS₁, pfaffS₂, mem_filter, mem_univ, true_and]
        rw [flipBit_self, flipBit_ne β hne_p.symm]
        have hd : α (diffPositions α β)[j'] ≠ β (diffPositions α β)[j'] :=
          (mem_diffPositions_iff α β _).mp (List.getElem_mem _)
        cases hα : α (diffPositions α β)[j'] <;>
          cases hβ : β (diffPositions α β)[j'] <;>
          first | rfl | exact absurd (hα.trans hβ.symm) hd
    · have h12 : v ∈ pfaffS₁ α β j ↔ v ∈ pfaffS₂ α β j := by
        have := (hsymm_diff j v).not.mpr hvP
        tauto
      have hv_ne1 : v ≠ (diffPositions α β)[j] :=
        fun h => hvP (h ▸ (hPset_iff _).mpr (List.getElem_mem _))
      have hv_ne2 : v ≠ (diffPositions α β)[j'] :=
        fun h => hvP (h ▸ (hPset_iff _).mpr (List.getElem_mem _))
      rw [← h12]
      simp only [pfaffS₁, mem_filter, mem_univ, true_and]
      rw [flipBit_ne _ hv_ne1, flipBit_ne _ hv_ne2]
  · simp only [hvV, ↓reduceIte]
    have hv_ne1 : v ≠ (diffPositions α β)[j] := by
      intro h
      have hpV : (diffPositions α β)[j] ∈ V := by
        have : (diffPositions α β)[j] ∈ V ∩ pfaffPset α β := by rw [hVP]; simp
        exact (Finset.mem_inter.mp this).1
      exact hvV (h ▸ hpV)
    have hv_ne2 : v ≠ (diffPositions α β)[j'] := by
      intro h
      have hqV : (diffPositions α β)[j'] ∈ V := by
        have : (diffPositions α β)[j'] ∈ V ∩ pfaffPset α β := by rw [hVP]; simp
        exact (Finset.mem_inter.mp this).1
      exact hvV (h ▸ hqV)
    simp only [pfaffS₁, mem_filter, mem_univ, true_and]
    rw [flipBit_ne _ hv_ne1, flipBit_ne _ hv_ne2]

private theorem pfaffS2_swap_iff {n : ℕ} (α β : Fin n → Bool)
    {V : Finset (Fin n)} {j j' : Fin (diffPositions α β).length}
    (hne : j' ≠ j)
    (hVP : V ∩ pfaffPset α β = {(diffPositions α β)[j], (diffPositions α β)[j']})
    (v : Fin n) :
    v ∈ pfaffS₂ α β j' ↔ (if v ∈ V then v ∈ pfaffS₁ α β j else v ∈ pfaffS₂ α β j) := by
  have hsymm_diff := pfaff_symm_diff α β
  have hPset_iff := pfaff_mem_Pset_iff α β
  by_cases hvV : v ∈ V
  · simp only [hvV, ↓reduceIte]
    by_cases hvP : v ∈ pfaffPset α β
    · have hv_mem : v = (diffPositions α β)[j] ∨ v = (diffPositions α β)[j'] := by
        have : v ∈ ({(diffPositions α β)[j], (diffPositions α β)[j']} : Finset (Fin n)) := by
          rw [← hVP]; exact Finset.mem_inter.mpr ⟨hvV, hvP⟩
        simpa using this
      have hne_p : (diffPositions α β)[j] ≠ (diffPositions α β)[j'] :=
        fun h => hne (diffPositions_getElem_inj α β h).symm
      rcases hv_mem with rfl | rfl
      · simp only [pfaffS₁, pfaffS₂, mem_filter, mem_univ, true_and]
        rw [flipBit_ne β hne_p, flipBit_self]
        have hd : α (diffPositions α β)[j] ≠ β (diffPositions α β)[j] :=
          (mem_diffPositions_iff α β _).mp (List.getElem_mem _)
        cases hα : α (diffPositions α β)[j] <;>
          cases hβ : β (diffPositions α β)[j] <;>
          first | rfl | exact absurd (hα.trans hβ.symm) hd
      · simp only [pfaffS₁, pfaffS₂, mem_filter, mem_univ, true_and]
        rw [flipBit_self, flipBit_ne α hne_p.symm]
        have hd : α (diffPositions α β)[j'] ≠ β (diffPositions α β)[j'] :=
          (mem_diffPositions_iff α β _).mp (List.getElem_mem _)
        cases hα : α (diffPositions α β)[j'] <;>
          cases hβ : β (diffPositions α β)[j'] <;>
          first | rfl | exact absurd (hα.trans hβ.symm) hd
    · have h12 : v ∈ pfaffS₁ α β j ↔ v ∈ pfaffS₂ α β j := by
        have := (hsymm_diff j v).not.mpr hvP
        tauto
      have hv_ne1 : v ≠ (diffPositions α β)[j] :=
        fun h => hvP (h ▸ (hPset_iff _).mpr (List.getElem_mem _))
      have hv_ne2 : v ≠ (diffPositions α β)[j'] :=
        fun h => hvP (h ▸ (hPset_iff _).mpr (List.getElem_mem _))
      rw [h12]
      simp only [pfaffS₂, mem_filter, mem_univ, true_and]
      rw [flipBit_ne _ hv_ne1, flipBit_ne _ hv_ne2]
  · simp only [hvV, ↓reduceIte]
    have hv_ne1 : v ≠ (diffPositions α β)[j] := by
      intro h
      have hpV : (diffPositions α β)[j] ∈ V := by
        have : (diffPositions α β)[j] ∈ V ∩ pfaffPset α β := by rw [hVP]; simp
        exact (Finset.mem_inter.mp this).1
      exact hvV (h ▸ hpV)
    have hv_ne2 : v ≠ (diffPositions α β)[j'] := by
      intro h
      have hqV : (diffPositions α β)[j'] ∈ V := by
        have : (diffPositions α β)[j'] ∈ V ∩ pfaffPset α β := by rw [hVP]; simp
        exact (Finset.mem_inter.mp this).1
      exact hvV (h ▸ hqV)
    simp only [pfaffS₂, mem_filter, mem_univ, true_and]
    rw [flipBit_ne _ hv_ne1, flipBit_ne _ hv_ne2]

/-- The alternating-path swap involution on `PfaffTriple α β`. -/
private noncomputable def pfaffSwap {n : ℕ} (α β : Fin n → Bool) (t : PfaffTriple α β) :
    PfaffTriple α β :=
  let res := pfaffStep α β t
  let V := res.1.1
  let j' := res.1.2
  have hspec := res.2
  let m₁ := t.2.1
  let m₂ := t.2.2
  have hm1V : ∀ v ∈ V, m₁ v ∈ V := hspec.2.1
  have hm2V : ∀ v ∈ V, m₂ v ∈ V := hspec.2.2.1
  have hS1_swap : ∀ v : Fin n,
      v ∈ pfaffS₁ α β j' ↔ (if v ∈ V then v ∈ pfaffS₂ α β t.1 else v ∈ pfaffS₁ α β t.1) :=
    pfaffS1_swap_iff α β hspec.1 hspec.2.2.2.1
  have hS2_swap : ∀ v : Fin n,
      v ∈ pfaffS₂ α β j' ↔ (if v ∈ V then v ∈ pfaffS₁ α β t.1 else v ∈ pfaffS₂ α β t.1) :=
    pfaffS2_swap_iff α β hspec.1 hspec.2.2.2.1
  have hm1_out : ∀ v ∉ V, m₁ v ∉ V := fun v hv hm => hv (by rw [← m₁.invol v]; exact hm1V _ hm)
  have hm2_out : ∀ v ∉ V, m₂ v ∉ V := fun v hv hm => hv (by rw [← m₂.invol v]; exact hm2V _ hm)
  let m₁' : PerfectMatching (pfaffS₁ α β j') :=
    { toFun := fun v => if v ∈ V then m₂ v else m₁ v
      invol := fun v => by
        by_cases hv : v ∈ V
        · simp [hv, hm2V v hv, m₂.invol]
        · simp [hv, hm1_out v hv, m₁.invol]
      mem_of_mem := fun v hv => by
        rw [hS1_swap] at hv ⊢
        by_cases hvV : v ∈ V
        · simp only [hvV, ↓reduceIte] at hv ⊢
          simp [hm2V v hvV, m₂.mem_of_mem v hv]
        · simp only [hvV, ↓reduceIte] at hv ⊢
          simp [hm1_out v hvV, m₁.mem_of_mem v hv]
      ne_of_mem := fun v hv => by
        rw [hS1_swap] at hv
        by_cases hvV : v ∈ V
        · simp only [hvV, ↓reduceIte] at hv ⊢; exact m₂.ne_of_mem v hv
        · simp only [hvV, ↓reduceIte] at hv ⊢; exact m₁.ne_of_mem v hv
      eq_of_not_mem := fun v hv => by
        rw [hS1_swap] at hv
        by_cases hvV : v ∈ V
        · simp only [hvV, ↓reduceIte] at hv ⊢; exact m₂.eq_of_not_mem v hv
        · simp only [hvV, ↓reduceIte] at hv ⊢; exact m₁.eq_of_not_mem v hv }
  let m₂' : PerfectMatching (pfaffS₂ α β j') :=
    { toFun := fun v => if v ∈ V then m₁ v else m₂ v
      invol := fun v => by
        by_cases hv : v ∈ V
        · simp [hv, hm1V v hv, m₁.invol]
        · simp [hv, hm2_out v hv, m₂.invol]
      mem_of_mem := fun v hv => by
        rw [hS2_swap] at hv ⊢
        by_cases hvV : v ∈ V
        · simp only [hvV, ↓reduceIte] at hv ⊢
          simp [hm1V v hvV, m₁.mem_of_mem v hv]
        · simp only [hvV, ↓reduceIte] at hv ⊢
          simp [hm2_out v hvV, m₂.mem_of_mem v hv]
      ne_of_mem := fun v hv => by
        rw [hS2_swap] at hv
        by_cases hvV : v ∈ V
        · simp only [hvV, ↓reduceIte] at hv ⊢; exact m₁.ne_of_mem v hv
        · simp only [hvV, ↓reduceIte] at hv ⊢; exact m₂.ne_of_mem v hv
      eq_of_not_mem := fun v hv => by
        rw [hS2_swap] at hv
        by_cases hvV : v ∈ V
        · simp only [hvV, ↓reduceIte] at hv ⊢; exact m₁.eq_of_not_mem v hv
        · simp only [hvV, ↓reduceIte] at hv ⊢; exact m₂.eq_of_not_mem v hv }
  ⟨j', m₁', m₂'⟩

private theorem pfaffSwap_ne {n : ℕ} (α β : Fin n → Bool) (t : PfaffTriple α β) :
    pfaffSwap α β t ≠ t := by
  intro h
  have h1 := congrArg Sigma.fst h
  exact (pfaffStep α β t).2.1 h1

private theorem pfaffSwap_invol {n : ℕ} (α β : Fin n → Bool) (t : PfaffTriple α β) :
    pfaffSwap α β (pfaffSwap α β t) = t := by
  classical
  let P := diffPositions α β
  let Pset := pfaffPset α β
  let S₁ := pfaffS₁ α β
  let S₂ := pfaffS₂ α β
  have hsymm_diff := pfaff_symm_diff α β
  have hPset_iff := pfaff_mem_Pset_iff α β
  let φ := pfaffSwap α β
  let res := pfaffStep α β t
  let V := res.1.1
  let j' := res.1.2
  let t' := φ t
  let res' := pfaffStep α β t'
  let V' := res'.1.1
  let j'' := res'.1.2
  let T := altStep t.2.1.toFun t.2.2.toFun t.2.1.invol t.2.2.invol
  let T' := altStep t'.2.1.toFun t'.2.2.toFun t'.2.1.invol t'.2.2.invol
  let x₀ : Fin n × Bool := (P[t.1], decide (P[t.1] ∈ S₂ t.1))
  let x₀' : Fin n × Bool := (P[j'], decide (P[j'] ∈ S₂ j'))
  let C := orbitSet T x₀
  let C' := orbitSet T' x₀'
  have hV_eq : V = C.image Prod.fst := res.2.2.2.2.2
  have hV'_eq : V' = C'.image Prod.fst := res'.2.2.2.2.2
  -- `T'` agrees with `T⁻¹` on every element of `C`.
  have hT'_eq : ∀ x ∈ C, T' x = T⁻¹ x := by
    rintro ⟨v, b⟩ hvb
    have hvV : v ∈ V := by rw [hV_eq]; exact Finset.mem_image.mpr ⟨(v, b), hvb, rfl⟩
    cases b <;> simp [T', T, altStep, t', φ, pfaffSwap, hvV, V, res]
  -- `x₀' ∈ C` because `P[j'] ∈ V` and `C` contains both lifts of every vertex in `V`.
  have hx₀'_in_C : x₀' ∈ C := by
    have hqV : P[j'] ∈ V := by
      have : P[j'] ∈ V ∩ Pset := by rw [res.2.2.2.2.1]; simp [P, j']
      exact (Finset.mem_inter.mp this).1
    rw [hV_eq] at hqV
    rcases Finset.mem_image.mp hqV with ⟨⟨v, b⟩, hvbC, hvq⟩
    dsimp only at hvq
    subst hvq
    by_cases hb : b = decide (P[j'] ∈ S₂ j')
    · subst hb; exact hvbC
    · have hnot : decide (P[j'] ∈ S₂ j') = !b := by
        revert hb; cases b <;> cases decide (P[j'] ∈ S₂ j') <;> simp
      have hCflip : flipColor (P[j'], b) ∈ C := by
        rcases Finset.mem_image.mp hvbC with ⟨k, hk, hkeq⟩
        rw [← hkeq]
        have hpP : P[t.1] ∈ Pset := (hPset_iff _).mpr (List.getElem_mem _)
        have hfix0 : T⁻¹ x₀ = flipColor x₀ := by
          change (if !decide (P[t.1] ∈ S₂ t.1) then t.2.2 P[t.1] else t.2.1 P[t.1],
            !decide (P[t.1] ∈ S₂ t.1)) = (P[t.1], !decide (P[t.1] ∈ S₂ t.1))
          refine Prod.ext ?_ rfl
          by_cases h2 : P[t.1] ∈ S₂ t.1
          · have h1 : P[t.1] ∉ S₁ t.1 := (hsymm_diff t.1 _).mpr hpP |>.not.mpr (not_not.mpr h2)
            rw [decide_eq_true_iff.mpr h2]
            exact t.2.1.eq_of_not_mem _ h1
          · rw [decide_eq_false_iff_not.mpr h2]
            exact t.2.2.eq_of_not_mem _ h2
        rw [flipColor_pow t.2.1.toFun t.2.2.toFun t.2.1.invol t.2.2.invol x₀ hfix0 k
          (Finset.mem_range.mp hk)]
        exact Finset.mem_image.mpr
          ⟨orbitPeriod T x₀ - 1 - k,
            Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega), rfl⟩
      have hx₀'_eq_flip : x₀' = flipColor (P[j'], b) := Prod.ext rfl hnot
      rw [hx₀'_eq_flip]
      exact hCflip
  -- By induction on `r`, `(T' ^ r) x₀' = (T⁻¹ ^ r) x₀' ∈ C` for all `r : ℕ`.
  have hT'_pow : ∀ r : ℕ, (T' ^ r) x₀' = (T⁻¹ ^ r) x₀' ∧ (T' ^ r) x₀' ∈ C := by
    intro r
    induction r with
    | zero => exact ⟨rfl, hx₀'_in_C⟩
    | succ r ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hT'_eq _ ih.2, ih.1]
      have hmem : T⁻¹ ((T⁻¹ ^ r) x₀') ∈ C :=
        mem_orbitSet_symm_apply T x₀ (ih.1 ▸ ih.2)
      exact ⟨by rw [pow_succ', Equiv.Perm.mul_apply], hmem⟩
  -- Hence `C' ⊆ C` and `orbitPeriod T' x₀' = orbitPeriod T x₀`, so `C' = C` and `V' = V`.
  have hC'_sub : C' ⊆ C := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
    exact (hT'_pow r).2
  have hC_sub : C ⊆ C' := by
    -- Since `x₀' ∈ C`, `x₀' = (T ^ k₀) x₀` for some `k₀ < M`, and every `(T ^ k) x₀` is
    -- `(T⁻¹ ^ r) x₀'` for `r = (k₀ + M - k) % M`.
    rcases Finset.mem_image.mp hx₀'_in_C with ⟨k₀, hk₀, hx₀'_eq⟩
    let M := orbitPeriod T x₀
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    have hkM : k < M := Finset.mem_range.mp hk
    have hk₀M : k₀ < M := Finset.mem_range.mp hk₀
    let r : ℕ := (k₀ + M - k) % M
    have hr_eq : (T ^ k) x₀ = (T' ^ r) x₀' := by
      rw [(hT'_pow r).1, ← hx₀'_eq]
      apply (T ^ r).injective
      conv_rhs =>
        rw [← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel, Equiv.Perm.coe_one, id_eq]
      rw [← Equiv.Perm.mul_apply, ← pow_add, orbitPeriod_pow_mod]
      have hmod : (r + k) % M = k₀ := by
        dsimp only [r]
        rw [Nat.mod_add_mod]
        have h1 : k₀ + M - k + k = k₀ + M := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk₀M]
      rw [hmod]
    rw [hr_eq, orbitPeriod_pow_mod]
    exact Finset.mem_image.mpr
      ⟨r % orbitPeriod T' x₀',
        Finset.mem_range.mpr (Nat.mod_lt _ (orbitPeriod_pos T' x₀')), rfl⟩
  have hV'_eq_V : V' = V := by
    rw [hV'_eq, hV_eq, Finset.Subset.antisymm hC'_sub hC_sub]
  have hj''_eq : j'' = t.1 := by
    have h1 : ({P[j'], P[j'']} : Finset (Fin n)) = {P[t.1], P[j']} := by
      change ({(diffPositions α β)[t'.1], (diffPositions α β)[res'.1.2]} : Finset (Fin n)) =
        {(diffPositions α β)[t.1], (diffPositions α β)[res.1.2]}
      rw [← res'.2.2.2.2.1]
      change V' ∩ pfaffPset α β = _
      rw [hV'_eq_V]
      exact res.2.2.2.2.1
    have hmem : P[j''] ∈ ({P[t.1], P[j']} : Finset (Fin n)) := by
      rw [← h1]; simp
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with h | h
    · exact diffPositions_getElem_inj α β h
    · exact (res'.2.1 (diffPositions_getElem_inj α β h)).elim
  have hfst : (φ t').1 = t.1 := hj''_eq
  refine Sigma.ext hfst ?_
  have hpair : ∀ (j₁ j₂ : Fin P.length) (_hj : j₁ = j₂)
      (p₁ : PerfectMatching (S₁ j₁) × PerfectMatching (S₂ j₁))
      (p₂ : PerfectMatching (S₁ j₂) × PerfectMatching (S₂ j₂)),
      (∀ v, p₁.1 v = p₂.1 v) → (∀ v, p₁.2 v = p₂.2 v) →
      HEq p₁ p₂ := by
    rintro j₁ _ rfl p₁ p₂ h1 h2
    exact heq_of_eq (Prod.ext (PerfectMatching.ext (funext h1)) (PerfectMatching.ext (funext h2)))
  exact hpair (φ t').1 t.1 hfst (φ t').2 t.2
    (fun v => by
      change (if v ∈ V' then t'.2.2 v else t'.2.1 v) = t.2.1 v
      rw [hV'_eq_V]
      change (if v ∈ V then (if v ∈ V then t.2.1 v else t.2.2 v) else
        (if v ∈ V then t.2.2 v else t.2.1 v)) = t.2.1 v
      by_cases hv : v ∈ V <;> simp [hv])
    (fun v => by
      change (if v ∈ V' then t'.2.1 v else t'.2.2 v) = t.2.2 v
      rw [hV'_eq_V]
      change (if v ∈ V then (if v ∈ V then t.2.2 v else t.2.1 v) else
        (if v ∈ V then t.2.1 v else t.2.2 v)) = t.2.2 v
      by_cases hv : v ∈ V <;> simp [hv])

private theorem sum_inter_symm_diff_z2 {n : ℕ} (α β : Fin n → Bool)
    (j : Fin (diffPositions α β).length) (U : Finset (Fin n)) (g : Fin n → ZMod 2) :
    (∑ v ∈ U ∩ pfaffS₁ α β j, g v) + (∑ v ∈ U ∩ pfaffS₂ α β j, g v) =
      ∑ v ∈ U ∩ pfaffPset α β, g v := by
  have h1 : U ∩ pfaffS₁ α β j = U.filter (· ∈ pfaffS₁ α β j) := by ext v; simp
  have h2 : U ∩ pfaffS₂ α β j = U.filter (· ∈ pfaffS₂ α β j) := by ext v; simp
  have h3 : U ∩ pfaffPset α β = U.filter (· ∈ pfaffPset α β) := by ext v; simp
  rw [h1, h2, h3, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hiff := pfaff_symm_diff α β j v
  by_cases h1v : v ∈ pfaffS₁ α β j <;> by_cases h2v : v ∈ pfaffS₂ α β j
  · have hpv : v ∉ pfaffPset α β := fun hp => (hiff.mpr hp |>.mp h1v) h2v
    simp [h1v, h2v, hpv, zmod2_add_self]
  · have hpv : v ∈ pfaffPset α β := hiff.mp ⟨fun _ => h2v, fun _ => h1v⟩
    simp [h1v, h2v, hpv]
  · have hpv : v ∈ pfaffPset α β := hiff.mp ⟨fun h => (h1v h).elim, fun h => (h h2v).elim⟩
    simp [h1v, h2v, hpv]
  · have hpv : v ∉ pfaffPset α β := fun hp => h1v (hiff.mpr hp |>.mpr h2v)
    simp [h1v, h2v, hpv]

private theorem pfaff_count_between_z2 {n : ℕ} (α β : Fin n → Bool)
    {j j' : Fin (diffPositions α β).length} (hne : j' ≠ j) :
    ∑ w ∈ pfaffPset α β, betweenZ2 (diffPositions α β)[j] (diffPositions α β)[j'] w =
      ((j' : ℕ) : ZMod 2) + ((j : ℕ) : ZMod 2) + 1 := by
  let P := diffPositions α β
  have hPset_iff := pfaff_mem_Pset_iff α β
  have hsumP : ∑ w ∈ pfaffPset α β, betweenZ2 P[j] P[j'] w =
      ∑ k : Fin P.length, betweenZ2 P[j] P[j'] P[k] := by
    refine (Finset.sum_bij (fun k _ => P[k]) ?_ ?_ ?_ ?_).symm
    · intro k _; exact (hPset_iff _).mpr (List.getElem_mem _)
    · intro k₁ _ k₂ _ hk; exact diffPositions_getElem_inj α β hk
    · intro w hw
      rcases List.getElem_of_mem ((hPset_iff w).mp hw) with ⟨idx, hidx, hval⟩
      exact ⟨⟨idx, hidx⟩, Finset.mem_univ _, hval⟩
    · intro _ _; rfl
  rw [hsumP]
  have hbet_idx : ∀ k : Fin P.length,
      betweenZ2 P[j] P[j'] P[k] =
        if (j < k ∧ k < j') ∨ (j' < k ∧ k < j) then (1 : ZMod 2) else 0 := by
    intro k
    unfold betweenZ2
    congr 1
    exact propext (by simp only [P, diffPositions_lt_iff])
  simp_rw [hbet_idx]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hcard :
        (Finset.univ.filter fun k : Fin P.length =>
          (j < k ∧ k < j') ∨ (j' < k ∧ k < j)).card = (j : ℕ) - (j' : ℕ) - 1 := by
      have hbij :
          (Finset.univ.filter fun k : Fin P.length =>
            (j < k ∧ k < j') ∨ (j' < k ∧ k < j)).card =
          (Finset.Ioo (j' : ℕ) (j : ℕ)).card := by
        refine Finset.card_bij (fun k _ => (k : ℕ)) ?_ ?_ ?_
        · intro k hk
          have hcond := (Finset.mem_filter.mp hk).2
          have h1 : ¬ (j < k ∧ k < j') := fun h => lt_asymm hlt (lt_trans h.1 h.2)
          rcases hcond with h | h
          · exact (h1 h).elim
          · exact Finset.mem_Ioo.mpr ⟨h.1, h.2⟩
        · intro k₁ _ k₂ _ h; exact Fin.ext h
        · intro m hm
          rcases Finset.mem_Ioo.mp hm with ⟨hm1, hm2⟩
          refine ⟨⟨m, lt_trans hm2 j.isLt⟩, ?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hm1, hm2⟩⟩
      rw [hbij, Nat.card_Ioo]
    rw [hcard]
    have hnat : ((j : ℕ) - (j' : ℕ) - 1) + (j' : ℕ) + 1 = (j : ℕ) := by
      have : (j' : ℕ) < (j : ℕ) := hlt
      omega
    have hz := congrArg (fun m : ℕ => (m : ZMod 2)) hnat
    simp only [Nat.cast_add, Nat.cast_one] at hz
    have hj2 : ((j' : ℕ) : ZMod 2) + ((j' : ℕ) : ZMod 2) = 0 := zmod2_add_self _
    have h12 : (1 : ZMod 2) + 1 = 0 := zmod2_add_self _
    linear_combination hz - hj2 - h12
  · have hcard :
        (Finset.univ.filter fun k : Fin P.length =>
          (j < k ∧ k < j') ∨ (j' < k ∧ k < j)).card = (j' : ℕ) - (j : ℕ) - 1 := by
      have hbij :
          (Finset.univ.filter fun k : Fin P.length =>
            (j < k ∧ k < j') ∨ (j' < k ∧ k < j)).card =
          (Finset.Ioo (j : ℕ) (j' : ℕ)).card := by
        refine Finset.card_bij (fun k _ => (k : ℕ)) ?_ ?_ ?_
        · intro k hk
          have hcond := (Finset.mem_filter.mp hk).2
          have h1 : ¬ (j' < k ∧ k < j) := fun h => lt_asymm hgt (lt_trans h.1 h.2)
          rcases hcond with h | h
          · exact Finset.mem_Ioo.mpr ⟨h.1, h.2⟩
          · exact (h1 h).elim
        · intro k₁ _ k₂ _ h; exact Fin.ext h
        · intro m hm
          rcases Finset.mem_Ioo.mp hm with ⟨hm1, hm2⟩
          refine ⟨⟨m, lt_trans hm2 j'.isLt⟩, ?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hm1, hm2⟩⟩
      rw [hbij, Nat.card_Ioo]
    rw [hcard]
    have hnat : ((j' : ℕ) - (j : ℕ) - 1) + (j : ℕ) + 1 = (j' : ℕ) := by
      have : (j : ℕ) < (j' : ℕ) := hgt
      omega
    have hz := congrArg (fun m : ℕ => (m : ZMod 2)) hnat
    simp only [Nat.cast_add, Nat.cast_one] at hz
    have ht2 : ((j : ℕ) : ZMod 2) + ((j : ℕ) : ZMod 2) = 0 := zmod2_add_self _
    have h12 : (1 : ZMod 2) + 1 = 0 := zmod2_add_self _
    linear_combination hz - ht2 - h12

private theorem pfaffSwap_weight {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (α β : Fin n → Bool) (t : PfaffTriple α β) :
    (pfaffSwap α β t).2.1.weight A * (pfaffSwap α β t).2.2.weight A =
      t.2.1.weight A * t.2.2.weight A := by
  let V := (pfaffStep α β t).1.1
  let m₁ := t.2.1
  let m₂ := t.2.2
  let m₁' := (pfaffSwap α β t).2.1
  let m₂' := (pfaffSwap α β t).2.2
  have hm1'_val : ∀ v, m₁' v = if v ∈ V then m₂ v else m₁ v := fun _ => rfl
  have hm2'_val : ∀ v, m₂' v = if v ∈ V then m₁ v else m₂ v := fun _ => rfl
  have hm1'_in : m₁'.edges.filter (· ∈ V) = m₂.edges.filter (· ∈ V) := by
    ext a; simp only [PerfectMatching.edges, mem_filter, mem_univ, true_and]
    constructor <;> rintro ⟨hlt, haV⟩ <;> exact ⟨by simpa [hm1'_val, haV] using hlt, haV⟩
  have hm1'_out : m₁'.edges.filter (· ∉ V) = m₁.edges.filter (· ∉ V) := by
    ext a; simp only [PerfectMatching.edges, mem_filter, mem_univ, true_and]
    constructor <;> rintro ⟨hlt, haV⟩ <;> exact ⟨by simpa [hm1'_val, haV] using hlt, haV⟩
  have hm2'_in : m₂'.edges.filter (· ∈ V) = m₁.edges.filter (· ∈ V) := by
    ext a; simp only [PerfectMatching.edges, mem_filter, mem_univ, true_and]
    constructor <;> rintro ⟨hlt, haV⟩ <;> exact ⟨by simpa [hm2'_val, haV] using hlt, haV⟩
  have hm2'_out : m₂'.edges.filter (· ∉ V) = m₂.edges.filter (· ∉ V) := by
    ext a; simp only [PerfectMatching.edges, mem_filter, mem_univ, true_and]
    constructor <;> rintro ⟨hlt, haV⟩ <;> exact ⟨by simpa [hm2'_val, haV] using hlt, haV⟩
  have hsplit : ∀ (S : Finset (Fin n)) (m : PerfectMatching S),
      m.weight A = (∏ a ∈ m.edges.filter (· ∈ V), A a (m a)) *
        (∏ a ∈ m.edges.filter (· ∉ V), A a (m a)) := fun S m =>
    (Finset.prod_filter_mul_prod_filter_not m.edges (· ∈ V) (fun a => A a (m a))).symm
  rw [hsplit _ m₁', hsplit _ m₂', hsplit _ m₁, hsplit _ m₂]
  have h1 : ∏ a ∈ m₁'.edges.filter (· ∈ V), A a (m₁' a) =
      ∏ a ∈ m₂.edges.filter (· ∈ V), A a (m₂ a) := by
    rw [hm1'_in]
    refine Finset.prod_congr rfl fun a ha => ?_
    have haV : a ∈ V := (Finset.mem_filter.mp ha).2
    simp [hm1'_val, haV]
  have h2 : ∏ a ∈ m₁'.edges.filter (· ∉ V), A a (m₁' a) =
      ∏ a ∈ m₁.edges.filter (· ∉ V), A a (m₁ a) := by
    rw [hm1'_out]
    refine Finset.prod_congr rfl fun a ha => ?_
    have haV : a ∉ V := (Finset.mem_filter.mp ha).2
    simp [hm1'_val, haV]
  have h3 : ∏ a ∈ m₂'.edges.filter (· ∈ V), A a (m₂' a) =
      ∏ a ∈ m₁.edges.filter (· ∈ V), A a (m₁ a) := by
    rw [hm2'_in]
    refine Finset.prod_congr rfl fun a ha => ?_
    have haV : a ∈ V := (Finset.mem_filter.mp ha).2
    simp [hm2'_val, haV]
  have h4 : ∏ a ∈ m₂'.edges.filter (· ∉ V), A a (m₂' a) =
      ∏ a ∈ m₂.edges.filter (· ∉ V), A a (m₂ a) := by
    rw [hm2'_out]
    refine Finset.prod_congr rfl fun a ha => ?_
    have haV : a ∉ V := (Finset.mem_filter.mp ha).2
    simp [hm2'_val, haV]
  rw [h1, h2, h3, h4]
  ring

private def pfaffTerm {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (α β : Fin n → Bool) (t : PfaffTriple α β) : K :=
  (-1 : K) ^ ((t.1 : ℕ) + t.2.1.crossingCount + t.2.2.crossingCount) *
    (t.2.1.weight A * t.2.2.weight A)

private theorem pfaffSwap_neg {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (α β : Fin n → Bool) (t : PfaffTriple α β) :
    pfaffTerm A α β (pfaffSwap α β t) = -pfaffTerm A α β t := by
  classical
  let P := diffPositions α β
  let Pset := pfaffPset α β
  let S₁ := pfaffS₁ α β
  let S₂ := pfaffS₂ α β
  have hsymm_diff := pfaff_symm_diff α β
  have hPset_iff := pfaff_mem_Pset_iff α β
  let φ := pfaffSwap α β
  let res := pfaffStep α β t
  let V := res.1.1
  let j' := res.1.2
  let m₁ := t.2.1
  let m₂ := t.2.2
  let m₁' := (φ t).2.1
  let m₂' := (φ t).2.2
  have hm1V : ∀ v ∈ V, m₁ v ∈ V := res.2.2.1
  have hm2V : ∀ v ∈ V, m₂ v ∈ V := res.2.2.2.1
  have hVP : V ∩ Pset = {P[t.1], P[j']} := res.2.2.2.2.1
  have hm1'_val : ∀ v, m₁' v = if v ∈ V then m₂ v else m₁ v := fun _ => rfl
  have hm2'_val : ∀ v, m₂' v = if v ∈ V then m₁ v else m₂ v := fun _ => rfl
  have hm1'V : ∀ v ∈ V, m₁' v ∈ V := fun v hv => by
    rw [hm1'_val]; simp [hv, hm2V v hv]
  have hm2'V : ∀ v ∈ V, m₂' v ∈ V := fun v hv => by
    rw [hm2'_val]; simp [hv, hm1V v hv]
  -- 1. Weight preservation via `pfaffSwap_weight`.
  have hweight : m₁'.weight A * m₂'.weight A = m₁.weight A * m₂.weight A :=
    pfaffSwap_weight A α β t
  -- 2. Sign parity flip in `ZMod 2`:
  --    `j' + cross(m₁') + cross(m₂') + (j + cross(m₁) + cross(m₂)) = 1` in `ZMod 2`.
  have hpar_z2 :
      (((j' : ℕ) + m₁'.crossingCount + m₂'.crossingCount : ℕ) : ZMod 2) +
        (((t.1 : ℕ) + m₁.crossingCount + m₂.crossingCount : ℕ) : ZMod 2) = 1 := by
    have hm1'_in : m₁'.edges.filter (· ∈ V) = m₂.edges.filter (· ∈ V) := by
      ext a; simp only [PerfectMatching.edges, mem_filter, mem_univ, true_and]
      constructor <;> rintro ⟨hlt, haV⟩ <;> exact ⟨by simpa [hm1'_val, haV] using hlt, haV⟩
    have hm1'_out : m₁'.edges.filter (· ∉ V) = m₁.edges.filter (· ∉ V) := by
      ext a; simp only [PerfectMatching.edges, mem_filter, mem_univ, true_and]
      constructor <;> rintro ⟨hlt, haV⟩ <;> exact ⟨by simpa [hm1'_val, haV] using hlt, haV⟩
    have hm2'_in : m₂'.edges.filter (· ∈ V) = m₁.edges.filter (· ∈ V) := by
      ext a; simp only [PerfectMatching.edges, mem_filter, mem_univ, true_and]
      constructor <;> rintro ⟨hlt, haV⟩ <;> exact ⟨by simpa [hm2'_val, haV] using hlt, haV⟩
    have hm2'_out : m₂'.edges.filter (· ∉ V) = m₂.edges.filter (· ∉ V) := by
      ext a; simp only [PerfectMatching.edges, mem_filter, mem_univ, true_and]
      constructor <;> rintro ⟨hlt, haV⟩ <;> exact ⟨by simpa [hm2'_val, haV] using hlt, haV⟩
    -- Inner-inner and outer-outer crossings cancel between `(m₁', m₂')` and `(m₁, m₂)`.
    have hin1 :
        (Finset.univ.filter fun p : Fin n × Fin n =>
          p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 < p.2 ∧ p.2 < m₁' p.1 ∧ m₁' p.1 < m₁' p.2) =
        (Finset.univ.filter fun p : Fin n × Fin n =>
          p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 < p.2 ∧ p.2 < m₂ p.1 ∧ m₂ p.1 < m₂ p.2) := by
      ext ⟨a, c⟩
      simp only [mem_filter, mem_univ, true_and]
      constructor <;> rintro ⟨ha, hc, h1, h2, h3⟩ <;>
        exact ⟨ha, hc, h1, by simpa [hm1'_val, ha, hc] using h2,
          by simpa [hm1'_val, ha, hc] using h3⟩
    have hin2 :
        (Finset.univ.filter fun p : Fin n × Fin n =>
          p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 < p.2 ∧ p.2 < m₂' p.1 ∧ m₂' p.1 < m₂' p.2) =
        (Finset.univ.filter fun p : Fin n × Fin n =>
          p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 < p.2 ∧ p.2 < m₁ p.1 ∧ m₁ p.1 < m₁ p.2) := by
      ext ⟨a, c⟩
      simp only [mem_filter, mem_univ, true_and]
      constructor <;> rintro ⟨ha, hc, h1, h2, h3⟩ <;>
        exact ⟨ha, hc, h1, by simpa [hm2'_val, ha, hc] using h2,
          by simpa [hm2'_val, ha, hc] using h3⟩
    have hout1 :
        (Finset.univ.filter fun p : Fin n × Fin n =>
          p.1 ∉ V ∧ p.2 ∉ V ∧ p.1 < p.2 ∧ p.2 < m₁' p.1 ∧ m₁' p.1 < m₁' p.2) =
        (Finset.univ.filter fun p : Fin n × Fin n =>
          p.1 ∉ V ∧ p.2 ∉ V ∧ p.1 < p.2 ∧ p.2 < m₁ p.1 ∧ m₁ p.1 < m₁ p.2) := by
      ext ⟨a, c⟩
      simp only [mem_filter, mem_univ, true_and]
      constructor <;> rintro ⟨ha, hc, h1, h2, h3⟩ <;>
        exact ⟨ha, hc, h1, by simpa [hm1'_val, ha, hc] using h2,
          by simpa [hm1'_val, ha, hc] using h3⟩
    have hout2 :
        (Finset.univ.filter fun p : Fin n × Fin n =>
          p.1 ∉ V ∧ p.2 ∉ V ∧ p.1 < p.2 ∧ p.2 < m₂' p.1 ∧ m₂' p.1 < m₂' p.2) =
        (Finset.univ.filter fun p : Fin n × Fin n =>
          p.1 ∉ V ∧ p.2 ∉ V ∧ p.1 < p.2 ∧ p.2 < m₂ p.1 ∧ m₂ p.1 < m₂ p.2) := by
      ext ⟨a, c⟩
      simp only [mem_filter, mem_univ, true_and]
      constructor <;> rintro ⟨ha, hc, h1, h2, h3⟩ <;>
        exact ⟨ha, hc, h1, by simpa [hm2'_val, ha, hc] using h2,
          by simpa [hm2'_val, ha, hc] using h3⟩
    have hcross1' :
        ∑ a ∈ m₁'.edges.filter (· ∈ V), ∑ c ∈ m₁'.edges.filter (· ∉ V),
          edgesCrossZ2 a (m₁' a) c (m₁' c) =
        ∑ a ∈ m₂.edges.filter (· ∈ V), ∑ c ∈ m₁.edges.filter (· ∉ V),
          edgesCrossZ2 a (m₂ a) c (m₁ c) := by
      rw [hm1'_in, hm1'_out]
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun c hc => ?_
      have haV : a ∈ V := (Finset.mem_filter.mp ha).2
      have hcV : c ∉ V := (Finset.mem_filter.mp hc).2
      simp [hm1'_val, haV, hcV]
    have hcross2' :
        ∑ a ∈ m₂'.edges.filter (· ∈ V), ∑ c ∈ m₂'.edges.filter (· ∉ V),
          edgesCrossZ2 a (m₂' a) c (m₂' c) =
        ∑ a ∈ m₁.edges.filter (· ∈ V), ∑ c ∈ m₂.edges.filter (· ∉ V),
          edgesCrossZ2 a (m₁ a) c (m₂ c) := by
      rw [hm2'_in, hm2'_out]
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun c hc => ?_
      have haV : a ∈ V := (Finset.mem_filter.mp ha).2
      have hcV : c ∉ V := (Finset.mem_filter.mp hc).2
      simp [hm2'_val, haV, hcV]
    -- Compute the total crossing difference mod 2.
    have hcross_diff :
        ((m₁'.crossingCount : ZMod 2) + (m₂'.crossingCount : ZMod 2)) +
          ((m₁.crossingCount : ZMod 2) + (m₂.crossingCount : ZMod 2)) =
        ∑ w ∈ Pset, betweenZ2 P[t.1] P[j'] w := by
      rw [crossingCount_cast_zmod2_split m₁' V,
          crossingCount_cast_zmod2_split m₂' V,
          crossingCount_cast_zmod2_split m₁ V,
          crossingCount_cast_zmod2_split m₂ V,
          hin1, hin2, hout1, hout2, hcross1', hcross2']
      -- Cancel the duplicate inner-inner and outer-outer terms in `ZMod 2`.
      have hcancel : ∀ a b c d e₁ e₂ e₃ e₄ : ZMod 2,
          ((b + c + e₁) + (a + d + e₂)) + ((a + c + e₃) + (b + d + e₄)) =
            (e₃ + e₁) + (e₂ + e₄) := by
        intro a b c d e₁ e₂ e₃ e₄
        have ha : a + a = 0 := zmod2_add_self a
        have hb : b + b = 0 := zmod2_add_self b
        have hc : c + c = 0 := zmod2_add_self c
        have hd : d + d = 0 := zmod2_add_self d
        linear_combination ha + hb + hc + hd
      rw [hcancel]
      -- Helper: for any edge `{c, d}` outside `V` (`c < d`, `c ∉ V`, `d ∉ V`), the sum of
      -- crossings with `E_in(m₁)` plus `E_in(m₂)` equals `betweenZ2` at `c` and `d`.
      have hinner_sum : ∀ {c d : Fin n}, c < d → c ∉ V → d ∉ V →
          (∑ a ∈ m₁.edges.filter (· ∈ V), edgesCrossZ2 a (m₁ a) c d) +
          (∑ a ∈ m₂.edges.filter (· ∈ V), edgesCrossZ2 a (m₂ a) c d) =
            betweenZ2 P[t.1] P[j'] c + betweenZ2 P[t.1] P[j'] d := by
        intro c d hcd hcV hdV
        have h1 : ∑ a ∈ m₁.edges.filter (· ∈ V), edgesCrossZ2 a (m₁ a) c d =
            ∑ a ∈ m₁.edges.filter (· ∈ V), (betweenZ2 c d a + betweenZ2 c d (m₁ a)) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rcases Finset.mem_filter.mp ha with ⟨haE, haV⟩
          have halt : a < m₁ a := (Finset.mem_filter.mp haE).2
          have hmaV : m₁ a ∈ V := hm1V a haV
          exact edgesCrossZ2_eq_betweenZ2 halt hcd
            (fun h => hcV (h ▸ haV)) (fun h => hdV (h ▸ haV))
            (fun h => hcV (h ▸ hmaV)) (fun h => hdV (h ▸ hmaV))
        have h2 : ∑ a ∈ m₂.edges.filter (· ∈ V), edgesCrossZ2 a (m₂ a) c d =
            ∑ a ∈ m₂.edges.filter (· ∈ V), (betweenZ2 c d a + betweenZ2 c d (m₂ a)) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rcases Finset.mem_filter.mp ha with ⟨haE, haV⟩
          have halt : a < m₂ a := (Finset.mem_filter.mp haE).2
          have hmaV : m₂ a ∈ V := hm2V a haV
          exact edgesCrossZ2_eq_betweenZ2 halt hcd
            (fun h => hcV (h ▸ haV)) (fun h => hdV (h ▸ haV))
            (fun h => hcV (h ▸ hmaV)) (fun h => hdV (h ▸ hmaV))
        rw [h1, h2, sum_edges_add_endpoint m₁ hm1V, sum_edges_add_endpoint m₂ hm2V,
          sum_inter_symm_diff_z2 α β t.1 V (betweenZ2 c d), hVP]
        have hne_pq : P[t.1] ≠ P[j'] := fun h => res.2.1 (diffPositions_getElem_inj α β h).symm
        rw [Finset.sum_pair hne_pq]
        have hpV : P[t.1] ∈ V := by
          have : P[t.1] ∈ V ∩ Pset := by rw [hVP]; simp
          exact (Finset.mem_inter.mp this).1
        have hqV : P[j'] ∈ V := by
          have : P[j'] ∈ V ∩ Pset := by rw [hVP]; simp
          exact (Finset.mem_inter.mp this).1
        exact betweenZ2_swap hne_pq (ne_of_lt hcd)
          (fun h => hcV (h ▸ hpV)) (fun h => hdV (h ▸ hpV))
          (fun h => hcV (h ▸ hqV)) (fun h => hdV (h ▸ hqV))
      -- Swap sum order so `c` is on the outside, apply `hinner_sum`, then collapse outer endpoints.
      have hm1_out_cl : ∀ v ∈ Vᶜ, m₁ v ∈ Vᶜ := fun v hv =>
        Finset.mem_compl.mpr fun hm =>
          (Finset.mem_compl.mp hv) (by rw [← m₁.invol v]; exact hm1V _ hm)
      have hm2_out_cl : ∀ v ∈ Vᶜ, m₂ v ∈ Vᶜ := fun v hv =>
        Finset.mem_compl.mpr fun hm =>
          (Finset.mem_compl.mp hv) (by rw [← m₂.invol v]; exact hm2V _ hm)
      have hpair1 :
          (∑ a ∈ m₁.edges.filter (· ∈ V), ∑ c ∈ m₁.edges.filter (· ∉ V),
              edgesCrossZ2 a (m₁ a) c (m₁ c)) +
          (∑ a ∈ m₂.edges.filter (· ∈ V), ∑ c ∈ m₁.edges.filter (· ∉ V),
              edgesCrossZ2 a (m₂ a) c (m₁ c)) =
          ∑ c ∈ m₁.edges.filter (· ∈ Vᶜ),
            (betweenZ2 P[t.1] P[j'] c + betweenZ2 P[t.1] P[j'] (m₁ c)) := by
        rw [Finset.sum_comm (s := m₁.edges.filter (· ∈ V)),
          Finset.sum_comm (s := m₂.edges.filter (· ∈ V)),
          ← Finset.sum_add_distrib]
        have hflt : m₁.edges.filter (· ∉ V) = m₁.edges.filter (· ∈ Vᶜ) := by
          ext c; simp
        rw [hflt]
        refine Finset.sum_congr rfl fun c hc => ?_
        rcases Finset.mem_filter.mp hc with ⟨hcE, hcVc⟩
        have hcV : c ∉ V := Finset.mem_compl.mp hcVc
        have hmcV : m₁ c ∉ V := Finset.mem_compl.mp (hm1_out_cl c hcVc)
        exact hinner_sum (Finset.mem_filter.mp hcE).2 hcV hmcV
      have hpair2 :
          (∑ a ∈ m₁.edges.filter (· ∈ V), ∑ c ∈ m₂.edges.filter (· ∉ V),
              edgesCrossZ2 a (m₁ a) c (m₂ c)) +
          (∑ a ∈ m₂.edges.filter (· ∈ V), ∑ c ∈ m₂.edges.filter (· ∉ V),
              edgesCrossZ2 a (m₂ a) c (m₂ c)) =
          ∑ c ∈ m₂.edges.filter (· ∈ Vᶜ),
            (betweenZ2 P[t.1] P[j'] c + betweenZ2 P[t.1] P[j'] (m₂ c)) := by
        rw [Finset.sum_comm (s := m₁.edges.filter (· ∈ V)),
          Finset.sum_comm (s := m₂.edges.filter (· ∈ V)),
          ← Finset.sum_add_distrib]
        have hflt : m₂.edges.filter (· ∉ V) = m₂.edges.filter (· ∈ Vᶜ) := by
          ext c; simp
        rw [hflt]
        refine Finset.sum_congr rfl fun c hc => ?_
        rcases Finset.mem_filter.mp hc with ⟨hcE, hcVc⟩
        have hcV : c ∉ V := Finset.mem_compl.mp hcVc
        have hmcV : m₂ c ∉ V := Finset.mem_compl.mp (hm2_out_cl c hcVc)
        exact hinner_sum (Finset.mem_filter.mp hcE).2 hcV hmcV
      rw [hpair1, hpair2, sum_edges_add_endpoint m₁ hm1_out_cl,
          sum_edges_add_endpoint m₂ hm2_out_cl,
          sum_inter_symm_diff_z2 α β t.1 Vᶜ (betweenZ2 P[t.1] P[j'])]
      -- Since `V ∩ Pset = {P[t.1], P[j']}` and `betweenZ2` vanishes at both endpoints,
      -- restricting `Pset` to `Vᶜ ∩ Pset` does not change the sum.
      refine Finset.sum_subset (Finset.inter_subset_right) fun w hwP hwNot => ?_
      have hwV : w ∈ V := by
        by_contra hnotV
        exact hwNot (Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hnotV, hwP⟩)
      have hmem : w ∈ ({P[t.1], P[j']} : Finset (Fin n)) := by
        rw [← hVP]; exact Finset.mem_inter.mpr ⟨hwV, hwP⟩
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact betweenZ2_left _ _
      · exact betweenZ2_right _ _
    -- Count elements of `Pset` strictly between `P[t.1]` and `P[j']` via `pfaff_count_between_z2`.
    have hcount_between :
        ∑ w ∈ Pset, betweenZ2 P[t.1] P[j'] w =
          ((j' : ℕ) : ZMod 2) + ((t.1 : ℕ) : ZMod 2) + 1 :=
      pfaff_count_between_z2 α β res.2.1
    simp only [Nat.cast_add]
    have hrearr :
        (((j' : ℕ) : ZMod 2) + (m₁'.crossingCount : ZMod 2) + (m₂'.crossingCount : ZMod 2)) +
          (((t.1 : ℕ) : ZMod 2) + (m₁.crossingCount : ZMod 2) + (m₂.crossingCount : ZMod 2)) =
        (((j' : ℕ) : ZMod 2) + ((t.1 : ℕ) : ZMod 2)) +
          (((m₁'.crossingCount : ZMod 2) + (m₂'.crossingCount : ZMod 2)) +
            ((m₁.crossingCount : ZMod 2) + (m₂.crossingCount : ZMod 2))) := by ring
    rw [hrearr, hcross_diff, hcount_between]
    have hjj : ((j' : ℕ) : ZMod 2) + ((j' : ℕ) : ZMod 2) = 0 := zmod2_add_self _
    have htt : ((t.1 : ℕ) : ZMod 2) + ((t.1 : ℕ) : ZMod 2) = 0 := zmod2_add_self _
    linear_combination hjj + htt
  -- Convert `ZMod 2` parity flip into `(-1 : K) ^ e' = - (-1 : K) ^ e`.
  have hsign_flip :
      (-1 : K) ^ ((j' : ℕ) + m₁'.crossingCount + m₂'.crossingCount) =
        -((-1 : K) ^ ((t.1 : ℕ) + m₁.crossingCount + m₂.crossingCount)) := by
    let e₁ := (j' : ℕ) + m₁'.crossingCount + m₂'.crossingCount
    let e₂ := (t.1 : ℕ) + m₁.crossingCount + m₂.crossingCount
    have hodd_sum : (e₁ + e₂) % 2 = 1 := by
      have h1 : ((e₁ + e₂ : ℕ) : ZMod 2) = 1 := by
        rw [Nat.cast_add]; exact hpar_z2
      have h2 := congrArg ZMod.val h1
      rw [ZMod.val_natCast, ZMod.val_one] at h2
      exact h2
    have hpow_neg_one : ∀ m : ℕ, (-1 : K) ^ m = if m % 2 = 0 then 1 else -1 := by
      intro m
      have hdiv : m = 2 * (m / 2) + m % 2 := (Nat.div_add_mod m 2).symm
      conv_lhs => rw [hdiv, pow_add, pow_mul]
      have hsq : ((-1 : K) ^ 2) ^ (m / 2) = 1 := by norm_num
      rw [hsq, one_mul]
      have hlt : m % 2 < 2 := Nat.mod_lt m (by decide)
      have hcases : m % 2 = 0 ∨ m % 2 = 1 := by omega
      rcases hcases with h | h <;> simp [h]
    change (-1 : K) ^ e₁ = -((-1 : K) ^ e₂)
    rw [hpow_neg_one e₁, hpow_neg_one e₂]
    have h1 : e₁ % 2 < 2 := Nat.mod_lt e₁ (by decide)
    have h2 : e₂ % 2 < 2 := Nat.mod_lt e₂ (by decide)
    have hcases : (e₁ % 2 = 0 ∧ e₂ % 2 = 1) ∨ (e₁ % 2 = 1 ∧ e₂ % 2 = 0) := by omega
    rcases hcases with ⟨h0, h1'⟩ | ⟨h1', h0⟩ <;> simp [h0, h1']
  change (-1 : K) ^ ((j' : ℕ) + m₁'.crossingCount + m₂'.crossingCount) *
      (m₁'.weight A * m₂'.weight A) =
    -((-1 : K) ^ ((t.1 : ℕ) + m₁.crossingCount + m₂.crossingCount) *
      (m₁.weight A * m₂.weight A))
  rw [hsign_flip, hweight, neg_mul]

/-- The **Matchgate Realizability Theorem**: for every `n : ℕ` and every `n × n` matrix `A` over
any commutative ring `K`, the Pfaffian signature `pfaffianSig A` satisfies the Matchgate
Identities. -/
theorem pfaffianSig_satisfiesMGI {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    SatisfiesMGI (pfaffianSig A) := by
  intro α β
  have hexpand : mgiSum (pfaffianSig A) α β = ∑ t : PfaffTriple α β, pfaffTerm A α β t := by
    unfold mgiSum pfaffianSig pfaffian
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
    simp only [pfaffTerm, pow_add]
    ring
  rw [hexpand]
  exact sum_eq_zero_of_neg_involution (pfaffSwap α β) (pfaffSwap_invol α β) (pfaffSwap_ne α β)
    (pfaffTerm A α β) (pfaffSwap_neg A α β)

/-- Matchgate signatures realized by Pfaffians with `m` fixed internal vertices satisfy the
Matchgate Identities. -/
theorem matchgatePfaffianSig_satisfiesMGI {K : Type*} [CommRing K] {k m : ℕ}
    (A : Matrix (Fin (k + m)) (Fin (k + m)) K) :
    SatisfiesMGI (matchgatePfaffianSig A) := by
  intro α β
  let lift : (Fin k → Bool) → (Fin (k + m) → Bool) := fun x => Fin.addCases x (fun _ => true)
  have hP : diffPositions (lift α) (lift β) = (diffPositions α β).map (Fin.castAdd m) := by
    unfold diffPositions
    have hfr : List.finRange (k + m) =
        (List.finRange k).map (Fin.castAdd m) ++ (List.finRange m).map (Fin.natAdd k) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        by_cases hik : i < k
        · rw [List.getElem_append_left (by simp [hik])]
          simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_map, List.length_finRange, List.getElem_map,
            List.getElem_finRange, Fin.ext_iff, Fin.val_natAdd, Fin.val_cast]
          omega
    rw [hfr, List.filter_append, List.filter_map, List.filter_map]
    have hnil : List.filter ((fun i => lift α i != lift β i) ∘ Fin.natAdd k) (List.finRange m) =
        [] := by
      rw [List.filter_eq_nil_iff]
      intro r _
      simp [lift, Fin.addCases_right]
    rw [hnil, List.map_nil, List.append_nil]
    congr 1
    refine List.filter_congr fun i _ => ?_
    simp [lift, Fin.addCases_left]
  have hlift_flip : ∀ (x : Fin k → Bool) (p : Fin k),
      lift (flipBit x p) = flipBit (lift x) (Fin.castAdd m p) := by
    intro x p
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp only [lift, Fin.addCases_left, flipBit]
      by_cases hap : a = p
      · subst hap; simp
      · have hne : Fin.castAdd m a ≠ Fin.castAdd m p := fun h => hap (Fin.castAdd_injective k m h)
        simp [hap, hne]
    · have hne : Fin.natAdd k b ≠ Fin.castAdd m p := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
        omega
      simp [lift, Fin.addCases_right, flipBit, hne]
  have heq : mgiSum (matchgatePfaffianSig A) α β = mgiSum (pfaffianSig A) (lift α) (lift β) := by
    unfold mgiSum matchgatePfaffianSig
    have hlen : (diffPositions α β).length = (diffPositions (lift α) (lift β)).length := by
      rw [hP, List.length_map]
    refine Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun j => ?_
    have hidx : (diffPositions (lift α) (lift β))[(Fin.castOrderIso hlen) j] =
        Fin.castAdd m (diffPositions α β)[j] := by
      simp [hP]
    change (-1 : K) ^ (j : ℕ) * pfaffianSig A (lift (flipBit α (diffPositions α β)[j])) *
        pfaffianSig A (lift (flipBit β (diffPositions α β)[j])) = _
    rw [hlift_flip, hlift_flip, ← hidx]
    rfl
  rw [heq]
  exact pfaffianSig_satisfiesMGI A (lift α) (lift β)

end Realizability

/-! ### Holographic matchgate signatures -/

/-- A Boolean signature `f` is a **holographic matchgate signature** under basis matrix `M` if
`tensorAct M f` satisfies the Matchgate Identities. -/
def IsHolographicMatchgate {K : Type*} [CommRing K] {k : ℕ}
    (M : Matrix Bool Bool K) (f : Signature Bool K k) : Prop :=
  SatisfiesMGI (tensorAct M f)

/-- Every equality signature `=_k` (`k ≥ 1`) is a holographic matchgate signature under the
Hadamard matrix `hadamardMatrix`. -/
theorem isHolographicMatchgate_hadamard_eqSig {K : Type*} [CommRing K] {k : ℕ} (hk : 0 < k) :
    IsHolographicMatchgate (hadamardMatrix (K := K)) (eqSig (D := Bool) (K := K) k) := by
  unfold IsHolographicMatchgate
  rw [tensorAct_hadamard_eqSig hk]
  exact (satisfiesMGI_evenParitySig (K := K) k).smul 2

end Cslib.Complexity.Holant
