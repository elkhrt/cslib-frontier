module


public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.PCP.Approximation.MaxPCSP.ValuedMinion
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CslibFrontier.Computability.PCP.Approximation.MaxPCSP.FourierMotzkinLP
import CslibFrontier.Computability.PCP.Approximation.MaxPCSP.ValuedReductionLP

/-!
# Polynomial-Time Reductions Between Maximum Promise CSPs via Valued Minion Homomorphisms

This module proves that whenever `MaxPCSP(𝒜, ℬ, c, s)` has both a yes-instance and a no-instance
and there exists a valued minion homomorphism `Plu(𝒜, ℬ, c, s) → Plu(𝒜', ℬ', c', s')`, there is a
polynomial-time Karp reduction from `MaxPCSP(𝒜', ℬ', c', s')` to `MaxPCSP(𝒜, ℬ, c, s)`
(`polyTimeReducible_maxPCSP_of_valuedMinionHom`). It also proves a boundary counterexample
(`not_polyTimeReducible_maxPCSP_of_yes_empty`) showing that nonemptiness of the target yes-set is
necessary for a Karp reduction.

## Main results

* `CslibFrontier.Computability.MaxPCSP.polyTimeReducible_maxPCSP_of_valuedMinionHom`
* `CslibFrontier.Computability.MaxPCSP.not_polyTimeReducible_maxPCSP_of_yes_empty`
-/

public section

namespace CslibFrontier.Computability.MaxPCSP

open Cslib.Complexity Turing.MultiTapeTM ValuedReductionAux

/-- Polymorphic finite sum of polynomial-time rational functions, avoiding `encIn` unfolding. -/
private theorem isPolyTime_finset_rat_sum {α : Type} {ι : Type*} {encIn : α ↪ List Bool}
    (s_ : Finset ι) {f : ι → α → ℚ}
    (hf : ∀ i ∈ s_, ComputableInPolyTime (f i) encIn encRat) :
    ComputableInPolyTime (fun x => ∑ i ∈ s_, f i x) encIn encRat := by
  classical
  induction s_ using Finset.induction_on with
  | empty => exact .const 0
  | insert a s_ ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s_)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine (ComputableInPolyTime.rat_add' h1 h2).of_enc_eq fun x => congrArg encRat ?_
    exact Finset.sum_insert ha

private theorem list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℚ) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

private theorem list_map_fst_zipIdx {α : Type*} (l : List α) :
    l.zipIdx.map Prod.fst = l := by
  have haux : ∀ (k : ℕ) (ls : List α), (ls.zipIdx k).map Prod.fst = ls := by
    intro k ls
    induction ls generalizing k with
    | nil => rfl
    | cons a as ih => simp [List.zipIdx_cons, ih]
  exact haux 0 l

private theorem mem_of_mem_zipIdx {α : Type*} {l : List α} {p : α × ℕ} (hp : p ∈ l.zipIdx) :
    p.1 ∈ l := by
  rw [← list_map_fst_zipIdx l]
  exact List.mem_map.mpr ⟨p, hp, rfl⟩

section ReductionHelpers

variable {σ σ' : RelSignature} {A B A' B' : Type}
  [Fintype A] [Nonempty A] [DecidableEq A]
  [Fintype B] [Nonempty B] [DecidableEq B]
  [Fintype A'] [Nonempty A'] [DecidableEq A']
  [Fintype B'] [Nonempty B'] [DecidableEq B']

private def qProfile (Ψ : PayoffFormula σ' ℕ) (ψ : σ'.Sym) : ℚ :=
  (Ψ.atoms.map fun a => if a.sym = ψ then a.weight else 0).sum

private theorem sum_by_sym (Ψ : PayoffFormula σ' ℕ) (f : σ'.Sym → ℚ) :
    (Ψ.atoms.map fun a => a.weight * f a.sym).sum = ∑ ψ : σ'.Sym, qProfile Ψ ψ * f ψ := by
  have haux : ∀ l : List (PayoffAtom σ' ℕ),
      (l.map fun a => a.weight * f a.sym).sum =
      ∑ ψ : σ'.Sym, (l.map fun a => if a.sym = ψ then a.weight else 0).sum * f ψ := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
      congr 1
      simp [ite_mul]
  exact haux Ψ.atoms

private noncomputable def totalWeightLP {ℬ' : RelStructure σ' B'}
    (Ψ : PayoffFormula σ' ℕ) (x : Var σ A B A' ℬ' → ℚ) : ℚ :=
  ∑ ψ : σ'.Sym, qProfile Ψ ψ * ∑ idx : AtomIdx σ σ' A A' ψ, x (.inl ⟨ψ, idx⟩)

private noncomputable def buildReduced {ℬ' : RelStructure σ' B'}
    (Φ_yes : PayoffFormula σ ℕ) (Ψ : PayoffFormula σ' ℕ)
    (x : Var σ A B A' ℬ' → ℚ) : PayoffFormula σ ℕ :=
  let T := totalWeightLP Ψ x
  if T ≤ 0 then Φ_yes
  else
    ⟨Ψ.atoms.zipIdx.flatMap fun ⟨a, j⟩ =>
      (finList (AtomIdx σ σ' A A' a.sym)).map fun ⟨φ, tup⟩ =>
        ⟨a.weight * x (.inl ⟨a.sym, φ, tup⟩) / T, φ,
          fun r => gadgetVar σ' A A' j a.sym a.scope (tup r)⟩⟩

private def UnpackedLP (𝒜 : RelStructure σ A) (ℬ : RelStructure σ B) (c s : ℚ)
    (𝒜' : RelStructure σ' A') (ℬ' : RelStructure σ' B') (c' s' : ℚ)
    [Fintype (SHom A B A' ℬ')]
    (Ψ : PayoffFormula σ' ℕ) (x : Var σ A B A' ℬ' → ℚ) : Prop :=
  (∀ ψ idx, 0 ≤ x (.inl ⟨ψ, idx⟩)) ∧
  0 ≤ x (.inr (.inl ())) ∧
  (∀ v : SHom A B A' ℬ', 0 ≤ x (.inr (.inr (.inr (.inr v))))) ∧
  (∑ v : SHom A B A' ℬ', x (.inr (.inr (.inr (.inr v)))) = 1) ∧
  (∀ (ψ : σ'.Sym) (i : Fin (N σ' A' ψ)),
    x (.inr (.inl ())) *
        (@ite _ ((eN σ' A' ψ).symm i ∈ 𝒜'.rel ψ) (Classical.propDecidable _) (1 : ℚ) 0 - c') +
      x (.inr (.inr (.inl ψ))) ≤
    ∑ idx : AtomIdx σ σ' A A' ψ, x (.inl ⟨ψ, idx⟩) *
      (@ite _ ((fun r => idx.2 r i) ∈ 𝒜.rel idx.1) (Classical.propDecidable _) (1 : ℚ) 0 - c)) ∧
  (∀ (ψ : σ'.Sym) (g : Op σ' A B A' ψ),
    ∑ idx : AtomIdx σ σ' A A' ψ, x (.inl ⟨ψ, idx⟩) *
      (@ite _ ((fun r => g (idx.2 r)) ∈ ℬ.rel idx.1) (Classical.propDecidable _) (1 : ℚ) 0 - s) ≤
    (∑ v : SHom A B A' ℬ', if v.1 ⟨ψ, g⟩ then x (.inr (.inr (.inr (.inr v)))) else 0) - s' +
      x (.inr (.inr (.inr (.inl ψ))))) ∧
  (0 ≤ ∑ ψ : σ'.Sym, qProfile Ψ ψ * x (.inr (.inr (.inl ψ)))) ∧
  (∑ ψ : σ'.Sym, qProfile Ψ ψ * x (.inr (.inr (.inr (.inl ψ)))) ≤ 0)

omit [Nonempty A] [DecidableEq B] [Nonempty A'] [DecidableEq A'] [Fintype B'] [DecidableEq B'] in
private theorem unpack_lp {𝒜 : RelStructure σ A} {ℬ : RelStructure σ B} {c s : ℚ}
    {𝒜' : RelStructure σ' A'} {ℬ' : RelStructure σ' B'} {c' s' : ℚ}
    [Fintype (SHom A B A' ℬ')]
    {Ψ : PayoffFormula σ' ℕ} {x : Var σ A B A' ℬ' → ℚ}
    (hs : ∀ r : Row σ A B A' ℬ',
        ∑ v : Var σ A B A' ℬ', matLP 𝒜 ℬ c s 𝒜' ℬ' c' (qProfile Ψ) r v * x v ≤
          rhsLP σ A B A' ℬ' s' r) :
    UnpackedLP 𝒜 ℬ c s 𝒜' ℬ' c' s' Ψ x := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ψ idx
    have h := hs (.inl ⟨ψ, idx⟩)
    simp only [Var, Fintype.sum_sum_type, matLP, rhsLP, zero_mul, Finset.sum_const_zero,
      add_zero, ite_mul, neg_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
    linarith
  · have h := hs (.inr (.inl ()))
    simp only [Var, Fintype.sum_sum_type, Fintype.sum_unique, matLP, rhsLP, zero_mul,
      Finset.sum_const_zero, zero_add, add_zero, neg_mul, one_mul] at h
    linarith
  · intro v
    have h := hs (.inr (.inr (.inl v)))
    simp only [Var, Fintype.sum_sum_type, matLP, rhsLP, zero_mul, Finset.sum_const_zero,
      zero_add, ite_mul, neg_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
    linarith
  · have h1 := hs (.inr (.inr (.inr (.inl true))))
    have h2 := hs (.inr (.inr (.inr (.inl false))))
    simp only [Var, Fintype.sum_sum_type, matLP, rhsLP, zero_mul, Finset.sum_const_zero,
      zero_add, one_mul, neg_mul, Finset.sum_neg_distrib] at h1 h2
    linarith
  · intro ψ i
    have h := hs (.inr (.inr (.inr (.inr (.inl ⟨ψ, i⟩)))))
    simp only [Var, Fintype.sum_sum_type, Fintype.sum_unique, matLP, rhsLP, zero_mul,
      Finset.sum_const_zero, add_zero, ite_mul, one_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at h
    rw [Fintype.sum_sigma (α := fun ψ' : σ'.Sym => AtomIdx σ σ' A A' ψ')] at h
    have hsum : ∑ ψ' : σ'.Sym, ∑ idx : AtomIdx σ σ' A A' ψ',
        (if hEq : ψ' = ψ then
          c - (if (fun r => (hEq ▸ idx.2 : σ.Arity idx.1 → Z σ' A A' ψ) r i) ∈ 𝒜.rel idx.1
            then (1 : ℚ) else 0)
        else 0) * x (.inl ⟨ψ', idx⟩) =
        -(∑ idx : AtomIdx σ σ' A A' ψ, x (.inl ⟨ψ, idx⟩) *
          ((if (fun r => idx.2 r i) ∈ 𝒜.rel idx.1 then (1 : ℚ) else 0) - c)) := by
      rw [Finset.sum_eq_single ψ]
      · simp only [↓reduceDIte, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun idx _ => by ring
      · intro ψ' _ hne; simp [hne]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    rw [hsum] at h
    linarith
  · intro ψ g
    have h := hs (.inr (.inr (.inr (.inr (.inr (.inl ⟨ψ, g⟩))))))
    simp only [Var, Fintype.sum_sum_type, matLP, rhsLP, zero_mul, Finset.sum_const_zero,
      zero_add, ite_mul, neg_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    rw [Fintype.sum_sigma (α := fun ψ' : σ'.Sym => AtomIdx σ σ' A A' ψ')] at h
    have hsum : ∑ ψ' : σ'.Sym, ∑ idx : AtomIdx σ σ' A A' ψ',
        (if hEq : ψ' = ψ then
          (if (fun r => g ((hEq ▸ idx.2 : σ.Arity idx.1 → Z σ' A A' ψ) r)) ∈ ℬ.rel idx.1
            then (1 : ℚ) else 0) - s
        else 0) * x (.inl ⟨ψ', idx⟩) =
        ∑ idx : AtomIdx σ σ' A A' ψ, x (.inl ⟨ψ, idx⟩) *
          ((if (fun r => g (idx.2 r)) ∈ ℬ.rel idx.1 then (1 : ℚ) else 0) - s) := by
      rw [Finset.sum_eq_single ψ]
      · simp only [↓reduceDIte]; refine Finset.sum_congr rfl fun idx _ => mul_comm _ _
      · intro ψ' _ hne; simp [hne]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    have hmu : ∑ v : SHom A B A' ℬ',
          (if v.1 ⟨ψ, g⟩ = true then -x (.inr (.inr (.inr (.inr v)))) else 0) =
        -(∑ v : SHom A B A' ℬ', if v.1 ⟨ψ, g⟩ then x (.inr (.inr (.inr (.inr v)))) else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
    rw [hsum, hmu] at h
    linarith
  · have h := hs (.inr (.inr (.inr (.inr (.inr (.inr true))))))
    simp only [Var, Fintype.sum_sum_type, matLP, rhsLP, zero_mul, Finset.sum_const_zero,
      zero_add, add_zero, neg_mul, Finset.sum_neg_distrib] at h
    linarith
  · have h := hs (.inr (.inr (.inr (.inr (.inr (.inr false))))))
    simp only [Var, Fintype.sum_sum_type, matLP, rhsLP, zero_mul, Finset.sum_const_zero,
      zero_add, add_zero] at h
    exact h

omit [Nonempty A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] in
private theorem buildReduced_isNormalized {ℬ' : RelStructure σ' B'}
    {Φ_yes : PayoffFormula σ ℕ} (hΦ_norm : Φ_yes.IsNormalized)
    {Ψ : PayoffFormula σ' ℕ} (hnorm : Ψ.IsNormalized)
    {x : Var σ A B A' ℬ' → ℚ} (hW_nn : ∀ ψ idx, 0 ≤ x (.inl ⟨ψ, idx⟩)) :
    (buildReduced Φ_yes Ψ x).IsNormalized := by
  classical
  unfold buildReduced
  dsimp only
  set T : ℚ := totalWeightLP Ψ x
  split_ifs with hT0
  · exact hΦ_norm
  · have hT_pos : 0 < T := not_le.mp hT0
    constructor
    · intro atom hatom
      simp only [List.mem_flatMap, List.mem_map] at hatom
      rcases hatom with ⟨⟨a, j⟩, ha, ⟨φ, tup⟩, _, rfl⟩
      exact div_nonneg (mul_nonneg (hnorm.1 a (mem_of_mem_zipIdx ha)) (hW_nn a.sym ⟨φ, tup⟩))
        hT_pos.le
    · rw [PayoffFormula.totalWeight_eq_sum]
      simp only [List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
      have hper : ∀ p : PayoffAtom σ' ℕ × ℕ,
          ((finList (AtomIdx σ σ' A A' p.1.sym)).map fun idx =>
            p.1.weight * x (.inl ⟨p.1.sym, idx⟩) / T).sum =
          (p.1.weight * ∑ idx : AtomIdx σ σ' A A' p.1.sym, x (.inl ⟨p.1.sym, idx⟩)) / T := by
        intro p
        rw [sum_map_finList_eq, ← Finset.sum_div, ← Finset.mul_sum]
      simp_rw [hper]
      have hzip_map : (Ψ.atoms.zipIdx.map fun p =>
          (p.1.weight * ∑ idx : AtomIdx σ σ' A A' p.1.sym, x (.inl ⟨p.1.sym, idx⟩)) / T).sum =
          (Ψ.atoms.map fun a =>
            a.weight * ∑ idx : AtomIdx σ σ' A A' a.sym, x (.inl ⟨a.sym, idx⟩)).sum / T := by
        have h1 : (Ψ.atoms.zipIdx.map fun p =>
            (p.1.weight * ∑ idx : AtomIdx σ σ' A A' p.1.sym, x (.inl ⟨p.1.sym, idx⟩)) / T) =
            (Ψ.atoms.map fun a =>
              (a.weight * ∑ idx : AtomIdx σ σ' A A' a.sym, x (.inl ⟨a.sym, idx⟩)) / T) := by
          conv_rhs => rw [← list_map_fst_zipIdx Ψ.atoms, List.map_map]
          rfl
        rw [h1]
        have hdiv : ∀ l : List ℚ, (l.map fun y => y / T).sum = l.sum / T := by
          intro l; induction l with | nil => simp | cons y ys ih => simp [ih, add_div]
        simpa [List.map_map, Function.comp_def] using hdiv (Ψ.atoms.map fun a =>
          a.weight * ∑ idx : AtomIdx σ σ' A A' a.sym, x (.inl ⟨a.sym, idx⟩))
      rw [hzip_map, sum_by_sym Ψ (fun ψ => ∑ idx : AtomIdx σ σ' A A' ψ, x (.inl ⟨ψ, idx⟩))]
      exact div_self hT_pos.ne'

omit [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] in
private theorem buildReduced_completeness {𝒜 : RelStructure σ A} {ℬ : RelStructure σ B} {c s : ℚ}
    {hT₁ : IsMaxPCSPTemplate 𝒜 ℬ c s}
    {𝒜' : RelStructure σ' A'} {ℬ' : RelStructure σ' B'} {c' s' : ℚ}
    [Fintype (SHom A B A' ℬ')]
    {Φ_yes : PayoffFormula σ ℕ} (hΦ_yes : Φ_yes ∈ (maxPCSP 𝒜 ℬ c s hT₁).yes)
    {Ψ : PayoffFormula σ' ℕ} (hnorm : Ψ.IsNormalized)
    {h' : ℕ → A'} (hh' : c' ≤ Ψ.eval 𝒜' h')
    {x : Var σ A B A' ℬ' → ℚ} (hLP : UnpackedLP 𝒜 ℬ c s 𝒜' ℬ' c' s' Ψ x) :
    buildReduced Φ_yes Ψ x ∈ (maxPCSP 𝒜 ℬ c s hT₁).yes := by
  classical
  obtain ⟨hW_nn, hlam_nn, _, _, hP1, _, hP3a, _⟩ := hLP
  have hnorm_out := buildReduced_isNormalized hΦ_yes.1 hnorm hW_nn
  unfold buildReduced at hnorm_out ⊢
  dsimp only at hnorm_out ⊢
  set T : ℚ := totalWeightLP Ψ x
  split_ifs at hnorm_out ⊢ with hT0
  · exact hΦ_yes
  · have hT_pos : 0 < T := not_le.mp hT0
    let H : ℕ → A := fun n =>
      if n % 3 = 0 then
        let k := n / 3
        if hk : k < Fintype.card A then (Fintype.equivFin A).symm ⟨k, hk⟩
        else Classical.arbitrary A
      else if n % 3 = 1 then
        let q := (n - 1) / 3
        let v := q / KShared A A'
        let k := q % KShared A A'
        if hk : k < KShared A A' then (Fintype.equivFin (A' → A)).symm ⟨k, hk⟩ (h' v)
        else Classical.arbitrary A
      else
        let q := (n - 2) / 3
        let j := q / KPriv σ' A A'
        let k := q % KPriv σ' A A'
        match Ψ.atoms[j]? with
        | some a =>
          if hk : k < Fintype.card (Z σ' A A' a.sym) then
            (Fintype.equivFin (Z σ' A A' a.sym)).symm ⟨k, hk⟩ (eN σ' A' a.sym (h' ∘ a.scope))
          else Classical.arbitrary A
        | none => Classical.arbitrary A
    have hH_gadget : ∀ (j : ℕ) (hj : j < Ψ.atoms.length) (F : Z σ' A A' (Ψ.atoms[j]).sym),
        H (gadgetVar σ' A A' j (Ψ.atoms[j]).sym (Ψ.atoms[j]).scope F) =
          F (eN σ' A' (Ψ.atoms[j]).sym (h' ∘ (Ψ.atoms[j]).scope)) := by
      intro j hj F
      unfold gadgetVar
      by_cases hc : ∃ a : A, ∀ y : Fin (N σ' A' (Ψ.atoms[j]).sym), F y = a
      · simp only [hc, ↓reduceDIte]
        have hmod0 : (3 * (Fintype.equivFin A hc.choose).val) % 3 = 0 := by omega
        have hdiv0 : (3 * (Fintype.equivFin A hc.choose).val) / 3 =
            (Fintype.equivFin A hc.choose).val := by omega
        simp only [H, hmod0, ↓reduceIte, hdiv0, (Fintype.equivFin A hc.choose).isLt, ↓reduceDIte,
          Fin.eta, Equiv.symm_apply_apply]
        exact (hc.choose_spec _).symm
      · simp only [hc, ↓reduceDIte]
        cases hsc : singleCoord σ' A A' (Ψ.atoms[j]).sym F with
        | some pif =>
          rcases pif with ⟨i, f⟩
          have hsc_prop := singleCoord_some_prop hsc
          unfold sharedVar
          simp only [hsc_prop.1, ↓reduceDIte]
          have hKpos : 0 < KShared A A' := Fintype.card_pos
          have hlt : (Fintype.equivFin (A' → A) f).val < KShared A A' :=
            (Fintype.equivFin (A' → A) f).isLt
          set q := KShared A A' * (Ψ.atoms[j]).scope i + (Fintype.equivFin (A' → A) f).val
          have hm1 : (3 * q + 1) % 3 = 1 := by omega
          have hd1 : (3 * q + 1 - 1) / 3 = q := by omega
          have hqdiv : q / KShared A A' = (Ψ.atoms[j]).scope i := by
            dsimp [q]; rw [Nat.mul_add_div hKpos, Nat.div_eq_of_lt hlt, add_zero]
          have hqmod : q % KShared A A' = (Fintype.equivFin (A' → A) f).val := by
            dsimp [q]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
          simp only [H, hm1, ↓reduceIte, hd1, hqdiv, hqmod, hlt, ↓reduceDIte, Fin.eta,
            Equiv.symm_apply_apply]
          have hFx := hsc_prop.2 (eN σ' A' (Ψ.atoms[j]).sym (h' ∘ (Ψ.atoms[j]).scope))
          simpa using hFx.symm
        | none =>
          have hKpos : 0 < KPriv σ' A A' := Nat.succ_pos _
          have hlt_Z : (Fintype.equivFin (Z σ' A A' (Ψ.atoms[j]).sym) F).val <
              Fintype.card (Z σ' A A' (Ψ.atoms[j]).sym) := (Fintype.equivFin _ F).isLt
          have hle_K : Fintype.card (Z σ' A A' (Ψ.atoms[j]).sym) < KPriv σ' A A' :=
            Nat.lt_succ_of_le (Finset.le_sup
              (f := fun ψ : σ'.Sym => Fintype.card (Z σ' A A' ψ)) (Finset.mem_univ _))
          have hlt : (Fintype.equivFin (Z σ' A A' (Ψ.atoms[j]).sym) F).val < KPriv σ' A A' :=
            hlt_Z.trans hle_K
          set q := KPriv σ' A A' * j + (Fintype.equivFin (Z σ' A A' (Ψ.atoms[j]).sym) F).val
          have hm0 : (3 * q + 2) % 3 ≠ 0 := by omega
          have hm1 : (3 * q + 2) % 3 ≠ 1 := by omega
          have hd2 : (3 * q + 2 - 2) / 3 = q := by omega
          have hqdiv : q / KPriv σ' A A' = j := by
            dsimp [q]; rw [Nat.mul_add_div hKpos, Nat.div_eq_of_lt hlt, add_zero]
          have hqmod : q % KPriv σ' A A' =
              (Fintype.equivFin (Z σ' A A' (Ψ.atoms[j]).sym) F).val := by
            dsimp [q]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
          simp only [H, hm0, hm1, ↓reduceIte, hd2, hqdiv, hqmod, List.getElem?_eq_getElem hj,
            hlt_Z, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
    refine ⟨hnorm_out, H, ?_⟩
    have hge0 : 0 ≤ ((PayoffFormula.mk (Ψ.atoms.zipIdx.flatMap fun ⟨a, j⟩ =>
          (finList (AtomIdx σ σ' A A' a.sym)).map fun ⟨φ, tup⟩ =>
            ⟨a.weight * x (.inl ⟨a.sym, φ, tup⟩) / T, φ,
              fun r => gadgetVar σ' A A' j a.sym a.scope (tup r)⟩)).eval 𝒜 H - c) * T := by
      have heval_eq :
          (PayoffFormula.mk (Ψ.atoms.zipIdx.flatMap fun ⟨a, j⟩ =>
            (finList (AtomIdx σ σ' A A' a.sym)).map fun ⟨φ, tup⟩ =>
              ⟨a.weight * x (.inl ⟨a.sym, φ, tup⟩) / T, φ,
                fun r => gadgetVar σ' A A' j a.sym a.scope (tup r)⟩)).eval 𝒜 H * T =
          (Ψ.atoms.map fun a => a.weight *
            ∑ idx : AtomIdx σ σ' A A' a.sym, x (.inl ⟨a.sym, idx⟩) *
              if (fun r => idx.2 r (eN σ' A' a.sym (h' ∘ a.scope))) ∈ 𝒜.rel idx.1
              then (1 : ℚ) else 0).sum := by
        rw [PayoffFormula.eval_eq_sum]
        dsimp only
        simp only [List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
        have hmul_sum : ∀ l : List ℚ, l.sum * T = (l.map (· * T)).sum := by
          intro l; induction l with | nil => simp | cons y ys ih => simp [add_mul, ih]
        rw [hmul_sum, List.map_map]
        have hzip_eq : (Ψ.atoms.zipIdx.map fun p =>
            ((finList (AtomIdx σ σ' A A' p.1.sym)).map fun idx =>
              if (H ∘ fun r => gadgetVar σ' A A' p.2 p.1.sym p.1.scope (idx.2 r)) ∈ 𝒜.rel idx.1
              then p.1.weight * x (.inl ⟨p.1.sym, idx⟩) / T else 0).sum * T) =
            Ψ.atoms.map fun a => a.weight *
              ∑ idx : AtomIdx σ σ' A A' a.sym, x (.inl ⟨a.sym, idx⟩) *
                if (fun r => idx.2 r (eN σ' A' a.sym (h' ∘ a.scope))) ∈ 𝒜.rel idx.1
                then (1 : ℚ) else 0 := by
          refine List.ext_getElem (by simp) fun j h1 h2 => ?_
          have hj : j < Ψ.atoms.length := by simpa using h2
          simp only [List.getElem_map]
          have hzipj : Ψ.atoms.zipIdx[j]'(by simpa using hj) = (Ψ.atoms[j], j) := by simp
          rw [hzipj]
          dsimp only
          rw [sum_map_finList_eq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun idx _ => ?_
          have hcomp :
              (H ∘ fun r => gadgetVar σ' A A' j (Ψ.atoms[j]).sym (Ψ.atoms[j]).scope (idx.2 r)) =
              fun r => idx.2 r (eN σ' A' (Ψ.atoms[j]).sym (h' ∘ (Ψ.atoms[j]).scope)) := by
            funext r; exact hH_gadget j hj (idx.2 r)
          rw [hcomp]
          split_ifs
          · field_simp [hT_pos.ne']
          · simp
        exact congrArg List.sum hzip_eq
      have hsub : ((PayoffFormula.mk (Ψ.atoms.zipIdx.flatMap fun ⟨a, j⟩ =>
            (finList (AtomIdx σ σ' A A' a.sym)).map fun ⟨φ, tup⟩ =>
              ⟨a.weight * x (.inl ⟨a.sym, φ, tup⟩) / T, φ,
                fun r => gadgetVar σ' A A' j a.sym a.scope (tup r)⟩)).eval 𝒜 H - c) * T =
          (Ψ.atoms.map fun a => a.weight *
            ∑ idx : AtomIdx σ σ' A A' a.sym, x (.inl ⟨a.sym, idx⟩) *
              ((if (fun r => idx.2 r (eN σ' A' a.sym (h' ∘ a.scope))) ∈ 𝒜.rel idx.1
                then (1 : ℚ) else 0) - c)).sum := by
        rw [sub_mul, heval_eq]
        have hT_eq : c * T =
            (Ψ.atoms.map fun a => a.weight *
              ∑ idx : AtomIdx σ σ' A A' a.sym, x (.inl ⟨a.sym, idx⟩) * c).sum := by
          rw [sum_by_sym Ψ (fun ψ => ∑ idx : AtomIdx σ σ' A A' ψ, x (.inl ⟨ψ, idx⟩) * c)]
          dsimp only [T, totalWeightLP]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ψ _ => ?_
          rw [← Finset.sum_mul]; ring
        rw [hT_eq]
        have hdiff : ∀ l : List (PayoffAtom σ' ℕ),
            (l.map fun a => a.weight *
              ∑ idx : AtomIdx σ σ' A A' a.sym, x (.inl ⟨a.sym, idx⟩) *
                if (fun r => idx.2 r (eN σ' A' a.sym (h' ∘ a.scope))) ∈ 𝒜.rel idx.1
                then (1 : ℚ) else 0).sum -
            (l.map fun a => a.weight *
              ∑ idx : AtomIdx σ σ' A A' a.sym, x (.inl ⟨a.sym, idx⟩) * c).sum =
            (l.map fun a => a.weight *
              ∑ idx : AtomIdx σ σ' A A' a.sym, x (.inl ⟨a.sym, idx⟩) *
                ((if (fun r => idx.2 r (eN σ' A' a.sym (h' ∘ a.scope))) ∈ 𝒜.rel idx.1
                  then (1 : ℚ) else 0) - c)).sum := by
          intro l
          induction l with
          | nil => simp
          | cons a as ih =>
            simp only [List.map_cons, List.sum_cons]
            have h1 : a.weight * (∑ idx : AtomIdx σ σ' A A' a.sym, x (.inl ⟨a.sym, idx⟩) *
                  if (fun r => idx.2 r (eN σ' A' a.sym (h' ∘ a.scope))) ∈ 𝒜.rel idx.1
                  then (1 : ℚ) else 0) -
                a.weight * (∑ idx : AtomIdx σ σ' A A' a.sym, x (.inl ⟨a.sym, idx⟩) * c) =
                a.weight * ∑ idx : AtomIdx σ σ' A A' a.sym, x (.inl ⟨a.sym, idx⟩) *
                  ((if (fun r => idx.2 r (eN σ' A' a.sym (h' ∘ a.scope))) ∈ 𝒜.rel idx.1
                    then (1 : ℚ) else 0) - c) := by
              simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]
            linarith
        exact hdiff Ψ.atoms
      rw [hsub]
      have hstep : (Ψ.atoms.map fun a => a.weight *
          (x (.inr (.inl ())) *
              ((if (h' ∘ a.scope) ∈ 𝒜'.rel a.sym then (1 : ℚ) else 0) - c') +
            x (.inr (.inr (.inl a.sym))))).sum ≤
          (Ψ.atoms.map fun a => a.weight *
            ∑ idx : AtomIdx σ σ' A A' a.sym, x (.inl ⟨a.sym, idx⟩) *
              ((if (fun r => idx.2 r (eN σ' A' a.sym (h' ∘ a.scope))) ∈ 𝒜.rel idx.1
                then (1 : ℚ) else 0) - c)).sum := by
        have haux : ∀ l : List (PayoffAtom σ' ℕ), (∀ a ∈ l, 0 ≤ a.weight) →
            (l.map fun a => a.weight *
              (x (.inr (.inl ())) *
                  ((if (h' ∘ a.scope) ∈ 𝒜'.rel a.sym then (1 : ℚ) else 0) - c') +
                x (.inr (.inr (.inl a.sym))))).sum ≤
            (l.map fun a => a.weight *
              ∑ idx : AtomIdx σ σ' A A' a.sym, x (.inl ⟨a.sym, idx⟩) *
                ((if (fun r => idx.2 r (eN σ' A' a.sym (h' ∘ a.scope))) ∈ 𝒜.rel idx.1
                  then (1 : ℚ) else 0) - c)).sum := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons a as ih =>
            intro hl
            simp only [List.map_cons, List.sum_cons]
            have h1 := hP1 a.sym (eN σ' A' a.sym (h' ∘ a.scope))
            simp only [Equiv.symm_apply_apply] at h1
            have h2 := mul_le_mul_of_nonneg_left h1 (hl a List.mem_cons_self)
            linarith [ih fun b hb => hl b (List.mem_cons_of_mem _ hb)]
        exact haux Ψ.atoms hnorm.1
      have hsplit_lhs :
          (Ψ.atoms.map fun a => a.weight *
            (x (.inr (.inl ())) *
                ((if (h' ∘ a.scope) ∈ 𝒜'.rel a.sym then (1 : ℚ) else 0) - c') +
              x (.inr (.inr (.inl a.sym))))).sum =
          x (.inr (.inl ())) * (Ψ.eval 𝒜' h' - c') +
            ∑ ψ : σ'.Sym, qProfile Ψ ψ * x (.inr (.inr (.inl ψ))) := by
        rw [← sum_by_sym]
        have htot : Ψ.totalWeight = 1 := hnorm.2
        have haux : ∀ l : List (PayoffAtom σ' ℕ),
            (l.map fun a => a.weight *
              (x (.inr (.inl ())) *
                  ((if (h' ∘ a.scope) ∈ 𝒜'.rel a.sym then (1 : ℚ) else 0) - c') +
                x (.inr (.inr (.inl a.sym))))).sum =
            x (.inr (.inl ())) *
              ((l.map fun a => if (h' ∘ a.scope) ∈ 𝒜'.rel a.sym then a.weight else 0).sum -
                (l.map PayoffAtom.weight).sum * c') +
              (l.map fun a => a.weight * x (.inr (.inr (.inl a.sym)))).sum := by
          intro l
          induction l with
          | nil => simp
          | cons a as ih =>
            simp only [List.map_cons, List.sum_cons, ih]
            split_ifs <;> ring
        rw [haux Ψ.atoms, show (Ψ.atoms.map PayoffAtom.weight).sum = 1 from htot, one_mul]
        rfl
      have hge : 0 ≤ x (.inr (.inl ())) * (Ψ.eval 𝒜' h' - c') +
          ∑ ψ : σ'.Sym, qProfile Ψ ψ * x (.inr (.inr (.inl ψ))) :=
        add_nonneg (mul_nonneg hlam_nn (by linarith)) hP3a
      linarith
    nlinarith

omit [Nonempty A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] in
private theorem buildReduced_soundness {𝒜 : RelStructure σ A} {ℬ : RelStructure σ B} {c s : ℚ}
    {hT₁ : IsMaxPCSPTemplate 𝒜 ℬ c s}
    {𝒜' : RelStructure σ' A'} {ℬ' : RelStructure σ' B'} {c' s' : ℚ}
    [Fintype (SHom A B A' ℬ')]
    {Φ_yes : PayoffFormula σ ℕ} (hΦ_norm : Φ_yes.IsNormalized)
    {Ψ : PayoffFormula σ' ℕ} (hnorm : Ψ.IsNormalized)
    (hreject : ∀ g : ℕ → B', Ψ.eval ℬ' g < s')
    {x : Var σ A B A' ℬ' → ℚ} (hLP : UnpackedLP 𝒜 ℬ c s 𝒜' ℬ' c' s' Ψ x) :
    buildReduced Φ_yes Ψ x ∈ (maxPCSP 𝒜 ℬ c s hT₁).no := by
  classical
  obtain ⟨hW_nn, _, hμ_nn, hμ_sum, _, hP2, _, hP3b⟩ := hLP
  have hnorm_out := buildReduced_isNormalized hΦ_norm hnorm hW_nn
  let ξOf (v : SHom A B A' ℬ') : MinionHom (fullMinion A B) (fullMinion A' B') := v.2.choose
  have hξOf : ∀ v : SHom A B A' ℬ', indVec ℬ' (ξOf v) = v.1 := fun v => v.2.choose_spec
  set T : ℚ := totalWeightLP Ψ x
  have hsound_of_H : ∀ (H : ℕ → B),
      (Ψ.atoms.zipIdx.map fun ⟨a, j⟩ => a.weight *
        ∑ idx : AtomIdx σ σ' A A' a.sym, x (.inl ⟨a.sym, idx⟩) *
          ((if (fun r => H (gadgetVar σ' A A' j a.sym a.scope (idx.2 r))) ∈ ℬ.rel idx.1
            then (1 : ℚ) else 0) - s)).sum < 0 := by
    intro H
    let hV (v : ℕ) : (A' → A) → B := fun f => H (sharedVar A A' v f)
    let hJ (j : ℕ) (a : PayoffAtom σ' ℕ) : Op σ' A B A' a.sym :=
      fun F => H (gadgetVar σ' A A' j a.sym a.scope F)
    let eA' : A' ≃ Fin (Fintype.card A') := Fintype.equivFin A'
    let hV_fin (v : ℕ) : (fullMinion A B).carrier (Fintype.card A') :=
      ⟨fun y => hV v (y ∘ eA'), trivial⟩
    let bOf (ξ : MinionHom (fullMinion A B) (fullMinion A' B')) (v : ℕ) : B' :=
      (ξ.toFun (Fintype.card A') (hV_fin v)).1 eA'.symm
    have hind_eq : ∀ (j : ℕ) (a : PayoffAtom σ' ℕ)
        (ξ : MinionHom (fullMinion A B) (fullMinion A' B')),
        (indVec ℬ' ξ ⟨a.sym, hJ j a⟩ = true) ↔ (bOf ξ ∘ a.scope) ∈ ℬ'.rel a.sym := by
      intro j a ξ
      dsimp only [indVec]
      rw [decide_eq_true_eq]
      have htuple : (fun r => (ξ.toFun (N σ' A' a.sym) ⟨hJ j a, trivial⟩).1 (Mψ σ' A' a.sym r)) =
          bOf ξ ∘ a.scope := by
        funext r
        let πr : Fin (N σ' A' a.sym) → Fin (Fintype.card A') :=
          fun y => eA' ((eN σ' A' a.sym).symm y r)
        have hminor : minor (hJ j a) πr = (hV_fin (a.scope r)).1 := by
          funext y
          rw [minor_apply]
          dsimp only [hJ, hV_fin, hV, πr]
          simpa [Function.comp_def] using
            congrArg H (gadgetVar_minor j a.sym a.scope r (y ∘ eA'))
        have hmap := ξ.map_minor ⟨hJ j a, trivial⟩ πr
        have heq_sub :
            (⟨minor (hJ j a) πr, trivial⟩ : (fullMinion A B).carrier (Fintype.card A')) =
            hV_fin (a.scope r) := Subtype.ext hminor
        rw [heq_sub] at hmap
        have heval := congrFun hmap eA'.symm
        change (ξ.toFun (N σ' A' a.sym) ⟨hJ j a, trivial⟩).1
            (fun i => (eN σ' A' a.sym).symm i r) =
          (ξ.toFun (Fintype.card A') (hV_fin (a.scope r))).1 eA'.symm
        simpa [minor_apply, πr, Function.comp_def] using heval.symm
      rw [htuple]
    have hstep1 :
        (Ψ.atoms.zipIdx.map fun ⟨a, j⟩ => a.weight *
          ∑ idx : AtomIdx σ σ' A A' a.sym, x (.inl ⟨a.sym, idx⟩) *
            ((if (fun r => H (gadgetVar σ' A A' j a.sym a.scope (idx.2 r))) ∈ ℬ.rel idx.1
              then (1 : ℚ) else 0) - s)).sum ≤
        (Ψ.atoms.zipIdx.map fun ⟨a, j⟩ => a.weight *
          ((∑ v : SHom A B A' ℬ', if v.1 ⟨a.sym, hJ j a⟩
              then x (.inr (.inr (.inr (.inr v)))) else 0) -
            s' + x (.inr (.inr (.inr (.inl a.sym)))))).sum := by
      have haux : ∀ (l : List (PayoffAtom σ' ℕ × ℕ)), (∀ p ∈ l, 0 ≤ p.1.weight) →
          (l.map fun ⟨a, j⟩ => a.weight *
            ∑ idx : AtomIdx σ σ' A A' a.sym, x (.inl ⟨a.sym, idx⟩) *
              ((if (fun r => H (gadgetVar σ' A A' j a.sym a.scope (idx.2 r))) ∈ ℬ.rel idx.1
                then (1 : ℚ) else 0) - s)).sum ≤
          (l.map fun ⟨a, j⟩ => a.weight *
            ((∑ v : SHom A B A' ℬ', if v.1 ⟨a.sym, hJ j a⟩
                then x (.inr (.inr (.inr (.inr v)))) else 0) -
              s' + x (.inr (.inr (.inr (.inl a.sym)))))).sum := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons p ps ih =>
          intro hl
          simp only [List.map_cons, List.sum_cons]
          have h1 := hP2 p.1.sym (hJ p.2 p.1)
          have h2 := mul_le_mul_of_nonneg_left h1 (hl p List.mem_cons_self)
          linarith [ih fun q hq => hl q (List.mem_cons_of_mem _ hq)]
      exact haux Ψ.atoms.zipIdx fun p hp => hnorm.1 p.1 (mem_of_mem_zipIdx hp)
    have hrhs_eq :
        (Ψ.atoms.zipIdx.map fun ⟨a, j⟩ => a.weight *
          ((∑ v : SHom A B A' ℬ', if v.1 ⟨a.sym, hJ j a⟩
              then x (.inr (.inr (.inr (.inr v)))) else 0) -
            s' + x (.inr (.inr (.inr (.inl a.sym)))))).sum =
        (∑ v : SHom A B A' ℬ', x (.inr (.inr (.inr (.inr v)))) *
          (Ψ.eval ℬ' (bOf (ξOf v)) - s')) +
          ∑ ψ : σ'.Sym, qProfile Ψ ψ * x (.inr (.inr (.inr (.inl ψ)))) := by
      have hper_atom : ∀ p : PayoffAtom σ' ℕ × ℕ,
          p.1.weight *
            ((∑ v : SHom A B A' ℬ', if v.1 ⟨p.1.sym, hJ p.2 p.1⟩
                then x (.inr (.inr (.inr (.inr v)))) else 0) -
              s' + x (.inr (.inr (.inr (.inl p.1.sym))))) =
          (∑ v : SHom A B A' ℬ', x (.inr (.inr (.inr (.inr v)))) *
            ((if (bOf (ξOf v) ∘ p.1.scope) ∈ ℬ'.rel p.1.sym then p.1.weight else 0) -
              p.1.weight * s')) +
            p.1.weight * x (.inr (.inr (.inr (.inl p.1.sym)))) := by
        intro ⟨a, j⟩
        have hterm : ∑ v : SHom A B A' ℬ', x (.inr (.inr (.inr (.inr v)))) *
            ((if (bOf (ξOf v) ∘ a.scope) ∈ ℬ'.rel a.sym then a.weight else 0) - a.weight * s') =
            a.weight * ((∑ v : SHom A B A' ℬ', if v.1 ⟨a.sym, hJ j a⟩ then
              x (.inr (.inr (.inr (.inr v)))) else 0) - s') := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ_sum, one_mul]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          have hiff : (bOf (ξOf v) ∘ a.scope) ∈ ℬ'.rel a.sym ↔ v.1 ⟨a.sym, hJ j a⟩ = true := by
            rw [← hξOf v]; exact (hind_eq j a (ξOf v)).symm
          split_ifs with h1 h2 h2
          · ring
          · exact (h2 (hiff.mp h1)).elim
          · exact (h1 (hiff.mpr h2)).elim
          · simp
        rw [hterm]; ring
      simp_rw [hper_atom]
      have hdrop : (Ψ.atoms.zipIdx.map fun p =>
          (∑ v : SHom A B A' ℬ', x (.inr (.inr (.inr (.inr v)))) *
            ((if (bOf (ξOf v) ∘ p.1.scope) ∈ ℬ'.rel p.1.sym then p.1.weight else 0) -
              p.1.weight * s')) +
            p.1.weight * x (.inr (.inr (.inr (.inl p.1.sym))))) =
          Ψ.atoms.map fun a =>
            (∑ v : SHom A B A' ℬ', x (.inr (.inr (.inr (.inr v)))) *
              ((if (bOf (ξOf v) ∘ a.scope) ∈ ℬ'.rel a.sym then a.weight else 0) -
                a.weight * s')) +
              a.weight * x (.inr (.inr (.inr (.inl a.sym)))) := by
        conv_rhs => rw [← list_map_fst_zipIdx Ψ.atoms, List.map_map]
        rfl
      rw [hdrop, ← sum_by_sym]
      have haux : ∀ l : List (PayoffAtom σ' ℕ),
          (l.map fun a =>
            (∑ v : SHom A B A' ℬ', x (.inr (.inr (.inr (.inr v)))) *
              ((if (bOf (ξOf v) ∘ a.scope) ∈ ℬ'.rel a.sym then a.weight else 0) -
                a.weight * s')) +
              a.weight * x (.inr (.inr (.inr (.inl a.sym))))).sum =
          (∑ v : SHom A B A' ℬ', x (.inr (.inr (.inr (.inr v)))) *
            ((l.map fun a =>
                if (bOf (ξOf v) ∘ a.scope) ∈ ℬ'.rel a.sym then a.weight else 0).sum -
              (l.map PayoffAtom.weight).sum * s')) +
            (l.map fun a => a.weight * x (.inr (.inr (.inr (.inl a.sym))))).sum := by
        intro l
        induction l with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          have hadd : ∑ v : SHom A B A' ℬ', x (.inr (.inr (.inr (.inr v)))) *
              ((if (bOf (ξOf v) ∘ a.scope) ∈ ℬ'.rel a.sym then a.weight else 0) +
                (as.map fun a' =>
                  if (bOf (ξOf v) ∘ a'.scope) ∈ ℬ'.rel a'.sym then a'.weight else 0).sum -
                (a.weight + (as.map PayoffAtom.weight).sum) * s') =
              (∑ v : SHom A B A' ℬ', x (.inr (.inr (.inr (.inr v)))) *
                ((if (bOf (ξOf v) ∘ a.scope) ∈ ℬ'.rel a.sym then a.weight else 0) -
                  a.weight * s')) +
              ∑ v : SHom A B A' ℬ', x (.inr (.inr (.inr (.inr v)))) *
                ((as.map fun a' =>
                    if (bOf (ξOf v) ∘ a'.scope) ∈ ℬ'.rel a'.sym then a'.weight else 0).sum -
                  (as.map PayoffAtom.weight).sum * s') := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ => by ring
          rw [hadd]; ring
      rw [haux Ψ.atoms, show (Ψ.atoms.map PayoffAtom.weight).sum = 1 from hnorm.2, one_mul]
      rfl
    have hstrict : ∑ v : SHom A B A' ℬ', x (.inr (.inr (.inr (.inr v)))) *
        (Ψ.eval ℬ' (bOf (ξOf v)) - s') < 0 := by
      have hex_pos : ∃ v₀ : SHom A B A' ℬ', 0 < x (.inr (.inr (.inr (.inr v₀)))) := by
        by_contra h0
        push Not at h0
        have hle0 : ∑ v : SHom A B A' ℬ', x (.inr (.inr (.inr (.inr v)))) ≤ 0 :=
          Finset.sum_nonpos fun v _ => h0 v
        linarith
      obtain ⟨v₀, hv₀⟩ := hex_pos
      calc ∑ v : SHom A B A' ℬ', x (.inr (.inr (.inr (.inr v)))) * (Ψ.eval ℬ' (bOf (ξOf v)) - s')
          < ∑ _v : SHom A B A' ℬ', (0 : ℚ) :=
            Finset.sum_lt_sum
              (fun v _ => mul_nonpos_of_nonneg_of_nonpos (hμ_nn v)
                (by linarith [hreject (bOf (ξOf v))]))
              ⟨v₀, Finset.mem_univ _,
                mul_neg_of_pos_of_neg hv₀ (by linarith [hreject (bOf (ξOf v₀))])⟩
        _ = 0 := by simp
    linarith
  have hT_pos : 0 < T := by
    by_contra hle0
    have hT_nn : 0 ≤ T := by
      dsimp only [T, totalWeightLP]
      refine Finset.sum_nonneg fun ψ _ =>
        mul_nonneg ?_ (Finset.sum_nonneg fun idx _ => hW_nn ψ idx)
      unfold qProfile
      have haux : ∀ l : List (PayoffAtom σ' ℕ), (∀ a ∈ l, 0 ≤ a.weight) →
          0 ≤ (l.map fun a => if a.sym = ψ then a.weight else 0).sum := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a as ih =>
          intro hl; simp only [List.map_cons, List.sum_cons]
          have h1 : 0 ≤ if a.sym = ψ then a.weight else 0 := by
            split_ifs <;> [exact hl a List.mem_cons_self; exact le_rfl]
          linarith [ih fun b hb => hl b (List.mem_cons_of_mem _ hb)]
      exact haux Ψ.atoms hnorm.1
    have hT0 : T = 0 := le_antisymm (not_lt.mp hle0) hT_nn
    have hzero_term : ∀ p ∈ Ψ.atoms.zipIdx, ∀ idx : AtomIdx σ σ' A A' p.1.sym,
        p.1.weight * x (.inl ⟨p.1.sym, idx⟩) = 0 := by
      intro p hp idx
      have ha_mem : p.1 ∈ Ψ.atoms := mem_of_mem_zipIdx hp
      have hw_nn : 0 ≤ p.1.weight := hnorm.1 p.1 ha_mem
      have hq_ge : p.1.weight ≤ qProfile Ψ p.1.sym := by
        unfold qProfile
        have hsum_nn : ∀ (l' : List (PayoffAtom σ' ℕ)), (∀ d ∈ l', 0 ≤ d.weight) →
            0 ≤ (l'.map fun b' => if b'.sym = p.1.sym then b'.weight else 0).sum := by
          intro l'; induction l' with
          | nil => intro _; simp
          | cons c cs ihc =>
            intro hl'
            simp only [List.map_cons, List.sum_cons]
            have hc : 0 ≤ if c.sym = p.1.sym then c.weight else 0 := by
              split_ifs <;> [exact hl' c List.mem_cons_self; exact le_rfl]
            linarith [ihc fun d hd => hl' d (List.mem_cons_of_mem _ hd)]
        have haux : ∀ l : List (PayoffAtom σ' ℕ), (∀ b ∈ l, 0 ≤ b.weight) → p.1 ∈ l →
            p.1.weight ≤ (l.map fun b => if b.sym = p.1.sym then b.weight else 0).sum := by
          intro l; induction l with
          | nil => intro _ h; simp at h
          | cons b bs ih =>
            intro hl hmem
            simp only [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hmem with rfl | htail
            · simp only [↓reduceIte]
              have hrest := hsum_nn bs fun d hd => hl d (List.mem_cons_of_mem _ hd)
              linarith
            · have h1 : 0 ≤ if b.sym = p.1.sym then b.weight else 0 := by
                split_ifs <;> [exact hl b List.mem_cons_self; exact le_rfl]
              linarith [ih (fun d hd => hl d (List.mem_cons_of_mem _ hd)) htail]
        exact haux Ψ.atoms hnorm.1 ha_mem
      have hq_nn : ∀ ψ, 0 ≤ qProfile Ψ ψ := fun ψ => by
        unfold qProfile
        have haux : ∀ l : List (PayoffAtom σ' ℕ), (∀ b ∈ l, 0 ≤ b.weight) →
            0 ≤ (l.map fun b => if b.sym = ψ then b.weight else 0).sum := by
          intro l; induction l with
          | nil => intro _; simp
          | cons b bs ih =>
            intro hl; simp only [List.map_cons, List.sum_cons]
            have h1 : 0 ≤ if b.sym = ψ then b.weight else 0 := by
              split_ifs <;> [exact hl b List.mem_cons_self; exact le_rfl]
            linarith [ih fun d hd => hl d (List.mem_cons_of_mem _ hd)]
        exact haux Ψ.atoms hnorm.1
      have hterm0 : qProfile Ψ p.1.sym *
          ∑ idx' : AtomIdx σ σ' A A' p.1.sym, x (.inl ⟨p.1.sym, idx'⟩) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun ψ _ =>
          mul_nonneg (hq_nn ψ) (Finset.sum_nonneg fun idx' _ => hW_nn ψ idx')).mp
          hT0 p.1.sym (Finset.mem_univ _)
      rcases mul_eq_zero.mp hterm0 with hq0 | hsum0
      · have hw0 : p.1.weight = 0 := le_antisymm (hq_ge.trans hq0.le) hw_nn
        rw [hw0, zero_mul]
      · have hW0 : x (.inl ⟨p.1.sym, idx⟩) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun idx' _ => hW_nn p.1.sym idx').mp
            hsum0 idx (Finset.mem_univ _)
        rw [hW0, mul_zero]
    have hlt0 := hsound_of_H (fun _ => Classical.arbitrary B)
    have heq0 : (Ψ.atoms.zipIdx.map fun ⟨a, _⟩ => a.weight *
        ∑ idx : AtomIdx σ σ' A A' a.sym, x (.inl ⟨a.sym, idx⟩) *
          ((if (fun _ => (Classical.arbitrary B : B)) ∈ ℬ.rel idx.1
            then (1 : ℚ) else 0) - s)).sum = 0 := by
      have hlist0 : ∀ p ∈ Ψ.atoms.zipIdx,
          p.1.weight * ∑ idx : AtomIdx σ σ' A A' p.1.sym, x (.inl ⟨p.1.sym, idx⟩) *
            ((if (fun _ => (Classical.arbitrary B : B)) ∈ ℬ.rel idx.1
              then (1 : ℚ) else 0) - s) = 0 := by
        intro p hp
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun idx _ => ?_
        rw [← mul_assoc, hzero_term p hp idx, zero_mul]
      have hrep : (Ψ.atoms.zipIdx.map fun ⟨a, _⟩ => a.weight *
          ∑ idx : AtomIdx σ σ' A A' a.sym, x (.inl ⟨a.sym, idx⟩) *
            ((if (fun _ => (Classical.arbitrary B : B)) ∈ ℬ.rel idx.1
              then (1 : ℚ) else 0) - s)) =
          List.replicate Ψ.atoms.zipIdx.length 0 :=
        List.ext_getElem (by simp) fun i h1 h2 => by
          simp only [List.getElem_map, List.getElem_replicate]
          exact hlist0 _ (List.getElem_mem _)
      rw [hrep, List.sum_replicate, nsmul_zero]
    linarith
  have hnotle : ¬ totalWeightLP Ψ x ≤ 0 := not_le.mpr hT_pos
  unfold buildReduced at hnorm_out ⊢
  dsimp only at hnorm_out ⊢
  simp only [hnotle, ↓reduceIte] at hnorm_out ⊢
  refine ⟨hnorm_out, fun H => ?_⟩
  have hlt := hsound_of_H H
  have hsub : ((PayoffFormula.mk (Ψ.atoms.zipIdx.flatMap fun ⟨a, j⟩ =>
        (finList (AtomIdx σ σ' A A' a.sym)).map fun ⟨φ, tup⟩ =>
          ⟨a.weight * x (.inl ⟨a.sym, φ, tup⟩) / T, φ,
            fun r => gadgetVar σ' A A' j a.sym a.scope (tup r)⟩)).eval ℬ H - s) * T =
      (Ψ.atoms.zipIdx.map fun ⟨a, j⟩ => a.weight *
        ∑ idx : AtomIdx σ σ' A A' a.sym, x (.inl ⟨a.sym, idx⟩) *
          ((if (fun r => H (gadgetVar σ' A A' j a.sym a.scope (idx.2 r))) ∈ ℬ.rel idx.1
            then (1 : ℚ) else 0) - s)).sum := by
    have heval_mul :
        (PayoffFormula.mk (Ψ.atoms.zipIdx.flatMap fun ⟨a, j⟩ =>
          (finList (AtomIdx σ σ' A A' a.sym)).map fun ⟨φ, tup⟩ =>
            ⟨a.weight * x (.inl ⟨a.sym, φ, tup⟩) / T, φ,
              fun r => gadgetVar σ' A A' j a.sym a.scope (tup r)⟩)).eval ℬ H * T =
        (Ψ.atoms.zipIdx.map fun ⟨a, j⟩ => a.weight *
          ∑ idx : AtomIdx σ σ' A A' a.sym, x (.inl ⟨a.sym, idx⟩) *
            if (fun r => H (gadgetVar σ' A A' j a.sym a.scope (idx.2 r))) ∈ ℬ.rel idx.1
            then (1 : ℚ) else 0).sum := by
      rw [PayoffFormula.eval_eq_sum]
      dsimp only
      simp only [List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
      have hmul_sum : ∀ l : List ℚ, l.sum * T = (l.map (· * T)).sum := by
        intro l; induction l with | nil => simp | cons y ys ih => simp [add_mul, ih]
      rw [hmul_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun ⟨a, j⟩ _ => ?_
      dsimp only [Function.comp_def]
      rw [sum_map_finList_eq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      split_ifs
      · field_simp [hT_pos.ne']
      · simp
    have hT_eq : s * T =
        (Ψ.atoms.zipIdx.map fun ⟨a, _⟩ => a.weight *
          ∑ idx : AtomIdx σ σ' A A' a.sym, x (.inl ⟨a.sym, idx⟩) * s).sum := by
      have hdrop : (Ψ.atoms.zipIdx.map fun ⟨a, _⟩ => a.weight *
          ∑ idx : AtomIdx σ σ' A A' a.sym, x (.inl ⟨a.sym, idx⟩) * s) =
          Ψ.atoms.map fun a => a.weight *
            ∑ idx : AtomIdx σ σ' A A' a.sym, x (.inl ⟨a.sym, idx⟩) * s := by
        conv_rhs => rw [← list_map_fst_zipIdx Ψ.atoms, List.map_map]
        rfl
      rw [hdrop, sum_by_sym Ψ (fun ψ => ∑ idx : AtomIdx σ σ' A A' ψ, x (.inl ⟨ψ, idx⟩) * s)]
      dsimp only [T, totalWeightLP]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      rw [← Finset.sum_mul]; ring
    rw [sub_mul, heval_mul, hT_eq]
    have hdiff : ∀ l : List (PayoffAtom σ' ℕ × ℕ),
        (l.map fun ⟨a, j⟩ => a.weight *
          ∑ idx : AtomIdx σ σ' A A' a.sym, x (.inl ⟨a.sym, idx⟩) *
            if (fun r => H (gadgetVar σ' A A' j a.sym a.scope (idx.2 r))) ∈ ℬ.rel idx.1
            then (1 : ℚ) else 0).sum -
        (l.map fun ⟨a, _⟩ => a.weight *
          ∑ idx : AtomIdx σ σ' A A' a.sym, x (.inl ⟨a.sym, idx⟩) * s).sum =
        (l.map fun ⟨a, j⟩ => a.weight *
          ∑ idx : AtomIdx σ σ' A A' a.sym, x (.inl ⟨a.sym, idx⟩) *
            ((if (fun r => H (gadgetVar σ' A A' j a.sym a.scope (idx.2 r))) ∈ ℬ.rel idx.1
              then (1 : ℚ) else 0) - s)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 : p.1.weight * (∑ idx : AtomIdx σ σ' A A' p.1.sym, x (.inl ⟨p.1.sym, idx⟩) *
              if (fun r => H (gadgetVar σ' A A' p.2 p.1.sym p.1.scope (idx.2 r))) ∈ ℬ.rel idx.1
              then (1 : ℚ) else 0) -
            p.1.weight * (∑ idx : AtomIdx σ σ' A A' p.1.sym, x (.inl ⟨p.1.sym, idx⟩) * s) =
            p.1.weight * ∑ idx : AtomIdx σ σ' A A' p.1.sym, x (.inl ⟨p.1.sym, idx⟩) *
              ((if (fun r => H (gadgetVar σ' A A' p.2 p.1.sym p.1.scope (idx.2 r))) ∈ ℬ.rel idx.1
                then (1 : ℚ) else 0) - s) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]
        linarith
    exact hdiff Ψ.atoms.zipIdx
  nlinarith

end ReductionHelpers

/-- if `MaxPCSP(𝒜, ℬ, c, s)` has both a yes-instance and a no-instance and there is a valued minion
homomorphism `Plu(𝒜, ℬ, c, s) → Plu(𝒜', ℬ', c', s')`, then `MaxPCSP(𝒜', ℬ', c', s')` reduces in
polynomial time to `MaxPCSP(𝒜, ℬ, c, s)`. -/
theorem polyTimeReducible_maxPCSP_of_valuedMinionHom {σ σ' : RelSignature} {A B A' B' : Type}
    [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    [Finite A'] [Nonempty A'] [Finite B'] [Nonempty B']
    {𝒜 : RelStructure σ A} {ℬ : RelStructure σ B} {c s : ℚ}
    {hT₁ : IsMaxPCSPTemplate 𝒜 ℬ c s}
    {𝒜' : RelStructure σ' A'} {ℬ' : RelStructure σ' B'} {c' s' : ℚ}
    {hT₂ : IsMaxPCSPTemplate 𝒜' ℬ' c' s'}
    (hno₁ : (maxPCSP 𝒜 ℬ c s hT₁).no.Nonempty)
    (hyes₁ : (maxPCSP 𝒜 ℬ c s hT₁).yes.Nonempty)
    (Ξ : ValuedMinionHom (Plu 𝒜 ℬ c s) (Plu 𝒜' ℬ' c' s')) :
    PromiseProblem.PolyTimeReducible (encPayoffFormula σ') (encPayoffFormula σ)
      (maxPCSP 𝒜' ℬ' c' s' hT₂) (maxPCSP 𝒜 ℬ c s hT₁) := by
  classical
  have _ : Fintype A := Fintype.ofFinite A
  have _ : Fintype B := Fintype.ofFinite B
  have _ : Fintype A' := Fintype.ofFinite A'
  have _ : Fintype B' := Fintype.ofFinite B'
  obtain ⟨Φ_yes, hΦ_yes⟩ := hyes₁
  let VarT := Var σ A B A' ℬ'
  let RowT := Row σ A B A' ℬ'
  let nVar : ℕ := Fintype.card VarT
  let nRow : ℕ := Fintype.card RowT
  let eVar : VarT ≃ Fin nVar := Fintype.equivFin VarT
  let eRow : RowT ≃ Fin nRow := Fintype.equivFin RowT
  let solOf (Ψ : PayoffFormula σ' ℕ) : VarT → ℚ := fun v =>
    solveLP nRow nVar
      (fun r c_ => matLP 𝒜 ℬ c s 𝒜' ℬ' c' (qProfile Ψ) (eRow.symm r) (eVar.symm c_))
      (fun r => rhsLP σ A B A' ℬ' s' (eRow.symm r))
      (eVar v)
  let reduceΨ (Ψ : PayoffFormula σ' ℕ) : PayoffFormula σ ℕ :=
    buildReduced Φ_yes Ψ (solOf Ψ)
  have hpoly_red : ComputableInPolyTime reduceΨ (encPayoffFormula σ') (encPayoffFormula σ) := by
    have hatoms : ComputableInPolyTime (fun Ψ : PayoffFormula σ' ℕ => Ψ.atoms)
        (encPayoffFormula σ') (encList (encPayoffAtom σ')) := .of_eq fun _ => rfl
    have hatom_tuple : ComputableInPolyTime
        (fun a : PayoffAtom σ' ℕ => (a.weight, a.sym, (finList (σ'.Arity a.sym)).map a.scope))
        (encPayoffAtom σ') (encPair encRat (encPair (encFinite σ'.Sym) (encList encNat))) :=
      .of_eq fun _ => rfl
    have hatom_w : ComputableInPolyTime (fun a : PayoffAtom σ' ℕ => a.weight)
        (encPayoffAtom σ') encRat := hatom_tuple.fst'
    have hatom_sym : ComputableInPolyTime (fun a : PayoffAtom σ' ℕ => a.sym)
        (encPayoffAtom σ') (encFinite σ'.Sym) := hatom_tuple.snd'.fst'
    have hatom_sc : ComputableInPolyTime
        (fun a : PayoffAtom σ' ℕ => (finList (σ'.Arity a.sym)).map a.scope)
        (encPayoffAtom σ') (encList encNat) := hatom_tuple.snd'.snd'
    have hqOf : ∀ ψ : σ'.Sym, ComputableInPolyTime (fun Ψ => qProfile Ψ ψ)
        (encPayoffFormula σ') encRat := by
      intro ψ
      have hisψ : ComputableInPolyTime (fun s : σ'.Sym => decide (s = ψ))
          (encFinite σ'.Sym) encBool := .of_finite _
      have hterm : ComputableInPolyTime
          (fun a : PayoffAtom σ' ℕ => if a.sym = ψ then a.weight else 0)
          (encPayoffAtom σ') encRat :=
        ComputableInPolyTime.ite_decide (hisψ.comp' hatom_sym) hatom_w (.const 0)
      exact isPolyTime_list_rat_sum.comp'
        (ComputableInPolyTime.mapWithInput hatoms (hterm.comp' (.snd _ _)))
    have hmat_poly : ComputableInPolyTime
        (fun Ψ => fun (r : Fin nRow) (c_ : Fin nVar) =>
          matLP 𝒜 ℬ c s 𝒜' ℬ' c' (qProfile Ψ) (eRow.symm r) (eVar.symm c_))
        (encPayoffFormula σ') (encFinMat nRow nVar) := by
      refine isPolyTime_finMat_mk fun r c_ => ?_
      cases hr : eRow.symm r with
      | inl _ => exact .const _
      | inr r1 =>
        cases r1 with
        | inl _ => exact .const _
        | inr r2 =>
          cases r2 with
          | inl _ => exact .const _
          | inr r3 =>
            cases r3 with
            | inl b => cases b <;> exact .const _
            | inr r4 =>
              cases r4 with
              | inl _ => exact .const _
              | inr r5 =>
                cases r5 with
                | inl _ => exact .const _
                | inr b =>
                  cases b
                  · cases hc : eVar.symm c_ with
                    | inr c1 =>
                      cases c1 with
                      | inr c2 =>
                        cases c2 with
                        | inr c3 =>
                          cases c3 with
                          | inl ψ => exact hqOf ψ
                          | inr _ => exact .const 0
                        | inl _ => exact .const 0
                      | inl _ => exact .const 0
                    | inl _ => exact .const 0
                  · cases hc : eVar.symm c_ with
                    | inr c1 =>
                      cases c1 with
                      | inr c2 =>
                        cases c2 with
                        | inl ψ => exact ComputableInPolyTime.rat_neg' (hqOf ψ)
                        | inr _ => exact .const 0
                      | inl _ => exact .const 0
                    | inl _ => exact .const 0
    have hsol_vec : ComputableInPolyTime
        (fun Ψ => solveLP nRow nVar
          (fun r c_ => matLP 𝒜 ℬ c s 𝒜' ℬ' c' (qProfile Ψ) (eRow.symm r) (eVar.symm c_))
          (fun r => rhsLP σ A B A' ℬ' s' (eRow.symm r)))
        (encPayoffFormula σ') (encFinVec nVar) :=
      (isPolyTime_solveLP nRow nVar).comp'
        (hmat_poly.prod (.const fun r => rhsLP σ A B A' ℬ' s' (eRow.symm r)))
    have hsolOf : ∀ v : VarT, ComputableInPolyTime (fun Ψ => solOf Ψ v)
        (encPayoffFormula σ') encRat := fun v =>
      (isPolyTime_finVec_apply (eVar v)).comp' hsol_vec
    have htotalW_inner : ∀ ψ : σ'.Sym,
        ComputableInPolyTime
          (fun Ψ => ∑ idx : AtomIdx σ σ' A A' ψ, solOf Ψ (.inl ⟨ψ, idx⟩))
          (encPayoffFormula σ') encRat := fun ψ =>
      isPolyTime_finset_rat_sum Finset.univ fun idx _ => hsolOf (.inl ⟨ψ, idx⟩)
    have htotalW : ComputableInPolyTime (fun Ψ => totalWeightLP Ψ (solOf Ψ))
        (encPayoffFormula σ') encRat :=
      isPolyTime_finset_rat_sum Finset.univ fun ψ _ =>
        ComputableInPolyTime.rat_mul' (hqOf ψ) (htotalW_inner ψ)
    let encPairIn := encPair (encPayoffFormula σ') (encPair (encPayoffAtom σ') encUnary)
    have hzip : ComputableInPolyTime (fun Ψ : PayoffFormula σ' ℕ => Ψ.atoms.zipIdx)
        (encPayoffFormula σ') (encList (encPair (encPayoffAtom σ') encUnary)) :=
      (ComputableInPolyTime.zipIdx (encPayoffAtom σ')).comp' hatoms
    have hmkAtom : ∀ (φ : σ.Sym) (wF : PayoffFormula σ' ℕ × (PayoffAtom σ' ℕ × ℕ) → ℚ)
        (scF : σ.Arity φ → PayoffFormula σ' ℕ × (PayoffAtom σ' ℕ × ℕ) → ℕ),
        ComputableInPolyTime wF encPairIn encRat →
        (∀ r, ComputableInPolyTime (scF r) encPairIn encNat) →
        ComputableInPolyTime
          (fun p => PayoffAtom.mk (wF p) φ (fun r => scF r p))
          encPairIn (encPayoffAtom σ) := by
      intro φ wF scF hw hsc
      have hscList : ComputableInPolyTime
          (fun p => (finList (σ.Arity φ)).map fun r => scF r p)
          encPairIn (encList encNat) :=
        ComputableInPolyTime.mapConst (finList (σ.Arity φ)) (fun r _ => hsc r)
      exact (hw.prod ((ComputableInPolyTime.const φ).prod hscList)).of_enc_eq fun _ => rfl
    have hgadgetVar_poly : ∀ (ψ : σ'.Sym) (F : Z σ' A A' ψ),
        ComputableInPolyTime
          (fun p : PayoffFormula σ' ℕ × (PayoffAtom σ' ℕ × ℕ) =>
            let j := p.2.2
            let scList := (finList (σ'.Arity p.2.1.sym)).map p.2.1.scope
            if h : ∃ a : A, ∀ x : Fin (N σ' A' ψ), F x = a then
              3 * (Fintype.equivFin A h.choose).val
            else
              match singleCoord σ' A A' ψ F with
              | some (i, f) =>
                if hf : isConstFn f then 3 * (Fintype.equivFin A hf.choose).val
                else 3 * (KShared A A' * scList.getD (Fintype.equivFin (σ'.Arity ψ) i).val 0 +
                  (Fintype.equivFin (A' → A) f).val) + 1
              | none =>
                3 * (KPriv σ' A A' * j + (Fintype.equivFin (Z σ' A A' ψ) F).val) + 2)
          encPairIn encNat := by
      intro ψ F
      by_cases hc : ∃ a : A, ∀ x : Fin (N σ' A' ψ), F x = a
      · simp only [hc, ↓reduceDIte]; exact ComputableInPolyTime.const _
      · simp only [hc, ↓reduceDIte]
        cases hsc : singleCoord σ' A A' ψ F with
        | none =>
          have hj : ComputableInPolyTime
              (fun p : PayoffFormula σ' ℕ × (PayoffAtom σ' ℕ × ℕ) => p.2.2) encPairIn encNat :=
            ComputableInPolyTime.unary_to_binary.comp'
              ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd _ _))
          exact ComputableInPolyTime.binary_add'
            (ComputableInPolyTime.binary_mul.comp'
              ((ComputableInPolyTime.const 3).prod
                (ComputableInPolyTime.binary_add'
                  (ComputableInPolyTime.binary_mul.comp'
                    ((ComputableInPolyTime.const (KPriv σ' A A')).prod hj))
                  (ComputableInPolyTime.const (Fintype.equivFin (Z σ' A A' ψ) F).val))))
            (ComputableInPolyTime.const 2)
        | some pif =>
          rcases pif with ⟨i, f⟩
          by_cases hf : isConstFn f
          · simp only [hf, ↓reduceDIte]; exact ComputableInPolyTime.const _
          · simp only [hf, ↓reduceDIte]
            have hscL : ComputableInPolyTime
                (fun p : PayoffFormula σ' ℕ × (PayoffAtom σ' ℕ × ℕ) =>
                  (finList (σ'.Arity p.2.1.sym)).map p.2.1.scope)
                encPairIn (encList encNat) :=
              hatom_sc.comp' ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.snd _ _))
            have hget : ComputableInPolyTime
                (fun p : PayoffFormula σ' ℕ × (PayoffAtom σ' ℕ × ℕ) =>
                  ((finList (σ'.Arity p.2.1.sym)).map p.2.1.scope).getD
                    (Fintype.equivFin (σ'.Arity ψ) i).val 0)
                encPairIn encNat :=
              ComputableInPolyTime.listGetDWithInput hscL
                (ComputableInPolyTime.const (Fintype.equivFin (σ'.Arity ψ) i).val) 0
            exact ComputableInPolyTime.binary_add'
              (ComputableInPolyTime.binary_mul.comp'
                ((ComputableInPolyTime.const 3).prod
                  (ComputableInPolyTime.binary_add'
                    (ComputableInPolyTime.binary_mul.comp'
                      ((ComputableInPolyTime.const (KShared A A')).prod hget))
                    (ComputableInPolyTime.const (Fintype.equivFin (A' → A) f).val))))
              (ComputableInPolyTime.const 1)
    have hperAtom : ComputableInPolyTime
        (fun p : PayoffFormula σ' ℕ × (PayoffAtom σ' ℕ × ℕ) =>
          (finList (AtomIdx σ σ' A A' p.2.1.sym)).map fun ⟨φ, tup⟩ =>
            PayoffAtom.mk
              (p.2.1.weight * solOf p.1 (.inl ⟨p.2.1.sym, φ, tup⟩) /
                totalWeightLP p.1 (solOf p.1)) φ
              (fun r => gadgetVar σ' A A' p.2.2 p.2.1.sym p.2.1.scope (tup r)))
        encPairIn (encList (encPayoffAtom σ)) := by
      let expandFor (ψ : σ'.Sym) (p : PayoffFormula σ' ℕ × (PayoffAtom σ' ℕ × ℕ)) :
          List (PayoffAtom σ ℕ) :=
        (finList (AtomIdx σ σ' A A' ψ)).map fun ⟨φ, tup⟩ =>
          PayoffAtom.mk
            (p.2.1.weight * solOf p.1 (.inl ⟨ψ, φ, tup⟩) / totalWeightLP p.1 (solOf p.1)) φ
            (fun r =>
              let j := p.2.2
              let scList := (finList (σ'.Arity p.2.1.sym)).map p.2.1.scope
              if h : ∃ a : A, ∀ x : Fin (N σ' A' ψ), tup r x = a then
                3 * (Fintype.equivFin A h.choose).val
              else
                match singleCoord σ' A A' ψ (tup r) with
                | some (i, f) =>
                  if hf : isConstFn f then 3 * (Fintype.equivFin A hf.choose).val
                  else 3 * (KShared A A' * scList.getD (Fintype.equivFin (σ'.Arity ψ) i).val 0 +
                    (Fintype.equivFin (A' → A) f).val) + 1
                | none =>
                  3 * (KPriv σ' A A' * j + (Fintype.equivFin (Z σ' A A' ψ) (tup r)).val) + 2)
      have hexpandFor_poly : ∀ ψ : σ'.Sym,
          ComputableInPolyTime (expandFor ψ) encPairIn (encList (encPayoffAtom σ)) := fun ψ =>
        ComputableInPolyTime.mapConst (finList (AtomIdx σ σ' A A' ψ)) fun ⟨φ, tup⟩ _ =>
          hmkAtom φ
            (fun p =>
              p.2.1.weight * solOf p.1 (.inl ⟨ψ, φ, tup⟩) / totalWeightLP p.1 (solOf p.1))
            (fun r p =>
              let j := p.2.2
              let scList := (finList (σ'.Arity p.2.1.sym)).map p.2.1.scope
              if h : ∃ a : A, ∀ x : Fin (N σ' A' ψ), tup r x = a then
                3 * (Fintype.equivFin A h.choose).val
              else
                match singleCoord σ' A A' ψ (tup r) with
                | some (i, f) =>
                  if hf : isConstFn f then 3 * (Fintype.equivFin A hf.choose).val
                  else 3 * (KShared A A' * scList.getD (Fintype.equivFin (σ'.Arity ψ) i).val 0 +
                    (Fintype.equivFin (A' → A) f).val) + 1
                | none =>
                  3 * (KPriv σ' A A' * j + (Fintype.equivFin (Z σ' A A' ψ) (tup r)).val) + 2)
            (ComputableInPolyTime.rat_div'
              (ComputableInPolyTime.rat_mul'
                (hatom_w.comp'
                  ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.snd _ _)))
                ((hsolOf (.inl ⟨ψ, φ, tup⟩)).comp' (ComputableInPolyTime.fst _ _)))
              (htotalW.comp' (ComputableInPolyTime.fst _ _)))
            (fun r => hgadgetVar_poly ψ (tup r))
      have hdispatch : ∀ (ls : List σ'.Sym),
          ComputableInPolyTime
            (fun p : PayoffFormula σ' ℕ × (PayoffAtom σ' ℕ × ℕ) =>
              ls.foldr (fun ψ acc => if p.2.1.sym = ψ then expandFor ψ p else acc) [])
            encPairIn (encList (encPayoffAtom σ)) := by
        intro ls
        induction ls with
        | nil => exact ComputableInPolyTime.const []
        | cons ψ rest ih =>
          have hisψ : ComputableInPolyTime
              (fun p : PayoffFormula σ' ℕ × (PayoffAtom σ' ℕ × ℕ) => decide (p.2.1.sym = ψ))
              encPairIn encBool :=
            ((ComputableInPolyTime.of_finite fun s : σ'.Sym => decide (s = ψ)).comp'
              hatom_sym).comp'
                ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.snd _ _))
          exact ComputableInPolyTime.ite_decide hisψ (hexpandFor_poly ψ) ih
      refine (hdispatch (finList σ'.Sym)).of_enc_eq fun p =>
        congrArg (encList (encPayoffAtom σ)) ?_
      have hfold_eq : ∀ (ls : List σ'.Sym), p.2.1.sym ∈ ls →
          ls.foldr (fun ψ acc => if p.2.1.sym = ψ then expandFor ψ p else acc) [] =
          expandFor p.2.1.sym p := by
        intro ls hmem
        induction ls with
        | nil => simp at hmem
        | cons ψ rest ih =>
          simp only [List.foldr_cons]
          by_cases h : p.2.1.sym = ψ
          · simp [h]
          · simp only [h, ↓reduceIte]
            rcases List.mem_cons.mp hmem with rfl | hrest
            · exact (h rfl).elim
            · exact ih hrest
      have hmem_sym : p.2.1.sym ∈ finList σ'.Sym :=
        List.mem_map.mpr ⟨Fintype.equivFin σ'.Sym p.2.1.sym, List.mem_finRange _, by simp⟩
      rw [hfold_eq (finList σ'.Sym) hmem_sym]
      dsimp only [expandFor]
      refine (List.map_congr_left fun ⟨φ, tup⟩ _ => ?_).symm
      congr 1
      funext r
      unfold gadgetVar sharedVar
      by_cases hc : ∃ a : A, ∀ x : Fin (N σ' A' p.2.1.sym), tup r x = a
      · simp [hc]
      · simp only [hc, ↓reduceDIte]
        cases singleCoord σ' A A' p.2.1.sym (tup r) with
        | none => rfl
        | some pif =>
          rcases pif with ⟨i, f⟩
          by_cases hf : isConstFn f
          · simp [hf]
          · simp only [hf, ↓reduceDIte]
            have hget : ((finList (σ'.Arity p.2.1.sym)).map p.2.1.scope).getD
                (Fintype.equivFin (σ'.Arity p.2.1.sym) i).val 0 = p.2.1.scope i := by
              simp [finList_eq_map_finRange, List.getD_eq_getElem?_getD,
                (Fintype.equivFin (σ'.Arity p.2.1.sym) i).isLt]
            rw [hget]
    have hflat : ComputableInPolyTime
        (fun Ψ : PayoffFormula σ' ℕ =>
          PayoffFormula.mk (Ψ.atoms.zipIdx.flatMap fun ⟨a, j⟩ =>
            (finList (AtomIdx σ σ' A A' a.sym)).map fun ⟨φ, tup⟩ =>
              PayoffAtom.mk
                (a.weight * solOf Ψ (.inl ⟨a.sym, φ, tup⟩) / totalWeightLP Ψ (solOf Ψ)) φ
                (fun r => gadgetVar σ' A A' j a.sym a.scope (tup r))))
        (encPayoffFormula σ') (encPayoffFormula σ) :=
      (ComputableInPolyTime.flatMapWithInput hzip hperAtom).of_enc_eq fun _ => rfl
    exact ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.rat_le' htotalW (.const 0)) (.const Φ_yes) hflat
  have hsol_sat : ∀ Ψ : PayoffFormula σ' ℕ, Ψ.IsNormalized →
      ∀ r : RowT, ∑ x : VarT, matLP 𝒜 ℬ c s 𝒜' ℬ' c' (qProfile Ψ) r x * solOf Ψ x ≤
        rhsLP σ A B A' ℬ' s' r := by
    intro Ψ ⟨hnn, htot⟩ r
    have hq_nn : ∀ ψ, 0 ≤ qProfile Ψ ψ := fun ψ => by
      unfold qProfile
      have haux : ∀ l : List (PayoffAtom σ' ℕ), (∀ a ∈ l, 0 ≤ a.weight) →
          0 ≤ (l.map fun a => if a.sym = ψ then a.weight else 0).sum := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons a as ih =>
          intro hl
          simp only [List.map_cons, List.sum_cons]
          have h1 : 0 ≤ if a.sym = ψ then a.weight else 0 := by
            split_ifs <;> [exact hl a List.mem_cons_self; exact le_rfl]
          linarith [ih fun b hb => hl b (List.mem_cons_of_mem _ hb)]
      exact haux Ψ.atoms hnn
    have hq_sum : ∑ ψ : σ'.Sym, qProfile Ψ ψ = 1 := by
      have haux : ∀ l : List (PayoffAtom σ' ℕ),
          ∑ ψ : σ'.Sym, (l.map fun a => if a.sym = ψ then a.weight else 0).sum =
          (l.map PayoffAtom.weight).sum := by
        intro l
        induction l with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
          simp
      rw [← htot]; exact haux Ψ.atoms
    obtain ⟨x_ex, hx_ex⟩ := lp_feasible (𝒜 := 𝒜) (ℬ := ℬ) (𝒜' := 𝒜') (ℬ' := ℬ')
      hno₁ Ξ (qProfile Ψ) hq_nn hq_sum
    have hfin_ex : ∃ x : Fin nVar → ℚ, ∀ i : Fin nRow,
        ∑ j : Fin nVar, matLP 𝒜 ℬ c s 𝒜' ℬ' c' (qProfile Ψ) (eRow.symm i) (eVar.symm j) * x j ≤
          rhsLP σ A B A' ℬ' s' (eRow.symm i) := by
      refine ⟨fun j => x_ex (eVar.symm j), fun i => ?_⟩
      rw [Fintype.sum_equiv eVar.symm _
        (fun v => matLP 𝒜 ℬ c s 𝒜' ℬ' c' (qProfile Ψ) (eRow.symm i) v * x_ex v) (fun _ => rfl)]
      exact hx_ex (eRow.symm i)
    have hfin := solveLP_sound nRow nVar
      (fun i j => matLP 𝒜 ℬ c s 𝒜' ℬ' c' (qProfile Ψ) (eRow.symm i) (eVar.symm j))
      (fun i => rhsLP σ A B A' ℬ' s' (eRow.symm i)) hfin_ex (eRow r)
    rw [Equiv.symm_apply_apply] at hfin
    have hsum_eq : ∑ x : VarT, matLP 𝒜 ℬ c s 𝒜' ℬ' c' (qProfile Ψ) r x * solOf Ψ x =
        ∑ j : Fin nVar, matLP 𝒜 ℬ c s 𝒜' ℬ' c' (qProfile Ψ) r (eVar.symm j) *
          solveLP nRow nVar
            (fun i j => matLP 𝒜 ℬ c s 𝒜' ℬ' c' (qProfile Ψ) (eRow.symm i) (eVar.symm j))
            (fun i => rhsLP σ A B A' ℬ' s' (eRow.symm i)) j :=
      Fintype.sum_equiv eVar _ _ fun v => by
        dsimp only [solOf]
        rw [Equiv.symm_apply_apply]
    rw [hsum_eq]
    exact hfin
  refine ⟨reduceΨ, hpoly_red, ?_, ?_⟩
  · intro Ψ ⟨hnorm, h', hh'⟩
    exact buildReduced_completeness hΦ_yes hnorm hh' (unpack_lp (hsol_sat Ψ hnorm))
  · intro Ψ ⟨hnorm, hreject⟩
    exact buildReduced_soundness hΦ_yes.1 hnorm hreject (unpack_lp (hsol_sat Ψ hnorm))

/-- **Boundary counterexample for `polyTimeReducible_maxPCSP_of_valuedMinionHom`**:
there exist finite Max-PCSP templates `(𝒜, ℬ, 1/2, 1/2)` and `(𝒜', ℬ', 1/2, 1/2)` with
`(maxPCSP 𝒜 ℬ 1/2 1/2).no.Nonempty` and a valued minion homomorphism
`Plu(𝒜, ℬ, 1/2, 1/2) → Plu(𝒜', ℬ', 1/2, 1/2)` (e.g., empty target relations and unary
full relations), yet no Karp reduction `MaxPCSP(𝒜', ℬ', 1/2, 1/2) ≤_p MaxPCSP(𝒜, ℬ, 1/2, 1/2)`
exists because `(maxPCSP 𝒜 ℬ 1/2 1/2).yes = ∅` while `(maxPCSP 𝒜' ℬ' 1/2 1/2).yes.Nonempty`.
This confirms that `hyes₁ : (maxPCSP 𝒜 ℬ c s).yes.Nonempty` is necessary for a Karp reduction. -/
theorem not_polyTimeReducible_maxPCSP_of_yes_empty :
    let σ : RelSignature := ⟨Unit, fun _ => Unit⟩
    let 𝒜 : RelStructure σ Unit := ⟨fun _ => ∅⟩
    let ℬ : RelStructure σ Unit := ⟨fun _ => ∅⟩
    let 𝒜' : RelStructure σ Unit := ⟨fun _ => Set.univ⟩
    let ℬ' : RelStructure σ Unit := ⟨fun _ => Set.univ⟩
    ∃ (hT₁ : IsMaxPCSPTemplate 𝒜 ℬ (1 / 2) (1 / 2))
      (hT₂ : IsMaxPCSPTemplate 𝒜' ℬ' (1 / 2) (1 / 2)),
      (maxPCSP 𝒜 ℬ (1 / 2) (1 / 2) hT₁).no.Nonempty ∧
      Nonempty (ValuedMinionHom (Plu 𝒜 ℬ (1 / 2) (1 / 2)) (Plu 𝒜' ℬ' (1 / 2) (1 / 2))) ∧
      ¬ PromiseProblem.PolyTimeReducible (encPayoffFormula σ) (encPayoffFormula σ)
          (maxPCSP 𝒜' ℬ' (1 / 2) (1 / 2) hT₂) (maxPCSP 𝒜 ℬ (1 / 2) (1 / 2) hT₁) := by
  classical
  let σ : RelSignature := ⟨Unit, fun _ => Unit⟩
  let 𝒜 : RelStructure σ Unit := ⟨fun _ => ∅⟩
  let ℬ : RelStructure σ Unit := ⟨fun _ => ∅⟩
  let 𝒜' : RelStructure σ Unit := ⟨fun _ => Set.univ⟩
  let ℬ' : RelStructure σ Unit := ⟨fun _ => Set.univ⟩
  have heval0 : ∀ (Φ : PayoffFormula σ ℕ) (h : ℕ → Unit), Φ.eval 𝒜 h = 0 := by
    intro ⟨atoms⟩ h
    rw [PayoffFormula.eval_eq_sum]
    induction atoms with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, 𝒜, Set.mem_empty_iff_false, ↓reduceIte,
        zero_add] at ih ⊢
      exact ih
  have hT₁ : IsMaxPCSPTemplate 𝒜 ℬ (1 / 2) (1 / 2) := fun Φ _ ⟨h, hh⟩ => by
    rw [heval0] at hh; norm_num at hh
  have hT₂ : IsMaxPCSPTemplate 𝒜' ℬ' (1 / 2) (1 / 2) := fun _ _ ⟨h, hh⟩ => ⟨h, hh⟩
  let Φ₀ : PayoffFormula σ ℕ := ⟨[⟨1, (), fun _ => 0⟩]⟩
  have hΦ₀_norm : Φ₀.IsNormalized := ⟨fun a ha => by
    simp only [Φ₀, List.mem_singleton] at ha; rw [ha]; norm_num, by
    simp [Φ₀, PayoffFormula.totalWeight_eq_sum]⟩
  refine ⟨hT₁, hT₂,
    ⟨Φ₀, hΦ₀_norm, fun h => by rw [show Φ₀.eval ℬ h = 0 from heval0 Φ₀ h]; norm_num⟩, ?_, ?_⟩
  · let idHom : MinionHom (fullMinion Unit Unit) (fullMinion Unit Unit) :=
      { toFun := fun _ f => f, map_minor := fun _ _ => rfl }
    refine ⟨⟨⟨{idHom}, fun x => if x = idHom then 1 else 0, fun _ => by split_ifs <;> norm_num,
      fun x hx => by simp at hx; simp [hx], by simp⟩, fun {k ns Ωs} _ => ?_⟩⟩
    refine ⟨0, fun j => ⟨le_rfl, fun φ M => ?_⟩⟩
    simp only [Rat.cast_zero, zero_mul, ge_iff_le, sub_nonneg, Set.mem_univ, ↓reduceIte,
      FinProbDist.expect_const]
    norm_num
  · rintro ⟨red, _, hyes, _⟩
    have hΦ₀_yes : Φ₀ ∈ (maxPCSP 𝒜' ℬ' (1 / 2) (1 / 2) hT₂).yes := by
      refine ⟨hΦ₀_norm, fun _ => (), ?_⟩
      simp [Φ₀, PayoffFormula.eval_eq_sum, 𝒜']
      norm_num
    obtain ⟨_, h, hh⟩ := hyes hΦ₀_yes
    rw [heval0] at hh
    norm_num at hh

end CslibFrontier.Computability.MaxPCSP
