module

public import CslibFrontier.Computability.Circuit.Boolean.ConstDepthReduction
public import CslibFrontier.Computability.Circuit.Boolean.Barrington
public import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# General Barrington's Theorem for Finite Non-Solvable Groups

Generalizes Barrington's theorem from `A₅` and `S₅` to arbitrary finite non-solvable groups:

1. Unfolding any fan-in-2 De Morgan circuit of depth `d` to a De Morgan `Formula` of
   `depthWith binaryCost ≤ d` (`programToFormula`, `Circuit.exists_formula_depthWith_le`).
2. Extracting a nontrivial finite perfect subgroup `H = [H, H] ≤ G` from the derived series of
   any finite non-solvable group `G`, and showing every element of `H` is a product of `|H|`
   commutators in `H` (`exists_perfect_subgroup_commutator_prod`).
3. Generalized commutator-product Barrington induction: every De Morgan formula of depth `d` is
   `g`-computed (for any `g ∈ H`) by a `MonoidProgram` over `G` of length at most `(4 * |H|) ^ d`
   (`exists_monoidProgram_computes_of_commutator_prod`).
4. Constant-depth `NC1`-hardness of the word problem `{ w : List G | w.prod = g }` for any
   finite non-solvable group `G` (`wordProblem_NC1_hard_of_not_isSolvable`).

## Main definitions

* `groupWordLang`: word problem `{ w : List M | w.prod = g }` of a monoid element `g`
* `programToFormula`: unfolding a fan-in-2 De Morgan program wire to a De Morgan `Formula`

## Main results

* `Circuit.exists_formula_depthWith_le`
* `exists_perfect_subgroup_commutator_prod`
* `exists_monoidProgram_computes_of_commutator_prod`
* `wordProblem_NC1_hard_of_not_isSolvable`
-/

public section

namespace CslibFrontier.Computability.Circuit.Boolean

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.BranchingPrograms
open scoped commutatorElement

/-- The word problem language for a monoid element `g : M`: `{ w : List M | w.prod = g }`. -/
@[expose] def groupWordLang {M : Type*} [Monoid M] (g : M) : Language M :=
  { w | w.prod = g }

@[simp]
theorem mem_groupWordLang {M : Type*} [Monoid M] {g : M} {w : List M} :
    w ∈ groupWordLang g ↔ w.prod = g := Iff.rfl

/-! ### Unfolding a De Morgan circuit to a De Morgan formula -/

/-- Unfold a wire of a `Program Boolean.signature n g` into a `Formula Boolean.signature n`. -/
def programToFormula {n : ℕ} :
    {g : ℕ} → Program Boolean.signature n g → Wire n g → Formula Boolean.signature n
  | 0, .empty, w => Wire.elim Formula.input Fin.elim0 w
  | _ + 1, .gate _ _, .input i => Formula.input i
  | _ + 1, .gate p line, .gate k =>
    Fin.lastCases
      (Formula.gate line.op fun a => programToFormula p (line.wires a))
      (fun k' => programToFormula p (.gate k')) k

theorem eval_programToFormula {n g : ℕ} (p : Program Boolean.signature n g) (w : Wire n g)
    (x : BitString n) :
    (programToFormula p w).eval Boolean.interpretation x = p.trace Boolean.interpretation x w := by
  induction p with
  | empty =>
    cases w with
    | input i => rfl
    | gate j => exact j.elim0
  | gate p line ih =>
    cases w with
    | input i => rfl
    | gate k =>
      refine Fin.lastCases ?_ ?_ k
      · simp only [programToFormula, Fin.lastCases_last, Formula.eval_gate, Program.trace,
          Wire.elim_gate, Program.eval_gate_last, Line.eval]
        congr 1; funext a; exact ih (line.wires a)
      · intro k'
        simp only [programToFormula, Fin.lastCases_castSucc]
        exact (ih (.gate k')).trans
          (Program.trace_gate_castSucc p line Boolean.interpretation x (.gate k')).symm

theorem depthWith_programToFormula_le {n g : ℕ} (p : Program Boolean.signature n g)
    (w : Wire n g) :
    (programToFormula p w).depthWith binaryCost ≤ p.wireDepths w := by
  induction p with
  | empty =>
    cases w with
    | input i => exact le_rfl
    | gate j => exact j.elim0
  | gate p line ih =>
    cases w with
    | input i => exact le_rfl
    | gate k =>
      refine Fin.lastCases ?_ ?_ k
      · simp only [programToFormula, Fin.lastCases_last, Formula.depthWith]
        rw [Program.wireDepths_gateWire, Program.depths_gate_last, ← Line.depthWith_one,
          Line.depthWith_eq_sup]
        have hcost : binaryCost line.op ≤ 1 := by
          cases line.op <;> simp [binaryCost]
        have hsup : (Finset.univ.sup fun a => (programToFormula p (line.wires a)).depthWith
            binaryCost) ≤ Finset.univ.sup fun a => p.wireDepths (line.wires a) :=
          Finset.sup_mono_fun fun a _ => ih (line.wires a)
        exact Nat.add_le_add hsup hcost
      · intro k'
        simp only [programToFormula, Fin.lastCases_castSucc]
        have hgate : (p.gate line).wireDepths (.gate k'.castSucc) = p.wireDepths (.gate k') :=
          Program.wireDepths_gate_castSucc p line (.gate k')
        rw [hgate]
        exact ih (.gate k')

/-- Every fan-in-2 De Morgan circuit of depth `d` computing `f` unfolds to a De Morgan formula
computing `f` with `depthWith binaryCost ≤ d`. -/
theorem exists_formula_depthWith_le_of_circuit {n : ℕ} (C : Circuit Boolean.signature n 1) :
    ∃ F : Formula Boolean.signature n,
      (∀ x, F.eval Boolean.interpretation x = C.eval Boolean.interpretation x 0) ∧
      F.depthWith binaryCost ≤ C.depth := by
  refine ⟨programToFormula C.program (C.outputs 0), fun x => ?_, ?_⟩
  · exact eval_programToFormula C.program (C.outputs 0) x
  · refine (depthWith_programToFormula_le C.program (C.outputs 0)).trans ?_
    exact C.outputDepths_le_depth 0

/-! ### Nontrivial finite perfect subgroups and bounded commutator products -/

/-- Helper: every element of a finite subgroup `H` satisfying `⁅H, H⁆ = H` is a product of at
most `Fintype.card H` commutators of elements of `H`, hence a product of exactly
`Fintype.card H` commutators. -/
theorem exists_perfect_subgroup_commutator_prod {G : Type*} [Group G] [Finite G]
    (hns : ¬ Group.IsSolvable G) :
    ∃ (H : Subgroup G) (K : ℕ), 0 < K ∧ H ≠ ⊥ ∧
      ∀ g : G, g ∈ H → ∃ f : Fin K → H × H,
        (List.ofFn fun j => ⁅((f j).1 : G), ((f j).2 : G)⁆).prod = g := by
  classical
  have : Fintype G := Fintype.ofFinite G
  -- Extract a stabilizing term `H = derivedSeries G k` with `H ≠ ⊥` and `⁅H, H⁆ = H`
  have hstab : ∃ k : ℕ, Subgroup.derivedSeries G (k + 1) = Subgroup.derivedSeries G k := by
    by_contra hstrict
    push Not at hstrict
    have hlt : ∀ k : ℕ, Fintype.card (Subgroup.derivedSeries G (k + 1)) <
        Fintype.card (Subgroup.derivedSeries G k) := by
      intro k
      have hle : Subgroup.derivedSeries G (k + 1) ≤ Subgroup.derivedSeries G k :=
        Subgroup.derivedSeries_antitone (G := G) (Nat.le_succ k)
      have hlt_sub : Subgroup.derivedSeries G (k + 1) < Subgroup.derivedSeries G k :=
        lt_of_le_of_ne hle (hstrict k)
      exact Set.card_lt_card hlt_sub
    have hdec : ∀ k : ℕ, Fintype.card (Subgroup.derivedSeries G k) + k ≤ Fintype.card G := by
      intro k
      induction k with
      | zero => simp [Subgroup.derivedSeries_zero]
      | succ k ih => have := hlt k; omega
    have := hdec (Fintype.card G + 1)
    omega
  obtain ⟨k, hk⟩ := hstab
  let H : Subgroup G := Subgroup.derivedSeries G k
  have hH_ne : H ≠ ⊥ := fun hbot => hns ⟨⟨k, hbot⟩⟩
  have hH_perf : ⁅H, H⁆ = H := by rw [← Subgroup.derivedSeries_succ, hk]
  -- Let `S m` be the set of products of at most `m` commutators in `H`
  let S : ℕ → Finset G := fun m => Finset.univ.filter fun g =>
    ∃ cs : List (H × H), cs.length ≤ m ∧ (cs.map fun p => ⁅(p.1 : G), (p.2 : G)⁆).prod = g
  have hS_mono : ∀ m, S m ⊆ S (m + 1) := by
    intro m g hg
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    obtain ⟨cs, hlen, hprod⟩ := hg
    exact ⟨cs, hlen.trans (Nat.le_succ m), hprod⟩
  have hS_sub_H : ∀ m g, g ∈ S m → g ∈ H := by
    intro m g hg
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    obtain ⟨cs, _, rfl⟩ := hg
    have hprod_mem : ∀ l : List (H × H), (l.map fun p => ⁅(p.1 : G), (p.2 : G)⁆).prod ∈ H := by
      intro l
      induction l with
      | nil => exact H.one_mem
      | cons p l ih =>
        rw [List.map_cons, List.prod_cons]
        have hp : ⁅(p.1 : G), (p.2 : G)⁆ ∈ ⁅H, H⁆ :=
          Subgroup.commutator_mem_commutator p.1.2 p.2.2
        rw [hH_perf] at hp
        exact H.mul_mem hp ih
    exact hprod_mem cs
  -- `S m` stabilizes at some `m ≤ Fintype.card H`
  have hS_stab : ∃ m ≤ Fintype.card H, S (m + 1) = S m := by
    by_contra hno
    push Not at hno
    have hcard : ∀ m ≤ Fintype.card H + 1, m + 1 ≤ (S m).card := by
      intro m
      induction m with
      | zero =>
        intro _
        have h1 : (1 : G) ∈ S 0 := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨[], le_rfl, rfl⟩
        exact Finset.one_le_card.mpr ⟨1, h1⟩
      | succ m ih =>
        intro hm
        have hlt : S m ⊂ S (m + 1) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hS_mono m, Ne.symm (hno m (by omega))⟩
        have := Finset.card_lt_card hlt
        have := ih (by omega)
        omega
    have hleH : (S (Fintype.card H)).card ≤ Fintype.card H := by
      calc (S (Fintype.card H)).card ≤ (Finset.univ.filter (· ∈ H)).card :=
            Finset.card_le_card fun g hg => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hS_sub_H _ _ hg
        _ = Fintype.card H := by simp [Fintype.card_subtype]
    have := hcard (Fintype.card H) (Nat.le_succ _)
    omega
  obtain ⟨m, hmle, hmstab⟩ := hS_stab
  -- Because `S (m + 1) = S m`, `S m` is a subgroup containing all commutators in `H`, so `H ⊆ S m`
  have hcomm_mul : ∀ a b : H, ∀ g ∈ S m, ⁅(a : G), (b : G)⁆ * g ∈ S m := by
    intro a b g hg
    rw [← hmstab]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    obtain ⟨cs, hlen, rfl⟩ := hg
    exact ⟨(a, b) :: cs, by simp; omega, rfl⟩
  have hH_sub_Sm : ∀ g ∈ H, g ∈ S m := by
    intro g hg
    rw [← hH_perf, Subgroup.commutator_def] at hg
    refine Subgroup.closure_induction (p := fun x _ => x ∈ S m) ?_ ?_ ?_ ?_ hg
    · rintro x ⟨a, ha, b, hb, rfl⟩
      have h1 : (1 : G) ∈ S m := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨[], Nat.zero_le m, rfl⟩
      simpa using hcomm_mul ⟨a, ha⟩ ⟨b, hb⟩ 1 h1
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨[], Nat.zero_le m, rfl⟩
    · intro x y _ _ hx hy
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨cs, _, rfl⟩ := hx
      have hmul_list : ∀ l : List (H × H),
          (l.map fun p => ⁅(p.1 : G), (p.2 : G)⁆).prod * y ∈ S m := by
        intro l
        induction l with
        | nil => simpa using hy
        | cons p l ih =>
          rw [List.map_cons, List.prod_cons, mul_assoc]
          exact hcomm_mul p.1 p.2 _ ih
      exact hmul_list cs
    · intro x _ hx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨cs, hlen, rfl⟩ := hx
      have hinv_list : ∀ l : List (H × H),
          ((l.map fun p => (p.2, p.1)).reverse.map fun p => ⁅(p.1 : G), (p.2 : G)⁆).prod =
            (l.map fun p => ⁅(p.1 : G), (p.2 : G)⁆).prod⁻¹ := by
        intro l
        induction l with
        | nil => simp
        | cons p l ih =>
          simp only [List.map_cons, List.reverse_cons, List.map_append, List.prod_append,
            List.prod_cons, List.map_nil, List.prod_nil, mul_one, mul_inv_rev]
          rw [ih, commutatorElement_inv]
      exact ⟨(cs.map fun p => (p.2, p.1)).reverse, by simp [hlen], hinv_list cs⟩
  let K := Fintype.card H
  have hKpos : 0 < K := Fintype.card_pos_iff.mpr ⟨⟨1, H.one_mem⟩⟩
  refine ⟨H, K, hKpos, hH_ne, fun g hg => ?_⟩
  have hSm := hH_sub_Sm g hg
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hSm
  obtain ⟨cs, hlen, hprod⟩ := hSm
  have hlenK : cs.length ≤ K := hlen.trans hmle
  let f : Fin K → H × H := fun j =>
    if hj : j.val < cs.length then cs[j.val] else (1, 1)
  refine ⟨f, ?_⟩
  have hlist : (List.ofFn fun j : Fin K => ⁅((f j).1 : G), ((f j).2 : G)⁆) =
      (cs.map fun p => ⁅(p.1 : G), (p.2 : G)⁆) ++ List.replicate (K - cs.length) 1 := by
    refine List.ext_getElem (by simp; omega) fun t ht₁ ht₂ => ?_
    rw [List.getElem_ofFn]
    dsimp only [f]
    by_cases ht : t < cs.length
    · simp only [ht, ↓reduceDIte]
      rw [List.getElem_append_left (by simp [ht]), List.getElem_map]
    · simp only [ht, ↓reduceDIte]
      rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
      simp
  rw [hlist, List.prod_append, List.prod_replicate, one_pow, mul_one, hprod]

/-! ### Generalized commutator-product Barrington induction -/

private theorem length_mulLeft_le_base {G : Type*} [Group G] {n : ℕ} [NeZero n] (g : G)
    {P : MonoidProgram (Fin n) Bool G} {B d : ℕ} (hB : 1 ≤ B) (h : P.toList.length ≤ B ^ d) :
    (MonoidProgram.mulLeft g P).toList.length ≤ B ^ d :=
  (MonoidProgram.length_mulLeft g P).trans_le (max_le (Nat.one_le_pow _ _ hB) h)

private theorem length_list_prod_le {G : Type*} {n : ℕ}
    (ps : List (MonoidProgram (Fin n) Bool G)) {M : ℕ}
    (h : ∀ P ∈ ps, P.toList.length ≤ M) :
    ps.prod.toList.length ≤ ps.length * M := by
  induction ps with
  | nil => simp
  | cons P ps ih =>
    rw [List.prod_cons, FreeMonoid.toList_mul, List.length_append, List.length_cons, Nat.succ_mul]
    have h1 := h P (by simp)
    have h2 := ih fun Q hQ => h Q (by simp [hQ])
    omega

private theorem eval_list_prod {G : Type*} [Group G] {n : ℕ}
    (ps : List (MonoidProgram (Fin n) Bool G)) (x : BitString n) :
    ps.prod.eval x = (ps.map (fun P => P.eval x)).prod := by
  induction ps with
  | nil => exact MonoidProgram.eval_one x
  | cons P ps ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons, MonoidProgram.eval_mul, ih]

/-- Generalized Barrington's construction for any subgroup `H ≤ G` in which every element is a
product of `K ≥ 1` commutators in `H`: every De Morgan formula `F` of binary depth `d` is
`g`-computed (for any `g ∈ H`) by a `MonoidProgram` over `G` of length at most `(4 * K) ^ d`. -/
theorem exists_monoidProgram_computes_of_commutator_prod {G : Type*} [Group G] {n : ℕ} [NeZero n]
    {H : Subgroup G} {K : ℕ} (hK : 0 < K)
    (hcomm : ∀ g : G, g ∈ H → ∃ f : Fin K → H × H,
      (List.ofFn fun j => ⁅((f j).1 : G), ((f j).2 : G)⁆).prod = g)
    (F : Formula Boolean.signature n) {g : G} (hg : g ∈ H) :
    ∃ P : MonoidProgram (Fin n) Bool G,
      P.toList.length ≤ (4 * K) ^ F.depthWith binaryCost ∧
      P.Computes g (F.eval Boolean.interpretation) := by
  have hB : 1 ≤ 4 * K := by omega
  induction F generalizing g with
  | input i =>
    refine ⟨FreeMonoid.of (.cond i g 1), by simp, fun x => ?_⟩
    cases h : x i <;> simp [h]
  | gate op args ih =>
    cases op with
    | const c =>
      cases c
      · exact ⟨1, by simp, fun x => by simp [Boolean.interpretation]⟩
      · exact ⟨FreeMonoid.of (.const 0 g), by simp, fun x => by simp [Boolean.interpretation]⟩
    | not =>
      obtain ⟨P, hlen, hP⟩ := ih 0 (H.inv_mem hg)
      refine ⟨MonoidProgram.mulLeft g P,
        length_mulLeft_le_base g hB (hlen.trans (Nat.pow_le_pow_right hB (by simp))),
        fun x => (hP.not x).trans (by simp [Boolean.interpretation])⟩
    | and =>
      obtain ⟨f, hf⟩ := hcomm g hg
      let d := max ((args 0).depthWith binaryCost) ((args 1).depthWith binaryCost)
      have hbuild : ∀ j : Fin K, ∃ R : MonoidProgram (Fin n) Bool G,
          R.toList.length ≤ 4 * (4 * K) ^ d ∧
          R.Computes ⁅((f j).1 : G), ((f j).2 : G)⁆
            (fun x => (args 0).eval Boolean.interpretation x &&
              (args 1).eval Boolean.interpretation x) := by
        intro j
        obtain ⟨P, hPlen, hP⟩ := ih 0 (f j).1.2
        obtain ⟨Q, hQlen, hQ⟩ := ih 1 (f j).2.2
        refine ⟨P * Q * P.inv * Q.inv, ?_, fun x => (hP.and hQ x).trans rfl⟩
        have h0 : P.toList.length ≤ (4 * K) ^ d :=
          hPlen.trans (Nat.pow_le_pow_right hB (le_max_left _ _))
        have h1 : Q.toList.length ≤ (4 * K) ^ d :=
          hQlen.trans (Nat.pow_le_pow_right hB (le_max_right _ _))
        simp only [FreeMonoid.toList_mul, List.length_append, MonoidProgram.length_inv]
        omega
      choose Rs hRlen hRcomp using hbuild
      refine ⟨(List.ofFn Rs).prod, ?_, fun x => ?_⟩
      · refine (length_list_prod_le (M := 4 * (4 * K) ^ d) (List.ofFn Rs) fun R hR => ?_).trans ?_
        · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hR; exact hRlen j
        · rw [List.length_ofFn]
          have hdep :
              (Formula.gate (σ := Boolean.signature) Op.and args).depthWith binaryCost =
                d + 1 := by
            simp [Formula.depthWith, binaryCost, Fin.univ_succ, d]
          rw [hdep, pow_succ]
          exact le_of_eq (by ring)
      · rw [eval_list_prod, List.map_ofFn]
        change (List.ofFn fun j : Fin K => (Rs j).eval x).prod =
          if ((args 0).eval Boolean.interpretation x &&
            (args 1).eval Boolean.interpretation x) = true then g else 1
        cases hb : ((args 0).eval Boolean.interpretation x &&
            (args 1).eval Boolean.interpretation x)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hfn : (fun j : Fin K => (Rs j).eval x) = fun _ => 1 := funext fun j => by
            simpa [hb] using hRcomp j x
          rw [hfn, List.ofFn_const, List.prod_replicate, one_pow]
        · simp only [↓reduceIte]
          have hfn : (fun j : Fin K => (Rs j).eval x) =
              fun j => ⁅((f j).1 : G), ((f j).2 : G)⁆ := funext fun j => by
            simpa [hb] using hRcomp j x
          rw [hfn, hf]
    | or =>
      obtain ⟨f, hf⟩ := hcomm g⁻¹ (H.inv_mem hg)
      let d := max ((args 0).depthWith binaryCost) ((args 1).depthWith binaryCost)
      have hbuild : ∀ j : Fin K, ∃ R : MonoidProgram (Fin n) Bool G,
          R.toList.length ≤ 4 * (4 * K) ^ d ∧
          R.Computes ⁅((f j).1 : G), ((f j).2 : G)⁆
            (fun x => !(args 0).eval Boolean.interpretation x &&
              !(args 1).eval Boolean.interpretation x) := by
        intro j
        obtain ⟨P, hPlen, hP⟩ := ih 0 (H.inv_mem (f j).1.2)
        obtain ⟨Q, hQlen, hQ⟩ := ih 1 (H.inv_mem (f j).2.2)
        let P' := MonoidProgram.mulLeft ((f j).1 : G) P
        let Q' := MonoidProgram.mulLeft ((f j).2 : G) Q
        refine ⟨P' * Q' * P'.inv * Q'.inv, ?_, fun x => (hP.not.and hQ.not x).trans rfl⟩
        have h0 : P'.toList.length ≤ (4 * K) ^ d :=
          (length_mulLeft_le_base ((f j).1 : G) hB hPlen).trans
            (Nat.pow_le_pow_right hB (le_max_left _ _))
        have h1 : Q'.toList.length ≤ (4 * K) ^ d :=
          (length_mulLeft_le_base ((f j).2 : G) hB hQlen).trans
            (Nat.pow_le_pow_right hB (le_max_right _ _))
        simp only [FreeMonoid.toList_mul, List.length_append, MonoidProgram.length_inv]
        omega
      choose Rs hRlen hRcomp using hbuild
      let Rprod := (List.ofFn Rs).prod
      have hRprod_comp : Rprod.Computes g⁻¹ fun x =>
          !(args 0).eval Boolean.interpretation x && !(args 1).eval Boolean.interpretation x := by
        intro x
        rw [eval_list_prod, List.map_ofFn]
        change (List.ofFn fun j : Fin K => (Rs j).eval x).prod =
          if (!(args 0).eval Boolean.interpretation x &&
            !(args 1).eval Boolean.interpretation x) = true then g⁻¹ else 1
        cases hb : (!(args 0).eval Boolean.interpretation x &&
            !(args 1).eval Boolean.interpretation x)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hfn : (fun j : Fin K => (Rs j).eval x) = fun _ => 1 := funext fun j => by
            simpa [hb] using hRcomp j x
          rw [hfn, List.ofFn_const, List.prod_replicate, one_pow]
        · simp only [↓reduceIte]
          have hfn : (fun j : Fin K => (Rs j).eval x) =
              fun j => ⁅((f j).1 : G), ((f j).2 : G)⁆ := funext fun j => by
            simpa [hb] using hRcomp j x
          rw [hfn, hf]
      refine ⟨MonoidProgram.mulLeft g Rprod, ?_, fun x => ?_⟩
      · refine length_mulLeft_le_base g hB ?_
        refine (length_list_prod_le (M := 4 * (4 * K) ^ d) (List.ofFn Rs) fun R hR => ?_).trans ?_
        · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hR; exact hRlen j
        · rw [List.length_ofFn]
          have hdep :
              (Formula.gate (σ := Boolean.signature) Op.or args).depthWith binaryCost =
                d + 1 := by
            simp [Formula.depthWith, binaryCost, Fin.univ_succ, d]
          rw [hdep, pow_succ]
          exact le_of_eq (by ring)
      · simpa [Boolean.interpretation] using hRprod_comp.not x

/-! ### $\mathsf{NC}^1$-hardness of the word problem of any finite non-solvable group -/

/-- **General Barrington's Theorem**: for any finite non-solvable group `G` and
any fixed-width binary encoding `EG : AlphabetEncoding G`, there exists a non-identity element
`g ∈ G` (`g ≠ 1`) such that every language `L ∈ NC 1` constant-depth reduces to
`groupWordLang g = { w : List G | w.prod = g }`.
-/
theorem wordProblem_NC1_hard_of_not_isSolvable {G : Type*} [Group G] [Finite G]
    (hns : ¬ Group.IsSolvable G) (EG : AlphabetEncoding G) :
    ∃ g : G, g ≠ 1 ∧ ∀ L : Language Bool, L ∈ NC 1 →
      CDReduces boolEncoding EG L (groupWordLang g) := by
  obtain ⟨H, K, hKpos, hHne, hcomm⟩ := exists_perfect_subgroup_commutator_prod hns
  have hex : ∃ g : G, g ∈ H ∧ g ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hHne
    ext x
    simp only [Subgroup.mem_bot]
    exact ⟨hall x, fun h => h ▸ H.one_mem⟩
  obtain ⟨g, hgH, hg1⟩ := hex
  refine ⟨g, hg1, fun L hL => ?_⟩
  obtain ⟨c, s, _, hC⟩ := hL
  -- Polynomial length bound for `(4 * K) ^ (c * (Nat.log 2 r + 1))`
  let b := Nat.clog 2 (4 * K)
  let M : ℕ → ℕ := fun r => (2 * (r + 1)) ^ (b * c) + 1
  have hM : PolynomiallyBounded M := by fun_prop
  refine CDReduces.of_localMap boolEncoding EG M hM fun r => ?_
  by_cases hr0 : r = 0
  · subst hr0
    by_cases hnil : ([] : List Bool) ∈ L
    · refine ⟨fun j => .inr (if j.val = 0 then g else 1), fun w => ?_⟩
      have hwf : List.ofFn w = [] := by simp
      rw [hwf, mem_groupWordLang]
      simp only [Sum.elim_inr, id_eq]
      have hprod : (List.ofFn fun j : Fin (M 0) => if j.val = 0 then g else 1).prod = g := by
        rw [List.ofFn_succ]
        simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, List.prod_cons,
          List.ofFn_const, List.prod_replicate, one_pow, mul_one]
      rw [hprod]
      simp [hnil]
    · refine ⟨fun _ => .inr 1, fun w => ?_⟩
      have hwf : List.ofFn w = [] := by simp
      rw [hwf, mem_groupWordLang]
      simp only [Sum.elim_inr, id_eq, List.ofFn_const, List.prod_replicate, one_pow]
      simp [hnil, hg1.symm]
  · have : NeZero r := ⟨hr0⟩
    obtain ⟨C, hCc, hCd, _⟩ := hC r
    have hCd' : C.depth ≤ c * (Nat.log 2 r + 1) := by simpa using hCd
    obtain ⟨F, hFeval, hFdepth⟩ := exists_formula_depthWith_le_of_circuit C
    obtain ⟨P, hPlen, hPcomp⟩ :=
      exists_monoidProgram_computes_of_commutator_prod hKpos hcomm F hgH
    have hlenM : P.toList.length ≤ M r := by
      have h1 : 4 * K ≤ 2 ^ b := Nat.le_pow_clog (by decide : 1 < 2) (4 * K)
      have h2 : 2 ^ Nat.log 2 r ≤ r := Nat.pow_log_le_self 2 hr0
      have h3 : 2 ^ (Nat.log 2 r + 1) ≤ 2 * (r + 1) := by rw [pow_succ]; omega
      calc P.toList.length ≤ (4 * K) ^ F.depthWith binaryCost := hPlen
        _ ≤ (4 * K) ^ (c * (Nat.log 2 r + 1)) :=
              Nat.pow_le_pow_right (by omega) (hFdepth.trans hCd')
        _ ≤ (2 ^ b) ^ (c * (Nat.log 2 r + 1)) := Nat.pow_le_pow_left h1 _
        _ = (2 ^ (Nat.log 2 r + 1)) ^ (b * c) := by
              rw [← pow_mul, ← pow_mul]; congr 1; ring
        _ ≤ (2 * (r + 1)) ^ (b * c) := Nat.pow_le_pow_left h3 _
        _ ≤ M r := Nat.le_succ _
    let gen : Fin (M r) → (Fin r × (Bool → G)) ⊕ G := fun j =>
      if hj : j.val < P.toList.length then
        let instr := P.toList[j.val]
        .inl (instr.var, instr.select)
      else
        .inr 1
    refine ⟨gen, fun w => ?_⟩
    rw [mem_groupWordLang]
    have hprod : (List.ofFn fun j : Fin (M r) =>
        (gen j).elim (fun p => p.2 (w p.1)) id).prod = P.eval w := by
      rw [MonoidProgram.eval_eq_prod]
      have hlist : (List.ofFn fun j : Fin (M r) => (gen j).elim (fun p => p.2 (w p.1)) id) =
          (P.toList.map (·.eval w)) ++ List.replicate (M r - P.toList.length) 1 := by
        refine List.ext_getElem (by
          simp only [List.length_ofFn, List.length_append, List.length_map, List.length_replicate]
          omega) fun t ht₁ ht₂ => ?_
        rw [List.getElem_ofFn]
        dsimp only [gen]
        by_cases ht : t < P.toList.length
        · simp only [ht, ↓reduceDIte]
          rw [List.getElem_append_left (by simp [ht]), List.getElem_map]
          rfl
        · simp only [ht, ↓reduceDIte]
          rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
          rfl
      rw [hlist, List.prod_append, List.prod_replicate, one_pow, mul_one]
    rw [hprod, hPcomp w, hFeval w, congrFun (hCc w) 0, single_apply]
    by_cases hmem : List.ofFn w ∈ L
    · simp [Language.slice_eq_true_iff.mpr hmem, hmem]
    · have hf : L.slice r w = false :=
        Bool.eq_false_iff.mpr fun ht => hmem (Language.slice_eq_true_iff.mp ht)
      simp [hf, hmem, hg1.symm]

end CslibFrontier.Computability.Circuit.Boolean
